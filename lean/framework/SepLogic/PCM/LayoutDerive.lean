import Lean
import SepLogic.PCM.FrameSolver

/-!
# Multi-Byte Bit-Fields, Recursive Composite Layouts & Automatic Derivation (`SepLogic.PCM.LayoutDerive`)

Zero-TCB layer-2 layout compilation and derivation engine over `SepLogic.PCM`:

1. **Multi-Byte Bit-Fields (`BitFieldAt`)**:
   - Extends byte-granular `PointsToRaw` to arbitrary C bit-fields `(base, w, sh)`,
     including multi-byte bit-fields (`sh + w > 8`, e.g., 12-bit / 16-bit / 24-bit fields
     spanning 2–4 bytes) with exact concrete read (`PCMSt.readVal_bitField_raw`,
     `PCMSt.readVal_bitField`), write (`PCMSt.writeVal_bitField_raw`,
     `PCMSt.writeVal_bitField`), fractional sharing, and sibling bit-field preservation.
2. **Recursive Composite Type Layout Compiler (`CLayout`, `compileLayout`)**:
   - Computable layout compiler `compileLayout (env : TypeEnv) (fuel : Nat) (ty : CTy) : Option CLayout`
     supporting scalars, named/anonymous structs, nested structs, named/anonymous unions,
     embedded fixed-size arrays, and arbitrary bit-fields.
   - Soundness theorems linking `compileLayout` directly to trusted `sizeofTy`, `alignofTy`,
     and `fieldLayout?` (`compileLayout_size_align`, `compileLayout_fieldLayout?`).
3. **Composite Representation Predicate (`CLayout.toPProp`) & Magic-Wand Focus / Union Switch**:
   - Arbitrary-depth path focusing `CLayout.focus_path_wand` (e.g. `s->sub.arr[i]` or
     `s->u.freq`) returning a single `-∗` borrow token to reassemble the parent object.
   - Bidirectional union view switching (`CLayout.union_switch_scalar`,
     `CLayout.union_switch_via_raw`) for `s->u.freq` ↔ `s->u.code` and heterogeneous unions.
4. **Automated Derivation Command & Tactics (`derive_c_layout`, `pcm_unfold_struct`, `pcm_focus_field`)**:
   - `derive_c_layout <name> in <env> for <ty>`: evaluates `compileLayout` and emits
     kernel-checked `<name>`, `<name>_compile`, `<name>_sizeof`, `<name>_alignof`,
     `<name>_field_<f>`, and `<name>_focus_<f>` declarations!
   - `pcm_unfold_struct` and `pcm_focus_field`: 1-step decomposition and borrow tactics.
-/

namespace SepLogic.PCM

open Machine C99 C99.Sem C99.Proof C99.Logic

/-! ## 1. Multi-Byte Bit-Fields (`BitFieldAt`) over `PointsToRaw` -/

/-- Number of contiguous storage bytes spanned by a bit-field of width `w` starting at bit `sh < 8`. -/
def bfSpanBytes (w sh : Nat) : Nat := (sh + w + 7) / 8

/-- Encode natural number `raw` as `n` little-endian concrete `MemByte`s (matching `Sem.writeVal`). -/
def encodeLEBytes (n raw : Nat) : List MemByte :=
  (List.range n).map fun i => .byte (UInt8.ofNat (raw >>> (8 * i)))

/-- Decode a list of concrete bytes as a little-endian `Nat` (matching `Mem.decodeInt.go 0 0`). -/
def decodeLEBytes? (bs : List MemByte) : Option Nat :=
  Mem.decodeInt.go 0 0 bs

@[simp] theorem encodeLEBytes_length (n raw : Nat) :
    (encodeLEBytes n raw).length = n := by
  simp [encodeLEBytes]

theorem bfSpanBytes_pos {w sh : Nat} (hw : 0 < w) : 0 < bfSpanBytes w sh := by
  unfold bfSpanBytes; omega

theorem bfSpanBytes_bits_ge {w sh : Nat} : sh + w ≤ 8 * bfSpanBytes w sh := by
  unfold bfSpanBytes; omega

theorem sizeofTy_bitField_eq (tags : TypeEnv) (base : CTy) (w sh : Nat) :
    sizeofTy tags (.bitField base w sh) = bfSpanBytes w sh := by
  simp [sizeofTy, sizeofAux, bfSpanBytes]

private theorem decodeInt_go_lt : ∀ (bs : List MemByte) (k acc r : Nat),
    acc < 2 ^ (8 * k) →
    Mem.decodeInt.go acc (8 * k) bs = some r →
    r < 2 ^ (8 * (k + bs.length))
  | [], k, acc, r, hacc, h => by
    simp only [Mem.decodeInt.go, Option.some.injEq] at h
    subst h; simpa using hacc
  | .byte u :: rest, k, acc, r, hacc, h => by
    simp only [Mem.decodeInt.go] at h
    have hu : u.toNat < 2 ^ 8 := u.toBitVec.isLt
    have hshift : 8 * k + 8 = 8 * (k + 1) := by omega
    have hacc' : acc ||| (u.toNat <<< (8 * k)) < 2 ^ (8 * (k + 1)) := by
      have h1 : u.toNat <<< (8 * k) < 2 ^ (8 * (k + 1)) := by
        rw [Nat.shiftLeft_eq, Nat.mul_add, Nat.mul_one, Nat.pow_add, Nat.mul_comm (2 ^ (8 * k)) (2 ^ 8)]
        exact Nat.mul_lt_mul_of_pos_right hu (Nat.two_pow_pos (8 * k))
      have h2 : acc < 2 ^ (8 * (k + 1)) :=
        Nat.lt_of_lt_of_le hacc (Nat.pow_le_pow_right (by decide) (by omega))
      exact Nat.or_lt_two_pow h2 h1
    rw [hshift] at h
    have hres := decodeInt_go_lt rest (k + 1) _ r hacc' h
    have hlen : k + 1 + rest.length = k + (MemByte.byte u :: rest).length := by simp; omega
    rwa [hlen] at hres
  | .undef :: _, _, _, _, _, h => by simp [Mem.decodeInt.go] at h
  | .ptrFrag _ _ _ :: _, _, _, _, _, h => by simp [Mem.decodeInt.go] at h
  | .fnFrag _ _ :: _, _, _, _, _, h => by simp [Mem.decodeInt.go] at h

/-- Any successfully decoded `n`-byte little-endian integer satisfies `raw < 2 ^ (8 * n)`. -/
theorem decodeLEBytes?_lt {bs : List MemByte} {raw : Nat}
    (h : decodeLEBytes? bs = some raw) : raw < 2 ^ (8 * bs.length) := by
  simpa using decodeInt_go_lt bs 0 0 raw (by decide) h

private theorem decodeInt_go_encodeLE_aux (n bytes : Nat) (acc : Nat)
    (hacc : acc < 2 ^ (8 * n)) (x : Nat) (hx : x < 2 ^ (8 * bytes)) :
    Mem.decodeInt.go acc (8 * n)
      ((List.range bytes).map fun j => MemByte.byte (UInt8.ofNat (x >>> (8 * j)))) =
      some (acc ||| (x <<< (8 * n))) := by
  induction bytes generalizing n acc x with
  | zero =>
    have hx0 : x = 0 := by simpa using hx
    subst hx0; simp [Mem.decodeInt.go]
  | succ b ih =>
    have hcons : List.range (b + 1) = 0 :: (List.range b).map Nat.succ := List.range_succ_eq_map
    rw [hcons, List.map_cons, List.map_map, Mem.decodeInt.go]
    have hbyte : (UInt8.ofNat x).toNat = x % 256 := by
      change (BitVec.ofNat 8 x).toNat = x % 256
      simp [BitVec.toNat_ofNat]
    have hmap : ((List.range b).map fun j => MemByte.byte (UInt8.ofNat (x >>> (8 * j.succ)))) =
        ((List.range b).map fun j => MemByte.byte (UInt8.ofNat ((x >>> 8) >>> (8 * j)))) := by
      apply List.map_congr_left
      intro j _
      have hsh : x >>> (8 * j.succ) = (x >>> 8) >>> (8 * j) := by
        rw [Nat.mul_succ, Nat.add_comm (8 * j) 8, Nat.shiftRight_add]
      rw [hsh]
    simp only [Function.comp_def, Nat.mul_zero, Nat.shiftRight_zero]
    rw [hmap]
    have hx8 : x >>> 8 < 2 ^ (8 * b) := by
      rw [Nat.shiftRight_eq_div_pow]
      rw [Nat.mul_add, Nat.mul_one, Nat.pow_add] at hx
      exact (Nat.div_lt_iff_lt_mul (by decide)).mpr hx
    have hacc1 : acc ||| (UInt8.ofNat x).toNat <<< (8 * n) < 2 ^ (8 * (n + 1)) := by
      rw [hbyte]
      have h1 : (x % 256) <<< (8 * n) < 2 ^ (8 * (n + 1)) := by
        rw [Nat.shiftLeft_eq, Nat.mul_add, Nat.mul_one, Nat.pow_add, Nat.mul_comm (2 ^ (8 * n)) (2 ^ 8)]
        exact Nat.mul_lt_mul_of_pos_right (Nat.mod_lt x (by decide)) (Nat.two_pow_pos (8 * n))
      have h2 : acc < 2 ^ (8 * (n + 1)) :=
        Nat.lt_of_lt_of_le hacc (Nat.pow_le_pow_right (by decide) (by omega))
      exact Nat.or_lt_two_pow h2 h1
    have ihcall := ih (n + 1) _ hacc1 (x >>> 8) hx8
    have hshift : 8 * n + 8 = 8 * (n + 1) := by omega
    rw [← hshift] at ihcall
    rw [ihcall, hbyte]
    apply congrArg some
    apply Nat.eq_of_testBit_eq
    intro i
    have h256 : (256 : Nat) = 2 ^ 8 := by decide
    rw [h256]
    simp only [Nat.testBit_or, Nat.testBit_shiftLeft, Nat.testBit_shiftRight,
      Nat.testBit_mod_two_pow]
    by_cases hi1 : i < 8 * n
    · have ha1 : ¬ 8 * n ≤ i := by omega
      have ha2 : ¬ 8 * n + 8 ≤ i := by omega
      simp [ha1, ha2]
    · by_cases hi2 : i < 8 * n + 8
      · have ha1 : 8 * n ≤ i := by omega
        have ha2 : ¬ 8 * n + 8 ≤ i := by omega
        have ha3 : i - 8 * n < 8 := by omega
        simp [ha1, ha2, ha3]
      · have ha1 : 8 * n ≤ i := by omega
        have ha2 : 8 * n + 8 ≤ i := by omega
        have ha3 : ¬ i - 8 * n < 8 := by omega
        have hsum : 8 + (i - (8 * n + 8)) = i - 8 * n := by omega
        simp [ha1, ha2, ha3, hsum]

/-- Decoding `encodeLEBytes n raw` recovers `raw` exactly whenever `raw < 2 ^ (8 * n)`. -/
theorem decodeLEBytes?_encodeLEBytes {n raw : Nat} (hlt : raw < 2 ^ (8 * n)) :
    decodeLEBytes? (encodeLEBytes n raw) = some raw := by
  have h := decodeInt_go_encodeLE_aux 0 n 0 (by decide) raw hlt
  simpa [decodeLEBytes?, encodeLEBytes] using h

/-! ### Bit-Field Algebraic Identities (Arbitrary Multi-Byte Width & Shift) -/

/-- Exact decomposition of `C99.replaceFieldBits` into low bits `[0, sh)`, replaced field
bits `[sh, sh + w)`, and high bits `[sh + w, ∞)`. -/
theorem replaceFieldBits_decomp (raw w sh v : Nat) :
    replaceFieldBits raw w sh v =
      raw % 2 ^ sh + (v % 2 ^ w) * 2 ^ sh + (raw / 2 ^ (sh + w)) * 2 ^ (sh + w) := by
  unfold replaceFieldBits fieldBits
  rw [Nat.shiftLeft_eq, Nat.shiftLeft_eq, Nat.shiftRight_eq_div_pow]
  have hdiv1 : raw = raw % 2 ^ sh + (raw / 2 ^ sh) * 2 ^ sh := by
    have := Nat.div_add_mod raw (2 ^ sh); rw [Nat.mul_comm] at this; omega
  have hdiv2 : raw / 2 ^ sh = (raw / 2 ^ sh) % 2 ^ w + ((raw / 2 ^ sh) / 2 ^ w) * 2 ^ w := by
    have := Nat.div_add_mod (raw / 2 ^ sh) (2 ^ w); rw [Nat.mul_comm] at this; omega
  have hdiv3 : (raw / 2 ^ sh) / 2 ^ w = raw / 2 ^ (sh + w) := by
    rw [Nat.div_div_eq_div_mul, ← Nat.pow_add]
  have hmul : (raw / 2 ^ sh) * 2 ^ sh =
      ((raw / 2 ^ sh) % 2 ^ w) * 2 ^ sh + (raw / 2 ^ (sh + w)) * 2 ^ (sh + w) := by
    calc (raw / 2 ^ sh) * 2 ^ sh
        = ((raw / 2 ^ sh) % 2 ^ w + (raw / 2 ^ (sh + w)) * 2 ^ w) * 2 ^ sh := by rw [← hdiv3, ← hdiv2]
      _ = ((raw / 2 ^ sh) % 2 ^ w) * 2 ^ sh + (raw / 2 ^ (sh + w)) * (2 ^ w * 2 ^ sh) := by
          rw [Nat.add_mul, Nat.mul_assoc]
      _ = ((raw / 2 ^ sh) % 2 ^ w) * 2 ^ sh + (raw / 2 ^ (sh + w)) * 2 ^ (sh + w) := by
          rw [Nat.mul_comm (2 ^ w) (2 ^ sh), ← Nat.pow_add]
  have hraw : raw = raw % 2 ^ sh + ((raw / 2 ^ sh) % 2 ^ w) * 2 ^ sh +
      (raw / 2 ^ (sh + w)) * 2 ^ (sh + w) := by omega
  omega

private theorem replaceFieldBits_low_mid_lt (raw w sh v : Nat) :
    raw % 2 ^ sh + (v % 2 ^ w) * 2 ^ sh < 2 ^ (sh + w) := by
  have h1 : raw % 2 ^ sh < 2 ^ sh := Nat.mod_lt raw (Nat.two_pow_pos sh)
  have h2 : v % 2 ^ w + 1 ≤ 2 ^ w := Nat.mod_lt v (Nat.two_pow_pos w)
  have h3 : (v % 2 ^ w + 1) * 2 ^ sh ≤ 2 ^ w * 2 ^ sh := Nat.mul_le_mul_right _ h2
  rw [Nat.add_mul, Nat.one_mul, Nat.mul_comm (2 ^ w), ← Nat.pow_add] at h3
  omega

/-- `replaceFieldBits` stays strictly below `2 ^ (8 * n)` whenever `raw < 2 ^ (8 * n)`
and `sh + w ≤ 8 * n`. -/
theorem replaceFieldBits_lt {raw w sh v n : Nat}
    (hraw : raw < 2 ^ (8 * n)) (hfit : sh + w ≤ 8 * n) :
    replaceFieldBits raw w sh v < 2 ^ (8 * n) := by
  rw [replaceFieldBits_decomp]
  have hlow := replaceFieldBits_low_mid_lt raw w sh v
  have hdiv : raw / 2 ^ (sh + w) + 1 ≤ 2 ^ (8 * n - (sh + w)) := by
    refine (Nat.div_lt_iff_lt_mul (Nat.two_pow_pos (sh + w))).mpr ?_
    rw [← Nat.pow_add, Nat.sub_add_cancel hfit]
    exact hraw
  have hhi : (raw / 2 ^ (sh + w) + 1) * 2 ^ (sh + w) ≤ 2 ^ (8 * n) := by
    have := Nat.mul_le_mul_right (2 ^ (sh + w)) hdiv
    rw [← Nat.pow_add, Nat.sub_add_cancel hfit] at this
    exact this
  rw [Nat.add_mul, Nat.one_mul] at hhi
  omega

/-- Replacing bits `[sh, sh + w)` leaves all lower bits `[0, sh)` unchanged. -/
theorem replaceFieldBits_mod_low (raw w sh v : Nat) :
    replaceFieldBits raw w sh v % 2 ^ sh = raw % 2 ^ sh := by
  rw [replaceFieldBits_decomp]
  have hpow : (raw / 2 ^ (sh + w)) * 2 ^ (sh + w) = ((raw / 2 ^ (sh + w)) * 2 ^ w) * 2 ^ sh := by
    rw [Nat.pow_add, Nat.mul_comm (2 ^ sh) (2 ^ w), ← Nat.mul_assoc]
  have hgroup :
      raw % 2 ^ sh + (v % 2 ^ w) * 2 ^ sh + (raw / 2 ^ (sh + w)) * 2 ^ (sh + w) =
        raw % 2 ^ sh + 2 ^ sh * (v % 2 ^ w + (raw / 2 ^ (sh + w)) * 2 ^ w) := by
    rw [hpow, Nat.add_assoc, ← Nat.add_mul, Nat.mul_comm _ (2 ^ sh)]
  rw [hgroup, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (Nat.mod_lt raw (Nat.two_pow_pos sh))]

/-- Replacing bits `[sh, sh + w)` leaves all higher bits `[sh + w, ∞)` unchanged. -/
theorem replaceFieldBits_div_high (raw w sh v : Nat) :
    replaceFieldBits raw w sh v / 2 ^ (sh + w) = raw / 2 ^ (sh + w) := by
  rw [replaceFieldBits_decomp,
      Nat.mul_comm (raw / 2 ^ (sh + w)) (2 ^ (sh + w)),
      Nat.add_mul_div_left _ _ (Nat.two_pow_pos (sh + w)),
      Nat.div_eq_of_lt (replaceFieldBits_low_mid_lt raw w sh v), Nat.zero_add]

/-- Reading back bit-field `(w, sh)` after `replaceFieldBits` returns `v % 2 ^ w` for
arbitrary width `w` and shift `sh` (including shifted multi-byte bit-fields). -/
theorem fieldBits_replaceFieldBits (raw w sh v : Nat) :
    fieldBits (replaceFieldBits raw w sh v) w sh = v % 2 ^ w := by
  rw [replaceFieldBits_decomp]
  unfold fieldBits
  rw [Nat.shiftRight_eq_div_pow]
  have hpow : (raw / 2 ^ (sh + w)) * 2 ^ (sh + w) = ((raw / 2 ^ (sh + w)) * 2 ^ w) * 2 ^ sh := by
    rw [Nat.pow_add, Nat.mul_comm (2 ^ sh) (2 ^ w), ← Nat.mul_assoc]
  have hgroup :
      raw % 2 ^ sh + (v % 2 ^ w) * 2 ^ sh + (raw / 2 ^ (sh + w)) * 2 ^ (sh + w) =
        raw % 2 ^ sh + 2 ^ sh * (v % 2 ^ w + (raw / 2 ^ (sh + w)) * 2 ^ w) := by
    rw [hpow, Nat.add_assoc, ← Nat.add_mul, Nat.mul_comm _ (2 ^ sh)]
  rw [hgroup, Nat.add_mul_div_left _ _ (Nat.two_pow_pos sh),
      Nat.div_eq_of_lt (Nat.mod_lt raw (Nat.two_pow_pos sh)), Nat.zero_add,
      Nat.mul_comm (raw / 2 ^ (sh + w)) (2 ^ w), Nat.add_mul_mod_self_left,
      Nat.mod_eq_of_lt (Nat.mod_lt v (Nat.two_pow_pos w))]

/-- Specialization of `fieldBits_replaceFieldBits` to byte-aligned bit-fields (`sh = 0`). -/
theorem fieldBits_replaceFieldBits_zero (raw w v : Nat) :
    fieldBits (replaceFieldBits raw w 0 v) w 0 = v % 2 ^ w :=
  fieldBits_replaceFieldBits raw w 0 v

/-- Writing bit-field `(w, sh)` preserves any lower disjoint bit-field `(w', sh')`
(`sh' + w' ≤ sh`) living in the same storage bytes! -/
theorem fieldBits_replaceFieldBits_disj_lo {raw w sh v w' sh' : Nat}
    (hdisj : sh' + w' ≤ sh) :
    fieldBits (replaceFieldBits raw w sh v) w' sh' = fieldBits raw w' sh' := by
  have hmod : ∀ x k : Nat, fieldBits (x + 2 ^ sh * k) w' sh' = fieldBits x w' sh' := by
    intro x k
    unfold fieldBits
    rw [Nat.shiftRight_eq_div_pow, Nat.shiftRight_eq_div_pow]
    have hsh : 2 ^ sh = 2 ^ sh' * (2 ^ w' * 2 ^ (sh - (sh' + w'))) := by
      rw [← Nat.pow_add, ← Nat.pow_add, ← Nat.add_assoc, Nat.add_sub_cancel' hdisj]
    have hmul : 2 ^ sh * k = 2 ^ sh' * (2 ^ w' * (2 ^ (sh - (sh' + w')) * k)) := by
      rw [hsh, Nat.mul_assoc, Nat.mul_assoc]
    rw [hmul, Nat.add_mul_div_left _ _ (Nat.two_pow_pos sh'), Nat.add_mul_mod_self_left]
  have hpow : (raw / 2 ^ (sh + w)) * 2 ^ (sh + w) = ((raw / 2 ^ (sh + w)) * 2 ^ w) * 2 ^ sh := by
    rw [Nat.pow_add, Nat.mul_comm (2 ^ sh) (2 ^ w), ← Nat.mul_assoc]
  have hgroup :
      raw % 2 ^ sh + (v % 2 ^ w) * 2 ^ sh + (raw / 2 ^ (sh + w)) * 2 ^ (sh + w) =
        raw % 2 ^ sh + 2 ^ sh * (v % 2 ^ w + (raw / 2 ^ (sh + w)) * 2 ^ w) := by
    rw [hpow, Nat.add_assoc, ← Nat.add_mul, Nat.mul_comm _ (2 ^ sh)]
  have hraw : raw = raw % 2 ^ sh + 2 ^ sh * (raw / 2 ^ sh) := by
    have := Nat.div_add_mod raw (2 ^ sh); omega
  calc fieldBits (replaceFieldBits raw w sh v) w' sh'
      = fieldBits (raw % 2 ^ sh + 2 ^ sh * (v % 2 ^ w + (raw / 2 ^ (sh + w)) * 2 ^ w)) w' sh' := by
          rw [replaceFieldBits_decomp, hgroup]
    _ = fieldBits (raw % 2 ^ sh) w' sh' := hmod _ _
    _ = fieldBits (raw % 2 ^ sh + 2 ^ sh * (raw / 2 ^ sh)) w' sh' := (hmod _ _).symm
    _ = fieldBits raw w' sh' := by rw [← hraw]

/-- Writing bit-field `(w, sh)` preserves any higher disjoint bit-field `(w', sh')`
(`sh + w ≤ sh'`) living in the same storage bytes! -/
theorem fieldBits_replaceFieldBits_disj_hi {raw w sh v w' sh' : Nat}
    (hdisj : sh + w ≤ sh') :
    fieldBits (replaceFieldBits raw w sh v) w' sh' = fieldBits raw w' sh' := by
  unfold fieldBits
  rw [Nat.shiftRight_eq_div_pow, Nat.shiftRight_eq_div_pow]
  have hpow : 2 ^ sh' = 2 ^ (sh + w) * 2 ^ (sh' - (sh + w)) := by
    rw [← Nat.pow_add, Nat.add_sub_cancel' hdisj]
  rw [hpow, ← Nat.div_div_eq_div_mul, replaceFieldBits_div_high, Nat.div_div_eq_div_mul]

/-- Specialization of `fieldBits_replaceFieldBits_disj_hi` to byte-aligned bit-fields (`sh = 0`). -/
theorem fieldBits_replaceFieldBits_zero_disj_hi {raw w v w' sh' : Nat}
    (hdisj : w ≤ sh') :
    fieldBits (replaceFieldBits raw w 0 v) w' sh' = fieldBits raw w' sh' :=
  fieldBits_replaceFieldBits_disj_hi (by simpa using hdisj)

/-- Multi-byte bit-field spatial assertion over `PointsToRaw`:
owns the `n = (sh + w + 7) / 8` storage bytes `[o, o + n)` of block `b` with fraction `q`
holding concrete bytes `bs` whose little-endian value `raw` extracts to `v` under
bit-field type `.bitField base w sh`. Works for arbitrary widths (including multi-byte
12-bit / 16-bit / 24-bit / 32-bit fields spanning 2–4+ bytes). -/
def BitFieldAt (b : BlockId) (o : Nat) (q : Frac)
    (base : CTy) (w sh : Nat) (bs : List MemByte) (v : Val) : PProp :=
  pexists fun raw : Nat =>
    ⌜bs.length = bfSpanBytes w sh ∧
     sh < 8 ∧ 0 < w ∧
     (∃ k, base.intKind? = some k ∧ sh + w ≤ k.bits) ∧
     decodeLEBytes? bs = some raw ∧
     bitFieldVal base w (fieldBits raw w sh) = some v⌝ ∗
    PointsToRaw b o q bs

/-- Exact fractional permission splitting and merging on `BitFieldAt`. -/
theorem BitFieldAt_frac_add {q1 q2 : Frac} (hc : Frac.Compat q1 q2)
    (b o : Nat) (base : CTy) (w sh : Nat) (bs : List MemByte) (v : Val) :
    BitFieldAt b o (Frac.add q1 q2) base w sh bs v ⊣⊢
      BitFieldAt b o q1 base w sh bs v ∗ BitFieldAt b o q2 base w sh bs v := by
  apply Equiv.of_entails
  · refine pexists_elim fun raw => ppure_sep_left fun hp => ?_
    exact (PointsToRaw_frac_add hc b o bs).mp.trans <|
      psep_mono
        (pexists_intro raw (psep_pure_intro_left hp (Entails.refl _)))
        (pexists_intro raw (psep_pure_intro_left hp (Entails.refl _)))
  · refine (psep_exists_left _ _).mp.trans (pexists_elim fun raw1 => ?_)
    refine (psep_exists_right _ _).mp.trans (pexists_elim fun raw2 => ?_)
    refine (psep_assoc _ _ _).mp.trans (ppure_sep_left fun hp1 => ?_)
    refine (psep_left_comm _ _ _).mp.trans (ppure_sep_left fun _ => ?_)
    exact (PointsToRaw_frac_add hc b o bs).mpr.trans <|
      pexists_intro raw1 (psep_pure_intro_left hp1 (Entails.refl _))

theorem BitFieldAt_frac_split (b o : Nat) (q : Frac) (base : CTy) (w sh : Nat)
    (bs : List MemByte) (v : Val) :
    BitFieldAt b o q base w sh bs v ⊣⊢
      BitFieldAt b o (Frac.split q).1 base w sh bs v ∗
      BitFieldAt b o (Frac.split q).2 base w sh bs v := by
  have h := BitFieldAt_frac_add (Frac.split_compat q) b o base w sh bs v
  rwa [Frac.split_add q] at h

theorem BitFieldAt_frac_half (b o : Nat) (base : CTy) (w sh : Nat)
    (bs : List MemByte) (v : Val) :
    BitFieldAt b o Frac.full base w sh bs v ⊣⊢
      BitFieldAt b o Frac.half base w sh bs v ∗
      BitFieldAt b o Frac.half base w sh bs v := by
  have h := BitFieldAt_frac_add Frac.half_compat b o base w sh bs v
  rwa [Frac.half_add_half] at h

/-- Bidirectional equivalence between `BitFieldAt` and `PointsToRaw` given pure side conditions. -/
theorem BitFieldAt_iff_raw {b o : Nat} {q : Frac} {base : CTy} {w sh raw : Nat}
    {bs : List MemByte} {v : Val} {k : IntKind}
    (hlen : bs.length = bfSpanBytes w sh)
    (hsh : sh < 8) (hw : 0 < w)
    (hk : base.intKind? = some k) (hfit : sh + w ≤ k.bits)
    (hdec : decodeLEBytes? bs = some raw)
    (hval : bitFieldVal base w (fieldBits raw w sh) = some v) :
    BitFieldAt b o q base w sh bs v ⊣⊢ PointsToRaw b o q bs := by
  apply Equiv.of_entails
  · exact pexists_elim fun _ => ppure_sep_left fun _ => Entails.refl _
  · exact pexists_intro raw
      (psep_pure_intro_left ⟨hlen, hsh, hw, ⟨k, hk, hfit⟩, hdec, hval⟩ (Entails.refl _))

/-- Concrete read of an arbitrary (including multi-byte!) bit-field directly from `PointsToRaw`
with ANY fractional permission `q`! -/
theorem PCMSt.readVal_bitField_raw {m : Mem} {tags : TypeEnv} {b o : Nat} {q : Frac}
    {base : CTy} {w sh raw : Nat} {bs : List MemByte} {k : IntKind}
    {R : PProp} {F : Heaplet}
    (hs : PCMSt m (PointsToRaw b o q bs ∗ R) F)
    (hlen : bs.length = bfSpanBytes w sh)
    (hsh : sh < 8) (hw : 0 < w)
    (hk : base.intKind? = some k) (hfit : sh + w ≤ k.bits)
    (hdec : decodeLEBytes? bs = some raw) :
    Sem.readVal tags m b (Int64.ofInt (o : Int)) (.bitField base w sh) =
      bitFieldVal base w (fieldBits raw w sh) := by
  have hne : 0 < bs.length := hlen ▸ bfSpanBytes_pos hw
  have hrb : m.readBytes b (Int64.ofInt (o : Int)) (bfSpanBytes w sh) = some bs := by
    rw [← hlen]; exact PCMSt.readBytes hs hne
  unfold Sem.readVal
  dsimp only [CTy.unqual]
  cases hu : base.unqual with
  | bool => unfold CTy.intKind? at hk; rw [hu] at hk; cases hk
  | _ =>
    simp only [Bool.false_eq_true, ↓reduceIte, hk, guard, hsh, hw, hfit, and_self, bind,
      Option.bind, pure]
    have hrb' : m.readBytes b (Int64.ofInt (o : Int)) ((sh + w + 7) / 8) = some bs := hrb
    rw [hrb']
    simp only
    have hdec' : Mem.decodeInt.go 0 0 bs = some raw := hdec
    rw [hdec']

/-- Concrete read of a `BitFieldAt` assertion succeeds with ANY fraction `q`! -/
theorem PCMSt.readVal_bitField {m : Mem} {tags : TypeEnv} {b o : Nat} {q : Frac}
    {base : CTy} {w sh : Nat} {bs : List MemByte} {v : Val}
    {R : PProp} {F : Heaplet}
    (hs : PCMSt m (BitFieldAt b o q base w sh bs v ∗ R) F) :
    Sem.readVal tags m b (Int64.ofInt (o : Int)) (.bitField base w sh) = some v := by
  have hs1 : PCMSt m (pexists fun raw =>
      ⌜bs.length = bfSpanBytes w sh ∧ sh < 8 ∧ 0 < w ∧
       (∃ k, base.intKind? = some k ∧ sh + w ≤ k.bits) ∧
       decodeLEBytes? bs = some raw ∧ bitFieldVal base w (fieldBits raw w sh) = some v⌝ ∗
      (PointsToRaw b o q bs ∗ R)) F := by
    refine hs.conseq ?_
    refine (psep_exists_left _ _).mp.trans (pexists_elim fun raw => ?_)
    exact pexists_intro raw (psep_assoc _ _ _).mp
  obtain ⟨h, ⟨raw, h1, h2, _, rfl, ⟨hp, rfl⟩, hRaw⟩, hH⟩ := hs1
  rw [Heaplet.op_empty_left] at hH
  obtain ⟨hlen, hsh, hw, ⟨k, hk, hfit⟩, hdec, hval⟩ := hp
  have hread := PCMSt.readVal_bitField_raw (tags := tags) ⟨h2, hRaw, hH⟩ hlen hsh hw hk hfit hdec
  exact hread.trans hval

theorem bitFieldBits_lt (base : CTy) (w : Nat) (iv : Int) (hw : 0 < w := by omega) :
    bitFieldBits base w iv < 2 ^ w := by
  unfold bitFieldBits
  cases base.unqual with
  | bool =>
    simp only [↓reduceIte]
    split
    · exact Nat.two_pow_pos w
    · have h2 : 2 ^ 1 ≤ 2 ^ w := Nat.pow_le_pow_right (by omega) hw
      omega
  | _ =>
    simp only [Bool.false_eq_true, ↓reduceIte]
    have hcast : ((2 ^ w : Nat) : Int) = (2 : Int) ^ w := by
      clear hw
      induction w with
      | zero => rfl
      | succ k ih => rw [Nat.pow_succ, Int.pow_succ, Int.natCast_mul, ih]; rfl
    have hpos : (0 : Int) < (2 : Int) ^ w := by
      rw [← hcast]; exact Int.natCast_pos.mpr (Nat.two_pow_pos w)
    have hlt : iv % ((2 : Int) ^ w) < (2 : Int) ^ w := Int.emod_lt_of_pos iv hpos
    have hnn : 0 ≤ iv % ((2 : Int) ^ w) := Int.emod_nonneg iv (Int.ne_of_gt hpos)
    rw [← hcast] at hlt
    omega

/-- Concrete write of an arbitrary (including multi-byte!) bit-field directly over `PointsToRaw`,
updating ONLY the `bfSpanBytes w sh` bytes `[o, o + n)` while automatically framing all other
bytes `R` (including sibling fields of the same struct block)! -/
theorem PCMSt.writeVal_bitField_raw {m : Mem} {b o : Nat} {bm : BlockMeta}
    {base : CTy} {w sh raw : Nat} {bs : List MemByte} {k kk : IntKind} {v : Val} {iv : Int}
    {R : PProp} {F : Heaplet}
    (hs : PCMSt m (BlockInfo b bm ∗ PointsToRaw b o Frac.full bs ∗ R) F)
    (hrw : bm.perm = .rw)
    (hlen : bs.length = bfSpanBytes w sh)
    (hsh : sh < 8) (hw : 0 < w)
    (hk : base.intKind? = some k) (hnc : base.isConst = false) (hfit : sh + w ≤ k.bits)
    (hdec : decodeLEBytes? bs = some raw)
    (hiv : valAsInt? v = some (kk, iv)) :
    let raw' := replaceFieldBits raw w sh (bitFieldBits base w iv)
    let bs' := encodeLEBytes (bfSpanBytes w sh) raw'
    ∃ m', Sem.writeVal m b (Int64.ofInt (o : Int)) (.bitField base w sh) v = some m' ∧
      decodeLEBytes? bs' = some raw' ∧
      PCMSt m' (BlockInfo b bm ∗ PointsToRaw b o Frac.full bs' ∗ R) F := by
  intro raw' bs'
  have hpos : 0 < bfSpanBytes w sh := bfSpanBytes_pos hw
  have hlen' : bs'.length = bs.length := by simp [bs', hlen]
  have hne' : 0 < bs'.length := by rw [hlen', hlen]; exact hpos
  have hrb : m.readBytes b (Int64.ofInt (o : Int)) (bfSpanBytes w sh) = some bs := by
    have hsRaw : PCMSt m (PointsToRaw b o Frac.full bs ∗ (BlockInfo b bm ∗ R)) F :=
      hs.conseq (by pcm_cancel)
    rw [← hlen]
    exact PCMSt.readBytes hsRaw (hlen ▸ hpos)
  have hlive : ∃ blk, m.blocks b = some blk := by
    unfold Mem.readBytes at hrb
    cases hb : m.blocks b with
    | none => simp [hb, bind, Option.bind] at hrb
    | some blk => exact ⟨blk, rfl⟩
  obtain ⟨blk, hblk⟩ := hlive
  obtain ⟨m', hwb, hs'⟩ := PCMSt.writeBytes hs hrw hlen' hne'
  have hgd : sh < 8 ∧ 0 < w ∧ sh + w ≤ k.bits := ⟨hsh, hw, hfit⟩
  have hwr : Sem.writeVal m b (Int64.ofInt (o : Int)) (.bitField base w sh) v = some m' := by
    unfold Sem.writeVal encodedBitField
    dsimp only [CTy.unqual]
    cases hu : base.unqual with
    | bool => unfold CTy.intKind? at hk; rw [hu] at hk; cases hk
    | _ =>
      simp only [CTy.isConst, Bool.not_false, Bool.false_eq_true, ↓reduceIte, guard_true, hblk,
        hk, hnc, hgd, hiv, bind, Option.bind, pure]
      have hrb' : m.readBytes b (Int64.ofInt (o : Int)) ((sh + w + 7) / 8) = some bs := hrb
      rw [hrb']
      simp only
      have hdec' : Mem.decodeInt.go 0 0 bs = some raw := hdec
      rw [hdec']
      exact hwb
  have hrawLt : raw < 2 ^ (8 * bfSpanBytes w sh) := by
    have h := decodeLEBytes?_lt hdec; rwa [hlen] at h
  have hraw'Lt : raw' < 2 ^ (8 * bfSpanBytes w sh) :=
    replaceFieldBits_lt hrawLt bfSpanBytes_bits_ge
  have hdec' : decodeLEBytes? bs' = some raw' := decodeLEBytes?_encodeLEBytes hraw'Lt
  exact ⟨m', hwr, hdec', hs'⟩

/-- Concrete write of a `BitFieldAt` at arbitrary shift `sh < 8` (including shifted multi-byte
bit-fields): updates the storage bytes and exact extracted value `cv` cleanly while framing `R`
untouched. -/
theorem PCMSt.writeVal_bitField {m : Mem} {b o : Nat} {bm : BlockMeta}
    {base : CTy} {w sh : Nat} {bs : List MemByte} {v vNew cv : Val}
    {kk : IntKind} {iv : Int} {R : PProp} {F : Heaplet}
    (hs : PCMSt m (BlockInfo b bm ∗ BitFieldAt b o Frac.full base w sh bs v ∗ R) F)
    (hrw : bm.perm = .rw)
    (hnc : base.isConst = false)
    (hiv : valAsInt? vNew = some (kk, iv))
    (hcv : bitFieldVal base w (bitFieldBits base w iv) = some cv) :
    ∃ bs' m', Sem.writeVal m b (Int64.ofInt (o : Int)) (.bitField base w sh) vNew = some m' ∧
      PCMSt m' (BlockInfo b bm ∗ BitFieldAt b o Frac.full base w sh bs' cv ∗ R) F := by
  have hs1 : PCMSt m (pexists fun raw =>
      ⌜bs.length = bfSpanBytes w sh ∧ sh < 8 ∧ 0 < w ∧
       (∃ k, base.intKind? = some k ∧ sh + w ≤ k.bits) ∧
       decodeLEBytes? bs = some raw ∧ bitFieldVal base w (fieldBits raw w sh) = some v⌝ ∗
      (BlockInfo b bm ∗ PointsToRaw b o Frac.full bs ∗ R)) F := by
    refine hs.conseq ?_
    refine (psep_mono_right (psep_exists_left _ _).mp).trans ?_
    refine (psep_exists_right _ _).mp.trans (pexists_elim fun raw => ?_)
    refine pexists_intro raw ?_
    refine (psep_mono_right (psep_assoc _ _ _).mp).trans ?_
    exact (psep_left_comm _ _ _).mp
  obtain ⟨_, ⟨raw, h1, h2, _, rfl, ⟨hp, rfl⟩, hBody⟩, hH⟩ := hs1
  rw [Heaplet.op_empty_left] at hH
  obtain ⟨hlen, hsh, hw, ⟨k, hk, hfit⟩, hdec, _⟩ := hp
  obtain ⟨m', hwr, hdec', hs'⟩ :=
    PCMSt.writeVal_bitField_raw ⟨h2, hBody, hH⟩ hrw hlen hsh hw hk hnc hfit hdec hiv
  let raw' := replaceFieldBits raw w sh (bitFieldBits base w iv)
  let bs' := encodeLEBytes (bfSpanBytes w sh) raw'
  have hfb' : fieldBits raw' w sh = bitFieldBits base w iv := by
    dsimp only [raw']
    rw [fieldBits_replaceFieldBits, Nat.mod_eq_of_lt (bitFieldBits_lt base w iv hw)]
  refine ⟨bs', m', hwr, hs'.conseq ?_⟩
  refine psep_mono_right (psep_mono_left ?_)
  exact (BitFieldAt_iff_raw (encodeLEBytes_length _ _) hsh hw hk hfit hdec' (hfb'.symm ▸ hcv)).mpr

/-- Backward-compatible specialization of `PCMSt.writeVal_bitField` at `sh = 0`. -/
theorem PCMSt.writeVal_bitField_sh0 {m : Mem} {b o : Nat} {bm : BlockMeta}
    {base : CTy} {w : Nat} {bs : List MemByte} {v vNew cv : Val}
    {kk : IntKind} {iv : Int} {R : PProp} {F : Heaplet}
    (hs : PCMSt m (BlockInfo b bm ∗ BitFieldAt b o Frac.full base w 0 bs v ∗ R) F)
    (hrw : bm.perm = .rw)
    (hnc : base.isConst = false)
    (hiv : valAsInt? vNew = some (kk, iv))
    (hcv : bitFieldVal base w (bitFieldBits base w iv) = some cv) :
    ∃ bs' m', Sem.writeVal m b (Int64.ofInt (o : Int)) (.bitField base w 0) vNew = some m' ∧
      PCMSt m' (BlockInfo b bm ∗ BitFieldAt b o Frac.full base w 0 bs' cv ∗ R) F :=
  PCMSt.writeVal_bitField hs hrw hnc hiv hcv

/-! ## 2. Recursive Composite Type Layout Compiler (`CLayout`, `compileLayout`) -/

/-- Recursive compiled LP64 type layout supporting scalars, multi-byte bit-fields,
embedded fixed-size arrays, named/anonymous structs (including arbitrary nesting),
and named/anonymous unions. -/
inductive CLayout where
  | scalar   (ty : CTy) (size align : Nat)
  | bitField (base : CTy) (width shift size align depth : Nat)
  | array    (elem : CLayout) (len size align depth : Nat)
  | struct   (size align depth : Nat) (fields : List (String × Nat × CTy × CLayout))
  | union    (size align depth : Nat) (variants : List (String × CTy × CLayout))
  deriving Inhabited

namespace CLayout

/-- Compiled `sizeof` in bytes. -/
def size : CLayout → Nat
  | .scalar _ sz _ => sz
  | .bitField _ _ _ sz _ _ => sz
  | .array _ _ sz _ _ => sz
  | .struct sz _ _ _ => sz
  | .union sz _ _ _ => sz

/-- Compiled `alignof` in bytes. -/
def align : CLayout → Nat
  | .scalar _ _ al => al
  | .bitField _ _ _ _ al _ => al
  | .array _ _ _ al _ => al
  | .struct _ al _ _ => al
  | .union _ al _ _ => al

/-- Tag-lookup nesting depth met while compiling this layout (checked against `env.length + 1`). -/
def depth : CLayout → Nat
  | .scalar _ _ _ => 0
  | .bitField _ _ _ _ _ d => d
  | .array _ _ _ _ d => d
  | .struct _ _ d _ => d
  | .union _ _ d _ => d

/-- Look up a named member `(byteOff, fieldCTy, fieldLayout)` in a struct or union layout. -/
def lookupField : CLayout → String → Option (Nat × CTy × CLayout)
  | .struct _ _ _ flds, target =>
    flds.findSome? fun (nm, off, fty, fl) => if nm == target then some (off, fty, fl) else none
  | .union _ _ _ vars, target =>
    vars.findSome? fun (nm, fty, fl) => if nm == target then some (0, fty, fl) else none
  | _, _ => none

end CLayout

/-- Compile a list of struct fields tracking end bit `bo`, alignment `al`, and nesting depth `d`,
mirroring `C99.sizeofStructFields` and `C99.findStructField` exactly. -/
def compileStructFields (rec : CTy → Option CLayout) :
    Nat → Nat → Nat → List (String × CTy) →
    Option (Nat × Nat × Nat × List (String × Nat × CTy × CLayout))
  | bo, al, d, [] => some (bo, al, d, [])
  | bo, al, d, (nm, fty) :: rest => do
    let fl ← rec fty
    let fa := max 1 fl.align
    let fsz := fl.size
    let start := memberBit bo (if fty.bitWidth?.isSome then fa else fsz) fa fty.bitWidth?
    let fty' := match fty with
      | .bitField t w _ => .bitField t w (start % 8)
      | t => t
    let fl' := match fty with
      | .bitField t w _ =>
        .bitField t w (start % 8) (((start % 8) + w + 7) / 8) fl.align fl.depth
      | _ => fl
    let nextBo := start + fty.bitWidth?.getD (8 * fsz)
    let nextAl := if nm == "" && fty.bitWidth?.isSome then al else max al fa
    let (endBo, finalAl, finalD, tl) ← compileStructFields rec nextBo nextAl (max d fl.depth) rest
    return (endBo, finalAl, finalD, (nm, start / 8, fty', fl') :: tl)

/-- Compile a list of union variants tracking maximum byte size `sz`, alignment `al`, and depth `d`,
mirroring `C99.sizeofUnionFields` and `C99.fieldLayout?` exactly. -/
def compileUnionFields (rec : CTy → Option CLayout) :
    Nat → Nat → Nat → List (String × CTy) →
    Option (Nat × Nat × Nat × List (String × CTy × CLayout))
  | sz, al, d, [] => some (sz, al, d, [])
  | sz, al, d, (nm, fty) :: rest => do
    let fl ← rec fty
    let fsz := match fty.bitWidth? with | some w => (w + 7) / 8 | none => fl.size
    let nextAl := if nm == "" && fty.bitWidth?.isSome then al else max al fl.align
    let (endSz, finalAl, finalD, tl) ← compileUnionFields rec (max sz fsz) nextAl (max d fl.depth) rest
    return (endSz, finalAl, finalD, (nm, fty, fl) :: tl)

/-- Computable recursive LP64 composite type layout compiler (`compileLayout`).
Supports scalars (`int`, `ptr`, `fnPtr`, `enum`), `const`/`typedef` qualifiers,
named and anonymous structs (arbitrary nesting), named and anonymous unions,
embedded fixed-size arrays, and arbitrary bit-fields! -/
def compileLayout (env : TypeEnv) : Nat → CTy → Option CLayout
  | 0, _ => none
  | fuel + 1, ty =>
    match ty.unqual with
    | .int k => some (.scalar ty k.bytes k.align)
    | .ptr _ => some (.scalar ty 8 8)
    | .fnPtr _ _ _ => some (.scalar ty 8 8)
    | .enumTy _ _ => some (.scalar ty 4 4)
    | .bitField base w sh => do
      let bl ← compileLayout env fuel base
      return .bitField base w sh ((sh + w + 7) / 8) bl.align bl.depth
    | .array elem (some n) => do
      let el ← compileLayout env fuel elem
      return .array el n (n * el.size) el.align el.depth
    | .structTy tag =>
      match env.lookup tag with
      | some (.structDef flds a) => do
        let (endBo, al, d, cflds) ← compileStructFields (compileLayout env fuel) 0 a 0 flds
        if 1 ≤ al then
          return .struct (alignUp ((endBo + 7) / 8) al) al (d + 1) cflds
        else none
      | _ => none
    | .anonStruct flds => do
      let (endBo, al, d, cflds) ← compileStructFields (compileLayout env fuel) 0 1 0 flds
      if 1 ≤ al then
        return .struct (alignUp ((endBo + 7) / 8) al) al d cflds
      else none
    | .unionTy tag =>
      match env.lookup tag with
      | some (.unionDef flds a) => do
        let (maxSz, al, d, cflds) ← compileUnionFields (compileLayout env fuel) 0 a 0 flds
        if 1 ≤ al then
          return .union (alignUp maxSz al) al (d + 1) cflds
        else none
      | _ => none
    | .anonUnion flds => do
      let (maxSz, al, d, cflds) ← compileUnionFields (compileLayout env fuel) 0 1 0 flds
      if 1 ≤ al then
        return .union (alignUp maxSz al) al d cflds
      else none
    | _ => none

/-! ### Soundness of `compileLayout` vs Trusted `sizeofTy`, `alignofTy`, and `fieldLayout?` -/

/-- Soundness predicate for a compiled layout `L` representing C type `ty` in `env`. -/
def LayoutSound (env : TypeEnv) (ty : CTy) (L : CLayout) : Prop :=
  1 ≤ L.align ∧
  (∀ n, L.depth ≤ n → sizeofAux env n ty = L.size ∧ alignofAux env n ty = L.align) ∧
  (L.depth ≤ env.length + 1 →
    ∀ fname foff fty fl, L.lookupField fname = some (foff, fty, fl) →
      fieldLayout? env ty fname = some (foff, fty) ∧
      sizeofTy env fty = fl.size ∧ alignofTy env fty = fl.align ∧ 1 ≤ fl.align)

private def RecSound (env : TypeEnv) (rec : CTy → Option CLayout) : Prop :=
  ∀ ty L, rec ty = some L → LayoutSound env ty L

private theorem sizeofAux_arr_eq (env : TypeEnv) (n : Nat) (el : CTy) (k : Nat) :
    sizeofAux env n (.array el (some k)) = k * sizeofAux env n el := by
  cases n <;> simp [sizeofAux]

private theorem alignofAux_arr_eq (env : TypeEnv) (n : Nat) (el : CTy) (k? : Option Nat) :
    alignofAux env n (.array el k?) = alignofAux env n el := by
  cases n <;> simp [alignofAux]

private theorem sizeofAux_bf_eq (env : TypeEnv) (n : Nat) (t : CTy) (w sh : Nat) :
    sizeofAux env n (.bitField t w sh) = (sh + w + 7) / 8 := by
  cases n <;> simp [sizeofAux]

private theorem alignofAux_bf_eq (env : TypeEnv) (n : Nat) (t : CTy) (w sh : Nat) :
    alignofAux env n (.bitField t w sh) = alignofAux env n t := by
  cases n <;> simp [alignofAux]

private theorem sizeofAux_struct_eq {env : TypeEnv} {tag : String} {flds : List (String × CTy)} {a : Nat}
    (ht : env.lookup tag = some (.structDef flds a)) (n : Nat) :
    sizeofAux env (n + 1) (.structTy tag) = sizeofStructFields env n 0 a flds := by
  simp [sizeofAux, ht]

private theorem alignofAux_struct_eq {env : TypeEnv} {tag : String} {flds : List (String × CTy)} {a : Nat}
    (ht : env.lookup tag = some (.structDef flds a)) (n : Nat) :
    alignofAux env (n + 1) (.structTy tag) = alignofFields env n flds a := by
  simp [alignofAux, ht]

private theorem sizeofAux_anonStruct_eq (env : TypeEnv) (n : Nat) (flds : List (String × CTy)) :
    sizeofAux env n (.anonStruct flds) = sizeofStructFields env n 0 1 flds := by
  cases n <;> simp [sizeofAux]

private theorem alignofAux_anonStruct_eq (env : TypeEnv) (n : Nat) (flds : List (String × CTy)) :
    alignofAux env n (.anonStruct flds) = alignofFields env n flds 1 := by
  cases n <;> simp [alignofAux]

private theorem sizeofAux_union_eq {env : TypeEnv} {tag : String} {flds : List (String × CTy)} {a : Nat}
    (ht : env.lookup tag = some (.unionDef flds a)) (n : Nat) :
    sizeofAux env (n + 1) (.unionTy tag) = sizeofUnionFields env n 0 a flds := by
  simp [sizeofAux, ht]

private theorem alignofAux_union_eq {env : TypeEnv} {tag : String} {flds : List (String × CTy)} {a : Nat}
    (ht : env.lookup tag = some (.unionDef flds a)) (n : Nat) :
    alignofAux env (n + 1) (.unionTy tag) = alignofFields env n flds a := by
  simp [alignofAux, ht]

private theorem sizeofAux_anonUnion_eq (env : TypeEnv) (n : Nat) (flds : List (String × CTy)) :
    sizeofAux env n (.anonUnion flds) = sizeofUnionFields env n 0 1 flds := by
  cases n <;> simp [sizeofAux]

private theorem alignofAux_anonUnion_eq (env : TypeEnv) (n : Nat) (flds : List (String × CTy)) :
    alignofAux env n (.anonUnion flds) = alignofFields env n flds 1 := by
  cases n <;> simp [alignofAux]

private theorem fieldLayout?_unqual (env : TypeEnv) (ty : CTy) (f : String) :
    fieldLayout? env ty.unqual f = fieldLayout? env ty f := by
  unfold fieldLayout?; rw [unqual_idemp]

private theorem fieldLayout?_anonUnion_cons (env : TypeEnv) (nm : String) (fty : CTy)
    (rest : List (String × CTy)) (target : String) :
    fieldLayout? env (.anonUnion ((nm, fty) :: rest)) target =
      if nm == target then some (0, fty) else fieldLayout? env (.anonUnion rest) target := by
  change (((nm, fty) :: rest).lookup target).map (0, ·) =
    if nm == target then some (0, fty) else (rest.lookup target).map (0, ·)
  by_cases h : target = nm
  · subst target; simp
  · simp [List.lookup_cons, beq_false_of_ne h, Ne.symm h]

private theorem compileStructFields_sound {env : TypeEnv} {rec : CTy → Option CLayout}
    (hrec : RecSound env rec) :
    ∀ (flds : List (String × CTy)) (bo al d endBo finalAl finalD : Nat)
      (cflds : List (String × Nat × CTy × CLayout)),
      compileStructFields rec bo al d flds = some (endBo, finalAl, finalD, cflds) →
      d ≤ finalD ∧
      (∀ n, finalD ≤ n →
        sizeofStructFields env n bo al flds = alignUp ((endBo + 7) / 8) finalAl ∧
        alignofFields env n flds al = finalAl) ∧
      (finalD ≤ env.length + 1 →
        ∀ fname foff fty fl,
          cflds.findSome? (fun (nm, off, t, l) => if nm == fname then some (off, t, l) else none) =
            some (foff, fty, fl) →
          findStructField env bo fname flds = some (foff, fty) ∧
          sizeofTy env fty = fl.size ∧ alignofTy env fty = fl.align ∧ 1 ≤ fl.align)
  | [], bo, al, d, endBo, finalAl, finalD, cflds, h => by
    simp only [compileStructFields, Option.some.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl, rfl, rfl⟩ := h
    exact ⟨Nat.le_refl _, fun _ _ => ⟨by simp [sizeofStructFields], by simp [alignofFields]⟩,
      fun _ _ _ _ _ hfind => by cases hfind⟩
  | (nm, fty) :: rest, bo, al, d, endBo, finalAl, finalD, cflds, h => by
    simp only [compileStructFields, bind, Option.bind_eq_some_iff, pure] at h
    obtain ⟨fl, hr, ⟨eB, fAl, fD, tl⟩, hrest, hEq⟩ := h
    simp only [Option.some.injEq, Prod.mk.injEq] at hEq
    obtain ⟨rfl, rfl, rfl, rfl⟩ := hEq
    obtain ⟨hal1, hszal, _⟩ := hrec fty fl hr
    obtain ⟨hdd, ihSz, ihFind⟩ := compileStructFields_sound hrec rest _ _ _ eB fAl fD tl hrest
    refine ⟨by omega, fun n hn => ?_, fun hdLe fname foff ftyOut flOut hfind => ?_⟩
    · obtain ⟨hs, ha⟩ := hszal n (by omega)
      obtain ⟨ih1, ih2⟩ := ihSz n hn
      rw [← ih1, ← ih2]
      exact ⟨by simp only [sizeofStructFields, hs, ha],
             by simp only [alignofFields, ha, Nat.max_eq_right hal1]⟩
    · obtain ⟨hs, ha⟩ := hszal (env.length + 1) (by omega)
      have hs' : sizeofTy env fty = fl.size := hs
      have ha' : alignofTy env fty = fl.align := ha
      simp only [List.findSome?_cons] at hfind
      by_cases hnm : nm == fname
      · simp only [hnm, ↓reduceIte, Option.some.injEq, Prod.mk.injEq] at hfind
        obtain ⟨rfl, rfl, rfl⟩ := hfind
        refine ⟨?_, ?_, ?_, ?_⟩
        · unfold findStructField
          simp only [hs', ha', hnm, ↓reduceIte]
          rfl
        · cases fty with
          | bitField t w sh => simp only [sizeofTy, sizeofAux_bf_eq, CLayout.size]
          | _ => exact hs'
        · cases fty with
          | bitField t w sh =>
            have ha0 : alignofAux env (env.length + 1) (.bitField t w sh) = fl.align := ha'
            simpa [alignofTy, alignofAux_bf_eq, CLayout.align] using ha0
          | _ => exact ha'
        · cases fty <;> exact hal1
      · simp only [hnm, Bool.false_eq_true, ↓reduceIte] at hfind
        obtain ⟨hfindRest, hszRest, halRest, hal1Rest⟩ := ihFind hdLe fname foff ftyOut flOut hfind
        refine ⟨?_, hszRest, halRest, hal1Rest⟩
        unfold findStructField
        simp only [hs', ha', hnm, Bool.false_eq_true, ↓reduceIte]
        exact hfindRest

private theorem compileUnionFields_sound {env : TypeEnv} {rec : CTy → Option CLayout}
    (hrec : RecSound env rec) :
    ∀ (flds : List (String × CTy)) (sz al d endSz finalAl finalD : Nat)
      (cflds : List (String × CTy × CLayout)),
      compileUnionFields rec sz al d flds = some (endSz, finalAl, finalD, cflds) →
      d ≤ finalD ∧
      (∀ n, finalD ≤ n →
        sizeofUnionFields env n sz al flds = alignUp endSz finalAl ∧
        alignofFields env n flds al = finalAl) ∧
      (finalD ≤ env.length + 1 →
        ∀ fname foff fty fl,
          cflds.findSome? (fun (nm, t, l) => if nm == fname then some (0, t, l) else none) =
            some (foff, fty, fl) →
          fieldLayout? env (.anonUnion flds) fname = some (foff, fty) ∧
          sizeofTy env fty = fl.size ∧ alignofTy env fty = fl.align ∧ 1 ≤ fl.align)
  | [], sz, al, d, endSz, finalAl, finalD, cflds, h => by
    simp only [compileUnionFields, Option.some.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl, rfl, rfl⟩ := h
    exact ⟨Nat.le_refl _, fun _ _ => ⟨by simp [sizeofUnionFields], by simp [alignofFields]⟩,
      fun _ _ _ _ _ hfind => by cases hfind⟩
  | (nm, fty) :: rest, sz, al, d, endSz, finalAl, finalD, cflds, h => by
    simp only [compileUnionFields, bind, Option.bind_eq_some_iff, pure] at h
    obtain ⟨fl, hr, ⟨eS, fAl, fD, tl⟩, hrest, hEq⟩ := h
    simp only [Option.some.injEq, Prod.mk.injEq] at hEq
    obtain ⟨rfl, rfl, rfl, rfl⟩ := hEq
    obtain ⟨hal1, hszal, _⟩ := hrec fty fl hr
    obtain ⟨hdd, ihSz, ihFind⟩ := compileUnionFields_sound hrec rest _ _ _ eS fAl fD tl hrest
    refine ⟨by omega, fun n hn => ?_, fun hdLe fname foff ftyOut flOut hfind => ?_⟩
    · obtain ⟨hs, ha⟩ := hszal n (by omega)
      obtain ⟨ih1, ih2⟩ := ihSz n hn
      rw [← ih1, ← ih2]
      refine ⟨?_, by simp only [alignofFields, ha]⟩
      cases hbw : fty.bitWidth? with
      | none => simp only [sizeofUnionFields, hbw, hs, ha]
      | some w => simp only [sizeofUnionFields, hbw, ha]
    · obtain ⟨hs, ha⟩ := hszal (env.length + 1) (by omega)
      simp only [List.findSome?_cons] at hfind
      rw [fieldLayout?_anonUnion_cons]
      by_cases hnm : nm == fname
      · simp only [hnm, ↓reduceIte, Option.some.injEq, Prod.mk.injEq] at hfind ⊢
        obtain ⟨rfl, rfl, rfl⟩ := hfind
        exact ⟨⟨rfl, rfl⟩, hs, ha, hal1⟩
      · simp only [hnm, Bool.false_eq_true, ↓reduceIte] at hfind ⊢
        exact ihFind hdLe fname foff ftyOut flOut hfind

/-- Master soundness theorem for `compileLayout`: every successfully compiled `CLayout`
agrees identically with trusted `sizeofAux`, `alignofAux`, and `fieldLayout?`! -/
theorem compileLayout_sound (env : TypeEnv) : ∀ fuel, RecSound env (compileLayout env fuel)
  | 0 => fun _ _ h => by simp [compileLayout] at h
  | fuel + 1 => fun ty L h => by
    have ih := compileLayout_sound env fuel
    suffices hmain : LayoutSound env ty.unqual L by
      obtain ⟨hal1, hszal, hfl⟩ := hmain
      refine ⟨hal1, fun n hn => ?_, fun hd fname foff fty fl hlu => ?_⟩
      · rw [← sizeofAux_unqual, ← alignofAux_unqual]
        exact hszal n hn
      · rw [← fieldLayout?_unqual]
        exact hfl hd fname foff fty fl hlu
    rw [compileLayout] at h
    cases hu : ty.unqual with
    | int k =>
      simp only [hu, Option.some.injEq] at h; subst h
      exact ⟨by simp only [CLayout.align]; cases k <;> decide,
        fun n _ => ⟨by cases n <;> simp [sizeofAux, CLayout.size], by cases n <;> simp [alignofAux, CLayout.align]⟩,
        fun _ _ _ _ _ hlu => by simp [CLayout.lookupField] at hlu⟩
    | ptr el =>
      simp only [hu, Option.some.injEq] at h; subst h
      exact ⟨by simp only [CLayout.align]; decide,
        fun n _ => ⟨by cases n <;> simp [sizeofAux, CLayout.size], by cases n <;> simp [alignofAux, CLayout.align]⟩,
        fun _ _ _ _ _ hlu => by simp [CLayout.lookupField] at hlu⟩
    | fnPtr r ps va =>
      simp only [hu, Option.some.injEq] at h; subst h
      exact ⟨by simp only [CLayout.align]; decide,
        fun n _ => ⟨by cases n <;> simp [sizeofAux, CLayout.size], by cases n <;> simp [alignofAux, CLayout.align]⟩,
        fun _ _ _ _ _ hlu => by simp [CLayout.lookupField] at hlu⟩
    | enumTy tag u =>
      simp only [hu, Option.some.injEq] at h; subst h
      exact ⟨by simp only [CLayout.align]; decide,
        fun n _ => ⟨by cases n <;> simp [sizeofAux, CLayout.size], by cases n <;> simp [alignofAux, CLayout.align]⟩,
        fun _ _ _ _ _ hlu => by simp [CLayout.lookupField] at hlu⟩
    | bitField base w sh =>
      simp only [hu, bind, Option.bind, pure] at h
      cases hb : compileLayout env fuel base with
      | none => simp [hb] at h
      | some bl =>
        simp only [hb, Option.some.injEq] at h; subst h
        obtain ⟨hal1, hszal, _⟩ := ih base bl hb
        exact ⟨hal1,
          fun n hn => ⟨sizeofAux_bf_eq env n base w sh, (alignofAux_bf_eq env n base w sh).trans (hszal n hn).2⟩,
          fun _ _ _ _ _ hlu => by simp [CLayout.lookupField] at hlu⟩
    | array el len? =>
      cases len? with
      | none => simp [hu] at h
      | some k =>
        simp only [hu, bind, Option.bind, pure] at h
        cases he : compileLayout env fuel el with
        | none => simp [he] at h
        | some elL =>
          simp only [he, Option.some.injEq] at h; subst h
          obtain ⟨hal1, hszal, _⟩ := ih el elL he
          exact ⟨hal1,
            fun n hn => ⟨by rw [sizeofAux_arr_eq, (hszal n hn).1]; rfl,
                         by rw [alignofAux_arr_eq, (hszal n hn).2]; rfl⟩,
            fun _ _ _ _ _ hlu => by simp [CLayout.lookupField] at hlu⟩
    | structTy tag =>
      simp only [hu] at h
      cases hl : env.lookup tag with
      | none => simp [hl] at h
      | some td =>
        cases td with
        | structDef flds a =>
          simp only [hl, bind, Option.bind, pure] at h
          cases hf : compileStructFields (compileLayout env fuel) 0 a 0 flds with
          | none => simp [hf] at h
          | some res =>
            obtain ⟨eB, al, d, cflds⟩ := res
            simp only [hf] at h
            by_cases hal : 1 ≤ al
            · simp only [hal, ↓reduceIte, Option.some.injEq] at h; subst h
              obtain ⟨_, hfSz, hfFind⟩ := compileStructFields_sound ih flds 0 a 0 eB al d cflds hf
              refine ⟨hal, fun n hn => ?_, fun hd fname foff fty fl hlu => ?_⟩
              · simp only [CLayout.depth] at hn
                obtain ⟨n', rfl⟩ : ∃ n', n = n' + 1 := ⟨n - 1, by omega⟩
                obtain ⟨h1, h2⟩ := hfSz n' (by omega)
                exact ⟨(sizeofAux_struct_eq hl n').trans h1, (alignofAux_struct_eq hl n').trans h2⟩
              · simp only [CLayout.depth] at hd
                simp only [CLayout.lookupField] at hlu
                obtain ⟨hfind, hsz, hal', hal1'⟩ := hfFind (by omega) fname foff fty fl hlu
                refine ⟨?_, hsz, hal', hal1'⟩
                simp only [fieldLayout?, CTy.unqual, hl]; exact hfind
            · simp [hal] at h
        | _ => simp [hl] at h
    | anonStruct flds =>
      simp only [hu, bind, Option.bind, pure] at h
      cases hf : compileStructFields (compileLayout env fuel) 0 1 0 flds with
      | none => simp [hf] at h
      | some res =>
        obtain ⟨eB, al, d, cflds⟩ := res
        simp only [hf] at h
        by_cases hal : 1 ≤ al
        · simp only [hal, ↓reduceIte, Option.some.injEq] at h; subst h
          obtain ⟨_, hfSz, hfFind⟩ := compileStructFields_sound ih flds 0 1 0 eB al d cflds hf
          refine ⟨hal, fun n hn => ?_, fun hd fname foff fty fl hlu => ?_⟩
          · obtain ⟨h1, h2⟩ := hfSz n hn
            exact ⟨(sizeofAux_anonStruct_eq env n flds).trans h1,
                   (alignofAux_anonStruct_eq env n flds).trans h2⟩
          · simp only [CLayout.lookupField] at hlu
            obtain ⟨hfind, hsz, hal', hal1'⟩ := hfFind hd fname foff fty fl hlu
            refine ⟨?_, hsz, hal', hal1'⟩
            simp only [fieldLayout?, CTy.unqual]; exact hfind
        · simp [hal] at h
    | unionTy tag =>
      simp only [hu] at h
      cases hl : env.lookup tag with
      | none => simp [hl] at h
      | some td =>
        cases td with
        | unionDef flds a =>
          simp only [hl, bind, Option.bind, pure] at h
          cases hf : compileUnionFields (compileLayout env fuel) 0 a 0 flds with
          | none => simp [hf] at h
          | some res =>
            obtain ⟨mS, al, d, cflds⟩ := res
            simp only [hf] at h
            by_cases hal : 1 ≤ al
            · simp only [hal, ↓reduceIte, Option.some.injEq] at h; subst h
              obtain ⟨_, hfSz, hfFind⟩ := compileUnionFields_sound ih flds 0 a 0 mS al d cflds hf
              refine ⟨hal, fun n hn => ?_, fun hd fname foff fty fl hlu => ?_⟩
              · simp only [CLayout.depth] at hn
                obtain ⟨n', rfl⟩ : ∃ n', n = n' + 1 := ⟨n - 1, by omega⟩
                obtain ⟨h1, h2⟩ := hfSz n' (by omega)
                exact ⟨(sizeofAux_union_eq hl n').trans h1, (alignofAux_union_eq hl n').trans h2⟩
              · simp only [CLayout.depth] at hd
                simp only [CLayout.lookupField] at hlu
                obtain ⟨hfind, hsz, hal', hal1'⟩ := hfFind (by omega) fname foff fty fl hlu
                refine ⟨?_, hsz, hal', hal1'⟩
                simp only [fieldLayout?, CTy.unqual, hl] at hfind ⊢; exact hfind
            · simp [hal] at h
        | _ => simp [hl] at h
    | anonUnion flds =>
      simp only [hu, bind, Option.bind, pure] at h
      cases hf : compileUnionFields (compileLayout env fuel) 0 1 0 flds with
      | none => simp [hf] at h
      | some res =>
        obtain ⟨mS, al, d, cflds⟩ := res
        simp only [hf] at h
        by_cases hal : 1 ≤ al
        · simp only [hal, ↓reduceIte, Option.some.injEq] at h; subst h
          obtain ⟨_, hfSz, hfFind⟩ := compileUnionFields_sound ih flds 0 1 0 mS al d cflds hf
          refine ⟨hal, fun n hn => ?_, fun hd fname foff fty fl hlu => ?_⟩
          · obtain ⟨h1, h2⟩ := hfSz n hn
            exact ⟨(sizeofAux_anonUnion_eq env n flds).trans h1,
                   (alignofAux_anonUnion_eq env n flds).trans h2⟩
          · simp only [CLayout.lookupField] at hlu
            exact hfFind hd fname foff fty fl hlu
        · simp [hal] at h
    | _ => simp [hu] at h

/-- Link `compileLayout` directly to trusted `sizeofTy` and `alignofTy`. -/
theorem compileLayout_size_align {env : TypeEnv} {fuel : Nat} {ty : CTy} {L : CLayout}
    (h : compileLayout env fuel ty = some L)
    (hd : L.depth ≤ env.length + 1) :
    sizeofTy env ty = L.size ∧ alignofTy env ty = L.align ∧ 1 ≤ L.align := by
  obtain ⟨hal1, hszal, _⟩ := compileLayout_sound env fuel ty L h
  obtain ⟨hs, ha⟩ := hszal (env.length + 1) hd
  exact ⟨hs, ha, hal1⟩

theorem compileLayout_sizeofTy {env : TypeEnv} {fuel : Nat} {ty : CTy} {L : CLayout}
    (h : compileLayout env fuel ty = some L) (hd : L.depth ≤ env.length + 1) :
    sizeofTy env ty = L.size :=
  (compileLayout_size_align h hd).1

theorem compileLayout_alignofTy {env : TypeEnv} {fuel : Nat} {ty : CTy} {L : CLayout}
    (h : compileLayout env fuel ty = some L) (hd : L.depth ≤ env.length + 1) :
    alignofTy env ty = L.align :=
  (compileLayout_size_align h hd).2.1

/-- Link `compileLayout` directly to trusted `fieldLayout?` (for structs, anonStructs,
unions, and anonUnions, including nested fields and bit-fields). -/
theorem compileLayout_fieldLayout? {env : TypeEnv} {fuel : Nat} {ty : CTy} {L : CLayout}
    {fname : String} {foff : Nat} {fty : CTy} {fl : CLayout}
    (h : compileLayout env fuel ty = some L)
    (hd : L.depth ≤ env.length + 1)
    (hlu : L.lookupField fname = some (foff, fty, fl)) :
    fieldLayout? env ty fname = some (foff, fty) ∧
    sizeofTy env fty = fl.size ∧ alignofTy env fty = fl.align := by
  obtain ⟨_, _, hfl⟩ := compileLayout_sound env fuel ty L h
  obtain ⟨h1, h2, h3, _⟩ := hfl hd fname foff fty fl hlu
  exact ⟨h1, h2, h3⟩

/-! ## 3. Spatial Interpretation (`CVal`, `CLayout.toPProp`), Magic-Wand Focus & Union Views -/

/-- Recursive value tree matching a compiled `CLayout`. -/
inductive CVal where
  | scalar      (v : Val)
  | bitField    (bs : List MemByte) (v : Val)
  | array       (elems : List CVal)
  | struct      (fields : List (String × CVal))
  | unionActive (variant : String) (val : CVal) (pad : List MemByte := [])
  | raw         (bs : List MemByte)
  | uninit      (n : Nat)

mutual
/-- Spatial representation predicate interpreting a compiled `CLayout` at `(b, o)` with
fraction `q` and composite value tree `cv`. -/
def CLayout.toPProp (tags : TypeEnv) (b : BlockId) (o : Nat) (q : Frac) :
    CLayout → CVal → PProp
  | _, .raw bs => PointsToRaw b o q bs
  | _, .uninit n => UninitFrac b o q n
  | .scalar ty _ _, .scalar v => PointsTo tags b o q ty v
  | .bitField base w sh _ _ _, .bitField bs v => BitFieldAt b o q base w sh bs v
  | .array el _ _ _ _, .array elems => CLayout.arrayToPProp tags b o q el elems
  | .struct _ _ _ flds, .struct vals => CLayout.structToPProp tags b o q flds vals
  | .union _ _ _ variants, .unionActive vname val pad =>
    match variants.lookup vname with
    | some (_, vl) => vl.toPProp tags b o q val ∗ PointsToRaw b (o + vl.size) q pad
    | none => ⌜False⌝
  | _, _ => ⌜False⌝

/-- Element-wise spatial interpretation for an embedded array of arbitrary `CLayout`. -/
def CLayout.arrayToPProp (tags : TypeEnv) (b : BlockId) (o : Nat) (q : Frac)
    (el : CLayout) : List CVal → PProp
  | [] => pemp
  | v :: rest => el.toPProp tags b o q v ∗ CLayout.arrayToPProp tags b (o + el.size) q el rest

/-- Field-wise spatial interpretation for a compiled struct layout. -/
def CLayout.structToPProp (tags : TypeEnv) (b : BlockId) (o : Nat) (q : Frac) :
    List (String × Nat × CTy × CLayout) → List (String × CVal) → PProp
  | [], [] => pemp
  | (nm, foff, _, fl) :: frest, (vnm, fv) :: vrest =>
    if nm == vnm then
      fl.toPProp tags b (o + foff) q fv ∗ CLayout.structToPProp tags b o q frest vrest
    else ⌜False⌝
  | _, _ => ⌜False⌝
end

@[simp] theorem CLayout.arrayToPProp_nil (tags : TypeEnv) (b o : Nat) (q : Frac) (el : CLayout) :
    CLayout.arrayToPProp tags b o q el [] = pemp := rfl

@[simp] theorem CLayout.arrayToPProp_cons (tags : TypeEnv) (b o : Nat) (q : Frac)
    (el : CLayout) (v : CVal) (rest : List CVal) :
    CLayout.arrayToPProp tags b o q el (v :: rest) =
      el.toPProp tags b o q v ∗ CLayout.arrayToPProp tags b (o + el.size) q el rest := rfl

@[simp] theorem CLayout.structToPProp_nil (tags : TypeEnv) (b o : Nat) (q : Frac) :
    CLayout.structToPProp tags b o q [] [] = pemp := rfl

@[simp] theorem CLayout.structToPProp_cons_eq (tags : TypeEnv) (b o : Nat) (q : Frac)
    (nm : String) (foff : Nat) (fty : CTy) (fl : CLayout) (fv : CVal)
    (frest : List (String × Nat × CTy × CLayout)) (vrest : List (String × CVal)) :
    CLayout.structToPProp tags b o q ((nm, foff, fty, fl) :: frest) ((nm, fv) :: vrest) =
      fl.toPProp tags b (o + foff) q fv ∗ CLayout.structToPProp tags b o q frest vrest := by
  simp [CLayout.structToPProp]

/-! ### Magic-Wand Borrow / Focus Combinators on `CLayout.toPProp` -/

/-- Find a named field `(foff, fty, fl, fv)` paired across compiled struct layout and `CVal` list. -/
def findCompiledField :
    List (String × Nat × CTy × CLayout) → List (String × CVal) → String →
    Option (Nat × CTy × CLayout × CVal)
  | (nm, foff, fty, fl) :: frest, (vnm, fv) :: vrest, target =>
    if nm == vnm then
      if nm == target then some (foff, fty, fl, fv)
      else findCompiledField frest vrest target
    else none
  | _, _, _ => none

/-- Update the value of a named field inside a `CVal.struct` field list. -/
def updateCValField : List (String × CVal) → String → CVal → List (String × CVal)
  | [], _, _ => []
  | (nm, fv) :: rest, target, fv' =>
    if nm == target then (nm, fv') :: rest else (nm, fv) :: updateCValField rest target fv'

/-- Focus any struct field `fname` of `CLayout.structToPProp`, returning a `-∗` wand that
reassembles the full struct with `updateCValField vals fname fv'`. -/
theorem CLayout.structToPProp_focus_wand {tags : TypeEnv} {b o : Nat} {q : Frac}
    {flds : List (String × Nat × CTy × CLayout)} {vals : List (String × CVal)}
    {fname : String} {foff : Nat} {fty : CTy} {fl : CLayout} {fv : CVal}
    (hfind : findCompiledField flds vals fname = some (foff, fty, fl, fv)) :
    CLayout.structToPProp tags b o q flds vals ⊢
      fl.toPProp tags b (o + foff) q fv ∗
      pforall fun fv' =>
        fl.toPProp tags b (o + foff) q fv' -∗
        CLayout.structToPProp tags b o q flds (updateCValField vals fname fv') := by
  induction flds generalizing vals with
  | nil => cases vals <;> simp [findCompiledField] at hfind
  | cons fentry frest ih =>
    obtain ⟨nm, off, fty0, fl0⟩ := fentry
    cases vals with
    | nil => simp [findCompiledField] at hfind
    | cons ventry vrest =>
      obtain ⟨vnm, fv0⟩ := ventry
      simp only [findCompiledField] at hfind
      cases heq : (nm == vnm) with
      | false => simp [heq] at hfind
      | true =>
        have hnmv : nm = vnm := by simpa using heq
        subst hnmv
        simp only [heq, ↓reduceIte] at hfind
        by_cases htgt : nm == fname
        · simp only [htgt, ↓reduceIte, Option.some.injEq, Prod.mk.injEq] at hfind
          obtain ⟨rfl, rfl, rfl, rfl⟩ := hfind
          simp only [CLayout.structToPProp_cons_eq, updateCValField, htgt, ↓reduceIte]
          refine psep_mono_right (pforall_intro fun fv' => pwand_intro ?_)
          exact (psep_comm _ _).mp
        · simp only [htgt, Bool.false_eq_true, ↓reduceIte] at hfind
          simp only [CLayout.structToPProp_cons_eq, updateCValField, htgt, Bool.false_eq_true, ↓reduceIte]
          have hsub := ih hfind
          refine (psep_mono_right hsub).trans ?_
          refine (psep_left_comm _ _ _).mp.trans ?_
          refine psep_mono_right ?_
          refine (psep_comm _ _).mp.trans ?_
          refine pforall_intro fun fv' => pwand_intro ?_
          calc ((pforall fun w => fl.toPProp tags b (o + foff) q w -∗
                  CLayout.structToPProp tags b o q frest (updateCValField vrest fname w)) ∗
                fl0.toPProp tags b (o + off) q fv0) ∗ fl.toPProp tags b (o + foff) q fv'
              ⊢ (fl0.toPProp tags b (o + off) q fv0 ∗
                  pforall fun w => fl.toPProp tags b (o + foff) q w -∗
                    CLayout.structToPProp tags b o q frest (updateCValField vrest fname w)) ∗
                  fl.toPProp tags b (o + foff) q fv' := psep_mono_left (psep_comm _ _).mp
            _ ⊢ fl0.toPProp tags b (o + off) q fv0 ∗
                  ((pforall fun w => fl.toPProp tags b (o + foff) q w -∗
                      CLayout.structToPProp tags b o q frest (updateCValField vrest fname w)) ∗
                    fl.toPProp tags b (o + foff) q fv') := (psep_assoc _ _ _).mp
            _ ⊢ fl0.toPProp tags b (o + off) q fv0 ∗
                  ((fl.toPProp tags b (o + foff) q fv' -∗
                      CLayout.structToPProp tags b o q frest (updateCValField vrest fname fv')) ∗
                    fl.toPProp tags b (o + foff) q fv') := psep_mono_right (psep_mono_left (pforall_elim fv'))
            _ ⊢ fl0.toPProp tags b (o + off) q fv0 ∗
                  CLayout.structToPProp tags b o q frest (updateCValField vrest fname fv') :=
                  psep_mono_right (pwand_mp _ _)

/-- Struct-level field focus with magic-wand restoration. -/
theorem CLayout.struct_focus_wand {tags : TypeEnv} {b o : Nat} {q : Frac}
    {sz al d : Nat} {flds : List (String × Nat × CTy × CLayout)} {vals : List (String × CVal)}
    {fname : String} {foff : Nat} {fty : CTy} {fl : CLayout} {fv : CVal}
    (hfind : findCompiledField flds vals fname = some (foff, fty, fl, fv)) :
    (CLayout.struct sz al d flds).toPProp tags b o q (.struct vals) ⊢
      fl.toPProp tags b (o + foff) q fv ∗
      pforall fun fv' =>
        fl.toPProp tags b (o + foff) q fv' -∗
        (CLayout.struct sz al d flds).toPProp tags b o q (.struct (updateCValField vals fname fv')) :=
  CLayout.structToPProp_focus_wand hfind

/-- Embedded array element focus with magic-wand restoration (works for arbitrary element layouts,
including arrays of structs, unions, or nested arrays!). -/
theorem CLayout.array_focus_wand {tags : TypeEnv} {b o : Nat} {q : Frac}
    {el : CLayout} {len sz al d : Nat} {elems : List CVal} {i : Nat}
    (hi : i < elems.length) :
    (CLayout.array el len sz al d).toPProp tags b o q (.array elems) ⊢
      el.toPProp tags b (o + i * el.size) q elems[i] ∗
      pforall fun v' =>
        el.toPProp tags b (o + i * el.size) q v' -∗
        (CLayout.array el len sz al d).toPProp tags b o q (.array (elems.set i v')) := by
  change CLayout.arrayToPProp tags b o q el elems ⊢ _
  induction elems generalizing o i with
  | nil => simp at hi
  | cons v rest ih =>
    cases i with
    | zero =>
      simp only [Nat.zero_mul, Nat.add_zero, List.getElem_cons_zero, List.set_cons_zero,
        CLayout.arrayToPProp_cons, CLayout.toPProp]
      refine psep_mono_right (pforall_intro fun v' => pwand_intro ?_)
      exact (psep_comm _ _).mp
    | succ k =>
      simp only [List.getElem_cons_succ, List.set_cons_succ, CLayout.arrayToPProp_cons, CLayout.toPProp]
      have hk : k < rest.length := Nat.lt_of_succ_lt_succ hi
      have hidx : o + el.size + k * el.size = o + (k + 1) * el.size := by
        rw [Nat.add_mul, Nat.one_mul]; omega
      have hsub := ih (o := o + el.size) hk
      rw [hidx] at hsub
      refine (psep_mono_right hsub).trans ?_
      refine (psep_left_comm _ _ _).mp.trans ?_
      refine psep_mono_right ?_
      refine (psep_comm _ _).mp.trans ?_
      refine pforall_intro fun v' => pwand_intro ?_
      calc ((pforall fun w => el.toPProp tags b (o + (k + 1) * el.size) q w -∗
              CLayout.arrayToPProp tags b (o + el.size) q el (rest.set k w)) ∗
            el.toPProp tags b o q v) ∗ el.toPProp tags b (o + (k + 1) * el.size) q v'
          ⊢ (el.toPProp tags b o q v ∗
              pforall fun w => el.toPProp tags b (o + (k + 1) * el.size) q w -∗
                CLayout.arrayToPProp tags b (o + el.size) q el (rest.set k w)) ∗
              el.toPProp tags b (o + (k + 1) * el.size) q v' := psep_mono_left (psep_comm _ _).mp
        _ ⊢ el.toPProp tags b o q v ∗
              ((pforall fun w => el.toPProp tags b (o + (k + 1) * el.size) q w -∗
                  CLayout.arrayToPProp tags b (o + el.size) q el (rest.set k w)) ∗
                el.toPProp tags b (o + (k + 1) * el.size) q v') := (psep_assoc _ _ _).mp
        _ ⊢ el.toPProp tags b o q v ∗
              ((el.toPProp tags b (o + (k + 1) * el.size) q v' -∗
                  CLayout.arrayToPProp tags b (o + el.size) q el (rest.set k v')) ∗
                el.toPProp tags b (o + (k + 1) * el.size) q v') :=
              psep_mono_right (psep_mono_left (pforall_elim v'))
        _ ⊢ el.toPProp tags b o q v ∗ CLayout.arrayToPProp tags b (o + el.size) q el (rest.set k v') :=
              psep_mono_right (pwand_mp _ _)

/-- Focus the active variant of a union with a magic-wand restoration token. -/
theorem CLayout.union_focus_wand {tags : TypeEnv} {b o : Nat} {q : Frac}
    {sz al d : Nat} {variants : List (String × CTy × CLayout)}
    {vname : String} {vty : CTy} {vl : CLayout} {val : CVal} {pad : List MemByte}
    (hlu : variants.lookup vname = some (vty, vl)) :
    (CLayout.union sz al d variants).toPProp tags b o q (.unionActive vname val pad) ⊢
      vl.toPProp tags b o q val ∗
      pforall fun val' =>
        vl.toPProp tags b o q val' -∗
        (CLayout.union sz al d variants).toPProp tags b o q (.unionActive vname val' pad) := by
  simp only [CLayout.toPProp, hlu]
  refine psep_mono_right (pforall_intro fun val' => pwand_intro ?_)
  exact (psep_comm _ _).mp

/-- Bidirectional union view switch between two scalar variants with identical byte encoding
(e.g., `s->u.freq` (`u16`) ↔ `s->u.code` (`u16`), or `u16` ↔ `i16`, or `u32` ↔ `i32`). -/
theorem CLayout.union_switch_scalar {tags : TypeEnv} {b o : Nat} {bm : BlockMeta} {q : Frac}
    {sz al d : Nat} {variants : List (String × CTy × CLayout)}
    {nm1 nm2 : String} {ty1 ty2 : CTy} {sz1 al1 sz2 al2 : Nat}
    {v1 v2 : Val} {bs pad : List MemByte}
    (hlu1 : variants.lookup nm1 = some (ty1, .scalar ty1 sz1 al1))
    (hlu2 : variants.lookup nm2 = some (ty2, .scalar ty2 sz2 al2))
    (hszEq : sz1 = sz2)
    (henc1 : encodeTyped? ty1 v1 = some bs)
    (henc2 : encodeTyped? ty2 v2 = some bs)
    (hal1 : (bm.baseAddr.toNat + o) % alignofTy tags ty1 = 0)
    (hal2 : (bm.baseAddr.toNat + o) % alignofTy tags ty2 = 0)
    (hbound : o + bs.length ≤ bm.size) :
    BlockInfo b bm ∗
      (CLayout.union sz al d variants).toPProp tags b o q (.unionActive nm1 (.scalar v1) pad)
    ⊣⊢
    BlockInfo b bm ∗
      (CLayout.union sz al d variants).toPProp tags b o q (.unionActive nm2 (.scalar v2) pad) := by
  simp only [CLayout.toPProp, hlu1, hlu2, CLayout.size, hszEq]
  have heq1 := PointsTo_iff_raw henc1 hal1 hbound (b := b) (q := q)
  have heq2 := PointsTo_iff_raw henc2 hal2 hbound (b := b) (q := q)
  calc BlockInfo b bm ∗ (PointsTo tags b o q ty1 v1 ∗ PointsToRaw b (o + sz2) q pad)
      ⊣⊢ (BlockInfo b bm ∗ PointsTo tags b o q ty1 v1) ∗ PointsToRaw b (o + sz2) q pad :=
          (psep_assoc _ _ _).symm
    _ ⊣⊢ (BlockInfo b bm ∗ PointsToRaw b o q bs) ∗ PointsToRaw b (o + sz2) q pad :=
          psep_congr heq1 (Equiv.refl _)
    _ ⊣⊢ (BlockInfo b bm ∗ PointsTo tags b o q ty2 v2) ∗ PointsToRaw b (o + sz2) q pad :=
          psep_congr heq2.symm (Equiv.refl _)
    _ ⊣⊢ BlockInfo b bm ∗ (PointsTo tags b o q ty2 v2 ∗ PointsToRaw b (o + sz2) q pad) :=
          psep_assoc _ _ _

/-- Bidirectional conversion between a scalar union variant and raw union bytes (`PointsToRaw`),
enabling arbitrary heterogeneous union switches (e.g. `2 × u16` struct ↔ `u32` word). -/
theorem CLayout.union_scalar_iff_raw {tags : TypeEnv} {b o : Nat} {bm : BlockMeta} {q : Frac}
    {sz al d : Nat} {variants : List (String × CTy × CLayout)}
    {nm : String} {ty : CTy} {szV alV : Nat} {v : Val} {bs pad : List MemByte}
    (hlu : variants.lookup nm = some (ty, .scalar ty szV alV))
    (henc : encodeTyped? ty v = some bs)
    (hbsLen : bs.length = szV)
    (hal : (bm.baseAddr.toNat + o) % alignofTy tags ty = 0)
    (hbound : o + bs.length ≤ bm.size) :
    BlockInfo b bm ∗
      (CLayout.union sz al d variants).toPProp tags b o q (.unionActive nm (.scalar v) pad)
    ⊣⊢
    BlockInfo b bm ∗
      (CLayout.union sz al d variants).toPProp tags b o q (.raw (bs ++ pad)) := by
  simp only [CLayout.toPProp, hlu, CLayout.size]
  have heq1 := PointsTo_iff_raw henc hal hbound (b := b) (q := q)
  have happ := PointsToRaw_append b o q bs pad
  rw [hbsLen] at happ
  calc BlockInfo b bm ∗ (PointsTo tags b o q ty v ∗ PointsToRaw b (o + szV) q pad)
      ⊣⊢ (BlockInfo b bm ∗ PointsTo tags b o q ty v) ∗ PointsToRaw b (o + szV) q pad :=
          (psep_assoc _ _ _).symm
    _ ⊣⊢ (BlockInfo b bm ∗ PointsToRaw b o q bs) ∗ PointsToRaw b (o + szV) q pad :=
          psep_congr heq1 (Equiv.refl _)
    _ ⊣⊢ BlockInfo b bm ∗ (PointsToRaw b o q bs ∗ PointsToRaw b (o + szV) q pad) :=
          psep_assoc _ _ _
    _ ⊣⊢ BlockInfo b bm ∗ PointsToRaw b o q (bs ++ pad) :=
          psep_congr (Equiv.refl _) happ.symm

/-! ### Arbitrary-Depth Path Navigation (`PathStep` & `CLayout.focus_path_wand`) -/

/-- One navigation step into a composite C object: struct field `.field nm`,
embedded array index `.index i`, or active union variant `.unionVariant nm`. -/
inductive PathStep where
  | field (name : String)
  | index (i : Nat)
  | unionVariant (name : String)
  deriving DecidableEq, Repr

/-- Resolve one `PathStep` on `(L, cv)`, returning `(deltaOff, subLayout, subVal)`. -/
def resolveStep : CLayout → CVal → PathStep → Option (Nat × CLayout × CVal)
  | .struct _ _ _ flds, .struct vals, .field nm =>
    (findCompiledField flds vals nm).map fun (foff, _, fl, fv) => (foff, fl, fv)
  | .array el _ _ _ _, .array elems, .index i =>
    if h : i < elems.length then some (i * el.size, el, elems[i]) else none
  | .union _ _ _ variants, .unionActive vnm val _, .unionVariant nm =>
    if vnm == nm then
      (variants.lookup nm).map fun (_, vl) => (0, vl, val)
    else none
  | _, _, _ => none

/-- Update the sub-value at one `PathStep`. -/
def updateStep : CVal → PathStep → CVal → CVal
  | .struct vals, .field nm, fv' => .struct (updateCValField vals nm fv')
  | .array elems, .index i, v' => .array (elems.set i v')
  | .unionActive vnm _ pad, .unionVariant _, val' => .unionActive vnm val' pad
  | cv, _, _ => cv

/-- Resolve a full nested path `List PathStep` on `(L, cv)`, returning `(totalDeltaOff, leafLayout, leafVal)`. -/
def resolvePath : CLayout → CVal → List PathStep → Option (Nat × CLayout × CVal)
  | L, cv, [] => some (0, L, cv)
  | L, cv, step :: rest => do
    let (d1, L1, cv1) ← resolveStep L cv step
    let (d2, L2, cv2) ← resolvePath L1 cv1 rest
    return (d1 + d2, L2, cv2)

/-- Update the leaf value at a full nested path `List PathStep` inside `cv`. -/
def updatePath : CLayout → CVal → List PathStep → CVal → CVal
  | _, _, [], cv' => cv'
  | L, cv, step :: rest, cv' =>
    match resolveStep L cv step with
    | some (_, L1, cv1) => updateStep cv step (updatePath L1 cv1 rest cv')
    | none => cv

/-- Single-step focus lemma covering struct fields, array elements, and union variants uniformly. -/
theorem CLayout.focus_step_wand {tags : TypeEnv} {b o : Nat} {q : Frac}
    {L subL : CLayout} {cv subV : CVal} {step : PathStep} {delta : Nat}
    (hres : resolveStep L cv step = some (delta, subL, subV)) :
    L.toPProp tags b o q cv ⊢
      subL.toPProp tags b (o + delta) q subV ∗
      pforall fun v' =>
        subL.toPProp tags b (o + delta) q v' -∗
        L.toPProp tags b o q (updateStep cv step v') := by
  cases L <;> cases cv <;> cases step <;> simp only [resolveStep] at hres
  all_goals first
    | cases hres
    | (rename_i el len sz al d elems i
       split at hres
       · simp only [Option.some.injEq, Prod.mk.injEq] at hres
         obtain ⟨rfl, rfl, rfl⟩ := hres
         exact CLayout.array_focus_wand ‹_›
       · cases hres)
    | (rename_i sz al d flds vals nm
       simp only [Option.map_eq_some_iff, Prod.mk.injEq] at hres
       obtain ⟨⟨foff, fty, fl, fv⟩, hfind, rfl, rfl, rfl⟩ := hres
       exact CLayout.struct_focus_wand hfind)
    | (rename_i sz al d variants vnm val pad nm
       split at hres
       · rename_i heq
         have hnm : vnm = nm := by simpa using heq
         subst hnm
         simp only [Option.map_eq_some_iff, Prod.mk.injEq] at hres
         obtain ⟨⟨vty, vl⟩, hlu, rfl, rfl, rfl⟩ := hres
         simpa [Nat.add_zero, updateStep] using CLayout.union_focus_wand hlu
       · cases hres)

/-- **Arbitrary-Depth Composite Path Focus Lemma (`CLayout.focus_path_wand`)**:
navigates ANY path `path : List PathStep` (such as `[.field "sub", .field "arr", .index i]`
for `s->sub.arr[i]` or `[.field "u", .unionVariant "freq"]` for `s->u.freq`), exposing the
leaf assertion at `o + delta` and returning a single `-∗` wand that reassembles the entire
enclosing object in one step! -/
theorem CLayout.focus_path_wand {tags : TypeEnv} {b o : Nat} {q : Frac}
    {L leafL : CLayout} {cv leafV : CVal} {path : List PathStep} {delta : Nat}
    (hres : resolvePath L cv path = some (delta, leafL, leafV)) :
    L.toPProp tags b o q cv ⊢
      leafL.toPProp tags b (o + delta) q leafV ∗
      pforall fun v' =>
        leafL.toPProp tags b (o + delta) q v' -∗
        L.toPProp tags b o q (updatePath L cv path v') := by
  induction path generalizing o L cv delta with
  | nil =>
    simp only [resolvePath, Option.some.injEq, Prod.mk.injEq] at hres
    obtain ⟨rfl, rfl, rfl⟩ := hres
    simp only [Nat.add_zero, updatePath]
    exact (psep_emp_right _).mpr.trans
      (psep_mono_right (pforall_intro fun v' => pwand_refl _))
  | cons step rest ih =>
    simp only [resolvePath, bind, Option.bind, pure] at hres
    cases hs : resolveStep L cv step with
    | none => simp [hs] at hres
    | some r1 =>
      obtain ⟨d1, L1, cv1⟩ := r1
      simp only [hs] at hres
      cases hr : resolvePath L1 cv1 rest with
      | none => simp [hr] at hres
      | some r2 =>
        obtain ⟨d2, L2, cv2⟩ := r2
        simp only [hr, Option.some.injEq, Prod.mk.injEq] at hres
        obtain ⟨rfl, rfl, rfl⟩ := hres
        have h1 := CLayout.focus_step_wand (tags := tags) (b := b) (o := o) (q := q) hs
        have h2 := ih (o := o + d1) hr
        rw [Nat.add_assoc] at h2
        refine h1.trans ?_
        refine (psep_mono_left h2).trans ?_
        refine (psep_assoc _ _ _).mp.trans ?_
        refine psep_mono_right (pforall_intro fun v' => ?_)
        simp only [updatePath, hs]
        refine (psep_mono (pforall_elim v') (pforall_elim (updatePath L1 cv1 rest v'))).trans ?_
        exact pwand_trans _ _ _

/-! ## 4. Automated Tactics (`pcm_unfold_struct`, `pcm_focus_field`) & `derive_c_layout` Command -/

/-- Unfold composite layout assertions (`CLayout.toPProp`, `CLayout.structToPProp`,
`CLayout.arrayToPProp`, `StructFields`, `FieldAt`) and normalize byte offsets so
`pcm_cancel` and `pcm_frame` immediately see every leaf field! -/
macro "pcm_unfold_struct" : tactic =>
  `(tactic| (
    simp only [
      SepLogic.PCM.CLayout.toPProp,
      SepLogic.PCM.CLayout.structToPProp,
      SepLogic.PCM.CLayout.arrayToPProp,
      SepLogic.PCM.CLayout.size,
      SepLogic.PCM.StructFields,
      SepLogic.PCM.FieldAt,
      List.lookup, BEq.beq, decide_true, ↓reduceIte,
      Nat.add_zero, Nat.zero_add]))

/-- Focus a nested field/element/union-variant of a `CLayout.toPProp` entailment goal in 1 step
using `CLayout.focus_path_wand`, closing the computable path lookup automatically! -/
macro "pcm_focus_field" : tactic =>
  `(tactic| (
    refine SepLogic.PCM.CLayout.focus_path_wand ?_
    first
      | rfl
      | (simp [SepLogic.PCM.resolvePath, SepLogic.PCM.resolveStep,
               SepLogic.PCM.findCompiledField, List.lookup]; try pcm_pure)))

/-! ### `derive_c_layout` Lean 4 Metaprogramming Command -/

namespace LayoutDeriveMeta

open Lean Meta Elab Command

private def getStrLit? (e : Expr) : MetaM (Option String) := do
  match ← whnf e with
  | .lit (.strVal s) => return some s
  | _ => return none

/-- Extract the concrete list of `(fieldName, offsetExpr, ftyExpr, fieldLayoutExpr)` from a
reduced `CLayout.struct` or `CLayout.union` expression. -/
private partial def extractFieldSpecs (layoutExpr : Expr) :
    MetaM (Bool × Expr × Expr × List (String × Expr × Expr × Expr)) := do
  let layoutExpr ← whnf layoutExpr
  if layoutExpr.isAppOfArity ``CLayout.struct 4 then
    let args := layoutExpr.getAppArgs
    let szE := args[0]!
    let alE := args[1]!
    let fldsE := args[3]!
    let entries ← parseStructFieldList fldsE
    return (true, szE, alE, entries)
  else if layoutExpr.isAppOfArity ``CLayout.union 4 then
    let args := layoutExpr.getAppArgs
    let szE := args[0]!
    let alE := args[1]!
    let varsE := args[3]!
    let entries ← parseUnionFieldList varsE
    return (false, szE, alE, entries)
  else if layoutExpr.isAppOfArity ``CLayout.scalar 3 then
    let args := layoutExpr.getAppArgs
    return (false, args[1]!, args[2]!, [])
  else if layoutExpr.isAppOfArity ``CLayout.array 5 then
    let args := layoutExpr.getAppArgs
    return (false, args[2]!, args[3]!, [])
  else if layoutExpr.isAppOfArity ``CLayout.bitField 6 then
    let args := layoutExpr.getAppArgs
    return (false, args[3]!, args[4]!, [])
  else
    throwError "derive_c_layout: unexpected reduced CLayout term:\n  {layoutExpr}"
where
  parseStructFieldList (e : Expr) : MetaM (List (String × Expr × Expr × Expr)) := do
    let e ← whnf e
    if e.isAppOfArity ``List.nil 1 then
      return []
    else if e.isAppOfArity ``List.cons 3 then
      let hd ← whnf e.appFn!.appArg!
      let tl := e.appArg!
      -- `hd : String × Nat × CTy × CLayout`
      let some nm ← getStrLit? hd.appFn!.appArg!
        | return ← parseStructFieldList tl
      let p1 ← whnf hd.appArg!
      let offE := p1.appFn!.appArg!
      let p2 ← whnf p1.appArg!
      let ftyE := p2.appFn!.appArg!
      let flE := p2.appArg!
      let rest ← parseStructFieldList tl
      return (nm, offE, ftyE, flE) :: rest
    else
      return []
  parseUnionFieldList (e : Expr) : MetaM (List (String × Expr × Expr × Expr)) := do
    let e ← whnf e
    if e.isAppOfArity ``List.nil 1 then
      return []
    else if e.isAppOfArity ``List.cons 3 then
      let hd ← whnf e.appFn!.appArg!
      let tl := e.appArg!
      -- `hd : String × CTy × CLayout`
      let some nm ← getStrLit? hd.appFn!.appArg!
        | return ← parseUnionFieldList tl
      let p1 ← whnf hd.appArg!
      let ftyE := p1.appFn!.appArg!
      let flE := p1.appArg!
      let rest ← parseUnionFieldList tl
      return (nm, mkNatLit 0, ftyE, flE) :: rest
    else
      return []

/-- Prove `lhs ≤ rhs` for closed `Nat` expressions by kernel `Nat.le_of_ble_eq_true rfl`. -/
private def mkClosedNatLeProof (lhs rhs : Expr) : MetaM Expr := do
  let bleApp := mkApp2 (mkConst ``Nat.ble) lhs rhs
  let hBle := mkApp2 (mkConst ``Eq.refl [1]) (mkConst ``Bool) (mkConst ``Bool.true)
  let eqTy := mkApp3 (mkConst ``Eq [1]) (mkConst ``Bool) bleApp (mkConst ``Bool.true)
  let hBleTyped ← mkExpectedTypeHint hBle eqTy
  return mkApp3 (mkConst ``Nat.le_of_ble_eq_true) lhs rhs hBleTyped

/-- Prove `lhs = rhs` by `rfl` at a given expected equality type. -/
private def mkRflProof (eqTy : Expr) : MetaM Expr := do
  let some (α, lhs, _) := eqTy.eq?
    | throwError "derive_c_layout: internal error: expected equality type, got {eqTy}"
  let u ← getLevel α
  mkExpectedTypeHint (mkApp2 (mkConst ``Eq.refl [u]) α lhs) eqTy

/-- Core implementation of `derive_c_layout`. -/
def elabDeriveCLayout (baseName : Name) (envStx tyStx : Term) (fuel : Nat) : CommandElabM Unit := do
  let ns ← getCurrNamespace
  let fullBaseName := ns ++ baseName
  liftTermElabM do
    let envExpr ← Term.elabTermEnsuringType envStx (some (mkConst ``C99.TypeEnv))
    let tyExpr ← Term.elabTermEnsuringType tyStx (some (mkConst ``C99.CTy))
    Term.synthesizeSyntheticMVarsNoPostponing
    let envExpr ← instantiateMVars envExpr
    let tyExpr ← instantiateMVars tyExpr
    let compExpr := mkApp3 (mkConst ``compileLayout) envExpr (mkNatLit fuel) tyExpr
    let reduced ← Meta.reduce compExpr (skipTypes := false) (skipProofs := false)
    let reduced ← whnf reduced
    unless reduced.isAppOfArity ``Option.some 2 do
      throwError "derive_c_layout: `compileLayout` returned `{reduced}` (expected `some _`); check type tag or increase fuel"
    let layoutExpr := reduced.appArg!
    let (isStruct, szE, alE, fields) ← extractFieldSpecs layoutExpr
    -- 1. `def <name> : CLayout := <layoutExpr>`
    addDecl <| .defnDecl {
      name := fullBaseName
      levelParams := []
      type := mkConst ``CLayout
      value := layoutExpr
      hints := .regular 0
      safety := .safe
    }
    let layoutConst := mkConst fullBaseName
    -- 2. `theorem <name>_compile : compileLayout env fuel ty = some <name> := rfl`
    let compileName := fullBaseName.appendAfter "_compile"
    let compileEqTy ← mkEq compExpr (mkApp2 (mkConst ``Option.some [0]) (mkConst ``CLayout) layoutConst)
    let compileProof ← mkRflProof compileEqTy
    addDecl <| .thmDecl {
      name := compileName
      levelParams := []
      type := compileEqTy
      value := compileProof
    }
    let hCompile := mkConst compileName
    -- Depth bound proof: `L.depth ≤ env.length + 1`
    let depthE := mkApp (mkConst ``CLayout.depth) layoutConst
    let envLenPlus1 ← mkAppM ``Nat.succ #[← mkAppM ``List.length #[envExpr]]
    let hDepth ← mkClosedNatLeProof depthE envLenPlus1
    -- 3. `theorem <name>_sizeof : sizeofTy env ty = <sz>`
    let sizeofName := fullBaseName.appendAfter "_sizeof"
    let sizeofTyApp := mkApp2 (mkConst ``C99.sizeofTy) envExpr tyExpr
    let sizeofGoal ← mkEq sizeofTyApp szE
    let sizeofProof ← mkExpectedTypeHint (← mkAppM ``compileLayout_sizeofTy #[hCompile, hDepth]) sizeofGoal
    addDecl <| .thmDecl {
      name := sizeofName
      levelParams := []
      type := sizeofGoal
      value := sizeofProof
    }
    -- 4. `theorem <name>_alignof : alignofTy env ty = <al>`
    let alignofName := fullBaseName.appendAfter "_alignof"
    let alignofTyApp := mkApp2 (mkConst ``C99.alignofTy) envExpr tyExpr
    let alignofGoal ← mkEq alignofTyApp alE
    let alignofProof ← mkExpectedTypeHint (← mkAppM ``compileLayout_alignofTy #[hCompile, hDepth]) alignofGoal
    addDecl <| .thmDecl {
      name := alignofName
      levelParams := []
      type := alignofGoal
      value := alignofProof
    }
    -- 5. Per-field `fieldLayout?` (and struct focus magic-wand) theorems
    let mut seenNames : List String := []
    for (fname, offE, ftyE, flE) in fields do
      if fname.isEmpty || seenNames.contains fname then
        continue
      seenNames := fname :: seenNames
      let fnLit := mkStrLit fname
      -- `<name>_field_<fname> : fieldLayout? env ty "<fname>" = some (<off>, <fty>)`
      let fieldThmName := fullBaseName.appendAfter s!"_field_{fname}"
      let lookupApp := mkApp2 (mkConst ``CLayout.lookupField) layoutConst fnLit
      let tripleE ← mkAppM ``Prod.mk #[offE, ← mkAppM ``Prod.mk #[ftyE, flE]]
      let lookupTy ← mkEq lookupApp (← mkAppM ``Option.some #[tripleE])
      let hLookup ← mkRflProof lookupTy
      let hFieldAll ← mkAppM ``compileLayout_fieldLayout? #[hCompile, hDepth, hLookup]
      let hField ← mkAppM ``And.left #[hFieldAll]
      let fieldGoal ← mkEq
        (mkApp3 (mkConst ``C99.fieldLayout?) envExpr tyExpr fnLit)
        (← mkAppM ``Option.some #[← mkAppM ``Prod.mk #[offE, ftyE]])
      let fieldProof ← mkExpectedTypeHint hField fieldGoal
      addDecl <| .thmDecl {
        name := fieldThmName
        levelParams := []
        type := fieldGoal
        value := fieldProof
      }
      -- For structs, also generate `<name>_focus_<fname>` specialized magic-wand borrow lemma!
      if isStruct then
        let focusThmName := fullBaseName.appendAfter s!"_focus_{fname}"
        let focusGoal ←
          withLocalDeclD `tags (mkConst ``C99.TypeEnv) fun tags =>
          withLocalDeclD `b (mkConst ``Machine.BlockId) fun b =>
          withLocalDeclD `o (mkConst ``Nat) fun o =>
          withLocalDeclD `q (mkConst ``Frac) fun q =>
          withLocalDeclD `vals (mkApp (mkConst ``List [0]) (mkApp2 (mkConst ``Prod [0, 0]) (mkConst ``String) (mkConst ``CVal))) fun vals =>
          withLocalDeclD `fv (mkConst ``CVal) fun fv => do
            let stepE := mkApp (mkConst ``PathStep.field) fnLit
            let pathE ← mkListLit (mkConst ``PathStep) [stepE]
            let resApp := mkApp3 (mkConst ``resolvePath) layoutConst (mkApp (mkConst ``CVal.struct) vals) pathE
            let rhsRes ← mkAppM ``Option.some #[← mkAppM ``Prod.mk #[offE, ← mkAppM ``Prod.mk #[flE, fv]]]
            let hResTy ← mkEq resApp rhsRes
            withLocalDeclD `hfind hResTy fun hfind => do
              let lhsP := mkApp6 (mkConst ``CLayout.toPProp) tags b o q layoutConst (mkApp (mkConst ``CVal.struct) vals)
              let oPlusOff ← mkAppM ``HAdd.hAdd #[o, offE]
              let leafP := mkApp6 (mkConst ``CLayout.toPProp) tags b oPlusOff q flE fv
              let wandBody ← withLocalDeclD `fv' (mkConst ``CVal) fun fv' => do
                let leafP' := mkApp6 (mkConst ``CLayout.toPProp) tags b oPlusOff q flE fv'
                let updVal := mkApp4 (mkConst ``updatePath) layoutConst (mkApp (mkConst ``CVal.struct) vals) pathE fv'
                let wholeP' := mkApp6 (mkConst ``CLayout.toPProp) tags b o q layoutConst updVal
                mkLambdaFVars #[fv'] (mkApp2 (mkConst ``pwand) leafP' wholeP')
              let rhsP := mkApp2 (mkConst ``psep) leafP (mkApp2 (mkConst ``pforall [1]) (mkConst ``CVal) wandBody)
              let entTy := mkApp2 (mkConst ``Entails) lhsP rhsP
              let proofBody ← mkAppOptM ``CLayout.focus_path_wand
                #[some tags, some b, some o, some q, some layoutConst, some flE,
                  some (mkApp (mkConst ``CVal.struct) vals), some fv, some pathE, some offE, some hfind]
              let fullTy ← mkForallFVars #[tags, b, o, q, vals, fv, hfind] entTy
              let fullPrf ← mkLambdaFVars #[tags, b, o, q, vals, fv, hfind] proofBody
              return (fullTy, fullPrf)
        addDecl <| .thmDecl {
          name := focusThmName
          levelParams := []
          type := focusGoal.1
          value := focusGoal.2
        }

end LayoutDeriveMeta

/-- Automatically derive a kernel-verified `CLayout`, `sizeofTy`, `alignofTy`, per-field
`fieldLayout?`, and per-field magic-wand focus lemmas for any C type in a concrete `TypeEnv`:
```
derive_c_layout myStructLayout in myTypeEnv type (.structTy "MyStruct")
```
(Optionally specify `fuel <n>`, defaulting to `16`.) -/
syntax "derive_c_layout " ident " in " term " type " term : command
syntax "derive_c_layout " ident " in " term " type " term " fuel " num : command

elab_rules : command
  | `(command| derive_c_layout $name:ident in $env:term type $ty:term) =>
    LayoutDeriveMeta.elabDeriveCLayout name.getId env ty 16
  | `(command| derive_c_layout $name:ident in $env:term type $ty:term fuel $f:num) =>
    LayoutDeriveMeta.elabDeriveCLayout name.getId env ty f.getNat

end SepLogic.PCM
