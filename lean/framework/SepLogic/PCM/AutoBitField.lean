import SepLogic.PCM.AutoStepExt
import SepLogic.BitField

/-!
# Bit-Field Members in the Stepper (`SepLogic.PCM.AutoBitField`)

`pcm_step_bits` steps the reads and stores of C bit-field members, positions where neither
`pcm_step` nor `pcm_step_ext` has a rule (a `.bitField` type has no scalar kind, so no cell
atom holds one). It leaves goals of the shape `pcm_step` leaves (the new assertion as `_hSt`,
the continuation untouched) and fails at once anywhere else. `pcm_run` tries it where
`pcm_step` fails (`AutoSegment.lean`).

**Ownership.** The semantics reads and writes a bit-field of width `w` at bit `sh` through the
`(sh + w + 7) / 8` bytes that contain it (`readVal`, `encodedBitField`). For a bit-field that
lies inside one byte (`sh + w ≤ 8`) that byte is owned as an ordinary `unsigned char` cell,
`PointsTo tags b o q (.int .u8) (.int .u8 x)` (or `PointsToRW` for a store), as
`SepLogic.BitField` does for layouts. Neighbouring bit-fields of the same byte are views of one
cell, so a store keeps the other bits in the cell's new value (`bfSet x sh w bits`) and a later
read of a neighbour reads them from it. A byte cell keeps the frame search as cheap as for any
other cell; a cell of the declared type (`unsigned int`) would claim bytes that belong to other
members and need an alignment the bit-field's offset does not have.

1. **Read** (`p->f`, `s.f`, `p->s.f`): `WP.arrow_read_bitField`, `WP.arrow_read_bitFieldRW`,
   `WP.member_read_bitField`, `WP.member_read_bitFieldRW`. The value is
   `bitFieldVal base w (bfGet x sh w)`; `bitFieldVal_unsigned` / `bitFieldVal_signed` give it as
   an `int` (`.int .i32 …`, sign-extended for a signed base) for a base of at most 32 bits.
2. **Store** (`p->f = e`, `s.f = e`): `WP.assign_bitField`, a read-modify-write of the byte;
   the byte must be initialised (the semantics reads it). The cell's new value is a fresh
   `nb` with `nb = bfSet x sh w (bitFieldBits base w iv)` for the stored integer `iv`; the
   value of the assignment is the converted value. That the converted value holds the stored
   bits again is `bitFieldBits_i32_roundtrip` (unsigned) / `bitFieldBits_i32_roundtrip_signed`.

For a base wider than 32 bits (`unsigned long f : 2`) the value has the base's kind: it is
left as `bitFieldVal` computes it, and a store is stepped only when the stored value is a
constant. Not covered: bit-fields that straddle a byte boundary (`sh + w > 8`, several byte
cells), compound assignments and `++` / `--` on a bit-field, and storing into a byte that is
not initialised (`PointsToAny`), which the semantics rejects.
-/

namespace SepLogic.PCM

open Machine C99 C99.Sem C99.Proof C99.Logic

section BitField
variable {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler}

/-! ## Values -/

theorem ofIntCast_i32_nat (r : Nat) : ofIntCast .i32 (r : Int) = .int .i32 (BitVec.ofNat 32 r) := by
  simp [ofIntCast, IntKind.bits]

/-- The value of an unsigned bit-field of a base of at most 32 bits: an `int`. -/
theorem bitFieldVal_unsigned {base : CTy} {w raw : Nat} {k : IntKind}
    (hk : (if base.unqual matches .bool then some IntKind.u8 else base.intKind?) = some k)
    (hks : k.signed = false) (hw : 0 < w ∧ w ≤ k.bits ∧ k.bits ≤ 32 ∧ w < 32) :
    bitFieldVal base w raw = some (.int .i32 (BitVec.ofNat 32 raw)) := by
  unfold bitFieldVal
  split
  · rename_i hc
    simp only [hc, ↓reduceIte, Option.some.injEq] at hk
    subst hk
    have hw8 : w ≤ 8 := hw.2.1
    simp [hw, hw8, guard, IntKind.signed, IntKind.bits, ofIntCast_i32_nat]
  · split at hk
    · contradiction
    simp only [Bool.false_eq_true, ↓reduceIte] at hk
    simp [hk, hks, hw, guard, ofIntCast_i32_nat]

/-- The value of a signed bit-field of a base of at most 32 bits: an `int`, sign-extended
from `w` bits. -/
theorem bitFieldVal_signed {base : CTy} {w raw : Nat} {k : IntKind}
    (hk : (if base.unqual matches .bool then some IntKind.u8 else base.intKind?) = some k)
    (hks : k.signed = true) (hw : 0 < w ∧ w ≤ k.bits ∧ k.bits ≤ 32) :
    bitFieldVal base w raw =
      some (.int .i32 (BitVec.ofInt 32 (if 2 ^ (w - 1) ≤ raw then (raw : Int) - 2 ^ w else raw))) := by
  unfold bitFieldVal
  split
  · rename_i hc
    simp only [hc, ↓reduceIte, Option.some.injEq] at hk
    subst hk
    simp [IntKind.signed] at hks
  · split at hk
    · contradiction
    simp only [Bool.false_eq_true, ↓reduceIte] at hk
    simp [hk, hks, hw, guard]
    rfl

/-- An integer value as the semantics converts it (`valAsInt?`), for a signed kind. -/
theorem valAsInt?_int_signed {k : IntKind} {bv : BitVec k.bits} (hs : k.signed = true) :
    valAsInt? (.int k bv) = some (k, bv.toInt) := by
  simp [valAsInt?, hs]

/-- An integer value as the semantics converts it (`valAsInt?`), for an unsigned kind. -/
theorem valAsInt?_int_unsigned {k : IntKind} {bv : BitVec k.bits} (hs : k.signed = false) :
    valAsInt? (.int k bv) = some (k, (bv.toNat : Int)) := by
  simp [valAsInt?, hs]

/-- The bits stored into a bit-field, stored again, are the same bits. -/
theorem bitFieldBits_idem {base : CTy} {w : Nat} (iv : Int) :
    bitFieldBits base w (bitFieldBits base w iv : Int) = bitFieldBits base w iv := by
  have hp : (0 : Int) < 2 ^ w := by exact_mod_cast Nat.two_pow_pos w
  have h2 := Int.emod_nonneg iv (Int.ne_of_gt hp)
  unfold bitFieldBits
  cases base.unqual with
  | bool => simp only [↓reduceIte]; split <;> simp
  | _ =>
    simp only [Bool.false_eq_true, ↓reduceIte]
    rw [Int.toNat_of_nonneg h2, Int.emod_emod_of_dvd _ (Int.dvd_refl _)]

/-- The value of an unsigned bit-field after a store (an `int`) gives back the stored bits. -/
theorem bitFieldBits_i32_roundtrip {base : CTy} {w : Nat} {iv : Int} (hw : 0 < w ∧ w ≤ 8) :
    bitFieldBits base w ((BitVec.ofNat 32 (bitFieldBits base w iv)).toInt) =
      bitFieldBits base w iv := by
  have hlt := bitFieldBits_lt base w iv hw.1
  have h256 : 2 ^ w ≤ 2 ^ 8 := Nat.pow_le_pow_right (by decide) hw.2
  have hti : (BitVec.ofNat 32 (bitFieldBits base w iv)).toInt = (bitFieldBits base w iv : Int) := by
    rw [BitVec.toInt_eq_toNat_of_msb]
    · simp; omega
    · simp [BitVec.msb_eq_decide]; omega
  rw [hti, bitFieldBits_idem iv]

/-- The value of a signed bit-field after a store (an `int`, sign-extended) gives back the
stored bits. -/
theorem bitFieldBits_i32_roundtrip_signed {base : CTy} {w : Nat} {iv : Int}
    (hb : (base.unqual matches .bool) = false) (hw : 0 < w ∧ w ≤ 8) :
    bitFieldBits base w ((BitVec.ofInt 32 (if 2 ^ (w - 1) ≤ bitFieldBits base w iv then
        (bitFieldBits base w iv : Int) - 2 ^ w else bitFieldBits base w iv)).toInt) =
      bitFieldBits base w iv := by
  have hlt := bitFieldBits_lt base w iv hw.1
  have h256 : 2 ^ w ≤ 2 ^ 8 := Nat.pow_le_pow_right (by decide) hw.2
  have hp : (0 : Int) < 2 ^ w := by exact_mod_cast Nat.two_pow_pos w
  have hpw : ((2 ^ w : Nat) : Int) = 2 ^ w := by exact_mod_cast rfl
  generalize hr : bitFieldBits base w iv = r at hlt ⊢
  have hs : ∀ s : Int, -256 ≤ s → s < 256 → (BitVec.ofInt 32 s).toInt = s := by
    intro s h1 h2
    rw [BitVec.toInt_ofInt]
    have h32 : ((2 ^ 32 : Nat) : Int) = 4294967296 := by decide
    exact Int.bmod_eq_of_le (by rw [h32]; omega) (by rw [h32]; omega)
  have hbits : bitFieldBits base w (r : Int) = r := by rw [← hr]; exact bitFieldBits_idem iv
  have hbits' : bitFieldBits base w ((r : Int) - 2 ^ w) = r := by
    have hltI : (r : Int) < 2 ^ w := by rw [← hpw]; exact_mod_cast hlt
    unfold bitFieldBits
    cases hbu : base.unqual with
    | bool => simp [hbu] at hb
    | _ =>
      simp only [Bool.false_eq_true, ↓reduceIte]
      rw [Int.sub_emod, Int.emod_self, Int.sub_zero, Int.emod_emod_of_dvd _ (Int.dvd_refl _),
        Int.emod_eq_of_lt (by omega) hltI]
      simp
  split
  · rw [hs _ (by omega) (by omega)]; exact hbits'
  · rw [hs _ (by omega) (by omega)]; exact hbits

/-! ## Reading the byte of a bit-field -/

private theorem bf_kind_of_val {base : CTy} {w raw : Nat} {v : Val}
    (h : bitFieldVal base w raw = some v) :
    ∃ k, (if base.unqual matches .bool then some IntKind.u8 else base.intKind?) = some k := by
  unfold bitFieldVal at h
  cases hbu : base.unqual with
  | bool => exact ⟨IntKind.u8, by simp⟩
  | _ =>
    simp only [hbu, Bool.false_eq_true, ↓reduceIte] at h ⊢
    cases hk : base.intKind? with
    | none => simp [hk] at h
    | some k => exact ⟨k, rfl⟩

/-- A bit-field inside the byte cell that reads as `x` reads as `bitFieldVal … (bfGet x sh w)`. -/
theorem readVal_bitField_of_u8 {tags : TypeEnv} {m : Mem} {b : BlockId} {off : Int64}
    {base : CTy} {w sh : Nat} {x : BitVec 8} {v : Val}
    (hw : 0 < w) (hfit : sh + w ≤ 8)
    (hval : bitFieldVal base w (bfGet x sh w) = some v)
    (h : readVal tags m b off (.int .u8) = some (.int .u8 x)) :
    readVal tags m b off (.bitField base w sh) = some v := by
  obtain ⟨k, hk⟩ := bf_kind_of_val hval
  obtain ⟨u, hrb, hux⟩ := readBytes_of_readVal_u8 rfl h
  rw [readVal_bitField_byte hk hrb hw hfit]
  have : (u.toNat >>> sh) % 2 ^ w = bfGet x sh w := by simp [bfGet, hux]
  rw [this]; exact hval

theorem PCMSt.readBitField {m : Mem} {tags : TypeEnv} {b o : Nat} {q : Frac}
    {base : CTy} {w sh : Nat} {x : BitVec 8} {v : Val} {R : PProp} {F : Heaplet}
    (hw : 0 < w) (hfit : sh + w ≤ 8)
    (hval : bitFieldVal base w (bfGet x sh w) = some v)
    (hs : PCMSt m (PointsTo tags b o q (.int .u8) (.int .u8 x) ∗ R) F) :
    Sem.readVal tags m b (Int64.ofInt (o : Int)) (.bitField base w sh) = some v :=
  readVal_bitField_of_u8 hw hfit hval (PCMSt.readVal hs)

theorem PCMSt.readBitFieldRW {m : Mem} {tags : TypeEnv} {b o : Nat}
    {base : CTy} {w sh : Nat} {x : BitVec 8} {v : Val} {R : PProp} {F : Heaplet}
    (hw : 0 < w) (hfit : sh + w ≤ 8)
    (hval : bitFieldVal base w (bfGet x sh w) = some v)
    (hs : PCMSt m (PointsToRW tags b o (.int .u8) (.int .u8 x) ∗ R) F) :
    Sem.readVal tags m b (Int64.ofInt (o : Int)) (.bitField base w sh) = some v :=
  readVal_bitField_of_u8 hw hfit hval (PCMSt.readPointsToRW rfl hs)

/-! ## Reads (`arrowF`, `memberF`) -/

/-- A field at offset zero can read the first byte of a nonempty enclosing object. -/
theorem covers_first_byte {off : Int} {size : Nat} {path : List (Int × Option String)}
    (h : 0 < size) : PtrOrigin.covers (some ⟨off, off + size, path⟩) off 1 = true := by
  simp [PtrOrigin.covers]
  omega

macro "pcm_bitField_cover" : tactic => `(tactic| first
  | (apply SepLogic.PCM.covers_first_byte; omega)
  | rfl | assumption | decide | (simp [Machine.PtrOrigin.covers] <;> omega))


/-- **Bit-field read through a pointer (`p->f`)** from the byte cell (`PointsTo`). -/
theorem WP.arrow_read_bitField {n : Nat} {b o foff : Nat} {q : Frac} {pty sty fty base : CTy}
    {w sh : Nat} {fld : String} {parent : Option PtrOrigin} {x : BitVec 8} {vc rv : Val} {R : PProp} {F : Heaplet}
    {fs : List ExprFrame} {ctx : ExprCtx} {mods : ModSet}
    {env : Env} {blks : List BlockId} {m : Mem} {os : OSState} {k : Cont}
    {Φ : Val → Mem → OSState → Prop}
    (hpty : pty.unqual = .ptr sty)
    (hfl : fieldLayout? prog.tags sty.unqual fld = some (foff, fty))
    (ho : o < ptrDiffLimit)
    (hty : fty = .bitField base w sh)
    (hw : 0 < w ∧ sh + w ≤ 8)
    (hmods : mods.conflicts b (Int64.ofInt ((o + foff : Nat) : Int)) (sizeofTy prog.tags fty) = false)
    (hs : PCMSt m (PointsTo prog.tags b (o + foff) q (.int .u8) vc ∗ R) F)
    (hveq : vc = .int .u8 x)
    (hval : bitFieldVal base w (bfGet x sh w) = some rv)
    (hk : WP prog cfg ext n (.running (.expr (.ret (.rval rv fty.decay) fs) ctx mods)
      env blks m os k) Φ)
    (hfield : PtrOrigin.covers parent (Int64.ofInt ((o + foff : Nat) : Int)).toInt 1 = true := by pcm_bitField_cover)
    (hstruct : PtrOrigin.covers parent (Int64.ofInt (o : Int)).toInt (sizeofTy prog.tags sty) = true :=
      by first | rfl | assumption | decide | (simp [PtrOrigin.covers] <;> omega)) :
    WP prog cfg ext n
      (.running (.expr (.ret (.rval (.ptr b (Int64.ofInt (o : Int)) parent) pty) (.arrowF .rval fld :: fs))
        ctx mods) env blks m os k) Φ := by
  subst hveq hty
  have hsize : sizeofTy prog.tags (.bitField base w sh) = 1 := by rw [sizeofTy_bitField]; omega
  have hfl' : fieldLayout? prog.tags sty fld = some (foff, .bitField base w sh) := by
    rw [← fieldLayout?_unqual_eq]; exact hfl
  refine WP.of_exprPure ?_ hk
  unfold stepExprPure
  simp only [hpty, hstruct, guard_true, hfl', int64_ofInt_add_nat ho,
    readSelection_scalar_of_covers (ty := .bitField base w sh) (by rfl) (by rwa [hsize]),
    readPlace_bitField hmods (PCMSt.readBitField hw.1 hw.2 hval hs), bind, Option.bind, pure]

theorem WP.arrow_read_bitFieldRW {n : Nat} {b o foff : Nat} {pty sty fty base : CTy}
    {w sh : Nat} {fld : String} {parent : Option PtrOrigin} {x : BitVec 8} {vc rv : Val} {R : PProp} {F : Heaplet}
    {fs : List ExprFrame} {ctx : ExprCtx} {mods : ModSet}
    {env : Env} {blks : List BlockId} {m : Mem} {os : OSState} {k : Cont}
    {Φ : Val → Mem → OSState → Prop}
    (hpty : pty.unqual = .ptr sty)
    (hfl : fieldLayout? prog.tags sty.unqual fld = some (foff, fty))
    (ho : o < ptrDiffLimit)
    (hty : fty = .bitField base w sh)
    (hw : 0 < w ∧ sh + w ≤ 8)
    (hmods : mods.conflicts b (Int64.ofInt ((o + foff : Nat) : Int)) (sizeofTy prog.tags fty) = false)
    (hs : PCMSt m (PointsToRW prog.tags b (o + foff) (.int .u8) vc ∗ R) F)
    (hveq : vc = .int .u8 x)
    (hval : bitFieldVal base w (bfGet x sh w) = some rv)
    (hk : WP prog cfg ext n (.running (.expr (.ret (.rval rv fty.decay) fs) ctx mods)
      env blks m os k) Φ)
    (hfield : PtrOrigin.covers parent (Int64.ofInt ((o + foff : Nat) : Int)).toInt 1 = true := by pcm_bitField_cover)
    (hstruct : PtrOrigin.covers parent (Int64.ofInt (o : Int)).toInt (sizeofTy prog.tags sty) = true :=
      by first | rfl | assumption | decide | (simp [PtrOrigin.covers] <;> omega)) :
    WP prog cfg ext n
      (.running (.expr (.ret (.rval (.ptr b (Int64.ofInt (o : Int)) parent) pty) (.arrowF .rval fld :: fs))
        ctx mods) env blks m os k) Φ := by
  subst hveq hty
  have hsize : sizeofTy prog.tags (.bitField base w sh) = 1 := by rw [sizeofTy_bitField]; omega
  have hfl' : fieldLayout? prog.tags sty fld = some (foff, .bitField base w sh) := by
    rw [← fieldLayout?_unqual_eq]; exact hfl
  refine WP.of_exprPure ?_ hk
  unfold stepExprPure
  simp only [hpty, hstruct, guard_true, hfl', int64_ofInt_add_nat ho,
    readSelection_scalar_of_covers (ty := .bitField base w sh) (by rfl) (by rwa [hsize]),
    readPlace_bitField hmods (PCMSt.readBitFieldRW hw.1 hw.2 hval hs), bind, Option.bind, pure]

/-- **Bit-field read of a struct lvalue (`s.f`, `p->s.f`)** from the byte cell (`PointsTo`). -/
theorem WP.member_read_bitField {n : Nat} {b o foff : Nat} {q : Frac} {sty fty base : CTy}
    {w sh : Nat} {fld : String} {parent : Option PtrOrigin} {x : BitVec 8} {vc rv : Val} {R : PProp} {F : Heaplet}
    {fs : List ExprFrame} {ctx : ExprCtx} {mods : ModSet}
    {env : Env} {blks : List BlockId} {m : Mem} {os : OSState} {k : Cont}
    {Φ : Val → Mem → OSState → Prop}
    (hfl : fieldLayout? prog.tags sty.unqual fld = some (foff, fty))
    (ho : o < ptrDiffLimit)
    (hty : fty = .bitField base w sh)
    (hw : 0 < w ∧ sh + w ≤ 8)
    (hmods : mods.conflicts b (Int64.ofInt ((o + foff : Nat) : Int)) (sizeofTy prog.tags fty) = false)
    (hs : PCMSt m (PointsTo prog.tags b (o + foff) q (.int .u8) vc ∗ R) F)
    (hveq : vc = .int .u8 x)
    (hval : bitFieldVal base w (bfGet x sh w) = some rv)
    (hk : WP prog cfg ext n (.running (.expr (.ret (.rval rv fty.decay) fs) ctx mods)
      env blks m os k) Φ)
    (hfield : PtrOrigin.covers parent (Int64.ofInt ((o + foff : Nat) : Int)).toInt 1 = true := by pcm_bitField_cover) :
    WP prog cfg ext n
      (.running (.expr (.ret (.lval b (Int64.ofInt (o : Int)) sty parent) (.memberF .rval fld :: fs))
        ctx mods) env blks m os k) Φ := by
  subst hveq hty
  have hsize : sizeofTy prog.tags (.bitField base w sh) = 1 := by rw [sizeofTy_bitField]; omega
  have hfl' : fieldLayout? prog.tags sty fld = some (foff, .bitField base w sh) := by
    rw [← fieldLayout?_unqual_eq]; exact hfl
  refine WP.of_exprPure ?_ hk
  unfold stepExprPure
  simp only [hfl', int64_ofInt_add_nat ho,
    readSelection_scalar_of_covers (ty := .bitField base w sh) (by rfl) (by rwa [hsize]),
    readPlace_bitField hmods (PCMSt.readBitField hw.1 hw.2 hval hs), bind, Option.bind, pure]

theorem WP.member_read_bitFieldRW {n : Nat} {b o foff : Nat} {sty fty base : CTy}
    {w sh : Nat} {fld : String} {parent : Option PtrOrigin} {x : BitVec 8} {vc rv : Val} {R : PProp} {F : Heaplet}
    {fs : List ExprFrame} {ctx : ExprCtx} {mods : ModSet}
    {env : Env} {blks : List BlockId} {m : Mem} {os : OSState} {k : Cont}
    {Φ : Val → Mem → OSState → Prop}
    (hfl : fieldLayout? prog.tags sty.unqual fld = some (foff, fty))
    (ho : o < ptrDiffLimit)
    (hty : fty = .bitField base w sh)
    (hw : 0 < w ∧ sh + w ≤ 8)
    (hmods : mods.conflicts b (Int64.ofInt ((o + foff : Nat) : Int)) (sizeofTy prog.tags fty) = false)
    (hs : PCMSt m (PointsToRW prog.tags b (o + foff) (.int .u8) vc ∗ R) F)
    (hveq : vc = .int .u8 x)
    (hval : bitFieldVal base w (bfGet x sh w) = some rv)
    (hk : WP prog cfg ext n (.running (.expr (.ret (.rval rv fty.decay) fs) ctx mods)
      env blks m os k) Φ)
    (hfield : PtrOrigin.covers parent (Int64.ofInt ((o + foff : Nat) : Int)).toInt 1 = true := by pcm_bitField_cover) :
    WP prog cfg ext n
      (.running (.expr (.ret (.lval b (Int64.ofInt (o : Int)) sty parent) (.memberF .rval fld :: fs))
        ctx mods) env blks m os k) Φ := by
  subst hveq hty
  have hsize : sizeofTy prog.tags (.bitField base w sh) = 1 := by rw [sizeofTy_bitField]; omega
  have hfl' : fieldLayout? prog.tags sty fld = some (foff, .bitField base w sh) := by
    rw [← fieldLayout?_unqual_eq]; exact hfl
  refine WP.of_exprPure ?_ hk
  unfold stepExprPure
  simp only [hfl', int64_ofInt_add_nat ho,
    readSelection_scalar_of_covers (ty := .bitField base w sh) (by rfl) (by rwa [hsize]),
    readPlace_bitField hmods (PCMSt.readBitFieldRW hw.1 hw.2 hval hs), bind, Option.bind, pure]

/-! ## Stores (`assignRhsF`) -/

/-- Storing the byte `nb` as an `unsigned char` writes that one byte. -/
theorem writeVal_u8_byte {m : Mem} {b : BlockId} {off : Int64} {blk : Block} {nb : BitVec 8}
    (hb : m.blocks b = some blk) (h0 : 0 ≤ off.toInt) :
    writeVal m b off (.int .u8) (.int .u8 nb) = m.writeBytes b off [.byte (UInt8.ofNat nb.toNat)] := by
  have hal : Mem.isAligned blk off IntKind.u8.align = true := C99.Proof.isAligned_one h0
  have hn : ((nb.toNat : Int) % 256).toNat % 256 = nb.toNat := by have := nb.isLt; omega
  unfold writeVal
  simp [CTy.isConst, CTy.unqual, CTy.intKind?, hb, hal, valAsInt?, IntKind.signed, Mem.encodeInt,
    IntKind.bytes, IntKind.bits]
  rw [hn]
  simp

theorem blocks_of_readBytes {m : Mem} {b : BlockId} {off : Int64} {n : Nat} {bs : List MemByte}
    (h : m.readBytes b off n = some bs) : ∃ blk, m.blocks b = some blk := by
  unfold Mem.readBytes at h
  cases hb : m.blocks b with
  | none => simp [hb] at h
  | some blk => exact ⟨blk, rfl⟩

/-- **Store into a bit-field (`p->f = e`, `s.f = e`)** inside the initialised byte cell at `o`:
the byte gets the stored bits, the others are kept. -/
theorem WP.assign_bitField {n : Nat} {b o : Nat} {lty vty base : CTy} {w sh : Nat}
    {vOld v cv : Val} {x : BitVec 8} {kk kk' : IntKind} {iv iv' : Int} {R : PProp} {F : Heaplet}
    {fs : List ExprFrame} {ctx : ExprCtx} {mods : ModSet}
    {env : Env} {blks : List BlockId} {m : Mem} {os : OSState} {k : Cont}
    {Φ : Val → Mem → OSState → Prop}
    (hlty : lty = .bitField base w sh)
    (hnc : base.isConst = false)
    (hw : 0 < w ∧ sh + w ≤ 8)
    (ho : o < ptrDiffLimit)
    (hmods : mods.conflicts b (Int64.ofInt (o : Int)) (sizeofTy prog.tags lty) = false)
    (hiv : valAsInt? v = some (kk, iv))
    (hs : PCMSt m (PointsToRW prog.tags b o (.int .u8) vOld ∗ R) F)
    (hveq : vOld = .int .u8 x)
    (hcv : bitFieldVal base w (bitFieldBits base w iv) = some cv)
    (hiv' : valAsInt? cv = some (kk', iv'))
    (hrt : bitFieldBits base w iv' = bitFieldBits base w iv)
    (hk : ∀ m' (nb : BitVec 8), nb = bfSet x sh w (bitFieldBits base w iv) →
      PCMSt m' (PointsToRW prog.tags b o (.int .u8) (.int .u8 nb) ∗ R) F →
      WP prog cfg ext n
        (.running (.expr (.ret (.rval cv lty) fs) ctx
          (⟨b, Int64.ofInt (o : Int), sizeofTy prog.tags lty⟩ :: mods)) env blks m' os k) Φ) :
    WP prog cfg ext n
      (.running (.expr (.ret (.rval v vty) (.assignRhsF .eq b (Int64.ofInt (o : Int)) lty :: fs))
        ctx mods) env blks m os k) Φ := by
  subst hveq hlty
  have h0 : 0 ≤ (Int64.ofInt (o : Int)).toInt := by rw [int64_ofInt_nat_toInt ho]; omega
  obtain ⟨u, hrb, hux⟩ := readBytes_of_readVal_u8 rfl (PCMSt.readPointsToRW (lty := .int .u8) rfl hs)
  obtain ⟨blk, hb⟩ := blocks_of_readBytes hrb
  obtain ⟨kb, hkb⟩ := bf_kind_of_val hcv
  have hwv := writeVal_bitField_byte (base := base) (w := w) (sh := sh) hb hkb hnc hrb hw.1 hw.2 hiv'
  obtain ⟨m', hwr, hs'⟩ := PCMSt.writePointsToRW (lty := .int .u8)
    (v' := .int .u8 (bfSet x sh w (bitFieldBits base w iv'))) hs rfl rfl (encodeTyped?_int .u8 _)
  rw [writeVal_u8_byte hb h0] at hwr
  have hbyte : UInt8.ofNat (bfSet x sh w (bitFieldBits base w iv')).toNat =
      UInt8.ofNat (replaceFieldBits u.toNat w sh (bitFieldBits base w iv')) := by
    apply UInt8.toNat.inj
    simp [bfSet, hux]
  rw [hbyte, ← hwv] at hwr
  rw [hrt] at hs'
  refine WP.of_exprPure ?_ (hk m' _ rfl hs')
  unfold stepExprPure
  simp [hmods, assignOpToBin?, writePlace_bitField hiv hcv hwr]

end BitField

/-! ## Tactic -/

set_option hygiene false in
/-- The value of a bit-field (`bitFieldVal base w raw = some ?v`): an `int` for a base of at
most 32 bits, else by evaluation. -/
macro "pcm_bf_val" : tactic => `(tactic| first
  | exact SepLogic.PCM.bitFieldVal_unsigned (by rfl) (by rfl) (by decide)
  | exact SepLogic.PCM.bitFieldVal_signed (by rfl) (by rfl) (by decide)
  | rfl)

set_option hygiene false in
/-- `valAsInt? (.int k bv) = some (?k, ?iv)` with the integer in closed form. -/
macro "pcm_bf_asint" : tactic => `(tactic| first
  | exact SepLogic.PCM.valAsInt?_int_unsigned rfl
  | exact SepLogic.PCM.valAsInt?_int_signed rfl
  | rfl)

set_option hygiene false in
/-- The bits a bit-field holds after a store are the bits stored. -/
macro "pcm_bf_roundtrip" : tactic => `(tactic| first
  | exact SepLogic.PCM.bitFieldBits_i32_roundtrip (by decide)
  | exact SepLogic.PCM.bitFieldBits_i32_roundtrip_signed (by rfl) (by decide)
  | decide)

set_option hygiene false in
/-- The access does not overlap a pending side effect of the same expression. -/
macro "pcm_bf_nomods" : tactic => `(tactic| first
  | pcm_nomods
  | (simp [C99.Sem.ModSet.conflicts, C99.Logic.sizeofTy_bitField]; try omega))

set_option hygiene false in
open Lean Meta Elab Tactic in
/-- One step of a bit-field read or store (see the module header). Fails, leaving the goal
unchanged, anywhere else. -/
elab "pcm_step_bits" : tactic => withMainContext do
  let goal ← getMainGoal
  let target := (← instantiateMVars (← goal.getType)).consumeMData
  let args := target.getAppArgs
  unless target.isAppOf ``WP && args.size ≥ 5 do throwError "pcm_step_bits: expected `WP` goal"
  let rs := (← instantiateMVars args[4]!).consumeMData
  unless rs.isAppOf ``C99.Sem.RunState.running && rs.getAppArgs.size ≥ 6 do
    throwError "pcm_step_bits: expected `RunState.running`"
  let ctrl := (← instantiateMVars rs.getAppArgs[0]!).consumeMData
  unless ctrl.isAppOf ``C99.Sem.Control.expr && ctrl.getAppArgs.size == 3 do
    throwError "pcm_step_bits: no rule for a statement"
  let es := (← instantiateMVars ctrl.getAppArgs[0]!).consumeMData
  unless es.isAppOf ``C99.Sem.ExprState.ret && es.getAppArgs.size == 2 do
    throwError "pcm_step_bits: no rule"
  let fs := (← instantiateMVars es.getAppArgs[1]!).consumeMData
  unless fs.isAppOf ``List.cons && fs.getAppArgs.size == 3 do throwError "pcm_step_bits: no rule"
  let f := (← instantiateMVars fs.getAppArgs[1]!).consumeMData
  let pt := ``SepLogic.PCM.PointsTo
  let rw := ``SepLogic.PCM.PointsToRW
  let isRval (w : Expr) : MetaM Bool := do
    return (← instantiateMVars w).consumeMData.isAppOf ``C99.Sem.Want.rval
  if f.isAppOf ``C99.Sem.ExprFrame.arrowF && f.getAppArgs.size == 2 then
    unless ← isRval f.getAppArgs[0]! do throwError "pcm_step_bits: no rule"
    extFirst [
      (some (pt, true), ← `(tactic| (
        refine SepLogic.PCM.WP.arrow_read_bitField rfl (by pcm_ext_field)
          (by pcm_ext_bound) (by rfl) (by decide) (by pcm_bf_nomods) (by pcm_get_st) (by rfl)
          (by pcm_bf_val) ?_))),
      (some (rw, true), ← `(tactic| (
        refine SepLogic.PCM.WP.arrow_read_bitFieldRW rfl (by pcm_ext_field)
          (by pcm_ext_bound) (by rfl) (by decide) (by pcm_bf_nomods) (by pcm_get_st) (by rfl)
          (by pcm_bf_val) ?_)))]
    return
  if f.isAppOf ``C99.Sem.ExprFrame.memberF && f.getAppArgs.size == 2 then
    unless ← isRval f.getAppArgs[0]! do throwError "pcm_step_bits: no rule"
    extFirst [
      (some (pt, true), ← `(tactic| (
        refine SepLogic.PCM.WP.member_read_bitField (by pcm_ext_field)
          (by pcm_ext_bound) (by rfl) (by decide) (by pcm_bf_nomods) (by pcm_get_st) (by rfl)
          (by pcm_bf_val) ?_))),
      (some (rw, true), ← `(tactic| (
        refine SepLogic.PCM.WP.member_read_bitFieldRW (by pcm_ext_field)
          (by pcm_ext_bound) (by rfl) (by decide) (by pcm_bf_nomods) (by pcm_get_st) (by rfl)
          (by pcm_bf_val) ?_)))]
    return
  if f.isAppOf ``C99.Sem.ExprFrame.assignRhsF && f.getAppArgs.size == 4 then
    let op := (← instantiateMVars f.getAppArgs[0]!).consumeMData
    let lty ← whnfD (← instantiateMVars f.getAppArgs[3]!)
    unless op.isAppOf ``C99.AssignOp.eq && lty.isAppOf ``C99.CTy.bitField do
      throwError "pcm_step_bits: no rule"
    extFirst [
      (some (rw, true), ← `(tactic| (
        refine SepLogic.PCM.WP.assign_bitField rfl rfl (by decide) (by pcm_ext_bound)
          (by pcm_bf_nomods) (by pcm_bf_asint) (by pcm_get_st) (by rfl) (by pcm_bf_val)
          (by pcm_bf_asint) (by pcm_bf_roundtrip) ?_
        intro _mW _nb _hnb _hSt)))]
    return
  throwError "pcm_step_bits: no rule"

end SepLogic.PCM
