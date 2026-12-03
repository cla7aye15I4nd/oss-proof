import Ngtcp2.Code.lib.«ngtcp2_str.c»
import SepLogic.PCM.AutoSegment

/-!
# `lib/ngtcp2_str.c`: `ngtcp2_encode_hex`

`ngtcp2_encode_hex(dest, data, len)` writes the `2 * len` lowercase hexadecimal digits of the
`len` bytes at `data` to `dest` and returns `dest + 2 * len`:
`for (i = 0; i < len; ++i) { *dest++ = (uint8_t)"0123456789abcdef"[data[i] >> 4];
*dest++ = (uint8_t)"0123456789abcdef"[data[i] & 15U]; } return dest;`. The function stores no
terminating zero. `ngtcp2_encode_hex_body` proves the body in `SepLogic.PCM`:

- `data` points at any offset `os` of any block and owns exactly `len` readable bytes
  (`BytesAt`, any fraction, any contents) with the block's `BlockInfo`; `len` is any `size_t`,
  zero included.
- `dest` points at any offset `od` of a writable block (`BlockInfo` with `perm = .rw`) and owns
  `2 * len` bytes (`BytesAt`, `Frac.full`, any contents). The two footprints are separate: a
  different block, or a disjoint range of the same block.
- The postcondition hands back `data` unchanged and `2 * len` bytes at `dest`; the result is
  canonical.

Each evaluation of the string literal allocates a fresh read-only block holding its 16 bytes
and the terminator (`C99.Sem.Step.strLit`); `pcm_run` steps it (`WP.strLit_cstr`) and the
assertion gains `CStrVal (.ptr sbid 0) Frac.full bytes`. `PCMSt.cstrVal_bytes` turns that into
`BlockInfo sbid bm ∗ BytesAt sbid 0 Frac.full (bytes ++ [0])`, the shape on which
`WP.index_read_bytes` reads `"…"[k]` for an index `k < 17`; the bytes are kept abstract, with
their number (16). The literal blocks are dropped from the assertion at the end of the
iteration.

The loop is `WP.forCond_inv` with the invariant `I (k, w)`: `i` holds `k ≤ len`, `dest` points
`2 * k` bytes past its start, `dest` owns the bytes `w` with `w.length = 2 * len`, the rest
unchanged. `pcm_run` runs the code before the loop, the guard (both paths, the exit including
`return dest`), the literal allocations, the conversions and the step `++i`. By hand, because
`dest` was modified earlier in the same full expression and the stepper's absence-of-conflict
check (`pcm_nomods`) only closes an empty modification set:

- `dest++` (`WP.incDec_ptr_byte`, the bound and liveness from `BytesAt` at `dest`);
- the reads of `data` and `i` (`WP.read_var_stackSlot`), of `data[i]` and of `"…"[k]`
  (`WP.index_read_bytes`), and the stores `*… = …` (`WP.assign_bytes_u8`), each with the
  absence of a conflict from a block inequality: two variables (`stackSlot_ne_stackSlot`), a
  variable and owned bytes (`stackSlot_ptr_ne_bytes`);
- the index values: `data[i] >> 4` is `byte / 16` (`shr4_idx`), `data[i] & 15U` is `byte % 16`
  (`and15_idx`); the step `&` is taken by `WP.of_exprPure`, since `pcm_step` abstracts the
  result of `&` and the bound `< 17` would be lost;
- the value `k + 1` that `++i` leaves in `i`.

This theorem is a statement about the body in the PCM logic and is not a conjunct of the
project's goal.
-/

set_option maxRecDepth 100000
set_option maxHeartbeats 4000000

namespace Ngtcp2.Proof.EncodeHex

open C99 Machine C99.Sem C99.Spec C99.Proof C99.Logic SepLogic SepLogic.PCM
open Ngtcp2.Str

/-- The guard `i < n` of a `size_t` loop, evaluated to true. -/
theorem lt_guard_true {x : BitVec 64} {y : BitVec IntKind.u64.bits}
    (h : (if cmpOrd .lt ((BitVec.ofInt 64 (x.toNat : Int)).toNat : Int)
        ((BitVec.ofInt 64 (y.toNat : Int)).toNat : Int) = true then (1 : BitVec 32) else 0) ≠ 0) :
    x.toNat < y.toNat := by
  apply Classical.byContradiction
  intro hlt
  have hy : y.toNat < 2 ^ 64 := y.isLt
  apply h
  simp [cmpOrd, BitVec.ofInt_natCast]
  omega

/-- A fully owned byte list at offset 0 and a byte list at an offset inside it are in
different blocks. -/
theorem full_raw_ne_raw {m : Mem} {b1 b2 o2 : Nat} {q : Frac} {bs1 bs2 : List MemByte}
    {R : PProp} {F : Heaplet} (ho : o2 < bs1.length) (hne : 0 < bs2.length)
    (hs : PCMSt m (PointsToRaw b1 0 Frac.full bs1 ∗ PointsToRaw b2 o2 q bs2 ∗ R) F) : b1 ≠ b2 := by
  intro heq; subst heq
  have h0 : PCMSt m (PointsToRaw b1 0 Frac.full bs1 ∗ PointsToRaw b1 o2 q bs2) F :=
    (hs.conseq (psep_assoc _ _ _).mpr).drop_right
  obtain ⟨_, ⟨h1, h2, hcompat, _, rfl, rfl⟩, _, _⟩ := h0
  have e1 : (Heaplet.bytesSlice b1 0 Frac.full bs1).bytes (b1, o2) = some (Frac.full, bs1[o2]'ho) := by
    simp [Heaplet.bytesSlice, ho]
  have e2 : (Heaplet.bytesSlice b1 o2 q bs2).bytes (b1, o2) = some (q, bs2[0]'hne) := by
    simp [Heaplet.bytesSlice, hne]
  have hc := (hcompat.1 (b1, o2) Frac.full _ q _ e1 e2).1
  simp only [Frac.Compat, Frac.full] at hc; have := q.numPos; omega

/-- The block of a pointer variable is not the block of bytes owned at an offset inside its
block (`BlockInfo`): the variable owns its whole block. -/
theorem stackSlot_ptr_ne_bytes {tags : TypeEnv} {m : Mem} {b1 b2 o2 : Nat}
    {el : CTy} {v : Val} {bm2 : BlockMeta} {q : Frac} {bs2 : List UInt8}
    {R : PProp} {F : Heaplet} (hhi : o2 + 1 ≤ bm2.size) (hne : 0 < bs2.length)
    (hs : PCMSt m ((StackSlot tags b1 (.ptr el) v ∗ BlockInfo b2 bm2 ∗ BytesAt b2 o2 q bs2) ∗ R) F) :
    b1 ≠ b2 := by
  intro heq; subst heq
  have hs := hs.conseq (psep_assoc _ _ _).mp
  unfold StackSlot at hs
  obtain ⟨bm1, hs1⟩ := PCMSt.elim_exists_sep hs
  obtain ⟨⟨_, _, hsz1, _⟩, hs2⟩ := (hs1.conseq (psep_assoc _ _ _).mp).elim_pure_left
  have hs3 : PCMSt m ((BlockInfo b1 bm1 ∗ BlockInfo b1 bm2) ∗
      (PointsTo tags b1 0 Frac.full (CTy.ptr el).stripConst v ∗ BytesAt b1 o2 q bs2 ∗
        Dealloc b1 bm1.size .stack ∗ R)) F :=
    hs2.conseq (by pcm_cancel)
  have hs4 := hs3.conseq (psep_mono_left (BlockInfo_agree b1 bm1 bm2))
  obtain ⟨hbm, hs5⟩ := (hs4.conseq (psep_assoc _ _ _).mp).elim_pure_left
  subst hbm
  have hsP : PCMSt m (PointsTo tags b1 0 Frac.full (CTy.ptr el).stripConst v ∗ BytesAt b1 o2 q bs2 ∗
      (BlockInfo b1 bm1 ∗ Dealloc b1 bm1.size .stack ∗ R)) F :=
    hs5.conseq (by pcm_cancel)
  unfold PointsTo at hsP
  obtain ⟨bm1', hsP1⟩ := PCMSt.elim_exists_sep hsP
  obtain ⟨bs1, hsP2⟩ := PCMSt.elim_exists_sep hsP1
  obtain ⟨⟨henc, _, _⟩, hsP3⟩ := (hsP2.conseq (psep_assoc _ _ _).mp).elim_pure_left
  have hlen1 : bs1.length = 8 := by
    have h1 := encodeTyped?_length tags henc
    have h2 : sizeofTy tags (CTy.ptr el).stripConst = 8 :=
      sizeofTy_scalar tags (rfl : scalarKind? (CTy.ptr el).stripConst = some .ptr)
    omega
  have hsz1' : bm1.size = 8 := by
    have h2 : sizeofTy tags (.ptr el) = 8 := sizeofTy_scalar tags (rfl : scalarKind? (.ptr el) = some .ptr)
    omega
  have hrotRaw : ∀ {A B C D : PProp}, (A ∗ B) ∗ C ∗ D ⊢ B ∗ C ∗ (A ∗ D) :=
    fun {_ _ _ _} => by pcm_cancel
  exact full_raw_ne_raw (bs2 := bs2.map MemByte.byte) (by omega) (by simpa using hne)
    (hsP3.conseq hrotRaw) rfl

/-- Two variables are in different blocks. -/
theorem stackSlot_ne_stackSlot {tags : TypeEnv} {m : Mem} {b1 b2 : BlockId}
    {t1 t2 : CTy} {v1 v2 : Val} {R : PProp} {F : Heaplet}
    (hs : PCMSt m ((StackSlot tags b1 t1 v1 ∗ StackSlot tags b2 t2 v2) ∗ R) F) : b1 ≠ b2 := by
  intro heq; subst heq
  have h1 : PCMSt m (StackSlot tags b1 t1 v1 ∗ StackSlot tags b1 t2 v2) F := hs.drop_right
  unfold StackSlot at h1
  obtain ⟨bm1, h1⟩ := PCMSt.elim_exists_sep h1
  obtain ⟨⟨_, _, _, _⟩, h1⟩ := (h1.conseq (psep_assoc _ _ _).mp).elim_pure_left
  have h2 := h1.conseq (psep_comm _ _).mp
  obtain ⟨bm2, h2⟩ := PCMSt.elim_exists_sep h2
  obtain ⟨⟨_, _, _, _⟩, h2⟩ := (h2.conseq (psep_assoc _ _ _).mp).elim_pure_left
  have hrot : ∀ {A B C D : PProp}, (A ∗ B) ∗ (C ∗ D) ⊢ (A ∗ C) ∗ (B ∗ D) :=
    fun {_ _ _ _} => by pcm_cancel
  have hd : PCMSt m (Dealloc b1 bm2.size .stack ∗ Dealloc b1 bm1.size .stack) F :=
    (h2.conseq hrot).drop_right
  obtain ⟨_, ⟨x, y, hcompat, _, rfl, rfl⟩, _, _⟩ := hd
  rcases hcompat.2.2 b1 with hx | hy
  · simp [Heaplet.deallocOnly] at hx
  · simp [Heaplet.deallocOnly] at hy

/-- A string literal's `CStrVal` at the start of its block, as a byte array: the bytes and
the terminator, with the block's `BlockInfo`. -/
theorem PCMSt.cstrVal_bytes {m : Mem} {bid : BlockId} {q : Frac} {bs : List UInt8}
    {R : PProp} {F : Heaplet}
    (hs : PCMSt m (CStrVal (.ptr bid 0) q bs ∗ R) F) :
    ∃ bm, PCMSt m ((BlockInfo bid bm ∗ BytesAt bid 0 q (bs ++ [0])) ∗ R) F := by
  unfold CStrVal at hs
  obtain ⟨b, hs⟩ := PCMSt.elim_exists_sep hs
  obtain ⟨o, hs⟩ := PCMSt.elim_exists_sep hs
  obtain ⟨hv, hs⟩ := (hs.conseq (psep_assoc _ _ _).mp).elim_pure_left
  unfold CStrAt at hs
  obtain ⟨⟨_, hlim⟩, hs⟩ := (hs.conseq (psep_assoc _ _ _).mp).elim_pure_left
  obtain ⟨bm, hs⟩ := PCMSt.elim_exists_sep hs
  obtain ⟨_, hs⟩ := (hs.conseq (psep_assoc _ _ _).mp).elim_pure_left
  injection hv with hb ho
  subst hb
  have ho0 : o = 0 := by
    have h1 := int64_ofInt_nat_toInt (o := o) (by omega)
    rw [← ho] at h1
    have h0 : (0 : Int64).toInt = 0 := rfl
    omega
  subst ho0
  refine ⟨bm, hs.conseq (psep_mono_left (psep_mono_right ?_))⟩
  unfold BytesAt
  simp only [List.map_append, List.map_cons, List.map_nil]
  exact Entails.refl _

/-- Name the value of the first slot of an assertion. -/
theorem PCMSt.name_slot {m : Mem} {tags : TypeEnv} {b : BlockId} {ty : CTy} {v : Val} {R : PProp}
    {F : Heaplet} (h : PCMSt m (StackSlot tags b ty v ∗ R) F) :
    ∃ v', v' = v ∧ PCMSt m (StackSlot tags b ty v' ∗ R) F :=
  ⟨v, rfl, h⟩

/-- The index `data[i] >> 4`: the byte promoted to `int`, shifted. -/
theorem shr4_idx (c : Nat) (hc : c < 256) :
    (if IntKind.u8.promote.signed = true then
      ((BitVec.ofInt IntKind.u8.promote.bits
              (if IntKind.u8.signed = true then (BitVec.ofNat IntKind.u8.bits c).toInt
              else ↑(BitVec.ofNat IntKind.u8.bits c).toNat)).sshiftRight
          (if IntKind.i32.signed = true then (BitVec.ofInt IntKind.i32.bits 4).toInt
            else ↑(BitVec.ofInt IntKind.i32.bits 4).toNat).toNat).toInt
    else
      ↑((BitVec.ofInt IntKind.u8.promote.bits
                (if IntKind.u8.signed = true then (BitVec.ofNat IntKind.u8.bits c).toInt
                else ↑(BitVec.ofNat IntKind.u8.bits c).toNat)).sshiftRight
            (if IntKind.i32.signed = true then (BitVec.ofInt IntKind.i32.bits 4).toInt
              else ↑(BitVec.ofInt IntKind.i32.bits 4).toNat).toNat).toNat) =
    ((c / 16 : Nat) : Int) := by
  show ((BitVec.ofInt 32 ((c % 2 ^ 8 : Nat) : Int)).sshiftRight 4).toInt = _
  rw [BitVec.toInt_sshiftRight, Int.shiftRight_eq_div_pow, BitVec.toInt_ofInt, Nat.mod_eq_of_lt hc]
  rw [Int.bmod_eq_of_le (by omega) (by omega)]
  omega

/-- The index `data[i] & 15U`: the byte converted to `unsigned int`, masked. -/
theorem and15_idx (c : Nat) (hc : c < 256) :
    (if (IntKind.u8.usualArith IntKind.u32).signed = true then
      (BitVec.ofInt (IntKind.u8.usualArith IntKind.u32).bits
          (if IntKind.u8.signed = true then (BitVec.ofNat IntKind.u8.bits c).toInt
          else ↑(BitVec.ofNat IntKind.u8.bits c).toNat) &&&
        BitVec.ofInt (IntKind.u8.usualArith IntKind.u32).bits
          (if IntKind.u32.signed = true then (BitVec.ofInt IntKind.u32.bits 15).toInt
          else ↑(BitVec.ofInt IntKind.u32.bits 15).toNat)).toInt
    else
      ↑(BitVec.ofInt (IntKind.u8.usualArith IntKind.u32).bits
          (if IntKind.u8.signed = true then (BitVec.ofNat IntKind.u8.bits c).toInt
          else ↑(BitVec.ofNat IntKind.u8.bits c).toNat) &&&
        BitVec.ofInt (IntKind.u8.usualArith IntKind.u32).bits
          (if IntKind.u32.signed = true then (BitVec.ofInt IntKind.u32.bits 15).toInt
          else ↑(BitVec.ofInt IntKind.u32.bits 15).toNat)).toNat) =
    ((c % 16 : Nat) : Int) := by
  show (((BitVec.ofInt 32 ((c % 2 ^ 8 : Nat) : Int) &&& BitVec.ofInt 32 ((15 % 2 ^ 32 : Nat) : Int)).toNat : Nat) : Int) = _
  congr 1
  rw [BitVec.toNat_and, BitVec.toNat_ofInt, BitVec.toNat_ofInt, Nat.mod_eq_of_lt hc]
  have h15 : (((15 % 2 ^ 32 : Nat) : Int) % ((2 ^ 32 : Nat) : Int)).toNat = 15 := by decide
  have hc' : (((c : Nat) : Int) % ((2 ^ 32 : Nat) : Int)).toNat = c := by omega
  rw [h15, hc']
  exact Nat.and_two_pow_sub_one_eq_mod c 4

/-- Ghost of `ngtcp2_encode_hex(dest, data, len)`. -/
structure Ghost where
  bd : BlockId
  od : Nat
  bmd : BlockMeta
  ws : List UInt8
  bs : BlockId
  os : Nat
  qs : Frac
  bms : BlockMeta
  ds : List UInt8
  nv : BitVec 64

def encodeHexSpec : PCMFnSpec where
  paramTys := sourceTU_fn_ngtcp2_encode_hex.params.map (·.ty)
  retTy := sourceTU_fn_ngtcp2_encode_hex.retTy
  ghost := Ghost
  pre := fun g args =>
    ⌜args = [.ptr g.bd (Int64.ofInt (g.od : Int)), .ptr g.bs (Int64.ofInt (g.os : Int)),
        .int .u64 g.nv] ∧ g.ds.length = g.nv.toNat ∧ g.ws.length = 2 * g.nv.toNat ∧
      g.bmd.perm = .rw⌝ ∗
    BlockInfo g.bd g.bmd ∗ BytesAt g.bd g.od Frac.full g.ws ∗
    BlockInfo g.bs g.bms ∗ BytesAt g.bs g.os g.qs g.ds
  post := fun g _ rv =>
    ⌜PCMRetCanon sourceTU_fn_ngtcp2_encode_hex.retTy rv⌝ ∗
    BlockInfo g.bd g.bmd ∗
    pexists (fun ws' : List UInt8 => ⌜ws'.length = 2 * g.nv.toNat⌝ ∗ BytesAt g.bd g.od Frac.full ws') ∗
    BlockInfo g.bs g.bms ∗ BytesAt g.bs g.os g.qs g.ds

theorem ngtcp2_encode_hex_body {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat} :
    PCMBodyValid prog cfg ext n "ngtcp2_encode_hex" sourceTU_fn_ngtcp2_encode_hex encodeHexSpec := by
  pcm_enter
  rename_i dS sS _ _
  rcases _g with ⟨bd, od, bmd, ws, bs, os, qs, bms, ds, nv⟩
  have hS := _hSt.elim_pure_sep_right
  clear _hSt
  obtain ⟨⟨heq, hld, hlw, hrw⟩, _hSt⟩ := hS
  dsimp only at heq hld hlw hrw _hSt hk
  injection heq with _ha0 heq
  injection heq with _ha1 heq
  injection heq with _ha2 _
  subst _ha0 _ha1
  injection _ha2 with _ h2
  subst h2
  pcm_run
  obtain ⟨N, hN⟩ : ∃ N, _bv.toNat = N := ⟨_, rfl⟩
  replace hld : ds.length = N := by rw [← hN]; exact hld
  replace hlw : ws.length = 2 * N := by rw [← hN]; exact hlw
  have hN64 : N < 2 ^ 64 := by rw [← hN]; exact _bv.isLt
  let I : Nat × List UInt8 → PProp := fun p =>
    ⌜p.1 ≤ N ∧ p.2.length = 2 * N⌝ ∗
    StackSlot prog.tags _bid (CTy.typedef "size_t" (CTy.int IntKind.u64))
        (Val.int IntKind.u64 (BitVec.ofNat 64 p.1)) ∗
    StackSlot prog.tags dS (CTy.typedef "uint8_t" (CTy.typedef "__uint8_t" (CTy.int IntKind.u8))).ptr
        (Val.ptr bd (Int64.ofInt ((od + 2 * p.1 : Nat) : Int))) ∗
    StackSlot prog.tags sS (CTy.typedef "uint8_t" (CTy.typedef "__uint8_t" (CTy.int IntKind.u8))).const_.ptr
        (Val.ptr bs (Int64.ofInt ↑os)) ∗
    StackSlot prog.tags _b (CTy.typedef "size_t" (CTy.int IntKind.u64)) (Val.int IntKind.u64 _bv) ∗
    BlockInfo bd bmd ∗ BytesAt bd od Frac.full p.2 ∗ BlockInfo bs bms ∗ BytesAt bs os qs ds
  refine WP.forCond_inv I (a0 := (0, ws)) (F := _F) ?_ ?_ ?_
  · refine _hSt.conseq ?_
    refine psep_pure_intro_left ⟨Nat.zero_le _, hlw⟩ ?_
    exact Entails.refl _
  · intro a mL osL hIa
    exact ⟨_, rfl⟩
  · intro j hj hIH a mL osL hIa s1 hd
    replace hk := fun rv m' os' h t => WP.le hj (hk rv m' os' h t)
    rcases a with ⟨kk, w⟩
    obtain ⟨⟨hkLe, hlw'⟩, _hSt⟩ := hIa.elim_pure_left
    dsimp only [stepDet, stepExprPure] at hd
    injection hd with hEq; injection hEq with hEq; subst hEq
    dsimp only
    dsimp only at _hSt hkLe hlw'
    have hkLt64 : kk < 2 ^ 64 := by omega
    pcm_run
    · have hlt : kk < N := by
        have h1 := lt_guard_true _hbr
        simp only [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hkLt64] at h1
        rw [← hN]; exact h1
      have hbD := PCMSt.bytesAt_bound (by omega) (_hSt.conseq
        ((by pcm_frame : _ ⊢ (BlockInfo bd bmd ∗ BytesAt bd od Frac.full w) ∗ _).trans (psep_assoc _ _ _).mp))
      have hlD := PCMSt.bytesAt_live (by omega) (_hSt.conseq
        ((by pcm_frame : _ ⊢ (BlockInfo bd bmd ∗ BytesAt bd od Frac.full w) ∗ _).trans (psep_assoc _ _ _).mp))
      have hsz : sizeofTy prog.tags (CTy.typedef "uint8_t" (CTy.typedef "__uint8_t" (CTy.int IntKind.u8))) = 1 := by
        rw [sizeofTy_scalar prog.tags (sk := .int .u8) rfl]; rfl
      refine WP.incDec_ptr_byte (b := bd) (o := od + 2 * kk) (bm := bmd) (Or.inr rfl) rfl rfl hsz
        (by pcm_nomods) (by omega) hlD (by pcm_get_st) ?_
      intro m1 _hSt
      have hneDS : dS ≠ sS := stackSlot_ne_stackSlot (_hSt.conseq (by pcm_frame : _ ⊢
        (StackSlot prog.tags dS (CTy.typedef "uint8_t" (CTy.typedef "__uint8_t" (CTy.int IntKind.u8))).ptr
          (Val.ptr bd (Int64.ofInt ((od + 2 * kk + 1 : Nat) : Int))) ∗
        StackSlot prog.tags sS (CTy.typedef "uint8_t" (CTy.typedef "__uint8_t" (CTy.int IntKind.u8))).const_.ptr
          (Val.ptr bs (Int64.ofInt ↑os))) ∗ _))
      have hneDI : dS ≠ _bid := stackSlot_ne_stackSlot (_hSt.conseq (by pcm_frame : _ ⊢
        (StackSlot prog.tags dS (CTy.typedef "uint8_t" (CTy.typedef "__uint8_t" (CTy.int IntKind.u8))).ptr
          (Val.ptr bd (Int64.ofInt ((od + 2 * kk + 1 : Nat) : Int))) ∗
        StackSlot prog.tags _bid (CTy.typedef "size_t" (CTy.int IntKind.u64))
          (Val.int IntKind.u64 (BitVec.ofNat 64 kk))) ∗ _))
      have hneDd : dS ≠ bd := stackSlot_ptr_ne_bytes (by omega) (by omega) (_hSt.conseq
        (by pcm_frame : _ ⊢ (StackSlot prog.tags dS (CTy.typedef "uint8_t" (CTy.typedef "__uint8_t" (CTy.int IntKind.u8))).ptr
          (Val.ptr bd (Int64.ofInt ((od + 2 * kk + 1 : Nat) : Int))) ∗ BlockInfo bd bmd ∗ BytesAt bd od Frac.full w) ∗ _))
      have hbS := PCMSt.bytesAt_bound (by omega) (_hSt.conseq
        ((by pcm_frame : _ ⊢ (BlockInfo bs bms ∗ BytesAt bs os qs ds) ∗ _).trans (psep_assoc _ _ _).mp))
      have hneDs : dS ≠ bs := stackSlot_ptr_ne_bytes (by omega) (by omega) (_hSt.conseq
        (by pcm_frame : _ ⊢ (StackSlot prog.tags dS (CTy.typedef "uint8_t" (CTy.typedef "__uint8_t" (CTy.int IntKind.u8))).ptr
          (Val.ptr bd (Int64.ofInt ((od + 2 * kk + 1 : Nat) : Int))) ∗ BlockInfo bs bms ∗ BytesAt bs os qs ds) ∗ _))
      pcm_run
      obtain ⟨bmS, _hSt⟩ := PCMSt.cstrVal_bytes _hSt
      have hlenS : "0123456789abcdef".toUTF8.data.toList.length = 16 := by decide
      generalize "0123456789abcdef".toUTF8.data.toList = hexs at _hSt hlenS
      refine WP.read_var_stackSlot (by pcm_lookup) rfl rfl (by simp [C99.ModSet.conflicts, hneDS])
        (by pcm_get_st) ?_
      intro _hcanD
      pcm_run
      refine WP.read_var_stackSlot (by pcm_lookup) rfl rfl (by simp [C99.ModSet.conflicts, hneDI])
        (by pcm_get_st) ?_
      intro _hcanI
      pcm_run
      refine WP.index_read_bytes (b := bs) (o := os) (i := kk) (bm := bms) (q := qs) (bs := ds)
        rfl rfl (Or.inl rfl)
        (_hSt.conseq (by pcm_frame : _ ⊢ (BlockInfo bs bms ∗ BytesAt bs os qs ds) ∗ _)) rfl
        (by simp only [IntKind.signed, ↓reduceIte, Bool.false_eq_true]
            exact congrArg (fun x : Nat => (x : Int)) (Nat.mod_eq_of_lt hkLt64)) (by omega)
        (by simp [C99.ModSet.conflicts, hneDs]) ?_
      intro _
      pcm_step
      pcm_step
      pcm_step
      have hbStr := PCMSt.bytesAt_bound (by simp) (_hSt.conseq
        ((by pcm_frame : _ ⊢ (BlockInfo _sbid bmS ∗ BytesAt _sbid 0 Frac.full (hexs ++ [0])) ∗ _).trans
          (psep_assoc _ _ _).mp))
      have hneDstr : dS ≠ _sbid := stackSlot_ptr_ne_bytes (by simp at hbStr; omega) (by simp) (_hSt.conseq
        (by pcm_frame : _ ⊢ (StackSlot prog.tags dS (CTy.typedef "uint8_t" (CTy.typedef "__uint8_t" (CTy.int IntKind.u8))).ptr
          (Val.ptr bd (Int64.ofInt ((od + 2 * kk + 1 : Nat) : Int))) ∗ BlockInfo _sbid bmS ∗
          BytesAt _sbid 0 Frac.full (hexs ++ [0])) ∗ _))
      have hc : (ds.getD kk 0).toNat < 256 := (ds.getD kk 0).toNat_lt
      refine WP.index_read_bytes (b := _sbid) (o := 0) (i := (ds.getD kk 0).toNat / 16) (bm := bmS)
        (q := Frac.full) (bs := hexs ++ [0]) rfl rfl (Or.inr rfl)
        (_hSt.conseq (by pcm_frame : _ ⊢ (BlockInfo _sbid bmS ∗ BytesAt _sbid 0 Frac.full (hexs ++ [0])) ∗ _))
        rfl (shr4_idx _ hc)
        (by rw [List.length_append, hlenS, List.length_singleton]; omega)
        (by simp [C99.ModSet.conflicts, hneDstr]) ?_
      intro _
      pcm_step
      rename_i c1 _
      refine WP.assign_bytes_u8 (b := bd) (o := od) (i := 2 * kk) (bm := bmd) (bs := w) rfl rfl
        (_hSt.conseq (by pcm_frame : _ ⊢ (BlockInfo bd bmd ∗ BytesAt bd od Frac.full w) ∗ _)) hrw
        (by omega) (by simp [C99.ModSet.conflicts, hneDd]) (by pcm_cast) ?_
      intro m2 _hSt
      pcm_run
      -- The second statement, `*dest++ = "…"[data[i] & 15U]`.
      have hlD2 := PCMSt.bytesAt_live (by simp; omega) (_hSt.conseq
        ((by pcm_frame : _ ⊢ (BlockInfo bd bmd ∗ BytesAt bd od Frac.full (w.set (2 * kk) _)) ∗ _).trans
          (psep_assoc _ _ _).mp))
      refine WP.incDec_ptr_byte (b := bd) (o := od + 2 * kk + 1) (bm := bmd) (Or.inr rfl) rfl rfl hsz
        (by pcm_nomods) (by omega) hlD2 (by pcm_get_st) ?_
      intro m3 _hSt
      pcm_run
      obtain ⟨bmS2, _hSt⟩ := PCMSt.cstrVal_bytes _hSt
      have hlenS2 : "0123456789abcdef".toUTF8.data.toList.length = 16 := by decide
      generalize "0123456789abcdef".toUTF8.data.toList = hexs2 at _hSt hlenS2
      refine WP.read_var_stackSlot (by pcm_lookup) rfl rfl (by simp [C99.ModSet.conflicts, hneDS])
        (by pcm_get_st) ?_
      intro _hcanD2
      pcm_run
      refine WP.read_var_stackSlot (by pcm_lookup) rfl rfl (by simp [C99.ModSet.conflicts, hneDI])
        (by pcm_get_st) ?_
      intro _hcanI2
      pcm_run
      refine WP.index_read_bytes (b := bs) (o := os) (i := kk) (bm := bms) (q := qs) (bs := ds)
        rfl rfl (Or.inl rfl)
        (_hSt.conseq (by pcm_frame : _ ⊢ (BlockInfo bs bms ∗ BytesAt bs os qs ds) ∗ _)) rfl
        (by simp only [IntKind.signed, ↓reduceIte, Bool.false_eq_true]
            exact congrArg (fun x : Nat => (x : Int)) (Nat.mod_eq_of_lt hkLt64)) (by omega)
        (by simp [C99.ModSet.conflicts, hneDs]) ?_
      intro _
      pcm_step
      pcm_step
      refine WP.of_exprPure rfl ?_
      have hbStr2 := PCMSt.bytesAt_bound (by simp) (_hSt.conseq
        ((by pcm_frame : _ ⊢ (BlockInfo _sbid bmS2 ∗ BytesAt _sbid 0 Frac.full (hexs2 ++ [0])) ∗ _).trans
          (psep_assoc _ _ _).mp))
      have hneDstr2 : dS ≠ _sbid := stackSlot_ptr_ne_bytes (by simp at hbStr2; omega) (by simp) (_hSt.conseq
        (by pcm_frame : _ ⊢ (StackSlot prog.tags dS (CTy.typedef "uint8_t" (CTy.typedef "__uint8_t" (CTy.int IntKind.u8))).ptr
          (Val.ptr bd (Int64.ofInt ((od + 2 * kk + 1 + 1 : Nat) : Int))) ∗ BlockInfo _sbid bmS2 ∗
          BytesAt _sbid 0 Frac.full (hexs2 ++ [0])) ∗ _))
      refine WP.index_read_bytes (b := _sbid) (o := 0) (i := (ds.getD kk 0).toNat % 16) (bm := bmS2)
        (q := Frac.full) (bs := hexs2 ++ [0]) rfl rfl (Or.inr rfl)
        (_hSt.conseq (by pcm_frame : _ ⊢ (BlockInfo _sbid bmS2 ∗ BytesAt _sbid 0 Frac.full (hexs2 ++ [0])) ∗ _))
        rfl (and15_idx _ hc)
        (by rw [List.length_append, hlenS2, List.length_singleton]; omega)
        (by simp [C99.ModSet.conflicts, hneDstr2]) ?_
      intro _
      pcm_step
      refine WP.assign_bytes_u8 (b := bd) (o := od) (i := 2 * kk + 1) (bm := bmd)
        (bs := w.set (2 * kk) _) rfl rfl
        (_hSt.conseq (by pcm_frame : _ ⊢ (BlockInfo bd bmd ∗ BytesAt bd od Frac.full (w.set (2 * kk) _)) ∗ _)) hrw
        (by simp; omega) (by simp [C99.ModSet.conflicts, hneDd]) (by pcm_cast) ?_
      intro m4 _hSt
      pcm_run
      dsimp only [loopNext]
      pcm_run
      obtain ⟨v, hv', _hSt⟩ := PCMSt.name_slot _hSt
      have hv2 : v = Val.int .u64 (BitVec.ofNat 64 (kk + 1)) := by
        rw [hv']
        refine congrArg (Val.int IntKind.u64) ?_
        apply BitVec.eq_of_toNat_eq
        have hua : IntKind.u64.usualArith IntKind.i32 = .u64 := rfl
        simp only [hua]
        simp [IntKind.signed, IntKind.bits]
        simp only [hua]
        have hr : (BitVec.ofNat 64 (kk + 1)).toNat = kk + 1 := by
          rw [BitVec.toNat_ofNat]; omega
        refine Eq.trans ?_ hr.symm
        omega
      rw [hv2] at _hSt
      have hp : od + 2 * kk + 1 + 1 = od + 2 * (kk + 1) := by omega
      rw [hp] at _hSt
      have h1 := (_hSt.conseq (by pcm_frame : _ ⊢ (
        StackSlot prog.tags _bid (CTy.typedef "size_t" (CTy.int IntKind.u64))
          (Val.int IntKind.u64 (BitVec.ofNat 64 (kk + 1))) ∗
        StackSlot prog.tags dS (CTy.typedef "uint8_t" (CTy.typedef "__uint8_t" (CTy.int IntKind.u8))).ptr
          (Val.ptr bd (Int64.ofInt ((od + 2 * (kk + 1) : Nat) : Int))) ∗
        StackSlot prog.tags sS (CTy.typedef "uint8_t" (CTy.typedef "__uint8_t" (CTy.int IntKind.u8))).const_.ptr
          (Val.ptr bs (Int64.ofInt ↑os)) ∗
        StackSlot prog.tags _b (CTy.typedef "size_t" (CTy.int IntKind.u64)) (Val.int IntKind.u64 _bv) ∗
        BlockInfo bd bmd ∗ BytesAt bd od Frac.full ((w.set (2 * kk) _).set (2 * kk + 1) _) ∗
        BlockInfo bs bms ∗ BytesAt bs os qs ds) ∗ _)).drop_right
      refine hIH (kk + 1, _) _ _ (h1.conseq (psep_pure_intro_left ⟨by omega, ?_⟩ (Entails.refl _)))
      simp only [List.length_set]
      exact hlw'
    · exact psep_mono_right (psep_mono_left (pexists_intro w
        (psep_pure_intro_left (by rw [hlw']; exact congrArg (2 * ·) hN.symm) (Entails.refl _))))

/--
info: 'Ngtcp2.Proof.EncodeHex.ngtcp2_encode_hex_body' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in #print axioms ngtcp2_encode_hex_body

end Ngtcp2.Proof.EncodeHex
