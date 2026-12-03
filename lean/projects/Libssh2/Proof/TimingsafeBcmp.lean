import Libssh2.Code.src.«misc.c»
import SepLogic.PCM.AutoSegment

/-!
# `src/misc.c`: `ssh2_timingsafe_bcmp`

`ssh2_timingsafe_bcmp(b1, b2, n)` compares `n` bytes in constant time:
`for (; n > 0; n--) ret |= *p1++ ^ *p2++; return ret != 0;` with `p1 = b1`, `p2 = b2`.
`ssh2_timingsafe_bcmp_body` proves the body in `SepLogic.PCM`:

- `b1` and `b2` point at any offsets `oa`, `ob` of any blocks; each owns exactly `n` readable
  bytes (`BytesAt`, any fraction, any contents) with the block's `BlockInfo`; `n` is any
  `size_t`, zero included. The two buffers may be the same bytes (or overlap): the caller
  splits its fraction between the two `BytesAt` atoms (`BlockInfo` is duplicable).
- The footprint is handed back unchanged and the result is a canonical `int`.

The loop is proved with `WP.forCond_inv` (the loop rule with the function's own frame) and the
invariant `I (k, nb, acc)`: `n` holds `nb` with `nb + k` the initial `n`, `p1` and `p2` point
`k` bytes past `b1` and `b2`, `ret` holds some `int` `acc`, the rest unchanged. `pcm_run`
runs the code before the loop, the guard (both paths), the code after the loop and the parts
of the body between the steps below, which are by hand:

- `p1++`, `p2++` (`WP.incDec_ptr_byte`; the bound `o + k + 1 ≤ size` from `BytesAt`) and the
  reads `*p1`, `*p2` at `o + k` inside the owned bytes (`WP.deref_read_bytesAt_u8`). The read
  and the store `ret |= …` happen after a pointer variable was written in the same full
  expression, so the absence of a conflict needs the blocks to differ: a variable's block is
  neither the other variable's (`stackSlot_ne_stackSlot`) nor the block of the buffer
  (`stackSlot_ptr_ne_bytes`). `pcm_nomods` closes such goals only when nothing was modified.
- `ret |= …` (`WP.assign_op_stackSlot`, for the same reason).
- `n--` (`WP.incDec_stackSlot` with `applyBinary_u64_dec`) and the step back to the header
  (`WP.forStep_pcm`).

This theorem is a statement about the body in the PCM logic and is not a conjunct of the
project's goal.
-/

set_option maxRecDepth 100000
set_option maxHeartbeats 4000000

namespace Libssh2.Proof.TimingsafeBcmp

open C99 Machine C99.Sem C99.Spec C99.Proof C99.Logic SepLogic SepLogic.PCM
open Libssh2.Misc

/-- `n - 1` on a `size_t` holding `nb > 0`: the step of `n--`. -/
theorem applyBinary_u64_dec {cfg : PointerConfig} {tags : TypeEnv} {m : Mem} {lty : CTy}
    {nb : BitVec 64} (hu : lty.unqual = .int .u64) (hpos : 0 < nb.toNat) :
    applyBinary cfg tags m .add (.int .u64 nb) lty (.int .i32 (BitVec.ofInt 32 (-1))) (.int .i32) =
      some (.int .u64 (BitVec.ofNat 64 (nb.toNat - 1)), .int .u64) := by
  have hua : IntKind.u64.usualArith IntKind.i32 = .u64 := rfl
  unfold applyBinary evalIntBinary valAsInt? ofIntExact
  simp only [hu, hua, CTy.isPtr, CTy.unqual, Bool.false_or, Bool.false_eq_true, ↓reduceIte,
    IntKind.signed, IntKind.bits, bind, Option.bind, pure]
  change some (Val.int .u64 (BitVec.ofInt 64 (↑(BitVec.ofInt 64 ↑nb.toNat).toNat +
    ↑(BitVec.ofInt 64 (BitVec.ofInt 32 (-1)).toInt).toNat)), CTy.int .u64) = _
  have hn : nb.toNat < 2 ^ 64 := nb.isLt
  have e : BitVec.ofInt 64 (↑(BitVec.ofInt 64 ↑nb.toNat).toNat +
      ↑(BitVec.ofInt 64 (BitVec.ofInt 32 (-1)).toInt).toNat) = BitVec.ofNat 64 (nb.toNat - 1) := by
    apply BitVec.eq_of_toNat_eq
    have e1 : (BitVec.ofInt 32 (-1)).toInt = -1 := by decide
    rw [e1]
    simp only [BitVec.toNat_ofInt, BitVec.toNat_ofNat]
    omega
  rw [e]

/-- The guard `n > 0` of a `size_t` loop, evaluated to true. -/
theorem gt_guard_true {y : BitVec IntKind.u64.bits}
    (h : (if cmpOrd .gt ((BitVec.ofInt 64 (y.toNat : Int)).toNat : Int)
        ((BitVec.ofInt 64 (BitVec.ofInt 32 0).toInt).toNat : Int) = true then (1 : BitVec 32) else 0) ≠ 0) :
    0 < y.toNat := by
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

/-- Ghost of `ssh2_timingsafe_bcmp(b1, b2, n)`. -/
structure Ghost where
  ba : BlockId
  oa : Nat
  qa : Frac
  bma : BlockMeta
  as : List UInt8
  bb : BlockId
  ob : Nat
  qb : Frac
  bmb : BlockMeta
  bs : List UInt8
  nv : BitVec 64

/-- Name the value of the first slot of an assertion. -/
theorem PCMSt.name_slot {m : Mem} {tags : TypeEnv} {b : BlockId} {ty : CTy} {v : Val} {R : PProp}
    {F : Heaplet} (h : PCMSt m (StackSlot tags b ty v ∗ R) F) :
    ∃ v', v' = v ∧ PCMSt m (StackSlot tags b ty v' ∗ R) F :=
  ⟨v, rfl, h⟩

def bcmpSpec : PCMFnSpec where
  paramTys := sourceTU_fn_ssh2_timingsafe_bcmp.params.map (·.ty)
  retTy := sourceTU_fn_ssh2_timingsafe_bcmp.retTy
  ghost := Ghost
  pre := fun g args =>
    ⌜args = [.ptr g.ba (Int64.ofInt (g.oa : Int)), .ptr g.bb (Int64.ofInt (g.ob : Int)),
        .int .u64 g.nv] ∧ g.as.length = g.nv.toNat ∧ g.bs.length = g.nv.toNat⌝ ∗
    BlockInfo g.ba g.bma ∗ BytesAt g.ba g.oa g.qa g.as ∗
    BlockInfo g.bb g.bmb ∗ BytesAt g.bb g.ob g.qb g.bs
  post := fun g _ rv =>
    ⌜PCMRetCanon sourceTU_fn_ssh2_timingsafe_bcmp.retTy rv⌝ ∗
    BlockInfo g.ba g.bma ∗ BytesAt g.ba g.oa g.qa g.as ∗
    BlockInfo g.bb g.bmb ∗ BytesAt g.bb g.ob g.qb g.bs

theorem ssh2_timingsafe_bcmp_body {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat} :
    PCMBodyValid prog cfg ext n "ssh2_timingsafe_bcmp" sourceTU_fn_ssh2_timingsafe_bcmp bcmpSpec := by
  pcm_enter
  rcases _g with ⟨ba, oa, qa, bma, as, bb, ob, qb, bmb, bs, nv⟩
  have hS := _hSt.elim_pure_sep_right
  clear _hSt
  obtain ⟨⟨heq, hla, hlb⟩, _hSt⟩ := hS
  dsimp only at heq hla hlb _hSt hk
  injection heq with _ha0 heq
  injection heq with _ha1 heq
  injection heq with _ha2 _
  subst _ha0 _ha1
  injection _ha2 with _ h2
  subst h2
  pcm_run
  -- `pcm_run` stops at the loop header; the slots are named here.
  rename_i b1S b2S _ _ _ _ _ _ p1S _ p2S _
  -- Invariant after `k` iterations: `n` holds `nb` with `nb + k == n₀`, `p1`, `p2` have moved
  -- by `k`, `ret` holds some `int`, the rest unchanged.
  let I : Nat × BitVec 64 × Val → PProp := fun p =>
    ⌜p.2.1.toNat + p.1 = _bv.toNat ∧ ∃ x, p.2.2 = Val.int IntKind.i32 x⌝ ∗
    (StackSlot prog.tags _bid (CTy.int IntKind.i32) p.2.2 ∗
     StackSlot prog.tags p2S (CTy.int IntKind.u8).const_.ptr
       (Val.ptr bb (Int64.ofInt ((ob + p.1 : Nat) : Int))) ∗
     StackSlot prog.tags p1S (CTy.int IntKind.u8).const_.ptr
       (Val.ptr ba (Int64.ofInt ((oa + p.1 : Nat) : Int))) ∗
     (StackSlot prog.tags b1S CTy.void.const_.ptr (Val.ptr ba (Int64.ofInt ↑oa)) ∗
      StackSlot prog.tags b2S CTy.void.const_.ptr (Val.ptr bb (Int64.ofInt ↑ob)) ∗
      StackSlot prog.tags _b (CTy.typedef "size_t" (CTy.int IntKind.u64)) (Val.int IntKind.u64 p.2.1) ∗
      pemp) ∗
     BlockInfo ba bma ∗ BytesAt ba oa qa as ∗ BlockInfo bb bmb ∗ BytesAt bb ob qb bs)
  refine WP.forCond_inv I (a0 := (0, _bv, Val.int IntKind.i32 (BitVec.ofInt IntKind.i32.bits 0)))
    (F := _F) ?_ ?_ ?_
  · refine _hSt.conseq ?_
    exact psep_pure_intro_left ⟨rfl, _, rfl⟩ (Entails.refl _)
  · intro a mL osL hIa
    exact ⟨_, rfl⟩
  · intro j hj hIH a mL osL hIa s1 hd
    replace hk := fun rv m' os' h t => WP.le hj (hk rv m' os' h t)
    rcases a with ⟨kk, nb, acc⟩
    obtain ⟨⟨hkn, x, hx⟩, _hSt⟩ := hIa.elim_pure_left
    subst hx
    dsimp only [stepDet, stepExprPure] at hd
    injection hd with hEq; injection hEq with hEq; subst hEq
    dsimp only
    dsimp only at _hSt hkn
    pcm_run
    -- The path that stays in the loop, at `*p1++`.
    have hpos : 0 < nb.toNat := gt_guard_true _hbr
    have eA : as.length = nb.toNat + kk := hla.trans hkn.symm
    have eB : bs.length = nb.toNat + kk := hlb.trans hkn.symm
    have hkA : kk < as.length := by omega
    have hkB : kk < bs.length := by omega
    have hbA := PCMSt.bytesAt_bound (by omega) (_hSt.conseq
      ((by pcm_frame : _ ⊢ (BlockInfo ba bma ∗ BytesAt ba oa qa as) ∗ _).trans (psep_assoc _ _ _).mp))
    have hbB := PCMSt.bytesAt_bound (by omega) (_hSt.conseq
      ((by pcm_frame : _ ⊢ (BlockInfo bb bmb ∗ BytesAt bb ob qb bs) ∗ _).trans (psep_assoc _ _ _).mp))
    have hlA := PCMSt.bytesAt_live (by omega) (_hSt.conseq
      ((by pcm_frame : _ ⊢ (BlockInfo ba bma ∗ BytesAt ba oa qa as) ∗ _).trans (psep_assoc _ _ _).mp))
    have hne1A : p1S ≠ ba := stackSlot_ptr_ne_bytes (by omega) (by omega) (_hSt.conseq
      (by pcm_frame : _ ⊢ (StackSlot prog.tags p1S (CTy.int IntKind.u8).const_.ptr
        (Val.ptr ba (Int64.ofInt ((oa + kk : Nat) : Int))) ∗ BlockInfo ba bma ∗ BytesAt ba oa qa as) ∗ _))
    have hne1B : p1S ≠ bb := stackSlot_ptr_ne_bytes (by omega) (by omega) (_hSt.conseq
      (by pcm_frame : _ ⊢ (StackSlot prog.tags p1S (CTy.int IntKind.u8).const_.ptr
        (Val.ptr ba (Int64.ofInt ((oa + kk : Nat) : Int))) ∗ BlockInfo bb bmb ∗ BytesAt bb ob qb bs) ∗ _))
    have hne2B : p2S ≠ bb := stackSlot_ptr_ne_bytes (by omega) (by omega) (_hSt.conseq
      (by pcm_frame : _ ⊢ (StackSlot prog.tags p2S (CTy.int IntKind.u8).const_.ptr
        (Val.ptr bb (Int64.ofInt ((ob + kk : Nat) : Int))) ∗ BlockInfo bb bmb ∗ BytesAt bb ob qb bs) ∗ _))
    have hne12 : p1S ≠ p2S := stackSlot_ne_stackSlot (_hSt.conseq
      (by pcm_frame : _ ⊢ (StackSlot prog.tags p1S (CTy.int IntKind.u8).const_.ptr
        (Val.ptr ba (Int64.ofInt ((oa + kk : Nat) : Int))) ∗
        StackSlot prog.tags p2S (CTy.int IntKind.u8).const_.ptr
        (Val.ptr bb (Int64.ofInt ((ob + kk : Nat) : Int)))) ∗ _))
    have hneR1 : _bid ≠ p1S := stackSlot_ne_stackSlot (_hSt.conseq
      (by pcm_frame : _ ⊢ (StackSlot prog.tags _bid (CTy.int IntKind.i32) (Val.int IntKind.i32 x) ∗
        StackSlot prog.tags p1S (CTy.int IntKind.u8).const_.ptr
        (Val.ptr ba (Int64.ofInt ((oa + kk : Nat) : Int)))) ∗ _))
    have hneR2 : _bid ≠ p2S := stackSlot_ne_stackSlot (_hSt.conseq
      (by pcm_frame : _ ⊢ (StackSlot prog.tags _bid (CTy.int IntKind.i32) (Val.int IntKind.i32 x) ∗
        StackSlot prog.tags p2S (CTy.int IntKind.u8).const_.ptr
        (Val.ptr bb (Int64.ofInt ((ob + kk : Nat) : Int)))) ∗ _))
    have hsz : sizeofTy prog.tags (CTy.int IntKind.u8).const_ = 1 := by
      rw [sizeofTy_scalar prog.tags (sk := .int .u8) rfl]; rfl
    refine WP.incDec_ptr_byte (b := ba) (o := oa + kk) (bm := bma) (Or.inr rfl) rfl rfl hsz
      (by pcm_nomods) (by omega) hlA (by pcm_get_st) ?_
    intro m1 _hSt
    dsimp only
    refine WP.deref_read_bytesAt_u8 (b := ba) (o := oa) (i := kk) (bm := bma) (q := qa) (bs := as)
      (pty := (CTy.int IntKind.u8).const_.ptr) (el := (CTy.int IntKind.u8).const_)
      (F := _F) ?_ ?_ hkA ?_ (_hSt.conseq ((by pcm_frame :
        _ ⊢ (BlockInfo ba bma ∗ BytesAt ba oa qa as) ∗ _).trans (psep_assoc _ _ _).mp)) ?_
    · rfl
    · rfl
    · simp [C99.ModSet.conflicts, hne1A]
    pcm_run
    -- At `*p2++`.
    have hlB := PCMSt.bytesAt_live (by omega) (_hSt.conseq
      ((by pcm_frame : _ ⊢ (BlockInfo bb bmb ∗ BytesAt bb ob qb bs) ∗ _).trans (psep_assoc _ _ _).mp))
    refine WP.incDec_ptr_byte (b := bb) (o := ob + kk) (bm := bmb) (Or.inr rfl) rfl rfl hsz
      (by simp [C99.ModSet.conflicts, hne12]) (by omega) hlB (by pcm_get_st) ?_
    intro m2 _hSt
    dsimp only
    refine WP.deref_read_bytesAt_u8 (b := bb) (o := ob) (i := kk) (bm := bmb) (q := qb) (bs := bs)
      (pty := (CTy.int IntKind.u8).const_.ptr) (el := (CTy.int IntKind.u8).const_)
      (F := _F) ?_ ?_ hkB ?_ (_hSt.conseq ((by pcm_frame :
        _ ⊢ (BlockInfo bb bmb ∗ BytesAt bb ob qb bs) ∗ _).trans (psep_assoc _ _ _).mp)) ?_
    · rfl
    · rfl
    · simp [C99.ModSet.conflicts, hne1B, hne2B]
    pcm_run
    -- At `ret |= …`.
    refine WP.assign_op_stackSlot rfl rfl rfl rfl
      (by simp [C99.ModSet.conflicts, hneR1.symm, hneR2.symm])
      (by pcm_get_st) (by pcm_binop) (by pcm_cast) ?_
    intro m3 _hSt
    pcm_run
    -- The step `n--` and back to the header.
    dsimp only [loopNext]
    obtain ⟨acc', hacc', _hSt⟩ := PCMSt.name_slot _hSt
    simp only [Nat.add_assoc] at _hSt
    pcm_step
    pcm_step
    refine WP.incDec_stackSlot (op := .postDec) (sk := .int .u64) rfl rfl rfl (by pcm_get_st)
      (applyBinary_u64_dec rfl hpos) rfl ?_
    intro m4 _hSt'
    dsimp only
    refine WP.forStep_pcm ?_
    dsimp only
    have hnb : nb.toNat < 2 ^ 64 := nb.isLt
    have hdec : (BitVec.ofNat 64 (nb.toNat - 1)).toNat = nb.toNat - 1 := by
      rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
    refine hIH (kk + 1, BitVec.ofNat 64 (nb.toNat - 1), acc') _ _ (_hSt'.conseq ?_)
    exact psep_pure_intro_left ⟨by rw [hdec]; omega, _, hacc'⟩ (by pcm_cancel)

/--
info: 'Libssh2.Proof.TimingsafeBcmp.ssh2_timingsafe_bcmp_body' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in #print axioms ssh2_timingsafe_bcmp_body

end Libssh2.Proof.TimingsafeBcmp
