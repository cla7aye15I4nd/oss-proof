import Ngtcp2.Code.lib.«ngtcp2_str.c»
import SepLogic.PCM.AutoSegment

/-!
# `lib/ngtcp2_str.c`: `ngtcp2_cmemeq`

`ngtcp2_cmemeq(a, b, n)` compares `n` bytes of `a` and `b` in constant time:
`for (i = 0; i < n; ++i) rv |= a[i] ^ b[i]; return rv == 0;`. `ngtcp2_cmemeq_body` proves
the body in `SepLogic.PCM`:

- `a` and `b` point at any offsets `oa`, `ob` of any blocks; each owns exactly `n` readable
  bytes (`BytesAt`, any fraction, any contents) with the block's `BlockInfo`; `n` is any
  `size_t`, zero included. The two buffers may be the same bytes (or overlap): the caller
  splits its fraction between the two `BytesAt` atoms (`BlockInfo` is duplicable).
- The footprint is handed back unchanged and the result is a canonical `int`.

The loop is proved with `WP.forCond_framed` and the invariant `I (k, acc)`: `i` holds
`k ≤ n`, `rv` holds some `int` `acc`, the buffers and the other slots are unchanged.
`pcm_run` runs the code before the loop, the body of one iteration (both reads `a[i]`, `b[i]`,
bounded by the guard), and the code after the loop. By hand: the evaluation of the guard
(`pcm_step`, then `WP.forCond_int`), the increment `++i` (`WP.incDec_u64_nat`, so that `i`
holds `BitVec.ofNat 64 (k + 1)`), the step back to the header (`WP.forStep_pcm`) and the exit.

This theorem is a statement about the body in the PCM logic and is not a conjunct of the
project's goal.
-/

set_option maxRecDepth 100000
set_option maxHeartbeats 4000000

namespace Ngtcp2.Proof.Cmemeq

open C99 Machine C99.Sem C99.Spec C99.Proof C99.Logic SepLogic SepLogic.PCM
open Ngtcp2.Str

/-- Ghost of `ngtcp2_cmemeq(a, b, n)`. -/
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

/-- The guard `i < n` of a `size_t` loop, evaluated to false. -/
theorem lt_guard_false {x : BitVec 64} {y : BitVec IntKind.u64.bits}
    (h : (if cmpOrd .lt ((BitVec.ofInt 64 (x.toNat : Int)).toNat : Int)
        ((BitVec.ofInt 64 (y.toNat : Int)).toNat : Int) = true then (1 : BitVec 32) else 0) = 0) :
    ¬ x.toNat < y.toNat := by
  intro hlt
  have hy : y.toNat < 2 ^ 64 := y.isLt
  simp [cmpOrd, BitVec.ofInt_natCast] at h
  omega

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

/-- Name the value of the first slot of an assertion. -/
theorem PCMSt.name_slot {m : Mem} {tags : TypeEnv} {b : BlockId} {ty : CTy} {v : Val} {R : PProp}
    {F : Heaplet} (h : PCMSt m (StackSlot tags b ty v ∗ R) F) :
    ∃ v', v' = v ∧ PCMSt m (StackSlot tags b ty v' ∗ R) F :=
  ⟨v, rfl, h⟩

def cmemeqSpec : PCMFnSpec where
  paramTys := sourceTU_fn_ngtcp2_cmemeq.params.map (·.ty)
  retTy := sourceTU_fn_ngtcp2_cmemeq.retTy
  ghost := Ghost
  pre := fun g args =>
    ⌜args = [.ptr g.ba (Int64.ofInt (g.oa : Int)), .ptr g.bb (Int64.ofInt (g.ob : Int)),
        .int .u64 g.nv] ∧ g.as.length = g.nv.toNat ∧ g.bs.length = g.nv.toNat⌝ ∗
    BlockInfo g.ba g.bma ∗ BytesAt g.ba g.oa g.qa g.as ∗
    BlockInfo g.bb g.bmb ∗ BytesAt g.bb g.ob g.qb g.bs
  post := fun g _ rv =>
    ⌜PCMRetCanon sourceTU_fn_ngtcp2_cmemeq.retTy rv⌝ ∗
    BlockInfo g.ba g.bma ∗ BytesAt g.ba g.oa g.qa g.as ∗
    BlockInfo g.bb g.bmb ∗ BytesAt g.bb g.ob g.qb g.bs

theorem ngtcp2_cmemeq_body {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat} :
    PCMBodyValid prog cfg ext n "ngtcp2_cmemeq" sourceTU_fn_ngtcp2_cmemeq cmemeqSpec := by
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
  -- `pcm_run` stops at the loop header; the slots of `a`, `b`, `i` are named here.
  rename_i bA bB _ _ _ _ bI _
  -- Invariant after `k` iterations: `i == k ≤ n`, `rv` holds some `int`, the rest unchanged.
  let I : Nat × Val → PProp := fun p =>
    ⌜p.1 ≤ _bv.toNat ∧ ∃ x, p.2 = Val.int IntKind.i32 x⌝ ∗
    StackSlot prog.tags bI (CTy.typedef "size_t" (CTy.int IntKind.u64))
        (Val.int IntKind.u64 (BitVec.ofNat 64 p.1)) ∗
    StackSlot prog.tags _bid (CTy.int IntKind.i32) p.2 ∗
    StackSlot prog.tags bA (CTy.typedef "uint8_t" (CTy.typedef "__uint8_t" (CTy.int IntKind.u8))).const_.ptr
        (Val.ptr ba (Int64.ofInt ↑oa)) ∗
    StackSlot prog.tags bB (CTy.typedef "uint8_t" (CTy.typedef "__uint8_t" (CTy.int IntKind.u8))).const_.ptr
        (Val.ptr bb (Int64.ofInt ↑ob)) ∗
    StackSlot prog.tags _b (CTy.typedef "size_t" (CTy.int IntKind.u64)) (Val.int IntKind.u64 _bv) ∗
    BlockInfo ba bma ∗ BytesAt ba oa qa as ∗ BlockInfo bb bmb ∗ BytesAt bb ob qb bs
  let Q : Val → PProp := fun acc =>
    StackSlot prog.tags bI (CTy.typedef "size_t" (CTy.int IntKind.u64)) (Val.int IntKind.u64 _bv) ∗
    StackSlot prog.tags _bid (CTy.int IntKind.i32) acc ∗
    StackSlot prog.tags bA (CTy.typedef "uint8_t" (CTy.typedef "__uint8_t" (CTy.int IntKind.u8))).const_.ptr
        (Val.ptr ba (Int64.ofInt ↑oa)) ∗
    StackSlot prog.tags bB (CTy.typedef "uint8_t" (CTy.typedef "__uint8_t" (CTy.int IntKind.u8))).const_.ptr
        (Val.ptr bb (Int64.ofInt ↑ob)) ∗
    StackSlot prog.tags _b (CTy.typedef "size_t" (CTy.int IntKind.u64)) (Val.int IntKind.u64 _bv) ∗
    BlockInfo ba bma ∗ BytesAt ba oa qa as ∗ BlockInfo bb bmb ∗ BytesAt bb ob qb bs
  refine WP.forCond_framed I Q (a0 := (0, Val.int IntKind.i32 (BitVec.ofInt IntKind.i32.bits 0))) (R := pemp) (F := _F) ?_ ?_ ?_ ?_
  · refine _hSt.conseq ?_
    refine (psep_emp_right _).mpr.trans (psep_mono_left ?_)
    refine psep_pure_intro_left ⟨Nat.zero_le _, _, rfl⟩ ?_
    exact Entails.refl _
  · intro F' a mL osL hIa
    exact ⟨_, rfl⟩
  · intro F' j hj hIH hExit a mL osL hIa s1 hd
    rcases a with ⟨kk, acc⟩
    obtain ⟨⟨hkLe, x, hx⟩, _hSt⟩ := hIa.elim_pure_left
    subst hx
    dsimp only [stepDet, stepExprPure] at hd
    injection hd with hEq; injection hEq with hEq; subst hEq
    dsimp only
    dsimp only at _hSt hkLe
    have hkLt64 : kk < 2 ^ 64 := Nat.lt_of_le_of_lt hkLe _bv.isLt
    iterate 4 pcm_step
    refine WP.forCond_int ?_ ?_
    · intro hbr
      pcm_run
      dsimp only [loopNext]
      obtain ⟨acc', hacc', _hSt⟩ := PCMSt.name_slot _hSt
      have hlt : kk < _bv.toNat := by
        have h1 := lt_guard_true hbr
        simp only [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hkLt64] at h1
        exact h1
      have hk1 : kk + 1 < 2 ^ 64 := Nat.lt_of_le_of_lt hlt _bv.isLt
      pcm_step
      pcm_step
      refine WP.incDec_u64_nat (Or.inl rfl) rfl rfl (by pcm_nomods) hk1 (by pcm_get_st) ?_
      intro mI _hSt'
      dsimp only
      refine WP.forStep_pcm ?_
      dsimp only
      refine hIH (kk + 1, acc') _ _ (_hSt'.conseq ?_)
      exact psep_pure_intro_left ⟨by omega, _, hacc'⟩ (by pcm_cancel)
    · intro hbr
      have hn : ¬ kk < _bv.toNat := by
        have h1 := lt_guard_false hbr
        simp only [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hkLt64] at h1
        exact h1
      have hkEq : kk = _bv.toNat := Nat.le_antisymm hkLe (Nat.le_of_not_lt hn)
      have hbv : BitVec.ofNat 64 kk = _bv := by
        apply BitVec.eq_of_toNat_eq
        rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hkLt64]
        exact hkEq
      rw [hbv] at _hSt
      exact hExit _ mL osL _hSt
  · intro acc mE osE hQ
    have _hSt := hQ.conseq (psep_emp_right _).mp
    dsimp only [Q] at _hSt
    clear hQ
    pcm_run

/--
info: 'Ngtcp2.Proof.Cmemeq.ngtcp2_cmemeq_body' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in #print axioms ngtcp2_cmemeq_body

end Ngtcp2.Proof.Cmemeq
