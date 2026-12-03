import Libidn2.Code.lib.«idna.c»
import SepLogic.PCM.AutoSegment

/-!
# `lib/idna.c`: `_idn2_ascii_p`

`_idn2_ascii_p(src, srclen)` returns whether the `srclen` bytes at `src` are all below 128:
`for (i = 0; i < srclen; i++) if (src[i] >= 128) return 0; return 1;`. `_idn2_ascii_p_body`
proves the body in `SepLogic.PCM`:

- `src` points at any offset `o` of any block and owns exactly `srclen` readable bytes
  (`BytesAt`, any fraction, any contents) with the block's `BlockInfo`; `srclen` is any
  `size_t`, zero included.
- The footprint is handed back unchanged and the result is a canonical `_Bool`.

The loop is proved with `WP.forCond_inv` and the invariant `I k`: `i` holds `k ≤ srclen`, the
rest unchanged. `WP.forCond_framed` does not fit: its iterations are proved against an
arbitrary frame, so the `return 0` inside the loop, which runs to the end of the function,
cannot use the function's continuation. `WP.forCond_inv` keeps the frame of the function, and an
iteration that returns is proved to the end with the continuation weakened to the iteration's
step index (`WP.le`). `pcm_run` runs the code before the loop and one iteration: the guard,
the read `src[i]` (bounded by the guard), the `return 0` path and the exit path to `return 1`.
By hand: the increment `i++` (`WP.incDec_u64_nat`, so that `i` holds
`BitVec.ofNat 64 (k + 1)`) and the step back to the header (`WP.forStep_pcm`).

This theorem is a statement about the body in the PCM logic and is not a conjunct of the
project's goal.
-/

set_option maxRecDepth 100000
set_option maxHeartbeats 4000000

namespace Libidn2.Proof.AsciiP

open C99 Machine C99.Sem C99.Spec C99.Proof C99.Logic SepLogic SepLogic.PCM
open Libidn2.Lib.Idna

/-- Ghost of `_idn2_ascii_p(src, srclen)`. -/
structure Ghost where
  b : BlockId
  o : Nat
  q : Frac
  bm : BlockMeta
  bs : List UInt8
  nv : BitVec 64

def asciiSpec : PCMFnSpec where
  paramTys := sourceTU_fn__idn2_ascii_p.params.map (·.ty)
  retTy := sourceTU_fn__idn2_ascii_p.retTy
  ghost := Ghost
  pre := fun g args =>
    ⌜args = [.ptr g.b (Int64.ofInt (g.o : Int)), .int .u64 g.nv] ∧ g.bs.length = g.nv.toNat⌝ ∗
    BlockInfo g.b g.bm ∗ BytesAt g.b g.o g.q g.bs
  post := fun g _ rv =>
    ⌜PCMRetCanon sourceTU_fn__idn2_ascii_p.retTy rv⌝ ∗
    BlockInfo g.b g.bm ∗ BytesAt g.b g.o g.q g.bs

theorem _idn2_ascii_p_body {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat} :
    PCMBodyValid prog cfg ext n "_idn2_ascii_p" sourceTU_fn__idn2_ascii_p asciiSpec := by
  pcm_enter
  rcases _g with ⟨b, o, q, bm, bs, nv⟩
  have hS := _hSt.elim_pure_sep_right
  clear _hSt
  obtain ⟨⟨heq, hl⟩, _hSt⟩ := hS
  dsimp only at heq hl _hSt hk
  injection heq with _ha0 heq
  injection heq with _ha1 _
  subst _ha0
  injection _ha1 with _ h2
  subst h2
  pcm_run
  -- `pcm_run` stops at the loop header; the slot of `src` is named here.
  rename_i bS _ _ _
  -- Invariant after `k` iterations: `i == k ≤ srclen`, the rest unchanged.
  let I : Nat → PProp := fun k =>
    ⌜k ≤ _bv.toNat⌝ ∗
    StackSlot prog.tags _bid (CTy.typedef "size_t" (CTy.int IntKind.u64))
        (Val.int IntKind.u64 (BitVec.ofNat 64 k)) ∗
    StackSlot prog.tags bS (CTy.typedef "uint8_t" (CTy.typedef "__uint8_t" (CTy.int IntKind.u8))).const_.ptr
        (Val.ptr b (Int64.ofInt ↑o)) ∗
    StackSlot prog.tags _b (CTy.typedef "size_t" (CTy.int IntKind.u64)) (Val.int IntKind.u64 _bv) ∗
    BlockInfo b bm ∗ BytesAt b o q bs
  refine WP.forCond_inv I (a0 := 0) (F := _F) ?_ ?_ ?_
  · refine _hSt.conseq ?_
    exact psep_pure_intro_left (Nat.zero_le _) (Entails.refl _)
  · intro a mL osL hIa
    exact ⟨_, rfl⟩
  · intro j hj hIH kk mL osL hIa s1 hd
    replace hk := fun rv m' os' h t => WP.le hj (hk rv m' os' h t)
    obtain ⟨hkLe, _hSt⟩ := hIa.elim_pure_left
    dsimp only [stepDet, stepExprPure] at hd
    injection hd with hEq; injection hEq with hEq; subst hEq
    dsimp only
    have hkLt64 : kk < 2 ^ 64 := Nat.lt_of_le_of_lt hkLe _bv.isLt
    pcm_run
    -- The path that stays in the loop: `src[i] < 128`, then `i++` and back to the header.
    have hlt : kk < _bv.toNat := by
      have h1 := _hib
      rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hkLt64] at h1
      exact Nat.lt_of_lt_of_eq h1 hl
    have hk1 : kk + 1 < 2 ^ 64 := Nat.lt_of_le_of_lt hlt _bv.isLt
    dsimp only [loopNext]
    pcm_step
    pcm_step
    refine WP.incDec_u64_nat (Or.inr rfl) rfl rfl (by pcm_nomods) hk1 (by pcm_get_st) ?_
    intro mI _hSt'
    dsimp only
    refine WP.forStep_pcm ?_
    dsimp only
    exact hIH (kk + 1) _ _ (_hSt'.conseq (psep_pure_intro_left (by omega) (by pcm_cancel)))

/--
info: 'Libidn2.Proof.AsciiP._idn2_ascii_p_body' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in #print axioms _idn2_ascii_p_body

end Libidn2.Proof.AsciiP
