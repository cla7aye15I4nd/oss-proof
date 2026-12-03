import Libunistring.Code.lib.unistr.«u16-strlen.c»
import SepLogic.PCM.AutoSegment
import SepLogic.PCM.LoopLemmas

/-!
# `lib/unistr/u16-strlen.c`: `u16_strlen`

`u16_strlen(s)` returns the number of 16-bit units of the NUL-terminated UTF-16 string `s`
before its terminator. `u16_strlen_body` proves the body in `SepLogic.PCM`: `s` points at
offset `o` of block `b` and owns, with any fraction `q`, the units `vs ++ [0]`: the `vs.length`
units of the string, none of them zero, and the terminator. The units are handed back and the
result is canonical. The terminator is the function's contract (libunistring `unistr.h`:
"similar to strlen()", the string is NUL-terminated); without it the loop reads past the buffer.

The loop is `WP.forCond_inv_exit` (the loop rule `WP.forCond_framed` with the whole footprint in the
invariant, so that the exit `return ptr - s` can use the function's postcontinuation, which is
stated for the caller's frame). The invariant is `ptr = s + k` with `k ≤ vs.length` and the units
split into the first `k` and the rest. Where the engine has no rule for 2-byte elements the
proof uses `WP.incDec_ptr_elem` (`ptr++`) and `WP.ptr_sub_elem` (`ptr - s`), and the read `*ptr`
of a `const uint16_t` through a cell held at `uint16_t` is stepped by `WP.deref_read_pointsTo`
with the cell type given. The comparison `*ptr != 0` is on the unit promoted to `int`
(`toInt_ofInt32_u16`).

This theorem is a statement about the body in the PCM logic and is not a conjunct of the
project's `Goal.safety`.
-/

set_option maxRecDepth 100000
set_option maxHeartbeats 4000000

namespace Libunistring.Proof.U16Strlen

open C99 Machine C99.Sem C99.Spec C99.Proof C99.Logic SepLogic SepLogic.PCM
open Libunistring.LibUnistr.U16Strlen

/-- `uint16_t`, the element type of `s`. -/
abbrev u16Ty : CTy := .typedef "uint16_t" (.typedef "__uint16_t" (.int .u16))

/-- The units `vs ++ [0]` at `s`: `ArrayAt` with the elements `.int .u16 x`. -/
def strlenSpec (tags : TypeEnv) : PCMFnSpec where
  paramTys := sourceTU_fn_u16_strlen.params.map (·.ty)
  retTy := sourceTU_fn_u16_strlen.retTy
  ghost := BlockId × Nat × Frac × List (BitVec 16)
  pre := fun g args =>
    ⌜args = [.ptr g.1 (Int64.ofInt (g.2.1 : Int))] ∧ (∀ x ∈ g.2.2.2, x ≠ 0)⌝ ∗
    ArrayAt tags g.1 g.2.1 g.2.2.1 u16Ty ((g.2.2.2 ++ [0]).map (fun x : BitVec 16 => Val.int .u16 x))
  post := fun g _ rv =>
    ⌜PCMRetCanon sourceTU_fn_u16_strlen.retTy rv⌝ ∗
    ArrayAt tags g.1 g.2.1 g.2.2.1 u16Ty ((g.2.2.2 ++ [0]).map (fun x : BitVec 16 => Val.int .u16 x))

theorem u16_strlen_body {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat} :
    PCMBodyValid prog cfg ext n "u16_strlen" sourceTU_fn_u16_strlen (strlenSpec prog.tags) := by
  pcm_enter
  rcases _g with ⟨b, o, q, vs⟩
  have hS := _hSt.elim_pure_sep_right
  clear _hSt
  obtain ⟨⟨heq, hnz⟩, _hSt⟩ := hS
  dsimp only at heq hnz _hSt
  injection heq with _ha0 _
  subst _ha0
  pcm_run
  let ws : List (BitVec 16) := vs ++ [0]
  let I : Nat → PProp := fun k =>
    ⌜k ≤ vs.length⌝ ∗
    StackSlot prog.tags _bid (CTy.typedef "uint16_t" (CTy.typedef "__uint16_t" (CTy.int IntKind.u16))).const_.ptr
      (Val.ptr b (Int64.ofInt ((o + k * 2 : Nat) : Int))) ∗
    StackSlot prog.tags _b (CTy.typedef "uint16_t" (CTy.typedef "__uint16_t" (CTy.int IntKind.u16))).const_.ptr
      (Val.ptr b (Int64.ofInt ↑o)) ∗
    ArrayAt prog.tags b o q u16Ty ((ws.map (fun x : BitVec 16 => Val.int .u16 x)).take k) ∗
    ArrayAt prog.tags b (o + k * 2) q u16Ty ((ws.map (fun x : BitVec 16 => Val.int .u16 x)).drop k)
  let Q : Unit → PProp := fun _ => ⌜False⌝ ∗ pemp
  refine WP.forCond_inv_exit I Q (a0 := 0) (F := _F) ?_ ?_ ?_ ?_
  · refine _hSt.conseq ?_
    dsimp only [I, ws]
    simp only [List.take_zero, List.drop_zero, ArrayAt_nil, Nat.zero_mul, Nat.add_zero]
    refine psep_pure_intro_left (Nat.zero_le _) ?_
    pcm_cancel
  · intro a m os hIa
    exact ⟨_, rfl⟩
  · intro j hj hIH hExit k mL osL hIa s1 hd
    obtain ⟨hkLe, hIa⟩ := hIa.elim_pure_left
    dsimp only [stepDet, stepExprPure] at hd
    injection hd with hEq; injection hEq with hEq; subst hEq
    dsimp only
    have hwl : k < ws.length := by simp only [ws, List.length_append, List.length_singleton]; omega
    have hxl : k < (ws.map (fun x : BitVec 16 => Val.int .u16 x)).length := by simpa using hwl
    have h2 : sizeofTy prog.tags u16Ty = 2 := by
      rw [sizeofTy_scalar prog.tags (sk := .int .u16) rfl]; rfl
    rw [ArrayAt_drop_cons h2 _ k hxl] at hIa
    simp only [List.getElem_map] at hIa
    pcm_run
    refine WP.deref_read_pointsTo (ty := u16Ty) rfl rfl rfl (by pcm_nomods) (by pcm_get_st) ?_
    intro _hcanW
    pcm_run
    · have hlt : k < vs.length := by
        refine Nat.lt_of_le_of_ne hkLe (fun heq => ?_)
        have hw0 : ws[k] = 0 := by subst heq; simp [ws]
        rw [hw0] at _hbr
        simp [cmpOrd, IntKind.signed, IntKind.bits] at _hbr
      simp only [loopNext]
      pcm_run
      obtain ⟨blk, hblk, hbound⟩ := PCMSt.pointsTo_live
        (hIa.conseq (by pcm_frame : _ ⊢ PointsTo prog.tags b (o + k * 2) q u16Ty
          (Val.int .u16 ws[k]) ∗ _))
      refine WP.incDec_ptr_elem (b := b) (o := o + k * 2) (sz := 2) (Or.inr rfl) rfl rfl
        (by rw [← sizeofTy_unqual, sizeofTy_scalar prog.tags (sk := .int .u16) rfl]; rfl)
        (by omega) (by pcm_nomods)
        ⟨blk, hblk, by omega⟩ (by pcm_get_st) ?_
      intro _mP _hStP
      pcm_run
      have hp : o + k * 2 + 1 * 2 = o + (k + 1) * 2 := by omega
      rw [hp] at _hStP
      have hsn : ArrayAt prog.tags b o q u16Ty ((ws.map (fun x : BitVec 16 => Val.int .u16 x)).take k) ∗
          PointsTo prog.tags b (o + k * 2) q u16Ty (Val.int IntKind.u16 ws[k]) ⊢
          ArrayAt prog.tags b o q u16Ty ((ws.map (fun x : BitVec 16 => Val.int .u16 x)).take (k + 1)) := by
        have h := ArrayAt_take_succ (b := b) (o := o) (q := q) h2 _ k hxl
        simp only [List.getElem_map] at h
        exact h
      refine hIH (k + 1) _ _ ((_hStP.conseq (by pcm_cancel :  _ ⊢
        StackSlot prog.tags _bid (CTy.typedef "uint16_t" (CTy.typedef "__uint16_t" (CTy.int IntKind.u16))).const_.ptr
          (Val.ptr b (Int64.ofInt ((o + (k + 1) * 2 : Nat) : Int))) ∗
        StackSlot prog.tags _b (CTy.typedef "uint16_t" (CTy.typedef "__uint16_t" (CTy.int IntKind.u16))).const_.ptr
          (Val.ptr b (Int64.ofInt ↑o)) ∗
        (ArrayAt prog.tags b o q u16Ty ((ws.map (fun x : BitVec 16 => Val.int .u16 x)).take k) ∗
          PointsTo prog.tags b (o + k * 2) q u16Ty (Val.int IntKind.u16 ws[k])) ∗
        ArrayAt prog.tags b (o + (k + 1) * 2) q u16Ty ((ws.map (fun x : BitVec 16 => Val.int .u16 x)).drop (k + 1)))).conseq ?_)
      dsimp only [I]
      refine psep_pure_intro_left (by omega) ?_
      exact psep_mono_right (psep_mono_right (psep_mono_left hsn))
    · have hkeq : k = vs.length := by
        refine Nat.le_antisymm hkLe (Nat.le_of_not_lt (fun hlt => ?_))
        have hw : ws[k] = vs[k] := by
          simp only [ws]; exact List.getElem_append_left hlt
        have hne := hnz vs[k] (List.getElem_mem hlt)
        rw [hw] at _hbr
        simp only [IntKind.signed, IntKind.bits, ↓reduceIte, Bool.false_eq_true,
          toInt_ofInt32_u16] at _hbr
        simp [cmpOrd] at _hbr
        refine hne (BitVec.eq_of_toNat_eq ?_)
        by_cases h0 : vs[k].toNat = 0
        · simpa using h0
        · simp [h0, IntKind.bits] at _hbr
      subst hkeq
      obtain ⟨blk, hblk, hbound⟩ := PCMSt.pointsTo_live
        (hIa.conseq (by pcm_frame : _ ⊢ PointsTo prog.tags b (o + vs.length * 2) q u16Ty
          (Val.int .u16 ws[vs.length]) ∗ _))
      refine WP.ptr_sub_elem (c := vs.length) (sz := 2) rfl rfl
        (by rw [← sizeofTy_unqual, sizeofTy_scalar prog.tags (sk := .int .u16) rfl]; rfl)
        (by omega) ⟨blk, hblk, by omega⟩ ?_
      pcm_run
      refine WP.return_val_pcm rfl rfl (by pcm_cast) rfl (by pcm_free_stack) (fun _hPost => ?_)
      refine (hk _ _ _ ?_ (by first | rfl | trivial | assumption)).le hj
      pcm_close_post
      have h := ArrayAt_take_cons_drop (b := b) (o := o) (q := q) h2 _ vs.length hxl
      simp only [List.getElem_map] at h
      exact h
  · intro b' m os hSt
    exact absurd (hSt.elim_pure_left).1 id

/-- info: 'Libunistring.Proof.U16Strlen.u16_strlen_body' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms u16_strlen_body

end Libunistring.Proof.U16Strlen
