import Libunistring.Code.lib.unistr.«u16-strnlen.c»
import SepLogic.PCM.AutoSegment
import SepLogic.PCM.LoopLemmas

/-!
# `lib/unistr/u16-strnlen.c`: `u16_strnlen`

`u16_strnlen(s, maxlen)` returns the number of 16-bit units of `s` before its first zero unit,
but at most `maxlen` (libunistring `unistr.h`: "Return the number of units in S, but at most
MAXLEN"). The loop is `for (ptr = s; maxlen > 0 && *ptr != 0; ptr++, maxlen--) ;` followed by
`return ptr - s;`.

`u16_strnlen_body` proves the body in `SepLogic.PCM`: `s` points at offset `o` of block `b` and
owns, with any fraction `q`, the units `vs` (any values), where `vs` covers every unit the loop
may read: `maxlen ≤ vs.length`, or a zero unit occurs in `vs`. `maxlen` is any `size_t`. The
units are handed back and the result is canonical. `vs` is not empty: the final `ptr - s` is a
pointer subtraction, which the semantics evaluates only on a live block, and the owned units
are what keeps `b` live; a call with `maxlen = 0` therefore needs at least one owned unit at `s`.

The loop is `WP.forCond_inv_exit` with every exit proved inside the iteration (`Q` is empty).
The invariant after `k` iterations: `k ≤ maxlen₀`, `k ≤ vs.length`, the first `k` units are not
zero, `ptr = s + k`, `maxlen` holds `maxlen₀ - k`, and the units split into the first `k` and the
rest. `pcm_run` runs the code before the loop, the guard `maxlen > 0 && …` (both outcomes), the
comparison `*ptr != 0`, the step's `maxlen--` and the way back to the header. By hand:

- the read `*ptr` of a `const uint16_t` through a cell held at `uint16_t`
  (`WP.deref_read_pointsTo` with the cell type given);
- `ptr++` (`WP.incDec_ptr_elem`, the bound from the cell just read);
- `ptr - s` at each exit (`WP.ptr_sub_elem`, the bound from `PCMSt.arrayAt_live` on the whole run);
- the value `maxlen₀ - k - 1` that `maxlen--` leaves in the slot, and the guard facts
  (`0 < maxlen₀ - k`, `vs[k] ≠ 0`) taken from the branch hypotheses.

When `k = vs.length` the guard must be false: either `maxlen₀ ≤ vs.length`, so `maxlen` holds 0,
or the zero unit of `vs` would be among the first `k` units, which are not zero.

This theorem is a statement about the body in the PCM logic and is not a conjunct of the
project's `Goal.safety`.
-/
set_option maxRecDepth 100000
set_option maxHeartbeats 4000000

namespace Libunistring.Proof.U16Strnlen

open C99 Machine C99.Sem C99.Spec C99.Proof C99.Logic SepLogic SepLogic.PCM
open Libunistring.LibUnistr.U16Strnlen

/-- `uint16_t`, the element type of `s`. -/
abbrev u16Ty : CTy := .typedef "uint16_t" (.typedef "__uint16_t" (.int .u16))

/-- The units `vs` at `s`: `ArrayAt` with the elements `.int .u16 x`. -/
def strnlenSpec (tags : TypeEnv) : PCMFnSpec where
  paramTys := sourceTU_fn_u16_strnlen.params.map (·.ty)
  retTy := sourceTU_fn_u16_strnlen.retTy
  ghost := BlockId × Nat × Frac × BitVec 64 × List (BitVec 16)
  pre := fun g args =>
    ⌜args = [.ptr g.1 (Int64.ofInt (g.2.1 : Int)), .int .u64 g.2.2.2.1] ∧
      (g.2.2.2.1.toNat ≤ g.2.2.2.2.length ∨ (0 : BitVec 16) ∈ g.2.2.2.2) ∧ g.2.2.2.2 ≠ []⌝ ∗
    ArrayAt tags g.1 g.2.1 g.2.2.1 u16Ty (g.2.2.2.2.map (fun x : BitVec 16 => Val.int .u16 x))
  post := fun g _ rv =>
    ⌜PCMRetCanon sourceTU_fn_u16_strnlen.retTy rv⌝ ∗
    ArrayAt tags g.1 g.2.1 g.2.2.1 u16Ty (g.2.2.2.2.map (fun x : BitVec 16 => Val.int .u16 x))

theorem u16_strnlen_body {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat} :
    PCMBodyValid prog cfg ext n "u16_strnlen" sourceTU_fn_u16_strnlen (strnlenSpec prog.tags) := by
  pcm_enter
  rename_i sS _
  rcases _g with ⟨b, o, q, ml0, vs⟩
  have hS := _hSt.elim_pure_sep_right
  clear _hSt
  obtain ⟨⟨heq, hcov, hne⟩, _hSt⟩ := hS
  dsimp only at heq hcov hne _hSt
  injection heq with _ha0 heq
  injection heq with _ha1 _
  subst _ha0
  injection _ha1 with _ hbv
  subst hbv
  pcm_run
  obtain ⟨ml, hml⟩ : ∃ ml, _bv.toNat = ml := ⟨_, rfl⟩
  have hbv : ml < 2 ^ 64 := by rw [← hml]; exact _bv.isLt
  replace hcov : ml ≤ vs.length ∨ 0 ∈ vs := by rw [← hml]; exact hcov
  let I : Nat → PProp := fun k =>
    ⌜k ≤ ml ∧ k ≤ vs.length ∧ ∀ x ∈ vs.take k, x ≠ 0⌝ ∗
    StackSlot prog.tags _bid u16Ty.const_.ptr (Val.ptr b (Int64.ofInt ((o + k * 2 : Nat) : Int))) ∗
    StackSlot prog.tags sS u16Ty.const_.ptr (Val.ptr b (Int64.ofInt ↑o)) ∗
    StackSlot prog.tags _b (CTy.typedef "size_t" (CTy.int IntKind.u64))
      (Val.int IntKind.u64 (BitVec.ofNat 64 (ml - k))) ∗
    ArrayAt prog.tags b o q u16Ty ((vs.map (fun x : BitVec 16 => Val.int .u16 x)).take k) ∗
    ArrayAt prog.tags b (o + k * 2) q u16Ty ((vs.map (fun x : BitVec 16 => Val.int .u16 x)).drop k)
  let Q : Unit → PProp := fun _ => ⌜False⌝ ∗ pemp
  refine WP.forCond_inv_exit I Q (a0 := 0) (F := _F) ?_ ?_ ?_ ?_
  · refine _hSt.conseq ?_
    dsimp only [I]
    rw [← hml]
    simp only [List.take_zero, List.drop_zero, ArrayAt_nil, Nat.zero_mul, Nat.add_zero, Nat.sub_zero,
      BitVec.ofNat_toNat]
    refine psep_pure_intro_left ⟨Nat.zero_le _, Nat.zero_le _, by simp⟩ ?_
    pcm_cancel
  · intro a m os hIa
    exact ⟨_, rfl⟩
  · intro j hj hIH hExit k mL osL hIa s1 hd
    obtain ⟨⟨hkml, hkl, hnzk⟩, hIa⟩ := hIa.elim_pure_left
    dsimp only [stepDet, stepExprPure] at hd
    injection hd with hEq; injection hEq with hEq; subst hEq
    dsimp only
    have hv : (BitVec.ofNat 64 (ml - k)).toNat = ml - k := by
      rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
    have h2 : sizeofTy prog.tags u16Ty = 2 := by
      rw [sizeofTy_scalar prog.tags (sk := .int .u16) rfl]; rfl
    have hml' : (vs.map (fun x : BitVec 16 => Val.int .u16 x)).length = vs.length := by simp
    have hneM : vs.map (fun x : BitVec 16 => Val.int .u16 x) ≠ [] := by simpa using hne
    by_cases hlt : k < vs.length
    · have hxl : k < (vs.map (fun x : BitVec 16 => Val.int .u16 x)).length := by omega
      pcm_run
      · -- `maxlen == 0`: the loop ends with `ptr = s + k`.
        have hSt2 := hIa.conseq ((by pcm_frame : _ ⊢
          (ArrayAt prog.tags b o q u16Ty ((vs.map (fun x : BitVec 16 => Val.int .u16 x)).take k) ∗
          ArrayAt prog.tags b (o + k * 2) q u16Ty ((vs.map (fun x : BitVec 16 => Val.int .u16 x)).drop k)) ∗
            _).trans (psep_mono_left (ArrayAt_take_drop h2 _ k (by omega))))
        clear hIa
        obtain ⟨blk, hblk, hbd⟩ := PCMSt.arrayAt_live h2 _ o hneM hSt2
        rw [hml'] at hbd
        refine WP.ptr_sub_elem (c := k) (sz := 2) rfl rfl
          (by rw [← sizeofTy_unqual, sizeofTy_scalar prog.tags (sk := .int .u16) rfl]; rfl)
          (by omega) ⟨blk, hblk, by omega⟩ ?_
        pcm_run
        refine WP.return_val_pcm rfl rfl (by pcm_cast) rfl (by pcm_free_stack) (fun _hPost => ?_)
        refine (hk _ _ _ ?_ (by first | rfl | trivial | assumption)).le hj
        pcm_close_post
      · rw [ArrayAt_drop_cons h2 _ k hxl] at hIa
        simp only [List.getElem_map] at hIa
        refine WP.deref_read_pointsTo (ty := u16Ty) rfl rfl rfl (by pcm_nomods) (by pcm_get_st) ?_
        intro _hcanW
        pcm_run
        · -- `maxlen > 0 && *ptr != 0`: the step `ptr++, maxlen--`.
          have hnz : vs[k] ≠ 0 := by
            intro h0; rw [h0] at _hande; simp [cmpOrd, IntKind.signed, IntKind.bits] at _hande
          have hpos : 0 < ml - k := by
            apply Classical.byContradiction
            intro h0
            apply _hand
            have h0' : ml - k = 0 := by omega
            simp [cmpOrd, IntKind.signed, IntKind.bits]
            omega
          simp only [loopNext]
          pcm_run
          obtain ⟨blk, hblk, hbound⟩ := PCMSt.pointsTo_live
            (hIa.conseq (by pcm_frame : _ ⊢ PointsTo prog.tags b (o + k * 2) q u16Ty
              (Val.int .u16 vs[k]) ∗ _))
          refine WP.incDec_ptr_elem (b := b) (o := o + k * 2) (sz := 2) (Or.inr rfl) rfl rfl
            (by rw [← sizeofTy_unqual, sizeofTy_scalar prog.tags (sk := .int .u16) rfl]; rfl)
            (by omega) (by pcm_nomods) ⟨blk, hblk, by omega⟩ (by pcm_get_st) ?_
          intro _mP _hStP
          pcm_run
          obtain ⟨v, hv', _hSt⟩ := PCMSt.name_slot _hSt
          have hv2 : v = Val.int .u64 (BitVec.ofNat 64 (ml - (k + 1))) := by
            rw [hv']
            refine congrArg (Val.int IntKind.u64) ?_
            apply BitVec.eq_of_toNat_eq
            have hua : IntKind.u64.usualArith IntKind.i32 = .u64 := rfl
            simp only [hua]
            simp [IntKind.signed, IntKind.bits]
            simp only [hua]
            have hr : (BitVec.ofNat 64 (ml - (k + 1))).toNat = ml - (k + 1) := by
              rw [BitVec.toNat_ofNat]; omega
            refine Eq.trans ?_ hr.symm
            omega
          rw [hv2] at _hSt
          have hp : o + k * 2 + 1 * 2 = o + (k + 1) * 2 := by omega
          rw [hp] at _hSt
          have hsn : ArrayAt prog.tags b o q u16Ty ((vs.map (fun x : BitVec 16 => Val.int .u16 x)).take k) ∗
              PointsTo prog.tags b (o + k * 2) q u16Ty (Val.int IntKind.u16 vs[k]) ⊢
              ArrayAt prog.tags b o q u16Ty ((vs.map (fun x : BitVec 16 => Val.int .u16 x)).take (k + 1)) := by
            have h := ArrayAt_take_succ (b := b) (o := o) (q := q) h2 _ k hxl
            simp only [List.getElem_map] at h
            exact h
          refine hIH (k + 1) _ _ ((_hSt.conseq (by pcm_cancel : _ ⊢
            StackSlot prog.tags _bid u16Ty.const_.ptr
              (Val.ptr b (Int64.ofInt ((o + (k + 1) * 2 : Nat) : Int))) ∗
            StackSlot prog.tags sS u16Ty.const_.ptr (Val.ptr b (Int64.ofInt ↑o)) ∗
            StackSlot prog.tags _b (CTy.typedef "size_t" (CTy.int IntKind.u64))
              (Val.int IntKind.u64 (BitVec.ofNat 64 (ml - (k + 1)))) ∗
            (ArrayAt prog.tags b o q u16Ty ((vs.map (fun x : BitVec 16 => Val.int .u16 x)).take k) ∗
              PointsTo prog.tags b (o + k * 2) q u16Ty (Val.int IntKind.u16 vs[k])) ∗
            ArrayAt prog.tags b (o + (k + 1) * 2) q u16Ty
              ((vs.map (fun x : BitVec 16 => Val.int .u16 x)).drop (k + 1)))).conseq ?_)
          dsimp only [I]
          refine psep_pure_intro_left ⟨by omega, by omega, ?_⟩ ?_
          · rw [List.take_succ_eq_append_getElem hlt]
            intro x hx
            rcases List.mem_append.mp hx with hx | hx
            · exact hnzk x hx
            · rw [List.mem_singleton.mp hx]; exact hnz
          · exact psep_mono_right (psep_mono_right (psep_mono_right (psep_mono_left hsn)))
        · -- `*ptr == 0`: the loop ends with `ptr = s + k`.
          have hjoin := ArrayAt_take_cons_drop (b := b) (o := o) (q := q) h2 _ k hxl
          simp only [List.getElem_map] at hjoin
          have hSt2 := hIa.conseq ((by pcm_frame : _ ⊢
            (ArrayAt prog.tags b o q u16Ty ((vs.map (fun x : BitVec 16 => Val.int .u16 x)).take k) ∗
            PointsTo prog.tags b (o + k * 2) q u16Ty (Val.int .u16 vs[k]) ∗
            ArrayAt prog.tags b (o + (k + 1) * 2) q u16Ty
              ((vs.map (fun x : BitVec 16 => Val.int .u16 x)).drop (k + 1))) ∗ _).trans
            (psep_mono_left hjoin))
          clear hIa
          obtain ⟨blk, hblk, hbd⟩ := PCMSt.arrayAt_live h2 _ o hneM hSt2
          rw [hml'] at hbd
          refine WP.ptr_sub_elem (c := k) (sz := 2) rfl rfl
            (by rw [← sizeofTy_unqual, sizeofTy_scalar prog.tags (sk := .int .u16) rfl]; rfl)
            (by omega) ⟨blk, hblk, by omega⟩ ?_
          pcm_run
          refine WP.return_val_pcm rfl rfl (by pcm_cast) rfl (by pcm_free_stack) (fun _hPost => ?_)
          refine (hk _ _ _ ?_ (by first | rfl | trivial | assumption)).le hj
          pcm_close_post
    · have hkeq : k = vs.length := by omega
      have hkml' : k = ml := by
        rcases hcov with h | h
        · omega
        · exfalso
          rw [hkeq, List.take_length] at hnzk
          exact hnzk 0 h rfl
      have h0 : ml - k = 0 := by omega
      rw [h0] at hIa
      have hSt2 := hIa.conseq ((by pcm_frame : _ ⊢
        (ArrayAt prog.tags b o q u16Ty ((vs.map (fun x : BitVec 16 => Val.int .u16 x)).take k) ∗
        ArrayAt prog.tags b (o + k * 2) q u16Ty ((vs.map (fun x : BitVec 16 => Val.int .u16 x)).drop k)) ∗
          _).trans (psep_mono_left (ArrayAt_take_drop h2 _ k (by omega))))
      clear hIa
      obtain ⟨blk, hblk, hbd⟩ := PCMSt.arrayAt_live h2 _ o hneM hSt2
      rw [hml'] at hbd
      pcm_run
      refine WP.ptr_sub_elem (c := k) (sz := 2) rfl rfl
        (by rw [← sizeofTy_unqual, sizeofTy_scalar prog.tags (sk := .int .u16) rfl]; rfl)
        (by omega) ⟨blk, hblk, by omega⟩ ?_
      pcm_run
      refine WP.return_val_pcm rfl rfl (by pcm_cast) rfl (by pcm_free_stack) (fun _hPost => ?_)
      refine (hk _ _ _ ?_ (by first | rfl | trivial | assumption)).le hj
      pcm_close_post
  · intro b' m os hSt
    exact absurd (hSt.elim_pure_left).1 id

/-- info: 'Libunistring.Proof.U16Strnlen.u16_strnlen_body' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms u16_strnlen_body

end Libunistring.Proof.U16Strnlen
