import Libunistring.Code.lib.unistr.«u16-strnlen.c»
import SepLogic.PCM.AutoSegment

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
- `ptr++` (`incDec_ptr_elem`, the bound from the cell just read);
- `ptr - s` at each exit (`ptr_sub_elem`, the bound from `U16Cells_live` on the whole run);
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


section
variable {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler}

/-- `evalPtrAdd` on an in-bounds pointer into a live block, elements of size `sz`. -/
theorem evalPtrAdd_elem {m : Mem} {b o i sz : Nat} {el : CTy}
    (hszEl : sizeofTy prog.tags el = sz) (hsz0 : 0 < sz)
    (hlive : ∃ blk, m.blocks b = some blk ∧ o + i * sz ≤ blk.size) :
    evalPtrAdd cfg prog.tags m (.ptr b (Int64.ofInt (o : Int))) el (i : Int) =
      some (.ptr b (Int64.ofInt ((o + i * sz : Nat) : Int))) := by
  obtain ⟨blk, hblk, hbound⟩ := hlive
  have hoLt : o < ptrDiffLimit := Nat.lt_of_le_of_lt (by omega) blk.sizeLt
  have hmaxSz : (max 1 (sizeofTy prog.tags el) : Int) = (sz : Int) := by
    rw [hszEl]; omega
  unfold evalPtrAdd
  by_cases h0 : i = 0
  · subst h0
    have hle : o ≤ blk.size := by omega
    simp only [Int.natCast_zero, Nat.zero_mul, Nat.add_zero, BEq.beq, decide_true, Bool.true_and]
    cases cfg.allowAddZeroAny
    · simp only [Bool.false_eq_true, ↓reduceIte, hblk, int64_ofInt_nat_toInt hoLt, hmaxSz,
        Int.zero_mul, Int.add_zero]
      simp [hle]
    · simp
  · have hne : ((i : Int) == 0) = false := by simp [BEq.beq]; omega
    simp only [hne, Bool.false_and, Bool.false_eq_true, ↓reduceIte, hblk,
      int64_ofInt_nat_toInt hoLt, hmaxSz]
    have hcast : ((o : Int) + (i : Int) * (sz : Int)) = ((o + i * sz : Nat) : Int) := by
      push_cast; rfl
    have hcond : (decide ((0 : Int) ≤ ((o + i * sz : Nat) : Int)) &&
        decide (((o + i * sz : Nat) : Int) ≤ (blk.size : Int))) = true := by
      simp only [Bool.and_eq_true, decide_eq_true_eq]; omega
    simp only [bind, Option.bind, hcast, hcond, guard_true]; rfl

/-- `p++` / `++p` on a pointer `StackSlot` holding `.ptr b (Int64.ofInt o)`, elements of size
`sz`, `o + sz` within the live block. -/
theorem incDec_ptr_elem {n : Nat} {op : IncDecOp} {bSlot b o sz : Nat} {lty el : CTy}
    {fs : List ExprFrame} {ctx : ExprCtx} {mods : ModSet}
    {env : Env} {blks : List BlockId} {m : Mem} {os : OSState} {kCont : Cont}
    {R : PProp} {F : Heaplet} {Φ : Val → Mem → OSState → Prop}
    (hop : op = .preInc ∨ op = .postInc)
    (hpty : lty.unqual = .ptr el)
    (hnc : lty.isConst = false)
    (hszEl : sizeofTy prog.tags el = sz)
    (hsz0 : 0 < sz)
    (hnomod : mods.conflicts bSlot 0 (sizeofTy prog.tags lty) = false)
    (hLive : ∃ blk, m.blocks b = some blk ∧ o + 1 * sz ≤ blk.size)
    (hs : PCMSt m (StackSlot prog.tags bSlot lty (.ptr b (Int64.ofInt (o : Int))) ∗ R) F)
    (hk : ∀ m', PCMSt m' (StackSlot prog.tags bSlot lty
        (.ptr b (Int64.ofInt ((o + 1 * sz : Nat) : Int))) ∗ R) F →
      WP prog cfg ext n
        (.running (.expr (.ret (.rval
          (match op with
            | .preInc | .preDec => .ptr b (Int64.ofInt ((o + 1 * sz : Nat) : Int))
            | _ => .ptr b (Int64.ofInt (o : Int))) lty) fs) ctx
          ({ bid := bSlot, off := 0, len := sizeofTy prog.tags lty } :: mods)) env blks m' os kCont) Φ) :
    WP prog cfg ext n
      (.running (.expr (.ret (.lval bSlot 0 lty) (.incDecF op :: fs)) ctx mods) env blks m os kCont) Φ := by
  have hsk : scalarKind? lty = some .ptr := by unfold scalarKind?; rw [hpty]
  have hisPtr : lty.isPtr = true := by unfold CTy.isPtr; rw [hpty]
  have hadd := evalPtrAdd_elem (prog := prog) (cfg := cfg) (m := m) (b := b) (o := o) (i := 1)
    hszEl hsz0 hLive
  have hbin : applyBinary cfg prog.tags m .add (.ptr b (Int64.ofInt (o : Int))) lty
      (.int .i32 (BitVec.ofInt 32 1)) (.int .i32) =
      some (.ptr b (Int64.ofInt ((o + 1 * sz : Nat) : Int)), lty.unqual) := by
    unfold applyBinary valAsInt?
    simp only [hisPtr, Bool.true_or, ↓reduceIte, hpty, IntKind.signed]
    simpa [hpty] using congrArg (Option.map (·, CTy.ptr el)) hadd
  rcases hop with rfl | rfl
  · exact WP.incDec_stackSlot hsk hnc hnomod hs hbin trivial hk
  · exact WP.incDec_stackSlot hsk hnc hnomod hs hbin trivial hk

/-- `p1 - p2` for pointers into the same live block, `p1` `c` elements of size `sz` past `p2`. -/
theorem ptr_sub_elem {n : Nat} {b o c sz : Nat} {t1 t2 el : CTy}
    {fs : List ExprFrame} {ctx : ExprCtx} {mods : ModSet}
    {env : Env} {blks : List BlockId} {m : Mem} {os : OSState} {k : Cont}
    {Φ : Val → Mem → OSState → Prop}
    (ht1 : t1.unqual = .ptr el)
    (ht2 : t2.isPtr = true)
    (hsz : sizeofTy prog.tags el = sz)
    (hsz0 : 0 < sz)
    (hlive : ∃ blk, m.blocks b = some blk ∧ o + c * sz ≤ blk.size)
    (hk : WP prog cfg ext n
      (.running (.expr (.ret (.rval (.int .i64 (BitVec.ofInt 64 (c : Int))) (.int .i64)) fs)
        ctx mods) env blks m os k) Φ) :
    WP prog cfg ext n
      (.running (.expr (.ret (.rval (.ptr b (Int64.ofInt (o : Int))) t2)
        (.binRhsF .sub (.ptr b (Int64.ofInt ((o + c * sz : Nat) : Int))) t1 :: fs)) ctx mods)
        env blks m os k) Φ := by
  obtain ⟨blk, hblk, hbound⟩ := hlive
  have hlt1 : o + c * sz < ptrDiffLimit := Nat.lt_of_le_of_lt hbound blk.sizeLt
  have hlt2 : o < ptrDiffLimit := Nat.lt_of_le_of_lt (by omega) blk.sizeLt
  have h1 : t1.isPtr = true := by unfold CTy.isPtr; rw [ht1]
  have hi1 := int64_ofInt_nat_toInt hlt1
  have hi2 := int64_ofInt_nat_toInt hlt2
  have hcsz : c ≤ c * sz := Nat.le_mul_of_pos_right c hsz0
  have hrange : IntKind.i64.inRange (c : Int) = true := by
    rw [ptrDiffLimit_val] at hlt1 hlt2
    unfold IntKind.inRange IntKind.minVal IntKind.maxVal IntKind.signed IntKind.bits
    simp only [↓reduceIte, Bool.and_eq_true, decide_eq_true_eq]
    omega
  refine WP.of_exprPure ?_ hk
  unfold stepExprPure applyBinary evalPtrDiff ofIntExact
  have hmax : (max 1 (sizeofTy prog.tags el) : Int) = (sz : Int) := by rw [hsz]; omega
  have hdiff : ((o + c * sz : Nat) : Int) - (o : Int) = (c : Int) * (sz : Int) := by push_cast; omega
  have hszI : (sz : Int) ≠ 0 := by omega
  have hmodI : (c : Int) * (sz : Int) % (sz : Int) = 0 := Int.mul_emod_left _ _
  have hdivI : (c : Int) * (sz : Int) / (sz : Int) = (c : Int) := Int.mul_ediv_cancel _ hszI
  have hcond : (decide ((0 : Int) ≤ ((o + c * sz : Nat) : Int)) &&
      decide (((o + c * sz : Nat) : Int) ≤ (blk.size : Int)) &&
      decide ((0 : Int) ≤ (o : Int)) && decide ((o : Int) ≤ (blk.size : Int))) = true := by
    simp only [Bool.and_eq_true, decide_eq_true_eq]; omega
  simp only [h1, ht2, Bool.true_or, Bool.and_self, ↓reduceIte, ht1, BEq.beq, decide_true,
    guard_true, hblk, hi1, hi2, hmax, hdiff, hmodI, hdivI, IntKind.signed, hrange, bind,
    Option.bind, hcond, Option.map_some]
  rfl

end

/-- `uint16_t`, the element type of `s`. -/
abbrev u16Ty : CTy := .typedef "uint16_t" (.typedef "__uint16_t" (.int .u16))

/-- The 16-bit units `xs` at offset `o` of block `b`, unit `j + i` at `o + (j + i) * 2`. -/
def U16Cells (tags : TypeEnv) (b : BlockId) (q : Frac) (o : Nat) : Nat → List (BitVec 16) → PProp
  | _, [] => pemp
  | j, x :: xs => PointsTo tags b (o + j * 2) q u16Ty (.int .u16 x) ∗ U16Cells tags b q o (j + 1) xs

theorem U16Cells_append (tags : TypeEnv) (b : BlockId) (q : Frac) (o : Nat)
    (xs ys : List (BitVec 16)) (j : Nat) :
    U16Cells tags b q o j xs ∗ U16Cells tags b q o (j + xs.length) ys ⊢
      U16Cells tags b q o j (xs ++ ys) := by
  induction xs generalizing j with
  | nil =>
    simp only [U16Cells, List.length_nil, Nat.add_zero, List.nil_append]
    exact (psep_emp_left _).mp
  | cons x xs ih =>
    simp only [U16Cells, List.length_cons, List.cons_append]
    have hb : j + (xs.length + 1) = j + 1 + xs.length := by omega
    rw [hb]
    exact ((psep_assoc _ _ _).mp).trans (psep_mono_right (ih (j + 1)))

/-- Name the value of the first slot of an assertion. -/
theorem PCMSt.name_slot {m : Mem} {tags : TypeEnv} {b : BlockId} {ty : CTy} {v : Val} {R : PProp}
    {F : Heaplet} (h : PCMSt m (StackSlot tags b ty v ∗ R) F) :
    ∃ v', v' = v ∧ PCMSt m (StackSlot tags b ty v' ∗ R) F :=
  ⟨v, rfl, h⟩

theorem U16Cells_take_drop (tags : TypeEnv) (b : BlockId) (q : Frac) (o : Nat)
    (xs : List (BitVec 16)) (k : Nat) (hk : k ≤ xs.length) :
    U16Cells tags b q o 0 (xs.take k) ∗ U16Cells tags b q o k (xs.drop k) ⊢
      U16Cells tags b q o 0 xs := by
  have h := U16Cells_append tags b q o (xs.take k) (xs.drop k) 0
  have hl : (xs.take k).length = k := by simp; omega
  rw [hl, Nat.zero_add, List.take_append_drop] at h
  exact h

theorem U16Cells_take_cons_drop (tags : TypeEnv) (b : BlockId) (q : Frac) (o : Nat)
    (xs : List (BitVec 16)) (k : Nat) (hk : k < xs.length) :
    U16Cells tags b q o 0 (xs.take k) ∗
      PointsTo tags b (o + k * 2) q u16Ty (.int .u16 xs[k]) ∗ U16Cells tags b q o (k + 1) (xs.drop (k + 1)) ⊢
      U16Cells tags b q o 0 xs := by
  have h := U16Cells_take_drop tags b q o xs k (Nat.le_of_lt hk)
  rw [List.drop_eq_getElem_cons hk] at h
  exact h

/-- Owning a nonempty run of units keeps their block live up to the end of the run. -/
theorem U16Cells_live {tags : TypeEnv} {b : BlockId} {q : Frac} {o : Nat} :
    ∀ (xs : List (BitVec 16)) (j : Nat) {m : Mem} {R : PProp} {F : Heaplet}, xs ≠ [] →
      PCMSt m (U16Cells tags b q o j xs ∗ R) F →
      ∃ blk, m.blocks b = some blk ∧ o + (j + xs.length) * 2 ≤ blk.size
  | [], _, _, _, _, h, _ => absurd rfl h
  | [x], j, _, _, _, _, hs => by
    have h2 : sizeofTy tags u16Ty = 2 := by
      rw [sizeofTy_scalar tags (sk := .int .u16) rfl]; rfl
    obtain ⟨blk, hblk, hbd⟩ := PCMSt.pointsTo_live (hs.conseq (psep_assoc _ _ _).mp)
    refine ⟨blk, hblk, ?_⟩
    simp only [List.length_singleton]
    rw [h2] at hbd
    omega
  | x :: y :: ys, j, _, _, _, _, hs => by
    have hs' := hs.conseq ((psep_assoc _ _ _).mp.trans (psep_left_comm _ _ _).mp)
    obtain ⟨blk, hblk, hbd⟩ := U16Cells_live (y :: ys) (j + 1) (List.cons_ne_nil _ _) hs'
    refine ⟨blk, hblk, ?_⟩
    simp only [List.length_cons] at hbd ⊢
    omega

def strnlenSpec (tags : TypeEnv) : PCMFnSpec where
  paramTys := sourceTU_fn_u16_strnlen.params.map (·.ty)
  retTy := sourceTU_fn_u16_strnlen.retTy
  ghost := BlockId × Nat × Frac × BitVec 64 × List (BitVec 16)
  pre := fun g args =>
    ⌜args = [.ptr g.1 (Int64.ofInt (g.2.1 : Int)), .int .u64 g.2.2.2.1] ∧
      (g.2.2.2.1.toNat ≤ g.2.2.2.2.length ∨ (0 : BitVec 16) ∈ g.2.2.2.2) ∧ g.2.2.2.2 ≠ []⌝ ∗
    U16Cells tags g.1 g.2.2.1 g.2.1 0 g.2.2.2.2
  post := fun g _ rv =>
    ⌜PCMRetCanon sourceTU_fn_u16_strnlen.retTy rv⌝ ∗
    U16Cells tags g.1 g.2.2.1 g.2.1 0 g.2.2.2.2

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
    U16Cells prog.tags b q o 0 (vs.take k) ∗ U16Cells prog.tags b q o k (vs.drop k)
  let Q : Unit → PProp := fun _ => ⌜False⌝ ∗ pemp
  refine WP.forCond_inv_exit I Q (a0 := 0) (F := _F) ?_ ?_ ?_ ?_
  · refine _hSt.conseq ?_
    dsimp only [I]
    rw [← hml]
    simp only [List.take_zero, List.drop_zero, U16Cells, Nat.zero_mul, Nat.add_zero, Nat.sub_zero,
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
    by_cases hlt : k < vs.length
    · pcm_run
      · -- `maxlen == 0`: the loop ends with `ptr = s + k`.
        have hSt2 := hIa.conseq ((by pcm_frame : _ ⊢ (U16Cells prog.tags b q o 0 (vs.take k) ∗
          U16Cells prog.tags b q o k (vs.drop k)) ∗ _).trans
          (psep_mono_left (U16Cells_take_drop prog.tags b q o vs k hkl)))
        clear hIa
        obtain ⟨blk, hblk, hbd⟩ := U16Cells_live vs 0 hne hSt2
        refine ptr_sub_elem (c := k) (sz := 2) rfl rfl
          (by rw [← sizeofTy_unqual, sizeofTy_scalar prog.tags (sk := .int .u16) rfl]; rfl)
          (by omega) ⟨blk, hblk, by omega⟩ ?_
        pcm_run
        refine WP.return_val_pcm rfl rfl (by pcm_cast) rfl (by pcm_free_stack) (fun _hPost => ?_)
        refine (hk _ _ _ ?_ (by first | rfl | trivial | assumption)).le hj
        pcm_close_post
      · rw [List.drop_eq_getElem_cons hlt] at hIa
        simp only [U16Cells] at hIa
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
          refine incDec_ptr_elem (b := b) (o := o + k * 2) (sz := 2) (Or.inr rfl) rfl rfl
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
          have hsn : U16Cells prog.tags b q o 0 (vs.take k) ∗
              PointsTo prog.tags b (o + k * 2) q u16Ty (Val.int IntKind.u16 vs[k]) ⊢
              U16Cells prog.tags b q o 0 (vs.take (k + 1)) := by
            rw [List.take_succ_eq_append_getElem hlt]
            have h := U16Cells_append prog.tags b q o (vs.take k) [vs[k]] 0
            have hl : (vs.take k).length = k := by simp; omega
            rw [hl, Nat.zero_add] at h
            refine (psep_mono_right ?_).trans h
            simp only [U16Cells]
            exact (psep_emp_right _).mpr
          refine hIH (k + 1) _ _ ((_hSt.conseq (by pcm_cancel : _ ⊢
            StackSlot prog.tags _bid u16Ty.const_.ptr
              (Val.ptr b (Int64.ofInt ((o + (k + 1) * 2 : Nat) : Int))) ∗
            StackSlot prog.tags sS u16Ty.const_.ptr (Val.ptr b (Int64.ofInt ↑o)) ∗
            StackSlot prog.tags _b (CTy.typedef "size_t" (CTy.int IntKind.u64))
              (Val.int IntKind.u64 (BitVec.ofNat 64 (ml - (k + 1)))) ∗
            (U16Cells prog.tags b q o 0 (vs.take k) ∗
              PointsTo prog.tags b (o + k * 2) q u16Ty (Val.int IntKind.u16 vs[k])) ∗
            U16Cells prog.tags b q o (k + 1) (vs.drop (k + 1)))).conseq ?_)
          dsimp only [I]
          refine psep_pure_intro_left ⟨by omega, by omega, ?_⟩ ?_
          · rw [List.take_succ_eq_append_getElem hlt]
            intro x hx
            rcases List.mem_append.mp hx with hx | hx
            · exact hnzk x hx
            · rw [List.mem_singleton.mp hx]; exact hnz
          · exact psep_mono_right (psep_mono_right (psep_mono_right (psep_mono_left hsn)))
        · -- `*ptr == 0`: the loop ends with `ptr = s + k`.
          have hSt2 := hIa.conseq ((by pcm_frame : _ ⊢ (U16Cells prog.tags b q o 0 (vs.take k) ∗
            PointsTo prog.tags b (o + k * 2) q u16Ty (Val.int .u16 vs[k]) ∗
            U16Cells prog.tags b q o (k + 1) (vs.drop (k + 1))) ∗ _).trans
            (psep_mono_left (U16Cells_take_cons_drop prog.tags b q o vs k hlt)))
          clear hIa
          obtain ⟨blk, hblk, hbd⟩ := U16Cells_live vs 0 hne hSt2
          refine ptr_sub_elem (c := k) (sz := 2) rfl rfl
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
      have hSt2 := hIa.conseq ((by pcm_frame : _ ⊢ (U16Cells prog.tags b q o 0 (vs.take k) ∗
        U16Cells prog.tags b q o k (vs.drop k)) ∗ _).trans
        (psep_mono_left (U16Cells_take_drop prog.tags b q o vs k hkl)))
      clear hIa
      obtain ⟨blk, hblk, hbd⟩ := U16Cells_live vs 0 hne hSt2
      pcm_run
      refine ptr_sub_elem (c := k) (sz := 2) rfl rfl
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
