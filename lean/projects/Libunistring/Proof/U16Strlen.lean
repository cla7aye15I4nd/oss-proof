import Libunistring.Code.lib.unistr.«u16-strlen.c»
import SepLogic.PCM.AutoSegment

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
proof uses `incDec_ptr_elem` (`ptr++`) and `ptr_sub_elem` (`ptr - s`), and the read `*ptr`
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

/-- A 16-bit unit promoted to `int` keeps its value. -/
theorem toInt_ofInt32_u16 (x : BitVec 16) :
    (BitVec.ofInt 32 (x.toNat : Int)).toInt = (x.toNat : Int) := by
  have h := x.isLt
  rw [BitVec.toInt_ofInt]
  exact Int.bmod_eq_of_le (by omega) (by simp; omega)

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

def strlenSpec (tags : TypeEnv) : PCMFnSpec where
  paramTys := sourceTU_fn_u16_strlen.params.map (·.ty)
  retTy := sourceTU_fn_u16_strlen.retTy
  ghost := BlockId × Nat × Frac × List (BitVec 16)
  pre := fun g args =>
    ⌜args = [.ptr g.1 (Int64.ofInt (g.2.1 : Int))] ∧ (∀ x ∈ g.2.2.2, x ≠ 0)⌝ ∗
    U16Cells tags g.1 g.2.2.1 g.2.1 0 (g.2.2.2 ++ [0])
  post := fun g _ rv =>
    ⌜PCMRetCanon sourceTU_fn_u16_strlen.retTy rv⌝ ∗
    U16Cells tags g.1 g.2.2.1 g.2.1 0 (g.2.2.2 ++ [0])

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
    U16Cells prog.tags b q o 0 (ws.take k) ∗ U16Cells prog.tags b q o k (ws.drop k)
  let Q : Unit → PProp := fun _ => ⌜False⌝ ∗ pemp
  refine WP.forCond_inv_exit I Q (a0 := 0) (F := _F) ?_ ?_ ?_ ?_
  · refine _hSt.conseq ?_
    dsimp only [I, ws]
    simp only [List.take_zero, List.drop_zero, U16Cells, Nat.zero_mul, Nat.add_zero]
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
    have hdrop : ws.drop k = ws[k] :: ws.drop (k + 1) := List.drop_eq_getElem_cons hwl
    rw [hdrop] at hIa
    simp only [U16Cells] at hIa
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
      have h2 : sizeofTy prog.tags u16Ty = 2 := by
        rw [sizeofTy_scalar prog.tags (sk := .int .u16) rfl]; rfl
      refine incDec_ptr_elem (b := b) (o := o + k * 2) (sz := 2) (Or.inr rfl) rfl rfl
        (by rw [← sizeofTy_unqual, sizeofTy_scalar prog.tags (sk := .int .u16) rfl]; rfl)
        (by omega) (by pcm_nomods)
        ⟨blk, hblk, by omega⟩ (by pcm_get_st) ?_
      intro _mP _hStP
      pcm_run
      have hp : o + k * 2 + 1 * 2 = o + (k + 1) * 2 := by omega
      rw [hp] at _hStP
      have hsn : U16Cells prog.tags b q o 0 (ws.take k) ∗
          PointsTo prog.tags b (o + k * 2) q u16Ty (Val.int IntKind.u16 ws[k]) ⊢
          U16Cells prog.tags b q o 0 (ws.take (k + 1)) := by
        rw [List.take_succ_eq_append_getElem hwl]
        have h := U16Cells_append prog.tags b q o (ws.take k) [ws[k]] 0
        have hl : (ws.take k).length = k := by simp; omega
        rw [hl, Nat.zero_add] at h
        refine (psep_mono_right ?_).trans h
        simp only [U16Cells]
        exact (psep_emp_right _).mpr
      refine hIH (k + 1) _ _ ((_hStP.conseq (by pcm_cancel :  _ ⊢
        StackSlot prog.tags _bid (CTy.typedef "uint16_t" (CTy.typedef "__uint16_t" (CTy.int IntKind.u16))).const_.ptr
          (Val.ptr b (Int64.ofInt ((o + (k + 1) * 2 : Nat) : Int))) ∗
        StackSlot prog.tags _b (CTy.typedef "uint16_t" (CTy.typedef "__uint16_t" (CTy.int IntKind.u16))).const_.ptr
          (Val.ptr b (Int64.ofInt ↑o)) ∗
        (U16Cells prog.tags b q o 0 (ws.take k) ∗
          PointsTo prog.tags b (o + k * 2) q u16Ty (Val.int IntKind.u16 ws[k])) ∗
        U16Cells prog.tags b q o (k + 1) (ws.drop (k + 1)))).conseq ?_)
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
      have h2 : sizeofTy prog.tags u16Ty = 2 := by
        rw [sizeofTy_scalar prog.tags (sk := .int .u16) rfl]; rfl
      refine ptr_sub_elem (c := vs.length) (sz := 2) rfl rfl
        (by rw [← sizeofTy_unqual, sizeofTy_scalar prog.tags (sk := .int .u16) rfl]; rfl)
        (by omega) ⟨blk, hblk, by omega⟩ ?_
      pcm_run
      refine WP.return_val_pcm rfl rfl (by pcm_cast) rfl (by pcm_free_stack) (fun _hPost => ?_)
      refine (hk _ _ _ ?_ (by first | rfl | trivial | assumption)).le hj
      pcm_close_post
      have ht : ws.take vs.length = vs := by simp [ws]
      have hd : ws.drop (vs.length + 1) = [] := by simp [ws]
      have hw0 : ws[vs.length] = 0 := by simp [ws]
      rw [ht, hd, hw0]
      have h := U16Cells_append prog.tags b q o vs [0] 0
      rw [Nat.zero_add] at h
      refine (psep_mono_right ?_).trans h
      simp only [U16Cells]
      exact fun _ h => h
  · intro b' m os hSt
    exact absurd (hSt.elim_pure_left).1 id

/-- info: 'Libunistring.Proof.U16Strlen.u16_strlen_body' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms u16_strlen_body

end Libunistring.Proof.U16Strlen
