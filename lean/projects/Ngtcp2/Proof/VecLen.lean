import Ngtcp2.Code.lib.«ngtcp2_vec.c»
import SepLogic.PCM.AutoSegment

/-!
# `lib/ngtcp2_vec.c`: `ngtcp2_vec_len`

`ngtcp2_vec_len(vec, n)` returns the sum of `vec[i].len` for `i < n`, wrapping modulo 2^64.
`vec_len_body` proves the body in `SepLogic.PCM`: `vec` points at offset `o` of block `b`
and the function owns, with any fraction `q`, the `len` cell of each of the `n` elements
(`LenCells`; their values are arbitrary and `n` may be zero); the cells are handed back and the
result is canonical. Nothing else of the array is touched, so the `base` members and any padding
are not owned. The layout of `struct ngtcp2_vec` is a hypothesis: its size `sz` and the offset
`foff` of `len` (`foff + 8 ≤ sz`).

The loop is `WP.forCond_inv_exit` (the loop rule `WP.forCond_framed` with the whole footprint in the
invariant, so that the exit `return res` can use the function's postcontinuation, which is
stated for the caller's frame). The invariant is `i = k ≤ n`, `res` the wrapped sum of the first
`k` lengths, and the cells split into the first `k` and the rest. The lvalue `vec[i]` of a
struct element has no rule in the engine (`index_lval_elem` here).

This theorem is a statement about the body in the PCM logic and is not a conjunct of the
project's `Goal.safety`.
-/

set_option maxRecDepth 100000
set_option maxHeartbeats 4000000

namespace Ngtcp2.Proof.VecLen

open C99 Machine C99.Sem C99.Spec C99.Proof C99.Logic SepLogic SepLogic.PCM
open Ngtcp2.Vec

section
variable {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler}

/-- The lvalue `p[i]` of a pointer to elements of size `sz` into a live block, `i` within it. -/
theorem index_lval_elem {n : Nat} {b o i sz : Nat}
    {pty el ity : CTy} {ik : IntKind} {bv : BitVec ik.bits}
    {fs : List ExprFrame} {ctx : ExprCtx} {mods : ModSet}
    {env : Env} {blks : List BlockId} {m : Mem} {os : OSState} {k : Cont}
    {Φ : Val → Mem → OSState → Prop}
    (hpty : pty.unqual = .ptr el)
    (hszEl : sizeofTy prog.tags el = sz)
    (hsz0 : 0 < sz)
    (hidx : (if ik.signed then bv.toInt else (bv.toNat : Int)) = (i : Int))
    (hlive : ∃ blk, m.blocks b = some blk ∧ o + i * sz ≤ blk.size)
    (hk : WP prog cfg ext n
      (.running (.expr (.ret (.lval b (Int64.ofInt ((o + i * sz : Nat) : Int)) el) fs)
        ctx mods) env blks m os k) Φ) :
    WP prog cfg ext n
      (.running (.expr (.ret (.rval (.int ik bv) ity)
        (.indexIdxF .lval (.ptr b (Int64.ofInt (o : Int))) pty :: fs)) ctx mods)
        env blks m os k) Φ := by
  obtain ⟨blk, hblk, hbound⟩ := hlive
  have hoLt : o < ptrDiffLimit := Nat.lt_of_le_of_lt (by omega) blk.sizeLt
  have hmaxSz : (max 1 (sizeofTy prog.tags el) : Int) = (sz : Int) := by
    rw [hszEl]; omega
  have hadd : evalPtrAdd cfg prog.tags m (.ptr b (Int64.ofInt (o : Int))) el (i : Int) =
      some (.ptr b (Int64.ofInt ((o + i * sz : Nat) : Int))) := by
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
  refine WP.of_exprPure ?_ hk
  unfold stepExprPure
  simp only [hpty, valAsInt?, hidx, hadd, readPlace, bind, Option.bind, pure]


end

/-- `size_t`, the type of `ngtcp2_vec.len`. -/
abbrev lenTy : CTy := .typedef "size_t" (.int .u64)

/-- The `len` cells of the elements `xs` of an array of structs at offset `o` of block `b`:
element `j + i` is `step` bytes apart from its neighbours and its `len` is at
`o + (j + i) * step + foff`. -/
def LenCells (tags : TypeEnv) (b : BlockId) (q : Frac) (o step foff : Nat) :
    Nat → List (BitVec 64) → PProp
  | _, [] => pemp
  | j, x :: xs =>
    PointsTo tags b (o + j * step + foff) q lenTy (.int .u64 x) ∗
      LenCells tags b q o step foff (j + 1) xs

theorem LenCells_append (tags : TypeEnv) (b : BlockId) (q : Frac) (o step foff : Nat)
    (xs ys : List (BitVec 64)) (j : Nat) :
    LenCells tags b q o step foff j xs ∗ LenCells tags b q o step foff (j + xs.length) ys ⊢
      LenCells tags b q o step foff j (xs ++ ys) := by
  induction xs generalizing j with
  | nil =>
    simp only [LenCells, List.length_nil, Nat.add_zero, List.nil_append]
    exact (psep_emp_left _).mp
  | cons x xs ih =>
    simp only [LenCells, List.length_cons, List.cons_append]
    have hb : j + (xs.length + 1) = j + 1 + xs.length := by omega
    rw [hb]
    exact ((psep_assoc _ _ _).mp).trans (psep_mono_right (ih (j + 1)))

def vecLenSpec (tags : TypeEnv) (sz foff : Nat) : PCMFnSpec where
  paramTys := sourceTU_fn_ngtcp2_vec_len.params.map (·.ty)
  retTy := sourceTU_fn_ngtcp2_vec_len.retTy
  ghost := BlockId × Nat × Frac × List (BitVec 64) × BitVec 64
  pre := fun g args =>
    ⌜args = [.ptr g.1 (Int64.ofInt (g.2.1 : Int)), .int .u64 g.2.2.2.2] ∧
      g.2.2.2.2.toNat = g.2.2.2.1.length⌝ ∗
    LenCells tags g.1 g.2.2.1 g.2.1 sz foff 0 g.2.2.2.1
  post := fun g _ rv =>
    ⌜PCMRetCanon sourceTU_fn_ngtcp2_vec_len.retTy rv⌝ ∗
    LenCells tags g.1 g.2.2.1 g.2.1 sz foff 0 g.2.2.2.1

theorem vec_len_body {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat}
    {sz foff : Nat}
    (hsz : sizeofTy prog.tags (.structTy "ngtcp2_vec") = sz) (hfit : foff + 8 ≤ sz)
    (hfl : fieldLayout? prog.tags (.structTy "ngtcp2_vec") "len" = some (foff, lenTy)) :
    PCMBodyValid prog cfg ext n "ngtcp2_vec_len" sourceTU_fn_ngtcp2_vec_len
      (vecLenSpec prog.tags sz foff) := by
  pcm_enter
  rename_i bV _
  rcases _g with ⟨b, o, q, lens, nbv⟩
  have hS := _hSt.elim_pure_sep_right
  clear _hSt
  obtain ⟨⟨heq, hnl⟩, _hSt⟩ := hS
  dsimp only at heq hnl _hSt
  injection heq with _ha0 heq
  injection heq with _ha1 _
  subst _ha0
  injection _ha1 with _ hbv
  subst hbv
  have hlen64 : lens.length < 2 ^ 64 := hnl ▸ _bv.isLt
  have hnb : _bv.toNat = lens.length := hnl
  pcm_run
  rename_i _ _ bI _
  let sumTake : Nat → BitVec 64 := fun k => (lens.take k).foldl (· + ·) 0
  let I : Nat → PProp := fun k =>
    ⌜k ≤ lens.length⌝ ∗
    StackSlot prog.tags _bid lenTy (Val.int IntKind.u64 (sumTake k)) ∗
    StackSlot prog.tags bI lenTy (Val.int IntKind.u64 (BitVec.ofNat 64 k)) ∗
    StackSlot prog.tags bV (CTy.typedef "ngtcp2_vec" (CTy.structTy "ngtcp2_vec")).const_.ptr
      (Val.ptr b (Int64.ofInt ↑o)) ∗
    StackSlot prog.tags _b lenTy (Val.int IntKind.u64 _bv) ∗
    LenCells prog.tags b q o sz foff 0 (lens.take k) ∗
    LenCells prog.tags b q o sz foff k (lens.drop k)
  let Q : Unit → PProp := fun _ => ⌜False⌝ ∗ pemp
  refine WP.forCond_inv_exit I Q (a0 := 0) (F := _F) ?_ ?_ ?_ ?_
  · refine _hSt.conseq ?_
    dsimp only [I, sumTake]
    simp only [List.take_zero, List.drop_zero, LenCells]
    refine psep_pure_intro_left (Nat.zero_le _) ?_
    pcm_cancel
  · intro a m os hIa
    exact ⟨_, rfl⟩
  · intro j hj hIH hExit k mL osL hIa s1 hd
    obtain ⟨hkLe, hIa⟩ := hIa.elim_pure_left
    dsimp only [stepDet, stepExprPure] at hd
    injection hd with hEq; injection hEq with hEq; subst hEq
    dsimp only
    pcm_run
    all_goals try
      (refine WP.return_val_pcm rfl rfl (by pcm_cast) rfl (by pcm_free_stack) (fun _hPost => ?_)
       refine (hk _ _ _ ?_ (by first | rfl | trivial | assumption)).le hj
       pcm_close_post)
    rotate_left
    · have hge : lens.length ≤ k := by
        refine Nat.le_of_not_lt (fun hlt => ?_)
        have hk64 : k < 2 ^ 64 := by omega
        have h1 : (BitVec.ofNat 64 k).toNat = k := by simp [Nat.mod_eq_of_lt hk64]
        have h2 : ((k : Int) % 2 ^ 64) < (_bv.toNat : Int) := by
          rw [Int.emod_eq_of_lt (by omega) (by omega)]; omega
        simp [cmpOrd, IntKind.signed, IntKind.bits, h1] at _hbr
        omega
      have hkeq : k = lens.length := Nat.le_antisymm hkLe hge
      subst hkeq
      simp only [List.take_length, List.drop_length, LenCells]
      exact (psep_emp_right _).mp
    · have hk64 : k < 2 ^ 64 := by omega
      have h1 : (BitVec.ofNat 64 k).toNat = k := by simp [Nat.mod_eq_of_lt hk64]
      have hlt : k < lens.length := by
        refine Nat.lt_of_not_ge (fun hge => ?_)
        simp [cmpOrd, IntKind.signed, IntKind.bits, h1] at _hbr
        omega
      have hdrop : lens.drop k = lens[k] :: lens.drop (k + 1) := List.drop_eq_getElem_cons hlt
      rw [hdrop] at hIa
      simp only [LenCells] at hIa
      obtain ⟨blk, hblk, hbound⟩ := PCMSt.pointsTo_live
        (hIa.conseq (by pcm_frame : _ ⊢ PointsTo prog.tags b (o + k * sz + foff) q lenTy
          (Val.int .u64 lens[k]) ∗ _))
      refine index_lval_elem (i := k) (sz := sz) rfl ((sizeofTy_unqual prog.tags _).symm.trans hsz)
        (by omega) (by change ((BitVec.ofNat 64 k).toNat : Int) = (k : Int); rw [h1]) ⟨blk, hblk, by omega⟩ ?_
      pcm_run
      refine WP.member_read_pointsTo (o := o + k * sz) (foff := foff) (q := q) hfl
        (Nat.lt_of_le_of_lt (by omega) blk.sizeLt) rfl rfl (by pcm_nomods) (by pcm_get_st) ?_
      intro _hcanLen
      pcm_run
      simp only [loopNext]
      pcm_run
      have hI : ∀ (v1 v2 : Val), v1 = Val.int .u64 (sumTake (k + 1)) →
          v2 = Val.int .u64 (BitVec.ofNat 64 (k + 1)) → ∀ m,
          PCMSt m (StackSlot prog.tags bI lenTy v2 ∗ StackSlot prog.tags _bid lenTy v1 ∗
            StackSlot prog.tags bV (CTy.typedef "ngtcp2_vec" (CTy.structTy "ngtcp2_vec")).const_.ptr
              (Val.ptr b (Int64.ofInt ↑o)) ∗
            StackSlot prog.tags _b lenTy (Val.int IntKind.u64 _bv) ∗
            LenCells prog.tags b q o sz foff 0 (lens.take k) ∗
            PointsTo prog.tags b (o + k * sz + foff) q lenTy (Val.int IntKind.u64 lens[k]) ∗
            LenCells prog.tags b q o sz foff (k + 1) (lens.drop (k + 1))) _F →
          PCMSt m (I (k + 1)) _F := by
        intro v1 v2 hv1 hv2 m hm
        subst hv1 hv2
        have hm' : PCMSt m (StackSlot prog.tags _bid lenTy (Val.int .u64 (sumTake (k + 1))) ∗
            StackSlot prog.tags bI lenTy (Val.int .u64 (BitVec.ofNat 64 (k + 1))) ∗
            StackSlot prog.tags bV (CTy.typedef "ngtcp2_vec" (CTy.structTy "ngtcp2_vec")).const_.ptr
              (Val.ptr b (Int64.ofInt ↑o)) ∗
            StackSlot prog.tags _b lenTy (Val.int IntKind.u64 _bv) ∗
            (LenCells prog.tags b q o sz foff 0 (lens.take k) ∗
              PointsTo prog.tags b (o + k * sz + foff) q lenTy (Val.int IntKind.u64 lens[k])) ∗
            LenCells prog.tags b q o sz foff (k + 1) (lens.drop (k + 1))) _F :=
          hm.conseq (by pcm_cancel)
        refine hm'.conseq ?_
        dsimp only [I]
        have hsn : LenCells prog.tags b q o sz foff 0 (lens.take k) ∗
            PointsTo prog.tags b (o + k * sz + foff) q lenTy (Val.int IntKind.u64 lens[k]) ⊢
            LenCells prog.tags b q o sz foff 0 (lens.take (k + 1)) := by
          rw [List.take_succ_eq_append_getElem hlt]
          have h := LenCells_append prog.tags b q o sz foff (lens.take k) [lens[k]] 0
          have hl : (lens.take k).length = k := by simp; omega
          rw [hl, Nat.zero_add] at h
          refine (psep_mono_right ?_).trans h
          simp only [LenCells]
          exact (psep_emp_right _).mpr
        refine psep_pure_intro_left (by omega) ?_
        exact psep_mono_right (psep_mono_right (psep_mono_right (psep_mono_right
          (psep_mono_left hsn))))
      refine hIH (k + 1) _ _ (hI _ _ ?_ ?_ _ _hSt)
      · refine congrArg (Val.int IntKind.u64) ?_
        apply BitVec.eq_of_toNat_eq
        have hua : IntKind.u64.usualArith IntKind.u64 = .u64 := rfl
        simp only [hua]
        have hs1 : sumTake (k + 1) = sumTake k + lens[k] := by
          simp only [sumTake, List.take_succ_eq_append_getElem hlt, List.foldl_append,
            List.foldl_cons, List.foldl_nil]
        rw [hs1]
        generalize sumTake k = a
        generalize lens[k] = x
        simp [IntKind.signed, IntKind.bits]
        change (((a.toNat : Int) + (x.toNat : Int)) % 2 ^ 64).toNat = (a + x).toNat
        rw [BitVec.toNat_add]
        omega
      · refine congrArg (Val.int IntKind.u64) ?_
        apply BitVec.eq_of_toNat_eq
        have hua : IntKind.u64.usualArith IntKind.i32 = .u64 := rfl
        simp only [hua]
        simp [IntKind.signed, IntKind.bits, Nat.mod_eq_of_lt hk64]
        have h1' : ((k : Int) + 1) % 2 ^ 64 = (k : Int) + 1 :=
          Int.emod_eq_of_lt (by omega) (by omega)
        change (((k : Int) + 1) % 2 ^ 64).toNat = (BitVec.ofNat 64 (k + 1)).toNat
        rw [BitVec.toNat_ofNat, h1', Nat.mod_eq_of_lt (by omega)]
        omega
  · intro b' m os hSt
    exact absurd (hSt.elim_pure_left).1 id

/-- info: 'Ngtcp2.Proof.VecLen.vec_len_body' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms vec_len_body

end Ngtcp2.Proof.VecLen
