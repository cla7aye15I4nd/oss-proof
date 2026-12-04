import SepLogic.Buf

/-!
# Pointers Into an Owned Object (`SepLogic.ObjPtr`)

A struct may keep a pointer into one of its own array members (`state->next` points into
`state->codes`). Such a pointer is a value `.ptr b (Int64.ofInt o)` with `b` the block of
the object itself. The rule here is the difference of two such pointers, `p - q`: both
lie inside the object, and their distance is a multiple of the element size.
-/

namespace C99.Logic

open Machine C99 C99.Sem C99.Proof

section
variable {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler}

/-- `p - q` for two pointers into the same block, in units of an element of `s` bytes. -/
theorem applyBinary_ptr_diff_elems {tags : TypeEnv} {m : Mem} {b : BlockId} {blk : Block}
    {el t1 t2 : CTy} {o1 o2 : Int} {s : Nat} {origin : Option PtrOrigin}
    (hb : m.blocks b = some blk) (ht1 : t1.unqual = .ptr el) (ht2 : t2.isPtr = true)
    (hsz : sizeofTy tags el = s) (hs : 0 < s)
    (h1 : 0 ≤ o1) (h1' : o1 ≤ blk.size) (h2 : 0 ≤ o2) (h2' : o2 ≤ blk.size)
    (hdiv : (o1 - o2) % (s : Int) = 0)
    (hc1 : PtrOrigin.covers origin o1 0 = true := by rfl)
    (hc2 : PtrOrigin.covers origin o2 0 = true := by rfl) :
    applyBinary cfg tags m .sub (.ptr b (Int64.ofInt o1) origin) t1 (.ptr b (Int64.ofInt o2) origin) t2 =
      some (.int .i64 (BitVec.ofInt 64 ((o1 - o2) / (s : Int))), .int .i64) := by
  have ht1' : (Int64.ofInt o1).toInt = o1 := ofInt_off_toInt h1 h1' blk.sizeLt
  have ht2' : (Int64.ofInt o2).toInt = o2 := ofInt_off_toInt h2 h2' blk.sizeLt
  have hp : t1.isPtr = true := by simp [CTy.isPtr, ht1]
  have hsl : (blk.size : Int) < 9223372036854775808 := by
    have := Int.ofNat_lt.mpr blk.sizeLt
    simpa [ptrDiffLimit] using this
  have hspos : (0 : Int) < (s : Int) := Int.ofNat_lt.mpr hs
  have hq1 : (o1 - o2) / (s : Int) ≤ blk.size := by
    have : (o1 - o2) / (s : Int) ≤ (blk.size : Int) / (s : Int) :=
      Int.ediv_le_ediv hspos (by omega)
    have h3 : (blk.size : Int) / (s : Int) ≤ blk.size :=
      Int.ediv_le_self _ (Int.natCast_nonneg _)
    omega
  have hq2 : -(blk.size : Int) ≤ (o1 - o2) / (s : Int) := by
    have h3 : -(blk.size : Int) / (s : Int) ≤ (o1 - o2) / (s : Int) :=
      Int.ediv_le_ediv hspos (by omega)
    have h4 : -(blk.size : Int) ≤ -(blk.size : Int) / (s : Int) := by
      rw [Int.le_ediv_iff_mul_le hspos]
      have : (blk.size : Int) * 1 ≤ (blk.size : Int) * (s : Int) :=
        Int.mul_le_mul_of_nonneg_left (by omega) (Int.natCast_nonneg _)
      rw [Int.neg_mul]
      omega
    omega
  have hr : IntKind.i64.inRange ((o1 - o2) / (s : Int)) = true := by
    simp only [IntKind.inRange, IntKind.minVal, IntKind.maxVal, IntKind.signed, IntKind.bits,
      Bool.and_eq_true, decide_eq_true_eq, ↓reduceIte]
    omega
  have hmax : (max 1 (s : Int)) = (s : Int) := Int.max_eq_right (by omega)
  unfold applyBinary
  simp [hp, ht2, ht1, evalPtrDiff, hb, ht1', ht2', h1, h2, h1', h2', hc1, hc2, hsz, hmax, hdiv, ofIntExact, hr,
    IntKind.signed, IntKind.bits, bind, Option.bind]

/-- `p - q` for two pointers into the owned object at position `i` of the symbolic heap
(`state->next - state->codes`). `sz` is the size of the object and `s` that of an
element, both as numerals (`c_eval_nat`), so that the conditions are linear arithmetic. -/
theorem SafeN.sobj_ptr_diff {n : Nat} {origin : Option PtrOrigin} {t1 t2 el : CTy} {b : BlockId} {kd : AllocKind}
    {L : SLayout} {vals : String → Option Val} {p q : Val} {o1 o2 : Int} {s s0 sz : Nat} {i : Nat}
    {atoms : List HProp} {F : PMem}
    {fs : List ExprFrame} {ctx : ExprCtx} {mods : ModSet} {env : Env} {blks : List BlockId}
    {m : Mem} {os : OSState} {kc : Cont}
    (hS : St m atoms F) (hq : q = .ptr b (Int64.ofInt o2) origin) (hp : p = .ptr b (Int64.ofInt o1) origin)
    (hi : nth? atoms i = some (sobj prog.tags kd b L vals)) (hL : L.size = sz)
    (ht1 : t1.unqual = .ptr el) (ht2 : t2.isPtr = true)
    (hsz : sizeofTy prog.tags el = s0) (hs0 : s0 = s) (hs : 0 < s)
    (h1 : 0 ≤ o1) (h1' : o1 ≤ sz) (h2 : 0 ≤ o2) (h2' : o2 ≤ sz)
    (hdiv : (o1 - o2) % (s : Int) = 0)
    (hk : SafeN prog cfg ext n
      (.running (.expr (.ret (.rval (.int .i64 (BitVec.ofInt 64 ((o1 - o2) / (s : Int)))) (.int .i64))
        fs) ctx mods) env blks m os kc))
    (hc1 : PtrOrigin.covers origin o1 0 = true := by rfl)
    (hc2 : PtrOrigin.covers origin o2 0 = true := by rfl) :
    SafeN prog cfg ext n
      (.running (.expr (.ret (.rval q t2) (.binRhsF .sub p t1 :: fs)) ctx mods) env blks m os kc) := by
  subst hq hp hL hs0
  obtain ⟨blk, hb, hob⟩ := hS.sobj_in hi
  have hsize := hob.size
  exact SafeN.binop
    (applyBinary_ptr_diff_elems hb ht1 ht2 hsz hs h1 (by omega) h2 (by omega) hdiv hc1 hc2) hk

end

/-! ## The executor's rule -/

open Lean Elab Tactic Meta in
/-- Close a goal `t = ?n`, where `t` is a closed term of type `Nat` (the size of a layout,
say) and `?n` is not known yet, by computing `t`: `?n` becomes the numeral. With plain
`rfl` it would become the term `t` itself, and linear arithmetic could not use it. -/
elab "c_eval_nat" : tactic => withMainContext do
  let g ← getMainGoal
  let ty ← instantiateMVars (← g.getType)
  let some (_, lhs, rhs) := ty.eq? | throwError "c_eval_nat: the goal is not an equation"
  let v ← whnf lhs
  let some n := v.rawNatLit? | throwError "c_eval_nat: {lhs} does not compute to a numeral"
  unless ← isDefEq rhs (mkNatLit n) do throwError "c_eval_nat: {rhs} is not {n}"
  evalTactic (← `(tactic| rfl))

/-- The size of an element type: a scalar, or a fact in the context. -/
macro "c_elem_size" : tactic => `(tactic| first | exact sizeofTy_scalar _ rfl | assumption)

set_option hygiene false in
macro_rules
  | `(tactic| c_step_ext) => `(tactic| (c_top_frame binRhsF; first
    | (apply SafeN.sobj_ptr_diff (hS := hS); rfl; rfl; c_nth; c_eval_nat; rfl; rfl; c_elem_size; c_eval_nat;
       decide;
       c_side; c_side; c_side; c_side; c_side)))

end C99.Logic
