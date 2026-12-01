import SepLogic.Tactic

/-!
# Scalar Objects of the Frame (`SepLogic.Global`)

A global that no function writes (`static const unsigned maxint = -1;`, a counter that is
only initialised) is part of the persistent frame. `FVal tags F b ty v` says that block
`b` of the frame is a scalar object of type `ty` that holds `v`; nobody owns it, so it
cannot change. Two rules use it: reading the variable (`SafeN.read_var_frame`) and taking
the place of a variable whose binding is a hypothesis about the global environment
(`SafeN.var_lval`, for `&global`).
-/

namespace C99.Logic

open Machine C99 C99.Sem C99.Proof

/-- Block `b` of the frame is a scalar object of type `ty` that holds `v`. -/
def FVal (tags : TypeEnv) (F : PMem) (b : BlockId) (ty : CTy) (v : Val) : Prop :=
  ∃ blk, F b = some blk ∧ ∀ m : Mem, m.blocks b = some blk → readVal tags m b 0 ty = some v

theorem FVal.mono {tags : TypeEnv} {F F' : PMem} {b : BlockId} {ty : CTy} {v : Val}
    (h : FVal tags F b ty v) (hsub : PMem.Sub F F') : FVal tags F' b ty v := by
  obtain ⟨blk, hF, hrd⟩ := h
  exact ⟨blk, hsub b blk hF, hrd⟩

section
variable {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {G : PMem}

/-- Read a scalar variable that lives in the frame. Whatever the expression has modified so
far is owned, so it is not this object. -/
theorem SafeN.read_var_frame {n : Nat} {x : String} {b : BlockId} {ty : CTy}
    {v : Val} {sk : ScalarKind} {atoms : List HProp} {F : PMem}
    {fs : List ExprFrame} {ctx : ExprCtx} {mods : ModSet} {env : Env} {blks : List BlockId}
    {m : Mem} {os : OSState} {k : Cont}
    (hlook : env.lookup x = some (b, ty))
    (hS : St m atoms F)
    (hF : FVal prog.tags F b ty v)
    (hsk : scalarKind? ty = some sk)
    (hmods : ModsOwned atoms mods)
    (hk : SafeN prog cfg ext n (.running (.expr (.ret (.rval v ty.decay) fs) ctx mods) env blks m os k)) :
    SafeN prog cfg ext n (.running (.expr (.eval .rval (.var x) fs) ctx mods) env blks m os k) := by
  obtain ⟨blk, hFb, hrd⟩ := hF
  refine SafeN.of_exprPure ?_ hk
  unfold stepExprPure
  simp [hlook, readPlace_scalar hsk (hS.no_conflict_frame hFb hmods _ _) (hrd m (hS.frame_block hFb))]

/-- The place of a variable whose binding is known from a hypothesis (a global). -/
theorem SafeN.var_lval {n : Nat} {x : String} {b : BlockId} {ty : CTy}
    {fs : List ExprFrame} {ctx : ExprCtx} {mods : ModSet} {env : Env} {blks : List BlockId}
    {m : Mem} {os : OSState} {k : Cont}
    (hlook : env.lookup x = some (b, ty))
    (hk : SafeN prog cfg ext n (.running (.expr (.ret (.lval b 0 ty) fs) ctx mods) env blks m os k)) :
    SafeN prog cfg ext n (.running (.expr (.eval .lval (.var x) fs) ctx mods) env blks m os k) := by
  refine SafeN.of_exprPure ?_ hk
  unfold stepExprPure
  simp [hlook]

end

set_option hygiene false in
/-- Read a global scalar of the frame: `c_read_global hv` with `hv : FVal tags F b ty v`.
The binding of the name is taken from the hypotheses in scope. -/
macro "c_read_global" hv:term:max : tactic =>
  `(tactic| (apply SafeN.read_var_frame (hS := hS) (hF := $hv)
             · c_lookup
             · rfl
             · first
                 | exact trivial
                 | (repeat (first | exact trivial | (refine ⟨?_, ?_⟩; c_mod_owned)))))

/-- The place of a global (`&global`): the binding of the name is taken from the
hypotheses in scope. -/
macro "c_global_lval" : tactic =>
  `(tactic| (apply SafeN.var_lval
             · c_lookup))

end C99.Logic
