import C99.ContractSafety
import VCGen.Call
import VCGen.AutoCore


namespace VCGen.Call
open C99 Machine C99.Sem C99.Spec C99.Proof

/-- A parameterless scalar query that preserves all blocks. -/
abbrev ConstQueryBody (prog : Prog) (cfg : PointerConfig) (ext : ExtHandler) (fn : FnDef) (v : Val) :=
  vcFn prog cfg (SpecEnv.empty prog cfg ext) fn (annotateCStmt {} fn.body)
    (fun _ _ args => args = [])
    (fun m _ _ rv m' _ => rv = v ∧ ∀ b, m'.blocks b = m.blocks b)

theorem statelessCall_of_constQuery {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler}
    {fn : FnDef} {v : Val} {c : FnContract Unit} {fresh : Bool} {env : Env} {m0 : Mem}
    (hf : prog.fns fn.name = some fn)
    (hp : prog.fnProtos fn.name = some (fn.retTy, fn.params.map (·.ty), false))
    (name : c.fnName = fn.name) (params : fn.params = []) (empty : c.paramTys = [])
    (fixed : fn.variadic = false) (nonvoid : fn.retTy.isVoid = false)
    (scalar : ValScalarTyped fn.retTy v) (typed : ValHasCTy c.retTy v)
    (ensures : ∀ m m', c.post prog.tags (fun _ => False) () m [] v m' ())
    (body : ConstQueryBody prog cfg ext fn v)
    (cert : internalContractOK fn = true := by first | assumption | rfl) : StatelessCall cfg ext fresh prog env m0 c := by
  intro m os args _ len _ _
  rw [empty] at len
  obtain rfl : args = [] := List.eq_nil_of_length_eq_zero len
  have start : ∃ s, callState prog env m os fn.name [] = some s := by
    unfold callState
    rw [hp, params]
    exact ⟨_, rfl⟩
  obtain ⟨s, hs⟩ := start
  have wp := WPTerm.callState_of_vcFn
    (post := fun m _ _ rv m' _ => rv = v ∧ ∀ b, m'.blocks b = m.blocks b) hf hp fixed (erase_annotateCStmt {} _)
    (by simp [params]) (Or.inr ⟨nonvoid, fun _ _ _ _ _ _ h => h.1.symm ▸ scalar⟩)
    (fun _ _ _ _ _ _ _ _ eq h => ⟨h.1, fun b => (eq b).trans (h.2 b)⟩)
    body (by simp [params]) (by simp) rfl hs cert
  refine ⟨s, name ▸ hs, wp.safe, wp.terminatesSafely, ?_⟩
  intro rv m' os' hr
  obtain ⟨rfl, eq⟩ := wp.post hr
  exact ⟨typed, ensures m m', FramePreserved.of_unchanged fun b _ => eq b⟩

end VCGen.Call
