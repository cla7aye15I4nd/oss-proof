import Libpsl.Proof.InitBuiltin
import Libpsl.Proof.Concurrency.Builtin
import VCGen.AutoCore
import VCGen.Call

/-! The destructor immediately returns for a null or built-in context. -/

namespace Libpsl.Proof

open C99 Machine C99.Sem C99.Proof C99.Spec VCGen VCGen.Call Libpsl.Psl

theorem free_static_vcFn {p : Prog} {cfg : PointerConfig} {ext : ExtHandler} {b : BlockId} {ty : CTy}
    (bound : (p.fnStatics "psl_free" ++ p.globalEnv).lookup "builtin_psl" = some (b, ty))
    (objectType : bindingFn? p.fnProtos ty = none) :
    vcFn p cfg (SpecEnv.empty p cfg ext) pslTU_fn_psl_free (annotateCStmt {} pslTU_fn_psl_free.body)
      (fun _ _ args => args = [.null] ∨ args = [.ptr b 0])
      (fun m os _ rv m' os' => rv = .void ∧ (∀ id, m'.blocks id = m.blocks id) ∧ os' = os) := by
  intro m os args _ _ hp
  rcases hp with rfl | rfl <;>
    dsimp only [pslTU_fn_psl_free, annotateCStmt, annotateCStmtAux, annotateCStmtListAux,
      fnEntryState, fnEntryPost, List.length_cons, List.length_nil, List.take_succ_cons,
      List.take_zero, List.zip, List.zipWith, List.reverse, List.reverseAux, List.map]
  all_goals vc_unfold
  all_goals vc_unfold
  all_goals vc_unfold
  all_goals simp [bound, addressOf, objectType, SymState.exitBlock, SymState.exitFn]
  vc_unfold
  simp

/-- Every actual C execution of the static-handle (or null) destructor returns
without releasing any previously allocated block. -/
theorem free_static_call {p : Prog} {cfg : PointerConfig} {ext : ExtHandler} {b : BlockId} {ty : CTy}
    (found : p.fns "psl_free" = some pslTU_fn_psl_free)
    (signature : p.fnProtos "psl_free" = some (pslTU_fn_psl_free.retTy,
      pslTU_fn_psl_free.params.map (·.ty), false))
    (bound : (p.fnStatics "psl_free" ++ p.globalEnv).lookup "builtin_psl" = some (b, ty))
    (objectType : bindingFn? p.fnProtos ty = none)
    {env : Env} {m : Mem} {os : OSState} {s : RunState} {args : List Val}
    (handle : args = [.null] ∨ args = [.ptr b 0])
    (enter : callState p env m os "psl_free" args = some s) :
    WPTerm p cfg ext (fun rv m' os' => rv = .void ∧ (∀ id, m'.blocks id = m.blocks id) ∧ os' = os) s := by
  apply WPTerm.callState_of_vcFn (fn := pslTU_fn_psl_free) found signature rfl
    (erase_annotateCStmt {} _) _ _ _ (free_static_vcFn bound objectType) _ _ handle enter
  · intro param member
    simp only [pslTU_fn_psl_free, List.mem_cons, List.not_mem_nil, or_false] at member
    subst param
    rfl
  · exact Or.inl ⟨rfl, fun _ _ _ _ _ _ post => post.1⟩
  · intro _ _ _ _ _ _ _ _ equal post
    exact ⟨post.1, fun id => (equal id).trans (post.2.1 id), post.2.2⟩
  · rcases handle with rfl | rfl <;> rfl
  · rcases handle with rfl | rfl <;> intro pv member <;>
      simp [pslTU_fn_psl_free] at member <;> subst pv <;> simp [ValScalarTyped, CTy.unqual]


/-- In the initialized archive every interleaving of the getter returns the one
built-in address. Passing that same address to the destructor preserves every
previously allocated block and the caller's OS state. -/
theorem initialized_builtin_lifecycle {gb sb lb : Nat → UInt64} {eb : UInt64}
    {p : Prog} {env : Env} {m₀ : Mem} {os₀ : OSState} (cfg : PointerConfig) (ext : ExtHandler)
    (init : initProg Libpsl.allFiles gb sb lb eb = some (p, env, m₀, os₀)) :
    ∃ b : BlockId,
      (∀ {ι : Type} [DecidableEq ι] (i : ι) (start finish : ThreadPool ι) (os : OSState),
        callState p env start.memory os "psl_builtin" [] = some ((start.threads i).resume start.memory) →
        Star (ThreadPool.Step p cfg ext) start finish →
        finish.threads i ≠ .ub ∧ ∀ ret os', finish.threads i = .returned ret os' → ret = .ptr b 0) ∧
      (∀ (m : Mem) (os : OSState) (s : RunState),
        callState p env m os "psl_free" [.ptr b 0] = some s →
        WPTerm p cfg ext (fun rv m' os' =>
          rv = .void ∧ (∀ id, m'.blocks id = m.blocks id) ∧ os' = os) s) := by
  obtain ⟨b, _, getter, destructor⟩ := initBuiltin_free_same_binding init
  obtain ⟨found, signature⟩ := initBuiltin_definition_and_prototype init
  refine ⟨b, ?_, ?_⟩
  · intro ι _ i start finish os entry run
    have result := builtin_scheduled (i := i) found signature getter (initialized_bindingFn_none init _) entry run
    exact ⟨result.1, result.2.1⟩
  · intro m os s entry
    have linked := VCGen.Call.initProg_progOfTUs init
    apply free_static_call (bound := destructor) (objectType := initialized_bindingFn_none init _) (handle := Or.inr rfl) (enter := entry)
    · rw [linked.2.1, progOfTUs, allFiles_noFunctionAliases]
      rfl
    · rw [linked.2.2.1, progOfTUs, allFiles_noFunctionAliases]
      rfl

end Libpsl.Proof
