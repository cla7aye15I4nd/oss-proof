import Libpsl.Proof.InitBuiltin
import Libpsl.Safety
import VCGen.AutoCore

namespace Libpsl.Proof

open C99 Machine C99.Sem C99.Proof C99.Spec VCGen VCGen.Call Libpsl.Psl Libpsl.Spec

private theorem builtin_vc {p : Prog} {ext : ExtHandler} {b : BlockId} {ty : CTy}
    (bind : (p.fnStatics "psl_builtin" ++ p.globalEnv).lookup "builtin_psl" = some (b, ty))
    (objectType : bindingFn? p.fnProtos ty = none) :
    vcFn p strictPointerConfig (SpecEnv.empty p strictPointerConfig ext) pslTU_fn_psl_builtin
      (annotateCStmt {} pslTU_fn_psl_builtin.body) (fun _ _ args => args = [])
      (fun m os _ rv m' os' => rv = .ptr b 0 ∧ (∀ id, m'.blocks id = m.blocks id) ∧ os' = os) := by
  intro m os args _ _ h
  subst args
  dsimp only [pslTU_fn_psl_builtin, annotateCStmt, annotateCStmtAux, annotateCStmtListAux,
    fnEntryState, fnEntryPost, List.length_nil, List.take_zero, List.zip, List.zipWith,
    List.reverse, List.reverseAux, List.map]
  vc_unfold
  simp [bind, addressOf, objectType, SymState.exitFn]
  vc_unfold

/-- The initialized getter satisfies the contract declared on the exported C
function, including its return value, errno identity and complete caller frame. -/
theorem builtin_api_safe {gb sb lb : Nat → UInt64} {eb : UInt64}
    {p : Prog} {gEnv : Env} {m₀ : Mem} {os₀ : OSState} {isOpen} {view : Libpsl.Contract.ApiView}
    (init : initProg Libpsl.allFiles gb sb lb eb = some (p, gEnv, m₀, os₀))
    (viewBound : ApiViewBound p m₀ os₀ isOpen view) (ext : ExtHandler) (m : Mem) :
    ApiCallSafeAt p gEnv ext view m psl_builtin_contract := by
  obtain ⟨b, ty, _, bind, _, _, _, _, builtin, _, _⟩ := viewBound
  obtain ⟨found, sig⟩ := initBuiltin_definition_and_prototype init
  intro os args s errno _ typed enter
  have nil : args = [] := List.eq_nil_of_length_eq_zero typed.1
  subst args
  have call : WPTerm p strictPointerConfig ext (fun rv m' os' =>
      rv = .ptr b 0 ∧ (∀ id, m'.blocks id = m.blocks id) ∧ os' = os) s := by
    apply WPTerm.callState_of_vcFn (fn := pslTU_fn_psl_builtin) found sig rfl
      (erase_annotateCStmt {} _) _ _ _ (builtin_vc bind (initialized_bindingFn_none init _)) _ _ rfl enter
    · intro param member
      cases member
    · refine Or.inr ⟨rfl, ?_⟩
      intro _ _ _ rv _ _ post
      rw [post.1]
      exact Or.inr ⟨_, _, rfl⟩
    · intro _ _ _ _ _ _ _ _ equal post
      exact ⟨post.1, fun id => (equal id).trans (post.2.1 id), post.2.2⟩
    · rfl
    · intro _ member
      cases member
  refine ⟨call.safe, ?_⟩
  intro rv m' os' exec
  obtain ⟨rfl, same, rfl⟩ := call.post exec
  refine ⟨errno, ?_, ?_⟩
  · exact ⟨⟨b, rfl, (builtin b).mpr rfl⟩, rfl⟩
  · refine ⟨fun id _ _ => same id, ?_⟩
    intro id blk old new _
    rw [same, old] at new
    contradiction

end Libpsl.Proof
