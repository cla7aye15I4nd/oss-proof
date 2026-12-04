import Libpsl
import Libpsl.Proof.InitBuiltin
import VCGen.Call
import SepLogic

namespace Libpsl.Proof

open C99 Machine C99.Sem C99.Proof C99.Logic Libpsl.Psl
open scoped SepLogic.Stepper

private def nullStreamSpec : FnSpec where
  paramTys := pslTU_fn_psl_load_fp.params.map (·.ty)
  retTy := pslTU_fn_psl_load_fp.retTy
  pre := fun _ args => hpure (args = [.null])
  post := fun _ _ rv => hpure (rv = .null)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 500000 in
/-- The source returns a null handle before the first file or allocation call.
Its automatic objects are allocated and unwound normally. -/
theorem load_fp_null_body {p : Prog} {cfg : PointerConfig} {ext : ExtHandler} {G : PMem} {n : Nat} :
    BodyValid p cfg ext G n "psl_load_fp" pslTU_fn_psl_load_fp nullStreamSpec := by
  c_intro
  change args = [.null] ∧ h = PMem.empty at hpre
  obtain ⟨rfl, rfl⟩ := hpre
  refine body_enter (atoms0 := []) (S := nullStreamSpec) rfl rfl ⟨⟨.ptr, rfl⟩, trivial⟩ hco hH rfl ?_
  intro m₁ hS
  simp only [pslTU_fn_psl_load_fp] at hS ⊢
  simp [paramSlotsC] at hS
  simp [paramEnv]
  c_logic_steps
  all_goals c_exit (fun h' howned => by
    exact ⟨rfl, by simpa [sepList, emp, removeAt] using howned⟩)

/-- Entering the published C ABI with a null FILE pointer is safe in every
caller memory. The proof uses the body above with the entire entry heap framed. -/
theorem load_fp_null_call {p : Prog} {cfg : PointerConfig} {ext : ExtHandler}
    {env : Env} {m : Mem} {os : OSState} {s : RunState}
    (found : p.fns "psl_load_fp" = some pslTU_fn_psl_load_fp)
    (signature : p.fnProtos "psl_load_fp" = some (pslTU_fn_psl_load_fp.retTy,
      pslTU_fn_psl_load_fp.params.map (·.ty), false))
    (enter : C99.Spec.callState p env m os "psl_load_fp" [.null] = some s) :
    Safe p cfg ext s := by
  let imports := [("psl_load_fp", nullStreamSpec)]
  have valid (n : Nat) : TableValid p cfg ext PMem.empty (SpecTable.ofList imports) n :=
    TableValid.ofImports (imports := imports)
      ⟨FnValid.ofBody found ⟨rfl, rfl, rfl⟩ (fun _ => load_fp_null_body) n, trivial⟩
  simp only [C99.Spec.callState, signature, List.reverse_cons,
    List.reverse_nil] at enter
  cases enter
  apply entry_safe valid (f := "psl_load_fp") (S := nullStreamSpec) (g := ())
    (args := [.null]) (h := PMem.empty) (F := m.blocks) (by rfl)
  · rfl
  · rfl
  · rfl
  · exact ⟨rfl, rfl⟩
  · trivial
  · exact ⟨PMem.disj_empty_left _, fun _ _ hb => hb.elim (fun h => by cases h) id⟩
  · exact PMem.sub_empty _
  · intro rv _ _ post
    rcases post with ⟨rfl, _⟩
    exact Or.inr ⟨.null, rfl⟩

/-- The initialized archive supplies the loader body and signature used at entry. -/
theorem initialized_load_fp_null_safe {gb sb lb : Nat → UInt64} {eb : UInt64}
    {p : Prog} {env : Env} {m₀ m : Mem} {os₀ os : OSState} {s : RunState}
    {cfg : PointerConfig} {ext : ExtHandler}
    (init : initProg Libpsl.allFiles gb sb lb eb = some (p, env, m₀, os₀))
    (enter : C99.Spec.callState p env m os "psl_load_fp" [.null] = some s) :
    Safe p cfg ext s := by
  have linked := VCGen.Call.initProg_progOfTUs init
  apply load_fp_null_call (enter := enter)
  · rw [linked.2.1, C99.Sem.progOfTUs, Libpsl.Proof.allFiles_noFunctionAliases]
    rfl
  · rw [linked.2.2.1, C99.Sem.progOfTUs, Libpsl.Proof.allFiles_noFunctionAliases]
    rfl

end Libpsl.Proof
