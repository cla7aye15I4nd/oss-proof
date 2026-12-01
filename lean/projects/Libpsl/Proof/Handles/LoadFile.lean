import Libpsl
import Libpsl.Proof.External.Stdio
import VCGen.Call
import SepLogic

namespace Libpsl.Proof

open C99 Machine C99.Sem C99.Proof C99.Spec C99.Logic Libpsl.Psl
open scoped SepLogic.Stepper

/-- Exact child-call precondition from the public `psl_load_fp` source contract,
written at the ABI argument list used by `psl_load_file`. -/
def loadFpIntermediatePre (view : Libpsl.Contract.ApiView) (m : Mem)
    (args : List Val) : Prop :=
  args = [.null] ∨ ∃ b, args = [.ptr b 0] ∧ view.openStreams m b

/-- Successful `fopen` establishes the nonnull arm of the exact
`psl_load_fp` precondition at the resulting memory. The callee body proof is a
separate obligation and is not hidden in this bridge. -/
theorem fopen_handoff_to_load_fp {ext : ExtHandler} {streamValid : Libpsl.External.Stdio.OpenStream}
    (hc : Libpsl.External.Stdio.StdioContracts ext streamValid)
    (view : Libpsl.Contract.ApiView) (hview : view.openStreams = streamValid)
    {path mode : Val} {m m' : Mem} {os : OSState} {b : BlockId}
    (hout : ext "fopen" [path, mode] m os (.ok (.ptr b 0) m' os)) :
    loadFpIntermediatePre view m' [.ptr b 0] := by
  have hstream := Libpsl.External.Stdio.fopen_success_stream_valid hc view hview hout
  rcases hstream with ⟨b', hptr, hopen⟩
  have hb : b = b' := by injection hptr
  right
  subst b
  exact ⟨b', rfl, hopen⟩

private def nullFileSpec : FnSpec where
  paramTys := pslTU_fn_psl_load_file.params.map (·.ty)
  retTy := pslTU_fn_psl_load_file.retTy
  pre := fun _ args => hpure (args = [.null])
  post := fun _ _ rv => hpure (rv = .null)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 500000 in
theorem load_file_null_body {p : Prog} {cfg : PointerConfig} {ext : ExtHandler} {G : PMem} {n : Nat} :
    BodyValid p cfg ext G n "psl_load_file" pslTU_fn_psl_load_file nullFileSpec := by
  c_intro
  change args = [.null] ∧ h = PMem.empty at hpre
  obtain ⟨rfl, rfl⟩ := hpre
  refine body_enter (atoms0 := []) (S := nullFileSpec) rfl rfl ⟨⟨.ptr, rfl⟩, trivial⟩ hco hH rfl ?_
  intro m₁ hS
  simp only [pslTU_fn_psl_load_file] at hS ⊢
  simp [paramSlotsC] at hS
  simp [paramEnv]
  c_logic_steps
  all_goals c_exit (fun h' howned => by
    exact ⟨rfl, by simpa [sepList, emp, removeAt] using howned⟩)

end Libpsl.Proof

namespace Libpsl.Proof

open C99 Machine C99.Sem C99.Proof C99.Spec C99.Logic Libpsl.Psl

/-- A null filename takes the actual early-return branch of `psl_load_file`,
with no external call and no memory effect, for every caller frame. -/
theorem load_file_null_call {p : Prog} {cfg : PointerConfig} {ext : ExtHandler}
    {env : Env} {m : Mem} {os : OSState} {s : RunState}
    (found : p.fns "psl_load_file" = some pslTU_fn_psl_load_file)
    (signature : p.fnProtos "psl_load_file" = some (pslTU_fn_psl_load_file.retTy,
      pslTU_fn_psl_load_file.params.map (·.ty), false))
    (enter : C99.Spec.callState p env m os "psl_load_file" [.null] = some s) :
    Safe p cfg ext s := by
  let imports := [("psl_load_file", nullFileSpec)]
  have valid (n : Nat) : TableValid p cfg ext PMem.empty (SpecTable.ofList imports) n :=
    TableValid.ofImports (imports := imports)
      ⟨FnValid.ofBody found ⟨rfl, rfl, rfl⟩ (fun _ => load_file_null_body) n, trivial⟩
  simp only [C99.Spec.callState, signature, List.reverse_cons,
    List.reverse_nil] at enter
  cases enter
  apply entry_safe valid (f := "psl_load_file") (S := nullFileSpec) (g := ())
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

/-- The linked `allFiles` program's real `psl_load_file(NULL)` entry is safe
under any external handler. This is the complete null-filename path, including
parameter setup and function return. -/
theorem initialized_load_file_null_safe {gb sb lb : Nat → UInt64} {eb : UInt64}
    {p : Prog} {env : Env} {m₀ m : Mem} {os₀ os : OSState} {s : RunState}
    {cfg : PointerConfig} {ext : ExtHandler}
    (init : initProg Libpsl.allFiles gb sb lb eb = some (p, env, m₀, os₀))
    (enter : C99.Spec.callState p env m os "psl_load_file" [.null] = some s) :
    Safe p cfg ext s := by
  have linked := VCGen.Call.initProg_progOfTUs init
  apply load_file_null_call (enter := enter)
  · rw [linked.2.1]
    rfl
  · rw [linked.2.2.1]
    rfl

end Libpsl.Proof
