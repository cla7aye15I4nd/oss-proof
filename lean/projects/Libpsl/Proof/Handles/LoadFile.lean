import Libpsl
import Libpsl.Proof.InitBuiltin
import Libpsl.Proof.External.Stdio
import VCGen.Call
import SepLogic

namespace Libpsl.Proof

open C99 Machine C99.Sem C99.Proof C99.Spec C99.Logic Libpsl.Psl
open scoped SepLogic.Stepper

private theorem cstring_from_stack_extension {mClean m : Mem} {bs : List BlockId}
    {p : Val} (hcs : CString mClean p)
    (habs : ∀ b, b ∈ bs → mClean.blocks b = none)
    (hagree : ∀ b, b ∉ bs → m.blocks b = mClean.blocks b) : CString m p := by
  rcases hcs with ⟨b, off, len, rfl, hstr⟩
  have hlive : ∃ blk, mClean.blocks b = some blk := by
    unfold Mem.strlenAt at hstr
    cases hb : mClean.blocks b with
    | none => simp [hb] at hstr
    | some blk => exact ⟨blk, rfl⟩
  have hnot : b ∉ bs := by
    intro hb
    rw [habs b hb] at hlive
    rcases hlive with ⟨blk, hblk⟩
    cases hblk
  refine ⟨b, off, len, rfl, ?_⟩
  unfold Mem.strlenAt at hstr ⊢
  rw [hagree b hnot]
  exact hstr

/-- Exact child-call precondition from the public `psl_load_fp` source contract,
written at the ABI argument list used by `psl_load_file`. -/
def loadFpIntermediatePre (view : Libpsl.Contract.ApiView) (m : Mem)
    (args : List Val) : Prop :=
  args = [.null] ∨ ∃ b, args = [.ptr b 0] ∧ view.openStreams m b

/-- Environmental fact for one file-specific execution scenario. It means that
this particular `fopen` path fails in every state reached by the call. It is
not added to the public API precondition or the general stdio contract. -/
def FopenFailsFor (ext : ExtHandler) (path : Val) : Prop :=
  ∀ mode m os rv m' os',
    ext "fopen" [path, mode] m os (.ok rv m' os') → rv = .null

def FopenErrorCellGlobal (m : Mem) (os : OSState) : Prop :=
  ∃ blk, m.blocks os.errnoBlk = some blk ∧ blk.kind = .global ∧ blk.perm = .rw

def FopenFailureCallPre (streamValid : Libpsl.External.Stdio.OpenStream)
    (path : Val) (m : Mem) (os : OSState) (args : List Val) : Prop :=
  ∃ mode, args = [path, mode] ∧
    Libpsl.External.Stdio.ValidCall streamValid "fopen" args m ∧
    FopenErrorCellGlobal m os

def FopenFailureCallPost (os : OSState) (m : Mem) (rv : Val)
    (m' : Mem) (os' : OSState) : Prop :=
  rv = .null ∧ os' = os ∧ m.nextBlock ≤ m'.nextBlock ∧
    ∀ b, b ≠ os.errnoBlk → m'.blocks b = m.blocks b

/-- The modular WPTerm contract for a failed open of one selected path. The
external failure premise is scenario-specific; it does not narrow the public
`RuntimeContracts`. The child loader is therefore absent from this path. -/
def fopenFailureCallSpec {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler}
    {streamValid : Libpsl.External.Stdio.OpenStream}
    (hc : Libpsl.External.Stdio.StdioContracts ext streamValid)
    (path : Val) (hfail : FopenFailsFor ext path)
    (hnfn : prog.fns "fopen" = none) : VCGen.CallSpec prog cfg ext := by
  let pre : Mem → OSState → List Val → Prop :=
    FopenFailureCallPre streamValid path
  let post : Mem → OSState → List Val → Val → Mem → OSState → Prop :=
    fun m os _ rv m' os' => FopenFailureCallPost os m rv m' os'
  refine {
    sym := "fopen"
    paramTys := [.ptr (.const_ (.int .i8)), .ptr (.const_ (.int .i8))]
    retTy := .ptr (.typedef "FILE" (.structTy "_IO_FILE"))
    variadic := false
    pre := pre
    post := post
    pre_mono := ?_
    post_stack := ?_
    post_drop := ?_
    sound := ?_
    sound_safe := ?_ }
  · intro mClean m os args bs hnext habs hagree hlt hstack hpre
    rcases hpre with ⟨mode, rfl, hvalid, herrno⟩
    simp only [Libpsl.External.Stdio.ValidCall] at hvalid
    rcases hvalid with ⟨hpath, hmode⟩
    have errnoNotStack : os.errnoBlk ∉ bs := by
      intro hb
      obtain ⟨blk, he, _, _⟩ := herrno
      rw [habs _ hb] at he
      cases he
    have herrorBlock : m.blocks os.errnoBlk = mClean.blocks os.errnoBlk :=
      hagree os.errnoBlk errnoNotStack
    refine ⟨mode, rfl, ?_, ?_⟩
    · simp only [Libpsl.External.Stdio.ValidCall]
      exact ⟨cstring_from_stack_extension hpath habs hagree,
        cstring_from_stack_extension hmode habs hagree⟩
    · obtain ⟨blk, hb, hk, hp⟩ := herrno
      exact ⟨blk, herrorBlock ▸ hb, hk, hp⟩
  · intro mClean m m' os os' args rv bs hle habs hagree hlt hstack hpre hpost
    rcases hpre with ⟨mode, rfl, _, herrno⟩
    rcases hpost with ⟨rfl, rfl, hnext, hframe⟩
    have errnoNotStack : os'.errnoBlk ∉ bs := by
      intro hb
      obtain ⟨blk, he, _, _⟩ := herrno
      rw [habs _ hb] at he
      cases he
    refine ⟨by omega, ?_, ?_⟩
    · intro b hb blk hblk hk
      have hne : b ≠ os'.errnoBlk := by
        intro hbe
        subst b
        exact errnoNotStack hb
      rw [hframe b hne, hblk]
    · intro b blk hblk hk
      have hne : b ≠ os'.errnoBlk := by
        intro hbe
        subst b
        by_cases hb : os'.errnoBlk ∈ bs
        · exact errnoNotStack hb
        · obtain ⟨eblk, he, hkerr, _⟩ := herrno
          have hsame := hagree os'.errnoBlk hb
          rw [hsame] at hblk
          rw [he] at hblk
          injection hblk with hblkeq
          subst blk
          rw [hkerr] at hk
          cases hk
      exact ⟨blk, by rw [hframe b hne]; exact hblk, hk⟩
  · intro mClean m mAfter os os' args rv bs hle habs hagree hlt hstack hpre hpost
    rcases hpre with ⟨mode, rfl, _, herrno⟩
    rcases hpost with ⟨rfl, rfl, hnext, hframe⟩
    have errnoNotStack : os'.errnoBlk ∉ bs := by
      intro hb
      obtain ⟨blk, he, _, _⟩ := herrno
      rw [habs _ hb] at he
      cases he
    refine ⟨rfl, rfl, ?_, ?_⟩
    · rw [VCGen.dropBlks_nextBlock]
      exact Nat.le_trans hle hnext
    · intro b hne
      by_cases hb : b ∈ bs
      · rw [VCGen.dropBlks_blocks_mem _ _ hb, habs b hb]
      · rw [VCGen.dropBlks_blocks_not_mem _ _ hb, hframe b ?_]
        · exact hagree b hb
        · exact hne
  · intro s fnTy ptys argVals coerced fs ctx env blks m os k Q hd hsig hparam hco hpre hk
    rcases hpre with ⟨mode, hargs, hvalid, _⟩
    have hex : ∃ rv m' os', ext "fopen" coerced m os (.ok rv m' os') := by
      subst coerced
      rcases hvalid with ⟨hp, hm⟩
      exact ⟨.null, m, os, Libpsl.External.Stdio.fopen_failure_allowed hc hp hm⟩
    have hnoub : ¬ ext "fopen" coerced m os .ub :=
      Libpsl.External.Stdio.fopen_noUB hc hvalid
    have hco' : Sem.coerceCallArgs m ptys false argVals = some coerced := by
      rw [VCGen.Refines.coerceCallArgs_of_map_unqual hparam]
      exact hco
    apply WPTerm.of_call_ext hd hnfn hsig hco' hex hnoub
    intro rv m' os' hout
    have hret := hfail mode m os rv m' os' (by simpa [hargs] using hout)
    have hstep := (hc.fopen _ _ _ _).mp hout
    have heffect := Libpsl.External.Stdio.fopen_null_step_effect hstep hret rfl hargs
    obtain ⟨hnext, hframe⟩ := Libpsl.External.Stdio.errnoEffect_frame heffect.2
    apply hk rv m' os'
    exact ⟨hret, heffect.1, Nat.le_of_eq hnext.symm, hframe⟩
  · intro s fnTy ptys argVals coerced fs ctx env blks m os k Q R hd hsig hparam hco hpre hk
    rcases hpre with ⟨mode, hargs, hvalid, _⟩
    have hnoub : ¬ ext "fopen" coerced m os .ub :=
      Libpsl.External.Stdio.fopen_noUB hc hvalid
    have hco' : Sem.coerceCallArgs m ptys false argVals = some coerced := by
      rw [VCGen.Refines.coerceCallArgs_of_map_unqual hparam]
      exact hco
    apply VCGen.SafeUntil.of_call_ext hd hnfn hsig hco' hnoub
    intro rv m' os' hout
    have hret := hfail mode m os rv m' os' (by simpa [hargs] using hout)
    have hstep := (hc.fopen _ _ _ _).mp hout
    have heffect := Libpsl.External.Stdio.fopen_null_step_effect hstep hret rfl hargs
    obtain ⟨hnext, hframe⟩ := Libpsl.External.Stdio.errnoEffect_frame heffect.2
    apply hk rv m' os'
    exact ⟨hret, heffect.1, Nat.le_of_eq hnext.symm, hframe⟩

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
  · rw [linked.2.1, progOfTUs, allFiles_noFunctionAliases]
    rfl
  · rw [linked.2.2.1, progOfTUs, allFiles_noFunctionAliases]
    rfl

/-- The real initialized linked program has no C definition, file-static, or
global binding for the external `fopen` symbol, while its prototype is the
fixed `FILE *fopen(const char *, const char *)` ABI declaration. -/
theorem initialized_fopen_lookup_facts {gb sb lb : Nat → UInt64} {eb : UInt64}
    {p : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState}
    (init : initProg Libpsl.allFiles gb sb lb eb = some (p, gEnv, m0, os0)) :
    p.fns "fopen" = none ∧
    List.lookup "fopen" (p.fnStatics "psl_load_file" ++ p.globalEnv) = none ∧
    p.fnProtos "fopen" = some (.ptr (.typedef "FILE" (.structTy "_IO_FILE")),
      [.ptr (.const_ (.int .i8)), .ptr (.const_ (.int .i8))], false) := by
  have linked := VCGen.Call.initProg_progOfTUs init
  have hstatic := initialized_static_env_empty (name := "psl_load_file") init
  have hglobal : gEnv.lookup "fopen" = none :=
    C99.Proof.initProg_global_lookup_none_of_not_mem
      (tus := Libpsl.allFiles) (name := "fopen") (by decide) (by decide) init
  refine ⟨?_, ?_, ?_⟩
  · rw [linked.2.1, progOfTUs, allFiles_noFunctionAliases]
    decide
  · rw [hstatic, linked.2.2.2]
    exact hglobal
  · rw [linked.2.2.1, progOfTUs, allFiles_noFunctionAliases]
    simp [progOfScopedTUs, Libpsl.allFiles, Libpsl.Psl.libcABI, C99.Sem.stdLibcProtos, List.lookup]

end Libpsl.Proof
