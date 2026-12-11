import Logic.Adequacy
import Logic.WP.Call

/-!
# From proved functions to `Spec.ContractSafety` (`Logic.Contract`)

The function-level statement of the logic is `fnHolds prog ext fn S`: the body of `fn` satisfies
the specification `S` in every return context. This file connects it to the trusted statement:

* `entrySpec` — the specification a contract's entry point is proved against: the stack budget,
  the initialised globals and the `requires` clause, for a postcondition `R` over heaplets;
* `EnsuresOf` — what `R` must give: the `ensures` clause in every memory in which the heaplet
  holds. The clause is read in the final memory, so it may speak about that memory;
* `contractCallSafe_of_fnHolds` — `Spec.ContractCallSafe` from a proved entry point;
* `ContractProved`, `contractSafety_of_proved` — the same for every contract of a linked program.
-/

namespace Logic

open Iris Iris.ProgramLogic Iris.BI Core Semantics Logic.Soundness
open Logic.Interface (AbsVal AbsEnv)

local stepindex Nat

/-- The postcondition `h` of a call with arguments `args` and result `rv` gives the `ensures`
clause of `c`: in every memory in which `h` holds, for all values that abstract to `args` and
`rv`. -/
def EnsuresOf (c : FnContract) (args : List AbsVal) (rv : AbsVal) (h : Heaplet) : Prop :=
  ∀ (g : GlobalAddrEnv) (m : Mem) (F : Heaplet) (sargs : List Val) (srv : Val),
    sargs.mapM toAbsVal = some args → toAbsVal srv = some rv → Heaplet.compat h F →
    Heaplet.Holds g m (Heaplet.op h F) → interpSpecProp m sargs (some srv) c.post

/-- An `ensures` clause that does not read memory follows from its abstract reading. -/
theorem ensuresOf_pure {c : FnContract} {args : List AbsVal} {rv : AbsVal} {h : Heaplet}
    (hp : c99SpecPred args (some rv) c.post h) : EnsuresOf c args rv h :=
  fun _ _ _ _ _ hargs hret _ _ => c99SpecPred_to_post hargs hret c.post h hp

/-- The result `v` of a run of the entry point: a returned value abstracts to a value for which
`R` holds. Nothing is claimed of a run ended by `exit`. -/
def EntryPost (R : AbsVal → Heaplet → Prop) : CVal → Heaplet → Prop
  | .ret rv, h => ∃ av, toAbsVal rv = some av ∧ R av h
  | .exit _, _ => True

noncomputable section

variable {prog : Program} {ext : ExtFn}

/-- The specification the entry point of contract `c` is proved against: `fuel` frames of stack,
the initialised globals, the zero-initialised thread-local `errno`, and the `requires` clause,
for the postcondition `R`. -/
def entrySpec {hlc : HasLC} {GF : BundledGFunctors} [CGS hlc GF] (prog : Program)
    (c : FnContract) (fuel : Nat) (R : List AbsVal → AbsVal → Heaplet → Prop) : FnSpec GF where
  pre args := iprop(stackFuel fuel ∗ lift (c99InitialGlobals prog) ∗
    errnoPt prog.tags 0 ∗ lift (c99SpecPred args none c.pre))
  post args rv := lift (R args rv)

/-- The weakest precondition of the entry frame, from the specification of the function. -/
private theorem wp_entry {hlc : HasLC} {GF : BundledGFunctors} [CGS hlc GF] {fn : FnDef}
    {S : FnSpec GF} {args : List AbsVal} {fr : Frame} {R : AbsVal → Heaplet → Prop}
    (hfr : fr = mkFrame fr fr.locals {} (Eval.localTyEnvOfList (fnTys fn)) [])
    (hrest : fr.rest = []) (hsym : fr.fnSym = fn.sym) (hrty : fr.retTy = fn.retTy)
    (hnotaken : fn.locals.all (fun d => !d.isAddressTaken) = true)
    (hargs : ArgsOk fn args) (hag : EnvAgree (entryEnv fn args) fr.locals)
    (hpost : ∀ rv, S.post args rv ⊢ lift (R rv)) :
    iprop(fnHolds prog ext fn S ∗ S.pre args ∗ frameTok ∗ ownFrag Heaplet.empty)
    ⊢ WP (CExpr.run fn.body [fr] : CExpr prog ext) {{ v, lift (EntryPost R v) }} := by
  unfold fnHolds wpA wpC
  iintro ⟨#Hfn, Hpre, Htok, Hemp⟩
  icases ownFrag_empty Heaplet.empty $$ Hemp with ⟨Hemp1, Hemp⟩
  have hfr' : fr = { mkFrame fr fr.locals {} (Eval.localTyEnvOfList (fnTys fn)) [] with
      rest := [] ++ [] } := by
    rw [← hfr]; cases fr; cases hrest; rfl
  rw [hfr']
  have hlen0 : ([] : List BlockId).length = (fn.locals.filter (·.isAddressTaken)).length := by
    rw [filter_taken_of_none hnotaken]; rfl
  have hupd : updateAddrs prog.tags fn.locals [] (entryEnv fn args) = entryEnv fn args :=
    updateAddrs_none_taken hnotaken
  iapply Hfn $$ %args %fr %([]) %(⟨hsym, hrty, hargs, hlen0⟩) Hpre [Hemp1] %fr.locals %({})
    %(Eval.localTyEnvOfList (fnTys fn)) %([])
    %(⟨localTyEnvOfList_getElem? _, by rwa [hupd], by rw [hupd]; exact addrEnvAgree_ofFn _ {},
      fun _ hb => (List.not_mem_nil hb).elim⟩)
    %([]) %(fun v => lift (EntryPost R v))
  · unfold lift
    iexists Heaplet.empty; iframe; ipureintro
    rw [stackLocalsHeap_none_taken hnotaken]
  iintro %t %fr' Hpost
  unfold fnPost
  icases Hpost with ⟨%av, %Sb, %hsub, Hpost⟩
  iapply wp_step_pop (RetVal prog fr t fr' av) (stackOwned Sb)
    (fun e' _ => ∃ rv, e' = .ret rv ∧ toAbsVal rv = some av)
    (by
      intro o σ h F hφ hP hop hpos
      obtain ⟨rv, hto, hstepEq⟩ := stepStmt_ret_top (ext := ext) hφ
      obtain ⟨h1, hc1, hh1, hsd1, hro1⟩ :=
        holds_freeStack fr'.stackBlks Sb σ.m h hP hop.1 hop.2.1 (fun b hb => .inl (hsub b hb))
      have hpop := Heaplet.holds_popFrame hh1 (by rw [hsd1]; exact hpos)
      have hcc := compat_assoc_rev hc1 (compat_ofStackFuel_left 1 _)
      refine ⟨_, ⟨σ.g, (σ.m.freeStack fr'.stackBlks).popFrame, σ.os⟩,
        Heaplet.op (Heaplet.ofStackFuel 1) h1, ?_,
        ⟨hcc.2, ?_, hop.2.2.1,
          (fun bs hbs => let ⟨b', hro⟩ := hop.2.2.2.1 bs hbs; ⟨b', hro1 b' bs hro⟩),
          hop.2.2.2.2⟩,
        ?_, rv, rfl, hto⟩
      · rw [hstepEq o]; rfl
      · rw [Heaplet.op_assoc _ _ _ hcc.1 hcc.2]; exact hpop
      · show σ.m.stackDepth ≤ (σ.m.freeStack fr'.stackBlks).stackDepth - 1 + 1
        rw [hsd1]; omega)
  isplit
  · icases Hpost with ⟨H, -⟩
    iexact H
  · icases Hpost with ⟨-, ⟨Hstk, HR⟩⟩
    isplitl [Hstk Htok Hemp]
    · isplitr [Htok]
      · unfold stackRes lift
        icases Hstk with (%hnil | ⟨%hS, %hSo, Hf⟩)
        · iexists Heaplet.empty; iframe; ipureintro; subst hnil; rfl
        · iexists hS; iframe; ipureintro; exact hSo
      · iexact Htok
    iintro !> %e' %h' %hp _
    obtain ⟨rv, rfl, hto⟩ := hp
    iapply wp_value (e := (CExpr.ret rv : CExpr prog ext)) (v := CVal.ret rv) ⟨rfl⟩
    iapply lift_mono (Q := EntryPost R (.ret rv)) (fun h hR => ⟨av, hto, hR⟩)
    iapply hpost $$ HR

/-- **A proved entry point satisfies its contract.** `fn` is the function of contract `c`; its
specification `entrySpec prog c fuel R` is proved in the logic, and `R` gives the `ensures`
clause. Then every call of `fn` from a fresh process image with `fuel + 1` frames of stack is
free of undefined behaviour and returns only in states that satisfy `ensures`. -/
theorem contractCallSafe_of_fnHolds {fn : FnDef} {c : FnContract} (fuel : Nat)
    (R : List AbsVal → AbsVal → Heaplet → Prop)
    (hfind : prog.findFn? c.fnSym = some fn)
    (hnotaken : fn.locals.all (fun d => !d.isAddressTaken) = true)
    (hptys : fn.params.map (·.2) = c.paramTys)
    (hscalar : c.paramTys.all Interface.PureEval.hasAbsVal = true)
    (hens : ∀ args rv h, R args rv h → EnsuresOf c args rv h)
    (Hfn : ∀ [CGS HasLC.hasLC cFunctors],
      ⊢ fnHolds (GF := cFunctors) prog ext fn (entrySpec prog c fuel R))
    (globals : GlobalAddrEnv) :
    Spec.ContractCallSafe prog ext globals c (fuel + 1) := by
  refine ⟨fn, hfind, fun m os args hsig hstack hstat hglob herrno hlen hty hpre => ?_⟩
  obtain ⟨aargs, hmapArgs, hlenA, hcastA⟩ := valHasCTy_list_toAbsVal hlen hscalar hty
  have hpush : m.pushFrame = some { m with stackDepth := m.stackDepth + 1 } := by
    simp only [Mem.pushFrame]
    have hlt : m.stackDepth < m.maxStackDepth := by omega
    simp [hlt]
  have hplen : fn.params.length = c.paramTys.length := by
    have := congrArg List.length hptys
    simpa using this
  have hfnLen : args.length = fn.params.length := by omega
  let m1 : Mem := { m with stackDepth := m.stackDepth + 1 }
  let fr : Frame := {
    fnSym := fn.sym
    retTy := fn.retTy
    localTys := Eval.localTyEnvOfList (fnTys fn)
    locals := Eval.localEnvOfList ((fn.params.map (·.1)).zip args)
    addrLocals := {}
    stackBlks := []
    retDst? := none
    rest := [] }
  refine ⟨.running fn.body [fr] globals m1 os, ?_, ?_⟩
  · simp [entryState, hpush, hfnLen, allocStackLocals_none_taken hnotaken, guard, Option.bind,
      Pure.pure, fnTys, m1, fr]
  have hglob1 : Eval.GlobalInitOk prog globals m1 := globalInitOk_stackDepth hglob
  have herrno1 : Eval.ErrnoInitOk globals m1 os := herrno
  obtain ⟨hGlobs, hErrno, hRo, hGProp, hEProp, hRoHeld, hcGE, hcGES, hcF, hcH0Ro, hholdsAll⟩ :=
    c99InitialGlobals_withRo_errno_of_initOk (prog := prog) (globals := globals) (m := m1)
      (os := os) (fuel := fuel) (by simp only [m1]; omega) hglob1 herrno1
  have hspec : c99SpecPred aargs none c.pre (Heaplet.ofStackSnapshot m1) :=
    c99SpecPred_of_entry (m := m) hmapArgs c.pre hpre
  have htake : aargs.take fn.params.length = aargs := List.take_of_length_le (by omega)
  have hargsOk : ArgsOk fn aargs := by
    refine ⟨by split <;> omega, fun t v hmem => ?_⟩
    rw [htake, hptys] at hmem
    exact hcastA t v hmem
  have hag : EnvAgree (entryEnv fn aargs) fr.locals := by
    have h := envAgree_zip (names := fn.params.map (·.1)) (by simp; omega)
      (mapM_toAbsVal_take fn.params.length hmapArgs)
    rw [List.take_of_length_le (l := args) (by omega)] at h
    exact h
  have had := c_adequacy (GF := cFunctors) (prog := prog) (ext := ext)
    (.run fn.body [fr]) ⟨globals, m1, os⟩ (EntryPost (R aargs)) _ hRo hcH0Ro hholdsAll hRoHeld hsig
    (Nat.succ_pos _) hstat
    (by
      intro inst heb
      iintro ⟨Hf, Htok⟩
      icases ownFrag_empty $$ Hf with ⟨Hemp, Hf⟩
      icases (ownFrag_op hcF).mp $$ Hf with ⟨Hfuel, Hf⟩
      icases (ownFrag_op hcGES).mp $$ Hf with ⟨Hge, Hs⟩
      icases (ownFrag_op hcGE).mp $$ Hge with ⟨Hg, He⟩
      iapply wp_entry (S := entrySpec prog c fuel R) (args := aargs) rfl rfl rfl rfl hnotaken
        hargsOk hag (fun _ => .rfl)
      isplitr
      · iapply Hfn
      isplitr [Htok Hemp]
      · unfold entrySpec stackFuel errnoPt lift
        isplitl [Hfuel]
        · iexists _; iframe; ipureintro; rfl
        isplitl [Hg]
        · iexists _; iframe; ipureintro; exact hGProp
        isplitl [He]
        · iexists _; iframe; ipureintro; rwa [heb]
        · iexists _; iframe; ipureintro; exact hspec
      · iframe)
  obtain ⟨hsafe, hpost⟩ := safe_of_adequate had
  refine ⟨hsafe, fun rv m' os' hstar => ?_⟩
  obtain ⟨g', h, F, hop, av, hto, hR⟩ := hpost rv m' os' hstar
  exact hens aargs av h hR g' m' F args rv hmapArgs hto hop.1 hop.2.1

end

/-- Contract `c` of `prog` is proved with `fuel + 1` frames of stack: the premises of
`contractCallSafe_of_fnHolds` for some function and postcondition. -/
structure ContractProved (prog : Program) (ext : ExtFn) (c : FnContract) (fuel : Nat) : Prop where
  /-- The premises, for a function `fn` and a postcondition `R`. -/
  proved : ∃ (fn : FnDef) (R : List AbsVal → AbsVal → Heaplet → Prop),
    prog.findFn? c.fnSym = some fn ∧
    fn.locals.all (fun d => !d.isAddressTaken) = true ∧
    fn.params.map (·.2) = c.paramTys ∧
    c.paramTys.all Interface.PureEval.hasAbsVal = true ∧
    (∀ args rv h, R args rv h → EnsuresOf c args rv h) ∧
    ∀ [CGS HasLC.hasLC cFunctors],
      ⊢ fnHolds (GF := cFunctors) prog ext fn (entrySpec prog c fuel R)

/-- **Assembly.** A linked program each of whose public contracts is proved satisfies
`Spec.ContractSafety`, the statement over `Semantics.step` with the external model `ext`. -/
theorem contractSafety_of_proved (tus : List TranslationUnit) (contracts : List FnContract)
    (ext : ExtFn) {fuel : Nat}
    (h : ∀ c ∈ contracts, ContractProved (linkTUs tus) ext c fuel) :
    Spec.ContractSafety tus contracts ext (fuel + 1) := by
  intro globals c hc
  obtain ⟨fn, R, hfind, hnotaken, hptys, hscalar, hens, Hfn⟩ := (h c hc).proved
  exact contractCallSafe_of_fnHolds fuel R hfind hnotaken hptys hscalar hens Hfn globals

end Logic
