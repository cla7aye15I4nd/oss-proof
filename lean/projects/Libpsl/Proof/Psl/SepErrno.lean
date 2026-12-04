import Libpsl.Proof.Psl.SepBridge

/-!
# Errno-Pinned Restricted External Handler Adequacy (`Libpsl.Proof.Psl.SepErrno`)

Extends `SepLogic.Adequacy.restrictExt` to pin `os.errnoBlk = eBlk` on external calls:
when the initial call state has `os.errnoBlk = eBlk` and every allowed external symbol
preserves `os.errnoBlk`, any `TableValid` proof under `restrictExtErrno ext extSyms eBlk`
(where external specs may rely on `os.errnoBlk = eBlk` so `F eBlk = none` protects the
caller frame across `Libc.writeErrno`) lifts to full `ApiCallSafeAt` under `ext`.
-/

namespace Libpsl.Proof.Psl

open Machine C99 C99.Sem C99.Spec C99.Proof C99.Logic Libpsl.Spec

/-- External handler restricted to symbols in `extSyms` and pinned to `os.errnoBlk = eBlk`
on those symbols (`False` for other `os.errnoBlk`, making `FnValid` vacuous there; `.ub`
for symbols outside `extSyms`, ruling out calls to unlisted externals). -/
def restrictExtErrno (ext : ExtHandler) (extSyms : List String) (eBlk : BlockId) : ExtHandler :=
  fun f args m os out =>
    if f ∈ extSyms then
      os.errnoBlk = eBlk ∧ ext f args m os out
    else out = .ub

private def runStateOS? : RunState → Option OSState
  | .running _ _ _ _ os _ => some os
  | .returned _ _ os => some os
  | .ub => none

private def detStepOS : DetStep → Option OSState
  | .next s' => runStateOS? s'
  | .readUndefInt _ _ _ _ _ _ _ _ os _ => some os
  | .allocStr _ _ _ _ _ _ _ os _ => some os
  | .allocLocal _ _ _ _ _ _ os _ => some os
  | .callFn _ _ _ _ _ _ _ _ os _ => some os

private theorem stepDet_preserves_runStateOS {prog : Prog} {cfg : PointerConfig}
    {s : RunState} {d : DetStep} (hd : stepDet prog cfg s = some d) :
    detStepOS d = runStateOS? s := by
  cases s with
  | ub | returned _ _ _ => cases hd
  | running ctrl env blks m os k =>
    cases ctrl with
    | expr es ctx mods =>
      cases es with
      | eval w e fs =>
        cases w <;> cases e <;> unfold stepDet at hd <;> dsimp only at hd
        all_goals try (cases hd; rfl)
        all_goals (
          simp only [Option.map_eq_some_iff] at hd
          rcases hd with ⟨⟨_, _, _⟩, _, rfl⟩; rfl)
      | ret rv fs =>
        cases fs with
        | nil =>
          cases rv with
          | lval _ _ _ =>
            cases ctx <;> unfold stepDet at hd <;> dsimp only at hd <;>
              first
              | (cases hd; rfl)
              | (cases hd; dsimp only [detStepOS]; split <;> rfl)
              | cases hd
          | structVal bs _ =>
            cases ctx with
            | returnVal =>
              unfold stepDet at hd; dsimp only at hd
              cases hsu : k.topRetTy.unqual <;> simp only [hsu] at hd
              all_goals first
                | cases hd
                | (split at hd <;> cases hd <;> (dsimp only [detStepOS]; cases unwindReturn m blks k <;> rfl))
            | _ =>
              unfold stepDet at hd; dsimp only at hd
              first
              | (cases hd; rfl)
              | (cases hd; dsimp only [detStepOS]; split <;> rfl)
              | cases hd
          | rval v ty =>
            cases ctx <;> unfold stepDet at hd <;> dsimp only at hd
            · cases v <;> (cases hd; rfl)
            · cases hv : k.topRetTy.isVoid with
              | true =>
                simp only [hv, ↓reduceIte, Option.some.injEq] at hd; subst hd
                dsimp only [detStepOS]; cases unwindReturn m blks k <;> rfl
              | false =>
                simp only [hv, Bool.false_eq_true, ↓reduceIte, Option.map_eq_some_iff] at hd
                rcases hd with ⟨cv, _, rfl⟩
                dsimp only [detStepOS]; cases unwindReturn m blks k <;> rfl
            · cases v <;> (cases hd; rfl)
            · simp only [Option.bind_some, Option.map_eq_some_iff] at hd
              rcases hd with ⟨_, _, rfl⟩; rfl
            · simp only [Option.bind_some, Option.map_eq_some_iff] at hd
              rcases hd with ⟨b, _, rfl⟩; dsimp only [detStepOS]; cases b <;> rfl
            · simp only [Option.bind_some, Option.map_eq_some_iff] at hd
              rcases hd with ⟨b, _, rfl⟩; dsimp only [detStepOS]; cases b <;> rfl
            · simp only [Option.bind_some, Option.map_eq_some_iff] at hd
              rcases hd with ⟨b, _, rfl⟩; dsimp only [detStepOS]; cases b <;> rfl
            · cases v <;> (cases hd; dsimp only [detStepOS]; split <;> rfl)
            · simp only [Option.bind_some, Option.map_eq_some_iff] at hd
              rcases hd with ⟨⟨_, iv⟩, _, rfl⟩
              dsimp only [detStepOS]; cases findSwitchTarget iv _ <;> rfl
        | cons f rest =>
          cases f with
          | derefF w =>
            cases w <;> cases rv <;> unfold stepDet at hd <;> dsimp only at hd
            all_goals try (
              simp only [Option.map_eq_some_iff] at hd
              rcases hd with ⟨⟨_, _, _⟩, _, rfl⟩; rfl)
            rename_i v ty
            cases v <;> dsimp only at hd
            all_goals try (
              simp only [Option.map_eq_some_iff] at hd
              rcases hd with ⟨⟨_, _, _⟩, _, rfl⟩; rfl)
            cases hp : stepExprPure prog cfg env m mods (.ret (.rval (.ptr _ _ _) ty) (.derefF .rval :: rest)) with
            | some res =>
              rcases res with ⟨_, _, _⟩; rw [hp, Option.some.injEq] at hd; subst hd; rfl
            | none =>
              rw [hp] at hd; simp only [Option.map_eq_some_iff] at hd
              rcases hd with ⟨⟨_, _⟩, _, rfl⟩; rfl
          | callFnF args =>
            cases args <;> cases rv <;> unfold stepDet at hd <;> dsimp only at hd
            all_goals try (
              simp only [Option.map_eq_some_iff] at hd
              rcases hd with ⟨⟨_, _, _⟩, _, rfl⟩; rfl)
            rename_i v ty
            cases v <;> dsimp only at hd
            all_goals try (
              simp only [Option.map_eq_some_iff] at hd
              rcases hd with ⟨⟨_, _, _⟩, _, rfl⟩; rfl)
            cases hd; rfl
          | callArgF sym fnTy done todo =>
            cases todo <;> cases rv <;> unfold stepDet at hd <;> dsimp only at hd
            all_goals first
              | (cases hd; rfl)
              | (simp only [Option.map_eq_some_iff] at hd; rcases hd with ⟨⟨_, _, _⟩, _, rfl⟩; rfl)
              | (rename_i v _; cases v <;> (dsimp only at hd; cases hd; rfl))
          | unaryF _ | binLhsF _ _ | binRhsF _ _ _ | logAndF _ | logAndEndF | logOrF _ | logOrEndF
          | condF _ _ | commaF _ | castF _ | addrOfF | indexBaseF _ _ | indexIdxF _ _ _
          | memberF _ _ | arrowF _ _ | assignLhsF _ _ | assignRhsF _ _ _ _ | incDecF _
          | compInitF _ _ _ _ _ =>
            unfold stepDet at hd; dsimp only at hd
            simp only [Option.map_eq_some_iff] at hd
            rcases hd with ⟨⟨_, _, _⟩, _, rfl⟩; rfl
    | stmt st =>
      cases st with
      | nop =>
        cases k with
        | stmts ss _ => cases ss <;> (cases hd; rfl)
        | switchCont _ | blockEnd _ _ _ | stop _ | callFrame _ _ _ _ _ _ _ => cases hd; rfl
        | loop c? stp? body isDo rest =>
          cases hd; dsimp only [detStepOS, runStateOS?, loopNext]
          cases isDo <;> cases stp? <;> cases c? <;> rfl
      | expr _ | decl _ | ifStmt _ _ _ | whileStmt _ _ | doWhileStmt _ _
      | switchStmt _ _ | caseStmt _ _ | defaultStmt _ | labelStmt _ _ | fallthrough => cases hd; rfl
      | asmStmt _ _ _ _ => cases hd
      | decls ds =>
        cases ds with
        | nil => cases hd; rfl
        | cons d rest =>
          unfold stepDet at hd; dsimp only at hd
          cases hs : d.isStatic with
          | true => simp only [hs, ↓reduceIte, Option.some.injEq] at hd; subst hd; rfl
          | false =>
            simp only [hs, Bool.false_eq_true, ↓reduceIte] at hd
            cases hi : d.init? with
            | none => simp only [hi, Option.some.injEq] at hd; subst hd; rfl
            | some iv => cases iv <;> simp only [hi] at hd <;> first | (cases hd; rfl) | cases hd
      | block ss => cases ss <;> (cases hd; rfl)
      | forStmt init? c? _ _ => cases init? <;> cases c? <;> (cases hd; rfl)
      | breakStmt =>
        unfold stepDet at hd; dsimp only at hd
        simp only [Option.map_eq_some_iff] at hd
        rcases hd with ⟨⟨_, _, _, _⟩, _, rfl⟩; rfl
      | continueStmt =>
        unfold stepDet at hd; dsimp only at hd
        simp only [Option.map_eq_some_iff] at hd
        rcases hd with ⟨⟨c?, stp?, body, isDo, _, _, _, _⟩, _, rfl⟩
        dsimp only [detStepOS, runStateOS?, loopNext]
        cases isDo <;> cases stp? <;> cases c? <;> rfl
      | gotoStmt _ =>
        unfold stepDet at hd; dsimp only at hd
        simp only [Option.map_eq_some_iff] at hd
        rcases hd with ⟨⟨_, _, _, _, _⟩, _, rfl⟩; rfl
      | returnStmt e? =>
        cases e? with
        | none =>
          unfold stepDet at hd; dsimp only at hd
          cases hv : k.topRetTy.isVoid with
          | true =>
            simp only [hv, ↓reduceIte, Option.some.injEq] at hd; subst hd
            dsimp only [detStepOS]; cases unwindReturn m blks k <;> rfl
          | false => simp only [hv, Bool.false_eq_true, ↓reduceIte] at hd; cases hd
        | some _ => cases hd; rfl

theorem star_restrictExtErrno_of_safe {prog : Prog} {cfg : PointerConfig}
    {ext : ExtHandler} {extSyms : List String} {eBlk : BlockId}
    (hOS_ext : ∀ sym ∈ extSyms, ∀ args m1 o1 rv m2 o2,
      ext sym args m1 o1 (.ok rv m2 o2) → o2.errnoBlk = o1.errnoBlk)
    {s0 s : RunState}
    (hsafe : Safe prog cfg (restrictExtErrno ext extSyms eBlk) s0)
    (hinit : ∀ o, runStateOS? s0 = some o → o.errnoBlk = eBlk)
    (hstar : Star (Step prog cfg ext) s0 s) :
    Star (Step prog cfg (restrictExtErrno ext extSyms eBlk)) s0 s ∧
    (∀ o, runStateOS? s = some o → o.errnoBlk = eBlk) := by
  induction hstar with
  | refl => exact ⟨.refl _, hinit⟩
  | tail _ hstep ih =>
    obtain ⟨hstarR, hos1⟩ := ih
    cases hstep with
    | det hd =>
      have hEq := stepDet_preserves_runStateOS hd
      exact ⟨.tail hstarR (.det hd), fun o ho => hos1 o (hEq ▸ ho)⟩
    | det_ub hd => exact ⟨.tail hstarR (.det_ub hd), fun _ h => by cases h⟩
    | readUndefInt hd v =>
      have hEq := stepDet_preserves_runStateOS hd
      exact ⟨.tail hstarR (.readUndefInt hd v), fun o ho => hos1 o (by cases ho; exact hEq.symm)⟩
    | strLit hd hsz ha =>
      have hEq := stepDet_preserves_runStateOS hd
      exact ⟨.tail hstarR (.strLit hd hsz ha), fun o ho => hos1 o (by cases ho; exact hEq.symm)⟩
    | localDecl hd hsz hal hba ha hwr =>
      have hEq := stepDet_preserves_runStateOS hd
      exact ⟨.tail hstarR (.localDecl hd hsz hal hba ha hwr),
        fun o ho => hos1 o (by cases ho; exact hEq.symm)⟩
    | localDecl_ub hd hbad =>
      exact ⟨.tail hstarR (.localDecl_ub hd hbad), fun _ h => by cases h⟩
    | call_internal hd hfn hco hp =>
      have hEq := stepDet_preserves_runStateOS hd
      exact ⟨.tail hstarR (.call_internal hd hfn hco hp),
        fun o ho => hos1 o (by cases ho; exact hEq.symm)⟩
    | call_internal_ub hd hfn hbad =>
      exact ⟨.tail hstarR (.call_internal_ub hd hfn hbad), fun _ h => by cases h⟩
    | call_ext_ub hd hnfn hbad =>
      exact ⟨.tail hstarR (.call_ext_ub hd hnfn hbad), fun _ h => by cases h⟩
    | call_ext hd hnfn hsig hco hext =>
      rename_i sym _ _ _ _ _ coerced _ _ _ _ m os out _
      have hEq := stepDet_preserves_runStateOS hd
      have hos_eq : os.errnoBlk = eBlk := hos1 os hEq.symm
      by_cases hmem : sym ∈ extSyms
      · cases out with
        | ub =>
          exact ⟨.tail hstarR (Step.call_ext (out := .ub) hd hnfn hsig hco
              (by simp [restrictExtErrno, hmem, hos_eq, hext])),
            fun _ h => by cases h⟩
        | ok rv m' os' =>
          have hos' : os'.errnoBlk = eBlk :=
            (hOS_ext sym hmem coerced m os rv m' os' hext).trans hos_eq
          exact ⟨.tail hstarR (Step.call_ext (out := .ok rv m' os') hd hnfn hsig hco
              (by simp [restrictExtErrno, hmem, hos_eq, hext])),
            fun o2 ho2 => by cases ho2; exact hos'⟩
      · have hub : Step prog cfg (restrictExtErrno ext extSyms eBlk) _ .ub :=
          Step.call_ext (out := .ub) hd hnfn hsig hco (by simp [restrictExtErrno, hmem])
        exact False.elim (hsafe .ub (.tail hstarR hub) rfl)

/-- Restricted + errno-pinned `TableValid` lifts directly to `ApiCallSafeAt`. -/
theorem apiCallSafe_of_restrict_errno_table
    {gb sb lb : Nat → UInt64} {eb : UInt64}
    {prog : Prog} {gEnv : Env} {m0 m : Mem} {os0 : OSState}
    {ext : ExtHandler} {view : Libpsl.Contract.ApiView}
    {c : FnContract Libpsl.Contract.ApiView} {Γ : SpecTable} {S : FnSpec} {G : PMem}
    (init : initProg Libpsl.allFiles gb sb lb eb = some (prog, gEnv, m0, os0))
    (extSyms : List String)
    (hΓ : ∀ obs Q, obs ∉ extSyms →
      prog.fns obs = none →
      ∀ n, TableValid prog strictPointerConfig
        (withObserver (restrictExtErrno ext extSyms view.errnoBlock) obs Q) G Γ n)
    (hf : Γ c.fnName = some S)
    (hproto : prog.fnProtos c.fnName = some (S.retTy, S.paramTys, S.variadic))
    (hnonva : S.variadic = false)
    (hptys : c.paramTys = S.paramTys)
    (hparamKind : ∀ ty ∈ S.paramTys, match ty.unqual with
      | .int _ | .enumTy _ _ | .ptr _ | .fnPtr _ _ _ | .vaList | .void => True
      | _ => False)
    (hOS_ext : ∀ sym ∈ extSyms, ∀ args' m1 o1 rv m2 o2,
      ext sym args' m1 o1 (.ok rv m2 o2) → o2.errnoBlk = o1.errnoBlk)
    (hprep : ∀ (os : OSState) (args : List Val), os.errnoBlk = view.errnoBlock →
      c.pre prog.tags (fun _ => False) view m args → ArgsWellTyped c.paramTys args →
      ExtNewBlocksOkOn ext extSyms (c.modSet prog.tags (fun _ => False) view m args) ∧
      ∃ (g : S.ghost) (h : PMem),
        S.pre g args h ∧
        (∀ b blk, h b = some blk → m.blocks b = some blk ∧
          c.modSet prog.tags (fun _ => False) view m args b) ∧
        S.ro g args (frameOutside m (c.modSet prog.tags (fun _ => False) view m args)) ∧
        (∀ b blk, G b = some blk → m.blocks b = some blk ∧
          ¬ c.modSet prog.tags (fun _ => False) view m args b) ∧
        (∀ rv h' m', S.post g args rv h' →
          S.retTy.isVoid = true ∨ ∃ cv, castVal m' S.retTy rv = some cv) ∧
        (∀ ret m', RetPost S g args (frameOutside m (c.modSet prog.tags (fun _ => False) view m args)) ret m' →
          c.post prog.tags (fun _ => False) view m args ret m' view)) :
    ApiCallSafeAt prog gEnv ext view m c := by
  obtain ⟨defs, hundef⟩ := initProg_fin_fns init
  let reserved := defs ++ extSyms
  have hundefR : ∀ obs, obs ∉ reserved → prog.fns obs = none :=
    fun obs hnr => hundef obs (fun hm => hnr (List.mem_append_left _ hm))
  have hΓR : ∀ obs Q, obs ∉ reserved → ∀ n,
      TableValid prog strictPointerConfig
        (withObserver (restrictExtErrno ext extSyms view.errnoBlock) obs Q) G Γ n :=
    fun obs Q hnr => hΓ obs Q (fun hm => hnr (List.mem_append_right _ hm)) (hundefR obs hnr)
  intro os args s0 herrno hpre htyped hcs
  have htyped' : ArgsWellTyped S.paramTys args := by simpa [hptys] using htyped
  have hco : coerceCallArgs m S.paramTys S.variadic (args.map (·, .void)) = some args := by
    rw [hnonva]
    exact coerceCallArgs_of_valHasCTy m htyped'.1 hparamKind htyped'.2
  obtain ⟨hNew, g, h, hSpre, hdom, hro, hG, hret, hpost⟩ := hprep os args herrno hpre htyped
  have hOS_r : ∀ sym args' m1 o1 rv m2 o2,
      restrictExtErrno ext extSyms view.errnoBlock sym args' m1 o1 (.ok rv m2 o2) →
      o2.errnoBlk = o1.errnoBlk := by
    intro sym args' m1 o1 rv m2 o2 hok
    by_cases hmem : sym ∈ extSyms
    · simp only [restrictExtErrno, hmem, ↓reduceIte] at hok
      exact hOS_ext sym hmem args' m1 o1 rv m2 o2 hok.2
    · simp [restrictExtErrno, hmem] at hok
  have hNew_r : ExtNewBlocksOk (restrictExtErrno ext extSyms view.errnoBlock)
      (c.modSet prog.tags (fun _ => False) view m args) := by
    intro sym args' m1 o1 rv m2 o2 hok b blk hsome
    by_cases hmem : sym ∈ extSyms
    · simp only [restrictExtErrno, hmem, ↓reduceIte] at hok
      exact hNew sym hmem args' m1 o1 rv m2 o2 hok.2 b blk hsome
    · simp [restrictExtErrno, hmem] at hok
  obtain ⟨hsafe_r, hres_r⟩ := tableValid_callState_adequacy
    (cfg := strictPointerConfig) (ext := restrictExtErrno ext extSyms view.errnoBlock)
    (G := G) (Γ := Γ) (f := c.fnName) (S := S)
    (R_os := fun o1 o2 => o2.errnoBlk = o1.errnoBlk)
    reserved hundefR hΓR hf hproto hcs hco hSpre hdom hro hG hret
    (fun _ => rfl) (fun _ _ _ h1 h2 => h2.trans h1) hOS_r hNew_r
  have hd := stepDet_of_callState (cfg := strictPointerConfig) hproto hcs
  have hos0 : ∀ o, runStateOS? s0 = some o → o.errnoBlk = view.errnoBlock := by
    have hEq := stepDet_preserves_runStateOS hd
    intro o ho
    rw [← hEq] at ho
    cases ho
    exact herrno
  refine ⟨fun s' hstar => hsafe_r s' (star_restrictExtErrno_of_safe hOS_ext hsafe_r hos0 hstar).1,
    fun ret m' os' hstar => ?_⟩
  have hstar_r := (star_restrictExtErrno_of_safe hOS_ext hsafe_r hos0 hstar).1
  obtain ⟨hos, hretPost, hframe⟩ := hres_r ret m' os' hstar_r
  exact ⟨hos.trans herrno, hpost ret m' hretPost, hframe⟩

/-- Restricted + errno-pinned `TableValid` lifts to `ApiCallSafeAt` for contracts whose
`modSet` already permits fresh allocations (`∀ b, m.blocks b = none → allowed b`, e.g.
`fresh_errno()` and `ptr_fresh_errno(p)`). No `ExtNewBlocksOkOn` side condition is needed
because `FramePreserved`'s fresh-block clause is vacuous. -/
theorem apiCallSafe_of_restrict_errno_fresh_table
    {gb sb lb : Nat → UInt64} {eb : UInt64}
    {prog : Prog} {gEnv : Env} {m0 m : Mem} {os0 : OSState}
    {ext : ExtHandler} {view : Libpsl.Contract.ApiView}
    {c : FnContract Libpsl.Contract.ApiView} {Γ : SpecTable} {S : FnSpec} {G : PMem}
    (init : initProg Libpsl.allFiles gb sb lb eb = some (prog, gEnv, m0, os0))
    (extSyms : List String)
    (hΓ : ∀ obs Q, obs ∉ extSyms →
      prog.fns obs = none →
      ∀ n, TableValid prog strictPointerConfig
        (withObserver (restrictExtErrno ext extSyms view.errnoBlock) obs Q) G Γ n)
    (hf : Γ c.fnName = some S)
    (hproto : prog.fnProtos c.fnName = some (S.retTy, S.paramTys, S.variadic))
    (hnonva : S.variadic = false)
    (hptys : c.paramTys = S.paramTys)
    (hparamKind : ∀ ty ∈ S.paramTys, match ty.unqual with
      | .int _ | .enumTy _ _ | .ptr _ | .fnPtr _ _ _ | .vaList | .void => True
      | _ => False)
    (hOS_ext : ∀ sym ∈ extSyms, ∀ args' m1 o1 rv m2 o2,
      ext sym args' m1 o1 (.ok rv m2 o2) → o2.errnoBlk = o1.errnoBlk)
    (hprep : ∀ (os : OSState) (args : List Val), os.errnoBlk = view.errnoBlock →
      c.pre prog.tags (fun _ => False) view m args → ArgsWellTyped c.paramTys args →
      (∀ b, m.blocks b = none → c.modSet prog.tags (fun _ => False) view m args b) ∧
      ∃ (g : S.ghost) (h : PMem),
        S.pre g args h ∧
        (∀ b blk, h b = some blk → m.blocks b = some blk ∧
          c.modSet prog.tags (fun _ => False) view m args b) ∧
        S.ro g args (frameOutside m (c.modSet prog.tags (fun _ => False) view m args)) ∧
        (∀ b blk, G b = some blk → m.blocks b = some blk ∧
          ¬ c.modSet prog.tags (fun _ => False) view m args b) ∧
        (∀ rv h' m', S.post g args rv h' →
          S.retTy.isVoid = true ∨ ∃ cv, castVal m' S.retTy rv = some cv) ∧
        (∀ ret m', RetPost S g args (frameOutside m (c.modSet prog.tags (fun _ => False) view m args)) ret m' →
          c.post prog.tags (fun _ => False) view m args ret m' view)) :
    ApiCallSafeAt prog gEnv ext view m c := by
  obtain ⟨defs, hundef⟩ := initProg_fin_fns init
  let reserved := defs ++ extSyms
  have hundefR : ∀ obs, obs ∉ reserved → prog.fns obs = none :=
    fun obs hnr => hundef obs (fun hm => hnr (List.mem_append_left _ hm))
  have hΓR : ∀ obs Q, obs ∉ reserved → ∀ n,
      TableValid prog strictPointerConfig
        (withObserver (restrictExtErrno ext extSyms view.errnoBlock) obs Q) G Γ n :=
    fun obs Q hnr => hΓ obs Q (fun hm => hnr (List.mem_append_right _ hm)) (hundefR obs hnr)
  intro os args s0 herrno hpre htyped hcs
  have htyped' : ArgsWellTyped S.paramTys args := by simpa [hptys] using htyped
  have hco : coerceCallArgs m S.paramTys S.variadic (args.map (·, .void)) = some args := by
    rw [hnonva]
    exact coerceCallArgs_of_valHasCTy m htyped'.1 hparamKind htyped'.2
  obtain ⟨hFresh, g, h, hSpre, hdom, hro, hG, hret, hpost⟩ := hprep os args herrno hpre htyped
  let allowed := c.modSet prog.tags (fun _ => False) view m args
  let F := frameOutside m allowed
  have hH : Holds m h F := by
    refine ⟨?_, ?_⟩
    · intro b
      by_cases ha : allowed b
      · exact .inr (by simp [F, frameOutside, ha])
      · left
        cases hb : h b with
        | none => rfl
        | some blk => exact absurd (hdom b blk hb).2 ha
    · intro b blk hmem
      rcases hmem with hl | hr
      · exact (hdom b blk hl).1
      · simp only [F, frameOutside] at hr
        split at hr
        · cases hr
        · exact hr
  have hGSub : PMem.Sub G F := by
    intro b blk hGb
    obtain ⟨hmb, hnot⟩ := hG b blk hGb
    simp only [F, frameOutside, allowed, hnot, ↓reduceIte]
    exact hmb
  have hd := stepDet_of_callState (cfg := strictPointerConfig) hproto hcs
  obtain ⟨hsafe_r, hres_r⟩ := tableValid_adequacy
    (cfg := strictPointerConfig) (ext := restrictExtErrno ext extSyms view.errnoBlock)
    (G := G) (Γ := Γ) (f := c.fnName) (S := S)
    reserved hundefR hΓR hf hd rfl hco hSpre hro hH hGSub hret
  have hos0 : ∀ o, runStateOS? s0 = some o → o.errnoBlk = view.errnoBlock := by
    have hEq := stepDet_preserves_runStateOS hd
    intro o ho
    rw [← hEq] at ho
    cases ho
    exact herrno
  refine ⟨fun s' hstar => hsafe_r s' (star_restrictExtErrno_of_safe hOS_ext hsafe_r hos0 hstar).1,
    fun ret m' os' hstar => ?_⟩
  obtain ⟨hstar_r, hos'⟩ := star_restrictExtErrno_of_safe hOS_ext hsafe_r hos0 hstar
  have hretPost := hres_r ret m' os' hstar_r
  refine ⟨hos' os' rfl, hpost ret m' hretPost, ?_, ?_⟩
  · intro b hsome hnot
    obtain ⟨blk, hmb⟩ := Option.isSome_iff_exists.mp hsome
    obtain ⟨_, h', _, hH', _⟩ := hretPost
    have hFb : F b = some blk := by simp only [F, frameOutside, allowed, hnot, ↓reduceIte, hmb]
    rw [hH'.2 b blk (.inr hFb), hmb]
  · intro b _ hnone _ hnot
    exact absurd (hFresh b hnone) hnot

end Libpsl.Proof.Psl
