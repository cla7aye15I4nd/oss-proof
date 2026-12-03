import Zlib.Proof.Infback.Init
import Zlib.Proof.Core.FrozenSpecs

/-!
# `Zlib.Proof.InfbackCtx` — Context, Dual-Mode Combinators, Frame, and Macro VCs for `inflateBack`
-/

namespace Zlib.Proof.Infback

open C99 Machine C99.Sem C99.Proof VCGen Zlib.Spec Zlib.Infback Zlib.Proof Zlib.Proof.InfbackInit

set_option maxRecDepth 200000

/-! ## 1. Dual-Mode Weakest Precondition (`ModeW`) & Spec-Splitting Combinators -/

/-- Unified mode witness covering bounded termination (`strict = true`, `WPTerm`) and
unbounded safety (`strict = false`, `SafeUntil · R`). -/
inductive ModeW (prog : Prog) (cfg : PointerConfig) (ext : ExtHandler) :
    Bool → ((Val → Mem → OSState → Prop) → RunState → Prop) → Prop where
  | term : ModeW prog cfg ext true (WPTerm prog cfg ext)
  | safe (R : RunState → Prop) :
      ModeW prog cfg ext false (fun Q u => SafeUntil prog cfg ext Q R u)

theorem ModeW.rules {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler}
    {strict : Bool} {W : (Val → Mem → OSState → Prop) → RunState → Prop}
    (hm : ModeW prog cfg ext strict W) : WPRules prog cfg ext W := by
  cases hm with
  | term => exact WPRules.wpTerm prog cfg ext
  | safe R => exact WPRules.safeUntil prog cfg ext R

def contractsFor {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler}
    (strict : Bool) (specs : SafeSpecEnv prog cfg ext) : ContractEnv :=
  if strict then specs.toTermSpecs.toContracts else specs.toContracts

theorem ModeW.contractsSound {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler}
    {strict : Bool} {W : (Val → Mem → OSState → Prop) → RunState → Prop}
    (hm : ModeW prog cfg ext strict W) (specs : SafeSpecEnv prog cfg ext) :
    CallContractsSound prog cfg W (contractsFor strict specs) := by
  cases hm with
  | term => exact specs.toTermSpecs.contractsSound_wpTerm
  | safe R => exact specs.contractsSound_safeUntil R

theorem vcStmtGen_mode_sound {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler}
    {strict : Bool} {W : (Val → Mem → OSState → Prop) → RunState → Prop}
    (hm : ModeW prog cfg ext strict W)
    (specs : SafeSpecEnv prog cfg ext) {baseEnv : Env} {Q : Val → Mem → OSState → Prop}
    {retTy : CTy} {outer : List FrameScope} {kp : ContPost} {k : Cont}
    {cur : FrameScope} {s : SymState} {env : Env} {blks : List BlockId} {m : Mem} {stmt : AnnStmt}
    (hk : ContOKGen prog cfg W baseEnv Q retTy outer kp k)
    (hr : Refines prog.tags baseEnv cur outer s env blks m)
    (hvc : vcStmtGen strict prog cfg (contractsFor strict specs) baseEnv retTy kp s stmt) :
    W Q (.running (.stmt stmt.erase) env blks m s.os k) := by
  cases hm with
  | term => exact vcStmt_sound hk hr hvc
  | safe R => exact vcStmtSafe_safeUntil_sound hk hr hvc

theorem vcStmtListGen_mode_sound {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler}
    {strict : Bool} {W : (Val → Mem → OSState → Prop) → RunState → Prop}
    (hm : ModeW prog cfg ext strict W)
    (specs : SafeSpecEnv prog cfg ext) {baseEnv : Env} {Q : Val → Mem → OSState → Prop}
    {retTy : CTy} {outer : List FrameScope} {kp : ContPost} {k : Cont}
    {cur : FrameScope} {s : SymState} {env : Env} {blks : List BlockId} {m : Mem}
    {ss : List AnnStmt}
    (hk : ContOKGen prog cfg W baseEnv Q retTy outer kp k)
    (hr : Refines prog.tags baseEnv cur outer s env blks m)
    (hvc : vcStmtListGen strict prog cfg (contractsFor strict specs) baseEnv retTy kp s ss) :
    W Q (.running (.stmt .nop) env blks m s.os (.stmts (AnnStmt.eraseList ss) k)) := by
  cases hm with
  | term => exact vcStmtList_sound hk hr hvc
  | safe R => exact vcStmtSafeList_safeUntil_sound hk hr hvc

theorem modeW_to_wpsafe {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler}
    {Q : Val → Mem → OSState → Prop} {u : RunState}
    (hall : ∀ {strict : Bool} {W : (Val → Mem → OSState → Prop) → RunState → Prop},
      ModeW prog cfg ext strict W → (strict = true → readBudgetIsSome u) → W Q u) :
    Zlib.Proof.WPSafe prog cfg ext Q u := by
  have hsu : SafeUntil prog cfg ext Q (fun _ => False) u :=
    hall (.safe (fun _ => False)) (fun h => absurd h Bool.false_ne_true)
  exact ⟨hsu.safe, fun hrb => hall .term (fun _ => hrb), fun _ _ _ hst => hsu.post hst⟩

/-- Sequence one annotated statement `s1` under `specs` before remaining raw statements `cs2`
when `cs2` contains no goto target labels. -/
theorem wpMode_cons_stmt {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler}
    {strict : Bool} {W : (Val → Mem → OSState → Prop) → RunState → Prop}
    (hm : ModeW prog cfg ext strict W)
    (specs : SafeSpecEnv prog cfg ext) {baseEnv : Env} {Q : Val → Mem → OSState → Prop}
    {retTy : CTy} {outer : List FrameScope} {kp : ContPost} {k : Cont}
    {cur : FrameScope} {s : SymState} {env : Env} {blks : List BlockId} {m : Mem}
    (s1 : AnnStmt) (cs2 : List CStmt) (P : SymState → Prop)
    (hnolbl : ∀ lbl e b rk, Sem.findInStmts lbl e b rk cs2 = none)
    (hk : ContOKGen prog cfg W baseEnv Q retTy outer kp k)
    (hr : Refines prog.tags baseEnv cur outer s env blks m)
    (hvc1 : vcStmtGen strict prog cfg (contractsFor strict specs) baseEnv retTy
      { kp with normal := P } s s1)
    (hrest : ∀ cur1 s' env1 blks1 m1,
      Refines prog.tags baseEnv cur1 outer s' env1 blks1 m1 →
      P s' →
      W Q (.running (.stmt .nop) env1 blks1 m1 s'.os (.stmts cs2 k))) :
    W Q (.running (.stmt .nop) env blks m s.os (.stmts (s1.erase :: cs2) k)) := by
  refine hm.rules.of_det_state rfl ?_
  have hkRest : ContOKGen prog cfg W baseEnv Q retTy outer
      { kp with normal := P } (.stmts cs2 k) :=
    hk.stmts_prepend cs2 P kp.onGoto hrest (fun lbl cur1 s' env1 blks1 m1 hr1 hg => by
      unfold Sem.gotoInCont
      rw [hnolbl lbl env1 blks1 k]
      exact hk.onGoto lbl cur1 s' env1 blks1 m1 hr1 hg)
  exact vcStmtGen_mode_sound hm specs hkRest hr hvc1

/-- Semantic `ModeW` combinator for `while (c) body` allowing mixed call-spec environments inside `body`. -/
theorem wpMode_while {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler}
    {strict : Bool} {W : (Val → Mem → OSState → Prop) → RunState → Prop}
    (hm : ModeW prog cfg ext strict W)
    {baseEnv : Env} {Q : Val → Mem → OSState → Prop}
    {retTy : CTy} {outer : List FrameScope} {kp : ContPost} {k : Cont}
    {cur : FrameScope} {s : SymState} {env : Env} {blks : List BlockId} {m : Mem}
    (c : CExpr) (body : CStmt)
    (Inv : Nat → SymState → Prop) (BodyPre : Nat → SymState → Prop) (meas : SymState → Nat)
    (hnolbl : ∀ lbl e b rk, Sem.findInStmt lbl e b body rk = none)
    (hk : ContOKGen prog cfg W baseEnv Q retTy outer kp k)
    (hr : Refines prog.tags baseEnv cur outer s env blks m)
    (hinit : if strict then Inv (meas s) s else Inv 0 s)
    (hcond : ∀ n s1, (if strict then Inv n s1 else n = 0 ∧ Inv 0 s1) →
      vcExprR prog cfg (fun _ => none) baseEnv s1 [] [] c fun vc _ s2 _ _ =>
        vcBranch vc (BodyPre n s2) (kp.normal s2))
    (hbody : ∀ {W' : (Val → Mem → OSState → Prop) → RunState → Prop},
      ModeW prog cfg ext strict W' →
      ∀ n kpB cur2 s2 env2 blks2 m2,
        kpB.normal = (fun s3 => if strict then meas s3 < n ∧ Inv (meas s3) s3 else Inv 0 s3) →
        kpB.onBreak = kp.normal →
        kpB.onReturn = kp.onReturn →
        kpB.onGoto = kp.onGoto →
        ContOKGen prog cfg W' baseEnv Q retTy outer kpB (.loop (some c) none body false k) →
        Refines prog.tags baseEnv cur2 outer s2 env2 blks2 m2 →
        BodyPre n s2 →
        W' Q (.running (.stmt body) env2 blks2 m2 s2.os (.loop (some c) none body false k))) :
    W Q (.running (.stmt (.whileStmt c body)) env blks m s.os k) := by
  have hcs_empty : ∀ {W''}, CallContractsSound prog cfg W'' (fun _ => none) := by
    intro W'' sym sp hsp; cases hsp
  cases hm with
  | term =>
    simp only [↓reduceIte] at hinit hcond hbody
    let mkCont (n : Nat) : ContPost :=
      { normal := fun s3 => meas s3 < n ∧ Inv (meas s3) s3
        onBreak := kp.normal
        onContinue := fun s3 => meas s3 < n ∧ Inv (meas s3) s3
        onReturn := kp.onReturn
        onGoto := kp.onGoto }
    have hloop : ∀ n ctxC cur1 s1 env1 blks1 m1,
        (ctxC = ExprCtx.whileCond c body ∨ ctxC = ExprCtx.forCond c none body) →
        Refines prog.tags baseEnv cur1 outer s1 env1 blks1 m1 →
        Inv n s1 →
        WPTerm prog cfg ext Q
          (.running (.expr (.eval .rval c []) ctxC []) env1 blks1 m1 s1.os k) := by
      intro n
      refine Nat.strongRecOn n fun n ih ctxC cur1 s1 env1 blks1 m1 hctx hr1 hinv1 => ?_
      refine vcExprR_sound_gen (WPRules.wpTerm prog cfg ext) hcs_empty hr1
        (ModsOK.nil cur1 outer [] []) (hcond n s1 hinv1) ?_
      intro vc vty s2 _ _ m2 mods2 hr2 _ hbr
      obtain ⟨b, hb_tr, ht, hf⟩ := vcBranch_elim hbr
      have hdet : Sem.stepDet prog cfg
          (.running (.expr (.ret (.rval vc vty) []) ctxC mods2) env1 blks1 m2 s2.os k) =
          some (.next (if b then .running (.stmt body) env1 blks1 m2 s2.os (.loop (some c) none body false k)
            else .running (.stmt .nop) env1 blks1 m2 s2.os k)) := by
        rcases hctx with rfl | rfl <;> (cases vc <;> (unfold Sem.stepDet; simp [hb_tr]; try rfl))
      refine WPTerm.of_det_state hdet ?_
      cases b with
      | false => exact hk.normal cur1 s2 env1 blks1 m2 hr2 (hf rfl)
      | true =>
        simp only [↓reduceIte]
        have hkL : ContOKGen prog cfg (WPTerm prog cfg ext) baseEnv Q retTy outer
            (mkCont n) (.loop (some c) none body false k) := by
          refine ⟨hk.retTy_eq, ?_, ?_, ?_, ?_, ?_⟩
          · intro cur3 s3 env3 blks3 m3 hr3 ⟨hlt, hinv3⟩
            exact WPTerm.of_det_state rfl (ih (meas s3) hlt _ cur3 s3 env3 blks3 m3 (Or.inr rfl) hr3 hinv3)
          · intro cur3 s3 env3 blks3 m3 hr3 hb3
            exact ⟨env3, blks3, m3, k, rfl, hk.normal cur3 s3 env3 blks3 m3 hr3 hb3⟩
          · intro cur3 s3 env3 blks3 m3 hr3 ⟨hlt, hinv3⟩
            exact ⟨some c, none, body, false, env3, blks3, m3, k, rfl,
              ih (meas s3) hlt _ cur3 s3 env3 blks3 m3 (Or.inr rfl) hr3 hinv3⟩
          · intro cur3 s3 env3 blks3 m3 rv hr3 hret3
            unfold Sem.unwindReturn; exact hk.onReturn cur3 s3 env3 blks3 m3 rv hr3 hret3
          · intro lbl cur3 s3 env3 blks3 m3 hr3 hg3
            unfold Sem.gotoInCont; rw [hnolbl lbl env3 blks3 _]
            exact hk.onGoto lbl cur3 s3 env3 blks3 m3 hr3 hg3
        exact hbody .term n (mkCont n) cur1 s2 env1 blks1 m2 rfl rfl rfl rfl hkL hr2 (ht rfl)
    exact WPTerm.of_det_state rfl (hloop (meas s) _ cur s env blks m (Or.inl rfl) hr hinit)
  | safe R =>
    simp only [Bool.false_eq_true, ↓reduceIte] at hinit hcond hbody
    let kBody : ContPost :=
      { normal := fun s3 => Inv 0 s3
        onBreak := kp.normal
        onContinue := fun s3 => Inv 0 s3
        onReturn := kp.onReturn
        onGoto := kp.onGoto }
    let P : RunState → Prop := fun st =>
      ∃ cur' s1 env' blks' m',
        Refines prog.tags baseEnv cur' outer s1 env' blks' m' ∧ Inv 0 s1 ∧
        st = .running (.expr (.eval .rval c []) (.forCond c none body) []) env' blks' m' s1.os k
    let R' : RunState → Prop := fun u => P u ∨ R u
    have hk' : ContOKGen prog cfg (fun Q' u => SafeUntil prog cfg ext Q' R' u) baseEnv Q retTy outer kp k :=
      hk.safeUntil_mono_R (fun _ => Or.inr)
    have hstep_p : ∀ st, P st → SafeNext prog cfg ext Q R' st := by
      rintro st ⟨cur', s1, env', blks', m', hr1, hinv1, rfl⟩
      refine vcExprR_safeNext hcs_empty hr1 (ModsOK.nil cur' outer [] []) (hcond 0 s1 ⟨rfl, hinv1⟩) ?_
      intro vc _ s2 _ _ m2 _ hr2 _ hbr
      obtain ⟨b, hb_tr, ht, hf⟩ := vcBranch_elim hbr
      refine SafeUntil.of_det_state (by cases vc <;> (unfold Sem.stepDet; simp [hb_tr]; try rfl)) ?_
      cases b with
      | false => exact hk'.normal cur' s2 env' blks' m2 hr2 (hf rfl)
      | true =>
        simp only [↓reduceIte]
        have hkL : ContOKGen prog cfg (fun Q' u => SafeUntil prog cfg ext Q' R' u) baseEnv Q retTy outer
            kBody (.loop (some c) none body false k) := by
          refine ⟨hk'.retTy_eq, ?_, ?_, ?_, ?_, ?_⟩
          · intro cur3 s3 env3 blks3 m3 hr3 hinv3
            exact SafeUntil.of_det_state rfl (SafeUntil.done (.inl ⟨cur3, s3, env3, blks3, m3, hr3, hinv3, rfl⟩))
          · intro cur3 s3 env3 blks3 m3 hr3 hb3
            exact ⟨env3, blks3, m3, k, rfl, hk'.normal cur3 s3 env3 blks3 m3 hr3 hb3⟩
          · intro cur3 s3 env3 blks3 m3 hr3 hinv3
            exact ⟨some c, none, body, false, env3, blks3, m3, k, rfl,
              SafeUntil.done (.inl ⟨cur3, s3, env3, blks3, m3, hr3, hinv3, rfl⟩)⟩
          · intro cur3 s3 env3 blks3 m3 rv hr3 hret3
            unfold Sem.unwindReturn; exact hk'.onReturn cur3 s3 env3 blks3 m3 rv hr3 hret3
          · intro lbl cur3 s3 env3 blks3 m3 hr3 hg3
            unfold Sem.gotoInCont; rw [hnolbl lbl env3 blks3 _]
            exact hk'.onGoto lbl cur3 s3 env3 blks3 m3 hr3 hg3
        exact hbody (.safe R') 0 kBody cur' s2 env' blks' m2 rfl rfl rfl rfl hkL hr2 (ht rfl)
    refine SafeUntil.of_det_state rfl ?_
    refine vcExprR_sound_gen (WPRules.safeUntil prog cfg ext R) hcs_empty hr
      (ModsOK.nil cur outer [] []) (hcond 0 s ⟨rfl, hinit⟩) ?_
    intro vc _ s2 _ _ m2 _ hr2 _ hbr
    obtain ⟨b, hb_tr, ht, hf⟩ := vcBranch_elim hbr
    refine SafeUntil.of_det_state (by cases vc <;> (unfold Sem.stepDet; simp [hb_tr]; try rfl)) ?_
    cases b with
    | false => exact hk.normal cur s2 env blks m2 hr2 (hf rfl)
    | true =>
      simp only [↓reduceIte]
      have hkL : ContOKGen prog cfg (fun Q' u => SafeUntil prog cfg ext Q' R u) baseEnv Q retTy outer
          kBody (.loop (some c) none body false k) := by
        refine ⟨hk.retTy_eq, ?_, ?_, ?_, ?_, ?_⟩
        · intro cur3 s3 env3 blks3 m3 hr3 hinv3
          exact SafeUntil.of_det_state rfl
            (SafeUntil.loop_wf_unbounded ⟨cur3, s3, env3, blks3, m3, hr3, hinv3, rfl⟩ hstep_p)
        · intro cur3 s3 env3 blks3 m3 hr3 hb3
          exact ⟨env3, blks3, m3, k, rfl, hk.normal cur3 s3 env3 blks3 m3 hr3 hb3⟩
        · intro cur3 s3 env3 blks3 m3 hr3 hinv3
          exact ⟨some c, none, body, false, env3, blks3, m3, k, rfl,
            SafeUntil.loop_wf_unbounded ⟨cur3, s3, env3, blks3, m3, hr3, hinv3, rfl⟩ hstep_p⟩
        · intro cur3 s3 env3 blks3 m3 rv hr3 hret3
          unfold Sem.unwindReturn; exact hk.onReturn cur3 s3 env3 blks3 m3 rv hr3 hret3
        · intro lbl cur3 s3 env3 blks3 m3 hr3 hg3
          unfold Sem.gotoInCont; rw [hnolbl lbl env3 blks3 _]
          exact hk.onGoto lbl cur3 s3 env3 blks3 m3 hr3 hg3
      exact hbody (.safe R) 0 kBody cur s2 env blks m2 rfl rfl rfl rfl hkL hr2 (ht rfl)

/-- Semantic `ModeW` combinator for `for (;;) switch (scrut) body` supporting mixed call-spec
environments across `switch` arms. -/
theorem wpMode_forSwitch {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler}
    {strict : Bool} {W : (Val → Mem → OSState → Prop) → RunState → Prop}
    (hm : ModeW prog cfg ext strict W)
    {baseEnv : Env} {Q : Val → Mem → OSState → Prop}
    {retTy : CTy} {outer : List FrameScope} {kp : ContPost} {k : Cont}
    {cur : FrameScope} {s : SymState} {env : Env} {blks : List BlockId} {m : Mem}
    (scrut : CExpr) (body : CStmt)
    (Inv : Nat → SymState → Prop) (meas : SymState → Nat)
    (hnolbl : ∀ lbl e b rk, Sem.findInStmt lbl e b (.switchStmt scrut body) rk = none)
    (hk : ContOKGen prog cfg W baseEnv Q retTy outer kp k)
    (hr : Refines prog.tags baseEnv cur outer s env blks m)
    (hinit : if strict then Inv (meas s) s else Inv 0 s)
    (hstep : ∀ {W' : (Val → Mem → OSState → Prop) → RunState → Prop},
      ModeW prog cfg ext strict W' →
      ∀ n kpS cur1 s1 env1 blks1 m1,
        (if strict then Inv n s1 else n = 0 ∧ Inv 0 s1) →
        kpS.normal = (fun s3 => if strict then meas s3 < n ∧ Inv (meas s3) s3 else Inv 0 s3) →
        kpS.onBreak = (fun s3 => if strict then meas s3 < n ∧ Inv (meas s3) s3 else Inv 0 s3) →
        kpS.onReturn = kp.onReturn →
        kpS.onGoto = kp.onGoto →
        ContOKGen prog cfg W' baseEnv Q retTy outer kpS
          (.switchCont (.loop none none (.switchStmt scrut body) false k)) →
        Refines prog.tags baseEnv cur1 outer s1 env1 blks1 m1 →
        vcExprR prog cfg (fun _ => none) baseEnv s1 [] [] scrut fun v _ s2 _ _ =>
          ∃ k_int iv tgt,
            Sem.valAsInt? v = some (k_int, iv) ∧
            Sem.findSwitchTarget iv body = some tgt ∧
            (∀ cur2 env2 blks2 m2,
              Refines prog.tags baseEnv cur2 outer s2 env2 blks2 m2 →
              W' Q (.running (.stmt tgt) env2 blks2 m2 s2.os
                (.switchCont (.loop none none (.switchStmt scrut body) false k))))) :
    W Q (.running (.stmt (.forStmt none none none (.switchStmt scrut body))) env blks m s.os k) := by
  have hcs_empty : ∀ {W''}, CallContractsSound prog cfg W'' (fun _ => none) := by
    intro W'' sym sp hsp; cases hsp
  let swStmt := CStmt.switchStmt scrut body
  cases hm with
  | term =>
    simp only [↓reduceIte] at hinit hstep
    let mkSwCont (n : Nat) : ContPost :=
      { normal := fun s3 => meas s3 < n ∧ Inv (meas s3) s3
        onBreak := fun s3 => meas s3 < n ∧ Inv (meas s3) s3
        onContinue := fun _ => False
        onReturn := kp.onReturn
        onGoto := kp.onGoto }
    have hloop : ∀ n cur1 s1 env1 blks1 m1,
        Refines prog.tags baseEnv cur1 outer s1 env1 blks1 m1 →
        Inv n s1 →
        WPTerm prog cfg ext Q
          (.running (.stmt swStmt) env1 blks1 m1 s1.os (.loop none none swStmt false k)) := by
      intro n
      refine Nat.strongRecOn n fun n ih cur1 s1 env1 blks1 m1 hr1 hinv1 => ?_
      have hkLoop : ContOKGen prog cfg (WPTerm prog cfg ext) baseEnv Q retTy outer
          { kp with
            normal := fun s3 => meas s3 < n ∧ Inv (meas s3) s3
            onBreak := kp.normal
            onContinue := fun _ => False }
          (.loop none none swStmt false k) := by
        refine ⟨hk.retTy_eq, ?_, ?_, (fun _ _ _ _ _ _ hf => False.elim hf), ?_, ?_⟩
        · intro cur3 s3 env3 blks3 m3 hr3 ⟨hlt, hinv3⟩
          exact WPTerm.of_det_state rfl (ih (meas s3) hlt cur3 s3 env3 blks3 m3 hr3 hinv3)
        · intro cur3 s3 env3 blks3 m3 hr3 hb3
          exact ⟨env3, blks3, m3, k, rfl, hk.normal cur3 s3 env3 blks3 m3 hr3 hb3⟩
        · intro cur3 s3 env3 blks3 m3 rv hr3 hret3
          unfold Sem.unwindReturn; exact hk.onReturn cur3 s3 env3 blks3 m3 rv hr3 hret3
        · intro lbl cur3 s3 env3 blks3 m3 hr3 hg3
          unfold Sem.gotoInCont; rw [hnolbl lbl env3 blks3 _]
          exact hk.onGoto lbl cur3 s3 env3 blks3 m3 hr3 hg3
      have hkSw : ContOKGen prog cfg (WPTerm prog cfg ext) baseEnv Q retTy outer
          (mkSwCont n) (.switchCont (.loop none none swStmt false k)) :=
        hkLoop.switchCont (hrules := WPRules.wpTerm prog cfg ext)
      refine WPTerm.of_det_state rfl ?_
      refine vcExprR_sound_gen (WPRules.wpTerm prog cfg ext) hcs_empty hr1
        (ModsOK.nil cur1 outer [] [])
        (hstep .term n (mkSwCont n) cur1 s1 env1 blks1 m1 hinv1 rfl rfl rfl rfl hkSw hr1) ?_
      intro v vty s2 _ _ m2 mods2 hr2 _ ⟨k_int, iv, tgt, hvi, htgt, hrun⟩
      match v with
      | .int ik bv =>
        have hdet : Sem.stepDet prog cfg
            (.running (.expr (.ret (.rval (.int ik bv) vty) []) (.switchScrut body) mods2)
              env1 blks1 m2 s2.os (.loop none none swStmt false k)) =
            some (.next (.running (.stmt tgt) env1 blks1 m2 s2.os
              (.switchCont (.loop none none swStmt false k)))) := by
          unfold Sem.stepDet; simp [hvi, htgt]
        exact WPTerm.of_det_state hdet (hrun cur1 env1 blks1 m2 hr2)
      | .null | .ptr _ _ | .fnPtr _ | .undef | .vaList _ | .void =>
        simp [Sem.valAsInt?] at hvi
    exact WPTerm.of_det_state rfl (hloop (meas s) cur s env blks m hr hinit)
  | safe R =>
    simp only [Bool.false_eq_true, ↓reduceIte] at hinit hstep
    let kSw : ContPost :=
      { normal := fun s3 => Inv 0 s3
        onBreak := fun s3 => Inv 0 s3
        onContinue := fun _ => False
        onReturn := kp.onReturn
        onGoto := kp.onGoto }
    let P : RunState → Prop := fun st =>
      ∃ cur1 s1 env1 blks1 m1,
        Refines prog.tags baseEnv cur1 outer s1 env1 blks1 m1 ∧ Inv 0 s1 ∧
        st = .running (.stmt swStmt) env1 blks1 m1 s1.os (.loop none none swStmt false k)
    let R' : RunState → Prop := fun u => P u ∨ R u
    have hk' : ContOKGen prog cfg (fun Q' u => SafeUntil prog cfg ext Q' R' u) baseEnv Q retTy outer kp k :=
      hk.safeUntil_mono_R (fun _ => Or.inr)
    have hstep_p : ∀ st, P st → SafeNext prog cfg ext Q R' st := by
      rintro st ⟨cur1, s1, env1, blks1, m1, hr1, hinv1, rfl⟩
      have hkLoop : ContOKGen prog cfg (fun Q' u => SafeUntil prog cfg ext Q' R' u) baseEnv Q retTy outer
          { kp with normal := fun s3 => Inv 0 s3, onBreak := kp.normal, onContinue := fun _ => False }
          (.loop none none swStmt false k) := by
        refine ⟨hk'.retTy_eq, ?_, ?_, (fun _ _ _ _ _ _ hf => False.elim hf), ?_, ?_⟩
        · intro cur3 s3 env3 blks3 m3 hr3 hinv3
          exact SafeUntil.of_det_state rfl (SafeUntil.done (.inl ⟨cur3, s3, env3, blks3, m3, hr3, hinv3, rfl⟩))
        · intro cur3 s3 env3 blks3 m3 hr3 hb3
          exact ⟨env3, blks3, m3, k, rfl, hk'.normal cur3 s3 env3 blks3 m3 hr3 hb3⟩
        · intro cur3 s3 env3 blks3 m3 rv hr3 hret3
          unfold Sem.unwindReturn; exact hk'.onReturn cur3 s3 env3 blks3 m3 rv hr3 hret3
        · intro lbl cur3 s3 env3 blks3 m3 hr3 hg3
          unfold Sem.gotoInCont; rw [hnolbl lbl env3 blks3 _]
          exact hk'.onGoto lbl cur3 s3 env3 blks3 m3 hr3 hg3
      have hkSw : ContOKGen prog cfg (fun Q' u => SafeUntil prog cfg ext Q' R' u) baseEnv Q retTy outer
          kSw (.switchCont (.loop none none swStmt false k)) :=
        hkLoop.switchCont (hrules := WPRules.safeUntil prog cfg ext R')
      refine SafeNext.of_det_state rfl ?_
      refine vcExprR_sound_gen (WPRules.safeUntil prog cfg ext R') hcs_empty hr1
        (ModsOK.nil cur1 outer [] [])
        (hstep (.safe R') 0 kSw cur1 s1 env1 blks1 m1 ⟨rfl, hinv1⟩ rfl rfl rfl rfl hkSw hr1) ?_
      intro v vty s2 _ _ m2 mods2 hr2 _ ⟨k_int, iv, tgt, hvi, htgt, hrun⟩
      match v with
      | .int ik bv =>
        have hdet : Sem.stepDet prog cfg
            (.running (.expr (.ret (.rval (.int ik bv) vty) []) (.switchScrut body) mods2)
              env1 blks1 m2 s2.os (.loop none none swStmt false k)) =
            some (.next (.running (.stmt tgt) env1 blks1 m2 s2.os
              (.switchCont (.loop none none swStmt false k)))) := by
          unfold Sem.stepDet; simp [hvi, htgt]
        exact SafeUntil.of_det_state hdet (hrun cur1 env1 blks1 m2 hr2)
      | .null | .ptr _ _ | .fnPtr _ | .undef | .vaList _ | .void =>
        simp [Sem.valAsInt?] at hvi
    exact SafeUntil.of_det_state rfl
      (SafeUntil.loop_wf_unbounded ⟨cur, s, env, blks, m, hr, hinit, rfl⟩ hstep_p)

/-! ## 2. `do { ... } while (0)` Macro Annotation & Unwrapping -/

private def annLoopSpec : Option LoopAnn → (SymState → Nat → SymState → Prop) × (SymState → Nat)
  | some sp => (sp.inv, sp.meas)
  | none => ((fun _ _ _ => False), (fun _ => 0))

private def annLeafStmt (stkVars : List String) : CStmt → AnnStmt
  | .expr e => .expr e
  | .decl d => if stkVars.contains d.name then .stackDecl d else .decl d
  | .decls ds =>
    if ds.any (fun d => stkVars.contains d.name) then
      .mixedDecls (ds.map fun d => (d, stkVars.contains d.name))
    else .decls ds
  | .gotoStmt lbl => .gotoStmt lbl
  | .breakStmt => .breakStmt
  | .continueStmt => .continueStmt
  | .returnStmt val? => .returnStmt val?
  | .fallthrough => .fallthrough
  | .asmStmt vol tmpl outs ins => .asmStmt vol tmpl outs ins
  | _ => .nop

mutual
/-- Annotate `inflateBack` statements while recognizing `do { ... } while (0);` statement-macros
without consuming loop indices `li`. -/
def annotateInfbackAux (cfg : AnnConfig) (li ji : Nat) : CStmt → AnnStmt × Nat × Nat
  | .block ss => let (ss', l', j') := annotateInfbackListAux cfg li ji ss; (.block ss', l', j')
  | .ifStmt c t none =>
    let (t', l1, j1) := annotateInfbackAux cfg li (ji + 1) t
    (match cfg.joins ji with | some J => .ifJoin c t' none J | none => .ifStmt c t' none, l1, j1)
  | .ifStmt c t (some f) =>
    let (t', l1, j1) := annotateInfbackAux cfg li (ji + 1) t
    let (f', l2, j2) := annotateInfbackAux cfg l1 j1 f
    (match cfg.joins ji with | some J => .ifJoin c t' (some f') J | none => .ifStmt c t' (some f'), l2, j2)
  | .whileStmt c b =>
    let (b', l', j') := annotateInfbackAux cfg (li + 1) ji b; let (iv, ms) := annLoopSpec (cfg.loops li)
    (.whileLoop c b' iv ms, l', j')
  | .doWhileStmt b (.lit 0 ik sfx lb raw) =>
    let (b', l', j') := annotateInfbackAux cfg li ji b
    (.doWhileLoop b' (.lit 0 ik sfx lb raw) (fun s0 _ s1 => s1 = s0) (fun _ => 0), l', j')
  | .doWhileStmt b c =>
    let (b', l', j') := annotateInfbackAux cfg (li + 1) ji b; let (iv, ms) := annLoopSpec (cfg.loops li)
    (.doWhileLoop b' c iv ms, l', j')
  | .forStmt i? c? s? b =>
    let (b', l', j') := annotateInfbackAux cfg (li + 1) ji b; let (iv, ms) := annLoopSpec (cfg.loops li)
    (.forLoop i? c? s? b' iv ms, l', j')
  | .switchStmt sc b => let (b', l', j') := annotateInfbackAux cfg li ji b; (.switchStmt sc b', l', j')
  | .caseStmt v b => let (b', l', j') := annotateInfbackAux cfg li ji b; (.caseStmt v b', l', j')
  | .defaultStmt b => let (b', l', j') := annotateInfbackAux cfg li ji b; (.defaultStmt b', l', j')
  | .labelStmt l b => let (b', l', j') := annotateInfbackAux cfg li ji b; (.labelStmt l b', l', j')
  | s => (annLeafStmt cfg.stkVars s, li, ji)

def annotateInfbackListAux (cfg : AnnConfig) (li ji : Nat) :
    List CStmt → List AnnStmt × Nat × Nat
  | [] => ([], li, ji)
  | s :: ss =>
    let (s', li1, ji1) := annotateInfbackAux cfg li ji s
    let (ss', li2, ji2) := annotateInfbackListAux cfg li1 ji1 ss
    (s' :: ss', li2, ji2)
end

def annotateInfback (cfg : AnnConfig) (s : CStmt) : AnnStmt :=
  (annotateInfbackAux cfg 0 0 s).1

private theorem erase_annotateInfback_aux (cfg : AnnConfig) :
    (x : CStmt ⊕ List CStmt) →
      match x with
      | .inl s => ∀ li ji, (annotateInfbackAux cfg li ji s).1.erase = s
      | .inr ss => ∀ li ji, AnnStmt.eraseList (annotateInfbackListAux cfg li ji ss).1 = ss
  | .inl s => by
    intro li ji
    cases s with
    | nop | fallthrough | asmStmt _ _ _ _ | expr _ | gotoStmt _ | breakStmt | continueStmt | returnStmt _ => rfl
    | decl d => simp only [annotateInfbackAux, annLeafStmt]; split <;> rfl
    | decls ds =>
      simp only [annotateInfbackAux, annLeafStmt]; split
      · simp [AnnStmt.erase, List.map_map, Function.comp_def]
      · rfl
    | block ss =>
      simp only [annotateInfbackAux, AnnStmt.erase_block]
      exact congrArg CStmt.block (erase_annotateInfback_aux cfg (.inr ss) li ji)
    | ifStmt c t f? =>
      have ht := erase_annotateInfback_aux cfg (.inl t) li (ji + 1)
      cases f? with
      | none =>
        unfold annotateInfbackAux; dsimp only
        cases cfg.joins ji <;> simp [AnnStmt.erase, ht]
      | some f =>
        have hf := erase_annotateInfback_aux cfg (.inl f)
          (annotateInfbackAux cfg li (ji + 1) t).2.1 (annotateInfbackAux cfg li (ji + 1) t).2.2
        unfold annotateInfbackAux; dsimp only
        cases cfg.joins ji <;> simp [AnnStmt.erase, ht, hf]
    | whileStmt c b =>
      have hb := erase_annotateInfback_aux cfg (.inl b) (li + 1) ji
      unfold annotateInfbackAux; dsimp only [annLoopSpec]
      cases cfg.loops li <;> simp [AnnStmt.erase, hb]
    | doWhileStmt b c =>
      have hb0 := erase_annotateInfback_aux cfg (.inl b) li ji
      have hb1 := erase_annotateInfback_aux cfg (.inl b) (li + 1) ji
      have hgen : (∀ ik sfx lb raw, c ≠ .lit 0 ik sfx lb raw) →
          (annotateInfbackAux cfg li ji (.doWhileStmt b c)).1.erase = .doWhileStmt b c := by
        intro hnot
        have heq : annotateInfbackAux cfg li ji (.doWhileStmt b c) =
            let (b', l', j') := annotateInfbackAux cfg (li + 1) ji b
            let (iv, ms) := annLoopSpec (cfg.loops li)
            (.doWhileLoop b' c iv ms, l', j') := by
          cases c <;> try rfl
          rename_i v ik sfx lb raw
          rcases Decidable.em (v = 0) with rfl | hne
          · exact False.elim (hnot ik sfx lb raw rfl)
          · simp [annotateInfbackAux]
        rw [heq]; dsimp only [annLoopSpec]; cases cfg.loops li <;> simp [AnnStmt.erase, hb1]
      cases c with
      | lit v ik sfx lb raw =>
        rcases Decidable.em (v = 0) with rfl | hne
        · have heq0 : annotateInfbackAux cfg li ji (.doWhileStmt b (.lit 0 ik sfx lb raw)) =
              let (b', l', j') := annotateInfbackAux cfg li ji b
              (.doWhileLoop b' (.lit 0 ik sfx lb raw) (fun s0 _ s1 => s1 = s0) (fun _ => 0), l', j') := rfl
          rw [heq0]; simp [AnnStmt.erase, hb0]
        · exact hgen fun _ _ _ _ he => by injection he with hv0; exact hne hv0
      | _ => exact hgen fun _ _ _ _ he => by cases he
    | forStmt i? c? s? b =>
      have hb := erase_annotateInfback_aux cfg (.inl b) (li + 1) ji
      unfold annotateInfbackAux; dsimp only [annLoopSpec]
      cases cfg.loops li <;> simp [AnnStmt.erase, hb]
    | switchStmt sc b =>
      simp only [annotateInfbackAux, AnnStmt.erase_switchStmt]
      exact congrArg (CStmt.switchStmt sc) (erase_annotateInfback_aux cfg (.inl b) li ji)
    | caseStmt v b =>
      simp only [annotateInfbackAux, AnnStmt.erase_caseStmt]
      exact congrArg (CStmt.caseStmt v) (erase_annotateInfback_aux cfg (.inl b) li ji)
    | defaultStmt b =>
      simp only [annotateInfbackAux, AnnStmt.erase_defaultStmt]
      exact congrArg CStmt.defaultStmt (erase_annotateInfback_aux cfg (.inl b) li ji)
    | labelStmt l b =>
      simp only [annotateInfbackAux, AnnStmt.erase_labelStmt]
      exact congrArg (CStmt.labelStmt l) (erase_annotateInfback_aux cfg (.inl b) li ji)
  | .inr [] => fun _ _ => rfl
  | .inr (s :: ss) => by
    intro li ji
    have hs := erase_annotateInfback_aux cfg (.inl s) li ji
    have hss := erase_annotateInfback_aux cfg (.inr ss)
      (annotateInfbackAux cfg li ji s).2.1 (annotateInfbackAux cfg li ji s).2.2
    unfold annotateInfbackListAux
    simp [AnnStmt.eraseList, hs, hss]
  termination_by x => sizeOf x

theorem erase_annotateInfback (cfg : AnnConfig) (s : CStmt) :
    (annotateInfback cfg s).erase = s :=
  erase_annotateInfback_aux cfg (.inl s) 0 0

theorem erase_annotateInfbackList (cfg : AnnConfig) (li ji : Nat) (ss : List CStmt) :
    AnnStmt.eraseList (annotateInfbackListAux cfg li ji ss).1 = ss :=
  erase_annotateInfback_aux cfg (.inr ss) li ji

theorem exitBlock_same_len {s : SymState} {rLen sLen : Nat}
    (hr : s.regs.length = rLen) (hs : s.stack.length = sLen) :
    s.exitBlock rLen sLen = s := by
  cases s
  simp [SymState.exitBlock, hr, hs]

/-- Unwrap `do { ss } while (0);` statement-macro VCs directly to `vcStmtListGen` on `ss`. -/
theorem vcStmtGen_doWhileZero {strict : Bool} {prog : Prog} {cfg : PointerConfig}
    {contracts : ContractEnv} {baseEnv : Env} {retTy : CTy} {k : ContPost} {s : SymState}
    {hd : AnnStmt} {tl : List AnnStmt} {sfx : LitSuffix} {lb : LitRadix} {raw : Option String}
    (hnolbl : ∀ lbl, AnnStmt.annHasLabel lbl (.block (hd :: tl)) = false)
    (hvc : vcStmtListGen strict prog cfg contracts baseEnv retTy
      { normal := fun s' => s'.regs.length = s.regs.length ∧ s'.stack.length = s.stack.length ∧ k.normal s'
        onBreak := fun s' => s'.regs.length = s.regs.length ∧ s'.stack.length = s.stack.length ∧ k.normal s'
        onContinue := fun s' => s'.regs.length = s.regs.length ∧ s'.stack.length = s.stack.length ∧ k.normal s'
        onReturn := k.onReturn
        onGoto := fun lbl s' => s'.regs.length = s.regs.length ∧ s'.stack.length = s.stack.length ∧ k.onGoto lbl s' }
      s (hd :: tl)) :
    vcStmtGen strict prog cfg contracts baseEnv retTy k s
      (.doWhileLoop (.block (hd :: tl)) (.lit 0 .i32 sfx lb raw)
        (fun s0 _ s1 => s1 = s0) (fun _ => 0)) := by
  have hafter : ∀ n s2, k.normal s2 →
      vcExprR prog cfg contracts baseEnv s2 [] [] (.lit 0 .i32 sfx lb raw) fun vc _ s3 _ _ =>
        vcBranch vc
          (if strict then (0 : Nat) < n ∧ s3 = s else s3 = s)
          (k.normal s3) := by
    intro _ s2 hn
    unfold vcExprR vcBranch vcTruthy Sem.ofIntCast
    exact ⟨fun hne => absurd rfl hne, fun _ => hn⟩
  unfold vcStmtGen
  refine ⟨by cases strict <;> rfl, fun n s1 hinv => ?_⟩
  have hs1 : s1 = s := by cases strict <;> simp_all
  subst s1
  unfold vcStmtGen
  refine vcStmtListGen_mono (k1 := {
      normal := fun s' => s'.regs.length = s.regs.length ∧ s'.stack.length = s.stack.length ∧ k.normal s'
      onBreak := fun s' => s'.regs.length = s.regs.length ∧ s'.stack.length = s.stack.length ∧ k.normal s'
      onContinue := fun s' => s'.regs.length = s.regs.length ∧ s'.stack.length = s.stack.length ∧ k.normal s'
      onReturn := k.onReturn
      onGoto := fun lbl s' => s'.regs.length = s.regs.length ∧ s'.stack.length = s.stack.length ∧ k.onGoto lbl s' })
    ?_ hvc
  refine ⟨?_, ?_, ?_, fun _ _ _ h => h, ?_⟩
  · intro s' ⟨hr, hs, hn⟩; dsimp only
    rw [exitBlock_same_len hr hs]
    exact hafter n s' hn
  · intro s' ⟨hr, hs, hn⟩; dsimp only; rwa [exitBlock_same_len hr hs]
  · intro s' ⟨hr, hs, hn⟩; dsimp only
    rw [exitBlock_same_len hr hs]
    exact hafter n s' hn
  · intro lbl s' ⟨hr, hs, hg⟩; dsimp only
    rw [exitBlock_same_len hr hs]
    exact ⟨hnolbl lbl, hg⟩

/-! ## 3. Callback Preservation & `Infback` Callback `CallSafeSpec`s -/

abbrev u8ConstPtrTy : CTy := .ptr (.const_ (.int .u8))
abbrev inNextPtrTy : CTy := .ptr (.int .u8)
abbrev strmParamTy : CTy := .typedef "z_streamp" (.ptr (.typedef "z_stream" (.structTy "z_stream_s")))
abbrev infStatePtrTy : CTy := .ptr (.structTy "inflate_state")
abbrev inFuncParamTy : CTy :=
  .typedef "in_func" (.fnPtr (.int .u32) [.ptr .void, .ptr inNextPtrTy] false)
abbrev outFuncParamTy : CTy :=
  .typedef "out_func" (.fnPtr (.int .i32) [.ptr .void, .ptr (.int .u8), .int .u32] false)

def InfbackInPre (tags : TypeEnv) (sb : BlockId) (soff : Int64) (ibw : InflateBackWitness)
    (m : Mem) (_os : OSState) (args : List Val) : Prop :=
  ∃ op nb, args = [op, .ptr nb 0] ∧
    Writable m (.ptr nb 0) 8 ∧
    (m.blocks sb).isSome = true ∧
    readField? tags m (.ptr sb soff) "z_stream_s" "state" = some (.ptr ibw.stBid 0) ∧
    (m.blocks ibw.stBid).isSome = true ∧
    readField? tags m (.ptr ibw.stBid 0) "inflate_state" "window" = some (.ptr ibw.winBid ibw.winOff)

/-! ## 4. `PrefixCodeTable`, Strengthened Call Posts, `InfbackCtx`, and `InfbackFrame` -/

/-- Stride-`2^b` prefix consistency on `.bits` across a `2^W`-entry Huffman table slice:
any two indices sharing the low `bi` bits (`j % 2^bi = i % 2^bi`) have `bj ≤ bi`. -/
def SubtableBitsPrefix (tags : TypeEnv) (m : Mem) (tb : BlockId) (baseOff : Int64) (W : Nat) : Prop :=
  ∀ (i : Nat), i < 2 ^ W → ∀ (j : Nat), j < 2 ^ W → ∀ bi bj : BitVec 8,
    Sem.readVal tags m tb (Int64.ofInt (baseOff.toInt + 4 * i + 1)) (.int .u8) = some (.int .u8 bi) →
    Sem.readVal tags m tb (Int64.ofInt (baseOff.toInt + 4 * j + 1)) (.int .u8) = some (.int .u8 bj) →
    j % 2 ^ bi.toNat = i % 2 ^ bi.toNat →
    bj.toNat ≤ bi.toNat

/-- Prefix-replicated `.bits` across the root slice (`2^root`) and every subtable slice linked
from a root entry (`op ≠ 0`, `op & 16 = 0`, `op & 64 = 0`). -/
def TableBitsPrefix (tags : TypeEnv) (m : Mem) (p : Val) (root count : Nat) : Prop :=
  ∃ tb toff, p = .ptr tb toff ∧
    SubtableBitsPrefix tags m tb toff root ∧
    ∀ (r : Nat), r < 2 ^ root → ∀ (op bits : BitVec 8) (val : BitVec 16),
      Sem.readVal tags m tb (Int64.ofInt (toff.toInt + 4 * r)) (.int .u8) = some (.int .u8 op) →
      Sem.readVal tags m tb (Int64.ofInt (toff.toInt + 4 * r + 1)) (.int .u8) = some (.int .u8 bits) →
      Sem.readVal tags m tb (Int64.ofInt (toff.toInt + 4 * r + 2)) (.int .u16) = some (.int .u16 val) →
      op.toNat &&& 16 = 0 → op.toNat &&& 64 = 0 → op.toNat ≠ 0 →
      val.toNat + 2 ^ op.toNat ≤ count →
      SubtableBitsPrefix tags m tb (Int64.ofInt (toff.toInt + 4 * val.toNat)) op.toNat

/-- `CodeTableValid` paired with root and subtable `.bits` prefix consistency. -/
def PrefixCodeTable (tags : TypeEnv) (m : Mem) (p : Val) (root count : Nat) (isDist : Bool) : Prop :=
  CodeTableValid tags m p root count isDist ∧ TableBitsPrefix tags m p root count

/-- `FrozenInflateFastPost` strengthened with `hold' < 2 ^ bits'` (`leave:` masks `hold &= (1U << bits) - 1`). -/
def InfbackFastPost (prog : Prog) (gEnv : Env) (m0 : Mem) (os0 : OSState)
    (m : Mem) (os : OSState) (args : List Val) (rv : Val) (m' : Mem) (os' : OSState) : Prop :=
  FrozenInflateFastPost prog gEnv m0 os0 m os args rv m' os' ∧
  ∀ strmPtr start stPtr,
    args = [strmPtr, start] →
    readField? prog.tags m strmPtr "z_stream_s" "state" = some stPtr →
    ∃ bits' hold',
      readNatField? prog.tags m' stPtr "inflate_state" "bits" = some bits' ∧
      readNatField? prog.tags m' stPtr "inflate_state" "hold" = some hold' ∧
      hold' < 2 ^ bits'

/-- `FrozenInflateTablePost` strengthened with `TableBitsPrefix` on success (`r.toInt = 0`). -/
def InfbackTablePost (prog : Prog) (gEnv : Env) (m0 : Mem) (os0 : OSState)
    (m : Mem) (os : OSState) (args : List Val) (rv : Val) (m' : Mem) (os' : OSState) : Prop :=
  FrozenInflateTablePost prog gEnv m0 os0 m os args rv m' os' ∧
  ∀ (r : BitVec 32) (tc cv lp wp : Val) (tpb bpb tb : BlockId) (tpo bpo toff newOff : Int64)
    (root' : BitVec 32) (used : Nat),
    rv = .int .i32 r → r.toInt = 0 →
    args = [tc, lp, cv, .ptr tpb tpo, .ptr bpb bpo, wp] →
    Sem.readVal prog.tags m tpb tpo huffCodeCTy.ptr = some (.ptr tb toff) →
    Sem.readVal prog.tags m' tpb tpo huffCodeCTy.ptr = some (.ptr tb newOff) →
    Sem.readVal prog.tags m' bpb bpo (.int .u32) = some (.int .u32 root') →
    newOff.toInt = toff.toInt + 4 * used →
    TableBitsPrefix prog.tags m' (.ptr tb toff) root'.toNat used

end Zlib.Proof.Infback
