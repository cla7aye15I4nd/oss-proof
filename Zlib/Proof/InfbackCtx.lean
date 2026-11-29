import Zlib.Proof.InfbackInit
import Zlib.Proof.FrozenSpecs

/-!
# `Zlib.Proof.InfbackCtx` — Context, Dual-Mode Combinators, Frame, and Macro VCs for `inflateBack`
-/

namespace Zlib.Proof.Infback

open C99 C99.Sem C99.Proof C99.Proof.VCGen Zlib.Spec Zlib.Infback Zlib.Proof Zlib.Proof.InfbackInit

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
    | nop | expr _ | gotoStmt _ | breakStmt | continueStmt | returnStmt _ => rfl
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
abbrev strmParamTy : CTy := .typedef "z_streamp" (.ptr (.typedef "z_stream" (.structTy "z_stream_s")))
abbrev infStatePtrTy : CTy := .ptr (.structTy "inflate_state")
abbrev inFuncParamTy : CTy :=
  .typedef "in_func" (.fnPtr (.int .u32) [.ptr .void, .ptr u8ConstPtrTy] false)
abbrev outFuncParamTy : CTy :=
  .typedef "out_func" (.fnPtr (.int .i32) [.ptr .void, .ptr (.int .u8), .int .u32] false)

/-- Under `Goal.libz_safety`'s universally quantified `hcb`, **every** callback call
(`in_func` or `out_func`) preserves every pre-existing block in `m`. -/
theorem safeUserCallbacks_preserves_some {tags : TypeEnv} {m0 : Mem}
    {userWrite : BlockSet} {userExt : ExtHandler}
    (hcb : ∀ v0 owned0, DisjointSets owned0 userWrite →
      SafeUserCallbacks tags m0 v0 owned0 userWrite userExt)
    {sym : String} {args : List Val} {m m' : Mem} {os os' : OSState} {ret : Val}
    (hext : userExt sym args m os (.ok ret m' os'))
    {b : BlockId} (hsome : (m.blocks b).isSome = true) :
    m'.blocks b = m.blocks b := by
  let v0 : ClientView := { streams := [(b, .deflate)], gzFiles := [] }
  have hs0 := hcb v0 (fun _ => False) (fun _ ⟨hf, _⟩ => hf)
  have hfp := ((hs0.2 sym args m os (.ok ret m' os') hext).2 ret m' os' rfl).2.2.1
  exact hfp.1 b hsome (fun ha => ha.2.1 .deflate (List.mem_singleton.mpr rfl))

/-- Under `hcb`, every newly allocated block across any callback is `.global .ro`. -/
theorem safeUserCallbacks_new_global_ro {_tags : TypeEnv} {m0 : Mem}
    {userWrite : BlockSet} {userExt : ExtHandler}
    (hcb : ∀ v0 owned0, DisjointSets owned0 userWrite →
      SafeUserCallbacks _tags m0 v0 owned0 userWrite userExt)
    {sym : String} {args : List Val} {m m' : Mem} {os os' : OSState} {ret : Val}
    (hext : userExt sym args m os (.ok ret m' os'))
    {b : BlockId} {blk : Block} (hnone : m.blocks b = none) (hsome : m'.blocks b = some blk) :
    blk.kind = .global ∧ blk.perm = .ro := by
  let v0 : ClientView := { streams := [(b, .deflate)], gzFiles := [] }
  have hs0 := hcb v0 (fun _ => False) (fun _ ⟨hf, _⟩ => hf)
  have hfp := ((hs0.2 sym args m os (.ok ret m' os') hext).2 ret m' os' rfl).2.2.1
  exact hfp.2 b blk hnone hsome (fun ha => ha.2.1 .deflate (List.mem_singleton.mpr rfl))

def InfbackInPre (tags : TypeEnv) (sb : BlockId) (ibw : InflateBackWitness)
    (m : Mem) (_os : OSState) (args : List Val) : Prop :=
  ∃ op nb, args = [op, .ptr nb 0] ∧
    Writable m (.ptr nb 0) 8 ∧
    (m.blocks sb).isSome = true ∧
    readField? tags m (.ptr sb 0) "z_stream_s" "state" = some (.ptr ibw.stBid 0) ∧
    (m.blocks ibw.stBid).isSome = true ∧
    readField? tags m (.ptr ibw.stBid 0) "inflate_state" "window" = some (.ptr ibw.winBid ibw.winOff)

def InfbackInPost (_tags : TypeEnv) (sb : BlockId) (ibw : InflateBackWitness)
    (m : Mem) (os : OSState) (args : List Val) (ret : Val) (m' : Mem) (os' : OSState) : Prop :=
  ∃ op nb avail,
    args = [op, .ptr nb 0] ∧
    ret = .int .u32 avail ∧
    os'.errnoBlk = os.errnoBlk ∧
    os'.strerrorBlk = os.strerrorBlk ∧
    m.nextBlock ≤ m'.nextBlock ∧
    (∀ b, (m.blocks b).isSome = true → m'.blocks b = m.blocks b) ∧
    (∀ b blk, m.blocks b = none → m'.blocks b = some blk → blk.kind = .global ∧ blk.perm = .ro) ∧
    (avail.toNat = 0 ∨ ∃ bs pb po,
      m'.readBytes nb 0 8 = some bs ∧
      Mem.decodePtr bs = some (.ptr pb po) ∧
      Readable m' (.ptr pb po) avail.toNat ∧
      pb ≠ ibw.winBid ∧ pb ≠ sb ∧ pb ≠ ibw.stBid ∧
      (∀ blk, m'.blocks pb = some blk → blk.kind ≠ .stack)) ∧
    (∀ k, os.readBudget = some k → ∃ k', os'.readBudget = some k' ∧ (avail.toNat > 0 → k' < k))

private theorem infbackIn_pre_mono {tags : TypeEnv} {sb : BlockId} {ibw : InflateBackWitness}
    {m_clean m : Mem} {os : OSState} {args : List Val} (bs : List BlockId)
    (_hle : m_clean.nextBlock ≤ m.nextBlock)
    (habs : ∀ b ∈ bs, m_clean.blocks b = none)
    (hag : ∀ b, b ∉ bs → m.blocks b = m_clean.blocks b)
    (_hlt : ∀ b ∈ bs, b < m.nextBlock)
    (_hstk : ∀ b ∈ bs, ∃ blk, m.blocks b = some blk ∧ blk.kind = .stack)
    (hpre : InfbackInPre tags sb ibw m_clean os args) :
    InfbackInPre tags sb ibw m os args := by
  rcases hpre with ⟨op, nb, rfl, ⟨_, _, nblk, hinj, hnb, hnp, hnin⟩, hsb, hrf_st, hst, hrf_win⟩
  cases hinj
  have hslot : StackSlotExt bs m_clean m := ⟨_hle, habs, hag, _hlt, _hstk⟩
  have hsb_eq : m.blocks sb = m_clean.blocks sb :=
    hag sb (hslot.not_mem_of_isSome hsb)
  have hst_eq : m.blocks ibw.stBid = m_clean.blocks ibw.stBid :=
    hag ibw.stBid (hslot.not_mem_of_isSome hst)
  exact ⟨op, nb, rfl, ⟨nb, 0, nblk, rfl, hslot.blocks_eq_of_some hnb, hnp, hnin⟩,
    hsb_eq ▸ hsb, by rwa [readField?_congr_block tags hsb_eq],
    hst_eq ▸ hst, by rwa [readField?_congr_block tags hst_eq]⟩

private theorem infbackIn_post_stack {tags : TypeEnv} {sb : BlockId} {ibw : InflateBackWitness}
    {m_clean m m' : Mem} {os os' : OSState} {args : List Val} {rv : Val} (bs : List BlockId)
    (_hle : m_clean.nextBlock ≤ m.nextBlock)
    (_habs : ∀ b ∈ bs, m_clean.blocks b = none)
    (_hag : ∀ b, b ∉ bs → m.blocks b = m_clean.blocks b)
    (_hlt : ∀ b ∈ bs, b < m.nextBlock)
    (_hstk : ∀ b ∈ bs, ∃ blk, m.blocks b = some blk ∧ blk.kind = .stack)
    (_hpre : InfbackInPre tags sb ibw m_clean os args)
    (hpost : InfbackInPost tags sb ibw m os args rv m' os') :
    m.nextBlock ≤ m'.nextBlock ∧
    (∀ b ∈ bs, ∀ blk, m.blocks b = some blk → blk.kind = .stack → m'.blocks b = some blk) ∧
    (∀ b blk, m.blocks b = some blk → blk.kind = .stack →
      ∃ blk', m'.blocks b = some blk' ∧ blk'.kind = .stack) := by
  rcases hpost with ⟨_, _, _, _, _, _, _, hnext, hpres, _, _, _⟩
  exact ⟨hnext, fun b _ blk hb _ => (hpres b (by simp [hb])).trans hb,
    fun b blk hb hk => ⟨blk, (hpres b (by simp [hb])).trans hb, hk⟩⟩

private theorem infbackIn_post_drop {tags : TypeEnv} {sb : BlockId} {ibw : InflateBackWitness}
    {m_clean m m_after : Mem} {os os' : OSState} {args : List Val} {rv : Val} (bs : List BlockId)
    (hle : m_clean.nextBlock ≤ m.nextBlock)
    (habs : ∀ b ∈ bs, m_clean.blocks b = none)
    (hag : ∀ b, b ∉ bs → m.blocks b = m_clean.blocks b)
    (_hlt : ∀ b ∈ bs, b < m.nextBlock)
    (hstk : ∀ b ∈ bs, ∃ blk, m.blocks b = some blk ∧ blk.kind = .stack)
    (hpre : InfbackInPre tags sb ibw m_clean os args)
    (hpost : InfbackInPost tags sb ibw m os args rv m_after os') :
    InfbackInPost tags sb ibw m_clean os args rv (dropBlks m_after bs) os' := by
  rcases hpre with ⟨_, nb0, hargs0, ⟨_, _, nblk0, hinj0, hnb0, _⟩, _⟩
  cases hinj0
  rcases hpost with ⟨op, nb, avail, hargs, rfl, herr, hstr, hnext, hpres, hnew, hbuf, hbud⟩
  rw [hargs] at hargs0; injection hargs0 with _ htl; injection htl with hpt; injection hpt with hnb_eq; subst nb0
  have hnb_not : nb ∉ bs := fun hm => by rw [habs nb hm] at hnb0; cases hnb0
  refine ⟨op, nb, avail, hargs, rfl, herr, hstr, Nat.le_trans hle hnext, ?_, ?_, ?_, hbud⟩
  · intro b hsome
    have hb_not : b ∉ bs := fun hm => by rw [habs b hm] at hsome; cases hsome
    rw [dropBlks_blocks_not_mem m_after bs hb_not, hpres b (by rw [hag b hb_not]; exact hsome), hag b hb_not]
  · intro b blk hnone hsome
    by_cases hm : b ∈ bs
    · simp [dropBlks, hm] at hsome
    · rw [dropBlks_blocks_not_mem m_after bs hm] at hsome
      exact hnew b blk (by rw [hag b hm]; exact hnone) hsome
  · refine hbuf.imp id ?_
    rintro ⟨rbs, pb, po, hrd, hdec, ⟨_, _, pblk, hinj_p, hpblk, hpin, hpconc⟩, hne1, hne2, hne3, hnstk⟩
    cases hinj_p
    have hpb_not : pb ∉ bs := by
      intro hm
      obtain ⟨sblk, hsblk, hsk⟩ := hstk pb hm
      exact hnstk sblk ((hpres pb (by simp [hsblk])).trans hsblk) hsk
    have hnb_rd : (dropBlks m_after bs).readBytes nb 0 8 = m_after.readBytes nb 0 8 := by
      unfold Mem.readBytes; rw [dropBlks_blocks_not_mem m_after bs hnb_not]
    have hpb_eq : (dropBlks m_after bs).blocks pb = m_after.blocks pb :=
      dropBlks_blocks_not_mem m_after bs hpb_not
    exact ⟨rbs, pb, po, hnb_rd ▸ hrd, hdec,
      ⟨pb, po, pblk, rfl, hpb_eq ▸ hpblk, hpin, hpconc⟩,
      hne1, hne2, hne3, fun blk hb => hnstk blk (hpb_eq ▸ hb)⟩

private theorem infbackIn_extract_post {prog : Prog} {m0 : Mem} {v : ClientView}
    {owned userWrite : BlockSet} {userExt : ExtHandler} {sb : BlockId} {ibw : InflateBackWitness}
    (hsafe : SafeUserCallbacks prog.tags m0 v owned userWrite userExt)
    (hcb : ∀ v0 owned0, DisjointSets owned0 userWrite →
      SafeUserCallbacks prog.tags m0 v0 owned0 userWrite userExt)
    (hhas : (sb, .inflateBack) ∈ v.streams) (hown_st : owned ibw.stBid)
    {sym : String} {m m' : Mem} {os os' : OSState} {args : List Val} {ret : Val}
    (hpre : InfbackInPre prog.tags sb ibw m os args)
    (hext : match args with | [op, .ptr nb 0] => userExt sym [op, .ptr nb 0] m os (.ok ret m' os') | _ => False) :
    InfbackInPost prog.tags sb ibw m os args ret m' os' := by
  rcases hpre with ⟨op, nb, rfl, _, hsb, hrf_st, hst, hrf_win⟩
  obtain ⟨avail, rfl, hbuf, hbud⟩ := safeUserCallbacks_inFunc hsafe hext
  have hfp := safeUserCallbacks_framePreserved hsafe hext
  have hstk := safeUserCallbacks_stackPost hsafe hext
  have hpres : ∀ b, (m.blocks b).isSome = true → m'.blocks b = m.blocks b :=
    fun b hb => safeUserCallbacks_preserves_some hcb hext hb
  have hnew : ∀ b blk, m.blocks b = none → m'.blocks b = some blk → blk.kind = .global ∧ blk.perm = .ro :=
    fun b blk hn hs => safeUserCallbacks_new_global_ro hcb hext hn hs
  refine ⟨op, nb, avail, rfl, rfl, hfp.1, hfp.2.1, hstk.1, hpres, hnew, hbuf.imp id ?_, hbud⟩
  rintro ⟨bs, pb, po, hrd, hdec, hrd_pb, hnprot, hnv, hwin, hnstk⟩
  have hrf_st' : readField? prog.tags m' (.ptr sb 0) "z_stream_s" "state" = some (.ptr ibw.stBid 0) := by
    rwa [readField?_congr_block prog.tags (hpres sb hsb)]
  have hrf_win' : readField? prog.tags m' (.ptr ibw.stBid 0) "inflate_state" "window" =
      some (.ptr ibw.winBid ibw.winOff) := by
    rwa [readField?_congr_block prog.tags (hpres ibw.stBid hst)]
  have hne_win : pb ≠ ibw.winBid := by
    intro heq; subst heq
    have hw := hwin sb hhas
    simp [hrf_st', hrf_win', PtrBlock] at hw
  have hne_sb : pb ≠ sb := fun heq => hnv .inflateBack (heq ▸ hhas)
  have hne_st : pb ≠ ibw.stBid := fun heq => hnprot (Or.inl (heq ▸ hown_st))
  exact ⟨bs, pb, po, hrd, hdec, hrd_pb, hne_win, hne_sb, hne_st, hnstk⟩

private theorem infbackIn_sound_safe {prog : Prog} {m0 : Mem} {v : ClientView}
    {owned userWrite : BlockSet} {userExt : ExtHandler} {sb : BlockId} {ibw : InflateBackWitness}
    (sym : String) (hnfn : prog.fns sym = none) (hnl : sym ≠ "LSEEK")
    (hnstd : isStdLibcSym sym = false)
    (hsafe : SafeUserCallbacks prog.tags m0 v owned userWrite userExt)
    (hcb : ∀ v0 owned0, DisjointSets owned0 userWrite →
      SafeUserCallbacks prog.tags m0 v0 owned0 userWrite userExt)
    (hhas : (sb, .inflateBack) ∈ v.streams) (hown_st : owned ibw.stBid) :
    ∀ {s : RunState} {fnTy : CTy} {ptys : List CTy} {argVals : List (Val × CTy)} {args : List Val}
      {fs : List ExprFrame} {ctx : ExprCtx} {env : Env} {blks : List BlockId}
      {m : Mem} {os : OSState} {k : Cont} {Q : Val → Mem → OSState → Prop} {R : RunState → Prop},
      Sem.stepDet prog zlibPointerConfig s = some (.callFn sym fnTy argVals fs ctx env blks m os k) →
      fnTy.unqual = .fnPtr (.int .u32) ptys false →
      ptys.map CTy.unqual = ([.ptr .void, .ptr u8ConstPtrTy] : List CTy).map CTy.unqual →
      Sem.coerceCallArgs m [.ptr .void, .ptr u8ConstPtrTy] false argVals = some args →
      InfbackInPre prog.tags sb ibw m os args →
      (∀ rv m' os', InfbackInPost prog.tags sb ibw m os args rv m' os' →
        SafeUntil prog zlibPointerConfig (zlibExt userExt) Q R
          (.running (.expr (.ret (.rval rv (.int .u32)) fs) ctx []) env blks m' os' k)) →
      SafeUntil prog zlibPointerConfig (zlibExt userExt) Q R s := by
  intro s fnTy ptys argVals args fs ctx env blks m os k Q R hd hsig hptys hco hpre hcont
  have hpre0 := hpre
  rcases hpre with ⟨op, nb, rfl, _⟩
  have hze : zlibExt userExt sym = userExt sym := zlibExt_userExt hnl hnstd
  have hnoub : ¬ zlibExt userExt sym [op, .ptr nb 0] m os .ub := by
    rw [hze]; exact fun hub => (hsafe.2 sym [op, .ptr nb 0] m os .ub hub).1 rfl
  have hco' : Sem.coerceCallArgs m ptys false argVals = some [op, .ptr nb 0] :=
    (Refines.coerceCallArgs_of_map_unqual hptys).trans hco
  refine SafeUntil.of_call_ext hd hnfn hsig hco' hnoub ?_
  intro ret m' os' he; rw [hze] at he
  exact hcont ret m' os' (infbackIn_extract_post hsafe hcb hhas hown_st hpre0 he)

private theorem infbackIn_sound_term {prog : Prog} {m0 : Mem} {v : ClientView}
    {owned userWrite : BlockSet} {userExt : ExtHandler} {sb : BlockId} {ibw : InflateBackWitness}
    (sym : String) (hnfn : prog.fns sym = none) (hnl : sym ≠ "LSEEK")
    (hnstd : isStdLibcSym sym = false)
    (hsafe : SafeUserCallbacks prog.tags m0 v owned userWrite userExt)
    (hcb : ∀ v0 owned0, DisjointSets owned0 userWrite →
      SafeUserCallbacks prog.tags m0 v0 owned0 userWrite userExt)
    (hhas : (sb, .inflateBack) ∈ v.streams) (hown_st : owned ibw.stBid) :
    ∀ {s : RunState} {fnTy : CTy} {ptys : List CTy} {argVals : List (Val × CTy)} {args : List Val}
      {fs : List ExprFrame} {ctx : ExprCtx} {env : Env} {blks : List BlockId}
      {m : Mem} {os : OSState} {k : Cont} {Q : Val → Mem → OSState → Prop},
      os.readBudget.isSome = true →
      Sem.stepDet prog zlibPointerConfig s = some (.callFn sym fnTy argVals fs ctx env blks m os k) →
      fnTy.unqual = .fnPtr (.int .u32) ptys false →
      ptys.map CTy.unqual = ([.ptr .void, .ptr u8ConstPtrTy] : List CTy).map CTy.unqual →
      Sem.coerceCallArgs m [.ptr .void, .ptr u8ConstPtrTy] false argVals = some args →
      InfbackInPre prog.tags sb ibw m os args →
      (∀ rv m' os', InfbackInPost prog.tags sb ibw m os args rv m' os' →
        WPTerm prog zlibPointerConfig (zlibExt userExt) Q
          (.running (.expr (.ret (.rval rv (.int .u32)) fs) ctx []) env blks m' os' k)) →
      WPTerm prog zlibPointerConfig (zlibExt userExt) Q s := by
  intro s fnTy ptys argVals args fs ctx env blks m os k Q hbud hd hsig hptys hco hpre hcont
  have hpre0 := hpre
  rcases hpre with ⟨op, nb, rfl, _⟩
  have hze : zlibExt userExt sym = userExt sym := zlibExt_userExt hnl hnstd
  have hnoub : ¬ zlibExt userExt sym [op, .ptr nb 0] m os .ub := by
    rw [hze]; exact fun hub => (hsafe.2 sym [op, .ptr nb 0] m os .ub hub).1 rfl
  have hco' : Sem.coerceCallArgs m ptys false argVals = some [op, .ptr nb 0] :=
    (Refines.coerceCallArgs_of_map_unqual hptys).trans hco
  obtain ⟨ret0, m0', os0', hex0⟩ := hsafe.1 sym [op, .ptr nb 0] m os (by simpa using hbud) (Or.inl rfl)
  refine WPTerm.of_call_ext hd hnfn hsig hco' ⟨ret0, m0', os0', by rw [hze]; exact hex0⟩ hnoub ?_
  intro ret m' os' he; rw [hze] at he
  exact hcont ret m' os' (infbackIn_extract_post hsafe hcb hhas hown_st hpre0 he)

def infbackInCallbackSpec {prog : Prog} {m0 : Mem} {v : ClientView}
    {owned userWrite : BlockSet} {userExt : ExtHandler} {sb : BlockId} {ibw : InflateBackWitness}
    (sym : String) (hnfn : prog.fns sym = none) (hnl : sym ≠ "LSEEK")
    (hnstd : isStdLibcSym sym = false)
    (hsafe : SafeUserCallbacks prog.tags m0 v owned userWrite userExt)
    (hcb : ∀ v0 owned0, DisjointSets owned0 userWrite →
      SafeUserCallbacks prog.tags m0 v0 owned0 userWrite userExt)
    (hhas : (sb, .inflateBack) ∈ v.streams) (hown_st : owned ibw.stBid) :
    C99.Proof.VCGen.CallSafeSpec prog zlibPointerConfig (zlibExt userExt) where
  sym := sym
  paramTys := [.ptr .void, .ptr u8ConstPtrTy]
  retTy := .int .u32
  variadic := false
  pre := InfbackInPre prog.tags sb ibw
  post := InfbackInPost prog.tags sb ibw
  pre_mono := infbackIn_pre_mono
  post_stack := infbackIn_post_stack
  post_drop := infbackIn_post_drop
  sound_safe := infbackIn_sound_safe sym hnfn hnl hnstd hsafe hcb hhas hown_st
  sound_term := infbackIn_sound_term sym hnfn hnl hnstd hsafe hcb hhas hown_st

def InfbackOutPre (_m : Mem) (_os : OSState) (args : List Val) : Prop :=
  ∃ op buf len, args = [op, buf, .int .u32 len]

def InfbackOutPost (m : Mem) (os : OSState) (args : List Val) (ret : Val) (m' : Mem) (os' : OSState) : Prop :=
  ∃ op buf len r,
    args = [op, buf, .int .u32 len] ∧
    ret = .int .i32 r ∧
    os'.errnoBlk = os.errnoBlk ∧
    os'.strerrorBlk = os.strerrorBlk ∧
    os'.readBudget = os.readBudget ∧
    m.nextBlock ≤ m'.nextBlock ∧
    (∀ b, (m.blocks b).isSome = true → m'.blocks b = m.blocks b) ∧
    (∀ b blk, m.blocks b = none → m'.blocks b = some blk → blk.kind = .global ∧ blk.perm = .ro)

private theorem infbackOut_post_drop {m_clean m m_after : Mem} {os os' : OSState}
    {args : List Val} {rv : Val} (bs : List BlockId)
    (hle : m_clean.nextBlock ≤ m.nextBlock)
    (habs : ∀ b ∈ bs, m_clean.blocks b = none)
    (hag : ∀ b, b ∉ bs → m.blocks b = m_clean.blocks b)
    (_hlt : ∀ b ∈ bs, b < m.nextBlock)
    (_hstk : ∀ b ∈ bs, ∃ blk, m.blocks b = some blk ∧ blk.kind = .stack)
    (_hpre : InfbackOutPre m_clean os args)
    (hpost : InfbackOutPost m os args rv m_after os') :
    InfbackOutPost m_clean os args rv (dropBlks m_after bs) os' := by
  rcases hpost with ⟨op, buf, len, r, rfl, rfl, herr, hstr, hbud, hnext, hpres, hnew⟩
  refine ⟨op, buf, len, r, rfl, rfl, herr, hstr, hbud, Nat.le_trans hle hnext, ?_, ?_⟩
  · intro b hsome
    have hb_not : b ∉ bs := fun hm => by rw [habs b hm] at hsome; cases hsome
    rw [dropBlks_blocks_not_mem m_after bs hb_not, hpres b (by rw [hag b hb_not]; exact hsome), hag b hb_not]
  · intro b blk hnone hsome
    by_cases hm : b ∈ bs
    · simp [dropBlks, hm] at hsome
    · rw [dropBlks_blocks_not_mem m_after bs hm] at hsome
      exact hnew b blk (by rw [hag b hm]; exact hnone) hsome

private theorem infbackOut_sound_safe {prog : Prog} {m0 : Mem} {v : ClientView}
    {owned userWrite : BlockSet} {userExt : ExtHandler}
    (sym : String) (hnfn : prog.fns sym = none) (hnl : sym ≠ "LSEEK")
    (hnstd : isStdLibcSym sym = false)
    (hsafe : SafeUserCallbacks prog.tags m0 v owned userWrite userExt)
    (hcb : ∀ v0 owned0, DisjointSets owned0 userWrite →
      SafeUserCallbacks prog.tags m0 v0 owned0 userWrite userExt) :
    ∀ {s : RunState} {fnTy : CTy} {ptys : List CTy} {argVals : List (Val × CTy)} {args : List Val}
      {fs : List ExprFrame} {ctx : ExprCtx} {env : Env} {blks : List BlockId}
      {m : Mem} {os : OSState} {k : Cont} {Q : Val → Mem → OSState → Prop} {R : RunState → Prop},
      Sem.stepDet prog zlibPointerConfig s = some (.callFn sym fnTy argVals fs ctx env blks m os k) →
      fnTy.unqual = .fnPtr (.int .i32) ptys false →
      ptys.map CTy.unqual = ([.ptr .void, .ptr (.int .u8), .int .u32] : List CTy).map CTy.unqual →
      Sem.coerceCallArgs m [.ptr .void, .ptr (.int .u8), .int .u32] false argVals = some args →
      InfbackOutPre m os args →
      (∀ rv m' os', InfbackOutPost m os args rv m' os' →
        SafeUntil prog zlibPointerConfig (zlibExt userExt) Q R
          (.running (.expr (.ret (.rval rv (.int .i32)) fs) ctx []) env blks m' os' k)) →
      SafeUntil prog zlibPointerConfig (zlibExt userExt) Q R s := by
  intro s fnTy ptys argVals args fs ctx env blks m os k Q R hd hsig hptys hco hpre hcont
  rcases hpre with ⟨op, buf, len, rfl⟩
  have hze : zlibExt userExt sym = userExt sym := zlibExt_userExt hnl hnstd
  have hnoub : ¬ zlibExt userExt sym [op, buf, .int .u32 len] m os .ub := by
    rw [hze]; exact fun hub => (hsafe.2 sym [op, buf, .int .u32 len] m os .ub hub).1 rfl
  have hco' : Sem.coerceCallArgs m ptys false argVals = some [op, buf, .int .u32 len] :=
    (Refines.coerceCallArgs_of_map_unqual hptys).trans hco
  refine SafeUntil.of_call_ext hd hnfn hsig hco' hnoub ?_
  intro ret m' os' he; rw [hze] at he
  obtain ⟨⟨r, rfl⟩, hbud⟩ := safeUserCallbacks_outFunc hsafe he
  have hfp := safeUserCallbacks_framePreserved hsafe he
  have hstk := safeUserCallbacks_stackPost hsafe he
  exact hcont (.int .i32 r) m' os' ⟨op, buf, len, r, rfl, rfl, hfp.1, hfp.2.1, hbud, hstk.1,
    fun b hb => safeUserCallbacks_preserves_some hcb he hb,
    fun b blk hn hs => safeUserCallbacks_new_global_ro hcb he hn hs⟩

private theorem infbackOut_sound_term {prog : Prog} {m0 : Mem} {v : ClientView}
    {owned userWrite : BlockSet} {userExt : ExtHandler}
    (sym : String) (hnfn : prog.fns sym = none) (hnl : sym ≠ "LSEEK")
    (hnstd : isStdLibcSym sym = false)
    (hsafe : SafeUserCallbacks prog.tags m0 v owned userWrite userExt)
    (hcb : ∀ v0 owned0, DisjointSets owned0 userWrite →
      SafeUserCallbacks prog.tags m0 v0 owned0 userWrite userExt) :
    ∀ {s : RunState} {fnTy : CTy} {ptys : List CTy} {argVals : List (Val × CTy)} {args : List Val}
      {fs : List ExprFrame} {ctx : ExprCtx} {env : Env} {blks : List BlockId}
      {m : Mem} {os : OSState} {k : Cont} {Q : Val → Mem → OSState → Prop},
      os.readBudget.isSome = true →
      Sem.stepDet prog zlibPointerConfig s = some (.callFn sym fnTy argVals fs ctx env blks m os k) →
      fnTy.unqual = .fnPtr (.int .i32) ptys false →
      ptys.map CTy.unqual = ([.ptr .void, .ptr (.int .u8), .int .u32] : List CTy).map CTy.unqual →
      Sem.coerceCallArgs m [.ptr .void, .ptr (.int .u8), .int .u32] false argVals = some args →
      InfbackOutPre m os args →
      (∀ rv m' os', InfbackOutPost m os args rv m' os' →
        WPTerm prog zlibPointerConfig (zlibExt userExt) Q
          (.running (.expr (.ret (.rval rv (.int .i32)) fs) ctx []) env blks m' os' k)) →
      WPTerm prog zlibPointerConfig (zlibExt userExt) Q s := by
  intro s fnTy ptys argVals args fs ctx env blks m os k Q hbud_os hd hsig hptys hco hpre hcont
  rcases hpre with ⟨op, buf, len, rfl⟩
  have hze : zlibExt userExt sym = userExt sym := zlibExt_userExt hnl hnstd
  have hnoub : ¬ zlibExt userExt sym [op, buf, .int .u32 len] m os .ub := by
    rw [hze]; exact fun hub => (hsafe.2 sym [op, buf, .int .u32 len] m os .ub hub).1 rfl
  have hco' : Sem.coerceCallArgs m ptys false argVals = some [op, buf, .int .u32 len] :=
    (Refines.coerceCallArgs_of_map_unqual hptys).trans hco
  obtain ⟨ret0, m0', os0', hex0⟩ :=
    hsafe.1 sym [op, buf, .int .u32 len] m os (by simpa using hbud_os) (Or.inr rfl)
  refine WPTerm.of_call_ext hd hnfn hsig hco' ⟨ret0, m0', os0', by rw [hze]; exact hex0⟩ hnoub ?_
  intro ret m' os' he; rw [hze] at he
  obtain ⟨⟨r, rfl⟩, hbud⟩ := safeUserCallbacks_outFunc hsafe he
  have hfp := safeUserCallbacks_framePreserved hsafe he
  have hstk := safeUserCallbacks_stackPost hsafe he
  exact hcont (.int .i32 r) m' os' ⟨op, buf, len, r, rfl, rfl, hfp.1, hfp.2.1, hbud, hstk.1,
    fun b hb => safeUserCallbacks_preserves_some hcb he hb,
    fun b blk hn hs => safeUserCallbacks_new_global_ro hcb he hn hs⟩

def infbackOutCallbackSpec {prog : Prog} {m0 : Mem} {v : ClientView}
    {owned userWrite : BlockSet} {userExt : ExtHandler}
    (sym : String) (hnfn : prog.fns sym = none) (hnl : sym ≠ "LSEEK")
    (hnstd : isStdLibcSym sym = false)
    (hsafe : SafeUserCallbacks prog.tags m0 v owned userWrite userExt)
    (hcb : ∀ v0 owned0, DisjointSets owned0 userWrite →
      SafeUserCallbacks prog.tags m0 v0 owned0 userWrite userExt) :
    C99.Proof.VCGen.CallSafeSpec prog zlibPointerConfig (zlibExt userExt) where
  sym := sym
  paramTys := [.ptr .void, .ptr (.int .u8), .int .u32]
  retTy := .int .i32
  variadic := false
  pre := InfbackOutPre
  post := InfbackOutPost
  pre_mono := fun _ _ _ _ _ _ hp => hp
  post_stack := fun _ _ _ _ _ _ _ hpo =>
    let ⟨_, _, _, _, _, _, _, _, _, hnext, hpres, _⟩ := hpo
    ⟨hnext, fun b _ blk hb _ => (hpres b (by simp [hb])).trans hb,
      fun b blk hb hk => ⟨blk, (hpres b (by simp [hb])).trans hb, hk⟩⟩
  post_drop := infbackOut_post_drop
  sound_safe := infbackOut_sound_safe sym hnfn hnl hnstd hsafe hcb
  sound_term := infbackOut_sound_term sym hnfn hnl hnstd hsafe hcb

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

/-- Bundles all static/caller context for one execution of `inflateBack`. -/
structure InfbackCtx where
  prog : Prog
  gEnv : Env
  m0 : Mem
  os0 : OSState
  h : InitLibzAllProps prog gEnv m0 os0
  v : ClientView
  owned : BlockSet
  userWrite : BlockSet
  userExt : ExtHandler
  mInit : Mem
  osInit : OSState
  hInv0 : ZlibInv prog gEnv m0 os0 v owned mInit osInit
  hsafe : SafeUserCallbacks prog.tags m0 v owned userWrite userExt
  hcb : ∀ v0 owned0, DisjointSets owned0 userWrite →
    SafeUserCallbacks prog.tags m0 v0 owned0 userWrite userExt
  sb : BlockId
  ibw : InflateBackWitness
  hhas : (sb, .inflateBack) ∈ v.streams
  hown_st : owned ibw.stBid
  hsb_not_own : ¬ owned sb
  hsb_tc : TypedCell prog.tags mInit (.ptr sb 0) (.structTy "z_stream_s")
  hibw0 : InflateBackInv prog.tags mInit (.ptr sb 0) ibw
  hno_win_stream : ∀ k, (ibw.winBid, k) ∉ v.streams
  inSym : String
  outSym : String
  inDesc : Val
  outDesc : Val
  hin_nfn : prog.fns inSym = none
  hin_nl : inSym ≠ "LSEEK"
  hin_nstd : isStdLibcSym inSym = false
  hout_nfn : prog.fns outSym = none
  hout_nl : outSym ≠ "LSEEK"
  hout_nstd : isStdLibcSym outSym = false
  hinDesc_ty : ValScalarTyped (.ptr .void) inDesc
  houtDesc_ty : ValScalarTyped (.ptr .void) outDesc
  b_ord : BlockId
  hord_lu : prog.fnStatics "inflateBack" = [("order", b_ord, .array (.int .u16) (some 19))]
  inflateFixed : FrozenCallSpec prog zlibPointerConfig (zlibExt userExt)
    Zlib.Inftrees.inftreesTU_fn_inflate_fixed
    (InflateFixedPre prog gEnv m0 os0) (FrozenInflateFixedPost prog gEnv m0 os0)
  inflateTable : FrozenCallSpec prog zlibPointerConfig (zlibExt userExt)
    Zlib.Inftrees.inftreesTU_fn_inflate_table
    (InflateTablePre prog gEnv m0 os0) (InfbackTablePost prog gEnv m0 os0)
  inflateFast : FrozenCallSpec prog zlibPointerConfig (zlibExt userExt)
    Zlib.Inffast.inffastTU_fn_inflate_fast
    (InflateFastPre prog gEnv m0 os0) (InfbackFastPost prog gEnv m0 os0)
  hprefix_lenfix : ∀ {v0 owned0 m os b_lf}, BaseInv m0 os0 v0 owned0 m os →
    gEnv.lookup "lenfix" = some (b_lf, codeConstTy.array (some 512)) →
    PrefixCodeTable prog.tags m (.ptr b_lf 0) 9 512 false
  hprefix_distfix : ∀ {v0 owned0 m os b_df}, BaseInv m0 os0 v0 owned0 m os →
    gEnv.lookup "distfix" = some (b_df, codeConstTy.array (some 32)) →
    PrefixCodeTable prog.tags m (.ptr b_df 0) 5 32 true
  nextBid : BlockId
  hereBid : BlockId
  lastBid : BlockId
  hstk_abs : mInit.blocks nextBid = none ∧ mInit.blocks hereBid = none ∧ mInit.blocks lastBid = none
  hstk_nd : nextBid ≠ hereBid ∧ nextBid ≠ lastBid ∧ hereBid ≠ lastBid

def InfbackCtx.baseEnv (ctx : InfbackCtx) : Env :=
  [("order", ctx.b_ord, .array (.int .u16) (some 19))] ++ ctx.gEnv

def InfbackCtx.stkBlks (ctx : InfbackCtx) : List BlockId :=
  [ctx.lastBid, ctx.hereBid, ctx.nextBid]

def InfbackCtx.stkEnv (ctx : InfbackCtx) : List (String × BlockId × CTy) :=
  [("last", ctx.lastBid, codeCTy),
   ("here", ctx.hereBid, codeCTy),
   ("next", ctx.nextBid, u8ConstPtrTy)]

noncomputable def InfbackCtx.inSpecs (ctx : InfbackCtx) :
    SafeSpecEnv ctx.prog zlibPointerConfig (zlibExt ctx.userExt) :=
  SafeSpecEnv.insert
    (SafeSpecEnv.insert
      (SafeSpecEnv.insert
        (SafeSpecEnv.insert (zlibLibcSafeSpecEnv ctx.h.base ctx.userExt)
          ctx.inflateFixed.spec.toSafeSpec)
        ctx.inflateTable.spec.toSafeSpec)
      ctx.inflateFast.spec.toSafeSpec)
    (infbackInCallbackSpec ctx.inSym ctx.hin_nfn ctx.hin_nl ctx.hin_nstd
      ctx.hsafe ctx.hcb ctx.hhas ctx.hown_st)

noncomputable def InfbackCtx.outSpecs (ctx : InfbackCtx) :
    SafeSpecEnv ctx.prog zlibPointerConfig (zlibExt ctx.userExt) :=
  SafeSpecEnv.insert (zlibLibcSafeSpecEnv ctx.h.base ctx.userExt)
    (infbackOutCallbackSpec ctx.outSym ctx.hout_nfn ctx.hout_nl ctx.hout_nstd ctx.hsafe ctx.hcb)

@[simp] theorem InfbackCtx.inSpecs_inSym (ctx : InfbackCtx) :
    ctx.inSpecs ctx.inSym = some (infbackInCallbackSpec ctx.inSym ctx.hin_nfn ctx.hin_nl
      ctx.hin_nstd ctx.hsafe ctx.hcb ctx.hhas ctx.hown_st) := by
  simp [InfbackCtx.inSpecs, infbackInCallbackSpec]

theorem InfbackCtx.inSpecs_inflate_fast (ctx : InfbackCtx) :
    ctx.inSpecs "inflate_fast" = some ctx.inflateFast.spec.toSafeSpec := by
  have hne : ("inflate_fast" : String) ≠ ctx.inSym := fun heq => by
    have := ctx.h.prog_fns_inflate_fast; rw [heq, ctx.hin_nfn] at this; cases this
  unfold InfbackCtx.inSpecs
  rw [SafeSpecEnv.insert_ne _ _ (by simpa [infbackInCallbackSpec] using hne)]
  have hsym : ctx.inflateFast.spec.toSafeSpec.sym = "inflate_fast" := by
    change ctx.inflateFast.spec.sym = "inflate_fast"
    rw [ctx.inflateFast.sym_eq]; rfl
  rw [← hsym, SafeSpecEnv.insert_self]

theorem InfbackCtx.inSpecs_inflate_table (ctx : InfbackCtx) :
    ctx.inSpecs "inflate_table" = some ctx.inflateTable.spec.toSafeSpec := by
  have hne1 : ("inflate_table" : String) ≠ ctx.inSym := fun heq => by
    have := ctx.h.prog_fns_inflate_table; rw [heq, ctx.hin_nfn] at this; cases this
  have hne2 : ("inflate_table" : String) ≠ ctx.inflateFast.spec.toSafeSpec.sym := by
    change "inflate_table" ≠ ctx.inflateFast.spec.sym
    rw [ctx.inflateFast.sym_eq]; decide
  unfold InfbackCtx.inSpecs
  rw [SafeSpecEnv.insert_ne _ _ (by simpa [infbackInCallbackSpec] using hne1),
      SafeSpecEnv.insert_ne _ _ hne2]
  have hsym : ctx.inflateTable.spec.toSafeSpec.sym = "inflate_table" := by
    change ctx.inflateTable.spec.sym = "inflate_table"
    rw [ctx.inflateTable.sym_eq]; rfl
  rw [← hsym, SafeSpecEnv.insert_self]

theorem InfbackCtx.inSpecs_inflate_fixed (ctx : InfbackCtx) :
    ctx.inSpecs "inflate_fixed" = some ctx.inflateFixed.spec.toSafeSpec := by
  have hne1 : ("inflate_fixed" : String) ≠ ctx.inSym := fun heq => by
    have := ctx.h.prog_fns_inflate_fixed; rw [heq, ctx.hin_nfn] at this; cases this
  have hne2 : ("inflate_fixed" : String) ≠ ctx.inflateFast.spec.toSafeSpec.sym := by
    change "inflate_fixed" ≠ ctx.inflateFast.spec.sym
    rw [ctx.inflateFast.sym_eq]; decide
  have hne3 : ("inflate_fixed" : String) ≠ ctx.inflateTable.spec.toSafeSpec.sym := by
    change "inflate_fixed" ≠ ctx.inflateTable.spec.sym
    rw [ctx.inflateTable.sym_eq]; decide
  unfold InfbackCtx.inSpecs
  rw [SafeSpecEnv.insert_ne _ _ (by simpa [infbackInCallbackSpec] using hne1),
      SafeSpecEnv.insert_ne _ _ hne2, SafeSpecEnv.insert_ne _ _ hne3]
  have hsym : ctx.inflateFixed.spec.toSafeSpec.sym = "inflate_fixed" := by
    change ctx.inflateFixed.spec.sym = "inflate_fixed"
    rw [ctx.inflateFixed.sym_eq]; rfl
  rw [← hsym, SafeSpecEnv.insert_self]

theorem InfbackCtx.inSpecs_memcpy (ctx : InfbackCtx) :
    ctx.inSpecs "memcpy" = zlibLibcSafeSpecEnv ctx.h.base ctx.userExt "memcpy" := by
  have hne1 : ("memcpy" : String) ≠ ctx.inSym := fun heq => by
    have : isStdLibcSym "memcpy" = true := by decide
    rw [heq, ctx.hin_nstd] at this; cases this
  have hne2 : ("memcpy" : String) ≠ ctx.inflateFast.spec.toSafeSpec.sym := by
    change "memcpy" ≠ ctx.inflateFast.spec.sym
    rw [ctx.inflateFast.sym_eq]; decide
  have hne3 : ("memcpy" : String) ≠ ctx.inflateTable.spec.toSafeSpec.sym := by
    change "memcpy" ≠ ctx.inflateTable.spec.sym
    rw [ctx.inflateTable.sym_eq]; decide
  have hne4 : ("memcpy" : String) ≠ ctx.inflateFixed.spec.toSafeSpec.sym := by
    change "memcpy" ≠ ctx.inflateFixed.spec.sym
    rw [ctx.inflateFixed.sym_eq]; decide
  unfold InfbackCtx.inSpecs
  rw [SafeSpecEnv.insert_ne _ _ (by simpa [infbackInCallbackSpec] using hne1),
      SafeSpecEnv.insert_ne _ _ hne2, SafeSpecEnv.insert_ne _ _ hne3, SafeSpecEnv.insert_ne _ _ hne4]

@[simp] theorem InfbackCtx.outSpecs_outSym (ctx : InfbackCtx) :
    ctx.outSpecs ctx.outSym = some (infbackOutCallbackSpec ctx.outSym ctx.hout_nfn
      ctx.hout_nl ctx.hout_nstd ctx.hsafe ctx.hcb) := by
  simp [InfbackCtx.outSpecs, infbackOutCallbackSpec]

/-- Global/heap/stack frame invariant carried throughout `inflateBack`, enabling one-shot
`ZlibInv` restoration at `return ret;`. -/
structure InfbackFrame (ctx : InfbackCtx) (m : Mem) (os : OSState) : Prop where
  libOk : LibGlobalsOk ctx.prog ctx.gEnv ctx.m0 ctx.os0 m os
  next_le : ctx.mInit.nextBlock ≤ m.nextBlock
  errno_eq : os.errnoBlk = ctx.osInit.errnoBlk
  strerror_eq : os.strerrorBlk = ctx.osInit.strerrorBlk
  budget_mono : ctx.osInit.readBudget.isSome = true → os.readBudget.isSome = true
  pres_other : ∀ b, (ctx.mInit.blocks b).isSome = true →
    b ≠ ctx.sb → b ≠ ctx.ibw.stBid → b ≠ ctx.ibw.winBid → m.blocks b = ctx.mInit.blocks b
  sb_meta : PreservesBlockMeta ctx.mInit m ctx.sb
  win_meta : PreservesBlockMeta ctx.mInit m ctx.ibw.winBid
  st_meta : PreservesBlockMeta ctx.mInit m ctx.ibw.stBid
  new_ro : ∀ b blk, ctx.mInit.blocks b = none → m.blocks b = some blk →
    b ∉ ctx.stkBlks → blk.kind = .global ∧ blk.perm = .ro
  stk_kind : ∀ b ∈ ctx.stkBlks, ∃ blk, m.blocks b = some blk ∧ blk.kind = .stack

theorem InfbackFrame.not_stk_of_init_some {ctx : InfbackCtx} {b : BlockId}
    (hs : (ctx.mInit.blocks b).isSome = true) : b ∉ ctx.stkBlks := by
  simp only [InfbackCtx.stkBlks, List.mem_cons, List.not_mem_nil, or_false]
  rintro (rfl | rfl | rfl)
  · rw [ctx.hstk_abs.2.2] at hs; cases hs
  · rw [ctx.hstk_abs.2.1] at hs; cases hs
  · rw [ctx.hstk_abs.1] at hs; cases hs

theorem InfbackFrame.sb_ne_stk (ctx : InfbackCtx) :
    ctx.sb ≠ ctx.nextBid ∧ ctx.sb ≠ ctx.hereBid ∧ ctx.sb ≠ ctx.lastBid := by
  rcases ctx.hsb_tc with ⟨_, _, sblk, hinj, hsb, _⟩; cases hinj
  have hnot := InfbackFrame.not_stk_of_init_some (ctx := ctx) (Option.isSome_iff_exists.mpr ⟨_, hsb⟩)
  simp only [InfbackCtx.stkBlks, List.mem_cons, List.not_mem_nil, or_false] at hnot
  exact ⟨fun h => hnot (Or.inr (Or.inr h)), fun h => hnot (Or.inr (Or.inl h)), fun h => hnot (Or.inl h)⟩

theorem InfbackFrame.st_ne_stk (ctx : InfbackCtx) :
    ctx.ibw.stBid ≠ ctx.nextBid ∧ ctx.ibw.stBid ≠ ctx.hereBid ∧ ctx.ibw.stBid ≠ ctx.lastBid := by
  obtain ⟨_, hstb, _⟩ := ctx.hibw0.1
  have hnot := InfbackFrame.not_stk_of_init_some (ctx := ctx) (Option.isSome_iff_exists.mpr ⟨_, hstb⟩)
  simp only [InfbackCtx.stkBlks, List.mem_cons, List.not_mem_nil, or_false] at hnot
  exact ⟨fun h => hnot (Or.inr (Or.inr h)), fun h => hnot (Or.inr (Or.inl h)), fun h => hnot (Or.inl h)⟩

theorem InfbackFrame.win_ne_stk (ctx : InfbackCtx) :
    ctx.ibw.winBid ≠ ctx.nextBid ∧ ctx.ibw.winBid ≠ ctx.hereBid ∧ ctx.ibw.winBid ≠ ctx.lastBid := by
  rcases ctx.hibw0.2.2.2.2.2.1 with ⟨_, _, wblk, hinj, hwb, _⟩; cases hinj
  have hnot := InfbackFrame.not_stk_of_init_some (ctx := ctx) (Option.isSome_iff_exists.mpr ⟨_, hwb⟩)
  simp only [InfbackCtx.stkBlks, List.mem_cons, List.not_mem_nil, or_false] at hnot
  exact ⟨fun h => hnot (Or.inr (Or.inr h)), fun h => hnot (Or.inr (Or.inl h)), fun h => hnot (Or.inl h)⟩

theorem InfbackFrame.step_memMutRange {ctx : InfbackCtx} {m m' : Mem} {os : OSState}
    {b : BlockId} {lo hi : Nat}
    (hf : InfbackFrame ctx m os) (hmut : MemMutRange m m' b lo hi)
    (hb_ok : b = ctx.sb ∨ b = ctx.ibw.stBid ∨ b = ctx.ibw.winBid ∨ b ∈ ctx.stkBlks) :
    InfbackFrame ctx m' os := by
  have hm0_ne : ∀ x, (ctx.m0.blocks x).isSome = true → x ≠ ctx.os0.errnoBlk → x ≠ b := by
    intro x hm0x hne heq; subst heq
    rcases Option.isSome_iff_exists.mp hm0x with ⟨gblk, hgblk⟩
    obtain ⟨hgperm, hgkind⟩ := ctx.hInv0.2.2.1 x gblk hgblk hne
    have hmx : m.blocks x = some gblk :=
      (hf.libOk.2.2.roGlobals x hm0x hne).trans hgblk
    rcases hb_ok with rfl | rfl | rfl | hstk
    · rcases ctx.hsb_tc with ⟨_, _, sblk0, hinj, hsb0, hsperm0, _⟩; cases hinj
      exact ctx.hInv0.m0_blocks_disjoint_of_writable hsb0 hsperm0 _ hm0x hne rfl
    · obtain ⟨_, hstb0, hstk0, _⟩ := ctx.hibw0.1
      obtain ⟨stblk, hstblk, _, _, _, hkind_eq, _⟩ := hf.st_meta _ hstb0
      rw [hmx] at hstblk; cases hstblk; rw [hgkind, hstk0] at hkind_eq; cases hkind_eq
    · rcases ctx.hibw0.2.2.2.2.2.1 with ⟨_, _, wblk0, hinj, hwb0, hwperm0, _⟩; cases hinj
      obtain ⟨wblk, hwblk, _, _, hperm_eq, _⟩ := hf.win_meta _ hwb0
      rw [hmx] at hwblk; cases hwblk; rw [hgperm, hwperm0] at hperm_eq; cases hperm_eq
    · obtain ⟨sblk, hsblk, hsk⟩ := hf.stk_kind _ hstk
      rw [hmx] at hsblk; cases hsblk; rw [hgkind] at hsk; cases hsk
  have hfp_m : FramePreserved m m' (fun x => x = b) :=
    ⟨fun x _ hne => hmut.2.1 x hne, fun x blk hn hs hne => by rw [hmut.2.1 x hne, hn] at hs; cases hs⟩
  have herr_ne : os.errnoBlk ≠ b := by
    intro heq; subst heq
    obtain ⟨eblk, heb, hesz, _, _, hek⟩ := hf.libOk.2.2.errnoValid
    rcases hb_ok with hsb | hst | hwin | hstk
    · rcases ctx.hsb_tc with ⟨_, _, sblk0, hinj, hsb0, _⟩; cases hinj
      have hne_e : ctx.sb ≠ ctx.osInit.errnoBlk :=
        fun he => by
          obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, hsw_inv, _⟩ := ctx.hInv0.lookup_stream ctx.hhas
          have hst_f := hsw_inv.state_eq
          obtain ⟨eb0, heb0, hesz0, _⟩ := ctx.hInv0.toBaseInv.errnoValid
          rw [he] at hst_f; unfold readField? Sem.readVal Mem.readBytes at hst_f
          rw [ctx.h.prog_tags_eq, fieldLayout_z_stream_s_state] at hst_f
          have hbad : Mem.inBounds eb0 56 8 = false := by simp [Mem.inBounds, hesz0]
          cases ha : Mem.isAligned eb0 56 8 <;> simp [ha, CTy.unqual, heb0, hbad, guard, bind, Option.bind] at hst_f
      exact hne_e (hsb.symm.trans hf.errno_eq)
    · obtain ⟨_, hstb0, hstk0, _⟩ := ctx.hibw0.1
      obtain ⟨stblk, hstblk, _, _, _, hkind_eq, _⟩ := hf.st_meta _ hstb0
      rw [← hst, heb] at hstblk; cases hstblk; rw [hek, hstk0] at hkind_eq; cases hkind_eq
    · rcases ctx.hibw0.2.2.2.2.2.1 with ⟨_, _, wblk0, hinj, hwb0, _, hwinb0⟩; cases hinj
      obtain ⟨wblk, hwblk, hsz_eq, _⟩ := hf.win_meta _ hwb0
      rw [← hwin, heb] at hwblk; cases hwblk
      have hwb_lo := ctx.hibw0.2.2.2.1
      have hin_w := inBounds_iff.mp hwinb0
      have hpow : 256 ≤ 2 ^ ctx.ibw.wbits := Nat.pow_le_pow_right (Nat.succ_pos 1) hwb_lo
      omega
    · obtain ⟨sblk, hsblk, hsk⟩ := hf.stk_kind _ hstk
      rw [heb] at hsblk; cases hsblk; rw [hek] at hsk; cases hsk
  have hlib' : LibGlobalsOk ctx.prog ctx.gEnv ctx.m0 ctx.os0 m' os := by
    obtain ⟨eblk, heb, hesz, heal, hep, hek⟩ := hf.libOk.2.2.errnoValid
    exact hf.libOk.of_framePreserved hfp_m hm0_ne rfl
      ⟨eblk, (hmut.2.1 _ herr_ne).trans heb, hesz, heal, hep, hek⟩
  have hmeta_step : ∀ x, PreservesBlockMeta ctx.mInit m x → PreservesBlockMeta ctx.mInit m' x := by
    intro x hpm blk0 hb0
    obtain ⟨blk1, hb1, hs1, ha1, hp1, hk1, hba1⟩ := hpm blk0 hb0
    by_cases hxb : x = b
    · subst hxb
      obtain ⟨blk2, hb2, hmeta2, _⟩ := hmut.2.2 blk1 hb1
      exact ⟨blk2, hb2, hmeta2.1.trans hs1, hmeta2.2.1.trans ha1, hmeta2.2.2.1.trans hp1,
        hmeta2.2.2.2.1.trans hk1, hmeta2.2.2.2.2.trans hba1⟩
    · exact ⟨blk1, (hmut.2.1 x hxb).trans hb1, hs1, ha1, hp1, hk1, hba1⟩
  refine ⟨hlib', Nat.le_trans hf.next_le hmut.1, hf.errno_eq, hf.strerror_eq, hf.budget_mono,
    ?_, hmeta_step _ hf.sb_meta, hmeta_step _ hf.win_meta, hmeta_step _ hf.st_meta, ?_, ?_⟩
  · intro x hx h1 h2 h3
    have hnx_stk : x ∉ ctx.stkBlks := InfbackFrame.not_stk_of_init_some hx
    have hxb : x ≠ b := by
      rcases hb_ok with rfl | rfl | rfl | hstk
      · exact h1
      · exact h2
      · exact h3
      · exact fun h => hnx_stk (h ▸ hstk)
    exact (hmut.2.1 x hxb).trans (hf.pres_other x hx h1 h2 h3)
  · intro x blk hnone hs hnx_stk
    have hxb : x ≠ b := by
      rcases hb_ok with rfl | rfl | rfl | hstk
      · rcases ctx.hsb_tc with ⟨_, _, _, hinj, hsb0, _⟩; cases hinj; intro h; rw [h, hsb0] at hnone; cases hnone
      · obtain ⟨_, hstb0, _⟩ := ctx.hibw0.1; intro h; rw [h, hstb0] at hnone; cases hnone
      · rcases ctx.hibw0.2.2.2.2.2.1 with ⟨_, _, _, hinj, hwb0, _⟩; cases hinj; intro h; rw [h, hwb0] at hnone; cases hnone
      · exact fun h => hnx_stk (h ▸ hstk)
    exact hf.new_ro x blk hnone ((hmut.2.1 x hxb).symm.trans hs) hnx_stk
  · intro x hx
    obtain ⟨sblk, hsblk, hsk⟩ := hf.stk_kind x hx
    by_cases hxb : x = b
    · subst hxb; obtain ⟨sblk', hsblk', hmeta', _⟩ := hmut.2.2 sblk hsblk
      exact ⟨sblk', hsblk', hmeta'.2.2.2.1.trans hsk⟩
    · exact ⟨sblk, (hmut.2.1 x hxb).trans hsblk, hsk⟩

theorem InfbackFrame.step_roExt {ctx : InfbackCtx} {m m' : Mem} {os : OSState}
    (hf : InfbackFrame ctx m os) (hro : ROExt m m') :
    InfbackFrame ctx m' os := by
  have hpres_some : ∀ x blk, m.blocks x = some blk → m'.blocks x = some blk :=
    fun x _ hb => (hro.2.1 x (mem_lt_nextBlock hb)).trans hb
  refine ⟨hf.libOk.roExt hro, Nat.le_trans hf.next_le hro.1, hf.errno_eq, hf.strerror_eq,
    hf.budget_mono, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro x hx h1 h2 h3
    have hmx := hf.pres_other x hx h1 h2 h3
    rcases Option.isSome_iff_exists.mp hx with ⟨blk0, hb0⟩
    exact (hpres_some x blk0 (hmx.trans hb0)).trans hb0.symm
  · intro blk0 hb0
    obtain ⟨blk1, hb1, r⟩ := hf.sb_meta blk0 hb0
    exact ⟨blk1, hpres_some _ _ hb1, r⟩
  · intro blk0 hb0
    obtain ⟨blk1, hb1, r⟩ := hf.win_meta blk0 hb0
    exact ⟨blk1, hpres_some _ _ hb1, r⟩
  · intro blk0 hb0
    obtain ⟨blk1, hb1, r⟩ := hf.st_meta blk0 hb0
    exact ⟨blk1, hpres_some _ _ hb1, r⟩
  · intro x blk hnone hs hnx
    by_cases hlt : x < m.nextBlock
    · exact hf.new_ro x blk hnone ((hro.2.1 x hlt).symm.trans hs) hnx
    · exact hro.2.2 x blk (Nat.le_of_not_lt hlt) hs
  · intro x hx
    obtain ⟨sblk, hsblk, hsk⟩ := hf.stk_kind x hx
    exact ⟨sblk, hpres_some x sblk hsblk, hsk⟩

theorem InfbackFrame.step_callback {ctx : InfbackCtx} {m m' : Mem} {os os' : OSState}
    (hf : InfbackFrame ctx m os)
    (herr : os'.errnoBlk = os.errnoBlk)
    (hstr : os'.strerrorBlk = os.strerrorBlk)
    (hbud : os.readBudget.isSome = true → os'.readBudget.isSome = true)
    (hnext : m.nextBlock ≤ m'.nextBlock)
    (hpres : ∀ b, (m.blocks b).isSome = true → m'.blocks b = m.blocks b)
    (hnew : ∀ b blk, m.blocks b = none → m'.blocks b = some blk → blk.kind = .global ∧ blk.perm = .ro) :
    InfbackFrame ctx m' os' := by
  obtain ⟨eblk, heb, hesz, heal, hep, hek⟩ := hf.libOk.2.2.errnoValid
  have hfp_cb : FramePreserved m m' (fun _ => False) :=
    ⟨fun b hs _ => hpres b hs, fun b blk hn hs _ => hnew b blk hn hs⟩
  have hlib_out : LibGlobalsOk ctx.prog ctx.gEnv ctx.m0 ctx.os0 m' os' :=
    hf.libOk.of_framePreserved hfp_cb (fun _ _ _ hf => hf) herr
      ⟨eblk, herr ▸ (hpres _ (by simp [heb])).trans heb, hesz, heal, hep, hek⟩
  refine ⟨hlib_out, Nat.le_trans hf.next_le hnext, herr.trans hf.errno_eq,
    hstr.trans hf.strerror_eq, fun hb => hbud (hf.budget_mono hb), ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro b hb h1 h2 h3
    have hmb := hf.pres_other b hb h1 h2 h3
    exact (hpres b (by rwa [hmb])).trans hmb
  · intro blk0 hb0
    obtain ⟨blk1, hb1, r⟩ := hf.sb_meta blk0 hb0
    exact ⟨blk1, (hpres _ (by simp [hb1])).trans hb1, r⟩
  · intro blk0 hb0
    obtain ⟨blk1, hb1, r⟩ := hf.win_meta blk0 hb0
    exact ⟨blk1, (hpres _ (by simp [hb1])).trans hb1, r⟩
  · intro blk0 hb0
    obtain ⟨blk1, hb1, r⟩ := hf.st_meta blk0 hb0
    exact ⟨blk1, (hpres _ (by simp [hb1])).trans hb1, r⟩
  · intro b blk hnone hs hnb
    cases hm : m.blocks b with
    | none => exact hnew b blk hm hs
    | some blk_m =>
      rw [hpres b (by simp [hm]), hm, Option.some.injEq] at hs
      subst hs
      exact hf.new_ro b blk_m hnone hm hnb
  · intro b hb
    obtain ⟨sblk, hsblk, hsk⟩ := hf.stk_kind b hb
    exact ⟨sblk, (hpres b (by simp [hsblk])).trans hsblk, hsk⟩

theorem InfbackFrame.step_localEffect {ctx : InfbackCtx} {m m' : Mem} {os : OSState}
    {mr : List (BlockId × Nat × Nat)} {mb : BlockId → Prop}
    (hf : InfbackFrame ctx m os)
    (hlib' : LibGlobalsOk ctx.prog ctx.gEnv ctx.m0 ctx.os0 m' os)
    (heff : LocalEffect m m' os os mr mb (fun _ => False) (fun _ => False))
    (hallowed : ∀ b, (TouchesBlock mr b ∨ mb b) →
      b = ctx.sb ∨ b = ctx.ibw.stBid ∨ b = ctx.ibw.winBid) :
    InfbackFrame ctx m' os := by
  have hmeta_step : ∀ x, PreservesBlockMeta ctx.mInit m x → PreservesBlockMeta ctx.mInit m' x := by
    intro x hpm blk0 hb0
    obtain ⟨blk1, hb1, hs1, ha1, hp1, hk1, hba1⟩ := hpm blk0 hb0
    by_cases htm : TouchesBlock mr x ∨ mb x
    · obtain ⟨blk2, hb2, hmeta2, _⟩ := heff.2.2.2.1 x blk1 hb1 htm id
      exact ⟨blk2, hb2, hmeta2.1.trans hs1, hmeta2.2.1.trans ha1, hmeta2.2.2.1.trans hp1,
        hmeta2.2.2.2.1.trans hk1, hmeta2.2.2.2.2.trans hba1⟩
    · have hnot := not_or.mp htm
      exact ⟨blk1, (heff.2.2.1 x (by simp [hb1]) hnot.1 hnot.2 id).trans hb1, hs1, ha1, hp1, hk1, hba1⟩
  refine ⟨hlib', Nat.le_trans hf.next_le heff.1, hf.errno_eq, hf.strerror_eq, hf.budget_mono,
    ?_, hmeta_step _ hf.sb_meta, hmeta_step _ hf.win_meta, hmeta_step _ hf.st_meta, ?_, ?_⟩
  · intro x hx h1 h2 h3
    have hmx := hf.pres_other x hx h1 h2 h3
    have hnt : ¬ TouchesBlock mr x := fun ht => by
      rcases hallowed x (Or.inl ht) with rfl | rfl | rfl <;> contradiction
    have hnm : ¬ mb x := fun hm => by
      rcases hallowed x (Or.inr hm) with rfl | rfl | rfl <;> contradiction
    exact (heff.2.2.1 x (by rwa [hmx]) hnt hnm id).trans hmx
  · intro x blk hnone hs hnx
    cases hm : m.blocks x with
    | none =>
      obtain ⟨_, _, hor⟩ := heff.2.2.2.2.2 x blk hm hs
      exact hor.elim id (fun ⟨hf0, _⟩ => False.elim hf0)
    | some blk_m =>
      have hnt : ¬ TouchesBlock mr x := fun ht => by
        rcases hallowed x (Or.inl ht) with rfl | rfl | rfl
        · rcases ctx.hsb_tc with ⟨_, _, _, hinj, hsb0, _⟩; cases hinj; rw [hsb0] at hnone; cases hnone
        · obtain ⟨_, hstb0, _⟩ := ctx.hibw0.1; rw [hstb0] at hnone; cases hnone
        · rcases ctx.hibw0.2.2.2.2.2.1 with ⟨_, _, _, hinj, hwb0, _⟩; cases hinj; rw [hwb0] at hnone; cases hnone
      have hnm : ¬ mb x := fun hmb => by
        rcases hallowed x (Or.inr hmb) with rfl | rfl | rfl
        · rcases ctx.hsb_tc with ⟨_, _, _, hinj, hsb0, _⟩; cases hinj; rw [hsb0] at hnone; cases hnone
        · obtain ⟨_, hstb0, _⟩ := ctx.hibw0.1; rw [hstb0] at hnone; cases hnone
        · rcases ctx.hibw0.2.2.2.2.2.1 with ⟨_, _, _, hinj, hwb0, _⟩; cases hinj; rw [hwb0] at hnone; cases hnone
      rw [heff.2.2.1 x (by simp [hm]) hnt hnm id, hm, Option.some.injEq] at hs
      subst hs; exact hf.new_ro x blk_m hnone hm hnx
  · intro x hx
    obtain ⟨sblk, hsblk, hsk⟩ := hf.stk_kind x hx
    have hne_sb : x ≠ ctx.sb := by
      obtain ⟨h1, h2, h3⟩ := InfbackFrame.sb_ne_stk ctx
      simp only [InfbackCtx.stkBlks, List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl | rfl
      · exact h3.symm
      · exact h2.symm
      · exact h1.symm
    have hne_st : x ≠ ctx.ibw.stBid := by
      obtain ⟨h1, h2, h3⟩ := InfbackFrame.st_ne_stk ctx
      simp only [InfbackCtx.stkBlks, List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl | rfl
      · exact h3.symm
      · exact h2.symm
      · exact h1.symm
    have hne_win : x ≠ ctx.ibw.winBid := by
      obtain ⟨h1, h2, h3⟩ := InfbackFrame.win_ne_stk ctx
      simp only [InfbackCtx.stkBlks, List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl | rfl
      · exact h3.symm
      · exact h2.symm
      · exact h1.symm
    have hnt : ¬ TouchesBlock mr x := fun ht => by
      rcases hallowed x (Or.inl ht) with rfl | rfl | rfl <;> contradiction
    have hnm : ¬ mb x := fun hmb => by
      rcases hallowed x (Or.inr hmb) with rfl | rfl | rfl <;> contradiction
    exact ⟨sblk, (heff.2.2.1 x (Option.isSome_iff_exists.mpr ⟨_, hsblk⟩) hnt hnm id).trans hsblk, hsk⟩

private theorem list_nodup_fst_eq {α β : Type} :
    ∀ (l : List (α × β)) {p q : α × β},
      (l.map Prod.fst).Nodup → p ∈ l → q ∈ l → p.1 = q.1 → p = q
  | [], _, _, _, hp, _, _ => nomatch hp
  | _ :: tl, _, _, hnd, hp, hq, heq => by
    simp only [List.map_cons, List.nodup_cons, List.mem_map] at hnd
    rcases List.mem_cons.mp hp with rfl | h1 <;> rcases List.mem_cons.mp hq with rfl | h2
    · rfl
    · exact False.elim (hnd.1 ⟨_, h2, heq.symm⟩)
    · exact False.elim (hnd.1 ⟨_, h1, heq⟩)
    · exact list_nodup_fst_eq tl hnd.2 h1 h2 heq

private theorem list_nodup_flatMap_disj {α β : Type} (f : α → List β) :
    ∀ (l : List α) {p q : α} {y : β},
      (l.flatMap f).Nodup → p ∈ l → q ∈ l → p ≠ q → y ∈ f p → y ∉ f q
  | [], _, _, _, _, hp, _, _, _, _ => nomatch hp
  | _ :: tl, _, _, _, hnd, hp, hq, hne, hyp, hyq => by
    rw [List.flatMap_cons] at hnd
    have hdis := fun x hx1 hx2 => (List.nodup_append.mp hnd).2.2 x hx1 x hx2 rfl
    rcases List.mem_cons.mp hp with rfl | h1 <;> rcases List.mem_cons.mp hq with rfl | h2
    · exact hne rfl
    · exact hdis _ hyp (List.mem_flatMap.mpr ⟨_, h2, hyq⟩)
    · exact hdis _ hyq (List.mem_flatMap.mpr ⟨_, h1, hyp⟩)
    · exact list_nodup_flatMap_disj f tl (List.nodup_append.mp hnd).2.1 h1 h2 hne hyp hyq

theorem InfbackFrame.restore_zlibInv {ctx : InfbackCtx} {m m_ret : Mem} {os : OSState}
    (hf : InfbackFrame ctx m os)
    (hibw_ret : InflateBackInv ctx.prog.tags m_ret (.ptr ctx.sb 0) ctx.ibw)
    (hblks_ret : ∀ b, m_ret.blocks b = (m.freeStack ctx.stkBlks).blocks b)
    (hpres_ret : ∀ b, (ctx.mInit.blocks b).isSome = true →
      b ≠ ctx.sb → b ≠ ctx.ibw.stBid → b ≠ ctx.ibw.winBid → m_ret.blocks b = ctx.mInit.blocks b) :
    ZlibInv ctx.prog ctx.gEnv ctx.m0 ctx.os0 ctx.v ctx.owned m_ret os := by
  rcases ctx.hInv0 with ⟨hBase0, hAll, hNonErr, hErrmsg, streamWits, gzWits, hms, hmg,
    hnd_v, hnd_all, hown, hst, hgz, hstr, hsafe⟩
  obtain ⟨hnd_sflat, _, hdisj_sg⟩ := (by
    exact ⟨(List.nodup_append.mp hnd_all).1, (List.nodup_append.mp hnd_all).2.1,
      fun x hx1 hx2 => (List.nodup_append.mp hnd_all).2.2 x hx1 x hx2 rfl⟩ :
    (streamWits.flatMap (·.2.ownedList)).Nodup ∧ (gzWits.flatMap GzWitness.ownedList).Nodup ∧
      ∀ x ∈ streamWits.flatMap (·.2.ownedList), x ∉ gzWits.flatMap GzWitness.ownedList)
  have hsw0_mem : (ctx.sb, .inflateBack ctx.ibw) ∈ streamWits := by
    have hex : ∃ p ∈ streamWits, (p.1, p.2.kind) = (ctx.sb, .inflateBack) := by
      have hh := ctx.hhas; rw [← hms] at hh; exact List.mem_map.mp hh
    obtain ⟨⟨sb', sw'⟩, hp_mem, hp_eq⟩ := hex
    injection hp_eq with h1 h2; subst h1
    cases sw' with
    | deflate _ | inflate _ => cases h2
    | inflateBack ibw' =>
      have hinv' : InflateBackInv ctx.prog.tags ctx.mInit (.ptr ctx.sb 0) ibw' := (hst _ hp_mem).1
      rwa [hinv'.unique ctx.hibw0] at hp_mem
  have hnot_own_win : ¬ ctx.owned ctx.ibw.winBid := (hst _ hsw0_mem).2.2 ctx.ibw rfl
  have hroG : ∀ b blk, ctx.mInit.blocks b = some blk → blk.kind = .global → blk.perm = .ro →
      m_ret.blocks b = ctx.mInit.blocks b := by
    intro b blk hbm hgk hgp
    refine hpres_ret b (Option.isSome_iff_exists.mpr ⟨_, hbm⟩) ?_ ?_ ?_
    · intro heq; subst heq; rcases ctx.hsb_tc with ⟨_, _, _, hinj, hsb0, hsp0, _⟩; cases hinj
      rw [hsb0] at hbm; cases hbm; rw [hsp0] at hgp; cases hgp
    · intro heq; subst heq; obtain ⟨_, hstb0, hstk0, _⟩ := ctx.hibw0.1
      rw [hstb0] at hbm; cases hbm; rw [hstk0] at hgk; cases hgk
    · intro heq; subst heq; rcases ctx.hibw0.2.2.2.2.2.1 with ⟨_, _, _, hinj, hwb0, hwp0, _⟩; cases hinj
      rw [hwb0] at hbm; cases hbm; rw [hwp0] at hgp; cases hgp
  have hBase_ret : BaseInv ctx.m0 ctx.os0 ctx.v ctx.owned m_ret os := by
    obtain ⟨eblk, heb, hesz, heal, hep, hek⟩ := hf.libOk.2.2.errnoValid
    have he_not : os.errnoBlk ∉ ctx.stkBlks := by
      intro hm; obtain ⟨sblk, hsblk, hsk⟩ := hf.stk_kind _ hm
      rw [heb] at hsblk; cases hsblk; rw [hek] at hsk; cases hsk
    refine ⟨?_, hf.errno_eq.trans hBase0.errnoBlkEq,
      ⟨eblk, (hblks_ret _).trans ((freeStack_blocks_not_mem m ctx.stkBlks he_not).trans heb),
        hesz, heal, hep, hek⟩, ?_, hBase0.emptyNoOwned⟩
    · intro b hm0b hne
      rcases Option.isSome_iff_exists.mp hm0b with ⟨gblk, hgblk⟩
      obtain ⟨hgp, hgk⟩ := hNonErr b gblk hgblk hne
      have hmb : ctx.mInit.blocks b = some gblk := (hBase0.roGlobals b hm0b hne).trans hgblk
      exact (hroG b gblk hmb hgk hgp).trans (hBase0.roGlobals b hm0b hne)
    · intro b ho
      by_cases hst_eq : b = ctx.ibw.stBid
      · subst hst_eq; obtain ⟨_, hstb, _⟩ := hibw_ret.1; exact Option.isSome_iff_exists.mpr ⟨_, hstb⟩
      · have hinit_act := hBase0.ownedActive b ho
        rwa [hpres_ret b hinit_act (fun h => ctx.hsb_not_own (h ▸ ho)) hst_eq
          (fun h => hnot_own_win (h ▸ ho))]
  refine ⟨hBase_ret, hAll, hNonErr, hErrmsg, streamWits, gzWits, hms, hmg,
    hnd_v, hnd_all, hown, ?_, ?_, ?_, ?_⟩
  · intro p hp
    obtain ⟨hp_inv, hp_no, hp_nw⟩ := hst p hp
    refine ⟨?_, hp_no, hp_nw⟩
    by_cases hpsb : p.1 = ctx.sb
    · have hnd_fst : (streamWits.map Prod.fst).Nodup := by
        have heq : streamWits.map Prod.fst = ctx.v.streams.map Prod.fst := by
          rw [← hms, List.map_map]; rfl
        rwa [heq]
      have hp_eq := list_nodup_fst_eq streamWits hnd_fst hp hsw0_mem hpsb
      rw [hp_eq]; exact hibw_ret
    · have hv_p : (p.1, p.2.kind) ∈ ctx.v.streams := hms ▸ List.mem_map.mpr ⟨p, hp, rfl⟩
      have hp_ne_st : p.1 ≠ ctx.ibw.stBid := fun h => hp_no (h ▸ ctx.hown_st)
      have hp_ne_win : p.1 ≠ ctx.ibw.winBid := fun h => ctx.hno_win_stream p.2.kind (h ▸ hv_p)
      have hp_some : (ctx.mInit.blocks p.1).isSome = true := by
        have hst_p := hp_inv.state_eq
        cases hbp : ctx.mInit.blocks p.1 with
        | some _ => rfl
        | none =>
          unfold readField? Sem.readVal Mem.readBytes at hst_p
          rw [ctx.h.prog_tags_eq, fieldLayout_z_stream_s_state] at hst_p
          simp [CTy.unqual, hbp, bind, Option.bind] at hst_p
      have hp_blk_eq : m_ret.blocks p.1 = ctx.mInit.blocks p.1 :=
        hpres_ret p.1 hp_some hpsb hp_ne_st hp_ne_win
      have hp_own_eq : ∀ y ∈ p.2.ownedList, m_ret.blocks y = ctx.mInit.blocks y := by
        intro y hy
        have hy_own : ctx.owned y := (hown y).mpr (mem_allOwnedList_of_stream hp hy)
        obtain ⟨_, hyb, _⟩ := hp_inv.owned_heap y hy
        have hy_ne_st : y ≠ ctx.ibw.stBid := by
          intro hy_eq; subst hy_eq
          exact list_nodup_flatMap_disj (·.2.ownedList) streamWits hnd_sflat hp hsw0_mem
            (fun he => hpsb (congrArg Prod.fst he)) hy
            (by simp [StreamWit.ownedList, InflateBackWitness.ownedList])
        exact hpres_ret y (Option.isSome_iff_exists.mpr ⟨_, hyb⟩) (fun h => ctx.hsb_not_own (h ▸ hy_own))
          hy_ne_st (fun h => hnot_own_win (h ▸ hy_own))
      have hsa : readField? ctx.prog.tags m_ret (.ptr p.1 0) "z_stream_s" "state" =
            readField? ctx.prog.tags ctx.mInit (.ptr p.1 0) "z_stream_s" "state" ∧
          readField? ctx.prog.tags m_ret (.ptr p.1 0) "z_stream_s" "zalloc" =
            readField? ctx.prog.tags ctx.mInit (.ptr p.1 0) "z_stream_s" "zalloc" ∧
          readField? ctx.prog.tags m_ret (.ptr p.1 0) "z_stream_s" "zfree" =
            readField? ctx.prog.tags ctx.mInit (.ptr p.1 0) "z_stream_s" "zfree" ∧
          readField? ctx.prog.tags m_ret (.ptr p.1 0) "z_stream_s" "opaque" =
            readField? ctx.prog.tags ctx.mInit (.ptr p.1 0) "z_stream_s" "opaque" :=
        ⟨readField?_congr_block _ hp_blk_eq, readField?_congr_block _ hp_blk_eq,
         readField?_congr_block _ hp_blk_eq, readField?_congr_block _ hp_blk_eq⟩
      rcases p with ⟨psb, dw | iw2 | ibw2⟩
      · refine ⟨DeflateStateInv.congr_blocks hp_own_eq
          ⟨hsa.1, hsa.2.1, hsa.2.2.1, hsa.2.2.2, readField?_congr_block _ hp_blk_eq⟩ hp_inv.1, ?_⟩
        obtain ⟨dt, hdt⟩ := hp_inv.2
        exact ⟨dt, by rw [readIntField?_congr_block _ hp_blk_eq]; exact hdt⟩
      · exact InflateStateInv.congr_blocks rfl hp_own_eq hsa hroG hp_inv
      · dsimp only [StreamStateInv, StreamWit.kind] at hp_inv ⊢
        have hwin2 : Writable m_ret (.ptr ibw2.winBid ibw2.winOff) (2 ^ ibw2.wbits) := by
          rcases hp_inv.2.2.2.2.2.1 with ⟨_, _, wblk2, hinj, hwb2, hwp2, hwinb2⟩; cases hinj
          by_cases hw_eq : ibw2.winBid = ctx.ibw.winBid
          · obtain ⟨wblk_m, hwblk_m, hsz_m, _, hp_m, _⟩ := hf.win_meta wblk2 (hw_eq ▸ hwb2)
            have hwnot := InfbackFrame.not_stk_of_init_some (ctx := ctx) (Option.isSome_iff_exists.mpr ⟨_, hwb2⟩)
            have hwb_r : m_ret.blocks ibw2.winBid = some wblk_m :=
              (hblks_ret _).trans ((freeStack_blocks_not_mem m ctx.stkBlks hwnot).trans (hw_eq.symm ▸ hwblk_m))
            exact ⟨ibw2.winBid, ibw2.winOff, wblk_m, rfl, hwb_r, hp_m.trans hwp2,
              by simpa [Mem.inBounds, hsz_m] using hwinb2⟩
          · by_cases hs_eq : ibw2.winBid = ctx.sb
            · obtain ⟨wblk_m, hwblk_m, hsz_m, _, hp_m, _⟩ := hf.sb_meta wblk2 (hs_eq ▸ hwb2)
              have hwnot := InfbackFrame.not_stk_of_init_some (ctx := ctx) (Option.isSome_iff_exists.mpr ⟨_, hwb2⟩)
              have hwb_r : m_ret.blocks ibw2.winBid = some wblk_m :=
                (hblks_ret _).trans ((freeStack_blocks_not_mem m ctx.stkBlks hwnot).trans (hs_eq.symm ▸ hwblk_m))
              exact ⟨ibw2.winBid, ibw2.winOff, wblk_m, rfl, hwb_r, hp_m.trans hwp2,
                by simpa [Mem.inBounds, hsz_m] using hwinb2⟩
            · have hnw2 : ¬ ctx.owned ibw2.winBid := hp_nw ibw2 rfl
              have hwb_r := hpres_ret ibw2.winBid (Option.isSome_iff_exists.mpr ⟨_, hwb2⟩) hs_eq
                (fun h => hnw2 (h ▸ ctx.hown_st)) hw_eq
              exact ⟨ibw2.winBid, ibw2.winOff, wblk2, rfl, hwb_r.trans hwb2, hwp2, hwinb2⟩
        exact InflateBackInv.congr_blocks
          (hp_own_eq ibw2.stBid (by simp [StreamWit.ownedList, InflateBackWitness.ownedList]))
          hwin2 hsa hp_inv
  · intro gw hgw
    refine GzStateInv.congr_blocks (fun y hy => ?_) hroG (hgz gw hgw)
    obtain ⟨_, hyb, _⟩ := (hgz gw hgw).owned_heap y hy
    have hy_own : ctx.owned y := (hown y).mpr (mem_allOwnedList_of_gz hgw hy)
    have hy_ne_st : y ≠ ctx.ibw.stBid := fun h => by
      subst h
      exact hdisj_sg ctx.ibw.stBid
        (List.mem_flatMap.mpr ⟨_, hsw0_mem, by simp [StreamWit.ownedList, InflateBackWitness.ownedList]⟩)
        (List.mem_flatMap.mpr ⟨gw, hgw, hy⟩)
    exact hpres_ret y (Option.isSome_iff_exists.mpr ⟨_, hyb⟩) (fun h => ctx.hsb_not_own (h ▸ hy_own))
      hy_ne_st (fun h => hnot_own_win (h ▸ hy_own))
  · intro b hb
    rw [hf.strerror_eq] at hb
    obtain ⟨hno, hm0b, hne, sblk, hsblk, hgk, hgp⟩ := hstr b hb
    exact ⟨hno, hm0b, fun he => hne (he.trans hf.errno_eq), sblk,
      (hroG b sblk hsblk hgk hgp).trans hsblk, hgk, hgp⟩
  · intro gb hgb
    obtain ⟨gw, hgw, rfl⟩ := List.mem_map.mp (show gb ∈ gzWits.map GzWitness.gzBid by rw [hmg]; exact hgb)
    have hyg : gw.gzBid ∈ gw.ownedList := by simp [GzWitness.ownedList]
    obtain ⟨_, hyb, _⟩ := (hgz gw hgw).owned_heap gw.gzBid hyg
    have hy_own : ctx.owned gw.gzBid := (hown _).mpr (mem_allOwnedList_of_gz hgw hyg)
    have hy_ne_st : gw.gzBid ≠ ctx.ibw.stBid := fun h => hdisj_sg ctx.ibw.stBid
      (List.mem_flatMap.mpr ⟨_, hsw0_mem, by simp [StreamWit.ownedList, InflateBackWitness.ownedList]⟩)
      (List.mem_flatMap.mpr ⟨gw, hgw, h ▸ hyg⟩)
    exact (hsafe gw.gzBid hgb).congr_block (hpres_ret gw.gzBid (Option.isSome_iff_exists.mpr ⟨_, hyb⟩)
      (fun h => ctx.hsb_not_own (h ▸ hy_own)) hy_ne_st (fun h => hnot_own_win (h ▸ hy_own))) hf.strerror_eq

/-- Restore `ZlibInv` and all `ZlibInv_to_ContractSafe` obligations at `return ret;` after freeing
`ctx.stkBlks`. -/
theorem InfbackFrame.exit_to_contractPost {ctx : InfbackCtx} {m m_ret : Mem} {os : OSState}
    {args : List Val} {r : BitVec 32}
    (hf : InfbackFrame ctx m os)
    (hargs : ∃ a1 a2 a3 a4, args = [.ptr ctx.sb 0, a1, a2, a3, a4])
    (hibw_exit : InflateBackInv ctx.prog.tags (m.freeStack ctx.stkBlks) (.ptr ctx.sb 0) ctx.ibw)
    (hblks_ret : ∀ b, m_ret.blocks b = (m.freeStack ctx.stkBlks).blocks b) :
    ∃ owned' v',
      inflateBack_contract.post ctx.prog.tags ctx.owned ctx.v ctx.mInit args (.int .i32 r) m_ret v' ∧
      ZlibInv ctx.prog ctx.gEnv ctx.m0 ctx.os0 v' owned' m_ret os ∧
      OwnedFresh ctx.mInit ctx.owned owned' ∧
      OSStepPreserved ctx.mInit ctx.osInit os ∧
      FramePreserved ctx.mInit m_ret (fun b =>
        ctx.owned b ∨ owned' b ∨
        inflateBack_contract.modSet ctx.prog.tags ctx.owned ctx.v ctx.mInit args b ∨
        ctx.userWrite b ∨ b = ctx.osInit.errnoBlk ∨
        ctx.osInit.strerrorBlk = some b ∨ os.strerrorBlk = some b) ∧
      NoHeapLeak ctx.mInit m_ret owned' ∧
      (v'.isEmpty → ∀ b, ¬ owned' b) := by
  rcases hargs with ⟨a1, a2, a3, a4, rfl⟩
  have hpres_ret : ∀ b, (ctx.mInit.blocks b).isSome = true →
      b ≠ ctx.sb → b ≠ ctx.ibw.stBid → b ≠ ctx.ibw.winBid → m_ret.blocks b = ctx.mInit.blocks b := by
    intro b hb h1 h2 h3
    rw [hblks_ret b, freeStack_blocks_not_mem m ctx.stkBlks (InfbackFrame.not_stk_of_init_some hb)]
    exact hf.pres_other b hb h1 h2 h3
  have hnew_ret : ∀ b blk, ctx.mInit.blocks b = none → m_ret.blocks b = some blk →
      blk.kind = .global ∧ blk.perm = .ro := by
    intro b blk hnone hs
    rw [hblks_ret b] at hs
    by_cases hmem : b ∈ ctx.stkBlks
    · obtain ⟨sblk, hsblk, hsk⟩ := hf.stk_kind b hmem
      rw [freeStack_blocks_mem_stack m ctx.stkBlks hmem hsblk hsk] at hs; cases hs
    · rw [freeStack_blocks_not_mem m ctx.stkBlks hmem] at hs
      exact hf.new_ro b blk hnone hs hmem
  have hibw_ret : InflateBackInv ctx.prog.tags m_ret (.ptr ctx.sb 0) ctx.ibw := by
    have hwin_r : Writable m_ret (.ptr ctx.ibw.winBid ctx.ibw.winOff) (2 ^ ctx.ibw.wbits) := by
      rcases hibw_exit.2.2.2.2.2.1 with ⟨_, _, wblk, hinj, hwb, hwp, hwin⟩; cases hinj
      exact ⟨ctx.ibw.winBid, ctx.ibw.winOff, wblk, rfl, (hblks_ret _).trans hwb, hwp, hwin⟩
    have hsa_r : readField? ctx.prog.tags m_ret (.ptr ctx.sb 0) "z_stream_s" "state" =
          readField? ctx.prog.tags (m.freeStack ctx.stkBlks) (.ptr ctx.sb 0) "z_stream_s" "state" ∧
        readField? ctx.prog.tags m_ret (.ptr ctx.sb 0) "z_stream_s" "zalloc" =
          readField? ctx.prog.tags (m.freeStack ctx.stkBlks) (.ptr ctx.sb 0) "z_stream_s" "zalloc" ∧
        readField? ctx.prog.tags m_ret (.ptr ctx.sb 0) "z_stream_s" "zfree" =
          readField? ctx.prog.tags (m.freeStack ctx.stkBlks) (.ptr ctx.sb 0) "z_stream_s" "zfree" ∧
        readField? ctx.prog.tags m_ret (.ptr ctx.sb 0) "z_stream_s" "opaque" =
          readField? ctx.prog.tags (m.freeStack ctx.stkBlks) (.ptr ctx.sb 0) "z_stream_s" "opaque" :=
      ⟨readField?_congr_block _ (hblks_ret _), readField?_congr_block _ (hblks_ret _),
       readField?_congr_block _ (hblks_ret _), readField?_congr_block _ (hblks_ret _)⟩
    exact InflateBackInv.congr_blocks (hblks_ret _) hwin_r hsa_r hibw_exit
  have hmod_sb : inflateBack_contract.modSet ctx.prog.tags ctx.owned ctx.v ctx.mInit
      [.ptr ctx.sb 0, a1, a2, a3, a4] ctx.sb := by
    dsimp only [inflateBack_contract, writesStream, writes]
    exact ⟨.ptr ctx.sb 0, .head _, rfl⟩
  have hmod_win : inflateBack_contract.modSet ctx.prog.tags ctx.owned ctx.v ctx.mInit
      [.ptr ctx.sb 0, a1, a2, a3, a4] ctx.ibw.winBid := by
    dsimp only [inflateBack_contract, writesStream, writes]
    rw [ctx.hibw0.2.2.2.2.2.2.1, Option.getD_some, ctx.hibw0.2.2.2.2.2.2.2.2.2.2.1, Option.getD_some]
    exact ⟨.ptr ctx.ibw.winBid ctx.ibw.winOff, .tail _ (.head _), rfl⟩
  have hfp_final : FramePreserved ctx.mInit m_ret (fun b =>
      ctx.owned b ∨ ctx.owned b ∨
      inflateBack_contract.modSet ctx.prog.tags ctx.owned ctx.v ctx.mInit
        [.ptr ctx.sb 0, a1, a2, a3, a4] b ∨
      ctx.userWrite b ∨ b = ctx.osInit.errnoBlk ∨
      ctx.osInit.strerrorBlk = some b ∨ os.strerrorBlk = some b) := by
    refine ⟨fun b hsome hna => hpres_ret b hsome
      (fun h => hna (Or.inr (Or.inr (Or.inl (h ▸ hmod_sb)))))
      (fun h => hna (Or.inl (h ▸ ctx.hown_st)))
      (fun h => hna (Or.inr (Or.inr (Or.inl (h ▸ hmod_win))))),
      fun b blk hnone hs _ => hnew_ret b blk hnone hs⟩
  have hnhl : NoHeapLeak ctx.mInit m_ret ctx.owned := by
    intro b blk hs hk
    cases hm0b : ctx.mInit.blocks b with
    | some _ => exact Or.inl rfl
    | none => obtain ⟨hgk, _⟩ := hnew_ret b blk hm0b hs; rw [hk] at hgk; cases hgk
  have hos_step : OSStepPreserved ctx.mInit ctx.osInit os :=
    ⟨hf.errno_eq, hf.budget_mono, fun b hb => Or.inl (hf.strerror_eq ▸ hb)⟩
  have hInv_ret := hf.restore_zlibInv hibw_ret hblks_ret hpres_ret
  exact ⟨ctx.owned, ctx.v, by simp [Zlib.Infback.inflateBack_contract], hInv_ret,
    fun _ ho => Or.inl ho, hos_step, hfp_final, hnhl, fun hv_emp => hInv_ret.empty_owned hv_emp⟩

end Zlib.Proof.Infback
