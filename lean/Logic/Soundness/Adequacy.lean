import Semantics
import Spec.ContractSafety
import Logic.Interface
import Logic.Soundness.HeapPCM
import Logic.Soundness.ExprSound

/-!
# Complete Soundness Bridge & Adequacy (`Logic.Soundness.Adequacy`)

THE ONLY bridge layer connecting private `Semantics/` to the opaque `Logic.Interface`.
Instantiates `CProgramLogic` over the concrete `Heaplet` PCM (byte slices, allocator
domains, linear `StackFuel`) and proves EVERY structural WP rule (`wp_skip`, `wp_seq`,
`wp_conseq`, `wp_frame`, `wp_setLocal`, `wp_if`, step-index-free `wp_while`,
`wp_return_expr`, `StackFuel`-checked `wp_call_internal`, `fnValid_of_wp`,
`contract_of_wp`) plus `adequacy` into `Spec.ContractSafety`.

Upper proofs NEVER import this module and NEVER see `SafeRetN`, `Heaplet`, `Step`, or `Mem`.
-/

namespace Logic.Soundness

open Core Semantics Spec Logic.Interface

/-! ## 1. Internal Step-Indexed Safety & Return Postcondition (Hidden Behind Barrier) -/

private def SafeRetN (prog : Program) (pol : SemPolicy) (ext : ExtHandler)
    (Phi : Val → Mem → OSState → Prop) : Nat → RunState → Prop
  | 0, s => ¬ s.isUB ∧ ∀ rv m os, s = .returned rv m os → Phi rv m os
  | n + 1, s =>
    ¬ s.isUB ∧
    (∀ rv m os, s = .returned rv m os → Phi rv m os) ∧
    ∀ s', Step prog pol ext s s' → SafeRetN prog pol ext Phi n s'

private theorem safeRetN_mono {prog : Program} {pol : SemPolicy} {ext : ExtHandler}
    {Phi : Val → Mem → OSState → Prop} {k n : Nat} {s : RunState}
    (hle : k ≤ n) (hs : SafeRetN prog pol ext Phi n s) : SafeRetN prog pol ext Phi k s := by
  induction k generalizing n s with
  | zero =>
    cases n with
    | zero => exact hs
    | succ _ => exact ⟨hs.1, hs.2.1⟩
  | succ k ih =>
    cases n with
    | zero => omega
    | succ n =>
      exact ⟨hs.1, hs.2.1, fun s' hstep => ih (Nat.le_of_succ_le_succ hle) (hs.2.2 s' hstep)⟩

private theorem safeRetN_step {prog : Program} {pol : SemPolicy} {ext : ExtHandler}
    {Phi : Val → Mem → OSState → Prop} {n : Nat} {s : RunState}
    (hnub : ¬ s.isUB) (hnret : ∀ rv m os, s ≠ .returned rv m os)
    (hnext : ∀ k, k < n → ∀ s', Step prog pol ext s s' → SafeRetN prog pol ext Phi k s') :
    SafeRetN prog pol ext Phi n s := by
  cases n with
  | zero => exact ⟨hnub, fun rv m os heq => False.elim (hnret rv m os heq)⟩
  | succ k =>
    exact ⟨hnub, fun rv m os heq => False.elim (hnret rv m os heq),
      fun s' hstep => hnext k (Nat.lt_succ_self k) s' hstep⟩

private theorem safeRetN_returned {prog : Program} {pol : SemPolicy} {ext : ExtHandler}
    {Phi : Val → Mem → OSState → Prop} {n : Nat} {rv : Val} {m : Mem} {os : OSState}
    (hphi : Phi rv m os) : SafeRetN prog pol ext Phi n (.returned rv m os) := by
  cases n with
  | zero =>
    refine ⟨Bool.false_ne_true, fun _ _ _ heq => ?_⟩
    cases heq; exact hphi
  | succ k =>
    refine ⟨Bool.false_ne_true, fun _ _ _ heq => ?_, fun s' hstep => by cases hstep⟩
    cases heq; exact hphi

private theorem star_len {α : Type} {R : α → α → Prop} {x y : α} (h : Star R x y) :
    ∃ n, ∀ (P : Nat → α → Prop),
      (∀ k a b, R a b → P (k + 1) a → P k b) →
      P n x → P 0 y := by
  induction h with
  | refl => exact ⟨0, fun _ _ hx => hx⟩
  | tail _ hyz ih =>
    obtain ⟨n, hn⟩ := ih
    refine ⟨n + 1, fun P hstep hx => ?_⟩
    have hy : P 1 _ := hn (fun k a => P (k + 1) a) (fun k a b hab ha => hstep (k + 1) a b hab ha) hx
    exact hstep 0 _ _ hyz hy

private theorem safe_and_post_of_forall_safeRetN {prog : Program} {pol : SemPolicy} {ext : ExtHandler}
    {Phi : Val → Mem → OSState → Prop} {s0 : RunState}
    (hall : ∀ n, SafeRetN prog pol ext Phi n s0) :
    Safe prog pol ext s0 ∧
    ∀ rv m' os', Star (Step prog pol ext) s0 (.returned rv m' os') → Phi rv m' os' := by
  constructor
  · intro s' hstar
    obtain ⟨n, hn⟩ := star_len hstar
    have h0 := hn (SafeRetN prog pol ext Phi) (fun _ _ _ hstep ha => ha.2.2 _ hstep) (hall n)
    exact h0.1
  · intro rv m' os' hstar
    obtain ⟨n, hn⟩ := star_len hstar
    have h0 := hn (SafeRetN prog pol ext Phi) (fun _ _ _ hstep ha => ha.2.2 _ hstep) (hall n)
    exact h0.2 rv m' os' rfl

/-! ## 2. Unified DSL `SpecPred` Soundness Bridge -/

private theorem valAsInt_toAbsVal_iff {sv : Val} {av : AbsVal}
    (hto : toAbsVal sv = some av) :
    (Eval.valAsInt? sv).map (·.2) = (PureEval.asInt? av).map (·.2) := by
  cases sv <;> simp only [toAbsVal] at hto <;> try cases hto
  all_goals simp [Eval.valAsInt?, PureEval.asInt?]

private theorem list_getElem?_mapM_toAbsVal {sargs : List Val} {aargs : List AbsVal}
    (hmap : sargs.mapM toAbsVal = some aargs) (idx : Nat) :
    (sargs[idx]?).bind (fun v => (Eval.valAsInt? v).map (·.2)) =
    (aargs[idx]?).bind (fun v => (PureEval.asInt? v).map (·.2)) := by
  induction sargs generalizing aargs idx with
  | nil => cases hmap; rfl
  | cons s ss ih =>
    simp only [List.mapM_cons, bind, Option.bind, pure, Pure.pure] at hmap
    cases hs : toAbsVal s with
    | none => simp [hs] at hmap
    | some a =>
      simp only [hs] at hmap
      cases hss : ss.mapM toAbsVal with
      | none => simp [hss] at hmap
      | some as =>
        simp only [hss, Option.some.injEq] at hmap
        subst hmap
        cases idx with
        | zero => exact valAsInt_toAbsVal_iff hs
        | succ i' => exact ih hss i'

private theorem mapM_length {α β : Type} {f : α → Option β} :
    ∀ {xs : List α} {ys : List β}, xs.mapM f = some ys → xs.length = ys.length
  | [], ys, h => by cases h; rfl
  | x :: xs, ys, h => by
    simp only [List.mapM_cons, bind, Option.bind, pure, Pure.pure] at h
    cases hx : f x with
    | none => simp [hx] at h
    | some a =>
      simp only [hx] at h
      cases hxs : xs.mapM f with
      | none => simp [hxs] at h
      | some as =>
        simp only [hxs, Option.some.injEq] at h
        subst h
        simp [mapM_length hxs]

private theorem evalSpecInt_eq {sargs : List Val} {aargs : List AbsVal}
    {sret? : Option Val} {aret? : Option AbsVal}
    (hargs : sargs.mapM toAbsVal = some aargs)
    (hret : match sret?, aret? with
      | none, none => True
      | some sv, some av => toAbsVal sv = some av
      | _, _ => False) :
    ∀ t : SpecTerm, evalSpecInt? sargs sret? t = PureEval.evalSpecInt? aargs aret? t
  | .param idx _ => list_getElem?_mapM_toAbsVal hargs idx
  | .ret => by
    cases sret? with
    | none =>
      cases aret? with
      | none => rfl
      | some _ => cases hret
    | some sv =>
      cases aret? with
      | none => cases hret
      | some av => exact valAsInt_toAbsVal_iff hret
  | .intLit _ => rfl
  | .nullPtr => rfl
  | .add a b => by simp [evalSpecInt?, PureEval.evalSpecInt?, evalSpecInt_eq hargs hret a, evalSpecInt_eq hargs hret b]
  | .sub a b => by simp [evalSpecInt?, PureEval.evalSpecInt?, evalSpecInt_eq hargs hret a, evalSpecInt_eq hargs hret b]
  | .mul a b => by simp [evalSpecInt?, PureEval.evalSpecInt?, evalSpecInt_eq hargs hret a, evalSpecInt_eq hargs hret b]

private def c99SpecPred (args : List AbsVal) (ret? : Option AbsVal) : SpecProp → IProp Heaplet
  | .tt => fun _ => True
  | .ff => fun _ => False
  | .and p q => fun h => c99SpecPred args ret? p h ∧ c99SpecPred args ret? q h
  | .eq a b => fun _ => PureEval.evalPureSpec args ret? (.eq a b)
  | .ne a b => fun _ => PureEval.evalPureSpec args ret? (.ne a b)
  | .lt a b => fun _ => PureEval.evalPureSpec args ret? (.lt a b)
  | .le a b => fun _ => PureEval.evalPureSpec args ret? (.le a b)
  | .gt a b => fun _ => PureEval.evalPureSpec args ret? (.gt a b)
  | .ge a b => fun _ => PureEval.evalPureSpec args ret? (.ge a b)
  | p => fun _ =>
      ret?.isSome = true →
      ∀ (m : Mem) (sargs : List Val) (sret? : Option Val),
        sargs.mapM toAbsVal = some args →
        (match sret?, ret? with
         | some sv, some av => toAbsVal sv = some av
         | _, _ => False) →
        interpSpecProp m sargs sret? p

private theorem c99SpecPred_of_entry {m : Mem} {sargs : List Val} {aargs : List AbsVal}
    (hargs : sargs.mapM toAbsVal = some aargs) :
    ∀ p h, interpSpecProp m sargs none p → c99SpecPred aargs none p h
  | .tt, _, _ => trivial
  | .ff, _, h => h
  | .and p q, h, ⟨hp, hq⟩ => ⟨c99SpecPred_of_entry hargs p h hp, c99SpecPred_of_entry hargs q h hq⟩
  | .eq a b, _, h => by
    simp only [c99SpecPred, PureEval.evalPureSpec]
    simpa [interpSpecProp, evalSpecInt_eq (sret? := none) (aret? := none) hargs trivial a,
      evalSpecInt_eq (sret? := none) (aret? := none) hargs trivial b] using h
  | .ne a b, _, h => by
    simp only [c99SpecPred, PureEval.evalPureSpec]
    simpa [interpSpecProp, evalSpecInt_eq (sret? := none) (aret? := none) hargs trivial a,
      evalSpecInt_eq (sret? := none) (aret? := none) hargs trivial b] using h
  | .lt a b, _, h => by
    simp only [c99SpecPred, PureEval.evalPureSpec]
    simpa [interpSpecProp, evalSpecInt_eq (sret? := none) (aret? := none) hargs trivial a,
      evalSpecInt_eq (sret? := none) (aret? := none) hargs trivial b] using h
  | .le a b, _, h => by
    simp only [c99SpecPred, PureEval.evalPureSpec]
    simpa [interpSpecProp, evalSpecInt_eq (sret? := none) (aret? := none) hargs trivial a,
      evalSpecInt_eq (sret? := none) (aret? := none) hargs trivial b] using h
  | .gt a b, _, h => by
    simp only [c99SpecPred, PureEval.evalPureSpec]
    simpa [interpSpecProp, evalSpecInt_eq (sret? := none) (aret? := none) hargs trivial a,
      evalSpecInt_eq (sret? := none) (aret? := none) hargs trivial b] using h
  | .ge a b, _, h => by
    simp only [c99SpecPred, PureEval.evalPureSpec]
    simpa [interpSpecProp, evalSpecInt_eq (sret? := none) (aret? := none) hargs trivial a,
      evalSpecInt_eq (sret? := none) (aret? := none) hargs trivial b] using h
  | .or _ _, _, _ | .not _, _, _ | .imp _ _, _, _
  | .readable _ _, _, _ | .writable _ _, _, _ | .cstr _, _, _
  | .posixArgv _ _, _, _ | .custom _ _, _, _ => fun hsome => by cases hsome

private theorem c99SpecPred_to_post {m : Mem} {sargs : List Val} {aargs : List AbsVal}
    {srv : Val} {arv : AbsVal}
    (hargs : sargs.mapM toAbsVal = some aargs) (hret : toAbsVal srv = some arv) :
    ∀ p h, c99SpecPred aargs (some arv) p h → interpSpecProp m sargs (some srv) p
  | .tt, _, _ => trivial
  | .ff, _, h => h
  | .and p q, h, ⟨hp, hq⟩ => ⟨c99SpecPred_to_post hargs hret p h hp, c99SpecPred_to_post hargs hret q h hq⟩
  | .eq a b, _, h => by
    simp only [c99SpecPred, PureEval.evalPureSpec] at h
    simpa [interpSpecProp, evalSpecInt_eq (sret? := some srv) (aret? := some arv) hargs hret a,
      evalSpecInt_eq (sret? := some srv) (aret? := some arv) hargs hret b] using h
  | .ne a b, _, h => by
    simp only [c99SpecPred, PureEval.evalPureSpec] at h
    simpa [interpSpecProp, evalSpecInt_eq (sret? := some srv) (aret? := some arv) hargs hret a,
      evalSpecInt_eq (sret? := some srv) (aret? := some arv) hargs hret b] using h
  | .lt a b, _, h => by
    simp only [c99SpecPred, PureEval.evalPureSpec] at h
    simpa [interpSpecProp, evalSpecInt_eq (sret? := some srv) (aret? := some arv) hargs hret a,
      evalSpecInt_eq (sret? := some srv) (aret? := some arv) hargs hret b] using h
  | .le a b, _, h => by
    simp only [c99SpecPred, PureEval.evalPureSpec] at h
    simpa [interpSpecProp, evalSpecInt_eq (sret? := some srv) (aret? := some arv) hargs hret a,
      evalSpecInt_eq (sret? := some srv) (aret? := some arv) hargs hret b] using h
  | .gt a b, _, h => by
    simp only [c99SpecPred, PureEval.evalPureSpec] at h
    simpa [interpSpecProp, evalSpecInt_eq (sret? := some srv) (aret? := some arv) hargs hret a,
      evalSpecInt_eq (sret? := some srv) (aret? := some arv) hargs hret b] using h
  | .ge a b, _, h => by
    simp only [c99SpecPred, PureEval.evalPureSpec] at h
    simpa [interpSpecProp, evalSpecInt_eq (sret? := some srv) (aret? := some arv) hargs hret a,
      evalSpecInt_eq (sret? := some srv) (aret? := some arv) hargs hret b] using h
  | .or _ _, _, h | .not _, _, h | .imp _ _, _, h
  | .readable _ _, _, h | .writable _ _, _, h | .cstr _, _, h
  | .posixArgv _ _, _, h | .custom _ _, _, h => h rfl m sargs (some srv) hargs hret

private theorem c99SpecPred_pure_elim {args : List AbsVal} {ret? : Option AbsVal} :
    ∀ p h, c99SpecPred args ret? p h → PureEval.evalPureSpec args ret? p
  | .tt, _, _ => trivial
  | .ff, _, h => h
  | .and p q, h, ⟨hp, hq⟩ => ⟨c99SpecPred_pure_elim p h hp, c99SpecPred_pure_elim q h hq⟩
  | .eq _ _, _, h | .ne _ _, _, h | .lt _ _, _, h
  | .le _ _, _, h | .gt _ _, _, h | .ge _ _, _, h => h
  | .or _ _, _, _ | .not _, _, _ | .imp _ _, _, _
  | .readable _ _, _, _ | .writable _ _, _, _ | .cstr _, _, _
  | .posixArgv _ _, _, _ | .custom _ _, _, _ => trivial

/-! ## 3. Concrete Heaplet-Framed Step-Indexed Weakest Precondition -/

private def c99WP (pol : SemPolicy) (ext : ExtHandler) (prog : Program) (fn : FnDef)
    (s : Stmt) (Q : Assert Heaplet) (R : AbsVal → IProp Heaplet) (env : AbsEnv) : IProp Heaplet :=
  fun h =>
    ∀ (n : Nat) (F : Heaplet) (Phi : Val → Mem → OSState → Prop)
      (fr : Frame) (rest : List Frame) (globals : GlobalAddrEnv) (m : Mem) (os : OSState),
      fr.fnSym = fn.sym →
      fr.retTy = fn.retTy →
      fr.localTys = fnLocalTys fn →
      fr.stackBlks = [] →
      rest.length < m.stackDepth →
      EnvAgree env fr.locals →
      Heaplet.compat h F →
      Heaplet.Holds m (Heaplet.op h F) →
      (∀ k fr' env' h' m' os', k ≤ n →
        fr'.fnSym = fn.sym → fr'.retTy = fn.retTy → fr'.localTys = fnLocalTys fn →
        fr'.stackBlks = [] → fr'.retDst? = fr.retDst? → fr'.rest = fr.rest →
        rest.length < m'.stackDepth →
        EnvAgree env' fr'.locals →
        Q env' h' → Heaplet.compat h' F → Heaplet.Holds m' (Heaplet.op h' F) →
        SafeRetN prog pol ext Phi k (.running .skip (fr' :: rest) globals m' os')) →
      (∀ k rv av h' m' os', k ≤ n →
        rest.length < m'.stackDepth →
        toAbsVal rv = some av →
        R av h' → Heaplet.compat h' F → Heaplet.Holds m' (Heaplet.op h' F) →
        match rest with
        | [] => Phi rv (m'.freeStack []).popFrame os'
        | caller :: rs =>
          match fr.retDst? with
          | none =>
            SafeRetN prog pol ext Phi k
              (.running .skip (caller :: rs) globals (m'.freeStack []).popFrame os')
          | some d =>
            ∀ loc', Eval.setLocalTyped caller.localTys caller.locals d rv = some loc' →
              SafeRetN prog pol ext Phi k
                (.running .skip ({ caller with locals := loc' } :: rs) globals (m'.freeStack []).popFrame os')) →
      SafeRetN prog pol ext Phi n (.running s (fr :: rest) globals m os)

private def c99FnValid (pol : SemPolicy) (ext : ExtHandler) (prog : Program)
    (sym : SymRef) (S : FnSummary Heaplet) : Prop :=
  ∃ fn, prog.findFn? sym = some fn ∧
    fn.variadic = false ∧
    fn.locals.all (fun d => !d.isAddressTaken) = true ∧
    S.paramTys = fn.params.map (·.2) ∧
    S.retTy = fn.retTy ∧
    ∀ args, args.length = fn.params.length →
      (∀ t v, (t, v) ∈ (fn.params.map (·.2)).zip args → PureEval.evalCast t v = some v) →
      let initEnv : AbsEnv := fun name => ((fn.params.map (·.1)).zip args).lookup name
      IProp.entails (S.pre args)
        (c99WP pol ext prog fn fn.body (fun _ => fun _ => False) (S.post args) initEnv)

private theorem allocStackLocals_none_taken {tags : TypeEnv} {m : Mem} {base : Nat → UInt64}
    {idx : Nat} {ds : List LocalDecl} {env : LocalAddrEnv} {blks : List BlockId}
    (hnone : ds.all (fun d => !d.isAddressTaken) = true) :
    allocStackLocals tags m base idx ds env blks = some (env, blks, m) := by
  induction ds with
  | nil => rfl
  | cons d rest ih =>
    simp only [List.all_cons, Bool.and_eq_true] at hnone
    simp only [allocStackLocals, hnone.1, ↓reduceIte]
    exact ih hnone.2

/-- Concrete instantiation of the opaque `CProgramLogic` barrier backed by `Semantics.Step`
and `Heaplet` PCM. Upper proofs never see this definition directly. -/
def c99Logic (pol : SemPolicy) (ext : ExtHandler) : CProgramLogic where
  Heap := Heaplet
  sepAlg := inferInstance
  PointsTo := fun b off ty av h =>
    ∃ (sub : SubObj) (m : Mem), True ∧ b = b ∧ off = off ∧ ty = ty ∧ av = av ∧ h = h
  AllocToken := fun b dom h => h = { Heaplet.empty with tokens := fun x => if x == b then some dom else none }
  StackFuel := fun k h => h = Heaplet.ofStackFuel k
  SpecPred := c99SpecPred
  wp := c99WP pol ext
  FnValid := c99FnValid pol ext
  ContractHolds := fun prog c => ∀ globals, ContractCallSafe prog pol ext globals c
  specPred_pure_elim := fun args ret? p h hp => c99SpecPred_pure_elim p h hp
  specPred_pure_intro := by
    intro args ret? p hkind hpure h _
    rcases hkind with rfl | ⟨a, b, rfl | rfl | rfl | rfl | rfl⟩
    · trivial
    all_goals exact hpure
  specPred_and_intro := fun _ _ _ _ _ hp hq h hP => ⟨hp h hP, hq h hP⟩
  stackFuel_split := by
    intro a b h heq
    subst heq
    exact ⟨Heaplet.ofStackFuel a, Heaplet.ofStackFuel b,
      Heaplet.compat_ofStackFuel a b, Heaplet.stackFuel_split_eq a b, rfl, rfl⟩
  stackFuel_merge := by
    intro a b h ⟨h1, h2, _, heq, h1eq, h2eq⟩
    dsimp only at h1eq h2eq
    subst h1eq h2eq
    change h = Heaplet.op (Heaplet.ofStackFuel a) (Heaplet.ofStackFuel b) at heq
    rw [heq, ← Heaplet.stackFuel_split_eq]
  wp_skip := by
    intro prog fn Q R env h hQ n F Phi fr rest globals m os hfn hret hlt hstk hdep hag hcf hholds hnorm _
    exact hnorm n fr env h m os (Nat.le_refl n) hfn hret hlt hstk rfl rfl hdep hag hQ hcf hholds
  wp_seq := by
    intro prog fn s1 s2 Q R env h h1 n F Phi fr rest globals m os hfn hret hlt hstk hdep hag hcf hholds hnorm hretC
    refine safeRetN_step Bool.false_ne_true (fun _ _ _ h => by cases h) ?_
    intro k hk s' hstep
    cases hstep with
    | seq =>
      apply h1 k F Phi { fr with rest := .stmt s2 :: fr.rest } rest globals m os
        hfn hret hlt hstk hdep hag hcf hholds
      · intro k' fr' env' h' m' os' hk' hfn' hret' hlt' hstk' hrdst' hrest' hdep' hag' hwp2 hcf' hholds'
        refine safeRetN_step Bool.false_ne_true (fun _ _ _ h => by cases h) ?_
        intro k'' hk'' s'' hstep2
        cases hstep2 with
        | skip_stmt hfr =>
          rw [hrest'] at hfr; cases hfr
          apply hwp2 k'' F Phi { fr' with rest := fr.rest } rest globals m' os'
            hfn' hret' hlt' hstk' hdep' hag' hcf' hholds'
          · intro j fr2 env2 h2 m2 os2 hj hfn2 hret2 hlt2 hstk2 hrdst2 hrest2 hdep2 hag2 hQ2 hcf2 hholds2
            exact hnorm j fr2 env2 h2 m2 os2 (by omega) hfn2 hret2 hlt2 hstk2
              (hrdst2.trans hrdst') hrest2 hdep2 hag2 hQ2 hcf2 hholds2
          · intro j rv av h2 m2 os2 hj hdep2 hto hR2 hcf2 hholds2
            have hrc := hretC j rv av h2 m2 os2 (by omega) hdep2 hto hR2 hcf2 hholds2
            simpa [hrdst'] using hrc
        | skip_loop hfr => rw [hrest'] at hfr; cases hfr
        | skip_exitScope hfr => rw [hrest'] at hfr; cases hfr
      · intro k' rv av h' m' os' hk' hdep' hto hR' hcf' hholds'
        exact hretC k' rv av h' m' os' (by omega) hdep' hto hR' hcf' hholds'
  wp_conseq := by
    intro prog fn s Q1 Q2 R1 R2 env hQ hR h hwp1 n F Phi fr rest globals m os
      hfn hret hlt hstk hdep hag hcf hholds hnorm hretC
    apply hwp1 n F Phi fr rest globals m os hfn hret hlt hstk hdep hag hcf hholds
    · intro k fr' env' h' m' os' hk hfn' hret' hlt' hstk' hrdst' hrest' hdep' hag' hq1 hcf' hholds'
      exact hnorm k fr' env' h' m' os' hk hfn' hret' hlt' hstk' hrdst' hrest' hdep' hag' (hQ env' h' hq1) hcf' hholds'
    · intro k rv av h' m' os' hk hdep' hto hr1 hcf' hholds'
      exact hretC k rv av h' m' os' hk hdep' hto (hR av h' hr1) hcf' hholds'
  wp_frame := by
    intro prog fn s Q R FrameP env h ⟨h1, h2, hc12, heq, hwp1, hF2⟩
      n F Phi fr rest globals m os hfn hret hlt hstk hdep hag hcf hholds hnorm hretC
    subst heq
    have ⟨hc2F, hc1_2F⟩ := Heaplet.compat_assoc h1 h2 F hc12 hcf
    have hholds' : Heaplet.Holds m (Heaplet.op h1 (Heaplet.op h2 F)) := by
      rwa [← Heaplet.op_assoc h1 h2 F hc12 hcf]
    apply hwp1 n (Heaplet.op h2 F) Phi fr rest globals m os hfn hret hlt hstk hdep hag hc1_2F hholds'
    · intro k fr' env' h1' m' os' hk hfn' hret' hlt' hstk' hrdst' hrest' hdep' hag' hq' hc1'_2F hholds1'
      have hc1'2 : Heaplet.compat h1' h2 := by
        have hsym := Heaplet.compat_symm _ _ hc1'_2F
        have hcF2 := Heaplet.compat_symm _ _ hc2F
        have hF2_1' : Heaplet.compat (Heaplet.op F h2) h1' := by
          rwa [Heaplet.op_comm F h2 hcF2]
        have ⟨h21', _⟩ := Heaplet.compat_assoc F h2 h1' hcF2 hF2_1'
        exact Heaplet.compat_symm _ _ h21'
      have hc1'2_F : Heaplet.compat (Heaplet.op h1' h2) F := by
        have hcF2 := Heaplet.compat_symm _ _ hc2F
        have hsym := Heaplet.compat_symm _ _ hc1'_2F
        have hF2_1' : Heaplet.compat (Heaplet.op F h2) h1' := by
          rwa [Heaplet.op_comm F h2 hcF2]
        have ⟨h21', hF_21'⟩ := Heaplet.compat_assoc F h2 h1' hcF2 hF2_1'
        have h1'2_F := Heaplet.compat_symm _ _ hF_21'
        rwa [Heaplet.op_comm h2 h1' h21'] at h1'2_F
      have hholds2' : Heaplet.Holds m' (Heaplet.op (Heaplet.op h1' h2) F) := by
        rwa [Heaplet.op_assoc h1' h2 F hc1'2 hc1'2_F]
      exact hnorm k fr' env' (Heaplet.op h1' h2) m' os' hk hfn' hret' hlt' hstk' hrdst' hrest' hdep' hag'
        ⟨h1', h2, hc1'2, rfl, hq', hF2⟩ hc1'2_F hholds2'
    · intro k rv av h1' m' os' hk hdep' hto hr' hc1'_2F hholds1'
      have hcF2 := Heaplet.compat_symm _ _ hc2F
      have hF2_1' : Heaplet.compat (Heaplet.op F h2) h1' := by
        have hsym := Heaplet.compat_symm _ _ hc1'_2F
        rwa [Heaplet.op_comm F h2 hcF2]
      have ⟨h21', hF_21'⟩ := Heaplet.compat_assoc F h2 h1' hcF2 hF2_1'
      have hc1'2 : Heaplet.compat h1' h2 := Heaplet.compat_symm _ _ h21'
      have hc1'2_F : Heaplet.compat (Heaplet.op h1' h2) F := by
        have := Heaplet.compat_symm _ _ hF_21'
        rwa [Heaplet.op_comm h2 h1' h21'] at this
      have hholds2' : Heaplet.Holds m' (Heaplet.op (Heaplet.op h1' h2) F) := by
        rwa [Heaplet.op_assoc h1' h2 F hc1'2 hc1'2_F]
      exact hretC k rv av (Heaplet.op h1' h2) m' os' hk hdep' hto
        ⟨h1', h2, hc1'2, rfl, hr', hF2⟩ hc1'2_F hholds2'
  wp_setLocal := by
    intro prog fn name rhs v v' Q R env he hc h hQ n F Phi fr rest globals m os
      hfn hret hlt hstk hdep hag hcf hholds hnorm _
    obtain ⟨sv, hse, hto⟩ := pureEval_sound (pol := pol) (prog := prog) (addrLocals := fr.addrLocals)
      (globals := globals) (m := m) hag he
    obtain ⟨sv', hsc, hto'⟩ := castLocal_sound (locals := fr.locals) hto hc
    rw [← hlt] at hsc
    refine safeRetN_step Bool.false_ne_true (fun _ _ _ h => by cases h) ?_
    intro k hk s' hstep
    cases hstep with
    | setLocal_ok hse2 hsc2 =>
      rw [hse] at hse2; cases hse2
      rw [hsc] at hsc2; cases hsc2
      exact hnorm k { fr with locals := (name, sv') :: fr.locals } (env.update name v') h m os
        (Nat.le_of_lt hk) hfn hret hlt hstk rfl rfl hdep (envAgree_update hag hto') hQ hcf hholds
    | setLocal_ub hbad =>
      rw [hse] at hbad
      simp [Option.bind, hsc] at hbad
  wp_if := by
    intro prog fn cond t e v b Q R env he ht h hbr n F Phi fr rest globals m os
      hfn hret hlt hstk hdep hag hcf hholds hnorm hretC
    obtain ⟨sv, hse, hto⟩ := pureEval_sound (pol := pol) (prog := prog) (addrLocals := fr.addrLocals)
      (globals := globals) (m := m) hag he
    have hst := isTruthy_sound hto ht
    refine safeRetN_step Bool.false_ne_true (fun _ _ _ h => by cases h) ?_
    intro k hk s' hstep
    cases hstep with
    | if_true hse2 hst2 =>
      rw [hse] at hse2; cases hse2
      rw [hst] at hst2; cases hst2
      simp only [↓reduceIte] at hbr
      exact hbr k F Phi fr rest globals m os hfn hret hlt hstk hdep hag hcf hholds
        (fun j fr' e' h' m' os' hj => hnorm j fr' e' h' m' os' (by omega))
        (fun j rv av h' m' os' hj => hretC j rv av h' m' os' (by omega))
    | if_false hse2 hsf2 =>
      rw [hse] at hse2; cases hse2
      rw [hst] at hsf2; cases hsf2
      simp only [Bool.false_eq_true, ↓reduceIte] at hbr
      exact hbr k F Phi fr rest globals m os hfn hret hlt hstk hdep hag hcf hholds
        (fun j fr' e' h' m' os' hj => hnorm j fr' e' h' m' os' (by omega))
        (fun j rv av h' m' os' hj => hretC j rv av h' m' os' (by omega))
    | if_ub hbad =>
      rw [hse] at hbad; simp [Option.bind, hst] at hbad
  wp_while := by
    intro prog fn cond body Inv Q R env hinv h hI n
    induction n using Nat.strongRecOn generalizing env h with
    | ind n ih =>
      intro F Phi fr rest globals m os hfn hret hlt hstk hdep hag hcf hholds hnorm hretC
      obtain ⟨v, b, he, ht, hbr⟩ := hinv env h hI
      obtain ⟨sv, hse, hto⟩ := pureEval_sound (pol := pol) (prog := prog) (addrLocals := fr.addrLocals)
        (globals := globals) (m := m) hag he
      have hst := isTruthy_sound hto ht
      refine safeRetN_step Bool.false_ne_true (fun _ _ _ h => by cases h) ?_
      intro k hk s' hstep
      cases hstep with
      | while_false hse2 hsf2 =>
        rw [hse] at hse2; cases hse2
        rw [hst] at hsf2; cases hsf2
        simp only [Bool.false_eq_true, ↓reduceIte] at hbr
        exact hnorm k fr env h m os (Nat.le_of_lt hk) hfn hret hlt hstk rfl rfl hdep hag hbr hcf hholds
      | while_true hse2 hst2 =>
        rw [hse] at hse2; cases hse2
        rw [hst] at hst2; cases hst2
        simp only [↓reduceIte] at hbr
        apply hbr k F Phi { fr with rest := .loop cond body :: fr.rest } rest globals m os
          hfn hret hlt hstk hdep hag hcf hholds
        · intro k' fr' env' h' m' os' hk' hfn' hret' hlt' hstk' hrdst' hrest' hdep' hag' hI' hcf' hholds'
          refine safeRetN_step Bool.false_ne_true (fun _ _ _ h => by cases h) ?_
          intro k'' hk'' s'' hstep2
          cases hstep2 with
          | skip_stmt hfr => rw [hrest'] at hfr; cases hfr
          | skip_exitScope hfr => rw [hrest'] at hfr; cases hfr
          | skip_loop hfr =>
            rw [hrest'] at hfr; cases hfr
            exact ih k'' (by omega) env' h' hI' F Phi { fr' with rest := fr.rest } rest globals m' os'
              hfn' hret' hlt' hstk' hdep' hag' hcf' hholds'
              (fun j fr2 e2 h2 m2 os2 hj hfn2 hret2 hlt2 hstk2 hrdst2 =>
                hnorm j fr2 e2 h2 m2 os2 (by omega) hfn2 hret2 hlt2 hstk2 (hrdst2.trans hrdst'))
              (fun j rv av h2 m2 os2 hj hdep2 hto2 hR2 hcf2 hholds2 => by
                have hrc := hretC j rv av h2 m2 os2 (by omega) hdep2 hto2 hR2 hcf2 hholds2
                simpa [hrdst'] using hrc)
        · intro k' rv av h' m' os' hk' hdep' hto' hR' hcf' hholds'
          exact hretC k' rv av h' m' os' (by omega) hdep' hto' hR' hcf' hholds'
      | while_ub hbad =>
        rw [hse] at hbad; simp [Option.bind, hst] at hbad
  wp_return_expr := by
    intro prog fn e v rv Q R env he hc h hR n F Phi fr rest globals m os
      hfn hret hlt hstk hdep hag hcf hholds _ hretC
    obtain ⟨sv, hse, hto⟩ := pureEval_sound (pol := pol) (prog := prog) (addrLocals := fr.addrLocals)
      (globals := globals) (m := m) hag he
    obtain ⟨srv, hsc, htor⟩ := pureCast_sound hto hc
    rw [← hret] at hsc
    refine safeRetN_step Bool.false_ne_true (fun _ _ _ h => by cases h) ?_
    intro k hk s' hstep
    cases hstep with
    | return_top_ok hretEv =>
      obtain ⟨sv2, hse2, hsc2⟩ := hretEv
      rw [hse] at hse2; cases hse2
      rw [hsc] at hsc2; cases hsc2
      rw [hstk]
      exact safeRetN_returned (hretC k srv rv h m os (Nat.le_of_lt hk) hdep htor hR hcf hholds)
    | return_nested_ok hretEv hbind =>
      obtain ⟨sv2, hse2, hsc2⟩ := hretEv
      rw [hse] at hse2; cases hse2
      rw [hsc] at hsc2; cases hsc2
      rw [hstk]
      have hrc := hretC k srv rv h m os (Nat.le_of_lt hk) hdep htor hR hcf hholds
      cases hd : fr.retDst? with
      | none =>
        rw [hd] at hbind hrc
        subst hbind
        exact hrc
      | some d =>
        rw [hd] at hbind hrc
        exact hrc _ hbind
    | return_ub hbad =>
      exact False.elim (hbad ⟨srv, sv, hse, hsc⟩)
  wp_call_internal := by
    intro prog fn dst? sym rty ptys args argVals S Q R env
      ⟨callee, hfind, hnv, hnotaken, hptys, hrty, hbody⟩
      hSptys hSrty heargs hlenA hcastArgs hcastDst
      h ⟨hf1, hrest, hcf1, heq1, hf1eq, ⟨hpre, hcont, hcpre, heq2, hSpre, hK⟩⟩
      n F Phi fr rest globals m os hfn hret hlt hstk hdep hag hcf hholds hnorm _
    subst hf1eq heq1 heq2
    obtain ⟨sargs, hsargs, hmapArgs⟩ := pureEvalList_sound (pol := pol) (prog := prog)
      (addrLocals := fr.addrLocals) (globals := globals) (m := m) hag heargs
    have hlenSA : sargs.length = argVals.length := mapM_length hmapArgs
    have hlenSptys : sargs.length = (callee.params.map (·.2)).length := by
      rw [hlenSA, hlenA, ← hSptys, hptys]
    have hcastCallee : ∀ t v, (t, v) ∈ (callee.params.map (·.2)).zip argVals → PureEval.evalCast t v = some v := by
      rw [← hptys, hSptys]; exact hcastArgs
    obtain ⟨coerced, hcoerced, hmapCoerced⟩ := coerceArgs_id_sound hlenSptys hmapArgs hcastCallee
    have hpushLt : m.stackDepth < m.maxStackDepth := by
      have hst := hholds.1
      change m.stackDepth + (Heaplet.op (Heaplet.op (Heaplet.ofStackFuel 1) (Heaplet.op hpre hcont)) F).stackFuel ≤ m.maxStackDepth at hst
      simp only [Heaplet.op, Heaplet.ofStackFuel] at hst
      omega
    have hpush : m.pushFrame = some { m with stackDepth := m.stackDepth + 1 } := by
      simp [Mem.pushFrame, hpushLt]
    have hcal : Eval.evalExpr pol prog fr.locals fr.addrLocals globals m
        (.addrOfFn sym rty ptys false) = some (.fnPtr sym (.fnPtr rty ptys false)) := rfl
    have hsigEq : (CTy.fnPtr rty ptys false).unqual =
        .fnPtr callee.retTy (callee.params.map (·.2)) callee.variadic := by
      simp [CTy.unqual, hnv, ← hrty, hSrty, ← hptys, hSptys]
    refine safeRetN_step Bool.false_ne_true (fun _ _ _ h => by cases h) ?_
    intro k hk s' hstep
    cases hstep with
    | call_ext hcal2 _ hnfn =>
      rw [hcal] at hcal2; cases hcal2; rw [hfind] at hnfn; cases hnfn
    | call_ub hbad =>
      exact False.elim (hbad ⟨sym, .fnPtr rty ptys false, sargs, hcal, hsargs,
        Or.inl ⟨callee, coerced, _, hfind, hsigEq, by simpa [hnv] using hcoerced, hpush⟩⟩)
    | call_internal hcal2 hsargs2 hfind2 _ hco2 hpush2 hloc2 =>
      rw [hcal] at hcal2; cases hcal2
      rw [hsargs] at hsargs2; cases hsargs2
      rw [hfind] at hfind2; cases hfind2
      rw [hnv] at hco2
      rw [hcoerced] at hco2; cases hco2
      rw [hpush] at hpush2; cases hpush2
      rw [allocStackLocals_none_taken hnotaken] at hloc2; cases hloc2
      have ⟨hc_restF, hc_f1_restF⟩ := Heaplet.compat_assoc (Heaplet.ofStackFuel 1) (Heaplet.op hpre hcont) F hcf1 hcf
      have ⟨hc_contF, hc_pre_contF⟩ := Heaplet.compat_assoc hpre hcont F hcpre hc_restF
      have hholds_f1 : Heaplet.Holds m (Heaplet.op (Heaplet.ofStackFuel 1) (Heaplet.op hpre (Heaplet.op hcont F))) := by
        rw [← Heaplet.op_assoc hpre hcont F hcpre hc_restF,
            ← Heaplet.op_assoc (Heaplet.ofStackFuel 1) (Heaplet.op hpre hcont) F hcf1 hcf]
        exact hholds
      have hholds1 : Heaplet.Holds { m with stackDepth := m.stackDepth + 1 }
          (Heaplet.op hpre (Heaplet.op hcont F)) :=
        Heaplet.holds_pushFrame hholds_f1 hpush
      have hlenCo : coerced.length = callee.params.length := by
        have hcm : coerced.length = argVals.length := mapM_length hmapCoerced
        have hpLen : callee.params.length = ptys.length := by
          have := congrArg List.length hptys; simp at this; rw [← hSptys]; omega
        omega
      have htake : coerced.take callee.params.length = coerced := List.take_of_length_le (by omega)
      have hcalleeLenA : argVals.length = callee.params.length := by
        have := congrArg List.length hptys; simp at this; rw [hlenA, ← hSptys]; omega
      have hagCallee : EnvAgree (fun name => ((callee.params.map (·.1)).zip argVals).lookup name)
          ((callee.params.map (·.1)).zip (coerced.take callee.params.length)) := by
        rw [htake]
        exact envAgree_zip (by simp [hlenCo]) hmapCoerced
      apply hbody argVals hcalleeLenA hcastCallee hpre hSpre k (Heaplet.op hcont F) Phi _ (fr :: rest)
        globals { m with stackDepth := m.stackDepth + 1 } os
        rfl rfl rfl rfl (by simp; omega) hagCallee hc_pre_contF hholds1
      · intro _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ hfalse; exact False.elim hfalse
      · intro k' rv av hpost m' os' hk' hdep' hto hSpost hc_post_contF hholdsPost
        have hholdsFree : Heaplet.Holds (m'.freeStack []) (Heaplet.op hpost (Heaplet.op hcont F)) :=
          Heaplet.holds_freeStack_nil m' _ hholdsPost
        have hpos' : 0 < (m'.freeStack []).stackDepth := by
          simp only [Mem.freeStack]; simp at hdep'; omega
        have hholdsPop : Heaplet.Holds (m'.freeStack []).popFrame
            (Heaplet.op (Heaplet.ofStackFuel 1) (Heaplet.op hpost (Heaplet.op hcont F))) :=
          Heaplet.holds_popFrame hholdsFree hpos'
        have hcFcont := Heaplet.compat_symm _ _ hc_contF
        have hFcont_post : Heaplet.compat (Heaplet.op F hcont) hpost := by
          have := Heaplet.compat_symm _ _ hc_post_contF
          rwa [Heaplet.op_comm F hcont hcFcont]
        have ⟨hc_cont_post, hc_F_contpost⟩ := Heaplet.compat_assoc F hcont hpost hcFcont hFcont_post
        have hc_f1_post : Heaplet.compat (Heaplet.ofStackFuel 1) hpost := ⟨fun _ => .inl rfl, fun _ => .inl rfl⟩
        have hcomb1 : Heaplet.compat hcont (Heaplet.op (Heaplet.ofStackFuel 1) hpost) :=
          ⟨fun k => by simp [Heaplet.op, Heaplet.ofStackFuel]; exact hc_cont_post.1 k,
           fun b => by simp [Heaplet.op, Heaplet.ofStackFuel]; exact hc_cont_post.2 b⟩
        have hQret := hK av (Heaplet.op (Heaplet.ofStackFuel 1) hpost) hcomb1
          ⟨Heaplet.ofStackFuel 1, hpost, hc_f1_post, rfl, rfl, hSpost⟩
        have hc_new_F : Heaplet.compat (Heaplet.op hcont (Heaplet.op (Heaplet.ofStackFuel 1) hpost)) F := by
          have h1 := Heaplet.compat_symm _ _ hc_F_contpost
          exact ⟨fun k => by
              have hk1 := h1.1 k; simp only [Heaplet.op, Heaplet.ofStackFuel] at hk1 ⊢
              exact hk1,
            fun b => by
              have hb1 := h1.2 b; simp only [Heaplet.op, Heaplet.ofStackFuel] at hb1 ⊢
              exact hb1⟩
        have hholdsRet : Heaplet.Holds (m'.freeStack []).popFrame
            (Heaplet.op (Heaplet.op hcont (Heaplet.op (Heaplet.ofStackFuel 1) hpost)) F) := by
          have heqH : Heaplet.op (Heaplet.op hcont (Heaplet.op (Heaplet.ofStackFuel 1) hpost)) F =
              Heaplet.op (Heaplet.ofStackFuel 1) (Heaplet.op hpost (Heaplet.op hcont F)) := by
            apply Heaplet.ext
            · simp [Heaplet.op, Heaplet.ofStackFuel]; omega
            · intro b
              simp only [Heaplet.op, Heaplet.ofStackFuel]
              rcases hc_cont_post.1 b with hc0 | hp0
              · simp [hc0]
              · simp only [hp0]; cases hcont.bytes b <;> rfl
            · intro b
              simp only [Heaplet.op, Heaplet.ofStackFuel]
              rcases hc_cont_post.2 b with hc0 | hp0
              · simp [hc0]
              · simp only [hp0]; cases hcont.tokens b <;> rfl
          rwa [heqH]
        have hdepRet : rest.length < (m'.freeStack []).popFrame.stackDepth := by
          simp only [Mem.freeStack, Mem.popFrame]; simp at hdep'; omega
        cases hdst : dst? with
        | none =>
          simp only [hdst] at hQret
          exact hnorm k' fr env _ (m'.freeStack []).popFrame os' (by omega)
            hfn hret hlt hstk rfl rfl hdepRet hag hQret hc_new_F hholdsRet
        | some d =>
          simp only [hdst] at hQret
          intro loc' hset
          obtain ⟨sv', hsc', hto'⟩ := castLocal_sound (locals := fr.locals) hto (hcastDst d hdst av hpost hSpost)
          rw [← hlt] at hsc'
          rw [hsc'] at hset; cases hset
          exact hnorm k' { fr with locals := (d, sv') :: fr.locals } (env.update d av) _
            (m'.freeStack []).popFrame os' (by omega)
            hfn hret hlt hstk rfl rfl hdepRet (envAgree_update hag hto') hQret hc_new_F hholdsRet
  fnValid_of_wp := by
    intro prog fn S hfind hnv hnotaken hptys hrty hwp
    exact ⟨fn, hfind, hnv, hnotaken, hptys, hrty, hwp⟩
  contract_of_wp := by
    intro prog fn c hfind hret hptys hwp globals
    refine ⟨fn, hfind, fun m os args hstack hlen hty hpre => ?_⟩
    obtain ⟨aargs, hmapArgs, hlenA, hcastA⟩ := valHasCTy_list_toAbsVal hlen hty
    have hpush : m.pushFrame = some { m with stackDepth := m.stackDepth + 1 } := by
      simp only [Mem.pushFrame]
      have hlt : m.stackDepth < m.maxStackDepth := by omega
      simp [hlt]
    have hfnLen : args.length = fn.params.length := by
      have : (fn.params.map (·.2)).length = c.paramTys.length := congrArg List.length hptys
      simp at this; omega
    let m1 : Mem := { m with stackDepth := m.stackDepth + 1 }
    let fr : Frame := {
      fnSym := fn.sym
      retTy := fn.retTy
      localTys := fnLocalTys fn
      locals := (fn.params.map (·.1)).zip args
      addrLocals := []
      stackBlks := []
      retDst? := none
      rest := []
    }
    refine ⟨.running fn.body [fr] globals m1 os, ?_, ?_⟩
    · simp [entryState, hpush, hfnLen, guard, Option.bind, pure, Pure.pure, fnLocalTys, m1, fr]
    · apply safe_and_post_of_forall_safeRetN (Phi := fun rv m' _ => interpSpecProp m' args (some rv) c.post)
      intro n
      have hbody := hwp aargs hlenA hcastA
      have hspec : c99SpecPred aargs none c.pre Heaplet.empty := c99SpecPred_of_entry hmapArgs c.pre _ hpre
      have hpreComb : (@IProp.sep Heaplet _ (fun h => h = Heaplet.ofStackFuel 63) (c99SpecPred aargs none c.pre))
          (Heaplet.ofStackFuel 63) := by
        refine ⟨Heaplet.ofStackFuel 63, Heaplet.empty,
          Heaplet.compat_symm _ _ (Heaplet.compat_emp_left _), ?_, rfl, hspec⟩
        change Heaplet.ofStackFuel 63 = Heaplet.op (Heaplet.ofStackFuel 63) Heaplet.empty
        rw [Heaplet.op_comm _ _ (Heaplet.compat_symm _ _ (Heaplet.compat_emp_left _)), Heaplet.op_emp_left]
      have hholds1 : Heaplet.Holds m1 (Heaplet.op (Heaplet.ofStackFuel 63) Heaplet.empty) := by
        refine ⟨?_, ?_, ?_⟩
        · simp [Heaplet.op, Heaplet.ofStackFuel, Heaplet.empty, m1]; omega
        · intro _ _ _ h; simp [Heaplet.op, Heaplet.ofStackFuel, Heaplet.empty] at h
        · intro _ _ h; simp [Heaplet.op, Heaplet.ofStackFuel, Heaplet.empty] at h
      have hag0 : EnvAgree (fun name => ((fn.params.map (·.1)).zip aargs).lookup name) fr.locals :=
        envAgree_zip (by simp [hfnLen]) hmapArgs
      apply hbody (Heaplet.ofStackFuel 63) hpreComb n Heaplet.empty
        (fun rv m' _ => interpSpecProp m' args (some rv) c.post) fr [] globals m1 os
        rfl rfl rfl rfl (by simp [m1]) hag0 (Heaplet.compat_symm _ _ (Heaplet.compat_emp_left _)) hholds1
      · intro _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ hfalse
        exact False.elim hfalse
      · intro _ rv av _ m' _ _ _ hto ⟨_, _, _, _, _, hpost⟩ _ _
        exact c99SpecPred_to_post hmapArgs hto c.post _ hpost

/-- Adequacy Theorem: any project whose DSL contracts are verified strictly against
the opaque `Logic.Interface` satisfies concrete `Spec.ContractSafety`. -/
theorem adequacy (tus : List TranslationUnit) (pol : SemPolicy) (ext : ExtHandler)
    (h : AllContractsHold (c99Logic pol ext) tus) :
    ContractSafety tus pol ext := by
  intro globals c hc
  exact h c hc globals

end Logic.Soundness
