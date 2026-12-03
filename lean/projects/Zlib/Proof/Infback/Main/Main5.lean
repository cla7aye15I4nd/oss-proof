import Zlib.Proof.Infback.Main.Main4

/-!
# `Zlib.Proof.InfbackMain5` — `inflateBack_safe` from the loop/tail theorem and the prologue

## Hand-off notes (superseded: see `InfbackMain14`)
* Proved, no hypotheses: switch dispatch for every mode value (`ib_switch_none`/`ib_switch_*`,
  Main1), `TYPE` at `ModeW` level and case-block entry (Main2), `vc_switch_arm` / `vc_for_switch`
  (Main3, `wpMode_forSwitch` with `IbLoopInv` / `ibMeas`), `vc_main_tail` (Main4: statements 25..,
  `for` joined to `inf_leave_vc`).
* `inflateBack_safe` (this file) has exactly the `FrozenInfbackSpecs.inflateBack_safe` type and takes
  `htail : ∀ ctx strict, LenTailW ctx strict` and `hpro : IbPrologueW ...` (statements 0..24 plus
  the `IbCtx` / `IbLoopInv` construction, phrased at the `ModeW` level over the function body
  after `pushCallParams`). The callback assumption `hcb` is passed to `IbPrologueW` (it is what
  builds `IbCtx.hcb` / `IbCtx.hsafe`).
* Remaining: `LenTailW` (window copy etc.) and `IbPrologueW`.
-/

namespace Zlib.Proof.Infback

open C99 Machine C99.Sem C99.Proof VCGen Zlib.Spec Zlib.Infback Zlib.Proof Zlib.Proof.InfbackInit

set_option maxRecDepth 200000

/-- Statements 25.. of `inflateBack` are safe from `IbLoopInv` (the conclusion of `vc_main_tail`). -/
def IbTailOK (ctx : IbCtx) : Prop :=
  ∀ {strict : Bool} {W : (Val → Mem → OSState → Prop) → RunState → Prop},
    ModeW ctx.prog zlibPointerConfig (zlibExt ctx.userExt) strict W →
    ∀ {Q : Val → Mem → OSState → Prop} {outer : List FrameScope} {kp : ContPost} {k : Cont}
      {cur : FrameScope} {s : SymState} {env : Env} {blks : List BlockId} {m : Mem}
      {args : List Val},
    ContOKGen ctx.prog zlibPointerConfig W ctx.baseEnv Q (.int .i32) outer kp k →
    Refines ctx.prog.tags ctx.baseEnv cur outer s env blks m →
    IbLoopInv ctx strict (ibMeas ctx s) s →
    (∃ a1 a2 a3 a4, args = [.ptr ctx.sb ctx.soff, a1, a2, a3, a4]) →
    (∀ r m_ret os_ret,
      (∃ owned' v',
        inflateBack_contract.post ctx.prog.tags ctx.owned ctx.v ctx.mInit args (.int .i32 r) m_ret v' ∧
        (∀ key k, (key, k) ∈ ctx.v.streams →
          (args[0]? ≠ some (.ptr key.1 key.2) ∨
            (match inflateBack_contract.paramTys[0]?.map CTy.unqual with
             | some (.ptr inner) => inner.unqual ≠ .structTy "z_stream_s" | _ => True)) →
          m_ret.readBytes key.1 key.2 (sizeofTy ctx.prog.tags (.structTy "z_stream_s")) =
          ctx.mInit.readBytes key.1 key.2 (sizeofTy ctx.prog.tags (.structTy "z_stream_s"))) ∧
        ZlibInv ctx.prog ctx.gEnv ctx.m0 ctx.os0 v' owned' m_ret os_ret ∧
        OwnedFresh ctx.mInit ctx.owned owned' ∧
        OSStepPreserved ctx.mInit ctx.osInit os_ret ∧
        FramePreserved ctx.mInit m_ret (fun b =>
          ctx.owned b ∨ owned' b ∨
          inflateBack_contract.modSet ctx.prog.tags ctx.owned ctx.v ctx.mInit args b ∨
          (ctx.userWrite b ∨ ctx.userIn b) ∨ b = ctx.osInit.errnoBlk ∨
          ctx.osInit.strerrorBlk = some b ∨ os_ret.strerrorBlk = some b) ∧
        NoHeapLeak ctx.mInit m_ret owned' ∧
        (v'.isEmpty → ∀ b, ¬ owned' b)) →
      kp.onReturn (.int .i32 r) m_ret os_ret) →
    W Q (.running (.stmt .nop) env blks m s.os (.stmts (infbackFnStmts.drop 25) k))

theorem ibTailOK {ctx : IbCtx} (htail : ∀ strict, LenTailW ctx strict) : IbTailOK ctx := by
  intro strict W hm Q outer kp k cur s env blks m args hk hr hinit hargs hk_ret
  exact vc_main_tail (htail strict) hm hk hr hinit hargs hk_ret

/-- `pushCallParams` succeeds for well-typed `inflateBack` arguments (two of the five parameters are
function pointers, so the `IsSimpleParamTy`-based `pushCallParams_exists_base0` does not apply). -/
def IbParamPushOK (prog : Prog) : Prop :=
  ∀ (m : Mem) (args : List Val),
    Zlib.Spec.ArgsWellTyped prog inflateBack_contract.paramTys false args →
    ∃ callEnv0 callBlks0 m0',
      Sem.pushCallParams prog.tags m (fun _ => 0) 0 (infbackTU_fn_inflateBack.params.zip args)
        (prog.fnStatics "inflateBack" ++ prog.globalEnv) [] = some (callEnv0, callBlks0, m0')

theorem ib_args_map_void_rev (args : List Val) :
    match args.reverse with
    | [] => args = []
    | last :: revInit => revInit.reverse.map (fun v => (v, CTy.void)) ++ [(last, CTy.void)] =
        args.map (fun v => (v, CTy.void)) := by
  split
  · rename_i hr
    have := congrArg List.reverse hr
    simpa using this
  · rename_i last revInit hr
    have hrev : args = revInit.reverse ++ [last] := by
      have := congrArg List.reverse hr
      simpa using this
    rw [hrev, List.map_append, List.map_singleton]

theorem ib_callState_stepDet
    {prog : Prog} {gEnv : Env} {m : Mem} {os : OSState} {fnName : String}
    {args : List Val} {s0 : Sem.RunState}
    {protoRetTy : CTy} {protoParamTys : List CTy} {variadic : Bool}
    (hproto : prog.fnProtos fnName = some (protoRetTy, protoParamTys, variadic))
    (hcs : Zlib.Spec.callState prog gEnv m os fnName args = some s0) :
    Sem.stepDet prog Zlib.Spec.zlibPointerConfig s0 =
      some (.callFn fnName (CTy.fnPtr protoRetTy protoParamTys variadic)
        (args.map (fun v => (v, CTy.void))) [] .returnVal gEnv [] m os (.stop protoRetTy)) := by
  unfold Zlib.Spec.callState at hcs
  simp only [hproto, bind, Option.bind, pure, Pure.pure] at hcs
  have hm := ib_args_map_void_rev args
  cases hr : args.reverse with
  | nil =>
    simp only [hr] at hcs hm
    cases hcs
    rw [hm]
    rfl
  | cons last revInit =>
    simp only [hr] at hcs hm
    cases hcs
    rw [← hm]
    unfold Sem.stepDet
    simp only []

theorem ib_callState_budget
    {prog : Prog} {gEnv : Env} {m : Mem} {os : OSState} {fnName : String}
    {args : List Val} {s0 : Sem.RunState}
    {protoRetTy : CTy} {protoParamTys : List CTy} {variadic : Bool}
    (hproto : prog.fnProtos fnName = some (protoRetTy, protoParamTys, variadic))
    (hcs : Zlib.Spec.callState prog gEnv m os fnName args = some s0) :
    readBudgetIsSome s0 ↔ os.readBudget.isSome = true := by
  unfold Zlib.Spec.callState at hcs
  simp only [hproto, bind, Option.bind, pure, Pure.pure] at hcs
  cases hr : args.reverse with
  | nil => simp only [hr] at hcs; cases hcs; rfl
  | cons _ _ => simp only [hr] at hcs; cases hcs; rfl

/-- Prologue obligation of `inflateBack` (statements 0..24: declarations, the `strm`/`state` NULL
checks returning `Z_STREAM_ERROR`, `strm->msg = Z_NULL`, the state resets, and the
`next`/`have`/`hold`/`bits`/`put`/`left` initialisation), together with building `IbCtx` and
`IbLoopInv` from the contract precondition: given the loop/tail theorem for every context, the
function body is safe at the `ModeW` level with the `ZlibInv_to_ContractSafe` postcondition. -/
def IbPrologueW (prog : Prog) (gEnv : Env) (m0 : Mem) (os0 : OSState)
    (userWrite userIn : BlockSet) (userExt : ExtHandler) : Prop :=
  (∀ ctx : IbCtx, IbTailOK ctx) →
  ∀ v owned m os args base callEnv callBlks m1,
    ZlibInv prog gEnv m0 os0 v owned m os →
    IbCbPre prog m0 userWrite userIn userExt v owned m args →
    inflateBack_contract.pre prog.tags owned v m args →
    Zlib.Spec.ArgsWellTyped prog inflateBack_contract.paramTys false args →
    (∀ a ∈ args, Zlib.Spec.DisjointFrom a (fun b => b = os.errnoBlk ∨ os.strerrorBlk = some b)) →
    StreamCallGuard prog.tags owned v m inflateBack_contract args →
    Sem.pushCallParams prog.tags m base 0 (infbackTU_fn_inflateBack.params.zip args)
        (prog.fnStatics infbackTU_fn_inflateBack.name ++ prog.globalEnv) [] =
      some (callEnv, callBlks, m1) →
    ∀ {strict : Bool} {W : (Val → Mem → OSState → Prop) → RunState → Prop},
      ModeW prog zlibPointerConfig (zlibExt userExt) strict W →
      (strict = true → os.readBudget.isSome = true) →
      W (fun ret m' os' => ∃ owned' v',
          inflateBack_contract.post prog.tags owned v m args ret m' v' ∧
          (∀ key k, (key, k) ∈ v.streams →
            (args[0]? ≠ some (.ptr key.1 key.2) ∨
              (match inflateBack_contract.paramTys[0]?.map CTy.unqual with
               | some (.ptr inner) => inner.unqual ≠ .structTy "z_stream_s" | _ => True)) →
            m'.readBytes key.1 key.2 (sizeofTy prog.tags (.structTy "z_stream_s")) =
            m.readBytes key.1 key.2 (sizeofTy prog.tags (.structTy "z_stream_s"))) ∧
          ZlibInv prog gEnv m0 os0 v' owned' m' os' ∧
          Zlib.Spec.OwnedFresh m owned owned' ∧
          Zlib.Spec.OSStepPreserved m os os' ∧
          FramePreserved m m' (fun b =>
            owned b ∨ owned' b ∨ inflateBack_contract.modSet prog.tags owned v m args b ∨
            (userWrite b ∨ userIn b) ∨ b = os.errnoBlk ∨ os.strerrorBlk = some b ∨ os'.strerrorBlk = some b) ∧
          NoHeapLeak m m' owned' ∧
          (v'.isEmpty → ∀ b, ¬ owned' b))
        (.running (.stmt infbackTU_fn_inflateBack.body) callEnv callBlks m1 os
          (.callFrame gEnv [] infbackTU_fn_inflateBack.retTy infbackTU_fn_inflateBack.body []
            .returnVal (.stop (fnDefSig infbackTU_fn_inflateBack).1)))

/-- `inflateBack` safety with exactly the `FrozenInfbackSpecs.inflateBack_safe` type. -/
theorem inflateBack_safe {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState}
    {userWrite userIn : BlockSet} {userExt : ExtHandler}
    (h : InitLibzAllProps prog gEnv m0 os0)
    (htail : ∀ (ctx : IbCtx) strict, LenTailW ctx strict)
    (hpush0 : IbParamPushOK prog)
    (hpro : IbPrologueW prog gEnv m0 os0 userWrite userIn userExt) :
    ContractSafeCbLocal (IbCbPre prog m0 userWrite userIn userExt) prog gEnv (Zlib.Spec.zlibExt userExt)
      (ZlibInv prog gEnv m0 os0) (fun b => userWrite b ∨ userIn b)
      Zlib.Infback.inflateBack_contract := by
  intro v owned m os args s0 hInv hcbp hpre hawt hargDisj hmodStream hcs
  have hproto := h.prog_fnProtos_inflateBack
  obtain ⟨a0, a1, a2, a3, a4, rfl, _⟩ := argsWellTyped_5 hawt
  have hcoerce : Sem.coerceCallArgs m (infbackTU_fn_inflateBack.params.map (·.ty)) false
      ([a0, a1, a2, a3, a4].map (fun x => (x, .void))) = some [a0, a1, a2, a3, a4] :=
    coerceCallArgs_of_argsWellTyped (cParamTys := inflateBack_contract.paramTys) rfl
      (argsWellTyped_to_haveCTy hawt) (fun p hp => by
        simp only [infbackTU_fn_inflateBack, List.map_cons, List.map_nil, List.mem_cons,
          List.not_mem_nil, or_false] at hp
        rcases hp with rfl | rfl | rfl | rfl | rfl <;> simp [CTy.unqual])
  have hstep := ib_callState_stepDet hproto hcs
  have hwpSafe : WPSafe prog Zlib.Spec.zlibPointerConfig (Zlib.Spec.zlibExt userExt)
      (fun ret m' os' => ∃ owned' v',
        inflateBack_contract.post prog.tags owned v m [a0, a1, a2, a3, a4] ret m' v' ∧
        (∀ key k, (key, k) ∈ v.streams →
          ([a0, a1, a2, a3, a4][0]? ≠ some (.ptr key.1 key.2) ∨
            (match inflateBack_contract.paramTys[0]?.map CTy.unqual with
             | some (.ptr inner) => inner.unqual ≠ .structTy "z_stream_s" | _ => True)) →
          m'.readBytes key.1 key.2 (sizeofTy prog.tags (.structTy "z_stream_s")) =
          m.readBytes key.1 key.2 (sizeofTy prog.tags (.structTy "z_stream_s"))) ∧
        ZlibInv prog gEnv m0 os0 v' owned' m' os' ∧
        Zlib.Spec.OwnedFresh m owned owned' ∧
        Zlib.Spec.OSStepPreserved m os os' ∧
        FramePreserved m m' (fun b =>
          owned b ∨ owned' b ∨ inflateBack_contract.modSet prog.tags owned v m [a0, a1, a2, a3, a4] b ∨
          (userWrite b ∨ userIn b) ∨ b = os.errnoBlk ∨ os.strerrorBlk = some b ∨ os'.strerrorBlk = some b) ∧
        NoHeapLeak m m' owned' ∧
        (v'.isEmpty → ∀ b, ¬ owned' b)) s0 := by
    refine WPSafe.of_call_internal hstep h.prog_fns_inflateBack (h.base.compatiblePrototype hproto h.prog_fns_inflateBack) hcoerce
      (hpush0 m _ hawt) ?_ (fun hb => (ib_callState_budget hproto hcs).mp hb)
    intro base callEnv callBlks m1 hpush _
    exact modeW_to_wpsafe fun hm hb =>
      hpro (fun ctx => ibTailOK (htail ctx)) v owned m os [a0, a1, a2, a3, a4] base callEnv
        callBlks m1 hInv hcbp hpre hawt hargDisj hmodStream hpush hm (fun hs => hb hs)
  exact ⟨hwpSafe.safe,
    fun hb => hwpSafe.terminatesSafely ((ib_callState_budget hproto hcs).mpr hb),
    hwpSafe.2.2⟩

end Zlib.Proof.Infback
