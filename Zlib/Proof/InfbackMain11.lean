import Zlib.Proof.InfbackMain10

/-!
# `Zlib.Proof.InfbackMain11` — `IbBodyW` from the post-declaration obligation `IbAfterDeclsW`
-/

namespace Zlib.Proof.Infback

open C99 C99.Sem C99.Proof C99.Proof.VCGen Zlib.Spec Zlib.Infback Zlib.Proof Zlib.Proof.InfbackInit

set_option maxRecDepth 200000

/-- Entry registers (the five parameters). -/
def ibParamRegs (args : List Val) : RegEnv :=
  (infbackTU_fn_inflateBack.params.zip args).reverse.map (fun pv => (pv.1.name, pv.2, pv.1.ty)) ++ []

/-- Return postcondition used at the function frame. -/
def IbRetQ (prog : Prog) (gEnv : Env) (m0 : Mem) (os0 : OSState) (userWrite : BlockSet)
    (v : ClientView) (owned : BlockSet) (m : Mem) (os : OSState) (args : List Val) :
    Val → Mem → OSState → Prop :=
  fun ret m' os' => ∃ owned' v',
    inflateBack_contract.post prog.tags owned v m args ret m' v' ∧
    ZlibInv prog gEnv m0 os0 v' owned' m' os' ∧
    Zlib.Spec.OwnedFresh m owned owned' ∧
    Zlib.Spec.OSStepPreserved m os os' ∧
    FramePreserved m m' (fun b =>
      owned b ∨ owned' b ∨ inflateBack_contract.modSet prog.tags owned v m args b ∨
      userWrite b ∨ b = os.errnoBlk ∨ os.strerrorBlk = some b ∨ os'.strerrorBlk = some b) ∧
    NoHeapLeak m m' owned' ∧
    (v'.isEmpty → ∀ b, ¬ owned' b)

/-- Prologue obligation from statement 13 on (`if (strm == Z_NULL || ...) return ...;` through
`left = state->wsize;`, then `IbCtx` / `IbLoopInv`), after the declarations. -/
def IbAfterDeclsW (prog : Prog) (gEnv : Env) (m0 : Mem) (os0 : OSState)
    (userWrite : BlockSet) (userExt : ExtHandler) : Prop :=
  (∀ v0 owned0, DisjointSets owned0 userWrite →
    SafeUserCallbacks prog.tags m0 v0 owned0 userWrite userExt) →
  (∀ ctx : IbCtx, IbTailOK ctx) →
  ∀ v owned m os args,
    ZlibInv prog gEnv m0 os0 v owned m os →
    inflateBack_contract.pre prog.tags owned v m args →
    Zlib.Spec.ArgsWellTyped prog inflateBack_contract.paramTys false args →
    (∀ a ∈ args, Zlib.Spec.DisjointFrom a (fun b => b = os.errnoBlk ∨ os.strerrorBlk = some b)) →
    ∀ {strict : Bool} {W : (Val → Mem → OSState → Prop) → RunState → Prop},
      ModeW prog zlibPointerConfig (zlibExt userExt) strict W →
      (strict = true → os.readBudget.isSome = true) →
    ∀ (Q : Val → Mem → OSState → Prop) (cur : FrameScope) (env : Env) (blks : List BlockId) (k : Cont)
      (s' : SymState) (nb hb lb : BlockId) (cur1 : FrameScope) (env1 : Env) (blks1 : List BlockId)
      (m1' : Mem),
    ContOKGen prog zlibPointerConfig W (prog.fnStatics "inflateBack" ++ prog.globalEnv) Q
      infbackTU_fn_inflateBack.retTy [cur]
      (let kp := fnEntryPost infbackTU_fn_inflateBack
          (IbPostC (IbRetQ prog gEnv m0 os0 userWrite v owned m os args)) m os args
       { normal := fun s' => kp.normal (s'.exitBlock (ibParamRegs args).length 0)
         onBreak := fun s' => kp.onBreak (s'.exitBlock (ibParamRegs args).length 0)
         onContinue := fun s' => kp.onContinue (s'.exitBlock (ibParamRegs args).length 0)
         onReturn := kp.onReturn
         onGoto := fun lbl s' => kp.onGoto lbl (s'.exitBlock (ibParamRegs args).length 0) })
      (.blockEnd env blks k) →
    IbDeclPost prog.tags (ibParamRegs args) m os s' nb hb lb →
    Refines prog.tags (prog.fnStatics "inflateBack" ++ prog.globalEnv) cur1 [cur] s' env1 blks1 m1' →
    W Q (.running (.stmt .nop) env1 blks1 m1' s'.os
      (.stmts (infbackFnStmts.drop 13) (.blockEnd env blks k)))

theorem ibBodyW_of_afterDecls {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState}
    {userWrite : BlockSet} {userExt : ExtHandler}
    (hafter : IbAfterDeclsW prog gEnv m0 os0 userWrite userExt) :
    IbBodyW prog gEnv m0 os0 userWrite userExt := by
  intro hcb htl v owned m os args hInv hpre hawt hdisj strict W hm hb Q cur env blks m1 k hr hk
  obtain ⟨a0, a1, a2, a3, a4, rfl, _⟩ := argsWellTyped_5 hawt
  exact vc_prologue_decls hm (fun _ => none) rfl rfl rfl hk hr
    (fun s' nb hb' lb cur1 env1 blks1 m1' hk' hpost hr' =>
      hafter hcb htl v owned m os _ hInv hpre hawt hdisj hm hb Q cur env blks k s' nb hb' lb cur1 env1
        blks1 m1' hk' hpost hr')

/-- `inflateBack_safe` from `LenTailW` and the post-declaration prologue obligation. -/
theorem inflateBack_safe_afterDecls {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState}
    {userWrite : BlockSet} {userExt : ExtHandler}
    (h : InitLibzAllProps prog gEnv m0 os0)
    (hcb : ∀ v0 owned0, DisjointSets owned0 userWrite →
      SafeUserCallbacks prog.tags m0 v0 owned0 userWrite userExt)
    (htail : ∀ (ctx : IbCtx) strict, LenTailW ctx strict)
    (hafter : IbAfterDeclsW prog gEnv m0 os0 userWrite userExt) :
    Zlib.Spec.ContractSafe prog gEnv (Zlib.Spec.zlibExt userExt) (ZlibInv prog gEnv m0 os0) userWrite
      Zlib.Infback.inflateBack_contract :=
  inflateBack_safe_body h hcb htail (ibBodyW_of_afterDecls hafter)

end Zlib.Proof.Infback
