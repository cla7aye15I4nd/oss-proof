import Zlib.Proof.Inflate.Main.Pro1

/-!
# `Zlib.Proof.InflateMainPro2` — the body obligation from the post-declaration obligation

`if_bodyObl`: `IfBodyObl` for `inflate` (pre `InflatePreG`, post `FrozenInflatePostLG`) from
`IfAfterDeclsW` (statements 15.. from the state after the 15 declarations).
-/

namespace Zlib.Proof.InflateMain

open C99 C99.Sem C99.Proof C99.Proof.VCGen Zlib.Spec Zlib.Inflate Zlib.Proof Zlib.Proof.InfbackInit
open Zlib.Proof.Infback (ModeW)

/-- Entry registers of `inflate(strm, flush)`. -/
def ifEntryRegs (strmPtr : Val) (flush : BitVec 32) : RegEnv :=
  (inflateTU_fn_inflate.params.zip [strmPtr, .int .i32 flush]).reverse.map
    (fun (p, v) => (p.name, v, p.ty))

/-- The block-level continuation of the function body. -/
def ifBlockKp (kp : ContPost) (n : Nat) : ContPost :=
  { normal := fun s' => kp.normal (s'.exitBlock n 0)
    onBreak := fun s' => kp.onBreak (s'.exitBlock n 0)
    onContinue := fun s' => kp.onContinue (s'.exitBlock n 0)
    onReturn := kp.onReturn
    onGoto := fun lbl s' => kp.onGoto lbl (s'.exitBlock n 0) }

/-- Statements 15.. of `inflate()` from the state after the declarations. -/
def IfAfterDeclsW (prog : Prog) (gEnv : Env) (m0 : Mem) (os0 : OSState) (ext : ExtHandler) : Prop :=
  ∀ m os strmPtr (flush : BitVec 32),
    InflatePreG prog gEnv m0 os0 m os [strmPtr, .int .i32 flush] →
  ∀ {strict : Bool} {W : (Val → Mem → OSState → Prop) → RunState → Prop},
    ModeW prog zlibPointerConfig ext strict W → (strict = true → os.readBudget.isSome = true) →
  ∀ (Q : Val → Mem → OSState → Prop) (cur : FrameScope) (env : Env) (blks : List BlockId) (k : Cont)
    (s' : SymState) (hb lb bb : BlockId) (cur1 : FrameScope) (env1 : Env) (blks1 : List BlockId) (m1' : Mem),
    ContOKGen prog zlibPointerConfig W ((prog.fnStatics "inflate") ++ prog.globalEnv) Q
      inflateTU_fn_inflate.retTy [cur]
      (ifBlockKp (fnEntryPost inflateTU_fn_inflate (FrozenInflatePostLG prog gEnv m0 os0) m os
        [strmPtr, .int .i32 flush]) (ifEntryRegs strmPtr flush).length)
      (.blockEnd env blks k) →
    IfDeclPost prog.tags (ifEntryRegs strmPtr flush) m os s' hb lb bb →
    Refines prog.tags ((prog.fnStatics "inflate") ++ prog.globalEnv) cur1 [cur] s' env1 blks1 m1' →
    W Q (.running (.stmt .nop) env1 blks1 m1' s'.os
      (.stmts (inflateFnStmts.drop 15) (.blockEnd env blks k)))

theorem if_bodyObl {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState} {ext : ExtHandler}
    (hafter : IfAfterDeclsW prog gEnv m0 os0 ext) :
    IfBodyObl prog ext inflateTU_fn_inflate (InflatePreG prog gEnv m0 os0)
      (FrozenInflatePostLG prog gEnv m0 os0) := by
  intro m os coerced hpre strict W hm hb Q cur' callEnv callBlks m' k hr hk
  have hpre' := hpre
  obtain ⟨_, strmPtr, flush, rfl, _⟩ := hpre'
  exact vc_if_decls (R := ifEntryRegs strmPtr flush) hm (fun _ => none) rfl rfl rfl hk hr
    (fun s' hb' lb bb cur1 env1 blks1 m1' hk' hd hr' =>
      hafter m os strmPtr flush hpre hm hb Q cur' callEnv callBlks k s' hb' lb bb cur1 env1 blks1 m1'
        hk' hd hr')

end Zlib.Proof.InflateMain
