import Zlib.Proof.Infback.Main.Main3

/-!
# `Zlib.Proof.InfbackMain4` — `for (;;) ...` joined to `inf_leave: ... return ret;`
-/

namespace Zlib.Proof.Infback

open C99 Machine C99.Sem C99.Proof VCGen Zlib.Spec Zlib.Infback Zlib.Proof Zlib.Proof.InfbackInit

set_option maxRecDepth 200000

theorem infbackFnStmts_drop25 : infbackFnStmts.drop 25 = ibForStmt :: infbackLeaveRaw := rfl

/-- Statements 25.. of `inflateBack` (`for (;;) switch ...; inf_leave: ...; return ret;`)
from `IbLoopInv`. -/
theorem vc_main_tail {ctx : IbCtx} {strict : Bool} (htail : LenTailW ctx strict)
    {W : (Val → Mem → OSState → Prop) → RunState → Prop}
    (hm : ModeW ctx.prog zlibPointerConfig (zlibExt ctx.userExt) strict W)
    {Q : Val → Mem → OSState → Prop} {outer : List FrameScope} {kp : ContPost} {k : Cont}
    {cur : FrameScope} {s : SymState} {env : Env} {blks : List BlockId} {m : Mem}
    {args : List Val}
    (hk : ContOKGen ctx.prog zlibPointerConfig W ctx.baseEnv Q (.int .i32) outer kp k)
    (hr : Refines ctx.prog.tags ctx.baseEnv cur outer s env blks m)
    (hinit : IbLoopInv ctx strict (ibMeas ctx s) s)
    (hargs : ∃ a1 a2 a3 a4, args = [.ptr ctx.sb ctx.soff, a1, a2, a3, a4])
    (hk_ret : ∀ r m_ret os_ret,
      (∃ owned' v',
        inflateBack_contract.post ctx.prog.tags ctx.owned ctx.v ctx.mInit args (.int .i32 r) m_ret v' ∧
        (∀ key k, (key, k) ∈ ctx.v.streams →
          (args[0]? ≠ some (.ptr key.1 key.2) ∨
            (match inflateBack_contract.paramTys[0]?.map CTy.unqual with
             | some (.ptr inner) => inner.unqual ≠ .structTy "z_stream_s" | _ => True)) →
          m_ret.readBytes key.1 key.2 (sizeofTy ctx.prog.tags (.structTy "z_stream_s")) =
          ctx.mInit.readBytes key.1 key.2 (sizeofTy ctx.prog.tags (.structTy "z_stream_s"))) ∧
        ZlibInv ctx.prog ctx.gEnv ctx.m0 ctx.os0 v' owned' m_ret os_ret ∧
        OwnershipStep ctx.mInit m_ret ctx.owned owned' ∧
        OSStepPreserved ctx.mInit ctx.osInit os_ret ∧
        FramePreserved ctx.mInit m_ret (fun b =>
          ctx.owned b ∨ owned' b ∨
          inflateBack_contract.modSet ctx.prog.tags ctx.owned ctx.v ctx.mInit args b ∨
          (ctx.userWrite b ∨ ctx.userIn b) ∨ b = ctx.osInit.errnoBlk ∨
          ctx.osInit.strerrorBlk = some b ∨ os_ret.strerrorBlk = some b) ∧
        NoHeapLeak ctx.mInit m_ret owned' ∧
        (v'.isEmpty → ∀ b, ¬ owned' b)) →
      kp.onReturn (.int .i32 r) m_ret os_ret) :
    W Q (.running (.stmt .nop) env blks m s.os (.stmts (infbackFnStmts.drop 25) k)) := by
  rw [infbackFnStmts_drop25]
  refine hm.rules.of_det_state rfl ?_
  have hkRest : ContOKGen ctx.prog zlibPointerConfig W ctx.baseEnv Q (.int .i32) outer
      { kp with normal := fun _ => False, onGoto := fun lbl s' => lbl = "inf_leave" ∧ GotoLeavePost ctx strict s' }
      (.stmts infbackLeaveRaw k) := by
    refine hk.stmts_prepend _ _ _ (fun _ _ _ _ _ _ h => h.elim) ?_
    rintro lbl cur1 s1 env1 blks1 m1 hr1 ⟨rfl, hgp⟩
    refine ⟨.nop, env1, blks1, m1, .stmts infbackLeaveNoLblRaw k, rfl, ?_⟩
    rw [← erase_infbackLeaveAnn]
    exact vcStmtListGen_mode_sound hm ctx.outSpecs hk hr1 (inf_leave_vc hgp hargs hk_ret)
  exact vc_for_switch htail hm hkRest hr hinit (fun _ h => ⟨rfl, h⟩)

end Zlib.Proof.Infback
