import Zlib.Proof.InflateMainProTop
import Zlib.Proof.InflateMainHeadAll
import Zlib.Proof.InflateMainLenLen_
import Zlib.Proof.InflateMainTblFacts
import Zlib.Proof.InflateMainLenArms2
import Zlib.Proof.InflateMainDxAll
import Zlib.Proof.InflateMainTblTail
import Zlib.Proof.InflateMainLenTblAll
import Zlib.Proof.InflateMainG33
import Zlib.Proof.InflateMainPreMono
import Zlib.Proof.InflateMainFrameObl
import Zlib.Proof.InflateMainFrameObl2
import Zlib.Proof.InflateMainFrameObl3

/-!
# `Zlib.Proof.InflateMainSafeTop` — `inflateSpecG`: the `FrozenCallSafeSpec` of `inflate()`

`inflateSpec` (`InflateMainSpecTop`) with `IfAfterDeclsW` discharged by `if_afterDecls`, every
exported arm plugged in (`hda_*`; `Len.lna_lit`, `Len.tla_lenlens_arm3`, `Len.tla_codelens_arm3`,
`Len.lna_len__arm3`, `Len.lna_len_arm3`; `Dx.dxa_lenext'` / `dxa_dist'` / `dxa_distext'` /
`dxa_match'` with `Dx.dx_lenext_chain'`; the owner's eleven inside `if_main_loop`), and as inputs:
* `IfOpenGaps` — G29b/G31/G32 (`gS`/`gU`/`gUf`/`g32n`), G33 (`alloc`; `dir` is `ifg33_dir`), `HdDictGap`, and `IfArmGaps`
  (G40 / G40Lens / G40Dists / G3 / G50 = G42 / G8); every arm is proved (`IfOpenArms` is closed by
  `ifOpenArms_holds`);
* the callee specs (the framing obligations are `ifpm_pre_mono` / `ifpm_post_ext` /
  `ifpm_post_stack` / `ifpm_post_drop`).
-/

namespace Zlib.Proof.InflateMain

open C99 C99.Sem C99.Proof C99.Proof.VCGen Zlib.Spec Zlib.Inflate Zlib.Proof Zlib.Proof.InfbackInit

/-- The still-open pieces of other agents' arms (everything else is plugged in):
* third agent (`Len`): `lenSub` (`LnLenSubVC`, LEN item 134) and `lenFast` (`LnLenFastVC`, the
  fast path). TABLE's fall-through is `if_tableTail`; the header agent's four decoding arms need
  only `DxG50` (`IfArmGaps.g50`). -/
structure IfOpenArms (ctx : IfCtx) (strict : Bool) : Prop where
  lenSub : Len.LnLenSubVC ctx strict
  lenFast : ∃ fast : AnnStmt, fast.erase = Len.lnFastBodyRaw ∧ (∀ lbl, AnnStmt.annHasLabel lbl fast = false) ∧
    Len.LnLenFastVC ctx strict (ctx.contracts strict) fast

/-- Callee / invariant gaps the arms of other agents take (G40, G3, G42 = G50). -/
structure IfArmGaps (ctx : IfCtx) : Prop where
  g40 : Tbl.TlG40 ctx
  g40Lens : Tbl.TlG40Lens ctx
  g40Dists : Tbl.TlG40Dists ctx
  g3 : Tbl.TlG3 ctx
  g50 : Dx.DxG50 ctx
  g8 : Len.LnG8 ctx

/-- The third agent's LEN pieces are closed (`Len.ln_len_sub`, `Len.ln_fast_vc`), given G8. -/
theorem ifOpenArms_holds {ctx : IfCtx} {strict : Bool}
    (hbud : strict = true → ctx.osIn.readBudget.isSome = true) (hg : IfArmGaps ctx) :
    IfOpenArms ctx strict :=
  ⟨Len.ln_len_sub, ⟨Len.lnFastAnn, Len.ln_erase_fast, Len.ln_fast_nolbl,
    Len.ln_fast_vc hbud Len.ln_fast_pre (Len.ln_fast_post (Len.ln_fast_head hg.g8))⟩⟩

/-- Every arm outside the owner's list. -/
theorem if_others {ctx : IfCtx} {strict : Bool}
    (hbud : strict = true → ctx.osIn.readBudget.isSome = true) (hdg : HdDictGap ctx)
    (hg : IfArmGaps ctx) (ha : IfOpenArms ctx strict) :
    ∀ v i, (v, i) ∈ ifCaseTbl → v ∉ ifMineVals → IfArmOK ctx strict (ifSwitchList.drop (i + 1)) v := by
  have hdx : Dx.DxOpen ctx strict := Dx.dx_open_of_g50 hg.g50
  obtain ⟨rest, hr, hnoR, hlx⟩ := Dx.dx_lenext_chain' hdx
  obtain ⟨fast, hf, hnoF, hfast⟩ := ha.lenFast
  have hlx' : ∀ n kp, IfStepK ctx strict n kp → IfRetKG ctx kp →
      Len.LnLenextStep ctx strict (ctx.contracts strict) n kp rest := hlx
  intro v i hv hnm
  simp only [ifCaseTbl, List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hv
  rcases hv with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ |
    ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ |
    ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ |
    ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ |
    ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  all_goals first
    | exact (hnm (by decide)).elim
    | exact hda_head hbud | exact hda_flags hbud | exact hda_time hbud | exact hda_os hbud
    | exact hda_exlen hbud | exact hda_extra hbud | exact hda_name hbud | exact hda_comment hbud
    | exact hda_hcrc hbud | exact hda_dictid hbud hdg | exact hda_dict hbud hdg
    | exact hda_check hbud | exact hda_length hbud
    | exact hda_check | exact hda_length | exact hda_head | exact hda_extra
    | exact Len.tla_lenlens_arm3 hbud hg.g40 hg.g40Lens hg.g40Dists hg.g3 hg.g50 ha.lenSub hf hr hfast
        hnoF hnoR hlx'
    | exact Len.tla_codelens_arm3 hbud hg.g40Lens hg.g40Dists hg.g3 hg.g50 ha.lenSub hf hr hfast
        hnoF hnoR hlx'
    | exact Len.lna_len__arm3 hg.g50 ha.lenSub hf hr hfast hnoF hnoR hlx'
    | exact Len.lna_len_arm3 hg.g50 ha.lenSub hf hr hfast hnoF hnoR hlx'
    | exact Dx.dxa_lenext' hdx | exact Dx.dxa_dist' hdx | exact Dx.dxa_distext' hdx
    | exact Dx.dxa_match' hdx | exact Len.lna_lit

/-- The loop gaps other than the arms. -/
structure IfOpenGaps (ctx : IfCtx) (strict : Bool) : Prop where
  gS : ∀ s rv sf sv, IfCore ctx rv (restoreFields rv sf) sv s →
      IfMsgStrE ctx s.mem ∧
      (StreamAccumulatorsInit ctx.prog.tags ctx.mIn ctx.strm →
        StreamAccumulatorsInit ctx.prog.tags s.mem ctx.strm) ∧
      readField? ctx.prog.tags s.mem (.ptr ctx.iw.stBid 0) "inflate_state" "head" =
        readField? ctx.prog.tags ctx.mIn (.ptr ctx.iw.stBid 0) "inflate_state" "head" ∧
      (∀ b, 0 < ctx.availOut0 → ctx.outBlk? = some b → ¬ rv.left < ctx.availOut0 →
        s.mem.blocks b = ctx.mIn.blocks b)
  gU : ∀ s rv sf sv m' os', IfCore ctx rv (restoreFields rv sf) sv s →
      FrozenUpdatewindowPost ctx.prog ctx.gEnv ctx.m0 ctx.os0 s.mem s.os (ifUpdArgs ctx rv) (.int .i32 0) m' os' →
      ctx.iw.win?.isSome = true →
      readField? ctx.prog.tags m' (.ptr ctx.iw.stBid 0) "inflate_state" "head" =
        readField? ctx.prog.tags ctx.mIn (.ptr ctx.iw.stBid 0) "inflate_state" "head"
  gUf : ∀ s rv sf sv (r : BitVec 32) m' os', IfCore ctx rv (restoreFields rv sf) sv s →
      FrozenUpdatewindowPost ctx.prog ctx.gEnv ctx.m0 ctx.os0 s.mem s.os (ifUpdArgs ctx rv) (.int .i32 r) m' os' →
      r ≠ 0 →
      readField? ctx.prog.tags m' (.ptr ctx.iw.stBid 0) "inflate_state" "head" =
        readField? ctx.prog.tags ctx.mIn (.ptr ctx.iw.stBid 0) "inflate_state" "head"
  /-- G32 on the window-allocation path (`updatewindow` keeps `state->head`). -/
  g32n : IfG32None ctx
  /-- G33: the freshly allocated window (see `InflateMainG33`). -/
  alloc : IfG33Alloc ctx strict
  arms : IfArmGaps ctx
  dict : HdDictGap ctx

/-- **`inflate()` call spec** against `InflatePreG` / `FrozenInflatePostLG`. -/
noncomputable def inflateSpecG {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState}
    {userExt : ExtHandler} (h : InitLibzAllProps prog gEnv m0 os0)
    (isc : FrozenCallSpec prog zlibPointerConfig (zlibExt userExt) inflateTU_fn_inflateStateCheck
      (InflateStateCheckPre prog gEnv m0 os0) (InflateStateCheckPost prog gEnv m0 os0))
    (upd : FrozenCallSpec prog zlibPointerConfig (zlibExt userExt) inflateTU_fn_updatewindow
      (UpdatewindowPre prog gEnv m0 os0) (FrozenUpdatewindowPost prog gEnv m0 os0))
    (fixed : FrozenCallSpec prog zlibPointerConfig (zlibExt userExt) Zlib.Inftrees.inftreesTU_fn_inflate_fixed
      (InflateFixedPre prog gEnv m0 os0) (FrozenInflateFixedPost prog gEnv m0 os0))
    (table : FrozenCallSpec prog zlibPointerConfig (zlibExt userExt) Zlib.Inftrees.inftreesTU_fn_inflate_table
      (InflateTablePre prog gEnv m0 os0) (FrozenInflateTablePost prog gEnv m0 os0))
    (fast : FrozenCallSpec prog zlibPointerConfig (zlibExt userExt) Zlib.Inffast.inffastTU_fn_inflate_fast
      (InflateFastPre prog gEnv m0 os0) (FrozenInflateFastPost prog gEnv m0 os0))
    (hgaps : ∀ (ctx : IfCtx) (strict : Bool), IfOpenGaps ctx strict) :
    FrozenCallSafeSpec prog zlibPointerConfig (zlibExt userExt) inflateTU_fn_inflate
      (InflatePreG prog gEnv m0 os0) (FrozenInflatePostLG prog gEnv m0 os0) :=
  inflateSpec h ifpm_post_ext (@fun _ _ _ _ bs => ifpm_pre_mono bs) (@ifpm_post_stack prog gEnv m0 os0)
    (@ifpm_post_drop prog gEnv m0 os0)
    (if_afterDecls h isc upd fixed table fast (fun ctx strict hbud =>
      ⟨(hgaps ctx strict).gS, (hgaps ctx strict).gU, (hgaps ctx strict).gUf,
        ifg33_dir hbud (hgaps ctx strict).gS (hgaps ctx strict).g32n (hgaps ctx strict).alloc,
        if_tableTail hbud (hgaps ctx strict).arms.g40 (hgaps ctx strict).arms.g40Lens
          (hgaps ctx strict).arms.g40Dists (hgaps ctx strict).arms.g3 (hgaps ctx strict).arms.g50
          (ifOpenArms_holds hbud (hgaps ctx strict).arms).lenSub
          (ifOpenArms_holds hbud (hgaps ctx strict).arms).lenFast,
        if_others hbud (hgaps ctx strict).dict (hgaps ctx strict).arms
          (ifOpenArms_holds hbud (hgaps ctx strict).arms)⟩))

end Zlib.Proof.InflateMain
