import Zlib.Proof.Inflate.Main.ProTop
import Zlib.Proof.Inflate.Main.Head.All
import Zlib.Proof.Inflate.Main.Len.Len_
import Zlib.Proof.Inflate.Main.Tbl.Facts
import Zlib.Proof.Inflate.Main.Len.Arms2
import Zlib.Proof.Inflate.Main.Dx.All
import Zlib.Proof.Inflate.Main.Tbl.Tail
import Zlib.Proof.Inflate.Main.Len.TblAll
import Zlib.Proof.Inflate.Main.G33
import Zlib.Proof.Inflate.Main.G33W
import Zlib.Proof.Inflate.Main.G33P
import Zlib.Proof.Inflate.Main.G33Q2
import Zlib.Proof.Inflate.Main.G33R
import Zlib.Proof.Inflate.Main.UwHead
import Zlib.Proof.Inflate.Main.Tbl.G40
import Zlib.Proof.Inflate.Main.Tbl.G3
import Zlib.Proof.Inflate.Main.PreMono
import Zlib.Proof.Inflate.Main.FrameObl
import Zlib.Proof.Inflate.Main.FrameObl2
import Zlib.Proof.Inflate.Main.FrameObl3

/-!
# `Zlib.Proof.InflateMainSafeTop` — `inflateSpecG`: the `FrozenCallSafeSpec` of `inflate()`

`inflateSpec` (`InflateMainSpecTop`) with `IfAfterDeclsW` discharged by `if_afterDecls`, every
exported arm plugged in (`hda_*`; `Len.lna_lit`, `Len.tla_lenlens_arm3`, `Len.tla_codelens_arm3`,
`Len.lna_len__arm3`, `Len.lna_len_arm3`; `Dx.dxa_lenext'` / `dxa_dist'` / `dxa_distext'` /
`dxa_match'` with `Dx.dx_lenext_chain'`; the owner's eleven inside `if_main_loop`), and as inputs:
* no open gaps: G31 is `Len.ln_g31` (frozen `FrozenInflateFastPost`); G33 closed (`ifg33_dir` + `ifg33_alloc_ofE` +
  `ifg33_postE_of` + `ifg33_trans`), G32 is `ifuw_head`, the former `gS` / `HdDictGap` facts are in
  the loop invariant (`ifgs_head`, `hda_dict0`); every arm is proved (`IfOpenArms` is closed by
  `ifOpenArms_holds`);
* the callee specs (the framing obligations are `ifpm_pre_mono` / `ifpm_post_ext` /
  `ifpm_post_stack` / `ifpm_post_drop`).
-/

namespace Zlib.Proof.InflateMain

open C99 C99.Sem C99.Proof C99.Proof.VCGen Zlib.Spec Zlib.Inflate Zlib.Proof Zlib.Proof.InfbackInit

/-- The still-open pieces of other agents' arms (everything else is plugged in):
* third agent (`Len`): `lenSub` (`LnLenSubVC`, LEN item 134) and `lenFast` (`LnLenFastVC`, the
  fast path). TABLE's fall-through is `if_tableTail`; the header agent's four decoding arms need
  only `DxG50` (closed: `Dx.dx_g50`). -/
structure IfOpenArms (ctx : IfCtx) (strict : Bool) : Prop where
  lenSub : Len.LnLenSubVC ctx strict
  lenFast : ∃ fast : AnnStmt, fast.erase = Len.lnFastBodyRaw ∧ (∀ lbl, AnnStmt.annHasLabel lbl fast = false) ∧
    Len.LnLenFastVC ctx strict (ctx.contracts strict) fast

/-- The callee gap the third agent's arms still take (G8; G40 / G3 / G50 are closed:
`Tbl.tl_g40*`, `Tbl.tl_g3`, `Dx.dx_g50`). -/
structure IfArmGaps (ctx : IfCtx) : Prop where
  g31 : Len.LnG31 ctx

/-- The third agent's LEN pieces are closed (`Len.ln_len_sub`, `Len.ln_fast_vc`), given G8. -/
theorem ifOpenArms_holds {ctx : IfCtx} {strict : Bool}
    (hbud : strict = true → ctx.osIn.readBudget.isSome = true) (hg : IfArmGaps ctx) :
    IfOpenArms ctx strict :=
  ⟨Len.ln_len_sub, ⟨Len.lnFastAnn, Len.ln_erase_fast, Len.ln_fast_nolbl,
    Len.ln_fast_vc hbud Len.ln_fast_pre (Len.ln_fast_post (Len.ln_fast_head hg.g31))⟩⟩

/-- Every arm outside the owner's list. -/
theorem if_others {ctx : IfCtx} {strict : Bool}
    (hbud : strict = true → ctx.osIn.readBudget.isSome = true)
    (ha : IfOpenArms ctx strict) :
    ∀ v i, (v, i) ∈ ifCaseTbl → v ∉ ifMineVals → IfArmOK ctx strict (ifSwitchList.drop (i + 1)) v := by
  have hdx : Dx.DxOpen ctx strict := Dx.dx_open_of_g50 (Dx.dx_g50 ctx)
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
    | exact hda_hcrc hbud | exact hda_dictid0 hbud | exact hda_dict0 hbud
    | exact hda_check hbud | exact hda_length hbud
    | exact hda_check | exact hda_length | exact hda_head | exact hda_extra
    | exact Len.tla_lenlens_arm3 hbud (Tbl.tl_g40 ctx) (Tbl.tl_g40_lens ctx) (Tbl.tl_g40_dists ctx) (Tbl.tl_g3 ctx) (Dx.dx_g50 ctx) ha.lenSub hf hr hfast
        hnoF hnoR hlx'
    | exact Len.tla_codelens_arm3 hbud (Tbl.tl_g40_lens ctx) (Tbl.tl_g40_dists ctx) (Tbl.tl_g3 ctx) (Dx.dx_g50 ctx) ha.lenSub hf hr hfast
        hnoF hnoR hlx'
    | exact Len.lna_len__arm3 (Dx.dx_g50 ctx) ha.lenSub hf hr hfast hnoF hnoR hlx'
    | exact Len.lna_len_arm3 (Dx.dx_g50 ctx) ha.lenSub hf hr hfast hnoF hnoR hlx'
    | exact Dx.dxa_lenext' hdx | exact Dx.dxa_dist' hdx | exact Dx.dxa_distext' hdx
    | exact Dx.dxa_match' hdx | exact Len.lna_lit

/-- Former remaining input (G31 for `inflate_fast`), now `Len.ln_g31` from the frozen post. -/
structure IfOpenGaps (ctx : IfCtx) (strict : Bool) : Prop where
  arms : IfArmGaps ctx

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
      (InflateFastPre prog gEnv m0 os0) (FrozenInflateFastPost prog gEnv m0 os0)) :
    FrozenCallSafeSpec prog zlibPointerConfig (zlibExt userExt) inflateTU_fn_inflate
      (InflatePreG prog gEnv m0 os0) (FrozenInflatePostLG prog gEnv m0 os0) :=
  inflateSpec h ifpm_post_ext (@fun _ _ _ _ bs => ifpm_pre_mono bs) (@ifpm_post_stack prog gEnv m0 os0)
    (@ifpm_post_drop prog gEnv m0 os0)
    (if_afterDecls h isc upd fixed table fast (fun ctx _ hbud =>
      ⟨trivial,
        (fun _ _ _ _ _ _ hc hlf hpo _ => (ifuw_head hc hpo).trans (ifgs_head hc hlf.1.2.2.2)),
        (fun _ _ _ _ _ _ _ hc hlf hpo _ => (ifuw_head hc hpo).trans (ifgs_head hc hlf.1.2.2.2)),
        ifg33_dir hbud trivial
          (fun _ _ _ _ _ _ hc hlf hpo _ => (ifuw_head hc hpo).trans (ifgs_head hc hlf.1.2.2.2))
          (ifg33_alloc_ofE hbud trivial
            (ifg33_postE_of (ifg33_trans ctx) (fun _ _ _ _ hc hlf => ifgs_head hc hlf.1.2.2.2))),
        if_tableTail hbud (Tbl.tl_g40 ctx) (Tbl.tl_g40_lens ctx) (Tbl.tl_g40_dists ctx) (Tbl.tl_g3 ctx)
          (Dx.dx_g50 ctx)
          (ifOpenArms_holds hbud (⟨Len.ln_g31 ctx⟩ : IfArmGaps ctx)).lenSub
          (ifOpenArms_holds hbud (⟨Len.ln_g31 ctx⟩ : IfArmGaps ctx)).lenFast,
        if_others hbud (ifOpenArms_holds hbud (⟨Len.ln_g31 ctx⟩ : IfArmGaps ctx))⟩))

end Zlib.Proof.InflateMain
