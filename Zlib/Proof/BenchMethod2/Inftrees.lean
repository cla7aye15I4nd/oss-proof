import Zlib.Inftrees
import Zlib.Proof.SymHeapBridge

/-!
# Method 2 Benchmark Slice 2 — `inflate_fixed` (`Zlib.Proof.BenchMethod2.Inftrees`)

Re-proves `inftreesTU_fn_inflate_fixed` from scratch using `SymHeap1`, automatic global-array
resolution (`vcExprR_var_global_array` / `vc_zlib_env`), one-shot exit framing extractors, and
`FrozenCallSpec.of_vcFn_localEffect`, proving the exact `FrozenCallSpec` interface
(`InflateFixedPre` / `FrozenInflateFixedPost`) from `Zlib/Proof/FrozenSpecs.lean`.
-/

namespace Zlib.Proof.BenchMethod2

open C99 C99.Sem C99.Proof C99.Proof.VCGen Zlib.Spec Zlib.Inftrees Zlib.Proof

private def inflateFixedAnn : AnnStmt :=
  annotateCStmt {} inftreesTU_fn_inflate_fixed.body

private theorem inflateFixedAnn_erase :
    inflateFixedAnn.erase = inftreesTU_fn_inflate_fixed.body :=
  erase_annotateCStmt {} inftreesTU_fn_inflate_fixed.body

theorem inflate_fixed_vcFn {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState}
    (h : InitLibzAllProps prog gEnv m0 os0) (userExt : ExtHandler) :
    vcFn prog zlibPointerConfig (SpecEnv.empty prog zlibPointerConfig (zlibExt userExt))
      inftreesTU_fn_inflate_fixed inflateFixedAnn
      (InflateFixedPre prog gEnv m0 os0) (FrozenInflateFixedPost prog gEnv m0 os0) := by
  rw [vcFn_void rfl rfl]
  rintro m os _ _ _ ⟨hlib, _, stBid, stOff, rfl, rfl, htc⟩
  have sh := SymHeap1.init (os := os) (TypedCell.to_structAt_empty (inflateStateLayoutOK_of_init h) htc)
  rcases h.lenfix_prop with ⟨b_lf, blk_lf, hlu_lf, hm0_lf, hperm_lf, _, hsz_lf, _⟩
  rcases h.distfix_prop with ⟨b_df, blk_df, hlu_df, hm0_df, hperm_df, _, hsz_df, _⟩
  have hmb_lf := BaseInv.global_block_eq_of_m0_size_ne h.base hlib.2.2 hm0_lf (by omega)
  have hmb_df := BaseInv.global_block_eq_of_m0_size_ne h.base hlib.2.2 hm0_df (by omega)
  dsimp only [inftreesTU_fn_inflate_fixed, inflateFixedAnn, annotateCStmt, annotateCStmtAux,
    annotateCStmtListAux, List.contains, List.elem, List.any]
  vc_zlib_env h
  -- 1. `state->lencode = lenfix;`
  vc_step; symheap_write; refine vcExprR_var_global_array rfl rfl hlu_lf ?_; symheap_write
  -- 2. `state->lenbits = 9;`
  vc_step; symheap_write; vc_step; symheap_write
  -- 3. `state->distcode = distfix;`
  vc_step; symheap_write; refine vcExprR_var_global_array rfl rfl hlu_df ?_; symheap_write
  -- 4. `state->distbits = 5;`
  vc_step; symheap_write; vc_step; symheap_write
  -- Exit: extract entire `FrozenInflateFixedPost` directly from final `sh`!
  dsimp only [SymState.exitBlock, SymState.exitFn]
  refine ⟨⟨rfl, rfl, sh.libGlobalsOk hlib, _, stBid, stOff, rfl, rfl,
    sh.framePreserved, sh.stackPostPreserved,
    fun fld hnot => sh.readField?_unchanged (inflateStateSchemaComplete_of_init h) rfl (by simp_all),
    ⟨b_lf, _, blk_lf, hlu_lf, sh.ro_block_eq_of_not_freed hmb_lf hperm_lf id,
      sh.sAt.readField?_eq⟩,
    ⟨b_df, _, blk_df, hlu_df, sh.ro_block_eq_of_not_freed hmb_df hperm_df id,
      sh.sAt.readField?_eq⟩,
    sh.sAt.readNatField?_u32,
    sh.sAt.readNatField?_u32⟩,
    _, stBid, stOff, rfl, rfl, sh.eff_block⟩

noncomputable def inflateFixedSpec {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState}
    (h : InitLibzAllProps prog gEnv m0 os0) (userExt : ExtHandler) :
    FrozenCallSpec prog zlibPointerConfig (zlibExt userExt)
      inftreesTU_fn_inflate_fixed
      (InflateFixedPre prog gEnv m0 os0) (FrozenInflateFixedPost prog gEnv m0 os0) :=
  FrozenCallSpec.of_vcFn_localEffect (SpecEnv.empty prog zlibPointerConfig (zlibExt userExt))
    inftreesTU_fn_inflate_fixed inflateFixedAnn
    (InflateFixedPre prog gEnv m0 os0) (FrozenInflateFixedPost prog gEnv m0 os0)
    h.prog_fns_inflate_fixed inflateFixedAnn_erase
    (fun p hp => by simp [inftreesTU_fn_inflate_fixed] at hp; subst hp; rfl)
    (Or.inr ⟨rfl, fun _ _ _ _ _ _ hp => hp.1.1⟩)
    (by
      rintro m_clean m m' os os' args rv bs hslot
        ⟨_, _, sb0, so0, rfl, rfl, sb', so', blk0, hpt, hb0, _⟩
        ⟨_, _, sb, so, hargs, hsp, heff⟩
      injection hargs with hpeq; rw [hsp] at hpeq; injection hpeq with hsb hso; subst hsb hso
      injection hpt with hsb' hso'; subst hsb' hso'
      exact ⟨_, _, _, _, heff, fun x hx =>
        ⟨touchesBlock_nil x, fun heq => hslot.not_mem_of_some hb0 (heq ▸ hx)⟩⟩)
    (by
      rintro m0' m1 m2 os0' os' args rv hle hblks
        ⟨⟨rfl, rfl, hlib, _, sb, so, rfl, rfl, hfp, hsp, hoth,
          ⟨lfb, lfty, lblk, hlu1, hb1, hr1⟩, ⟨dfb, dfty, dblk, hlu2, hb2, hr2⟩, hlb, hdb⟩,
         sp2, sb2, so2, hargs2, hsp2, heff⟩
      exact ⟨⟨rfl, rfl, LibGlobalsOk.congr_blocks hblks hlib, _, sb, so, rfl, rfl,
        FramePreserved.congr_blocks_right hblks hfp,
        StackPostPreserved.congr_blocks_right hle hblks hsp,
        fun fld hn => (readField?_congr_block prog.tags (hblks sb)).trans (hoth fld hn),
        ⟨lfb, lfty, lblk, hlu1, (hblks lfb).trans hb1, (readField?_congr_block prog.tags (hblks sb)).trans hr1⟩,
        ⟨dfb, dfty, dblk, hlu2, (hblks dfb).trans hb2, (readField?_congr_block prog.tags (hblks sb)).trans hr2⟩,
        (readNatField?_congr_block prog.tags (hblks sb)).trans hlb,
        (readNatField?_congr_block prog.tags (hblks sb)).trans hdb⟩,
       sp2, sb2, so2, hargs2, hsp2, heff.post_ext hle hblks⟩)
    (fun hslot ⟨hlib, sp, sb, so, hargs, hsp, htc⟩ =>
      ⟨hslot.libGlobalsOk hlib, sp, sb, so, hargs, hsp, hslot.typedCell htc⟩)
    (by
      rintro m_clean m m_after os os' args rv bs hslot _
        ⟨hlib_c, _, sb0, so0, rfl, rfl, sb', so', blk0, hpt, hb0, _⟩
        ⟨⟨rfl, rfl, hlib_a, sp, sb, so, hargs, hsp, _, _, hoth,
          ⟨lfb, lfty, lblk, hlu1, hb1, hr1⟩, ⟨dfb, dfty, dblk, hlu2, hb2, hr2⟩, hlb, hdb⟩,
         sp2, sb2, so2, hargs2, hsp2, heff⟩
      subst hsp hsp2
      injection hpt with hsb' hso'; subst hsb' hso'
      injection hargs with hp1; injection hp1 with hsb1 hso1; subst hsb1 hso1
      injection hargs2 with hp2; injection hp2 with hsb2 hso2; subst hsb2 hso2
      have hnot_sb := hslot.not_mem_of_some hb0
      have heff_d := heff.post_drop hslot (fun _ _ => id)
      have hnot_lf : lfb ∉ bs := by
        rcases h.lenfix_prop with ⟨_, _, hlu', hm0', _, _, hsz', _⟩
        rw [hlu1] at hlu'; cases hlu'
        exact hslot.not_mem_of_some (BaseInv.global_block_eq_of_m0_size_ne h.base hlib_c.2.2 hm0' (by omega))
      have hnot_df : dfb ∉ bs := by
        rcases h.distfix_prop with ⟨_, _, hlu', hm0', _, _, hsz', _⟩
        rw [hlu2] at hlu'; cases hlu'
        exact hslot.not_mem_of_some (BaseInv.global_block_eq_of_m0_size_ne h.base hlib_c.2.2 hm0' (by omega))
      have hdsb := dropBlks_blocks_not_mem m_after bs hnot_sb
      refine ⟨⟨rfl, rfl, hslot.drop_libGlobalsOk hlib_c hlib_a, _, sb0, so0, rfl, rfl,
        LocalEffect.to_framePreserved heff_d (fun b _ hn => ⟨touchesBlock_nil b, hn, id⟩) (fun _ _ _ => id),
        LocalEffect.to_stackPostPreserved heff_d (fun b htm => htm.elim (False.elim ∘ touchesBlock_nil b) id),
        fun fld hn => (readField?_congr_block prog.tags hdsb).trans
          ((hoth fld hn).trans (readField?_congr_block prog.tags (hslot.agree sb0 hnot_sb))),
        ⟨lfb, lfty, lblk, hlu1, (dropBlks_blocks_not_mem m_after bs hnot_lf).trans hb1,
          (readField?_congr_block prog.tags hdsb).trans hr1⟩,
        ⟨dfb, dfty, dblk, hlu2, (dropBlks_blocks_not_mem m_after bs hnot_df).trans hb2,
          (readField?_congr_block prog.tags hdsb).trans hr2⟩,
        (readNatField?_congr_block prog.tags hdsb).trans hlb,
        (readNatField?_congr_block prog.tags hdsb).trans hdb⟩,
        _, sb0, so0, rfl, rfl, heff_d⟩)
    (inflate_fixed_vcFn h userExt)

end Zlib.Proof.BenchMethod2
