import Zlib.Proof.Gzwrite.Init.DeflWire
import Zlib.Proof.Gzwrite.Init.DeflOkEff
import Zlib.Proof.Gzwrite.InvRestore

/-! # `gz_init`: the successful-`deflateInit2_` tail and its frozen post (`Zlib.Proof.GzwriteInitDeflOk`) -/

namespace Zlib.Proof
open C99 C99.Sem C99.Proof C99.Proof.VCGen Zlib.Spec Zlib.Gzwrite Zlib.Proof.GzlibCore
set_option maxRecDepth 200000
set_option maxHeartbeats 400000

theorem gzInitDeflOk_holds {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState}
    (h : InitLibzAllProps prog gEnv m0 os0) (userExt : ExtHandler)
    (D : FrozenCallSpec prog zlibPointerConfig (zlibExt userExt) Zlib.Deflate.deflateTU_fn_deflateInit2_
      (DeflateInit2Pre prog gEnv m0 os0) (DeflateInit2PostW prog gEnv m0 os0)) :
    GzInitDeflOkHyp (prog := prog) (gEnv := gEnv) (m0 := m0) (os0 := os0) (gzInitSpecs h userExt D) := by
  intro m os gz m'' os' hok n ob m3 os3 m4 hpo3 hw4 hnw hdir level strat hlv hst m1 m2 m5 hm1 hm2 hm5 hza hzf hop
    vb hle base rv m6 os6 hpo hrv
  obtain ⟨gw0, n0, bid, m', hgz0, hp, hpo0, hnin, hw0⟩ := hok
  obtain ⟨gw, hargs, hstep, hsize0⟩ := hp
  have hg : gw.gzBid = gz := by
    simp only [List.cons.injEq, Val.ptr.injEq, and_true] at hargs; exact hargs.symm
  subst hg
  have hPRE := hstep
  obtain ⟨hlib, hinv, hmode, hfresh, hstr, _⟩ := hstep
  obtain ⟨hos, hlei, hres⟩ := hpo0
  subst os'
  rcases hres with ⟨hnull, _⟩ | ⟨nn, bid', blk, hargsM, hrv, _, hge, hlt2, hnone, hsome, hbsz, hbal, hbp, hbk, _, hoth⟩
  · cases hnull
  injection hrv with hrv1 _; subst hrv1
  obtain ⟨hos3, hle3, hres3⟩ := hpo3
  subst os3
  rcases hres3 with ⟨hnull, _⟩ | ⟨nno, ob', blko, hargsMo, hrvo, _, hgeo, hlto, hnoneo, hsomeo, hbszo, hbalo, hbpo, hbko, _, hotho⟩
  · cases hnull
  injection hrvo with hrvo1 _; subst hrvo1
  obtain ⟨gzBlk, hgzb, hgzk, hgzp, hgzsz, hgzal⟩ := hinv.2.1
  have hgz_own : gw.gzBid ∈ gw.ownedList := by simp [GzWitness.ownedList]
  have hgz_ne : gw.gzBid ≠ bid := fun e => by rw [e, hnone] at hgzb; cases hgzb
  have hne_err : gw.gzBid ≠ os.errnoBlk := by rw [hlib.2.2.errnoBlkEq]; exact (hfresh _ hgz_own).2
  have hgz' : m'.blocks gw.gzBid = some gzBlk := (hoth _ hgz_ne).trans hgzb
  obtain ⟨_, _, _, hpath⟩ := hinv.2.2.1
  have hsat' := gzState_to_structAt_empty h ⟨gzBlk, hgz', hgzk, hgzp, hgzsz, hgzal⟩
    (by rw [readField?_congr_block prog.tags (hoth _ hgz_ne)]; exact hpath)
  obtain ⟨m5', hw5, hsat5, hmutA⟩ := hsat'.writeField_some
    (by gz_schema_field_tac : gzStateSchema.field? "in" = some _) rfl (vst_ptr (ty := (CTy.int IntKind.u8).ptr) bid 0)
  have hm5' : m5' = m'' := Option.some.inj (hw5.symm.trans hw0)
  subst m5'
  obtain ⟨gzB5, hgz5, _, _⟩ := hmutA.2.2 gzBlk hgz'
  have hgzob : gw.gzBid ≠ ob := fun e => by rw [← e, hgz5] at hnoneo; cases hnoneo
  have hsat3 := hsat5.of_blocks_eq (hotho _ hgzob)
  obtain ⟨m6', hw6, hsat6, hmutB⟩ := hsat3.writeField_some
    (by gz_schema_field_tac : gzStateSchema.field? "out" = some _) rfl (vst_ptr (ty := (CTy.int IntKind.u8).ptr) ob 0)
  have hm6' : m6' = m4 := Option.some.inj (hw6.symm.trans hw4)
  subst m6'
  have hgz3 : m3.blocks gw.gzBid = some gzB5 := (hotho _ hgzob).trans hgz5
  obtain ⟨gzB4, hgz4, _, _⟩ := hmutB.2.2 gzB5 hgz3
  obtain ⟨gzB1, hgz1, _, _⟩ := hm1.2.2 gzB4 hgz4
  obtain ⟨gzB2, hgz2, _, _⟩ := hm2.2.2 gzB1 hgz1
  have hro := allocAt_strLit_roExt hle base "1.4.0.1-motley" (by decide)
  -- the effect `m → gzwVerMem m5`
  let LA : List (BlockId × Nat × Nat) := [(gw.gzBid, 48, 56), (gw.gzBid, 56, 64), (gw.gzBid, 200, 208),
    (gw.gzBid, 208, 216), (gw.gzBid, 216, 224)]
  have eA : OSLocalEffect m (gzwVerMem m5 vb hle base) os os LA (fun _ => False) (fun b => b = bid ∨ b = ob)
      (fun _ => False) :=
    ((((((OSLocalEffect.of_malloc_ok (os := os) hlei hge hlt2 hnone hsome hbp hbk hoth).mono
      (fun _ _ h => False.elim (inMutRanges_nil _ _ h)) (fun _ h => False.elim (touchesBlock_nil _ h))
      (fun _ h => h) (fun _ h => h) (mr2 := LA)).step_range_mem hmutA (by simp [hgz']) (.head _)
        (Nat.le_refl _) (Nat.le_refl _)).trans_clean
      (OSLocalEffect.of_malloc_ok (os := os) hle3 hgeo hlto hnoneo hsomeo hbpo hbko hotho)
      (fun _ _ h => h.elim) (fun x h => h.elim Or.inl Or.inr)).step_range_mem hmutB (by simp [hgz3]) (.tail _ (.head _))
        (Nat.le_refl _) (Nat.le_refl _)).step_range_mem
      hm1 (by simp [hgz4]) (.tail _ (.tail _ (.head _))) (Nat.le_refl _) (Nat.le_refl _)).step_range_mem
      hm2 (by simp [hgz1]) (.tail _ (.tail _ (.tail _ (.head _)))) (Nat.le_refl _) (Nat.le_refl _)
      |>.step_range_mem hm5 (by simp [hgz2]) (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))) (Nat.le_refl _)
        (Nat.le_refl _) |>.step_roExt_same hro
  have hLA : ∀ x, TouchesBlock LA x → x = gw.gzBid := by
    rintro x ⟨r0, hr0, hrx⟩
    simp only [LA, List.mem_cons, List.not_mem_nil, or_false] at hr0
    rcases hr0 with rfl | rfl | rfl | rfl | rfl <;> exact hrx.symm
  have hlibv : LibGlobalsOk prog gEnv m0 os0 (gzwVerMem m5 vb hle base) os := OSLocalEffect.to_libGlobalsOk hlib eA
    (fun b hm0 _ => ⟨fun ht => (by
        have hb := hLA _ ht; subst hb
        have h1 := (hfresh _ hgz_own).1; rw [Option.isNone_iff_eq_none] at h1; rw [h1] at hm0; cases hm0),
      id, id, fun _ => rfl⟩) (fun _ => rfl)
  -- the `z_stream` cell
  have hsat5v : StructAt prog.tags (gzwVerMem m5 vb hle base) gw.gzBid 0 gzStateSchema true FieldVals.empty := by
    have s1 := (hsat6.of_memMut_field hm1 (by gz_schema_field_tac : gzStateSchema.field? "strm" = some _)
      (by decide) (by decide)).of_memMut_field hm2 (by gz_schema_field_tac : gzStateSchema.field? "strm" = some _)
      (by decide) (by decide)
    have s2 := s1.of_memMut_field hm5 (by gz_schema_field_tac : gzStateSchema.field? "strm" = some _)
      (by decide) (by decide)
    obtain ⟨gzB5', hgz5'', _, _⟩ := hm5.2.2 gzB2 hgz2
    have s3 := s2.of_blocks_eq (hro.2.1 _ (mem_lt_nextBlock hgz5''))
    exact ⟨s3.layoutOK, s3.cell, fun _ _ _ hv => by cases hv⟩
  have h136 : Int64.ofInt ((0 : Int64).toInt + 136) = 136 := by decide
  have hstv : StructAt prog.tags (gzwVerMem m5 vb hle base) gw.gzBid 136 zStreamSchema true FieldVals.empty := by
    have := gzState_strm_member hsat5v (zStreamLayoutOK_of_init h); rw [h136] at this; exact this
  obtain ⟨cblk, hcb, hcrw, hcin, hcal⟩ := hstv.cell
  have hok_z := zStreamLayoutOK_of_init h
  obtain ⟨gzB5', hgz5'', _, _⟩ := hm5.2.2 gzB2 hgz2
  have hgzv : (gzwVerMem m5 vb hle base).blocks gw.gzBid = m5.blocks gw.gzBid := hro.2.1 _ (mem_lt_nextBlock hgz5'')
  have hsatV : StructAt prog.tags (gzwVerMem m5 vb hle base) gw.gzBid 0 gzStateSchema true
      ((((((FieldVals.empty.set "in" (.ptr bid 0)).set "out" (.ptr ob 0)).clear "strm").clear "strm").clear "strm")) :=
    (((hsat6.of_memMut_field hm1 (by gz_schema_field_tac : gzStateSchema.field? "strm" = some _)
      (by decide) (by decide)).of_memMut_field hm2 (by gz_schema_field_tac : gzStateSchema.field? "strm" = some _)
      (by decide) (by decide)).of_memMut_field hm5 (by gz_schema_field_tac : gzStateSchema.field? "strm" = some _)
      (by decide) (by decide)).of_blocks_eq (hro.2.1 _ (mem_lt_nextBlock hgz5''))
  have hok_g := gzStateLayoutOK_of_init h
  -- the successful call
  obtain ⟨⟨hos6, _, strm', lv', me, wb, ml, st', ss, vp, r', hargs', hret', _, hcase⟩, strmPtr, mr, mb, al, hhead,
    hLE, htouch, hal⟩ := hpo.1.1
  simp only [gzwDeflArgs, List.head?_cons, Option.some.injEq] at hhead
  subst hhead
  have hos6' := hos6.symm
  subst hos6'
  have hs' : strm' = .ptr gw.gzBid 136 := by
    simp only [gzwDeflArgs, List.cons.injEq] at hargs'; exact hargs'.1.symm
  have hwb : wb = BitVec.ofInt 32 31 := by
    simp only [gzwDeflArgs, List.cons.injEq] at hargs'; obtain ⟨_, _, _, h4, _⟩ := hargs'; cases h4; rfl
  rw [hrv] at hret'
  have hr0' : r' = 0 := by cases hret'; rfl
  obtain ⟨_, sb, soff, dw, hsp, hsbdw, hdwnone, hdwfresh, hDSI, hSAI, hgzh, hwrap, hfld4, hmsgN, hpor, hfp,
    hnhl⟩ := hcase.resolve_right (fun ⟨hrne, _⟩ => hrne (by rw [hr0']; rfl))
  subst hs'
  injection hsp with e1 e2; subst e1 e2
  have eD := gzw_osLE_deflInit2_ok hLE (fun b hb => by
    have := htouch b hb; simp only [PtrBlock, Option.some.injEq] at this; exact this.symm) hpor
  -- the `gz_state` facts at `m6`
  have hinv0 := hinv
  rcases hinv0 with ⟨hnd, _, ⟨plen, hp_blk, hp_str, hp_fld⟩, hmsg, mode, fd, size, want, direct, again, past, level', strat', skip, err, xHave, xPos,
    f1, f2, f3, f4, f5, f6, f7, f8, f9, f10, f11, f12, f13, b1, b2, b3, b4, b5, b6, b7, b8, b9, b10, _, hmw, hsz0, _, _⟩
  rw [hmode] at f1; cases f1
  rw [hdir] at f5; cases f5
  rw [hsize0] at f3; cases f3
  obtain ⟨hin0, hout0, hst0, hxh0, _, hav0, _, hdir01⟩ := hsz0 rfl
  obtain ⟨blkv, hbv, hrwv, hinv', halv⟩ := hsatV.cell
  obtain ⟨blk6, hb6, hs6, ha6, hp6, hk6, hba6⟩ := hpor.1 blkv hbv
  have hrf : ∀ fld fd, gzStateSchema.field? fld = some fd → fd.off + fd.sz ≤ 136 →
      readField? prog.tags m6 (.ptr gw.gzBid 0) "gz_state" fld =
        readField? prog.tags (gzwVerMem m5 vb hle base) (.ptr gw.gzBid 0) "gz_state" fld := by
    intro fld fd hf hle'
    obtain ⟨hmem, hnm⟩ := StructSchema.field?_mem hf
    have hfl : C99.fieldLayout? prog.tags (.structTy "gz_state") fld = some (fd.off, fd.ty) := by
      rw [← hnm]; exact hok_g.fieldLayoutSome fd hmem
    have hsz := (hok_g.fieldSizesAligns fd hmem).1
    have h136 : ((136 : Int64)).toInt = 136 := by decide
    exact hpor.readField?_outside prog.tags hbv hfl (by simp) (by simp; omega) (Or.inl (by rw [h136, hsz]; simp; omega))
  have hrA : ∀ fld fd, gzStateSchema.field? fld = some fd →
      (fd.off + fd.sz ≤ 48 ∨ (64 ≤ fd.off ∧ fd.off + fd.sz ≤ 200)) →
      readField? prog.tags (gzwVerMem m5 vb hle base) (.ptr gw.gzBid 0) "gz_state" fld =
        readField? prog.tags m (.ptr gw.gzBid 0) "gz_state" fld := fun fld fd hf hc =>
    readField?_gz_of_osLocalEffect h eA hgzb hne_err id (fun _ => rfl) hf (fun r0 hr0 _ => by
      simp only [LA, List.mem_cons, List.not_mem_nil, or_false] at hr0
      rcases hr0 with rfl | rfl | rfl | rfl | rfl <;> (dsimp only; omega))
  have hwant6 : readNatField? prog.tags m6 (.ptr gw.gzBid 0) "gz_state" "want" = some want := by
    unfold readNatField? at f4 ⊢
    rw [hrf "want" _ (by gz_schema_field_tac) (by decide), hrA "want" _ (by gz_schema_field_tac) (by decide)]; exact f4
  have hdir6 : readIntField? prog.tags m6 (.ptr gw.gzBid 0) "gz_state" "direct" = some 0 := by
    unfold readIntField? at hdir ⊢
    rw [hrf "direct" _ (by gz_schema_field_tac) (by decide), hrA "direct" _ (by gz_schema_field_tac) (by decide)]
    exact hdir
  have hout6 : readField? prog.tags m6 (.ptr gw.gzBid 0) "gz_state" "out" = some (.ptr ob 0) := by
    rw [hrf "out" _ (by gz_schema_field_tac) (by decide)]
    exact structAt_readField?_eq_i hsatV rfl (by gz_schema_field_tac) (by vc_field_vals_tac)
  have hin6 : readField? prog.tags m6 (.ptr gw.gzBid 0) "gz_state" "in" = some (.ptr bid 0) := by
    rw [hrf "in" _ (by gz_schema_field_tac) (by decide)]
    exact structAt_readField?_eq_i hsatV rfl (by gz_schema_field_tac) (by vc_field_vals_tac)
  have hS0 : StructAt prog.tags m6 gw.gzBid 0 gzStateSchema true FieldVals.empty :=
    ⟨hsatV.layoutOK, ⟨blk6, hb6, fun h' => by rw [hp6]; exact hrwv h', by
      unfold Mem.inBounds at hinv' ⊢; rw [hs6]; exact hinv', by unfold Mem.isAligned at halv ⊢; rw [hba6]; exact halv⟩,
      fun _ _ _ hv => by cases hv⟩
  have hsat6 := ((hS0.withField (by gz_schema_field_tac : gzStateSchema.field? "want" = some _)
      (readVal_u32_of_readNatField?_schema hok_g rfl (by gz_schema_field_tac) rfl hwant6).2).withField
      (by gz_schema_field_tac : gzStateSchema.field? "direct" = some _)
      (readVal_i32_of_readIntField?_schema hok_g rfl (by gz_schema_field_tac) rfl hdir6).2.2).withField
      (by gz_schema_field_tac : gzStateSchema.field? "out" = some _)
      (readVal_of_readField?_schema hok_g rfl (by gz_schema_field_tac) hout6)
  have h136 : Int64.ofInt ((0 : Int64).toInt + 136) = 136 := by decide
  have hst6 : StructAt prog.tags m6 gw.gzBid 136 zStreamSchema true FieldVals.empty := by
    have := gzState_strm_member hS0 (zStreamLayoutOK_of_init h); rw [h136] at this; exact this
  refine gzInit_tail h hsat6 hst6 (by vc_field_vals_tac) (by vc_field_vals_tac) (fun _ => ⟨ob, by vc_field_vals_tac⟩)
    (fun m1' m2' hmA hniA hmB hszB => ⟨fun hd0 => absurd (by decide) hd0,
      fun _ ob' hvo' m3' m4' m5' hmC haoC hmD hnoD hmE hxnE rv' hrv' => ?_⟩)
  have hob' : ob' = ob := by
    simp [FieldVals.set] at hvo'; exact hvo'.symm
  have hob'' := hob'.symm
  subst hob''
  subst hrv'
  show FrozenGzInitPostC prog gEnv m0 os0 m os [.ptr gw.gzBid 0] (.int .i32 0) m5' os
  -- gz block through the tail
  obtain ⟨gB1, hgB1, hmB1, _⟩ := hmA.2.2 blk6 hb6
  obtain ⟨gB2, hgB2, hmB2, _⟩ := hmB.2.2 gB1 hgB1
  obtain ⟨gB3, hgB3, hmB3, _⟩ := hmC.2.2 gB2 hgB2
  obtain ⟨gB4, hgB4, hmB4, _⟩ := hmD.2.2 gB3 hgB3
  obtain ⟨gB5, hgB5, hmB5, _⟩ := hmE.2.2 gB4 hgB4
  -- tail effects
  have eT6 : OSLocalEffect m6 m5' os os [(gw.gzBid, 136, 144), (gw.gzBid, 40, 44), (gw.gzBid, 168, 172),
      (gw.gzBid, 160, 168), (gw.gzBid, 8, 16)] (fun _ => False) (fun _ => False) (fun _ => False) :=
    (((((OSLocalEffect.refl_mr m6 os _).step_range_mem hmA (by simp [hb6]) (.head _) (Nat.le_refl _) (Nat.le_refl _)).step_range_mem
      hmB (by simp [hgB1]) (.tail _ (.head _)) (Nat.le_refl _) (Nat.le_refl _)).step_range_mem
      hmC (by simp [hgB2]) (.tail _ (.tail _ (.head _))) (Nat.le_refl _) (Nat.le_refl _)).step_range_mem
      hmD (by simp [hgB3]) (.tail _ (.tail _ (.tail _ (.head _)))) (Nat.le_refl _) (Nat.le_refl _)).step_range_mem
      hmE (by simp [hgB4]) (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))) (Nat.le_refl _) (Nat.le_refl _)
  have eT1 : OSLocalEffect m1' m5' os os [(gw.gzBid, 40, 44), (gw.gzBid, 168, 172),
      (gw.gzBid, 160, 168), (gw.gzBid, 8, 16)] (fun _ => False) (fun _ => False) (fun _ => False) :=
    ((((OSLocalEffect.refl_mr m1' os _).step_range_mem
      hmB (by simp [hgB1]) (.head _) (Nat.le_refl _) (Nat.le_refl _)).step_range_mem
      hmC (by simp [hgB2]) (.tail _ (.head _)) (Nat.le_refl _) (Nat.le_refl _)).step_range_mem
      hmD (by simp [hgB3]) (.tail _ (.tail _ (.head _))) (Nat.le_refl _) (Nat.le_refl _)).step_range_mem
      hmE (by simp [hgB4]) (.tail _ (.tail _ (.tail _ (.head _)))) (Nat.le_refl _) (Nat.le_refl _)
  have eT2 : OSLocalEffect m2' m5' os os [(gw.gzBid, 168, 172), (gw.gzBid, 160, 168), (gw.gzBid, 8, 16)]
      (fun _ => False) (fun _ => False) (fun _ => False) :=
    (((OSLocalEffect.refl_mr m2' os _).step_range_mem
      hmC (by simp [hgB2]) (.head _) (Nat.le_refl _) (Nat.le_refl _)).step_range_mem
      hmD (by simp [hgB3]) (.tail _ (.head _)) (Nat.le_refl _) (Nat.le_refl _)).step_range_mem
      hmE (by simp [hgB4]) (.tail _ (.tail _ (.head _))) (Nat.le_refl _) (Nat.le_refl _)
  have eT3 : OSLocalEffect m3' m5' os os [(gw.gzBid, 160, 168), (gw.gzBid, 8, 16)]
      (fun _ => False) (fun _ => False) (fun _ => False) :=
    ((OSLocalEffect.refl_mr m3' os _).step_range_mem
      hmD (by simp [hgB3]) (.head _) (Nat.le_refl _) (Nat.le_refl _)).step_range_mem
      hmE (by simp [hgB4]) (.tail _ (.head _)) (Nat.le_refl _) (Nat.le_refl _)
  have eT4 : OSLocalEffect m4' m5' os os [(gw.gzBid, 8, 16)] (fun _ => False) (fun _ => False) (fun _ => False) :=
    (OSLocalEffect.refl_mr m4' os _).step_range_mem hmE (by simp [hgB4]) (.head _) (Nat.le_refl _) (Nat.le_refl _)
  have hne6 : gw.gzBid ≠ os.errnoBlk := hne_err
  -- z_stream fields at m5'
  have zS : ∀ {mA : Mem} {mr' : List (BlockId × Nat × Nat)} {bA : Block},
      OSLocalEffect mA m5' os os mr' (fun _ => False) (fun _ => False) (fun _ => False) →
      mA.blocks gw.gzBid = some bA → ∀ fld fd, zStreamSchema.field? fld = some fd →
      (∀ r ∈ mr', r.1 = gw.gzBid → r.2.2 ≤ 136 + fd.off ∨ 136 + fd.off + fd.sz ≤ r.2.1) →
      readField? prog.tags m5' (.ptr gw.gzBid 136) "z_stream_s" fld =
        readField? prog.tags mA (.ptr gw.gzBid 136) "z_stream_s" fld :=
    fun he hb fld fd hf hd => readField?_strm_of_osLocalEffect h he hb hne6 id (fun _ => rfl) hf hd
  have gS : ∀ {mA : Mem} {mr' : List (BlockId × Nat × Nat)} {bA : Block},
      OSLocalEffect mA m5' os os mr' (fun _ => False) (fun _ => False) (fun _ => False) →
      mA.blocks gw.gzBid = some bA → ∀ fld fd, gzStateSchema.field? fld = some fd →
      (∀ r ∈ mr', r.1 = gw.gzBid → r.2.2 ≤ fd.off ∨ fd.off + fd.sz ≤ r.2.1) →
      readField? prog.tags m5' (.ptr gw.gzBid 0) "gz_state" fld =
        readField? prog.tags mA (.ptr gw.gzBid 0) "gz_state" fld :=
    fun he hb fld fd hf hd => readField?_gz_of_osLocalEffect h he hb hne6 id (fun _ => rfl) hf hd
  have hin5 : readField? prog.tags m5' (.ptr gw.gzBid 0) "gz_state" "in" = some (.ptr bid 0) := by
    rw [gS eT6 hb6 "in" _ (by gz_schema_field_tac) (fun r0 hr0 _ => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hr0
      rcases hr0 with rfl | rfl | rfl | rfl | rfl <;> (dsimp only; omega))]; exact hin6
  have hout5 : readField? prog.tags m5' (.ptr gw.gzBid 0) "gz_state" "out" = some (.ptr ob 0) := by
    rw [gS eT6 hb6 "out" _ (by gz_schema_field_tac) (fun r0 hr0 _ => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hr0
      rcases hr0 with rfl | rfl | rfl | rfl | rfl <;> (dsimp only; omega))]; exact hout6
  have hsz5 : readField? prog.tags m5' (.ptr gw.gzBid 0) "gz_state" "size" =
      some (.int .u32 (BitVec.ofNat IntKind.u32.bits want)) := by
    rw [gS eT2 hgB2 "size" _ (by gz_schema_field_tac) (fun r0 hr0 _ => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hr0
      rcases hr0 with rfl | rfl | rfl <;> (dsimp only; omega))]; exact hszB
  have hni5 : readField? prog.tags m5' (.ptr gw.gzBid 136) "z_stream_s" "next_in" = some .null := by
    rw [zS eT1 hgB1 "next_in" _ (by gz_schema_field_tac) (fun r0 hr0 _ => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hr0
      rcases hr0 with rfl | rfl | rfl | rfl <;> (dsimp only; omega))]; exact hniA
  have hao5 : readField? prog.tags m5' (.ptr gw.gzBid 136) "z_stream_s" "avail_out" =
      some (.int .u32 (BitVec.ofNat IntKind.u32.bits want)) := by
    rw [zS eT3 hgB3 "avail_out" _ (by gz_schema_field_tac) (fun r0 hr0 _ => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hr0
      rcases hr0 with rfl | rfl <;> (dsimp only; omega))]; exact haoC
  have hno5 : readField? prog.tags m5' (.ptr gw.gzBid 136) "z_stream_s" "next_out" = some (.ptr ob 0) := by
    rw [zS eT4 hgB4 "next_out" _ (by gz_schema_field_tac) (fun r0 hr0 _ => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hr0
      subst hr0; (dsimp only; omega))]; exact hnoD
  have zT6 : ∀ fld fd, zStreamSchema.field? fld = some fd → 16 ≤ fd.off → fd.off + fd.sz ≤ 24 ∨ 36 ≤ fd.off →
      readField? prog.tags m5' (.ptr gw.gzBid 136) "z_stream_s" fld =
        readField? prog.tags m6 (.ptr gw.gzBid 136) "z_stream_s" fld := fun fld fd hf h1 h2 =>
    zS eT6 hb6 fld fd hf (fun r0 hr0 _ => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hr0
      rcases hr0 with rfl | rfl | rfl | rfl | rfl <;> (dsimp only; omega))
  have hav5 : readNatField? prog.tags m5' (.ptr gw.gzBid 136) "z_stream_s" "avail_in" = some 0 := by
    have e1 := zS eT6 hb6 "avail_in" _ (by gz_schema_field_tac) (fun r0 hr0 _ => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hr0
      rcases hr0 with rfl | rfl | rfl | rfl | rfl <;> (dsimp only; omega))
    have e2 := hfld4 "avail_in" (by simp)
    have e3 := readField?_strm_of_osLocalEffect h eA hgzb hne_err id (fun _ => rfl)
      (by gz_schema_field_tac : zStreamSchema.field? "avail_in" = some _) (fun r0 hr0 _ => by
        simp only [LA, List.mem_cons, List.not_mem_nil, or_false] at hr0
        rcases hr0 with rfl | rfl | rfl | rfl | rfl <;> (dsimp only; omega))
    unfold readNatField? at hav0 ⊢
    rw [e1, e2, e3]; exact hav0
  -- the whole effect `m → m5'`
  have eAD := osLE_drop_mb (eA.trans eD) (fun b hb => by
    rcases hb with h | h | ⟨h, _⟩ <;> first | exact h.elim | exact h)
  have E := osLE_drop_mb (eAD.trans eT6) (fun b hb => by
    rcases hb with h | h | ⟨h, _⟩ <;> first | exact h.elim | exact h)
  have hnfE : ¬ ((False ∨ (False ∧ (m.blocks gw.gzBid).isSome = true)) ∨
      (False ∧ (m.blocks gw.gzBid).isSome = true)) := by
    rintro ((h | ⟨h, _⟩) | ⟨h, _⟩) <;> exact h
  have hT : ∀ x, TouchesBlock ((LA ++ [(gw.gzBid, 136, 248)]) ++ [(gw.gzBid, 136, 144), (gw.gzBid, 40, 44),
      (gw.gzBid, 168, 172), (gw.gzBid, 160, 168), (gw.gzBid, 8, 16)]) x → x = gw.gzBid := by
    rintro x ⟨r0, hr0, hrx⟩
    simp only [LA, List.cons_append, List.nil_append, List.mem_cons, List.not_mem_nil, or_false] at hr0
    rcases hr0 with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> exact hrx.symm
  have hG : ∀ fld fd, gzStateSchema.field? fld = some fd →
      (fd.off + fd.sz ≤ 8 ∨ (16 ≤ fd.off ∧ fd.off + fd.sz ≤ 40) ∨ (44 ≤ fd.off ∧ fd.off + fd.sz ≤ 48) ∨
        (64 ≤ fd.off ∧ fd.off + fd.sz ≤ 136)) →
      readField? prog.tags m5' (.ptr gw.gzBid 0) "gz_state" fld = readField? prog.tags m (.ptr gw.gzBid 0) "gz_state" fld :=
    fun fld fd hf hc => readField?_gz_of_osLocalEffect h E hgzb hne_err hnfE (fun _ => rfl) hf (fun r0 hr0 _ => by
      simp only [LA, List.cons_append, List.nil_append, List.mem_cons, List.not_mem_nil, or_false] at hr0
      rcases hr0 with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> (dsimp only; omega))
  -- block bookkeeping
  obtain ⟨eb, heb, _⟩ := hlib.2.2.errnoValid
  obtain ⟨ebv, hebv, _⟩ := hlibv.2.2.errnoValid
  have hbid_err : bid ≠ os.errnoBlk := fun e => by rw [← e, hnone] at heb; cases heb
  have hm''eq : ∀ b, b ≠ gw.gzBid → b ≠ bid → m''.blocks b = m.blocks b := fun b h1 h2 =>
    (hmutA.2.1 b h1).trans (hoth b h2)
  have hob_m : ∀ b, (m.blocks b).isSome = true → b ≠ bid ∧ b ≠ ob := by
    intro b hb
    refine ⟨fun e => (by rw [e, hnone] at hb; cases hb), fun e => ?_⟩
    rw [e] at hb
    by_cases hg : ob = gw.gzBid
    · exact hgzob hg.symm
    · rw [hm''eq ob hg (fun e => by rw [e, hnone] at hb; cases hb)] at hnoneo; rw [hnoneo] at hb; cases hb
  have hob_err : ob ≠ os.errnoBlk := fun e => (hob_m _ (by rw [← e] at heb; rw [heb]; rfl)).2 rfl
  have hbid_ob : bid ≠ ob := fun e => by
    have h1 : m''.blocks bid = some blk := (hmutA.2.1 bid hgz_ne.symm).trans hsome
    rw [e, hnoneo] at h1; cases h1
  have hVeq : ∀ b, b ≠ gw.gzBid → (m4.blocks b).isSome = true →
      (gzwVerMem m5 vb hle base).blocks b = m4.blocks b := by
    intro b hb hs
    have e1 := (hm5.2.1 b hb).trans ((hm2.2.1 b hb).trans (hm1.2.1 b hb))
    obtain ⟨bk, hbk'⟩ := Option.isSome_iff_exists.mp hs
    rw [hro.2.1 b (mem_lt_nextBlock (e1.trans hbk')), e1]
  have hbidV : (gzwVerMem m5 vb hle base).blocks bid = some blk := by
    have h4 : m4.blocks bid = some blk :=
      (hmutB.2.1 bid hgz_ne.symm).trans ((hotho bid hbid_ob).trans ((hmutA.2.1 bid hgz_ne.symm).trans hsome))
    rw [hVeq bid hgz_ne.symm (by rw [h4]; rfl), h4]
  have hobV : (gzwVerMem m5 vb hle base).blocks ob = some blko := by
    have h4 : m4.blocks ob = some blko := (hmutB.2.1 ob (Ne.symm hgzob)).trans hsomeo
    rw [hVeq ob (Ne.symm hgzob) (by rw [h4]; rfl), h4]
  have hexV : ∀ b, (m.blocks b).isSome = true → ((gzwVerMem m5 vb hle base).blocks b).isSome = true := by
    intro b hb
    by_cases hg : b = gw.gzBid
    · subst hg; rw [hgzv, hgz5'']; rfl
    by_cases he : b = os.errnoBlk
    · subst he; rw [hebv]; rfl
    rw [eA.2.2.2.2.1 b hb (fun ht => hg (hLA _ ht)) id id he (fun _ => rfl)]; exact hb
  have hdwN : ∀ b ∈ dw.ownedList, (m.blocks b).isNone = true := by
    intro b hb
    cases hmb : m.blocks b with
    | none => rfl
    | some _ =>
      have := hexV b (by rw [hmb]; rfl); have h2 := hdwnone b hb
      rw [Option.isNone_iff_eq_none] at h2; rw [h2] at this; cases this
  have hbid_dw : bid ∉ dw.ownedList := fun hm => by
    have := hdwnone _ hm; rw [hbidV] at this; cases this
  have hob_dw : ob ∉ dw.ownedList := fun hm => by
    have := hdwnone _ hm; rw [hobV] at this; cases this
  have hgz_dw : gw.gzBid ∉ dw.ownedList := fun hm => by
    have := hdwnone _ hm; rw [hgzv, hgz5''] at this; cases this
  have hT6 : ∀ b, b ≠ gw.gzBid → m5'.blocks b = m6.blocks b := fun b hg =>
    (hmE.2.1 b hg).trans ((hmD.2.1 b hg).trans ((hmC.2.1 b hg).trans ((hmB.2.1 b hg).trans (hmA.2.1 b hg))))
  have hD6 : ∀ b, b ≠ gw.gzBid → b ≠ os.errnoBlk → ((gzwVerMem m5 vb hle base).blocks b).isSome = true →
      m5'.blocks b = (gzwVerMem m5 vb hle base).blocks b := by
    intro b hg he hs
    rw [hT6 b hg]
    exact eD.2.2.2.2.1 b hs (fun ⟨r0, hr0, hrx⟩ => by
      simp only [List.mem_singleton] at hr0; subst hr0; exact hg hrx.symm) id id he (fun _ => rfl)
  have hbid5 : m5'.blocks bid = some blk := by
    rw [hD6 bid hgz_ne.symm hbid_err (by rw [hbidV]; rfl), hbidV]
  have hob5 : m5'.blocks ob = some blko := by
    rw [hD6 ob (Ne.symm hgzob) hob_err (by rw [hobV]; rfl), hobV]
  have hdw5 : ∀ b ∈ dw.ownedList, m5'.blocks b = m6.blocks b := fun b hb =>
    hT6 b (fun e => hgz_dw (e ▸ hb))
  -- the new witness
  cases hargsM
  cases hargsMo
  let gw1 : GzWitness := { gw with in? := some bid, out? := some ob, stream? := some (.inr dw) }
  have hperm : gw1.ownedList = gw.ownedList ++ (bid :: ob :: dw.ownedList) := by
    simp [gw1, GzWitness.ownedList, hin0, hout0, hst0, GzWitness.streamOwnedList]
  have hexm : ∀ b ∈ gw.ownedList, (m.blocks b).isSome = true := fun b hb => by
    obtain ⟨bk, hbk', _⟩ := hinv.owned_heap b hb; rw [hbk']; rfl
  have hmem1 : ∀ b, b ∈ gw1.ownedList ↔ b ∈ gw.ownedList ∨ b = bid ∨ b = ob ∨ b ∈ dw.ownedList := fun b => by
    rw [hperm]; simp
  have hnd1 : gw1.ownedList.Nodup := by
    rw [hperm, List.nodup_append]
    refine ⟨hnd, List.nodup_cons.mpr ⟨fun hm => ?_, List.nodup_cons.mpr ⟨hob_dw, hDSI.1.1⟩⟩, fun a ha b hb => ?_⟩
    · rcases List.mem_cons.mp hm with e | hm
      · exact hbid_ob e
      · exact hbid_dw hm
    · intro e; subst e
      have hs := hexm a ha
      rcases List.mem_cons.mp hb with e | hb
      · exact (hob_m a hs).1 e
      rcases List.mem_cons.mp hb with e | hb
      · exact (hob_m a hs).2 e
      · have := hdwN a hb; rw [Option.isNone_iff_eq_none] at this; rw [this] at hs; cases hs
  have NF : ∀ b, ¬ ((False ∨ (False ∧ (m.blocks b).isSome = true)) ∨ (False ∧ (m.blocks b).isSome = true)) :=
    fun b => by rintro ((h | ⟨h, _⟩) | ⟨h, _⟩) <;> exact h
  have hAl : ∀ b, ((((b = bid ∨ b = ob) ∧ ¬False) ∨ al b) ∧ ¬False) ∨ False →
      b ∈ gw1.ownedList ∧ b ∉ gw.ownedList := by
    intro b hb
    have hin : b = bid ∨ b = ob ∨ b ∈ dw.ownedList := by
      rcases hb with ⟨⟨hb, _⟩ | hb, _⟩ | hb
      · rcases hb with e | e
        · exact Or.inl e
        · exact Or.inr (Or.inl e)
      · obtain ⟨_, _, _, sb', soff', dw', _, hDSI', hmem'⟩ := hal b hb
        have est := hDSI.1.2.2.1.symm.trans hDSI'.1.2.2.1
        simp only [Option.some.injEq, Val.ptr.injEq, and_true] at est
        rw [gzw_dw_unique hDSI.1 hDSI'.1 est]; exact Or.inr (Or.inr hmem')
      · exact hb.elim
    refine ⟨(hmem1 b).mpr (Or.inr hin), fun hg => ?_⟩
    have hs := hexm b hg
    rcases hin with e | e | hd
    · exact (hob_m b hs).1 e
    · exact (hob_m b hs).2 e
    · have := hdwN b hd; rw [Option.isNone_iff_eq_none] at this; rw [this] at hs; cases hs
  have hPres : ∀ b, (m.blocks b).isSome = true → b ≠ gw.gzBid → b ≠ os.errnoBlk → m5'.blocks b = m.blocks b :=
    fun b hs hg he => E.2.2.2.2.1 b hs (fun ht => hg (hT _ ht)) id (NF b) he (fun _ => rfl)
  -- `gzFile_s` fields
  have hXE : ∀ fld, (fld = "have" ∨ fld = "pos") →
      readField? prog.tags m5' (.ptr gw.gzBid 0) "gzFile_s" fld = readField? prog.tags m (.ptr gw.gzBid 0) "gzFile_s" fld := by
    have h8 : sizeofTy prog.tags (.typedef "z_off64_t" (.int .i64)) = 8 := by
      rw [← sizeofTy_unqual]; show sizeofTy prog.tags (.int .i64) = 8; rw [sizeofTy_int]; rfl
    rintro fld (rfl | rfl)
    · refine readField?_eq_of_osLocalEffect_ranges E hgzb hne_err (NF _) (fun _ => rfl)
        (by rw [h.base.prog_tags_eq]; exact fieldLayout_gzFile_s_have) (by decide) (fun r0 hr0 _ => ?_)
      simp only [LA, List.cons_append, List.nil_append, List.mem_cons, List.not_mem_nil, or_false] at hr0
      rcases hr0 with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> (rw [sizeofTy_int]; dsimp only; decide)
    · refine readField?_eq_of_osLocalEffect_ranges E hgzb hne_err (NF _) (fun _ => rfl)
        (by rw [h.base.prog_tags_eq]; exact fieldLayout_gzFile_s_pos) (by decide) (fun r0 hr0 _ => ?_)
      simp only [LA, List.cons_append, List.nil_append, List.mem_cons, List.not_mem_nil, or_false] at hr0
      rcases hr0 with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> (rw [h8]; dsimp only; decide)
  have rI : ∀ fld fd, gzStateSchema.field? fld = some fd →
      (fd.off + fd.sz ≤ 8 ∨ (16 ≤ fd.off ∧ fd.off + fd.sz ≤ 40) ∨ (44 ≤ fd.off ∧ fd.off + fd.sz ≤ 48) ∨
        (64 ≤ fd.off ∧ fd.off + fd.sz ≤ 136)) → ∀ z,
      readIntField? prog.tags m (.ptr gw.gzBid 0) "gz_state" fld = some z →
      readIntField? prog.tags m5' (.ptr gw.gzBid 0) "gz_state" fld = some z := fun fld fd hf hc z hz => by
    unfold readIntField? at *; rw [hG fld fd hf hc]; exact hz
  have rN : ∀ fld fd, gzStateSchema.field? fld = some fd →
      (fd.off + fd.sz ≤ 8 ∨ (16 ≤ fd.off ∧ fd.off + fd.sz ≤ 40) ∨ (44 ≤ fd.off ∧ fd.off + fd.sz ≤ 48) ∨
        (64 ≤ fd.off ∧ fd.off + fd.sz ≤ 136)) → ∀ z,
      readNatField? prog.tags m (.ptr gw.gzBid 0) "gz_state" fld = some z →
      readNatField? prog.tags m5' (.ptr gw.gzBid 0) "gz_state" fld = some z := fun fld fd hf hc z hz => by
    unfold readNatField? at *; rw [hG fld fd hf hc]; exact hz
  have hmode5 : readIntField? prog.tags m5' (.ptr gw.gzBid 0) "gz_state" "mode" = some 31153 :=
    rI "mode" _ (by gz_schema_field_tac) (by decide) _ hmode
  have hwlt : want < 2 ^ 32 := by omega
  have hsz5N : readNatField? prog.tags m5' (.ptr gw.gzBid 0) "gz_state" "size" = some want := by
    unfold readNatField?; rw [hsz5]
    show some (BitVec.ofNat 32 want).toNat = some want
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hwlt]
  have hao5N : readNatField? prog.tags m5' (.ptr gw.gzBid 136) "z_stream_s" "avail_out" = some want := by
    unfold readNatField?; rw [hao5]
    show some (BitVec.ofNat 32 want).toNat = some want
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hwlt]
  have hstdw : dw.stBid ∈ dw.ownedList := by simp [DeflateWitness.ownedList]
  have hDSI5 : DeflateStateInv prog.tags gEnv m5' (.ptr gw.gzBid 136) dw :=
    DeflateStateInv.congr_blocks hdw5
      ⟨zT6 "state" _ (by gz_schema_field_tac) (by decide) (by decide),
       zT6 "zalloc" _ (by gz_schema_field_tac) (by decide) (by decide),
       zT6 "zfree" _ (by gz_schema_field_tac) (by decide) (by decide),
       zT6 "opaque" _ (by gz_schema_field_tac) (by decide) (by decide),
       zT6 "adler" _ (by gz_schema_field_tac) (by decide) (by decide)⟩ hDSI
  have hSAI5 : StreamAccumulatorsInit prog.tags m5' (.ptr gw.gzBid 136) := by
    rcases hSAI with ⟨⟨a, ha⟩, ⟨b', hb'⟩, ⟨c, hc⟩, ⟨d, hd⟩⟩
    refine ⟨⟨a, ?_⟩, ⟨b', ?_⟩, ⟨c, ?_⟩, ⟨d, ?_⟩⟩
    · unfold readNatField? at ha ⊢; rw [zT6 "total_in" _ (by gz_schema_field_tac) (by decide) (by decide)]; exact ha
    · unfold readNatField? at hb' ⊢; rw [zT6 "total_out" _ (by gz_schema_field_tac) (by decide) (by decide)]; exact hb'
    · unfold readNatField? at hc ⊢; rw [zT6 "adler" _ (by gz_schema_field_tac) (by decide) (by decide)]; exact hc
    · unfold readIntField? at hd ⊢; rw [zT6 "data_type" _ (by gz_schema_field_tac) (by decide) (by decide)]; exact hd
  have hpne : gw.pathBid ≠ gw.gzBid := fun heq => by
    dsimp only [GzWitness.ownedList] at hnd; exact (List.nodup_cons.mp hnd).1 (by simp [heq])
  have hpa : m5'.blocks gw.pathBid = m.blocks gw.pathBid := by
    obtain ⟨pb, hpb, _⟩ := hp_blk
    exact hPres _ (by simp [hpb]) hpne
      (fun e => (hfresh _ (by simp [GzWitness.ownedList])).2 (e.trans hlib.2.2.errnoBlkEq))
  obtain ⟨gzF, hgzF, ⟨hsF, haF, hpF, hkF, _⟩, _⟩ := E.2.2.2.2.2.1 gw.gzBid gzBlk hgzb hne_err
    (Or.inl ⟨(gw.gzBid, 48, 56), by simp [LA], rfl⟩) (NF _) (fun _ => rfl)
  have hsl6 : DeflateRestSlack prog.tags m6 dw := by
    rcases hpo.1.2 (.ptr gw.gzBid 136) 0 (by simp [gzwDeflArgs]) hrv with
      ⟨_, sb', soff', dw', _, _, _, hD', _, hsl⟩ | ⟨hne, _⟩
    · have est := hDSI.1.2.2.1.symm.trans hD'.1.2.2.1
      simp only [Option.some.injEq, Val.ptr.injEq, and_true] at est
      rw [gzw_dw_unique hDSI.1 hD'.1 est]; exact hsl
    · exact absurd (by decide) hne
  have hinv5 : GzStateInvBase true true true prog.tags gEnv m5' gw1 := by
    refine ⟨hnd1, ⟨gzF, hgzF, hkF.trans hgzk, hpF.trans hgzp, by rw [hsF]; exact hgzsz, by rw [haF]; exact hgzal⟩,
      ⟨plen, hp_blk.congr_blocks hpa, strlenAt_congr_block hpa hp_str,
        by rw [hG "path" _ (by gz_schema_field_tac) (by decide)]; exact hp_fld⟩, ?_,
      _, _, _, _, _, _, _, _, _, _, _, _, _,
      hmode5, rI "fd" _ (by gz_schema_field_tac) (by decide) _ f2, hsz5N,
      rN "want" _ (by gz_schema_field_tac) (by decide) _ f4, rI "direct" _ (by gz_schema_field_tac) (by decide) _ hdir,
      rI "again" _ (by gz_schema_field_tac) (by decide) _ f6, rI "past" _ (by gz_schema_field_tac) (by decide) _ f7,
      rI "level" _ (by gz_schema_field_tac) (by decide) _ f8, rI "strategy" _ (by gz_schema_field_tac) (by decide) _ f9,
      rI "skip" _ (by gz_schema_field_tac) (by decide) _ f10, rI "err" _ (by gz_schema_field_tac) (by decide) _ f11,
      by unfold readNatField? at f12 ⊢; rw [hXE "have" (Or.inl rfl)]; exact f12,
      by unfold readIntField? at f13 ⊢; rw [hXE "pos" (Or.inr rfl)]; exact f13,
      b1, b2, b3, b4, Or.inr rfl, b6, b7, b8, b9, b10, fun h7 => absurd h7 (by decide), ?_, fun h0 => absurd h0 (by omega),
      fun ⟨_, h7⟩ => absurd h7 (by decide), fun _ => ?_⟩
    · show match gw.msg? with
        | none => readField? prog.tags m5' (.ptr gw.gzBid 0) "gz_state" "msg" = some .null
        | some mb => ∃ mlen, HeapRwBlock m5' mb (mlen + 1) 1 ∧ m5'.strlenAt mb 0 = some mlen ∧
            readField? prog.tags m5' (.ptr gw.gzBid 0) "gz_state" "msg" = some (.ptr mb 0)
      cases hmg : gw.msg? with
      | none => rw [hmg] at hmsg; rw [hG "msg" _ (by gz_schema_field_tac) (by decide)]; exact hmsg
      | some mb =>
        rw [hmg] at hmsg
        obtain ⟨mlen, hm_blk, hm_str, hm_fld⟩ := hmsg
        have hmo : mb ∈ gw.ownedList := by simp [GzWitness.ownedList, hmg]
        have hmb_ng : mb ≠ gw.gzBid := fun heq => by
          dsimp only [GzWitness.ownedList] at hnd; rw [hmg, heq] at hnd
          simp only [Option.toList_some, List.cons_append] at hnd; exact (List.nodup_cons.mp hnd).1 (by simp)
        obtain ⟨mbk, hmbk, _⟩ := hm_blk
        have hmb : m5'.blocks mb = m.blocks mb := hPres _ (by simp [hmbk]) hmb_ng
          (fun e => (hfresh _ hmo).2 (e.trans hlib.2.2.errnoBlkEq))
        exact ⟨mlen, ⟨mbk, hmb.trans hmbk, by assumption⟩, strlenAt_congr_block hmb hm_str,
          by rw [hG "msg" _ (by gz_schema_field_tac) (by decide)]; exact hm_fld⟩
    · intro hm; obtain ⟨rst, hrst⟩ := hmw hm; exact ⟨rst, rI "reset" _ (by gz_schema_field_tac) (by decide) _ hrst⟩
    · refine ⟨hdir01 rfl, hxh0, bid, blk, rfl, hbid5, hbk, hbp, by rw [hbsz, hnin want f4]; exact Nat.le_refl _,
        by rw [hbal]; decide, hin5, fun _ => ⟨.null, 0, hni5, hav5, Or.inl ⟨rfl, Or.inl rfl⟩⟩,
        fun hd' => absurd hd' (by decide), fun _ => ?_⟩
      refine ⟨ob, dw, blko, 0, 0, want, rfl, rfl, hob5, hbko, hbpo, by rw [hbszo]; exact Nat.le_of_eq (hnw want f4).symm,
        by rw [hbalo]; decide, hout5, hDSI5,
        by rw [readField?_congr_block prog.tags (hdw5 _ hstdw)]; exact hgzh,
        ⟨2, by rw [readIntField?_congr_block prog.tags (hdw5 _ hstdw), hwrap, hwb] <;> decide, by decide⟩,
        hSAI5, by rw [hxnE]; rfl, by rw [hno5]; rfl, hao5N, Nat.le_refl 0, Nat.zero_add want,
        fun j hj => absurd hj (by omega), hsl6.congr_block (hdw5 _ hstdw)⟩
  -- frame facts
  have hnew0 : ∀ b, (m.blocks b).isNone = true → b ≠ os.errnoBlk →
      (m0.blocks b).isNone = true ∧ b ≠ os0.errnoBlk := by
    intro b hb he
    have he0 : b ≠ os0.errnoBlk := fun e => he (e.trans hlib.2.2.errnoBlkEq.symm)
    refine ⟨?_, he0⟩
    cases hm0 : m0.blocks b with
    | none => rfl
    | some _ =>
      have := hlib.2.2.roGlobals b (by simp [hm0]) he0
      rw [Option.isNone_iff_eq_none] at hb; rw [hb, hm0] at this; cases this
  have hobN : (m.blocks ob).isNone = true := by
    cases hm : m.blocks ob with
    | none => rfl
    | some _ => exact absurd rfl (hob_m ob (by rw [hm]; rfl)).2
  have hfresh1 : HeapBlocksFreshFromLib m0 os0 gw1.ownedList := fun b hb => by
    rcases (hmem1 b).mp hb with hb' | e | e | hb'
    · exact hfresh b hb'
    · rw [e]; exact hnew0 _ (by rw [hnone]; rfl) hbid_err
    · rw [e]; exact hnew0 _ hobN hob_err
    · exact hdwfresh b hb'
  have hnewN : ∀ b ∈ gw1.ownedList, b ∉ gw.ownedList → (m.blocks b).isNone = true := fun b hb hnb => by
    rcases (hmem1 b).mp hb with hb' | e | e | hb'
    · exact absurd hb' hnb
    · rw [e, hnone]; rfl
    · rw [e]; exact hobN
    · exact hdwN b hb'
  have hlib5 : LibGlobalsOk prog gEnv m0 os0 m5' os := OSLocalEffect.to_libGlobalsOk hlib E
    (fun b hm0 _ => ⟨fun ht => (by
        have hb := hT _ ht; subst hb
        have h1 := (hfresh _ hgz_own).1; rw [Option.isNone_iff_eq_none] at h1; rw [h1] at hm0; cases hm0),
      id, NF b, fun _ => rfl⟩) (fun _ => rfl)
  have hstr5 : OsStrerrorValid m0 m5' os (fun b => b ∈ gw1.ownedList) := fun b hb => by
    obtain ⟨h1, h2, h3, blk', hblk', hk, hpm⟩ := hstr b hb
    have hs : (m.blocks b).isSome = true := by rw [hblk']; rfl
    have hng : b ≠ gw.gzBid := fun e => h1 (e ▸ hgz_own)
    refine ⟨fun hb1 => ?_, h2, h3, blk', (hPres b hs hng h3).trans hblk', hk, hpm⟩
    rcases (hmem1 b).mp hb1 with hb1 | e | e | hb1
    · exact h1 hb1
    · exact (hob_m b hs).1 e
    · exact (hob_m b hs).2 e
    · have := hdwN b hb1; rw [Option.isNone_iff_eq_none] at this; rw [this] at hs; cases hs
  have hfp5 : FramePreserved m m5' (fun b =>
      b ∈ gw.ownedList ∨ b ∈ gw1.ownedList ∨ b = os.errnoBlk ∨ os.strerrorBlk = some b ∨ os.strerrorBlk = some b) :=
    OSLocalEffect.to_framePreserved E
      (fun b _ hna => ⟨fun ht => hna (Or.inl ((hT _ ht) ▸ hgz_own)), id, NF b,
        fun e => hna (Or.inr (Or.inr (Or.inl e))), fun _ => rfl⟩)
      (fun b _ hna hb => hna (Or.inr (Or.inl (hAl b hb).1)))
  have hspp5 : StackPostPreserved m m5' (fun _ => False) := E.to_stackPostPreserved_lib hlib rfl
    (fun b blk' hb hk => ⟨fun ht => (by
      have := hT _ ht; subst this; rw [hgzb] at hb; cases hb; rw [hgzk] at hk; cases hk), id⟩)
  have hnhl5 : NoHeapLeak m m5' (fun b => b ∈ gw1.ownedList) :=
    OSLocalEffect.to_noHeapLeak E (fun b hb => (hAl b hb).1)
  have Pstep : GzWriteStepPost prog gEnv m0 os0 m os gw m5' os gw1 :=
    ⟨hlib5, rfl, rfl, rfl, rfl, hinv5, hmode5, hfresh1, hnewN, hstr5, fun b hb => Or.inl hb, hfp5, hspp5, hnhl5,
      gzStrmMsgSafe_of_write hmode5⟩
  refine gzw_initPostC_mk hPRE ⟨gw, 0, gw1, rfl, rfl, Or.inl (by decide), Pstep, fun fld hf => ?_,
    by unfold readIntField?; rw [hXE "pos" (Or.inr rfl)], fun h1 => absurd h1 (by decide),
    fun _ => ⟨hav5, want, hsz5N, b3⟩⟩ ⟨Pstep, _, fun _ => False,
    (E.mono (fun _ _ h => h) (fun _ h => h) (fun _ h => h) hAl).congr_freed
      (fun b => ⟨fun h => (NF b h).elim, fun ⟨h1, h2⟩ => (h2 ((hmem1 b).mpr (Or.inl h1))).elim⟩), ?_⟩
    (gzw_rest_of_null hni5 hav5)
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl | rfl | rfl | rfl <;> exact hG _ _ (by gz_schema_field_tac) (by decide)
  · intro b hb
    rcases hb with ht | hf
    · exact Or.inl ((hT _ ht) ▸ hgz_own)
    · exact hf.elim

/-- **`gz_init`, closed, coherent post** (`FrozenGzInitPostC`), from the `deflateInit2_` spec parameter. -/
noncomputable def gzInitSpecCW {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState}
    (h : InitLibzAllProps prog gEnv m0 os0) (userExt : ExtHandler)
    (hInit2 : FrozenCallSpec prog zlibPointerConfig (zlibExt userExt) Zlib.Deflate.deflateTU_fn_deflateInit2_
      (DeflateInit2Pre prog gEnv m0 os0) (DeflateInit2PostW prog gEnv m0 os0)) :
    FrozenCallSpec prog zlibPointerConfig (zlibExt userExt) gzwriteTU_fn_gz_init
      (GzInitPre prog gEnv m0 os0) (FrozenGzInitPostC prog gEnv m0 os0) :=
  gzInitSpecD h userExt hInit2 (gzInitDeflOk_holds h userExt hInit2)

/-- **`gz_init`, closed**: the frozen `gz_init` spec from the `deflateInit2_` spec parameter alone. -/
noncomputable def gzInitSpec {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState}
    (h : InitLibzAllProps prog gEnv m0 os0) (userExt : ExtHandler)
    (hInit2 : FrozenCallSpec prog zlibPointerConfig (zlibExt userExt) Zlib.Deflate.deflateTU_fn_deflateInit2_
      (DeflateInit2Pre prog gEnv m0 os0) (DeflateInit2PostW prog gEnv m0 os0)) :
    FrozenCallSpec prog zlibPointerConfig (zlibExt userExt) gzwriteTU_fn_gz_init
      (GzInitPre prog gEnv m0 os0) (FrozenGzInitPost prog gEnv m0 os0) :=
  (gzInitSpecCW h userExt hInit2).weakenPost (fun _ _ _ _ _ _ _ hpo => hpo.1)
    (fun _ h1 h2 h3 h4 h5 hp hpo => frozenGzInitPost_stack ⟨h1, h2, h3, h4, h5⟩ hp hpo)
    (fun _ h1 h2 h3 h4 h5 hp hpo => frozenGzInitPost_drop ⟨h1, h2, h3, h4, h5⟩
      (frozenGzInitPost_stack ⟨h1, h2, h3, h4, h5⟩ hp hpo).2.1 hp hpo)

/-- The local strengthening `DeflateInit2PostW` is implied by the (re-frozen) `FrozenDeflateInit2Post`. -/
theorem gzw_deflInit2PostW_eq {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState} :
    DeflateInit2PostW prog gEnv m0 os0 = FrozenDeflateInit2Post prog gEnv m0 os0 := by
  funext m os args ret m' os'
  apply propext
  refine ⟨fun h => h.1, fun h => ⟨h, fun sb soff r hh hr hne => ?_⟩⟩
  rcases h.2 _ r hh hr with ⟨h0, _⟩ | ⟨_, _, hP⟩
  · exact absurd h0 hne
  · obtain ⟨_, hf, hs⟩ := hP sb soff rfl
    exact ⟨hf, hs⟩

/-- **`gz_init`, closed against the frozen `deflateInit2_` spec.** -/
noncomputable def gzInitSpecF {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState}
    (h : InitLibzAllProps prog gEnv m0 os0) (userExt : ExtHandler)
    (hInit2 : FrozenCallSpec prog zlibPointerConfig (zlibExt userExt) Zlib.Deflate.deflateTU_fn_deflateInit2_
      (DeflateInit2Pre prog gEnv m0 os0) (FrozenDeflateInit2Post prog gEnv m0 os0)) :
    FrozenCallSpec prog zlibPointerConfig (zlibExt userExt) gzwriteTU_fn_gz_init
      (GzInitPre prog gEnv m0 os0) (FrozenGzInitPost prog gEnv m0 os0) :=
  gzInitSpec h userExt { hInit2 with post_eq := hInit2.post_eq.trans gzw_deflInit2PostW_eq.symm }

/-- **`gz_init`, closed, coherent post**, against the frozen `deflateInit2_` spec. -/
noncomputable def gzInitSpecC {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState}
    (h : InitLibzAllProps prog gEnv m0 os0) (userExt : ExtHandler)
    (hInit2 : FrozenCallSpec prog zlibPointerConfig (zlibExt userExt) Zlib.Deflate.deflateTU_fn_deflateInit2_
      (DeflateInit2Pre prog gEnv m0 os0) (FrozenDeflateInit2Post prog gEnv m0 os0)) :
    FrozenCallSpec prog zlibPointerConfig (zlibExt userExt) gzwriteTU_fn_gz_init
      (GzInitPre prog gEnv m0 os0) (FrozenGzInitPostC prog gEnv m0 os0) :=
  gzInitSpecCW h userExt { hInit2 with post_eq := hInit2.post_eq.trans gzw_deflInit2PostW_eq.symm }

end Zlib.Proof
