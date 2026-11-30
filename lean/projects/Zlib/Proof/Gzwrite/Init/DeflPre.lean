import Zlib.Proof.Gzwrite.Init.DeflFail

/-! # `gz_init`: the `deflateInit2_` precondition at the call (`Zlib.Proof.GzwriteInitDeflPre`) -/

namespace Zlib.Proof
open C99 C99.Sem C99.Proof C99.Proof.VCGen Zlib.Spec Zlib.Gzwrite Zlib.Proof.GzlibCore
set_option maxRecDepth 200000

theorem gzInitDefl_pre {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState} (h : InitLibzAllProps prog gEnv m0 os0)
    {m : Mem} {os : OSState} {gz : BlockId} {m'' : Mem} {os' : OSState}
    (hok : GzInitInOk prog gEnv m0 os0 m os gz m'' os')
    {n : BitVec 64} {ob : BlockId} {m3 : Mem} {os3 : OSState} {m4 : Mem}
    (hpo3 : MallocPost m'' os' [.int .u64 n] (.ptr ob 0) m3 os3)
    (hw4 : Sem.writeVal m3 gz gzwOffOut (CTy.int IntKind.u8).ptr (.ptr ob 0) = some m4)
    {m1 m2 m5 : Mem} (hm1 : MemMutRange m4 m1 gz 200 208) (hm2 : MemMutRange m1 m2 gz 208 216)
    (hm5 : MemMutRange m2 m5 gz 216 224)
    (hza : readField? prog.tags m5 (.ptr gz 136) "z_stream_s" "zalloc" = some .null)
    (hzf : readField? prog.tags m5 (.ptr gz 136) "z_stream_s" "zfree" = some .null)
    (vb : BlockId) (hle : m5.nextBlock ≤ vb) (base : UInt64) (lv st : BitVec 32) :
    DeflateInit2Pre prog gEnv m0 os0 (gzwVerMem m5 vb hle base) os3 (gzwDeflArgs prog gz vb lv st) ∧
    ∀ rv m6 os6, DeflateInit2PostW prog gEnv m0 os0 (gzwVerMem m5 vb hle base) os3 (gzwDeflArgs prog gz vb lv st)
        rv m6 os6 →
      ∃ (vals : FieldVals) (ib : BlockId), StructAt prog.tags m6 gz 0 gzStateSchema true vals ∧
        vals "in" = some (.ptr ib 0) ∧ vals "out" = some (.ptr ob 0) := by
  obtain ⟨gw0, n0, bid, m', hgz0, hp, hpo0, _, hw0⟩ := hok
  obtain ⟨gw, hargs, hstep, hsize0⟩ := hp
  have hg : gw.gzBid = gz := by
    simp only [List.cons.injEq, Val.ptr.injEq, and_true] at hargs; exact hargs.symm
  subst hg
  obtain ⟨hlib, hinv, hmode, hfresh, hstr, _⟩ := hstep
  obtain ⟨hos, hlei, hres⟩ := hpo0
  subst os'
  rcases hres with ⟨hnull, _⟩ | ⟨_, bid', blk, _, hrv, _, hge, hlt2, hnone, hsome, _, _, hbp, hbk, _, hoth⟩
  · cases hnull
  injection hrv with hrv1 _; subst hrv1
  obtain ⟨hos3, hle3, hres3⟩ := hpo3
  subst os3
  rcases hres3 with ⟨hnull, _⟩ | ⟨_, ob', blko, _, hrvo, _, hgeo, hlto, hnoneo, hsomeo, _, _, hbpo, hbko, _, hotho⟩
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
  have hfields : ∀ rv m6 os6, DeflateInit2PostW prog gEnv m0 os0 (gzwVerMem m5 vb hle base) os
      (gzwDeflArgs prog gw.gzBid vb lv st) rv m6 os6 →
      ∃ (vals : FieldVals) (ib : BlockId), StructAt prog.tags m6 gw.gzBid 0 gzStateSchema true vals ∧
        vals "in" = some (.ptr ib 0) ∧ vals "out" = some (.ptr ob 0) := by
    intro rv m6 os6 hpo
    obtain ⟨⟨_, _, strm', lv', me, wb, ml, st', ss, vp, r', hargs', _, _, hcase⟩, _⟩ := hpo.1.1
    have hs' : strm' = .ptr gw.gzBid 136 := by
      simp only [gzwDeflArgs, List.cons.injEq] at hargs'; exact hargs'.1.symm
    have hpor : PreservesOutsideRange (gzwVerMem m5 vb hle base) m6 gw.gzBid 136 112 := by
      rcases hcase with ⟨_, sb, soff, dw, hsp, _, _, _, _, _, _, _, _, _, hpor, _⟩ | ⟨_, hpor, _⟩
      · rw [hs'] at hsp; injection hsp with e1 e2; subst e1 e2; exact hpor
      · exact hpor _ _ hs'
    obtain ⟨blkv, hbv, hrwv, hinv', halv⟩ := hsatV.cell
    obtain ⟨blk6, hb6, hs6, ha6, hp6, _, hba6⟩ := hpor.1 blkv hbv
    have hrf : ∀ fld fd, gzStateSchema.field? fld = some fd → fd.off + fd.sz ≤ 136 →
        readField? prog.tags m6 (.ptr gw.gzBid 0) "gz_state" fld =
          readField? prog.tags (gzwVerMem m5 vb hle base) (.ptr gw.gzBid 0) "gz_state" fld := by
      intro fld fd hf hle'
      obtain ⟨hmem, hnm⟩ := StructSchema.field?_mem hf
      have hfl : C99.fieldLayout? prog.tags (.structTy "gz_state") fld = some (fd.off, fd.ty) := by
        rw [← hnm]; exact hok_g.fieldLayoutSome fd hmem
      have hsz := (hok_g.fieldSizesAligns fd hmem).1
      have h136 : ((136 : Int64)).toInt = 136 := by decide
      have hfo : fd.off < 248 := by omega
      exact hpor.readField?_outside prog.tags hbv hfl (by simp) (by simp; omega) (Or.inl (by rw [h136, hsz]; simp; omega))
    have hS0 : StructAt prog.tags m6 gw.gzBid 0 gzStateSchema true FieldVals.empty :=
      ⟨hsatV.layoutOK, ⟨blk6, hb6, fun h' => by rw [hp6]; exact hrwv h', by
        unfold Mem.inBounds at hinv' ⊢; rw [hs6]; exact hinv', by unfold Mem.isAligned at halv ⊢; rw [hba6]; exact halv⟩,
        fun _ _ _ hv => by cases hv⟩
    have hin6 : readField? prog.tags m6 (.ptr gw.gzBid 0) "gz_state" "in" = some (.ptr bid 0) := by
      rw [hrf "in" _ (by gz_schema_field_tac) (by decide)]
      exact structAt_readField?_eq_i hsatV rfl (by gz_schema_field_tac) (by vc_field_vals_tac)
    have hout6 : readField? prog.tags m6 (.ptr gw.gzBid 0) "gz_state" "out" = some (.ptr ob 0) := by
      rw [hrf "out" _ (by gz_schema_field_tac) (by decide)]
      exact structAt_readField?_eq_i hsatV rfl (by gz_schema_field_tac) (by vc_field_vals_tac)
    exact ⟨_, bid, (hS0.withField (by gz_schema_field_tac : gzStateSchema.field? "in" = some _)
      (readVal_of_readField?_schema hok_g rfl (by gz_schema_field_tac) hin6)).withField
      (by gz_schema_field_tac : gzStateSchema.field? "out" = some _)
      (readVal_of_readField?_schema hok_g rfl (by gz_schema_field_tac) hout6), by vc_field_vals_tac,
      by vc_field_vals_tac⟩
  refine ⟨⟨hlibv, _, lv, _, _, _, st, _, _, rfl,
    Or.inr ⟨vb, 0, _, rfl, strlenAt_allocAt_strLit hle base "1.4.0.1-motley" (by decide) (by decide)⟩,
    Or.inr ⟨gw.gzBid, 136, rfl, ⟨gw.gzBid, 136, cblk, rfl, hcb, hcrw rfl, by have := hok_z.sizeEq; erw [this]; exact hcin,
      by have := hok_z.alignEq; erw [this]; exact hcal⟩, (hfresh _ hgz_own).1, (hfresh _ hgz_own).2,
      ⟨.null, by rw [readField?_congr_block prog.tags hgzv]; exact hza, Or.inl rfl⟩,
      ⟨.null, by rw [readField?_congr_block prog.tags hgzv]; exact hzf, Or.inl rfl⟩⟩⟩, hfields⟩

end Zlib.Proof
