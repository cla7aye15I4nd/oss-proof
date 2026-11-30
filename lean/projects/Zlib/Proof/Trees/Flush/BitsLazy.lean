import Zlib.Proof.Deflate.InvLazyLemmas
import Zlib.Proof.Deflate.InvLazyRestore

/-!
# Relaxed contract for `_tr_flush_bits` (`Zlib.Proof.TreesFlushBitsLazy`)

`trFlushBitsSpecLazyC`: copy of `TreesCore.trFlushBitsSpec'` over `DeflateStateInvLazy`;
`trFlushBitsSpecLazy`: the relaxed contract `TrFlushBitsPreLazy` / `TrFlushBitsPostLazy`, which also
yields `FrozenTrFlushBitsPost` under `TrFlushBitsPre` (`FrozenCallSpec.dominate`).
-/

namespace Zlib.Proof

open C99 C99.Sem C99.Proof C99.Proof.VCGen Zlib.Spec

namespace TreesCore

open Zlib.Trees Zlib.Proof.Math.Trees

set_option maxRecDepth 4096


private def trFlushBitsAnnLz : AnnStmt :=
  annotateCStmt {} treesTU_fn__tr_flush_bits.body

private theorem trFlushBitsAnnLz_erase :
    trFlushBitsAnnLz.erase = treesTU_fn__tr_flush_bits.body :=
  erase_annotateCStmt {} treesTU_fn__tr_flush_bits.body

theorem trFlushBits_vcFnLazy {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState}
    (h : InitLibzAllProps prog gEnv m0 os0) (userExt : ExtHandler) :
    let fbf := biFlushSpec h userExt
    vcFn prog zlibPointerConfig
      (Zlib.Proof.SpecEnv.insert (SpecEnv.empty prog zlibPointerConfig (zlibExt userExt)) fbf.spec)
      treesTU_fn__tr_flush_bits trFlushBitsAnnLz
      (TrFlushBitsPreLazy prog gEnv m0 os0) (TrFlushBitsPostLazyC prog gEnv m0 os0) := by
  intro fbf
  have hctr : (Zlib.Proof.SpecEnv.insert (SpecEnv.empty prog zlibPointerConfig (zlibExt userExt)) fbf.spec).toContracts
      "bi_flush" = some fbf.spec.toCallContract := by
    rw [SpecEnv.toContracts_apply, ← show fbf.spec.sym = "bi_flush" from fbf.sym_eq,
      Zlib.Proof.SpecEnv.insert_self]; rfl
  rw [vcFn_void rfl rfl]
  rintro m os _ _ _ ⟨hlib, sPtr, strmPtr, sb, soff, dw, bv, pend, pbsz, rfl, rfl, rfl,
    hinv, hrest, hsb, hbv, hpend, hpbsz, hpo8, hsn8, h16, h8⟩
  obtain ⟨biBuf, pblk, hne, hstAt, hpb_rv, hpend_rv, hbb_rv, hbv_rv, hpblk, hprw, hpsz, hple, hbv16, _⟩ :=
    deflateCoreLazy_bitStream_setup h hinv hpend hbv hpbsz
  dsimp only [treesTU_fn__tr_flush_bits, trFlushBitsAnnLz, annotateCStmt, annotateCStmtAux,
    annotateCStmtListAux, List.zip, List.zipWith, List.reverse, List.reverseAux, List.map]
  vc_zlib_env h
  rw [vcStmt_eq_vcStmtGen, vcStmtGen_block_cons_mk, vcStmtListGen_singleton_mk,
    vcStmtGen_expr_mk, vcExprDiscard_call_mk, vcExprR_call_mk]
  refine vcExprR_var_fnProto h.base rfl rfl (by decide) (by decide) h.prog_fnProtos_bi_flush ?_
  dsimp only [CTy.unqual]; rw [hctr]; dsimp only [CallSpec.toCallContract]
  refine ⟨fbf.sym_eq.symm, fbf.retTy_eq.symm, by rw [fbf.paramTys_eq], fbf.variadic_eq.symm, ?_⟩
  rw [vcCallArgs_cons_mk, vcExprR_var_mk]
  simp only [RegEnv.lookup, beq_self_eq_true, ↓reduceIte]; rw [vcVarCont_some]
  refine ⟨by decide, List.not_mem_nil, Val.noConfusion, ?_⟩
  rw [vcCallArgs_nil_mk]
  dsimp only [List.nil_append, CTy.decay]
  have hco : Sem.coerceCallArgs m fbf.spec.paramTys fbf.spec.variadic
      [(.ptr dw.stBid 0, .ptr (.typedef "deflate_state" (.structTy "internal_state")))] = some [.ptr dw.stBid 0] := by
    rw [fbf.paramTys_eq, fbf.variadic_eq]
    exact coerceCallArgs_singleton_scalar (Or.inr ⟨dw.stBid, 0, rfl⟩)
  rw [hco]; dsimp only; rw [fbf.pre_eq]
  refine ⟨⟨dw.stBid, dw.pbufBid, pbsz, pend, biBuf, bv, rfl, hne, hstAt, hpb_rv, hpend_rv, hbb_rv, hbv_rv,
    ⟨pblk, hpblk, hprw, hpsz⟩, hple, hbv16, h16, h8⟩, ?_⟩
  intro rv m' os' hpost
  rw [fbf.post_eq] at hpost
  rcases hpost with ⟨rfl, hos', stBid', pbufBid', pbsz', pend', biBuf', bv', biBuf2, harg,
    hpend_rv', hbb_rv', hbv_rv', _, h8_bb, sh⟩
  rcases hos'.symm with rfl
  injection harg with hp; injection hp with hsb_eq _; rcases hsb_eq with rfl
  have hpend_eq : pend' = pend := by
    have heq := hpend_rv'.symm.trans hpend_rv; injection heq with hv; injection hv with _ hbv_eq
    have h1 := congrArg BitVec.toNat hbv_eq
    have hlt1 : pend' < 2 ^ 64 := by have := sh.pendLe; have := sh.pbszLt; omega
    have hlt2 : pend < 2 ^ 64 := by have := sh.pbszLt; omega
    simp only [IntKind.bits, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hlt1, Nat.mod_eq_of_lt hlt2] at h1
    exact h1
  rcases hpend_eq.symm with rfl
  have hbv_eq : bv' = bv := by
    have heq := hbv_rv'.symm.trans hbv_rv; injection heq with hv; injection hv with _ hbv_eq
    have h1 := congrArg BitVec.toInt hbv_eq
    simp only [IntKind.bits, BitVec.toInt_ofInt] at h1
    rw [Int.bmod_eq_of_le (by omega) (by omega), Int.bmod_eq_of_le (by omega) (by omega)] at h1
    omega
  rcases hbv_eq.symm with rfl
  have hbb_eq : biBuf' = biBuf := by
    have heq := hbb_rv'.symm.trans hbb_rv; cases heq; rfl
  rcases hbb_eq.symm with rfl
  have hpbuf_eq : pbufBid' = dw.pbufBid := by
    obtain ⟨s0, hs0b⟩ := hstAt.blk_some
    have hpb' := sh.sAt.readField fd_pending_buf (by vc_field_vals_tac)
    have hpb_init : Sem.readVal prog.tags m dw.stBid 16 (.ptr (.typedef "Bytef" (.typedef "Byte" (.int .u8)))) =
        some (.ptr pbufBid' 0) := by
      have := sh.readVal_st_unchanged_range hs0b (off := 16) (ty := .ptr (.typedef "Bytef" (.typedef "Byte" (.int .u8))))
        (fun i hi => outsideStFields_of_bitStream
          (fun w hw => by simp only [List.mem_cons, List.not_mem_nil, or_false] at hw ⊢; rcases hw with rfl | rfl | rfl <;> simp)
          (by rw [show (16 : Int64).toInt = 16 from rfl]; rw [sizeofTy_ptr] at hi; omega)
          (by rw [show (16 : Int64).toInt = 16 from rfl]; rw [sizeofTy_ptr] at hi; omega))
      rw [← this]; simpa using hpb'
    have heq := hpb_init.symm.trans hpb_rv; injection heq with hptr; exact (Val.ptr.inj hptr).1
  rcases hpbuf_eq.symm with rfl
  have hpbsz_lt : pbsz < 2 ^ 63 := by
    rcases hinv.2.2.2.2.2.2.2.2.2.2.2.2.2.1 with ⟨litBuf, pbufSize, _, _, _, _, _, _, _, _, _, _, _,
      _, hpbs0, _, _, _, _, _, _, _, _, _, _, _, _, _, hl32k, hpbs_eq, _⟩
    have : pbufSize = pbsz := Option.some.inj (hpbs0.symm.trans hpbsz); omega
  let bv' : Nat := if bv = 16 then 0 else if 8 ≤ bv then bv - 8 else bv
  let delta : Nat := if bv = 16 then 2 else if 8 ≤ bv then 1 else 0
  have hple' : pend + delta ≤ pbsz := by
    dsimp only [delta]
    by_cases h16c : bv = 16
    · simp only [h16c, ↓reduceIte]; exact h16 (by omega)
    · simp only [h16c, ↓reduceIte]
      by_cases h8c : 8 ≤ bv
      · simp only [h8c, ↓reduceIte]; exact h8 h8c
      · simp only [h8c, ↓reduceIte]; omega
  have sh' : BitStreamHeap prog.tags m os m' os dw.stBid dw.pbufBid pbsz pend (pend + delta)
      biBuf2 bv' ["bi_buf", "bi_valid", "pending"] :=
    sh.with_pbsz hpblk hple' hpsz hpbsz_lt
  have hbv'_lt8 : bv' < 8 := by
    dsimp only [bv']
    by_cases h16c : bv = 16
    · simp only [h16c, ↓reduceIte]; decide
    · simp only [h16c, ↓reduceIte]
      by_cases h8c : 8 ≤ bv
      · simp only [h8c, ↓reduceIte]; omega
      · simp only [h8c, ↓reduceIte]; omega
  have h8_of_lt : pend < pend + delta → 8 ≤ bv := by
    intro hlt; dsimp only [delta] at hlt
    by_cases h16c : bv = 16
    · omega
    · simp only [h16c, ↓reduceIte] at hlt
      by_cases h8c : 8 ≤ bv
      · exact h8c
      · simp only [h8c, ↓reduceIte] at hlt; omega
  have hinv' := sh'.to_deflateStateInvLazy h hinv hrest hsb
    (fun w hw => by simp at hw ⊢; rcases hw with rfl | rfl | rfl <;> simp)
    hpbsz hpend (fun hlt => hpo8 (h8_of_lt hlt)) (fun hlt => Or.inl (hsn8 (h8_of_lt hlt)))
    hbv'_lt8 (fun hc => by simp at hc)
  have hlib' := sh'.libGlobalsOk hlib
  have hcomp := internalStateSchemaComplete_of_init h
  obtain ⟨sblk0, hsblk0, hsk0, _, _, _⟩ := hinv.2.1
  have hpb_heap : ∃ pb, m.blocks dw.pbufBid = some pb ∧ pb.kind = .heap := by
    obtain ⟨pb, hpb, hpk, _⟩ := hinv.owned_heap dw.pbufBid (by simp [DeflateWitness.ownedList])
    exact ⟨pb, hpb, hpk⟩
  have hpend'_rd : readNatField? prog.tags m' (.ptr dw.stBid 0) "internal_state" "pending" =
      some (pend + delta) := by
    unfold readNatField?
    rw [sh'.sAt.readField?_eq rfl fd_pending (by vc_field_vals_tac)]
    simp [IntKind.signed, IntKind.bits, Nat.mod_eq_of_lt (by omega : pend + delta < 2 ^ 64)]
  have hbv'_rd : readNatField? prog.tags m' (.ptr dw.stBid 0) "internal_state" "bi_valid" = some bv' := by
    unfold readNatField?
    rw [sh'.sAt.readField?_eq rfl fd_bi_valid (by vc_field_vals_tac)]
    simp only [bind, Option.bind, IntKind.signed, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
    have hti : (BitVec.ofInt IntKind.i32.bits (bv' : Int)).toInt = (bv' : Int) := by
      simp only [IntKind.bits, BitVec.toInt_ofInt]; exact Int.bmod_eq_of_le (by omega) (by omega)
    rw [hti, ite_eq_left (by omega)]; rfl
  have hbb_unch : bv < 8 →
      readField? prog.tags m' (.ptr dw.stBid 0) "internal_state" "bi_buf" =
        readField? prog.tags m (.ptr dw.stBid 0) "internal_state" "bi_buf" := by
    intro hlt8
    rw [sh'.sAt.readField?_eq rfl fd_bi_buf (by vc_field_vals_tac), h8_bb hlt8]
    have hfl := (internalStateLayoutOK_of_init h).fieldLayoutSome _ (StructSchema.field?_mem fd_bi_buf).1
    dsimp only [internalStateSchema] at hfl
    unfold readField?; simp only [hfl, bind, Option.bind]
    exact (by simpa [bv_toInt_zero] using hbb_rv : _ = some (Val.int .u16 biBuf)).symm
  have hun : ∀ fld, fld ∉ (["bi_buf", "bi_valid", "pending"] : List String) →
      readField? prog.tags m' (.ptr dw.stBid 0) "internal_state" fld =
        readField? prog.tags m (.ptr dw.stBid 0) "internal_state" fld :=
    fun fld hnf => sh'.readField?_unchanged hcomp hsblk0 hnf
  have hsub : ∀ b, (b = dw.stBid ∨ (pend < pend + delta ∧ b = dw.pbufBid)) →
      (b = dw.stBid ∨ (8 ≤ bv ∧ b = dw.pbufBid)) := by
    rintro b (rfl | ⟨hlt, rfl⟩)
    · exact Or.inl rfl
    · exact Or.inr ⟨h8_of_lt hlt, rfl⟩
  dsimp only [SymState.exitBlock, SymState.exitFn]
  simp only [Nat.sub_self, List.drop_zero, List.take_zero, List.map_nil, freeStack_nil]
  exact ⟨⟨rfl, rfl, hlib', .ptr dw.stBid 0, .ptr sb soff, dw, pend, pend + delta, bv, bv',
      rfl, rfl, hinv, hinv', hpend, hpend'_rd, hbv, hbv'_rd, rfl, rfl, hbb_unch, hun,
      sh'.framePreserved hsub, sh'.stackPostPreserved ⟨sblk0, hsblk0, hsk0⟩ hpb_heap, sh'.noHeapLeak⟩,
    dw, bv, rfl, hbv, sh'.eff_blocks.mono (fun _ _ h => h) (fun _ h => h) hsub (fun _ h => h)⟩

noncomputable def trFlushBitsSpecLazyC {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState}
    (h : InitLibzAllProps prog gEnv m0 os0) (userExt : ExtHandler) :
    FrozenCallSpec prog zlibPointerConfig (zlibExt userExt)
      treesTU_fn__tr_flush_bits (TrFlushBitsPreLazy prog gEnv m0 os0) (TrFlushBitsPostLazyC prog gEnv m0 os0) := by
  let fbf := biFlushSpec h userExt
  refine FrozenCallSpec.of_vcFn_localEffect
    (Zlib.Proof.SpecEnv.insert (SpecEnv.empty prog zlibPointerConfig (zlibExt userExt)) fbf.spec)
    treesTU_fn__tr_flush_bits trFlushBitsAnnLz
    (TrFlushBitsPreLazy prog gEnv m0 os0) (TrFlushBitsPostLazyC prog gEnv m0 os0)
    h.prog_fns__tr_flush_bits trFlushBitsAnnLz_erase
    (fun p hp => by simp [treesTU_fn__tr_flush_bits] at hp; subst hp; rfl)
    (Or.inr ⟨rfl, fun _ _ _ _ _ _ hp => hp.1.1⟩)
    ?heff ?hext ?hpre ?hdrop (trFlushBits_vcFnLazy h userExt)
  case heff =>
    rintro m_clean m m' os os' args rv bs hslot _
      ⟨⟨_, _, _, _, _, dw, _, _, bv, _, _, _, hinv_m, _, _, _, _, _, _, _, _, _, hfp, _, _⟩,
       _, _, _, _, heff⟩
    have hst_not : dw.stBid ∉ bs :=
      not_mem_bs_of_heapLz hslot (let ⟨b0, hb0, hk0, _⟩ := hinv_m.2.1; ⟨b0, hb0, hk0⟩)
    have hpb_not : dw.pbufBid ∉ bs :=
      not_mem_bs_of_heapLz hslot (let ⟨b0, hb0, hk0, _⟩ := hinv_m.owned_heap dw.pbufBid (by simp [DeflateWitness.ownedList]); ⟨b0, hb0, hk0⟩)
    refine ⟨[], fun b => b = dw.stBid ∨ (8 ≤ bv ∧ b = dw.pbufBid), fun _ => False, fun _ => False,
      localEffect_tighten_of_framePreserved heff hfp,
      fun x hx => ⟨fun ht => touchesBlock_nil x ht, ?_⟩⟩
    rintro (rfl | ⟨_, rfl⟩)
    · exact hst_not hx
    · exact hpb_not hx
  case hext =>
    rintro m0' m1 m2 os0' os' args rv hnb hblks
      ⟨⟨hrv, hos, hlib', sPtr, strmPtr, dw, pend, pend', bv, bv', harg, hsp, hinv0, hinv1,
        hp0, hp1, hbv0, hbv1, hbv_eq, hp_eq, hbb_un, hun, hfp, hspost, hnhl⟩,
       dw2, bv2, harg2, hbv2, heff⟩
    rcases hsp with rfl
    obtain ⟨sb, soff, rfl⟩ : ∃ sb soff, strmPtr = .ptr sb soff := by
      cases strmPtr with
      | ptr sb soff => exact ⟨sb, soff, rfl⟩
      | _ => have := hinv1.1.2.2.1; simp [readField?] at this
    refine ⟨⟨hrv, hos, LibGlobalsOk.congr_blocks hblks hlib', .ptr dw.stBid 0, .ptr sb soff, dw,
        pend, pend', bv, bv', harg, rfl, hinv0, deflateStateInvLazy_congr_all hblks hinv1,
        hp0, (readNatField?_congr_block prog.tags (hblks dw.stBid)).trans hp1,
        hbv0, (readNatField?_congr_block prog.tags (hblks dw.stBid)).trans hbv1,
        hbv_eq, hp_eq,
        fun hlt => (readField?_congr_block prog.tags (hblks dw.stBid)).trans (hbb_un hlt),
        fun fld hnf => (readField?_congr_block prog.tags (hblks dw.stBid)).trans (hun fld hnf),
        FramePreserved.congr_blocks_right hblks hfp, StackPostPreserved.congr_blocks_right hnb hblks hspost,
        NoHeapLeak.congr_blocks_right hblks hnhl⟩,
      dw2, bv2, harg2, hbv2, localEffect_of_mem_ext heff hnb hblks⟩
  case hpre =>
    rintro m_clean m os args bs hslot
      ⟨hlib, sPtr, strmPtr, sb, soff, dw, bv, pend, pbsz, rfl, rfl, rfl, hinv, hrest, hsb,
        hbv, hpend, hpbsz, hpo8, hsn8, h16, h8⟩
    have hst_eq := hslot.agree dw.stBid (hslot.not_mem_of_some hinv.2.1.choose_spec.1)
    have hhd_eq := hslot.agree dw.headBid
      (hslot.not_mem_of_some (hinv.owned_heap dw.headBid (by simp [DeflateWitness.ownedList])).choose_spec.1)
    have hprv_eq := hslot.agree dw.prevBid
      (hslot.not_mem_of_some (hinv.owned_heap dw.prevBid (by simp [DeflateWitness.ownedList])).choose_spec.1)
    exact ⟨hslot.libGlobalsOk hlib, .ptr dw.stBid 0, .ptr sb soff, sb, soff, dw, bv, pend, pbsz,
      rfl, rfl, rfl, stackSlotExt_deflateStateInvCoreLazy h hslot hinv,
      hrest.congr_blocks hst_eq hhd_eq hprv_eq, hsb,
      (readNatField?_congr_block prog.tags hst_eq).trans hbv,
      (readNatField?_congr_block prog.tags hst_eq).trans hpend,
      (readNatField?_congr_block prog.tags hst_eq).trans hpbsz,
      fun h8' => (readField?_congr_block prog.tags hst_eq).trans (hpo8 h8'),
      fun h8' => (readNatField?_congr_block prog.tags hst_eq).trans (hsn8 h8'), h16, h8⟩
  case hdrop =>
    rintro m_clean m m_after os os' args rv bs hslot hstk
      ⟨hlib_c, _, _, sb_c, soff_c, dw_c, _, _, _, harg_c, rfl, rfl, hinv_c, _⟩
      ⟨⟨hrv, hos, hlib_a, sPtr, strmPtr, dw, pend, pend', bv, bv', harg, hsp, hinv_m, hinv_a,
        hp_m, hp_a, hbv_m, hbv_a, hbv_eq, hp_eq, hbb_un, hun, hfp, hspost, hnhl⟩,
       _, _, _, _, heff⟩
    rcases hsp with rfl
    have hst_not : dw.stBid ∉ bs :=
      not_mem_bs_of_heapLz hslot (let ⟨b0, hb0, hk0, _⟩ := hinv_m.2.1; ⟨b0, hb0, hk0⟩)
    have hst_c : m.blocks dw.stBid = m_clean.blocks dw.stBid := hslot.agree dw.stBid hst_not
    have hst_d : (dropBlks m_after bs).blocks dw.stBid = m_after.blocks dw.stBid :=
      dropBlks_blocks_not_mem m_after bs hst_not
    obtain ⟨sb, soff, rfl⟩ : ∃ sb soff, strmPtr = .ptr sb soff := by
      cases strmPtr with
      | ptr sb soff => exact ⟨sb, soff, rfl⟩
      | _ => have := hinv_m.2.2.1; simp [readField?] at this
    have hsb_not : sb ∉ bs := by
      have hst_eq_c : dw.stBid = dw_c.stBid := by
        rw [harg_c] at harg; injection harg with hp; exact ((Val.ptr.inj hp).1).symm
      have hstrm_eq : (.ptr sb soff : Val) = .ptr sb_c soff_c := by
        have h1 := hinv_m.2.2.2.2.2.2.2.1
        rw [hst_eq_c, readField?_congr_block prog.tags (hslot.agree dw_c.stBid (hslot.not_mem_of_some hinv_c.2.1.choose_spec.1))] at h1
        exact Option.some.inj (h1.symm.trans hinv_c.2.2.2.2.2.2.2.1)
      injection hstrm_eq with hsb_eq _; subst hsb_eq
      exact hslot.not_mem_of_some (Option.isSome_iff_exists.mp (DeflateStateInvCoreLazy.strm_blk_some h hinv_c)).choose_spec
    have hinv_c' := stackSlotExt_deflateStateInvCoreLazy_back hslot hsb_not hinv_m
    have hinv_d := stackSlotExt_drop_deflateStateInvLazy hslot hstk hsb_not hinv_a
    have hlib_d := hslot.drop_libGlobalsOk hlib_c (hos ▸ hlib_a)
    have heff_d := (localEffect_tighten_of_framePreserved heff hfp).post_drop hslot (fun _ _ h => h)
    have hbv_c : readNatField? prog.tags m_clean (.ptr dw.stBid 0) "internal_state" "bi_valid" = some bv :=
      (readNatField?_congr_block prog.tags hst_c.symm).trans hbv_m
    exact ⟨⟨hrv, hos, hos ▸ hlib_d, .ptr dw.stBid 0, .ptr sb soff, dw, pend, pend', bv, bv',
        harg, rfl, hinv_c', hinv_d,
        (readNatField?_congr_block prog.tags hst_c.symm).trans hp_m,
        (readNatField?_congr_block prog.tags hst_d).trans hp_a,
        hbv_c, (readNatField?_congr_block prog.tags hst_d).trans hbv_a,
        hbv_eq, hp_eq,
        fun hlt => (readField?_congr_block prog.tags hst_d).trans ((hbb_un hlt).trans (readField?_congr_block prog.tags hst_c)),
        fun fld hnf => (readField?_congr_block prog.tags hst_d).trans ((hun fld hnf).trans (readField?_congr_block prog.tags hst_c)),
        FramePreserved.dropBlks_step hslot hfp, StackPostPreserved.dropBlks_step hslot hspost,
        hslot.drop_noHeapLeak hnhl⟩,
      dw, bv, harg, hbv_c, heff_d⟩

end TreesCore

end Zlib.Proof

namespace Zlib.Proof

open C99 C99.Sem C99.Proof C99.Proof.VCGen Zlib.Spec Zlib.Trees

/-- The Lazy content plus the frozen pre give the frozen post of `_tr_flush_bits`. -/
theorem trFlushBits_dominate {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState} :
    ∀ m os args rv m' os', TrFlushBitsPreLazy prog gEnv m0 os0 m os args →
      TrFlushBitsPostLazyC prog gEnv m0 os0 m os args rv m' os' →
      TrFlushBitsPre prog gEnv m0 os0 m os args →
      FrozenTrFlushBitsPost prog gEnv m0 os0 m os args rv m' os' := by
  rintro m os args rv m' os' _
    ⟨⟨hrv, hos, hlib', sPtr, strmPtr, dw, pend, pend', bv, bv', harg, hsp, hinv0, hinv1,
      hp0, hp1, hbv0, hbv1, hbv_eq, hp_eq, hbb_un, hun, hfp, hspost, hnhl⟩, hloc⟩
    ⟨_, sPtr2, strmPtr2, sb2, soff2, dw2, bv2, pend2, pbsz2, harg2, hsp2, _, hcore2, hrest2, _⟩
  subst hsp hsp2
  rw [harg] at harg2
  have hst : dw.stBid = dw2.stBid := by
    injection harg2 with h1; injection h1 with h1
  obtain ⟨rfl, rfl⟩ := hinv0.witness_eq hcore2 hst
  obtain ⟨n1, n2, n3, n4⟩ := hcore2.head_prev_ne
  obtain ⟨hhd, hprv⟩ := hcore2.head_prev_of_frame hfp
    (by rintro (h | ⟨_, h⟩) <;> contradiction) (by rintro (h | ⟨_, h⟩) <;> contradiction)
  have hfull := hinv1.toFull hcore2 hrest2.2.1.1
    (fun fld hm => hun fld (by
      intro hc
      simp only [lazyClauseFields, List.mem_cons, List.not_mem_nil, or_false] at hm hc
      rcases hc with rfl | rfl | rfl <;> simp at hm)) hhd hprv
  exact ⟨⟨hrv, hos, hlib', _, strmPtr, dw, pend, pend', bv, bv', harg, rfl, hcore2, hfull,
    hp0, hp1, hbv0, hbv1, hbv_eq, hp_eq, hbb_un, hun, hfp, hspost, hnhl⟩, hloc⟩

/-- Errno readability across `_tr_flush_bits` at a Lazy-pre site (footprint `stBid` / `pending_buf`,
both heap blocks; the frozen post has no errno conjunct, this is the same footprint argument). -/
theorem TrFlushBitsPostLazyC.errnoReadable {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState}
    {m : Mem} {os : OSState} {args : List Val} {rv : Val} {m' : Mem} {os' : OSState}
    (hpre : TrFlushBitsPreLazy prog gEnv m0 os0 m os args)
    (hq : TrFlushBitsPostLazyC prog gEnv m0 os0 m os args rv m' os') :
    ErrnoReadable m os → ErrnoReadable m' os' := by
  obtain ⟨⟨_, hos, _, _, _, dw, _, _, bv, _, _, _, hc, _, _, _, _, _, _, _, _, _, hfp, _, _⟩, _⟩ := hq
  subst hos
  intro h0
  refine h0.of_framePreservedLz hfp ?_
  obtain ⟨b0, hb0, hk0, _⟩ := hc.2.1
  obtain ⟨p0, hp0, hpk, _⟩ := DeflateStateInvCoreLazy.owned_heap hc dw.pbufBid (by simp [DeflateWitness.ownedList])
  rintro (he | ⟨_, he⟩)
  · exact errno_ne_heapLz hpre.1 hb0 hk0 he.symm
  · exact errno_ne_heapLz hpre.1 hp0 hpk he.symm

/-- Relaxed contract of `_tr_flush_bits` (dominates `TreesCore.trFlushBitsSpec'`). -/
noncomputable def trFlushBitsSpecLazy {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState}
    (h : InitLibzAllProps prog gEnv m0 os0) (userExt : ExtHandler) :
    FrozenCallSpec prog zlibPointerConfig (zlibExt userExt)
      treesTU_fn__tr_flush_bits (TrFlushBitsPreLazy prog gEnv m0 os0) (TrFlushBitsPostLazy prog gEnv m0 os0) :=
  FrozenCallSpec.dominate (TreesCore.trFlushBitsSpecLazyC h userExt) (TreesCore.trFlushBitsSpec' h userExt)
    trFlushBits_dominate

end Zlib.Proof
