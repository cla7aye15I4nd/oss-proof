import Zlib.Proof.Deflate.Api.Tune

/-!
# `deflateSetHeader` (`ContractSafe`) (`Zlib.Proof.DeflateApiSetHeader`)
-/

namespace Zlib.Proof.DeflateApi

open C99 C99.Sem C99.Proof C99.Proof.VCGen Zlib.Spec Zlib.Deflate Zlib.Proof

set_option maxRecDepth 200000
set_option maxHeartbeats 800000

theorem status_nat_of_int {tags : TypeEnv} {m : Mem} {stBid : BlockId}
    (hok : StructLayoutOK tags internalStateSchema) {z : Int}
    (hz : readIntField? tags m (.ptr stBid 0) "internal_state" "status" = some z) (h0 : 0 ≤ z) :
    readNatField? tags m (.ptr stBid 0) "internal_state" "status" = some z.toNat := by
  obtain ⟨hlo, hhi, hrv⟩ := readVal_i32_of_readIntField?_schema hok rfl (by deflate_schema_field_tac) (by rfl) hz
  have hfl : fieldLayout? tags (.structTy "internal_state") "status" = some (8, .int .i32) :=
    hok.fieldLayoutSome ⟨"status", 8, .int .i32, 4, 4⟩
      (StructSchema.field?_mem (fld := "status") (by deflate_schema_field_tac)).1
  have hrf : readField? tags m (.ptr stBid 0) "internal_state" "status" =
      some (.int .i32 (BitVec.ofInt IntKind.i32.bits z)) := by
    unfold readField?; rw [hfl]; simpa [bind, Option.bind] using hrv
  have htoInt : (BitVec.ofInt IntKind.i32.bits z).toInt = z := by
    rw [BitVec.toInt_ofInt]; dsimp only [IntKind.bits]; exact Int.bmod_eq_of_le (by omega) (by omega)
  unfold readNatField?; rw [hrf]; simp [IntKind.signed, htoInt, h0]

theorem vcPureCast_gzheadp {v : Val} (hv : v = .null ∨ ∃ hb hoff, v = .ptr hb hoff) :
    vcPureCast? (.typedef "gz_headerp" (.ptr (.typedef "gz_header" (.structTy "gz_header_s")))) v = some v := by
  rcases hv with rfl | ⟨hb, hoff, rfl⟩ <;> rfl

theorem valScalarTyped_gzheadp {v : Val} (hv : v = .null ∨ ∃ hb hoff, v = .ptr hb hoff) :
    ValScalarTyped (.typedef "gz_headerp" (.ptr (.typedef "gz_header" (.structTy "gz_header_s")))) v := by
  simp only [ValScalarTyped, CTy.unqual]; exact hv

def DeflateSetHeaderPre (prog : Prog) (gEnv : Env) (m0 : Mem) (os0 : OSState)
    (m : Mem) (os : OSState) (args : List Val) : Prop :=
  LibGlobalsOk prog gEnv m0 os0 m os ∧
  ∃ strmPtr headPtr, args = [strmPtr, headPtr] ∧
    (strmPtr = .null ∨
     ∃ sb soff dw, strmPtr = .ptr sb soff ∧
       TypedCell prog.tags m strmPtr (.structTy "z_stream_s") ∧
       DeflateStateInv prog.tags gEnv m strmPtr dw ∧ sb ∉ dw.ownedList ∧
       (headPtr = .null ∨ ∃ hb hoff, headPtr = .ptr hb hoff) ∧
       (headPtr = .null → ∀ st, readIntField? prog.tags m (.ptr dw.stBid 0) "internal_state" "status" = some st →
          st ∉ ([69, 73, 91, 103] : List Int)))

def DeflateSetHeaderPost (prog : Prog) (gEnv : Env) (m0 : Mem) (os0 : OSState)
    (m : Mem) (os : OSState) (args : List Val) (ret : Val) (m' : Mem) (os' : OSState) : Prop :=
  os' = os ∧ LibGlobalsOk prog gEnv m0 os0 m' os' ∧
  ∃ strmPtr headPtr r, args = [strmPtr, headPtr] ∧ ret = .int .i32 r ∧ StMutPost prog gEnv m os strmPtr m'

def deflateSetHeaderAnn : AnnStmt :=
  annotateCStmt {} deflateTU_fn_deflateSetHeader.body

theorem deflateSetHeaderAnn_erase :
    deflateSetHeaderAnn.erase = deflateTU_fn_deflateSetHeader.body :=
  erase_annotateCStmt {} deflateTU_fn_deflateSetHeader.body

theorem deflateSetHeader_vcFn {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState}
    (h : InitLibzAllProps prog gEnv m0 os0) (userExt : ExtHandler) :
    vcFn prog zlibPointerConfig (chkSpecs h userExt)
      deflateTU_fn_deflateSetHeader deflateSetHeaderAnn
      (DeflateSetHeaderPre prog gEnv m0 os0) (DeflateSetHeaderPost prog gEnv m0 os0) := by
  let fchk := deflateStateCheckSpec h userExt
  rw [vcFn_nonVoid rfl rfl rfl]
  rintro m os _ _ _ ⟨hlib, strmPtr, headPtr, rfl, hst_or⟩
  dsimp only [deflateTU_fn_deflateSetHeader, deflateSetHeaderAnn, annotateCStmt, annotateCStmtAux,
    annotateCStmtListAux, fnEntryState, fnEntryPost,
    List.zip, List.zipWith, List.reverse, List.reverseAux, List.map]
  vc_zlib_env h
  rw [vcStmt_eq_vcStmtGen, vcStmtGen_block_cons_mk, vcStmtListGen_cons_mk, vcStmtGen_ifStmt_none_mk,
    vcExprR_logOr_mk, vcExprR_call_mk]
  refine vcExprR_var_fnProto h.base rfl rfl (by decide) (by decide) h.prog_fnProtos_deflateStateCheck ?_
  dsimp only [CTy.unqual]; rw [chkSpecs_ctr h userExt]; dsimp only [CallSpec.toCallContract]
  refine ⟨fchk.sym_eq.symm, fchk.retTy_eq.symm, by rw [fchk.paramTys_eq], fchk.variadic_eq.symm, ?_⟩
  dapi_steps
  rcases hst_or with rfl | ⟨sb, soff, dw, rfl, htc, hdw, hsb_not, hhd_or, hhd_st⟩
  · have hco : Sem.coerceCallArgs m fchk.spec.paramTys fchk.spec.variadic
        [(.null, .ptr (.typedef "z_stream" (.structTy "z_stream_s")))] = some [.null] := by
      rw [fchk.paramTys_eq, fchk.variadic_eq]; exact coerceCallArgs_singleton_scalar (Or.inl rfl)
    rw [hco]; dsimp only; rw [fchk.pre_eq]
    refine ⟨by decide, ⟨hlib, .null, rfl, Or.inl rfl⟩, ?_⟩
    intro rv_chk m_chk os_chk hpo_chk
    rw [fchk.post_eq] at hpo_chk
    rcases hpo_chk with ⟨hmu, rfl, hlib', _, hargs', hdisj⟩
    injection hargs' with hp'; subst hp'
    have hrv1 : rv_chk = .int .i32 1 := by
      rcases hdisj with ⟨_, hr⟩ | ⟨⟨_, hbad⟩, _⟩
      · exact hr
      · simp [DeflateStateCheckReady, readField?] at hbad
    subst hrv1
    dapi_steps
    exact ⟨fun _ => ⟨fun _ => ⟨⟨by decide, by decide⟩, rfl, hlib', .null, headPtr, _, rfl, rfl, Or.inl hmu⟩,
      fun hc => False.elim (hc (by decide))⟩, fun hc => False.elim (hc (by decide))⟩
  · have hco : Sem.coerceCallArgs m fchk.spec.paramTys fchk.spec.variadic
        [(.ptr sb soff, .ptr (.typedef "z_stream" (.structTy "z_stream_s")))] = some [.ptr sb soff] := by
      rw [fchk.paramTys_eq, fchk.variadic_eq]; exact coerceCallArgs_singleton_scalar (Or.inr ⟨sb, soff, rfl⟩)
    rw [hco]; dsimp only; rw [fchk.pre_eq]
    refine ⟨(fun hbad => by cases hbad),
      ⟨hlib, .ptr sb soff, rfl, Or.inr ⟨sb, soff, rfl, htc, Or.inr ⟨dw.stBid, hdw.1.toStateCheckReady⟩⟩⟩, ?_⟩
    intro rv_chk m_chk os_chk hpo_chk
    rw [fchk.post_eq] at hpo_chk
    rcases hpo_chk with ⟨hmu, hos_chk, hlib', _, hargs', hdisj⟩
    subst os_chk; injection hargs' with hp'; subst hp'
    have hrv0 : rv_chk = .int .i32 0 := by
      rcases hdisj with ⟨hbad, _⟩ | ⟨_, hr⟩
      · rcases hbad with hbad | hbad | hbad | hbad
        · cases hbad
        · rw [hdw.1.2.2.2.1] at hbad; cases hbad
        · rw [hdw.1.2.2.2.2.1] at hbad; cases hbad
        · rw [hdw.1.2.2.1] at hbad; cases hbad
      · exact hr
    subst hrv0
    dapi_steps
    refine ⟨fun hc => False.elim (hc rfl), fun _ => ?_⟩
    have hok_s := zStreamLayoutOK_of_init h
    have hok_d := internalStateLayoutOK_of_init h
    have hcomp := internalStateSchemaComplete_of_init h
    have hdw_c : DeflateStateInv prog.tags gEnv m_chk (.ptr sb soff) dw := DeflateStateInv.congr_all hmu.2 hdw
    have hst_f := hdw_c.1.2.2.1
    rcases hdw_c.1 with ⟨_, hhst, _, _, _, _, _, _, _, ⟨wrap, r_wrap, _, _⟩, _⟩
    obtain ⟨_, _, hwrap_rv⟩ := readVal_i32_of_readIntField?_schema hok_d rfl (by deflate_schema_field_tac) (by rfl) r_wrap
    have hfl_wrap : fieldLayout? prog.tags (.structTy "internal_state") "wrap" = some (48, .int .i32) :=
      hok_d.fieldLayoutSome ⟨"wrap", 48, .int .i32, 4, 4⟩
        (StructSchema.field?_mem (fld := "wrap") (by deflate_schema_field_tac)).1
    have hwrap_rf : readField? prog.tags m_chk (.ptr dw.stBid 0) "internal_state" "wrap" =
        some (.int .i32 (BitVec.ofInt IntKind.i32.bits wrap)) := by
      unfold readField?; rw [hfl_wrap]; simpa [bind, Option.bind] using hwrap_rv
    have hrv_st := readVal_of_readField?_schema hok_s rfl (by deflate_schema_field_tac) hst_f
    have hs_strm := (typedCell_to_structAt_zStream h (TypedCell.of_mu hmu htc)).withField (fld := "state")
      (by deflate_schema_field_tac) (by exact hrv_st)
    obtain ⟨stblk, hstb, _⟩ := hhst
    refine vcExprR_strm_state_wrap hok_d hs_strm rfl (FieldVals.set_self _ _ _) ⟨stblk, hstb⟩ hwrap_rf ?_
    dapi_steps
    refine ⟨fun _ => ⟨fun _ => ⟨⟨by decide, by decide⟩, rfl, hlib', .ptr sb soff, headPtr, _, rfl, rfl, Or.inl hmu⟩,
      fun hc => False.elim (hc (by decide))⟩, fun _ => ⟨fun hc => False.elim (hc rfl), fun _ => ?_⟩⟩
    -- `strm->state->gzhead = head;`
    have hfl_gz : fieldLayout? prog.tags (.structTy "internal_state") "gzhead" =
        some (56, .typedef "gz_headerp" (.ptr (.typedef "gz_header" (.structTy "gz_header_s")))) :=
      hok_d.fieldLayoutSome ⟨"gzhead", 56, .typedef "gz_headerp" (.ptr (.typedef "gz_header" (.structTy "gz_header_s"))), 8, 8⟩
        (StructSchema.field?_mem (fld := "gzhead") (by deflate_schema_field_tac)).1
    have shb0 : SymHeap1B prog.tags m_chk os m_chk os dw.stBid 0 internalStateSchema FieldVals.empty [] :=
      SymHeap1B.init (DeflateStateInvCore.to_structAt_empty h hdw_c.1)
    unfold vcExprDiscard
    unfold vcExprL
    refine vcExprR_arrow_var_structAt rfl (by decide) (by decide) rfl rfl hs_strm
      (by deflate_schema_field_tac) (by decide) (by intro _ hp; cases hp) (by exact FieldVals.set_self _ _ _) ?_
    dsimp only [CTy.decay, CTy.unqual]
    rw [hfl_gz]; dsimp only
    simp only [isAggTy, CTy.unqual, Bool.false_eq_true, ↓reduceIte]
    rw [vcExprR_var_mk]
    dapi_steps
    refine ⟨by rcases hhd_or with rfl | ⟨_, _, rfl⟩ <;> exact nofun, ?_⟩
    refine shb_vc_assign_eq shb0 "gzhead" (by deflate_schema_field_tac) rfl rfl (by decide)
      (fun _ hp => by cases hp) (vcPureCast_gzheadp hhd_or) (valScalarTyped_gzheadp hhd_or) ?_
    intro m_cur shb1
    dapi_steps
    obtain ⟨sblk, hsblk⟩ : ∃ sblk, m.blocks sb = some sblk := by
      rcases htc with ⟨_, _, sblk, hpt, hsb, _⟩; cases hpt; exact ⟨sblk, hsb⟩
    have hsb_ne : sb ≠ dw.stBid := fun heq => hsb_not (heq ▸ by simp [DeflateWitness.ownedList])
    have heff1 := shb1.sh.eff_block
    have heff : LocalEffect m m_cur os os [] (fun x => x = dw.stBid) (fun _ => False) (fun _ => False) :=
      LocalEffect.step_roExt_left (MemUnchanged.roExt hmu) heff1
    have hnd' : [dw.stBid, dw.winBid, dw.prevBid, dw.headBid, dw.pbufBid].Nodup := hdw.1.1
    simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or] at hnd'
    have hkeep : ∀ x, x ≠ dw.stBid → x ∈ dw.ownedList → m_cur.blocks x = m_chk.blocks x := by
      intro x hne hx
      obtain ⟨blk, hbm, _⟩ := DeflateStateInv.owned_heap hdw_c x hx
      exact heff1.2.2.1 x (by simp [hbm]) (touchesBlock_nil x) hne id
    have hsb_eq : m_cur.blocks sb = m_chk.blocks sb :=
      heff1.2.2.1 sb (by simp [(hmu.2 sb).trans hsblk]) (touchesBlock_nil sb) hsb_ne id
    have hunch : ∀ fld, fld ≠ "gzhead" →
        readField? prog.tags m_cur (.ptr dw.stBid 0) "internal_state" fld =
          readField? prog.tags m_chk (.ptr dw.stBid 0) "internal_state" fld :=
      fun fld hne => shb1.sh.readField?_unchanged hcomp rfl (by simpa using hne)
    have hunN : ∀ fld, fld ≠ "gzhead" →
        readNatField? prog.tags m_cur (.ptr dw.stBid 0) "internal_state" fld =
          readNatField? prog.tags m_chk (.ptr dw.stBid 0) "internal_state" fld := by
      intro fld hne; unfold readNatField?; rw [hunch fld hne]
    have hunI : ∀ fld, fld ≠ "gzhead" →
        readIntField? prog.tags m_cur (.ptr dw.stBid 0) "internal_state" fld =
          readIntField? prog.tags m_chk (.ptr dw.stBid 0) "internal_state" fld := by
      intro fld hne; unfold readIntField?; rw [hunch fld hne]
    have hgz_new : readField? prog.tags m_cur (.ptr dw.stBid 0) "internal_state" "gzhead" = some headPtr :=
      shb1.sh.sAt.readField?_eq (hf := by deflate_schema_field_tac)
    rcases hdw_c with ⟨hcore_c, _, _⟩
    rcases hcore_c with ⟨_, hhst_c, _, _, _, _, _, _, _, _, _, _, hw_c, _⟩
    rcases hw_c with ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, hpos_c⟩
    rcases hpos_c with ⟨_, _, _, _, _, _, _, _, mc, ml, gm, nm, _, _, _, _,
      _, _, _, _, _, _, _, _, q9, q10, q11, q12, _⟩
    have hheap : HeapRwBlock m_cur dw.stBid 5968 8 := by
      obtain ⟨blk, hblk⟩ := shb1.sh.sAt.blk_some
      obtain ⟨blk0, hb0, hk, hp, hsz, hal⟩ := hhst_c
      obtain ⟨hmeta, _⟩ := shb1.bytesOut blk0 blk hb0 hblk
      exact ⟨blk, hblk, hmeta.2.2.2.1.trans hk, hmeta.2.2.1.trans hp,
        by rw [hmeta.1]; exact hsz, by rw [hmeta.2.1]; exact hal⟩
    have hdw' : DeflateStateInv prog.tags gEnv m_cur (.ptr sb soff) dw :=
      DeflateStateInv.preserve_lo (DeflateStateInv.congr_all hmu.2 hdw)
        (hkeep _ (Ne.symm hnd'.1.1) (by simp [DeflateWitness.ownedList]))
        (hkeep _ (Ne.symm hnd'.1.2.1) (by simp [DeflateWitness.ownedList]))
        (hkeep _ (Ne.symm hnd'.1.2.2.1) (by simp [DeflateWitness.ownedList]))
        (hkeep _ (Ne.symm hnd'.1.2.2.2) (by simp [DeflateWitness.ownedList]))
        ⟨readField?_congr_block prog.tags hsb_eq, readField?_congr_block prog.tags hsb_eq,
         readField?_congr_block prog.tags hsb_eq, readField?_congr_block prog.tags hsb_eq,
         readNatField?_congr_block prog.tags hsb_eq⟩
        hheap
        (stBytesOutside_hi hok_d shb1.bytesOut
          (by intro f hf; simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
              subst hf; simp [loFields])
          (fun _ _ => shb1.sh.sAt.blk_some))
        (fun fld hf => hunch fld (fun he => hf (by subst he; simp [loFields])))
        ⟨headPtr, hgz_new, hhd_or⟩
        (fun hnull st h1 => by
          rw [hgz_new] at hnull; injection hnull with hnull
          exact hhd_st hnull st (by rw [← readIntField?_congr_block prog.tags (hmu.2 dw.stBid)]; exact h1))
        ⟨mc, (hunN "max_chain_length" (by decide)).trans q9⟩
        ⟨ml, (hunN "max_lazy_match" (by decide)).trans q10⟩
        ⟨gm, (hunN "good_match" (by decide)).trans q11⟩
        ⟨nm, (hunI "nice_match" (by decide)).trans q12⟩
    have hslk : DeflateRestSlack prog.tags m dw → DeflateRestSlack prog.tags m_cur dw := fun hs =>
      DeflateRestSlack.of_fields (fun fld hf => (hunch fld (fun he => by
        subst he; simp [restSlackFields] at hf)).trans (readField?_congr_block prog.tags (hmu.2 _))) hs
    exact ⟨rfl, shb1.sh.libGlobalsOk hlib', .ptr sb soff, headPtr, 0, rfl, rfl,
      Or.inr ⟨sb, soff, dw, rfl, hdw, hdw', heff, hslk⟩⟩

noncomputable def deflateSetHeaderSpec {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState}
    (h : InitLibzAllProps prog gEnv m0 os0) (userExt : ExtHandler) :
    FrozenCallSpec prog zlibPointerConfig (zlibExt userExt)
      deflateTU_fn_deflateSetHeader
      (DeflateSetHeaderPre prog gEnv m0 os0) (DeflateSetHeaderPost prog gEnv m0 os0) :=
  FrozenCallSpec.of_vcFn_localEffect (chkSpecs h userExt)
    deflateTU_fn_deflateSetHeader deflateSetHeaderAnn
    (DeflateSetHeaderPre prog gEnv m0 os0) (DeflateSetHeaderPost prog gEnv m0 os0)
    h.prog_fns_deflateSetHeader deflateSetHeaderAnn_erase
    (fun p hp => by simp [deflateTU_fn_deflateSetHeader] at hp; rcases hp with rfl | rfl <;> rfl)
    (Or.inl rfl)
    (by
      rintro m_clean m m' os os' args rv bs hslot
        ⟨_, sp0, hp0, rfl, hpre_or⟩ ⟨hos, _, sp1, hp1, r, hargs1, _, hpost⟩
      injection hargs1 with ha1 _; subst ha1 hos
      rcases hpost with hmu | ⟨sb, so, dw, rfl, hdw, hdw', heff, hslk⟩
      · exact ⟨[], (fun _ => False), (fun _ => False), (fun _ => False),
          LocalEffect.of_roExt (MemUnchanged.roExt hmu), fun x _ => ⟨touchesBlock_nil x, id⟩⟩
      · rcases hpre_or with hbad | ⟨sb0, so0, dw0, hpt, htc, hdw0, _⟩
        · cases hbad
        refine StMutPost.effect hslot ⟨dw0, hdw0, sb0, so0, hpt, ?_⟩ (Or.inr ⟨sb, so, dw, rfl, hdw, hdw', heff, hslk⟩)
        rcases htc with ⟨_, _, sblk, hpt', hsb, _⟩; rw [hpt] at hpt'; cases hpt'; exact ⟨sblk, hsb⟩)
    (by
      rintro m0' m1 m2 os0' os' args rv hle hblks ⟨hos, hlib, sp, hp, r, hargs, hret, hpost⟩
      exact ⟨hos, LibGlobalsOk.congr_blocks hblks hlib, sp, hp, r, hargs, hret, hpost.ext hle hblks⟩)
    (by
      rintro m_clean m os args bs hslot ⟨hlib, sp, hp, rfl, hor⟩
      refine ⟨hslot.libGlobalsOk hlib, sp, hp, rfl, hor.imp id fun ⟨sb, so, dw, h1, htc, hdw, hn, hho, hhs⟩ => ?_⟩
      subst h1
      have hsb : ∃ sblk, m_clean.blocks sb = some sblk := by
        rcases htc with ⟨_, _, sblk, hpt, hsb, _⟩; cases hpt; exact ⟨sblk, hsb⟩
      obtain ⟨stblk, hstb, _⟩ := DeflateStateInv.owned_heap hdw dw.stBid (by simp [DeflateWitness.ownedList])
      have hst_eq := hslot.agree dw.stBid (hslot.not_mem_of_some hstb)
      exact ⟨sb, so, dw, rfl, TypedCell.slot hslot htc, DeflateStateInv.slot hslot hsb hdw, hn, hho,
        fun hnull st h1 => hhs hnull st (by rw [← readIntField?_congr_block prog.tags hst_eq]; exact h1)⟩)
    (by
      rintro m_clean m m_after os os' args rv bs hslot _
        ⟨hlib_c, sp0, hp0, rfl, hpre_or⟩ ⟨rfl, hlib_a, sp1, hp1, r, hargs1, hret, hpost⟩
      injection hargs1 with ha1 hrest; injection hrest with ha2; subst ha1 ha2
      refine ⟨rfl, hslot.drop_libGlobalsOk hlib_c hlib_a, sp0, hp0, r, rfl, hret, ?_⟩
      rcases hpost with hmu | hmut
      · exact Or.inl (hslot.drop_memBlocksUnchanged hmu)
      · rcases hpre_or with rfl | ⟨sb0, so0, dw0, hpt, htc, hdw0, _⟩
        · rcases hmut with ⟨_, _, _, hbad, _⟩; cases hbad
        refine StMutPost.drop hslot ⟨dw0, hdw0, sb0, so0, hpt, ?_⟩ (Or.inr hmut)
        rcases htc with ⟨_, _, sblk, hpt', hsb, _⟩; rw [hpt] at hpt'; cases hpt'; exact ⟨sblk, hsb⟩)
    (deflateSetHeader_vcFn h userExt)

/-- End-to-end public API safety (`ContractSafe`) for `Zlib.Deflate.deflateSetHeader_contract`. -/
theorem deflateSetHeader_safe {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState}
    {userWrite : BlockSet} {userExt : ExtHandler}
    (h : InitLibzAllProps prog gEnv m0 os0) :
    Zlib.Spec.ContractSafe prog gEnv (Zlib.Spec.zlibExt userExt)
      (ZlibInv prog gEnv m0 os0) userWrite Zlib.Deflate.deflateSetHeader_contract := by
  refine (deflateSetHeaderSpec h userExt).to_contractSafe_inv
    rfl ⟨rfl, rfl⟩ h.prog_fnProtos_deflateSetHeader rfl
    (fun p hp => by simp [deflateTU_fn_deflateSetHeader] at hp; rcases hp with rfl | rfl <;> simp [IsSimpleParamTy, CTy.unqual])
    (fun _ _ _ _ hInv hv => hInv.empty_owned hv)
    (fun v owned m os args hInv hcp hawt => by
      obtain ⟨strm, head, rfl, _, _⟩ := argsWellTyped_2 hawt
      rcases hcp with ⟨hsa, hrest⟩
      refine ⟨hInv.toLibGlobalsOk, strm, head, rfl, ?_⟩
      rcases hsa with rfl | ⟨⟨sb, rfl⟩, ⟨sb', hpb, hhas⟩, htc, _⟩
      · exact Or.inl rfl
      · simp only [PtrBlock, Option.some.injEq] at hpb; subst hpb
        obtain ⟨dw, hdw, hnot_sb, hown, _⟩ := ZlibInv.lookup_deflate hInv hhas
        rcases hrest with hbad | hall
        · cases hbad
        obtain ⟨hready, _, hst_or⟩ := hall _ hdw.1.2.2.1
        refine Or.inr ⟨sb, 0, dw, rfl, htc, hdw, fun hm => hnot_sb (hown sb hm), ?_, ?_⟩
        · rcases hready with rfl | ⟨⟨hb, hoff, _, rfl, _⟩, _⟩
          · exact Or.inl rfl
          · exact Or.inr ⟨hb, hoff, rfl⟩
        · intro hnull st hst hin
          rcases hst_or with hne | ⟨c69, c73, c91, c103⟩
          · exact hne hnull
          have hok_d := internalStateLayoutOK_of_init h
          simp only [List.mem_cons, List.not_mem_nil, or_false] at hin
          rcases hin with rfl | rfl | rfl | rfl
          · exact c69 _ (status_nat_of_int hok_d hst (by decide)) (by decide)
          · exact c73 _ (status_nat_of_int hok_d hst (by decide)) (by decide)
          · exact c91 _ (status_nat_of_int hok_d hst (by decide)) (by decide)
          · exact c103 _ (status_nat_of_int hok_d hst (by decide)) (by decide))
    (fun v owned m os args ret m' os' hInv hcp hawt hpo => ?_)
  obtain ⟨strm, head, rfl, _, _⟩ := argsWellTyped_2 hawt
  rcases hpo with ⟨hos, _, strm1, head1, r, hargs1, rfl, hpost⟩
  subst os'; injection hargs1 with ha1 _; subst ha1
  rcases hpost with hmu | ⟨sb, so, dw, rfl, hdw, hdw', heff, hslk⟩
  · refine ⟨.int .i32 r, C99.Proof.castVal_int_self m' .i32 r,
      [], (fun _ => False), (fun _ => False), (fun _ => False), owned, v,
      LocalEffect.to_osLocalEffect (LocalEffect.of_roExt (MemUnchanged.roExt hmu)),
      (fun b _ htm => by rcases htm with h | h | h; exact False.elim (touchesBlock_nil b h); exact False.elim h; exact False.elim h),
      (fun _ h => False.elim h), (fun _ ho => Or.inl ho),
      by dsimp only [Zlib.Deflate.deflateSetHeader_contract]; try simp,
      hInv.roExt (MemUnchanged.roExt hmu)⟩
  · rcases hcp with ⟨hsa, _⟩
    rcases hsa with hbad | ⟨⟨sb', hzp⟩, ⟨sb'', hpb, hhas⟩, _, _⟩
    · cases hbad
    injection hzp with h1 h2; subst h1 h2; simp only [PtrBlock, Option.some.injEq] at hpb; subst hpb
    have hInv' := ZlibInv.mut_deflate_state hInv hhas hdw hdw' hslk heff
    have hst_own := ZlibInv.deflate_st_owned hInv hhas hdw
    refine ⟨.int .i32 r, C99.Proof.castVal_int_self m' .i32 r,
      [], (fun b => b = dw.stBid), (fun _ => False), (fun _ => False), owned, v,
      LocalEffect.to_osLocalEffect heff,
      (fun b _ htm => by
        rcases htm with h | rfl | h
        · exact False.elim (touchesBlock_nil b h)
        · exact Or.inl hst_own
        · exact False.elim h),
      (fun _ h => False.elim h), (fun _ ho => Or.inl ho),
      by dsimp only [Zlib.Deflate.deflateSetHeader_contract]; try simp, hInv'⟩

end Zlib.Proof.DeflateApi
