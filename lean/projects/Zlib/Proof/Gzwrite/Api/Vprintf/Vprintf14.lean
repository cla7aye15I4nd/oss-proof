import Zlib.Proof.Gzwrite.Api.Vprintf.Vprintf13

/-! # `gzvprintf`, segment 15 (`Zlib.Proof.GzwriteApiVprintf14`)

`if (ret) { strm->avail_in -= (unsigned)len; state->x.pos -= len; … return state->err; }` (`gzwa_vp_seg15`):
the two stores of the failure block (`gzwa_vp_b0`, `gzwa_vp_b1`) re-establish the rest point; on `ret = 0` the
rest point is the one `gz_vacate` left.  Continuation `GzwaVprintfTail16HypC`. -/

namespace Zlib.Proof.GzwriteApi
open C99 C99.Sem C99.Proof C99.Proof.VCGen Zlib.Spec Zlib.Gzwrite Zlib.Proof Zlib.Proof.GzlibCore
  Zlib.Proof.GzwriteWr
set_option maxRecDepth 200000

private theorem gzwa_ofNat_inj14 {a b : Nat} (ha : a < 2 ^ 63) (hb : b < 2 ^ 63)
    (h : Int64.ofNat a = Int64.ofNat b) : a = b := by
  have := congrArg Int64.toInt h
  rw [int64_ofNat_toInt_dw ha, int64_ofNat_toInt_dw hb] at this
  omega

private theorem gzwa_toNat_of_pos14 {r : BitVec 32} (hr0 : 0 < r.toInt) : (r.toNat : Int) = r.toInt := by
  have hlt := r.isLt
  rw [BitVec.toInt_eq_toNat_cond] at hr0 ⊢
  by_cases hc : 2 * r.toNat < 2 ^ 32
  · simp only [hc, ↓reduceIte]
  · simp only [hc, ↓reduceIte] at hr0; omega

private theorem gzwa_vp_sARF14 {tags : TypeEnv} {m : Mem} {b : BlockId} {off : Int64}
    {schema : StructSchema} {reqRW : Bool} {vals : FieldVals}
    {st fld : String} {fd : FieldDesc} {v : Val}
    (hs : StructAt tags m b off schema reqRW vals)
    (hty : schema.ty = .structTy st)
    (hf : schema.field? fld = some fd) (hv : vals fld = some v) :
    readField? tags m (.ptr b off) st fld = some v := by
  unfold readField?
  rw [hs.layoutOK.fieldLayout?_some (by rw [hty]) hf]
  exact hs.readField hf hv

private theorem gzwa_sub_mod (a' rn : Nat) (h1 : rn ≤ a') (h2 : a' < 2 ^ 32) :
    (2 ^ 32 - rn + a') % 2 ^ 32 = a' - rn := by
  rw [show 2 ^ 32 - rn + a' = (a' - rn) + 2 ^ 32 by omega, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]

/-- Block statement 0, `strm->avail_in -= (unsigned)len;`. -/
theorem gzwa_vp_b0 {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState}
    (h : InitLibzAllProps prog gEnv m0 os0) {contracts : ContractEnv}
    {m : Mem} {os : OSState} {gw : GzWitness} {fmtPtr nx : Val} {rv r : BitVec 32} {k : ContPost}
    {m5 : Mem} {os5 : OSState} {gw5 : GzWitness} {ib : BlockId} {sz a' : Nat} {t : AnnStmt} {T : List AnnStmt}
    (F5 : FrozenGzWriteStepPost prog gEnv m0 os0 m os gw m5 os5 gw5) (hb5 : gw5.gzBid = gw.gzBid)
    (hsz : readNatField? prog.tags m5 (.ptr gw.gzBid 0) "gz_state" "size" = some sz) (hpos : 0 < sz)
    (hin : readField? prog.tags m5 (.ptr gw.gzBid 0) "gz_state" "in" = some (.ptr ib 0))
    (hni : readField? prog.tags m5 (.ptr gw.gzBid 136) "z_stream_s" "next_in" = some (.ptr ib 0))
    (hav : readNatField? prog.tags m5 (.ptr gw.gzBid 136) "z_stream_s" "avail_in" = some a')
    (hlt : sz < a') (hle : a' ≤ sz + r.toNat) (hr0 : 0 < r.toInt) (hrs : r.toInt < sz)
    (H : ∀ m6, FrozenGzWriteStepPost prog gEnv m0 os0 m os gw m6 os5 gw5 →
      readNatField? prog.tags m6 (.ptr gw.gzBid 136) "z_stream_s" "avail_in" = some (a' - r.toNat) →
      readField? prog.tags m6 (.ptr gw.gzBid 136) "z_stream_s" "next_in" = some (.ptr ib 0) →
      (∀ fld fd, gzStateSchema.field? fld = some fd → fd.off + fd.sz ≤ 136 →
        readField? prog.tags m6 (.ptr gw.gzBid 0) "gz_state" fld = readField? prog.tags m5 (.ptr gw.gzBid 0) "gz_state" fld) →
      (∀ fld, (fld = "have" ∨ fld = "next" ∨ fld = "pos") →
        readField? prog.tags m6 (.ptr gw.gzBid 0) "gzFile_s" fld = readField? prog.tags m5 (.ptr gw.gzBid 0) "gzFile_s" fld) →
      vcStmtListGen true prog zlibPointerConfig contracts prog.globalEnv (.int .i32) k
        { regs := gzwaVprintfRegsV gw.gzBid fmtPtr nx rv r, stack := [], mem := m6, os := os5 } (t :: T)) :
    vcStmtListGen true prog zlibPointerConfig contracts prog.globalEnv (.int .i32) k
      { regs := gzwaVprintfRegsV gw.gzBid fmtPtr nx rv r, stack := [], mem := m5, os := os5 } (gzwaVpB 0 :: t :: T) := by
  have hok_s := zStreamLayoutOK_of_init h
  have h136 : Int64.ofInt ((0 : Int64).toInt + 136) = 136 := by decide
  have hinv5 := F5.1.2.2.2.2.2.1
  have hmode5 := F5.1.2.2.2.2.2.2.1
  have hsz' : readNatField? prog.tags m5 (.ptr gw5.gzBid 0) "gz_state" "size" = some sz := by rw [hb5]; exact hsz
  have hsz31 : sz < 2 ^ 31 := gzwa_size_lt31 hinv5 hsz' hpos
  have hrn : (r.toNat : Int) = r.toInt := gzwa_toNat_of_pos14 hr0
  have hgzb := hinv5.2.1
  obtain ⟨_, _, ⟨_, _, _, hpath_f⟩, _⟩ := id hinv5
  rw [hb5] at hgzb hpath_f
  have hsat := gzState_to_structAt_empty h hgzb hpath_f
  have hzA := (by
    have := gzState_strm_member hsat hok_s; rw [h136] at this; exact this :
    StructAt prog.tags m5 gw.gzBid 136 zStreamSchema true FieldVals.empty).withField gzww_field_avail
    (readVal_u32_of_readNatField?_schema hok_s rfl gzww_field_avail rfl hav).2
  have hav_lt := (readVal_u32_of_readNatField?_schema hok_s rfl gzww_field_avail rfl hav).1
  -- the input clause at `m5`: bytes `[0, a')`
  obtain ⟨ib', inBlk, hinw, hib', _, hcl⟩ := gzww_inClause_of_inv hinv5 hmode5 hsz' hpos
  obtain ⟨ib'', _, hinw'', _, _, hin''⟩ := gzww_in_field hinv5 hmode5 hsz' hpos
  rw [hinw] at hinw''; cases hinw''
  rw [hb5, hin] at hin''
  simp only [Option.some.injEq, Val.ptr.injEq, and_true] at hin''
  subst hin''
  have hold : ∀ j < a', ∃ u : UInt8, inBlk.bytes (0 + j) = .byte u := by
    obtain ⟨nI, aI, hn1, ha1, hc⟩ := hcl
    rw [hb5] at hn1 ha1
    rw [hni] at hn1; cases hn1
    rw [hav] at ha1; cases ha1
    rcases hc with ⟨h0, _⟩ | ⟨o', ho', ho'a, hby⟩
    · omega
    · have e : o' = 0 := gzwa_ofNat_inj14 (by omega) (by omega)
        (by simp only [Val.ptr.injEq, true_and] at ho'; exact ho'.symm)
      subst e; exact hby
  rw [vcStmtListGen_cons_mk]
  dsimp only [gzwaVpB, gzwaVpBlk15, gzwaVprintfTail, gzwriteTU_fn_gzvprintf, annotateCStmt, annotateCStmtAux,
    annotateCStmtListAux, List.drop, List.headD]
  rw [vcStmtGen_expr_mk]
  refine vcExprDiscard_assign_arrow_strmVar h gzww_field_avail rfl rfl (by decide) ?_
  rw [vcExprR_cast_mk, vcExprR_var_mk]
  dsimp only [RegEnv.lookup, List.lookup, String.reduceBEq, ite_bool_true, ite_bool_false, ↓reduceIte]
  rw [vcVarCont_some]
  refine ⟨by decide, List.not_mem_nil, Val.noConfusion, ?_⟩
  refine vcCast_int rfl ?_
  rw [show Sem.ofIntCast IntKind.u32 (valIntNum IntKind.i32 r) = Val.int IntKind.u32 (BitVec.ofInt 32 r.toInt) from rfl,
    BitVec.ofInt_toInt]
  refine StructAt.vc_compound_write_match_at (fd := gzwwAvailFd) (off := 136) rfl hzA gzww_field_avail rfl rfl
    (by vc_field_vals_tac) (fun _ hp => by cases hp) ?_
  refine gzwa_vcBinary_u32_sub rfl rfl ?_
  refine gzww_vcCast_u32_u32 rfl ⟨@vst_int _ _ ⟨rfl⟩ _, fun m6 _ hz6 hmut6 => ?_⟩
  have hmut : MemMutRange m5 m6 gw5.gzBid 144 148 := by
    have e : (Int64.toInt 136).toNat = 136 := by decide
    simp only [e] at hmut6; rw [hb5]; exact hmut6
  have hav6 : readNatField? prog.tags m6 (.ptr gw.gzBid 136) "z_stream_s" "avail_in" = some (a' - r.toNat) := by
    unfold readNatField?
    rw [gzwa_vp_sARF14 hz6 rfl gzww_field_avail (by vc_field_vals_tac)]
    show some (BitVec.ofNat 32 a' - r).toNat = some (a' - r.toNat)
    rw [BitVec.toNat_sub, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hav_lt]
    congr 1; exact gzwa_sub_mod a' r.toNat (by omega) hav_lt
  obtain ⟨_, _, _, hS6'⟩ := gzww_strm_store h (c' := false) F5 hsz' hpos hmut (by decide) (by decide)
    (fun hc => by cases hc)
  have hni6 : readField? prog.tags m6 (.ptr gw.gzBid 136) "z_stream_s" "next_in" = some (.ptr ib 0) := by
    rw [← hb5, hS6' "next_in" _ (by gz_schema_field_tac) (Or.inl (by decide)), hb5]; exact hni
  obtain ⟨F6, hG6, hX6, _⟩ := gzww_strm_store h (c' := true) F5 hsz' hpos hmut (by decide) (by decide)
    (fun _ ib2 blk hib2 hb => by
      rw [hinw] at hib2; cases hib2
      rw [hib'] at hb; cases hb
      exact ⟨_, _, by rw [hb5]; exact hni6, by rw [hb5]; exact hav6,
        Or.inr ⟨0, rfl, by omega, fun j hj => hold j (by omega)⟩⟩)
  rw [hb5] at hG6 hX6
  exact H m6 F6 hav6 hni6 hG6 hX6

/-- Block statement 1, `state->x.pos -= len;`. -/
theorem gzwa_vp_b1 {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState}
    (h : InitLibzAllProps prog gEnv m0 os0) {contracts : ContractEnv}
    {m : Mem} {os : OSState} {gw : GzWitness} {fmtPtr nx : Val} {rv r : BitVec 32} {k : ContPost}
    {m6 : Mem} {os5 : OSState} {gw5 : GzWitness} {sz : Nat} {xPos : Int} {t : AnnStmt} {T : List AnnStmt}
    (F6 : FrozenGzWriteStepPost prog gEnv m0 os0 m os gw m6 os5 gw5) (hb5 : gw5.gzBid = gw.gzBid)
    (hsz : readNatField? prog.tags m6 (.ptr gw.gzBid 0) "gz_state" "size" = some sz) (hpos : 0 < sz)
    (hsk : readIntField? prog.tags m6 (.ptr gw.gzBid 0) "gz_state" "skip" = some 0)
    (hp6 : readIntField? prog.tags m6 (.ptr gw.gzBid 0) "gzFile_s" "pos" = some (xPos + r.toInt)) (hx0 : 0 ≤ xPos)
    (hr0 : 0 < r.toInt)
    (H : ∀ m7, FrozenGzWriteStepPost prog gEnv m0 os0 m os gw m7 os5 gw5 →
      (∀ fld fd, gzStateSchema.field? fld = some fd → 24 ≤ fd.off →
        readField? prog.tags m7 (.ptr gw.gzBid 0) "gz_state" fld = readField? prog.tags m6 (.ptr gw.gzBid 0) "gz_state" fld) →
      (∀ fld fd, zStreamSchema.field? fld = some fd →
        readField? prog.tags m7 (.ptr gw.gzBid 136) "z_stream_s" fld =
          readField? prog.tags m6 (.ptr gw.gzBid 136) "z_stream_s" fld) →
      vcStmtListGen true prog zlibPointerConfig contracts prog.globalEnv (.int .i32) k
        { regs := gzwaVprintfRegsV gw.gzBid fmtPtr nx rv r, stack := [], mem := m7, os := os5 } (t :: T)) :
    vcStmtListGen true prog zlibPointerConfig contracts prog.globalEnv (.int .i32) k
      { regs := gzwaVprintfRegsV gw.gzBid fmtPtr nx rv r, stack := [], mem := m6, os := os5 } (gzwaVpB 1 :: t :: T) := by
  have hok_x := gzFileLayoutOK_of_init h
  have hinv6 := F6.1.2.2.2.2.2.1
  have hmode6 := F6.1.2.2.2.2.2.2.1
  have hgzb6 := hinv6.2.1
  obtain ⟨_, _, ⟨_, _, _, hpath6⟩, _⟩ := id hinv6
  rw [hb5] at hgzb6 hpath6
  obtain ⟨_, hxp_hi, hxv⟩ := readVal_i64_of_readIntField?_schema hok_x rfl (by gz_schema_field_tac) rfl hp6
  have hsx : StructAt prog.tags m6 gw.gzBid 0 gzFileSchema true
      (FieldVals.empty.set "pos" (.int .i64 (BitVec.ofInt 64 (xPos + r.toInt)))) :=
    (by simpa using gzState_x_member (gzState_to_structAt_empty h hgzb6 hpath6) hok_x :
      StructAt prog.tags m6 gw.gzBid 0 gzFileSchema true FieldVals.empty).withField
      (by gz_schema_field_tac) hxv
  have hrb : (BitVec.ofInt 64 r.toInt).toInt = r.toInt := by
    rw [BitVec.toInt_ofInt]
    have h1 := @BitVec.toInt_lt 32 r; have h2 := @BitVec.le_toInt 32 r
    exact Int.bmod_eq_of_le (by simp at h2 ⊢; omega) (by simp at h1 ⊢; omega)
  have hpi : (BitVec.ofInt 64 (xPos + r.toInt)).toInt = xPos + r.toInt := by
    rw [BitVec.toInt_ofInt]; exact Int.bmod_eq_of_le (by omega) (by omega)
  rw [vcStmtListGen_cons_mk]
  dsimp only [gzwaVpB, gzwaVpBlk15, gzwaVprintfTail, gzwriteTU_fn_gzvprintf, annotateCStmt, annotateCStmtAux,
    annotateCStmtListAux, List.drop, List.headD]
  rw [vcStmtGen_expr_mk]
  refine vcExprDiscard_assign_member_arrow_gzFile (fd := gzwwXPosFd) h rfl List.not_mem_nil gzww_field_x_pos rfl ?_
  rw [vcExprR_var_mk]
  dsimp only [RegEnv.lookup, List.lookup, String.reduceBEq, ite_bool_true, ite_bool_false, ↓reduceIte]
  rw [vcVarCont_some]
  refine ⟨by decide, List.not_mem_nil, Val.noConfusion, ?_⟩
  refine StructAt.vc_compound_write_match_at (fd := gzwwXPosFd) (off := 0) rfl hsx gzww_field_x_pos rfl rfl
    (by vc_field_vals_tac) (fun _ hp => by cases hp) ?_
  refine gzwa_vcBinary_i64_sub_i32 rfl (by
    unfold IntKind.inRange IntKind.minVal IntKind.maxVal
    rw [hpi]; simp only [IntKind.signed, IntKind.bits, ↓reduceIte, Bool.and_eq_true, decide_eq_true_eq]
    omega) ?_
  refine vcCast_int rfl ⟨@vst_int _ _ ⟨rfl⟩ _, fun m7 _ hs7 hmut7 => ?_⟩
  have e0 : (Int64.toInt 0).toNat = 0 := by decide
  rw [e0] at hmut7
  have hp7 : readIntField? prog.tags m7 (.ptr gw.gzBid 0) "gzFile_s" "pos" = some xPos := by
    unfold readIntField?
    rw [gzwa_vp_sARF14 hs7 rfl gzww_field_x_pos (by vc_field_vals_tac)]
    simp only [Sem.ofIntCast, valIntNum, IntKind.signed, ↓reduceIte, IntKind.bits, BitVec.ofInt_toInt]
    show some (BitVec.ofInt 64 (xPos + r.toInt) - BitVec.ofInt 64 r.toInt).toInt = some xPos
    rw [BitVec.toInt_sub, hpi, hrb, show xPos + r.toInt - r.toInt = xPos by omega,
      Int.bmod_eq_of_le (by omega) (by omega)]
  have hsz' : readNatField? prog.tags m6 (.ptr gw5.gzBid 0) "gz_state" "size" = some sz := by rw [hb5]; exact hsz
  obtain ⟨ib, inBlk, hinw, hib, _, hcl⟩ := gzww_inClause_of_inv hinv6 hmode6 hsz' hpos
  obtain ⟨F7, hG7, hS7⟩ := gzww_pos_store0 h (c' := true) F6 hsz' hpos (by rw [hb5]; exact hmut7)
    (by rw [hb5]; exact hsk) (by rw [hb5]; exact hp6) (by rw [hb5]; exact hp7) hx0 (by omega)
    (fun _ ib' blk hib' hb => by
      rw [hinw] at hib'; cases hib'; rw [hib] at hb; cases hb; exact hcl)
  rw [hb5] at hG7 hS7
  exact H m7 F7 hG7 hS7

/-- The failure block, from `ret = 1`. -/
theorem gzwa_vp_blk15 {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState}
    (h : InitLibzAllProps prog gEnv m0 os0) (userExt : ExtHandler) {contracts : ContractEnv}
    (hlu_e : contracts "gz_error" = some (gz_errorCoreSpec h userExt).spec.toCallContract)
    {m : Mem} {os : OSState} {gw : GzWitness} {fmtPtr nx : Val} {rv r : BitVec 32} {k : ContPost}
    {m5 : Mem} {os5 : OSState} {gw5 : GzWitness} {ib : BlockId} {sz a' : Nat} {xPos : Int}
    (hinv : GzStateInv prog.tags gEnv m gw)
    (F5 : FrozenGzWriteStepPost prog gEnv m0 os0 m os gw m5 os5 gw5)
    (hsz : readNatField? prog.tags m5 (.ptr gw.gzBid 0) "gz_state" "size" = some sz) (hpos : 0 < sz)
    (hsk : readIntField? prog.tags m5 (.ptr gw.gzBid 0) "gz_state" "skip" = some 0)
    (hp5 : readIntField? prog.tags m5 (.ptr gw.gzBid 0) "gzFile_s" "pos" = some (xPos + r.toInt)) (hx0 : 0 ≤ xPos)
    (hin : readField? prog.tags m5 (.ptr gw.gzBid 0) "gz_state" "in" = some (.ptr ib 0))
    (hni : readField? prog.tags m5 (.ptr gw.gzBid 136) "z_stream_s" "next_in" = some (.ptr ib 0))
    (hav : readNatField? prog.tags m5 (.ptr gw.gzBid 136) "z_stream_s" "avail_in" = some a')
    (hlt : sz < a') (hle : a' ≤ sz + r.toNat) (hr0 : 0 < r.toInt) (hrs : r.toInt < sz)
    (hk : k.onReturn = (fnEntryPost gzwriteTU_fn_gzvprintf (GzwaVprintfPostC prog gEnv m0 os0) m os
      [.ptr gw.gzBid 0, fmtPtr, .vaList true]).onReturn) :
    vcStmtGen true prog zlibPointerConfig contracts prog.globalEnv (.int .i32) k
      { regs := gzwaVprintfRegsV gw.gzBid fmtPtr nx rv r, stack := [], mem := m5, os := os5 } gzwaVpBlk15 := by
  have hb5 : gw5.gzBid = gw.gzBid := F5.1.2.2.2.1
  rw [gzwa_vp_blk15_eq, vcStmtGen_block_cons_mk]
  refine gzwa_vp_b0 h F5 hb5 hsz hpos hin hni hav hlt hle hr0 hrs (fun m6 F6 hav6 hni6 hG6 hX6 => ?_)
  have hsz6 : readNatField? prog.tags m6 (.ptr gw.gzBid 0) "gz_state" "size" = some sz := by
    unfold readNatField? at hsz ⊢; rw [hG6 "size" _ (by gz_schema_field_tac) (by decide)]; exact hsz
  have hsk6 : readIntField? prog.tags m6 (.ptr gw.gzBid 0) "gz_state" "skip" = some 0 := by
    unfold readIntField? at hsk ⊢; rw [hG6 "skip" _ (by gz_schema_field_tac) (by decide)]; exact hsk
  have hin6 : readField? prog.tags m6 (.ptr gw.gzBid 0) "gz_state" "in" = some (.ptr ib 0) := by
    rw [hG6 "in" _ (by gz_schema_field_tac) (by decide)]; exact hin
  have hp6 : readIntField? prog.tags m6 (.ptr gw.gzBid 0) "gzFile_s" "pos" = some (xPos + r.toInt) := by
    unfold readIntField? at hp5 ⊢; rw [hX6 "pos" (Or.inr (Or.inr rfl))]; exact hp5
  refine gzwa_vp_b1 h F6 hb5 hsz6 hpos hsk6 hp6 hx0 hr0 (fun m7 F7 hG7 hS7 => ?_)
  have hrn : (r.toNat : Int) = r.toInt := gzwa_toNat_of_pos14 hr0
  have hrest7 : GzwaRest prog.tags m7 gw.gzBid := by
    refine gzwa_rest_of_vals (sz := sz) (ib := ib) (aI := a' - r.toNat) ?_ ?_ ?_ ?_ (Or.inr ⟨0, rfl, by omega⟩)
    · unfold readNatField? at hsz6 ⊢; rw [hG7 "size" _ (by gz_schema_field_tac) (by decide)]; exact hsz6
    · rw [hG7 "in" _ (by gz_schema_field_tac) (by decide)]; exact hin6
    · rw [hS7 "next_in" _ (by gz_schema_field_tac)]; exact hni6
    · unfold readNatField? at hav6 ⊢; rw [hS7 "avail_in" _ gzww_field_avail]; exact hav6
  exact gzwa_vp_b23 h userExt hlu_e hinv F7 hrest7 hk

/-- Named continuation: `gzvprintf` from `if (state->err && !state->again) return state->err;` on, at a rest point. -/
def GzwaVprintfTail16HypC (prog : Prog) (gEnv : Env) (m0 : Mem) (os0 : OSState) (contracts : ContractEnv) : Prop :=
  ∀ (m : Mem) (os : OSState) (gw : GzWitness) (fmtPtr : Val) (k : ContPost) (m5 : Mem) (os5 : OSState)
    (gw5 : GzWitness) (r : BitVec 32) (nx : Val),
    GzStateInv prog.tags gEnv m gw →
    FrozenGzWriteStepPost prog gEnv m0 os0 m os gw m5 os5 gw5 → GzwaRest prog.tags m5 gw.gzBid →
    k.onReturn = (fnEntryPost gzwriteTU_fn_gzvprintf (GzwaVprintfPostC prog gEnv m0 os0) m os
      [.ptr gw.gzBid 0, fmtPtr, .vaList true]).onReturn →
    vcStmtListGen true prog zlibPointerConfig contracts prog.globalEnv (.int .i32) k
      { regs := gzwaVprintfRegsV gw.gzBid fmtPtr nx 0 r, stack := [], mem := m5, os := os5 }
      (gzwaVprintfTail.drop 16)

def gzwaVpCond15 : CExpr :=
  match gzwaVprintfTail.drop 15 with
  | .ifStmt c _ _ :: _ => c
  | _ => .lit 0

theorem gzwa_vp_split15b :
    gzwaVprintfTail.drop 15 = .ifStmt gzwaVpCond15 gzwaVpBlk15 none :: gzwaVpStmt 16 :: gzwaVprintfTail.drop 17 := by
  dsimp only [gzwaVpCond15, gzwaVpBlk15, gzwaVpStmt, gzwaVprintfTail, gzwriteTU_fn_gzvprintf, annotateCStmt,
    annotateCStmtAux, annotateCStmtListAux, List.drop]

theorem gzwa_vp_split16 : gzwaVprintfTail.drop 16 = gzwaVpStmt 16 :: gzwaVprintfTail.drop 17 := by
  dsimp only [gzwaVpStmt, gzwaVprintfTail, gzwriteTU_fn_gzvprintf, annotateCStmt, annotateCStmtAux,
    annotateCStmtListAux, List.drop]

/-- Statement 15 over an abstract continuation. -/
theorem gzwa_vp_if15 {prog : Prog} {contracts : ContractEnv}
    {k : ContPost} {s : SymState} {gz : BlockId} {fmtPtr nx : Val} {rv r : BitVec 32} {t : AnnStmt}
    {T : List AnnStmt} (hs : s.regs = gzwaVprintfRegsV gz fmtPtr nx rv r) (h01 : rv.toInt = 0 ∨ rv.toInt = 1)
    (H0 : rv = 0 → vcStmtListGen true prog zlibPointerConfig contracts prog.globalEnv (.int .i32) k s (t :: T))
    (H1 : rv = 1 → ∀ k' : ContPost, k'.onReturn = k.onReturn →
      vcStmtGen true prog zlibPointerConfig contracts prog.globalEnv (.int .i32) k' s gzwaVpBlk15) :
    vcStmtListGen true prog zlibPointerConfig contracts prog.globalEnv (.int .i32) k s
      (.ifStmt gzwaVpCond15 gzwaVpBlk15 none :: t :: T) := by
  obtain ⟨regs, stk, mm, oo⟩ := s
  dsimp only at hs; subst hs
  rw [vcStmtListGen_cons_mk, vcStmtGen_ifStmt_none_mk]
  dsimp only [gzwaVpCond15, gzwaVprintfTail, gzwriteTU_fn_gzvprintf, annotateCStmt, annotateCStmtAux,
    annotateCStmtListAux, List.drop]
  rw [vcExprR_var_mk]
  dsimp only [RegEnv.lookup, List.lookup, String.reduceBEq, ite_bool_true, ite_bool_false, ↓reduceIte]
  rw [vcVarCont_some]
  refine ⟨by decide, List.not_mem_nil, Val.noConfusion, ?_⟩
  rcases h01 with h0 | h1
  · have e : rv = 0 := BitVec.eq_of_toInt_eq (by rw [h0]; rfl)
    subst e
    exact vcBranch_int_eq_zero rfl (H0 rfl)
  · have e : rv = 1 := BitVec.eq_of_toInt_eq (by rw [h1]; rfl)
    subst e
    exact vcBranch_int_ne_zero (by decide : (1 : BitVec 32) ≠ 0) (H1 rfl _ rfl)

theorem gzwa_vp_seg15 {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState}
    (h : InitLibzAllProps prog gEnv m0 os0) (userExt : ExtHandler) {contracts : ContractEnv}
    (hlu_e : contracts "gz_error" = some (gz_errorCoreSpec h userExt).spec.toCallContract)
    (H16 : GzwaVprintfTail16HypC prog gEnv m0 os0 contracts) :
    GzwaVprintfTail15HypC prog gEnv m0 os0 contracts := by
  intro m os gw fmtPtr k m5 os5 gw5 sz r xPos rv nx hinv F5 hsz hpos hsk hr0 hrs hp hx0 h01 hR0 hR1 hk
  have H := H16 m os gw fmtPtr k m5 os5 gw5 r nx hinv F5
  clear H16
  rw [gzwa_vp_split15b]
  refine gzwa_vp_if15 rfl h01 (fun e => ?_) (fun e => ?_)
  · subst e
    rw [← gzwa_vp_split16]
    exact H (hR0 rfl) hk
  · subst e
    obtain ⟨ib, a', hin, hni, hav, hlt, hle⟩ := hR1 rfl
    intro k' hk'
    exact gzwa_vp_blk15 h userExt hlu_e hinv F5 hsz hpos hsk hp hx0 hin hni hav hlt hle hr0 hrs (hk'.trans hk)

end Zlib.Proof.GzwriteApi
