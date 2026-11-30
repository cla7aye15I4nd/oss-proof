import Zlib.Proof.Gzwrite.Api.Vprintf.Vprintf10a

/-! # `gzvprintf`, segment 11 (`Zlib.Proof.GzwriteApiVprintf10`)

`if (GZ_OFF_MAX - state->x.pos < len) { gz_error(state, Z_DATA_ERROR, "position overflow"); return state->err; }`
(`gzwa_vp_seg11`): `x.pos ≥ 0` (write branch of the invariant), so the subtraction does not overflow; the error exit
keeps the rest point (`gzwa_errLit_step`).  Continuation `GzwaVprintfTail12HypC` with `len ≤ GZ_OFF_MAX - x.pos`. -/

namespace Zlib.Proof.GzwriteApi
open C99 C99.Sem C99.Proof C99.Proof.VCGen Zlib.Spec Zlib.Gzwrite Zlib.Proof Zlib.Proof.GzlibCore
  Zlib.Proof.GzwriteWr
set_option maxRecDepth 200000

private theorem gzwa_vp_lt_i64_i32 {cfg : PointerConfig} {tags : TypeEnv} {m : Mem} {a : BitVec 64} {b : BitVec 32}
    {t1 : CTy} (ht1 : t1.intKind? = some .i64) {K : Val → CTy → Prop}
    (hk : K (.int .i32 (if Sem.cmpOrd .lt a.toInt b.toInt then 1 else 0)) (.int .i32)) :
    vcBinary cfg tags m .lt (.int .i64 a) t1 (.int .i32 b) (.int .i32) K := by
  have hua : IntKind.i64.usualArith IntKind.i32 = .i64 := rfl
  have hb : (BitVec.ofInt 64 b.toInt).toInt = b.toInt := by
    rw [BitVec.toInt_ofInt]
    have h1 := @BitVec.toInt_lt 32 b; have h2 := @BitVec.le_toInt 32 b
    exact Int.bmod_eq_of_le (by simp at h2 ⊢; omega) (by simp at h1 ⊢; omega)
  unfold vcBinary; rw [ht1]; dsimp only [CTy.intKind?, CTy.unqual, ↓reduceDIte, vcIntBinOp, valIntNum, Sem.ofIntCast]
  rw [hua]
  simp only [IntKind.signed, IntKind.bits, ↓reduceIte, BitVec.ofInt_toInt, hb]
  exact ⟨trivial, hk⟩

/-- The condition of statement 11. -/
def gzwaVpCond11 : CExpr :=
  match gzwaVprintfTail.drop 11 with
  | .ifStmt c _ _ :: _ => c
  | _ => .lit 0

theorem gzwa_vp_split11 :
    gzwaVprintfTail.drop 11 = .ifStmt gzwaVpCond11 gzwaVpOvfBlk none :: gzwaVprintfTail.drop 12 := by
  dsimp only [gzwaVpCond11, gzwaVpOvfBlk, gzwaVprintfTail, gzwriteTU_fn_gzvprintf, annotateCStmt, annotateCStmtAux,
    annotateCStmtListAux, List.drop]

/-- Named continuation: `gzvprintf` from `strm->avail_in += (unsigned)len;` on, with `len ≤ GZ_OFF_MAX - x.pos`. -/
def GzwaVprintfTail12HypC (prog : Prog) (gEnv : Env) (m0 : Mem) (os0 : OSState) (contracts : ContractEnv) : Prop :=
  ∀ (m : Mem) (os : OSState) (gw : GzWitness) (fmtPtr : Val) (k : ContPost) (m2 : Mem) (os2 : OSState)
    (gw2 : GzWitness) (ib : BlockId) (blk2 : Block) (sz o a : Nat) (r : BitVec 32) (xPos : Int),
    GzStateInv prog.tags gEnv m gw →
    FrozenGzWriteStepPost prog gEnv m0 os0 m os gw m2 os2 gw2 → gw2.in? = some ib →
    m2.blocks ib = some blk2 → 2 * sz ≤ blk2.size →
    (∀ j < sz, ∃ u : UInt8, blk2.bytes (o + a + j) = .byte u) →
    readNatField? prog.tags m2 (.ptr gw.gzBid 0) "gz_state" "size" = some sz → 0 < sz →
    readField? prog.tags m2 (.ptr gw.gzBid 0) "gz_state" "in" = some (.ptr ib 0) →
    readNatField? prog.tags m2 (.ptr gw.gzBid 136) "z_stream_s" "avail_in" = some a →
    readField? prog.tags m2 (.ptr gw.gzBid 136) "z_stream_s" "next_in" = some (.ptr ib (Int64.ofNat o)) →
    o + a ≤ sz →
    readIntField? prog.tags m2 (.ptr gw.gzBid 0) "gz_state" "skip" = some 0 →
    0 < r.toInt → r.toInt < sz →
    readIntField? prog.tags m2 (.ptr gw.gzBid 0) "gzFile_s" "pos" = some xPos → 0 ≤ xPos →
    r.toInt ≤ 2 ^ 63 - 1 - xPos →
    k.onReturn = (fnEntryPost gzwriteTU_fn_gzvprintf (GzwaVprintfPostC prog gEnv m0 os0) m os
      [.ptr gw.gzBid 0, fmtPtr, .vaList true]).onReturn →
    vcStmtListGen true prog zlibPointerConfig contracts prog.globalEnv (.int .i32) k
      { regs := gzwaVprintfRegsL gw.gzBid fmtPtr (.ptr ib (Int64.ofNat (o + a))) r, stack := [], mem := m2, os := os2 }
      (gzwaVprintfTail.drop 12)

/-- Statement 11 over an abstract continuation. -/
theorem gzwa_vp_if11 {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState}
    (h : InitLibzAllProps prog gEnv m0 os0) (userExt : ExtHandler) {contracts : ContractEnv}
    (hlu_e : contracts "gz_error" = some (gz_errorCoreSpec h userExt).spec.toCallContract)
    {m : Mem} {os : OSState} {gw : GzWitness} {fmtPtr nx : Val} {r : BitVec 32} {k : ContPost}
    {m2 : Mem} {os2 : OSState} {gw2 : GzWitness} {xPos : Int} {t1 : AnnStmt} {T1 : List AnnStmt}
    (hinv : GzStateInv prog.tags gEnv m gw)
    (F2 : FrozenGzWriteStepPost prog gEnv m0 os0 m os gw m2 os2 gw2) (hrest2 : GzwaRest prog.tags m2 gw.gzBid)
    (hk : k.onReturn = (fnEntryPost gzwriteTU_fn_gzvprintf (GzwaVprintfPostC prog gEnv m0 os0) m os
      [.ptr gw.gzBid 0, fmtPtr, .vaList true]).onReturn)
    (hsx : StructAt prog.tags m2 gw.gzBid 0 gzFileSchema true
      (FieldVals.empty.set "pos" (.int .i64 (BitVec.ofInt 64 xPos))))
    (hx0 : 0 ≤ xPos) (hxh : xPos < 2 ^ 63)
    (HT : r.toInt ≤ 2 ^ 63 - 1 - xPos →
      vcStmtListGen true prog zlibPointerConfig contracts prog.globalEnv (.int .i32) k
        { regs := gzwaVprintfRegsL gw.gzBid fmtPtr nx r, stack := [], mem := m2, os := os2 } (t1 :: T1)) :
    vcStmtListGen true prog zlibPointerConfig contracts prog.globalEnv (.int .i32) k
      { regs := gzwaVprintfRegsL gw.gzBid fmtPtr nx r, stack := [], mem := m2, os := os2 }
      (.ifStmt gzwaVpCond11 gzwaVpOvfBlk none :: t1 :: T1) := by
  have hpi : (BitVec.ofInt 64 xPos).toInt = xPos := by
    rw [BitVec.toInt_ofInt]; exact Int.bmod_eq_of_le (by omega) (by omega)
  have hmax_i : (BitVec.ofInt 64 (2 ^ 63 - 1)).toInt = 2 ^ 63 - 1 := by decide
  have hsub : (BitVec.ofInt 64 (2 ^ 63 - 1) - BitVec.ofInt 64 xPos).toInt = 2 ^ 63 - 1 - xPos := by
    rw [BitVec.toInt_sub, hmax_i, hpi]; exact Int.bmod_eq_of_le (by omega) (by omega)
  rw [vcStmtListGen_cons_mk, vcStmtGen_ifStmt_none_mk]
  dsimp only [gzwaVpCond11, gzwaVprintfTail, gzwriteTU_fn_gzvprintf, annotateCStmt,
    annotateCStmtAux, annotateCStmtListAux, List.drop]
  rw [vcExprR_binary_mk, vcExprR_binary_mk]
  refine vcExprR_gz_off_max ?_
  refine vcExprR_member_arrow_gzFile h rfl (by decide) hsx (by gz_schema_field_tac : gzFileSchema.field? "pos" = some _)
    (by decide) (fun _ hp => by cases hp) (by vc_field_vals_tac) ?_
  refine vcBinary_i64_sub rfl rfl (by unfold IntKind.inRange IntKind.minVal IntKind.maxVal; rw [hmax_i, hpi]; simp only [IntKind.signed, IntKind.bits, ↓reduceIte, Bool.and_eq_true, decide_eq_true_eq]; omega) ?_
  rw [vcExprR_var_mk]
  dsimp only [RegEnv.lookup, List.lookup, String.reduceBEq, ite_bool_true, ite_bool_false, ↓reduceIte]
  rw [vcVarCont_some]
  refine ⟨by decide, List.not_mem_nil, Val.noConfusion, ?_⟩
  refine gzwa_vp_lt_i64_i32 rfl ?_
  rw [hsub]
  by_cases hov : 2 ^ 63 - 1 - xPos < r.toInt
  · have hc : Sem.cmpOrd .lt (2 ^ 63 - 1 - xPos) r.toInt = true := by
      simp only [Sem.cmpOrd, decide_eq_true_eq]; exact hov
    rw [hc]
    refine vcBranch_int_ne_zero (by decide) ?_
    exact gzwa_vp_ovf h userExt hlu_e hinv F2 hrest2 hk
  · have hc : Sem.cmpOrd .lt (2 ^ 63 - 1 - xPos) r.toInt = false := by
      simp only [Sem.cmpOrd, decide_eq_false_iff_not]; exact hov
    rw [hc]
    refine vcBranch_int_eq_zero rfl ?_
    exact HT (by omega)

theorem gzwa_vp_seg11 {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState}
    (h : InitLibzAllProps prog gEnv m0 os0) (userExt : ExtHandler) {contracts : ContractEnv}
    (hlu_e : contracts "gz_error" = some (gz_errorCoreSpec h userExt).spec.toCallContract)
    (H12 : GzwaVprintfTail12HypC prog gEnv m0 os0 contracts) :
    GzwaVprintfTail11HypC prog gEnv m0 os0 contracts := by
  intro m os gw fmtPtr k m2 os2 gw2 ib blk2 sz o a r hinv F2 hinw hb2 h2sz hbytes hsz hpos hin hav hni hoa hsk
    hr0 hrs hk
  have hrest2 : GzwaRest prog.tags m2 gw.gzBid :=
    gzwa_rest_of_vals hsz hin hni hav (Or.inr ⟨o, rfl, hoa⟩)
  have hb2' : gw2.gzBid = gw.gzBid := F2.1.2.2.2.1
  have hinv2 := F2.1.2.2.2.2.2.1
  have hmode2 := F2.1.2.2.2.2.2.2.1
  rcases id hinv2 with ⟨_, hgz_blk, ⟨_, _, _, hpath_f⟩, _, mode, _, _, _, _, _, _, _, _, _, _, xHave, xPos,
    f1, _, _, _, _, _, _, _, _, _, _, f12, f13, _, _, _, _, _, _, _, _, _, hxpos, _⟩
  rw [hb2'] at hgz_blk hpath_f f1 f12 f13
  rw [hb2'] at hmode2
  have hm : mode = 31153 := by rw [hmode2] at f1; cases f1; rfl
  have hx0 : 0 ≤ xPos := hxpos hm
  have hok_x := gzFileLayoutOK_of_init h
  have hsat := gzState_to_structAt_empty h hgz_blk hpath_f
  have hsx : StructAt prog.tags m2 gw.gzBid 0 gzFileSchema true
      (FieldVals.empty.set "pos" (.int .i64 (BitVec.ofInt 64 xPos))) :=
    (by simpa using gzState_x_member hsat hok_x : StructAt prog.tags m2 gw.gzBid 0 gzFileSchema true FieldVals.empty).withField
      (by gz_schema_field_tac) (readVal_i64_of_readIntField?_schema hok_x rfl (by gz_schema_field_tac) rfl f13).2.2
  obtain ⟨_, hxp_hi, -⟩ := readVal_i64_of_readIntField?_schema hok_x rfl (by gz_schema_field_tac) rfl f13
  have HT := fun hle => H12 m os gw fmtPtr k m2 os2 gw2 ib blk2 sz o a r xPos hinv F2 hinw hb2 h2sz hbytes hsz hpos
    hin hav hni hoa hsk hr0 hrs f13 hx0 hle hk
  clear H12 hsat hgz_blk hpath_f
  rw [gzwa_vp_split11]
  generalize hT : gzwaVprintfTail.drop 12 = T at HT ⊢
  obtain ⟨t1, T1, rfl⟩ : ∃ t1 T1, T = t1 :: T1 := by
    rw [← hT]; dsimp only [gzwaVprintfTail, gzwriteTU_fn_gzvprintf, annotateCStmt, annotateCStmtAux,
      annotateCStmtListAux, List.drop]; exact ⟨_, _, rfl⟩
  exact gzwa_vp_if11 h userExt hlu_e hinv F2 hrest2 hk hsx hx0 hxp_hi HT

end Zlib.Proof.GzwriteApi
