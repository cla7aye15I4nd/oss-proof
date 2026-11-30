import Zlib.Proof.Gzwrite.Api.Vprintf.Vprintf12

/-! # `gzvprintf`, segment 15: the `gz_vacate` failure block (`Zlib.Proof.GzwriteApiVprintf13`)

`{ strm->avail_in -= (unsigned)len; state->x.pos -= len; if (state->again) gz_error(…); return state->err; }`
(`gzwa_vp_blk15`), reached with `ret = 1`: `next_in = in`, `size < avail_in' ≤ size + len`, so the subtraction does
not wrap and leaves `avail_in' - len ≤ size` (a rest point); `x.pos` returns to its value before the `+= len`
(`≥ 0`, `gzww_pos_store0`); `gz_error` keeps the rest point (`gzwa_errLit_step`). -/

namespace Zlib.Proof.GzwriteApi
open C99 C99.Sem C99.Proof C99.Proof.VCGen Zlib.Spec Zlib.Gzwrite Zlib.Proof Zlib.Proof.GzlibCore
  Zlib.Proof.GzwriteWr
set_option maxRecDepth 200000

private theorem gzwa_ofNat_inj13 {a b : Nat} (ha : a < 2 ^ 63) (hb : b < 2 ^ 63)
    (h : Int64.ofNat a = Int64.ofNat b) : a = b := by
  have := congrArg Int64.toInt h
  rw [int64_ofNat_toInt_dw ha, int64_ofNat_toInt_dw hb] at this
  omega

private theorem gzwa_toNat_of_pos13 {r : BitVec 32} (hr0 : 0 < r.toInt) : (r.toNat : Int) = r.toInt := by
  have hlt := r.isLt
  rw [BitVec.toInt_eq_toNat_cond] at hr0 ⊢
  by_cases hc : 2 * r.toNat < 2 ^ 32
  · simp only [hc, ↓reduceIte]
  · simp only [hc, ↓reduceIte] at hr0; omega

private theorem gzwa_vp_sARF13 {tags : TypeEnv} {m : Mem} {b : BlockId} {off : Int64}
    {schema : StructSchema} {reqRW : Bool} {vals : FieldVals}
    {st fld : String} {fd : FieldDesc} {v : Val}
    (hs : StructAt tags m b off schema reqRW vals)
    (hty : schema.ty = .structTy st)
    (hf : schema.field? fld = some fd) (hv : vals fld = some v) :
    readField? tags m (.ptr b off) st fld = some v := by
  unfold readField?
  rw [hs.layoutOK.fieldLayout?_some (by rw [hty]) hf]
  exact hs.readField hf hv

theorem gzwa_vcBinary_u32_sub {cfg : PointerConfig} {tags : TypeEnv} {m : Mem} {a b : BitVec 32} {t1 t2 : CTy}
    (ht1 : t1.intKind? = some .u32) (ht2 : t2.intKind? = some .u32) {K : Val → CTy → Prop}
    (hk : K (.int .u32 (a - b)) (.int .u32)) :
    vcBinary cfg tags m .sub (.int .u32 a) t1 (.int .u32 b) t2 K := by
  have hua : IntKind.u32.usualArith IntKind.u32 = .u32 := rfl
  unfold vcBinary; rw [ht1, ht2]; dsimp only [CTy.intKind?, CTy.unqual, ↓reduceDIte, vcIntBinOp, valIntNum, Sem.ofIntCast]
  rw [hua]; simp only [IntKind.signed, IntKind.bits, Bool.false_eq_true, false_implies, ↓reduceIte, true_and]
  exact (show BitVec.ofInt 32 (↑a.toNat) - BitVec.ofInt 32 (↑b.toNat) = a - b by simp) ▸ hk

theorem gzwa_vcBinary_i64_sub_i32 {cfg : PointerConfig} {tags : TypeEnv} {m : Mem} {p : BitVec 64} {r : BitVec 32}
    {t1 : CTy} (ht1 : t1.intKind? = some .i64) (hr : IntKind.i64.inRange (p.toInt - r.toInt) = true)
    {K : Val → CTy → Prop} (hk : K (.int .i64 (p - BitVec.ofInt 64 r.toInt)) (.int .i64)) :
    vcBinary cfg tags m .sub (.int .i64 p) t1 (.int .i32 r) (.int .i32) K := by
  have hua : IntKind.i64.usualArith IntKind.i32 = .i64 := rfl
  have hb : (BitVec.ofInt 64 r.toInt).toInt = r.toInt := by
    rw [BitVec.toInt_ofInt]
    have h1 := @BitVec.toInt_lt 32 r; have h2 := @BitVec.le_toInt 32 r
    exact Int.bmod_eq_of_le (by simp at h2 ⊢; omega) (by simp at h1 ⊢; omega)
  unfold vcBinary; rw [ht1]; dsimp only [CTy.intKind?, CTy.unqual, ↓reduceDIte, vcIntBinOp, valIntNum, Sem.ofIntCast]
  rw [hua]
  simp only [IntKind.signed, IntKind.bits, ↓reduceIte, BitVec.ofInt_toInt, hb]
  exact ⟨fun _ => hr, hk⟩

/-- `return state->err;` with the `ret` register set. -/
theorem gzwa_vp_ret_errV {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState}
    (h : InitLibzAllProps prog gEnv m0 os0) {contracts : ContractEnv}
    {m : Mem} {os : OSState} {gw : GzWitness} {fmtPtr nx : Val} {rv r : BitVec 32} {k : ContPost} {m4 : Mem}
    {os4 : OSState} {gw4 : GzWitness} (hinv0 : GzStateInv prog.tags gEnv m gw)
    (F : FrozenGzWriteStepPost prog gEnv m0 os0 m os gw m4 os4 gw4)
    (hR : GzwaRest prog.tags m gw.gzBid → GzwaRest prog.tags m4 gw.gzBid)
    (hk : k.onReturn = (fnEntryPost gzwriteTU_fn_gzvprintf (GzwaVprintfPostC prog gEnv m0 os0) m os
      [.ptr gw.gzBid 0, fmtPtr, .vaList true]).onReturn) :
    vcStmtGen true prog zlibPointerConfig contracts prog.globalEnv (.int .i32) k
      { regs := gzwaVprintfRegsV gw.gzBid fmtPtr nx rv r, stack := [], mem := m4, os := os4 }
      (.returnStmt (some (.arrow (.var "state") "err"))) := by
  have hfs : ∀ mm : Mem, mm.freeStack [] = mm := fun mm => by cases mm; simp [Mem.freeStack]
  have hbid4 : gw4.gzBid = gw.gzBid := F.1.2.2.2.1
  have hinv4 := F.1.2.2.2.2.2.1
  rcases hinv4 with ⟨_, hgz_blk, ⟨_, _, _, hpath_f⟩, _, _, _, _, _, _, _, _, _, _, _, err, _, _,
    _, _, _, _, _, _, _, _, _, _, f11, _, _, _⟩
  rw [hbid4] at hgz_blk hpath_f f11
  have hok_g := gzStateLayoutOK_of_init h
  have hsat : StructAt prog.tags m4 gw.gzBid 0 gzStateSchema true
      (FieldVals.empty.set "err" (.int .i32 (BitVec.ofInt 32 err))) :=
    (gzState_to_structAt_empty h hgz_blk hpath_f).withField (by gz_schema_field_tac)
      (readVal_i32_of_readIntField?_schema hok_g rfl (by gz_schema_field_tac) rfl f11).2.2
  rw [vcStmtGen_returnStmt_some_mk]
  gz_read h, hsat, "err"
  refine vcReturn_int rfl ?_
  dsimp only [SymState.exitFn, List.map]; rw [hk, hfs]
  exact gzwa_vprintfPost_of_step hinv0 F hR

/-- The block of statement 15 and its statements. -/
def gzwaVpBlk15 : AnnStmt :=
  match gzwaVprintfTail.drop 15 with
  | .ifStmt _ t _ :: _ => t
  | _ => .nop

def gzwaVpB (i : Nat) : AnnStmt :=
  match gzwaVpBlk15 with
  | .block ss => (ss.drop i).headD .nop
  | _ => .nop

theorem gzwa_vp_blk15_eq : gzwaVpBlk15 = .block [gzwaVpB 0, gzwaVpB 1, gzwaVpB 2, gzwaVpB 3] := by
  dsimp only [gzwaVpB, gzwaVpBlk15, gzwaVprintfTail, gzwriteTU_fn_gzvprintf, annotateCStmt, annotateCStmtAux,
    annotateCStmtListAux, List.drop, List.headD]

/-- Statements 3–4 of the block: `if (state->again) gz_error(state, Z_BUF_ERROR, "…"); return state->err;`, at a
rest point. -/
theorem gzwa_vp_b23 {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState}
    (h : InitLibzAllProps prog gEnv m0 os0) (userExt : ExtHandler) {contracts : ContractEnv}
    (hlu_e : contracts "gz_error" = some (gz_errorCoreSpec h userExt).spec.toCallContract)
    {m : Mem} {os : OSState} {gw : GzWitness} {fmtPtr nx : Val} {rv r : BitVec 32} {k : ContPost}
    {m7 : Mem} {os7 : OSState} {gw7 : GzWitness} (hinv : GzStateInv prog.tags gEnv m gw)
    (F7 : FrozenGzWriteStepPost prog gEnv m0 os0 m os gw m7 os7 gw7) (hrest7 : GzwaRest prog.tags m7 gw.gzBid)
    (hk : k.onReturn = (fnEntryPost gzwriteTU_fn_gzvprintf (GzwaVprintfPostC prog gEnv m0 os0) m os
      [.ptr gw.gzBid 0, fmtPtr, .vaList true]).onReturn) :
    vcStmtListGen true prog zlibPointerConfig contracts prog.globalEnv (.int .i32) k
      { regs := gzwaVprintfRegsV gw.gzBid fmtPtr nx rv r, stack := [], mem := m7, os := os7 }
      [gzwaVpB 2, gzwaVpB 3] := by
  have hb7 : gw7.gzBid = gw.gzBid := F7.1.2.2.2.1
  have hstep7 : GzWriteStepPre prog gEnv m0 os0 m7 os7 gw7 := gzww_pre_of_post F7.1
  have hinv7 := F7.1.2.2.2.2.2.1
  rcases id hinv7 with ⟨_, hgz_blk, ⟨_, _, _, hpath_f⟩, _, _, _, _, _, _, again, _, _, _, _, _, _, _,
    _, _, _, _, _, f6, _, _, _, _, _, _, _, _⟩
  rw [hb7] at hgz_blk hpath_f f6
  have hok_g := gzStateLayoutOK_of_init h
  have hsat : StructAt prog.tags m7 gw.gzBid 0 gzStateSchema true
      (FieldVals.empty.set "again" (.int .i32 (BitVec.ofInt 32 again))) :=
    (gzState_to_structAt_empty h hgz_blk hpath_f).withField (by gz_schema_field_tac)
      (readVal_i32_of_readIntField?_schema hok_g rfl (by gz_schema_field_tac) rfl f6).2.2
  rw [vcStmtListGen_cons_mk]
  dsimp only [gzwaVpB, gzwaVpBlk15, gzwaVprintfTail, gzwriteTU_fn_gzvprintf, annotateCStmt, annotateCStmtAux,
    annotateCStmtListAux, List.drop, List.headD]
  rw [vcStmtGen_ifStmt_none_mk]
  gz_read h, hsat, "again"
  by_cases hz : BitVec.ofInt 32 again = 0
  · rw [hz]
    refine vcBranch_int_eq_zero rfl ?_
    dsimp only
    rw [vcStmtListGen_singleton_mk]
    exact gzwa_vp_ret_errV h hinv F7 (fun _ => hrest7) hk
  refine vcBranch_int_ne_zero hz ?_
  rw [vcStmtGen_expr_mk, vcExprDiscard_call_mk, vcExprR_call_mk]
  unfold vcExprR
  dsimp only [RegEnv.lookup, List.lookup, CTy.unqual, String.reduceBEq, ↓reduceIte]
  refine vcVarCont_fnProto h (by decide) (by decide) h.prog_fnProtos_gz_error ?_
  (try dsimp only [CTy.unqual]); rw [hlu_e]
  refine ⟨(gz_errorCoreSpec h userExt).sym_eq, (gz_errorCoreSpec h userExt).retTy_eq.symm,
    by rw [(gz_errorCoreSpec h userExt).paramTys_eq], (gz_errorCoreSpec h userExt).variadic_eq.symm, ?_⟩
  rw [vcCallArgs_cons_mk, vcExprR_var_mk]
  dsimp only [RegEnv.lookup, List.lookup, String.reduceBEq, ite_bool_true, ite_bool_false, ↓reduceIte]
  rw [vcVarCont_some]
  refine ⟨by decide, List.not_mem_nil, Val.noConfusion, ?_⟩
  rw [vcCallArgs_cons_mk]
  refine vcExprR_neg_lit_paren (by decide) (by decide) (by decide) (by decide) ?_
  rw [vcCallArgs_cons_mk, vcExprR_strLit_mk]
  unfold vcStrLit
  refine ⟨by decide, fun sb hle base => ?_⟩
  try dsimp only
  rw [vcCallArgs_nil_mk]
  dsimp only [List.nil_append, List.cons_append, CTy.decay]
  rw [gzwa_coerce_gz_error h userExt gw.gzBid sb]
  dsimp only
  rw [(gz_errorCoreSpec h userExt).pre_eq]
  obtain ⟨Hpre, Hpost⟩ := gzwa_errLit_step h hstep7 (ev := BitVec.ofInt 32 (-5)) (by decide) (by decide)
    "stalled write on gzprintf" (by decide) (by decide) sb hle base
  refine ⟨by rw [← hb7]; exact Hpre, fun rv' m8 os8 hpo => ?_⟩
  rw [(gz_errorCoreSpec h userExt).post_eq] at hpo
  obtain ⟨hos8, nm, F8, _, hR8⟩ := Hpost rv' m8 os8 (by rw [hb7]; exact hpo)
  subst os8
  have Ff := gzw_frozenStepPost_trans F7 F8
  try dsimp only
  rw [vcStmtListGen_singleton_mk]
  exact gzwa_vp_ret_errV h hinv Ff (fun _ => by
    have := hR8 (by rw [hb7]; exact hrest7)
    first | exact this | (rw [hb7] at this; exact this)) hk

end Zlib.Proof.GzwriteApi
