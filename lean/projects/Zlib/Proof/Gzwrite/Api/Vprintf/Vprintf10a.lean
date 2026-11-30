import Zlib.Proof.Gzwrite.Api.Vprintf.Vprintf9
import Zlib.Proof.Gzwrite.Wr.Room

/-! # `gzvprintf`, segment 11a: the overflow exit (`Zlib.Proof.GzwriteApiVprintf10a`)

`if (GZ_OFF_MAX - state->x.pos < len) { gz_error(state, Z_DATA_ERROR, "position overflow"); return state->err; }`
(`gzwa_vp_seg11`): `x.pos ≥ 0` (write branch of the invariant), so the subtraction does not overflow; the error exit
keeps the rest point (`gzwa_errLit_step`).  Continuation `GzwaVprintfTail12HypC` with `len ≤ GZ_OFF_MAX - x.pos`. -/

namespace Zlib.Proof.GzwriteApi
open C99 C99.Sem C99.Proof C99.Proof.VCGen Zlib.Spec Zlib.Gzwrite Zlib.Proof Zlib.Proof.GzlibCore
  Zlib.Proof.GzwriteWr
set_option maxRecDepth 200000

theorem gzwa_vp_ret_errL {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState}
    (h : InitLibzAllProps prog gEnv m0 os0) {contracts : ContractEnv}
    {m : Mem} {os : OSState} {gw : GzWitness} {fmtPtr nx : Val} {r : BitVec 32} {k : ContPost} {m4 : Mem}
    {os4 : OSState} {gw4 : GzWitness} (hinv0 : GzStateInv prog.tags gEnv m gw)
    (F : FrozenGzWriteStepPost prog gEnv m0 os0 m os gw m4 os4 gw4)
    (hR : GzwaRest prog.tags m gw.gzBid → GzwaRest prog.tags m4 gw.gzBid)
    (hk : k.onReturn = (fnEntryPost gzwriteTU_fn_gzvprintf (GzwaVprintfPostC prog gEnv m0 os0) m os
      [.ptr gw.gzBid 0, fmtPtr, .vaList true]).onReturn) :
    vcStmtGen true prog zlibPointerConfig contracts prog.globalEnv (.int .i32) k
      { regs := gzwaVprintfRegsL gw.gzBid fmtPtr nx r, stack := [], mem := m4, os := os4 }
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

/-- The `position overflow` block of segment 11. -/
def gzwaVpOvfBlk : AnnStmt :=
  match gzwaVprintfTail.drop 11 with
  | .ifStmt _ t _ :: _ => t
  | _ => .nop

theorem gzwa_vp_ovf {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState}
    (h : InitLibzAllProps prog gEnv m0 os0) (userExt : ExtHandler) {contracts : ContractEnv}
    (hlu_e : contracts "gz_error" = some (gz_errorCoreSpec h userExt).spec.toCallContract)
    {m : Mem} {os : OSState} {gw : GzWitness} {fmtPtr nx : Val} {r : BitVec 32} {k : ContPost}
    {m2 : Mem} {os2 : OSState} {gw2 : GzWitness} (hinv : GzStateInv prog.tags gEnv m gw)
    (F2 : FrozenGzWriteStepPost prog gEnv m0 os0 m os gw m2 os2 gw2) (hrest2 : GzwaRest prog.tags m2 gw.gzBid)
    (hk : k.onReturn = (fnEntryPost gzwriteTU_fn_gzvprintf (GzwaVprintfPostC prog gEnv m0 os0) m os
      [.ptr gw.gzBid 0, fmtPtr, .vaList true]).onReturn) :
    vcStmtGen true prog zlibPointerConfig contracts prog.globalEnv (.int .i32) k
      { regs := gzwaVprintfRegsL gw.gzBid fmtPtr nx r, stack := [], mem := m2, os := os2 } gzwaVpOvfBlk := by
  have hb2' : gw2.gzBid = gw.gzBid := F2.1.2.2.2.1
  have hstep2 : GzWriteStepPre prog gEnv m0 os0 m2 os2 gw2 := gzww_pre_of_post F2.1
  dsimp only [gzwaVpOvfBlk, gzwaVprintfTail, gzwriteTU_fn_gzvprintf, annotateCStmt, annotateCStmtAux,
    annotateCStmtListAux, List.drop]
  rw [vcStmtGen_block_cons_mk, vcStmtListGen_cons_mk, vcStmtGen_expr_mk, vcExprDiscard_call_mk, vcExprR_call_mk]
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
  obtain ⟨Hpre, Hpost⟩ := gzwa_errLit_step h hstep2 (ev := BitVec.ofInt 32 (-3)) (by decide) (by decide)
    "position overflow" (by decide) (by decide) sb hle base
  refine ⟨by rw [← hb2']; exact Hpre, fun rv m4 os4 hpo => ?_⟩
  rw [(gz_errorCoreSpec h userExt).post_eq] at hpo
  obtain ⟨hos4, nm, F4, _, hR4⟩ := Hpost rv m4 os4 (by rw [hb2']; exact hpo)
  subst os4
  have Ff := gzw_frozenStepPost_trans F2 F4
  try dsimp only
  rw [vcStmtListGen_singleton_mk]
  exact gzwa_vp_ret_errL h hinv Ff (fun _ => by
    have := hR4 (by rw [hb2']; exact hrest2)
    first | exact this | (rw [hb2'] at this; exact this)) hk

end Zlib.Proof.GzwriteApi
