import Zlib.Proof.Gzwrite.Api.Vprintf.Vprintf14

/-! # `gzvprintf`, segments 16–17 and the closed body (`Zlib.Proof.GzwriteApiVprintf15`)

`if (state->err && !state->again) return state->err; return len;` at a rest point (`gzwa_vp_seg16`), and the body
of `gzvprintf` against `GzwaVprintfPreC` / `GzwaVprintfPostC` with no remaining continuation
(`gzwa_vprintf_vcClosed`). -/

namespace Zlib.Proof.GzwriteApi
open C99 C99.Sem C99.Proof C99.Proof.VCGen Zlib.Spec Zlib.Gzwrite Zlib.Proof Zlib.Proof.GzlibCore
  Zlib.Proof.GzwriteWr
set_option maxRecDepth 200000

theorem gzwa_vp_split16b : gzwaVprintfTail.drop 16 = [gzwaVpStmt 16, gzwaVpStmt 17] := by
  dsimp only [gzwaVpStmt, gzwaVprintfTail, gzwriteTU_fn_gzvprintf, annotateCStmt, annotateCStmtAux,
    annotateCStmtListAux, List.drop]

/-- `return len;` at a rest point. -/
theorem gzwa_vp_ret_len {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState} {contracts : ContractEnv}
    {m : Mem} {os : OSState} {gw : GzWitness} {fmtPtr nx : Val} {rv r : BitVec 32} {k : ContPost} {m5 : Mem}
    {os5 : OSState} {gw5 : GzWitness} (hinv0 : GzStateInv prog.tags gEnv m gw)
    (F : FrozenGzWriteStepPost prog gEnv m0 os0 m os gw m5 os5 gw5) (hrest : GzwaRest prog.tags m5 gw.gzBid)
    (hk : k.onReturn = (fnEntryPost gzwriteTU_fn_gzvprintf (GzwaVprintfPostC prog gEnv m0 os0) m os
      [.ptr gw.gzBid 0, fmtPtr, .vaList true]).onReturn) :
    vcStmtGen true prog zlibPointerConfig contracts prog.globalEnv (.int .i32) k
      { regs := gzwaVprintfRegsV gw.gzBid fmtPtr nx rv r, stack := [], mem := m5, os := os5 }
      (.returnStmt (some (.var "len"))) := by
  have hfs : ∀ mm : Mem, mm.freeStack [] = mm := fun mm => by cases mm; simp [Mem.freeStack]
  rw [vcStmtGen_returnStmt_some_mk, vcExprR_var_mk]
  dsimp only [RegEnv.lookup, List.lookup, String.reduceBEq, ite_bool_true, ite_bool_false, ↓reduceIte]
  rw [vcVarCont_some]
  refine ⟨by decide, List.not_mem_nil, Val.noConfusion, ?_⟩
  refine vcReturn_int rfl ?_
  dsimp only [SymState.exitFn, List.map]; rw [hk, hfs]
  exact gzwa_vprintfPost_of_step hinv0 F (fun _ => hrest)

theorem gzwa_vp_s1617 {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState}
    (h : InitLibzAllProps prog gEnv m0 os0) {contracts : ContractEnv}
    {m : Mem} {os : OSState} {gw : GzWitness} {fmtPtr nx : Val} {rv r : BitVec 32} {k : ContPost} {m5 : Mem}
    {os5 : OSState} {gw5 : GzWitness} (hinv : GzStateInv prog.tags gEnv m gw)
    (F : FrozenGzWriteStepPost prog gEnv m0 os0 m os gw m5 os5 gw5) (hrest : GzwaRest prog.tags m5 gw.gzBid)
    (hk : k.onReturn = (fnEntryPost gzwriteTU_fn_gzvprintf (GzwaVprintfPostC prog gEnv m0 os0) m os
      [.ptr gw.gzBid 0, fmtPtr, .vaList true]).onReturn) :
    vcStmtListGen true prog zlibPointerConfig contracts prog.globalEnv (.int .i32) k
      { regs := gzwaVprintfRegsV gw.gzBid fmtPtr nx rv r, stack := [], mem := m5, os := os5 }
      [gzwaVpStmt 16, gzwaVpStmt 17] := by
  have hb5 : gw5.gzBid = gw.gzBid := F.1.2.2.2.1
  have hinv5 := F.1.2.2.2.2.2.1
  rcases id hinv5 with ⟨_, hgz_blk, ⟨_, _, _, hpath_f⟩, _, _, _, _, _, _, again, _, _, _, _, err, _, _,
    _, _, _, _, _, f6, _, _, _, _, f11, _, _, _⟩
  rw [hb5] at hgz_blk hpath_f f6 f11
  have hok_g := gzStateLayoutOK_of_init h
  have hsat : StructAt prog.tags m5 gw.gzBid 0 gzStateSchema true
      ((FieldVals.empty.set "err" (.int .i32 (BitVec.ofInt 32 err))).set "again" (.int .i32 (BitVec.ofInt 32 again))) :=
    ((gzState_to_structAt_empty h hgz_blk hpath_f).withField (by gz_schema_field_tac)
      (readVal_i32_of_readIntField?_schema hok_g rfl (by gz_schema_field_tac) rfl f11).2.2).withField
      (by gz_schema_field_tac) (readVal_i32_of_readIntField?_schema hok_g rfl (by gz_schema_field_tac) rfl f6).2.2
  rw [vcStmtListGen_cons_mk]
  dsimp only [gzwaVpStmt, gzwaVprintfTail, gzwriteTU_fn_gzvprintf, annotateCStmt, annotateCStmtAux,
    annotateCStmtListAux, List.drop]
  rw [vcStmtGen_ifStmt_none_mk, vcExprR_logAnd_mk]
  gz_read h, hsat, "err"
  by_cases he : BitVec.ofInt 32 err = 0
  · rw [he]
    refine vcBranch_int_eq_zero rfl ?_
    refine vcBranch_int_eq_zero rfl ?_
    try dsimp only
    rw [vcStmtListGen_singleton_mk]
    exact gzwa_vp_ret_len hinv F hrest hk
  refine vcBranch_int_ne_zero he ?_
  rw [vcExprR_unary_mk]
  gz_read h, hsat, "again"
  refine (vcUnary_int_mk .logNot .i32 (BitVec.ofInt 32 again) _).mpr ⟨trivial, ?_⟩
  dsimp only [vcUnBody]
  split
  · refine vcBranch_int_ne_zero (by decide) ?_
    refine vcBranch_int_ne_zero (by decide) ?_
    exact gzwa_vp_ret_errV h hinv F (fun _ => hrest) hk
  · refine vcBranch_int_eq_zero rfl ?_
    refine vcBranch_int_eq_zero rfl ?_
    try dsimp only
    rw [vcStmtListGen_singleton_mk]
    exact gzwa_vp_ret_len hinv F hrest hk

theorem gzwa_vp_seg16 {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState}
    (h : InitLibzAllProps prog gEnv m0 os0) {contracts : ContractEnv} :
    GzwaVprintfTail16HypC prog gEnv m0 os0 contracts := by
  intro m os gw fmtPtr k m5 os5 gw5 r nx hinv F5 hrest hk
  rw [gzwa_vp_split16b]
  exact gzwa_vp_s1617 h hinv F5 hrest hk

/-- **`gzvprintf`, closed body**: `vcFn` against `GzwaVprintfPreC` / `GzwaVprintfPostC` from the specs of
`gz_error`, `gz_init`, `gz_zero`, `gz_vacate` (`GzwVacatePostR`) and `vsnprintf`. -/
theorem gzwa_vprintf_vcClosed {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState}
    (h : InitLibzAllProps prog gEnv m0 os0) (userExt : ExtHandler)
    (specs : SpecEnv prog zlibPointerConfig (zlibExt userExt))
    (hlu_e : specs.toContracts "gz_error" = some (gz_errorCoreSpec h userExt).spec.toCallContract)
    (I : FrozenCallSpec prog zlibPointerConfig (zlibExt userExt) gzwriteTU_fn_gz_init
      (GzInitPre prog gEnv m0 os0) (Zlib.Proof.Gzwrite.GzInitPostCWrR prog gEnv m0 os0))
    (Zc : FrozenCallSpec prog zlibPointerConfig (zlibExt userExt) gzwriteTU_fn_gz_zero
      (GzZeroPre prog gEnv m0 os0) (Zlib.Proof.Gzwrite.GzZeroPostCR prog gEnv m0 os0))
    (V : FrozenCallSpec prog zlibPointerConfig (zlibExt userExt) gzwriteTU_fn_gz_vacate
      (GzVacatePre prog gEnv m0 os0) (Zlib.Proof.GzwVacatePostR prog gEnv m0 os0))
    (hlu_i : specs.toContracts "gz_init" = some I.spec.toCallContract)
    (hlu_z : specs.toContracts "gz_zero" = some Zc.spec.toCallContract)
    (hlu_v : specs.toContracts "gz_vacate" = some V.spec.toCallContract)
    (hlu_p : specs.toContracts "vsnprintf" = some (vsnprintfSpec (cfg := zlibPointerConfig) (ext := zlibExt userExt)
      h.prog_fns_vsnprintf
      (fun _ _ _ _ => by simp [zlibExt, isStdLibcSym, stdLibcProtos])).toCallContract) :
    vcFn prog zlibPointerConfig specs gzwriteTU_fn_gzvprintf (annotateCStmt {} gzwriteTU_fn_gzvprintf.body)
      (GzwaVprintfPreC prog gEnv m0 os0) (GzwaVprintfPostC prog gEnv m0 os0) :=
  gzwa_vprintf_vc_of_tail10 h userExt specs hlu_e I Zc V hlu_i hlu_z hlu_v hlu_p
    (gzwa_vp_seg10 h (gzwa_vp_seg11 h userExt hlu_e (gzwa_vp_seg12 h (gzwa_vp_seg14 h V hlu_v
      (gzwa_vp_seg15 h userExt hlu_e (gzwa_vp_seg16 h))))))

end Zlib.Proof.GzwriteApi
