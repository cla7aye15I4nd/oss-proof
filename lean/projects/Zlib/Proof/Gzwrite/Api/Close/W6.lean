import Zlib.Proof.Gzwrite.Api.Close.W5

/-! # `gzclose_w` tail: the VC from the semantic chain `GzwaCwSem` (`Zlib.Proof.GzwriteApiCloseW6`)

`gzwa_cw_tail3`: `GzwaCloseWTail3HypC` (from `if (state->size)` on) from the callee contracts (`deflateEnd`,
`free`, `close`, `gz_error`) and `GzwaCwSem`, the purely semantic chain of the callee pre / post conditions
ending in the corrected post `GzwaCloseWPostC` (same split as `gzclose_r`'s `GzrpCloseRSem`). -/

namespace Zlib.Proof.GzwriteApi
open C99 C99.Sem C99.Proof C99.Proof.VCGen Zlib.Spec Zlib.Gzwrite Zlib.Proof Zlib.Proof.GzlibCore
set_option maxRecDepth 200000

/-- From `gz_error(state, Z_OK, NULL)` on. -/
def GzwaCwSemJ (prog : Prog) (gEnv : Env) (m0 : Mem) (os0 : OSState) (cf cc : CallContract)
    (m : Mem) (os : OSState) (gz : BlockId) (r : BitVec 32) (m3 : Mem) (os3 : OSState) : Prop :=
  GzErrorCorePre prog gEnv m0 os0 m3 os3 [.ptr gz 0, .int .i32 0, .null] ∧
  ∀ rv4 m4 os4, GzErrorCorePost prog gEnv m0 os0 m3 os3 [.ptr gz 0, .int .i32 0, .null] rv4 m4 os4 →
  ∃ vals4 vp, StructAt prog.tags m4 gz 0 gzStateSchema true vals4 ∧ vals4 "path" = some vp ∧
    (vp = .null ∨ ∃ b, vp = .ptr b 0) ∧ cf.pre m4 os4 [vp] ∧
    ∀ rv5 m5 os5, FreePost m4 os4 [vp] rv5 m5 os5 →
    ∃ vals5 fdv, StructAt prog.tags m5 gz 0 gzStateSchema true vals5 ∧ vals5 "fd" = some (.int .i32 fdv) ∧
      cc.pre m5 os5 [.int .i32 fdv] ∧
      ∀ rv6 m6 os6, ClosePost m5 os5 [.int .i32 fdv] rv6 m6 os6 → ∀ rr : BitVec 32, rv6 = .int .i32 rr →
        cf.pre m6 os6 [.ptr gz 0] ∧
        ∀ rv7 m7 os7, FreePost m6 os6 [.ptr gz 0] rv7 m7 os7 →
          GzwaCloseWPostC prog gEnv m0 os0 m os [.ptr gz 0] (.int .i32 (gzwaCwRet rr r)) m7 os7

/-- After the `direct` test: `free(state->in)`, then `GzwaCwSemJ`. -/
def GzwaCwSemIn (prog : Prog) (gEnv : Env) (m0 : Mem) (os0 : OSState) (cf cc : CallContract)
    (m : Mem) (os : OSState) (gz : BlockId) (r : BitVec 32) (mX : Mem) (osX : OSState) : Prop :=
  ∃ valsX vi, StructAt prog.tags mX gz 0 gzStateSchema true valsX ∧ valsX "in" = some vi ∧
    (vi = .null ∨ ∃ b, vi = .ptr b 0) ∧ cf.pre mX osX [vi] ∧
    ∀ rv3 m3 os3, FreePost mX osX [vi] rv3 m3 os3 → GzwaCwSemJ prog gEnv m0 os0 cf cc m os gz r m3 os3

/-- **The semantic chain of the `gzclose_w` tail** (after `gz_comp(state, Z_FINISH)`). -/
def GzwaCwSem (prog : Prog) (gEnv : Env) (m0 : Mem) (os0 : OSState) (cd cf cc : CallContract) : Prop :=
  ∀ (m : Mem) (os : OSState) (v : ClientView) (owned : BlockSet) (gw : GzWitness)
    (m5 : Mem) (os5 : OSState) (gw5 : GzWitness) (r : BitVec 32),
    ZlibInv prog gEnv m0 os0 v owned m os → gw.gzBid ∈ v.gzFiles → GzStateInv prog.tags gEnv m gw →
    readIntField? prog.tags m (.ptr gw.gzBid 0) "gz_state" "mode" = some 31153 →
    FrozenGzWriteStepPost prog gEnv m0 os0 m os gw m5 os5 gw5 →
    (∀ b ∈ gw.ownedList, b ∉ gw5.ownedList → m5.blocks b = none) →
    ∃ vals w d, StructAt prog.tags m5 gw.gzBid 0 gzStateSchema true vals ∧ vals "size" = some (.int .u32 w) ∧
      vals "direct" = some (.int .i32 d) ∧
      (w = 0 → GzwaCwSemJ prog gEnv m0 os0 cf cc m os gw.gzBid r m5 os5) ∧
      (w ≠ 0 → d = 0 → cd.pre m5 os5 [.ptr gw.gzBid 136] ∧ ∀ rv m1 os1, cd.post m5 os5 [.ptr gw.gzBid 136] rv m1 os1 →
        ∃ vals1 vo, StructAt prog.tags m1 gw.gzBid 0 gzStateSchema true vals1 ∧ vals1 "out" = some vo ∧
          (vo = .null ∨ ∃ b, vo = .ptr b 0) ∧ cf.pre m1 os1 [vo] ∧
          ∀ rv2 m2 os2, FreePost m1 os1 [vo] rv2 m2 os2 → GzwaCwSemIn prog gEnv m0 os0 cf cc m os gw.gzBid r m2 os2) ∧
      (w ≠ 0 → d ≠ 0 → GzwaCwSemIn prog gEnv m0 os0 cf cc m os gw.gzBid r m5 os5)

theorem gzwa_cw_tailJ {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState} (h : InitLibzAllProps prog gEnv m0 os0)
    (userExt : ExtHandler) {contracts : ContractEnv} {cf cc : CallContract} {k : ContPost} {m : Mem} {os : OSState}
    {gz : BlockId} {r : BitVec 32} {m3 : Mem} {os3 : OSState}
    (hlu_e : contracts "gz_error" = some (gz_errorCoreSpec h userExt).spec.toCallContract)
    (hcf : contracts "free" = some cf) (hsymf : cf.sym = "free") (hretf : cf.retTy = .void)
    (hptf : cf.paramTys = [.ptr .void]) (hvaf : cf.variadic = false) (hpostf : cf.post = FreePost)
    (hcc : contracts "close" = some cc) (hsymc : cc.sym = "close") (hretc : cc.retTy = .int .i32)
    (hptc : cc.paramTys = [.int .i32]) (hvac : cc.variadic = false) (hpostc : cc.post = ClosePost)
    (hk : ∀ rv m' os', GzwaCloseWPostC prog gEnv m0 os0 m os [.ptr gz 0] rv m' os' → k.onReturn rv m' os')
    (J : GzwaCwSemJ prog gEnv m0 os0 cf cc m os gz r m3 os3) :
    vcStmtListGen true prog zlibPointerConfig contracts gEnv (.int .i32) k
      { regs := gzwaCloseWRegsR gz (.int .i32 r), stack := [], mem := m3, os := os3 }
      [AnnStmt.expr ((CExpr.var "gz_error").call [CExpr.var "state", CExpr.lit 0, CExpr.lit 0]),
      AnnStmt.expr ((CExpr.var "free").call [(CExpr.var "state").arrow "path"]),
      AnnStmt.ifStmt
        (CExpr.binary BinOp.eq ((CExpr.var "close").call [(CExpr.var "state").arrow "fd"])
          (CExpr.unary UnOp.neg (CExpr.lit 1)))
        (AnnStmt.expr (CExpr.assign AssignOp.eq (CExpr.var "ret") (CExpr.unary UnOp.neg (CExpr.lit 1)).paren)) none,
      AnnStmt.expr ((CExpr.var "free").call [CExpr.var "state"]), AnnStmt.returnStmt (some (CExpr.var "ret"))] := by
  obtain ⟨hpre4, H4⟩ := J
  refine gzwa_cw_errOk h userExt hlu_e hpre4 (fun rv4 m4 os4 hpo4 => ?_)
  obtain ⟨vals4, vp, hsat4, hvp, hvpf, hpre5, H5⟩ := H4 rv4 m4 os4 hpo4
  refine gzwa_cw_freeField h hcf hsymf hretf hptf hvaf (by gz_schema_field_tac : gzStateSchema.field? "path" = some _)
    ⟨_, rfl⟩ hsat4 hvp hvpf hpre5 hpostf (fun rv5 m5 os5 hpo5 => ?_)
  obtain ⟨vals5, fdv, hsat5, hfd, hpre6, H6⟩ := H5 rv5 m5 os5 hpo5
  refine gzwa_cw_ifClose h hcc hsymc hretc hptc hvac hpostc hsat5 hfd hpre6 (fun rv6 m6 os6 hpo6 rr hrr => ?_)
  obtain ⟨hpre7, H7⟩ := H6 rv6 m6 os6 hpo6 rr hrr
  refine gzwa_cw_freeState h hcf hsymf hretf hptf hvaf hpostf hpre7 (fun rv7 m7 os7 hpo7 => ?_)
  exact gzwa_cw_ret (hk _ _ _ (H7 rv7 m7 os7 hpo7))

/-- `GzwaCloseWTail3HypC` from the callee contracts and the semantic chain `GzwaCwSem`. -/
theorem gzwa_cw_tail3 {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState} (h : InitLibzAllProps prog gEnv m0 os0)
    (userExt : ExtHandler) {contracts : ContractEnv} {cd cf cc : CallContract}
    (hcd : contracts "deflateEnd" = some cd) (hsymd : cd.sym = "deflateEnd") (hretd : cd.retTy = .int .i32)
    (hptd : cd.paramTys = Zlib.Deflate.deflateTU_fn_deflateEnd.params.map (·.ty)) (hvad : cd.variadic = false)
    (hlu_e : contracts "gz_error" = some (gz_errorCoreSpec h userExt).spec.toCallContract)
    (hcf : contracts "free" = some cf) (hsymf : cf.sym = "free") (hretf : cf.retTy = .void)
    (hptf : cf.paramTys = [.ptr .void]) (hvaf : cf.variadic = false) (hpostf : cf.post = FreePost)
    (hcc : contracts "close" = some cc) (hsymc : cc.sym = "close") (hretc : cc.retTy = .int .i32)
    (hptc : cc.paramTys = [.int .i32]) (hvac : cc.variadic = false) (hpostc : cc.post = ClosePost)
    (S : GzwaCwSem prog gEnv m0 os0 cd cf cc) :
    GzwaCloseWTail3HypC prog gEnv m0 os0 contracts := by
  intro m os v owned gw k m5 os5 gw5 r hInv hhas hgw hmode hk F hdrop
  have hk' : ∀ rv m' os', GzwaCloseWPostC prog gEnv m0 os0 m os [.ptr gw.gzBid 0] rv m' os' → k.onReturn rv m' os' :=
    fun rv m' os' hp => by rw [hk]; exact hp
  obtain ⟨vals, w, d, hsat, hvs, hvd, S0, S1, S2⟩ := S m os v owned gw m5 os5 gw5 r hInv hhas hgw hmode F hdrop
  rw [h.base.globalEnv_eq]
  dsimp only [gzwaCloseWTail, annotateCStmt, annotateCStmtAux, annotateCStmtListAux, gzwriteTU_fn_gzclose_w]
  simp only [List.drop]
  have HJ := fun m3 os3 (J : GzwaCwSemJ prog gEnv m0 os0 cf cc m os gw.gzBid r m3 os3) =>
    gzwa_cw_tailJ (k := k) h userExt hlu_e hcf hsymf hretf hptf hvaf hpostf hcc hsymc hretc hptc hvac hpostc hk' J
  have HIn : ∀ mX osX, GzwaCwSemIn prog gEnv m0 os0 cf cc m os gw.gzBid r mX osX →
      GzwaCwInK prog gEnv contracts cf k gw.gzBid (.int .i32 r)
        (AnnStmt.expr ((CExpr.var "gz_error").call [CExpr.var "state", CExpr.lit 0, CExpr.lit 0]))
        [AnnStmt.expr ((CExpr.var "free").call [(CExpr.var "state").arrow "path"]),
          AnnStmt.ifStmt
            (CExpr.binary BinOp.eq ((CExpr.var "close").call [(CExpr.var "state").arrow "fd"])
              (CExpr.unary UnOp.neg (CExpr.lit 1)))
            (AnnStmt.expr (CExpr.assign AssignOp.eq (CExpr.var "ret") (CExpr.unary UnOp.neg (CExpr.lit 1)).paren)) none,
          AnnStmt.expr ((CExpr.var "free").call [CExpr.var "state"]), AnnStmt.returnStmt (some (CExpr.var "ret"))]
        mX osX := by
    intro mX osX ⟨valsX, vi, h1, h2, h3, h4, h5⟩
    exact ⟨valsX, vi, h1, h2, h3, h4, fun rv3 m3 os3 hpo3 => HJ m3 os3 (h5 rv3 m3 os3 hpo3)⟩
  refine gzwa_cw_ifSize h hcd hsymd hretd hptd hvad hcf hsymf hretf hptf hvaf hpostf hsat hvs hvd
    (fun hw => HJ m5 os5 (S0 hw)) (fun hw hd => ?_) (fun hw hd => HIn m5 os5 (S2 hw hd))
  obtain ⟨hpre, HD⟩ := S1 hw hd
  refine ⟨hpre, fun rv m1 os1 hpo => ?_⟩
  obtain ⟨vals1, vo, hsat1, hvo, hvop, hpre1, HF⟩ := HD rv m1 os1 hpo
  exact ⟨vals1, vo, hsat1, hvo, hvop, hpre1, fun rv2 m2 os2 hpo2 => HIn m2 os2 (HF rv2 m2 os2 hpo2)⟩

end Zlib.Proof.GzwriteApi
