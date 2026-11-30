import Zlib.Proof.Gzread.Pub.Close.R6
import Zlib.Proof.Gzread.Pub.Close.R9

/-! # `gzclose_r` tail: the VC assembled, from the semantic chain `GzrpCloseRSem` (`Zlib.Proof.GzreadPubCloseR7`) -/

namespace Zlib.Proof.GzreadPub
open C99 C99.Sem C99.Proof C99.Proof.VCGen Zlib.Spec Zlib.Gzread Zlib.Proof Zlib.Proof.GzlibCore
set_option maxRecDepth 200000

/-- From `gz_error(state, Z_OK, NULL)` on: the remaining calls' preconditions and the frozen post. -/
def GzrpCloseRSemJ (prog : Prog) (gEnv : Env) (m0 : Mem) (os0 : OSState) (cf cc : CallContract)
    (m : Mem) (os : OSState) (gz : BlockId) (m3 : Mem) (os3 : OSState) : Prop :=
  ∃ vals3 ev, StructAt prog.tags m3 gz 0 gzStateSchema true vals3 ∧ vals3 "err" = some (.int .i32 ev) ∧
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
            GzrpCloseRPostC prog gEnv m0 os0 m os [.ptr gz 0]
              (.int .i32 (if rr = 0 then gzrpErrVal ev else BitVec.ofInt 32 (-1))) m7 os7

/-- The semantic chain of `gzclose_r` after the mode test (named continuation). -/
def GzrpCloseRSem (prog : Prog) (gEnv : Env) (m0 : Mem) (os0 : OSState) (ci cf cc : CallContract) : Prop :=
  ∀ (m : Mem) (os : OSState) (v : ClientView) (owned : BlockSet) (gw : GzWitness),
    ZlibInv prog gEnv m0 os0 v owned m os → gw.gzBid ∈ v.gzFiles → GzStateInv prog.tags gEnv m gw →
    readIntField? prog.tags m (.ptr gw.gzBid 0) "gz_state" "mode" = some 7247 →
    ∃ vals w, StructAt prog.tags m gw.gzBid 0 gzStateSchema true vals ∧ vals "size" = some (.int .u32 w) ∧
      (w = 0 → GzrpCloseRSemJ prog gEnv m0 os0 cf cc m os gw.gzBid m os) ∧
      (w ≠ 0 → ci.pre m os [.ptr gw.gzBid 136] ∧ ∀ rv m1 os1, ci.post m os [.ptr gw.gzBid 136] rv m1 os1 →
        ∃ vals1 vo, StructAt prog.tags m1 gw.gzBid 0 gzStateSchema true vals1 ∧ vals1 "out" = some vo ∧
          (vo = .null ∨ ∃ b, vo = .ptr b 0) ∧ cf.pre m1 os1 [vo] ∧
          ∀ rv2 m2 os2, FreePost m1 os1 [vo] rv2 m2 os2 →
            ∃ vals2 vi, StructAt prog.tags m2 gw.gzBid 0 gzStateSchema true vals2 ∧ vals2 "in" = some vi ∧
              (vi = .null ∨ ∃ b, vi = .ptr b 0) ∧ cf.pre m2 os2 [vi] ∧
              ∀ rv3 m3 os3, FreePost m2 os2 [vi] rv3 m3 os3 → GzrpCloseRSemJ prog gEnv m0 os0 cf cc m os gw.gzBid m3 os3)

theorem gzrp_closeR_tailJ {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState} (h : InitLibzAllProps prog gEnv m0 os0)
    (userExt : ExtHandler) {contracts : ContractEnv} {cf cc : CallContract} {k : ContPost} {m : Mem} {os : OSState}
    {gz : BlockId} {e r : Val} {m3 : Mem} {os3 : OSState}
    (hlu_e : contracts "gz_error" = some (gz_errorCoreSpec h userExt).spec.toCallContract)
    (hcf : contracts "free" = some cf) (hsymf : cf.sym = "free") (hretf : cf.retTy = .void)
    (hptf : cf.paramTys = [.ptr .void]) (hvaf : cf.variadic = false) (hpostf : cf.post = FreePost)
    (hcc : contracts "close" = some cc) (hsymc : cc.sym = "close") (hretc : cc.retTy = .int .i32)
    (hptc : cc.paramTys = [.int .i32]) (hvac : cc.variadic = false) (hpostc : cc.post = ClosePost)
    (hk : ∀ rv m' os', GzrpCloseRPostC prog gEnv m0 os0 m os [.ptr gz 0] rv m' os' → k.onReturn rv m' os')
    (J : GzrpCloseRSemJ prog gEnv m0 os0 cf cc m os gz m3 os3) :
    vcStmtListGen true prog zlibPointerConfig contracts gEnv (.int .i32) k
      { regs := gzrpCRRegs gz e r, stack := [], mem := m3, os := os3 }
      [AnnStmt.expr
        (CExpr.assign AssignOp.eq (CExpr.var "err")
          ((CExpr.binary BinOp.eq ((CExpr.var "state").arrow "err") (CExpr.unary UnOp.neg (CExpr.lit 5)).paren).cond
            (CExpr.unary UnOp.neg (CExpr.lit 5)).paren (CExpr.lit 0))),
      AnnStmt.expr ((CExpr.var "gz_error").call [CExpr.var "state", CExpr.lit 0, CExpr.lit 0]),
      AnnStmt.expr ((CExpr.var "free").call [(CExpr.var "state").arrow "path"]),
      AnnStmt.expr
        (CExpr.assign AssignOp.eq (CExpr.var "ret") ((CExpr.var "close").call [(CExpr.var "state").arrow "fd"])),
      AnnStmt.expr ((CExpr.var "free").call [CExpr.var "state"]),
      AnnStmt.returnStmt (some ((CExpr.var "ret").cond (CExpr.unary UnOp.neg (CExpr.lit 1)).paren (CExpr.var "err")))] := by
  obtain ⟨vals3, ev, hsat3, hev, hpre4, H4⟩ := J
  refine gzrp_cr_err h hsat3 hev ?_
  refine gzrp_cr_errOk h userExt hlu_e hpre4 (fun rv4 m4 os4 hpo4 => ?_)
  obtain ⟨vals4, vp, hsat4, hvp, hvpf, hpre5, H5⟩ := H4 rv4 m4 os4 hpo4
  refine gzrp_cr_freeField h hcf hsymf hretf hptf hvaf (by gz_schema_field_tac : gzStateSchema.field? "path" = some _)
    ⟨_, rfl⟩ hsat4 hvp hvpf hpre5 hpostf (fun rv5 m5 os5 hpo5 => ?_)
  obtain ⟨vals5, fdv, hsat5, hfd, hpre6, H6⟩ := H5 rv5 m5 os5 hpo5
  refine gzrp_cr_close h hcc hsymc hretc hptc hvac hpostc hsat5 hfd hpre6 (fun rv6 m6 os6 hpo6 rr hrr => ?_)
  obtain ⟨hpre7, H7⟩ := H6 rv6 m6 os6 hpo6 rr hrr
  refine gzrp_cr_freeState h hcf hsymf hretf hptf hvaf hpostf hpre7 (fun rv7 m7 os7 hpo7 => ?_)
  exact gzrp_cr_ret (hk _ _ _ (H7 rv7 m7 os7 hpo7))

/-- Named continuation: `gzclose_r` after the mode test, against the corrected post. -/
def GzrpCloseRTailHypC (prog : Prog) (gEnv : Env) (m0 : Mem) (os0 : OSState) (contracts : ContractEnv) : Prop :=
  ∀ (m : Mem) (os : OSState) (v : ClientView) (owned : BlockSet) (gw : GzWitness) (k : ContPost),
    ZlibInv prog gEnv m0 os0 v owned m os → gw.gzBid ∈ v.gzFiles → GzStateInv prog.tags gEnv m gw →
    readIntField? prog.tags m (.ptr gw.gzBid 0) "gz_state" "mode" = some 7247 →
    k.onReturn = (fnEntryPost gzreadTU_fn_gzclose_r (GzrpCloseRPostC prog gEnv m0 os0) m os
      [.ptr gw.gzBid 0]).onReturn →
    vcStmtListGen true prog zlibPointerConfig contracts prog.globalEnv (.int .i32) k
      { regs := Zlib.Proof.GzreadApi.gzraCloseRRegs gw.gzBid, stack := [], mem := m, os := os }
      Zlib.Proof.GzreadApi.gzraCloseRTail

/-- `GzrpCloseRTailHypC` (the body of `gzclose_r` after the mode test) from the callee contracts and
the semantic chain `GzrpCloseRSem`. -/
theorem gzrp_closeR_tail {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState} (h : InitLibzAllProps prog gEnv m0 os0)
    (userExt : ExtHandler) {contracts : ContractEnv} {ci cf cc : CallContract}
    (hci : contracts "inflateEnd" = some ci) (hsymi : ci.sym = "inflateEnd") (hreti : ci.retTy = .int .i32)
    (hpti : ci.paramTys = Zlib.Inflate.inflateTU_fn_inflateEnd.params.map (·.ty)) (hvai : ci.variadic = false)
    (hlu_e : contracts "gz_error" = some (gz_errorCoreSpec h userExt).spec.toCallContract)
    (hcf : contracts "free" = some cf) (hsymf : cf.sym = "free") (hretf : cf.retTy = .void)
    (hptf : cf.paramTys = [.ptr .void]) (hvaf : cf.variadic = false) (hpostf : cf.post = FreePost)
    (hcc : contracts "close" = some cc) (hsymc : cc.sym = "close") (hretc : cc.retTy = .int .i32)
    (hptc : cc.paramTys = [.int .i32]) (hvac : cc.variadic = false) (hpostc : cc.post = ClosePost)
    (S : GzrpCloseRSem prog gEnv m0 os0 ci cf cc) :
    GzrpCloseRTailHypC prog gEnv m0 os0 contracts := by
  intro m os v owned gw k hInv hhas hgw hmode hk
  have hk' : ∀ rv m' os', GzrpCloseRPostC prog gEnv m0 os0 m os [.ptr gw.gzBid 0] rv m' os' → k.onReturn rv m' os' :=
    fun rv m' os' hp => by rw [hk]; exact hp
  obtain ⟨vals, w, hsat, hvs, S0, S1⟩ := S m os v owned gw hInv hhas hgw hmode
  rw [h.base.globalEnv_eq]
  dsimp only [Zlib.Proof.GzreadApi.gzraCloseRTail, annotateCStmt, annotateCStmtAux, annotateCStmtListAux,
    gzreadTU_fn_gzclose_r]
  simp only [List.drop]
  refine gzrp_cr_ifSize (e := .undef) (r := .undef) h hci hsymi hreti hpti hvai hcf hsymf hretf hptf hvaf hpostf
    hsat hvs (fun hw => gzrp_closeR_tailJ h userExt hlu_e hcf hsymf hretf hptf hvaf hpostf hcc hsymc hretc hptc hvac
      hpostc hk' (S0 hw)) (fun hw => ?_)
  obtain ⟨hprei, HI⟩ := S1 hw
  refine ⟨hprei, fun rv1 m1 os1 hpo1 => ?_⟩
  obtain ⟨vals1, vo, hsat1, hvo, hvop, hpre1, HF1⟩ := HI rv1 m1 os1 hpo1
  refine ⟨vals1, vo, hsat1, hvo, hvop, hpre1, fun rv2 m2 os2 hpo2 => ?_⟩
  obtain ⟨vals2, vi, hsat2, hvi, hvip, hpre2, HF2⟩ := HF1 rv2 m2 os2 hpo2
  exact ⟨vals2, vi, hsat2, hvi, hvip, hpre2, fun rv3 m3 os3 hpo3 =>
    gzrp_closeR_tailJ h userExt hlu_e hcf hsymf hretf hptf hvaf hpostf hcc hsymc hretc hptc hvac hpostc hk'
      (HF2 rv3 m3 os3 hpo3)⟩

end Zlib.Proof.GzreadPub
