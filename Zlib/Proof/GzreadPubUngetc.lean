import Zlib.Proof.GzreadPubUngetc2

/-! # `gzungetc`: the body VC and `H_gzungetc` from the tail continuation (`Zlib.Proof.GzreadPubUngetc`) -/

namespace Zlib.Proof.GzreadPub
open C99 C99.Sem C99.Proof C99.Proof.VCGen Zlib.Spec Zlib.Gzread Zlib.Proof Zlib.Proof.GzlibCore
  Zlib.Proof.GzreadApi Zlib.Proof.GzwriteApi
set_option maxRecDepth 200000

theorem gzrp_ungetc_vc {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState} (h : InitLibzAllProps prog gEnv m0 os0)
    {userExt : ExtHandler} (specs : SafeSpecEnv prog zlibPointerConfig (zlibExt userExt))
    (HTS : GzrpUngetcTailHyp prog gEnv m0 os0 false specs.toContracts)
    (HTT : GzrpUngetcTailHyp prog gEnv m0 os0 true specs.toTermSpecs.toContracts) :
    vcFnSafeSplit prog zlibPointerConfig specs gzreadTU_fn_gzungetc
      (annotateCStmt (gzrpUCfg false) gzreadTU_fn_gzungetc.body) (annotateCStmt (gzrpUCfg true) gzreadTU_fn_gzungetc.body)
      (GzrpUPre prog gEnv m0 os0) (GzrpUPost prog gEnv m0 os0) := by
  intro m os args _ _ hpre
  obtain ⟨cv, file, rfl, hcv, hp⟩ := hpre
  refine ⟨fun _ => ?_, fun hbud => ?_⟩
  · show vcStmtGen false prog zlibPointerConfig specs.toContracts
      (prog.fnStatics gzreadTU_fn_gzungetc.name ++ prog.globalEnv) gzreadTU_fn_gzungetc.retTy _
      (fnEntryState gzreadTU_fn_gzungetc m os [cv, file]) _
    rw [show prog.fnStatics gzreadTU_fn_gzungetc.name = [] from h.prog_fnStatics_gzungetc, List.nil_append,
      h.base.globalEnv_eq]
    exact gzrp_ungetc_body h HTS hcv hp (fun h => absurd h (by decide))
  · show vcStmtGen true prog zlibPointerConfig specs.toTermSpecs.toContracts
      (prog.fnStatics gzreadTU_fn_gzungetc.name ++ prog.globalEnv) gzreadTU_fn_gzungetc.retTy _
      (fnEntryState gzreadTU_fn_gzungetc m os [cv, file]) _
    rw [show prog.fnStatics gzreadTU_fn_gzungetc.name = [] from h.prog_fnStatics_gzungetc, List.nil_append,
      h.base.globalEnv_eq]
    exact gzrp_ungetc_body h HTT hcv hp (fun _ => hbud)

/-- `H_gzungetc` from the tail continuation of the body (both modes) and W10. -/
theorem gzrp_gzungetc_safe {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState}
    {userWrite : BlockSet} {userExt : ExtHandler} (h : InitLibzAllProps prog gEnv m0 os0)
    (hW10 : ∀ v owned m os, ZlibInv prog gEnv m0 os0 v owned m os → GzwaStrerrorApart v os)
    (specs : SafeSpecEnv prog zlibPointerConfig (zlibExt userExt))
    (HTS : GzrpUngetcTailHyp prog gEnv m0 os0 false specs.toContracts)
    (HTT : GzrpUngetcTailHyp prog gEnv m0 os0 true specs.toTermSpecs.toContracts) :
    ContractSafe prog gEnv (zlibExt userExt) (ZlibInv prog gEnv m0 os0) userWrite gzungetc_contract :=
  gzrp_gzungetc_safeOfVC h hW10 (gzrp_ungetc_vc h specs HTS HTT)

end Zlib.Proof.GzreadPub
