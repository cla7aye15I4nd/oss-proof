import Zlib.Proof.DeflateMainSafeW2
import Zlib.Proof.DeflateMainSemTop

/-!
# `deflate()` — top-level theorems through the operational segment glue (`Zlib.Proof.DeflateMainSafeW3`)

Z10 resolved: the gzip header states, the dispatch and the trailer are taken with their annotation existential
(`DeflateMainGz.DMGzStatesE`, `DMDispatchE`, `DMTrailerE`); the chain above them is operational
(`DeflateMainSemChain`, `DeflateMainSemTop`), and the `FrozenCallSpec` comes from the body obligation
(`deflateMainSpecWS`).
-/

namespace Zlib.Proof

open C99 C99.Sem C99.Proof C99.Proof.VCGen Zlib.Spec Zlib.Deflate Zlib.Proof.DeflateMain Zlib.Proof.DeflateMainTrl

/-- The body obligation of `deflate` against `DeflatePreW` / `DeflatePostWFT`. -/
theorem dmBodyWFTE {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState}
    (h : InitLibzAllProps prog gEnv m0 os0) (userExt : ExtHandler)
    (B : DeflateBlockFns prog gEnv m0 os0 userExt)
    (hgz : DeflateMainGz.DMGzStatesE h userExt B) (hdisp : DMDispatchE h userExt B) :
    DMBodyObl prog (zlibExt userExt) deflateTU_fn_deflate (DeflatePreW prog gEnv m0 os0)
      (DeflatePostWFT prog gEnv m0 os0) :=
  dmBodyObl_of h userExt B
      (dm1TailS_of h userExt B (dmErr_of_zErrmsg h userExt B)
        (dm2TailS_of h userExt B (dm3TailS_of h userExt B
          (dm3Tail'S_of_rebase h userExt B
            (dm3Tail'S_of h userExt B (dmLeadThen_of h userExt B (dmLeadRet_of h userExt B (dmRetPost_of h)))
              (dmLeadElse_of h userExt B (dmLeadRank_of h userExt B (dmRankErr_of h userExt B)))
              (dm4TailS_of h userExt B (dmFinishErr_of h userExt B (dmFinErrFlushed_of h userExt B))
                (dm5TailS_of h userExt B
                  (dm6TailS_of h userExt B (dmMidOf5_of h (dmMidOf5Fl_of h))
                    (dmInitBlk_of h userExt B (dmInitRest_of h userExt B (dmPsmPre_of h)
                      (dmInitRest2_of h userExt B (dmInitRest3_of h userExt B (dmInitSem_of h
                        (dmInitSemR_of h (dmInitExits_of h (dmInitExits2_of h (dmInitExitsB_proved h)))))))))
                    (dm7TailS_of_parts h userExt B hgz hdisp
                      (dmTrailerE_of h userExt B (dmTrailer_proved h userExt B)))))))))))

/-- `deflate` against `DeflatePreW` / `DeflatePostWFT` with segment-chosen annotations. -/
noncomputable def deflateSpecWE {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState}
    (h : InitLibzAllProps prog gEnv m0 os0) (userExt : ExtHandler)
    (B : DeflateBlockFns prog gEnv m0 os0 userExt)
    (hgz : DeflateMainGz.DMGzStatesE h userExt B) (hdisp : DMDispatchE h userExt B) :
    FrozenCallSpec prog zlibPointerConfig (zlibExt userExt) deflateTU_fn_deflate
      (DeflatePreW prog gEnv m0 os0) (DeflatePostWFT prog gEnv m0 os0) :=
  deflateMainSpecWS h userExt B (dm_frameW prog gEnv m0 os0) dm_mono dm_xmono (dmBodyWFTE h userExt B hgz hdisp)

/-- The dispatch with its proved parts and the remaining named hypotheses. -/
theorem dmDispatchE_of_parts {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState}
    (h : InitLibzAllProps prog gEnv m0 os0) (userExt : ExtHandler) (B : DeflateBlockFns prog gEnv m0 os0 userExt) (gsb : DMBlockSymRest prog gEnv m0 os0) (hxe : DMDBRetXE B)
    (g6 : DMDBGapC6 prog gEnv m0 os0) (g8 : DMDBGapC8 prog gEnv m0 os0) (hm : DMDBRetMeas5 B)
    (hd : DMDBDone h userExt B) (g19 : DMDBGap19 B) (gm11 : DMDBGapM11 B) : DMDispatchE h userExt B :=
  dmDispatchE_of h userExt B (dmDispatch_of h userExt B (dmDispBody_of h userExt B
    (dmDBCall_of h userExt B (dmDBPre_of h B g6 g8))
    (dmDBIfs_of h userExt B (dmDBIf23_of h userExt B
      (dmDBRet_of h B (dmDBRetMeas_of h B (dmDBRetMeas2_of h B (dmDBRetMeas3_of h B (dmDBRetMeas4_of h B hm))))) hxe)
      (dmDBIf3_of h userExt B hd (dmDBFinDone_of h B g19 gm11 gsb))))))

/-- `tail35`: the `deflate_safe` field with the gzip states as `DMGzStatesE` (second agent) and the dispatch
as `DMDispatchE`. -/
theorem deflate_safe_of_tail35 {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState}
    {userWrite : BlockSet} {userExt : ExtHandler}
    (h : InitLibzAllProps prog gEnv m0 os0) (B : DeflateBlockFns prog gEnv m0 os0 userExt)
    (hgz : DeflateMainGz.DMGzStatesE h userExt B) (hdisp : DMDispatchE h userExt B)
    (hobl : DeflateSafeOblW3 prog gEnv m0 os0 userWrite) :
    Zlib.Spec.ContractSafe prog gEnv (Zlib.Spec.zlibExt userExt)
      (ZlibInv prog gEnv m0 os0) userWrite Zlib.Deflate.deflate_contract :=
  have hw := (hobl.toW2 h).toW
  (deflateSpecWE h userExt B hgz hdisp).to_contractSafe_inv rfl ⟨rfl, rfl⟩ h.prog_fnProtos_deflate rfl
    (fun p hp => by
      simp [deflateTU_fn_deflate] at hp
      rcases hp with rfl | rfl <;> simp [IsSimpleParamTy, CTy.unqual])
    (fun _ _ _ _ hInv hv => hInv.empty_owned hv)
    (fun v owned m os args hi hc hw' => ⟨hw.preImp v owned m os args hi hc hw',
      DMExtra.ofRest hi.2.2.2.1 (hw.extra v owned m os args hi hc hw')⟩)
    (fun v owned m os args ret m' os' hi hc hw' hpo => hw.postImp v owned m os args ret m' os' hi hc hw' hpo.1.1)

/-- `tail36`: as `tail35` with the dispatch from its parts. -/
theorem deflate_safe_of_tail36 {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState}
    {userWrite : BlockSet} {userExt : ExtHandler}
    (h : InitLibzAllProps prog gEnv m0 os0) (B : DeflateBlockFns prog gEnv m0 os0 userExt)
    (hgz : DeflateMainGz.DMGzStatesE h userExt B) (g6 : DMDBGapC6 prog gEnv m0 os0)
    (g8 : DMDBGapC8 prog gEnv m0 os0) (hm : DMDBRetMeas5 B) (hd : DMDBDone h userExt B)
    (g19 : DMDBGap19 B) (gm11 : DMDBGapM11 B) (hobl : DeflateSafeOblW3 prog gEnv m0 os0 userWrite) :
    Zlib.Spec.ContractSafe prog gEnv (Zlib.Spec.zlibExt userExt)
      (ZlibInv prog gEnv m0 os0) userWrite Zlib.Deflate.deflate_contract :=
  deflate_safe_of_tail35 h B hgz (dmDispatchE_of_parts h userExt B g6 g8 hm hd g19 gm11) hobl

/-- `tail37`: as `tail36` with the dispatch-return residue as the block-post clauses 21–23 (`DMBlockPostX`). -/
theorem deflate_safe_of_tail37 {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState}
    {userWrite : BlockSet} {userExt : ExtHandler}
    (h : InitLibzAllProps prog gEnv m0 os0) (B : DeflateBlockFns prog gEnv m0 os0 userExt) (gsb : DMBlockSymRest prog gEnv m0 os0) (hxe : DMDBRetXE B)
    (hgz : DeflateMainGz.DMGzStatesE h userExt B) (g6 : DMDBGapC6 prog gEnv m0 os0)
    (g8 : DMDBGapC8 prog gEnv m0 os0) (hX : DMBlockPostX prog gEnv m0 os0) (hd : DMDBDone h userExt B)
    (g19 : DMDBGap19 B) (gm11 : DMDBGapM11 B) (hobl : DeflateSafeOblW3 prog gEnv m0 os0 userWrite) :
    Zlib.Spec.ContractSafe prog gEnv (Zlib.Spec.zlibExt userExt)
      (ZlibInv prog gEnv m0 os0) userWrite Zlib.Deflate.deflate_contract :=
  deflate_safe_of_tail35 h B hgz (dmDispatchE_of h userExt B (dmDispatch_of h userExt B (dmDispBody_of h userExt B
    (dmDBCall_of h userExt B (dmDBPre_of h B g6 g8))
    (dmDBIfs_of h userExt B (dmDBIf23_of h userExt B
      (dmDBRet_of h B (dmDBRetMeas_of h B (dmDBRetMeas2_of h B (dmDBRetMeas3_of h B (dmDBRetMeas4_ofX h B hX))))) hxe)
      (dmDBIf3_of h userExt B hd (dmDBFinDone_of h B g19 gm11 gsb))))))) hobl

end Zlib.Proof
