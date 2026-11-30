import Zlib.Proof.Gzread.Rd.Loop.Loop24

/-! # `gz_read`: the spec from the open loop obligations `GzrdReadOpen` (overflow, copy, `COPY`, `GZIP` arms,
the exit), with the dispatch, the `eof` arm and the `gz_fetch` arm proved (`Zlib.Proof.GzreadRdLoop25`) -/

namespace Zlib.Proof.GzreadRd
open C99 C99.Sem C99.Proof C99.Proof.VCGen Zlib.Spec Zlib.Gzread Zlib.Proof Zlib.Proof.GzlibCore
set_option maxRecDepth 200000

/-- The remaining obligations of the `gz_read` loop in mode `strict`. -/
structure GzrdReadOpen (strict : Bool) (prog : Prog) (contracts : ContractEnv) (gEnv : Env) (m0 : Mem)
    (os0 : OSState) : Prop where
  overflow : GzrdArmObl strict prog contracts gEnv m0 os0
    (fun mR gw1 r => r = 0 ∧ (∃ xh, readNatField? prog.tags mR (.ptr gw1.gzBid 0) "gzFile_s" "have" = some xh ∧ xh ≠ 0) ∧
      ∀ xPos, readIntField? prog.tags mR (.ptr gw1.gzBid 0) "gzFile_s" "pos" = some xPos → xPos = 2 ^ 63 - 1)
    (gzrdOverflowBlk :: gzrdS5 :: gzrdAcct)
  copy : GzrdArmObl strict prog contracts gEnv m0 os0
    (fun mR gw1 r => ∃ xh, readNatField? prog.tags mR (.ptr gw1.gzBid 0) "gzFile_s" "have" = some xh ∧ xh ≠ 0 ∧
      r.toNat ≠ 0) (gzrdCopyArm :: gzrdAcct)
  load : GzrdArmObl strict prog contracts gEnv m0 os0
    (fun mR gw1 r => GzrdBigArm prog.tags mR gw1.gzBid 1 r) (gzrdLoadArm :: gzrdAcct)
  decomp : GzrdArmObl strict prog contracts gEnv m0 os0
    (fun mR gw1 r => GzrdBigArm prog.tags mR gw1.gzBid 2 r) (gzrdDecompArm :: gzrdAcct)
  exit : GzrdReadExitObl strict prog contracts gEnv m0 os0

theorem gzrd_afterRoom_safe {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState}
    (h : InitLibzAllProps prog gEnv m0 os0) (userExt : ExtHandler)
    (F : FrozenCallSafeSpec prog zlibPointerConfig (zlibExt userExt) gzreadTU_fn_gz_fetch
      (GzFetchPre prog gEnv m0 os0) (Zlib.Proof.Gzread.FrozenGzFetchPostCoh prog gEnv m0 os0))
    (L : FrozenCallSafeSpec prog zlibPointerConfig (zlibExt userExt) gzreadTU_fn_gz_load
      (GzLoadPre prog gEnv m0 os0) (FrozenGzLoadPostCoh prog gEnv m0 os0))
    (D : FrozenCallSafeSpec prog zlibPointerConfig (zlibExt userExt) gzreadTU_fn_gz_decomp
      (GzDecompPre prog gEnv m0 os0) (Zlib.Proof.Gzread.FrozenGzDecompPostCoh prog gEnv m0 os0))
    (O : GzrdReadOpen false prog (gzrdReadSpecs h userExt F L D).toContracts gEnv m0 os0) :
    GzrdReadAfterRoomObl false prog (gzrdReadSpecs h userExt F L D).toContracts gEnv m0 os0 :=
  gzrd_read_s4 h O.overflow (gzrd_read_s5 h O.copy
    (gzrd_read_eofArm h rfl (gz_errorCoreSpec h userExt).sym_eq (gz_errorCoreSpec h userExt).retTy_eq
      (gz_errorCoreSpec h userExt).paramTys_eq (gz_errorCoreSpec h userExt).variadic_eq
      (fun mS osS args _ hp => ⟨by
        show (gz_errorCoreSpec h userExt).spec.pre mS osS args
        rw [(gz_errorCoreSpec h userExt).pre_eq]; exact hp, fun rv m'' os'' hpo => by
        have hpo' : (gz_errorCoreSpec h userExt).spec.post mS osS args rv m'' os'' := hpo
        rw [(gz_errorCoreSpec h userExt).post_eq] at hpo'; exact hpo'⟩) O.exit)
    (gzrd_read_fetchArm h rfl F.sym_eq F.retTy_eq F.paramTys_eq F.variadic_eq
      (fun mS osS args _ hp => ⟨by
        show F.spec.pre mS osS args
        rw [F.pre_eq]; exact hp, fun rv m'' os'' hpo => by
        have hpo' : F.spec.post mS osS args rv m'' os'' := hpo
        rw [F.post_eq] at hpo'; exact hpo'⟩) O.exit) O.load O.decomp)

theorem gzrd_afterRoom_term {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState}
    (h : InitLibzAllProps prog gEnv m0 os0) (userExt : ExtHandler)
    (F : FrozenCallSafeSpec prog zlibPointerConfig (zlibExt userExt) gzreadTU_fn_gz_fetch
      (GzFetchPre prog gEnv m0 os0) (Zlib.Proof.Gzread.FrozenGzFetchPostCoh prog gEnv m0 os0))
    (L : FrozenCallSafeSpec prog zlibPointerConfig (zlibExt userExt) gzreadTU_fn_gz_load
      (GzLoadPre prog gEnv m0 os0) (FrozenGzLoadPostCoh prog gEnv m0 os0))
    (D : FrozenCallSafeSpec prog zlibPointerConfig (zlibExt userExt) gzreadTU_fn_gz_decomp
      (GzDecompPre prog gEnv m0 os0) (Zlib.Proof.Gzread.FrozenGzDecompPostCoh prog gEnv m0 os0))
    (O : GzrdReadOpen true prog (gzrdReadSpecs h userExt F L D).toTermSpecs.toContracts gEnv m0 os0) :
    GzrdReadAfterRoomObl true prog (gzrdReadSpecs h userExt F L D).toTermSpecs.toContracts gEnv m0 os0 :=
  gzrd_read_s4 h O.overflow (gzrd_read_s5 h O.copy
    (gzrd_read_eofArm h (c3 := (gz_errorCoreSpec h userExt).spec.toSafeSpec.toTermSpec.toCallContract) rfl
      (gz_errorCoreSpec h userExt).sym_eq (gz_errorCoreSpec h userExt).retTy_eq
      (gz_errorCoreSpec h userExt).paramTys_eq (gz_errorCoreSpec h userExt).variadic_eq
      (fun mS osS args hb hp => ⟨⟨hb rfl, by
        show (gz_errorCoreSpec h userExt).spec.pre mS osS args
        rw [(gz_errorCoreSpec h userExt).pre_eq]; exact hp⟩, fun rv m'' os'' hpo => by
        have hpo' : (gz_errorCoreSpec h userExt).spec.post mS osS args rv m'' os'' := hpo
        rw [(gz_errorCoreSpec h userExt).post_eq] at hpo'; exact hpo'⟩) O.exit)
    (gzrd_read_fetchArm h (c2 := F.spec.toTermSpec.toCallContract) rfl F.sym_eq F.retTy_eq F.paramTys_eq F.variadic_eq
      (fun mS osS args hb hp => ⟨⟨hb rfl, by
        show F.spec.pre mS osS args
        rw [F.pre_eq]; exact hp⟩, fun rv m'' os'' hpo => by
        have hpo' : F.spec.post mS osS args rv m'' os'' := hpo
        rw [F.post_eq] at hpo'; exact hpo'⟩) O.exit) O.load O.decomp)

/-- `gz_read` against `FrozenGzReadPostCoh`, from the open loop obligations in both modes. -/
noncomputable def gzrdReadSpecO {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState}
    (h : InitLibzAllProps prog gEnv m0 os0) (userExt : ExtHandler)
    (F : FrozenCallSafeSpec prog zlibPointerConfig (zlibExt userExt) gzreadTU_fn_gz_fetch
      (GzFetchPre prog gEnv m0 os0) (Zlib.Proof.Gzread.FrozenGzFetchPostCoh prog gEnv m0 os0))
    (L : FrozenCallSafeSpec prog zlibPointerConfig (zlibExt userExt) gzreadTU_fn_gz_load
      (GzLoadPre prog gEnv m0 os0) (FrozenGzLoadPostCoh prog gEnv m0 os0))
    (D : FrozenCallSafeSpec prog zlibPointerConfig (zlibExt userExt) gzreadTU_fn_gz_decomp
      (GzDecompPre prog gEnv m0 os0) (Zlib.Proof.Gzread.FrozenGzDecompPostCoh prog gEnv m0 os0))
    (OS : GzrdReadOpen false prog (gzrdReadSpecs h userExt F L D).toContracts gEnv m0 os0)
    (OT : GzrdReadOpen true prog (gzrdReadSpecs h userExt F L D).toTermSpecs.toContracts gEnv m0 os0) :
    FrozenCallSafeSpec prog zlibPointerConfig (zlibExt userExt) gzreadTU_fn_gz_read
      (GzReadPre prog gEnv m0 os0) (FrozenGzReadPostCohSH prog gEnv m0 os0) :=
  gzrdReadSpecR h userExt F L D (gzrd_afterRoom_safe h userExt F L D OS) (gzrd_afterRoom_term h userExt F L D OT)

end Zlib.Proof.GzreadRd
