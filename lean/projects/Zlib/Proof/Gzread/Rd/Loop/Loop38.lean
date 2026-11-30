import Zlib.Proof.Gzread.Rd.Loop.Loop37

/-! # `gz_read`: the spec with the `COPY` arm reduced to its `gz_load` post obligation; remaining hypotheses
`GzrdReadArmsB` (overflow arm, copy arm, `GzrdLoadPostObl`, `GZIP` arm) in both modes (`Zlib.Proof.GzreadRdLoop38`)

## Hand-off (end of round 3)
Proved for the loop of `gz_read`: the dispatch (`gzrd_read_s4`, `gzrd_read_s5`), the `eof` arm
(`gzrd_read_eofArm`), the `gz_fetch` arm with `continue` (`gzrd_read_fetchArm`), the back edge with the measure
(`gzrd_read_next`, `gzrdReadMeasN_lt`, `gzrdReadMeasN_lt2`), the exit (tail and post: `gzrd_read_exit`,
`gzrd_read_ret`), the accounting for any arm (`gzrd_read_afterArm` from `GzrdAfterArm`), and the `COPY` arm up to the
semantics of the `gz_load` post (`gzrd_read_loadArm`: VC, `GzLoadPre`; remaining `GzrdLoadPostObl`: turn
`FrozenGzLoadPostCoh` into `GzrdAfterArm`).  Still open: the overflow arm (blocked by R12: the frozen `GzRoomPost`
does not give `r = 0 → x.pos > 0`), the copy arm (`memcpy`, `x.next += n`, `x.have -= n`; prove it to
`GzrdAfterArm`), the `GZIP` arm (`avail_out = n; next_out = buf; gz_decomp; n = x.have; x.have = 0` to
`GzrdAfterArm`), and `GzrdLoadPostObl`. -/

namespace Zlib.Proof.GzreadRd
open C99 C99.Sem C99.Proof C99.Proof.VCGen Zlib.Spec Zlib.Gzread Zlib.Proof Zlib.Proof.GzlibCore
set_option maxRecDepth 200000

structure GzrdReadArmsB (strict : Bool) (prog : Prog) (contracts : ContractEnv) (gEnv : Env) (m0 : Mem)
    (os0 : OSState) : Prop where
  overflow : GzrdArmObl strict prog contracts gEnv m0 os0
    (fun mR gw1 r => r = 0 ∧ (∃ xh, readNatField? prog.tags mR (.ptr gw1.gzBid 0) "gzFile_s" "have" = some xh ∧ xh ≠ 0) ∧
      ∀ xPos, readIntField? prog.tags mR (.ptr gw1.gzBid 0) "gzFile_s" "pos" = some xPos → xPos = 2 ^ 63 - 1)
    (gzrdOverflowBlk :: gzrdS5 :: gzrdAcct)
  copy : GzrdArmObl strict prog contracts gEnv m0 os0
    (fun mR gw1 r => ∃ xh, readNatField? prog.tags mR (.ptr gw1.gzBid 0) "gzFile_s" "have" = some xh ∧ xh ≠ 0 ∧
      r.toNat ≠ 0) (gzrdCopyArm :: gzrdAcct)
  loadPost : GzrdLoadPostObl strict prog gEnv m0 os0
  decomp : GzrdArmObl strict prog contracts gEnv m0 os0
    (fun mR gw1 r => GzrdBigArm prog.tags mR gw1.gzBid 2 r) (gzrdDecompArm :: gzrdAcct)

noncomputable def gzrdReadSpecB {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState}
    (h : InitLibzAllProps prog gEnv m0 os0) (userExt : ExtHandler)
    (F : FrozenCallSafeSpec prog zlibPointerConfig (zlibExt userExt) gzreadTU_fn_gz_fetch
      (GzFetchPre prog gEnv m0 os0) (Zlib.Proof.Gzread.FrozenGzFetchPostCoh prog gEnv m0 os0))
    (L : FrozenCallSafeSpec prog zlibPointerConfig (zlibExt userExt) gzreadTU_fn_gz_load
      (GzLoadPre prog gEnv m0 os0) (FrozenGzLoadPostCoh prog gEnv m0 os0))
    (D : FrozenCallSafeSpec prog zlibPointerConfig (zlibExt userExt) gzreadTU_fn_gz_decomp
      (GzDecompPre prog gEnv m0 os0) (Zlib.Proof.Gzread.FrozenGzDecompPostCoh prog gEnv m0 os0))
    (AS : GzrdReadArmsB false prog (gzrdReadSpecs h userExt F L D).toContracts gEnv m0 os0)
    (AT : GzrdReadArmsB true prog (gzrdReadSpecs h userExt F L D).toTermSpecs.toContracts gEnv m0 os0) :
    FrozenCallSafeSpec prog zlibPointerConfig (zlibExt userExt) gzreadTU_fn_gz_read
      (GzReadPre prog gEnv m0 os0) (FrozenGzReadPostCohSH prog gEnv m0 os0) :=
  gzrdReadSpecA h userExt F L D
    ⟨AS.overflow, AS.copy,
      gzrd_read_loadArm h rfl L.sym_eq L.retTy_eq L.paramTys_eq L.variadic_eq
        (fun mS osS args _ hp => ⟨by
          show L.spec.pre mS osS args
          rw [L.pre_eq]; exact hp, fun rv m'' os'' hpo => by
          have hpo' : L.spec.post mS osS args rv m'' os'' := hpo
          rw [L.post_eq] at hpo'; exact hpo'⟩) AS.loadPost, AS.decomp⟩
    ⟨AT.overflow, AT.copy,
      gzrd_read_loadArm h (c := L.spec.toTermSpec.toCallContract) rfl L.sym_eq L.retTy_eq L.paramTys_eq
        L.variadic_eq
        (fun mS osS args hb hp => ⟨⟨hb rfl, by
          show L.spec.pre mS osS args
          rw [L.pre_eq]; exact hp⟩, fun rv m'' os'' hpo => by
          have hpo' : L.spec.post mS osS args rv m'' os'' := hpo
          rw [L.post_eq] at hpo'; exact hpo'⟩) AT.loadPost, AT.decomp⟩

end Zlib.Proof.GzreadRd
