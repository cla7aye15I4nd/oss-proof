import Zlib.Proof.Gzread.Rd.Loop.Loop40

/-! # `gz_read`: the spec with the `COPY` arm proved; remaining hypotheses `GzrdReadArmsC` (overflow arm, copy arm,
`GZIP` arm) in both modes (`Zlib.Proof.GzreadRdLoop41`)

## Hand-off (end of round 3; supersedes the note in `GzreadRdLoop38`)
Proved for the loop of `gz_read`: dispatch, `eof` arm, `gz_fetch` arm, the `COPY` arm (`gzrd_read_loadArm` with
`gzrd_load_post`), the accounting and back edge for any arm reaching `GzrdAfterArm` (`gzrd_read_afterArm`), and the
exit (`gzrd_read_exit`, `gzrd_read_ret`).  Open: the overflow arm (R12: the frozen `GzRoomPost` does not give
`r = 0 → x.pos > 0`, needed to keep `0 ≤ x.pos + x.have` after `x.have = 0`), the copy arm (`memcpy`, `x.next += n`,
`x.have -= n`, `if (state->err) err = -1;` to `GzrdAfterArm`), the `GZIP` arm (`avail_out = n; next_out = buf;
err = gz_decomp(state); n = x.have; x.have = 0;` to `GzrdAfterArm`; the decomp post has `checkReadX = false`,
restored by `x.have = 0`). -/

namespace Zlib.Proof.GzreadRd
open C99 C99.Sem C99.Proof C99.Proof.VCGen Zlib.Spec Zlib.Gzread Zlib.Proof Zlib.Proof.GzlibCore
set_option maxRecDepth 200000

structure GzrdReadArmsC (strict : Bool) (prog : Prog) (contracts : ContractEnv) (gEnv : Env) (m0 : Mem)
    (os0 : OSState) : Prop where
  overflow : GzrdArmObl strict prog contracts gEnv m0 os0
    (fun mR gw1 r => r = 0 ∧ (∃ xh, readNatField? prog.tags mR (.ptr gw1.gzBid 0) "gzFile_s" "have" = some xh ∧ xh ≠ 0) ∧
      ∀ xPos, readIntField? prog.tags mR (.ptr gw1.gzBid 0) "gzFile_s" "pos" = some xPos → xPos = 2 ^ 63 - 1)
    (gzrdOverflowBlk :: gzrdS5 :: gzrdAcct)
  copy : GzrdArmObl strict prog contracts gEnv m0 os0
    (fun mR gw1 r => ∃ xh, readNatField? prog.tags mR (.ptr gw1.gzBid 0) "gzFile_s" "have" = some xh ∧ xh ≠ 0 ∧
      r.toNat ≠ 0) (gzrdCopyArm :: gzrdAcct)
  decomp : GzrdArmObl strict prog contracts gEnv m0 os0
    (fun mR gw1 r => GzrdBigArm prog.tags mR gw1.gzBid 2 r) (gzrdDecompArm :: gzrdAcct)

/-- `gz_read` against `FrozenGzReadPostCoh`, from the overflow, copy and `GZIP` arm obligations in both modes. -/
noncomputable def gzrdReadSpecC {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState}
    (h : InitLibzAllProps prog gEnv m0 os0) (userExt : ExtHandler)
    (F : FrozenCallSafeSpec prog zlibPointerConfig (zlibExt userExt) gzreadTU_fn_gz_fetch
      (GzFetchPre prog gEnv m0 os0) (Zlib.Proof.Gzread.FrozenGzFetchPostCoh prog gEnv m0 os0))
    (L : FrozenCallSafeSpec prog zlibPointerConfig (zlibExt userExt) gzreadTU_fn_gz_load
      (GzLoadPre prog gEnv m0 os0) (FrozenGzLoadPostCoh prog gEnv m0 os0))
    (D : FrozenCallSafeSpec prog zlibPointerConfig (zlibExt userExt) gzreadTU_fn_gz_decomp
      (GzDecompPre prog gEnv m0 os0) (Zlib.Proof.Gzread.FrozenGzDecompPostCoh prog gEnv m0 os0))
    (AS : GzrdReadArmsC false prog (gzrdReadSpecs h userExt F L D).toContracts gEnv m0 os0)
    (AT : GzrdReadArmsC true prog (gzrdReadSpecs h userExt F L D).toTermSpecs.toContracts gEnv m0 os0) :
    FrozenCallSafeSpec prog zlibPointerConfig (zlibExt userExt) gzreadTU_fn_gz_read
      (GzReadPre prog gEnv m0 os0) (FrozenGzReadPostCohSH prog gEnv m0 os0) :=
  gzrdReadSpecB h userExt F L D ⟨AS.overflow, AS.copy, gzrd_load_post, AS.decomp⟩
    ⟨AT.overflow, AT.copy, gzrd_load_post, AT.decomp⟩

end Zlib.Proof.GzreadRd
