import Zlib.Proof.GzwriteApiSpec
import Zlib.Proof.GzwriteApiBundle
import Zlib.Proof.GzwriteWrDecls
import Zlib.Proof.GzwriteApiFlush3

/-! # Top of the `gzwrite.c` upper layer (`Zlib.Proof.GzwriteApiTop`)

## Hand-off, round 2 (supersedes the round-1 list below where they differ)
`hW3 : GzwwW3 prog gEnv` (exact clause and the W11 analysis at the top of `GzwriteWrW3.lean`), `hW10`.
Closed body specs (parameters: lower-layer specs in the corrected types, `hW3`, `hW10` only):
* `gzflush`: `gzwaFlushSpecC h userExt Zc Cc` and `gzwa_gzflush_closed h userExt Zc Cc hW10`
  (`GzwriteApiFlushTop`); segments `GzwriteApiFlush{,2,3,4}`.
* `gzwrite`: `gzwaWriteSpecC h userExt hW3 Wc` and `gzwa_gzwrite_closed h userExt hW3 hW10 Wc`
  (`GzwriteApiWrite3`), `Wc : … gz_write GzWritePreT GzWritePostC`.
Reusable segments: `gzwa_modeTest`, `gzwa_errOk`, `gzwa_zeroIf`, `gzwa_errLit_step` (+ `gzwa_err_after`),
`gzwa_comp_inv5` (`checkWriteIn` restore after `gz_comp`), `gzwa_frozenStep_clearMsg`, `gzwaSpecOfVC`.
Started, with narrowed continuations: `gz_write` segments 1-4 (`GzwwRest5Hyp`, `GzwriteWrInit`), `gzfwrite`
(`GzwaFwriteIfHyp`, after `len = nitems * size`), `gzputs` (`GzwaPutsTailHyp`, after `gz_error`), `gzputc`
(`GzwaPutcRestHyp`, after the `buf[1]` stack slot), `gzsetparams` (`GzwaSetpTailHyp`, after `strm = &state->strm`),
`gzclose_w` (`GzwaCloseWTailHyp`, after the mode test; null / non-write exits proved), `gzvprintf`
(`GzwaVprintfTailHyp`, after `strm = &state->strm`; null exit proved).  Bundle: `frozenGzwriteSpecsR2`
(`GzwriteApiTop2`).

## Hand-off (round 1)

Files (all compile; no placeholders, no axioms, 0 warnings):
* `GzwriteWrBase`: audit (call graph, frozen interfaces, findings W1-W9), corrected predicates `GzInitPostC`,
  `GzZeroPostC`, `GzCompPostC2`, `GzWritePostC`, `GzVacatePostC`, `GzwwTight`, `GzWritePreT` with `.toFrozen`, and the
  all-hypotheses bundle `GzwriteWr.frozenGzwriteSpecs`.
* `GzwriteApiBase`: `gzwa_gzclose_w_safe` (from the `gzclose_w` field).
* `GzwriteApiStep`: body interface `GzwaPre` / `GzwaPost`, `GzwaInvStep`, bridge `gzwa_safe_of_body`, and
  `gzwa_{gzflush,gzputc,gzsetparams,gzwrite,gzfwrite,gzputs}_safe` from `GzwaInvStep` + body spec.
* `GzwriteApiCongr`, `GzwriteApiInv`, `GzwriteApiInv2`: `gzwa_invStep : (∀ …, ZlibInv … → GzwaStrerrorApart v os) →
  GzwaInvStep` (finding W10: `ZlibInv` lacks "no stream cell is the strerror buffer").
* `GzwriteApiBundle`: `frozenGzwriteSpecsB` (bundle from body specs).
* `GzwriteApiFlush`, `GzwriteApiFlush2`, `GzwriteApiSpec`: `gzflush` segments 1-3 (entry, mode test, `gz_error`,
  flush range test; `gzwa_frozenStep_clearMsg` = the `gz_error(state, Z_OK, NULL)` write step, reusable by every
  public write function) and `gzwaFlushSpec`; remaining: `GzwaFlushTail3Hyp` (`skip`/`gz_zero`, `gz_comp`, return).
  For the `gz_comp` step the continuation must restore `checkWriteIn` from `GzCompPost`'s `next_in` progress clause
  (`gzwInv_restore` only covers `next_in = in`), and for `size = 0` needs W2's `GzCompPostC2`.
* `GzwriteWrDecls`: `gz_write` segments 1-2 (declarations, `len == 0`) against `GzWritePreT` / `GzWritePostC`;
  remaining: `GzwwRestHyp`.
* `GzwriteApiFlush3`: `gzflush` segment 4 (`skip && gz_zero(state) == -1`, against a coherent `gz_zero` spec with
  post `GzZeroPostC`, steps composed by `gzw_frozenStepPost_trans`); remaining: `GzwaFlushTail4Hyp`
  (`(void)gz_comp(state, flush); return state->err;`).
* this file: `gzwa_gzflush_safe2` / `gzwa_gzflush_safe3` and the bundle `frozenGzwriteSpecsT` with `Bflush` replaced
  by `GzwaFlushTail3Hyp`.

Next steps, in order: (1) `GzwaFlushTail4Hyp` (needs `GzCompPostC2` and a `checkWriteIn` restore from `GzCompPost`'s
`next_in` progress clause);
(2) `gzsetparams` (same prefix: reuse `gzwa_flush_*` patterns, then `deflateParams` against `FrozenDeflateParamsPost`);
(3) `gzputc` (fast path; slow path through a coherent `gz_write` spec); (4) `GzwwRestHyp` once W3 is fixed in
`GzStateInvBase` (otherwise only against `GzWritePreT`, which public callers cannot supply). -/

namespace Zlib.Proof.GzwriteApi
open C99 C99.Sem C99.Proof C99.Proof.VCGen Zlib.Spec Zlib.Gzwrite Zlib.Proof Zlib.Proof.GzlibCore

/-- `gzflush_safe` from W10 and the `gzflush` tail continuation. -/
theorem gzwa_gzflush_safe2 {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState}
    {userWrite : BlockSet} {userExt : ExtHandler} (h : InitLibzAllProps prog gEnv m0 os0)
    (hW10 : ∀ v owned m os, ZlibInv prog gEnv m0 os0 v owned m os → GzwaStrerrorApart v os)
    (specs : SpecEnv prog zlibPointerConfig (zlibExt userExt))
    (hlu_e : specs.toContracts "gz_error" = some (gz_errorCoreSpec h userExt).spec.toCallContract)
    (HT3 : GzwaFlushTail3Hyp prog gEnv m0 os0 specs.toContracts) :
    ContractSafe prog gEnv (zlibExt userExt) (ZlibInv prog gEnv m0 os0) userWrite gzflush_contract :=
  gzwa_gzflush_safe h (gzwa_invStep hW10) (gzwaFlushSpec h userExt specs hlu_e HT3)

/-- `gzflush_safe` from W10, a coherent `gz_zero` spec and the segment-5 continuation. -/
theorem gzwa_gzflush_safe3 {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState}
    {userWrite : BlockSet} {userExt : ExtHandler} (h : InitLibzAllProps prog gEnv m0 os0)
    (hW10 : ∀ v owned m os, ZlibInv prog gEnv m0 os0 v owned m os → GzwaStrerrorApart v os)
    (specs : SpecEnv prog zlibPointerConfig (zlibExt userExt))
    (hlu_e : specs.toContracts "gz_error" = some (gz_errorCoreSpec h userExt).spec.toCallContract)
    (Zc : FrozenCallSpec prog zlibPointerConfig (zlibExt userExt) gzwriteTU_fn_gz_zero
      (GzZeroPre prog gEnv m0 os0) (GzwriteWr.GzZeroPostC prog gEnv m0 os0))
    (hlu_z : specs.toContracts "gz_zero" = some Zc.spec.toCallContract)
    (HT4 : GzwaFlushTail4Hyp prog gEnv m0 os0 specs.toContracts) :
    ContractSafe prog gEnv (zlibExt userExt) (ZlibInv prog gEnv m0 os0) userWrite gzflush_contract :=
  gzwa_gzflush_safe2 h hW10 specs hlu_e (gzwa_flush_tail3 h Zc hlu_z HT4)

/-- The bundle with `gzflush`'s body spec reduced to `GzwaFlushTail3Hyp`. -/
noncomputable def frozenGzwriteSpecsT {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState} {userWrite : BlockSet}
    (h : InitLibzAllProps prog gEnv m0 os0) (userExt : ExtHandler)
    (I : FrozenCallSpec prog zlibPointerConfig (zlibExt userExt) gzwriteTU_fn_gz_init
      (GzInitPre prog gEnv m0 os0) (FrozenGzInitPost prog gEnv m0 os0))
    (Z : FrozenCallSpec prog zlibPointerConfig (zlibExt userExt) gzwriteTU_fn_gz_zero
      (GzZeroPre prog gEnv m0 os0) (FrozenGzZeroPost prog gEnv m0 os0))
    (CF : FrozenCallSpec prog zlibPointerConfig (zlibExt userExt) gzwriteTU_fn_gz_comp
      (GzCompPre prog gEnv m0 os0) (FrozenGzCompPost prog gEnv m0 os0))
    (hW : FrozenCallSpec prog zlibPointerConfig (zlibExt userExt) gzwriteTU_fn_gz_write
      (GzWritePre prog gEnv m0 os0) (FrozenGzWritePost prog gEnv m0 os0))
    (hV : FrozenCallSpec prog zlibPointerConfig (zlibExt userExt) gzwriteTU_fn_gz_vacate
      (GzVacatePre prog gEnv m0 os0) (FrozenGzVacatePost prog gEnv m0 os0))
    (hVP : FrozenCallSpec prog zlibPointerConfig (zlibExt userExt) gzwriteTU_fn_gzvprintf
      (GzVprintfPre prog gEnv m0 os0) (FrozenGzVprintfPost prog gEnv m0 os0))
    (hCW : FrozenCallSpec prog zlibPointerConfig (zlibExt userExt) gzwriteTU_fn_gzclose_w
      (GzCloseWPre prog gEnv m0 os0) (FrozenGzCloseWPost prog gEnv m0 os0))
    (hW10 : ∀ v owned m os, ZlibInv prog gEnv m0 os0 v owned m os → GzwaStrerrorApart v os)
    (specsF : SpecEnv prog zlibPointerConfig (zlibExt userExt))
    (hlu_e : specsF.toContracts "gz_error" = some (gz_errorCoreSpec h userExt).spec.toCallContract)
    (HT3 : GzwaFlushTail3Hyp prog gEnv m0 os0 specsF.toContracts)
    (Bputc : FrozenCallSpec prog zlibPointerConfig (zlibExt userExt) gzwriteTU_fn_gzputc
      (GzwaPre prog gEnv m0 os0 0 GzwaExtraI32) (GzwaPost prog gEnv m0 os0 0 GzwaRetI32))
    (Bsetp : FrozenCallSpec prog zlibPointerConfig (zlibExt userExt) gzwriteTU_fn_gzsetparams
      (GzwaPre prog gEnv m0 os0 0 GzwaExtraI32I32) (GzwaPost prog gEnv m0 os0 0 GzwaRetI32))
    (Bwrite : FrozenCallSpec prog zlibPointerConfig (zlibExt userExt) gzwriteTU_fn_gzwrite
      (GzwaPre prog gEnv m0 os0 0 GzwaExtraWrite) (GzwaPost prog gEnv m0 os0 0 GzwaRetI32))
    (Bfwrite : FrozenCallSpec prog zlibPointerConfig (zlibExt userExt) gzwriteTU_fn_gzfwrite
      (GzwaPre prog gEnv m0 os0 3 GzwaExtraFwrite) (GzwaPost prog gEnv m0 os0 3 GzwaRetU64))
    (Bputs : FrozenCallSpec prog zlibPointerConfig (zlibExt userExt) gzwriteTU_fn_gzputs
      (GzwaPre prog gEnv m0 os0 0 GzwaExtraPuts) (GzwaPost prog gEnv m0 os0 0 GzwaRetI32))
    (hgzprintf : ContractSafe prog gEnv (zlibExt userExt) (ZlibInv prog gEnv m0 os0) userWrite gzprintf_contract) :
    FrozenGzwriteSpecs prog gEnv m0 os0 userWrite userExt :=
  frozenGzwriteSpecsB h userExt I Z CF hW hV hVP hCW hW10 (gzwaFlushSpec h userExt specsF hlu_e HT3)
    Bputc Bsetp Bwrite Bfwrite Bputs hgzprintf

end Zlib.Proof.GzwriteApi
