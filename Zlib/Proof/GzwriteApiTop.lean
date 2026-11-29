import Zlib.Proof.GzwriteApiSpec
import Zlib.Proof.GzwriteApiBundle
import Zlib.Proof.GzwriteWrDecls
import Zlib.Proof.GzwriteApiFlush3

/-! # Top of the `gzwrite.c` upper layer (`Zlib.Proof.GzwriteApiTop`)

## Return-state table (round 3): `next_in − in` (`o`) and `avail_in` (`a`) at every return
Statement numbers are lines of the DSL text `Zlib/Gzwrite.lean` (patched source).  Entry: `GzStateInv` with
`hW3`, i.e. `o0 + a0 ≤ size` (or `a0 = 0`, `next_in` null / anywhere in `[in, in + 2·size]`); `size = 0` makes the
clause vacuous.  `gz_error` never touches `strm`.

`gzvprintf` (361-419):
| return (line) | condition | `o` | `a` | `o + a ≤ size` |
|---|---|---|---|---|
| 368 `Z_STREAM_ERROR` | `file == NULL` | — | — | no state |
| 373 `Z_STREAM_ERROR` | mode / err test | `o0` | `a0` | entry |
| 377 `state->err` | `gz_init` failed (`size = 0`) | — | `0` | vacuous (`size = 0`) |
| 380 `state->err` | `gz_zero` failed (157-158 / 139: `gz_comp` keeps `o + a`) | `0` or `o0+k` | `0` or `a0−k` | yes |
| 386 / 389 `state->err` | after `gz_vacate` (382) | `o1` | `a1` | unreachable: 382 returns 0 at 350 (`o1+a1 ≤ size`), `err = Z_OK` since 374 |
| 398 `0` | `len == 0`, `len ≥ size`, or truncated | `o1` (`0` if `a1 = 0`, 392) | `a1` | yes (vsnprintf writes `in[o1+a1, o1+a1+size)` ⊆ `2·size`) |
| 402 `state->err` | position overflow | `o1` | `a1` | yes |
| 414 `state->err` | second `gz_vacate` (408) returned 1 | `0` (357) | `a2 − len`, `a2 > size > len` | yes: `a2 − len = a1 − k ≤ a1 ≤ size` |
| 417 `state->err` | 408 returned 0, `err && !again` | `0` or `o1` | `≤ size − o` | yes |
| 418 `len` | 408 returned 0 | `0` (353 / 357) or `o1` (350) | `0`, `a2 ≤ size` (358), or `a1+len` with `o1+a1+len ≤ size` (349) | yes |
Here `(o1, a1)` is the state after 382-392 (`o1 + a1 ≤ size`), `k` the bytes consumed by the failing `gz_comp`,
`a2 = a1 + len − k` the residue memmoved to offset 0 at 356-357.  Between 405 (`avail_in += len`) and the end of
the second `gz_vacate` / line 410, `o + a ≤ o1 + a1 + len ≤ 2·size − 1` (the loose shape); no return sees it.

`gzclose_w` (492-524):
| return (line) | condition | `o` | `a` | `o + a ≤ size` |
|---|---|---|---|---|
| 500 `Z_STREAM_ERROR` | `file == NULL` | — | — | no state |
| 504 `Z_STREAM_ERROR` | `mode != GZ_WRITE` | `o0` | `a0` | clause not applicable (read handle) |
| 523 `ret` (`Z_OK` / `state->err` / `Z_ERRNO`) | always | — | — | handle freed (522), `view.closeGz`; before 511: `gz_zero` (506) and `gz_comp(Z_FINISH)` (509) keep `o + a ≤ size` (consumption advances `next_in` by exactly the consumed bytes, `GzCompPost`) |

**W3 conclusion.**  The lower agent's scenario (a failing `gz_comp` inside `gzvprintf` leaves the `2·size` shape) is
the call at line 351 inside the second `gz_vacate` (408): it leaves `o + a = o1 + a1 + len ≤ 2·size − 1`, but
`gz_vacate` does not return that state: 352-354 reset to `(0, 0)` or 356-357 memmove to `(0, a2)`; `a2 > size` is
returned as 1 (358) and line 410 restores `a2 − len ≤ size` before the return at 414.  The first `gz_vacate`
(382) cannot reach 351 under `hW3`.  So the scenario does NOT violate `hW3`: the unconditional clause
`o + a ≤ size` holds at every return of `gzvprintf` and `gzclose_w` (and of `gz_write`, `gzputc`, `gzflush`,
`gzsetparams`); the loose bound is needed only for `gz_comp`'s / `gz_vacate`'s internal pre (lines 405-410).
`hW3` is kept exactly (`GzwwW3`, `GzwriteWrW3.lean`).  Confirmed by the lower agent (coordinator, round 3).

## Hand-off, round 4 (supersedes rounds 1-3 where they differ)
Bundle: `frozenGzwriteSpecsR4 h userExt hInit2 D R hLFO hFin hVP hCW hW3 hW10 DP HTsp HRpc hgzprintf`
(`GzwriteApiTop4`).  The lower layer comes from `GzwriteLowerAll`: `gzInitSpecCWr`, `gzZeroSpecCF`, `gzCompSpecC2`,
`gzVacateSpecCF`.  The frozen `gz_comp` field is `gzwwCompF` (stack / drop lemmas `gzww_frozenCompPost_stack` /
`_drop`).
* `gz_write` closed: `gzwwWriteSpec h userExt hW3 I Zc Cc` (`GzwriteApiTop3`), with no loop hypotheses.
  `HSB := gzww_small_body` (`GzwriteWrSmallA..G`), and `HB6 := gzww_large_b6` (`GzwriteWrLargeG`).
  Hence `gzwrite`, `gzfwrite` and `gzputs` are closed.
* W14: one small-loop iteration can copy nothing (`have == size`).  Termination therefore uses the measure
  `2·len + [avail_in ≠ 0]` (`gzwwSmallMu`).  A successful `gz_comp(Z_NO_FLUSH)` drains `avail_in`.
* W15: `gzsetparams` calls `deflateParams`, but `gzwaSpecs` has no contract for it, so the round-3 `HTsp` over
  `gzwaSpecs` could not be proved.  The fix is the environment `gzwaSetpSpecs` (`gzwaSpecs` plus `DP`).
* `gzsetparams` (`GzwriteApiSetp2/3`) proves everything up to the `size` block: the mode / err / `direct` test,
  `gz_error`, the `level` / `strategy` early return, and `gz_zero`.
  Open: `HTsp : GzwaSetpTail3Hyp` (the `size` block with `gz_comp(Z_BLOCK)` + `deflateParams`, the two stores,
  `return Z_OK`).
  Missing tool: a store lemma for `gz_state` bytes `[96,104)`.  `gzStateInv_of_gz_mut` excludes `[96,112)`, and
  `gzww_inv_transfer` keeps every field at offset ≥ 24.
* Stack-slot generalisation (W13): `gzwa_modeTest`, `gzwa_errOk` and `gzwa_zeroIf` take any `stk`.
  `HRpc` (`gzputc` after `buf[1]`) is still open.
* `FrozenGzCloseWPost`: `gzclose_w` has no `modifies` clause, so `modSet = False` and the effect clause reduces to
  `TouchesBlock mr b ∨ mb b ∨ freed b → owned b`.  `owned` is the global library set, so the call may change or
  free blocks of every other handle and stream.  This does not block `hCW` itself, but a caller cannot frame
  other handles across it.  Corrected clause: `… → b ∈ gw.ownedList`, where `gw` is the closed handle's
  witness (`gz_state`, path, msg, in, out, deflate-state blocks).
* Still open: `hVP`, `hCW` (tails), `hgzprintf`.

## Hand-off, round 3 (supersedes rounds 1-2 where they differ)
Bundle: `frozenGzwriteSpecsR3 h userExt I Zc Cc CF hV hVP hCW hW3 hW10 HSB HB6 HTsp HRpc hgzprintf`
(`GzwriteApiTop3`; `I := gzInitSpecCWr h userExt hInit2`, `Zc := gzZeroSpecCWr h userExt I (gzwwCompC Cc)`,
`hV := gzVacateSpecC h userExt (gzwwCompC Cc)`; the frozen `gz_init` / `gz_zero` / `gz_write` fields are derived:
`gzwwInitF`, `gzwwZeroF`, `gzwwWriteSpecF`).
* `gz_write`: segments 1-6 proved (`GzwriteWrDecls`, `GzwriteWrInit`, `GzwriteWrRoom` (room / "position overflow"),
  `GzwriteWrBranch` (`len < size` split, `return put`)), the small-loop rule with head relation `GzwwSmallP`
  (`GzwriteWrSmall`, `GzwriteWrSmallP`); the large branch: rule + head relation `GzwwLargeP`
  (`GzwriteWrLarge`, `GzwriteWrLargeB`), the pending-input `gz_comp` (`GzwriteWrLargeA`), `next_in = buf` / `next_in
  = in` stores (`GzwriteWrStore`), loop body `n = min(len, UINT_MAX)`, `avail_in = n`, `ret = gz_comp(…)`,
  `n -= avail_in` (`GzwriteWrLargeC..F`); `gzww_inv_transfer` / `gzww_pos_store` (`GzwriteWrInvT`) for the
  `x.pos += n` stores.  Spec builder `gzwwWriteSpecOfVC` (`GzwriteWrSpec`), `gzwwWriteSpecR3` (`GzwriteApiTop3`).
  Open: `HSB : GzwwSmallBodyHyp` (one small-loop iteration), `HB6 : GzwwLargeB6Hyp` (large iteration from
  `x.pos += n`).
* `gzfwrite` closed: `gzwa_fwrite_if` (`GzwriteApiFwrite3`).  `gzputs` closed: `gzwaPutsSpecC h userExt hW3 Wc`
  (`GzwriteApiPuts2`).  `gzflush`, `gzwrite` closed (round 2).
* Open: `HTsp` (`gzsetparams` tail), `HRpc` (`gzputc` after the stack slot; the round-2 prefix lemmas assume an empty
  stack and need a stack-slot version), `hgzprintf`, internal `hVP` / `hCW` (`gzvprintf` / `gzclose_w` tails).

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
