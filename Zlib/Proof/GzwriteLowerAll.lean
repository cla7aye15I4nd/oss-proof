import Zlib.Proof.GzwriteCompInitRe
import Zlib.Proof.GzwriteLowerRest

/-! # The gzwrite lower layer, closed (`Zlib.Proof.GzwriteLowerAll`)

All in namespace `Zlib.Proof.Gzwrite`. Each takes `h`, `userExt`, `hInit2`, `D`, `R`, `hLFO` and `hFin` only
(`gzInitSpecCWr` needs just `h userExt hInit2`):

* `gzInitSpecCWr h userExt hInit2 : FrozenCallSpec … gz_init GzInitPre GzwriteWr.GzInitPostC`
* `gzCompSpecC  h userExt hInit2 D R hLFO hFin : FrozenCallSpec … gz_comp GzCompPre GzCompPostC`
* `gzCompSpecC2 h userExt hInit2 D R hLFO hFin : FrozenCallSpec … gz_comp GzCompPre GzwriteWr.GzCompPostC2`
  (`GzwriteCompInitRe.lean`; there is no `HI` any more. The old `HI` form is `gzCompSpecC2H` / `gzCompSpecC2F`.)
* `gzZeroSpecCF h userExt hInit2 D R hLFO hFin : FrozenCallSpec … gz_zero GzZeroPre GzwriteWr.GzZeroPostC`
* `gzVacateSpecCF h userExt hInit2 D R hLFO hFin : FrozenCallSpec … gz_vacate GzVacatePre FrozenGzVacatePost`

Rest-point variants (`GzwriteLowerRest.lean`, re-exported here):

* `gzInitSpecCWrR h userExt hInit2 : … gz_init GzInitPre GzInitPostCWrR`. Its post is `GzwriteWr.GzInitPostC` plus
  `GzWriteRest m'`.
* `gzCompSpecC2R h userExt hInit2 D R hLFO hFin : … gz_comp GzCompPre GzCompPostC2R`. Its post is `GzCompPostC2`
  plus "`size = 0` on entry → `GzWriteRest m'`". `gzCompSpecC2` is derived from it.
* `gzZeroSpecCFR h userExt hInit2 D R hLFO hFin : … gz_zero GzZeroPre GzZeroPostCR`. Its post is
  `GzwriteWr.GzZeroPostC` plus "rest point on entry → rest point at exit" (every return).
  The upper agent's `GzwaZeroRestHyp` over this post is `gzw_zeroRest`.
* `gzVacateSpecCFR … : … gz_vacate GzVacatePre GzwVacatePostR`. Its post is the frozen post, the coherent step,
  "rest point → returns 0", and "returns 1 → `avail_in` does not grow". `gzVacateSpecCFRa` is the same spec against
  `GzwVacatePostRA`, the upper agent's `GzwaVacatePostR` restated. The lemmas are `gzw_vacate_rest_ret0` and
  `gzw_vacate_r1_avail`.
* `deflate` against the frozen post: `gzCompSpecCWF`, `gzCompSpecC2WF`, `gzCompSpecC2RWF`, `gzZeroSpecCFWF`,
  `gzZeroSpecCFRWF`, `gzVacateSpecCFWF`, `gzVacateSpecCFRWF` and `gzVacateSpecCFRaWF`. Each takes `D` against
  `FrozenDeflatePost` and `hFin : GzwFinHyp`, and no `hLFO`.
  * The chain itself works against `GzwDeflPostX` (`GzwriteDeflXDef`, `…X` names in `GzwriteCompClosedF`).
  * The two conversions are `gzwDeflXOfW` and `gzwDeflXOfWF`.
  * `hFin` stays a parameter: `gz_comp`'s loop exit needs `status ≠ FINISH_STATE` at the ENTRY of the `deflate` call,
    which is the drain premise of the `deflate` post. The frozen `DeflateNotFinishState` states it at the exit.
* `gzw_zeroDrop` / `gzw_compDrop`: the upper agent's `GzwaZeroDropHyp` / `GzwaCompDropHyp`. Every frozen step
  frees the blocks it drops (`gzw_step_drop_freed`).
* `gzw_compPostC_rest`, `gzw_comp0Rest`, `gzw_initPostC_rest`, `gzw_vacatePost_rest0`, `gzw_vacatePost_r1`.

`FrozenGzInitPostC` now also carries `GzWriteRest m'`. The old form is `FrozenGzInitPostC0`, which the `gz_zero`
environment uses.

The parameters:

* `hInit2`: frozen `deflateInit2_`, with `DeflateInit2Pre` / `FrozenDeflateInit2Post`.
* `D`: `deflate`, with `DeflatePre` / `DeflatePostW`. `DeflatePostW` is the deflate side's post
  (`DeflateMainSpec.lean`).
* `R`: frozen `deflateReset`.
* `hLFO : GzwLFOHyp` and `hFin : GzwFinHyp`: the two `deflate` facts. Both are stated over `DeflatePostW`.

The body environment of `gz_comp` now carries the coherent `gz_init` contract `gzInitSpecC`, whose post is
`FrozenGzInitPostC`. `gzCompSpecs` is generic in the `gz_init` post.

## Hand-off for the gz spec pass

### A. Local strengthenings of frozen gz predicates that the proofs use

Each entry gives the local predicate, then the frozen predicate it strengthens, then the exact difference.

1. `GzwriteWr.GzInitPostC`, and its equivalent `FrozenGzInitPostC`, strengthen `FrozenGzInitPost`.
   * Difference: it adds `∀ gw, args = [.ptr gw.gzBid 0] → GzWriteStepPre m gw → ∃ gw', gw'.gzBid = gw.gzBid ∧
     FrozenGzWriteStepPost m gw m' gw'`.
   * This is the coherent step from the caller's own witness.
   * Used by: the export, the `gz_init` contract inside `gz_comp`, and `gz_zero`.
2. `GzCompPostW` (`GzwritePreds`) strengthens `FrozenGzCompPost`.
   * Difference: it adds `∀ gz sz, args.head? = some (.ptr gz 0) → size m = some sz → 0 < sz → readField? m' "in" =
     readField? m "in"`.
   * This is audit item 13.
3. `GzCompPostC` (`GzwriteZeroPreds`) strengthens `GzCompPostW`.
   * Difference: it adds `∀ gw flush, args = … → GzWriteStepPreCore false m gw → ∀ sz, size m = some sz → 0 < sz →
     ∃ gw', gw'.gzBid = gw.gzBid ∧ gw'.in? = gw.in? ∧ (gw.in? blocks unchanged) ∧
     FrozenGzWriteStepPostCore false m gw m' gw'`.
   * This is the coherent step when `size > 0`.
   * Used by: the export, `gz_zero` and `gz_vacate`.
4. `GzwriteWr.GzCompPostC2` strengthens `GzCompPostC`.
   * Difference: it adds the same coherent step when `size m = some 0`, without the `in?` clauses.
5. `GzwriteWr.GzZeroPostC`, and its equal `GzwZeroPostC`, strengthen `FrozenGzZeroPost`.
   * Difference: it adds `∀ gw, args = … → GzWriteStepPre m gw → ∃ gw', gw'.gzBid = gw.gzBid ∧
     FrozenGzWriteStepPost m gw m' gw' ∧ (ret = 0 → avail_in m' = some 0)`.
6. `GzCompPostZ` (`GzwriteZeroPreds`) strengthens `GzCompPostW`.
   * Difference: it adds `flush = 0 → ret = 0 → avail_in m' = 0`.
   * It is used only by the `gz_zero` termination files (`GzwriteZeroTerm`).
7. `GzwDeflatePostW` strengthens `FrozenDeflatePost` with the emit-tuple clause (item 1). The finished chain no
   longer uses it. The chain uses the deflate side's `DeflatePostW` plus `GzwLFOHyp` / `GzwFinHyp`.
8. `DeflateInit2PostW` equals `FrozenDeflateInit2Post` (`gzw_deflInit2PostW_eq`). It is not a strengthening.

`gz_vacate` is proved against the frozen `GzVacatePre` / `FrozenGzVacatePost`.

Items 1, 3, 4 and 5 exist because every frozen post quantifies its witness existentially (item 35). The
witness `gw` of a frozen post is tied to the pre-state only through `args`, so posts do not compose without a
coherence clause. Witness uniqueness (`gzw_gw_unique`, `gzw_gw_unique0`) makes these clauses provable.

### B. Audit items 1–53 still relevant to frozen predicates that finished proofs or bundles consume

Items 1–16 are in `GzwriteBase.lean`. Items 17 onward are in the round reports.

Still relevant:

* 1: `DeflatePost` termination clause. It is now carried as `DeflatePostW` (deflate side) plus `GzwLFOHyp`.
* 2 / 3 / 4: `GzStateInvBase` has `o + availIn ≤ 2*size`, against the tight `≤ size`.
  * This affects `GzVacatePre` / `GzVacatePost` (the r = 1 exit needs the looser post).
  * It bites `gz_write` / `gzvprintf`, not this layer. See also 38 / 44: tight at API boundaries, `2*size`
    inside.
* 7 / 8: `GzInitPost` lacks `next_in = NULL`. The `GzCompPost` `size = 0` branch gives only `GzStateInv`.
  * These are not blocking: `gzCompSpecC2` rebuilds what it needs from the invariant.
* 10: `DeflateEndPost` return set.
* 13: `in`-field clause of `GzCompPost`, see A.2.
* 17 / 21: the failure branch of `DeflateInit2Post` may rewrite the whole `z_stream`.
  * `gz_init` copes, through `gzInitErrRet2`'s reads.
* 18 / 41 / 49: the `deflate` facts. 18 is termination, `GzwLFOHyp` / `GzwDeflateLastFlushOut`. 41 is `GzwFinHyp`.
  49 is that the post still holds at r = −2.
  * All three are facts `DeflatePostW` must provide.
* 20: `gz_zero` needs a successful `gz_comp(Z_NO_FLUSH)` to drain input, see A.6.
* 35 / 37 / 53: existential witnesses. 37: the coherence in `GzCompPostC` covers `size > 0` only.
  53: HI is not derivable afterwards.
  * These are why A.1, A.3, A.4 and A.5 exist. 53 is now discharged in the proof, but a frozen fix
    (tying `gw` to the pre-state) would remove A.1 and A.3–A.5.

Internal only, consumed by nobody else:

* 5, 6, 9, 11, 12, 14 and 15 need no change.
* 19: libc `write` progress.
* 22–34: local hypothesis and invariant shapes of the `gz_init` / `gz_comp` / `gz_zero` proofs. One example is 27,
  `GzCompFlushOut` clause 2.
* 36: `GzDirInv`.
* 39: `GzCompLoopResX`.
* 40 / 45 / 51: `GzCompFlushOut`.
* 42 / 52: `GzwCompLoopEntry` and `GzwRDS`.
* 43: the measure with `flush`.
* 46: `GzwRD`.
* 47 / 50: `GzPendInv` / `GzPendInvAt`.
* 48: the false-mode `gz_error` copies.
-/
