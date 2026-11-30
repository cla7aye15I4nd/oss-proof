import Zlib.Proof.Gzwrite.Api.Spec
import Zlib.Proof.Gzwrite.Api.Bundle
import Zlib.Proof.Gzwrite.Wr.Decls
import Zlib.Proof.Gzwrite.Api.Flush3

/-! # Top of the `gzwrite.c` upper layer (`Zlib.Proof.GzwriteApiTop`)

## Return-state table (round 3): `next_in − in` (`o`) and `avail_in` (`a`) at every return
Statement numbers are lines of the DSL text `Zlib/Code/gzwrite.c.lean` (patched source).  Entry: `GzStateInv` with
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

## Hand-off, round 8: `gzvprintf` (`GzwriteApiVprintf2` … `Vprintf9`, `Vprintf10a`)
* Corrected spec `GzwaVprintfPreC` / `GzwaVprintfPostC` (frozen ∧ rest point; W22).  `gzwa_vprintf_vc_of_tail10`
  proves the `vcFn` through the `vsnprintf` call from `I` (`GzInitPostCWrR`), `Zc` (`GzZeroPostCR`), `V`
  (`gz_vacate` with `GzwaVacatePostR`: the coherent step and "a call at a rest point returns 0", a lower-layer
  obligation) and the libc `vsnprintfSpec`; `gzwa_vp_seg10` adds the `len` test.  Open: `GzwaVprintfTail11HypC`
  (overflow test; its exit is `gzwa_vp_ovf`), the accounting stores and the second `gz_vacate` (whose return-1 repair
  needs "returned `avail_in ≤` entry `avail_in`" from the lower layer).
* `vsnprintf` model vs contract: the model needs a `printfFmtOk` format (given by `safe_fmt`, unchanged since entry
  by disjointness), a writable destination, and the `.vaList true` token; it never reads the variadic arguments and
  returns an arbitrary `int` (handled: `(unsigned)len >= size` with `size < 2^31` rejects negatives).

## Hand-off, round 7 (supersedes rounds 1-6 where they differ)
Bundle: `frozenGzwriteSpecsR7 h userExt hInit2 D R DP hLFO hFin HPT hVP hCW hgzprintf` (`GzwriteApiTop5`).
* `HWr` is gone.  `GzWritePostC` carries `GzWriteRest m gz → GzWriteRest m' gz`, and `gzwa_writeRest` derives
  `GzwaWriteRestHyp` from it.
  - Every exit of `gz_write` re-establishes the rest point.
  - Paths before the loops: the implication is threaded through `GzwwRest4Hyp`, `Rest5Hyp`, `Rest6Hyp` and
    `GzwwBranchHyp`.
  - Small loop: the rest point is computed locally after the `memcpy` (`o + a + copy ≤ size`).  `gz_comp` keeps
    it (`gzwa_rest_comp`).
  - Large loop: the exits reset to `(next_in = in, avail_in = 0)`.
  - `GzwwJoin` carries the implication.
* `HI` / `HL` are gone: `gz_init`, `gz_comp` and `gz_zero` are taken with the lower R posts (`GzInitPostCWrR`,
  `GzCompPostC2R`, `GzZeroPostCR`); `GzwaZeroRestHyp` is `gzwa_zeroRest`.  gzwrite, gzfwrite, gzputs, gzputc,
  gzflush and gzsetparams depend only on `hInit2`, `D`, `R`, `DP`, `hLFO`, `hFin`.
* `gzclose_w`: `GzwriteApiCloseW4` proves the zero-if segment (`gzwa_cw_seg1`) and the `gz_comp(Z_FINISH)`
  segment (`gzwa_cw_seg2`).  The remaining hypothesis is `GzwaCloseWTail3HypC`: the `size` block, the
  `gz_error` / `free` / `close` / `free` tail, and the final effect.
* The `gzclose_w` helpers no longer depend on the read side: `GzwriteApiCloseW1` holds copies.

## Hand-off, round 6 (supersedes rounds 1-5 where they differ)
Bundle: `frozenGzwriteSpecsR6 h userExt hInit2 D R DP hLFO hFin HPT HWr HL hVP hCW hgzprintf` (`GzwriteApiTop5`).
`hW3` and `hW10` are gone.
* `hW10`: `gzwa_zlibInvGap` (from `ZlibInv.strerrorApart` and `ZlibInv.gzWriteRest`).
* `GzwaPre` carries the rest point `GzwaRest` (a copy of `GzWriteRest`), and `GzwaPost` re-establishes it at every
  public return.
* Inside `gz_write`, `hW3` is replaced by `GzwwTight` threaded through `GzwwRest4Hyp` / `Rest5Hyp` / `Rest6Hyp` /
  `GzwwBranchHyp`.  It comes from `GzWritePreT` at entry, and from `avail_in = 0` after a successful
  `gz_init` / `gz_zero` (`gzww_tight_of_avail0`).
* Public callers build `GzWritePreT` from the rest point (`gzwa_preT_of_rest`).
* Named obligations left:
  - `HWr : GzwaWriteRestHyp`: `gz_write` ends at a rest point.  Plausible: the large path resets
    `next_in = in` with `avail_in = 0`, and the small path keeps `o + a ≤ size`.  It needs rest facts on
    `gz_comp`'s post.
  - `HL : GzwaLowerRest`: rest points after `gz_zero` and after `gz_comp` with `size = 0`.  The corrected lower
    posts do not carry them.
  - `HPT : GzwaFrozenWriteTightHyp` (W21): the frozen `gz_write` field's pre `GzWritePre` lacks the rest point.
    It is not derivable, because `GzwwW3` is false.  The frozen field should take `GzWritePre ∧ GzWriteRest`.
* `gzclose_w`: `GzwriteApiCloseW2` / `W3` hold the write copies of the `gzclose_r` closing lemmas.
  - `gzwa_zlibInv_remove_gz`.
  - `GzwaCloseWPostC`: the effect restricted to `gw.ownedList` and `errno`.
  - The frame lemmas.
  - `gzwaCloseWSpecC`, `gzwa_gzclose_w_safeC`.
  - `gzwa_gzclose_w_closed`, modulo the named tail `GzwaCloseWTailHypC`.
  As on the read side, the frozen `hCW` field (frozen post, open drop obligation) stays a parameter.
* Setparams uses `HL.1` (`gz_zero`) and `HL.2` (`gz_comp`, `size = 0`); gzflush uses `HL`; gzputc uses `HL.1`
  and `HWr`.

## Hand-off, round 5 (supersedes rounds 1-4 where they differ)
Bundle: `frozenGzwriteSpecsR5 h userExt hInit2 D R DP hLFO hFin hW3 hW10 hVP hCW hgzprintf` (`GzwriteApiTop5`).
* `gzsetparams` is closed: `gzwaSetpSpecC h userExt Zc Cc DP`.
  - `GzwriteApiSetp{,2..7}` cover the mode / err / `direct` test, `gz_error`, the early return on equal
    `level` / `strategy`, and `gz_zero`.
  - They also cover the `size` block: `gz_comp(Z_BLOCK)`, then `deflateParams` against `DP`.
    `DeflateParamsPre` is built by `gzwa_setp_dpPre`, from the deflate branch of the invariant and
    `gzw_rd_of_inv`.
  - The invariant after `deflateParams` comes from `gzwa_inv_dp` and `gzwa_setp_dpPost`.
  - The final pieces are the two stores (`gzwa_setp_tail4`) and `return Z_OK`.
* `gzputc` is closed: `gzwaPutcSpecF … hW3 (gzwa_putc_fast h hW3 (gzwa_putc_store h))` over `gzwaPutcSpecs`
  (`GzwriteApiPutc{,2..7}`).
  - The prefix runs on the allocated memory (`gzwaPre_mono`), and every return goes through `gzwa_putc_ret`
    (`gzwaPost_drop`).
  - The `gz_write(state, buf, 1)` path drops the slot before and after the call (`gzwa_slot_of_write`,
    `FrozenGzWriteStepPostCore.drop`).
  - The fast path is three local steps: `gzww_in_bytes_step`, `gzww_strm_store`, `gzww_pos_store`.
* W16 (`level` / `strategy`): no invariant clause constrains the values of `gz_state.level` / `strategy`.
  `GzStateInvBase` and `GzResetPre` only require that both read as `int`s.
  - The stores are therefore a pure frame fact (`gzwa_inv_lvst`, bytes `[96,104)`).
  - `gzsetparams` stores `level` / `strategy` whatever `deflateParams` returns, and also when `size == 0`.
  - Example: after `gzsetparams(f, 99, 0)`, a later `gz_init` passes 99 to `deflateInit2`.
    That call fails with `Z_STREAM_ERROR`, which goes to the `gz_init` error exit. This is safe and needs no
    clause.
* W17: `deflateParams` needs `direct = 0`, but the write step does not carry it.
  - It is carried through `gz_error` (bytes `[120,136)`), `gz_zero` (`direct` in its preserved-field list,
    added to `gzwa_zeroIf`) and `gz_comp`.
* W18: `gzputc` calls `gz_write`, which `gzwaSpecs` lacks. The new environment `gzwaPutcSpecs` adds it.
  Round 4's `HRpc` over `gzwaSpecs` could not be proved.
* W19: the fast path's `x.pos++` needs `skip = 0`, because the invariant has `pos + skip ≤ GZ_OFF_MAX`.
  - The write step does not carry it.
  - It comes from `gz_zero`'s post (`r = 0 → skip = 0`), and `gzwa_zeroIf` now passes it on.
* Still open: `hVP` (`gzvprintf` tail), `hCW` (`gzclose_w` tail), `hgzprintf`.
  The `deflateEnd` spec will enter with `hCW`.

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


