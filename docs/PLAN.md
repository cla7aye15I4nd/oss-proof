# Targets and Plan

What `oss-proof` is for, where it stands, and what is done next.
[UB-STANDARD.md](UB-STANDARD.md) lists the rules, [SEMANTICS.md](SEMANTICS.md) describes the
model and its tests, and [AGENTS.md](../AGENTS.md) holds the working rules. This file is the only
place for targets and order of work; when it changes, change it here.

## 1. Targets

The goal: **prove that a real, unmodified C function has no memory-safety bug**, for every input
its contract allows, against one fixed definition of undefined behaviour.

| ID | Target | Done when |
|---|---|---|
| T1 | **A fixed standard.** One written list of what is UB: C2y on x86-64 Linux with Clang, no switches | UB-STANDARD has no `gap` row and no open item |
| T2 | **A semantics that is right.** One executable function, `Semantics.step` with `Libc.call`, and every test runs that function | The whole corpus and upstream `curl`'s own test suite run on it and agree with Clang; every UB report Clang does not make is a named `stricter` row |
| T3 | **A sound logic.** Every proof rule is proved against the semantics | Kept at all times: 0 `sorry`, 0 custom `axiom`, kernel at most 2,000 lines |
| T4 | **A small spec language.** A contract (`requires` / `ensures`) on a `c_fn`, written only for public entry points | Every proved project states its claim in that form and nowhere else |
| T5 | **An engine for big functions.** Automation that proves a large function piece by piece, not only small functions whole | `curl`'s large functions (`operate`, the option parser) go through without a hand proof per statement |
| T6 | **A real result.** `curl`'s `main(argc, argv)` is memory safe, with nothing assumed about `curl`'s own code | `Curl.Final.safety` holds with `extraTUs = []` |

T1 to T3 are the base. T6 is worth only as much as the base: a theorem about a wrong semantics
proves nothing about C.

## 2. Where It Stands (2026-12-09)

| Target | State |
|---|---|
| T1 | Written. Unsound gaps G1, G4, G5, G10 and feature gaps G2, G3, G6, G7 are closed; G8/G9 partially remaining; 3 open items |
| T2 | One function (`Semantics.step` + `Libc.call` with 416 externals), O(1) `Array`-backed `Mem` & `TreeMap` `LocalEnv`/`Program`. Litmus 64/64, local corpus 67/67 (exit + `stdout` + UB). Extended corpus: 1,389 of 1,599 agree with Clang in 1.16 s (0 mismatches, 0 missed UB, 203 extra UB). Upstream `curl` CLI tests run live on `Semantics.step` via `Tests.IoOracle` + `os_bridge` + `oss-proof diff-curl` (16-shard CI matrix) |
| T3 | Holds. Kernel 1,952 / 2,000 lines. `DemoCli.Final.safety` and `Curl.Final.safety` use only Lean's standard axioms. 12 externals have a logic summary. A function that takes a struct by value cannot be verified yet |
| T4 | In use for `main` of `DemoCli` and `curl` |
| T5 | `VCGen` and the loop, call and struct rules exist in `Logic/Interface/`. Proving a function in pieces is not built |
| T6 | 5 of 235 units are linked. Proved and gated: `main`, `main_checkfds`, `tool_init_stderr`, `curlx_mstotv`, `curlx_tvtoms`. Assumed: 4 callees (`errorf`, `globalconf_init`, `operate`, `globalconf_free`), which stand for almost all of `curl`. The proof for `curlx/strcopy.c` (`Curl/Proof/CurlxStrcopy.lean`) builds but is not imported by `Curl/Proof.lean`, so the gate does not check it. `curlx/dynbuf.c` is linked and has a model (`Curl/Math/Dynbuf.lean`) but no checked proof |

## 3. Plan

Two tracks. The semantics track goes first where they touch: a change to a rule can break a proof,
so proofs are scaled up only on rules that are already tested.

### Track A: the semantics (T1, T2)

| Step | Work | Finished when |
|---|---|---|
| A1 | **Done.** Closed G1 (`snprintf` args), G4 (one-past-end `==`), G5 (partial bit-fields), G10 (struct temporary lifetime) | Each has regression & litmus tests; removed from UB-STANDARD gaps |
| A2 | **In progress.** Triaged major G9 blockers (flex arrays, union members, fnPtr casts, braced string inits); 203 extra UB remain across 1,599 corpus tests | Each remaining case is a fix or named `stricter` row |
| A3 | **Done (core) / ongoing.** `va_list`/`va_arg` (G3), N3322 `memmove`/`memset` (G2), real callbacks (`ExtOutcome.callFn`), and 416 C11/POSIX externals in `Libc/` | Corpus & `curl` run on `Libc.call`; remaining obscure externals tracked in G8 |
| A4 | **Done.** `stdout` capture + 4096-byte glibc buffering + G7 comparison enabled in `oss-proof diff` | Output is compared across all 1,599 corpus tests with 0 mismatches |
| A5 | **Done.** `Array`-backed `Mem` with FBIP `RC = 1` linear ownership + `TreeMap` `LocalEnv`/`Program` | 1,599 corpus tests evaluate in 1.16 s; heavy `curl` tests complete in ~10 s |
| A6 | **Done.** 416 `Libc` externals + `Tests.IoOracle` + `os_bridge.rs` Linux syscall `Oracle` proxy | `curl --version` and live HTTP/FTP/proxy/cookie/formpost transfers pass on `Semantics.step` |
| A7 | **Active in CI.** Native `oss-proof diff-curl` driving upstream `runtests.pl` (16-shard CI matrix) | All runnable upstream `curl` CLI tests pass across 16 CI shards with 0 UB / 0 leaks |
| A8 | **In progress.** Option-A libraries (OpenSSL, zlib, brotli, zstd, nghttp2, nghttp3, ngtcp2, libssh2, libpsl, libidn2, libunistring, c-ares, gsasl, krb5, openldap) translated (3,092 TUs) | All 3,092 TUs load & execute end-to-end under `diff-curl` |

A1 and A2 come first because they are the only steps that can make an existing theorem wrong or a
future proof fail for a wrong reason. A3 to A5 are needed before A6: `curl` prints through
variadic functions and runs for millions of steps.

### Track B: the proofs (T3 to T6)

| Step | Work | Finished when |
|---|---|---|
| B1 | Import the `strcopy` proof into `Curl/Proof.lean`, and prove the `dynbuf` functions against the current logic | `lake build Curl` checks both |
| B2 | Struct and union values in the logic | A function that takes or returns a struct can have a contract |
| B3 | Logic summaries for the externals `curl` calls, each proved against `Libc.call` | `LibcRel.refinedNames` covers the Profile 0 list |
| B4 | Proving a large function in pieces (T5) | A function too large for one `VCGen` run is proved from its pieces |
| B5 | `curl` bottom-up: `curlx/*` and the containers, then URL, HTTP/1.1 and transfer, then `src/tool_*` | The four assumptions of `ToolMainInternalDeps` are removed one by one |
| B6 | `Curl.Final.safety` with `extraTUs = []` (T6) | The theorem has no hypothesis about `curl`'s code |

B1 and B2 do not depend on track A. B3 follows A3 and A6 external by external: a summary is
written for an external only after its rule in `Libc/` is tested.

## 4. What Is Not a Target

- Functional correctness beyond what a contract's `ensures` states.
- Concurrency, signal handlers, and the correctness of the translator or of Clang's layouts
  (UB-STANDARD section 4).
- Any second executor, any mode or profile of the semantics, any language other than Lean 4 and
  pure-`std` Rust.
- Hardening patches for upstream: a bug is reported only if it is a memory bug that the release
  `curl` binary reproduces under a sanitizer (AGENTS.md section 5).
