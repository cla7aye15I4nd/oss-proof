# Automated Verifier Large-Scale Empirical Benchmarks

This report documents the empirical evaluation and data-driven upgrade of the `oss-proof` automated C99 memory-safety verifier (`scripts/triage_functions.py`, `scripts/gen_specs.py`, `scripts/auto_prove.py`, `SepLogic`, and the new `SepLogic.PCM.AutoPCM` automation engine) with **zero TCB / DSL edits** (`lean/framework/Machine/`, `lean/framework/C99/`, and `lean/framework/VCGen/` untouched).

All kernel-verified proof counts require:
- Lean 4 compilation with `-DwarningAsError=true` (`--wfail`),
- zero `sorry`, zero `admit`, and zero custom `axiom`,
- independent `lake env leanchecker --fresh` validation on all new `SepLogic.PCM` modules.

---

## Executive Summary

| Benchmark Suite | Scale | Baseline (`seplogic`) | Upgraded `seplogic` | New `SepLogic.PCM` (`--engine pcm`) | Portfolio (`seplogic ∪ pcm`) |
|---|---|---:|---:|---:|---:|
| **In-Repo 16 `main` Projects** (kernel-verified, `--wfail`) | 271 fns (163 C0–C3) | **52** proved (4 failed) | **52** proved (3 failed) | **12** proved on PCM | **53** proved (+1.9%) |
| **In-Repo 16 `main` + PR #7 `Nghttp3`** (kernel-verified, `--wfail`) | 311 fns (196 C0–C3) | **60** proved (4 failed) | **60** proved (3 failed) | **19** proved on PCM (9 libs) | **65** proved (**+8.3%**, +5 new fns) |
| **PR #10 15-Library Corpus — Unique Functions** (spec synthesis) | 32,891 unique fns (2,710 TUs; 649,884 raw) | **2,769** / 10,688 (25.9%) | **2,782** / 10,888 (25.6%) | **3,202** / 10,888 (**29.4%**, **+433**) | **≥3,443** / 10,888 (**≥31.6%**, **+674+**) |
| **PR #10 15-Library Corpus — Core Non-Inline `.c`** (spec synthesis) | 28,045 `.c` fns | **1,677** / 8,410 (19.9%) | **1,684** / 8,605 (19.6%) | **2,116** / 8,605 (**24.6%**, **+439**) | **≥2,271** / 8,605 (**≥26.4%**, **+594+**) |
| **PR #10 `CLASS_1_ACCESSOR` Coverage** (unique / core `.c`) | 4,328 / 3,521 C1 fns | 1,037 / 937 | 1,019 / 919 | **1,601** (+54.4%) / **1,485** (**+58.5%**) | **1,719** (+65.8%) / **1,545** (+64.9%) |
| **`SepLogic.PCM.AutoPCMTests`** (end-to-end adequacy suite) | 10 tests (`--wfail` + `leanchecker --fresh`) | — | — | **10 / 10 PASS** (8.0s, 1.8 GB peak RSS) | **10 / 10 PASS** |

### Key Upgrades Implemented (Zero TCB Edits)
1. **`lean/framework/SepLogic/PCM/AutoPCM.lean` & `AutoPCMTests.lean`** (exported via `SepLogic/PCM.lean`):
   - O(1) head-constructor `elab "pcm_step"` symbolic execution engine over `SepLogic.PCM` (`WP`, `PCMSt`, `PointsTo`, `PointsToRW`, `OptStruct`, `OptUninitSlice`, `OptBytesSliceRW`, `CStrVal`, `WP.while_framed`, `WP.call_args_pcm`, `WP.entry_adequacy`).
   - Compound tactics `pcm_auto_leaf`, `pcm_auto_accessor`, `pcm_auto_wrapper`, and `pcm_auto_loop`.
   - Eliminates spec smells **M3** (arbitrary pointer offset `o : Nat` with `o + off < ptrDiffLimit`, replacing `.ptr b 0`), **M4** (`n = 0 → NULL` allowed in `OptUninitSlice` / `OptBytesSliceRW`), and **M8** (`CStrVal` NUL-terminated string-literal postconditions), plus **partial-struct framing** via `fieldLayout?` (untouched bitfields, embedded arrays, nested structs, and function pointers never block accessors).
2. **Data-Driven Pipeline Upgrades (`scripts/triage_functions.py`, `scripts/gen_specs.py`, `scripts/auto_prove.py`)**:
   - Fixed `has_star_write` false-positive on pointer declarations (`const uint32_t *s_end = s + n;`), reclassifying **+200 functions** from spurious `CLASS_4_HARD` into `CLASS_0..3` across the 15-library corpus (+21% C3 loop synthesis in `seplogic`).
   - Upgraded `scan_project_decls` to balanced-brace `c_struct` / `c_union` / `c_typedef struct|union` parsing, resolving nested anonymous aggregates (`c1_struct_not_found_or_opaque`) and eliminating Python `SyntaxWarning` in `_eval_int_const`.
   - Added `_writes_global` exclusion to `seplogic`'s read-only `c1_global_get` (eliminating bogus `failed_verify` on mutating global setters like `Rtmpdump.RTMP_LogSetLevel` / `RTMP_LogSetOutput`) and added mutable global setter synthesis (`c1_global_set_pcm` via `PointsToRW`) in `--engine pcm`.
   - Added `--engine {seplogic,pcm}` to `scripts/auto_prove.py` and `scripts/triage_functions.py scaffold`, emitting arbitrary-offset partial-struct getters/setters/multi-field/2-struct comparators, null-guarded `OptStruct` getters, scalar-pointer deref accessors, mutable global setters, and M8 `CStrVal` specs.
   - Pre-filtered per-function `ptr_typedefs`/`globals_const` by body tokens in `extract_features_and_calls` for O(|body|) triage throughput.

---

## Benchmark 1: In-Repo 16 Projects + PR #7 `Nghttp3` (Kernel-Verified `--wfail`)

Every function below was verified end-to-end by `lake env lean -DwarningAsError=true` (0 `sorry`, 0 `admit`, 0 custom `axiom`), executed via `scripts/auto_prove.py` under `watchdog_run.py` memory caps.

### Aggregate Totals

| Scope | Total Fns | C0–C3 | Baseline `seplogic` (Proved / Synth / Fail, Time) | Upgraded `seplogic` (Proved / Synth / Fail, Time) | `SepLogic.PCM` (Proved / Synth, Time) | Portfolio `seplogic ∪ pcm` |
|---|---:|---:|---:|---:|---:|---:|
| **16 `main` projects** | 271 | 163 | 52 / 56 / 4 (205.94s) | 52 / 55 / 3 (231.10s) | 12 / 37 (153.02s) | **53** (+1) |
| **16 `main` + `Nghttp3_PR7`** | 311 | 196 | 60 / 64 / 4 (225.09s) | 60 / 63 / 3 (251.76s) | 19 / 51 (168.37s) | **65** (**+5**, +8.3%) |

### Per-Project Breakdown

| Project | Total | C0–C3 | Baseline `seplogic` | Upgraded `seplogic` | `SepLogic.PCM` | Portfolio Union |
|---|---:|---:|---:|---:|---:|---:|
| `Example` | 2 | 2 | 2/2 (1.97s) | 2/2 (2.15s) | 1/1 (1.00s) | **2** |
| `Libpsl` | 62 | 37 | 15/16 (140.39s) | 15/16 (147.99s) | 4/12 (21.68s) | **15** |
| `Nghttp3` (`main`) | 1 | 1 | 1/1 (1.04s) | 1/1 (1.05s) | 1/1 (0.86s) | **1** |
| `Brotli` | 4 | 4 | 4/4 (3.60s) | 4/4 (3.70s) | 0/2 (2.50s) | **4** |
| `Zstd` | 11 | 11 | 11/11 (19.63s) | 11/11 (22.00s) | 0/4 (4.00s) | **11** |
| `Libunistring` | 1 | 1 | 0/0 (0.00s) | 0/1 (1.32s) | 0/0 (0.00s) | **0** |
| `Nghttp2` | 1 | 1 | 1/1 (1.01s) | 1/1 (1.04s) | 1/1 (0.73s) | **1** |
| `Ngtcp2` | 1 | 1 | 1/1 (1.01s) | 1/1 (1.03s) | 1/1 (0.72s) | **1** |
| `Libssh2` | 3 | 3 | 3/3 (1.82s) | 3/3 (1.91s) | 1/3 (3.07s) | **3** |
| `Libidn2` | 1 | 1 | 1/1 (1.00s) | 1/1 (1.03s) | 0/0 (0.00s) | **1** |
| `OpenSSL` | 1 | 1 | 1/1 (0.71s) | 1/1 (0.72s) | 0/1 (1.50s) | **1** |
| `Curl` | 1 | 0 | 0/0 (0.00s) | 0/0 (0.00s) | 0/0 (0.00s) | **0** |
| `Krb5` | 2 | 2 | 0/0 (0.00s) | 0/0 (0.00s) | 0/0 (0.00s) | **0** |
| `OpenLDAP` | 6 | 6 | 0/0 (0.00s) | 0/0 (0.01s) | 0/0 (0.01s) | **0** |
| `Rtmpdump` | 10 | 3 | 1/3 (2.49s) | 1/1 (0.56s) | **2/3** (2.55s) | **2** (+1) |
| `Zlib` | 164 | 89 | 11/12 (31.26s) | 11/12 (46.60s) | 1/8 (114.40s) | **11** |
| `Nghttp3_PR7` (9 TUs) | 40 | 33 | 8/8 (19.15s) | 8/8 (20.65s) | **7/14** (15.35s) | **12** (**+4**) |

### All 19 Real Open-Source C Functions Kernel-Verified Directly on `SepLogic.PCM`

| # | Project.Function | Pattern | Newly Unlocked vs. Baseline? |
|---:|---|---|---|
| 1 | `Rtmpdump.RTMP_LogSetLevel` | `c1_global_set_pcm` (`PointsToRW`) | **YES** (failed in baseline) |
| 2 | `Nghttp3_PR7.nghttp3_range_init` | `c1_struct_multi_set_pcm` (arbitrary offset `o`) | **YES** (template in baseline) |
| 3 | `Nghttp3_PR7.nghttp3_range_len` | `c1_struct_multi_get_pcm` (arbitrary offset `o`) | **YES** (template in baseline) |
| 4 | `Nghttp3_PR7.nghttp3_range_eq` | `c1_multi_struct_get_pcm` (2-struct arbitrary offset) | **YES** (template in baseline) |
| 5 | `Nghttp3_PR7.nghttp3_range_not_after` | `c1_multi_struct_get_pcm` (2-struct arbitrary offset) | **YES** (template in baseline) |
| 6 | `Example.max_u` | `c0_leaf_pcm` | Also proved in `seplogic` |
| 7 | `Libpsl.isspace_ascii` | `c0_leaf_pcm` | Also proved in `seplogic` |
| 8 | `Libpsl.psl_builtin_file_time` | `c1_global_get_pcm` | Also proved in `seplogic` |
| 9 | `Libpsl.psl_check_version_number` | `c0_leaf_pcm` | Also proved in `seplogic` |
| 10 | `Libpsl.psl_idna_close` | `c0_leaf_pcm` | Also proved in `seplogic` |
| 11 | `Nghttp3.nghttp3_version` | `c1_global_get_pcm` | Also proved in `seplogic` |
| 12 | `Nghttp2.nghttp2_version` | `c1_global_get_pcm` | Also proved in `seplogic` |
| 13 | `Ngtcp2.ngtcp2_version` | `c1_global_get_pcm` | Also proved in `seplogic` |
| 14 | `Libssh2.libssh2_build_options` | `c1_global_get_pcm` | Also proved in `seplogic` |
| 15 | `Rtmpdump.RTMP_LogGetLevel` | `c1_global_get_pcm` | Also proved in `seplogic` |
| 16 | `Zlib.byte_swap` | `c0_leaf_pcm` | Also proved in `seplogic` |
| 17 | `Nghttp3_PR7.nghttp3_err_infer_quic_app_error_code` | `c0_switch_pcm` | Also proved in `seplogic` |
| 18 | `Nghttp3_PR7.nghttp3_set_debug_vprintf_callback` | `c0_leaf_pcm` | Also proved in `seplogic` |
| 19 | `Nghttp3_PR7.nghttp3_version` | `c1_global_get_pcm` | Also proved in `seplogic` |

In addition, `lean/framework/SepLogic/PCM/AutoPCMTests.lean` verifies **10 self-contained unit tests** (`--wfail`, 8.0s, 1,837 MB peak RSS, `leanchecker --fresh` PASS) exercising `%=` arithmetic (`valid_leafMod`), M8 `CStrVal` switch return (`valid_switchStr`), partial-struct getter skipping untouched bitfields & embedded arrays (`valid_getCount`), null-guarded pointer-field getter via `OptStruct` (`valid_getHeadOpt`), multi-field arbitrary-offset initializer (`valid_initRange`), 2-struct comparator (`valid_rangeEq`), mutable global setter (`valid_setGlobal`), multi-arg forwarding via `WP.call_args_pcm` (`valid_forward`), arbitrary-offset `n = 0 → NULL` byte-fill loop (`valid_fillBytes`, M3 + M4), and end-to-end `WP.entry_adequacy → C99.Sem.Safe` (`adequacy_fillBytes`).

---

## Benchmark 2: Large-Scale 15-Library Ecosystem Corpus (PR #10 CI Run `46723421721`)

Evaluated across **all 2,710 matched `.c.lean` translation units** from CI run `46723421721` (**649,884 raw per-TU function instances**, deduplicated by `(fn_name, normalized_body_hash)` to **32,891 unique functions** and **28,045 core non-inline `.c` functions**).

### Aggregate Tier & Synthesis Comparison (Before vs. After)

| View / Engine | Total Fns | C0 | C1 | C2 | C3 | C4 (Hard) | C0–C3 Total | Synthesized (C0–C3) | C0 Synth | C1 Synth | C2 Synth | C3 Synth |
|---|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|
| **Unique All — Baseline (`seplogic`)** | 32,891 | 1,619 | 4,311 | 4,007 | 751 | 22,203 | 10,688 | 2,769 (25.9%) | 1,619 | 1,037 | 75 | 38 |
| **Unique All — Upgraded `seplogic`** | 32,891 | 1,640 | 4,328 | 4,165 | 755 | 22,003 | 10,888 | 2,782 (25.6%) | 1,640 | 1,019 | 77 | 46 |
| **Unique All — `SepLogic.PCM`** | 32,891 | 1,640 | 4,328 | 4,165 | 755 | 22,003 | 10,888 | **3,202 (29.4%, +433)** | 1,601 | **1,601 (+54.4%)** | 0 | 0 |
| **Core `.c` (Non-Inline) — Baseline** | 28,045 | 653 | 3,504 | 3,581 | 672 | 19,635 | 8,410 | 1,677 (19.9%) | 653 | 937 | 51 | 36 |
| **Core `.c` (Non-Inline) — Upgraded `seplogic`** | 28,045 | 670 | 3,521 | 3,738 | 676 | 19,440 | 8,605 | 1,684 (19.6%) | 670 | 919 | 51 | 44 |
| **Core `.c` (Non-Inline) — `SepLogic.PCM`** | 28,045 | 670 | 3,521 | 3,738 | 676 | 19,440 | 8,605 | **2,116 (24.6%, +439)** | 631 | **1,485 (+58.5%)** | 0 | 0 |

> **Portfolio (`seplogic ∪ pcm`)**: Because `seplogic`'s `c1_call_c0` (118 unique / 60 core), `c2_*` wrappers (77 / 51), and `c3_*` loops (46 / 44) are disjoint from `SepLogic.PCM`'s current C0+C1 coverage, combining both engines yields **≥3,443 / 10,888 (≥31.6%, +674+ over baseline)** unique synthesized functions and **≥2,271 / 8,605 (≥26.4%, +594+ over baseline)** core non-inline `.c` functions.

### Per-Library Breakdown (15 Open-Source C Libraries, Unique Functions)

| Library | TUs | Unique Fns | Core `.c` | C0–C3 (After) | Baseline Synth | Upgraded `seplogic` | `SepLogic.PCM` | C1 Accessors (`Base → PCM`) |
|---|---:|---:|---:|---:|---:|---:|---:|---:|
| `brotli` | 35 | 790 | 408 | 440 | 119 | 119 | 115 | 25 → 26 |
| `curl` | 163 | 1,535 | 1,525 | 367 | 48 | 50 | **58** | 7 → **20** (+2.9×) |
| `krb5` | 544 | 3,910 | 3,710 | 1,121 | 166 | 176 | 150 | 22 → **32** (+45%) |
| `libidn2` | 44 | 115 | 107 | 57 | 26 | 26 | 25 | 1 → 2 |
| `libpsl` | 2 | 58 | 58 | 34 | 14 | 14 | 11 | 5 → 5 |
| `libssh2` | 26 | 334 | 332 | 68 | 16 | 16 | **23** | 4 → **11** (+2.8×) |
| `libunistring` | 546 | 610 | 601 | 270 | 43 | 46 | 40 | 3 → 2 |
| `nghttp2` | 26 | 671 | 649 | 342 | 60 | 60 | **78** | 6 → **31** (+5.2×) |
| `nghttp3` | 32 | 552 | 509 | 210 | 52 | 52 | **68** | 7 → **27** (+3.9×) |
| `ngtcp2` | 45 | 1,196 | 1,122 | 462 | 82 | 82 | **94** | 26 → **40** (+54%) |
| `openldap` | 120 | 1,116 | 1,110 | 248 | 37 | 37 | 33 | 2 → **7** (+3.5×) |
| `openssl` | 1,078 | 20,445 | 16,707 | 6,369 | 1,865 | 1,866 | **2,274** | 883 → **1,349** (+466) |
| `rtmpdump` | 4 | 59 | 58 | 30 | 7 | 4 | **10** | 5 → **8** (+60%) |
| `zlib` | 15 | 164 | 164 | 79 | 11 | 11 | 8 | 4 → 1 |
| `zstd` | 30 | 1,336 | 985 | 791 | 223 | 223 | 215 | 37 → 40 |
| **TOTAL** | **2,710** | **32,891** | **28,045** | **10,888** | **2,769** | **2,782** | **3,202** | **1,037 → 1,601 (+54.4%)** |

### Synthesized Pattern Breakdown (Unique All / Core Non-Inline `.c`)

| Pattern | Baseline `seplogic` | `SepLogic.PCM` | Spec Quality / Capability Gain |
|---|---:|---:|---|
| Pure leaf (`c0_leaf` / `c0_leaf_pcm`) | 1,500 / 543 | 1,461 / 500 | Supports `%=` (`modEq`), zero `withObserver` |
| M8 C-string leaf/switch (`c0_str_*_pcm`) | 0 / 0 | **48 / 47** | **Fixes M8**: `pexists fun bs => CStrVal rv Frac.full bs` |
| Pure switch (`c0_switch` / `c0_switch_pcm`) | 109 / 102 | 83 / 77 | O(1) switch reduction (`pcm_reduce_switch_*`) |
| Global getter (`c1_global_get`) | 802 / 797 | 779 / 774 | Fixed 23 bogus global-write false positives |
| Mutable global setter (`c1_global_set_pcm`) | 0 / 0 | **12 / 12** | **NEW**: `PointsToRW` (proves `RTMP_LogSetLevel`) |
| Single-field struct getter (`c1_struct_get`) | 88 / 53 | **619 / 535** | **+7.0× unique (+10.1× core `.c`)**; M3 arbitrary offset + untouched bitfields/arrays/ptr fields |
| Multi-field struct getter (`c1_struct_multi_get_pcm`) | 0 / 0 | **96 / 79** | **NEW**: 2–4 fields at arbitrary offset (`nghttp3_range_len`) |
| Struct setter / initializer (`c1_struct_*set*`) | 28 / 26 | **46 / 44** | **+64%**: arbitrary offset `PointsToRW` (`nghttp3_range_init`) |
| Null-guarded struct getter (`OptStruct`) | 1 / 1 | **12 / 12** | **+12×**: arbitrary offset + pointer fields (`valid_getHeadOpt`) |
| 2-struct comparator (`c1_multi_struct_get_pcm`) | 0 / 0 | **27 / 21** | **NEW**: arbitrary offsets `o1, o2` (`nghttp3_range_eq`, `nghttp3_range_not_after`) |
| Scalar-pointer deref (`c1_scalar_ptr_*_pcm`) | 0 / 0 | **10 / 7** | **NEW**: `*p` read/write at arbitrary offset `o` |
| Call-forward / `free` / `malloc` / C3 loops (`seplogic`) | 231 / 145 | (in `seplogic`: **241 / 155**) | Preserved in `--engine seplogic` |

---

## Ranked Empirical Failure Taxonomy (Next Wave Priorities)

### 1. Top Synthesis Blockers Across 32,891 Real Functions (PR #10 Core `.c`, `CLASS_0..3`)

| Rank | Blocker Category | Core `.c` Count (PCM) | Root Cause & Recommended Next Upgrade |
|---:|---|---:|---|
| 1 | `c2_callee_unproved_or_template(CLASS_4_HARD)` | 1,744 | Wrapper calls a Class 4 callee lacking an assumed/library spec — requires composable top-down contract stubs or bottom-up C4 proofs |
| 2 | `c2_wrapper_with_ptr_deref_or_write` | 792 | Wrapper reads/writes a struct field AND calls a helper (e.g., `BrotliDecoderHasMoreOutput`) — requires `WP.call_args_pcm` + struct framing in `--engine pcm` |
| 3 | `c1_multi_ptr_params` | 637 | Multi-pointer accessors with mixed read/write or >2 pointers (e.g., `BrotliBitReaderSetInput`) — generalize `c1_multi_struct_*_pcm` to 1-mut + 1-ro struct pairs |
| 4 | `c1_struct_has_nested_agg_or_array_or_fnptr` | 532 | Remaining cases access nested struct/array fields (`p->sub.x` / `p->buf[i]`), down from 991 unique (nearly cut in half by PCM partial-struct framing!) |
| 5 | `c3_loop_with_calls` | 285 | Simple loop calling an inline helper or `memcpy` — combine `WP.while_framed` + `WP.call_args_pcm` |
| 6 | `c2_wrapper_uses_globals` | 285 | Wrapper accesses a static table/global AND calls a helper |
| 7 | `c2_callee_unproved_or_template(CLASS_3_SIMPLE_LOOP)` | 239 | Caller waits on C3 loop specs — unblocked once PCM C3 loop synthesis is wired |
| 8 | `c2_callee_unproved_or_template(CLASS_2_WRAPPER)` | 181 | Chained C2 wrapper — unblocked once `WP.call_args_pcm` is wired into `--engine pcm` |
| 9 | `c1_scalar_ptr_deref_non_struct` | 179 | Indexed/offset scalar pointer accesses (`p[0]`, `p[1]`, `const uint8_t *`) |
| 10 | `c3_struct_ptr_loop` | 161 | Single loop over a struct-embedded buffer (`s->buf[i]`) |

### 2. Concrete Kernel-Verification Gaps Observed in `--engine pcm` (In-Repo 16 + `Nghttp3_PR7`)

1. **Zero-arg `void` constant / string-literal leaves (`case he`)** (`ZSTD_versionNumber`, `ZSTD_versionString`, `OpenSSL.AES_options`, `Brotli*EnsureStaticInit`, `Nghttp3_PR7.nghttp3_strerror`): `pcm_auto_leaf` hits an unreduced constant/string-literal expression inside `C99.DSL`-generated `c_fn` defs (e.g. `ZSTD_versionNumber`, `AES_options`). Adding a constant-folding + `CStrVal` literal reduction arm in `pcm_step` will immediately unlock all of these.
2. **Pointer-subtraction struct getters (`nghttp3_buf_cap/left/len/offset`)**: `return (size_t)(buf->end - buf->begin);` requires a `sameBlock` precondition (`b1 = b2`) on two pointer fields of `nghttp3_buf` so C99 pointer subtraction is defined.
3. **Opaque pointer global setter (`Rtmpdump.RTMP_LogSetOutput`)**: Writes `FILE *` (`struct _IO_FILE *`), where `castVal` over an opaque struct pointer needs `Canon .ptr` unfolding in `pcm_cast`.
4. **C2 wrappers & C3 loops in `--engine pcm`**: `AutoPCM.lean` already provides `WP.call_args_pcm` and `WP.while_framed` (verified in `AutoPCMTests.lean` Tests 8–10); wiring automated emission into `gen_specs.py --engine pcm` is the highest-ROI follow-up.

---

## Reproducibility & Verification Commands

All commands were executed inside the worktree under `watchdog_run.py`:

```bash
# 1. Build SepLogic.PCM + AutoPCM + 10-test AutoPCMTests suite (--wfail)
lake build --wfail SepLogic.PCM SepLogic.PCM.AutoPCM SepLogic.PCM.AutoPCMTests

# 2. Independent kernel check via leanchecker --fresh (single module per invocation)
lake env leanchecker --fresh SepLogic.PCM
lake env leanchecker --fresh SepLogic.PCM.AutoPCM
lake env leanchecker --fresh SepLogic.PCM.AutoPCMTests

# 3. Unified Rust proof-driver tests & build
RUSTFLAGS="-D warnings" cargo test --manifest-path tools/Cargo.toml
RUSTFLAGS="-D warnings" cargo build --release --manifest-path tools/Cargo.toml

# 4. Synthesize and verify SepLogic.PCM proofs
tools/target/release/oss-proof proof-driver synth lean/projects/Rtmpdump/Code --project Rtmpdump --out build/out_pcm --engine pcm
tools/target/release/oss-proof proof-driver verify build/out_pcm --lean-cwd . --jobs 1 --max-rss-mb 3500 --timeout-s 120
```
