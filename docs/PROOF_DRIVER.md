# `oss-proof proof-driver`: Pure-`std` Rust Whole-Library C-in-Lean Proof Orchestrator

[`tools/src/proof_driver/`](../tools/Cargo.toml) (invoked via `oss-proof proof-driver`) is a zero-dependency, multi-threaded Rust (`std`-only, offline build) orchestrator for scanning, deduplicating, scheduling, synthesizing, and kernel-verifying `SepLogic.PCM` proofs across all 15 open-source C libraries in `oss-proof`.

## Architecture

| Module | Role |
| --- | --- |
| [`tools/src/proof_driver/parser.rs`](../tools/src/proof_driver/parser.rs) | Byte-slice C-in-Lean lexer and parser for `c_fn`, `c_struct`, `c_union`, `c_typedef`, `c_enum`, `c_var`, `c_define_const`, and contracts |
| [`tools/src/proof_driver/dedup.rs`](../tools/src/proof_driver/dedup.rs) | Canonical FNV-1a deduplication of repeated header `static inline` functions (`--emit-plan` generates canonical `.h.lean` hoist plans + JSON/Markdown reports) |
| [`tools/src/proof_driver/dag.rs`](../tools/src/proof_driver/dag.rs) | Iterative Tarjan strongly-connected component (SCC) decomposition and bottom-up topological wave scheduling |
| [`tools/src/proof_driver/classify.rs`](../tools/src/proof_driver/classify.rs) | Bottom-up C0–C5 complexity classification (pure leaves, accessors, wrappers, simple loops, hard/pointer-heavy, external/OS/variadic) |
| [`tools/src/proof_driver/synth.rs`](../tools/src/proof_driver/synth.rs) | Zero-`sorry` `SepLogic.PCM.AutoPCM` specification and proof synthesizer (`c0_*_pcm`, M8 `CStrVal`, `c1_global_*_pcm`, arbitrary-offset partial-struct `c1_struct_*_pcm`, `OptStruct`, scalar-pointer deref) with cycle-safe typedef resolution |
| [`tools/src/proof_driver/verify.rs`](../tools/src/proof_driver/verify.rs) | Bounded-concurrency, Linux `/proc/<pid>/status` VmRSS-guarded `lake env lean -DwarningAsError=true` runner with pre-flight `sorry`/`admit`/`axiom` soundness checks |
| [`tools/src/proof_driver/segments.rs`](../tools/src/proof_driver/segments.rs) | Ledger of `pcm_big` / `pcm_seg` runs: reads the `PCM_STATS` / `PCM_STUCK` / `PCM_JOIN_SKIPPED` lines of Lean's output and reports, per theorem, whether the body is closed, how many branches were joined, and where each open goal stands |
| [`tools/src/proof_driver/json.rs`](../tools/src/proof_driver/json.rs) | Minimal pure-`std` JSON serializer and parser |
| [`tools/src/proof_driver/mod.rs`](../tools/src/proof_driver/mod.rs) | CLI front-end (`scan`, `dedup`, `dag`, `synth`, `verify`, `harvest`, `segments`) |
| [`tools/src/proof_driver/tests.rs`](../tools/src/proof_driver/tests.rs) | Unit test suite (lexer, parser, dedup, Tarjan SCC, C0–C5 classification, synthesis patterns, soundness guard, function-pointer/cyclic typedef termination) |

## Build & CLI Usage

```bash
# Run unit tests (zero warnings)
RUSTFLAGS="-D warnings" cargo test --manifest-path tools/Cargo.toml

# Build release binary (offline, zero external crates)
RUSTFLAGS="-D warnings" cargo build --release --manifest-path tools/Cargo.toml

BIN="tools/target/release/oss-proof proof-driver"

# 1. Scan & classify C0–C5
$BIN scan lean/projects --threads 8 --json /tmp/scan.json

# 2. Deduplicate header static inline bloat & emit canonical hoist plan
$BIN dedup lean/projects --threads 8 --emit-plan /tmp/dedup_plan --json /tmp/dedup.json

# 3. Build call graph, Tarjan SCCs, and bottom-up proving waves
$BIN dag lean/projects --threads 8 --json /tmp/dag.json

# 4. Synthesize standalone SepLogic.PCM proofs
$BIN synth lean/projects --out /tmp/auto_pcm --engine pcm --threads 8 --json /tmp/synth.json

# 5. Kernel-verify synthesized Lean files under bounded RSS & -DwarningAsError=true
$BIN verify /tmp/auto_pcm --lean-cwd . --jobs 2 --max-rss-mb 3500 --timeout-s 120 --json /tmp/verify.json

# 6. Ledger of large-body proofs (`pcm_big` / `pcm_seg`): one row per theorem, open goals listed
lake env lean -Dweak.pcm.big.trace=true lean/framework/SepLogic/PCM/SegmentTests.lean \
  | $BIN segments - --json /tmp/segments.json
```

## Empirical Benchmarks

### 1. Full 15-Library Ecosystem Corpus (2,710 TUs, 649,884 Raw `c_fn` Instances)

Evaluated against all 2,710 matched `proof`-DSL `.c.lean` translation units across the 15 roadmap libraries (`--threads 1` and `--threads 8`, release build):

| Command | Threads | Wall Time | Speedup vs. Python (`112.76 s`) | Peak RSS | Output |
| --- | ---: | ---: | ---: | ---: | --- |
| `scan` | 1 | **2.230 s** | **50.6×** | 240.5 MB | 32,896 unique fns (28,050 core `.c`) |
| `scan` | 8 | **1.153 s** | **97.8×** | 272.4 MB | 32,896 unique fns (28,050 core `.c`) |
| `dedup --emit-plan` | 8 | **1.107 s** | **101.9×** | 290.1 MB | 616,988 duplicate copies saved (**19.76×**, 94.94%) |
| `dag` | 8 | **1.157 s** | **97.4×** | 273.4 MB | 78,218 edges, 32,737 SCCs (96 recursive), max wave 57 |
| `synth --engine pcm` | 8 | **1.348 s** | **83.7×** | 383.6 MB | **3,189** standalone Lean 4 proof modules (`1,589 C0 + 1,600 C1`) |

#### Per-Library Deduplication, Call-Graph SCC/Waves, and `SepLogic.PCM` Synthesis

| Library | TUs | Raw `c_fn` | Unique | Core `.c` | Bloat | SCCs (Rec) | Max Wave | C0–C3 | PCM Synth (`C0 / C1`) |
| --- | ---: | ---: | ---: | ---: | ---: | ---: | ---: | ---: | ---: |
| `brotli` | 35 | 3,899 | 790 | 408 | 4.94× | 790 (1) | 13 | 451 | 115 (`89 / 26`) |
| `curl` | 163 | 10,000 | 1,535 | 1,525 | 6.51× | 1,535 (0) | 14 | 478 | 58 (`38 / 20`) |
| `krb5` | 544 | 38,480 | 3,910 | 3,710 | 9.84× | 3,857 (25) | 38 | 1,460 | 142 (`110 / 32`) |
| `libidn2` | 44 | 166 | 115 | 107 | 1.44× | 115 (3) | 8 | 62 | 25 (`23 / 2`) |
| `libpsl` | 2 | 58 | 58 | 58 | 1.00× | 58 (0) | 7 | 34 | 11 (`6 / 5`) |
| `libssh2` | 26 | 334 | 334 | 332 | 1.00× | 332 (1) | 10 | 77 | 23 (`12 / 11`) |
| `libunistring` | 546 | 1,145 | 610 | 601 | 1.88× | 610 (2) | 9 | 359 | 40 (`38 / 2`) |
| `nghttp2` | 26 | 910 | 671 | 649 | 1.36× | 668 (1) | 16 | 415 | 79 (`47 / 32`) |
| `nghttp3` | 32 | 967 | 552 | 509 | 1.75× | 549 (2) | 16 | 265 | 69 (`41 / 28`) |
| `ngtcp2` | 45 | 2,030 | 1,196 | 1,122 | 1.70× | 1,196 (1) | 18 | 610 | 96 (`56 / 40`) |
| `openldap` | 120 | 1,119 | 1,116 | 1,110 | 1.00× | 1,101 (15) | 16 | 296 | 32 (`26 / 6`) |
| `openssl` | 1,078 | 584,591 | 20,450 | 16,712 | **28.59×** | 20,379 (36) | 57 | 11,437 | 2,267 (`919 / 1,348`) |
| `rtmpdump` | 4 | 59 | 59 | 58 | 1.00× | 51 (5) | 3 | 30 | 10 (`2 / 8`) |
| `zlib` | 15 | 164 | 164 | 164 | 1.00× | 164 (0) | 11 | 86 | 8 (`7 / 1`) |
| `zstd` | 30 | 5,962 | 1,336 | 985 | 4.46× | 1,332 (4) | 27 | 804 | 214 (`175 / 39`) |
| **TOTAL** | **2,710** | **649,884** | **32,896** | **28,050** | **19.76×** | **32,737 (96)** | **57** | **16,864** | **3,189 (`1,589 / 1,600`)** |

### 2. Live Lean 4 Kernel Verification on All 16 In-Repo Projects

Synthesizing across `lean/projects` (`synth --engine pcm --threads 4`: **0.010 s**, **5.9 MB peak RSS**, **37 Lean files**) and verifying with `proof-driver verify --jobs 2 --max-rss-mb 3500 --timeout-s 120` under `-DwarningAsError=true` with pre-flight soundness checks (zero `sorry`, zero `admit`, zero custom `axiom`):

| Project | Synthesized | Kernel-Verified (`--wfail`) | Verified Functions |
| --- | ---: | ---: | --- |
| `Brotli` | 2 | **2 / 2** | `BrotliDecoderEnsureStaticInit`, `BrotliEncoderEnsureStaticInit` |
| `Example` | 1 | **1 / 1** | `max_u` |
| `Libpsl` | 12 | **10 / 12** | `isspace_ascii`, `psl_builtin`, `psl_builtin_file_time`, `psl_builtin_filename`, `psl_builtin_sha1sum`, `psl_check_version_number`, `psl_dist_filename`, `psl_get_version`, `psl_idna_close`, `psl_idna_open` |
| `Libssh2` | 3 | **2 / 3** | `libssh2_build_options`, `libssh2_crypto_engine` |
| `Nghttp2` | 1 | **1 / 1** | `nghttp2_version` |
| `Nghttp3` | 1 | **1 / 1** | `nghttp3_version` |
| `Ngtcp2` | 1 | **1 / 1** | `ngtcp2_version` |
| `OpenSSL` | 1 | **1 / 1** | `AES_options` |
| `Rtmpdump` | 3 | **2 / 3** | `RTMP_LogGetLevel`, `RTMP_LogSetLevel` |
| `Zlib` | 8 | **4 / 8** | `byte_swap`, `get_crc_table`, `gz_intmax`, `tr_static_init` |
| `Zstd` | 4 | **3 / 4** | `ZSTD_isDeterministicBuild`, `ZSTD_versionNumber`, `ZSTD_versionString` |
| **TOTAL (11 libs with synth)** | **37** | **28 / 37 (75.7%)** | **69.15 s wall, 2,332.4 MB max child RSS, 0 OOM, 0 soundness violations** |
