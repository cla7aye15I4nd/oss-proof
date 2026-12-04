# Batch translation

A batch takes one configured upstream build, its Clang compilation database and its static
archives. Its unit of coverage is an archive member in that configuration. Each generated
model lives under the result directory. Maintained project source and contracts live under
`lean/projects/`.

## Run and compare the full roadmap locally

Run one complete round of every configured project. The scheduler defaults to three concurrent
projects and one translation worker per project. Override these with `TRANSLATION_WORKERS` and
`TRANSLATION_ROUND_JOBS` when the machine has different capacity. Pick a fresh output directory
for each run.

```sh
make translation-round TRANSLATION_ROUND_DIR=build/translation-rounds/baseline
```

After making a translator change, run the full roadmap again and compare it with that baseline.

```sh
make translation-round \
  TRANSLATION_ROUND_DIR=build/translation-rounds/after-fix \
  PREVIOUS=build/translation-rounds/baseline/round-001/metrics
```

Each round writes `coverage/coverage.md` and `coverage/coverage.json`, project status in
`projects.json` and `status.json`, and one complete command log per project under `logs/`.
Projects that fail or do not produce coverage remain unknown in the aggregate while the other
projects continue. `PREVIOUS` points to a prior round's `metrics` directory. The report compares
measured archive members and marks missing coverage as unmeasured. The default Make output path
uses a timestamp, so repeated invocations also get fresh directories.

## Run the packaged builds

Use x86-64 Ubuntu 24.04, the Clang version from `lakefile.toml`, the pinned Lean toolchain,
Rust (`cargo`) and binutils. Each roadmap library has a reference configuration under
`[translation.<name>]` in `lakefile.toml`. Its `packages` list supplies additional Ubuntu
build dependencies. The translation CI discovers the configurations and installs each one's
dependencies. The compression presets use the Release static configuration of the maintained
object checks.

```sh
make translate PROJECT=brotli
make translate PROJECT=zstd
```

Each command creates `build/translation-<project>/`. Use `REPORT_DIR` for a fresh run.
The frontend is fetched at its pinned revision and its tracked tree is checked against the
configured patch. Each batch keeps `build.json` with the upstream commit, target,
compiler and archive paths. The shared frontend and the two Lean elaboration environments
use the versions specified in the repository.

| Check | Evidence |
| --- | --- |
| Inventory | `results/inventory.json` lists each archive member, the reference digest and the matching compile command. Member names and bytes identify the built objects. Ambiguous members and assembly stay in the denominator. |
| Generation | `results/units/<id>/` contains the candidate Lean, a Clang index of function bodies in the source and generated project headers, and the diagnostic log. |
| Elaboration | The driver elaborates the Lean and checks that the indexed function definitions exist in that translation unit. It emits each header's static inline bodies from those same Lean items. |
| Object comparison | The original compiler and flags compile the emitted C with warnings treated as errors. Each row in `coverage.tsv` records the reference and emitted object hashes. |
| Archive comparison | Once every member matches, the driver rebuilds the archive with the members in reference order and compares the entire archive. `summary.json` holds both digests. |

`results/frontend/` uses the experimental translator's matching DSL and printer.
`results/proof/` runs the generated functions through the DSL and printer used by the
repository's proof projects. This second report measures compatibility with that model.
Memory-safety theorems still pass through each project's ordinary proof gates. Registered
translation coverage continues to come from `make binary-equal`.

## Use another upstream build

Prepare its pinned source and patches, build the reference static libraries, and capture
the actual compile commands in that same workspace. The driver accepts a standard Clang
JSON compilation database with `arguments` or `command` entries. Each object must be
available on disk so it can be matched to the bytes in its archive. Use a separate output
directory for each target, macro configuration and toolchain.

```sh
cargo build --release --manifest-path tools/Cargo.toml
tools/target/release/oss-proof translate build frontend build/translation-frontend
tools/target/release/oss-proof translate-batch run \
  --frontend build/translation-frontend --out build/batch-example \
  --source "$src" --database "$obj/compile_commands.json" --archive "$obj/libexample.a"
tools/target/release/oss-proof translate-batch emit --engine proof \
  --frontend build/translation-frontend --out build/batch-example
tools/target/release/oss-proof translate-batch compare --engine proof --require-complete \
  --frontend build/translation-frontend --out build/batch-example
```

To make a build recurring, register its recipe under `[translation.<name>]` in
`lakefile.toml`. A CMake recipe gives the source subdirectory, configuration options,
target names and archive paths relative to the build directory. A Make recipe also names
the upstream flag variable used to capture compilation commands. The CI matrix discovers
these entries automatically. Set `require-complete = true` for configurations whose
entire experimental archive must stay byte-identical. For partial configurations,
`expected-members.frontend` and `expected-members.proof` list previously matched
`archive/member` pairs. Their disappearance fails the coverage job. A measured configuration can also register a
`minimum-object-percent` floor over every archive member.

Repeat `--archive` to cover several archives in one configured build. `--ar` and
`--ranlib` select the target tools. A survey keeps diagnostics for incomplete units.
`--require-complete` returns failure unless every object and archive matches.
Use `--export NEW_DIRECTORY` on `run` or `compare` to copy the byte-matched Lean
modules under each archive’s `Code/` tree. Every translation unit has its own namespace.
The packaged builds and CI export both sets under `matched/`.
The GitHub workflow retains the per-member results and groups failures by stage and
diagnostic. Download the artifact to see the full log for an individual member. For differing ELF64 objects, `object-diff.json`
lists the changed sections so that code generation, data and symbol differences can be investigated.

| Roadmap project | Reference configuration |
| --- | --- |
| Brotli | Common, decoder and encoder static archives. |
| zstd | Release static library including the x86-64 Huffman assembly member. |
| nghttp2, nghttp3, ngtcp2 | CMake library-only static targets. nghttp3 uses its scalar build. ngtcp2 covers the core transport. |
| curl, libssh2 | CMake static libraries with the OpenSSL backend. curl enables zlib, zstd and IDN via the system libidn2 development package. |
| rtmpdump | POSIX static Make build with `CRYPTO=`. |
| krb5 | Its autoconf static build, including the archives linked into the top-level library directory. |
| libidn2 | Bootstrap with the gnulib revision selected by the upstream source, then its static libtool archive. |
| libunistring | GNU Unicode string library. Upstream imports its C sources from gnulib at bootstrap. The daily upstream comparison checks both recorded commits against their default branches; CI verifies UTF-8/16/32 validation and UTF-8 normalization objects. The libidn2 reference build links the system libunistring. |
| OpenLDAP | Configured LDAP, BER and supporting library archives. |
| OpenSSL | Configured Linux x86-64 `libcrypto.a` and `libssl.a`, including generated source and assembly. |
| libpsl | Read-only Meson survey at the registered pin. Its project, contracts and pin remain maintainer-owned. |
| zlib | The patched upstream revision, configure's static target and audited C flags. Its existing 15-object proof and archive checks run independently. |

The curl job reads the generated `libcurl.pc` using `pkg-config --static --libs-only-l`.
It checks the Linux build's link names against registered projects and system libraries.
Both `-lidn2` and `-lunistring` must appear for the selected IDN configuration.
Other backends require their own build configuration.

The configured Make adapter runs the project's real bootstrap and configure commands.
During Make, a compiler wrapper forwards each invocation to the pinned Clang and records
its compilation database entry with `-MJ`. Meson and CMake produce the database directly.
The frontend runs in the recorded working directory using the original source argument. This preserves the exact spelling of `__FILE__` after the build's prefix maps. The batch extracts regular flat archives once so that both printers compare against the same member bytes.
For builds checking reserved identifiers, Clang’s preprocessing records identify system
headers and existing project diagnostic scopes. The emitter places system-origin
declarations in generated system headers and preserves a project diagnostic scope only
when it covers the entire source declaration.

## Prioritize the next translations

CI publishes the reference inventory for each project before it translates any members.
It publishes the frontend metrics as soon as object comparison finishes. The final
`coverage` job compares all available results with the most recent completed round on
the same source branch that has metrics. Its `translation-roadmap` artifact includes Markdown and JSON.
It shows byte-matched objects divided by all archive members, a second fraction for identified
C sources, and the number of further matches needed to reach 90% for each denominator. An incomplete
build is shown with an unknown denominator. Each diagnostic group lists its observed member
count, projects and examples. Review the example and rerun the affected projects to measure
the gain from a translator change. A shared change has the highest payoff when it resolves a
frequent diagnostic across independent files. An isolated remaining unit can use the maintained
DSL workflow. For a local aggregation, download the `translation-metrics-*` artifacts under
their own names and run `tools/target/release/oss-proof translate report build/metrics build/coverage`.
To compare a rerun with a prior metrics artifact, add `--previous build/ci-metrics-OLD`.
The JSON records each measured archive/member match state and per-project match-count
changes, newly matched and regressed members, and added or removed members. Projects missing
coverage in either run are marked unmeasured. The Markdown report summarizes these counts.

The local batch driver supports **N-way archive sharding** via [`tools/src/translate/shard.rs`](../tools/src/translate/shard.rs) (`oss-proof shard-translation`, `--shard-index` / `--shard-count` on `oss-proof translate-batch`, aggregated by `merge-shards`). `c2lean` is a developer translation tool and does not run in CI; CI verifies committed `lean/projects/<Project>/Code/*.c.lean` units directly against upstream objects via `make binary-equal` in [`.github/workflows/ci.yml`](../.github/workflows/ci.yml). Archive members with duplicate basenames across directories (for example `krb5/cmac.o` and `openldap/version.o`) are disambiguated canonically by `(archive, member_index, basename)`. Unresolved compile commands and non-C assembly inputs remain tracked in the denominator. Additional configurations, shared libraries, plugins and executables require their own artifact inventories and final link checks.

## Carry a maintained contract forward

Use a generated unit to preview body updates in a fresh directory. The updater copies the
maintained unit, replaces only changed compound function bodies with identical tokenized
signatures, and writes a unified diff and review list. New upstream functions, signature changes and missing
definitions are listed for review. The existing imports, declarations, specifications and
`requires`, `modifies` and `ensures` clauses stay attached to the maintained functions.

```sh
tools/target/release/oss-proof translate update "$maintained_unit" "$generated_unit" build/body-preview \
  --previous-generated "$previous_generated_unit"
```

With the previous model, unchanged upstream bodies keep their maintained spelling, and
overlapping edits are listed for review. For an initial import, omit `--previous-generated`.
Review the candidate alongside any changed helpers, globals and headers. Promotion into
`Code/` uses the project's build, object comparison and proof checks.
