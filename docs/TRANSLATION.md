# Batch translation

A batch takes one configured upstream build, its Clang compilation database and its static
archives. Its unit of coverage is an archive member in that configuration. Each generated
model lives under the result directory. Maintained project source and contracts live under
`lean/projects/`.

## Run the packaged builds

Use x86-64 Ubuntu 24.04, the Clang version from `lakefile.toml`, the pinned Lean toolchain,
Python 3.11 or later, Git, Make, CMake and binutils. The Make target accepts `brotli`,
`zstd`, `nghttp2`, `nghttp3` and `rtmpdump`. The compression presets use the same Release static
configuration as their maintained-object checks. nghttp2 uses its library-only static target.
nghttp3 uses the scalar static build.
rtmpdump uses the POSIX static build with `CRYPTO=` and captures the actual Make commands
with Clang's `-MJ`.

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
python3 scripts/translation_build.py frontend build/translation-frontend
python3 scripts/translation_batch.py run \
  --frontend build/translation-frontend --out build/batch-example \
  --source "$src" --database "$obj/compile_commands.json" --archive "$obj/libexample.a"
python3 scripts/translation_batch.py emit --engine proof \
  --frontend build/translation-frontend --out build/batch-example
python3 scripts/translation_batch.py compare --engine proof --require-complete \
  --frontend build/translation-frontend --out build/batch-example
```

To make a build recurring, register its recipe under `[translation.<name>]` in
`lakefile.toml`. A CMake recipe gives the source subdirectory, configuration options,
target names and archive paths relative to the build directory. A Make recipe also names
the upstream flag variable used to capture compilation commands. The CI matrix discovers
these entries automatically. Set `require-complete = true` for configurations whose
entire experimental archive must stay byte-identical. For partial configurations,
`expected-members.frontend` and `expected-members.proof` list previously matched
`archive/member` pairs. Their disappearance fails the coverage job.

Repeat `--archive` to cover several archives in one configured build. `--ar` and
`--ranlib` select the target tools. A survey keeps diagnostics for incomplete units.
`--require-complete` returns failure unless every object and archive matches.
Use `--export NEW_DIRECTORY` on `run` or `compare` to copy the byte-matched Lean
modules under each archive’s `Code/` tree. Every translation unit has its own namespace.
The packaged builds and CI export both sets under `matched/`.
The GitHub workflow retains the per-member results and groups failures by stage and
diagnostic. Download the artifact to see the full log for an individual member.

| Roadmap builds | How to supply the inputs |
| --- | --- |
| Brotli, zstd, nghttp2, nghttp3 | Use the packaged CMake presets. |
| curl, ngtcp2, libssh2 | Enable `CMAKE_EXPORT_COMPILE_COMMANDS` in the chosen upstream CMake configuration and pass the built static targets. |
| rtmpdump | Use the packaged Make preset. |
| krb5, libidn2, OpenLDAP | Run the upstream bootstrap/configure and capture Clang commands during the real Make build, including generated sources. Pass each library archive. |
| OpenSSL | Capture the configured provider and crypto library builds. The inventory reports generated C and records assembly members as requiring a language backend. |
| libpsl | Its Meson build can supply a compilation database to the same interface. Its maintained project and pin have their own owner. |
| zlib | Keep the audited pin, patch and 15-object archive gate. A separate batch can use that configuration for comparison. |

The driver currently rebuilds regular static archives with unique member basenames.
Duplicate member names, unresolved compile commands and non-C inputs appear as gaps.
Additional configurations, shared libraries, plugins and executables require their own
artifact inventories and final link checks.

## Carry a maintained contract forward

Use a generated unit to preview body updates in a fresh directory. The updater copies the
maintained unit, replaces only changed compound function bodies with identical tokenized
signatures, and writes a unified diff and review list. New upstream functions, signature changes and missing
definitions are listed for review. The existing imports, declarations, specifications and
`requires`, `modifies` and `ensures` clauses stay attached to the maintained functions.

```sh
python3 scripts/translation_update.py "$maintained_unit" "$generated_unit" build/body-preview \
  --previous-generated "$previous_generated_unit"
```

With the previous model, unchanged upstream bodies keep their maintained spelling, and
overlapping edits are listed for review. For an initial import, omit `--previous-generated`.
Review the candidate alongside any changed helpers, globals and headers. Promotion into
`Code/` uses the project's build, object comparison and proof checks.
