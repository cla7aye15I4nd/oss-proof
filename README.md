# oss-proof

oss-proof is a Lean 4 framework for verifying open-source C libraries and their x86-64 assembly. A library owns its translated code, public contracts and safety theorem. A program that links several libraries can compose their results. The default build needs the Lean toolchain and builds the shared framework independently of the projects.

```sh
make build
make check-zlib
make zlib-fidelity
```

## A worked example

The shared workspace contains Lean translations of all 43 C sources and the x86-64 assembly source in the pinned zlib tree, including tests, utilities, Minizip and the IBM Z accelerator. Run `make zlib-translate` to generate a complete `Zlib/Code/` tree from scratch and compare all 44 objects. Run `make zlib-source-equal` to verify the maintained tree, including its reviewed functions. [Translated source](lean/projects/Zlib/Code) · [Build configurations and prerequisites](examples/zlib/README.md#生成整个上游项目的-code)

The independently migrated zlib proof contains the translated bodies of all 15 C files that build the patched static library. Its theorem covers 86 public API contracts. The example includes the proof sources, the precise C semantics they use, an API and ABI audit, and an object-by-object comparison with the upstream build. Tests, utilities and optional code under upstream `contrib/` fall outside that library target. [Read the zlib example](examples/zlib/README.md)

## Add a library

1. Put the upstream URL, commit and ordered patch paths in `projects/sources.toml`. Keep compiler flags and target selection with the project's build tooling. `make pins` works before Lean is installed.
2. Translate each C unit with its actual compiler flags. The shared Clang frontend accepts an individual C file and emits the Lean C DSL. Record the upstream path and compare the regenerated object with the reference object. Keep unhandled input visible in the source inventory. [Generator](scripts/c2lean.py)
3. Keep function contracts beside their bodies in `Code/`. In the shared DSL, `#[unproved]` exposes an obligation and `#[proved]` binds a checked body theorem. Put proof scripts in `Proofs/` and expose the library result from `Safety.lean`. [Shared DSL and proof examples](docs/PROOF-UNITS.zh.md)
4. An independent Lake package can depend on the root `oss-proof` Lake package and import `C99.DSL` or `X86_64.ABI`. Record the module, theorem and statement in the `[proof]` table of `project.toml`. Run `make check-project PROJECT=path/to/package`. The driver builds the module, checks the named theorem against the statement, audits its axiom dependencies and replays it in a fresh kernel. [Example descriptor](examples/zlib/project.toml)

## Current projects and agent work

The projects under `lean/projects/` use the shared strict pointer policy. Run `make status` for registered C units and checked functions, `make agent-status` for pending source and proof tasks, and `make agent-next` for the next task. The migrated whole-library zlib theorem uses its original semantics and its own patch selection. Its coverage is reported separately from the strict zlib port. [Agent workflow](docs/AGENT-WORK.md)

`make build-examples`, `make check-tcb` and `make check-kernel` exercise the shared-model projects. `make asm-equal c-equal` checks their registered fidelity fixtures. The Debian curl dependency graph is one integration target with its own build configuration and roadmap. [Shared architecture](docs/ARCHITECTURE.md) · [Debian curl profile](profiles/curl-debian.toml) · [Integration roadmap](docs/ROADMAP.md)
