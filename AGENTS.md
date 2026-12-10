# Working in `oss-proof` (`c-proof`)

Operating manual for everyone who changes this repository — people and coding agents alike.

**Start here, in this order:**
1. [README.md](README.md) — what the project is, how to build and run the gate.
2. [docs/PLAN.md](docs/PLAN.md) — the target (the `curl` CLI, nothing else), current state, open soundness rows, and the roadmap. Work that is not on the roadmap needs a reason.
3. This file — the rules below are binding.
4. As needed: [tcb/README.md](tcb/README.md) (trusted base), [docs/SEMANTICS.md](docs/SEMANTICS.md) (architecture), [docs/UB-STANDARD.md](docs/UB-STANDARD.md) (normative UB rules), [projects/curl/README.md](projects/curl/README.md) (the curl builds).

**The six things most often gotten wrong:**
- running two builds at once, or a build outside the watchdog (§4);
- writing verbose proofs (> 2× C LoC) instead of strengthening `proof/Logic/` (§3);
- changing a semantic rule without its UB-STANDARD row, soundness proof and test in the same change (§3);
- hand-editing generated code under `proof/Curl/Code/` or `proof/Musl/` (§3);
- committing files that belong to someone else's uncommitted work (§6);
- leaving a document stale (§7).

---

## 1. Strict Language & Style Standards

- **Two languages only (zero glue):**
  - **Lean 4** (`tcb/`, `proof/`, `lakefile.toml`): Core IR, `CoreLoader`, operational semantics, `Libc`, Iris program logic, soundness proofs, `Curl` proofs, `cproof` test driver.
  - **Pure-`std` Rust** (`tcb/c2lean/`, `tools/`, empty `[dependencies]`): CLI (`oss-proof c2lean`, `diff`, `diff-curl`, `footprint`, `watchdog`), zero warnings under `RUSTFLAGS="-D warnings"`, zero `#[allow(dead_code)]`, colocated `#[cfg(test)]`.
  - **C** (`tests/`): Target-language differential test inputs only.
  - **`env/` (`env/Dockerfile`, `env/Dockerfile.dockerignore`, `env/patches/`)**: commit + patch reproducible build of static musl `curl` (`--target curl-bin`) and differential-test reference bundle (default `export`: pinned native binary, test servers, and Core-IR translated with `tcb/c2lean`). The checked-in `curl-core` + dependency Lean modules (`proof/Curl/Code/All/`, `proof/Mbedtls/`, `proof/Zlib/`, `proof/Libpsl/`) are regenerated from its exported Core-IR via `oss-proof diff --only projects --ir-root`; no proof build depends on running Docker.
  - **Forbidden:** Python scripts, shell wrappers, `Makefile`s, or external Rust crates.
- **Exactly three Lean packages**, each pinned to a commit in `lakefile.toml` and `lake-manifest.json`: `iris-lean` `0e7603a8` (the `Iris` library), and the two it needs, `batteries` `b4b25a38` and `Qq` `ff055a2f`. Only the Iris-based logic (`proof/Logic/{Notation,Lang,Heap,WP,Adequacy,Contract,Libc,Auto}` and proofs built on it) may import them; nothing inside `tcb/` ever does (`check-arch`). A pin is bumped deliberately, one bump per change, with the gate; no other package is added.
- **Lean 4 conventions:** `lakefile.toml` enforces `-M 3072 -j 2` and `warningAsError = true`. Use 2-space indent, `/-! ... -/` headers, `/-- ... -/` public docstrings, `private` helpers, explicit `namespace ... end`.
- **Mandatory invariants:** **0 `sorry`**, **0 custom `axiom`**, **0 warnings**, **Kernel TCB ≤ 5,000 LOC**, **0 dead code**, never touch untracked user files, never rewrite pushed git history.

---

## 2. Repository Map & Enforced Opaque Barrier (`lake test`)

**All trusted code lives under `tcb/`.** Everything outside `tcb/` is **0 TCB**. `lake test` (`cproof check-arch`) mechanically audits the `.olean` import DAG. "Packages" means `Iris`, `Batteries`, `Qq`; "Iris logic" means `Logic.{Notation,Lang,Heap,WP,Adequacy,Contract,Libc,Auto}`:

| Layer / Path | Role | Forbidden Transitive Imports |
|---|---|---|
| `tcb/Core/` | LP64 types, `Core.IR`, public contracts, TU linking (**Kernel TCB**) + zero-TCB `Core.Notation` contract sugar | `Semantics`, `Libc`, `Tests`, `Logic`, `Spec`, packages |
| `tcb/CoreLoader/` | Single-source-of-truth `.olean` loader (`core_tu` builder + `exprToTU` extractor shared by proofs & `diff-curl`) | `Semantics`, `Libc`, `Tests`, `Logic`, `Spec`, packages |
| `tcb/Semantics/` | Pure C2y total `Semantics.step` + `Oracle` (**Kernel TCB**) | `Libc`, `Tests`, `Logic`, `Spec`, packages |
| `tcb/Libc/` | Executable C11/POSIX/glibc model `Libc.call` (**Libc TCB**) | `Tests`, `Logic`, `Spec`, packages |
| `tcb/Spec/` | Unified `ContractSafety` definition (**Kernel TCB**) | `Libc`, `Tests`, `Logic`, packages |
| `tcb/c2lean/` | Pure-`std` Rust Clang-AST → Core-IR compiler (**Compiler TCB**, linked by `tools/src/main.rs`) | *(Standalone Rust)* |
| `proof/Logic/Interface/` | Shared abstract values, pure evaluator, `@[c_vc]` lemmas & separation algebra base (0 TCB) | `Semantics`, `Libc`, `Tests`, `Logic.Soundness`, `Spec`, Iris logic, packages |
| `proof/Logic/Soundness/` | Bridge between `Semantics`/`Libc` and heaplet model (`Heaplet`, `StepRel`, `LibcRel`, `LibcSound`) | `Tests`, `Tool`, Iris logic, packages |
| `proof/Logic/{Notation,Lang,Heap,WP,Adequacy,Contract,Auto}` | The Iris program logic (0 TCB): `Semantics.step` as an Iris language, heaplet camera, weakest precondition rules, adequacy, `ContractSafety` assembly, and MetaM symbolic executor (`Auto`) | `Libc`, `Tests`, `Tool`, `Musl`, `Curl` |
| `proof/Logic/Libc.lean` | Iris specifications of `Libc.call` externals; the only Iris-logic module that imports `Libc` (via `Logic.Soundness.LibcSound`) | `Tests`, `Tool`, `Musl`, `Curl` |
| `proof/Musl/All/`, `proof/Musl/Glibc/` | Generated compiled musl C (`projects/musl/musl.cfg`) and glibc ABI bridge (`projects/musl/musl-glibc.cfg`); curl-core links `Musl.All` alone | `Semantics`, `Libc`, `Tests`, `Logic`, `Spec`, packages |
| `proof/Curl/Code.lean`, `proof/Curl/Code/All/` | Public `c_contract` entry (`mainContract`) + all 236 mechanically generated `curl-core` `core_tu` `.lean` units | `Semantics`, `Libc`, `Tests`, `Logic`, `Spec`, packages |
| `proof/Mbedtls/`, `proof/Zlib/`, `proof/Libpsl/` | All mechanically generated `curl-core` library `core_tu` `.lean` units (`mbedTLS` 116, `zlib` 15, `libpsl` 2) | `Semantics`, `Libc`, `Tests`, `Logic`, `Spec`, packages |
| `proof/Curl/Math/` | Pure mathematical models & invariants | `Core`, `Semantics`, `Libc`, `Tests`, `Logic`, `Spec`, packages |
| `proof/Curl/IrisProof[/…]` | Iris proofs: function specifications (`fnHolds`) and whole-program assembly (0 TCB; `check-tcb` audits every declaration) | `Tests`, `Tool` |
| `proof/Curl/Contract.lean` | Front-door public contract overview and top-level `Curl.safety` theorem (0 TCB) | `Tests`, `Tool` |
| `proof/Curl/NonVacuity.lean` | Unconditional non-vacuity and precondition satisfiability witnesses for `Curl.safety` | *(Assembly leaf)* |
| `proof/Tool/`, `proof/Tests/` | `cproof` CLI (`check`, `status`, `diff`), `Tests.Run`, `Tests.IoOracle` (loops over `Semantics.step` + `Libc.call`, 0 semantic rules), Litmus, `SemDiff` | *(Non-TCB)* |
| `env/` | Reproducible commit+patch `Dockerfile`, `Dockerfile.dockerignore`, and active build patches (`env/patches/`) | *(Build env)* |
| `tools/` | Pure-`std` Rust CLI (`diff`, `diff-curl`, `footprint`, `watchdog`; `tcb/c2lean/` is **Compiler TCB**) | *(Standalone CLI)* |
| `tests/` | Local C differential test programs (`*.c`) verified against Clang ASan/UBSan + `-O2` | *(Test inputs)* |

---

## 3. Core Engineering Rules

1. **One Semantics, No Switches, No Second Executor:**
   - Every semantic rule lives in `tcb/Semantics/` (`stepStmt`) or `tcb/Libc/` (`Libc.call`), with zero policy arguments. Update the matching row in [docs/UB-STANDARD.md](docs/UB-STANDARD.md) and `proof/Logic/Soundness/{StepRel,LibcRel}.lean` in the same commit.
   - Programs run **only** by iterating `Semantics.step` + `Libc.call` (`Tests.Run` / `Tests.IoOracle`). Never add a second interpreter or fast-path with separate rules.
2. **One IR (`.olean`) & Mechanical Generation:**
   - Generate `proof/Curl/Code/*.lean` via `oss-proof c2lean`. Never hand-edit translated C bodies.
   - Both execution (`diff-curl --module Curl.Code.All`) and proofs (`Curl.IrisProof`) must consume the exact same compiled `.olean` definitions.
   - Keep internal specifications in `proof/Curl/IrisProof/` (0 TCB); only public API entry points (`main`) carry contracts in `proof/Curl/Code.lean`.
3. **Strict Proof-LoC Budget (1:1 to 1:2 Proof:C LoC):**
   - Before proving any C module or function, set an explicit proof-LoC target of **1:1 to 1:2** relative to its C source LoC.
   - If a proof grows beyond **2× C LoC**, **stop writing proof boilerplate immediately** and generalize the reusable Iris engine (`proof/Logic/WP/*` and `proof/Logic/Auto.lean`) instead.
4. **Test Before Scaling:**
   - Every C construct, `c2lean` lowering fix, or `Libc` rule gets a regression test (`tcb/c2lean/tests.rs` and/or `tests/*.c`) verified against Clang (`-O0` ASan/UBSan + `-O2`) via `lake test` and `lake test -- diff`.

---

## 4. Mandatory Watchdog Build & Verification Gate

**Never** run unbounded or concurrent `lake build` / `lake test` / `cargo build` commands (and **do not** use `systemd-run --user --scope` on Linux). Build **one target at a time** wrapped in `oss-proof watchdog` (enforces process-tree `VmRSS + VmSwap`, host `MemAvailable` floor, timeout, and full process-group `SIGKILL`). Use `LEAN_NUM_THREADS=1` right after editing foundational `tcb/Core/`, `tcb/Semantics/`, or `proof/Logic/` files, and `LEAN_NUM_THREADS=2` otherwise:

```bash
RUSTFLAGS="-D warnings" cargo build --release --manifest-path tools/Cargo.toml -j 2
./tools/target/release/oss-proof watchdog --max-rss-mb 4096 --min-avail-mb 2048 -- \
  env LEAN_NUM_THREADS=2 lake build CoreLoader
./tools/target/release/oss-proof watchdog --max-rss-mb 4096 --min-avail-mb 2048 -- \
  env LEAN_NUM_THREADS=2 lake build Curl
./tools/target/release/oss-proof watchdog --max-rss-mb 4096 --min-avail-mb 2048 -- \
  env LEAN_NUM_THREADS=2 lake test
./tools/target/release/oss-proof watchdog --max-rss-mb 4096 --min-avail-mb 2048 -- \
  env LEAN_NUM_THREADS=2 lake exe cproof status
./tools/target/release/oss-proof watchdog --max-rss-mb 4096 --min-avail-mb 2048 -- \
  env LEAN_NUM_THREADS=2 lake test -- diff --only corpus
```

---

## 5. Strict Upstream Memory-Bug & Patch Policy

When verification or testing uncovers a candidate bug in upstream `curl` (or a dependency):

1. **Release-mode CLI-reproducible memory bugs only:** Genuine memory-safety issues only (OOB read/write, UAF, double/invalid free, stack overflow, uninit read, memory leak, or sanitizer-caught C UB), **directly reproducible via the `curl` CLI binary** (no synthetic internal harnesses) triggering **ASan / UBSan / LSan in Release mode** (`-O2 -DNDEBUG -fsanitize=address,undefined`, no `DEBUGBUILD`/`DEBUGASSERT`). If it does not reproduce this way, do **not** report or patch it.
2. **Upstream patch format only (under `env/patches/`, no advisory markdown):** Keep only active build patches or verified `curl-core` fixes under `env/patches/`, following upstream `CODE_STYLE.md` / `CONTRIBUTE.md` (for `curl`: 2-space indent, ≤ 79 cols, `/* ... */` comments, `area: short summary` subject, `git format-patch` format). Put the exact `curl ...` reproduce command and Release-mode sanitizer trace directly in the commit message; do not create new markdown advisory files.
3. **Check the trigger before proposing a fix upstream:** read the callers and the inputs that reach the code. A fix with no reachable trigger (hardening only) is not sent upstream.

---

## 6. Branches, Commits & Landing Work

- **`main` is the default branch** and the branch CI runs on. Always land gate-green work onto `main` and push to `origin/main` in the same session; do not let finished work sit uncommitted. A change that is not green is not pushed.
- **Commit by explicit file list.** The working tree may contain another person's or agent's uncommitted or staged changes. Commit only the files you changed (`git commit -- <files>`); never `git add -A`, never `git commit -a`, never stash, reset or clean what you did not create.
- **Never rewrite pushed history** (no force push, no amend of a pushed commit).
- **One logical change per commit**, with a message that says what changed and why, and gives the test numbers the change produced. A semantic change names the UB-STANDARD rows it touches.
- **After pushing, look at CI** for that commit. A red run is yours to fix or revert before starting something else.
- **Generated code** (`proof/Curl/Code/All/`, `proof/Mbedtls/`, `proof/Zlib/`, `proof/Libpsl/`, `proof/Musl/All/`, `proof/Musl/Glibc/`) is committed only as produced by `oss-proof c2lean` / `oss-proof diff --only projects`; only the glibc audit tier `proof/CurlFull/` is git-ignored and regenerated in CI.

---

## 7. Documentation Is Part of the Change

A change is not finished until the documents describe the repository as it now is. Update them in the same commit:

| If you change… | Update |
|---|---|
| a rule of `Semantics.step` or `Libc.call` | the row in [docs/UB-STANDARD.md](docs/UB-STANDARD.md); the description in [docs/SEMANTICS.md](docs/SEMANTICS.md) §1 if the mechanism is new |
| what is trusted, or a known gap between model and reality | [tcb/README.md](tcb/README.md) and the soundness ledger in [docs/PLAN.md](docs/PLAN.md) §4 (open, close or add a row) |
| any trusted-base size, test count or proof count | [README.md](README.md) "Status", [docs/SEMANTICS.md](docs/SEMANTICS.md) §2–§3, [docs/PLAN.md](docs/PLAN.md) §2 — with numbers copied from the gate output, never estimated |
| the target, a roadmap step, or a decision | [docs/PLAN.md](docs/PLAN.md) §1 and §5 (mark the step done, do not leave it reading as future work) |
| a curl build, its pins, or how the differential test is run | [projects/curl/README.md](projects/curl/README.md), the comments in the `.cfg` and [env/Dockerfile](env/Dockerfile), and the commands in [README.md](README.md) |
| the layer layout or an import rule | §2 of this file and `cproof check-arch` together |
| a build or gate command | §4 of this file, [README.md](README.md), `.github/workflows/ci.yml` |
| a rule people or agents must follow | this file |

Writing rules for these documents: state what exists and was checked, with the date for numbers; mark anything unmeasured or planned as such; no advisory or design-note files outside `docs/` and `projects/<P>/`; every command in a document must be one that was actually run.

---

## 8. Working With Several Agents

- **One build at a time across all agents** sharing a checkout. When more than one agent may build, every `lake` invocation takes a shared lock outside the watchdog (`flock <lockfile> oss-proof watchdog … -- lake build <target>`), and waiting on the lock is normal.
- **Delegate with a complete brief:** the goal, what is already known and ruled out, the files to read, the hard rules of this file that apply, and what the report must contain. A delegated agent does not commit; the delegating session re-runs the gate and reads the diff before committing.
- **Report facts:** what was run, the exact command, where the log is, and what failed or was skipped. "Verified by running" and "expected" are different statements and must be written as such.
- **Scratch work stays outside the repository** (logs, probe scripts, experimental builds under the git-ignored `build/`). If `/tmp` is small on the machine, set `TMPDIR` to a directory with space before building.
