# Working in `oss-proof` (`c-proof`)

Agent & contributor operating manual. For current targets, live metrics, and the 4-phase roadmap (including musl-C TCB slimming & full-stack `curl`), see [docs/PLAN.md](docs/PLAN.md). For normative UB rules, see [docs/UB-STANDARD.md](docs/UB-STANDARD.md); for semantics/TCB architecture, see [docs/SEMANTICS.md](docs/SEMANTICS.md).

---

## 1. Strict Language & Style Standards

- **Two languages only (zero glue):**
  - **Lean 4** (`lean/`, `lakefile.toml`): Core IR, `CoreLoader`, operational semantics, `Libc`, opaque program logic, soundness proofs, project proofs, `cproof` test driver.
  - **Pure-`std` Rust** (`tools/`, empty `[dependencies]`): CLI (`oss-proof c2lean`, `diff`, `diff-curl`, `footprint`, `watchdog`), zero warnings under `RUSTFLAGS="-D warnings"`, zero `#[allow(dead_code)]`, colocated `#[cfg(test)]`.
  - **C** (`tests/sem-diff/`): Target-language differential test inputs only.
  - **`projects/<P>/Dockerfile`**: differential-test reference build only (pinned native binary + its translation with the repository's own `c2lean`); never an input of a Lean build.
  - **Forbidden:** Python scripts, shell wrappers, `Makefile`s, or external Rust crates.
- **Lean 4 conventions:** `lakefile.toml` enforces `-M 3072 -j 2` and `warningAsError = true`. Use 2-space indent, `/-! ... -/` headers, `/-- ... -/` public docstrings, `private` helpers, explicit `namespace ... end`.
- **Mandatory invariants:** **0 `sorry`**, **0 custom `axiom`**, **0 warnings**, **Kernel TCB ≤ 5,000 LOC**, **0 dead code**, never touch untracked user files, never rewrite pushed git history.

---

## 2. Repository Map & Enforced Opaque Barrier (`lake test`)

`lake test` (`cproof check-arch`) mechanically audits the `.olean` import DAG:

| Layer / Path | Role | Forbidden Transitive Imports |
|---|---|---|
| `lean/Core/` | LP64 types, `Core.IR`, public contracts, TU linking (**Kernel TCB**) | `Semantics`, `Libc`, `Tests`, `Logic`, `Spec` |
| `lean/CoreLoader/` | Single-source-of-truth `.olean` loader (`core_tu` builder + `exprToTU` extractor shared by proofs & `diff-curl`) | `Semantics`, `Libc`, `Tests`, `Logic`, `Spec` |
| `lean/Semantics/` | Pure C2y total `Semantics.step` + `Oracle` (**Kernel TCB**) | `Libc`, `Tests`, `Logic`, `Spec` |
| `lean/Libc/` | Executable C11/POSIX/glibc model `Libc.call` (**Libc TCB**) | `Tests`, `Logic`, `Spec` |
| `lean/Spec/` | Unified `ContractSafety` definition (**Kernel TCB**) | *(TCB leaf)* |
| `lean/Logic/Interface/` | Opaque separation logic, `WPRules`, `LibcAxioms`, pure-math `VCGen` (0 TCB) | `Semantics`, `Libc`, `Tests`, `Logic.Soundness`, `Spec` |
| `lean/Logic/Soundness/` | Only bridge between `Semantics`/`Libc` and `Logic/Interface` + `Spec` (`StepRel`/`LibcRel` + `Adequacy`) | *(Bridge layer)* |
| `lean/Projects/<P>/Code/` | Mechanically generated `core_tu` `.lean` units + public contract(s) | `Semantics`, `Libc`, `Tests`, `Logic`, `Spec` |
| `lean/Projects/<P>/Math/` | Pure mathematical models & invariants | `Core`, `Semantics`, `Libc`, `Tests`, `Logic`, `Spec` |
| `lean/Projects/<P>/Proof/` | Parameterized `Logic.Interface` proofs & internal summaries (0 TCB) | `Semantics`, `Libc`, `Tests`, `Logic.Soundness`, `Spec` |
| `lean/Projects/<P>/FinalTheorem.lean` | Instantiates `Logic.Soundness` + `Adequacy` → `Spec.ContractSafety` & non-vacuity | *(Assembly leaf)* |
| `lean/Tool/`, `lean/Tests/` | `cproof` CLI, `Tests.Run`, `Tests.IoOracle` (loops over `Semantics.step` + `Libc.call`, 0 semantic rules), Litmus, `SemDiff` | *(Non-TCB)* |
| `tools/` | Pure-`std` Rust CLI (`tools/src/c2lean/` audited in `[check-tcb]` as **Compiler TCB**) | *(Standalone CLI)* |

---

## 3. Core Engineering Rules

1. **One Semantics, No Switches, No Second Executor:**
   - Every semantic rule lives in `Semantics.step` (`stepStmt`) or `Libc.call`, with zero policy arguments. Update the matching row in [docs/UB-STANDARD.md](docs/UB-STANDARD.md) and `Logic/Soundness/{StepRel,LibcRel}.lean` in the same commit.
   - Programs run **only** by iterating `Semantics.step` + `Libc.call` (`Tests.Run` / `Tests.IoOracle`). Never add a second interpreter or fast-path with separate rules.
2. **One IR (`.olean`) & Mechanical Generation:**
   - Generate `Projects/<P>/Code/*.lean` via `oss-proof c2lean`. Never hand-edit translated C bodies.
   - Both execution (`diff-curl --module Curl.Code.All`) and proofs (`Curl.Proof`) must consume the exact same compiled `.olean` definitions.
   - Keep internal summaries in `Projects/<P>/Proof/` (0 TCB); only public API entry points (e.g. `main`) carry DSL contracts.
3. **Test Before Scaling:**
   - Every C construct, `c2lean` lowering fix, or `Libc` rule gets a regression test (`tools/src/c2lean/tests.rs` and/or `tests/sem-diff/`) verified against Clang (`-O0` ASan/UBSan + `-O2`) via `lake test` and `lake test -- diff`.

---

## 4. Mandatory Watchdog Build & Verification Gate

**Never** run unbounded or concurrent `lake build` / `lake test` / `cargo build` commands (and **do not** use `systemd-run --user --scope` on Linux). Build **one target at a time** wrapped in `oss-proof watchdog` (enforces process-tree `VmRSS + VmSwap`, host `MemAvailable` floor, timeout, and full process-group `SIGKILL`). Use `LEAN_NUM_THREADS=1` right after editing foundational `Core/` or `Semantics/` files, and `LEAN_NUM_THREADS=2` otherwise:

```bash
RUSTFLAGS="-D warnings" cargo build --release --manifest-path tools/Cargo.toml -j 2
./tools/target/release/oss-proof watchdog --max-rss-mb 4096 --min-avail-mb 2048 -- \
  env LEAN_NUM_THREADS=2 lake build CoreLoader
./tools/target/release/oss-proof watchdog --max-rss-mb 4096 --min-avail-mb 2048 -- \
  env LEAN_NUM_THREADS=2 lake build DemoCli
./tools/target/release/oss-proof watchdog --max-rss-mb 4096 --min-avail-mb 2048 -- \
  env LEAN_NUM_THREADS=2 lake build Curl
./tools/target/release/oss-proof watchdog --max-rss-mb 4096 --min-avail-mb 2048 -- \
  env LEAN_NUM_THREADS=2 lake test
./tools/target/release/oss-proof watchdog --max-rss-mb 4096 --min-avail-mb 2048 -- \
  env LEAN_NUM_THREADS=2 lake test -- diff --only corpus
```

---

## 5. Strict Upstream Memory-Bug & Patch Policy

When verification or testing uncovers a candidate bug in upstream `curl` (or a dependency):

1. **Release-mode CLI-reproducible memory bugs only:** Genuine memory-safety issues only (OOB read/write, UAF, double/invalid free, stack overflow, uninit read, memory leak, or sanitizer-caught C UB), **directly reproducible via the `curl` CLI binary** (no synthetic internal harnesses) triggering **ASan / UBSan / LSan in Release mode** (`-O2 -DNDEBUG -fsanitize=address,undefined`, no `DEBUGBUILD`/`DEBUGASSERT`). If it does not reproduce this way, do **not** report or patch it.
2. **Upstream patch format only (under `patch/`, no advisory markdown):** Follow upstream `CODE_STYLE.md` / `CONTRIBUTE.md` (for `curl`: 2-space indent, ≤ 79 cols, `/* ... */` comments, `area: short summary` subject, `git format-patch` format). Put the exact `curl ...` reproduce command and Release-mode sanitizer trace directly in the commit message; do not create new markdown advisory files.
