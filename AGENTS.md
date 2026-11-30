# Working in oss-proof

The scope is **memory safety** of pinned open-source C libraries, each authored directly in a C-like Lean 4 DSL ([`lean/framework/C99/DSL/`](lean/framework/C99/DSL)) whose C emission matches the library's own object files byte for byte. The first library is the patched zlib build identified in [`lakefile.toml`](lakefile.toml) (`[pins]`): all 15 `.o` objects and `libz.a` match, and the goal [`Zlib.Spec.Goal.libz_safety`](lean/projects/Zlib/Safety.lean#L156) is proved as [`Zlib.Proof.LibzAsm.libz_safety`](lean/projects/Zlib/Proof/Libz/FinalTheorem.lean) with no hypotheses; every change must keep it that way. Do **not** add differential test harnesses or mock filesystems; byte-for-byte binary equality replaces differential testing.

Work from the earlier draft is brought in step by step, in the order and under the acceptance checks of [`docs/ROADMAP.md`](docs/ROADMAP.md). Nothing enters `main` unless every gate below still passes; nothing unproved, unchecked or unused is brought along "for later".

## Layout

- All Lean modules live under `lean/` (`srcDir = "lean"` in [`lakefile.toml`](lakefile.toml)), in two layers:
  - **Framework, `lean/framework/C99/`** (library `C99`): the C model, the shared contract vocabulary ([`Spec.lean`](lean/framework/C99/Spec.lean)), the surface language (`DSL/`), the proof framework (`Proof/`) and the tooling ([`Tool.lean`](lean/framework/C99/Tool.lean)). It must stay project-agnostic: no import of, and no identifier from, any project.
  - **Projects, `lean/projects/<Name>/`** (one library each): `Code/` (the C files, one per original file under its original name: `inflate.c.lean` is module `Zlib.Code.«inflate.c»`; contracts are written on the functions), `Contract.lean` (the project's contract words), `Safety.lean` (the statement), `Proof/` (machine-only), `Tool.lean` (its entry in `lean2c`). `Zlib` is the subject of this repository; `Example` is the minimal template and must keep importing only `C99.*`.
  - What a person reads is `Code/`, `Contract.lean`, `Safety.lean` and the framework's model and `Spec.lean`. Nothing a reader needs may be placed under `Proof/`, and no proof under `Code/`.
  - `lean/Main.lean` is the `lean2c` tool: a list of projects. Module names do not contain `lean` (`C99.Semantics`, `Zlib.Proof.Core.Invariant`).
- Something generic that a second project would need (a predicate, a lemma about the model, a tool function) belongs in the framework, not in a project.
- Do **not** add `.lean` files, patches or configuration files in the repository root. Every pinned version (upstream zlib commit, con-leche commit, the audited Clang) is in the `[pins]` table of [`lakefile.toml`](lakefile.toml), the one configuration file; the single patch is [`patches/zlib.patch`](patches/zlib.patch). Upstream zlib is fetched on demand into `build/upstream`; there is no submodule.
- `lean/projects/Zlib/Proof.lean` must import the final theorem and the ledgers, so that the gates below cover the whole proof. A module that nothing imports is dead: delete it.

## Safety Documentation & Contracts

- Public API safety contracts live directly on `c_fn` declarations inside `lean/projects/Zlib/Code/` as Verus-style `requires` / `modifies` / `ensures` clauses, aggregated into [`Zlib.allContracts`](lean/projects/Zlib.lean#L47) and [`Goal.libz_safety`](lean/projects/Zlib/Safety.lean#L156). Distinguish exclusion of `RunState.ub` (`C99.Sem.Safe`) from bounded termination (`C99.Sem.TerminatesSafely` when `os.readBudget.isSome`).
- Contracts follow zlib's own documentation (`zlib.h`, source comments). Never narrow a contract or the specification to make a proof easier; if the C code is really wrong, fix it in [`patches/zlib.patch`](patches/zlib.patch) and re-run `make binary-equal`.
- Record manual decisions about C undefined behavior in the exception register ([`docs/SAFETY.md#3-manual-undefined-behavior-exceptions`](docs/SAFETY.md#3-manual-undefined-behavior-exceptions)). Cite the operation in both the semantics ([`lean/framework/C99/Semantics.lean`](lean/framework/C99/Semantics.lean)) and the patched C + Lean sources, its exact guard, and the effect on the safety claim. Keep newly discovered discrepancies open until resolved.
- For source comparisons and binary verification, always use the revision and patch in [`lakefile.toml`](lakefile.toml) (`[pins]`). `scripts/verify.sh reference build/reference` reconstructs patched zlib ([`scripts/verify.sh`](scripts/verify.sh)).

## Verification Rules

- Keep the framework's trusted files ([`lean/framework/C99/`](lean/framework/C99.lean): `AST.lean`, `Mem.lean`, `Libc.lean`, `Semantics.lean`, `EmitC.lean`, `C99.lean`, `DSL/Contract.lean`, `Spec.lean`) project-agnostic, and they and each project's statement within the line budgets enforced by `lean2c <project> check-tcb` ([`lean/framework/C99/Tool.lean`](lean/framework/C99/Tool.lean), each project's `Tool.lean`; run by `make check`).
- Commands, matched to the change: `make build` (everything compiles, warnings are errors) and `make check` (API coverage, trusted-base audit, fresh-kernel replay of the whole proof) for any Lean, DSL, spec or proof edit; `make binary-equal` (and `MODE=pinned` on pinned Linux) whenever the C translation or ABI headers change. `make check-external` re-checks the final theorem's dependency closure with the pinned con-leche checker (slow; CI runs it). For documentation edits verify markdown links, Lean declaration names and Make targets.
- No `sorry`, no custom `axiom`, no warnings, at any commit.
