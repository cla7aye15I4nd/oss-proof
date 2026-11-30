# Working in zlib-lean

The scope is **memory safety** of the patched zlib build identified in [`lakefile.toml`](lakefile.toml) (`[pins]`), authored directly in a C-like Lean 4 DSL ([`lean/C99/DSL/`](lean/C99/DSL)) whose C emission matches all 15 patched zlib `.o` objects and `libz.a` byte for byte. The goal [`Zlib.Spec.Goal.libz_safety`](lean/Zlib/Spec/Safety.lean#L179) is proved as [`Zlib.Proof.LibzAsm.libz_safety`](lean/Zlib/Proof/Libz/FinalTheorem.lean) with no hypotheses; every change must keep it that way. Do **not** add differential test harnesses or mock filesystems; byte-for-byte binary equality replaces differential testing.

## Layout

- All Lean modules live under `lean/` (`srcDir = "lean"` in [`lakefile.toml`](lakefile.toml)): `lean/C99/` (language model, DSL, proof framework), `lean/Zlib/` (C-like sources, `Spec/`, `Proof/`), `lean/Main.lean` (the `lean2c` tool). Module names do not contain `lean` (`C99.Semantics`, `Zlib.Proof.Invariant`).
- Do **not** add `.lean` files, patches or configuration files in the repository root. Every pinned version (upstream zlib commit, con-leche commit, the audited Clang) is in the `[pins]` table of [`lakefile.toml`](lakefile.toml), the one configuration file; the single patch is [`patches/zlib.patch`](patches/zlib.patch). Upstream zlib is fetched on demand into `build/upstream`; there is no submodule.
- `lean/Zlib/Proof.lean` must import the final theorem and the ledgers, so that the gates below cover the whole proof. A module that nothing imports is dead: delete it.

## Safety Documentation & Contracts

- Public API safety contracts live directly on `c_fn` declarations inside `lean/Zlib/*.lean` as Verus-style `requires` / `modifies` / `ensures` clauses, aggregated into [`Zlib.allContracts`](lean/Zlib.lean#L47) and [`Goal.libz_safety`](lean/Zlib/Spec/Safety.lean#L179). Distinguish exclusion of `RunState.ub` (`C99.Sem.Safe`) from bounded termination (`C99.Sem.TerminatesSafely` when `os.readBudget.isSome`).
- Contracts follow zlib's own documentation (`zlib.h`, source comments). Never narrow a contract or the specification to make a proof easier; if the C code is really wrong, fix it in [`patches/zlib.patch`](patches/zlib.patch) and re-run `make binary-equal`.
- Record manual decisions about C undefined behavior in the exception register ([`docs/SAFETY.md#3-manual-undefined-behavior-exceptions`](docs/SAFETY.md#3-manual-undefined-behavior-exceptions)). Cite the operation in both the semantics ([`lean/C99/Semantics.lean`](lean/C99/Semantics.lean)) and the patched C + Lean sources, its exact guard, and the effect on the safety claim. Keep newly discovered discrepancies open until resolved.
- For source comparisons and binary verification, always use the revision and patch in [`lakefile.toml`](lakefile.toml) (`[pins]`). `scripts/verify.sh reference build/reference` reconstructs patched zlib ([`scripts/verify.sh`](scripts/verify.sh)).

## Verification Rules

- Always keep the Core TCB ([`lean/C99/`](lean/C99.lean): `AST.lean`, `Mem.lean`, `Libc.lean`, `Semantics.lean`, `EmitC.lean`, `C99.lean`, `DSL/Contract.lean`) 100% zlib-agnostic and within the LOC budgets enforced by [`lean/Main.lean`](lean/Main.lean) (`make check`).
- Commands, matched to the change: `make build` (everything compiles, warnings are errors) and `make check` (API coverage, trusted-base audit, fresh-kernel replay of the whole proof) for any Lean, DSL, spec or proof edit; `make binary-equal` (and `MODE=pinned` on pinned Linux) whenever the C translation or ABI headers change. `make check-external` re-checks the final theorem's dependency closure with the pinned con-leche checker (slow; CI runs it). For documentation edits verify markdown links, Lean declaration names and Make targets.
- No `sorry`, no custom `axiom`, no warnings, at any commit.
