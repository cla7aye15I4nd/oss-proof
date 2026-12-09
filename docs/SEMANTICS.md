# The Semantics: One Standard, One Function

This file describes how `oss-proof` defines C, how that definition is tested, and what it cannot
do yet. [UB-STANDARD.md](UB-STANDARD.md) is the rule-by-rule list of undefined behaviour; this
file is the map around it.

## 1. The Three Decisions

1. **One standard.** Undefined behaviour is what the C2y working draft says it is, on x86-64 Linux
   with Clang, as pinned in [UB-STANDARD.md](UB-STANDARD.md) section 1. `NULL + 0`,
   `NULL - NULL` and zero-length `memcpy`/`memcmp` on a null pointer are defined (N3322). There is
   no C11 or C17 mode.
2. **One function.** The semantics is the executable, total function `Semantics.step`, with the
   external functions in `Libc.call`. Theorems are stated about it and tests run it. It takes no
   policy argument: there are no switches, modes or profiles.
3. **No separate executor.** Tests run `Semantics.step` itself through the test driver `Tests.Run`,
   a loop with no rules of its own. Nothing else runs C programs.

## 2. What Was Removed, and Why

| Removed | What it was | Why it was wrong |
|---|---|---|
| A relational semantics separate from the interpreter | The theorems were about an inductive relation; the tests ran a different, hand-written interpreter | A test said nothing about the definition the theorems use |
| `SemPolicy` (`allowC2yZeroLen`, `strictPtrEqLiveness`) and every `pol` parameter | Switches that chose between C11 and C2y rules at each use | Every theorem had to say which combination it meant, and only one combination was ever wanted |
| `Exec.Cli` (2,185 lines) | A second, faster interpreter with its own memory, its own statement rules and about 130 externals | A program that only `Exec.Cli` could run was not evidence about `Semantics.step`. The extended corpus and the `curl` suite ran only there |
| `cproof run-cli`, `oss-proof diff --mode`, the executor-parity check, `allowSentinel0` in `Eval.evalPtrCmpWith` | Code that existed to serve or to check `Exec.Cli` | Dead once `Exec.Cli` is gone |
| The `curl` CLI suite (83 cases) and the comparison of program output | Tests that ran on `Exec.Cli` only | They never tested the semantics. They come back when `Semantics.step` can run them (section 6) |

## 3. Layout

| Path | Trusted | Content |
|---|---|---|
| `lean/Semantics/{Value,Mem,Ext,Eval,Step}.lean` | Yes | Values, memory, expression evaluation, and `step`. 1,773 lines counted by `lake test`, cap 2,000 |
| `lean/Libc/`, `lean/Libc.lean` | Yes | `Libc.call`: the external functions (section 5) |
| `lean/Spec/ContractSafety.lean` | Yes | The statement that is proved |
| `lean/Tests/Run.lean` | No | The test driver: initial state, the oracle of each step, the loop |
| `lean/Logic/Soundness/{StepRel,LibcRel}.lean` | No | The same rules as inductive relations, for proofs |
| `tools/src/diff.rs` | No | The differential harness (`oss-proof diff`) |

The function and the safety statement:

```lean
def step (prog : Program) (ext : ExtFn) (o : Oracle) : RunState → RunState

def Step (prog : Program) (ext : ExtFn) (s s' : RunState) : Prop :=
  ∃ o, step prog ext o s = s'

def Safe (prog : Program) (ext : ExtFn) (s0 : RunState) : Prop :=
  ∀ s', Star (Step prog ext) s0 s' → ¬ s'.isUB
```

- `RunState` is `running`, `returned`, `exited code` or `ub`. A violated side condition steps to
  `ub`. `exited` is how `exit` and `abort` end a program; it is neither UB nor a return.
- `Oracle` carries every choice the environment makes in one step: block addresses, whether a call
  fails, an integer, bytes, a function symbol. `Safe` quantifies over all oracles, so a proof
  covers every address layout and every `malloc` failure. `Tests.Run` picks one oracle per step,
  so a test covers one execution.
- `Spec.ContractSafety tus contracts ext stackBudget` says: for every contract and every start
  state that satisfies its `requires`, the function is `Safe`.

The proofs do not unfold `step`. `StepRel` and `LibcRel` restate the rules as relations, and
`stepRel_of_step` and `call_refines` prove that every transition of the functions is a transition
of the relations. `contractSafety_of_rel` then turns safety of the relation into safety of the
function. If a relation were wrong, that proof would fail; the relations are not trusted.

## 4. How It Is Tested

Each test program is compiled by Clang twice (`-O0` with ASan and UBSan, and `-O2`), translated by
`oss-proof c2lean`, and run on `Tests.Run`. The harness compares the exit status and whether
undefined behaviour is reported.

| Command | Runs |
|---|---|
| `lake test` | Rust unit tests, the import-barrier audit, 57 litmus cases, 4 translation fixtures, the 61 programs of `tests/sem-diff/` (any disagreement fails), and the kernel-size and axiom audit of each project |
| `lake test -- diff` | The extended corpus (Cerberus, PNVI, TCC, GCC C-Torture) and the translation of the projects in `projects/*/project.cfg` |

Results on 2026-12-09:

| Suite | Result |
|---|---|
| Litmus | 57/57 |
| `tests/sem-diff/` | 61/61 |
| Extended corpus, 1587 runnable programs | 1223 agree with Clang; 0 value mismatches; 0 UB that Clang reports and the model misses; 356 UB reports that Clang does not make; 8 out of fuel |
| `curl` Profile 0 | 235/235 translation units translated; not run |

Of the 1934 corpus files, 347 are not run: 124 use a C extension `c2lean` rejects, 81 do not
compile, 54 fail translation, 45 give different results at `-O0` and `-O2`, 34 have no `main`,
7 are excluded by name, 2 time out.

## 5. What the Model Cannot Run Yet

The 356 extra UB reports are the measure of what is missing. None of them makes a theorem wrong:
the model rejects a program that C accepts.

| Count | Cause | Where it is tracked |
|---|---|---|
| 198 | A call to an external `Libc.call` does not have: `printf` 79, `__builtin_va_start` 46, `strcpy` 8, `sprintf` 8, and others | UB-STANDARD G8, G3 |
| 63 | The `}` of a non-`void` function is reached and the caller ignores the value. The model rejects this on purpose | UB-STANDARD FN-4 |
| 95 | Not triaged: UB at a load, an assignment, a store, a call of a defined function, a return, a condition or a global initializer | UB-STANDARD G9 |

`Libc.call` models these externals and nothing else:

- allocation: `malloc`, `calloc`, `free`, `realloc`
- memory and strings: `memcpy`, `memmove`, `memset`, `memcmp`, `strlen`, `strcmp`, `strncmp`,
  `strchr`, `strcspn`, `strpbrk`, `snprintf` (arguments unconstrained, G1), `strftime`
- descriptors and signals: `open`, `close`, `read`, `fcntl`, `signal`
- termination: `exit`, `_exit`, `_Exit`, `abort`
- compiler builtins: `__builtin_memcpy`/`memmove`/`memset`, bit counting, byte swap, the three
  overflow checks, `__builtin_expect`, `__builtin_prefetch`, `__builtin_constant_p`, four C11
  atomics

Other limits:

- No variadic function body can run (`va_arg` is UB, G3).
- No program output is kept, so nothing a program prints is compared (G7).
- `Tests.Run` starts `main` with `argc = 1`; there is no way to pass arguments, files or sockets.
- Memory is a chain of closures (`Mem.blocks : BlockId → Option Block`,
  `Block.bytes : Nat → MemByte`) and the locals are a list that grows. A long-running program costs
  quadratic time: a loop of 1,280 rounds over a few arrays takes about 65 s.
- The unsound corners G1, G4, G5 and G10 of UB-STANDARD section 5 are still open.

## 6. What Remains

[PLAN.md](PLAN.md) lists the targets and the order of work. Track A there is the list for this
file: close the unsound corners, triage the unexplained reports, add variadic functions and the
missing externals, compare output, make memory fast, then run `curl` and its own test suite.
