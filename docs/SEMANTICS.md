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
| `lean/Semantics/{Value,Mem,Ext,Eval,Step}.lean` | Yes (Kernel TCB) | Values, O(1) FBIP `Array`-backed memory with pairwise-disjoint non-zero `baseAddr` + `roRanges`, `TreeMap` locals/program, scoped `goto`, expression evaluation, and `step`. ≤ 2,000 kernel LOC enforced by `lake test` (`Core` + `Semantics` + `Spec`) |
| `lean/Libc/`, `lean/Libc.lean` | Yes (Libc TCB) | `Libc.call`: 416 C11/POSIX/glibc externals (`Alloc`, `AllocExt`, `MemStr`, `StringExt`, `Format`, `Stdio`, `PosixFd`, `PosixFs`, `PosixNet`, `PosixSys`, `Builtins`), audited in `[check-tcb]` |
| `tools/src/c2lean/` | Yes (Compiler TCB) | Mechanical Clang AST → `Core.IR` compiler (`oss-proof c2lean`) emitting `core_tu` `.lean` modules under `Projects/<P>/Code/`, audited in `[check-tcb]` |
| `lean/CoreLoader/` | No (kernel-checked) | Compile-time `core_tu` builder inserting concrete kernel-typechecked `Core.TranslationUnit` constants into `.olean` + exact inverse `exprToTU` extractor, ensuring proofs and `diff-curl` execution consume the identical `.olean` IR |
| `lean/Spec/ContractSafety.lean` | Yes (Kernel TCB) | The statement that is proved |
| `lean/Tests/Run.lean`, `lean/Tests/IoOracle.lean` | No | Test drivers iterating `Semantics.step` + `Libc.call` (fixed `refOracle` for corpus tests; real Linux syscall `Oracle` bridge over IPC for `curl` CLI tests; zero semantic rules) |
| `lean/Logic/Soundness/{StepRel,LibcRel}.lean` | No | The same rules as inductive relations, for proofs |
| `tools/src/{diff,diff_curl,os_bridge,watchdog}.rs` | No | Differential harness (`oss-proof diff`), native `curl` suite driver (`oss-proof diff-curl`), Linux syscall `Oracle` proxy, and process-tree memory watchdog |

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
| `lake test` | Rust unit tests (`-D warnings`), the import-barrier audit, 69 litmus cases, 4 `.olean` translation fixtures + JSON==`.olean` round-trip check, the 73 programs of `tests/sem-diff/` (exit status + `stdout` + UB; any disagreement fails), and the 3-tier TCB (Kernel ≤ 2,000 LOC, Compiler, Libc) and axiom audit of each project |
| `lake test -- diff` | The extended corpus (Cerberus, PNVI, TCC, GCC C-Torture; exit status + `stdout` + UB) and the translation of the projects in `projects/*/project.cfg` directly into `Projects/<P>/Code/` |
| `oss-proof diff-curl` (`lake test -- diff-curl`) | Upstream `curl/tests/runtests.pl` executed directly on `Semantics.step` + `Libc.call` over the compiled `Curl.Code.All` `.olean`s via `Tests.IoOracle` + `os_bridge.rs` (also run as a 16-shard matrix in CI) |

Results on 2026-12-09:

| Suite | Result |
|---|---|
| Litmus | 69/69 |
| `tests/sem-diff/` | 73/73 (exit status + `stdout` + UB) |
| Extended corpus, 1,606 runnable programs | 1,398 agree with Clang (1,265 value+`stdout`, 105 UB, 27 stricter, 1 N3322); 0 value/`stdout` mismatches; 0 missed UB; 201 extra UB; 7 out of fuel (Lean eval: 3.49 s) |
| `curl` Profile 0 & `curl-full` (`Curl.Code.All`) | 237/237 translation units compiled into kernel-checked `.olean`s under `Projects/Curl/Code/` and executed live via `oss-proof diff-curl --module Curl.Code.All` against upstream `runtests.pl` |

Of the 1,946 corpus files, 340 are not run: 134 use a C extension `c2lean` rejects, 80 do not
compile, 45 give different results at `-O0` and `-O2`, 39 fail translation, 34 have no `main`,
6 are excluded by name, 2 time out.

## 5. What Is Modelled and What Remains

`Libc.call` now models **416 C11/POSIX/glibc external symbols** across 12 modules (`Common`, `Alloc`,
`AllocExt`, `MemStr`, `StringExt`, `Format`, `Stdio`, `PosixFd`, `PosixFs`, `PosixNet`, `PosixSys`,
`Builtins`), including real `printf`/`snprintf`/`sscanf` formatting, glibc-compatible 4096-byte
`stdout` buffering, real `qsort`/`bsearch`/`atexit`/`quick_exit` C callbacks via `ExtOutcome.callFn`,
real calendar time (`gmtime`/`localtime`/`mktime`/`strftime`/`strptime`), sockets/DNS/poll/select/epoll,
filesystem/fd/directory/stat operations, single-threaded `pthread_*`, `iconv`, `<math.h>`, and C11
`va_start`/`va_arg`/`va_copy`/`va_end`.

`Mem` uses `Array (Option Block)` and `Array MemByte` with FBIP linear ownership (`RC = 1` in
`Tests.Run` and `Tests.IoOracle`), `LocalEnv` and `Program` use `Std.TreeMap`, achieving O(1) memory
updates and ~1.16 s evaluation over all 1,599 corpus programs (and ~10 s on heavy 11 KB URL / 150-dir
FTP `curl` tests).

Remaining extra UB reports on the extended corpus (201 total across 1,606 tests) are a mix of
unmodelled C/GNU externals (G8, e.g. `alloca`, `strtok`, `sin`, `__builtin_strcpy`), intentional
non-`void` fall-through rejection (FN-4), and remaining untriaged G9 strictness cases. None of them
compromises soundness (0 missed UB, 0 value/`stdout` mismatches).

## 6. What Remains

[PLAN.md](PLAN.md) lists the targets and the order of work: scale CI verification across all 16
`curl-cli-diff` shards, complete full Option-A multi-library execution (TLS/HTTP2/HTTP3/SSH/KRB5/LDAP),
and advance Track B bottom-up proofs (`Curl.Final.safety` with `extraTUs = []`).
