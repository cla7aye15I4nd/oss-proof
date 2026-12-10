# Semantics, Execution & TCB Architecture

How `oss-proof` defines C2y, why execution and proofs are guaranteed to run on the exact same IR, and what is trusted. Rule-by-rule UB definitions live in [UB-STANDARD.md](UB-STANDARD.md); targets and roadmap live in [PLAN.md](PLAN.md).

---

## 1. Core Design Invariants

1. **One Standard (No Switches).** C2y working draft (N3886 + N3322 zero-length null ops) on Linux x86-64 LP64 with Clang. `Semantics.step` and `Libc.call` take no mode or policy arguments.
2. **One Executable Semantics.** `Semantics.step` + `Libc.call` is the sole definition of C execution:
   ```lean
   def step (prog : Program) (ext : ExtFn) (o : Oracle) : RunState → RunState
   def Step (prog : Program) (ext : ExtFn) (s s' : RunState) : Prop := ∃ o, step prog ext o s = s'
   def Safe (prog : Program) (ext : ExtFn) (s0 : RunState) : Prop := ∀ s', Star (Step prog ext) s0 s' → ¬ s'.isUB
   ```
   - `Oracle` resolves all nondeterminism (block base addresses, allocator failure, OS syscall outputs/errors). Formal proofs quantify over **all** `Oracle`s (`∀ o`); differential test drivers (`Tests.Run`, `Tests.IoOracle`) supply one concrete `Oracle` per step (zero semantic rules of their own).
   - `RunState` is `running`, `returned`, `exited code` (for `exit`/`abort`, neither UB nor return), or `ub`.
   - **Asynchronous signals** are part of `step`. `OSState` holds the handler table (`sigHandlers`) and the stack of running handlers (`sigActive`); `Oracle.sig` is a signal the environment delivers before the step. If a handler is installed for it and not already running, `deliverSignal` calls it like an ordinary function and keeps the interrupted statement on the frame's continuation; otherwise the step is an ordinary one. While a handler runs, `sigCtxOk` makes every access to storage older than the handler and every external call other than `abort`/`_Exit`/`_exit`/`write` UB (stricter than ISO C: no `volatile sig_atomic_t` exception). Only `signal`/`sigaction` can change the table and no external can change `sigActive`: `step` restores both after every external call (`ExtOutcome.sealSig`), whatever `ext` returns. `Spec.ContractSafety` starts from a state with no handler installed. Rules: [UB-STANDARD.md](UB-STANDARD.md) §3.7. The test executors deliver a signal only on the step after the program sends one to itself (`kill(getpid(), n)`, `Tests.Run.selfKill?`); that is a choice of oracle, not a rule.
3. **One Single-Source-of-Truth IR (`.olean`).**
   - `oss-proof c2lean` emits `core_tu <id> r###"<json>"###` directly into `lean/Projects/<P>/Code/*.lean`.
   - `CoreLoader` (`lean/CoreLoader/{Json,Macro}.lean`) parses the JSON at compile time and registers a concrete, kernel-typechecked `Core.TranslationUnit` constant in the `.olean` (bypassing Lean syntax elaboration and C codegen — compiling all 236 `curl` modules in ~50 s).
   - Both formal proofs (`Curl.Proof` / `Curl.FinalTheorem`) and live differential execution (`cproof run-curl-worker --module Curl.Code.All`) consume the **exact same compiled `.olean` constants** (`CoreLoader.Macro.loadProgramFromModule`).
4. **Block Memory Model + Disjoint `baseAddr`.**
   - Memory (`Semantics/Mem.lean`) is a **CompCert/PNVI-style block model**: `blockArr : Array (Option Block)` with `Val.ptr (b : BlockId) (off : Int64) (sub : SubObj)` enforcing block provenance, subobject bounds, and `roRanges` (`const` locals/fields) via O(1) FBIP in-place mutation (`RC = 1`).
   - Each `Block` also carries an oracle-chosen, non-zero, aligned, pairwise-disjoint `baseAddr : Nat` (`Mem.disjointAddr`, `Mem.pickBase`) solely to support C's 3 address-observing features (`(uintptr_t)p` / `%p`, manual buffer alignment like `gethostbyname_r`, and C17 6.5.9p6 one-past-end `==`). Above the opaque barrier (`Logic/Interface/` and `Projects/*/Proof/`), `baseAddr` is completely hidden.

---

## 2. Three-Tier TCB & Module Map

`lake test` (`cproof check-tcb` and `cproof check-arch`) enforces the opaque import barrier, verifies `0 sorry` and standard Lean axioms only (`propext`, `Classical.choice`, `Quot.sound`), and audits all three TCB tiers. The axiom check walks the whole dependency closure of each reported theorem — types, bodies of definitions, theorems and opaque constants, constructors, recursors — in this repository and in the three pinned Lean packages (`iris-lean`, `batteries`, `Qq`); it is reported for each project's `<P>.Final.safety` and for every declaration of the Iris-based logic (662 on 2026-12-10), so that a rule is covered before any proof uses it; a planted axiom in a module of the logic was rejected:

| Layer / Path | Trust Tier | Size (2026-12-09) | Responsibility |
|---|---|---|---|
| `lean/Core/`, `lean/Semantics/`, `lean/Spec/` | **Kernel TCB** | **2,063 / 5,000 LOC** (hard cap) | LP64 types, `Core.IR`, `Mem`/`Eval`/`step` (incl. signal delivery), `ContractSafety` |
| `tools/src/c2lean/*.rs` | **Compiler TCB** | **9,292 LOC** | Mechanical Clang AST + layouts → `core_tu` `.lean` (`constAsserts` layout-checked). Audited construct by construct on 2026-12-10: what it rejects and what it accepts without modelling is listed in [UB-STANDARD.md](UB-STANDARD.md) §4 |
| `lean/Libc.lean`, `lean/Libc/*.lean` | **Libc TCB** | **2,500 LOC** (10 files; `-77.6%` vs 11.2k) | Thin C11 allocators (`Alloc`), hot byte primitives (`MemStr`), C11 atomics/builtins, and Linux x86-64 syscalls |
| `lean/Musl/All/*.lean`, `lean/Musl/Glibc/*.lean` | Not trusted | 0 TCB (**236** + **3** `.olean` TUs; the 3 are the glibc ABI bridge, linked only for programs translated against glibc headers) | Compiled musl C (`stdio`, `vfprintf`/`vfscanf`, `stdlib`, `string`, `math`, `regex`, `glob`, `time`, `inet_*`, POSIX wrappers) running directly on `Semantics.step` |
| `lean/CoreLoader/` | Not trusted | kernel-checked | `core_tu` `.olean` constant builder & `exprToTU` inverse extractor; the executor's linker `linkTUArray` (archives searched on demand; a unit's record type that differs from the one already linked under its tag keeps a name of its own, and so do the `static` symbols of a unit whose file name an earlier unit has — `Core.linkTUs` does neither, [PLAN.md](PLAN.md) §4 row E8) |
| `lean/Logic/Interface/` | Not trusted | 0 TCB | Pure-math separation algebra (`SepAlg`), `WPRules`, `LibcAxioms`, `VCGen` |
| `lean/Logic/Soundness/` | Not trusted | Lean-checked bridge | `StepRel` (statement rules `StmtRel` + signal rules)/`LibcRel` refinement (`stepRel_of_step`, `call_refines`) + `Adequacy` (carries "no handler installed, none running") |
| `lean/Logic/{Lang,Heap,WP,Adequacy,Contract,Libc,Auto}` | Not trusted | Lean-checked; imports `iris-lean`; 3,740 lines | The program logic on Iris, being built beside the two rows above (2026-12-10). `Lang`: `Semantics.step` as an Iris language (a thread is a statement with its frame stack, or a finished run; a primitive step is `∃ oracle, step …`; `ub` is the only stuck thread). `Heap`: `Logic.Soundness.Heaplet` as a camera, authoritative copy in the state interpretation (`Heaplet.Holds` + "no handler installed, none running" + the frames the proof pushed), fragments as ownership; `at_open` turns any frame-preserving fact about `Holds` into a ghost update; a frame token per pushed frame; `holds_freeStack` frees the stack blocks of a frame. `WP`: lifting lemma over all oracles and four step lemmas (read, change, push, pop); `wpC` for a statement with its known continuation; `wpA`, the same over an abstract environment, with rules for assignment, `if`, `while`, `switch`, `break`/`continue`, load, store; function specifications `fnHolds` (persistent), call, return, recursion by Löb; `wpA_call_ext` for an external function described by a `c99ExtValid` fact. `Adequacy`: `c_adequacy` (Iris's `wp_strong_adequacy_gen`: the postcondition is an assertion that holds in the final memory) and `safe_of_adequate` (back to `Semantics.Safe`). `Contract`: `contractSafety_of_proved`, from proved entry points to `Spec.ContractSafety`; `ensures` is read in the final memory (`EnsuresOf`). `Libc`: the descriptions of `Libc.call`. `WP/Field`: `fieldPt`, the points-to assertion of a struct field together with its layout and bounds, and the load and store of a field. `Auto`: a symbolic executor on the Iris proof mode; it only builds applications of the rules. `DemoCli.IrisProof.safety` is the first project theorem proved on this logic (the statement of `DemoCli.Final.safety`); `Curl.IrisProof.Dynbuf` proves four functions of `dynbuf.c` on it. Not yet: scopes, `goto`, varargs, `exit`, bit-fields |
| `lean/Tests/`, `tools/src/{diff*,os_bridge,watchdog}.rs` | Not trusted | test harness | `Tests.Run`, `Tests.IoOracle` + Linux syscall proxy, differential runners, memory watchdog |

---

## 3. Verification & Differential Testing Gate

| Command | Coverage | Verified Result (2026-12-10) |
|---|---|---|
| `lake test` | Rust unit tests (`-D warnings`), `check-arch`, Litmus, 4 `.olean` fixtures, local `tests/sem-diff/` (exit + `stdout` + UB), 3-tier TCB & axiom audit | **80/80** Rust, **80/80** Litmus, **4/4** `.olean` fixtures, **93/93** local C, `0` warnings / `0` sorry |
| `lake test -- diff --only corpus` | JSON==`.olean` round-trip + Cerberus, PNVI, TCC, GCC C-Torture vs Clang (`-O0` ASan/UBSan & `-O2`) | **4/4** JSON==`.olean`; **1,420 / 1,624** agree (**27.4 s**, `0` mismatches, `0` missed UB, 195 strict/unmodelled extra UB, 9 OOF) |
| `oss-proof diff-curl --module Curl.Code.All --lib Mbedtls.All --lib Zlib.All --lib Libpsl.All` | curl-core, the proof object: curl's `runtests.pl` from the reference image, executed live on `Semantics.step` + `Libc.call` over **236** curl + **116** mbedTLS + **15** zlib + **2** libpsl `.olean` TUs and `Musl.All`; the native binary of the same image is the reference ([projects/curl/README.md](../projects/curl/README.md) §1) | **879 / 894** tests pass (2026-12-10, host without stunnel; the reference passes 893); the 15 and test 5029 (whole suite, CI) are listed by cause in [PLAN.md](PLAN.md) Phase 4; CI: 8 shards with those 16 excluded, 893 pass |
| `oss-proof diff-curl --module Curl.Code.All --lib Musl.Glibc` | The `curl-full` configuration (upstream head, glibc headers, every protocol; audit tier) over `Curl.Code.All` + the glibc bridge + `Musl.All` | 16-shard CI matrix |

The differential test runs the proof object (curl-core: musl headers, mbedTLS, threaded resolver) since 2026-12-10; what it does not pass yet is the work list of Phase 4 in [PLAN.md](PLAN.md) §5. What is trusted and which gaps are open is the soundness ledger, [PLAN.md](PLAN.md) §4.
