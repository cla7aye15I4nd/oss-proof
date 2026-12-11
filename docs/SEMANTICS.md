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
   - `oss-proof c2lean` emits `core_tu <id> r###"<json>"###` directly into `proof/Curl/Code/*.lean`.
   - `CoreLoader` (`tcb/CoreLoader/{Json,Macro}.lean`) parses the JSON at compile time and registers a concrete, kernel-typechecked `Core.TranslationUnit` constant in the `.olean` (bypassing Lean syntax elaboration and C codegen — compiling all 236 `curl` modules in ~50 s).
   - Both formal proofs (`Curl.IrisProof` / `Curl.Contract`) and live differential execution (`cproof run-curl-worker --module Curl.Code.All`) consume the **exact same compiled `.olean` constants** (`CoreLoader.Macro.loadProgramFromModule`).
4. **Block Memory Model + Disjoint `baseAddr`.**
   - Memory (`tcb/Semantics/Mem.lean`) is a **CompCert/PNVI-style block model**: `blockArr : Array (Option Block)` with `Val.ptr (b : BlockId) (off : Int64) (sub : SubObj)` enforcing block provenance, subobject bounds, and `roRanges` (`const` locals/fields) via O(1) FBIP in-place mutation (`RC = 1`).
   - Each `Block` also carries an oracle-chosen, non-zero, aligned, pairwise-disjoint `baseAddr : Nat` (`Mem.disjointAddr`, `Mem.pickBase`) solely to support C's 3 address-observing features (`(uintptr_t)p` / `%p`, manual buffer alignment like `gethostbyname_r`, and C17 6.5.9p6 one-past-end `==`). In the program logic (`proof/Logic/` and `proof/Curl/IrisProof/`), `baseAddr` is abstracted away.

---

## 2. Three-Tier TCB (`tcb/`) & Module Map

**All trusted code lives inside `tcb/`** ([tcb/README.md](../tcb/README.md)). `lake test` (`cproof check-tcb` and `cproof check-arch`) enforces the opaque import barrier, verifies `0 sorry` and standard Lean axioms only (`propext`, `Classical.choice`, `Quot.sound`), and audits all three TCB tiers. The axiom check walks the whole dependency closure of `Curl.safety`, every declaration of the Iris program logic (**2,346** on 2026-12-11), and every declaration of `Curl.IrisProof` (**2,496** on 2026-12-11) — across this repository and the three pinned Lean packages (`iris-lean`, `batteries`, `Qq`):

| Layer / Path | Trust Tier | Size (2026-12-11) | Responsibility |
|---|---|---|---|
| `tcb/Core/`, `tcb/Semantics/`, `tcb/Spec/` | **Kernel TCB** | **2,072 / 5,000 LOC** (hard cap) | LP64 types, `Core.IR`, `Mem`/`Eval`/`step` (incl. signal delivery & `ErrnoInitOk`), `ContractSafety` (+ zero-TCB `tcb/Core/Notation.lean` contract sugar, not counted in Kernel TCB) |
| `tcb/c2lean/*.rs` | **Compiler TCB** | **9,532 LOC** (13 files) | Mechanical Clang AST + layouts → `core_tu` `.lean` (`constAsserts` layout-checked). Audited construct by construct on 2026-12-10: what it rejects and what it accepts without modelling is listed in [UB-STANDARD.md](UB-STANDARD.md) §4 |
| `tcb/Libc.lean`, `tcb/Libc/*.lean` | **Libc TCB** | **2,503 LOC** (10 files; `-77.6%` vs 11.2k) | Thin C11 allocators (`Alloc`), hot byte primitives (`MemStr`), C11 atomics/builtins, and Linux x86-64 syscalls |
| `tcb/CoreLoader/` | Not trusted (in `tcb/` as single-IR loader) | kernel-checked | `core_tu` `.olean` constant builder & `exprToTU` inverse extractor; the executor's linker `linkTUArray` (archives searched on demand; per-unit record renaming & static-symbol disambiguation — see [PLAN.md](PLAN.md) §4 row E8) |
| `proof/Musl/All/*.lean`, `proof/Musl/Glibc/*.lean` | Not trusted | 0 TCB (**236** + **3** `.olean` TUs) | Compiled musl C (`stdio`, `vfprintf`/`vfscanf`, `stdlib`, `string`, `math`, `regex`, `glob`, `time`, `inet_*`, POSIX wrappers) running directly on `Semantics.step`; `Musl.Glibc` is the glibc ABI bridge linked only for glibc-header programs |
| `proof/Logic/Interface/`, `proof/Logic/Soundness/` | Not trusted | 0 TCB (Lean-checked base) | Shared abstract values, `@[c_vc]` pure-eval lemmas, `Heaplet` memory model, and `StepRel`/`LibcRel`/`LibcSound` refinement proofs consumed by the Iris logic |
| `proof/Logic/{Notation,Lang,Heap,WP,Adequacy,Contract,Libc,Auto}` | Not trusted | 0 TCB (Lean-checked; **17,125 LOC**, **2,346 decls**) | The Iris program logic. `Lang`: `Semantics.step` as an Iris language with `CState prog` (`Eval.StaticInitOk`, `Eval.ErrnoInitOk`). `Heap`: `Heaplet` camera, authoritative state interpretation, persistent `blkInfo` (`c99BlkSizeGe`, `c99BlockAligned`), `errnoPt`, permanent read-only `const` global frame (`roMemTable`), frame tokens, stack freeing. `WP`: multi-exit `wpA`, `goto`/`label`, scopes with address-taken locals (`WP/Scope`), struct fields (`WP/Field`), byte slices/globals/string literals/pointer arrays & chains/pointer comparisons (`WP/Mem`), persistent `fnHolds` direct/indirect/recursive calls (`WP/Call`), external calls & direct `Libc` rules (`WP/Ext`). `Adequacy` & `Contract`: `c_adequacy` → `contractSafety_of_proved` → `Spec.ContractSafety`. `Libc`: `Libc.call` external specs. `Auto`: MetaM symbolic executor on the Iris proof mode (6,051 LOC). Not yet: varargs, `exit`, bit-fields, threads |
| `proof/Curl/Code/All/`, `proof/Mbedtls/`, `proof/Zlib/`, `proof/Libpsl/` | Not trusted | 0 TCB (**369** checked-in `.olean` TUs: `curl` 236, `mbedTLS` 116, `zlib` 15, `libpsl` 2) | Complete translated `curl-core` static program and libraries shared directly by `Curl.IrisProof` and `diff-curl --module Curl.Code.All` |
| `proof/Curl/{Code,Math,IrisProof,Contract,NonVacuity}` | Not trusted | 0 TCB (**6,948 LOC** proofs, **2,496 decls**) | Public `c_contract` (`Code`), pure math models (`Math`), Iris proofs of 18 `Curl.Code.All.*` TUs + 4 `Musl.All` TUs / 146 functions (`IrisProof`), front-door `Curl.safety` (`Contract`, 66 LOC), and generic non-vacuity (`NonVacuity`) |
| `proof/Tests/`, `proof/Tool/`, `tools/src/` | Not trusted | test harness | `Tests.Run`, `Tests.IoOracle` + Linux syscall proxy, `cproof` (`check`, `status`, `diff`), differential runners, memory watchdog |

---

## 3. Verification & Differential Testing Gate

| Command | Coverage | Verified Result (2026-12-11) |
|---|---|---|
| `lake test` | Rust unit tests (`-D warnings`), `check-arch`, Litmus, 4 `.olean` fixtures, local `tests/*.c` (exit + `stdout` + UB), 3-tier TCB & axiom audit | **84/84** Rust, **80/80** Litmus, **4/4** `.olean` fixtures, **99/99** local C, `0` warnings / `0` sorry |
| `lake exe cproof status` | Verification dashboard: contract, proof count (22 TUs / 146 functions), 3-tier TCB LOC, and standard-axiom closure for `Curl.safety`, Iris logic (2,346 decls), and `Curl.IrisProof` (2,496 decls) | **OK** (`2,072 / 5,000` Kernel TCB, standard axioms only) |
| `lake test -- diff --only corpus` | JSON==`.olean` round-trip + Cerberus, PNVI, TCC, GCC C-Torture vs Clang (`-O0` ASan/UBSan & `-O2`) | **4/4** JSON==`.olean`; **1,447 / 1,617** agree (**28.86 s**, `0` mismatches, `0` missed UB, 161 extra UB, 9 OOF) |
| `oss-proof diff-curl --module Curl.Code.All --lib Mbedtls.All --lib Zlib.All --lib Libpsl.All` | curl-core, the proof object: curl's `runtests.pl` from the reference image, executed live on `Semantics.step` + `Libc.call` over **236** curl + **116** mbedTLS + **15** zlib + **2** libpsl `.olean` TUs and `Musl.All`; the native binary of the same image is the reference ([projects/curl/README.md](../projects/curl/README.md) §1) | **893** tests pass on the whole suite with 16 known gaps excluded (2026-12-10, locally and in 8 CI shards, host without stunnel); the 16 are listed by cause in [PLAN.md](PLAN.md) Phase 4 |
| `oss-proof diff-curl --module CurlFull.All --lib Musl.Glibc` | The `curl-full` configuration (upstream head, glibc headers, every protocol; audit tier) over `CurlFull.All` + the glibc bridge + `Musl.All` | 16-shard CI matrix |

The differential test runs the proof object (curl-core: musl headers, mbedTLS, threaded resolver) since 2026-12-10; what it does not pass yet is the work list of Phase 4 in [PLAN.md](PLAN.md) §5. What is trusted and which gaps are open is the soundness ledger, [PLAN.md](PLAN.md) §4.
