# Proof Framework Design (v2)

This document describes the strict shared-model projects and the Debian curl integration target. The whole-library zlib example documents its own semantics and source identity. [zlib example](../examples/zlib/README.md)

Status: **design with a working core**. §13 lists what is implemented and kernel-checked today
(`lean/framework/C99/Logic/`, no change to any trusted file); §12 lists the owner decisions still open; the
stop-point roadmap is `docs/ROADMAP.md`.
Numbers marked *measured* come from the tree and the sanitizer builds on 2026-11-25; numbers marked
*estimate* are planning assumptions that the spikes in §10 replace with measurements.

## 1. What "the entire proof" is, in numbers

| Quantity | Value | Source |
| :--- | :--- | :--- |
| C in the closure | ≈ 1.1M lines (OpenSSL ≈ 538k, krb5 ≈ 176k, curl ≈ 176k) | measured (line count of reachable dirs) |
| Out-of-line functions | ≈ 30,000 (libcrypto 14.3k, libssl 3.6k, libcurl 2.5k, libkrb5 1.6k, ngtcp2 1.2k, zstd 1.0k) | measured (`nm` on the built libraries) |
| Loops / `goto`s | ≈ 9,000 / ≈ 14,000 | measured (grep over library dirs, ± 20%) |
| x86-64 assembly | ≈ 190k instruction lines in 43 generated OpenSSL modules, plus zstd `huf_decompress_amd64.S` | measured (generated `.s`) |
| libc / OS symbols imported | ≈ 300, of which 36 are `pthread_*` | measured (undefined dynamic symbols) |
| Proven today | ≈ 180 lines of C + one 25-instruction routine, at ≈ 30 Lean lines per C line | measured |
| UB found by sanitizers | 161 sites, 61 patched, 100 open (99 OpenSSL function-pointer calls, 1 gnulib) | `build/sanitize/FINDINGS.md` |

No kernel-checked memory-safety proof of C at this scale exists; the largest foundational C proofs are
around 10⁴ lines. At today's ratio the proof would be ≈ 33M lines of Lean. The framework therefore has
one job: **turn the per-function proof into something a machine does and a kernel checks**, and make
the remaining human/agent input (specs and loop invariants) small, local and parallel. Everything
below serves that, and §10 says how we find out early whether it does.

## 2. Design principles

1. **The theorem always exists; only its hypothesis list shrinks.** Unproven functions are explicit
   hypotheses of the top theorem, never axioms or `sorry` (§3). Progress is a number.
2. **Safety only.** The goal is UB-freedom. Specs describe ownership and sizes, not what the code
   computes. Any value that cannot reach an address, an index, a size or a guard is left unconstrained
   (§5.3) — in C, in floats, in SIMD registers.
3. **One function, one proof unit, one command.** A unit is a spec, a few annotations and `by c_steps`.
   It depends on its callees' *specs*, never on their proofs (§4.1), so units build in parallel and a
   proof edit rebuilds one file.
4. **Search is untrusted, checking is the kernel.** All heuristics (frame inference, invariant guessing,
   spec drafting by agents) live outside the TCB and can be as aggressive as we like (§6).
5. **Dead code is proven dead, compositionally.** A function may be given the precondition `False`;
   its callers then owe a proof that the call is unreachable (§4.3).
6. **Nothing an agent writes needs human review for soundness**, except edits to `the audited ownership, composition and target modules` and the
   TCB files. CI enforces that boundary (§9.3).

## 3. The targets and the ratchet

Every project is a peer: there is one safety theorem per library, and the `curl` command-line tool is
one more target, not the root of a hierarchy. Projects live side by side under `lean/`
(`lean/projects/Zlib/`, `lean/projects/OpenSSL/`, `lean/projects/Curl/`, …).

```lean
/-- Library target: in every program that links the library, under every handler for
    which its imports meet their specs, every function of the library meets its spec —
    for any caller and any frame. -/
theorem zlib_safety (hL : Linked prog) (himports : LibcAlloc prog cfg ext)
    (hU : ∀ f S, Γ f = some S → f ∈ unproven → ∀ n, FnValid prog cfg ext n f S) :
    ∀ n, TableValid prog cfg ext Γ n

/-- Program target: a valid whole-program table makes the entry state safe. -/
theorem curl_cli_safety (hΓ : ∀ n, TableValid prog strictC17 ext Γ n)
    (hmain : Γ "main" = some S) … : Safe prog strictC17 ext s0
```

- A library theorem never mentions `curl`. It is stated for an arbitrary `prog` that links the
  library's translation units (`Linked`) and an arbitrary external-call handler under which the
  functions it imports meet their specs. Linking libraries is taking the union of their tables.
- `unproven : List String` names the functions of a library whose bodies are not verified yet. They
  enter as the hypothesis `hU` — never as axioms or `sorry` — so every theorem is kernel-checked from
  the first day, and progress is the length of these lists
  (`lake exe proof-examples status`, by project, function count and C lines).
- `curl_cli_safety` is derived: the union of all tables, plus adequacy at `main`. Its hypothesis list is
  the union of the libraries' lists and is empty exactly when every library theorem is unconditional.
- Termination and leak-freedom are separate later theorems over the same specs.

What remains trusted when the list is empty: the C99 and x86-64 semantics, the thread machine, the
libc/OS contracts (§8.2), the C compiler, assembler and linker (the `.o` byte-identity check covers
translation fidelity only), the CPU feature set assumed in `ValidCliEntry` (§8.4), and the closure
assumptions recorded next to the goal (dynamic loading, §8.5).

## 4. L2 — program logic

### 4.1 Step-indexed safety and one spec table

```lean
def SafeN (n : Nat) (s : RunState) : Prop := ∀ k ≤ n, ∀ s', StarN k s s' → ¬ s'.isUB
theorem safe_iff_forall_safeN : Safe prog cfg ext s ↔ ∀ n, SafeN n s

structure FnSpec where               -- pure data, no proof fields
  paramTys : List CTy
  retTy    : CTy
  ghost    : Type := Unit            -- logical variables shared by pre and post
  pre  : ghost → List Val → HProp
  post : ghost → List Val → Val → HProp
abbrev SpecTable := String → Option FnSpec            -- Γ

/-- Continuation-passing: any call site whose owned heaplet satisfies `pre` is safe for `n`
    steps if the caller's continuation is safe for every outcome satisfying `post`. The
    caller's frame `F` is quantified, so framing is free. -/
def FnValid (n : Nat) (f : String) (S : FnSpec) : Prop := …

theorem table_valid :
  (∀ f S, Γ f = some S →
     (∀ n, FnValid n f S) ∨                                  -- external or still assumed
     (∃ fn, prog.fns f = some fn ∧ ∀ n, TableValid Γ n → BodyValid n f fn S)) →
  ∀ n, TableValid Γ n
```

Every function is verified against Γ for all its callees, itself included; a call consumes a step, so
induction on `n` closes recursion, mutual recursion and cross-library callbacks (curl ↔ nghttp2 ↔ curl,
OpenSSL BIO → curl filters) with no extra work. No measure is needed anywhere: this is partial
correctness.

### 4.2 Ownership tokens

`HProp := Heaplet → Prop`; a heaplet maps bytes `(BlockId, offset)` to `(fraction, MemByte)` plus block
tokens; `∗` is disjoint union. The frame rule is proven once against `Step`, after which
`pre_mono` / `post_stack` / `post_drop`, `FramePreserved` and block-ordering lemmas vanish from
individual proofs.

| Token | Meaning |
| :--- | :--- |
| `PointsToRaw b lo hi q bytes` | fraction `q` of a byte range; `q = 1` allows writes |
| `PointsTo p q ty v` | typed cell |
| `Buf p n q` | `n` initialised bytes whose contents are not tracked (the default for data) |
| `Uninit p n` | `n` allocated bytes that may not be read yet |
| `Dealloc b size align` | the right to `free` a heap block |
| `StructAt p T fields`, `ArrayAt p T n elems` | generated per type by the translator, with fold/unfold lemmas proven by a deriving handler |
| `CStr p q`, `LList`, `DynBuf`, `RefCounted`, … | library predicates, opaque outside their module |
| `FnPtr v S` | pure: `v = .fnPtr sym` and `Γ sym` refines the callback spec `S` |

Byte granularity is required for the thread model (§7) and for unions and `memcpy`-style code.

### 4.3 Dead code: the `False` precondition

`FnSpec.unreachable` has `pre := fun _ => ⌜False⌝`; its `FnValid` is one line. Assigning it to a function
moves the obligation to every call site, which must derive `False` from its own path condition (usually
because the caller is itself unreachable, or a configuration invariant contradicts the branch). This is
sound by construction — an unjustified `False` spec makes a caller unprovable, it cannot make the top
theorem vacuous, because `main`'s spec is fixed in `lean/projects/Curl/Target.lean`. It is the mechanism for:

- thread-creation sites outside curl's resolver pool (OpenSSL thread pool, zstd `pool.c`, libldap);
- CPU-dispatch branches excluded by the assumed feature set (§8.4);
- code compiled in but never reached from the CLI.

Functions whose address is stored in a table need a real spec unless the *lookup* is proven never to
return them; how much of the OpenSSL provider tables can be cut this way is unknown (spike S0).

## 5. L4 — what a proof unit looks like

### 5.1 File layout (all under `lean/`)

```
framework/C99/, framework/X86_64/         shared by every project: semantics, DSL, logic, tactics
Spec/, Main.lean                          the trusted statement; the command-line tool
projects/<Project>/Code/<path>/<tu>.lean  translation and contracts for the upstream source
projects/<Project>/Code.lean              project imports and coverage index
projects/<Project>/Proofs/<tu>/           body proofs and linking lemmas
projects/<Project>/Safety.lean            imports Code and the available project proofs
```

For example, `import Zlib.Code.Zutil` exposes `Zlib.Code.Zutil.zcfree.contract`.
The ownership table derives its keys and contracts from these same typed entries.
The three hand-maintained C translations follow the same layout. Their inline client
contracts remain part of the declarations checked by the fidelity fixtures.
Each project root imports its own Safety module. Projects with pending body proofs
expose their Code inventory there. The shared framework only imports framework modules.

### 5.2 A unit

```lean
c_spec Curl_dyn_addn (s : Ptr) (mem : Ptr) (len : U64)
  requires DynBuf s cap n ∗ Buf mem len q
  ensures  fun rv => (⌜rv = 0⌝ ∗ DynBuf s cap' (n + len) ∨ ⌜rv ≠ 0⌝ ∗ DynBufFreed s) ∗ Buf mem len q

theorem Curl_dyn_addn_valid : FnValidAll Γ "Curl_dyn_addn" := by
  c_steps
    invariant[loop 0] ∃ i, ⌜i ≤ len⌝ ∗ …      -- only when the loop needs one
```

Annotations are kept in the proof file keyed by function and loop index, so re-translation after a
patch never clobbers them. `EmitC` never sees them.

### 5.3 Safety-only abstraction

- Buffers are `Buf p n` unless a byte read from them later forms an address, index, size or guard.
- Floating-point values are 64-bit patterns; comparisons and casts are exact, arithmetic results are
  nondeterministic (sound over-approximation).
- Cryptographic and compression state is "an initialised struct of this layout"; only lengths,
  counters and pointers inside it are tracked.

The consequence is that most specs are ownership signatures that can be drafted mechanically from the
C prototype and corrected by the proof attempt.

## 6. L3 — automation

`c_steps` is a symbolic executor written as a Lean meta-program. It walks the function body and
builds a proof term by applying rule lemmas — one per AST construct, each proven once against `Step`
(≈ 300 lemmas, *estimate*). The executor itself is not trusted: the kernel checks the term it builds.

- **Symbolic state**: local bindings, a list of heap atoms, a pure context.
- **Memory access**: find the atom covering the address (match on base, then offset entailment),
  emit the bounds condition as a pure goal.
- **Calls**: look up Γ, instantiate the spec's variables by unifying its precondition against the
  heap, frame the rest, add the postcondition. Indirect calls use `FnPtr`.
- **Control flow**: branches split; `goto` cleanup ladders and `switch` are handled by joining at
  labels (join state synthesised as the disjunction of incoming states, or supplied).
- **Loops**: use the supplied invariant; otherwise try the standard guesses (counter within bounds,
  heap unchanged; pointer walking a `Buf`; list traversal) before reporting.
- **Pure goals**: `vc_auto` = normalising simp set → `omega` → `grind`. `bv_decide` and
  `native_decide` stay banned, so masks and shifts are normalised to `Nat` bounds by a lemma library.
- **Failure output**: a residual goal tagged with C `file:line` and a kind
  (`bounds`, `overflow`, `null`, `frame`, `invariant`, `callee-pre`). It is fixed by an annotation or
  a spec change, never by manual stepping. A residual goal that is false is a bug report (§9.4).

Why a meta-level executor and not a reflective VC generator evaluated by the kernel: without
`native_decide`, evaluating a symbolic executor inside the kernel is the slow path we already measured
(`vc_unfold`, a ≈ 200-lemma `simp only`), and frame inference needs arithmetic the kernel cannot
search for. Reflection is kept for small closed computations (type layouts).

Target: ≥ 80% of functions close with a spec and no other annotation; ≤ 3 Lean lines per C line
overall (*estimates* — S2 measures both).

## 7. Threads

Unchanged from v1 in substance:

- **Machine** (`C99/Conc.lean`, TCB): one shared byte store; each thread has per-byte permissions
  `none | ro | rw`; local steps check them; `pthread_create/join`, mutex and condition-variable
  operations move permissions between threads and locks. `ConcSafe` = some permission-transfer
  strategy exists such that no schedule reaches UB. No UB in this machine implies data-race freedom.
- **Lifting theorem** (proven once): every thread body is `FnValid` and every lock has an invariant
  `HProp` ⇒ `ConcSafe`. A thread's permissions are a heaplet, so sequential proofs are reused as is.
- **Scope**: only curl's resolver pool (`thrdpool.c`, `thrdqueue.c`, `vdns/asyn-thrdd.c`,
  `curl_threads.c`) runs concurrently. Every other library runs on the main thread, which owns its
  memory outright; their mutex, once and atomic operations are uncontended and are verified as
  ordinary calls. The other three thread-creation sites get `False` preconditions (§4.3).
- Byte-level permissions are needed because a worker reads `multi->magic` and
  `multi->wakeup_internal` while the main thread writes other fields of the same struct.

## 8. L0 / L1 — semantics, translation, environment

### 8.1 C coverage, driven by a census

Run the translator over every TU of the compile database, bucket failures by construct, close buckets
in order of functions unblocked. Known gaps: `_Bool`, bitfields, unions, compound literals, `va_arg`,
statement expressions, `__int128`, `alloca`, `__atomic_*` builtins, `__thread`, SSE intrinsics (zstd).
Surface constructs are given meaning by a trusted elaboration into the existing core where possible,
which costs fewer TCB lines than new step rules. Translation fidelity stays what it is today: emit C
from the Lean AST and require the `.o` to be byte-identical to the upstream build.

### 8.2 libc and OS tier

≈ 300 imported symbols (17 modelled today). One contract per symbol in `lean/framework/C99/Libc/*.lean`, each
differential-tested against real glibc, each tagged MT-safe or "needs token X". This tier is trusted;
it is the largest audit surface and is budgeted separately (§12).

### 8.3 Assembly

- `asm2lean` translates the generated `.s`; `asm-equal` keeps byte identity (as for `OPENSSL_cleanse`).
- Instructions that only move data (SIMD, AES-NI, carry-less multiply) havoc their destination
  registers and check their memory operands. Only address-forming, flag-setting and control
  instructions get exact semantics. This keeps the x86-64 TCB small and is sound for safety.
- `asm_verify` is the same executor over machine state; an ABI bridge lemma turns a verified routine
  into a `FnSpec` in Γ.

### 8.4 CPU model

OpenSSL selects code by `cpuid` at run time. The machine model therefore contains an explicit CPU
description (`CpuModel`: the feature bits `cpuid` reports), and the x86-64 semantics reads it. **The
proofs treat it as a constant**: every theorem is stated for one fixed `CpuModel` value (proposal: the
x86-64-v3 level plus AES-NI, PCLMULQDQ and SHA extensions). Under that constant the dispatch branches
for other feature sets are dead and are discharged with `False` preconditions (§4.3), which removes a
large share of the 190k instruction lines (how large: Stop 2). Because the model is a parameter and
not an assumption buried in the semantics, the same development can later be re-instantiated for
another CPU by re-proving only the routines that CPU selects.

### 8.5 Closure: what is linked is imported

**Rule: every function the target can execute is verified from its source.** A library is never
represented by assumed specs because it happens to be outside the original list of pins. If the
target binary links it or can load it, its source is pinned, translated and given its own
`<library>_safety` theorem, as a peer of the others. The only code represented by a trusted model
instead of a proof is glibc (libc, libm, libpthread, libdl, libresolv and the loader) and the kernel
(§8.2) — decided by the owner: glibc is not imported, every other library is.

Consequences:

- `rtmpdump` is not linked at the pinned curl (RTMP support was removed) and leaves the manifest.
- The libraries the Debian binary links beyond the current pins — libunistring, cyrus-sasl (libsasl2)
  and its mechanism plugins, GnuTLS and what it pulls in (nettle, gmp, p11-kit, libtasn1, libffi),
  keyutils — become pinned projects. Stop 2 produces the exact list from the linked binary rather
  than from this paragraph.
- Modules loaded at run time are imported the same way (below).

**Dynamic loading.** Measured on 2026-11-25 with a debugger breakpoint on `dlopen`
(`scripts/dlopen-trace.sh`, local servers only):

| Binary | Scenario | `dlopen` calls |
| :--- | :--- | --: |
| curl built from the pins | `--version`; HTTPS handshake; `--negotiate` | 0 |
| curl built from the pins | HTTPS with an OpenSSL config that activates the `legacy` provider | 1 — `crypto/dso/dso_dlfcn.c:118` ← `DSO_load` ← `provider_init` ← configuration loading |
| distribution curl 8.18.0 | `--version` | 10 — libsasl2, from libldap's initialisation |
| distribution curl 8.18.0 | HTTPS handshake; `--negotiate` | 0 |

So the two `dlopen` call sites in the pinned sources (OpenSSL's DSO loader, krb5's plugin loader
`util/support/plugins.c:90`) are reachable from the tool, and whether they run is decided by
configuration files and by what is installed, not by the command line. Not exercised: krb5 plugin
loading with real credentials, and glibc's NSS loading inside `getaddrinfo`.

Design:

1. The libc model gains `dlopen`, `dlsym`, `dlclose` and `dlerror`, parameterised by a **module
   environment**: which paths can be loaded and which symbols each module exports. `dlopen` returns
   null or a handle to one of those modules; `dlsym` returns null or a function pointer to one of its
   exported symbols.
2. A module's entry points are ordinary entries of the spec table, called through the existing
   indirect-call rule, with the published contract of the interface they implement
   (`OSSL_provider_init`, the krb5 plugin vtables, the SASL mechanism interface).
3. By the rule above, the modules in the environment are verified from source: OpenSSL's own
   `legacy.so`, krb5's own plugins, the SASL mechanisms. A module whose source cannot be imported
   cannot be in the environment of an unconditional theorem.
4. `openssl_safety` and `krb5_safety` hold for any module environment whose modules meet their entry
   specs; `curl_cli_safety` is instantiated with the environment of verified modules, and with the
   empty environment as a corollary.
5. glibc's own NSS code (`files`, `dns`, which are the whole of Debian's default `hosts:` line) stays
   inside the `getaddrinfo` contract of the trusted libc tier. An NSS module from another project
   (nss-mdns, the systemd modules) is not glibc: it is a loadable module like any other and must be
   imported before it can appear in the module environment.

### 8.6 UB policy knobs

The proof will meet the same patterns as the sanitizers, everywhere instead of on executed paths
(a static scan of OpenSSL found 9,588 incompatible function-pointer casts). Each pattern is either
patched (`patches/<project>.patch`, `patches/<project>-strict.patch`) or made a named, recorded
exception in `PointerConfig` and `docs/SAFETY.md`. Candidates for an exception rather than a patch:
calls through function-pointer types that differ only in pointee types, and zstd's deliberate
out-of-object `virtualStart` arithmetic.

## 9. L5 — the proof factory

### 9.1 Work database

Generated, not maintained: one record per function with repository, TU, C lines, callees, call-graph
SCC, and a status derived from the Lean environment
(`untranslated → translated → specified → proven`, or `blocked(reason)`).
`python3 -IB scripts/agent-work.py next --project R` returns functions whose callees all have specs.

### 9.2 The unit loop (run by an agent, one function at a time)

1. Read the C source, the generated AST and the callees' specs.
2. Draft the spec (or take the mechanically drafted one).
3. Run `lake build Proofs.<repo>.<tu>.<fn>` (budget: under two minutes).
4. For each residual goal: add an annotation, strengthen the spec, or strengthen a callee's spec.
5. Stop after a fixed number of rounds; unresolved units go to a hard queue with their residual goals.

Order: bottom-up over the SCC condensation of the call graph, one library at a time. Specs for a
library's exported functions are frozen before its callers start, to limit re-proof churn.

### 9.3 Gates

- CI rejects any `sorry`, any axiom beyond the three allowed, and any edit to TCB files or
  `the audited ownership, composition and target modules` that is not explicitly approved by the owner.
- `make check-kernel` (`leanchecker --fresh`) runs on every merged unit and on the whole tree nightly.
- `status` output is recorded per commit; the unproven list may only shrink on `main`.

### 9.4 Bug loop

A residual goal that cannot hold is a finding. It is reproduced with the sanitizer harness where
possible, classified (real harm or strict), fixed in the matching patch file, the TU is re-translated,
and only the units of the changed functions and their callers are re-proven.

## 10. Spikes and the gate

| Spike | What it measures | Passes when |
| :--- | :--- | :--- |
| S0 reachability | static link with section GC; CPU-dispatch pruning; address-taken tables | counts of functions and asm instructions that actually need proofs |
| S1 logic core | `SafeN`, Γ, `table_valid`, frame rule, adequacy to `Safe` | proved, 0 axioms — **done**, §13 |
| S2 pilot | `c_steps` on zlib `inflate_table` + `inflate_fast`, curl `dynbuf.c` + `llist.c` | ≤ 3 Lean lines per C line, no manual stepping |
| S3 threads | `C99/Conc.lean`, lifting theorem, curl `thrdqueue.c` + `thrdpool.c` | pool proved `ConcSafe`, or a concrete race exhibited |
| S4 census | translator over every TU; link into one `Prog` | translation %, `.o` identity %, elaboration time and memory |
| S5 libc | contract table for the ≈ 300 symbols | size of the tier known |
| S6 slice | one real function through Γ into a `*_safety` theorem and `Safe` | kernel-checked by `leanchecker --fresh` — **done**, §13 |
| S7 sample | 300 functions drawn at random across all repositories, plus 10 asm routines, run through the unit loop | automatic rate, lines ratio and cost per function, with spread |

**Gate.** Mass production starts only after S2, S6 and S7. S7 is what turns "can this finish" into a
number: total cost ≈ (functions from S0) × (cost per function from S7). If S7 shows fewer than about
half the sampled functions closing without hand work, the method is revisited before any fan-out.

## 11. Roadmap

The stop-point roadmap — what each stop delivers, how to tell it is reached, and what you hold if you
stop there — is `docs/ROADMAP.md`. No duration is given for the later stops: any figure stated before
the sampling spike (S7) would be invented.

## 12. Decisions needed from the owner

1. **TCB budgets.** *Core C99 raised to 3,000 LOC by the owner on 2026-11-26* (it stood at ≈ 2.2k of
   2,300), to make room for what the translation sweep found missing from the semantics: compound
   literals, aggregate initialisers of locals, floating point, inline assembly. The remaining budgets
   are still open; the original note follows. Core C99 could not absorb the constructs in §8.1, the
   per-byte permissions and floats. Proposed (*estimates*, to be confirmed by S4): core C99 ≤ 4,000;
   `C99/Conc` ≤ 300; x86-64 ≤ 2,500; libc tier budgeted per contract (≤ 20 LOC average, ≈ 6,000 total);
   `the audited ownership, composition and target modules` stays ≤ 600.
2. **Headline goal.** UB-freedom first (§3); termination and leak-freedom as later theorems.
3. **Closure and environment — decided.** Everything linked or loadable is imported as source and
   verified as a peer library (§8.5); the CPU is an explicit model that the proofs instantiate with
   one constant (§8.4); dynamic loading goes through a module environment (§8.5). The trusted boundary is glibc and the kernel; every other library is imported.
   Still to confirm: the exact constant for the CPU.
4. **Replace `Component` / `StackInv` / `WPTerm` on the safety path** with Γ and ownership tokens (§4).
   The ≈ 180 proven lines are re-proven rather than adapted (`zutil.c` already is, §13). This includes
   splitting `Curl.Target.Goal.curl_cli_safety` (safety / termination / leak-freedom), which edits
   `lean/projects/Curl/Target.lean` and is therefore the owner's call.
5. **UB exceptions versus patches** for function-pointer type mismatches and zstd `virtualStart` (§8.6).

## 13. What is implemented and kernel-checked (2026-11-26)

All of it is ordinary proof code under `lean/framework/C99/Logic/`.
Axioms used: `propext`, `Classical.choice`, `Quot.sound` only.

| Piece | Where | Statement |
| :--- | :--- | :--- |
| Step-indexed safety, adequacy | `SafeN.lean` | `Safe s ↔ ∀ n, SafeN n s`; every step rule holds at any index |
| Ownership heaplets, frame | `Heap.lean` | `St m atoms F`: owned atoms plus an arbitrary disjoint frame |
| Spec table | `Spec.lean` | `table_valid` (no call-graph order, no measure), its list form `table_valid_ofList` (one `Entry` per function), `entry_safe` (to the trusted `Safe`) |
| Persistent data | `Spec.lean`, `Heap.lean` | a sub-frame `G` every function may read (read-only globals): nobody owns it, so nothing has to be threaded through specs |
| Scalar slots, rules | `Scalar.lean`, `Slot.lean`, `Rules.lean` | read / write / declare / scope exit / `return` / `break` / `if` / `?:` / `&&` / `\|\|` / `while` and `for` with an invariant / call / parameter passing / array element in the frame, each stated on `St` |
| Read-only buffers | `Spec.lean`, `Bytes.lean` | `FnSpec.ro`: a condition on the caller's frame. A buffer a function only reads is never owned by it, may alias other arguments, and comes back to the caller with everything the caller knew. Rules for pointers into byte buffers: `+`, `-`, comparison, `*p`, `p[i]`, `++`, `+=` |
| Owned arrays | `Arr.lean` | `arr tags kd b el len vals`: an owned array of scalars with the content of each element (`none` = uninitialised). Writing one element changes that element only (`St.arr_write`, by locality of scalar reads); local declaration, `a[i]` read / write, scope exit |
| Struct objects | `Struct.lean` | `sobj tags kd b L vals`: an owned object whose layout `L` is data (size, alignment, scalar cells with offsets) and whose member `f` holds `vals f`; `FObj`: the same object read-only in the frame. Rules for `p->f`, `s.f`, `e.f.g`, `&p->f`, `*q`, `=` and `op=` on a member, a local struct. `HasLayout` / `HasSize` tie a layout to the C type and are computed from the tag environment for structs whose (leading) members are scalars; enumeration types are scalars |
| `_Bool`, bit-fields | `Scalar.lean`, `BitField.lean` | `_Bool` is a scalar kind (one byte holding 0 or 1, stored converted). A bit-field is a view of the byte it lives in, which is an ordinary `unsigned char` cell of the object, so bit-fields sharing a byte share a cell: `ObjIn.readPlace_bf`, `SafeN.bf_assign`; bit-fields inside one byte |
| Layouts by computation | `Layout.lean` | `szalC` / `membersC`: sizes, alignments and member tables by structural recursion, for scalars, `_Bool`, arrays, struct members, anonymous structs and bit-fields; `hasLayout_of_tags`, `hasSize_of_tags` |
| Lending | `Flow.lean`, `Struct.lean` | `SafeN.call_lend` / `c_call_lend`: an owned object is lent read-only to a callee (`FObj.of_owned`) and is back unchanged after the call |
| Strings | `CStr.lean`, `Bytes.lean`, `Lend.lean` | `CStr`: a NUL-terminated string in the caller's frame, readable through a pointer to any one-byte integer type; `strlen` proven against the libc model. `SafeN.call_lend_arr` / `c_call_lend_arr`: an owned array is lent to a reader as a string |
| Loops and joins, second round | `Flow.lean` | `loop_head_var_inv` (`for (; n; n--)`), `stmt_inv` (invariant of a `for (;;)` body), `join_from_via` / `c_join_via` (the heap at the join has another shape than the current one), nested joins |
| Integer arithmetic | `Arith.lean` | `arith_i32` (`+ - *` on operands promoted to `int`, range side conditions by `c_range`), `udivmod_u32` (`/` and `%` with a non-zero divisor) |
| Enumeration constants | `Rules.lean`, `Layout.lean` | `SafeN.enum_const`; values computed in the kernel from the translation unit (`enumConst?_eq_C`) |
| Array element writes with side effects | `Arr.lean` | `a[i++] = v`: the element must not have been modified earlier in the same expression |
| Control flow, calls | `Flow.lean` | `continue`; `switch` on a symbolic value; `SafeN.join` (verify the code after an `if` once); calls that hand over several atoms and pass symbolic pointers |
| Arithmetic side conditions | `Arith.lean` | `c_norm` turns the semantics' bit-vector conditions into `Int` facts for `omega`; `c_arith` decides them; shifts; bounds of `x & mask` |
| libc ownership specs | `LibcSpecs.lean` | `malloc`, `calloc`, `free` valid against the trusted model |
| Symbolic executor | `Tactic.lean` | `c_steps`, `c_call`, `c_open`, `c_loop`, `c_continue`, `c_join`: untrusted, ≈ 380 lines. `c_step_ext` is its extension point: a later file adds rules with `macro_rules`, gated by a syntactic test of the top frame (`c_top_frame`) |
| Integer operators with side conditions | `IntOps.lean` | `-a` in `int` (`neg_i32`), `+ - *` in `long` (`arith_i64`), `<<` in `long` and `<<` / `>>` on `unsigned` / `unsigned long` by a symbolic count (`shl_i64`, `shl_u32/u64`, `shr_u32/u64`) |
| Owned byte buffers | `Buf.lean` | `buf kd b sz`: an owned block whose content is not tracked. A pointer into it may be the value of a struct member (`state->window + state->wnext`: `obuf_add`, `obuf_sub`); `bptr_sub` for the frame. `memcpySpec` (owned or frame source) is **proven against the libc model** (`memcpy_valid`); `orNull` for optional arguments |
| Pointers into the object itself | `ObjPtr.lean` | `sobj_ptr_diff`: `state->next - state->codes`, a pointer kept in one member into an array member of the same object |
| Allocation, literals, `memset` | `Alloc.lean`, `Lit.lean` | `mallocASpec`: a block with its size and alignment, proven against the model; `mblock.sobj` turns it into a struct object. `memsetSpec` proven against the model. A string literal that is read is kept (`str_lit_own`, `robytes_index`) and forgotten (`St.forget_at`). `sizeof` of a struct (`size_of_ty`) |
| Progress | `lake exe proof-examples status` | per translated unit: functions / specified / verified / assumed |

Three programs are verified with it.

**`lookup_string_in_fixed_set.c` (upstream libpsl, byte-identical translation)** —
`Libpsl.LookupSafety.lookup_safety`, a library theorem for any linking program. **All ten functions;
the `unproven` list is empty.** The file is a DAFSA walk over two read-only buffers with pointers to
pointers, a `switch`, shifts, and a loop nested in a loop with `continue` and early `return`s.

| | Previous proofs (`LookupProof`, `LookupDriverProof`) | New (`LookupSafety`) |
| :--- | --: | --: |
| Proof lines for the ten function bodies | 5,046 (whole files) | 430 |
| `LookupStringInFixedSet` (nested loops, six callees) | 3,122 | 175 |
| `GetNextOffset` (`switch`, shifts, pointer updates) | (in the 1,924-line file) | 20, plus a 9-line tail shared by the three `switch` paths |
| Lean lines per C line (135 C lines), bodies only | ≈ 37 | 3.2 |
| Whole file, specs and linking included | 5,046 | 816 |

Its specs assume nothing about aliasing between the graph and the key, and nothing about what else
the caller owns. What the theorem assumes, explicitly: `Linked` and `Globals` (the sixteen-byte
table `multibyte_length_table` is in the persistent frame).

**`zutil.c` (upstream zlib, byte-identical translation)** — `Zlib.ZutilSafety.zutil_safety`, a library
theorem for any linking program. **All five functions; the `unproven` list is empty.**

| | Previous proof (`Zlib.ZutilProof`) | New (`Zlib.ZutilSafety`) |
| :--- | --: | --: |
| Proof lines for the five function bodies | 996 (+ 336 shared helpers) | 103 |
| `zlibCompileFlags` (4 `switch`es, compound assignments) | ≈ 190 | 9, fully automatic |
| `zError` (global table, `\|\|`, `?:`, signed subtraction, bounds) | 334 | 35 |
| Lean lines per C line (47 C lines), bodies only | ≈ 21 | 2.2 |
| Whole file, specs and linking included | 1,354 | 273 |
| Linking facts assumed about tags, bodies, prototypes | per theorem | none for the unit alone (computed) |

What the library theorem still assumes, explicitly: `Linked` (the program contains these function
bodies and prototypes), `Globals` (initialisation placed `z_errmsg`, ten readable pointers, in the
persistent frame) and `LibcAlloc` (the allocator meets its specs — proven for the trusted model).
Deriving `Globals` from `initProg` is part of Stop 1.

**Sixteen functions of `inflate.c` (upstream zlib, generated translation `Zlib.Code.Inflate`)** —
`Zlib.InflateSafety.inflate_safety`, contracts and table in `Zlib.Code.Inflate`, one body proof per
file (a body proof keeps about a gigabyte alive until its file ends).

| Function | C lines | Proof lines | What it exercises |
| :--- | --: | --: | :--- |
| `inflateStateCheck` | 10 | 53 | reads members of two objects through pointers that may be null; owns nothing (`ro`) |
| `inflateResetKeep` | 24 | 36 | lends both objects to the check, then writes members of both: chained assignments, `state->codes` |
| `inflateReset` | 17 | 60 (+ 14 shared) | frees the window through `strm->zfree`, tail-calls `inflateResetKeep` with both objects |
| `inflateEnd` | 12 | 58 | frees the window and the state object through `strm->zfree` |
| `inflateReset2` | 36 | 95 | negation of an `int`; two joins, then three tail calls of `inflateReset` |
| `inflatePrime` | 18 | 55 | `1L << bits`, `(unsigned long)value << state->bits`: safe under `StateInv` (`bits ≤ 32`) only |
| `inflateSyncPoint`, `inflateUndermine`, `inflateValidate`, `inflateGetHeader` | 7–15 | 20–25 | members of two or three objects, `\|=`, `&= ~4`, an enumeration constant |
| `inflateMark` | 10 | 35 | `(long)((unsigned long)(long)back << 16) + …`: the sum is in `long` and cannot overflow |
| `inflateCodesUsed` | 6 | 20 | `state->next - state->codes`: a pointer into an array member of the object itself |
| `inflateGetDictionary` | 19 | 70 | two `memcpy` from the sliding window, an owned heap block behind `state->window`; optional outputs |
| `inflateInit2_` | 40 | 110 | a string literal that is read, `sizeof` of two structs, allocation through `strm->zalloc`, `memset`, the fresh block becomes the state object; four cases run under `c_quiet` |
| `inflateInit_` | 4 | 40 | a tail call that passes on a string of the caller's frame |
| `syncsearch` | 19 | 30 | a loop over a buffer of the frame; reads and writes `state->have` through a pointer to the member |

`StateInv` is the invariant the functions keep: `bits ≤ 32` and `next` points into `codes`. The
reset family establishes it when it returns `Z_OK`, so a stream fresh from `inflateInit_` satisfies
it. Assumed: `zcfree` and `zcalloc` (the `unproven` list; verified against the table of `zutil.c`),
and that the stream's allocator and deallocator are those two. `memcpy` and `memset` are not
assumed: `inflate_safety_model` closes them with the libc model. Not verified yet: `updatewindow`,
`inflateSetDictionary`, `inflateSync`, `inflateCopy`, and `inflate` itself.

**Thirty-two of the 52 functions of `psl.c` (upstream libpsl with `patches/libpsl.patch` and
`patches/libpsl-strict.patch`, generated translation `Libpsl.Code.src.Psl`)** —
`Libpsl.PslSafety.psl_safety`, proofs under `Libpsl.Proofs.Psl`, one group of functions
per file to stay under 4.5 GB per Lean process.

| Function | C lines | Proof lines | Note |
| :--- | --: | --: | :--- |
| `psl_unregistrable_domain`, `psl_registrable_domain` | 33, 21 | 105, 128 | patched (label scan below the start of `domain`) |
| `isspace_ascii`, `str_is_ascii`, `mem_is_ascii`, `hexval`, `encode_digit` | 4–7 | 12–32 | |
| `is_ip4` | 25 | 128 | |
| `is_ip6` | 39 | 143 | the first proof needed "the string is shorter than `INT_MAX`": the group counter could overflow. Reproduced through the public API and fixed in `patches/libpsl.patch`; the proof now holds for every string, with the invariant `0 ≤ i ≤ 7` |
| `isip` | 11 | ≈ 110 | copies into a local buffer and lends it to `is_ip4` / `is_ip6` |
| `adapt` | 9 | ≈ 40 | uses the constants of an unnamed enumeration, which the semantics did not give a value until this round |
| `utf8_to_utf32` | 38 | ≈ 106 | `out[n++] = …`; needs `c_quiet` (no info trees) to stay under the memory cap |
| `is_public_suffix` | 29 | 198 | `&punycode` handed to `psl_idna_toASCII`; the heap string it gets back is lent to `strlen` and `lookup_suffix`, then freed |
| `psl_is_public_suffix`, `psl_is_public_suffix2`, `psl_idna_open`, `psl_idna_close` | 3–5 | 10–38 | |
| `psl_strdup`, `psl_idna_toASCII` | 6, 11 | 61, 60 | a `malloc`ed block becomes an owned `char` array; a local array lent as a string |
| `punycode_encode` | 67 | 265 (+ 150 of invariants and lemmas) | five loops, three levels deep, 19 atoms (reordered with `c_perm`); writes through `output`, a pointer into the middle of an owned array; verified for `input_length < 2^31` |
| `domain_to_punycode` | 35 | ≈ 380 with its local tactics | `out + outlen`, a string literal lent to `memcpy`, a local array lent to `punycode_encode`; the spec asks that `outsize + strlen(domain) + 5` does not wrap |
| `psl_builtin`, `psl_suffix_count`, `psl_suffix_exception_count`, `psl_suffix_wildcard_count`, `psl_builtin_file_time`, `psl_builtin_sha1sum`, `psl_builtin_filename`, `psl_dist_filename`, `psl_get_version`, `psl_free_string` | 3–9 | 5–33 | globals of the persistent frame (`Globals`); what is read of a context is `CtxReads` |
| `psl_is_cookie_domain_acceptable` | 25 | 125 | `p = hostname + hostname_length - cookie_domain_length`, `p[-1]` |

`unproven`: `lookup_suffix` (it needs member access on the two `typedef`ed anonymous structs,
a call through the function-pointer member `v->cmp` with `&elem`, signed division, and a
concrete context invariant for the rule vector). Hypotheses of `psl_safety` besides `Linked`:
`Globals`, `CtxReads`. Assumed specs: `strlen`, `free`, `malloc` (the three proven against the
libc model), `strchr`, `strcpy`, `strcmp` (not in the libc model yet), `memcpy`, `memchr` (the
model has the transitions; the specs are not yet proven against it). Not verified and not in the
table: the vector functions and `suffix_*` (ownership of a growing array of heap objects,
`qsort`, `realloc`), `psl_free`, the loaders (`FILE` I/O), `psl_str_to_utf8lower`,
`psl_builtin_outdated` (`stat`), and `psl_check_version_number` (it shifts a possibly negative
`int` right, which C17 makes implementation-defined and the semantics rejects). Wall-clock for a
proof once the rules exist: 2–15 minutes per function, 40 for `punycode_encode` (one check of it
takes four minutes).

New in the logic for this file, each with a function in `C99.Logic.SelfTest2`: `Global.lean`
(`FVal`, a scalar of the frame; reading it; the place of a global), `ArrOff.lean` (pointers into
owned byte arrays, `arr_farr` to lend an initialised prefix, string-literal blocks kept with
their contents: `litStr`, `SafeN.str_lit_own_litStr`, `c_str_lit`; `SafeN.index_frame_mods`),
`Perm.lean` (`c_perm`: reorder the symbolic heap by a list of positions), `Calls.lean`
(`c_call0`), `HeapArr.lean` (heap block ↔ array), `malloc_valid_at` in `LibcSpecs.lean`.
Shared with the rules for `inflate.c`: `St.forget_at` (`Lit.lean`) and pointer minus integer
(`SafeN.bptr_sub` in `Buf.lean`, applied by the executor through `c_step_ext`).

**Self-test (written for the purpose, not upstream)** — `C99.Logic.SelfTest`: mutual recursion,
direct recursion, a call through a function-pointer parameter, and a pointer to a caller's local
passed down two calls and written through, and a `while` loop. `run_safe` is a closed statement
about the trusted `Safe` for every input and every initial memory. 31 C lines, ≈ 135 proof lines
(4.4 : 1) — call-heavy code is
where the executor still needs the most hand-written glue.

Loops are exercised by the self-test function `count_down` (`c_loop` with an invariant, no
termination measure); `SafeN.whileCond_of_forCond` transports safety across the semantics' two
loop-entry forms, reusing the simulation already proven in `C99.Proof.WP`. Owned arrays are
exercised by `fill`: a `for` loop writes a local `unsigned short[8]`, the invariant says which
elements are initialised, and the final read at `n & 7` is in bounds by the mask.

What this does **not** show yet: pointers into owned arrays, struct fields,
mutable globals, `goto`, byte-granular
ownership, threads, assembly, and the ≤ 3 : 1 target on code with real data structures. Those are
stops 1–3 of the roadmap. Technical findings that shape them:

- `sizeofTy` and `enumConst?` are defined by well-founded recursion and do not reduce in the kernel;
  scalar sizes are handled by a lemma, struct layouts will need generated layout facts.
- `stepDet` scrutinises the value on top of the expression stack before the frame below it, so `rfl`
  gets stuck on symbolic values; every such step needs a value-independent rule (a handful exist).
- Integers bound by a spec must be typed `BitVec 32`, not `BitVec IntKind.i32.bits`: the two are
  definitionally equal but `simp` does not see through the second, and normalisation silently stalls.
