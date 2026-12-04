# Open issues

Known defects of this repository, and the order in which they are resolved. An entry stays here
until the change that resolves it is on `main`; then the entry is deleted. Each entry names the
evidence, so that it can be re-checked before work starts.

Entries marked *(read)* come from reading the code and were not reproduced by running anything.

## 1. Gates and CI

| ID | Issue | Evidence |
| --- | --- | --- |
| G1 | `main` has no branch protection and receives direct pushes while checks are failing or cancelled; a commit of `main` rarely gets a verdict. | `gh api repos/:owner/:repo/branches/main/protection` answers "Branch not protected"; `gh run list --branch main --workflow CI` |
| G3 | con-leche gives no verdict on Rtmpdump's theorem: `make check-external P=Rtmpdump` does not end. It reads the 12,568 declarations that `Rtmpdump.Proof.safety` depends on in 5 seconds and starts checking them on 4 workers; from 5 minutes on, no check finishes, for as long as the run is left alone (5.5 hours). The Lean kernel replays what the theorem depends on in 4 minutes (`make check P=Rtmpdump`), and con-leche accepts Zlib's 64,268 in 18. Checks that do not end belong to the proofs of `RTMP_HashSWF`, `RTMP_ParsePlaypath` and `RTMP_ParseURL` (`Proof/ParsePlaypath.lean`, `Proof/ParseURL.lean`, `Proof/ParseurlSpecs.lean` and their part of `Proof.lean`): con-leche accepts the tree at `d68d5c41^` (7,506 declarations, checked in 6 seconds) and does not end on `d68d5c41`, which adds them. Which declarations they are, and whether con-leche is slow on them or does not terminate, is not established. | CI job `external (Rtmpdump)`, step "Independent checker": it fails at its 120-minute limit. `PROGRESS=1 make check-external P=Rtmpdump` prints every check that finishes and the oldest one still running |
| G5 | Every project counts as proved. `PROVED` in the `Makefile` is "has `Proof.lean`", and every `Tool.lean` sets `proofRoot`, `goal` and `proof`, so the audit's "nothing is proved" result and the `PARTIAL` / `check-partial` path are never used. A project whose goal covers one function (Curl, OpenSSL) passes `check-tcb` with no "partial" label. | `Makefile` (`PROVED`, `PARTIAL`); `checkTcb` in `lean/framework/C99/Tool.lean` |
| G6 | `check-tcb` checks that the theorem's type is the goal the project names; nothing ties that goal to `allContracts`. Zstd names `Goal.commonQueries` (4 contracts) while `Goal.safety` (8) is stated and unproved. | `lean/projects/Zstd/Tool.lean`, `lean/projects/Zstd/Safety.lean` |
| G7 | The size budgets do not count everything a statement depends on. `C99/ContractSafety.lean` (defines `StatelessSafety`) is in no trusted list; Libidn2, OpenLDAP and OpenSSL use it without counting it, and `Libunistring/Contracted.lean` is not counted either. Libpsl's statement budget (1,150) includes 674 lines of libc assumptions under `Libpsl/External/`. | `modelFiles`, `vocabularyFiles` in `lean/framework/C99/Tool.lean`; `statementFiles` in each `Tool.lean` |
| G8 | Fourteen framework modules are built and checked by no gate: `SepLogic/PCM/AutoInfer.lean` (the generator of `Proof/Inferred/`), twelve `SepLogic/PCM/*Tests.lean` files and `SepLogic/SpecAuditTests.lean`. No tool regenerates `Proof/Inferred/`. With `CHECK_FRESH_MODE=cone` the theorems of `Proof/Inferred/` are outside the replayed cone. | import graph of `lean/`; `Makefile` (`framework`, `CHECK_FRESH_MODE`) |

## 2. Statements weaker than their description

| ID | Issue | Evidence |
| --- | --- | --- |
| S1 | `TerminatesSafely` is `Safe ∧ ∃ a returning run`. With nondeterministic `read`, `malloc` and undefined reads it does not say that every run returns. | `lean/framework/C99/Semantics.lean` (`TerminatesSafely`) |
| S2 | libpsl's API goal has no termination clause and no leak clause: `ApiCallSafeAt` gives `Safe`, the postcondition and the frame. | `lean/projects/Libpsl/SequentialSafety.lean` |
| S3 | libpsl's goals assume `Libpsl.External.RuntimeContracts` for the external handler; no theorem shows that some handler satisfies it. *(read)* | `lean/projects/Libpsl/SequentialSafety.lean`, `ConcurrentSafety.lean`, `External/` |
| S4 | The frame is per allocation: `writes` and `FramePreserved` range over block identifiers. A write outside a contract's byte range but inside the same allocation violates neither `Safe` nor the frame. | `lean/framework/C99/Spec.lean` |
| S5 | zlib's public contracts are narrow in ways `docs/SAFETY.md` §5 forbids: stream buffers must lie in another allocation than the `z_stream` (`DisjointFrom … PtrBlock strm`), `StreamCallGuard` excludes calls whose modified blocks hold another registered stream, `RawDeflateInitial` names `wrap` and `status == 42`, and custom allocators are excluded. | `lean/projects/Zlib/Contract.lean`, `lean/projects/Zlib/Safety.lean` |
| S6 | `Goal.libz_safety` and Example's goal have no conjunct that initialisation succeeds, so the statement does not rule out being vacuous. *(read)* | `lean/projects/Zlib/Safety.lean` |
| S7 | zlib's `NoHeapLeak` speaks of newly allocated blocks only; a block owned before the call may leave `owned'` while still live. | `lean/projects/Zlib/Safety.lean`, `lean/framework/C99/Spec.lean` |
| S8 | Rtmpdump proves `RTMP_ParseURL` over `parseurlTU` alone, with the library's own `RTMP_Log` replaced by an assumed contract. | `lean/projects/Rtmpdump/Safety.lean`, `External/Strings.lean` |
| S9 | The 4,556 theorems of `Proof/Inferred/` are not conjuncts of any goal and are not lifted to `C99.Sem.Safe`; they hold for an arbitrary `prog` under layout and lookup hypotheses, assume every dereferenced pointer valid and unaliased, and 104 assume the arithmetic or index condition itself. Bodies with a loop, `goto` or call were not attempted. | headers of the `Proof/Inferred/` files; `PCMBodyValid.to_fnValid` in `lean/framework/SepLogic/PCM/AutoPCM.lean` is not applied to them |

## 3. The trusted model

Each is a place where the model defines what C17 leaves undefined, or where the printed C and the
model can differ without `make binary-equal` noticing. Where a change is already proposed its
pull request is named.

| ID | Issue | Evidence | Proposed in |
| --- | --- | --- | --- |
| M1 | A literal with a symbol is printed as the symbol and evaluated as the Lean value. zlib's `abi.h.lean` gives macOS values (`EAGAIN := 35`, `O_CREAT := 0x0200`) for a Linux binary (11, `0x40`). The same holds for a literal's `IntKind`, a typedef's underlying type and raw preprocessor text. | `emitIntLit` in `C99/EmitC.lean`; `.lit` in `C99/Semantics.lean`; `lean/projects/Zlib/Code/abi.h.lean` | #22 |
| M2 | A call through a function pointer of an incompatible type is defined: `Step.call_internal` ignores the pointer's type. | `C99/Semantics.lean` | #32, #42 |
| M3 | Unsequenced accesses: only writes are recorded, so `i + i++` is accepted; evaluation order is fixed where C leaves it unspecified. | `C99/Semantics.lean` (`ModSet`) | #34, #46 |
| M4 | `INT_MIN % -1` evaluates to 0. | `.mod` in `C99/Semantics.lean` | #25 |
| M5 | Pre-increment and pre-decrement of a type narrower than `int` yield the unconverted value (`++c` on `unsigned char` 255 yields 256). *(read)* | `.incDecF` in `C99/Semantics.lean` | none |
| M6 | Pointer arithmetic and `&p->f` are checked against the allocation, not the subobject or array member. | `evalPtrAdd` in `C99/Semantics.lean` | #33, #40 |
| M7 | `==` and `!=` on pointers do not require the pointers to be live. *(read)* | `C99/Semantics.lean` | none |
| M8 | Floating types are modelled as integers; integer-to-float conversion truncates bits. | `castVal` in `C99/Semantics.lean` | #39 |
| M9 | The `printf` model finds only the literal `%n`, not `%ln`, `%hhn` or `%1$n`. | `hasPctN` in `Machine/Libc.lean` | #21 |
| M10 | Functions and static objects of several translation units are looked up by name alone. | `fns`, static globals in `C99/Semantics.lean` | #43 |
| M11 | Aggregate initialisers are not checked against the member's bounds; nested unary minus prints as `--x`. | `C99/Semantics.lean`, `C99/EmitC.lean` | #33, #19 |
| M12 | Not modelled, and not listed in `docs/SAFETY.md`: stack depth, writes to `const` locals through a cast, alignment of struct copies, `write` returning 0. *(read)* | `C99/Semantics.lean`, `Machine/Libc.lean` | none |
| M13 | The model budget is 2,914 of 3,000 lines; the changes above do not fit without raising it or sharing code. | `maxModelLoc` in `C99/Tool.lean` | #36, #44, #45 |
| M14 | A zero-length `memcpy`, `memmove`, `memset` or `memcmp` with a null pointer is undefined in the model, while `docs/SAFETY.md` §4 leaves such calls unpatched and `OptReadable` / `OptWritable` admit `NULL` with length 0: the only rules for these functions take pointers into live blocks. *(read)* | `memcpy_ok`, `memmove_ok`, `memset_ok`, `memcmp_ok` and `ExtStep` in `Machine/Libc.lean` | none (#24 documents it) |

## 4. Upstream patches

| ID | Issue | Evidence |
| --- | --- | --- |
| P1 | `docs/PATCHES.md` lists and classifies the 93 patch items of twelve libraries (libpsl, nghttp3, zlib, brotli, zstd, curl, libidn2, libunistring, libssh2, nghttp2, ngtcp2, rtmpdump) against `docs/SAFETY.md` §4. The 133 items of krb5 (44), openldap (41) and openssl (48) have no row: their only justification is the commit message inside the patch. Every class in the register is by reading. | `docs/PATCHES.md` ("Not yet classified"); `grep -c '^Subject: \[PATCH' patches/*.patch` |
| P2 | Two items appear to make the code less safe. libssh2 16/25 clears `SSH2_STATE_NEWKEYS` before the old cipher contexts are destroyed, so a failure during re-keying leaves the transport in unencrypted mode. openssl 47/48 adds an early return on pointer equality to the `set0` setters, which may drop the reference a caller passed. *(read; the second not confirmed)* | `patches/libssh2.patch`, `patches/openssl.patch` |
| P3 | 67 of the 226 items say that a sanitizer (ASan, UBSan or LSan) confirmed the defect; the repository holds no reproducer for any. Fifteen of the 67 are in the twelve classified libraries, and the register classes eight of those fifteen `misuse` (nghttp2 1/4 and 2/4, nghttp3 2/2, curl 4/9 and 9/9, ngtcp2 01/14, 02/14 and 04/14) and one `model-only` (ngtcp2 03/14): a sanitizer report shows that a fault occurs, not that a permitted input reaches it. | `grep -c "onfirmed" patches/*.patch` (111 lines in seven patches; 67 items when the patches are split at their `From <commit>` lines); `docs/PATCHES.md` ("Totals") |
| P4 | No item records a report to its upstream. The register classes 42 items of the twelve classified libraries as defects; upstream's default branch holds an equivalent change for curl 1/9 (upstream commit `3b53dd8762`) and for one of the two parts of libssh2 13/25 (`e46fa4bef56a`), and is unchanged for the other 40. Two of them are memory access faults that a peer's bytes reach with nothing else required of the application: libssh2 21/25 and rtmpdump 5/7. An item that is a real defect reachable from a valid call should be reported; one that is not should not be patched. *(read)* | `docs/PATCHES.md`, `patches/*.patch`, `docs/SAFETY.md` |
| P5 | The trust-boundary table of `docs/SAFETY.md` §4 is not applied to the patches. In the classified libraries 24 of 93 items guard a caller argument, a callback result or an order of calls that the documentation excludes (all four of nghttp2; nghttp3 2/2, which replaces 7 upstream `assert`s; brotli 2/2, libidn2 2/2, zstd 07/10, curl 4/9 and 9/9; twelve of the fourteen of ngtcp2; libssh2 04/25 and 25/25), and they are still in the patch files. ngtcp2's patch removes 25 upstream `assert`s: 23 state a condition on the calls of the application or of its TLS integration, or are reached only by a call the manual calls undefined after an error; one is reached by the prescribed `ngtcp2_conn_write_connection_close` after a failed callback (10/14, the one defect of that patch) and one by a stream opened after a failed allocation (11/14, `decide`); by reading, none is reached by a peer's packets alone. In the libraries not yet classified, many items in openssl, krb5 and openldap guard caller arguments, callback results or self-assignment. *(read)* | `docs/PATCHES.md` (rows of class `misuse`; section ngtcp2); `grep -c '^-.*assert(' patches/ngtcp2.patch` |
| P6 | Items that are not memory-safety fixes are still in the patch files. In the classified libraries the register gives 44 items the decision `withdraw` and 7 the decision `decide`: 21 are `model-only` (pointers formed and not dereferenced, among them zstd 01/10 and 02/10, libunistring 2/2 and rtmpdump 1/7 and 2/7; comparator casts; overflows that need 2^63 bytes), 3 are `behaviour` (zlib 5/7 and 6/7 change the value of `deflateBound_z`, libpsl 8/9 changes which strings are IPv6 literals), 2 are `wrong` (libpsl 9/9, whose trigger cannot occur, and libssh2 16/25 of P2), and the 24 `misuse` items are those of P5, among them zstd 07/10, a use that `zstd.h` lists as a limitation. For ten of the 42 items classed as defects the register keeps one part and withdraws the rest. zlib 7/7 is `unclear`: it lets the contract of `inflate` omit `extra_len`, and upstream writes out of bounds only with an extra buffer of nearly 4 GiB and a header shared between two streams. In the libraries not yet classified: openssl 32/48, and pointer-formation or alignment changes with no effect on the pinned target (7 items of openssl, 27 of krb5). *(read)* | `docs/PATCHES.md` ("Totals"); `patches/openssl.patch`, `patches/krb5.patch` |
| P7 | `patches/libidn2.patch` (item 1/2) changes `lib/gentr46map.c`, the build-time table generator, which is not in the project's `files`. | `lakefile.toml` (`[upstream.libidn2]`); `docs/PATCHES.md` (libidn2 1/2) |
| P8 | The category table of `docs/SAFETY.md` §4 presents nine code sites of zlib and libpsl as examples of genuine defects. The register classes one of them as a defect (`vector_add`, libpsl 4/9), seven as `model-only` and one as `behaviour`; two of the seven (`gzseek64`, the `psl_load_fp` counters) are signed overflows that a permitted input reaches and that affect no memory access, and carry the decision `decide`. The table and the register disagree until the policy says whether such an overflow is patched. *(read)* | `docs/PATCHES.md` ("The examples of SAFETY.md §4") |

## 5. Structure

| ID | Issue | Evidence |
| --- | --- | --- |
| E1 | Generic lemmas are copied between projects: `Proof/LoopFreeTerm.lean` in six projects (the framework has `SepLogic/PCM/LoopFreeTerm.lean`), `Proof/PCMHelpers.lean` in the same six, and 231 theorem names that occur in more than one project. | `lean/projects/*/Proof/LoopFreeTerm.lean`, `*/Proof/PCMHelpers.lean` |
| E2 | Project identifiers in the framework: zlib field names in `SepLogic/SpecAudit.lean`, `idn2_free` in `SepLogic/AutoWrap.lean`, project names in comments of trusted files. The audit scans only the trusted files for each project's own token list. | `lean/framework/SepLogic/SpecAudit.lean`, `AutoWrap.lean` |
| E3 | `Example/Proof/Basic.lean` imports `VCGen`, against the rule that Example imports only `C99.*`. | `lean/projects/Example/Proof/Basic.lean` |
| E4 | `tools/symbol_exclusions.json` (2.5 MB, 19,555 excluded exports) is a second configuration file and a table of which functions are in scope, beside the contracts on `c_fn`. | `tools/symbol_exclusions.json`, `tools/src/symbol_audit/` |
| E5 | A project's file list is kept three times (`lakefile.toml`, `<Name>.lean`, `codeFiles` in `Tool.lean`), and the `Makefile` names each project in `binary-<Name>`. | `lean/projects/OpenSSL/Tool.lean`, `Makefile` |
| E6 | Three engines overlap (VCGen, the concrete `SepLogic` tactics, `SepLogic.PCM`); `PCM/Predicates.lean`, `LayoutDerive.lean`, `DRF.lean`, `Component.lean`, `SepLogic/AutoLoop.lean`, `AutoWrap.lean` and `SpecAudit.lean` are used by no project proof. *(read)* | import graph of `lean/` |
| E7 | Comments in Lean sources narrate history ("Wave 1", "Phase 0", former module names), and one module is named after a phase (`SepLogic/PCM/Phase2Tests.lean`). | `lean/projects/Zlib/Proof.lean`; `grep -rn "Wave [0-9]" lean/` |
| E8 | Doc comments in Lean sources say more, or less, than the statements beside them. `lean/projects/Libpsl.lean` says the whole-archive statement "remains subject to proof" although `Libpsl.Proof.libpsl_safety` proves it; `Libpsl/Proof.lean` calls the goal "complete" with "zero unproven hypotheses" although it assumes `RuntimeContracts` (S3); the goals of Example, Curl, Krb5, Libidn2, Libssh2, OpenLDAP and OpenSSL are described as "terminates", and zlib's as "bounded termination", for `TerminatesSafely` (S1). The documents under `docs/` state these exactly; the comments need a Lean edit. | the `/-- … -/` and `/-! … -/` comments of `lean/projects/Libpsl.lean`, `lean/projects/Libpsl/Proof.lean` and `lean/projects/*/Safety.lean` |
| E9 | `docs/NGHTTP3.md` ("What has been checked", "Scope and proof order") reports measurements that no command in the repository reproduces: the Clang AST inventory (556 pairs, 968 instances), the preprocessor-variant inventory (2,048 units, 266 pairs) and the upstream test run on a macOS build. *(read)* | `docs/NGHTTP3.md` |
| E10 | The C99 AST has no declaration in the first clause of a `for`. gnulib's `for (size_t j = 1; …)` in `lib/uninorm/u8-normalize.c` can only be printed with the declaration hoisted, which Clang 18 compiles to a different object, so that file is outside Libunistring's `files`. | `CStmt` in `lean/framework/C99/AST.lean`; `[upstream.libunistring]` in `lakefile.toml` |

## 6. Licensing and attribution

| ID | Issue | Evidence |
| --- | --- | --- |
| L1 | The repository has no licence for the framework and the proofs. | repository root |
| L2 | Translated files do not carry their upstream copyright notices or a notice of modification. | `lean/projects/*/Code/` |
| L3 | Licence texts are incomplete: `patches/LIBPSL-LICENSE` covers only the Chromium file though `src/psl.c` is translated; libidn2 lacks GPLv3 and `COPYING.unicode`; libunistring lacks the Unicode notice. | `patches/*-LICENSE` |
| L4 | Patch items carry personal e-mail addresses in their `From:` lines. | `patches/*.patch` |

## 7. Order of work

Each step is one change with its own gate; a later step starts when the earlier one is on `main`.

1. **Make the checks mean something** (G3, then G1). Find the declarations of Rtmpdump's proof
   that con-leche does not finish, and prove them in a form that it accepts. Once a commit of
   `main` is green, require
   the checks for merging.
2. **Say what is proved** (G5, G6, G7). A project declares whether its goal is the whole library;
   the audit and the README print "partial" otherwise, and for a whole-library goal the audit
   checks the goal against `allContracts`. Count every file a statement depends on.
3. **Land the model corrections** (M1–M14) through their pull requests, one at a time, each with
   the proofs it breaks repaired; record what stays open in `docs/SAFETY.md` §3.
4. **Review the patches** (P1–P8). Withdraw P2 first. Then classify the items of the three
   libraries that `docs/PATCHES.md` does not cover, act on its `withdraw` and `decide` rows, and
   keep an item only with a reproducer on the pinned build. Reporting kept items upstream is a
   decision of the maintainers.
5. **Strengthen the statements** (S1–S8), each a proof effort of its own: termination of every
   run, libpsl termination and leak freedom with a witness for `RuntimeContracts`, a byte-granular
   frame, zlib contracts in the wide form of `docs/SAFETY.md` §5.
6. **Put the inferred theorems under a gate** (G8, S9): build the generator and its tests in
   `make framework`, regenerate from a tool, and connect a theorem to `Safe` where its
   hypotheses can be discharged.
7. **Remove duplication** (E1–E10) and settle licensing (L1–L4).
