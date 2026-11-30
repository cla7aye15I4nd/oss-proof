# Roadmap

This repository started as the zlib proof. An earlier draft (`oss-proof-draft`) explored a broader design on a different C model: more of C, a C-to-Lean translator, composition across libraries, an x86-64 assembly model, but no library proved end to end. Its features move here one at a time. Every library it lists is to be proved here (section 3); its translations and proofs are not copied, they are redone on this framework, which may use a better proof engine than the draft had.

**The rule.** Something enters `main` only when `make build`, `make check`, `make check-external` and `make binary-equal` still pass, zlib's theorem included. Nothing unproved, unchecked or unused comes along "for later".

## 1. What is fixed now, so that later moves only add

Renaming a module or changing a definition that proofs import costs a three-hour rebuild of zlib's proof and risks breaking it. A survey of the draft (2026-11-30) says what its features need; these choices are made once:

| Choice | Why |
| --- | --- |
| **Machine, language and proof engine are three libraries.** `Machine` is integers, memory and the libc model; `C99` is syntax, semantics, vocabulary and surface language; `VCGen` is an engine; code, contracts and statements never import an engine (enforced by `make check`). | The draft has three engines over one model, and its surface language imports one of them, so every code file loads proof machinery. A second engine, or a registry of proved functions, must be addable without touching `C99`. |
| **Lemmas shared by all engines stay with the model** (`C99.Proof`: memory facts, `WPTerm`). | Every engine of the draft builds on exactly these. |
| **The contract record and vocabulary are model-level** (`C99.Contract`, `C99.Spec`). | The draft's composition (`Component`) and its assembly contracts are stated with them alone. |
| **`Safety.lean` is the statement; `Proof/` is the proof.** | In the draft `Safety.lean` is an import hub and statements sit among proofs. |
| **A code file keeps its upstream name and directory**: `Code/<dir>/<file>.c.lean`. | The draft mirrors upstream directories too; its translator can target this naming. |
| **A project may cover part of a library**, and says which files. | Whole libraries (curl, OpenSSL) arrive file by file. |

### The components

```
machine   memory, values, the OS and libc model      identical in this repository and the draft;
                                                     shared by C, by assembly, by every engine
language  C99: syntax, semantics, printer            what changes when more of C is modelled
          (later X86_64, on the same machine)
contract  vocabulary, contract record, statements    stated on machine and language only
front end the C-like surface language                produces syntax trees; never trusted
lemmas    facts about the semantics, `WPTerm`        what every engine builds on
engines   VCGen (later others)                       how something is proved; interchangeable
projects  code, contract, statement | proof          the left half never sees an engine
```

Engines are interchangeable because of two things, not because of folders alone: statements never mention an engine, and every engine imports and exports function results in one engine-neutral form (a pre/postcondition pair over `WPTerm`), so a function proved with one engine can call a function proved with another. The first is enforced today. The second is feature 5 below.

These are libraries of their own today: `Machine`, `C99` (language, contract vocabulary, front end and lemmas) and `VCGen`. An extended C language (section 4) is a new library on the same `Machine`.

Left open on purpose, because changing them later is cheap (no proof imports them): the configuration schema, the commands of the project tools, `C99.Tool`, the Makefile, the patch format.

## 2. Features, and where each is tried

zlib is not changed to try a feature. The test bed is **libpsl's `lookup_string_in_fixed_set.c`** (10 functions, parses a byte-encoded graph that may come from a file; proved twice in the draft on other engines, so a like-for-like comparison exists), plus small additions to the example where libpsl has nothing to exercise.

| # | What | Tried on | State |
| --- | --- | --- | --- |
| 1 | **A table per upstream** (URL, commit, patch, covered files), tool pins apart. | libpsl as the second upstream | done |
| 2 | **Build configurations.** One library may be built under several sets of macro definitions or for several targets (zlib has four such configurations in the draft). Each changes the preprocessed source, so each is its own translation and proof: a file's identity is (configuration, path), with code under `Code/@<configuration>/`. Flag sets that change only code generation (`-O2`, `-Os`, …) are not configurations and are not listed: the source being verified is the same. | needs a library built two ways | not started |
| 3 | **Every part builds and checks alone**: one tool per project, `make … P=<Name>`, one CI job per project, skipped when its content already passed. | all three projects | done |
| 4 | **A second proof engine**: separation logic with symbolic execution, generic over the judgement it proves so that the same proof text gives safety or total correctness, with one adequacy theorem to the public statement. A trial outside the repository (2026-11-30) proved the example's full statement with it: `fill` in 63 lines of body proof against 120. | the example, then libpsl's 10 functions | trial positive; not in the repository yet |
| 5 | **Engine-neutral function results**, so a function proved with one engine can call one proved with another: the call glue of `VCGen.Call` moves to `C99.Proof`, and every engine exports to and imports from `WPTerm`. | libpsl: some functions on each engine | not started |
| 6 | **Fixes for strict C17 as a second kind of patch.** libpsl's file forms pointers past its buffer before checking them (lines 72, 75, 79, 83 upstream); the strict statement cannot be proved until a one-line fix per site is in the project's patch. | libpsl | sites listed, patch not written |
| 7 | **Proof status on functions**: a registry of which function is proved by which theorem, internal functions included, outside the engines. | libpsl (2 public, 8 internal) | not started |
| 8 | **Composition.** `Component` (invariant, client frame, contracts) and "verified component": the statement template for any library; libpsl's and the example's `Safety.lean` are near copies today. | the example, with a small object that has state across calls | not started |
| 9 | **C-to-Lean translator**, replacing function bodies only and keeping contracts and proofs. | regenerate libpsl's file and compare with the hand translation | not started |
| 10 | **x86-64 assembly** as a second language on `Machine`, next to `C99`. | needs a project with assembly | not planned yet |
| 11 | **More of C** (`_Bool`, bit-fields, `offsetof`, alignment attributes, tentative definitions). | needs a project that uses them; then section 4 | not planned yet |

Decided for 11 already: a right shift of a negative signed value stays an arithmetic shift (implementation-defined in C17, defined by Clang and GCC; `deflatePrime` needs it), although the draft rejects it.

Not taken from the draft: its translations and proofs, which are redone here, and the agent work queue.

## 3. The libraries

The goal is each of these libraries proved in full: every source file of the project, not only the part that some program happens to use. They are the draft's list, with the draft's pinned commits; curl is one of them, not the reason for the others.

A library is proved file by file. A file is done when it is translated, its objects are byte-identical, its functions have contracts, and the library's statement is proved for it; the README says for each library how many of its files that is. A library is done when that is every file of the project, in each configuration it is built in.

| Library | What it is | Here today | First file | Needs first |
| --- | --- | --- | --- | --- |
| brotli | HTTP content decoding | not started | `c/common/platform.c` | to be checked |
| curl | URL transfers: the tool and libcurl | not started | `lib/curlx/nonblock.c` (one function, `fcntl`) | nothing new expected |
| krb5 | GSSAPI, Kerberos | not started | `src/util/et/et_name.c` | to be checked |
| libidn2 | internationalised domain names | not started | `lib/free.c`, then `lib/bidi.c` | `bidi.c`: `_Bool` (feature 11) |
| libpsl | public suffix list | 1 file translated, proof in progress | `src/lookup_string_in_fixed_set.c` | a strict-C17 fix (feature 6) |
| libssh2 | SCP, SFTP | not started | `src/version.c` | to be checked |
| nghttp2 | HTTP/2 | not started | `lib/nghttp2_version.c` | to be checked |
| nghttp3 | HTTP/3 | not started | `lib/nghttp3_version.c` | to be checked |
| ngtcp2 | QUIC | not started | `lib/ngtcp2_version.c` | to be checked |
| OpenLDAP | LDAP | not started | `libraries/libldap/threads.c` | to be checked |
| OpenSSL | TLS and cryptography, C and assembly | not started | `OPENSSL_cleanse` (assembly) | the assembly model (feature 10) |
| rtmpdump | RTMP | not started | `librtmp/log.c` | bit-fields, stdio in the libc model (feature 11) |
| zlib | DEFLATE compression | the 15 files of the static library **proved**; `contrib/`, the tests and the examples not started | | `contrib/`: assembly (feature 10) for part of it |
| zstd | HTTP content decoding, C and assembly | not started | `lib/common/zstd_common.c` | to be checked |

Order: finish libpsl's file first, since it is the test bed for the features of section 2. Then the first files that need nothing new, smallest first (curl's `nonblock.c`, libidn2's `free.c`, the four `version.c` files once checked), so that every library has a pin, a proved file and a row in the README. Then by need: each feature that touches the model or adds a language is brought in for the first file that requires it, and files are taken in the order their callers need them, bottom up.

What a whole library needs beyond its files: the statement template for state across calls (feature 8), so that one library's theorem can be used by the next; contracts for the functions it calls in other libraries; and, where the build has several configurations, one translation and proof per configuration (feature 2). Code loaded at run time (`dlopen` in OpenSSL providers, SASL, Kerberos plugins) is an open design question taken up when the first such library is reached.

## 4. Changing the C model

The model is what every theorem is about, so feature 11 does not edit `C99` in place. The extended language is a new library next to `C99`, on the same `Machine`: it only adds constructs, what exists keeps its behaviour, and layouts of structs without bit-fields are proved unchanged. zlib is re-checked on it, and when that passes the old library is removed. Until then every existing proof keeps passing on the library it was written for.
