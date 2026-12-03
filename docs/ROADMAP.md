# Roadmap

The goal: each library in section 3 proved memory safe in full, every source file of the project, about the code that ships, on one framework whose parts can be replaced.

**The rule.** Something enters `main` only when `make build`, `make check`, `make check-external` and `make binary-equal` still pass, zlib's theorem included. A library that is not proved yet is labelled so.

## 1. Design rules

Renaming a module or changing a definition that proofs import costs a three-hour rebuild of zlib's proof and risks breaking it. These choices are fixed so that later work only adds:

| Rule | Why |
| --- | --- |
| **Machine, language and proof engines are separate libraries.** `Machine` is integers, memory and the libc model; `C99` is syntax, semantics, vocabulary and surface language; `VCGen` and `SepLogic` are independent engines; code, contracts and statements never import an engine (enforced by `make check`). | A new engine, a second language, or a registry of proved functions must be addable without touching what is proved. |
| **Lemmas shared by all engines stay with the language** (`C99.Proof`: memory facts, `WPTerm`). | Every engine builds on exactly these. |
| **The contract record and vocabulary belong to the language** (`C99.Contract`, `C99.Spec`), not to an engine. | Statements, and the composition of libraries, are stated with them alone. |
| **`Safety.lean` is the statement; `Proof/` is the proof.** | A reader finds what is claimed without opening a proof. |
| **A code file keeps its upstream name and directory**: `Code/<dir>/<file>.c.lean`. | The translation can be compared with its source file by file. |
| **A project may cover part of a library**, and says which files. | Large libraries arrive file by file. |

### The components

```
machine   memory, values, the OS and libc model      shared by C, by assembly, by every engine
language  C99: syntax, semantics, printer            grows when a library uses C not covered yet
          (later X86_64, on the same machine)
contract  vocabulary, contract record, statements    stated on machine and language only
front end the C-like surface language                produces syntax trees; never trusted
lemmas    facts about the semantics, `WPTerm`        what every engine builds on
engines   VCGen, SepLogic (incl. SepLogic.PCM)       how something is proved; interchangeable, 0 TCB
projects  code, contract, statement | proof          the left half never sees an engine
```

Engines are interchangeable because of two things, not because of folders alone: statements never mention an engine, and every engine imports and exports function results in one engine-neutral form (a pre/postcondition pair over `WPTerm`), so a function proved with one engine can call a function proved with another. The first is enforced today. The second is feature 5 below.

Open on purpose, because changing them is cheap (no proof imports them): the configuration schema, the commands of the project tools, `C99.Tool`, the Makefile, the patch format.

## 2. Framework features

zlib is not changed to try a feature. The test bed is **libpsl's `lookup_string_in_fixed_set.c`** (10 functions; parses a byte-encoded graph that may come from a file), plus small additions to the example where libpsl has nothing to exercise.

| # | What | Tried on | State |
| --- | --- | --- | --- |
| 1 | **A table per upstream** (URL, commit, patch, covered files), tool pins apart. | libpsl as the second upstream | done |
| 2 | **Build configurations.** One library may be built under several sets of macro definitions or for several targets. Each changes the preprocessed source, so each is its own translation and proof: a file's identity is (configuration, path), with code under `Code/@<configuration>/`. Flag sets that change only code generation (`-O2`, `-Os`, …) are not configurations: the source being verified is the same. | needs a library built two ways | not started |
| 3 | **Every part builds and checks alone**: one tool per project, `make … P=<Name>`, one CI job per project, skipped when its content already passed. | all three projects | done |
| 4 | **Separation-logic engine (`SepLogic` & `SepLogic.PCM`).** Concrete Hoare/AutoWP, tiered automation (`AutoSmall`, `AutoStruct`, `AutoWrap`, `AutoLoop` + `oss-proof proof-driver`), byte-granular fractional PCM (`Core`, `Wand`, `Atoms`, MetaM AC `FrameSolver`), postcondition-carrying `WP`/`WPTermSep` with direct adequacy, `FnPtr`, `goto`, `derive_c_layout`, and inductive predicates (`BigSep`, `LSeg`/`LList`, `GrowBuf`/`DynVec`, `RingBuf`). | `Example`, `Libpsl`, `Zstd`, `Brotli`, `Libssh2`, `Nghttp3`, `Libidn2` | Phases 1 & 2 landed on `main` (0 TCB, `leanchecker --fresh` clean) |
| 5 | **Engine-neutral function results**, so a function proved with one engine can call one proved with another: the call glue of `VCGen.Call` moves to `C99.Proof`, and every engine exports to and imports from `WPTerm`. | libpsl: some functions on each engine | not started |
| 6 | **Pragmatic Systems-C / ISO C2y (WG14 N3322) pre-proof patch discipline & UB scanner.** Patch upstream only for genuine memory-safety defects (Categories A–F: signed offset/length overflows, real OOB pointer arithmetic, allocator size wraparound, incompatible function-pointer casts, hostile-input bounds bugs, error-path leaks); allow C2y N3322 idioms (`NULL + 0`, `p += 0`, `NULL - NULL`, zero-length buffer calls) in LP64 semantics. | `zlib`, `libpsl`, all moving libraries | `oss-proof ub-audit` landed; Layer 1 concrete C2y/VIP upgrades queued for Phase 3 |
| 7 | **Proof status & ELF symbol coverage audit.** Automated ELF exported-symbol and external libc import accounting ([`tools/src/symbol_audit/`](../tools/Cargo.toml) in pure-`std` Rust, `make check-symbols`) plus compiled Lean 4 public-spec complexity linting (`M1`–`M8` wide-precondition checks). | all 15 roadmap libraries + `Example` | The symbol audit uses the theorem scopes in [lakefile.toml](../lakefile.toml). CI checks the pinned Clang reference archives for zlib and libpsl and the Example reference object. Projects with subset proofs receive a separate source-level check. The Lean 4 spec linter is in progress. |
| 8 | **Composition.** `Component` (invariant, client frame, contracts) and "verified component": the statement template for any library, and what lets one library's theorem be used by the next. | the example, with a small object that has state across calls | not started |
| 9 | **Sharded C-to-Lean batch translation**, with N-way archive sharding (`oss-proof shard-translation`), content-addressed caching, canonical duplicate-member disambiguation, and body-only updater (`oss-proof translate update`). | all 15 roadmap libraries | [Sharded batch driver](TRANSLATION.md) implemented (<1 hr cold 15-lib matrix); automatic promotion into contracted source remains open |
| 10 | **x86-64 assembly** as a second language on `Machine`, next to `C99`. | needs a project with assembly | not planned yet |
| 11 | **Covering more of C & true C11 DRF concurrency.** Integer bit-fields with x86-64 System V layout, byte-footprint C11 Data-Race Freedom (`C99/Threads.lean` + `SepLogic/PCM/DRF.lean`), plus `_Bool`, `offsetof`, alignment attributes, VIP exposed-block `int ↔ ptr` provenance, `realloc`, and local aggregate init. | `libpsl`, `nghttp3`, `openssl`, `krb5` | bit-fields & C11 DRF landed on `main`; Phase 3 Layer 1 concrete upgrades queued |

One rule of the model is settled: a right shift of a negative signed value is an arithmetic shift (implementation-defined in C17, defined by Clang and GCC; `deflatePrime` needs it).

## 3. The libraries

Each of these libraries is to be proved in full: every source file of the project, not only the part that some program happens to use.

Translation of all 15 libraries comes first. A translated unit has a Lean DSL model whose
emitted C produces the same object bytes as the pinned upstream source in the same build.
Full translation requires every library object in each supported build configuration.
The README states the scope of existing proofs separately. A library is proved in full
when its public contracts hold for the entire translated library.

| Library | What it is | Here today | First file | Needs first |
| --- | --- | --- | --- | --- |
| brotli | HTTP content coding | 7 files translated. Default allocation, release, the decoder initialization check and the literal-context table bounds are proved | `c/dec/bit_reader.c` | Input bounds, reader state and rollback |
| curl | URL transfers: the tool and libcurl | `lib/curlx/nonblock.c` proved (`curlx_nonblock`, 8.23.1-DEV) | `lib/curlx/strparse.c` next | nothing new expected |
| krb5 | GSSAPI, Kerberos | `src/util/et/et_name.c` proved (`error_table_name_r`, `error_table_name`, 1.23-prerelease) | `src/util/et/error_message.c` next | to be checked |
| libidn2 | internationalised domain names | `lib/free.c` proved (1/13 library files, v2.3.8) | `lib/bidi.c` next | `bidi.c`: `_Bool` (feature 11) |
| libpsl | public suffix list | 2 translation units (62 function bodies) translated and byte-identical under pinned Clang 18 and CompCert; lookup-unit proof partial | `src/lookup_string_in_fixed_set.c` | no new framework feature for the current lookup proof |
| libssh2 | SCP, SFTP | `src/version.c` proved (1/30 static-library files, OpenSSL v1.11.2_DEV) | `src/global.c` next | to be checked |
| libunistring | Unicode string processing and normalization used by libidn2 | One maintained file (`lib/unistr/u32-check.c`), with `u32_check` proved. Batch object checks also cover UTF-8/16 validation and UTF-8 normalization | `lib/unistr/u8-check.c` next | Promote UTF-8/UTF-16 validation units and prove their byte-decoding loops |
| nghttp2 | HTTP/2 | `lib/nghttp2_version.c` proved (1/26 static-library files, v1.71.90) | `lib/nghttp2_alpn.c` next | to be checked |
| nghttp3 | HTTP/3 | [9/32 static-library files translated and byte-identical, 12/92 public APIs proved](NGHTTP3.md) (scalar v1.19.90) | `lib/nghttp3_conv.c` next | byte-region lemmas and host/network byte order |
| ngtcp2 | QUIC | `lib/ngtcp2_version.c` proved (1/46 static-library files, v1.26.90) | `lib/ngtcp2_str.c` next | to be checked |
| OpenLDAP | LDAP | `libraries/liblutil/hash.c` proved (`lutil_HASHInit`, `lutil_HASHUpdate`, `lutil_HASHFinal`, `lutil_HASH64Init`, `lutil_HASH64Update`, `lutil_HASH64Final`) | `libraries/libldap/threads.c` next | to be checked |
| OpenSSL | TLS and cryptography, C and assembly | `crypto/aes/aes_misc.c` proved (`AES_options`, 4.2.0-dev) | `OPENSSL_cleanse` (assembly) | the assembly model (feature 10) |
| rtmpdump | RTMP | `librtmp/log.c` translated & byte-identical (`RTMP_LogSetOutput`, `RTMP_LogSetLevel`, `RTMP_LogSetCallback`, `RTMP_LogGetLevel` proved) | `librtmp/parseurl.c` next | stdio in the libc model (feature 11) |
| zlib | DEFLATE compression | the 15 files of the static library **proved**; `contrib/`, the tests and the examples not started | | `contrib/`: assembly (feature 10) for part of it |
| zstd | HTTP content coding, C and assembly | 4 common files translated, 4 queries proved including error classification | `lib/common/error_private.c` and `lib/common/zstd_common.c` | Translate entropy decoding and compression |

The IDN configuration of libcurl uses libidn2. On Linux, libidn2 can link GNU
libunistring for Unicode operations. Both dependencies have separate archive inventories.
Other libcurl configurations can select additional libraries and backends. The portable C
dependencies awaiting separate configurations include c-ares (DNS), libssh (SSH), GNU SASL,
and the mbedTLS, wolfSSL and GnuTLS/Nettle TLS backends. OpenSSL-compatible forks also
have distinct source trees. The rustls-ffi and quiche options introduce Rust code. curl
uses libbacktrace in debug builds and libuv in event-based tests. CI measures the static
link dependencies of the selected Linux configuration.
See [curl’s build options](https://github.com/curl/curl/blob/f79804c5faa34cea0f04c39c0b4c34d8562b540a/docs/INSTALL-CMAKE.md#dependencies) and [libidn2’s build dependencies](https://gitlab.com/libidn/libidn2/-/blob/66cd602a365296d567ee85dbdf59c1d7ef8135c6/DEPENDENCIES.md).

Every library in this table has an upstream pin in `lakefile.toml`. An empty `files` list
denotes a library awaiting its first registered translation. Until a library is proved as a
whole, synchronize its translation with the current default-branch commit. Preserve the
audited zlib build. Extend the framework as each real translation requires it.

What a whole library needs beyond its files: the statement template for state across calls (feature 8), so that one library's theorem can be used by the next; contracts for the functions it calls in other libraries; and, where the build has several configurations, one translation and proof per configuration (feature 2). Code loaded at run time (`dlopen` in OpenSSL providers, SASL, Kerberos plugins) is an open design question taken up when the first such library is reached.

### Brotli and zstd

Both targets cover their complete libraries. Their static builds provide a decoder coverage
report and a full-library coverage report. The common, decoder and encoder units can all be
translated during this phase. The zstd baseline includes the x86-64 Huffman assembly member
on builds that compile it.

`make binary-equal P="Brotli Zstd"` builds upstream Release static archives and compares every
registered translation with its member extracted from the archive. The result includes a
`coverage.tsv` with a row for every reference archive member. The
`decoder-objects-Brotli`, `decoder-objects-Zstd`, `full-objects-Brotli`, and `full-objects-Zstd`
Make targets also require a translation for every member in the selected build. On Linux, `MODE=pinned` checks the Clang version and explicitly selects the target triple from `lakefile.toml`. The zstd baseline
has threading and legacy formats disabled. The decoder build additionally disables compression
and dictionary building. The decoder target also writes `decoder-api.tsv`. It lists functions
declared by the default public headers and defined in the decoder archives, and marks those
implemented by a byte-identical object. The scoped Lean statements record which contracts are
proved. The complete library milestones include the other configurations.

The x86-64 Linux Release reference builds give the following inventory. The decoder API count
includes common functions declared by the default public headers and linked into these archives.

| Library | Matched decoder objects | Decoder API functions | Matched objects in the full baseline build | Checked proof |
| --- | ---: | ---: | ---: | --- |
| Brotli | 5 / 12 | 17 | 7 / 35 | [Two allocator callbacks, decoder initialization check and literal-context bounds](../lean/projects/Brotli/Safety.lean) |
| zstd | 4 / 13 | 38 | 4 / 31 | [Version number, version string, deterministic-build query and error classification](../lean/projects/Zstd/Safety.lean) |
