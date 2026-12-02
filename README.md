# oss-proof

Machine-checked proofs that open-source C libraries are memory safe, about the code that actually ships.

A library's C files are rewritten in a C-like language embedded in Lean 4. From that one source we get two things: C code that compiles to object files **byte-for-byte identical** to the library's own, and a model of the program, about which safety is proved: every public function, called as its contract allows, has no undefined behaviour, terminates, changes only the memory its contract names, and leaks nothing.

| Library | Status |
| --- | --- |
| [Brotli](lean/projects/Brotli.lean) | Partially translated (seven files across the common library, decoder and encoder). The [proof](lean/projects/Brotli/Safety.lean) covers both default allocator callbacks, the default decoder initialization check, and the literal-context indices in the embedded table. |
| [curl](lean/projects/Curl.lean) | [`curlx_nonblock` proved](lean/projects/Curl/Safety.lean), `lib/curlx/nonblock.c` in the x86-64 Linux 8.23.1-DEV static `libcurl` build. |
| [Example](lean/projects/Example.lean) | proved: two functions, the template for a new library |
| [MIT Kerberos 5 (krb5)](lean/projects/Krb5.lean) | [`error_table_name_r` and `error_table_name` proved](lean/projects/Krb5/Safety.lean), `src/util/et/et_name.c` in the x86-64 Linux 1.23-prerelease static `libcom_err` build. |
| [GNU libidn2](lean/projects/Libidn2.lean) | [`idn2_free` proved](lean/projects/Libidn2/Safety.lean), 1 of 13 library source files in v2.3.8. |
| [libpsl](lean/projects/Libpsl.lean) | **Translated.** Both archive members (62 library functions) match the pinned x86-64 Linux `-Druntime=no` build under Clang and CompCert. The [lookup-unit theorem](lean/projects/Libpsl/Proof/LookupFile.lean) covers its two entry points. The whole-library theorem is open. |
| [libssh2](lean/projects/Libssh2.lean) | [Version, crypto-engine, and build-options queries proved](lean/projects/Libssh2/Safety.lean), 1 of 30 static-library source files in the OpenSSL v1.11.2_DEV build. |
| [GNU libunistring](lean/projects/Libunistring.lean) | Partially translated (`u32-check.c`, byte-identical against its configured Linux x86-64 archive member). The [proof](lean/projects/Libunistring/Safety.lean) covers memory safety, termination and UTF-32 validation correctness for `u32_check`. |
| [nghttp2](lean/projects/Nghttp2.lean) | [Version query proved](lean/projects/Nghttp2/Safety.lean), 1 of 26 static-library source files in the v1.71.90 build. |
| [nghttp3](lean/projects/Nghttp3.lean) | [12 of 92 public functions proved](lean/projects/Nghttp3/Safety.lean) across 9 of 32 static-library source files in the scalar v1.19.90 build (`version`, `debug`, `err`, `vec`, `mem`, `buf`, `range`, `opl`, `str`). [Proof scope and plan](docs/NGHTTP3.md). |
| [ngtcp2](lean/projects/Ngtcp2.lean) | [Version query proved](lean/projects/Ngtcp2/Safety.lean), 1 of 46 static-library source files in the v1.26.90 build. |
| [OpenLDAP](lean/projects/OpenLDAP.lean) | [32-bit FNV-1 and 64-bit FNV-1a hash routines proved](lean/projects/OpenLDAP/Safety.lean) (`lutil_HASHInit`, `lutil_HASHUpdate`, `lutil_HASHFinal`, `lutil_HASH64Init`, `lutil_HASH64Update`, `lutil_HASH64Final`), `libraries/liblutil/hash.c` in the static `liblutil` build. |
| [OpenSSL](lean/projects/OpenSSL.lean) | [`AES_options` proved](lean/projects/OpenSSL/Safety.lean), `crypto/aes/aes_misc.c` in the x86-64 Linux 4.2.0-dev static `libcrypto` build. |
| [rtmpdump](lean/projects/Rtmpdump.lean) | [Log state-management APIs proved](lean/projects/Rtmpdump/Safety.lean) (`RTMP_LogSetOutput`, `RTMP_LogSetLevel`, `RTMP_LogSetCallback`, `RTMP_LogGetLevel`), `librtmp/log.c` in the static `librtmp` (`SHARED= CRYPTO=`) build. |
| [zlib](lean/projects/Zlib.lean) | proved: all 86 public functions |
| [zstd](lean/projects/Zstd.lean) | Partially translated (four common files). The [proof](lean/projects/Zstd/Safety.lean) covers the version number, version string, deterministic-build query and `ZSTD_isError`. |

Proofs have no `sorry` and no extra axioms. They are checked by the Lean kernel and, independently, by [con-leche](https://github.com/leanprover/con-leche).

## Check it yourself

You need Git, Make, Clang, CMake, Python 3.11 or later and [elan](https://github.com/leanprover/elan).
The libpsl fidelity check uses Meson and Ninja. The GNU libunistring fidelity check uses the pinned x86-64 Ubuntu 24.04 Clang 18 build with
Autoconf, Automake, gperf, Libtool and Texinfo.

```sh
git clone https://github.com/cla7aye15I4nd/oss-proof && cd oss-proof
make build && make check && make binary-equal
```

| Command | What it establishes |
| --- | --- |
| `make build` | Everything compiles, proofs included. Warnings are errors. About three hours the first time. |
| `make check` | For each proved library: the trusted part stays small, with no `sorry` or extra axiom; its theorem states its goal; its proof replays in a fresh Lean kernel. For zlib, contracts match the public header. |
| `make check-external` | con-leche, an independent checker, accepts each theorem and everything it depends on. |
| `make binary-equal` | The C printed from the Lean sources compiles to the same bytes as the original library. |

Each part can be built and checked alone: `make framework`, or any command above with `P=Example` (a few minutes) or `P=Zlib`.

The [roadmap](docs/ROADMAP.md#3-the-libraries) lists the 15 libraries in scope. Each has an immutable
commit in `lakefile.toml`. For every library whose full static library is still unproved,
CI checks that commit against the **upstream default branch** on pull requests, on pushes to
`main`, and daily. Run `python3 scripts/upstream_diff.py --report build/upstream-diff` with
a new or empty report directory to see the same comparison locally. A stale pin fails the
check and the report lists all changed paths and includes the diff for registered translation
units. A failed remote lookup also fails the check. The verified zlib baseline keeps its
audited revision and patch.

[Batch translation](docs/TRANSLATION.md) runs the translator over the members of a configured
static archive. It records generated Lean, elaboration, function-body coverage and byte
comparisons per member. Both the experimental frontend and the local proof DSL have a report.

## Where things are

```
lean/framework/Machine/    what programs run on: integers, memory, the OS and libc model
lean/framework/C99/        the language: C syntax, semantics, bit-fields, threads, C-like DSL, contracts, tooling
lean/framework/VCGen/      verification condition generation
lean/framework/SepLogic/   separation-logic engines: concrete Hoare/AutoWP, byte-granular fractional PCM
                           (`SepLogic/PCM/` — MetaM frame solver, WP/adequacy, layout compiler, predicates),
                           and tiered automation tactics (`AutoSmall`, `AutoStruct`, `AutoWrap`, `AutoLoop`)
lean/projects/<Name>/      one verified library each
  Code/<file>.c.lean         its C files, same names, contracts written on the functions
  Contract.lean, Safety.lean what is proved about it
  Proof/                     the proof; the machine reads it for you
lakefile.toml              build configuration and every pinned version
patches/                   one patch per library (minimal genuine memory-safety fixes)
scripts/                   batch/sharded translation, upstream sync, pre-proof UB audit, auto-prover driver
```

To know what was proved about a library, read its `Code/`, `Contract.lean` and `Safety.lean`, and the model in the framework.

- [docs/SAFETY.md](docs/SAFETY.md): the exact claim, what is trusted, Pragmatic Systems-C / ISO C2y patch policy, and public specification quality rules
- [docs/ARCHITECTURE.md](docs/ARCHITECTURE.md): how the framework works (including `SepLogic.PCM`), and how to [add a library](docs/ARCHITECTURE.md#6-adding-a-project)
- [docs/ROADMAP.md](docs/ROADMAP.md): framework capabilities and library roadmap
- [docs/TRANSLATION.md](docs/TRANSLATION.md): sharded batch translation, caching, and object coverage reports

## License

Each library's own license applies to its translated sources and its patch ([Brotli](patches/BROTLI-LICENSE), [curl](patches/CURL-LICENSE), [MIT Kerberos 5](patches/KRB5-LICENSE), [GNU libidn2](patches/LIBIDN2-LICENSE) and [GPL](patches/LIBIDN2-GPL-LICENSE), [libpsl](patches/LIBPSL-LICENSE), [libssh2](patches/LIBSSH2-LICENSE), [GNU libunistring](patches/LIBUNISTRING-LICENSE) and [GPL](patches/LIBUNISTRING-GPL-LICENSE), [nghttp2](patches/NGHTTP2-LICENSE), [nghttp3](patches/NGHTTP3-LICENSE), [ngtcp2](patches/NGTCP2-LICENSE), [OpenLDAP](patches/OPENLDAP-LICENSE), [OpenSSL](patches/OPENSSL-LICENSE), [rtmpdump](patches/RTMPDUMP-LICENSE), [zlib](patches/ZLIB-LICENSE), [zstd](patches/ZSTD-LICENSE)).
