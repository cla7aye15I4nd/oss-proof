# oss-proof

Machine-checked proofs that open-source C libraries are memory safe, about the code that actually ships.

A library's C files are rewritten in a C-like language embedded in Lean 4. From that one source we get two things: C code that compiles to object files **byte-for-byte identical** to the library's own, and a model of the program, about which safety is proved: every public function, called as its contract allows, has no undefined behaviour, terminates, changes only the memory its contract names, and leaks nothing.

| Library | Status |
| --- | --- |
| [Brotli](lean/projects/Brotli.lean) | translated (proof in progress) |
| [curl](lean/projects/Curl.lean) | translated (proof in progress) |
| [Example](lean/projects/Example.lean) | proved (template for a new library) |
| [MIT Kerberos 5 (krb5)](lean/projects/Krb5.lean) | translated (proof in progress) |
| [GNU libidn2](lean/projects/Libidn2.lean) | translated (proof in progress) |
| [libpsl](lean/projects/Libpsl.lean) | translated (proof in progress) |
| [libssh2](lean/projects/Libssh2.lean) | translated (proof in progress) |
| [GNU libunistring](lean/projects/Libunistring.lean) | translated (proof in progress) |
| [nghttp2](lean/projects/Nghttp2.lean) | translated (proof in progress) |
| [nghttp3](lean/projects/Nghttp3.lean) | translated (proof in progress) |
| [ngtcp2](lean/projects/Ngtcp2.lean) | translated (proof in progress) |
| [OpenLDAP](lean/projects/OpenLDAP.lean) | translated (proof in progress) |
| [OpenSSL](lean/projects/OpenSSL.lean) | translated (proof in progress) |
| [rtmpdump](lean/projects/Rtmpdump.lean) | translated (proof in progress) |
| [zlib](lean/projects/Zlib.lean) | proved |
| [zstd](lean/projects/Zstd.lean) | translated (proof in progress) |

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
