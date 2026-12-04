# oss-proof

Machine-checked proofs that open-source C libraries are memory safe, about the code that actually ships.

A library's C files are rewritten in a C-like language embedded in Lean 4. The same source emits C that compiles to object files **byte-for-byte identical** to the library's own and defines the execution model used in the proof. For calls covered by a safety theorem, its hypotheses rule out undefined behaviour on every modeled execution. Each project states what holds when a call returns. For zlib, a finite OS read budget also guarantees that at least one execution returns. [Safety guarantees and assumptions](docs/SAFETY.md)

What is proved today:

- **[zlib](lean/projects/Zlib.lean)**: the goal `Zlib.Spec.Goal.libz_safety` covers all 86 documented functions of `zlib.h`, over the 15 files of the static library. [The claim and its limits](docs/SAFETY.md#1-what-is-proved)
- **[libpsl](lean/projects/Libpsl.lean)**: the goal `Libpsl.Spec.Goal.libpsl_safety` covers the 22 exported functions of `src/psl.c`, the two entry points of the lookup unit, and interleavings of the eight reader functions. It assumes contracts for the libc functions the library calls, and it does not claim that an API call returns or that it leaves no heap block allocated. [The claim and its limits](docs/SAFETY.md#libpsl-formal-safety-goals)
- **The other 13 libraries** under `lean/projects/` are translated, in part or in full, and each has a theorem about some of its functions. None is proved as a whole. [The table](docs/ROADMAP.md#3-the-libraries) counts the translated files and the contracts each theorem covers.

[Example](lean/projects/Example.lean) is the minimal template. Known defects of the repository are listed in [docs/ISSUES.md](docs/ISSUES.md).

Proofs have no `sorry` and no extra axioms. They are checked by the Lean kernel and, independently, by [con-leche](https://github.com/leanprover/con-leche).

## Check it yourself

You need Git, Make, Clang, CMake and [elan](https://github.com/leanprover/elan).
The libpsl fidelity check uses Meson, Ninja and Python 3 (two inline programs in `scripts/verify.sh`). The GNU libunistring fidelity check uses the pinned x86-64 Ubuntu 24.04 Clang 18 build with
Autoconf, Automake, gperf, Libtool and Texinfo.

```sh
git clone https://github.com/cla7aye15I4nd/oss-proof && cd oss-proof
make build && make check && make binary-equal
```

| Command | What it establishes |
| --- | --- |
| `make build` | Everything compiles, proofs included. Warnings are errors. About three hours the first time. |
| `make check` | For each project: the trusted part stays within its size limits, with no `sorry` or extra axiom; its theorem states the goal its tool names; the theorem and everything it depends on replay in a fresh Lean kernel. For zlib, contracts match the public header. |
| `make check-external` | con-leche, an independent checker, accepts each project's theorem and everything it depends on. |
| `make binary-equal` | The C printed from the Lean sources compiles to the same bytes as the original library's object files. |

Each part can be built and checked alone: `make framework`, or any command above with `P=Example` (a few minutes) or `P=Zlib`.

The [roadmap](docs/ROADMAP.md#3-the-libraries) lists the 15 libraries in scope. Each has an immutable
commit in `lakefile.toml`. For every library whose full static library is still unproved,
a scheduled workflow ([upstream-diff.yml](.github/workflows/upstream-diff.yml)) checks that
commit against the **upstream default branch** once a day; it can also be started by hand, and
it does not run on pull requests or pushes. Run `cargo run --release --manifest-path tools/Cargo.toml -- upstream-diff --report build/upstream-diff` with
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
patches/                   one patch per library, and the libraries' license texts
scripts/verify.sh          the binary comparison, the reference builds and the independent checker
tools/                     the Rust tool `oss-proof` (`cargo run --release --manifest-path tools/Cargo.toml -- <subcommand>`):
                           c2lean, compression-objects, proof-driver, shard-translation, symbol-audit,
                           translate, translate-batch, ub-audit, upstream-diff
```

To know what was proved about a library, read its `Code/`, `Contract.lean` and `Safety.lean`, and the model in the framework. The goal its theorem proves is the one named in its `Tool.lean`.

- [docs/SAFETY.md](docs/SAFETY.md): the exact claim, what is trusted, Pragmatic Systems-C / ISO C2y patch policy, and public specification quality rules
- [docs/ARCHITECTURE.md](docs/ARCHITECTURE.md): how the framework works (including `SepLogic.PCM`), and how to [add a library](docs/ARCHITECTURE.md#6-adding-a-project)
- [docs/ROADMAP.md](docs/ROADMAP.md): framework features, and for each library what is translated and what its theorem covers
- [docs/TRANSLATION.md](docs/TRANSLATION.md): sharded batch translation, caching, and object coverage reports
- [docs/PROOF_DRIVER.md](docs/PROOF_DRIVER.md): the `proof-driver` subcommand of the Rust tool
- [docs/NGHTTP3.md](docs/NGHTTP3.md): scope and proof order for nghttp3
- [docs/PATCHES.md](docs/PATCHES.md): the patch register: one row per item of `patches/<lib>.patch`, its class against the patch policy, and what is done with it
- [docs/ISSUES.md](docs/ISSUES.md): the register of open issues, and the order in which they are resolved

## License

Each library's own license applies to its translated sources and its patch ([Brotli](patches/BROTLI-LICENSE), [curl](patches/CURL-LICENSE), [MIT Kerberos 5](patches/KRB5-LICENSE), [GNU libidn2](patches/LIBIDN2-LICENSE) and [GPL](patches/LIBIDN2-GPL-LICENSE), [libpsl](patches/LIBPSL-LICENSE), [libssh2](patches/LIBSSH2-LICENSE), [GNU libunistring](patches/LIBUNISTRING-LICENSE) and [GPL](patches/LIBUNISTRING-GPL-LICENSE), [nghttp2](patches/NGHTTP2-LICENSE), [nghttp3](patches/NGHTTP3-LICENSE), [ngtcp2](patches/NGTCP2-LICENSE), [OpenLDAP](patches/OPENLDAP-LICENSE), [OpenSSL](patches/OPENSSL-LICENSE), [rtmpdump](patches/RTMPDUMP-LICENSE), [zlib](patches/ZLIB-LICENSE), [zstd](patches/ZSTD-LICENSE)).
