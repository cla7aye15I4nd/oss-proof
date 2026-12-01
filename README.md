# oss-proof

Machine-checked proofs that open-source C libraries are memory safe, about the code that actually ships.

A library's C files are rewritten in a C-like language embedded in Lean 4. From that one source we get two things: C code that compiles to object files **byte-for-byte identical** to the library's own, and a model of the program, about which safety is proved: every public function, called as its contract allows, has no undefined behaviour, terminates, changes only the memory its contract names, and leaks nothing.

| Library | Status |
| --- | --- |
| [Example](lean/projects/Example.lean) | proved: two functions, the template for a new library |
| [libpsl](lean/projects/Libpsl.lean) | **Translated.** Both archive members (62 library functions) match the pinned x86-64 Linux `-Druntime=no` build under Clang and CompCert. The [lookup-unit theorem](lean/projects/Libpsl/Proof/LookupFile.lean) covers its two entry points. The whole-library theorem is open. |
| [nghttp3](lean/projects/Nghttp3.lean) | [Version query proved](lean/projects/Nghttp3/Safety.lean), 1 of 32 static-library source files in the scalar v1.19.0 build. |
| [zlib](lean/projects/Zlib.lean) | proved: all 86 public functions |

Proofs have no `sorry` and no extra axioms. They are checked by the Lean kernel and, independently, by [con-leche](https://github.com/leanprover/con-leche).

## Check it yourself

You need Git, Make, Clang and [elan](https://github.com/leanprover/elan). The nghttp3 object comparison also uses CMake.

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

## Where things are

```
lean/framework/Machine/    what programs run on: integers, memory, the OS and libc model
lean/framework/C99/        the language: C syntax and semantics, C-like language, contracts
lean/framework/VCGen/      verification condition generation
lean/framework/SepLogic/   Hoare and separation-logic proof rules
lean/projects/<Name>/      one verified library each
  Code/<file>.c.lean         its C files, same names, contracts written on the functions
  Contract.lean, Safety.lean what is proved about it
  Proof/                     the proof; the machine reads it for you
lakefile.toml              build configuration and every pinned version
patches/                   one patch per library
```

To know what was proved about a library, read its `Code/`, `Contract.lean` and `Safety.lean`, and the model in the framework.

- [docs/SAFETY.md](docs/SAFETY.md): the exact claim and what you have to trust
- [docs/ARCHITECTURE.md](docs/ARCHITECTURE.md): how it works, and how to [add a library](docs/ARCHITECTURE.md#6-adding-a-project)
- [docs/ROADMAP.md](docs/ROADMAP.md): what comes next

## License

Each library's own license applies to its translated sources and its patch ([zlib](patches/ZLIB-LICENSE), [libpsl](patches/LIBPSL-LICENSE), [nghttp3](patches/NGHTTP3-LICENSE)).
