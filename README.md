# oss-proof

Machine-checked proofs that open-source C libraries are memory safe, about the code that actually ships.

Each library is written in a C-like language embedded in Lean 4. It emits C that compiles to object files **byte-for-byte identical** to the upstream build. For zlib, the model proves that calls satisfying the public contracts avoid undefined behaviour. On return they preserve memory outside the allowed writes and account for every new heap allocation. Termination is also proved when the OS read budget is finite.

| Library | Status |
| --- | --- |
| [Example](lean/projects/Example.lean) | proved: two functions, the template for a new library |
| [libpsl](lean/projects/Libpsl.lean) | **not proved yet.** One file (`lookup_string_in_fixed_set.c`) translated, byte-identical, statement written |
| [zlib](lean/projects/Zlib.lean) | proved: all 86 public functions under their contracts |
| [zlib examples, tests and contrib](lean/projects/Zlib/Clients.lean) | translated for x86-64 Linux: all 9 example C files, 3 test C files and 13 contrib C files, including the MiniZip library and its programs |

Proofs have no `sorry` and no extra axioms. They are checked by the Lean kernel and, independently, by [con-leche](https://github.com/leanprover/con-leche).

## Check it yourself

You need Git, Make, Clang and [elan](https://github.com/leanprover/elan).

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

For zlib, `make binary-equal P=Zlib MODE=pinned` also checks each client object and its original function names against the release sources. It also compares the separate `-DTEST` object for [the zran index example](lean/projects/Zlib/Code/@test/examples/zran.c.lean). For the MiniZip writer and reader, it compiles layout assertions against the upstream and emitted C. The checks cover the size and alignment of five structures and the offset and size of all 70 fields. `scripts/verify.sh client-reference [dest]` extracts the pinned examples, tests and Linux contrib sources with their headers, build files, licenses and fixtures. The export includes Ada, C++, Pascal, x86 assembly and the Linux-x64 NuGet packaging recipe.

Lean checks lookup of each client function in its translation unit. For each MiniZip executable, it also checks that the client and libz functions resolve together. It proves safe initialization of the embedded reader and writer streams, and safe execution of the internal output flush after successful writer initialization.

Whole-program proofs remain open. The upstream `test/infcover.c` installs its own `mem_alloc` and `mem_free` callbacks. That configuration runs on Linux, while the public libz initialization proof currently requires the default allocators. MiniZip reads and writes archive data through stdio. The MiniZip writer uses `setjmp` and `longjmp` for allocation failure, and puff uses them when it runs out of input. Those calls need execution rules in the model. On x86-64 Linux, `make check P=Zlib` also runs the translated command-line examples against the emitted library, including `gzappend` on a gzip member whose last block ends mid-byte, `gzlog` across multiple opens and `zran` extracting data from a gzip file.

## Where things are

```
lean/framework/Machine/    what programs run on: integers, memory, the OS and libc model
lean/framework/C99/        the language: C syntax and semantics, C-like language, contracts
lean/framework/VCGen/      the proof engine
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

Each library's own license applies to its translated sources and its patch ([zlib](patches/ZLIB-LICENSE), [libpsl](patches/LIBPSL-LICENSE)).
