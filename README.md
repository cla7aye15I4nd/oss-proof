# oss-proof

Machine-checked proofs that open-source C libraries are memory safe, about the code that actually ships.

A library's C files are rewritten in a C-like language embedded in Lean 4. From that one source we get two things: C code that compiles to object files **byte-for-byte identical** to the library's own, and a mathematical model of the program, about which the safety theorem is proved.

| Library | Status |
| --- | --- |
| [zlib](lean/projects/Zlib.lean) | proved: all 86 public functions of `zlib.h` |
| [Example](lean/projects/Example.lean) | proved: two functions, the template for a new library |

What comes next is in [docs/ROADMAP.md](docs/ROADMAP.md).

## The zlib result

```lean
theorem Zlib.Proof.LibzAsm.libz_safety : Zlib.Spec.Goal.libz_safety
```

For each of the **86 public functions** of `zlib.h`, and for every caller that respects the function's documented contract:

- the call has no undefined behaviour (no out-of-bounds or use-after-free access, no invalid pointer arithmetic, no signed overflow, no uninitialised read);
- it terminates, given a bound on how much input `read` can deliver;
- it changes only the memory its contract allows, and leaks nothing.

The proof has no `sorry` and no extra axioms. It is checked by the Lean kernel and, independently, by [con-leche](https://github.com/leanprover/con-leche).

**What it does not say.** Nothing about compressed output being correct, only about safety. It covers the default allocator (`zalloc == NULL`) and single-threaded use, on x86-64 Linux (LP64). The exact trust assumptions are in [docs/SAFETY.md](docs/SAFETY.md).

**Which zlib.** Commit `617e19a8` of [madler/zlib](https://github.com/madler/zlib) plus [patches/zlib.patch](patches/zlib.patch): six small fixes (position overflows in `gzseek`, `gzread` and `gzwrite`, a negative `lseek` result in `gzoffset`, two bounds in `deflateBound`).

## Check it yourself

You need Git, Make, Clang and [elan](https://github.com/leanprover/elan) (which installs the Lean version in [lean-toolchain](lean-toolchain)).

```sh
git clone https://github.com/cla7aye15I4nd/oss-proof && cd oss-proof
make build && make check && make binary-equal
```

| Command | What it establishes |
| --- | --- |
| `make build` | Everything compiles, including the whole proof. Warnings are errors. Takes about two hours the first time. |
| `make check` | The 86 contracts match `zlib.h`; the trusted part stays small and contains no `sorry` or extra axiom; the whole proof replays in a fresh Lean kernel. |
| `make check-external` | con-leche, an independent checker, accepts the theorem and everything it depends on (about 64,000 declarations, 11 minutes). |
| `make binary-equal` | The C emitted from the Lean sources compiles to the same bytes as patched zlib: all 15 object files and `libz.a`. Add `MODE=pinned` for the exact CI compiler or `MODE=compcert` for CompCert. |

CI runs all four on every push ([ci.yml](.github/workflows/ci.yml)).

## What to read, and what not to

To know what has been proved you read about 11,000 lines. The other 570,000 are the proof; the machine reads those for you.

**Read this**

```
lean/projects/Zlib/Code/        zlib itself, one file per original file, same names:
  inflate.c.lean                  inflate.c, deflate.c, trees.c, gzread.c, ... (15 files)
  crc32.h.lean ...                the generated tables crc32.h, inffixed.h, trees.h
  abi.h.lean                      the struct and constant declarations of zlib's headers
lean/projects/Zlib/Contract.lean  zlib's contract words (alive stream, open gzFile, ...)
lean/projects/Zlib/Safety.lean    the statement: what "memory safe" means for the whole library
lean/framework/C99/             the C model the statement refers to (AST, Mem, Libc, Semantics,
                                EmitC) and the shared contract words (Spec: readable, writable, ...)
```

Each public function in `Code/` carries its contract (`requires` / `modifies` / `ensures`) right on its definition. A good first read: `inflateEnd` in [inflate.c.lean](lean/projects/Zlib/Code/inflate.c.lean), then the goal at the end of [Safety.lean](lean/projects/Zlib/Safety.lean).

**No need to read this**

```
lean/projects/Zlib/Proof/       the proof, by component; Libz/FinalTheorem.lean is the end result
lean/framework/C99/Proof/       the proof framework (verification-condition generator)
lean/framework/C99/DSL/         the C-like surface language
```

One line per public function, each checked by Lean, is in [FinalLedger.lean](lean/projects/Zlib/Proof/Libz/FinalLedger.lean) and the `Asm*.lean` files next to it.

**Tooling**

```
lakefile.toml                   build configuration and every pinned version ([pins])
patches/zlib.patch              the one patch applied to upstream zlib
lean/Main.lean                  the lean2c tool (prints the C, runs the audits): a list of projects
scripts/verify.sh               fetches and patches zlib, compares binaries, runs con-leche
docs/                           SAFETY.md (what is trusted), ARCHITECTURE.md (how it works), ROADMAP.md
```

## Verifying another library

`lean/framework/C99` is a library and knows nothing about any project: the C model, the C-like language, the contract vocabulary, the proof framework and the tooling. Each verified library is a project built on it, under `lean/projects/`.

[Example](lean/projects/Example.lean) is the smallest one: a two-function C file with contracts, a 50-line statement and a 370-line proof. It is the template for a new project, and every check above runs on it too. Steps: [docs/ARCHITECTURE.md](docs/ARCHITECTURE.md#6-adding-a-project). Another repository can also depend on this one with Lake and import `C99.DSL`, `C99.Spec`, `C99.Proof` and `C99.Tool`.

## What you have to trust

- The C model (2,238 lines) and the contract vocabulary (154 lines) in `lean/framework/C99/`, and zlib's statement (383 lines: `Contract.lean`, `Safety.lean`).
- The Lean kernel (cross-checked by con-leche).
- The C compiler: byte-identical object files show the Lean sources are zlib, not that Clang is correct.
- Three places where the model deliberately allows pointer arithmetic that strict C17 does not, listed in [docs/SAFETY.md](docs/SAFETY.md#3-manual-undefined-behavior-exceptions).

## License

zlib's license applies to the translated sources and the patch: [patches/ZLIB-LICENSE](patches/ZLIB-LICENSE).
