# zlib-lean

A machine-checked proof that zlib is memory safe, about the code that actually ships.

zlib's 15 C files are rewritten in a C-like language embedded in Lean 4. From that one source we get two things: C code that compiles to object files **byte-for-byte identical** to zlib's own, and a mathematical model of the program, about which the safety theorem is proved.

## The result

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
git clone https://github.com/cla7aye15I4nd/zlib-lean && cd zlib-lean
make build && make check && make binary-equal
```

| Command | What it establishes |
| --- | --- |
| `make build` | Everything compiles, including the whole proof. Warnings are errors. Takes about two hours the first time. |
| `make check` | The 86 contracts match `zlib.h`; the trusted part stays small and contains no `sorry` or extra axiom; the whole proof replays in a fresh Lean kernel. |
| `make check-external` | con-leche, an independent checker, accepts the theorem and everything it depends on (about 64,000 declarations, 11 minutes). |
| `make binary-equal` | The C emitted from the Lean sources compiles to the same bytes as patched zlib: all 15 object files and `libz.a`. Add `MODE=pinned` for the exact CI compiler or `MODE=compcert` for CompCert. |

CI runs all four on every push ([ci.yml](.github/workflows/ci.yml)).

## Where things are

```
lakefile.toml      build configuration and every pinned version ([pins])
patches/           the one patch applied to upstream zlib
lean/C99/          the C model: syntax, memory, semantics, C printer (trusted, 2,238 lines)
lean/C99/DSL/      the C-like surface language
lean/C99/Proof/    the proof framework (verification-condition generator)
lean/Zlib/*.lean   zlib itself, one file per C file, each public function with its contract
lean/Zlib/Spec/    the statement of the theorem (trusted, 493 lines)
lean/Zlib/Proof/   the proof, by component; Libz/FinalTheorem.lean is the end result
lean/Main.lean     the lean2c tool: emits C, runs the audits
scripts/verify.sh  rebuilds patched zlib and compares binaries
docs/              SAFETY.md (what is trusted), ARCHITECTURE.md (how it works)
```

A good first read is one function with its contract, for example `inflateEnd` in [lean/Zlib/Inflate.lean](lean/Zlib/Inflate.lean), then the goal in [lean/Zlib/Spec/Safety.lean](lean/Zlib/Spec/Safety.lean#L179), then the per-function ledger in [lean/Zlib/Proof/Libz/FinalLedger.lean](lean/Zlib/Proof/Libz/FinalLedger.lean).

## What you have to trust

- The 2,238-line C model in `lean/C99/` and the 493-line statement in `lean/Zlib/Spec/`.
- The Lean kernel (cross-checked by con-leche).
- The C compiler: byte-identical object files show the Lean sources are zlib, not that Clang is correct.
- Three places where the model deliberately allows pointer arithmetic that strict C17 does not, listed in [docs/SAFETY.md](docs/SAFETY.md#3-manual-undefined-behavior-exceptions).

## License

zlib's license applies to the translated sources and the patch: [patches/ZLIB-LICENSE](patches/ZLIB-LICENSE).
