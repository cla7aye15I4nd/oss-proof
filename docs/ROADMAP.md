# Roadmap

This repository started as the zlib proof. An earlier draft (`oss-proof-draft`) explored a broader design on a different C model: more of C, a C-to-Lean translator, composition across libraries, an x86-64 assembly model, but no library proved end to end. Its parts move here one at a time.

**The rule.** A part enters `main` only when `make build`, `make check`, `make check-external` and `make binary-equal` still pass, zlib's theorem included. Parts that do not touch the C model come first; they cannot invalidate a proof.

| # | What | Touches the C model | Accepted when | Status |
| --- | --- | --- | --- | --- |
| 1 | **Pins for several libraries.** One entry per upstream in `[pins]`, one patch per library. | no | a second library is fetched, patched and compared by `scripts/verify.sh` | not started |
| 2 | **x86-64 assembly model** as a second framework library, next to `C99`. | no | it builds with warnings as errors and its emitted assembly reassembles to identical bytes | not started |
| 3 | **Composition.** A library exposes its theorem as a component; a program linking several components is safe if each is. | no | zlib's theorem is restated as the first component, with no new hypothesis | not started |
| 4 | **Proof status on functions.** Each function is marked proved or not, and a command lists them. | no | the list for zlib shows all 86 public functions proved, checked against the ledger | not started |
| 5 | **C-to-Lean translator**, emitting this repository's C-like language. | no | it regenerates zlib's 15 files and their objects are byte-identical | not started |
| 6 | **More of C**: `_Bool`, struct alignment attributes, bit-fields first; then what the next library needs. | yes | zlib's whole proof is re-checked on the extended model (see below) | not started |
| 7 | **The next libraries**, smallest first: `OPENSSL_cleanse`, libpsl's lookup, then curl. | by need | each has contracts, a statement, a proof and byte-identical objects, like `Example` | not started |

Open questions, to be answered by trying them on one zlib function before any larger move:

- **The draft's proof automation** (a Hoare-style layer over the semantics). Worth porting only if it makes a real proof here clearly shorter.
- **zlib under strict C17.** Today the zlib theorem allows `p + 0` on a null, uninitialised or stale pointer and `NULL - NULL`, at any site; three such sites are known ([SAFETY.md](SAFETY.md#3-manual-undefined-behavior-exceptions)), and that list is not proved complete. The way to close this: guard the known sites in the source (`if (n) p += n;`, one line each, in the patch), turn the two flags off, and re-check the whole proof. Each proof that fails names a site nobody listed. The third flag (reading uninitialised `unsigned short` entries in `slide_hash`) is a separate question: for heap memory this is an unspecified value in C17, not undefined behaviour, so it may stay. Cost unknown until tried: it depends on how many proofs used the permissive rule where a strict argument existed.

## Changing the C model

The model is what every theorem is about, so step 6 is done as a new generation next to the old one, not in place:

1. The current tree moves to `lean/v1/`, unchanged and still passing every check.
2. The extended model is built in `lean/v2/`. It only adds constructs; what exists keeps its behaviour, and layouts of structs without bit-fields are proved unchanged.
3. zlib is re-checked on `v2`. When it passes, `v1` is deleted.

The version directories are scaffolding for the transition, not a permanent structure.
