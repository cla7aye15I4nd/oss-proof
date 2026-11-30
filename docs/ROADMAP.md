# Roadmap

This repository started as the zlib proof. An earlier draft (`oss-proof-draft`) explored a broader design on a different C model: more of C, a C-to-Lean translator, composition across libraries, an x86-64 assembly model, but no library proved end to end. Its features move here one at a time, each validated on what is already proved here (zlib and the example). Its projects are not moved.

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

Engines are interchangeable because of two things, not because of folders alone: statements never mention an engine, and every engine imports and exports function results in one engine-neutral form (a pre/postcondition pair over `WPTerm`), so a function proved with one engine can call a function proved with another. The first is enforced today. The second is designed when a second engine is tried (feature 6).

These are libraries of their own today: `Machine`, `C99` (language, contract vocabulary, front end and lemmas) and `VCGen`. A model generation that changes only the language (section 3) keeps `Machine` and shares it with the old one.

Left open on purpose, because changing them later is cheap (no proof imports them): the `[pins]` schema, the name and commands of `lean2c`, `C99.Tool`, the Makefile, the patch format.

## 2. Features, in order

| # | What | Touches the C model | Accepted when |
| --- | --- | --- | --- |
| 1 | **Build groups.** A file's identity is (group, path): a group is a named set of compiler flags and a target. Two kinds. A group that leaves the preprocessed source unchanged (`-O2`, `-Os`, no `-fPIC`, stack protector, a newer x86-64 level) reuses the same Lean file and the same proof, and only adds a comparison. A group that changes it (other `-D` options, another ABI) is a different translation and gets its own code files under `Code/@<group>/`. | no | the groups of the first kind are listed in the configuration and each passes `make binary-equal` for zlib (a trial run on seven flag sets already matched 15/15) |
| 2 | **C-to-Lean translator**, emitting this repository's language. On regeneration it replaces function bodies only and keeps signatures, contracts and proofs, then checks that the kept file equals the generated one. Its use here: when upstream zlib moves, it says which function bodies changed, hence which proofs to redo. | no | it regenerates zlib's 15 files and their objects are byte-identical |
| 3 | **zlib under strict C17**: guard the known `p + 0` sites in the patch, turn `allowAddZeroAny` and `allowNullDiffNull` off, re-check the proof; each failing proof names an unlisted site ([SAFETY.md](SAFETY.md#3-manual-undefined-behavior-exceptions)). With it, the draft's two kinds of patch: fixes for real harm, and fixes for strict C17 only. | no | zlib's theorem holds with the two flags off and the register is complete by construction |
| 4 | **Composition.** `Component` (invariant, client frame, contracts) and "verified component" are zlib's statement with the zlib-specific parts as fields; it is also the missing statement template for a library with state across calls. | no | zlib's theorem implies that the zlib component is verified, with no new hypothesis; the example's statement is an instance |
| 5 | **Proof status on functions**: a registry of which function is proved by which theorem, internal functions included, and a command that lists it. It lives outside the engines; each engine says how to recognise its own theorems. | no | the list for zlib shows all 86 public functions, checked against the ledger |
| 6 | **A second proof engine**: the draft's separation logic, as a library next to `VCGen`. Its own report: 816 lines for one file against 5,046 on the older engine. | no | the example's two functions are proved with it, and one zlib function is clearly shorter than its current proof; otherwise it is not brought in |
| 7 | **Pins for several libraries**: one table per upstream (URL, commit, patch), tool pins apart; the patched tree's hash is pinned and checked. | no | when a second upstream is added |
| 8 | **x86-64 assembly model** as a framework library next to `C99`, sharing its memory; an assembly function is a contract plus an external-call handler for C. | no | when a library with assembly in its build is added |
| 9 | **More of C.** With semantics in the draft: `_Bool`, bit-fields (struct layout in bits), `offsetof`, struct alignment attributes, tentative definitions. Printed but with no semantics there: floating point, `_Atomic`, `__int128`, vectors, statement expressions, compound literals, inline assembly. | yes | when a library needs it; then zlib's whole proof is re-checked on the extended model (section 3) |

Decided for 9 already: a right shift of a negative signed value stays an arithmetic shift (implementation-defined in C17, defined by Clang and GCC; `deflatePrime` needs it), although the draft rejects it.

Not taken from the draft: its project skeletons, the translations of zlib's `contrib/`, `test/` and `examples/`, the agent work queue, and the Debian curl integration target.

## 3. Changing the C model

The model is what every theorem is about, so feature 9 is done as a new generation next to the old one, not in place:

1. The current tree moves to `lean/v1/`, unchanged and still passing every check.
2. The extended model is built in `lean/v2/`. It only adds constructs; what exists keeps its behaviour, and layouts of structs without bit-fields are proved unchanged.
3. zlib is re-checked on `v2`. When it passes, `v1` is deleted.

The version directories are scaffolding for the transition, not a permanent structure.
