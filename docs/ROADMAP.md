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

Engines are interchangeable because of two things, not because of folders alone: statements never mention an engine, and every engine imports and exports function results in one engine-neutral form (a pre/postcondition pair over `WPTerm`), so a function proved with one engine can call a function proved with another. The first is enforced today. The second is feature 5 below.

These are libraries of their own today: `Machine`, `C99` (language, contract vocabulary, front end and lemmas) and `VCGen`. A model generation that changes only the language (section 3) keeps `Machine` and shares it with the old one.

Left open on purpose, because changing them later is cheap (no proof imports them): the configuration schema, the commands of the project tools, `C99.Tool`, the Makefile, the patch format.

## 2. Features, and where each is tried

zlib is not changed to try a feature. The test bed is **libpsl's `lookup_string_in_fixed_set.c`** (10 functions, parses a byte-encoded graph that may come from a file; proved twice in the draft on other engines, so a like-for-like comparison exists), plus small additions to the example where libpsl has nothing to exercise.

| # | What | Tried on | State |
| --- | --- | --- | --- |
| 1 | **A table per upstream** (URL, commit, patch, covered files), tool pins apart. | libpsl as the second upstream | done |
| 2 | **Build configurations.** One library may be built under several sets of macro definitions or for several targets (zlib has four such configurations in the draft). Each changes the preprocessed source, so each is its own translation and proof: a file's identity is (configuration, path), with code under `Code/@<configuration>/`. Flag sets that change only code generation (`-O2`, `-Os`, …) are not configurations and are not listed: the source being verified is the same. | needs a library built two ways | not started |
| 3 | **Every part builds and checks alone**: one tool per project, `make … P=<Name>`, one CI job per project, skipped when its content already passed. | all three projects | done |
| 4 | **A second proof engine**: separation logic with symbolic execution, generic over the judgement it proves so that the same proof text gives safety or total correctness, with one adequacy theorem to the public statement. A trial outside the repository (2026-11-30) proved the example's full statement with it: `fill` in 63 lines of body proof against 120. | the example, then libpsl's 10 functions | trial positive; not in the repository yet |
| 5 | **Engine-neutral function results**, so a function proved with one engine can call one proved with another: the call glue of `VCGen.Call` moves to `C99.Proof`, and every engine exports to and imports from `WPTerm`. | libpsl: some functions on each engine | not started |
| 6 | **Fixes for strict C17 as a second kind of patch.** libpsl's file forms pointers past its buffer before checking them (lines 72, 75, 79, 83 upstream); the strict statement cannot be proved until a one-line fix per site is in the project's patch. | libpsl | sites listed, patch not written |
| 7 | **Proof status on functions**: a registry of which function is proved by which theorem, internal functions included, outside the engines. | libpsl (2 public, 8 internal) | not started |
| 8 | **Composition.** `Component` (invariant, client frame, contracts) and "verified component": the statement template for any library; libpsl's and the example's `Safety.lean` are near copies today. | the example, with a small object that has state across calls | not started |
| 9 | **C-to-Lean translator**, replacing function bodies only and keeping contracts and proofs. | regenerate libpsl's file and compare with the hand translation | not started |
| 10 | **x86-64 assembly** as a second language on `Machine`, next to `C99`. | needs a project with assembly | not planned yet |
| 11 | **More of C** (`_Bool`, bit-fields, `offsetof`, alignment attributes, tentative definitions). | needs a project that uses them; then section 3 | not planned yet |

Decided for 11 already: a right shift of a negative signed value stays an arithmetic shift (implementation-defined in C17, defined by Clang and GCC; `deflatePrime` needs it), although the draft rejects it.

Not taken from the draft: its project skeletons, the translations of zlib's `contrib/`, `test/` and `examples/`, the agent work queue, and the Debian curl integration target.

## 3. Changing the C model

The model is what every theorem is about, so feature 11 is done as a new generation next to the old one, not in place:

1. The current tree moves to `lean/v1/`, unchanged and still passing every check.
2. The extended model is built in `lean/v2/`. It only adds constructs; what exists keeps its behaviour, and layouts of structs without bit-fields are proved unchanged.
3. zlib is re-checked on `v2`. When it passes, `v1` is deleted.

The version directories are scaffolding for the transition, not a permanent structure.
