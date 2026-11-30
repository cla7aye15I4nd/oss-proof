# oss-proof engineering and verification

## Work on a project

Build the shared C and x86-64 framework with `make build`. For the migrated whole-library example, run `make check-zlib zlib-fidelity`. Its declared model, source tree, contracts and theorem are documented together. [zlib example](examples/zlib/README.md)

For the shared-model projects, run `make agent-next` and `make agent-status`. To take a configured C translation through generation and object comparison, use `python3 -IB scripts/agent-work.py work --agent <your-name>`. For manual work, use `claim --agent <your-name>` and retain the returned lease token. [Work queue](docs/AGENT-WORK.md)

## Verification target

Each open-source library owns its translation, contracts and safety theorem. Define the target and its caller obligations precisely. Keep unresolved function and environment assumptions visible. For strict C17 targets, memory safety includes freedom from undefined behaviour and data races. For a linked target, include every dependency it executes, including verified dynamically loaded modules. Record the CPU, compiler, OS and libc assumptions and the exact patched sources. Use object equality to check each translated unit. Report source coverage and proof coverage independently.

## Repository layout

- Shared C and x86-64 models, ownership predicates and composition theorems live under `lean/framework/`.
- Each project in the shared Lake workspace owns `lean/projects/<Project>/Code/`, `Proofs/` and `Safety.lean`. Put the contract beside its function body, and register the upstream-relative path in the Code index. `lean/Main.lean` audits the integrated examples.
- Source identities and patches live in `projects/sources.toml`. Query them with `make pins` or `python3 -IB scripts/upstreams.py pin <project>`. Integration-specific build flags belong in `profiles/`. Keep acquisition metadata outside Lean.
- Independent Lake packages can declare a theorem in `project.toml` and use `make check-project PROJECT=<directory>`. The migrated zlib example retains the C model its original theorem uses. Keep its guarantees distinct from the strict shared-model port.
- Keep build outputs, upstream clones and interpreter caches out of Git. Preserve checked proofs when reorganizing source modules.

## 2. Two Patch Files Per Project (`[PATCH 1/X]`)

- Every upstream repository that requires safety fixes gets at most **two** patch files, one per kind of fix:
  - `patches/<project>.patch` (`patchFile`) — **real-harm** fixes: on the pinned x86-64 default build some input makes the machine behaviour differ from the intended semantics (invalid memory access, a wrong value that is then used, a crash).
  - `patches/<project>-strict.patch` (`strictPatchFile`) — **strict-C17** fixes: UB by the letter of the standard with no machine-level effect on that build (an out-of-bounds pointer that is formed but never dereferenced, `NULL ± 0`, `NULL - NULL`, a call through an incompatible function-pointer type, a misaligned scalar access).
  - When in doubt, a fix goes in `patches/<project>.patch`.
- Each file MUST be a `git format-patch -n --stdout` mbox series (`[PATCH 1/X]` .. `[PATCH X/X]`, one commit per logical fix, in the style of `patches/zlib.patch`). `patches/<project>.patch` applies with a single `git am` on the pinned commit in `projects/sources.toml`; `patches/<project>-strict.patch` applies with a single `git am` on top of it (or on the pinned commit when the project has no `patches/<project>.patch`).
- All generated patches MUST use `From: oss-proof <noreply@example.invalid>` as the author identity.
- A project without fixes of a kind has `patchFile := none` / `strictPatchFile := none` and no such file in `patches/`.

## 3. TCB Isolation, Budgets & Hygiene

- Core TCB files (`lean/framework/C99/AST.lean`, `Mem.lean`, `Libc.lean`, `Semantics.lean`, `EmitC.lean`, `C99.lean`, `C99/DSL/Contract.lean`, `lean/framework/X86_64/AST.lean`, `Semantics.lean`, `ABI.lean`, `EmitAsm.lean`, `X86_64.lean`) MUST remain 100% application-agnostic: zero project/library identifiers (`curl`, `openssl`, `OPENSSL`, `zlib`, `ZLIB`, `brotli`, `zstd`, `nghttp2`, `nghttp3`, `ngtcp2`, `libpsl`, `libidn2`, `libssh2`, `librtmp`, `krb5`, `openldap`) and zero imports from any project library (`Curl.*`, `Zlib.*`, `OpenSSL.*`, `Brotli.*`, `Zstd.*`, `Nghttp2.*`, `Nghttp3.*`, `Ngtcp2.*`, `Libpsl.*`, `Libidn2.*`, `Libssh2.*`, `Rtmpdump.*`, `Krb5.*`, `OpenLDAP.*`).
- Every project is a peer library directly under `lean/projects/` (`lean/projects/Zlib/`, `lean/projects/OpenSSL/`, `lean/projects/Curl/`, …) with its own theorem `<project>_safety`; no project directory is nested under another, and `curl_cli_safety` is one target among them.
- Every library the target links or can load at run time is imported as source, pinned in `projects/sources.toml`, and verified; a library is never represented by assumed specs. The only exceptions are glibc and the kernel, which are covered by the trusted libc/OS model.
- Enforce LOC limits in `make check-tcb`: Core C99 TCB ≤ 3,000 LOC, Core X86_64 TCB ≤ 800 LOC, audited ownership, composition and target modules together ≤ 600 LOC.
- **Zero `sorry`** and **zero custom `axiom`** anywhere under `lean/` (`propext`, `Classical.choice`, `Quot.sound` only).
- **Strict UB Policy**: `C99.Policy.strictC17` sets `{ allowAddZeroAny := false, allowNullDiffNull := false }`. Any future exception must be justified and recorded in [`docs/SAFETY.md`](./docs/SAFETY.md).

## 4. Required Verification Checks

For changes to the shared-model projects, run the following checks. For the whole-library zlib package also run `make check-zlib zlib-fidelity`.
1. `make build build-examples` (`lake build --wfail ...`)
2. `make asm-equal` (and C `.o` byte-identity checks as C TUs are added)
3. `make check-tcb`
4. `make check-kernel` (`leanchecker --fresh`)
5. `git am patches/<project>.patch` then `git am patches/<project>-strict.patch` on clean upstream clones for any added/edited `.patch` file.
