# oss-proof architecture

## Overview

The C99 and x86-64 libraries share a Lean memory model. The current cross-language proof covers a C caller of OpenSSL’s `OPENSSL_cleanse`. The whole-program memory-safety target and later milestones are tracked in the [roadmap](ROADMAP.md).

## 1. Dual TCB Sharing `C99.Mem`

Instead of bridging two incompatible memory models, [`X86_64.Semantics`](../lean/framework/X86_64/Semantics.lean) executes directly over `C99.Mem` ([`lean/framework/C99/Mem.lean`](../lean/framework/C99/Mem.lean)):

- **Register Provenance**: `X86_64.AsmVal` distinguishes `.undef`, 64-bit integers `.int (v : BitVec 64)`, provenance-tracked pointers `.ptr (b : C99.BlockId) (off : Int64)`, and `.retSentinel` (`%rsp` return sentinel).
- **Shared Byte Store**: Both `C99.Sem.Step` and `X86_64.Sem.stepDet` read and write the same `C99.Block` map (`m.readBytes`, `m.writeBytes`), with identical LP64 little-endian integer encoding (`Mem.encodeInt` / `Mem.decodeInt`) and pointer-fragment tracking.
- **Zero-Overhead Isolation**: Core `C99` does not import `X86_64` (`Main.lean` verifies this via kernel transitive-import checks). Core `X86_64` imports only `C99.AST`, `C99.Mem`, and `C99.Semantics`.

## 2. System V AMD64 ABI Bridge (`X86_64.ABI`)

[`lean/framework/X86_64/ABI.lean`](../lean/framework/X86_64/ABI.lean) lifts `X86_64.AsmProg` routines into `C99.Sem.ExtHandler`:

- `bindSysvArgs` maps `C99.Val` arguments into `%rdi`, `%rsi`, `%rdx`, `%rcx`, `%r8`, `%r9` (`Reg64.sysvArgs`) using `cValToAsmVal`.
- `initRegFileValid` quantifies universally over valid callee-saved register assignments (`%rbx`, `%rbp`, `%r12`–`%r15`) and fixes `%rsp = .retSentinel`.
- `AsmExtOk` requires every valid initial callee-saved state to terminate deterministically via `AsmStar` in `.returned rv m'` with preserved `%rsp`, preserved callee-saved registers, and `asmValToCVal retTy rv = some ret`.
- `asmExt prog sigs fallback` dispatches symbols in `prog.fns` to `AsmExtOk` (or `.ub` when unverified) and delegates all other external symbols to `fallback` (such as `C99.Libc.ExtStep`).
- `X86_64.Proof.asmExt_safe_of_contract` proves that any `AsmContractSafe` routine produces a valid `.ok` transition satisfying its `AsmContract.post` and never triggers `.ub`.

## 3. Compositional Multi-Library & Mixed-ISA Verification (`Spec`)

- [`Spec.Memory`](../lean/framework/C99/Ownership.lean): defines `BlockSet`, `DisjointSets`, `UnionSets`, `Readable`, `Writable`, `TypedCell`, `CString`, `SafeFmtString`, `FramePreserved`, and `NoHeapLeak`.
- [`Spec.Component`](../lean/framework/C99/Component.lean): packages each library (`zlib`, `libcurl`, `openssl`, etc.) with an abstract `View`, invariant `Inv`, `ClientFrame`, and `FnContract View` list (`ComponentVerified`).
- [`Spec.Compose`](../lean/framework/C99/Composition.lean):
  - `compose_two_components`: combines two `ComponentVerified` libraries with disjoint owned `BlockSet`s into `JointInv` while preserving `NoHeapLeak`.
  - [`compose_c_and_asm`](../lean/framework/X86_64/Composition.lean): lifts a list of verified `AsmContractSafe` assembly contracts into `X86_64.ABI.asmExt` without introducing UB and without altering fallback behavior for non-assembly symbols.
- [Curl.Target](../lean/projects/Curl/Target.lean) defines the curl CLI theorem statement. The source catalog and Debian integration profile live in [projects/sources.toml](../projects/sources.toml) and [profiles/curl-debian.toml](../profiles/curl-debian.toml).
- [The zlib example](../examples/zlib/README.md) is an independent Lake package with a whole-library theorem under its preserved C semantics.

## 4. Concrete Wave 0 Vertical Slice

[`OpenSSL.Cleanse`](../lean/projects/OpenSSL/Code/crypto/Cleanse.lean) encodes `OPENSSL_cleanse` from pinned OpenSSL (`d94024ffc7e726566a6255228ad0a7de4cfc956d`, `crypto/x86_64cpuid.pl`), [`CleanseProof`](../lean/projects/OpenSSL/Proofs/Cleanse.lean) proves `openssl_cleanse_contract_safe` for all lengths and alignments, and [`Curl.Smoke.CleanseCallerProof`](../lean/projects/Curl/Proofs/Smoke/CleanseCaller.lean) proves `curl_secure_zero_safe_and_terminates` end-to-end across the C99 → System V ABI → x86-64 boundary.
