import Zlib.Proof.Core.Litmus
import Zlib.Proof.Deflate.Init.Lifecycle
import Zlib.Proof.Core.InitRangeFrame
import Zlib.Proof.Core.EndRangeFrame
import Zlib.Proof.Clients.MiniZipFlush
import Zlib.Proof.Clients.MiniZipCallArg
import Zlib.Proof.Clients.MiniZipReader
import Zlib.Proof.Clients.MiniZipOffset
import Zlib.Proof.Clients.MiniZipGlobal
import Zlib.Proof.Clients.MiniZipUpperLinked
import Zlib.Proof.Clients.Contrib
import Zlib.Proof.Clients.Infcover
import Zlib.Proof.Clients.MiniZipFree
import Zlib.Proof.Core.ProgLookup
import Zlib.Proof.Core.ProgLookupAll
import Zlib.Proof.Core.ProgSpec
import Zlib.Proof.Zutil.Basic
import Zlib.Proof.Zutil.Alloc
import Zlib.Proof.Compress.Bound
import Zlib.Proof.Adler32.Basic
import Zlib.Proof.Crc32.Base
import Zlib.Proof.Crc32.Combine
import Zlib.Proof.Crc32.Basic
import Zlib.Proof.Inffast.Basic
import Zlib.Proof.Math.Inftrees
import Zlib.Proof.Math.Trees
import Zlib.Proof.Math.Gz
import Zlib.Proof.Core.Invariant
import Zlib.Proof.Core.VCGenBridge
import Zlib.Proof.Core.ZlibStructs
import Zlib.Proof.Core.LocalLift
import Zlib.Proof.Core.FrozenSpecs
import Zlib.Proof.Core.SymHeapBridge
import Zlib.Proof.Inflate.Reset
import Zlib.Proof.Libz.FinalTheorem
import Zlib.Proof.Libz.FinalLedger
import Zlib.Proof.Libz.Asm
import Zlib.Proof.Libz.AsmDeflate
import Zlib.Proof.Libz.AsmDeflate2
import Zlib.Proof.Libz.AsmGz
import Zlib.Proof.Libz.AsmGz2

/-!
# Top-Level Safety Proof Entrypoint for zlib (`Zlib.Proof`)

Aggregates the Wave 1 safety proofs (`Zutil`, `CompressBound`, `Adler32`,
`Crc32Combine`, `Crc32`), Phase 0 allocator/lookup infrastructure (`ProgLookupAll`,
`ZutilAlloc`), pure mathematical foundations (`Math.Inftrees`, `Math.Trees`,
`Math.Gz`), unified invariants (`Invariant`), and VCGen bridge (`VCGenBridge`)
for Waves 2–4, and the final theorem `Zlib.Proof.LibzAsm.libz_safety : Zlib.Spec.Goal.libz_safety`
(`LibzFinalTheorem`) with its import closure (the inflate, infback, deflate, gzread and gzwrite proof
chains) and the per-contract ledgers (`LibzAsm*`, `LibzFinalLedger`).
-/
