import VCGen.Core
import VCGen.LibcSpecsTests
import VCGen.LocalBuf
import VCGen.StructAt
import VCGen.LocalEffect
import VCGen.SymHeap
import VCGen.Call
import VCGen.ParamSpill
import VCGen.ParamSpillCall

/-!
# The Verification-Condition Engine (`VCGen`)

A proof engine for programs in the `C99` model: a functional verification-condition generator
(`VCGen.Core`), proved sound against `C99.Sem` through `C99.Proof.WPTerm`, with local-buffer,
struct and symbolic-heap predicates and the bridge from a discharged function VC to the safety
of a call from `C99.Spec.callState` (`VCGen.Call`). It depends on the model and its lemmas; the
model, the contract vocabulary and the surface language do not depend on it.
-/
