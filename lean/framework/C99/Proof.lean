import C99.Proof.Mem
import C99.Proof.WP
import C99.Proof.VCGen
import C99.Proof.LocalBuf
import C99.Proof.StructAt
import C99.Proof.LocalEffect
import C99.Proof.SymHeap
import C99.Proof.Call

/-!
# Generic `C99` Safety Proof Infrastructure (`C99.Proof`)

Umbrella module importing memory/representation lemmas (`C99.Proof.Mem`),
terminating weakest-precondition rules (`C99.Proof.WP`), and the verified
functional CPS VCGen framework (`C99.Proof.VCGen`), and the bridge from a discharged
function VC to the safety of a call from `C99.Spec.callState` (`C99.Proof.Call`).
-/
