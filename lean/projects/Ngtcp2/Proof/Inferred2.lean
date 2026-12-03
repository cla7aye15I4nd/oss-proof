import Ngtcp2.Proof.Inferred2.Acktr
import Ngtcp2.Proof.Inferred2.Balloc
import Ngtcp2.Proof.Inferred2.Bbr
import Ngtcp2.Proof.Inferred2.Cc
import Ngtcp2.Proof.Inferred2.Crypto
import Ngtcp2.Proof.Inferred2.Dcidtr
import Ngtcp2.Proof.Inferred2.Fmt
import Ngtcp2.Proof.Inferred2.FrameChain
import Ngtcp2.Proof.Inferred2.Gaptr
import Ngtcp2.Proof.Inferred2.Idtr
import Ngtcp2.Proof.Inferred2.Path
import Ngtcp2.Proof.Inferred2.Ppe
import Ngtcp2.Proof.Inferred2.Qlog
import Ngtcp2.Proof.Inferred2.Ratelim
import Ngtcp2.Proof.Inferred2.Rob
import Ngtcp2.Proof.Inferred2.Rst
import Ngtcp2.Proof.Inferred2.Rtb
import Ngtcp2.Proof.Inferred2.Settings
import Ngtcp2.Proof.Inferred2.Str
import Ngtcp2.Proof.Inferred2.Strm
import Ngtcp2.Proof.Inferred2.TransportParams
import Ngtcp2.Proof.Inferred2.Vec

/-!
# Ngtcp2: bodies that call functions

One module per translation unit: functions without a loop that call other functions. See
`SepLogic.PCM.AutoInfer` for what the theorems assume of the callees: the specification
inferred for the callee in `Ngtcp2/Proof/Inferred/`, or a precondition the callee is handed.
-/
