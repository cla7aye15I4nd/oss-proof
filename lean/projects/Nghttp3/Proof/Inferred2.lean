import Nghttp3.Proof.Inferred2.LibConn
import Nghttp3.Proof.Inferred2.LibFrame
import Nghttp3.Proof.Inferred2.LibGaptr
import Nghttp3.Proof.Inferred2.LibHttp
import Nghttp3.Proof.Inferred2.LibKsl
import Nghttp3.Proof.Inferred2.LibQpack
import Nghttp3.Proof.Inferred2.LibTnode

/-!
# Nghttp3: bodies that call functions

One module per translation unit: functions without a loop that call other functions. See
`SepLogic.PCM.AutoInfer` for what the theorems assume of the callees: the specification
inferred for the callee in `Nghttp3/Proof/Inferred/`, or a precondition the callee is handed.
-/
