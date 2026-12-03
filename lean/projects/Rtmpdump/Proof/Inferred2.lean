import Rtmpdump.Proof.Inferred2.Amf
import Rtmpdump.Proof.Inferred2.Rtmp

/-!
# Rtmpdump: bodies that call functions

One module per translation unit: functions without a loop that call other functions. See
`SepLogic.PCM.AutoInfer` for what the theorems assume of the callees: the specification
inferred for the callee in `Rtmpdump/Proof/Inferred/`, or a precondition the callee is handed.
-/
