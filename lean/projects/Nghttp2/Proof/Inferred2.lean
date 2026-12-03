import Nghttp2.Proof.Inferred2.LibBuf
import Nghttp2.Proof.Inferred2.LibExtpri
import Nghttp2.Proof.Inferred2.LibFrame
import Nghttp2.Proof.Inferred2.LibHd
import Nghttp2.Proof.Inferred2.LibHttp
import Nghttp2.Proof.Inferred2.LibMap
import Nghttp2.Proof.Inferred2.LibPq
import Nghttp2.Proof.Inferred2.LibRcbuf
import Nghttp2.Proof.Inferred2.LibSession
import Nghttp2.Proof.Inferred2.LibSubmit
import Nghttp2.Proof.Inferred2.LibTime

/-!
# Nghttp2: bodies that call functions

One module per translation unit: functions without a loop that call other functions. See
`SepLogic.PCM.AutoInfer` for what the theorems assume of the callees: the specification
inferred for the callee in `Nghttp2/Proof/Inferred/`, or a precondition the callee is handed.
-/
