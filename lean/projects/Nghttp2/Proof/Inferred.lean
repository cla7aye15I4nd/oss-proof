import Nghttp2.Proof.Inferred.LibAlpn
import Nghttp2.Proof.Inferred.LibCallbacks
import Nghttp2.Proof.Inferred.LibExtpri
import Nghttp2.Proof.Inferred.LibHd
import Nghttp2.Proof.Inferred.LibHttp
import Nghttp2.Proof.Inferred.LibMap
import Nghttp2.Proof.Inferred.LibOption
import Nghttp2.Proof.Inferred.LibSession
import Nghttp2.Proof.Inferred.LibSfparse
import Nghttp2.Proof.Inferred.LibStream

/-!
# Nghttp2: bodies proved under an inferred footprint

One module per translation unit; see `SepLogic.PCM.AutoInfer` for how the specifications are
found and what they assume.
-/
