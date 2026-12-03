import Nghttp3.Proof.Inferred.Err
import Nghttp3.Proof.Inferred.LibConn
import Nghttp3.Proof.Inferred.LibHttp
import Nghttp3.Proof.Inferred.LibKsl
import Nghttp3.Proof.Inferred.LibMap
import Nghttp3.Proof.Inferred.LibQpack
import Nghttp3.Proof.Inferred.LibQpackHuffman
import Nghttp3.Proof.Inferred.LibSfparse
import Nghttp3.Proof.Inferred.LibStream

/-!
# Nghttp3: bodies proved under an inferred footprint

One module per translation unit; see `SepLogic.PCM.AutoInfer` for how the specifications are
found and what they assume.
-/
