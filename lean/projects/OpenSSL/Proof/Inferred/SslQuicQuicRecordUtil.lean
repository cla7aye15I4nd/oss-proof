import OpenSSL.Code.ssl.quic.«quic_record_util.c»
import SepLogic.PCM.AutoSegment

/-!
# `ssl/quic/quic_record_util.c`: bodies proved under an inferred footprint

`get_suite`.

Each specification and proof below is the output of `pcm_infer_fn` (`SepLogic.PCM.AutoInfer`)
on the function, as printed. The specification owns the cells the body touches and assumes
every pointer it dereferences valid and the cells disjoint, as its docstring says; the struct
layouts it uses are hypotheses. The proof is `pcm_run`.

These theorems are statements about the bodies in the PCM logic and are not conjuncts of the
project's safety goal (`OpenSSL/Safety.lean`).
-/

set_option maxRecDepth 100000
set_option maxHeartbeats 2000000

namespace OpenSSL.Proof.Inferred.SslQuicQuicRecordUtil

section

open C99 Machine C99.Sem C99.Spec C99.Proof C99.Logic SepLogic SepLogic.PCM

/-- `get_suite`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
The postcondition is weak: it says only that the result is canonical and does not hand the
footprint back. -/
def get_suite_inferred_spec (_tags : TypeEnv) (_b1 : BlockId) (_b2 : BlockId) (_b3 : BlockId) : PCMFnSpec where
  paramTys := OpenSSL.SslQuic.QuicRecordUtil.sourceTU_fn_get_suite.params.map (·.ty)
  retTy := OpenSSL.SslQuic.QuicRecordUtil.sourceTU_fn_get_suite.retTy
  ghost := BitVec 32
  pre := fun g args =>
    ⌜args = [.int .u32 g]⌝
  post := fun _ _ rv => ⌜PCMRetCanon OpenSSL.SslQuic.QuicRecordUtil.sourceTU_fn_get_suite.retTy rv⌝

theorem get_suite_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat} {b1 : BlockId} {b2 : BlockId} {b3 : BlockId}
    (hgv1 : (prog.fnStatics "get_suite" ++ prog.globalEnv).lookup "suite_aes128gcm" = some (b1, (.const_ (.structTy "suite_info"))))
    (hgv2 : (prog.fnStatics "get_suite" ++ prog.globalEnv).lookup "suite_aes256gcm" = some (b2, (.const_ (.structTy "suite_info"))))
    (hgv3 : (prog.fnStatics "get_suite" ++ prog.globalEnv).lookup "suite_chacha20poly1305" = some (b3, (.const_ (.structTy "suite_info")))) :
    PCMBodyValid prog cfg ext n "get_suite" OpenSSL.SslQuic.QuicRecordUtil.sourceTU_fn_get_suite (get_suite_inferred_spec prog.tags b1 b2 b3) := by
  pcm_enter
  pcm_run

end

end OpenSSL.Proof.Inferred.SslQuicQuicRecordUtil
