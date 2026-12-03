import OpenSSL.Code.ssl.quic.«quic_method.c»
import SepLogic.PCM.AutoSegment

/-!
# `ssl/quic/quic_method.c`: bodies proved under an inferred footprint

`OSSL_QUIC_client_method`, `OSSL_QUIC_client_thread_method`, `OSSL_QUIC_method`,
`OSSL_QUIC_server_method`.

Each specification and proof below is the output of `pcm_infer_fn` (`SepLogic.PCM.AutoInfer`)
on the function, as printed. The specification owns the cells the body touches and assumes
every pointer it dereferences valid and the cells disjoint, as its docstring says; the struct
layouts it uses are hypotheses. The proof is `pcm_run`.

These theorems are statements about the bodies in the PCM logic and are not conjuncts of the
project's safety goal (`OpenSSL/Safety.lean`).
-/

set_option maxRecDepth 100000
set_option maxHeartbeats 2000000

namespace OpenSSL.Proof.Inferred.SslQuicQuicMethod

section

open C99 Machine C99.Sem C99.Spec C99.Proof C99.Logic SepLogic SepLogic.PCM

/-- `OSSL_QUIC_client_method`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
The postcondition is weak: it says only that the result is canonical and does not hand the
footprint back. -/
def OSSL_QUIC_client_method_inferred_spec (_tags : TypeEnv) (_b0 : BlockId) : PCMFnSpec where
  paramTys := OpenSSL.SslQuic.QuicMethod.sourceTU_fn_OSSL_QUIC_client_method.params.map (·.ty)
  retTy := OpenSSL.SslQuic.QuicMethod.sourceTU_fn_OSSL_QUIC_client_method.retTy
  pre := fun _ args =>
    ⌜args = []⌝
  post := fun _ _ rv => ⌜PCMRetCanon OpenSSL.SslQuic.QuicMethod.sourceTU_fn_OSSL_QUIC_client_method.retTy rv⌝

theorem OSSL_QUIC_client_method_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat} {b0 : BlockId}
    (hgv0 : (prog.fnStatics "OSSL_QUIC_client_method" ++ prog.globalEnv).lookup "OSSL_QUIC_client_method_data" = some (b0, (.const_ (.typedef "SSL_METHOD" (.structTy "ssl_method_st"))))) :
    PCMBodyValid prog cfg ext n "OSSL_QUIC_client_method" OpenSSL.SslQuic.QuicMethod.sourceTU_fn_OSSL_QUIC_client_method (OSSL_QUIC_client_method_inferred_spec prog.tags b0) := by
  pcm_enter
  pcm_run

end

section

open C99 Machine C99.Sem C99.Spec C99.Proof C99.Logic SepLogic SepLogic.PCM

/-- `OSSL_QUIC_client_thread_method`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
The postcondition is weak: it says only that the result is canonical and does not hand the
footprint back. -/
def OSSL_QUIC_client_thread_method_inferred_spec (_tags : TypeEnv) (_b0 : BlockId) : PCMFnSpec where
  paramTys := OpenSSL.SslQuic.QuicMethod.sourceTU_fn_OSSL_QUIC_client_thread_method.params.map (·.ty)
  retTy := OpenSSL.SslQuic.QuicMethod.sourceTU_fn_OSSL_QUIC_client_thread_method.retTy
  pre := fun _ args =>
    ⌜args = []⌝
  post := fun _ _ rv => ⌜PCMRetCanon OpenSSL.SslQuic.QuicMethod.sourceTU_fn_OSSL_QUIC_client_thread_method.retTy rv⌝

theorem OSSL_QUIC_client_thread_method_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat} {b0 : BlockId}
    (hgv0 : (prog.fnStatics "OSSL_QUIC_client_thread_method" ++ prog.globalEnv).lookup "OSSL_QUIC_client_thread_method_data" = some (b0, (.const_ (.typedef "SSL_METHOD" (.structTy "ssl_method_st"))))) :
    PCMBodyValid prog cfg ext n "OSSL_QUIC_client_thread_method" OpenSSL.SslQuic.QuicMethod.sourceTU_fn_OSSL_QUIC_client_thread_method (OSSL_QUIC_client_thread_method_inferred_spec prog.tags b0) := by
  pcm_enter
  pcm_run

end

section

open C99 Machine C99.Sem C99.Spec C99.Proof C99.Logic SepLogic SepLogic.PCM

/-- `OSSL_QUIC_method`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
The postcondition is weak: it says only that the result is canonical and does not hand the
footprint back. -/
def OSSL_QUIC_method_inferred_spec (_tags : TypeEnv) (_b0 : BlockId) : PCMFnSpec where
  paramTys := OpenSSL.SslQuic.QuicMethod.sourceTU_fn_OSSL_QUIC_method.params.map (·.ty)
  retTy := OpenSSL.SslQuic.QuicMethod.sourceTU_fn_OSSL_QUIC_method.retTy
  pre := fun _ args =>
    ⌜args = []⌝
  post := fun _ _ rv => ⌜PCMRetCanon OpenSSL.SslQuic.QuicMethod.sourceTU_fn_OSSL_QUIC_method.retTy rv⌝

theorem OSSL_QUIC_method_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat} {b0 : BlockId}
    (hgv0 : (prog.fnStatics "OSSL_QUIC_method" ++ prog.globalEnv).lookup "OSSL_QUIC_method_data" = some (b0, (.const_ (.typedef "SSL_METHOD" (.structTy "ssl_method_st"))))) :
    PCMBodyValid prog cfg ext n "OSSL_QUIC_method" OpenSSL.SslQuic.QuicMethod.sourceTU_fn_OSSL_QUIC_method (OSSL_QUIC_method_inferred_spec prog.tags b0) := by
  pcm_enter
  pcm_run

end

section

open C99 Machine C99.Sem C99.Spec C99.Proof C99.Logic SepLogic SepLogic.PCM

/-- `OSSL_QUIC_server_method`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
The postcondition is weak: it says only that the result is canonical and does not hand the
footprint back. -/
def OSSL_QUIC_server_method_inferred_spec (_tags : TypeEnv) (_b0 : BlockId) : PCMFnSpec where
  paramTys := OpenSSL.SslQuic.QuicMethod.sourceTU_fn_OSSL_QUIC_server_method.params.map (·.ty)
  retTy := OpenSSL.SslQuic.QuicMethod.sourceTU_fn_OSSL_QUIC_server_method.retTy
  pre := fun _ args =>
    ⌜args = []⌝
  post := fun _ _ rv => ⌜PCMRetCanon OpenSSL.SslQuic.QuicMethod.sourceTU_fn_OSSL_QUIC_server_method.retTy rv⌝

theorem OSSL_QUIC_server_method_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat} {b0 : BlockId}
    (hgv0 : (prog.fnStatics "OSSL_QUIC_server_method" ++ prog.globalEnv).lookup "OSSL_QUIC_server_method_data" = some (b0, (.const_ (.typedef "SSL_METHOD" (.structTy "ssl_method_st"))))) :
    PCMBodyValid prog cfg ext n "OSSL_QUIC_server_method" OpenSSL.SslQuic.QuicMethod.sourceTU_fn_OSSL_QUIC_server_method (OSSL_QUIC_server_method_inferred_spec prog.tags b0) := by
  pcm_enter
  pcm_run

end

end OpenSSL.Proof.Inferred.SslQuicQuicMethod
