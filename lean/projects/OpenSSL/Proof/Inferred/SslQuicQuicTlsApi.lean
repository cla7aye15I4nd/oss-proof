import OpenSSL.Code.ssl.quic.«quic_tls_api.c»
import SepLogic.PCM.AutoSegment

/-!
# `ssl/quic/quic_tls_api.c`: bodies proved under an inferred footprint

`OSSL_FUNC_SSL_QUIC_TLS_alert`, `OSSL_FUNC_SSL_QUIC_TLS_crypto_recv_rcd`,
`OSSL_FUNC_SSL_QUIC_TLS_crypto_release_rcd`, `OSSL_FUNC_SSL_QUIC_TLS_crypto_send`,
`OSSL_FUNC_SSL_QUIC_TLS_got_transport_params`, `OSSL_FUNC_SSL_QUIC_TLS_yield_secret`.

Each specification and proof below is the output of `pcm_infer_fn` (`SepLogic.PCM.AutoInfer`)
on the function, as printed. The specification owns the cells the body touches and assumes
every pointer it dereferences valid and the cells disjoint, as its docstring says; the struct
layouts it uses are hypotheses. The proof is `pcm_run`.

These theorems are statements about the bodies in the PCM logic and are not conjuncts of the
project's safety goal (`OpenSSL/Safety.lean`).
-/

set_option maxRecDepth 100000
set_option maxHeartbeats 2000000

namespace OpenSSL.Proof.Inferred.SslQuicQuicTlsApi

section

open C99 Machine C99.Sem C99.Spec C99.Proof C99.Logic SepLogic SepLogic.PCM

/-- `OSSL_FUNC_SSL_QUIC_TLS_alert`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
The postcondition says that the result is canonical and hands the footprint back: a cell
that is only read as it was, any other cell without its value. -/
def OSSL_FUNC_SSL_QUIC_TLS_alert_inferred_spec (tags : TypeEnv) : PCMFnSpec where
  paramTys := OpenSSL.SslQuic.QuicTlsApi.sourceTU_fn_OSSL_FUNC_SSL_QUIC_TLS_alert.params.map (·.ty)
  retTy := OpenSSL.SslQuic.QuicTlsApi.sourceTU_fn_OSSL_FUNC_SSL_QUIC_TLS_alert.retTy
  ghost := BlockId × Nat × Frac × Val
  pre := fun g args =>
    ⌜args = [.ptr g.1 (Int64.ofInt (g.2.1 : Int))] ∧ g.2.1 + 8 < ptrDiffLimit⌝ ∗
    PointsTo tags g.1 (g.2.1 + 8) g.2.2.1 (.fnPtr .void [] false) g.2.2.2
  post := fun g _ rv =>
    ⌜PCMRetCanon OpenSSL.SslQuic.QuicTlsApi.sourceTU_fn_OSSL_FUNC_SSL_QUIC_TLS_alert.retTy rv⌝ ∗
    PointsTo tags g.1 (g.2.1 + 8) g.2.2.1 (.fnPtr .void [] false) g.2.2.2

theorem OSSL_FUNC_SSL_QUIC_TLS_alert_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat}
    (hfl0 : fieldLayout? prog.tags (.structTy "ossl_dispatch_st") "function" = some (8, (.fnPtr .void [] false))) :
    PCMBodyValid prog cfg ext n "OSSL_FUNC_SSL_QUIC_TLS_alert" OpenSSL.SslQuic.QuicTlsApi.sourceTU_fn_OSSL_FUNC_SSL_QUIC_TLS_alert (OSSL_FUNC_SSL_QUIC_TLS_alert_inferred_spec prog.tags) := by
  pcm_enter
  rcases _g with ⟨b0, o0, q, v0⟩
  have ⟨⟨heq, _hlim0⟩, _hSt⟩ := _hSt.elim_pure_sep_right
  dsimp only at heq _hSt _hlim0
  injection heq with _ha0 _
  subst _ha0
  pcm_run

end

section

open C99 Machine C99.Sem C99.Spec C99.Proof C99.Logic SepLogic SepLogic.PCM

/-- `OSSL_FUNC_SSL_QUIC_TLS_crypto_recv_rcd`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
The postcondition says that the result is canonical and hands the footprint back: a cell
that is only read as it was, any other cell without its value. -/
def OSSL_FUNC_SSL_QUIC_TLS_crypto_recv_rcd_inferred_spec (tags : TypeEnv) : PCMFnSpec where
  paramTys := OpenSSL.SslQuic.QuicTlsApi.sourceTU_fn_OSSL_FUNC_SSL_QUIC_TLS_crypto_recv_rcd.params.map (·.ty)
  retTy := OpenSSL.SslQuic.QuicTlsApi.sourceTU_fn_OSSL_FUNC_SSL_QUIC_TLS_crypto_recv_rcd.retTy
  ghost := BlockId × Nat × Frac × Val
  pre := fun g args =>
    ⌜args = [.ptr g.1 (Int64.ofInt (g.2.1 : Int))] ∧ g.2.1 + 8 < ptrDiffLimit⌝ ∗
    PointsTo tags g.1 (g.2.1 + 8) g.2.2.1 (.fnPtr .void [] false) g.2.2.2
  post := fun g _ rv =>
    ⌜PCMRetCanon OpenSSL.SslQuic.QuicTlsApi.sourceTU_fn_OSSL_FUNC_SSL_QUIC_TLS_crypto_recv_rcd.retTy rv⌝ ∗
    PointsTo tags g.1 (g.2.1 + 8) g.2.2.1 (.fnPtr .void [] false) g.2.2.2

theorem OSSL_FUNC_SSL_QUIC_TLS_crypto_recv_rcd_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat}
    (hfl0 : fieldLayout? prog.tags (.structTy "ossl_dispatch_st") "function" = some (8, (.fnPtr .void [] false))) :
    PCMBodyValid prog cfg ext n "OSSL_FUNC_SSL_QUIC_TLS_crypto_recv_rcd" OpenSSL.SslQuic.QuicTlsApi.sourceTU_fn_OSSL_FUNC_SSL_QUIC_TLS_crypto_recv_rcd (OSSL_FUNC_SSL_QUIC_TLS_crypto_recv_rcd_inferred_spec prog.tags) := by
  pcm_enter
  rcases _g with ⟨b0, o0, q, v0⟩
  have ⟨⟨heq, _hlim0⟩, _hSt⟩ := _hSt.elim_pure_sep_right
  dsimp only at heq _hSt _hlim0
  injection heq with _ha0 _
  subst _ha0
  pcm_run

end

section

open C99 Machine C99.Sem C99.Spec C99.Proof C99.Logic SepLogic SepLogic.PCM

/-- `OSSL_FUNC_SSL_QUIC_TLS_crypto_release_rcd`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
The postcondition says that the result is canonical and hands the footprint back: a cell
that is only read as it was, any other cell without its value. -/
def OSSL_FUNC_SSL_QUIC_TLS_crypto_release_rcd_inferred_spec (tags : TypeEnv) : PCMFnSpec where
  paramTys := OpenSSL.SslQuic.QuicTlsApi.sourceTU_fn_OSSL_FUNC_SSL_QUIC_TLS_crypto_release_rcd.params.map (·.ty)
  retTy := OpenSSL.SslQuic.QuicTlsApi.sourceTU_fn_OSSL_FUNC_SSL_QUIC_TLS_crypto_release_rcd.retTy
  ghost := BlockId × Nat × Frac × Val
  pre := fun g args =>
    ⌜args = [.ptr g.1 (Int64.ofInt (g.2.1 : Int))] ∧ g.2.1 + 8 < ptrDiffLimit⌝ ∗
    PointsTo tags g.1 (g.2.1 + 8) g.2.2.1 (.fnPtr .void [] false) g.2.2.2
  post := fun g _ rv =>
    ⌜PCMRetCanon OpenSSL.SslQuic.QuicTlsApi.sourceTU_fn_OSSL_FUNC_SSL_QUIC_TLS_crypto_release_rcd.retTy rv⌝ ∗
    PointsTo tags g.1 (g.2.1 + 8) g.2.2.1 (.fnPtr .void [] false) g.2.2.2

theorem OSSL_FUNC_SSL_QUIC_TLS_crypto_release_rcd_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat}
    (hfl0 : fieldLayout? prog.tags (.structTy "ossl_dispatch_st") "function" = some (8, (.fnPtr .void [] false))) :
    PCMBodyValid prog cfg ext n "OSSL_FUNC_SSL_QUIC_TLS_crypto_release_rcd" OpenSSL.SslQuic.QuicTlsApi.sourceTU_fn_OSSL_FUNC_SSL_QUIC_TLS_crypto_release_rcd (OSSL_FUNC_SSL_QUIC_TLS_crypto_release_rcd_inferred_spec prog.tags) := by
  pcm_enter
  rcases _g with ⟨b0, o0, q, v0⟩
  have ⟨⟨heq, _hlim0⟩, _hSt⟩ := _hSt.elim_pure_sep_right
  dsimp only at heq _hSt _hlim0
  injection heq with _ha0 _
  subst _ha0
  pcm_run

end

section

open C99 Machine C99.Sem C99.Spec C99.Proof C99.Logic SepLogic SepLogic.PCM

/-- `OSSL_FUNC_SSL_QUIC_TLS_crypto_send`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
The postcondition says that the result is canonical and hands the footprint back: a cell
that is only read as it was, any other cell without its value. -/
def OSSL_FUNC_SSL_QUIC_TLS_crypto_send_inferred_spec (tags : TypeEnv) : PCMFnSpec where
  paramTys := OpenSSL.SslQuic.QuicTlsApi.sourceTU_fn_OSSL_FUNC_SSL_QUIC_TLS_crypto_send.params.map (·.ty)
  retTy := OpenSSL.SslQuic.QuicTlsApi.sourceTU_fn_OSSL_FUNC_SSL_QUIC_TLS_crypto_send.retTy
  ghost := BlockId × Nat × Frac × Val
  pre := fun g args =>
    ⌜args = [.ptr g.1 (Int64.ofInt (g.2.1 : Int))] ∧ g.2.1 + 8 < ptrDiffLimit⌝ ∗
    PointsTo tags g.1 (g.2.1 + 8) g.2.2.1 (.fnPtr .void [] false) g.2.2.2
  post := fun g _ rv =>
    ⌜PCMRetCanon OpenSSL.SslQuic.QuicTlsApi.sourceTU_fn_OSSL_FUNC_SSL_QUIC_TLS_crypto_send.retTy rv⌝ ∗
    PointsTo tags g.1 (g.2.1 + 8) g.2.2.1 (.fnPtr .void [] false) g.2.2.2

theorem OSSL_FUNC_SSL_QUIC_TLS_crypto_send_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat}
    (hfl0 : fieldLayout? prog.tags (.structTy "ossl_dispatch_st") "function" = some (8, (.fnPtr .void [] false))) :
    PCMBodyValid prog cfg ext n "OSSL_FUNC_SSL_QUIC_TLS_crypto_send" OpenSSL.SslQuic.QuicTlsApi.sourceTU_fn_OSSL_FUNC_SSL_QUIC_TLS_crypto_send (OSSL_FUNC_SSL_QUIC_TLS_crypto_send_inferred_spec prog.tags) := by
  pcm_enter
  rcases _g with ⟨b0, o0, q, v0⟩
  have ⟨⟨heq, _hlim0⟩, _hSt⟩ := _hSt.elim_pure_sep_right
  dsimp only at heq _hSt _hlim0
  injection heq with _ha0 _
  subst _ha0
  pcm_run

end

section

open C99 Machine C99.Sem C99.Spec C99.Proof C99.Logic SepLogic SepLogic.PCM

/-- `OSSL_FUNC_SSL_QUIC_TLS_got_transport_params`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
The postcondition says that the result is canonical and hands the footprint back: a cell
that is only read as it was, any other cell without its value. -/
def OSSL_FUNC_SSL_QUIC_TLS_got_transport_params_inferred_spec (tags : TypeEnv) : PCMFnSpec where
  paramTys := OpenSSL.SslQuic.QuicTlsApi.sourceTU_fn_OSSL_FUNC_SSL_QUIC_TLS_got_transport_params.params.map (·.ty)
  retTy := OpenSSL.SslQuic.QuicTlsApi.sourceTU_fn_OSSL_FUNC_SSL_QUIC_TLS_got_transport_params.retTy
  ghost := BlockId × Nat × Frac × Val
  pre := fun g args =>
    ⌜args = [.ptr g.1 (Int64.ofInt (g.2.1 : Int))] ∧ g.2.1 + 8 < ptrDiffLimit⌝ ∗
    PointsTo tags g.1 (g.2.1 + 8) g.2.2.1 (.fnPtr .void [] false) g.2.2.2
  post := fun g _ rv =>
    ⌜PCMRetCanon OpenSSL.SslQuic.QuicTlsApi.sourceTU_fn_OSSL_FUNC_SSL_QUIC_TLS_got_transport_params.retTy rv⌝ ∗
    PointsTo tags g.1 (g.2.1 + 8) g.2.2.1 (.fnPtr .void [] false) g.2.2.2

theorem OSSL_FUNC_SSL_QUIC_TLS_got_transport_params_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat}
    (hfl0 : fieldLayout? prog.tags (.structTy "ossl_dispatch_st") "function" = some (8, (.fnPtr .void [] false))) :
    PCMBodyValid prog cfg ext n "OSSL_FUNC_SSL_QUIC_TLS_got_transport_params" OpenSSL.SslQuic.QuicTlsApi.sourceTU_fn_OSSL_FUNC_SSL_QUIC_TLS_got_transport_params (OSSL_FUNC_SSL_QUIC_TLS_got_transport_params_inferred_spec prog.tags) := by
  pcm_enter
  rcases _g with ⟨b0, o0, q, v0⟩
  have ⟨⟨heq, _hlim0⟩, _hSt⟩ := _hSt.elim_pure_sep_right
  dsimp only at heq _hSt _hlim0
  injection heq with _ha0 _
  subst _ha0
  pcm_run

end

section

open C99 Machine C99.Sem C99.Spec C99.Proof C99.Logic SepLogic SepLogic.PCM

/-- `OSSL_FUNC_SSL_QUIC_TLS_yield_secret`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
The postcondition says that the result is canonical and hands the footprint back: a cell
that is only read as it was, any other cell without its value. -/
def OSSL_FUNC_SSL_QUIC_TLS_yield_secret_inferred_spec (tags : TypeEnv) : PCMFnSpec where
  paramTys := OpenSSL.SslQuic.QuicTlsApi.sourceTU_fn_OSSL_FUNC_SSL_QUIC_TLS_yield_secret.params.map (·.ty)
  retTy := OpenSSL.SslQuic.QuicTlsApi.sourceTU_fn_OSSL_FUNC_SSL_QUIC_TLS_yield_secret.retTy
  ghost := BlockId × Nat × Frac × Val
  pre := fun g args =>
    ⌜args = [.ptr g.1 (Int64.ofInt (g.2.1 : Int))] ∧ g.2.1 + 8 < ptrDiffLimit⌝ ∗
    PointsTo tags g.1 (g.2.1 + 8) g.2.2.1 (.fnPtr .void [] false) g.2.2.2
  post := fun g _ rv =>
    ⌜PCMRetCanon OpenSSL.SslQuic.QuicTlsApi.sourceTU_fn_OSSL_FUNC_SSL_QUIC_TLS_yield_secret.retTy rv⌝ ∗
    PointsTo tags g.1 (g.2.1 + 8) g.2.2.1 (.fnPtr .void [] false) g.2.2.2

theorem OSSL_FUNC_SSL_QUIC_TLS_yield_secret_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat}
    (hfl0 : fieldLayout? prog.tags (.structTy "ossl_dispatch_st") "function" = some (8, (.fnPtr .void [] false))) :
    PCMBodyValid prog cfg ext n "OSSL_FUNC_SSL_QUIC_TLS_yield_secret" OpenSSL.SslQuic.QuicTlsApi.sourceTU_fn_OSSL_FUNC_SSL_QUIC_TLS_yield_secret (OSSL_FUNC_SSL_QUIC_TLS_yield_secret_inferred_spec prog.tags) := by
  pcm_enter
  rcases _g with ⟨b0, o0, q, v0⟩
  have ⟨⟨heq, _hlim0⟩, _hSt⟩ := _hSt.elim_pure_sep_right
  dsimp only at heq _hSt _hlim0
  injection heq with _ha0 _
  subst _ha0
  pcm_run

end

end OpenSSL.Proof.Inferred.SslQuicQuicTlsApi
