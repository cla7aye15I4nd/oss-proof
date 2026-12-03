import OpenSSL.Code.ssl.quic.«quic_tserver.c»
import SepLogic.PCM.AutoSegment

/-!
# `ssl/quic/quic_tserver.c`: bodies proved under an inferred footprint

`ossl_quic_tserver_get0_rbio`, `ossl_quic_tserver_get0_ssl_ctx`, `ossl_quic_tserver_get_channel`.

Each specification and proof below is the output of `pcm_infer_fn` (`SepLogic.PCM.AutoInfer`)
on the function, as printed. The specification owns the cells the body touches and assumes
every pointer it dereferences valid and the cells disjoint, as its docstring says; the struct
layouts it uses are hypotheses. The proof is `pcm_run`.

These theorems are statements about the bodies in the PCM logic and are not conjuncts of the
project's safety goal (`OpenSSL/Safety.lean`).
-/

set_option maxRecDepth 100000
set_option maxHeartbeats 2000000

namespace OpenSSL.Proof.Inferred.SslQuicQuicTserver

section

open C99 Machine C99.Sem C99.Spec C99.Proof C99.Logic SepLogic SepLogic.PCM

/-- `ossl_quic_tserver_get0_rbio`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
The postcondition says that the result is canonical and hands the footprint back: a cell
that is only read as it was, any other cell without its value. -/
def ossl_quic_tserver_get0_rbio_inferred_spec (tags : TypeEnv) : PCMFnSpec where
  paramTys := OpenSSL.SslQuic.QuicTserver.sourceTU_fn_ossl_quic_tserver_get0_rbio.params.map (·.ty)
  retTy := OpenSSL.SslQuic.QuicTserver.sourceTU_fn_ossl_quic_tserver_get0_rbio.retTy
  ghost := BlockId × Nat × Frac × Val
  pre := fun g args =>
    ⌜args = [.ptr g.1 (Int64.ofInt (g.2.1 : Int))] ∧ g.2.1 + 24 < ptrDiffLimit⌝ ∗
    PointsTo tags g.1 (g.2.1 + 24) g.2.2.1 (.ptr (.typedef "BIO" (.structTy "bio_st"))) g.2.2.2
  post := fun g _ rv =>
    ⌜PCMRetCanon OpenSSL.SslQuic.QuicTserver.sourceTU_fn_ossl_quic_tserver_get0_rbio.retTy rv⌝ ∗
    PointsTo tags g.1 (g.2.1 + 24) g.2.2.1 (.ptr (.typedef "BIO" (.structTy "bio_st"))) g.2.2.2

theorem ossl_quic_tserver_get0_rbio_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat}
    (hfl0 : fieldLayout? prog.tags (.structTy "quic_tserver_st") "args" = some (0, (.typedef "QUIC_TSERVER_ARGS" (.structTy "quic_tserver_args_st"))))
    (hfl1 : fieldLayout? prog.tags (.structTy "quic_tserver_args_st") "net_rbio" = some (24, (.ptr (.typedef "BIO" (.structTy "bio_st"))))) :
    PCMBodyValid prog cfg ext n "ossl_quic_tserver_get0_rbio" OpenSSL.SslQuic.QuicTserver.sourceTU_fn_ossl_quic_tserver_get0_rbio (ossl_quic_tserver_get0_rbio_inferred_spec prog.tags) := by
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

/-- `ossl_quic_tserver_get0_ssl_ctx`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
The postcondition says that the result is canonical and hands the footprint back: a cell
that is only read as it was, any other cell without its value. -/
def ossl_quic_tserver_get0_ssl_ctx_inferred_spec (tags : TypeEnv) : PCMFnSpec where
  paramTys := OpenSSL.SslQuic.QuicTserver.sourceTU_fn_ossl_quic_tserver_get0_ssl_ctx.params.map (·.ty)
  retTy := OpenSSL.SslQuic.QuicTserver.sourceTU_fn_ossl_quic_tserver_get0_ssl_ctx.retTy
  ghost := BlockId × Nat × Frac × Val
  pre := fun g args =>
    ⌜args = [.ptr g.1 (Int64.ofInt (g.2.1 : Int))] ∧ g.2.1 + 112 < ptrDiffLimit⌝ ∗
    PointsTo tags g.1 (g.2.1 + 112) g.2.2.1 (.ptr (.typedef "SSL_CTX" (.structTy "ssl_ctx_st"))) g.2.2.2
  post := fun g _ rv =>
    ⌜PCMRetCanon OpenSSL.SslQuic.QuicTserver.sourceTU_fn_ossl_quic_tserver_get0_ssl_ctx.retTy rv⌝ ∗
    PointsTo tags g.1 (g.2.1 + 112) g.2.2.1 (.ptr (.typedef "SSL_CTX" (.structTy "ssl_ctx_st"))) g.2.2.2

theorem ossl_quic_tserver_get0_ssl_ctx_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat}
    (hfl0 : fieldLayout? prog.tags (.structTy "quic_tserver_st") "ctx" = some (112, (.ptr (.typedef "SSL_CTX" (.structTy "ssl_ctx_st"))))) :
    PCMBodyValid prog cfg ext n "ossl_quic_tserver_get0_ssl_ctx" OpenSSL.SslQuic.QuicTserver.sourceTU_fn_ossl_quic_tserver_get0_ssl_ctx (ossl_quic_tserver_get0_ssl_ctx_inferred_spec prog.tags) := by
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

/-- `ossl_quic_tserver_get_channel`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
The postcondition says that the result is canonical and hands the footprint back: a cell
that is only read as it was, any other cell without its value. -/
def ossl_quic_tserver_get_channel_inferred_spec (tags : TypeEnv) : PCMFnSpec where
  paramTys := OpenSSL.SslQuic.QuicTserver.sourceTU_fn_ossl_quic_tserver_get_channel.params.map (·.ty)
  retTy := OpenSSL.SslQuic.QuicTserver.sourceTU_fn_ossl_quic_tserver_get_channel.retTy
  ghost := BlockId × Nat × Frac × Val
  pre := fun g args =>
    ⌜args = [.ptr g.1 (Int64.ofInt (g.2.1 : Int))] ∧ g.2.1 + 96 < ptrDiffLimit⌝ ∗
    PointsTo tags g.1 (g.2.1 + 96) g.2.2.1 (.ptr (.typedef "QUIC_CHANNEL" (.structTy "quic_channel_st"))) g.2.2.2
  post := fun g _ rv =>
    ⌜PCMRetCanon OpenSSL.SslQuic.QuicTserver.sourceTU_fn_ossl_quic_tserver_get_channel.retTy rv⌝ ∗
    PointsTo tags g.1 (g.2.1 + 96) g.2.2.1 (.ptr (.typedef "QUIC_CHANNEL" (.structTy "quic_channel_st"))) g.2.2.2

theorem ossl_quic_tserver_get_channel_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat}
    (hfl0 : fieldLayout? prog.tags (.structTy "quic_tserver_st") "ch" = some (96, (.ptr (.typedef "QUIC_CHANNEL" (.structTy "quic_channel_st"))))) :
    PCMBodyValid prog cfg ext n "ossl_quic_tserver_get_channel" OpenSSL.SslQuic.QuicTserver.sourceTU_fn_ossl_quic_tserver_get_channel (ossl_quic_tserver_get_channel_inferred_spec prog.tags) := by
  pcm_enter
  rcases _g with ⟨b0, o0, q, v0⟩
  have ⟨⟨heq, _hlim0⟩, _hSt⟩ := _hSt.elim_pure_sep_right
  dsimp only at heq _hSt _hlim0
  injection heq with _ha0 _
  subst _ha0
  pcm_run

end

end OpenSSL.Proof.Inferred.SslQuicQuicTserver
