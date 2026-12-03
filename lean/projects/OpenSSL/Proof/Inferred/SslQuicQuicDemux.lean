import OpenSSL.Code.ssl.quic.«quic_demux.c»
import SepLogic.PCM.AutoSegment

/-!
# `ssl/quic/quic_demux.c`: bodies proved under an inferred footprint

`ossl_quic_demux_set_default_handler`.

Each specification and proof below is the output of `pcm_infer_fn` (`SepLogic.PCM.AutoInfer`)
on the function, as printed. The specification owns the cells the body touches and assumes
every pointer it dereferences valid and the cells disjoint, as its docstring says; the struct
layouts it uses are hypotheses. The proof is `pcm_run`.

These theorems are statements about the bodies in the PCM logic and are not conjuncts of the
project's safety goal (`OpenSSL/Safety.lean`).
-/

set_option maxRecDepth 100000
set_option maxHeartbeats 2000000

namespace OpenSSL.Proof.Inferred.SslQuicQuicDemux

section

open C99 Machine C99.Sem C99.Spec C99.Proof C99.Logic SepLogic SepLogic.PCM

/-- `ossl_quic_demux_set_default_handler`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
The postcondition says that the result is canonical and hands the footprint back: a cell
that is only read as it was, any other cell without its value. -/
def ossl_quic_demux_set_default_handler_inferred_spec (tags : TypeEnv) : PCMFnSpec where
  paramTys := OpenSSL.SslQuic.QuicDemux.sourceTU_fn_ossl_quic_demux_set_default_handler.params.map (·.ty)
  retTy := OpenSSL.SslQuic.QuicDemux.sourceTU_fn_ossl_quic_demux_set_default_handler.retTy
  ghost := BlockId × Nat × Val × BlockId × Nat
  pre := fun g args =>
    ⌜args = [.ptr g.1 (Int64.ofInt (g.2.1 : Int)), g.2.2.1, .ptr g.2.2.2.1 (Int64.ofInt (g.2.2.2.2 : Int))] ∧ g.2.1 + 24 < ptrDiffLimit ∧ g.2.2.2.2 < ptrDiffLimit⌝ ∗
    PointsToAny tags g.1 (g.2.1 + 16) (.typedef "ossl_quic_demux_cb_fn *" (.fnPtr .void [(.ptr (.typedef "QUIC_URXE" (.typedef "DGRAM_URXE" (.structTy "dgram_urxe_st")))), (.ptr .void), (.ptr (.const_ (.typedef "QUIC_CONN_ID" (.structTy "quic_conn_id_st"))))] false)) ∗
    PointsToAny tags g.1 (g.2.1 + 24) (.ptr .void)
  post := fun g _ rv =>
    ⌜PCMRetCanon OpenSSL.SslQuic.QuicDemux.sourceTU_fn_ossl_quic_demux_set_default_handler.retTy rv⌝ ∗
    PointsToAny tags g.1 (g.2.1 + 16) (.typedef "ossl_quic_demux_cb_fn *" (.fnPtr .void [(.ptr (.typedef "QUIC_URXE" (.typedef "DGRAM_URXE" (.structTy "dgram_urxe_st")))), (.ptr .void), (.ptr (.const_ (.typedef "QUIC_CONN_ID" (.structTy "quic_conn_id_st"))))] false)) ∗
    PointsToAny tags g.1 (g.2.1 + 24) (.ptr .void)

theorem ossl_quic_demux_set_default_handler_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat}
    (hfl0 : fieldLayout? prog.tags (.structTy "quic_demux_st") "default_cb" = some (16, (.typedef "ossl_quic_demux_cb_fn *" (.fnPtr .void [(.ptr (.typedef "QUIC_URXE" (.typedef "DGRAM_URXE" (.structTy "dgram_urxe_st")))), (.ptr .void), (.ptr (.const_ (.typedef "QUIC_CONN_ID" (.structTy "quic_conn_id_st"))))] false))))
    (hfl1 : fieldLayout? prog.tags (.structTy "quic_demux_st") "default_cb_arg" = some (24, (.ptr .void))) :
    PCMBodyValid prog cfg ext n "ossl_quic_demux_set_default_handler" OpenSSL.SslQuic.QuicDemux.sourceTU_fn_ossl_quic_demux_set_default_handler (ossl_quic_demux_set_default_handler_inferred_spec prog.tags) := by
  pcm_enter
  rcases _g with ⟨b0, o0, _x1, b2, o2⟩
  have ⟨⟨heq, _hlim0, _hlim1⟩, _hSt⟩ := _hSt.elim_pure_sep_right
  dsimp only at heq _hSt _hlim0 _hlim1
  injection heq with _ha0 heq
  injection heq with _ha1 heq
  injection heq with _ha2 _
  subst _ha0
  subst _ha2
  pcm_run

end

end OpenSSL.Proof.Inferred.SslQuicQuicDemux
