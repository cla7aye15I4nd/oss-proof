import OpenSSL.Code.ssl.quic.«quic_fifd.c»
import SepLogic.PCM.AutoSegment

/-!
# `ssl/quic/quic_fifd.c`: bodies proved under an inferred footprint

`ossl_quic_fifd_cleanup`, `ossl_quic_fifd_set_qlog_cb`.

Each specification and proof below is the output of `pcm_infer_fn` (`SepLogic.PCM.AutoInfer`)
on the function, as printed. The specification owns the cells the body touches and assumes
every pointer it dereferences valid and the cells disjoint, as its docstring says; the struct
layouts it uses are hypotheses. The proof is `pcm_run`.

These theorems are statements about the bodies in the PCM logic and are not conjuncts of the
project's safety goal (`OpenSSL/Safety.lean`).
-/

set_option maxRecDepth 100000
set_option maxHeartbeats 2000000

namespace OpenSSL.Proof.Inferred.SslQuicQuicFifd

section

open C99 Machine C99.Sem C99.Spec C99.Proof C99.Logic SepLogic SepLogic.PCM

/-- `ossl_quic_fifd_cleanup`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
The postcondition is weak: it says only that the result is canonical and does not hand the
footprint back. -/
def ossl_quic_fifd_cleanup_inferred_spec (_tags : TypeEnv) : PCMFnSpec where
  paramTys := OpenSSL.SslQuic.QuicFifd.sourceTU_fn_ossl_quic_fifd_cleanup.params.map (·.ty)
  retTy := OpenSSL.SslQuic.QuicFifd.sourceTU_fn_ossl_quic_fifd_cleanup.retTy
  ghost := BlockId × Nat
  pre := fun g args =>
    ⌜args = [.ptr g.1 (Int64.ofInt (g.2 : Int))] ∧ g.2 < ptrDiffLimit⌝ ∗
    pemp
  post := fun _ _ rv => ⌜PCMRetCanon OpenSSL.SslQuic.QuicFifd.sourceTU_fn_ossl_quic_fifd_cleanup.retTy rv⌝

theorem ossl_quic_fifd_cleanup_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat} :
    PCMBodyValid prog cfg ext n "ossl_quic_fifd_cleanup" OpenSSL.SslQuic.QuicFifd.sourceTU_fn_ossl_quic_fifd_cleanup (ossl_quic_fifd_cleanup_inferred_spec prog.tags) := by
  pcm_enter
  rcases _g with ⟨b0, o0⟩
  have ⟨⟨heq, _hlim0⟩, _hSt⟩ := _hSt.elim_pure_sep_right
  dsimp only at heq _hSt _hlim0
  injection heq with _ha0 _
  subst _ha0
  pcm_run

end

section

open C99 Machine C99.Sem C99.Spec C99.Proof C99.Logic SepLogic SepLogic.PCM

/-- `ossl_quic_fifd_set_qlog_cb`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
The postcondition says that the result is canonical and hands the footprint back: a cell
that is only read as it was, any other cell without its value. -/
def ossl_quic_fifd_set_qlog_cb_inferred_spec (tags : TypeEnv) : PCMFnSpec where
  paramTys := OpenSSL.SslQuic.QuicFifd.sourceTU_fn_ossl_quic_fifd_set_qlog_cb.params.map (·.ty)
  retTy := OpenSSL.SslQuic.QuicFifd.sourceTU_fn_ossl_quic_fifd_set_qlog_cb.retTy
  ghost := BlockId × Nat × Val × BlockId × Nat
  pre := fun g args =>
    ⌜args = [.ptr g.1 (Int64.ofInt (g.2.1 : Int)), g.2.2.1, .ptr g.2.2.2.1 (Int64.ofInt (g.2.2.2.2 : Int))] ∧ g.2.1 + 96 < ptrDiffLimit ∧ g.2.2.2.2 < ptrDiffLimit⌝ ∗
    PointsToAny tags g.1 (g.2.1 + 88) (.fnPtr (.ptr (.typedef "QLOG" (.structTy "qlog_st"))) [(.ptr .void)] false) ∗
    PointsToAny tags g.1 (g.2.1 + 96) (.ptr .void)
  post := fun g _ rv =>
    ⌜PCMRetCanon OpenSSL.SslQuic.QuicFifd.sourceTU_fn_ossl_quic_fifd_set_qlog_cb.retTy rv⌝ ∗
    PointsToAny tags g.1 (g.2.1 + 88) (.fnPtr (.ptr (.typedef "QLOG" (.structTy "qlog_st"))) [(.ptr .void)] false) ∗
    PointsToAny tags g.1 (g.2.1 + 96) (.ptr .void)

theorem ossl_quic_fifd_set_qlog_cb_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat}
    (hfl0 : fieldLayout? prog.tags (.structTy "quic_fifd_st") "get_qlog_cb" = some (88, (.fnPtr (.ptr (.typedef "QLOG" (.structTy "qlog_st"))) [(.ptr .void)] false)))
    (hfl1 : fieldLayout? prog.tags (.structTy "quic_fifd_st") "get_qlog_cb_arg" = some (96, (.ptr .void))) :
    PCMBodyValid prog cfg ext n "ossl_quic_fifd_set_qlog_cb" OpenSSL.SslQuic.QuicFifd.sourceTU_fn_ossl_quic_fifd_set_qlog_cb (ossl_quic_fifd_set_qlog_cb_inferred_spec prog.tags) := by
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

end OpenSSL.Proof.Inferred.SslQuicQuicFifd
