import OpenSSL.Code.ssl.quic.«qlog_event_helpers.c»
import SepLogic.PCM.AutoSegment

/-!
# `ssl/quic/qlog_event_helpers.c`: bodies proved under an inferred footprint

`ignore_res`, `map_state_to_qlog`, `ossl_quic_pkt_type_has_scid`,
`ossl_quic_pkt_type_is_encrypted`, `quic_err_to_qlog`, `quic_pkt_type_to_qlog`.

Each specification and proof below is the output of `pcm_infer_fn` (`SepLogic.PCM.AutoInfer`)
on the function, as printed. The specification owns the cells the body touches and assumes
every pointer it dereferences valid and the cells disjoint, as its docstring says; the struct
layouts it uses are hypotheses. The proof is `pcm_run`.

These theorems are statements about the bodies in the PCM logic and are not conjuncts of the
project's safety goal (`OpenSSL/Safety.lean`).
-/

set_option maxRecDepth 100000
set_option maxHeartbeats 2000000

namespace OpenSSL.Proof.Inferred.SslQuicQlogEventHelpers

section

open C99 Machine C99.Sem C99.Spec C99.Proof C99.Logic SepLogic SepLogic.PCM

/-- `ignore_res`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
The postcondition is weak: it says only that the result is canonical and does not hand the
footprint back. -/
def ignore_res_inferred_spec (_tags : TypeEnv) : PCMFnSpec where
  paramTys := OpenSSL.SslQuic.QlogEventHelpers.sourceTU_fn_ignore_res.params.map (·.ty)
  retTy := OpenSSL.SslQuic.QlogEventHelpers.sourceTU_fn_ignore_res.retTy
  ghost := BitVec 32
  pre := fun g args =>
    ⌜args = [.int .i32 g]⌝
  post := fun _ _ rv => ⌜PCMRetCanon OpenSSL.SslQuic.QlogEventHelpers.sourceTU_fn_ignore_res.retTy rv⌝

theorem ignore_res_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat} :
    PCMBodyValid prog cfg ext n "ignore_res" OpenSSL.SslQuic.QlogEventHelpers.sourceTU_fn_ignore_res (ignore_res_inferred_spec prog.tags) := by
  pcm_enter
  pcm_run

end

section

open C99 Machine C99.Sem C99.Spec C99.Proof C99.Logic SepLogic SepLogic.PCM

/-- `map_state_to_qlog`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
The postcondition is weak: it says only that the result is canonical and does not hand the
footprint back. -/
def map_state_to_qlog_inferred_spec (_tags : TypeEnv) : PCMFnSpec where
  paramTys := OpenSSL.SslQuic.QlogEventHelpers.sourceTU_fn_map_state_to_qlog.params.map (·.ty)
  retTy := OpenSSL.SslQuic.QlogEventHelpers.sourceTU_fn_map_state_to_qlog.retTy
  ghost := BitVec 32 × BitVec 32 × BitVec 32
  pre := fun g args =>
    ⌜args = [.int .u32 g.1, .int .i32 g.2.1, .int .i32 g.2.2]⌝
  post := fun _ _ rv => ⌜PCMRetCanon OpenSSL.SslQuic.QlogEventHelpers.sourceTU_fn_map_state_to_qlog.retTy rv⌝

theorem map_state_to_qlog_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat} :
    PCMBodyValid prog cfg ext n "map_state_to_qlog" OpenSSL.SslQuic.QlogEventHelpers.sourceTU_fn_map_state_to_qlog (map_state_to_qlog_inferred_spec prog.tags) := by
  pcm_enter
  pcm_run

end

section

open C99 Machine C99.Sem C99.Spec C99.Proof C99.Logic SepLogic SepLogic.PCM

/-- `ossl_quic_pkt_type_has_scid`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
The postcondition is weak: it says only that the result is canonical and does not hand the
footprint back. -/
def ossl_quic_pkt_type_has_scid_inferred_spec (_tags : TypeEnv) : PCMFnSpec where
  paramTys := OpenSSL.SslQuic.QlogEventHelpers.sourceTU_fn_ossl_quic_pkt_type_has_scid.params.map (·.ty)
  retTy := OpenSSL.SslQuic.QlogEventHelpers.sourceTU_fn_ossl_quic_pkt_type_has_scid.retTy
  ghost := BitVec 32
  pre := fun g args =>
    ⌜args = [.int .u32 g]⌝
  post := fun _ _ rv => ⌜PCMRetCanon OpenSSL.SslQuic.QlogEventHelpers.sourceTU_fn_ossl_quic_pkt_type_has_scid.retTy rv⌝

theorem ossl_quic_pkt_type_has_scid_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat} :
    PCMBodyValid prog cfg ext n "ossl_quic_pkt_type_has_scid" OpenSSL.SslQuic.QlogEventHelpers.sourceTU_fn_ossl_quic_pkt_type_has_scid (ossl_quic_pkt_type_has_scid_inferred_spec prog.tags) := by
  pcm_enter
  pcm_run

end

section

open C99 Machine C99.Sem C99.Spec C99.Proof C99.Logic SepLogic SepLogic.PCM

/-- `ossl_quic_pkt_type_is_encrypted`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
The postcondition is weak: it says only that the result is canonical and does not hand the
footprint back. -/
def ossl_quic_pkt_type_is_encrypted_inferred_spec (_tags : TypeEnv) : PCMFnSpec where
  paramTys := OpenSSL.SslQuic.QlogEventHelpers.sourceTU_fn_ossl_quic_pkt_type_is_encrypted.params.map (·.ty)
  retTy := OpenSSL.SslQuic.QlogEventHelpers.sourceTU_fn_ossl_quic_pkt_type_is_encrypted.retTy
  ghost := BitVec 32
  pre := fun g args =>
    ⌜args = [.int .u32 g]⌝
  post := fun _ _ rv => ⌜PCMRetCanon OpenSSL.SslQuic.QlogEventHelpers.sourceTU_fn_ossl_quic_pkt_type_is_encrypted.retTy rv⌝

theorem ossl_quic_pkt_type_is_encrypted_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat} :
    PCMBodyValid prog cfg ext n "ossl_quic_pkt_type_is_encrypted" OpenSSL.SslQuic.QlogEventHelpers.sourceTU_fn_ossl_quic_pkt_type_is_encrypted (ossl_quic_pkt_type_is_encrypted_inferred_spec prog.tags) := by
  pcm_enter
  pcm_run

end

section

open C99 Machine C99.Sem C99.Spec C99.Proof C99.Logic SepLogic SepLogic.PCM

/-- `quic_err_to_qlog`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
The postcondition is weak: it says only that the result is canonical and does not hand the
footprint back. -/
def quic_err_to_qlog_inferred_spec (_tags : TypeEnv) : PCMFnSpec where
  paramTys := OpenSSL.SslQuic.QlogEventHelpers.sourceTU_fn_quic_err_to_qlog.params.map (·.ty)
  retTy := OpenSSL.SslQuic.QlogEventHelpers.sourceTU_fn_quic_err_to_qlog.retTy
  ghost := BitVec 64
  pre := fun g args =>
    ⌜args = [.int .u64 g]⌝
  post := fun _ _ rv => ⌜PCMRetCanon OpenSSL.SslQuic.QlogEventHelpers.sourceTU_fn_quic_err_to_qlog.retTy rv⌝

theorem quic_err_to_qlog_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat} :
    PCMBodyValid prog cfg ext n "quic_err_to_qlog" OpenSSL.SslQuic.QlogEventHelpers.sourceTU_fn_quic_err_to_qlog (quic_err_to_qlog_inferred_spec prog.tags) := by
  pcm_enter
  pcm_run

end

section

open C99 Machine C99.Sem C99.Spec C99.Proof C99.Logic SepLogic SepLogic.PCM

/-- `quic_pkt_type_to_qlog`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
The postcondition is weak: it says only that the result is canonical and does not hand the
footprint back. -/
def quic_pkt_type_to_qlog_inferred_spec (_tags : TypeEnv) : PCMFnSpec where
  paramTys := OpenSSL.SslQuic.QlogEventHelpers.sourceTU_fn_quic_pkt_type_to_qlog.params.map (·.ty)
  retTy := OpenSSL.SslQuic.QlogEventHelpers.sourceTU_fn_quic_pkt_type_to_qlog.retTy
  ghost := BitVec 32
  pre := fun g args =>
    ⌜args = [.int .u32 g]⌝
  post := fun _ _ rv => ⌜PCMRetCanon OpenSSL.SslQuic.QlogEventHelpers.sourceTU_fn_quic_pkt_type_to_qlog.retTy rv⌝

theorem quic_pkt_type_to_qlog_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat} :
    PCMBodyValid prog cfg ext n "quic_pkt_type_to_qlog" OpenSSL.SslQuic.QlogEventHelpers.sourceTU_fn_quic_pkt_type_to_qlog (quic_pkt_type_to_qlog_inferred_spec prog.tags) := by
  pcm_enter
  pcm_run

end

end OpenSSL.Proof.Inferred.SslQuicQlogEventHelpers
