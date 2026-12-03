import OpenSSL.Code.ssl.record.«rec_layer_d1.c»
import SepLogic.PCM.AutoSegment

/-!
# `ssl/record/rec_layer_d1.c`: bodies proved under an inferred footprint

`dtls1_get_epoch`.

Each specification and proof below is the output of `pcm_infer_fn` (`SepLogic.PCM.AutoInfer`)
on the function, as printed. The specification owns the cells the body touches and assumes
every pointer it dereferences valid and the cells disjoint, as its docstring says; the struct
layouts it uses are hypotheses. The proof is `pcm_run`.

These theorems are statements about the bodies in the PCM logic and are not conjuncts of the
project's safety goal (`OpenSSL/Safety.lean`).
-/

set_option maxRecDepth 100000
set_option maxHeartbeats 2000000

namespace OpenSSL.Proof.Inferred.SslRecordRecLayerD1

section

open C99 Machine C99.Sem C99.Spec C99.Proof C99.Logic SepLogic SepLogic.PCM

/-- `dtls1_get_epoch`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
The postcondition says that the result is canonical and hands the footprint back: a cell
that is only read as it was, any other cell without its value. -/
def dtls1_get_epoch_inferred_spec (tags : TypeEnv) : PCMFnSpec where
  paramTys := OpenSSL.SslRecord.RecLayerD1.sourceTU_fn_dtls1_get_epoch.params.map (·.ty)
  retTy := OpenSSL.SslRecord.RecLayerD1.sourceTU_fn_dtls1_get_epoch.retTy
  ghost := BlockId × Nat × BitVec 32 × BlockId × Nat × Frac × BitVec 64 × BitVec 64
  pre := fun g args =>
    ⌜args = [.ptr g.1 (Int64.ofInt (g.2.1 : Int)), .int .i32 g.2.2.1] ∧ g.2.1 + 3824 < ptrDiffLimit ∧ g.2.2.2.2.1 + 8 < ptrDiffLimit⌝ ∗
    PointsTo tags g.1 (g.2.1 + 3824) g.2.2.2.2.2.1 (.ptr (.typedef "DTLS_RECORD_LAYER" (.structTy "dtls_record_layer_st"))) (.ptr g.2.2.2.1 (Int64.ofInt (g.2.2.2.2.1 : Int))) ∗
    PointsTo tags g.2.2.2.1 (g.2.2.2.2.1 + 0) g.2.2.2.2.2.1 (.typedef "uint64_t" (.typedef "__uint64_t" (.int .u64))) (.int .u64 g.2.2.2.2.2.2.1) ∗
    PointsTo tags g.2.2.2.1 (g.2.2.2.2.1 + 8) g.2.2.2.2.2.1 (.typedef "uint64_t" (.typedef "__uint64_t" (.int .u64))) (.int .u64 g.2.2.2.2.2.2.2)
  post := fun g _ rv =>
    ⌜PCMRetCanon OpenSSL.SslRecord.RecLayerD1.sourceTU_fn_dtls1_get_epoch.retTy rv⌝ ∗
    PointsTo tags g.1 (g.2.1 + 3824) g.2.2.2.2.2.1 (.ptr (.typedef "DTLS_RECORD_LAYER" (.structTy "dtls_record_layer_st"))) (.ptr g.2.2.2.1 (Int64.ofInt (g.2.2.2.2.1 : Int))) ∗
    PointsTo tags g.2.2.2.1 (g.2.2.2.2.1 + 0) g.2.2.2.2.2.1 (.typedef "uint64_t" (.typedef "__uint64_t" (.int .u64))) (.int .u64 g.2.2.2.2.2.2.1) ∗
    PointsTo tags g.2.2.2.1 (g.2.2.2.2.1 + 8) g.2.2.2.2.2.1 (.typedef "uint64_t" (.typedef "__uint64_t" (.int .u64))) (.int .u64 g.2.2.2.2.2.2.2)

theorem dtls1_get_epoch_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat}
    (hfl0 : fieldLayout? prog.tags (.structTy "ssl_connection_st") "rlayer" = some (3688, (.typedef "RECORD_LAYER" (.structTy "record_layer_st"))))
    (hfl1 : fieldLayout? prog.tags (.structTy "record_layer_st") "d" = some (136, (.ptr (.typedef "DTLS_RECORD_LAYER" (.structTy "dtls_record_layer_st")))))
    (hfl2 : fieldLayout? prog.tags (.structTy "dtls_record_layer_st") "r_conn_epoch" = some (0, (.typedef "uint64_t" (.typedef "__uint64_t" (.int .u64)))))
    (hfl3 : fieldLayout? prog.tags (.structTy "dtls_record_layer_st") "w_conn_epoch" = some (8, (.typedef "uint64_t" (.typedef "__uint64_t" (.int .u64))))) :
    PCMBodyValid prog cfg ext n "dtls1_get_epoch" OpenSSL.SslRecord.RecLayerD1.sourceTU_fn_dtls1_get_epoch (dtls1_get_epoch_inferred_spec prog.tags) := by
  pcm_enter
  rcases _g with ⟨b0, o0, _x1, b2, o2, q, v1, v2⟩
  have ⟨⟨heq, _hlim0, _hlim1⟩, _hSt⟩ := _hSt.elim_pure_sep_right
  dsimp only at heq _hSt _hlim0 _hlim1
  injection heq with _ha0 heq
  injection heq with _ha1 _
  subst _ha0
  pcm_run

end

end OpenSSL.Proof.Inferred.SslRecordRecLayerD1
