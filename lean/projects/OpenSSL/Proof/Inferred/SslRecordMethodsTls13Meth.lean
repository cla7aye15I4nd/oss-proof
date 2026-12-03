import OpenSSL.Code.ssl.record.methods.«tls13_meth.c»
import SepLogic.PCM.AutoSegment

/-!
# `ssl/record/methods/tls13_meth.c`: bodies proved under an inferred footprint

`tls13_get_record_type`.

Each specification and proof below is the output of `pcm_infer_fn` (`SepLogic.PCM.AutoInfer`)
on the function, as printed. The specification owns the cells the body touches and assumes
every pointer it dereferences valid and the cells disjoint, as its docstring says; the struct
layouts it uses are hypotheses. The proof is `pcm_run`.

These theorems are statements about the bodies in the PCM logic and are not conjuncts of the
project's safety goal (`OpenSSL/Safety.lean`).
-/

set_option maxRecDepth 100000
set_option maxHeartbeats 2000000

namespace OpenSSL.Proof.Inferred.SslRecordMethodsTls13Meth

section

open C99 Machine C99.Sem C99.Spec C99.Proof C99.Logic SepLogic SepLogic.PCM

/-- `tls13_get_record_type`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
The postcondition says that the result is canonical and hands the footprint back: a cell
that is only read as it was, any other cell without its value. -/
def tls13_get_record_type_inferred_spec (tags : TypeEnv) : PCMFnSpec where
  paramTys := OpenSSL.SslRecordMethods.Tls13Meth.sourceTU_fn_tls13_get_record_type.params.map (·.ty)
  retTy := OpenSSL.SslRecordMethods.Tls13Meth.sourceTU_fn_tls13_get_record_type.retTy
  ghost := BlockId × Nat × BlockId × Nat × Frac × BitVec 32 × BitVec 64 × BitVec 32 × BitVec 8
  pre := fun g args =>
    ⌜args = [.ptr g.1 (Int64.ofInt (g.2.1 : Int)), .ptr g.2.2.1 (Int64.ofInt (g.2.2.2.1 : Int))] ∧ g.2.1 + 4248 < ptrDiffLimit ∧ g.2.2.2.1 < ptrDiffLimit⌝ ∗
    PointsTo tags g.1 (g.2.1 + 16) g.2.2.2.2.1 (.int .i32) (.int .i32 g.2.2.2.2.2.1) ∗
    PointsTo tags g.1 (g.2.1 + 48) g.2.2.2.2.1 (.typedef "uint64_t" (.typedef "__uint64_t" (.int .u64))) (.int .u64 g.2.2.2.2.2.2.1) ∗
    PointsTo tags g.1 (g.2.1 + 4248) g.2.2.2.2.1 (.int .i32) (.int .i32 g.2.2.2.2.2.2.2.1) ∗
    PointsTo tags g.2.2.1 (g.2.2.2.1 + 0) g.2.2.2.2.1 (.int .u8) (.int .u8 g.2.2.2.2.2.2.2.2)
  post := fun g _ rv =>
    ⌜PCMRetCanon OpenSSL.SslRecordMethods.Tls13Meth.sourceTU_fn_tls13_get_record_type.retTy rv⌝ ∗
    PointsTo tags g.1 (g.2.1 + 16) g.2.2.2.2.1 (.int .i32) (.int .i32 g.2.2.2.2.2.1) ∗
    PointsTo tags g.1 (g.2.1 + 48) g.2.2.2.2.1 (.typedef "uint64_t" (.typedef "__uint64_t" (.int .u64))) (.int .u64 g.2.2.2.2.2.2.1) ∗
    PointsTo tags g.1 (g.2.1 + 4248) g.2.2.2.2.1 (.int .i32) (.int .i32 g.2.2.2.2.2.2.2.1) ∗
    PointsTo tags g.2.2.1 (g.2.2.2.1 + 0) g.2.2.2.2.1 (.int .u8) (.int .u8 g.2.2.2.2.2.2.2.2)

theorem tls13_get_record_type_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat}
    (hfl0 : fieldLayout? prog.tags (.structTy "ossl_record_layer_st") "allow_plain_alerts" = some (4248, (.int .i32)))
    (hfl1 : fieldLayout? prog.tags (.structTy "ossl_record_layer_st") "isdtls" = some (16, (.int .i32)))
    (hfl2 : fieldLayout? prog.tags (.structTy "ossl_record_layer_st") "epoch" = some (48, (.typedef "uint64_t" (.typedef "__uint64_t" (.int .u64)))))
    (hfl3 : fieldLayout? prog.tags (.structTy "ossl_record_template_st") "type" = some (0, (.int .u8))) :
    PCMBodyValid prog cfg ext n "tls13_get_record_type" OpenSSL.SslRecordMethods.Tls13Meth.sourceTU_fn_tls13_get_record_type (tls13_get_record_type_inferred_spec prog.tags) := by
  pcm_enter
  rcases _g with ⟨b0, o0, b1, o1, q, v1, v2, v0, v3⟩
  have ⟨⟨heq, _hlim0, _hlim1⟩, _hSt⟩ := _hSt.elim_pure_sep_right
  dsimp only at heq _hSt _hlim0 _hlim1
  injection heq with _ha0 heq
  injection heq with _ha1 _
  subst _ha0
  subst _ha1
  pcm_run

end

end OpenSSL.Proof.Inferred.SslRecordMethodsTls13Meth
