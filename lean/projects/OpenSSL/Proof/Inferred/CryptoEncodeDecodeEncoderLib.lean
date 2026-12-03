import OpenSSL.Code.crypto.encode_decode.«encoder_lib.c»
import SepLogic.PCM.AutoSegment

/-!
# `crypto/encode_decode/encoder_lib.c`: bodies proved under an inferred footprint

`OSSL_ENCODER_INSTANCE_get_encoder`, `OSSL_ENCODER_INSTANCE_get_encoder_ctx`,
`OSSL_ENCODER_INSTANCE_get_output_structure`, `OSSL_ENCODER_INSTANCE_get_output_type`.

Each specification and proof below is the output of `pcm_infer_fn` (`SepLogic.PCM.AutoInfer`)
on the function, as printed. The specification owns the cells the body touches and assumes
every pointer it dereferences valid and the cells disjoint, as its docstring says; the struct
layouts it uses are hypotheses. The proof is `pcm_run`.

These theorems are statements about the bodies in the PCM logic and are not conjuncts of the
project's safety goal (`OpenSSL/Safety.lean`).
-/

set_option maxRecDepth 100000
set_option maxHeartbeats 2000000

namespace OpenSSL.Proof.Inferred.CryptoEncodeDecodeEncoderLib

section

open C99 Machine C99.Sem C99.Spec C99.Proof C99.Logic SepLogic SepLogic.PCM

/-- `OSSL_ENCODER_INSTANCE_get_encoder`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
The postcondition says that the result is canonical and hands the footprint back: a cell
that is only read as it was, any other cell without its value. -/
def OSSL_ENCODER_INSTANCE_get_encoder_inferred_spec (tags : TypeEnv) : PCMFnSpec where
  paramTys := OpenSSL.CryptoEncodeDecode.EncoderLib.sourceTU_fn_OSSL_ENCODER_INSTANCE_get_encoder.params.map (·.ty)
  retTy := OpenSSL.CryptoEncodeDecode.EncoderLib.sourceTU_fn_OSSL_ENCODER_INSTANCE_get_encoder.retTy
  ghost := BlockId × Nat × Frac × Val
  pre := fun g args =>
    ⌜args = [.ptr g.1 (Int64.ofInt (g.2.1 : Int))] ∧ g.2.1 < ptrDiffLimit⌝ ∗
    PointsTo tags g.1 (g.2.1 + 0) g.2.2.1 (.ptr (.typedef "OSSL_ENCODER" (.structTy "ossl_encoder_st"))) g.2.2.2
  post := fun g _ rv =>
    ⌜PCMRetCanon OpenSSL.CryptoEncodeDecode.EncoderLib.sourceTU_fn_OSSL_ENCODER_INSTANCE_get_encoder.retTy rv⌝ ∗
    PointsTo tags g.1 (g.2.1 + 0) g.2.2.1 (.ptr (.typedef "OSSL_ENCODER" (.structTy "ossl_encoder_st"))) g.2.2.2

theorem OSSL_ENCODER_INSTANCE_get_encoder_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat}
    (hfl0 : fieldLayout? prog.tags (.structTy "ossl_encoder_instance_st") "encoder" = some (0, (.ptr (.typedef "OSSL_ENCODER" (.structTy "ossl_encoder_st"))))) :
    PCMBodyValid prog cfg ext n "OSSL_ENCODER_INSTANCE_get_encoder" OpenSSL.CryptoEncodeDecode.EncoderLib.sourceTU_fn_OSSL_ENCODER_INSTANCE_get_encoder (OSSL_ENCODER_INSTANCE_get_encoder_inferred_spec prog.tags) := by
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

/-- `OSSL_ENCODER_INSTANCE_get_encoder_ctx`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
The postcondition says that the result is canonical and hands the footprint back: a cell
that is only read as it was, any other cell without its value. -/
def OSSL_ENCODER_INSTANCE_get_encoder_ctx_inferred_spec (tags : TypeEnv) : PCMFnSpec where
  paramTys := OpenSSL.CryptoEncodeDecode.EncoderLib.sourceTU_fn_OSSL_ENCODER_INSTANCE_get_encoder_ctx.params.map (·.ty)
  retTy := OpenSSL.CryptoEncodeDecode.EncoderLib.sourceTU_fn_OSSL_ENCODER_INSTANCE_get_encoder_ctx.retTy
  ghost := BlockId × Nat × Frac × Val
  pre := fun g args =>
    ⌜args = [.ptr g.1 (Int64.ofInt (g.2.1 : Int))] ∧ g.2.1 + 8 < ptrDiffLimit⌝ ∗
    PointsTo tags g.1 (g.2.1 + 8) g.2.2.1 (.ptr .void) g.2.2.2
  post := fun g _ rv =>
    ⌜PCMRetCanon OpenSSL.CryptoEncodeDecode.EncoderLib.sourceTU_fn_OSSL_ENCODER_INSTANCE_get_encoder_ctx.retTy rv⌝ ∗
    PointsTo tags g.1 (g.2.1 + 8) g.2.2.1 (.ptr .void) g.2.2.2

theorem OSSL_ENCODER_INSTANCE_get_encoder_ctx_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat}
    (hfl0 : fieldLayout? prog.tags (.structTy "ossl_encoder_instance_st") "encoderctx" = some (8, (.ptr .void))) :
    PCMBodyValid prog cfg ext n "OSSL_ENCODER_INSTANCE_get_encoder_ctx" OpenSSL.CryptoEncodeDecode.EncoderLib.sourceTU_fn_OSSL_ENCODER_INSTANCE_get_encoder_ctx (OSSL_ENCODER_INSTANCE_get_encoder_ctx_inferred_spec prog.tags) := by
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

/-- `OSSL_ENCODER_INSTANCE_get_output_structure`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
The postcondition says that the result is canonical and hands the footprint back: a cell
that is only read as it was, any other cell without its value. -/
def OSSL_ENCODER_INSTANCE_get_output_structure_inferred_spec (tags : TypeEnv) : PCMFnSpec where
  paramTys := OpenSSL.CryptoEncodeDecode.EncoderLib.sourceTU_fn_OSSL_ENCODER_INSTANCE_get_output_structure.params.map (·.ty)
  retTy := OpenSSL.CryptoEncodeDecode.EncoderLib.sourceTU_fn_OSSL_ENCODER_INSTANCE_get_output_structure.retTy
  ghost := BlockId × Nat × Frac × Val
  pre := fun g args =>
    ⌜args = [.ptr g.1 (Int64.ofInt (g.2.1 : Int))] ∧ g.2.1 + 24 < ptrDiffLimit⌝ ∗
    PointsTo tags g.1 (g.2.1 + 24) g.2.2.1 (.ptr (.const_ (.int .i8))) g.2.2.2
  post := fun g _ rv =>
    ⌜PCMRetCanon OpenSSL.CryptoEncodeDecode.EncoderLib.sourceTU_fn_OSSL_ENCODER_INSTANCE_get_output_structure.retTy rv⌝ ∗
    PointsTo tags g.1 (g.2.1 + 24) g.2.2.1 (.ptr (.const_ (.int .i8))) g.2.2.2

theorem OSSL_ENCODER_INSTANCE_get_output_structure_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat}
    (hfl0 : fieldLayout? prog.tags (.structTy "ossl_encoder_instance_st") "output_structure" = some (24, (.ptr (.const_ (.int .i8))))) :
    PCMBodyValid prog cfg ext n "OSSL_ENCODER_INSTANCE_get_output_structure" OpenSSL.CryptoEncodeDecode.EncoderLib.sourceTU_fn_OSSL_ENCODER_INSTANCE_get_output_structure (OSSL_ENCODER_INSTANCE_get_output_structure_inferred_spec prog.tags) := by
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

/-- `OSSL_ENCODER_INSTANCE_get_output_type`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
The postcondition says that the result is canonical and hands the footprint back: a cell
that is only read as it was, any other cell without its value. -/
def OSSL_ENCODER_INSTANCE_get_output_type_inferred_spec (tags : TypeEnv) : PCMFnSpec where
  paramTys := OpenSSL.CryptoEncodeDecode.EncoderLib.sourceTU_fn_OSSL_ENCODER_INSTANCE_get_output_type.params.map (·.ty)
  retTy := OpenSSL.CryptoEncodeDecode.EncoderLib.sourceTU_fn_OSSL_ENCODER_INSTANCE_get_output_type.retTy
  ghost := BlockId × Nat × Frac × Val
  pre := fun g args =>
    ⌜args = [.ptr g.1 (Int64.ofInt (g.2.1 : Int))] ∧ g.2.1 + 16 < ptrDiffLimit⌝ ∗
    PointsTo tags g.1 (g.2.1 + 16) g.2.2.1 (.ptr (.const_ (.int .i8))) g.2.2.2
  post := fun g _ rv =>
    ⌜PCMRetCanon OpenSSL.CryptoEncodeDecode.EncoderLib.sourceTU_fn_OSSL_ENCODER_INSTANCE_get_output_type.retTy rv⌝ ∗
    PointsTo tags g.1 (g.2.1 + 16) g.2.2.1 (.ptr (.const_ (.int .i8))) g.2.2.2

theorem OSSL_ENCODER_INSTANCE_get_output_type_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat}
    (hfl0 : fieldLayout? prog.tags (.structTy "ossl_encoder_instance_st") "output_type" = some (16, (.ptr (.const_ (.int .i8))))) :
    PCMBodyValid prog cfg ext n "OSSL_ENCODER_INSTANCE_get_output_type" OpenSSL.CryptoEncodeDecode.EncoderLib.sourceTU_fn_OSSL_ENCODER_INSTANCE_get_output_type (OSSL_ENCODER_INSTANCE_get_output_type_inferred_spec prog.tags) := by
  pcm_enter
  rcases _g with ⟨b0, o0, q, v0⟩
  have ⟨⟨heq, _hlim0⟩, _hSt⟩ := _hSt.elim_pure_sep_right
  dsimp only at heq _hSt _hlim0
  injection heq with _ha0 _
  subst _ha0
  pcm_run

end

end OpenSSL.Proof.Inferred.CryptoEncodeDecodeEncoderLib
