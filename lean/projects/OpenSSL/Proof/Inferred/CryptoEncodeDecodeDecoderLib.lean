import OpenSSL.Code.crypto.encode_decode.«decoder_lib.c»
import SepLogic.PCM.AutoSegment

/-!
# `crypto/encode_decode/decoder_lib.c`: bodies proved under an inferred footprint

`OSSL_DECODER_CTX_get_cleanup`, `OSSL_DECODER_CTX_get_construct`,
`OSSL_DECODER_CTX_get_construct_data`, `OSSL_DECODER_INSTANCE_get_decoder`,
`OSSL_DECODER_INSTANCE_get_decoder_ctx`, `OSSL_DECODER_INSTANCE_get_input_structure`,
`OSSL_DECODER_INSTANCE_get_input_type`, `decoder_sk_cmp`, `ossl_decoder_ctx_get_harderr`,
`ossl_decoder_ctx_set_harderr`.

Each specification and proof below is the output of `pcm_infer_fn` (`SepLogic.PCM.AutoInfer`)
on the function, as printed. The specification owns the cells the body touches and assumes
every pointer it dereferences valid and the cells disjoint, as its docstring says; the struct
layouts it uses are hypotheses. The proof is `pcm_run`.

These theorems are statements about the bodies in the PCM logic and are not conjuncts of the
project's safety goal (`OpenSSL/Safety.lean`).
-/

set_option maxRecDepth 100000
set_option maxHeartbeats 2000000

namespace OpenSSL.Proof.Inferred.CryptoEncodeDecodeDecoderLib

section

open C99 Machine C99.Sem C99.Spec C99.Proof C99.Logic SepLogic SepLogic.PCM

/-- `OSSL_DECODER_CTX_get_cleanup`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
The postcondition says that the result is canonical and hands the footprint back: a cell
that is only read as it was, any other cell without its value. -/
def OSSL_DECODER_CTX_get_cleanup_inferred_spec (tags : TypeEnv) : PCMFnSpec where
  paramTys := OpenSSL.CryptoEncodeDecode.DecoderLib.sourceTU_fn_OSSL_DECODER_CTX_get_cleanup.params.map (·.ty)
  retTy := OpenSSL.CryptoEncodeDecode.DecoderLib.sourceTU_fn_OSSL_DECODER_CTX_get_cleanup.retTy
  ghost := BlockId × Nat × Frac × Val
  pre := fun g args =>
    ⌜args = [.ptr g.1 (Int64.ofInt (g.2.1 : Int))] ∧ g.2.1 + 40 < ptrDiffLimit⌝ ∗
    PointsTo tags g.1 (g.2.1 + 40) g.2.2.1 (.typedef "OSSL_DECODER_CLEANUP *" (.fnPtr .void [(.ptr .void)] false)) g.2.2.2
  post := fun g _ rv =>
    ⌜PCMRetCanon OpenSSL.CryptoEncodeDecode.DecoderLib.sourceTU_fn_OSSL_DECODER_CTX_get_cleanup.retTy rv⌝ ∗
    PointsTo tags g.1 (g.2.1 + 40) g.2.2.1 (.typedef "OSSL_DECODER_CLEANUP *" (.fnPtr .void [(.ptr .void)] false)) g.2.2.2

theorem OSSL_DECODER_CTX_get_cleanup_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat}
    (hfl0 : fieldLayout? prog.tags (.structTy "ossl_decoder_ctx_st") "cleanup" = some (40, (.typedef "OSSL_DECODER_CLEANUP *" (.fnPtr .void [(.ptr .void)] false)))) :
    PCMBodyValid prog cfg ext n "OSSL_DECODER_CTX_get_cleanup" OpenSSL.CryptoEncodeDecode.DecoderLib.sourceTU_fn_OSSL_DECODER_CTX_get_cleanup (OSSL_DECODER_CTX_get_cleanup_inferred_spec prog.tags) := by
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

/-- `OSSL_DECODER_CTX_get_construct`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
The postcondition says that the result is canonical and hands the footprint back: a cell
that is only read as it was, any other cell without its value. -/
def OSSL_DECODER_CTX_get_construct_inferred_spec (tags : TypeEnv) : PCMFnSpec where
  paramTys := OpenSSL.CryptoEncodeDecode.DecoderLib.sourceTU_fn_OSSL_DECODER_CTX_get_construct.params.map (·.ty)
  retTy := OpenSSL.CryptoEncodeDecode.DecoderLib.sourceTU_fn_OSSL_DECODER_CTX_get_construct.retTy
  ghost := BlockId × Nat × Frac × Val
  pre := fun g args =>
    ⌜args = [.ptr g.1 (Int64.ofInt (g.2.1 : Int))] ∧ g.2.1 + 32 < ptrDiffLimit⌝ ∗
    PointsTo tags g.1 (g.2.1 + 32) g.2.2.1 (.typedef "OSSL_DECODER_CONSTRUCT *" (.fnPtr (.int .i32) [(.ptr (.typedef "OSSL_DECODER_INSTANCE" (.structTy "ossl_decoder_instance_st"))), (.ptr (.const_ (.typedef "OSSL_PARAM" (.structTy "ossl_param_st")))), (.ptr .void)] false)) g.2.2.2
  post := fun g _ rv =>
    ⌜PCMRetCanon OpenSSL.CryptoEncodeDecode.DecoderLib.sourceTU_fn_OSSL_DECODER_CTX_get_construct.retTy rv⌝ ∗
    PointsTo tags g.1 (g.2.1 + 32) g.2.2.1 (.typedef "OSSL_DECODER_CONSTRUCT *" (.fnPtr (.int .i32) [(.ptr (.typedef "OSSL_DECODER_INSTANCE" (.structTy "ossl_decoder_instance_st"))), (.ptr (.const_ (.typedef "OSSL_PARAM" (.structTy "ossl_param_st")))), (.ptr .void)] false)) g.2.2.2

theorem OSSL_DECODER_CTX_get_construct_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat}
    (hfl0 : fieldLayout? prog.tags (.structTy "ossl_decoder_ctx_st") "construct" = some (32, (.typedef "OSSL_DECODER_CONSTRUCT *" (.fnPtr (.int .i32) [(.ptr (.typedef "OSSL_DECODER_INSTANCE" (.structTy "ossl_decoder_instance_st"))), (.ptr (.const_ (.typedef "OSSL_PARAM" (.structTy "ossl_param_st")))), (.ptr .void)] false)))) :
    PCMBodyValid prog cfg ext n "OSSL_DECODER_CTX_get_construct" OpenSSL.CryptoEncodeDecode.DecoderLib.sourceTU_fn_OSSL_DECODER_CTX_get_construct (OSSL_DECODER_CTX_get_construct_inferred_spec prog.tags) := by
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

/-- `OSSL_DECODER_CTX_get_construct_data`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
The postcondition says that the result is canonical and hands the footprint back: a cell
that is only read as it was, any other cell without its value. -/
def OSSL_DECODER_CTX_get_construct_data_inferred_spec (tags : TypeEnv) : PCMFnSpec where
  paramTys := OpenSSL.CryptoEncodeDecode.DecoderLib.sourceTU_fn_OSSL_DECODER_CTX_get_construct_data.params.map (·.ty)
  retTy := OpenSSL.CryptoEncodeDecode.DecoderLib.sourceTU_fn_OSSL_DECODER_CTX_get_construct_data.retTy
  ghost := BlockId × Nat × Frac × Val
  pre := fun g args =>
    ⌜args = [.ptr g.1 (Int64.ofInt (g.2.1 : Int))] ∧ g.2.1 + 48 < ptrDiffLimit⌝ ∗
    PointsTo tags g.1 (g.2.1 + 48) g.2.2.1 (.ptr .void) g.2.2.2
  post := fun g _ rv =>
    ⌜PCMRetCanon OpenSSL.CryptoEncodeDecode.DecoderLib.sourceTU_fn_OSSL_DECODER_CTX_get_construct_data.retTy rv⌝ ∗
    PointsTo tags g.1 (g.2.1 + 48) g.2.2.1 (.ptr .void) g.2.2.2

theorem OSSL_DECODER_CTX_get_construct_data_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat}
    (hfl0 : fieldLayout? prog.tags (.structTy "ossl_decoder_ctx_st") "construct_data" = some (48, (.ptr .void))) :
    PCMBodyValid prog cfg ext n "OSSL_DECODER_CTX_get_construct_data" OpenSSL.CryptoEncodeDecode.DecoderLib.sourceTU_fn_OSSL_DECODER_CTX_get_construct_data (OSSL_DECODER_CTX_get_construct_data_inferred_spec prog.tags) := by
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

/-- `OSSL_DECODER_INSTANCE_get_decoder`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
The postcondition says that the result is canonical and hands the footprint back: a cell
that is only read as it was, any other cell without its value. -/
def OSSL_DECODER_INSTANCE_get_decoder_inferred_spec (tags : TypeEnv) : PCMFnSpec where
  paramTys := OpenSSL.CryptoEncodeDecode.DecoderLib.sourceTU_fn_OSSL_DECODER_INSTANCE_get_decoder.params.map (·.ty)
  retTy := OpenSSL.CryptoEncodeDecode.DecoderLib.sourceTU_fn_OSSL_DECODER_INSTANCE_get_decoder.retTy
  ghost := BlockId × Nat × Frac × Val
  pre := fun g args =>
    ⌜args = [.ptr g.1 (Int64.ofInt (g.2.1 : Int))] ∧ g.2.1 < ptrDiffLimit⌝ ∗
    PointsTo tags g.1 (g.2.1 + 0) g.2.2.1 (.ptr (.typedef "OSSL_DECODER" (.structTy "ossl_decoder_st"))) g.2.2.2
  post := fun g _ rv =>
    ⌜PCMRetCanon OpenSSL.CryptoEncodeDecode.DecoderLib.sourceTU_fn_OSSL_DECODER_INSTANCE_get_decoder.retTy rv⌝ ∗
    PointsTo tags g.1 (g.2.1 + 0) g.2.2.1 (.ptr (.typedef "OSSL_DECODER" (.structTy "ossl_decoder_st"))) g.2.2.2

theorem OSSL_DECODER_INSTANCE_get_decoder_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat}
    (hfl0 : fieldLayout? prog.tags (.structTy "ossl_decoder_instance_st") "decoder" = some (0, (.ptr (.typedef "OSSL_DECODER" (.structTy "ossl_decoder_st"))))) :
    PCMBodyValid prog cfg ext n "OSSL_DECODER_INSTANCE_get_decoder" OpenSSL.CryptoEncodeDecode.DecoderLib.sourceTU_fn_OSSL_DECODER_INSTANCE_get_decoder (OSSL_DECODER_INSTANCE_get_decoder_inferred_spec prog.tags) := by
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

/-- `OSSL_DECODER_INSTANCE_get_decoder_ctx`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
The postcondition says that the result is canonical and hands the footprint back: a cell
that is only read as it was, any other cell without its value. -/
def OSSL_DECODER_INSTANCE_get_decoder_ctx_inferred_spec (tags : TypeEnv) : PCMFnSpec where
  paramTys := OpenSSL.CryptoEncodeDecode.DecoderLib.sourceTU_fn_OSSL_DECODER_INSTANCE_get_decoder_ctx.params.map (·.ty)
  retTy := OpenSSL.CryptoEncodeDecode.DecoderLib.sourceTU_fn_OSSL_DECODER_INSTANCE_get_decoder_ctx.retTy
  ghost := BlockId × Nat × Frac × Val
  pre := fun g args =>
    ⌜args = [.ptr g.1 (Int64.ofInt (g.2.1 : Int))] ∧ g.2.1 + 8 < ptrDiffLimit⌝ ∗
    PointsTo tags g.1 (g.2.1 + 8) g.2.2.1 (.ptr .void) g.2.2.2
  post := fun g _ rv =>
    ⌜PCMRetCanon OpenSSL.CryptoEncodeDecode.DecoderLib.sourceTU_fn_OSSL_DECODER_INSTANCE_get_decoder_ctx.retTy rv⌝ ∗
    PointsTo tags g.1 (g.2.1 + 8) g.2.2.1 (.ptr .void) g.2.2.2

theorem OSSL_DECODER_INSTANCE_get_decoder_ctx_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat}
    (hfl0 : fieldLayout? prog.tags (.structTy "ossl_decoder_instance_st") "decoderctx" = some (8, (.ptr .void))) :
    PCMBodyValid prog cfg ext n "OSSL_DECODER_INSTANCE_get_decoder_ctx" OpenSSL.CryptoEncodeDecode.DecoderLib.sourceTU_fn_OSSL_DECODER_INSTANCE_get_decoder_ctx (OSSL_DECODER_INSTANCE_get_decoder_ctx_inferred_spec prog.tags) := by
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

/-- `OSSL_DECODER_INSTANCE_get_input_structure`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
The postcondition says that the result is canonical and hands the footprint back: a cell
that is only read as it was, any other cell without its value. -/
def OSSL_DECODER_INSTANCE_get_input_structure_inferred_spec (tags : TypeEnv) : PCMFnSpec where
  paramTys := OpenSSL.CryptoEncodeDecode.DecoderLib.sourceTU_fn_OSSL_DECODER_INSTANCE_get_input_structure.params.map (·.ty)
  retTy := OpenSSL.CryptoEncodeDecode.DecoderLib.sourceTU_fn_OSSL_DECODER_INSTANCE_get_input_structure.retTy
  ghost := BlockId × Nat × BlockId × Nat × Frac × Val × BitVec 8
  pre := fun g args =>
    ⌜args = [.ptr g.1 (Int64.ofInt (g.2.1 : Int)), .ptr g.2.2.1 (Int64.ofInt (g.2.2.2.1 : Int))] ∧ g.2.1 + 44 < ptrDiffLimit ∧ g.2.2.2.1 < ptrDiffLimit⌝ ∗
    PointsTo tags g.1 (g.2.1 + 24) g.2.2.2.2.1 (.ptr (.const_ (.int .i8))) g.2.2.2.2.2.1 ∗
    PointsTo tags g.1 (g.2.1 + 44) g.2.2.2.2.1 (.int .u8) (.int .u8 g.2.2.2.2.2.2) ∗
    PointsToAny tags g.2.2.1 (g.2.2.2.1 + 0) (.int .i32)
  post := fun g _ rv =>
    ⌜PCMRetCanon OpenSSL.CryptoEncodeDecode.DecoderLib.sourceTU_fn_OSSL_DECODER_INSTANCE_get_input_structure.retTy rv⌝ ∗
    PointsTo tags g.1 (g.2.1 + 24) g.2.2.2.2.1 (.ptr (.const_ (.int .i8))) g.2.2.2.2.2.1 ∗
    PointsTo tags g.1 (g.2.1 + 44) g.2.2.2.2.1 (.int .u8) (.int .u8 g.2.2.2.2.2.2) ∗
    PointsToAny tags g.2.2.1 (g.2.2.2.1 + 0) (.int .i32)

theorem OSSL_DECODER_INSTANCE_get_input_structure_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat}
    (hfl0 : fieldLayout? prog.tags (.structTy "ossl_decoder_instance_st") "flag_input_structure_was_set" = some (44, (.bitField (.int .u32) 1 0)))
    (hfl1 : fieldLayout? prog.tags (.structTy "ossl_decoder_instance_st") "input_structure" = some (24, (.ptr (.const_ (.int .i8))))) :
    PCMBodyValid prog cfg ext n "OSSL_DECODER_INSTANCE_get_input_structure" OpenSSL.CryptoEncodeDecode.DecoderLib.sourceTU_fn_OSSL_DECODER_INSTANCE_get_input_structure (OSSL_DECODER_INSTANCE_get_input_structure_inferred_spec prog.tags) := by
  pcm_enter
  rcases _g with ⟨b0, o0, b1, o1, q, v2, v0⟩
  have ⟨⟨heq, _hlim0, _hlim1⟩, _hSt⟩ := _hSt.elim_pure_sep_right
  dsimp only at heq _hSt _hlim0 _hlim1
  injection heq with _ha0 heq
  injection heq with _ha1 _
  subst _ha0
  subst _ha1
  pcm_run

end

section

open C99 Machine C99.Sem C99.Spec C99.Proof C99.Logic SepLogic SepLogic.PCM

/-- `OSSL_DECODER_INSTANCE_get_input_type`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
The postcondition says that the result is canonical and hands the footprint back: a cell
that is only read as it was, any other cell without its value. -/
def OSSL_DECODER_INSTANCE_get_input_type_inferred_spec (tags : TypeEnv) : PCMFnSpec where
  paramTys := OpenSSL.CryptoEncodeDecode.DecoderLib.sourceTU_fn_OSSL_DECODER_INSTANCE_get_input_type.params.map (·.ty)
  retTy := OpenSSL.CryptoEncodeDecode.DecoderLib.sourceTU_fn_OSSL_DECODER_INSTANCE_get_input_type.retTy
  ghost := BlockId × Nat × Frac × Val
  pre := fun g args =>
    ⌜args = [.ptr g.1 (Int64.ofInt (g.2.1 : Int))] ∧ g.2.1 + 16 < ptrDiffLimit⌝ ∗
    PointsTo tags g.1 (g.2.1 + 16) g.2.2.1 (.ptr (.const_ (.int .i8))) g.2.2.2
  post := fun g _ rv =>
    ⌜PCMRetCanon OpenSSL.CryptoEncodeDecode.DecoderLib.sourceTU_fn_OSSL_DECODER_INSTANCE_get_input_type.retTy rv⌝ ∗
    PointsTo tags g.1 (g.2.1 + 16) g.2.2.1 (.ptr (.const_ (.int .i8))) g.2.2.2

theorem OSSL_DECODER_INSTANCE_get_input_type_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat}
    (hfl0 : fieldLayout? prog.tags (.structTy "ossl_decoder_instance_st") "input_type" = some (16, (.ptr (.const_ (.int .i8))))) :
    PCMBodyValid prog cfg ext n "OSSL_DECODER_INSTANCE_get_input_type" OpenSSL.CryptoEncodeDecode.DecoderLib.sourceTU_fn_OSSL_DECODER_INSTANCE_get_input_type (OSSL_DECODER_INSTANCE_get_input_type_inferred_spec prog.tags) := by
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

/-- `decoder_sk_cmp`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
The pure part ends with the 2 conditions under which the arithmetic and the indexing of the body are defined
(no signed overflow, no shift out of range, no division by zero, no index out of its array): the body is not safe
without them, and a caller has to establish them.
The postcondition says that the result is canonical and hands the footprint back: a cell
that is only read as it was, any other cell without its value. -/
def decoder_sk_cmp_inferred_spec (tags : TypeEnv) : PCMFnSpec where
  paramTys := OpenSSL.CryptoEncodeDecode.DecoderLib.sourceTU_fn_decoder_sk_cmp.params.map (·.ty)
  retTy := OpenSSL.CryptoEncodeDecode.DecoderLib.sourceTU_fn_decoder_sk_cmp.retTy
  ghost := BlockId × Nat × BlockId × Nat × BlockId × Nat × BlockId × Nat × Frac × BitVec 32 × BitVec 32 × BitVec 32 × BitVec 32
  pre := fun g args =>
    ⌜args = [.ptr g.1 (Int64.ofInt (g.2.1 : Int)), .ptr g.2.2.1 (Int64.ofInt (g.2.2.2.1 : Int))] ∧ g.2.1 < ptrDiffLimit ∧ g.2.2.2.1 < ptrDiffLimit ∧ g.2.2.2.2.2.1 + 40 < ptrDiffLimit ∧ g.2.2.2.2.2.2.2.1 + 40 < ptrDiffLimit ∧ (-2147483648 ≤ g.2.2.2.2.2.2.2.2.2.1.toInt - g.2.2.2.2.2.2.2.2.2.2.2.1.toInt ∧ g.2.2.2.2.2.2.2.2.2.1.toInt - g.2.2.2.2.2.2.2.2.2.2.2.1.toInt ≤ 2147483647) ∧ (¬g.2.2.2.2.2.2.2.2.2.2.1.toInt = g.2.2.2.2.2.2.2.2.2.2.2.2.toInt → -2147483648 ≤ g.2.2.2.2.2.2.2.2.2.2.1.toInt - g.2.2.2.2.2.2.2.2.2.2.2.2.toInt ∧ g.2.2.2.2.2.2.2.2.2.2.1.toInt - g.2.2.2.2.2.2.2.2.2.2.2.2.toInt ≤ 2147483647)⌝ ∗
    PointsTo tags g.1 (g.2.1 + 0) g.2.2.2.2.2.2.2.2.1 (.const_ (.ptr (.const_ (.typedef "OSSL_DECODER_INSTANCE" (.structTy "ossl_decoder_instance_st"))))) (.ptr g.2.2.2.2.1 (Int64.ofInt (g.2.2.2.2.2.1 : Int))) ∗
    PointsTo tags g.2.2.1 (g.2.2.2.1 + 0) g.2.2.2.2.2.2.2.2.1 (.const_ (.ptr (.const_ (.typedef "OSSL_DECODER_INSTANCE" (.structTy "ossl_decoder_instance_st"))))) (.ptr g.2.2.2.2.2.2.1 (Int64.ofInt (g.2.2.2.2.2.2.2.1 : Int))) ∗
    PointsTo tags g.2.2.2.2.1 (g.2.2.2.2.2.1 + 36) g.2.2.2.2.2.2.2.2.1 (.int .i32) (.int .i32 g.2.2.2.2.2.2.2.2.2.1) ∗
    PointsTo tags g.2.2.2.2.1 (g.2.2.2.2.2.1 + 40) g.2.2.2.2.2.2.2.2.1 (.int .i32) (.int .i32 g.2.2.2.2.2.2.2.2.2.2.1) ∗
    PointsTo tags g.2.2.2.2.2.2.1 (g.2.2.2.2.2.2.2.1 + 36) g.2.2.2.2.2.2.2.2.1 (.int .i32) (.int .i32 g.2.2.2.2.2.2.2.2.2.2.2.1) ∗
    PointsTo tags g.2.2.2.2.2.2.1 (g.2.2.2.2.2.2.2.1 + 40) g.2.2.2.2.2.2.2.2.1 (.int .i32) (.int .i32 g.2.2.2.2.2.2.2.2.2.2.2.2)
  post := fun g _ rv =>
    ⌜PCMRetCanon OpenSSL.CryptoEncodeDecode.DecoderLib.sourceTU_fn_decoder_sk_cmp.retTy rv⌝ ∗
    PointsTo tags g.1 (g.2.1 + 0) g.2.2.2.2.2.2.2.2.1 (.const_ (.ptr (.const_ (.typedef "OSSL_DECODER_INSTANCE" (.structTy "ossl_decoder_instance_st"))))) (.ptr g.2.2.2.2.1 (Int64.ofInt (g.2.2.2.2.2.1 : Int))) ∗
    PointsTo tags g.2.2.1 (g.2.2.2.1 + 0) g.2.2.2.2.2.2.2.2.1 (.const_ (.ptr (.const_ (.typedef "OSSL_DECODER_INSTANCE" (.structTy "ossl_decoder_instance_st"))))) (.ptr g.2.2.2.2.2.2.1 (Int64.ofInt (g.2.2.2.2.2.2.2.1 : Int))) ∗
    PointsTo tags g.2.2.2.2.1 (g.2.2.2.2.2.1 + 36) g.2.2.2.2.2.2.2.2.1 (.int .i32) (.int .i32 g.2.2.2.2.2.2.2.2.2.1) ∗
    PointsTo tags g.2.2.2.2.1 (g.2.2.2.2.2.1 + 40) g.2.2.2.2.2.2.2.2.1 (.int .i32) (.int .i32 g.2.2.2.2.2.2.2.2.2.2.1) ∗
    PointsTo tags g.2.2.2.2.2.2.1 (g.2.2.2.2.2.2.2.1 + 36) g.2.2.2.2.2.2.2.2.1 (.int .i32) (.int .i32 g.2.2.2.2.2.2.2.2.2.2.2.1) ∗
    PointsTo tags g.2.2.2.2.2.2.1 (g.2.2.2.2.2.2.2.1 + 40) g.2.2.2.2.2.2.2.2.1 (.int .i32) (.int .i32 g.2.2.2.2.2.2.2.2.2.2.2.2)

theorem decoder_sk_cmp_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat}
    (hfl0 : fieldLayout? prog.tags (.structTy "ossl_decoder_instance_st") "score" = some (40, (.int .i32)))
    (hfl1 : fieldLayout? prog.tags (.structTy "ossl_decoder_instance_st") "order" = some (36, (.int .i32))) :
    PCMBodyValid prog cfg ext n "decoder_sk_cmp" OpenSSL.CryptoEncodeDecode.DecoderLib.sourceTU_fn_decoder_sk_cmp (decoder_sk_cmp_inferred_spec prog.tags) := by
  pcm_enter
  rcases _g with ⟨b0, o0, b1, o1, b2, o2, b3, o3, q, v4, v1, v5, v3⟩
  have ⟨⟨heq, _hlim0, _hlim1, _hlim2, _hlim3, _hreq0, _hreq1⟩, _hSt⟩ := _hSt.elim_pure_sep_right
  dsimp only at heq _hSt _hlim0 _hlim1 _hlim2 _hlim3 _hreq0 _hreq1
  injection heq with _ha0 heq
  injection heq with _ha1 _
  subst _ha0
  subst _ha1
  pcm_run

end

section

open C99 Machine C99.Sem C99.Spec C99.Proof C99.Logic SepLogic SepLogic.PCM

/-- `ossl_decoder_ctx_get_harderr`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
The postcondition says that the result is canonical and hands the footprint back: a cell
that is only read as it was, any other cell without its value. -/
def ossl_decoder_ctx_get_harderr_inferred_spec (tags : TypeEnv) : PCMFnSpec where
  paramTys := OpenSSL.CryptoEncodeDecode.DecoderLib.sourceTU_fn_ossl_decoder_ctx_get_harderr.params.map (·.ty)
  retTy := OpenSSL.CryptoEncodeDecode.DecoderLib.sourceTU_fn_ossl_decoder_ctx_get_harderr.retTy
  ghost := BlockId × Nat × Frac × BitVec 32
  pre := fun g args =>
    ⌜args = [.ptr g.1 (Int64.ofInt (g.2.1 : Int))] ∧ g.2.1 + 104 < ptrDiffLimit⌝ ∗
    PointsTo tags g.1 (g.2.1 + 104) g.2.2.1 (.int .i32) (.int .i32 g.2.2.2)
  post := fun g _ rv =>
    ⌜PCMRetCanon OpenSSL.CryptoEncodeDecode.DecoderLib.sourceTU_fn_ossl_decoder_ctx_get_harderr.retTy rv⌝ ∗
    PointsTo tags g.1 (g.2.1 + 104) g.2.2.1 (.int .i32) (.int .i32 g.2.2.2)

theorem ossl_decoder_ctx_get_harderr_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat}
    (hfl0 : fieldLayout? prog.tags (.structTy "ossl_decoder_ctx_st") "harderr" = some (104, (.int .i32))) :
    PCMBodyValid prog cfg ext n "ossl_decoder_ctx_get_harderr" OpenSSL.CryptoEncodeDecode.DecoderLib.sourceTU_fn_ossl_decoder_ctx_get_harderr (ossl_decoder_ctx_get_harderr_inferred_spec prog.tags) := by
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

/-- `ossl_decoder_ctx_set_harderr`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
The postcondition says that the result is canonical and hands the footprint back: a cell
that is only read as it was, any other cell without its value. -/
def ossl_decoder_ctx_set_harderr_inferred_spec (tags : TypeEnv) : PCMFnSpec where
  paramTys := OpenSSL.CryptoEncodeDecode.DecoderLib.sourceTU_fn_ossl_decoder_ctx_set_harderr.params.map (·.ty)
  retTy := OpenSSL.CryptoEncodeDecode.DecoderLib.sourceTU_fn_ossl_decoder_ctx_set_harderr.retTy
  ghost := BlockId × Nat
  pre := fun g args =>
    ⌜args = [.ptr g.1 (Int64.ofInt (g.2 : Int))] ∧ g.2 + 104 < ptrDiffLimit⌝ ∗
    PointsToAny tags g.1 (g.2 + 104) (.int .i32)
  post := fun g _ rv =>
    ⌜PCMRetCanon OpenSSL.CryptoEncodeDecode.DecoderLib.sourceTU_fn_ossl_decoder_ctx_set_harderr.retTy rv⌝ ∗
    PointsToAny tags g.1 (g.2 + 104) (.int .i32)

theorem ossl_decoder_ctx_set_harderr_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat}
    (hfl0 : fieldLayout? prog.tags (.structTy "ossl_decoder_ctx_st") "harderr" = some (104, (.int .i32))) :
    PCMBodyValid prog cfg ext n "ossl_decoder_ctx_set_harderr" OpenSSL.CryptoEncodeDecode.DecoderLib.sourceTU_fn_ossl_decoder_ctx_set_harderr (ossl_decoder_ctx_set_harderr_inferred_spec prog.tags) := by
  pcm_enter
  rcases _g with ⟨b0, o0⟩
  have ⟨⟨heq, _hlim0⟩, _hSt⟩ := _hSt.elim_pure_sep_right
  dsimp only at heq _hSt _hlim0
  injection heq with _ha0 _
  subst _ha0
  pcm_run

end

end OpenSSL.Proof.Inferred.CryptoEncodeDecodeDecoderLib
