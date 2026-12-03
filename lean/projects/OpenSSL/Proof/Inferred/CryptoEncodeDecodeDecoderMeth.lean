import OpenSSL.Code.crypto.encode_decode.«decoder_meth.c»
import SepLogic.PCM.AutoSegment

/-!
# `crypto/encode_decode/decoder_meth.c`: bodies proved under an inferred footprint

`OSSL_DECODER_get0_description`, `OSSL_DECODER_get0_name`, `OSSL_FUNC_decoder_decode`,
`OSSL_FUNC_decoder_does_selection`, `OSSL_FUNC_decoder_export_object`,
`OSSL_FUNC_decoder_freectx`, `OSSL_FUNC_decoder_get_params`, `OSSL_FUNC_decoder_gettable_params`,
`OSSL_FUNC_decoder_newctx`, `OSSL_FUNC_decoder_set_ctx_params`,
`OSSL_FUNC_decoder_settable_ctx_params`.

Each specification and proof below is the output of `pcm_infer_fn` (`SepLogic.PCM.AutoInfer`)
on the function, as printed. The specification owns the cells the body touches and assumes
every pointer it dereferences valid and the cells disjoint, as its docstring says; the struct
layouts it uses are hypotheses. The proof is `pcm_run`.

These theorems are statements about the bodies in the PCM logic and are not conjuncts of the
project's safety goal (`OpenSSL/Safety.lean`).
-/

set_option maxRecDepth 100000
set_option maxHeartbeats 2000000

namespace OpenSSL.Proof.Inferred.CryptoEncodeDecodeDecoderMeth

section

open C99 Machine C99.Sem C99.Spec C99.Proof C99.Logic SepLogic SepLogic.PCM

/-- `OSSL_DECODER_get0_description`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
The postcondition says that the result is canonical and hands the footprint back: a cell
that is only read as it was, any other cell without its value. -/
def OSSL_DECODER_get0_description_inferred_spec (tags : TypeEnv) : PCMFnSpec where
  paramTys := OpenSSL.CryptoEncodeDecode.DecoderMeth.sourceTU_fn_OSSL_DECODER_get0_description.params.map (·.ty)
  retTy := OpenSSL.CryptoEncodeDecode.DecoderMeth.sourceTU_fn_OSSL_DECODER_get0_description.retTy
  ghost := BlockId × Nat × BlockId × Nat × Frac × Val
  pre := fun g args =>
    ⌜args = [.ptr g.1 (Int64.ofInt (g.2.1 : Int))] ∧ g.2.1 + 24 < ptrDiffLimit ∧ g.2.2.2.1 + 24 < ptrDiffLimit⌝ ∗
    PointsTo tags g.1 (g.2.1 + 24) g.2.2.2.2.1 (.ptr (.const_ (.typedef "OSSL_ALGORITHM" (.structTy "ossl_algorithm_st")))) (.ptr g.2.2.1 (Int64.ofInt (g.2.2.2.1 : Int))) ∗
    PointsTo tags g.2.2.1 (g.2.2.2.1 + 24) g.2.2.2.2.1 (.ptr (.const_ (.int .i8))) g.2.2.2.2.2
  post := fun g _ rv =>
    ⌜PCMRetCanon OpenSSL.CryptoEncodeDecode.DecoderMeth.sourceTU_fn_OSSL_DECODER_get0_description.retTy rv⌝ ∗
    PointsTo tags g.1 (g.2.1 + 24) g.2.2.2.2.1 (.ptr (.const_ (.typedef "OSSL_ALGORITHM" (.structTy "ossl_algorithm_st")))) (.ptr g.2.2.1 (Int64.ofInt (g.2.2.2.1 : Int))) ∗
    PointsTo tags g.2.2.1 (g.2.2.2.1 + 24) g.2.2.2.2.1 (.ptr (.const_ (.int .i8))) g.2.2.2.2.2

theorem OSSL_DECODER_get0_description_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat}
    (hfl0 : fieldLayout? prog.tags (.structTy "ossl_decoder_st") "base" = some (0, (.structTy "ossl_endecode_base_st")))
    (hfl1 : fieldLayout? prog.tags (.structTy "ossl_endecode_base_st") "algodef" = some (24, (.ptr (.const_ (.typedef "OSSL_ALGORITHM" (.structTy "ossl_algorithm_st"))))))
    (hfl2 : fieldLayout? prog.tags (.structTy "ossl_algorithm_st") "algorithm_description" = some (24, (.ptr (.const_ (.int .i8))))) :
    PCMBodyValid prog cfg ext n "OSSL_DECODER_get0_description" OpenSSL.CryptoEncodeDecode.DecoderMeth.sourceTU_fn_OSSL_DECODER_get0_description (OSSL_DECODER_get0_description_inferred_spec prog.tags) := by
  pcm_enter
  rcases _g with ⟨b0, o0, b1, o1, q, v1⟩
  have ⟨⟨heq, _hlim0, _hlim1⟩, _hSt⟩ := _hSt.elim_pure_sep_right
  dsimp only at heq _hSt _hlim0 _hlim1
  injection heq with _ha0 _
  subst _ha0
  pcm_run

end

section

open C99 Machine C99.Sem C99.Spec C99.Proof C99.Logic SepLogic SepLogic.PCM

/-- `OSSL_DECODER_get0_name`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
The postcondition says that the result is canonical and hands the footprint back: a cell
that is only read as it was, any other cell without its value. -/
def OSSL_DECODER_get0_name_inferred_spec (tags : TypeEnv) : PCMFnSpec where
  paramTys := OpenSSL.CryptoEncodeDecode.DecoderMeth.sourceTU_fn_OSSL_DECODER_get0_name.params.map (·.ty)
  retTy := OpenSSL.CryptoEncodeDecode.DecoderMeth.sourceTU_fn_OSSL_DECODER_get0_name.retTy
  ghost := BlockId × Nat × Frac × Val
  pre := fun g args =>
    ⌜args = [.ptr g.1 (Int64.ofInt (g.2.1 : Int))] ∧ g.2.1 + 16 < ptrDiffLimit⌝ ∗
    PointsTo tags g.1 (g.2.1 + 16) g.2.2.1 (.ptr (.int .i8)) g.2.2.2
  post := fun g _ rv =>
    ⌜PCMRetCanon OpenSSL.CryptoEncodeDecode.DecoderMeth.sourceTU_fn_OSSL_DECODER_get0_name.retTy rv⌝ ∗
    PointsTo tags g.1 (g.2.1 + 16) g.2.2.1 (.ptr (.int .i8)) g.2.2.2

theorem OSSL_DECODER_get0_name_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat}
    (hfl0 : fieldLayout? prog.tags (.structTy "ossl_decoder_st") "base" = some (0, (.structTy "ossl_endecode_base_st")))
    (hfl1 : fieldLayout? prog.tags (.structTy "ossl_endecode_base_st") "name" = some (16, (.ptr (.int .i8)))) :
    PCMBodyValid prog cfg ext n "OSSL_DECODER_get0_name" OpenSSL.CryptoEncodeDecode.DecoderMeth.sourceTU_fn_OSSL_DECODER_get0_name (OSSL_DECODER_get0_name_inferred_spec prog.tags) := by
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

/-- `OSSL_FUNC_decoder_decode`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
The postcondition says that the result is canonical and hands the footprint back: a cell
that is only read as it was, any other cell without its value. -/
def OSSL_FUNC_decoder_decode_inferred_spec (tags : TypeEnv) : PCMFnSpec where
  paramTys := OpenSSL.CryptoEncodeDecode.DecoderMeth.sourceTU_fn_OSSL_FUNC_decoder_decode.params.map (·.ty)
  retTy := OpenSSL.CryptoEncodeDecode.DecoderMeth.sourceTU_fn_OSSL_FUNC_decoder_decode.retTy
  ghost := BlockId × Nat × Frac × Val
  pre := fun g args =>
    ⌜args = [.ptr g.1 (Int64.ofInt (g.2.1 : Int))] ∧ g.2.1 + 8 < ptrDiffLimit⌝ ∗
    PointsTo tags g.1 (g.2.1 + 8) g.2.2.1 (.fnPtr .void [] false) g.2.2.2
  post := fun g _ rv =>
    ⌜PCMRetCanon OpenSSL.CryptoEncodeDecode.DecoderMeth.sourceTU_fn_OSSL_FUNC_decoder_decode.retTy rv⌝ ∗
    PointsTo tags g.1 (g.2.1 + 8) g.2.2.1 (.fnPtr .void [] false) g.2.2.2

theorem OSSL_FUNC_decoder_decode_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat}
    (hfl0 : fieldLayout? prog.tags (.structTy "ossl_dispatch_st") "function" = some (8, (.fnPtr .void [] false))) :
    PCMBodyValid prog cfg ext n "OSSL_FUNC_decoder_decode" OpenSSL.CryptoEncodeDecode.DecoderMeth.sourceTU_fn_OSSL_FUNC_decoder_decode (OSSL_FUNC_decoder_decode_inferred_spec prog.tags) := by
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

/-- `OSSL_FUNC_decoder_does_selection`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
The postcondition says that the result is canonical and hands the footprint back: a cell
that is only read as it was, any other cell without its value. -/
def OSSL_FUNC_decoder_does_selection_inferred_spec (tags : TypeEnv) : PCMFnSpec where
  paramTys := OpenSSL.CryptoEncodeDecode.DecoderMeth.sourceTU_fn_OSSL_FUNC_decoder_does_selection.params.map (·.ty)
  retTy := OpenSSL.CryptoEncodeDecode.DecoderMeth.sourceTU_fn_OSSL_FUNC_decoder_does_selection.retTy
  ghost := BlockId × Nat × Frac × Val
  pre := fun g args =>
    ⌜args = [.ptr g.1 (Int64.ofInt (g.2.1 : Int))] ∧ g.2.1 + 8 < ptrDiffLimit⌝ ∗
    PointsTo tags g.1 (g.2.1 + 8) g.2.2.1 (.fnPtr .void [] false) g.2.2.2
  post := fun g _ rv =>
    ⌜PCMRetCanon OpenSSL.CryptoEncodeDecode.DecoderMeth.sourceTU_fn_OSSL_FUNC_decoder_does_selection.retTy rv⌝ ∗
    PointsTo tags g.1 (g.2.1 + 8) g.2.2.1 (.fnPtr .void [] false) g.2.2.2

theorem OSSL_FUNC_decoder_does_selection_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat}
    (hfl0 : fieldLayout? prog.tags (.structTy "ossl_dispatch_st") "function" = some (8, (.fnPtr .void [] false))) :
    PCMBodyValid prog cfg ext n "OSSL_FUNC_decoder_does_selection" OpenSSL.CryptoEncodeDecode.DecoderMeth.sourceTU_fn_OSSL_FUNC_decoder_does_selection (OSSL_FUNC_decoder_does_selection_inferred_spec prog.tags) := by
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

/-- `OSSL_FUNC_decoder_export_object`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
The postcondition says that the result is canonical and hands the footprint back: a cell
that is only read as it was, any other cell without its value. -/
def OSSL_FUNC_decoder_export_object_inferred_spec (tags : TypeEnv) : PCMFnSpec where
  paramTys := OpenSSL.CryptoEncodeDecode.DecoderMeth.sourceTU_fn_OSSL_FUNC_decoder_export_object.params.map (·.ty)
  retTy := OpenSSL.CryptoEncodeDecode.DecoderMeth.sourceTU_fn_OSSL_FUNC_decoder_export_object.retTy
  ghost := BlockId × Nat × Frac × Val
  pre := fun g args =>
    ⌜args = [.ptr g.1 (Int64.ofInt (g.2.1 : Int))] ∧ g.2.1 + 8 < ptrDiffLimit⌝ ∗
    PointsTo tags g.1 (g.2.1 + 8) g.2.2.1 (.fnPtr .void [] false) g.2.2.2
  post := fun g _ rv =>
    ⌜PCMRetCanon OpenSSL.CryptoEncodeDecode.DecoderMeth.sourceTU_fn_OSSL_FUNC_decoder_export_object.retTy rv⌝ ∗
    PointsTo tags g.1 (g.2.1 + 8) g.2.2.1 (.fnPtr .void [] false) g.2.2.2

theorem OSSL_FUNC_decoder_export_object_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat}
    (hfl0 : fieldLayout? prog.tags (.structTy "ossl_dispatch_st") "function" = some (8, (.fnPtr .void [] false))) :
    PCMBodyValid prog cfg ext n "OSSL_FUNC_decoder_export_object" OpenSSL.CryptoEncodeDecode.DecoderMeth.sourceTU_fn_OSSL_FUNC_decoder_export_object (OSSL_FUNC_decoder_export_object_inferred_spec prog.tags) := by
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

/-- `OSSL_FUNC_decoder_freectx`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
The postcondition says that the result is canonical and hands the footprint back: a cell
that is only read as it was, any other cell without its value. -/
def OSSL_FUNC_decoder_freectx_inferred_spec (tags : TypeEnv) : PCMFnSpec where
  paramTys := OpenSSL.CryptoEncodeDecode.DecoderMeth.sourceTU_fn_OSSL_FUNC_decoder_freectx.params.map (·.ty)
  retTy := OpenSSL.CryptoEncodeDecode.DecoderMeth.sourceTU_fn_OSSL_FUNC_decoder_freectx.retTy
  ghost := BlockId × Nat × Frac × Val
  pre := fun g args =>
    ⌜args = [.ptr g.1 (Int64.ofInt (g.2.1 : Int))] ∧ g.2.1 + 8 < ptrDiffLimit⌝ ∗
    PointsTo tags g.1 (g.2.1 + 8) g.2.2.1 (.fnPtr .void [] false) g.2.2.2
  post := fun g _ rv =>
    ⌜PCMRetCanon OpenSSL.CryptoEncodeDecode.DecoderMeth.sourceTU_fn_OSSL_FUNC_decoder_freectx.retTy rv⌝ ∗
    PointsTo tags g.1 (g.2.1 + 8) g.2.2.1 (.fnPtr .void [] false) g.2.2.2

theorem OSSL_FUNC_decoder_freectx_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat}
    (hfl0 : fieldLayout? prog.tags (.structTy "ossl_dispatch_st") "function" = some (8, (.fnPtr .void [] false))) :
    PCMBodyValid prog cfg ext n "OSSL_FUNC_decoder_freectx" OpenSSL.CryptoEncodeDecode.DecoderMeth.sourceTU_fn_OSSL_FUNC_decoder_freectx (OSSL_FUNC_decoder_freectx_inferred_spec prog.tags) := by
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

/-- `OSSL_FUNC_decoder_get_params`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
The postcondition says that the result is canonical and hands the footprint back: a cell
that is only read as it was, any other cell without its value. -/
def OSSL_FUNC_decoder_get_params_inferred_spec (tags : TypeEnv) : PCMFnSpec where
  paramTys := OpenSSL.CryptoEncodeDecode.DecoderMeth.sourceTU_fn_OSSL_FUNC_decoder_get_params.params.map (·.ty)
  retTy := OpenSSL.CryptoEncodeDecode.DecoderMeth.sourceTU_fn_OSSL_FUNC_decoder_get_params.retTy
  ghost := BlockId × Nat × Frac × Val
  pre := fun g args =>
    ⌜args = [.ptr g.1 (Int64.ofInt (g.2.1 : Int))] ∧ g.2.1 + 8 < ptrDiffLimit⌝ ∗
    PointsTo tags g.1 (g.2.1 + 8) g.2.2.1 (.fnPtr .void [] false) g.2.2.2
  post := fun g _ rv =>
    ⌜PCMRetCanon OpenSSL.CryptoEncodeDecode.DecoderMeth.sourceTU_fn_OSSL_FUNC_decoder_get_params.retTy rv⌝ ∗
    PointsTo tags g.1 (g.2.1 + 8) g.2.2.1 (.fnPtr .void [] false) g.2.2.2

theorem OSSL_FUNC_decoder_get_params_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat}
    (hfl0 : fieldLayout? prog.tags (.structTy "ossl_dispatch_st") "function" = some (8, (.fnPtr .void [] false))) :
    PCMBodyValid prog cfg ext n "OSSL_FUNC_decoder_get_params" OpenSSL.CryptoEncodeDecode.DecoderMeth.sourceTU_fn_OSSL_FUNC_decoder_get_params (OSSL_FUNC_decoder_get_params_inferred_spec prog.tags) := by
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

/-- `OSSL_FUNC_decoder_gettable_params`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
The postcondition says that the result is canonical and hands the footprint back: a cell
that is only read as it was, any other cell without its value. -/
def OSSL_FUNC_decoder_gettable_params_inferred_spec (tags : TypeEnv) : PCMFnSpec where
  paramTys := OpenSSL.CryptoEncodeDecode.DecoderMeth.sourceTU_fn_OSSL_FUNC_decoder_gettable_params.params.map (·.ty)
  retTy := OpenSSL.CryptoEncodeDecode.DecoderMeth.sourceTU_fn_OSSL_FUNC_decoder_gettable_params.retTy
  ghost := BlockId × Nat × Frac × Val
  pre := fun g args =>
    ⌜args = [.ptr g.1 (Int64.ofInt (g.2.1 : Int))] ∧ g.2.1 + 8 < ptrDiffLimit⌝ ∗
    PointsTo tags g.1 (g.2.1 + 8) g.2.2.1 (.fnPtr .void [] false) g.2.2.2
  post := fun g _ rv =>
    ⌜PCMRetCanon OpenSSL.CryptoEncodeDecode.DecoderMeth.sourceTU_fn_OSSL_FUNC_decoder_gettable_params.retTy rv⌝ ∗
    PointsTo tags g.1 (g.2.1 + 8) g.2.2.1 (.fnPtr .void [] false) g.2.2.2

theorem OSSL_FUNC_decoder_gettable_params_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat}
    (hfl0 : fieldLayout? prog.tags (.structTy "ossl_dispatch_st") "function" = some (8, (.fnPtr .void [] false))) :
    PCMBodyValid prog cfg ext n "OSSL_FUNC_decoder_gettable_params" OpenSSL.CryptoEncodeDecode.DecoderMeth.sourceTU_fn_OSSL_FUNC_decoder_gettable_params (OSSL_FUNC_decoder_gettable_params_inferred_spec prog.tags) := by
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

/-- `OSSL_FUNC_decoder_newctx`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
The postcondition says that the result is canonical and hands the footprint back: a cell
that is only read as it was, any other cell without its value. -/
def OSSL_FUNC_decoder_newctx_inferred_spec (tags : TypeEnv) : PCMFnSpec where
  paramTys := OpenSSL.CryptoEncodeDecode.DecoderMeth.sourceTU_fn_OSSL_FUNC_decoder_newctx.params.map (·.ty)
  retTy := OpenSSL.CryptoEncodeDecode.DecoderMeth.sourceTU_fn_OSSL_FUNC_decoder_newctx.retTy
  ghost := BlockId × Nat × Frac × Val
  pre := fun g args =>
    ⌜args = [.ptr g.1 (Int64.ofInt (g.2.1 : Int))] ∧ g.2.1 + 8 < ptrDiffLimit⌝ ∗
    PointsTo tags g.1 (g.2.1 + 8) g.2.2.1 (.fnPtr .void [] false) g.2.2.2
  post := fun g _ rv =>
    ⌜PCMRetCanon OpenSSL.CryptoEncodeDecode.DecoderMeth.sourceTU_fn_OSSL_FUNC_decoder_newctx.retTy rv⌝ ∗
    PointsTo tags g.1 (g.2.1 + 8) g.2.2.1 (.fnPtr .void [] false) g.2.2.2

theorem OSSL_FUNC_decoder_newctx_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat}
    (hfl0 : fieldLayout? prog.tags (.structTy "ossl_dispatch_st") "function" = some (8, (.fnPtr .void [] false))) :
    PCMBodyValid prog cfg ext n "OSSL_FUNC_decoder_newctx" OpenSSL.CryptoEncodeDecode.DecoderMeth.sourceTU_fn_OSSL_FUNC_decoder_newctx (OSSL_FUNC_decoder_newctx_inferred_spec prog.tags) := by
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

/-- `OSSL_FUNC_decoder_set_ctx_params`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
The postcondition says that the result is canonical and hands the footprint back: a cell
that is only read as it was, any other cell without its value. -/
def OSSL_FUNC_decoder_set_ctx_params_inferred_spec (tags : TypeEnv) : PCMFnSpec where
  paramTys := OpenSSL.CryptoEncodeDecode.DecoderMeth.sourceTU_fn_OSSL_FUNC_decoder_set_ctx_params.params.map (·.ty)
  retTy := OpenSSL.CryptoEncodeDecode.DecoderMeth.sourceTU_fn_OSSL_FUNC_decoder_set_ctx_params.retTy
  ghost := BlockId × Nat × Frac × Val
  pre := fun g args =>
    ⌜args = [.ptr g.1 (Int64.ofInt (g.2.1 : Int))] ∧ g.2.1 + 8 < ptrDiffLimit⌝ ∗
    PointsTo tags g.1 (g.2.1 + 8) g.2.2.1 (.fnPtr .void [] false) g.2.2.2
  post := fun g _ rv =>
    ⌜PCMRetCanon OpenSSL.CryptoEncodeDecode.DecoderMeth.sourceTU_fn_OSSL_FUNC_decoder_set_ctx_params.retTy rv⌝ ∗
    PointsTo tags g.1 (g.2.1 + 8) g.2.2.1 (.fnPtr .void [] false) g.2.2.2

theorem OSSL_FUNC_decoder_set_ctx_params_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat}
    (hfl0 : fieldLayout? prog.tags (.structTy "ossl_dispatch_st") "function" = some (8, (.fnPtr .void [] false))) :
    PCMBodyValid prog cfg ext n "OSSL_FUNC_decoder_set_ctx_params" OpenSSL.CryptoEncodeDecode.DecoderMeth.sourceTU_fn_OSSL_FUNC_decoder_set_ctx_params (OSSL_FUNC_decoder_set_ctx_params_inferred_spec prog.tags) := by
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

/-- `OSSL_FUNC_decoder_settable_ctx_params`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
The postcondition says that the result is canonical and hands the footprint back: a cell
that is only read as it was, any other cell without its value. -/
def OSSL_FUNC_decoder_settable_ctx_params_inferred_spec (tags : TypeEnv) : PCMFnSpec where
  paramTys := OpenSSL.CryptoEncodeDecode.DecoderMeth.sourceTU_fn_OSSL_FUNC_decoder_settable_ctx_params.params.map (·.ty)
  retTy := OpenSSL.CryptoEncodeDecode.DecoderMeth.sourceTU_fn_OSSL_FUNC_decoder_settable_ctx_params.retTy
  ghost := BlockId × Nat × Frac × Val
  pre := fun g args =>
    ⌜args = [.ptr g.1 (Int64.ofInt (g.2.1 : Int))] ∧ g.2.1 + 8 < ptrDiffLimit⌝ ∗
    PointsTo tags g.1 (g.2.1 + 8) g.2.2.1 (.fnPtr .void [] false) g.2.2.2
  post := fun g _ rv =>
    ⌜PCMRetCanon OpenSSL.CryptoEncodeDecode.DecoderMeth.sourceTU_fn_OSSL_FUNC_decoder_settable_ctx_params.retTy rv⌝ ∗
    PointsTo tags g.1 (g.2.1 + 8) g.2.2.1 (.fnPtr .void [] false) g.2.2.2

theorem OSSL_FUNC_decoder_settable_ctx_params_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat}
    (hfl0 : fieldLayout? prog.tags (.structTy "ossl_dispatch_st") "function" = some (8, (.fnPtr .void [] false))) :
    PCMBodyValid prog cfg ext n "OSSL_FUNC_decoder_settable_ctx_params" OpenSSL.CryptoEncodeDecode.DecoderMeth.sourceTU_fn_OSSL_FUNC_decoder_settable_ctx_params (OSSL_FUNC_decoder_settable_ctx_params_inferred_spec prog.tags) := by
  pcm_enter
  rcases _g with ⟨b0, o0, q, v0⟩
  have ⟨⟨heq, _hlim0⟩, _hSt⟩ := _hSt.elim_pure_sep_right
  dsimp only at heq _hSt _hlim0
  injection heq with _ha0 _
  subst _ha0
  pcm_run

end

end OpenSSL.Proof.Inferred.CryptoEncodeDecodeDecoderMeth
