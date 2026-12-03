import OpenSSL.Code.crypto.ui.«ui_lib.c»
import SepLogic.PCM.AutoSegment

/-!
# `crypto/ui/ui_lib.c`: bodies proved under an inferred footprint

`UI_get0_action_string`, `UI_get0_output_string`, `UI_get0_result_string`, `UI_get0_test_string`,
`UI_get0_user_data`, `UI_get_input_flags`, `UI_get_method`, `UI_get_result_maxsize`,
`UI_get_result_minsize`, `UI_get_result_string_length`, `UI_get_string_type`,
`UI_method_get_closer`, `UI_method_get_data_destructor`, `UI_method_get_data_duplicator`,
`UI_method_get_flusher`, `UI_method_get_opener`, `UI_method_get_prompt_constructor`,
`UI_method_get_reader`, `UI_method_get_writer`, `UI_method_set_closer`,
`UI_method_set_data_duplicator`, `UI_method_set_flusher`, `UI_method_set_opener`,
`UI_method_set_prompt_constructor`, `UI_method_set_reader`, `UI_method_set_writer`,
`UI_set_method`, `ossl_check_UI_STRING_freefunc_type`, `ossl_check_UI_STRING_sk_type`,
`ossl_check_UI_STRING_type`, `ossl_check_const_UI_STRING_sk_type`.

Each specification and proof below is the output of `pcm_infer_fn` (`SepLogic.PCM.AutoInfer`)
on the function, as printed. The specification owns the cells the body touches and assumes
every pointer it dereferences valid and the cells disjoint, as its docstring says; the struct
layouts it uses are hypotheses. The proof is `pcm_run`.

These theorems are statements about the bodies in the PCM logic and are not conjuncts of the
project's safety goal (`OpenSSL/Safety.lean`).
-/

set_option maxRecDepth 100000
set_option maxHeartbeats 2000000

namespace OpenSSL.Proof.Inferred.CryptoUiUiLib

section

open C99 Machine C99.Sem C99.Spec C99.Proof C99.Logic SepLogic SepLogic.PCM

/-- `UI_get0_action_string`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
The postcondition says that the result is canonical and hands the footprint back: a cell
that is only read as it was, any other cell without its value. -/
def UI_get0_action_string_inferred_spec (tags : TypeEnv) : PCMFnSpec where
  paramTys := OpenSSL.CryptoUi.UiLib.sourceTU_fn_UI_get0_action_string.params.map (·.ty)
  retTy := OpenSSL.CryptoUi.UiLib.sourceTU_fn_UI_get0_action_string.retTy
  ghost := BlockId × Nat × Frac × BitVec 32 × Val
  pre := fun g args =>
    ⌜args = [.ptr g.1 (Int64.ofInt (g.2.1 : Int))] ∧ g.2.1 + 40 < ptrDiffLimit⌝ ∗
    PointsTo tags g.1 (g.2.1 + 0) g.2.2.1 (.enumTy "UI_string_types" true) (.int .u32 g.2.2.2.1) ∗
    PointsTo tags g.1 (g.2.1 + 40) g.2.2.1 (.ptr (.const_ (.int .i8))) g.2.2.2.2
  post := fun g _ rv =>
    ⌜PCMRetCanon OpenSSL.CryptoUi.UiLib.sourceTU_fn_UI_get0_action_string.retTy rv⌝ ∗
    PointsTo tags g.1 (g.2.1 + 0) g.2.2.1 (.enumTy "UI_string_types" true) (.int .u32 g.2.2.2.1) ∗
    PointsTo tags g.1 (g.2.1 + 40) g.2.2.1 (.ptr (.const_ (.int .i8))) g.2.2.2.2

theorem UI_get0_action_string_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat}
    (hfl0 : fieldLayout? prog.tags (.structTy "ui_string_st") "type" = some (0, (.enumTy "UI_string_types" true)))
    (hfl1 : fieldLayout? prog.tags (.structTy "ui_string_st") "_" = some (40, (.anonUnion [("string_data", (.anonStruct [("result_minsize", (.int .i32)), ("result_maxsize", (.int .i32)), ("test_buf", (.ptr (.const_ (.int .i8))))])), ("boolean_data", (.anonStruct [("action_desc", (.ptr (.const_ (.int .i8)))), ("ok_chars", (.ptr (.const_ (.int .i8)))), ("cancel_chars", (.ptr (.const_ (.int .i8))))]))])))
    (hfl2 : fieldLayout? prog.tags (.anonStruct [("action_desc", (.ptr (.const_ (.int .i8)))), ("ok_chars", (.ptr (.const_ (.int .i8)))), ("cancel_chars", (.ptr (.const_ (.int .i8))))]) "action_desc" = some (0, (.ptr (.const_ (.int .i8))))) :
    PCMBodyValid prog cfg ext n "UI_get0_action_string" OpenSSL.CryptoUi.UiLib.sourceTU_fn_UI_get0_action_string (UI_get0_action_string_inferred_spec prog.tags) := by
  pcm_enter
  rcases _g with ⟨b0, o0, q, v0, v1⟩
  have ⟨⟨heq, _hlim0⟩, _hSt⟩ := _hSt.elim_pure_sep_right
  dsimp only at heq _hSt _hlim0
  injection heq with _ha0 _
  subst _ha0
  pcm_run

end

section

open C99 Machine C99.Sem C99.Spec C99.Proof C99.Logic SepLogic SepLogic.PCM

/-- `UI_get0_output_string`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
The postcondition says that the result is canonical and hands the footprint back: a cell
that is only read as it was, any other cell without its value. -/
def UI_get0_output_string_inferred_spec (tags : TypeEnv) : PCMFnSpec where
  paramTys := OpenSSL.CryptoUi.UiLib.sourceTU_fn_UI_get0_output_string.params.map (·.ty)
  retTy := OpenSSL.CryptoUi.UiLib.sourceTU_fn_UI_get0_output_string.retTy
  ghost := BlockId × Nat × Frac × Val
  pre := fun g args =>
    ⌜args = [.ptr g.1 (Int64.ofInt (g.2.1 : Int))] ∧ g.2.1 + 8 < ptrDiffLimit⌝ ∗
    PointsTo tags g.1 (g.2.1 + 8) g.2.2.1 (.ptr (.const_ (.int .i8))) g.2.2.2
  post := fun g _ rv =>
    ⌜PCMRetCanon OpenSSL.CryptoUi.UiLib.sourceTU_fn_UI_get0_output_string.retTy rv⌝ ∗
    PointsTo tags g.1 (g.2.1 + 8) g.2.2.1 (.ptr (.const_ (.int .i8))) g.2.2.2

theorem UI_get0_output_string_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat}
    (hfl0 : fieldLayout? prog.tags (.structTy "ui_string_st") "out_string" = some (8, (.ptr (.const_ (.int .i8))))) :
    PCMBodyValid prog cfg ext n "UI_get0_output_string" OpenSSL.CryptoUi.UiLib.sourceTU_fn_UI_get0_output_string (UI_get0_output_string_inferred_spec prog.tags) := by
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

/-- `UI_get0_result_string`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
The postcondition says that the result is canonical and hands the footprint back: a cell
that is only read as it was, any other cell without its value. -/
def UI_get0_result_string_inferred_spec (tags : TypeEnv) : PCMFnSpec where
  paramTys := OpenSSL.CryptoUi.UiLib.sourceTU_fn_UI_get0_result_string.params.map (·.ty)
  retTy := OpenSSL.CryptoUi.UiLib.sourceTU_fn_UI_get0_result_string.retTy
  ghost := BlockId × Nat × Frac × BitVec 32 × Val
  pre := fun g args =>
    ⌜args = [.ptr g.1 (Int64.ofInt (g.2.1 : Int))] ∧ g.2.1 + 24 < ptrDiffLimit⌝ ∗
    PointsTo tags g.1 (g.2.1 + 0) g.2.2.1 (.enumTy "UI_string_types" true) (.int .u32 g.2.2.2.1) ∗
    PointsTo tags g.1 (g.2.1 + 24) g.2.2.1 (.ptr (.int .i8)) g.2.2.2.2
  post := fun g _ rv =>
    ⌜PCMRetCanon OpenSSL.CryptoUi.UiLib.sourceTU_fn_UI_get0_result_string.retTy rv⌝ ∗
    PointsTo tags g.1 (g.2.1 + 0) g.2.2.1 (.enumTy "UI_string_types" true) (.int .u32 g.2.2.2.1) ∗
    PointsTo tags g.1 (g.2.1 + 24) g.2.2.1 (.ptr (.int .i8)) g.2.2.2.2

theorem UI_get0_result_string_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat}
    (hfl0 : fieldLayout? prog.tags (.structTy "ui_string_st") "type" = some (0, (.enumTy "UI_string_types" true)))
    (hfl1 : fieldLayout? prog.tags (.structTy "ui_string_st") "result_buf" = some (24, (.ptr (.int .i8)))) :
    PCMBodyValid prog cfg ext n "UI_get0_result_string" OpenSSL.CryptoUi.UiLib.sourceTU_fn_UI_get0_result_string (UI_get0_result_string_inferred_spec prog.tags) := by
  pcm_enter
  rcases _g with ⟨b0, o0, q, v0, v1⟩
  have ⟨⟨heq, _hlim0⟩, _hSt⟩ := _hSt.elim_pure_sep_right
  dsimp only at heq _hSt _hlim0
  injection heq with _ha0 _
  subst _ha0
  pcm_run

end

section

open C99 Machine C99.Sem C99.Spec C99.Proof C99.Logic SepLogic SepLogic.PCM

/-- `UI_get0_test_string`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
The postcondition says that the result is canonical and hands the footprint back: a cell
that is only read as it was, any other cell without its value. -/
def UI_get0_test_string_inferred_spec (tags : TypeEnv) : PCMFnSpec where
  paramTys := OpenSSL.CryptoUi.UiLib.sourceTU_fn_UI_get0_test_string.params.map (·.ty)
  retTy := OpenSSL.CryptoUi.UiLib.sourceTU_fn_UI_get0_test_string.retTy
  ghost := BlockId × Nat × Frac × BitVec 32 × Val
  pre := fun g args =>
    ⌜args = [.ptr g.1 (Int64.ofInt (g.2.1 : Int))] ∧ g.2.1 + 48 < ptrDiffLimit⌝ ∗
    PointsTo tags g.1 (g.2.1 + 0) g.2.2.1 (.enumTy "UI_string_types" true) (.int .u32 g.2.2.2.1) ∗
    PointsTo tags g.1 (g.2.1 + 48) g.2.2.1 (.ptr (.const_ (.int .i8))) g.2.2.2.2
  post := fun g _ rv =>
    ⌜PCMRetCanon OpenSSL.CryptoUi.UiLib.sourceTU_fn_UI_get0_test_string.retTy rv⌝ ∗
    PointsTo tags g.1 (g.2.1 + 0) g.2.2.1 (.enumTy "UI_string_types" true) (.int .u32 g.2.2.2.1) ∗
    PointsTo tags g.1 (g.2.1 + 48) g.2.2.1 (.ptr (.const_ (.int .i8))) g.2.2.2.2

theorem UI_get0_test_string_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat}
    (hfl0 : fieldLayout? prog.tags (.structTy "ui_string_st") "type" = some (0, (.enumTy "UI_string_types" true)))
    (hfl1 : fieldLayout? prog.tags (.structTy "ui_string_st") "_" = some (40, (.anonUnion [("string_data", (.anonStruct [("result_minsize", (.int .i32)), ("result_maxsize", (.int .i32)), ("test_buf", (.ptr (.const_ (.int .i8))))])), ("boolean_data", (.anonStruct [("action_desc", (.ptr (.const_ (.int .i8)))), ("ok_chars", (.ptr (.const_ (.int .i8)))), ("cancel_chars", (.ptr (.const_ (.int .i8))))]))])))
    (hfl2 : fieldLayout? prog.tags (.anonStruct [("result_minsize", (.int .i32)), ("result_maxsize", (.int .i32)), ("test_buf", (.ptr (.const_ (.int .i8))))]) "test_buf" = some (8, (.ptr (.const_ (.int .i8))))) :
    PCMBodyValid prog cfg ext n "UI_get0_test_string" OpenSSL.CryptoUi.UiLib.sourceTU_fn_UI_get0_test_string (UI_get0_test_string_inferred_spec prog.tags) := by
  pcm_enter
  rcases _g with ⟨b0, o0, q, v0, v1⟩
  have ⟨⟨heq, _hlim0⟩, _hSt⟩ := _hSt.elim_pure_sep_right
  dsimp only at heq _hSt _hlim0
  injection heq with _ha0 _
  subst _ha0
  pcm_run

end

section

open C99 Machine C99.Sem C99.Spec C99.Proof C99.Logic SepLogic SepLogic.PCM

/-- `UI_get0_user_data`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
The postcondition says that the result is canonical and hands the footprint back: a cell
that is only read as it was, any other cell without its value. -/
def UI_get0_user_data_inferred_spec (tags : TypeEnv) : PCMFnSpec where
  paramTys := OpenSSL.CryptoUi.UiLib.sourceTU_fn_UI_get0_user_data.params.map (·.ty)
  retTy := OpenSSL.CryptoUi.UiLib.sourceTU_fn_UI_get0_user_data.retTy
  ghost := BlockId × Nat × Frac × Val
  pre := fun g args =>
    ⌜args = [.ptr g.1 (Int64.ofInt (g.2.1 : Int))] ∧ g.2.1 + 16 < ptrDiffLimit⌝ ∗
    PointsTo tags g.1 (g.2.1 + 16) g.2.2.1 (.ptr .void) g.2.2.2
  post := fun g _ rv =>
    ⌜PCMRetCanon OpenSSL.CryptoUi.UiLib.sourceTU_fn_UI_get0_user_data.retTy rv⌝ ∗
    PointsTo tags g.1 (g.2.1 + 16) g.2.2.1 (.ptr .void) g.2.2.2

theorem UI_get0_user_data_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat}
    (hfl0 : fieldLayout? prog.tags (.structTy "ui_st") "user_data" = some (16, (.ptr .void))) :
    PCMBodyValid prog cfg ext n "UI_get0_user_data" OpenSSL.CryptoUi.UiLib.sourceTU_fn_UI_get0_user_data (UI_get0_user_data_inferred_spec prog.tags) := by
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

/-- `UI_get_input_flags`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
The postcondition says that the result is canonical and hands the footprint back: a cell
that is only read as it was, any other cell without its value. -/
def UI_get_input_flags_inferred_spec (tags : TypeEnv) : PCMFnSpec where
  paramTys := OpenSSL.CryptoUi.UiLib.sourceTU_fn_UI_get_input_flags.params.map (·.ty)
  retTy := OpenSSL.CryptoUi.UiLib.sourceTU_fn_UI_get_input_flags.retTy
  ghost := BlockId × Nat × Frac × BitVec 32
  pre := fun g args =>
    ⌜args = [.ptr g.1 (Int64.ofInt (g.2.1 : Int))] ∧ g.2.1 + 16 < ptrDiffLimit⌝ ∗
    PointsTo tags g.1 (g.2.1 + 16) g.2.2.1 (.int .i32) (.int .i32 g.2.2.2)
  post := fun g _ rv =>
    ⌜PCMRetCanon OpenSSL.CryptoUi.UiLib.sourceTU_fn_UI_get_input_flags.retTy rv⌝ ∗
    PointsTo tags g.1 (g.2.1 + 16) g.2.2.1 (.int .i32) (.int .i32 g.2.2.2)

theorem UI_get_input_flags_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat}
    (hfl0 : fieldLayout? prog.tags (.structTy "ui_string_st") "input_flags" = some (16, (.int .i32))) :
    PCMBodyValid prog cfg ext n "UI_get_input_flags" OpenSSL.CryptoUi.UiLib.sourceTU_fn_UI_get_input_flags (UI_get_input_flags_inferred_spec prog.tags) := by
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

/-- `UI_get_method`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
The postcondition says that the result is canonical and hands the footprint back: a cell
that is only read as it was, any other cell without its value. -/
def UI_get_method_inferred_spec (tags : TypeEnv) : PCMFnSpec where
  paramTys := OpenSSL.CryptoUi.UiLib.sourceTU_fn_UI_get_method.params.map (·.ty)
  retTy := OpenSSL.CryptoUi.UiLib.sourceTU_fn_UI_get_method.retTy
  ghost := BlockId × Nat × Frac × Val
  pre := fun g args =>
    ⌜args = [.ptr g.1 (Int64.ofInt (g.2.1 : Int))] ∧ g.2.1 < ptrDiffLimit⌝ ∗
    PointsTo tags g.1 (g.2.1 + 0) g.2.2.1 (.ptr (.const_ (.typedef "UI_METHOD" (.structTy "ui_method_st")))) g.2.2.2
  post := fun g _ rv =>
    ⌜PCMRetCanon OpenSSL.CryptoUi.UiLib.sourceTU_fn_UI_get_method.retTy rv⌝ ∗
    PointsTo tags g.1 (g.2.1 + 0) g.2.2.1 (.ptr (.const_ (.typedef "UI_METHOD" (.structTy "ui_method_st")))) g.2.2.2

theorem UI_get_method_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat}
    (hfl0 : fieldLayout? prog.tags (.structTy "ui_st") "meth" = some (0, (.ptr (.const_ (.typedef "UI_METHOD" (.structTy "ui_method_st")))))) :
    PCMBodyValid prog cfg ext n "UI_get_method" OpenSSL.CryptoUi.UiLib.sourceTU_fn_UI_get_method (UI_get_method_inferred_spec prog.tags) := by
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

/-- `UI_get_result_maxsize`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
The postcondition says that the result is canonical and hands the footprint back: a cell
that is only read as it was, any other cell without its value. -/
def UI_get_result_maxsize_inferred_spec (tags : TypeEnv) : PCMFnSpec where
  paramTys := OpenSSL.CryptoUi.UiLib.sourceTU_fn_UI_get_result_maxsize.params.map (·.ty)
  retTy := OpenSSL.CryptoUi.UiLib.sourceTU_fn_UI_get_result_maxsize.retTy
  ghost := BlockId × Nat × Frac × BitVec 32 × BitVec 32
  pre := fun g args =>
    ⌜args = [.ptr g.1 (Int64.ofInt (g.2.1 : Int))] ∧ g.2.1 + 44 < ptrDiffLimit⌝ ∗
    PointsTo tags g.1 (g.2.1 + 0) g.2.2.1 (.enumTy "UI_string_types" true) (.int .u32 g.2.2.2.1) ∗
    PointsTo tags g.1 (g.2.1 + 44) g.2.2.1 (.int .i32) (.int .i32 g.2.2.2.2)
  post := fun g _ rv =>
    ⌜PCMRetCanon OpenSSL.CryptoUi.UiLib.sourceTU_fn_UI_get_result_maxsize.retTy rv⌝ ∗
    PointsTo tags g.1 (g.2.1 + 0) g.2.2.1 (.enumTy "UI_string_types" true) (.int .u32 g.2.2.2.1) ∗
    PointsTo tags g.1 (g.2.1 + 44) g.2.2.1 (.int .i32) (.int .i32 g.2.2.2.2)

theorem UI_get_result_maxsize_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat}
    (hfl0 : fieldLayout? prog.tags (.structTy "ui_string_st") "type" = some (0, (.enumTy "UI_string_types" true)))
    (hfl1 : fieldLayout? prog.tags (.structTy "ui_string_st") "_" = some (40, (.anonUnion [("string_data", (.anonStruct [("result_minsize", (.int .i32)), ("result_maxsize", (.int .i32)), ("test_buf", (.ptr (.const_ (.int .i8))))])), ("boolean_data", (.anonStruct [("action_desc", (.ptr (.const_ (.int .i8)))), ("ok_chars", (.ptr (.const_ (.int .i8)))), ("cancel_chars", (.ptr (.const_ (.int .i8))))]))])))
    (hfl2 : fieldLayout? prog.tags (.anonStruct [("result_minsize", (.int .i32)), ("result_maxsize", (.int .i32)), ("test_buf", (.ptr (.const_ (.int .i8))))]) "result_maxsize" = some (4, (.int .i32))) :
    PCMBodyValid prog cfg ext n "UI_get_result_maxsize" OpenSSL.CryptoUi.UiLib.sourceTU_fn_UI_get_result_maxsize (UI_get_result_maxsize_inferred_spec prog.tags) := by
  pcm_enter
  rcases _g with ⟨b0, o0, q, v0, v1⟩
  have ⟨⟨heq, _hlim0⟩, _hSt⟩ := _hSt.elim_pure_sep_right
  dsimp only at heq _hSt _hlim0
  injection heq with _ha0 _
  subst _ha0
  pcm_run

end

section

open C99 Machine C99.Sem C99.Spec C99.Proof C99.Logic SepLogic SepLogic.PCM

/-- `UI_get_result_minsize`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
The postcondition says that the result is canonical and hands the footprint back: a cell
that is only read as it was, any other cell without its value. -/
def UI_get_result_minsize_inferred_spec (tags : TypeEnv) : PCMFnSpec where
  paramTys := OpenSSL.CryptoUi.UiLib.sourceTU_fn_UI_get_result_minsize.params.map (·.ty)
  retTy := OpenSSL.CryptoUi.UiLib.sourceTU_fn_UI_get_result_minsize.retTy
  ghost := BlockId × Nat × Frac × BitVec 32 × BitVec 32
  pre := fun g args =>
    ⌜args = [.ptr g.1 (Int64.ofInt (g.2.1 : Int))] ∧ g.2.1 + 40 < ptrDiffLimit⌝ ∗
    PointsTo tags g.1 (g.2.1 + 0) g.2.2.1 (.enumTy "UI_string_types" true) (.int .u32 g.2.2.2.1) ∗
    PointsTo tags g.1 (g.2.1 + 40) g.2.2.1 (.int .i32) (.int .i32 g.2.2.2.2)
  post := fun g _ rv =>
    ⌜PCMRetCanon OpenSSL.CryptoUi.UiLib.sourceTU_fn_UI_get_result_minsize.retTy rv⌝ ∗
    PointsTo tags g.1 (g.2.1 + 0) g.2.2.1 (.enumTy "UI_string_types" true) (.int .u32 g.2.2.2.1) ∗
    PointsTo tags g.1 (g.2.1 + 40) g.2.2.1 (.int .i32) (.int .i32 g.2.2.2.2)

theorem UI_get_result_minsize_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat}
    (hfl0 : fieldLayout? prog.tags (.structTy "ui_string_st") "type" = some (0, (.enumTy "UI_string_types" true)))
    (hfl1 : fieldLayout? prog.tags (.structTy "ui_string_st") "_" = some (40, (.anonUnion [("string_data", (.anonStruct [("result_minsize", (.int .i32)), ("result_maxsize", (.int .i32)), ("test_buf", (.ptr (.const_ (.int .i8))))])), ("boolean_data", (.anonStruct [("action_desc", (.ptr (.const_ (.int .i8)))), ("ok_chars", (.ptr (.const_ (.int .i8)))), ("cancel_chars", (.ptr (.const_ (.int .i8))))]))])))
    (hfl2 : fieldLayout? prog.tags (.anonStruct [("result_minsize", (.int .i32)), ("result_maxsize", (.int .i32)), ("test_buf", (.ptr (.const_ (.int .i8))))]) "result_minsize" = some (0, (.int .i32))) :
    PCMBodyValid prog cfg ext n "UI_get_result_minsize" OpenSSL.CryptoUi.UiLib.sourceTU_fn_UI_get_result_minsize (UI_get_result_minsize_inferred_spec prog.tags) := by
  pcm_enter
  rcases _g with ⟨b0, o0, q, v0, v1⟩
  have ⟨⟨heq, _hlim0⟩, _hSt⟩ := _hSt.elim_pure_sep_right
  dsimp only at heq _hSt _hlim0
  injection heq with _ha0 _
  subst _ha0
  pcm_run

end

section

open C99 Machine C99.Sem C99.Spec C99.Proof C99.Logic SepLogic SepLogic.PCM

/-- `UI_get_result_string_length`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
The postcondition says that the result is canonical and hands the footprint back: a cell
that is only read as it was, any other cell without its value. -/
def UI_get_result_string_length_inferred_spec (tags : TypeEnv) : PCMFnSpec where
  paramTys := OpenSSL.CryptoUi.UiLib.sourceTU_fn_UI_get_result_string_length.params.map (·.ty)
  retTy := OpenSSL.CryptoUi.UiLib.sourceTU_fn_UI_get_result_string_length.retTy
  ghost := BlockId × Nat × Frac × BitVec 32 × BitVec 64
  pre := fun g args =>
    ⌜args = [.ptr g.1 (Int64.ofInt (g.2.1 : Int))] ∧ g.2.1 + 32 < ptrDiffLimit⌝ ∗
    PointsTo tags g.1 (g.2.1 + 0) g.2.2.1 (.enumTy "UI_string_types" true) (.int .u32 g.2.2.2.1) ∗
    PointsTo tags g.1 (g.2.1 + 32) g.2.2.1 (.typedef "size_t" (.int .u64)) (.int .u64 g.2.2.2.2)
  post := fun g _ rv =>
    ⌜PCMRetCanon OpenSSL.CryptoUi.UiLib.sourceTU_fn_UI_get_result_string_length.retTy rv⌝ ∗
    PointsTo tags g.1 (g.2.1 + 0) g.2.2.1 (.enumTy "UI_string_types" true) (.int .u32 g.2.2.2.1) ∗
    PointsTo tags g.1 (g.2.1 + 32) g.2.2.1 (.typedef "size_t" (.int .u64)) (.int .u64 g.2.2.2.2)

theorem UI_get_result_string_length_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat}
    (hfl0 : fieldLayout? prog.tags (.structTy "ui_string_st") "type" = some (0, (.enumTy "UI_string_types" true)))
    (hfl1 : fieldLayout? prog.tags (.structTy "ui_string_st") "result_len" = some (32, (.typedef "size_t" (.int .u64)))) :
    PCMBodyValid prog cfg ext n "UI_get_result_string_length" OpenSSL.CryptoUi.UiLib.sourceTU_fn_UI_get_result_string_length (UI_get_result_string_length_inferred_spec prog.tags) := by
  pcm_enter
  rcases _g with ⟨b0, o0, q, v0, v1⟩
  have ⟨⟨heq, _hlim0⟩, _hSt⟩ := _hSt.elim_pure_sep_right
  dsimp only at heq _hSt _hlim0
  injection heq with _ha0 _
  subst _ha0
  pcm_run

end

section

open C99 Machine C99.Sem C99.Spec C99.Proof C99.Logic SepLogic SepLogic.PCM

/-- `UI_get_string_type`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
The postcondition says that the result is canonical and hands the footprint back: a cell
that is only read as it was, any other cell without its value. -/
def UI_get_string_type_inferred_spec (tags : TypeEnv) : PCMFnSpec where
  paramTys := OpenSSL.CryptoUi.UiLib.sourceTU_fn_UI_get_string_type.params.map (·.ty)
  retTy := OpenSSL.CryptoUi.UiLib.sourceTU_fn_UI_get_string_type.retTy
  ghost := BlockId × Nat × Frac × BitVec 32
  pre := fun g args =>
    ⌜args = [.ptr g.1 (Int64.ofInt (g.2.1 : Int))] ∧ g.2.1 < ptrDiffLimit⌝ ∗
    PointsTo tags g.1 (g.2.1 + 0) g.2.2.1 (.enumTy "UI_string_types" true) (.int .u32 g.2.2.2)
  post := fun g _ rv =>
    ⌜PCMRetCanon OpenSSL.CryptoUi.UiLib.sourceTU_fn_UI_get_string_type.retTy rv⌝ ∗
    PointsTo tags g.1 (g.2.1 + 0) g.2.2.1 (.enumTy "UI_string_types" true) (.int .u32 g.2.2.2)

theorem UI_get_string_type_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat}
    (hfl0 : fieldLayout? prog.tags (.structTy "ui_string_st") "type" = some (0, (.enumTy "UI_string_types" true))) :
    PCMBodyValid prog cfg ext n "UI_get_string_type" OpenSSL.CryptoUi.UiLib.sourceTU_fn_UI_get_string_type (UI_get_string_type_inferred_spec prog.tags) := by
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

/-- `UI_method_get_closer`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
The postcondition says that the result is canonical and hands the footprint back: a cell
that is only read as it was, any other cell without its value. -/
def UI_method_get_closer_inferred_spec (tags : TypeEnv) : PCMFnSpec where
  paramTys := OpenSSL.CryptoUi.UiLib.sourceTU_fn_UI_method_get_closer.params.map (·.ty)
  retTy := OpenSSL.CryptoUi.UiLib.sourceTU_fn_UI_method_get_closer.retTy
  ghost := BlockId × Nat × Frac × Val
  pre := fun g args =>
    ⌜args = [.ptr g.1 (Int64.ofInt (g.2.1 : Int))] ∧ g.2.1 + 40 < ptrDiffLimit⌝ ∗
    PointsTo tags g.1 (g.2.1 + 40) g.2.2.1 (.fnPtr (.int .i32) [(.ptr (.typedef "UI" (.structTy "ui_st")))] false) g.2.2.2
  post := fun g _ rv =>
    ⌜PCMRetCanon OpenSSL.CryptoUi.UiLib.sourceTU_fn_UI_method_get_closer.retTy rv⌝ ∗
    PointsTo tags g.1 (g.2.1 + 40) g.2.2.1 (.fnPtr (.int .i32) [(.ptr (.typedef "UI" (.structTy "ui_st")))] false) g.2.2.2

theorem UI_method_get_closer_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat}
    (hfl0 : fieldLayout? prog.tags (.structTy "ui_method_st") "ui_close_session" = some (40, (.fnPtr (.int .i32) [(.ptr (.typedef "UI" (.structTy "ui_st")))] false))) :
    PCMBodyValid prog cfg ext n "UI_method_get_closer" OpenSSL.CryptoUi.UiLib.sourceTU_fn_UI_method_get_closer (UI_method_get_closer_inferred_spec prog.tags) := by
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

/-- `UI_method_get_data_destructor`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
The postcondition says that the result is canonical and hands the footprint back: a cell
that is only read as it was, any other cell without its value. -/
def UI_method_get_data_destructor_inferred_spec (tags : TypeEnv) : PCMFnSpec where
  paramTys := OpenSSL.CryptoUi.UiLib.sourceTU_fn_UI_method_get_data_destructor.params.map (·.ty)
  retTy := OpenSSL.CryptoUi.UiLib.sourceTU_fn_UI_method_get_data_destructor.retTy
  ghost := BlockId × Nat × Frac × Val
  pre := fun g args =>
    ⌜args = [.ptr g.1 (Int64.ofInt (g.2.1 : Int))] ∧ g.2.1 + 56 < ptrDiffLimit⌝ ∗
    PointsTo tags g.1 (g.2.1 + 56) g.2.2.1 (.fnPtr .void [(.ptr (.typedef "UI" (.structTy "ui_st"))), (.ptr .void)] false) g.2.2.2
  post := fun g _ rv =>
    ⌜PCMRetCanon OpenSSL.CryptoUi.UiLib.sourceTU_fn_UI_method_get_data_destructor.retTy rv⌝ ∗
    PointsTo tags g.1 (g.2.1 + 56) g.2.2.1 (.fnPtr .void [(.ptr (.typedef "UI" (.structTy "ui_st"))), (.ptr .void)] false) g.2.2.2

theorem UI_method_get_data_destructor_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat}
    (hfl0 : fieldLayout? prog.tags (.structTy "ui_method_st") "ui_destroy_data" = some (56, (.fnPtr .void [(.ptr (.typedef "UI" (.structTy "ui_st"))), (.ptr .void)] false))) :
    PCMBodyValid prog cfg ext n "UI_method_get_data_destructor" OpenSSL.CryptoUi.UiLib.sourceTU_fn_UI_method_get_data_destructor (UI_method_get_data_destructor_inferred_spec prog.tags) := by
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

/-- `UI_method_get_data_duplicator`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
The postcondition says that the result is canonical and hands the footprint back: a cell
that is only read as it was, any other cell without its value. -/
def UI_method_get_data_duplicator_inferred_spec (tags : TypeEnv) : PCMFnSpec where
  paramTys := OpenSSL.CryptoUi.UiLib.sourceTU_fn_UI_method_get_data_duplicator.params.map (·.ty)
  retTy := OpenSSL.CryptoUi.UiLib.sourceTU_fn_UI_method_get_data_duplicator.retTy
  ghost := BlockId × Nat × Frac × Val
  pre := fun g args =>
    ⌜args = [.ptr g.1 (Int64.ofInt (g.2.1 : Int))] ∧ g.2.1 + 48 < ptrDiffLimit⌝ ∗
    PointsTo tags g.1 (g.2.1 + 48) g.2.2.1 (.fnPtr (.ptr .void) [(.ptr (.typedef "UI" (.structTy "ui_st"))), (.ptr .void)] false) g.2.2.2
  post := fun g _ rv =>
    ⌜PCMRetCanon OpenSSL.CryptoUi.UiLib.sourceTU_fn_UI_method_get_data_duplicator.retTy rv⌝ ∗
    PointsTo tags g.1 (g.2.1 + 48) g.2.2.1 (.fnPtr (.ptr .void) [(.ptr (.typedef "UI" (.structTy "ui_st"))), (.ptr .void)] false) g.2.2.2

theorem UI_method_get_data_duplicator_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat}
    (hfl0 : fieldLayout? prog.tags (.structTy "ui_method_st") "ui_duplicate_data" = some (48, (.fnPtr (.ptr .void) [(.ptr (.typedef "UI" (.structTy "ui_st"))), (.ptr .void)] false))) :
    PCMBodyValid prog cfg ext n "UI_method_get_data_duplicator" OpenSSL.CryptoUi.UiLib.sourceTU_fn_UI_method_get_data_duplicator (UI_method_get_data_duplicator_inferred_spec prog.tags) := by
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

/-- `UI_method_get_flusher`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
The postcondition says that the result is canonical and hands the footprint back: a cell
that is only read as it was, any other cell without its value. -/
def UI_method_get_flusher_inferred_spec (tags : TypeEnv) : PCMFnSpec where
  paramTys := OpenSSL.CryptoUi.UiLib.sourceTU_fn_UI_method_get_flusher.params.map (·.ty)
  retTy := OpenSSL.CryptoUi.UiLib.sourceTU_fn_UI_method_get_flusher.retTy
  ghost := BlockId × Nat × Frac × Val
  pre := fun g args =>
    ⌜args = [.ptr g.1 (Int64.ofInt (g.2.1 : Int))] ∧ g.2.1 + 24 < ptrDiffLimit⌝ ∗
    PointsTo tags g.1 (g.2.1 + 24) g.2.2.1 (.fnPtr (.int .i32) [(.ptr (.typedef "UI" (.structTy "ui_st")))] false) g.2.2.2
  post := fun g _ rv =>
    ⌜PCMRetCanon OpenSSL.CryptoUi.UiLib.sourceTU_fn_UI_method_get_flusher.retTy rv⌝ ∗
    PointsTo tags g.1 (g.2.1 + 24) g.2.2.1 (.fnPtr (.int .i32) [(.ptr (.typedef "UI" (.structTy "ui_st")))] false) g.2.2.2

theorem UI_method_get_flusher_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat}
    (hfl0 : fieldLayout? prog.tags (.structTy "ui_method_st") "ui_flush" = some (24, (.fnPtr (.int .i32) [(.ptr (.typedef "UI" (.structTy "ui_st")))] false))) :
    PCMBodyValid prog cfg ext n "UI_method_get_flusher" OpenSSL.CryptoUi.UiLib.sourceTU_fn_UI_method_get_flusher (UI_method_get_flusher_inferred_spec prog.tags) := by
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

/-- `UI_method_get_opener`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
The postcondition says that the result is canonical and hands the footprint back: a cell
that is only read as it was, any other cell without its value. -/
def UI_method_get_opener_inferred_spec (tags : TypeEnv) : PCMFnSpec where
  paramTys := OpenSSL.CryptoUi.UiLib.sourceTU_fn_UI_method_get_opener.params.map (·.ty)
  retTy := OpenSSL.CryptoUi.UiLib.sourceTU_fn_UI_method_get_opener.retTy
  ghost := BlockId × Nat × Frac × Val
  pre := fun g args =>
    ⌜args = [.ptr g.1 (Int64.ofInt (g.2.1 : Int))] ∧ g.2.1 + 8 < ptrDiffLimit⌝ ∗
    PointsTo tags g.1 (g.2.1 + 8) g.2.2.1 (.fnPtr (.int .i32) [(.ptr (.typedef "UI" (.structTy "ui_st")))] false) g.2.2.2
  post := fun g _ rv =>
    ⌜PCMRetCanon OpenSSL.CryptoUi.UiLib.sourceTU_fn_UI_method_get_opener.retTy rv⌝ ∗
    PointsTo tags g.1 (g.2.1 + 8) g.2.2.1 (.fnPtr (.int .i32) [(.ptr (.typedef "UI" (.structTy "ui_st")))] false) g.2.2.2

theorem UI_method_get_opener_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat}
    (hfl0 : fieldLayout? prog.tags (.structTy "ui_method_st") "ui_open_session" = some (8, (.fnPtr (.int .i32) [(.ptr (.typedef "UI" (.structTy "ui_st")))] false))) :
    PCMBodyValid prog cfg ext n "UI_method_get_opener" OpenSSL.CryptoUi.UiLib.sourceTU_fn_UI_method_get_opener (UI_method_get_opener_inferred_spec prog.tags) := by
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

/-- `UI_method_get_prompt_constructor`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
The postcondition says that the result is canonical and hands the footprint back: a cell
that is only read as it was, any other cell without its value. -/
def UI_method_get_prompt_constructor_inferred_spec (tags : TypeEnv) : PCMFnSpec where
  paramTys := OpenSSL.CryptoUi.UiLib.sourceTU_fn_UI_method_get_prompt_constructor.params.map (·.ty)
  retTy := OpenSSL.CryptoUi.UiLib.sourceTU_fn_UI_method_get_prompt_constructor.retTy
  ghost := BlockId × Nat × Frac × Val
  pre := fun g args =>
    ⌜args = [.ptr g.1 (Int64.ofInt (g.2.1 : Int))] ∧ g.2.1 + 64 < ptrDiffLimit⌝ ∗
    PointsTo tags g.1 (g.2.1 + 64) g.2.2.1 (.fnPtr (.ptr (.int .i8)) [(.ptr (.typedef "UI" (.structTy "ui_st"))), (.ptr (.const_ (.int .i8))), (.ptr (.const_ (.int .i8)))] false) g.2.2.2
  post := fun g _ rv =>
    ⌜PCMRetCanon OpenSSL.CryptoUi.UiLib.sourceTU_fn_UI_method_get_prompt_constructor.retTy rv⌝ ∗
    PointsTo tags g.1 (g.2.1 + 64) g.2.2.1 (.fnPtr (.ptr (.int .i8)) [(.ptr (.typedef "UI" (.structTy "ui_st"))), (.ptr (.const_ (.int .i8))), (.ptr (.const_ (.int .i8)))] false) g.2.2.2

theorem UI_method_get_prompt_constructor_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat}
    (hfl0 : fieldLayout? prog.tags (.structTy "ui_method_st") "ui_construct_prompt" = some (64, (.fnPtr (.ptr (.int .i8)) [(.ptr (.typedef "UI" (.structTy "ui_st"))), (.ptr (.const_ (.int .i8))), (.ptr (.const_ (.int .i8)))] false))) :
    PCMBodyValid prog cfg ext n "UI_method_get_prompt_constructor" OpenSSL.CryptoUi.UiLib.sourceTU_fn_UI_method_get_prompt_constructor (UI_method_get_prompt_constructor_inferred_spec prog.tags) := by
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

/-- `UI_method_get_reader`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
The postcondition says that the result is canonical and hands the footprint back: a cell
that is only read as it was, any other cell without its value. -/
def UI_method_get_reader_inferred_spec (tags : TypeEnv) : PCMFnSpec where
  paramTys := OpenSSL.CryptoUi.UiLib.sourceTU_fn_UI_method_get_reader.params.map (·.ty)
  retTy := OpenSSL.CryptoUi.UiLib.sourceTU_fn_UI_method_get_reader.retTy
  ghost := BlockId × Nat × Frac × Val
  pre := fun g args =>
    ⌜args = [.ptr g.1 (Int64.ofInt (g.2.1 : Int))] ∧ g.2.1 + 32 < ptrDiffLimit⌝ ∗
    PointsTo tags g.1 (g.2.1 + 32) g.2.2.1 (.fnPtr (.int .i32) [(.ptr (.typedef "UI" (.structTy "ui_st"))), (.ptr (.typedef "UI_STRING" (.structTy "ui_string_st")))] false) g.2.2.2
  post := fun g _ rv =>
    ⌜PCMRetCanon OpenSSL.CryptoUi.UiLib.sourceTU_fn_UI_method_get_reader.retTy rv⌝ ∗
    PointsTo tags g.1 (g.2.1 + 32) g.2.2.1 (.fnPtr (.int .i32) [(.ptr (.typedef "UI" (.structTy "ui_st"))), (.ptr (.typedef "UI_STRING" (.structTy "ui_string_st")))] false) g.2.2.2

theorem UI_method_get_reader_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat}
    (hfl0 : fieldLayout? prog.tags (.structTy "ui_method_st") "ui_read_string" = some (32, (.fnPtr (.int .i32) [(.ptr (.typedef "UI" (.structTy "ui_st"))), (.ptr (.typedef "UI_STRING" (.structTy "ui_string_st")))] false))) :
    PCMBodyValid prog cfg ext n "UI_method_get_reader" OpenSSL.CryptoUi.UiLib.sourceTU_fn_UI_method_get_reader (UI_method_get_reader_inferred_spec prog.tags) := by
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

/-- `UI_method_get_writer`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
The postcondition says that the result is canonical and hands the footprint back: a cell
that is only read as it was, any other cell without its value. -/
def UI_method_get_writer_inferred_spec (tags : TypeEnv) : PCMFnSpec where
  paramTys := OpenSSL.CryptoUi.UiLib.sourceTU_fn_UI_method_get_writer.params.map (·.ty)
  retTy := OpenSSL.CryptoUi.UiLib.sourceTU_fn_UI_method_get_writer.retTy
  ghost := BlockId × Nat × Frac × Val
  pre := fun g args =>
    ⌜args = [.ptr g.1 (Int64.ofInt (g.2.1 : Int))] ∧ g.2.1 + 16 < ptrDiffLimit⌝ ∗
    PointsTo tags g.1 (g.2.1 + 16) g.2.2.1 (.fnPtr (.int .i32) [(.ptr (.typedef "UI" (.structTy "ui_st"))), (.ptr (.typedef "UI_STRING" (.structTy "ui_string_st")))] false) g.2.2.2
  post := fun g _ rv =>
    ⌜PCMRetCanon OpenSSL.CryptoUi.UiLib.sourceTU_fn_UI_method_get_writer.retTy rv⌝ ∗
    PointsTo tags g.1 (g.2.1 + 16) g.2.2.1 (.fnPtr (.int .i32) [(.ptr (.typedef "UI" (.structTy "ui_st"))), (.ptr (.typedef "UI_STRING" (.structTy "ui_string_st")))] false) g.2.2.2

theorem UI_method_get_writer_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat}
    (hfl0 : fieldLayout? prog.tags (.structTy "ui_method_st") "ui_write_string" = some (16, (.fnPtr (.int .i32) [(.ptr (.typedef "UI" (.structTy "ui_st"))), (.ptr (.typedef "UI_STRING" (.structTy "ui_string_st")))] false))) :
    PCMBodyValid prog cfg ext n "UI_method_get_writer" OpenSSL.CryptoUi.UiLib.sourceTU_fn_UI_method_get_writer (UI_method_get_writer_inferred_spec prog.tags) := by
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

/-- `UI_method_set_closer`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
The postcondition says that the result is canonical and hands the footprint back: a cell
that is only read as it was, any other cell without its value. -/
def UI_method_set_closer_inferred_spec (tags : TypeEnv) : PCMFnSpec where
  paramTys := OpenSSL.CryptoUi.UiLib.sourceTU_fn_UI_method_set_closer.params.map (·.ty)
  retTy := OpenSSL.CryptoUi.UiLib.sourceTU_fn_UI_method_set_closer.retTy
  ghost := BlockId × Nat × Val
  pre := fun g args =>
    ⌜args = [.ptr g.1 (Int64.ofInt (g.2.1 : Int)), g.2.2] ∧ g.2.1 + 40 < ptrDiffLimit⌝ ∗
    PointsToAny tags g.1 (g.2.1 + 40) (.fnPtr (.int .i32) [(.ptr (.typedef "UI" (.structTy "ui_st")))] false)
  post := fun g _ rv =>
    ⌜PCMRetCanon OpenSSL.CryptoUi.UiLib.sourceTU_fn_UI_method_set_closer.retTy rv⌝ ∗
    PointsToAny tags g.1 (g.2.1 + 40) (.fnPtr (.int .i32) [(.ptr (.typedef "UI" (.structTy "ui_st")))] false)

theorem UI_method_set_closer_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat}
    (hfl0 : fieldLayout? prog.tags (.structTy "ui_method_st") "ui_close_session" = some (40, (.fnPtr (.int .i32) [(.ptr (.typedef "UI" (.structTy "ui_st")))] false))) :
    PCMBodyValid prog cfg ext n "UI_method_set_closer" OpenSSL.CryptoUi.UiLib.sourceTU_fn_UI_method_set_closer (UI_method_set_closer_inferred_spec prog.tags) := by
  pcm_enter
  rcases _g with ⟨b0, o0, _x1⟩
  have ⟨⟨heq, _hlim0⟩, _hSt⟩ := _hSt.elim_pure_sep_right
  dsimp only at heq _hSt _hlim0
  injection heq with _ha0 heq
  injection heq with _ha1 _
  subst _ha0
  pcm_run

end

section

open C99 Machine C99.Sem C99.Spec C99.Proof C99.Logic SepLogic SepLogic.PCM

/-- `UI_method_set_data_duplicator`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
The postcondition says that the result is canonical and hands the footprint back: a cell
that is only read as it was, any other cell without its value. -/
def UI_method_set_data_duplicator_inferred_spec (tags : TypeEnv) : PCMFnSpec where
  paramTys := OpenSSL.CryptoUi.UiLib.sourceTU_fn_UI_method_set_data_duplicator.params.map (·.ty)
  retTy := OpenSSL.CryptoUi.UiLib.sourceTU_fn_UI_method_set_data_duplicator.retTy
  ghost := BlockId × Nat × Val × Val
  pre := fun g args =>
    ⌜args = [.ptr g.1 (Int64.ofInt (g.2.1 : Int)), g.2.2.1, g.2.2.2] ∧ g.2.1 + 56 < ptrDiffLimit⌝ ∗
    PointsToAny tags g.1 (g.2.1 + 48) (.fnPtr (.ptr .void) [(.ptr (.typedef "UI" (.structTy "ui_st"))), (.ptr .void)] false) ∗
    PointsToAny tags g.1 (g.2.1 + 56) (.fnPtr .void [(.ptr (.typedef "UI" (.structTy "ui_st"))), (.ptr .void)] false)
  post := fun g _ rv =>
    ⌜PCMRetCanon OpenSSL.CryptoUi.UiLib.sourceTU_fn_UI_method_set_data_duplicator.retTy rv⌝ ∗
    PointsToAny tags g.1 (g.2.1 + 48) (.fnPtr (.ptr .void) [(.ptr (.typedef "UI" (.structTy "ui_st"))), (.ptr .void)] false) ∗
    PointsToAny tags g.1 (g.2.1 + 56) (.fnPtr .void [(.ptr (.typedef "UI" (.structTy "ui_st"))), (.ptr .void)] false)

theorem UI_method_set_data_duplicator_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat}
    (hfl0 : fieldLayout? prog.tags (.structTy "ui_method_st") "ui_duplicate_data" = some (48, (.fnPtr (.ptr .void) [(.ptr (.typedef "UI" (.structTy "ui_st"))), (.ptr .void)] false)))
    (hfl1 : fieldLayout? prog.tags (.structTy "ui_method_st") "ui_destroy_data" = some (56, (.fnPtr .void [(.ptr (.typedef "UI" (.structTy "ui_st"))), (.ptr .void)] false))) :
    PCMBodyValid prog cfg ext n "UI_method_set_data_duplicator" OpenSSL.CryptoUi.UiLib.sourceTU_fn_UI_method_set_data_duplicator (UI_method_set_data_duplicator_inferred_spec prog.tags) := by
  pcm_enter
  rcases _g with ⟨b0, o0, _x1, _x2⟩
  have ⟨⟨heq, _hlim0⟩, _hSt⟩ := _hSt.elim_pure_sep_right
  dsimp only at heq _hSt _hlim0
  injection heq with _ha0 heq
  injection heq with _ha1 heq
  injection heq with _ha2 _
  subst _ha0
  pcm_run

end

section

open C99 Machine C99.Sem C99.Spec C99.Proof C99.Logic SepLogic SepLogic.PCM

/-- `UI_method_set_flusher`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
The postcondition says that the result is canonical and hands the footprint back: a cell
that is only read as it was, any other cell without its value. -/
def UI_method_set_flusher_inferred_spec (tags : TypeEnv) : PCMFnSpec where
  paramTys := OpenSSL.CryptoUi.UiLib.sourceTU_fn_UI_method_set_flusher.params.map (·.ty)
  retTy := OpenSSL.CryptoUi.UiLib.sourceTU_fn_UI_method_set_flusher.retTy
  ghost := BlockId × Nat × Val
  pre := fun g args =>
    ⌜args = [.ptr g.1 (Int64.ofInt (g.2.1 : Int)), g.2.2] ∧ g.2.1 + 24 < ptrDiffLimit⌝ ∗
    PointsToAny tags g.1 (g.2.1 + 24) (.fnPtr (.int .i32) [(.ptr (.typedef "UI" (.structTy "ui_st")))] false)
  post := fun g _ rv =>
    ⌜PCMRetCanon OpenSSL.CryptoUi.UiLib.sourceTU_fn_UI_method_set_flusher.retTy rv⌝ ∗
    PointsToAny tags g.1 (g.2.1 + 24) (.fnPtr (.int .i32) [(.ptr (.typedef "UI" (.structTy "ui_st")))] false)

theorem UI_method_set_flusher_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat}
    (hfl0 : fieldLayout? prog.tags (.structTy "ui_method_st") "ui_flush" = some (24, (.fnPtr (.int .i32) [(.ptr (.typedef "UI" (.structTy "ui_st")))] false))) :
    PCMBodyValid prog cfg ext n "UI_method_set_flusher" OpenSSL.CryptoUi.UiLib.sourceTU_fn_UI_method_set_flusher (UI_method_set_flusher_inferred_spec prog.tags) := by
  pcm_enter
  rcases _g with ⟨b0, o0, _x1⟩
  have ⟨⟨heq, _hlim0⟩, _hSt⟩ := _hSt.elim_pure_sep_right
  dsimp only at heq _hSt _hlim0
  injection heq with _ha0 heq
  injection heq with _ha1 _
  subst _ha0
  pcm_run

end

section

open C99 Machine C99.Sem C99.Spec C99.Proof C99.Logic SepLogic SepLogic.PCM

/-- `UI_method_set_opener`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
The postcondition says that the result is canonical and hands the footprint back: a cell
that is only read as it was, any other cell without its value. -/
def UI_method_set_opener_inferred_spec (tags : TypeEnv) : PCMFnSpec where
  paramTys := OpenSSL.CryptoUi.UiLib.sourceTU_fn_UI_method_set_opener.params.map (·.ty)
  retTy := OpenSSL.CryptoUi.UiLib.sourceTU_fn_UI_method_set_opener.retTy
  ghost := BlockId × Nat × Val
  pre := fun g args =>
    ⌜args = [.ptr g.1 (Int64.ofInt (g.2.1 : Int)), g.2.2] ∧ g.2.1 + 8 < ptrDiffLimit⌝ ∗
    PointsToAny tags g.1 (g.2.1 + 8) (.fnPtr (.int .i32) [(.ptr (.typedef "UI" (.structTy "ui_st")))] false)
  post := fun g _ rv =>
    ⌜PCMRetCanon OpenSSL.CryptoUi.UiLib.sourceTU_fn_UI_method_set_opener.retTy rv⌝ ∗
    PointsToAny tags g.1 (g.2.1 + 8) (.fnPtr (.int .i32) [(.ptr (.typedef "UI" (.structTy "ui_st")))] false)

theorem UI_method_set_opener_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat}
    (hfl0 : fieldLayout? prog.tags (.structTy "ui_method_st") "ui_open_session" = some (8, (.fnPtr (.int .i32) [(.ptr (.typedef "UI" (.structTy "ui_st")))] false))) :
    PCMBodyValid prog cfg ext n "UI_method_set_opener" OpenSSL.CryptoUi.UiLib.sourceTU_fn_UI_method_set_opener (UI_method_set_opener_inferred_spec prog.tags) := by
  pcm_enter
  rcases _g with ⟨b0, o0, _x1⟩
  have ⟨⟨heq, _hlim0⟩, _hSt⟩ := _hSt.elim_pure_sep_right
  dsimp only at heq _hSt _hlim0
  injection heq with _ha0 heq
  injection heq with _ha1 _
  subst _ha0
  pcm_run

end

section

open C99 Machine C99.Sem C99.Spec C99.Proof C99.Logic SepLogic SepLogic.PCM

/-- `UI_method_set_prompt_constructor`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
The postcondition says that the result is canonical and hands the footprint back: a cell
that is only read as it was, any other cell without its value. -/
def UI_method_set_prompt_constructor_inferred_spec (tags : TypeEnv) : PCMFnSpec where
  paramTys := OpenSSL.CryptoUi.UiLib.sourceTU_fn_UI_method_set_prompt_constructor.params.map (·.ty)
  retTy := OpenSSL.CryptoUi.UiLib.sourceTU_fn_UI_method_set_prompt_constructor.retTy
  ghost := BlockId × Nat × Val
  pre := fun g args =>
    ⌜args = [.ptr g.1 (Int64.ofInt (g.2.1 : Int)), g.2.2] ∧ g.2.1 + 64 < ptrDiffLimit⌝ ∗
    PointsToAny tags g.1 (g.2.1 + 64) (.fnPtr (.ptr (.int .i8)) [(.ptr (.typedef "UI" (.structTy "ui_st"))), (.ptr (.const_ (.int .i8))), (.ptr (.const_ (.int .i8)))] false)
  post := fun g _ rv =>
    ⌜PCMRetCanon OpenSSL.CryptoUi.UiLib.sourceTU_fn_UI_method_set_prompt_constructor.retTy rv⌝ ∗
    PointsToAny tags g.1 (g.2.1 + 64) (.fnPtr (.ptr (.int .i8)) [(.ptr (.typedef "UI" (.structTy "ui_st"))), (.ptr (.const_ (.int .i8))), (.ptr (.const_ (.int .i8)))] false)

theorem UI_method_set_prompt_constructor_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat}
    (hfl0 : fieldLayout? prog.tags (.structTy "ui_method_st") "ui_construct_prompt" = some (64, (.fnPtr (.ptr (.int .i8)) [(.ptr (.typedef "UI" (.structTy "ui_st"))), (.ptr (.const_ (.int .i8))), (.ptr (.const_ (.int .i8)))] false))) :
    PCMBodyValid prog cfg ext n "UI_method_set_prompt_constructor" OpenSSL.CryptoUi.UiLib.sourceTU_fn_UI_method_set_prompt_constructor (UI_method_set_prompt_constructor_inferred_spec prog.tags) := by
  pcm_enter
  rcases _g with ⟨b0, o0, _x1⟩
  have ⟨⟨heq, _hlim0⟩, _hSt⟩ := _hSt.elim_pure_sep_right
  dsimp only at heq _hSt _hlim0
  injection heq with _ha0 heq
  injection heq with _ha1 _
  subst _ha0
  pcm_run

end

section

open C99 Machine C99.Sem C99.Spec C99.Proof C99.Logic SepLogic SepLogic.PCM

/-- `UI_method_set_reader`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
The postcondition says that the result is canonical and hands the footprint back: a cell
that is only read as it was, any other cell without its value. -/
def UI_method_set_reader_inferred_spec (tags : TypeEnv) : PCMFnSpec where
  paramTys := OpenSSL.CryptoUi.UiLib.sourceTU_fn_UI_method_set_reader.params.map (·.ty)
  retTy := OpenSSL.CryptoUi.UiLib.sourceTU_fn_UI_method_set_reader.retTy
  ghost := BlockId × Nat × Val
  pre := fun g args =>
    ⌜args = [.ptr g.1 (Int64.ofInt (g.2.1 : Int)), g.2.2] ∧ g.2.1 + 32 < ptrDiffLimit⌝ ∗
    PointsToAny tags g.1 (g.2.1 + 32) (.fnPtr (.int .i32) [(.ptr (.typedef "UI" (.structTy "ui_st"))), (.ptr (.typedef "UI_STRING" (.structTy "ui_string_st")))] false)
  post := fun g _ rv =>
    ⌜PCMRetCanon OpenSSL.CryptoUi.UiLib.sourceTU_fn_UI_method_set_reader.retTy rv⌝ ∗
    PointsToAny tags g.1 (g.2.1 + 32) (.fnPtr (.int .i32) [(.ptr (.typedef "UI" (.structTy "ui_st"))), (.ptr (.typedef "UI_STRING" (.structTy "ui_string_st")))] false)

theorem UI_method_set_reader_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat}
    (hfl0 : fieldLayout? prog.tags (.structTy "ui_method_st") "ui_read_string" = some (32, (.fnPtr (.int .i32) [(.ptr (.typedef "UI" (.structTy "ui_st"))), (.ptr (.typedef "UI_STRING" (.structTy "ui_string_st")))] false))) :
    PCMBodyValid prog cfg ext n "UI_method_set_reader" OpenSSL.CryptoUi.UiLib.sourceTU_fn_UI_method_set_reader (UI_method_set_reader_inferred_spec prog.tags) := by
  pcm_enter
  rcases _g with ⟨b0, o0, _x1⟩
  have ⟨⟨heq, _hlim0⟩, _hSt⟩ := _hSt.elim_pure_sep_right
  dsimp only at heq _hSt _hlim0
  injection heq with _ha0 heq
  injection heq with _ha1 _
  subst _ha0
  pcm_run

end

section

open C99 Machine C99.Sem C99.Spec C99.Proof C99.Logic SepLogic SepLogic.PCM

/-- `UI_method_set_writer`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
The postcondition says that the result is canonical and hands the footprint back: a cell
that is only read as it was, any other cell without its value. -/
def UI_method_set_writer_inferred_spec (tags : TypeEnv) : PCMFnSpec where
  paramTys := OpenSSL.CryptoUi.UiLib.sourceTU_fn_UI_method_set_writer.params.map (·.ty)
  retTy := OpenSSL.CryptoUi.UiLib.sourceTU_fn_UI_method_set_writer.retTy
  ghost := BlockId × Nat × Val
  pre := fun g args =>
    ⌜args = [.ptr g.1 (Int64.ofInt (g.2.1 : Int)), g.2.2] ∧ g.2.1 + 16 < ptrDiffLimit⌝ ∗
    PointsToAny tags g.1 (g.2.1 + 16) (.fnPtr (.int .i32) [(.ptr (.typedef "UI" (.structTy "ui_st"))), (.ptr (.typedef "UI_STRING" (.structTy "ui_string_st")))] false)
  post := fun g _ rv =>
    ⌜PCMRetCanon OpenSSL.CryptoUi.UiLib.sourceTU_fn_UI_method_set_writer.retTy rv⌝ ∗
    PointsToAny tags g.1 (g.2.1 + 16) (.fnPtr (.int .i32) [(.ptr (.typedef "UI" (.structTy "ui_st"))), (.ptr (.typedef "UI_STRING" (.structTy "ui_string_st")))] false)

theorem UI_method_set_writer_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat}
    (hfl0 : fieldLayout? prog.tags (.structTy "ui_method_st") "ui_write_string" = some (16, (.fnPtr (.int .i32) [(.ptr (.typedef "UI" (.structTy "ui_st"))), (.ptr (.typedef "UI_STRING" (.structTy "ui_string_st")))] false))) :
    PCMBodyValid prog cfg ext n "UI_method_set_writer" OpenSSL.CryptoUi.UiLib.sourceTU_fn_UI_method_set_writer (UI_method_set_writer_inferred_spec prog.tags) := by
  pcm_enter
  rcases _g with ⟨b0, o0, _x1⟩
  have ⟨⟨heq, _hlim0⟩, _hSt⟩ := _hSt.elim_pure_sep_right
  dsimp only at heq _hSt _hlim0
  injection heq with _ha0 heq
  injection heq with _ha1 _
  subst _ha0
  pcm_run

end

section

open C99 Machine C99.Sem C99.Spec C99.Proof C99.Logic SepLogic SepLogic.PCM

/-- `UI_set_method`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
The postcondition says that the result is canonical and hands the footprint back: a cell
that is only read as it was, any other cell without its value. -/
def UI_set_method_inferred_spec (tags : TypeEnv) : PCMFnSpec where
  paramTys := OpenSSL.CryptoUi.UiLib.sourceTU_fn_UI_set_method.params.map (·.ty)
  retTy := OpenSSL.CryptoUi.UiLib.sourceTU_fn_UI_set_method.retTy
  ghost := BlockId × Nat × BlockId × Nat
  pre := fun g args =>
    ⌜args = [.ptr g.1 (Int64.ofInt (g.2.1 : Int)), .ptr g.2.2.1 (Int64.ofInt (g.2.2.2 : Int))] ∧ g.2.1 < ptrDiffLimit ∧ g.2.2.2 < ptrDiffLimit⌝ ∗
    PointsToAny tags g.1 (g.2.1 + 0) (.ptr (.const_ (.typedef "UI_METHOD" (.structTy "ui_method_st"))))
  post := fun g _ rv =>
    ⌜PCMRetCanon OpenSSL.CryptoUi.UiLib.sourceTU_fn_UI_set_method.retTy rv⌝ ∗
    PointsToAny tags g.1 (g.2.1 + 0) (.ptr (.const_ (.typedef "UI_METHOD" (.structTy "ui_method_st"))))

theorem UI_set_method_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat}
    (hfl0 : fieldLayout? prog.tags (.structTy "ui_st") "meth" = some (0, (.ptr (.const_ (.typedef "UI_METHOD" (.structTy "ui_method_st")))))) :
    PCMBodyValid prog cfg ext n "UI_set_method" OpenSSL.CryptoUi.UiLib.sourceTU_fn_UI_set_method (UI_set_method_inferred_spec prog.tags) := by
  pcm_enter
  rcases _g with ⟨b0, o0, b1, o1⟩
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

/-- `ossl_check_UI_STRING_freefunc_type`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
The postcondition is weak: it says only that the result is canonical and does not hand the
footprint back. -/
def ossl_check_UI_STRING_freefunc_type_inferred_spec (_tags : TypeEnv) : PCMFnSpec where
  paramTys := OpenSSL.CryptoUi.UiLib.sourceTU_fn_ossl_check_UI_STRING_freefunc_type.params.map (·.ty)
  retTy := OpenSSL.CryptoUi.UiLib.sourceTU_fn_ossl_check_UI_STRING_freefunc_type.retTy
  ghost := Val
  pre := fun g args =>
    ⌜args = [g]⌝
  post := fun _ _ rv => ⌜PCMRetCanon OpenSSL.CryptoUi.UiLib.sourceTU_fn_ossl_check_UI_STRING_freefunc_type.retTy rv⌝

theorem ossl_check_UI_STRING_freefunc_type_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat} :
    PCMBodyValid prog cfg ext n "ossl_check_UI_STRING_freefunc_type" OpenSSL.CryptoUi.UiLib.sourceTU_fn_ossl_check_UI_STRING_freefunc_type (ossl_check_UI_STRING_freefunc_type_inferred_spec prog.tags) := by
  pcm_enter
  pcm_run

end

section

open C99 Machine C99.Sem C99.Spec C99.Proof C99.Logic SepLogic SepLogic.PCM

/-- `ossl_check_UI_STRING_sk_type`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
The postcondition is weak: it says only that the result is canonical and does not hand the
footprint back. -/
def ossl_check_UI_STRING_sk_type_inferred_spec (_tags : TypeEnv) : PCMFnSpec where
  paramTys := OpenSSL.CryptoUi.UiLib.sourceTU_fn_ossl_check_UI_STRING_sk_type.params.map (·.ty)
  retTy := OpenSSL.CryptoUi.UiLib.sourceTU_fn_ossl_check_UI_STRING_sk_type.retTy
  ghost := BlockId × Nat
  pre := fun g args =>
    ⌜args = [.ptr g.1 (Int64.ofInt (g.2 : Int))] ∧ g.2 < ptrDiffLimit⌝ ∗
    pemp
  post := fun _ _ rv => ⌜PCMRetCanon OpenSSL.CryptoUi.UiLib.sourceTU_fn_ossl_check_UI_STRING_sk_type.retTy rv⌝

theorem ossl_check_UI_STRING_sk_type_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat} :
    PCMBodyValid prog cfg ext n "ossl_check_UI_STRING_sk_type" OpenSSL.CryptoUi.UiLib.sourceTU_fn_ossl_check_UI_STRING_sk_type (ossl_check_UI_STRING_sk_type_inferred_spec prog.tags) := by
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

/-- `ossl_check_UI_STRING_type`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
The postcondition is weak: it says only that the result is canonical and does not hand the
footprint back. -/
def ossl_check_UI_STRING_type_inferred_spec (_tags : TypeEnv) : PCMFnSpec where
  paramTys := OpenSSL.CryptoUi.UiLib.sourceTU_fn_ossl_check_UI_STRING_type.params.map (·.ty)
  retTy := OpenSSL.CryptoUi.UiLib.sourceTU_fn_ossl_check_UI_STRING_type.retTy
  ghost := BlockId × Nat
  pre := fun g args =>
    ⌜args = [.ptr g.1 (Int64.ofInt (g.2 : Int))] ∧ g.2 < ptrDiffLimit⌝ ∗
    pemp
  post := fun _ _ rv => ⌜PCMRetCanon OpenSSL.CryptoUi.UiLib.sourceTU_fn_ossl_check_UI_STRING_type.retTy rv⌝

theorem ossl_check_UI_STRING_type_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat} :
    PCMBodyValid prog cfg ext n "ossl_check_UI_STRING_type" OpenSSL.CryptoUi.UiLib.sourceTU_fn_ossl_check_UI_STRING_type (ossl_check_UI_STRING_type_inferred_spec prog.tags) := by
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

/-- `ossl_check_const_UI_STRING_sk_type`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
The postcondition is weak: it says only that the result is canonical and does not hand the
footprint back. -/
def ossl_check_const_UI_STRING_sk_type_inferred_spec (_tags : TypeEnv) : PCMFnSpec where
  paramTys := OpenSSL.CryptoUi.UiLib.sourceTU_fn_ossl_check_const_UI_STRING_sk_type.params.map (·.ty)
  retTy := OpenSSL.CryptoUi.UiLib.sourceTU_fn_ossl_check_const_UI_STRING_sk_type.retTy
  ghost := BlockId × Nat
  pre := fun g args =>
    ⌜args = [.ptr g.1 (Int64.ofInt (g.2 : Int))] ∧ g.2 < ptrDiffLimit⌝ ∗
    pemp
  post := fun _ _ rv => ⌜PCMRetCanon OpenSSL.CryptoUi.UiLib.sourceTU_fn_ossl_check_const_UI_STRING_sk_type.retTy rv⌝

theorem ossl_check_const_UI_STRING_sk_type_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat} :
    PCMBodyValid prog cfg ext n "ossl_check_const_UI_STRING_sk_type" OpenSSL.CryptoUi.UiLib.sourceTU_fn_ossl_check_const_UI_STRING_sk_type (ossl_check_const_UI_STRING_sk_type_inferred_spec prog.tags) := by
  pcm_enter
  rcases _g with ⟨b0, o0⟩
  have ⟨⟨heq, _hlim0⟩, _hSt⟩ := _hSt.elim_pure_sep_right
  dsimp only at heq _hSt _hlim0
  injection heq with _ha0 _
  subst _ha0
  pcm_run

end

end OpenSSL.Proof.Inferred.CryptoUiUiLib
