import OpenSSL.Code.crypto.store.«store_register.c»
import SepLogic.PCM.AutoSegment

/-!
# `crypto/store/store_register.c`: bodies proved under an inferred footprint

`OSSL_STORE_LOADER_get0_scheme`, `OSSL_STORE_LOADER_set_attach`, `OSSL_STORE_LOADER_set_close`,
`OSSL_STORE_LOADER_set_ctrl`, `OSSL_STORE_LOADER_set_eof`, `OSSL_STORE_LOADER_set_error`,
`OSSL_STORE_LOADER_set_expect`, `OSSL_STORE_LOADER_set_find`, `OSSL_STORE_LOADER_set_load`,
`OSSL_STORE_LOADER_set_open`, `OSSL_STORE_LOADER_set_open_ex`.

Each specification and proof below is the output of `pcm_infer_fn` (`SepLogic.PCM.AutoInfer`)
on the function, as printed. The specification owns the cells the body touches and assumes
every pointer it dereferences valid and the cells disjoint, as its docstring says; the struct
layouts it uses are hypotheses. The proof is `pcm_run`.

These theorems are statements about the bodies in the PCM logic and are not conjuncts of the
project's safety goal (`OpenSSL/Safety.lean`).
-/

set_option maxRecDepth 100000
set_option maxHeartbeats 2000000

namespace OpenSSL.Proof.Inferred.CryptoStoreStoreRegister

section

open C99 Machine C99.Sem C99.Spec C99.Proof C99.Logic SepLogic SepLogic.PCM

/-- `OSSL_STORE_LOADER_get0_scheme`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
The postcondition says that the result is canonical and hands the footprint back: a cell
that is only read as it was, any other cell without its value. -/
def OSSL_STORE_LOADER_get0_scheme_inferred_spec (tags : TypeEnv) : PCMFnSpec where
  paramTys := OpenSSL.CryptoStore.StoreRegister.sourceTU_fn_OSSL_STORE_LOADER_get0_scheme.params.map (·.ty)
  retTy := OpenSSL.CryptoStore.StoreRegister.sourceTU_fn_OSSL_STORE_LOADER_get0_scheme.retTy
  ghost := BlockId × Nat × Frac × Val
  pre := fun g args =>
    ⌜args = [.ptr g.1 (Int64.ofInt (g.2.1 : Int))] ∧ g.2.1 < ptrDiffLimit⌝ ∗
    PointsTo tags g.1 (g.2.1 + 0) g.2.2.1 (.ptr (.const_ (.int .i8))) g.2.2.2
  post := fun g _ rv =>
    ⌜PCMRetCanon OpenSSL.CryptoStore.StoreRegister.sourceTU_fn_OSSL_STORE_LOADER_get0_scheme.retTy rv⌝ ∗
    PointsTo tags g.1 (g.2.1 + 0) g.2.2.1 (.ptr (.const_ (.int .i8))) g.2.2.2

theorem OSSL_STORE_LOADER_get0_scheme_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat}
    (hfl0 : fieldLayout? prog.tags (.structTy "ossl_store_loader_st") "scheme" = some (0, (.ptr (.const_ (.int .i8))))) :
    PCMBodyValid prog cfg ext n "OSSL_STORE_LOADER_get0_scheme" OpenSSL.CryptoStore.StoreRegister.sourceTU_fn_OSSL_STORE_LOADER_get0_scheme (OSSL_STORE_LOADER_get0_scheme_inferred_spec prog.tags) := by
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

/-- `OSSL_STORE_LOADER_set_attach`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
The postcondition says that the result is canonical and hands the footprint back: a cell
that is only read as it was, any other cell without its value. -/
def OSSL_STORE_LOADER_set_attach_inferred_spec (tags : TypeEnv) : PCMFnSpec where
  paramTys := OpenSSL.CryptoStore.StoreRegister.sourceTU_fn_OSSL_STORE_LOADER_set_attach.params.map (·.ty)
  retTy := OpenSSL.CryptoStore.StoreRegister.sourceTU_fn_OSSL_STORE_LOADER_set_attach.retTy
  ghost := BlockId × Nat × Val
  pre := fun g args =>
    ⌜args = [.ptr g.1 (Int64.ofInt (g.2.1 : Int)), g.2.2] ∧ g.2.1 + 16 < ptrDiffLimit⌝ ∗
    PointsToAny tags g.1 (g.2.1 + 16) (.typedef "OSSL_STORE_attach_fn" (.fnPtr (.ptr (.typedef "OSSL_STORE_LOADER_CTX" (.structTy "ossl_store_loader_ctx_st"))) [(.ptr (.const_ (.typedef "OSSL_STORE_LOADER" (.structTy "ossl_store_loader_st")))), (.ptr (.typedef "BIO" (.structTy "bio_st"))), (.ptr (.typedef "OSSL_LIB_CTX" (.structTy "ossl_lib_ctx_st"))), (.ptr (.const_ (.int .i8))), (.ptr (.const_ (.typedef "UI_METHOD" (.structTy "ui_method_st")))), (.ptr .void)] false))
  post := fun g _ rv =>
    ⌜PCMRetCanon OpenSSL.CryptoStore.StoreRegister.sourceTU_fn_OSSL_STORE_LOADER_set_attach.retTy rv⌝ ∗
    PointsToAny tags g.1 (g.2.1 + 16) (.typedef "OSSL_STORE_attach_fn" (.fnPtr (.ptr (.typedef "OSSL_STORE_LOADER_CTX" (.structTy "ossl_store_loader_ctx_st"))) [(.ptr (.const_ (.typedef "OSSL_STORE_LOADER" (.structTy "ossl_store_loader_st")))), (.ptr (.typedef "BIO" (.structTy "bio_st"))), (.ptr (.typedef "OSSL_LIB_CTX" (.structTy "ossl_lib_ctx_st"))), (.ptr (.const_ (.int .i8))), (.ptr (.const_ (.typedef "UI_METHOD" (.structTy "ui_method_st")))), (.ptr .void)] false))

theorem OSSL_STORE_LOADER_set_attach_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat}
    (hfl0 : fieldLayout? prog.tags (.structTy "ossl_store_loader_st") "attach" = some (16, (.typedef "OSSL_STORE_attach_fn" (.fnPtr (.ptr (.typedef "OSSL_STORE_LOADER_CTX" (.structTy "ossl_store_loader_ctx_st"))) [(.ptr (.const_ (.typedef "OSSL_STORE_LOADER" (.structTy "ossl_store_loader_st")))), (.ptr (.typedef "BIO" (.structTy "bio_st"))), (.ptr (.typedef "OSSL_LIB_CTX" (.structTy "ossl_lib_ctx_st"))), (.ptr (.const_ (.int .i8))), (.ptr (.const_ (.typedef "UI_METHOD" (.structTy "ui_method_st")))), (.ptr .void)] false)))) :
    PCMBodyValid prog cfg ext n "OSSL_STORE_LOADER_set_attach" OpenSSL.CryptoStore.StoreRegister.sourceTU_fn_OSSL_STORE_LOADER_set_attach (OSSL_STORE_LOADER_set_attach_inferred_spec prog.tags) := by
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

/-- `OSSL_STORE_LOADER_set_close`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
The postcondition says that the result is canonical and hands the footprint back: a cell
that is only read as it was, any other cell without its value. -/
def OSSL_STORE_LOADER_set_close_inferred_spec (tags : TypeEnv) : PCMFnSpec where
  paramTys := OpenSSL.CryptoStore.StoreRegister.sourceTU_fn_OSSL_STORE_LOADER_set_close.params.map (·.ty)
  retTy := OpenSSL.CryptoStore.StoreRegister.sourceTU_fn_OSSL_STORE_LOADER_set_close.retTy
  ghost := BlockId × Nat × Val
  pre := fun g args =>
    ⌜args = [.ptr g.1 (Int64.ofInt (g.2.1 : Int)), g.2.2] ∧ g.2.1 + 72 < ptrDiffLimit⌝ ∗
    PointsToAny tags g.1 (g.2.1 + 72) (.typedef "OSSL_STORE_close_fn" (.fnPtr (.int .i32) [(.ptr (.typedef "OSSL_STORE_LOADER_CTX" (.structTy "ossl_store_loader_ctx_st")))] false))
  post := fun g _ rv =>
    ⌜PCMRetCanon OpenSSL.CryptoStore.StoreRegister.sourceTU_fn_OSSL_STORE_LOADER_set_close.retTy rv⌝ ∗
    PointsToAny tags g.1 (g.2.1 + 72) (.typedef "OSSL_STORE_close_fn" (.fnPtr (.int .i32) [(.ptr (.typedef "OSSL_STORE_LOADER_CTX" (.structTy "ossl_store_loader_ctx_st")))] false))

theorem OSSL_STORE_LOADER_set_close_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat}
    (hfl0 : fieldLayout? prog.tags (.structTy "ossl_store_loader_st") "closefn" = some (72, (.typedef "OSSL_STORE_close_fn" (.fnPtr (.int .i32) [(.ptr (.typedef "OSSL_STORE_LOADER_CTX" (.structTy "ossl_store_loader_ctx_st")))] false)))) :
    PCMBodyValid prog cfg ext n "OSSL_STORE_LOADER_set_close" OpenSSL.CryptoStore.StoreRegister.sourceTU_fn_OSSL_STORE_LOADER_set_close (OSSL_STORE_LOADER_set_close_inferred_spec prog.tags) := by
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

/-- `OSSL_STORE_LOADER_set_ctrl`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
The postcondition says that the result is canonical and hands the footprint back: a cell
that is only read as it was, any other cell without its value. -/
def OSSL_STORE_LOADER_set_ctrl_inferred_spec (tags : TypeEnv) : PCMFnSpec where
  paramTys := OpenSSL.CryptoStore.StoreRegister.sourceTU_fn_OSSL_STORE_LOADER_set_ctrl.params.map (·.ty)
  retTy := OpenSSL.CryptoStore.StoreRegister.sourceTU_fn_OSSL_STORE_LOADER_set_ctrl.retTy
  ghost := BlockId × Nat × Val
  pre := fun g args =>
    ⌜args = [.ptr g.1 (Int64.ofInt (g.2.1 : Int)), g.2.2] ∧ g.2.1 + 24 < ptrDiffLimit⌝ ∗
    PointsToAny tags g.1 (g.2.1 + 24) (.typedef "OSSL_STORE_ctrl_fn" (.fnPtr (.int .i32) [(.ptr (.typedef "OSSL_STORE_LOADER_CTX" (.structTy "ossl_store_loader_ctx_st"))), (.int .i32), .vaList] false))
  post := fun g _ rv =>
    ⌜PCMRetCanon OpenSSL.CryptoStore.StoreRegister.sourceTU_fn_OSSL_STORE_LOADER_set_ctrl.retTy rv⌝ ∗
    PointsToAny tags g.1 (g.2.1 + 24) (.typedef "OSSL_STORE_ctrl_fn" (.fnPtr (.int .i32) [(.ptr (.typedef "OSSL_STORE_LOADER_CTX" (.structTy "ossl_store_loader_ctx_st"))), (.int .i32), .vaList] false))

theorem OSSL_STORE_LOADER_set_ctrl_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat}
    (hfl0 : fieldLayout? prog.tags (.structTy "ossl_store_loader_st") "ctrl" = some (24, (.typedef "OSSL_STORE_ctrl_fn" (.fnPtr (.int .i32) [(.ptr (.typedef "OSSL_STORE_LOADER_CTX" (.structTy "ossl_store_loader_ctx_st"))), (.int .i32), .vaList] false)))) :
    PCMBodyValid prog cfg ext n "OSSL_STORE_LOADER_set_ctrl" OpenSSL.CryptoStore.StoreRegister.sourceTU_fn_OSSL_STORE_LOADER_set_ctrl (OSSL_STORE_LOADER_set_ctrl_inferred_spec prog.tags) := by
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

/-- `OSSL_STORE_LOADER_set_eof`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
The postcondition says that the result is canonical and hands the footprint back: a cell
that is only read as it was, any other cell without its value. -/
def OSSL_STORE_LOADER_set_eof_inferred_spec (tags : TypeEnv) : PCMFnSpec where
  paramTys := OpenSSL.CryptoStore.StoreRegister.sourceTU_fn_OSSL_STORE_LOADER_set_eof.params.map (·.ty)
  retTy := OpenSSL.CryptoStore.StoreRegister.sourceTU_fn_OSSL_STORE_LOADER_set_eof.retTy
  ghost := BlockId × Nat × Val
  pre := fun g args =>
    ⌜args = [.ptr g.1 (Int64.ofInt (g.2.1 : Int)), g.2.2] ∧ g.2.1 + 56 < ptrDiffLimit⌝ ∗
    PointsToAny tags g.1 (g.2.1 + 56) (.typedef "OSSL_STORE_eof_fn" (.fnPtr (.int .i32) [(.ptr (.typedef "OSSL_STORE_LOADER_CTX" (.structTy "ossl_store_loader_ctx_st")))] false))
  post := fun g _ rv =>
    ⌜PCMRetCanon OpenSSL.CryptoStore.StoreRegister.sourceTU_fn_OSSL_STORE_LOADER_set_eof.retTy rv⌝ ∗
    PointsToAny tags g.1 (g.2.1 + 56) (.typedef "OSSL_STORE_eof_fn" (.fnPtr (.int .i32) [(.ptr (.typedef "OSSL_STORE_LOADER_CTX" (.structTy "ossl_store_loader_ctx_st")))] false))

theorem OSSL_STORE_LOADER_set_eof_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat}
    (hfl0 : fieldLayout? prog.tags (.structTy "ossl_store_loader_st") "eof" = some (56, (.typedef "OSSL_STORE_eof_fn" (.fnPtr (.int .i32) [(.ptr (.typedef "OSSL_STORE_LOADER_CTX" (.structTy "ossl_store_loader_ctx_st")))] false)))) :
    PCMBodyValid prog cfg ext n "OSSL_STORE_LOADER_set_eof" OpenSSL.CryptoStore.StoreRegister.sourceTU_fn_OSSL_STORE_LOADER_set_eof (OSSL_STORE_LOADER_set_eof_inferred_spec prog.tags) := by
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

/-- `OSSL_STORE_LOADER_set_error`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
The postcondition says that the result is canonical and hands the footprint back: a cell
that is only read as it was, any other cell without its value. -/
def OSSL_STORE_LOADER_set_error_inferred_spec (tags : TypeEnv) : PCMFnSpec where
  paramTys := OpenSSL.CryptoStore.StoreRegister.sourceTU_fn_OSSL_STORE_LOADER_set_error.params.map (·.ty)
  retTy := OpenSSL.CryptoStore.StoreRegister.sourceTU_fn_OSSL_STORE_LOADER_set_error.retTy
  ghost := BlockId × Nat × Val
  pre := fun g args =>
    ⌜args = [.ptr g.1 (Int64.ofInt (g.2.1 : Int)), g.2.2] ∧ g.2.1 + 64 < ptrDiffLimit⌝ ∗
    PointsToAny tags g.1 (g.2.1 + 64) (.typedef "OSSL_STORE_error_fn" (.fnPtr (.int .i32) [(.ptr (.typedef "OSSL_STORE_LOADER_CTX" (.structTy "ossl_store_loader_ctx_st")))] false))
  post := fun g _ rv =>
    ⌜PCMRetCanon OpenSSL.CryptoStore.StoreRegister.sourceTU_fn_OSSL_STORE_LOADER_set_error.retTy rv⌝ ∗
    PointsToAny tags g.1 (g.2.1 + 64) (.typedef "OSSL_STORE_error_fn" (.fnPtr (.int .i32) [(.ptr (.typedef "OSSL_STORE_LOADER_CTX" (.structTy "ossl_store_loader_ctx_st")))] false))

theorem OSSL_STORE_LOADER_set_error_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat}
    (hfl0 : fieldLayout? prog.tags (.structTy "ossl_store_loader_st") "error" = some (64, (.typedef "OSSL_STORE_error_fn" (.fnPtr (.int .i32) [(.ptr (.typedef "OSSL_STORE_LOADER_CTX" (.structTy "ossl_store_loader_ctx_st")))] false)))) :
    PCMBodyValid prog cfg ext n "OSSL_STORE_LOADER_set_error" OpenSSL.CryptoStore.StoreRegister.sourceTU_fn_OSSL_STORE_LOADER_set_error (OSSL_STORE_LOADER_set_error_inferred_spec prog.tags) := by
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

/-- `OSSL_STORE_LOADER_set_expect`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
The postcondition says that the result is canonical and hands the footprint back: a cell
that is only read as it was, any other cell without its value. -/
def OSSL_STORE_LOADER_set_expect_inferred_spec (tags : TypeEnv) : PCMFnSpec where
  paramTys := OpenSSL.CryptoStore.StoreRegister.sourceTU_fn_OSSL_STORE_LOADER_set_expect.params.map (·.ty)
  retTy := OpenSSL.CryptoStore.StoreRegister.sourceTU_fn_OSSL_STORE_LOADER_set_expect.retTy
  ghost := BlockId × Nat × Val
  pre := fun g args =>
    ⌜args = [.ptr g.1 (Int64.ofInt (g.2.1 : Int)), g.2.2] ∧ g.2.1 + 32 < ptrDiffLimit⌝ ∗
    PointsToAny tags g.1 (g.2.1 + 32) (.typedef "OSSL_STORE_expect_fn" (.fnPtr (.int .i32) [(.ptr (.typedef "OSSL_STORE_LOADER_CTX" (.structTy "ossl_store_loader_ctx_st"))), (.int .i32)] false))
  post := fun g _ rv =>
    ⌜PCMRetCanon OpenSSL.CryptoStore.StoreRegister.sourceTU_fn_OSSL_STORE_LOADER_set_expect.retTy rv⌝ ∗
    PointsToAny tags g.1 (g.2.1 + 32) (.typedef "OSSL_STORE_expect_fn" (.fnPtr (.int .i32) [(.ptr (.typedef "OSSL_STORE_LOADER_CTX" (.structTy "ossl_store_loader_ctx_st"))), (.int .i32)] false))

theorem OSSL_STORE_LOADER_set_expect_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat}
    (hfl0 : fieldLayout? prog.tags (.structTy "ossl_store_loader_st") "expect" = some (32, (.typedef "OSSL_STORE_expect_fn" (.fnPtr (.int .i32) [(.ptr (.typedef "OSSL_STORE_LOADER_CTX" (.structTy "ossl_store_loader_ctx_st"))), (.int .i32)] false)))) :
    PCMBodyValid prog cfg ext n "OSSL_STORE_LOADER_set_expect" OpenSSL.CryptoStore.StoreRegister.sourceTU_fn_OSSL_STORE_LOADER_set_expect (OSSL_STORE_LOADER_set_expect_inferred_spec prog.tags) := by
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

/-- `OSSL_STORE_LOADER_set_find`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
The postcondition says that the result is canonical and hands the footprint back: a cell
that is only read as it was, any other cell without its value. -/
def OSSL_STORE_LOADER_set_find_inferred_spec (tags : TypeEnv) : PCMFnSpec where
  paramTys := OpenSSL.CryptoStore.StoreRegister.sourceTU_fn_OSSL_STORE_LOADER_set_find.params.map (·.ty)
  retTy := OpenSSL.CryptoStore.StoreRegister.sourceTU_fn_OSSL_STORE_LOADER_set_find.retTy
  ghost := BlockId × Nat × Val
  pre := fun g args =>
    ⌜args = [.ptr g.1 (Int64.ofInt (g.2.1 : Int)), g.2.2] ∧ g.2.1 + 40 < ptrDiffLimit⌝ ∗
    PointsToAny tags g.1 (g.2.1 + 40) (.typedef "OSSL_STORE_find_fn" (.fnPtr (.int .i32) [(.ptr (.typedef "OSSL_STORE_LOADER_CTX" (.structTy "ossl_store_loader_ctx_st"))), (.ptr (.const_ (.typedef "OSSL_STORE_SEARCH" (.structTy "ossl_store_search_st"))))] false))
  post := fun g _ rv =>
    ⌜PCMRetCanon OpenSSL.CryptoStore.StoreRegister.sourceTU_fn_OSSL_STORE_LOADER_set_find.retTy rv⌝ ∗
    PointsToAny tags g.1 (g.2.1 + 40) (.typedef "OSSL_STORE_find_fn" (.fnPtr (.int .i32) [(.ptr (.typedef "OSSL_STORE_LOADER_CTX" (.structTy "ossl_store_loader_ctx_st"))), (.ptr (.const_ (.typedef "OSSL_STORE_SEARCH" (.structTy "ossl_store_search_st"))))] false))

theorem OSSL_STORE_LOADER_set_find_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat}
    (hfl0 : fieldLayout? prog.tags (.structTy "ossl_store_loader_st") "find" = some (40, (.typedef "OSSL_STORE_find_fn" (.fnPtr (.int .i32) [(.ptr (.typedef "OSSL_STORE_LOADER_CTX" (.structTy "ossl_store_loader_ctx_st"))), (.ptr (.const_ (.typedef "OSSL_STORE_SEARCH" (.structTy "ossl_store_search_st"))))] false)))) :
    PCMBodyValid prog cfg ext n "OSSL_STORE_LOADER_set_find" OpenSSL.CryptoStore.StoreRegister.sourceTU_fn_OSSL_STORE_LOADER_set_find (OSSL_STORE_LOADER_set_find_inferred_spec prog.tags) := by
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

/-- `OSSL_STORE_LOADER_set_load`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
The postcondition says that the result is canonical and hands the footprint back: a cell
that is only read as it was, any other cell without its value. -/
def OSSL_STORE_LOADER_set_load_inferred_spec (tags : TypeEnv) : PCMFnSpec where
  paramTys := OpenSSL.CryptoStore.StoreRegister.sourceTU_fn_OSSL_STORE_LOADER_set_load.params.map (·.ty)
  retTy := OpenSSL.CryptoStore.StoreRegister.sourceTU_fn_OSSL_STORE_LOADER_set_load.retTy
  ghost := BlockId × Nat × Val
  pre := fun g args =>
    ⌜args = [.ptr g.1 (Int64.ofInt (g.2.1 : Int)), g.2.2] ∧ g.2.1 + 48 < ptrDiffLimit⌝ ∗
    PointsToAny tags g.1 (g.2.1 + 48) (.typedef "OSSL_STORE_load_fn" (.fnPtr (.ptr (.typedef "OSSL_STORE_INFO" (.structTy "ossl_store_info_st"))) [(.ptr (.typedef "OSSL_STORE_LOADER_CTX" (.structTy "ossl_store_loader_ctx_st"))), (.ptr (.const_ (.typedef "UI_METHOD" (.structTy "ui_method_st")))), (.ptr .void)] false))
  post := fun g _ rv =>
    ⌜PCMRetCanon OpenSSL.CryptoStore.StoreRegister.sourceTU_fn_OSSL_STORE_LOADER_set_load.retTy rv⌝ ∗
    PointsToAny tags g.1 (g.2.1 + 48) (.typedef "OSSL_STORE_load_fn" (.fnPtr (.ptr (.typedef "OSSL_STORE_INFO" (.structTy "ossl_store_info_st"))) [(.ptr (.typedef "OSSL_STORE_LOADER_CTX" (.structTy "ossl_store_loader_ctx_st"))), (.ptr (.const_ (.typedef "UI_METHOD" (.structTy "ui_method_st")))), (.ptr .void)] false))

theorem OSSL_STORE_LOADER_set_load_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat}
    (hfl0 : fieldLayout? prog.tags (.structTy "ossl_store_loader_st") "load" = some (48, (.typedef "OSSL_STORE_load_fn" (.fnPtr (.ptr (.typedef "OSSL_STORE_INFO" (.structTy "ossl_store_info_st"))) [(.ptr (.typedef "OSSL_STORE_LOADER_CTX" (.structTy "ossl_store_loader_ctx_st"))), (.ptr (.const_ (.typedef "UI_METHOD" (.structTy "ui_method_st")))), (.ptr .void)] false)))) :
    PCMBodyValid prog cfg ext n "OSSL_STORE_LOADER_set_load" OpenSSL.CryptoStore.StoreRegister.sourceTU_fn_OSSL_STORE_LOADER_set_load (OSSL_STORE_LOADER_set_load_inferred_spec prog.tags) := by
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

/-- `OSSL_STORE_LOADER_set_open`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
The postcondition says that the result is canonical and hands the footprint back: a cell
that is only read as it was, any other cell without its value. -/
def OSSL_STORE_LOADER_set_open_inferred_spec (tags : TypeEnv) : PCMFnSpec where
  paramTys := OpenSSL.CryptoStore.StoreRegister.sourceTU_fn_OSSL_STORE_LOADER_set_open.params.map (·.ty)
  retTy := OpenSSL.CryptoStore.StoreRegister.sourceTU_fn_OSSL_STORE_LOADER_set_open.retTy
  ghost := BlockId × Nat × Val
  pre := fun g args =>
    ⌜args = [.ptr g.1 (Int64.ofInt (g.2.1 : Int)), g.2.2] ∧ g.2.1 + 8 < ptrDiffLimit⌝ ∗
    PointsToAny tags g.1 (g.2.1 + 8) (.typedef "OSSL_STORE_open_fn" (.fnPtr (.ptr (.typedef "OSSL_STORE_LOADER_CTX" (.structTy "ossl_store_loader_ctx_st"))) [(.ptr (.const_ (.typedef "OSSL_STORE_LOADER" (.structTy "ossl_store_loader_st")))), (.ptr (.const_ (.int .i8))), (.ptr (.const_ (.typedef "UI_METHOD" (.structTy "ui_method_st")))), (.ptr .void)] false))
  post := fun g _ rv =>
    ⌜PCMRetCanon OpenSSL.CryptoStore.StoreRegister.sourceTU_fn_OSSL_STORE_LOADER_set_open.retTy rv⌝ ∗
    PointsToAny tags g.1 (g.2.1 + 8) (.typedef "OSSL_STORE_open_fn" (.fnPtr (.ptr (.typedef "OSSL_STORE_LOADER_CTX" (.structTy "ossl_store_loader_ctx_st"))) [(.ptr (.const_ (.typedef "OSSL_STORE_LOADER" (.structTy "ossl_store_loader_st")))), (.ptr (.const_ (.int .i8))), (.ptr (.const_ (.typedef "UI_METHOD" (.structTy "ui_method_st")))), (.ptr .void)] false))

theorem OSSL_STORE_LOADER_set_open_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat}
    (hfl0 : fieldLayout? prog.tags (.structTy "ossl_store_loader_st") "open" = some (8, (.typedef "OSSL_STORE_open_fn" (.fnPtr (.ptr (.typedef "OSSL_STORE_LOADER_CTX" (.structTy "ossl_store_loader_ctx_st"))) [(.ptr (.const_ (.typedef "OSSL_STORE_LOADER" (.structTy "ossl_store_loader_st")))), (.ptr (.const_ (.int .i8))), (.ptr (.const_ (.typedef "UI_METHOD" (.structTy "ui_method_st")))), (.ptr .void)] false)))) :
    PCMBodyValid prog cfg ext n "OSSL_STORE_LOADER_set_open" OpenSSL.CryptoStore.StoreRegister.sourceTU_fn_OSSL_STORE_LOADER_set_open (OSSL_STORE_LOADER_set_open_inferred_spec prog.tags) := by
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

/-- `OSSL_STORE_LOADER_set_open_ex`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
The postcondition says that the result is canonical and hands the footprint back: a cell
that is only read as it was, any other cell without its value. -/
def OSSL_STORE_LOADER_set_open_ex_inferred_spec (tags : TypeEnv) : PCMFnSpec where
  paramTys := OpenSSL.CryptoStore.StoreRegister.sourceTU_fn_OSSL_STORE_LOADER_set_open_ex.params.map (·.ty)
  retTy := OpenSSL.CryptoStore.StoreRegister.sourceTU_fn_OSSL_STORE_LOADER_set_open_ex.retTy
  ghost := BlockId × Nat × Val
  pre := fun g args =>
    ⌜args = [.ptr g.1 (Int64.ofInt (g.2.1 : Int)), g.2.2] ∧ g.2.1 + 80 < ptrDiffLimit⌝ ∗
    PointsToAny tags g.1 (g.2.1 + 80) (.typedef "OSSL_STORE_open_ex_fn" (.fnPtr (.ptr (.typedef "OSSL_STORE_LOADER_CTX" (.structTy "ossl_store_loader_ctx_st"))) [(.ptr (.const_ (.typedef "OSSL_STORE_LOADER" (.structTy "ossl_store_loader_st")))), (.ptr (.const_ (.int .i8))), (.ptr (.typedef "OSSL_LIB_CTX" (.structTy "ossl_lib_ctx_st"))), (.ptr (.const_ (.int .i8))), (.ptr (.const_ (.typedef "UI_METHOD" (.structTy "ui_method_st")))), (.ptr .void)] false))
  post := fun g _ rv =>
    ⌜PCMRetCanon OpenSSL.CryptoStore.StoreRegister.sourceTU_fn_OSSL_STORE_LOADER_set_open_ex.retTy rv⌝ ∗
    PointsToAny tags g.1 (g.2.1 + 80) (.typedef "OSSL_STORE_open_ex_fn" (.fnPtr (.ptr (.typedef "OSSL_STORE_LOADER_CTX" (.structTy "ossl_store_loader_ctx_st"))) [(.ptr (.const_ (.typedef "OSSL_STORE_LOADER" (.structTy "ossl_store_loader_st")))), (.ptr (.const_ (.int .i8))), (.ptr (.typedef "OSSL_LIB_CTX" (.structTy "ossl_lib_ctx_st"))), (.ptr (.const_ (.int .i8))), (.ptr (.const_ (.typedef "UI_METHOD" (.structTy "ui_method_st")))), (.ptr .void)] false))

theorem OSSL_STORE_LOADER_set_open_ex_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat}
    (hfl0 : fieldLayout? prog.tags (.structTy "ossl_store_loader_st") "open_ex" = some (80, (.typedef "OSSL_STORE_open_ex_fn" (.fnPtr (.ptr (.typedef "OSSL_STORE_LOADER_CTX" (.structTy "ossl_store_loader_ctx_st"))) [(.ptr (.const_ (.typedef "OSSL_STORE_LOADER" (.structTy "ossl_store_loader_st")))), (.ptr (.const_ (.int .i8))), (.ptr (.typedef "OSSL_LIB_CTX" (.structTy "ossl_lib_ctx_st"))), (.ptr (.const_ (.int .i8))), (.ptr (.const_ (.typedef "UI_METHOD" (.structTy "ui_method_st")))), (.ptr .void)] false)))) :
    PCMBodyValid prog cfg ext n "OSSL_STORE_LOADER_set_open_ex" OpenSSL.CryptoStore.StoreRegister.sourceTU_fn_OSSL_STORE_LOADER_set_open_ex (OSSL_STORE_LOADER_set_open_ex_inferred_spec prog.tags) := by
  pcm_enter
  rcases _g with ⟨b0, o0, _x1⟩
  have ⟨⟨heq, _hlim0⟩, _hSt⟩ := _hSt.elim_pure_sep_right
  dsimp only at heq _hSt _hlim0
  injection heq with _ha0 heq
  injection heq with _ha1 _
  subst _ha0
  pcm_run

end

end OpenSSL.Proof.Inferred.CryptoStoreStoreRegister
