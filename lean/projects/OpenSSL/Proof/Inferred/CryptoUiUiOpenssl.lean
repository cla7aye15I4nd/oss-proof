import OpenSSL.Code.crypto.ui.«ui_openssl.c»
import SepLogic.PCM.AutoSegment

/-!
# `crypto/ui/ui_openssl.c`: bodies proved under an inferred footprint

`UI_OpenSSL`, `UI_get_default_method`, `UI_set_default_method`, `recsig`.

Each specification and proof below is the output of `pcm_infer_fn` (`SepLogic.PCM.AutoInfer`)
on the function, as printed. The specification owns the cells the body touches and assumes
every pointer it dereferences valid and the cells disjoint, as its docstring says; the struct
layouts it uses are hypotheses. The proof is `pcm_run`.

These theorems are statements about the bodies in the PCM logic and are not conjuncts of the
project's safety goal (`OpenSSL/Safety.lean`).
-/

set_option maxRecDepth 100000
set_option maxHeartbeats 2000000

namespace OpenSSL.Proof.Inferred.CryptoUiUiOpenssl

section

open C99 Machine C99.Sem C99.Spec C99.Proof C99.Logic SepLogic SepLogic.PCM

/-- `UI_OpenSSL`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
The postcondition is weak: it says only that the result is canonical and does not hand the
footprint back. -/
def UI_OpenSSL_inferred_spec (_tags : TypeEnv) (_b0 : BlockId) : PCMFnSpec where
  paramTys := OpenSSL.CryptoUi.UiOpenssl.sourceTU_fn_UI_OpenSSL.params.map (·.ty)
  retTy := OpenSSL.CryptoUi.UiOpenssl.sourceTU_fn_UI_OpenSSL.retTy
  pre := fun _ args =>
    ⌜args = []⌝
  post := fun _ _ rv => ⌜PCMRetCanon OpenSSL.CryptoUi.UiOpenssl.sourceTU_fn_UI_OpenSSL.retTy rv⌝

theorem UI_OpenSSL_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat} {b0 : BlockId}
    (hgv0 : (prog.fnStatics "UI_OpenSSL" ++ prog.globalEnv).lookup "ui_openssl" = some (b0, (.typedef "UI_METHOD" (.structTy "ui_method_st")))) :
    PCMBodyValid prog cfg ext n "UI_OpenSSL" OpenSSL.CryptoUi.UiOpenssl.sourceTU_fn_UI_OpenSSL (UI_OpenSSL_inferred_spec prog.tags b0) := by
  pcm_enter
  pcm_run

end

section

open C99 Machine C99.Sem C99.Spec C99.Proof C99.Logic SepLogic SepLogic.PCM

/-- `UI_get_default_method`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
The postcondition says that the result is canonical and hands the footprint back: a cell
that is only read as it was, any other cell without its value. -/
def UI_get_default_method_inferred_spec (tags : TypeEnv) (b0 : BlockId) : PCMFnSpec where
  paramTys := OpenSSL.CryptoUi.UiOpenssl.sourceTU_fn_UI_get_default_method.params.map (·.ty)
  retTy := OpenSSL.CryptoUi.UiOpenssl.sourceTU_fn_UI_get_default_method.retTy
  ghost := Frac × Val
  pre := fun g args =>
    ⌜args = []⌝ ∗
    PointsTo tags b0 0 g.1 (.ptr (.const_ (.typedef "UI_METHOD" (.structTy "ui_method_st")))) g.2
  post := fun g _ rv =>
    ⌜PCMRetCanon OpenSSL.CryptoUi.UiOpenssl.sourceTU_fn_UI_get_default_method.retTy rv⌝ ∗
    PointsTo tags b0 0 g.1 (.ptr (.const_ (.typedef "UI_METHOD" (.structTy "ui_method_st")))) g.2

theorem UI_get_default_method_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat} {b0 : BlockId}
    (hgv0 : (prog.fnStatics "UI_get_default_method" ++ prog.globalEnv).lookup "default_UI_meth" = some (b0, (.ptr (.const_ (.typedef "UI_METHOD" (.structTy "ui_method_st")))))) :
    PCMBodyValid prog cfg ext n "UI_get_default_method" OpenSSL.CryptoUi.UiOpenssl.sourceTU_fn_UI_get_default_method (UI_get_default_method_inferred_spec prog.tags b0) := by
  pcm_enter
  rcases _g with ⟨q, v0⟩
  have ⟨_heq, _hSt⟩ := _hSt.elim_pure_sep_right
  dsimp only at _hSt
  pcm_run

end

section

open C99 Machine C99.Sem C99.Spec C99.Proof C99.Logic SepLogic SepLogic.PCM

/-- `UI_set_default_method`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
The postcondition says that the result is canonical and hands the footprint back: a cell
that is only read as it was, any other cell without its value. -/
def UI_set_default_method_inferred_spec (tags : TypeEnv) (b1 : BlockId) : PCMFnSpec where
  paramTys := OpenSSL.CryptoUi.UiOpenssl.sourceTU_fn_UI_set_default_method.params.map (·.ty)
  retTy := OpenSSL.CryptoUi.UiOpenssl.sourceTU_fn_UI_set_default_method.retTy
  ghost := BlockId × Nat
  pre := fun g args =>
    ⌜args = [.ptr g.1 (Int64.ofInt (g.2 : Int))] ∧ g.2 < ptrDiffLimit⌝ ∗
    PointsToAny tags b1 0 (.ptr (.const_ (.typedef "UI_METHOD" (.structTy "ui_method_st"))))
  post := fun _ _ rv =>
    ⌜PCMRetCanon OpenSSL.CryptoUi.UiOpenssl.sourceTU_fn_UI_set_default_method.retTy rv⌝ ∗
    PointsToAny tags b1 0 (.ptr (.const_ (.typedef "UI_METHOD" (.structTy "ui_method_st"))))

theorem UI_set_default_method_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat} {b1 : BlockId}
    (hgv1 : (prog.fnStatics "UI_set_default_method" ++ prog.globalEnv).lookup "default_UI_meth" = some (b1, (.ptr (.const_ (.typedef "UI_METHOD" (.structTy "ui_method_st")))))) :
    PCMBodyValid prog cfg ext n "UI_set_default_method" OpenSSL.CryptoUi.UiOpenssl.sourceTU_fn_UI_set_default_method (UI_set_default_method_inferred_spec prog.tags b1) := by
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

/-- `recsig`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
The postcondition says that the result is canonical and hands the footprint back: a cell
that is only read as it was, any other cell without its value. -/
def recsig_inferred_spec (tags : TypeEnv) (b1 : BlockId) : PCMFnSpec where
  paramTys := OpenSSL.CryptoUi.UiOpenssl.sourceTU_fn_recsig.params.map (·.ty)
  retTy := OpenSSL.CryptoUi.UiOpenssl.sourceTU_fn_recsig.retTy
  ghost := BitVec 32
  pre := fun g args =>
    ⌜args = [.int .i32 g]⌝ ∗
    PointsToAny tags b1 0 (.typedef "volatile" (.typedef "sig_atomic_t" (.typedef "__sig_atomic_t" (.int .i32))))
  post := fun _ _ rv =>
    ⌜PCMRetCanon OpenSSL.CryptoUi.UiOpenssl.sourceTU_fn_recsig.retTy rv⌝ ∗
    PointsToAny tags b1 0 (.typedef "volatile" (.typedef "sig_atomic_t" (.typedef "__sig_atomic_t" (.int .i32))))

theorem recsig_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat} {b1 : BlockId}
    (hgv1 : (prog.fnStatics "recsig" ++ prog.globalEnv).lookup "intr_signal" = some (b1, (.typedef "volatile" (.typedef "sig_atomic_t" (.typedef "__sig_atomic_t" (.int .i32)))))) :
    PCMBodyValid prog cfg ext n "recsig" OpenSSL.CryptoUi.UiOpenssl.sourceTU_fn_recsig (recsig_inferred_spec prog.tags b1) := by
  pcm_enter
  have ⟨heq, _hSt⟩ := _hSt.elim_pure_sep_right
  injection heq with _ha0 _
  pcm_run

end

end OpenSSL.Proof.Inferred.CryptoUiUiOpenssl
