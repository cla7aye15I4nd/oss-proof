import OpenSSL.Code.crypto.ui.«ui_null.c»
import SepLogic.PCM.AutoSegment

/-!
# `crypto/ui/ui_null.c`: bodies proved under an inferred footprint

`UI_null`.

Each specification and proof below is the output of `pcm_infer_fn` (`SepLogic.PCM.AutoInfer`)
on the function, as printed. The specification owns the cells the body touches and assumes
every pointer it dereferences valid and the cells disjoint, as its docstring says; the struct
layouts it uses are hypotheses. The proof is `pcm_run`.

These theorems are statements about the bodies in the PCM logic and are not conjuncts of the
project's safety goal (`OpenSSL/Safety.lean`).
-/

set_option maxRecDepth 100000
set_option maxHeartbeats 2000000

namespace OpenSSL.Proof.Inferred.CryptoUiUiNull

section

open C99 Machine C99.Sem C99.Spec C99.Proof C99.Logic SepLogic SepLogic.PCM

/-- `UI_null`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
The postcondition is weak: it says only that the result is canonical and does not hand the
footprint back. -/
def UI_null_inferred_spec (_tags : TypeEnv) (_b0 : BlockId) : PCMFnSpec where
  paramTys := OpenSSL.CryptoUi.UiNull.sourceTU_fn_UI_null.params.map (·.ty)
  retTy := OpenSSL.CryptoUi.UiNull.sourceTU_fn_UI_null.retTy
  pre := fun _ args =>
    ⌜args = []⌝
  post := fun _ _ rv => ⌜PCMRetCanon OpenSSL.CryptoUi.UiNull.sourceTU_fn_UI_null.retTy rv⌝

theorem UI_null_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat} {b0 : BlockId}
    (hgv0 : (prog.fnStatics "UI_null" ++ prog.globalEnv).lookup "ui_null" = some (b0, (.const_ (.typedef "UI_METHOD" (.structTy "ui_method_st"))))) :
    PCMBodyValid prog cfg ext n "UI_null" OpenSSL.CryptoUi.UiNull.sourceTU_fn_UI_null (UI_null_inferred_spec prog.tags b0) := by
  pcm_enter
  pcm_run

end

end OpenSSL.Proof.Inferred.CryptoUiUiNull
