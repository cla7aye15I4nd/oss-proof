import OpenSSL.Code.crypto.conf.«conf_sap.c»
import SepLogic.PCM.AutoSegment

/-!
# `crypto/conf/conf_sap.c`: bodies proved under an inferred footprint

`ossl_no_config_int`.

Each specification and proof below is the output of `pcm_infer_fn` (`SepLogic.PCM.AutoInfer`)
on the function, as printed. The specification owns the cells the body touches and assumes
every pointer it dereferences valid and the cells disjoint, as its docstring says; the struct
layouts it uses are hypotheses. The proof is `pcm_run`.

These theorems are statements about the bodies in the PCM logic and are not conjuncts of the
project's safety goal (`OpenSSL/Safety.lean`).
-/

set_option maxRecDepth 100000
set_option maxHeartbeats 2000000

namespace OpenSSL.Proof.Inferred.CryptoConfConfSap

section

open C99 Machine C99.Sem C99.Spec C99.Proof C99.Logic SepLogic SepLogic.PCM

/-- `ossl_no_config_int`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
The postcondition says that the result is canonical and hands the footprint back: a cell
that is only read as it was, any other cell without its value. -/
def ossl_no_config_int_inferred_spec (tags : TypeEnv) (b0 : BlockId) : PCMFnSpec where
  paramTys := OpenSSL.CryptoConf.ConfSap.sourceTU_fn_ossl_no_config_int.params.map (·.ty)
  retTy := OpenSSL.CryptoConf.ConfSap.sourceTU_fn_ossl_no_config_int.retTy
  pre := fun _ args =>
    ⌜args = []⌝ ∗
    PointsToAny tags b0 0 (.int .i32)
  post := fun _ _ rv =>
    ⌜PCMRetCanon OpenSSL.CryptoConf.ConfSap.sourceTU_fn_ossl_no_config_int.retTy rv⌝ ∗
    PointsToAny tags b0 0 (.int .i32)

theorem ossl_no_config_int_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat} {b0 : BlockId}
    (hgv0 : (prog.fnStatics "ossl_no_config_int" ++ prog.globalEnv).lookup "openssl_configured" = some (b0, (.int .i32))) :
    PCMBodyValid prog cfg ext n "ossl_no_config_int" OpenSSL.CryptoConf.ConfSap.sourceTU_fn_ossl_no_config_int (ossl_no_config_int_inferred_spec prog.tags b0) := by
  pcm_enter
  have ⟨_heq, _hSt⟩ := _hSt.elim_pure_sep_right
  pcm_run

end

end OpenSSL.Proof.Inferred.CryptoConfConfSap
