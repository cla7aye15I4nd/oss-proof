import OpenSSL.Code.crypto.x509.«pcy_tree.c»
import SepLogic.PCM.AutoSegment

/-!
# `crypto/x509/pcy_tree.c`: bodies proved under an inferred footprint

`ossl_check_X509_POLICY_NODE_freefunc_type`.

Each specification and proof below is the output of `pcm_infer_fn` (`SepLogic.PCM.AutoInfer`)
on the function, as printed. The specification owns the cells the body touches and assumes
every pointer it dereferences valid and the cells disjoint, as its docstring says; the struct
layouts it uses are hypotheses. The proof is `pcm_run`.

These theorems are statements about the bodies in the PCM logic and are not conjuncts of the
project's safety goal (`OpenSSL/Safety.lean`).
-/

set_option maxRecDepth 100000
set_option maxHeartbeats 2000000

namespace OpenSSL.Proof.Inferred.CryptoX509PcyTree

section

open C99 Machine C99.Sem C99.Spec C99.Proof C99.Logic SepLogic SepLogic.PCM

/-- `ossl_check_X509_POLICY_NODE_freefunc_type`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
The postcondition is weak: it says only that the result is canonical and does not hand the
footprint back. -/
def ossl_check_X509_POLICY_NODE_freefunc_type_inferred_spec (_tags : TypeEnv) : PCMFnSpec where
  paramTys := OpenSSL.CryptoX509.PcyTree.sourceTU_fn_ossl_check_X509_POLICY_NODE_freefunc_type.params.map (·.ty)
  retTy := OpenSSL.CryptoX509.PcyTree.sourceTU_fn_ossl_check_X509_POLICY_NODE_freefunc_type.retTy
  ghost := Val
  pre := fun g args =>
    ⌜args = [g]⌝
  post := fun _ _ rv => ⌜PCMRetCanon OpenSSL.CryptoX509.PcyTree.sourceTU_fn_ossl_check_X509_POLICY_NODE_freefunc_type.retTy rv⌝

theorem ossl_check_X509_POLICY_NODE_freefunc_type_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat} :
    PCMBodyValid prog cfg ext n "ossl_check_X509_POLICY_NODE_freefunc_type" OpenSSL.CryptoX509.PcyTree.sourceTU_fn_ossl_check_X509_POLICY_NODE_freefunc_type (ossl_check_X509_POLICY_NODE_freefunc_type_inferred_spec prog.tags) := by
  pcm_enter
  pcm_run

end

end OpenSSL.Proof.Inferred.CryptoX509PcyTree
