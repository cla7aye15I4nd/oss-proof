import OpenSSL.Code.crypto.ec.«ec2_smpl.c»
import SepLogic.PCM.AutoSegment

/-!
# `crypto/ec/ec2_smpl.c`: bodies proved under an inferred footprint

`EC_GF2m_simple_method`.

Each specification and proof below is the output of `pcm_infer_fn` (`SepLogic.PCM.AutoInfer`)
on the function, as printed. The specification owns the cells the body touches and assumes
every pointer it dereferences valid and the cells disjoint, as its docstring says; the struct
layouts it uses are hypotheses. The proof is `pcm_run`.

These theorems are statements about the bodies in the PCM logic and are not conjuncts of the
project's safety goal (`OpenSSL/Safety.lean`).
-/

set_option maxRecDepth 100000
set_option maxHeartbeats 2000000

namespace OpenSSL.Proof.Inferred.CryptoEcEc2Smpl

section

open C99 Machine C99.Sem C99.Spec C99.Proof C99.Logic SepLogic SepLogic.PCM

/-- `EC_GF2m_simple_method`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
The postcondition is weak: it says only that the result is canonical and does not hand the
footprint back. -/
def EC_GF2m_simple_method_inferred_spec (_tags : TypeEnv) (_b0 : BlockId) : PCMFnSpec where
  paramTys := OpenSSL.CryptoEc.Ec2Smpl.sourceTU_fn_EC_GF2m_simple_method.params.map (·.ty)
  retTy := OpenSSL.CryptoEc.Ec2Smpl.sourceTU_fn_EC_GF2m_simple_method.retTy
  pre := fun _ args =>
    ⌜args = []⌝
  post := fun _ _ rv => ⌜PCMRetCanon OpenSSL.CryptoEc.Ec2Smpl.sourceTU_fn_EC_GF2m_simple_method.retTy rv⌝

theorem EC_GF2m_simple_method_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat} {b0 : BlockId}
    (hgv0 : (prog.fnStatics "EC_GF2m_simple_method" ++ prog.globalEnv).lookup "ret" = some (b0, (.const_ (.typedef "EC_METHOD" (.structTy "ec_method_st"))))) :
    PCMBodyValid prog cfg ext n "EC_GF2m_simple_method" OpenSSL.CryptoEc.Ec2Smpl.sourceTU_fn_EC_GF2m_simple_method (EC_GF2m_simple_method_inferred_spec prog.tags b0) := by
  pcm_enter
  pcm_run

end

end OpenSSL.Proof.Inferred.CryptoEcEc2Smpl
