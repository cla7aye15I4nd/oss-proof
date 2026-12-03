import Libssh2.Code.src.«crypt.c»
import SepLogic.PCM.AutoSegment

/-!
# `src/crypt.c`: bodies proved under an inferred footprint

`ssh2_crypt_methods`.

Each specification and proof below is the output of `pcm_infer_fn` (`SepLogic.PCM.AutoInfer`)
on the function, as printed. The specification owns the cells the body touches and assumes
every pointer it dereferences valid and the cells disjoint, as its docstring says; the struct
layouts it uses are hypotheses. The proof is `pcm_run`.

These theorems are statements about the bodies in the PCM logic and are not conjuncts of the
project's safety goal (`Libssh2/Safety.lean`).
-/

set_option maxRecDepth 100000
set_option maxHeartbeats 2000000

namespace Libssh2.Proof.Inferred.Crypt

section

open C99 Machine C99.Sem C99.Spec C99.Proof C99.Logic SepLogic SepLogic.PCM

/-- `ssh2_crypt_methods`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
The postcondition is weak: it says only that the result is canonical and does not hand the
footprint back. -/
def ssh2_crypt_methods_inferred_spec (_tags : TypeEnv) (_b0 : BlockId) : PCMFnSpec where
  paramTys := Libssh2.Crypt.sourceTU_fn_ssh2_crypt_methods.params.map (·.ty)
  retTy := Libssh2.Crypt.sourceTU_fn_ssh2_crypt_methods.retTy
  pre := fun _ args =>
    ⌜args = []⌝
  post := fun _ _ rv => ⌜PCMRetCanon Libssh2.Crypt.sourceTU_fn_ssh2_crypt_methods.retTy rv⌝

theorem ssh2_crypt_methods_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat} {b0 : BlockId}
    (hgv0 : (prog.fnStatics "ssh2_crypt_methods" ++ prog.globalEnv).lookup "crypt_methods" = some (b0, (.array (.ptr (.const_ (.structTy "crypt_method"))) (some 11)))) :
    PCMBodyValid prog cfg ext n "ssh2_crypt_methods" Libssh2.Crypt.sourceTU_fn_ssh2_crypt_methods (ssh2_crypt_methods_inferred_spec prog.tags b0) := by
  pcm_enter
  pcm_run

end

end Libssh2.Proof.Inferred.Crypt
