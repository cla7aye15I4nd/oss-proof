import Krb5.Code.src.util.verto.«verto-k5ev.c»
import SepLogic.PCM.AutoSegment

/-!
# `src/util/verto/verto-k5ev.c`

Scalar-only function, proved in `SepLogic.PCM` with one call of `pcm_big`: the
specification owns no memory, the arguments are arbitrary and the result is canonical.
-/

set_option maxRecDepth 100000
set_option maxHeartbeats 2000000

namespace Krb5.Proof.VertoK5evBackends

open C99 Machine C99.Sem C99.Spec C99.Proof C99.Logic SepLogic SepLogic.PCM
open Krb5.UtilVerto.VertoK5ev

def spec : PCMFnSpec where
  paramTys := sourceTU_fn_k5ev_supported_backends.params.map (·.ty)
  retTy := sourceTU_fn_k5ev_supported_backends.retTy
  ghost := Unit
  pre := fun _ args => ⌜args = []⌝
  post := fun _ _ rv => ⌜PCMRetCanon sourceTU_fn_k5ev_supported_backends.retTy rv⌝

theorem k5ev_supported_backends_body {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat}
    (hP : enumConst? prog.tags "EVBACKEND_POLL" = some 2)
    (hS : enumConst? prog.tags "EVBACKEND_SELECT" = some 1)
    (hGP : (prog.fnStatics "k5ev_supported_backends" ++ prog.globalEnv).lookup "EVBACKEND_POLL" = none)
    (hGS : (prog.fnStatics "k5ev_supported_backends" ++ prog.globalEnv).lookup "EVBACKEND_SELECT" = none) :
    PCMBodyValid prog cfg ext n "k5ev_supported_backends" sourceTU_fn_k5ev_supported_backends spec := by
  pcm_enter
  pcm_big

/-- info: 'Krb5.Proof.VertoK5evBackends.k5ev_supported_backends_body' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms k5ev_supported_backends_body

end Krb5.Proof.VertoK5evBackends
