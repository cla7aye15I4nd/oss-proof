import Krb5.Code.src.lib.krb5.ccache.«cc_kcm.c»
import SepLogic.PCM.AutoSegment

/-!
# `src/lib/krb5/ccache/cc_kcm.c`: `map_tcflags`

`map_tcflags` maps nine MIT retrieve-flag bits to Heimdal bits: nine consecutive
`if (mitflags & N) heimflags |= (1U << k);` over scalars, 512 paths. It takes no pointer, so the
specification owns nothing: the argument is an arbitrary `krb5_flags` and the result is canonical.
The proof is one call of `pcm_big`.
-/

set_option maxRecDepth 100000
set_option maxHeartbeats 2000000

namespace Krb5.Proof.CcKcmFlags

open C99 Machine C99.Sem C99.Spec C99.Proof C99.Logic SepLogic SepLogic.PCM
open Krb5.LibKrb5Ccache.CcKcm

/-- `map_tcflags(mitflags)` for any `mitflags`: no memory, canonical result. -/
def mapTcflagsSpec : PCMFnSpec where
  paramTys := sourceTU_fn_map_tcflags.params.map (·.ty)
  retTy := sourceTU_fn_map_tcflags.retTy
  ghost := BitVec 32
  pre := fun g args => ⌜args = [.int .i32 g]⌝
  post := fun _ _ rv => ⌜PCMRetCanon sourceTU_fn_map_tcflags.retTy rv⌝

theorem map_tcflags_body {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat} :
    PCMBodyValid prog cfg ext n "map_tcflags" sourceTU_fn_map_tcflags mapTcflagsSpec := by
  pcm_enter
  pcm_big

/-- info: 'Krb5.Proof.CcKcmFlags.map_tcflags_body' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms map_tcflags_body

end Krb5.Proof.CcKcmFlags
