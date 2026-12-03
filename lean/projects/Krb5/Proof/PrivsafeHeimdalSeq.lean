import Krb5.Code.src.lib.krb5.krb.«privsafe.c»
import SepLogic.PCM.AutoSegment

/-!
# `src/lib/krb5/krb/privsafe.c`

Scalar-only function, proved in `SepLogic.PCM` with one call of `pcm_big`: the
specification owns no memory, the arguments are arbitrary and the result is canonical.
-/

set_option maxRecDepth 100000
set_option maxHeartbeats 2000000

namespace Krb5.Proof.PrivsafeHeimdalSeq

open C99 Machine C99.Sem C99.Spec C99.Proof C99.Logic SepLogic SepLogic.PCM
open Krb5.LibKrb5Krb.Privsafe

def spec : PCMFnSpec where
  paramTys := sourceTU_fn_chk_heimdal_seqnum.params.map (·.ty)
  retTy := sourceTU_fn_chk_heimdal_seqnum.retTy
  ghost := (BitVec 32 × BitVec 32)
  pre := fun g args => ⌜args = [.int .u32 g.1, .int .u32 g.2]⌝
  post := fun _ _ rv => ⌜PCMRetCanon sourceTU_fn_chk_heimdal_seqnum.retTy rv⌝

theorem chk_heimdal_seqnum_body {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat} :
    PCMBodyValid prog cfg ext n "chk_heimdal_seqnum" sourceTU_fn_chk_heimdal_seqnum spec := by
  pcm_enter
  pcm_big

/-- info: 'Krb5.Proof.PrivsafeHeimdalSeq.chk_heimdal_seqnum_body' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms chk_heimdal_seqnum_body

end Krb5.Proof.PrivsafeHeimdalSeq
