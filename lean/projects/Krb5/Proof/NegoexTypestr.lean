import Krb5.Code.src.lib.gssapi.spnego.«negoex_util.c»
import SepLogic.PCM.AutoSegment

/-!
# `src/lib/gssapi/spnego/negoex_util.c`: `typestr`

An eight-way `if` / `else if` chain over the enumerators of `enum message_type`, each returning a
string literal. No memory is owned; the argument is an arbitrary value of the enum's type.
-/

set_option maxRecDepth 100000
set_option maxHeartbeats 2000000

namespace Krb5.Proof.NegoexTypestr

open C99 Machine C99.Sem C99.Spec C99.Proof C99.Logic SepLogic SepLogic.PCM
open Krb5.LibGssapiSpnego.NegoexUtil

def spec : PCMFnSpec where
  paramTys := sourceTU_fn_typestr.params.map (·.ty)
  retTy := sourceTU_fn_typestr.retTy
  ghost := BitVec 32
  pre := fun g args => ⌜args = [.int .u32 g]⌝
  post := fun _ _ rv => ⌜PCMRetCanon sourceTU_fn_typestr.retTy rv⌝

theorem typestr_body {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat}
    (hE0 : enumConst? prog.tags "INITIATOR_NEGO" = some 0)
    (hG0 : (prog.fnStatics "typestr" ++ prog.globalEnv).lookup "INITIATOR_NEGO" = none)
    (hE1 : enumConst? prog.tags "ACCEPTOR_NEGO" = some 1)
    (hG1 : (prog.fnStatics "typestr" ++ prog.globalEnv).lookup "ACCEPTOR_NEGO" = none)
    (hE2 : enumConst? prog.tags "INITIATOR_META_DATA" = some 2)
    (hG2 : (prog.fnStatics "typestr" ++ prog.globalEnv).lookup "INITIATOR_META_DATA" = none)
    (hE3 : enumConst? prog.tags "ACCEPTOR_META_DATA" = some 3)
    (hG3 : (prog.fnStatics "typestr" ++ prog.globalEnv).lookup "ACCEPTOR_META_DATA" = none)
    (hE4 : enumConst? prog.tags "CHALLENGE" = some 4)
    (hG4 : (prog.fnStatics "typestr" ++ prog.globalEnv).lookup "CHALLENGE" = none)
    (hE5 : enumConst? prog.tags "AP_REQUEST" = some 5)
    (hG5 : (prog.fnStatics "typestr" ++ prog.globalEnv).lookup "AP_REQUEST" = none)
    (hE6 : enumConst? prog.tags "VERIFY" = some 6)
    (hG6 : (prog.fnStatics "typestr" ++ prog.globalEnv).lookup "VERIFY" = none)
    (hE7 : enumConst? prog.tags "ALERT" = some 7)
    (hG7 : (prog.fnStatics "typestr" ++ prog.globalEnv).lookup "ALERT" = none)
    : PCMBodyValid prog cfg ext n "typestr" sourceTU_fn_typestr spec := by
  pcm_enter
  pcm_big

/-- info: 'Krb5.Proof.NegoexTypestr.typestr_body' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms typestr_body

end Krb5.Proof.NegoexTypestr
