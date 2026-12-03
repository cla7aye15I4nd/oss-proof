import OpenSSL.Code.ssl.«tls13_enc.c»
import OpenSSL.Proof.Inferred.SslT1Enc
import SepLogic.PCM.AutoSegment

/-!
# `ssl/tls13_enc.c`: bodies that call functions

`tls13_alert_code`.

Each specification and proof below is the output of `pcm_infer_fn` (`SepLogic.PCM.AutoInfer`)
on the function, as printed. Of a callee whose specification was inferred before
(`OpenSSL/Proof/Inferred/`) the theorem assumes that it meets that specification (`hcv…`), and
the body's precondition owns the cells that specification asks for. A callee without one is
handed a precondition (`PCMFnSpec.handed`): the theorem holds for every precondition `P…` of
it, assumes that the callee is safe under `P…` and returns a canonical result, and the body's
precondition owns `P…` at the arguments of each call, next to the cells the body touches
itself. In both cases the program is assumed to declare the callee with the type the theorem
names (`hcp…`). The proof is `pcm_run`.

These theorems are statements about the bodies in the PCM logic and are not conjuncts of the
project's safety goal (`OpenSSL/Safety.lean`).
-/

set_option maxRecDepth 100000
set_option maxHeartbeats 2000000

namespace OpenSSL.Proof.Inferred2.SslTls13Enc

section

open C99 Machine C99.Sem C99.Spec C99.Proof C99.Logic SepLogic SepLogic.PCM

/-- `tls13_alert_code`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
The body calls `tls1_alert_code`: the theorem assumes that it meets its inferred
specification (`hcv…`), and the cells that specification asks for are owned here.
The postcondition is weak: it says only that the result is canonical and does not hand the
footprint back. -/
def tls13_alert_code_inferred_spec (_tags : TypeEnv) : PCMFnSpec where
  paramTys := OpenSSL.Ssl.Tls13Enc.sourceTU_fn_tls13_alert_code.params.map (·.ty)
  retTy := OpenSSL.Ssl.Tls13Enc.sourceTU_fn_tls13_alert_code.retTy
  ghost := BitVec 32
  pre := fun g args =>
    ⌜args = [.int .i32 g]⌝
  post := fun _ _ rv => ⌜PCMRetCanon OpenSSL.Ssl.Tls13Enc.sourceTU_fn_tls13_alert_code.retTy rv⌝

theorem tls13_alert_code_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat}
    (hcl0 : (prog.fnStatics "tls13_alert_code" ++ prog.globalEnv).lookup "tls1_alert_code" = none)
    (hce0 : enumConst? prog.tags "tls1_alert_code" = none)
    (hcp0 : prog.fnProtos "tls1_alert_code" = some ((OpenSSL.Proof.Inferred.SslT1Enc.tls1_alert_code_inferred_spec prog.tags).retTy, (OpenSSL.Proof.Inferred.SslT1Enc.tls1_alert_code_inferred_spec prog.tags).paramTys, (OpenSSL.Proof.Inferred.SslT1Enc.tls1_alert_code_inferred_spec prog.tags).variadic))
    (hcv0 : ∀ i, PCMFnValid prog cfg ext i "tls1_alert_code" (OpenSSL.Proof.Inferred.SslT1Enc.tls1_alert_code_inferred_spec prog.tags)) :
    PCMBodyValid prog cfg ext n "tls13_alert_code" OpenSSL.Ssl.Tls13Enc.sourceTU_fn_tls13_alert_code (tls13_alert_code_inferred_spec prog.tags) := by
  have _hcv0 := hcv0 n
  pcm_enter
  pcm_run

end

end OpenSSL.Proof.Inferred2.SslTls13Enc
