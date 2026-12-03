import OpenSSL.Code.ssl.«ssl_rsa.c»
import OpenSSL.Proof.Inferred.SslSslRsa
import SepLogic.PCM.AutoSegment

/-!
# `ssl/ssl_rsa.c`: bodies that call functions

`extension_append_length`.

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

namespace OpenSSL.Proof.Inferred2.SslSslRsa

section

open C99 Machine C99.Sem C99.Spec C99.Proof C99.Logic SepLogic SepLogic.PCM

/-- `extension_append_length`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
The body calls `extension_contextoff`: the theorem assumes that it meets its inferred
specification (`hcv…`), and the cells that specification asks for are owned here.
The postcondition is weak: it says only that the result is canonical and does not hand the
footprint back. -/
def extension_append_length_inferred_spec (_tags : TypeEnv) : PCMFnSpec where
  paramTys := OpenSSL.Ssl.SslRsa.sourceTU_fn_extension_append_length.params.map (·.ty)
  retTy := OpenSSL.Ssl.SslRsa.sourceTU_fn_extension_append_length.retTy
  ghost := BitVec 32 × BitVec 64
  pre := fun g args =>
    ⌜args = [.int .u32 g.1, .int .u64 g.2]⌝
  post := fun _ _ rv => ⌜PCMRetCanon OpenSSL.Ssl.SslRsa.sourceTU_fn_extension_append_length.retTy rv⌝

theorem extension_append_length_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat}
    (hcl0 : (prog.fnStatics "extension_append_length" ++ prog.globalEnv).lookup "extension_contextoff" = none)
    (hce0 : enumConst? prog.tags "extension_contextoff" = none)
    (hcp0 : prog.fnProtos "extension_contextoff" = some ((OpenSSL.Proof.Inferred.SslSslRsa.extension_contextoff_inferred_spec prog.tags).retTy, (OpenSSL.Proof.Inferred.SslSslRsa.extension_contextoff_inferred_spec prog.tags).paramTys, (OpenSSL.Proof.Inferred.SslSslRsa.extension_contextoff_inferred_spec prog.tags).variadic))
    (hcv0 : ∀ i, PCMFnValid prog cfg ext i "extension_contextoff" (OpenSSL.Proof.Inferred.SslSslRsa.extension_contextoff_inferred_spec prog.tags)) :
    PCMBodyValid prog cfg ext n "extension_append_length" OpenSSL.Ssl.SslRsa.sourceTU_fn_extension_append_length (extension_append_length_inferred_spec prog.tags) := by
  have _hcv0 := hcv0 n
  pcm_enter
  pcm_run

end

end OpenSSL.Proof.Inferred2.SslSslRsa
