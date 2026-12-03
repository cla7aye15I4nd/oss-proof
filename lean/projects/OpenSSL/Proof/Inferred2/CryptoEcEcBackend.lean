import OpenSSL.Code.crypto.ec.«ec_backend.c»
import OpenSSL.Proof.Inferred.CryptoEcEcKmeth
import SepLogic.PCM.AutoSegment

/-!
# `crypto/ec/ec_backend.c`: bodies that call functions

`ossl_ec_key_is_foreign`.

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

namespace OpenSSL.Proof.Inferred2.CryptoEcEcBackend

section

open C99 Machine C99.Sem C99.Spec C99.Proof C99.Logic SepLogic SepLogic.PCM

/-- `ossl_ec_key_is_foreign`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
The body calls `EC_KEY_get_method`, `EC_KEY_OpenSSL`: the theorem assumes that each meets its own inferred
specification (`hcv…`), and the cells that specification asks for are owned here.
The postcondition says that the result is canonical and hands the footprint back: a cell
that is only read as it was, any other cell without its value. -/
def ossl_ec_key_is_foreign_inferred_spec (tags : TypeEnv) : PCMFnSpec where
  paramTys := OpenSSL.CryptoEc.EcBackend.sourceTU_fn_ossl_ec_key_is_foreign.params.map (·.ty)
  retTy := OpenSSL.CryptoEc.EcBackend.sourceTU_fn_ossl_ec_key_is_foreign.retTy
  ghost := BlockId × Nat × Frac × Val
  pre := fun g args =>
    ⌜args = [.ptr g.1 (Int64.ofInt (g.2.1 : Int))] ∧ g.2.1 < ptrDiffLimit⌝ ∗
    PointsTo tags g.1 (g.2.1 + 0) g.2.2.1 (.ptr (.const_ (.typedef "EC_KEY_METHOD" (.structTy "ec_key_method_st")))) g.2.2.2
  post := fun g _ rv =>
    ⌜PCMRetCanon OpenSSL.CryptoEc.EcBackend.sourceTU_fn_ossl_ec_key_is_foreign.retTy rv⌝ ∗
    PointsTo tags g.1 (g.2.1 + 0) g.2.2.1 (.ptr (.const_ (.typedef "EC_KEY_METHOD" (.structTy "ec_key_method_st")))) g.2.2.2

theorem ossl_ec_key_is_foreign_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat} {cb1_0 : BlockId}
    (hcl0 : (prog.fnStatics "ossl_ec_key_is_foreign" ++ prog.globalEnv).lookup "EC_KEY_get_method" = none)
    (hce0 : enumConst? prog.tags "EC_KEY_get_method" = none)
    (hcp0 : prog.fnProtos "EC_KEY_get_method" = some ((OpenSSL.Proof.Inferred.CryptoEcEcKmeth.EC_KEY_get_method_inferred_spec prog.tags).retTy, (OpenSSL.Proof.Inferred.CryptoEcEcKmeth.EC_KEY_get_method_inferred_spec prog.tags).paramTys, (OpenSSL.Proof.Inferred.CryptoEcEcKmeth.EC_KEY_get_method_inferred_spec prog.tags).variadic))
    (hcv0 : ∀ i, PCMFnValid prog cfg ext i "EC_KEY_get_method" (OpenSSL.Proof.Inferred.CryptoEcEcKmeth.EC_KEY_get_method_inferred_spec prog.tags))
    (hcl1 : (prog.fnStatics "ossl_ec_key_is_foreign" ++ prog.globalEnv).lookup "EC_KEY_OpenSSL" = none)
    (hce1 : enumConst? prog.tags "EC_KEY_OpenSSL" = none)
    (hcp1 : prog.fnProtos "EC_KEY_OpenSSL" = some ((OpenSSL.Proof.Inferred.CryptoEcEcKmeth.EC_KEY_OpenSSL_inferred_spec prog.tags cb1_0).retTy, (OpenSSL.Proof.Inferred.CryptoEcEcKmeth.EC_KEY_OpenSSL_inferred_spec prog.tags cb1_0).paramTys, (OpenSSL.Proof.Inferred.CryptoEcEcKmeth.EC_KEY_OpenSSL_inferred_spec prog.tags cb1_0).variadic))
    (hcv1 : ∀ i, PCMFnValid prog cfg ext i "EC_KEY_OpenSSL" (OpenSSL.Proof.Inferred.CryptoEcEcKmeth.EC_KEY_OpenSSL_inferred_spec prog.tags cb1_0)) :
    PCMBodyValid prog cfg ext n "ossl_ec_key_is_foreign" OpenSSL.CryptoEc.EcBackend.sourceTU_fn_ossl_ec_key_is_foreign (ossl_ec_key_is_foreign_inferred_spec prog.tags) := by
  have _hcv0 := hcv0 n
  have _hcv1 := hcv1 n
  pcm_enter
  rcases _g with ⟨b0, o0, q, v0⟩
  have ⟨⟨heq, _hlim0⟩, _hSt⟩ := _hSt.elim_pure_sep_right
  dsimp only at heq _hSt _hlim0
  injection heq with _ha0 _
  subst _ha0
  pcm_run

end

end OpenSSL.Proof.Inferred2.CryptoEcEcBackend
