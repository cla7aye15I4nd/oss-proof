import OpenSSL.Code.crypto.dsa.«dsa_backend.c»
import OpenSSL.Proof.Inferred.CryptoDsaDsaLib
import OpenSSL.Proof.Inferred.CryptoDsaDsaOssl
import SepLogic.PCM.AutoSegment

/-!
# `crypto/dsa/dsa_backend.c`: bodies that call functions

`ossl_dsa_is_foreign`.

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

namespace OpenSSL.Proof.Inferred2.CryptoDsaDsaBackend

section

open C99 Machine C99.Sem C99.Spec C99.Proof C99.Logic SepLogic SepLogic.PCM

/-- `ossl_dsa_is_foreign`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
The body calls `DSA_get_method`, `DSA_OpenSSL`: the theorem assumes that each meets its own inferred
specification (`hcv…`), and the cells that specification asks for are owned here.
The postcondition says that the result is canonical and hands the footprint back: a cell
that is only read as it was, any other cell without its value. -/
def ossl_dsa_is_foreign_inferred_spec (tags : TypeEnv) : PCMFnSpec where
  paramTys := OpenSSL.CryptoDsa.DsaBackend.sourceTU_fn_ossl_dsa_is_foreign.params.map (·.ty)
  retTy := OpenSSL.CryptoDsa.DsaBackend.sourceTU_fn_ossl_dsa_is_foreign.retTy
  ghost := BlockId × Nat × Frac × Val
  pre := fun g args =>
    ⌜args = [.ptr g.1 (Int64.ofInt (g.2.1 : Int))] ∧ g.2.1 + 160 < ptrDiffLimit⌝ ∗
    PointsTo tags g.1 (g.2.1 + 160) g.2.2.1 (.ptr (.const_ (.typedef "DSA_METHOD" (.structTy "dsa_method")))) g.2.2.2
  post := fun g _ rv =>
    ⌜PCMRetCanon OpenSSL.CryptoDsa.DsaBackend.sourceTU_fn_ossl_dsa_is_foreign.retTy rv⌝ ∗
    PointsTo tags g.1 (g.2.1 + 160) g.2.2.1 (.ptr (.const_ (.typedef "DSA_METHOD" (.structTy "dsa_method")))) g.2.2.2

theorem ossl_dsa_is_foreign_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat} {cb1_0 : BlockId}
    (hcl0 : (prog.fnStatics "ossl_dsa_is_foreign" ++ prog.globalEnv).lookup "DSA_get_method" = none)
    (hce0 : enumConst? prog.tags "DSA_get_method" = none)
    (hcp0 : prog.fnProtos "DSA_get_method" = some ((OpenSSL.Proof.Inferred.CryptoDsaDsaLib.DSA_get_method_inferred_spec prog.tags).retTy, (OpenSSL.Proof.Inferred.CryptoDsaDsaLib.DSA_get_method_inferred_spec prog.tags).paramTys, (OpenSSL.Proof.Inferred.CryptoDsaDsaLib.DSA_get_method_inferred_spec prog.tags).variadic))
    (hcv0 : ∀ i, PCMFnValid prog cfg ext i "DSA_get_method" (OpenSSL.Proof.Inferred.CryptoDsaDsaLib.DSA_get_method_inferred_spec prog.tags))
    (hcl1 : (prog.fnStatics "ossl_dsa_is_foreign" ++ prog.globalEnv).lookup "DSA_OpenSSL" = none)
    (hce1 : enumConst? prog.tags "DSA_OpenSSL" = none)
    (hcp1 : prog.fnProtos "DSA_OpenSSL" = some ((OpenSSL.Proof.Inferred.CryptoDsaDsaOssl.DSA_OpenSSL_inferred_spec prog.tags cb1_0).retTy, (OpenSSL.Proof.Inferred.CryptoDsaDsaOssl.DSA_OpenSSL_inferred_spec prog.tags cb1_0).paramTys, (OpenSSL.Proof.Inferred.CryptoDsaDsaOssl.DSA_OpenSSL_inferred_spec prog.tags cb1_0).variadic))
    (hcv1 : ∀ i, PCMFnValid prog cfg ext i "DSA_OpenSSL" (OpenSSL.Proof.Inferred.CryptoDsaDsaOssl.DSA_OpenSSL_inferred_spec prog.tags cb1_0)) :
    PCMBodyValid prog cfg ext n "ossl_dsa_is_foreign" OpenSSL.CryptoDsa.DsaBackend.sourceTU_fn_ossl_dsa_is_foreign (ossl_dsa_is_foreign_inferred_spec prog.tags) := by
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

end OpenSSL.Proof.Inferred2.CryptoDsaDsaBackend
