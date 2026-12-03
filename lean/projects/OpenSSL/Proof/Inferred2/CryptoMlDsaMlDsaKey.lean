import OpenSSL.Code.crypto.ml_dsa.«ml_dsa_key.c»
import OpenSSL.Proof.Inferred.CryptoMlDsaMlDsaKey
import SepLogic.PCM.AutoSegment

/-!
# `crypto/ml_dsa/ml_dsa_key.c`: bodies that call functions

`ossl_ml_dsa_key_has`.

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

namespace OpenSSL.Proof.Inferred2.CryptoMlDsaMlDsaKey

section

open C99 Machine C99.Sem C99.Spec C99.Proof C99.Logic SepLogic SepLogic.PCM

/-- `ossl_ml_dsa_key_has`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
The body calls `ossl_ml_dsa_key_get_pub`, `ossl_ml_dsa_key_get_priv`: the theorem assumes that each meets its own inferred
specification (`hcv…`), and the cells that specification asks for are owned here.
The postcondition says that the result is canonical and hands the footprint back: a cell
that is only read as it was, any other cell without its value. -/
def ossl_ml_dsa_key_has_inferred_spec (tags : TypeEnv) : PCMFnSpec where
  paramTys := OpenSSL.CryptoMlDsa.MlDsaKey.sourceTU_fn_ossl_ml_dsa_key_has.params.map (·.ty)
  retTy := OpenSSL.CryptoMlDsa.MlDsaKey.sourceTU_fn_ossl_ml_dsa_key_has.retTy
  ghost := BlockId × Nat × BitVec 32 × Frac × Val × Val
  pre := fun g args =>
    ⌜args = [.ptr g.1 (Int64.ofInt (g.2.1 : Int)), .int .i32 g.2.2.1] ∧ g.2.1 + 168 < ptrDiffLimit⌝ ∗
    PointsTo tags g.1 (g.2.1 + 160) g.2.2.2.1 (.ptr (.typedef "uint8_t" (.typedef "__uint8_t" (.int .u8)))) g.2.2.2.2.1 ∗
    PointsTo tags g.1 (g.2.1 + 168) g.2.2.2.1 (.ptr (.typedef "uint8_t" (.typedef "__uint8_t" (.int .u8)))) g.2.2.2.2.2
  post := fun g _ rv =>
    ⌜PCMRetCanon OpenSSL.CryptoMlDsa.MlDsaKey.sourceTU_fn_ossl_ml_dsa_key_has.retTy rv⌝ ∗
    PointsTo tags g.1 (g.2.1 + 160) g.2.2.2.1 (.ptr (.typedef "uint8_t" (.typedef "__uint8_t" (.int .u8)))) g.2.2.2.2.1 ∗
    PointsTo tags g.1 (g.2.1 + 168) g.2.2.2.1 (.ptr (.typedef "uint8_t" (.typedef "__uint8_t" (.int .u8)))) g.2.2.2.2.2

theorem ossl_ml_dsa_key_has_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat}
    (hcl0 : (prog.fnStatics "ossl_ml_dsa_key_has" ++ prog.globalEnv).lookup "ossl_ml_dsa_key_get_pub" = none)
    (hce0 : enumConst? prog.tags "ossl_ml_dsa_key_get_pub" = none)
    (hcp0 : prog.fnProtos "ossl_ml_dsa_key_get_pub" = some ((OpenSSL.Proof.Inferred.CryptoMlDsaMlDsaKey.ossl_ml_dsa_key_get_pub_inferred_spec prog.tags).retTy, (OpenSSL.Proof.Inferred.CryptoMlDsaMlDsaKey.ossl_ml_dsa_key_get_pub_inferred_spec prog.tags).paramTys, (OpenSSL.Proof.Inferred.CryptoMlDsaMlDsaKey.ossl_ml_dsa_key_get_pub_inferred_spec prog.tags).variadic))
    (hcv0 : ∀ i, PCMFnValid prog cfg ext i "ossl_ml_dsa_key_get_pub" (OpenSSL.Proof.Inferred.CryptoMlDsaMlDsaKey.ossl_ml_dsa_key_get_pub_inferred_spec prog.tags))
    (hcl1 : (prog.fnStatics "ossl_ml_dsa_key_has" ++ prog.globalEnv).lookup "ossl_ml_dsa_key_get_priv" = none)
    (hce1 : enumConst? prog.tags "ossl_ml_dsa_key_get_priv" = none)
    (hcp1 : prog.fnProtos "ossl_ml_dsa_key_get_priv" = some ((OpenSSL.Proof.Inferred.CryptoMlDsaMlDsaKey.ossl_ml_dsa_key_get_priv_inferred_spec prog.tags).retTy, (OpenSSL.Proof.Inferred.CryptoMlDsaMlDsaKey.ossl_ml_dsa_key_get_priv_inferred_spec prog.tags).paramTys, (OpenSSL.Proof.Inferred.CryptoMlDsaMlDsaKey.ossl_ml_dsa_key_get_priv_inferred_spec prog.tags).variadic))
    (hcv1 : ∀ i, PCMFnValid prog cfg ext i "ossl_ml_dsa_key_get_priv" (OpenSSL.Proof.Inferred.CryptoMlDsaMlDsaKey.ossl_ml_dsa_key_get_priv_inferred_spec prog.tags)) :
    PCMBodyValid prog cfg ext n "ossl_ml_dsa_key_has" OpenSSL.CryptoMlDsa.MlDsaKey.sourceTU_fn_ossl_ml_dsa_key_has (ossl_ml_dsa_key_has_inferred_spec prog.tags) := by
  have _hcv0 := hcv0 n
  have _hcv1 := hcv1 n
  pcm_enter
  rcases _g with ⟨b0, o0, _x1, q, v0, v1⟩
  have ⟨⟨heq, _hlim0⟩, _hSt⟩ := _hSt.elim_pure_sep_right
  dsimp only at heq _hSt _hlim0
  injection heq with _ha0 heq
  injection heq with _ha1 _
  subst _ha0
  pcm_run

end

end OpenSSL.Proof.Inferred2.CryptoMlDsaMlDsaKey
