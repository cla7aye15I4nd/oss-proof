import OpenSSL.Code.providers.implementations.keymgmt.«ec_kmgmt.c»
import OpenSSL.Proof.Inferred.CryptoEcEcKey
import OpenSSL.Proof.Inferred.ProvidersProvRunning
import SepLogic.PCM.AutoSegment

/-!
# `providers/implementations/keymgmt/ec_kmgmt.c`: bodies that call functions

`ec_has`.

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

namespace OpenSSL.Proof.Inferred2.ProvidersImplementationsKeymgmtEcKmgmt

section

open C99 Machine C99.Sem C99.Spec C99.Proof C99.Logic SepLogic SepLogic.PCM

/-- `ec_has`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
The body calls `ossl_prov_is_running`, `EC_KEY_get0_public_key`, `EC_KEY_get0_group`, `EC_KEY_get0_private_key`: the theorem assumes that each meets its own inferred
specification (`hcv…`), and the cells that specification asks for are owned here.
The postcondition says that the result is canonical and hands the footprint back: a cell
that is only read as it was, any other cell without its value. -/
def ec_has_inferred_spec (tags : TypeEnv) : PCMFnSpec where
  paramTys := OpenSSL.ProvidersImplementationsKeymgmt.EcKmgmt.sourceTU_fn_ec_has.params.map (·.ty)
  retTy := OpenSSL.ProvidersImplementationsKeymgmt.EcKmgmt.sourceTU_fn_ec_has.retTy
  ghost := BlockId × Nat × BitVec 32 × Frac × Val × Val × Val
  pre := fun g args =>
    ⌜args = [.ptr g.1 (Int64.ofInt (g.2.1 : Int)), .int .i32 g.2.2.1] ∧ g.2.1 + 32 < ptrDiffLimit⌝ ∗
    PointsTo tags g.1 (g.2.1 + 16) g.2.2.2.1 (.ptr (.typedef "EC_GROUP" (.structTy "ec_group_st"))) g.2.2.2.2.1 ∗
    PointsTo tags g.1 (g.2.1 + 24) g.2.2.2.1 (.ptr (.typedef "EC_POINT" (.structTy "ec_point_st"))) g.2.2.2.2.2.1 ∗
    PointsTo tags g.1 (g.2.1 + 32) g.2.2.2.1 (.ptr (.typedef "BIGNUM" (.structTy "bignum_st"))) g.2.2.2.2.2.2
  post := fun g _ rv =>
    ⌜PCMRetCanon OpenSSL.ProvidersImplementationsKeymgmt.EcKmgmt.sourceTU_fn_ec_has.retTy rv⌝ ∗
    PointsTo tags g.1 (g.2.1 + 16) g.2.2.2.1 (.ptr (.typedef "EC_GROUP" (.structTy "ec_group_st"))) g.2.2.2.2.1 ∗
    PointsTo tags g.1 (g.2.1 + 24) g.2.2.2.1 (.ptr (.typedef "EC_POINT" (.structTy "ec_point_st"))) g.2.2.2.2.2.1 ∗
    PointsTo tags g.1 (g.2.1 + 32) g.2.2.2.1 (.ptr (.typedef "BIGNUM" (.structTy "bignum_st"))) g.2.2.2.2.2.2

theorem ec_has_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat}
    (hcl0 : (prog.fnStatics "ec_has" ++ prog.globalEnv).lookup "ossl_prov_is_running" = none)
    (hce0 : enumConst? prog.tags "ossl_prov_is_running" = none)
    (hcp0 : prog.fnProtos "ossl_prov_is_running" = some ((OpenSSL.Proof.Inferred.ProvidersProvRunning.ossl_prov_is_running_inferred_spec prog.tags).retTy, (OpenSSL.Proof.Inferred.ProvidersProvRunning.ossl_prov_is_running_inferred_spec prog.tags).paramTys, (OpenSSL.Proof.Inferred.ProvidersProvRunning.ossl_prov_is_running_inferred_spec prog.tags).variadic))
    (hcv0 : ∀ i, PCMFnValid prog cfg ext i "ossl_prov_is_running" (OpenSSL.Proof.Inferred.ProvidersProvRunning.ossl_prov_is_running_inferred_spec prog.tags))
    (hcl1 : (prog.fnStatics "ec_has" ++ prog.globalEnv).lookup "EC_KEY_get0_public_key" = none)
    (hce1 : enumConst? prog.tags "EC_KEY_get0_public_key" = none)
    (hcp1 : prog.fnProtos "EC_KEY_get0_public_key" = some ((OpenSSL.Proof.Inferred.CryptoEcEcKey.EC_KEY_get0_public_key_inferred_spec prog.tags).retTy, (OpenSSL.Proof.Inferred.CryptoEcEcKey.EC_KEY_get0_public_key_inferred_spec prog.tags).paramTys, (OpenSSL.Proof.Inferred.CryptoEcEcKey.EC_KEY_get0_public_key_inferred_spec prog.tags).variadic))
    (hcv1 : ∀ i, PCMFnValid prog cfg ext i "EC_KEY_get0_public_key" (OpenSSL.Proof.Inferred.CryptoEcEcKey.EC_KEY_get0_public_key_inferred_spec prog.tags))
    (hcl2 : (prog.fnStatics "ec_has" ++ prog.globalEnv).lookup "EC_KEY_get0_group" = none)
    (hce2 : enumConst? prog.tags "EC_KEY_get0_group" = none)
    (hcp2 : prog.fnProtos "EC_KEY_get0_group" = some ((OpenSSL.Proof.Inferred.CryptoEcEcKey.EC_KEY_get0_group_inferred_spec prog.tags).retTy, (OpenSSL.Proof.Inferred.CryptoEcEcKey.EC_KEY_get0_group_inferred_spec prog.tags).paramTys, (OpenSSL.Proof.Inferred.CryptoEcEcKey.EC_KEY_get0_group_inferred_spec prog.tags).variadic))
    (hcv2 : ∀ i, PCMFnValid prog cfg ext i "EC_KEY_get0_group" (OpenSSL.Proof.Inferred.CryptoEcEcKey.EC_KEY_get0_group_inferred_spec prog.tags))
    (hcl3 : (prog.fnStatics "ec_has" ++ prog.globalEnv).lookup "EC_KEY_get0_private_key" = none)
    (hce3 : enumConst? prog.tags "EC_KEY_get0_private_key" = none)
    (hcp3 : prog.fnProtos "EC_KEY_get0_private_key" = some ((OpenSSL.Proof.Inferred.CryptoEcEcKey.EC_KEY_get0_private_key_inferred_spec prog.tags).retTy, (OpenSSL.Proof.Inferred.CryptoEcEcKey.EC_KEY_get0_private_key_inferred_spec prog.tags).paramTys, (OpenSSL.Proof.Inferred.CryptoEcEcKey.EC_KEY_get0_private_key_inferred_spec prog.tags).variadic))
    (hcv3 : ∀ i, PCMFnValid prog cfg ext i "EC_KEY_get0_private_key" (OpenSSL.Proof.Inferred.CryptoEcEcKey.EC_KEY_get0_private_key_inferred_spec prog.tags)) :
    PCMBodyValid prog cfg ext n "ec_has" OpenSSL.ProvidersImplementationsKeymgmt.EcKmgmt.sourceTU_fn_ec_has (ec_has_inferred_spec prog.tags) := by
  have _hcv0 := hcv0 n
  have _hcv1 := hcv1 n
  have _hcv2 := hcv2 n
  have _hcv3 := hcv3 n
  pcm_enter
  rcases _g with ⟨b0, o0, _x1, q, v1, v0, v2⟩
  have ⟨⟨heq, _hlim0⟩, _hSt⟩ := _hSt.elim_pure_sep_right
  dsimp only at heq _hSt _hlim0
  injection heq with _ha0 heq
  injection heq with _ha1 _
  subst _ha0
  pcm_run

end

end OpenSSL.Proof.Inferred2.ProvidersImplementationsKeymgmtEcKmgmt
