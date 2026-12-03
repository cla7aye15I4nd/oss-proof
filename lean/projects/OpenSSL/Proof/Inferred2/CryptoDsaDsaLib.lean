import OpenSSL.Code.crypto.dsa.«dsa_lib.c»
import OpenSSL.Proof.Inferred.CryptoFfcFfcParams
import SepLogic.PCM.AutoSegment

/-!
# `crypto/dsa/dsa_lib.c`: bodies that call functions

`DSA_get0_pqg`.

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

namespace OpenSSL.Proof.Inferred2.CryptoDsaDsaLib

section

open C99 Machine C99.Sem C99.Spec C99.Proof C99.Logic SepLogic SepLogic.PCM

/-- `DSA_get0_pqg`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
The body calls `ossl_ffc_params_get0_pqg`: the theorem assumes that it meets its inferred
specification (`hcv…`), and the cells that specification asks for are owned here.
The postcondition says that the result is canonical and hands the footprint back: a cell
that is only read as it was, any other cell without its value. -/
def DSA_get0_pqg_inferred_spec (tags : TypeEnv) : PCMFnSpec where
  paramTys := OpenSSL.CryptoDsa.DsaLib.sourceTU_fn_DSA_get0_pqg.params.map (·.ty)
  retTy := OpenSSL.CryptoDsa.DsaLib.sourceTU_fn_DSA_get0_pqg.retTy
  ghost := BlockId × Nat × BlockId × Nat × BlockId × Nat × BlockId × Nat × Frac × Val × Val × Val
  pre := fun g args =>
    ⌜args = [.ptr g.1 (Int64.ofInt (g.2.1 : Int)), .ptr g.2.2.1 (Int64.ofInt (g.2.2.2.1 : Int)), .ptr g.2.2.2.2.1 (Int64.ofInt (g.2.2.2.2.2.1 : Int)), .ptr g.2.2.2.2.2.2.1 (Int64.ofInt (g.2.2.2.2.2.2.2.1 : Int))] ∧ g.2.1 + 24 < ptrDiffLimit ∧ g.2.2.2.1 < ptrDiffLimit ∧ g.2.2.2.2.2.1 < ptrDiffLimit ∧ g.2.2.2.2.2.2.2.1 < ptrDiffLimit⌝ ∗
    PointsTo tags g.1 (g.2.1 + 8) g.2.2.2.2.2.2.2.2.1 (.ptr (.typedef "BIGNUM" (.structTy "bignum_st"))) g.2.2.2.2.2.2.2.2.2.1 ∗
    PointsTo tags g.1 (g.2.1 + 16) g.2.2.2.2.2.2.2.2.1 (.ptr (.typedef "BIGNUM" (.structTy "bignum_st"))) g.2.2.2.2.2.2.2.2.2.2.1 ∗
    PointsTo tags g.1 (g.2.1 + 24) g.2.2.2.2.2.2.2.2.1 (.ptr (.typedef "BIGNUM" (.structTy "bignum_st"))) g.2.2.2.2.2.2.2.2.2.2.2 ∗
    PointsToAny tags g.2.2.1 (g.2.2.2.1 + 0) (.ptr (.const_ (.typedef "BIGNUM" (.structTy "bignum_st")))) ∗
    PointsToAny tags g.2.2.2.2.1 (g.2.2.2.2.2.1 + 0) (.ptr (.const_ (.typedef "BIGNUM" (.structTy "bignum_st")))) ∗
    PointsToAny tags g.2.2.2.2.2.2.1 (g.2.2.2.2.2.2.2.1 + 0) (.ptr (.const_ (.typedef "BIGNUM" (.structTy "bignum_st"))))
  post := fun g _ rv =>
    ⌜PCMRetCanon OpenSSL.CryptoDsa.DsaLib.sourceTU_fn_DSA_get0_pqg.retTy rv⌝ ∗
    PointsTo tags g.1 (g.2.1 + 8) g.2.2.2.2.2.2.2.2.1 (.ptr (.typedef "BIGNUM" (.structTy "bignum_st"))) g.2.2.2.2.2.2.2.2.2.1 ∗
    PointsTo tags g.1 (g.2.1 + 16) g.2.2.2.2.2.2.2.2.1 (.ptr (.typedef "BIGNUM" (.structTy "bignum_st"))) g.2.2.2.2.2.2.2.2.2.2.1 ∗
    PointsTo tags g.1 (g.2.1 + 24) g.2.2.2.2.2.2.2.2.1 (.ptr (.typedef "BIGNUM" (.structTy "bignum_st"))) g.2.2.2.2.2.2.2.2.2.2.2 ∗
    PointsToAny tags g.2.2.1 (g.2.2.2.1 + 0) (.ptr (.const_ (.typedef "BIGNUM" (.structTy "bignum_st")))) ∗
    PointsToAny tags g.2.2.2.2.1 (g.2.2.2.2.2.1 + 0) (.ptr (.const_ (.typedef "BIGNUM" (.structTy "bignum_st")))) ∗
    PointsToAny tags g.2.2.2.2.2.2.1 (g.2.2.2.2.2.2.2.1 + 0) (.ptr (.const_ (.typedef "BIGNUM" (.structTy "bignum_st"))))

theorem DSA_get0_pqg_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat}
    (hcl0 : (prog.fnStatics "DSA_get0_pqg" ++ prog.globalEnv).lookup "ossl_ffc_params_get0_pqg" = none)
    (hce0 : enumConst? prog.tags "ossl_ffc_params_get0_pqg" = none)
    (hcp0 : prog.fnProtos "ossl_ffc_params_get0_pqg" = some ((OpenSSL.Proof.Inferred.CryptoFfcFfcParams.ossl_ffc_params_get0_pqg_inferred_spec prog.tags).retTy, (OpenSSL.Proof.Inferred.CryptoFfcFfcParams.ossl_ffc_params_get0_pqg_inferred_spec prog.tags).paramTys, (OpenSSL.Proof.Inferred.CryptoFfcFfcParams.ossl_ffc_params_get0_pqg_inferred_spec prog.tags).variadic))
    (hcv0 : ∀ i, PCMFnValid prog cfg ext i "ossl_ffc_params_get0_pqg" (OpenSSL.Proof.Inferred.CryptoFfcFfcParams.ossl_ffc_params_get0_pqg_inferred_spec prog.tags))
    (hfl0 : fieldLayout? prog.tags (.structTy "dsa_st") "params" = some (8, (.typedef "FFC_PARAMS" (.structTy "ffc_params_st")))) :
    PCMBodyValid prog cfg ext n "DSA_get0_pqg" OpenSSL.CryptoDsa.DsaLib.sourceTU_fn_DSA_get0_pqg (DSA_get0_pqg_inferred_spec prog.tags) := by
  have _hcv0 := hcv0 n
  pcm_enter
  rcases _g with ⟨b0, o0, b1, o1, b2, o2, b3, o3, q, v0, v1, v2⟩
  have ⟨⟨heq, _hlim0, _hlim1, _hlim2, _hlim3⟩, _hSt⟩ := _hSt.elim_pure_sep_right
  dsimp only at heq _hSt _hlim0 _hlim1 _hlim2 _hlim3
  injection heq with _ha0 heq
  injection heq with _ha1 heq
  injection heq with _ha2 heq
  injection heq with _ha3 _
  subst _ha0
  subst _ha1
  subst _ha2
  subst _ha3
  pcm_run

end

end OpenSSL.Proof.Inferred2.CryptoDsaDsaLib
