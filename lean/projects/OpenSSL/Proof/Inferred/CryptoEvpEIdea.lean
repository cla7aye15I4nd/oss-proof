import OpenSSL.Code.crypto.evp.«e_idea.c»
import SepLogic.PCM.AutoSegment

/-!
# `crypto/evp/e_idea.c`: bodies proved under an inferred footprint

`EVP_idea_cbc`, `EVP_idea_cfb64`, `EVP_idea_ecb`, `EVP_idea_ofb`.

Each specification and proof below is the output of `pcm_infer_fn` (`SepLogic.PCM.AutoInfer`)
on the function, as printed. The specification owns the cells the body touches and assumes
every pointer it dereferences valid and the cells disjoint, as its docstring says; the struct
layouts it uses are hypotheses. The proof is `pcm_run`.

These theorems are statements about the bodies in the PCM logic and are not conjuncts of the
project's safety goal (`OpenSSL/Safety.lean`).
-/

set_option maxRecDepth 100000
set_option maxHeartbeats 2000000

namespace OpenSSL.Proof.Inferred.CryptoEvpEIdea

section

open C99 Machine C99.Sem C99.Spec C99.Proof C99.Logic SepLogic SepLogic.PCM

/-- `EVP_idea_cbc`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
The postcondition is weak: it says only that the result is canonical and does not hand the
footprint back. -/
def EVP_idea_cbc_inferred_spec (_tags : TypeEnv) (_b0 : BlockId) : PCMFnSpec where
  paramTys := OpenSSL.CryptoEvp.EIdea.sourceTU_fn_EVP_idea_cbc.params.map (·.ty)
  retTy := OpenSSL.CryptoEvp.EIdea.sourceTU_fn_EVP_idea_cbc.retTy
  pre := fun _ args =>
    ⌜args = []⌝
  post := fun _ _ rv => ⌜PCMRetCanon OpenSSL.CryptoEvp.EIdea.sourceTU_fn_EVP_idea_cbc.retTy rv⌝

theorem EVP_idea_cbc_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat} {b0 : BlockId}
    (hgv0 : (prog.fnStatics "EVP_idea_cbc" ++ prog.globalEnv).lookup "idea_cbc" = some (b0, (.const_ (.typedef "EVP_CIPHER" (.structTy "evp_cipher_st"))))) :
    PCMBodyValid prog cfg ext n "EVP_idea_cbc" OpenSSL.CryptoEvp.EIdea.sourceTU_fn_EVP_idea_cbc (EVP_idea_cbc_inferred_spec prog.tags b0) := by
  pcm_enter
  pcm_run

end

section

open C99 Machine C99.Sem C99.Spec C99.Proof C99.Logic SepLogic SepLogic.PCM

/-- `EVP_idea_cfb64`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
The postcondition is weak: it says only that the result is canonical and does not hand the
footprint back. -/
def EVP_idea_cfb64_inferred_spec (_tags : TypeEnv) (_b0 : BlockId) : PCMFnSpec where
  paramTys := OpenSSL.CryptoEvp.EIdea.sourceTU_fn_EVP_idea_cfb64.params.map (·.ty)
  retTy := OpenSSL.CryptoEvp.EIdea.sourceTU_fn_EVP_idea_cfb64.retTy
  pre := fun _ args =>
    ⌜args = []⌝
  post := fun _ _ rv => ⌜PCMRetCanon OpenSSL.CryptoEvp.EIdea.sourceTU_fn_EVP_idea_cfb64.retTy rv⌝

theorem EVP_idea_cfb64_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat} {b0 : BlockId}
    (hgv0 : (prog.fnStatics "EVP_idea_cfb64" ++ prog.globalEnv).lookup "idea_cfb64" = some (b0, (.const_ (.typedef "EVP_CIPHER" (.structTy "evp_cipher_st"))))) :
    PCMBodyValid prog cfg ext n "EVP_idea_cfb64" OpenSSL.CryptoEvp.EIdea.sourceTU_fn_EVP_idea_cfb64 (EVP_idea_cfb64_inferred_spec prog.tags b0) := by
  pcm_enter
  pcm_run

end

section

open C99 Machine C99.Sem C99.Spec C99.Proof C99.Logic SepLogic SepLogic.PCM

/-- `EVP_idea_ecb`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
The postcondition is weak: it says only that the result is canonical and does not hand the
footprint back. -/
def EVP_idea_ecb_inferred_spec (_tags : TypeEnv) (_b0 : BlockId) : PCMFnSpec where
  paramTys := OpenSSL.CryptoEvp.EIdea.sourceTU_fn_EVP_idea_ecb.params.map (·.ty)
  retTy := OpenSSL.CryptoEvp.EIdea.sourceTU_fn_EVP_idea_ecb.retTy
  pre := fun _ args =>
    ⌜args = []⌝
  post := fun _ _ rv => ⌜PCMRetCanon OpenSSL.CryptoEvp.EIdea.sourceTU_fn_EVP_idea_ecb.retTy rv⌝

theorem EVP_idea_ecb_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat} {b0 : BlockId}
    (hgv0 : (prog.fnStatics "EVP_idea_ecb" ++ prog.globalEnv).lookup "idea_ecb" = some (b0, (.const_ (.typedef "EVP_CIPHER" (.structTy "evp_cipher_st"))))) :
    PCMBodyValid prog cfg ext n "EVP_idea_ecb" OpenSSL.CryptoEvp.EIdea.sourceTU_fn_EVP_idea_ecb (EVP_idea_ecb_inferred_spec prog.tags b0) := by
  pcm_enter
  pcm_run

end

section

open C99 Machine C99.Sem C99.Spec C99.Proof C99.Logic SepLogic SepLogic.PCM

/-- `EVP_idea_ofb`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
The postcondition is weak: it says only that the result is canonical and does not hand the
footprint back. -/
def EVP_idea_ofb_inferred_spec (_tags : TypeEnv) (_b0 : BlockId) : PCMFnSpec where
  paramTys := OpenSSL.CryptoEvp.EIdea.sourceTU_fn_EVP_idea_ofb.params.map (·.ty)
  retTy := OpenSSL.CryptoEvp.EIdea.sourceTU_fn_EVP_idea_ofb.retTy
  pre := fun _ args =>
    ⌜args = []⌝
  post := fun _ _ rv => ⌜PCMRetCanon OpenSSL.CryptoEvp.EIdea.sourceTU_fn_EVP_idea_ofb.retTy rv⌝

theorem EVP_idea_ofb_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat} {b0 : BlockId}
    (hgv0 : (prog.fnStatics "EVP_idea_ofb" ++ prog.globalEnv).lookup "idea_ofb" = some (b0, (.const_ (.typedef "EVP_CIPHER" (.structTy "evp_cipher_st"))))) :
    PCMBodyValid prog cfg ext n "EVP_idea_ofb" OpenSSL.CryptoEvp.EIdea.sourceTU_fn_EVP_idea_ofb (EVP_idea_ofb_inferred_spec prog.tags b0) := by
  pcm_enter
  pcm_run

end

end OpenSSL.Proof.Inferred.CryptoEvpEIdea
