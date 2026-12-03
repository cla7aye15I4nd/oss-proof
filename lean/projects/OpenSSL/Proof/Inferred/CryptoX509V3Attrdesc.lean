import OpenSSL.Code.crypto.x509.«v3_attrdesc.c»
import SepLogic.PCM.AutoSegment

/-!
# `crypto/x509/v3_attrdesc.c`: bodies proved under an inferred footprint

`OSSL_ATTRIBUTE_DESCRIPTOR_it`, `OSSL_HASH_it`, `OSSL_INFO_SYNTAX_POINTER_it`,
`OSSL_INFO_SYNTAX_it`, `OSSL_PRIVILEGE_POLICY_ID_it`.

Each specification and proof below is the output of `pcm_infer_fn` (`SepLogic.PCM.AutoInfer`)
on the function, as printed. The specification owns the cells the body touches and assumes
every pointer it dereferences valid and the cells disjoint, as its docstring says; the struct
layouts it uses are hypotheses. The proof is `pcm_run`.

These theorems are statements about the bodies in the PCM logic and are not conjuncts of the
project's safety goal (`OpenSSL/Safety.lean`).
-/

set_option maxRecDepth 100000
set_option maxHeartbeats 2000000

namespace OpenSSL.Proof.Inferred.CryptoX509V3Attrdesc

section

open C99 Machine C99.Sem C99.Spec C99.Proof C99.Logic SepLogic SepLogic.PCM

/-- `OSSL_ATTRIBUTE_DESCRIPTOR_it`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
The postcondition is weak: it says only that the result is canonical and does not hand the
footprint back. -/
def OSSL_ATTRIBUTE_DESCRIPTOR_it_inferred_spec (_tags : TypeEnv) (_b0 : BlockId) : PCMFnSpec where
  paramTys := OpenSSL.CryptoX509.V3Attrdesc.sourceTU_fn_OSSL_ATTRIBUTE_DESCRIPTOR_it.params.map (·.ty)
  retTy := OpenSSL.CryptoX509.V3Attrdesc.sourceTU_fn_OSSL_ATTRIBUTE_DESCRIPTOR_it.retTy
  pre := fun _ args =>
    ⌜args = []⌝
  post := fun _ _ rv => ⌜PCMRetCanon OpenSSL.CryptoX509.V3Attrdesc.sourceTU_fn_OSSL_ATTRIBUTE_DESCRIPTOR_it.retTy rv⌝

theorem OSSL_ATTRIBUTE_DESCRIPTOR_it_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat} {b0 : BlockId}
    (hgv0 : (prog.fnStatics "OSSL_ATTRIBUTE_DESCRIPTOR_it" ++ prog.globalEnv).lookup "local_it" = some (b0, (.const_ (.typedef "ASN1_ITEM" (.structTy "ASN1_ITEM_st"))))) :
    PCMBodyValid prog cfg ext n "OSSL_ATTRIBUTE_DESCRIPTOR_it" OpenSSL.CryptoX509.V3Attrdesc.sourceTU_fn_OSSL_ATTRIBUTE_DESCRIPTOR_it (OSSL_ATTRIBUTE_DESCRIPTOR_it_inferred_spec prog.tags b0) := by
  pcm_enter
  pcm_run

end

section

open C99 Machine C99.Sem C99.Spec C99.Proof C99.Logic SepLogic SepLogic.PCM

/-- `OSSL_HASH_it`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
The postcondition is weak: it says only that the result is canonical and does not hand the
footprint back. -/
def OSSL_HASH_it_inferred_spec (_tags : TypeEnv) (_b0 : BlockId) : PCMFnSpec where
  paramTys := OpenSSL.CryptoX509.V3Attrdesc.sourceTU_fn_OSSL_HASH_it.params.map (·.ty)
  retTy := OpenSSL.CryptoX509.V3Attrdesc.sourceTU_fn_OSSL_HASH_it.retTy
  pre := fun _ args =>
    ⌜args = []⌝
  post := fun _ _ rv => ⌜PCMRetCanon OpenSSL.CryptoX509.V3Attrdesc.sourceTU_fn_OSSL_HASH_it.retTy rv⌝

theorem OSSL_HASH_it_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat} {b0 : BlockId}
    (hgv0 : (prog.fnStatics "OSSL_HASH_it" ++ prog.globalEnv).lookup "local_it" = some (b0, (.const_ (.typedef "ASN1_ITEM" (.structTy "ASN1_ITEM_st"))))) :
    PCMBodyValid prog cfg ext n "OSSL_HASH_it" OpenSSL.CryptoX509.V3Attrdesc.sourceTU_fn_OSSL_HASH_it (OSSL_HASH_it_inferred_spec prog.tags b0) := by
  pcm_enter
  pcm_run

end

section

open C99 Machine C99.Sem C99.Spec C99.Proof C99.Logic SepLogic SepLogic.PCM

/-- `OSSL_INFO_SYNTAX_POINTER_it`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
The postcondition is weak: it says only that the result is canonical and does not hand the
footprint back. -/
def OSSL_INFO_SYNTAX_POINTER_it_inferred_spec (_tags : TypeEnv) (_b0 : BlockId) : PCMFnSpec where
  paramTys := OpenSSL.CryptoX509.V3Attrdesc.sourceTU_fn_OSSL_INFO_SYNTAX_POINTER_it.params.map (·.ty)
  retTy := OpenSSL.CryptoX509.V3Attrdesc.sourceTU_fn_OSSL_INFO_SYNTAX_POINTER_it.retTy
  pre := fun _ args =>
    ⌜args = []⌝
  post := fun _ _ rv => ⌜PCMRetCanon OpenSSL.CryptoX509.V3Attrdesc.sourceTU_fn_OSSL_INFO_SYNTAX_POINTER_it.retTy rv⌝

theorem OSSL_INFO_SYNTAX_POINTER_it_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat} {b0 : BlockId}
    (hgv0 : (prog.fnStatics "OSSL_INFO_SYNTAX_POINTER_it" ++ prog.globalEnv).lookup "local_it" = some (b0, (.const_ (.typedef "ASN1_ITEM" (.structTy "ASN1_ITEM_st"))))) :
    PCMBodyValid prog cfg ext n "OSSL_INFO_SYNTAX_POINTER_it" OpenSSL.CryptoX509.V3Attrdesc.sourceTU_fn_OSSL_INFO_SYNTAX_POINTER_it (OSSL_INFO_SYNTAX_POINTER_it_inferred_spec prog.tags b0) := by
  pcm_enter
  pcm_run

end

section

open C99 Machine C99.Sem C99.Spec C99.Proof C99.Logic SepLogic SepLogic.PCM

/-- `OSSL_INFO_SYNTAX_it`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
The postcondition is weak: it says only that the result is canonical and does not hand the
footprint back. -/
def OSSL_INFO_SYNTAX_it_inferred_spec (_tags : TypeEnv) (_b0 : BlockId) : PCMFnSpec where
  paramTys := OpenSSL.CryptoX509.V3Attrdesc.sourceTU_fn_OSSL_INFO_SYNTAX_it.params.map (·.ty)
  retTy := OpenSSL.CryptoX509.V3Attrdesc.sourceTU_fn_OSSL_INFO_SYNTAX_it.retTy
  pre := fun _ args =>
    ⌜args = []⌝
  post := fun _ _ rv => ⌜PCMRetCanon OpenSSL.CryptoX509.V3Attrdesc.sourceTU_fn_OSSL_INFO_SYNTAX_it.retTy rv⌝

theorem OSSL_INFO_SYNTAX_it_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat} {b0 : BlockId}
    (hgv0 : (prog.fnStatics "OSSL_INFO_SYNTAX_it" ++ prog.globalEnv).lookup "local_it" = some (b0, (.const_ (.typedef "ASN1_ITEM" (.structTy "ASN1_ITEM_st"))))) :
    PCMBodyValid prog cfg ext n "OSSL_INFO_SYNTAX_it" OpenSSL.CryptoX509.V3Attrdesc.sourceTU_fn_OSSL_INFO_SYNTAX_it (OSSL_INFO_SYNTAX_it_inferred_spec prog.tags b0) := by
  pcm_enter
  pcm_run

end

section

open C99 Machine C99.Sem C99.Spec C99.Proof C99.Logic SepLogic SepLogic.PCM

/-- `OSSL_PRIVILEGE_POLICY_ID_it`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
The postcondition is weak: it says only that the result is canonical and does not hand the
footprint back. -/
def OSSL_PRIVILEGE_POLICY_ID_it_inferred_spec (_tags : TypeEnv) (_b0 : BlockId) : PCMFnSpec where
  paramTys := OpenSSL.CryptoX509.V3Attrdesc.sourceTU_fn_OSSL_PRIVILEGE_POLICY_ID_it.params.map (·.ty)
  retTy := OpenSSL.CryptoX509.V3Attrdesc.sourceTU_fn_OSSL_PRIVILEGE_POLICY_ID_it.retTy
  pre := fun _ args =>
    ⌜args = []⌝
  post := fun _ _ rv => ⌜PCMRetCanon OpenSSL.CryptoX509.V3Attrdesc.sourceTU_fn_OSSL_PRIVILEGE_POLICY_ID_it.retTy rv⌝

theorem OSSL_PRIVILEGE_POLICY_ID_it_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat} {b0 : BlockId}
    (hgv0 : (prog.fnStatics "OSSL_PRIVILEGE_POLICY_ID_it" ++ prog.globalEnv).lookup "local_it" = some (b0, (.const_ (.typedef "ASN1_ITEM" (.structTy "ASN1_ITEM_st"))))) :
    PCMBodyValid prog cfg ext n "OSSL_PRIVILEGE_POLICY_ID_it" OpenSSL.CryptoX509.V3Attrdesc.sourceTU_fn_OSSL_PRIVILEGE_POLICY_ID_it (OSSL_PRIVILEGE_POLICY_ID_it_inferred_spec prog.tags b0) := by
  pcm_enter
  pcm_run

end

end OpenSSL.Proof.Inferred.CryptoX509V3Attrdesc
