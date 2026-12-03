import OpenSSL.Code.crypto.pkcs12.«p12_asn.c»
import SepLogic.PCM.AutoSegment

/-!
# `crypto/pkcs12/p12_asn.c`: bodies proved under an inferred footprint

`PKCS12_AUTHSAFES_it`, `PKCS12_BAGS_adb`, `PKCS12_BAGS_it`, `PKCS12_MAC_DATA_it`,
`PKCS12_SAFEBAGS_it`, `PKCS12_SAFEBAG_adb`, `PKCS12_SAFEBAG_it`, `PKCS12_it`.

Each specification and proof below is the output of `pcm_infer_fn` (`SepLogic.PCM.AutoInfer`)
on the function, as printed. The specification owns the cells the body touches and assumes
every pointer it dereferences valid and the cells disjoint, as its docstring says; the struct
layouts it uses are hypotheses. The proof is `pcm_run`.

These theorems are statements about the bodies in the PCM logic and are not conjuncts of the
project's safety goal (`OpenSSL/Safety.lean`).
-/

set_option maxRecDepth 100000
set_option maxHeartbeats 2000000

namespace OpenSSL.Proof.Inferred.CryptoPkcs12P12Asn

section

open C99 Machine C99.Sem C99.Spec C99.Proof C99.Logic SepLogic SepLogic.PCM

/-- `PKCS12_AUTHSAFES_it`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
The postcondition is weak: it says only that the result is canonical and does not hand the
footprint back. -/
def PKCS12_AUTHSAFES_it_inferred_spec (_tags : TypeEnv) (_b0 : BlockId) : PCMFnSpec where
  paramTys := OpenSSL.CryptoPkcs12.P12Asn.sourceTU_fn_PKCS12_AUTHSAFES_it.params.map (·.ty)
  retTy := OpenSSL.CryptoPkcs12.P12Asn.sourceTU_fn_PKCS12_AUTHSAFES_it.retTy
  pre := fun _ args =>
    ⌜args = []⌝
  post := fun _ _ rv => ⌜PCMRetCanon OpenSSL.CryptoPkcs12.P12Asn.sourceTU_fn_PKCS12_AUTHSAFES_it.retTy rv⌝

theorem PKCS12_AUTHSAFES_it_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat} {b0 : BlockId}
    (hgv0 : (prog.fnStatics "PKCS12_AUTHSAFES_it" ++ prog.globalEnv).lookup "local_it" = some (b0, (.const_ (.typedef "ASN1_ITEM" (.structTy "ASN1_ITEM_st"))))) :
    PCMBodyValid prog cfg ext n "PKCS12_AUTHSAFES_it" OpenSSL.CryptoPkcs12.P12Asn.sourceTU_fn_PKCS12_AUTHSAFES_it (PKCS12_AUTHSAFES_it_inferred_spec prog.tags b0) := by
  pcm_enter
  pcm_run

end

section

open C99 Machine C99.Sem C99.Spec C99.Proof C99.Logic SepLogic SepLogic.PCM

/-- `PKCS12_BAGS_adb`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
The postcondition is weak: it says only that the result is canonical and does not hand the
footprint back. -/
def PKCS12_BAGS_adb_inferred_spec (_tags : TypeEnv) (_b0 : BlockId) : PCMFnSpec where
  paramTys := OpenSSL.CryptoPkcs12.P12Asn.sourceTU_fn_PKCS12_BAGS_adb.params.map (·.ty)
  retTy := OpenSSL.CryptoPkcs12.P12Asn.sourceTU_fn_PKCS12_BAGS_adb.retTy
  pre := fun _ args =>
    ⌜args = []⌝
  post := fun _ _ rv => ⌜PCMRetCanon OpenSSL.CryptoPkcs12.P12Asn.sourceTU_fn_PKCS12_BAGS_adb.retTy rv⌝

theorem PKCS12_BAGS_adb_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat} {b0 : BlockId}
    (hgv0 : (prog.fnStatics "PKCS12_BAGS_adb" ++ prog.globalEnv).lookup "internal_adb" = some (b0, (.const_ (.typedef "ASN1_ADB" (.structTy "ASN1_ADB_st"))))) :
    PCMBodyValid prog cfg ext n "PKCS12_BAGS_adb" OpenSSL.CryptoPkcs12.P12Asn.sourceTU_fn_PKCS12_BAGS_adb (PKCS12_BAGS_adb_inferred_spec prog.tags b0) := by
  pcm_enter
  pcm_run

end

section

open C99 Machine C99.Sem C99.Spec C99.Proof C99.Logic SepLogic SepLogic.PCM

/-- `PKCS12_BAGS_it`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
The postcondition is weak: it says only that the result is canonical and does not hand the
footprint back. -/
def PKCS12_BAGS_it_inferred_spec (_tags : TypeEnv) (_b0 : BlockId) : PCMFnSpec where
  paramTys := OpenSSL.CryptoPkcs12.P12Asn.sourceTU_fn_PKCS12_BAGS_it.params.map (·.ty)
  retTy := OpenSSL.CryptoPkcs12.P12Asn.sourceTU_fn_PKCS12_BAGS_it.retTy
  pre := fun _ args =>
    ⌜args = []⌝
  post := fun _ _ rv => ⌜PCMRetCanon OpenSSL.CryptoPkcs12.P12Asn.sourceTU_fn_PKCS12_BAGS_it.retTy rv⌝

theorem PKCS12_BAGS_it_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat} {b0 : BlockId}
    (hgv0 : (prog.fnStatics "PKCS12_BAGS_it" ++ prog.globalEnv).lookup "local_it" = some (b0, (.const_ (.typedef "ASN1_ITEM" (.structTy "ASN1_ITEM_st"))))) :
    PCMBodyValid prog cfg ext n "PKCS12_BAGS_it" OpenSSL.CryptoPkcs12.P12Asn.sourceTU_fn_PKCS12_BAGS_it (PKCS12_BAGS_it_inferred_spec prog.tags b0) := by
  pcm_enter
  pcm_run

end

section

open C99 Machine C99.Sem C99.Spec C99.Proof C99.Logic SepLogic SepLogic.PCM

/-- `PKCS12_MAC_DATA_it`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
The postcondition is weak: it says only that the result is canonical and does not hand the
footprint back. -/
def PKCS12_MAC_DATA_it_inferred_spec (_tags : TypeEnv) (_b0 : BlockId) : PCMFnSpec where
  paramTys := OpenSSL.CryptoPkcs12.P12Asn.sourceTU_fn_PKCS12_MAC_DATA_it.params.map (·.ty)
  retTy := OpenSSL.CryptoPkcs12.P12Asn.sourceTU_fn_PKCS12_MAC_DATA_it.retTy
  pre := fun _ args =>
    ⌜args = []⌝
  post := fun _ _ rv => ⌜PCMRetCanon OpenSSL.CryptoPkcs12.P12Asn.sourceTU_fn_PKCS12_MAC_DATA_it.retTy rv⌝

theorem PKCS12_MAC_DATA_it_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat} {b0 : BlockId}
    (hgv0 : (prog.fnStatics "PKCS12_MAC_DATA_it" ++ prog.globalEnv).lookup "local_it" = some (b0, (.const_ (.typedef "ASN1_ITEM" (.structTy "ASN1_ITEM_st"))))) :
    PCMBodyValid prog cfg ext n "PKCS12_MAC_DATA_it" OpenSSL.CryptoPkcs12.P12Asn.sourceTU_fn_PKCS12_MAC_DATA_it (PKCS12_MAC_DATA_it_inferred_spec prog.tags b0) := by
  pcm_enter
  pcm_run

end

section

open C99 Machine C99.Sem C99.Spec C99.Proof C99.Logic SepLogic SepLogic.PCM

/-- `PKCS12_SAFEBAGS_it`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
The postcondition is weak: it says only that the result is canonical and does not hand the
footprint back. -/
def PKCS12_SAFEBAGS_it_inferred_spec (_tags : TypeEnv) (_b0 : BlockId) : PCMFnSpec where
  paramTys := OpenSSL.CryptoPkcs12.P12Asn.sourceTU_fn_PKCS12_SAFEBAGS_it.params.map (·.ty)
  retTy := OpenSSL.CryptoPkcs12.P12Asn.sourceTU_fn_PKCS12_SAFEBAGS_it.retTy
  pre := fun _ args =>
    ⌜args = []⌝
  post := fun _ _ rv => ⌜PCMRetCanon OpenSSL.CryptoPkcs12.P12Asn.sourceTU_fn_PKCS12_SAFEBAGS_it.retTy rv⌝

theorem PKCS12_SAFEBAGS_it_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat} {b0 : BlockId}
    (hgv0 : (prog.fnStatics "PKCS12_SAFEBAGS_it" ++ prog.globalEnv).lookup "local_it" = some (b0, (.const_ (.typedef "ASN1_ITEM" (.structTy "ASN1_ITEM_st"))))) :
    PCMBodyValid prog cfg ext n "PKCS12_SAFEBAGS_it" OpenSSL.CryptoPkcs12.P12Asn.sourceTU_fn_PKCS12_SAFEBAGS_it (PKCS12_SAFEBAGS_it_inferred_spec prog.tags b0) := by
  pcm_enter
  pcm_run

end

section

open C99 Machine C99.Sem C99.Spec C99.Proof C99.Logic SepLogic SepLogic.PCM

/-- `PKCS12_SAFEBAG_adb`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
The postcondition is weak: it says only that the result is canonical and does not hand the
footprint back. -/
def PKCS12_SAFEBAG_adb_inferred_spec (_tags : TypeEnv) (_b0 : BlockId) : PCMFnSpec where
  paramTys := OpenSSL.CryptoPkcs12.P12Asn.sourceTU_fn_PKCS12_SAFEBAG_adb.params.map (·.ty)
  retTy := OpenSSL.CryptoPkcs12.P12Asn.sourceTU_fn_PKCS12_SAFEBAG_adb.retTy
  pre := fun _ args =>
    ⌜args = []⌝
  post := fun _ _ rv => ⌜PCMRetCanon OpenSSL.CryptoPkcs12.P12Asn.sourceTU_fn_PKCS12_SAFEBAG_adb.retTy rv⌝

theorem PKCS12_SAFEBAG_adb_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat} {b0 : BlockId}
    (hgv0 : (prog.fnStatics "PKCS12_SAFEBAG_adb" ++ prog.globalEnv).lookup "internal_adb" = some (b0, (.const_ (.typedef "ASN1_ADB" (.structTy "ASN1_ADB_st"))))) :
    PCMBodyValid prog cfg ext n "PKCS12_SAFEBAG_adb" OpenSSL.CryptoPkcs12.P12Asn.sourceTU_fn_PKCS12_SAFEBAG_adb (PKCS12_SAFEBAG_adb_inferred_spec prog.tags b0) := by
  pcm_enter
  pcm_run

end

section

open C99 Machine C99.Sem C99.Spec C99.Proof C99.Logic SepLogic SepLogic.PCM

/-- `PKCS12_SAFEBAG_it`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
The postcondition is weak: it says only that the result is canonical and does not hand the
footprint back. -/
def PKCS12_SAFEBAG_it_inferred_spec (_tags : TypeEnv) (_b0 : BlockId) : PCMFnSpec where
  paramTys := OpenSSL.CryptoPkcs12.P12Asn.sourceTU_fn_PKCS12_SAFEBAG_it.params.map (·.ty)
  retTy := OpenSSL.CryptoPkcs12.P12Asn.sourceTU_fn_PKCS12_SAFEBAG_it.retTy
  pre := fun _ args =>
    ⌜args = []⌝
  post := fun _ _ rv => ⌜PCMRetCanon OpenSSL.CryptoPkcs12.P12Asn.sourceTU_fn_PKCS12_SAFEBAG_it.retTy rv⌝

theorem PKCS12_SAFEBAG_it_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat} {b0 : BlockId}
    (hgv0 : (prog.fnStatics "PKCS12_SAFEBAG_it" ++ prog.globalEnv).lookup "local_it" = some (b0, (.const_ (.typedef "ASN1_ITEM" (.structTy "ASN1_ITEM_st"))))) :
    PCMBodyValid prog cfg ext n "PKCS12_SAFEBAG_it" OpenSSL.CryptoPkcs12.P12Asn.sourceTU_fn_PKCS12_SAFEBAG_it (PKCS12_SAFEBAG_it_inferred_spec prog.tags b0) := by
  pcm_enter
  pcm_run

end

section

open C99 Machine C99.Sem C99.Spec C99.Proof C99.Logic SepLogic SepLogic.PCM

/-- `PKCS12_it`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
The postcondition is weak: it says only that the result is canonical and does not hand the
footprint back. -/
def PKCS12_it_inferred_spec (_tags : TypeEnv) (_b0 : BlockId) : PCMFnSpec where
  paramTys := OpenSSL.CryptoPkcs12.P12Asn.sourceTU_fn_PKCS12_it.params.map (·.ty)
  retTy := OpenSSL.CryptoPkcs12.P12Asn.sourceTU_fn_PKCS12_it.retTy
  pre := fun _ args =>
    ⌜args = []⌝
  post := fun _ _ rv => ⌜PCMRetCanon OpenSSL.CryptoPkcs12.P12Asn.sourceTU_fn_PKCS12_it.retTy rv⌝

theorem PKCS12_it_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat} {b0 : BlockId}
    (hgv0 : (prog.fnStatics "PKCS12_it" ++ prog.globalEnv).lookup "local_it" = some (b0, (.const_ (.typedef "ASN1_ITEM" (.structTy "ASN1_ITEM_st"))))) :
    PCMBodyValid prog cfg ext n "PKCS12_it" OpenSSL.CryptoPkcs12.P12Asn.sourceTU_fn_PKCS12_it (PKCS12_it_inferred_spec prog.tags b0) := by
  pcm_enter
  pcm_run

end

end OpenSSL.Proof.Inferred.CryptoPkcs12P12Asn
