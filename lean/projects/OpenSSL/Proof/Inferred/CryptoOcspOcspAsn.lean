import OpenSSL.Code.crypto.ocsp.«ocsp_asn.c»
import SepLogic.PCM.AutoSegment

/-!
# `crypto/ocsp/ocsp_asn.c`: bodies proved under an inferred footprint

`OCSP_BASICRESP_it`, `OCSP_CERTID_it`, `OCSP_CERTSTATUS_it`, `OCSP_CRLID_it`, `OCSP_ONEREQ_it`,
`OCSP_REQINFO_it`, `OCSP_REQUEST_it`, `OCSP_RESPBYTES_it`, `OCSP_RESPDATA_it`, `OCSP_RESPID_it`,
`OCSP_RESPONSE_it`, `OCSP_REVOKEDINFO_it`, `OCSP_SERVICELOC_it`, `OCSP_SIGNATURE_it`,
`OCSP_SINGLERESP_it`.

Each specification and proof below is the output of `pcm_infer_fn` (`SepLogic.PCM.AutoInfer`)
on the function, as printed. The specification owns the cells the body touches and assumes
every pointer it dereferences valid and the cells disjoint, as its docstring says; the struct
layouts it uses are hypotheses. The proof is `pcm_run`.

These theorems are statements about the bodies in the PCM logic and are not conjuncts of the
project's safety goal (`OpenSSL/Safety.lean`).
-/

set_option maxRecDepth 100000
set_option maxHeartbeats 2000000

namespace OpenSSL.Proof.Inferred.CryptoOcspOcspAsn

section

open C99 Machine C99.Sem C99.Spec C99.Proof C99.Logic SepLogic SepLogic.PCM

/-- `OCSP_BASICRESP_it`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
The postcondition is weak: it says only that the result is canonical and does not hand the
footprint back. -/
def OCSP_BASICRESP_it_inferred_spec (_tags : TypeEnv) (_b0 : BlockId) : PCMFnSpec where
  paramTys := OpenSSL.CryptoOcsp.OcspAsn.sourceTU_fn_OCSP_BASICRESP_it.params.map (·.ty)
  retTy := OpenSSL.CryptoOcsp.OcspAsn.sourceTU_fn_OCSP_BASICRESP_it.retTy
  pre := fun _ args =>
    ⌜args = []⌝
  post := fun _ _ rv => ⌜PCMRetCanon OpenSSL.CryptoOcsp.OcspAsn.sourceTU_fn_OCSP_BASICRESP_it.retTy rv⌝

theorem OCSP_BASICRESP_it_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat} {b0 : BlockId}
    (hgv0 : (prog.fnStatics "OCSP_BASICRESP_it" ++ prog.globalEnv).lookup "local_it" = some (b0, (.const_ (.typedef "ASN1_ITEM" (.structTy "ASN1_ITEM_st"))))) :
    PCMBodyValid prog cfg ext n "OCSP_BASICRESP_it" OpenSSL.CryptoOcsp.OcspAsn.sourceTU_fn_OCSP_BASICRESP_it (OCSP_BASICRESP_it_inferred_spec prog.tags b0) := by
  pcm_enter
  pcm_run

end

section

open C99 Machine C99.Sem C99.Spec C99.Proof C99.Logic SepLogic SepLogic.PCM

/-- `OCSP_CERTID_it`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
The postcondition is weak: it says only that the result is canonical and does not hand the
footprint back. -/
def OCSP_CERTID_it_inferred_spec (_tags : TypeEnv) (_b0 : BlockId) : PCMFnSpec where
  paramTys := OpenSSL.CryptoOcsp.OcspAsn.sourceTU_fn_OCSP_CERTID_it.params.map (·.ty)
  retTy := OpenSSL.CryptoOcsp.OcspAsn.sourceTU_fn_OCSP_CERTID_it.retTy
  pre := fun _ args =>
    ⌜args = []⌝
  post := fun _ _ rv => ⌜PCMRetCanon OpenSSL.CryptoOcsp.OcspAsn.sourceTU_fn_OCSP_CERTID_it.retTy rv⌝

theorem OCSP_CERTID_it_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat} {b0 : BlockId}
    (hgv0 : (prog.fnStatics "OCSP_CERTID_it" ++ prog.globalEnv).lookup "local_it" = some (b0, (.const_ (.typedef "ASN1_ITEM" (.structTy "ASN1_ITEM_st"))))) :
    PCMBodyValid prog cfg ext n "OCSP_CERTID_it" OpenSSL.CryptoOcsp.OcspAsn.sourceTU_fn_OCSP_CERTID_it (OCSP_CERTID_it_inferred_spec prog.tags b0) := by
  pcm_enter
  pcm_run

end

section

open C99 Machine C99.Sem C99.Spec C99.Proof C99.Logic SepLogic SepLogic.PCM

/-- `OCSP_CERTSTATUS_it`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
The postcondition is weak: it says only that the result is canonical and does not hand the
footprint back. -/
def OCSP_CERTSTATUS_it_inferred_spec (_tags : TypeEnv) (_b0 : BlockId) : PCMFnSpec where
  paramTys := OpenSSL.CryptoOcsp.OcspAsn.sourceTU_fn_OCSP_CERTSTATUS_it.params.map (·.ty)
  retTy := OpenSSL.CryptoOcsp.OcspAsn.sourceTU_fn_OCSP_CERTSTATUS_it.retTy
  pre := fun _ args =>
    ⌜args = []⌝
  post := fun _ _ rv => ⌜PCMRetCanon OpenSSL.CryptoOcsp.OcspAsn.sourceTU_fn_OCSP_CERTSTATUS_it.retTy rv⌝

theorem OCSP_CERTSTATUS_it_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat} {b0 : BlockId}
    (hgv0 : (prog.fnStatics "OCSP_CERTSTATUS_it" ++ prog.globalEnv).lookup "local_it" = some (b0, (.const_ (.typedef "ASN1_ITEM" (.structTy "ASN1_ITEM_st"))))) :
    PCMBodyValid prog cfg ext n "OCSP_CERTSTATUS_it" OpenSSL.CryptoOcsp.OcspAsn.sourceTU_fn_OCSP_CERTSTATUS_it (OCSP_CERTSTATUS_it_inferred_spec prog.tags b0) := by
  pcm_enter
  pcm_run

end

section

open C99 Machine C99.Sem C99.Spec C99.Proof C99.Logic SepLogic SepLogic.PCM

/-- `OCSP_CRLID_it`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
The postcondition is weak: it says only that the result is canonical and does not hand the
footprint back. -/
def OCSP_CRLID_it_inferred_spec (_tags : TypeEnv) (_b0 : BlockId) : PCMFnSpec where
  paramTys := OpenSSL.CryptoOcsp.OcspAsn.sourceTU_fn_OCSP_CRLID_it.params.map (·.ty)
  retTy := OpenSSL.CryptoOcsp.OcspAsn.sourceTU_fn_OCSP_CRLID_it.retTy
  pre := fun _ args =>
    ⌜args = []⌝
  post := fun _ _ rv => ⌜PCMRetCanon OpenSSL.CryptoOcsp.OcspAsn.sourceTU_fn_OCSP_CRLID_it.retTy rv⌝

theorem OCSP_CRLID_it_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat} {b0 : BlockId}
    (hgv0 : (prog.fnStatics "OCSP_CRLID_it" ++ prog.globalEnv).lookup "local_it" = some (b0, (.const_ (.typedef "ASN1_ITEM" (.structTy "ASN1_ITEM_st"))))) :
    PCMBodyValid prog cfg ext n "OCSP_CRLID_it" OpenSSL.CryptoOcsp.OcspAsn.sourceTU_fn_OCSP_CRLID_it (OCSP_CRLID_it_inferred_spec prog.tags b0) := by
  pcm_enter
  pcm_run

end

section

open C99 Machine C99.Sem C99.Spec C99.Proof C99.Logic SepLogic SepLogic.PCM

/-- `OCSP_ONEREQ_it`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
The postcondition is weak: it says only that the result is canonical and does not hand the
footprint back. -/
def OCSP_ONEREQ_it_inferred_spec (_tags : TypeEnv) (_b0 : BlockId) : PCMFnSpec where
  paramTys := OpenSSL.CryptoOcsp.OcspAsn.sourceTU_fn_OCSP_ONEREQ_it.params.map (·.ty)
  retTy := OpenSSL.CryptoOcsp.OcspAsn.sourceTU_fn_OCSP_ONEREQ_it.retTy
  pre := fun _ args =>
    ⌜args = []⌝
  post := fun _ _ rv => ⌜PCMRetCanon OpenSSL.CryptoOcsp.OcspAsn.sourceTU_fn_OCSP_ONEREQ_it.retTy rv⌝

theorem OCSP_ONEREQ_it_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat} {b0 : BlockId}
    (hgv0 : (prog.fnStatics "OCSP_ONEREQ_it" ++ prog.globalEnv).lookup "local_it" = some (b0, (.const_ (.typedef "ASN1_ITEM" (.structTy "ASN1_ITEM_st"))))) :
    PCMBodyValid prog cfg ext n "OCSP_ONEREQ_it" OpenSSL.CryptoOcsp.OcspAsn.sourceTU_fn_OCSP_ONEREQ_it (OCSP_ONEREQ_it_inferred_spec prog.tags b0) := by
  pcm_enter
  pcm_run

end

section

open C99 Machine C99.Sem C99.Spec C99.Proof C99.Logic SepLogic SepLogic.PCM

/-- `OCSP_REQINFO_it`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
The postcondition is weak: it says only that the result is canonical and does not hand the
footprint back. -/
def OCSP_REQINFO_it_inferred_spec (_tags : TypeEnv) (_b0 : BlockId) : PCMFnSpec where
  paramTys := OpenSSL.CryptoOcsp.OcspAsn.sourceTU_fn_OCSP_REQINFO_it.params.map (·.ty)
  retTy := OpenSSL.CryptoOcsp.OcspAsn.sourceTU_fn_OCSP_REQINFO_it.retTy
  pre := fun _ args =>
    ⌜args = []⌝
  post := fun _ _ rv => ⌜PCMRetCanon OpenSSL.CryptoOcsp.OcspAsn.sourceTU_fn_OCSP_REQINFO_it.retTy rv⌝

theorem OCSP_REQINFO_it_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat} {b0 : BlockId}
    (hgv0 : (prog.fnStatics "OCSP_REQINFO_it" ++ prog.globalEnv).lookup "local_it" = some (b0, (.const_ (.typedef "ASN1_ITEM" (.structTy "ASN1_ITEM_st"))))) :
    PCMBodyValid prog cfg ext n "OCSP_REQINFO_it" OpenSSL.CryptoOcsp.OcspAsn.sourceTU_fn_OCSP_REQINFO_it (OCSP_REQINFO_it_inferred_spec prog.tags b0) := by
  pcm_enter
  pcm_run

end

section

open C99 Machine C99.Sem C99.Spec C99.Proof C99.Logic SepLogic SepLogic.PCM

/-- `OCSP_REQUEST_it`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
The postcondition is weak: it says only that the result is canonical and does not hand the
footprint back. -/
def OCSP_REQUEST_it_inferred_spec (_tags : TypeEnv) (_b0 : BlockId) : PCMFnSpec where
  paramTys := OpenSSL.CryptoOcsp.OcspAsn.sourceTU_fn_OCSP_REQUEST_it.params.map (·.ty)
  retTy := OpenSSL.CryptoOcsp.OcspAsn.sourceTU_fn_OCSP_REQUEST_it.retTy
  pre := fun _ args =>
    ⌜args = []⌝
  post := fun _ _ rv => ⌜PCMRetCanon OpenSSL.CryptoOcsp.OcspAsn.sourceTU_fn_OCSP_REQUEST_it.retTy rv⌝

theorem OCSP_REQUEST_it_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat} {b0 : BlockId}
    (hgv0 : (prog.fnStatics "OCSP_REQUEST_it" ++ prog.globalEnv).lookup "local_it" = some (b0, (.const_ (.typedef "ASN1_ITEM" (.structTy "ASN1_ITEM_st"))))) :
    PCMBodyValid prog cfg ext n "OCSP_REQUEST_it" OpenSSL.CryptoOcsp.OcspAsn.sourceTU_fn_OCSP_REQUEST_it (OCSP_REQUEST_it_inferred_spec prog.tags b0) := by
  pcm_enter
  pcm_run

end

section

open C99 Machine C99.Sem C99.Spec C99.Proof C99.Logic SepLogic SepLogic.PCM

/-- `OCSP_RESPBYTES_it`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
The postcondition is weak: it says only that the result is canonical and does not hand the
footprint back. -/
def OCSP_RESPBYTES_it_inferred_spec (_tags : TypeEnv) (_b0 : BlockId) : PCMFnSpec where
  paramTys := OpenSSL.CryptoOcsp.OcspAsn.sourceTU_fn_OCSP_RESPBYTES_it.params.map (·.ty)
  retTy := OpenSSL.CryptoOcsp.OcspAsn.sourceTU_fn_OCSP_RESPBYTES_it.retTy
  pre := fun _ args =>
    ⌜args = []⌝
  post := fun _ _ rv => ⌜PCMRetCanon OpenSSL.CryptoOcsp.OcspAsn.sourceTU_fn_OCSP_RESPBYTES_it.retTy rv⌝

theorem OCSP_RESPBYTES_it_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat} {b0 : BlockId}
    (hgv0 : (prog.fnStatics "OCSP_RESPBYTES_it" ++ prog.globalEnv).lookup "local_it" = some (b0, (.const_ (.typedef "ASN1_ITEM" (.structTy "ASN1_ITEM_st"))))) :
    PCMBodyValid prog cfg ext n "OCSP_RESPBYTES_it" OpenSSL.CryptoOcsp.OcspAsn.sourceTU_fn_OCSP_RESPBYTES_it (OCSP_RESPBYTES_it_inferred_spec prog.tags b0) := by
  pcm_enter
  pcm_run

end

section

open C99 Machine C99.Sem C99.Spec C99.Proof C99.Logic SepLogic SepLogic.PCM

/-- `OCSP_RESPDATA_it`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
The postcondition is weak: it says only that the result is canonical and does not hand the
footprint back. -/
def OCSP_RESPDATA_it_inferred_spec (_tags : TypeEnv) (_b0 : BlockId) : PCMFnSpec where
  paramTys := OpenSSL.CryptoOcsp.OcspAsn.sourceTU_fn_OCSP_RESPDATA_it.params.map (·.ty)
  retTy := OpenSSL.CryptoOcsp.OcspAsn.sourceTU_fn_OCSP_RESPDATA_it.retTy
  pre := fun _ args =>
    ⌜args = []⌝
  post := fun _ _ rv => ⌜PCMRetCanon OpenSSL.CryptoOcsp.OcspAsn.sourceTU_fn_OCSP_RESPDATA_it.retTy rv⌝

theorem OCSP_RESPDATA_it_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat} {b0 : BlockId}
    (hgv0 : (prog.fnStatics "OCSP_RESPDATA_it" ++ prog.globalEnv).lookup "local_it" = some (b0, (.const_ (.typedef "ASN1_ITEM" (.structTy "ASN1_ITEM_st"))))) :
    PCMBodyValid prog cfg ext n "OCSP_RESPDATA_it" OpenSSL.CryptoOcsp.OcspAsn.sourceTU_fn_OCSP_RESPDATA_it (OCSP_RESPDATA_it_inferred_spec prog.tags b0) := by
  pcm_enter
  pcm_run

end

section

open C99 Machine C99.Sem C99.Spec C99.Proof C99.Logic SepLogic SepLogic.PCM

/-- `OCSP_RESPID_it`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
The postcondition is weak: it says only that the result is canonical and does not hand the
footprint back. -/
def OCSP_RESPID_it_inferred_spec (_tags : TypeEnv) (_b0 : BlockId) : PCMFnSpec where
  paramTys := OpenSSL.CryptoOcsp.OcspAsn.sourceTU_fn_OCSP_RESPID_it.params.map (·.ty)
  retTy := OpenSSL.CryptoOcsp.OcspAsn.sourceTU_fn_OCSP_RESPID_it.retTy
  pre := fun _ args =>
    ⌜args = []⌝
  post := fun _ _ rv => ⌜PCMRetCanon OpenSSL.CryptoOcsp.OcspAsn.sourceTU_fn_OCSP_RESPID_it.retTy rv⌝

theorem OCSP_RESPID_it_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat} {b0 : BlockId}
    (hgv0 : (prog.fnStatics "OCSP_RESPID_it" ++ prog.globalEnv).lookup "local_it" = some (b0, (.const_ (.typedef "ASN1_ITEM" (.structTy "ASN1_ITEM_st"))))) :
    PCMBodyValid prog cfg ext n "OCSP_RESPID_it" OpenSSL.CryptoOcsp.OcspAsn.sourceTU_fn_OCSP_RESPID_it (OCSP_RESPID_it_inferred_spec prog.tags b0) := by
  pcm_enter
  pcm_run

end

section

open C99 Machine C99.Sem C99.Spec C99.Proof C99.Logic SepLogic SepLogic.PCM

/-- `OCSP_RESPONSE_it`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
The postcondition is weak: it says only that the result is canonical and does not hand the
footprint back. -/
def OCSP_RESPONSE_it_inferred_spec (_tags : TypeEnv) (_b0 : BlockId) : PCMFnSpec where
  paramTys := OpenSSL.CryptoOcsp.OcspAsn.sourceTU_fn_OCSP_RESPONSE_it.params.map (·.ty)
  retTy := OpenSSL.CryptoOcsp.OcspAsn.sourceTU_fn_OCSP_RESPONSE_it.retTy
  pre := fun _ args =>
    ⌜args = []⌝
  post := fun _ _ rv => ⌜PCMRetCanon OpenSSL.CryptoOcsp.OcspAsn.sourceTU_fn_OCSP_RESPONSE_it.retTy rv⌝

theorem OCSP_RESPONSE_it_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat} {b0 : BlockId}
    (hgv0 : (prog.fnStatics "OCSP_RESPONSE_it" ++ prog.globalEnv).lookup "local_it" = some (b0, (.const_ (.typedef "ASN1_ITEM" (.structTy "ASN1_ITEM_st"))))) :
    PCMBodyValid prog cfg ext n "OCSP_RESPONSE_it" OpenSSL.CryptoOcsp.OcspAsn.sourceTU_fn_OCSP_RESPONSE_it (OCSP_RESPONSE_it_inferred_spec prog.tags b0) := by
  pcm_enter
  pcm_run

end

section

open C99 Machine C99.Sem C99.Spec C99.Proof C99.Logic SepLogic SepLogic.PCM

/-- `OCSP_REVOKEDINFO_it`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
The postcondition is weak: it says only that the result is canonical and does not hand the
footprint back. -/
def OCSP_REVOKEDINFO_it_inferred_spec (_tags : TypeEnv) (_b0 : BlockId) : PCMFnSpec where
  paramTys := OpenSSL.CryptoOcsp.OcspAsn.sourceTU_fn_OCSP_REVOKEDINFO_it.params.map (·.ty)
  retTy := OpenSSL.CryptoOcsp.OcspAsn.sourceTU_fn_OCSP_REVOKEDINFO_it.retTy
  pre := fun _ args =>
    ⌜args = []⌝
  post := fun _ _ rv => ⌜PCMRetCanon OpenSSL.CryptoOcsp.OcspAsn.sourceTU_fn_OCSP_REVOKEDINFO_it.retTy rv⌝

theorem OCSP_REVOKEDINFO_it_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat} {b0 : BlockId}
    (hgv0 : (prog.fnStatics "OCSP_REVOKEDINFO_it" ++ prog.globalEnv).lookup "local_it" = some (b0, (.const_ (.typedef "ASN1_ITEM" (.structTy "ASN1_ITEM_st"))))) :
    PCMBodyValid prog cfg ext n "OCSP_REVOKEDINFO_it" OpenSSL.CryptoOcsp.OcspAsn.sourceTU_fn_OCSP_REVOKEDINFO_it (OCSP_REVOKEDINFO_it_inferred_spec prog.tags b0) := by
  pcm_enter
  pcm_run

end

section

open C99 Machine C99.Sem C99.Spec C99.Proof C99.Logic SepLogic SepLogic.PCM

/-- `OCSP_SERVICELOC_it`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
The postcondition is weak: it says only that the result is canonical and does not hand the
footprint back. -/
def OCSP_SERVICELOC_it_inferred_spec (_tags : TypeEnv) (_b0 : BlockId) : PCMFnSpec where
  paramTys := OpenSSL.CryptoOcsp.OcspAsn.sourceTU_fn_OCSP_SERVICELOC_it.params.map (·.ty)
  retTy := OpenSSL.CryptoOcsp.OcspAsn.sourceTU_fn_OCSP_SERVICELOC_it.retTy
  pre := fun _ args =>
    ⌜args = []⌝
  post := fun _ _ rv => ⌜PCMRetCanon OpenSSL.CryptoOcsp.OcspAsn.sourceTU_fn_OCSP_SERVICELOC_it.retTy rv⌝

theorem OCSP_SERVICELOC_it_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat} {b0 : BlockId}
    (hgv0 : (prog.fnStatics "OCSP_SERVICELOC_it" ++ prog.globalEnv).lookup "local_it" = some (b0, (.const_ (.typedef "ASN1_ITEM" (.structTy "ASN1_ITEM_st"))))) :
    PCMBodyValid prog cfg ext n "OCSP_SERVICELOC_it" OpenSSL.CryptoOcsp.OcspAsn.sourceTU_fn_OCSP_SERVICELOC_it (OCSP_SERVICELOC_it_inferred_spec prog.tags b0) := by
  pcm_enter
  pcm_run

end

section

open C99 Machine C99.Sem C99.Spec C99.Proof C99.Logic SepLogic SepLogic.PCM

/-- `OCSP_SIGNATURE_it`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
The postcondition is weak: it says only that the result is canonical and does not hand the
footprint back. -/
def OCSP_SIGNATURE_it_inferred_spec (_tags : TypeEnv) (_b0 : BlockId) : PCMFnSpec where
  paramTys := OpenSSL.CryptoOcsp.OcspAsn.sourceTU_fn_OCSP_SIGNATURE_it.params.map (·.ty)
  retTy := OpenSSL.CryptoOcsp.OcspAsn.sourceTU_fn_OCSP_SIGNATURE_it.retTy
  pre := fun _ args =>
    ⌜args = []⌝
  post := fun _ _ rv => ⌜PCMRetCanon OpenSSL.CryptoOcsp.OcspAsn.sourceTU_fn_OCSP_SIGNATURE_it.retTy rv⌝

theorem OCSP_SIGNATURE_it_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat} {b0 : BlockId}
    (hgv0 : (prog.fnStatics "OCSP_SIGNATURE_it" ++ prog.globalEnv).lookup "local_it" = some (b0, (.const_ (.typedef "ASN1_ITEM" (.structTy "ASN1_ITEM_st"))))) :
    PCMBodyValid prog cfg ext n "OCSP_SIGNATURE_it" OpenSSL.CryptoOcsp.OcspAsn.sourceTU_fn_OCSP_SIGNATURE_it (OCSP_SIGNATURE_it_inferred_spec prog.tags b0) := by
  pcm_enter
  pcm_run

end

section

open C99 Machine C99.Sem C99.Spec C99.Proof C99.Logic SepLogic SepLogic.PCM

/-- `OCSP_SINGLERESP_it`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
The postcondition is weak: it says only that the result is canonical and does not hand the
footprint back. -/
def OCSP_SINGLERESP_it_inferred_spec (_tags : TypeEnv) (_b0 : BlockId) : PCMFnSpec where
  paramTys := OpenSSL.CryptoOcsp.OcspAsn.sourceTU_fn_OCSP_SINGLERESP_it.params.map (·.ty)
  retTy := OpenSSL.CryptoOcsp.OcspAsn.sourceTU_fn_OCSP_SINGLERESP_it.retTy
  pre := fun _ args =>
    ⌜args = []⌝
  post := fun _ _ rv => ⌜PCMRetCanon OpenSSL.CryptoOcsp.OcspAsn.sourceTU_fn_OCSP_SINGLERESP_it.retTy rv⌝

theorem OCSP_SINGLERESP_it_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat} {b0 : BlockId}
    (hgv0 : (prog.fnStatics "OCSP_SINGLERESP_it" ++ prog.globalEnv).lookup "local_it" = some (b0, (.const_ (.typedef "ASN1_ITEM" (.structTy "ASN1_ITEM_st"))))) :
    PCMBodyValid prog cfg ext n "OCSP_SINGLERESP_it" OpenSSL.CryptoOcsp.OcspAsn.sourceTU_fn_OCSP_SINGLERESP_it (OCSP_SINGLERESP_it_inferred_spec prog.tags b0) := by
  pcm_enter
  pcm_run

end

end OpenSSL.Proof.Inferred.CryptoOcspOcspAsn
