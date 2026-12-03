import OpenSSL.Code.crypto.asn1.«tasn_typ.c»
import SepLogic.PCM.AutoSegment

/-!
# `crypto/asn1/tasn_typ.c`: bodies proved under an inferred footprint

`ASN1_ANY_it`, `ASN1_BIT_STRING_it`, `ASN1_BMPSTRING_it`, `ASN1_BOOLEAN_it`,
`ASN1_ENUMERATED_it`, `ASN1_FBOOLEAN_it`, `ASN1_GENERALIZEDTIME_it`, `ASN1_GENERALSTRING_it`,
`ASN1_IA5STRING_it`, `ASN1_INTEGER_it`, `ASN1_NULL_it`, `ASN1_OBJECT_it`,
`ASN1_OCTET_STRING_NDEF_it`, `ASN1_OCTET_STRING_it`, `ASN1_PRINTABLESTRING_it`,
`ASN1_PRINTABLE_it`, `ASN1_SEQUENCE_ANY_it`, `ASN1_SEQUENCE_it`, `ASN1_SET_ANY_it`,
`ASN1_T61STRING_it`, `ASN1_TBOOLEAN_it`, `ASN1_UNIVERSALSTRING_it`, `ASN1_UTCTIME_it`,
`ASN1_UTF8STRING_it`, `ASN1_VISIBLESTRING_it`, `DIRECTORYSTRING_it`, `DISPLAYTEXT_it`.

Each specification and proof below is the output of `pcm_infer_fn` (`SepLogic.PCM.AutoInfer`)
on the function, as printed. The specification owns the cells the body touches and assumes
every pointer it dereferences valid and the cells disjoint, as its docstring says; the struct
layouts it uses are hypotheses. The proof is `pcm_run`.

These theorems are statements about the bodies in the PCM logic and are not conjuncts of the
project's safety goal (`OpenSSL/Safety.lean`).
-/

set_option maxRecDepth 100000
set_option maxHeartbeats 2000000

namespace OpenSSL.Proof.Inferred.CryptoAsn1TasnTyp

section

open C99 Machine C99.Sem C99.Spec C99.Proof C99.Logic SepLogic SepLogic.PCM

/-- `ASN1_ANY_it`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
The postcondition is weak: it says only that the result is canonical and does not hand the
footprint back. -/
def ASN1_ANY_it_inferred_spec (_tags : TypeEnv) (_b0 : BlockId) : PCMFnSpec where
  paramTys := OpenSSL.CryptoAsn1.TasnTyp.sourceTU_fn_ASN1_ANY_it.params.map (·.ty)
  retTy := OpenSSL.CryptoAsn1.TasnTyp.sourceTU_fn_ASN1_ANY_it.retTy
  pre := fun _ args =>
    ⌜args = []⌝
  post := fun _ _ rv => ⌜PCMRetCanon OpenSSL.CryptoAsn1.TasnTyp.sourceTU_fn_ASN1_ANY_it.retTy rv⌝

theorem ASN1_ANY_it_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat} {b0 : BlockId}
    (hgv0 : (prog.fnStatics "ASN1_ANY_it" ++ prog.globalEnv).lookup "local_it" = some (b0, (.const_ (.typedef "ASN1_ITEM" (.structTy "ASN1_ITEM_st"))))) :
    PCMBodyValid prog cfg ext n "ASN1_ANY_it" OpenSSL.CryptoAsn1.TasnTyp.sourceTU_fn_ASN1_ANY_it (ASN1_ANY_it_inferred_spec prog.tags b0) := by
  pcm_enter
  pcm_run

end

section

open C99 Machine C99.Sem C99.Spec C99.Proof C99.Logic SepLogic SepLogic.PCM

/-- `ASN1_BIT_STRING_it`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
The postcondition is weak: it says only that the result is canonical and does not hand the
footprint back. -/
def ASN1_BIT_STRING_it_inferred_spec (_tags : TypeEnv) (_b0 : BlockId) : PCMFnSpec where
  paramTys := OpenSSL.CryptoAsn1.TasnTyp.sourceTU_fn_ASN1_BIT_STRING_it.params.map (·.ty)
  retTy := OpenSSL.CryptoAsn1.TasnTyp.sourceTU_fn_ASN1_BIT_STRING_it.retTy
  pre := fun _ args =>
    ⌜args = []⌝
  post := fun _ _ rv => ⌜PCMRetCanon OpenSSL.CryptoAsn1.TasnTyp.sourceTU_fn_ASN1_BIT_STRING_it.retTy rv⌝

theorem ASN1_BIT_STRING_it_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat} {b0 : BlockId}
    (hgv0 : (prog.fnStatics "ASN1_BIT_STRING_it" ++ prog.globalEnv).lookup "local_it" = some (b0, (.const_ (.typedef "ASN1_ITEM" (.structTy "ASN1_ITEM_st"))))) :
    PCMBodyValid prog cfg ext n "ASN1_BIT_STRING_it" OpenSSL.CryptoAsn1.TasnTyp.sourceTU_fn_ASN1_BIT_STRING_it (ASN1_BIT_STRING_it_inferred_spec prog.tags b0) := by
  pcm_enter
  pcm_run

end

section

open C99 Machine C99.Sem C99.Spec C99.Proof C99.Logic SepLogic SepLogic.PCM

/-- `ASN1_BMPSTRING_it`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
The postcondition is weak: it says only that the result is canonical and does not hand the
footprint back. -/
def ASN1_BMPSTRING_it_inferred_spec (_tags : TypeEnv) (_b0 : BlockId) : PCMFnSpec where
  paramTys := OpenSSL.CryptoAsn1.TasnTyp.sourceTU_fn_ASN1_BMPSTRING_it.params.map (·.ty)
  retTy := OpenSSL.CryptoAsn1.TasnTyp.sourceTU_fn_ASN1_BMPSTRING_it.retTy
  pre := fun _ args =>
    ⌜args = []⌝
  post := fun _ _ rv => ⌜PCMRetCanon OpenSSL.CryptoAsn1.TasnTyp.sourceTU_fn_ASN1_BMPSTRING_it.retTy rv⌝

theorem ASN1_BMPSTRING_it_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat} {b0 : BlockId}
    (hgv0 : (prog.fnStatics "ASN1_BMPSTRING_it" ++ prog.globalEnv).lookup "local_it" = some (b0, (.const_ (.typedef "ASN1_ITEM" (.structTy "ASN1_ITEM_st"))))) :
    PCMBodyValid prog cfg ext n "ASN1_BMPSTRING_it" OpenSSL.CryptoAsn1.TasnTyp.sourceTU_fn_ASN1_BMPSTRING_it (ASN1_BMPSTRING_it_inferred_spec prog.tags b0) := by
  pcm_enter
  pcm_run

end

section

open C99 Machine C99.Sem C99.Spec C99.Proof C99.Logic SepLogic SepLogic.PCM

/-- `ASN1_BOOLEAN_it`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
The postcondition is weak: it says only that the result is canonical and does not hand the
footprint back. -/
def ASN1_BOOLEAN_it_inferred_spec (_tags : TypeEnv) (_b0 : BlockId) : PCMFnSpec where
  paramTys := OpenSSL.CryptoAsn1.TasnTyp.sourceTU_fn_ASN1_BOOLEAN_it.params.map (·.ty)
  retTy := OpenSSL.CryptoAsn1.TasnTyp.sourceTU_fn_ASN1_BOOLEAN_it.retTy
  pre := fun _ args =>
    ⌜args = []⌝
  post := fun _ _ rv => ⌜PCMRetCanon OpenSSL.CryptoAsn1.TasnTyp.sourceTU_fn_ASN1_BOOLEAN_it.retTy rv⌝

theorem ASN1_BOOLEAN_it_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat} {b0 : BlockId}
    (hgv0 : (prog.fnStatics "ASN1_BOOLEAN_it" ++ prog.globalEnv).lookup "local_it" = some (b0, (.const_ (.typedef "ASN1_ITEM" (.structTy "ASN1_ITEM_st"))))) :
    PCMBodyValid prog cfg ext n "ASN1_BOOLEAN_it" OpenSSL.CryptoAsn1.TasnTyp.sourceTU_fn_ASN1_BOOLEAN_it (ASN1_BOOLEAN_it_inferred_spec prog.tags b0) := by
  pcm_enter
  pcm_run

end

section

open C99 Machine C99.Sem C99.Spec C99.Proof C99.Logic SepLogic SepLogic.PCM

/-- `ASN1_ENUMERATED_it`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
The postcondition is weak: it says only that the result is canonical and does not hand the
footprint back. -/
def ASN1_ENUMERATED_it_inferred_spec (_tags : TypeEnv) (_b0 : BlockId) : PCMFnSpec where
  paramTys := OpenSSL.CryptoAsn1.TasnTyp.sourceTU_fn_ASN1_ENUMERATED_it.params.map (·.ty)
  retTy := OpenSSL.CryptoAsn1.TasnTyp.sourceTU_fn_ASN1_ENUMERATED_it.retTy
  pre := fun _ args =>
    ⌜args = []⌝
  post := fun _ _ rv => ⌜PCMRetCanon OpenSSL.CryptoAsn1.TasnTyp.sourceTU_fn_ASN1_ENUMERATED_it.retTy rv⌝

theorem ASN1_ENUMERATED_it_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat} {b0 : BlockId}
    (hgv0 : (prog.fnStatics "ASN1_ENUMERATED_it" ++ prog.globalEnv).lookup "local_it" = some (b0, (.const_ (.typedef "ASN1_ITEM" (.structTy "ASN1_ITEM_st"))))) :
    PCMBodyValid prog cfg ext n "ASN1_ENUMERATED_it" OpenSSL.CryptoAsn1.TasnTyp.sourceTU_fn_ASN1_ENUMERATED_it (ASN1_ENUMERATED_it_inferred_spec prog.tags b0) := by
  pcm_enter
  pcm_run

end

section

open C99 Machine C99.Sem C99.Spec C99.Proof C99.Logic SepLogic SepLogic.PCM

/-- `ASN1_FBOOLEAN_it`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
The postcondition is weak: it says only that the result is canonical and does not hand the
footprint back. -/
def ASN1_FBOOLEAN_it_inferred_spec (_tags : TypeEnv) (_b0 : BlockId) : PCMFnSpec where
  paramTys := OpenSSL.CryptoAsn1.TasnTyp.sourceTU_fn_ASN1_FBOOLEAN_it.params.map (·.ty)
  retTy := OpenSSL.CryptoAsn1.TasnTyp.sourceTU_fn_ASN1_FBOOLEAN_it.retTy
  pre := fun _ args =>
    ⌜args = []⌝
  post := fun _ _ rv => ⌜PCMRetCanon OpenSSL.CryptoAsn1.TasnTyp.sourceTU_fn_ASN1_FBOOLEAN_it.retTy rv⌝

theorem ASN1_FBOOLEAN_it_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat} {b0 : BlockId}
    (hgv0 : (prog.fnStatics "ASN1_FBOOLEAN_it" ++ prog.globalEnv).lookup "local_it" = some (b0, (.const_ (.typedef "ASN1_ITEM" (.structTy "ASN1_ITEM_st"))))) :
    PCMBodyValid prog cfg ext n "ASN1_FBOOLEAN_it" OpenSSL.CryptoAsn1.TasnTyp.sourceTU_fn_ASN1_FBOOLEAN_it (ASN1_FBOOLEAN_it_inferred_spec prog.tags b0) := by
  pcm_enter
  pcm_run

end

section

open C99 Machine C99.Sem C99.Spec C99.Proof C99.Logic SepLogic SepLogic.PCM

/-- `ASN1_GENERALIZEDTIME_it`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
The postcondition is weak: it says only that the result is canonical and does not hand the
footprint back. -/
def ASN1_GENERALIZEDTIME_it_inferred_spec (_tags : TypeEnv) (_b0 : BlockId) : PCMFnSpec where
  paramTys := OpenSSL.CryptoAsn1.TasnTyp.sourceTU_fn_ASN1_GENERALIZEDTIME_it.params.map (·.ty)
  retTy := OpenSSL.CryptoAsn1.TasnTyp.sourceTU_fn_ASN1_GENERALIZEDTIME_it.retTy
  pre := fun _ args =>
    ⌜args = []⌝
  post := fun _ _ rv => ⌜PCMRetCanon OpenSSL.CryptoAsn1.TasnTyp.sourceTU_fn_ASN1_GENERALIZEDTIME_it.retTy rv⌝

theorem ASN1_GENERALIZEDTIME_it_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat} {b0 : BlockId}
    (hgv0 : (prog.fnStatics "ASN1_GENERALIZEDTIME_it" ++ prog.globalEnv).lookup "local_it" = some (b0, (.const_ (.typedef "ASN1_ITEM" (.structTy "ASN1_ITEM_st"))))) :
    PCMBodyValid prog cfg ext n "ASN1_GENERALIZEDTIME_it" OpenSSL.CryptoAsn1.TasnTyp.sourceTU_fn_ASN1_GENERALIZEDTIME_it (ASN1_GENERALIZEDTIME_it_inferred_spec prog.tags b0) := by
  pcm_enter
  pcm_run

end

section

open C99 Machine C99.Sem C99.Spec C99.Proof C99.Logic SepLogic SepLogic.PCM

/-- `ASN1_GENERALSTRING_it`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
The postcondition is weak: it says only that the result is canonical and does not hand the
footprint back. -/
def ASN1_GENERALSTRING_it_inferred_spec (_tags : TypeEnv) (_b0 : BlockId) : PCMFnSpec where
  paramTys := OpenSSL.CryptoAsn1.TasnTyp.sourceTU_fn_ASN1_GENERALSTRING_it.params.map (·.ty)
  retTy := OpenSSL.CryptoAsn1.TasnTyp.sourceTU_fn_ASN1_GENERALSTRING_it.retTy
  pre := fun _ args =>
    ⌜args = []⌝
  post := fun _ _ rv => ⌜PCMRetCanon OpenSSL.CryptoAsn1.TasnTyp.sourceTU_fn_ASN1_GENERALSTRING_it.retTy rv⌝

theorem ASN1_GENERALSTRING_it_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat} {b0 : BlockId}
    (hgv0 : (prog.fnStatics "ASN1_GENERALSTRING_it" ++ prog.globalEnv).lookup "local_it" = some (b0, (.const_ (.typedef "ASN1_ITEM" (.structTy "ASN1_ITEM_st"))))) :
    PCMBodyValid prog cfg ext n "ASN1_GENERALSTRING_it" OpenSSL.CryptoAsn1.TasnTyp.sourceTU_fn_ASN1_GENERALSTRING_it (ASN1_GENERALSTRING_it_inferred_spec prog.tags b0) := by
  pcm_enter
  pcm_run

end

section

open C99 Machine C99.Sem C99.Spec C99.Proof C99.Logic SepLogic SepLogic.PCM

/-- `ASN1_IA5STRING_it`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
The postcondition is weak: it says only that the result is canonical and does not hand the
footprint back. -/
def ASN1_IA5STRING_it_inferred_spec (_tags : TypeEnv) (_b0 : BlockId) : PCMFnSpec where
  paramTys := OpenSSL.CryptoAsn1.TasnTyp.sourceTU_fn_ASN1_IA5STRING_it.params.map (·.ty)
  retTy := OpenSSL.CryptoAsn1.TasnTyp.sourceTU_fn_ASN1_IA5STRING_it.retTy
  pre := fun _ args =>
    ⌜args = []⌝
  post := fun _ _ rv => ⌜PCMRetCanon OpenSSL.CryptoAsn1.TasnTyp.sourceTU_fn_ASN1_IA5STRING_it.retTy rv⌝

theorem ASN1_IA5STRING_it_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat} {b0 : BlockId}
    (hgv0 : (prog.fnStatics "ASN1_IA5STRING_it" ++ prog.globalEnv).lookup "local_it" = some (b0, (.const_ (.typedef "ASN1_ITEM" (.structTy "ASN1_ITEM_st"))))) :
    PCMBodyValid prog cfg ext n "ASN1_IA5STRING_it" OpenSSL.CryptoAsn1.TasnTyp.sourceTU_fn_ASN1_IA5STRING_it (ASN1_IA5STRING_it_inferred_spec prog.tags b0) := by
  pcm_enter
  pcm_run

end

section

open C99 Machine C99.Sem C99.Spec C99.Proof C99.Logic SepLogic SepLogic.PCM

/-- `ASN1_INTEGER_it`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
The postcondition is weak: it says only that the result is canonical and does not hand the
footprint back. -/
def ASN1_INTEGER_it_inferred_spec (_tags : TypeEnv) (_b0 : BlockId) : PCMFnSpec where
  paramTys := OpenSSL.CryptoAsn1.TasnTyp.sourceTU_fn_ASN1_INTEGER_it.params.map (·.ty)
  retTy := OpenSSL.CryptoAsn1.TasnTyp.sourceTU_fn_ASN1_INTEGER_it.retTy
  pre := fun _ args =>
    ⌜args = []⌝
  post := fun _ _ rv => ⌜PCMRetCanon OpenSSL.CryptoAsn1.TasnTyp.sourceTU_fn_ASN1_INTEGER_it.retTy rv⌝

theorem ASN1_INTEGER_it_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat} {b0 : BlockId}
    (hgv0 : (prog.fnStatics "ASN1_INTEGER_it" ++ prog.globalEnv).lookup "local_it" = some (b0, (.const_ (.typedef "ASN1_ITEM" (.structTy "ASN1_ITEM_st"))))) :
    PCMBodyValid prog cfg ext n "ASN1_INTEGER_it" OpenSSL.CryptoAsn1.TasnTyp.sourceTU_fn_ASN1_INTEGER_it (ASN1_INTEGER_it_inferred_spec prog.tags b0) := by
  pcm_enter
  pcm_run

end

section

open C99 Machine C99.Sem C99.Spec C99.Proof C99.Logic SepLogic SepLogic.PCM

/-- `ASN1_NULL_it`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
The postcondition is weak: it says only that the result is canonical and does not hand the
footprint back. -/
def ASN1_NULL_it_inferred_spec (_tags : TypeEnv) (_b0 : BlockId) : PCMFnSpec where
  paramTys := OpenSSL.CryptoAsn1.TasnTyp.sourceTU_fn_ASN1_NULL_it.params.map (·.ty)
  retTy := OpenSSL.CryptoAsn1.TasnTyp.sourceTU_fn_ASN1_NULL_it.retTy
  pre := fun _ args =>
    ⌜args = []⌝
  post := fun _ _ rv => ⌜PCMRetCanon OpenSSL.CryptoAsn1.TasnTyp.sourceTU_fn_ASN1_NULL_it.retTy rv⌝

theorem ASN1_NULL_it_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat} {b0 : BlockId}
    (hgv0 : (prog.fnStatics "ASN1_NULL_it" ++ prog.globalEnv).lookup "local_it" = some (b0, (.const_ (.typedef "ASN1_ITEM" (.structTy "ASN1_ITEM_st"))))) :
    PCMBodyValid prog cfg ext n "ASN1_NULL_it" OpenSSL.CryptoAsn1.TasnTyp.sourceTU_fn_ASN1_NULL_it (ASN1_NULL_it_inferred_spec prog.tags b0) := by
  pcm_enter
  pcm_run

end

section

open C99 Machine C99.Sem C99.Spec C99.Proof C99.Logic SepLogic SepLogic.PCM

/-- `ASN1_OBJECT_it`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
The postcondition is weak: it says only that the result is canonical and does not hand the
footprint back. -/
def ASN1_OBJECT_it_inferred_spec (_tags : TypeEnv) (_b0 : BlockId) : PCMFnSpec where
  paramTys := OpenSSL.CryptoAsn1.TasnTyp.sourceTU_fn_ASN1_OBJECT_it.params.map (·.ty)
  retTy := OpenSSL.CryptoAsn1.TasnTyp.sourceTU_fn_ASN1_OBJECT_it.retTy
  pre := fun _ args =>
    ⌜args = []⌝
  post := fun _ _ rv => ⌜PCMRetCanon OpenSSL.CryptoAsn1.TasnTyp.sourceTU_fn_ASN1_OBJECT_it.retTy rv⌝

theorem ASN1_OBJECT_it_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat} {b0 : BlockId}
    (hgv0 : (prog.fnStatics "ASN1_OBJECT_it" ++ prog.globalEnv).lookup "local_it" = some (b0, (.const_ (.typedef "ASN1_ITEM" (.structTy "ASN1_ITEM_st"))))) :
    PCMBodyValid prog cfg ext n "ASN1_OBJECT_it" OpenSSL.CryptoAsn1.TasnTyp.sourceTU_fn_ASN1_OBJECT_it (ASN1_OBJECT_it_inferred_spec prog.tags b0) := by
  pcm_enter
  pcm_run

end

section

open C99 Machine C99.Sem C99.Spec C99.Proof C99.Logic SepLogic SepLogic.PCM

/-- `ASN1_OCTET_STRING_NDEF_it`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
The postcondition is weak: it says only that the result is canonical and does not hand the
footprint back. -/
def ASN1_OCTET_STRING_NDEF_it_inferred_spec (_tags : TypeEnv) (_b0 : BlockId) : PCMFnSpec where
  paramTys := OpenSSL.CryptoAsn1.TasnTyp.sourceTU_fn_ASN1_OCTET_STRING_NDEF_it.params.map (·.ty)
  retTy := OpenSSL.CryptoAsn1.TasnTyp.sourceTU_fn_ASN1_OCTET_STRING_NDEF_it.retTy
  pre := fun _ args =>
    ⌜args = []⌝
  post := fun _ _ rv => ⌜PCMRetCanon OpenSSL.CryptoAsn1.TasnTyp.sourceTU_fn_ASN1_OCTET_STRING_NDEF_it.retTy rv⌝

theorem ASN1_OCTET_STRING_NDEF_it_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat} {b0 : BlockId}
    (hgv0 : (prog.fnStatics "ASN1_OCTET_STRING_NDEF_it" ++ prog.globalEnv).lookup "local_it" = some (b0, (.const_ (.typedef "ASN1_ITEM" (.structTy "ASN1_ITEM_st"))))) :
    PCMBodyValid prog cfg ext n "ASN1_OCTET_STRING_NDEF_it" OpenSSL.CryptoAsn1.TasnTyp.sourceTU_fn_ASN1_OCTET_STRING_NDEF_it (ASN1_OCTET_STRING_NDEF_it_inferred_spec prog.tags b0) := by
  pcm_enter
  pcm_run

end

section

open C99 Machine C99.Sem C99.Spec C99.Proof C99.Logic SepLogic SepLogic.PCM

/-- `ASN1_OCTET_STRING_it`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
The postcondition is weak: it says only that the result is canonical and does not hand the
footprint back. -/
def ASN1_OCTET_STRING_it_inferred_spec (_tags : TypeEnv) (_b0 : BlockId) : PCMFnSpec where
  paramTys := OpenSSL.CryptoAsn1.TasnTyp.sourceTU_fn_ASN1_OCTET_STRING_it.params.map (·.ty)
  retTy := OpenSSL.CryptoAsn1.TasnTyp.sourceTU_fn_ASN1_OCTET_STRING_it.retTy
  pre := fun _ args =>
    ⌜args = []⌝
  post := fun _ _ rv => ⌜PCMRetCanon OpenSSL.CryptoAsn1.TasnTyp.sourceTU_fn_ASN1_OCTET_STRING_it.retTy rv⌝

theorem ASN1_OCTET_STRING_it_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat} {b0 : BlockId}
    (hgv0 : (prog.fnStatics "ASN1_OCTET_STRING_it" ++ prog.globalEnv).lookup "local_it" = some (b0, (.const_ (.typedef "ASN1_ITEM" (.structTy "ASN1_ITEM_st"))))) :
    PCMBodyValid prog cfg ext n "ASN1_OCTET_STRING_it" OpenSSL.CryptoAsn1.TasnTyp.sourceTU_fn_ASN1_OCTET_STRING_it (ASN1_OCTET_STRING_it_inferred_spec prog.tags b0) := by
  pcm_enter
  pcm_run

end

section

open C99 Machine C99.Sem C99.Spec C99.Proof C99.Logic SepLogic SepLogic.PCM

/-- `ASN1_PRINTABLESTRING_it`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
The postcondition is weak: it says only that the result is canonical and does not hand the
footprint back. -/
def ASN1_PRINTABLESTRING_it_inferred_spec (_tags : TypeEnv) (_b0 : BlockId) : PCMFnSpec where
  paramTys := OpenSSL.CryptoAsn1.TasnTyp.sourceTU_fn_ASN1_PRINTABLESTRING_it.params.map (·.ty)
  retTy := OpenSSL.CryptoAsn1.TasnTyp.sourceTU_fn_ASN1_PRINTABLESTRING_it.retTy
  pre := fun _ args =>
    ⌜args = []⌝
  post := fun _ _ rv => ⌜PCMRetCanon OpenSSL.CryptoAsn1.TasnTyp.sourceTU_fn_ASN1_PRINTABLESTRING_it.retTy rv⌝

theorem ASN1_PRINTABLESTRING_it_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat} {b0 : BlockId}
    (hgv0 : (prog.fnStatics "ASN1_PRINTABLESTRING_it" ++ prog.globalEnv).lookup "local_it" = some (b0, (.const_ (.typedef "ASN1_ITEM" (.structTy "ASN1_ITEM_st"))))) :
    PCMBodyValid prog cfg ext n "ASN1_PRINTABLESTRING_it" OpenSSL.CryptoAsn1.TasnTyp.sourceTU_fn_ASN1_PRINTABLESTRING_it (ASN1_PRINTABLESTRING_it_inferred_spec prog.tags b0) := by
  pcm_enter
  pcm_run

end

section

open C99 Machine C99.Sem C99.Spec C99.Proof C99.Logic SepLogic SepLogic.PCM

/-- `ASN1_PRINTABLE_it`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
The postcondition is weak: it says only that the result is canonical and does not hand the
footprint back. -/
def ASN1_PRINTABLE_it_inferred_spec (_tags : TypeEnv) (_b0 : BlockId) : PCMFnSpec where
  paramTys := OpenSSL.CryptoAsn1.TasnTyp.sourceTU_fn_ASN1_PRINTABLE_it.params.map (·.ty)
  retTy := OpenSSL.CryptoAsn1.TasnTyp.sourceTU_fn_ASN1_PRINTABLE_it.retTy
  pre := fun _ args =>
    ⌜args = []⌝
  post := fun _ _ rv => ⌜PCMRetCanon OpenSSL.CryptoAsn1.TasnTyp.sourceTU_fn_ASN1_PRINTABLE_it.retTy rv⌝

theorem ASN1_PRINTABLE_it_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat} {b0 : BlockId}
    (hgv0 : (prog.fnStatics "ASN1_PRINTABLE_it" ++ prog.globalEnv).lookup "local_it" = some (b0, (.const_ (.typedef "ASN1_ITEM" (.structTy "ASN1_ITEM_st"))))) :
    PCMBodyValid prog cfg ext n "ASN1_PRINTABLE_it" OpenSSL.CryptoAsn1.TasnTyp.sourceTU_fn_ASN1_PRINTABLE_it (ASN1_PRINTABLE_it_inferred_spec prog.tags b0) := by
  pcm_enter
  pcm_run

end

section

open C99 Machine C99.Sem C99.Spec C99.Proof C99.Logic SepLogic SepLogic.PCM

/-- `ASN1_SEQUENCE_ANY_it`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
The postcondition is weak: it says only that the result is canonical and does not hand the
footprint back. -/
def ASN1_SEQUENCE_ANY_it_inferred_spec (_tags : TypeEnv) (_b0 : BlockId) : PCMFnSpec where
  paramTys := OpenSSL.CryptoAsn1.TasnTyp.sourceTU_fn_ASN1_SEQUENCE_ANY_it.params.map (·.ty)
  retTy := OpenSSL.CryptoAsn1.TasnTyp.sourceTU_fn_ASN1_SEQUENCE_ANY_it.retTy
  pre := fun _ args =>
    ⌜args = []⌝
  post := fun _ _ rv => ⌜PCMRetCanon OpenSSL.CryptoAsn1.TasnTyp.sourceTU_fn_ASN1_SEQUENCE_ANY_it.retTy rv⌝

theorem ASN1_SEQUENCE_ANY_it_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat} {b0 : BlockId}
    (hgv0 : (prog.fnStatics "ASN1_SEQUENCE_ANY_it" ++ prog.globalEnv).lookup "local_it" = some (b0, (.const_ (.typedef "ASN1_ITEM" (.structTy "ASN1_ITEM_st"))))) :
    PCMBodyValid prog cfg ext n "ASN1_SEQUENCE_ANY_it" OpenSSL.CryptoAsn1.TasnTyp.sourceTU_fn_ASN1_SEQUENCE_ANY_it (ASN1_SEQUENCE_ANY_it_inferred_spec prog.tags b0) := by
  pcm_enter
  pcm_run

end

section

open C99 Machine C99.Sem C99.Spec C99.Proof C99.Logic SepLogic SepLogic.PCM

/-- `ASN1_SEQUENCE_it`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
The postcondition is weak: it says only that the result is canonical and does not hand the
footprint back. -/
def ASN1_SEQUENCE_it_inferred_spec (_tags : TypeEnv) (_b0 : BlockId) : PCMFnSpec where
  paramTys := OpenSSL.CryptoAsn1.TasnTyp.sourceTU_fn_ASN1_SEQUENCE_it.params.map (·.ty)
  retTy := OpenSSL.CryptoAsn1.TasnTyp.sourceTU_fn_ASN1_SEQUENCE_it.retTy
  pre := fun _ args =>
    ⌜args = []⌝
  post := fun _ _ rv => ⌜PCMRetCanon OpenSSL.CryptoAsn1.TasnTyp.sourceTU_fn_ASN1_SEQUENCE_it.retTy rv⌝

theorem ASN1_SEQUENCE_it_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat} {b0 : BlockId}
    (hgv0 : (prog.fnStatics "ASN1_SEQUENCE_it" ++ prog.globalEnv).lookup "local_it" = some (b0, (.const_ (.typedef "ASN1_ITEM" (.structTy "ASN1_ITEM_st"))))) :
    PCMBodyValid prog cfg ext n "ASN1_SEQUENCE_it" OpenSSL.CryptoAsn1.TasnTyp.sourceTU_fn_ASN1_SEQUENCE_it (ASN1_SEQUENCE_it_inferred_spec prog.tags b0) := by
  pcm_enter
  pcm_run

end

section

open C99 Machine C99.Sem C99.Spec C99.Proof C99.Logic SepLogic SepLogic.PCM

/-- `ASN1_SET_ANY_it`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
The postcondition is weak: it says only that the result is canonical and does not hand the
footprint back. -/
def ASN1_SET_ANY_it_inferred_spec (_tags : TypeEnv) (_b0 : BlockId) : PCMFnSpec where
  paramTys := OpenSSL.CryptoAsn1.TasnTyp.sourceTU_fn_ASN1_SET_ANY_it.params.map (·.ty)
  retTy := OpenSSL.CryptoAsn1.TasnTyp.sourceTU_fn_ASN1_SET_ANY_it.retTy
  pre := fun _ args =>
    ⌜args = []⌝
  post := fun _ _ rv => ⌜PCMRetCanon OpenSSL.CryptoAsn1.TasnTyp.sourceTU_fn_ASN1_SET_ANY_it.retTy rv⌝

theorem ASN1_SET_ANY_it_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat} {b0 : BlockId}
    (hgv0 : (prog.fnStatics "ASN1_SET_ANY_it" ++ prog.globalEnv).lookup "local_it" = some (b0, (.const_ (.typedef "ASN1_ITEM" (.structTy "ASN1_ITEM_st"))))) :
    PCMBodyValid prog cfg ext n "ASN1_SET_ANY_it" OpenSSL.CryptoAsn1.TasnTyp.sourceTU_fn_ASN1_SET_ANY_it (ASN1_SET_ANY_it_inferred_spec prog.tags b0) := by
  pcm_enter
  pcm_run

end

section

open C99 Machine C99.Sem C99.Spec C99.Proof C99.Logic SepLogic SepLogic.PCM

/-- `ASN1_T61STRING_it`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
The postcondition is weak: it says only that the result is canonical and does not hand the
footprint back. -/
def ASN1_T61STRING_it_inferred_spec (_tags : TypeEnv) (_b0 : BlockId) : PCMFnSpec where
  paramTys := OpenSSL.CryptoAsn1.TasnTyp.sourceTU_fn_ASN1_T61STRING_it.params.map (·.ty)
  retTy := OpenSSL.CryptoAsn1.TasnTyp.sourceTU_fn_ASN1_T61STRING_it.retTy
  pre := fun _ args =>
    ⌜args = []⌝
  post := fun _ _ rv => ⌜PCMRetCanon OpenSSL.CryptoAsn1.TasnTyp.sourceTU_fn_ASN1_T61STRING_it.retTy rv⌝

theorem ASN1_T61STRING_it_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat} {b0 : BlockId}
    (hgv0 : (prog.fnStatics "ASN1_T61STRING_it" ++ prog.globalEnv).lookup "local_it" = some (b0, (.const_ (.typedef "ASN1_ITEM" (.structTy "ASN1_ITEM_st"))))) :
    PCMBodyValid prog cfg ext n "ASN1_T61STRING_it" OpenSSL.CryptoAsn1.TasnTyp.sourceTU_fn_ASN1_T61STRING_it (ASN1_T61STRING_it_inferred_spec prog.tags b0) := by
  pcm_enter
  pcm_run

end

section

open C99 Machine C99.Sem C99.Spec C99.Proof C99.Logic SepLogic SepLogic.PCM

/-- `ASN1_TBOOLEAN_it`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
The postcondition is weak: it says only that the result is canonical and does not hand the
footprint back. -/
def ASN1_TBOOLEAN_it_inferred_spec (_tags : TypeEnv) (_b0 : BlockId) : PCMFnSpec where
  paramTys := OpenSSL.CryptoAsn1.TasnTyp.sourceTU_fn_ASN1_TBOOLEAN_it.params.map (·.ty)
  retTy := OpenSSL.CryptoAsn1.TasnTyp.sourceTU_fn_ASN1_TBOOLEAN_it.retTy
  pre := fun _ args =>
    ⌜args = []⌝
  post := fun _ _ rv => ⌜PCMRetCanon OpenSSL.CryptoAsn1.TasnTyp.sourceTU_fn_ASN1_TBOOLEAN_it.retTy rv⌝

theorem ASN1_TBOOLEAN_it_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat} {b0 : BlockId}
    (hgv0 : (prog.fnStatics "ASN1_TBOOLEAN_it" ++ prog.globalEnv).lookup "local_it" = some (b0, (.const_ (.typedef "ASN1_ITEM" (.structTy "ASN1_ITEM_st"))))) :
    PCMBodyValid prog cfg ext n "ASN1_TBOOLEAN_it" OpenSSL.CryptoAsn1.TasnTyp.sourceTU_fn_ASN1_TBOOLEAN_it (ASN1_TBOOLEAN_it_inferred_spec prog.tags b0) := by
  pcm_enter
  pcm_run

end

section

open C99 Machine C99.Sem C99.Spec C99.Proof C99.Logic SepLogic SepLogic.PCM

/-- `ASN1_UNIVERSALSTRING_it`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
The postcondition is weak: it says only that the result is canonical and does not hand the
footprint back. -/
def ASN1_UNIVERSALSTRING_it_inferred_spec (_tags : TypeEnv) (_b0 : BlockId) : PCMFnSpec where
  paramTys := OpenSSL.CryptoAsn1.TasnTyp.sourceTU_fn_ASN1_UNIVERSALSTRING_it.params.map (·.ty)
  retTy := OpenSSL.CryptoAsn1.TasnTyp.sourceTU_fn_ASN1_UNIVERSALSTRING_it.retTy
  pre := fun _ args =>
    ⌜args = []⌝
  post := fun _ _ rv => ⌜PCMRetCanon OpenSSL.CryptoAsn1.TasnTyp.sourceTU_fn_ASN1_UNIVERSALSTRING_it.retTy rv⌝

theorem ASN1_UNIVERSALSTRING_it_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat} {b0 : BlockId}
    (hgv0 : (prog.fnStatics "ASN1_UNIVERSALSTRING_it" ++ prog.globalEnv).lookup "local_it" = some (b0, (.const_ (.typedef "ASN1_ITEM" (.structTy "ASN1_ITEM_st"))))) :
    PCMBodyValid prog cfg ext n "ASN1_UNIVERSALSTRING_it" OpenSSL.CryptoAsn1.TasnTyp.sourceTU_fn_ASN1_UNIVERSALSTRING_it (ASN1_UNIVERSALSTRING_it_inferred_spec prog.tags b0) := by
  pcm_enter
  pcm_run

end

section

open C99 Machine C99.Sem C99.Spec C99.Proof C99.Logic SepLogic SepLogic.PCM

/-- `ASN1_UTCTIME_it`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
The postcondition is weak: it says only that the result is canonical and does not hand the
footprint back. -/
def ASN1_UTCTIME_it_inferred_spec (_tags : TypeEnv) (_b0 : BlockId) : PCMFnSpec where
  paramTys := OpenSSL.CryptoAsn1.TasnTyp.sourceTU_fn_ASN1_UTCTIME_it.params.map (·.ty)
  retTy := OpenSSL.CryptoAsn1.TasnTyp.sourceTU_fn_ASN1_UTCTIME_it.retTy
  pre := fun _ args =>
    ⌜args = []⌝
  post := fun _ _ rv => ⌜PCMRetCanon OpenSSL.CryptoAsn1.TasnTyp.sourceTU_fn_ASN1_UTCTIME_it.retTy rv⌝

theorem ASN1_UTCTIME_it_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat} {b0 : BlockId}
    (hgv0 : (prog.fnStatics "ASN1_UTCTIME_it" ++ prog.globalEnv).lookup "local_it" = some (b0, (.const_ (.typedef "ASN1_ITEM" (.structTy "ASN1_ITEM_st"))))) :
    PCMBodyValid prog cfg ext n "ASN1_UTCTIME_it" OpenSSL.CryptoAsn1.TasnTyp.sourceTU_fn_ASN1_UTCTIME_it (ASN1_UTCTIME_it_inferred_spec prog.tags b0) := by
  pcm_enter
  pcm_run

end

section

open C99 Machine C99.Sem C99.Spec C99.Proof C99.Logic SepLogic SepLogic.PCM

/-- `ASN1_UTF8STRING_it`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
The postcondition is weak: it says only that the result is canonical and does not hand the
footprint back. -/
def ASN1_UTF8STRING_it_inferred_spec (_tags : TypeEnv) (_b0 : BlockId) : PCMFnSpec where
  paramTys := OpenSSL.CryptoAsn1.TasnTyp.sourceTU_fn_ASN1_UTF8STRING_it.params.map (·.ty)
  retTy := OpenSSL.CryptoAsn1.TasnTyp.sourceTU_fn_ASN1_UTF8STRING_it.retTy
  pre := fun _ args =>
    ⌜args = []⌝
  post := fun _ _ rv => ⌜PCMRetCanon OpenSSL.CryptoAsn1.TasnTyp.sourceTU_fn_ASN1_UTF8STRING_it.retTy rv⌝

theorem ASN1_UTF8STRING_it_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat} {b0 : BlockId}
    (hgv0 : (prog.fnStatics "ASN1_UTF8STRING_it" ++ prog.globalEnv).lookup "local_it" = some (b0, (.const_ (.typedef "ASN1_ITEM" (.structTy "ASN1_ITEM_st"))))) :
    PCMBodyValid prog cfg ext n "ASN1_UTF8STRING_it" OpenSSL.CryptoAsn1.TasnTyp.sourceTU_fn_ASN1_UTF8STRING_it (ASN1_UTF8STRING_it_inferred_spec prog.tags b0) := by
  pcm_enter
  pcm_run

end

section

open C99 Machine C99.Sem C99.Spec C99.Proof C99.Logic SepLogic SepLogic.PCM

/-- `ASN1_VISIBLESTRING_it`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
The postcondition is weak: it says only that the result is canonical and does not hand the
footprint back. -/
def ASN1_VISIBLESTRING_it_inferred_spec (_tags : TypeEnv) (_b0 : BlockId) : PCMFnSpec where
  paramTys := OpenSSL.CryptoAsn1.TasnTyp.sourceTU_fn_ASN1_VISIBLESTRING_it.params.map (·.ty)
  retTy := OpenSSL.CryptoAsn1.TasnTyp.sourceTU_fn_ASN1_VISIBLESTRING_it.retTy
  pre := fun _ args =>
    ⌜args = []⌝
  post := fun _ _ rv => ⌜PCMRetCanon OpenSSL.CryptoAsn1.TasnTyp.sourceTU_fn_ASN1_VISIBLESTRING_it.retTy rv⌝

theorem ASN1_VISIBLESTRING_it_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat} {b0 : BlockId}
    (hgv0 : (prog.fnStatics "ASN1_VISIBLESTRING_it" ++ prog.globalEnv).lookup "local_it" = some (b0, (.const_ (.typedef "ASN1_ITEM" (.structTy "ASN1_ITEM_st"))))) :
    PCMBodyValid prog cfg ext n "ASN1_VISIBLESTRING_it" OpenSSL.CryptoAsn1.TasnTyp.sourceTU_fn_ASN1_VISIBLESTRING_it (ASN1_VISIBLESTRING_it_inferred_spec prog.tags b0) := by
  pcm_enter
  pcm_run

end

section

open C99 Machine C99.Sem C99.Spec C99.Proof C99.Logic SepLogic SepLogic.PCM

/-- `DIRECTORYSTRING_it`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
The postcondition is weak: it says only that the result is canonical and does not hand the
footprint back. -/
def DIRECTORYSTRING_it_inferred_spec (_tags : TypeEnv) (_b0 : BlockId) : PCMFnSpec where
  paramTys := OpenSSL.CryptoAsn1.TasnTyp.sourceTU_fn_DIRECTORYSTRING_it.params.map (·.ty)
  retTy := OpenSSL.CryptoAsn1.TasnTyp.sourceTU_fn_DIRECTORYSTRING_it.retTy
  pre := fun _ args =>
    ⌜args = []⌝
  post := fun _ _ rv => ⌜PCMRetCanon OpenSSL.CryptoAsn1.TasnTyp.sourceTU_fn_DIRECTORYSTRING_it.retTy rv⌝

theorem DIRECTORYSTRING_it_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat} {b0 : BlockId}
    (hgv0 : (prog.fnStatics "DIRECTORYSTRING_it" ++ prog.globalEnv).lookup "local_it" = some (b0, (.const_ (.typedef "ASN1_ITEM" (.structTy "ASN1_ITEM_st"))))) :
    PCMBodyValid prog cfg ext n "DIRECTORYSTRING_it" OpenSSL.CryptoAsn1.TasnTyp.sourceTU_fn_DIRECTORYSTRING_it (DIRECTORYSTRING_it_inferred_spec prog.tags b0) := by
  pcm_enter
  pcm_run

end

section

open C99 Machine C99.Sem C99.Spec C99.Proof C99.Logic SepLogic SepLogic.PCM

/-- `DISPLAYTEXT_it`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
The postcondition is weak: it says only that the result is canonical and does not hand the
footprint back. -/
def DISPLAYTEXT_it_inferred_spec (_tags : TypeEnv) (_b0 : BlockId) : PCMFnSpec where
  paramTys := OpenSSL.CryptoAsn1.TasnTyp.sourceTU_fn_DISPLAYTEXT_it.params.map (·.ty)
  retTy := OpenSSL.CryptoAsn1.TasnTyp.sourceTU_fn_DISPLAYTEXT_it.retTy
  pre := fun _ args =>
    ⌜args = []⌝
  post := fun _ _ rv => ⌜PCMRetCanon OpenSSL.CryptoAsn1.TasnTyp.sourceTU_fn_DISPLAYTEXT_it.retTy rv⌝

theorem DISPLAYTEXT_it_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat} {b0 : BlockId}
    (hgv0 : (prog.fnStatics "DISPLAYTEXT_it" ++ prog.globalEnv).lookup "local_it" = some (b0, (.const_ (.typedef "ASN1_ITEM" (.structTy "ASN1_ITEM_st"))))) :
    PCMBodyValid prog cfg ext n "DISPLAYTEXT_it" OpenSSL.CryptoAsn1.TasnTyp.sourceTU_fn_DISPLAYTEXT_it (DISPLAYTEXT_it_inferred_spec prog.tags b0) := by
  pcm_enter
  pcm_run

end

end OpenSSL.Proof.Inferred.CryptoAsn1TasnTyp
