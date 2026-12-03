import OpenSSL.Code.crypto.x509.«v3_timespec.c»
import SepLogic.PCM.AutoSegment

/-!
# `crypto/x509/v3_timespec.c`: bodies proved under an inferred footprint

`OSSL_DAY_TIME_BAND_it`, `OSSL_DAY_TIME_it`, `OSSL_NAMED_DAY_it`, `OSSL_TIME_PERIOD_it`,
`OSSL_TIME_SPEC_ABSOLUTE_it`, `OSSL_TIME_SPEC_DAY_it`, `OSSL_TIME_SPEC_MONTH_it`,
`OSSL_TIME_SPEC_TIME_it`, `OSSL_TIME_SPEC_WEEKS_it`, `OSSL_TIME_SPEC_X_DAY_OF_it`,
`OSSL_TIME_SPEC_it`, `ossl_check_const_OSSL_DAY_TIME_BAND_sk_type`,
`ossl_check_const_OSSL_TIME_PERIOD_sk_type`.

Each specification and proof below is the output of `pcm_infer_fn` (`SepLogic.PCM.AutoInfer`)
on the function, as printed. The specification owns the cells the body touches and assumes
every pointer it dereferences valid and the cells disjoint, as its docstring says; the struct
layouts it uses are hypotheses. The proof is `pcm_run`.

These theorems are statements about the bodies in the PCM logic and are not conjuncts of the
project's safety goal (`OpenSSL/Safety.lean`).
-/

set_option maxRecDepth 100000
set_option maxHeartbeats 2000000

namespace OpenSSL.Proof.Inferred.CryptoX509V3Timespec

section

open C99 Machine C99.Sem C99.Spec C99.Proof C99.Logic SepLogic SepLogic.PCM

/-- `OSSL_DAY_TIME_BAND_it`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
The postcondition is weak: it says only that the result is canonical and does not hand the
footprint back. -/
def OSSL_DAY_TIME_BAND_it_inferred_spec (_tags : TypeEnv) (_b0 : BlockId) : PCMFnSpec where
  paramTys := OpenSSL.CryptoX509.V3Timespec.sourceTU_fn_OSSL_DAY_TIME_BAND_it.params.map (·.ty)
  retTy := OpenSSL.CryptoX509.V3Timespec.sourceTU_fn_OSSL_DAY_TIME_BAND_it.retTy
  pre := fun _ args =>
    ⌜args = []⌝
  post := fun _ _ rv => ⌜PCMRetCanon OpenSSL.CryptoX509.V3Timespec.sourceTU_fn_OSSL_DAY_TIME_BAND_it.retTy rv⌝

theorem OSSL_DAY_TIME_BAND_it_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat} {b0 : BlockId}
    (hgv0 : (prog.fnStatics "OSSL_DAY_TIME_BAND_it" ++ prog.globalEnv).lookup "local_it" = some (b0, (.const_ (.typedef "ASN1_ITEM" (.structTy "ASN1_ITEM_st"))))) :
    PCMBodyValid prog cfg ext n "OSSL_DAY_TIME_BAND_it" OpenSSL.CryptoX509.V3Timespec.sourceTU_fn_OSSL_DAY_TIME_BAND_it (OSSL_DAY_TIME_BAND_it_inferred_spec prog.tags b0) := by
  pcm_enter
  pcm_run

end

section

open C99 Machine C99.Sem C99.Spec C99.Proof C99.Logic SepLogic SepLogic.PCM

/-- `OSSL_DAY_TIME_it`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
The postcondition is weak: it says only that the result is canonical and does not hand the
footprint back. -/
def OSSL_DAY_TIME_it_inferred_spec (_tags : TypeEnv) (_b0 : BlockId) : PCMFnSpec where
  paramTys := OpenSSL.CryptoX509.V3Timespec.sourceTU_fn_OSSL_DAY_TIME_it.params.map (·.ty)
  retTy := OpenSSL.CryptoX509.V3Timespec.sourceTU_fn_OSSL_DAY_TIME_it.retTy
  pre := fun _ args =>
    ⌜args = []⌝
  post := fun _ _ rv => ⌜PCMRetCanon OpenSSL.CryptoX509.V3Timespec.sourceTU_fn_OSSL_DAY_TIME_it.retTy rv⌝

theorem OSSL_DAY_TIME_it_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat} {b0 : BlockId}
    (hgv0 : (prog.fnStatics "OSSL_DAY_TIME_it" ++ prog.globalEnv).lookup "local_it" = some (b0, (.const_ (.typedef "ASN1_ITEM" (.structTy "ASN1_ITEM_st"))))) :
    PCMBodyValid prog cfg ext n "OSSL_DAY_TIME_it" OpenSSL.CryptoX509.V3Timespec.sourceTU_fn_OSSL_DAY_TIME_it (OSSL_DAY_TIME_it_inferred_spec prog.tags b0) := by
  pcm_enter
  pcm_run

end

section

open C99 Machine C99.Sem C99.Spec C99.Proof C99.Logic SepLogic SepLogic.PCM

/-- `OSSL_NAMED_DAY_it`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
The postcondition is weak: it says only that the result is canonical and does not hand the
footprint back. -/
def OSSL_NAMED_DAY_it_inferred_spec (_tags : TypeEnv) (_b0 : BlockId) : PCMFnSpec where
  paramTys := OpenSSL.CryptoX509.V3Timespec.sourceTU_fn_OSSL_NAMED_DAY_it.params.map (·.ty)
  retTy := OpenSSL.CryptoX509.V3Timespec.sourceTU_fn_OSSL_NAMED_DAY_it.retTy
  pre := fun _ args =>
    ⌜args = []⌝
  post := fun _ _ rv => ⌜PCMRetCanon OpenSSL.CryptoX509.V3Timespec.sourceTU_fn_OSSL_NAMED_DAY_it.retTy rv⌝

theorem OSSL_NAMED_DAY_it_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat} {b0 : BlockId}
    (hgv0 : (prog.fnStatics "OSSL_NAMED_DAY_it" ++ prog.globalEnv).lookup "local_it" = some (b0, (.const_ (.typedef "ASN1_ITEM" (.structTy "ASN1_ITEM_st"))))) :
    PCMBodyValid prog cfg ext n "OSSL_NAMED_DAY_it" OpenSSL.CryptoX509.V3Timespec.sourceTU_fn_OSSL_NAMED_DAY_it (OSSL_NAMED_DAY_it_inferred_spec prog.tags b0) := by
  pcm_enter
  pcm_run

end

section

open C99 Machine C99.Sem C99.Spec C99.Proof C99.Logic SepLogic SepLogic.PCM

/-- `OSSL_TIME_PERIOD_it`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
The postcondition is weak: it says only that the result is canonical and does not hand the
footprint back. -/
def OSSL_TIME_PERIOD_it_inferred_spec (_tags : TypeEnv) (_b0 : BlockId) : PCMFnSpec where
  paramTys := OpenSSL.CryptoX509.V3Timespec.sourceTU_fn_OSSL_TIME_PERIOD_it.params.map (·.ty)
  retTy := OpenSSL.CryptoX509.V3Timespec.sourceTU_fn_OSSL_TIME_PERIOD_it.retTy
  pre := fun _ args =>
    ⌜args = []⌝
  post := fun _ _ rv => ⌜PCMRetCanon OpenSSL.CryptoX509.V3Timespec.sourceTU_fn_OSSL_TIME_PERIOD_it.retTy rv⌝

theorem OSSL_TIME_PERIOD_it_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat} {b0 : BlockId}
    (hgv0 : (prog.fnStatics "OSSL_TIME_PERIOD_it" ++ prog.globalEnv).lookup "local_it" = some (b0, (.const_ (.typedef "ASN1_ITEM" (.structTy "ASN1_ITEM_st"))))) :
    PCMBodyValid prog cfg ext n "OSSL_TIME_PERIOD_it" OpenSSL.CryptoX509.V3Timespec.sourceTU_fn_OSSL_TIME_PERIOD_it (OSSL_TIME_PERIOD_it_inferred_spec prog.tags b0) := by
  pcm_enter
  pcm_run

end

section

open C99 Machine C99.Sem C99.Spec C99.Proof C99.Logic SepLogic SepLogic.PCM

/-- `OSSL_TIME_SPEC_ABSOLUTE_it`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
The postcondition is weak: it says only that the result is canonical and does not hand the
footprint back. -/
def OSSL_TIME_SPEC_ABSOLUTE_it_inferred_spec (_tags : TypeEnv) (_b0 : BlockId) : PCMFnSpec where
  paramTys := OpenSSL.CryptoX509.V3Timespec.sourceTU_fn_OSSL_TIME_SPEC_ABSOLUTE_it.params.map (·.ty)
  retTy := OpenSSL.CryptoX509.V3Timespec.sourceTU_fn_OSSL_TIME_SPEC_ABSOLUTE_it.retTy
  pre := fun _ args =>
    ⌜args = []⌝
  post := fun _ _ rv => ⌜PCMRetCanon OpenSSL.CryptoX509.V3Timespec.sourceTU_fn_OSSL_TIME_SPEC_ABSOLUTE_it.retTy rv⌝

theorem OSSL_TIME_SPEC_ABSOLUTE_it_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat} {b0 : BlockId}
    (hgv0 : (prog.fnStatics "OSSL_TIME_SPEC_ABSOLUTE_it" ++ prog.globalEnv).lookup "local_it" = some (b0, (.const_ (.typedef "ASN1_ITEM" (.structTy "ASN1_ITEM_st"))))) :
    PCMBodyValid prog cfg ext n "OSSL_TIME_SPEC_ABSOLUTE_it" OpenSSL.CryptoX509.V3Timespec.sourceTU_fn_OSSL_TIME_SPEC_ABSOLUTE_it (OSSL_TIME_SPEC_ABSOLUTE_it_inferred_spec prog.tags b0) := by
  pcm_enter
  pcm_run

end

section

open C99 Machine C99.Sem C99.Spec C99.Proof C99.Logic SepLogic SepLogic.PCM

/-- `OSSL_TIME_SPEC_DAY_it`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
The postcondition is weak: it says only that the result is canonical and does not hand the
footprint back. -/
def OSSL_TIME_SPEC_DAY_it_inferred_spec (_tags : TypeEnv) (_b0 : BlockId) : PCMFnSpec where
  paramTys := OpenSSL.CryptoX509.V3Timespec.sourceTU_fn_OSSL_TIME_SPEC_DAY_it.params.map (·.ty)
  retTy := OpenSSL.CryptoX509.V3Timespec.sourceTU_fn_OSSL_TIME_SPEC_DAY_it.retTy
  pre := fun _ args =>
    ⌜args = []⌝
  post := fun _ _ rv => ⌜PCMRetCanon OpenSSL.CryptoX509.V3Timespec.sourceTU_fn_OSSL_TIME_SPEC_DAY_it.retTy rv⌝

theorem OSSL_TIME_SPEC_DAY_it_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat} {b0 : BlockId}
    (hgv0 : (prog.fnStatics "OSSL_TIME_SPEC_DAY_it" ++ prog.globalEnv).lookup "local_it" = some (b0, (.const_ (.typedef "ASN1_ITEM" (.structTy "ASN1_ITEM_st"))))) :
    PCMBodyValid prog cfg ext n "OSSL_TIME_SPEC_DAY_it" OpenSSL.CryptoX509.V3Timespec.sourceTU_fn_OSSL_TIME_SPEC_DAY_it (OSSL_TIME_SPEC_DAY_it_inferred_spec prog.tags b0) := by
  pcm_enter
  pcm_run

end

section

open C99 Machine C99.Sem C99.Spec C99.Proof C99.Logic SepLogic SepLogic.PCM

/-- `OSSL_TIME_SPEC_MONTH_it`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
The postcondition is weak: it says only that the result is canonical and does not hand the
footprint back. -/
def OSSL_TIME_SPEC_MONTH_it_inferred_spec (_tags : TypeEnv) (_b0 : BlockId) : PCMFnSpec where
  paramTys := OpenSSL.CryptoX509.V3Timespec.sourceTU_fn_OSSL_TIME_SPEC_MONTH_it.params.map (·.ty)
  retTy := OpenSSL.CryptoX509.V3Timespec.sourceTU_fn_OSSL_TIME_SPEC_MONTH_it.retTy
  pre := fun _ args =>
    ⌜args = []⌝
  post := fun _ _ rv => ⌜PCMRetCanon OpenSSL.CryptoX509.V3Timespec.sourceTU_fn_OSSL_TIME_SPEC_MONTH_it.retTy rv⌝

theorem OSSL_TIME_SPEC_MONTH_it_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat} {b0 : BlockId}
    (hgv0 : (prog.fnStatics "OSSL_TIME_SPEC_MONTH_it" ++ prog.globalEnv).lookup "local_it" = some (b0, (.const_ (.typedef "ASN1_ITEM" (.structTy "ASN1_ITEM_st"))))) :
    PCMBodyValid prog cfg ext n "OSSL_TIME_SPEC_MONTH_it" OpenSSL.CryptoX509.V3Timespec.sourceTU_fn_OSSL_TIME_SPEC_MONTH_it (OSSL_TIME_SPEC_MONTH_it_inferred_spec prog.tags b0) := by
  pcm_enter
  pcm_run

end

section

open C99 Machine C99.Sem C99.Spec C99.Proof C99.Logic SepLogic SepLogic.PCM

/-- `OSSL_TIME_SPEC_TIME_it`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
The postcondition is weak: it says only that the result is canonical and does not hand the
footprint back. -/
def OSSL_TIME_SPEC_TIME_it_inferred_spec (_tags : TypeEnv) (_b0 : BlockId) : PCMFnSpec where
  paramTys := OpenSSL.CryptoX509.V3Timespec.sourceTU_fn_OSSL_TIME_SPEC_TIME_it.params.map (·.ty)
  retTy := OpenSSL.CryptoX509.V3Timespec.sourceTU_fn_OSSL_TIME_SPEC_TIME_it.retTy
  pre := fun _ args =>
    ⌜args = []⌝
  post := fun _ _ rv => ⌜PCMRetCanon OpenSSL.CryptoX509.V3Timespec.sourceTU_fn_OSSL_TIME_SPEC_TIME_it.retTy rv⌝

theorem OSSL_TIME_SPEC_TIME_it_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat} {b0 : BlockId}
    (hgv0 : (prog.fnStatics "OSSL_TIME_SPEC_TIME_it" ++ prog.globalEnv).lookup "local_it" = some (b0, (.const_ (.typedef "ASN1_ITEM" (.structTy "ASN1_ITEM_st"))))) :
    PCMBodyValid prog cfg ext n "OSSL_TIME_SPEC_TIME_it" OpenSSL.CryptoX509.V3Timespec.sourceTU_fn_OSSL_TIME_SPEC_TIME_it (OSSL_TIME_SPEC_TIME_it_inferred_spec prog.tags b0) := by
  pcm_enter
  pcm_run

end

section

open C99 Machine C99.Sem C99.Spec C99.Proof C99.Logic SepLogic SepLogic.PCM

/-- `OSSL_TIME_SPEC_WEEKS_it`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
The postcondition is weak: it says only that the result is canonical and does not hand the
footprint back. -/
def OSSL_TIME_SPEC_WEEKS_it_inferred_spec (_tags : TypeEnv) (_b0 : BlockId) : PCMFnSpec where
  paramTys := OpenSSL.CryptoX509.V3Timespec.sourceTU_fn_OSSL_TIME_SPEC_WEEKS_it.params.map (·.ty)
  retTy := OpenSSL.CryptoX509.V3Timespec.sourceTU_fn_OSSL_TIME_SPEC_WEEKS_it.retTy
  pre := fun _ args =>
    ⌜args = []⌝
  post := fun _ _ rv => ⌜PCMRetCanon OpenSSL.CryptoX509.V3Timespec.sourceTU_fn_OSSL_TIME_SPEC_WEEKS_it.retTy rv⌝

theorem OSSL_TIME_SPEC_WEEKS_it_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat} {b0 : BlockId}
    (hgv0 : (prog.fnStatics "OSSL_TIME_SPEC_WEEKS_it" ++ prog.globalEnv).lookup "local_it" = some (b0, (.const_ (.typedef "ASN1_ITEM" (.structTy "ASN1_ITEM_st"))))) :
    PCMBodyValid prog cfg ext n "OSSL_TIME_SPEC_WEEKS_it" OpenSSL.CryptoX509.V3Timespec.sourceTU_fn_OSSL_TIME_SPEC_WEEKS_it (OSSL_TIME_SPEC_WEEKS_it_inferred_spec prog.tags b0) := by
  pcm_enter
  pcm_run

end

section

open C99 Machine C99.Sem C99.Spec C99.Proof C99.Logic SepLogic SepLogic.PCM

/-- `OSSL_TIME_SPEC_X_DAY_OF_it`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
The postcondition is weak: it says only that the result is canonical and does not hand the
footprint back. -/
def OSSL_TIME_SPEC_X_DAY_OF_it_inferred_spec (_tags : TypeEnv) (_b0 : BlockId) : PCMFnSpec where
  paramTys := OpenSSL.CryptoX509.V3Timespec.sourceTU_fn_OSSL_TIME_SPEC_X_DAY_OF_it.params.map (·.ty)
  retTy := OpenSSL.CryptoX509.V3Timespec.sourceTU_fn_OSSL_TIME_SPEC_X_DAY_OF_it.retTy
  pre := fun _ args =>
    ⌜args = []⌝
  post := fun _ _ rv => ⌜PCMRetCanon OpenSSL.CryptoX509.V3Timespec.sourceTU_fn_OSSL_TIME_SPEC_X_DAY_OF_it.retTy rv⌝

theorem OSSL_TIME_SPEC_X_DAY_OF_it_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat} {b0 : BlockId}
    (hgv0 : (prog.fnStatics "OSSL_TIME_SPEC_X_DAY_OF_it" ++ prog.globalEnv).lookup "local_it" = some (b0, (.const_ (.typedef "ASN1_ITEM" (.structTy "ASN1_ITEM_st"))))) :
    PCMBodyValid prog cfg ext n "OSSL_TIME_SPEC_X_DAY_OF_it" OpenSSL.CryptoX509.V3Timespec.sourceTU_fn_OSSL_TIME_SPEC_X_DAY_OF_it (OSSL_TIME_SPEC_X_DAY_OF_it_inferred_spec prog.tags b0) := by
  pcm_enter
  pcm_run

end

section

open C99 Machine C99.Sem C99.Spec C99.Proof C99.Logic SepLogic SepLogic.PCM

/-- `OSSL_TIME_SPEC_it`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
The postcondition is weak: it says only that the result is canonical and does not hand the
footprint back. -/
def OSSL_TIME_SPEC_it_inferred_spec (_tags : TypeEnv) (_b0 : BlockId) : PCMFnSpec where
  paramTys := OpenSSL.CryptoX509.V3Timespec.sourceTU_fn_OSSL_TIME_SPEC_it.params.map (·.ty)
  retTy := OpenSSL.CryptoX509.V3Timespec.sourceTU_fn_OSSL_TIME_SPEC_it.retTy
  pre := fun _ args =>
    ⌜args = []⌝
  post := fun _ _ rv => ⌜PCMRetCanon OpenSSL.CryptoX509.V3Timespec.sourceTU_fn_OSSL_TIME_SPEC_it.retTy rv⌝

theorem OSSL_TIME_SPEC_it_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat} {b0 : BlockId}
    (hgv0 : (prog.fnStatics "OSSL_TIME_SPEC_it" ++ prog.globalEnv).lookup "local_it" = some (b0, (.const_ (.typedef "ASN1_ITEM" (.structTy "ASN1_ITEM_st"))))) :
    PCMBodyValid prog cfg ext n "OSSL_TIME_SPEC_it" OpenSSL.CryptoX509.V3Timespec.sourceTU_fn_OSSL_TIME_SPEC_it (OSSL_TIME_SPEC_it_inferred_spec prog.tags b0) := by
  pcm_enter
  pcm_run

end

section

open C99 Machine C99.Sem C99.Spec C99.Proof C99.Logic SepLogic SepLogic.PCM

/-- `ossl_check_const_OSSL_DAY_TIME_BAND_sk_type`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
The postcondition is weak: it says only that the result is canonical and does not hand the
footprint back. -/
def ossl_check_const_OSSL_DAY_TIME_BAND_sk_type_inferred_spec (_tags : TypeEnv) : PCMFnSpec where
  paramTys := OpenSSL.CryptoX509.V3Timespec.sourceTU_fn_ossl_check_const_OSSL_DAY_TIME_BAND_sk_type.params.map (·.ty)
  retTy := OpenSSL.CryptoX509.V3Timespec.sourceTU_fn_ossl_check_const_OSSL_DAY_TIME_BAND_sk_type.retTy
  ghost := BlockId × Nat
  pre := fun g args =>
    ⌜args = [.ptr g.1 (Int64.ofInt (g.2 : Int))] ∧ g.2 < ptrDiffLimit⌝ ∗
    pemp
  post := fun _ _ rv => ⌜PCMRetCanon OpenSSL.CryptoX509.V3Timespec.sourceTU_fn_ossl_check_const_OSSL_DAY_TIME_BAND_sk_type.retTy rv⌝

theorem ossl_check_const_OSSL_DAY_TIME_BAND_sk_type_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat} :
    PCMBodyValid prog cfg ext n "ossl_check_const_OSSL_DAY_TIME_BAND_sk_type" OpenSSL.CryptoX509.V3Timespec.sourceTU_fn_ossl_check_const_OSSL_DAY_TIME_BAND_sk_type (ossl_check_const_OSSL_DAY_TIME_BAND_sk_type_inferred_spec prog.tags) := by
  pcm_enter
  rcases _g with ⟨b0, o0⟩
  have ⟨⟨heq, _hlim0⟩, _hSt⟩ := _hSt.elim_pure_sep_right
  dsimp only at heq _hSt _hlim0
  injection heq with _ha0 _
  subst _ha0
  pcm_run

end

section

open C99 Machine C99.Sem C99.Spec C99.Proof C99.Logic SepLogic SepLogic.PCM

/-- `ossl_check_const_OSSL_TIME_PERIOD_sk_type`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
The postcondition is weak: it says only that the result is canonical and does not hand the
footprint back. -/
def ossl_check_const_OSSL_TIME_PERIOD_sk_type_inferred_spec (_tags : TypeEnv) : PCMFnSpec where
  paramTys := OpenSSL.CryptoX509.V3Timespec.sourceTU_fn_ossl_check_const_OSSL_TIME_PERIOD_sk_type.params.map (·.ty)
  retTy := OpenSSL.CryptoX509.V3Timespec.sourceTU_fn_ossl_check_const_OSSL_TIME_PERIOD_sk_type.retTy
  ghost := BlockId × Nat
  pre := fun g args =>
    ⌜args = [.ptr g.1 (Int64.ofInt (g.2 : Int))] ∧ g.2 < ptrDiffLimit⌝ ∗
    pemp
  post := fun _ _ rv => ⌜PCMRetCanon OpenSSL.CryptoX509.V3Timespec.sourceTU_fn_ossl_check_const_OSSL_TIME_PERIOD_sk_type.retTy rv⌝

theorem ossl_check_const_OSSL_TIME_PERIOD_sk_type_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat} :
    PCMBodyValid prog cfg ext n "ossl_check_const_OSSL_TIME_PERIOD_sk_type" OpenSSL.CryptoX509.V3Timespec.sourceTU_fn_ossl_check_const_OSSL_TIME_PERIOD_sk_type (ossl_check_const_OSSL_TIME_PERIOD_sk_type_inferred_spec prog.tags) := by
  pcm_enter
  rcases _g with ⟨b0, o0⟩
  have ⟨⟨heq, _hlim0⟩, _hSt⟩ := _hSt.elim_pure_sep_right
  dsimp only at heq _hSt _hlim0
  injection heq with _ha0 _
  subst _ha0
  pcm_run

end

end OpenSSL.Proof.Inferred.CryptoX509V3Timespec
