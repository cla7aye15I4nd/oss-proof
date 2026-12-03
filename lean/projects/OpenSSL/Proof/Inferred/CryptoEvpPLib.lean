import OpenSSL.Code.crypto.evp.«p_lib.c»
import SepLogic.PCM.AutoSegment

/-!
# `crypto/evp/p_lib.c`: bodies proved under an inferred footprint

`EVP_PKEY_get0`, `EVP_PKEY_get0_description`, `EVP_PKEY_get_id`,
`EVP_PKEY_get_security_category`, `EVP_PKEY_save_parameters`,
`ossl_check_X509_ATTRIBUTE_freefunc_type`, `ossl_check_X509_ATTRIBUTE_sk_type`.

Each specification and proof below is the output of `pcm_infer_fn` (`SepLogic.PCM.AutoInfer`)
on the function, as printed. The specification owns the cells the body touches and assumes
every pointer it dereferences valid and the cells disjoint, as its docstring says; the struct
layouts it uses are hypotheses. The proof is `pcm_run`.

These theorems are statements about the bodies in the PCM logic and are not conjuncts of the
project's safety goal (`OpenSSL/Safety.lean`).
-/

set_option maxRecDepth 100000
set_option maxHeartbeats 2000000

namespace OpenSSL.Proof.Inferred.CryptoEvpPLib

section

open C99 Machine C99.Sem C99.Spec C99.Proof C99.Logic SepLogic SepLogic.PCM

/-- `EVP_PKEY_get0`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
The postcondition says that the result is canonical and hands the footprint back: a cell
that is only read as it was, any other cell without its value. -/
def EVP_PKEY_get0_inferred_spec (tags : TypeEnv) : PCMFnSpec where
  paramTys := OpenSSL.CryptoEvp.PLib.sourceTU_fn_EVP_PKEY_get0.params.map (·.ty)
  retTy := OpenSSL.CryptoEvp.PLib.sourceTU_fn_EVP_PKEY_get0.retTy
  ghost := BlockId × Nat × Frac × Val × Val
  pre := fun g args =>
    ⌜args = [.ptr g.1 (Int64.ofInt (g.2.1 : Int))] ∧ g.2.1 + 80 < ptrDiffLimit⌝ ∗
    PointsTo tags g.1 (g.2.1 + 16) g.2.2.1 (.ptr .void) g.2.2.2.1 ∗
    PointsTo tags g.1 (g.2.1 + 80) g.2.2.1 (.ptr (.typedef "EVP_KEYMGMT" (.structTy "evp_keymgmt_st"))) g.2.2.2.2
  post := fun g _ rv =>
    ⌜PCMRetCanon OpenSSL.CryptoEvp.PLib.sourceTU_fn_EVP_PKEY_get0.retTy rv⌝ ∗
    PointsTo tags g.1 (g.2.1 + 16) g.2.2.1 (.ptr .void) g.2.2.2.1 ∗
    PointsTo tags g.1 (g.2.1 + 80) g.2.2.1 (.ptr (.typedef "EVP_KEYMGMT" (.structTy "evp_keymgmt_st"))) g.2.2.2.2

theorem EVP_PKEY_get0_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat}
    (hfl0 : fieldLayout? prog.tags (.structTy "evp_pkey_st") "keymgmt" = some (80, (.ptr (.typedef "EVP_KEYMGMT" (.structTy "evp_keymgmt_st")))))
    (hfl1 : fieldLayout? prog.tags (.structTy "evp_pkey_st") "pkey" = some (16, (.unionTy "legacy_pkey_st")))
    (hfl2 : fieldLayout? prog.tags (.unionTy "legacy_pkey_st") "ptr" = some (0, (.ptr .void))) :
    PCMBodyValid prog cfg ext n "EVP_PKEY_get0" OpenSSL.CryptoEvp.PLib.sourceTU_fn_EVP_PKEY_get0 (EVP_PKEY_get0_inferred_spec prog.tags) := by
  pcm_enter
  rcases _g with ⟨b0, o0, q, v1, v0⟩
  have ⟨⟨heq, _hlim0⟩, _hSt⟩ := _hSt.elim_pure_sep_right
  dsimp only at heq _hSt _hlim0
  injection heq with _ha0 _
  subst _ha0
  pcm_run

end

section

open C99 Machine C99.Sem C99.Spec C99.Proof C99.Logic SepLogic SepLogic.PCM

/-- `EVP_PKEY_get0_description`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
The postcondition says that the result is canonical and hands the footprint back: a cell
that is only read as it was, any other cell without its value. -/
def EVP_PKEY_get0_description_inferred_spec (tags : TypeEnv) : PCMFnSpec where
  paramTys := OpenSSL.CryptoEvp.PLib.sourceTU_fn_EVP_PKEY_get0_description.params.map (·.ty)
  retTy := OpenSSL.CryptoEvp.PLib.sourceTU_fn_EVP_PKEY_get0_description.retTy
  ghost := BlockId × Nat × BlockId × Nat × BlockId × Nat × Frac × Val × Val × Val × Val
  pre := fun g args =>
    ⌜args = [.ptr g.1 (Int64.ofInt (g.2.1 : Int))] ∧ g.2.1 + 88 < ptrDiffLimit ∧ g.2.2.2.1 + 24 < ptrDiffLimit ∧ g.2.2.2.2.2.1 + 24 < ptrDiffLimit⌝ ∗
    PointsTo tags g.1 (g.2.1 + 8) g.2.2.2.2.2.2.1 (.ptr (.const_ (.typedef "EVP_PKEY_ASN1_METHOD" (.structTy "evp_pkey_asn1_method_st")))) (.ptr g.2.2.1 (Int64.ofInt (g.2.2.2.1 : Int))) ∗
    PointsTo tags g.1 (g.2.1 + 16) g.2.2.2.2.2.2.1 (.ptr .void) g.2.2.2.2.2.2.2.1 ∗
    PointsTo tags g.1 (g.2.1 + 80) g.2.2.2.2.2.2.1 (.ptr (.typedef "EVP_KEYMGMT" (.structTy "evp_keymgmt_st"))) (.ptr g.2.2.2.2.1 (Int64.ofInt (g.2.2.2.2.2.1 : Int))) ∗
    PointsTo tags g.1 (g.2.1 + 88) g.2.2.2.2.2.2.1 (.ptr .void) g.2.2.2.2.2.2.2.2.1 ∗
    PointsTo tags g.2.2.1 (g.2.2.2.1 + 24) g.2.2.2.2.2.2.1 (.ptr (.int .i8)) g.2.2.2.2.2.2.2.2.2.1 ∗
    PointsTo tags g.2.2.2.2.1 (g.2.2.2.2.2.1 + 24) g.2.2.2.2.2.2.1 (.ptr (.const_ (.int .i8))) g.2.2.2.2.2.2.2.2.2.2
  post := fun g _ rv =>
    ⌜PCMRetCanon OpenSSL.CryptoEvp.PLib.sourceTU_fn_EVP_PKEY_get0_description.retTy rv⌝ ∗
    PointsTo tags g.1 (g.2.1 + 8) g.2.2.2.2.2.2.1 (.ptr (.const_ (.typedef "EVP_PKEY_ASN1_METHOD" (.structTy "evp_pkey_asn1_method_st")))) (.ptr g.2.2.1 (Int64.ofInt (g.2.2.2.1 : Int))) ∗
    PointsTo tags g.1 (g.2.1 + 16) g.2.2.2.2.2.2.1 (.ptr .void) g.2.2.2.2.2.2.2.1 ∗
    PointsTo tags g.1 (g.2.1 + 80) g.2.2.2.2.2.2.1 (.ptr (.typedef "EVP_KEYMGMT" (.structTy "evp_keymgmt_st"))) (.ptr g.2.2.2.2.1 (Int64.ofInt (g.2.2.2.2.2.1 : Int))) ∗
    PointsTo tags g.1 (g.2.1 + 88) g.2.2.2.2.2.2.1 (.ptr .void) g.2.2.2.2.2.2.2.2.1 ∗
    PointsTo tags g.2.2.1 (g.2.2.2.1 + 24) g.2.2.2.2.2.2.1 (.ptr (.int .i8)) g.2.2.2.2.2.2.2.2.2.1 ∗
    PointsTo tags g.2.2.2.2.1 (g.2.2.2.2.2.1 + 24) g.2.2.2.2.2.2.1 (.ptr (.const_ (.int .i8))) g.2.2.2.2.2.2.2.2.2.2

theorem EVP_PKEY_get0_description_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat}
    (hfl0 : fieldLayout? prog.tags (.structTy "evp_pkey_st") "pkey" = some (16, (.unionTy "legacy_pkey_st")))
    (hfl1 : fieldLayout? prog.tags (.unionTy "legacy_pkey_st") "ptr" = some (0, (.ptr .void)))
    (hfl2 : fieldLayout? prog.tags (.structTy "evp_pkey_st") "keydata" = some (88, (.ptr .void)))
    (hfl3 : fieldLayout? prog.tags (.structTy "evp_pkey_st") "keymgmt" = some (80, (.ptr (.typedef "EVP_KEYMGMT" (.structTy "evp_keymgmt_st")))))
    (hfl4 : fieldLayout? prog.tags (.structTy "evp_pkey_st") "ameth" = some (8, (.ptr (.const_ (.typedef "EVP_PKEY_ASN1_METHOD" (.structTy "evp_pkey_asn1_method_st"))))))
    (hfl5 : fieldLayout? prog.tags (.structTy "evp_pkey_asn1_method_st") "info" = some (24, (.ptr (.int .i8))))
    (hfl6 : fieldLayout? prog.tags (.structTy "evp_keymgmt_st") "description" = some (24, (.ptr (.const_ (.int .i8))))) :
    PCMBodyValid prog cfg ext n "EVP_PKEY_get0_description" OpenSSL.CryptoEvp.PLib.sourceTU_fn_EVP_PKEY_get0_description (EVP_PKEY_get0_description_inferred_spec prog.tags) := by
  pcm_enter
  rcases _g with ⟨b0, o0, b1, o1, b2, o2, q, v0, v1, v4, v5⟩
  have ⟨⟨heq, _hlim0, _hlim1, _hlim2⟩, _hSt⟩ := _hSt.elim_pure_sep_right
  dsimp only at heq _hSt _hlim0 _hlim1 _hlim2
  injection heq with _ha0 _
  subst _ha0
  pcm_run

end

section

open C99 Machine C99.Sem C99.Spec C99.Proof C99.Logic SepLogic SepLogic.PCM

/-- `EVP_PKEY_get_id`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
The postcondition says that the result is canonical and hands the footprint back: a cell
that is only read as it was, any other cell without its value. -/
def EVP_PKEY_get_id_inferred_spec (tags : TypeEnv) : PCMFnSpec where
  paramTys := OpenSSL.CryptoEvp.PLib.sourceTU_fn_EVP_PKEY_get_id.params.map (·.ty)
  retTy := OpenSSL.CryptoEvp.PLib.sourceTU_fn_EVP_PKEY_get_id.retTy
  ghost := BlockId × Nat × Frac × BitVec 32
  pre := fun g args =>
    ⌜args = [.ptr g.1 (Int64.ofInt (g.2.1 : Int))] ∧ g.2.1 < ptrDiffLimit⌝ ∗
    PointsTo tags g.1 (g.2.1 + 0) g.2.2.1 (.int .i32) (.int .i32 g.2.2.2)
  post := fun g _ rv =>
    ⌜PCMRetCanon OpenSSL.CryptoEvp.PLib.sourceTU_fn_EVP_PKEY_get_id.retTy rv⌝ ∗
    PointsTo tags g.1 (g.2.1 + 0) g.2.2.1 (.int .i32) (.int .i32 g.2.2.2)

theorem EVP_PKEY_get_id_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat}
    (hfl0 : fieldLayout? prog.tags (.structTy "evp_pkey_st") "type" = some (0, (.int .i32))) :
    PCMBodyValid prog cfg ext n "EVP_PKEY_get_id" OpenSSL.CryptoEvp.PLib.sourceTU_fn_EVP_PKEY_get_id (EVP_PKEY_get_id_inferred_spec prog.tags) := by
  pcm_enter
  rcases _g with ⟨b0, o0, q, v0⟩
  have ⟨⟨heq, _hlim0⟩, _hSt⟩ := _hSt.elim_pure_sep_right
  dsimp only at heq _hSt _hlim0
  injection heq with _ha0 _
  subst _ha0
  pcm_run

end

section

open C99 Machine C99.Sem C99.Spec C99.Proof C99.Logic SepLogic SepLogic.PCM

/-- `EVP_PKEY_get_security_category`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
The postcondition says that the result is canonical and hands the footprint back: a cell
that is only read as it was, any other cell without its value. -/
def EVP_PKEY_get_security_category_inferred_spec (tags : TypeEnv) : PCMFnSpec where
  paramTys := OpenSSL.CryptoEvp.PLib.sourceTU_fn_EVP_PKEY_get_security_category.params.map (·.ty)
  retTy := OpenSSL.CryptoEvp.PLib.sourceTU_fn_EVP_PKEY_get_security_category.retTy
  ghost := BlockId × Nat × Frac × BitVec 32
  pre := fun g args =>
    ⌜args = [.ptr g.1 (Int64.ofInt (g.2.1 : Int))] ∧ g.2.1 + 128 < ptrDiffLimit⌝ ∗
    PointsTo tags g.1 (g.2.1 + 128) g.2.2.1 (.int .i32) (.int .i32 g.2.2.2)
  post := fun g _ rv =>
    ⌜PCMRetCanon OpenSSL.CryptoEvp.PLib.sourceTU_fn_EVP_PKEY_get_security_category.retTy rv⌝ ∗
    PointsTo tags g.1 (g.2.1 + 128) g.2.2.1 (.int .i32) (.int .i32 g.2.2.2)

theorem EVP_PKEY_get_security_category_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat}
    (hfl0 : fieldLayout? prog.tags (.structTy "evp_pkey_st") "cache" = some (120, (.anonStruct [("bits", (.int .i32)), ("security_bits", (.int .i32)), ("security_category", (.int .i32)), ("size", (.int .i32))])))
    (hfl1 : fieldLayout? prog.tags (.anonStruct [("bits", (.int .i32)), ("security_bits", (.int .i32)), ("security_category", (.int .i32)), ("size", (.int .i32))]) "security_category" = some (8, (.int .i32))) :
    PCMBodyValid prog cfg ext n "EVP_PKEY_get_security_category" OpenSSL.CryptoEvp.PLib.sourceTU_fn_EVP_PKEY_get_security_category (EVP_PKEY_get_security_category_inferred_spec prog.tags) := by
  pcm_enter
  rcases _g with ⟨b0, o0, q, v0⟩
  have ⟨⟨heq, _hlim0⟩, _hSt⟩ := _hSt.elim_pure_sep_right
  dsimp only at heq _hSt _hlim0
  injection heq with _ha0 _
  subst _ha0
  pcm_run

end

section

open C99 Machine C99.Sem C99.Spec C99.Proof C99.Logic SepLogic SepLogic.PCM

/-- `EVP_PKEY_save_parameters`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
The postcondition says that the result is canonical and hands the footprint back: a cell
that is only read as it was, any other cell without its value. -/
def EVP_PKEY_save_parameters_inferred_spec (tags : TypeEnv) : PCMFnSpec where
  paramTys := OpenSSL.CryptoEvp.PLib.sourceTU_fn_EVP_PKEY_save_parameters.params.map (·.ty)
  retTy := OpenSSL.CryptoEvp.PLib.sourceTU_fn_EVP_PKEY_save_parameters.retTy
  ghost := BlockId × Nat × BitVec 32 × Frac × BitVec 32 × BitVec 32
  pre := fun g args =>
    ⌜args = [.ptr g.1 (Int64.ofInt (g.2.1 : Int)), .int .i32 g.2.2.1] ∧ g.2.1 + 56 < ptrDiffLimit⌝ ∗
    PointsTo tags g.1 (g.2.1 + 0) g.2.2.2.1 (.int .i32) (.int .i32 g.2.2.2.2.1) ∗
    PointsToRW tags g.1 (g.2.1 + 56) (.int .i32) (.int .i32 g.2.2.2.2.2)
  post := fun g _ rv =>
    ⌜PCMRetCanon OpenSSL.CryptoEvp.PLib.sourceTU_fn_EVP_PKEY_save_parameters.retTy rv⌝ ∗
    PointsTo tags g.1 (g.2.1 + 0) g.2.2.2.1 (.int .i32) (.int .i32 g.2.2.2.2.1) ∗
    PointsToAny tags g.1 (g.2.1 + 56) (.int .i32)

theorem EVP_PKEY_save_parameters_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat}
    (hfl0 : fieldLayout? prog.tags (.structTy "evp_pkey_st") "type" = some (0, (.int .i32)))
    (hfl1 : fieldLayout? prog.tags (.structTy "evp_pkey_st") "save_parameters" = some (56, (.int .i32))) :
    PCMBodyValid prog cfg ext n "EVP_PKEY_save_parameters" OpenSSL.CryptoEvp.PLib.sourceTU_fn_EVP_PKEY_save_parameters (EVP_PKEY_save_parameters_inferred_spec prog.tags) := by
  pcm_enter
  rcases _g with ⟨b0, o0, _x1, q, v0, v1⟩
  have ⟨⟨heq, _hlim0⟩, _hSt⟩ := _hSt.elim_pure_sep_right
  dsimp only at heq _hSt _hlim0
  injection heq with _ha0 heq
  injection heq with _ha1 _
  subst _ha0
  pcm_run

end

section

open C99 Machine C99.Sem C99.Spec C99.Proof C99.Logic SepLogic SepLogic.PCM

/-- `ossl_check_X509_ATTRIBUTE_freefunc_type`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
The postcondition is weak: it says only that the result is canonical and does not hand the
footprint back. -/
def ossl_check_X509_ATTRIBUTE_freefunc_type_inferred_spec (_tags : TypeEnv) : PCMFnSpec where
  paramTys := OpenSSL.CryptoEvp.PLib.sourceTU_fn_ossl_check_X509_ATTRIBUTE_freefunc_type.params.map (·.ty)
  retTy := OpenSSL.CryptoEvp.PLib.sourceTU_fn_ossl_check_X509_ATTRIBUTE_freefunc_type.retTy
  ghost := Val
  pre := fun g args =>
    ⌜args = [g]⌝
  post := fun _ _ rv => ⌜PCMRetCanon OpenSSL.CryptoEvp.PLib.sourceTU_fn_ossl_check_X509_ATTRIBUTE_freefunc_type.retTy rv⌝

theorem ossl_check_X509_ATTRIBUTE_freefunc_type_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat} :
    PCMBodyValid prog cfg ext n "ossl_check_X509_ATTRIBUTE_freefunc_type" OpenSSL.CryptoEvp.PLib.sourceTU_fn_ossl_check_X509_ATTRIBUTE_freefunc_type (ossl_check_X509_ATTRIBUTE_freefunc_type_inferred_spec prog.tags) := by
  pcm_enter
  pcm_run

end

section

open C99 Machine C99.Sem C99.Spec C99.Proof C99.Logic SepLogic SepLogic.PCM

/-- `ossl_check_X509_ATTRIBUTE_sk_type`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
The postcondition is weak: it says only that the result is canonical and does not hand the
footprint back. -/
def ossl_check_X509_ATTRIBUTE_sk_type_inferred_spec (_tags : TypeEnv) : PCMFnSpec where
  paramTys := OpenSSL.CryptoEvp.PLib.sourceTU_fn_ossl_check_X509_ATTRIBUTE_sk_type.params.map (·.ty)
  retTy := OpenSSL.CryptoEvp.PLib.sourceTU_fn_ossl_check_X509_ATTRIBUTE_sk_type.retTy
  ghost := BlockId × Nat
  pre := fun g args =>
    ⌜args = [.ptr g.1 (Int64.ofInt (g.2 : Int))] ∧ g.2 < ptrDiffLimit⌝ ∗
    pemp
  post := fun _ _ rv => ⌜PCMRetCanon OpenSSL.CryptoEvp.PLib.sourceTU_fn_ossl_check_X509_ATTRIBUTE_sk_type.retTy rv⌝

theorem ossl_check_X509_ATTRIBUTE_sk_type_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat} :
    PCMBodyValid prog cfg ext n "ossl_check_X509_ATTRIBUTE_sk_type" OpenSSL.CryptoEvp.PLib.sourceTU_fn_ossl_check_X509_ATTRIBUTE_sk_type (ossl_check_X509_ATTRIBUTE_sk_type_inferred_spec prog.tags) := by
  pcm_enter
  rcases _g with ⟨b0, o0⟩
  have ⟨⟨heq, _hlim0⟩, _hSt⟩ := _hSt.elim_pure_sep_right
  dsimp only at heq _hSt _hlim0
  injection heq with _ha0 _
  subst _ha0
  pcm_run

end

end OpenSSL.Proof.Inferred.CryptoEvpPLib
