import OpenSSL.Code.crypto.x509.«x_crl.c»
import SepLogic.PCM.AutoSegment

/-!
# `crypto/x509/x_crl.c`: bodies proved under an inferred footprint

`X509_CRL_INFO_it`, `X509_CRL_get_meth_data`, `X509_CRL_it`, `X509_CRL_set_default_method`,
`X509_CRL_set_meth_data`, `X509_REVOKED_it`, `ossl_check_GENERAL_NAMES_type`,
`ossl_check_X509_REVOKED_compfunc_type`, `ossl_check_X509_REVOKED_type`.

Each specification and proof below is the output of `pcm_infer_fn` (`SepLogic.PCM.AutoInfer`)
on the function, as printed. The specification owns the cells the body touches and assumes
every pointer it dereferences valid and the cells disjoint, as its docstring says; the struct
layouts it uses are hypotheses. The proof is `pcm_run`.

These theorems are statements about the bodies in the PCM logic and are not conjuncts of the
project's safety goal (`OpenSSL/Safety.lean`).
-/

set_option maxRecDepth 100000
set_option maxHeartbeats 2000000

namespace OpenSSL.Proof.Inferred.CryptoX509XCrl

section

open C99 Machine C99.Sem C99.Spec C99.Proof C99.Logic SepLogic SepLogic.PCM

/-- `X509_CRL_INFO_it`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
The postcondition is weak: it says only that the result is canonical and does not hand the
footprint back. -/
def X509_CRL_INFO_it_inferred_spec (_tags : TypeEnv) (_b0 : BlockId) : PCMFnSpec where
  paramTys := OpenSSL.CryptoX509.XCrl.sourceTU_fn_X509_CRL_INFO_it.params.map (·.ty)
  retTy := OpenSSL.CryptoX509.XCrl.sourceTU_fn_X509_CRL_INFO_it.retTy
  pre := fun _ args =>
    ⌜args = []⌝
  post := fun _ _ rv => ⌜PCMRetCanon OpenSSL.CryptoX509.XCrl.sourceTU_fn_X509_CRL_INFO_it.retTy rv⌝

theorem X509_CRL_INFO_it_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat} {b0 : BlockId}
    (hgv0 : (prog.fnStatics "X509_CRL_INFO_it" ++ prog.globalEnv).lookup "local_it" = some (b0, (.const_ (.typedef "ASN1_ITEM" (.structTy "ASN1_ITEM_st"))))) :
    PCMBodyValid prog cfg ext n "X509_CRL_INFO_it" OpenSSL.CryptoX509.XCrl.sourceTU_fn_X509_CRL_INFO_it (X509_CRL_INFO_it_inferred_spec prog.tags b0) := by
  pcm_enter
  pcm_run

end

section

open C99 Machine C99.Sem C99.Spec C99.Proof C99.Logic SepLogic SepLogic.PCM

/-- `X509_CRL_get_meth_data`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
The postcondition says that the result is canonical and hands the footprint back: a cell
that is only read as it was, any other cell without its value. -/
def X509_CRL_get_meth_data_inferred_spec (tags : TypeEnv) : PCMFnSpec where
  paramTys := OpenSSL.CryptoX509.XCrl.sourceTU_fn_X509_CRL_get_meth_data.params.map (·.ty)
  retTy := OpenSSL.CryptoX509.XCrl.sourceTU_fn_X509_CRL_get_meth_data.retTy
  ghost := BlockId × Nat × Frac × Val
  pre := fun g args =>
    ⌜args = [.ptr g.1 (Int64.ofInt (g.2.1 : Int))] ∧ g.2.1 + 200 < ptrDiffLimit⌝ ∗
    PointsTo tags g.1 (g.2.1 + 200) g.2.2.1 (.ptr .void) g.2.2.2
  post := fun g _ rv =>
    ⌜PCMRetCanon OpenSSL.CryptoX509.XCrl.sourceTU_fn_X509_CRL_get_meth_data.retTy rv⌝ ∗
    PointsTo tags g.1 (g.2.1 + 200) g.2.2.1 (.ptr .void) g.2.2.2

theorem X509_CRL_get_meth_data_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat}
    (hfl0 : fieldLayout? prog.tags (.structTy "X509_crl_st") "meth_data" = some (200, (.ptr .void))) :
    PCMBodyValid prog cfg ext n "X509_CRL_get_meth_data" OpenSSL.CryptoX509.XCrl.sourceTU_fn_X509_CRL_get_meth_data (X509_CRL_get_meth_data_inferred_spec prog.tags) := by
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

/-- `X509_CRL_it`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
The postcondition is weak: it says only that the result is canonical and does not hand the
footprint back. -/
def X509_CRL_it_inferred_spec (_tags : TypeEnv) (_b0 : BlockId) : PCMFnSpec where
  paramTys := OpenSSL.CryptoX509.XCrl.sourceTU_fn_X509_CRL_it.params.map (·.ty)
  retTy := OpenSSL.CryptoX509.XCrl.sourceTU_fn_X509_CRL_it.retTy
  pre := fun _ args =>
    ⌜args = []⌝
  post := fun _ _ rv => ⌜PCMRetCanon OpenSSL.CryptoX509.XCrl.sourceTU_fn_X509_CRL_it.retTy rv⌝

theorem X509_CRL_it_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat} {b0 : BlockId}
    (hgv0 : (prog.fnStatics "X509_CRL_it" ++ prog.globalEnv).lookup "local_it" = some (b0, (.const_ (.typedef "ASN1_ITEM" (.structTy "ASN1_ITEM_st"))))) :
    PCMBodyValid prog cfg ext n "X509_CRL_it" OpenSSL.CryptoX509.XCrl.sourceTU_fn_X509_CRL_it (X509_CRL_it_inferred_spec prog.tags b0) := by
  pcm_enter
  pcm_run

end

section

open C99 Machine C99.Sem C99.Spec C99.Proof C99.Logic SepLogic SepLogic.PCM

/-- `X509_CRL_set_default_method`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
The postcondition says that the result is canonical and hands the footprint back: a cell
that is only read as it was, any other cell without its value. -/
def X509_CRL_set_default_method_inferred_spec (tags : TypeEnv) (b1 : BlockId) : PCMFnSpec where
  paramTys := OpenSSL.CryptoX509.XCrl.sourceTU_fn_X509_CRL_set_default_method.params.map (·.ty)
  retTy := OpenSSL.CryptoX509.XCrl.sourceTU_fn_X509_CRL_set_default_method.retTy
  ghost := BlockId × Nat
  pre := fun g args =>
    ⌜args = [.ptr g.1 (Int64.ofInt (g.2 : Int))] ∧ g.2 < ptrDiffLimit⌝ ∗
    PointsToAny tags b1 0 (.ptr (.const_ (.typedef "X509_CRL_METHOD" (.structTy "x509_crl_method_st"))))
  post := fun _ _ rv =>
    ⌜PCMRetCanon OpenSSL.CryptoX509.XCrl.sourceTU_fn_X509_CRL_set_default_method.retTy rv⌝ ∗
    PointsToAny tags b1 0 (.ptr (.const_ (.typedef "X509_CRL_METHOD" (.structTy "x509_crl_method_st"))))

theorem X509_CRL_set_default_method_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat} {b1 : BlockId}
    (hgv1 : (prog.fnStatics "X509_CRL_set_default_method" ++ prog.globalEnv).lookup "default_crl_method" = some (b1, (.ptr (.const_ (.typedef "X509_CRL_METHOD" (.structTy "x509_crl_method_st")))))) :
    PCMBodyValid prog cfg ext n "X509_CRL_set_default_method" OpenSSL.CryptoX509.XCrl.sourceTU_fn_X509_CRL_set_default_method (X509_CRL_set_default_method_inferred_spec prog.tags b1) := by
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

/-- `X509_CRL_set_meth_data`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
The postcondition says that the result is canonical and hands the footprint back: a cell
that is only read as it was, any other cell without its value. -/
def X509_CRL_set_meth_data_inferred_spec (tags : TypeEnv) : PCMFnSpec where
  paramTys := OpenSSL.CryptoX509.XCrl.sourceTU_fn_X509_CRL_set_meth_data.params.map (·.ty)
  retTy := OpenSSL.CryptoX509.XCrl.sourceTU_fn_X509_CRL_set_meth_data.retTy
  ghost := BlockId × Nat × BlockId × Nat
  pre := fun g args =>
    ⌜args = [.ptr g.1 (Int64.ofInt (g.2.1 : Int)), .ptr g.2.2.1 (Int64.ofInt (g.2.2.2 : Int))] ∧ g.2.1 + 200 < ptrDiffLimit ∧ g.2.2.2 < ptrDiffLimit⌝ ∗
    PointsToAny tags g.1 (g.2.1 + 200) (.ptr .void)
  post := fun g _ rv =>
    ⌜PCMRetCanon OpenSSL.CryptoX509.XCrl.sourceTU_fn_X509_CRL_set_meth_data.retTy rv⌝ ∗
    PointsToAny tags g.1 (g.2.1 + 200) (.ptr .void)

theorem X509_CRL_set_meth_data_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat}
    (hfl0 : fieldLayout? prog.tags (.structTy "X509_crl_st") "meth_data" = some (200, (.ptr .void))) :
    PCMBodyValid prog cfg ext n "X509_CRL_set_meth_data" OpenSSL.CryptoX509.XCrl.sourceTU_fn_X509_CRL_set_meth_data (X509_CRL_set_meth_data_inferred_spec prog.tags) := by
  pcm_enter
  rcases _g with ⟨b0, o0, b1, o1⟩
  have ⟨⟨heq, _hlim0, _hlim1⟩, _hSt⟩ := _hSt.elim_pure_sep_right
  dsimp only at heq _hSt _hlim0 _hlim1
  injection heq with _ha0 heq
  injection heq with _ha1 _
  subst _ha0
  subst _ha1
  pcm_run

end

section

open C99 Machine C99.Sem C99.Spec C99.Proof C99.Logic SepLogic SepLogic.PCM

/-- `X509_REVOKED_it`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
The postcondition is weak: it says only that the result is canonical and does not hand the
footprint back. -/
def X509_REVOKED_it_inferred_spec (_tags : TypeEnv) (_b0 : BlockId) : PCMFnSpec where
  paramTys := OpenSSL.CryptoX509.XCrl.sourceTU_fn_X509_REVOKED_it.params.map (·.ty)
  retTy := OpenSSL.CryptoX509.XCrl.sourceTU_fn_X509_REVOKED_it.retTy
  pre := fun _ args =>
    ⌜args = []⌝
  post := fun _ _ rv => ⌜PCMRetCanon OpenSSL.CryptoX509.XCrl.sourceTU_fn_X509_REVOKED_it.retTy rv⌝

theorem X509_REVOKED_it_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat} {b0 : BlockId}
    (hgv0 : (prog.fnStatics "X509_REVOKED_it" ++ prog.globalEnv).lookup "local_it" = some (b0, (.const_ (.typedef "ASN1_ITEM" (.structTy "ASN1_ITEM_st"))))) :
    PCMBodyValid prog cfg ext n "X509_REVOKED_it" OpenSSL.CryptoX509.XCrl.sourceTU_fn_X509_REVOKED_it (X509_REVOKED_it_inferred_spec prog.tags b0) := by
  pcm_enter
  pcm_run

end

section

open C99 Machine C99.Sem C99.Spec C99.Proof C99.Logic SepLogic SepLogic.PCM

/-- `ossl_check_GENERAL_NAMES_type`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
The postcondition is weak: it says only that the result is canonical and does not hand the
footprint back. -/
def ossl_check_GENERAL_NAMES_type_inferred_spec (_tags : TypeEnv) : PCMFnSpec where
  paramTys := OpenSSL.CryptoX509.XCrl.sourceTU_fn_ossl_check_GENERAL_NAMES_type.params.map (·.ty)
  retTy := OpenSSL.CryptoX509.XCrl.sourceTU_fn_ossl_check_GENERAL_NAMES_type.retTy
  ghost := BlockId × Nat
  pre := fun g args =>
    ⌜args = [.ptr g.1 (Int64.ofInt (g.2 : Int))] ∧ g.2 < ptrDiffLimit⌝ ∗
    pemp
  post := fun _ _ rv => ⌜PCMRetCanon OpenSSL.CryptoX509.XCrl.sourceTU_fn_ossl_check_GENERAL_NAMES_type.retTy rv⌝

theorem ossl_check_GENERAL_NAMES_type_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat} :
    PCMBodyValid prog cfg ext n "ossl_check_GENERAL_NAMES_type" OpenSSL.CryptoX509.XCrl.sourceTU_fn_ossl_check_GENERAL_NAMES_type (ossl_check_GENERAL_NAMES_type_inferred_spec prog.tags) := by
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

/-- `ossl_check_X509_REVOKED_compfunc_type`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
The postcondition is weak: it says only that the result is canonical and does not hand the
footprint back. -/
def ossl_check_X509_REVOKED_compfunc_type_inferred_spec (_tags : TypeEnv) : PCMFnSpec where
  paramTys := OpenSSL.CryptoX509.XCrl.sourceTU_fn_ossl_check_X509_REVOKED_compfunc_type.params.map (·.ty)
  retTy := OpenSSL.CryptoX509.XCrl.sourceTU_fn_ossl_check_X509_REVOKED_compfunc_type.retTy
  ghost := Val
  pre := fun g args =>
    ⌜args = [g]⌝
  post := fun _ _ rv => ⌜PCMRetCanon OpenSSL.CryptoX509.XCrl.sourceTU_fn_ossl_check_X509_REVOKED_compfunc_type.retTy rv⌝

theorem ossl_check_X509_REVOKED_compfunc_type_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat} :
    PCMBodyValid prog cfg ext n "ossl_check_X509_REVOKED_compfunc_type" OpenSSL.CryptoX509.XCrl.sourceTU_fn_ossl_check_X509_REVOKED_compfunc_type (ossl_check_X509_REVOKED_compfunc_type_inferred_spec prog.tags) := by
  pcm_enter
  pcm_run

end

section

open C99 Machine C99.Sem C99.Spec C99.Proof C99.Logic SepLogic SepLogic.PCM

/-- `ossl_check_X509_REVOKED_type`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
The postcondition is weak: it says only that the result is canonical and does not hand the
footprint back. -/
def ossl_check_X509_REVOKED_type_inferred_spec (_tags : TypeEnv) : PCMFnSpec where
  paramTys := OpenSSL.CryptoX509.XCrl.sourceTU_fn_ossl_check_X509_REVOKED_type.params.map (·.ty)
  retTy := OpenSSL.CryptoX509.XCrl.sourceTU_fn_ossl_check_X509_REVOKED_type.retTy
  ghost := BlockId × Nat
  pre := fun g args =>
    ⌜args = [.ptr g.1 (Int64.ofInt (g.2 : Int))] ∧ g.2 < ptrDiffLimit⌝ ∗
    pemp
  post := fun _ _ rv => ⌜PCMRetCanon OpenSSL.CryptoX509.XCrl.sourceTU_fn_ossl_check_X509_REVOKED_type.retTy rv⌝

theorem ossl_check_X509_REVOKED_type_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat} :
    PCMBodyValid prog cfg ext n "ossl_check_X509_REVOKED_type" OpenSSL.CryptoX509.XCrl.sourceTU_fn_ossl_check_X509_REVOKED_type (ossl_check_X509_REVOKED_type_inferred_spec prog.tags) := by
  pcm_enter
  rcases _g with ⟨b0, o0⟩
  have ⟨⟨heq, _hlim0⟩, _hSt⟩ := _hSt.elim_pure_sep_right
  dsimp only at heq _hSt _hlim0
  injection heq with _ha0 _
  subst _ha0
  pcm_run

end

end OpenSSL.Proof.Inferred.CryptoX509XCrl
