import OpenLDAP.Code.libraries.libldap.«tls_o.c»
import SepLogic.PCM.AutoSegment

/-!
# `libraries/libldap/tls_o.c`: bodies proved under an inferred footprint

`ERR_GET_LIB`, `ERR_GET_REASON`, `ossl_check_X509_NAME_sk_type`, `ossl_check_X509_NAME_type`,
`ossl_check_const_GENERAL_NAME_sk_type`, `ossl_check_const_SSL_CIPHER_sk_type`, `tlso_bio_ctrl`,
`tlso_bio_gets`, `tlso_seed_PRNG`, `tlso_thr_init`.

Each specification and proof below is the output of `pcm_infer_fn` (`SepLogic.PCM.AutoInfer`)
on the function, as printed. The specification owns the cells the body touches and assumes
every pointer it dereferences valid and the cells disjoint, as its docstring says; the struct
layouts it uses are hypotheses. The proof is `pcm_run`.

These theorems are statements about the bodies in the PCM logic and are not conjuncts of the
project's safety goal (`OpenLDAP/Safety.lean`).
-/

set_option maxRecDepth 100000
set_option maxHeartbeats 2000000

namespace OpenLDAP.Proof.Inferred.LibldapTlsO

section

open C99 Machine C99.Sem C99.Spec C99.Proof C99.Logic SepLogic SepLogic.PCM

/-- `ERR_GET_LIB`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
The postcondition is weak: it says only that the result is canonical and does not hand the
footprint back. -/
def ERR_GET_LIB_inferred_spec (_tags : TypeEnv) : PCMFnSpec where
  paramTys := OpenLDAP.Libldap.TlsO.sourceTU_fn_ERR_GET_LIB.params.map (·.ty)
  retTy := OpenLDAP.Libldap.TlsO.sourceTU_fn_ERR_GET_LIB.retTy
  ghost := BitVec 64
  pre := fun g args =>
    ⌜args = [.int .u64 g]⌝
  post := fun _ _ rv => ⌜PCMRetCanon OpenLDAP.Libldap.TlsO.sourceTU_fn_ERR_GET_LIB.retTy rv⌝

theorem ERR_GET_LIB_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat} :
    PCMBodyValid prog cfg ext n "ERR_GET_LIB" OpenLDAP.Libldap.TlsO.sourceTU_fn_ERR_GET_LIB (ERR_GET_LIB_inferred_spec prog.tags) := by
  pcm_enter
  pcm_run

end

section

open C99 Machine C99.Sem C99.Spec C99.Proof C99.Logic SepLogic SepLogic.PCM

/-- `ERR_GET_REASON`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
The postcondition is weak: it says only that the result is canonical and does not hand the
footprint back. -/
def ERR_GET_REASON_inferred_spec (_tags : TypeEnv) : PCMFnSpec where
  paramTys := OpenLDAP.Libldap.TlsO.sourceTU_fn_ERR_GET_REASON.params.map (·.ty)
  retTy := OpenLDAP.Libldap.TlsO.sourceTU_fn_ERR_GET_REASON.retTy
  ghost := BitVec 64
  pre := fun g args =>
    ⌜args = [.int .u64 g]⌝
  post := fun _ _ rv => ⌜PCMRetCanon OpenLDAP.Libldap.TlsO.sourceTU_fn_ERR_GET_REASON.retTy rv⌝

theorem ERR_GET_REASON_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat} :
    PCMBodyValid prog cfg ext n "ERR_GET_REASON" OpenLDAP.Libldap.TlsO.sourceTU_fn_ERR_GET_REASON (ERR_GET_REASON_inferred_spec prog.tags) := by
  pcm_enter
  pcm_run

end

section

open C99 Machine C99.Sem C99.Spec C99.Proof C99.Logic SepLogic SepLogic.PCM

/-- `ossl_check_X509_NAME_sk_type`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
The postcondition is weak: it says only that the result is canonical and does not hand the
footprint back. -/
def ossl_check_X509_NAME_sk_type_inferred_spec (_tags : TypeEnv) : PCMFnSpec where
  paramTys := OpenLDAP.Libldap.TlsO.sourceTU_fn_ossl_check_X509_NAME_sk_type.params.map (·.ty)
  retTy := OpenLDAP.Libldap.TlsO.sourceTU_fn_ossl_check_X509_NAME_sk_type.retTy
  ghost := BlockId × Nat
  pre := fun g args =>
    ⌜args = [.ptr g.1 (Int64.ofInt (g.2 : Int))] ∧ g.2 < ptrDiffLimit⌝ ∗
    pemp
  post := fun _ _ rv => ⌜PCMRetCanon OpenLDAP.Libldap.TlsO.sourceTU_fn_ossl_check_X509_NAME_sk_type.retTy rv⌝

theorem ossl_check_X509_NAME_sk_type_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat} :
    PCMBodyValid prog cfg ext n "ossl_check_X509_NAME_sk_type" OpenLDAP.Libldap.TlsO.sourceTU_fn_ossl_check_X509_NAME_sk_type (ossl_check_X509_NAME_sk_type_inferred_spec prog.tags) := by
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

/-- `ossl_check_X509_NAME_type`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
The postcondition is weak: it says only that the result is canonical and does not hand the
footprint back. -/
def ossl_check_X509_NAME_type_inferred_spec (_tags : TypeEnv) : PCMFnSpec where
  paramTys := OpenLDAP.Libldap.TlsO.sourceTU_fn_ossl_check_X509_NAME_type.params.map (·.ty)
  retTy := OpenLDAP.Libldap.TlsO.sourceTU_fn_ossl_check_X509_NAME_type.retTy
  ghost := BlockId × Nat
  pre := fun g args =>
    ⌜args = [.ptr g.1 (Int64.ofInt (g.2 : Int))] ∧ g.2 < ptrDiffLimit⌝ ∗
    pemp
  post := fun _ _ rv => ⌜PCMRetCanon OpenLDAP.Libldap.TlsO.sourceTU_fn_ossl_check_X509_NAME_type.retTy rv⌝

theorem ossl_check_X509_NAME_type_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat} :
    PCMBodyValid prog cfg ext n "ossl_check_X509_NAME_type" OpenLDAP.Libldap.TlsO.sourceTU_fn_ossl_check_X509_NAME_type (ossl_check_X509_NAME_type_inferred_spec prog.tags) := by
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

/-- `ossl_check_const_GENERAL_NAME_sk_type`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
The postcondition is weak: it says only that the result is canonical and does not hand the
footprint back. -/
def ossl_check_const_GENERAL_NAME_sk_type_inferred_spec (_tags : TypeEnv) : PCMFnSpec where
  paramTys := OpenLDAP.Libldap.TlsO.sourceTU_fn_ossl_check_const_GENERAL_NAME_sk_type.params.map (·.ty)
  retTy := OpenLDAP.Libldap.TlsO.sourceTU_fn_ossl_check_const_GENERAL_NAME_sk_type.retTy
  ghost := BlockId × Nat
  pre := fun g args =>
    ⌜args = [.ptr g.1 (Int64.ofInt (g.2 : Int))] ∧ g.2 < ptrDiffLimit⌝ ∗
    pemp
  post := fun _ _ rv => ⌜PCMRetCanon OpenLDAP.Libldap.TlsO.sourceTU_fn_ossl_check_const_GENERAL_NAME_sk_type.retTy rv⌝

theorem ossl_check_const_GENERAL_NAME_sk_type_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat} :
    PCMBodyValid prog cfg ext n "ossl_check_const_GENERAL_NAME_sk_type" OpenLDAP.Libldap.TlsO.sourceTU_fn_ossl_check_const_GENERAL_NAME_sk_type (ossl_check_const_GENERAL_NAME_sk_type_inferred_spec prog.tags) := by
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

/-- `ossl_check_const_SSL_CIPHER_sk_type`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
The postcondition is weak: it says only that the result is canonical and does not hand the
footprint back. -/
def ossl_check_const_SSL_CIPHER_sk_type_inferred_spec (_tags : TypeEnv) : PCMFnSpec where
  paramTys := OpenLDAP.Libldap.TlsO.sourceTU_fn_ossl_check_const_SSL_CIPHER_sk_type.params.map (·.ty)
  retTy := OpenLDAP.Libldap.TlsO.sourceTU_fn_ossl_check_const_SSL_CIPHER_sk_type.retTy
  ghost := BlockId × Nat
  pre := fun g args =>
    ⌜args = [.ptr g.1 (Int64.ofInt (g.2 : Int))] ∧ g.2 < ptrDiffLimit⌝ ∗
    pemp
  post := fun _ _ rv => ⌜PCMRetCanon OpenLDAP.Libldap.TlsO.sourceTU_fn_ossl_check_const_SSL_CIPHER_sk_type.retTy rv⌝

theorem ossl_check_const_SSL_CIPHER_sk_type_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat} :
    PCMBodyValid prog cfg ext n "ossl_check_const_SSL_CIPHER_sk_type" OpenLDAP.Libldap.TlsO.sourceTU_fn_ossl_check_const_SSL_CIPHER_sk_type (ossl_check_const_SSL_CIPHER_sk_type_inferred_spec prog.tags) := by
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

/-- `tlso_bio_ctrl`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
The postcondition is weak: it says only that the result is canonical and does not hand the
footprint back. -/
def tlso_bio_ctrl_inferred_spec (_tags : TypeEnv) : PCMFnSpec where
  paramTys := OpenLDAP.Libldap.TlsO.sourceTU_fn_tlso_bio_ctrl.params.map (·.ty)
  retTy := OpenLDAP.Libldap.TlsO.sourceTU_fn_tlso_bio_ctrl.retTy
  ghost := BlockId × Nat × BitVec 32 × BitVec 64 × BlockId × Nat
  pre := fun g args =>
    ⌜args = [.ptr g.1 (Int64.ofInt (g.2.1 : Int)), .int .i32 g.2.2.1, .int .i64 g.2.2.2.1, .ptr g.2.2.2.2.1 (Int64.ofInt (g.2.2.2.2.2 : Int))] ∧ g.2.1 < ptrDiffLimit ∧ g.2.2.2.2.2 < ptrDiffLimit⌝ ∗
    pemp
  post := fun _ _ rv => ⌜PCMRetCanon OpenLDAP.Libldap.TlsO.sourceTU_fn_tlso_bio_ctrl.retTy rv⌝

theorem tlso_bio_ctrl_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat} :
    PCMBodyValid prog cfg ext n "tlso_bio_ctrl" OpenLDAP.Libldap.TlsO.sourceTU_fn_tlso_bio_ctrl (tlso_bio_ctrl_inferred_spec prog.tags) := by
  pcm_enter
  rcases _g with ⟨b0, o0, _x1, _x2, b3, o3⟩
  have ⟨⟨heq, _hlim0, _hlim1⟩, _hSt⟩ := _hSt.elim_pure_sep_right
  dsimp only at heq _hSt _hlim0 _hlim1
  injection heq with _ha0 heq
  injection heq with _ha1 heq
  injection heq with _ha2 heq
  injection heq with _ha3 _
  subst _ha0
  subst _ha3
  pcm_run

end

section

open C99 Machine C99.Sem C99.Spec C99.Proof C99.Logic SepLogic SepLogic.PCM

/-- `tlso_bio_gets`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
The postcondition is weak: it says only that the result is canonical and does not hand the
footprint back. -/
def tlso_bio_gets_inferred_spec (_tags : TypeEnv) : PCMFnSpec where
  paramTys := OpenLDAP.Libldap.TlsO.sourceTU_fn_tlso_bio_gets.params.map (·.ty)
  retTy := OpenLDAP.Libldap.TlsO.sourceTU_fn_tlso_bio_gets.retTy
  ghost := BlockId × Nat × BlockId × Nat × BitVec 32
  pre := fun g args =>
    ⌜args = [.ptr g.1 (Int64.ofInt (g.2.1 : Int)), .ptr g.2.2.1 (Int64.ofInt (g.2.2.2.1 : Int)), .int .i32 g.2.2.2.2] ∧ g.2.1 < ptrDiffLimit ∧ g.2.2.2.1 < ptrDiffLimit⌝ ∗
    pemp
  post := fun _ _ rv => ⌜PCMRetCanon OpenLDAP.Libldap.TlsO.sourceTU_fn_tlso_bio_gets.retTy rv⌝

theorem tlso_bio_gets_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat} :
    PCMBodyValid prog cfg ext n "tlso_bio_gets" OpenLDAP.Libldap.TlsO.sourceTU_fn_tlso_bio_gets (tlso_bio_gets_inferred_spec prog.tags) := by
  pcm_enter
  rcases _g with ⟨b0, o0, b1, o1, _x2⟩
  have ⟨⟨heq, _hlim0, _hlim1⟩, _hSt⟩ := _hSt.elim_pure_sep_right
  dsimp only at heq _hSt _hlim0 _hlim1
  injection heq with _ha0 heq
  injection heq with _ha1 heq
  injection heq with _ha2 _
  subst _ha0
  subst _ha1
  pcm_run

end

section

open C99 Machine C99.Sem C99.Spec C99.Proof C99.Logic SepLogic SepLogic.PCM

/-- `tlso_seed_PRNG`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
The postcondition is weak: it says only that the result is canonical and does not hand the
footprint back. -/
def tlso_seed_PRNG_inferred_spec (_tags : TypeEnv) : PCMFnSpec where
  paramTys := OpenLDAP.Libldap.TlsO.sourceTU_fn_tlso_seed_PRNG.params.map (·.ty)
  retTy := OpenLDAP.Libldap.TlsO.sourceTU_fn_tlso_seed_PRNG.retTy
  ghost := BlockId × Nat
  pre := fun g args =>
    ⌜args = [.ptr g.1 (Int64.ofInt (g.2 : Int))] ∧ g.2 < ptrDiffLimit⌝ ∗
    pemp
  post := fun _ _ rv => ⌜PCMRetCanon OpenLDAP.Libldap.TlsO.sourceTU_fn_tlso_seed_PRNG.retTy rv⌝

theorem tlso_seed_PRNG_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat} :
    PCMBodyValid prog cfg ext n "tlso_seed_PRNG" OpenLDAP.Libldap.TlsO.sourceTU_fn_tlso_seed_PRNG (tlso_seed_PRNG_inferred_spec prog.tags) := by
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

/-- `tlso_thr_init`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
The postcondition is weak: it says only that the result is canonical and does not hand the
footprint back. -/
def tlso_thr_init_inferred_spec (_tags : TypeEnv) : PCMFnSpec where
  paramTys := OpenLDAP.Libldap.TlsO.sourceTU_fn_tlso_thr_init.params.map (·.ty)
  retTy := OpenLDAP.Libldap.TlsO.sourceTU_fn_tlso_thr_init.retTy
  pre := fun _ args =>
    ⌜args = []⌝
  post := fun _ _ rv => ⌜PCMRetCanon OpenLDAP.Libldap.TlsO.sourceTU_fn_tlso_thr_init.retTy rv⌝

theorem tlso_thr_init_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat} :
    PCMBodyValid prog cfg ext n "tlso_thr_init" OpenLDAP.Libldap.TlsO.sourceTU_fn_tlso_thr_init (tlso_thr_init_inferred_spec prog.tags) := by
  pcm_enter
  pcm_run

end

end OpenLDAP.Proof.Inferred.LibldapTlsO
