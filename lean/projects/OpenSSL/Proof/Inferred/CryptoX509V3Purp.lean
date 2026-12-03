import OpenSSL.Code.crypto.x509.«v3_purp.c»
import SepLogic.PCM.AutoSegment

/-!
# `crypto/x509/v3_purp.c`: bodies proved under an inferred footprint

`X509_PURPOSE_get0_name`, `X509_PURPOSE_get0_sname`, `X509_PURPOSE_get_id`,
`X509_PURPOSE_get_trust`, `X509_set_proxy_pathlen`, `check_ca`, `nid_cmp`, `no_check_purpose`,
`ossl_check_X509_PURPOSE_compfunc_type`, `ossl_check_X509_PURPOSE_freefunc_type`,
`ossl_check_X509_PURPOSE_sk_type`, `ossl_check_X509_PURPOSE_type`,
`ossl_check_const_X509_PURPOSE_sk_type`, `ossl_x509_signing_allowed`, `xp_cmp`.

Each specification and proof below is the output of `pcm_infer_fn` (`SepLogic.PCM.AutoInfer`)
on the function, as printed. The specification owns the cells the body touches and assumes
every pointer it dereferences valid and the cells disjoint, as its docstring says; the struct
layouts it uses are hypotheses. The proof is `pcm_run`.

These theorems are statements about the bodies in the PCM logic and are not conjuncts of the
project's safety goal (`OpenSSL/Safety.lean`).
-/

set_option maxRecDepth 100000
set_option maxHeartbeats 2000000

namespace OpenSSL.Proof.Inferred.CryptoX509V3Purp

section

open C99 Machine C99.Sem C99.Spec C99.Proof C99.Logic SepLogic SepLogic.PCM

/-- `X509_PURPOSE_get0_name`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
The postcondition says that the result is canonical and hands the footprint back: a cell
that is only read as it was, any other cell without its value. -/
def X509_PURPOSE_get0_name_inferred_spec (tags : TypeEnv) : PCMFnSpec where
  paramTys := OpenSSL.CryptoX509.V3Purp.sourceTU_fn_X509_PURPOSE_get0_name.params.map (·.ty)
  retTy := OpenSSL.CryptoX509.V3Purp.sourceTU_fn_X509_PURPOSE_get0_name.retTy
  ghost := BlockId × Nat × Frac × Val
  pre := fun g args =>
    ⌜args = [.ptr g.1 (Int64.ofInt (g.2.1 : Int))] ∧ g.2.1 + 24 < ptrDiffLimit⌝ ∗
    PointsTo tags g.1 (g.2.1 + 24) g.2.2.1 (.ptr (.int .i8)) g.2.2.2
  post := fun g _ rv =>
    ⌜PCMRetCanon OpenSSL.CryptoX509.V3Purp.sourceTU_fn_X509_PURPOSE_get0_name.retTy rv⌝ ∗
    PointsTo tags g.1 (g.2.1 + 24) g.2.2.1 (.ptr (.int .i8)) g.2.2.2

theorem X509_PURPOSE_get0_name_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat}
    (hfl0 : fieldLayout? prog.tags (.structTy "x509_purpose_st") "name" = some (24, (.ptr (.int .i8)))) :
    PCMBodyValid prog cfg ext n "X509_PURPOSE_get0_name" OpenSSL.CryptoX509.V3Purp.sourceTU_fn_X509_PURPOSE_get0_name (X509_PURPOSE_get0_name_inferred_spec prog.tags) := by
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

/-- `X509_PURPOSE_get0_sname`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
The postcondition says that the result is canonical and hands the footprint back: a cell
that is only read as it was, any other cell without its value. -/
def X509_PURPOSE_get0_sname_inferred_spec (tags : TypeEnv) : PCMFnSpec where
  paramTys := OpenSSL.CryptoX509.V3Purp.sourceTU_fn_X509_PURPOSE_get0_sname.params.map (·.ty)
  retTy := OpenSSL.CryptoX509.V3Purp.sourceTU_fn_X509_PURPOSE_get0_sname.retTy
  ghost := BlockId × Nat × Frac × Val
  pre := fun g args =>
    ⌜args = [.ptr g.1 (Int64.ofInt (g.2.1 : Int))] ∧ g.2.1 + 32 < ptrDiffLimit⌝ ∗
    PointsTo tags g.1 (g.2.1 + 32) g.2.2.1 (.ptr (.int .i8)) g.2.2.2
  post := fun g _ rv =>
    ⌜PCMRetCanon OpenSSL.CryptoX509.V3Purp.sourceTU_fn_X509_PURPOSE_get0_sname.retTy rv⌝ ∗
    PointsTo tags g.1 (g.2.1 + 32) g.2.2.1 (.ptr (.int .i8)) g.2.2.2

theorem X509_PURPOSE_get0_sname_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat}
    (hfl0 : fieldLayout? prog.tags (.structTy "x509_purpose_st") "sname" = some (32, (.ptr (.int .i8)))) :
    PCMBodyValid prog cfg ext n "X509_PURPOSE_get0_sname" OpenSSL.CryptoX509.V3Purp.sourceTU_fn_X509_PURPOSE_get0_sname (X509_PURPOSE_get0_sname_inferred_spec prog.tags) := by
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

/-- `X509_PURPOSE_get_id`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
The postcondition says that the result is canonical and hands the footprint back: a cell
that is only read as it was, any other cell without its value. -/
def X509_PURPOSE_get_id_inferred_spec (tags : TypeEnv) : PCMFnSpec where
  paramTys := OpenSSL.CryptoX509.V3Purp.sourceTU_fn_X509_PURPOSE_get_id.params.map (·.ty)
  retTy := OpenSSL.CryptoX509.V3Purp.sourceTU_fn_X509_PURPOSE_get_id.retTy
  ghost := BlockId × Nat × Frac × BitVec 32
  pre := fun g args =>
    ⌜args = [.ptr g.1 (Int64.ofInt (g.2.1 : Int))] ∧ g.2.1 < ptrDiffLimit⌝ ∗
    PointsTo tags g.1 (g.2.1 + 0) g.2.2.1 (.int .i32) (.int .i32 g.2.2.2)
  post := fun g _ rv =>
    ⌜PCMRetCanon OpenSSL.CryptoX509.V3Purp.sourceTU_fn_X509_PURPOSE_get_id.retTy rv⌝ ∗
    PointsTo tags g.1 (g.2.1 + 0) g.2.2.1 (.int .i32) (.int .i32 g.2.2.2)

theorem X509_PURPOSE_get_id_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat}
    (hfl0 : fieldLayout? prog.tags (.structTy "x509_purpose_st") "purpose" = some (0, (.int .i32))) :
    PCMBodyValid prog cfg ext n "X509_PURPOSE_get_id" OpenSSL.CryptoX509.V3Purp.sourceTU_fn_X509_PURPOSE_get_id (X509_PURPOSE_get_id_inferred_spec prog.tags) := by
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

/-- `X509_PURPOSE_get_trust`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
The postcondition says that the result is canonical and hands the footprint back: a cell
that is only read as it was, any other cell without its value. -/
def X509_PURPOSE_get_trust_inferred_spec (tags : TypeEnv) : PCMFnSpec where
  paramTys := OpenSSL.CryptoX509.V3Purp.sourceTU_fn_X509_PURPOSE_get_trust.params.map (·.ty)
  retTy := OpenSSL.CryptoX509.V3Purp.sourceTU_fn_X509_PURPOSE_get_trust.retTy
  ghost := BlockId × Nat × Frac × BitVec 32
  pre := fun g args =>
    ⌜args = [.ptr g.1 (Int64.ofInt (g.2.1 : Int))] ∧ g.2.1 + 4 < ptrDiffLimit⌝ ∗
    PointsTo tags g.1 (g.2.1 + 4) g.2.2.1 (.int .i32) (.int .i32 g.2.2.2)
  post := fun g _ rv =>
    ⌜PCMRetCanon OpenSSL.CryptoX509.V3Purp.sourceTU_fn_X509_PURPOSE_get_trust.retTy rv⌝ ∗
    PointsTo tags g.1 (g.2.1 + 4) g.2.2.1 (.int .i32) (.int .i32 g.2.2.2)

theorem X509_PURPOSE_get_trust_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat}
    (hfl0 : fieldLayout? prog.tags (.structTy "x509_purpose_st") "trust" = some (4, (.int .i32))) :
    PCMBodyValid prog cfg ext n "X509_PURPOSE_get_trust" OpenSSL.CryptoX509.V3Purp.sourceTU_fn_X509_PURPOSE_get_trust (X509_PURPOSE_get_trust_inferred_spec prog.tags) := by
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

/-- `X509_set_proxy_pathlen`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
The postcondition says that the result is canonical and hands the footprint back: a cell
that is only read as it was, any other cell without its value. -/
def X509_set_proxy_pathlen_inferred_spec (tags : TypeEnv) : PCMFnSpec where
  paramTys := OpenSSL.CryptoX509.V3Purp.sourceTU_fn_X509_set_proxy_pathlen.params.map (·.ty)
  retTy := OpenSSL.CryptoX509.V3Purp.sourceTU_fn_X509_set_proxy_pathlen.retTy
  ghost := BlockId × Nat × BitVec 64
  pre := fun g args =>
    ⌜args = [.ptr g.1 (Int64.ofInt (g.2.1 : Int)), .int .i64 g.2.2] ∧ g.2.1 + 208 < ptrDiffLimit⌝ ∗
    PointsToAny tags g.1 (g.2.1 + 208) (.int .i64)
  post := fun g _ rv =>
    ⌜PCMRetCanon OpenSSL.CryptoX509.V3Purp.sourceTU_fn_X509_set_proxy_pathlen.retTy rv⌝ ∗
    PointsToAny tags g.1 (g.2.1 + 208) (.int .i64)

theorem X509_set_proxy_pathlen_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat}
    (hfl0 : fieldLayout? prog.tags (.structTy "x509_st") "ex_pcpathlen" = some (208, (.int .i64))) :
    PCMBodyValid prog cfg ext n "X509_set_proxy_pathlen" OpenSSL.CryptoX509.V3Purp.sourceTU_fn_X509_set_proxy_pathlen (X509_set_proxy_pathlen_inferred_spec prog.tags) := by
  pcm_enter
  rcases _g with ⟨b0, o0, _x1⟩
  have ⟨⟨heq, _hlim0⟩, _hSt⟩ := _hSt.elim_pure_sep_right
  dsimp only at heq _hSt _hlim0
  injection heq with _ha0 heq
  injection heq with _ha1 _
  subst _ha0
  pcm_run

end

section

open C99 Machine C99.Sem C99.Spec C99.Proof C99.Logic SepLogic SepLogic.PCM

/-- `check_ca`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
The postcondition says that the result is canonical and hands the footprint back: a cell
that is only read as it was, any other cell without its value. -/
def check_ca_inferred_spec (tags : TypeEnv) : PCMFnSpec where
  paramTys := OpenSSL.CryptoX509.V3Purp.sourceTU_fn_check_ca.params.map (·.ty)
  retTy := OpenSSL.CryptoX509.V3Purp.sourceTU_fn_check_ca.retTy
  ghost := BlockId × Nat × Frac × BitVec 32 × BitVec 32 × BitVec 32
  pre := fun g args =>
    ⌜args = [.ptr g.1 (Int64.ofInt (g.2.1 : Int))] ∧ g.2.1 + 228 < ptrDiffLimit⌝ ∗
    PointsTo tags g.1 (g.2.1 + 216) g.2.2.1 (.typedef "uint32_t" (.typedef "__uint32_t" (.int .u32))) (.int .u32 g.2.2.2.1) ∗
    PointsTo tags g.1 (g.2.1 + 220) g.2.2.1 (.typedef "uint32_t" (.typedef "__uint32_t" (.int .u32))) (.int .u32 g.2.2.2.2.1) ∗
    PointsTo tags g.1 (g.2.1 + 228) g.2.2.1 (.typedef "uint32_t" (.typedef "__uint32_t" (.int .u32))) (.int .u32 g.2.2.2.2.2)
  post := fun g _ rv =>
    ⌜PCMRetCanon OpenSSL.CryptoX509.V3Purp.sourceTU_fn_check_ca.retTy rv⌝ ∗
    PointsTo tags g.1 (g.2.1 + 216) g.2.2.1 (.typedef "uint32_t" (.typedef "__uint32_t" (.int .u32))) (.int .u32 g.2.2.2.1) ∗
    PointsTo tags g.1 (g.2.1 + 220) g.2.2.1 (.typedef "uint32_t" (.typedef "__uint32_t" (.int .u32))) (.int .u32 g.2.2.2.2.1) ∗
    PointsTo tags g.1 (g.2.1 + 228) g.2.2.1 (.typedef "uint32_t" (.typedef "__uint32_t" (.int .u32))) (.int .u32 g.2.2.2.2.2)

theorem check_ca_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat}
    (hfl0 : fieldLayout? prog.tags (.structTy "x509_st") "ex_flags" = some (216, (.typedef "uint32_t" (.typedef "__uint32_t" (.int .u32)))))
    (hfl1 : fieldLayout? prog.tags (.structTy "x509_st") "ex_nscert" = some (228, (.typedef "uint32_t" (.typedef "__uint32_t" (.int .u32)))))
    (hfl2 : fieldLayout? prog.tags (.structTy "x509_st") "ex_kusage" = some (220, (.typedef "uint32_t" (.typedef "__uint32_t" (.int .u32))))) :
    PCMBodyValid prog cfg ext n "check_ca" OpenSSL.CryptoX509.V3Purp.sourceTU_fn_check_ca (check_ca_inferred_spec prog.tags) := by
  pcm_enter
  rcases _g with ⟨b0, o0, q, v0, v2, v1⟩
  have ⟨⟨heq, _hlim0⟩, _hSt⟩ := _hSt.elim_pure_sep_right
  dsimp only at heq _hSt _hlim0
  injection heq with _ha0 _
  subst _ha0
  pcm_run

end

section

open C99 Machine C99.Sem C99.Spec C99.Proof C99.Logic SepLogic SepLogic.PCM

/-- `nid_cmp`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
The pure part ends with the condition under which the arithmetic and the indexing of the body are defined
(no signed overflow, no shift out of range, no division by zero, no index out of its array): the body is not safe
without it, and a caller has to establish it.
The postcondition says that the result is canonical and hands the footprint back: a cell
that is only read as it was, any other cell without its value. -/
def nid_cmp_inferred_spec (tags : TypeEnv) : PCMFnSpec where
  paramTys := OpenSSL.CryptoX509.V3Purp.sourceTU_fn_nid_cmp.params.map (·.ty)
  retTy := OpenSSL.CryptoX509.V3Purp.sourceTU_fn_nid_cmp.retTy
  ghost := BlockId × Nat × BlockId × Nat × Frac × BitVec 32 × BitVec 32
  pre := fun g args =>
    ⌜args = [.ptr g.1 (Int64.ofInt (g.2.1 : Int)), .ptr g.2.2.1 (Int64.ofInt (g.2.2.2.1 : Int))] ∧ g.2.1 < ptrDiffLimit ∧ g.2.2.2.1 < ptrDiffLimit ∧ (-2147483648 ≤ g.2.2.2.2.2.1.toInt - g.2.2.2.2.2.2.toInt ∧ g.2.2.2.2.2.1.toInt - g.2.2.2.2.2.2.toInt ≤ 2147483647)⌝ ∗
    PointsTo tags g.1 (g.2.1 + 0) g.2.2.2.2.1 (.const_ (.int .i32)) (.int .i32 g.2.2.2.2.2.1) ∗
    PointsTo tags g.2.2.1 (g.2.2.2.1 + 0) g.2.2.2.2.1 (.const_ (.int .i32)) (.int .i32 g.2.2.2.2.2.2)
  post := fun g _ rv =>
    ⌜PCMRetCanon OpenSSL.CryptoX509.V3Purp.sourceTU_fn_nid_cmp.retTy rv⌝ ∗
    PointsTo tags g.1 (g.2.1 + 0) g.2.2.2.2.1 (.const_ (.int .i32)) (.int .i32 g.2.2.2.2.2.1) ∗
    PointsTo tags g.2.2.1 (g.2.2.2.1 + 0) g.2.2.2.2.1 (.const_ (.int .i32)) (.int .i32 g.2.2.2.2.2.2)

theorem nid_cmp_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat} :
    PCMBodyValid prog cfg ext n "nid_cmp" OpenSSL.CryptoX509.V3Purp.sourceTU_fn_nid_cmp (nid_cmp_inferred_spec prog.tags) := by
  pcm_enter
  rcases _g with ⟨b0, o0, b1, o1, q, v0, v1⟩
  have ⟨⟨heq, _hlim0, _hlim1, _hreq0⟩, _hSt⟩ := _hSt.elim_pure_sep_right
  dsimp only at heq _hSt _hlim0 _hlim1 _hreq0
  injection heq with _ha0 heq
  injection heq with _ha1 _
  subst _ha0
  subst _ha1
  pcm_run

end

section

open C99 Machine C99.Sem C99.Spec C99.Proof C99.Logic SepLogic SepLogic.PCM

/-- `no_check_purpose`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
The postcondition is weak: it says only that the result is canonical and does not hand the
footprint back. -/
def no_check_purpose_inferred_spec (_tags : TypeEnv) : PCMFnSpec where
  paramTys := OpenSSL.CryptoX509.V3Purp.sourceTU_fn_no_check_purpose.params.map (·.ty)
  retTy := OpenSSL.CryptoX509.V3Purp.sourceTU_fn_no_check_purpose.retTy
  ghost := BlockId × Nat × BlockId × Nat × BitVec 32
  pre := fun g args =>
    ⌜args = [.ptr g.1 (Int64.ofInt (g.2.1 : Int)), .ptr g.2.2.1 (Int64.ofInt (g.2.2.2.1 : Int)), .int .i32 g.2.2.2.2] ∧ g.2.1 < ptrDiffLimit ∧ g.2.2.2.1 < ptrDiffLimit⌝ ∗
    pemp
  post := fun _ _ rv => ⌜PCMRetCanon OpenSSL.CryptoX509.V3Purp.sourceTU_fn_no_check_purpose.retTy rv⌝

theorem no_check_purpose_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat} :
    PCMBodyValid prog cfg ext n "no_check_purpose" OpenSSL.CryptoX509.V3Purp.sourceTU_fn_no_check_purpose (no_check_purpose_inferred_spec prog.tags) := by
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

/-- `ossl_check_X509_PURPOSE_compfunc_type`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
The postcondition is weak: it says only that the result is canonical and does not hand the
footprint back. -/
def ossl_check_X509_PURPOSE_compfunc_type_inferred_spec (_tags : TypeEnv) : PCMFnSpec where
  paramTys := OpenSSL.CryptoX509.V3Purp.sourceTU_fn_ossl_check_X509_PURPOSE_compfunc_type.params.map (·.ty)
  retTy := OpenSSL.CryptoX509.V3Purp.sourceTU_fn_ossl_check_X509_PURPOSE_compfunc_type.retTy
  ghost := Val
  pre := fun g args =>
    ⌜args = [g]⌝
  post := fun _ _ rv => ⌜PCMRetCanon OpenSSL.CryptoX509.V3Purp.sourceTU_fn_ossl_check_X509_PURPOSE_compfunc_type.retTy rv⌝

theorem ossl_check_X509_PURPOSE_compfunc_type_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat} :
    PCMBodyValid prog cfg ext n "ossl_check_X509_PURPOSE_compfunc_type" OpenSSL.CryptoX509.V3Purp.sourceTU_fn_ossl_check_X509_PURPOSE_compfunc_type (ossl_check_X509_PURPOSE_compfunc_type_inferred_spec prog.tags) := by
  pcm_enter
  pcm_run

end

section

open C99 Machine C99.Sem C99.Spec C99.Proof C99.Logic SepLogic SepLogic.PCM

/-- `ossl_check_X509_PURPOSE_freefunc_type`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
The postcondition is weak: it says only that the result is canonical and does not hand the
footprint back. -/
def ossl_check_X509_PURPOSE_freefunc_type_inferred_spec (_tags : TypeEnv) : PCMFnSpec where
  paramTys := OpenSSL.CryptoX509.V3Purp.sourceTU_fn_ossl_check_X509_PURPOSE_freefunc_type.params.map (·.ty)
  retTy := OpenSSL.CryptoX509.V3Purp.sourceTU_fn_ossl_check_X509_PURPOSE_freefunc_type.retTy
  ghost := Val
  pre := fun g args =>
    ⌜args = [g]⌝
  post := fun _ _ rv => ⌜PCMRetCanon OpenSSL.CryptoX509.V3Purp.sourceTU_fn_ossl_check_X509_PURPOSE_freefunc_type.retTy rv⌝

theorem ossl_check_X509_PURPOSE_freefunc_type_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat} :
    PCMBodyValid prog cfg ext n "ossl_check_X509_PURPOSE_freefunc_type" OpenSSL.CryptoX509.V3Purp.sourceTU_fn_ossl_check_X509_PURPOSE_freefunc_type (ossl_check_X509_PURPOSE_freefunc_type_inferred_spec prog.tags) := by
  pcm_enter
  pcm_run

end

section

open C99 Machine C99.Sem C99.Spec C99.Proof C99.Logic SepLogic SepLogic.PCM

/-- `ossl_check_X509_PURPOSE_sk_type`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
The postcondition is weak: it says only that the result is canonical and does not hand the
footprint back. -/
def ossl_check_X509_PURPOSE_sk_type_inferred_spec (_tags : TypeEnv) : PCMFnSpec where
  paramTys := OpenSSL.CryptoX509.V3Purp.sourceTU_fn_ossl_check_X509_PURPOSE_sk_type.params.map (·.ty)
  retTy := OpenSSL.CryptoX509.V3Purp.sourceTU_fn_ossl_check_X509_PURPOSE_sk_type.retTy
  ghost := BlockId × Nat
  pre := fun g args =>
    ⌜args = [.ptr g.1 (Int64.ofInt (g.2 : Int))] ∧ g.2 < ptrDiffLimit⌝ ∗
    pemp
  post := fun _ _ rv => ⌜PCMRetCanon OpenSSL.CryptoX509.V3Purp.sourceTU_fn_ossl_check_X509_PURPOSE_sk_type.retTy rv⌝

theorem ossl_check_X509_PURPOSE_sk_type_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat} :
    PCMBodyValid prog cfg ext n "ossl_check_X509_PURPOSE_sk_type" OpenSSL.CryptoX509.V3Purp.sourceTU_fn_ossl_check_X509_PURPOSE_sk_type (ossl_check_X509_PURPOSE_sk_type_inferred_spec prog.tags) := by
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

/-- `ossl_check_X509_PURPOSE_type`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
The postcondition is weak: it says only that the result is canonical and does not hand the
footprint back. -/
def ossl_check_X509_PURPOSE_type_inferred_spec (_tags : TypeEnv) : PCMFnSpec where
  paramTys := OpenSSL.CryptoX509.V3Purp.sourceTU_fn_ossl_check_X509_PURPOSE_type.params.map (·.ty)
  retTy := OpenSSL.CryptoX509.V3Purp.sourceTU_fn_ossl_check_X509_PURPOSE_type.retTy
  ghost := BlockId × Nat
  pre := fun g args =>
    ⌜args = [.ptr g.1 (Int64.ofInt (g.2 : Int))] ∧ g.2 < ptrDiffLimit⌝ ∗
    pemp
  post := fun _ _ rv => ⌜PCMRetCanon OpenSSL.CryptoX509.V3Purp.sourceTU_fn_ossl_check_X509_PURPOSE_type.retTy rv⌝

theorem ossl_check_X509_PURPOSE_type_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat} :
    PCMBodyValid prog cfg ext n "ossl_check_X509_PURPOSE_type" OpenSSL.CryptoX509.V3Purp.sourceTU_fn_ossl_check_X509_PURPOSE_type (ossl_check_X509_PURPOSE_type_inferred_spec prog.tags) := by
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

/-- `ossl_check_const_X509_PURPOSE_sk_type`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
The postcondition is weak: it says only that the result is canonical and does not hand the
footprint back. -/
def ossl_check_const_X509_PURPOSE_sk_type_inferred_spec (_tags : TypeEnv) : PCMFnSpec where
  paramTys := OpenSSL.CryptoX509.V3Purp.sourceTU_fn_ossl_check_const_X509_PURPOSE_sk_type.params.map (·.ty)
  retTy := OpenSSL.CryptoX509.V3Purp.sourceTU_fn_ossl_check_const_X509_PURPOSE_sk_type.retTy
  ghost := BlockId × Nat
  pre := fun g args =>
    ⌜args = [.ptr g.1 (Int64.ofInt (g.2 : Int))] ∧ g.2 < ptrDiffLimit⌝ ∗
    pemp
  post := fun _ _ rv => ⌜PCMRetCanon OpenSSL.CryptoX509.V3Purp.sourceTU_fn_ossl_check_const_X509_PURPOSE_sk_type.retTy rv⌝

theorem ossl_check_const_X509_PURPOSE_sk_type_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat} :
    PCMBodyValid prog cfg ext n "ossl_check_const_X509_PURPOSE_sk_type" OpenSSL.CryptoX509.V3Purp.sourceTU_fn_ossl_check_const_X509_PURPOSE_sk_type (ossl_check_const_X509_PURPOSE_sk_type_inferred_spec prog.tags) := by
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

/-- `ossl_x509_signing_allowed`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
The postcondition says that the result is canonical and hands the footprint back: a cell
that is only read as it was, any other cell without its value. -/
def ossl_x509_signing_allowed_inferred_spec (tags : TypeEnv) : PCMFnSpec where
  paramTys := OpenSSL.CryptoX509.V3Purp.sourceTU_fn_ossl_x509_signing_allowed.params.map (·.ty)
  retTy := OpenSSL.CryptoX509.V3Purp.sourceTU_fn_ossl_x509_signing_allowed.retTy
  ghost := BlockId × Nat × BlockId × Nat × Frac × BitVec 32 × BitVec 32 × BitVec 32
  pre := fun g args =>
    ⌜args = [.ptr g.1 (Int64.ofInt (g.2.1 : Int)), .ptr g.2.2.1 (Int64.ofInt (g.2.2.2.1 : Int))] ∧ g.2.1 + 220 < ptrDiffLimit ∧ g.2.2.2.1 + 216 < ptrDiffLimit⌝ ∗
    PointsTo tags g.1 (g.2.1 + 216) g.2.2.2.2.1 (.typedef "uint32_t" (.typedef "__uint32_t" (.int .u32))) (.int .u32 g.2.2.2.2.2.1) ∗
    PointsTo tags g.1 (g.2.1 + 220) g.2.2.2.2.1 (.typedef "uint32_t" (.typedef "__uint32_t" (.int .u32))) (.int .u32 g.2.2.2.2.2.2.1) ∗
    PointsTo tags g.2.2.1 (g.2.2.2.1 + 216) g.2.2.2.2.1 (.typedef "uint32_t" (.typedef "__uint32_t" (.int .u32))) (.int .u32 g.2.2.2.2.2.2.2)
  post := fun g _ rv =>
    ⌜PCMRetCanon OpenSSL.CryptoX509.V3Purp.sourceTU_fn_ossl_x509_signing_allowed.retTy rv⌝ ∗
    PointsTo tags g.1 (g.2.1 + 216) g.2.2.2.2.1 (.typedef "uint32_t" (.typedef "__uint32_t" (.int .u32))) (.int .u32 g.2.2.2.2.2.1) ∗
    PointsTo tags g.1 (g.2.1 + 220) g.2.2.2.2.1 (.typedef "uint32_t" (.typedef "__uint32_t" (.int .u32))) (.int .u32 g.2.2.2.2.2.2.1) ∗
    PointsTo tags g.2.2.1 (g.2.2.2.1 + 216) g.2.2.2.2.1 (.typedef "uint32_t" (.typedef "__uint32_t" (.int .u32))) (.int .u32 g.2.2.2.2.2.2.2)

theorem ossl_x509_signing_allowed_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat}
    (hfl0 : fieldLayout? prog.tags (.structTy "x509_st") "ex_flags" = some (216, (.typedef "uint32_t" (.typedef "__uint32_t" (.int .u32)))))
    (hfl1 : fieldLayout? prog.tags (.structTy "x509_st") "ex_kusage" = some (220, (.typedef "uint32_t" (.typedef "__uint32_t" (.int .u32))))) :
    PCMBodyValid prog cfg ext n "ossl_x509_signing_allowed" OpenSSL.CryptoX509.V3Purp.sourceTU_fn_ossl_x509_signing_allowed (ossl_x509_signing_allowed_inferred_spec prog.tags) := by
  pcm_enter
  rcases _g with ⟨b0, o0, b1, o1, q, v1, v2, v0⟩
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

/-- `xp_cmp`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
The pure part ends with the condition under which the arithmetic and the indexing of the body are defined
(no signed overflow, no shift out of range, no division by zero, no index out of its array): the body is not safe
without it, and a caller has to establish it.
The postcondition says that the result is canonical and hands the footprint back: a cell
that is only read as it was, any other cell without its value. -/
def xp_cmp_inferred_spec (tags : TypeEnv) : PCMFnSpec where
  paramTys := OpenSSL.CryptoX509.V3Purp.sourceTU_fn_xp_cmp.params.map (·.ty)
  retTy := OpenSSL.CryptoX509.V3Purp.sourceTU_fn_xp_cmp.retTy
  ghost := BlockId × Nat × BlockId × Nat × BlockId × Nat × BlockId × Nat × Frac × BitVec 32 × BitVec 32
  pre := fun g args =>
    ⌜args = [.ptr g.1 (Int64.ofInt (g.2.1 : Int)), .ptr g.2.2.1 (Int64.ofInt (g.2.2.2.1 : Int))] ∧ g.2.1 < ptrDiffLimit ∧ g.2.2.2.1 < ptrDiffLimit ∧ g.2.2.2.2.2.1 < ptrDiffLimit ∧ g.2.2.2.2.2.2.2.1 < ptrDiffLimit ∧ (-2147483648 ≤ g.2.2.2.2.2.2.2.2.2.1.toInt - g.2.2.2.2.2.2.2.2.2.2.toInt ∧ g.2.2.2.2.2.2.2.2.2.1.toInt - g.2.2.2.2.2.2.2.2.2.2.toInt ≤ 2147483647)⌝ ∗
    PointsTo tags g.1 (g.2.1 + 0) g.2.2.2.2.2.2.2.2.1 (.const_ (.ptr (.const_ (.typedef "X509_PURPOSE" (.structTy "x509_purpose_st"))))) (.ptr g.2.2.2.2.1 (Int64.ofInt (g.2.2.2.2.2.1 : Int))) ∗
    PointsTo tags g.2.2.1 (g.2.2.2.1 + 0) g.2.2.2.2.2.2.2.2.1 (.const_ (.ptr (.const_ (.typedef "X509_PURPOSE" (.structTy "x509_purpose_st"))))) (.ptr g.2.2.2.2.2.2.1 (Int64.ofInt (g.2.2.2.2.2.2.2.1 : Int))) ∗
    PointsTo tags g.2.2.2.2.1 (g.2.2.2.2.2.1 + 0) g.2.2.2.2.2.2.2.2.1 (.int .i32) (.int .i32 g.2.2.2.2.2.2.2.2.2.1) ∗
    PointsTo tags g.2.2.2.2.2.2.1 (g.2.2.2.2.2.2.2.1 + 0) g.2.2.2.2.2.2.2.2.1 (.int .i32) (.int .i32 g.2.2.2.2.2.2.2.2.2.2)
  post := fun g _ rv =>
    ⌜PCMRetCanon OpenSSL.CryptoX509.V3Purp.sourceTU_fn_xp_cmp.retTy rv⌝ ∗
    PointsTo tags g.1 (g.2.1 + 0) g.2.2.2.2.2.2.2.2.1 (.const_ (.ptr (.const_ (.typedef "X509_PURPOSE" (.structTy "x509_purpose_st"))))) (.ptr g.2.2.2.2.1 (Int64.ofInt (g.2.2.2.2.2.1 : Int))) ∗
    PointsTo tags g.2.2.1 (g.2.2.2.1 + 0) g.2.2.2.2.2.2.2.2.1 (.const_ (.ptr (.const_ (.typedef "X509_PURPOSE" (.structTy "x509_purpose_st"))))) (.ptr g.2.2.2.2.2.2.1 (Int64.ofInt (g.2.2.2.2.2.2.2.1 : Int))) ∗
    PointsTo tags g.2.2.2.2.1 (g.2.2.2.2.2.1 + 0) g.2.2.2.2.2.2.2.2.1 (.int .i32) (.int .i32 g.2.2.2.2.2.2.2.2.2.1) ∗
    PointsTo tags g.2.2.2.2.2.2.1 (g.2.2.2.2.2.2.2.1 + 0) g.2.2.2.2.2.2.2.2.1 (.int .i32) (.int .i32 g.2.2.2.2.2.2.2.2.2.2)

theorem xp_cmp_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat}
    (hfl0 : fieldLayout? prog.tags (.structTy "x509_purpose_st") "purpose" = some (0, (.int .i32))) :
    PCMBodyValid prog cfg ext n "xp_cmp" OpenSSL.CryptoX509.V3Purp.sourceTU_fn_xp_cmp (xp_cmp_inferred_spec prog.tags) := by
  pcm_enter
  rcases _g with ⟨b0, o0, b1, o1, b2, o2, b3, o3, q, v1, v3⟩
  have ⟨⟨heq, _hlim0, _hlim1, _hlim2, _hlim3, _hreq0⟩, _hSt⟩ := _hSt.elim_pure_sep_right
  dsimp only at heq _hSt _hlim0 _hlim1 _hlim2 _hlim3 _hreq0
  injection heq with _ha0 heq
  injection heq with _ha1 _
  subst _ha0
  subst _ha1
  pcm_run

end

end OpenSSL.Proof.Inferred.CryptoX509V3Purp
