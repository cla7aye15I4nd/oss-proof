import OpenSSL.Code.ssl.«s3_lib.c»
import SepLogic.PCM.AutoSegment

/-!
# `ssl/s3_lib.c`: bodies proved under an inferred footprint

`cipher_compare`, `ossl_check_SSL_CIPHER_compfunc_type`, `ossl_check_SSL_CIPHER_sk_type`,
`ossl_check_SSL_CIPHER_type`, `ossl_check_const_SSL_CIPHER_sk_type`.

Each specification and proof below is the output of `pcm_infer_fn` (`SepLogic.PCM.AutoInfer`)
on the function, as printed. The specification owns the cells the body touches and assumes
every pointer it dereferences valid and the cells disjoint, as its docstring says; the struct
layouts it uses are hypotheses. The proof is `pcm_run`.

These theorems are statements about the bodies in the PCM logic and are not conjuncts of the
project's safety goal (`OpenSSL/Safety.lean`).
-/

set_option maxRecDepth 100000
set_option maxHeartbeats 2000000

namespace OpenSSL.Proof.Inferred.SslS3Lib

section

open C99 Machine C99.Sem C99.Spec C99.Proof C99.Logic SepLogic SepLogic.PCM

/-- `cipher_compare`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
The postcondition says that the result is canonical and hands the footprint back: a cell
that is only read as it was, any other cell without its value. -/
def cipher_compare_inferred_spec (tags : TypeEnv) : PCMFnSpec where
  paramTys := OpenSSL.Ssl.S3Lib.sourceTU_fn_cipher_compare.params.map (·.ty)
  retTy := OpenSSL.Ssl.S3Lib.sourceTU_fn_cipher_compare.retTy
  ghost := BlockId × Nat × BlockId × Nat × Frac × BitVec 32 × BitVec 32
  pre := fun g args =>
    ⌜args = [.ptr g.1 (Int64.ofInt (g.2.1 : Int)), .ptr g.2.2.1 (Int64.ofInt (g.2.2.2.1 : Int))] ∧ g.2.1 + 24 < ptrDiffLimit ∧ g.2.2.2.1 + 24 < ptrDiffLimit⌝ ∗
    PointsTo tags g.1 (g.2.1 + 24) g.2.2.2.2.1 (.typedef "uint32_t" (.typedef "__uint32_t" (.int .u32))) (.int .u32 g.2.2.2.2.2.1) ∗
    PointsTo tags g.2.2.1 (g.2.2.2.1 + 24) g.2.2.2.2.1 (.typedef "uint32_t" (.typedef "__uint32_t" (.int .u32))) (.int .u32 g.2.2.2.2.2.2)
  post := fun g _ rv =>
    ⌜PCMRetCanon OpenSSL.Ssl.S3Lib.sourceTU_fn_cipher_compare.retTy rv⌝ ∗
    PointsTo tags g.1 (g.2.1 + 24) g.2.2.2.2.1 (.typedef "uint32_t" (.typedef "__uint32_t" (.int .u32))) (.int .u32 g.2.2.2.2.2.1) ∗
    PointsTo tags g.2.2.1 (g.2.2.2.1 + 24) g.2.2.2.2.1 (.typedef "uint32_t" (.typedef "__uint32_t" (.int .u32))) (.int .u32 g.2.2.2.2.2.2)

theorem cipher_compare_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat}
    (hfl0 : fieldLayout? prog.tags (.structTy "ssl_cipher_st") "id" = some (24, (.typedef "uint32_t" (.typedef "__uint32_t" (.int .u32))))) :
    PCMBodyValid prog cfg ext n "cipher_compare" OpenSSL.Ssl.S3Lib.sourceTU_fn_cipher_compare (cipher_compare_inferred_spec prog.tags) := by
  pcm_enter
  rcases _g with ⟨b0, o0, b1, o1, q, v0, v1⟩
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

/-- `ossl_check_SSL_CIPHER_compfunc_type`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
The postcondition is weak: it says only that the result is canonical and does not hand the
footprint back. -/
def ossl_check_SSL_CIPHER_compfunc_type_inferred_spec (_tags : TypeEnv) : PCMFnSpec where
  paramTys := OpenSSL.Ssl.S3Lib.sourceTU_fn_ossl_check_SSL_CIPHER_compfunc_type.params.map (·.ty)
  retTy := OpenSSL.Ssl.S3Lib.sourceTU_fn_ossl_check_SSL_CIPHER_compfunc_type.retTy
  ghost := Val
  pre := fun g args =>
    ⌜args = [g]⌝
  post := fun _ _ rv => ⌜PCMRetCanon OpenSSL.Ssl.S3Lib.sourceTU_fn_ossl_check_SSL_CIPHER_compfunc_type.retTy rv⌝

theorem ossl_check_SSL_CIPHER_compfunc_type_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat} :
    PCMBodyValid prog cfg ext n "ossl_check_SSL_CIPHER_compfunc_type" OpenSSL.Ssl.S3Lib.sourceTU_fn_ossl_check_SSL_CIPHER_compfunc_type (ossl_check_SSL_CIPHER_compfunc_type_inferred_spec prog.tags) := by
  pcm_enter
  pcm_run

end

section

open C99 Machine C99.Sem C99.Spec C99.Proof C99.Logic SepLogic SepLogic.PCM

/-- `ossl_check_SSL_CIPHER_sk_type`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
The postcondition is weak: it says only that the result is canonical and does not hand the
footprint back. -/
def ossl_check_SSL_CIPHER_sk_type_inferred_spec (_tags : TypeEnv) : PCMFnSpec where
  paramTys := OpenSSL.Ssl.S3Lib.sourceTU_fn_ossl_check_SSL_CIPHER_sk_type.params.map (·.ty)
  retTy := OpenSSL.Ssl.S3Lib.sourceTU_fn_ossl_check_SSL_CIPHER_sk_type.retTy
  ghost := BlockId × Nat
  pre := fun g args =>
    ⌜args = [.ptr g.1 (Int64.ofInt (g.2 : Int))] ∧ g.2 < ptrDiffLimit⌝ ∗
    pemp
  post := fun _ _ rv => ⌜PCMRetCanon OpenSSL.Ssl.S3Lib.sourceTU_fn_ossl_check_SSL_CIPHER_sk_type.retTy rv⌝

theorem ossl_check_SSL_CIPHER_sk_type_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat} :
    PCMBodyValid prog cfg ext n "ossl_check_SSL_CIPHER_sk_type" OpenSSL.Ssl.S3Lib.sourceTU_fn_ossl_check_SSL_CIPHER_sk_type (ossl_check_SSL_CIPHER_sk_type_inferred_spec prog.tags) := by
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

/-- `ossl_check_SSL_CIPHER_type`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
The postcondition is weak: it says only that the result is canonical and does not hand the
footprint back. -/
def ossl_check_SSL_CIPHER_type_inferred_spec (_tags : TypeEnv) : PCMFnSpec where
  paramTys := OpenSSL.Ssl.S3Lib.sourceTU_fn_ossl_check_SSL_CIPHER_type.params.map (·.ty)
  retTy := OpenSSL.Ssl.S3Lib.sourceTU_fn_ossl_check_SSL_CIPHER_type.retTy
  ghost := BlockId × Nat
  pre := fun g args =>
    ⌜args = [.ptr g.1 (Int64.ofInt (g.2 : Int))] ∧ g.2 < ptrDiffLimit⌝ ∗
    pemp
  post := fun _ _ rv => ⌜PCMRetCanon OpenSSL.Ssl.S3Lib.sourceTU_fn_ossl_check_SSL_CIPHER_type.retTy rv⌝

theorem ossl_check_SSL_CIPHER_type_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat} :
    PCMBodyValid prog cfg ext n "ossl_check_SSL_CIPHER_type" OpenSSL.Ssl.S3Lib.sourceTU_fn_ossl_check_SSL_CIPHER_type (ossl_check_SSL_CIPHER_type_inferred_spec prog.tags) := by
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
  paramTys := OpenSSL.Ssl.S3Lib.sourceTU_fn_ossl_check_const_SSL_CIPHER_sk_type.params.map (·.ty)
  retTy := OpenSSL.Ssl.S3Lib.sourceTU_fn_ossl_check_const_SSL_CIPHER_sk_type.retTy
  ghost := BlockId × Nat
  pre := fun g args =>
    ⌜args = [.ptr g.1 (Int64.ofInt (g.2 : Int))] ∧ g.2 < ptrDiffLimit⌝ ∗
    pemp
  post := fun _ _ rv => ⌜PCMRetCanon OpenSSL.Ssl.S3Lib.sourceTU_fn_ossl_check_const_SSL_CIPHER_sk_type.retTy rv⌝

theorem ossl_check_const_SSL_CIPHER_sk_type_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat} :
    PCMBodyValid prog cfg ext n "ossl_check_const_SSL_CIPHER_sk_type" OpenSSL.Ssl.S3Lib.sourceTU_fn_ossl_check_const_SSL_CIPHER_sk_type (ossl_check_const_SSL_CIPHER_sk_type_inferred_spec prog.tags) := by
  pcm_enter
  rcases _g with ⟨b0, o0⟩
  have ⟨⟨heq, _hlim0⟩, _hSt⟩ := _hSt.elim_pure_sep_right
  dsimp only at heq _hSt _hlim0
  injection heq with _ha0 _
  subst _ha0
  pcm_run

end

end OpenSSL.Proof.Inferred.SslS3Lib
