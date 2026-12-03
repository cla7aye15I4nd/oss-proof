import OpenSSL.Code.ssl.«ssl_cert_comp.c»
import SepLogic.PCM.AutoSegment

/-!
# `ssl/ssl_cert_comp.c`: bodies proved under an inferred footprint

`SSL_CTX_compress_certs`, `SSL_CTX_get1_compressed_cert`, `SSL_CTX_set1_cert_comp_preference`,
`SSL_CTX_set1_compressed_cert`, `SSL_compress_certs`, `SSL_get1_compressed_cert`,
`SSL_set1_cert_comp_preference`, `SSL_set1_compressed_cert`, `ossl_calculate_comp_expansion`,
`ossl_comp_has_alg`.

Each specification and proof below is the output of `pcm_infer_fn` (`SepLogic.PCM.AutoInfer`)
on the function, as printed. The specification owns the cells the body touches and assumes
every pointer it dereferences valid and the cells disjoint, as its docstring says; the struct
layouts it uses are hypotheses. The proof is `pcm_run`.

These theorems are statements about the bodies in the PCM logic and are not conjuncts of the
project's safety goal (`OpenSSL/Safety.lean`).
-/

set_option maxRecDepth 100000
set_option maxHeartbeats 2000000

namespace OpenSSL.Proof.Inferred.SslSslCertComp

section

open C99 Machine C99.Sem C99.Spec C99.Proof C99.Logic SepLogic SepLogic.PCM

/-- `SSL_CTX_compress_certs`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
The postcondition is weak: it says only that the result is canonical and does not hand the
footprint back. -/
def SSL_CTX_compress_certs_inferred_spec (_tags : TypeEnv) : PCMFnSpec where
  paramTys := OpenSSL.Ssl.SslCertComp.sourceTU_fn_SSL_CTX_compress_certs.params.map (·.ty)
  retTy := OpenSSL.Ssl.SslCertComp.sourceTU_fn_SSL_CTX_compress_certs.retTy
  ghost := BlockId × Nat × BitVec 32
  pre := fun g args =>
    ⌜args = [.ptr g.1 (Int64.ofInt (g.2.1 : Int)), .int .i32 g.2.2] ∧ g.2.1 < ptrDiffLimit⌝ ∗
    pemp
  post := fun _ _ rv => ⌜PCMRetCanon OpenSSL.Ssl.SslCertComp.sourceTU_fn_SSL_CTX_compress_certs.retTy rv⌝

theorem SSL_CTX_compress_certs_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat} :
    PCMBodyValid prog cfg ext n "SSL_CTX_compress_certs" OpenSSL.Ssl.SslCertComp.sourceTU_fn_SSL_CTX_compress_certs (SSL_CTX_compress_certs_inferred_spec prog.tags) := by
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

/-- `SSL_CTX_get1_compressed_cert`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
The postcondition is weak: it says only that the result is canonical and does not hand the
footprint back. -/
def SSL_CTX_get1_compressed_cert_inferred_spec (_tags : TypeEnv) : PCMFnSpec where
  paramTys := OpenSSL.Ssl.SslCertComp.sourceTU_fn_SSL_CTX_get1_compressed_cert.params.map (·.ty)
  retTy := OpenSSL.Ssl.SslCertComp.sourceTU_fn_SSL_CTX_get1_compressed_cert.retTy
  ghost := BlockId × Nat × BitVec 32 × BlockId × Nat × BlockId × Nat
  pre := fun g args =>
    ⌜args = [.ptr g.1 (Int64.ofInt (g.2.1 : Int)), .int .i32 g.2.2.1, .ptr g.2.2.2.1 (Int64.ofInt (g.2.2.2.2.1 : Int)), .ptr g.2.2.2.2.2.1 (Int64.ofInt (g.2.2.2.2.2.2 : Int))] ∧ g.2.1 < ptrDiffLimit ∧ g.2.2.2.2.1 < ptrDiffLimit ∧ g.2.2.2.2.2.2 < ptrDiffLimit⌝ ∗
    pemp
  post := fun _ _ rv => ⌜PCMRetCanon OpenSSL.Ssl.SslCertComp.sourceTU_fn_SSL_CTX_get1_compressed_cert.retTy rv⌝

theorem SSL_CTX_get1_compressed_cert_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat} :
    PCMBodyValid prog cfg ext n "SSL_CTX_get1_compressed_cert" OpenSSL.Ssl.SslCertComp.sourceTU_fn_SSL_CTX_get1_compressed_cert (SSL_CTX_get1_compressed_cert_inferred_spec prog.tags) := by
  pcm_enter
  rcases _g with ⟨b0, o0, _x1, b2, o2, b3, o3⟩
  have ⟨⟨heq, _hlim0, _hlim1, _hlim2⟩, _hSt⟩ := _hSt.elim_pure_sep_right
  dsimp only at heq _hSt _hlim0 _hlim1 _hlim2
  injection heq with _ha0 heq
  injection heq with _ha1 heq
  injection heq with _ha2 heq
  injection heq with _ha3 _
  subst _ha0
  subst _ha2
  subst _ha3
  pcm_run

end

section

open C99 Machine C99.Sem C99.Spec C99.Proof C99.Logic SepLogic SepLogic.PCM

/-- `SSL_CTX_set1_cert_comp_preference`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
The postcondition is weak: it says only that the result is canonical and does not hand the
footprint back. -/
def SSL_CTX_set1_cert_comp_preference_inferred_spec (_tags : TypeEnv) : PCMFnSpec where
  paramTys := OpenSSL.Ssl.SslCertComp.sourceTU_fn_SSL_CTX_set1_cert_comp_preference.params.map (·.ty)
  retTy := OpenSSL.Ssl.SslCertComp.sourceTU_fn_SSL_CTX_set1_cert_comp_preference.retTy
  ghost := BlockId × Nat × BlockId × Nat × BitVec 64
  pre := fun g args =>
    ⌜args = [.ptr g.1 (Int64.ofInt (g.2.1 : Int)), .ptr g.2.2.1 (Int64.ofInt (g.2.2.2.1 : Int)), .int .u64 g.2.2.2.2] ∧ g.2.1 < ptrDiffLimit ∧ g.2.2.2.1 < ptrDiffLimit⌝ ∗
    pemp
  post := fun _ _ rv => ⌜PCMRetCanon OpenSSL.Ssl.SslCertComp.sourceTU_fn_SSL_CTX_set1_cert_comp_preference.retTy rv⌝

theorem SSL_CTX_set1_cert_comp_preference_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat} :
    PCMBodyValid prog cfg ext n "SSL_CTX_set1_cert_comp_preference" OpenSSL.Ssl.SslCertComp.sourceTU_fn_SSL_CTX_set1_cert_comp_preference (SSL_CTX_set1_cert_comp_preference_inferred_spec prog.tags) := by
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

/-- `SSL_CTX_set1_compressed_cert`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
The postcondition is weak: it says only that the result is canonical and does not hand the
footprint back. -/
def SSL_CTX_set1_compressed_cert_inferred_spec (_tags : TypeEnv) : PCMFnSpec where
  paramTys := OpenSSL.Ssl.SslCertComp.sourceTU_fn_SSL_CTX_set1_compressed_cert.params.map (·.ty)
  retTy := OpenSSL.Ssl.SslCertComp.sourceTU_fn_SSL_CTX_set1_compressed_cert.retTy
  ghost := BlockId × Nat × BitVec 32 × BlockId × Nat × BitVec 64 × BitVec 64
  pre := fun g args =>
    ⌜args = [.ptr g.1 (Int64.ofInt (g.2.1 : Int)), .int .i32 g.2.2.1, .ptr g.2.2.2.1 (Int64.ofInt (g.2.2.2.2.1 : Int)), .int .u64 g.2.2.2.2.2.1, .int .u64 g.2.2.2.2.2.2] ∧ g.2.1 < ptrDiffLimit ∧ g.2.2.2.2.1 < ptrDiffLimit⌝ ∗
    pemp
  post := fun _ _ rv => ⌜PCMRetCanon OpenSSL.Ssl.SslCertComp.sourceTU_fn_SSL_CTX_set1_compressed_cert.retTy rv⌝

theorem SSL_CTX_set1_compressed_cert_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat} :
    PCMBodyValid prog cfg ext n "SSL_CTX_set1_compressed_cert" OpenSSL.Ssl.SslCertComp.sourceTU_fn_SSL_CTX_set1_compressed_cert (SSL_CTX_set1_compressed_cert_inferred_spec prog.tags) := by
  pcm_enter
  rcases _g with ⟨b0, o0, _x1, b2, o2, _x3, _x4⟩
  have ⟨⟨heq, _hlim0, _hlim1⟩, _hSt⟩ := _hSt.elim_pure_sep_right
  dsimp only at heq _hSt _hlim0 _hlim1
  injection heq with _ha0 heq
  injection heq with _ha1 heq
  injection heq with _ha2 heq
  injection heq with _ha3 heq
  injection heq with _ha4 _
  subst _ha0
  subst _ha2
  pcm_run

end

section

open C99 Machine C99.Sem C99.Spec C99.Proof C99.Logic SepLogic SepLogic.PCM

/-- `SSL_compress_certs`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
The postcondition is weak: it says only that the result is canonical and does not hand the
footprint back. -/
def SSL_compress_certs_inferred_spec (_tags : TypeEnv) : PCMFnSpec where
  paramTys := OpenSSL.Ssl.SslCertComp.sourceTU_fn_SSL_compress_certs.params.map (·.ty)
  retTy := OpenSSL.Ssl.SslCertComp.sourceTU_fn_SSL_compress_certs.retTy
  ghost := BlockId × Nat × BitVec 32
  pre := fun g args =>
    ⌜args = [.ptr g.1 (Int64.ofInt (g.2.1 : Int)), .int .i32 g.2.2] ∧ g.2.1 < ptrDiffLimit⌝ ∗
    pemp
  post := fun _ _ rv => ⌜PCMRetCanon OpenSSL.Ssl.SslCertComp.sourceTU_fn_SSL_compress_certs.retTy rv⌝

theorem SSL_compress_certs_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat} :
    PCMBodyValid prog cfg ext n "SSL_compress_certs" OpenSSL.Ssl.SslCertComp.sourceTU_fn_SSL_compress_certs (SSL_compress_certs_inferred_spec prog.tags) := by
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

/-- `SSL_get1_compressed_cert`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
The postcondition is weak: it says only that the result is canonical and does not hand the
footprint back. -/
def SSL_get1_compressed_cert_inferred_spec (_tags : TypeEnv) : PCMFnSpec where
  paramTys := OpenSSL.Ssl.SslCertComp.sourceTU_fn_SSL_get1_compressed_cert.params.map (·.ty)
  retTy := OpenSSL.Ssl.SslCertComp.sourceTU_fn_SSL_get1_compressed_cert.retTy
  ghost := BlockId × Nat × BitVec 32 × BlockId × Nat × BlockId × Nat
  pre := fun g args =>
    ⌜args = [.ptr g.1 (Int64.ofInt (g.2.1 : Int)), .int .i32 g.2.2.1, .ptr g.2.2.2.1 (Int64.ofInt (g.2.2.2.2.1 : Int)), .ptr g.2.2.2.2.2.1 (Int64.ofInt (g.2.2.2.2.2.2 : Int))] ∧ g.2.1 < ptrDiffLimit ∧ g.2.2.2.2.1 < ptrDiffLimit ∧ g.2.2.2.2.2.2 < ptrDiffLimit⌝ ∗
    pemp
  post := fun _ _ rv => ⌜PCMRetCanon OpenSSL.Ssl.SslCertComp.sourceTU_fn_SSL_get1_compressed_cert.retTy rv⌝

theorem SSL_get1_compressed_cert_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat} :
    PCMBodyValid prog cfg ext n "SSL_get1_compressed_cert" OpenSSL.Ssl.SslCertComp.sourceTU_fn_SSL_get1_compressed_cert (SSL_get1_compressed_cert_inferred_spec prog.tags) := by
  pcm_enter
  rcases _g with ⟨b0, o0, _x1, b2, o2, b3, o3⟩
  have ⟨⟨heq, _hlim0, _hlim1, _hlim2⟩, _hSt⟩ := _hSt.elim_pure_sep_right
  dsimp only at heq _hSt _hlim0 _hlim1 _hlim2
  injection heq with _ha0 heq
  injection heq with _ha1 heq
  injection heq with _ha2 heq
  injection heq with _ha3 _
  subst _ha0
  subst _ha2
  subst _ha3
  pcm_run

end

section

open C99 Machine C99.Sem C99.Spec C99.Proof C99.Logic SepLogic SepLogic.PCM

/-- `SSL_set1_cert_comp_preference`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
The postcondition is weak: it says only that the result is canonical and does not hand the
footprint back. -/
def SSL_set1_cert_comp_preference_inferred_spec (_tags : TypeEnv) : PCMFnSpec where
  paramTys := OpenSSL.Ssl.SslCertComp.sourceTU_fn_SSL_set1_cert_comp_preference.params.map (·.ty)
  retTy := OpenSSL.Ssl.SslCertComp.sourceTU_fn_SSL_set1_cert_comp_preference.retTy
  ghost := BlockId × Nat × BlockId × Nat × BitVec 64
  pre := fun g args =>
    ⌜args = [.ptr g.1 (Int64.ofInt (g.2.1 : Int)), .ptr g.2.2.1 (Int64.ofInt (g.2.2.2.1 : Int)), .int .u64 g.2.2.2.2] ∧ g.2.1 < ptrDiffLimit ∧ g.2.2.2.1 < ptrDiffLimit⌝ ∗
    pemp
  post := fun _ _ rv => ⌜PCMRetCanon OpenSSL.Ssl.SslCertComp.sourceTU_fn_SSL_set1_cert_comp_preference.retTy rv⌝

theorem SSL_set1_cert_comp_preference_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat} :
    PCMBodyValid prog cfg ext n "SSL_set1_cert_comp_preference" OpenSSL.Ssl.SslCertComp.sourceTU_fn_SSL_set1_cert_comp_preference (SSL_set1_cert_comp_preference_inferred_spec prog.tags) := by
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

/-- `SSL_set1_compressed_cert`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
The postcondition is weak: it says only that the result is canonical and does not hand the
footprint back. -/
def SSL_set1_compressed_cert_inferred_spec (_tags : TypeEnv) : PCMFnSpec where
  paramTys := OpenSSL.Ssl.SslCertComp.sourceTU_fn_SSL_set1_compressed_cert.params.map (·.ty)
  retTy := OpenSSL.Ssl.SslCertComp.sourceTU_fn_SSL_set1_compressed_cert.retTy
  ghost := BlockId × Nat × BitVec 32 × BlockId × Nat × BitVec 64 × BitVec 64
  pre := fun g args =>
    ⌜args = [.ptr g.1 (Int64.ofInt (g.2.1 : Int)), .int .i32 g.2.2.1, .ptr g.2.2.2.1 (Int64.ofInt (g.2.2.2.2.1 : Int)), .int .u64 g.2.2.2.2.2.1, .int .u64 g.2.2.2.2.2.2] ∧ g.2.1 < ptrDiffLimit ∧ g.2.2.2.2.1 < ptrDiffLimit⌝ ∗
    pemp
  post := fun _ _ rv => ⌜PCMRetCanon OpenSSL.Ssl.SslCertComp.sourceTU_fn_SSL_set1_compressed_cert.retTy rv⌝

theorem SSL_set1_compressed_cert_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat} :
    PCMBodyValid prog cfg ext n "SSL_set1_compressed_cert" OpenSSL.Ssl.SslCertComp.sourceTU_fn_SSL_set1_compressed_cert (SSL_set1_compressed_cert_inferred_spec prog.tags) := by
  pcm_enter
  rcases _g with ⟨b0, o0, _x1, b2, o2, _x3, _x4⟩
  have ⟨⟨heq, _hlim0, _hlim1⟩, _hSt⟩ := _hSt.elim_pure_sep_right
  dsimp only at heq _hSt _hlim0 _hlim1
  injection heq with _ha0 heq
  injection heq with _ha1 heq
  injection heq with _ha2 heq
  injection heq with _ha3 heq
  injection heq with _ha4 _
  subst _ha0
  subst _ha2
  pcm_run

end

section

open C99 Machine C99.Sem C99.Spec C99.Proof C99.Logic SepLogic SepLogic.PCM

/-- `ossl_calculate_comp_expansion`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
The postcondition is weak: it says only that the result is canonical and does not hand the
footprint back. -/
def ossl_calculate_comp_expansion_inferred_spec (_tags : TypeEnv) : PCMFnSpec where
  paramTys := OpenSSL.Ssl.SslCertComp.sourceTU_fn_ossl_calculate_comp_expansion.params.map (·.ty)
  retTy := OpenSSL.Ssl.SslCertComp.sourceTU_fn_ossl_calculate_comp_expansion.retTy
  ghost := BitVec 32 × BitVec 64
  pre := fun g args =>
    ⌜args = [.int .i32 g.1, .int .u64 g.2]⌝
  post := fun _ _ rv => ⌜PCMRetCanon OpenSSL.Ssl.SslCertComp.sourceTU_fn_ossl_calculate_comp_expansion.retTy rv⌝

theorem ossl_calculate_comp_expansion_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat} :
    PCMBodyValid prog cfg ext n "ossl_calculate_comp_expansion" OpenSSL.Ssl.SslCertComp.sourceTU_fn_ossl_calculate_comp_expansion (ossl_calculate_comp_expansion_inferred_spec prog.tags) := by
  pcm_enter
  pcm_run

end

section

open C99 Machine C99.Sem C99.Spec C99.Proof C99.Logic SepLogic SepLogic.PCM

/-- `ossl_comp_has_alg`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
The postcondition is weak: it says only that the result is canonical and does not hand the
footprint back. -/
def ossl_comp_has_alg_inferred_spec (_tags : TypeEnv) : PCMFnSpec where
  paramTys := OpenSSL.Ssl.SslCertComp.sourceTU_fn_ossl_comp_has_alg.params.map (·.ty)
  retTy := OpenSSL.Ssl.SslCertComp.sourceTU_fn_ossl_comp_has_alg.retTy
  ghost := BitVec 32
  pre := fun g args =>
    ⌜args = [.int .i32 g]⌝
  post := fun _ _ rv => ⌜PCMRetCanon OpenSSL.Ssl.SslCertComp.sourceTU_fn_ossl_comp_has_alg.retTy rv⌝

theorem ossl_comp_has_alg_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat} :
    PCMBodyValid prog cfg ext n "ossl_comp_has_alg" OpenSSL.Ssl.SslCertComp.sourceTU_fn_ossl_comp_has_alg (ossl_comp_has_alg_inferred_spec prog.tags) := by
  pcm_enter
  pcm_run

end

end OpenSSL.Proof.Inferred.SslSslCertComp
