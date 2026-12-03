import OpenSSL.Code.ssl.«ssl_cert.c»
import SepLogic.PCM.AutoSegment

/-!
# `ssl/ssl_cert.c`: bodies proved under an inferred footprint

`SSL_CTX_get0_CA_list`, `SSL_CTX_get_client_CA_list`, `ssl_cert_get_cert_store`,
`ssl_cert_set_cert_cb`.

Each specification and proof below is the output of `pcm_infer_fn` (`SepLogic.PCM.AutoInfer`)
on the function, as printed. The specification owns the cells the body touches and assumes
every pointer it dereferences valid and the cells disjoint, as its docstring says; the struct
layouts it uses are hypotheses. The proof is `pcm_run`.

These theorems are statements about the bodies in the PCM logic and are not conjuncts of the
project's safety goal (`OpenSSL/Safety.lean`).
-/

set_option maxRecDepth 100000
set_option maxHeartbeats 2000000

namespace OpenSSL.Proof.Inferred.SslSslCert

section

open C99 Machine C99.Sem C99.Spec C99.Proof C99.Logic SepLogic SepLogic.PCM

/-- `SSL_CTX_get0_CA_list`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
The postcondition says that the result is canonical and hands the footprint back: a cell
that is only read as it was, any other cell without its value. -/
def SSL_CTX_get0_CA_list_inferred_spec (tags : TypeEnv) : PCMFnSpec where
  paramTys := OpenSSL.Ssl.SslCert.sourceTU_fn_SSL_CTX_get0_CA_list.params.map (·.ty)
  retTy := OpenSSL.Ssl.SslCert.sourceTU_fn_SSL_CTX_get0_CA_list.retTy
  ghost := BlockId × Nat × Frac × Val
  pre := fun g args =>
    ⌜args = [.ptr g.1 (Int64.ofInt (g.2.1 : Int))] ∧ g.2.1 + 328 < ptrDiffLimit⌝ ∗
    PointsTo tags g.1 (g.2.1 + 328) g.2.2.1 (.ptr (.structTy "stack_st_X509_NAME")) g.2.2.2
  post := fun g _ rv =>
    ⌜PCMRetCanon OpenSSL.Ssl.SslCert.sourceTU_fn_SSL_CTX_get0_CA_list.retTy rv⌝ ∗
    PointsTo tags g.1 (g.2.1 + 328) g.2.2.1 (.ptr (.structTy "stack_st_X509_NAME")) g.2.2.2

theorem SSL_CTX_get0_CA_list_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat}
    (hfl0 : fieldLayout? prog.tags (.structTy "ssl_ctx_st") "ca_names" = some (328, (.ptr (.structTy "stack_st_X509_NAME")))) :
    PCMBodyValid prog cfg ext n "SSL_CTX_get0_CA_list" OpenSSL.Ssl.SslCert.sourceTU_fn_SSL_CTX_get0_CA_list (SSL_CTX_get0_CA_list_inferred_spec prog.tags) := by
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

/-- `SSL_CTX_get_client_CA_list`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
The postcondition says that the result is canonical and hands the footprint back: a cell
that is only read as it was, any other cell without its value. -/
def SSL_CTX_get_client_CA_list_inferred_spec (tags : TypeEnv) : PCMFnSpec where
  paramTys := OpenSSL.Ssl.SslCert.sourceTU_fn_SSL_CTX_get_client_CA_list.params.map (·.ty)
  retTy := OpenSSL.Ssl.SslCert.sourceTU_fn_SSL_CTX_get_client_CA_list.retTy
  ghost := BlockId × Nat × Frac × Val
  pre := fun g args =>
    ⌜args = [.ptr g.1 (Int64.ofInt (g.2.1 : Int))] ∧ g.2.1 + 336 < ptrDiffLimit⌝ ∗
    PointsTo tags g.1 (g.2.1 + 336) g.2.2.1 (.ptr (.structTy "stack_st_X509_NAME")) g.2.2.2
  post := fun g _ rv =>
    ⌜PCMRetCanon OpenSSL.Ssl.SslCert.sourceTU_fn_SSL_CTX_get_client_CA_list.retTy rv⌝ ∗
    PointsTo tags g.1 (g.2.1 + 336) g.2.2.1 (.ptr (.structTy "stack_st_X509_NAME")) g.2.2.2

theorem SSL_CTX_get_client_CA_list_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat}
    (hfl0 : fieldLayout? prog.tags (.structTy "ssl_ctx_st") "client_ca_names" = some (336, (.ptr (.structTy "stack_st_X509_NAME")))) :
    PCMBodyValid prog cfg ext n "SSL_CTX_get_client_CA_list" OpenSSL.Ssl.SslCert.sourceTU_fn_SSL_CTX_get_client_CA_list (SSL_CTX_get_client_CA_list_inferred_spec prog.tags) := by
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

/-- `ssl_cert_get_cert_store`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
The postcondition says that the result is canonical and hands the footprint back: a cell
that is only read as it was, any other cell without its value. -/
def ssl_cert_get_cert_store_inferred_spec (tags : TypeEnv) : PCMFnSpec where
  paramTys := OpenSSL.Ssl.SslCert.sourceTU_fn_ssl_cert_get_cert_store.params.map (·.ty)
  retTy := OpenSSL.Ssl.SslCert.sourceTU_fn_ssl_cert_get_cert_store.retTy
  ghost := BlockId × Nat × BlockId × Nat × BitVec 32 × Frac × Val × Val
  pre := fun g args =>
    ⌜args = [.ptr g.1 (Int64.ofInt (g.2.1 : Int)), .ptr g.2.2.1 (Int64.ofInt (g.2.2.2.1 : Int)), .int .i32 g.2.2.2.2.1] ∧ g.2.1 + 120 < ptrDiffLimit ∧ g.2.2.2.1 < ptrDiffLimit⌝ ∗
    PointsTo tags g.1 (g.2.1 + 112) g.2.2.2.2.2.1 (.ptr (.typedef "X509_STORE" (.structTy "x509_store_st"))) g.2.2.2.2.2.2.1 ∗
    PointsTo tags g.1 (g.2.1 + 120) g.2.2.2.2.2.1 (.ptr (.typedef "X509_STORE" (.structTy "x509_store_st"))) g.2.2.2.2.2.2.2 ∗
    PointsToAny tags g.2.2.1 (g.2.2.2.1 + 0) (.ptr (.typedef "X509_STORE" (.structTy "x509_store_st")))
  post := fun g _ rv =>
    ⌜PCMRetCanon OpenSSL.Ssl.SslCert.sourceTU_fn_ssl_cert_get_cert_store.retTy rv⌝ ∗
    PointsTo tags g.1 (g.2.1 + 112) g.2.2.2.2.2.1 (.ptr (.typedef "X509_STORE" (.structTy "x509_store_st"))) g.2.2.2.2.2.2.1 ∗
    PointsTo tags g.1 (g.2.1 + 120) g.2.2.2.2.2.1 (.ptr (.typedef "X509_STORE" (.structTy "x509_store_st"))) g.2.2.2.2.2.2.2 ∗
    PointsToAny tags g.2.2.1 (g.2.2.2.1 + 0) (.ptr (.typedef "X509_STORE" (.structTy "x509_store_st")))

theorem ssl_cert_get_cert_store_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat}
    (hfl0 : fieldLayout? prog.tags (.structTy "cert_st") "chain_store" = some (112, (.ptr (.typedef "X509_STORE" (.structTy "x509_store_st")))))
    (hfl1 : fieldLayout? prog.tags (.structTy "cert_st") "verify_store" = some (120, (.ptr (.typedef "X509_STORE" (.structTy "x509_store_st"))))) :
    PCMBodyValid prog cfg ext n "ssl_cert_get_cert_store" OpenSSL.Ssl.SslCert.sourceTU_fn_ssl_cert_get_cert_store (ssl_cert_get_cert_store_inferred_spec prog.tags) := by
  pcm_enter
  rcases _g with ⟨b0, o0, b1, o1, _x2, q, v0, v2⟩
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

/-- `ssl_cert_set_cert_cb`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
The postcondition says that the result is canonical and hands the footprint back: a cell
that is only read as it was, any other cell without its value. -/
def ssl_cert_set_cert_cb_inferred_spec (tags : TypeEnv) : PCMFnSpec where
  paramTys := OpenSSL.Ssl.SslCert.sourceTU_fn_ssl_cert_set_cert_cb.params.map (·.ty)
  retTy := OpenSSL.Ssl.SslCert.sourceTU_fn_ssl_cert_set_cert_cb.retTy
  ghost := BlockId × Nat × Val × BlockId × Nat
  pre := fun g args =>
    ⌜args = [.ptr g.1 (Int64.ofInt (g.2.1 : Int)), g.2.2.1, .ptr g.2.2.2.1 (Int64.ofInt (g.2.2.2.2 : Int))] ∧ g.2.1 + 104 < ptrDiffLimit ∧ g.2.2.2.2 < ptrDiffLimit⌝ ∗
    PointsToAny tags g.1 (g.2.1 + 96) (.fnPtr (.int .i32) [(.ptr (.typedef "SSL" (.structTy "ssl_st"))), (.ptr .void)] false) ∗
    PointsToAny tags g.1 (g.2.1 + 104) (.ptr .void)
  post := fun g _ rv =>
    ⌜PCMRetCanon OpenSSL.Ssl.SslCert.sourceTU_fn_ssl_cert_set_cert_cb.retTy rv⌝ ∗
    PointsToAny tags g.1 (g.2.1 + 96) (.fnPtr (.int .i32) [(.ptr (.typedef "SSL" (.structTy "ssl_st"))), (.ptr .void)] false) ∗
    PointsToAny tags g.1 (g.2.1 + 104) (.ptr .void)

theorem ssl_cert_set_cert_cb_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat}
    (hfl0 : fieldLayout? prog.tags (.structTy "cert_st") "cert_cb" = some (96, (.fnPtr (.int .i32) [(.ptr (.typedef "SSL" (.structTy "ssl_st"))), (.ptr .void)] false)))
    (hfl1 : fieldLayout? prog.tags (.structTy "cert_st") "cert_cb_arg" = some (104, (.ptr .void))) :
    PCMBodyValid prog cfg ext n "ssl_cert_set_cert_cb" OpenSSL.Ssl.SslCert.sourceTU_fn_ssl_cert_set_cert_cb (ssl_cert_set_cert_cb_inferred_spec prog.tags) := by
  pcm_enter
  rcases _g with ⟨b0, o0, _x1, b2, o2⟩
  have ⟨⟨heq, _hlim0, _hlim1⟩, _hSt⟩ := _hSt.elim_pure_sep_right
  dsimp only at heq _hSt _hlim0 _hlim1
  injection heq with _ha0 heq
  injection heq with _ha1 heq
  injection heq with _ha2 _
  subst _ha0
  subst _ha2
  pcm_run

end

end OpenSSL.Proof.Inferred.SslSslCert
