import OpenSSL.Code.ssl.«ssl_sess.c»
import SepLogic.PCM.AutoSegment

/-!
# `ssl/ssl_sess.c`: bodies proved under an inferred footprint

`SSL_CTX_get_client_cert_cb`, `SSL_CTX_get_info_callback`, `SSL_CTX_sess_get_get_cb`,
`SSL_CTX_sess_get_new_cb`, `SSL_CTX_sess_get_remove_cb`, `SSL_CTX_sess_set_get_cb`,
`SSL_CTX_sess_set_new_cb`, `SSL_CTX_sess_set_remove_cb`, `SSL_CTX_set_client_cert_cb`,
`SSL_CTX_set_cookie_generate_cb`, `SSL_CTX_set_cookie_verify_cb`, `SSL_CTX_set_info_callback`,
`SSL_CTX_set_stateless_cookie_generate_cb`, `SSL_CTX_set_stateless_cookie_verify_cb`,
`SSL_SESSION_get0_alpn_selected`, `SSL_SESSION_get0_cipher`, `SSL_SESSION_get0_hostname`,
`SSL_SESSION_get0_id_context`, `SSL_SESSION_get0_peer`, `SSL_SESSION_get0_peer_rpk`,
`SSL_SESSION_get0_ticket`, `SSL_SESSION_get0_ticket_appdata`, `SSL_SESSION_get_compress_id`,
`SSL_SESSION_get_id`, `SSL_SESSION_get_max_early_data`, `SSL_SESSION_get_protocol_version`,
`SSL_SESSION_get_ticket_lifetime_hint`, `SSL_SESSION_has_ticket`, `SSL_SESSION_is_resumable`,
`SSL_SESSION_set_cipher`, `SSL_SESSION_set_protocol_version`.

Each specification and proof below is the output of `pcm_infer_fn` (`SepLogic.PCM.AutoInfer`)
on the function, as printed. The specification owns the cells the body touches and assumes
every pointer it dereferences valid and the cells disjoint, as its docstring says; the struct
layouts it uses are hypotheses. The proof is `pcm_run`.

These theorems are statements about the bodies in the PCM logic and are not conjuncts of the
project's safety goal (`OpenSSL/Safety.lean`).
-/

set_option maxRecDepth 100000
set_option maxHeartbeats 2000000

namespace OpenSSL.Proof.Inferred.SslSslSess

section

open C99 Machine C99.Sem C99.Spec C99.Proof C99.Logic SepLogic SepLogic.PCM

/-- `SSL_CTX_get_client_cert_cb`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
The postcondition says that the result is canonical and hands the footprint back: a cell
that is only read as it was, any other cell without its value. -/
def SSL_CTX_get_client_cert_cb_inferred_spec (tags : TypeEnv) : PCMFnSpec where
  paramTys := OpenSSL.Ssl.SslSess.sourceTU_fn_SSL_CTX_get_client_cert_cb.params.map (·.ty)
  retTy := OpenSSL.Ssl.SslSess.sourceTU_fn_SSL_CTX_get_client_cert_cb.retTy
  ghost := BlockId × Nat × Frac × Val
  pre := fun g args =>
    ⌜args = [.ptr g.1 (Int64.ofInt (g.2.1 : Int))] ∧ g.2.1 + 240 < ptrDiffLimit⌝ ∗
    PointsTo tags g.1 (g.2.1 + 240) g.2.2.1 (.fnPtr (.int .i32) [(.ptr (.typedef "SSL" (.structTy "ssl_st"))), (.ptr (.ptr (.typedef "X509" (.structTy "x509_st")))), (.ptr (.ptr (.typedef "EVP_PKEY" (.structTy "evp_pkey_st"))))] false) g.2.2.2
  post := fun g _ rv =>
    ⌜PCMRetCanon OpenSSL.Ssl.SslSess.sourceTU_fn_SSL_CTX_get_client_cert_cb.retTy rv⌝ ∗
    PointsTo tags g.1 (g.2.1 + 240) g.2.2.1 (.fnPtr (.int .i32) [(.ptr (.typedef "SSL" (.structTy "ssl_st"))), (.ptr (.ptr (.typedef "X509" (.structTy "x509_st")))), (.ptr (.ptr (.typedef "EVP_PKEY" (.structTy "evp_pkey_st"))))] false) g.2.2.2

theorem SSL_CTX_get_client_cert_cb_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat}
    (hfl0 : fieldLayout? prog.tags (.structTy "ssl_ctx_st") "client_cert_cb" = some (240, (.fnPtr (.int .i32) [(.ptr (.typedef "SSL" (.structTy "ssl_st"))), (.ptr (.ptr (.typedef "X509" (.structTy "x509_st")))), (.ptr (.ptr (.typedef "EVP_PKEY" (.structTy "evp_pkey_st"))))] false))) :
    PCMBodyValid prog cfg ext n "SSL_CTX_get_client_cert_cb" OpenSSL.Ssl.SslSess.sourceTU_fn_SSL_CTX_get_client_cert_cb (SSL_CTX_get_client_cert_cb_inferred_spec prog.tags) := by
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

/-- `SSL_CTX_get_info_callback`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
The postcondition says that the result is canonical and hands the footprint back: a cell
that is only read as it was, any other cell without its value. -/
def SSL_CTX_get_info_callback_inferred_spec (tags : TypeEnv) : PCMFnSpec where
  paramTys := OpenSSL.Ssl.SslSess.sourceTU_fn_SSL_CTX_get_info_callback.params.map (·.ty)
  retTy := OpenSSL.Ssl.SslSess.sourceTU_fn_SSL_CTX_get_info_callback.retTy
  ghost := BlockId × Nat × Frac × Val
  pre := fun g args =>
    ⌜args = [.ptr g.1 (Int64.ofInt (g.2.1 : Int))] ∧ g.2.1 + 320 < ptrDiffLimit⌝ ∗
    PointsTo tags g.1 (g.2.1 + 320) g.2.2.1 (.fnPtr .void [(.ptr (.const_ (.typedef "SSL" (.structTy "ssl_st")))), (.int .i32), (.int .i32)] false) g.2.2.2
  post := fun g _ rv =>
    ⌜PCMRetCanon OpenSSL.Ssl.SslSess.sourceTU_fn_SSL_CTX_get_info_callback.retTy rv⌝ ∗
    PointsTo tags g.1 (g.2.1 + 320) g.2.2.1 (.fnPtr .void [(.ptr (.const_ (.typedef "SSL" (.structTy "ssl_st")))), (.int .i32), (.int .i32)] false) g.2.2.2

theorem SSL_CTX_get_info_callback_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat}
    (hfl0 : fieldLayout? prog.tags (.structTy "ssl_ctx_st") "info_callback" = some (320, (.fnPtr .void [(.ptr (.const_ (.typedef "SSL" (.structTy "ssl_st")))), (.int .i32), (.int .i32)] false))) :
    PCMBodyValid prog cfg ext n "SSL_CTX_get_info_callback" OpenSSL.Ssl.SslSess.sourceTU_fn_SSL_CTX_get_info_callback (SSL_CTX_get_info_callback_inferred_spec prog.tags) := by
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

/-- `SSL_CTX_sess_get_get_cb`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
The postcondition says that the result is canonical and hands the footprint back: a cell
that is only read as it was, any other cell without its value. -/
def SSL_CTX_sess_get_get_cb_inferred_spec (tags : TypeEnv) : PCMFnSpec where
  paramTys := OpenSSL.Ssl.SslSess.sourceTU_fn_SSL_CTX_sess_get_get_cb.params.map (·.ty)
  retTy := OpenSSL.Ssl.SslSess.sourceTU_fn_SSL_CTX_sess_get_get_cb.retTy
  ghost := BlockId × Nat × Frac × Val
  pre := fun g args =>
    ⌜args = [.ptr g.1 (Int64.ofInt (g.2.1 : Int))] ∧ g.2.1 + 152 < ptrDiffLimit⌝ ∗
    PointsTo tags g.1 (g.2.1 + 152) g.2.2.1 (.fnPtr (.ptr (.typedef "SSL_SESSION" (.structTy "ssl_session_st"))) [(.ptr (.structTy "ssl_st")), (.ptr (.const_ (.int .u8))), (.int .i32), (.ptr (.int .i32))] false) g.2.2.2
  post := fun g _ rv =>
    ⌜PCMRetCanon OpenSSL.Ssl.SslSess.sourceTU_fn_SSL_CTX_sess_get_get_cb.retTy rv⌝ ∗
    PointsTo tags g.1 (g.2.1 + 152) g.2.2.1 (.fnPtr (.ptr (.typedef "SSL_SESSION" (.structTy "ssl_session_st"))) [(.ptr (.structTy "ssl_st")), (.ptr (.const_ (.int .u8))), (.int .i32), (.ptr (.int .i32))] false) g.2.2.2

theorem SSL_CTX_sess_get_get_cb_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat}
    (hfl0 : fieldLayout? prog.tags (.structTy "ssl_ctx_st") "get_session_cb" = some (152, (.fnPtr (.ptr (.typedef "SSL_SESSION" (.structTy "ssl_session_st"))) [(.ptr (.structTy "ssl_st")), (.ptr (.const_ (.int .u8))), (.int .i32), (.ptr (.int .i32))] false))) :
    PCMBodyValid prog cfg ext n "SSL_CTX_sess_get_get_cb" OpenSSL.Ssl.SslSess.sourceTU_fn_SSL_CTX_sess_get_get_cb (SSL_CTX_sess_get_get_cb_inferred_spec prog.tags) := by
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

/-- `SSL_CTX_sess_get_new_cb`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
The postcondition says that the result is canonical and hands the footprint back: a cell
that is only read as it was, any other cell without its value. -/
def SSL_CTX_sess_get_new_cb_inferred_spec (tags : TypeEnv) : PCMFnSpec where
  paramTys := OpenSSL.Ssl.SslSess.sourceTU_fn_SSL_CTX_sess_get_new_cb.params.map (·.ty)
  retTy := OpenSSL.Ssl.SslSess.sourceTU_fn_SSL_CTX_sess_get_new_cb.retTy
  ghost := BlockId × Nat × Frac × Val
  pre := fun g args =>
    ⌜args = [.ptr g.1 (Int64.ofInt (g.2.1 : Int))] ∧ g.2.1 + 136 < ptrDiffLimit⌝ ∗
    PointsTo tags g.1 (g.2.1 + 136) g.2.2.1 (.fnPtr (.int .i32) [(.ptr (.structTy "ssl_st")), (.ptr (.typedef "SSL_SESSION" (.structTy "ssl_session_st")))] false) g.2.2.2
  post := fun g _ rv =>
    ⌜PCMRetCanon OpenSSL.Ssl.SslSess.sourceTU_fn_SSL_CTX_sess_get_new_cb.retTy rv⌝ ∗
    PointsTo tags g.1 (g.2.1 + 136) g.2.2.1 (.fnPtr (.int .i32) [(.ptr (.structTy "ssl_st")), (.ptr (.typedef "SSL_SESSION" (.structTy "ssl_session_st")))] false) g.2.2.2

theorem SSL_CTX_sess_get_new_cb_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat}
    (hfl0 : fieldLayout? prog.tags (.structTy "ssl_ctx_st") "new_session_cb" = some (136, (.fnPtr (.int .i32) [(.ptr (.structTy "ssl_st")), (.ptr (.typedef "SSL_SESSION" (.structTy "ssl_session_st")))] false))) :
    PCMBodyValid prog cfg ext n "SSL_CTX_sess_get_new_cb" OpenSSL.Ssl.SslSess.sourceTU_fn_SSL_CTX_sess_get_new_cb (SSL_CTX_sess_get_new_cb_inferred_spec prog.tags) := by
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

/-- `SSL_CTX_sess_get_remove_cb`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
The postcondition says that the result is canonical and hands the footprint back: a cell
that is only read as it was, any other cell without its value. -/
def SSL_CTX_sess_get_remove_cb_inferred_spec (tags : TypeEnv) : PCMFnSpec where
  paramTys := OpenSSL.Ssl.SslSess.sourceTU_fn_SSL_CTX_sess_get_remove_cb.params.map (·.ty)
  retTy := OpenSSL.Ssl.SslSess.sourceTU_fn_SSL_CTX_sess_get_remove_cb.retTy
  ghost := BlockId × Nat × Frac × Val
  pre := fun g args =>
    ⌜args = [.ptr g.1 (Int64.ofInt (g.2.1 : Int))] ∧ g.2.1 + 144 < ptrDiffLimit⌝ ∗
    PointsTo tags g.1 (g.2.1 + 144) g.2.2.1 (.fnPtr .void [(.ptr (.structTy "ssl_ctx_st")), (.ptr (.typedef "SSL_SESSION" (.structTy "ssl_session_st")))] false) g.2.2.2
  post := fun g _ rv =>
    ⌜PCMRetCanon OpenSSL.Ssl.SslSess.sourceTU_fn_SSL_CTX_sess_get_remove_cb.retTy rv⌝ ∗
    PointsTo tags g.1 (g.2.1 + 144) g.2.2.1 (.fnPtr .void [(.ptr (.structTy "ssl_ctx_st")), (.ptr (.typedef "SSL_SESSION" (.structTy "ssl_session_st")))] false) g.2.2.2

theorem SSL_CTX_sess_get_remove_cb_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat}
    (hfl0 : fieldLayout? prog.tags (.structTy "ssl_ctx_st") "remove_session_cb" = some (144, (.fnPtr .void [(.ptr (.structTy "ssl_ctx_st")), (.ptr (.typedef "SSL_SESSION" (.structTy "ssl_session_st")))] false))) :
    PCMBodyValid prog cfg ext n "SSL_CTX_sess_get_remove_cb" OpenSSL.Ssl.SslSess.sourceTU_fn_SSL_CTX_sess_get_remove_cb (SSL_CTX_sess_get_remove_cb_inferred_spec prog.tags) := by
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

/-- `SSL_CTX_sess_set_get_cb`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
The postcondition says that the result is canonical and hands the footprint back: a cell
that is only read as it was, any other cell without its value. -/
def SSL_CTX_sess_set_get_cb_inferred_spec (tags : TypeEnv) : PCMFnSpec where
  paramTys := OpenSSL.Ssl.SslSess.sourceTU_fn_SSL_CTX_sess_set_get_cb.params.map (·.ty)
  retTy := OpenSSL.Ssl.SslSess.sourceTU_fn_SSL_CTX_sess_set_get_cb.retTy
  ghost := BlockId × Nat × Val
  pre := fun g args =>
    ⌜args = [.ptr g.1 (Int64.ofInt (g.2.1 : Int)), g.2.2] ∧ g.2.1 + 152 < ptrDiffLimit⌝ ∗
    PointsToAny tags g.1 (g.2.1 + 152) (.fnPtr (.ptr (.typedef "SSL_SESSION" (.structTy "ssl_session_st"))) [(.ptr (.structTy "ssl_st")), (.ptr (.const_ (.int .u8))), (.int .i32), (.ptr (.int .i32))] false)
  post := fun g _ rv =>
    ⌜PCMRetCanon OpenSSL.Ssl.SslSess.sourceTU_fn_SSL_CTX_sess_set_get_cb.retTy rv⌝ ∗
    PointsToAny tags g.1 (g.2.1 + 152) (.fnPtr (.ptr (.typedef "SSL_SESSION" (.structTy "ssl_session_st"))) [(.ptr (.structTy "ssl_st")), (.ptr (.const_ (.int .u8))), (.int .i32), (.ptr (.int .i32))] false)

theorem SSL_CTX_sess_set_get_cb_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat}
    (hfl0 : fieldLayout? prog.tags (.structTy "ssl_ctx_st") "get_session_cb" = some (152, (.fnPtr (.ptr (.typedef "SSL_SESSION" (.structTy "ssl_session_st"))) [(.ptr (.structTy "ssl_st")), (.ptr (.const_ (.int .u8))), (.int .i32), (.ptr (.int .i32))] false))) :
    PCMBodyValid prog cfg ext n "SSL_CTX_sess_set_get_cb" OpenSSL.Ssl.SslSess.sourceTU_fn_SSL_CTX_sess_set_get_cb (SSL_CTX_sess_set_get_cb_inferred_spec prog.tags) := by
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

/-- `SSL_CTX_sess_set_new_cb`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
The postcondition says that the result is canonical and hands the footprint back: a cell
that is only read as it was, any other cell without its value. -/
def SSL_CTX_sess_set_new_cb_inferred_spec (tags : TypeEnv) : PCMFnSpec where
  paramTys := OpenSSL.Ssl.SslSess.sourceTU_fn_SSL_CTX_sess_set_new_cb.params.map (·.ty)
  retTy := OpenSSL.Ssl.SslSess.sourceTU_fn_SSL_CTX_sess_set_new_cb.retTy
  ghost := BlockId × Nat × Val
  pre := fun g args =>
    ⌜args = [.ptr g.1 (Int64.ofInt (g.2.1 : Int)), g.2.2] ∧ g.2.1 + 136 < ptrDiffLimit⌝ ∗
    PointsToAny tags g.1 (g.2.1 + 136) (.fnPtr (.int .i32) [(.ptr (.structTy "ssl_st")), (.ptr (.typedef "SSL_SESSION" (.structTy "ssl_session_st")))] false)
  post := fun g _ rv =>
    ⌜PCMRetCanon OpenSSL.Ssl.SslSess.sourceTU_fn_SSL_CTX_sess_set_new_cb.retTy rv⌝ ∗
    PointsToAny tags g.1 (g.2.1 + 136) (.fnPtr (.int .i32) [(.ptr (.structTy "ssl_st")), (.ptr (.typedef "SSL_SESSION" (.structTy "ssl_session_st")))] false)

theorem SSL_CTX_sess_set_new_cb_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat}
    (hfl0 : fieldLayout? prog.tags (.structTy "ssl_ctx_st") "new_session_cb" = some (136, (.fnPtr (.int .i32) [(.ptr (.structTy "ssl_st")), (.ptr (.typedef "SSL_SESSION" (.structTy "ssl_session_st")))] false))) :
    PCMBodyValid prog cfg ext n "SSL_CTX_sess_set_new_cb" OpenSSL.Ssl.SslSess.sourceTU_fn_SSL_CTX_sess_set_new_cb (SSL_CTX_sess_set_new_cb_inferred_spec prog.tags) := by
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

/-- `SSL_CTX_sess_set_remove_cb`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
The postcondition says that the result is canonical and hands the footprint back: a cell
that is only read as it was, any other cell without its value. -/
def SSL_CTX_sess_set_remove_cb_inferred_spec (tags : TypeEnv) : PCMFnSpec where
  paramTys := OpenSSL.Ssl.SslSess.sourceTU_fn_SSL_CTX_sess_set_remove_cb.params.map (·.ty)
  retTy := OpenSSL.Ssl.SslSess.sourceTU_fn_SSL_CTX_sess_set_remove_cb.retTy
  ghost := BlockId × Nat × Val
  pre := fun g args =>
    ⌜args = [.ptr g.1 (Int64.ofInt (g.2.1 : Int)), g.2.2] ∧ g.2.1 + 144 < ptrDiffLimit⌝ ∗
    PointsToAny tags g.1 (g.2.1 + 144) (.fnPtr .void [(.ptr (.structTy "ssl_ctx_st")), (.ptr (.typedef "SSL_SESSION" (.structTy "ssl_session_st")))] false)
  post := fun g _ rv =>
    ⌜PCMRetCanon OpenSSL.Ssl.SslSess.sourceTU_fn_SSL_CTX_sess_set_remove_cb.retTy rv⌝ ∗
    PointsToAny tags g.1 (g.2.1 + 144) (.fnPtr .void [(.ptr (.structTy "ssl_ctx_st")), (.ptr (.typedef "SSL_SESSION" (.structTy "ssl_session_st")))] false)

theorem SSL_CTX_sess_set_remove_cb_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat}
    (hfl0 : fieldLayout? prog.tags (.structTy "ssl_ctx_st") "remove_session_cb" = some (144, (.fnPtr .void [(.ptr (.structTy "ssl_ctx_st")), (.ptr (.typedef "SSL_SESSION" (.structTy "ssl_session_st")))] false))) :
    PCMBodyValid prog cfg ext n "SSL_CTX_sess_set_remove_cb" OpenSSL.Ssl.SslSess.sourceTU_fn_SSL_CTX_sess_set_remove_cb (SSL_CTX_sess_set_remove_cb_inferred_spec prog.tags) := by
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

/-- `SSL_CTX_set_client_cert_cb`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
The postcondition says that the result is canonical and hands the footprint back: a cell
that is only read as it was, any other cell without its value. -/
def SSL_CTX_set_client_cert_cb_inferred_spec (tags : TypeEnv) : PCMFnSpec where
  paramTys := OpenSSL.Ssl.SslSess.sourceTU_fn_SSL_CTX_set_client_cert_cb.params.map (·.ty)
  retTy := OpenSSL.Ssl.SslSess.sourceTU_fn_SSL_CTX_set_client_cert_cb.retTy
  ghost := BlockId × Nat × Val
  pre := fun g args =>
    ⌜args = [.ptr g.1 (Int64.ofInt (g.2.1 : Int)), g.2.2] ∧ g.2.1 + 240 < ptrDiffLimit⌝ ∗
    PointsToAny tags g.1 (g.2.1 + 240) (.fnPtr (.int .i32) [(.ptr (.typedef "SSL" (.structTy "ssl_st"))), (.ptr (.ptr (.typedef "X509" (.structTy "x509_st")))), (.ptr (.ptr (.typedef "EVP_PKEY" (.structTy "evp_pkey_st"))))] false)
  post := fun g _ rv =>
    ⌜PCMRetCanon OpenSSL.Ssl.SslSess.sourceTU_fn_SSL_CTX_set_client_cert_cb.retTy rv⌝ ∗
    PointsToAny tags g.1 (g.2.1 + 240) (.fnPtr (.int .i32) [(.ptr (.typedef "SSL" (.structTy "ssl_st"))), (.ptr (.ptr (.typedef "X509" (.structTy "x509_st")))), (.ptr (.ptr (.typedef "EVP_PKEY" (.structTy "evp_pkey_st"))))] false)

theorem SSL_CTX_set_client_cert_cb_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat}
    (hfl0 : fieldLayout? prog.tags (.structTy "ssl_ctx_st") "client_cert_cb" = some (240, (.fnPtr (.int .i32) [(.ptr (.typedef "SSL" (.structTy "ssl_st"))), (.ptr (.ptr (.typedef "X509" (.structTy "x509_st")))), (.ptr (.ptr (.typedef "EVP_PKEY" (.structTy "evp_pkey_st"))))] false))) :
    PCMBodyValid prog cfg ext n "SSL_CTX_set_client_cert_cb" OpenSSL.Ssl.SslSess.sourceTU_fn_SSL_CTX_set_client_cert_cb (SSL_CTX_set_client_cert_cb_inferred_spec prog.tags) := by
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

/-- `SSL_CTX_set_cookie_generate_cb`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
The postcondition says that the result is canonical and hands the footprint back: a cell
that is only read as it was, any other cell without its value. -/
def SSL_CTX_set_cookie_generate_cb_inferred_spec (tags : TypeEnv) : PCMFnSpec where
  paramTys := OpenSSL.Ssl.SslSess.sourceTU_fn_SSL_CTX_set_cookie_generate_cb.params.map (·.ty)
  retTy := OpenSSL.Ssl.SslSess.sourceTU_fn_SSL_CTX_set_cookie_generate_cb.retTy
  ghost := BlockId × Nat × Val
  pre := fun g args =>
    ⌜args = [.ptr g.1 (Int64.ofInt (g.2.1 : Int)), g.2.2] ∧ g.2.1 + 248 < ptrDiffLimit⌝ ∗
    PointsToAny tags g.1 (g.2.1 + 248) (.fnPtr (.int .i32) [(.ptr (.typedef "SSL" (.structTy "ssl_st"))), (.ptr (.int .u8)), (.ptr (.int .u32))] false)
  post := fun g _ rv =>
    ⌜PCMRetCanon OpenSSL.Ssl.SslSess.sourceTU_fn_SSL_CTX_set_cookie_generate_cb.retTy rv⌝ ∗
    PointsToAny tags g.1 (g.2.1 + 248) (.fnPtr (.int .i32) [(.ptr (.typedef "SSL" (.structTy "ssl_st"))), (.ptr (.int .u8)), (.ptr (.int .u32))] false)

theorem SSL_CTX_set_cookie_generate_cb_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat}
    (hfl0 : fieldLayout? prog.tags (.structTy "ssl_ctx_st") "app_gen_cookie_cb" = some (248, (.fnPtr (.int .i32) [(.ptr (.typedef "SSL" (.structTy "ssl_st"))), (.ptr (.int .u8)), (.ptr (.int .u32))] false))) :
    PCMBodyValid prog cfg ext n "SSL_CTX_set_cookie_generate_cb" OpenSSL.Ssl.SslSess.sourceTU_fn_SSL_CTX_set_cookie_generate_cb (SSL_CTX_set_cookie_generate_cb_inferred_spec prog.tags) := by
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

/-- `SSL_CTX_set_cookie_verify_cb`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
The postcondition says that the result is canonical and hands the footprint back: a cell
that is only read as it was, any other cell without its value. -/
def SSL_CTX_set_cookie_verify_cb_inferred_spec (tags : TypeEnv) : PCMFnSpec where
  paramTys := OpenSSL.Ssl.SslSess.sourceTU_fn_SSL_CTX_set_cookie_verify_cb.params.map (·.ty)
  retTy := OpenSSL.Ssl.SslSess.sourceTU_fn_SSL_CTX_set_cookie_verify_cb.retTy
  ghost := BlockId × Nat × Val
  pre := fun g args =>
    ⌜args = [.ptr g.1 (Int64.ofInt (g.2.1 : Int)), g.2.2] ∧ g.2.1 + 256 < ptrDiffLimit⌝ ∗
    PointsToAny tags g.1 (g.2.1 + 256) (.fnPtr (.int .i32) [(.ptr (.typedef "SSL" (.structTy "ssl_st"))), (.ptr (.const_ (.int .u8))), (.int .u32)] false)
  post := fun g _ rv =>
    ⌜PCMRetCanon OpenSSL.Ssl.SslSess.sourceTU_fn_SSL_CTX_set_cookie_verify_cb.retTy rv⌝ ∗
    PointsToAny tags g.1 (g.2.1 + 256) (.fnPtr (.int .i32) [(.ptr (.typedef "SSL" (.structTy "ssl_st"))), (.ptr (.const_ (.int .u8))), (.int .u32)] false)

theorem SSL_CTX_set_cookie_verify_cb_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat}
    (hfl0 : fieldLayout? prog.tags (.structTy "ssl_ctx_st") "app_verify_cookie_cb" = some (256, (.fnPtr (.int .i32) [(.ptr (.typedef "SSL" (.structTy "ssl_st"))), (.ptr (.const_ (.int .u8))), (.int .u32)] false))) :
    PCMBodyValid prog cfg ext n "SSL_CTX_set_cookie_verify_cb" OpenSSL.Ssl.SslSess.sourceTU_fn_SSL_CTX_set_cookie_verify_cb (SSL_CTX_set_cookie_verify_cb_inferred_spec prog.tags) := by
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

/-- `SSL_CTX_set_info_callback`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
The postcondition says that the result is canonical and hands the footprint back: a cell
that is only read as it was, any other cell without its value. -/
def SSL_CTX_set_info_callback_inferred_spec (tags : TypeEnv) : PCMFnSpec where
  paramTys := OpenSSL.Ssl.SslSess.sourceTU_fn_SSL_CTX_set_info_callback.params.map (·.ty)
  retTy := OpenSSL.Ssl.SslSess.sourceTU_fn_SSL_CTX_set_info_callback.retTy
  ghost := BlockId × Nat × Val
  pre := fun g args =>
    ⌜args = [.ptr g.1 (Int64.ofInt (g.2.1 : Int)), g.2.2] ∧ g.2.1 + 320 < ptrDiffLimit⌝ ∗
    PointsToAny tags g.1 (g.2.1 + 320) (.fnPtr .void [(.ptr (.const_ (.typedef "SSL" (.structTy "ssl_st")))), (.int .i32), (.int .i32)] false)
  post := fun g _ rv =>
    ⌜PCMRetCanon OpenSSL.Ssl.SslSess.sourceTU_fn_SSL_CTX_set_info_callback.retTy rv⌝ ∗
    PointsToAny tags g.1 (g.2.1 + 320) (.fnPtr .void [(.ptr (.const_ (.typedef "SSL" (.structTy "ssl_st")))), (.int .i32), (.int .i32)] false)

theorem SSL_CTX_set_info_callback_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat}
    (hfl0 : fieldLayout? prog.tags (.structTy "ssl_ctx_st") "info_callback" = some (320, (.fnPtr .void [(.ptr (.const_ (.typedef "SSL" (.structTy "ssl_st")))), (.int .i32), (.int .i32)] false))) :
    PCMBodyValid prog cfg ext n "SSL_CTX_set_info_callback" OpenSSL.Ssl.SslSess.sourceTU_fn_SSL_CTX_set_info_callback (SSL_CTX_set_info_callback_inferred_spec prog.tags) := by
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

/-- `SSL_CTX_set_stateless_cookie_generate_cb`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
The postcondition says that the result is canonical and hands the footprint back: a cell
that is only read as it was, any other cell without its value. -/
def SSL_CTX_set_stateless_cookie_generate_cb_inferred_spec (tags : TypeEnv) : PCMFnSpec where
  paramTys := OpenSSL.Ssl.SslSess.sourceTU_fn_SSL_CTX_set_stateless_cookie_generate_cb.params.map (·.ty)
  retTy := OpenSSL.Ssl.SslSess.sourceTU_fn_SSL_CTX_set_stateless_cookie_generate_cb.retTy
  ghost := BlockId × Nat × Val
  pre := fun g args =>
    ⌜args = [.ptr g.1 (Int64.ofInt (g.2.1 : Int)), g.2.2] ∧ g.2.1 + 264 < ptrDiffLimit⌝ ∗
    PointsToAny tags g.1 (g.2.1 + 264) (.fnPtr (.int .i32) [(.ptr (.typedef "SSL" (.structTy "ssl_st"))), (.ptr (.int .u8)), (.ptr (.typedef "size_t" (.int .u64)))] false)
  post := fun g _ rv =>
    ⌜PCMRetCanon OpenSSL.Ssl.SslSess.sourceTU_fn_SSL_CTX_set_stateless_cookie_generate_cb.retTy rv⌝ ∗
    PointsToAny tags g.1 (g.2.1 + 264) (.fnPtr (.int .i32) [(.ptr (.typedef "SSL" (.structTy "ssl_st"))), (.ptr (.int .u8)), (.ptr (.typedef "size_t" (.int .u64)))] false)

theorem SSL_CTX_set_stateless_cookie_generate_cb_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat}
    (hfl0 : fieldLayout? prog.tags (.structTy "ssl_ctx_st") "gen_stateless_cookie_cb" = some (264, (.fnPtr (.int .i32) [(.ptr (.typedef "SSL" (.structTy "ssl_st"))), (.ptr (.int .u8)), (.ptr (.typedef "size_t" (.int .u64)))] false))) :
    PCMBodyValid prog cfg ext n "SSL_CTX_set_stateless_cookie_generate_cb" OpenSSL.Ssl.SslSess.sourceTU_fn_SSL_CTX_set_stateless_cookie_generate_cb (SSL_CTX_set_stateless_cookie_generate_cb_inferred_spec prog.tags) := by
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

/-- `SSL_CTX_set_stateless_cookie_verify_cb`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
The postcondition says that the result is canonical and hands the footprint back: a cell
that is only read as it was, any other cell without its value. -/
def SSL_CTX_set_stateless_cookie_verify_cb_inferred_spec (tags : TypeEnv) : PCMFnSpec where
  paramTys := OpenSSL.Ssl.SslSess.sourceTU_fn_SSL_CTX_set_stateless_cookie_verify_cb.params.map (·.ty)
  retTy := OpenSSL.Ssl.SslSess.sourceTU_fn_SSL_CTX_set_stateless_cookie_verify_cb.retTy
  ghost := BlockId × Nat × Val
  pre := fun g args =>
    ⌜args = [.ptr g.1 (Int64.ofInt (g.2.1 : Int)), g.2.2] ∧ g.2.1 + 272 < ptrDiffLimit⌝ ∗
    PointsToAny tags g.1 (g.2.1 + 272) (.fnPtr (.int .i32) [(.ptr (.typedef "SSL" (.structTy "ssl_st"))), (.ptr (.const_ (.int .u8))), (.typedef "size_t" (.int .u64))] false)
  post := fun g _ rv =>
    ⌜PCMRetCanon OpenSSL.Ssl.SslSess.sourceTU_fn_SSL_CTX_set_stateless_cookie_verify_cb.retTy rv⌝ ∗
    PointsToAny tags g.1 (g.2.1 + 272) (.fnPtr (.int .i32) [(.ptr (.typedef "SSL" (.structTy "ssl_st"))), (.ptr (.const_ (.int .u8))), (.typedef "size_t" (.int .u64))] false)

theorem SSL_CTX_set_stateless_cookie_verify_cb_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat}
    (hfl0 : fieldLayout? prog.tags (.structTy "ssl_ctx_st") "verify_stateless_cookie_cb" = some (272, (.fnPtr (.int .i32) [(.ptr (.typedef "SSL" (.structTy "ssl_st"))), (.ptr (.const_ (.int .u8))), (.typedef "size_t" (.int .u64))] false))) :
    PCMBodyValid prog cfg ext n "SSL_CTX_set_stateless_cookie_verify_cb" OpenSSL.Ssl.SslSess.sourceTU_fn_SSL_CTX_set_stateless_cookie_verify_cb (SSL_CTX_set_stateless_cookie_verify_cb_inferred_spec prog.tags) := by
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

/-- `SSL_SESSION_get0_alpn_selected`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
The postcondition says that the result is canonical and hands the footprint back: a cell
that is only read as it was, any other cell without its value. -/
def SSL_SESSION_get0_alpn_selected_inferred_spec (tags : TypeEnv) : PCMFnSpec where
  paramTys := OpenSSL.Ssl.SslSess.sourceTU_fn_SSL_SESSION_get0_alpn_selected.params.map (·.ty)
  retTy := OpenSSL.Ssl.SslSess.sourceTU_fn_SSL_SESSION_get0_alpn_selected.retTy
  ghost := BlockId × Nat × BlockId × Nat × BlockId × Nat × Frac × Val × BitVec 64
  pre := fun g args =>
    ⌜args = [.ptr g.1 (Int64.ofInt (g.2.1 : Int)), .ptr g.2.2.1 (Int64.ofInt (g.2.2.2.1 : Int)), .ptr g.2.2.2.2.1 (Int64.ofInt (g.2.2.2.2.2.1 : Int))] ∧ g.2.1 + 848 < ptrDiffLimit ∧ g.2.2.2.1 < ptrDiffLimit ∧ g.2.2.2.2.2.1 < ptrDiffLimit⌝ ∗
    PointsTo tags g.1 (g.2.1 + 840) g.2.2.2.2.2.2.1 (.ptr (.int .u8)) g.2.2.2.2.2.2.2.1 ∗
    PointsTo tags g.1 (g.2.1 + 848) g.2.2.2.2.2.2.1 (.typedef "size_t" (.int .u64)) (.int .u64 g.2.2.2.2.2.2.2.2) ∗
    PointsToAny tags g.2.2.1 (g.2.2.2.1 + 0) (.ptr (.const_ (.int .u8))) ∗
    PointsToAny tags g.2.2.2.2.1 (g.2.2.2.2.2.1 + 0) (.typedef "size_t" (.int .u64))
  post := fun g _ rv =>
    ⌜PCMRetCanon OpenSSL.Ssl.SslSess.sourceTU_fn_SSL_SESSION_get0_alpn_selected.retTy rv⌝ ∗
    PointsTo tags g.1 (g.2.1 + 840) g.2.2.2.2.2.2.1 (.ptr (.int .u8)) g.2.2.2.2.2.2.2.1 ∗
    PointsTo tags g.1 (g.2.1 + 848) g.2.2.2.2.2.2.1 (.typedef "size_t" (.int .u64)) (.int .u64 g.2.2.2.2.2.2.2.2) ∗
    PointsToAny tags g.2.2.1 (g.2.2.2.1 + 0) (.ptr (.const_ (.int .u8))) ∗
    PointsToAny tags g.2.2.2.2.1 (g.2.2.2.2.2.1 + 0) (.typedef "size_t" (.int .u64))

theorem SSL_SESSION_get0_alpn_selected_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat}
    (hfl0 : fieldLayout? prog.tags (.structTy "ssl_session_st") "ext" = some (800, (.anonStruct [("hostname", (.ptr (.int .i8))), ("tick", (.ptr (.int .u8))), ("ticklen", (.typedef "size_t" (.int .u64))), ("tick_lifetime_hint", (.int .u64)), ("tick_age_add", (.typedef "uint32_t" (.typedef "__uint32_t" (.int .u32)))), ("max_early_data", (.typedef "uint32_t" (.typedef "__uint32_t" (.int .u32)))), ("alpn_selected", (.ptr (.int .u8))), ("alpn_selected_len", (.typedef "size_t" (.int .u64))), ("max_fragment_len_mode", (.typedef "uint8_t" (.typedef "__uint8_t" (.int .u8))))])))
    (hfl1 : fieldLayout? prog.tags (.anonStruct [("hostname", (.ptr (.int .i8))), ("tick", (.ptr (.int .u8))), ("ticklen", (.typedef "size_t" (.int .u64))), ("tick_lifetime_hint", (.int .u64)), ("tick_age_add", (.typedef "uint32_t" (.typedef "__uint32_t" (.int .u32)))), ("max_early_data", (.typedef "uint32_t" (.typedef "__uint32_t" (.int .u32)))), ("alpn_selected", (.ptr (.int .u8))), ("alpn_selected_len", (.typedef "size_t" (.int .u64))), ("max_fragment_len_mode", (.typedef "uint8_t" (.typedef "__uint8_t" (.int .u8))))]) "alpn_selected" = some (40, (.ptr (.int .u8))))
    (hfl2 : fieldLayout? prog.tags (.anonStruct [("hostname", (.ptr (.int .i8))), ("tick", (.ptr (.int .u8))), ("ticklen", (.typedef "size_t" (.int .u64))), ("tick_lifetime_hint", (.int .u64)), ("tick_age_add", (.typedef "uint32_t" (.typedef "__uint32_t" (.int .u32)))), ("max_early_data", (.typedef "uint32_t" (.typedef "__uint32_t" (.int .u32)))), ("alpn_selected", (.ptr (.int .u8))), ("alpn_selected_len", (.typedef "size_t" (.int .u64))), ("max_fragment_len_mode", (.typedef "uint8_t" (.typedef "__uint8_t" (.int .u8))))]) "alpn_selected_len" = some (48, (.typedef "size_t" (.int .u64)))) :
    PCMBodyValid prog cfg ext n "SSL_SESSION_get0_alpn_selected" OpenSSL.Ssl.SslSess.sourceTU_fn_SSL_SESSION_get0_alpn_selected (SSL_SESSION_get0_alpn_selected_inferred_spec prog.tags) := by
  pcm_enter
  rcases _g with ⟨b0, o0, b1, o1, b2, o2, q, v0, v2⟩
  have ⟨⟨heq, _hlim0, _hlim1, _hlim2⟩, _hSt⟩ := _hSt.elim_pure_sep_right
  dsimp only at heq _hSt _hlim0 _hlim1 _hlim2
  injection heq with _ha0 heq
  injection heq with _ha1 heq
  injection heq with _ha2 _
  subst _ha0
  subst _ha1
  subst _ha2
  pcm_run

end

section

open C99 Machine C99.Sem C99.Spec C99.Proof C99.Logic SepLogic SepLogic.PCM

/-- `SSL_SESSION_get0_cipher`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
The postcondition says that the result is canonical and hands the footprint back: a cell
that is only read as it was, any other cell without its value. -/
def SSL_SESSION_get0_cipher_inferred_spec (tags : TypeEnv) : PCMFnSpec where
  paramTys := OpenSSL.Ssl.SslSess.sourceTU_fn_SSL_SESSION_get0_cipher.params.map (·.ty)
  retTy := OpenSSL.Ssl.SslSess.sourceTU_fn_SSL_SESSION_get0_cipher.retTy
  ghost := BlockId × Nat × Frac × Val
  pre := fun g args =>
    ⌜args = [.ptr g.1 (Int64.ofInt (g.2.1 : Int))] ∧ g.2.1 + 760 < ptrDiffLimit⌝ ∗
    PointsTo tags g.1 (g.2.1 + 760) g.2.2.1 (.ptr (.const_ (.typedef "SSL_CIPHER" (.structTy "ssl_cipher_st")))) g.2.2.2
  post := fun g _ rv =>
    ⌜PCMRetCanon OpenSSL.Ssl.SslSess.sourceTU_fn_SSL_SESSION_get0_cipher.retTy rv⌝ ∗
    PointsTo tags g.1 (g.2.1 + 760) g.2.2.1 (.ptr (.const_ (.typedef "SSL_CIPHER" (.structTy "ssl_cipher_st")))) g.2.2.2

theorem SSL_SESSION_get0_cipher_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat}
    (hfl0 : fieldLayout? prog.tags (.structTy "ssl_session_st") "cipher" = some (760, (.ptr (.const_ (.typedef "SSL_CIPHER" (.structTy "ssl_cipher_st")))))) :
    PCMBodyValid prog cfg ext n "SSL_SESSION_get0_cipher" OpenSSL.Ssl.SslSess.sourceTU_fn_SSL_SESSION_get0_cipher (SSL_SESSION_get0_cipher_inferred_spec prog.tags) := by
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

/-- `SSL_SESSION_get0_hostname`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
The postcondition says that the result is canonical and hands the footprint back: a cell
that is only read as it was, any other cell without its value. -/
def SSL_SESSION_get0_hostname_inferred_spec (tags : TypeEnv) : PCMFnSpec where
  paramTys := OpenSSL.Ssl.SslSess.sourceTU_fn_SSL_SESSION_get0_hostname.params.map (·.ty)
  retTy := OpenSSL.Ssl.SslSess.sourceTU_fn_SSL_SESSION_get0_hostname.retTy
  ghost := BlockId × Nat × Frac × Val
  pre := fun g args =>
    ⌜args = [.ptr g.1 (Int64.ofInt (g.2.1 : Int))] ∧ g.2.1 + 800 < ptrDiffLimit⌝ ∗
    PointsTo tags g.1 (g.2.1 + 800) g.2.2.1 (.ptr (.int .i8)) g.2.2.2
  post := fun g _ rv =>
    ⌜PCMRetCanon OpenSSL.Ssl.SslSess.sourceTU_fn_SSL_SESSION_get0_hostname.retTy rv⌝ ∗
    PointsTo tags g.1 (g.2.1 + 800) g.2.2.1 (.ptr (.int .i8)) g.2.2.2

theorem SSL_SESSION_get0_hostname_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat}
    (hfl0 : fieldLayout? prog.tags (.structTy "ssl_session_st") "ext" = some (800, (.anonStruct [("hostname", (.ptr (.int .i8))), ("tick", (.ptr (.int .u8))), ("ticklen", (.typedef "size_t" (.int .u64))), ("tick_lifetime_hint", (.int .u64)), ("tick_age_add", (.typedef "uint32_t" (.typedef "__uint32_t" (.int .u32)))), ("max_early_data", (.typedef "uint32_t" (.typedef "__uint32_t" (.int .u32)))), ("alpn_selected", (.ptr (.int .u8))), ("alpn_selected_len", (.typedef "size_t" (.int .u64))), ("max_fragment_len_mode", (.typedef "uint8_t" (.typedef "__uint8_t" (.int .u8))))])))
    (hfl1 : fieldLayout? prog.tags (.anonStruct [("hostname", (.ptr (.int .i8))), ("tick", (.ptr (.int .u8))), ("ticklen", (.typedef "size_t" (.int .u64))), ("tick_lifetime_hint", (.int .u64)), ("tick_age_add", (.typedef "uint32_t" (.typedef "__uint32_t" (.int .u32)))), ("max_early_data", (.typedef "uint32_t" (.typedef "__uint32_t" (.int .u32)))), ("alpn_selected", (.ptr (.int .u8))), ("alpn_selected_len", (.typedef "size_t" (.int .u64))), ("max_fragment_len_mode", (.typedef "uint8_t" (.typedef "__uint8_t" (.int .u8))))]) "hostname" = some (0, (.ptr (.int .i8)))) :
    PCMBodyValid prog cfg ext n "SSL_SESSION_get0_hostname" OpenSSL.Ssl.SslSess.sourceTU_fn_SSL_SESSION_get0_hostname (SSL_SESSION_get0_hostname_inferred_spec prog.tags) := by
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

/-- `SSL_SESSION_get0_id_context`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
The postcondition says that the result is canonical and hands the footprint back: a cell
that is only read as it was, any other cell without its value. -/
def SSL_SESSION_get0_id_context_inferred_spec (tags : TypeEnv) : PCMFnSpec where
  paramTys := OpenSSL.Ssl.SslSess.sourceTU_fn_SSL_SESSION_get0_id_context.params.map (·.ty)
  retTy := OpenSSL.Ssl.SslSess.sourceTU_fn_SSL_SESSION_get0_id_context.retTy
  ghost := BlockId × Nat × BlockId × Nat × Frac × BitVec 64
  pre := fun g args =>
    ⌜args = [.ptr g.1 (Int64.ofInt (g.2.1 : Int)), .ptr g.2.2.1 (Int64.ofInt (g.2.2.2.1 : Int))] ∧ g.2.1 + 632 < ptrDiffLimit ∧ g.2.2.2.1 < ptrDiffLimit⌝ ∗
    PointsTo tags g.1 (g.2.1 + 632) g.2.2.2.2.1 (.typedef "size_t" (.int .u64)) (.int .u64 g.2.2.2.2.2) ∗
    PointsToAny tags g.2.2.1 (g.2.2.2.1 + 0) (.int .u32)
  post := fun g _ rv =>
    ⌜PCMRetCanon OpenSSL.Ssl.SslSess.sourceTU_fn_SSL_SESSION_get0_id_context.retTy rv⌝ ∗
    PointsTo tags g.1 (g.2.1 + 632) g.2.2.2.2.1 (.typedef "size_t" (.int .u64)) (.int .u64 g.2.2.2.2.2) ∗
    PointsToAny tags g.2.2.1 (g.2.2.2.1 + 0) (.int .u32)

theorem SSL_SESSION_get0_id_context_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat}
    (hfl0 : fieldLayout? prog.tags (.structTy "ssl_session_st") "sid_ctx_length" = some (632, (.typedef "size_t" (.int .u64))))
    (hfl1 : fieldLayout? prog.tags (.structTy "ssl_session_st") "sid_ctx" = some (640, (.array (.int .u8) (some 32)))) :
    PCMBodyValid prog cfg ext n "SSL_SESSION_get0_id_context" OpenSSL.Ssl.SslSess.sourceTU_fn_SSL_SESSION_get0_id_context (SSL_SESSION_get0_id_context_inferred_spec prog.tags) := by
  pcm_enter
  rcases _g with ⟨b0, o0, b1, o1, q, v0⟩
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

/-- `SSL_SESSION_get0_peer`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
The postcondition says that the result is canonical and hands the footprint back: a cell
that is only read as it was, any other cell without its value. -/
def SSL_SESSION_get0_peer_inferred_spec (tags : TypeEnv) : PCMFnSpec where
  paramTys := OpenSSL.Ssl.SslSess.sourceTU_fn_SSL_SESSION_get0_peer.params.map (·.ty)
  retTy := OpenSSL.Ssl.SslSess.sourceTU_fn_SSL_SESSION_get0_peer.retTy
  ghost := BlockId × Nat × Frac × Val
  pre := fun g args =>
    ⌜args = [.ptr g.1 (Int64.ofInt (g.2.1 : Int))] ∧ g.2.1 + 704 < ptrDiffLimit⌝ ∗
    PointsTo tags g.1 (g.2.1 + 704) g.2.2.1 (.ptr (.typedef "X509" (.structTy "x509_st"))) g.2.2.2
  post := fun g _ rv =>
    ⌜PCMRetCanon OpenSSL.Ssl.SslSess.sourceTU_fn_SSL_SESSION_get0_peer.retTy rv⌝ ∗
    PointsTo tags g.1 (g.2.1 + 704) g.2.2.1 (.ptr (.typedef "X509" (.structTy "x509_st"))) g.2.2.2

theorem SSL_SESSION_get0_peer_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat}
    (hfl0 : fieldLayout? prog.tags (.structTy "ssl_session_st") "peer" = some (704, (.ptr (.typedef "X509" (.structTy "x509_st"))))) :
    PCMBodyValid prog cfg ext n "SSL_SESSION_get0_peer" OpenSSL.Ssl.SslSess.sourceTU_fn_SSL_SESSION_get0_peer (SSL_SESSION_get0_peer_inferred_spec prog.tags) := by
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

/-- `SSL_SESSION_get0_peer_rpk`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
The postcondition says that the result is canonical and hands the footprint back: a cell
that is only read as it was, any other cell without its value. -/
def SSL_SESSION_get0_peer_rpk_inferred_spec (tags : TypeEnv) : PCMFnSpec where
  paramTys := OpenSSL.Ssl.SslSess.sourceTU_fn_SSL_SESSION_get0_peer_rpk.params.map (·.ty)
  retTy := OpenSSL.Ssl.SslSess.sourceTU_fn_SSL_SESSION_get0_peer_rpk.retTy
  ghost := BlockId × Nat × Frac × Val
  pre := fun g args =>
    ⌜args = [.ptr g.1 (Int64.ofInt (g.2.1 : Int))] ∧ g.2.1 + 696 < ptrDiffLimit⌝ ∗
    PointsTo tags g.1 (g.2.1 + 696) g.2.2.1 (.ptr (.typedef "EVP_PKEY" (.structTy "evp_pkey_st"))) g.2.2.2
  post := fun g _ rv =>
    ⌜PCMRetCanon OpenSSL.Ssl.SslSess.sourceTU_fn_SSL_SESSION_get0_peer_rpk.retTy rv⌝ ∗
    PointsTo tags g.1 (g.2.1 + 696) g.2.2.1 (.ptr (.typedef "EVP_PKEY" (.structTy "evp_pkey_st"))) g.2.2.2

theorem SSL_SESSION_get0_peer_rpk_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat}
    (hfl0 : fieldLayout? prog.tags (.structTy "ssl_session_st") "peer_rpk" = some (696, (.ptr (.typedef "EVP_PKEY" (.structTy "evp_pkey_st"))))) :
    PCMBodyValid prog cfg ext n "SSL_SESSION_get0_peer_rpk" OpenSSL.Ssl.SslSess.sourceTU_fn_SSL_SESSION_get0_peer_rpk (SSL_SESSION_get0_peer_rpk_inferred_spec prog.tags) := by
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

/-- `SSL_SESSION_get0_ticket`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
The postcondition says that the result is canonical and hands the footprint back: a cell
that is only read as it was, any other cell without its value. -/
def SSL_SESSION_get0_ticket_inferred_spec (tags : TypeEnv) : PCMFnSpec where
  paramTys := OpenSSL.Ssl.SslSess.sourceTU_fn_SSL_SESSION_get0_ticket.params.map (·.ty)
  retTy := OpenSSL.Ssl.SslSess.sourceTU_fn_SSL_SESSION_get0_ticket.retTy
  ghost := BlockId × Nat × BlockId × Nat × BlockId × Nat × Frac × Val × BitVec 64
  pre := fun g args =>
    ⌜args = [.ptr g.1 (Int64.ofInt (g.2.1 : Int)), .ptr g.2.2.1 (Int64.ofInt (g.2.2.2.1 : Int)), .ptr g.2.2.2.2.1 (Int64.ofInt (g.2.2.2.2.2.1 : Int))] ∧ g.2.1 + 816 < ptrDiffLimit ∧ g.2.2.2.1 < ptrDiffLimit ∧ g.2.2.2.2.2.1 < ptrDiffLimit⌝ ∗
    PointsTo tags g.1 (g.2.1 + 808) g.2.2.2.2.2.2.1 (.ptr (.int .u8)) g.2.2.2.2.2.2.2.1 ∗
    PointsTo tags g.1 (g.2.1 + 816) g.2.2.2.2.2.2.1 (.typedef "size_t" (.int .u64)) (.int .u64 g.2.2.2.2.2.2.2.2) ∗
    PointsToAny tags g.2.2.1 (g.2.2.2.1 + 0) (.ptr (.const_ (.int .u8))) ∗
    PointsToAny tags g.2.2.2.2.1 (g.2.2.2.2.2.1 + 0) (.typedef "size_t" (.int .u64))
  post := fun g _ rv =>
    ⌜PCMRetCanon OpenSSL.Ssl.SslSess.sourceTU_fn_SSL_SESSION_get0_ticket.retTy rv⌝ ∗
    PointsTo tags g.1 (g.2.1 + 808) g.2.2.2.2.2.2.1 (.ptr (.int .u8)) g.2.2.2.2.2.2.2.1 ∗
    PointsTo tags g.1 (g.2.1 + 816) g.2.2.2.2.2.2.1 (.typedef "size_t" (.int .u64)) (.int .u64 g.2.2.2.2.2.2.2.2) ∗
    PointsToAny tags g.2.2.1 (g.2.2.2.1 + 0) (.ptr (.const_ (.int .u8))) ∗
    PointsToAny tags g.2.2.2.2.1 (g.2.2.2.2.2.1 + 0) (.typedef "size_t" (.int .u64))

theorem SSL_SESSION_get0_ticket_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat}
    (hfl0 : fieldLayout? prog.tags (.structTy "ssl_session_st") "ext" = some (800, (.anonStruct [("hostname", (.ptr (.int .i8))), ("tick", (.ptr (.int .u8))), ("ticklen", (.typedef "size_t" (.int .u64))), ("tick_lifetime_hint", (.int .u64)), ("tick_age_add", (.typedef "uint32_t" (.typedef "__uint32_t" (.int .u32)))), ("max_early_data", (.typedef "uint32_t" (.typedef "__uint32_t" (.int .u32)))), ("alpn_selected", (.ptr (.int .u8))), ("alpn_selected_len", (.typedef "size_t" (.int .u64))), ("max_fragment_len_mode", (.typedef "uint8_t" (.typedef "__uint8_t" (.int .u8))))])))
    (hfl1 : fieldLayout? prog.tags (.anonStruct [("hostname", (.ptr (.int .i8))), ("tick", (.ptr (.int .u8))), ("ticklen", (.typedef "size_t" (.int .u64))), ("tick_lifetime_hint", (.int .u64)), ("tick_age_add", (.typedef "uint32_t" (.typedef "__uint32_t" (.int .u32)))), ("max_early_data", (.typedef "uint32_t" (.typedef "__uint32_t" (.int .u32)))), ("alpn_selected", (.ptr (.int .u8))), ("alpn_selected_len", (.typedef "size_t" (.int .u64))), ("max_fragment_len_mode", (.typedef "uint8_t" (.typedef "__uint8_t" (.int .u8))))]) "ticklen" = some (16, (.typedef "size_t" (.int .u64))))
    (hfl2 : fieldLayout? prog.tags (.anonStruct [("hostname", (.ptr (.int .i8))), ("tick", (.ptr (.int .u8))), ("ticklen", (.typedef "size_t" (.int .u64))), ("tick_lifetime_hint", (.int .u64)), ("tick_age_add", (.typedef "uint32_t" (.typedef "__uint32_t" (.int .u32)))), ("max_early_data", (.typedef "uint32_t" (.typedef "__uint32_t" (.int .u32)))), ("alpn_selected", (.ptr (.int .u8))), ("alpn_selected_len", (.typedef "size_t" (.int .u64))), ("max_fragment_len_mode", (.typedef "uint8_t" (.typedef "__uint8_t" (.int .u8))))]) "tick" = some (8, (.ptr (.int .u8)))) :
    PCMBodyValid prog cfg ext n "SSL_SESSION_get0_ticket" OpenSSL.Ssl.SslSess.sourceTU_fn_SSL_SESSION_get0_ticket (SSL_SESSION_get0_ticket_inferred_spec prog.tags) := by
  pcm_enter
  rcases _g with ⟨b0, o0, b1, o1, b2, o2, q, v2, v0⟩
  have ⟨⟨heq, _hlim0, _hlim1, _hlim2⟩, _hSt⟩ := _hSt.elim_pure_sep_right
  dsimp only at heq _hSt _hlim0 _hlim1 _hlim2
  injection heq with _ha0 heq
  injection heq with _ha1 heq
  injection heq with _ha2 _
  subst _ha0
  subst _ha1
  subst _ha2
  pcm_run

end

section

open C99 Machine C99.Sem C99.Spec C99.Proof C99.Logic SepLogic SepLogic.PCM

/-- `SSL_SESSION_get0_ticket_appdata`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
The postcondition says that the result is canonical and hands the footprint back: a cell
that is only read as it was, any other cell without its value. -/
def SSL_SESSION_get0_ticket_appdata_inferred_spec (tags : TypeEnv) : PCMFnSpec where
  paramTys := OpenSSL.Ssl.SslSess.sourceTU_fn_SSL_SESSION_get0_ticket_appdata.params.map (·.ty)
  retTy := OpenSSL.Ssl.SslSess.sourceTU_fn_SSL_SESSION_get0_ticket_appdata.retTy
  ghost := BlockId × Nat × BlockId × Nat × BlockId × Nat × Frac × Val × BitVec 64
  pre := fun g args =>
    ⌜args = [.ptr g.1 (Int64.ofInt (g.2.1 : Int)), .ptr g.2.2.1 (Int64.ofInt (g.2.2.2.1 : Int)), .ptr g.2.2.2.2.1 (Int64.ofInt (g.2.2.2.2.2.1 : Int))] ∧ g.2.1 + 880 < ptrDiffLimit ∧ g.2.2.2.1 < ptrDiffLimit ∧ g.2.2.2.2.2.1 < ptrDiffLimit⌝ ∗
    PointsTo tags g.1 (g.2.1 + 872) g.2.2.2.2.2.2.1 (.ptr (.int .u8)) g.2.2.2.2.2.2.2.1 ∗
    PointsTo tags g.1 (g.2.1 + 880) g.2.2.2.2.2.2.1 (.typedef "size_t" (.int .u64)) (.int .u64 g.2.2.2.2.2.2.2.2) ∗
    PointsToAny tags g.2.2.1 (g.2.2.2.1 + 0) (.ptr .void) ∗
    PointsToAny tags g.2.2.2.2.1 (g.2.2.2.2.2.1 + 0) (.typedef "size_t" (.int .u64))
  post := fun g _ rv =>
    ⌜PCMRetCanon OpenSSL.Ssl.SslSess.sourceTU_fn_SSL_SESSION_get0_ticket_appdata.retTy rv⌝ ∗
    PointsTo tags g.1 (g.2.1 + 872) g.2.2.2.2.2.2.1 (.ptr (.int .u8)) g.2.2.2.2.2.2.2.1 ∗
    PointsTo tags g.1 (g.2.1 + 880) g.2.2.2.2.2.2.1 (.typedef "size_t" (.int .u64)) (.int .u64 g.2.2.2.2.2.2.2.2) ∗
    PointsToAny tags g.2.2.1 (g.2.2.2.1 + 0) (.ptr .void) ∗
    PointsToAny tags g.2.2.2.2.1 (g.2.2.2.2.2.1 + 0) (.typedef "size_t" (.int .u64))

theorem SSL_SESSION_get0_ticket_appdata_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat}
    (hfl0 : fieldLayout? prog.tags (.structTy "ssl_session_st") "ticket_appdata" = some (872, (.ptr (.int .u8))))
    (hfl1 : fieldLayout? prog.tags (.structTy "ssl_session_st") "ticket_appdata_len" = some (880, (.typedef "size_t" (.int .u64)))) :
    PCMBodyValid prog cfg ext n "SSL_SESSION_get0_ticket_appdata" OpenSSL.Ssl.SslSess.sourceTU_fn_SSL_SESSION_get0_ticket_appdata (SSL_SESSION_get0_ticket_appdata_inferred_spec prog.tags) := by
  pcm_enter
  rcases _g with ⟨b0, o0, b1, o1, b2, o2, q, v0, v2⟩
  have ⟨⟨heq, _hlim0, _hlim1, _hlim2⟩, _hSt⟩ := _hSt.elim_pure_sep_right
  dsimp only at heq _hSt _hlim0 _hlim1 _hlim2
  injection heq with _ha0 heq
  injection heq with _ha1 heq
  injection heq with _ha2 _
  subst _ha0
  subst _ha1
  subst _ha2
  pcm_run

end

section

open C99 Machine C99.Sem C99.Spec C99.Proof C99.Logic SepLogic SepLogic.PCM

/-- `SSL_SESSION_get_compress_id`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
The postcondition says that the result is canonical and hands the footprint back: a cell
that is only read as it was, any other cell without its value. -/
def SSL_SESSION_get_compress_id_inferred_spec (tags : TypeEnv) : PCMFnSpec where
  paramTys := OpenSSL.Ssl.SslSess.sourceTU_fn_SSL_SESSION_get_compress_id.params.map (·.ty)
  retTy := OpenSSL.Ssl.SslSess.sourceTU_fn_SSL_SESSION_get_compress_id.retTy
  ghost := BlockId × Nat × Frac × BitVec 32
  pre := fun g args =>
    ⌜args = [.ptr g.1 (Int64.ofInt (g.2.1 : Int))] ∧ g.2.1 + 752 < ptrDiffLimit⌝ ∗
    PointsTo tags g.1 (g.2.1 + 752) g.2.2.1 (.int .u32) (.int .u32 g.2.2.2)
  post := fun g _ rv =>
    ⌜PCMRetCanon OpenSSL.Ssl.SslSess.sourceTU_fn_SSL_SESSION_get_compress_id.retTy rv⌝ ∗
    PointsTo tags g.1 (g.2.1 + 752) g.2.2.1 (.int .u32) (.int .u32 g.2.2.2)

theorem SSL_SESSION_get_compress_id_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat}
    (hfl0 : fieldLayout? prog.tags (.structTy "ssl_session_st") "compress_meth" = some (752, (.int .u32))) :
    PCMBodyValid prog cfg ext n "SSL_SESSION_get_compress_id" OpenSSL.Ssl.SslSess.sourceTU_fn_SSL_SESSION_get_compress_id (SSL_SESSION_get_compress_id_inferred_spec prog.tags) := by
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

/-- `SSL_SESSION_get_id`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
The postcondition says that the result is canonical and hands the footprint back: a cell
that is only read as it was, any other cell without its value. -/
def SSL_SESSION_get_id_inferred_spec (tags : TypeEnv) : PCMFnSpec where
  paramTys := OpenSSL.Ssl.SslSess.sourceTU_fn_SSL_SESSION_get_id.params.map (·.ty)
  retTy := OpenSSL.Ssl.SslSess.sourceTU_fn_SSL_SESSION_get_id.retTy
  ghost := BlockId × Nat × BlockId × Nat × Frac × BitVec 64
  pre := fun g args =>
    ⌜args = [.ptr g.1 (Int64.ofInt (g.2.1 : Int)), .ptr g.2.2.1 (Int64.ofInt (g.2.2.2.1 : Int))] ∧ g.2.1 + 592 < ptrDiffLimit ∧ g.2.2.2.1 < ptrDiffLimit⌝ ∗
    PointsTo tags g.1 (g.2.1 + 592) g.2.2.2.2.1 (.typedef "size_t" (.int .u64)) (.int .u64 g.2.2.2.2.2) ∗
    PointsToAny tags g.2.2.1 (g.2.2.2.1 + 0) (.int .u32)
  post := fun g _ rv =>
    ⌜PCMRetCanon OpenSSL.Ssl.SslSess.sourceTU_fn_SSL_SESSION_get_id.retTy rv⌝ ∗
    PointsTo tags g.1 (g.2.1 + 592) g.2.2.2.2.1 (.typedef "size_t" (.int .u64)) (.int .u64 g.2.2.2.2.2) ∗
    PointsToAny tags g.2.2.1 (g.2.2.2.1 + 0) (.int .u32)

theorem SSL_SESSION_get_id_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat}
    (hfl0 : fieldLayout? prog.tags (.structTy "ssl_session_st") "session_id_length" = some (592, (.typedef "size_t" (.int .u64))))
    (hfl1 : fieldLayout? prog.tags (.structTy "ssl_session_st") "session_id" = some (600, (.array (.int .u8) (some 32)))) :
    PCMBodyValid prog cfg ext n "SSL_SESSION_get_id" OpenSSL.Ssl.SslSess.sourceTU_fn_SSL_SESSION_get_id (SSL_SESSION_get_id_inferred_spec prog.tags) := by
  pcm_enter
  rcases _g with ⟨b0, o0, b1, o1, q, v0⟩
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

/-- `SSL_SESSION_get_max_early_data`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
The postcondition says that the result is canonical and hands the footprint back: a cell
that is only read as it was, any other cell without its value. -/
def SSL_SESSION_get_max_early_data_inferred_spec (tags : TypeEnv) : PCMFnSpec where
  paramTys := OpenSSL.Ssl.SslSess.sourceTU_fn_SSL_SESSION_get_max_early_data.params.map (·.ty)
  retTy := OpenSSL.Ssl.SslSess.sourceTU_fn_SSL_SESSION_get_max_early_data.retTy
  ghost := BlockId × Nat × Frac × BitVec 32
  pre := fun g args =>
    ⌜args = [.ptr g.1 (Int64.ofInt (g.2.1 : Int))] ∧ g.2.1 + 836 < ptrDiffLimit⌝ ∗
    PointsTo tags g.1 (g.2.1 + 836) g.2.2.1 (.typedef "uint32_t" (.typedef "__uint32_t" (.int .u32))) (.int .u32 g.2.2.2)
  post := fun g _ rv =>
    ⌜PCMRetCanon OpenSSL.Ssl.SslSess.sourceTU_fn_SSL_SESSION_get_max_early_data.retTy rv⌝ ∗
    PointsTo tags g.1 (g.2.1 + 836) g.2.2.1 (.typedef "uint32_t" (.typedef "__uint32_t" (.int .u32))) (.int .u32 g.2.2.2)

theorem SSL_SESSION_get_max_early_data_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat}
    (hfl0 : fieldLayout? prog.tags (.structTy "ssl_session_st") "ext" = some (800, (.anonStruct [("hostname", (.ptr (.int .i8))), ("tick", (.ptr (.int .u8))), ("ticklen", (.typedef "size_t" (.int .u64))), ("tick_lifetime_hint", (.int .u64)), ("tick_age_add", (.typedef "uint32_t" (.typedef "__uint32_t" (.int .u32)))), ("max_early_data", (.typedef "uint32_t" (.typedef "__uint32_t" (.int .u32)))), ("alpn_selected", (.ptr (.int .u8))), ("alpn_selected_len", (.typedef "size_t" (.int .u64))), ("max_fragment_len_mode", (.typedef "uint8_t" (.typedef "__uint8_t" (.int .u8))))])))
    (hfl1 : fieldLayout? prog.tags (.anonStruct [("hostname", (.ptr (.int .i8))), ("tick", (.ptr (.int .u8))), ("ticklen", (.typedef "size_t" (.int .u64))), ("tick_lifetime_hint", (.int .u64)), ("tick_age_add", (.typedef "uint32_t" (.typedef "__uint32_t" (.int .u32)))), ("max_early_data", (.typedef "uint32_t" (.typedef "__uint32_t" (.int .u32)))), ("alpn_selected", (.ptr (.int .u8))), ("alpn_selected_len", (.typedef "size_t" (.int .u64))), ("max_fragment_len_mode", (.typedef "uint8_t" (.typedef "__uint8_t" (.int .u8))))]) "max_early_data" = some (36, (.typedef "uint32_t" (.typedef "__uint32_t" (.int .u32))))) :
    PCMBodyValid prog cfg ext n "SSL_SESSION_get_max_early_data" OpenSSL.Ssl.SslSess.sourceTU_fn_SSL_SESSION_get_max_early_data (SSL_SESSION_get_max_early_data_inferred_spec prog.tags) := by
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

/-- `SSL_SESSION_get_protocol_version`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
The postcondition says that the result is canonical and hands the footprint back: a cell
that is only read as it was, any other cell without its value. -/
def SSL_SESSION_get_protocol_version_inferred_spec (tags : TypeEnv) : PCMFnSpec where
  paramTys := OpenSSL.Ssl.SslSess.sourceTU_fn_SSL_SESSION_get_protocol_version.params.map (·.ty)
  retTy := OpenSSL.Ssl.SslSess.sourceTU_fn_SSL_SESSION_get_protocol_version.retTy
  ghost := BlockId × Nat × Frac × BitVec 32
  pre := fun g args =>
    ⌜args = [.ptr g.1 (Int64.ofInt (g.2.1 : Int))] ∧ g.2.1 < ptrDiffLimit⌝ ∗
    PointsTo tags g.1 (g.2.1 + 0) g.2.2.1 (.int .i32) (.int .i32 g.2.2.2)
  post := fun g _ rv =>
    ⌜PCMRetCanon OpenSSL.Ssl.SslSess.sourceTU_fn_SSL_SESSION_get_protocol_version.retTy rv⌝ ∗
    PointsTo tags g.1 (g.2.1 + 0) g.2.2.1 (.int .i32) (.int .i32 g.2.2.2)

theorem SSL_SESSION_get_protocol_version_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat}
    (hfl0 : fieldLayout? prog.tags (.structTy "ssl_session_st") "ssl_version" = some (0, (.int .i32))) :
    PCMBodyValid prog cfg ext n "SSL_SESSION_get_protocol_version" OpenSSL.Ssl.SslSess.sourceTU_fn_SSL_SESSION_get_protocol_version (SSL_SESSION_get_protocol_version_inferred_spec prog.tags) := by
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

/-- `SSL_SESSION_get_ticket_lifetime_hint`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
The postcondition says that the result is canonical and hands the footprint back: a cell
that is only read as it was, any other cell without its value. -/
def SSL_SESSION_get_ticket_lifetime_hint_inferred_spec (tags : TypeEnv) : PCMFnSpec where
  paramTys := OpenSSL.Ssl.SslSess.sourceTU_fn_SSL_SESSION_get_ticket_lifetime_hint.params.map (·.ty)
  retTy := OpenSSL.Ssl.SslSess.sourceTU_fn_SSL_SESSION_get_ticket_lifetime_hint.retTy
  ghost := BlockId × Nat × Frac × BitVec 64
  pre := fun g args =>
    ⌜args = [.ptr g.1 (Int64.ofInt (g.2.1 : Int))] ∧ g.2.1 + 824 < ptrDiffLimit⌝ ∗
    PointsTo tags g.1 (g.2.1 + 824) g.2.2.1 (.int .u64) (.int .u64 g.2.2.2)
  post := fun g _ rv =>
    ⌜PCMRetCanon OpenSSL.Ssl.SslSess.sourceTU_fn_SSL_SESSION_get_ticket_lifetime_hint.retTy rv⌝ ∗
    PointsTo tags g.1 (g.2.1 + 824) g.2.2.1 (.int .u64) (.int .u64 g.2.2.2)

theorem SSL_SESSION_get_ticket_lifetime_hint_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat}
    (hfl0 : fieldLayout? prog.tags (.structTy "ssl_session_st") "ext" = some (800, (.anonStruct [("hostname", (.ptr (.int .i8))), ("tick", (.ptr (.int .u8))), ("ticklen", (.typedef "size_t" (.int .u64))), ("tick_lifetime_hint", (.int .u64)), ("tick_age_add", (.typedef "uint32_t" (.typedef "__uint32_t" (.int .u32)))), ("max_early_data", (.typedef "uint32_t" (.typedef "__uint32_t" (.int .u32)))), ("alpn_selected", (.ptr (.int .u8))), ("alpn_selected_len", (.typedef "size_t" (.int .u64))), ("max_fragment_len_mode", (.typedef "uint8_t" (.typedef "__uint8_t" (.int .u8))))])))
    (hfl1 : fieldLayout? prog.tags (.anonStruct [("hostname", (.ptr (.int .i8))), ("tick", (.ptr (.int .u8))), ("ticklen", (.typedef "size_t" (.int .u64))), ("tick_lifetime_hint", (.int .u64)), ("tick_age_add", (.typedef "uint32_t" (.typedef "__uint32_t" (.int .u32)))), ("max_early_data", (.typedef "uint32_t" (.typedef "__uint32_t" (.int .u32)))), ("alpn_selected", (.ptr (.int .u8))), ("alpn_selected_len", (.typedef "size_t" (.int .u64))), ("max_fragment_len_mode", (.typedef "uint8_t" (.typedef "__uint8_t" (.int .u8))))]) "tick_lifetime_hint" = some (24, (.int .u64))) :
    PCMBodyValid prog cfg ext n "SSL_SESSION_get_ticket_lifetime_hint" OpenSSL.Ssl.SslSess.sourceTU_fn_SSL_SESSION_get_ticket_lifetime_hint (SSL_SESSION_get_ticket_lifetime_hint_inferred_spec prog.tags) := by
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

/-- `SSL_SESSION_has_ticket`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
The postcondition says that the result is canonical and hands the footprint back: a cell
that is only read as it was, any other cell without its value. -/
def SSL_SESSION_has_ticket_inferred_spec (tags : TypeEnv) : PCMFnSpec where
  paramTys := OpenSSL.Ssl.SslSess.sourceTU_fn_SSL_SESSION_has_ticket.params.map (·.ty)
  retTy := OpenSSL.Ssl.SslSess.sourceTU_fn_SSL_SESSION_has_ticket.retTy
  ghost := BlockId × Nat × Frac × BitVec 64
  pre := fun g args =>
    ⌜args = [.ptr g.1 (Int64.ofInt (g.2.1 : Int))] ∧ g.2.1 + 816 < ptrDiffLimit⌝ ∗
    PointsTo tags g.1 (g.2.1 + 816) g.2.2.1 (.typedef "size_t" (.int .u64)) (.int .u64 g.2.2.2)
  post := fun g _ rv =>
    ⌜PCMRetCanon OpenSSL.Ssl.SslSess.sourceTU_fn_SSL_SESSION_has_ticket.retTy rv⌝ ∗
    PointsTo tags g.1 (g.2.1 + 816) g.2.2.1 (.typedef "size_t" (.int .u64)) (.int .u64 g.2.2.2)

theorem SSL_SESSION_has_ticket_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat}
    (hfl0 : fieldLayout? prog.tags (.structTy "ssl_session_st") "ext" = some (800, (.anonStruct [("hostname", (.ptr (.int .i8))), ("tick", (.ptr (.int .u8))), ("ticklen", (.typedef "size_t" (.int .u64))), ("tick_lifetime_hint", (.int .u64)), ("tick_age_add", (.typedef "uint32_t" (.typedef "__uint32_t" (.int .u32)))), ("max_early_data", (.typedef "uint32_t" (.typedef "__uint32_t" (.int .u32)))), ("alpn_selected", (.ptr (.int .u8))), ("alpn_selected_len", (.typedef "size_t" (.int .u64))), ("max_fragment_len_mode", (.typedef "uint8_t" (.typedef "__uint8_t" (.int .u8))))])))
    (hfl1 : fieldLayout? prog.tags (.anonStruct [("hostname", (.ptr (.int .i8))), ("tick", (.ptr (.int .u8))), ("ticklen", (.typedef "size_t" (.int .u64))), ("tick_lifetime_hint", (.int .u64)), ("tick_age_add", (.typedef "uint32_t" (.typedef "__uint32_t" (.int .u32)))), ("max_early_data", (.typedef "uint32_t" (.typedef "__uint32_t" (.int .u32)))), ("alpn_selected", (.ptr (.int .u8))), ("alpn_selected_len", (.typedef "size_t" (.int .u64))), ("max_fragment_len_mode", (.typedef "uint8_t" (.typedef "__uint8_t" (.int .u8))))]) "ticklen" = some (16, (.typedef "size_t" (.int .u64)))) :
    PCMBodyValid prog cfg ext n "SSL_SESSION_has_ticket" OpenSSL.Ssl.SslSess.sourceTU_fn_SSL_SESSION_has_ticket (SSL_SESSION_has_ticket_inferred_spec prog.tags) := by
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

/-- `SSL_SESSION_is_resumable`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
The postcondition says that the result is canonical and hands the footprint back: a cell
that is only read as it was, any other cell without its value. -/
def SSL_SESSION_is_resumable_inferred_spec (tags : TypeEnv) : PCMFnSpec where
  paramTys := OpenSSL.Ssl.SslSess.sourceTU_fn_SSL_SESSION_is_resumable.params.map (·.ty)
  retTy := OpenSSL.Ssl.SslSess.sourceTU_fn_SSL_SESSION_is_resumable.retTy
  ghost := BlockId × Nat × Frac × BitVec 64 × BitVec 32 × BitVec 64
  pre := fun g args =>
    ⌜args = [.ptr g.1 (Int64.ofInt (g.2.1 : Int))] ∧ g.2.1 + 816 < ptrDiffLimit⌝ ∗
    PointsTo tags g.1 (g.2.1 + 592) g.2.2.1 (.typedef "size_t" (.int .u64)) (.int .u64 g.2.2.2.1) ∗
    PointsTo tags g.1 (g.2.1 + 688) g.2.2.1 (.int .i32) (.int .i32 g.2.2.2.2.1) ∗
    PointsTo tags g.1 (g.2.1 + 816) g.2.2.1 (.typedef "size_t" (.int .u64)) (.int .u64 g.2.2.2.2.2)
  post := fun g _ rv =>
    ⌜PCMRetCanon OpenSSL.Ssl.SslSess.sourceTU_fn_SSL_SESSION_is_resumable.retTy rv⌝ ∗
    PointsTo tags g.1 (g.2.1 + 592) g.2.2.1 (.typedef "size_t" (.int .u64)) (.int .u64 g.2.2.2.1) ∗
    PointsTo tags g.1 (g.2.1 + 688) g.2.2.1 (.int .i32) (.int .i32 g.2.2.2.2.1) ∗
    PointsTo tags g.1 (g.2.1 + 816) g.2.2.1 (.typedef "size_t" (.int .u64)) (.int .u64 g.2.2.2.2.2)

theorem SSL_SESSION_is_resumable_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat}
    (hfl0 : fieldLayout? prog.tags (.structTy "ssl_session_st") "not_resumable" = some (688, (.int .i32)))
    (hfl1 : fieldLayout? prog.tags (.structTy "ssl_session_st") "session_id_length" = some (592, (.typedef "size_t" (.int .u64))))
    (hfl2 : fieldLayout? prog.tags (.structTy "ssl_session_st") "ext" = some (800, (.anonStruct [("hostname", (.ptr (.int .i8))), ("tick", (.ptr (.int .u8))), ("ticklen", (.typedef "size_t" (.int .u64))), ("tick_lifetime_hint", (.int .u64)), ("tick_age_add", (.typedef "uint32_t" (.typedef "__uint32_t" (.int .u32)))), ("max_early_data", (.typedef "uint32_t" (.typedef "__uint32_t" (.int .u32)))), ("alpn_selected", (.ptr (.int .u8))), ("alpn_selected_len", (.typedef "size_t" (.int .u64))), ("max_fragment_len_mode", (.typedef "uint8_t" (.typedef "__uint8_t" (.int .u8))))])))
    (hfl3 : fieldLayout? prog.tags (.anonStruct [("hostname", (.ptr (.int .i8))), ("tick", (.ptr (.int .u8))), ("ticklen", (.typedef "size_t" (.int .u64))), ("tick_lifetime_hint", (.int .u64)), ("tick_age_add", (.typedef "uint32_t" (.typedef "__uint32_t" (.int .u32)))), ("max_early_data", (.typedef "uint32_t" (.typedef "__uint32_t" (.int .u32)))), ("alpn_selected", (.ptr (.int .u8))), ("alpn_selected_len", (.typedef "size_t" (.int .u64))), ("max_fragment_len_mode", (.typedef "uint8_t" (.typedef "__uint8_t" (.int .u8))))]) "ticklen" = some (16, (.typedef "size_t" (.int .u64)))) :
    PCMBodyValid prog cfg ext n "SSL_SESSION_is_resumable" OpenSSL.Ssl.SslSess.sourceTU_fn_SSL_SESSION_is_resumable (SSL_SESSION_is_resumable_inferred_spec prog.tags) := by
  pcm_enter
  rcases _g with ⟨b0, o0, q, v1, v0, v2⟩
  have ⟨⟨heq, _hlim0⟩, _hSt⟩ := _hSt.elim_pure_sep_right
  dsimp only at heq _hSt _hlim0
  injection heq with _ha0 _
  subst _ha0
  pcm_run

end

section

open C99 Machine C99.Sem C99.Spec C99.Proof C99.Logic SepLogic SepLogic.PCM

/-- `SSL_SESSION_set_cipher`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
The postcondition says that the result is canonical and hands the footprint back: a cell
that is only read as it was, any other cell without its value. -/
def SSL_SESSION_set_cipher_inferred_spec (tags : TypeEnv) : PCMFnSpec where
  paramTys := OpenSSL.Ssl.SslSess.sourceTU_fn_SSL_SESSION_set_cipher.params.map (·.ty)
  retTy := OpenSSL.Ssl.SslSess.sourceTU_fn_SSL_SESSION_set_cipher.retTy
  ghost := BlockId × Nat × BlockId × Nat
  pre := fun g args =>
    ⌜args = [.ptr g.1 (Int64.ofInt (g.2.1 : Int)), .ptr g.2.2.1 (Int64.ofInt (g.2.2.2 : Int))] ∧ g.2.1 + 760 < ptrDiffLimit ∧ g.2.2.2 < ptrDiffLimit⌝ ∗
    PointsToAny tags g.1 (g.2.1 + 760) (.ptr (.const_ (.typedef "SSL_CIPHER" (.structTy "ssl_cipher_st"))))
  post := fun g _ rv =>
    ⌜PCMRetCanon OpenSSL.Ssl.SslSess.sourceTU_fn_SSL_SESSION_set_cipher.retTy rv⌝ ∗
    PointsToAny tags g.1 (g.2.1 + 760) (.ptr (.const_ (.typedef "SSL_CIPHER" (.structTy "ssl_cipher_st"))))

theorem SSL_SESSION_set_cipher_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat}
    (hfl0 : fieldLayout? prog.tags (.structTy "ssl_session_st") "cipher" = some (760, (.ptr (.const_ (.typedef "SSL_CIPHER" (.structTy "ssl_cipher_st")))))) :
    PCMBodyValid prog cfg ext n "SSL_SESSION_set_cipher" OpenSSL.Ssl.SslSess.sourceTU_fn_SSL_SESSION_set_cipher (SSL_SESSION_set_cipher_inferred_spec prog.tags) := by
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

/-- `SSL_SESSION_set_protocol_version`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
The postcondition says that the result is canonical and hands the footprint back: a cell
that is only read as it was, any other cell without its value. -/
def SSL_SESSION_set_protocol_version_inferred_spec (tags : TypeEnv) : PCMFnSpec where
  paramTys := OpenSSL.Ssl.SslSess.sourceTU_fn_SSL_SESSION_set_protocol_version.params.map (·.ty)
  retTy := OpenSSL.Ssl.SslSess.sourceTU_fn_SSL_SESSION_set_protocol_version.retTy
  ghost := BlockId × Nat × BitVec 32
  pre := fun g args =>
    ⌜args = [.ptr g.1 (Int64.ofInt (g.2.1 : Int)), .int .i32 g.2.2] ∧ g.2.1 < ptrDiffLimit⌝ ∗
    PointsToAny tags g.1 (g.2.1 + 0) (.int .i32)
  post := fun g _ rv =>
    ⌜PCMRetCanon OpenSSL.Ssl.SslSess.sourceTU_fn_SSL_SESSION_set_protocol_version.retTy rv⌝ ∗
    PointsToAny tags g.1 (g.2.1 + 0) (.int .i32)

theorem SSL_SESSION_set_protocol_version_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat}
    (hfl0 : fieldLayout? prog.tags (.structTy "ssl_session_st") "ssl_version" = some (0, (.int .i32))) :
    PCMBodyValid prog cfg ext n "SSL_SESSION_set_protocol_version" OpenSSL.Ssl.SslSess.sourceTU_fn_SSL_SESSION_set_protocol_version (SSL_SESSION_set_protocol_version_inferred_spec prog.tags) := by
  pcm_enter
  rcases _g with ⟨b0, o0, _x1⟩
  have ⟨⟨heq, _hlim0⟩, _hSt⟩ := _hSt.elim_pure_sep_right
  dsimp only at heq _hSt _hlim0
  injection heq with _ha0 heq
  injection heq with _ha1 _
  subst _ha0
  pcm_run

end

end OpenSSL.Proof.Inferred.SslSslSess
