import OpenSSL.Code.ssl.«ssl_lib.c»
import SepLogic.PCM.AutoSegment

/-!
# `ssl/ssl_lib.c`: bodies proved under an inferred footprint

`SSL_CTX_clear_options`, `SSL_CTX_dane_clear_flags`, `SSL_CTX_dane_set_flags`,
`SSL_CTX_get0_alpn_protos`, `SSL_CTX_get0_certificate`, `SSL_CTX_get0_client_cert_type`,
`SSL_CTX_get0_ctlog_store`, `SSL_CTX_get0_param`, `SSL_CTX_get0_privatekey`,
`SSL_CTX_get0_security_ex_data`, `SSL_CTX_get0_server_cert_type`, `SSL_CTX_get_cert_store`,
`SSL_CTX_get_ciphers`, `SSL_CTX_get_default_passwd_cb`, `SSL_CTX_get_default_passwd_cb_userdata`,
`SSL_CTX_get_keylog_callback`, `SSL_CTX_get_max_early_data`, `SSL_CTX_get_num_tickets`,
`SSL_CTX_get_options`, `SSL_CTX_get_quiet_shutdown`, `SSL_CTX_get_record_padding_callback_arg`,
`SSL_CTX_get_recv_max_early_data`, `SSL_CTX_get_security_callback`, `SSL_CTX_get_security_level`,
`SSL_CTX_get_ssl_method`, `SSL_CTX_get_verify_callback`, `SSL_CTX_get_verify_mode`,
`SSL_CTX_sessions`, `SSL_CTX_set0_security_ex_data`, `SSL_CTX_set_allow_early_data_cb`,
`SSL_CTX_set_async_callback`, `SSL_CTX_set_async_callback_arg`,
`SSL_CTX_set_cert_verify_callback`, `SSL_CTX_set_client_hello_cb`,
`SSL_CTX_set_default_passwd_cb`, `SSL_CTX_set_default_passwd_cb_userdata`,
`SSL_CTX_set_keylog_callback`, `SSL_CTX_set_max_early_data`, `SSL_CTX_set_new_pending_conn_cb`,
`SSL_CTX_set_num_tickets`, `SSL_CTX_set_options`, `SSL_CTX_set_post_handshake_auth`,
`SSL_CTX_set_psk_client_callback`, `SSL_CTX_set_psk_find_session_callback`,
`SSL_CTX_set_psk_server_callback`, `SSL_CTX_set_psk_use_session_callback`,
`SSL_CTX_set_quiet_shutdown`, `SSL_CTX_set_record_padding_callback`,
`SSL_CTX_set_record_padding_callback_arg`, `SSL_CTX_set_recv_max_early_data`,
`SSL_CTX_set_security_callback`, `SSL_CTX_set_security_level`, `SSL_CTX_set_session_ticket_cb`,
`SSL_CTX_set_verify`, `SSL_client_hello_isv2`, `SSL_get_SSL_CTX`, `SSL_get_early_data_status`,
`SSL_get_quiet_shutdown`, `SSL_get_read_ahead`, `SSL_get_ssl_method`, `SSL_is_quic`,
`SSL_renegotiate_pending`, `SSL_set_allow_early_data_cb`, `SSL_set_debug`,
`SSL_set_max_early_data`, `SSL_set_post_handshake_auth`, `SSL_set_quiet_shutdown`,
`SSL_set_recv_max_early_data`, `SSL_set_shutdown`, `ct_permissive`,
`ossl_check_OCSP_RESPID_freefunc_type`, `ossl_check_OCSP_RESPID_sk_type`,
`ssl_check_allowed_versions`, `ssl_cipher_id_cmp`, `ssl_cipher_ptr_id_cmp`,
`ssl_get_ciphers_by_id`, `ssl_get_max_send_fragment`, `ssl_get_split_send_fragment`,
`ssl_protocol_to_string`, `ssl_reset_error_state`, `ssl_tsan_lock`, `ssl_tsan_unlock`,
`tlsa_md_get`.

Each specification and proof below is the output of `pcm_infer_fn` (`SepLogic.PCM.AutoInfer`)
on the function, as printed. The specification owns the cells the body touches and assumes
every pointer it dereferences valid and the cells disjoint, as its docstring says; the struct
layouts it uses are hypotheses. The proof is `pcm_run`.

These theorems are statements about the bodies in the PCM logic and are not conjuncts of the
project's safety goal (`OpenSSL/Safety.lean`).
-/

set_option maxRecDepth 100000
set_option maxHeartbeats 2000000

namespace OpenSSL.Proof.Inferred.SslSslLib

section

open C99 Machine C99.Sem C99.Spec C99.Proof C99.Logic SepLogic SepLogic.PCM

/-- `SSL_CTX_clear_options`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
The postcondition says that the result is canonical and hands the footprint back: a cell
that is only read as it was, any other cell without its value. -/
def SSL_CTX_clear_options_inferred_spec (tags : TypeEnv) : PCMFnSpec where
  paramTys := OpenSSL.Ssl.SslLib.sourceTU_fn_SSL_CTX_clear_options.params.map (·.ty)
  retTy := OpenSSL.Ssl.SslLib.sourceTU_fn_SSL_CTX_clear_options.retTy
  ghost := BlockId × Nat × BitVec 64 × BitVec 64
  pre := fun g args =>
    ⌜args = [.ptr g.1 (Int64.ofInt (g.2.1 : Int)), .int .u64 g.2.2.1] ∧ g.2.1 + 344 < ptrDiffLimit⌝ ∗
    PointsToRW tags g.1 (g.2.1 + 344) (.typedef "uint64_t" (.typedef "__uint64_t" (.int .u64))) (.int .u64 g.2.2.2)
  post := fun g _ rv =>
    ⌜PCMRetCanon OpenSSL.Ssl.SslLib.sourceTU_fn_SSL_CTX_clear_options.retTy rv⌝ ∗
    PointsToAny tags g.1 (g.2.1 + 344) (.typedef "uint64_t" (.typedef "__uint64_t" (.int .u64)))

theorem SSL_CTX_clear_options_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat}
    (hfl0 : fieldLayout? prog.tags (.structTy "ssl_ctx_st") "options" = some (344, (.typedef "uint64_t" (.typedef "__uint64_t" (.int .u64))))) :
    PCMBodyValid prog cfg ext n "SSL_CTX_clear_options" OpenSSL.Ssl.SslLib.sourceTU_fn_SSL_CTX_clear_options (SSL_CTX_clear_options_inferred_spec prog.tags) := by
  pcm_enter
  rcases _g with ⟨b0, o0, _x1, v0⟩
  have ⟨⟨heq, _hlim0⟩, _hSt⟩ := _hSt.elim_pure_sep_right
  dsimp only at heq _hSt _hlim0
  injection heq with _ha0 heq
  injection heq with _ha1 _
  subst _ha0
  pcm_run

end

section

open C99 Machine C99.Sem C99.Spec C99.Proof C99.Logic SepLogic SepLogic.PCM

/-- `SSL_CTX_dane_clear_flags`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
The postcondition is weak: it says only that the result is canonical and does not hand the
footprint back. -/
def SSL_CTX_dane_clear_flags_inferred_spec (tags : TypeEnv) : PCMFnSpec where
  paramTys := OpenSSL.Ssl.SslLib.sourceTU_fn_SSL_CTX_dane_clear_flags.params.map (·.ty)
  retTy := OpenSSL.Ssl.SslLib.sourceTU_fn_SSL_CTX_dane_clear_flags.retTy
  ghost := BlockId × Nat × BitVec 64 × BitVec 64
  pre := fun g args =>
    ⌜args = [.ptr g.1 (Int64.ofInt (g.2.1 : Int)), .int .u64 g.2.2.1] ∧ g.2.1 + 1024 < ptrDiffLimit⌝ ∗
    PointsToRW tags g.1 (g.2.1 + 1024) (.int .u64) (.int .u64 g.2.2.2)
  post := fun _ _ rv => ⌜PCMRetCanon OpenSSL.Ssl.SslLib.sourceTU_fn_SSL_CTX_dane_clear_flags.retTy rv⌝

theorem SSL_CTX_dane_clear_flags_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat}
    (hfl0 : fieldLayout? prog.tags (.structTy "ssl_ctx_st") "dane" = some (1000, (.structTy "dane_ctx_st")))
    (hfl1 : fieldLayout? prog.tags (.structTy "dane_ctx_st") "flags" = some (24, (.int .u64))) :
    PCMBodyValid prog cfg ext n "SSL_CTX_dane_clear_flags" OpenSSL.Ssl.SslLib.sourceTU_fn_SSL_CTX_dane_clear_flags (SSL_CTX_dane_clear_flags_inferred_spec prog.tags) := by
  pcm_enter
  rcases _g with ⟨b0, o0, _x1, v0⟩
  have ⟨⟨heq, _hlim0⟩, _hSt⟩ := _hSt.elim_pure_sep_right
  dsimp only at heq _hSt _hlim0
  injection heq with _ha0 heq
  injection heq with _ha1 _
  subst _ha0
  pcm_run

end

section

open C99 Machine C99.Sem C99.Spec C99.Proof C99.Logic SepLogic SepLogic.PCM

/-- `SSL_CTX_dane_set_flags`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
The postcondition is weak: it says only that the result is canonical and does not hand the
footprint back. -/
def SSL_CTX_dane_set_flags_inferred_spec (tags : TypeEnv) : PCMFnSpec where
  paramTys := OpenSSL.Ssl.SslLib.sourceTU_fn_SSL_CTX_dane_set_flags.params.map (·.ty)
  retTy := OpenSSL.Ssl.SslLib.sourceTU_fn_SSL_CTX_dane_set_flags.retTy
  ghost := BlockId × Nat × BitVec 64 × BitVec 64
  pre := fun g args =>
    ⌜args = [.ptr g.1 (Int64.ofInt (g.2.1 : Int)), .int .u64 g.2.2.1] ∧ g.2.1 + 1024 < ptrDiffLimit⌝ ∗
    PointsToRW tags g.1 (g.2.1 + 1024) (.int .u64) (.int .u64 g.2.2.2)
  post := fun _ _ rv => ⌜PCMRetCanon OpenSSL.Ssl.SslLib.sourceTU_fn_SSL_CTX_dane_set_flags.retTy rv⌝

theorem SSL_CTX_dane_set_flags_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat}
    (hfl0 : fieldLayout? prog.tags (.structTy "ssl_ctx_st") "dane" = some (1000, (.structTy "dane_ctx_st")))
    (hfl1 : fieldLayout? prog.tags (.structTy "dane_ctx_st") "flags" = some (24, (.int .u64))) :
    PCMBodyValid prog cfg ext n "SSL_CTX_dane_set_flags" OpenSSL.Ssl.SslLib.sourceTU_fn_SSL_CTX_dane_set_flags (SSL_CTX_dane_set_flags_inferred_spec prog.tags) := by
  pcm_enter
  rcases _g with ⟨b0, o0, _x1, v0⟩
  have ⟨⟨heq, _hlim0⟩, _hSt⟩ := _hSt.elim_pure_sep_right
  dsimp only at heq _hSt _hlim0
  injection heq with _ha0 heq
  injection heq with _ha1 _
  subst _ha0
  pcm_run

end

section

open C99 Machine C99.Sem C99.Spec C99.Proof C99.Logic SepLogic SepLogic.PCM

/-- `SSL_CTX_get0_alpn_protos`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
The postcondition says that the result is canonical and hands the footprint back: a cell
that is only read as it was, any other cell without its value. -/
def SSL_CTX_get0_alpn_protos_inferred_spec (tags : TypeEnv) : PCMFnSpec where
  paramTys := OpenSSL.Ssl.SslLib.sourceTU_fn_SSL_CTX_get0_alpn_protos.params.map (·.ty)
  retTy := OpenSSL.Ssl.SslLib.sourceTU_fn_SSL_CTX_get0_alpn_protos.retTy
  ghost := BlockId × Nat × BlockId × Nat × BlockId × Nat × Frac × Val × BitVec 64
  pre := fun g args =>
    ⌜args = [.ptr g.1 (Int64.ofInt (g.2.1 : Int)), .ptr g.2.2.1 (Int64.ofInt (g.2.2.2.1 : Int)), .ptr g.2.2.2.2.1 (Int64.ofInt (g.2.2.2.2.2.1 : Int))] ∧ g.2.1 + 736 < ptrDiffLimit ∧ g.2.2.2.1 < ptrDiffLimit ∧ g.2.2.2.2.2.1 < ptrDiffLimit⌝ ∗
    PointsTo tags g.1 (g.2.1 + 728) g.2.2.2.2.2.2.1 (.ptr (.int .u8)) g.2.2.2.2.2.2.2.1 ∗
    PointsTo tags g.1 (g.2.1 + 736) g.2.2.2.2.2.2.1 (.typedef "size_t" (.int .u64)) (.int .u64 g.2.2.2.2.2.2.2.2) ∗
    PointsToAny tags g.2.2.1 (g.2.2.2.1 + 0) (.ptr (.const_ (.int .u8))) ∗
    PointsToAny tags g.2.2.2.2.1 (g.2.2.2.2.2.1 + 0) (.int .u32)
  post := fun g _ rv =>
    ⌜PCMRetCanon OpenSSL.Ssl.SslLib.sourceTU_fn_SSL_CTX_get0_alpn_protos.retTy rv⌝ ∗
    PointsTo tags g.1 (g.2.1 + 728) g.2.2.2.2.2.2.1 (.ptr (.int .u8)) g.2.2.2.2.2.2.2.1 ∗
    PointsTo tags g.1 (g.2.1 + 736) g.2.2.2.2.2.2.1 (.typedef "size_t" (.int .u64)) (.int .u64 g.2.2.2.2.2.2.2.2) ∗
    PointsToAny tags g.2.2.1 (g.2.2.2.1 + 0) (.ptr (.const_ (.int .u8))) ∗
    PointsToAny tags g.2.2.2.2.1 (g.2.2.2.2.2.1 + 0) (.int .u32)

theorem SSL_CTX_get0_alpn_protos_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat}
    (hfl0 : fieldLayout? prog.tags (.structTy "ssl_ctx_st") "ext" = some (584, (.anonStruct [("servername_cb", (.fnPtr (.int .i32) [(.ptr (.typedef "SSL" (.structTy "ssl_st"))), (.ptr (.int .i32)), (.ptr .void)] false)), ("servername_arg", (.ptr .void)), ("tick_key_name", (.array (.int .u8) (some 16))), ("secure", (.ptr (.typedef "SSL_CTX_EXT_SECURE" (.structTy "ssl_ctx_ext_secure_st")))), ("ticket_key_cb", (.fnPtr (.int .i32) [(.ptr (.typedef "SSL" (.structTy "ssl_st"))), (.ptr (.int .u8)), (.ptr (.int .u8)), (.ptr (.typedef "EVP_CIPHER_CTX" (.structTy "evp_cipher_ctx_st"))), (.ptr (.typedef "HMAC_CTX" (.structTy "hmac_ctx_st"))), (.int .i32)] false)), ("ticket_key_evp_cb", (.fnPtr (.int .i32) [(.ptr (.typedef "SSL" (.structTy "ssl_st"))), (.ptr (.int .u8)), (.ptr (.int .u8)), (.ptr (.typedef "EVP_CIPHER_CTX" (.structTy "evp_cipher_ctx_st"))), (.ptr (.typedef "EVP_MAC_CTX" (.structTy "evp_mac_ctx_st"))), (.int .i32)] false)), ("status_cb", (.fnPtr (.int .i32) [(.ptr (.typedef "SSL" (.structTy "ssl_st"))), (.ptr .void)] false)), ("status_arg", (.ptr .void)), ("status_type", (.int .i32)), ("max_fragment_len_mode", (.typedef "uint8_t" (.typedef "__uint8_t" (.int .u8)))), ("supportedgroups_len", (.typedef "size_t" (.int .u64))), ("supportedgroups", (.ptr (.typedef "uint16_t" (.typedef "__uint16_t" (.int .u16))))), ("keyshares_len", (.typedef "size_t" (.int .u64))), ("keyshares", (.ptr (.typedef "uint16_t" (.typedef "__uint16_t" (.int .u16))))), ("tuples_len", (.typedef "size_t" (.int .u64))), ("tuples", (.ptr (.typedef "size_t" (.int .u64)))), ("alpn_select_cb", (.fnPtr (.int .i32) [(.ptr (.typedef "SSL" (.structTy "ssl_st"))), (.ptr (.ptr (.const_ (.int .u8)))), (.ptr (.int .u8)), (.ptr (.const_ (.int .u8))), (.int .u32), (.ptr .void)] false)), ("alpn_select_cb_arg", (.ptr .void)), ("alpn", (.ptr (.int .u8))), ("alpn_len", (.typedef "size_t" (.int .u64))), ("npn_advertised_cb", (.typedef "SSL_CTX_npn_advertised_cb_func" (.fnPtr (.int .i32) [(.ptr (.typedef "SSL" (.structTy "ssl_st"))), (.ptr (.ptr (.const_ (.int .u8)))), (.ptr (.int .u32)), (.ptr .void)] false))), ("npn_advertised_cb_arg", (.ptr .void)), ("npn_select_cb", (.typedef "SSL_CTX_npn_select_cb_func" (.fnPtr (.int .i32) [(.ptr (.typedef "SSL" (.structTy "ssl_st"))), (.ptr (.ptr (.int .u8))), (.ptr (.int .u8)), (.ptr (.const_ (.int .u8))), (.int .u32), (.ptr .void)] false))), ("npn_select_cb_arg", (.ptr .void)), ("cookie_hmac_key", (.array (.int .u8) (some 32))), ("ech", (.typedef "OSSL_ECH_CTX" (.structTy "ossl_ech_ctx_st")))])))
    (hfl1 : fieldLayout? prog.tags (.anonStruct [("servername_cb", (.fnPtr (.int .i32) [(.ptr (.typedef "SSL" (.structTy "ssl_st"))), (.ptr (.int .i32)), (.ptr .void)] false)), ("servername_arg", (.ptr .void)), ("tick_key_name", (.array (.int .u8) (some 16))), ("secure", (.ptr (.typedef "SSL_CTX_EXT_SECURE" (.structTy "ssl_ctx_ext_secure_st")))), ("ticket_key_cb", (.fnPtr (.int .i32) [(.ptr (.typedef "SSL" (.structTy "ssl_st"))), (.ptr (.int .u8)), (.ptr (.int .u8)), (.ptr (.typedef "EVP_CIPHER_CTX" (.structTy "evp_cipher_ctx_st"))), (.ptr (.typedef "HMAC_CTX" (.structTy "hmac_ctx_st"))), (.int .i32)] false)), ("ticket_key_evp_cb", (.fnPtr (.int .i32) [(.ptr (.typedef "SSL" (.structTy "ssl_st"))), (.ptr (.int .u8)), (.ptr (.int .u8)), (.ptr (.typedef "EVP_CIPHER_CTX" (.structTy "evp_cipher_ctx_st"))), (.ptr (.typedef "EVP_MAC_CTX" (.structTy "evp_mac_ctx_st"))), (.int .i32)] false)), ("status_cb", (.fnPtr (.int .i32) [(.ptr (.typedef "SSL" (.structTy "ssl_st"))), (.ptr .void)] false)), ("status_arg", (.ptr .void)), ("status_type", (.int .i32)), ("max_fragment_len_mode", (.typedef "uint8_t" (.typedef "__uint8_t" (.int .u8)))), ("supportedgroups_len", (.typedef "size_t" (.int .u64))), ("supportedgroups", (.ptr (.typedef "uint16_t" (.typedef "__uint16_t" (.int .u16))))), ("keyshares_len", (.typedef "size_t" (.int .u64))), ("keyshares", (.ptr (.typedef "uint16_t" (.typedef "__uint16_t" (.int .u16))))), ("tuples_len", (.typedef "size_t" (.int .u64))), ("tuples", (.ptr (.typedef "size_t" (.int .u64)))), ("alpn_select_cb", (.fnPtr (.int .i32) [(.ptr (.typedef "SSL" (.structTy "ssl_st"))), (.ptr (.ptr (.const_ (.int .u8)))), (.ptr (.int .u8)), (.ptr (.const_ (.int .u8))), (.int .u32), (.ptr .void)] false)), ("alpn_select_cb_arg", (.ptr .void)), ("alpn", (.ptr (.int .u8))), ("alpn_len", (.typedef "size_t" (.int .u64))), ("npn_advertised_cb", (.typedef "SSL_CTX_npn_advertised_cb_func" (.fnPtr (.int .i32) [(.ptr (.typedef "SSL" (.structTy "ssl_st"))), (.ptr (.ptr (.const_ (.int .u8)))), (.ptr (.int .u32)), (.ptr .void)] false))), ("npn_advertised_cb_arg", (.ptr .void)), ("npn_select_cb", (.typedef "SSL_CTX_npn_select_cb_func" (.fnPtr (.int .i32) [(.ptr (.typedef "SSL" (.structTy "ssl_st"))), (.ptr (.ptr (.int .u8))), (.ptr (.int .u8)), (.ptr (.const_ (.int .u8))), (.int .u32), (.ptr .void)] false))), ("npn_select_cb_arg", (.ptr .void)), ("cookie_hmac_key", (.array (.int .u8) (some 32))), ("ech", (.typedef "OSSL_ECH_CTX" (.structTy "ossl_ech_ctx_st")))]) "alpn" = some (144, (.ptr (.int .u8))))
    (hfl2 : fieldLayout? prog.tags (.anonStruct [("servername_cb", (.fnPtr (.int .i32) [(.ptr (.typedef "SSL" (.structTy "ssl_st"))), (.ptr (.int .i32)), (.ptr .void)] false)), ("servername_arg", (.ptr .void)), ("tick_key_name", (.array (.int .u8) (some 16))), ("secure", (.ptr (.typedef "SSL_CTX_EXT_SECURE" (.structTy "ssl_ctx_ext_secure_st")))), ("ticket_key_cb", (.fnPtr (.int .i32) [(.ptr (.typedef "SSL" (.structTy "ssl_st"))), (.ptr (.int .u8)), (.ptr (.int .u8)), (.ptr (.typedef "EVP_CIPHER_CTX" (.structTy "evp_cipher_ctx_st"))), (.ptr (.typedef "HMAC_CTX" (.structTy "hmac_ctx_st"))), (.int .i32)] false)), ("ticket_key_evp_cb", (.fnPtr (.int .i32) [(.ptr (.typedef "SSL" (.structTy "ssl_st"))), (.ptr (.int .u8)), (.ptr (.int .u8)), (.ptr (.typedef "EVP_CIPHER_CTX" (.structTy "evp_cipher_ctx_st"))), (.ptr (.typedef "EVP_MAC_CTX" (.structTy "evp_mac_ctx_st"))), (.int .i32)] false)), ("status_cb", (.fnPtr (.int .i32) [(.ptr (.typedef "SSL" (.structTy "ssl_st"))), (.ptr .void)] false)), ("status_arg", (.ptr .void)), ("status_type", (.int .i32)), ("max_fragment_len_mode", (.typedef "uint8_t" (.typedef "__uint8_t" (.int .u8)))), ("supportedgroups_len", (.typedef "size_t" (.int .u64))), ("supportedgroups", (.ptr (.typedef "uint16_t" (.typedef "__uint16_t" (.int .u16))))), ("keyshares_len", (.typedef "size_t" (.int .u64))), ("keyshares", (.ptr (.typedef "uint16_t" (.typedef "__uint16_t" (.int .u16))))), ("tuples_len", (.typedef "size_t" (.int .u64))), ("tuples", (.ptr (.typedef "size_t" (.int .u64)))), ("alpn_select_cb", (.fnPtr (.int .i32) [(.ptr (.typedef "SSL" (.structTy "ssl_st"))), (.ptr (.ptr (.const_ (.int .u8)))), (.ptr (.int .u8)), (.ptr (.const_ (.int .u8))), (.int .u32), (.ptr .void)] false)), ("alpn_select_cb_arg", (.ptr .void)), ("alpn", (.ptr (.int .u8))), ("alpn_len", (.typedef "size_t" (.int .u64))), ("npn_advertised_cb", (.typedef "SSL_CTX_npn_advertised_cb_func" (.fnPtr (.int .i32) [(.ptr (.typedef "SSL" (.structTy "ssl_st"))), (.ptr (.ptr (.const_ (.int .u8)))), (.ptr (.int .u32)), (.ptr .void)] false))), ("npn_advertised_cb_arg", (.ptr .void)), ("npn_select_cb", (.typedef "SSL_CTX_npn_select_cb_func" (.fnPtr (.int .i32) [(.ptr (.typedef "SSL" (.structTy "ssl_st"))), (.ptr (.ptr (.int .u8))), (.ptr (.int .u8)), (.ptr (.const_ (.int .u8))), (.int .u32), (.ptr .void)] false))), ("npn_select_cb_arg", (.ptr .void)), ("cookie_hmac_key", (.array (.int .u8) (some 32))), ("ech", (.typedef "OSSL_ECH_CTX" (.structTy "ossl_ech_ctx_st")))]) "alpn_len" = some (152, (.typedef "size_t" (.int .u64)))) :
    PCMBodyValid prog cfg ext n "SSL_CTX_get0_alpn_protos" OpenSSL.Ssl.SslLib.sourceTU_fn_SSL_CTX_get0_alpn_protos (SSL_CTX_get0_alpn_protos_inferred_spec prog.tags) := by
  pcm_enter
  rcases _g with ⟨b0, o0, b1, o1, b2, o2, q, v0, v1⟩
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

/-- `SSL_CTX_get0_certificate`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
The postcondition says that the result is canonical and hands the footprint back: a cell
that is only read as it was, any other cell without its value. -/
def SSL_CTX_get0_certificate_inferred_spec (tags : TypeEnv) : PCMFnSpec where
  paramTys := OpenSSL.Ssl.SslLib.sourceTU_fn_SSL_CTX_get0_certificate.params.map (·.ty)
  retTy := OpenSSL.Ssl.SslLib.sourceTU_fn_SSL_CTX_get0_certificate.retTy
  ghost := BlockId × Nat × BlockId × Nat × BlockId × Nat × Frac × Val
  pre := fun g args =>
    ⌜args = [.ptr g.1 (Int64.ofInt (g.2.1 : Int))] ∧ g.2.1 + 376 < ptrDiffLimit ∧ g.2.2.2.1 < ptrDiffLimit ∧ g.2.2.2.2.2.1 < ptrDiffLimit⌝ ∗
    PointsTo tags g.1 (g.2.1 + 376) g.2.2.2.2.2.2.1 (.ptr (.structTy "cert_st")) (.ptr g.2.2.1 (Int64.ofInt (g.2.2.2.1 : Int))) ∗
    PointsTo tags g.2.2.1 (g.2.2.2.1 + 0) g.2.2.2.2.2.2.1 (.ptr (.typedef "CERT_PKEY" (.structTy "cert_pkey_st"))) (.ptr g.2.2.2.2.1 (Int64.ofInt (g.2.2.2.2.2.1 : Int))) ∗
    PointsTo tags g.2.2.2.2.1 (g.2.2.2.2.2.1 + 0) g.2.2.2.2.2.2.1 (.ptr (.typedef "X509" (.structTy "x509_st"))) g.2.2.2.2.2.2.2
  post := fun g _ rv =>
    ⌜PCMRetCanon OpenSSL.Ssl.SslLib.sourceTU_fn_SSL_CTX_get0_certificate.retTy rv⌝ ∗
    PointsTo tags g.1 (g.2.1 + 376) g.2.2.2.2.2.2.1 (.ptr (.structTy "cert_st")) (.ptr g.2.2.1 (Int64.ofInt (g.2.2.2.1 : Int))) ∗
    PointsTo tags g.2.2.1 (g.2.2.2.1 + 0) g.2.2.2.2.2.2.1 (.ptr (.typedef "CERT_PKEY" (.structTy "cert_pkey_st"))) (.ptr g.2.2.2.2.1 (Int64.ofInt (g.2.2.2.2.2.1 : Int))) ∗
    PointsTo tags g.2.2.2.2.1 (g.2.2.2.2.2.1 + 0) g.2.2.2.2.2.2.1 (.ptr (.typedef "X509" (.structTy "x509_st"))) g.2.2.2.2.2.2.2

theorem SSL_CTX_get0_certificate_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat}
    (hfl0 : fieldLayout? prog.tags (.structTy "ssl_ctx_st") "cert" = some (376, (.ptr (.structTy "cert_st"))))
    (hfl1 : fieldLayout? prog.tags (.structTy "cert_st") "key" = some (0, (.ptr (.typedef "CERT_PKEY" (.structTy "cert_pkey_st")))))
    (hfl2 : fieldLayout? prog.tags (.structTy "cert_pkey_st") "x509" = some (0, (.ptr (.typedef "X509" (.structTy "x509_st"))))) :
    PCMBodyValid prog cfg ext n "SSL_CTX_get0_certificate" OpenSSL.Ssl.SslLib.sourceTU_fn_SSL_CTX_get0_certificate (SSL_CTX_get0_certificate_inferred_spec prog.tags) := by
  pcm_enter
  rcases _g with ⟨b0, o0, b1, o1, b2, o2, q, v2⟩
  have ⟨⟨heq, _hlim0, _hlim1, _hlim2⟩, _hSt⟩ := _hSt.elim_pure_sep_right
  dsimp only at heq _hSt _hlim0 _hlim1 _hlim2
  injection heq with _ha0 _
  subst _ha0
  pcm_run

end

section

open C99 Machine C99.Sem C99.Spec C99.Proof C99.Logic SepLogic SepLogic.PCM

/-- `SSL_CTX_get0_client_cert_type`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
The postcondition says that the result is canonical and hands the footprint back: a cell
that is only read as it was, any other cell without its value. -/
def SSL_CTX_get0_client_cert_type_inferred_spec (tags : TypeEnv) : PCMFnSpec where
  paramTys := OpenSSL.Ssl.SslLib.sourceTU_fn_SSL_CTX_get0_client_cert_type.params.map (·.ty)
  retTy := OpenSSL.Ssl.SslLib.sourceTU_fn_SSL_CTX_get0_client_cert_type.retTy
  ghost := BlockId × Nat × BlockId × Nat × BlockId × Nat × Frac × Val × BitVec 64
  pre := fun g args =>
    ⌜args = [.ptr g.1 (Int64.ofInt (g.2.1 : Int)), .ptr g.2.2.1 (Int64.ofInt (g.2.2.2.1 : Int)), .ptr g.2.2.2.2.1 (Int64.ofInt (g.2.2.2.2.2.1 : Int))] ∧ g.2.1 + 1784 < ptrDiffLimit ∧ g.2.2.2.1 < ptrDiffLimit ∧ g.2.2.2.2.2.1 < ptrDiffLimit⌝ ∗
    PointsTo tags g.1 (g.2.1 + 1776) g.2.2.2.2.2.2.1 (.ptr (.int .u8)) g.2.2.2.2.2.2.2.1 ∗
    PointsTo tags g.1 (g.2.1 + 1784) g.2.2.2.2.2.2.1 (.typedef "size_t" (.int .u64)) (.int .u64 g.2.2.2.2.2.2.2.2) ∗
    PointsToAny tags g.2.2.1 (g.2.2.2.1 + 0) (.ptr (.int .u8)) ∗
    PointsToAny tags g.2.2.2.2.1 (g.2.2.2.2.2.1 + 0) (.typedef "size_t" (.int .u64))
  post := fun g _ rv =>
    ⌜PCMRetCanon OpenSSL.Ssl.SslLib.sourceTU_fn_SSL_CTX_get0_client_cert_type.retTy rv⌝ ∗
    PointsTo tags g.1 (g.2.1 + 1776) g.2.2.2.2.2.2.1 (.ptr (.int .u8)) g.2.2.2.2.2.2.2.1 ∗
    PointsTo tags g.1 (g.2.1 + 1784) g.2.2.2.2.2.2.1 (.typedef "size_t" (.int .u64)) (.int .u64 g.2.2.2.2.2.2.2.2) ∗
    PointsToAny tags g.2.2.1 (g.2.2.2.1 + 0) (.ptr (.int .u8)) ∗
    PointsToAny tags g.2.2.2.2.1 (g.2.2.2.2.2.1 + 0) (.typedef "size_t" (.int .u64))

theorem SSL_CTX_get0_client_cert_type_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat}
    (hfl0 : fieldLayout? prog.tags (.structTy "ssl_ctx_st") "client_cert_type" = some (1776, (.ptr (.int .u8))))
    (hfl1 : fieldLayout? prog.tags (.structTy "ssl_ctx_st") "client_cert_type_len" = some (1784, (.typedef "size_t" (.int .u64)))) :
    PCMBodyValid prog cfg ext n "SSL_CTX_get0_client_cert_type" OpenSSL.Ssl.SslLib.sourceTU_fn_SSL_CTX_get0_client_cert_type (SSL_CTX_get0_client_cert_type_inferred_spec prog.tags) := by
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

/-- `SSL_CTX_get0_ctlog_store`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
The postcondition says that the result is canonical and hands the footprint back: a cell
that is only read as it was, any other cell without its value. -/
def SSL_CTX_get0_ctlog_store_inferred_spec (tags : TypeEnv) : PCMFnSpec where
  paramTys := OpenSSL.Ssl.SslLib.sourceTU_fn_SSL_CTX_get0_ctlog_store.params.map (·.ty)
  retTy := OpenSSL.Ssl.SslLib.sourceTU_fn_SSL_CTX_get0_ctlog_store.retTy
  ghost := BlockId × Nat × Frac × Val
  pre := fun g args =>
    ⌜args = [.ptr g.1 (Int64.ofInt (g.2.1 : Int))] ∧ g.2.1 + 496 < ptrDiffLimit⌝ ∗
    PointsTo tags g.1 (g.2.1 + 496) g.2.2.1 (.ptr (.typedef "CTLOG_STORE" (.structTy "ctlog_store_st"))) g.2.2.2
  post := fun g _ rv =>
    ⌜PCMRetCanon OpenSSL.Ssl.SslLib.sourceTU_fn_SSL_CTX_get0_ctlog_store.retTy rv⌝ ∗
    PointsTo tags g.1 (g.2.1 + 496) g.2.2.1 (.ptr (.typedef "CTLOG_STORE" (.structTy "ctlog_store_st"))) g.2.2.2

theorem SSL_CTX_get0_ctlog_store_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat}
    (hfl0 : fieldLayout? prog.tags (.structTy "ssl_ctx_st") "ctlog_store" = some (496, (.ptr (.typedef "CTLOG_STORE" (.structTy "ctlog_store_st"))))) :
    PCMBodyValid prog cfg ext n "SSL_CTX_get0_ctlog_store" OpenSSL.Ssl.SslLib.sourceTU_fn_SSL_CTX_get0_ctlog_store (SSL_CTX_get0_ctlog_store_inferred_spec prog.tags) := by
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

/-- `SSL_CTX_get0_param`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
The postcondition says that the result is canonical and hands the footprint back: a cell
that is only read as it was, any other cell without its value. -/
def SSL_CTX_get0_param_inferred_spec (tags : TypeEnv) : PCMFnSpec where
  paramTys := OpenSSL.Ssl.SslLib.sourceTU_fn_SSL_CTX_get0_param.params.map (·.ty)
  retTy := OpenSSL.Ssl.SslLib.sourceTU_fn_SSL_CTX_get0_param.retTy
  ghost := BlockId × Nat × Frac × Val
  pre := fun g args =>
    ⌜args = [.ptr g.1 (Int64.ofInt (g.2.1 : Int))] ∧ g.2.1 + 480 < ptrDiffLimit⌝ ∗
    PointsTo tags g.1 (g.2.1 + 480) g.2.2.1 (.ptr (.typedef "X509_VERIFY_PARAM" (.structTy "X509_VERIFY_PARAM_st"))) g.2.2.2
  post := fun g _ rv =>
    ⌜PCMRetCanon OpenSSL.Ssl.SslLib.sourceTU_fn_SSL_CTX_get0_param.retTy rv⌝ ∗
    PointsTo tags g.1 (g.2.1 + 480) g.2.2.1 (.ptr (.typedef "X509_VERIFY_PARAM" (.structTy "X509_VERIFY_PARAM_st"))) g.2.2.2

theorem SSL_CTX_get0_param_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat}
    (hfl0 : fieldLayout? prog.tags (.structTy "ssl_ctx_st") "param" = some (480, (.ptr (.typedef "X509_VERIFY_PARAM" (.structTy "X509_VERIFY_PARAM_st"))))) :
    PCMBodyValid prog cfg ext n "SSL_CTX_get0_param" OpenSSL.Ssl.SslLib.sourceTU_fn_SSL_CTX_get0_param (SSL_CTX_get0_param_inferred_spec prog.tags) := by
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

/-- `SSL_CTX_get0_privatekey`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
The postcondition says that the result is canonical and hands the footprint back: a cell
that is only read as it was, any other cell without its value. -/
def SSL_CTX_get0_privatekey_inferred_spec (tags : TypeEnv) : PCMFnSpec where
  paramTys := OpenSSL.Ssl.SslLib.sourceTU_fn_SSL_CTX_get0_privatekey.params.map (·.ty)
  retTy := OpenSSL.Ssl.SslLib.sourceTU_fn_SSL_CTX_get0_privatekey.retTy
  ghost := BlockId × Nat × BlockId × Nat × BlockId × Nat × Frac × Val
  pre := fun g args =>
    ⌜args = [.ptr g.1 (Int64.ofInt (g.2.1 : Int))] ∧ g.2.1 + 376 < ptrDiffLimit ∧ g.2.2.2.1 < ptrDiffLimit ∧ g.2.2.2.2.2.1 + 8 < ptrDiffLimit⌝ ∗
    PointsTo tags g.1 (g.2.1 + 376) g.2.2.2.2.2.2.1 (.ptr (.structTy "cert_st")) (.ptr g.2.2.1 (Int64.ofInt (g.2.2.2.1 : Int))) ∗
    PointsTo tags g.2.2.1 (g.2.2.2.1 + 0) g.2.2.2.2.2.2.1 (.ptr (.typedef "CERT_PKEY" (.structTy "cert_pkey_st"))) (.ptr g.2.2.2.2.1 (Int64.ofInt (g.2.2.2.2.2.1 : Int))) ∗
    PointsTo tags g.2.2.2.2.1 (g.2.2.2.2.2.1 + 8) g.2.2.2.2.2.2.1 (.ptr (.typedef "EVP_PKEY" (.structTy "evp_pkey_st"))) g.2.2.2.2.2.2.2
  post := fun g _ rv =>
    ⌜PCMRetCanon OpenSSL.Ssl.SslLib.sourceTU_fn_SSL_CTX_get0_privatekey.retTy rv⌝ ∗
    PointsTo tags g.1 (g.2.1 + 376) g.2.2.2.2.2.2.1 (.ptr (.structTy "cert_st")) (.ptr g.2.2.1 (Int64.ofInt (g.2.2.2.1 : Int))) ∗
    PointsTo tags g.2.2.1 (g.2.2.2.1 + 0) g.2.2.2.2.2.2.1 (.ptr (.typedef "CERT_PKEY" (.structTy "cert_pkey_st"))) (.ptr g.2.2.2.2.1 (Int64.ofInt (g.2.2.2.2.2.1 : Int))) ∗
    PointsTo tags g.2.2.2.2.1 (g.2.2.2.2.2.1 + 8) g.2.2.2.2.2.2.1 (.ptr (.typedef "EVP_PKEY" (.structTy "evp_pkey_st"))) g.2.2.2.2.2.2.2

theorem SSL_CTX_get0_privatekey_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat}
    (hfl0 : fieldLayout? prog.tags (.structTy "ssl_ctx_st") "cert" = some (376, (.ptr (.structTy "cert_st"))))
    (hfl1 : fieldLayout? prog.tags (.structTy "cert_st") "key" = some (0, (.ptr (.typedef "CERT_PKEY" (.structTy "cert_pkey_st")))))
    (hfl2 : fieldLayout? prog.tags (.structTy "cert_pkey_st") "privatekey" = some (8, (.ptr (.typedef "EVP_PKEY" (.structTy "evp_pkey_st"))))) :
    PCMBodyValid prog cfg ext n "SSL_CTX_get0_privatekey" OpenSSL.Ssl.SslLib.sourceTU_fn_SSL_CTX_get0_privatekey (SSL_CTX_get0_privatekey_inferred_spec prog.tags) := by
  pcm_enter
  rcases _g with ⟨b0, o0, b1, o1, b2, o2, q, v2⟩
  have ⟨⟨heq, _hlim0, _hlim1, _hlim2⟩, _hSt⟩ := _hSt.elim_pure_sep_right
  dsimp only at heq _hSt _hlim0 _hlim1 _hlim2
  injection heq with _ha0 _
  subst _ha0
  pcm_run

end

section

open C99 Machine C99.Sem C99.Spec C99.Proof C99.Logic SepLogic SepLogic.PCM

/-- `SSL_CTX_get0_security_ex_data`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
The postcondition says that the result is canonical and hands the footprint back: a cell
that is only read as it was, any other cell without its value. -/
def SSL_CTX_get0_security_ex_data_inferred_spec (tags : TypeEnv) : PCMFnSpec where
  paramTys := OpenSSL.Ssl.SslLib.sourceTU_fn_SSL_CTX_get0_security_ex_data.params.map (·.ty)
  retTy := OpenSSL.Ssl.SslLib.sourceTU_fn_SSL_CTX_get0_security_ex_data.retTy
  ghost := BlockId × Nat × BlockId × Nat × Frac × Val
  pre := fun g args =>
    ⌜args = [.ptr g.1 (Int64.ofInt (g.2.1 : Int))] ∧ g.2.1 + 376 < ptrDiffLimit ∧ g.2.2.2.1 + 160 < ptrDiffLimit⌝ ∗
    PointsTo tags g.1 (g.2.1 + 376) g.2.2.2.2.1 (.ptr (.structTy "cert_st")) (.ptr g.2.2.1 (Int64.ofInt (g.2.2.2.1 : Int))) ∗
    PointsTo tags g.2.2.1 (g.2.2.2.1 + 160) g.2.2.2.2.1 (.ptr .void) g.2.2.2.2.2
  post := fun g _ rv =>
    ⌜PCMRetCanon OpenSSL.Ssl.SslLib.sourceTU_fn_SSL_CTX_get0_security_ex_data.retTy rv⌝ ∗
    PointsTo tags g.1 (g.2.1 + 376) g.2.2.2.2.1 (.ptr (.structTy "cert_st")) (.ptr g.2.2.1 (Int64.ofInt (g.2.2.2.1 : Int))) ∗
    PointsTo tags g.2.2.1 (g.2.2.2.1 + 160) g.2.2.2.2.1 (.ptr .void) g.2.2.2.2.2

theorem SSL_CTX_get0_security_ex_data_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat}
    (hfl0 : fieldLayout? prog.tags (.structTy "ssl_ctx_st") "cert" = some (376, (.ptr (.structTy "cert_st"))))
    (hfl1 : fieldLayout? prog.tags (.structTy "cert_st") "sec_ex" = some (160, (.ptr .void))) :
    PCMBodyValid prog cfg ext n "SSL_CTX_get0_security_ex_data" OpenSSL.Ssl.SslLib.sourceTU_fn_SSL_CTX_get0_security_ex_data (SSL_CTX_get0_security_ex_data_inferred_spec prog.tags) := by
  pcm_enter
  rcases _g with ⟨b0, o0, b1, o1, q, v1⟩
  have ⟨⟨heq, _hlim0, _hlim1⟩, _hSt⟩ := _hSt.elim_pure_sep_right
  dsimp only at heq _hSt _hlim0 _hlim1
  injection heq with _ha0 _
  subst _ha0
  pcm_run

end

section

open C99 Machine C99.Sem C99.Spec C99.Proof C99.Logic SepLogic SepLogic.PCM

/-- `SSL_CTX_get0_server_cert_type`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
The postcondition says that the result is canonical and hands the footprint back: a cell
that is only read as it was, any other cell without its value. -/
def SSL_CTX_get0_server_cert_type_inferred_spec (tags : TypeEnv) : PCMFnSpec where
  paramTys := OpenSSL.Ssl.SslLib.sourceTU_fn_SSL_CTX_get0_server_cert_type.params.map (·.ty)
  retTy := OpenSSL.Ssl.SslLib.sourceTU_fn_SSL_CTX_get0_server_cert_type.retTy
  ghost := BlockId × Nat × BlockId × Nat × BlockId × Nat × Frac × Val × BitVec 64
  pre := fun g args =>
    ⌜args = [.ptr g.1 (Int64.ofInt (g.2.1 : Int)), .ptr g.2.2.1 (Int64.ofInt (g.2.2.2.1 : Int)), .ptr g.2.2.2.2.1 (Int64.ofInt (g.2.2.2.2.2.1 : Int))] ∧ g.2.1 + 1800 < ptrDiffLimit ∧ g.2.2.2.1 < ptrDiffLimit ∧ g.2.2.2.2.2.1 < ptrDiffLimit⌝ ∗
    PointsTo tags g.1 (g.2.1 + 1792) g.2.2.2.2.2.2.1 (.ptr (.int .u8)) g.2.2.2.2.2.2.2.1 ∗
    PointsTo tags g.1 (g.2.1 + 1800) g.2.2.2.2.2.2.1 (.typedef "size_t" (.int .u64)) (.int .u64 g.2.2.2.2.2.2.2.2) ∗
    PointsToAny tags g.2.2.1 (g.2.2.2.1 + 0) (.ptr (.int .u8)) ∗
    PointsToAny tags g.2.2.2.2.1 (g.2.2.2.2.2.1 + 0) (.typedef "size_t" (.int .u64))
  post := fun g _ rv =>
    ⌜PCMRetCanon OpenSSL.Ssl.SslLib.sourceTU_fn_SSL_CTX_get0_server_cert_type.retTy rv⌝ ∗
    PointsTo tags g.1 (g.2.1 + 1792) g.2.2.2.2.2.2.1 (.ptr (.int .u8)) g.2.2.2.2.2.2.2.1 ∗
    PointsTo tags g.1 (g.2.1 + 1800) g.2.2.2.2.2.2.1 (.typedef "size_t" (.int .u64)) (.int .u64 g.2.2.2.2.2.2.2.2) ∗
    PointsToAny tags g.2.2.1 (g.2.2.2.1 + 0) (.ptr (.int .u8)) ∗
    PointsToAny tags g.2.2.2.2.1 (g.2.2.2.2.2.1 + 0) (.typedef "size_t" (.int .u64))

theorem SSL_CTX_get0_server_cert_type_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat}
    (hfl0 : fieldLayout? prog.tags (.structTy "ssl_ctx_st") "server_cert_type" = some (1792, (.ptr (.int .u8))))
    (hfl1 : fieldLayout? prog.tags (.structTy "ssl_ctx_st") "server_cert_type_len" = some (1800, (.typedef "size_t" (.int .u64)))) :
    PCMBodyValid prog cfg ext n "SSL_CTX_get0_server_cert_type" OpenSSL.Ssl.SslLib.sourceTU_fn_SSL_CTX_get0_server_cert_type (SSL_CTX_get0_server_cert_type_inferred_spec prog.tags) := by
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

/-- `SSL_CTX_get_cert_store`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
The postcondition says that the result is canonical and hands the footprint back: a cell
that is only read as it was, any other cell without its value. -/
def SSL_CTX_get_cert_store_inferred_spec (tags : TypeEnv) : PCMFnSpec where
  paramTys := OpenSSL.Ssl.SslLib.sourceTU_fn_SSL_CTX_get_cert_store.params.map (·.ty)
  retTy := OpenSSL.Ssl.SslLib.sourceTU_fn_SSL_CTX_get_cert_store.retTy
  ghost := BlockId × Nat × Frac × Val
  pre := fun g args =>
    ⌜args = [.ptr g.1 (Int64.ofInt (g.2.1 : Int))] ∧ g.2.1 + 40 < ptrDiffLimit⌝ ∗
    PointsTo tags g.1 (g.2.1 + 40) g.2.2.1 (.ptr (.structTy "x509_store_st")) g.2.2.2
  post := fun g _ rv =>
    ⌜PCMRetCanon OpenSSL.Ssl.SslLib.sourceTU_fn_SSL_CTX_get_cert_store.retTy rv⌝ ∗
    PointsTo tags g.1 (g.2.1 + 40) g.2.2.1 (.ptr (.structTy "x509_store_st")) g.2.2.2

theorem SSL_CTX_get_cert_store_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat}
    (hfl0 : fieldLayout? prog.tags (.structTy "ssl_ctx_st") "cert_store" = some (40, (.ptr (.structTy "x509_store_st")))) :
    PCMBodyValid prog cfg ext n "SSL_CTX_get_cert_store" OpenSSL.Ssl.SslLib.sourceTU_fn_SSL_CTX_get_cert_store (SSL_CTX_get_cert_store_inferred_spec prog.tags) := by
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

/-- `SSL_CTX_get_ciphers`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
The postcondition says that the result is canonical and hands the footprint back: a cell
that is only read as it was, any other cell without its value. -/
def SSL_CTX_get_ciphers_inferred_spec (tags : TypeEnv) : PCMFnSpec where
  paramTys := OpenSSL.Ssl.SslLib.sourceTU_fn_SSL_CTX_get_ciphers.params.map (·.ty)
  retTy := OpenSSL.Ssl.SslLib.sourceTU_fn_SSL_CTX_get_ciphers.retTy
  ghost := BlockId × Nat × Frac × Val
  pre := fun g args =>
    ⌜args = [.ptr g.1 (Int64.ofInt (g.2.1 : Int))] ∧ g.2.1 + 16 < ptrDiffLimit⌝ ∗
    PointsTo tags g.1 (g.2.1 + 16) g.2.2.1 (.ptr (.structTy "stack_st_SSL_CIPHER")) g.2.2.2
  post := fun g _ rv =>
    ⌜PCMRetCanon OpenSSL.Ssl.SslLib.sourceTU_fn_SSL_CTX_get_ciphers.retTy rv⌝ ∗
    PointsTo tags g.1 (g.2.1 + 16) g.2.2.1 (.ptr (.structTy "stack_st_SSL_CIPHER")) g.2.2.2

theorem SSL_CTX_get_ciphers_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat}
    (hfl0 : fieldLayout? prog.tags (.structTy "ssl_ctx_st") "cipher_list" = some (16, (.ptr (.structTy "stack_st_SSL_CIPHER")))) :
    PCMBodyValid prog cfg ext n "SSL_CTX_get_ciphers" OpenSSL.Ssl.SslLib.sourceTU_fn_SSL_CTX_get_ciphers (SSL_CTX_get_ciphers_inferred_spec prog.tags) := by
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

/-- `SSL_CTX_get_default_passwd_cb`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
The postcondition says that the result is canonical and hands the footprint back: a cell
that is only read as it was, any other cell without its value. -/
def SSL_CTX_get_default_passwd_cb_inferred_spec (tags : TypeEnv) : PCMFnSpec where
  paramTys := OpenSSL.Ssl.SslLib.sourceTU_fn_SSL_CTX_get_default_passwd_cb.params.map (·.ty)
  retTy := OpenSSL.Ssl.SslLib.sourceTU_fn_SSL_CTX_get_default_passwd_cb.retTy
  ghost := BlockId × Nat × Frac × Val
  pre := fun g args =>
    ⌜args = [.ptr g.1 (Int64.ofInt (g.2.1 : Int))] ∧ g.2.1 + 224 < ptrDiffLimit⌝ ∗
    PointsTo tags g.1 (g.2.1 + 224) g.2.2.1 (.typedef "pem_password_cb *" (.fnPtr (.int .i32) [(.ptr (.int .i8)), (.int .i32), (.int .i32), (.ptr .void)] false)) g.2.2.2
  post := fun g _ rv =>
    ⌜PCMRetCanon OpenSSL.Ssl.SslLib.sourceTU_fn_SSL_CTX_get_default_passwd_cb.retTy rv⌝ ∗
    PointsTo tags g.1 (g.2.1 + 224) g.2.2.1 (.typedef "pem_password_cb *" (.fnPtr (.int .i32) [(.ptr (.int .i8)), (.int .i32), (.int .i32), (.ptr .void)] false)) g.2.2.2

theorem SSL_CTX_get_default_passwd_cb_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat}
    (hfl0 : fieldLayout? prog.tags (.structTy "ssl_ctx_st") "default_passwd_callback" = some (224, (.typedef "pem_password_cb *" (.fnPtr (.int .i32) [(.ptr (.int .i8)), (.int .i32), (.int .i32), (.ptr .void)] false)))) :
    PCMBodyValid prog cfg ext n "SSL_CTX_get_default_passwd_cb" OpenSSL.Ssl.SslLib.sourceTU_fn_SSL_CTX_get_default_passwd_cb (SSL_CTX_get_default_passwd_cb_inferred_spec prog.tags) := by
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

/-- `SSL_CTX_get_default_passwd_cb_userdata`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
The postcondition says that the result is canonical and hands the footprint back: a cell
that is only read as it was, any other cell without its value. -/
def SSL_CTX_get_default_passwd_cb_userdata_inferred_spec (tags : TypeEnv) : PCMFnSpec where
  paramTys := OpenSSL.Ssl.SslLib.sourceTU_fn_SSL_CTX_get_default_passwd_cb_userdata.params.map (·.ty)
  retTy := OpenSSL.Ssl.SslLib.sourceTU_fn_SSL_CTX_get_default_passwd_cb_userdata.retTy
  ghost := BlockId × Nat × Frac × Val
  pre := fun g args =>
    ⌜args = [.ptr g.1 (Int64.ofInt (g.2.1 : Int))] ∧ g.2.1 + 232 < ptrDiffLimit⌝ ∗
    PointsTo tags g.1 (g.2.1 + 232) g.2.2.1 (.ptr .void) g.2.2.2
  post := fun g _ rv =>
    ⌜PCMRetCanon OpenSSL.Ssl.SslLib.sourceTU_fn_SSL_CTX_get_default_passwd_cb_userdata.retTy rv⌝ ∗
    PointsTo tags g.1 (g.2.1 + 232) g.2.2.1 (.ptr .void) g.2.2.2

theorem SSL_CTX_get_default_passwd_cb_userdata_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat}
    (hfl0 : fieldLayout? prog.tags (.structTy "ssl_ctx_st") "default_passwd_callback_userdata" = some (232, (.ptr .void))) :
    PCMBodyValid prog cfg ext n "SSL_CTX_get_default_passwd_cb_userdata" OpenSSL.Ssl.SslLib.sourceTU_fn_SSL_CTX_get_default_passwd_cb_userdata (SSL_CTX_get_default_passwd_cb_userdata_inferred_spec prog.tags) := by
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

/-- `SSL_CTX_get_keylog_callback`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
The postcondition says that the result is canonical and hands the footprint back: a cell
that is only read as it was, any other cell without its value. -/
def SSL_CTX_get_keylog_callback_inferred_spec (tags : TypeEnv) : PCMFnSpec where
  paramTys := OpenSSL.Ssl.SslLib.sourceTU_fn_SSL_CTX_get_keylog_callback.params.map (·.ty)
  retTy := OpenSSL.Ssl.SslLib.sourceTU_fn_SSL_CTX_get_keylog_callback.retTy
  ghost := BlockId × Nat × Frac × Val
  pre := fun g args =>
    ⌜args = [.ptr g.1 (Int64.ofInt (g.2.1 : Int))] ∧ g.2.1 + 1056 < ptrDiffLimit⌝ ∗
    PointsTo tags g.1 (g.2.1 + 1056) g.2.2.1 (.typedef "SSL_CTX_keylog_cb_func" (.fnPtr .void [(.ptr (.const_ (.typedef "SSL" (.structTy "ssl_st")))), (.ptr (.const_ (.int .i8)))] false)) g.2.2.2
  post := fun g _ rv =>
    ⌜PCMRetCanon OpenSSL.Ssl.SslLib.sourceTU_fn_SSL_CTX_get_keylog_callback.retTy rv⌝ ∗
    PointsTo tags g.1 (g.2.1 + 1056) g.2.2.1 (.typedef "SSL_CTX_keylog_cb_func" (.fnPtr .void [(.ptr (.const_ (.typedef "SSL" (.structTy "ssl_st")))), (.ptr (.const_ (.int .i8)))] false)) g.2.2.2

theorem SSL_CTX_get_keylog_callback_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat}
    (hfl0 : fieldLayout? prog.tags (.structTy "ssl_ctx_st") "keylog_callback" = some (1056, (.typedef "SSL_CTX_keylog_cb_func" (.fnPtr .void [(.ptr (.const_ (.typedef "SSL" (.structTy "ssl_st")))), (.ptr (.const_ (.int .i8)))] false)))) :
    PCMBodyValid prog cfg ext n "SSL_CTX_get_keylog_callback" OpenSSL.Ssl.SslLib.sourceTU_fn_SSL_CTX_get_keylog_callback (SSL_CTX_get_keylog_callback_inferred_spec prog.tags) := by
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

/-- `SSL_CTX_get_max_early_data`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
The postcondition says that the result is canonical and hands the footprint back: a cell
that is only read as it was, any other cell without its value. -/
def SSL_CTX_get_max_early_data_inferred_spec (tags : TypeEnv) : PCMFnSpec where
  paramTys := OpenSSL.Ssl.SslLib.sourceTU_fn_SSL_CTX_get_max_early_data.params.map (·.ty)
  retTy := OpenSSL.Ssl.SslLib.sourceTU_fn_SSL_CTX_get_max_early_data.retTy
  ghost := BlockId × Nat × Frac × BitVec 32
  pre := fun g args =>
    ⌜args = [.ptr g.1 (Int64.ofInt (g.2.1 : Int))] ∧ g.2.1 + 1064 < ptrDiffLimit⌝ ∗
    PointsTo tags g.1 (g.2.1 + 1064) g.2.2.1 (.typedef "uint32_t" (.typedef "__uint32_t" (.int .u32))) (.int .u32 g.2.2.2)
  post := fun g _ rv =>
    ⌜PCMRetCanon OpenSSL.Ssl.SslLib.sourceTU_fn_SSL_CTX_get_max_early_data.retTy rv⌝ ∗
    PointsTo tags g.1 (g.2.1 + 1064) g.2.2.1 (.typedef "uint32_t" (.typedef "__uint32_t" (.int .u32))) (.int .u32 g.2.2.2)

theorem SSL_CTX_get_max_early_data_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat}
    (hfl0 : fieldLayout? prog.tags (.structTy "ssl_ctx_st") "max_early_data" = some (1064, (.typedef "uint32_t" (.typedef "__uint32_t" (.int .u32))))) :
    PCMBodyValid prog cfg ext n "SSL_CTX_get_max_early_data" OpenSSL.Ssl.SslLib.sourceTU_fn_SSL_CTX_get_max_early_data (SSL_CTX_get_max_early_data_inferred_spec prog.tags) := by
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

/-- `SSL_CTX_get_num_tickets`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
The postcondition says that the result is canonical and hands the footprint back: a cell
that is only read as it was, any other cell without its value. -/
def SSL_CTX_get_num_tickets_inferred_spec (tags : TypeEnv) : PCMFnSpec where
  paramTys := OpenSSL.Ssl.SslLib.sourceTU_fn_SSL_CTX_get_num_tickets.params.map (·.ty)
  retTy := OpenSSL.Ssl.SslLib.sourceTU_fn_SSL_CTX_get_num_tickets.retTy
  ghost := BlockId × Nat × Frac × BitVec 64
  pre := fun g args =>
    ⌜args = [.ptr g.1 (Int64.ofInt (g.2.1 : Int))] ∧ g.2.1 + 1128 < ptrDiffLimit⌝ ∗
    PointsTo tags g.1 (g.2.1 + 1128) g.2.2.1 (.typedef "size_t" (.int .u64)) (.int .u64 g.2.2.2)
  post := fun g _ rv =>
    ⌜PCMRetCanon OpenSSL.Ssl.SslLib.sourceTU_fn_SSL_CTX_get_num_tickets.retTy rv⌝ ∗
    PointsTo tags g.1 (g.2.1 + 1128) g.2.2.1 (.typedef "size_t" (.int .u64)) (.int .u64 g.2.2.2)

theorem SSL_CTX_get_num_tickets_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat}
    (hfl0 : fieldLayout? prog.tags (.structTy "ssl_ctx_st") "num_tickets" = some (1128, (.typedef "size_t" (.int .u64)))) :
    PCMBodyValid prog cfg ext n "SSL_CTX_get_num_tickets" OpenSSL.Ssl.SslLib.sourceTU_fn_SSL_CTX_get_num_tickets (SSL_CTX_get_num_tickets_inferred_spec prog.tags) := by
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

/-- `SSL_CTX_get_options`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
The postcondition says that the result is canonical and hands the footprint back: a cell
that is only read as it was, any other cell without its value. -/
def SSL_CTX_get_options_inferred_spec (tags : TypeEnv) : PCMFnSpec where
  paramTys := OpenSSL.Ssl.SslLib.sourceTU_fn_SSL_CTX_get_options.params.map (·.ty)
  retTy := OpenSSL.Ssl.SslLib.sourceTU_fn_SSL_CTX_get_options.retTy
  ghost := BlockId × Nat × Frac × BitVec 64
  pre := fun g args =>
    ⌜args = [.ptr g.1 (Int64.ofInt (g.2.1 : Int))] ∧ g.2.1 + 344 < ptrDiffLimit⌝ ∗
    PointsTo tags g.1 (g.2.1 + 344) g.2.2.1 (.typedef "uint64_t" (.typedef "__uint64_t" (.int .u64))) (.int .u64 g.2.2.2)
  post := fun g _ rv =>
    ⌜PCMRetCanon OpenSSL.Ssl.SslLib.sourceTU_fn_SSL_CTX_get_options.retTy rv⌝ ∗
    PointsTo tags g.1 (g.2.1 + 344) g.2.2.1 (.typedef "uint64_t" (.typedef "__uint64_t" (.int .u64))) (.int .u64 g.2.2.2)

theorem SSL_CTX_get_options_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat}
    (hfl0 : fieldLayout? prog.tags (.structTy "ssl_ctx_st") "options" = some (344, (.typedef "uint64_t" (.typedef "__uint64_t" (.int .u64))))) :
    PCMBodyValid prog cfg ext n "SSL_CTX_get_options" OpenSSL.Ssl.SslLib.sourceTU_fn_SSL_CTX_get_options (SSL_CTX_get_options_inferred_spec prog.tags) := by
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

/-- `SSL_CTX_get_quiet_shutdown`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
The postcondition says that the result is canonical and hands the footprint back: a cell
that is only read as it was, any other cell without its value. -/
def SSL_CTX_get_quiet_shutdown_inferred_spec (tags : TypeEnv) : PCMFnSpec where
  paramTys := OpenSSL.Ssl.SslLib.sourceTU_fn_SSL_CTX_get_quiet_shutdown.params.map (·.ty)
  retTy := OpenSSL.Ssl.SslLib.sourceTU_fn_SSL_CTX_get_quiet_shutdown.retTy
  ghost := BlockId × Nat × Frac × BitVec 32
  pre := fun g args =>
    ⌜args = [.ptr g.1 (Int64.ofInt (g.2.1 : Int))] ∧ g.2.1 + 488 < ptrDiffLimit⌝ ∗
    PointsTo tags g.1 (g.2.1 + 488) g.2.2.1 (.int .i32) (.int .i32 g.2.2.2)
  post := fun g _ rv =>
    ⌜PCMRetCanon OpenSSL.Ssl.SslLib.sourceTU_fn_SSL_CTX_get_quiet_shutdown.retTy rv⌝ ∗
    PointsTo tags g.1 (g.2.1 + 488) g.2.2.1 (.int .i32) (.int .i32 g.2.2.2)

theorem SSL_CTX_get_quiet_shutdown_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat}
    (hfl0 : fieldLayout? prog.tags (.structTy "ssl_ctx_st") "quiet_shutdown" = some (488, (.int .i32))) :
    PCMBodyValid prog cfg ext n "SSL_CTX_get_quiet_shutdown" OpenSSL.Ssl.SslLib.sourceTU_fn_SSL_CTX_get_quiet_shutdown (SSL_CTX_get_quiet_shutdown_inferred_spec prog.tags) := by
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

/-- `SSL_CTX_get_record_padding_callback_arg`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
The postcondition says that the result is canonical and hands the footprint back: a cell
that is only read as it was, any other cell without its value. -/
def SSL_CTX_get_record_padding_callback_arg_inferred_spec (tags : TypeEnv) : PCMFnSpec where
  paramTys := OpenSSL.Ssl.SslLib.sourceTU_fn_SSL_CTX_get_record_padding_callback_arg.params.map (·.ty)
  retTy := OpenSSL.Ssl.SslLib.sourceTU_fn_SSL_CTX_get_record_padding_callback_arg.retTy
  ghost := BlockId × Nat × Frac × Val
  pre := fun g args =>
    ⌜args = [.ptr g.1 (Int64.ofInt (g.2.1 : Int))] ∧ g.2.1 + 1080 < ptrDiffLimit⌝ ∗
    PointsTo tags g.1 (g.2.1 + 1080) g.2.2.1 (.ptr .void) g.2.2.2
  post := fun g _ rv =>
    ⌜PCMRetCanon OpenSSL.Ssl.SslLib.sourceTU_fn_SSL_CTX_get_record_padding_callback_arg.retTy rv⌝ ∗
    PointsTo tags g.1 (g.2.1 + 1080) g.2.2.1 (.ptr .void) g.2.2.2

theorem SSL_CTX_get_record_padding_callback_arg_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat}
    (hfl0 : fieldLayout? prog.tags (.structTy "ssl_ctx_st") "record_padding_arg" = some (1080, (.ptr .void))) :
    PCMBodyValid prog cfg ext n "SSL_CTX_get_record_padding_callback_arg" OpenSSL.Ssl.SslLib.sourceTU_fn_SSL_CTX_get_record_padding_callback_arg (SSL_CTX_get_record_padding_callback_arg_inferred_spec prog.tags) := by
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

/-- `SSL_CTX_get_recv_max_early_data`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
The postcondition says that the result is canonical and hands the footprint back: a cell
that is only read as it was, any other cell without its value. -/
def SSL_CTX_get_recv_max_early_data_inferred_spec (tags : TypeEnv) : PCMFnSpec where
  paramTys := OpenSSL.Ssl.SslLib.sourceTU_fn_SSL_CTX_get_recv_max_early_data.params.map (·.ty)
  retTy := OpenSSL.Ssl.SslLib.sourceTU_fn_SSL_CTX_get_recv_max_early_data.retTy
  ghost := BlockId × Nat × Frac × BitVec 32
  pre := fun g args =>
    ⌜args = [.ptr g.1 (Int64.ofInt (g.2.1 : Int))] ∧ g.2.1 + 1068 < ptrDiffLimit⌝ ∗
    PointsTo tags g.1 (g.2.1 + 1068) g.2.2.1 (.typedef "uint32_t" (.typedef "__uint32_t" (.int .u32))) (.int .u32 g.2.2.2)
  post := fun g _ rv =>
    ⌜PCMRetCanon OpenSSL.Ssl.SslLib.sourceTU_fn_SSL_CTX_get_recv_max_early_data.retTy rv⌝ ∗
    PointsTo tags g.1 (g.2.1 + 1068) g.2.2.1 (.typedef "uint32_t" (.typedef "__uint32_t" (.int .u32))) (.int .u32 g.2.2.2)

theorem SSL_CTX_get_recv_max_early_data_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat}
    (hfl0 : fieldLayout? prog.tags (.structTy "ssl_ctx_st") "recv_max_early_data" = some (1068, (.typedef "uint32_t" (.typedef "__uint32_t" (.int .u32))))) :
    PCMBodyValid prog cfg ext n "SSL_CTX_get_recv_max_early_data" OpenSSL.Ssl.SslLib.sourceTU_fn_SSL_CTX_get_recv_max_early_data (SSL_CTX_get_recv_max_early_data_inferred_spec prog.tags) := by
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

/-- `SSL_CTX_get_security_callback`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
The postcondition says that the result is canonical and hands the footprint back: a cell
that is only read as it was, any other cell without its value. -/
def SSL_CTX_get_security_callback_inferred_spec (tags : TypeEnv) : PCMFnSpec where
  paramTys := OpenSSL.Ssl.SslLib.sourceTU_fn_SSL_CTX_get_security_callback.params.map (·.ty)
  retTy := OpenSSL.Ssl.SslLib.sourceTU_fn_SSL_CTX_get_security_callback.retTy
  ghost := BlockId × Nat × BlockId × Nat × Frac × Val
  pre := fun g args =>
    ⌜args = [.ptr g.1 (Int64.ofInt (g.2.1 : Int))] ∧ g.2.1 + 376 < ptrDiffLimit ∧ g.2.2.2.1 + 144 < ptrDiffLimit⌝ ∗
    PointsTo tags g.1 (g.2.1 + 376) g.2.2.2.2.1 (.ptr (.structTy "cert_st")) (.ptr g.2.2.1 (Int64.ofInt (g.2.2.2.1 : Int))) ∗
    PointsTo tags g.2.2.1 (g.2.2.2.1 + 144) g.2.2.2.2.1 (.fnPtr (.int .i32) [(.ptr (.const_ (.typedef "SSL" (.structTy "ssl_st")))), (.ptr (.const_ (.typedef "SSL_CTX" (.structTy "ssl_ctx_st")))), (.int .i32), (.int .i32), (.int .i32), (.ptr .void), (.ptr .void)] false) g.2.2.2.2.2
  post := fun g _ rv =>
    ⌜PCMRetCanon OpenSSL.Ssl.SslLib.sourceTU_fn_SSL_CTX_get_security_callback.retTy rv⌝ ∗
    PointsTo tags g.1 (g.2.1 + 376) g.2.2.2.2.1 (.ptr (.structTy "cert_st")) (.ptr g.2.2.1 (Int64.ofInt (g.2.2.2.1 : Int))) ∗
    PointsTo tags g.2.2.1 (g.2.2.2.1 + 144) g.2.2.2.2.1 (.fnPtr (.int .i32) [(.ptr (.const_ (.typedef "SSL" (.structTy "ssl_st")))), (.ptr (.const_ (.typedef "SSL_CTX" (.structTy "ssl_ctx_st")))), (.int .i32), (.int .i32), (.int .i32), (.ptr .void), (.ptr .void)] false) g.2.2.2.2.2

theorem SSL_CTX_get_security_callback_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat}
    (hfl0 : fieldLayout? prog.tags (.structTy "ssl_ctx_st") "cert" = some (376, (.ptr (.structTy "cert_st"))))
    (hfl1 : fieldLayout? prog.tags (.structTy "cert_st") "sec_cb" = some (144, (.fnPtr (.int .i32) [(.ptr (.const_ (.typedef "SSL" (.structTy "ssl_st")))), (.ptr (.const_ (.typedef "SSL_CTX" (.structTy "ssl_ctx_st")))), (.int .i32), (.int .i32), (.int .i32), (.ptr .void), (.ptr .void)] false))) :
    PCMBodyValid prog cfg ext n "SSL_CTX_get_security_callback" OpenSSL.Ssl.SslLib.sourceTU_fn_SSL_CTX_get_security_callback (SSL_CTX_get_security_callback_inferred_spec prog.tags) := by
  pcm_enter
  rcases _g with ⟨b0, o0, b1, o1, q, v1⟩
  have ⟨⟨heq, _hlim0, _hlim1⟩, _hSt⟩ := _hSt.elim_pure_sep_right
  dsimp only at heq _hSt _hlim0 _hlim1
  injection heq with _ha0 _
  subst _ha0
  pcm_run

end

section

open C99 Machine C99.Sem C99.Spec C99.Proof C99.Logic SepLogic SepLogic.PCM

/-- `SSL_CTX_get_security_level`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
The postcondition says that the result is canonical and hands the footprint back: a cell
that is only read as it was, any other cell without its value. -/
def SSL_CTX_get_security_level_inferred_spec (tags : TypeEnv) : PCMFnSpec where
  paramTys := OpenSSL.Ssl.SslLib.sourceTU_fn_SSL_CTX_get_security_level.params.map (·.ty)
  retTy := OpenSSL.Ssl.SslLib.sourceTU_fn_SSL_CTX_get_security_level.retTy
  ghost := BlockId × Nat × BlockId × Nat × Frac × BitVec 32
  pre := fun g args =>
    ⌜args = [.ptr g.1 (Int64.ofInt (g.2.1 : Int))] ∧ g.2.1 + 376 < ptrDiffLimit ∧ g.2.2.2.1 + 152 < ptrDiffLimit⌝ ∗
    PointsTo tags g.1 (g.2.1 + 376) g.2.2.2.2.1 (.ptr (.structTy "cert_st")) (.ptr g.2.2.1 (Int64.ofInt (g.2.2.2.1 : Int))) ∗
    PointsTo tags g.2.2.1 (g.2.2.2.1 + 152) g.2.2.2.2.1 (.int .i32) (.int .i32 g.2.2.2.2.2)
  post := fun g _ rv =>
    ⌜PCMRetCanon OpenSSL.Ssl.SslLib.sourceTU_fn_SSL_CTX_get_security_level.retTy rv⌝ ∗
    PointsTo tags g.1 (g.2.1 + 376) g.2.2.2.2.1 (.ptr (.structTy "cert_st")) (.ptr g.2.2.1 (Int64.ofInt (g.2.2.2.1 : Int))) ∗
    PointsTo tags g.2.2.1 (g.2.2.2.1 + 152) g.2.2.2.2.1 (.int .i32) (.int .i32 g.2.2.2.2.2)

theorem SSL_CTX_get_security_level_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat}
    (hfl0 : fieldLayout? prog.tags (.structTy "ssl_ctx_st") "cert" = some (376, (.ptr (.structTy "cert_st"))))
    (hfl1 : fieldLayout? prog.tags (.structTy "cert_st") "sec_level" = some (152, (.int .i32))) :
    PCMBodyValid prog cfg ext n "SSL_CTX_get_security_level" OpenSSL.Ssl.SslLib.sourceTU_fn_SSL_CTX_get_security_level (SSL_CTX_get_security_level_inferred_spec prog.tags) := by
  pcm_enter
  rcases _g with ⟨b0, o0, b1, o1, q, v1⟩
  have ⟨⟨heq, _hlim0, _hlim1⟩, _hSt⟩ := _hSt.elim_pure_sep_right
  dsimp only at heq _hSt _hlim0 _hlim1
  injection heq with _ha0 _
  subst _ha0
  pcm_run

end

section

open C99 Machine C99.Sem C99.Spec C99.Proof C99.Logic SepLogic SepLogic.PCM

/-- `SSL_CTX_get_ssl_method`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
The postcondition says that the result is canonical and hands the footprint back: a cell
that is only read as it was, any other cell without its value. -/
def SSL_CTX_get_ssl_method_inferred_spec (tags : TypeEnv) : PCMFnSpec where
  paramTys := OpenSSL.Ssl.SslLib.sourceTU_fn_SSL_CTX_get_ssl_method.params.map (·.ty)
  retTy := OpenSSL.Ssl.SslLib.sourceTU_fn_SSL_CTX_get_ssl_method.retTy
  ghost := BlockId × Nat × Frac × Val
  pre := fun g args =>
    ⌜args = [.ptr g.1 (Int64.ofInt (g.2.1 : Int))] ∧ g.2.1 + 8 < ptrDiffLimit⌝ ∗
    PointsTo tags g.1 (g.2.1 + 8) g.2.2.1 (.ptr (.const_ (.typedef "SSL_METHOD" (.structTy "ssl_method_st")))) g.2.2.2
  post := fun g _ rv =>
    ⌜PCMRetCanon OpenSSL.Ssl.SslLib.sourceTU_fn_SSL_CTX_get_ssl_method.retTy rv⌝ ∗
    PointsTo tags g.1 (g.2.1 + 8) g.2.2.1 (.ptr (.const_ (.typedef "SSL_METHOD" (.structTy "ssl_method_st")))) g.2.2.2

theorem SSL_CTX_get_ssl_method_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat}
    (hfl0 : fieldLayout? prog.tags (.structTy "ssl_ctx_st") "method" = some (8, (.ptr (.const_ (.typedef "SSL_METHOD" (.structTy "ssl_method_st")))))) :
    PCMBodyValid prog cfg ext n "SSL_CTX_get_ssl_method" OpenSSL.Ssl.SslLib.sourceTU_fn_SSL_CTX_get_ssl_method (SSL_CTX_get_ssl_method_inferred_spec prog.tags) := by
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

/-- `SSL_CTX_get_verify_callback`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
The postcondition says that the result is canonical and hands the footprint back: a cell
that is only read as it was, any other cell without its value. -/
def SSL_CTX_get_verify_callback_inferred_spec (tags : TypeEnv) : PCMFnSpec where
  paramTys := OpenSSL.Ssl.SslLib.sourceTU_fn_SSL_CTX_get_verify_callback.params.map (·.ty)
  retTy := OpenSSL.Ssl.SslLib.sourceTU_fn_SSL_CTX_get_verify_callback.retTy
  ghost := BlockId × Nat × Frac × Val
  pre := fun g args =>
    ⌜args = [.ptr g.1 (Int64.ofInt (g.2.1 : Int))] ∧ g.2.1 + 464 < ptrDiffLimit⌝ ∗
    PointsTo tags g.1 (g.2.1 + 464) g.2.2.1 (.fnPtr (.int .i32) [(.int .i32), (.ptr (.typedef "X509_STORE_CTX" (.structTy "x509_store_ctx_st")))] false) g.2.2.2
  post := fun g _ rv =>
    ⌜PCMRetCanon OpenSSL.Ssl.SslLib.sourceTU_fn_SSL_CTX_get_verify_callback.retTy rv⌝ ∗
    PointsTo tags g.1 (g.2.1 + 464) g.2.2.1 (.fnPtr (.int .i32) [(.int .i32), (.ptr (.typedef "X509_STORE_CTX" (.structTy "x509_store_ctx_st")))] false) g.2.2.2

theorem SSL_CTX_get_verify_callback_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat}
    (hfl0 : fieldLayout? prog.tags (.structTy "ssl_ctx_st") "default_verify_callback" = some (464, (.fnPtr (.int .i32) [(.int .i32), (.ptr (.typedef "X509_STORE_CTX" (.structTy "x509_store_ctx_st")))] false))) :
    PCMBodyValid prog cfg ext n "SSL_CTX_get_verify_callback" OpenSSL.Ssl.SslLib.sourceTU_fn_SSL_CTX_get_verify_callback (SSL_CTX_get_verify_callback_inferred_spec prog.tags) := by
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

/-- `SSL_CTX_get_verify_mode`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
The postcondition says that the result is canonical and hands the footprint back: a cell
that is only read as it was, any other cell without its value. -/
def SSL_CTX_get_verify_mode_inferred_spec (tags : TypeEnv) : PCMFnSpec where
  paramTys := OpenSSL.Ssl.SslLib.sourceTU_fn_SSL_CTX_get_verify_mode.params.map (·.ty)
  retTy := OpenSSL.Ssl.SslLib.sourceTU_fn_SSL_CTX_get_verify_mode.retTy
  ghost := BlockId × Nat × Frac × BitVec 32
  pre := fun g args =>
    ⌜args = [.ptr g.1 (Int64.ofInt (g.2.1 : Int))] ∧ g.2.1 + 416 < ptrDiffLimit⌝ ∗
    PointsTo tags g.1 (g.2.1 + 416) g.2.2.1 (.typedef "uint32_t" (.typedef "__uint32_t" (.int .u32))) (.int .u32 g.2.2.2)
  post := fun g _ rv =>
    ⌜PCMRetCanon OpenSSL.Ssl.SslLib.sourceTU_fn_SSL_CTX_get_verify_mode.retTy rv⌝ ∗
    PointsTo tags g.1 (g.2.1 + 416) g.2.2.1 (.typedef "uint32_t" (.typedef "__uint32_t" (.int .u32))) (.int .u32 g.2.2.2)

theorem SSL_CTX_get_verify_mode_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat}
    (hfl0 : fieldLayout? prog.tags (.structTy "ssl_ctx_st") "verify_mode" = some (416, (.typedef "uint32_t" (.typedef "__uint32_t" (.int .u32))))) :
    PCMBodyValid prog cfg ext n "SSL_CTX_get_verify_mode" OpenSSL.Ssl.SslLib.sourceTU_fn_SSL_CTX_get_verify_mode (SSL_CTX_get_verify_mode_inferred_spec prog.tags) := by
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

/-- `SSL_CTX_sessions`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
The postcondition says that the result is canonical and hands the footprint back: a cell
that is only read as it was, any other cell without its value. -/
def SSL_CTX_sessions_inferred_spec (tags : TypeEnv) : PCMFnSpec where
  paramTys := OpenSSL.Ssl.SslLib.sourceTU_fn_SSL_CTX_sessions.params.map (·.ty)
  retTy := OpenSSL.Ssl.SslLib.sourceTU_fn_SSL_CTX_sessions.retTy
  ghost := BlockId × Nat × Frac × Val
  pre := fun g args =>
    ⌜args = [.ptr g.1 (Int64.ofInt (g.2.1 : Int))] ∧ g.2.1 + 48 < ptrDiffLimit⌝ ∗
    PointsTo tags g.1 (g.2.1 + 48) g.2.2.1 (.ptr (.structTy "lhash_st_SSL_SESSION")) g.2.2.2
  post := fun g _ rv =>
    ⌜PCMRetCanon OpenSSL.Ssl.SslLib.sourceTU_fn_SSL_CTX_sessions.retTy rv⌝ ∗
    PointsTo tags g.1 (g.2.1 + 48) g.2.2.1 (.ptr (.structTy "lhash_st_SSL_SESSION")) g.2.2.2

theorem SSL_CTX_sessions_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat}
    (hfl0 : fieldLayout? prog.tags (.structTy "ssl_ctx_st") "sessions" = some (48, (.ptr (.structTy "lhash_st_SSL_SESSION")))) :
    PCMBodyValid prog cfg ext n "SSL_CTX_sessions" OpenSSL.Ssl.SslLib.sourceTU_fn_SSL_CTX_sessions (SSL_CTX_sessions_inferred_spec prog.tags) := by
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

/-- `SSL_CTX_set0_security_ex_data`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
The postcondition says that the result is canonical and hands the footprint back: a cell
that is only read as it was, any other cell without its value. -/
def SSL_CTX_set0_security_ex_data_inferred_spec (tags : TypeEnv) : PCMFnSpec where
  paramTys := OpenSSL.Ssl.SslLib.sourceTU_fn_SSL_CTX_set0_security_ex_data.params.map (·.ty)
  retTy := OpenSSL.Ssl.SslLib.sourceTU_fn_SSL_CTX_set0_security_ex_data.retTy
  ghost := BlockId × Nat × BlockId × Nat × BlockId × Nat × Frac
  pre := fun g args =>
    ⌜args = [.ptr g.1 (Int64.ofInt (g.2.1 : Int)), .ptr g.2.2.1 (Int64.ofInt (g.2.2.2.1 : Int))] ∧ g.2.1 + 376 < ptrDiffLimit ∧ g.2.2.2.1 < ptrDiffLimit ∧ g.2.2.2.2.2.1 + 160 < ptrDiffLimit⌝ ∗
    PointsTo tags g.1 (g.2.1 + 376) g.2.2.2.2.2.2 (.ptr (.structTy "cert_st")) (.ptr g.2.2.2.2.1 (Int64.ofInt (g.2.2.2.2.2.1 : Int))) ∗
    PointsToAny tags g.2.2.2.2.1 (g.2.2.2.2.2.1 + 160) (.ptr .void)
  post := fun g _ rv =>
    ⌜PCMRetCanon OpenSSL.Ssl.SslLib.sourceTU_fn_SSL_CTX_set0_security_ex_data.retTy rv⌝ ∗
    PointsTo tags g.1 (g.2.1 + 376) g.2.2.2.2.2.2 (.ptr (.structTy "cert_st")) (.ptr g.2.2.2.2.1 (Int64.ofInt (g.2.2.2.2.2.1 : Int))) ∗
    PointsToAny tags g.2.2.2.2.1 (g.2.2.2.2.2.1 + 160) (.ptr .void)

theorem SSL_CTX_set0_security_ex_data_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat}
    (hfl0 : fieldLayout? prog.tags (.structTy "ssl_ctx_st") "cert" = some (376, (.ptr (.structTy "cert_st"))))
    (hfl1 : fieldLayout? prog.tags (.structTy "cert_st") "sec_ex" = some (160, (.ptr .void))) :
    PCMBodyValid prog cfg ext n "SSL_CTX_set0_security_ex_data" OpenSSL.Ssl.SslLib.sourceTU_fn_SSL_CTX_set0_security_ex_data (SSL_CTX_set0_security_ex_data_inferred_spec prog.tags) := by
  pcm_enter
  rcases _g with ⟨b0, o0, b1, o1, b2, o2, q⟩
  have ⟨⟨heq, _hlim0, _hlim1, _hlim2⟩, _hSt⟩ := _hSt.elim_pure_sep_right
  dsimp only at heq _hSt _hlim0 _hlim1 _hlim2
  injection heq with _ha0 heq
  injection heq with _ha1 _
  subst _ha0
  subst _ha1
  pcm_run

end

section

open C99 Machine C99.Sem C99.Spec C99.Proof C99.Logic SepLogic SepLogic.PCM

/-- `SSL_CTX_set_allow_early_data_cb`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
The postcondition says that the result is canonical and hands the footprint back: a cell
that is only read as it was, any other cell without its value. -/
def SSL_CTX_set_allow_early_data_cb_inferred_spec (tags : TypeEnv) : PCMFnSpec where
  paramTys := OpenSSL.Ssl.SslLib.sourceTU_fn_SSL_CTX_set_allow_early_data_cb.params.map (·.ty)
  retTy := OpenSSL.Ssl.SslLib.sourceTU_fn_SSL_CTX_set_allow_early_data_cb.retTy
  ghost := BlockId × Nat × Val × BlockId × Nat
  pre := fun g args =>
    ⌜args = [.ptr g.1 (Int64.ofInt (g.2.1 : Int)), g.2.2.1, .ptr g.2.2.2.1 (Int64.ofInt (g.2.2.2.2 : Int))] ∧ g.2.1 + 1144 < ptrDiffLimit ∧ g.2.2.2.2 < ptrDiffLimit⌝ ∗
    PointsToAny tags g.1 (g.2.1 + 1136) (.typedef "SSL_allow_early_data_cb_fn" (.fnPtr (.int .i32) [(.ptr (.typedef "SSL" (.structTy "ssl_st"))), (.ptr .void)] false)) ∗
    PointsToAny tags g.1 (g.2.1 + 1144) (.ptr .void)
  post := fun g _ rv =>
    ⌜PCMRetCanon OpenSSL.Ssl.SslLib.sourceTU_fn_SSL_CTX_set_allow_early_data_cb.retTy rv⌝ ∗
    PointsToAny tags g.1 (g.2.1 + 1136) (.typedef "SSL_allow_early_data_cb_fn" (.fnPtr (.int .i32) [(.ptr (.typedef "SSL" (.structTy "ssl_st"))), (.ptr .void)] false)) ∗
    PointsToAny tags g.1 (g.2.1 + 1144) (.ptr .void)

theorem SSL_CTX_set_allow_early_data_cb_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat}
    (hfl0 : fieldLayout? prog.tags (.structTy "ssl_ctx_st") "allow_early_data_cb" = some (1136, (.typedef "SSL_allow_early_data_cb_fn" (.fnPtr (.int .i32) [(.ptr (.typedef "SSL" (.structTy "ssl_st"))), (.ptr .void)] false))))
    (hfl1 : fieldLayout? prog.tags (.structTy "ssl_ctx_st") "allow_early_data_cb_data" = some (1144, (.ptr .void))) :
    PCMBodyValid prog cfg ext n "SSL_CTX_set_allow_early_data_cb" OpenSSL.Ssl.SslLib.sourceTU_fn_SSL_CTX_set_allow_early_data_cb (SSL_CTX_set_allow_early_data_cb_inferred_spec prog.tags) := by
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

section

open C99 Machine C99.Sem C99.Spec C99.Proof C99.Logic SepLogic SepLogic.PCM

/-- `SSL_CTX_set_async_callback`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
The postcondition says that the result is canonical and hands the footprint back: a cell
that is only read as it was, any other cell without its value. -/
def SSL_CTX_set_async_callback_inferred_spec (tags : TypeEnv) : PCMFnSpec where
  paramTys := OpenSSL.Ssl.SslLib.sourceTU_fn_SSL_CTX_set_async_callback.params.map (·.ty)
  retTy := OpenSSL.Ssl.SslLib.sourceTU_fn_SSL_CTX_set_async_callback.retTy
  ghost := BlockId × Nat × Val
  pre := fun g args =>
    ⌜args = [.ptr g.1 (Int64.ofInt (g.2.1 : Int)), g.2.2] ∧ g.2.1 + 1160 < ptrDiffLimit⌝ ∗
    PointsToAny tags g.1 (g.2.1 + 1160) (.typedef "SSL_async_callback_fn" (.fnPtr (.int .i32) [(.ptr (.typedef "SSL" (.structTy "ssl_st"))), (.ptr .void)] false))
  post := fun g _ rv =>
    ⌜PCMRetCanon OpenSSL.Ssl.SslLib.sourceTU_fn_SSL_CTX_set_async_callback.retTy rv⌝ ∗
    PointsToAny tags g.1 (g.2.1 + 1160) (.typedef "SSL_async_callback_fn" (.fnPtr (.int .i32) [(.ptr (.typedef "SSL" (.structTy "ssl_st"))), (.ptr .void)] false))

theorem SSL_CTX_set_async_callback_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat}
    (hfl0 : fieldLayout? prog.tags (.structTy "ssl_ctx_st") "async_cb" = some (1160, (.typedef "SSL_async_callback_fn" (.fnPtr (.int .i32) [(.ptr (.typedef "SSL" (.structTy "ssl_st"))), (.ptr .void)] false)))) :
    PCMBodyValid prog cfg ext n "SSL_CTX_set_async_callback" OpenSSL.Ssl.SslLib.sourceTU_fn_SSL_CTX_set_async_callback (SSL_CTX_set_async_callback_inferred_spec prog.tags) := by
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

/-- `SSL_CTX_set_async_callback_arg`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
The postcondition says that the result is canonical and hands the footprint back: a cell
that is only read as it was, any other cell without its value. -/
def SSL_CTX_set_async_callback_arg_inferred_spec (tags : TypeEnv) : PCMFnSpec where
  paramTys := OpenSSL.Ssl.SslLib.sourceTU_fn_SSL_CTX_set_async_callback_arg.params.map (·.ty)
  retTy := OpenSSL.Ssl.SslLib.sourceTU_fn_SSL_CTX_set_async_callback_arg.retTy
  ghost := BlockId × Nat × BlockId × Nat
  pre := fun g args =>
    ⌜args = [.ptr g.1 (Int64.ofInt (g.2.1 : Int)), .ptr g.2.2.1 (Int64.ofInt (g.2.2.2 : Int))] ∧ g.2.1 + 1168 < ptrDiffLimit ∧ g.2.2.2 < ptrDiffLimit⌝ ∗
    PointsToAny tags g.1 (g.2.1 + 1168) (.ptr .void)
  post := fun g _ rv =>
    ⌜PCMRetCanon OpenSSL.Ssl.SslLib.sourceTU_fn_SSL_CTX_set_async_callback_arg.retTy rv⌝ ∗
    PointsToAny tags g.1 (g.2.1 + 1168) (.ptr .void)

theorem SSL_CTX_set_async_callback_arg_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat}
    (hfl0 : fieldLayout? prog.tags (.structTy "ssl_ctx_st") "async_cb_arg" = some (1168, (.ptr .void))) :
    PCMBodyValid prog cfg ext n "SSL_CTX_set_async_callback_arg" OpenSSL.Ssl.SslLib.sourceTU_fn_SSL_CTX_set_async_callback_arg (SSL_CTX_set_async_callback_arg_inferred_spec prog.tags) := by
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

/-- `SSL_CTX_set_cert_verify_callback`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
The postcondition says that the result is canonical and hands the footprint back: a cell
that is only read as it was, any other cell without its value. -/
def SSL_CTX_set_cert_verify_callback_inferred_spec (tags : TypeEnv) : PCMFnSpec where
  paramTys := OpenSSL.Ssl.SslLib.sourceTU_fn_SSL_CTX_set_cert_verify_callback.params.map (·.ty)
  retTy := OpenSSL.Ssl.SslLib.sourceTU_fn_SSL_CTX_set_cert_verify_callback.retTy
  ghost := BlockId × Nat × Val × BlockId × Nat
  pre := fun g args =>
    ⌜args = [.ptr g.1 (Int64.ofInt (g.2.1 : Int)), g.2.2.1, .ptr g.2.2.2.1 (Int64.ofInt (g.2.2.2.2 : Int))] ∧ g.2.1 + 216 < ptrDiffLimit ∧ g.2.2.2.2 < ptrDiffLimit⌝ ∗
    PointsToAny tags g.1 (g.2.1 + 208) (.fnPtr (.int .i32) [(.ptr (.typedef "X509_STORE_CTX" (.structTy "x509_store_ctx_st"))), (.ptr .void)] false) ∗
    PointsToAny tags g.1 (g.2.1 + 216) (.ptr .void)
  post := fun g _ rv =>
    ⌜PCMRetCanon OpenSSL.Ssl.SslLib.sourceTU_fn_SSL_CTX_set_cert_verify_callback.retTy rv⌝ ∗
    PointsToAny tags g.1 (g.2.1 + 208) (.fnPtr (.int .i32) [(.ptr (.typedef "X509_STORE_CTX" (.structTy "x509_store_ctx_st"))), (.ptr .void)] false) ∗
    PointsToAny tags g.1 (g.2.1 + 216) (.ptr .void)

theorem SSL_CTX_set_cert_verify_callback_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat}
    (hfl0 : fieldLayout? prog.tags (.structTy "ssl_ctx_st") "app_verify_callback" = some (208, (.fnPtr (.int .i32) [(.ptr (.typedef "X509_STORE_CTX" (.structTy "x509_store_ctx_st"))), (.ptr .void)] false)))
    (hfl1 : fieldLayout? prog.tags (.structTy "ssl_ctx_st") "app_verify_arg" = some (216, (.ptr .void))) :
    PCMBodyValid prog cfg ext n "SSL_CTX_set_cert_verify_callback" OpenSSL.Ssl.SslLib.sourceTU_fn_SSL_CTX_set_cert_verify_callback (SSL_CTX_set_cert_verify_callback_inferred_spec prog.tags) := by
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

section

open C99 Machine C99.Sem C99.Spec C99.Proof C99.Logic SepLogic SepLogic.PCM

/-- `SSL_CTX_set_client_hello_cb`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
The postcondition says that the result is canonical and hands the footprint back: a cell
that is only read as it was, any other cell without its value. -/
def SSL_CTX_set_client_hello_cb_inferred_spec (tags : TypeEnv) : PCMFnSpec where
  paramTys := OpenSSL.Ssl.SslLib.sourceTU_fn_SSL_CTX_set_client_hello_cb.params.map (·.ty)
  retTy := OpenSSL.Ssl.SslLib.sourceTU_fn_SSL_CTX_set_client_hello_cb.retTy
  ghost := BlockId × Nat × Val × BlockId × Nat
  pre := fun g args =>
    ⌜args = [.ptr g.1 (Int64.ofInt (g.2.1 : Int)), g.2.2.1, .ptr g.2.2.2.1 (Int64.ofInt (g.2.2.2.2 : Int))] ∧ g.2.1 + 560 < ptrDiffLimit ∧ g.2.2.2.2 < ptrDiffLimit⌝ ∗
    PointsToAny tags g.1 (g.2.1 + 552) (.typedef "SSL_client_hello_cb_fn" (.fnPtr (.int .i32) [(.ptr (.typedef "SSL" (.structTy "ssl_st"))), (.ptr (.int .i32)), (.ptr .void)] false)) ∗
    PointsToAny tags g.1 (g.2.1 + 560) (.ptr .void)
  post := fun g _ rv =>
    ⌜PCMRetCanon OpenSSL.Ssl.SslLib.sourceTU_fn_SSL_CTX_set_client_hello_cb.retTy rv⌝ ∗
    PointsToAny tags g.1 (g.2.1 + 552) (.typedef "SSL_client_hello_cb_fn" (.fnPtr (.int .i32) [(.ptr (.typedef "SSL" (.structTy "ssl_st"))), (.ptr (.int .i32)), (.ptr .void)] false)) ∗
    PointsToAny tags g.1 (g.2.1 + 560) (.ptr .void)

theorem SSL_CTX_set_client_hello_cb_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat}
    (hfl0 : fieldLayout? prog.tags (.structTy "ssl_ctx_st") "client_hello_cb" = some (552, (.typedef "SSL_client_hello_cb_fn" (.fnPtr (.int .i32) [(.ptr (.typedef "SSL" (.structTy "ssl_st"))), (.ptr (.int .i32)), (.ptr .void)] false))))
    (hfl1 : fieldLayout? prog.tags (.structTy "ssl_ctx_st") "client_hello_cb_arg" = some (560, (.ptr .void))) :
    PCMBodyValid prog cfg ext n "SSL_CTX_set_client_hello_cb" OpenSSL.Ssl.SslLib.sourceTU_fn_SSL_CTX_set_client_hello_cb (SSL_CTX_set_client_hello_cb_inferred_spec prog.tags) := by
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

section

open C99 Machine C99.Sem C99.Spec C99.Proof C99.Logic SepLogic SepLogic.PCM

/-- `SSL_CTX_set_default_passwd_cb`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
The postcondition says that the result is canonical and hands the footprint back: a cell
that is only read as it was, any other cell without its value. -/
def SSL_CTX_set_default_passwd_cb_inferred_spec (tags : TypeEnv) : PCMFnSpec where
  paramTys := OpenSSL.Ssl.SslLib.sourceTU_fn_SSL_CTX_set_default_passwd_cb.params.map (·.ty)
  retTy := OpenSSL.Ssl.SslLib.sourceTU_fn_SSL_CTX_set_default_passwd_cb.retTy
  ghost := BlockId × Nat × Val
  pre := fun g args =>
    ⌜args = [.ptr g.1 (Int64.ofInt (g.2.1 : Int)), g.2.2] ∧ g.2.1 + 224 < ptrDiffLimit⌝ ∗
    PointsToAny tags g.1 (g.2.1 + 224) (.typedef "pem_password_cb *" (.fnPtr (.int .i32) [(.ptr (.int .i8)), (.int .i32), (.int .i32), (.ptr .void)] false))
  post := fun g _ rv =>
    ⌜PCMRetCanon OpenSSL.Ssl.SslLib.sourceTU_fn_SSL_CTX_set_default_passwd_cb.retTy rv⌝ ∗
    PointsToAny tags g.1 (g.2.1 + 224) (.typedef "pem_password_cb *" (.fnPtr (.int .i32) [(.ptr (.int .i8)), (.int .i32), (.int .i32), (.ptr .void)] false))

theorem SSL_CTX_set_default_passwd_cb_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat}
    (hfl0 : fieldLayout? prog.tags (.structTy "ssl_ctx_st") "default_passwd_callback" = some (224, (.typedef "pem_password_cb *" (.fnPtr (.int .i32) [(.ptr (.int .i8)), (.int .i32), (.int .i32), (.ptr .void)] false)))) :
    PCMBodyValid prog cfg ext n "SSL_CTX_set_default_passwd_cb" OpenSSL.Ssl.SslLib.sourceTU_fn_SSL_CTX_set_default_passwd_cb (SSL_CTX_set_default_passwd_cb_inferred_spec prog.tags) := by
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

/-- `SSL_CTX_set_default_passwd_cb_userdata`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
The postcondition says that the result is canonical and hands the footprint back: a cell
that is only read as it was, any other cell without its value. -/
def SSL_CTX_set_default_passwd_cb_userdata_inferred_spec (tags : TypeEnv) : PCMFnSpec where
  paramTys := OpenSSL.Ssl.SslLib.sourceTU_fn_SSL_CTX_set_default_passwd_cb_userdata.params.map (·.ty)
  retTy := OpenSSL.Ssl.SslLib.sourceTU_fn_SSL_CTX_set_default_passwd_cb_userdata.retTy
  ghost := BlockId × Nat × BlockId × Nat
  pre := fun g args =>
    ⌜args = [.ptr g.1 (Int64.ofInt (g.2.1 : Int)), .ptr g.2.2.1 (Int64.ofInt (g.2.2.2 : Int))] ∧ g.2.1 + 232 < ptrDiffLimit ∧ g.2.2.2 < ptrDiffLimit⌝ ∗
    PointsToAny tags g.1 (g.2.1 + 232) (.ptr .void)
  post := fun g _ rv =>
    ⌜PCMRetCanon OpenSSL.Ssl.SslLib.sourceTU_fn_SSL_CTX_set_default_passwd_cb_userdata.retTy rv⌝ ∗
    PointsToAny tags g.1 (g.2.1 + 232) (.ptr .void)

theorem SSL_CTX_set_default_passwd_cb_userdata_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat}
    (hfl0 : fieldLayout? prog.tags (.structTy "ssl_ctx_st") "default_passwd_callback_userdata" = some (232, (.ptr .void))) :
    PCMBodyValid prog cfg ext n "SSL_CTX_set_default_passwd_cb_userdata" OpenSSL.Ssl.SslLib.sourceTU_fn_SSL_CTX_set_default_passwd_cb_userdata (SSL_CTX_set_default_passwd_cb_userdata_inferred_spec prog.tags) := by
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

/-- `SSL_CTX_set_keylog_callback`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
The postcondition says that the result is canonical and hands the footprint back: a cell
that is only read as it was, any other cell without its value. -/
def SSL_CTX_set_keylog_callback_inferred_spec (tags : TypeEnv) : PCMFnSpec where
  paramTys := OpenSSL.Ssl.SslLib.sourceTU_fn_SSL_CTX_set_keylog_callback.params.map (·.ty)
  retTy := OpenSSL.Ssl.SslLib.sourceTU_fn_SSL_CTX_set_keylog_callback.retTy
  ghost := BlockId × Nat × Val
  pre := fun g args =>
    ⌜args = [.ptr g.1 (Int64.ofInt (g.2.1 : Int)), g.2.2] ∧ g.2.1 + 1056 < ptrDiffLimit⌝ ∗
    PointsToAny tags g.1 (g.2.1 + 1056) (.typedef "SSL_CTX_keylog_cb_func" (.fnPtr .void [(.ptr (.const_ (.typedef "SSL" (.structTy "ssl_st")))), (.ptr (.const_ (.int .i8)))] false))
  post := fun g _ rv =>
    ⌜PCMRetCanon OpenSSL.Ssl.SslLib.sourceTU_fn_SSL_CTX_set_keylog_callback.retTy rv⌝ ∗
    PointsToAny tags g.1 (g.2.1 + 1056) (.typedef "SSL_CTX_keylog_cb_func" (.fnPtr .void [(.ptr (.const_ (.typedef "SSL" (.structTy "ssl_st")))), (.ptr (.const_ (.int .i8)))] false))

theorem SSL_CTX_set_keylog_callback_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat}
    (hfl0 : fieldLayout? prog.tags (.structTy "ssl_ctx_st") "keylog_callback" = some (1056, (.typedef "SSL_CTX_keylog_cb_func" (.fnPtr .void [(.ptr (.const_ (.typedef "SSL" (.structTy "ssl_st")))), (.ptr (.const_ (.int .i8)))] false)))) :
    PCMBodyValid prog cfg ext n "SSL_CTX_set_keylog_callback" OpenSSL.Ssl.SslLib.sourceTU_fn_SSL_CTX_set_keylog_callback (SSL_CTX_set_keylog_callback_inferred_spec prog.tags) := by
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

/-- `SSL_CTX_set_max_early_data`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
The postcondition says that the result is canonical and hands the footprint back: a cell
that is only read as it was, any other cell without its value. -/
def SSL_CTX_set_max_early_data_inferred_spec (tags : TypeEnv) : PCMFnSpec where
  paramTys := OpenSSL.Ssl.SslLib.sourceTU_fn_SSL_CTX_set_max_early_data.params.map (·.ty)
  retTy := OpenSSL.Ssl.SslLib.sourceTU_fn_SSL_CTX_set_max_early_data.retTy
  ghost := BlockId × Nat × BitVec 32
  pre := fun g args =>
    ⌜args = [.ptr g.1 (Int64.ofInt (g.2.1 : Int)), .int .u32 g.2.2] ∧ g.2.1 + 1064 < ptrDiffLimit⌝ ∗
    PointsToAny tags g.1 (g.2.1 + 1064) (.typedef "uint32_t" (.typedef "__uint32_t" (.int .u32)))
  post := fun g _ rv =>
    ⌜PCMRetCanon OpenSSL.Ssl.SslLib.sourceTU_fn_SSL_CTX_set_max_early_data.retTy rv⌝ ∗
    PointsToAny tags g.1 (g.2.1 + 1064) (.typedef "uint32_t" (.typedef "__uint32_t" (.int .u32)))

theorem SSL_CTX_set_max_early_data_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat}
    (hfl0 : fieldLayout? prog.tags (.structTy "ssl_ctx_st") "max_early_data" = some (1064, (.typedef "uint32_t" (.typedef "__uint32_t" (.int .u32))))) :
    PCMBodyValid prog cfg ext n "SSL_CTX_set_max_early_data" OpenSSL.Ssl.SslLib.sourceTU_fn_SSL_CTX_set_max_early_data (SSL_CTX_set_max_early_data_inferred_spec prog.tags) := by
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

/-- `SSL_CTX_set_new_pending_conn_cb`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
The postcondition says that the result is canonical and hands the footprint back: a cell
that is only read as it was, any other cell without its value. -/
def SSL_CTX_set_new_pending_conn_cb_inferred_spec (tags : TypeEnv) : PCMFnSpec where
  paramTys := OpenSSL.Ssl.SslLib.sourceTU_fn_SSL_CTX_set_new_pending_conn_cb.params.map (·.ty)
  retTy := OpenSSL.Ssl.SslLib.sourceTU_fn_SSL_CTX_set_new_pending_conn_cb.retTy
  ghost := BlockId × Nat × Val × BlockId × Nat
  pre := fun g args =>
    ⌜args = [.ptr g.1 (Int64.ofInt (g.2.1 : Int)), g.2.2.1, .ptr g.2.2.2.1 (Int64.ofInt (g.2.2.2.2 : Int))] ∧ g.2.1 + 576 < ptrDiffLimit ∧ g.2.2.2.2 < ptrDiffLimit⌝ ∗
    PointsToAny tags g.1 (g.2.1 + 568) (.typedef "SSL_new_pending_conn_cb_fn" (.fnPtr (.int .i32) [(.ptr (.typedef "SSL_CTX" (.structTy "ssl_ctx_st"))), (.ptr (.typedef "SSL" (.structTy "ssl_st"))), (.ptr .void)] false)) ∗
    PointsToAny tags g.1 (g.2.1 + 576) (.ptr .void)
  post := fun g _ rv =>
    ⌜PCMRetCanon OpenSSL.Ssl.SslLib.sourceTU_fn_SSL_CTX_set_new_pending_conn_cb.retTy rv⌝ ∗
    PointsToAny tags g.1 (g.2.1 + 568) (.typedef "SSL_new_pending_conn_cb_fn" (.fnPtr (.int .i32) [(.ptr (.typedef "SSL_CTX" (.structTy "ssl_ctx_st"))), (.ptr (.typedef "SSL" (.structTy "ssl_st"))), (.ptr .void)] false)) ∗
    PointsToAny tags g.1 (g.2.1 + 576) (.ptr .void)

theorem SSL_CTX_set_new_pending_conn_cb_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat}
    (hfl0 : fieldLayout? prog.tags (.structTy "ssl_ctx_st") "new_pending_conn_cb" = some (568, (.typedef "SSL_new_pending_conn_cb_fn" (.fnPtr (.int .i32) [(.ptr (.typedef "SSL_CTX" (.structTy "ssl_ctx_st"))), (.ptr (.typedef "SSL" (.structTy "ssl_st"))), (.ptr .void)] false))))
    (hfl1 : fieldLayout? prog.tags (.structTy "ssl_ctx_st") "new_pending_conn_arg" = some (576, (.ptr .void))) :
    PCMBodyValid prog cfg ext n "SSL_CTX_set_new_pending_conn_cb" OpenSSL.Ssl.SslLib.sourceTU_fn_SSL_CTX_set_new_pending_conn_cb (SSL_CTX_set_new_pending_conn_cb_inferred_spec prog.tags) := by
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

section

open C99 Machine C99.Sem C99.Spec C99.Proof C99.Logic SepLogic SepLogic.PCM

/-- `SSL_CTX_set_num_tickets`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
The postcondition says that the result is canonical and hands the footprint back: a cell
that is only read as it was, any other cell without its value. -/
def SSL_CTX_set_num_tickets_inferred_spec (tags : TypeEnv) : PCMFnSpec where
  paramTys := OpenSSL.Ssl.SslLib.sourceTU_fn_SSL_CTX_set_num_tickets.params.map (·.ty)
  retTy := OpenSSL.Ssl.SslLib.sourceTU_fn_SSL_CTX_set_num_tickets.retTy
  ghost := BlockId × Nat × BitVec 64
  pre := fun g args =>
    ⌜args = [.ptr g.1 (Int64.ofInt (g.2.1 : Int)), .int .u64 g.2.2] ∧ g.2.1 + 1128 < ptrDiffLimit⌝ ∗
    PointsToAny tags g.1 (g.2.1 + 1128) (.typedef "size_t" (.int .u64))
  post := fun g _ rv =>
    ⌜PCMRetCanon OpenSSL.Ssl.SslLib.sourceTU_fn_SSL_CTX_set_num_tickets.retTy rv⌝ ∗
    PointsToAny tags g.1 (g.2.1 + 1128) (.typedef "size_t" (.int .u64))

theorem SSL_CTX_set_num_tickets_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat}
    (hfl0 : fieldLayout? prog.tags (.structTy "ssl_ctx_st") "num_tickets" = some (1128, (.typedef "size_t" (.int .u64)))) :
    PCMBodyValid prog cfg ext n "SSL_CTX_set_num_tickets" OpenSSL.Ssl.SslLib.sourceTU_fn_SSL_CTX_set_num_tickets (SSL_CTX_set_num_tickets_inferred_spec prog.tags) := by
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

/-- `SSL_CTX_set_options`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
The postcondition says that the result is canonical and hands the footprint back: a cell
that is only read as it was, any other cell without its value. -/
def SSL_CTX_set_options_inferred_spec (tags : TypeEnv) : PCMFnSpec where
  paramTys := OpenSSL.Ssl.SslLib.sourceTU_fn_SSL_CTX_set_options.params.map (·.ty)
  retTy := OpenSSL.Ssl.SslLib.sourceTU_fn_SSL_CTX_set_options.retTy
  ghost := BlockId × Nat × BitVec 64 × BitVec 64
  pre := fun g args =>
    ⌜args = [.ptr g.1 (Int64.ofInt (g.2.1 : Int)), .int .u64 g.2.2.1] ∧ g.2.1 + 344 < ptrDiffLimit⌝ ∗
    PointsToRW tags g.1 (g.2.1 + 344) (.typedef "uint64_t" (.typedef "__uint64_t" (.int .u64))) (.int .u64 g.2.2.2)
  post := fun g _ rv =>
    ⌜PCMRetCanon OpenSSL.Ssl.SslLib.sourceTU_fn_SSL_CTX_set_options.retTy rv⌝ ∗
    PointsToAny tags g.1 (g.2.1 + 344) (.typedef "uint64_t" (.typedef "__uint64_t" (.int .u64)))

theorem SSL_CTX_set_options_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat}
    (hfl0 : fieldLayout? prog.tags (.structTy "ssl_ctx_st") "options" = some (344, (.typedef "uint64_t" (.typedef "__uint64_t" (.int .u64))))) :
    PCMBodyValid prog cfg ext n "SSL_CTX_set_options" OpenSSL.Ssl.SslLib.sourceTU_fn_SSL_CTX_set_options (SSL_CTX_set_options_inferred_spec prog.tags) := by
  pcm_enter
  rcases _g with ⟨b0, o0, _x1, v0⟩
  have ⟨⟨heq, _hlim0⟩, _hSt⟩ := _hSt.elim_pure_sep_right
  dsimp only at heq _hSt _hlim0
  injection heq with _ha0 heq
  injection heq with _ha1 _
  subst _ha0
  pcm_run

end

section

open C99 Machine C99.Sem C99.Spec C99.Proof C99.Logic SepLogic SepLogic.PCM

/-- `SSL_CTX_set_post_handshake_auth`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
The postcondition says that the result is canonical and hands the footprint back: a cell
that is only read as it was, any other cell without its value. -/
def SSL_CTX_set_post_handshake_auth_inferred_spec (tags : TypeEnv) : PCMFnSpec where
  paramTys := OpenSSL.Ssl.SslLib.sourceTU_fn_SSL_CTX_set_post_handshake_auth.params.map (·.ty)
  retTy := OpenSSL.Ssl.SslLib.sourceTU_fn_SSL_CTX_set_post_handshake_auth.retTy
  ghost := BlockId × Nat × BitVec 32
  pre := fun g args =>
    ⌜args = [.ptr g.1 (Int64.ofInt (g.2.1 : Int)), .int .i32 g.2.2] ∧ g.2.1 + 1152 < ptrDiffLimit⌝ ∗
    PointsToAny tags g.1 (g.2.1 + 1152) (.int .i32)
  post := fun g _ rv =>
    ⌜PCMRetCanon OpenSSL.Ssl.SslLib.sourceTU_fn_SSL_CTX_set_post_handshake_auth.retTy rv⌝ ∗
    PointsToAny tags g.1 (g.2.1 + 1152) (.int .i32)

theorem SSL_CTX_set_post_handshake_auth_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat}
    (hfl0 : fieldLayout? prog.tags (.structTy "ssl_ctx_st") "pha_enabled" = some (1152, (.int .i32))) :
    PCMBodyValid prog cfg ext n "SSL_CTX_set_post_handshake_auth" OpenSSL.Ssl.SslLib.sourceTU_fn_SSL_CTX_set_post_handshake_auth (SSL_CTX_set_post_handshake_auth_inferred_spec prog.tags) := by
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

/-- `SSL_CTX_set_psk_client_callback`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
The postcondition says that the result is canonical and hands the footprint back: a cell
that is only read as it was, any other cell without its value. -/
def SSL_CTX_set_psk_client_callback_inferred_spec (tags : TypeEnv) : PCMFnSpec where
  paramTys := OpenSSL.Ssl.SslLib.sourceTU_fn_SSL_CTX_set_psk_client_callback.params.map (·.ty)
  retTy := OpenSSL.Ssl.SslLib.sourceTU_fn_SSL_CTX_set_psk_client_callback.retTy
  ghost := BlockId × Nat × Val
  pre := fun g args =>
    ⌜args = [.ptr g.1 (Int64.ofInt (g.2.1 : Int)), g.2.2] ∧ g.2.1 + 840 < ptrDiffLimit⌝ ∗
    PointsToAny tags g.1 (g.2.1 + 840) (.typedef "SSL_psk_client_cb_func" (.fnPtr (.int .u32) [(.ptr (.typedef "SSL" (.structTy "ssl_st"))), (.ptr (.const_ (.int .i8))), (.ptr (.int .i8)), (.int .u32), (.ptr (.int .u8)), (.int .u32)] false))
  post := fun g _ rv =>
    ⌜PCMRetCanon OpenSSL.Ssl.SslLib.sourceTU_fn_SSL_CTX_set_psk_client_callback.retTy rv⌝ ∗
    PointsToAny tags g.1 (g.2.1 + 840) (.typedef "SSL_psk_client_cb_func" (.fnPtr (.int .u32) [(.ptr (.typedef "SSL" (.structTy "ssl_st"))), (.ptr (.const_ (.int .i8))), (.ptr (.int .i8)), (.int .u32), (.ptr (.int .u8)), (.int .u32)] false))

theorem SSL_CTX_set_psk_client_callback_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat}
    (hfl0 : fieldLayout? prog.tags (.structTy "ssl_ctx_st") "psk_client_callback" = some (840, (.typedef "SSL_psk_client_cb_func" (.fnPtr (.int .u32) [(.ptr (.typedef "SSL" (.structTy "ssl_st"))), (.ptr (.const_ (.int .i8))), (.ptr (.int .i8)), (.int .u32), (.ptr (.int .u8)), (.int .u32)] false)))) :
    PCMBodyValid prog cfg ext n "SSL_CTX_set_psk_client_callback" OpenSSL.Ssl.SslLib.sourceTU_fn_SSL_CTX_set_psk_client_callback (SSL_CTX_set_psk_client_callback_inferred_spec prog.tags) := by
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

/-- `SSL_CTX_set_psk_find_session_callback`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
The postcondition says that the result is canonical and hands the footprint back: a cell
that is only read as it was, any other cell without its value. -/
def SSL_CTX_set_psk_find_session_callback_inferred_spec (tags : TypeEnv) : PCMFnSpec where
  paramTys := OpenSSL.Ssl.SslLib.sourceTU_fn_SSL_CTX_set_psk_find_session_callback.params.map (·.ty)
  retTy := OpenSSL.Ssl.SslLib.sourceTU_fn_SSL_CTX_set_psk_find_session_callback.retTy
  ghost := BlockId × Nat × Val
  pre := fun g args =>
    ⌜args = [.ptr g.1 (Int64.ofInt (g.2.1 : Int)), g.2.2] ∧ g.2.1 + 856 < ptrDiffLimit⌝ ∗
    PointsToAny tags g.1 (g.2.1 + 856) (.typedef "SSL_psk_find_session_cb_func" (.fnPtr (.int .i32) [(.ptr (.typedef "SSL" (.structTy "ssl_st"))), (.ptr (.const_ (.int .u8))), (.typedef "size_t" (.int .u64)), (.ptr (.ptr (.typedef "SSL_SESSION" (.structTy "ssl_session_st"))))] false))
  post := fun g _ rv =>
    ⌜PCMRetCanon OpenSSL.Ssl.SslLib.sourceTU_fn_SSL_CTX_set_psk_find_session_callback.retTy rv⌝ ∗
    PointsToAny tags g.1 (g.2.1 + 856) (.typedef "SSL_psk_find_session_cb_func" (.fnPtr (.int .i32) [(.ptr (.typedef "SSL" (.structTy "ssl_st"))), (.ptr (.const_ (.int .u8))), (.typedef "size_t" (.int .u64)), (.ptr (.ptr (.typedef "SSL_SESSION" (.structTy "ssl_session_st"))))] false))

theorem SSL_CTX_set_psk_find_session_callback_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat}
    (hfl0 : fieldLayout? prog.tags (.structTy "ssl_ctx_st") "psk_find_session_cb" = some (856, (.typedef "SSL_psk_find_session_cb_func" (.fnPtr (.int .i32) [(.ptr (.typedef "SSL" (.structTy "ssl_st"))), (.ptr (.const_ (.int .u8))), (.typedef "size_t" (.int .u64)), (.ptr (.ptr (.typedef "SSL_SESSION" (.structTy "ssl_session_st"))))] false)))) :
    PCMBodyValid prog cfg ext n "SSL_CTX_set_psk_find_session_callback" OpenSSL.Ssl.SslLib.sourceTU_fn_SSL_CTX_set_psk_find_session_callback (SSL_CTX_set_psk_find_session_callback_inferred_spec prog.tags) := by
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

/-- `SSL_CTX_set_psk_server_callback`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
The postcondition says that the result is canonical and hands the footprint back: a cell
that is only read as it was, any other cell without its value. -/
def SSL_CTX_set_psk_server_callback_inferred_spec (tags : TypeEnv) : PCMFnSpec where
  paramTys := OpenSSL.Ssl.SslLib.sourceTU_fn_SSL_CTX_set_psk_server_callback.params.map (·.ty)
  retTy := OpenSSL.Ssl.SslLib.sourceTU_fn_SSL_CTX_set_psk_server_callback.retTy
  ghost := BlockId × Nat × Val
  pre := fun g args =>
    ⌜args = [.ptr g.1 (Int64.ofInt (g.2.1 : Int)), g.2.2] ∧ g.2.1 + 848 < ptrDiffLimit⌝ ∗
    PointsToAny tags g.1 (g.2.1 + 848) (.typedef "SSL_psk_server_cb_func" (.fnPtr (.int .u32) [(.ptr (.typedef "SSL" (.structTy "ssl_st"))), (.ptr (.const_ (.int .i8))), (.ptr (.int .u8)), (.int .u32)] false))
  post := fun g _ rv =>
    ⌜PCMRetCanon OpenSSL.Ssl.SslLib.sourceTU_fn_SSL_CTX_set_psk_server_callback.retTy rv⌝ ∗
    PointsToAny tags g.1 (g.2.1 + 848) (.typedef "SSL_psk_server_cb_func" (.fnPtr (.int .u32) [(.ptr (.typedef "SSL" (.structTy "ssl_st"))), (.ptr (.const_ (.int .i8))), (.ptr (.int .u8)), (.int .u32)] false))

theorem SSL_CTX_set_psk_server_callback_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat}
    (hfl0 : fieldLayout? prog.tags (.structTy "ssl_ctx_st") "psk_server_callback" = some (848, (.typedef "SSL_psk_server_cb_func" (.fnPtr (.int .u32) [(.ptr (.typedef "SSL" (.structTy "ssl_st"))), (.ptr (.const_ (.int .i8))), (.ptr (.int .u8)), (.int .u32)] false)))) :
    PCMBodyValid prog cfg ext n "SSL_CTX_set_psk_server_callback" OpenSSL.Ssl.SslLib.sourceTU_fn_SSL_CTX_set_psk_server_callback (SSL_CTX_set_psk_server_callback_inferred_spec prog.tags) := by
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

/-- `SSL_CTX_set_psk_use_session_callback`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
The postcondition says that the result is canonical and hands the footprint back: a cell
that is only read as it was, any other cell without its value. -/
def SSL_CTX_set_psk_use_session_callback_inferred_spec (tags : TypeEnv) : PCMFnSpec where
  paramTys := OpenSSL.Ssl.SslLib.sourceTU_fn_SSL_CTX_set_psk_use_session_callback.params.map (·.ty)
  retTy := OpenSSL.Ssl.SslLib.sourceTU_fn_SSL_CTX_set_psk_use_session_callback.retTy
  ghost := BlockId × Nat × Val
  pre := fun g args =>
    ⌜args = [.ptr g.1 (Int64.ofInt (g.2.1 : Int)), g.2.2] ∧ g.2.1 + 864 < ptrDiffLimit⌝ ∗
    PointsToAny tags g.1 (g.2.1 + 864) (.typedef "SSL_psk_use_session_cb_func" (.fnPtr (.int .i32) [(.ptr (.typedef "SSL" (.structTy "ssl_st"))), (.ptr (.const_ (.typedef "EVP_MD" (.structTy "evp_md_st")))), (.ptr (.ptr (.const_ (.int .u8)))), (.ptr (.typedef "size_t" (.int .u64))), (.ptr (.ptr (.typedef "SSL_SESSION" (.structTy "ssl_session_st"))))] false))
  post := fun g _ rv =>
    ⌜PCMRetCanon OpenSSL.Ssl.SslLib.sourceTU_fn_SSL_CTX_set_psk_use_session_callback.retTy rv⌝ ∗
    PointsToAny tags g.1 (g.2.1 + 864) (.typedef "SSL_psk_use_session_cb_func" (.fnPtr (.int .i32) [(.ptr (.typedef "SSL" (.structTy "ssl_st"))), (.ptr (.const_ (.typedef "EVP_MD" (.structTy "evp_md_st")))), (.ptr (.ptr (.const_ (.int .u8)))), (.ptr (.typedef "size_t" (.int .u64))), (.ptr (.ptr (.typedef "SSL_SESSION" (.structTy "ssl_session_st"))))] false))

theorem SSL_CTX_set_psk_use_session_callback_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat}
    (hfl0 : fieldLayout? prog.tags (.structTy "ssl_ctx_st") "psk_use_session_cb" = some (864, (.typedef "SSL_psk_use_session_cb_func" (.fnPtr (.int .i32) [(.ptr (.typedef "SSL" (.structTy "ssl_st"))), (.ptr (.const_ (.typedef "EVP_MD" (.structTy "evp_md_st")))), (.ptr (.ptr (.const_ (.int .u8)))), (.ptr (.typedef "size_t" (.int .u64))), (.ptr (.ptr (.typedef "SSL_SESSION" (.structTy "ssl_session_st"))))] false)))) :
    PCMBodyValid prog cfg ext n "SSL_CTX_set_psk_use_session_callback" OpenSSL.Ssl.SslLib.sourceTU_fn_SSL_CTX_set_psk_use_session_callback (SSL_CTX_set_psk_use_session_callback_inferred_spec prog.tags) := by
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

/-- `SSL_CTX_set_quiet_shutdown`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
The postcondition says that the result is canonical and hands the footprint back: a cell
that is only read as it was, any other cell without its value. -/
def SSL_CTX_set_quiet_shutdown_inferred_spec (tags : TypeEnv) : PCMFnSpec where
  paramTys := OpenSSL.Ssl.SslLib.sourceTU_fn_SSL_CTX_set_quiet_shutdown.params.map (·.ty)
  retTy := OpenSSL.Ssl.SslLib.sourceTU_fn_SSL_CTX_set_quiet_shutdown.retTy
  ghost := BlockId × Nat × BitVec 32
  pre := fun g args =>
    ⌜args = [.ptr g.1 (Int64.ofInt (g.2.1 : Int)), .int .i32 g.2.2] ∧ g.2.1 + 488 < ptrDiffLimit⌝ ∗
    PointsToAny tags g.1 (g.2.1 + 488) (.int .i32)
  post := fun g _ rv =>
    ⌜PCMRetCanon OpenSSL.Ssl.SslLib.sourceTU_fn_SSL_CTX_set_quiet_shutdown.retTy rv⌝ ∗
    PointsToAny tags g.1 (g.2.1 + 488) (.int .i32)

theorem SSL_CTX_set_quiet_shutdown_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat}
    (hfl0 : fieldLayout? prog.tags (.structTy "ssl_ctx_st") "quiet_shutdown" = some (488, (.int .i32))) :
    PCMBodyValid prog cfg ext n "SSL_CTX_set_quiet_shutdown" OpenSSL.Ssl.SslLib.sourceTU_fn_SSL_CTX_set_quiet_shutdown (SSL_CTX_set_quiet_shutdown_inferred_spec prog.tags) := by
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

/-- `SSL_CTX_set_record_padding_callback`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
The postcondition says that the result is canonical and hands the footprint back: a cell
that is only read as it was, any other cell without its value. -/
def SSL_CTX_set_record_padding_callback_inferred_spec (tags : TypeEnv) : PCMFnSpec where
  paramTys := OpenSSL.Ssl.SslLib.sourceTU_fn_SSL_CTX_set_record_padding_callback.params.map (·.ty)
  retTy := OpenSSL.Ssl.SslLib.sourceTU_fn_SSL_CTX_set_record_padding_callback.retTy
  ghost := BlockId × Nat × Val
  pre := fun g args =>
    ⌜args = [.ptr g.1 (Int64.ofInt (g.2.1 : Int)), g.2.2] ∧ g.2.1 + 1072 < ptrDiffLimit⌝ ∗
    PointsToAny tags g.1 (g.2.1 + 1072) (.fnPtr (.typedef "size_t" (.int .u64)) [(.ptr (.typedef "SSL" (.structTy "ssl_st"))), (.int .i32), (.typedef "size_t" (.int .u64)), (.ptr .void)] false)
  post := fun g _ rv =>
    ⌜PCMRetCanon OpenSSL.Ssl.SslLib.sourceTU_fn_SSL_CTX_set_record_padding_callback.retTy rv⌝ ∗
    PointsToAny tags g.1 (g.2.1 + 1072) (.fnPtr (.typedef "size_t" (.int .u64)) [(.ptr (.typedef "SSL" (.structTy "ssl_st"))), (.int .i32), (.typedef "size_t" (.int .u64)), (.ptr .void)] false)

theorem SSL_CTX_set_record_padding_callback_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat}
    (hfl0 : fieldLayout? prog.tags (.structTy "ssl_ctx_st") "record_padding_cb" = some (1072, (.fnPtr (.typedef "size_t" (.int .u64)) [(.ptr (.typedef "SSL" (.structTy "ssl_st"))), (.int .i32), (.typedef "size_t" (.int .u64)), (.ptr .void)] false))) :
    PCMBodyValid prog cfg ext n "SSL_CTX_set_record_padding_callback" OpenSSL.Ssl.SslLib.sourceTU_fn_SSL_CTX_set_record_padding_callback (SSL_CTX_set_record_padding_callback_inferred_spec prog.tags) := by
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

/-- `SSL_CTX_set_record_padding_callback_arg`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
The postcondition says that the result is canonical and hands the footprint back: a cell
that is only read as it was, any other cell without its value. -/
def SSL_CTX_set_record_padding_callback_arg_inferred_spec (tags : TypeEnv) : PCMFnSpec where
  paramTys := OpenSSL.Ssl.SslLib.sourceTU_fn_SSL_CTX_set_record_padding_callback_arg.params.map (·.ty)
  retTy := OpenSSL.Ssl.SslLib.sourceTU_fn_SSL_CTX_set_record_padding_callback_arg.retTy
  ghost := BlockId × Nat × BlockId × Nat
  pre := fun g args =>
    ⌜args = [.ptr g.1 (Int64.ofInt (g.2.1 : Int)), .ptr g.2.2.1 (Int64.ofInt (g.2.2.2 : Int))] ∧ g.2.1 + 1080 < ptrDiffLimit ∧ g.2.2.2 < ptrDiffLimit⌝ ∗
    PointsToAny tags g.1 (g.2.1 + 1080) (.ptr .void)
  post := fun g _ rv =>
    ⌜PCMRetCanon OpenSSL.Ssl.SslLib.sourceTU_fn_SSL_CTX_set_record_padding_callback_arg.retTy rv⌝ ∗
    PointsToAny tags g.1 (g.2.1 + 1080) (.ptr .void)

theorem SSL_CTX_set_record_padding_callback_arg_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat}
    (hfl0 : fieldLayout? prog.tags (.structTy "ssl_ctx_st") "record_padding_arg" = some (1080, (.ptr .void))) :
    PCMBodyValid prog cfg ext n "SSL_CTX_set_record_padding_callback_arg" OpenSSL.Ssl.SslLib.sourceTU_fn_SSL_CTX_set_record_padding_callback_arg (SSL_CTX_set_record_padding_callback_arg_inferred_spec prog.tags) := by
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

/-- `SSL_CTX_set_recv_max_early_data`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
The postcondition says that the result is canonical and hands the footprint back: a cell
that is only read as it was, any other cell without its value. -/
def SSL_CTX_set_recv_max_early_data_inferred_spec (tags : TypeEnv) : PCMFnSpec where
  paramTys := OpenSSL.Ssl.SslLib.sourceTU_fn_SSL_CTX_set_recv_max_early_data.params.map (·.ty)
  retTy := OpenSSL.Ssl.SslLib.sourceTU_fn_SSL_CTX_set_recv_max_early_data.retTy
  ghost := BlockId × Nat × BitVec 32
  pre := fun g args =>
    ⌜args = [.ptr g.1 (Int64.ofInt (g.2.1 : Int)), .int .u32 g.2.2] ∧ g.2.1 + 1068 < ptrDiffLimit⌝ ∗
    PointsToAny tags g.1 (g.2.1 + 1068) (.typedef "uint32_t" (.typedef "__uint32_t" (.int .u32)))
  post := fun g _ rv =>
    ⌜PCMRetCanon OpenSSL.Ssl.SslLib.sourceTU_fn_SSL_CTX_set_recv_max_early_data.retTy rv⌝ ∗
    PointsToAny tags g.1 (g.2.1 + 1068) (.typedef "uint32_t" (.typedef "__uint32_t" (.int .u32)))

theorem SSL_CTX_set_recv_max_early_data_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat}
    (hfl0 : fieldLayout? prog.tags (.structTy "ssl_ctx_st") "recv_max_early_data" = some (1068, (.typedef "uint32_t" (.typedef "__uint32_t" (.int .u32))))) :
    PCMBodyValid prog cfg ext n "SSL_CTX_set_recv_max_early_data" OpenSSL.Ssl.SslLib.sourceTU_fn_SSL_CTX_set_recv_max_early_data (SSL_CTX_set_recv_max_early_data_inferred_spec prog.tags) := by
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

/-- `SSL_CTX_set_security_callback`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
The postcondition says that the result is canonical and hands the footprint back: a cell
that is only read as it was, any other cell without its value. -/
def SSL_CTX_set_security_callback_inferred_spec (tags : TypeEnv) : PCMFnSpec where
  paramTys := OpenSSL.Ssl.SslLib.sourceTU_fn_SSL_CTX_set_security_callback.params.map (·.ty)
  retTy := OpenSSL.Ssl.SslLib.sourceTU_fn_SSL_CTX_set_security_callback.retTy
  ghost := BlockId × Nat × Val × BlockId × Nat × Frac
  pre := fun g args =>
    ⌜args = [.ptr g.1 (Int64.ofInt (g.2.1 : Int)), g.2.2.1] ∧ g.2.1 + 376 < ptrDiffLimit ∧ g.2.2.2.2.1 + 144 < ptrDiffLimit⌝ ∗
    PointsTo tags g.1 (g.2.1 + 376) g.2.2.2.2.2 (.ptr (.structTy "cert_st")) (.ptr g.2.2.2.1 (Int64.ofInt (g.2.2.2.2.1 : Int))) ∗
    PointsToAny tags g.2.2.2.1 (g.2.2.2.2.1 + 144) (.fnPtr (.int .i32) [(.ptr (.const_ (.typedef "SSL" (.structTy "ssl_st")))), (.ptr (.const_ (.typedef "SSL_CTX" (.structTy "ssl_ctx_st")))), (.int .i32), (.int .i32), (.int .i32), (.ptr .void), (.ptr .void)] false)
  post := fun g _ rv =>
    ⌜PCMRetCanon OpenSSL.Ssl.SslLib.sourceTU_fn_SSL_CTX_set_security_callback.retTy rv⌝ ∗
    PointsTo tags g.1 (g.2.1 + 376) g.2.2.2.2.2 (.ptr (.structTy "cert_st")) (.ptr g.2.2.2.1 (Int64.ofInt (g.2.2.2.2.1 : Int))) ∗
    PointsToAny tags g.2.2.2.1 (g.2.2.2.2.1 + 144) (.fnPtr (.int .i32) [(.ptr (.const_ (.typedef "SSL" (.structTy "ssl_st")))), (.ptr (.const_ (.typedef "SSL_CTX" (.structTy "ssl_ctx_st")))), (.int .i32), (.int .i32), (.int .i32), (.ptr .void), (.ptr .void)] false)

theorem SSL_CTX_set_security_callback_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat}
    (hfl0 : fieldLayout? prog.tags (.structTy "ssl_ctx_st") "cert" = some (376, (.ptr (.structTy "cert_st"))))
    (hfl1 : fieldLayout? prog.tags (.structTy "cert_st") "sec_cb" = some (144, (.fnPtr (.int .i32) [(.ptr (.const_ (.typedef "SSL" (.structTy "ssl_st")))), (.ptr (.const_ (.typedef "SSL_CTX" (.structTy "ssl_ctx_st")))), (.int .i32), (.int .i32), (.int .i32), (.ptr .void), (.ptr .void)] false))) :
    PCMBodyValid prog cfg ext n "SSL_CTX_set_security_callback" OpenSSL.Ssl.SslLib.sourceTU_fn_SSL_CTX_set_security_callback (SSL_CTX_set_security_callback_inferred_spec prog.tags) := by
  pcm_enter
  rcases _g with ⟨b0, o0, _x1, b2, o2, q⟩
  have ⟨⟨heq, _hlim0, _hlim1⟩, _hSt⟩ := _hSt.elim_pure_sep_right
  dsimp only at heq _hSt _hlim0 _hlim1
  injection heq with _ha0 heq
  injection heq with _ha1 _
  subst _ha0
  pcm_run

end

section

open C99 Machine C99.Sem C99.Spec C99.Proof C99.Logic SepLogic SepLogic.PCM

/-- `SSL_CTX_set_security_level`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
The postcondition says that the result is canonical and hands the footprint back: a cell
that is only read as it was, any other cell without its value. -/
def SSL_CTX_set_security_level_inferred_spec (tags : TypeEnv) : PCMFnSpec where
  paramTys := OpenSSL.Ssl.SslLib.sourceTU_fn_SSL_CTX_set_security_level.params.map (·.ty)
  retTy := OpenSSL.Ssl.SslLib.sourceTU_fn_SSL_CTX_set_security_level.retTy
  ghost := BlockId × Nat × BitVec 32 × BlockId × Nat × Frac
  pre := fun g args =>
    ⌜args = [.ptr g.1 (Int64.ofInt (g.2.1 : Int)), .int .i32 g.2.2.1] ∧ g.2.1 + 376 < ptrDiffLimit ∧ g.2.2.2.2.1 + 152 < ptrDiffLimit⌝ ∗
    PointsTo tags g.1 (g.2.1 + 376) g.2.2.2.2.2 (.ptr (.structTy "cert_st")) (.ptr g.2.2.2.1 (Int64.ofInt (g.2.2.2.2.1 : Int))) ∗
    PointsToAny tags g.2.2.2.1 (g.2.2.2.2.1 + 152) (.int .i32)
  post := fun g _ rv =>
    ⌜PCMRetCanon OpenSSL.Ssl.SslLib.sourceTU_fn_SSL_CTX_set_security_level.retTy rv⌝ ∗
    PointsTo tags g.1 (g.2.1 + 376) g.2.2.2.2.2 (.ptr (.structTy "cert_st")) (.ptr g.2.2.2.1 (Int64.ofInt (g.2.2.2.2.1 : Int))) ∗
    PointsToAny tags g.2.2.2.1 (g.2.2.2.2.1 + 152) (.int .i32)

theorem SSL_CTX_set_security_level_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat}
    (hfl0 : fieldLayout? prog.tags (.structTy "ssl_ctx_st") "cert" = some (376, (.ptr (.structTy "cert_st"))))
    (hfl1 : fieldLayout? prog.tags (.structTy "cert_st") "sec_level" = some (152, (.int .i32))) :
    PCMBodyValid prog cfg ext n "SSL_CTX_set_security_level" OpenSSL.Ssl.SslLib.sourceTU_fn_SSL_CTX_set_security_level (SSL_CTX_set_security_level_inferred_spec prog.tags) := by
  pcm_enter
  rcases _g with ⟨b0, o0, _x1, b2, o2, q⟩
  have ⟨⟨heq, _hlim0, _hlim1⟩, _hSt⟩ := _hSt.elim_pure_sep_right
  dsimp only at heq _hSt _hlim0 _hlim1
  injection heq with _ha0 heq
  injection heq with _ha1 _
  subst _ha0
  pcm_run

end

section

open C99 Machine C99.Sem C99.Spec C99.Proof C99.Logic SepLogic SepLogic.PCM

/-- `SSL_CTX_set_session_ticket_cb`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
The postcondition says that the result is canonical and hands the footprint back: a cell
that is only read as it was, any other cell without its value. -/
def SSL_CTX_set_session_ticket_cb_inferred_spec (tags : TypeEnv) : PCMFnSpec where
  paramTys := OpenSSL.Ssl.SslLib.sourceTU_fn_SSL_CTX_set_session_ticket_cb.params.map (·.ty)
  retTy := OpenSSL.Ssl.SslLib.sourceTU_fn_SSL_CTX_set_session_ticket_cb.retTy
  ghost := BlockId × Nat × Val × Val × BlockId × Nat
  pre := fun g args =>
    ⌜args = [.ptr g.1 (Int64.ofInt (g.2.1 : Int)), g.2.2.1, g.2.2.2.1, .ptr g.2.2.2.2.1 (Int64.ofInt (g.2.2.2.2.2 : Int))] ∧ g.2.1 + 1120 < ptrDiffLimit ∧ g.2.2.2.2.2 < ptrDiffLimit⌝ ∗
    PointsToAny tags g.1 (g.2.1 + 1104) (.typedef "SSL_CTX_generate_session_ticket_fn" (.fnPtr (.int .i32) [(.ptr (.typedef "SSL" (.structTy "ssl_st"))), (.ptr .void)] false)) ∗
    PointsToAny tags g.1 (g.2.1 + 1112) (.typedef "SSL_CTX_decrypt_session_ticket_fn" (.fnPtr (.typedef "SSL_TICKET_RETURN" (.int .i32)) [(.ptr (.typedef "SSL" (.structTy "ssl_st"))), (.ptr (.typedef "SSL_SESSION" (.structTy "ssl_session_st"))), (.ptr (.const_ (.int .u8))), (.typedef "size_t" (.int .u64)), (.typedef "SSL_TICKET_STATUS" (.int .i32)), (.ptr .void)] false)) ∗
    PointsToAny tags g.1 (g.2.1 + 1120) (.ptr .void)
  post := fun g _ rv =>
    ⌜PCMRetCanon OpenSSL.Ssl.SslLib.sourceTU_fn_SSL_CTX_set_session_ticket_cb.retTy rv⌝ ∗
    PointsToAny tags g.1 (g.2.1 + 1104) (.typedef "SSL_CTX_generate_session_ticket_fn" (.fnPtr (.int .i32) [(.ptr (.typedef "SSL" (.structTy "ssl_st"))), (.ptr .void)] false)) ∗
    PointsToAny tags g.1 (g.2.1 + 1112) (.typedef "SSL_CTX_decrypt_session_ticket_fn" (.fnPtr (.typedef "SSL_TICKET_RETURN" (.int .i32)) [(.ptr (.typedef "SSL" (.structTy "ssl_st"))), (.ptr (.typedef "SSL_SESSION" (.structTy "ssl_session_st"))), (.ptr (.const_ (.int .u8))), (.typedef "size_t" (.int .u64)), (.typedef "SSL_TICKET_STATUS" (.int .i32)), (.ptr .void)] false)) ∗
    PointsToAny tags g.1 (g.2.1 + 1120) (.ptr .void)

theorem SSL_CTX_set_session_ticket_cb_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat}
    (hfl0 : fieldLayout? prog.tags (.structTy "ssl_ctx_st") "generate_ticket_cb" = some (1104, (.typedef "SSL_CTX_generate_session_ticket_fn" (.fnPtr (.int .i32) [(.ptr (.typedef "SSL" (.structTy "ssl_st"))), (.ptr .void)] false))))
    (hfl1 : fieldLayout? prog.tags (.structTy "ssl_ctx_st") "decrypt_ticket_cb" = some (1112, (.typedef "SSL_CTX_decrypt_session_ticket_fn" (.fnPtr (.typedef "SSL_TICKET_RETURN" (.int .i32)) [(.ptr (.typedef "SSL" (.structTy "ssl_st"))), (.ptr (.typedef "SSL_SESSION" (.structTy "ssl_session_st"))), (.ptr (.const_ (.int .u8))), (.typedef "size_t" (.int .u64)), (.typedef "SSL_TICKET_STATUS" (.int .i32)), (.ptr .void)] false))))
    (hfl2 : fieldLayout? prog.tags (.structTy "ssl_ctx_st") "ticket_cb_data" = some (1120, (.ptr .void))) :
    PCMBodyValid prog cfg ext n "SSL_CTX_set_session_ticket_cb" OpenSSL.Ssl.SslLib.sourceTU_fn_SSL_CTX_set_session_ticket_cb (SSL_CTX_set_session_ticket_cb_inferred_spec prog.tags) := by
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

/-- `SSL_CTX_set_verify`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
The postcondition says that the result is canonical and hands the footprint back: a cell
that is only read as it was, any other cell without its value. -/
def SSL_CTX_set_verify_inferred_spec (tags : TypeEnv) : PCMFnSpec where
  paramTys := OpenSSL.Ssl.SslLib.sourceTU_fn_SSL_CTX_set_verify.params.map (·.ty)
  retTy := OpenSSL.Ssl.SslLib.sourceTU_fn_SSL_CTX_set_verify.retTy
  ghost := BlockId × Nat × BitVec 32 × Val
  pre := fun g args =>
    ⌜args = [.ptr g.1 (Int64.ofInt (g.2.1 : Int)), .int .i32 g.2.2.1, g.2.2.2] ∧ g.2.1 + 464 < ptrDiffLimit⌝ ∗
    PointsToAny tags g.1 (g.2.1 + 416) (.typedef "uint32_t" (.typedef "__uint32_t" (.int .u32))) ∗
    PointsToAny tags g.1 (g.2.1 + 464) (.fnPtr (.int .i32) [(.int .i32), (.ptr (.typedef "X509_STORE_CTX" (.structTy "x509_store_ctx_st")))] false)
  post := fun g _ rv =>
    ⌜PCMRetCanon OpenSSL.Ssl.SslLib.sourceTU_fn_SSL_CTX_set_verify.retTy rv⌝ ∗
    PointsToAny tags g.1 (g.2.1 + 416) (.typedef "uint32_t" (.typedef "__uint32_t" (.int .u32))) ∗
    PointsToAny tags g.1 (g.2.1 + 464) (.fnPtr (.int .i32) [(.int .i32), (.ptr (.typedef "X509_STORE_CTX" (.structTy "x509_store_ctx_st")))] false)

theorem SSL_CTX_set_verify_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat}
    (hfl0 : fieldLayout? prog.tags (.structTy "ssl_ctx_st") "verify_mode" = some (416, (.typedef "uint32_t" (.typedef "__uint32_t" (.int .u32)))))
    (hfl1 : fieldLayout? prog.tags (.structTy "ssl_ctx_st") "default_verify_callback" = some (464, (.fnPtr (.int .i32) [(.int .i32), (.ptr (.typedef "X509_STORE_CTX" (.structTy "x509_store_ctx_st")))] false))) :
    PCMBodyValid prog cfg ext n "SSL_CTX_set_verify" OpenSSL.Ssl.SslLib.sourceTU_fn_SSL_CTX_set_verify (SSL_CTX_set_verify_inferred_spec prog.tags) := by
  pcm_enter
  rcases _g with ⟨b0, o0, _x1, _x2⟩
  have ⟨⟨heq, _hlim0⟩, _hSt⟩ := _hSt.elim_pure_sep_right
  dsimp only at heq _hSt _hlim0
  injection heq with _ha0 heq
  injection heq with _ha1 heq
  injection heq with _ha2 _
  subst _ha0
  pcm_run

end

section

open C99 Machine C99.Sem C99.Spec C99.Proof C99.Logic SepLogic SepLogic.PCM

/-- `SSL_client_hello_isv2`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
The postcondition is weak: it says only that the result is canonical and does not hand the
footprint back. -/
def SSL_client_hello_isv2_inferred_spec (_tags : TypeEnv) : PCMFnSpec where
  paramTys := OpenSSL.Ssl.SslLib.sourceTU_fn_SSL_client_hello_isv2.params.map (·.ty)
  retTy := OpenSSL.Ssl.SslLib.sourceTU_fn_SSL_client_hello_isv2.retTy
  ghost := BlockId × Nat
  pre := fun g args =>
    ⌜args = [.ptr g.1 (Int64.ofInt (g.2 : Int))] ∧ g.2 < ptrDiffLimit⌝ ∗
    pemp
  post := fun _ _ rv => ⌜PCMRetCanon OpenSSL.Ssl.SslLib.sourceTU_fn_SSL_client_hello_isv2.retTy rv⌝

theorem SSL_client_hello_isv2_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat} :
    PCMBodyValid prog cfg ext n "SSL_client_hello_isv2" OpenSSL.Ssl.SslLib.sourceTU_fn_SSL_client_hello_isv2 (SSL_client_hello_isv2_inferred_spec prog.tags) := by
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

/-- `SSL_get_SSL_CTX`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
The postcondition says that the result is canonical and hands the footprint back: a cell
that is only read as it was, any other cell without its value. -/
def SSL_get_SSL_CTX_inferred_spec (tags : TypeEnv) : PCMFnSpec where
  paramTys := OpenSSL.Ssl.SslLib.sourceTU_fn_SSL_get_SSL_CTX.params.map (·.ty)
  retTy := OpenSSL.Ssl.SslLib.sourceTU_fn_SSL_get_SSL_CTX.retTy
  ghost := BlockId × Nat × Frac × Val
  pre := fun g args =>
    ⌜args = [.ptr g.1 (Int64.ofInt (g.2.1 : Int))] ∧ g.2.1 + 8 < ptrDiffLimit⌝ ∗
    PointsTo tags g.1 (g.2.1 + 8) g.2.2.1 (.ptr (.typedef "SSL_CTX" (.structTy "ssl_ctx_st"))) g.2.2.2
  post := fun g _ rv =>
    ⌜PCMRetCanon OpenSSL.Ssl.SslLib.sourceTU_fn_SSL_get_SSL_CTX.retTy rv⌝ ∗
    PointsTo tags g.1 (g.2.1 + 8) g.2.2.1 (.ptr (.typedef "SSL_CTX" (.structTy "ssl_ctx_st"))) g.2.2.2

theorem SSL_get_SSL_CTX_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat}
    (hfl0 : fieldLayout? prog.tags (.structTy "ssl_st") "ctx" = some (8, (.ptr (.typedef "SSL_CTX" (.structTy "ssl_ctx_st"))))) :
    PCMBodyValid prog cfg ext n "SSL_get_SSL_CTX" OpenSSL.Ssl.SslLib.sourceTU_fn_SSL_get_SSL_CTX (SSL_get_SSL_CTX_inferred_spec prog.tags) := by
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

/-- `SSL_get_early_data_status`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
The postcondition says that the result is canonical and hands the footprint back: a cell
that is only read as it was, any other cell without its value. -/
def SSL_get_early_data_status_inferred_spec (tags : TypeEnv) : PCMFnSpec where
  paramTys := OpenSSL.Ssl.SslLib.sourceTU_fn_SSL_get_early_data_status.params.map (·.ty)
  retTy := OpenSSL.Ssl.SslLib.sourceTU_fn_SSL_get_early_data_status.retTy
  ghost := BlockId × Nat × Frac × BitVec 32 × BitVec 32
  pre := fun g args =>
    ⌜args = [.ptr g.1 (Int64.ofInt (g.2.1 : Int))] ∧ g.2.1 + 2908 < ptrDiffLimit⌝ ∗
    PointsTo tags g.1 (g.2.1 + 0) g.2.2.1 (.int .i32) (.int .i32 g.2.2.2.1) ∗
    PointsTo tags g.1 (g.2.1 + 2908) g.2.2.1 (.int .i32) (.int .i32 g.2.2.2.2)
  post := fun g _ rv =>
    ⌜PCMRetCanon OpenSSL.Ssl.SslLib.sourceTU_fn_SSL_get_early_data_status.retTy rv⌝ ∗
    PointsTo tags g.1 (g.2.1 + 0) g.2.2.1 (.int .i32) (.int .i32 g.2.2.2.1) ∗
    PointsTo tags g.1 (g.2.1 + 2908) g.2.2.1 (.int .i32) (.int .i32 g.2.2.2.2)

theorem SSL_get_early_data_status_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat}
    (hfl0 : fieldLayout? prog.tags (.structTy "ssl_st") "type" = some (0, (.int .i32)))
    (hfl1 : fieldLayout? prog.tags (.structTy "ssl_connection_st") "ext" = some (2624, (.anonStruct [("extflags", (.array (.typedef "uint8_t" (.typedef "__uint8_t" (.int .u8))) (some 32))), ("debug_cb", (.fnPtr .void [(.ptr (.typedef "SSL" (.structTy "ssl_st"))), (.int .i32), (.int .i32), (.ptr (.const_ (.int .u8))), (.int .i32), (.ptr .void)] false)), ("debug_arg", (.ptr .void)), ("hostname", (.ptr (.int .i8))), ("status_type", (.int .i32)), ("scts", (.ptr (.int .u8))), ("scts_len", (.typedef "uint16_t" (.typedef "__uint16_t" (.int .u16)))), ("ocsp", (.anonStruct [("ids", (.ptr (.structTy "stack_st_OCSP_RESPID"))), ("exts", (.ptr (.typedef "X509_EXTENSIONS" (.structTy "stack_st_X509_EXTENSION")))), ("resp", (.ptr (.int .u8))), ("resp_len", (.typedef "size_t" (.int .u64))), ("resp_ex", (.ptr (.structTy "stack_st_OCSP_RESPONSE")))])), ("extra_tickets_expected", (.int .i32)), ("peer_ecpointformats_len", (.typedef "size_t" (.int .u64))), ("peer_ecpointformats", (.ptr (.int .u8))), ("supportedgroups_len", (.typedef "size_t" (.int .u64))), ("supportedgroups", (.ptr (.typedef "uint16_t" (.typedef "__uint16_t" (.int .u16))))), ("peer_supportedgroups_len", (.typedef "size_t" (.int .u64))), ("peer_supportedgroups", (.ptr (.typedef "uint16_t" (.typedef "__uint16_t" (.int .u16))))), ("keyshares_len", (.typedef "size_t" (.int .u64))), ("keyshares", (.ptr (.typedef "uint16_t" (.typedef "__uint16_t" (.int .u16))))), ("tuples_len", (.typedef "size_t" (.int .u64))), ("tuples", (.ptr (.typedef "size_t" (.int .u64)))), ("session_ticket", (.ptr (.typedef "TLS_SESSION_TICKET_EXT" (.structTy "tls_session_ticket_ext_st")))), ("session_ticket_cb", (.typedef "tls_session_ticket_ext_cb_fn" (.fnPtr (.int .i32) [(.ptr (.typedef "SSL" (.structTy "ssl_st"))), (.ptr (.const_ (.int .u8))), (.int .i32), (.ptr .void)] false))), ("session_ticket_cb_arg", (.ptr .void)), ("session_secret_cb", (.typedef "tls_session_secret_cb_fn" (.fnPtr (.int .i32) [(.ptr (.typedef "SSL" (.structTy "ssl_st"))), (.ptr .void), (.ptr (.int .i32)), (.ptr (.structTy "stack_st_SSL_CIPHER")), (.ptr (.ptr (.const_ (.typedef "SSL_CIPHER" (.structTy "ssl_cipher_st"))))), (.ptr .void)] false))), ("session_secret_cb_arg", (.ptr .void)), ("alpn", (.ptr (.int .u8))), ("alpn_len", (.typedef "size_t" (.int .u64))), ("npn", (.ptr (.int .u8))), ("npn_len", (.typedef "size_t" (.int .u64))), ("psk_kex_mode", (.int .i32)), ("early_data", (.int .i32)), ("tls13_cookie", (.ptr (.int .u8))), ("tls13_cookie_len", (.typedef "size_t" (.int .u64))), ("max_fragment_len_mode", (.typedef "uint8_t" (.typedef "__uint8_t" (.int .u8)))), ("tick_identity", (.int .i32)), ("tick_age_ms", (.typedef "uint32_t" (.typedef "__uint32_t" (.int .u32)))), ("early_data_session", (.ptr (.typedef "SSL_SESSION" (.structTy "ssl_session_st")))), ("compress_certificate_from_peer", (.array (.int .i32) (some 4))), ("client_cert_type", (.typedef "uint8_t" (.typedef "__uint8_t" (.int .u8)))), ("client_cert_type_ctos", (.typedef "uint8_t" (.typedef "__uint8_t" (.int .u8)))), ("server_cert_type", (.typedef "uint8_t" (.typedef "__uint8_t" (.int .u8)))), ("server_cert_type_ctos", (.typedef "uint8_t" (.typedef "__uint8_t" (.int .u8)))), ("ech", (.typedef "OSSL_ECH_CONN" (.structTy "ossl_ech_conn_st"))), ("grease_seed", (.array (.typedef "uint8_t" (.typedef "__uint8_t" (.int .u8))) (some 6))), ("grease_seeded", .bool), ("status_expected", .bool), ("ticket_expected", .bool), ("use_etm", .bool), ("early_data_ok", .bool), ("early_data_suppressed", .bool), ("tick_age_checked", .bool), ("tick_age_ok", .bool), ("psk_resumption_offered", .bool), ("early_secret_derived", .bool), ("early_exporter_ready", .bool), ("cookieok", .bool), ("compress_certificate_sent", .bool)])))
    (hfl2 : fieldLayout? prog.tags (.anonStruct [("extflags", (.array (.typedef "uint8_t" (.typedef "__uint8_t" (.int .u8))) (some 32))), ("debug_cb", (.fnPtr .void [(.ptr (.typedef "SSL" (.structTy "ssl_st"))), (.int .i32), (.int .i32), (.ptr (.const_ (.int .u8))), (.int .i32), (.ptr .void)] false)), ("debug_arg", (.ptr .void)), ("hostname", (.ptr (.int .i8))), ("status_type", (.int .i32)), ("scts", (.ptr (.int .u8))), ("scts_len", (.typedef "uint16_t" (.typedef "__uint16_t" (.int .u16)))), ("ocsp", (.anonStruct [("ids", (.ptr (.structTy "stack_st_OCSP_RESPID"))), ("exts", (.ptr (.typedef "X509_EXTENSIONS" (.structTy "stack_st_X509_EXTENSION")))), ("resp", (.ptr (.int .u8))), ("resp_len", (.typedef "size_t" (.int .u64))), ("resp_ex", (.ptr (.structTy "stack_st_OCSP_RESPONSE")))])), ("extra_tickets_expected", (.int .i32)), ("peer_ecpointformats_len", (.typedef "size_t" (.int .u64))), ("peer_ecpointformats", (.ptr (.int .u8))), ("supportedgroups_len", (.typedef "size_t" (.int .u64))), ("supportedgroups", (.ptr (.typedef "uint16_t" (.typedef "__uint16_t" (.int .u16))))), ("peer_supportedgroups_len", (.typedef "size_t" (.int .u64))), ("peer_supportedgroups", (.ptr (.typedef "uint16_t" (.typedef "__uint16_t" (.int .u16))))), ("keyshares_len", (.typedef "size_t" (.int .u64))), ("keyshares", (.ptr (.typedef "uint16_t" (.typedef "__uint16_t" (.int .u16))))), ("tuples_len", (.typedef "size_t" (.int .u64))), ("tuples", (.ptr (.typedef "size_t" (.int .u64)))), ("session_ticket", (.ptr (.typedef "TLS_SESSION_TICKET_EXT" (.structTy "tls_session_ticket_ext_st")))), ("session_ticket_cb", (.typedef "tls_session_ticket_ext_cb_fn" (.fnPtr (.int .i32) [(.ptr (.typedef "SSL" (.structTy "ssl_st"))), (.ptr (.const_ (.int .u8))), (.int .i32), (.ptr .void)] false))), ("session_ticket_cb_arg", (.ptr .void)), ("session_secret_cb", (.typedef "tls_session_secret_cb_fn" (.fnPtr (.int .i32) [(.ptr (.typedef "SSL" (.structTy "ssl_st"))), (.ptr .void), (.ptr (.int .i32)), (.ptr (.structTy "stack_st_SSL_CIPHER")), (.ptr (.ptr (.const_ (.typedef "SSL_CIPHER" (.structTy "ssl_cipher_st"))))), (.ptr .void)] false))), ("session_secret_cb_arg", (.ptr .void)), ("alpn", (.ptr (.int .u8))), ("alpn_len", (.typedef "size_t" (.int .u64))), ("npn", (.ptr (.int .u8))), ("npn_len", (.typedef "size_t" (.int .u64))), ("psk_kex_mode", (.int .i32)), ("early_data", (.int .i32)), ("tls13_cookie", (.ptr (.int .u8))), ("tls13_cookie_len", (.typedef "size_t" (.int .u64))), ("max_fragment_len_mode", (.typedef "uint8_t" (.typedef "__uint8_t" (.int .u8)))), ("tick_identity", (.int .i32)), ("tick_age_ms", (.typedef "uint32_t" (.typedef "__uint32_t" (.int .u32)))), ("early_data_session", (.ptr (.typedef "SSL_SESSION" (.structTy "ssl_session_st")))), ("compress_certificate_from_peer", (.array (.int .i32) (some 4))), ("client_cert_type", (.typedef "uint8_t" (.typedef "__uint8_t" (.int .u8)))), ("client_cert_type_ctos", (.typedef "uint8_t" (.typedef "__uint8_t" (.int .u8)))), ("server_cert_type", (.typedef "uint8_t" (.typedef "__uint8_t" (.int .u8)))), ("server_cert_type_ctos", (.typedef "uint8_t" (.typedef "__uint8_t" (.int .u8)))), ("ech", (.typedef "OSSL_ECH_CONN" (.structTy "ossl_ech_conn_st"))), ("grease_seed", (.array (.typedef "uint8_t" (.typedef "__uint8_t" (.int .u8))) (some 6))), ("grease_seeded", .bool), ("status_expected", .bool), ("ticket_expected", .bool), ("use_etm", .bool), ("early_data_ok", .bool), ("early_data_suppressed", .bool), ("tick_age_checked", .bool), ("tick_age_ok", .bool), ("psk_resumption_offered", .bool), ("early_secret_derived", .bool), ("early_exporter_ready", .bool), ("cookieok", .bool), ("compress_certificate_sent", .bool)]) "early_data" = some (284, (.int .i32))) :
    PCMBodyValid prog cfg ext n "SSL_get_early_data_status" OpenSSL.Ssl.SslLib.sourceTU_fn_SSL_get_early_data_status (SSL_get_early_data_status_inferred_spec prog.tags) := by
  pcm_enter
  rcases _g with ⟨b0, o0, q, v0, v1⟩
  have ⟨⟨heq, _hlim0⟩, _hSt⟩ := _hSt.elim_pure_sep_right
  dsimp only at heq _hSt _hlim0
  injection heq with _ha0 _
  subst _ha0
  pcm_run

end

section

open C99 Machine C99.Sem C99.Spec C99.Proof C99.Logic SepLogic SepLogic.PCM

/-- `SSL_get_quiet_shutdown`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
The postcondition says that the result is canonical and hands the footprint back: a cell
that is only read as it was, any other cell without its value. -/
def SSL_get_quiet_shutdown_inferred_spec (tags : TypeEnv) : PCMFnSpec where
  paramTys := OpenSSL.Ssl.SslLib.sourceTU_fn_SSL_get_quiet_shutdown.params.map (·.ty)
  retTy := OpenSSL.Ssl.SslLib.sourceTU_fn_SSL_get_quiet_shutdown.retTy
  ghost := BlockId × Nat × Frac × BitVec 32 × BitVec 32
  pre := fun g args =>
    ⌜args = [.ptr g.1 (Int64.ofInt (g.2.1 : Int))] ∧ g.2.1 + 128 < ptrDiffLimit⌝ ∗
    PointsTo tags g.1 (g.2.1 + 0) g.2.2.1 (.int .i32) (.int .i32 g.2.2.2.1) ∗
    PointsTo tags g.1 (g.2.1 + 128) g.2.2.1 (.int .i32) (.int .i32 g.2.2.2.2)
  post := fun g _ rv =>
    ⌜PCMRetCanon OpenSSL.Ssl.SslLib.sourceTU_fn_SSL_get_quiet_shutdown.retTy rv⌝ ∗
    PointsTo tags g.1 (g.2.1 + 0) g.2.2.1 (.int .i32) (.int .i32 g.2.2.2.1) ∗
    PointsTo tags g.1 (g.2.1 + 128) g.2.2.1 (.int .i32) (.int .i32 g.2.2.2.2)

theorem SSL_get_quiet_shutdown_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat}
    (hfl0 : fieldLayout? prog.tags (.structTy "ssl_st") "type" = some (0, (.int .i32)))
    (hfl1 : fieldLayout? prog.tags (.structTy "ssl_connection_st") "quiet_shutdown" = some (128, (.int .i32))) :
    PCMBodyValid prog cfg ext n "SSL_get_quiet_shutdown" OpenSSL.Ssl.SslLib.sourceTU_fn_SSL_get_quiet_shutdown (SSL_get_quiet_shutdown_inferred_spec prog.tags) := by
  pcm_enter
  rcases _g with ⟨b0, o0, q, v0, v1⟩
  have ⟨⟨heq, _hlim0⟩, _hSt⟩ := _hSt.elim_pure_sep_right
  dsimp only at heq _hSt _hlim0
  injection heq with _ha0 _
  subst _ha0
  pcm_run

end

section

open C99 Machine C99.Sem C99.Spec C99.Proof C99.Logic SepLogic SepLogic.PCM

/-- `SSL_get_read_ahead`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
The postcondition says that the result is canonical and hands the footprint back: a cell
that is only read as it was, any other cell without its value. -/
def SSL_get_read_ahead_inferred_spec (tags : TypeEnv) : PCMFnSpec where
  paramTys := OpenSSL.Ssl.SslLib.sourceTU_fn_SSL_get_read_ahead.params.map (·.ty)
  retTy := OpenSSL.Ssl.SslLib.sourceTU_fn_SSL_get_read_ahead.retTy
  ghost := BlockId × Nat × Frac × BitVec 32 × BitVec 32
  pre := fun g args =>
    ⌜args = [.ptr g.1 (Int64.ofInt (g.2.1 : Int))] ∧ g.2.1 + 3760 < ptrDiffLimit⌝ ∗
    PointsTo tags g.1 (g.2.1 + 0) g.2.2.1 (.int .i32) (.int .i32 g.2.2.2.1) ∗
    PointsTo tags g.1 (g.2.1 + 3760) g.2.2.1 (.int .i32) (.int .i32 g.2.2.2.2)
  post := fun g _ rv =>
    ⌜PCMRetCanon OpenSSL.Ssl.SslLib.sourceTU_fn_SSL_get_read_ahead.retTy rv⌝ ∗
    PointsTo tags g.1 (g.2.1 + 0) g.2.2.1 (.int .i32) (.int .i32 g.2.2.2.1) ∗
    PointsTo tags g.1 (g.2.1 + 3760) g.2.2.1 (.int .i32) (.int .i32 g.2.2.2.2)

theorem SSL_get_read_ahead_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat}
    (hfl0 : fieldLayout? prog.tags (.structTy "ssl_st") "type" = some (0, (.int .i32)))
    (hfl1 : fieldLayout? prog.tags (.structTy "ssl_connection_st") "rlayer" = some (3688, (.typedef "RECORD_LAYER" (.structTy "record_layer_st"))))
    (hfl2 : fieldLayout? prog.tags (.structTy "record_layer_st") "read_ahead" = some (72, (.int .i32))) :
    PCMBodyValid prog cfg ext n "SSL_get_read_ahead" OpenSSL.Ssl.SslLib.sourceTU_fn_SSL_get_read_ahead (SSL_get_read_ahead_inferred_spec prog.tags) := by
  pcm_enter
  rcases _g with ⟨b0, o0, q, v0, v1⟩
  have ⟨⟨heq, _hlim0⟩, _hSt⟩ := _hSt.elim_pure_sep_right
  dsimp only at heq _hSt _hlim0
  injection heq with _ha0 _
  subst _ha0
  pcm_run

end

section

open C99 Machine C99.Sem C99.Spec C99.Proof C99.Logic SepLogic SepLogic.PCM

/-- `SSL_get_ssl_method`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
The postcondition says that the result is canonical and hands the footprint back: a cell
that is only read as it was, any other cell without its value. -/
def SSL_get_ssl_method_inferred_spec (tags : TypeEnv) : PCMFnSpec where
  paramTys := OpenSSL.Ssl.SslLib.sourceTU_fn_SSL_get_ssl_method.params.map (·.ty)
  retTy := OpenSSL.Ssl.SslLib.sourceTU_fn_SSL_get_ssl_method.retTy
  ghost := BlockId × Nat × Frac × Val
  pre := fun g args =>
    ⌜args = [.ptr g.1 (Int64.ofInt (g.2.1 : Int))] ∧ g.2.1 + 24 < ptrDiffLimit⌝ ∗
    PointsTo tags g.1 (g.2.1 + 24) g.2.2.1 (.ptr (.const_ (.typedef "SSL_METHOD" (.structTy "ssl_method_st")))) g.2.2.2
  post := fun g _ rv =>
    ⌜PCMRetCanon OpenSSL.Ssl.SslLib.sourceTU_fn_SSL_get_ssl_method.retTy rv⌝ ∗
    PointsTo tags g.1 (g.2.1 + 24) g.2.2.1 (.ptr (.const_ (.typedef "SSL_METHOD" (.structTy "ssl_method_st")))) g.2.2.2

theorem SSL_get_ssl_method_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat}
    (hfl0 : fieldLayout? prog.tags (.structTy "ssl_st") "method" = some (24, (.ptr (.const_ (.typedef "SSL_METHOD" (.structTy "ssl_method_st")))))) :
    PCMBodyValid prog cfg ext n "SSL_get_ssl_method" OpenSSL.Ssl.SslLib.sourceTU_fn_SSL_get_ssl_method (SSL_get_ssl_method_inferred_spec prog.tags) := by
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

/-- `SSL_is_quic`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
The postcondition says that the result is canonical and hands the footprint back: a cell
that is only read as it was, any other cell without its value. -/
def SSL_is_quic_inferred_spec (tags : TypeEnv) : PCMFnSpec where
  paramTys := OpenSSL.Ssl.SslLib.sourceTU_fn_SSL_is_quic.params.map (·.ty)
  retTy := OpenSSL.Ssl.SslLib.sourceTU_fn_SSL_is_quic.retTy
  ghost := BlockId × Nat × Frac × BitVec 32
  pre := fun g args =>
    ⌜args = [.ptr g.1 (Int64.ofInt (g.2.1 : Int))] ∧ g.2.1 < ptrDiffLimit⌝ ∗
    PointsTo tags g.1 (g.2.1 + 0) g.2.2.1 (.int .i32) (.int .i32 g.2.2.2)
  post := fun g _ rv =>
    ⌜PCMRetCanon OpenSSL.Ssl.SslLib.sourceTU_fn_SSL_is_quic.retTy rv⌝ ∗
    PointsTo tags g.1 (g.2.1 + 0) g.2.2.1 (.int .i32) (.int .i32 g.2.2.2)

theorem SSL_is_quic_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat}
    (hfl0 : fieldLayout? prog.tags (.structTy "ssl_st") "type" = some (0, (.int .i32))) :
    PCMBodyValid prog cfg ext n "SSL_is_quic" OpenSSL.Ssl.SslLib.sourceTU_fn_SSL_is_quic (SSL_is_quic_inferred_spec prog.tags) := by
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

/-- `SSL_renegotiate_pending`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
The postcondition says that the result is canonical and hands the footprint back: a cell
that is only read as it was, any other cell without its value. -/
def SSL_renegotiate_pending_inferred_spec (tags : TypeEnv) : PCMFnSpec where
  paramTys := OpenSSL.Ssl.SslLib.sourceTU_fn_SSL_renegotiate_pending.params.map (·.ty)
  retTy := OpenSSL.Ssl.SslLib.sourceTU_fn_SSL_renegotiate_pending.retTy
  ghost := BlockId × Nat × Frac × BitVec 32 × BitVec 32
  pre := fun g args =>
    ⌜args = [.ptr g.1 (Int64.ofInt (g.2.1 : Int))] ∧ g.2.1 + 3504 < ptrDiffLimit⌝ ∗
    PointsTo tags g.1 (g.2.1 + 0) g.2.2.1 (.int .i32) (.int .i32 g.2.2.2.1) ∗
    PointsTo tags g.1 (g.2.1 + 3504) g.2.2.1 (.int .i32) (.int .i32 g.2.2.2.2)
  post := fun g _ rv =>
    ⌜PCMRetCanon OpenSSL.Ssl.SslLib.sourceTU_fn_SSL_renegotiate_pending.retTy rv⌝ ∗
    PointsTo tags g.1 (g.2.1 + 0) g.2.2.1 (.int .i32) (.int .i32 g.2.2.2.1) ∗
    PointsTo tags g.1 (g.2.1 + 3504) g.2.2.1 (.int .i32) (.int .i32 g.2.2.2.2)

theorem SSL_renegotiate_pending_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat}
    (hfl0 : fieldLayout? prog.tags (.structTy "ssl_st") "type" = some (0, (.int .i32)))
    (hfl1 : fieldLayout? prog.tags (.structTy "ssl_connection_st") "renegotiate" = some (3504, (.int .i32))) :
    PCMBodyValid prog cfg ext n "SSL_renegotiate_pending" OpenSSL.Ssl.SslLib.sourceTU_fn_SSL_renegotiate_pending (SSL_renegotiate_pending_inferred_spec prog.tags) := by
  pcm_enter
  rcases _g with ⟨b0, o0, q, v0, v1⟩
  have ⟨⟨heq, _hlim0⟩, _hSt⟩ := _hSt.elim_pure_sep_right
  dsimp only at heq _hSt _hlim0
  injection heq with _ha0 _
  subst _ha0
  pcm_run

end

section

open C99 Machine C99.Sem C99.Spec C99.Proof C99.Logic SepLogic SepLogic.PCM

/-- `SSL_set_allow_early_data_cb`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
The postcondition says that the result is canonical and hands the footprint back: a cell
that is only read as it was, any other cell without its value. -/
def SSL_set_allow_early_data_cb_inferred_spec (tags : TypeEnv) : PCMFnSpec where
  paramTys := OpenSSL.Ssl.SslLib.sourceTU_fn_SSL_set_allow_early_data_cb.params.map (·.ty)
  retTy := OpenSSL.Ssl.SslLib.sourceTU_fn_SSL_set_allow_early_data_cb.retTy
  ghost := BlockId × Nat × Val × BlockId × Nat × Frac × BitVec 32
  pre := fun g args =>
    ⌜args = [.ptr g.1 (Int64.ofInt (g.2.1 : Int)), g.2.2.1, .ptr g.2.2.2.1 (Int64.ofInt (g.2.2.2.2.1 : Int))] ∧ g.2.1 + 6024 < ptrDiffLimit ∧ g.2.2.2.2.1 < ptrDiffLimit⌝ ∗
    PointsTo tags g.1 (g.2.1 + 0) g.2.2.2.2.2.1 (.int .i32) (.int .i32 g.2.2.2.2.2.2) ∗
    PointsToAny tags g.1 (g.2.1 + 6016) (.typedef "SSL_allow_early_data_cb_fn" (.fnPtr (.int .i32) [(.ptr (.typedef "SSL" (.structTy "ssl_st"))), (.ptr .void)] false)) ∗
    PointsToAny tags g.1 (g.2.1 + 6024) (.ptr .void)
  post := fun g _ rv =>
    ⌜PCMRetCanon OpenSSL.Ssl.SslLib.sourceTU_fn_SSL_set_allow_early_data_cb.retTy rv⌝ ∗
    PointsTo tags g.1 (g.2.1 + 0) g.2.2.2.2.2.1 (.int .i32) (.int .i32 g.2.2.2.2.2.2) ∗
    PointsToAny tags g.1 (g.2.1 + 6016) (.typedef "SSL_allow_early_data_cb_fn" (.fnPtr (.int .i32) [(.ptr (.typedef "SSL" (.structTy "ssl_st"))), (.ptr .void)] false)) ∗
    PointsToAny tags g.1 (g.2.1 + 6024) (.ptr .void)

theorem SSL_set_allow_early_data_cb_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat}
    (hfl0 : fieldLayout? prog.tags (.structTy "ssl_st") "type" = some (0, (.int .i32)))
    (hfl1 : fieldLayout? prog.tags (.structTy "ssl_connection_st") "allow_early_data_cb" = some (6016, (.typedef "SSL_allow_early_data_cb_fn" (.fnPtr (.int .i32) [(.ptr (.typedef "SSL" (.structTy "ssl_st"))), (.ptr .void)] false))))
    (hfl2 : fieldLayout? prog.tags (.structTy "ssl_connection_st") "allow_early_data_cb_data" = some (6024, (.ptr .void))) :
    PCMBodyValid prog cfg ext n "SSL_set_allow_early_data_cb" OpenSSL.Ssl.SslLib.sourceTU_fn_SSL_set_allow_early_data_cb (SSL_set_allow_early_data_cb_inferred_spec prog.tags) := by
  pcm_enter
  rcases _g with ⟨b0, o0, _x1, b2, o2, q, v0⟩
  have ⟨⟨heq, _hlim0, _hlim1⟩, _hSt⟩ := _hSt.elim_pure_sep_right
  dsimp only at heq _hSt _hlim0 _hlim1
  injection heq with _ha0 heq
  injection heq with _ha1 heq
  injection heq with _ha2 _
  subst _ha0
  subst _ha2
  pcm_run

end

section

open C99 Machine C99.Sem C99.Spec C99.Proof C99.Logic SepLogic SepLogic.PCM

/-- `SSL_set_debug`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
The postcondition is weak: it says only that the result is canonical and does not hand the
footprint back. -/
def SSL_set_debug_inferred_spec (_tags : TypeEnv) : PCMFnSpec where
  paramTys := OpenSSL.Ssl.SslLib.sourceTU_fn_SSL_set_debug.params.map (·.ty)
  retTy := OpenSSL.Ssl.SslLib.sourceTU_fn_SSL_set_debug.retTy
  ghost := BlockId × Nat × BitVec 32
  pre := fun g args =>
    ⌜args = [.ptr g.1 (Int64.ofInt (g.2.1 : Int)), .int .i32 g.2.2] ∧ g.2.1 < ptrDiffLimit⌝ ∗
    pemp
  post := fun _ _ rv => ⌜PCMRetCanon OpenSSL.Ssl.SslLib.sourceTU_fn_SSL_set_debug.retTy rv⌝

theorem SSL_set_debug_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat} :
    PCMBodyValid prog cfg ext n "SSL_set_debug" OpenSSL.Ssl.SslLib.sourceTU_fn_SSL_set_debug (SSL_set_debug_inferred_spec prog.tags) := by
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

/-- `SSL_set_max_early_data`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
The postcondition says that the result is canonical and hands the footprint back: a cell
that is only read as it was, any other cell without its value. -/
def SSL_set_max_early_data_inferred_spec (tags : TypeEnv) : PCMFnSpec where
  paramTys := OpenSSL.Ssl.SslLib.sourceTU_fn_SSL_set_max_early_data.params.map (·.ty)
  retTy := OpenSSL.Ssl.SslLib.sourceTU_fn_SSL_set_max_early_data.retTy
  ghost := BlockId × Nat × BitVec 32 × Frac × BitVec 32
  pre := fun g args =>
    ⌜args = [.ptr g.1 (Int64.ofInt (g.2.1 : Int)), .int .u32 g.2.2.1] ∧ g.2.1 + 5976 < ptrDiffLimit⌝ ∗
    PointsTo tags g.1 (g.2.1 + 0) g.2.2.2.1 (.int .i32) (.int .i32 g.2.2.2.2) ∗
    PointsToAny tags g.1 (g.2.1 + 5976) (.typedef "uint32_t" (.typedef "__uint32_t" (.int .u32)))
  post := fun g _ rv =>
    ⌜PCMRetCanon OpenSSL.Ssl.SslLib.sourceTU_fn_SSL_set_max_early_data.retTy rv⌝ ∗
    PointsTo tags g.1 (g.2.1 + 0) g.2.2.2.1 (.int .i32) (.int .i32 g.2.2.2.2) ∗
    PointsToAny tags g.1 (g.2.1 + 5976) (.typedef "uint32_t" (.typedef "__uint32_t" (.int .u32)))

theorem SSL_set_max_early_data_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat}
    (hfl0 : fieldLayout? prog.tags (.structTy "ssl_st") "type" = some (0, (.int .i32)))
    (hfl1 : fieldLayout? prog.tags (.structTy "ssl_connection_st") "max_early_data" = some (5976, (.typedef "uint32_t" (.typedef "__uint32_t" (.int .u32))))) :
    PCMBodyValid prog cfg ext n "SSL_set_max_early_data" OpenSSL.Ssl.SslLib.sourceTU_fn_SSL_set_max_early_data (SSL_set_max_early_data_inferred_spec prog.tags) := by
  pcm_enter
  rcases _g with ⟨b0, o0, _x1, q, v0⟩
  have ⟨⟨heq, _hlim0⟩, _hSt⟩ := _hSt.elim_pure_sep_right
  dsimp only at heq _hSt _hlim0
  injection heq with _ha0 heq
  injection heq with _ha1 _
  subst _ha0
  pcm_run

end

section

open C99 Machine C99.Sem C99.Spec C99.Proof C99.Logic SepLogic SepLogic.PCM

/-- `SSL_set_post_handshake_auth`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
The postcondition says that the result is canonical and hands the footprint back: a cell
that is only read as it was, any other cell without its value. -/
def SSL_set_post_handshake_auth_inferred_spec (tags : TypeEnv) : PCMFnSpec where
  paramTys := OpenSSL.Ssl.SslLib.sourceTU_fn_SSL_set_post_handshake_auth.params.map (·.ty)
  retTy := OpenSSL.Ssl.SslLib.sourceTU_fn_SSL_set_post_handshake_auth.retTy
  ghost := BlockId × Nat × BitVec 32 × Frac × BitVec 32
  pre := fun g args =>
    ⌜args = [.ptr g.1 (Int64.ofInt (g.2.1 : Int)), .int .i32 g.2.2.1] ∧ g.2.1 + 3516 < ptrDiffLimit⌝ ∗
    PointsTo tags g.1 (g.2.1 + 0) g.2.2.2.1 (.int .i32) (.int .i32 g.2.2.2.2) ∗
    PointsToAny tags g.1 (g.2.1 + 3516) (.int .i32)
  post := fun g _ rv =>
    ⌜PCMRetCanon OpenSSL.Ssl.SslLib.sourceTU_fn_SSL_set_post_handshake_auth.retTy rv⌝ ∗
    PointsTo tags g.1 (g.2.1 + 0) g.2.2.2.1 (.int .i32) (.int .i32 g.2.2.2.2) ∗
    PointsToAny tags g.1 (g.2.1 + 3516) (.int .i32)

theorem SSL_set_post_handshake_auth_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat}
    (hfl0 : fieldLayout? prog.tags (.structTy "ssl_st") "type" = some (0, (.int .i32)))
    (hfl1 : fieldLayout? prog.tags (.structTy "ssl_connection_st") "pha_enabled" = some (3516, (.int .i32))) :
    PCMBodyValid prog cfg ext n "SSL_set_post_handshake_auth" OpenSSL.Ssl.SslLib.sourceTU_fn_SSL_set_post_handshake_auth (SSL_set_post_handshake_auth_inferred_spec prog.tags) := by
  pcm_enter
  rcases _g with ⟨b0, o0, _x1, q, v0⟩
  have ⟨⟨heq, _hlim0⟩, _hSt⟩ := _hSt.elim_pure_sep_right
  dsimp only at heq _hSt _hlim0
  injection heq with _ha0 heq
  injection heq with _ha1 _
  subst _ha0
  pcm_run

end

section

open C99 Machine C99.Sem C99.Spec C99.Proof C99.Logic SepLogic SepLogic.PCM

/-- `SSL_set_quiet_shutdown`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
The postcondition says that the result is canonical and hands the footprint back: a cell
that is only read as it was, any other cell without its value. -/
def SSL_set_quiet_shutdown_inferred_spec (tags : TypeEnv) : PCMFnSpec where
  paramTys := OpenSSL.Ssl.SslLib.sourceTU_fn_SSL_set_quiet_shutdown.params.map (·.ty)
  retTy := OpenSSL.Ssl.SslLib.sourceTU_fn_SSL_set_quiet_shutdown.retTy
  ghost := BlockId × Nat × BitVec 32 × Frac × BitVec 32
  pre := fun g args =>
    ⌜args = [.ptr g.1 (Int64.ofInt (g.2.1 : Int)), .int .i32 g.2.2.1] ∧ g.2.1 + 128 < ptrDiffLimit⌝ ∗
    PointsTo tags g.1 (g.2.1 + 0) g.2.2.2.1 (.int .i32) (.int .i32 g.2.2.2.2) ∗
    PointsToAny tags g.1 (g.2.1 + 128) (.int .i32)
  post := fun g _ rv =>
    ⌜PCMRetCanon OpenSSL.Ssl.SslLib.sourceTU_fn_SSL_set_quiet_shutdown.retTy rv⌝ ∗
    PointsTo tags g.1 (g.2.1 + 0) g.2.2.2.1 (.int .i32) (.int .i32 g.2.2.2.2) ∗
    PointsToAny tags g.1 (g.2.1 + 128) (.int .i32)

theorem SSL_set_quiet_shutdown_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat}
    (hfl0 : fieldLayout? prog.tags (.structTy "ssl_st") "type" = some (0, (.int .i32)))
    (hfl1 : fieldLayout? prog.tags (.structTy "ssl_connection_st") "quiet_shutdown" = some (128, (.int .i32))) :
    PCMBodyValid prog cfg ext n "SSL_set_quiet_shutdown" OpenSSL.Ssl.SslLib.sourceTU_fn_SSL_set_quiet_shutdown (SSL_set_quiet_shutdown_inferred_spec prog.tags) := by
  pcm_enter
  rcases _g with ⟨b0, o0, _x1, q, v0⟩
  have ⟨⟨heq, _hlim0⟩, _hSt⟩ := _hSt.elim_pure_sep_right
  dsimp only at heq _hSt _hlim0
  injection heq with _ha0 heq
  injection heq with _ha1 _
  subst _ha0
  pcm_run

end

section

open C99 Machine C99.Sem C99.Spec C99.Proof C99.Logic SepLogic SepLogic.PCM

/-- `SSL_set_recv_max_early_data`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
The postcondition says that the result is canonical and hands the footprint back: a cell
that is only read as it was, any other cell without its value. -/
def SSL_set_recv_max_early_data_inferred_spec (tags : TypeEnv) : PCMFnSpec where
  paramTys := OpenSSL.Ssl.SslLib.sourceTU_fn_SSL_set_recv_max_early_data.params.map (·.ty)
  retTy := OpenSSL.Ssl.SslLib.sourceTU_fn_SSL_set_recv_max_early_data.retTy
  ghost := BlockId × Nat × BitVec 32 × Frac × BitVec 32
  pre := fun g args =>
    ⌜args = [.ptr g.1 (Int64.ofInt (g.2.1 : Int)), .int .u32 g.2.2.1] ∧ g.2.1 + 5980 < ptrDiffLimit⌝ ∗
    PointsTo tags g.1 (g.2.1 + 0) g.2.2.2.1 (.int .i32) (.int .i32 g.2.2.2.2) ∗
    PointsToAny tags g.1 (g.2.1 + 5980) (.typedef "uint32_t" (.typedef "__uint32_t" (.int .u32)))
  post := fun g _ rv =>
    ⌜PCMRetCanon OpenSSL.Ssl.SslLib.sourceTU_fn_SSL_set_recv_max_early_data.retTy rv⌝ ∗
    PointsTo tags g.1 (g.2.1 + 0) g.2.2.2.1 (.int .i32) (.int .i32 g.2.2.2.2) ∗
    PointsToAny tags g.1 (g.2.1 + 5980) (.typedef "uint32_t" (.typedef "__uint32_t" (.int .u32)))

theorem SSL_set_recv_max_early_data_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat}
    (hfl0 : fieldLayout? prog.tags (.structTy "ssl_st") "type" = some (0, (.int .i32)))
    (hfl1 : fieldLayout? prog.tags (.structTy "ssl_connection_st") "recv_max_early_data" = some (5980, (.typedef "uint32_t" (.typedef "__uint32_t" (.int .u32))))) :
    PCMBodyValid prog cfg ext n "SSL_set_recv_max_early_data" OpenSSL.Ssl.SslLib.sourceTU_fn_SSL_set_recv_max_early_data (SSL_set_recv_max_early_data_inferred_spec prog.tags) := by
  pcm_enter
  rcases _g with ⟨b0, o0, _x1, q, v0⟩
  have ⟨⟨heq, _hlim0⟩, _hSt⟩ := _hSt.elim_pure_sep_right
  dsimp only at heq _hSt _hlim0
  injection heq with _ha0 heq
  injection heq with _ha1 _
  subst _ha0
  pcm_run

end

section

open C99 Machine C99.Sem C99.Spec C99.Proof C99.Logic SepLogic SepLogic.PCM

/-- `SSL_set_shutdown`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
The postcondition says that the result is canonical and hands the footprint back: a cell
that is only read as it was, any other cell without its value. -/
def SSL_set_shutdown_inferred_spec (tags : TypeEnv) : PCMFnSpec where
  paramTys := OpenSSL.Ssl.SslLib.sourceTU_fn_SSL_set_shutdown.params.map (·.ty)
  retTy := OpenSSL.Ssl.SslLib.sourceTU_fn_SSL_set_shutdown.retTy
  ghost := BlockId × Nat × BitVec 32 × Frac × BitVec 32
  pre := fun g args =>
    ⌜args = [.ptr g.1 (Int64.ofInt (g.2.1 : Int)), .int .i32 g.2.2.1] ∧ g.2.1 + 132 < ptrDiffLimit⌝ ∗
    PointsTo tags g.1 (g.2.1 + 0) g.2.2.2.1 (.int .i32) (.int .i32 g.2.2.2.2) ∗
    PointsToAny tags g.1 (g.2.1 + 132) (.int .i32)
  post := fun g _ rv =>
    ⌜PCMRetCanon OpenSSL.Ssl.SslLib.sourceTU_fn_SSL_set_shutdown.retTy rv⌝ ∗
    PointsTo tags g.1 (g.2.1 + 0) g.2.2.2.1 (.int .i32) (.int .i32 g.2.2.2.2) ∗
    PointsToAny tags g.1 (g.2.1 + 132) (.int .i32)

theorem SSL_set_shutdown_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat}
    (hfl0 : fieldLayout? prog.tags (.structTy "ssl_st") "type" = some (0, (.int .i32)))
    (hfl1 : fieldLayout? prog.tags (.structTy "ssl_connection_st") "shutdown" = some (132, (.int .i32))) :
    PCMBodyValid prog cfg ext n "SSL_set_shutdown" OpenSSL.Ssl.SslLib.sourceTU_fn_SSL_set_shutdown (SSL_set_shutdown_inferred_spec prog.tags) := by
  pcm_enter
  rcases _g with ⟨b0, o0, _x1, q, v0⟩
  have ⟨⟨heq, _hlim0⟩, _hSt⟩ := _hSt.elim_pure_sep_right
  dsimp only at heq _hSt _hlim0
  injection heq with _ha0 heq
  injection heq with _ha1 _
  subst _ha0
  pcm_run

end

section

open C99 Machine C99.Sem C99.Spec C99.Proof C99.Logic SepLogic SepLogic.PCM

/-- `ct_permissive`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
The postcondition is weak: it says only that the result is canonical and does not hand the
footprint back. -/
def ct_permissive_inferred_spec (_tags : TypeEnv) : PCMFnSpec where
  paramTys := OpenSSL.Ssl.SslLib.sourceTU_fn_ct_permissive.params.map (·.ty)
  retTy := OpenSSL.Ssl.SslLib.sourceTU_fn_ct_permissive.retTy
  ghost := BlockId × Nat × BlockId × Nat × BlockId × Nat
  pre := fun g args =>
    ⌜args = [.ptr g.1 (Int64.ofInt (g.2.1 : Int)), .ptr g.2.2.1 (Int64.ofInt (g.2.2.2.1 : Int)), .ptr g.2.2.2.2.1 (Int64.ofInt (g.2.2.2.2.2 : Int))] ∧ g.2.1 < ptrDiffLimit ∧ g.2.2.2.1 < ptrDiffLimit ∧ g.2.2.2.2.2 < ptrDiffLimit⌝ ∗
    pemp
  post := fun _ _ rv => ⌜PCMRetCanon OpenSSL.Ssl.SslLib.sourceTU_fn_ct_permissive.retTy rv⌝

theorem ct_permissive_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat} :
    PCMBodyValid prog cfg ext n "ct_permissive" OpenSSL.Ssl.SslLib.sourceTU_fn_ct_permissive (ct_permissive_inferred_spec prog.tags) := by
  pcm_enter
  rcases _g with ⟨b0, o0, b1, o1, b2, o2⟩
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

/-- `ossl_check_OCSP_RESPID_freefunc_type`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
The postcondition is weak: it says only that the result is canonical and does not hand the
footprint back. -/
def ossl_check_OCSP_RESPID_freefunc_type_inferred_spec (_tags : TypeEnv) : PCMFnSpec where
  paramTys := OpenSSL.Ssl.SslLib.sourceTU_fn_ossl_check_OCSP_RESPID_freefunc_type.params.map (·.ty)
  retTy := OpenSSL.Ssl.SslLib.sourceTU_fn_ossl_check_OCSP_RESPID_freefunc_type.retTy
  ghost := Val
  pre := fun g args =>
    ⌜args = [g]⌝
  post := fun _ _ rv => ⌜PCMRetCanon OpenSSL.Ssl.SslLib.sourceTU_fn_ossl_check_OCSP_RESPID_freefunc_type.retTy rv⌝

theorem ossl_check_OCSP_RESPID_freefunc_type_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat} :
    PCMBodyValid prog cfg ext n "ossl_check_OCSP_RESPID_freefunc_type" OpenSSL.Ssl.SslLib.sourceTU_fn_ossl_check_OCSP_RESPID_freefunc_type (ossl_check_OCSP_RESPID_freefunc_type_inferred_spec prog.tags) := by
  pcm_enter
  pcm_run

end

section

open C99 Machine C99.Sem C99.Spec C99.Proof C99.Logic SepLogic SepLogic.PCM

/-- `ossl_check_OCSP_RESPID_sk_type`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
The postcondition is weak: it says only that the result is canonical and does not hand the
footprint back. -/
def ossl_check_OCSP_RESPID_sk_type_inferred_spec (_tags : TypeEnv) : PCMFnSpec where
  paramTys := OpenSSL.Ssl.SslLib.sourceTU_fn_ossl_check_OCSP_RESPID_sk_type.params.map (·.ty)
  retTy := OpenSSL.Ssl.SslLib.sourceTU_fn_ossl_check_OCSP_RESPID_sk_type.retTy
  ghost := BlockId × Nat
  pre := fun g args =>
    ⌜args = [.ptr g.1 (Int64.ofInt (g.2 : Int))] ∧ g.2 < ptrDiffLimit⌝ ∗
    pemp
  post := fun _ _ rv => ⌜PCMRetCanon OpenSSL.Ssl.SslLib.sourceTU_fn_ossl_check_OCSP_RESPID_sk_type.retTy rv⌝

theorem ossl_check_OCSP_RESPID_sk_type_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat} :
    PCMBodyValid prog cfg ext n "ossl_check_OCSP_RESPID_sk_type" OpenSSL.Ssl.SslLib.sourceTU_fn_ossl_check_OCSP_RESPID_sk_type (ossl_check_OCSP_RESPID_sk_type_inferred_spec prog.tags) := by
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

/-- `ssl_check_allowed_versions`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
The postcondition is weak: it says only that the result is canonical and does not hand the
footprint back. -/
def ssl_check_allowed_versions_inferred_spec (_tags : TypeEnv) : PCMFnSpec where
  paramTys := OpenSSL.Ssl.SslLib.sourceTU_fn_ssl_check_allowed_versions.params.map (·.ty)
  retTy := OpenSSL.Ssl.SslLib.sourceTU_fn_ssl_check_allowed_versions.retTy
  ghost := BitVec 32 × BitVec 32
  pre := fun g args =>
    ⌜args = [.int .i32 g.1, .int .i32 g.2]⌝
  post := fun _ _ rv => ⌜PCMRetCanon OpenSSL.Ssl.SslLib.sourceTU_fn_ssl_check_allowed_versions.retTy rv⌝

theorem ssl_check_allowed_versions_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat} :
    PCMBodyValid prog cfg ext n "ssl_check_allowed_versions" OpenSSL.Ssl.SslLib.sourceTU_fn_ssl_check_allowed_versions (ssl_check_allowed_versions_inferred_spec prog.tags) := by
  pcm_enter
  pcm_run

end

section

open C99 Machine C99.Sem C99.Spec C99.Proof C99.Logic SepLogic SepLogic.PCM

/-- `ssl_cipher_id_cmp`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
The postcondition says that the result is canonical and hands the footprint back: a cell
that is only read as it was, any other cell without its value. -/
def ssl_cipher_id_cmp_inferred_spec (tags : TypeEnv) : PCMFnSpec where
  paramTys := OpenSSL.Ssl.SslLib.sourceTU_fn_ssl_cipher_id_cmp.params.map (·.ty)
  retTy := OpenSSL.Ssl.SslLib.sourceTU_fn_ssl_cipher_id_cmp.retTy
  ghost := BlockId × Nat × BlockId × Nat × Frac × BitVec 32 × BitVec 32
  pre := fun g args =>
    ⌜args = [.ptr g.1 (Int64.ofInt (g.2.1 : Int)), .ptr g.2.2.1 (Int64.ofInt (g.2.2.2.1 : Int))] ∧ g.2.1 + 24 < ptrDiffLimit ∧ g.2.2.2.1 + 24 < ptrDiffLimit⌝ ∗
    PointsTo tags g.1 (g.2.1 + 24) g.2.2.2.2.1 (.typedef "uint32_t" (.typedef "__uint32_t" (.int .u32))) (.int .u32 g.2.2.2.2.2.1) ∗
    PointsTo tags g.2.2.1 (g.2.2.2.1 + 24) g.2.2.2.2.1 (.typedef "uint32_t" (.typedef "__uint32_t" (.int .u32))) (.int .u32 g.2.2.2.2.2.2)
  post := fun g _ rv =>
    ⌜PCMRetCanon OpenSSL.Ssl.SslLib.sourceTU_fn_ssl_cipher_id_cmp.retTy rv⌝ ∗
    PointsTo tags g.1 (g.2.1 + 24) g.2.2.2.2.1 (.typedef "uint32_t" (.typedef "__uint32_t" (.int .u32))) (.int .u32 g.2.2.2.2.2.1) ∗
    PointsTo tags g.2.2.1 (g.2.2.2.1 + 24) g.2.2.2.2.1 (.typedef "uint32_t" (.typedef "__uint32_t" (.int .u32))) (.int .u32 g.2.2.2.2.2.2)

theorem ssl_cipher_id_cmp_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat}
    (hfl0 : fieldLayout? prog.tags (.structTy "ssl_cipher_st") "id" = some (24, (.typedef "uint32_t" (.typedef "__uint32_t" (.int .u32))))) :
    PCMBodyValid prog cfg ext n "ssl_cipher_id_cmp" OpenSSL.Ssl.SslLib.sourceTU_fn_ssl_cipher_id_cmp (ssl_cipher_id_cmp_inferred_spec prog.tags) := by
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

/-- `ssl_cipher_ptr_id_cmp`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
The postcondition says that the result is canonical and hands the footprint back: a cell
that is only read as it was, any other cell without its value. -/
def ssl_cipher_ptr_id_cmp_inferred_spec (tags : TypeEnv) : PCMFnSpec where
  paramTys := OpenSSL.Ssl.SslLib.sourceTU_fn_ssl_cipher_ptr_id_cmp.params.map (·.ty)
  retTy := OpenSSL.Ssl.SslLib.sourceTU_fn_ssl_cipher_ptr_id_cmp.retTy
  ghost := BlockId × Nat × BlockId × Nat × BlockId × Nat × BlockId × Nat × Frac × BitVec 32 × BitVec 32
  pre := fun g args =>
    ⌜args = [.ptr g.1 (Int64.ofInt (g.2.1 : Int)), .ptr g.2.2.1 (Int64.ofInt (g.2.2.2.1 : Int))] ∧ g.2.1 < ptrDiffLimit ∧ g.2.2.2.1 < ptrDiffLimit ∧ g.2.2.2.2.2.1 + 24 < ptrDiffLimit ∧ g.2.2.2.2.2.2.2.1 + 24 < ptrDiffLimit⌝ ∗
    PointsTo tags g.1 (g.2.1 + 0) g.2.2.2.2.2.2.2.2.1 (.const_ (.ptr (.const_ (.typedef "SSL_CIPHER" (.structTy "ssl_cipher_st"))))) (.ptr g.2.2.2.2.1 (Int64.ofInt (g.2.2.2.2.2.1 : Int))) ∗
    PointsTo tags g.2.2.1 (g.2.2.2.1 + 0) g.2.2.2.2.2.2.2.2.1 (.const_ (.ptr (.const_ (.typedef "SSL_CIPHER" (.structTy "ssl_cipher_st"))))) (.ptr g.2.2.2.2.2.2.1 (Int64.ofInt (g.2.2.2.2.2.2.2.1 : Int))) ∗
    PointsTo tags g.2.2.2.2.1 (g.2.2.2.2.2.1 + 24) g.2.2.2.2.2.2.2.2.1 (.typedef "uint32_t" (.typedef "__uint32_t" (.int .u32))) (.int .u32 g.2.2.2.2.2.2.2.2.2.1) ∗
    PointsTo tags g.2.2.2.2.2.2.1 (g.2.2.2.2.2.2.2.1 + 24) g.2.2.2.2.2.2.2.2.1 (.typedef "uint32_t" (.typedef "__uint32_t" (.int .u32))) (.int .u32 g.2.2.2.2.2.2.2.2.2.2)
  post := fun g _ rv =>
    ⌜PCMRetCanon OpenSSL.Ssl.SslLib.sourceTU_fn_ssl_cipher_ptr_id_cmp.retTy rv⌝ ∗
    PointsTo tags g.1 (g.2.1 + 0) g.2.2.2.2.2.2.2.2.1 (.const_ (.ptr (.const_ (.typedef "SSL_CIPHER" (.structTy "ssl_cipher_st"))))) (.ptr g.2.2.2.2.1 (Int64.ofInt (g.2.2.2.2.2.1 : Int))) ∗
    PointsTo tags g.2.2.1 (g.2.2.2.1 + 0) g.2.2.2.2.2.2.2.2.1 (.const_ (.ptr (.const_ (.typedef "SSL_CIPHER" (.structTy "ssl_cipher_st"))))) (.ptr g.2.2.2.2.2.2.1 (Int64.ofInt (g.2.2.2.2.2.2.2.1 : Int))) ∗
    PointsTo tags g.2.2.2.2.1 (g.2.2.2.2.2.1 + 24) g.2.2.2.2.2.2.2.2.1 (.typedef "uint32_t" (.typedef "__uint32_t" (.int .u32))) (.int .u32 g.2.2.2.2.2.2.2.2.2.1) ∗
    PointsTo tags g.2.2.2.2.2.2.1 (g.2.2.2.2.2.2.2.1 + 24) g.2.2.2.2.2.2.2.2.1 (.typedef "uint32_t" (.typedef "__uint32_t" (.int .u32))) (.int .u32 g.2.2.2.2.2.2.2.2.2.2)

theorem ssl_cipher_ptr_id_cmp_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat}
    (hfl0 : fieldLayout? prog.tags (.structTy "ssl_cipher_st") "id" = some (24, (.typedef "uint32_t" (.typedef "__uint32_t" (.int .u32))))) :
    PCMBodyValid prog cfg ext n "ssl_cipher_ptr_id_cmp" OpenSSL.Ssl.SslLib.sourceTU_fn_ssl_cipher_ptr_id_cmp (ssl_cipher_ptr_id_cmp_inferred_spec prog.tags) := by
  pcm_enter
  rcases _g with ⟨b0, o0, b1, o1, b2, o2, b3, o3, q, v1, v3⟩
  have ⟨⟨heq, _hlim0, _hlim1, _hlim2, _hlim3⟩, _hSt⟩ := _hSt.elim_pure_sep_right
  dsimp only at heq _hSt _hlim0 _hlim1 _hlim2 _hlim3
  injection heq with _ha0 heq
  injection heq with _ha1 _
  subst _ha0
  subst _ha1
  pcm_run

end

section

open C99 Machine C99.Sem C99.Spec C99.Proof C99.Logic SepLogic SepLogic.PCM

/-- `ssl_get_ciphers_by_id`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
The postcondition says that the result is canonical and hands the footprint back: a cell
that is only read as it was, any other cell without its value. -/
def ssl_get_ciphers_by_id_inferred_spec (tags : TypeEnv) : PCMFnSpec where
  paramTys := OpenSSL.Ssl.SslLib.sourceTU_fn_ssl_get_ciphers_by_id.params.map (·.ty)
  retTy := OpenSSL.Ssl.SslLib.sourceTU_fn_ssl_get_ciphers_by_id.retTy
  ghost := BlockId × Nat × BlockId × Nat × Frac × Val × Val
  pre := fun g args =>
    ⌜args = [.ptr g.1 (Int64.ofInt (g.2.1 : Int))] ∧ g.2.1 + 1464 < ptrDiffLimit ∧ g.2.2.2.1 + 24 < ptrDiffLimit⌝ ∗
    PointsTo tags g.1 (g.2.1 + 8) g.2.2.2.2.1 (.ptr (.typedef "SSL_CTX" (.structTy "ssl_ctx_st"))) (.ptr g.2.2.1 (Int64.ofInt (g.2.2.2.1 : Int))) ∗
    PointsTo tags g.1 (g.2.1 + 1464) g.2.2.2.2.1 (.ptr (.structTy "stack_st_SSL_CIPHER")) g.2.2.2.2.2.1 ∗
    PointsTo tags g.2.2.1 (g.2.2.2.1 + 24) g.2.2.2.2.1 (.ptr (.structTy "stack_st_SSL_CIPHER")) g.2.2.2.2.2.2
  post := fun g _ rv =>
    ⌜PCMRetCanon OpenSSL.Ssl.SslLib.sourceTU_fn_ssl_get_ciphers_by_id.retTy rv⌝ ∗
    PointsTo tags g.1 (g.2.1 + 8) g.2.2.2.2.1 (.ptr (.typedef "SSL_CTX" (.structTy "ssl_ctx_st"))) (.ptr g.2.2.1 (Int64.ofInt (g.2.2.2.1 : Int))) ∗
    PointsTo tags g.1 (g.2.1 + 1464) g.2.2.2.2.1 (.ptr (.structTy "stack_st_SSL_CIPHER")) g.2.2.2.2.2.1 ∗
    PointsTo tags g.2.2.1 (g.2.2.2.1 + 24) g.2.2.2.2.1 (.ptr (.structTy "stack_st_SSL_CIPHER")) g.2.2.2.2.2.2

theorem ssl_get_ciphers_by_id_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat}
    (hfl0 : fieldLayout? prog.tags (.structTy "ssl_connection_st") "cipher_list_by_id" = some (1464, (.ptr (.structTy "stack_st_SSL_CIPHER"))))
    (hfl1 : fieldLayout? prog.tags (.structTy "ssl_connection_st") "ssl" = some (0, (.structTy "ssl_st")))
    (hfl2 : fieldLayout? prog.tags (.structTy "ssl_st") "ctx" = some (8, (.ptr (.typedef "SSL_CTX" (.structTy "ssl_ctx_st")))))
    (hfl3 : fieldLayout? prog.tags (.structTy "ssl_ctx_st") "cipher_list_by_id" = some (24, (.ptr (.structTy "stack_st_SSL_CIPHER")))) :
    PCMBodyValid prog cfg ext n "ssl_get_ciphers_by_id" OpenSSL.Ssl.SslLib.sourceTU_fn_ssl_get_ciphers_by_id (ssl_get_ciphers_by_id_inferred_spec prog.tags) := by
  pcm_enter
  rcases _g with ⟨b0, o0, b1, o1, q, v0, v2⟩
  have ⟨⟨heq, _hlim0, _hlim1⟩, _hSt⟩ := _hSt.elim_pure_sep_right
  dsimp only at heq _hSt _hlim0 _hlim1
  injection heq with _ha0 _
  subst _ha0
  pcm_run

end

section

open C99 Machine C99.Sem C99.Spec C99.Proof C99.Logic SepLogic SepLogic.PCM

/-- `ssl_get_max_send_fragment`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
The postcondition says that the result is canonical and hands the footprint back: a cell
that is only read as it was, any other cell without its value. -/
def ssl_get_max_send_fragment_inferred_spec (tags : TypeEnv) : PCMFnSpec where
  paramTys := OpenSSL.Ssl.SslLib.sourceTU_fn_ssl_get_max_send_fragment.params.map (·.ty)
  retTy := OpenSSL.Ssl.SslLib.sourceTU_fn_ssl_get_max_send_fragment.retTy
  ghost := BlockId × Nat × BlockId × Nat × Frac × BitVec 64 × BitVec 8
  pre := fun g args =>
    ⌜args = [.ptr g.1 (Int64.ofInt (g.2.1 : Int))] ∧ g.2.1 + 2608 < ptrDiffLimit ∧ g.2.2.2.1 + 856 < ptrDiffLimit⌝ ∗
    PointsTo tags g.1 (g.2.1 + 2384) g.2.2.2.2.1 (.ptr (.typedef "SSL_SESSION" (.structTy "ssl_session_st"))) (.ptr g.2.2.1 (Int64.ofInt (g.2.2.2.1 : Int))) ∗
    PointsTo tags g.1 (g.2.1 + 2608) g.2.2.2.2.1 (.typedef "size_t" (.int .u64)) (.int .u64 g.2.2.2.2.2.1) ∗
    PointsTo tags g.2.2.1 (g.2.2.2.1 + 856) g.2.2.2.2.1 (.typedef "uint8_t" (.typedef "__uint8_t" (.int .u8))) (.int .u8 g.2.2.2.2.2.2)
  post := fun g _ rv =>
    ⌜PCMRetCanon OpenSSL.Ssl.SslLib.sourceTU_fn_ssl_get_max_send_fragment.retTy rv⌝ ∗
    PointsTo tags g.1 (g.2.1 + 2384) g.2.2.2.2.1 (.ptr (.typedef "SSL_SESSION" (.structTy "ssl_session_st"))) (.ptr g.2.2.1 (Int64.ofInt (g.2.2.2.1 : Int))) ∗
    PointsTo tags g.1 (g.2.1 + 2608) g.2.2.2.2.1 (.typedef "size_t" (.int .u64)) (.int .u64 g.2.2.2.2.2.1) ∗
    PointsTo tags g.2.2.1 (g.2.2.2.1 + 856) g.2.2.2.2.1 (.typedef "uint8_t" (.typedef "__uint8_t" (.int .u8))) (.int .u8 g.2.2.2.2.2.2)

theorem ssl_get_max_send_fragment_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat}
    (hfl0 : fieldLayout? prog.tags (.structTy "ssl_connection_st") "session" = some (2384, (.ptr (.typedef "SSL_SESSION" (.structTy "ssl_session_st")))))
    (hfl1 : fieldLayout? prog.tags (.structTy "ssl_connection_st") "max_send_fragment" = some (2608, (.typedef "size_t" (.int .u64))))
    (hfl2 : fieldLayout? prog.tags (.structTy "ssl_session_st") "ext" = some (800, (.anonStruct [("hostname", (.ptr (.int .i8))), ("tick", (.ptr (.int .u8))), ("ticklen", (.typedef "size_t" (.int .u64))), ("tick_lifetime_hint", (.int .u64)), ("tick_age_add", (.typedef "uint32_t" (.typedef "__uint32_t" (.int .u32)))), ("max_early_data", (.typedef "uint32_t" (.typedef "__uint32_t" (.int .u32)))), ("alpn_selected", (.ptr (.int .u8))), ("alpn_selected_len", (.typedef "size_t" (.int .u64))), ("max_fragment_len_mode", (.typedef "uint8_t" (.typedef "__uint8_t" (.int .u8))))])))
    (hfl3 : fieldLayout? prog.tags (.anonStruct [("hostname", (.ptr (.int .i8))), ("tick", (.ptr (.int .u8))), ("ticklen", (.typedef "size_t" (.int .u64))), ("tick_lifetime_hint", (.int .u64)), ("tick_age_add", (.typedef "uint32_t" (.typedef "__uint32_t" (.int .u32)))), ("max_early_data", (.typedef "uint32_t" (.typedef "__uint32_t" (.int .u32)))), ("alpn_selected", (.ptr (.int .u8))), ("alpn_selected_len", (.typedef "size_t" (.int .u64))), ("max_fragment_len_mode", (.typedef "uint8_t" (.typedef "__uint8_t" (.int .u8))))]) "max_fragment_len_mode" = some (56, (.typedef "uint8_t" (.typedef "__uint8_t" (.int .u8))))) :
    PCMBodyValid prog cfg ext n "ssl_get_max_send_fragment" OpenSSL.Ssl.SslLib.sourceTU_fn_ssl_get_max_send_fragment (ssl_get_max_send_fragment_inferred_spec prog.tags) := by
  pcm_enter
  rcases _g with ⟨b0, o0, b1, o1, q, v1, v2⟩
  have ⟨⟨heq, _hlim0, _hlim1⟩, _hSt⟩ := _hSt.elim_pure_sep_right
  dsimp only at heq _hSt _hlim0 _hlim1
  injection heq with _ha0 _
  subst _ha0
  pcm_run

end

section

open C99 Machine C99.Sem C99.Spec C99.Proof C99.Logic SepLogic SepLogic.PCM

/-- `ssl_get_split_send_fragment`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
The postcondition says that the result is canonical and hands the footprint back: a cell
that is only read as it was, any other cell without its value. -/
def ssl_get_split_send_fragment_inferred_spec (tags : TypeEnv) : PCMFnSpec where
  paramTys := OpenSSL.Ssl.SslLib.sourceTU_fn_ssl_get_split_send_fragment.params.map (·.ty)
  retTy := OpenSSL.Ssl.SslLib.sourceTU_fn_ssl_get_split_send_fragment.retTy
  ghost := BlockId × Nat × BlockId × Nat × Frac × BitVec 64 × BitVec 64 × BitVec 8
  pre := fun g args =>
    ⌜args = [.ptr g.1 (Int64.ofInt (g.2.1 : Int))] ∧ g.2.1 + 2608 < ptrDiffLimit ∧ g.2.2.2.1 + 856 < ptrDiffLimit⌝ ∗
    PointsTo tags g.1 (g.2.1 + 2384) g.2.2.2.2.1 (.ptr (.typedef "SSL_SESSION" (.structTy "ssl_session_st"))) (.ptr g.2.2.1 (Int64.ofInt (g.2.2.2.1 : Int))) ∗
    PointsTo tags g.1 (g.2.1 + 2600) g.2.2.2.2.1 (.typedef "size_t" (.int .u64)) (.int .u64 g.2.2.2.2.2.1) ∗
    PointsTo tags g.1 (g.2.1 + 2608) g.2.2.2.2.1 (.typedef "size_t" (.int .u64)) (.int .u64 g.2.2.2.2.2.2.1) ∗
    PointsTo tags g.2.2.1 (g.2.2.2.1 + 856) g.2.2.2.2.1 (.typedef "uint8_t" (.typedef "__uint8_t" (.int .u8))) (.int .u8 g.2.2.2.2.2.2.2)
  post := fun g _ rv =>
    ⌜PCMRetCanon OpenSSL.Ssl.SslLib.sourceTU_fn_ssl_get_split_send_fragment.retTy rv⌝ ∗
    PointsTo tags g.1 (g.2.1 + 2384) g.2.2.2.2.1 (.ptr (.typedef "SSL_SESSION" (.structTy "ssl_session_st"))) (.ptr g.2.2.1 (Int64.ofInt (g.2.2.2.1 : Int))) ∗
    PointsTo tags g.1 (g.2.1 + 2600) g.2.2.2.2.1 (.typedef "size_t" (.int .u64)) (.int .u64 g.2.2.2.2.2.1) ∗
    PointsTo tags g.1 (g.2.1 + 2608) g.2.2.2.2.1 (.typedef "size_t" (.int .u64)) (.int .u64 g.2.2.2.2.2.2.1) ∗
    PointsTo tags g.2.2.1 (g.2.2.2.1 + 856) g.2.2.2.2.1 (.typedef "uint8_t" (.typedef "__uint8_t" (.int .u8))) (.int .u8 g.2.2.2.2.2.2.2)

theorem ssl_get_split_send_fragment_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat}
    (hfl0 : fieldLayout? prog.tags (.structTy "ssl_connection_st") "session" = some (2384, (.ptr (.typedef "SSL_SESSION" (.structTy "ssl_session_st")))))
    (hfl1 : fieldLayout? prog.tags (.structTy "ssl_connection_st") "split_send_fragment" = some (2600, (.typedef "size_t" (.int .u64))))
    (hfl2 : fieldLayout? prog.tags (.structTy "ssl_connection_st") "max_send_fragment" = some (2608, (.typedef "size_t" (.int .u64))))
    (hfl3 : fieldLayout? prog.tags (.structTy "ssl_session_st") "ext" = some (800, (.anonStruct [("hostname", (.ptr (.int .i8))), ("tick", (.ptr (.int .u8))), ("ticklen", (.typedef "size_t" (.int .u64))), ("tick_lifetime_hint", (.int .u64)), ("tick_age_add", (.typedef "uint32_t" (.typedef "__uint32_t" (.int .u32)))), ("max_early_data", (.typedef "uint32_t" (.typedef "__uint32_t" (.int .u32)))), ("alpn_selected", (.ptr (.int .u8))), ("alpn_selected_len", (.typedef "size_t" (.int .u64))), ("max_fragment_len_mode", (.typedef "uint8_t" (.typedef "__uint8_t" (.int .u8))))])))
    (hfl4 : fieldLayout? prog.tags (.anonStruct [("hostname", (.ptr (.int .i8))), ("tick", (.ptr (.int .u8))), ("ticklen", (.typedef "size_t" (.int .u64))), ("tick_lifetime_hint", (.int .u64)), ("tick_age_add", (.typedef "uint32_t" (.typedef "__uint32_t" (.int .u32)))), ("max_early_data", (.typedef "uint32_t" (.typedef "__uint32_t" (.int .u32)))), ("alpn_selected", (.ptr (.int .u8))), ("alpn_selected_len", (.typedef "size_t" (.int .u64))), ("max_fragment_len_mode", (.typedef "uint8_t" (.typedef "__uint8_t" (.int .u8))))]) "max_fragment_len_mode" = some (56, (.typedef "uint8_t" (.typedef "__uint8_t" (.int .u8))))) :
    PCMBodyValid prog cfg ext n "ssl_get_split_send_fragment" OpenSSL.Ssl.SslLib.sourceTU_fn_ssl_get_split_send_fragment (ssl_get_split_send_fragment_inferred_spec prog.tags) := by
  pcm_enter
  rcases _g with ⟨b0, o0, b1, o1, q, v1, v2, v3⟩
  have ⟨⟨heq, _hlim0, _hlim1⟩, _hSt⟩ := _hSt.elim_pure_sep_right
  dsimp only at heq _hSt _hlim0 _hlim1
  injection heq with _ha0 _
  subst _ha0
  pcm_run

end

section

open C99 Machine C99.Sem C99.Spec C99.Proof C99.Logic SepLogic SepLogic.PCM

/-- `ssl_protocol_to_string`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
The postcondition is weak: it says only that the result is canonical and does not hand the
footprint back. -/
def ssl_protocol_to_string_inferred_spec (_tags : TypeEnv) : PCMFnSpec where
  paramTys := OpenSSL.Ssl.SslLib.sourceTU_fn_ssl_protocol_to_string.params.map (·.ty)
  retTy := OpenSSL.Ssl.SslLib.sourceTU_fn_ssl_protocol_to_string.retTy
  ghost := BitVec 32
  pre := fun g args =>
    ⌜args = [.int .i32 g]⌝
  post := fun _ _ rv => ⌜PCMRetCanon OpenSSL.Ssl.SslLib.sourceTU_fn_ssl_protocol_to_string.retTy rv⌝

theorem ssl_protocol_to_string_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat} :
    PCMBodyValid prog cfg ext n "ssl_protocol_to_string" OpenSSL.Ssl.SslLib.sourceTU_fn_ssl_protocol_to_string (ssl_protocol_to_string_inferred_spec prog.tags) := by
  pcm_enter
  pcm_run

end

section

open C99 Machine C99.Sem C99.Spec C99.Proof C99.Logic SepLogic SepLogic.PCM

/-- `ssl_reset_error_state`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
The postcondition is weak: it says only that the result is canonical and does not hand the
footprint back. -/
def ssl_reset_error_state_inferred_spec (tags : TypeEnv) : PCMFnSpec where
  paramTys := OpenSSL.Ssl.SslLib.sourceTU_fn_ssl_reset_error_state.params.map (·.ty)
  retTy := OpenSSL.Ssl.SslLib.sourceTU_fn_ssl_reset_error_state.retTy
  ghost := BlockId × Nat × Frac × BitVec 32
  pre := fun g args =>
    ⌜args = [.ptr g.1 (Int64.ofInt (g.2.1 : Int))] ∧ g.2.1 + 192 < ptrDiffLimit⌝ ∗
    PointsTo tags g.1 (g.2.1 + 152) g.2.2.1 (.typedef "MSG_FLOW_STATE" (.int .u32)) (.int .u32 g.2.2.2) ∗
    PointsToAny tags g.1 (g.2.1 + 192) (.typedef "ERROR_STATE" (.int .u32))
  post := fun _ _ rv => ⌜PCMRetCanon OpenSSL.Ssl.SslLib.sourceTU_fn_ssl_reset_error_state.retTy rv⌝

theorem ssl_reset_error_state_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat}
    (hfl0 : fieldLayout? prog.tags (.structTy "ssl_connection_st") "statem" = some (152, (.typedef "OSSL_STATEM" (.structTy "ossl_statem_st"))))
    (hfl1 : fieldLayout? prog.tags (.structTy "ossl_statem_st") "state" = some (0, (.typedef "MSG_FLOW_STATE" (.int .u32))))
    (hfl2 : fieldLayout? prog.tags (.structTy "ossl_statem_st") "error_state" = some (40, (.typedef "ERROR_STATE" (.int .u32))))
    (hen0 : enumConst? prog.tags "MSG_FLOW_ERROR" = some 1)
    (hgl0 : (prog.fnStatics "ssl_reset_error_state" ++ prog.globalEnv).lookup "MSG_FLOW_ERROR" = none)
    (hen1 : enumConst? prog.tags "ERROR_STATE_SSL" = some 1)
    (hgl1 : (prog.fnStatics "ssl_reset_error_state" ++ prog.globalEnv).lookup "ERROR_STATE_SSL" = none)
    (hen2 : enumConst? prog.tags "ERROR_STATE_NOERROR" = some 0)
    (hgl2 : (prog.fnStatics "ssl_reset_error_state" ++ prog.globalEnv).lookup "ERROR_STATE_NOERROR" = none) :
    PCMBodyValid prog cfg ext n "ssl_reset_error_state" OpenSSL.Ssl.SslLib.sourceTU_fn_ssl_reset_error_state (ssl_reset_error_state_inferred_spec prog.tags) := by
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

/-- `ssl_tsan_lock`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
The postcondition is weak: it says only that the result is canonical and does not hand the
footprint back. -/
def ssl_tsan_lock_inferred_spec (_tags : TypeEnv) : PCMFnSpec where
  paramTys := OpenSSL.Ssl.SslLib.sourceTU_fn_ssl_tsan_lock.params.map (·.ty)
  retTy := OpenSSL.Ssl.SslLib.sourceTU_fn_ssl_tsan_lock.retTy
  ghost := BlockId × Nat
  pre := fun g args =>
    ⌜args = [.ptr g.1 (Int64.ofInt (g.2 : Int))] ∧ g.2 < ptrDiffLimit⌝ ∗
    pemp
  post := fun _ _ rv => ⌜PCMRetCanon OpenSSL.Ssl.SslLib.sourceTU_fn_ssl_tsan_lock.retTy rv⌝

theorem ssl_tsan_lock_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat} :
    PCMBodyValid prog cfg ext n "ssl_tsan_lock" OpenSSL.Ssl.SslLib.sourceTU_fn_ssl_tsan_lock (ssl_tsan_lock_inferred_spec prog.tags) := by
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

/-- `ssl_tsan_unlock`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
The postcondition is weak: it says only that the result is canonical and does not hand the
footprint back. -/
def ssl_tsan_unlock_inferred_spec (_tags : TypeEnv) : PCMFnSpec where
  paramTys := OpenSSL.Ssl.SslLib.sourceTU_fn_ssl_tsan_unlock.params.map (·.ty)
  retTy := OpenSSL.Ssl.SslLib.sourceTU_fn_ssl_tsan_unlock.retTy
  ghost := BlockId × Nat
  pre := fun g args =>
    ⌜args = [.ptr g.1 (Int64.ofInt (g.2 : Int))] ∧ g.2 < ptrDiffLimit⌝ ∗
    pemp
  post := fun _ _ rv => ⌜PCMRetCanon OpenSSL.Ssl.SslLib.sourceTU_fn_ssl_tsan_unlock.retTy rv⌝

theorem ssl_tsan_unlock_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat} :
    PCMBodyValid prog cfg ext n "ssl_tsan_unlock" OpenSSL.Ssl.SslLib.sourceTU_fn_ssl_tsan_unlock (ssl_tsan_unlock_inferred_spec prog.tags) := by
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

/-- `tlsa_md_get`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
An array the body indexes with a value is owned as a whole, from the pointer on: `BytesAt`
(with the `BlockInfo` of its block) for byte elements, `ArrayAt` for wider ones; its length is
the length of its contents.
The pure part ends with the condition under which the arithmetic and the indexing of the body are defined
(no signed overflow, no shift out of range, no division by zero, no index out of its array): the body is not safe
without it, and a caller has to establish it.
The postcondition says that the result is canonical and hands the footprint back: a cell
that is only read as it was, any other cell without its value. -/
def tlsa_md_get_inferred_spec (tags : TypeEnv) : PCMFnSpec where
  paramTys := OpenSSL.Ssl.SslLib.sourceTU_fn_tlsa_md_get.params.map (·.ty)
  retTy := OpenSSL.Ssl.SslLib.sourceTU_fn_tlsa_md_get.retTy
  ghost := BlockId × Nat × BitVec 8 × BlockId × Nat × BlockId × Nat × Frac × BitVec 8 × List Val
  pre := fun g args =>
    ⌜args = [.ptr g.1 (Int64.ofInt (g.2.1 : Int)), .int .u8 g.2.2.1] ∧ g.2.1 < ptrDiffLimit ∧ g.2.2.2.2.1 + 16 < ptrDiffLimit ∧ g.2.2.2.2.2.2.1 < ptrDiffLimit ∧ (¬(↑g.2.2.1.toNat : Int).bmod 4294967296 > (↑g.2.2.2.2.2.2.2.2.1.toNat : Int).bmod 4294967296 → g.2.2.1.toNat < g.2.2.2.2.2.2.2.2.2.length)⌝ ∗
    PointsTo tags g.1 (g.2.1 + 0) g.2.2.2.2.2.2.2.1 (.ptr (.structTy "dane_ctx_st")) (.ptr g.2.2.2.1 (Int64.ofInt (g.2.2.2.2.1 : Int))) ∗
    PointsTo tags g.2.2.2.1 (g.2.2.2.2.1 + 0) g.2.2.2.2.2.2.2.1 (.ptr (.ptr (.const_ (.typedef "EVP_MD" (.structTy "evp_md_st"))))) (.ptr g.2.2.2.2.2.1 (Int64.ofInt (g.2.2.2.2.2.2.1 : Int))) ∗
    PointsTo tags g.2.2.2.1 (g.2.2.2.2.1 + 16) g.2.2.2.2.2.2.2.1 (.typedef "uint8_t" (.typedef "__uint8_t" (.int .u8))) (.int .u8 g.2.2.2.2.2.2.2.2.1) ∗
    ArrayAt tags g.2.2.2.2.2.1 g.2.2.2.2.2.2.1 g.2.2.2.2.2.2.2.1 (.ptr (.const_ (.typedef "EVP_MD" (.structTy "evp_md_st")))) g.2.2.2.2.2.2.2.2.2
  post := fun g _ rv =>
    ⌜PCMRetCanon OpenSSL.Ssl.SslLib.sourceTU_fn_tlsa_md_get.retTy rv⌝ ∗
    PointsTo tags g.1 (g.2.1 + 0) g.2.2.2.2.2.2.2.1 (.ptr (.structTy "dane_ctx_st")) (.ptr g.2.2.2.1 (Int64.ofInt (g.2.2.2.2.1 : Int))) ∗
    PointsTo tags g.2.2.2.1 (g.2.2.2.2.1 + 0) g.2.2.2.2.2.2.2.1 (.ptr (.ptr (.const_ (.typedef "EVP_MD" (.structTy "evp_md_st"))))) (.ptr g.2.2.2.2.2.1 (Int64.ofInt (g.2.2.2.2.2.2.1 : Int))) ∗
    PointsTo tags g.2.2.2.1 (g.2.2.2.2.1 + 16) g.2.2.2.2.2.2.2.1 (.typedef "uint8_t" (.typedef "__uint8_t" (.int .u8))) (.int .u8 g.2.2.2.2.2.2.2.2.1) ∗
    ArrayAt tags g.2.2.2.2.2.1 g.2.2.2.2.2.2.1 g.2.2.2.2.2.2.2.1 (.ptr (.const_ (.typedef "EVP_MD" (.structTy "evp_md_st")))) g.2.2.2.2.2.2.2.2.2

theorem tlsa_md_get_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat}
    (hfl0 : fieldLayout? prog.tags (.structTy "ssl_dane_st") "dctx" = some (0, (.ptr (.structTy "dane_ctx_st"))))
    (hfl1 : fieldLayout? prog.tags (.structTy "dane_ctx_st") "mdmax" = some (16, (.typedef "uint8_t" (.typedef "__uint8_t" (.int .u8)))))
    (hfl2 : fieldLayout? prog.tags (.structTy "dane_ctx_st") "mdevp" = some (0, (.ptr (.ptr (.const_ (.typedef "EVP_MD" (.structTy "evp_md_st"))))))) :
    PCMBodyValid prog cfg ext n "tlsa_md_get" OpenSSL.Ssl.SslLib.sourceTU_fn_tlsa_md_get (tlsa_md_get_inferred_spec prog.tags) := by
  pcm_enter
  rcases _g with ⟨b0, o0, _x1, b2, o2, b3, o3, q, v1, vs0⟩
  have ⟨⟨heq, _hlim0, _hlim1, _hlim2, _hreq0⟩, _hSt⟩ := _hSt.elim_pure_sep_right
  dsimp only at heq _hSt _hlim0 _hlim1 _hlim2 _hreq0
  injection heq with _ha0 heq
  injection heq with _ha1 _
  subst _ha0
  injection _ha1 with _ _hb1
  replace _hb1 := _hb1.symm
  subst _hb1
  pcm_run

end

end OpenSSL.Proof.Inferred.SslSslLib
