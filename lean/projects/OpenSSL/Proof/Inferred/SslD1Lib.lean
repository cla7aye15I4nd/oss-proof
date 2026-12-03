import OpenSSL.Code.ssl.«d1_lib.c»
import SepLogic.PCM.AutoSegment

/-!
# `ssl/d1_lib.c`: bodies proved under an inferred footprint

`DTLS_set_timer_cb`, `dtls1_double_timeout`, `dtls_listener_conn_ready`,
`ossl_dtls_get0_listener`, `ossl_dtls_listener_get_net_rbio`, `ossl_dtls_listener_get_net_wbio`,
`ossl_dtls_listener_set_override_now_cb`, `ossl_list_record_number_head`,
`ossl_list_record_number_is_empty`, `ossl_list_record_number_next`, `ossl_list_urxe_is_empty`.

Each specification and proof below is the output of `pcm_infer_fn` (`SepLogic.PCM.AutoInfer`)
on the function, as printed. The specification owns the cells the body touches and assumes
every pointer it dereferences valid and the cells disjoint, as its docstring says; the struct
layouts it uses are hypotheses. The proof is `pcm_run`.

These theorems are statements about the bodies in the PCM logic and are not conjuncts of the
project's safety goal (`OpenSSL/Safety.lean`).
-/

set_option maxRecDepth 100000
set_option maxHeartbeats 2000000

namespace OpenSSL.Proof.Inferred.SslD1Lib

section

open C99 Machine C99.Sem C99.Spec C99.Proof C99.Logic SepLogic SepLogic.PCM

/-- `DTLS_set_timer_cb`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
The postcondition says that the result is canonical and hands the footprint back: a cell
that is only read as it was, any other cell without its value. -/
def DTLS_set_timer_cb_inferred_spec (tags : TypeEnv) : PCMFnSpec where
  paramTys := OpenSSL.Ssl.D1Lib.sourceTU_fn_DTLS_set_timer_cb.params.map (·.ty)
  retTy := OpenSSL.Ssl.D1Lib.sourceTU_fn_DTLS_set_timer_cb.retTy
  ghost := BlockId × Nat × Val × BlockId × Nat × Frac × BitVec 32
  pre := fun g args =>
    ⌜args = [.ptr g.1 (Int64.ofInt (g.2.1 : Int)), g.2.2.1] ∧ g.2.1 + 1320 < ptrDiffLimit ∧ g.2.2.2.2.1 + 440 < ptrDiffLimit⌝ ∗
    PointsTo tags g.1 (g.2.1 + 0) g.2.2.2.2.2.1 (.int .i32) (.int .i32 g.2.2.2.2.2.2) ∗
    PointsTo tags g.1 (g.2.1 + 1320) g.2.2.2.2.2.1 (.ptr (.structTy "dtls1_state_st")) (.ptr g.2.2.2.1 (Int64.ofInt (g.2.2.2.2.1 : Int))) ∗
    PointsToAny tags g.2.2.2.1 (g.2.2.2.2.1 + 440) (.typedef "DTLS_timer_cb" (.fnPtr (.int .u32) [(.ptr (.typedef "SSL" (.structTy "ssl_st"))), (.int .u32)] false))
  post := fun g _ rv =>
    ⌜PCMRetCanon OpenSSL.Ssl.D1Lib.sourceTU_fn_DTLS_set_timer_cb.retTy rv⌝ ∗
    PointsTo tags g.1 (g.2.1 + 0) g.2.2.2.2.2.1 (.int .i32) (.int .i32 g.2.2.2.2.2.2) ∗
    PointsTo tags g.1 (g.2.1 + 1320) g.2.2.2.2.2.1 (.ptr (.structTy "dtls1_state_st")) (.ptr g.2.2.2.1 (Int64.ofInt (g.2.2.2.2.1 : Int))) ∗
    PointsToAny tags g.2.2.2.1 (g.2.2.2.2.1 + 440) (.typedef "DTLS_timer_cb" (.fnPtr (.int .u32) [(.ptr (.typedef "SSL" (.structTy "ssl_st"))), (.int .u32)] false))

theorem DTLS_set_timer_cb_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat}
    (hfl0 : fieldLayout? prog.tags (.structTy "ssl_st") "type" = some (0, (.int .i32)))
    (hfl1 : fieldLayout? prog.tags (.structTy "ssl_connection_st") "d1" = some (1320, (.ptr (.structTy "dtls1_state_st"))))
    (hfl2 : fieldLayout? prog.tags (.structTy "dtls1_state_st") "timer_cb" = some (440, (.typedef "DTLS_timer_cb" (.fnPtr (.int .u32) [(.ptr (.typedef "SSL" (.structTy "ssl_st"))), (.int .u32)] false)))) :
    PCMBodyValid prog cfg ext n "DTLS_set_timer_cb" OpenSSL.Ssl.D1Lib.sourceTU_fn_DTLS_set_timer_cb (DTLS_set_timer_cb_inferred_spec prog.tags) := by
  pcm_enter
  rcases _g with ⟨b0, o0, _x1, b2, o2, q, v0⟩
  have ⟨⟨heq, _hlim0, _hlim1⟩, _hSt⟩ := _hSt.elim_pure_sep_right
  dsimp only at heq _hSt _hlim0 _hlim1
  injection heq with _ha0 heq
  injection heq with _ha1 _
  subst _ha0
  pcm_run

end

section

open C99 Machine C99.Sem C99.Spec C99.Proof C99.Logic SepLogic SepLogic.PCM

/-- `dtls1_double_timeout`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
The postcondition says that the result is canonical and hands the footprint back: a cell
that is only read as it was, any other cell without its value. -/
def dtls1_double_timeout_inferred_spec (tags : TypeEnv) : PCMFnSpec where
  paramTys := OpenSSL.Ssl.D1Lib.sourceTU_fn_dtls1_double_timeout.params.map (·.ty)
  retTy := OpenSSL.Ssl.D1Lib.sourceTU_fn_dtls1_double_timeout.retTy
  ghost := BlockId × Nat × BlockId × Nat × Frac × BitVec 32
  pre := fun g args =>
    ⌜args = [.ptr g.1 (Int64.ofInt (g.2.1 : Int))] ∧ g.2.1 + 1320 < ptrDiffLimit ∧ g.2.2.2.1 + 392 < ptrDiffLimit⌝ ∗
    PointsTo tags g.1 (g.2.1 + 1320) g.2.2.2.2.1 (.ptr (.structTy "dtls1_state_st")) (.ptr g.2.2.1 (Int64.ofInt (g.2.2.2.1 : Int))) ∗
    PointsToRW tags g.2.2.1 (g.2.2.2.1 + 392) (.int .u32) (.int .u32 g.2.2.2.2.2)
  post := fun g _ rv =>
    ⌜PCMRetCanon OpenSSL.Ssl.D1Lib.sourceTU_fn_dtls1_double_timeout.retTy rv⌝ ∗
    PointsTo tags g.1 (g.2.1 + 1320) g.2.2.2.2.1 (.ptr (.structTy "dtls1_state_st")) (.ptr g.2.2.1 (Int64.ofInt (g.2.2.2.1 : Int))) ∗
    PointsToAny tags g.2.2.1 (g.2.2.2.1 + 392) (.int .u32)

theorem dtls1_double_timeout_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat}
    (hfl0 : fieldLayout? prog.tags (.structTy "ssl_connection_st") "d1" = some (1320, (.ptr (.structTy "dtls1_state_st"))))
    (hfl1 : fieldLayout? prog.tags (.structTy "dtls1_state_st") "timeout_duration_us" = some (392, (.int .u32))) :
    PCMBodyValid prog cfg ext n "dtls1_double_timeout" OpenSSL.Ssl.D1Lib.sourceTU_fn_dtls1_double_timeout (dtls1_double_timeout_inferred_spec prog.tags) := by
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

/-- `dtls_listener_conn_ready`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
The postcondition says that the result is canonical and hands the footprint back: a cell
that is only read as it was, any other cell without its value. -/
def dtls_listener_conn_ready_inferred_spec (tags : TypeEnv) : PCMFnSpec where
  paramTys := OpenSSL.Ssl.D1Lib.sourceTU_fn_dtls_listener_conn_ready.params.map (·.ty)
  retTy := OpenSSL.Ssl.D1Lib.sourceTU_fn_dtls_listener_conn_ready.retTy
  ghost := BlockId × Nat × BlockId × Nat × BlockId × Nat × Frac × BitVec 32 × BitVec 8 × BitVec 8 × BitVec 32
  pre := fun g args =>
    ⌜args = [.ptr g.1 (Int64.ofInt (g.2.1 : Int)), .ptr g.2.2.1 (Int64.ofInt (g.2.2.2.1 : Int))] ∧ g.2.1 + 3425 < ptrDiffLimit ∧ g.2.2.2.1 + 128 < ptrDiffLimit ∧ g.2.2.2.2.2.1 + 264 < ptrDiffLimit ∧ g.2.2.2.2.2.2.2.2.1.toNat ≤ 1⌝ ∗
    PointsTo tags g.1 (g.2.1 + 0) g.2.2.2.2.2.2.1 (.int .i32) (.int .i32 g.2.2.2.2.2.2.2.1) ∗
    PointsTo tags g.1 (g.2.1 + 1320) g.2.2.2.2.2.2.1 (.ptr (.structTy "dtls1_state_st")) (.ptr g.2.2.2.2.1 (Int64.ofInt (g.2.2.2.2.2.1 : Int))) ∗
    PointsTo tags g.1 (g.2.1 + 3425) g.2.2.2.2.2.2.1 (.int .u8) (.int .u8 g.2.2.2.2.2.2.2.2.1) ∗
    PointsTo tags g.2.2.1 (g.2.2.2.1 + 128) g.2.2.2.2.2.2.1 (.int .u8) (.int .u8 g.2.2.2.2.2.2.2.2.2.1) ∗
    PointsTo tags g.2.2.2.2.1 (g.2.2.2.2.2.1 + 264) g.2.2.2.2.2.2.1 (.int .u32) (.int .u32 g.2.2.2.2.2.2.2.2.2.2)
  post := fun g _ rv =>
    ⌜PCMRetCanon OpenSSL.Ssl.D1Lib.sourceTU_fn_dtls_listener_conn_ready.retTy rv⌝ ∗
    PointsTo tags g.1 (g.2.1 + 0) g.2.2.2.2.2.2.1 (.int .i32) (.int .i32 g.2.2.2.2.2.2.2.1) ∗
    PointsTo tags g.1 (g.2.1 + 1320) g.2.2.2.2.2.2.1 (.ptr (.structTy "dtls1_state_st")) (.ptr g.2.2.2.2.1 (Int64.ofInt (g.2.2.2.2.2.1 : Int))) ∗
    PointsTo tags g.1 (g.2.1 + 3425) g.2.2.2.2.2.2.1 (.int .u8) (.int .u8 g.2.2.2.2.2.2.2.2.1) ∗
    PointsTo tags g.2.2.1 (g.2.2.2.1 + 128) g.2.2.2.2.2.2.1 (.int .u8) (.int .u8 g.2.2.2.2.2.2.2.2.2.1) ∗
    PointsTo tags g.2.2.2.2.1 (g.2.2.2.2.2.1 + 264) g.2.2.2.2.2.2.1 (.int .u32) (.int .u32 g.2.2.2.2.2.2.2.2.2.2)

theorem dtls_listener_conn_ready_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat}
    (hfl0 : fieldLayout? prog.tags (.structTy "ssl_st") "type" = some (0, (.int .i32)))
    (hfl1 : fieldLayout? prog.tags (.structTy "dtls_listener_st") "require_hrr_cookie" = some (128, (.bitField (.int .u32) 1 1)))
    (hfl2 : fieldLayout? prog.tags (.structTy "dtls_listener_st") "require_hvr_cookie" = some (128, (.bitField (.int .u32) 1 0)))
    (hfl3 : fieldLayout? prog.tags (.structTy "ssl_connection_st") "d1" = some (1320, (.ptr (.structTy "dtls1_state_st"))))
    (hfl4 : fieldLayout? prog.tags (.structTy "dtls1_state_st") "cookie_verified" = some (264, (.int .u32)))
    (hfl5 : fieldLayout? prog.tags (.structTy "ssl_connection_st") "ext" = some (2624, (.anonStruct [("extflags", (.array (.typedef "uint8_t" (.typedef "__uint8_t" (.int .u8))) (some 32))), ("debug_cb", (.fnPtr .void [(.ptr (.typedef "SSL" (.structTy "ssl_st"))), (.int .i32), (.int .i32), (.ptr (.const_ (.int .u8))), (.int .i32), (.ptr .void)] false)), ("debug_arg", (.ptr .void)), ("hostname", (.ptr (.int .i8))), ("status_type", (.int .i32)), ("scts", (.ptr (.int .u8))), ("scts_len", (.typedef "uint16_t" (.typedef "__uint16_t" (.int .u16)))), ("ocsp", (.anonStruct [("ids", (.ptr (.structTy "stack_st_OCSP_RESPID"))), ("exts", (.ptr (.typedef "X509_EXTENSIONS" (.structTy "stack_st_X509_EXTENSION")))), ("resp", (.ptr (.int .u8))), ("resp_len", (.typedef "size_t" (.int .u64))), ("resp_ex", (.ptr (.structTy "stack_st_OCSP_RESPONSE")))])), ("extra_tickets_expected", (.int .i32)), ("peer_ecpointformats_len", (.typedef "size_t" (.int .u64))), ("peer_ecpointformats", (.ptr (.int .u8))), ("supportedgroups_len", (.typedef "size_t" (.int .u64))), ("supportedgroups", (.ptr (.typedef "uint16_t" (.typedef "__uint16_t" (.int .u16))))), ("peer_supportedgroups_len", (.typedef "size_t" (.int .u64))), ("peer_supportedgroups", (.ptr (.typedef "uint16_t" (.typedef "__uint16_t" (.int .u16))))), ("keyshares_len", (.typedef "size_t" (.int .u64))), ("keyshares", (.ptr (.typedef "uint16_t" (.typedef "__uint16_t" (.int .u16))))), ("tuples_len", (.typedef "size_t" (.int .u64))), ("tuples", (.ptr (.typedef "size_t" (.int .u64)))), ("session_ticket", (.ptr (.typedef "TLS_SESSION_TICKET_EXT" (.structTy "tls_session_ticket_ext_st")))), ("session_ticket_cb", (.typedef "tls_session_ticket_ext_cb_fn" (.fnPtr (.int .i32) [(.ptr (.typedef "SSL" (.structTy "ssl_st"))), (.ptr (.const_ (.int .u8))), (.int .i32), (.ptr .void)] false))), ("session_ticket_cb_arg", (.ptr .void)), ("session_secret_cb", (.typedef "tls_session_secret_cb_fn" (.fnPtr (.int .i32) [(.ptr (.typedef "SSL" (.structTy "ssl_st"))), (.ptr .void), (.ptr (.int .i32)), (.ptr (.structTy "stack_st_SSL_CIPHER")), (.ptr (.ptr (.const_ (.typedef "SSL_CIPHER" (.structTy "ssl_cipher_st"))))), (.ptr .void)] false))), ("session_secret_cb_arg", (.ptr .void)), ("alpn", (.ptr (.int .u8))), ("alpn_len", (.typedef "size_t" (.int .u64))), ("npn", (.ptr (.int .u8))), ("npn_len", (.typedef "size_t" (.int .u64))), ("psk_kex_mode", (.int .i32)), ("early_data", (.int .i32)), ("tls13_cookie", (.ptr (.int .u8))), ("tls13_cookie_len", (.typedef "size_t" (.int .u64))), ("max_fragment_len_mode", (.typedef "uint8_t" (.typedef "__uint8_t" (.int .u8)))), ("tick_identity", (.int .i32)), ("tick_age_ms", (.typedef "uint32_t" (.typedef "__uint32_t" (.int .u32)))), ("early_data_session", (.ptr (.typedef "SSL_SESSION" (.structTy "ssl_session_st")))), ("compress_certificate_from_peer", (.array (.int .i32) (some 4))), ("client_cert_type", (.typedef "uint8_t" (.typedef "__uint8_t" (.int .u8)))), ("client_cert_type_ctos", (.typedef "uint8_t" (.typedef "__uint8_t" (.int .u8)))), ("server_cert_type", (.typedef "uint8_t" (.typedef "__uint8_t" (.int .u8)))), ("server_cert_type_ctos", (.typedef "uint8_t" (.typedef "__uint8_t" (.int .u8)))), ("ech", (.typedef "OSSL_ECH_CONN" (.structTy "ossl_ech_conn_st"))), ("grease_seed", (.array (.typedef "uint8_t" (.typedef "__uint8_t" (.int .u8))) (some 6))), ("grease_seeded", .bool), ("status_expected", .bool), ("ticket_expected", .bool), ("use_etm", .bool), ("early_data_ok", .bool), ("early_data_suppressed", .bool), ("tick_age_checked", .bool), ("tick_age_ok", .bool), ("psk_resumption_offered", .bool), ("early_secret_derived", .bool), ("early_exporter_ready", .bool), ("cookieok", .bool), ("compress_certificate_sent", .bool)])))
    (hfl6 : fieldLayout? prog.tags (.anonStruct [("extflags", (.array (.typedef "uint8_t" (.typedef "__uint8_t" (.int .u8))) (some 32))), ("debug_cb", (.fnPtr .void [(.ptr (.typedef "SSL" (.structTy "ssl_st"))), (.int .i32), (.int .i32), (.ptr (.const_ (.int .u8))), (.int .i32), (.ptr .void)] false)), ("debug_arg", (.ptr .void)), ("hostname", (.ptr (.int .i8))), ("status_type", (.int .i32)), ("scts", (.ptr (.int .u8))), ("scts_len", (.typedef "uint16_t" (.typedef "__uint16_t" (.int .u16)))), ("ocsp", (.anonStruct [("ids", (.ptr (.structTy "stack_st_OCSP_RESPID"))), ("exts", (.ptr (.typedef "X509_EXTENSIONS" (.structTy "stack_st_X509_EXTENSION")))), ("resp", (.ptr (.int .u8))), ("resp_len", (.typedef "size_t" (.int .u64))), ("resp_ex", (.ptr (.structTy "stack_st_OCSP_RESPONSE")))])), ("extra_tickets_expected", (.int .i32)), ("peer_ecpointformats_len", (.typedef "size_t" (.int .u64))), ("peer_ecpointformats", (.ptr (.int .u8))), ("supportedgroups_len", (.typedef "size_t" (.int .u64))), ("supportedgroups", (.ptr (.typedef "uint16_t" (.typedef "__uint16_t" (.int .u16))))), ("peer_supportedgroups_len", (.typedef "size_t" (.int .u64))), ("peer_supportedgroups", (.ptr (.typedef "uint16_t" (.typedef "__uint16_t" (.int .u16))))), ("keyshares_len", (.typedef "size_t" (.int .u64))), ("keyshares", (.ptr (.typedef "uint16_t" (.typedef "__uint16_t" (.int .u16))))), ("tuples_len", (.typedef "size_t" (.int .u64))), ("tuples", (.ptr (.typedef "size_t" (.int .u64)))), ("session_ticket", (.ptr (.typedef "TLS_SESSION_TICKET_EXT" (.structTy "tls_session_ticket_ext_st")))), ("session_ticket_cb", (.typedef "tls_session_ticket_ext_cb_fn" (.fnPtr (.int .i32) [(.ptr (.typedef "SSL" (.structTy "ssl_st"))), (.ptr (.const_ (.int .u8))), (.int .i32), (.ptr .void)] false))), ("session_ticket_cb_arg", (.ptr .void)), ("session_secret_cb", (.typedef "tls_session_secret_cb_fn" (.fnPtr (.int .i32) [(.ptr (.typedef "SSL" (.structTy "ssl_st"))), (.ptr .void), (.ptr (.int .i32)), (.ptr (.structTy "stack_st_SSL_CIPHER")), (.ptr (.ptr (.const_ (.typedef "SSL_CIPHER" (.structTy "ssl_cipher_st"))))), (.ptr .void)] false))), ("session_secret_cb_arg", (.ptr .void)), ("alpn", (.ptr (.int .u8))), ("alpn_len", (.typedef "size_t" (.int .u64))), ("npn", (.ptr (.int .u8))), ("npn_len", (.typedef "size_t" (.int .u64))), ("psk_kex_mode", (.int .i32)), ("early_data", (.int .i32)), ("tls13_cookie", (.ptr (.int .u8))), ("tls13_cookie_len", (.typedef "size_t" (.int .u64))), ("max_fragment_len_mode", (.typedef "uint8_t" (.typedef "__uint8_t" (.int .u8)))), ("tick_identity", (.int .i32)), ("tick_age_ms", (.typedef "uint32_t" (.typedef "__uint32_t" (.int .u32)))), ("early_data_session", (.ptr (.typedef "SSL_SESSION" (.structTy "ssl_session_st")))), ("compress_certificate_from_peer", (.array (.int .i32) (some 4))), ("client_cert_type", (.typedef "uint8_t" (.typedef "__uint8_t" (.int .u8)))), ("client_cert_type_ctos", (.typedef "uint8_t" (.typedef "__uint8_t" (.int .u8)))), ("server_cert_type", (.typedef "uint8_t" (.typedef "__uint8_t" (.int .u8)))), ("server_cert_type_ctos", (.typedef "uint8_t" (.typedef "__uint8_t" (.int .u8)))), ("ech", (.typedef "OSSL_ECH_CONN" (.structTy "ossl_ech_conn_st"))), ("grease_seed", (.array (.typedef "uint8_t" (.typedef "__uint8_t" (.int .u8))) (some 6))), ("grease_seeded", .bool), ("status_expected", .bool), ("ticket_expected", .bool), ("use_etm", .bool), ("early_data_ok", .bool), ("early_data_suppressed", .bool), ("tick_age_checked", .bool), ("tick_age_ok", .bool), ("psk_resumption_offered", .bool), ("early_secret_derived", .bool), ("early_exporter_ready", .bool), ("cookieok", .bool), ("compress_certificate_sent", .bool)]) "cookieok" = some (801, .bool)) :
    PCMBodyValid prog cfg ext n "dtls_listener_conn_ready" OpenSSL.Ssl.D1Lib.sourceTU_fn_dtls_listener_conn_ready (dtls_listener_conn_ready_inferred_spec prog.tags) := by
  pcm_enter
  rcases _g with ⟨b0, o0, b1, o1, b2, o2, q, v0, v4, v1, v3⟩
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

/-- `ossl_dtls_get0_listener`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
The postcondition says that the result is canonical and hands the footprint back: a cell
that is only read as it was, any other cell without its value. -/
def ossl_dtls_get0_listener_inferred_spec (tags : TypeEnv) : PCMFnSpec where
  paramTys := OpenSSL.Ssl.D1Lib.sourceTU_fn_ossl_dtls_get0_listener.params.map (·.ty)
  retTy := OpenSSL.Ssl.D1Lib.sourceTU_fn_ossl_dtls_get0_listener.retTy
  ghost := BlockId × Nat × Frac × BitVec 32
  pre := fun g args =>
    ⌜args = [.ptr g.1 (Int64.ofInt (g.2.1 : Int))] ∧ g.2.1 < ptrDiffLimit⌝ ∗
    PointsTo tags g.1 (g.2.1 + 0) g.2.2.1 (.int .i32) (.int .i32 g.2.2.2)
  post := fun g _ rv =>
    ⌜PCMRetCanon OpenSSL.Ssl.D1Lib.sourceTU_fn_ossl_dtls_get0_listener.retTy rv⌝ ∗
    PointsTo tags g.1 (g.2.1 + 0) g.2.2.1 (.int .i32) (.int .i32 g.2.2.2)

theorem ossl_dtls_get0_listener_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat}
    (hfl0 : fieldLayout? prog.tags (.structTy "ssl_st") "type" = some (0, (.int .i32))) :
    PCMBodyValid prog cfg ext n "ossl_dtls_get0_listener" OpenSSL.Ssl.D1Lib.sourceTU_fn_ossl_dtls_get0_listener (ossl_dtls_get0_listener_inferred_spec prog.tags) := by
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

/-- `ossl_dtls_listener_get_net_rbio`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
The postcondition says that the result is canonical and hands the footprint back: a cell
that is only read as it was, any other cell without its value. -/
def ossl_dtls_listener_get_net_rbio_inferred_spec (tags : TypeEnv) : PCMFnSpec where
  paramTys := OpenSSL.Ssl.D1Lib.sourceTU_fn_ossl_dtls_listener_get_net_rbio.params.map (·.ty)
  retTy := OpenSSL.Ssl.D1Lib.sourceTU_fn_ossl_dtls_listener_get_net_rbio.retTy
  ghost := BlockId × Nat × Frac × BitVec 32 × Val
  pre := fun g args =>
    ⌜args = [.ptr g.1 (Int64.ofInt (g.2.1 : Int))] ∧ g.2.1 + 80 < ptrDiffLimit⌝ ∗
    PointsTo tags g.1 (g.2.1 + 0) g.2.2.1 (.int .i32) (.int .i32 g.2.2.2.1) ∗
    PointsTo tags g.1 (g.2.1 + 80) g.2.2.1 (.ptr (.typedef "BIO" (.structTy "bio_st"))) g.2.2.2.2
  post := fun g _ rv =>
    ⌜PCMRetCanon OpenSSL.Ssl.D1Lib.sourceTU_fn_ossl_dtls_listener_get_net_rbio.retTy rv⌝ ∗
    PointsTo tags g.1 (g.2.1 + 0) g.2.2.1 (.int .i32) (.int .i32 g.2.2.2.1) ∗
    PointsTo tags g.1 (g.2.1 + 80) g.2.2.1 (.ptr (.typedef "BIO" (.structTy "bio_st"))) g.2.2.2.2

theorem ossl_dtls_listener_get_net_rbio_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat}
    (hfl0 : fieldLayout? prog.tags (.structTy "ssl_st") "type" = some (0, (.int .i32)))
    (hfl1 : fieldLayout? prog.tags (.structTy "dtls_listener_st") "net_rbio" = some (80, (.ptr (.typedef "BIO" (.structTy "bio_st"))))) :
    PCMBodyValid prog cfg ext n "ossl_dtls_listener_get_net_rbio" OpenSSL.Ssl.D1Lib.sourceTU_fn_ossl_dtls_listener_get_net_rbio (ossl_dtls_listener_get_net_rbio_inferred_spec prog.tags) := by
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

/-- `ossl_dtls_listener_get_net_wbio`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
The postcondition says that the result is canonical and hands the footprint back: a cell
that is only read as it was, any other cell without its value. -/
def ossl_dtls_listener_get_net_wbio_inferred_spec (tags : TypeEnv) : PCMFnSpec where
  paramTys := OpenSSL.Ssl.D1Lib.sourceTU_fn_ossl_dtls_listener_get_net_wbio.params.map (·.ty)
  retTy := OpenSSL.Ssl.D1Lib.sourceTU_fn_ossl_dtls_listener_get_net_wbio.retTy
  ghost := BlockId × Nat × Frac × BitVec 32 × Val
  pre := fun g args =>
    ⌜args = [.ptr g.1 (Int64.ofInt (g.2.1 : Int))] ∧ g.2.1 + 88 < ptrDiffLimit⌝ ∗
    PointsTo tags g.1 (g.2.1 + 0) g.2.2.1 (.int .i32) (.int .i32 g.2.2.2.1) ∗
    PointsTo tags g.1 (g.2.1 + 88) g.2.2.1 (.ptr (.typedef "BIO" (.structTy "bio_st"))) g.2.2.2.2
  post := fun g _ rv =>
    ⌜PCMRetCanon OpenSSL.Ssl.D1Lib.sourceTU_fn_ossl_dtls_listener_get_net_wbio.retTy rv⌝ ∗
    PointsTo tags g.1 (g.2.1 + 0) g.2.2.1 (.int .i32) (.int .i32 g.2.2.2.1) ∗
    PointsTo tags g.1 (g.2.1 + 88) g.2.2.1 (.ptr (.typedef "BIO" (.structTy "bio_st"))) g.2.2.2.2

theorem ossl_dtls_listener_get_net_wbio_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat}
    (hfl0 : fieldLayout? prog.tags (.structTy "ssl_st") "type" = some (0, (.int .i32)))
    (hfl1 : fieldLayout? prog.tags (.structTy "dtls_listener_st") "net_wbio" = some (88, (.ptr (.typedef "BIO" (.structTy "bio_st"))))) :
    PCMBodyValid prog cfg ext n "ossl_dtls_listener_get_net_wbio" OpenSSL.Ssl.D1Lib.sourceTU_fn_ossl_dtls_listener_get_net_wbio (ossl_dtls_listener_get_net_wbio_inferred_spec prog.tags) := by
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

/-- `ossl_dtls_listener_set_override_now_cb`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
The postcondition says that the result is canonical and hands the footprint back: a cell
that is only read as it was, any other cell without its value. -/
def ossl_dtls_listener_set_override_now_cb_inferred_spec (tags : TypeEnv) : PCMFnSpec where
  paramTys := OpenSSL.Ssl.D1Lib.sourceTU_fn_ossl_dtls_listener_set_override_now_cb.params.map (·.ty)
  retTy := OpenSSL.Ssl.D1Lib.sourceTU_fn_ossl_dtls_listener_set_override_now_cb.retTy
  ghost := BlockId × Nat × Val × BlockId × Nat × Frac × BitVec 32
  pre := fun g args =>
    ⌜args = [.ptr g.1 (Int64.ofInt (g.2.1 : Int)), g.2.2.1, .ptr g.2.2.2.1 (Int64.ofInt (g.2.2.2.2.1 : Int))] ∧ g.2.1 + 160 < ptrDiffLimit ∧ g.2.2.2.2.1 < ptrDiffLimit⌝ ∗
    PointsTo tags g.1 (g.2.1 + 0) g.2.2.2.2.2.1 (.int .i32) (.int .i32 g.2.2.2.2.2.2) ∗
    PointsToAny tags g.1 (g.2.1 + 152) (.fnPtr (.typedef "OSSL_TIME" (.anonStruct [("t", (.typedef "uint64_t" (.typedef "__uint64_t" (.int .u64))))])) [(.ptr .void)] false) ∗
    PointsToAny tags g.1 (g.2.1 + 160) (.ptr .void)
  post := fun g _ rv =>
    ⌜PCMRetCanon OpenSSL.Ssl.D1Lib.sourceTU_fn_ossl_dtls_listener_set_override_now_cb.retTy rv⌝ ∗
    PointsTo tags g.1 (g.2.1 + 0) g.2.2.2.2.2.1 (.int .i32) (.int .i32 g.2.2.2.2.2.2) ∗
    PointsToAny tags g.1 (g.2.1 + 152) (.fnPtr (.typedef "OSSL_TIME" (.anonStruct [("t", (.typedef "uint64_t" (.typedef "__uint64_t" (.int .u64))))])) [(.ptr .void)] false) ∗
    PointsToAny tags g.1 (g.2.1 + 160) (.ptr .void)

theorem ossl_dtls_listener_set_override_now_cb_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat}
    (hfl0 : fieldLayout? prog.tags (.structTy "ssl_st") "type" = some (0, (.int .i32)))
    (hfl1 : fieldLayout? prog.tags (.structTy "dtls_listener_st") "now_cb" = some (152, (.fnPtr (.typedef "OSSL_TIME" (.anonStruct [("t", (.typedef "uint64_t" (.typedef "__uint64_t" (.int .u64))))])) [(.ptr .void)] false)))
    (hfl2 : fieldLayout? prog.tags (.structTy "dtls_listener_st") "now_cb_arg" = some (160, (.ptr .void))) :
    PCMBodyValid prog cfg ext n "ossl_dtls_listener_set_override_now_cb" OpenSSL.Ssl.D1Lib.sourceTU_fn_ossl_dtls_listener_set_override_now_cb (ossl_dtls_listener_set_override_now_cb_inferred_spec prog.tags) := by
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

/-- `ossl_list_record_number_head`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
The postcondition says that the result is canonical and hands the footprint back: a cell
that is only read as it was, any other cell without its value. -/
def ossl_list_record_number_head_inferred_spec (tags : TypeEnv) : PCMFnSpec where
  paramTys := OpenSSL.Ssl.D1Lib.sourceTU_fn_ossl_list_record_number_head.params.map (·.ty)
  retTy := OpenSSL.Ssl.D1Lib.sourceTU_fn_ossl_list_record_number_head.retTy
  ghost := BlockId × Nat × Frac × Val
  pre := fun g args =>
    ⌜args = [.ptr g.1 (Int64.ofInt (g.2.1 : Int))] ∧ g.2.1 < ptrDiffLimit⌝ ∗
    PointsTo tags g.1 (g.2.1 + 0) g.2.2.1 (.ptr (.typedef "DTLS1_RECORD_NUMBER" (.structTy "dtls1_record_number_st"))) g.2.2.2
  post := fun g _ rv =>
    ⌜PCMRetCanon OpenSSL.Ssl.D1Lib.sourceTU_fn_ossl_list_record_number_head.retTy rv⌝ ∗
    PointsTo tags g.1 (g.2.1 + 0) g.2.2.1 (.ptr (.typedef "DTLS1_RECORD_NUMBER" (.structTy "dtls1_record_number_st"))) g.2.2.2

theorem ossl_list_record_number_head_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat}
    (hfl0 : fieldLayout? prog.tags (.structTy "ossl_list_st_record_number") "alpha" = some (0, (.ptr (.typedef "DTLS1_RECORD_NUMBER" (.structTy "dtls1_record_number_st"))))) :
    PCMBodyValid prog cfg ext n "ossl_list_record_number_head" OpenSSL.Ssl.D1Lib.sourceTU_fn_ossl_list_record_number_head (ossl_list_record_number_head_inferred_spec prog.tags) := by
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

/-- `ossl_list_record_number_is_empty`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
The postcondition says that the result is canonical and hands the footprint back: a cell
that is only read as it was, any other cell without its value. -/
def ossl_list_record_number_is_empty_inferred_spec (tags : TypeEnv) : PCMFnSpec where
  paramTys := OpenSSL.Ssl.D1Lib.sourceTU_fn_ossl_list_record_number_is_empty.params.map (·.ty)
  retTy := OpenSSL.Ssl.D1Lib.sourceTU_fn_ossl_list_record_number_is_empty.retTy
  ghost := BlockId × Nat × Frac × BitVec 64
  pre := fun g args =>
    ⌜args = [.ptr g.1 (Int64.ofInt (g.2.1 : Int))] ∧ g.2.1 + 16 < ptrDiffLimit⌝ ∗
    PointsTo tags g.1 (g.2.1 + 16) g.2.2.1 (.typedef "size_t" (.int .u64)) (.int .u64 g.2.2.2)
  post := fun g _ rv =>
    ⌜PCMRetCanon OpenSSL.Ssl.D1Lib.sourceTU_fn_ossl_list_record_number_is_empty.retTy rv⌝ ∗
    PointsTo tags g.1 (g.2.1 + 16) g.2.2.1 (.typedef "size_t" (.int .u64)) (.int .u64 g.2.2.2)

theorem ossl_list_record_number_is_empty_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat}
    (hfl0 : fieldLayout? prog.tags (.structTy "ossl_list_st_record_number") "num_elems" = some (16, (.typedef "size_t" (.int .u64)))) :
    PCMBodyValid prog cfg ext n "ossl_list_record_number_is_empty" OpenSSL.Ssl.D1Lib.sourceTU_fn_ossl_list_record_number_is_empty (ossl_list_record_number_is_empty_inferred_spec prog.tags) := by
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

/-- `ossl_list_record_number_next`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
The postcondition says that the result is canonical and hands the footprint back: a cell
that is only read as it was, any other cell without its value. -/
def ossl_list_record_number_next_inferred_spec (tags : TypeEnv) : PCMFnSpec where
  paramTys := OpenSSL.Ssl.D1Lib.sourceTU_fn_ossl_list_record_number_next.params.map (·.ty)
  retTy := OpenSSL.Ssl.D1Lib.sourceTU_fn_ossl_list_record_number_next.retTy
  ghost := BlockId × Nat × Frac × Val
  pre := fun g args =>
    ⌜args = [.ptr g.1 (Int64.ofInt (g.2.1 : Int))] ∧ g.2.1 + 32 < ptrDiffLimit⌝ ∗
    PointsTo tags g.1 (g.2.1 + 32) g.2.2.1 (.ptr (.typedef "DTLS1_RECORD_NUMBER" (.structTy "dtls1_record_number_st"))) g.2.2.2
  post := fun g _ rv =>
    ⌜PCMRetCanon OpenSSL.Ssl.D1Lib.sourceTU_fn_ossl_list_record_number_next.retTy rv⌝ ∗
    PointsTo tags g.1 (g.2.1 + 32) g.2.2.1 (.ptr (.typedef "DTLS1_RECORD_NUMBER" (.structTy "dtls1_record_number_st"))) g.2.2.2

theorem ossl_list_record_number_next_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat}
    (hfl0 : fieldLayout? prog.tags (.structTy "dtls1_record_number_st") "ossl_list_record_number" = some (32, (.anonStruct [("next", (.ptr (.typedef "DTLS1_RECORD_NUMBER" (.structTy "dtls1_record_number_st")))), ("prev", (.ptr (.typedef "DTLS1_RECORD_NUMBER" (.structTy "dtls1_record_number_st"))))])))
    (hfl1 : fieldLayout? prog.tags (.anonStruct [("next", (.ptr (.typedef "DTLS1_RECORD_NUMBER" (.structTy "dtls1_record_number_st")))), ("prev", (.ptr (.typedef "DTLS1_RECORD_NUMBER" (.structTy "dtls1_record_number_st"))))]) "next" = some (0, (.ptr (.typedef "DTLS1_RECORD_NUMBER" (.structTy "dtls1_record_number_st"))))) :
    PCMBodyValid prog cfg ext n "ossl_list_record_number_next" OpenSSL.Ssl.D1Lib.sourceTU_fn_ossl_list_record_number_next (ossl_list_record_number_next_inferred_spec prog.tags) := by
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

/-- `ossl_list_urxe_is_empty`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
The postcondition says that the result is canonical and hands the footprint back: a cell
that is only read as it was, any other cell without its value. -/
def ossl_list_urxe_is_empty_inferred_spec (tags : TypeEnv) : PCMFnSpec where
  paramTys := OpenSSL.Ssl.D1Lib.sourceTU_fn_ossl_list_urxe_is_empty.params.map (·.ty)
  retTy := OpenSSL.Ssl.D1Lib.sourceTU_fn_ossl_list_urxe_is_empty.retTy
  ghost := BlockId × Nat × Frac × BitVec 64
  pre := fun g args =>
    ⌜args = [.ptr g.1 (Int64.ofInt (g.2.1 : Int))] ∧ g.2.1 + 16 < ptrDiffLimit⌝ ∗
    PointsTo tags g.1 (g.2.1 + 16) g.2.2.1 (.typedef "size_t" (.int .u64)) (.int .u64 g.2.2.2)
  post := fun g _ rv =>
    ⌜PCMRetCanon OpenSSL.Ssl.D1Lib.sourceTU_fn_ossl_list_urxe_is_empty.retTy rv⌝ ∗
    PointsTo tags g.1 (g.2.1 + 16) g.2.2.1 (.typedef "size_t" (.int .u64)) (.int .u64 g.2.2.2)

theorem ossl_list_urxe_is_empty_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat}
    (hfl0 : fieldLayout? prog.tags (.structTy "ossl_list_st_urxe") "num_elems" = some (16, (.typedef "size_t" (.int .u64)))) :
    PCMBodyValid prog cfg ext n "ossl_list_urxe_is_empty" OpenSSL.Ssl.D1Lib.sourceTU_fn_ossl_list_urxe_is_empty (ossl_list_urxe_is_empty_inferred_spec prog.tags) := by
  pcm_enter
  rcases _g with ⟨b0, o0, q, v0⟩
  have ⟨⟨heq, _hlim0⟩, _hSt⟩ := _hSt.elim_pure_sep_right
  dsimp only at heq _hSt _hlim0
  injection heq with _ha0 _
  subst _ha0
  pcm_run

end

end OpenSSL.Proof.Inferred.SslD1Lib
