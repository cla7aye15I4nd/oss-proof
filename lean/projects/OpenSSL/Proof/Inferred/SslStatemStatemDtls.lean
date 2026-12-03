import OpenSSL.Code.ssl.statem.«statem_dtls.c»
import SepLogic.PCM.AutoSegment

/-!
# `ssl/statem/statem_dtls.c`: bodies proved under an inferred footprint

`dtls13_server_waiting_for_client_flight`, `dtls1_max_handshake_message_len`,
`dtls1_undo_fragment_header_room`, `dtls_ccs_expected`, `dtls_msg_needs_ack`,
`ossl_list_record_number_num`.

Each specification and proof below is the output of `pcm_infer_fn` (`SepLogic.PCM.AutoInfer`)
on the function, as printed. The specification owns the cells the body touches and assumes
every pointer it dereferences valid and the cells disjoint, as its docstring says; the struct
layouts it uses are hypotheses. The proof is `pcm_run`.

These theorems are statements about the bodies in the PCM logic and are not conjuncts of the
project's safety goal (`OpenSSL/Safety.lean`).
-/

set_option maxRecDepth 100000
set_option maxHeartbeats 2000000

namespace OpenSSL.Proof.Inferred.SslStatemStatemDtls

section

open C99 Machine C99.Sem C99.Spec C99.Proof C99.Logic SepLogic SepLogic.PCM

/-- `dtls13_server_waiting_for_client_flight`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
The postcondition is weak: it says only that the result is canonical and does not hand the
footprint back. -/
def dtls13_server_waiting_for_client_flight_inferred_spec (_tags : TypeEnv) : PCMFnSpec where
  paramTys := OpenSSL.SslStatem.StatemDtls.sourceTU_fn_dtls13_server_waiting_for_client_flight.params.map (·.ty)
  retTy := OpenSSL.SslStatem.StatemDtls.sourceTU_fn_dtls13_server_waiting_for_client_flight.retTy
  ghost := BitVec 32
  pre := fun g args =>
    ⌜args = [.int .u32 g]⌝
  post := fun _ _ rv => ⌜PCMRetCanon OpenSSL.SslStatem.StatemDtls.sourceTU_fn_dtls13_server_waiting_for_client_flight.retTy rv⌝

theorem dtls13_server_waiting_for_client_flight_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat}
    (hen0 : enumConst? prog.tags "TLS_ST_EARLY_DATA" = some 50)
    (hgl0 : (prog.fnStatics "dtls13_server_waiting_for_client_flight" ++ prog.globalEnv).lookup "TLS_ST_EARLY_DATA" = none)
    (hen1 : enumConst? prog.tags "TLS_ST_SR_CERT" = some 30)
    (hgl1 : (prog.fnStatics "dtls13_server_waiting_for_client_flight" ++ prog.globalEnv).lookup "TLS_ST_SR_CERT" = none)
    (hen2 : enumConst? prog.tags "TLS_ST_SR_COMP_CERT" = some 31)
    (hgl2 : (prog.fnStatics "dtls13_server_waiting_for_client_flight" ++ prog.globalEnv).lookup "TLS_ST_SR_COMP_CERT" = none)
    (hen3 : enumConst? prog.tags "TLS_ST_SR_CERT_VRFY" = some 33)
    (hgl3 : (prog.fnStatics "dtls13_server_waiting_for_client_flight" ++ prog.globalEnv).lookup "TLS_ST_SR_CERT_VRFY" = none) :
    PCMBodyValid prog cfg ext n "dtls13_server_waiting_for_client_flight" OpenSSL.SslStatem.StatemDtls.sourceTU_fn_dtls13_server_waiting_for_client_flight (dtls13_server_waiting_for_client_flight_inferred_spec prog.tags) := by
  pcm_enter
  pcm_run

end

section

open C99 Machine C99.Sem C99.Spec C99.Proof C99.Logic SepLogic SepLogic.PCM

/-- `dtls1_max_handshake_message_len`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
The postcondition says that the result is canonical and hands the footprint back: a cell
that is only read as it was, any other cell without its value. -/
def dtls1_max_handshake_message_len_inferred_spec (tags : TypeEnv) : PCMFnSpec where
  paramTys := OpenSSL.SslStatem.StatemDtls.sourceTU_fn_dtls1_max_handshake_message_len.params.map (·.ty)
  retTy := OpenSSL.SslStatem.StatemDtls.sourceTU_fn_dtls1_max_handshake_message_len.retTy
  ghost := BlockId × Nat × Frac × BitVec 64
  pre := fun g args =>
    ⌜args = [.ptr g.1 (Int64.ofInt (g.2.1 : Int))] ∧ g.2.1 + 2584 < ptrDiffLimit⌝ ∗
    PointsTo tags g.1 (g.2.1 + 2584) g.2.2.1 (.typedef "size_t" (.int .u64)) (.int .u64 g.2.2.2)
  post := fun g _ rv =>
    ⌜PCMRetCanon OpenSSL.SslStatem.StatemDtls.sourceTU_fn_dtls1_max_handshake_message_len.retTy rv⌝ ∗
    PointsTo tags g.1 (g.2.1 + 2584) g.2.2.1 (.typedef "size_t" (.int .u64)) (.int .u64 g.2.2.2)

theorem dtls1_max_handshake_message_len_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat}
    (hfl0 : fieldLayout? prog.tags (.structTy "ssl_connection_st") "max_cert_list" = some (2584, (.typedef "size_t" (.int .u64)))) :
    PCMBodyValid prog cfg ext n "dtls1_max_handshake_message_len" OpenSSL.SslStatem.StatemDtls.sourceTU_fn_dtls1_max_handshake_message_len (dtls1_max_handshake_message_len_inferred_spec prog.tags) := by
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

/-- `dtls1_undo_fragment_header_room`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
The postcondition says that the result is canonical and hands the footprint back: a cell
that is only read as it was, any other cell without its value. -/
def dtls1_undo_fragment_header_room_inferred_spec (tags : TypeEnv) : PCMFnSpec where
  paramTys := OpenSSL.SslStatem.StatemDtls.sourceTU_fn_dtls1_undo_fragment_header_room.params.map (·.ty)
  retTy := OpenSSL.SslStatem.StatemDtls.sourceTU_fn_dtls1_undo_fragment_header_room.retTy
  ghost := BlockId × Nat × BlockId × Nat × BitVec 64 × BitVec 64 × BitVec 64
  pre := fun g args =>
    ⌜args = [.ptr g.1 (Int64.ofInt (g.2.1 : Int)), .ptr g.2.2.1 (Int64.ofInt (g.2.2.2.1 : Int))] ∧ g.2.1 + 288 < ptrDiffLimit ∧ g.2.2.2.1 < ptrDiffLimit⌝ ∗
    PointsToRW tags g.1 (g.2.1 + 280) (.typedef "size_t" (.int .u64)) (.int .u64 g.2.2.2.2.1) ∗
    PointsToRW tags g.1 (g.2.1 + 288) (.typedef "size_t" (.int .u64)) (.int .u64 g.2.2.2.2.2.1) ∗
    PointsToRW tags g.2.2.1 (g.2.2.2.1 + 0) (.typedef "size_t" (.int .u64)) (.int .u64 g.2.2.2.2.2.2)
  post := fun g _ rv =>
    ⌜PCMRetCanon OpenSSL.SslStatem.StatemDtls.sourceTU_fn_dtls1_undo_fragment_header_room.retTy rv⌝ ∗
    PointsToAny tags g.1 (g.2.1 + 280) (.typedef "size_t" (.int .u64)) ∗
    PointsToAny tags g.1 (g.2.1 + 288) (.typedef "size_t" (.int .u64)) ∗
    PointsToAny tags g.2.2.1 (g.2.2.2.1 + 0) (.typedef "size_t" (.int .u64))

theorem dtls1_undo_fragment_header_room_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat}
    (hfl0 : fieldLayout? prog.tags (.structTy "ssl_connection_st") "init_off" = some (288, (.typedef "size_t" (.int .u64))))
    (hfl1 : fieldLayout? prog.tags (.structTy "ssl_connection_st") "init_num" = some (280, (.typedef "size_t" (.int .u64)))) :
    PCMBodyValid prog cfg ext n "dtls1_undo_fragment_header_room" OpenSSL.SslStatem.StatemDtls.sourceTU_fn_dtls1_undo_fragment_header_room (dtls1_undo_fragment_header_room_inferred_spec prog.tags) := by
  pcm_enter
  rcases _g with ⟨b0, o0, b1, o1, v2, v1, v0⟩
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

/-- `dtls_ccs_expected`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
The postcondition says that the result is canonical and hands the footprint back: a cell
that is only read as it was, any other cell without its value. -/
def dtls_ccs_expected_inferred_spec (tags : TypeEnv) : PCMFnSpec where
  paramTys := OpenSSL.SslStatem.StatemDtls.sourceTU_fn_dtls_ccs_expected.params.map (·.ty)
  retTy := OpenSSL.SslStatem.StatemDtls.sourceTU_fn_dtls_ccs_expected.retTy
  ghost := BlockId × Nat × BlockId × Nat × Frac × BitVec 32 × BitVec 32 × BitVec 32 × BitVec 32 × BitVec 8 × Val × Val
  pre := fun g args =>
    ⌜args = [.ptr g.1 (Int64.ofInt (g.2.1 : Int))] ∧ g.2.1 + 3416 < ptrDiffLimit ∧ g.2.2.2.1 + 704 < ptrDiffLimit ∧ g.2.2.2.2.2.2.2.2.2.1.toNat ≤ 1⌝ ∗
    PointsTo tags g.1 (g.2.1 + 120) g.2.2.2.2.1 (.int .i32) (.int .i32 g.2.2.2.2.2.1) ∗
    PointsTo tags g.1 (g.2.1 + 172) g.2.2.2.2.1 (.typedef "OSSL_HANDSHAKE_STATE" (.int .u32)) (.int .u32 g.2.2.2.2.2.2.1) ∗
    PointsTo tags g.1 (g.2.1 + 212) g.2.2.2.2.1 (.int .u32) (.int .u32 g.2.2.2.2.2.2.2.1) ∗
    PointsTo tags g.1 (g.2.1 + 1368) g.2.2.2.2.1 (.int .i32) (.int .i32 g.2.2.2.2.2.2.2.2.1) ∗
    PointsTo tags g.1 (g.2.1 + 2384) g.2.2.2.2.1 (.ptr (.typedef "SSL_SESSION" (.structTy "ssl_session_st"))) (.ptr g.2.2.1 (Int64.ofInt (g.2.2.2.1 : Int))) ∗
    PointsTo tags g.1 (g.2.1 + 3416) g.2.2.2.2.1 (.int .u8) (.int .u8 g.2.2.2.2.2.2.2.2.2.1) ∗
    PointsTo tags g.2.2.1 (g.2.2.2.1 + 696) g.2.2.2.2.1 (.ptr (.typedef "EVP_PKEY" (.structTy "evp_pkey_st"))) g.2.2.2.2.2.2.2.2.2.2.1 ∗
    PointsTo tags g.2.2.1 (g.2.2.2.1 + 704) g.2.2.2.2.1 (.ptr (.typedef "X509" (.structTy "x509_st"))) g.2.2.2.2.2.2.2.2.2.2.2
  post := fun g _ rv =>
    ⌜PCMRetCanon OpenSSL.SslStatem.StatemDtls.sourceTU_fn_dtls_ccs_expected.retTy rv⌝ ∗
    PointsTo tags g.1 (g.2.1 + 120) g.2.2.2.2.1 (.int .i32) (.int .i32 g.2.2.2.2.2.1) ∗
    PointsTo tags g.1 (g.2.1 + 172) g.2.2.2.2.1 (.typedef "OSSL_HANDSHAKE_STATE" (.int .u32)) (.int .u32 g.2.2.2.2.2.2.1) ∗
    PointsTo tags g.1 (g.2.1 + 212) g.2.2.2.2.1 (.int .u32) (.int .u32 g.2.2.2.2.2.2.2.1) ∗
    PointsTo tags g.1 (g.2.1 + 1368) g.2.2.2.2.1 (.int .i32) (.int .i32 g.2.2.2.2.2.2.2.2.1) ∗
    PointsTo tags g.1 (g.2.1 + 2384) g.2.2.2.2.1 (.ptr (.typedef "SSL_SESSION" (.structTy "ssl_session_st"))) (.ptr g.2.2.1 (Int64.ofInt (g.2.2.2.1 : Int))) ∗
    PointsTo tags g.1 (g.2.1 + 3416) g.2.2.2.2.1 (.int .u8) (.int .u8 g.2.2.2.2.2.2.2.2.2.1) ∗
    PointsTo tags g.2.2.1 (g.2.2.2.1 + 696) g.2.2.2.2.1 (.ptr (.typedef "EVP_PKEY" (.structTy "evp_pkey_st"))) g.2.2.2.2.2.2.2.2.2.2.1 ∗
    PointsTo tags g.2.2.1 (g.2.2.2.1 + 704) g.2.2.2.2.1 (.ptr (.typedef "X509" (.structTy "x509_st"))) g.2.2.2.2.2.2.2.2.2.2.2

theorem dtls_ccs_expected_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat}
    (hfl0 : fieldLayout? prog.tags (.structTy "ssl_connection_st") "statem" = some (152, (.typedef "OSSL_STATEM" (.structTy "ossl_statem_st"))))
    (hfl1 : fieldLayout? prog.tags (.structTy "ossl_statem_st") "hand_state" = some (20, (.typedef "OSSL_HANDSHAKE_STATE" (.int .u32))))
    (hfl2 : fieldLayout? prog.tags (.structTy "ssl_connection_st") "server" = some (120, (.int .i32)))
    (hfl3 : fieldLayout? prog.tags (.structTy "ssl_connection_st") "session" = some (2384, (.ptr (.typedef "SSL_SESSION" (.structTy "ssl_session_st")))))
    (hfl4 : fieldLayout? prog.tags (.structTy "ssl_session_st") "peer" = some (704, (.ptr (.typedef "X509" (.structTy "x509_st")))))
    (hfl5 : fieldLayout? prog.tags (.structTy "ssl_session_st") "peer_rpk" = some (696, (.ptr (.typedef "EVP_PKEY" (.structTy "evp_pkey_st")))))
    (hfl6 : fieldLayout? prog.tags (.structTy "ossl_statem_st") "no_cert_verify" = some (60, (.int .u32)))
    (hfl7 : fieldLayout? prog.tags (.structTy "ssl_connection_st") "hit" = some (1368, (.int .i32)))
    (hfl8 : fieldLayout? prog.tags (.structTy "ssl_connection_st") "ext" = some (2624, (.anonStruct [("extflags", (.array (.typedef "uint8_t" (.typedef "__uint8_t" (.int .u8))) (some 32))), ("debug_cb", (.fnPtr .void [(.ptr (.typedef "SSL" (.structTy "ssl_st"))), (.int .i32), (.int .i32), (.ptr (.const_ (.int .u8))), (.int .i32), (.ptr .void)] false)), ("debug_arg", (.ptr .void)), ("hostname", (.ptr (.int .i8))), ("status_type", (.int .i32)), ("scts", (.ptr (.int .u8))), ("scts_len", (.typedef "uint16_t" (.typedef "__uint16_t" (.int .u16)))), ("ocsp", (.anonStruct [("ids", (.ptr (.structTy "stack_st_OCSP_RESPID"))), ("exts", (.ptr (.typedef "X509_EXTENSIONS" (.structTy "stack_st_X509_EXTENSION")))), ("resp", (.ptr (.int .u8))), ("resp_len", (.typedef "size_t" (.int .u64))), ("resp_ex", (.ptr (.structTy "stack_st_OCSP_RESPONSE")))])), ("extra_tickets_expected", (.int .i32)), ("peer_ecpointformats_len", (.typedef "size_t" (.int .u64))), ("peer_ecpointformats", (.ptr (.int .u8))), ("supportedgroups_len", (.typedef "size_t" (.int .u64))), ("supportedgroups", (.ptr (.typedef "uint16_t" (.typedef "__uint16_t" (.int .u16))))), ("peer_supportedgroups_len", (.typedef "size_t" (.int .u64))), ("peer_supportedgroups", (.ptr (.typedef "uint16_t" (.typedef "__uint16_t" (.int .u16))))), ("keyshares_len", (.typedef "size_t" (.int .u64))), ("keyshares", (.ptr (.typedef "uint16_t" (.typedef "__uint16_t" (.int .u16))))), ("tuples_len", (.typedef "size_t" (.int .u64))), ("tuples", (.ptr (.typedef "size_t" (.int .u64)))), ("session_ticket", (.ptr (.typedef "TLS_SESSION_TICKET_EXT" (.structTy "tls_session_ticket_ext_st")))), ("session_ticket_cb", (.typedef "tls_session_ticket_ext_cb_fn" (.fnPtr (.int .i32) [(.ptr (.typedef "SSL" (.structTy "ssl_st"))), (.ptr (.const_ (.int .u8))), (.int .i32), (.ptr .void)] false))), ("session_ticket_cb_arg", (.ptr .void)), ("session_secret_cb", (.typedef "tls_session_secret_cb_fn" (.fnPtr (.int .i32) [(.ptr (.typedef "SSL" (.structTy "ssl_st"))), (.ptr .void), (.ptr (.int .i32)), (.ptr (.structTy "stack_st_SSL_CIPHER")), (.ptr (.ptr (.const_ (.typedef "SSL_CIPHER" (.structTy "ssl_cipher_st"))))), (.ptr .void)] false))), ("session_secret_cb_arg", (.ptr .void)), ("alpn", (.ptr (.int .u8))), ("alpn_len", (.typedef "size_t" (.int .u64))), ("npn", (.ptr (.int .u8))), ("npn_len", (.typedef "size_t" (.int .u64))), ("psk_kex_mode", (.int .i32)), ("early_data", (.int .i32)), ("tls13_cookie", (.ptr (.int .u8))), ("tls13_cookie_len", (.typedef "size_t" (.int .u64))), ("max_fragment_len_mode", (.typedef "uint8_t" (.typedef "__uint8_t" (.int .u8)))), ("tick_identity", (.int .i32)), ("tick_age_ms", (.typedef "uint32_t" (.typedef "__uint32_t" (.int .u32)))), ("early_data_session", (.ptr (.typedef "SSL_SESSION" (.structTy "ssl_session_st")))), ("compress_certificate_from_peer", (.array (.int .i32) (some 4))), ("client_cert_type", (.typedef "uint8_t" (.typedef "__uint8_t" (.int .u8)))), ("client_cert_type_ctos", (.typedef "uint8_t" (.typedef "__uint8_t" (.int .u8)))), ("server_cert_type", (.typedef "uint8_t" (.typedef "__uint8_t" (.int .u8)))), ("server_cert_type_ctos", (.typedef "uint8_t" (.typedef "__uint8_t" (.int .u8)))), ("ech", (.typedef "OSSL_ECH_CONN" (.structTy "ossl_ech_conn_st"))), ("grease_seed", (.array (.typedef "uint8_t" (.typedef "__uint8_t" (.int .u8))) (some 6))), ("grease_seeded", .bool), ("status_expected", .bool), ("ticket_expected", .bool), ("use_etm", .bool), ("early_data_ok", .bool), ("early_data_suppressed", .bool), ("tick_age_checked", .bool), ("tick_age_ok", .bool), ("psk_resumption_offered", .bool), ("early_secret_derived", .bool), ("early_exporter_ready", .bool), ("cookieok", .bool), ("compress_certificate_sent", .bool)])))
    (hfl9 : fieldLayout? prog.tags (.anonStruct [("extflags", (.array (.typedef "uint8_t" (.typedef "__uint8_t" (.int .u8))) (some 32))), ("debug_cb", (.fnPtr .void [(.ptr (.typedef "SSL" (.structTy "ssl_st"))), (.int .i32), (.int .i32), (.ptr (.const_ (.int .u8))), (.int .i32), (.ptr .void)] false)), ("debug_arg", (.ptr .void)), ("hostname", (.ptr (.int .i8))), ("status_type", (.int .i32)), ("scts", (.ptr (.int .u8))), ("scts_len", (.typedef "uint16_t" (.typedef "__uint16_t" (.int .u16)))), ("ocsp", (.anonStruct [("ids", (.ptr (.structTy "stack_st_OCSP_RESPID"))), ("exts", (.ptr (.typedef "X509_EXTENSIONS" (.structTy "stack_st_X509_EXTENSION")))), ("resp", (.ptr (.int .u8))), ("resp_len", (.typedef "size_t" (.int .u64))), ("resp_ex", (.ptr (.structTy "stack_st_OCSP_RESPONSE")))])), ("extra_tickets_expected", (.int .i32)), ("peer_ecpointformats_len", (.typedef "size_t" (.int .u64))), ("peer_ecpointformats", (.ptr (.int .u8))), ("supportedgroups_len", (.typedef "size_t" (.int .u64))), ("supportedgroups", (.ptr (.typedef "uint16_t" (.typedef "__uint16_t" (.int .u16))))), ("peer_supportedgroups_len", (.typedef "size_t" (.int .u64))), ("peer_supportedgroups", (.ptr (.typedef "uint16_t" (.typedef "__uint16_t" (.int .u16))))), ("keyshares_len", (.typedef "size_t" (.int .u64))), ("keyshares", (.ptr (.typedef "uint16_t" (.typedef "__uint16_t" (.int .u16))))), ("tuples_len", (.typedef "size_t" (.int .u64))), ("tuples", (.ptr (.typedef "size_t" (.int .u64)))), ("session_ticket", (.ptr (.typedef "TLS_SESSION_TICKET_EXT" (.structTy "tls_session_ticket_ext_st")))), ("session_ticket_cb", (.typedef "tls_session_ticket_ext_cb_fn" (.fnPtr (.int .i32) [(.ptr (.typedef "SSL" (.structTy "ssl_st"))), (.ptr (.const_ (.int .u8))), (.int .i32), (.ptr .void)] false))), ("session_ticket_cb_arg", (.ptr .void)), ("session_secret_cb", (.typedef "tls_session_secret_cb_fn" (.fnPtr (.int .i32) [(.ptr (.typedef "SSL" (.structTy "ssl_st"))), (.ptr .void), (.ptr (.int .i32)), (.ptr (.structTy "stack_st_SSL_CIPHER")), (.ptr (.ptr (.const_ (.typedef "SSL_CIPHER" (.structTy "ssl_cipher_st"))))), (.ptr .void)] false))), ("session_secret_cb_arg", (.ptr .void)), ("alpn", (.ptr (.int .u8))), ("alpn_len", (.typedef "size_t" (.int .u64))), ("npn", (.ptr (.int .u8))), ("npn_len", (.typedef "size_t" (.int .u64))), ("psk_kex_mode", (.int .i32)), ("early_data", (.int .i32)), ("tls13_cookie", (.ptr (.int .u8))), ("tls13_cookie_len", (.typedef "size_t" (.int .u64))), ("max_fragment_len_mode", (.typedef "uint8_t" (.typedef "__uint8_t" (.int .u8)))), ("tick_identity", (.int .i32)), ("tick_age_ms", (.typedef "uint32_t" (.typedef "__uint32_t" (.int .u32)))), ("early_data_session", (.ptr (.typedef "SSL_SESSION" (.structTy "ssl_session_st")))), ("compress_certificate_from_peer", (.array (.int .i32) (some 4))), ("client_cert_type", (.typedef "uint8_t" (.typedef "__uint8_t" (.int .u8)))), ("client_cert_type_ctos", (.typedef "uint8_t" (.typedef "__uint8_t" (.int .u8)))), ("server_cert_type", (.typedef "uint8_t" (.typedef "__uint8_t" (.int .u8)))), ("server_cert_type_ctos", (.typedef "uint8_t" (.typedef "__uint8_t" (.int .u8)))), ("ech", (.typedef "OSSL_ECH_CONN" (.structTy "ossl_ech_conn_st"))), ("grease_seed", (.array (.typedef "uint8_t" (.typedef "__uint8_t" (.int .u8))) (some 6))), ("grease_seeded", .bool), ("status_expected", .bool), ("ticket_expected", .bool), ("use_etm", .bool), ("early_data_ok", .bool), ("early_data_suppressed", .bool), ("tick_age_checked", .bool), ("tick_age_ok", .bool), ("psk_resumption_offered", .bool), ("early_secret_derived", .bool), ("early_exporter_ready", .bool), ("cookieok", .bool), ("compress_certificate_sent", .bool)]) "ticket_expected" = some (792, .bool)) :
    PCMBodyValid prog cfg ext n "dtls_ccs_expected" OpenSSL.SslStatem.StatemDtls.sourceTU_fn_dtls_ccs_expected (dtls_ccs_expected_inferred_spec prog.tags) := by
  pcm_enter
  rcases _g with ⟨b0, o0, b1, o1, q, v1, v0, v5, v6, v7, v4, v3⟩
  have ⟨⟨heq, _hlim0, _hlim1, _hlim2⟩, _hSt⟩ := _hSt.elim_pure_sep_right
  dsimp only at heq _hSt _hlim0 _hlim1 _hlim2
  injection heq with _ha0 _
  subst _ha0
  pcm_run

end

section

open C99 Machine C99.Sem C99.Spec C99.Proof C99.Logic SepLogic SepLogic.PCM

/-- `dtls_msg_needs_ack`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
The postcondition is weak: it says only that the result is canonical and does not hand the
footprint back. -/
def dtls_msg_needs_ack_inferred_spec (_tags : TypeEnv) : PCMFnSpec where
  paramTys := OpenSSL.SslStatem.StatemDtls.sourceTU_fn_dtls_msg_needs_ack.params.map (·.ty)
  retTy := OpenSSL.SslStatem.StatemDtls.sourceTU_fn_dtls_msg_needs_ack.retTy
  ghost := BitVec 32 × BitVec 8
  pre := fun g args =>
    ⌜args = [.int .i32 g.1, .int .u8 g.2]⌝
  post := fun _ _ rv => ⌜PCMRetCanon OpenSSL.SslStatem.StatemDtls.sourceTU_fn_dtls_msg_needs_ack.retTy rv⌝

theorem dtls_msg_needs_ack_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat} :
    PCMBodyValid prog cfg ext n "dtls_msg_needs_ack" OpenSSL.SslStatem.StatemDtls.sourceTU_fn_dtls_msg_needs_ack (dtls_msg_needs_ack_inferred_spec prog.tags) := by
  pcm_enter
  pcm_run

end

section

open C99 Machine C99.Sem C99.Spec C99.Proof C99.Logic SepLogic SepLogic.PCM

/-- `ossl_list_record_number_num`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
The postcondition says that the result is canonical and hands the footprint back: a cell
that is only read as it was, any other cell without its value. -/
def ossl_list_record_number_num_inferred_spec (tags : TypeEnv) : PCMFnSpec where
  paramTys := OpenSSL.SslStatem.StatemDtls.sourceTU_fn_ossl_list_record_number_num.params.map (·.ty)
  retTy := OpenSSL.SslStatem.StatemDtls.sourceTU_fn_ossl_list_record_number_num.retTy
  ghost := BlockId × Nat × Frac × BitVec 64
  pre := fun g args =>
    ⌜args = [.ptr g.1 (Int64.ofInt (g.2.1 : Int))] ∧ g.2.1 + 16 < ptrDiffLimit⌝ ∗
    PointsTo tags g.1 (g.2.1 + 16) g.2.2.1 (.typedef "size_t" (.int .u64)) (.int .u64 g.2.2.2)
  post := fun g _ rv =>
    ⌜PCMRetCanon OpenSSL.SslStatem.StatemDtls.sourceTU_fn_ossl_list_record_number_num.retTy rv⌝ ∗
    PointsTo tags g.1 (g.2.1 + 16) g.2.2.1 (.typedef "size_t" (.int .u64)) (.int .u64 g.2.2.2)

theorem ossl_list_record_number_num_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat}
    (hfl0 : fieldLayout? prog.tags (.structTy "ossl_list_st_record_number") "num_elems" = some (16, (.typedef "size_t" (.int .u64)))) :
    PCMBodyValid prog cfg ext n "ossl_list_record_number_num" OpenSSL.SslStatem.StatemDtls.sourceTU_fn_ossl_list_record_number_num (ossl_list_record_number_num_inferred_spec prog.tags) := by
  pcm_enter
  rcases _g with ⟨b0, o0, q, v0⟩
  have ⟨⟨heq, _hlim0⟩, _hSt⟩ := _hSt.elim_pure_sep_right
  dsimp only at heq _hSt _hlim0
  injection heq with _ha0 _
  subst _ha0
  pcm_run

end

end OpenSSL.Proof.Inferred.SslStatemStatemDtls
