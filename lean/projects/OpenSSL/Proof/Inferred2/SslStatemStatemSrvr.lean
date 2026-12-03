import OpenSSL.Code.ssl.statem.«statem_srvr.c»
import OpenSSL.Proof.Inferred.SslStatemStatemSrvr
import SepLogic.PCM.AutoSegment

/-!
# `ssl/statem/statem_srvr.c`: bodies that call functions

`do_compressed_cert`, `ossl_statem_dtls_server_use_timer`.

Each specification and proof below is the output of `pcm_infer_fn` (`SepLogic.PCM.AutoInfer`)
on the function, as printed. Of a callee whose specification was inferred before
(`OpenSSL/Proof/Inferred/`) the theorem assumes that it meets that specification (`hcv…`), and
the body's precondition owns the cells that specification asks for. A callee without one is
handed a precondition (`PCMFnSpec.handed`): the theorem holds for every precondition `P…` of
it, assumes that the callee is safe under `P…` and returns a canonical result, and the body's
precondition owns `P…` at the arguments of each call, next to the cells the body touches
itself. In both cases the program is assumed to declare the callee with the type the theorem
names (`hcp…`). The proof is `pcm_run`.

These theorems are statements about the bodies in the PCM logic and are not conjuncts of the
project's safety goal (`OpenSSL/Safety.lean`).
-/

set_option maxRecDepth 100000
set_option maxHeartbeats 2000000

namespace OpenSSL.Proof.Inferred2.SslStatemStatemSrvr

section

open C99 Machine C99.Sem C99.Spec C99.Proof C99.Logic SepLogic SepLogic.PCM

/-- `do_compressed_cert`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
The body calls `get_compressed_certificate_alg`: the theorem assumes that it meets its inferred
specification (`hcv…`), and the cells that specification asks for are owned here.
The postcondition says that the result is canonical and hands the footprint back: a cell
that is only read as it was, any other cell without its value. -/
def do_compressed_cert_inferred_spec (tags : TypeEnv) : PCMFnSpec where
  paramTys := OpenSSL.SslStatem.StatemSrvr.sourceTU_fn_do_compressed_cert.params.map (·.ty)
  retTy := OpenSSL.SslStatem.StatemSrvr.sourceTU_fn_do_compressed_cert.retTy
  ghost := BlockId × Nat × Frac × BitVec 8
  pre := fun g args =>
    ⌜args = [.ptr g.1 (Int64.ofInt (g.2.1 : Int))] ∧ g.2.1 + 2970 < ptrDiffLimit⌝ ∗
    PointsTo tags g.1 (g.2.1 + 2970) g.2.2.1 (.typedef "uint8_t" (.typedef "__uint8_t" (.int .u8))) (.int .u8 g.2.2.2)
  post := fun g _ rv =>
    ⌜PCMRetCanon OpenSSL.SslStatem.StatemSrvr.sourceTU_fn_do_compressed_cert.retTy rv⌝ ∗
    PointsTo tags g.1 (g.2.1 + 2970) g.2.2.1 (.typedef "uint8_t" (.typedef "__uint8_t" (.int .u8))) (.int .u8 g.2.2.2)

theorem do_compressed_cert_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat}
    (hcl0 : (prog.fnStatics "do_compressed_cert" ++ prog.globalEnv).lookup "get_compressed_certificate_alg" = none)
    (hce0 : enumConst? prog.tags "get_compressed_certificate_alg" = none)
    (hcp0 : prog.fnProtos "get_compressed_certificate_alg" = some ((OpenSSL.Proof.Inferred.SslStatemStatemSrvr.get_compressed_certificate_alg_inferred_spec prog.tags).retTy, (OpenSSL.Proof.Inferred.SslStatemStatemSrvr.get_compressed_certificate_alg_inferred_spec prog.tags).paramTys, (OpenSSL.Proof.Inferred.SslStatemStatemSrvr.get_compressed_certificate_alg_inferred_spec prog.tags).variadic))
    (hcv0 : ∀ i, PCMFnValid prog cfg ext i "get_compressed_certificate_alg" (OpenSSL.Proof.Inferred.SslStatemStatemSrvr.get_compressed_certificate_alg_inferred_spec prog.tags))
    (hfl0 : fieldLayout? prog.tags (.structTy "ssl_connection_st") "ext" = some (2624, (.anonStruct [("extflags", (.array (.typedef "uint8_t" (.typedef "__uint8_t" (.int .u8))) (some 32))), ("debug_cb", (.fnPtr .void [(.ptr (.typedef "SSL" (.structTy "ssl_st"))), (.int .i32), (.int .i32), (.ptr (.const_ (.int .u8))), (.int .i32), (.ptr .void)] false)), ("debug_arg", (.ptr .void)), ("hostname", (.ptr (.int .i8))), ("status_type", (.int .i32)), ("scts", (.ptr (.int .u8))), ("scts_len", (.typedef "uint16_t" (.typedef "__uint16_t" (.int .u16)))), ("ocsp", (.anonStruct [("ids", (.ptr (.structTy "stack_st_OCSP_RESPID"))), ("exts", (.ptr (.typedef "X509_EXTENSIONS" (.structTy "stack_st_X509_EXTENSION")))), ("resp", (.ptr (.int .u8))), ("resp_len", (.typedef "size_t" (.int .u64))), ("resp_ex", (.ptr (.structTy "stack_st_OCSP_RESPONSE")))])), ("extra_tickets_expected", (.int .i32)), ("peer_ecpointformats_len", (.typedef "size_t" (.int .u64))), ("peer_ecpointformats", (.ptr (.int .u8))), ("supportedgroups_len", (.typedef "size_t" (.int .u64))), ("supportedgroups", (.ptr (.typedef "uint16_t" (.typedef "__uint16_t" (.int .u16))))), ("peer_supportedgroups_len", (.typedef "size_t" (.int .u64))), ("peer_supportedgroups", (.ptr (.typedef "uint16_t" (.typedef "__uint16_t" (.int .u16))))), ("keyshares_len", (.typedef "size_t" (.int .u64))), ("keyshares", (.ptr (.typedef "uint16_t" (.typedef "__uint16_t" (.int .u16))))), ("tuples_len", (.typedef "size_t" (.int .u64))), ("tuples", (.ptr (.typedef "size_t" (.int .u64)))), ("session_ticket", (.ptr (.typedef "TLS_SESSION_TICKET_EXT" (.structTy "tls_session_ticket_ext_st")))), ("session_ticket_cb", (.typedef "tls_session_ticket_ext_cb_fn" (.fnPtr (.int .i32) [(.ptr (.typedef "SSL" (.structTy "ssl_st"))), (.ptr (.const_ (.int .u8))), (.int .i32), (.ptr .void)] false))), ("session_ticket_cb_arg", (.ptr .void)), ("session_secret_cb", (.typedef "tls_session_secret_cb_fn" (.fnPtr (.int .i32) [(.ptr (.typedef "SSL" (.structTy "ssl_st"))), (.ptr .void), (.ptr (.int .i32)), (.ptr (.structTy "stack_st_SSL_CIPHER")), (.ptr (.ptr (.const_ (.typedef "SSL_CIPHER" (.structTy "ssl_cipher_st"))))), (.ptr .void)] false))), ("session_secret_cb_arg", (.ptr .void)), ("alpn", (.ptr (.int .u8))), ("alpn_len", (.typedef "size_t" (.int .u64))), ("npn", (.ptr (.int .u8))), ("npn_len", (.typedef "size_t" (.int .u64))), ("psk_kex_mode", (.int .i32)), ("early_data", (.int .i32)), ("tls13_cookie", (.ptr (.int .u8))), ("tls13_cookie_len", (.typedef "size_t" (.int .u64))), ("max_fragment_len_mode", (.typedef "uint8_t" (.typedef "__uint8_t" (.int .u8)))), ("tick_identity", (.int .i32)), ("tick_age_ms", (.typedef "uint32_t" (.typedef "__uint32_t" (.int .u32)))), ("early_data_session", (.ptr (.typedef "SSL_SESSION" (.structTy "ssl_session_st")))), ("compress_certificate_from_peer", (.array (.int .i32) (some 4))), ("client_cert_type", (.typedef "uint8_t" (.typedef "__uint8_t" (.int .u8)))), ("client_cert_type_ctos", (.typedef "uint8_t" (.typedef "__uint8_t" (.int .u8)))), ("server_cert_type", (.typedef "uint8_t" (.typedef "__uint8_t" (.int .u8)))), ("server_cert_type_ctos", (.typedef "uint8_t" (.typedef "__uint8_t" (.int .u8)))), ("ech", (.typedef "OSSL_ECH_CONN" (.structTy "ossl_ech_conn_st"))), ("grease_seed", (.array (.typedef "uint8_t" (.typedef "__uint8_t" (.int .u8))) (some 6))), ("grease_seeded", .bool), ("status_expected", .bool), ("ticket_expected", .bool), ("use_etm", .bool), ("early_data_ok", .bool), ("early_data_suppressed", .bool), ("tick_age_checked", .bool), ("tick_age_ok", .bool), ("psk_resumption_offered", .bool), ("early_secret_derived", .bool), ("early_exporter_ready", .bool), ("cookieok", .bool), ("compress_certificate_sent", .bool)])))
    (hfl1 : fieldLayout? prog.tags (.anonStruct [("extflags", (.array (.typedef "uint8_t" (.typedef "__uint8_t" (.int .u8))) (some 32))), ("debug_cb", (.fnPtr .void [(.ptr (.typedef "SSL" (.structTy "ssl_st"))), (.int .i32), (.int .i32), (.ptr (.const_ (.int .u8))), (.int .i32), (.ptr .void)] false)), ("debug_arg", (.ptr .void)), ("hostname", (.ptr (.int .i8))), ("status_type", (.int .i32)), ("scts", (.ptr (.int .u8))), ("scts_len", (.typedef "uint16_t" (.typedef "__uint16_t" (.int .u16)))), ("ocsp", (.anonStruct [("ids", (.ptr (.structTy "stack_st_OCSP_RESPID"))), ("exts", (.ptr (.typedef "X509_EXTENSIONS" (.structTy "stack_st_X509_EXTENSION")))), ("resp", (.ptr (.int .u8))), ("resp_len", (.typedef "size_t" (.int .u64))), ("resp_ex", (.ptr (.structTy "stack_st_OCSP_RESPONSE")))])), ("extra_tickets_expected", (.int .i32)), ("peer_ecpointformats_len", (.typedef "size_t" (.int .u64))), ("peer_ecpointformats", (.ptr (.int .u8))), ("supportedgroups_len", (.typedef "size_t" (.int .u64))), ("supportedgroups", (.ptr (.typedef "uint16_t" (.typedef "__uint16_t" (.int .u16))))), ("peer_supportedgroups_len", (.typedef "size_t" (.int .u64))), ("peer_supportedgroups", (.ptr (.typedef "uint16_t" (.typedef "__uint16_t" (.int .u16))))), ("keyshares_len", (.typedef "size_t" (.int .u64))), ("keyshares", (.ptr (.typedef "uint16_t" (.typedef "__uint16_t" (.int .u16))))), ("tuples_len", (.typedef "size_t" (.int .u64))), ("tuples", (.ptr (.typedef "size_t" (.int .u64)))), ("session_ticket", (.ptr (.typedef "TLS_SESSION_TICKET_EXT" (.structTy "tls_session_ticket_ext_st")))), ("session_ticket_cb", (.typedef "tls_session_ticket_ext_cb_fn" (.fnPtr (.int .i32) [(.ptr (.typedef "SSL" (.structTy "ssl_st"))), (.ptr (.const_ (.int .u8))), (.int .i32), (.ptr .void)] false))), ("session_ticket_cb_arg", (.ptr .void)), ("session_secret_cb", (.typedef "tls_session_secret_cb_fn" (.fnPtr (.int .i32) [(.ptr (.typedef "SSL" (.structTy "ssl_st"))), (.ptr .void), (.ptr (.int .i32)), (.ptr (.structTy "stack_st_SSL_CIPHER")), (.ptr (.ptr (.const_ (.typedef "SSL_CIPHER" (.structTy "ssl_cipher_st"))))), (.ptr .void)] false))), ("session_secret_cb_arg", (.ptr .void)), ("alpn", (.ptr (.int .u8))), ("alpn_len", (.typedef "size_t" (.int .u64))), ("npn", (.ptr (.int .u8))), ("npn_len", (.typedef "size_t" (.int .u64))), ("psk_kex_mode", (.int .i32)), ("early_data", (.int .i32)), ("tls13_cookie", (.ptr (.int .u8))), ("tls13_cookie_len", (.typedef "size_t" (.int .u64))), ("max_fragment_len_mode", (.typedef "uint8_t" (.typedef "__uint8_t" (.int .u8)))), ("tick_identity", (.int .i32)), ("tick_age_ms", (.typedef "uint32_t" (.typedef "__uint32_t" (.int .u32)))), ("early_data_session", (.ptr (.typedef "SSL_SESSION" (.structTy "ssl_session_st")))), ("compress_certificate_from_peer", (.array (.int .i32) (some 4))), ("client_cert_type", (.typedef "uint8_t" (.typedef "__uint8_t" (.int .u8)))), ("client_cert_type_ctos", (.typedef "uint8_t" (.typedef "__uint8_t" (.int .u8)))), ("server_cert_type", (.typedef "uint8_t" (.typedef "__uint8_t" (.int .u8)))), ("server_cert_type_ctos", (.typedef "uint8_t" (.typedef "__uint8_t" (.int .u8)))), ("ech", (.typedef "OSSL_ECH_CONN" (.structTy "ossl_ech_conn_st"))), ("grease_seed", (.array (.typedef "uint8_t" (.typedef "__uint8_t" (.int .u8))) (some 6))), ("grease_seeded", .bool), ("status_expected", .bool), ("ticket_expected", .bool), ("use_etm", .bool), ("early_data_ok", .bool), ("early_data_suppressed", .bool), ("tick_age_checked", .bool), ("tick_age_ok", .bool), ("psk_resumption_offered", .bool), ("early_secret_derived", .bool), ("early_exporter_ready", .bool), ("cookieok", .bool), ("compress_certificate_sent", .bool)]) "server_cert_type" = some (346, (.typedef "uint8_t" (.typedef "__uint8_t" (.int .u8))))) :
    PCMBodyValid prog cfg ext n "do_compressed_cert" OpenSSL.SslStatem.StatemSrvr.sourceTU_fn_do_compressed_cert (do_compressed_cert_inferred_spec prog.tags) := by
  have _hcv0 := hcv0 n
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

/-- `ossl_statem_dtls_server_use_timer`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
The body calls `ossl_statem_dtls_server13_use_timer`: the theorem assumes that it meets its inferred
specification (`hcv…`), and the cells that specification asks for are owned here.
The postcondition is weak: it says only that the result is canonical and does not hand the
footprint back. -/
def ossl_statem_dtls_server_use_timer_inferred_spec (tags : TypeEnv) : PCMFnSpec where
  paramTys := OpenSSL.SslStatem.StatemSrvr.sourceTU_fn_ossl_statem_dtls_server_use_timer.params.map (·.ty)
  retTy := OpenSSL.SslStatem.StatemSrvr.sourceTU_fn_ossl_statem_dtls_server_use_timer.retTy
  ghost := BlockId × Nat × BlockId × Nat × BlockId × Nat × Frac × BitVec 32 × BitVec 32 × BitVec 32 × BitVec 32
  pre := fun g args =>
    ⌜args = [.ptr g.1 (Int64.ofInt (g.2.1 : Int))] ∧ g.2.1 + 216 < ptrDiffLimit ∧ g.2.2.2.1 + 216 < ptrDiffLimit ∧ g.2.2.2.2.2.1 + 80 < ptrDiffLimit⌝ ∗
    PointsTo tags g.1 (g.2.1 + 24) g.2.2.2.2.2.2.1 (.ptr (.const_ (.typedef "SSL_METHOD" (.structTy "ssl_method_st")))) (.ptr g.2.2.1 (Int64.ofInt (g.2.2.2.1 : Int))) ∗
    PointsTo tags g.1 (g.2.1 + 172) g.2.2.2.2.2.2.1 (.typedef "OSSL_HANDSHAKE_STATE" (.int .u32)) (.int .u32 g.2.2.2.2.2.2.2.1) ∗
    PointsToRW tags g.1 (g.2.1 + 216) (.int .i32) (.int .i32 g.2.2.2.2.2.2.2.2.1) ∗
    PointsTo tags g.2.2.1 (g.2.2.2.1 + 0) g.2.2.2.2.2.2.1 (.int .i32) (.int .i32 g.2.2.2.2.2.2.2.2.2.1) ∗
    PointsTo tags g.2.2.1 (g.2.2.2.1 + 216) g.2.2.2.2.2.2.1 (.ptr (.const_ (.structTy "ssl3_enc_method"))) (.ptr g.2.2.2.2.1 (Int64.ofInt (g.2.2.2.2.2.1 : Int))) ∗
    PointsTo tags g.2.2.2.2.1 (g.2.2.2.2.2.1 + 80) g.2.2.2.2.2.2.1 (.typedef "uint32_t" (.typedef "__uint32_t" (.int .u32))) (.int .u32 g.2.2.2.2.2.2.2.2.2.2)
  post := fun _ _ rv => ⌜PCMRetCanon OpenSSL.SslStatem.StatemSrvr.sourceTU_fn_ossl_statem_dtls_server_use_timer.retTy rv⌝

theorem ossl_statem_dtls_server_use_timer_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat}
    (hcl0 : (prog.fnStatics "ossl_statem_dtls_server_use_timer" ++ prog.globalEnv).lookup "ossl_statem_dtls_server13_use_timer" = none)
    (hce0 : enumConst? prog.tags "ossl_statem_dtls_server13_use_timer" = none)
    (hcp0 : prog.fnProtos "ossl_statem_dtls_server13_use_timer" = some ((OpenSSL.Proof.Inferred.SslStatemStatemSrvr.ossl_statem_dtls_server13_use_timer_inferred_spec prog.tags).retTy, (OpenSSL.Proof.Inferred.SslStatemStatemSrvr.ossl_statem_dtls_server13_use_timer_inferred_spec prog.tags).paramTys, (OpenSSL.Proof.Inferred.SslStatemStatemSrvr.ossl_statem_dtls_server13_use_timer_inferred_spec prog.tags).variadic))
    (hcv0 : ∀ i, PCMFnValid prog cfg ext i "ossl_statem_dtls_server13_use_timer" (OpenSSL.Proof.Inferred.SslStatemStatemSrvr.ossl_statem_dtls_server13_use_timer_inferred_spec prog.tags))
    (hfl0 : fieldLayout? prog.tags (.structTy "ssl_connection_st") "statem" = some (152, (.typedef "OSSL_STATEM" (.structTy "ossl_statem_st"))))
    (hfl1 : fieldLayout? prog.tags (.structTy "ssl_connection_st") "ssl" = some (0, (.structTy "ssl_st")))
    (hfl2 : fieldLayout? prog.tags (.structTy "ssl_st") "method" = some (24, (.ptr (.const_ (.typedef "SSL_METHOD" (.structTy "ssl_method_st"))))))
    (hfl3 : fieldLayout? prog.tags (.structTy "ssl_method_st") "ssl3_enc" = some (216, (.ptr (.const_ (.structTy "ssl3_enc_method")))))
    (hfl4 : fieldLayout? prog.tags (.structTy "ssl3_enc_method") "enc_flags" = some (80, (.typedef "uint32_t" (.typedef "__uint32_t" (.int .u32)))))
    (hfl5 : fieldLayout? prog.tags (.structTy "ossl_statem_st") "hand_state" = some (20, (.typedef "OSSL_HANDSHAKE_STATE" (.int .u32))))
    (hfl6 : fieldLayout? prog.tags (.structTy "ossl_statem_st") "use_timer" = some (64, (.int .i32)))
    (hfl7 : fieldLayout? prog.tags (.structTy "ssl_method_st") "version" = some (0, (.int .i32))) :
    PCMBodyValid prog cfg ext n "ossl_statem_dtls_server_use_timer" OpenSSL.SslStatem.StatemSrvr.sourceTU_fn_ossl_statem_dtls_server_use_timer (ossl_statem_dtls_server_use_timer_inferred_spec prog.tags) := by
  have _hcv0 := hcv0 n
  pcm_enter
  rcases _g with ⟨b0, o0, b1, o1, b2, o2, q, v3, v4, v5, v2⟩
  have ⟨⟨heq, _hlim0, _hlim1, _hlim2⟩, _hSt⟩ := _hSt.elim_pure_sep_right
  dsimp only at heq _hSt _hlim0 _hlim1 _hlim2
  injection heq with _ha0 _
  subst _ha0
  pcm_run

end

end OpenSSL.Proof.Inferred2.SslStatemStatemSrvr
