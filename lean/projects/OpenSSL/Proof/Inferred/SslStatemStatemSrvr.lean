import OpenSSL.Code.ssl.statem.«statem_srvr.c»
import SepLogic.PCM.AutoSegment

/-!
# `ssl/statem/statem_srvr.c`: bodies proved under an inferred footprint

`GOST_KX_MESSAGE_it`, `get_compressed_certificate_alg`, `ossl_statem_dtls_server13_use_timer`,
`ossl_statem_server_max_message_size`, `received_client_cert`, `tls_update_ticket_counts`.

Each specification and proof below is the output of `pcm_infer_fn` (`SepLogic.PCM.AutoInfer`)
on the function, as printed. The specification owns the cells the body touches and assumes
every pointer it dereferences valid and the cells disjoint, as its docstring says; the struct
layouts it uses are hypotheses. The proof is `pcm_run`.

These theorems are statements about the bodies in the PCM logic and are not conjuncts of the
project's safety goal (`OpenSSL/Safety.lean`).
-/

set_option maxRecDepth 100000
set_option maxHeartbeats 2000000

namespace OpenSSL.Proof.Inferred.SslStatemStatemSrvr

section

open C99 Machine C99.Sem C99.Spec C99.Proof C99.Logic SepLogic SepLogic.PCM

/-- `GOST_KX_MESSAGE_it`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
The postcondition is weak: it says only that the result is canonical and does not hand the
footprint back. -/
def GOST_KX_MESSAGE_it_inferred_spec (_tags : TypeEnv) (_b0 : BlockId) : PCMFnSpec where
  paramTys := OpenSSL.SslStatem.StatemSrvr.sourceTU_fn_GOST_KX_MESSAGE_it.params.map (·.ty)
  retTy := OpenSSL.SslStatem.StatemSrvr.sourceTU_fn_GOST_KX_MESSAGE_it.retTy
  pre := fun _ args =>
    ⌜args = []⌝
  post := fun _ _ rv => ⌜PCMRetCanon OpenSSL.SslStatem.StatemSrvr.sourceTU_fn_GOST_KX_MESSAGE_it.retTy rv⌝

theorem GOST_KX_MESSAGE_it_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat} {b0 : BlockId}
    (hgv0 : (prog.fnStatics "GOST_KX_MESSAGE_it" ++ prog.globalEnv).lookup "local_it" = some (b0, (.const_ (.typedef "ASN1_ITEM" (.structTy "ASN1_ITEM_st"))))) :
    PCMBodyValid prog cfg ext n "GOST_KX_MESSAGE_it" OpenSSL.SslStatem.StatemSrvr.sourceTU_fn_GOST_KX_MESSAGE_it (GOST_KX_MESSAGE_it_inferred_spec prog.tags b0) := by
  pcm_enter
  pcm_run

end

section

open C99 Machine C99.Sem C99.Spec C99.Proof C99.Logic SepLogic SepLogic.PCM

/-- `get_compressed_certificate_alg`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
The postcondition is weak: it says only that the result is canonical and does not hand the
footprint back. -/
def get_compressed_certificate_alg_inferred_spec (_tags : TypeEnv) : PCMFnSpec where
  paramTys := OpenSSL.SslStatem.StatemSrvr.sourceTU_fn_get_compressed_certificate_alg.params.map (·.ty)
  retTy := OpenSSL.SslStatem.StatemSrvr.sourceTU_fn_get_compressed_certificate_alg.retTy
  ghost := BlockId × Nat
  pre := fun g args =>
    ⌜args = [.ptr g.1 (Int64.ofInt (g.2 : Int))] ∧ g.2 < ptrDiffLimit⌝ ∗
    pemp
  post := fun _ _ rv => ⌜PCMRetCanon OpenSSL.SslStatem.StatemSrvr.sourceTU_fn_get_compressed_certificate_alg.retTy rv⌝

theorem get_compressed_certificate_alg_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat} :
    PCMBodyValid prog cfg ext n "get_compressed_certificate_alg" OpenSSL.SslStatem.StatemSrvr.sourceTU_fn_get_compressed_certificate_alg (get_compressed_certificate_alg_inferred_spec prog.tags) := by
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

/-- `ossl_statem_dtls_server13_use_timer`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
The postcondition says that the result is canonical and hands the footprint back: a cell
that is only read as it was, any other cell without its value. -/
def ossl_statem_dtls_server13_use_timer_inferred_spec (tags : TypeEnv) : PCMFnSpec where
  paramTys := OpenSSL.SslStatem.StatemSrvr.sourceTU_fn_ossl_statem_dtls_server13_use_timer.params.map (·.ty)
  retTy := OpenSSL.SslStatem.StatemSrvr.sourceTU_fn_ossl_statem_dtls_server13_use_timer.retTy
  ghost := BlockId × Nat × Frac × BitVec 32
  pre := fun g args =>
    ⌜args = [.ptr g.1 (Int64.ofInt (g.2.1 : Int))] ∧ g.2.1 + 172 < ptrDiffLimit⌝ ∗
    PointsTo tags g.1 (g.2.1 + 172) g.2.2.1 (.typedef "OSSL_HANDSHAKE_STATE" (.int .u32)) (.int .u32 g.2.2.2)
  post := fun g _ rv =>
    ⌜PCMRetCanon OpenSSL.SslStatem.StatemSrvr.sourceTU_fn_ossl_statem_dtls_server13_use_timer.retTy rv⌝ ∗
    PointsTo tags g.1 (g.2.1 + 172) g.2.2.1 (.typedef "OSSL_HANDSHAKE_STATE" (.int .u32)) (.int .u32 g.2.2.2)

theorem ossl_statem_dtls_server13_use_timer_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat}
    (hfl0 : fieldLayout? prog.tags (.structTy "ssl_connection_st") "statem" = some (152, (.typedef "OSSL_STATEM" (.structTy "ossl_statem_st"))))
    (hfl1 : fieldLayout? prog.tags (.structTy "ossl_statem_st") "hand_state" = some (20, (.typedef "OSSL_HANDSHAKE_STATE" (.int .u32)))) :
    PCMBodyValid prog cfg ext n "ossl_statem_dtls_server13_use_timer" OpenSSL.SslStatem.StatemSrvr.sourceTU_fn_ossl_statem_dtls_server13_use_timer (ossl_statem_dtls_server13_use_timer_inferred_spec prog.tags) := by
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

/-- `ossl_statem_server_max_message_size`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
The postcondition says that the result is canonical and hands the footprint back: a cell
that is only read as it was, any other cell without its value. -/
def ossl_statem_server_max_message_size_inferred_spec (tags : TypeEnv) : PCMFnSpec where
  paramTys := OpenSSL.SslStatem.StatemSrvr.sourceTU_fn_ossl_statem_server_max_message_size.params.map (·.ty)
  retTy := OpenSSL.SslStatem.StatemSrvr.sourceTU_fn_ossl_statem_server_max_message_size.retTy
  ghost := BlockId × Nat × Frac × BitVec 32 × BitVec 64
  pre := fun g args =>
    ⌜args = [.ptr g.1 (Int64.ofInt (g.2.1 : Int))] ∧ g.2.1 + 2584 < ptrDiffLimit⌝ ∗
    PointsTo tags g.1 (g.2.1 + 172) g.2.2.1 (.typedef "OSSL_HANDSHAKE_STATE" (.int .u32)) (.int .u32 g.2.2.2.1) ∗
    PointsTo tags g.1 (g.2.1 + 2584) g.2.2.1 (.typedef "size_t" (.int .u64)) (.int .u64 g.2.2.2.2)
  post := fun g _ rv =>
    ⌜PCMRetCanon OpenSSL.SslStatem.StatemSrvr.sourceTU_fn_ossl_statem_server_max_message_size.retTy rv⌝ ∗
    PointsTo tags g.1 (g.2.1 + 172) g.2.2.1 (.typedef "OSSL_HANDSHAKE_STATE" (.int .u32)) (.int .u32 g.2.2.2.1) ∗
    PointsTo tags g.1 (g.2.1 + 2584) g.2.2.1 (.typedef "size_t" (.int .u64)) (.int .u64 g.2.2.2.2)

theorem ossl_statem_server_max_message_size_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat}
    (hfl0 : fieldLayout? prog.tags (.structTy "ssl_connection_st") "statem" = some (152, (.typedef "OSSL_STATEM" (.structTy "ossl_statem_st"))))
    (hfl1 : fieldLayout? prog.tags (.structTy "ossl_statem_st") "hand_state" = some (20, (.typedef "OSSL_HANDSHAKE_STATE" (.int .u32))))
    (hfl2 : fieldLayout? prog.tags (.structTy "ssl_connection_st") "max_cert_list" = some (2584, (.typedef "size_t" (.int .u64)))) :
    PCMBodyValid prog cfg ext n "ossl_statem_server_max_message_size" OpenSSL.SslStatem.StatemSrvr.sourceTU_fn_ossl_statem_server_max_message_size (ossl_statem_server_max_message_size_inferred_spec prog.tags) := by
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

/-- `received_client_cert`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
The postcondition says that the result is canonical and hands the footprint back: a cell
that is only read as it was, any other cell without its value. -/
def received_client_cert_inferred_spec (tags : TypeEnv) : PCMFnSpec where
  paramTys := OpenSSL.SslStatem.StatemSrvr.sourceTU_fn_received_client_cert.params.map (·.ty)
  retTy := OpenSSL.SslStatem.StatemSrvr.sourceTU_fn_received_client_cert.retTy
  ghost := BlockId × Nat × BlockId × Nat × Frac × Val × Val
  pre := fun g args =>
    ⌜args = [.ptr g.1 (Int64.ofInt (g.2.1 : Int))] ∧ g.2.1 + 2384 < ptrDiffLimit ∧ g.2.2.2.1 + 704 < ptrDiffLimit⌝ ∗
    PointsTo tags g.1 (g.2.1 + 2384) g.2.2.2.2.1 (.ptr (.typedef "SSL_SESSION" (.structTy "ssl_session_st"))) (.ptr g.2.2.1 (Int64.ofInt (g.2.2.2.1 : Int))) ∗
    PointsTo tags g.2.2.1 (g.2.2.2.1 + 696) g.2.2.2.2.1 (.ptr (.typedef "EVP_PKEY" (.structTy "evp_pkey_st"))) g.2.2.2.2.2.1 ∗
    PointsTo tags g.2.2.1 (g.2.2.2.1 + 704) g.2.2.2.2.1 (.ptr (.typedef "X509" (.structTy "x509_st"))) g.2.2.2.2.2.2
  post := fun g _ rv =>
    ⌜PCMRetCanon OpenSSL.SslStatem.StatemSrvr.sourceTU_fn_received_client_cert.retTy rv⌝ ∗
    PointsTo tags g.1 (g.2.1 + 2384) g.2.2.2.2.1 (.ptr (.typedef "SSL_SESSION" (.structTy "ssl_session_st"))) (.ptr g.2.2.1 (Int64.ofInt (g.2.2.2.1 : Int))) ∗
    PointsTo tags g.2.2.1 (g.2.2.2.1 + 696) g.2.2.2.2.1 (.ptr (.typedef "EVP_PKEY" (.structTy "evp_pkey_st"))) g.2.2.2.2.2.1 ∗
    PointsTo tags g.2.2.1 (g.2.2.2.1 + 704) g.2.2.2.2.1 (.ptr (.typedef "X509" (.structTy "x509_st"))) g.2.2.2.2.2.2

theorem received_client_cert_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat}
    (hfl0 : fieldLayout? prog.tags (.structTy "ssl_connection_st") "session" = some (2384, (.ptr (.typedef "SSL_SESSION" (.structTy "ssl_session_st")))))
    (hfl1 : fieldLayout? prog.tags (.structTy "ssl_session_st") "peer_rpk" = some (696, (.ptr (.typedef "EVP_PKEY" (.structTy "evp_pkey_st")))))
    (hfl2 : fieldLayout? prog.tags (.structTy "ssl_session_st") "peer" = some (704, (.ptr (.typedef "X509" (.structTy "x509_st"))))) :
    PCMBodyValid prog cfg ext n "received_client_cert" OpenSSL.SslStatem.StatemSrvr.sourceTU_fn_received_client_cert (received_client_cert_inferred_spec prog.tags) := by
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

/-- `tls_update_ticket_counts`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
The postcondition is weak: it says only that the result is canonical and does not hand the
footprint back. -/
def tls_update_ticket_counts_inferred_spec (tags : TypeEnv) : PCMFnSpec where
  paramTys := OpenSSL.SslStatem.StatemSrvr.sourceTU_fn_tls_update_ticket_counts.params.map (·.ty)
  retTy := OpenSSL.SslStatem.StatemSrvr.sourceTU_fn_tls_update_ticket_counts.retTy
  ghost := BlockId × Nat × BitVec 32 × BitVec 64 × BitVec 64
  pre := fun g args =>
    ⌜args = [.ptr g.1 (Int64.ofInt (g.2.1 : Int))] ∧ g.2.1 + 6008 < ptrDiffLimit⌝ ∗
    PointsToRW tags g.1 (g.2.1 + 2744) (.int .i32) (.int .i32 g.2.2.1) ∗
    PointsToRW tags g.1 (g.2.1 + 6000) (.typedef "size_t" (.int .u64)) (.int .u64 g.2.2.2.1) ∗
    PointsToRW tags g.1 (g.2.1 + 6008) (.typedef "uint64_t" (.typedef "__uint64_t" (.int .u64))) (.int .u64 g.2.2.2.2)
  post := fun _ _ rv => ⌜PCMRetCanon OpenSSL.SslStatem.StatemSrvr.sourceTU_fn_tls_update_ticket_counts.retTy rv⌝

theorem tls_update_ticket_counts_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat}
    (hfl0 : fieldLayout? prog.tags (.structTy "ssl_connection_st") "sent_tickets" = some (6000, (.typedef "size_t" (.int .u64))))
    (hfl1 : fieldLayout? prog.tags (.structTy "ssl_connection_st") "next_ticket_nonce" = some (6008, (.typedef "uint64_t" (.typedef "__uint64_t" (.int .u64)))))
    (hfl2 : fieldLayout? prog.tags (.structTy "ssl_connection_st") "ext" = some (2624, (.anonStruct [("extflags", (.array (.typedef "uint8_t" (.typedef "__uint8_t" (.int .u8))) (some 32))), ("debug_cb", (.fnPtr .void [(.ptr (.typedef "SSL" (.structTy "ssl_st"))), (.int .i32), (.int .i32), (.ptr (.const_ (.int .u8))), (.int .i32), (.ptr .void)] false)), ("debug_arg", (.ptr .void)), ("hostname", (.ptr (.int .i8))), ("status_type", (.int .i32)), ("scts", (.ptr (.int .u8))), ("scts_len", (.typedef "uint16_t" (.typedef "__uint16_t" (.int .u16)))), ("ocsp", (.anonStruct [("ids", (.ptr (.structTy "stack_st_OCSP_RESPID"))), ("exts", (.ptr (.typedef "X509_EXTENSIONS" (.structTy "stack_st_X509_EXTENSION")))), ("resp", (.ptr (.int .u8))), ("resp_len", (.typedef "size_t" (.int .u64))), ("resp_ex", (.ptr (.structTy "stack_st_OCSP_RESPONSE")))])), ("extra_tickets_expected", (.int .i32)), ("peer_ecpointformats_len", (.typedef "size_t" (.int .u64))), ("peer_ecpointformats", (.ptr (.int .u8))), ("supportedgroups_len", (.typedef "size_t" (.int .u64))), ("supportedgroups", (.ptr (.typedef "uint16_t" (.typedef "__uint16_t" (.int .u16))))), ("peer_supportedgroups_len", (.typedef "size_t" (.int .u64))), ("peer_supportedgroups", (.ptr (.typedef "uint16_t" (.typedef "__uint16_t" (.int .u16))))), ("keyshares_len", (.typedef "size_t" (.int .u64))), ("keyshares", (.ptr (.typedef "uint16_t" (.typedef "__uint16_t" (.int .u16))))), ("tuples_len", (.typedef "size_t" (.int .u64))), ("tuples", (.ptr (.typedef "size_t" (.int .u64)))), ("session_ticket", (.ptr (.typedef "TLS_SESSION_TICKET_EXT" (.structTy "tls_session_ticket_ext_st")))), ("session_ticket_cb", (.typedef "tls_session_ticket_ext_cb_fn" (.fnPtr (.int .i32) [(.ptr (.typedef "SSL" (.structTy "ssl_st"))), (.ptr (.const_ (.int .u8))), (.int .i32), (.ptr .void)] false))), ("session_ticket_cb_arg", (.ptr .void)), ("session_secret_cb", (.typedef "tls_session_secret_cb_fn" (.fnPtr (.int .i32) [(.ptr (.typedef "SSL" (.structTy "ssl_st"))), (.ptr .void), (.ptr (.int .i32)), (.ptr (.structTy "stack_st_SSL_CIPHER")), (.ptr (.ptr (.const_ (.typedef "SSL_CIPHER" (.structTy "ssl_cipher_st"))))), (.ptr .void)] false))), ("session_secret_cb_arg", (.ptr .void)), ("alpn", (.ptr (.int .u8))), ("alpn_len", (.typedef "size_t" (.int .u64))), ("npn", (.ptr (.int .u8))), ("npn_len", (.typedef "size_t" (.int .u64))), ("psk_kex_mode", (.int .i32)), ("early_data", (.int .i32)), ("tls13_cookie", (.ptr (.int .u8))), ("tls13_cookie_len", (.typedef "size_t" (.int .u64))), ("max_fragment_len_mode", (.typedef "uint8_t" (.typedef "__uint8_t" (.int .u8)))), ("tick_identity", (.int .i32)), ("tick_age_ms", (.typedef "uint32_t" (.typedef "__uint32_t" (.int .u32)))), ("early_data_session", (.ptr (.typedef "SSL_SESSION" (.structTy "ssl_session_st")))), ("compress_certificate_from_peer", (.array (.int .i32) (some 4))), ("client_cert_type", (.typedef "uint8_t" (.typedef "__uint8_t" (.int .u8)))), ("client_cert_type_ctos", (.typedef "uint8_t" (.typedef "__uint8_t" (.int .u8)))), ("server_cert_type", (.typedef "uint8_t" (.typedef "__uint8_t" (.int .u8)))), ("server_cert_type_ctos", (.typedef "uint8_t" (.typedef "__uint8_t" (.int .u8)))), ("ech", (.typedef "OSSL_ECH_CONN" (.structTy "ossl_ech_conn_st"))), ("grease_seed", (.array (.typedef "uint8_t" (.typedef "__uint8_t" (.int .u8))) (some 6))), ("grease_seeded", .bool), ("status_expected", .bool), ("ticket_expected", .bool), ("use_etm", .bool), ("early_data_ok", .bool), ("early_data_suppressed", .bool), ("tick_age_checked", .bool), ("tick_age_ok", .bool), ("psk_resumption_offered", .bool), ("early_secret_derived", .bool), ("early_exporter_ready", .bool), ("cookieok", .bool), ("compress_certificate_sent", .bool)])))
    (hfl3 : fieldLayout? prog.tags (.anonStruct [("extflags", (.array (.typedef "uint8_t" (.typedef "__uint8_t" (.int .u8))) (some 32))), ("debug_cb", (.fnPtr .void [(.ptr (.typedef "SSL" (.structTy "ssl_st"))), (.int .i32), (.int .i32), (.ptr (.const_ (.int .u8))), (.int .i32), (.ptr .void)] false)), ("debug_arg", (.ptr .void)), ("hostname", (.ptr (.int .i8))), ("status_type", (.int .i32)), ("scts", (.ptr (.int .u8))), ("scts_len", (.typedef "uint16_t" (.typedef "__uint16_t" (.int .u16)))), ("ocsp", (.anonStruct [("ids", (.ptr (.structTy "stack_st_OCSP_RESPID"))), ("exts", (.ptr (.typedef "X509_EXTENSIONS" (.structTy "stack_st_X509_EXTENSION")))), ("resp", (.ptr (.int .u8))), ("resp_len", (.typedef "size_t" (.int .u64))), ("resp_ex", (.ptr (.structTy "stack_st_OCSP_RESPONSE")))])), ("extra_tickets_expected", (.int .i32)), ("peer_ecpointformats_len", (.typedef "size_t" (.int .u64))), ("peer_ecpointformats", (.ptr (.int .u8))), ("supportedgroups_len", (.typedef "size_t" (.int .u64))), ("supportedgroups", (.ptr (.typedef "uint16_t" (.typedef "__uint16_t" (.int .u16))))), ("peer_supportedgroups_len", (.typedef "size_t" (.int .u64))), ("peer_supportedgroups", (.ptr (.typedef "uint16_t" (.typedef "__uint16_t" (.int .u16))))), ("keyshares_len", (.typedef "size_t" (.int .u64))), ("keyshares", (.ptr (.typedef "uint16_t" (.typedef "__uint16_t" (.int .u16))))), ("tuples_len", (.typedef "size_t" (.int .u64))), ("tuples", (.ptr (.typedef "size_t" (.int .u64)))), ("session_ticket", (.ptr (.typedef "TLS_SESSION_TICKET_EXT" (.structTy "tls_session_ticket_ext_st")))), ("session_ticket_cb", (.typedef "tls_session_ticket_ext_cb_fn" (.fnPtr (.int .i32) [(.ptr (.typedef "SSL" (.structTy "ssl_st"))), (.ptr (.const_ (.int .u8))), (.int .i32), (.ptr .void)] false))), ("session_ticket_cb_arg", (.ptr .void)), ("session_secret_cb", (.typedef "tls_session_secret_cb_fn" (.fnPtr (.int .i32) [(.ptr (.typedef "SSL" (.structTy "ssl_st"))), (.ptr .void), (.ptr (.int .i32)), (.ptr (.structTy "stack_st_SSL_CIPHER")), (.ptr (.ptr (.const_ (.typedef "SSL_CIPHER" (.structTy "ssl_cipher_st"))))), (.ptr .void)] false))), ("session_secret_cb_arg", (.ptr .void)), ("alpn", (.ptr (.int .u8))), ("alpn_len", (.typedef "size_t" (.int .u64))), ("npn", (.ptr (.int .u8))), ("npn_len", (.typedef "size_t" (.int .u64))), ("psk_kex_mode", (.int .i32)), ("early_data", (.int .i32)), ("tls13_cookie", (.ptr (.int .u8))), ("tls13_cookie_len", (.typedef "size_t" (.int .u64))), ("max_fragment_len_mode", (.typedef "uint8_t" (.typedef "__uint8_t" (.int .u8)))), ("tick_identity", (.int .i32)), ("tick_age_ms", (.typedef "uint32_t" (.typedef "__uint32_t" (.int .u32)))), ("early_data_session", (.ptr (.typedef "SSL_SESSION" (.structTy "ssl_session_st")))), ("compress_certificate_from_peer", (.array (.int .i32) (some 4))), ("client_cert_type", (.typedef "uint8_t" (.typedef "__uint8_t" (.int .u8)))), ("client_cert_type_ctos", (.typedef "uint8_t" (.typedef "__uint8_t" (.int .u8)))), ("server_cert_type", (.typedef "uint8_t" (.typedef "__uint8_t" (.int .u8)))), ("server_cert_type_ctos", (.typedef "uint8_t" (.typedef "__uint8_t" (.int .u8)))), ("ech", (.typedef "OSSL_ECH_CONN" (.structTy "ossl_ech_conn_st"))), ("grease_seed", (.array (.typedef "uint8_t" (.typedef "__uint8_t" (.int .u8))) (some 6))), ("grease_seeded", .bool), ("status_expected", .bool), ("ticket_expected", .bool), ("use_etm", .bool), ("early_data_ok", .bool), ("early_data_suppressed", .bool), ("tick_age_checked", .bool), ("tick_age_ok", .bool), ("psk_resumption_offered", .bool), ("early_secret_derived", .bool), ("early_exporter_ready", .bool), ("cookieok", .bool), ("compress_certificate_sent", .bool)]) "extra_tickets_expected" = some (120, (.int .i32))) :
    PCMBodyValid prog cfg ext n "tls_update_ticket_counts" OpenSSL.SslStatem.StatemSrvr.sourceTU_fn_tls_update_ticket_counts (tls_update_ticket_counts_inferred_spec prog.tags) := by
  pcm_enter
  rcases _g with ⟨b0, o0, v2, v0, v1⟩
  have ⟨⟨heq, _hlim0⟩, _hSt⟩ := _hSt.elim_pure_sep_right
  dsimp only at heq _hSt _hlim0
  injection heq with _ha0 _
  subst _ha0
  pcm_run

end

end OpenSSL.Proof.Inferred.SslStatemStatemSrvr
