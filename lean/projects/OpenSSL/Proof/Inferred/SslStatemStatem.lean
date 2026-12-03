import OpenSSL.Code.ssl.statem.«statem.c»
import SepLogic.PCM.AutoSegment

/-!
# `ssl/statem/statem.c`: bodies proved under an inferred footprint

`init_read_state_machine`, `init_write_state_machine`, `ossl_statem_app_data_allowed`,
`ossl_statem_export_allowed`, `ossl_statem_export_early_allowed`, `ossl_statem_get_in_handshake`,
`ossl_statem_get_state`, `ossl_statem_in_error`, `ossl_statem_set_in_handshake`,
`ossl_statem_skip_early_data`.

Each specification and proof below is the output of `pcm_infer_fn` (`SepLogic.PCM.AutoInfer`)
on the function, as printed. The specification owns the cells the body touches and assumes
every pointer it dereferences valid and the cells disjoint, as its docstring says; the struct
layouts it uses are hypotheses. The proof is `pcm_run`.

These theorems are statements about the bodies in the PCM logic and are not conjuncts of the
project's safety goal (`OpenSSL/Safety.lean`).
-/

set_option maxRecDepth 100000
set_option maxHeartbeats 2000000

namespace OpenSSL.Proof.Inferred.SslStatemStatem

section

open C99 Machine C99.Sem C99.Spec C99.Proof C99.Logic SepLogic SepLogic.PCM

/-- `init_read_state_machine`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
The postcondition is weak: it says only that the result is canonical and does not hand the
footprint back. -/
def init_read_state_machine_inferred_spec (tags : TypeEnv) : PCMFnSpec where
  paramTys := OpenSSL.SslStatem.Statem.sourceTU_fn_init_read_state_machine.params.map (·.ty)
  retTy := OpenSSL.SslStatem.Statem.sourceTU_fn_init_read_state_machine.retTy
  ghost := BlockId × Nat
  pre := fun g args =>
    ⌜args = [.ptr g.1 (Int64.ofInt (g.2 : Int))] ∧ g.2 + 164 < ptrDiffLimit⌝ ∗
    PointsToAny tags g.1 (g.2 + 164) (.typedef "READ_STATE" (.int .u32))
  post := fun _ _ rv => ⌜PCMRetCanon OpenSSL.SslStatem.Statem.sourceTU_fn_init_read_state_machine.retTy rv⌝

theorem init_read_state_machine_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat}
    (hfl0 : fieldLayout? prog.tags (.structTy "ssl_connection_st") "statem" = some (152, (.typedef "OSSL_STATEM" (.structTy "ossl_statem_st"))))
    (hfl1 : fieldLayout? prog.tags (.structTy "ossl_statem_st") "read_state" = some (12, (.typedef "READ_STATE" (.int .u32))))
    (hen0 : enumConst? prog.tags "READ_STATE_HEADER" = some 0)
    (hgl0 : (prog.fnStatics "init_read_state_machine" ++ prog.globalEnv).lookup "READ_STATE_HEADER" = none) :
    PCMBodyValid prog cfg ext n "init_read_state_machine" OpenSSL.SslStatem.Statem.sourceTU_fn_init_read_state_machine (init_read_state_machine_inferred_spec prog.tags) := by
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

/-- `init_write_state_machine`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
The postcondition is weak: it says only that the result is canonical and does not hand the
footprint back. -/
def init_write_state_machine_inferred_spec (tags : TypeEnv) : PCMFnSpec where
  paramTys := OpenSSL.SslStatem.Statem.sourceTU_fn_init_write_state_machine.params.map (·.ty)
  retTy := OpenSSL.SslStatem.Statem.sourceTU_fn_init_write_state_machine.retTy
  ghost := BlockId × Nat
  pre := fun g args =>
    ⌜args = [.ptr g.1 (Int64.ofInt (g.2 : Int))] ∧ g.2 + 156 < ptrDiffLimit⌝ ∗
    PointsToAny tags g.1 (g.2 + 156) (.typedef "WRITE_STATE" (.int .u32))
  post := fun _ _ rv => ⌜PCMRetCanon OpenSSL.SslStatem.Statem.sourceTU_fn_init_write_state_machine.retTy rv⌝

theorem init_write_state_machine_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat}
    (hfl0 : fieldLayout? prog.tags (.structTy "ssl_connection_st") "statem" = some (152, (.typedef "OSSL_STATEM" (.structTy "ossl_statem_st"))))
    (hfl1 : fieldLayout? prog.tags (.structTy "ossl_statem_st") "write_state" = some (4, (.typedef "WRITE_STATE" (.int .u32))))
    (hen0 : enumConst? prog.tags "WRITE_STATE_TRANSITION" = some 0)
    (hgl0 : (prog.fnStatics "init_write_state_machine" ++ prog.globalEnv).lookup "WRITE_STATE_TRANSITION" = none) :
    PCMBodyValid prog cfg ext n "init_write_state_machine" OpenSSL.SslStatem.Statem.sourceTU_fn_init_write_state_machine (init_write_state_machine_inferred_spec prog.tags) := by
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

/-- `ossl_statem_app_data_allowed`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
The postcondition says that the result is canonical and hands the footprint back: a cell
that is only read as it was, any other cell without its value. -/
def ossl_statem_app_data_allowed_inferred_spec (tags : TypeEnv) : PCMFnSpec where
  paramTys := OpenSSL.SslStatem.Statem.sourceTU_fn_ossl_statem_app_data_allowed.params.map (·.ty)
  retTy := OpenSSL.SslStatem.Statem.sourceTU_fn_ossl_statem_app_data_allowed.retTy
  ghost := BlockId × Nat × Frac × BitVec 32 × BitVec 32 × BitVec 32 × BitVec 32 × BitVec 32
  pre := fun g args =>
    ⌜args = [.ptr g.1 (Int64.ofInt (g.2.1 : Int))] ∧ g.2.1 + 492 < ptrDiffLimit⌝ ∗
    PointsTo tags g.1 (g.2.1 + 120) g.2.2.1 (.int .i32) (.int .i32 g.2.2.2.1) ∗
    PointsTo tags g.1 (g.2.1 + 152) g.2.2.1 (.typedef "MSG_FLOW_STATE" (.int .u32)) (.int .u32 g.2.2.2.2.1) ∗
    PointsTo tags g.1 (g.2.1 + 172) g.2.2.1 (.typedef "OSSL_HANDSHAKE_STATE" (.int .u32)) (.int .u32 g.2.2.2.2.2.1) ∗
    PointsTo tags g.1 (g.2.1 + 484) g.2.2.1 (.int .i32) (.int .i32 g.2.2.2.2.2.2.1) ∗
    PointsTo tags g.1 (g.2.1 + 492) g.2.2.1 (.int .i32) (.int .i32 g.2.2.2.2.2.2.2)
  post := fun g _ rv =>
    ⌜PCMRetCanon OpenSSL.SslStatem.Statem.sourceTU_fn_ossl_statem_app_data_allowed.retTy rv⌝ ∗
    PointsTo tags g.1 (g.2.1 + 120) g.2.2.1 (.int .i32) (.int .i32 g.2.2.2.1) ∗
    PointsTo tags g.1 (g.2.1 + 152) g.2.2.1 (.typedef "MSG_FLOW_STATE" (.int .u32)) (.int .u32 g.2.2.2.2.1) ∗
    PointsTo tags g.1 (g.2.1 + 172) g.2.2.1 (.typedef "OSSL_HANDSHAKE_STATE" (.int .u32)) (.int .u32 g.2.2.2.2.2.1) ∗
    PointsTo tags g.1 (g.2.1 + 484) g.2.2.1 (.int .i32) (.int .i32 g.2.2.2.2.2.2.1) ∗
    PointsTo tags g.1 (g.2.1 + 492) g.2.2.1 (.int .i32) (.int .i32 g.2.2.2.2.2.2.2)

theorem ossl_statem_app_data_allowed_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat}
    (hfl0 : fieldLayout? prog.tags (.structTy "ssl_connection_st") "statem" = some (152, (.typedef "OSSL_STATEM" (.structTy "ossl_statem_st"))))
    (hfl1 : fieldLayout? prog.tags (.structTy "ossl_statem_st") "state" = some (0, (.typedef "MSG_FLOW_STATE" (.int .u32))))
    (hfl2 : fieldLayout? prog.tags (.structTy "ssl_connection_st") "s3" = some (368, (.anonStruct [("flags", (.int .i64)), ("server_random", (.array (.int .u8) (some 32))), ("client_random", (.array (.int .u8) (some 32))), ("handshake_buffer", (.ptr (.typedef "BIO" (.structTy "bio_st")))), ("handshake_dgst", (.ptr (.typedef "EVP_MD_CTX" (.structTy "evp_md_ctx_st")))), ("change_cipher_spec", (.int .i32)), ("warn_alert", (.int .i32)), ("fatal_alert", (.int .i32)), ("alert_dispatch", (.int .i32)), ("send_alert", (.array (.int .u8) (some 2))), ("app_fatal_alert", (.int .i32)), ("renegotiate", (.int .i32)), ("total_renegotiations", (.int .i32)), ("num_renegotiations", (.int .i32)), ("in_read_app_data", (.int .i32)), ("tmp", (.anonStruct [("finish_md", (.array (.int .u8) (some 128))), ("finish_md_len", (.typedef "size_t" (.int .u64))), ("peer_finish_md", (.array (.int .u8) (some 128))), ("peer_finish_md_len", (.typedef "size_t" (.int .u64))), ("message_size", (.typedef "size_t" (.int .u64))), ("message_type", (.int .i32)), ("record_epoch", (.typedef "uint64_t" (.typedef "__uint64_t" (.int .u64)))), ("record_seq_num", (.typedef "uint64_t" (.typedef "__uint64_t" (.int .u64)))), ("new_cipher", (.ptr (.const_ (.typedef "SSL_CIPHER" (.structTy "ssl_cipher_st"))))), ("pkey", (.ptr (.typedef "EVP_PKEY" (.structTy "evp_pkey_st")))), ("ks_pkey", (.array (.ptr (.typedef "EVP_PKEY" (.structTy "evp_pkey_st"))) (some 4))), ("ks_group_id", (.array (.typedef "uint16_t" (.typedef "__uint16_t" (.int .u16))) (some 4))), ("num_ks_pkey", (.typedef "size_t" (.int .u64))), ("cert_req", (.int .i32)), ("ctype", (.ptr (.typedef "uint8_t" (.typedef "__uint8_t" (.int .u8))))), ("ctype_len", (.typedef "size_t" (.int .u64))), ("peer_ca_names", (.ptr (.structTy "stack_st_X509_NAME"))), ("key_block_length", (.typedef "size_t" (.int .u64))), ("key_block", (.ptr (.int .u8))), ("new_sym_enc", (.ptr (.const_ (.typedef "EVP_CIPHER" (.structTy "evp_cipher_st"))))), ("new_sym_enc_sn", (.ptr (.const_ (.typedef "EVP_CIPHER" (.structTy "evp_cipher_st"))))), ("new_hash", (.ptr (.const_ (.typedef "EVP_MD" (.structTy "evp_md_st"))))), ("new_mac_pkey_type", (.int .i32)), ("new_mac_secret_size", (.typedef "size_t" (.int .u64))), ("new_compression", (.ptr (.const_ (.typedef "SSL_COMP" (.structTy "ssl_comp_st"))))), ("cert_request", (.int .i32)), ("ciphers_raw", (.ptr (.int .u8))), ("ciphers_rawlen", (.typedef "size_t" (.int .u64))), ("pms", (.ptr (.int .u8))), ("pmslen", (.typedef "size_t" (.int .u64))), ("psk", (.ptr (.int .u8))), ("psklen", (.typedef "size_t" (.int .u64))), ("sigalg", (.ptr (.const_ (.structTy "sigalg_lookup_st")))), ("cert", (.ptr (.typedef "CERT_PKEY" (.structTy "cert_pkey_st")))), ("pending_peer_chain", (.ptr (.structTy "stack_st_X509"))), ("pending_peer_rpk", (.ptr (.typedef "EVP_PKEY" (.structTy "evp_pkey_st")))), ("peer_sigalgs", (.ptr (.typedef "uint16_t" (.typedef "__uint16_t" (.int .u16))))), ("peer_cert_sigalgs", (.ptr (.typedef "uint16_t" (.typedef "__uint16_t" (.int .u16))))), ("peer_sigalgslen", (.typedef "size_t" (.int .u64))), ("peer_cert_sigalgslen", (.typedef "size_t" (.int .u64))), ("peer_sigalg", (.ptr (.const_ (.structTy "sigalg_lookup_st")))), ("valid_flags", (.ptr (.typedef "uint32_t" (.typedef "__uint32_t" (.int .u32))))), ("mask_k", (.typedef "uint32_t" (.typedef "__uint32_t" (.int .u32)))), ("mask_a", (.typedef "uint32_t" (.typedef "__uint32_t" (.int .u32)))), ("min_ver", (.int .i32)), ("max_ver", (.int .i32))])), ("previous_client_finished", (.array (.int .u8) (some 64))), ("previous_client_finished_len", (.typedef "size_t" (.int .u64))), ("previous_server_finished", (.array (.int .u8) (some 64))), ("previous_server_finished_len", (.typedef "size_t" (.int .u64))), ("send_connection_binding", (.int .i32)), ("npn_seen", (.int .i32)), ("alpn_selected", (.ptr (.int .u8))), ("alpn_selected_len", (.typedef "size_t" (.int .u64))), ("alpn_proposed", (.ptr (.int .u8))), ("alpn_proposed_len", (.typedef "size_t" (.int .u64))), ("alpn_sent", (.int .i32)), ("is_probably_safari", (.int .i8)), ("did_kex", (.int .i8)), ("group_id", (.typedef "uint16_t" (.typedef "__uint16_t" (.int .u16)))), ("peer_tmp", (.ptr (.typedef "EVP_PKEY" (.structTy "evp_pkey_st")))), ("group_id_candidate", (.typedef "uint16_t" (.typedef "__uint16_t" (.int .u16))))])))
    (hfl3 : fieldLayout? prog.tags (.anonStruct [("flags", (.int .i64)), ("server_random", (.array (.int .u8) (some 32))), ("client_random", (.array (.int .u8) (some 32))), ("handshake_buffer", (.ptr (.typedef "BIO" (.structTy "bio_st")))), ("handshake_dgst", (.ptr (.typedef "EVP_MD_CTX" (.structTy "evp_md_ctx_st")))), ("change_cipher_spec", (.int .i32)), ("warn_alert", (.int .i32)), ("fatal_alert", (.int .i32)), ("alert_dispatch", (.int .i32)), ("send_alert", (.array (.int .u8) (some 2))), ("app_fatal_alert", (.int .i32)), ("renegotiate", (.int .i32)), ("total_renegotiations", (.int .i32)), ("num_renegotiations", (.int .i32)), ("in_read_app_data", (.int .i32)), ("tmp", (.anonStruct [("finish_md", (.array (.int .u8) (some 128))), ("finish_md_len", (.typedef "size_t" (.int .u64))), ("peer_finish_md", (.array (.int .u8) (some 128))), ("peer_finish_md_len", (.typedef "size_t" (.int .u64))), ("message_size", (.typedef "size_t" (.int .u64))), ("message_type", (.int .i32)), ("record_epoch", (.typedef "uint64_t" (.typedef "__uint64_t" (.int .u64)))), ("record_seq_num", (.typedef "uint64_t" (.typedef "__uint64_t" (.int .u64)))), ("new_cipher", (.ptr (.const_ (.typedef "SSL_CIPHER" (.structTy "ssl_cipher_st"))))), ("pkey", (.ptr (.typedef "EVP_PKEY" (.structTy "evp_pkey_st")))), ("ks_pkey", (.array (.ptr (.typedef "EVP_PKEY" (.structTy "evp_pkey_st"))) (some 4))), ("ks_group_id", (.array (.typedef "uint16_t" (.typedef "__uint16_t" (.int .u16))) (some 4))), ("num_ks_pkey", (.typedef "size_t" (.int .u64))), ("cert_req", (.int .i32)), ("ctype", (.ptr (.typedef "uint8_t" (.typedef "__uint8_t" (.int .u8))))), ("ctype_len", (.typedef "size_t" (.int .u64))), ("peer_ca_names", (.ptr (.structTy "stack_st_X509_NAME"))), ("key_block_length", (.typedef "size_t" (.int .u64))), ("key_block", (.ptr (.int .u8))), ("new_sym_enc", (.ptr (.const_ (.typedef "EVP_CIPHER" (.structTy "evp_cipher_st"))))), ("new_sym_enc_sn", (.ptr (.const_ (.typedef "EVP_CIPHER" (.structTy "evp_cipher_st"))))), ("new_hash", (.ptr (.const_ (.typedef "EVP_MD" (.structTy "evp_md_st"))))), ("new_mac_pkey_type", (.int .i32)), ("new_mac_secret_size", (.typedef "size_t" (.int .u64))), ("new_compression", (.ptr (.const_ (.typedef "SSL_COMP" (.structTy "ssl_comp_st"))))), ("cert_request", (.int .i32)), ("ciphers_raw", (.ptr (.int .u8))), ("ciphers_rawlen", (.typedef "size_t" (.int .u64))), ("pms", (.ptr (.int .u8))), ("pmslen", (.typedef "size_t" (.int .u64))), ("psk", (.ptr (.int .u8))), ("psklen", (.typedef "size_t" (.int .u64))), ("sigalg", (.ptr (.const_ (.structTy "sigalg_lookup_st")))), ("cert", (.ptr (.typedef "CERT_PKEY" (.structTy "cert_pkey_st")))), ("pending_peer_chain", (.ptr (.structTy "stack_st_X509"))), ("pending_peer_rpk", (.ptr (.typedef "EVP_PKEY" (.structTy "evp_pkey_st")))), ("peer_sigalgs", (.ptr (.typedef "uint16_t" (.typedef "__uint16_t" (.int .u16))))), ("peer_cert_sigalgs", (.ptr (.typedef "uint16_t" (.typedef "__uint16_t" (.int .u16))))), ("peer_sigalgslen", (.typedef "size_t" (.int .u64))), ("peer_cert_sigalgslen", (.typedef "size_t" (.int .u64))), ("peer_sigalg", (.ptr (.const_ (.structTy "sigalg_lookup_st")))), ("valid_flags", (.ptr (.typedef "uint32_t" (.typedef "__uint32_t" (.int .u32))))), ("mask_k", (.typedef "uint32_t" (.typedef "__uint32_t" (.int .u32)))), ("mask_a", (.typedef "uint32_t" (.typedef "__uint32_t" (.int .u32)))), ("min_ver", (.int .i32)), ("max_ver", (.int .i32))])), ("previous_client_finished", (.array (.int .u8) (some 64))), ("previous_client_finished_len", (.typedef "size_t" (.int .u64))), ("previous_server_finished", (.array (.int .u8) (some 64))), ("previous_server_finished_len", (.typedef "size_t" (.int .u64))), ("send_connection_binding", (.int .i32)), ("npn_seen", (.int .i32)), ("alpn_selected", (.ptr (.int .u8))), ("alpn_selected_len", (.typedef "size_t" (.int .u64))), ("alpn_proposed", (.ptr (.int .u8))), ("alpn_proposed_len", (.typedef "size_t" (.int .u64))), ("alpn_sent", (.int .i32)), ("is_probably_safari", (.int .i8)), ("did_kex", (.int .i8)), ("group_id", (.typedef "uint16_t" (.typedef "__uint16_t" (.int .u16)))), ("peer_tmp", (.ptr (.typedef "EVP_PKEY" (.structTy "evp_pkey_st")))), ("group_id_candidate", (.typedef "uint16_t" (.typedef "__uint16_t" (.int .u16))))]) "in_read_app_data" = some (124, (.int .i32)))
    (hfl4 : fieldLayout? prog.tags (.anonStruct [("flags", (.int .i64)), ("server_random", (.array (.int .u8) (some 32))), ("client_random", (.array (.int .u8) (some 32))), ("handshake_buffer", (.ptr (.typedef "BIO" (.structTy "bio_st")))), ("handshake_dgst", (.ptr (.typedef "EVP_MD_CTX" (.structTy "evp_md_ctx_st")))), ("change_cipher_spec", (.int .i32)), ("warn_alert", (.int .i32)), ("fatal_alert", (.int .i32)), ("alert_dispatch", (.int .i32)), ("send_alert", (.array (.int .u8) (some 2))), ("app_fatal_alert", (.int .i32)), ("renegotiate", (.int .i32)), ("total_renegotiations", (.int .i32)), ("num_renegotiations", (.int .i32)), ("in_read_app_data", (.int .i32)), ("tmp", (.anonStruct [("finish_md", (.array (.int .u8) (some 128))), ("finish_md_len", (.typedef "size_t" (.int .u64))), ("peer_finish_md", (.array (.int .u8) (some 128))), ("peer_finish_md_len", (.typedef "size_t" (.int .u64))), ("message_size", (.typedef "size_t" (.int .u64))), ("message_type", (.int .i32)), ("record_epoch", (.typedef "uint64_t" (.typedef "__uint64_t" (.int .u64)))), ("record_seq_num", (.typedef "uint64_t" (.typedef "__uint64_t" (.int .u64)))), ("new_cipher", (.ptr (.const_ (.typedef "SSL_CIPHER" (.structTy "ssl_cipher_st"))))), ("pkey", (.ptr (.typedef "EVP_PKEY" (.structTy "evp_pkey_st")))), ("ks_pkey", (.array (.ptr (.typedef "EVP_PKEY" (.structTy "evp_pkey_st"))) (some 4))), ("ks_group_id", (.array (.typedef "uint16_t" (.typedef "__uint16_t" (.int .u16))) (some 4))), ("num_ks_pkey", (.typedef "size_t" (.int .u64))), ("cert_req", (.int .i32)), ("ctype", (.ptr (.typedef "uint8_t" (.typedef "__uint8_t" (.int .u8))))), ("ctype_len", (.typedef "size_t" (.int .u64))), ("peer_ca_names", (.ptr (.structTy "stack_st_X509_NAME"))), ("key_block_length", (.typedef "size_t" (.int .u64))), ("key_block", (.ptr (.int .u8))), ("new_sym_enc", (.ptr (.const_ (.typedef "EVP_CIPHER" (.structTy "evp_cipher_st"))))), ("new_sym_enc_sn", (.ptr (.const_ (.typedef "EVP_CIPHER" (.structTy "evp_cipher_st"))))), ("new_hash", (.ptr (.const_ (.typedef "EVP_MD" (.structTy "evp_md_st"))))), ("new_mac_pkey_type", (.int .i32)), ("new_mac_secret_size", (.typedef "size_t" (.int .u64))), ("new_compression", (.ptr (.const_ (.typedef "SSL_COMP" (.structTy "ssl_comp_st"))))), ("cert_request", (.int .i32)), ("ciphers_raw", (.ptr (.int .u8))), ("ciphers_rawlen", (.typedef "size_t" (.int .u64))), ("pms", (.ptr (.int .u8))), ("pmslen", (.typedef "size_t" (.int .u64))), ("psk", (.ptr (.int .u8))), ("psklen", (.typedef "size_t" (.int .u64))), ("sigalg", (.ptr (.const_ (.structTy "sigalg_lookup_st")))), ("cert", (.ptr (.typedef "CERT_PKEY" (.structTy "cert_pkey_st")))), ("pending_peer_chain", (.ptr (.structTy "stack_st_X509"))), ("pending_peer_rpk", (.ptr (.typedef "EVP_PKEY" (.structTy "evp_pkey_st")))), ("peer_sigalgs", (.ptr (.typedef "uint16_t" (.typedef "__uint16_t" (.int .u16))))), ("peer_cert_sigalgs", (.ptr (.typedef "uint16_t" (.typedef "__uint16_t" (.int .u16))))), ("peer_sigalgslen", (.typedef "size_t" (.int .u64))), ("peer_cert_sigalgslen", (.typedef "size_t" (.int .u64))), ("peer_sigalg", (.ptr (.const_ (.structTy "sigalg_lookup_st")))), ("valid_flags", (.ptr (.typedef "uint32_t" (.typedef "__uint32_t" (.int .u32))))), ("mask_k", (.typedef "uint32_t" (.typedef "__uint32_t" (.int .u32)))), ("mask_a", (.typedef "uint32_t" (.typedef "__uint32_t" (.int .u32)))), ("min_ver", (.int .i32)), ("max_ver", (.int .i32))])), ("previous_client_finished", (.array (.int .u8) (some 64))), ("previous_client_finished_len", (.typedef "size_t" (.int .u64))), ("previous_server_finished", (.array (.int .u8) (some 64))), ("previous_server_finished_len", (.typedef "size_t" (.int .u64))), ("send_connection_binding", (.int .i32)), ("npn_seen", (.int .i32)), ("alpn_selected", (.ptr (.int .u8))), ("alpn_selected_len", (.typedef "size_t" (.int .u64))), ("alpn_proposed", (.ptr (.int .u8))), ("alpn_proposed_len", (.typedef "size_t" (.int .u64))), ("alpn_sent", (.int .i32)), ("is_probably_safari", (.int .i8)), ("did_kex", (.int .i8)), ("group_id", (.typedef "uint16_t" (.typedef "__uint16_t" (.int .u16)))), ("peer_tmp", (.ptr (.typedef "EVP_PKEY" (.structTy "evp_pkey_st")))), ("group_id_candidate", (.typedef "uint16_t" (.typedef "__uint16_t" (.int .u16))))]) "total_renegotiations" = some (116, (.int .i32)))
    (hfl5 : fieldLayout? prog.tags (.structTy "ssl_connection_st") "server" = some (120, (.int .i32)))
    (hfl6 : fieldLayout? prog.tags (.structTy "ossl_statem_st") "hand_state" = some (20, (.typedef "OSSL_HANDSHAKE_STATE" (.int .u32))))
    (hen0 : enumConst? prog.tags "MSG_FLOW_UNINITED" = some 0)
    (hgl0 : (prog.fnStatics "ossl_statem_app_data_allowed" ++ prog.globalEnv).lookup "MSG_FLOW_UNINITED" = none)
    (hen1 : enumConst? prog.tags "TLS_ST_BEFORE" = some 0)
    (hgl1 : (prog.fnStatics "ossl_statem_app_data_allowed" ++ prog.globalEnv).lookup "TLS_ST_BEFORE" = none)
    (hen2 : enumConst? prog.tags "TLS_ST_SR_CLNT_HELLO" = some 22)
    (hgl2 : (prog.fnStatics "ossl_statem_app_data_allowed" ++ prog.globalEnv).lookup "TLS_ST_SR_CLNT_HELLO" = none)
    (hen3 : enumConst? prog.tags "TLS_ST_CW_CLNT_HELLO" = some 13)
    (hgl3 : (prog.fnStatics "ossl_statem_app_data_allowed" ++ prog.globalEnv).lookup "TLS_ST_CW_CLNT_HELLO" = none) :
    PCMBodyValid prog cfg ext n "ossl_statem_app_data_allowed" OpenSSL.SslStatem.Statem.sourceTU_fn_ossl_statem_app_data_allowed (ossl_statem_app_data_allowed_inferred_spec prog.tags) := by
  pcm_enter
  rcases _g with ⟨b0, o0, q, v3, v0, v4, v2, v1⟩
  have ⟨⟨heq, _hlim0⟩, _hSt⟩ := _hSt.elim_pure_sep_right
  dsimp only at heq _hSt _hlim0
  injection heq with _ha0 _
  subst _ha0
  pcm_run

end

section

open C99 Machine C99.Sem C99.Spec C99.Proof C99.Logic SepLogic SepLogic.PCM

/-- `ossl_statem_export_allowed`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
The postcondition says that the result is canonical and hands the footprint back: a cell
that is only read as it was, any other cell without its value. -/
def ossl_statem_export_allowed_inferred_spec (tags : TypeEnv) : PCMFnSpec where
  paramTys := OpenSSL.SslStatem.Statem.sourceTU_fn_ossl_statem_export_allowed.params.map (·.ty)
  retTy := OpenSSL.SslStatem.Statem.sourceTU_fn_ossl_statem_export_allowed.retTy
  ghost := BlockId × Nat × Frac × BitVec 32 × BitVec 64
  pre := fun g args =>
    ⌜args = [.ptr g.1 (Int64.ofInt (g.2.1 : Int))] ∧ g.2.1 + 1248 < ptrDiffLimit⌝ ∗
    PointsTo tags g.1 (g.2.1 + 172) g.2.2.1 (.typedef "OSSL_HANDSHAKE_STATE" (.int .u32)) (.int .u32 g.2.2.2.1) ∗
    PointsTo tags g.1 (g.2.1 + 1248) g.2.2.1 (.typedef "size_t" (.int .u64)) (.int .u64 g.2.2.2.2)
  post := fun g _ rv =>
    ⌜PCMRetCanon OpenSSL.SslStatem.Statem.sourceTU_fn_ossl_statem_export_allowed.retTy rv⌝ ∗
    PointsTo tags g.1 (g.2.1 + 172) g.2.2.1 (.typedef "OSSL_HANDSHAKE_STATE" (.int .u32)) (.int .u32 g.2.2.2.1) ∗
    PointsTo tags g.1 (g.2.1 + 1248) g.2.2.1 (.typedef "size_t" (.int .u64)) (.int .u64 g.2.2.2.2)

theorem ossl_statem_export_allowed_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat}
    (hfl0 : fieldLayout? prog.tags (.structTy "ssl_connection_st") "s3" = some (368, (.anonStruct [("flags", (.int .i64)), ("server_random", (.array (.int .u8) (some 32))), ("client_random", (.array (.int .u8) (some 32))), ("handshake_buffer", (.ptr (.typedef "BIO" (.structTy "bio_st")))), ("handshake_dgst", (.ptr (.typedef "EVP_MD_CTX" (.structTy "evp_md_ctx_st")))), ("change_cipher_spec", (.int .i32)), ("warn_alert", (.int .i32)), ("fatal_alert", (.int .i32)), ("alert_dispatch", (.int .i32)), ("send_alert", (.array (.int .u8) (some 2))), ("app_fatal_alert", (.int .i32)), ("renegotiate", (.int .i32)), ("total_renegotiations", (.int .i32)), ("num_renegotiations", (.int .i32)), ("in_read_app_data", (.int .i32)), ("tmp", (.anonStruct [("finish_md", (.array (.int .u8) (some 128))), ("finish_md_len", (.typedef "size_t" (.int .u64))), ("peer_finish_md", (.array (.int .u8) (some 128))), ("peer_finish_md_len", (.typedef "size_t" (.int .u64))), ("message_size", (.typedef "size_t" (.int .u64))), ("message_type", (.int .i32)), ("record_epoch", (.typedef "uint64_t" (.typedef "__uint64_t" (.int .u64)))), ("record_seq_num", (.typedef "uint64_t" (.typedef "__uint64_t" (.int .u64)))), ("new_cipher", (.ptr (.const_ (.typedef "SSL_CIPHER" (.structTy "ssl_cipher_st"))))), ("pkey", (.ptr (.typedef "EVP_PKEY" (.structTy "evp_pkey_st")))), ("ks_pkey", (.array (.ptr (.typedef "EVP_PKEY" (.structTy "evp_pkey_st"))) (some 4))), ("ks_group_id", (.array (.typedef "uint16_t" (.typedef "__uint16_t" (.int .u16))) (some 4))), ("num_ks_pkey", (.typedef "size_t" (.int .u64))), ("cert_req", (.int .i32)), ("ctype", (.ptr (.typedef "uint8_t" (.typedef "__uint8_t" (.int .u8))))), ("ctype_len", (.typedef "size_t" (.int .u64))), ("peer_ca_names", (.ptr (.structTy "stack_st_X509_NAME"))), ("key_block_length", (.typedef "size_t" (.int .u64))), ("key_block", (.ptr (.int .u8))), ("new_sym_enc", (.ptr (.const_ (.typedef "EVP_CIPHER" (.structTy "evp_cipher_st"))))), ("new_sym_enc_sn", (.ptr (.const_ (.typedef "EVP_CIPHER" (.structTy "evp_cipher_st"))))), ("new_hash", (.ptr (.const_ (.typedef "EVP_MD" (.structTy "evp_md_st"))))), ("new_mac_pkey_type", (.int .i32)), ("new_mac_secret_size", (.typedef "size_t" (.int .u64))), ("new_compression", (.ptr (.const_ (.typedef "SSL_COMP" (.structTy "ssl_comp_st"))))), ("cert_request", (.int .i32)), ("ciphers_raw", (.ptr (.int .u8))), ("ciphers_rawlen", (.typedef "size_t" (.int .u64))), ("pms", (.ptr (.int .u8))), ("pmslen", (.typedef "size_t" (.int .u64))), ("psk", (.ptr (.int .u8))), ("psklen", (.typedef "size_t" (.int .u64))), ("sigalg", (.ptr (.const_ (.structTy "sigalg_lookup_st")))), ("cert", (.ptr (.typedef "CERT_PKEY" (.structTy "cert_pkey_st")))), ("pending_peer_chain", (.ptr (.structTy "stack_st_X509"))), ("pending_peer_rpk", (.ptr (.typedef "EVP_PKEY" (.structTy "evp_pkey_st")))), ("peer_sigalgs", (.ptr (.typedef "uint16_t" (.typedef "__uint16_t" (.int .u16))))), ("peer_cert_sigalgs", (.ptr (.typedef "uint16_t" (.typedef "__uint16_t" (.int .u16))))), ("peer_sigalgslen", (.typedef "size_t" (.int .u64))), ("peer_cert_sigalgslen", (.typedef "size_t" (.int .u64))), ("peer_sigalg", (.ptr (.const_ (.structTy "sigalg_lookup_st")))), ("valid_flags", (.ptr (.typedef "uint32_t" (.typedef "__uint32_t" (.int .u32))))), ("mask_k", (.typedef "uint32_t" (.typedef "__uint32_t" (.int .u32)))), ("mask_a", (.typedef "uint32_t" (.typedef "__uint32_t" (.int .u32)))), ("min_ver", (.int .i32)), ("max_ver", (.int .i32))])), ("previous_client_finished", (.array (.int .u8) (some 64))), ("previous_client_finished_len", (.typedef "size_t" (.int .u64))), ("previous_server_finished", (.array (.int .u8) (some 64))), ("previous_server_finished_len", (.typedef "size_t" (.int .u64))), ("send_connection_binding", (.int .i32)), ("npn_seen", (.int .i32)), ("alpn_selected", (.ptr (.int .u8))), ("alpn_selected_len", (.typedef "size_t" (.int .u64))), ("alpn_proposed", (.ptr (.int .u8))), ("alpn_proposed_len", (.typedef "size_t" (.int .u64))), ("alpn_sent", (.int .i32)), ("is_probably_safari", (.int .i8)), ("did_kex", (.int .i8)), ("group_id", (.typedef "uint16_t" (.typedef "__uint16_t" (.int .u16)))), ("peer_tmp", (.ptr (.typedef "EVP_PKEY" (.structTy "evp_pkey_st")))), ("group_id_candidate", (.typedef "uint16_t" (.typedef "__uint16_t" (.int .u16))))])))
    (hfl1 : fieldLayout? prog.tags (.anonStruct [("flags", (.int .i64)), ("server_random", (.array (.int .u8) (some 32))), ("client_random", (.array (.int .u8) (some 32))), ("handshake_buffer", (.ptr (.typedef "BIO" (.structTy "bio_st")))), ("handshake_dgst", (.ptr (.typedef "EVP_MD_CTX" (.structTy "evp_md_ctx_st")))), ("change_cipher_spec", (.int .i32)), ("warn_alert", (.int .i32)), ("fatal_alert", (.int .i32)), ("alert_dispatch", (.int .i32)), ("send_alert", (.array (.int .u8) (some 2))), ("app_fatal_alert", (.int .i32)), ("renegotiate", (.int .i32)), ("total_renegotiations", (.int .i32)), ("num_renegotiations", (.int .i32)), ("in_read_app_data", (.int .i32)), ("tmp", (.anonStruct [("finish_md", (.array (.int .u8) (some 128))), ("finish_md_len", (.typedef "size_t" (.int .u64))), ("peer_finish_md", (.array (.int .u8) (some 128))), ("peer_finish_md_len", (.typedef "size_t" (.int .u64))), ("message_size", (.typedef "size_t" (.int .u64))), ("message_type", (.int .i32)), ("record_epoch", (.typedef "uint64_t" (.typedef "__uint64_t" (.int .u64)))), ("record_seq_num", (.typedef "uint64_t" (.typedef "__uint64_t" (.int .u64)))), ("new_cipher", (.ptr (.const_ (.typedef "SSL_CIPHER" (.structTy "ssl_cipher_st"))))), ("pkey", (.ptr (.typedef "EVP_PKEY" (.structTy "evp_pkey_st")))), ("ks_pkey", (.array (.ptr (.typedef "EVP_PKEY" (.structTy "evp_pkey_st"))) (some 4))), ("ks_group_id", (.array (.typedef "uint16_t" (.typedef "__uint16_t" (.int .u16))) (some 4))), ("num_ks_pkey", (.typedef "size_t" (.int .u64))), ("cert_req", (.int .i32)), ("ctype", (.ptr (.typedef "uint8_t" (.typedef "__uint8_t" (.int .u8))))), ("ctype_len", (.typedef "size_t" (.int .u64))), ("peer_ca_names", (.ptr (.structTy "stack_st_X509_NAME"))), ("key_block_length", (.typedef "size_t" (.int .u64))), ("key_block", (.ptr (.int .u8))), ("new_sym_enc", (.ptr (.const_ (.typedef "EVP_CIPHER" (.structTy "evp_cipher_st"))))), ("new_sym_enc_sn", (.ptr (.const_ (.typedef "EVP_CIPHER" (.structTy "evp_cipher_st"))))), ("new_hash", (.ptr (.const_ (.typedef "EVP_MD" (.structTy "evp_md_st"))))), ("new_mac_pkey_type", (.int .i32)), ("new_mac_secret_size", (.typedef "size_t" (.int .u64))), ("new_compression", (.ptr (.const_ (.typedef "SSL_COMP" (.structTy "ssl_comp_st"))))), ("cert_request", (.int .i32)), ("ciphers_raw", (.ptr (.int .u8))), ("ciphers_rawlen", (.typedef "size_t" (.int .u64))), ("pms", (.ptr (.int .u8))), ("pmslen", (.typedef "size_t" (.int .u64))), ("psk", (.ptr (.int .u8))), ("psklen", (.typedef "size_t" (.int .u64))), ("sigalg", (.ptr (.const_ (.structTy "sigalg_lookup_st")))), ("cert", (.ptr (.typedef "CERT_PKEY" (.structTy "cert_pkey_st")))), ("pending_peer_chain", (.ptr (.structTy "stack_st_X509"))), ("pending_peer_rpk", (.ptr (.typedef "EVP_PKEY" (.structTy "evp_pkey_st")))), ("peer_sigalgs", (.ptr (.typedef "uint16_t" (.typedef "__uint16_t" (.int .u16))))), ("peer_cert_sigalgs", (.ptr (.typedef "uint16_t" (.typedef "__uint16_t" (.int .u16))))), ("peer_sigalgslen", (.typedef "size_t" (.int .u64))), ("peer_cert_sigalgslen", (.typedef "size_t" (.int .u64))), ("peer_sigalg", (.ptr (.const_ (.structTy "sigalg_lookup_st")))), ("valid_flags", (.ptr (.typedef "uint32_t" (.typedef "__uint32_t" (.int .u32))))), ("mask_k", (.typedef "uint32_t" (.typedef "__uint32_t" (.int .u32)))), ("mask_a", (.typedef "uint32_t" (.typedef "__uint32_t" (.int .u32)))), ("min_ver", (.int .i32)), ("max_ver", (.int .i32))])), ("previous_client_finished", (.array (.int .u8) (some 64))), ("previous_client_finished_len", (.typedef "size_t" (.int .u64))), ("previous_server_finished", (.array (.int .u8) (some 64))), ("previous_server_finished_len", (.typedef "size_t" (.int .u64))), ("send_connection_binding", (.int .i32)), ("npn_seen", (.int .i32)), ("alpn_selected", (.ptr (.int .u8))), ("alpn_selected_len", (.typedef "size_t" (.int .u64))), ("alpn_proposed", (.ptr (.int .u8))), ("alpn_proposed_len", (.typedef "size_t" (.int .u64))), ("alpn_sent", (.int .i32)), ("is_probably_safari", (.int .i8)), ("did_kex", (.int .i8)), ("group_id", (.typedef "uint16_t" (.typedef "__uint16_t" (.int .u16)))), ("peer_tmp", (.ptr (.typedef "EVP_PKEY" (.structTy "evp_pkey_st")))), ("group_id_candidate", (.typedef "uint16_t" (.typedef "__uint16_t" (.int .u16))))]) "previous_server_finished_len" = some (880, (.typedef "size_t" (.int .u64))))
    (hfl2 : fieldLayout? prog.tags (.structTy "ssl_connection_st") "statem" = some (152, (.typedef "OSSL_STATEM" (.structTy "ossl_statem_st"))))
    (hfl3 : fieldLayout? prog.tags (.structTy "ossl_statem_st") "hand_state" = some (20, (.typedef "OSSL_HANDSHAKE_STATE" (.int .u32))))
    (hen0 : enumConst? prog.tags "TLS_ST_SW_FINISHED" = some 40)
    (hgl0 : (prog.fnStatics "ossl_statem_export_allowed" ++ prog.globalEnv).lookup "TLS_ST_SW_FINISHED" = none) :
    PCMBodyValid prog cfg ext n "ossl_statem_export_allowed" OpenSSL.SslStatem.Statem.sourceTU_fn_ossl_statem_export_allowed (ossl_statem_export_allowed_inferred_spec prog.tags) := by
  pcm_enter
  rcases _g with ⟨b0, o0, q, v1, v0⟩
  have ⟨⟨heq, _hlim0⟩, _hSt⟩ := _hSt.elim_pure_sep_right
  dsimp only at heq _hSt _hlim0
  injection heq with _ha0 _
  subst _ha0
  pcm_run

end

section

open C99 Machine C99.Sem C99.Spec C99.Proof C99.Logic SepLogic SepLogic.PCM

/-- `ossl_statem_export_early_allowed`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
The postcondition says that the result is canonical and hands the footprint back: a cell
that is only read as it was, any other cell without its value. -/
def ossl_statem_export_early_allowed_inferred_spec (tags : TypeEnv) : PCMFnSpec where
  paramTys := OpenSSL.SslStatem.Statem.sourceTU_fn_ossl_statem_export_early_allowed.params.map (·.ty)
  retTy := OpenSSL.SslStatem.Statem.sourceTU_fn_ossl_statem_export_early_allowed.retTy
  ghost := BlockId × Nat × Frac × BitVec 8
  pre := fun g args =>
    ⌜args = [.ptr g.1 (Int64.ofInt (g.2.1 : Int))] ∧ g.2.1 + 3424 < ptrDiffLimit ∧ g.2.2.2.toNat ≤ 1⌝ ∗
    PointsTo tags g.1 (g.2.1 + 3424) g.2.2.1 (.int .u8) (.int .u8 g.2.2.2)
  post := fun g _ rv =>
    ⌜PCMRetCanon OpenSSL.SslStatem.Statem.sourceTU_fn_ossl_statem_export_early_allowed.retTy rv⌝ ∗
    PointsTo tags g.1 (g.2.1 + 3424) g.2.2.1 (.int .u8) (.int .u8 g.2.2.2)

theorem ossl_statem_export_early_allowed_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat}
    (hfl0 : fieldLayout? prog.tags (.structTy "ssl_connection_st") "ext" = some (2624, (.anonStruct [("extflags", (.array (.typedef "uint8_t" (.typedef "__uint8_t" (.int .u8))) (some 32))), ("debug_cb", (.fnPtr .void [(.ptr (.typedef "SSL" (.structTy "ssl_st"))), (.int .i32), (.int .i32), (.ptr (.const_ (.int .u8))), (.int .i32), (.ptr .void)] false)), ("debug_arg", (.ptr .void)), ("hostname", (.ptr (.int .i8))), ("status_type", (.int .i32)), ("scts", (.ptr (.int .u8))), ("scts_len", (.typedef "uint16_t" (.typedef "__uint16_t" (.int .u16)))), ("ocsp", (.anonStruct [("ids", (.ptr (.structTy "stack_st_OCSP_RESPID"))), ("exts", (.ptr (.typedef "X509_EXTENSIONS" (.structTy "stack_st_X509_EXTENSION")))), ("resp", (.ptr (.int .u8))), ("resp_len", (.typedef "size_t" (.int .u64))), ("resp_ex", (.ptr (.structTy "stack_st_OCSP_RESPONSE")))])), ("extra_tickets_expected", (.int .i32)), ("peer_ecpointformats_len", (.typedef "size_t" (.int .u64))), ("peer_ecpointformats", (.ptr (.int .u8))), ("supportedgroups_len", (.typedef "size_t" (.int .u64))), ("supportedgroups", (.ptr (.typedef "uint16_t" (.typedef "__uint16_t" (.int .u16))))), ("peer_supportedgroups_len", (.typedef "size_t" (.int .u64))), ("peer_supportedgroups", (.ptr (.typedef "uint16_t" (.typedef "__uint16_t" (.int .u16))))), ("keyshares_len", (.typedef "size_t" (.int .u64))), ("keyshares", (.ptr (.typedef "uint16_t" (.typedef "__uint16_t" (.int .u16))))), ("tuples_len", (.typedef "size_t" (.int .u64))), ("tuples", (.ptr (.typedef "size_t" (.int .u64)))), ("session_ticket", (.ptr (.typedef "TLS_SESSION_TICKET_EXT" (.structTy "tls_session_ticket_ext_st")))), ("session_ticket_cb", (.typedef "tls_session_ticket_ext_cb_fn" (.fnPtr (.int .i32) [(.ptr (.typedef "SSL" (.structTy "ssl_st"))), (.ptr (.const_ (.int .u8))), (.int .i32), (.ptr .void)] false))), ("session_ticket_cb_arg", (.ptr .void)), ("session_secret_cb", (.typedef "tls_session_secret_cb_fn" (.fnPtr (.int .i32) [(.ptr (.typedef "SSL" (.structTy "ssl_st"))), (.ptr .void), (.ptr (.int .i32)), (.ptr (.structTy "stack_st_SSL_CIPHER")), (.ptr (.ptr (.const_ (.typedef "SSL_CIPHER" (.structTy "ssl_cipher_st"))))), (.ptr .void)] false))), ("session_secret_cb_arg", (.ptr .void)), ("alpn", (.ptr (.int .u8))), ("alpn_len", (.typedef "size_t" (.int .u64))), ("npn", (.ptr (.int .u8))), ("npn_len", (.typedef "size_t" (.int .u64))), ("psk_kex_mode", (.int .i32)), ("early_data", (.int .i32)), ("tls13_cookie", (.ptr (.int .u8))), ("tls13_cookie_len", (.typedef "size_t" (.int .u64))), ("max_fragment_len_mode", (.typedef "uint8_t" (.typedef "__uint8_t" (.int .u8)))), ("tick_identity", (.int .i32)), ("tick_age_ms", (.typedef "uint32_t" (.typedef "__uint32_t" (.int .u32)))), ("early_data_session", (.ptr (.typedef "SSL_SESSION" (.structTy "ssl_session_st")))), ("compress_certificate_from_peer", (.array (.int .i32) (some 4))), ("client_cert_type", (.typedef "uint8_t" (.typedef "__uint8_t" (.int .u8)))), ("client_cert_type_ctos", (.typedef "uint8_t" (.typedef "__uint8_t" (.int .u8)))), ("server_cert_type", (.typedef "uint8_t" (.typedef "__uint8_t" (.int .u8)))), ("server_cert_type_ctos", (.typedef "uint8_t" (.typedef "__uint8_t" (.int .u8)))), ("ech", (.typedef "OSSL_ECH_CONN" (.structTy "ossl_ech_conn_st"))), ("grease_seed", (.array (.typedef "uint8_t" (.typedef "__uint8_t" (.int .u8))) (some 6))), ("grease_seeded", .bool), ("status_expected", .bool), ("ticket_expected", .bool), ("use_etm", .bool), ("early_data_ok", .bool), ("early_data_suppressed", .bool), ("tick_age_checked", .bool), ("tick_age_ok", .bool), ("psk_resumption_offered", .bool), ("early_secret_derived", .bool), ("early_exporter_ready", .bool), ("cookieok", .bool), ("compress_certificate_sent", .bool)])))
    (hfl1 : fieldLayout? prog.tags (.anonStruct [("extflags", (.array (.typedef "uint8_t" (.typedef "__uint8_t" (.int .u8))) (some 32))), ("debug_cb", (.fnPtr .void [(.ptr (.typedef "SSL" (.structTy "ssl_st"))), (.int .i32), (.int .i32), (.ptr (.const_ (.int .u8))), (.int .i32), (.ptr .void)] false)), ("debug_arg", (.ptr .void)), ("hostname", (.ptr (.int .i8))), ("status_type", (.int .i32)), ("scts", (.ptr (.int .u8))), ("scts_len", (.typedef "uint16_t" (.typedef "__uint16_t" (.int .u16)))), ("ocsp", (.anonStruct [("ids", (.ptr (.structTy "stack_st_OCSP_RESPID"))), ("exts", (.ptr (.typedef "X509_EXTENSIONS" (.structTy "stack_st_X509_EXTENSION")))), ("resp", (.ptr (.int .u8))), ("resp_len", (.typedef "size_t" (.int .u64))), ("resp_ex", (.ptr (.structTy "stack_st_OCSP_RESPONSE")))])), ("extra_tickets_expected", (.int .i32)), ("peer_ecpointformats_len", (.typedef "size_t" (.int .u64))), ("peer_ecpointformats", (.ptr (.int .u8))), ("supportedgroups_len", (.typedef "size_t" (.int .u64))), ("supportedgroups", (.ptr (.typedef "uint16_t" (.typedef "__uint16_t" (.int .u16))))), ("peer_supportedgroups_len", (.typedef "size_t" (.int .u64))), ("peer_supportedgroups", (.ptr (.typedef "uint16_t" (.typedef "__uint16_t" (.int .u16))))), ("keyshares_len", (.typedef "size_t" (.int .u64))), ("keyshares", (.ptr (.typedef "uint16_t" (.typedef "__uint16_t" (.int .u16))))), ("tuples_len", (.typedef "size_t" (.int .u64))), ("tuples", (.ptr (.typedef "size_t" (.int .u64)))), ("session_ticket", (.ptr (.typedef "TLS_SESSION_TICKET_EXT" (.structTy "tls_session_ticket_ext_st")))), ("session_ticket_cb", (.typedef "tls_session_ticket_ext_cb_fn" (.fnPtr (.int .i32) [(.ptr (.typedef "SSL" (.structTy "ssl_st"))), (.ptr (.const_ (.int .u8))), (.int .i32), (.ptr .void)] false))), ("session_ticket_cb_arg", (.ptr .void)), ("session_secret_cb", (.typedef "tls_session_secret_cb_fn" (.fnPtr (.int .i32) [(.ptr (.typedef "SSL" (.structTy "ssl_st"))), (.ptr .void), (.ptr (.int .i32)), (.ptr (.structTy "stack_st_SSL_CIPHER")), (.ptr (.ptr (.const_ (.typedef "SSL_CIPHER" (.structTy "ssl_cipher_st"))))), (.ptr .void)] false))), ("session_secret_cb_arg", (.ptr .void)), ("alpn", (.ptr (.int .u8))), ("alpn_len", (.typedef "size_t" (.int .u64))), ("npn", (.ptr (.int .u8))), ("npn_len", (.typedef "size_t" (.int .u64))), ("psk_kex_mode", (.int .i32)), ("early_data", (.int .i32)), ("tls13_cookie", (.ptr (.int .u8))), ("tls13_cookie_len", (.typedef "size_t" (.int .u64))), ("max_fragment_len_mode", (.typedef "uint8_t" (.typedef "__uint8_t" (.int .u8)))), ("tick_identity", (.int .i32)), ("tick_age_ms", (.typedef "uint32_t" (.typedef "__uint32_t" (.int .u32)))), ("early_data_session", (.ptr (.typedef "SSL_SESSION" (.structTy "ssl_session_st")))), ("compress_certificate_from_peer", (.array (.int .i32) (some 4))), ("client_cert_type", (.typedef "uint8_t" (.typedef "__uint8_t" (.int .u8)))), ("client_cert_type_ctos", (.typedef "uint8_t" (.typedef "__uint8_t" (.int .u8)))), ("server_cert_type", (.typedef "uint8_t" (.typedef "__uint8_t" (.int .u8)))), ("server_cert_type_ctos", (.typedef "uint8_t" (.typedef "__uint8_t" (.int .u8)))), ("ech", (.typedef "OSSL_ECH_CONN" (.structTy "ossl_ech_conn_st"))), ("grease_seed", (.array (.typedef "uint8_t" (.typedef "__uint8_t" (.int .u8))) (some 6))), ("grease_seeded", .bool), ("status_expected", .bool), ("ticket_expected", .bool), ("use_etm", .bool), ("early_data_ok", .bool), ("early_data_suppressed", .bool), ("tick_age_checked", .bool), ("tick_age_ok", .bool), ("psk_resumption_offered", .bool), ("early_secret_derived", .bool), ("early_exporter_ready", .bool), ("cookieok", .bool), ("compress_certificate_sent", .bool)]) "early_exporter_ready" = some (800, .bool)) :
    PCMBodyValid prog cfg ext n "ossl_statem_export_early_allowed" OpenSSL.SslStatem.Statem.sourceTU_fn_ossl_statem_export_early_allowed (ossl_statem_export_early_allowed_inferred_spec prog.tags) := by
  pcm_enter
  rcases _g with ⟨b0, o0, q, v0⟩
  have ⟨⟨heq, _hlim0, _hlim1⟩, _hSt⟩ := _hSt.elim_pure_sep_right
  dsimp only at heq _hSt _hlim0 _hlim1
  injection heq with _ha0 _
  subst _ha0
  pcm_run

end

section

open C99 Machine C99.Sem C99.Spec C99.Proof C99.Logic SepLogic SepLogic.PCM

/-- `ossl_statem_get_in_handshake`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
The postcondition says that the result is canonical and hands the footprint back: a cell
that is only read as it was, any other cell without its value. -/
def ossl_statem_get_in_handshake_inferred_spec (tags : TypeEnv) : PCMFnSpec where
  paramTys := OpenSSL.SslStatem.Statem.sourceTU_fn_ossl_statem_get_in_handshake.params.map (·.ty)
  retTy := OpenSSL.SslStatem.Statem.sourceTU_fn_ossl_statem_get_in_handshake.retTy
  ghost := BlockId × Nat × Frac × BitVec 32
  pre := fun g args =>
    ⌜args = [.ptr g.1 (Int64.ofInt (g.2.1 : Int))] ∧ g.2.1 + 204 < ptrDiffLimit⌝ ∗
    PointsTo tags g.1 (g.2.1 + 204) g.2.2.1 (.int .i32) (.int .i32 g.2.2.2)
  post := fun g _ rv =>
    ⌜PCMRetCanon OpenSSL.SslStatem.Statem.sourceTU_fn_ossl_statem_get_in_handshake.retTy rv⌝ ∗
    PointsTo tags g.1 (g.2.1 + 204) g.2.2.1 (.int .i32) (.int .i32 g.2.2.2)

theorem ossl_statem_get_in_handshake_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat}
    (hfl0 : fieldLayout? prog.tags (.structTy "ssl_connection_st") "statem" = some (152, (.typedef "OSSL_STATEM" (.structTy "ossl_statem_st"))))
    (hfl1 : fieldLayout? prog.tags (.structTy "ossl_statem_st") "in_handshake" = some (52, (.int .i32))) :
    PCMBodyValid prog cfg ext n "ossl_statem_get_in_handshake" OpenSSL.SslStatem.Statem.sourceTU_fn_ossl_statem_get_in_handshake (ossl_statem_get_in_handshake_inferred_spec prog.tags) := by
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

/-- `ossl_statem_get_state`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
The postcondition says that the result is canonical and hands the footprint back: a cell
that is only read as it was, any other cell without its value. -/
def ossl_statem_get_state_inferred_spec (tags : TypeEnv) : PCMFnSpec where
  paramTys := OpenSSL.SslStatem.Statem.sourceTU_fn_ossl_statem_get_state.params.map (·.ty)
  retTy := OpenSSL.SslStatem.Statem.sourceTU_fn_ossl_statem_get_state.retTy
  ghost := BlockId × Nat × Frac × BitVec 32
  pre := fun g args =>
    ⌜args = [.ptr g.1 (Int64.ofInt (g.2.1 : Int))] ∧ g.2.1 + 172 < ptrDiffLimit⌝ ∗
    PointsTo tags g.1 (g.2.1 + 172) g.2.2.1 (.typedef "OSSL_HANDSHAKE_STATE" (.int .u32)) (.int .u32 g.2.2.2)
  post := fun g _ rv =>
    ⌜PCMRetCanon OpenSSL.SslStatem.Statem.sourceTU_fn_ossl_statem_get_state.retTy rv⌝ ∗
    PointsTo tags g.1 (g.2.1 + 172) g.2.2.1 (.typedef "OSSL_HANDSHAKE_STATE" (.int .u32)) (.int .u32 g.2.2.2)

theorem ossl_statem_get_state_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat}
    (hfl0 : fieldLayout? prog.tags (.structTy "ssl_connection_st") "statem" = some (152, (.typedef "OSSL_STATEM" (.structTy "ossl_statem_st"))))
    (hfl1 : fieldLayout? prog.tags (.structTy "ossl_statem_st") "hand_state" = some (20, (.typedef "OSSL_HANDSHAKE_STATE" (.int .u32)))) :
    PCMBodyValid prog cfg ext n "ossl_statem_get_state" OpenSSL.SslStatem.Statem.sourceTU_fn_ossl_statem_get_state (ossl_statem_get_state_inferred_spec prog.tags) := by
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

/-- `ossl_statem_in_error`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
The postcondition says that the result is canonical and hands the footprint back: a cell
that is only read as it was, any other cell without its value. -/
def ossl_statem_in_error_inferred_spec (tags : TypeEnv) : PCMFnSpec where
  paramTys := OpenSSL.SslStatem.Statem.sourceTU_fn_ossl_statem_in_error.params.map (·.ty)
  retTy := OpenSSL.SslStatem.Statem.sourceTU_fn_ossl_statem_in_error.retTy
  ghost := BlockId × Nat × Frac × BitVec 32
  pre := fun g args =>
    ⌜args = [.ptr g.1 (Int64.ofInt (g.2.1 : Int))] ∧ g.2.1 + 152 < ptrDiffLimit⌝ ∗
    PointsTo tags g.1 (g.2.1 + 152) g.2.2.1 (.typedef "MSG_FLOW_STATE" (.int .u32)) (.int .u32 g.2.2.2)
  post := fun g _ rv =>
    ⌜PCMRetCanon OpenSSL.SslStatem.Statem.sourceTU_fn_ossl_statem_in_error.retTy rv⌝ ∗
    PointsTo tags g.1 (g.2.1 + 152) g.2.2.1 (.typedef "MSG_FLOW_STATE" (.int .u32)) (.int .u32 g.2.2.2)

theorem ossl_statem_in_error_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat}
    (hfl0 : fieldLayout? prog.tags (.structTy "ssl_connection_st") "statem" = some (152, (.typedef "OSSL_STATEM" (.structTy "ossl_statem_st"))))
    (hfl1 : fieldLayout? prog.tags (.structTy "ossl_statem_st") "state" = some (0, (.typedef "MSG_FLOW_STATE" (.int .u32))))
    (hen0 : enumConst? prog.tags "MSG_FLOW_ERROR" = some 1)
    (hgl0 : (prog.fnStatics "ossl_statem_in_error" ++ prog.globalEnv).lookup "MSG_FLOW_ERROR" = none) :
    PCMBodyValid prog cfg ext n "ossl_statem_in_error" OpenSSL.SslStatem.Statem.sourceTU_fn_ossl_statem_in_error (ossl_statem_in_error_inferred_spec prog.tags) := by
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

/-- `ossl_statem_set_in_handshake`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
The pure part ends with the 2 conditions under which the arithmetic and the indexing of the body are defined
(no signed overflow, no shift out of range, no division by zero, no index out of its array): the body is not safe
without them, and a caller has to establish them.
The postcondition is weak: it says only that the result is canonical and does not hand the
footprint back. -/
def ossl_statem_set_in_handshake_inferred_spec (tags : TypeEnv) : PCMFnSpec where
  paramTys := OpenSSL.SslStatem.Statem.sourceTU_fn_ossl_statem_set_in_handshake.params.map (·.ty)
  retTy := OpenSSL.SslStatem.Statem.sourceTU_fn_ossl_statem_set_in_handshake.retTy
  ghost := BlockId × Nat × BitVec 32 × BitVec 32
  pre := fun g args =>
    ⌜args = [.ptr g.1 (Int64.ofInt (g.2.1 : Int)), .int .i32 g.2.2.1] ∧ g.2.1 + 204 < ptrDiffLimit ∧ (-2147483648 ≤ g.2.2.2.toInt + 1 ∧ g.2.2.2.toInt + 1 ≤ 2147483647) ∧ (-2147483648 ≤ g.2.2.2.toInt + -1 ∧ g.2.2.2.toInt + -1 ≤ 2147483647)⌝ ∗
    PointsToRW tags g.1 (g.2.1 + 204) (.int .i32) (.int .i32 g.2.2.2)
  post := fun _ _ rv => ⌜PCMRetCanon OpenSSL.SslStatem.Statem.sourceTU_fn_ossl_statem_set_in_handshake.retTy rv⌝

theorem ossl_statem_set_in_handshake_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat}
    (hfl0 : fieldLayout? prog.tags (.structTy "ssl_connection_st") "statem" = some (152, (.typedef "OSSL_STATEM" (.structTy "ossl_statem_st"))))
    (hfl1 : fieldLayout? prog.tags (.structTy "ossl_statem_st") "in_handshake" = some (52, (.int .i32))) :
    PCMBodyValid prog cfg ext n "ossl_statem_set_in_handshake" OpenSSL.SslStatem.Statem.sourceTU_fn_ossl_statem_set_in_handshake (ossl_statem_set_in_handshake_inferred_spec prog.tags) := by
  pcm_enter
  rcases _g with ⟨b0, o0, _x1, v0⟩
  have ⟨⟨heq, _hlim0, _hreq0, _hreq1⟩, _hSt⟩ := _hSt.elim_pure_sep_right
  dsimp only at heq _hSt _hlim0 _hreq0 _hreq1
  injection heq with _ha0 heq
  injection heq with _ha1 _
  subst _ha0
  pcm_run

end

section

open C99 Machine C99.Sem C99.Spec C99.Proof C99.Logic SepLogic SepLogic.PCM

/-- `ossl_statem_skip_early_data`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
The postcondition says that the result is canonical and hands the footprint back: a cell
that is only read as it was, any other cell without its value. -/
def ossl_statem_skip_early_data_inferred_spec (tags : TypeEnv) : PCMFnSpec where
  paramTys := OpenSSL.SslStatem.Statem.sourceTU_fn_ossl_statem_skip_early_data.params.map (·.ty)
  retTy := OpenSSL.SslStatem.Statem.sourceTU_fn_ossl_statem_skip_early_data.retTy
  ghost := BlockId × Nat × Frac × BitVec 32 × BitVec 32 × BitVec 32 × BitVec 32
  pre := fun g args =>
    ⌜args = [.ptr g.1 (Int64.ofInt (g.2.1 : Int))] ∧ g.2.1 + 2908 < ptrDiffLimit⌝ ∗
    PointsTo tags g.1 (g.2.1 + 120) g.2.2.1 (.int .i32) (.int .i32 g.2.2.2.1) ∗
    PointsTo tags g.1 (g.2.1 + 172) g.2.2.1 (.typedef "OSSL_HANDSHAKE_STATE" (.int .u32)) (.int .u32 g.2.2.2.2.1) ∗
    PointsTo tags g.1 (g.2.1 + 2336) g.2.2.1 (.int .u32) (.int .u32 g.2.2.2.2.2.1) ∗
    PointsTo tags g.1 (g.2.1 + 2908) g.2.2.1 (.int .i32) (.int .i32 g.2.2.2.2.2.2)
  post := fun g _ rv =>
    ⌜PCMRetCanon OpenSSL.SslStatem.Statem.sourceTU_fn_ossl_statem_skip_early_data.retTy rv⌝ ∗
    PointsTo tags g.1 (g.2.1 + 120) g.2.2.1 (.int .i32) (.int .i32 g.2.2.2.1) ∗
    PointsTo tags g.1 (g.2.1 + 172) g.2.2.1 (.typedef "OSSL_HANDSHAKE_STATE" (.int .u32)) (.int .u32 g.2.2.2.2.1) ∗
    PointsTo tags g.1 (g.2.1 + 2336) g.2.2.1 (.int .u32) (.int .u32 g.2.2.2.2.2.1) ∗
    PointsTo tags g.1 (g.2.1 + 2908) g.2.2.1 (.int .i32) (.int .i32 g.2.2.2.2.2.2)

theorem ossl_statem_skip_early_data_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat}
    (hfl0 : fieldLayout? prog.tags (.structTy "ssl_connection_st") "ext" = some (2624, (.anonStruct [("extflags", (.array (.typedef "uint8_t" (.typedef "__uint8_t" (.int .u8))) (some 32))), ("debug_cb", (.fnPtr .void [(.ptr (.typedef "SSL" (.structTy "ssl_st"))), (.int .i32), (.int .i32), (.ptr (.const_ (.int .u8))), (.int .i32), (.ptr .void)] false)), ("debug_arg", (.ptr .void)), ("hostname", (.ptr (.int .i8))), ("status_type", (.int .i32)), ("scts", (.ptr (.int .u8))), ("scts_len", (.typedef "uint16_t" (.typedef "__uint16_t" (.int .u16)))), ("ocsp", (.anonStruct [("ids", (.ptr (.structTy "stack_st_OCSP_RESPID"))), ("exts", (.ptr (.typedef "X509_EXTENSIONS" (.structTy "stack_st_X509_EXTENSION")))), ("resp", (.ptr (.int .u8))), ("resp_len", (.typedef "size_t" (.int .u64))), ("resp_ex", (.ptr (.structTy "stack_st_OCSP_RESPONSE")))])), ("extra_tickets_expected", (.int .i32)), ("peer_ecpointformats_len", (.typedef "size_t" (.int .u64))), ("peer_ecpointformats", (.ptr (.int .u8))), ("supportedgroups_len", (.typedef "size_t" (.int .u64))), ("supportedgroups", (.ptr (.typedef "uint16_t" (.typedef "__uint16_t" (.int .u16))))), ("peer_supportedgroups_len", (.typedef "size_t" (.int .u64))), ("peer_supportedgroups", (.ptr (.typedef "uint16_t" (.typedef "__uint16_t" (.int .u16))))), ("keyshares_len", (.typedef "size_t" (.int .u64))), ("keyshares", (.ptr (.typedef "uint16_t" (.typedef "__uint16_t" (.int .u16))))), ("tuples_len", (.typedef "size_t" (.int .u64))), ("tuples", (.ptr (.typedef "size_t" (.int .u64)))), ("session_ticket", (.ptr (.typedef "TLS_SESSION_TICKET_EXT" (.structTy "tls_session_ticket_ext_st")))), ("session_ticket_cb", (.typedef "tls_session_ticket_ext_cb_fn" (.fnPtr (.int .i32) [(.ptr (.typedef "SSL" (.structTy "ssl_st"))), (.ptr (.const_ (.int .u8))), (.int .i32), (.ptr .void)] false))), ("session_ticket_cb_arg", (.ptr .void)), ("session_secret_cb", (.typedef "tls_session_secret_cb_fn" (.fnPtr (.int .i32) [(.ptr (.typedef "SSL" (.structTy "ssl_st"))), (.ptr .void), (.ptr (.int .i32)), (.ptr (.structTy "stack_st_SSL_CIPHER")), (.ptr (.ptr (.const_ (.typedef "SSL_CIPHER" (.structTy "ssl_cipher_st"))))), (.ptr .void)] false))), ("session_secret_cb_arg", (.ptr .void)), ("alpn", (.ptr (.int .u8))), ("alpn_len", (.typedef "size_t" (.int .u64))), ("npn", (.ptr (.int .u8))), ("npn_len", (.typedef "size_t" (.int .u64))), ("psk_kex_mode", (.int .i32)), ("early_data", (.int .i32)), ("tls13_cookie", (.ptr (.int .u8))), ("tls13_cookie_len", (.typedef "size_t" (.int .u64))), ("max_fragment_len_mode", (.typedef "uint8_t" (.typedef "__uint8_t" (.int .u8)))), ("tick_identity", (.int .i32)), ("tick_age_ms", (.typedef "uint32_t" (.typedef "__uint32_t" (.int .u32)))), ("early_data_session", (.ptr (.typedef "SSL_SESSION" (.structTy "ssl_session_st")))), ("compress_certificate_from_peer", (.array (.int .i32) (some 4))), ("client_cert_type", (.typedef "uint8_t" (.typedef "__uint8_t" (.int .u8)))), ("client_cert_type_ctos", (.typedef "uint8_t" (.typedef "__uint8_t" (.int .u8)))), ("server_cert_type", (.typedef "uint8_t" (.typedef "__uint8_t" (.int .u8)))), ("server_cert_type_ctos", (.typedef "uint8_t" (.typedef "__uint8_t" (.int .u8)))), ("ech", (.typedef "OSSL_ECH_CONN" (.structTy "ossl_ech_conn_st"))), ("grease_seed", (.array (.typedef "uint8_t" (.typedef "__uint8_t" (.int .u8))) (some 6))), ("grease_seeded", .bool), ("status_expected", .bool), ("ticket_expected", .bool), ("use_etm", .bool), ("early_data_ok", .bool), ("early_data_suppressed", .bool), ("tick_age_checked", .bool), ("tick_age_ok", .bool), ("psk_resumption_offered", .bool), ("early_secret_derived", .bool), ("early_exporter_ready", .bool), ("cookieok", .bool), ("compress_certificate_sent", .bool)])))
    (hfl1 : fieldLayout? prog.tags (.anonStruct [("extflags", (.array (.typedef "uint8_t" (.typedef "__uint8_t" (.int .u8))) (some 32))), ("debug_cb", (.fnPtr .void [(.ptr (.typedef "SSL" (.structTy "ssl_st"))), (.int .i32), (.int .i32), (.ptr (.const_ (.int .u8))), (.int .i32), (.ptr .void)] false)), ("debug_arg", (.ptr .void)), ("hostname", (.ptr (.int .i8))), ("status_type", (.int .i32)), ("scts", (.ptr (.int .u8))), ("scts_len", (.typedef "uint16_t" (.typedef "__uint16_t" (.int .u16)))), ("ocsp", (.anonStruct [("ids", (.ptr (.structTy "stack_st_OCSP_RESPID"))), ("exts", (.ptr (.typedef "X509_EXTENSIONS" (.structTy "stack_st_X509_EXTENSION")))), ("resp", (.ptr (.int .u8))), ("resp_len", (.typedef "size_t" (.int .u64))), ("resp_ex", (.ptr (.structTy "stack_st_OCSP_RESPONSE")))])), ("extra_tickets_expected", (.int .i32)), ("peer_ecpointformats_len", (.typedef "size_t" (.int .u64))), ("peer_ecpointformats", (.ptr (.int .u8))), ("supportedgroups_len", (.typedef "size_t" (.int .u64))), ("supportedgroups", (.ptr (.typedef "uint16_t" (.typedef "__uint16_t" (.int .u16))))), ("peer_supportedgroups_len", (.typedef "size_t" (.int .u64))), ("peer_supportedgroups", (.ptr (.typedef "uint16_t" (.typedef "__uint16_t" (.int .u16))))), ("keyshares_len", (.typedef "size_t" (.int .u64))), ("keyshares", (.ptr (.typedef "uint16_t" (.typedef "__uint16_t" (.int .u16))))), ("tuples_len", (.typedef "size_t" (.int .u64))), ("tuples", (.ptr (.typedef "size_t" (.int .u64)))), ("session_ticket", (.ptr (.typedef "TLS_SESSION_TICKET_EXT" (.structTy "tls_session_ticket_ext_st")))), ("session_ticket_cb", (.typedef "tls_session_ticket_ext_cb_fn" (.fnPtr (.int .i32) [(.ptr (.typedef "SSL" (.structTy "ssl_st"))), (.ptr (.const_ (.int .u8))), (.int .i32), (.ptr .void)] false))), ("session_ticket_cb_arg", (.ptr .void)), ("session_secret_cb", (.typedef "tls_session_secret_cb_fn" (.fnPtr (.int .i32) [(.ptr (.typedef "SSL" (.structTy "ssl_st"))), (.ptr .void), (.ptr (.int .i32)), (.ptr (.structTy "stack_st_SSL_CIPHER")), (.ptr (.ptr (.const_ (.typedef "SSL_CIPHER" (.structTy "ssl_cipher_st"))))), (.ptr .void)] false))), ("session_secret_cb_arg", (.ptr .void)), ("alpn", (.ptr (.int .u8))), ("alpn_len", (.typedef "size_t" (.int .u64))), ("npn", (.ptr (.int .u8))), ("npn_len", (.typedef "size_t" (.int .u64))), ("psk_kex_mode", (.int .i32)), ("early_data", (.int .i32)), ("tls13_cookie", (.ptr (.int .u8))), ("tls13_cookie_len", (.typedef "size_t" (.int .u64))), ("max_fragment_len_mode", (.typedef "uint8_t" (.typedef "__uint8_t" (.int .u8)))), ("tick_identity", (.int .i32)), ("tick_age_ms", (.typedef "uint32_t" (.typedef "__uint32_t" (.int .u32)))), ("early_data_session", (.ptr (.typedef "SSL_SESSION" (.structTy "ssl_session_st")))), ("compress_certificate_from_peer", (.array (.int .i32) (some 4))), ("client_cert_type", (.typedef "uint8_t" (.typedef "__uint8_t" (.int .u8)))), ("client_cert_type_ctos", (.typedef "uint8_t" (.typedef "__uint8_t" (.int .u8)))), ("server_cert_type", (.typedef "uint8_t" (.typedef "__uint8_t" (.int .u8)))), ("server_cert_type_ctos", (.typedef "uint8_t" (.typedef "__uint8_t" (.int .u8)))), ("ech", (.typedef "OSSL_ECH_CONN" (.structTy "ossl_ech_conn_st"))), ("grease_seed", (.array (.typedef "uint8_t" (.typedef "__uint8_t" (.int .u8))) (some 6))), ("grease_seeded", .bool), ("status_expected", .bool), ("ticket_expected", .bool), ("use_etm", .bool), ("early_data_ok", .bool), ("early_data_suppressed", .bool), ("tick_age_checked", .bool), ("tick_age_ok", .bool), ("psk_resumption_offered", .bool), ("early_secret_derived", .bool), ("early_exporter_ready", .bool), ("cookieok", .bool), ("compress_certificate_sent", .bool)]) "early_data" = some (284, (.int .i32)))
    (hfl2 : fieldLayout? prog.tags (.structTy "ssl_connection_st") "server" = some (120, (.int .i32)))
    (hfl3 : fieldLayout? prog.tags (.structTy "ssl_connection_st") "statem" = some (152, (.typedef "OSSL_STATEM" (.structTy "ossl_statem_st"))))
    (hfl4 : fieldLayout? prog.tags (.structTy "ossl_statem_st") "hand_state" = some (20, (.typedef "OSSL_HANDSHAKE_STATE" (.int .u32))))
    (hfl5 : fieldLayout? prog.tags (.structTy "ssl_connection_st") "hello_retry_request" = some (2336, (.int .u32)))
    (hen0 : enumConst? prog.tags "TLS_ST_EARLY_DATA" = some 50)
    (hgl0 : (prog.fnStatics "ossl_statem_skip_early_data" ++ prog.globalEnv).lookup "TLS_ST_EARLY_DATA" = none)
    (hen1 : enumConst? prog.tags "SSL_HRR_COMPLETE" = some 2)
    (hgl1 : (prog.fnStatics "ossl_statem_skip_early_data" ++ prog.globalEnv).lookup "SSL_HRR_COMPLETE" = none) :
    PCMBodyValid prog cfg ext n "ossl_statem_skip_early_data" OpenSSL.SslStatem.Statem.sourceTU_fn_ossl_statem_skip_early_data (ossl_statem_skip_early_data_inferred_spec prog.tags) := by
  pcm_enter
  rcases _g with ⟨b0, o0, q, v1, v2, v3, v0⟩
  have ⟨⟨heq, _hlim0⟩, _hSt⟩ := _hSt.elim_pure_sep_right
  dsimp only at heq _hSt _hlim0
  injection heq with _ha0 _
  subst _ha0
  pcm_run

end

end OpenSSL.Proof.Inferred.SslStatemStatem
