import OpenSSL.Code.ssl.statem.«extensions_srvr.c»
import SepLogic.PCM.AutoSegment

/-!
# `ssl/statem/extensions_srvr.c`: bodies proved under an inferred footprint

`PACKET_msg_start`, `hrr_sends_key_share`, `ossl_check_OCSP_RESPID_type`, `tls1_get_peer_groups`.

Each specification and proof below is the output of `pcm_infer_fn` (`SepLogic.PCM.AutoInfer`)
on the function, as printed. The specification owns the cells the body touches and assumes
every pointer it dereferences valid and the cells disjoint, as its docstring says; the struct
layouts it uses are hypotheses. The proof is `pcm_run`.

These theorems are statements about the bodies in the PCM logic and are not conjuncts of the
project's safety goal (`OpenSSL/Safety.lean`).
-/

set_option maxRecDepth 100000
set_option maxHeartbeats 2000000

namespace OpenSSL.Proof.Inferred.SslStatemExtensionsSrvr

section

open C99 Machine C99.Sem C99.Spec C99.Proof C99.Logic SepLogic SepLogic.PCM

/-- `PACKET_msg_start`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
The postcondition says that the result is canonical and hands the footprint back: a cell
that is only read as it was, any other cell without its value. -/
def PACKET_msg_start_inferred_spec (tags : TypeEnv) : PCMFnSpec where
  paramTys := OpenSSL.SslStatem.ExtensionsSrvr.sourceTU_fn_PACKET_msg_start.params.map (·.ty)
  retTy := OpenSSL.SslStatem.ExtensionsSrvr.sourceTU_fn_PACKET_msg_start.retTy
  ghost := BlockId × Nat × Frac × Val
  pre := fun g args =>
    ⌜args = [.ptr g.1 (Int64.ofInt (g.2.1 : Int))] ∧ g.2.1 + 8 < ptrDiffLimit⌝ ∗
    PointsTo tags g.1 (g.2.1 + 8) g.2.2.1 (.ptr (.const_ (.int .u8))) g.2.2.2
  post := fun g _ rv =>
    ⌜PCMRetCanon OpenSSL.SslStatem.ExtensionsSrvr.sourceTU_fn_PACKET_msg_start.retTy rv⌝ ∗
    PointsTo tags g.1 (g.2.1 + 8) g.2.2.1 (.ptr (.const_ (.int .u8))) g.2.2.2

theorem PACKET_msg_start_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat}
    (hfl0 : fieldLayout? prog.tags (.anonStruct [("curr", (.ptr (.const_ (.int .u8)))), ("msgstart", (.ptr (.const_ (.int .u8)))), ("remaining", (.typedef "size_t" (.int .u64)))]) "msgstart" = some (8, (.ptr (.const_ (.int .u8))))) :
    PCMBodyValid prog cfg ext n "PACKET_msg_start" OpenSSL.SslStatem.ExtensionsSrvr.sourceTU_fn_PACKET_msg_start (PACKET_msg_start_inferred_spec prog.tags) := by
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

/-- `hrr_sends_key_share`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
The postcondition says that the result is canonical and hands the footprint back: a cell
that is only read as it was, any other cell without its value. -/
def hrr_sends_key_share_inferred_spec (tags : TypeEnv) : PCMFnSpec where
  paramTys := OpenSSL.SslStatem.ExtensionsSrvr.sourceTU_fn_hrr_sends_key_share.params.map (·.ty)
  retTy := OpenSSL.SslStatem.ExtensionsSrvr.sourceTU_fn_hrr_sends_key_share.retTy
  ghost := BlockId × Nat × Frac × BitVec 16 × Val
  pre := fun g args =>
    ⌜args = [.ptr g.1 (Int64.ofInt (g.2.1 : Int))] ∧ g.2.1 + 1304 < ptrDiffLimit⌝ ∗
    PointsTo tags g.1 (g.2.1 + 1302) g.2.2.1 (.typedef "uint16_t" (.typedef "__uint16_t" (.int .u16))) (.int .u16 g.2.2.2.1) ∗
    PointsTo tags g.1 (g.2.1 + 1304) g.2.2.1 (.ptr (.typedef "EVP_PKEY" (.structTy "evp_pkey_st"))) g.2.2.2.2
  post := fun g _ rv =>
    ⌜PCMRetCanon OpenSSL.SslStatem.ExtensionsSrvr.sourceTU_fn_hrr_sends_key_share.retTy rv⌝ ∗
    PointsTo tags g.1 (g.2.1 + 1302) g.2.2.1 (.typedef "uint16_t" (.typedef "__uint16_t" (.int .u16))) (.int .u16 g.2.2.2.1) ∗
    PointsTo tags g.1 (g.2.1 + 1304) g.2.2.1 (.ptr (.typedef "EVP_PKEY" (.structTy "evp_pkey_st"))) g.2.2.2.2

theorem hrr_sends_key_share_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat}
    (hfl0 : fieldLayout? prog.tags (.structTy "ssl_connection_st") "s3" = some (368, (.anonStruct [("flags", (.int .i64)), ("server_random", (.array (.int .u8) (some 32))), ("client_random", (.array (.int .u8) (some 32))), ("handshake_buffer", (.ptr (.typedef "BIO" (.structTy "bio_st")))), ("handshake_dgst", (.ptr (.typedef "EVP_MD_CTX" (.structTy "evp_md_ctx_st")))), ("change_cipher_spec", (.int .i32)), ("warn_alert", (.int .i32)), ("fatal_alert", (.int .i32)), ("alert_dispatch", (.int .i32)), ("send_alert", (.array (.int .u8) (some 2))), ("app_fatal_alert", (.int .i32)), ("renegotiate", (.int .i32)), ("total_renegotiations", (.int .i32)), ("num_renegotiations", (.int .i32)), ("in_read_app_data", (.int .i32)), ("tmp", (.anonStruct [("finish_md", (.array (.int .u8) (some 128))), ("finish_md_len", (.typedef "size_t" (.int .u64))), ("peer_finish_md", (.array (.int .u8) (some 128))), ("peer_finish_md_len", (.typedef "size_t" (.int .u64))), ("message_size", (.typedef "size_t" (.int .u64))), ("message_type", (.int .i32)), ("record_epoch", (.typedef "uint64_t" (.typedef "__uint64_t" (.int .u64)))), ("record_seq_num", (.typedef "uint64_t" (.typedef "__uint64_t" (.int .u64)))), ("new_cipher", (.ptr (.const_ (.typedef "SSL_CIPHER" (.structTy "ssl_cipher_st"))))), ("pkey", (.ptr (.typedef "EVP_PKEY" (.structTy "evp_pkey_st")))), ("ks_pkey", (.array (.ptr (.typedef "EVP_PKEY" (.structTy "evp_pkey_st"))) (some 4))), ("ks_group_id", (.array (.typedef "uint16_t" (.typedef "__uint16_t" (.int .u16))) (some 4))), ("num_ks_pkey", (.typedef "size_t" (.int .u64))), ("cert_req", (.int .i32)), ("ctype", (.ptr (.typedef "uint8_t" (.typedef "__uint8_t" (.int .u8))))), ("ctype_len", (.typedef "size_t" (.int .u64))), ("peer_ca_names", (.ptr (.structTy "stack_st_X509_NAME"))), ("key_block_length", (.typedef "size_t" (.int .u64))), ("key_block", (.ptr (.int .u8))), ("new_sym_enc", (.ptr (.const_ (.typedef "EVP_CIPHER" (.structTy "evp_cipher_st"))))), ("new_sym_enc_sn", (.ptr (.const_ (.typedef "EVP_CIPHER" (.structTy "evp_cipher_st"))))), ("new_hash", (.ptr (.const_ (.typedef "EVP_MD" (.structTy "evp_md_st"))))), ("new_mac_pkey_type", (.int .i32)), ("new_mac_secret_size", (.typedef "size_t" (.int .u64))), ("new_compression", (.ptr (.const_ (.typedef "SSL_COMP" (.structTy "ssl_comp_st"))))), ("cert_request", (.int .i32)), ("ciphers_raw", (.ptr (.int .u8))), ("ciphers_rawlen", (.typedef "size_t" (.int .u64))), ("pms", (.ptr (.int .u8))), ("pmslen", (.typedef "size_t" (.int .u64))), ("psk", (.ptr (.int .u8))), ("psklen", (.typedef "size_t" (.int .u64))), ("sigalg", (.ptr (.const_ (.structTy "sigalg_lookup_st")))), ("cert", (.ptr (.typedef "CERT_PKEY" (.structTy "cert_pkey_st")))), ("pending_peer_chain", (.ptr (.structTy "stack_st_X509"))), ("pending_peer_rpk", (.ptr (.typedef "EVP_PKEY" (.structTy "evp_pkey_st")))), ("peer_sigalgs", (.ptr (.typedef "uint16_t" (.typedef "__uint16_t" (.int .u16))))), ("peer_cert_sigalgs", (.ptr (.typedef "uint16_t" (.typedef "__uint16_t" (.int .u16))))), ("peer_sigalgslen", (.typedef "size_t" (.int .u64))), ("peer_cert_sigalgslen", (.typedef "size_t" (.int .u64))), ("peer_sigalg", (.ptr (.const_ (.structTy "sigalg_lookup_st")))), ("valid_flags", (.ptr (.typedef "uint32_t" (.typedef "__uint32_t" (.int .u32))))), ("mask_k", (.typedef "uint32_t" (.typedef "__uint32_t" (.int .u32)))), ("mask_a", (.typedef "uint32_t" (.typedef "__uint32_t" (.int .u32)))), ("min_ver", (.int .i32)), ("max_ver", (.int .i32))])), ("previous_client_finished", (.array (.int .u8) (some 64))), ("previous_client_finished_len", (.typedef "size_t" (.int .u64))), ("previous_server_finished", (.array (.int .u8) (some 64))), ("previous_server_finished_len", (.typedef "size_t" (.int .u64))), ("send_connection_binding", (.int .i32)), ("npn_seen", (.int .i32)), ("alpn_selected", (.ptr (.int .u8))), ("alpn_selected_len", (.typedef "size_t" (.int .u64))), ("alpn_proposed", (.ptr (.int .u8))), ("alpn_proposed_len", (.typedef "size_t" (.int .u64))), ("alpn_sent", (.int .i32)), ("is_probably_safari", (.int .i8)), ("did_kex", (.int .i8)), ("group_id", (.typedef "uint16_t" (.typedef "__uint16_t" (.int .u16)))), ("peer_tmp", (.ptr (.typedef "EVP_PKEY" (.structTy "evp_pkey_st")))), ("group_id_candidate", (.typedef "uint16_t" (.typedef "__uint16_t" (.int .u16))))])))
    (hfl1 : fieldLayout? prog.tags (.anonStruct [("flags", (.int .i64)), ("server_random", (.array (.int .u8) (some 32))), ("client_random", (.array (.int .u8) (some 32))), ("handshake_buffer", (.ptr (.typedef "BIO" (.structTy "bio_st")))), ("handshake_dgst", (.ptr (.typedef "EVP_MD_CTX" (.structTy "evp_md_ctx_st")))), ("change_cipher_spec", (.int .i32)), ("warn_alert", (.int .i32)), ("fatal_alert", (.int .i32)), ("alert_dispatch", (.int .i32)), ("send_alert", (.array (.int .u8) (some 2))), ("app_fatal_alert", (.int .i32)), ("renegotiate", (.int .i32)), ("total_renegotiations", (.int .i32)), ("num_renegotiations", (.int .i32)), ("in_read_app_data", (.int .i32)), ("tmp", (.anonStruct [("finish_md", (.array (.int .u8) (some 128))), ("finish_md_len", (.typedef "size_t" (.int .u64))), ("peer_finish_md", (.array (.int .u8) (some 128))), ("peer_finish_md_len", (.typedef "size_t" (.int .u64))), ("message_size", (.typedef "size_t" (.int .u64))), ("message_type", (.int .i32)), ("record_epoch", (.typedef "uint64_t" (.typedef "__uint64_t" (.int .u64)))), ("record_seq_num", (.typedef "uint64_t" (.typedef "__uint64_t" (.int .u64)))), ("new_cipher", (.ptr (.const_ (.typedef "SSL_CIPHER" (.structTy "ssl_cipher_st"))))), ("pkey", (.ptr (.typedef "EVP_PKEY" (.structTy "evp_pkey_st")))), ("ks_pkey", (.array (.ptr (.typedef "EVP_PKEY" (.structTy "evp_pkey_st"))) (some 4))), ("ks_group_id", (.array (.typedef "uint16_t" (.typedef "__uint16_t" (.int .u16))) (some 4))), ("num_ks_pkey", (.typedef "size_t" (.int .u64))), ("cert_req", (.int .i32)), ("ctype", (.ptr (.typedef "uint8_t" (.typedef "__uint8_t" (.int .u8))))), ("ctype_len", (.typedef "size_t" (.int .u64))), ("peer_ca_names", (.ptr (.structTy "stack_st_X509_NAME"))), ("key_block_length", (.typedef "size_t" (.int .u64))), ("key_block", (.ptr (.int .u8))), ("new_sym_enc", (.ptr (.const_ (.typedef "EVP_CIPHER" (.structTy "evp_cipher_st"))))), ("new_sym_enc_sn", (.ptr (.const_ (.typedef "EVP_CIPHER" (.structTy "evp_cipher_st"))))), ("new_hash", (.ptr (.const_ (.typedef "EVP_MD" (.structTy "evp_md_st"))))), ("new_mac_pkey_type", (.int .i32)), ("new_mac_secret_size", (.typedef "size_t" (.int .u64))), ("new_compression", (.ptr (.const_ (.typedef "SSL_COMP" (.structTy "ssl_comp_st"))))), ("cert_request", (.int .i32)), ("ciphers_raw", (.ptr (.int .u8))), ("ciphers_rawlen", (.typedef "size_t" (.int .u64))), ("pms", (.ptr (.int .u8))), ("pmslen", (.typedef "size_t" (.int .u64))), ("psk", (.ptr (.int .u8))), ("psklen", (.typedef "size_t" (.int .u64))), ("sigalg", (.ptr (.const_ (.structTy "sigalg_lookup_st")))), ("cert", (.ptr (.typedef "CERT_PKEY" (.structTy "cert_pkey_st")))), ("pending_peer_chain", (.ptr (.structTy "stack_st_X509"))), ("pending_peer_rpk", (.ptr (.typedef "EVP_PKEY" (.structTy "evp_pkey_st")))), ("peer_sigalgs", (.ptr (.typedef "uint16_t" (.typedef "__uint16_t" (.int .u16))))), ("peer_cert_sigalgs", (.ptr (.typedef "uint16_t" (.typedef "__uint16_t" (.int .u16))))), ("peer_sigalgslen", (.typedef "size_t" (.int .u64))), ("peer_cert_sigalgslen", (.typedef "size_t" (.int .u64))), ("peer_sigalg", (.ptr (.const_ (.structTy "sigalg_lookup_st")))), ("valid_flags", (.ptr (.typedef "uint32_t" (.typedef "__uint32_t" (.int .u32))))), ("mask_k", (.typedef "uint32_t" (.typedef "__uint32_t" (.int .u32)))), ("mask_a", (.typedef "uint32_t" (.typedef "__uint32_t" (.int .u32)))), ("min_ver", (.int .i32)), ("max_ver", (.int .i32))])), ("previous_client_finished", (.array (.int .u8) (some 64))), ("previous_client_finished_len", (.typedef "size_t" (.int .u64))), ("previous_server_finished", (.array (.int .u8) (some 64))), ("previous_server_finished_len", (.typedef "size_t" (.int .u64))), ("send_connection_binding", (.int .i32)), ("npn_seen", (.int .i32)), ("alpn_selected", (.ptr (.int .u8))), ("alpn_selected_len", (.typedef "size_t" (.int .u64))), ("alpn_proposed", (.ptr (.int .u8))), ("alpn_proposed_len", (.typedef "size_t" (.int .u64))), ("alpn_sent", (.int .i32)), ("is_probably_safari", (.int .i8)), ("did_kex", (.int .i8)), ("group_id", (.typedef "uint16_t" (.typedef "__uint16_t" (.int .u16)))), ("peer_tmp", (.ptr (.typedef "EVP_PKEY" (.structTy "evp_pkey_st")))), ("group_id_candidate", (.typedef "uint16_t" (.typedef "__uint16_t" (.int .u16))))]) "peer_tmp" = some (936, (.ptr (.typedef "EVP_PKEY" (.structTy "evp_pkey_st")))))
    (hfl2 : fieldLayout? prog.tags (.anonStruct [("flags", (.int .i64)), ("server_random", (.array (.int .u8) (some 32))), ("client_random", (.array (.int .u8) (some 32))), ("handshake_buffer", (.ptr (.typedef "BIO" (.structTy "bio_st")))), ("handshake_dgst", (.ptr (.typedef "EVP_MD_CTX" (.structTy "evp_md_ctx_st")))), ("change_cipher_spec", (.int .i32)), ("warn_alert", (.int .i32)), ("fatal_alert", (.int .i32)), ("alert_dispatch", (.int .i32)), ("send_alert", (.array (.int .u8) (some 2))), ("app_fatal_alert", (.int .i32)), ("renegotiate", (.int .i32)), ("total_renegotiations", (.int .i32)), ("num_renegotiations", (.int .i32)), ("in_read_app_data", (.int .i32)), ("tmp", (.anonStruct [("finish_md", (.array (.int .u8) (some 128))), ("finish_md_len", (.typedef "size_t" (.int .u64))), ("peer_finish_md", (.array (.int .u8) (some 128))), ("peer_finish_md_len", (.typedef "size_t" (.int .u64))), ("message_size", (.typedef "size_t" (.int .u64))), ("message_type", (.int .i32)), ("record_epoch", (.typedef "uint64_t" (.typedef "__uint64_t" (.int .u64)))), ("record_seq_num", (.typedef "uint64_t" (.typedef "__uint64_t" (.int .u64)))), ("new_cipher", (.ptr (.const_ (.typedef "SSL_CIPHER" (.structTy "ssl_cipher_st"))))), ("pkey", (.ptr (.typedef "EVP_PKEY" (.structTy "evp_pkey_st")))), ("ks_pkey", (.array (.ptr (.typedef "EVP_PKEY" (.structTy "evp_pkey_st"))) (some 4))), ("ks_group_id", (.array (.typedef "uint16_t" (.typedef "__uint16_t" (.int .u16))) (some 4))), ("num_ks_pkey", (.typedef "size_t" (.int .u64))), ("cert_req", (.int .i32)), ("ctype", (.ptr (.typedef "uint8_t" (.typedef "__uint8_t" (.int .u8))))), ("ctype_len", (.typedef "size_t" (.int .u64))), ("peer_ca_names", (.ptr (.structTy "stack_st_X509_NAME"))), ("key_block_length", (.typedef "size_t" (.int .u64))), ("key_block", (.ptr (.int .u8))), ("new_sym_enc", (.ptr (.const_ (.typedef "EVP_CIPHER" (.structTy "evp_cipher_st"))))), ("new_sym_enc_sn", (.ptr (.const_ (.typedef "EVP_CIPHER" (.structTy "evp_cipher_st"))))), ("new_hash", (.ptr (.const_ (.typedef "EVP_MD" (.structTy "evp_md_st"))))), ("new_mac_pkey_type", (.int .i32)), ("new_mac_secret_size", (.typedef "size_t" (.int .u64))), ("new_compression", (.ptr (.const_ (.typedef "SSL_COMP" (.structTy "ssl_comp_st"))))), ("cert_request", (.int .i32)), ("ciphers_raw", (.ptr (.int .u8))), ("ciphers_rawlen", (.typedef "size_t" (.int .u64))), ("pms", (.ptr (.int .u8))), ("pmslen", (.typedef "size_t" (.int .u64))), ("psk", (.ptr (.int .u8))), ("psklen", (.typedef "size_t" (.int .u64))), ("sigalg", (.ptr (.const_ (.structTy "sigalg_lookup_st")))), ("cert", (.ptr (.typedef "CERT_PKEY" (.structTy "cert_pkey_st")))), ("pending_peer_chain", (.ptr (.structTy "stack_st_X509"))), ("pending_peer_rpk", (.ptr (.typedef "EVP_PKEY" (.structTy "evp_pkey_st")))), ("peer_sigalgs", (.ptr (.typedef "uint16_t" (.typedef "__uint16_t" (.int .u16))))), ("peer_cert_sigalgs", (.ptr (.typedef "uint16_t" (.typedef "__uint16_t" (.int .u16))))), ("peer_sigalgslen", (.typedef "size_t" (.int .u64))), ("peer_cert_sigalgslen", (.typedef "size_t" (.int .u64))), ("peer_sigalg", (.ptr (.const_ (.structTy "sigalg_lookup_st")))), ("valid_flags", (.ptr (.typedef "uint32_t" (.typedef "__uint32_t" (.int .u32))))), ("mask_k", (.typedef "uint32_t" (.typedef "__uint32_t" (.int .u32)))), ("mask_a", (.typedef "uint32_t" (.typedef "__uint32_t" (.int .u32)))), ("min_ver", (.int .i32)), ("max_ver", (.int .i32))])), ("previous_client_finished", (.array (.int .u8) (some 64))), ("previous_client_finished_len", (.typedef "size_t" (.int .u64))), ("previous_server_finished", (.array (.int .u8) (some 64))), ("previous_server_finished_len", (.typedef "size_t" (.int .u64))), ("send_connection_binding", (.int .i32)), ("npn_seen", (.int .i32)), ("alpn_selected", (.ptr (.int .u8))), ("alpn_selected_len", (.typedef "size_t" (.int .u64))), ("alpn_proposed", (.ptr (.int .u8))), ("alpn_proposed_len", (.typedef "size_t" (.int .u64))), ("alpn_sent", (.int .i32)), ("is_probably_safari", (.int .i8)), ("did_kex", (.int .i8)), ("group_id", (.typedef "uint16_t" (.typedef "__uint16_t" (.int .u16)))), ("peer_tmp", (.ptr (.typedef "EVP_PKEY" (.structTy "evp_pkey_st")))), ("group_id_candidate", (.typedef "uint16_t" (.typedef "__uint16_t" (.int .u16))))]) "group_id" = some (934, (.typedef "uint16_t" (.typedef "__uint16_t" (.int .u16))))) :
    PCMBodyValid prog cfg ext n "hrr_sends_key_share" OpenSSL.SslStatem.ExtensionsSrvr.sourceTU_fn_hrr_sends_key_share (hrr_sends_key_share_inferred_spec prog.tags) := by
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

/-- `ossl_check_OCSP_RESPID_type`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
The postcondition is weak: it says only that the result is canonical and does not hand the
footprint back. -/
def ossl_check_OCSP_RESPID_type_inferred_spec (_tags : TypeEnv) : PCMFnSpec where
  paramTys := OpenSSL.SslStatem.ExtensionsSrvr.sourceTU_fn_ossl_check_OCSP_RESPID_type.params.map (·.ty)
  retTy := OpenSSL.SslStatem.ExtensionsSrvr.sourceTU_fn_ossl_check_OCSP_RESPID_type.retTy
  ghost := BlockId × Nat
  pre := fun g args =>
    ⌜args = [.ptr g.1 (Int64.ofInt (g.2 : Int))] ∧ g.2 < ptrDiffLimit⌝ ∗
    pemp
  post := fun _ _ rv => ⌜PCMRetCanon OpenSSL.SslStatem.ExtensionsSrvr.sourceTU_fn_ossl_check_OCSP_RESPID_type.retTy rv⌝

theorem ossl_check_OCSP_RESPID_type_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat} :
    PCMBodyValid prog cfg ext n "ossl_check_OCSP_RESPID_type" OpenSSL.SslStatem.ExtensionsSrvr.sourceTU_fn_ossl_check_OCSP_RESPID_type (ossl_check_OCSP_RESPID_type_inferred_spec prog.tags) := by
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

/-- `tls1_get_peer_groups`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
The postcondition says that the result is canonical and hands the footprint back: a cell
that is only read as it was, any other cell without its value. -/
def tls1_get_peer_groups_inferred_spec (tags : TypeEnv) : PCMFnSpec where
  paramTys := OpenSSL.SslStatem.ExtensionsSrvr.sourceTU_fn_tls1_get_peer_groups.params.map (·.ty)
  retTy := OpenSSL.SslStatem.ExtensionsSrvr.sourceTU_fn_tls1_get_peer_groups.retTy
  ghost := BlockId × Nat × BlockId × Nat × BlockId × Nat × Frac × BitVec 64 × Val
  pre := fun g args =>
    ⌜args = [.ptr g.1 (Int64.ofInt (g.2.1 : Int)), .ptr g.2.2.1 (Int64.ofInt (g.2.2.2.1 : Int)), .ptr g.2.2.2.2.1 (Int64.ofInt (g.2.2.2.2.2.1 : Int))] ∧ g.2.1 + 2792 < ptrDiffLimit ∧ g.2.2.2.1 < ptrDiffLimit ∧ g.2.2.2.2.2.1 < ptrDiffLimit⌝ ∗
    PointsTo tags g.1 (g.2.1 + 2784) g.2.2.2.2.2.2.1 (.typedef "size_t" (.int .u64)) (.int .u64 g.2.2.2.2.2.2.2.1) ∗
    PointsTo tags g.1 (g.2.1 + 2792) g.2.2.2.2.2.2.1 (.ptr (.typedef "uint16_t" (.typedef "__uint16_t" (.int .u16)))) g.2.2.2.2.2.2.2.2 ∗
    PointsToAny tags g.2.2.1 (g.2.2.2.1 + 0) (.ptr (.const_ (.typedef "uint16_t" (.typedef "__uint16_t" (.int .u16))))) ∗
    PointsToAny tags g.2.2.2.2.1 (g.2.2.2.2.2.1 + 0) (.typedef "size_t" (.int .u64))
  post := fun g _ rv =>
    ⌜PCMRetCanon OpenSSL.SslStatem.ExtensionsSrvr.sourceTU_fn_tls1_get_peer_groups.retTy rv⌝ ∗
    PointsTo tags g.1 (g.2.1 + 2784) g.2.2.2.2.2.2.1 (.typedef "size_t" (.int .u64)) (.int .u64 g.2.2.2.2.2.2.2.1) ∗
    PointsTo tags g.1 (g.2.1 + 2792) g.2.2.2.2.2.2.1 (.ptr (.typedef "uint16_t" (.typedef "__uint16_t" (.int .u16)))) g.2.2.2.2.2.2.2.2 ∗
    PointsToAny tags g.2.2.1 (g.2.2.2.1 + 0) (.ptr (.const_ (.typedef "uint16_t" (.typedef "__uint16_t" (.int .u16))))) ∗
    PointsToAny tags g.2.2.2.2.1 (g.2.2.2.2.2.1 + 0) (.typedef "size_t" (.int .u64))

theorem tls1_get_peer_groups_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat}
    (hfl0 : fieldLayout? prog.tags (.structTy "ssl_connection_st") "ext" = some (2624, (.anonStruct [("extflags", (.array (.typedef "uint8_t" (.typedef "__uint8_t" (.int .u8))) (some 32))), ("debug_cb", (.fnPtr .void [(.ptr (.typedef "SSL" (.structTy "ssl_st"))), (.int .i32), (.int .i32), (.ptr (.const_ (.int .u8))), (.int .i32), (.ptr .void)] false)), ("debug_arg", (.ptr .void)), ("hostname", (.ptr (.int .i8))), ("status_type", (.int .i32)), ("scts", (.ptr (.int .u8))), ("scts_len", (.typedef "uint16_t" (.typedef "__uint16_t" (.int .u16)))), ("ocsp", (.anonStruct [("ids", (.ptr (.structTy "stack_st_OCSP_RESPID"))), ("exts", (.ptr (.typedef "X509_EXTENSIONS" (.structTy "stack_st_X509_EXTENSION")))), ("resp", (.ptr (.int .u8))), ("resp_len", (.typedef "size_t" (.int .u64))), ("resp_ex", (.ptr (.structTy "stack_st_OCSP_RESPONSE")))])), ("extra_tickets_expected", (.int .i32)), ("peer_ecpointformats_len", (.typedef "size_t" (.int .u64))), ("peer_ecpointformats", (.ptr (.int .u8))), ("supportedgroups_len", (.typedef "size_t" (.int .u64))), ("supportedgroups", (.ptr (.typedef "uint16_t" (.typedef "__uint16_t" (.int .u16))))), ("peer_supportedgroups_len", (.typedef "size_t" (.int .u64))), ("peer_supportedgroups", (.ptr (.typedef "uint16_t" (.typedef "__uint16_t" (.int .u16))))), ("keyshares_len", (.typedef "size_t" (.int .u64))), ("keyshares", (.ptr (.typedef "uint16_t" (.typedef "__uint16_t" (.int .u16))))), ("tuples_len", (.typedef "size_t" (.int .u64))), ("tuples", (.ptr (.typedef "size_t" (.int .u64)))), ("session_ticket", (.ptr (.typedef "TLS_SESSION_TICKET_EXT" (.structTy "tls_session_ticket_ext_st")))), ("session_ticket_cb", (.typedef "tls_session_ticket_ext_cb_fn" (.fnPtr (.int .i32) [(.ptr (.typedef "SSL" (.structTy "ssl_st"))), (.ptr (.const_ (.int .u8))), (.int .i32), (.ptr .void)] false))), ("session_ticket_cb_arg", (.ptr .void)), ("session_secret_cb", (.typedef "tls_session_secret_cb_fn" (.fnPtr (.int .i32) [(.ptr (.typedef "SSL" (.structTy "ssl_st"))), (.ptr .void), (.ptr (.int .i32)), (.ptr (.structTy "stack_st_SSL_CIPHER")), (.ptr (.ptr (.const_ (.typedef "SSL_CIPHER" (.structTy "ssl_cipher_st"))))), (.ptr .void)] false))), ("session_secret_cb_arg", (.ptr .void)), ("alpn", (.ptr (.int .u8))), ("alpn_len", (.typedef "size_t" (.int .u64))), ("npn", (.ptr (.int .u8))), ("npn_len", (.typedef "size_t" (.int .u64))), ("psk_kex_mode", (.int .i32)), ("early_data", (.int .i32)), ("tls13_cookie", (.ptr (.int .u8))), ("tls13_cookie_len", (.typedef "size_t" (.int .u64))), ("max_fragment_len_mode", (.typedef "uint8_t" (.typedef "__uint8_t" (.int .u8)))), ("tick_identity", (.int .i32)), ("tick_age_ms", (.typedef "uint32_t" (.typedef "__uint32_t" (.int .u32)))), ("early_data_session", (.ptr (.typedef "SSL_SESSION" (.structTy "ssl_session_st")))), ("compress_certificate_from_peer", (.array (.int .i32) (some 4))), ("client_cert_type", (.typedef "uint8_t" (.typedef "__uint8_t" (.int .u8)))), ("client_cert_type_ctos", (.typedef "uint8_t" (.typedef "__uint8_t" (.int .u8)))), ("server_cert_type", (.typedef "uint8_t" (.typedef "__uint8_t" (.int .u8)))), ("server_cert_type_ctos", (.typedef "uint8_t" (.typedef "__uint8_t" (.int .u8)))), ("ech", (.typedef "OSSL_ECH_CONN" (.structTy "ossl_ech_conn_st"))), ("grease_seed", (.array (.typedef "uint8_t" (.typedef "__uint8_t" (.int .u8))) (some 6))), ("grease_seeded", .bool), ("status_expected", .bool), ("ticket_expected", .bool), ("use_etm", .bool), ("early_data_ok", .bool), ("early_data_suppressed", .bool), ("tick_age_checked", .bool), ("tick_age_ok", .bool), ("psk_resumption_offered", .bool), ("early_secret_derived", .bool), ("early_exporter_ready", .bool), ("cookieok", .bool), ("compress_certificate_sent", .bool)])))
    (hfl1 : fieldLayout? prog.tags (.anonStruct [("extflags", (.array (.typedef "uint8_t" (.typedef "__uint8_t" (.int .u8))) (some 32))), ("debug_cb", (.fnPtr .void [(.ptr (.typedef "SSL" (.structTy "ssl_st"))), (.int .i32), (.int .i32), (.ptr (.const_ (.int .u8))), (.int .i32), (.ptr .void)] false)), ("debug_arg", (.ptr .void)), ("hostname", (.ptr (.int .i8))), ("status_type", (.int .i32)), ("scts", (.ptr (.int .u8))), ("scts_len", (.typedef "uint16_t" (.typedef "__uint16_t" (.int .u16)))), ("ocsp", (.anonStruct [("ids", (.ptr (.structTy "stack_st_OCSP_RESPID"))), ("exts", (.ptr (.typedef "X509_EXTENSIONS" (.structTy "stack_st_X509_EXTENSION")))), ("resp", (.ptr (.int .u8))), ("resp_len", (.typedef "size_t" (.int .u64))), ("resp_ex", (.ptr (.structTy "stack_st_OCSP_RESPONSE")))])), ("extra_tickets_expected", (.int .i32)), ("peer_ecpointformats_len", (.typedef "size_t" (.int .u64))), ("peer_ecpointformats", (.ptr (.int .u8))), ("supportedgroups_len", (.typedef "size_t" (.int .u64))), ("supportedgroups", (.ptr (.typedef "uint16_t" (.typedef "__uint16_t" (.int .u16))))), ("peer_supportedgroups_len", (.typedef "size_t" (.int .u64))), ("peer_supportedgroups", (.ptr (.typedef "uint16_t" (.typedef "__uint16_t" (.int .u16))))), ("keyshares_len", (.typedef "size_t" (.int .u64))), ("keyshares", (.ptr (.typedef "uint16_t" (.typedef "__uint16_t" (.int .u16))))), ("tuples_len", (.typedef "size_t" (.int .u64))), ("tuples", (.ptr (.typedef "size_t" (.int .u64)))), ("session_ticket", (.ptr (.typedef "TLS_SESSION_TICKET_EXT" (.structTy "tls_session_ticket_ext_st")))), ("session_ticket_cb", (.typedef "tls_session_ticket_ext_cb_fn" (.fnPtr (.int .i32) [(.ptr (.typedef "SSL" (.structTy "ssl_st"))), (.ptr (.const_ (.int .u8))), (.int .i32), (.ptr .void)] false))), ("session_ticket_cb_arg", (.ptr .void)), ("session_secret_cb", (.typedef "tls_session_secret_cb_fn" (.fnPtr (.int .i32) [(.ptr (.typedef "SSL" (.structTy "ssl_st"))), (.ptr .void), (.ptr (.int .i32)), (.ptr (.structTy "stack_st_SSL_CIPHER")), (.ptr (.ptr (.const_ (.typedef "SSL_CIPHER" (.structTy "ssl_cipher_st"))))), (.ptr .void)] false))), ("session_secret_cb_arg", (.ptr .void)), ("alpn", (.ptr (.int .u8))), ("alpn_len", (.typedef "size_t" (.int .u64))), ("npn", (.ptr (.int .u8))), ("npn_len", (.typedef "size_t" (.int .u64))), ("psk_kex_mode", (.int .i32)), ("early_data", (.int .i32)), ("tls13_cookie", (.ptr (.int .u8))), ("tls13_cookie_len", (.typedef "size_t" (.int .u64))), ("max_fragment_len_mode", (.typedef "uint8_t" (.typedef "__uint8_t" (.int .u8)))), ("tick_identity", (.int .i32)), ("tick_age_ms", (.typedef "uint32_t" (.typedef "__uint32_t" (.int .u32)))), ("early_data_session", (.ptr (.typedef "SSL_SESSION" (.structTy "ssl_session_st")))), ("compress_certificate_from_peer", (.array (.int .i32) (some 4))), ("client_cert_type", (.typedef "uint8_t" (.typedef "__uint8_t" (.int .u8)))), ("client_cert_type_ctos", (.typedef "uint8_t" (.typedef "__uint8_t" (.int .u8)))), ("server_cert_type", (.typedef "uint8_t" (.typedef "__uint8_t" (.int .u8)))), ("server_cert_type_ctos", (.typedef "uint8_t" (.typedef "__uint8_t" (.int .u8)))), ("ech", (.typedef "OSSL_ECH_CONN" (.structTy "ossl_ech_conn_st"))), ("grease_seed", (.array (.typedef "uint8_t" (.typedef "__uint8_t" (.int .u8))) (some 6))), ("grease_seeded", .bool), ("status_expected", .bool), ("ticket_expected", .bool), ("use_etm", .bool), ("early_data_ok", .bool), ("early_data_suppressed", .bool), ("tick_age_checked", .bool), ("tick_age_ok", .bool), ("psk_resumption_offered", .bool), ("early_secret_derived", .bool), ("early_exporter_ready", .bool), ("cookieok", .bool), ("compress_certificate_sent", .bool)]) "peer_supportedgroups" = some (168, (.ptr (.typedef "uint16_t" (.typedef "__uint16_t" (.int .u16))))))
    (hfl2 : fieldLayout? prog.tags (.anonStruct [("extflags", (.array (.typedef "uint8_t" (.typedef "__uint8_t" (.int .u8))) (some 32))), ("debug_cb", (.fnPtr .void [(.ptr (.typedef "SSL" (.structTy "ssl_st"))), (.int .i32), (.int .i32), (.ptr (.const_ (.int .u8))), (.int .i32), (.ptr .void)] false)), ("debug_arg", (.ptr .void)), ("hostname", (.ptr (.int .i8))), ("status_type", (.int .i32)), ("scts", (.ptr (.int .u8))), ("scts_len", (.typedef "uint16_t" (.typedef "__uint16_t" (.int .u16)))), ("ocsp", (.anonStruct [("ids", (.ptr (.structTy "stack_st_OCSP_RESPID"))), ("exts", (.ptr (.typedef "X509_EXTENSIONS" (.structTy "stack_st_X509_EXTENSION")))), ("resp", (.ptr (.int .u8))), ("resp_len", (.typedef "size_t" (.int .u64))), ("resp_ex", (.ptr (.structTy "stack_st_OCSP_RESPONSE")))])), ("extra_tickets_expected", (.int .i32)), ("peer_ecpointformats_len", (.typedef "size_t" (.int .u64))), ("peer_ecpointformats", (.ptr (.int .u8))), ("supportedgroups_len", (.typedef "size_t" (.int .u64))), ("supportedgroups", (.ptr (.typedef "uint16_t" (.typedef "__uint16_t" (.int .u16))))), ("peer_supportedgroups_len", (.typedef "size_t" (.int .u64))), ("peer_supportedgroups", (.ptr (.typedef "uint16_t" (.typedef "__uint16_t" (.int .u16))))), ("keyshares_len", (.typedef "size_t" (.int .u64))), ("keyshares", (.ptr (.typedef "uint16_t" (.typedef "__uint16_t" (.int .u16))))), ("tuples_len", (.typedef "size_t" (.int .u64))), ("tuples", (.ptr (.typedef "size_t" (.int .u64)))), ("session_ticket", (.ptr (.typedef "TLS_SESSION_TICKET_EXT" (.structTy "tls_session_ticket_ext_st")))), ("session_ticket_cb", (.typedef "tls_session_ticket_ext_cb_fn" (.fnPtr (.int .i32) [(.ptr (.typedef "SSL" (.structTy "ssl_st"))), (.ptr (.const_ (.int .u8))), (.int .i32), (.ptr .void)] false))), ("session_ticket_cb_arg", (.ptr .void)), ("session_secret_cb", (.typedef "tls_session_secret_cb_fn" (.fnPtr (.int .i32) [(.ptr (.typedef "SSL" (.structTy "ssl_st"))), (.ptr .void), (.ptr (.int .i32)), (.ptr (.structTy "stack_st_SSL_CIPHER")), (.ptr (.ptr (.const_ (.typedef "SSL_CIPHER" (.structTy "ssl_cipher_st"))))), (.ptr .void)] false))), ("session_secret_cb_arg", (.ptr .void)), ("alpn", (.ptr (.int .u8))), ("alpn_len", (.typedef "size_t" (.int .u64))), ("npn", (.ptr (.int .u8))), ("npn_len", (.typedef "size_t" (.int .u64))), ("psk_kex_mode", (.int .i32)), ("early_data", (.int .i32)), ("tls13_cookie", (.ptr (.int .u8))), ("tls13_cookie_len", (.typedef "size_t" (.int .u64))), ("max_fragment_len_mode", (.typedef "uint8_t" (.typedef "__uint8_t" (.int .u8)))), ("tick_identity", (.int .i32)), ("tick_age_ms", (.typedef "uint32_t" (.typedef "__uint32_t" (.int .u32)))), ("early_data_session", (.ptr (.typedef "SSL_SESSION" (.structTy "ssl_session_st")))), ("compress_certificate_from_peer", (.array (.int .i32) (some 4))), ("client_cert_type", (.typedef "uint8_t" (.typedef "__uint8_t" (.int .u8)))), ("client_cert_type_ctos", (.typedef "uint8_t" (.typedef "__uint8_t" (.int .u8)))), ("server_cert_type", (.typedef "uint8_t" (.typedef "__uint8_t" (.int .u8)))), ("server_cert_type_ctos", (.typedef "uint8_t" (.typedef "__uint8_t" (.int .u8)))), ("ech", (.typedef "OSSL_ECH_CONN" (.structTy "ossl_ech_conn_st"))), ("grease_seed", (.array (.typedef "uint8_t" (.typedef "__uint8_t" (.int .u8))) (some 6))), ("grease_seeded", .bool), ("status_expected", .bool), ("ticket_expected", .bool), ("use_etm", .bool), ("early_data_ok", .bool), ("early_data_suppressed", .bool), ("tick_age_checked", .bool), ("tick_age_ok", .bool), ("psk_resumption_offered", .bool), ("early_secret_derived", .bool), ("early_exporter_ready", .bool), ("cookieok", .bool), ("compress_certificate_sent", .bool)]) "peer_supportedgroups_len" = some (160, (.typedef "size_t" (.int .u64)))) :
    PCMBodyValid prog cfg ext n "tls1_get_peer_groups" OpenSSL.SslStatem.ExtensionsSrvr.sourceTU_fn_tls1_get_peer_groups (tls1_get_peer_groups_inferred_spec prog.tags) := by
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

end OpenSSL.Proof.Inferred.SslStatemExtensionsSrvr
