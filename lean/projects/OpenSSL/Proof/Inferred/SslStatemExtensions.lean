import OpenSSL.Code.ssl.statem.«extensions.c»
import SepLogic.PCM.AutoSegment

/-!
# `ssl/statem/extensions.c`: bodies proved under an inferred footprint

`extension_is_relevant`, `init_ems`, `init_post_handshake_auth`, `init_srtp`,
`tls_construct_compress_certificate`, `tls_hrr_cookie_required`,
`tls_parse_compress_certificate`, `validate_context`.

Each specification and proof below is the output of `pcm_infer_fn` (`SepLogic.PCM.AutoInfer`)
on the function, as printed. The specification owns the cells the body touches and assumes
every pointer it dereferences valid and the cells disjoint, as its docstring says; the struct
layouts it uses are hypotheses. The proof is `pcm_run`.

These theorems are statements about the bodies in the PCM logic and are not conjuncts of the
project's safety goal (`OpenSSL/Safety.lean`).
-/

set_option maxRecDepth 100000
set_option maxHeartbeats 2000000

namespace OpenSSL.Proof.Inferred.SslStatemExtensions

section

open C99 Machine C99.Sem C99.Spec C99.Proof C99.Logic SepLogic SepLogic.PCM

/-- `extension_is_relevant`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
The postcondition is weak: it says only that the result is canonical and does not hand the
footprint back. -/
def extension_is_relevant_inferred_spec (tags : TypeEnv) : PCMFnSpec where
  paramTys := OpenSSL.SslStatem.Extensions.sourceTU_fn_extension_is_relevant.params.map (·.ty)
  retTy := OpenSSL.SslStatem.Extensions.sourceTU_fn_extension_is_relevant.retTy
  ghost := BlockId × Nat × BitVec 32 × BitVec 32 × BlockId × Nat × BlockId × Nat × Frac × BitVec 32 × BitVec 32 × BitVec 32 × BitVec 32
  pre := fun g args =>
    ⌜args = [.ptr g.1 (Int64.ofInt (g.2.1 : Int)), .int .u32 g.2.2.1, .int .u32 g.2.2.2.1] ∧ g.2.1 + 1368 < ptrDiffLimit ∧ g.2.2.2.2.2.1 + 216 < ptrDiffLimit ∧ g.2.2.2.2.2.2.2.1 + 80 < ptrDiffLimit⌝ ∗
    PointsTo tags g.1 (g.2.1 + 24) g.2.2.2.2.2.2.2.2.1 (.ptr (.const_ (.typedef "SSL_METHOD" (.structTy "ssl_method_st")))) (.ptr g.2.2.2.2.1 (Int64.ofInt (g.2.2.2.2.2.1 : Int))) ∗
    PointsTo tags g.1 (g.2.1 + 120) g.2.2.2.2.2.2.2.2.1 (.int .i32) (.int .i32 g.2.2.2.2.2.2.2.2.2.1) ∗
    PointsTo tags g.1 (g.2.1 + 1368) g.2.2.2.2.2.2.2.2.1 (.int .i32) (.int .i32 g.2.2.2.2.2.2.2.2.2.2.1) ∗
    PointsTo tags g.2.2.2.2.1 (g.2.2.2.2.2.1 + 0) g.2.2.2.2.2.2.2.2.1 (.int .i32) (.int .i32 g.2.2.2.2.2.2.2.2.2.2.2.1) ∗
    PointsTo tags g.2.2.2.2.1 (g.2.2.2.2.2.1 + 216) g.2.2.2.2.2.2.2.2.1 (.ptr (.const_ (.structTy "ssl3_enc_method"))) (.ptr g.2.2.2.2.2.2.1 (Int64.ofInt (g.2.2.2.2.2.2.2.1 : Int))) ∗
    PointsTo tags g.2.2.2.2.2.2.1 (g.2.2.2.2.2.2.2.1 + 80) g.2.2.2.2.2.2.2.2.1 (.typedef "uint32_t" (.typedef "__uint32_t" (.int .u32))) (.int .u32 g.2.2.2.2.2.2.2.2.2.2.2.2)
  post := fun _ _ rv => ⌜PCMRetCanon OpenSSL.SslStatem.Extensions.sourceTU_fn_extension_is_relevant.retTy rv⌝

theorem extension_is_relevant_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat}
    (hfl0 : fieldLayout? prog.tags (.structTy "ssl_connection_st") "ssl" = some (0, (.structTy "ssl_st")))
    (hfl1 : fieldLayout? prog.tags (.structTy "ssl_st") "method" = some (24, (.ptr (.const_ (.typedef "SSL_METHOD" (.structTy "ssl_method_st"))))))
    (hfl2 : fieldLayout? prog.tags (.structTy "ssl_method_st") "ssl3_enc" = some (216, (.ptr (.const_ (.structTy "ssl3_enc_method")))))
    (hfl3 : fieldLayout? prog.tags (.structTy "ssl3_enc_method") "enc_flags" = some (80, (.typedef "uint32_t" (.typedef "__uint32_t" (.int .u32)))))
    (hfl4 : fieldLayout? prog.tags (.structTy "ssl_connection_st") "server" = some (120, (.int .i32)))
    (hfl5 : fieldLayout? prog.tags (.structTy "ssl_connection_st") "hit" = some (1368, (.int .i32)))
    (hfl6 : fieldLayout? prog.tags (.structTy "ssl_method_st") "version" = some (0, (.int .i32))) :
    PCMBodyValid prog cfg ext n "extension_is_relevant" OpenSSL.SslStatem.Extensions.sourceTU_fn_extension_is_relevant (extension_is_relevant_inferred_spec prog.tags) := by
  pcm_enter
  rcases _g with ⟨b0, o0, _x1, _x2, b3, o3, b4, o4, q, v3, v4, v5, v2⟩
  have ⟨⟨heq, _hlim0, _hlim1, _hlim2⟩, _hSt⟩ := _hSt.elim_pure_sep_right
  dsimp only at heq _hSt _hlim0 _hlim1 _hlim2
  injection heq with _ha0 heq
  injection heq with _ha1 heq
  injection heq with _ha2 _
  subst _ha0
  pcm_run

end

section

open C99 Machine C99.Sem C99.Spec C99.Proof C99.Logic SepLogic SepLogic.PCM

/-- `init_ems`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
The postcondition says that the result is canonical and hands the footprint back: a cell
that is only read as it was, any other cell without its value. -/
def init_ems_inferred_spec (tags : TypeEnv) : PCMFnSpec where
  paramTys := OpenSSL.SslStatem.Extensions.sourceTU_fn_init_ems.params.map (·.ty)
  retTy := OpenSSL.SslStatem.Extensions.sourceTU_fn_init_ems.retTy
  ghost := BlockId × Nat × BitVec 32 × BitVec 64
  pre := fun g args =>
    ⌜args = [.ptr g.1 (Int64.ofInt (g.2.1 : Int)), .int .u32 g.2.2.1] ∧ g.2.1 + 368 < ptrDiffLimit⌝ ∗
    PointsToRW tags g.1 (g.2.1 + 368) (.int .i64) (.int .i64 g.2.2.2)
  post := fun g _ rv =>
    ⌜PCMRetCanon OpenSSL.SslStatem.Extensions.sourceTU_fn_init_ems.retTy rv⌝ ∗
    PointsToAny tags g.1 (g.2.1 + 368) (.int .i64)

theorem init_ems_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat}
    (hfl0 : fieldLayout? prog.tags (.structTy "ssl_connection_st") "s3" = some (368, (.anonStruct [("flags", (.int .i64)), ("server_random", (.array (.int .u8) (some 32))), ("client_random", (.array (.int .u8) (some 32))), ("handshake_buffer", (.ptr (.typedef "BIO" (.structTy "bio_st")))), ("handshake_dgst", (.ptr (.typedef "EVP_MD_CTX" (.structTy "evp_md_ctx_st")))), ("change_cipher_spec", (.int .i32)), ("warn_alert", (.int .i32)), ("fatal_alert", (.int .i32)), ("alert_dispatch", (.int .i32)), ("send_alert", (.array (.int .u8) (some 2))), ("app_fatal_alert", (.int .i32)), ("renegotiate", (.int .i32)), ("total_renegotiations", (.int .i32)), ("num_renegotiations", (.int .i32)), ("in_read_app_data", (.int .i32)), ("tmp", (.anonStruct [("finish_md", (.array (.int .u8) (some 128))), ("finish_md_len", (.typedef "size_t" (.int .u64))), ("peer_finish_md", (.array (.int .u8) (some 128))), ("peer_finish_md_len", (.typedef "size_t" (.int .u64))), ("message_size", (.typedef "size_t" (.int .u64))), ("message_type", (.int .i32)), ("record_epoch", (.typedef "uint64_t" (.typedef "__uint64_t" (.int .u64)))), ("record_seq_num", (.typedef "uint64_t" (.typedef "__uint64_t" (.int .u64)))), ("new_cipher", (.ptr (.const_ (.typedef "SSL_CIPHER" (.structTy "ssl_cipher_st"))))), ("pkey", (.ptr (.typedef "EVP_PKEY" (.structTy "evp_pkey_st")))), ("ks_pkey", (.array (.ptr (.typedef "EVP_PKEY" (.structTy "evp_pkey_st"))) (some 4))), ("ks_group_id", (.array (.typedef "uint16_t" (.typedef "__uint16_t" (.int .u16))) (some 4))), ("num_ks_pkey", (.typedef "size_t" (.int .u64))), ("cert_req", (.int .i32)), ("ctype", (.ptr (.typedef "uint8_t" (.typedef "__uint8_t" (.int .u8))))), ("ctype_len", (.typedef "size_t" (.int .u64))), ("peer_ca_names", (.ptr (.structTy "stack_st_X509_NAME"))), ("key_block_length", (.typedef "size_t" (.int .u64))), ("key_block", (.ptr (.int .u8))), ("new_sym_enc", (.ptr (.const_ (.typedef "EVP_CIPHER" (.structTy "evp_cipher_st"))))), ("new_sym_enc_sn", (.ptr (.const_ (.typedef "EVP_CIPHER" (.structTy "evp_cipher_st"))))), ("new_hash", (.ptr (.const_ (.typedef "EVP_MD" (.structTy "evp_md_st"))))), ("new_mac_pkey_type", (.int .i32)), ("new_mac_secret_size", (.typedef "size_t" (.int .u64))), ("new_compression", (.ptr (.const_ (.typedef "SSL_COMP" (.structTy "ssl_comp_st"))))), ("cert_request", (.int .i32)), ("ciphers_raw", (.ptr (.int .u8))), ("ciphers_rawlen", (.typedef "size_t" (.int .u64))), ("pms", (.ptr (.int .u8))), ("pmslen", (.typedef "size_t" (.int .u64))), ("psk", (.ptr (.int .u8))), ("psklen", (.typedef "size_t" (.int .u64))), ("sigalg", (.ptr (.const_ (.structTy "sigalg_lookup_st")))), ("cert", (.ptr (.typedef "CERT_PKEY" (.structTy "cert_pkey_st")))), ("pending_peer_chain", (.ptr (.structTy "stack_st_X509"))), ("pending_peer_rpk", (.ptr (.typedef "EVP_PKEY" (.structTy "evp_pkey_st")))), ("peer_sigalgs", (.ptr (.typedef "uint16_t" (.typedef "__uint16_t" (.int .u16))))), ("peer_cert_sigalgs", (.ptr (.typedef "uint16_t" (.typedef "__uint16_t" (.int .u16))))), ("peer_sigalgslen", (.typedef "size_t" (.int .u64))), ("peer_cert_sigalgslen", (.typedef "size_t" (.int .u64))), ("peer_sigalg", (.ptr (.const_ (.structTy "sigalg_lookup_st")))), ("valid_flags", (.ptr (.typedef "uint32_t" (.typedef "__uint32_t" (.int .u32))))), ("mask_k", (.typedef "uint32_t" (.typedef "__uint32_t" (.int .u32)))), ("mask_a", (.typedef "uint32_t" (.typedef "__uint32_t" (.int .u32)))), ("min_ver", (.int .i32)), ("max_ver", (.int .i32))])), ("previous_client_finished", (.array (.int .u8) (some 64))), ("previous_client_finished_len", (.typedef "size_t" (.int .u64))), ("previous_server_finished", (.array (.int .u8) (some 64))), ("previous_server_finished_len", (.typedef "size_t" (.int .u64))), ("send_connection_binding", (.int .i32)), ("npn_seen", (.int .i32)), ("alpn_selected", (.ptr (.int .u8))), ("alpn_selected_len", (.typedef "size_t" (.int .u64))), ("alpn_proposed", (.ptr (.int .u8))), ("alpn_proposed_len", (.typedef "size_t" (.int .u64))), ("alpn_sent", (.int .i32)), ("is_probably_safari", (.int .i8)), ("did_kex", (.int .i8)), ("group_id", (.typedef "uint16_t" (.typedef "__uint16_t" (.int .u16)))), ("peer_tmp", (.ptr (.typedef "EVP_PKEY" (.structTy "evp_pkey_st")))), ("group_id_candidate", (.typedef "uint16_t" (.typedef "__uint16_t" (.int .u16))))])))
    (hfl1 : fieldLayout? prog.tags (.anonStruct [("flags", (.int .i64)), ("server_random", (.array (.int .u8) (some 32))), ("client_random", (.array (.int .u8) (some 32))), ("handshake_buffer", (.ptr (.typedef "BIO" (.structTy "bio_st")))), ("handshake_dgst", (.ptr (.typedef "EVP_MD_CTX" (.structTy "evp_md_ctx_st")))), ("change_cipher_spec", (.int .i32)), ("warn_alert", (.int .i32)), ("fatal_alert", (.int .i32)), ("alert_dispatch", (.int .i32)), ("send_alert", (.array (.int .u8) (some 2))), ("app_fatal_alert", (.int .i32)), ("renegotiate", (.int .i32)), ("total_renegotiations", (.int .i32)), ("num_renegotiations", (.int .i32)), ("in_read_app_data", (.int .i32)), ("tmp", (.anonStruct [("finish_md", (.array (.int .u8) (some 128))), ("finish_md_len", (.typedef "size_t" (.int .u64))), ("peer_finish_md", (.array (.int .u8) (some 128))), ("peer_finish_md_len", (.typedef "size_t" (.int .u64))), ("message_size", (.typedef "size_t" (.int .u64))), ("message_type", (.int .i32)), ("record_epoch", (.typedef "uint64_t" (.typedef "__uint64_t" (.int .u64)))), ("record_seq_num", (.typedef "uint64_t" (.typedef "__uint64_t" (.int .u64)))), ("new_cipher", (.ptr (.const_ (.typedef "SSL_CIPHER" (.structTy "ssl_cipher_st"))))), ("pkey", (.ptr (.typedef "EVP_PKEY" (.structTy "evp_pkey_st")))), ("ks_pkey", (.array (.ptr (.typedef "EVP_PKEY" (.structTy "evp_pkey_st"))) (some 4))), ("ks_group_id", (.array (.typedef "uint16_t" (.typedef "__uint16_t" (.int .u16))) (some 4))), ("num_ks_pkey", (.typedef "size_t" (.int .u64))), ("cert_req", (.int .i32)), ("ctype", (.ptr (.typedef "uint8_t" (.typedef "__uint8_t" (.int .u8))))), ("ctype_len", (.typedef "size_t" (.int .u64))), ("peer_ca_names", (.ptr (.structTy "stack_st_X509_NAME"))), ("key_block_length", (.typedef "size_t" (.int .u64))), ("key_block", (.ptr (.int .u8))), ("new_sym_enc", (.ptr (.const_ (.typedef "EVP_CIPHER" (.structTy "evp_cipher_st"))))), ("new_sym_enc_sn", (.ptr (.const_ (.typedef "EVP_CIPHER" (.structTy "evp_cipher_st"))))), ("new_hash", (.ptr (.const_ (.typedef "EVP_MD" (.structTy "evp_md_st"))))), ("new_mac_pkey_type", (.int .i32)), ("new_mac_secret_size", (.typedef "size_t" (.int .u64))), ("new_compression", (.ptr (.const_ (.typedef "SSL_COMP" (.structTy "ssl_comp_st"))))), ("cert_request", (.int .i32)), ("ciphers_raw", (.ptr (.int .u8))), ("ciphers_rawlen", (.typedef "size_t" (.int .u64))), ("pms", (.ptr (.int .u8))), ("pmslen", (.typedef "size_t" (.int .u64))), ("psk", (.ptr (.int .u8))), ("psklen", (.typedef "size_t" (.int .u64))), ("sigalg", (.ptr (.const_ (.structTy "sigalg_lookup_st")))), ("cert", (.ptr (.typedef "CERT_PKEY" (.structTy "cert_pkey_st")))), ("pending_peer_chain", (.ptr (.structTy "stack_st_X509"))), ("pending_peer_rpk", (.ptr (.typedef "EVP_PKEY" (.structTy "evp_pkey_st")))), ("peer_sigalgs", (.ptr (.typedef "uint16_t" (.typedef "__uint16_t" (.int .u16))))), ("peer_cert_sigalgs", (.ptr (.typedef "uint16_t" (.typedef "__uint16_t" (.int .u16))))), ("peer_sigalgslen", (.typedef "size_t" (.int .u64))), ("peer_cert_sigalgslen", (.typedef "size_t" (.int .u64))), ("peer_sigalg", (.ptr (.const_ (.structTy "sigalg_lookup_st")))), ("valid_flags", (.ptr (.typedef "uint32_t" (.typedef "__uint32_t" (.int .u32))))), ("mask_k", (.typedef "uint32_t" (.typedef "__uint32_t" (.int .u32)))), ("mask_a", (.typedef "uint32_t" (.typedef "__uint32_t" (.int .u32)))), ("min_ver", (.int .i32)), ("max_ver", (.int .i32))])), ("previous_client_finished", (.array (.int .u8) (some 64))), ("previous_client_finished_len", (.typedef "size_t" (.int .u64))), ("previous_server_finished", (.array (.int .u8) (some 64))), ("previous_server_finished_len", (.typedef "size_t" (.int .u64))), ("send_connection_binding", (.int .i32)), ("npn_seen", (.int .i32)), ("alpn_selected", (.ptr (.int .u8))), ("alpn_selected_len", (.typedef "size_t" (.int .u64))), ("alpn_proposed", (.ptr (.int .u8))), ("alpn_proposed_len", (.typedef "size_t" (.int .u64))), ("alpn_sent", (.int .i32)), ("is_probably_safari", (.int .i8)), ("did_kex", (.int .i8)), ("group_id", (.typedef "uint16_t" (.typedef "__uint16_t" (.int .u16)))), ("peer_tmp", (.ptr (.typedef "EVP_PKEY" (.structTy "evp_pkey_st")))), ("group_id_candidate", (.typedef "uint16_t" (.typedef "__uint16_t" (.int .u16))))]) "flags" = some (0, (.int .i64))) :
    PCMBodyValid prog cfg ext n "init_ems" OpenSSL.SslStatem.Extensions.sourceTU_fn_init_ems (init_ems_inferred_spec prog.tags) := by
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

/-- `init_post_handshake_auth`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
The postcondition says that the result is canonical and hands the footprint back: a cell
that is only read as it was, any other cell without its value. -/
def init_post_handshake_auth_inferred_spec (tags : TypeEnv) : PCMFnSpec where
  paramTys := OpenSSL.SslStatem.Extensions.sourceTU_fn_init_post_handshake_auth.params.map (·.ty)
  retTy := OpenSSL.SslStatem.Extensions.sourceTU_fn_init_post_handshake_auth.retTy
  ghost := BlockId × Nat × BitVec 32
  pre := fun g args =>
    ⌜args = [.ptr g.1 (Int64.ofInt (g.2.1 : Int)), .int .u32 g.2.2] ∧ g.2.1 + 3512 < ptrDiffLimit⌝ ∗
    PointsToAny tags g.1 (g.2.1 + 3512) (.typedef "SSL_PHA_STATE" (.int .u32))
  post := fun g _ rv =>
    ⌜PCMRetCanon OpenSSL.SslStatem.Extensions.sourceTU_fn_init_post_handshake_auth.retTy rv⌝ ∗
    PointsToAny tags g.1 (g.2.1 + 3512) (.typedef "SSL_PHA_STATE" (.int .u32))

theorem init_post_handshake_auth_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat}
    (hfl0 : fieldLayout? prog.tags (.structTy "ssl_connection_st") "post_handshake_auth" = some (3512, (.typedef "SSL_PHA_STATE" (.int .u32))))
    (hen0 : enumConst? prog.tags "SSL_PHA_NONE" = some 0)
    (hgl0 : (prog.fnStatics "init_post_handshake_auth" ++ prog.globalEnv).lookup "SSL_PHA_NONE" = none) :
    PCMBodyValid prog cfg ext n "init_post_handshake_auth" OpenSSL.SslStatem.Extensions.sourceTU_fn_init_post_handshake_auth (init_post_handshake_auth_inferred_spec prog.tags) := by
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

/-- `init_srtp`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
The postcondition says that the result is canonical and hands the footprint back: a cell
that is only read as it was, any other cell without its value. -/
def init_srtp_inferred_spec (tags : TypeEnv) : PCMFnSpec where
  paramTys := OpenSSL.SslStatem.Extensions.sourceTU_fn_init_srtp.params.map (·.ty)
  retTy := OpenSSL.SslStatem.Extensions.sourceTU_fn_init_srtp.retTy
  ghost := BlockId × Nat × BitVec 32 × Frac × BitVec 32
  pre := fun g args =>
    ⌜args = [.ptr g.1 (Int64.ofInt (g.2.1 : Int)), .int .u32 g.2.2.1] ∧ g.2.1 + 3496 < ptrDiffLimit⌝ ∗
    PointsTo tags g.1 (g.2.1 + 120) g.2.2.2.1 (.int .i32) (.int .i32 g.2.2.2.2) ∗
    PointsToAny tags g.1 (g.2.1 + 3496) (.ptr (.typedef "SRTP_PROTECTION_PROFILE" (.structTy "srtp_protection_profile_st")))
  post := fun g _ rv =>
    ⌜PCMRetCanon OpenSSL.SslStatem.Extensions.sourceTU_fn_init_srtp.retTy rv⌝ ∗
    PointsTo tags g.1 (g.2.1 + 120) g.2.2.2.1 (.int .i32) (.int .i32 g.2.2.2.2) ∗
    PointsToAny tags g.1 (g.2.1 + 3496) (.ptr (.typedef "SRTP_PROTECTION_PROFILE" (.structTy "srtp_protection_profile_st")))

theorem init_srtp_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat}
    (hfl0 : fieldLayout? prog.tags (.structTy "ssl_connection_st") "server" = some (120, (.int .i32)))
    (hfl1 : fieldLayout? prog.tags (.structTy "ssl_connection_st") "srtp_profile" = some (3496, (.ptr (.typedef "SRTP_PROTECTION_PROFILE" (.structTy "srtp_protection_profile_st"))))) :
    PCMBodyValid prog cfg ext n "init_srtp" OpenSSL.SslStatem.Extensions.sourceTU_fn_init_srtp (init_srtp_inferred_spec prog.tags) := by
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

/-- `tls_construct_compress_certificate`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
The postcondition is weak: it says only that the result is canonical and does not hand the
footprint back. -/
def tls_construct_compress_certificate_inferred_spec (_tags : TypeEnv) : PCMFnSpec where
  paramTys := OpenSSL.SslStatem.Extensions.sourceTU_fn_tls_construct_compress_certificate.params.map (·.ty)
  retTy := OpenSSL.SslStatem.Extensions.sourceTU_fn_tls_construct_compress_certificate.retTy
  ghost := BlockId × Nat × BlockId × Nat × BitVec 32 × BlockId × Nat × BitVec 64
  pre := fun g args =>
    ⌜args = [.ptr g.1 (Int64.ofInt (g.2.1 : Int)), .ptr g.2.2.1 (Int64.ofInt (g.2.2.2.1 : Int)), .int .u32 g.2.2.2.2.1, .ptr g.2.2.2.2.2.1 (Int64.ofInt (g.2.2.2.2.2.2.1 : Int)), .int .u64 g.2.2.2.2.2.2.2] ∧ g.2.1 < ptrDiffLimit ∧ g.2.2.2.1 < ptrDiffLimit ∧ g.2.2.2.2.2.2.1 < ptrDiffLimit⌝ ∗
    pemp
  post := fun _ _ rv => ⌜PCMRetCanon OpenSSL.SslStatem.Extensions.sourceTU_fn_tls_construct_compress_certificate.retTy rv⌝

theorem tls_construct_compress_certificate_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat}
    (hen0 : enumConst? prog.tags "EXT_RETURN_NOT_SENT" = some 2)
    (hgl0 : (prog.fnStatics "tls_construct_compress_certificate" ++ prog.globalEnv).lookup "EXT_RETURN_NOT_SENT" = none) :
    PCMBodyValid prog cfg ext n "tls_construct_compress_certificate" OpenSSL.SslStatem.Extensions.sourceTU_fn_tls_construct_compress_certificate (tls_construct_compress_certificate_inferred_spec prog.tags) := by
  pcm_enter
  rcases _g with ⟨b0, o0, b1, o1, _x2, b3, o3, _x4⟩
  have ⟨⟨heq, _hlim0, _hlim1, _hlim2⟩, _hSt⟩ := _hSt.elim_pure_sep_right
  dsimp only at heq _hSt _hlim0 _hlim1 _hlim2
  injection heq with _ha0 heq
  injection heq with _ha1 heq
  injection heq with _ha2 heq
  injection heq with _ha3 heq
  injection heq with _ha4 _
  subst _ha0
  subst _ha1
  subst _ha3
  pcm_run

end

section

open C99 Machine C99.Sem C99.Spec C99.Proof C99.Logic SepLogic SepLogic.PCM

/-- `tls_hrr_cookie_required`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
The postcondition says that the result is canonical and hands the footprint back: a cell
that is only read as it was, any other cell without its value. -/
def tls_hrr_cookie_required_inferred_spec (tags : TypeEnv) : PCMFnSpec where
  paramTys := OpenSSL.SslStatem.Extensions.sourceTU_fn_tls_hrr_cookie_required.params.map (·.ty)
  retTy := OpenSSL.SslStatem.Extensions.sourceTU_fn_tls_hrr_cookie_required.retTy
  ghost := BlockId × Nat × BlockId × Nat × BlockId × Nat × Frac × BitVec 64 × BitVec 64 × BitVec 32
  pre := fun g args =>
    ⌜args = [.ptr g.1 (Int64.ofInt (g.2.1 : Int))] ∧ g.2.1 + 2560 < ptrDiffLimit ∧ g.2.2.2.1 + 216 < ptrDiffLimit ∧ g.2.2.2.2.2.1 + 80 < ptrDiffLimit⌝ ∗
    PointsTo tags g.1 (g.2.1 + 24) g.2.2.2.2.2.2.1 (.ptr (.const_ (.typedef "SSL_METHOD" (.structTy "ssl_method_st")))) (.ptr g.2.2.1 (Int64.ofInt (g.2.2.2.1 : Int))) ∗
    PointsTo tags g.1 (g.2.1 + 368) g.2.2.2.2.2.2.1 (.int .i64) (.int .i64 g.2.2.2.2.2.2.2.1) ∗
    PointsTo tags g.1 (g.2.1 + 2560) g.2.2.2.2.2.2.1 (.typedef "uint64_t" (.typedef "__uint64_t" (.int .u64))) (.int .u64 g.2.2.2.2.2.2.2.2.1) ∗
    PointsTo tags g.2.2.1 (g.2.2.2.1 + 216) g.2.2.2.2.2.2.1 (.ptr (.const_ (.structTy "ssl3_enc_method"))) (.ptr g.2.2.2.2.1 (Int64.ofInt (g.2.2.2.2.2.1 : Int))) ∗
    PointsTo tags g.2.2.2.2.1 (g.2.2.2.2.2.1 + 80) g.2.2.2.2.2.2.1 (.typedef "uint32_t" (.typedef "__uint32_t" (.int .u32))) (.int .u32 g.2.2.2.2.2.2.2.2.2)
  post := fun g _ rv =>
    ⌜PCMRetCanon OpenSSL.SslStatem.Extensions.sourceTU_fn_tls_hrr_cookie_required.retTy rv⌝ ∗
    PointsTo tags g.1 (g.2.1 + 24) g.2.2.2.2.2.2.1 (.ptr (.const_ (.typedef "SSL_METHOD" (.structTy "ssl_method_st")))) (.ptr g.2.2.1 (Int64.ofInt (g.2.2.2.1 : Int))) ∗
    PointsTo tags g.1 (g.2.1 + 368) g.2.2.2.2.2.2.1 (.int .i64) (.int .i64 g.2.2.2.2.2.2.2.1) ∗
    PointsTo tags g.1 (g.2.1 + 2560) g.2.2.2.2.2.2.1 (.typedef "uint64_t" (.typedef "__uint64_t" (.int .u64))) (.int .u64 g.2.2.2.2.2.2.2.2.1) ∗
    PointsTo tags g.2.2.1 (g.2.2.2.1 + 216) g.2.2.2.2.2.2.1 (.ptr (.const_ (.structTy "ssl3_enc_method"))) (.ptr g.2.2.2.2.1 (Int64.ofInt (g.2.2.2.2.2.1 : Int))) ∗
    PointsTo tags g.2.2.2.2.1 (g.2.2.2.2.2.1 + 80) g.2.2.2.2.2.2.1 (.typedef "uint32_t" (.typedef "__uint32_t" (.int .u32))) (.int .u32 g.2.2.2.2.2.2.2.2.2)

theorem tls_hrr_cookie_required_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat}
    (hfl0 : fieldLayout? prog.tags (.structTy "ssl_connection_st") "s3" = some (368, (.anonStruct [("flags", (.int .i64)), ("server_random", (.array (.int .u8) (some 32))), ("client_random", (.array (.int .u8) (some 32))), ("handshake_buffer", (.ptr (.typedef "BIO" (.structTy "bio_st")))), ("handshake_dgst", (.ptr (.typedef "EVP_MD_CTX" (.structTy "evp_md_ctx_st")))), ("change_cipher_spec", (.int .i32)), ("warn_alert", (.int .i32)), ("fatal_alert", (.int .i32)), ("alert_dispatch", (.int .i32)), ("send_alert", (.array (.int .u8) (some 2))), ("app_fatal_alert", (.int .i32)), ("renegotiate", (.int .i32)), ("total_renegotiations", (.int .i32)), ("num_renegotiations", (.int .i32)), ("in_read_app_data", (.int .i32)), ("tmp", (.anonStruct [("finish_md", (.array (.int .u8) (some 128))), ("finish_md_len", (.typedef "size_t" (.int .u64))), ("peer_finish_md", (.array (.int .u8) (some 128))), ("peer_finish_md_len", (.typedef "size_t" (.int .u64))), ("message_size", (.typedef "size_t" (.int .u64))), ("message_type", (.int .i32)), ("record_epoch", (.typedef "uint64_t" (.typedef "__uint64_t" (.int .u64)))), ("record_seq_num", (.typedef "uint64_t" (.typedef "__uint64_t" (.int .u64)))), ("new_cipher", (.ptr (.const_ (.typedef "SSL_CIPHER" (.structTy "ssl_cipher_st"))))), ("pkey", (.ptr (.typedef "EVP_PKEY" (.structTy "evp_pkey_st")))), ("ks_pkey", (.array (.ptr (.typedef "EVP_PKEY" (.structTy "evp_pkey_st"))) (some 4))), ("ks_group_id", (.array (.typedef "uint16_t" (.typedef "__uint16_t" (.int .u16))) (some 4))), ("num_ks_pkey", (.typedef "size_t" (.int .u64))), ("cert_req", (.int .i32)), ("ctype", (.ptr (.typedef "uint8_t" (.typedef "__uint8_t" (.int .u8))))), ("ctype_len", (.typedef "size_t" (.int .u64))), ("peer_ca_names", (.ptr (.structTy "stack_st_X509_NAME"))), ("key_block_length", (.typedef "size_t" (.int .u64))), ("key_block", (.ptr (.int .u8))), ("new_sym_enc", (.ptr (.const_ (.typedef "EVP_CIPHER" (.structTy "evp_cipher_st"))))), ("new_sym_enc_sn", (.ptr (.const_ (.typedef "EVP_CIPHER" (.structTy "evp_cipher_st"))))), ("new_hash", (.ptr (.const_ (.typedef "EVP_MD" (.structTy "evp_md_st"))))), ("new_mac_pkey_type", (.int .i32)), ("new_mac_secret_size", (.typedef "size_t" (.int .u64))), ("new_compression", (.ptr (.const_ (.typedef "SSL_COMP" (.structTy "ssl_comp_st"))))), ("cert_request", (.int .i32)), ("ciphers_raw", (.ptr (.int .u8))), ("ciphers_rawlen", (.typedef "size_t" (.int .u64))), ("pms", (.ptr (.int .u8))), ("pmslen", (.typedef "size_t" (.int .u64))), ("psk", (.ptr (.int .u8))), ("psklen", (.typedef "size_t" (.int .u64))), ("sigalg", (.ptr (.const_ (.structTy "sigalg_lookup_st")))), ("cert", (.ptr (.typedef "CERT_PKEY" (.structTy "cert_pkey_st")))), ("pending_peer_chain", (.ptr (.structTy "stack_st_X509"))), ("pending_peer_rpk", (.ptr (.typedef "EVP_PKEY" (.structTy "evp_pkey_st")))), ("peer_sigalgs", (.ptr (.typedef "uint16_t" (.typedef "__uint16_t" (.int .u16))))), ("peer_cert_sigalgs", (.ptr (.typedef "uint16_t" (.typedef "__uint16_t" (.int .u16))))), ("peer_sigalgslen", (.typedef "size_t" (.int .u64))), ("peer_cert_sigalgslen", (.typedef "size_t" (.int .u64))), ("peer_sigalg", (.ptr (.const_ (.structTy "sigalg_lookup_st")))), ("valid_flags", (.ptr (.typedef "uint32_t" (.typedef "__uint32_t" (.int .u32))))), ("mask_k", (.typedef "uint32_t" (.typedef "__uint32_t" (.int .u32)))), ("mask_a", (.typedef "uint32_t" (.typedef "__uint32_t" (.int .u32)))), ("min_ver", (.int .i32)), ("max_ver", (.int .i32))])), ("previous_client_finished", (.array (.int .u8) (some 64))), ("previous_client_finished_len", (.typedef "size_t" (.int .u64))), ("previous_server_finished", (.array (.int .u8) (some 64))), ("previous_server_finished_len", (.typedef "size_t" (.int .u64))), ("send_connection_binding", (.int .i32)), ("npn_seen", (.int .i32)), ("alpn_selected", (.ptr (.int .u8))), ("alpn_selected_len", (.typedef "size_t" (.int .u64))), ("alpn_proposed", (.ptr (.int .u8))), ("alpn_proposed_len", (.typedef "size_t" (.int .u64))), ("alpn_sent", (.int .i32)), ("is_probably_safari", (.int .i8)), ("did_kex", (.int .i8)), ("group_id", (.typedef "uint16_t" (.typedef "__uint16_t" (.int .u16)))), ("peer_tmp", (.ptr (.typedef "EVP_PKEY" (.structTy "evp_pkey_st")))), ("group_id_candidate", (.typedef "uint16_t" (.typedef "__uint16_t" (.int .u16))))])))
    (hfl1 : fieldLayout? prog.tags (.anonStruct [("flags", (.int .i64)), ("server_random", (.array (.int .u8) (some 32))), ("client_random", (.array (.int .u8) (some 32))), ("handshake_buffer", (.ptr (.typedef "BIO" (.structTy "bio_st")))), ("handshake_dgst", (.ptr (.typedef "EVP_MD_CTX" (.structTy "evp_md_ctx_st")))), ("change_cipher_spec", (.int .i32)), ("warn_alert", (.int .i32)), ("fatal_alert", (.int .i32)), ("alert_dispatch", (.int .i32)), ("send_alert", (.array (.int .u8) (some 2))), ("app_fatal_alert", (.int .i32)), ("renegotiate", (.int .i32)), ("total_renegotiations", (.int .i32)), ("num_renegotiations", (.int .i32)), ("in_read_app_data", (.int .i32)), ("tmp", (.anonStruct [("finish_md", (.array (.int .u8) (some 128))), ("finish_md_len", (.typedef "size_t" (.int .u64))), ("peer_finish_md", (.array (.int .u8) (some 128))), ("peer_finish_md_len", (.typedef "size_t" (.int .u64))), ("message_size", (.typedef "size_t" (.int .u64))), ("message_type", (.int .i32)), ("record_epoch", (.typedef "uint64_t" (.typedef "__uint64_t" (.int .u64)))), ("record_seq_num", (.typedef "uint64_t" (.typedef "__uint64_t" (.int .u64)))), ("new_cipher", (.ptr (.const_ (.typedef "SSL_CIPHER" (.structTy "ssl_cipher_st"))))), ("pkey", (.ptr (.typedef "EVP_PKEY" (.structTy "evp_pkey_st")))), ("ks_pkey", (.array (.ptr (.typedef "EVP_PKEY" (.structTy "evp_pkey_st"))) (some 4))), ("ks_group_id", (.array (.typedef "uint16_t" (.typedef "__uint16_t" (.int .u16))) (some 4))), ("num_ks_pkey", (.typedef "size_t" (.int .u64))), ("cert_req", (.int .i32)), ("ctype", (.ptr (.typedef "uint8_t" (.typedef "__uint8_t" (.int .u8))))), ("ctype_len", (.typedef "size_t" (.int .u64))), ("peer_ca_names", (.ptr (.structTy "stack_st_X509_NAME"))), ("key_block_length", (.typedef "size_t" (.int .u64))), ("key_block", (.ptr (.int .u8))), ("new_sym_enc", (.ptr (.const_ (.typedef "EVP_CIPHER" (.structTy "evp_cipher_st"))))), ("new_sym_enc_sn", (.ptr (.const_ (.typedef "EVP_CIPHER" (.structTy "evp_cipher_st"))))), ("new_hash", (.ptr (.const_ (.typedef "EVP_MD" (.structTy "evp_md_st"))))), ("new_mac_pkey_type", (.int .i32)), ("new_mac_secret_size", (.typedef "size_t" (.int .u64))), ("new_compression", (.ptr (.const_ (.typedef "SSL_COMP" (.structTy "ssl_comp_st"))))), ("cert_request", (.int .i32)), ("ciphers_raw", (.ptr (.int .u8))), ("ciphers_rawlen", (.typedef "size_t" (.int .u64))), ("pms", (.ptr (.int .u8))), ("pmslen", (.typedef "size_t" (.int .u64))), ("psk", (.ptr (.int .u8))), ("psklen", (.typedef "size_t" (.int .u64))), ("sigalg", (.ptr (.const_ (.structTy "sigalg_lookup_st")))), ("cert", (.ptr (.typedef "CERT_PKEY" (.structTy "cert_pkey_st")))), ("pending_peer_chain", (.ptr (.structTy "stack_st_X509"))), ("pending_peer_rpk", (.ptr (.typedef "EVP_PKEY" (.structTy "evp_pkey_st")))), ("peer_sigalgs", (.ptr (.typedef "uint16_t" (.typedef "__uint16_t" (.int .u16))))), ("peer_cert_sigalgs", (.ptr (.typedef "uint16_t" (.typedef "__uint16_t" (.int .u16))))), ("peer_sigalgslen", (.typedef "size_t" (.int .u64))), ("peer_cert_sigalgslen", (.typedef "size_t" (.int .u64))), ("peer_sigalg", (.ptr (.const_ (.structTy "sigalg_lookup_st")))), ("valid_flags", (.ptr (.typedef "uint32_t" (.typedef "__uint32_t" (.int .u32))))), ("mask_k", (.typedef "uint32_t" (.typedef "__uint32_t" (.int .u32)))), ("mask_a", (.typedef "uint32_t" (.typedef "__uint32_t" (.int .u32)))), ("min_ver", (.int .i32)), ("max_ver", (.int .i32))])), ("previous_client_finished", (.array (.int .u8) (some 64))), ("previous_client_finished_len", (.typedef "size_t" (.int .u64))), ("previous_server_finished", (.array (.int .u8) (some 64))), ("previous_server_finished_len", (.typedef "size_t" (.int .u64))), ("send_connection_binding", (.int .i32)), ("npn_seen", (.int .i32)), ("alpn_selected", (.ptr (.int .u8))), ("alpn_selected_len", (.typedef "size_t" (.int .u64))), ("alpn_proposed", (.ptr (.int .u8))), ("alpn_proposed_len", (.typedef "size_t" (.int .u64))), ("alpn_sent", (.int .i32)), ("is_probably_safari", (.int .i8)), ("did_kex", (.int .i8)), ("group_id", (.typedef "uint16_t" (.typedef "__uint16_t" (.int .u16)))), ("peer_tmp", (.ptr (.typedef "EVP_PKEY" (.structTy "evp_pkey_st")))), ("group_id_candidate", (.typedef "uint16_t" (.typedef "__uint16_t" (.int .u16))))]) "flags" = some (0, (.int .i64)))
    (hfl2 : fieldLayout? prog.tags (.structTy "ssl_connection_st") "ssl" = some (0, (.structTy "ssl_st")))
    (hfl3 : fieldLayout? prog.tags (.structTy "ssl_st") "method" = some (24, (.ptr (.const_ (.typedef "SSL_METHOD" (.structTy "ssl_method_st"))))))
    (hfl4 : fieldLayout? prog.tags (.structTy "ssl_method_st") "ssl3_enc" = some (216, (.ptr (.const_ (.structTy "ssl3_enc_method")))))
    (hfl5 : fieldLayout? prog.tags (.structTy "ssl3_enc_method") "enc_flags" = some (80, (.typedef "uint32_t" (.typedef "__uint32_t" (.int .u32)))))
    (hfl6 : fieldLayout? prog.tags (.structTy "ssl_connection_st") "options" = some (2560, (.typedef "uint64_t" (.typedef "__uint64_t" (.int .u64))))) :
    PCMBodyValid prog cfg ext n "tls_hrr_cookie_required" OpenSSL.SslStatem.Extensions.sourceTU_fn_tls_hrr_cookie_required (tls_hrr_cookie_required_inferred_spec prog.tags) := by
  pcm_enter
  rcases _g with ⟨b0, o0, b1, o1, b2, o2, q, v0, v4, v3⟩
  have ⟨⟨heq, _hlim0, _hlim1, _hlim2⟩, _hSt⟩ := _hSt.elim_pure_sep_right
  dsimp only at heq _hSt _hlim0 _hlim1 _hlim2
  injection heq with _ha0 _
  subst _ha0
  pcm_run

end

section

open C99 Machine C99.Sem C99.Spec C99.Proof C99.Logic SepLogic SepLogic.PCM

/-- `tls_parse_compress_certificate`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
The postcondition is weak: it says only that the result is canonical and does not hand the
footprint back. -/
def tls_parse_compress_certificate_inferred_spec (_tags : TypeEnv) : PCMFnSpec where
  paramTys := OpenSSL.SslStatem.Extensions.sourceTU_fn_tls_parse_compress_certificate.params.map (·.ty)
  retTy := OpenSSL.SslStatem.Extensions.sourceTU_fn_tls_parse_compress_certificate.retTy
  ghost := BlockId × Nat × BlockId × Nat × BitVec 32 × BlockId × Nat × BitVec 64
  pre := fun g args =>
    ⌜args = [.ptr g.1 (Int64.ofInt (g.2.1 : Int)), .ptr g.2.2.1 (Int64.ofInt (g.2.2.2.1 : Int)), .int .u32 g.2.2.2.2.1, .ptr g.2.2.2.2.2.1 (Int64.ofInt (g.2.2.2.2.2.2.1 : Int)), .int .u64 g.2.2.2.2.2.2.2] ∧ g.2.1 < ptrDiffLimit ∧ g.2.2.2.1 < ptrDiffLimit ∧ g.2.2.2.2.2.2.1 < ptrDiffLimit⌝ ∗
    pemp
  post := fun _ _ rv => ⌜PCMRetCanon OpenSSL.SslStatem.Extensions.sourceTU_fn_tls_parse_compress_certificate.retTy rv⌝

theorem tls_parse_compress_certificate_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat} :
    PCMBodyValid prog cfg ext n "tls_parse_compress_certificate" OpenSSL.SslStatem.Extensions.sourceTU_fn_tls_parse_compress_certificate (tls_parse_compress_certificate_inferred_spec prog.tags) := by
  pcm_enter
  rcases _g with ⟨b0, o0, b1, o1, _x2, b3, o3, _x4⟩
  have ⟨⟨heq, _hlim0, _hlim1, _hlim2⟩, _hSt⟩ := _hSt.elim_pure_sep_right
  dsimp only at heq _hSt _hlim0 _hlim1 _hlim2
  injection heq with _ha0 heq
  injection heq with _ha1 heq
  injection heq with _ha2 heq
  injection heq with _ha3 heq
  injection heq with _ha4 _
  subst _ha0
  subst _ha1
  subst _ha3
  pcm_run

end

section

open C99 Machine C99.Sem C99.Spec C99.Proof C99.Logic SepLogic SepLogic.PCM

/-- `validate_context`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
The postcondition says that the result is canonical and hands the footprint back: a cell
that is only read as it was, any other cell without its value. -/
def validate_context_inferred_spec (tags : TypeEnv) : PCMFnSpec where
  paramTys := OpenSSL.SslStatem.Extensions.sourceTU_fn_validate_context.params.map (·.ty)
  retTy := OpenSSL.SslStatem.Extensions.sourceTU_fn_validate_context.retTy
  ghost := BlockId × Nat × BitVec 32 × BitVec 32 × BlockId × Nat × BlockId × Nat × Frac × BitVec 32
  pre := fun g args =>
    ⌜args = [.ptr g.1 (Int64.ofInt (g.2.1 : Int)), .int .u32 g.2.2.1, .int .u32 g.2.2.2.1] ∧ g.2.1 + 24 < ptrDiffLimit ∧ g.2.2.2.2.2.1 + 216 < ptrDiffLimit ∧ g.2.2.2.2.2.2.2.1 + 80 < ptrDiffLimit⌝ ∗
    PointsTo tags g.1 (g.2.1 + 24) g.2.2.2.2.2.2.2.2.1 (.ptr (.const_ (.typedef "SSL_METHOD" (.structTy "ssl_method_st")))) (.ptr g.2.2.2.2.1 (Int64.ofInt (g.2.2.2.2.2.1 : Int))) ∗
    PointsTo tags g.2.2.2.2.1 (g.2.2.2.2.2.1 + 216) g.2.2.2.2.2.2.2.2.1 (.ptr (.const_ (.structTy "ssl3_enc_method"))) (.ptr g.2.2.2.2.2.2.1 (Int64.ofInt (g.2.2.2.2.2.2.2.1 : Int))) ∗
    PointsTo tags g.2.2.2.2.2.2.1 (g.2.2.2.2.2.2.2.1 + 80) g.2.2.2.2.2.2.2.2.1 (.typedef "uint32_t" (.typedef "__uint32_t" (.int .u32))) (.int .u32 g.2.2.2.2.2.2.2.2.2)
  post := fun g _ rv =>
    ⌜PCMRetCanon OpenSSL.SslStatem.Extensions.sourceTU_fn_validate_context.retTy rv⌝ ∗
    PointsTo tags g.1 (g.2.1 + 24) g.2.2.2.2.2.2.2.2.1 (.ptr (.const_ (.typedef "SSL_METHOD" (.structTy "ssl_method_st")))) (.ptr g.2.2.2.2.1 (Int64.ofInt (g.2.2.2.2.2.1 : Int))) ∗
    PointsTo tags g.2.2.2.2.1 (g.2.2.2.2.2.1 + 216) g.2.2.2.2.2.2.2.2.1 (.ptr (.const_ (.structTy "ssl3_enc_method"))) (.ptr g.2.2.2.2.2.2.1 (Int64.ofInt (g.2.2.2.2.2.2.2.1 : Int))) ∗
    PointsTo tags g.2.2.2.2.2.2.1 (g.2.2.2.2.2.2.2.1 + 80) g.2.2.2.2.2.2.2.2.1 (.typedef "uint32_t" (.typedef "__uint32_t" (.int .u32))) (.int .u32 g.2.2.2.2.2.2.2.2.2)

theorem validate_context_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat}
    (hfl0 : fieldLayout? prog.tags (.structTy "ssl_connection_st") "ssl" = some (0, (.structTy "ssl_st")))
    (hfl1 : fieldLayout? prog.tags (.structTy "ssl_st") "method" = some (24, (.ptr (.const_ (.typedef "SSL_METHOD" (.structTy "ssl_method_st"))))))
    (hfl2 : fieldLayout? prog.tags (.structTy "ssl_method_st") "ssl3_enc" = some (216, (.ptr (.const_ (.structTy "ssl3_enc_method")))))
    (hfl3 : fieldLayout? prog.tags (.structTy "ssl3_enc_method") "enc_flags" = some (80, (.typedef "uint32_t" (.typedef "__uint32_t" (.int .u32))))) :
    PCMBodyValid prog cfg ext n "validate_context" OpenSSL.SslStatem.Extensions.sourceTU_fn_validate_context (validate_context_inferred_spec prog.tags) := by
  pcm_enter
  rcases _g with ⟨b0, o0, _x1, _x2, b3, o3, b4, o4, q, v2⟩
  have ⟨⟨heq, _hlim0, _hlim1, _hlim2⟩, _hSt⟩ := _hSt.elim_pure_sep_right
  dsimp only at heq _hSt _hlim0 _hlim1 _hlim2
  injection heq with _ha0 heq
  injection heq with _ha1 heq
  injection heq with _ha2 _
  subst _ha0
  pcm_run

end

end OpenSSL.Proof.Inferred.SslStatemExtensions
