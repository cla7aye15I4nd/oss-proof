import C99.DSL

set_option maxRecDepth 2000000
set_option maxHeartbeats 0

namespace OpenSSL.SslQuic.QuicRecordUtil

open C99

c_tu_begin sourceTU "ssl/quic/quic_record_util.c"


c_typedef unsigned int __uint32_t;

c_typedef unsigned long __uint64_t;

c_typedef __uint32_t uint32_t;

c_typedef __uint64_t uint64_t;

c_typedef unsigned long size_t;

c_fwd struct evp_md_st;

c_typedef struct evp_md_st EVP_MD;

c_fwd struct evp_kdf_st;

c_typedef struct evp_kdf_st EVP_KDF;

c_fwd struct evp_kdf_ctx_st;

c_typedef struct evp_kdf_ctx_st EVP_KDF_CTX;

c_fwd struct ossl_lib_ctx_st;

c_typedef struct ossl_lib_ctx_st OSSL_LIB_CTX;

c_fwd struct ossl_param_st;

c_typedef struct ossl_param_st OSSL_PARAM;

c_struct ossl_param_st {
  const char * key;
  unsigned int data_type;
  void * data;
  size_t data_size;
  size_t return_size;
};

c_proto OSSL_PARAM OSSL_PARAM_construct_int(const char * key, int * buf);

c_proto OSSL_PARAM OSSL_PARAM_construct_utf8_string(const char * key, char * buf, size_t bsize);

c_proto OSSL_PARAM OSSL_PARAM_construct_octet_string(const char * key, void * buf, size_t bsize);

c_proto OSSL_PARAM OSSL_PARAM_construct_end(void);

c_proto const char * EVP_MD_get0_name(const EVP_MD * md);

c_proto EVP_MD * EVP_MD_fetch(OSSL_LIB_CTX * ctx, const char * algorithm, const char * properties);

c_proto int EVP_MD_up_ref(EVP_MD * md);

c_proto void EVP_MD_free(EVP_MD * md);

c_enum {
  QUIC_ENC_LEVEL_INITIAL = 0,
  QUIC_ENC_LEVEL_0RTT,
  QUIC_ENC_LEVEL_HANDSHAKE,
  QUIC_ENC_LEVEL_1RTT,
  QUIC_ENC_LEVEL_NUM
};

c_struct quic_conn_id_st {
  unsigned char id_len;
  unsigned char id[20];
};

c_typedef struct quic_conn_id_st QUIC_CONN_ID;

c_fwd struct ossl_qrx_st;

c_fwd struct ossl_qtx_st;

c_proto int ossl_quic_hkdf_extract(OSSL_LIB_CTX * libctx, const char * propq, const EVP_MD * md, const unsigned char * salt, size_t salt_len, const unsigned char * ikm, size_t ikm_len, unsigned char * out, size_t out_len);

c_typedef struct ossl_qrx_st OSSL_QRX;

c_proto int ossl_qrx_provide_secret(OSSL_QRX * qrx, uint32_t enc_level, uint32_t suite_id, EVP_MD * md, const unsigned char * secret, size_t secret_len);

c_typedef struct ossl_qtx_st OSSL_QTX;

c_proto int ossl_qtx_provide_secret(OSSL_QTX * qtx, uint32_t enc_level, uint32_t suite_id, EVP_MD * md, const unsigned char * secret, size_t secret_len);

c_proto int tls13_hkdf_expand_ex(OSSL_LIB_CTX * libctx, const char * propq, const EVP_MD * md, const unsigned char * secret, const unsigned char * label, size_t labellen, const unsigned char * data, size_t datalen, unsigned char * out, size_t outlen, int raise_error);

c_proto void EVP_KDF_free(EVP_KDF * kdf);

c_proto EVP_KDF * EVP_KDF_fetch(OSSL_LIB_CTX * libctx, const char * algorithm, const char * properties);

c_proto EVP_KDF_CTX * EVP_KDF_CTX_new(EVP_KDF * kdf);

c_proto void EVP_KDF_CTX_free(EVP_KDF_CTX * ctx);

c_proto int EVP_KDF_derive(EVP_KDF_CTX * ctx, unsigned char * key, size_t keylen, const OSSL_PARAM * params);

c_global extern const char *const OSSL_KDF_PARAM_digest;

c_global extern const char *const OSSL_KDF_PARAM_fips_key_check;

c_global extern const char *const OSSL_KDF_PARAM_key;

c_global extern const char *const OSSL_KDF_PARAM_mode;

c_global extern const char *const OSSL_KDF_PARAM_salt;

c_fn int ossl_quic_hkdf_extract(OSSL_LIB_CTX * libctx, const char * propq, const EVP_MD * md, const unsigned char * salt, size_t salt_len, const unsigned char * ikm, size_t ikm_len, unsigned char * out, size_t out_len) {
  int ret = 0;
  EVP_KDF * kdf = ((void *)0);
  EVP_KDF_CTX * kctx = ((void *)0);
  OSSL_PARAM params[8];
  OSSL_PARAM * p = params;
  int key_check = 0;
  int mode = 1;
  const char * md_name;
  if ((md_name = EVP_MD_get0_name(md)) == ((void *)0) || (kdf = EVP_KDF_fetch(libctx, "HKDF", propq)) == ((void *)0) || (kctx = EVP_KDF_CTX_new(kdf)) == ((void *)0))
    goto err;
  *p++ = OSSL_PARAM_construct_int(OSSL_KDF_PARAM_fips_key_check, &key_check);
  *p++ = OSSL_PARAM_construct_int(OSSL_KDF_PARAM_mode, &mode);
  *p++ = OSSL_PARAM_construct_utf8_string(OSSL_KDF_PARAM_digest, (char *)md_name, 0);
  *p++ = OSSL_PARAM_construct_octet_string(OSSL_KDF_PARAM_salt, (unsigned char *)salt, salt_len);
  *p++ = OSSL_PARAM_construct_octet_string(OSSL_KDF_PARAM_key, (unsigned char *)ikm, ikm_len);
  *p++ = OSSL_PARAM_construct_end();
  ret = EVP_KDF_derive(kctx, out, out_len, params);
  err:
  EVP_KDF_CTX_free(kctx);
  EVP_KDF_free(kdf);
  return ret;
}

c_global static const unsigned char quic_client_in_label[9] = {
  99, 108, 105, 101, 110, 116, 32, 105,
  110
};

c_global static const unsigned char quic_server_in_label[9] = {
  115, 101, 114, 118, 101, 114, 32, 105,
  110
};

c_global static const unsigned char quic_v1_initial_salt[20] = {
  56, 118, 44, 247, 245, 89, 52, 179,
  77, 23, 154, 230, 164, 200, 12, 173,
  204, 187, 127, 10
};

c_fn int ossl_quic_provide_initial_secret(OSSL_LIB_CTX * libctx, const char * propq, const QUIC_CONN_ID * dst_conn_id, int is_server, struct ossl_qrx_st * qrx, struct ossl_qtx_st * qtx) {
  unsigned char initial_secret[32];
  unsigned char client_initial_secret[32];
  unsigned char server_initial_secret[32];
  unsigned char * rx_secret;
  unsigned char * tx_secret;
  EVP_MD * sha256;
  if (qrx == ((void *)0) && qtx == ((void *)0))
    return 1;
  if ((sha256 = EVP_MD_fetch(libctx, "SHA256", propq)) == ((void *)0))
    return 0;
  if (is_server) {
    rx_secret = client_initial_secret;
    tx_secret = server_initial_secret;
  } else {
    rx_secret = server_initial_secret;
    tx_secret = client_initial_secret;
  }
  if (!ossl_quic_hkdf_extract(libctx, propq, sha256, quic_v1_initial_salt, (sizeof((quic_v1_initial_salt))), dst_conn_id->id, dst_conn_id->id_len, initial_secret, (sizeof((initial_secret)))))
    goto err;
  if (((qtx != ((void *)0) && tx_secret == client_initial_secret) || (qrx != ((void *)0) && rx_secret == client_initial_secret)) && !tls13_hkdf_expand_ex(libctx, propq, sha256, initial_secret, quic_client_in_label, (sizeof((quic_client_in_label))), ((void *)0), 0, client_initial_secret, (sizeof((client_initial_secret))), 1))
    goto err;
  if (((qtx != ((void *)0) && tx_secret == server_initial_secret) || (qrx != ((void *)0) && rx_secret == server_initial_secret)) && !tls13_hkdf_expand_ex(libctx, propq, sha256, initial_secret, quic_server_in_label, (sizeof((quic_server_in_label))), ((void *)0), 0, server_initial_secret, (sizeof((server_initial_secret))), 1))
    goto err;
  if (qrx != ((void *)0) && !ossl_qrx_provide_secret(qrx, QUIC_ENC_LEVEL_INITIAL, 1, sha256, rx_secret, (sizeof((server_initial_secret)))))
    goto err;
  if (qrx != ((void *)0) && qtx != ((void *)0) && !EVP_MD_up_ref(sha256)) {
    sha256 = ((void *)0);
    goto err;
  }
  if (qtx != ((void *)0) && !ossl_qtx_provide_secret(qtx, QUIC_ENC_LEVEL_INITIAL, 1, sha256, tx_secret, (sizeof((server_initial_secret)))))
    goto err;
  return 1;
  err:
  EVP_MD_free(sha256);
  return 0;
}

c_struct suite_info {
  const char * cipher_name;
  const char * md_name;
  uint32_t secret_len;
  uint32_t cipher_key_len;
  uint32_t cipher_iv_len;
  uint32_t cipher_tag_len;
  uint32_t hdr_prot_key_len;
  uint32_t hdr_prot_cipher_id;
  uint64_t max_pkt;
  uint64_t max_forged_pkt;
};

c_global static const struct suite_info suite_aes128gcm = {
  "AES-128-GCM", "SHA256", 32, 16, 12, 16, 16, 1,
  ((uint64_t)1) << 23, ((uint64_t)1) << 52
};

c_global static const struct suite_info suite_aes256gcm = {
  "AES-256-GCM", "SHA384", 48, 32, 12, 16, 32, 2,
  ((uint64_t)1) << 23, ((uint64_t)1) << 52
};

c_global static const struct suite_info suite_chacha20poly1305 = {
  "ChaCha20-Poly1305", "SHA256", 32, 32, 12, 16, 32, 3,
  (18446744073709551615UL) - 1, ((uint64_t)1) << 36
};

c_fn static const struct suite_info * get_suite(uint32_t suite_id) {
  switch (suite_id) {
  case 1:
    return &suite_aes128gcm;
  case 2:
    return &suite_aes256gcm;
  case 3:
    return &suite_chacha20poly1305;
  default:
    return ((void *)0);
  }
}

c_fn const char * ossl_qrl_get_suite_cipher_name(uint32_t suite_id) {
  const struct suite_info * c = get_suite(suite_id);
  return c != ((void *)0) ? c->cipher_name : ((void *)0);
}

c_fn const char * ossl_qrl_get_suite_md_name(uint32_t suite_id) {
  const struct suite_info * c = get_suite(suite_id);
  return c != ((void *)0) ? c->md_name : ((void *)0);
}

c_fn uint32_t ossl_qrl_get_suite_secret_len(uint32_t suite_id) {
  const struct suite_info * c = get_suite(suite_id);
  return c != ((void *)0) ? c->secret_len : 0;
}

c_fn uint32_t ossl_qrl_get_suite_cipher_key_len(uint32_t suite_id) {
  const struct suite_info * c = get_suite(suite_id);
  return c != ((void *)0) ? c->cipher_key_len : 0;
}

c_fn uint32_t ossl_qrl_get_suite_cipher_iv_len(uint32_t suite_id) {
  const struct suite_info * c = get_suite(suite_id);
  return c != ((void *)0) ? c->cipher_iv_len : 0;
}

c_fn uint32_t ossl_qrl_get_suite_cipher_tag_len(uint32_t suite_id) {
  const struct suite_info * c = get_suite(suite_id);
  return c != ((void *)0) ? c->cipher_tag_len : 0;
}

c_fn uint32_t ossl_qrl_get_suite_hdr_prot_cipher_id(uint32_t suite_id) {
  const struct suite_info * c = get_suite(suite_id);
  return c != ((void *)0) ? c->hdr_prot_cipher_id : 0;
}

c_fn uint32_t ossl_qrl_get_suite_hdr_prot_key_len(uint32_t suite_id) {
  const struct suite_info * c = get_suite(suite_id);
  return c != ((void *)0) ? c->hdr_prot_key_len : 0;
}

c_fn uint64_t ossl_qrl_get_suite_max_pkt(uint32_t suite_id) {
  const struct suite_info * c = get_suite(suite_id);
  return c != ((void *)0) ? c->max_pkt : (18446744073709551615UL);
}

c_fn uint64_t ossl_qrl_get_suite_max_forged_pkt(uint32_t suite_id) {
  const struct suite_info * c = get_suite(suite_id);
  return c != ((void *)0) ? c->max_forged_pkt : (18446744073709551615UL);
}

c_tu_end sourceTU

end OpenSSL.SslQuic.QuicRecordUtil
