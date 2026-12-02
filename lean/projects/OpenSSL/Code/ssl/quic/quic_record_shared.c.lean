import C99.DSL

set_option maxRecDepth 2000000
set_option maxHeartbeats 0

namespace OpenSSL.SslQuic.QuicRecordShared

open C99

c_tu_begin sourceTU "ssl/quic/quic_record_shared.c"


c_typedef unsigned int __uint32_t;

c_typedef unsigned long __uint64_t;

c_typedef __uint32_t uint32_t;

c_typedef __uint64_t uint64_t;

c_typedef unsigned long size_t;

c_fwd struct evp_cipher_st;

c_typedef struct evp_cipher_st EVP_CIPHER;

c_fwd struct evp_cipher_ctx_st;

c_typedef struct evp_cipher_ctx_st EVP_CIPHER_CTX;

c_fwd struct evp_md_st;

c_typedef struct evp_md_st EVP_MD;

c_fwd struct engine_st;

c_typedef struct engine_st ENGINE;

c_fwd struct ossl_lib_ctx_st;

c_typedef struct ossl_lib_ctx_st OSSL_LIB_CTX;

c_proto void OPENSSL_cleanse(void * ptr, size_t len);

c_pp "extern void * memcpy(void *restrict, const void *restrict, size_t) __attribute__((nothrow, nonnull(1, 2)));"
c_proto extern void * memcpy(void * __dest, const void * __src, size_t __n);

c_proto int EVP_CIPHER_get_key_length(const EVP_CIPHER * cipher);

c_proto int EVP_CIPHER_get_iv_length(const EVP_CIPHER * cipher);

c_proto EVP_CIPHER * EVP_CIPHER_fetch(OSSL_LIB_CTX * ctx, const char * algorithm, const char * properties);

c_proto void EVP_CIPHER_free(EVP_CIPHER * cipher);

c_proto EVP_MD * EVP_MD_fetch(OSSL_LIB_CTX * ctx, const char * algorithm, const char * properties);

c_proto void EVP_MD_free(EVP_MD * md);

c_proto int EVP_CipherInit_ex(EVP_CIPHER_CTX * ctx, const EVP_CIPHER * cipher, ENGINE * impl, const unsigned char * key, const unsigned char * iv, int enc);

c_proto EVP_CIPHER_CTX * EVP_CIPHER_CTX_new(void);

c_proto void EVP_CIPHER_CTX_free(EVP_CIPHER_CTX * c);

c_enum {
  QUIC_ENC_LEVEL_INITIAL = 0,
  QUIC_ENC_LEVEL_0RTT,
  QUIC_ENC_LEVEL_HANDSHAKE,
  QUIC_ENC_LEVEL_1RTT,
  QUIC_ENC_LEVEL_NUM
};

c_struct quic_hdr_protector_st {
  OSSL_LIB_CTX * libctx;
  const char * propq;
  EVP_CIPHER_CTX * cipher_ctx;
  EVP_CIPHER * cipher;
  uint32_t cipher_id;
};

c_typedef struct quic_hdr_protector_st QUIC_HDR_PROTECTOR;

c_proto int ossl_quic_hdr_protector_init(QUIC_HDR_PROTECTOR * hpr, OSSL_LIB_CTX * libctx, const char * propq, uint32_t cipher_id, const unsigned char * quic_hp_key, size_t quic_hp_key_len);

c_proto void ossl_quic_hdr_protector_cleanup(QUIC_HDR_PROTECTOR * hpr);

c_struct ossl_qrl_enc_level_st {
  QUIC_HDR_PROTECTOR hpr;
  EVP_MD * md;
  EVP_CIPHER_CTX * cctx[2];
  OSSL_LIB_CTX * libctx;
  const char * propq;
  uint64_t key_epoch;
  uint64_t op_count;
  uint32_t suite_id;
  uint32_t tag_len;
  unsigned char state;
  unsigned char is_tx;
  unsigned char iv[2][16];
  unsigned char ku[64];
};

c_typedef struct ossl_qrl_enc_level_st OSSL_QRL_ENC_LEVEL;

c_struct ossl_qrl_enc_level_set_st {
  OSSL_QRL_ENC_LEVEL el[4];
};

c_typedef struct ossl_qrl_enc_level_set_st OSSL_QRL_ENC_LEVEL_SET;

c_proto int ossl_qrl_enc_level_set_have_el(OSSL_QRL_ENC_LEVEL_SET * els, uint32_t enc_level);

c_proto OSSL_QRL_ENC_LEVEL * ossl_qrl_enc_level_set_get(OSSL_QRL_ENC_LEVEL_SET * els, uint32_t enc_level, int require_prov);

c_proto int ossl_qrl_enc_level_set_has_keyslot(OSSL_QRL_ENC_LEVEL_SET * els, uint32_t enc_level, unsigned char tgt_state, size_t keyslot);

c_proto int ossl_qrl_enc_level_set_key_update_done(OSSL_QRL_ENC_LEVEL_SET * els, uint32_t enc_level);

c_proto void ossl_qrl_enc_level_set_discard(OSSL_QRL_ENC_LEVEL_SET * els, uint32_t enc_level);

c_proto const char * ossl_qrl_get_suite_cipher_name(uint32_t suite_id);

c_proto const char * ossl_qrl_get_suite_md_name(uint32_t suite_id);

c_proto uint32_t ossl_qrl_get_suite_secret_len(uint32_t suite_id);

c_proto uint32_t ossl_qrl_get_suite_cipher_key_len(uint32_t suite_id);

c_proto uint32_t ossl_qrl_get_suite_cipher_iv_len(uint32_t suite_id);

c_proto uint32_t ossl_qrl_get_suite_cipher_tag_len(uint32_t suite_id);

c_proto uint32_t ossl_qrl_get_suite_hdr_prot_cipher_id(uint32_t suite_id);

c_proto uint32_t ossl_qrl_get_suite_hdr_prot_key_len(uint32_t suite_id);

c_proto void ERR_new(void);

c_proto void ERR_set_debug(const char * file, int line, const char * func);

c_proto void ERR_set_error(int lib, int reason, const char * fmt, ...);

c_proto int tls13_hkdf_expand_ex(OSSL_LIB_CTX * libctx, const char * propq, const EVP_MD * md, const unsigned char * secret, const unsigned char * label, size_t labellen, const unsigned char * data, size_t datalen, unsigned char * out, size_t outlen, int raise_error);

c_global static const unsigned char quic_v1_iv_label[7] = { 113, 117, 105, 99, 32, 105, 118 };

c_global static const unsigned char quic_v1_key_label[8] = { 113, 117, 105, 99, 32, 107, 101, 121 };

c_global static const unsigned char quic_v1_hp_label[7] = { 113, 117, 105, 99, 32, 104, 112 };

c_global static const unsigned char quic_v1_ku_label[7] = { 113, 117, 105, 99, 32, 107, 117 };

c_fn OSSL_QRL_ENC_LEVEL * ossl_qrl_enc_level_set_get(OSSL_QRL_ENC_LEVEL_SET * els, uint32_t enc_level, int require_prov) {
  OSSL_QRL_ENC_LEVEL * el;
  if (!__builtin_expect(!!((enc_level < QUIC_ENC_LEVEL_NUM) != 0), 1))
    return ((void *)0);
  el = &els->el[enc_level];
  if (require_prov)
    switch (el->state) {
    case 1:
    case 2:
    case 3:
      break;
    default:
      return ((void *)0);
    }
  return el;
}

c_fn int ossl_qrl_enc_level_set_have_el(OSSL_QRL_ENC_LEVEL_SET * els, uint32_t enc_level) {
  OSSL_QRL_ENC_LEVEL * el = ossl_qrl_enc_level_set_get(els, enc_level, 0);
  switch (el->state) {
  case 0:
    return 0;
  case 1:
  case 2:
  case 3:
    return 1;
  default:
  case 4:
    return -1;
  }
}

c_fn int ossl_qrl_enc_level_set_has_keyslot(OSSL_QRL_ENC_LEVEL_SET * els, uint32_t enc_level, unsigned char tgt_state, size_t keyslot) {
  OSSL_QRL_ENC_LEVEL * el = ossl_qrl_enc_level_set_get(els, enc_level, 0);
  if (!__builtin_expect(!!((el != ((void *)0) && keyslot < 2) != 0), 1))
    return 0;
  switch (tgt_state) {
  case 1:
  case 2:
    return enc_level == QUIC_ENC_LEVEL_1RTT || keyslot == 0;
  case 3:
    ((void)(0));
  return keyslot == (el->key_epoch & 1);
  default:
    return 0;
  }
}

c_fn static void el_teardown_keyslot(OSSL_QRL_ENC_LEVEL_SET * els, uint32_t enc_level, size_t keyslot) {
  OSSL_QRL_ENC_LEVEL * el = ossl_qrl_enc_level_set_get(els, enc_level, 0);
  if (el->cctx[keyslot] != ((void *)0)) {
    EVP_CIPHER_CTX_free(el->cctx[keyslot]);
    el->cctx[keyslot] = ((void *)0);
  }
  OPENSSL_cleanse(el->iv[keyslot], (sizeof((el->iv[keyslot]))));
}

c_fn static int el_build_keyslot(OSSL_QRL_ENC_LEVEL * el, const unsigned char * secret, size_t secret_len, EVP_CIPHER_CTX * * out_cctx, unsigned char * out_iv, size_t * out_iv_len) {
  unsigned char key[64];
  size_t key_len = 0;
  size_t iv_len = 0;
  const char * cipher_name = ((void *)0);
  EVP_CIPHER * cipher = ((void *)0);
  EVP_CIPHER_CTX * cctx = ((void *)0);
  *out_cctx = ((void *)0);
  *out_iv_len = 0;
  cipher_name = ossl_qrl_get_suite_cipher_name(el->suite_id);
  iv_len = ossl_qrl_get_suite_cipher_iv_len(el->suite_id);
  key_len = ossl_qrl_get_suite_cipher_key_len(el->suite_id);
  if (cipher_name == ((void *)0)) {
    (ERR_new(), ERR_set_debug("ssl/quic/quic_record_shared.c", 115, __func__), ERR_set_error)((20), ((259 | ((1 << 18L) | (2 << 18L)))), ((void *)0));
    return 0;
  }
  if (secret_len != ossl_qrl_get_suite_secret_len(el->suite_id) || secret_len > 64) {
    (ERR_new(), ERR_set_debug("ssl/quic/quic_record_shared.c", 121, __func__), ERR_set_error)((20), ((259 | ((1 << 18L) | (2 << 18L)))), ((void *)0));
    return 0;
  }
  if (!tls13_hkdf_expand_ex(el->libctx, el->propq, el->md, secret, quic_v1_iv_label, (sizeof((quic_v1_iv_label))), ((void *)0), 0, out_iv, iv_len, 1))
    goto err;
  if (!tls13_hkdf_expand_ex(el->libctx, el->propq, el->md, secret, quic_v1_key_label, (sizeof((quic_v1_key_label))), ((void *)0), 0, key, key_len, 1))
    goto err;
  if ((cipher = EVP_CIPHER_fetch(el->libctx, cipher_name, el->propq)) == ((void *)0)) {
    (ERR_new(), ERR_set_debug("ssl/quic/quic_record_shared.c", 139, __func__), ERR_set_error)((20), ((6 | (2 << 18L))), ((void *)0));
    goto err;
  }
  if ((cctx = EVP_CIPHER_CTX_new()) == ((void *)0)) {
    (ERR_new(), ERR_set_debug("ssl/quic/quic_record_shared.c", 144, __func__), ERR_set_error)((20), ((6 | (2 << 18L))), ((void *)0));
    goto err;
  }
  if (!__builtin_expect(!!((iv_len == (size_t)EVP_CIPHER_get_iv_length(cipher)) != 0), 1) || !__builtin_expect(!!((key_len == (size_t)EVP_CIPHER_get_key_length(cipher)) != 0), 1)) {
    (ERR_new(), ERR_set_debug("ssl/quic/quic_record_shared.c", 150, __func__), ERR_set_error)((20), ((259 | ((1 << 18L) | (2 << 18L)))), ((void *)0));
    goto err;
  }
  if (!EVP_CipherInit_ex(cctx, cipher, ((void *)0), key, out_iv, 0)) {
    (ERR_new(), ERR_set_debug("ssl/quic/quic_record_shared.c", 156, __func__), ERR_set_error)((20), ((6 | (2 << 18L))), ((void *)0));
    goto err;
  }
  *out_cctx = cctx;
  *out_iv_len = iv_len;
  OPENSSL_cleanse(key, (sizeof((key))));
  EVP_CIPHER_free(cipher);
  return 1;
  err:
  EVP_CIPHER_CTX_free(cctx);
  EVP_CIPHER_free(cipher);
  OPENSSL_cleanse(key, (sizeof((key))));
  OPENSSL_cleanse(out_iv, iv_len);
  return 0;
}

c_fn static void el_install_keyslot(OSSL_QRL_ENC_LEVEL * el, size_t keyslot, EVP_CIPHER_CTX * new_cctx, const unsigned char * new_iv, size_t new_iv_len) {
  ((void)(0));
  ((void)(0));
  el->cctx[keyslot] = new_cctx;
  memcpy(el->iv[keyslot], new_iv, new_iv_len);
}

c_fn static int el_setup_keyslot(OSSL_QRL_ENC_LEVEL_SET * els, uint32_t enc_level, unsigned char tgt_state, size_t keyslot, const unsigned char * secret, size_t secret_len) {
  OSSL_QRL_ENC_LEVEL * el = ossl_qrl_enc_level_set_get(els, enc_level, 0);
  EVP_CIPHER_CTX * new_cctx = ((void *)0);
  unsigned char new_iv[16];
  size_t new_iv_len = 16;
  if (!__builtin_expect(!!((el != ((void *)0) && ossl_qrl_enc_level_set_has_keyslot(els, enc_level, tgt_state, keyslot)) != 0), 1)) {
    (ERR_new(), ERR_set_debug("ssl/quic/quic_record_shared.c", 198, __func__), ERR_set_error)((20), ((262 | (2 << 18L))), ((void *)0));
    return 0;
  }
  if (!el_build_keyslot(el, secret, secret_len, &new_cctx, new_iv, &new_iv_len))
    return 0;
  el_install_keyslot(el, keyslot, new_cctx, new_iv, new_iv_len);
  OPENSSL_cleanse(new_iv, (sizeof((new_iv))));
  return 1;
}

c_fn int ossl_qrl_enc_level_set_provide_secret(OSSL_QRL_ENC_LEVEL_SET * els, OSSL_LIB_CTX * libctx, const char * propq, uint32_t enc_level, uint32_t suite_id, EVP_MD * md, const unsigned char * secret, size_t secret_len, unsigned char init_key_phase_bit, int is_tx) {
  OSSL_QRL_ENC_LEVEL * el = ossl_qrl_enc_level_set_get(els, enc_level, 0);
  unsigned char ku_key[64];
  unsigned char hpr_key[64];
  int have_ks0 = 0;
  int have_ks1 = 0;
  int own_md = 0;
  const char * md_name = ossl_qrl_get_suite_md_name(suite_id);
  size_t hpr_key_len;
  size_t init_keyslot;
  if (el == ((void *)0) || md_name == ((void *)0) || init_key_phase_bit > 1 || is_tx < 0 || is_tx > 1 || (init_key_phase_bit > 0 && enc_level != QUIC_ENC_LEVEL_1RTT)) {
    (ERR_new(), ERR_set_debug("ssl/quic/quic_record_shared.c", 233, __func__), ERR_set_error)((20), ((262 | (2 << 18L))), ((void *)0));
    return 0;
  }
  if (enc_level == QUIC_ENC_LEVEL_INITIAL && el->state == 1) {
    ossl_qrl_enc_level_set_discard(els, enc_level);
    el->state = 0;
  }
  if (el->state != 0) {
    (ERR_new(), ERR_set_debug("ssl/quic/quic_record_shared.c", 250, __func__), ERR_set_error)((20), ((259 | ((1 << 18L) | (2 << 18L)))), ((void *)0));
    return 0;
  }
  init_keyslot = is_tx ? 0 : init_key_phase_bit;
  hpr_key_len = ossl_qrl_get_suite_hdr_prot_key_len(suite_id);
  if (hpr_key_len == 0) {
    (ERR_new(), ERR_set_debug("ssl/quic/quic_record_shared.c", 257, __func__), ERR_set_error)((20), ((259 | ((1 << 18L) | (2 << 18L)))), ((void *)0));
    return 0;
  }
  if (md == ((void *)0)) {
    md = EVP_MD_fetch(libctx, md_name, propq);
    if (md == ((void *)0)) {
      (ERR_new(), ERR_set_debug("ssl/quic/quic_record_shared.c", 264, __func__), ERR_set_error)((20), ((6 | (2 << 18L))), ((void *)0));
      return 0;
    }
    own_md = 1;
  }
  el->libctx = libctx;
  el->propq = propq;
  el->md = md;
  el->suite_id = suite_id;
  el->tag_len = ossl_qrl_get_suite_cipher_tag_len(suite_id);
  el->op_count = 0;
  el->key_epoch = (uint64_t)init_key_phase_bit;
  el->is_tx = (unsigned char)is_tx;
  if (!tls13_hkdf_expand_ex(libctx, propq, md, secret, quic_v1_hp_label, (sizeof((quic_v1_hp_label))), ((void *)0), 0, hpr_key, hpr_key_len, 1))
    goto err;
  if (!el_setup_keyslot(els, enc_level, 1, init_keyslot, secret, secret_len))
    goto err;
  have_ks0 = 1;
  if (enc_level == QUIC_ENC_LEVEL_1RTT) {
    if (!tls13_hkdf_expand_ex(libctx, propq, md, secret, quic_v1_ku_label, (sizeof((quic_v1_ku_label))), ((void *)0), 0, is_tx ? el->ku : ku_key, secret_len, 1))
      goto err;
    if (!is_tx) {
      if (!el_setup_keyslot(els, enc_level, 1, !init_keyslot, ku_key, secret_len))
        goto err;
      have_ks1 = 1;
      if (!tls13_hkdf_expand_ex(libctx, propq, md, ku_key, quic_v1_ku_label, (sizeof((quic_v1_ku_label))), ((void *)0), 0, el->ku, secret_len, 1))
        goto err;
    }
  }
  if (!ossl_quic_hdr_protector_init(&el->hpr, libctx, propq, ossl_qrl_get_suite_hdr_prot_cipher_id(suite_id), hpr_key, hpr_key_len))
    goto err;
  OPENSSL_cleanse(hpr_key, (sizeof((hpr_key))));
  OPENSSL_cleanse(ku_key, (sizeof((ku_key))));
  el->state = 1;
  return 1;
  err:
  el->suite_id = 0;
  el->md = ((void *)0);
  OPENSSL_cleanse(hpr_key, (sizeof((hpr_key))));
  OPENSSL_cleanse(ku_key, (sizeof((ku_key))));
  OPENSSL_cleanse(el->ku, (sizeof((el->ku))));
  if (have_ks0)
    el_teardown_keyslot(els, enc_level, init_keyslot);
  if (have_ks1)
    el_teardown_keyslot(els, enc_level, !init_keyslot);
  if (own_md)
    EVP_MD_free(md);
  return 0;
}

c_fn int ossl_qrl_enc_level_set_key_update(OSSL_QRL_ENC_LEVEL_SET * els, uint32_t enc_level) {
  OSSL_QRL_ENC_LEVEL * el = ossl_qrl_enc_level_set_get(els, enc_level, 0);
  EVP_CIPHER_CTX * new_cctx = ((void *)0);
  unsigned char new_iv[16];
  size_t new_iv_len = 16;
  size_t secret_len;
  unsigned char new_ku[64];
  if (el == ((void *)0) || !__builtin_expect(!!((enc_level == QUIC_ENC_LEVEL_1RTT) != 0), 1)) {
    (ERR_new(), ERR_set_debug("ssl/quic/quic_record_shared.c", 372, __func__), ERR_set_error)((20), ((262 | (2 << 18L))), ((void *)0));
    return 0;
  }
  if (el->state != 1) {
    (ERR_new(), ERR_set_debug("ssl/quic/quic_record_shared.c", 377, __func__), ERR_set_error)((20), ((259 | ((1 << 18L) | (2 << 18L)))), ((void *)0));
    return 0;
  }
  if (!el->is_tx) {
    ++el->key_epoch;
    el->state = 2;
    return 1;
  }
  secret_len = ossl_qrl_get_suite_secret_len(el->suite_id);
  if (!tls13_hkdf_expand_ex(el->libctx, el->propq, el->md, el->ku, quic_v1_ku_label, (sizeof((quic_v1_ku_label))), ((void *)0), 0, new_ku, secret_len, 1))
    return 0;
  if (!el_build_keyslot(el, el->ku, secret_len, &new_cctx, new_iv, &new_iv_len))
    return 0;
  el_teardown_keyslot(els, enc_level, 0);
  el_install_keyslot(el, 0, new_cctx, new_iv, new_iv_len);
  OPENSSL_cleanse(new_iv, (sizeof((new_iv))));
  ++el->key_epoch;
  el->op_count = 0;
  memcpy(el->ku, new_ku, secret_len);
  return 1;
}

c_fn int ossl_qrl_enc_level_set_key_update_done(OSSL_QRL_ENC_LEVEL_SET * els, uint32_t enc_level) {
  OSSL_QRL_ENC_LEVEL * el = ossl_qrl_enc_level_set_get(els, enc_level, 0);
  if (el == ((void *)0) || !__builtin_expect(!!((enc_level == QUIC_ENC_LEVEL_1RTT) != 0), 1)) {
    (ERR_new(), ERR_set_debug("ssl/quic/quic_record_shared.c", 428, __func__), ERR_set_error)((20), ((262 | (2 << 18L))), ((void *)0));
    return 0;
  }
  el_teardown_keyslot(els, enc_level, ~el->key_epoch & 1);
  el->state = 3;
  return 1;
}

c_fn int ossl_qrl_enc_level_set_key_cooldown_done(OSSL_QRL_ENC_LEVEL_SET * els, uint32_t enc_level) {
  OSSL_QRL_ENC_LEVEL * el = ossl_qrl_enc_level_set_get(els, enc_level, 0);
  size_t secret_len;
  unsigned char new_ku[64];
  if (el == ((void *)0) || !__builtin_expect(!!((enc_level == QUIC_ENC_LEVEL_1RTT) != 0), 1)) {
    (ERR_new(), ERR_set_debug("ssl/quic/quic_record_shared.c", 450, __func__), ERR_set_error)((20), ((262 | (2 << 18L))), ((void *)0));
    return 0;
  }
  if (el->state == 2 && !ossl_qrl_enc_level_set_key_update_done(els, enc_level)) {
    (ERR_new(), ERR_set_debug("ssl/quic/quic_record_shared.c", 456, __func__), ERR_set_error)((20), ((259 | ((1 << 18L) | (2 << 18L)))), ((void *)0));
    return 0;
  }
  if (el->state != 3) {
    (ERR_new(), ERR_set_debug("ssl/quic/quic_record_shared.c", 461, __func__), ERR_set_error)((20), ((259 | ((1 << 18L) | (2 << 18L)))), ((void *)0));
    return 0;
  }
  secret_len = ossl_qrl_get_suite_secret_len(el->suite_id);
  if (!el_setup_keyslot(els, enc_level, 1, ~el->key_epoch & 1, el->ku, secret_len))
    return 0;
  if (!tls13_hkdf_expand_ex(el->libctx, el->propq, el->md, el->ku, quic_v1_ku_label, (sizeof((quic_v1_ku_label))), ((void *)0), 0, new_ku, secret_len, 1)) {
    el_teardown_keyslot(els, enc_level, ~el->key_epoch & 1);
    return 0;
  }
  memcpy(el->ku, new_ku, secret_len);
  el->state = 1;
  return 1;
}

c_fn void ossl_qrl_enc_level_set_discard(OSSL_QRL_ENC_LEVEL_SET * els, uint32_t enc_level) {
  OSSL_QRL_ENC_LEVEL * el = ossl_qrl_enc_level_set_get(els, enc_level, 0);
  if (el == ((void *)0) || el->state == 4)
    return;
  if (ossl_qrl_enc_level_set_have_el(els, enc_level) == 1) {
    ossl_quic_hdr_protector_cleanup(&el->hpr);
    el_teardown_keyslot(els, enc_level, 0);
    el_teardown_keyslot(els, enc_level, 1);
  }
  EVP_MD_free(el->md);
  el->md = ((void *)0);
  el->state = 4;
}

c_tu_end sourceTU

end OpenSSL.SslQuic.QuicRecordShared
