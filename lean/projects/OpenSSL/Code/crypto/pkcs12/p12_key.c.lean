import C99.DSL

set_option maxRecDepth 2000000
set_option maxHeartbeats 0

namespace OpenSSL.CryptoPkcs12.P12Key

open C99

c_tu_begin sourceTU "crypto/pkcs12/p12_key.c"


c_typedef unsigned long size_t;

c_fwd struct bio_st;

c_typedef struct bio_st BIO;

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

c_proto void CRYPTO_clear_free(void * ptr, size_t num, const char * file, int line);

c_proto int BIO_hex_string(BIO * out, int indent, int width, const void * data, int datalen);

c_proto int BIO_printf(BIO * bio, const char * format, ...);

c_proto void ERR_new(void);

c_proto void ERR_set_debug(const char * file, int line, const char * func);

c_proto void ERR_set_error(int lib, int reason, const char * fmt, ...);

c_proto OSSL_PARAM OSSL_PARAM_construct_int(const char * key, int * buf);

c_proto OSSL_PARAM OSSL_PARAM_construct_utf8_string(const char * key, char * buf, size_t bsize);

c_proto OSSL_PARAM OSSL_PARAM_construct_octet_string(const char * key, void * buf, size_t bsize);

c_proto OSSL_PARAM OSSL_PARAM_construct_end(void);

c_proto const char * EVP_MD_get0_name(const EVP_MD * md);

c_proto int PKCS12_key_gen_asc_ex(const char * pass, int passlen, unsigned char * salt, int saltlen, int id, int iter, int n, unsigned char * out, const EVP_MD * md_type, OSSL_LIB_CTX * ctx, const char * propq);

c_proto int PKCS12_key_gen_uni_ex(unsigned char * pass, int passlen, unsigned char * salt, int saltlen, int id, int iter, int n, unsigned char * out, const EVP_MD * md_type, OSSL_LIB_CTX * ctx, const char * propq);

c_proto int PKCS12_key_gen_utf8_ex(const char * pass, int passlen, unsigned char * salt, int saltlen, int id, int iter, int n, unsigned char * out, const EVP_MD * md_type, OSSL_LIB_CTX * ctx, const char * propq);

c_proto unsigned char * OPENSSL_asc2uni(const char * asc, int asclen, unsigned char * * uni, int * unilen);

c_proto unsigned char * OPENSSL_utf82uni(const char * asc, int asclen, unsigned char * * uni, int * unilen);

c_proto void EVP_KDF_free(EVP_KDF * kdf);

c_proto EVP_KDF * EVP_KDF_fetch(OSSL_LIB_CTX * libctx, const char * algorithm, const char * properties);

c_proto EVP_KDF_CTX * EVP_KDF_CTX_new(EVP_KDF * kdf);

c_proto void EVP_KDF_CTX_free(EVP_KDF_CTX * ctx);

c_proto int EVP_KDF_derive(EVP_KDF_CTX * ctx, unsigned char * key, size_t keylen, const OSSL_PARAM * params);

c_global extern const char *const OSSL_KDF_PARAM_digest;

c_global extern const char *const OSSL_KDF_PARAM_iter;

c_global extern const char *const OSSL_KDF_PARAM_password;

c_global extern const char *const OSSL_KDF_PARAM_pkcs12_id;

c_global extern const char *const OSSL_KDF_PARAM_salt;

c_fn int PKCS12_key_gen_asc_ex(const char * pass, int passlen, unsigned char * salt, int saltlen, int id, int iter, int n, unsigned char * out, const EVP_MD * md_type, OSSL_LIB_CTX * ctx, const char * propq) {
  int ret;
  unsigned char * unipass;
  int uniplen;
  if (pass == ((void *)0)) {
    unipass = ((void *)0);
    uniplen = 0;
  } else
    if (!OPENSSL_asc2uni(pass, passlen, &unipass, &uniplen)) {
      (ERR_new(), ERR_set_debug("crypto/pkcs12/p12_key.c", 32, __func__), ERR_set_error)((35), ((35 | (2 << 18L))), ((void *)0));
      return 0;
    }
  ret = PKCS12_key_gen_uni_ex(unipass, uniplen, salt, saltlen, id, iter, n, out, md_type, ctx, propq);
  CRYPTO_clear_free(unipass, uniplen, "crypto/pkcs12/p12_key.c", 37);
  return ret > 0;
}

c_fn int PKCS12_key_gen_asc(const char * pass, int passlen, unsigned char * salt, int saltlen, int id, int iter, int n, unsigned char * out, const EVP_MD * md_type) {
  return PKCS12_key_gen_asc_ex(pass, passlen, salt, saltlen, id, iter, n, out, md_type, ((void *)0), ((void *)0));
}

c_fn int PKCS12_key_gen_utf8_ex(const char * pass, int passlen, unsigned char * salt, int saltlen, int id, int iter, int n, unsigned char * out, const EVP_MD * md_type, OSSL_LIB_CTX * ctx, const char * propq) {
  int ret;
  unsigned char * unipass;
  int uniplen;
  if (pass == ((void *)0)) {
    unipass = ((void *)0);
    uniplen = 0;
  } else
    if (!OPENSSL_utf82uni(pass, passlen, &unipass, &uniplen)) {
      (ERR_new(), ERR_set_debug("crypto/pkcs12/p12_key.c", 62, __func__), ERR_set_error)((35), ((35 | (2 << 18L))), ((void *)0));
      return 0;
    }
  ret = PKCS12_key_gen_uni_ex(unipass, uniplen, salt, saltlen, id, iter, n, out, md_type, ctx, propq);
  CRYPTO_clear_free(unipass, uniplen, "crypto/pkcs12/p12_key.c", 67);
  return ret > 0;
}

c_fn int PKCS12_key_gen_utf8(const char * pass, int passlen, unsigned char * salt, int saltlen, int id, int iter, int n, unsigned char * out, const EVP_MD * md_type) {
  return PKCS12_key_gen_utf8_ex(pass, passlen, salt, saltlen, id, iter, n, out, md_type, ((void *)0), ((void *)0));
}

c_fn int PKCS12_key_gen_uni_ex(unsigned char * pass, int passlen, unsigned char * salt, int saltlen, int id, int iter, int n, unsigned char * out, const EVP_MD * md_type, OSSL_LIB_CTX * libctx, const char * propq) {
  int res = 0;
  EVP_KDF * kdf;
  EVP_KDF_CTX * ctx;
  OSSL_PARAM params[6];
  OSSL_PARAM * p = params;
  if (n <= 0 || passlen < 0 || saltlen < 0 || out == ((void *)0) || md_type == ((void *)0) || (pass == ((void *)0) && passlen > 0) || (salt == ((void *)0) && saltlen > 0))
    return 0;
  kdf = EVP_KDF_fetch(libctx, "PKCS12KDF", propq);
  if (kdf == ((void *)0))
    return 0;
  ctx = EVP_KDF_CTX_new(kdf);
  EVP_KDF_free(kdf);
  if (ctx == ((void *)0))
    return 0;
  *p++ = OSSL_PARAM_construct_utf8_string(OSSL_KDF_PARAM_digest, (char *)EVP_MD_get0_name(md_type), 0);
  *p++ = OSSL_PARAM_construct_octet_string(OSSL_KDF_PARAM_password, pass, passlen);
  *p++ = OSSL_PARAM_construct_octet_string(OSSL_KDF_PARAM_salt, salt, saltlen);
  *p++ = OSSL_PARAM_construct_int(OSSL_KDF_PARAM_pkcs12_id, &id);
  *p++ = OSSL_PARAM_construct_int(OSSL_KDF_PARAM_iter, &iter);
  *p = OSSL_PARAM_construct_end();
  do {
    BIO * trc_out = ((void *)0);
    if (0) {
      BIO_printf(trc_out, "PKCS12_key_gen_uni_ex(): ID %d, ITER %d\x0a", id, iter);
      BIO_printf(trc_out, "Password (length %d):\x0a", passlen);
      BIO_hex_string(trc_out, 0, passlen, pass, passlen);
      BIO_printf(trc_out, "\x0a");
      BIO_printf(trc_out, "Salt (length %d):\x0a", saltlen);
      BIO_hex_string(trc_out, 0, saltlen, salt, saltlen);
      BIO_printf(trc_out, "\x0a");
    }
  } while (0);
  if (EVP_KDF_derive(ctx, out, (size_t)n, params)) {
    res = 1;
    do {
      BIO * trc_out = ((void *)0);
      if (0) {
        BIO_printf(trc_out, "Output KEY (length %d)\x0a", n);
        BIO_hex_string(trc_out, 0, n, out, n);
        BIO_printf(trc_out, "\x0a");
      }
    } while (0);
  }
  EVP_KDF_CTX_free(ctx);
  return res;
}

c_fn int PKCS12_key_gen_uni(unsigned char * pass, int passlen, unsigned char * salt, int saltlen, int id, int iter, int n, unsigned char * out, const EVP_MD * md_type) {
  return PKCS12_key_gen_uni_ex(pass, passlen, salt, saltlen, id, iter, n, out, md_type, ((void *)0), ((void *)0));
}

c_tu_end sourceTU

end OpenSSL.CryptoPkcs12.P12Key
