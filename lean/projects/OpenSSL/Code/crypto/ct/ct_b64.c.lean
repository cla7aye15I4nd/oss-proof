import C99.DSL

set_option maxRecDepth 2000000
set_option maxHeartbeats 0

namespace OpenSSL.CryptoCt.CtB64

open C99

c_tu_begin sourceTU "crypto/ct/ct_b64.c"


c_typedef unsigned long size_t;

c_pp "extern unsigned long strlen(const char *) __attribute__((nothrow, pure, nonnull(1)));"
c_proto extern unsigned long strlen(const char * __s);

c_typedef unsigned long __uint64_t;

c_typedef __uint64_t uint64_t;

c_fwd struct evp_pkey_st;

c_typedef struct evp_pkey_st EVP_PKEY;

c_fwd struct sct_st;

c_typedef struct sct_st SCT;

c_fwd struct ctlog_st;

c_typedef struct ctlog_st CTLOG;

c_fwd struct ossl_lib_ctx_st;

c_typedef struct ossl_lib_ctx_st OSSL_LIB_CTX;

c_pp "void * CRYPTO_malloc(size_t, const char *, int) __attribute__((malloc));"
c_proto void * CRYPTO_malloc(size_t num, const char * file, int line);

c_proto void CRYPTO_free(void * ptr, const char * file, int line);

c_proto int EVP_DecodeBlock(unsigned char * t, const unsigned char * f, int n);

c_proto void EVP_PKEY_free(EVP_PKEY * pkey);

c_proto EVP_PKEY * d2i_PUBKEY_ex(EVP_PKEY * * a, const unsigned char * * pp, long length, OSSL_LIB_CTX * libctx, const char * propq);

c_typedef enum { CT_LOG_ENTRY_TYPE_NOT_SET = -1, CT_LOG_ENTRY_TYPE_X509 = 0, CT_LOG_ENTRY_TYPE_PRECERT = 1 } ct_log_entry_type_t;

c_typedef enum { SCT_VERSION_NOT_SET = -1, SCT_VERSION_V1 = 0 } sct_version_t;

c_typedef enum { SCT_SOURCE_UNKNOWN, SCT_SOURCE_TLS_EXTENSION, SCT_SOURCE_X509V3_EXTENSION, SCT_SOURCE_OCSP_STAPLED_RESPONSE } sct_source_t;

c_typedef enum { SCT_VALIDATION_STATUS_NOT_SET, SCT_VALIDATION_STATUS_UNKNOWN_LOG, SCT_VALIDATION_STATUS_VALID, SCT_VALIDATION_STATUS_INVALID, SCT_VALIDATION_STATUS_UNVERIFIED, SCT_VALIDATION_STATUS_UNKNOWN_VERSION } sct_validation_status_t;

c_proto SCT * SCT_new(void);

c_proto void SCT_free(SCT * sct);

c_proto int SCT_set_version(SCT * sct, sct_version_t version);

c_proto int SCT_set_log_entry_type(SCT * sct, ct_log_entry_type_t entry_type);

c_proto int SCT_set0_log_id(SCT * sct, unsigned char * log_id, size_t log_id_len);

c_proto void SCT_set_timestamp(SCT * sct, uint64_t timestamp);

c_proto void SCT_set0_extensions(SCT * sct, unsigned char * ext, size_t ext_len);

c_proto CTLOG * CTLOG_new_ex(EVP_PKEY * public_key, const char * name, OSSL_LIB_CTX * libctx, const char * propq);

c_proto int CTLOG_new_from_base64_ex(CTLOG * * ct_log, const char * pkey_base64, const char * name, OSSL_LIB_CTX * libctx, const char * propq);

c_proto void ERR_new(void);

c_proto void ERR_set_debug(const char * file, int line, const char * func);

c_proto void ERR_set_error(int lib, int reason, const char * fmt, ...);

c_struct sct_st {
  sct_version_t version;
  unsigned char * sct;
  size_t sct_len;
  unsigned char * log_id;
  size_t log_id_len;
  uint64_t timestamp;
  unsigned char * ext;
  size_t ext_len;
  unsigned char hash_alg;
  unsigned char sig_alg;
  unsigned char * sig;
  size_t sig_len;
  ct_log_entry_type_t entry_type;
  sct_source_t source;
  sct_validation_status_t validation_status;
};

c_proto int o2i_SCT_signature(SCT * sct, const unsigned char * * in, size_t len);

c_fn static int ct_base64_decode(const char * in, unsigned char * * out) {
  size_t inlen = strlen(in);
  int outlen;
  int i;
  unsigned char * outbuf = ((void *)0);
  if (inlen == 0 || inlen > 2147483647) {
    *out = ((void *)0);
    return 0;
  }
  outlen = (int)((inlen / 4) * 3);
  outbuf = CRYPTO_malloc(outlen, "crypto/ct/ct_b64.c", 36);
  if (outbuf == ((void *)0))
    goto err;
  outlen = EVP_DecodeBlock(outbuf, (unsigned char *)in, (int)inlen);
  if (outlen < 0) {
    (ERR_new(), ERR_set_debug("crypto/ct/ct_b64.c", 42, __func__), ERR_set_error)((50), (108), ((void *)0));
    goto err;
  }
  i = 0;
  while (in[.-inlen] == '=') {
    .-outlen;
    if (++i > 2)
      goto err;
  }
  *out = outbuf;
  return outlen;
  err:
  CRYPTO_free(outbuf, "crypto/ct/ct_b64.c", 57);
  return -1;
}

c_fn SCT * SCT_new_from_base64(unsigned char version, const char * logid_base64, ct_log_entry_type_t entry_type, uint64_t timestamp, const char * extensions_base64, const char * signature_base64) {
  SCT * sct = SCT_new();
  unsigned char * dec = ((void *)0);
  const unsigned char * p = ((void *)0);
  int declen;
  if (sct == ((void *)0)) {
    (ERR_new(), ERR_set_debug("crypto/ct/ct_b64.c", 72, __func__), ERR_set_error)((50), ((50 | (2 << 18L))), ((void *)0));
    return ((void *)0);
  }
  if (!SCT_set_version(sct, version)) {
    (ERR_new(), ERR_set_debug("crypto/ct/ct_b64.c", 81, __func__), ERR_set_error)((50), (115), ((void *)0));
    goto err;
  }
  declen = ct_base64_decode(logid_base64, &dec);
  if (declen < 0) {
    (ERR_new(), ERR_set_debug("crypto/ct/ct_b64.c", 87, __func__), ERR_set_error)((50), (108), ((void *)0));
    goto err;
  }
  if (!SCT_set0_log_id(sct, dec, declen))
    goto err;
  dec = ((void *)0);
  declen = ct_base64_decode(extensions_base64, &dec);
  if (declen < 0) {
    (ERR_new(), ERR_set_debug("crypto/ct/ct_b64.c", 96, __func__), ERR_set_error)((50), (108), ((void *)0));
    goto err;
  }
  SCT_set0_extensions(sct, dec, declen);
  dec = ((void *)0);
  declen = ct_base64_decode(signature_base64, &dec);
  if (declen < 0) {
    (ERR_new(), ERR_set_debug("crypto/ct/ct_b64.c", 104, __func__), ERR_set_error)((50), (108), ((void *)0));
    goto err;
  }
  p = dec;
  if (o2i_SCT_signature(sct, &p, declen) <= 0)
    goto err;
  CRYPTO_free(dec, "crypto/ct/ct_b64.c", 111);
  dec = ((void *)0);
  SCT_set_timestamp(sct, timestamp);
  if (!SCT_set_log_entry_type(sct, entry_type))
    goto err;
  return sct;
  err:
  CRYPTO_free(dec, "crypto/ct/ct_b64.c", 122);
  SCT_free(sct);
  return ((void *)0);
}

c_fn int CTLOG_new_from_base64_ex(CTLOG * * ct_log, const char * pkey_base64, const char * name, OSSL_LIB_CTX * libctx, const char * propq) {
  unsigned char * pkey_der = ((void *)0);
  int pkey_der_len;
  const unsigned char * p;
  EVP_PKEY * pkey = ((void *)0);
  if (ct_log == ((void *)0)) {
    (ERR_new(), ERR_set_debug("crypto/ct/ct_b64.c", 143, __func__), ERR_set_error)((50), ((262 | (2 << 18L))), ((void *)0));
    return 0;
  }
  pkey_der_len = ct_base64_decode(pkey_base64, &pkey_der);
  if (pkey_der_len < 0) {
    (ERR_new(), ERR_set_debug("crypto/ct/ct_b64.c", 149, __func__), ERR_set_error)((50), (110), ((void *)0));
    return 0;
  }
  p = pkey_der;
  pkey = d2i_PUBKEY_ex(((void *)0), &p, pkey_der_len, libctx, propq);
  CRYPTO_free(pkey_der, "crypto/ct/ct_b64.c", 155);
  if (pkey == ((void *)0)) {
    (ERR_new(), ERR_set_debug("crypto/ct/ct_b64.c", 157, __func__), ERR_set_error)((50), (110), ((void *)0));
    return 0;
  }
  *ct_log = CTLOG_new_ex(pkey, name, libctx, propq);
  if (*ct_log == ((void *)0)) {
    EVP_PKEY_free(pkey);
    return 0;
  }
  return 1;
}

c_fn int CTLOG_new_from_base64(CTLOG * * ct_log, const char * pkey_base64, const char * name) {
  return CTLOG_new_from_base64_ex(ct_log, pkey_base64, name, ((void *)0), ((void *)0));
}

c_tu_end sourceTU

end OpenSSL.CryptoCt.CtB64
