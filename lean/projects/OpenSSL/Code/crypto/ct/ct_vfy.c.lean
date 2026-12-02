import C99.DSL

set_option maxRecDepth 2000000
set_option maxHeartbeats 0

namespace OpenSSL.CryptoCt.CtVfy

open C99

c_tu_begin sourceTU "crypto/ct/ct_vfy.c"


c_typedef unsigned long size_t;

c_pp "extern int memcmp(const void *, const void *, size_t) __attribute__((nothrow, pure, nonnull(1, 2)));"
c_proto extern int memcmp(const void * __s1, const void * __s2, size_t __n);

c_typedef unsigned long __uint64_t;

c_typedef __uint64_t uint64_t;

c_fwd struct evp_md_ctx_st;

c_typedef struct evp_md_ctx_st EVP_MD_CTX;

c_fwd struct evp_pkey_st;

c_typedef struct evp_pkey_st EVP_PKEY;

c_fwd struct evp_pkey_ctx_st;

c_typedef struct evp_pkey_ctx_st EVP_PKEY_CTX;

c_fwd struct sct_st;

c_typedef struct sct_st SCT;

c_fwd struct sct_ctx_st;

c_typedef struct sct_ctx_st SCT_CTX;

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

c_proto EVP_MD_CTX * EVP_MD_CTX_new(void);

c_proto void EVP_MD_CTX_free(EVP_MD_CTX * ctx);

c_proto int EVP_DigestUpdate(EVP_MD_CTX * ctx, const void * d, size_t cnt);

c_proto int EVP_DigestVerifyInit_ex(EVP_MD_CTX * ctx, EVP_PKEY_CTX * * pctx, const char * mdname, OSSL_LIB_CTX * libctx, const char * props, EVP_PKEY * pkey, const OSSL_PARAM * params);

c_proto int EVP_DigestVerifyFinal(EVP_MD_CTX * ctx, const unsigned char * sig, size_t siglen);

c_typedef enum { CT_LOG_ENTRY_TYPE_NOT_SET = -1, CT_LOG_ENTRY_TYPE_X509 = 0, CT_LOG_ENTRY_TYPE_PRECERT = 1 } ct_log_entry_type_t;

c_typedef enum { SCT_VERSION_NOT_SET = -1, SCT_VERSION_V1 = 0 } sct_version_t;

c_typedef enum { SCT_SOURCE_UNKNOWN, SCT_SOURCE_TLS_EXTENSION, SCT_SOURCE_X509V3_EXTENSION, SCT_SOURCE_OCSP_STAPLED_RESPONSE } sct_source_t;

c_typedef enum { SCT_VALIDATION_STATUS_NOT_SET, SCT_VALIDATION_STATUS_UNKNOWN_LOG, SCT_VALIDATION_STATUS_VALID, SCT_VALIDATION_STATUS_INVALID, SCT_VALIDATION_STATUS_UNVERIFIED, SCT_VALIDATION_STATUS_UNKNOWN_VERSION } sct_validation_status_t;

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

c_struct sct_ctx_st {
  EVP_PKEY * pkey;
  unsigned char * pkeyhash;
  size_t pkeyhashlen;
  unsigned char * ihash;
  size_t ihashlen;
  unsigned char * certder;
  size_t certderlen;
  unsigned char * preder;
  size_t prederlen;
  uint64_t epoch_time_in_ms;
  OSSL_LIB_CTX * libctx;
  char * propq;
};

c_proto int SCT_is_complete(const SCT * sct);

c_enum sct_signature_type_t { SIGNATURE_TYPE_NOT_SET = -1, SIGNATURE_TYPE_CERT_TIMESTAMP, SIGNATURE_TYPE_TREE_HASH };

c_typedef enum sct_signature_type_t SCT_SIGNATURE_TYPE;

c_fn static int sct_ctx_update(EVP_MD_CTX * ctx, const SCT_CTX * sctx, const SCT * sct) {
  unsigned char tmpbuf[12];
  unsigned char * p;
  unsigned char * der;
  size_t derlen;
  if (sct->entry_type == CT_LOG_ENTRY_TYPE_NOT_SET)
    return 0;
  if (sct->entry_type == CT_LOG_ENTRY_TYPE_PRECERT && sctx->ihash == ((void *)0))
    return 0;
  p = tmpbuf;
  *p++ = sct->version;
  *p++ = SIGNATURE_TYPE_CERT_TIMESTAMP;
  (*((p)++) = (unsigned char)(((sct->timestamp) >> 56) & 255), *((p)++) = (unsigned char)(((sct->timestamp) >> 48) & 255), *((p)++) = (unsigned char)(((sct->timestamp) >> 40) & 255), *((p)++) = (unsigned char)(((sct->timestamp) >> 32) & 255), *((p)++) = (unsigned char)(((sct->timestamp) >> 24) & 255), *((p)++) = (unsigned char)(((sct->timestamp) >> 16) & 255), *((p)++) = (unsigned char)(((sct->timestamp) >> 8) & 255), *((p)++) = (unsigned char)(((sct->timestamp)) & 255));
  (((p)[0] = (unsigned char)(((sct->entry_type) >> 8) & 255), (p)[1] = (unsigned char)(((sct->entry_type)) & 255)), (p) += 2);
  if (!EVP_DigestUpdate(ctx, tmpbuf, p - tmpbuf))
    return 0;
  if (sct->entry_type == CT_LOG_ENTRY_TYPE_X509) {
    der = sctx->certder;
    derlen = sctx->certderlen;
  } else {
    if (!EVP_DigestUpdate(ctx, sctx->ihash, sctx->ihashlen))
      return 0;
    der = sctx->preder;
    derlen = sctx->prederlen;
  }
  if (der == ((void *)0))
    return 0;
  p = tmpbuf;
  (((p)[0] = (unsigned char)(((derlen) >> 16) & 255), (p)[1] = (unsigned char)(((derlen) >> 8) & 255), (p)[2] = (unsigned char)(((derlen)) & 255)), (p) += 3);
  if (!EVP_DigestUpdate(ctx, tmpbuf, 3))
    return 0;
  if (!EVP_DigestUpdate(ctx, der, derlen))
    return 0;
  p = tmpbuf;
  (((p)[0] = (unsigned char)(((sct->ext_len) >> 8) & 255), (p)[1] = (unsigned char)(((sct->ext_len)) & 255)), (p) += 2);
  if (!EVP_DigestUpdate(ctx, tmpbuf, 2))
    return 0;
  if (sct->ext_len && !EVP_DigestUpdate(ctx, sct->ext, sct->ext_len))
    return 0;
  return 1;
}

c_fn int SCT_CTX_verify(const SCT_CTX * sctx, const SCT * sct) {
  EVP_MD_CTX * ctx = ((void *)0);
  int ret = 0;
  if (!SCT_is_complete(sct) || sctx->pkey == ((void *)0) || sct->entry_type == CT_LOG_ENTRY_TYPE_NOT_SET || (sct->entry_type == CT_LOG_ENTRY_TYPE_PRECERT && sctx->ihash == ((void *)0))) {
    (ERR_new(), ERR_set_debug("crypto/ct/ct_vfy.c", 102, __func__), ERR_set_error)((50), (106), ((void *)0));
    return 0;
  }
  if (sct->version != SCT_VERSION_V1) {
    (ERR_new(), ERR_set_debug("crypto/ct/ct_vfy.c", 106, __func__), ERR_set_error)((50), (115), ((void *)0));
    return 0;
  }
  if (sct->log_id_len != sctx->pkeyhashlen || memcmp(sct->log_id, sctx->pkeyhash, sctx->pkeyhashlen) != 0) {
    (ERR_new(), ERR_set_debug("crypto/ct/ct_vfy.c", 110, __func__), ERR_set_error)((50), (114), ((void *)0));
    return 0;
  }
  if (sct->timestamp > sctx->epoch_time_in_ms) {
    (ERR_new(), ERR_set_debug("crypto/ct/ct_vfy.c", 114, __func__), ERR_set_error)((50), (116), ((void *)0));
    return 0;
  }
  ctx = EVP_MD_CTX_new();
  if (ctx == ((void *)0))
    goto end;
  if (!EVP_DigestVerifyInit_ex(ctx, ((void *)0), "SHA2-256", sctx->libctx, sctx->propq, sctx->pkey, ((void *)0)))
    goto end;
  if (!sct_ctx_update(ctx, sctx, sct))
    goto end;
  ret = EVP_DigestVerifyFinal(ctx, sct->sig, sct->sig_len);
  if (ret == 0)
    (ERR_new(), ERR_set_debug("crypto/ct/ct_vfy.c", 133, __func__), ERR_set_error)((50), (107), ((void *)0));
  end:
  EVP_MD_CTX_free(ctx);
  return ret;
}

c_tu_end sourceTU

end OpenSSL.CryptoCt.CtVfy
