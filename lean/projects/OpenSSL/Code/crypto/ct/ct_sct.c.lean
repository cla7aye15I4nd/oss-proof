import C99.DSL

set_option maxRecDepth 2000000
set_option maxHeartbeats 0

namespace OpenSSL.CryptoCt.CtSct

open C99

c_tu_begin sourceTU "crypto/ct/ct_sct.c"


c_typedef unsigned char __uint8_t;

c_typedef unsigned long __uint64_t;

c_typedef __uint8_t uint8_t;

c_typedef __uint64_t uint64_t;

c_typedef unsigned long size_t;

c_fwd struct stack_st;

c_typedef struct stack_st OPENSSL_STACK;

c_typedef void (*OPENSSL_sk_freefunc)(void *);

c_proto int OPENSSL_sk_num(const OPENSSL_STACK * arg0);

c_proto void * OPENSSL_sk_value(const OPENSSL_STACK * arg0, int arg1);

c_proto void OPENSSL_sk_pop_free(OPENSSL_STACK * st, OPENSSL_sk_freefunc func);

c_fwd struct evp_pkey_st;

c_typedef struct evp_pkey_st EVP_PKEY;

c_fwd struct x509_st;

c_typedef struct x509_st X509;

c_fwd struct X509_pubkey_st;

c_typedef struct X509_pubkey_st X509_PUBKEY;

c_fwd struct sct_st;

c_typedef struct sct_st SCT;

c_fwd struct sct_ctx_st;

c_typedef struct sct_ctx_st SCT_CTX;

c_fwd struct ctlog_st;

c_typedef struct ctlog_st CTLOG;

c_fwd struct ctlog_store_st;

c_typedef struct ctlog_store_st CTLOG_STORE;

c_fwd struct ct_policy_eval_ctx_st;

c_typedef struct ct_policy_eval_ctx_st CT_POLICY_EVAL_CTX;

c_fwd struct ossl_lib_ctx_st;

c_typedef struct ossl_lib_ctx_st OSSL_LIB_CTX;

c_pp "void * CRYPTO_zalloc(size_t, const char *, int) __attribute__((malloc));"
c_proto void * CRYPTO_zalloc(size_t num, const char * file, int line);

c_proto void * CRYPTO_memdup(const void * str, size_t siz, const char * file, int line);

c_proto void CRYPTO_free(void * ptr, const char * file, int line);

c_proto extern void X509_PUBKEY_free(X509_PUBKEY * a);

c_proto int X509_PUBKEY_set(X509_PUBKEY * * x, EVP_PKEY * pkey);

c_proto EVP_PKEY * X509_get0_pubkey(const X509 * x);

c_fwd struct stack_st_SCT;

c_typedef void (*sk_SCT_freefunc)(SCT *);

c_pp "__attribute__((unused))"
c_fn static inline const OPENSSL_STACK * ossl_check_const_SCT_sk_type(const struct stack_st_SCT * sk) {
  return (const OPENSSL_STACK *)sk;
}

c_pp "__attribute__((unused))"
c_fn static inline OPENSSL_STACK * ossl_check_SCT_sk_type(struct stack_st_SCT * sk) {
  return (OPENSSL_STACK *)sk;
}

c_pp "__attribute__((unused))"
c_fn static inline OPENSSL_sk_freefunc ossl_check_SCT_freefunc_type(sk_SCT_freefunc fr) {
  return (OPENSSL_sk_freefunc)fr;
}

c_typedef enum { CT_LOG_ENTRY_TYPE_NOT_SET = -1, CT_LOG_ENTRY_TYPE_X509 = 0, CT_LOG_ENTRY_TYPE_PRECERT = 1 } ct_log_entry_type_t;

c_typedef enum { SCT_VERSION_NOT_SET = -1, SCT_VERSION_V1 = 0 } sct_version_t;

c_typedef enum { SCT_SOURCE_UNKNOWN, SCT_SOURCE_TLS_EXTENSION, SCT_SOURCE_X509V3_EXTENSION, SCT_SOURCE_OCSP_STAPLED_RESPONSE } sct_source_t;

c_typedef enum { SCT_VALIDATION_STATUS_NOT_SET, SCT_VALIDATION_STATUS_UNKNOWN_LOG, SCT_VALIDATION_STATUS_VALID, SCT_VALIDATION_STATUS_INVALID, SCT_VALIDATION_STATUS_UNVERIFIED, SCT_VALIDATION_STATUS_UNKNOWN_VERSION } sct_validation_status_t;

c_proto void SCT_free(SCT * sct);

c_proto ct_log_entry_type_t SCT_get_log_entry_type(const SCT * sct);

c_proto int SCT_set_log_entry_type(SCT * sct, ct_log_entry_type_t entry_type);

c_proto int SCT_get_signature_nid(const SCT * sct);

c_proto int SCT_validate(SCT * sct, const CT_POLICY_EVAL_CTX * ctx);

c_proto EVP_PKEY * CTLOG_get0_public_key(const CTLOG * log);

c_proto const CTLOG * CTLOG_STORE_get0_log_by_id(const CTLOG_STORE * store, const uint8_t * log_id, size_t log_id_len);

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

c_struct ct_policy_eval_ctx_st {
  X509 * cert;
  X509 * issuer;
  CTLOG_STORE * log_store;
  uint64_t epoch_time_in_ms;
  OSSL_LIB_CTX * libctx;
  char * propq;
};

c_proto SCT_CTX * SCT_CTX_new(OSSL_LIB_CTX * ctx, const char * propq);

c_proto void SCT_CTX_free(SCT_CTX * sctx);

c_proto int SCT_CTX_set1_cert(SCT_CTX * sctx, X509 * cert, X509 * presigner);

c_proto int SCT_CTX_set1_issuer_pubkey(SCT_CTX * sctx, const X509_PUBKEY * pubkey);

c_proto int SCT_CTX_set1_pubkey(SCT_CTX * sctx, X509_PUBKEY * pubkey);

c_proto void SCT_CTX_set_time(SCT_CTX * sctx, uint64_t time_in_ms);

c_proto int SCT_CTX_verify(const SCT_CTX * sctx, const SCT * sct);

c_proto int SCT_signature_is_complete(const SCT * sct);

c_fn SCT * SCT_new(void) {
  SCT * sct = CRYPTO_zalloc((sizeof((*sct))), "crypto/ct/ct_sct.c", 24);
  if (sct == ((void *)0))
    return ((void *)0);
  sct->entry_type = CT_LOG_ENTRY_TYPE_NOT_SET;
  sct->version = SCT_VERSION_NOT_SET;
  return sct;
}

c_fn void SCT_free(SCT * sct) {
  if (sct == ((void *)0))
    return;
  CRYPTO_free(sct->log_id, "crypto/ct/ct_sct.c", 39);
  CRYPTO_free(sct->ext, "crypto/ct/ct_sct.c", 40);
  CRYPTO_free(sct->sig, "crypto/ct/ct_sct.c", 41);
  CRYPTO_free(sct->sct, "crypto/ct/ct_sct.c", 42);
  CRYPTO_free(sct, "crypto/ct/ct_sct.c", 43);
}

c_fn void SCT_LIST_free(struct stack_st_SCT * a) {
  OPENSSL_sk_pop_free(ossl_check_SCT_sk_type(a), ossl_check_SCT_freefunc_type(SCT_free));
}

c_fn int SCT_set_version(SCT * sct, sct_version_t version) {
  if (version != SCT_VERSION_V1) {
    (ERR_new(), ERR_set_debug("crypto/ct/ct_sct.c", 54, __func__), ERR_set_error)((50), (103), ((void *)0));
    return 0;
  }
  sct->version = version;
  sct->validation_status = SCT_VALIDATION_STATUS_NOT_SET;
  return 1;
}

c_fn int SCT_set_log_entry_type(SCT * sct, ct_log_entry_type_t entry_type) {
  sct->validation_status = SCT_VALIDATION_STATUS_NOT_SET;
  switch (entry_type) {
  case CT_LOG_ENTRY_TYPE_X509:
  case CT_LOG_ENTRY_TYPE_PRECERT:
    sct->entry_type = entry_type;
  return 1;
  case CT_LOG_ENTRY_TYPE_NOT_SET:
    break;
  }
  (ERR_new(), ERR_set_debug("crypto/ct/ct_sct.c", 74, __func__), ERR_set_error)((50), (102), ((void *)0));
  return 0;
}

c_fn int SCT_set0_log_id(SCT * sct, unsigned char * log_id, size_t log_id_len) {
  if (sct->version == SCT_VERSION_V1 && log_id_len != 32) {
    (ERR_new(), ERR_set_debug("crypto/ct/ct_sct.c", 81, __func__), ERR_set_error)((50), (100), ((void *)0));
    return 0;
  }
  if (sct->log_id != log_id)
    CRYPTO_free(sct->log_id, "crypto/ct/ct_sct.c", 86);
  sct->log_id = log_id;
  sct->log_id_len = log_id_len;
  sct->validation_status = SCT_VALIDATION_STATUS_NOT_SET;
  return 1;
}

c_fn int SCT_set1_log_id(SCT * sct, const unsigned char * log_id, size_t log_id_len) {
  unsigned char * copy = ((void *)0);
  if (sct->version == SCT_VERSION_V1 && log_id_len != 32) {
    (ERR_new(), ERR_set_debug("crypto/ct/ct_sct.c", 98, __func__), ERR_set_error)((50), (100), ((void *)0));
    return 0;
  }
  if (log_id != ((void *)0) && log_id_len > 0) {
    copy = CRYPTO_memdup((log_id), log_id_len, "crypto/ct/ct_sct.c", 103);
    if (copy == ((void *)0))
      return 0;
  }
  CRYPTO_free(sct->log_id, "crypto/ct/ct_sct.c", 107);
  sct->log_id = copy;
  sct->log_id_len = copy != ((void *)0) ? log_id_len : 0;
  sct->validation_status = SCT_VALIDATION_STATUS_NOT_SET;
  return 1;
}

c_fn void SCT_set_timestamp(SCT * sct, uint64_t timestamp) {
  sct->timestamp = timestamp;
  sct->validation_status = SCT_VALIDATION_STATUS_NOT_SET;
}

c_fn int SCT_set_signature_nid(SCT * sct, int nid) {
  switch (nid) {
  case 668:
    sct->hash_alg = 4;
  sct->sig_alg = 1;
  sct->validation_status = SCT_VALIDATION_STATUS_NOT_SET;
  return 1;
  case 794:
    sct->hash_alg = 4;
  sct->sig_alg = 3;
  sct->validation_status = SCT_VALIDATION_STATUS_NOT_SET;
  return 1;
  default:
    (ERR_new(), ERR_set_debug("crypto/ct/ct_sct.c", 134, __func__), ERR_set_error)((50), (101), ((void *)0));
  return 0;
  }
}

c_fn void SCT_set0_extensions(SCT * sct, unsigned char * ext, size_t ext_len) {
  if (sct->ext != ext)
    CRYPTO_free(sct->ext, "crypto/ct/ct_sct.c", 142);
  sct->ext = ext;
  sct->ext_len = ext_len;
  sct->validation_status = SCT_VALIDATION_STATUS_NOT_SET;
}

c_fn int SCT_set1_extensions(SCT * sct, const unsigned char * ext, size_t ext_len) {
  unsigned char * copy = ((void *)0);
  if (ext != ((void *)0) && ext_len > 0) {
    copy = CRYPTO_memdup((ext), ext_len, "crypto/ct/ct_sct.c", 153);
    if (copy == ((void *)0))
      return 0;
  }
  CRYPTO_free(sct->ext, "crypto/ct/ct_sct.c", 157);
  sct->ext = copy;
  sct->ext_len = copy != ((void *)0) ? ext_len : 0;
  sct->validation_status = SCT_VALIDATION_STATUS_NOT_SET;
  return 1;
}

c_fn void SCT_set0_signature(SCT * sct, unsigned char * sig, size_t sig_len) {
  if (sct->sig != sig)
    CRYPTO_free(sct->sig, "crypto/ct/ct_sct.c", 167);
  sct->sig = sig;
  sct->sig_len = sig_len;
  sct->validation_status = SCT_VALIDATION_STATUS_NOT_SET;
}

c_fn int SCT_set1_signature(SCT * sct, const unsigned char * sig, size_t sig_len) {
  unsigned char * copy = ((void *)0);
  if (sig != ((void *)0) && sig_len > 0) {
    copy = CRYPTO_memdup((sig), sig_len, "crypto/ct/ct_sct.c", 178);
    if (copy == ((void *)0))
      return 0;
  }
  CRYPTO_free(sct->sig, "crypto/ct/ct_sct.c", 182);
  sct->sig = copy;
  sct->sig_len = copy != ((void *)0) ? sig_len : 0;
  sct->validation_status = SCT_VALIDATION_STATUS_NOT_SET;
  return 1;
}

c_fn sct_version_t SCT_get_version(const SCT * sct) {
  return sct->version;
}

c_fn ct_log_entry_type_t SCT_get_log_entry_type(const SCT * sct) {
  return sct->entry_type;
}

c_fn size_t SCT_get0_log_id(const SCT * sct, unsigned char * * log_id) {
  *log_id = sct->log_id;
  return sct->log_id_len;
}

c_fn uint64_t SCT_get_timestamp(const SCT * sct) {
  return sct->timestamp;
}

c_fn int SCT_get_signature_nid(const SCT * sct) {
  if (sct->version == SCT_VERSION_V1) {
    if (sct->hash_alg == 4) {
      switch (sct->sig_alg) {
      case 3:
        return 794;
      case 1:
        return 668;
      default:
        return 0;
      }
    }
  }
  return 0;
}

c_fn size_t SCT_get0_extensions(const SCT * sct, unsigned char * * ext) {
  *ext = sct->ext;
  return sct->ext_len;
}

c_fn size_t SCT_get0_signature(const SCT * sct, unsigned char * * sig) {
  *sig = sct->sig;
  return sct->sig_len;
}

c_fn int SCT_is_complete(const SCT * sct) {
  switch (sct->version) {
  case SCT_VERSION_NOT_SET:
    return 0;
  case SCT_VERSION_V1:
    return sct->log_id != ((void *)0) && SCT_signature_is_complete(sct);
  default:
    return sct->sct != ((void *)0);
  }
}

c_fn int SCT_signature_is_complete(const SCT * sct) {
  return SCT_get_signature_nid(sct) != 0 && sct->sig != ((void *)0) && sct->sig_len > 0;
}

c_fn sct_source_t SCT_get_source(const SCT * sct) {
  return sct->source;
}

c_fn int SCT_set_source(SCT * sct, sct_source_t source) {
  sct->source = source;
  sct->validation_status = SCT_VALIDATION_STATUS_NOT_SET;
  switch (source) {
  case SCT_SOURCE_TLS_EXTENSION:
  case SCT_SOURCE_OCSP_STAPLED_RESPONSE:
    return SCT_set_log_entry_type(sct, CT_LOG_ENTRY_TYPE_X509);
  case SCT_SOURCE_X509V3_EXTENSION:
    return SCT_set_log_entry_type(sct, CT_LOG_ENTRY_TYPE_PRECERT);
  case SCT_SOURCE_UNKNOWN:
    break;
  }
  return 1;
}

c_fn sct_validation_status_t SCT_get_validation_status(const SCT * sct) {
  return sct->validation_status;
}

c_fn int SCT_validate(SCT * sct, const CT_POLICY_EVAL_CTX * ctx) {
  int is_sct_valid = -1;
  SCT_CTX * sctx = ((void *)0);
  X509_PUBKEY * pub = ((void *)0);
  X509_PUBKEY * log_pkey = ((void *)0);
  const CTLOG * log;
  if (sct->version != SCT_VERSION_V1) {
    sct->validation_status = SCT_VALIDATION_STATUS_UNKNOWN_VERSION;
    return 0;
  }
  log = CTLOG_STORE_get0_log_by_id(ctx->log_store, sct->log_id, sct->log_id_len);
  if (log == ((void *)0)) {
    sct->validation_status = SCT_VALIDATION_STATUS_UNKNOWN_LOG;
    return 0;
  }
  sctx = SCT_CTX_new(ctx->libctx, ctx->propq);
  if (sctx == ((void *)0))
    goto err;
  if (X509_PUBKEY_set(&log_pkey, CTLOG_get0_public_key(log)) != 1)
    goto err;
  if (SCT_CTX_set1_pubkey(sctx, log_pkey) != 1)
    goto err;
  if (SCT_get_log_entry_type(sct) == CT_LOG_ENTRY_TYPE_PRECERT) {
    EVP_PKEY * issuer_pkey;
    if (ctx->issuer == ((void *)0)) {
      sct->validation_status = SCT_VALIDATION_STATUS_UNVERIFIED;
      goto end;
    }
    issuer_pkey = X509_get0_pubkey(ctx->issuer);
    if (X509_PUBKEY_set(&pub, issuer_pkey) != 1)
      goto err;
    if (SCT_CTX_set1_issuer_pubkey(sctx, pub) != 1)
      goto err;
  }
  SCT_CTX_set_time(sctx, ctx->epoch_time_in_ms);
  if (SCT_CTX_set1_cert(sctx, ctx->cert, ((void *)0)) != 1)
    sct->validation_status = SCT_VALIDATION_STATUS_UNVERIFIED;
  else
    sct->validation_status = SCT_CTX_verify(sctx, sct) == 1 ? SCT_VALIDATION_STATUS_VALID : SCT_VALIDATION_STATUS_INVALID;
  end:
  is_sct_valid = sct->validation_status == SCT_VALIDATION_STATUS_VALID;
  err:
  X509_PUBKEY_free(pub);
  X509_PUBKEY_free(log_pkey);
  SCT_CTX_free(sctx);
  return is_sct_valid;
}

c_fn int SCT_LIST_validate(const struct stack_st_SCT * scts, CT_POLICY_EVAL_CTX * ctx) {
  int are_scts_valid = 1;
  int sct_count = scts != ((void *)0) ? OPENSSL_sk_num(ossl_check_const_SCT_sk_type(scts)) : 0;
  int i;
  for (i = 0; i < sct_count; ++i) {
    int is_sct_valid = -1;
    SCT * sct = ((SCT *)OPENSSL_sk_value(ossl_check_const_SCT_sk_type(scts), (i)));
    if (sct == ((void *)0))
      continue;
    is_sct_valid = SCT_validate(sct, ctx);
    if (is_sct_valid < 0)
      return is_sct_valid;
    are_scts_valid &= is_sct_valid;
  }
  return are_scts_valid;
}

c_tu_end sourceTU

end OpenSSL.CryptoCt.CtSct
