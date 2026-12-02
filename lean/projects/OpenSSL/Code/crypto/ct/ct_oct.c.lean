import C99.DSL

set_option maxRecDepth 2000000
set_option maxHeartbeats 0

namespace OpenSSL.CryptoCt.CtOct

open C99

c_tu_begin sourceTU "crypto/ct/ct_oct.c"


c_typedef unsigned long size_t;

c_pp "extern void * memcpy(void *restrict, const void *restrict, size_t) __attribute__((nothrow, nonnull(1, 2)));"
c_proto extern void * memcpy(void * __dest, const void * __src, size_t __n);

c_typedef unsigned long __uint64_t;

c_typedef __uint64_t uint64_t;

c_fwd struct stack_st;

c_typedef struct stack_st OPENSSL_STACK;

c_typedef void (*OPENSSL_sk_freefunc)(void *);

c_typedef void (*OPENSSL_sk_freefunc_thunk)(OPENSSL_sk_freefunc, void *);

c_typedef void * (*OPENSSL_sk_copyfunc)(const void *);

c_typedef void * (*OPENSSL_sk_copyfunc_thunk)(OPENSSL_sk_copyfunc, const void *);

c_proto int OPENSSL_sk_num(const OPENSSL_STACK * arg0);

c_proto void * OPENSSL_sk_value(const OPENSSL_STACK * arg0, int arg1);

c_proto OPENSSL_STACK * OPENSSL_sk_new_null(void);

c_proto OPENSSL_STACK * OPENSSL_sk_set_thunks(OPENSSL_STACK * st, OPENSSL_sk_freefunc_thunk f_thunk);

c_typedef int (*c2lean_fp_1)(const void *, const void *);

c_proto OPENSSL_STACK * OPENSSL_sk_set_cmp_thunks(OPENSSL_STACK * st, int (*c_thunk)(c2lean_fp_1, const void *, const void *));

c_proto OPENSSL_STACK * OPENSSL_sk_set_copy_thunks(OPENSSL_STACK * st, OPENSSL_sk_copyfunc_thunk cp_thunk);

c_proto int OPENSSL_sk_push(OPENSSL_STACK * st, const void * data);

c_proto void * OPENSSL_sk_pop(OPENSSL_STACK * st);

c_fwd struct asn1_string_st;

c_typedef struct asn1_string_st ASN1_OCTET_STRING;

c_typedef struct asn1_string_st ASN1_STRING;

c_fwd struct sct_st;

c_typedef struct sct_st SCT;

c_pp "void * CRYPTO_malloc(size_t, const char *, int) __attribute__((malloc));"
c_proto void * CRYPTO_malloc(size_t num, const char * file, int line);

c_proto void * CRYPTO_memdup(const void * str, size_t siz, const char * file, int line);

c_proto void CRYPTO_free(void * ptr, const char * file, int line);

c_proto void ASN1_STRING_set0(ASN1_STRING * str, void * data, int len);

c_proto size_t ASN1_STRING_get_length(const ASN1_STRING * x);

c_proto const unsigned char * ASN1_STRING_get0_data(const ASN1_STRING * x);

c_proto extern ASN1_OCTET_STRING * ASN1_OCTET_STRING_new(void);

c_proto extern void ASN1_OCTET_STRING_free(ASN1_OCTET_STRING * a);

c_proto extern ASN1_OCTET_STRING * d2i_ASN1_OCTET_STRING(ASN1_OCTET_STRING * * a, const unsigned char * * in, long len);

c_proto extern int i2d_ASN1_OCTET_STRING(const ASN1_OCTET_STRING * a, unsigned char * * out);

c_fwd struct stack_st_SCT;

c_typedef void (*sk_SCT_freefunc)(SCT *);

c_typedef SCT * (*sk_SCT_copyfunc)(const SCT *);

c_fn static inline void sk_SCT_freefunc_thunk(OPENSSL_sk_freefunc freefunc_arg, void * ptr) {
  sk_SCT_freefunc freefunc = (sk_SCT_freefunc)freefunc_arg;
  freefunc((SCT *)ptr);
}

c_fn static inline void * sk_SCT_copyfunc_thunk(OPENSSL_sk_copyfunc copyfunc_arg, const void * ptr) {
  sk_SCT_copyfunc copyfunc = (sk_SCT_copyfunc)copyfunc_arg;
  return (void *)copyfunc((const SCT *)ptr);
}

c_fn static inline int sk_SCT_cmpfunc_thunk(int (*cmp)(const void *, const void *), const void * a, const void * b) {
  int (*realcmp)(const SCT *const *, const SCT *const *) = (int (*)(const SCT *const *, const SCT *const *))(cmp);
  const SCT *const * at = (const SCT *const *)a;
  const SCT *const * bt = (const SCT *const *)b;
  return realcmp(at, bt);
}

c_pp "__attribute__((unused))"
c_fn static inline SCT * ossl_check_SCT_type(SCT * ptr) {
  return ptr;
}

c_pp "__attribute__((unused))"
c_fn static inline const OPENSSL_STACK * ossl_check_const_SCT_sk_type(const struct stack_st_SCT * sk) {
  return (const OPENSSL_STACK *)sk;
}

c_pp "__attribute__((unused))"
c_fn static inline OPENSSL_STACK * ossl_check_SCT_sk_type(struct stack_st_SCT * sk) {
  return (OPENSSL_STACK *)sk;
}

c_typedef enum { CT_LOG_ENTRY_TYPE_NOT_SET = -1, CT_LOG_ENTRY_TYPE_X509 = 0, CT_LOG_ENTRY_TYPE_PRECERT = 1 } ct_log_entry_type_t;

c_typedef enum { SCT_VERSION_NOT_SET = -1, SCT_VERSION_V1 = 0 } sct_version_t;

c_typedef enum { SCT_SOURCE_UNKNOWN, SCT_SOURCE_TLS_EXTENSION, SCT_SOURCE_X509V3_EXTENSION, SCT_SOURCE_OCSP_STAPLED_RESPONSE } sct_source_t;

c_typedef enum { SCT_VALIDATION_STATUS_NOT_SET, SCT_VALIDATION_STATUS_UNKNOWN_LOG, SCT_VALIDATION_STATUS_VALID, SCT_VALIDATION_STATUS_INVALID, SCT_VALIDATION_STATUS_UNVERIFIED, SCT_VALIDATION_STATUS_UNKNOWN_VERSION } sct_validation_status_t;

c_proto SCT * SCT_new(void);

c_proto void SCT_free(SCT * sct);

c_proto void SCT_LIST_free(struct stack_st_SCT * a);

c_proto int SCT_get_signature_nid(const SCT * sct);

c_proto int SCT_set1_signature(SCT * sct, const unsigned char * sig, size_t sig_len);

c_proto int i2o_SCT_LIST(const struct stack_st_SCT * a, unsigned char * * pp);

c_proto struct stack_st_SCT * o2i_SCT_LIST(struct stack_st_SCT * * a, const unsigned char * * pp, size_t len);

c_proto int i2o_SCT(const SCT * sct, unsigned char * * out);

c_proto SCT * o2i_SCT(SCT * * psct, const unsigned char * * in, size_t len);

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

c_proto int SCT_is_complete(const SCT * sct);

c_proto int SCT_signature_is_complete(const SCT * sct);

c_proto int i2o_SCT_signature(const SCT * sct, unsigned char * * out);

c_proto int o2i_SCT_signature(SCT * sct, const unsigned char * * in, size_t len);

c_fn int o2i_SCT_signature(SCT * sct, const unsigned char * * in, size_t len) {
  size_t siglen;
  size_t len_remaining = len;
  const unsigned char * p;
  if (sct->version != SCT_VERSION_V1) {
    (ERR_new(), ERR_set_debug("crypto/ct/ct_oct.c", 31, __func__), ERR_set_error)((50), (103), ((void *)0));
    return -1;
  }
  if (len <= 4) {
    (ERR_new(), ERR_set_debug("crypto/ct/ct_oct.c", 42, __func__), ERR_set_error)((50), (107), ((void *)0));
    return -1;
  }
  p = *in;
  sct->hash_alg = *p++;
  sct->sig_alg = *p++;
  if (SCT_get_signature_nid(sct) == 0) {
    (ERR_new(), ERR_set_debug("crypto/ct/ct_oct.c", 51, __func__), ERR_set_error)((50), (107), ((void *)0));
    return -1;
  }
  ((siglen = (((unsigned int)((p)[0])) << 8) | (((unsigned int)((p)[1])))), (p) += 2);
  len_remaining -= (p - *in);
  if (siglen > len_remaining) {
    (ERR_new(), ERR_set_debug("crypto/ct/ct_oct.c", 58, __func__), ERR_set_error)((50), (107), ((void *)0));
    return -1;
  }
  if (SCT_set1_signature(sct, p, siglen) != 1)
    return -1;
  len_remaining -= siglen;
  *in = p + siglen;
  return (int)(len - len_remaining);
}

c_fn SCT * o2i_SCT(SCT * * psct, const unsigned char * * in, size_t len) {
  SCT * sct = ((void *)0);
  const unsigned char * p;
  if (len == 0 || len > 65535) {
    (ERR_new(), ERR_set_debug("crypto/ct/ct_oct.c", 76, __func__), ERR_set_error)((50), (104), ((void *)0));
    goto err;
  }
  if ((sct = SCT_new()) == ((void *)0))
    goto err;
  p = *in;
  sct->version = *p;
  if (sct->version == SCT_VERSION_V1) {
    int sig_len;
    size_t len2;
    if (len < 43) {
      (ERR_new(), ERR_set_debug("crypto/ct/ct_oct.c", 99, __func__), ERR_set_error)((50), (104), ((void *)0));
      goto err;
    }
    len -= 43;
    p++;
    sct->log_id = CRYPTO_memdup((p), 32, "crypto/ct/ct_oct.c", 104);
    if (sct->log_id == ((void *)0))
      goto err;
    sct->log_id_len = 32;
    p += 32;
    (sct->timestamp = ((uint64_t)(*((p)++))) << 56, sct->timestamp |= ((uint64_t)(*((p)++))) << 48, sct->timestamp |= ((uint64_t)(*((p)++))) << 40, sct->timestamp |= ((uint64_t)(*((p)++))) << 32, sct->timestamp |= ((uint64_t)(*((p)++))) << 24, sct->timestamp |= ((uint64_t)(*((p)++))) << 16, sct->timestamp |= ((uint64_t)(*((p)++))) << 8, sct->timestamp |= ((uint64_t)(*((p)++))));
    ((len2 = (((unsigned int)((p)[0])) << 8) | (((unsigned int)((p)[1])))), (p) += 2);
    if (len < len2) {
      (ERR_new(), ERR_set_debug("crypto/ct/ct_oct.c", 114, __func__), ERR_set_error)((50), (104), ((void *)0));
      goto err;
    }
    if (len2 > 0) {
      sct->ext = CRYPTO_memdup((p), len2, "crypto/ct/ct_oct.c", 118);
      if (sct->ext == ((void *)0))
        goto err;
    }
    sct->ext_len = len2;
    p += len2;
    len -= len2;
    sig_len = o2i_SCT_signature(sct, &p, len);
    if (sig_len <= 0) {
      (ERR_new(), ERR_set_debug("crypto/ct/ct_oct.c", 128, __func__), ERR_set_error)((50), (104), ((void *)0));
      goto err;
    }
    len -= sig_len;
    *in = p + len;
  } else {
    sct->sct = CRYPTO_memdup((p), len, "crypto/ct/ct_oct.c", 135);
    if (sct->sct == ((void *)0))
      goto err;
    sct->sct_len = len;
    *in = p + len;
  }
  if (psct != ((void *)0)) {
    SCT_free(*psct);
    *psct = sct;
  }
  return sct;
  err:
  SCT_free(sct);
  return ((void *)0);
}

c_fn int i2o_SCT_signature(const SCT * sct, unsigned char * * out) {
  size_t len;
  unsigned char * p = ((void *)0);
  unsigned char * pstart = ((void *)0);
  if (!SCT_signature_is_complete(sct)) {
    (ERR_new(), ERR_set_debug("crypto/ct/ct_oct.c", 159, __func__), ERR_set_error)((50), (107), ((void *)0));
    goto err;
  }
  if (sct->version != SCT_VERSION_V1) {
    (ERR_new(), ERR_set_debug("crypto/ct/ct_oct.c", 164, __func__), ERR_set_error)((50), (103), ((void *)0));
    goto err;
  }
  len = 4 + sct->sig_len;
  if (out != ((void *)0)) {
    if (*out != ((void *)0)) {
      p = *out;
      *out += len;
    } else {
      pstart = p = CRYPTO_malloc(len, "crypto/ct/ct_oct.c", 180);
      if (p == ((void *)0))
        goto err;
      *out = p;
    }
    *p++ = sct->hash_alg;
    *p++ = sct->sig_alg;
    (((p)[0] = (unsigned char)(((sct->sig_len) >> 8) & 255), (p)[1] = (unsigned char)(((sct->sig_len)) & 255)), (p) += 2);
    memcpy(p, sct->sig, sct->sig_len);
  }
  return (int)len;
  err:
  CRYPTO_free(pstart, "crypto/ct/ct_oct.c", 194);
  return -1;
}

c_fn int i2o_SCT(const SCT * sct, unsigned char * * out) {
  size_t len;
  unsigned char * p = ((void *)0);
  unsigned char * pstart = ((void *)0);
  if (!SCT_is_complete(sct)) {
    (ERR_new(), ERR_set_debug("crypto/ct/ct_oct.c", 204, __func__), ERR_set_error)((50), (106), ((void *)0));
    goto err;
  }
  if (sct->version == SCT_VERSION_V1)
    len = 43 + sct->ext_len + 4 + sct->sig_len;
  else
    len = sct->sct_len;
  if (len > 2147483647)
    return -1;
  if (out == ((void *)0))
    return (int)len;
  if (*out != ((void *)0)) {
    p = *out;
    *out += len;
  } else {
    pstart = p = CRYPTO_malloc(len, "crypto/ct/ct_oct.c", 227);
    if (p == ((void *)0))
      goto err;
    *out = p;
  }
  if (sct->version == SCT_VERSION_V1) {
    *p++ = sct->version;
    memcpy(p, sct->log_id, 32);
    p += 32;
    (*((p)++) = (unsigned char)(((sct->timestamp) >> 56) & 255), *((p)++) = (unsigned char)(((sct->timestamp) >> 48) & 255), *((p)++) = (unsigned char)(((sct->timestamp) >> 40) & 255), *((p)++) = (unsigned char)(((sct->timestamp) >> 32) & 255), *((p)++) = (unsigned char)(((sct->timestamp) >> 24) & 255), *((p)++) = (unsigned char)(((sct->timestamp) >> 16) & 255), *((p)++) = (unsigned char)(((sct->timestamp) >> 8) & 255), *((p)++) = (unsigned char)(((sct->timestamp)) & 255));
    (((p)[0] = (unsigned char)(((sct->ext_len) >> 8) & 255), (p)[1] = (unsigned char)(((sct->ext_len)) & 255)), (p) += 2);
    if (sct->ext_len > 0) {
      memcpy(p, sct->ext, sct->ext_len);
      p += sct->ext_len;
    }
    if (i2o_SCT_signature(sct, &p) <= 0)
      goto err;
  } else {
    memcpy(p, sct->sct, len);
  }
  return (int)len;
  err:
  CRYPTO_free(pstart, "crypto/ct/ct_oct.c", 251);
  return -1;
}

c_fn struct stack_st_SCT * o2i_SCT_LIST(struct stack_st_SCT * * a, const unsigned char * * pp, size_t len) {
  struct stack_st_SCT * sk = ((void *)0);
  size_t list_len;
  size_t sct_len;
  if (len < 2 || len > 65535) {
    (ERR_new(), ERR_set_debug("crypto/ct/ct_oct.c", 262, __func__), ERR_set_error)((50), (105), ((void *)0));
    return ((void *)0);
  }
  ((list_len = (((unsigned int)((*pp)[0])) << 8) | (((unsigned int)((*pp)[1])))), (*pp) += 2);
  if (list_len != len - 2) {
    (ERR_new(), ERR_set_debug("crypto/ct/ct_oct.c", 268, __func__), ERR_set_error)((50), (105), ((void *)0));
    return ((void *)0);
  }
  if (a == ((void *)0) || *a == ((void *)0)) {
    sk = ((struct stack_st_SCT *)OPENSSL_sk_set_thunks(OPENSSL_sk_set_copy_thunks(OPENSSL_sk_set_cmp_thunks(OPENSSL_sk_new_null(), sk_SCT_cmpfunc_thunk), sk_SCT_copyfunc_thunk), sk_SCT_freefunc_thunk));
    if (sk == ((void *)0))
      return ((void *)0);
  } else {
    SCT * sct;
    sk = *a;
    while ((sct = ((SCT *)OPENSSL_sk_pop(ossl_check_SCT_sk_type(sk)))) != ((void *)0))
      SCT_free(sct);
  }
  while (list_len > 0) {
    SCT * sct;
    if (list_len < 2) {
      (ERR_new(), ERR_set_debug("crypto/ct/ct_oct.c", 289, __func__), ERR_set_error)((50), (105), ((void *)0));
      goto err;
    }
    ((sct_len = (((unsigned int)((*pp)[0])) << 8) | (((unsigned int)((*pp)[1])))), (*pp) += 2);
    list_len -= 2;
    if (sct_len == 0 || sct_len > list_len) {
      (ERR_new(), ERR_set_debug("crypto/ct/ct_oct.c", 296, __func__), ERR_set_error)((50), (105), ((void *)0));
      goto err;
    }
    list_len -= sct_len;
    if ((sct = o2i_SCT(((void *)0), pp, sct_len)) == ((void *)0))
      goto err;
    if (!OPENSSL_sk_push(ossl_check_SCT_sk_type(sk), ossl_check_SCT_type(sct))) {
      SCT_free(sct);
      goto err;
    }
  }
  if (a != ((void *)0) && *a == ((void *)0))
    *a = sk;
  return sk;
  err:
  if (a == ((void *)0) || *a == ((void *)0))
    SCT_LIST_free(sk);
  return ((void *)0);
}

c_fn int i2o_SCT_LIST(const struct stack_st_SCT * a, unsigned char * * pp) {
  int len;
  int sct_len;
  int i;
  int is_pp_new = 0;
  size_t len2;
  unsigned char * p = ((void *)0);
  unsigned char * p2;
  if (pp != ((void *)0)) {
    if (*pp == ((void *)0)) {
      if ((len = i2o_SCT_LIST(a, ((void *)0))) == -1) {
        (ERR_new(), ERR_set_debug("crypto/ct/ct_oct.c", 328, __func__), ERR_set_error)((50), (105), ((void *)0));
        return -1;
      }
      if ((*pp = CRYPTO_malloc(len, "crypto/ct/ct_oct.c", 331)) == ((void *)0))
        return -1;
      is_pp_new = 1;
    }
    p = *pp + 2;
  }
  len2 = 2;
  for (i = 0; i < OPENSSL_sk_num(ossl_check_const_SCT_sk_type(a)); i++) {
    if (pp != ((void *)0)) {
      p2 = p;
      p += 2;
      if ((sct_len = i2o_SCT(((SCT *)OPENSSL_sk_value(ossl_check_const_SCT_sk_type(a), (i))), &p)) == -1)
        goto err;
      (((p2)[0] = (unsigned char)(((sct_len) >> 8) & 255), (p2)[1] = (unsigned char)(((sct_len)) & 255)), (p2) += 2);
    } else {
      if ((sct_len = i2o_SCT(((SCT *)OPENSSL_sk_value(ossl_check_const_SCT_sk_type(a), (i))), ((void *)0))) == -1)
        goto err;
    }
    len2 += (size_t)sct_len + 2;
  }
  if (len2 > 65535)
    goto err;
  if (pp != ((void *)0)) {
    p = *pp;
    (((p)[0] = (unsigned char)(((len2 - 2) >> 8) & 255), (p)[1] = (unsigned char)(((len2 - 2)) & 255)), (p) += 2);
    if (!is_pp_new)
      *pp += len2;
  }
  return (int)len2;
  err:
  if (is_pp_new) {
    CRYPTO_free(*pp, "crypto/ct/ct_oct.c", 366);
    *pp = ((void *)0);
  }
  return -1;
}

c_fn struct stack_st_SCT * d2i_SCT_LIST(struct stack_st_SCT * * a, const unsigned char * * pp, long len) {
  ASN1_OCTET_STRING * oct = ((void *)0);
  struct stack_st_SCT * sk = ((void *)0);
  const unsigned char * p;
  p = *pp;
  if (d2i_ASN1_OCTET_STRING(&oct, &p, len) == ((void *)0))
    return ((void *)0);
  p = ASN1_STRING_get0_data(oct);
  if ((sk = o2i_SCT_LIST(a, &p, ASN1_STRING_get_length(oct))) != ((void *)0))
    *pp += len;
  ASN1_OCTET_STRING_free(oct);
  return sk;
}

c_fn int i2d_SCT_LIST(const struct stack_st_SCT * a, unsigned char * * out) {
  ASN1_OCTET_STRING * oct;
  unsigned char * data = ((void *)0);
  int len;
  if ((len = i2o_SCT_LIST(a, &data)) == -1)
    return -1;
  oct = ASN1_OCTET_STRING_new();
  if (oct == ((void *)0)) {
    CRYPTO_free(data, "crypto/ct/ct_oct.c", 402);
    return -1;
  }
  ASN1_STRING_set0(oct, data, len);
  len = i2d_ASN1_OCTET_STRING(oct, out);
  ASN1_OCTET_STRING_free(oct);
  return len;
}

c_tu_end sourceTU

end OpenSSL.CryptoCt.CtOct
