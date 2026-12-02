import C99.DSL

set_option maxRecDepth 2000000
set_option maxHeartbeats 0

namespace OpenSSL.CryptoRsa.RsaPss

open C99

c_tu_begin sourceTU "crypto/rsa/rsa_pss.c"


c_typedef unsigned long size_t;

c_typedef int __int32_t;

c_typedef __int32_t int32_t;

c_pp "extern void * memcpy(void *restrict, const void *restrict, size_t) __attribute__((nothrow, nonnull(1, 2)));"
c_proto extern void * memcpy(void * __dest, const void * __src, size_t __n);

c_pp "extern int memcmp(const void *, const void *, size_t) __attribute__((nothrow, pure, nonnull(1, 2)));"
c_proto extern int memcmp(const void * __s1, const void * __s2, size_t __n);

c_fwd struct asn1_string_st;

c_typedef struct asn1_string_st ASN1_INTEGER;

c_fwd struct bignum_st;

c_typedef struct bignum_st BIGNUM;

c_fwd struct bignum_ctx;

c_typedef struct bignum_ctx BN_CTX;

c_fwd struct bn_mont_ctx_st;

c_typedef struct bn_mont_ctx_st BN_MONT_CTX;

c_fwd struct bn_gencb_st;

c_typedef struct bn_gencb_st BN_GENCB;

c_fwd struct evp_md_st;

c_typedef struct evp_md_st EVP_MD;

c_fwd struct evp_md_ctx_st;

c_typedef struct evp_md_ctx_st EVP_MD_CTX;

c_fwd struct rsa_st;

c_typedef struct rsa_st RSA;

c_fwd struct rsa_meth_st;

c_typedef struct rsa_meth_st RSA_METHOD;

c_fwd struct rsa_pss_params_st;

c_typedef struct rsa_pss_params_st RSA_PSS_PARAMS;

c_fwd struct X509_algor_st;

c_typedef struct X509_algor_st X509_ALGOR;

c_fwd struct engine_st;

c_typedef struct engine_st ENGINE;

c_fwd struct crypto_ex_data_st;

c_typedef struct crypto_ex_data_st CRYPTO_EX_DATA;

c_fwd struct ossl_lib_ctx_st;

c_typedef struct ossl_lib_ctx_st OSSL_LIB_CTX;

c_typedef void CRYPTO_RWLOCK;

c_fwd struct stack_st_void;

c_struct crypto_ex_data_st {
  OSSL_LIB_CTX * ctx;
  struct stack_st_void * sk;
};

c_fwd struct stack_st_void;

c_pp "void * CRYPTO_malloc(size_t, const char *, int) __attribute__((malloc));"
c_proto void * CRYPTO_malloc(size_t num, const char * file, int line);

c_proto void CRYPTO_free(void * ptr, const char * file, int line);

c_proto void CRYPTO_clear_free(void * ptr, size_t num, const char * file, int line);

c_proto int BN_num_bits(const BIGNUM * a);

c_proto void ERR_new(void);

c_proto void ERR_set_debug(const char * file, int line, const char * func);

c_proto void ERR_set_error(int lib, int reason, const char * fmt, ...);

c_proto extern int RSA_size(const RSA * rsa);

c_struct rsa_pss_params_st {
  X509_ALGOR * hashAlgorithm;
  X509_ALGOR * maskGenAlgorithm;
  ASN1_INTEGER * saltLength;
  ASN1_INTEGER * trailerField;
  X509_ALGOR * maskHash;
};

c_proto extern int PKCS1_MGF1(unsigned char * mask, long len, const unsigned char * seed, long seedlen, const EVP_MD * dgst);

c_proto extern int RSA_verify_PKCS1_PSS_mgf1(RSA * rsa, const unsigned char * mHash, const EVP_MD * Hash, const EVP_MD * mgf1Hash, const unsigned char * EM, int sLen);

c_proto extern int RSA_padding_add_PKCS1_PSS_mgf1(RSA * rsa, unsigned char * EM, const unsigned char * mHash, const EVP_MD * Hash, const EVP_MD * mgf1Hash, int sLen);

c_proto int EVP_MD_get_size(const EVP_MD * md);

c_proto EVP_MD_CTX * EVP_MD_CTX_new(void);

c_proto void EVP_MD_CTX_free(EVP_MD_CTX * ctx);

c_proto int EVP_DigestInit_ex(EVP_MD_CTX * ctx, const EVP_MD * type, ENGINE * impl);

c_proto int EVP_DigestUpdate(EVP_MD_CTX * ctx, const void * d, size_t cnt);

c_proto int EVP_DigestFinal_ex(EVP_MD_CTX * ctx, unsigned char * md, unsigned int * s);

c_proto int RAND_bytes_ex(OSSL_LIB_CTX * ctx, unsigned char * buf, size_t num, unsigned int strength);

c_typedef struct {
  _Atomic(int) val;
} CRYPTO_REF_COUNT;

c_struct rsa_pss_params_30_st {
  int hash_algorithm_nid;
  struct {
    int algorithm_nid;
    int hash_algorithm_nid;
  } mask_gen;
  int salt_len;
  int trailer_field;
};

c_typedef struct rsa_pss_params_30_st RSA_PSS_PARAMS_30;

c_proto int ossl_rsa_verify_PKCS1_PSS_mgf1(RSA * rsa, const unsigned char * mHash, const EVP_MD * Hash, const EVP_MD * mgf1Hash, const unsigned char * EM, int * sLenOut);

c_proto int ossl_rsa_padding_add_PKCS1_PSS_mgf1(RSA * rsa, unsigned char * EM, const unsigned char * mHash, const EVP_MD * Hash, const EVP_MD * mgf1Hash, int * sLenOut);

c_fwd struct stack_st_RSA_PRIME_INFO;

c_struct rsa_st {
  int dummy_zero;
  OSSL_LIB_CTX * libctx;
  int32_t version;
  const RSA_METHOD * meth;
  BIGNUM * n;
  BIGNUM * e;
  BIGNUM * d;
  BIGNUM * p;
  BIGNUM * q;
  BIGNUM * dmp1;
  BIGNUM * dmq1;
  BIGNUM * iqmp;
  RSA_PSS_PARAMS_30 pss_params;
  RSA_PSS_PARAMS * pss;
  struct stack_st_RSA_PRIME_INFO * prime_infos;
  CRYPTO_EX_DATA ex_data;
  CRYPTO_REF_COUNT references;
  int flags;
  BN_MONT_CTX * _method_mod_n;
  BN_MONT_CTX * _method_mod_p;
  BN_MONT_CTX * _method_mod_q;
  void * blindings_sa;
  CRYPTO_RWLOCK * lock;
  int dirty_cnt;
};

c_struct rsa_meth_st {
  char * name;
  int (*rsa_pub_enc)(int, const unsigned char *, unsigned char *, RSA *, int);
  int (*rsa_pub_dec)(int, const unsigned char *, unsigned char *, RSA *, int);
  int (*rsa_priv_enc)(int, const unsigned char *, unsigned char *, RSA *, int);
  int (*rsa_priv_dec)(int, const unsigned char *, unsigned char *, RSA *, int);
  int (*rsa_mod_exp)(BIGNUM *, const BIGNUM *, RSA *, BN_CTX *);
  int (*bn_mod_exp)(BIGNUM *, const BIGNUM *, const BIGNUM *, const BIGNUM *, BN_CTX *, BN_MONT_CTX *);
  int (*init)(RSA *);
  int (*finish)(RSA *);
  int flags;
  char * app_data;
  int (*rsa_sign)(int, const unsigned char *, unsigned int, unsigned char *, unsigned int *, const RSA *);
  int (*rsa_verify)(int, const unsigned char *, unsigned int, const unsigned char *, unsigned int, const RSA *);
  int (*rsa_keygen)(RSA *, int, BIGNUM *, BN_GENCB *);
  int (*rsa_multi_prime_keygen)(RSA *, int, int, BIGNUM *, BN_GENCB *);
};

c_global static const unsigned char zeroes[8] = { 0, 0, 0, 0, 0, 0, 0, 0 };

c_fn int RSA_verify_PKCS1_PSS(RSA * rsa, const unsigned char * mHash, const EVP_MD * Hash, const unsigned char * EM, int sLen) {
  return RSA_verify_PKCS1_PSS_mgf1(rsa, mHash, Hash, ((void *)0), EM, sLen);
}

c_fn int RSA_verify_PKCS1_PSS_mgf1(RSA * rsa, const unsigned char * mHash, const EVP_MD * Hash, const EVP_MD * mgf1Hash, const unsigned char * EM, int sLen) {
  return ossl_rsa_verify_PKCS1_PSS_mgf1(rsa, mHash, Hash, mgf1Hash, EM, &sLen);
}

c_fn int ossl_rsa_verify_PKCS1_PSS_mgf1(RSA * rsa, const unsigned char * mHash, const EVP_MD * Hash, const EVP_MD * mgf1Hash, const unsigned char * EM, int * sLenOut) {
  int i;
  int ret = 0;
  int sLen = *sLenOut;
  int hLen;
  int maskedDBLen;
  int MSBits;
  int emLen;
  const unsigned char * H;
  unsigned char * DB = ((void *)0);
  EVP_MD_CTX * ctx = EVP_MD_CTX_new();
  unsigned char H_[64];
  if (ctx == ((void *)0))
    goto err;
  if (mgf1Hash == ((void *)0))
    mgf1Hash = Hash;
  hLen = EVP_MD_get_size(Hash);
  if (hLen <= 0)
    goto err;
  if (sLen == -1) {
    sLen = hLen;
  } else
    if (sLen < -4) {
      (ERR_new(), ERR_set_debug("crypto/rsa/rsa_pss.c", 78, __func__), ERR_set_error)((4), (136), ((void *)0));
      goto err;
    }
  MSBits = (BN_num_bits(rsa->n) - 1) & 7;
  emLen = RSA_size(rsa);
  if (EM[0] & (255 << MSBits)) {
    (ERR_new(), ERR_set_debug("crypto/rsa/rsa_pss.c", 85, __func__), ERR_set_error)((4), (133), ((void *)0));
    goto err;
  }
  if (MSBits == 0) {
    EM++;
    emLen.-;
  }
  if (emLen < hLen + 2) {
    (ERR_new(), ERR_set_debug("crypto/rsa/rsa_pss.c", 93, __func__), ERR_set_error)((4), (109), ((void *)0));
    goto err;
  }
  if (sLen == -3) {
    sLen = emLen - hLen - 2;
  } else
    if (sLen > emLen - hLen - 2) {
      (ERR_new(), ERR_set_debug("crypto/rsa/rsa_pss.c", 99, __func__), ERR_set_error)((4), (109), ((void *)0));
      goto err;
    }
  if (EM[emLen - 1] != 188) {
    (ERR_new(), ERR_set_debug("crypto/rsa/rsa_pss.c", 103, __func__), ERR_set_error)((4), (134), ((void *)0));
    goto err;
  }
  maskedDBLen = emLen - hLen - 1;
  H = EM + maskedDBLen;
  DB = CRYPTO_malloc(maskedDBLen, "crypto/rsa/rsa_pss.c", 108);
  if (DB == ((void *)0))
    goto err;
  if (PKCS1_MGF1(DB, maskedDBLen, H, hLen, mgf1Hash) < 0)
    goto err;
  for (i = 0; i < maskedDBLen; i++)
    DB[i] ^= EM[i];
  if (MSBits)
    DB[0] &= 255 >> (8 - MSBits);
  for (i = 0; i < (maskedDBLen - 1) && DB[i] == 0; i++)
    ;
  if (DB[i++] != 1) {
    (ERR_new(), ERR_set_debug("crypto/rsa/rsa_pss.c", 120, __func__), ERR_set_error)((4), (135), ((void *)0));
    goto err;
  }
  if (sLen != -2 && sLen != -4 && (maskedDBLen - i) != sLen) {
    (ERR_new(), ERR_set_debug("crypto/rsa/rsa_pss.c", 126, __func__), ERR_set_error)(4, 136, "expected: %d retrieved: %d", sLen, maskedDBLen - i);
    goto err;
  } else {
    sLen = maskedDBLen - i;
  }
  if (!EVP_DigestInit_ex(ctx, Hash, ((void *)0)) || !EVP_DigestUpdate(ctx, zeroes, (sizeof((zeroes)))) || !EVP_DigestUpdate(ctx, mHash, hLen))
    goto err;
  if (sLen != 0) {
    if (!EVP_DigestUpdate(ctx, DB + i, sLen))
      goto err;
  }
  if (!EVP_DigestFinal_ex(ctx, H_, ((void *)0)))
    goto err;
  if (memcmp(H_, H, hLen)) {
    (ERR_new(), ERR_set_debug("crypto/rsa/rsa_pss.c", 144, __func__), ERR_set_error)((4), (104), ((void *)0));
    ret = 0;
  } else {
    ret = 1;
  }
  *sLenOut = sLen;
  err:
  CRYPTO_free(DB, "crypto/rsa/rsa_pss.c", 152);
  EVP_MD_CTX_free(ctx);
  return ret;
}

c_fn int RSA_padding_add_PKCS1_PSS(RSA * rsa, unsigned char * EM, const unsigned char * mHash, const EVP_MD * Hash, int sLen) {
  return RSA_padding_add_PKCS1_PSS_mgf1(rsa, EM, mHash, Hash, ((void *)0), sLen);
}

c_fn int RSA_padding_add_PKCS1_PSS_mgf1(RSA * rsa, unsigned char * EM, const unsigned char * mHash, const EVP_MD * Hash, const EVP_MD * mgf1Hash, int sLen) {
  return ossl_rsa_padding_add_PKCS1_PSS_mgf1(rsa, EM, mHash, Hash, mgf1Hash, &sLen);
}

c_fn int ossl_rsa_padding_add_PKCS1_PSS_mgf1(RSA * rsa, unsigned char * EM, const unsigned char * mHash, const EVP_MD * Hash, const EVP_MD * mgf1Hash, int * sLenOut) {
  int i;
  int ret = 0;
  int sLen = *sLenOut;
  int hLen;
  int maskedDBLen;
  int MSBits;
  int emLen;
  unsigned char * H;
  unsigned char * salt = ((void *)0);
  unsigned char * p;
  EVP_MD_CTX * ctx = ((void *)0);
  int sLenMax = -1;
  if (mgf1Hash == ((void *)0))
    mgf1Hash = Hash;
  hLen = EVP_MD_get_size(Hash);
  if (hLen <= 0)
    goto err;
  if (sLen == -1) {
    sLen = hLen;
  } else
    if (sLen == -2 || sLen == -2) {
      sLen = -3;
    } else
      if (sLen == -4) {
        sLen = -3;
        sLenMax = hLen;
      } else
        if (sLen < -4) {
          (ERR_new(), ERR_set_debug("crypto/rsa/rsa_pss.c", 216, __func__), ERR_set_error)((4), (136), ((void *)0));
          goto err;
        }
  MSBits = (BN_num_bits(rsa->n) - 1) & 7;
  emLen = RSA_size(rsa);
  if (MSBits == 0) {
    *EM++ = 0;
    emLen.-;
  }
  if (emLen < hLen + 2) {
    (ERR_new(), ERR_set_debug("crypto/rsa/rsa_pss.c", 227, __func__), ERR_set_error)((4), (110), ((void *)0));
    goto err;
  }
  if (sLen == -3) {
    sLen = emLen - hLen - 2;
    if (sLenMax >= 0 && sLen > sLenMax)
      sLen = sLenMax;
  } else
    if (sLen > emLen - hLen - 2) {
      (ERR_new(), ERR_set_debug("crypto/rsa/rsa_pss.c", 235, __func__), ERR_set_error)((4), (110), ((void *)0));
      goto err;
    }
  if (sLen > 0) {
    salt = CRYPTO_malloc(sLen, "crypto/rsa/rsa_pss.c", 239);
    if (salt == ((void *)0))
      goto err;
    if (RAND_bytes_ex(rsa->libctx, salt, sLen, 0) <= 0)
      goto err;
  }
  maskedDBLen = emLen - hLen - 1;
  H = EM + maskedDBLen;
  ctx = EVP_MD_CTX_new();
  if (ctx == ((void *)0))
    goto err;
  if (!EVP_DigestInit_ex(ctx, Hash, ((void *)0)) || !EVP_DigestUpdate(ctx, zeroes, (sizeof((zeroes)))) || !EVP_DigestUpdate(ctx, mHash, hLen))
    goto err;
  if (sLen && !EVP_DigestUpdate(ctx, salt, sLen))
    goto err;
  if (!EVP_DigestFinal_ex(ctx, H, ((void *)0)))
    goto err;
  if (PKCS1_MGF1(EM, maskedDBLen, H, hLen, mgf1Hash))
    goto err;
  p = EM;
  p += emLen - sLen - hLen - 2;
  *p++ ^= 1;
  if (sLen > 0) {
    for (i = 0; i < sLen; i++)
      *p++ ^= salt[i];
  }
  if (MSBits)
    EM[0] &= 255 >> (8 - MSBits);
  EM[emLen - 1] = 188;
  ret = 1;
  *sLenOut = sLen;
  err:
  EVP_MD_CTX_free(ctx);
  CRYPTO_clear_free(salt, (size_t)sLen, "crypto/rsa/rsa_pss.c", 287);
  return ret;
}

c_global static const RSA_PSS_PARAMS_30 default_RSASSA_PSS_params = { 64, { 911, 64 }, 20, 1 };

c_fn int ossl_rsa_pss_params_30_set_defaults(RSA_PSS_PARAMS_30 * rsa_pss_params) {
  if (rsa_pss_params == ((void *)0))
    return 0;
  *rsa_pss_params = default_RSASSA_PSS_params;
  return 1;
}

c_fn int ossl_rsa_pss_params_30_is_unrestricted(const RSA_PSS_PARAMS_30 * rsa_pss_params) {
  static RSA_PSS_PARAMS_30 pss_params_cmp = { 0 };
  return rsa_pss_params == ((void *)0) || memcmp(rsa_pss_params, &pss_params_cmp, (sizeof((*rsa_pss_params)))) == 0;
}

c_fn int ossl_rsa_pss_params_30_copy(RSA_PSS_PARAMS_30 * to, const RSA_PSS_PARAMS_30 * from) {
  memcpy(to, from, (sizeof((*to))));
  return 1;
}

c_fn int ossl_rsa_pss_params_30_set_hashalg(RSA_PSS_PARAMS_30 * rsa_pss_params, int hashalg_nid) {
  if (rsa_pss_params == ((void *)0))
    return 0;
  rsa_pss_params->hash_algorithm_nid = hashalg_nid;
  return 1;
}

c_fn int ossl_rsa_pss_params_30_set_maskgenhashalg(RSA_PSS_PARAMS_30 * rsa_pss_params, int maskgenhashalg_nid) {
  if (rsa_pss_params == ((void *)0))
    return 0;
  rsa_pss_params->mask_gen.hash_algorithm_nid = maskgenhashalg_nid;
  return 1;
}

c_fn int ossl_rsa_pss_params_30_set_saltlen(RSA_PSS_PARAMS_30 * rsa_pss_params, int saltlen) {
  if (rsa_pss_params == ((void *)0))
    return 0;
  rsa_pss_params->salt_len = saltlen;
  return 1;
}

c_fn int ossl_rsa_pss_params_30_set_trailerfield(RSA_PSS_PARAMS_30 * rsa_pss_params, int trailerfield) {
  if (rsa_pss_params == ((void *)0))
    return 0;
  rsa_pss_params->trailer_field = trailerfield;
  return 1;
}

c_fn int ossl_rsa_pss_params_30_hashalg(const RSA_PSS_PARAMS_30 * rsa_pss_params) {
  if (rsa_pss_params == ((void *)0))
    return default_RSASSA_PSS_params.hash_algorithm_nid;
  return rsa_pss_params->hash_algorithm_nid;
}

c_fn int ossl_rsa_pss_params_30_maskgenalg(const RSA_PSS_PARAMS_30 * rsa_pss_params) {
  if (rsa_pss_params == ((void *)0))
    return default_RSASSA_PSS_params.mask_gen.algorithm_nid;
  return rsa_pss_params->mask_gen.algorithm_nid;
}

c_fn int ossl_rsa_pss_params_30_maskgenhashalg(const RSA_PSS_PARAMS_30 * rsa_pss_params) {
  if (rsa_pss_params == ((void *)0))
    return default_RSASSA_PSS_params.hash_algorithm_nid;
  return rsa_pss_params->mask_gen.hash_algorithm_nid;
}

c_fn int ossl_rsa_pss_params_30_saltlen(const RSA_PSS_PARAMS_30 * rsa_pss_params) {
  if (rsa_pss_params == ((void *)0))
    return default_RSASSA_PSS_params.salt_len;
  return rsa_pss_params->salt_len;
}

c_fn int ossl_rsa_pss_params_30_trailerfield(const RSA_PSS_PARAMS_30 * rsa_pss_params) {
  if (rsa_pss_params == ((void *)0))
    return default_RSASSA_PSS_params.trailer_field;
  return rsa_pss_params->trailer_field;
}

c_tu_end sourceTU

end OpenSSL.CryptoRsa.RsaPss
