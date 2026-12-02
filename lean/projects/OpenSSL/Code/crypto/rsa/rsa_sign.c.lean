import C99.DSL

set_option maxRecDepth 2000000
set_option maxHeartbeats 0

namespace OpenSSL.CryptoRsa.RsaSign

open C99

c_tu_begin sourceTU "crypto/rsa/rsa_sign.c"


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

c_fwd struct rsa_st;

c_typedef struct rsa_st RSA;

c_fwd struct rsa_meth_st;

c_typedef struct rsa_meth_st RSA_METHOD;

c_fwd struct rsa_pss_params_st;

c_typedef struct rsa_pss_params_st RSA_PSS_PARAMS;

c_fwd struct X509_algor_st;

c_typedef struct X509_algor_st X509_ALGOR;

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

c_proto void CRYPTO_clear_free(void * ptr, size_t num, const char * file, int line);

c_proto void ERR_new(void);

c_proto void ERR_set_debug(const char * file, int line, const char * func);

c_proto void ERR_set_error(int lib, int reason, const char * fmt, ...);

c_proto extern int RSA_size(const RSA * rsa);

c_proto extern int RSA_private_encrypt(int flen, const unsigned char * from, unsigned char * to, RSA * rsa, int padding);

c_proto extern int RSA_public_decrypt(int flen, const unsigned char * from, unsigned char * to, RSA * rsa, int padding);

c_struct rsa_pss_params_st {
  X509_ALGOR * hashAlgorithm;
  X509_ALGOR * maskGenAlgorithm;
  ASN1_INTEGER * saltLength;
  ASN1_INTEGER * trailerField;
  X509_ALGOR * maskHash;
};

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

c_proto int ossl_rsa_verify(int dtype, const unsigned char * m, unsigned int m_len, unsigned char * rm, size_t * prm_len, const unsigned char * sigbuf, size_t siglen, RSA * rsa);

c_proto const unsigned char * ossl_rsa_digestinfo_encoding(int md_nid, size_t * len);

c_typedef struct {
  _Atomic(int) val;
} CRYPTO_REF_COUNT;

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

c_global static const unsigned char digestinfo_md4_der[18] = {
  48, 16 + 16, 48, 12, 6, 8, 1 * 40 + 2, 134,
  72, 134, 247, 13, 2, 3, 5, 0,
  4, 16
};

c_global static const unsigned char digestinfo_md5_der[18] = {
  48, 16 + 16, 48, 12, 6, 8, 1 * 40 + 2, 134,
  72, 134, 247, 13, 2, 5, 5, 0,
  4, 16
};

c_global static const unsigned char digestinfo_mdc2_der[14] = {
  48, 12 + 16, 48, 8, 6, 4, 2 * 40 + 5, 8,
  3, 101, 5, 0, 4, 16
};

c_global static const unsigned char digestinfo_ripemd160_der[15] = {
  48, 13 + 20, 48, 9, 6, 5, 1 * 40 + 3, 36,
  3, 2, 1, 5, 0, 4, 20
};

c_global static const unsigned char digestinfo_sm3_der[18] = {
  48, 16 + 32, 48, 12, 6, 8, 1 * 40 + 2, 129,
  28, 207, 85, 1, 131, 120, 5, 0,
  4, 32
};

c_global static const unsigned char digestinfo_sha1_der[15] = {
  48, 13 + 20, 48, 9, 6, 5, 1 * 40 + 3, 14,
  3, 2, 26, 5, 0, 4, 20
};

c_global static const unsigned char digestinfo_sha256_der[19] = {
  48, 17 + 32, 48, 13, 6, 9, 2 * 40 + 16, 134,
  72, 1, 101, 3, 4, 2, 1, 5,
  0, 4, 32
};

c_global static const unsigned char digestinfo_sha384_der[19] = {
  48, 17 + 48, 48, 13, 6, 9, 2 * 40 + 16, 134,
  72, 1, 101, 3, 4, 2, 2, 5,
  0, 4, 48
};

c_global static const unsigned char digestinfo_sha512_der[19] = {
  48, 17 + 64, 48, 13, 6, 9, 2 * 40 + 16, 134,
  72, 1, 101, 3, 4, 2, 3, 5,
  0, 4, 64
};

c_global static const unsigned char digestinfo_sha224_der[19] = {
  48, 17 + 28, 48, 13, 6, 9, 2 * 40 + 16, 134,
  72, 1, 101, 3, 4, 2, 4, 5,
  0, 4, 28
};

c_global static const unsigned char digestinfo_sha512_224_der[19] = {
  48, 17 + 28, 48, 13, 6, 9, 2 * 40 + 16, 134,
  72, 1, 101, 3, 4, 2, 5, 5,
  0, 4, 28
};

c_global static const unsigned char digestinfo_sha512_256_der[19] = {
  48, 17 + 32, 48, 13, 6, 9, 2 * 40 + 16, 134,
  72, 1, 101, 3, 4, 2, 6, 5,
  0, 4, 32
};

c_global static const unsigned char digestinfo_sha3_224_der[19] = {
  48, 17 + 28, 48, 13, 6, 9, 2 * 40 + 16, 134,
  72, 1, 101, 3, 4, 2, 7, 5,
  0, 4, 28
};

c_global static const unsigned char digestinfo_sha3_256_der[19] = {
  48, 17 + 32, 48, 13, 6, 9, 2 * 40 + 16, 134,
  72, 1, 101, 3, 4, 2, 8, 5,
  0, 4, 32
};

c_global static const unsigned char digestinfo_sha3_384_der[19] = {
  48, 17 + 48, 48, 13, 6, 9, 2 * 40 + 16, 134,
  72, 1, 101, 3, 4, 2, 9, 5,
  0, 4, 48
};

c_global static const unsigned char digestinfo_sha3_512_der[19] = {
  48, 17 + 64, 48, 13, 6, 9, 2 * 40 + 16, 134,
  72, 1, 101, 3, 4, 2, 10, 5,
  0, 4, 64
};

c_fn const unsigned char * ossl_rsa_digestinfo_encoding(int md_nid, size_t * len) {
  switch (md_nid) {
  case 95:
    *len = (sizeof((digestinfo_mdc2_der)));
  return digestinfo_mdc2_der;
  case 257:
    *len = (sizeof((digestinfo_md4_der)));
  return digestinfo_md4_der;
  case 4:
    *len = (sizeof((digestinfo_md5_der)));
  return digestinfo_md5_der;
  case 117:
    *len = (sizeof((digestinfo_ripemd160_der)));
  return digestinfo_ripemd160_der;
  case 1143:
    *len = (sizeof((digestinfo_sm3_der)));
  return digestinfo_sm3_der;
  case 64:
    *len = (sizeof((digestinfo_sha1_der)));
  return digestinfo_sha1_der;
  case 675:
    *len = (sizeof((digestinfo_sha224_der)));
  return digestinfo_sha224_der;
  case 672:
    *len = (sizeof((digestinfo_sha256_der)));
  return digestinfo_sha256_der;
  case 673:
    *len = (sizeof((digestinfo_sha384_der)));
  return digestinfo_sha384_der;
  case 674:
    *len = (sizeof((digestinfo_sha512_der)));
  return digestinfo_sha512_der;
  case 1094:
    *len = (sizeof((digestinfo_sha512_224_der)));
  return digestinfo_sha512_224_der;
  case 1095:
    *len = (sizeof((digestinfo_sha512_256_der)));
  return digestinfo_sha512_256_der;
  case 1096:
    *len = (sizeof((digestinfo_sha3_224_der)));
  return digestinfo_sha3_224_der;
  case 1097:
    *len = (sizeof((digestinfo_sha3_256_der)));
  return digestinfo_sha3_256_der;
  case 1098:
    *len = (sizeof((digestinfo_sha3_384_der)));
  return digestinfo_sha3_384_der;
  case 1099:
    *len = (sizeof((digestinfo_sha3_512_der)));
  return digestinfo_sha3_512_der;
  default:
    return ((void *)0);
  }
}

c_fn static int digest_sz_from_nid(int nid) {
  switch (nid) {
  case 95:
    return 16;
  case 257:
    return 16;
  case 4:
    return 16;
  case 117:
    return 20;
  case 64:
    return 20;
  case 675:
    return 28;
  case 672:
    return 32;
  case 673:
    return 48;
  case 674:
    return 64;
  case 1094:
    return 28;
  case 1095:
    return 32;
  case 1096:
    return 28;
  case 1097:
    return 32;
  case 1098:
    return 48;
  case 1099:
    return 64;
  default:
    return 0;
  }
}

c_fn static int encode_pkcs1(unsigned char * * out, size_t * out_len, int type, const unsigned char * m, size_t m_len) {
  size_t di_prefix_len;
  size_t dig_info_len;
  const unsigned char * di_prefix;
  unsigned char * dig_info;
  if (type == 0) {
    (ERR_new(), ERR_set_debug("crypto/rsa/rsa_sign.c", 265, __func__), ERR_set_error)((4), (117), ((void *)0));
    return 0;
  }
  di_prefix = ossl_rsa_digestinfo_encoding(type, &di_prefix_len);
  if (di_prefix == ((void *)0)) {
    (ERR_new(), ERR_set_debug("crypto/rsa/rsa_sign.c", 271, __func__), ERR_set_error)((4), (116), ((void *)0));
    return 0;
  }
  dig_info_len = di_prefix_len + m_len;
  dig_info = CRYPTO_malloc(dig_info_len, "crypto/rsa/rsa_sign.c", 275);
  if (dig_info == ((void *)0))
    return 0;
  memcpy(dig_info, di_prefix, di_prefix_len);
  memcpy(dig_info + di_prefix_len, m, m_len);
  *out = dig_info;
  *out_len = dig_info_len;
  return 1;
}

c_fn int RSA_sign(int type, const unsigned char * m, unsigned int m_len, unsigned char * sigret, unsigned int * siglen, RSA * rsa) {
  int encrypt_len;
  int ret = 0;
  size_t encoded_len = 0;
  unsigned char * tmps = ((void *)0);
  const unsigned char * encoded = ((void *)0);
  if (rsa->meth->rsa_sign != ((void *)0))
    return rsa->meth->rsa_sign(type, m, m_len, sigret, siglen, rsa) > 0;
  if (type == 114) {
    if (m_len != 36) {
      (ERR_new(), ERR_set_debug("crypto/rsa/rsa_sign.c", 307, __func__), ERR_set_error)((4), (131), ((void *)0));
      return 0;
    }
    encoded_len = 36;
    encoded = m;
  } else {
    if (!encode_pkcs1(&tmps, &encoded_len, type, m, m_len))
      goto err;
    encoded = tmps;
  }
  if (encoded_len + 11 > (size_t)RSA_size(rsa)) {
    (ERR_new(), ERR_set_debug("crypto/rsa/rsa_sign.c", 319, __func__), ERR_set_error)((4), (112), ((void *)0));
    goto err;
  }
  encrypt_len = RSA_private_encrypt((int)encoded_len, encoded, sigret, rsa, 1);
  if (encrypt_len <= 0)
    goto err;
  *siglen = encrypt_len;
  ret = 1;
  err:
  CRYPTO_clear_free(tmps, encoded_len, "crypto/rsa/rsa_sign.c", 331);
  return ret;
}

c_fn int ossl_rsa_verify(int type, const unsigned char * m, unsigned int m_len, unsigned char * rm, size_t * prm_len, const unsigned char * sigbuf, size_t siglen, RSA * rsa) {
  int len;
  int ret = 0;
  size_t decrypt_len;
  size_t encoded_len = 0;
  unsigned char * decrypt_buf = ((void *)0);
  unsigned char * encoded = ((void *)0);
  if (siglen != (size_t)RSA_size(rsa)) {
    (ERR_new(), ERR_set_debug("crypto/rsa/rsa_sign.c", 353, __func__), ERR_set_error)((4), (119), ((void *)0));
    return 0;
  }
  decrypt_buf = CRYPTO_malloc(siglen, "crypto/rsa/rsa_sign.c", 358);
  if (decrypt_buf == ((void *)0))
    goto err;
  len = RSA_public_decrypt((int)siglen, sigbuf, decrypt_buf, rsa, 1);
  if (len <= 0)
    goto err;
  decrypt_len = len;
  if (type == 114) {
    if (decrypt_len != 36) {
      (ERR_new(), ERR_set_debug("crypto/rsa/rsa_sign.c", 376, __func__), ERR_set_error)((4), (104), ((void *)0));
      goto err;
    }
    if (rm != ((void *)0)) {
      memcpy(rm, decrypt_buf, 36);
      *prm_len = 36;
    } else {
      if (m_len != 36) {
        (ERR_new(), ERR_set_debug("crypto/rsa/rsa_sign.c", 385, __func__), ERR_set_error)((4), (131), ((void *)0));
        goto err;
      }
      if (memcmp(decrypt_buf, m, 36) != 0) {
        (ERR_new(), ERR_set_debug("crypto/rsa/rsa_sign.c", 390, __func__), ERR_set_error)((4), (104), ((void *)0));
        goto err;
      }
    }
  } else
    if (type == 95 && decrypt_len == 2 + 16 && decrypt_buf[0] == 4 && decrypt_buf[1] == 16) {
      if (rm != ((void *)0)) {
        memcpy(rm, decrypt_buf + 2, 16);
        *prm_len = 16;
      } else {
        if (m_len != 16) {
          (ERR_new(), ERR_set_debug("crypto/rsa/rsa_sign.c", 405, __func__), ERR_set_error)((4), (131), ((void *)0));
          goto err;
        }
        if (memcmp(m, decrypt_buf + 2, 16) != 0) {
          (ERR_new(), ERR_set_debug("crypto/rsa/rsa_sign.c", 410, __func__), ERR_set_error)((4), (104), ((void *)0));
          goto err;
        }
      }
    } else {
      if (rm != ((void *)0)) {
        len = digest_sz_from_nid(type);
        if (len <= 0)
          goto err;
        m_len = (unsigned int)len;
        if (m_len > decrypt_len) {
          (ERR_new(), ERR_set_debug("crypto/rsa/rsa_sign.c", 429, __func__), ERR_set_error)((4), (143), ((void *)0));
          goto err;
        }
        m = decrypt_buf + decrypt_len - m_len;
      }
      if (!encode_pkcs1(&encoded, &encoded_len, type, m, m_len))
        goto err;
      if (encoded_len != decrypt_len || memcmp(encoded, decrypt_buf, encoded_len) != 0) {
        (ERR_new(), ERR_set_debug("crypto/rsa/rsa_sign.c", 441, __func__), ERR_set_error)((4), (104), ((void *)0));
        goto err;
      }
      if (rm != ((void *)0)) {
        memcpy(rm, m, m_len);
        *prm_len = m_len;
      }
    }
  ret = 1;
  err:
  CRYPTO_clear_free(encoded, encoded_len, "crypto/rsa/rsa_sign.c", 455);
  CRYPTO_clear_free(decrypt_buf, siglen, "crypto/rsa/rsa_sign.c", 456);
  return ret;
}

c_fn int RSA_verify(int type, const unsigned char * m, unsigned int m_len, const unsigned char * sigbuf, unsigned int siglen, RSA * rsa) {
  if (rsa->meth->rsa_verify != ((void *)0))
    return rsa->meth->rsa_verify(type, m, m_len, sigbuf, siglen, rsa);
  return ossl_rsa_verify(type, m, m_len, ((void *)0), ((void *)0), sigbuf, siglen, rsa);
}

c_tu_end sourceTU

end OpenSSL.CryptoRsa.RsaSign
