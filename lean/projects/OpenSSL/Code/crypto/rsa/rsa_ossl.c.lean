import C99.DSL

set_option maxRecDepth 2000000
set_option maxHeartbeats 0

namespace OpenSSL.CryptoRsa.RsaOssl

open C99

c_tu_begin sourceTU "crypto/rsa/rsa_ossl.c"


c_typedef unsigned long size_t;

c_typedef int __int32_t;

c_typedef unsigned long __uintmax_t;

c_typedef __int32_t int32_t;

c_typedef unsigned long pthread_t;

c_pp "extern void * memcpy(void *restrict, const void *restrict, size_t) __attribute__((nothrow, nonnull(1, 2)));"
c_proto extern void * memcpy(void * __dest, const void * __src, size_t __n);

c_pp "extern void * memset(void *, int, size_t) __attribute__((nothrow, nonnull(1)));"
c_proto extern void * memset(void * __s, int __c, size_t __n);

c_typedef unsigned long uintptr_t;

c_typedef __uintmax_t uintmax_t;

c_typedef uintmax_t ossl_uintmax_t;

c_fwd struct stack_st;

c_typedef struct stack_st OPENSSL_STACK;

c_proto int OPENSSL_sk_num(const OPENSSL_STACK * arg0);

c_proto void * OPENSSL_sk_value(const OPENSSL_STACK * arg0, int arg1);

c_fwd struct asn1_string_st;

c_typedef struct asn1_string_st ASN1_INTEGER;

c_fwd struct bignum_st;

c_typedef struct bignum_st BIGNUM;

c_fwd struct bignum_ctx;

c_typedef struct bignum_ctx BN_CTX;

c_fwd struct bn_blinding_st;

c_typedef struct bn_blinding_st BN_BLINDING;

c_fwd struct bn_mont_ctx_st;

c_typedef struct bn_mont_ctx_st BN_MONT_CTX;

c_fwd struct bn_gencb_st;

c_typedef struct bn_gencb_st BN_GENCB;

c_fwd struct evp_md_st;

c_typedef struct evp_md_st EVP_MD;

c_fwd struct hmac_ctx_st;

c_typedef struct hmac_ctx_st HMAC_CTX;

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

c_proto int CRYPTO_THREAD_read_lock(CRYPTO_RWLOCK * lock);

c_proto int CRYPTO_THREAD_write_lock(CRYPTO_RWLOCK * lock);

c_proto int CRYPTO_THREAD_unlock(CRYPTO_RWLOCK * lock);

c_fwd struct stack_st_void;

c_struct crypto_ex_data_st {
  OSSL_LIB_CTX * ctx;
  struct stack_st_void * sk;
};

c_fwd struct stack_st_void;

c_pp "void * CRYPTO_malloc(size_t, const char *, int) __attribute__((malloc));"
c_proto void * CRYPTO_malloc(size_t num, const char * file, int line);

c_proto void CRYPTO_clear_free(void * ptr, size_t num, const char * file, int line);

c_typedef pthread_t CRYPTO_THREAD_ID;

c_proto CRYPTO_THREAD_ID CRYPTO_THREAD_get_current_id(void);

c_typedef unsigned long BN_ULONG;

c_proto void BN_set_flags(BIGNUM * b, int n);

c_proto void BN_with_flags(BIGNUM * dest, const BIGNUM * b, int flags);

c_proto int BN_is_zero(const BIGNUM * a);

c_proto BN_CTX * BN_CTX_new_ex(OSSL_LIB_CTX * ctx);

c_proto void BN_CTX_free(BN_CTX * c);

c_proto void BN_CTX_start(BN_CTX * ctx);

c_proto BIGNUM * BN_CTX_get(BN_CTX * ctx);

c_proto void BN_CTX_end(BN_CTX * ctx);

c_proto int BN_num_bits(const BIGNUM * a);

c_proto BIGNUM * BN_new(void);

c_proto BIGNUM * BN_bin2bn(const unsigned char * s, int len, BIGNUM * ret);

c_proto int BN_bn2binpad(const BIGNUM * a, unsigned char * to, int tolen);

c_proto int BN_sub(BIGNUM * r, const BIGNUM * a, const BIGNUM * b);

c_proto int BN_add(BIGNUM * r, const BIGNUM * a, const BIGNUM * b);

c_proto int BN_mul(BIGNUM * r, const BIGNUM * a, const BIGNUM * b, BN_CTX * ctx);

c_proto int BN_is_negative(const BIGNUM * b);

c_proto int BN_div(BIGNUM * dv, BIGNUM * rem, const BIGNUM * m, const BIGNUM * d, BN_CTX * ctx);

c_proto int BN_cmp(const BIGNUM * a, const BIGNUM * b);

c_proto void BN_free(BIGNUM * a);

c_proto int BN_mod_exp_mont(BIGNUM * r, const BIGNUM * a, const BIGNUM * p, const BIGNUM * m, BN_CTX * ctx, BN_MONT_CTX * m_ctx);

c_proto int BN_mod_exp_mont_consttime_x2(BIGNUM * rr1, const BIGNUM * a1, const BIGNUM * p1, const BIGNUM * m1, BN_MONT_CTX * in_mont1, BIGNUM * rr2, const BIGNUM * a2, const BIGNUM * p2, const BIGNUM * m2, BN_MONT_CTX * in_mont2, BN_CTX * ctx);

c_proto int BN_ucmp(const BIGNUM * a, const BIGNUM * b);

c_proto void BN_MONT_CTX_free(BN_MONT_CTX * mont);

c_proto BN_MONT_CTX * BN_MONT_CTX_set_locked(BN_MONT_CTX * * pmont, CRYPTO_RWLOCK * lock, const BIGNUM * mod, BN_CTX * ctx);

c_proto void BN_BLINDING_free(BN_BLINDING * b);

c_proto int BN_BLINDING_convert_ex(BIGNUM * n, BIGNUM * r, BN_BLINDING * b, BN_CTX * arg3);

c_proto int BN_BLINDING_invert_ex(BIGNUM * n, const BIGNUM * r, BN_BLINDING * b, BN_CTX * arg3);

c_proto void ERR_new(void);

c_proto void ERR_set_debug(const char * file, int line, const char * func);

c_proto void ERR_set_error(int lib, int reason, const char * fmt, ...);

c_proto void bn_correct_top(BIGNUM * a);

c_proto BN_ULONG * bn_get_words(const BIGNUM * a);

c_proto int bn_mul_mont_fixed_top(BIGNUM * r, const BIGNUM * a, const BIGNUM * b, BN_MONT_CTX * mont, BN_CTX * ctx);

c_proto int bn_to_mont_fixed_top(BIGNUM * r, const BIGNUM * a, BN_MONT_CTX * mont, BN_CTX * ctx);

c_proto int bn_from_mont_fixed_top(BIGNUM * r, const BIGNUM * a, BN_MONT_CTX * mont, BN_CTX * ctx);

c_proto int bn_mod_add_fixed_top(BIGNUM * r, const BIGNUM * a, const BIGNUM * b, const BIGNUM * m);

c_proto int bn_mod_sub_fixed_top(BIGNUM * r, const BIGNUM * a, const BIGNUM * b, const BIGNUM * m);

c_proto int bn_mul_fixed_top(BIGNUM * r, const BIGNUM * a, const BIGNUM * b, BN_CTX * ctx);

c_fwd struct sparse_array_st;

c_typedef struct sparse_array_st OPENSSL_SA;

c_proto OPENSSL_SA * ossl_sa_new(void);

c_proto void ossl_sa_free(OPENSSL_SA * sa);

c_proto void ossl_sa_free_leaves(OPENSSL_SA * sa);

c_proto size_t ossl_sa_num(const OPENSSL_SA * sa);

c_proto void ossl_sa_doall_arg(const OPENSSL_SA * sa, void (*leaf)(ossl_uintmax_t, void *, void *), void * arg2);

c_proto void * ossl_sa_get(const OPENSSL_SA * sa, ossl_uintmax_t n);

c_proto int ossl_sa_set(OPENSSL_SA * sa, ossl_uintmax_t n, void * val);

c_typedef struct {
  _Atomic(int) val;
} CRYPTO_REF_COUNT;

c_struct rsa_pss_params_st {
  X509_ALGOR * hashAlgorithm;
  X509_ALGOR * maskGenAlgorithm;
  ASN1_INTEGER * saltLength;
  ASN1_INTEGER * trailerField;
  X509_ALGOR * maskHash;
};

c_proto extern BN_BLINDING * RSA_setup_blinding(RSA * rsa, BN_CTX * ctx);

c_proto extern int RSA_padding_add_PKCS1_type_1(unsigned char * to, int tlen, const unsigned char * f, int fl);

c_proto extern int RSA_padding_check_PKCS1_type_1(unsigned char * to, int tlen, const unsigned char * f, int fl, int rsa_len);

c_proto extern int RSA_padding_check_PKCS1_type_2(unsigned char * to, int tlen, const unsigned char * f, int fl, int rsa_len);

c_proto extern int RSA_padding_check_PKCS1_OAEP(unsigned char * to, int tlen, const unsigned char * f, int fl, int rsa_len, const unsigned char * p, int pl);

c_proto extern int RSA_padding_add_none(unsigned char * to, int tlen, const unsigned char * f, int fl);

c_proto extern int RSA_padding_add_X931(unsigned char * to, int tlen, const unsigned char * f, int fl);

c_proto extern int RSA_padding_check_X931(unsigned char * to, int tlen, const unsigned char * f, int fl, int rsa_len);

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

c_proto int ossl_rsa_padding_check_PKCS1_type_2(OSSL_LIB_CTX * ctx, unsigned char * to, int tlen, const unsigned char * from, int flen, int num, unsigned char * kdk);

c_proto int ossl_rsa_padding_add_PKCS1_OAEP_mgf1_ex(OSSL_LIB_CTX * libctx, unsigned char * to, int tlen, const unsigned char * from, int flen, const unsigned char * param, int plen, const EVP_MD * md, const EVP_MD * mgf1md);

c_struct rsa_prime_info_st {
  BIGNUM * r;
  BIGNUM * d;
  BIGNUM * t;
  BIGNUM * pp;
  BN_MONT_CTX * m;
};

c_typedef struct rsa_prime_info_st RSA_PRIME_INFO;

c_fwd struct stack_st_RSA_PRIME_INFO;

c_pp "__attribute__((unused))"
c_fn static inline int sk_RSA_PRIME_INFO_num(const struct stack_st_RSA_PRIME_INFO * sk) {
  return OPENSSL_sk_num((const OPENSSL_STACK *)sk);
}

c_pp "__attribute__((unused))"
c_fn static inline RSA_PRIME_INFO * sk_RSA_PRIME_INFO_value(const struct stack_st_RSA_PRIME_INFO * sk, int idx) {
  return (RSA_PRIME_INFO *)OPENSSL_sk_value((const OPENSSL_STACK *)sk, idx);
}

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

c_proto int ossl_rsa_padding_add_PKCS1_type_2_ex(OSSL_LIB_CTX * libctx, unsigned char * to, int tlen, const unsigned char * from, int flen);

c_proto static inline unsigned int constant_time_msb(unsigned int a);

c_fn static inline unsigned int constant_time_msb(unsigned int a) {
  return 0 - (a >> ((sizeof((a))) * 8 - 1));
}

c_proto void err_clear_last_constant_time(int clear);

c_proto int EVP_Digest(const void * data, size_t count, unsigned char * md, unsigned int * size, const EVP_MD * type, ENGINE * impl);

c_proto EVP_MD * EVP_MD_fetch(OSSL_LIB_CTX * ctx, const char * algorithm, const char * properties);

c_proto void EVP_MD_free(EVP_MD * md);

c_proto extern HMAC_CTX * HMAC_CTX_new(void);

c_proto extern void HMAC_CTX_free(HMAC_CTX * ctx);

c_proto extern int HMAC_Init_ex(HMAC_CTX * ctx, const void * key, int len, const EVP_MD * md, ENGINE * impl);

c_proto extern int HMAC_Update(HMAC_CTX * ctx, const unsigned char * data, size_t len);

c_proto extern int HMAC_Final(HMAC_CTX * ctx, unsigned char * md, unsigned int * len);

c_fwd struct sparse_array_st_BN_BLINDING;

c_typedef void (*sa_BN_BLINDING_leaffunc)(ossl_uintmax_t, BN_BLINDING *);

c_typedef void (*sa_BN_BLINDING_leaffunc_arg)(ossl_uintmax_t, BN_BLINDING *, void *);

c_pp "__attribute__((unused))"
c_fn static inline struct sparse_array_st_BN_BLINDING * ossl_sa_BN_BLINDING_new(void) {
  return (struct sparse_array_st_BN_BLINDING *)ossl_sa_new();
}

c_pp "__attribute__((unused))"
c_fn static inline void ossl_sa_BN_BLINDING_free(struct sparse_array_st_BN_BLINDING * sa) {
  ossl_sa_free((OPENSSL_SA *)sa);
}

c_pp "__attribute__((unused))"
c_fn static inline void ossl_sa_BN_BLINDING_free_leaves(struct sparse_array_st_BN_BLINDING * sa) {
  ossl_sa_free_leaves((OPENSSL_SA *)sa);
}

c_pp "__attribute__((unused))"
c_fn static inline size_t ossl_sa_BN_BLINDING_num(const struct sparse_array_st_BN_BLINDING * sa) {
  return ossl_sa_num((OPENSSL_SA *)sa);
}

c_pp "__attribute__((unused))"
c_fn static void ossl_sa_BN_BLINDING_doall_thunk(ossl_uintmax_t idx, void * leaf, void * arg) {
  sa_BN_BLINDING_leaffunc fn = *(sa_BN_BLINDING_leaffunc *)arg;
  (*fn)(idx, (BN_BLINDING *)leaf);
}

c_pp "__attribute__((unused))"
c_fn static inline void ossl_sa_BN_BLINDING_doall(const struct sparse_array_st_BN_BLINDING * sa, void (*leaf)(ossl_uintmax_t, BN_BLINDING *)) {
  ossl_sa_doall_arg((OPENSSL_SA *)sa, ossl_sa_BN_BLINDING_doall_thunk, &leaf);
}

c_struct ossl_sa_BN_BLINDING_doall_thunk {
  sa_BN_BLINDING_leaffunc_arg fn;
  void * arg;
};

c_pp "__attribute__((unused))"
c_fn static void ossl_sa_BN_BLINDING_doall_arg_thunk(ossl_uintmax_t idx, void * leaf, void * arg) {
  struct ossl_sa_BN_BLINDING_doall_thunk * t = arg;
  (*t->fn)(idx, (BN_BLINDING *)leaf, t->arg);
}

c_pp "__attribute__((unused))"
c_fn static inline void ossl_sa_BN_BLINDING_doall_arg(const struct sparse_array_st_BN_BLINDING * sa, void (*leaf)(ossl_uintmax_t, BN_BLINDING *, void *), void * arg) {
  struct ossl_sa_BN_BLINDING_doall_thunk t;
  t.fn = leaf;
  t.arg = arg;
  ossl_sa_doall_arg((OPENSSL_SA *)sa, ossl_sa_BN_BLINDING_doall_arg_thunk, &t);
}

c_pp "__attribute__((unused))"
c_fn static inline BN_BLINDING * ossl_sa_BN_BLINDING_get(const struct sparse_array_st_BN_BLINDING * sa, ossl_uintmax_t n) {
  return (BN_BLINDING *)ossl_sa_get((OPENSSL_SA *)sa, n);
}

c_pp "__attribute__((unused))"
c_fn static inline int ossl_sa_BN_BLINDING_set(struct sparse_array_st_BN_BLINDING * sa, ossl_uintmax_t n, BN_BLINDING * val) {
  return ossl_sa_set((OPENSSL_SA *)sa, n, (void *)val);
}

c_fwd struct sparse_array_st_BN_BLINDING;

c_proto static int rsa_ossl_public_encrypt(int flen, const unsigned char * from, unsigned char * to, RSA * rsa, int padding);

c_proto static int rsa_ossl_private_encrypt(int flen, const unsigned char * from, unsigned char * to, RSA * rsa, int padding);

c_proto static int rsa_ossl_public_decrypt(int flen, const unsigned char * from, unsigned char * to, RSA * rsa, int padding);

c_proto static int rsa_ossl_private_decrypt(int flen, const unsigned char * from, unsigned char * to, RSA * rsa, int padding);

c_proto static int rsa_ossl_mod_exp(BIGNUM * r0, const BIGNUM * i, RSA * rsa, BN_CTX * ctx);

c_proto static int rsa_ossl_init(RSA * rsa);

c_proto static int rsa_ossl_finish(RSA * rsa);

c_global static const RSA_METHOD rsa_pkcs1_ossl_meth = {
  "OpenSSL PKCS#1 RSA", rsa_ossl_public_encrypt, rsa_ossl_public_decrypt, rsa_ossl_private_encrypt, rsa_ossl_private_decrypt, rsa_ossl_mod_exp, BN_mod_exp_mont, rsa_ossl_init,
  rsa_ossl_finish, 1024, ((void *)0), 0, 0, ((void *)0), ((void *)0)
};

c_global static const RSA_METHOD * default_RSA_meth = &rsa_pkcs1_ossl_meth;

c_fn void RSA_set_default_method(const RSA_METHOD * meth) {
  default_RSA_meth = meth;
}

c_fn const RSA_METHOD * RSA_get_default_method(void) {
  return default_RSA_meth;
}

c_fn const RSA_METHOD * RSA_PKCS1_OpenSSL(void) {
  return &rsa_pkcs1_ossl_meth;
}

c_fn const RSA_METHOD * RSA_null_method(void) {
  return ((void *)0);
}

c_fn static int rsa_ossl_public_encrypt(int flen, const unsigned char * from, unsigned char * to, RSA * rsa, int padding) {
  BIGNUM * f;
  BIGNUM * ret;
  int i;
  int num = 0;
  int r = -1;
  unsigned char * buf = ((void *)0);
  BN_CTX * ctx = ((void *)0);
  if (BN_num_bits(rsa->n) > 16384) {
    (ERR_new(), ERR_set_debug("crypto/rsa/rsa_ossl.c", 115, __func__), ERR_set_error)((4), (105), ((void *)0));
    return -1;
  }
  if (BN_ucmp(rsa->n, rsa->e) <= 0) {
    (ERR_new(), ERR_set_debug("crypto/rsa/rsa_ossl.c", 120, __func__), ERR_set_error)((4), (101), ((void *)0));
    return -1;
  }
  if (BN_num_bits(rsa->n) > 3072) {
    if (BN_num_bits(rsa->e) > 64) {
      (ERR_new(), ERR_set_debug("crypto/rsa/rsa_ossl.c", 127, __func__), ERR_set_error)((4), (101), ((void *)0));
      return -1;
    }
  }
  if ((ctx = BN_CTX_new_ex(rsa->libctx)) == ((void *)0))
    goto err;
  BN_CTX_start(ctx);
  f = BN_CTX_get(ctx);
  ret = BN_CTX_get(ctx);
  num = ((BN_num_bits(rsa->n) + 7) / 8);
  buf = CRYPTO_malloc(num, "crypto/rsa/rsa_ossl.c", 138);
  if (ret == ((void *)0) || buf == ((void *)0))
    goto err;
  switch (padding) {
  case 1:
    i = ossl_rsa_padding_add_PKCS1_type_2_ex(rsa->libctx, buf, num, from, flen);
  break;
  case 4:
    i = ossl_rsa_padding_add_PKCS1_OAEP_mgf1_ex(rsa->libctx, buf, num, from, flen, ((void *)0), 0, ((void *)0), ((void *)0));
  break;
  case 3:
    i = RSA_padding_add_none(buf, num, from, flen);
  break;
  default:
    (ERR_new(), ERR_set_debug("crypto/rsa/rsa_ossl.c", 156, __func__), ERR_set_error)((4), (118), ((void *)0));
  goto err;
  }
  if (i <= 0)
    goto err;
  if (BN_bin2bn(buf, num, f) == ((void *)0))
    goto err;
  {
    if (BN_ucmp(f, rsa->n) >= 0) {
      (ERR_new(), ERR_set_debug("crypto/rsa/rsa_ossl.c", 199, __func__), ERR_set_error)((4), (132), ((void *)0));
      goto err;
    }
  }
  if (rsa->flags & 2)
    if (!BN_MONT_CTX_set_locked(&rsa->_method_mod_n, rsa->lock, rsa->n, ctx))
      goto err;
  if (!rsa->meth->bn_mod_exp(ret, f, rsa->e, rsa->n, ctx, rsa->_method_mod_n))
    goto err;
  r = BN_bn2binpad(ret, to, num);
  err:
  BN_CTX_end(ctx);
  BN_CTX_free(ctx);
  CRYPTO_clear_free(buf, num, "crypto/rsa/rsa_ossl.c", 221);
  return r;
}

c_fn static uintptr_t get_unique_thread_id(void) {
  return (uintptr_t)CRYPTO_THREAD_get_current_id();
}

c_fn static void free_bn_blinding(ossl_uintmax_t idx, BN_BLINDING * b, void * arg) {
  BN_BLINDING_free(b);
}

c_fn void ossl_rsa_free_blinding(RSA * rsa) {
  struct sparse_array_st_BN_BLINDING * blindings = rsa->blindings_sa;
  ossl_sa_BN_BLINDING_doall_arg(blindings, free_bn_blinding, ((void *)0));
  ossl_sa_BN_BLINDING_free(blindings);
}

c_fn void * ossl_rsa_alloc_blinding(void) {
  return ossl_sa_BN_BLINDING_new();
}

c_fn static BN_BLINDING * ossl_rsa_get_thread_bn_blinding(RSA * rsa) {
  struct sparse_array_st_BN_BLINDING * blindings = rsa->blindings_sa;
  uintptr_t tid = get_unique_thread_id();
  return ossl_sa_BN_BLINDING_get(blindings, tid);
}

c_fn static int ossl_rsa_set_thread_bn_blinding(RSA * rsa, BN_BLINDING * b) {
  struct sparse_array_st_BN_BLINDING * blindings = rsa->blindings_sa;
  uintptr_t tid = get_unique_thread_id();
  return ossl_sa_BN_BLINDING_set(blindings, tid, b);
}

c_fn static BN_BLINDING * rsa_get_blinding(RSA * rsa, BN_CTX * ctx) {
  BN_BLINDING * ret;
  if (!CRYPTO_THREAD_read_lock(rsa->lock))
    return ((void *)0);
  ret = ossl_rsa_get_thread_bn_blinding(rsa);
  CRYPTO_THREAD_unlock(rsa->lock);
  if (ret == ((void *)0)) {
    ret = RSA_setup_blinding(rsa, ctx);
    if (!CRYPTO_THREAD_write_lock(rsa->lock)) {
      BN_BLINDING_free(ret);
      ret = ((void *)0);
    } else {
      if (!ossl_rsa_set_thread_bn_blinding(rsa, ret)) {
        BN_BLINDING_free(ret);
        ret = ((void *)0);
      }
      CRYPTO_THREAD_unlock(rsa->lock);
    }
  }
  return ret;
}

c_fn static int rsa_blinding_convert(BN_BLINDING * b, BIGNUM * f, BN_CTX * ctx) {
  return BN_BLINDING_convert_ex(f, ((void *)0), b, ctx);
}

c_fn static int rsa_blinding_invert(BN_BLINDING * b, BIGNUM * f, BN_CTX * ctx) {
  BN_set_flags(f, 4);
  return BN_BLINDING_invert_ex(f, ((void *)0), b, ctx);
}

c_fn static int rsa_ossl_private_encrypt(int flen, const unsigned char * from, unsigned char * to, RSA * rsa, int padding) {
  BIGNUM * f;
  BIGNUM * ret;
  BIGNUM * res;
  int i;
  int num = 0;
  int r = -1;
  unsigned char * buf = ((void *)0);
  BN_CTX * ctx = ((void *)0);
  BN_BLINDING * blinding = ((void *)0);
  if ((ctx = BN_CTX_new_ex(rsa->libctx)) == ((void *)0))
    goto err;
  BN_CTX_start(ctx);
  f = BN_CTX_get(ctx);
  ret = BN_CTX_get(ctx);
  num = ((BN_num_bits(rsa->n) + 7) / 8);
  buf = CRYPTO_malloc(num, "crypto/rsa/rsa_ossl.c", 344);
  if (ret == ((void *)0) || buf == ((void *)0))
    goto err;
  switch (padding) {
  case 1:
    i = RSA_padding_add_PKCS1_type_1(buf, num, from, flen);
  break;
  case 5:
    i = RSA_padding_add_X931(buf, num, from, flen);
  break;
  case 3:
    i = RSA_padding_add_none(buf, num, from, flen);
  break;
  default:
    (ERR_new(), ERR_set_debug("crypto/rsa/rsa_ossl.c", 359, __func__), ERR_set_error)((4), (118), ((void *)0));
  goto err;
  }
  if (i <= 0)
    goto err;
  if (BN_bin2bn(buf, num, f) == ((void *)0))
    goto err;
  if (BN_ucmp(f, rsa->n) >= 0) {
    (ERR_new(), ERR_set_debug("crypto/rsa/rsa_ossl.c", 370, __func__), ERR_set_error)((4), (132), ((void *)0));
    goto err;
  }
  if (rsa->flags & 2)
    if (!BN_MONT_CTX_set_locked(&rsa->_method_mod_n, rsa->lock, rsa->n, ctx))
      goto err;
  if (!(rsa->flags & 128)) {
    blinding = rsa_get_blinding(rsa, ctx);
    if (blinding == ((void *)0)) {
      (ERR_new(), ERR_set_debug("crypto/rsa/rsa_ossl.c", 382, __func__), ERR_set_error)((4), ((259 | ((1 << 18L) | (2 << 18L)))), ((void *)0));
      goto err;
    }
    if (!rsa_blinding_convert(blinding, f, ctx))
      goto err;
  }
  if ((rsa->flags & 32) || (rsa->version == 1) || ((rsa->p != ((void *)0)) && (rsa->q != ((void *)0)) && (rsa->dmp1 != ((void *)0)) && (rsa->dmq1 != ((void *)0)) && (rsa->iqmp != ((void *)0)))) {
    if (!rsa->meth->rsa_mod_exp(ret, f, rsa, ctx))
      goto err;
  } else {
    BIGNUM * d = BN_new();
    if (d == ((void *)0)) {
      (ERR_new(), ERR_set_debug("crypto/rsa/rsa_ossl.c", 396, __func__), ERR_set_error)((4), ((3 | (2 << 18L))), ((void *)0));
      goto err;
    }
    if (rsa->d == ((void *)0)) {
      (ERR_new(), ERR_set_debug("crypto/rsa/rsa_ossl.c", 400, __func__), ERR_set_error)((4), (179), ((void *)0));
      BN_free(d);
      goto err;
    }
    BN_with_flags(d, rsa->d, 4);
    if (!rsa->meth->bn_mod_exp(ret, f, d, rsa->n, ctx, rsa->_method_mod_n)) {
      BN_free(d);
      goto err;
    }
    BN_free(d);
  }
  if (blinding)
    if (!rsa_blinding_invert(blinding, ret, ctx))
      goto err;
  if (padding == 5) {
    if (!BN_sub(f, rsa->n, ret))
      goto err;
    if (BN_cmp(ret, f) > 0)
      res = f;
    else
      res = ret;
  } else {
    res = ret;
  }
  r = BN_bn2binpad(res, to, num);
  err:
  BN_CTX_end(ctx);
  BN_CTX_free(ctx);
  CRYPTO_clear_free(buf, num, "crypto/rsa/rsa_ossl.c", 438);
  return r;
}

c_fn static int derive_kdk(int flen, const unsigned char * from, RSA * rsa, unsigned char * buf, int num, unsigned char * kdk) {
  int ret = 0;
  HMAC_CTX * hmac = ((void *)0);
  EVP_MD * md = ((void *)0);
  unsigned int md_len = 32;
  unsigned char d_hash[32] = { 0 };
  BIGNUM * d = BN_new();
  if (d == ((void *)0)) {
    (ERR_new(), ERR_set_debug("crypto/rsa/rsa_ossl.c", 457, __func__), ERR_set_error)((4), ((15 | (2 << 18L))), ((void *)0));
    goto err;
  }
  if (rsa->d == ((void *)0)) {
    (ERR_new(), ERR_set_debug("crypto/rsa/rsa_ossl.c", 461, __func__), ERR_set_error)((4), (179), ((void *)0));
    BN_free(d);
    goto err;
  }
  BN_with_flags(d, rsa->d, 4);
  if (BN_bn2binpad(d, buf, num) < 0) {
    (ERR_new(), ERR_set_debug("crypto/rsa/rsa_ossl.c", 467, __func__), ERR_set_error)((4), ((259 | ((1 << 18L) | (2 << 18L)))), ((void *)0));
    BN_free(d);
    goto err;
  }
  BN_free(d);
  md = EVP_MD_fetch(rsa->libctx, "sha256", ((void *)0));
  if (md == ((void *)0)) {
    (ERR_new(), ERR_set_debug("crypto/rsa/rsa_ossl.c", 482, __func__), ERR_set_error)((4), ((269 | (2 << 18L))), ((void *)0));
    goto err;
  }
  if (EVP_Digest(buf, num, d_hash, ((void *)0), md, ((void *)0)) <= 0) {
    (ERR_new(), ERR_set_debug("crypto/rsa/rsa_ossl.c", 487, __func__), ERR_set_error)((4), ((259 | ((1 << 18L) | (2 << 18L)))), ((void *)0));
    goto err;
  }
  hmac = HMAC_CTX_new();
  if (hmac == ((void *)0)) {
    (ERR_new(), ERR_set_debug("crypto/rsa/rsa_ossl.c", 493, __func__), ERR_set_error)((4), ((15 | (2 << 18L))), ((void *)0));
    goto err;
  }
  if (HMAC_Init_ex(hmac, d_hash, (sizeof((d_hash))), md, ((void *)0)) <= 0) {
    (ERR_new(), ERR_set_debug("crypto/rsa/rsa_ossl.c", 498, __func__), ERR_set_error)((4), ((259 | ((1 << 18L) | (2 << 18L)))), ((void *)0));
    goto err;
  }
  if (flen < num) {
    memset(buf, 0, num - flen);
    if (HMAC_Update(hmac, buf, num - flen) <= 0) {
      (ERR_new(), ERR_set_debug("crypto/rsa/rsa_ossl.c", 505, __func__), ERR_set_error)((4), ((259 | ((1 << 18L) | (2 << 18L)))), ((void *)0));
      goto err;
    }
  }
  if (HMAC_Update(hmac, from, flen) <= 0) {
    (ERR_new(), ERR_set_debug("crypto/rsa/rsa_ossl.c", 510, __func__), ERR_set_error)((4), ((259 | ((1 << 18L) | (2 << 18L)))), ((void *)0));
    goto err;
  }
  md_len = 32;
  if (HMAC_Final(hmac, kdk, &md_len) <= 0) {
    (ERR_new(), ERR_set_debug("crypto/rsa/rsa_ossl.c", 516, __func__), ERR_set_error)((4), ((259 | ((1 << 18L) | (2 << 18L)))), ((void *)0));
    goto err;
  }
  ret = 1;
  err:
  HMAC_CTX_free(hmac);
  EVP_MD_free(md);
  return ret;
}

c_fn static int rsa_ossl_private_decrypt(int flen, const unsigned char * from, unsigned char * to, RSA * rsa, int padding) {
  BIGNUM * f;
  BIGNUM * ret;
  int j;
  int num = 0;
  int r = -1;
  unsigned char * buf = ((void *)0);
  unsigned char kdk[32] = { 0 };
  BN_CTX * ctx = ((void *)0);
  BN_BLINDING * blinding = ((void *)0);
  if ((rsa->flags & 32) && (padding == 1))
    padding = 8;
  if ((ctx = BN_CTX_new_ex(rsa->libctx)) == ((void *)0))
    goto err;
  BN_CTX_start(ctx);
  f = BN_CTX_get(ctx);
  ret = BN_CTX_get(ctx);
  if (ret == ((void *)0)) {
    (ERR_new(), ERR_set_debug("crypto/rsa/rsa_ossl.c", 549, __func__), ERR_set_error)((4), ((3 | (2 << 18L))), ((void *)0));
    goto err;
  }
  num = ((BN_num_bits(rsa->n) + 7) / 8);
  buf = CRYPTO_malloc(num, "crypto/rsa/rsa_ossl.c", 553);
  if (buf == ((void *)0))
    goto err;
  if (flen > num) {
    (ERR_new(), ERR_set_debug("crypto/rsa/rsa_ossl.c", 562, __func__), ERR_set_error)((4), (108), ((void *)0));
    goto err;
  }
  if (flen < 1) {
    (ERR_new(), ERR_set_debug("crypto/rsa/rsa_ossl.c", 567, __func__), ERR_set_error)((4), (111), ((void *)0));
    goto err;
  }
  if (BN_bin2bn(from, (int)flen, f) == ((void *)0))
    goto err;
  {
    if (BN_ucmp(f, rsa->n) >= 0) {
      (ERR_new(), ERR_set_debug("crypto/rsa/rsa_ossl.c", 606, __func__), ERR_set_error)((4), (132), ((void *)0));
      goto err;
    }
  }
  if (rsa->flags & 2)
    if (!BN_MONT_CTX_set_locked(&rsa->_method_mod_n, rsa->lock, rsa->n, ctx))
      goto err;
  if (!(rsa->flags & 128)) {
    blinding = rsa_get_blinding(rsa, ctx);
    if (blinding == ((void *)0)) {
      (ERR_new(), ERR_set_debug("crypto/rsa/rsa_ossl.c", 618, __func__), ERR_set_error)((4), ((259 | ((1 << 18L) | (2 << 18L)))), ((void *)0));
      goto err;
    }
    if (!rsa_blinding_convert(blinding, f, ctx))
      goto err;
  }
  if ((rsa->flags & 32) || (rsa->version == 1) || ((rsa->p != ((void *)0)) && (rsa->q != ((void *)0)) && (rsa->dmp1 != ((void *)0)) && (rsa->dmq1 != ((void *)0)) && (rsa->iqmp != ((void *)0)))) {
    if (!rsa->meth->rsa_mod_exp(ret, f, rsa, ctx))
      goto err;
  } else {
    BIGNUM * d = BN_new();
    if (d == ((void *)0)) {
      (ERR_new(), ERR_set_debug("crypto/rsa/rsa_ossl.c", 633, __func__), ERR_set_error)((4), ((3 | (2 << 18L))), ((void *)0));
      goto err;
    }
    if (rsa->d == ((void *)0)) {
      (ERR_new(), ERR_set_debug("crypto/rsa/rsa_ossl.c", 637, __func__), ERR_set_error)((4), (179), ((void *)0));
      BN_free(d);
      goto err;
    }
    BN_with_flags(d, rsa->d, 4);
    if (!rsa->meth->bn_mod_exp(ret, f, d, rsa->n, ctx, rsa->_method_mod_n)) {
      BN_free(d);
      goto err;
    }
    BN_free(d);
  }
  if (blinding)
    if (!rsa_blinding_invert(blinding, ret, ctx))
      goto err;
  if (padding == 1) {
    if (derive_kdk(flen, from, rsa, buf, num, kdk) == 0)
      goto err;
  }
  j = BN_bn2binpad(ret, buf, num);
  if (j < 0)
    goto err;
  switch (padding) {
  case 8:
    r = RSA_padding_check_PKCS1_type_2(to, num, buf, j, num);
  break;
  case 1:
    r = ossl_rsa_padding_check_PKCS1_type_2(rsa->libctx, to, num, buf, j, num, kdk);
  break;
  case 4:
    r = RSA_padding_check_PKCS1_OAEP(to, num, buf, j, num, ((void *)0), 0);
  break;
  case 3:
    memcpy(to, buf, (r = j));
  break;
  default:
    (ERR_new(), ERR_set_debug("crypto/rsa/rsa_ossl.c", 682, __func__), ERR_set_error)((4), (118), ((void *)0));
  goto err;
  }
  (ERR_new(), ERR_set_debug("crypto/rsa/rsa_ossl.c", 691, __func__), ERR_set_error)((4), (114), ((void *)0));
  err_clear_last_constant_time(1 & ~constant_time_msb(r));
  err:
  BN_CTX_end(ctx);
  BN_CTX_free(ctx);
  CRYPTO_clear_free(buf, num, "crypto/rsa/rsa_ossl.c", 698);
  return r;
}

c_fn static int rsa_ossl_public_decrypt(int flen, const unsigned char * from, unsigned char * to, RSA * rsa, int padding) {
  BIGNUM * f;
  BIGNUM * ret;
  int i;
  int num = 0;
  int r = -1;
  unsigned char * buf = ((void *)0);
  BN_CTX * ctx = ((void *)0);
  if (BN_num_bits(rsa->n) > 16384) {
    (ERR_new(), ERR_set_debug("crypto/rsa/rsa_ossl.c", 712, __func__), ERR_set_error)((4), (105), ((void *)0));
    return -1;
  }
  if (BN_ucmp(rsa->n, rsa->e) <= 0) {
    (ERR_new(), ERR_set_debug("crypto/rsa/rsa_ossl.c", 717, __func__), ERR_set_error)((4), (101), ((void *)0));
    return -1;
  }
  if (BN_num_bits(rsa->n) > 3072) {
    if (BN_num_bits(rsa->e) > 64) {
      (ERR_new(), ERR_set_debug("crypto/rsa/rsa_ossl.c", 724, __func__), ERR_set_error)((4), (101), ((void *)0));
      return -1;
    }
  }
  if ((ctx = BN_CTX_new_ex(rsa->libctx)) == ((void *)0))
    goto err;
  BN_CTX_start(ctx);
  f = BN_CTX_get(ctx);
  ret = BN_CTX_get(ctx);
  if (ret == ((void *)0)) {
    (ERR_new(), ERR_set_debug("crypto/rsa/rsa_ossl.c", 735, __func__), ERR_set_error)((4), ((3 | (2 << 18L))), ((void *)0));
    goto err;
  }
  num = ((BN_num_bits(rsa->n) + 7) / 8);
  buf = CRYPTO_malloc(num, "crypto/rsa/rsa_ossl.c", 739);
  if (buf == ((void *)0))
    goto err;
  if (flen > num) {
    (ERR_new(), ERR_set_debug("crypto/rsa/rsa_ossl.c", 748, __func__), ERR_set_error)((4), (108), ((void *)0));
    goto err;
  }
  if (BN_bin2bn(from, flen, f) == ((void *)0))
    goto err;
  if (BN_ucmp(f, rsa->n) >= 0) {
    (ERR_new(), ERR_set_debug("crypto/rsa/rsa_ossl.c", 756, __func__), ERR_set_error)((4), (132), ((void *)0));
    goto err;
  }
  if (rsa->flags & 2)
    if (!BN_MONT_CTX_set_locked(&rsa->_method_mod_n, rsa->lock, rsa->n, ctx))
      goto err;
  if (!rsa->meth->bn_mod_exp(ret, f, rsa->e, rsa->n, ctx, rsa->_method_mod_n))
    goto err;
  if ((padding == 5) && ((bn_get_words(ret)[0] & 15) != 12))
    if (!BN_sub(ret, rsa->n, ret))
      goto err;
  i = BN_bn2binpad(ret, buf, num);
  if (i < 0)
    goto err;
  switch (padding) {
  case 1:
    r = RSA_padding_check_PKCS1_type_1(to, num, buf, i, num);
  break;
  case 5:
    r = RSA_padding_check_X931(to, num, buf, i, num);
  break;
  case 3:
    memcpy(to, buf, (r = i));
  break;
  default:
    (ERR_new(), ERR_set_debug("crypto/rsa/rsa_ossl.c", 789, __func__), ERR_set_error)((4), (118), ((void *)0));
  goto err;
  }
  if (r < 0)
    (ERR_new(), ERR_set_debug("crypto/rsa/rsa_ossl.c", 793, __func__), ERR_set_error)((4), (114), ((void *)0));
  err:
  BN_CTX_end(ctx);
  BN_CTX_free(ctx);
  CRYPTO_clear_free(buf, num, "crypto/rsa/rsa_ossl.c", 798);
  return r;
}

c_fn static int rsa_ossl_mod_exp(BIGNUM * r0, const BIGNUM * I, RSA * rsa, BN_CTX * ctx) {
  BIGNUM * r1;
  BIGNUM * m1;
  BIGNUM * vrfy;
  int ret = 0;
  int smooth = 0;
  BIGNUM * r2;
  BIGNUM * m[3];
  int i;
  int ex_primes = 0;
  RSA_PRIME_INFO * pinfo;
  BN_CTX_start(ctx);
  r1 = BN_CTX_get(ctx);
  r2 = BN_CTX_get(ctx);
  m1 = BN_CTX_get(ctx);
  vrfy = BN_CTX_get(ctx);
  if (vrfy == ((void *)0))
    goto err;
  if (rsa->version == 1 && ((ex_primes = sk_RSA_PRIME_INFO_num(rsa->prime_infos)) <= 0 || ex_primes > 5 - 2))
    goto err;
  if (rsa->flags & 4) {
    BIGNUM * factor = BN_new();
    if (factor == ((void *)0))
      goto err;
    if (!(BN_with_flags(factor, rsa->p, 4), BN_MONT_CTX_set_locked(&rsa->_method_mod_p, rsa->lock, factor, ctx)) || !(BN_with_flags(factor, rsa->q, 4), BN_MONT_CTX_set_locked(&rsa->_method_mod_q, rsa->lock, factor, ctx))) {
      BN_free(factor);
      goto err;
    }
    for (i = 0; i < ex_primes; i++) {
      pinfo = sk_RSA_PRIME_INFO_value(rsa->prime_infos, i);
      BN_with_flags(factor, pinfo->r, 4);
      if (!BN_MONT_CTX_set_locked(&pinfo->m, rsa->lock, factor, ctx)) {
        BN_free(factor);
        goto err;
      }
    }
    BN_free(factor);
    smooth = (rsa->meth->bn_mod_exp == BN_mod_exp_mont) && (ex_primes == 0) && (BN_num_bits(rsa->q) == BN_num_bits(rsa->p));
  }
  if (rsa->flags & 2)
    if (!BN_MONT_CTX_set_locked(&rsa->_method_mod_n, rsa->lock, rsa->n, ctx))
      goto err;
  if (smooth) {
    if (!bn_from_mont_fixed_top(m1, I, rsa->_method_mod_q, ctx) || !bn_to_mont_fixed_top(m1, m1, rsa->_method_mod_q, ctx) || !bn_from_mont_fixed_top(r1, I, rsa->_method_mod_p, ctx) || !bn_to_mont_fixed_top(r1, r1, rsa->_method_mod_p, ctx) || !BN_mod_exp_mont_consttime_x2(m1, m1, rsa->dmq1, rsa->q, rsa->_method_mod_q, r1, r1, rsa->dmp1, rsa->p, rsa->_method_mod_p, ctx) || !bn_mod_sub_fixed_top(r1, r1, m1, rsa->p) || !bn_to_mont_fixed_top(r1, r1, rsa->_method_mod_p, ctx) || !bn_mul_mont_fixed_top(r1, r1, rsa->iqmp, rsa->_method_mod_p, ctx) || !bn_mul_fixed_top(r0, r1, rsa->q, ctx) || !bn_mod_add_fixed_top(r0, r0, m1, rsa->n))
      goto err;
    goto tail;
  }
  {
    BIGNUM * c = BN_new();
    if (c == ((void *)0))
      goto err;
    BN_with_flags(c, I, 4);
    if (!BN_div(((void *)0), (r1), (c), (rsa->q), (ctx))) {
      BN_free(c);
      goto err;
    }
    {
      BIGNUM * dmq1 = BN_new();
      if (dmq1 == ((void *)0)) {
        BN_free(c);
        goto err;
      }
      BN_with_flags(dmq1, rsa->dmq1, 4);
      if (!rsa->meth->bn_mod_exp(m1, r1, dmq1, rsa->q, ctx, rsa->_method_mod_q)) {
        BN_free(c);
        BN_free(dmq1);
        goto err;
      }
      BN_free(dmq1);
    }
    if (!BN_div(((void *)0), (r1), (c), (rsa->p), (ctx))) {
      BN_free(c);
      goto err;
    }
    BN_free(c);
  }
  {
    BIGNUM * dmp1 = BN_new();
    if (dmp1 == ((void *)0))
      goto err;
    BN_with_flags(dmp1, rsa->dmp1, 4);
    if (!rsa->meth->bn_mod_exp(r0, r1, dmp1, rsa->p, ctx, rsa->_method_mod_p)) {
      BN_free(dmp1);
      goto err;
    }
    BN_free(dmp1);
  }
  if (ex_primes > 0) {
    BIGNUM * di = BN_new();
    BIGNUM * cc = BN_new();
    if (cc == ((void *)0) || di == ((void *)0)) {
      BN_free(cc);
      BN_free(di);
      goto err;
    }
    for (i = 0; i < ex_primes; i++) {
      if ((m[i] = BN_CTX_get(ctx)) == ((void *)0)) {
        BN_free(cc);
        BN_free(di);
        goto err;
      }
      pinfo = sk_RSA_PRIME_INFO_value(rsa->prime_infos, i);
      BN_with_flags(cc, I, 4);
      BN_with_flags(di, pinfo->d, 4);
      if (!BN_div(((void *)0), (r1), (cc), (pinfo->r), (ctx))) {
        BN_free(cc);
        BN_free(di);
        goto err;
      }
      if (!rsa->meth->bn_mod_exp(m[i], r1, di, pinfo->r, ctx, pinfo->m)) {
        BN_free(cc);
        BN_free(di);
        goto err;
      }
    }
    BN_free(cc);
    BN_free(di);
  }
  if (!BN_sub(r0, r0, m1))
    goto err;
  if (BN_is_negative(r0))
    if (!BN_add(r0, r0, rsa->p))
      goto err;
  if (!BN_mul(r1, r0, rsa->iqmp, ctx))
    goto err;
  {
    BIGNUM * pr1 = BN_new();
    if (pr1 == ((void *)0))
      goto err;
    BN_with_flags(pr1, r1, 4);
    if (!BN_div(((void *)0), (r0), (pr1), (rsa->p), (ctx))) {
      BN_free(pr1);
      goto err;
    }
    BN_free(pr1);
  }
  if (BN_is_negative(r0))
    if (!BN_add(r0, r0, rsa->p))
      goto err;
  if (!BN_mul(r1, r0, rsa->q, ctx))
    goto err;
  if (!BN_add(r0, r1, m1))
    goto err;
  if (ex_primes > 0) {
    BIGNUM * pr2 = BN_new();
    if (pr2 == ((void *)0))
      goto err;
    for (i = 0; i < ex_primes; i++) {
      pinfo = sk_RSA_PRIME_INFO_value(rsa->prime_infos, i);
      if (!BN_sub(r1, m[i], r0)) {
        BN_free(pr2);
        goto err;
      }
      if (!BN_mul(r2, r1, pinfo->t, ctx)) {
        BN_free(pr2);
        goto err;
      }
      BN_with_flags(pr2, r2, 4);
      if (!BN_div(((void *)0), (r1), (pr2), (pinfo->r), (ctx))) {
        BN_free(pr2);
        goto err;
      }
      if (BN_is_negative(r1))
        if (!BN_add(r1, r1, pinfo->r)) {
          BN_free(pr2);
          goto err;
        }
      if (!BN_mul(r1, r1, pinfo->pp, ctx)) {
        BN_free(pr2);
        goto err;
      }
      if (!BN_add(r0, r0, r1)) {
        BN_free(pr2);
        goto err;
      }
    }
    BN_free(pr2);
  }
  tail:
  if (rsa->e && rsa->n) {
    if (rsa->meth->bn_mod_exp == BN_mod_exp_mont) {
      if (!BN_mod_exp_mont(vrfy, r0, rsa->e, rsa->n, ctx, rsa->_method_mod_n))
        goto err;
    } else {
      bn_correct_top(r0);
      if (!rsa->meth->bn_mod_exp(vrfy, r0, rsa->e, rsa->n, ctx, rsa->_method_mod_n))
        goto err;
    }
    if (!BN_sub(vrfy, vrfy, I))
      goto err;
    if (BN_is_zero(vrfy)) {
      bn_correct_top(r0);
      ret = 1;
      goto err;
    }
    if (!BN_div(((void *)0), (vrfy), (vrfy), (rsa->n), (ctx)))
      goto err;
    if (BN_is_negative(vrfy))
      if (!BN_add(vrfy, vrfy, rsa->n))
        goto err;
    if (!BN_is_zero(vrfy)) {
      BIGNUM * d = BN_new();
      if (d == ((void *)0))
        goto err;
      BN_with_flags(d, rsa->d, 4);
      if (!rsa->meth->bn_mod_exp(r0, I, d, rsa->n, ctx, rsa->_method_mod_n)) {
        BN_free(d);
        goto err;
      }
      BN_free(d);
    }
  }
  bn_correct_top(r0);
  ret = 1;
  err:
  BN_CTX_end(ctx);
  return ret;
}

c_fn static int rsa_ossl_init(RSA * rsa) {
  rsa->flags |= 2 | 4;
  return 1;
}

c_fn static int rsa_ossl_finish(RSA * rsa) {
  int i;
  RSA_PRIME_INFO * pinfo;
  for (i = 0; i < sk_RSA_PRIME_INFO_num(rsa->prime_infos); i++) {
    pinfo = sk_RSA_PRIME_INFO_value(rsa->prime_infos, i);
    BN_MONT_CTX_free(pinfo->m);
  }
  BN_MONT_CTX_free(rsa->_method_mod_n);
  BN_MONT_CTX_free(rsa->_method_mod_p);
  BN_MONT_CTX_free(rsa->_method_mod_q);
  return 1;
}

c_tu_end sourceTU

end OpenSSL.CryptoRsa.RsaOssl
