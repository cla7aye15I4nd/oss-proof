import C99.DSL

set_option maxRecDepth 2000000
set_option maxHeartbeats 0

namespace OpenSSL.CryptoSrp.SrpVfy

open C99

c_tu_begin sourceTU "crypto/srp/srp_vfy.c"


c_typedef unsigned long size_t;

c_pp "extern void * memmove(void *, const void *, size_t) __attribute__((nothrow, nonnull(1, 2)));"
c_proto extern void * memmove(void * __dest, const void * __src, size_t __n);

c_pp "extern int strcmp(const char *, const char *) __attribute__((nothrow, pure, nonnull(1, 2)));"
c_proto extern int strcmp(const char * __s1, const char * __s2);

c_pp "extern unsigned long strlen(const char *) __attribute__((nothrow, pure, nonnull(1)));"
c_proto extern unsigned long strlen(const char * __s);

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

c_proto void OPENSSL_sk_free(OPENSSL_STACK * arg0);

c_proto void OPENSSL_sk_pop_free(OPENSSL_STACK * st, OPENSSL_sk_freefunc func);

c_proto int OPENSSL_sk_insert(OPENSSL_STACK * sk, const void * data, int where);

c_proto int OPENSSL_sk_push(OPENSSL_STACK * st, const void * data);

c_typedef char * OPENSSL_STRING;

c_fwd struct ossl_provider_st;

c_typedef struct ossl_provider_st OSSL_PROVIDER;

c_fwd struct bio_st;

c_typedef struct bio_st BIO;

c_fwd struct bignum_st;

c_typedef struct bignum_st BIGNUM;

c_fwd struct bignum_ctx;

c_typedef struct bignum_ctx BN_CTX;

c_fwd struct evp_md_st;

c_typedef struct evp_md_st EVP_MD;

c_fwd struct evp_md_ctx_st;

c_typedef struct evp_md_ctx_st EVP_MD_CTX;

c_fwd struct evp_Encode_Ctx_st;

c_typedef struct evp_Encode_Ctx_st EVP_ENCODE_CTX;

c_fwd struct engine_st;

c_typedef struct engine_st ENGINE;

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

c_pp "void * CRYPTO_malloc(size_t, const char *, int) __attribute__((malloc));"
c_proto void * CRYPTO_malloc(size_t num, const char * file, int line);

c_pp "void * CRYPTO_zalloc(size_t, const char *, int) __attribute__((malloc));"
c_proto void * CRYPTO_zalloc(size_t num, const char * file, int line);

c_pp "void * CRYPTO_malloc_array(size_t, size_t, const char *, int) __attribute__((malloc));"
c_proto void * CRYPTO_malloc_array(size_t num, size_t size, const char * file, int line);

c_proto char * CRYPTO_strdup(const char * str, const char * file, int line);

c_proto void CRYPTO_free(void * ptr, const char * file, int line);

c_proto void CRYPTO_clear_free(void * ptr, size_t num, const char * file, int line);

c_fwd struct bio_method_st;

c_typedef struct bio_method_st BIO_METHOD;

c_proto const BIO_METHOD * BIO_s_file(void);

c_proto BIO * BIO_new(const BIO_METHOD * type);

c_proto long BIO_ctrl(BIO * bp, int cmd, long larg, void * parg);

c_proto void BIO_free_all(BIO * a);

c_proto BN_CTX * BN_CTX_new_ex(OSSL_LIB_CTX * ctx);

c_proto void BN_CTX_free(BN_CTX * c);

c_proto int BN_num_bits(const BIGNUM * a);

c_proto BIGNUM * BN_new(void);

c_proto void BN_clear_free(BIGNUM * a);

c_proto BIGNUM * BN_bin2bn(const unsigned char * s, int len, BIGNUM * ret);

c_proto int BN_bn2bin(const BIGNUM * a, unsigned char * to);

c_proto void BN_free(BIGNUM * a);

c_proto int BN_mod_exp(BIGNUM * r, const BIGNUM * a, const BIGNUM * p, const BIGNUM * m, BN_CTX * ctx);

c_proto BIGNUM * BN_dup(const BIGNUM * a);

c_fwd union lh_OPENSSL_STRING_dummy;

c_union lh_OPENSSL_STRING_dummy {
  void * d1;
  unsigned long d2;
  int d3;
};

c_struct lhash_st_OPENSSL_STRING {
  union lh_OPENSSL_STRING_dummy dummy;
};

c_proto void ERR_new(void);

c_proto void ERR_set_debug(const char * file, int line, const char * func);

c_proto void ERR_set_error(int lib, int reason, const char * fmt, ...);

c_typedef_fn void * OSSL_FUNC_digest_newctx_fn(void *);

c_typedef_fn int OSSL_FUNC_digest_init_fn(void *, const OSSL_PARAM *);

c_typedef_fn int OSSL_FUNC_digest_update_fn(void *, const unsigned char *, size_t);

c_typedef_fn int OSSL_FUNC_digest_final_fn(void *, unsigned char *, size_t *, size_t);

c_typedef_fn int OSSL_FUNC_digest_squeeze_fn(void *, unsigned char *, size_t *, size_t);

c_typedef_fn int OSSL_FUNC_digest_digest_fn(void *, const unsigned char *, size_t, unsigned char *, size_t *, size_t);

c_typedef_fn void OSSL_FUNC_digest_freectx_fn(void *);

c_typedef_fn void * OSSL_FUNC_digest_dupctx_fn(void *);

c_typedef_fn void OSSL_FUNC_digest_copyctx_fn(void *, void *);

c_typedef_fn int OSSL_FUNC_digest_get_params_fn(OSSL_PARAM *);

c_typedef_fn int OSSL_FUNC_digest_set_ctx_params_fn(void *, const OSSL_PARAM *);

c_typedef_fn int OSSL_FUNC_digest_get_ctx_params_fn(void *, OSSL_PARAM *);

c_typedef_fn const OSSL_PARAM * OSSL_FUNC_digest_gettable_params_fn(void *);

c_typedef_fn const OSSL_PARAM * OSSL_FUNC_digest_settable_ctx_params_fn(void *, void *);

c_typedef_fn const OSSL_PARAM * OSSL_FUNC_digest_gettable_ctx_params_fn(void *, void *);

c_typedef_fn int OSSL_FUNC_digest_serialize_fn(void *, unsigned char *, size_t *);

c_typedef_fn int OSSL_FUNC_digest_deserialize_fn(void *, const unsigned char *, size_t);

c_proto EVP_MD_CTX * EVP_MD_CTX_new(void);

c_proto void EVP_MD_CTX_free(EVP_MD_CTX * ctx);

c_proto int EVP_DigestInit_ex(EVP_MD_CTX * ctx, const EVP_MD * type, ENGINE * impl);

c_proto int EVP_DigestUpdate(EVP_MD_CTX * ctx, const void * d, size_t cnt);

c_proto int EVP_DigestFinal_ex(EVP_MD_CTX * ctx, unsigned char * md, unsigned int * s);

c_proto EVP_MD * EVP_MD_fetch(OSSL_LIB_CTX * ctx, const char * algorithm, const char * properties);

c_proto void EVP_MD_free(EVP_MD * md);

c_proto EVP_ENCODE_CTX * EVP_ENCODE_CTX_new(void);

c_proto void EVP_ENCODE_CTX_free(EVP_ENCODE_CTX * ctx);

c_proto void EVP_EncodeInit(EVP_ENCODE_CTX * ctx);

c_proto int EVP_EncodeUpdate(EVP_ENCODE_CTX * ctx, unsigned char * out, int * outl, const unsigned char * in, int inl);

c_proto void EVP_EncodeFinal(EVP_ENCODE_CTX * ctx, unsigned char * out, int * outl);

c_proto void EVP_DecodeInit(EVP_ENCODE_CTX * ctx);

c_proto int EVP_DecodeUpdate(EVP_ENCODE_CTX * ctx, unsigned char * out, int * outl, const unsigned char * in, int inl);

c_proto int EVP_DecodeFinal(EVP_ENCODE_CTX * ctx, unsigned char * out, int * outl);

c_typedef struct {
  _Atomic(int) val;
} CRYPTO_REF_COUNT;

c_struct evp_md_st {
  int type;
  int pkey_type;
  int md_size;
  unsigned long flags;
  int origin;
  int block_size;
  int name_id;
  char * type_name;
  const char * description;
  OSSL_PROVIDER * prov;
  CRYPTO_REF_COUNT refcnt;
  OSSL_FUNC_digest_newctx_fn * newctx;
  OSSL_FUNC_digest_init_fn * dinit;
  OSSL_FUNC_digest_update_fn * dupdate;
  OSSL_FUNC_digest_final_fn * dfinal;
  OSSL_FUNC_digest_squeeze_fn * dsqueeze;
  OSSL_FUNC_digest_digest_fn * digest;
  OSSL_FUNC_digest_freectx_fn * freectx;
  OSSL_FUNC_digest_copyctx_fn * copyctx;
  OSSL_FUNC_digest_dupctx_fn * dupctx;
  OSSL_FUNC_digest_get_params_fn * get_params;
  OSSL_FUNC_digest_set_ctx_params_fn * set_ctx_params;
  OSSL_FUNC_digest_get_ctx_params_fn * get_ctx_params;
  OSSL_FUNC_digest_gettable_params_fn * gettable_params;
  OSSL_FUNC_digest_settable_ctx_params_fn * settable_ctx_params;
  OSSL_FUNC_digest_gettable_ctx_params_fn * gettable_ctx_params;
  OSSL_FUNC_digest_serialize_fn * serialize;
  OSSL_FUNC_digest_deserialize_fn * deserialize;
};

c_proto void evp_encode_ctx_set_flags(EVP_ENCODE_CTX * ctx, unsigned int flags);

c_struct SRP_gN_cache_st {
  char * b64_bn;
  BIGNUM * bn;
};

c_typedef struct SRP_gN_cache_st SRP_gN_cache;

c_fwd struct stack_st_SRP_gN_cache;

c_typedef void (*sk_SRP_gN_cache_freefunc)(SRP_gN_cache *);

c_typedef SRP_gN_cache * (*sk_SRP_gN_cache_copyfunc)(const SRP_gN_cache *);

c_fn static inline void sk_SRP_gN_cache_freefunc_thunk(OPENSSL_sk_freefunc freefunc_arg, void * ptr) {
  sk_SRP_gN_cache_freefunc freefunc = (sk_SRP_gN_cache_freefunc)freefunc_arg;
  freefunc((SRP_gN_cache *)ptr);
}

c_fn static inline void * sk_SRP_gN_cache_copyfunc_thunk(OPENSSL_sk_copyfunc copyfunc_arg, const void * ptr) {
  sk_SRP_gN_cache_copyfunc copyfunc = (sk_SRP_gN_cache_copyfunc)copyfunc_arg;
  return (void *)copyfunc((const SRP_gN_cache *)ptr);
}

c_fn static inline int sk_SRP_gN_cache_cmpfunc_thunk(int (*cmp)(const void *, const void *), const void * a, const void * b) {
  int (*realcmp)(const SRP_gN_cache *const *, const SRP_gN_cache *const *) = (int (*)(const SRP_gN_cache *const *, const SRP_gN_cache *const *))(cmp);
  const SRP_gN_cache *const * at = (const SRP_gN_cache *const *)a;
  const SRP_gN_cache *const * bt = (const SRP_gN_cache *const *)b;
  return realcmp(at, bt);
}

c_pp "__attribute__((unused))"
c_fn static inline SRP_gN_cache * ossl_check_SRP_gN_cache_type(SRP_gN_cache * ptr) {
  return ptr;
}

c_pp "__attribute__((unused))"
c_fn static inline const OPENSSL_STACK * ossl_check_const_SRP_gN_cache_sk_type(const struct stack_st_SRP_gN_cache * sk) {
  return (const OPENSSL_STACK *)sk;
}

c_pp "__attribute__((unused))"
c_fn static inline OPENSSL_STACK * ossl_check_SRP_gN_cache_sk_type(struct stack_st_SRP_gN_cache * sk) {
  return (OPENSSL_STACK *)sk;
}

c_struct SRP_user_pwd_st {
  char * id;
  BIGNUM * s;
  BIGNUM * v;
  const BIGNUM * g;
  const BIGNUM * N;
  char * info;
};

c_typedef struct SRP_user_pwd_st SRP_user_pwd;

c_fwd struct stack_st_SRP_user_pwd;

c_typedef void (*sk_SRP_user_pwd_freefunc)(SRP_user_pwd *);

c_typedef SRP_user_pwd * (*sk_SRP_user_pwd_copyfunc)(const SRP_user_pwd *);

c_fn static inline void sk_SRP_user_pwd_freefunc_thunk(OPENSSL_sk_freefunc freefunc_arg, void * ptr) {
  sk_SRP_user_pwd_freefunc freefunc = (sk_SRP_user_pwd_freefunc)freefunc_arg;
  freefunc((SRP_user_pwd *)ptr);
}

c_fn static inline void * sk_SRP_user_pwd_copyfunc_thunk(OPENSSL_sk_copyfunc copyfunc_arg, const void * ptr) {
  sk_SRP_user_pwd_copyfunc copyfunc = (sk_SRP_user_pwd_copyfunc)copyfunc_arg;
  return (void *)copyfunc((const SRP_user_pwd *)ptr);
}

c_fn static inline int sk_SRP_user_pwd_cmpfunc_thunk(int (*cmp)(const void *, const void *), const void * a, const void * b) {
  int (*realcmp)(const SRP_user_pwd *const *, const SRP_user_pwd *const *) = (int (*)(const SRP_user_pwd *const *, const SRP_user_pwd *const *))(cmp);
  const SRP_user_pwd *const * at = (const SRP_user_pwd *const *)a;
  const SRP_user_pwd *const * bt = (const SRP_user_pwd *const *)b;
  return realcmp(at, bt);
}

c_pp "__attribute__((unused))"
c_fn static inline SRP_user_pwd * ossl_check_SRP_user_pwd_type(SRP_user_pwd * ptr) {
  return ptr;
}

c_pp "__attribute__((unused))"
c_fn static inline const OPENSSL_STACK * ossl_check_const_SRP_user_pwd_sk_type(const struct stack_st_SRP_user_pwd * sk) {
  return (const OPENSSL_STACK *)sk;
}

c_pp "__attribute__((unused))"
c_fn static inline OPENSSL_STACK * ossl_check_SRP_user_pwd_sk_type(struct stack_st_SRP_user_pwd * sk) {
  return (OPENSSL_STACK *)sk;
}

c_pp "__attribute__((unused))"
c_fn static inline OPENSSL_sk_freefunc ossl_check_SRP_user_pwd_freefunc_type(sk_SRP_user_pwd_freefunc fr) {
  return (OPENSSL_sk_freefunc)fr;
}

c_proto extern SRP_user_pwd * SRP_user_pwd_new(void);

c_proto extern void SRP_user_pwd_free(SRP_user_pwd * user_pwd);

c_proto extern void SRP_user_pwd_set_gN(SRP_user_pwd * user_pwd, const BIGNUM * g, const BIGNUM * N);

c_proto extern int SRP_user_pwd_set1_ids(SRP_user_pwd * user_pwd, const char * id, const char * info);

c_proto extern int SRP_user_pwd_set0_sv(SRP_user_pwd * user_pwd, BIGNUM * s, BIGNUM * v);

c_struct SRP_VBASE_st {
  struct stack_st_SRP_user_pwd * users_pwd;
  struct stack_st_SRP_gN_cache * gN_cache;
  char * seed_key;
  const BIGNUM * default_g;
  const BIGNUM * default_N;
};

c_typedef struct SRP_VBASE_st SRP_VBASE;

c_struct SRP_gN_st {
  char * id;
  const BIGNUM * g;
  const BIGNUM * N;
};

c_typedef struct SRP_gN_st SRP_gN;

c_fwd struct stack_st_SRP_gN;

c_typedef void (*sk_SRP_gN_freefunc)(SRP_gN *);

c_typedef SRP_gN * (*sk_SRP_gN_copyfunc)(const SRP_gN *);

c_fn static inline void sk_SRP_gN_freefunc_thunk(OPENSSL_sk_freefunc freefunc_arg, void * ptr) {
  sk_SRP_gN_freefunc freefunc = (sk_SRP_gN_freefunc)freefunc_arg;
  freefunc((SRP_gN *)ptr);
}

c_fn static inline void * sk_SRP_gN_copyfunc_thunk(OPENSSL_sk_copyfunc copyfunc_arg, const void * ptr) {
  sk_SRP_gN_copyfunc copyfunc = (sk_SRP_gN_copyfunc)copyfunc_arg;
  return (void *)copyfunc((const SRP_gN *)ptr);
}

c_fn static inline int sk_SRP_gN_cmpfunc_thunk(int (*cmp)(const void *, const void *), const void * a, const void * b) {
  int (*realcmp)(const SRP_gN *const *, const SRP_gN *const *) = (int (*)(const SRP_gN *const *, const SRP_gN *const *))(cmp);
  const SRP_gN *const * at = (const SRP_gN *const *)a;
  const SRP_gN *const * bt = (const SRP_gN *const *)b;
  return realcmp(at, bt);
}

c_pp "__attribute__((unused))"
c_fn static inline SRP_gN * ossl_check_SRP_gN_type(SRP_gN * ptr) {
  return ptr;
}

c_pp "__attribute__((unused))"
c_fn static inline const OPENSSL_STACK * ossl_check_const_SRP_gN_sk_type(const struct stack_st_SRP_gN * sk) {
  return (const OPENSSL_STACK *)sk;
}

c_pp "__attribute__((unused))"
c_fn static inline OPENSSL_STACK * ossl_check_SRP_gN_sk_type(struct stack_st_SRP_gN * sk) {
  return (OPENSSL_STACK *)sk;
}

c_proto extern char * SRP_create_verifier_ex(const char * user, const char * pass, char * * salt, char * * verifier, const char * N, const char * g, OSSL_LIB_CTX * libctx, const char * propq);

c_proto extern int SRP_create_verifier_BN_ex(const char * user, const char * pass, BIGNUM * * salt, BIGNUM * * verifier, const BIGNUM * N, const BIGNUM * g, OSSL_LIB_CTX * libctx, const char * propq);

c_proto extern SRP_gN * SRP_get_default_gN(const char * id);

c_proto extern BIGNUM * SRP_Calc_x_ex(const BIGNUM * s, const char * user, const char * pass, OSSL_LIB_CTX * libctx, const char * propq);

c_proto int RAND_priv_bytes(unsigned char * buf, int num);

c_proto int RAND_bytes_ex(OSSL_LIB_CTX * ctx, unsigned char * buf, size_t num, unsigned int strength);

c_fwd struct stack_st_OPENSSL_PSTRING;

c_pp "__attribute__((unused))"
c_fn static inline int sk_OPENSSL_PSTRING_num(const struct stack_st_OPENSSL_PSTRING * sk) {
  return OPENSSL_sk_num((const OPENSSL_STACK *)sk);
}

c_pp "__attribute__((unused))"
c_fn static inline OPENSSL_STRING * sk_OPENSSL_PSTRING_value(const struct stack_st_OPENSSL_PSTRING * sk, int idx) {
  return (OPENSSL_STRING *)OPENSSL_sk_value((const OPENSSL_STACK *)sk, idx);
}

c_typedef int (*c2lean_fp_2)(OPENSSL_STRING *);

c_struct txt_db_st {
  int num_fields;
  struct stack_st_OPENSSL_PSTRING * data;
  struct lhash_st_OPENSSL_STRING * * index;
  c2lean_fp_2 *qual;
  long error;
  long arg1;
  long arg2;
  OPENSSL_STRING * arg_row;
};

c_typedef struct txt_db_st TXT_DB;

c_proto TXT_DB * TXT_DB_read(BIO * in, int num);

c_proto void TXT_DB_free(TXT_DB * db);

c_fn static int t_fromb64(unsigned char * a, size_t alen, const char * src) {
  EVP_ENCODE_CTX * ctx;
  int outl = 0;
  int outl2 = 0;
  size_t size;
  size_t padsize;
  const unsigned char * pad = (const unsigned char *)"00";
  if (src == ((void *)0))
    return -1;
  while (*src == ' ' || *src == '\x09' || *src == '\x0a')
    ++src;
  size = strlen(src);
  padsize = 4 - (size & 3);
  padsize &= 3;
  if (size > 2147483647 || ((size + padsize) / 4) * 3 > alen)
    return -1;
  ctx = EVP_ENCODE_CTX_new();
  if (ctx == ((void *)0))
    return -1;
  if (padsize == 3) {
    outl = -1;
    goto err;
  }
  EVP_DecodeInit(ctx);
  evp_encode_ctx_set_flags(ctx, 2);
  if (padsize != 0 && EVP_DecodeUpdate(ctx, a, &outl, pad, (int)padsize) < 0) {
    outl = -1;
    goto err;
  }
  if (EVP_DecodeUpdate(ctx, a, &outl2, (const unsigned char *)src, (int)size) < 0) {
    outl = -1;
    goto err;
  }
  outl += outl2;
  EVP_DecodeFinal(ctx, a + outl, &outl2);
  outl += outl2;
  if (padsize != 0) {
    if ((int)padsize >= outl) {
      outl = -1;
      goto err;
    }
    memmove(a, a + padsize, outl - padsize);
    outl -= (int)padsize;
  }
  err:
  EVP_ENCODE_CTX_free(ctx);
  return outl;
}

c_fn static int t_tob64(char * dst, const unsigned char * src, int size) {
  EVP_ENCODE_CTX * ctx = EVP_ENCODE_CTX_new();
  int outl = 0;
  int outl2 = 0;
  unsigned char pad[2] = { 0, 0 };
  int leadz = 0;
  if (ctx == ((void *)0))
    return 0;
  EVP_EncodeInit(ctx);
  evp_encode_ctx_set_flags(ctx, 1 | 2);
  leadz = 3 - (size % 3);
  if (leadz != 3 && !EVP_EncodeUpdate(ctx, (unsigned char *)dst, &outl, pad, leadz)) {
    EVP_ENCODE_CTX_free(ctx);
    return 0;
  }
  if (!EVP_EncodeUpdate(ctx, (unsigned char *)dst + outl, &outl2, src, size)) {
    EVP_ENCODE_CTX_free(ctx);
    return 0;
  }
  outl += outl2;
  EVP_EncodeFinal(ctx, (unsigned char *)dst + outl, &outl2);
  outl += outl2;
  if (leadz != 3) {
    memmove(dst, dst + leadz, outl - leadz);
    dst[outl - leadz] = '\x00';
  }
  EVP_ENCODE_CTX_free(ctx);
  return 1;
}

c_fn void SRP_user_pwd_free(SRP_user_pwd * user_pwd) {
  if (user_pwd == ((void *)0))
    return;
  BN_free(user_pwd->s);
  BN_clear_free(user_pwd->v);
  CRYPTO_free(user_pwd->id, "crypto/srp/srp_vfy.c", 186);
  CRYPTO_free(user_pwd->info, "crypto/srp/srp_vfy.c", 187);
  CRYPTO_free(user_pwd, "crypto/srp/srp_vfy.c", 188);
}

c_fn SRP_user_pwd * SRP_user_pwd_new(void) {
  SRP_user_pwd * ret;
  if ((ret = CRYPTO_malloc((sizeof((*ret))), "crypto/srp/srp_vfy.c", 195)) == ((void *)0))
    return ((void *)0);
  ret->N = ((void *)0);
  ret->g = ((void *)0);
  ret->s = ((void *)0);
  ret->v = ((void *)0);
  ret->id = ((void *)0);
  ret->info = ((void *)0);
  return ret;
}

c_fn void SRP_user_pwd_set_gN(SRP_user_pwd * vinfo, const BIGNUM * g, const BIGNUM * N) {
  vinfo->N = N;
  vinfo->g = g;
}

c_fn int SRP_user_pwd_set1_ids(SRP_user_pwd * vinfo, const char * id, const char * info) {
  CRYPTO_free(vinfo->id, "crypto/srp/srp_vfy.c", 216);
  CRYPTO_free(vinfo->info, "crypto/srp/srp_vfy.c", 217);
  vinfo->id = ((void *)0);
  vinfo->info = ((void *)0);
  if (id != ((void *)0) && ((void *)0) == (vinfo->id = CRYPTO_strdup(id, "crypto/srp/srp_vfy.c", 220)))
    return 0;
  return (info == ((void *)0) || ((void *)0) != (vinfo->info = CRYPTO_strdup(info, "crypto/srp/srp_vfy.c", 222)));
}

c_fn static int SRP_user_pwd_set_sv(SRP_user_pwd * vinfo, const char * s, const char * v) {
  unsigned char tmp[2500];
  int len;
  vinfo->v = ((void *)0);
  vinfo->s = ((void *)0);
  len = t_fromb64(tmp, (sizeof((tmp))), v);
  if (len < 0)
    return 0;
  if (((void *)0) == (vinfo->v = BN_bin2bn(tmp, len, ((void *)0))))
    return 0;
  len = t_fromb64(tmp, (sizeof((tmp))), s);
  if (len < 0)
    goto err;
  vinfo->s = BN_bin2bn(tmp, len, ((void *)0));
  if (vinfo->s == ((void *)0))
    goto err;
  return 1;
  err:
  BN_free(vinfo->v);
  vinfo->v = ((void *)0);
  return 0;
}

c_fn int SRP_user_pwd_set0_sv(SRP_user_pwd * vinfo, BIGNUM * s, BIGNUM * v) {
  BN_free(vinfo->s);
  BN_clear_free(vinfo->v);
  vinfo->v = v;
  vinfo->s = s;
  return (vinfo->s != ((void *)0) && vinfo->v != ((void *)0));
}

c_fn static SRP_user_pwd * srp_user_pwd_dup(SRP_user_pwd * src) {
  SRP_user_pwd * ret;
  if (src == ((void *)0))
    return ((void *)0);
  if ((ret = SRP_user_pwd_new()) == ((void *)0))
    return ((void *)0);
  SRP_user_pwd_set_gN(ret, src->g, src->N);
  if (!SRP_user_pwd_set1_ids(ret, src->id, src->info) || !SRP_user_pwd_set0_sv(ret, BN_dup(src->s), BN_dup(src->v))) {
    SRP_user_pwd_free(ret);
    return ((void *)0);
  }
  return ret;
}

c_fn SRP_VBASE * SRP_VBASE_new(char * seed_key) {
  SRP_VBASE * vb = CRYPTO_malloc((sizeof((*vb))), "crypto/srp/srp_vfy.c", 281);
  if (vb == ((void *)0))
    return ((void *)0);
  if ((vb->users_pwd = ((struct stack_st_SRP_user_pwd *)OPENSSL_sk_set_thunks(OPENSSL_sk_set_copy_thunks(OPENSSL_sk_set_cmp_thunks(OPENSSL_sk_new_null(), sk_SRP_user_pwd_cmpfunc_thunk), sk_SRP_user_pwd_copyfunc_thunk), sk_SRP_user_pwd_freefunc_thunk))) == ((void *)0) || (vb->gN_cache = ((struct stack_st_SRP_gN_cache *)OPENSSL_sk_set_thunks(OPENSSL_sk_set_copy_thunks(OPENSSL_sk_set_cmp_thunks(OPENSSL_sk_new_null(), sk_SRP_gN_cache_cmpfunc_thunk), sk_SRP_gN_cache_copyfunc_thunk), sk_SRP_gN_cache_freefunc_thunk))) == ((void *)0)) {
    OPENSSL_sk_free(ossl_check_SRP_user_pwd_sk_type(vb->users_pwd));
    CRYPTO_free(vb, "crypto/srp/srp_vfy.c", 288);
    return ((void *)0);
  }
  vb->default_g = ((void *)0);
  vb->default_N = ((void *)0);
  vb->seed_key = ((void *)0);
  if ((seed_key != ((void *)0)) && (vb->seed_key = CRYPTO_strdup(seed_key, "crypto/srp/srp_vfy.c", 294)) == ((void *)0)) {
    OPENSSL_sk_free(ossl_check_SRP_user_pwd_sk_type(vb->users_pwd));
    OPENSSL_sk_free(ossl_check_SRP_gN_cache_sk_type(vb->gN_cache));
    CRYPTO_free(vb, "crypto/srp/srp_vfy.c", 297);
    return ((void *)0);
  }
  return vb;
}

c_proto static void SRP_gN_free(SRP_gN_cache * gN_cache);

c_fn void SRP_VBASE_free(SRP_VBASE * vb) {
  int i;
  if (!vb)
    return;
  OPENSSL_sk_pop_free(ossl_check_SRP_user_pwd_sk_type(vb->users_pwd), ossl_check_SRP_user_pwd_freefunc_type(SRP_user_pwd_free));
  for (i = 0; i < OPENSSL_sk_num(ossl_check_const_SRP_gN_cache_sk_type(vb->gN_cache)); i++)
    SRP_gN_free(((SRP_gN_cache *)OPENSSL_sk_value(ossl_check_const_SRP_gN_cache_sk_type(vb->gN_cache), (i))));
  OPENSSL_sk_free(ossl_check_SRP_gN_cache_sk_type(vb->gN_cache));
  CRYPTO_free(vb->seed_key, "crypto/srp/srp_vfy.c", 315);
  CRYPTO_free(vb, "crypto/srp/srp_vfy.c", 316);
}

c_fn static SRP_gN_cache * SRP_gN_new_init(const char * ch) {
  unsigned char tmp[2500];
  int len;
  SRP_gN_cache * newgN = CRYPTO_malloc((sizeof((*newgN))), "crypto/srp/srp_vfy.c", 323);
  if (newgN == ((void *)0))
    return ((void *)0);
  len = t_fromb64(tmp, (sizeof((tmp))), ch);
  if (len < 0)
    goto err;
  if ((newgN->b64_bn = CRYPTO_strdup(ch, "crypto/srp/srp_vfy.c", 332)) == ((void *)0))
    goto err;
  if ((newgN->bn = BN_bin2bn(tmp, len, ((void *)0))))
    return newgN;
  CRYPTO_free(newgN->b64_bn, "crypto/srp/srp_vfy.c", 338);
  err:
  CRYPTO_free(newgN, "crypto/srp/srp_vfy.c", 340);
  return ((void *)0);
}

c_fn static void SRP_gN_free(SRP_gN_cache * gN_cache) {
  if (gN_cache == ((void *)0))
    return;
  CRYPTO_free(gN_cache->b64_bn, "crypto/srp/srp_vfy.c", 348);
  BN_free(gN_cache->bn);
  CRYPTO_free(gN_cache, "crypto/srp/srp_vfy.c", 350);
}

c_fn static SRP_gN * SRP_get_gN_by_id(const char * id, struct stack_st_SRP_gN * gN_tab) {
  int i;
  SRP_gN * gN;
  if (gN_tab != ((void *)0)) {
    for (i = 0; i < OPENSSL_sk_num(ossl_check_const_SRP_gN_sk_type(gN_tab)); i++) {
      gN = ((SRP_gN *)OPENSSL_sk_value(ossl_check_const_SRP_gN_sk_type(gN_tab), (i)));
      if (gN && (id == ((void *)0) || strcmp(gN->id, id) == 0))
        return gN;
    }
  }
  return SRP_get_default_gN(id);
}

c_fn static BIGNUM * SRP_gN_place_bn(struct stack_st_SRP_gN_cache * gN_cache, char * ch) {
  int i;
  if (gN_cache == ((void *)0))
    return ((void *)0);
  for (i = 0; i < OPENSSL_sk_num(ossl_check_const_SRP_gN_cache_sk_type(gN_cache)); i++) {
    SRP_gN_cache * cache = ((SRP_gN_cache *)OPENSSL_sk_value(ossl_check_const_SRP_gN_cache_sk_type(gN_cache), (i)));
    if (strcmp(cache->b64_bn, ch) == 0)
      return cache->bn;
  }
  {
    SRP_gN_cache * newgN = SRP_gN_new_init(ch);
    if (newgN) {
      if (OPENSSL_sk_insert(ossl_check_SRP_gN_cache_sk_type(gN_cache), ossl_check_SRP_gN_cache_type(newgN), (0)) > 0)
        return newgN->bn;
      SRP_gN_free(newgN);
    }
  }
  return ((void *)0);
}

c_fn int SRP_VBASE_init(SRP_VBASE * vb, char * verifier_file) {
  int error_code = 4;
  struct stack_st_SRP_gN * SRP_gN_tab = ((struct stack_st_SRP_gN *)OPENSSL_sk_set_thunks(OPENSSL_sk_set_copy_thunks(OPENSSL_sk_set_cmp_thunks(OPENSSL_sk_new_null(), sk_SRP_gN_cmpfunc_thunk), sk_SRP_gN_copyfunc_thunk), sk_SRP_gN_freefunc_thunk));
  char * last_index = ((void *)0);
  int i;
  char * * pp;
  SRP_gN * gN = ((void *)0);
  SRP_user_pwd * user_pwd = ((void *)0);
  TXT_DB * tmpdb = ((void *)0);
  BIO * in = BIO_new(BIO_s_file());
  if (SRP_gN_tab == ((void *)0))
    goto err;
  error_code = 3;
  if (verifier_file == ((void *)0)) {
    (ERR_new(), ERR_set_debug("crypto/srp/srp_vfy.c", 422, __func__), ERR_set_error)((11), ((258 | ((1 << 18L) | (2 << 18L)))), ((void *)0));
    goto err;
  }
  if (in == ((void *)0) || (int)BIO_ctrl(in, 108, 1 | 2, (char *)(verifier_file)) <= 0)
    goto err;
  error_code = 1;
  if ((tmpdb = TXT_DB_read(in, 6)) == ((void *)0))
    goto err;
  error_code = 4;
  if (vb->seed_key) {
    last_index = SRP_get_default_gN(((void *)0))->id;
  }
  for (i = 0; i < sk_OPENSSL_PSTRING_num(tmpdb->data); i++) {
    pp = sk_OPENSSL_PSTRING_value(tmpdb->data, i);
    if (pp[0][0] == 'I') {
      if ((gN = CRYPTO_malloc((sizeof((*gN))), "crypto/srp/srp_vfy.c", 446)) == ((void *)0))
        goto err;
      if ((gN->id = CRYPTO_strdup(pp[3], "crypto/srp/srp_vfy.c", 449)) == ((void *)0) || (gN->N = SRP_gN_place_bn(vb->gN_cache, pp[1])) == ((void *)0) || (gN->g = SRP_gN_place_bn(vb->gN_cache, pp[2])) == ((void *)0) || OPENSSL_sk_insert(ossl_check_SRP_gN_sk_type(SRP_gN_tab), ossl_check_SRP_gN_type(gN), (0)) == 0)
        goto err;
      gN = ((void *)0);
      if (vb->seed_key != ((void *)0)) {
        last_index = pp[3];
      }
    } else
      if (pp[0][0] == 'V') {
        const SRP_gN * lgN;
        if ((lgN = SRP_get_gN_by_id(pp[4], SRP_gN_tab)) != ((void *)0)) {
          error_code = 4;
          if ((user_pwd = SRP_user_pwd_new()) == ((void *)0))
            goto err;
          SRP_user_pwd_set_gN(user_pwd, lgN->g, lgN->N);
          if (!SRP_user_pwd_set1_ids(user_pwd, pp[3], pp[5]))
            goto err;
          error_code = 2;
          if (!SRP_user_pwd_set_sv(user_pwd, pp[2], pp[1]))
            goto err;
          if (OPENSSL_sk_insert(ossl_check_SRP_user_pwd_sk_type(vb->users_pwd), ossl_check_SRP_user_pwd_type(user_pwd), (0)) == 0)
            goto err;
          user_pwd = ((void *)0);
        }
      }
  }
  if (last_index != ((void *)0)) {
    if ((gN = SRP_get_gN_by_id(last_index, SRP_gN_tab)) == ((void *)0)) {
      error_code = 2;
      goto err;
    }
    vb->default_g = gN->g;
    vb->default_N = gN->N;
    gN = ((void *)0);
  }
  error_code = 0;
  err:
  if (gN != ((void *)0)) {
    CRYPTO_free(gN->id, "crypto/srp/srp_vfy.c", 506);
    CRYPTO_free(gN, "crypto/srp/srp_vfy.c", 507);
  }
  SRP_user_pwd_free(user_pwd);
  TXT_DB_free(tmpdb);
  BIO_free_all(in);
  for (i = 0; i < OPENSSL_sk_num(ossl_check_const_SRP_gN_sk_type(SRP_gN_tab)); i++) {
    SRP_gN * entry = ((SRP_gN *)OPENSSL_sk_value(ossl_check_const_SRP_gN_sk_type(SRP_gN_tab), (i)));
    if (entry != ((void *)0)) {
      CRYPTO_free(entry->id, "crypto/srp/srp_vfy.c", 519);
      CRYPTO_free(entry, "crypto/srp/srp_vfy.c", 520);
    }
  }
  OPENSSL_sk_free(ossl_check_SRP_gN_sk_type(SRP_gN_tab));
  return error_code;
}

c_fn static SRP_user_pwd * find_user(SRP_VBASE * vb, char * username) {
  int i;
  SRP_user_pwd * user;
  if (vb == ((void *)0))
    return ((void *)0);
  for (i = 0; i < OPENSSL_sk_num(ossl_check_const_SRP_user_pwd_sk_type(vb->users_pwd)); i++) {
    user = ((SRP_user_pwd *)OPENSSL_sk_value(ossl_check_const_SRP_user_pwd_sk_type(vb->users_pwd), (i)));
    if (strcmp(user->id, username) == 0)
      return user;
  }
  return ((void *)0);
}

c_fn int SRP_VBASE_add0_user(SRP_VBASE * vb, SRP_user_pwd * user_pwd) {
  if (OPENSSL_sk_push(ossl_check_SRP_user_pwd_sk_type(vb->users_pwd), ossl_check_SRP_user_pwd_type(user_pwd)) <= 0)
    return 0;
  return 1;
}

c_fn SRP_user_pwd * SRP_VBASE_get_by_user(SRP_VBASE * vb, char * username) {
  return find_user(vb, username);
}

c_fn SRP_user_pwd * SRP_VBASE_get1_by_user(SRP_VBASE * vb, char * username) {
  SRP_user_pwd * user;
  unsigned char digv[20];
  unsigned char digs[20];
  EVP_MD_CTX * ctxt = ((void *)0);
  EVP_MD * md = ((void *)0);
  if (vb == ((void *)0))
    return ((void *)0);
  if ((user = find_user(vb, username)) != ((void *)0))
    return srp_user_pwd_dup(user);
  if ((vb->seed_key == ((void *)0)) || (vb->default_g == ((void *)0)) || (vb->default_N == ((void *)0)))
    return ((void *)0);
  if ((user = SRP_user_pwd_new()) == ((void *)0))
    return ((void *)0);
  SRP_user_pwd_set_gN(user, vb->default_g, vb->default_N);
  if (!SRP_user_pwd_set1_ids(user, username, ((void *)0)))
    goto err;
  if (RAND_priv_bytes(digv, 20) <= 0)
    goto err;
  md = EVP_MD_fetch(((void *)0), "SHA1", ((void *)0));
  if (md == ((void *)0))
    goto err;
  ctxt = EVP_MD_CTX_new();
  if (ctxt == ((void *)0) || !EVP_DigestInit_ex(ctxt, md, ((void *)0)) || !EVP_DigestUpdate(ctxt, vb->seed_key, strlen(vb->seed_key)) || !EVP_DigestUpdate(ctxt, username, strlen(username)) || !EVP_DigestFinal_ex(ctxt, digs, ((void *)0)))
    goto err;
  EVP_MD_CTX_free(ctxt);
  ctxt = ((void *)0);
  EVP_MD_free(md);
  md = ((void *)0);
  if (SRP_user_pwd_set0_sv(user, BN_bin2bn(digs, 20, ((void *)0)), BN_bin2bn(digv, 20, ((void *)0))))
    return user;
  err:
  EVP_MD_free(md);
  EVP_MD_CTX_free(ctxt);
  SRP_user_pwd_free(user);
  return ((void *)0);
}

c_fn char * SRP_create_verifier_ex(const char * user, const char * pass, char * * salt, char * * verifier, const char * N, const char * g, OSSL_LIB_CTX * libctx, const char * propq) {
  int len;
  char * result = ((void *)0);
  char * vf = ((void *)0);
  const BIGNUM * N_bn = ((void *)0);
  const BIGNUM * g_bn = ((void *)0);
  BIGNUM * N_bn_alloc = ((void *)0);
  BIGNUM * g_bn_alloc = ((void *)0);
  BIGNUM * s = ((void *)0);
  BIGNUM * v = ((void *)0);
  unsigned char tmp[2500];
  unsigned char tmp2[2500];
  char * defgNid = ((void *)0);
  int vfsize = 0;
  if ((user == ((void *)0)) || (pass == ((void *)0)) || (salt == ((void *)0)) || (verifier == ((void *)0)))
    goto err;
  if (N) {
    if ((len = t_fromb64(tmp, (sizeof((tmp))), N)) <= 0)
      goto err;
    N_bn_alloc = BN_bin2bn(tmp, len, ((void *)0));
    if (N_bn_alloc == ((void *)0))
      goto err;
    N_bn = N_bn_alloc;
    if ((len = t_fromb64(tmp, (sizeof((tmp))), g)) <= 0)
      goto err;
    g_bn_alloc = BN_bin2bn(tmp, len, ((void *)0));
    if (g_bn_alloc == ((void *)0))
      goto err;
    g_bn = g_bn_alloc;
    defgNid = "*";
  } else {
    SRP_gN * gN = SRP_get_default_gN(g);
    if (gN == ((void *)0))
      goto err;
    N_bn = gN->N;
    g_bn = gN->g;
    defgNid = gN->id;
  }
  if (*salt == ((void *)0)) {
    if (RAND_bytes_ex(libctx, tmp2, 20, 0) <= 0)
      goto err;
    s = BN_bin2bn(tmp2, 20, ((void *)0));
  } else {
    if ((len = t_fromb64(tmp2, (sizeof((tmp2))), *salt)) <= 0)
      goto err;
    s = BN_bin2bn(tmp2, len, ((void *)0));
  }
  if (s == ((void *)0))
    goto err;
  if (!SRP_create_verifier_BN_ex(user, pass, &s, &v, N_bn, g_bn, libctx, propq))
    goto err;
  if (((BN_num_bits(v) + 7) / 8) > (int)(sizeof((tmp))) || BN_bn2bin(v, tmp) < 0)
    goto err;
  vfsize = ((((BN_num_bits(v) + 7) / 8) + 2) / 3) * 4 + 1;
  if ((vf = CRYPTO_zalloc(vfsize, "crypto/srp/srp_vfy.c", 686)) == ((void *)0))
    goto err;
  if (!t_tob64(vf, tmp, ((BN_num_bits(v) + 7) / 8)))
    goto err;
  if (*salt == ((void *)0)) {
    char * tmp_salt;
    if ((tmp_salt = CRYPTO_malloc_array(20, 2, "crypto/srp/srp_vfy.c", 694)) == ((void *)0))
      goto err;
    if (!t_tob64(tmp_salt, tmp2, 20)) {
      CRYPTO_free(tmp_salt, "crypto/srp/srp_vfy.c", 697);
      goto err;
    }
    *salt = tmp_salt;
  }
  *verifier = vf;
  vf = ((void *)0);
  result = defgNid;
  err:
  BN_free(N_bn_alloc);
  BN_free(g_bn_alloc);
  CRYPTO_clear_free(vf, vfsize, "crypto/srp/srp_vfy.c", 710);
  BN_clear_free(s);
  BN_clear_free(v);
  return result;
}

c_fn char * SRP_create_verifier(const char * user, const char * pass, char * * salt, char * * verifier, const char * N, const char * g) {
  return SRP_create_verifier_ex(user, pass, salt, verifier, N, g, ((void *)0), ((void *)0));
}

c_fn int SRP_create_verifier_BN_ex(const char * user, const char * pass, BIGNUM * * salt, BIGNUM * * verifier, const BIGNUM * N, const BIGNUM * g, OSSL_LIB_CTX * libctx, const char * propq) {
  int result = 0;
  BIGNUM * x = ((void *)0);
  BN_CTX * bn_ctx = BN_CTX_new_ex(libctx);
  unsigned char tmp2[2500];
  BIGNUM * salttmp = ((void *)0);
  BIGNUM * verif;
  if ((user == ((void *)0)) || (pass == ((void *)0)) || (salt == ((void *)0)) || (verifier == ((void *)0)) || (N == ((void *)0)) || (g == ((void *)0)) || (bn_ctx == ((void *)0)))
    goto err;
  if (*salt == ((void *)0)) {
    if (RAND_bytes_ex(libctx, tmp2, 20, 0) <= 0)
      goto err;
    salttmp = BN_bin2bn(tmp2, 20, ((void *)0));
    if (salttmp == ((void *)0))
      goto err;
  } else {
    salttmp = *salt;
  }
  x = SRP_Calc_x_ex(salttmp, user, pass, libctx, propq);
  if (x == ((void *)0))
    goto err;
  verif = BN_new();
  if (verif == ((void *)0))
    goto err;
  if (!BN_mod_exp(verif, g, x, N, bn_ctx)) {
    BN_clear_free(verif);
    goto err;
  }
  result = 1;
  *salt = salttmp;
  *verifier = verif;
  err:
  if (salt != ((void *)0) && *salt != salttmp)
    BN_clear_free(salttmp);
  BN_clear_free(x);
  BN_CTX_free(bn_ctx);
  return result;
}

c_fn int SRP_create_verifier_BN(const char * user, const char * pass, BIGNUM * * salt, BIGNUM * * verifier, const BIGNUM * N, const BIGNUM * g) {
  return SRP_create_verifier_BN_ex(user, pass, salt, verifier, N, g, ((void *)0), ((void *)0));
}

c_tu_end sourceTU

end OpenSSL.CryptoSrp.SrpVfy
