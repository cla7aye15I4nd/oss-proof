import C99.DSL

set_option maxRecDepth 2000000
set_option maxHeartbeats 0

namespace OpenSSL.Crypto.ParamBuild

open C99

c_tu_begin sourceTU "crypto/param_build.c"


c_typedef unsigned long size_t;

c_pp "extern void * memcpy(void *restrict, const void *restrict, size_t) __attribute__((nothrow, nonnull(1, 2)));"
c_proto extern void * memcpy(void * __dest, const void * __src, size_t __n);

c_pp "extern void * memset(void *, int, size_t) __attribute__((nothrow, nonnull(1)));"
c_proto extern void * memset(void * __s, int __c, size_t __n);

c_pp "extern unsigned long strlen(const char *) __attribute__((nothrow, pure, nonnull(1)));"
c_proto extern unsigned long strlen(const char * __s);

c_typedef int __int32_t;

c_typedef unsigned int __uint32_t;

c_typedef long __int64_t;

c_typedef unsigned long __uint64_t;

c_typedef long __intmax_t;

c_typedef unsigned long __uintmax_t;

c_typedef long __time_t;

c_typedef __int32_t int32_t;

c_typedef __int64_t int64_t;

c_typedef __uint32_t uint32_t;

c_typedef __uint64_t uint64_t;

c_typedef __intmax_t intmax_t;

c_typedef __uintmax_t uintmax_t;

c_typedef __time_t time_t;

c_typedef intmax_t ossl_intmax_t;

c_typedef uintmax_t ossl_uintmax_t;

c_fwd struct stack_st;

c_typedef struct stack_st OPENSSL_STACK;

c_typedef int (*OPENSSL_sk_compfunc)(const void *, const void *);

c_typedef void (*OPENSSL_sk_freefunc)(void *);

c_typedef void (*OPENSSL_sk_freefunc_thunk)(OPENSSL_sk_freefunc, void *);

c_typedef void * (*OPENSSL_sk_copyfunc)(const void *);

c_typedef void * (*OPENSSL_sk_copyfunc_thunk)(OPENSSL_sk_copyfunc, const void *);

c_proto int OPENSSL_sk_num(const OPENSSL_STACK * arg0);

c_proto void * OPENSSL_sk_value(const OPENSSL_STACK * arg0, int arg1);

c_proto void * OPENSSL_sk_set(OPENSSL_STACK * st, int i, const void * data);

c_proto OPENSSL_STACK * OPENSSL_sk_new(OPENSSL_sk_compfunc cmp);

c_proto OPENSSL_STACK * OPENSSL_sk_new_null(void);

c_proto OPENSSL_STACK * OPENSSL_sk_new_reserve(OPENSSL_sk_compfunc c, int n);

c_proto OPENSSL_STACK * OPENSSL_sk_set_thunks(OPENSSL_STACK * st, OPENSSL_sk_freefunc_thunk f_thunk);

c_typedef int (*c2lean_fp_1)(const void *, const void *);

c_proto OPENSSL_STACK * OPENSSL_sk_set_cmp_thunks(OPENSSL_STACK * st, int (*c_thunk)(c2lean_fp_1, const void *, const void *));

c_proto OPENSSL_STACK * OPENSSL_sk_set_copy_thunks(OPENSSL_STACK * st, OPENSSL_sk_copyfunc_thunk cp_thunk);

c_proto int OPENSSL_sk_reserve(OPENSSL_STACK * st, int n);

c_proto void OPENSSL_sk_free(OPENSSL_STACK * arg0);

c_proto void OPENSSL_sk_pop_free(OPENSSL_STACK * st, OPENSSL_sk_freefunc func);

c_proto OPENSSL_STACK * OPENSSL_sk_deep_copy(const OPENSSL_STACK * arg0, OPENSSL_sk_copyfunc c, OPENSSL_sk_freefunc f);

c_proto int OPENSSL_sk_insert(OPENSSL_STACK * sk, const void * data, int where);

c_proto void * OPENSSL_sk_delete(OPENSSL_STACK * st, int loc);

c_proto void * OPENSSL_sk_delete_ptr(OPENSSL_STACK * st, const void * p);

c_proto int OPENSSL_sk_find(const OPENSSL_STACK * st, const void * data);

c_proto int OPENSSL_sk_find_ex(const OPENSSL_STACK * st, const void * data);

c_proto int OPENSSL_sk_find_all(const OPENSSL_STACK * st, const void * data, int * pnum);

c_proto int OPENSSL_sk_push(OPENSSL_STACK * st, const void * data);

c_proto int OPENSSL_sk_unshift(OPENSSL_STACK * st, const void * data);

c_proto void * OPENSSL_sk_shift(OPENSSL_STACK * st);

c_proto void * OPENSSL_sk_pop(OPENSSL_STACK * st);

c_proto void OPENSSL_sk_zero(OPENSSL_STACK * st);

c_proto OPENSSL_sk_compfunc OPENSSL_sk_set_cmp_func(OPENSSL_STACK * sk, OPENSSL_sk_compfunc cmp);

c_proto OPENSSL_STACK * OPENSSL_sk_dup(const OPENSSL_STACK * st);

c_proto void OPENSSL_sk_sort(OPENSSL_STACK * st);

c_proto int OPENSSL_sk_is_sorted(const OPENSSL_STACK * st);

c_fwd struct bignum_st;

c_typedef struct bignum_st BIGNUM;

c_fwd struct ossl_param_st;

c_typedef struct ossl_param_st OSSL_PARAM;

c_fwd struct ossl_param_bld_st;

c_typedef struct ossl_param_bld_st OSSL_PARAM_BLD;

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

c_proto void CRYPTO_free(void * ptr, const char * file, int line);

c_pp "void * CRYPTO_secure_malloc(size_t, const char *, int) __attribute__((malloc));"
c_proto void * CRYPTO_secure_malloc(size_t num, const char * file, int line);

c_proto void CRYPTO_secure_free(void * ptr, const char * file, int line);

c_proto int CRYPTO_secure_allocated(const void * ptr);

c_proto void ERR_new(void);

c_proto void ERR_set_debug(const char * file, int line, const char * func);

c_proto void ERR_set_error(int lib, int reason, const char * fmt, ...);

c_proto int BN_get_flags(const BIGNUM * b, int n);

c_proto int BN_num_bits(const BIGNUM * a);

c_proto int BN_bn2nativepad(const BIGNUM * a, unsigned char * to, int tolen);

c_proto int BN_signed_bn2native(const BIGNUM * a, unsigned char * to, int tolen);

c_proto int BN_is_negative(const BIGNUM * b);

c_proto OSSL_PARAM OSSL_PARAM_construct_end(void);

c_typedef union {
  double align;
  ossl_uintmax_t align_int;
  void * align_ptr;
} OSSL_PARAM_ALIGNED_BLOCK;

c_proto size_t ossl_param_bytes_to_blocks(size_t bytes);

c_proto void ossl_param_set_secure_block(OSSL_PARAM * last, void * secure_buffer, size_t secure_buffer_sz);

c_typedef struct {
  const char * key;
  int type;
  int secure;
  size_t size;
  size_t alloc_blocks;
  const BIGNUM * bn;
  const void * string;
  union {
    ossl_intmax_t i;
    ossl_uintmax_t u;
    double d;
  } num;
} OSSL_PARAM_BLD_DEF;

c_fwd struct stack_st_OSSL_PARAM_BLD_DEF;

c_typedef int (*sk_OSSL_PARAM_BLD_DEF_compfunc)(const OSSL_PARAM_BLD_DEF *const *, const OSSL_PARAM_BLD_DEF *const *);

c_typedef void (*sk_OSSL_PARAM_BLD_DEF_freefunc)(OSSL_PARAM_BLD_DEF *);

c_typedef OSSL_PARAM_BLD_DEF * (*sk_OSSL_PARAM_BLD_DEF_copyfunc)(const OSSL_PARAM_BLD_DEF *);

c_fn static inline void sk_OSSL_PARAM_BLD_DEF_freefunc_thunk(OPENSSL_sk_freefunc freefunc_arg, void * ptr) {
  sk_OSSL_PARAM_BLD_DEF_freefunc freefunc = (sk_OSSL_PARAM_BLD_DEF_freefunc)freefunc_arg;
  freefunc((OSSL_PARAM_BLD_DEF *)ptr);
}

c_fn static inline void * sk_OSSL_PARAM_BLD_DEF_copyfunc_thunk(OPENSSL_sk_copyfunc copyfunc_arg, const void * ptr) {
  sk_OSSL_PARAM_BLD_DEF_copyfunc copyfunc = (sk_OSSL_PARAM_BLD_DEF_copyfunc)copyfunc_arg;
  return (void *)copyfunc((const OSSL_PARAM_BLD_DEF *)ptr);
}

c_fn static inline int sk_OSSL_PARAM_BLD_DEF_cmpfunc_thunk(int (*cmp)(const void *, const void *), const void * a, const void * b) {
  int (*realcmp)(const OSSL_PARAM_BLD_DEF *const *, const OSSL_PARAM_BLD_DEF *const *) = (int (*)(const OSSL_PARAM_BLD_DEF *const *, const OSSL_PARAM_BLD_DEF *const *))(cmp);
  const OSSL_PARAM_BLD_DEF *const * at = (const OSSL_PARAM_BLD_DEF *const *)a;
  const OSSL_PARAM_BLD_DEF *const * bt = (const OSSL_PARAM_BLD_DEF *const *)b;
  return realcmp(at, bt);
}

c_pp "__attribute__((unused))"
c_fn static inline int sk_OSSL_PARAM_BLD_DEF_num(const struct stack_st_OSSL_PARAM_BLD_DEF * sk) {
  return OPENSSL_sk_num((const OPENSSL_STACK *)sk);
}

c_pp "__attribute__((unused))"
c_fn static inline OSSL_PARAM_BLD_DEF * sk_OSSL_PARAM_BLD_DEF_value(const struct stack_st_OSSL_PARAM_BLD_DEF * sk, int idx) {
  return (OSSL_PARAM_BLD_DEF *)OPENSSL_sk_value((const OPENSSL_STACK *)sk, idx);
}

c_pp "__attribute__((unused))"
c_fn static inline struct stack_st_OSSL_PARAM_BLD_DEF * sk_OSSL_PARAM_BLD_DEF_new(sk_OSSL_PARAM_BLD_DEF_compfunc compare) {
  OPENSSL_STACK * ret = OPENSSL_sk_new((OPENSSL_sk_compfunc)compare);
  OPENSSL_sk_freefunc_thunk f_thunk;
  f_thunk = (OPENSSL_sk_freefunc_thunk)sk_OSSL_PARAM_BLD_DEF_freefunc_thunk;
  OPENSSL_sk_set_cmp_thunks(ret, sk_OSSL_PARAM_BLD_DEF_cmpfunc_thunk);
  OPENSSL_sk_set_copy_thunks(ret, sk_OSSL_PARAM_BLD_DEF_copyfunc_thunk);
  return (struct stack_st_OSSL_PARAM_BLD_DEF *)OPENSSL_sk_set_thunks(ret, f_thunk);
}

c_pp "__attribute__((unused))"
c_fn static inline struct stack_st_OSSL_PARAM_BLD_DEF * sk_OSSL_PARAM_BLD_DEF_new_null(void) {
  OPENSSL_STACK * ret = OPENSSL_sk_new_null();
  OPENSSL_sk_freefunc_thunk f_thunk;
  f_thunk = (OPENSSL_sk_freefunc_thunk)sk_OSSL_PARAM_BLD_DEF_freefunc_thunk;
  OPENSSL_sk_set_cmp_thunks(ret, sk_OSSL_PARAM_BLD_DEF_cmpfunc_thunk);
  OPENSSL_sk_set_copy_thunks(ret, sk_OSSL_PARAM_BLD_DEF_copyfunc_thunk);
  return (struct stack_st_OSSL_PARAM_BLD_DEF *)OPENSSL_sk_set_thunks(ret, f_thunk);
}

c_pp "__attribute__((unused))"
c_fn static inline struct stack_st_OSSL_PARAM_BLD_DEF * sk_OSSL_PARAM_BLD_DEF_new_reserve(sk_OSSL_PARAM_BLD_DEF_compfunc compare, int n) {
  OPENSSL_STACK * ret = OPENSSL_sk_new_reserve((OPENSSL_sk_compfunc)compare, n);
  OPENSSL_sk_freefunc_thunk f_thunk;
  f_thunk = (OPENSSL_sk_freefunc_thunk)sk_OSSL_PARAM_BLD_DEF_freefunc_thunk;
  OPENSSL_sk_set_cmp_thunks(ret, sk_OSSL_PARAM_BLD_DEF_cmpfunc_thunk);
  OPENSSL_sk_set_copy_thunks(ret, sk_OSSL_PARAM_BLD_DEF_copyfunc_thunk);
  return (struct stack_st_OSSL_PARAM_BLD_DEF *)OPENSSL_sk_set_thunks(ret, f_thunk);
}

c_pp "__attribute__((unused))"
c_fn static inline int sk_OSSL_PARAM_BLD_DEF_reserve(struct stack_st_OSSL_PARAM_BLD_DEF * sk, int n) {
  return OPENSSL_sk_reserve((OPENSSL_STACK *)sk, n);
}

c_pp "__attribute__((unused))"
c_fn static inline void sk_OSSL_PARAM_BLD_DEF_free(struct stack_st_OSSL_PARAM_BLD_DEF * sk) {
  OPENSSL_sk_free((OPENSSL_STACK *)sk);
}

c_pp "__attribute__((unused))"
c_fn static inline void sk_OSSL_PARAM_BLD_DEF_zero(struct stack_st_OSSL_PARAM_BLD_DEF * sk) {
  OPENSSL_sk_zero((OPENSSL_STACK *)sk);
}

c_pp "__attribute__((unused))"
c_fn static inline OSSL_PARAM_BLD_DEF * sk_OSSL_PARAM_BLD_DEF_delete(struct stack_st_OSSL_PARAM_BLD_DEF * sk, int i) {
  return (OSSL_PARAM_BLD_DEF *)OPENSSL_sk_delete((OPENSSL_STACK *)sk, i);
}

c_pp "__attribute__((unused))"
c_fn static inline OSSL_PARAM_BLD_DEF * sk_OSSL_PARAM_BLD_DEF_delete_ptr(struct stack_st_OSSL_PARAM_BLD_DEF * sk, OSSL_PARAM_BLD_DEF * ptr) {
  return (OSSL_PARAM_BLD_DEF *)OPENSSL_sk_delete_ptr((OPENSSL_STACK *)sk, (const void *)ptr);
}

c_pp "__attribute__((unused))"
c_fn static inline int sk_OSSL_PARAM_BLD_DEF_push(struct stack_st_OSSL_PARAM_BLD_DEF * sk, OSSL_PARAM_BLD_DEF * ptr) {
  return OPENSSL_sk_push((OPENSSL_STACK *)sk, (const void *)ptr);
}

c_pp "__attribute__((unused))"
c_fn static inline int sk_OSSL_PARAM_BLD_DEF_unshift(struct stack_st_OSSL_PARAM_BLD_DEF * sk, OSSL_PARAM_BLD_DEF * ptr) {
  return OPENSSL_sk_unshift((OPENSSL_STACK *)sk, (const void *)ptr);
}

c_pp "__attribute__((unused))"
c_fn static inline OSSL_PARAM_BLD_DEF * sk_OSSL_PARAM_BLD_DEF_pop(struct stack_st_OSSL_PARAM_BLD_DEF * sk) {
  return (OSSL_PARAM_BLD_DEF *)OPENSSL_sk_pop((OPENSSL_STACK *)sk);
}

c_pp "__attribute__((unused))"
c_fn static inline OSSL_PARAM_BLD_DEF * sk_OSSL_PARAM_BLD_DEF_shift(struct stack_st_OSSL_PARAM_BLD_DEF * sk) {
  return (OSSL_PARAM_BLD_DEF *)OPENSSL_sk_shift((OPENSSL_STACK *)sk);
}

c_pp "__attribute__((unused))"
c_fn static inline void sk_OSSL_PARAM_BLD_DEF_pop_free(struct stack_st_OSSL_PARAM_BLD_DEF * sk, sk_OSSL_PARAM_BLD_DEF_freefunc freefunc) {
  OPENSSL_sk_freefunc_thunk f_thunk;
  f_thunk = (OPENSSL_sk_freefunc_thunk)sk_OSSL_PARAM_BLD_DEF_freefunc_thunk;
  sk = (struct stack_st_OSSL_PARAM_BLD_DEF *)OPENSSL_sk_set_thunks((OPENSSL_STACK *)sk, f_thunk);
  OPENSSL_sk_pop_free((OPENSSL_STACK *)sk, (OPENSSL_sk_freefunc)freefunc);
}

c_pp "__attribute__((unused))"
c_fn static inline int sk_OSSL_PARAM_BLD_DEF_insert(struct stack_st_OSSL_PARAM_BLD_DEF * sk, OSSL_PARAM_BLD_DEF * ptr, int idx) {
  return OPENSSL_sk_insert((OPENSSL_STACK *)sk, (const void *)ptr, idx);
}

c_pp "__attribute__((unused))"
c_fn static inline OSSL_PARAM_BLD_DEF * sk_OSSL_PARAM_BLD_DEF_set(struct stack_st_OSSL_PARAM_BLD_DEF * sk, int idx, OSSL_PARAM_BLD_DEF * ptr) {
  return (OSSL_PARAM_BLD_DEF *)OPENSSL_sk_set((OPENSSL_STACK *)sk, idx, (const void *)ptr);
}

c_pp "__attribute__((unused))"
c_fn static inline int sk_OSSL_PARAM_BLD_DEF_find(const struct stack_st_OSSL_PARAM_BLD_DEF * sk, OSSL_PARAM_BLD_DEF * ptr) {
  return OPENSSL_sk_find((const OPENSSL_STACK *)sk, (const void *)ptr);
}

c_pp "__attribute__((unused))"
c_fn static inline int sk_OSSL_PARAM_BLD_DEF_find_ex(const struct stack_st_OSSL_PARAM_BLD_DEF * sk, OSSL_PARAM_BLD_DEF * ptr) {
  return OPENSSL_sk_find_ex((const OPENSSL_STACK *)sk, (const void *)ptr);
}

c_pp "__attribute__((unused))"
c_fn static inline int sk_OSSL_PARAM_BLD_DEF_find_all(const struct stack_st_OSSL_PARAM_BLD_DEF * sk, OSSL_PARAM_BLD_DEF * ptr, int * pnum) {
  return OPENSSL_sk_find_all((const OPENSSL_STACK *)sk, (const void *)ptr, pnum);
}

c_pp "__attribute__((unused))"
c_fn static inline void sk_OSSL_PARAM_BLD_DEF_sort(struct stack_st_OSSL_PARAM_BLD_DEF * sk) {
  OPENSSL_sk_sort((OPENSSL_STACK *)sk);
}

c_pp "__attribute__((unused))"
c_fn static inline int sk_OSSL_PARAM_BLD_DEF_is_sorted(const struct stack_st_OSSL_PARAM_BLD_DEF * sk) {
  return OPENSSL_sk_is_sorted((const OPENSSL_STACK *)sk);
}

c_pp "__attribute__((unused))"
c_fn static inline struct stack_st_OSSL_PARAM_BLD_DEF * sk_OSSL_PARAM_BLD_DEF_dup(const struct stack_st_OSSL_PARAM_BLD_DEF * sk) {
  OPENSSL_STACK * ret = OPENSSL_sk_dup((const OPENSSL_STACK *)sk);
  OPENSSL_sk_freefunc_thunk f_thunk;
  f_thunk = (OPENSSL_sk_freefunc_thunk)sk_OSSL_PARAM_BLD_DEF_freefunc_thunk;
  OPENSSL_sk_set_cmp_thunks(ret, sk_OSSL_PARAM_BLD_DEF_cmpfunc_thunk);
  OPENSSL_sk_set_copy_thunks(ret, sk_OSSL_PARAM_BLD_DEF_copyfunc_thunk);
  return (struct stack_st_OSSL_PARAM_BLD_DEF *)OPENSSL_sk_set_thunks(ret, f_thunk);
}

c_pp "__attribute__((unused))"
c_fn static inline struct stack_st_OSSL_PARAM_BLD_DEF * sk_OSSL_PARAM_BLD_DEF_deep_copy(const struct stack_st_OSSL_PARAM_BLD_DEF * sk, sk_OSSL_PARAM_BLD_DEF_copyfunc copyfunc, sk_OSSL_PARAM_BLD_DEF_freefunc freefunc) {
  OPENSSL_STACK * ret = OPENSSL_sk_deep_copy((const OPENSSL_STACK *)sk, (OPENSSL_sk_copyfunc)copyfunc, (OPENSSL_sk_freefunc)freefunc);
  OPENSSL_sk_freefunc_thunk f_thunk;
  f_thunk = (OPENSSL_sk_freefunc_thunk)sk_OSSL_PARAM_BLD_DEF_freefunc_thunk;
  OPENSSL_sk_set_cmp_thunks(ret, sk_OSSL_PARAM_BLD_DEF_cmpfunc_thunk);
  OPENSSL_sk_set_copy_thunks(ret, sk_OSSL_PARAM_BLD_DEF_copyfunc_thunk);
  return (struct stack_st_OSSL_PARAM_BLD_DEF *)OPENSSL_sk_set_thunks(ret, f_thunk);
}

c_pp "__attribute__((unused))"
c_fn static inline sk_OSSL_PARAM_BLD_DEF_compfunc sk_OSSL_PARAM_BLD_DEF_set_cmp_func(struct stack_st_OSSL_PARAM_BLD_DEF * sk, sk_OSSL_PARAM_BLD_DEF_compfunc compare) {
  return (sk_OSSL_PARAM_BLD_DEF_compfunc)OPENSSL_sk_set_cmp_func((OPENSSL_STACK *)sk, (OPENSSL_sk_compfunc)compare);
}

c_struct ossl_param_bld_st {
  size_t total_blocks;
  size_t secure_blocks;
  struct stack_st_OSSL_PARAM_BLD_DEF * params;
};

c_fn static OSSL_PARAM_BLD_DEF * param_push(OSSL_PARAM_BLD * bld, const char * key, size_t size, size_t alloc, int type, int secure) {
  OSSL_PARAM_BLD_DEF * pd = CRYPTO_zalloc((sizeof((*pd))), "crypto/param_build.c", 55);
  if (pd == ((void *)0))
    return ((void *)0);
  pd->key = key;
  pd->type = type;
  pd->size = size;
  pd->alloc_blocks = ossl_param_bytes_to_blocks(alloc);
  if ((pd->secure = secure) != 0)
    bld->secure_blocks += pd->alloc_blocks;
  else
    bld->total_blocks += pd->alloc_blocks;
  if (sk_OSSL_PARAM_BLD_DEF_push(bld->params, pd) <= 0) {
    CRYPTO_free(pd, "crypto/param_build.c", 68);
    pd = ((void *)0);
  }
  return pd;
}

c_fn static int param_push_num(OSSL_PARAM_BLD * bld, const char * key, void * num, size_t size, int type) {
  OSSL_PARAM_BLD_DEF * pd = param_push(bld, key, size, size, type, 0);
  if (pd == ((void *)0)) {
    (ERR_new(), ERR_set_debug("crypto/param_build.c", 80, __func__), ERR_set_error)((15), ((258 | ((1 << 18L) | (2 << 18L)))), ((void *)0));
    return 0;
  }
  if (size > (sizeof((pd->num)))) {
    (ERR_new(), ERR_set_debug("crypto/param_build.c", 84, __func__), ERR_set_error)((15), (113), ((void *)0));
    return 0;
  }
  memcpy(&pd->num, num, size);
  return 1;
}

c_fn OSSL_PARAM_BLD * OSSL_PARAM_BLD_new(void) {
  OSSL_PARAM_BLD * r = CRYPTO_zalloc((sizeof(OSSL_PARAM_BLD)), "crypto/param_build.c", 93);
  if (r != ((void *)0)) {
    r->params = sk_OSSL_PARAM_BLD_DEF_new_null();
    if (r->params == ((void *)0)) {
      CRYPTO_free(r, "crypto/param_build.c", 98);
      r = ((void *)0);
    }
  }
  return r;
}

c_fn static void free_all_params(OSSL_PARAM_BLD * bld) {
  int i;
  int n = sk_OSSL_PARAM_BLD_DEF_num(bld->params);
  for (i = 0; i < n; i++)
    CRYPTO_free(sk_OSSL_PARAM_BLD_DEF_pop(bld->params), "crypto/param_build.c", 110);
}

c_fn void OSSL_PARAM_BLD_free(OSSL_PARAM_BLD * bld) {
  if (bld == ((void *)0))
    return;
  free_all_params(bld);
  sk_OSSL_PARAM_BLD_DEF_free(bld->params);
  CRYPTO_free(bld, "crypto/param_build.c", 119);
}

c_fn int OSSL_PARAM_BLD_push_int(OSSL_PARAM_BLD * bld, const char * key, int num) {
  if (bld == ((void *)0) || key == ((void *)0)) {
    (ERR_new(), ERR_set_debug("crypto/param_build.c", 125, __func__), ERR_set_error)((15), ((258 | ((1 << 18L) | (2 << 18L)))), ((void *)0));
    return 0;
  }
  return param_push_num(bld, key, &num, (sizeof((num))), 1);
}

c_fn int OSSL_PARAM_BLD_push_uint(OSSL_PARAM_BLD * bld, const char * key, unsigned int num) {
  if (bld == ((void *)0) || key == ((void *)0)) {
    (ERR_new(), ERR_set_debug("crypto/param_build.c", 136, __func__), ERR_set_error)((15), ((258 | ((1 << 18L) | (2 << 18L)))), ((void *)0));
    return 0;
  }
  return param_push_num(bld, key, &num, (sizeof((num))), 2);
}

c_fn int OSSL_PARAM_BLD_push_long(OSSL_PARAM_BLD * bld, const char * key, long num) {
  if (bld == ((void *)0) || key == ((void *)0)) {
    (ERR_new(), ERR_set_debug("crypto/param_build.c", 148, __func__), ERR_set_error)((15), ((258 | ((1 << 18L) | (2 << 18L)))), ((void *)0));
    return 0;
  }
  return param_push_num(bld, key, &num, (sizeof((num))), 1);
}

c_fn int OSSL_PARAM_BLD_push_ulong(OSSL_PARAM_BLD * bld, const char * key, unsigned long num) {
  if (bld == ((void *)0) || key == ((void *)0)) {
    (ERR_new(), ERR_set_debug("crypto/param_build.c", 159, __func__), ERR_set_error)((15), ((258 | ((1 << 18L) | (2 << 18L)))), ((void *)0));
    return 0;
  }
  return param_push_num(bld, key, &num, (sizeof((num))), 2);
}

c_fn int OSSL_PARAM_BLD_push_int32(OSSL_PARAM_BLD * bld, const char * key, int32_t num) {
  if (bld == ((void *)0) || key == ((void *)0)) {
    (ERR_new(), ERR_set_debug("crypto/param_build.c", 171, __func__), ERR_set_error)((15), ((258 | ((1 << 18L) | (2 << 18L)))), ((void *)0));
    return 0;
  }
  return param_push_num(bld, key, &num, (sizeof((num))), 1);
}

c_fn int OSSL_PARAM_BLD_push_uint32(OSSL_PARAM_BLD * bld, const char * key, uint32_t num) {
  if (bld == ((void *)0) || key == ((void *)0)) {
    (ERR_new(), ERR_set_debug("crypto/param_build.c", 182, __func__), ERR_set_error)((15), ((258 | ((1 << 18L) | (2 << 18L)))), ((void *)0));
    return 0;
  }
  return param_push_num(bld, key, &num, (sizeof((num))), 2);
}

c_fn int OSSL_PARAM_BLD_push_int64(OSSL_PARAM_BLD * bld, const char * key, int64_t num) {
  if (bld == ((void *)0) || key == ((void *)0)) {
    (ERR_new(), ERR_set_debug("crypto/param_build.c", 194, __func__), ERR_set_error)((15), ((258 | ((1 << 18L) | (2 << 18L)))), ((void *)0));
    return 0;
  }
  return param_push_num(bld, key, &num, (sizeof((num))), 1);
}

c_fn int OSSL_PARAM_BLD_push_uint64(OSSL_PARAM_BLD * bld, const char * key, uint64_t num) {
  if (bld == ((void *)0) || key == ((void *)0)) {
    (ERR_new(), ERR_set_debug("crypto/param_build.c", 205, __func__), ERR_set_error)((15), ((258 | ((1 << 18L) | (2 << 18L)))), ((void *)0));
    return 0;
  }
  return param_push_num(bld, key, &num, (sizeof((num))), 2);
}

c_fn int OSSL_PARAM_BLD_push_size_t(OSSL_PARAM_BLD * bld, const char * key, size_t num) {
  if (bld == ((void *)0) || key == ((void *)0)) {
    (ERR_new(), ERR_set_debug("crypto/param_build.c", 217, __func__), ERR_set_error)((15), ((258 | ((1 << 18L) | (2 << 18L)))), ((void *)0));
    return 0;
  }
  return param_push_num(bld, key, &num, (sizeof((num))), 2);
}

c_fn int OSSL_PARAM_BLD_push_time_t(OSSL_PARAM_BLD * bld, const char * key, time_t num) {
  if (bld == ((void *)0) || key == ((void *)0)) {
    (ERR_new(), ERR_set_debug("crypto/param_build.c", 229, __func__), ERR_set_error)((15), ((258 | ((1 << 18L) | (2 << 18L)))), ((void *)0));
    return 0;
  }
  return param_push_num(bld, key, &num, (sizeof((num))), 1);
}

c_fn int OSSL_PARAM_BLD_push_double(OSSL_PARAM_BLD * bld, const char * key, double num) {
  if (bld == ((void *)0) || key == ((void *)0)) {
    (ERR_new(), ERR_set_debug("crypto/param_build.c", 241, __func__), ERR_set_error)((15), ((258 | ((1 << 18L) | (2 << 18L)))), ((void *)0));
    return 0;
  }
  return param_push_num(bld, key, &num, (sizeof((num))), 3);
}

c_fn static int push_BN(OSSL_PARAM_BLD * bld, const char * key, const BIGNUM * bn, size_t sz, int type) {
  int n;
  int secure = 0;
  OSSL_PARAM_BLD_DEF * pd;
  if (bld == ((void *)0) || key == ((void *)0)) {
    (ERR_new(), ERR_set_debug("crypto/param_build.c", 255, __func__), ERR_set_error)((15), ((258 | ((1 << 18L) | (2 << 18L)))), ((void *)0));
    return 0;
  }
  if (!__builtin_expect(!!((type == 2 || type == 1) != 0), 1))
    return 0;
  if (bn != ((void *)0)) {
    if (type == 2 && BN_is_negative(bn)) {
      (ERR_new(), ERR_set_debug("crypto/param_build.c", 265, __func__), ERR_set_error)(15, (268 | (2 << 18L)), "Negative big numbers are unsupported for OSSL_PARAM_UNSIGNED_INTEGER");
      return 0;
    }
    n = ((BN_num_bits(bn) + 7) / 8);
    if (n < 0) {
      (ERR_new(), ERR_set_debug("crypto/param_build.c", 272, __func__), ERR_set_error)((15), (115), ((void *)0));
      return 0;
    }
    if (sz < (size_t)n) {
      (ERR_new(), ERR_set_debug("crypto/param_build.c", 276, __func__), ERR_set_error)((15), (116), ((void *)0));
      return 0;
    }
    if (BN_get_flags(bn, 8) == 8)
      secure = 1;
    if (sz == 0)
      sz++;
  }
  pd = param_push(bld, key, sz, sz, type, secure);
  if (pd == ((void *)0))
    return 0;
  pd->bn = bn;
  return 1;
}

c_fn int OSSL_PARAM_BLD_push_BN(OSSL_PARAM_BLD * bld, const char * key, const BIGNUM * bn) {
  if (bld == ((void *)0) || key == ((void *)0)) {
    (ERR_new(), ERR_set_debug("crypto/param_build.c", 297, __func__), ERR_set_error)((15), ((258 | ((1 << 18L) | (2 << 18L)))), ((void *)0));
    return 0;
  }
  if (bn != ((void *)0) && BN_is_negative(bn))
    return push_BN(bld, key, bn, ((BN_num_bits(bn) + 7) / 8) + 1, 1);
  return push_BN(bld, key, bn, bn == ((void *)0) ? 0 : ((BN_num_bits(bn) + 7) / 8), 2);
}

c_fn int OSSL_PARAM_BLD_push_BN_pad(OSSL_PARAM_BLD * bld, const char * key, const BIGNUM * bn, size_t sz) {
  if (bld == ((void *)0) || key == ((void *)0)) {
    (ERR_new(), ERR_set_debug("crypto/param_build.c", 312, __func__), ERR_set_error)((15), ((258 | ((1 << 18L) | (2 << 18L)))), ((void *)0));
    return 0;
  }
  if (bn != ((void *)0) && BN_is_negative(bn))
    return push_BN(bld, key, bn, ((BN_num_bits(bn) + 7) / 8), 1);
  return push_BN(bld, key, bn, sz, 2);
}

c_fn int OSSL_PARAM_BLD_push_utf8_string(OSSL_PARAM_BLD * bld, const char * key, const char * buf, size_t bsize) {
  OSSL_PARAM_BLD_DEF * pd;
  int secure;
  if (bld == ((void *)0) || key == ((void *)0) || buf == ((void *)0)) {
    (ERR_new(), ERR_set_debug("crypto/param_build.c", 329, __func__), ERR_set_error)((15), ((258 | ((1 << 18L) | (2 << 18L)))), ((void *)0));
    return 0;
  }
  if (bsize == 0)
    bsize = strlen(buf);
  secure = CRYPTO_secure_allocated(buf);
  pd = param_push(bld, key, bsize, bsize + 1, 4, secure);
  if (pd == ((void *)0))
    return 0;
  pd->string = buf;
  return 1;
}

c_fn int OSSL_PARAM_BLD_push_utf8_ptr(OSSL_PARAM_BLD * bld, const char * key, char * buf, size_t bsize) {
  OSSL_PARAM_BLD_DEF * pd;
  if (bld == ((void *)0) || key == ((void *)0) || buf == ((void *)0)) {
    (ERR_new(), ERR_set_debug("crypto/param_build.c", 349, __func__), ERR_set_error)((15), ((258 | ((1 << 18L) | (2 << 18L)))), ((void *)0));
    return 0;
  }
  if (bsize == 0)
    bsize = strlen(buf);
  pd = param_push(bld, key, bsize, (sizeof((buf))), 6, 0);
  if (pd == ((void *)0))
    return 0;
  pd->string = buf;
  return 1;
}

c_fn int OSSL_PARAM_BLD_push_octet_string(OSSL_PARAM_BLD * bld, const char * key, const void * buf, size_t bsize) {
  OSSL_PARAM_BLD_DEF * pd;
  int secure;
  if (bld == ((void *)0) || key == ((void *)0) || (buf == ((void *)0) && bsize != 0)) {
    (ERR_new(), ERR_set_debug("crypto/param_build.c", 369, __func__), ERR_set_error)((15), ((258 | ((1 << 18L) | (2 << 18L)))), ((void *)0));
    return 0;
  }
  secure = CRYPTO_secure_allocated(buf);
  pd = param_push(bld, key, bsize, bsize, 5, secure);
  if (pd == ((void *)0))
    return 0;
  pd->string = buf;
  return 1;
}

c_fn int OSSL_PARAM_BLD_push_octet_ptr(OSSL_PARAM_BLD * bld, const char * key, void * buf, size_t bsize) {
  OSSL_PARAM_BLD_DEF * pd;
  if (bld == ((void *)0) || key == ((void *)0) || (buf == ((void *)0) && bsize != 0)) {
    (ERR_new(), ERR_set_debug("crypto/param_build.c", 387, __func__), ERR_set_error)((15), ((258 | ((1 << 18L) | (2 << 18L)))), ((void *)0));
    return 0;
  }
  pd = param_push(bld, key, bsize, (sizeof((buf))), 7, 0);
  if (pd == ((void *)0))
    return 0;
  pd->string = buf;
  return 1;
}

c_fn static OSSL_PARAM * param_bld_convert(OSSL_PARAM_BLD * bld, OSSL_PARAM * param, OSSL_PARAM_ALIGNED_BLOCK * blk, OSSL_PARAM_ALIGNED_BLOCK * secure) {
  int i;
  int num = sk_OSSL_PARAM_BLD_DEF_num(bld->params);
  OSSL_PARAM_BLD_DEF * pd;
  void * p;
  for (i = 0; i < num; i++) {
    pd = sk_OSSL_PARAM_BLD_DEF_value(bld->params, i);
    param[i].key = pd->key;
    param[i].data_type = pd->type;
    param[i].data_size = pd->size;
    param[i].return_size = ((size_t)-1);
    if (pd->secure) {
      p = secure;
      secure += pd->alloc_blocks;
    } else {
      p = blk;
      blk += pd->alloc_blocks;
    }
    param[i].data = p;
    if (pd->bn != ((void *)0)) {
      if (pd->type == 2)
        BN_bn2nativepad(pd->bn, (unsigned char *)p, (int)pd->size);
      else
        BN_signed_bn2native(pd->bn, (unsigned char *)p, (int)pd->size);
    } else
      if (pd->type == 7 || pd->type == 6) {
        *(const void * *)p = pd->string;
      } else
        if (pd->type == 5 || pd->type == 4) {
          if (pd->string != ((void *)0))
            memcpy(p, pd->string, pd->size);
          else
            memset(p, 0, pd->size);
          if (pd->type == 4)
            ((char *)p)[pd->size] = '\x00';
        } else {
          if (pd->size > (sizeof((pd->num))))
            memset(p, 0, pd->size);
          else
            if (pd->size > 0)
              memcpy(p, &pd->num, pd->size);
        }
  }
  param[i] = OSSL_PARAM_construct_end();
  return param + i;
}

c_fn OSSL_PARAM * OSSL_PARAM_BLD_to_param(OSSL_PARAM_BLD * bld) {
  OSSL_PARAM_ALIGNED_BLOCK * blk;
  OSSL_PARAM_ALIGNED_BLOCK * s = ((void *)0);
  OSSL_PARAM * params;
  OSSL_PARAM * last;
  int num;
  size_t p_blks;
  size_t total;
  size_t ss;
  if (bld == ((void *)0)) {
    (ERR_new(), ERR_set_debug("crypto/param_build.c", 459, __func__), ERR_set_error)((15), ((258 | ((1 << 18L) | (2 << 18L)))), ((void *)0));
    return 0;
  }
  num = sk_OSSL_PARAM_BLD_DEF_num(bld->params);
  p_blks = ossl_param_bytes_to_blocks((1 + num) * (sizeof((*params))));
  total = (sizeof(OSSL_PARAM_ALIGNED_BLOCK)) * (p_blks + bld->total_blocks);
  ss = (sizeof(OSSL_PARAM_ALIGNED_BLOCK)) * bld->secure_blocks;
  if (ss > 0) {
    s = CRYPTO_secure_malloc(ss, "crypto/param_build.c", 469);
    if (s == ((void *)0)) {
      (ERR_new(), ERR_set_debug("crypto/param_build.c", 471, __func__), ERR_set_error)((15), (111), ((void *)0));
      return ((void *)0);
    }
  }
  params = CRYPTO_malloc(total, "crypto/param_build.c", 475);
  if (params == ((void *)0)) {
    CRYPTO_secure_free(s, "crypto/param_build.c", 477);
    return ((void *)0);
  }
  blk = p_blks + (OSSL_PARAM_ALIGNED_BLOCK *)(params);
  last = param_bld_convert(bld, params, blk, s);
  ossl_param_set_secure_block(last, s, ss);
  last->return_size = total;
  bld->total_blocks = 0;
  bld->secure_blocks = 0;
  free_all_params(bld);
  return params;
}

c_tu_end sourceTU

end OpenSSL.Crypto.ParamBuild
