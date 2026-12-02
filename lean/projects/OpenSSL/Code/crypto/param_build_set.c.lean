import C99.DSL

set_option maxRecDepth 2000000
set_option maxHeartbeats 0

namespace OpenSSL.Crypto.ParamBuildSet

open C99

c_tu_begin sourceTU "crypto/param_build_set.c"


c_typedef unsigned long size_t;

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

c_fwd struct stack_st_BIGNUM_const;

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

c_proto OSSL_PARAM * OSSL_PARAM_locate(OSSL_PARAM * p, const char * key);

c_proto int OSSL_PARAM_set_int(OSSL_PARAM * p, int val);

c_proto int OSSL_PARAM_set_long(OSSL_PARAM * p, long val);

c_proto int OSSL_PARAM_set_BN(OSSL_PARAM * p, const BIGNUM * val);

c_proto int OSSL_PARAM_set_utf8_string(OSSL_PARAM * p, const char * val);

c_proto int OSSL_PARAM_set_octet_string(OSSL_PARAM * p, const void * val, size_t len);

c_proto int OSSL_PARAM_BLD_push_int(OSSL_PARAM_BLD * bld, const char * key, int val);

c_proto int OSSL_PARAM_BLD_push_long(OSSL_PARAM_BLD * bld, const char * key, long val);

c_proto int OSSL_PARAM_BLD_push_BN(OSSL_PARAM_BLD * bld, const char * key, const BIGNUM * bn);

c_proto int OSSL_PARAM_BLD_push_BN_pad(OSSL_PARAM_BLD * bld, const char * key, const BIGNUM * bn, size_t sz);

c_proto int OSSL_PARAM_BLD_push_utf8_string(OSSL_PARAM_BLD * bld, const char * key, const char * buf, size_t bsize);

c_proto int OSSL_PARAM_BLD_push_octet_string(OSSL_PARAM_BLD * bld, const char * key, const void * buf, size_t bsize);

c_proto void ERR_new(void);

c_proto void ERR_set_debug(const char * file, int line, const char * func);

c_proto void ERR_set_error(int lib, int reason, const char * fmt, ...);

c_fwd struct stack_st_BIGNUM_const;

c_typedef int (*sk_BIGNUM_const_compfunc)(const BIGNUM *const *, const BIGNUM *const *);

c_typedef void (*sk_BIGNUM_const_freefunc)(BIGNUM *);

c_typedef BIGNUM * (*sk_BIGNUM_const_copyfunc)(const BIGNUM *);

c_fn static inline void sk_BIGNUM_const_freefunc_thunk(OPENSSL_sk_freefunc freefunc_arg, void * ptr) {
  sk_BIGNUM_const_freefunc freefunc = (sk_BIGNUM_const_freefunc)freefunc_arg;
  freefunc((BIGNUM *)ptr);
}

c_fn static inline void * sk_BIGNUM_const_copyfunc_thunk(OPENSSL_sk_copyfunc copyfunc_arg, const void * ptr) {
  sk_BIGNUM_const_copyfunc copyfunc = (sk_BIGNUM_const_copyfunc)copyfunc_arg;
  return (void *)copyfunc((const BIGNUM *)ptr);
}

c_fn static inline int sk_BIGNUM_const_cmpfunc_thunk(int (*cmp)(const void *, const void *), const void * a, const void * b) {
  int (*realcmp)(const BIGNUM *const *, const BIGNUM *const *) = (int (*)(const BIGNUM *const *, const BIGNUM *const *))(cmp);
  const BIGNUM *const * at = (const BIGNUM *const *)a;
  const BIGNUM *const * bt = (const BIGNUM *const *)b;
  return realcmp(at, bt);
}

c_pp "__attribute__((unused))"
c_fn static inline int sk_BIGNUM_const_num(const struct stack_st_BIGNUM_const * sk) {
  return OPENSSL_sk_num((const OPENSSL_STACK *)sk);
}

c_pp "__attribute__((unused))"
c_fn static inline const BIGNUM * sk_BIGNUM_const_value(const struct stack_st_BIGNUM_const * sk, int idx) {
  return (const BIGNUM *)OPENSSL_sk_value((const OPENSSL_STACK *)sk, idx);
}

c_pp "__attribute__((unused))"
c_fn static inline struct stack_st_BIGNUM_const * sk_BIGNUM_const_new(sk_BIGNUM_const_compfunc compare) {
  OPENSSL_STACK * ret = OPENSSL_sk_new((OPENSSL_sk_compfunc)compare);
  OPENSSL_sk_freefunc_thunk f_thunk;
  f_thunk = (OPENSSL_sk_freefunc_thunk)sk_BIGNUM_const_freefunc_thunk;
  OPENSSL_sk_set_cmp_thunks(ret, sk_BIGNUM_const_cmpfunc_thunk);
  OPENSSL_sk_set_copy_thunks(ret, sk_BIGNUM_const_copyfunc_thunk);
  return (struct stack_st_BIGNUM_const *)OPENSSL_sk_set_thunks(ret, f_thunk);
}

c_pp "__attribute__((unused))"
c_fn static inline struct stack_st_BIGNUM_const * sk_BIGNUM_const_new_null(void) {
  OPENSSL_STACK * ret = OPENSSL_sk_new_null();
  OPENSSL_sk_freefunc_thunk f_thunk;
  f_thunk = (OPENSSL_sk_freefunc_thunk)sk_BIGNUM_const_freefunc_thunk;
  OPENSSL_sk_set_cmp_thunks(ret, sk_BIGNUM_const_cmpfunc_thunk);
  OPENSSL_sk_set_copy_thunks(ret, sk_BIGNUM_const_copyfunc_thunk);
  return (struct stack_st_BIGNUM_const *)OPENSSL_sk_set_thunks(ret, f_thunk);
}

c_pp "__attribute__((unused))"
c_fn static inline struct stack_st_BIGNUM_const * sk_BIGNUM_const_new_reserve(sk_BIGNUM_const_compfunc compare, int n) {
  OPENSSL_STACK * ret = OPENSSL_sk_new_reserve((OPENSSL_sk_compfunc)compare, n);
  OPENSSL_sk_freefunc_thunk f_thunk;
  f_thunk = (OPENSSL_sk_freefunc_thunk)sk_BIGNUM_const_freefunc_thunk;
  OPENSSL_sk_set_cmp_thunks(ret, sk_BIGNUM_const_cmpfunc_thunk);
  OPENSSL_sk_set_copy_thunks(ret, sk_BIGNUM_const_copyfunc_thunk);
  return (struct stack_st_BIGNUM_const *)OPENSSL_sk_set_thunks(ret, f_thunk);
}

c_pp "__attribute__((unused))"
c_fn static inline int sk_BIGNUM_const_reserve(struct stack_st_BIGNUM_const * sk, int n) {
  return OPENSSL_sk_reserve((OPENSSL_STACK *)sk, n);
}

c_pp "__attribute__((unused))"
c_fn static inline void sk_BIGNUM_const_free(struct stack_st_BIGNUM_const * sk) {
  OPENSSL_sk_free((OPENSSL_STACK *)sk);
}

c_pp "__attribute__((unused))"
c_fn static inline void sk_BIGNUM_const_zero(struct stack_st_BIGNUM_const * sk) {
  OPENSSL_sk_zero((OPENSSL_STACK *)sk);
}

c_pp "__attribute__((unused))"
c_fn static inline const BIGNUM * sk_BIGNUM_const_delete(struct stack_st_BIGNUM_const * sk, int i) {
  return (const BIGNUM *)OPENSSL_sk_delete((OPENSSL_STACK *)sk, i);
}

c_pp "__attribute__((unused))"
c_fn static inline const BIGNUM * sk_BIGNUM_const_delete_ptr(struct stack_st_BIGNUM_const * sk, const BIGNUM * ptr) {
  return (const BIGNUM *)OPENSSL_sk_delete_ptr((OPENSSL_STACK *)sk, (const void *)ptr);
}

c_pp "__attribute__((unused))"
c_fn static inline int sk_BIGNUM_const_push(struct stack_st_BIGNUM_const * sk, const BIGNUM * ptr) {
  return OPENSSL_sk_push((OPENSSL_STACK *)sk, (const void *)ptr);
}

c_pp "__attribute__((unused))"
c_fn static inline int sk_BIGNUM_const_unshift(struct stack_st_BIGNUM_const * sk, const BIGNUM * ptr) {
  return OPENSSL_sk_unshift((OPENSSL_STACK *)sk, (const void *)ptr);
}

c_pp "__attribute__((unused))"
c_fn static inline const BIGNUM * sk_BIGNUM_const_pop(struct stack_st_BIGNUM_const * sk) {
  return (const BIGNUM *)OPENSSL_sk_pop((OPENSSL_STACK *)sk);
}

c_pp "__attribute__((unused))"
c_fn static inline const BIGNUM * sk_BIGNUM_const_shift(struct stack_st_BIGNUM_const * sk) {
  return (const BIGNUM *)OPENSSL_sk_shift((OPENSSL_STACK *)sk);
}

c_pp "__attribute__((unused))"
c_fn static inline void sk_BIGNUM_const_pop_free(struct stack_st_BIGNUM_const * sk, sk_BIGNUM_const_freefunc freefunc) {
  OPENSSL_sk_freefunc_thunk f_thunk;
  f_thunk = (OPENSSL_sk_freefunc_thunk)sk_BIGNUM_const_freefunc_thunk;
  sk = (struct stack_st_BIGNUM_const *)OPENSSL_sk_set_thunks((OPENSSL_STACK *)sk, f_thunk);
  OPENSSL_sk_pop_free((OPENSSL_STACK *)sk, (OPENSSL_sk_freefunc)freefunc);
}

c_pp "__attribute__((unused))"
c_fn static inline int sk_BIGNUM_const_insert(struct stack_st_BIGNUM_const * sk, const BIGNUM * ptr, int idx) {
  return OPENSSL_sk_insert((OPENSSL_STACK *)sk, (const void *)ptr, idx);
}

c_pp "__attribute__((unused))"
c_fn static inline const BIGNUM * sk_BIGNUM_const_set(struct stack_st_BIGNUM_const * sk, int idx, const BIGNUM * ptr) {
  return (const BIGNUM *)OPENSSL_sk_set((OPENSSL_STACK *)sk, idx, (const void *)ptr);
}

c_pp "__attribute__((unused))"
c_fn static inline int sk_BIGNUM_const_find(const struct stack_st_BIGNUM_const * sk, const BIGNUM * ptr) {
  return OPENSSL_sk_find((const OPENSSL_STACK *)sk, (const void *)ptr);
}

c_pp "__attribute__((unused))"
c_fn static inline int sk_BIGNUM_const_find_ex(const struct stack_st_BIGNUM_const * sk, const BIGNUM * ptr) {
  return OPENSSL_sk_find_ex((const OPENSSL_STACK *)sk, (const void *)ptr);
}

c_pp "__attribute__((unused))"
c_fn static inline int sk_BIGNUM_const_find_all(const struct stack_st_BIGNUM_const * sk, const BIGNUM * ptr, int * pnum) {
  return OPENSSL_sk_find_all((const OPENSSL_STACK *)sk, (const void *)ptr, pnum);
}

c_pp "__attribute__((unused))"
c_fn static inline void sk_BIGNUM_const_sort(struct stack_st_BIGNUM_const * sk) {
  OPENSSL_sk_sort((OPENSSL_STACK *)sk);
}

c_pp "__attribute__((unused))"
c_fn static inline int sk_BIGNUM_const_is_sorted(const struct stack_st_BIGNUM_const * sk) {
  return OPENSSL_sk_is_sorted((const OPENSSL_STACK *)sk);
}

c_pp "__attribute__((unused))"
c_fn static inline struct stack_st_BIGNUM_const * sk_BIGNUM_const_dup(const struct stack_st_BIGNUM_const * sk) {
  OPENSSL_STACK * ret = OPENSSL_sk_dup((const OPENSSL_STACK *)sk);
  OPENSSL_sk_freefunc_thunk f_thunk;
  f_thunk = (OPENSSL_sk_freefunc_thunk)sk_BIGNUM_const_freefunc_thunk;
  OPENSSL_sk_set_cmp_thunks(ret, sk_BIGNUM_const_cmpfunc_thunk);
  OPENSSL_sk_set_copy_thunks(ret, sk_BIGNUM_const_copyfunc_thunk);
  return (struct stack_st_BIGNUM_const *)OPENSSL_sk_set_thunks(ret, f_thunk);
}

c_pp "__attribute__((unused))"
c_fn static inline struct stack_st_BIGNUM_const * sk_BIGNUM_const_deep_copy(const struct stack_st_BIGNUM_const * sk, sk_BIGNUM_const_copyfunc copyfunc, sk_BIGNUM_const_freefunc freefunc) {
  OPENSSL_STACK * ret = OPENSSL_sk_deep_copy((const OPENSSL_STACK *)sk, (OPENSSL_sk_copyfunc)copyfunc, (OPENSSL_sk_freefunc)freefunc);
  OPENSSL_sk_freefunc_thunk f_thunk;
  f_thunk = (OPENSSL_sk_freefunc_thunk)sk_BIGNUM_const_freefunc_thunk;
  OPENSSL_sk_set_cmp_thunks(ret, sk_BIGNUM_const_cmpfunc_thunk);
  OPENSSL_sk_set_copy_thunks(ret, sk_BIGNUM_const_copyfunc_thunk);
  return (struct stack_st_BIGNUM_const *)OPENSSL_sk_set_thunks(ret, f_thunk);
}

c_pp "__attribute__((unused))"
c_fn static inline sk_BIGNUM_const_compfunc sk_BIGNUM_const_set_cmp_func(struct stack_st_BIGNUM_const * sk, sk_BIGNUM_const_compfunc compare) {
  return (sk_BIGNUM_const_compfunc)OPENSSL_sk_set_cmp_func((OPENSSL_STACK *)sk, (OPENSSL_sk_compfunc)compare);
}

c_fn int ossl_param_build_set_int(OSSL_PARAM_BLD * bld, OSSL_PARAM * p, const char * key, int num) {
  if (bld != ((void *)0))
    return OSSL_PARAM_BLD_push_int(bld, key, num);
  p = OSSL_PARAM_locate(p, key);
  if (p != ((void *)0))
    return OSSL_PARAM_set_int(p, num);
  return 1;
}

c_fn int ossl_param_build_set_long(OSSL_PARAM_BLD * bld, OSSL_PARAM * p, const char * key, long num) {
  if (bld != ((void *)0))
    return OSSL_PARAM_BLD_push_long(bld, key, num);
  p = OSSL_PARAM_locate(p, key);
  if (p != ((void *)0))
    return OSSL_PARAM_set_long(p, num);
  return 1;
}

c_fn int ossl_param_build_set_utf8_string(OSSL_PARAM_BLD * bld, OSSL_PARAM * p, const char * key, const char * buf) {
  if (bld != ((void *)0))
    return OSSL_PARAM_BLD_push_utf8_string(bld, key, buf, 0);
  p = OSSL_PARAM_locate(p, key);
  if (p != ((void *)0))
    return OSSL_PARAM_set_utf8_string(p, buf);
  return 1;
}

c_fn int ossl_param_build_set_octet_string(OSSL_PARAM_BLD * bld, OSSL_PARAM * p, const char * key, const unsigned char * data, size_t data_len) {
  if (bld != ((void *)0))
    return OSSL_PARAM_BLD_push_octet_string(bld, key, data, data_len);
  p = OSSL_PARAM_locate(p, key);
  if (p != ((void *)0))
    return OSSL_PARAM_set_octet_string(p, data, data_len);
  return 1;
}

c_fn int ossl_param_build_set_bn_pad(OSSL_PARAM_BLD * bld, OSSL_PARAM * p, const char * key, const BIGNUM * bn, size_t sz) {
  if (bld != ((void *)0))
    return OSSL_PARAM_BLD_push_BN_pad(bld, key, bn, sz);
  p = OSSL_PARAM_locate(p, key);
  if (p != ((void *)0)) {
    if (p->data == ((void *)0)) {
      p->return_size = sz;
      return 1;
    }
    if (sz > p->data_size) {
      (ERR_new(), ERR_set_debug("crypto/param_build_set.c", 82, __func__), ERR_set_error)((15), (116), ((void *)0));
      return 0;
    }
    p->data_size = sz;
    return OSSL_PARAM_set_BN(p, bn);
  }
  return 1;
}

c_fn int ossl_param_build_set_bn(OSSL_PARAM_BLD * bld, OSSL_PARAM * p, const char * key, const BIGNUM * bn) {
  if (bld != ((void *)0))
    return OSSL_PARAM_BLD_push_BN(bld, key, bn);
  p = OSSL_PARAM_locate(p, key);
  if (p != ((void *)0))
    return OSSL_PARAM_set_BN(p, bn) > 0;
  return 1;
}

c_tu_end sourceTU

end OpenSSL.Crypto.ParamBuildSet
