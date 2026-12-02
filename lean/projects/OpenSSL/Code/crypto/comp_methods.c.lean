import C99.DSL

set_option maxRecDepth 2000000
set_option maxHeartbeats 0

namespace OpenSSL.Crypto.CompMethods

open C99

c_tu_begin sourceTU "crypto/comp_methods.c"


c_typedef unsigned long size_t;

c_fwd struct stack_st;

c_typedef struct stack_st OPENSSL_STACK;

c_typedef int (*OPENSSL_sk_compfunc)(const void *, const void *);

c_typedef void (*OPENSSL_sk_freefunc)(void *);

c_typedef void (*OPENSSL_sk_freefunc_thunk)(OPENSSL_sk_freefunc, void *);

c_typedef void * (*OPENSSL_sk_copyfunc)(const void *);

c_typedef void * (*OPENSSL_sk_copyfunc_thunk)(OPENSSL_sk_copyfunc, const void *);

c_proto OPENSSL_STACK * OPENSSL_sk_new(OPENSSL_sk_compfunc cmp);

c_proto OPENSSL_STACK * OPENSSL_sk_set_thunks(OPENSSL_STACK * st, OPENSSL_sk_freefunc_thunk f_thunk);

c_typedef int (*c2lean_fp_1)(const void *, const void *);

c_proto OPENSSL_STACK * OPENSSL_sk_set_cmp_thunks(OPENSSL_STACK * st, int (*c_thunk)(c2lean_fp_1, const void *, const void *));

c_proto OPENSSL_STACK * OPENSSL_sk_set_copy_thunks(OPENSSL_STACK * st, OPENSSL_sk_copyfunc_thunk cp_thunk);

c_proto void OPENSSL_sk_pop_free(OPENSSL_STACK * st, OPENSSL_sk_freefunc func);

c_proto int OPENSSL_sk_push(OPENSSL_STACK * st, const void * data);

c_fwd struct comp_method_st;

c_typedef struct comp_method_st COMP_METHOD;

c_pp "void * CRYPTO_malloc(size_t, const char *, int) __attribute__((malloc));"
c_proto void * CRYPTO_malloc(size_t num, const char * file, int line);

c_proto void CRYPTO_free(void * ptr, const char * file, int line);

c_proto int COMP_get_type(const COMP_METHOD * meth);

c_proto const char * COMP_get_name(const COMP_METHOD * meth);

c_proto COMP_METHOD * COMP_zlib(void);

c_fwd struct ssl_comp_st;

c_typedef struct ssl_comp_st SSL_COMP;

c_fwd struct stack_st_SSL_COMP;

c_typedef int (*sk_SSL_COMP_compfunc)(const SSL_COMP *const *, const SSL_COMP *const *);

c_typedef void (*sk_SSL_COMP_freefunc)(SSL_COMP *);

c_typedef SSL_COMP * (*sk_SSL_COMP_copyfunc)(const SSL_COMP *);

c_fn static inline void sk_SSL_COMP_freefunc_thunk(OPENSSL_sk_freefunc freefunc_arg, void * ptr) {
  sk_SSL_COMP_freefunc freefunc = (sk_SSL_COMP_freefunc)freefunc_arg;
  freefunc((SSL_COMP *)ptr);
}

c_fn static inline void * sk_SSL_COMP_copyfunc_thunk(OPENSSL_sk_copyfunc copyfunc_arg, const void * ptr) {
  sk_SSL_COMP_copyfunc copyfunc = (sk_SSL_COMP_copyfunc)copyfunc_arg;
  return (void *)copyfunc((const SSL_COMP *)ptr);
}

c_fn static inline int sk_SSL_COMP_cmpfunc_thunk(int (*cmp)(const void *, const void *), const void * a, const void * b) {
  int (*realcmp)(const SSL_COMP *const *, const SSL_COMP *const *) = (int (*)(const SSL_COMP *const *, const SSL_COMP *const *))(cmp);
  const SSL_COMP *const * at = (const SSL_COMP *const *)a;
  const SSL_COMP *const * bt = (const SSL_COMP *const *)b;
  return realcmp(at, bt);
}

c_pp "__attribute__((unused))"
c_fn static inline SSL_COMP * ossl_check_SSL_COMP_type(SSL_COMP * ptr) {
  return ptr;
}

c_pp "__attribute__((unused))"
c_fn static inline OPENSSL_STACK * ossl_check_SSL_COMP_sk_type(struct stack_st_SSL_COMP * sk) {
  return (OPENSSL_STACK *)sk;
}

c_pp "__attribute__((unused))"
c_fn static inline OPENSSL_sk_compfunc ossl_check_SSL_COMP_compfunc_type(sk_SSL_COMP_compfunc cmp) {
  return (OPENSSL_sk_compfunc)cmp;
}

c_pp "__attribute__((unused))"
c_fn static inline OPENSSL_sk_freefunc ossl_check_SSL_COMP_freefunc_type(sk_SSL_COMP_freefunc fr) {
  return (OPENSSL_sk_freefunc)fr;
}

c_struct ssl_comp_st {
  int id;
  const char * name;
  COMP_METHOD * method;
};

c_fn static int sk_comp_cmp(const SSL_COMP *const * a, const SSL_COMP *const * b) {
  return ((*a)->id - (*b)->id);
}

c_fn struct stack_st_SSL_COMP * ossl_load_builtin_compressions(void) {
  struct stack_st_SSL_COMP * comp_methods = ((void *)0);
  SSL_COMP * comp = ((void *)0);
  COMP_METHOD * method = COMP_zlib();
  comp_methods = ((struct stack_st_SSL_COMP *)OPENSSL_sk_set_thunks(OPENSSL_sk_set_copy_thunks(OPENSSL_sk_set_cmp_thunks(OPENSSL_sk_new(ossl_check_SSL_COMP_compfunc_type(sk_comp_cmp)), sk_SSL_COMP_cmpfunc_thunk), sk_SSL_COMP_copyfunc_thunk), sk_SSL_COMP_freefunc_thunk));
  if (COMP_get_type(method) != 0 && comp_methods != ((void *)0)) {
    comp = CRYPTO_malloc((sizeof((*comp))), "crypto/comp_methods.c", 38);
    if (comp != ((void *)0)) {
      comp->method = method;
      comp->id = 1;
      comp->name = COMP_get_name(method);
      if (!OPENSSL_sk_push(ossl_check_SSL_COMP_sk_type(comp_methods), ossl_check_SSL_COMP_type(comp)))
        CRYPTO_free(comp, "crypto/comp_methods.c", 44);
    }
  }
  return comp_methods;
}

c_fn static void cmeth_free(SSL_COMP * cm) {
  CRYPTO_free(cm, "crypto/comp_methods.c", 53);
}

c_fn void ossl_free_compression_methods_int(struct stack_st_SSL_COMP * methods) {
  OPENSSL_sk_pop_free(ossl_check_SSL_COMP_sk_type(methods), ossl_check_SSL_COMP_freefunc_type(cmeth_free));
}

c_tu_end sourceTU

end OpenSSL.Crypto.CompMethods
