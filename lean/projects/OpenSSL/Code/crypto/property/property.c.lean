import C99.DSL

set_option maxRecDepth 2000000
set_option maxHeartbeats 0

namespace OpenSSL.CryptoProperty.Property

open C99

c_tu_begin sourceTU "crypto/property/property.c"


c_typedef unsigned long size_t;

c_pp "extern char * strcpy(char *restrict, const char *restrict) __attribute__((nothrow, nonnull(1, 2)));"
c_proto extern char * strcpy(char * __dest, const char * __src);

c_pp "extern int strcmp(const char *, const char *) __attribute__((nothrow, pure, nonnull(1, 2)));"
c_proto extern int strcmp(const char * __s1, const char * __s2);

c_pp "extern unsigned long strlen(const char *) __attribute__((nothrow, pure, nonnull(1)));"
c_proto extern unsigned long strlen(const char * __s);

c_typedef long __int64_t;

c_typedef unsigned long __uint64_t;

c_typedef unsigned long __uintmax_t;

c_typedef __int64_t int64_t;

c_typedef __uint64_t uint64_t;

c_typedef __uintmax_t uintmax_t;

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

c_fwd struct ossl_provider_st;

c_typedef struct ossl_provider_st OSSL_PROVIDER;

c_fwd struct bio_st;

c_typedef struct bio_st BIO;

c_fwd struct ossl_init_settings_st;

c_typedef struct ossl_init_settings_st OPENSSL_INIT_SETTINGS;

c_fwd struct ossl_lib_ctx_st;

c_typedef struct ossl_lib_ctx_st OSSL_LIB_CTX;

c_typedef void CRYPTO_RWLOCK;

c_proto CRYPTO_RWLOCK * CRYPTO_THREAD_lock_new(void);

c_proto int CRYPTO_THREAD_read_lock(CRYPTO_RWLOCK * lock);

c_proto int CRYPTO_THREAD_write_lock(CRYPTO_RWLOCK * lock);

c_proto int CRYPTO_THREAD_unlock(CRYPTO_RWLOCK * lock);

c_proto void CRYPTO_THREAD_lock_free(CRYPTO_RWLOCK * lock);

c_proto int CRYPTO_atomic_load_int(int * val, int * ret, CRYPTO_RWLOCK * lock);

c_proto int CRYPTO_atomic_store_int(int * dst, int val, CRYPTO_RWLOCK * lock);

c_proto int CRYPTO_atomic_load_ptr(void * * ptr, void * * ret, CRYPTO_RWLOCK * lock);

c_proto int CRYPTO_atomic_store_ptr(void * * dst, void * * val, CRYPTO_RWLOCK * lock);

c_proto int CRYPTO_atomic_cmp_exch_ptr(void * * ptr, void * * expect, void * desire, CRYPTO_RWLOCK * lock, int * lock_failed);

c_pp "void * CRYPTO_malloc(size_t, const char *, int) __attribute__((malloc));"
c_proto void * CRYPTO_malloc(size_t num, const char * file, int line);

c_pp "void * CRYPTO_zalloc(size_t, const char *, int) __attribute__((malloc));"
c_proto void * CRYPTO_zalloc(size_t num, const char * file, int line);

c_pp "void * CRYPTO_calloc(size_t, size_t, const char *, int) __attribute__((malloc));"
c_proto void * CRYPTO_calloc(size_t num, size_t size, const char * file, int line);

c_proto void * CRYPTO_memdup(const void * str, size_t siz, const char * file, int line);

c_proto void CRYPTO_free(void * ptr, const char * file, int line);

c_proto int OPENSSL_init_crypto(uint64_t opts, const OPENSSL_INIT_SETTINGS * settings);

c_proto int BIO_printf(BIO * bio, const char * format, ...);

c_proto int ossl_lib_ctx_is_default(OSSL_LIB_CTX * ctx);

c_proto void * ossl_lib_ctx_get_data(OSSL_LIB_CTX * arg0, int arg1);

c_fwd struct ossl_method_store_st;

c_typedef struct ossl_method_store_st OSSL_METHOD_STORE;

c_fwd struct ossl_property_list_st;

c_typedef struct ossl_property_list_st OSSL_PROPERTY_LIST;

c_typedef enum { OSSL_PROPERTY_TYPE_STRING, OSSL_PROPERTY_TYPE_NUMBER, OSSL_PROPERTY_TYPE_VALUE_UNDEFINED } OSSL_PROPERTY_TYPE;

c_fwd struct ossl_property_definition_st;

c_typedef struct ossl_property_definition_st OSSL_PROPERTY_DEFINITION;

c_proto OSSL_PROPERTY_LIST * ossl_parse_property(OSSL_LIB_CTX * ctx, const char * defn);

c_proto OSSL_PROPERTY_LIST * ossl_parse_query(OSSL_LIB_CTX * ctx, const char * s, int create_values);

c_proto int ossl_property_match_count(const OSSL_PROPERTY_LIST * query, const OSSL_PROPERTY_LIST * defn);

c_proto void ossl_property_free(OSSL_PROPERTY_LIST * p);

c_proto void ossl_method_store_free(OSSL_METHOD_STORE * store);

c_proto OSSL_PROPERTY_LIST * * ossl_ctx_global_properties(OSSL_LIB_CTX * ctx, int loadconfig);

c_proto OSSL_PROPERTY_LIST * ossl_property_merge(const OSSL_PROPERTY_LIST * a, const OSSL_PROPERTY_LIST * b);

c_proto size_t ossl_property_list_to_string(OSSL_LIB_CTX * ctx, const OSSL_PROPERTY_LIST * list, char * buf, size_t bufsize);

c_proto const char * ossl_provider_name(const OSSL_PROVIDER * prov);

c_fwd struct sparse_array_st;

c_typedef struct sparse_array_st OPENSSL_SA;

c_proto OPENSSL_SA * ossl_sa_new(void);

c_proto void ossl_sa_free(OPENSSL_SA * sa);

c_proto void ossl_sa_free_leaves(OPENSSL_SA * sa);

c_proto size_t ossl_sa_num(const OPENSSL_SA * sa);

c_proto void ossl_sa_doall_arg(const OPENSSL_SA * sa, void (*leaf)(ossl_uintmax_t, void *, void *), void * arg2);

c_proto void * ossl_sa_get(const OPENSSL_SA * sa, ossl_uintmax_t n);

c_proto int ossl_sa_set(OPENSSL_SA * sa, ossl_uintmax_t n, void * val);

c_typedef int OSSL_PROPERTY_IDX;

c_typedef enum { OSSL_PROPERTY_OPER_EQ, OSSL_PROPERTY_OPER_NE, OSSL_PROPERTY_OVERRIDE } OSSL_PROPERTY_OPER;

c_struct ossl_property_definition_st {
  OSSL_PROPERTY_IDX name_idx;
  OSSL_PROPERTY_TYPE type;
  OSSL_PROPERTY_OPER oper;
  unsigned int optional : 1;
  union {
    int64_t int_val;
    OSSL_PROPERTY_IDX str_val;
  } v;
};

c_struct ossl_property_list_st {
  int num_properties;
  unsigned int has_optional : 1;
  OSSL_PROPERTY_DEFINITION properties[1];
};

c_proto int ossl_property_has_optional(const OSSL_PROPERTY_LIST * query);

c_proto OSSL_PROPERTY_LIST * ossl_prop_defn_get(OSSL_LIB_CTX * ctx, const char * prop);

c_proto int ossl_prop_defn_set(OSSL_LIB_CTX * ctx, const char * prop, OSSL_PROPERTY_LIST * * pl);

c_typedef struct {
  void * method;
  int (*up_ref)(void *);
  void (*free)(void *);
} METHOD;

c_typedef struct {
  int archived;
  const OSSL_PROVIDER * provider;
  OSSL_PROPERTY_LIST * properties;
  METHOD method;
} IMPLEMENTATION;

c_fwd struct stack_st_IMPLEMENTATION;

c_typedef int (*sk_IMPLEMENTATION_compfunc)(const IMPLEMENTATION *const *, const IMPLEMENTATION *const *);

c_typedef void (*sk_IMPLEMENTATION_freefunc)(IMPLEMENTATION *);

c_typedef IMPLEMENTATION * (*sk_IMPLEMENTATION_copyfunc)(const IMPLEMENTATION *);

c_fn static inline void sk_IMPLEMENTATION_freefunc_thunk(OPENSSL_sk_freefunc freefunc_arg, void * ptr) {
  sk_IMPLEMENTATION_freefunc freefunc = (sk_IMPLEMENTATION_freefunc)freefunc_arg;
  freefunc((IMPLEMENTATION *)ptr);
}

c_fn static inline void * sk_IMPLEMENTATION_copyfunc_thunk(OPENSSL_sk_copyfunc copyfunc_arg, const void * ptr) {
  sk_IMPLEMENTATION_copyfunc copyfunc = (sk_IMPLEMENTATION_copyfunc)copyfunc_arg;
  return (void *)copyfunc((const IMPLEMENTATION *)ptr);
}

c_fn static inline int sk_IMPLEMENTATION_cmpfunc_thunk(int (*cmp)(const void *, const void *), const void * a, const void * b) {
  int (*realcmp)(const IMPLEMENTATION *const *, const IMPLEMENTATION *const *) = (int (*)(const IMPLEMENTATION *const *, const IMPLEMENTATION *const *))(cmp);
  const IMPLEMENTATION *const * at = (const IMPLEMENTATION *const *)a;
  const IMPLEMENTATION *const * bt = (const IMPLEMENTATION *const *)b;
  return realcmp(at, bt);
}

c_pp "__attribute__((unused))"
c_fn static inline int sk_IMPLEMENTATION_num(const struct stack_st_IMPLEMENTATION * sk) {
  return OPENSSL_sk_num((const OPENSSL_STACK *)sk);
}

c_pp "__attribute__((unused))"
c_fn static inline IMPLEMENTATION * sk_IMPLEMENTATION_value(const struct stack_st_IMPLEMENTATION * sk, int idx) {
  return (IMPLEMENTATION *)OPENSSL_sk_value((const OPENSSL_STACK *)sk, idx);
}

c_pp "__attribute__((unused))"
c_fn static inline struct stack_st_IMPLEMENTATION * sk_IMPLEMENTATION_new(sk_IMPLEMENTATION_compfunc compare) {
  OPENSSL_STACK * ret = OPENSSL_sk_new((OPENSSL_sk_compfunc)compare);
  OPENSSL_sk_freefunc_thunk f_thunk;
  f_thunk = (OPENSSL_sk_freefunc_thunk)sk_IMPLEMENTATION_freefunc_thunk;
  OPENSSL_sk_set_cmp_thunks(ret, sk_IMPLEMENTATION_cmpfunc_thunk);
  OPENSSL_sk_set_copy_thunks(ret, sk_IMPLEMENTATION_copyfunc_thunk);
  return (struct stack_st_IMPLEMENTATION *)OPENSSL_sk_set_thunks(ret, f_thunk);
}

c_pp "__attribute__((unused))"
c_fn static inline struct stack_st_IMPLEMENTATION * sk_IMPLEMENTATION_new_null(void) {
  OPENSSL_STACK * ret = OPENSSL_sk_new_null();
  OPENSSL_sk_freefunc_thunk f_thunk;
  f_thunk = (OPENSSL_sk_freefunc_thunk)sk_IMPLEMENTATION_freefunc_thunk;
  OPENSSL_sk_set_cmp_thunks(ret, sk_IMPLEMENTATION_cmpfunc_thunk);
  OPENSSL_sk_set_copy_thunks(ret, sk_IMPLEMENTATION_copyfunc_thunk);
  return (struct stack_st_IMPLEMENTATION *)OPENSSL_sk_set_thunks(ret, f_thunk);
}

c_pp "__attribute__((unused))"
c_fn static inline struct stack_st_IMPLEMENTATION * sk_IMPLEMENTATION_new_reserve(sk_IMPLEMENTATION_compfunc compare, int n) {
  OPENSSL_STACK * ret = OPENSSL_sk_new_reserve((OPENSSL_sk_compfunc)compare, n);
  OPENSSL_sk_freefunc_thunk f_thunk;
  f_thunk = (OPENSSL_sk_freefunc_thunk)sk_IMPLEMENTATION_freefunc_thunk;
  OPENSSL_sk_set_cmp_thunks(ret, sk_IMPLEMENTATION_cmpfunc_thunk);
  OPENSSL_sk_set_copy_thunks(ret, sk_IMPLEMENTATION_copyfunc_thunk);
  return (struct stack_st_IMPLEMENTATION *)OPENSSL_sk_set_thunks(ret, f_thunk);
}

c_pp "__attribute__((unused))"
c_fn static inline int sk_IMPLEMENTATION_reserve(struct stack_st_IMPLEMENTATION * sk, int n) {
  return OPENSSL_sk_reserve((OPENSSL_STACK *)sk, n);
}

c_pp "__attribute__((unused))"
c_fn static inline void sk_IMPLEMENTATION_free(struct stack_st_IMPLEMENTATION * sk) {
  OPENSSL_sk_free((OPENSSL_STACK *)sk);
}

c_pp "__attribute__((unused))"
c_fn static inline void sk_IMPLEMENTATION_zero(struct stack_st_IMPLEMENTATION * sk) {
  OPENSSL_sk_zero((OPENSSL_STACK *)sk);
}

c_pp "__attribute__((unused))"
c_fn static inline IMPLEMENTATION * sk_IMPLEMENTATION_delete(struct stack_st_IMPLEMENTATION * sk, int i) {
  return (IMPLEMENTATION *)OPENSSL_sk_delete((OPENSSL_STACK *)sk, i);
}

c_pp "__attribute__((unused))"
c_fn static inline IMPLEMENTATION * sk_IMPLEMENTATION_delete_ptr(struct stack_st_IMPLEMENTATION * sk, IMPLEMENTATION * ptr) {
  return (IMPLEMENTATION *)OPENSSL_sk_delete_ptr((OPENSSL_STACK *)sk, (const void *)ptr);
}

c_pp "__attribute__((unused))"
c_fn static inline int sk_IMPLEMENTATION_push(struct stack_st_IMPLEMENTATION * sk, IMPLEMENTATION * ptr) {
  return OPENSSL_sk_push((OPENSSL_STACK *)sk, (const void *)ptr);
}

c_pp "__attribute__((unused))"
c_fn static inline int sk_IMPLEMENTATION_unshift(struct stack_st_IMPLEMENTATION * sk, IMPLEMENTATION * ptr) {
  return OPENSSL_sk_unshift((OPENSSL_STACK *)sk, (const void *)ptr);
}

c_pp "__attribute__((unused))"
c_fn static inline IMPLEMENTATION * sk_IMPLEMENTATION_pop(struct stack_st_IMPLEMENTATION * sk) {
  return (IMPLEMENTATION *)OPENSSL_sk_pop((OPENSSL_STACK *)sk);
}

c_pp "__attribute__((unused))"
c_fn static inline IMPLEMENTATION * sk_IMPLEMENTATION_shift(struct stack_st_IMPLEMENTATION * sk) {
  return (IMPLEMENTATION *)OPENSSL_sk_shift((OPENSSL_STACK *)sk);
}

c_pp "__attribute__((unused))"
c_fn static inline void sk_IMPLEMENTATION_pop_free(struct stack_st_IMPLEMENTATION * sk, sk_IMPLEMENTATION_freefunc freefunc) {
  OPENSSL_sk_freefunc_thunk f_thunk;
  f_thunk = (OPENSSL_sk_freefunc_thunk)sk_IMPLEMENTATION_freefunc_thunk;
  sk = (struct stack_st_IMPLEMENTATION *)OPENSSL_sk_set_thunks((OPENSSL_STACK *)sk, f_thunk);
  OPENSSL_sk_pop_free((OPENSSL_STACK *)sk, (OPENSSL_sk_freefunc)freefunc);
}

c_pp "__attribute__((unused))"
c_fn static inline int sk_IMPLEMENTATION_insert(struct stack_st_IMPLEMENTATION * sk, IMPLEMENTATION * ptr, int idx) {
  return OPENSSL_sk_insert((OPENSSL_STACK *)sk, (const void *)ptr, idx);
}

c_pp "__attribute__((unused))"
c_fn static inline IMPLEMENTATION * sk_IMPLEMENTATION_set(struct stack_st_IMPLEMENTATION * sk, int idx, IMPLEMENTATION * ptr) {
  return (IMPLEMENTATION *)OPENSSL_sk_set((OPENSSL_STACK *)sk, idx, (const void *)ptr);
}

c_pp "__attribute__((unused))"
c_fn static inline int sk_IMPLEMENTATION_find(const struct stack_st_IMPLEMENTATION * sk, IMPLEMENTATION * ptr) {
  return OPENSSL_sk_find((const OPENSSL_STACK *)sk, (const void *)ptr);
}

c_pp "__attribute__((unused))"
c_fn static inline int sk_IMPLEMENTATION_find_ex(const struct stack_st_IMPLEMENTATION * sk, IMPLEMENTATION * ptr) {
  return OPENSSL_sk_find_ex((const OPENSSL_STACK *)sk, (const void *)ptr);
}

c_pp "__attribute__((unused))"
c_fn static inline int sk_IMPLEMENTATION_find_all(const struct stack_st_IMPLEMENTATION * sk, IMPLEMENTATION * ptr, int * pnum) {
  return OPENSSL_sk_find_all((const OPENSSL_STACK *)sk, (const void *)ptr, pnum);
}

c_pp "__attribute__((unused))"
c_fn static inline void sk_IMPLEMENTATION_sort(struct stack_st_IMPLEMENTATION * sk) {
  OPENSSL_sk_sort((OPENSSL_STACK *)sk);
}

c_pp "__attribute__((unused))"
c_fn static inline int sk_IMPLEMENTATION_is_sorted(const struct stack_st_IMPLEMENTATION * sk) {
  return OPENSSL_sk_is_sorted((const OPENSSL_STACK *)sk);
}

c_pp "__attribute__((unused))"
c_fn static inline struct stack_st_IMPLEMENTATION * sk_IMPLEMENTATION_dup(const struct stack_st_IMPLEMENTATION * sk) {
  OPENSSL_STACK * ret = OPENSSL_sk_dup((const OPENSSL_STACK *)sk);
  OPENSSL_sk_freefunc_thunk f_thunk;
  f_thunk = (OPENSSL_sk_freefunc_thunk)sk_IMPLEMENTATION_freefunc_thunk;
  OPENSSL_sk_set_cmp_thunks(ret, sk_IMPLEMENTATION_cmpfunc_thunk);
  OPENSSL_sk_set_copy_thunks(ret, sk_IMPLEMENTATION_copyfunc_thunk);
  return (struct stack_st_IMPLEMENTATION *)OPENSSL_sk_set_thunks(ret, f_thunk);
}

c_pp "__attribute__((unused))"
c_fn static inline struct stack_st_IMPLEMENTATION * sk_IMPLEMENTATION_deep_copy(const struct stack_st_IMPLEMENTATION * sk, sk_IMPLEMENTATION_copyfunc copyfunc, sk_IMPLEMENTATION_freefunc freefunc) {
  OPENSSL_STACK * ret = OPENSSL_sk_deep_copy((const OPENSSL_STACK *)sk, (OPENSSL_sk_copyfunc)copyfunc, (OPENSSL_sk_freefunc)freefunc);
  OPENSSL_sk_freefunc_thunk f_thunk;
  f_thunk = (OPENSSL_sk_freefunc_thunk)sk_IMPLEMENTATION_freefunc_thunk;
  OPENSSL_sk_set_cmp_thunks(ret, sk_IMPLEMENTATION_cmpfunc_thunk);
  OPENSSL_sk_set_copy_thunks(ret, sk_IMPLEMENTATION_copyfunc_thunk);
  return (struct stack_st_IMPLEMENTATION *)OPENSSL_sk_set_thunks(ret, f_thunk);
}

c_pp "__attribute__((unused))"
c_fn static inline sk_IMPLEMENTATION_compfunc sk_IMPLEMENTATION_set_cmp_func(struct stack_st_IMPLEMENTATION * sk, sk_IMPLEMENTATION_compfunc compare) {
  return (sk_IMPLEMENTATION_compfunc)OPENSSL_sk_set_cmp_func((OPENSSL_STACK *)sk, (OPENSSL_sk_compfunc)compare);
}

c_struct query_st {
  struct query_st * next;
  void * saptr;
  int nid;
  int archived;
  OSSL_PROVIDER * prov;
  char * prop_query;
  METHOD method;
};

c_typedef struct query_st QUERY;

c_typedef struct {
  int nid;
  struct stack_st_IMPLEMENTATION * impls;
} ALGORITHM;

c_typedef struct {
  struct sparse_array_st_ALGORITHM * algs;
  QUERY * cache_lists[8];
  QUERY * archive;
  CRYPTO_RWLOCK * lock;
  CRYPTO_RWLOCK * alock;
} STORED_ALGORITHMS;

c_proto static int ossl_method_store_atomic_insert_to_list(STORED_ALGORITHMS * sa, QUERY * new);

c_proto static int ossl_method_store_atomic_archive(STORED_ALGORITHMS * sa, QUERY * old);

c_proto static QUERY * ossl_method_store_atomic_find_in_list(STORED_ALGORITHMS * sa, int nid, OSSL_PROVIDER * prov, const char * prop_query);

c_proto static void ossl_cache_lists_flush(STORED_ALGORITHMS * sa);

c_proto static void ossl_cache_lists_free(STORED_ALGORITHMS * sa);

c_proto static void ossl_method_store_atomic_clean_archive(STORED_ALGORITHMS * sa);

c_struct ossl_method_store_st {
  OSSL_LIB_CTX * ctx;
  STORED_ALGORITHMS * algs;
  CRYPTO_RWLOCK * biglock;
};

c_fwd struct sparse_array_st_ALGORITHM;

c_typedef void (*sa_ALGORITHM_leaffunc)(ossl_uintmax_t, ALGORITHM *);

c_typedef void (*sa_ALGORITHM_leaffunc_arg)(ossl_uintmax_t, ALGORITHM *, void *);

c_pp "__attribute__((unused))"
c_fn static inline struct sparse_array_st_ALGORITHM * ossl_sa_ALGORITHM_new(void) {
  return (struct sparse_array_st_ALGORITHM *)ossl_sa_new();
}

c_pp "__attribute__((unused))"
c_fn static inline void ossl_sa_ALGORITHM_free(struct sparse_array_st_ALGORITHM * sa) {
  ossl_sa_free((OPENSSL_SA *)sa);
}

c_pp "__attribute__((unused))"
c_fn static inline void ossl_sa_ALGORITHM_free_leaves(struct sparse_array_st_ALGORITHM * sa) {
  ossl_sa_free_leaves((OPENSSL_SA *)sa);
}

c_pp "__attribute__((unused))"
c_fn static inline size_t ossl_sa_ALGORITHM_num(const struct sparse_array_st_ALGORITHM * sa) {
  return ossl_sa_num((OPENSSL_SA *)sa);
}

c_pp "__attribute__((unused))"
c_fn static void ossl_sa_ALGORITHM_doall_thunk(ossl_uintmax_t idx, void * leaf, void * arg) {
  sa_ALGORITHM_leaffunc fn = *(sa_ALGORITHM_leaffunc *)arg;
  (*fn)(idx, (ALGORITHM *)leaf);
}

c_pp "__attribute__((unused))"
c_fn static inline void ossl_sa_ALGORITHM_doall(const struct sparse_array_st_ALGORITHM * sa, void (*leaf)(ossl_uintmax_t, ALGORITHM *)) {
  ossl_sa_doall_arg((OPENSSL_SA *)sa, ossl_sa_ALGORITHM_doall_thunk, &leaf);
}

c_struct ossl_sa_ALGORITHM_doall_thunk {
  sa_ALGORITHM_leaffunc_arg fn;
  void * arg;
};

c_pp "__attribute__((unused))"
c_fn static void ossl_sa_ALGORITHM_doall_arg_thunk(ossl_uintmax_t idx, void * leaf, void * arg) {
  struct ossl_sa_ALGORITHM_doall_thunk * t = arg;
  (*t->fn)(idx, (ALGORITHM *)leaf, t->arg);
}

c_pp "__attribute__((unused))"
c_fn static inline void ossl_sa_ALGORITHM_doall_arg(const struct sparse_array_st_ALGORITHM * sa, void (*leaf)(ossl_uintmax_t, ALGORITHM *, void *), void * arg) {
  struct ossl_sa_ALGORITHM_doall_thunk t;
  t.fn = leaf;
  t.arg = arg;
  ossl_sa_doall_arg((OPENSSL_SA *)sa, ossl_sa_ALGORITHM_doall_arg_thunk, &t);
}

c_pp "__attribute__((unused))"
c_fn static inline ALGORITHM * ossl_sa_ALGORITHM_get(const struct sparse_array_st_ALGORITHM * sa, ossl_uintmax_t n) {
  return (ALGORITHM *)ossl_sa_get((OPENSSL_SA *)sa, n);
}

c_pp "__attribute__((unused))"
c_fn static inline int ossl_sa_ALGORITHM_set(struct sparse_array_st_ALGORITHM * sa, ossl_uintmax_t n, ALGORITHM * val) {
  return ossl_sa_set((OPENSSL_SA *)sa, n, (void *)val);
}

c_fwd struct sparse_array_st_ALGORITHM;

c_fwd struct stack_st_ALGORITHM;

c_typedef int (*sk_ALGORITHM_compfunc)(const ALGORITHM *const *, const ALGORITHM *const *);

c_typedef void (*sk_ALGORITHM_freefunc)(ALGORITHM *);

c_typedef ALGORITHM * (*sk_ALGORITHM_copyfunc)(const ALGORITHM *);

c_fn static inline void sk_ALGORITHM_freefunc_thunk(OPENSSL_sk_freefunc freefunc_arg, void * ptr) {
  sk_ALGORITHM_freefunc freefunc = (sk_ALGORITHM_freefunc)freefunc_arg;
  freefunc((ALGORITHM *)ptr);
}

c_fn static inline void * sk_ALGORITHM_copyfunc_thunk(OPENSSL_sk_copyfunc copyfunc_arg, const void * ptr) {
  sk_ALGORITHM_copyfunc copyfunc = (sk_ALGORITHM_copyfunc)copyfunc_arg;
  return (void *)copyfunc((const ALGORITHM *)ptr);
}

c_fn static inline int sk_ALGORITHM_cmpfunc_thunk(int (*cmp)(const void *, const void *), const void * a, const void * b) {
  int (*realcmp)(const ALGORITHM *const *, const ALGORITHM *const *) = (int (*)(const ALGORITHM *const *, const ALGORITHM *const *))(cmp);
  const ALGORITHM *const * at = (const ALGORITHM *const *)a;
  const ALGORITHM *const * bt = (const ALGORITHM *const *)b;
  return realcmp(at, bt);
}

c_pp "__attribute__((unused))"
c_fn static inline int sk_ALGORITHM_num(const struct stack_st_ALGORITHM * sk) {
  return OPENSSL_sk_num((const OPENSSL_STACK *)sk);
}

c_pp "__attribute__((unused))"
c_fn static inline ALGORITHM * sk_ALGORITHM_value(const struct stack_st_ALGORITHM * sk, int idx) {
  return (ALGORITHM *)OPENSSL_sk_value((const OPENSSL_STACK *)sk, idx);
}

c_pp "__attribute__((unused))"
c_fn static inline struct stack_st_ALGORITHM * sk_ALGORITHM_new(sk_ALGORITHM_compfunc compare) {
  OPENSSL_STACK * ret = OPENSSL_sk_new((OPENSSL_sk_compfunc)compare);
  OPENSSL_sk_freefunc_thunk f_thunk;
  f_thunk = (OPENSSL_sk_freefunc_thunk)sk_ALGORITHM_freefunc_thunk;
  OPENSSL_sk_set_cmp_thunks(ret, sk_ALGORITHM_cmpfunc_thunk);
  OPENSSL_sk_set_copy_thunks(ret, sk_ALGORITHM_copyfunc_thunk);
  return (struct stack_st_ALGORITHM *)OPENSSL_sk_set_thunks(ret, f_thunk);
}

c_pp "__attribute__((unused))"
c_fn static inline struct stack_st_ALGORITHM * sk_ALGORITHM_new_null(void) {
  OPENSSL_STACK * ret = OPENSSL_sk_new_null();
  OPENSSL_sk_freefunc_thunk f_thunk;
  f_thunk = (OPENSSL_sk_freefunc_thunk)sk_ALGORITHM_freefunc_thunk;
  OPENSSL_sk_set_cmp_thunks(ret, sk_ALGORITHM_cmpfunc_thunk);
  OPENSSL_sk_set_copy_thunks(ret, sk_ALGORITHM_copyfunc_thunk);
  return (struct stack_st_ALGORITHM *)OPENSSL_sk_set_thunks(ret, f_thunk);
}

c_pp "__attribute__((unused))"
c_fn static inline struct stack_st_ALGORITHM * sk_ALGORITHM_new_reserve(sk_ALGORITHM_compfunc compare, int n) {
  OPENSSL_STACK * ret = OPENSSL_sk_new_reserve((OPENSSL_sk_compfunc)compare, n);
  OPENSSL_sk_freefunc_thunk f_thunk;
  f_thunk = (OPENSSL_sk_freefunc_thunk)sk_ALGORITHM_freefunc_thunk;
  OPENSSL_sk_set_cmp_thunks(ret, sk_ALGORITHM_cmpfunc_thunk);
  OPENSSL_sk_set_copy_thunks(ret, sk_ALGORITHM_copyfunc_thunk);
  return (struct stack_st_ALGORITHM *)OPENSSL_sk_set_thunks(ret, f_thunk);
}

c_pp "__attribute__((unused))"
c_fn static inline int sk_ALGORITHM_reserve(struct stack_st_ALGORITHM * sk, int n) {
  return OPENSSL_sk_reserve((OPENSSL_STACK *)sk, n);
}

c_pp "__attribute__((unused))"
c_fn static inline void sk_ALGORITHM_free(struct stack_st_ALGORITHM * sk) {
  OPENSSL_sk_free((OPENSSL_STACK *)sk);
}

c_pp "__attribute__((unused))"
c_fn static inline void sk_ALGORITHM_zero(struct stack_st_ALGORITHM * sk) {
  OPENSSL_sk_zero((OPENSSL_STACK *)sk);
}

c_pp "__attribute__((unused))"
c_fn static inline ALGORITHM * sk_ALGORITHM_delete(struct stack_st_ALGORITHM * sk, int i) {
  return (ALGORITHM *)OPENSSL_sk_delete((OPENSSL_STACK *)sk, i);
}

c_pp "__attribute__((unused))"
c_fn static inline ALGORITHM * sk_ALGORITHM_delete_ptr(struct stack_st_ALGORITHM * sk, ALGORITHM * ptr) {
  return (ALGORITHM *)OPENSSL_sk_delete_ptr((OPENSSL_STACK *)sk, (const void *)ptr);
}

c_pp "__attribute__((unused))"
c_fn static inline int sk_ALGORITHM_push(struct stack_st_ALGORITHM * sk, ALGORITHM * ptr) {
  return OPENSSL_sk_push((OPENSSL_STACK *)sk, (const void *)ptr);
}

c_pp "__attribute__((unused))"
c_fn static inline int sk_ALGORITHM_unshift(struct stack_st_ALGORITHM * sk, ALGORITHM * ptr) {
  return OPENSSL_sk_unshift((OPENSSL_STACK *)sk, (const void *)ptr);
}

c_pp "__attribute__((unused))"
c_fn static inline ALGORITHM * sk_ALGORITHM_pop(struct stack_st_ALGORITHM * sk) {
  return (ALGORITHM *)OPENSSL_sk_pop((OPENSSL_STACK *)sk);
}

c_pp "__attribute__((unused))"
c_fn static inline ALGORITHM * sk_ALGORITHM_shift(struct stack_st_ALGORITHM * sk) {
  return (ALGORITHM *)OPENSSL_sk_shift((OPENSSL_STACK *)sk);
}

c_pp "__attribute__((unused))"
c_fn static inline void sk_ALGORITHM_pop_free(struct stack_st_ALGORITHM * sk, sk_ALGORITHM_freefunc freefunc) {
  OPENSSL_sk_freefunc_thunk f_thunk;
  f_thunk = (OPENSSL_sk_freefunc_thunk)sk_ALGORITHM_freefunc_thunk;
  sk = (struct stack_st_ALGORITHM *)OPENSSL_sk_set_thunks((OPENSSL_STACK *)sk, f_thunk);
  OPENSSL_sk_pop_free((OPENSSL_STACK *)sk, (OPENSSL_sk_freefunc)freefunc);
}

c_pp "__attribute__((unused))"
c_fn static inline int sk_ALGORITHM_insert(struct stack_st_ALGORITHM * sk, ALGORITHM * ptr, int idx) {
  return OPENSSL_sk_insert((OPENSSL_STACK *)sk, (const void *)ptr, idx);
}

c_pp "__attribute__((unused))"
c_fn static inline ALGORITHM * sk_ALGORITHM_set(struct stack_st_ALGORITHM * sk, int idx, ALGORITHM * ptr) {
  return (ALGORITHM *)OPENSSL_sk_set((OPENSSL_STACK *)sk, idx, (const void *)ptr);
}

c_pp "__attribute__((unused))"
c_fn static inline int sk_ALGORITHM_find(const struct stack_st_ALGORITHM * sk, ALGORITHM * ptr) {
  return OPENSSL_sk_find((const OPENSSL_STACK *)sk, (const void *)ptr);
}

c_pp "__attribute__((unused))"
c_fn static inline int sk_ALGORITHM_find_ex(const struct stack_st_ALGORITHM * sk, ALGORITHM * ptr) {
  return OPENSSL_sk_find_ex((const OPENSSL_STACK *)sk, (const void *)ptr);
}

c_pp "__attribute__((unused))"
c_fn static inline int sk_ALGORITHM_find_all(const struct stack_st_ALGORITHM * sk, ALGORITHM * ptr, int * pnum) {
  return OPENSSL_sk_find_all((const OPENSSL_STACK *)sk, (const void *)ptr, pnum);
}

c_pp "__attribute__((unused))"
c_fn static inline void sk_ALGORITHM_sort(struct stack_st_ALGORITHM * sk) {
  OPENSSL_sk_sort((OPENSSL_STACK *)sk);
}

c_pp "__attribute__((unused))"
c_fn static inline int sk_ALGORITHM_is_sorted(const struct stack_st_ALGORITHM * sk) {
  return OPENSSL_sk_is_sorted((const OPENSSL_STACK *)sk);
}

c_pp "__attribute__((unused))"
c_fn static inline struct stack_st_ALGORITHM * sk_ALGORITHM_dup(const struct stack_st_ALGORITHM * sk) {
  OPENSSL_STACK * ret = OPENSSL_sk_dup((const OPENSSL_STACK *)sk);
  OPENSSL_sk_freefunc_thunk f_thunk;
  f_thunk = (OPENSSL_sk_freefunc_thunk)sk_ALGORITHM_freefunc_thunk;
  OPENSSL_sk_set_cmp_thunks(ret, sk_ALGORITHM_cmpfunc_thunk);
  OPENSSL_sk_set_copy_thunks(ret, sk_ALGORITHM_copyfunc_thunk);
  return (struct stack_st_ALGORITHM *)OPENSSL_sk_set_thunks(ret, f_thunk);
}

c_pp "__attribute__((unused))"
c_fn static inline struct stack_st_ALGORITHM * sk_ALGORITHM_deep_copy(const struct stack_st_ALGORITHM * sk, sk_ALGORITHM_copyfunc copyfunc, sk_ALGORITHM_freefunc freefunc) {
  OPENSSL_STACK * ret = OPENSSL_sk_deep_copy((const OPENSSL_STACK *)sk, (OPENSSL_sk_copyfunc)copyfunc, (OPENSSL_sk_freefunc)freefunc);
  OPENSSL_sk_freefunc_thunk f_thunk;
  f_thunk = (OPENSSL_sk_freefunc_thunk)sk_ALGORITHM_freefunc_thunk;
  OPENSSL_sk_set_cmp_thunks(ret, sk_ALGORITHM_cmpfunc_thunk);
  OPENSSL_sk_set_copy_thunks(ret, sk_ALGORITHM_copyfunc_thunk);
  return (struct stack_st_ALGORITHM *)OPENSSL_sk_set_thunks(ret, f_thunk);
}

c_pp "__attribute__((unused))"
c_fn static inline sk_ALGORITHM_compfunc sk_ALGORITHM_set_cmp_func(struct stack_st_ALGORITHM * sk, sk_ALGORITHM_compfunc compare) {
  return (sk_ALGORITHM_compfunc)OPENSSL_sk_set_cmp_func((OPENSSL_STACK *)sk, (OPENSSL_sk_compfunc)compare);
}

c_struct ossl_global_properties_st {
  OSSL_PROPERTY_LIST * list;
  unsigned int no_mirrored : 1;
};

c_typedef struct ossl_global_properties_st OSSL_GLOBAL_PROPERTIES;

c_proto static void ossl_method_cache_flush_alg(STORED_ALGORITHMS * sa, ALGORITHM * alg);

c_proto static void ossl_method_cache_flush(STORED_ALGORITHMS * sa, int nid);

c_fn static inline QUERY * QUERY_new(size_t prop_query_len) {
  QUERY * new = CRYPTO_malloc((sizeof(QUERY)) + prop_query_len + 1, "crypto/property/property.c", 136);
  if (new != ((void *)0))
    new->prop_query = (char *)(new + 1);
  return new;
}

c_fn static inline void QUERY_free(QUERY * q) {
  CRYPTO_free(q, "crypto/property/property.c", 148);
}

c_fn void ossl_ctx_global_properties_free(void * vglobp) {
  OSSL_GLOBAL_PROPERTIES * globp = vglobp;
  if (globp != ((void *)0)) {
    ossl_property_free(globp->list);
    CRYPTO_free(globp, "crypto/property/property.c", 158);
  }
}

c_fn void * ossl_ctx_global_properties_new(OSSL_LIB_CTX * ctx) {
  return CRYPTO_zalloc((sizeof(OSSL_GLOBAL_PROPERTIES)), "crypto/property/property.c", 164);
}

c_fn OSSL_PROPERTY_LIST * * ossl_ctx_global_properties(OSSL_LIB_CTX * libctx, int loadconfig) {
  OSSL_GLOBAL_PROPERTIES * globp;
  if (loadconfig && !OPENSSL_init_crypto(64L, ((void *)0)))
    return ((void *)0);
  globp = ossl_lib_ctx_get_data(libctx, 14);
  return globp != ((void *)0) ? &globp->list : ((void *)0);
}

c_fn int ossl_global_properties_no_mirrored(OSSL_LIB_CTX * libctx) {
  OSSL_GLOBAL_PROPERTIES * globp = ossl_lib_ctx_get_data(libctx, 14);
  return globp != ((void *)0) && globp->no_mirrored ? 1 : 0;
}

c_fn void ossl_global_properties_stop_mirroring(OSSL_LIB_CTX * libctx) {
  OSSL_GLOBAL_PROPERTIES * globp = ossl_lib_ctx_get_data(libctx, 14);
  if (globp != ((void *)0))
    globp->no_mirrored = 1;
}

c_fn static int ossl_method_up_ref(METHOD * method) {
  return (*method->up_ref)(method->method);
}

c_fn static void ossl_method_free(METHOD * method) {
  (*method->free)(method->method);
}

c_fn static int ossl_property_read_lock(STORED_ALGORITHMS * p) {
  return p != ((void *)0) ? CRYPTO_THREAD_read_lock(p->lock) : 0;
}

c_fn static int ossl_property_write_lock(STORED_ALGORITHMS * p) {
  return p != ((void *)0) ? CRYPTO_THREAD_write_lock(p->lock) : 0;
}

c_fn static int ossl_property_unlock(STORED_ALGORITHMS * p) {
  return p != 0 ? CRYPTO_THREAD_unlock(p->lock) : 0;
}

c_fn static void impl_free(IMPLEMENTATION * impl) {
  if (impl != ((void *)0)) {
    ossl_method_free(&impl->method);
    CRYPTO_free(impl, "crypto/property/property.c", 229);
  }
}

c_fn static inline void impl_cache_free_unlinked(QUERY * elem) {
  if (elem != ((void *)0)) {
    ossl_method_free(&elem->method);
    QUERY_free(elem);
  }
}

c_fn static void impl_cache_flush_alg(ALGORITHM * alg, STORED_ALGORITHMS * sa) {
  QUERY * q;
  int i;
  for (i = 0; i < (1 << 3); i++) {
    if (!CRYPTO_atomic_load_ptr((void * *)&sa->cache_lists[i], (void * *)&q, sa->alock))
      return;
    while (q != ((void *)0)) {
      if (q->nid == alg->nid)
        ossl_method_store_atomic_archive(sa, q);
      if (!CRYPTO_atomic_load_ptr((void * *)&q->next, (void * *)&q, sa->alock))
        return;
    }
  }
}

c_fn static void alg_cleanup(ossl_uintmax_t idx, ALGORITHM * a, void * arg) {
  STORED_ALGORITHMS * sa = arg;
  if (a != ((void *)0)) {
    sk_IMPLEMENTATION_pop_free(a->impls, &impl_free);
    CRYPTO_free(a, "crypto/property/property.c", 265);
  }
  if (sa != ((void *)0))
    ossl_sa_ALGORITHM_set(sa->algs, idx, ((void *)0));
}

c_fn static void stored_algs_free(STORED_ALGORITHMS * sa) {
  if (sa == ((void *)0))
    return;
  {
    int i = 0;
    for (; i < (1 << 2); ++i) {
      ossl_sa_ALGORITHM_doall_arg(sa[i].algs, &alg_cleanup, &sa[i]);
      ossl_sa_ALGORITHM_free(sa[i].algs);
      ossl_cache_lists_free(&sa[i]);
      CRYPTO_THREAD_lock_free(sa[i].lock);
      CRYPTO_THREAD_lock_free(sa[i].alock);
    }
  }
  CRYPTO_free(sa, "crypto/property/property.c", 284);
}

c_fn static STORED_ALGORITHMS * stored_algs_new(OSSL_LIB_CTX * ctx) {
  STORED_ALGORITHMS * ret;
  ret = CRYPTO_calloc((1 << 2), (sizeof(STORED_ALGORITHMS)), "crypto/property/property.c", 291);
  if (ret == ((void *)0))
    return ((void *)0);
  {
    int i = 0;
    for (; i < (1 << 2); ++i) {
      ret[i].algs = ossl_sa_ALGORITHM_new();
      if (ret[i].algs == ((void *)0))
        goto err;
      ret[i].lock = CRYPTO_THREAD_lock_new();
      if (ret[i].lock == ((void *)0))
        goto err;
      ret[i].alock = CRYPTO_THREAD_lock_new();
      if (ret[i].alock == ((void *)0))
        goto err;
    }
  }
  return ret;
  err:
  stored_algs_free(ret);
  return ((void *)0);
}

c_fn OSSL_METHOD_STORE * ossl_method_store_new(OSSL_LIB_CTX * ctx) {
  OSSL_METHOD_STORE * res;
  res = CRYPTO_zalloc((sizeof((*res))), "crypto/property/property.c", 324);
  if (res != ((void *)0)) {
    res->ctx = ctx;
    if ((res->algs = stored_algs_new(ctx)) == ((void *)0) || (res->biglock = CRYPTO_THREAD_lock_new()) == ((void *)0)) {
      ossl_method_store_free(res);
      return ((void *)0);
    }
  }
  return res;
}

c_fn void ossl_method_store_free(OSSL_METHOD_STORE * store) {
  if (store == ((void *)0))
    return;
  stored_algs_free(store->algs);
  CRYPTO_THREAD_lock_free(store->biglock);
  CRYPTO_free(store, "crypto/property/property.c", 343);
}

c_fn int ossl_method_lock_store(OSSL_METHOD_STORE * store) {
  return store != ((void *)0) ? CRYPTO_THREAD_write_lock(store->biglock) : 0;
}

c_fn int ossl_method_unlock_store(OSSL_METHOD_STORE * store) {
  return store != ((void *)0) ? CRYPTO_THREAD_unlock(store->biglock) : 0;
}

c_fn static ALGORITHM * ossl_method_store_retrieve(STORED_ALGORITHMS * sa, int nid) {
  return ossl_sa_ALGORITHM_get(sa->algs, nid);
}

c_fn static int ossl_method_store_insert(STORED_ALGORITHMS * sa, ALGORITHM * alg) {
  return ossl_sa_ALGORITHM_set(sa->algs, alg->nid, alg);
}

c_fn int ossl_method_store_add(OSSL_METHOD_STORE * store, const OSSL_PROVIDER * prov, int nid, const char * properties, void * method, int (*method_up_ref)(void *), void (*method_destruct)(void *)) {
  STORED_ALGORITHMS * sa;
  ALGORITHM * alg = ((void *)0);
  IMPLEMENTATION * impl;
  int ret = 0;
  int i;
  if (nid <= 0 || method == ((void *)0) || store == ((void *)0))
    return 0;
  if (properties == ((void *)0))
    properties = "";
  if (!__builtin_expect(!!((prov != ((void *)0)) != 0), 1))
    return 0;
  impl = CRYPTO_malloc((sizeof((*impl))), "crypto/property/property.c", 412);
  if (impl == ((void *)0))
    return 0;
  impl->archived = 0;
  impl->method.method = method;
  impl->method.up_ref = method_up_ref;
  impl->method.free = method_destruct;
  if (!ossl_method_up_ref(&impl->method)) {
    CRYPTO_free(impl, "crypto/property/property.c", 420);
    return 0;
  }
  impl->provider = prov;
  sa = (&(store)->algs[(nid) & ((1 << 2) - 1)]);
  if (!ossl_property_write_lock(sa)) {
    impl_free(impl);
    return 0;
  }
  ossl_method_cache_flush(sa, nid);
  if ((impl->properties = ossl_prop_defn_get(store->ctx, properties)) == ((void *)0)) {
    impl->properties = ossl_parse_property(store->ctx, properties);
    if (impl->properties == ((void *)0))
      goto err;
    if (!ossl_prop_defn_set(store->ctx, properties, &impl->properties)) {
      ossl_property_free(impl->properties);
      impl->properties = ((void *)0);
      goto err;
    }
  }
  alg = ossl_method_store_retrieve(sa, nid);
  if (alg == ((void *)0)) {
    if ((alg = CRYPTO_zalloc((sizeof((*alg))), "crypto/property/property.c", 468)) == ((void *)0) || (alg->impls = sk_IMPLEMENTATION_new_null()) == ((void *)0))
      goto err;
    alg->nid = nid;
    if (!ossl_method_store_insert(sa, alg))
      goto err;
    ((void)0);
  }
  for (i = 0; i < sk_IMPLEMENTATION_num(alg->impls); i++) {
    const IMPLEMENTATION * tmpimpl = sk_IMPLEMENTATION_value(alg->impls, i);
    if (tmpimpl->archived == 1)
      continue;
    if (tmpimpl->provider == impl->provider && tmpimpl->properties == impl->properties)
      break;
  }
  if (i == sk_IMPLEMENTATION_num(alg->impls) && sk_IMPLEMENTATION_push(alg->impls, impl)) {
    ret = 1;
    do {
      BIO * trc_out = ((void *)0);
      if (0) {
        BIO_printf(trc_out, "Adding to method store nid: %d\x0aproperties: %s\x0aprovider: %s\x0a", nid, properties, ossl_provider_name(prov) == ((void *)0) ? "none" : ossl_provider_name(prov));
      }
    } while (0);
  }
  ossl_property_unlock(sa);
  if (ret == 0)
    impl_free(impl);
  return ret;
  err:
  ossl_property_unlock(sa);
  alg_cleanup(0, alg, ((void *)0));
  impl_free(impl);
  return 0;
}

c_fn int ossl_method_store_remove(OSSL_METHOD_STORE * store, int nid, const void * method) {
  ALGORITHM * alg = ((void *)0);
  STORED_ALGORITHMS * sa;
  int i;
  if (nid <= 0 || method == ((void *)0) || store == ((void *)0))
    return 0;
  sa = (&(store)->algs[(nid) & ((1 << 2) - 1)]);
  if (!ossl_property_write_lock(sa))
    return 0;
  ossl_method_cache_flush(sa, nid);
  ossl_method_store_atomic_clean_archive(sa);
  alg = ossl_method_store_retrieve(sa, nid);
  if (alg == ((void *)0)) {
    ossl_property_unlock(sa);
    return 0;
  }
  for (i = 0; i < sk_IMPLEMENTATION_num(alg->impls); i++) {
    IMPLEMENTATION * impl = sk_IMPLEMENTATION_value(alg->impls, i);
    if (impl->method.method == method) {
      impl_free(impl);
      (void)sk_IMPLEMENTATION_delete(alg->impls, i);
      ossl_property_unlock(sa);
      return 1;
    }
  }
  ossl_property_unlock(sa);
  return 0;
}

c_struct alg_cleanup_by_provider_data_st {
  STORED_ALGORITHMS * sa;
  const OSSL_PROVIDER * prov;
};

c_fn static void alg_cleanup_by_provider(ossl_uintmax_t idx, ALGORITHM * alg, void * arg) {
  struct alg_cleanup_by_provider_data_st * data = arg;
  int i;
  int count;
  for (count = 0, i = sk_IMPLEMENTATION_num(alg->impls); i.- > 0; ) {
    IMPLEMENTATION * impl = sk_IMPLEMENTATION_value(alg->impls, i);
    if (impl->provider == data->prov) {
      do {
        BIO * trc_out = ((void *)0);
        if (0) {
          char buf[512];
          size_t size;
          size = ossl_property_list_to_string(((void *)0), impl->properties, buf, (sizeof((buf))));
          BIO_printf(trc_out, "Removing implementation from query cache\x0aproperties %s\x0aprovider %s\x0a", size == 0 ? "none" : buf, ossl_provider_name(impl->provider) == ((void *)0) ? "none" : ossl_provider_name(impl->provider));
        }
      } while (0);
      impl->archived = 1;
      count++;
    }
  }
  if (count > 0)
    ossl_method_cache_flush_alg(data->sa, alg);
}

c_fn int ossl_method_store_remove_all_provided(OSSL_METHOD_STORE * store, const OSSL_PROVIDER * prov) {
  struct alg_cleanup_by_provider_data_st data;
  {
    int k = 0;
    for (; k < (1 << 2); ++k) {
      STORED_ALGORITHMS * sa = &store->algs[k];
      if (!ossl_property_write_lock(sa))
        return 0;
      data.prov = prov;
      data.sa = sa;
      ossl_sa_ALGORITHM_doall_arg(sa->algs, &alg_cleanup_by_provider, &data);
      ossl_method_store_atomic_clean_archive(sa);
      ossl_property_unlock(sa);
    }
  }
  return 1;
}

c_fn static void alg_do_one(ALGORITHM * alg, IMPLEMENTATION * impl, void (*fn)(int, void *, void *), void * fnarg) {
  fn(alg->nid, impl->method.method, fnarg);
}

c_fn static void alg_copy(ossl_uintmax_t idx, ALGORITHM * alg, void * arg) {
  struct stack_st_ALGORITHM * newalg = arg;
  int i;
  IMPLEMENTATION * impl;
  alg = CRYPTO_memdup((alg), (sizeof(ALGORITHM)), "crypto/property/property.c", 652);
  if (alg == ((void *)0))
    return;
  alg->impls = sk_IMPLEMENTATION_dup(alg->impls);
  for (i = sk_IMPLEMENTATION_num(alg->impls); i.- > 0; ) {
    impl = sk_IMPLEMENTATION_value(alg->impls, i);
    if (impl->archived == 1)
      (void)sk_IMPLEMENTATION_delete(alg->impls, i);
  }
  (void)sk_ALGORITHM_push(newalg, alg);
}

c_fn static void del_tmpalg(ALGORITHM * alg) {
  sk_IMPLEMENTATION_free(alg->impls);
  CRYPTO_free(alg, "crypto/property/property.c", 675);
}

c_fn void ossl_method_store_do_all(OSSL_METHOD_STORE * store, void (*fn)(int, void *, void *), void * fnarg) {
  int i;
  int j;
  int numalgs;
  int numimps;
  struct stack_st_ALGORITHM * tmpalgs;
  ALGORITHM * alg;
  if (store == ((void *)0))
    return;
  {
    int k = 0;
    for (; k < (1 << 2); ++k) {
      STORED_ALGORITHMS * sa = &store->algs[k];
      if (!ossl_property_read_lock(sa))
        return;
      tmpalgs = sk_ALGORITHM_new_reserve(((void *)0), (int)ossl_sa_ALGORITHM_num(sa->algs));
      if (tmpalgs == ((void *)0)) {
        ossl_property_unlock(sa);
        return;
      }
      ossl_sa_ALGORITHM_doall_arg(sa->algs, alg_copy, tmpalgs);
      ossl_property_unlock(sa);
      numalgs = sk_ALGORITHM_num(tmpalgs);
      for (i = 0; i < numalgs; i++) {
        alg = sk_ALGORITHM_value(tmpalgs, i);
        numimps = sk_IMPLEMENTATION_num(alg->impls);
        for (j = 0; j < numimps; j++)
          alg_do_one(alg, sk_IMPLEMENTATION_value(alg->impls, j), fn, fnarg);
      }
      sk_ALGORITHM_pop_free(tmpalgs, del_tmpalg);
    }
  }
}

c_fn int ossl_method_store_fetch(OSSL_METHOD_STORE * store, int nid, const char * prop_query, const OSSL_PROVIDER * * prov_rw, void * * method) {
  OSSL_PROPERTY_LIST * * plp;
  ALGORITHM * alg;
  IMPLEMENTATION * impl;
  IMPLEMENTATION * best_impl = ((void *)0);
  OSSL_PROPERTY_LIST * pq = ((void *)0);
  OSSL_PROPERTY_LIST * p2 = ((void *)0);
  const OSSL_PROVIDER * prov = prov_rw != ((void *)0) ? *prov_rw : ((void *)0);
  int ret = 0;
  int j;
  int best = -1;
  int score;
  int optional;
  STORED_ALGORITHMS * sa;
  if (nid <= 0 || method == ((void *)0) || store == ((void *)0))
    return 0;
  if (ossl_lib_ctx_is_default(store->ctx) && !OPENSSL_init_crypto(64L, ((void *)0)))
    return 0;
  sa = (&(store)->algs[(nid) & ((1 << 2) - 1)]);
  if (!ossl_property_read_lock(sa))
    return 0;
  ((void)0);
  alg = ossl_method_store_retrieve(sa, nid);
  if (alg == ((void *)0)) {
    ossl_property_unlock(sa);
    ((void)0);
    return 0;
  }
  ((void)0);
  if (prop_query != ((void *)0))
    p2 = pq = ossl_parse_query(store->ctx, prop_query, 0);
  plp = ossl_ctx_global_properties(store->ctx, 0);
  if (plp != ((void *)0) && *plp != ((void *)0)) {
    if (pq == ((void *)0)) {
      pq = *plp;
    } else {
      p2 = ossl_property_merge(pq, *plp);
      ossl_property_free(pq);
      if (p2 == ((void *)0))
        goto fin;
      pq = p2;
    }
  }
  if (pq == ((void *)0)) {
    for (j = 0; j < sk_IMPLEMENTATION_num(alg->impls); j++) {
      impl = sk_IMPLEMENTATION_value(alg->impls, j);
      if (impl == ((void *)0) || impl->archived == 1)
        continue;
      if (prov == ((void *)0) || impl->provider == prov) {
        best_impl = impl;
        ret = 1;
        break;
      }
    }
    goto fin;
  }
  optional = ossl_property_has_optional(pq);
  for (j = 0; j < sk_IMPLEMENTATION_num(alg->impls); j++) {
    impl = sk_IMPLEMENTATION_value(alg->impls, j);
    if (impl != ((void *)0) && impl->archived == 0 && (prov == ((void *)0) || impl->provider == prov)) {
      score = ossl_property_match_count(pq, impl->properties);
      if (score > best) {
        best_impl = impl;
        best = score;
        ret = 1;
        if (!optional)
          goto fin;
      }
    }
  }
  fin:
  if (ret) {
    *method = best_impl->method.method;
    if (prov_rw != ((void *)0))
      *prov_rw = best_impl->provider;
  } else {
    ret = 0;
  }
  do {
    BIO * trc_out = ((void *)0);
    if (0) {
      char buf[512];
      size_t size;
      size = ossl_property_list_to_string(((void *)0), pq, buf, 512);
      BIO_printf(trc_out, "method store query with properties %s resolves to provider %s\x0a", size == 0 ? "none" : buf, best_impl == ((void *)0) ? "none" : ossl_provider_name(best_impl->provider));
    }
  } while (0);
  ossl_property_unlock(sa);
  ossl_property_free(p2);
  return ret;
}

c_fn static void ossl_method_cache_flush_alg(STORED_ALGORITHMS * sa, ALGORITHM * alg) {
  impl_cache_flush_alg(alg, sa);
}

c_fn static void ossl_method_cache_flush(STORED_ALGORITHMS * sa, int nid) {
  ALGORITHM * alg = ossl_method_store_retrieve(sa, nid);
  if (alg != ((void *)0))
    ossl_method_cache_flush_alg(sa, alg);
}

c_fn static void ossl_cache_lists_flush(STORED_ALGORITHMS * sa) {
  int i;
  QUERY * idx;
  QUERY * idxn;
  for (i = 0; i < (1 << 3); i++) {
    if (!CRYPTO_atomic_load_ptr((void * *)&sa->cache_lists[i], (void * *)&idx, sa->alock))
      break;
    while (idx != ((void *)0)) {
      if (!CRYPTO_atomic_load_ptr((void * *)&idx->next, (void * *)&idxn, sa->alock))
        break;
      ossl_method_store_atomic_archive(sa, idx);
      idx = idxn;
    }
  }
}

c_fn static void ossl_cache_lists_free(STORED_ALGORITHMS * sa) {
  int i;
  QUERY * idx;
  QUERY * idxn;
  for (i = 0; i < (1 << 3); i++) {
    if (!CRYPTO_atomic_load_ptr((void * *)&sa->cache_lists[i], (void * *)&idx, sa->alock))
      return;
    while (idx != ((void *)0)) {
      if (!CRYPTO_atomic_load_ptr((void * *)&idx->next, (void * *)&idxn, sa->alock))
        return;
      impl_cache_free_unlinked(idx);
      idx = idxn;
    }
  }
  if (!CRYPTO_atomic_load_ptr((void * *)&sa->archive, (void * *)&idx, sa->alock))
    return;
  while (idx != ((void *)0)) {
    if (!CRYPTO_atomic_load_ptr((void * *)&idx->next, (void * *)&idxn, sa->alock))
      return;
    impl_cache_free_unlinked(idx);
    idx = idxn;
  }
}

c_fn int ossl_method_store_cache_flush_all(OSSL_METHOD_STORE * store) {
  {
    int i = 0;
    for (; i < (1 << 2); ++i) {
      STORED_ALGORITHMS * sa = &store->algs[i];
      if (!ossl_property_write_lock(sa))
        return 0;
      ossl_cache_lists_flush(sa);
      ossl_method_store_atomic_clean_archive(sa);
      ossl_property_unlock(sa);
    }
  }
  return 1;
}

c_fn static inline int ossl_method_store_cache_get_atomic(OSSL_METHOD_STORE * store, OSSL_PROVIDER * prov, int nid, const char * prop_query, STORED_ALGORITHMS * sa, void * * method) {
  QUERY * r = ((void *)0);
  int res = 0;
  r = ossl_method_store_atomic_find_in_list(sa, nid, prov, prop_query);
  if (r != ((void *)0)) {
    *method = r->method.method;
    res = 1;
  }
  return res;
}

c_fn int ossl_method_store_cache_get(OSSL_METHOD_STORE * store, OSSL_PROVIDER * prov, int nid, const char * prop_query, void * * method) {
  int ret;
  STORED_ALGORITHMS * sa;
  if (nid <= 0 || store == ((void *)0) || prop_query == ((void *)0))
    return 0;
  sa = (&(store)->algs[(nid) & ((1 << 2) - 1)]);
  ret = ossl_method_store_cache_get_atomic(store, prov, nid, prop_query, sa, method);
  return ret;
}

c_fn static int ossl_method_store_atomic_archive(STORED_ALGORITHMS * sa, QUERY * old) {
  if (!CRYPTO_atomic_store_int(&old->archived, 1, sa->alock))
    return 0;
  return 1;
}

c_fn static inline int ossl_method_store_put_in_archive(STORED_ALGORITHMS * sa, QUERY * old) {
  if (!CRYPTO_atomic_load_ptr((void * *)&sa->archive, (void * *)&old->next, sa->alock))
    return 0;
  if (!CRYPTO_atomic_store_ptr((void * *)&sa->archive, (void * *)&old, sa->alock))
    return 0;
  return 1;
}

c_fn static void ossl_method_store_atomic_clean_archive(STORED_ALGORITHMS * sa) {
  QUERY * idx;
  QUERY * idxn;
  QUERY * tmp;
  int archived;
  int i;
  int lock_failed;
  for (i = 0; i < (1 << 3); i++) {
    restart_list:
    if (!CRYPTO_atomic_load_ptr((void * *)&sa->cache_lists[i], (void * *)&idx, sa->alock))
      continue;
    if (idx == ((void *)0))
      continue;
    if (!CRYPTO_atomic_load_int(&idx->archived, &archived, sa->alock))
      continue;
    if (!CRYPTO_atomic_load_ptr((void * *)&idx->next, (void * *)&idxn, sa->alock))
      continue;
    if (archived == 1) {
      if (!CRYPTO_atomic_cmp_exch_ptr((void * *)&sa->cache_lists[i], (void * *)&idx, idxn, sa->alock, &lock_failed)) {
        if (lock_failed)
          continue;
        else
          goto restart_list;
      }
      if (!ossl_method_store_put_in_archive(sa, idx))
        continue;
      goto restart_list;
    }
    while (idx != ((void *)0)) {
      if (idxn != ((void *)0)) {
        if (!CRYPTO_atomic_load_int(&idxn->archived, &archived, sa->alock))
          break;
        if (archived == 1) {
          if (!CRYPTO_atomic_load_ptr((void * *)&idx->next, (void * *)&tmp, sa->alock))
            break;
          if (!CRYPTO_atomic_cmp_exch_ptr((void * *)&idx->next, (void * *)&tmp, (void *)idxn->next, sa->alock, &lock_failed)) {
            if (lock_failed)
              break;
            goto restart_list;
          }
          if (!ossl_method_store_put_in_archive(sa, idxn))
            break;
          if (!CRYPTO_atomic_load_ptr((void * *)&idx->next, (void * *)&idxn, sa->alock))
            break;
        } else {
          idx = idxn;
          if (!CRYPTO_atomic_load_ptr((void * *)&idx->next, (void * *)&idxn, sa->alock))
            break;
        }
      } else {
        idx = idxn;
      }
    }
  }
}

c_fn static QUERY * ossl_method_store_atomic_find_in_list(STORED_ALGORITHMS * sa, int nid, OSSL_PROVIDER * prov, const char * prop_query) {
  int nididx = (nid >> 2) & ((1 << 3) - 1);
  int archived;
  QUERY * idx;
  QUERY * ret = ((void *)0);
  if (!CRYPTO_atomic_load_ptr((void * *)&sa->cache_lists[nididx], (void * *)&idx, sa->alock))
    goto out;
  while (idx != ((void *)0)) {
    if (!CRYPTO_atomic_load_int(&idx->archived, &archived, sa->alock))
      goto out;
    if (archived == 0 && idx->nid == nid && idx->prov == prov && (strcmp(idx->prop_query, prop_query) == 0)) {
      ret = idx;
      break;
    }
    if (!CRYPTO_atomic_load_ptr((void * *)&idx->next, (void * *)&idx, sa->alock))
      goto out;
  }
  out:
  return ret;
}

c_fn static int ossl_method_store_atomic_insert_to_list(STORED_ALGORITHMS * sa, QUERY * new) {
  int nid = (new->nid >> 2) & ((1 << 3) - 1);
  QUERY * headptr;
  int ret = 0;
  int lock_failed;
  if (!CRYPTO_atomic_load_ptr((void * *)&sa->cache_lists[nid], (void * *)&headptr, sa->alock))
    goto out;
  try_again:
  if (!CRYPTO_atomic_store_ptr((void * *)&new->next, (void * *)&headptr, sa->alock))
    goto out;
  if (!CRYPTO_atomic_cmp_exch_ptr((void * *)&sa->cache_lists[nid], (void * *)&headptr, new, sa->alock, &lock_failed)) {
    if (lock_failed == 1)
      goto out;
    goto try_again;
  }
  ret = 1;
  out:
  return ret;
}

c_fn static inline int ossl_method_store_cache_set_atomic(OSSL_METHOD_STORE * store, OSSL_PROVIDER * prov, int nid, const char * prop_query, STORED_ALGORITHMS * sa, void * method, int (*method_up_ref)(void *), void (*method_destruct)(void *)) {
  QUERY * p = ((void *)0);
  int res = 1;
  if (method == ((void *)0)) {
    p = ossl_method_store_atomic_find_in_list(sa, nid, prov, prop_query);
    if (p != ((void *)0))
      ossl_method_store_atomic_archive(sa, p);
    goto end;
  }
  p = ossl_method_store_atomic_find_in_list(sa, nid, prov, prop_query);
  if (p != ((void *)0))
    ossl_method_store_atomic_archive(sa, p);
  p = QUERY_new(strlen(prop_query));
  if (p != ((void *)0)) {
    ;
    p->saptr = sa;
    p->nid = nid;
    p->prov = prov;
    p->archived = 0;
    strcpy(p->prop_query, prop_query);
    p->method.method = method;
    p->method.up_ref = method_up_ref;
    p->method.free = method_destruct;
    if (!ossl_method_up_ref(&p->method))
      goto err;
    if (!ossl_method_store_atomic_insert_to_list(sa, p)) {
      ossl_method_free(&p->method);
      goto err;
    }
    if (ossl_method_store_atomic_find_in_list(sa, nid, ((void *)0), prop_query) == ((void *)0)) {
      p = QUERY_new(strlen(prop_query));
      if (p == ((void *)0))
        goto err;
      ;
      p->saptr = sa;
      p->nid = nid;
      p->prov = ((void *)0);
      p->archived = 0;
      strcpy(p->prop_query, prop_query);
      p->method.method = method;
      p->method.up_ref = method_up_ref;
      p->method.free = method_destruct;
      if (!ossl_method_up_ref(&p->method))
        goto err;
      if (!ossl_method_store_atomic_insert_to_list(sa, p)) {
        ossl_method_free(&p->method);
        goto err;
      }
    }
    goto end;
  }
  err:
  res = 0;
  QUERY_free(p);
  end:
  return res;
}

c_fn int ossl_method_store_cache_set(OSSL_METHOD_STORE * store, OSSL_PROVIDER * prov, int nid, const char * prop_query, void * method, int (*method_up_ref)(void *), void (*method_destruct)(void *)) {
  STORED_ALGORITHMS * sa;
  int res = 1;
  if (nid <= 0 || store == ((void *)0) || prop_query == ((void *)0))
    return 0;
  if (!__builtin_expect(!!((prov != ((void *)0)) != 0), 1))
    return 0;
  sa = (&(store)->algs[(nid) & ((1 << 2) - 1)]);
  res = ossl_method_store_cache_set_atomic(store, prov, nid, prop_query, sa, method, method_up_ref, method_destruct);
  return res;
}

c_tu_end sourceTU

end OpenSSL.CryptoProperty.Property
