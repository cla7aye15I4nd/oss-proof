import C99.DSL

set_option maxRecDepth 2000000
set_option maxHeartbeats 0

namespace OpenSSL.Crypto.ThreadsCommon

open C99

c_tu_begin sourceTU "crypto/threads_common.c"


c_typedef unsigned long size_t;

c_typedef unsigned char __uint8_t;

c_typedef unsigned long __uintmax_t;

c_typedef unsigned int pthread_key_t;

c_typedef int pthread_once_t;

c_typedef __uint8_t uint8_t;

c_typedef unsigned long uintptr_t;

c_typedef __uintmax_t uintmax_t;

c_typedef uintmax_t ossl_uintmax_t;

c_fwd struct ossl_lib_ctx_st;

c_typedef struct ossl_lib_ctx_st OSSL_LIB_CTX;

c_pp "void * CRYPTO_calloc(size_t, size_t, const char *, int) __attribute__((malloc));"
c_proto void * CRYPTO_calloc(size_t num, size_t size, const char * file, int line);

c_proto void CRYPTO_free(void * ptr, const char * file, int line);

c_typedef pthread_once_t CRYPTO_ONCE;

c_typedef pthread_key_t CRYPTO_THREAD_LOCAL;

c_proto int CRYPTO_THREAD_run_once(CRYPTO_ONCE * once, void (*init)(void));

c_proto int CRYPTO_THREAD_init_local(CRYPTO_THREAD_LOCAL * key, void (*cleanup)(void *));

c_proto void * CRYPTO_THREAD_get_local(CRYPTO_THREAD_LOCAL * key);

c_proto int CRYPTO_THREAD_set_local(CRYPTO_THREAD_LOCAL * key, void * val);

c_proto OSSL_LIB_CTX * ossl_lib_ctx_get_concrete(OSSL_LIB_CTX * ctx);

c_fwd struct sparse_array_st;

c_typedef struct sparse_array_st OPENSSL_SA;

c_proto OPENSSL_SA * ossl_sa_new(void);

c_proto void ossl_sa_free(OPENSSL_SA * sa);

c_proto void ossl_sa_free_leaves(OPENSSL_SA * sa);

c_proto size_t ossl_sa_num(const OPENSSL_SA * sa);

c_proto void ossl_sa_doall_arg(const OPENSSL_SA * sa, void (*leaf)(ossl_uintmax_t, void *, void *), void * arg2);

c_proto void * ossl_sa_get(const OPENSSL_SA * sa, ossl_uintmax_t n);

c_proto int ossl_sa_set(OPENSSL_SA * sa, ossl_uintmax_t n, void * val);

c_typedef enum { CRYPTO_THREAD_LOCAL_RCU_KEY = 0, CRYPTO_THREAD_LOCAL_DRBG_PRIV_KEY, CRYPTO_THREAD_LOCAL_DRBG_PUB_KEY, CRYPTO_THREAD_LOCAL_ERR_KEY, CRYPTO_THREAD_LOCAL_ASYNC_CTX_KEY, CRYPTO_THREAD_LOCAL_ASYNC_POOL_KEY, CRYPTO_THREAD_LOCAL_TEVENT_KEY, CRYPTO_THREAD_LOCAL_TANDEM_ID_KEY, CRYPTO_THREAD_LOCAL_FIPS_DEFERRED_KEY, CRYPTO_THREAD_LOCAL_RAND_SEED_KEY, CRYPTO_THREAD_LOCAL_KEY_MAX } CRYPTO_THREAD_LOCAL_KEY_ID;

c_typedef void * CTX_TABLE_ENTRY;

c_fwd struct sparse_array_st_CTX_TABLE_ENTRY;

c_typedef void (*sa_CTX_TABLE_ENTRY_leaffunc)(ossl_uintmax_t, CTX_TABLE_ENTRY *);

c_typedef void (*sa_CTX_TABLE_ENTRY_leaffunc_arg)(ossl_uintmax_t, CTX_TABLE_ENTRY *, void *);

c_pp "__attribute__((unused))"
c_fn static inline struct sparse_array_st_CTX_TABLE_ENTRY * ossl_sa_CTX_TABLE_ENTRY_new(void) {
  return (struct sparse_array_st_CTX_TABLE_ENTRY *)ossl_sa_new();
}

c_pp "__attribute__((unused))"
c_fn static inline void ossl_sa_CTX_TABLE_ENTRY_free(struct sparse_array_st_CTX_TABLE_ENTRY * sa) {
  ossl_sa_free((OPENSSL_SA *)sa);
}

c_pp "__attribute__((unused))"
c_fn static inline void ossl_sa_CTX_TABLE_ENTRY_free_leaves(struct sparse_array_st_CTX_TABLE_ENTRY * sa) {
  ossl_sa_free_leaves((OPENSSL_SA *)sa);
}

c_pp "__attribute__((unused))"
c_fn static inline size_t ossl_sa_CTX_TABLE_ENTRY_num(const struct sparse_array_st_CTX_TABLE_ENTRY * sa) {
  return ossl_sa_num((OPENSSL_SA *)sa);
}

c_pp "__attribute__((unused))"
c_fn static void ossl_sa_CTX_TABLE_ENTRY_doall_thunk(ossl_uintmax_t idx, void * leaf, void * arg) {
  sa_CTX_TABLE_ENTRY_leaffunc fn = *(sa_CTX_TABLE_ENTRY_leaffunc *)arg;
  (*fn)(idx, (CTX_TABLE_ENTRY *)leaf);
}

c_pp "__attribute__((unused))"
c_fn static inline void ossl_sa_CTX_TABLE_ENTRY_doall(const struct sparse_array_st_CTX_TABLE_ENTRY * sa, void (*leaf)(ossl_uintmax_t, CTX_TABLE_ENTRY *)) {
  ossl_sa_doall_arg((OPENSSL_SA *)sa, ossl_sa_CTX_TABLE_ENTRY_doall_thunk, &leaf);
}

c_struct ossl_sa_CTX_TABLE_ENTRY_doall_thunk {
  sa_CTX_TABLE_ENTRY_leaffunc_arg fn;
  void * arg;
};

c_pp "__attribute__((unused))"
c_fn static void ossl_sa_CTX_TABLE_ENTRY_doall_arg_thunk(ossl_uintmax_t idx, void * leaf, void * arg) {
  struct ossl_sa_CTX_TABLE_ENTRY_doall_thunk * t = arg;
  (*t->fn)(idx, (CTX_TABLE_ENTRY *)leaf, t->arg);
}

c_pp "__attribute__((unused))"
c_fn static inline void ossl_sa_CTX_TABLE_ENTRY_doall_arg(const struct sparse_array_st_CTX_TABLE_ENTRY * sa, void (*leaf)(ossl_uintmax_t, CTX_TABLE_ENTRY *, void *), void * arg) {
  struct ossl_sa_CTX_TABLE_ENTRY_doall_thunk t;
  t.fn = leaf;
  t.arg = arg;
  ossl_sa_doall_arg((OPENSSL_SA *)sa, ossl_sa_CTX_TABLE_ENTRY_doall_arg_thunk, &t);
}

c_pp "__attribute__((unused))"
c_fn static inline CTX_TABLE_ENTRY * ossl_sa_CTX_TABLE_ENTRY_get(const struct sparse_array_st_CTX_TABLE_ENTRY * sa, ossl_uintmax_t n) {
  return (CTX_TABLE_ENTRY *)ossl_sa_get((OPENSSL_SA *)sa, n);
}

c_pp "__attribute__((unused))"
c_fn static inline int ossl_sa_CTX_TABLE_ENTRY_set(struct sparse_array_st_CTX_TABLE_ENTRY * sa, ossl_uintmax_t n, CTX_TABLE_ENTRY * val) {
  return ossl_sa_set((OPENSSL_SA *)sa, n, (void *)val);
}

c_fwd struct sparse_array_st_CTX_TABLE_ENTRY;

c_struct master_key_entry {
  struct sparse_array_st_CTX_TABLE_ENTRY * ctx_table;
};

c_typedef struct master_key_entry MASTER_KEY_ENTRY;

c_global static CRYPTO_THREAD_LOCAL master_key;

c_global static uint8_t master_key_init = 0;

c_global static CRYPTO_ONCE master_once = 0;

c_fn static void clean_master_key_id(MASTER_KEY_ENTRY * entry) {
  ossl_sa_CTX_TABLE_ENTRY_free(entry->ctx_table);
}

c_fn static void clean_master_key(void * data) {
  MASTER_KEY_ENTRY * mkey = data;
  int i;
  if (data == ((void *)0))
    return;
  for (i = 0; i < CRYPTO_THREAD_LOCAL_KEY_MAX; i++) {
    if (mkey[i].ctx_table != ((void *)0))
      clean_master_key_id(&mkey[i]);
  }
  CRYPTO_free(mkey, "crypto/threads_common.c", 202);
}

c_fn static void init_master_key(void) {
  if (!CRYPTO_THREAD_init_local(&master_key, clean_master_key))
    return;
  master_key_init = 1;
}

c_fn void * CRYPTO_THREAD_get_local_ex(CRYPTO_THREAD_LOCAL_KEY_ID id, OSSL_LIB_CTX * ctx) {
  MASTER_KEY_ENTRY * mkey;
  CTX_TABLE_ENTRY ctxd;
  ctx = (ctx == (void *)1) ? ((void *)0) : ossl_lib_ctx_get_concrete(ctx);
  if (!CRYPTO_THREAD_run_once(&master_once, init_master_key))
    return ((void *)0);
  if (!__builtin_expect(!!((id < CRYPTO_THREAD_LOCAL_KEY_MAX) != 0), 1))
    return ((void *)0);
  mkey = CRYPTO_THREAD_get_local(&master_key);
  if (mkey == ((void *)0))
    return ((void *)0);
  if (mkey[id].ctx_table == ((void *)0))
    return ((void *)0);
  ctxd = ossl_sa_CTX_TABLE_ENTRY_get(mkey[id].ctx_table, (uintptr_t)ctx);
  return ctxd;
}

c_fn int CRYPTO_THREAD_set_local_ex(CRYPTO_THREAD_LOCAL_KEY_ID id, OSSL_LIB_CTX * ctx, void * data) {
  MASTER_KEY_ENTRY * mkey;
  ctx = (ctx == (void *)1) ? ((void *)0) : ossl_lib_ctx_get_concrete(ctx);
  if (!CRYPTO_THREAD_run_once(&master_once, init_master_key))
    return 0;
  if (!__builtin_expect(!!((id < CRYPTO_THREAD_LOCAL_KEY_MAX) != 0), 1))
    return 0;
  mkey = CRYPTO_THREAD_get_local(&master_key);
  if (mkey == ((void *)0)) {
    mkey = CRYPTO_calloc(CRYPTO_THREAD_LOCAL_KEY_MAX, (sizeof(MASTER_KEY_ENTRY)), "crypto/threads_common.c", 362);
    if (mkey == ((void *)0))
      return 0;
    if (!CRYPTO_THREAD_set_local(&master_key, mkey)) {
      CRYPTO_free(mkey, "crypto/threads_common.c", 369);
      return 0;
    }
  }
  if (mkey[id].ctx_table == ((void *)0)) {
    mkey[id].ctx_table = ossl_sa_CTX_TABLE_ENTRY_new();
    if (mkey[id].ctx_table == ((void *)0))
      return 0;
  }
  return ossl_sa_CTX_TABLE_ENTRY_set(mkey[id].ctx_table, (uintptr_t)ctx, data);
}

c_fn void CRYPTO_THREAD_clean_local(void) {
  MASTER_KEY_ENTRY * mkey;
  if (master_key_init == 0)
    return;
  mkey = CRYPTO_THREAD_get_local(&master_key);
  if (mkey != ((void *)0)) {
    clean_master_key(mkey);
    CRYPTO_THREAD_set_local(&master_key, ((void *)0));
  }
}

c_tu_end sourceTU

end OpenSSL.Crypto.ThreadsCommon
