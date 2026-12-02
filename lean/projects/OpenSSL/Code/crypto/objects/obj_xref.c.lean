import C99.DSL

set_option maxRecDepth 2000000
set_option maxHeartbeats 0

namespace OpenSSL.CryptoObjects.ObjXref

open C99

c_tu_begin sourceTU "crypto/objects/obj_xref.c"


c_typedef unsigned long size_t;

c_typedef int pthread_once_t;

c_fwd struct stack_st;

c_typedef struct stack_st OPENSSL_STACK;

c_typedef int (*OPENSSL_sk_compfunc)(const void *, const void *);

c_typedef void (*OPENSSL_sk_freefunc)(void *);

c_typedef void (*OPENSSL_sk_freefunc_thunk)(OPENSSL_sk_freefunc, void *);

c_typedef void * (*OPENSSL_sk_copyfunc)(const void *);

c_typedef void * (*OPENSSL_sk_copyfunc_thunk)(OPENSSL_sk_copyfunc, const void *);

c_proto void * OPENSSL_sk_value(const OPENSSL_STACK * arg0, int arg1);

c_proto OPENSSL_STACK * OPENSSL_sk_new(OPENSSL_sk_compfunc cmp);

c_proto OPENSSL_STACK * OPENSSL_sk_set_thunks(OPENSSL_STACK * st, OPENSSL_sk_freefunc_thunk f_thunk);

c_typedef int (*c2lean_fp_1)(const void *, const void *);

c_proto OPENSSL_STACK * OPENSSL_sk_set_cmp_thunks(OPENSSL_STACK * st, int (*c_thunk)(c2lean_fp_1, const void *, const void *));

c_proto OPENSSL_STACK * OPENSSL_sk_set_copy_thunks(OPENSSL_STACK * st, OPENSSL_sk_copyfunc_thunk cp_thunk);

c_proto void OPENSSL_sk_free(OPENSSL_STACK * arg0);

c_proto void OPENSSL_sk_pop_free(OPENSSL_STACK * st, OPENSSL_sk_freefunc func);

c_proto int OPENSSL_sk_find(const OPENSSL_STACK * st, const void * data);

c_proto int OPENSSL_sk_push(OPENSSL_STACK * st, const void * data);

c_proto void OPENSSL_sk_sort(OPENSSL_STACK * st);

c_typedef void CRYPTO_RWLOCK;

c_proto CRYPTO_RWLOCK * CRYPTO_THREAD_lock_new(void);

c_proto int CRYPTO_THREAD_read_lock(CRYPTO_RWLOCK * lock);

c_proto int CRYPTO_THREAD_write_lock(CRYPTO_RWLOCK * lock);

c_proto int CRYPTO_THREAD_unlock(CRYPTO_RWLOCK * lock);

c_proto void CRYPTO_THREAD_lock_free(CRYPTO_RWLOCK * lock);

c_pp "void * CRYPTO_malloc(size_t, const char *, int) __attribute__((malloc));"
c_proto void * CRYPTO_malloc(size_t num, const char * file, int line);

c_proto void CRYPTO_free(void * ptr, const char * file, int line);

c_typedef pthread_once_t CRYPTO_ONCE;

c_proto int CRYPTO_THREAD_run_once(CRYPTO_ONCE * once, void (*init)(void));

c_proto const void * OBJ_bsearch_(const void * key, const void * base, int num, int size, int (*cmp)(const void *, const void *));

c_typedef struct {
  int sign_id;
  int hash_id;
  int pkey_id;
} nid_triple;

c_fwd struct stack_st_nid_triple;

c_typedef int (*sk_nid_triple_compfunc)(const nid_triple *const *, const nid_triple *const *);

c_typedef void (*sk_nid_triple_freefunc)(nid_triple *);

c_typedef nid_triple * (*sk_nid_triple_copyfunc)(const nid_triple *);

c_fn static inline void sk_nid_triple_freefunc_thunk(OPENSSL_sk_freefunc freefunc_arg, void * ptr) {
  sk_nid_triple_freefunc freefunc = (sk_nid_triple_freefunc)freefunc_arg;
  freefunc((nid_triple *)ptr);
}

c_fn static inline void * sk_nid_triple_copyfunc_thunk(OPENSSL_sk_copyfunc copyfunc_arg, const void * ptr) {
  sk_nid_triple_copyfunc copyfunc = (sk_nid_triple_copyfunc)copyfunc_arg;
  return (void *)copyfunc((const nid_triple *)ptr);
}

c_fn static inline int sk_nid_triple_cmpfunc_thunk(int (*cmp)(const void *, const void *), const void * a, const void * b) {
  int (*realcmp)(const nid_triple *const *, const nid_triple *const *) = (int (*)(const nid_triple *const *, const nid_triple *const *))(cmp);
  const nid_triple *const * at = (const nid_triple *const *)a;
  const nid_triple *const * bt = (const nid_triple *const *)b;
  return realcmp(at, bt);
}

c_pp "__attribute__((unused))"
c_fn static inline nid_triple * sk_nid_triple_value(const struct stack_st_nid_triple * sk, int idx) {
  return (nid_triple *)OPENSSL_sk_value((const OPENSSL_STACK *)sk, idx);
}

c_pp "__attribute__((unused))"
c_fn static inline struct stack_st_nid_triple * sk_nid_triple_new(sk_nid_triple_compfunc compare) {
  OPENSSL_STACK * ret = OPENSSL_sk_new((OPENSSL_sk_compfunc)compare);
  OPENSSL_sk_freefunc_thunk f_thunk;
  f_thunk = (OPENSSL_sk_freefunc_thunk)sk_nid_triple_freefunc_thunk;
  OPENSSL_sk_set_cmp_thunks(ret, sk_nid_triple_cmpfunc_thunk);
  OPENSSL_sk_set_copy_thunks(ret, sk_nid_triple_copyfunc_thunk);
  return (struct stack_st_nid_triple *)OPENSSL_sk_set_thunks(ret, f_thunk);
}

c_pp "__attribute__((unused))"
c_fn static inline void sk_nid_triple_free(struct stack_st_nid_triple * sk) {
  OPENSSL_sk_free((OPENSSL_STACK *)sk);
}

c_pp "__attribute__((unused))"
c_fn static inline int sk_nid_triple_push(struct stack_st_nid_triple * sk, nid_triple * ptr) {
  return OPENSSL_sk_push((OPENSSL_STACK *)sk, (const void *)ptr);
}

c_pp "__attribute__((unused))"
c_fn static inline void sk_nid_triple_pop_free(struct stack_st_nid_triple * sk, sk_nid_triple_freefunc freefunc) {
  OPENSSL_sk_freefunc_thunk f_thunk;
  f_thunk = (OPENSSL_sk_freefunc_thunk)sk_nid_triple_freefunc_thunk;
  sk = (struct stack_st_nid_triple *)OPENSSL_sk_set_thunks((OPENSSL_STACK *)sk, f_thunk);
  OPENSSL_sk_pop_free((OPENSSL_STACK *)sk, (OPENSSL_sk_freefunc)freefunc);
}

c_pp "__attribute__((unused))"
c_fn static inline int sk_nid_triple_find(const struct stack_st_nid_triple * sk, nid_triple * ptr) {
  return OPENSSL_sk_find((const OPENSSL_STACK *)sk, (const void *)ptr);
}

c_pp "__attribute__((unused))"
c_fn static inline void sk_nid_triple_sort(struct stack_st_nid_triple * sk) {
  OPENSSL_sk_sort((OPENSSL_STACK *)sk);
}

c_global static const nid_triple sigoid_srt[72] = {
  { 7, 3, 6 }, { 8, 4, 6 }, { 42, 41, 6 }, { 65, 64, 6 }, { 66, 41, 116 }, { 70, 64, 67 }, { 96, 95, 6 }, { 104, 4, 19 },
  { 113, 64, 116 }, { 115, 64, 19 }, { 119, 117, 6 }, { 396, 257, 6 }, { 416, 64, 408 }, { 668, 672, 6 }, { 669, 673, 6 }, { 670, 674, 6 },
  { 671, 675, 6 }, { 791, 0, 408 }, { 792, 0, 408 }, { 793, 675, 408 }, { 794, 672, 408 }, { 795, 673, 408 }, { 796, 674, 408 }, { 802, 675, 116 },
  { 803, 672, 116 }, { 807, 809, 811 }, { 808, 809, 812 }, { 852, 809, 850 }, { 853, 809, 851 }, { 912, 0, 912 }, { 936, 64, 946 }, { 937, 675, 946 },
  { 938, 672, 946 }, { 939, 673, 946 }, { 940, 674, 946 }, { 941, 64, 947 }, { 942, 675, 947 }, { 943, 672, 947 }, { 944, 673, 947 }, { 945, 674, 947 },
  { 985, 982, 979 }, { 986, 983, 980 }, { 1087, 0, 1087 }, { 1088, 0, 1088 }, { 1106, 673, 116 }, { 1107, 674, 116 }, { 1112, 1096, 408 }, { 1113, 1097, 408 },
  { 1114, 1098, 408 }, { 1115, 1099, 408 }, { 1116, 1096, 6 }, { 1117, 1097, 6 }, { 1118, 1098, 6 }, { 1119, 1099, 6 }, { 1145, 1094, 6 }, { 1146, 1095, 6 },
  { 1204, 1143, 1172 }, { 1457, 0, 1457 }, { 1458, 0, 1458 }, { 1459, 0, 1459 }, { 1460, 0, 1460 }, { 1461, 0, 1461 }, { 1462, 0, 1462 }, { 1463, 0, 1463 },
  { 1464, 0, 1464 }, { 1465, 0, 1465 }, { 1466, 0, 1466 }, { 1467, 0, 1467 }, { 1468, 0, 1468 }, { 1469, 0, 1469 }, { 1470, 0, 1470 }, { 1471, 0, 1471 }
};

c_global static const nid_triple *const sigoid_srt_xref[52] = {
  &sigoid_srt[0], &sigoid_srt[1], &sigoid_srt[7], &sigoid_srt[2], &sigoid_srt[4], &sigoid_srt[3], &sigoid_srt[9], &sigoid_srt[5],
  &sigoid_srt[8], &sigoid_srt[12], &sigoid_srt[30], &sigoid_srt[35], &sigoid_srt[6], &sigoid_srt[10], &sigoid_srt[11], &sigoid_srt[13],
  &sigoid_srt[24], &sigoid_srt[20], &sigoid_srt[32], &sigoid_srt[37], &sigoid_srt[14], &sigoid_srt[44], &sigoid_srt[21], &sigoid_srt[33],
  &sigoid_srt[38], &sigoid_srt[15], &sigoid_srt[45], &sigoid_srt[22], &sigoid_srt[34], &sigoid_srt[39], &sigoid_srt[16], &sigoid_srt[23],
  &sigoid_srt[19], &sigoid_srt[31], &sigoid_srt[36], &sigoid_srt[25], &sigoid_srt[26], &sigoid_srt[27], &sigoid_srt[28], &sigoid_srt[40],
  &sigoid_srt[41], &sigoid_srt[54], &sigoid_srt[55], &sigoid_srt[50], &sigoid_srt[46], &sigoid_srt[51], &sigoid_srt[47], &sigoid_srt[52],
  &sigoid_srt[48], &sigoid_srt[53], &sigoid_srt[49], &sigoid_srt[56]
};

c_proto void ERR_new(void);

c_proto void ERR_set_debug(const char * file, int line, const char * func);

c_proto void ERR_set_error(int lib, int reason, const char * fmt, ...);

c_global static struct stack_st_nid_triple * sig_app;

c_global static struct stack_st_nid_triple * sigx_app;

c_global static CRYPTO_RWLOCK * sig_lock;

c_fn static int sig_cmp(const nid_triple * a, const nid_triple * b) {
  return a->sign_id - b->sign_id;
}

c_proto static int sig_cmp_BSEARCH_CMP_FN(const void * arg0, const void * arg1);

c_proto static nid_triple * OBJ_bsearch_sig(nid_triple * key, const nid_triple * base, int num);

c_fn static int sig_cmp_BSEARCH_CMP_FN(const void * a_, const void * b_) {
  const nid_triple * a = a_;
  const nid_triple * b = b_;
  return sig_cmp(a, b);
}

c_fn static nid_triple * OBJ_bsearch_sig(nid_triple * key, const nid_triple * base, int num) {
  return (nid_triple *)OBJ_bsearch_(key, base, num, (sizeof(nid_triple)), sig_cmp_BSEARCH_CMP_FN);
}

c_proto extern void dummy_prototype(void);

c_fn static int sig_sk_cmp(const nid_triple *const * a, const nid_triple *const * b) {
  return (*a)->sign_id - (*b)->sign_id;
}

c_proto static int sigx_cmp_BSEARCH_CMP_FN(const void * arg0, const void * arg1);

c_proto static int sigx_cmp(const nid_triple *const * arg0, const nid_triple *const * arg1);

c_proto static const nid_triple * * OBJ_bsearch_sigx(const nid_triple * * key, const nid_triple *const * base, int num);

c_fn static int sigx_cmp(const nid_triple *const * a, const nid_triple *const * b) {
  int ret;
  ret = (*a)->hash_id - (*b)->hash_id;
  if ((ret != 0) && ((*b)->hash_id != 0))
    return ret;
  return (*a)->pkey_id - (*b)->pkey_id;
}

c_fn static int sigx_cmp_BSEARCH_CMP_FN(const void * a_, const void * b_) {
  const nid_triple *const * a = a_;
  const nid_triple *const * b = b_;
  return sigx_cmp(a, b);
}

c_fn static const nid_triple * * OBJ_bsearch_sigx(const nid_triple * * key, const nid_triple *const * base, int num) {
  return (const nid_triple * *)OBJ_bsearch_(key, base, num, (sizeof(const nid_triple *)), sigx_cmp_BSEARCH_CMP_FN);
}

c_global static CRYPTO_ONCE sig_init = 0;

c_proto static int o_sig_init(void);

c_global static int o_sig_init_ossl_ret_ = 0;

c_fn static void o_sig_init_ossl_(void) {
  o_sig_init_ossl_ret_ = o_sig_init();
}

c_fn static int o_sig_init(void) {
  sig_lock = CRYPTO_THREAD_lock_new();
  return sig_lock != ((void *)0);
}

c_fn static inline int obj_sig_init(void) {
  return (CRYPTO_THREAD_run_once(&sig_init, o_sig_init_ossl_) ? o_sig_init_ossl_ret_ : 0);
}

c_fn static int ossl_obj_find_sigid_algs(int signid, int * pdig_nid, int * ppkey_nid, int lock) {
  nid_triple tmp;
  const nid_triple * rv;
  int idx;
  if (signid == 0)
    return 0;
  tmp.sign_id = signid;
  rv = OBJ_bsearch_sig(&tmp, sigoid_srt, ((sizeof((sigoid_srt))) / (sizeof(((sigoid_srt)[0])))));
  if (rv == ((void *)0)) {
    if (!obj_sig_init())
      return 0;
    if (lock && !CRYPTO_THREAD_read_lock(sig_lock)) {
      (ERR_new(), ERR_set_debug("crypto/objects/obj_xref.c", 82, __func__), ERR_set_error)((8), ((271 | ((1 << 18L) | (2 << 18L)))), ((void *)0));
      return 0;
    }
    if (sig_app != ((void *)0)) {
      idx = sk_nid_triple_find(sig_app, &tmp);
      if (idx >= 0)
        rv = sk_nid_triple_value(sig_app, idx);
    }
    if (lock)
      CRYPTO_THREAD_unlock(sig_lock);
    if (rv == ((void *)0))
      return 0;
  }
  if (pdig_nid != ((void *)0))
    *pdig_nid = rv->hash_id;
  if (ppkey_nid != ((void *)0))
    *ppkey_nid = rv->pkey_id;
  return 1;
}

c_fn int OBJ_find_sigid_algs(int signid, int * pdig_nid, int * ppkey_nid) {
  return ossl_obj_find_sigid_algs(signid, pdig_nid, ppkey_nid, 1);
}

c_fn int OBJ_find_sigid_by_algs(int * psignid, int dig_nid, int pkey_nid) {
  nid_triple tmp;
  const nid_triple * t = &tmp;
  const nid_triple * * rv;
  int idx;
  if (pkey_nid == 0)
    return 0;
  tmp.hash_id = dig_nid;
  tmp.pkey_id = pkey_nid;
  rv = OBJ_bsearch_sigx(&t, sigoid_srt_xref, ((sizeof((sigoid_srt_xref))) / (sizeof(((sigoid_srt_xref)[0])))));
  if (rv == ((void *)0)) {
    if (!obj_sig_init())
      return 0;
    if (!CRYPTO_THREAD_read_lock(sig_lock)) {
      (ERR_new(), ERR_set_debug("crypto/objects/obj_xref.c", 127, __func__), ERR_set_error)((8), ((271 | ((1 << 18L) | (2 << 18L)))), ((void *)0));
      return 0;
    }
    if (sigx_app != ((void *)0)) {
      idx = sk_nid_triple_find(sigx_app, &tmp);
      if (idx >= 0) {
        t = sk_nid_triple_value(sigx_app, idx);
        rv = &t;
      }
    }
    CRYPTO_THREAD_unlock(sig_lock);
    if (rv == ((void *)0))
      return 0;
  }
  if (psignid != ((void *)0))
    *psignid = (*rv)->sign_id;
  return 1;
}

c_fn int OBJ_add_sigid(int signid, int dig_id, int pkey_id) {
  nid_triple * ntr;
  int dnid = 0;
  int pnid = 0;
  int ret = 0;
  if (signid == 0 || pkey_id == 0)
    return 0;
  if (!obj_sig_init())
    return 0;
  if ((ntr = CRYPTO_malloc((sizeof((*ntr))), "crypto/objects/obj_xref.c", 158)) == ((void *)0))
    return 0;
  ntr->sign_id = signid;
  ntr->hash_id = dig_id;
  ntr->pkey_id = pkey_id;
  if (!CRYPTO_THREAD_write_lock(sig_lock)) {
    (ERR_new(), ERR_set_debug("crypto/objects/obj_xref.c", 165, __func__), ERR_set_error)((8), ((272 | ((1 << 18L) | (2 << 18L)))), ((void *)0));
    CRYPTO_free(ntr, "crypto/objects/obj_xref.c", 166);
    return 0;
  }
  if (ossl_obj_find_sigid_algs(signid, &dnid, &pnid, 0)) {
    ret = dnid == dig_id && pnid == pkey_id;
    goto err;
  }
  if (sig_app == ((void *)0)) {
    sig_app = sk_nid_triple_new(sig_sk_cmp);
    if (sig_app == ((void *)0))
      goto err;
  }
  if (sigx_app == ((void *)0)) {
    sigx_app = sk_nid_triple_new(sigx_cmp);
    if (sigx_app == ((void *)0))
      goto err;
  }
  if (!sk_nid_triple_push(sig_app, ntr))
    goto err;
  if (!sk_nid_triple_push(sigx_app, ntr)) {
    ntr = ((void *)0);
    goto err;
  }
  sk_nid_triple_sort(sig_app);
  sk_nid_triple_sort(sigx_app);
  ntr = ((void *)0);
  ret = 1;
  err:
  CRYPTO_free(ntr, "crypto/objects/obj_xref.c", 204);
  CRYPTO_THREAD_unlock(sig_lock);
  return ret;
}

c_fn static void sid_free(nid_triple * tt) {
  CRYPTO_free(tt, "crypto/objects/obj_xref.c", 211);
}

c_fn void OBJ_sigid_free(void) {
  sk_nid_triple_pop_free(sig_app, sid_free);
  sk_nid_triple_free(sigx_app);
  CRYPTO_THREAD_lock_free(sig_lock);
  sig_app = ((void *)0);
  sigx_app = ((void *)0);
  sig_lock = ((void *)0);
}

c_tu_end sourceTU

end OpenSSL.CryptoObjects.ObjXref
