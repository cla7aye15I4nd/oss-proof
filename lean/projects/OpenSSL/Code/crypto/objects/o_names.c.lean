import C99.DSL

set_option maxRecDepth 2000000
set_option maxHeartbeats 0

namespace OpenSSL.CryptoObjects.ONames

open C99

c_tu_begin sourceTU "crypto/objects/o_names.c"


c_typedef unsigned long size_t;

c_typedef int pthread_once_t;

c_typedef int (*__compar_fn_t)(const void *, const void *);

c_pp "extern void qsort(void *, size_t, size_t, __compar_fn_t) __attribute__((nonnull(1, 4)));"
c_proto extern void qsort(void * __base, size_t __nmemb, size_t __size, __compar_fn_t __compar);

c_pp "extern int strcmp(const char *, const char *) __attribute__((nothrow, pure, nonnull(1, 2)));"
c_proto extern int strcmp(const char * __s1, const char * __s2);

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

c_proto void OPENSSL_sk_pop_free(OPENSSL_STACK * st, OPENSSL_sk_freefunc func);

c_proto int OPENSSL_sk_push(OPENSSL_STACK * st, const void * data);

c_typedef void CRYPTO_RWLOCK;

c_proto CRYPTO_RWLOCK * CRYPTO_THREAD_lock_new(void);

c_proto int CRYPTO_THREAD_read_lock(CRYPTO_RWLOCK * lock);

c_proto int CRYPTO_THREAD_write_lock(CRYPTO_RWLOCK * lock);

c_proto int CRYPTO_THREAD_unlock(CRYPTO_RWLOCK * lock);

c_proto void CRYPTO_THREAD_lock_free(CRYPTO_RWLOCK * lock);

c_proto int OPENSSL_strcasecmp(const char * s1, const char * s2);

c_pp "void * CRYPTO_malloc(size_t, const char *, int) __attribute__((malloc));"
c_proto void * CRYPTO_malloc(size_t num, const char * file, int line);

c_pp "void * CRYPTO_zalloc(size_t, const char *, int) __attribute__((malloc));"
c_proto void * CRYPTO_zalloc(size_t num, const char * file, int line);

c_pp "void * CRYPTO_malloc_array(size_t, size_t, const char *, int) __attribute__((malloc));"
c_proto void * CRYPTO_malloc_array(size_t num, size_t size, const char * file, int line);

c_proto void CRYPTO_free(void * ptr, const char * file, int line);

c_typedef pthread_once_t CRYPTO_ONCE;

c_proto int CRYPTO_THREAD_run_once(CRYPTO_ONCE * once, void (*init)(void));

c_typedef int (*OPENSSL_LH_COMPFUNC)(const void *, const void *);

c_typedef int (*OPENSSL_LH_COMPFUNCTHUNK)(const void *, const void *, OPENSSL_LH_COMPFUNC);

c_typedef unsigned long (*OPENSSL_LH_HASHFUNC)(const void *);

c_typedef unsigned long (*OPENSSL_LH_HASHFUNCTHUNK)(const void *, OPENSSL_LH_HASHFUNC);

c_typedef void (*OPENSSL_LH_DOALL_FUNC)(void *);

c_typedef void (*OPENSSL_LH_DOALL_FUNC_THUNK)(void *, OPENSSL_LH_DOALL_FUNC);

c_typedef void (*OPENSSL_LH_DOALL_FUNCARG)(void *, void *);

c_typedef void (*OPENSSL_LH_DOALL_FUNCARG_THUNK)(void *, void *, OPENSSL_LH_DOALL_FUNCARG);

c_fwd struct lhash_st;

c_typedef struct lhash_st OPENSSL_LHASH;

c_proto int OPENSSL_LH_error(OPENSSL_LHASH * lh);

c_proto OPENSSL_LHASH * OPENSSL_LH_new(OPENSSL_LH_HASHFUNC h, OPENSSL_LH_COMPFUNC c);

c_proto OPENSSL_LHASH * OPENSSL_LH_set_thunks(OPENSSL_LHASH * lh, OPENSSL_LH_HASHFUNCTHUNK hw, OPENSSL_LH_COMPFUNCTHUNK cw, OPENSSL_LH_DOALL_FUNC_THUNK daw, OPENSSL_LH_DOALL_FUNCARG_THUNK daaw);

c_proto void OPENSSL_LH_free(OPENSSL_LHASH * lh);

c_proto void * OPENSSL_LH_insert(OPENSSL_LHASH * lh, void * data);

c_proto void * OPENSSL_LH_delete(OPENSSL_LHASH * lh, const void * data);

c_proto void * OPENSSL_LH_retrieve(OPENSSL_LHASH * lh, const void * data);

c_proto void OPENSSL_LH_doall(OPENSSL_LHASH * lh, OPENSSL_LH_DOALL_FUNC func);

c_proto void OPENSSL_LH_doall_arg_thunk(OPENSSL_LHASH * lh, OPENSSL_LH_DOALL_FUNCARG_THUNK daaw, OPENSSL_LH_DOALL_FUNCARG fn, void * arg);

c_proto unsigned long OPENSSL_LH_num_items(const OPENSSL_LHASH * lh);

c_proto unsigned long OPENSSL_LH_get_down_load(const OPENSSL_LHASH * lh);

c_proto void OPENSSL_LH_set_down_load(OPENSSL_LHASH * lh, unsigned long down_load);

c_proto void ERR_new(void);

c_proto void ERR_set_debug(const char * file, int line, const char * func);

c_proto void ERR_set_error(int lib, int reason, const char * fmt, ...);

c_struct obj_name_st {
  int type;
  int alias;
  const char * name;
  const char * data;
};

c_typedef struct obj_name_st OBJ_NAME;

c_proto int OBJ_NAME_init(void);

c_proto int OBJ_NAME_remove(const char * name, int type);

c_proto void OBJ_NAME_do_all(int type, void (*fn)(const OBJ_NAME *, void *), void * arg);

c_proto unsigned long ossl_lh_strcasehash(const char * arg0);

c_struct name_funcs_st {
  unsigned long (*hash_func)(const char *);
  int (*cmp_func)(const char *, const char *);
  void (*free_func)(const char *, int, const char *);
};

c_typedef struct name_funcs_st NAME_FUNCS;

c_fwd struct stack_st_NAME_FUNCS;

c_typedef void (*sk_NAME_FUNCS_freefunc)(NAME_FUNCS *);

c_typedef NAME_FUNCS * (*sk_NAME_FUNCS_copyfunc)(const NAME_FUNCS *);

c_fn static inline void sk_NAME_FUNCS_freefunc_thunk(OPENSSL_sk_freefunc freefunc_arg, void * ptr) {
  sk_NAME_FUNCS_freefunc freefunc = (sk_NAME_FUNCS_freefunc)freefunc_arg;
  freefunc((NAME_FUNCS *)ptr);
}

c_fn static inline void * sk_NAME_FUNCS_copyfunc_thunk(OPENSSL_sk_copyfunc copyfunc_arg, const void * ptr) {
  sk_NAME_FUNCS_copyfunc copyfunc = (sk_NAME_FUNCS_copyfunc)copyfunc_arg;
  return (void *)copyfunc((const NAME_FUNCS *)ptr);
}

c_fn static inline int sk_NAME_FUNCS_cmpfunc_thunk(int (*cmp)(const void *, const void *), const void * a, const void * b) {
  int (*realcmp)(const NAME_FUNCS *const *, const NAME_FUNCS *const *) = (int (*)(const NAME_FUNCS *const *, const NAME_FUNCS *const *))(cmp);
  const NAME_FUNCS *const * at = (const NAME_FUNCS *const *)a;
  const NAME_FUNCS *const * bt = (const NAME_FUNCS *const *)b;
  return realcmp(at, bt);
}

c_pp "__attribute__((unused))"
c_fn static inline int sk_NAME_FUNCS_num(const struct stack_st_NAME_FUNCS * sk) {
  return OPENSSL_sk_num((const OPENSSL_STACK *)sk);
}

c_pp "__attribute__((unused))"
c_fn static inline NAME_FUNCS * sk_NAME_FUNCS_value(const struct stack_st_NAME_FUNCS * sk, int idx) {
  return (NAME_FUNCS *)OPENSSL_sk_value((const OPENSSL_STACK *)sk, idx);
}

c_pp "__attribute__((unused))"
c_fn static inline struct stack_st_NAME_FUNCS * sk_NAME_FUNCS_new_null(void) {
  OPENSSL_STACK * ret = OPENSSL_sk_new_null();
  OPENSSL_sk_freefunc_thunk f_thunk;
  f_thunk = (OPENSSL_sk_freefunc_thunk)sk_NAME_FUNCS_freefunc_thunk;
  OPENSSL_sk_set_cmp_thunks(ret, sk_NAME_FUNCS_cmpfunc_thunk);
  OPENSSL_sk_set_copy_thunks(ret, sk_NAME_FUNCS_copyfunc_thunk);
  return (struct stack_st_NAME_FUNCS *)OPENSSL_sk_set_thunks(ret, f_thunk);
}

c_pp "__attribute__((unused))"
c_fn static inline int sk_NAME_FUNCS_push(struct stack_st_NAME_FUNCS * sk, NAME_FUNCS * ptr) {
  return OPENSSL_sk_push((OPENSSL_STACK *)sk, (const void *)ptr);
}

c_pp "__attribute__((unused))"
c_fn static inline void sk_NAME_FUNCS_pop_free(struct stack_st_NAME_FUNCS * sk, sk_NAME_FUNCS_freefunc freefunc) {
  OPENSSL_sk_freefunc_thunk f_thunk;
  f_thunk = (OPENSSL_sk_freefunc_thunk)sk_NAME_FUNCS_freefunc_thunk;
  sk = (struct stack_st_NAME_FUNCS *)OPENSSL_sk_set_thunks((OPENSSL_STACK *)sk, f_thunk);
  OPENSSL_sk_pop_free((OPENSSL_STACK *)sk, (OPENSSL_sk_freefunc)freefunc);
}

c_fwd union lh_OBJ_NAME_dummy;

c_union lh_OBJ_NAME_dummy {
  void * d1;
  unsigned long d2;
  int d3;
};

c_struct lhash_st_OBJ_NAME {
  union lh_OBJ_NAME_dummy dummy;
};

c_fn static unsigned long lh_OBJ_NAME_hfn_thunk(const void * data, OPENSSL_LH_HASHFUNC hfn) {
  unsigned long (*hfn_conv)(const OBJ_NAME *) = (unsigned long (*)(const OBJ_NAME *))hfn;
  return hfn_conv((const OBJ_NAME *)data);
}

c_fn static int lh_OBJ_NAME_cfn_thunk(const void * da, const void * db, OPENSSL_LH_COMPFUNC cfn) {
  int (*cfn_conv)(const OBJ_NAME *, const OBJ_NAME *) = (int (*)(const OBJ_NAME *, const OBJ_NAME *))cfn;
  return cfn_conv((const OBJ_NAME *)da, (const OBJ_NAME *)db);
}

c_pp "__attribute__((unused))"
c_fn static inline void lh_OBJ_NAME_free(struct lhash_st_OBJ_NAME * lh) {
  OPENSSL_LH_free((OPENSSL_LHASH *)lh);
}

c_pp "__attribute__((unused))"
c_fn static inline OBJ_NAME * lh_OBJ_NAME_insert(struct lhash_st_OBJ_NAME * lh, OBJ_NAME * d) {
  return (OBJ_NAME *)OPENSSL_LH_insert((OPENSSL_LHASH *)lh, d);
}

c_pp "__attribute__((unused))"
c_fn static inline OBJ_NAME * lh_OBJ_NAME_delete(struct lhash_st_OBJ_NAME * lh, const OBJ_NAME * d) {
  return (OBJ_NAME *)OPENSSL_LH_delete((OPENSSL_LHASH *)lh, d);
}

c_pp "__attribute__((unused))"
c_fn static inline OBJ_NAME * lh_OBJ_NAME_retrieve(struct lhash_st_OBJ_NAME * lh, const OBJ_NAME * d) {
  return (OBJ_NAME *)OPENSSL_LH_retrieve((OPENSSL_LHASH *)lh, d);
}

c_pp "__attribute__((unused))"
c_fn static inline int lh_OBJ_NAME_error(struct lhash_st_OBJ_NAME * lh) {
  return OPENSSL_LH_error((OPENSSL_LHASH *)lh);
}

c_pp "__attribute__((unused))"
c_fn static inline unsigned long lh_OBJ_NAME_num_items(struct lhash_st_OBJ_NAME * lh) {
  return OPENSSL_LH_num_items((OPENSSL_LHASH *)lh);
}

c_pp "__attribute__((unused))"
c_fn static inline unsigned long lh_OBJ_NAME_get_down_load(struct lhash_st_OBJ_NAME * lh) {
  return OPENSSL_LH_get_down_load((OPENSSL_LHASH *)lh);
}

c_pp "__attribute__((unused))"
c_fn static inline void lh_OBJ_NAME_set_down_load(struct lhash_st_OBJ_NAME * lh, unsigned long dl) {
  OPENSSL_LH_set_down_load((OPENSSL_LHASH *)lh, dl);
}

c_pp "__attribute__((unused))"
c_fn static inline void lh_OBJ_NAME_doall_thunk(void * node, OPENSSL_LH_DOALL_FUNC doall) {
  void (*doall_conv)(OBJ_NAME *) = (void (*)(OBJ_NAME *))doall;
  doall_conv((OBJ_NAME *)node);
}

c_pp "__attribute__((unused))"
c_fn static inline void lh_OBJ_NAME_doall_arg_thunk(void * node, void * arg, OPENSSL_LH_DOALL_FUNCARG doall) {
  void (*doall_conv)(OBJ_NAME *, void *) = (void (*)(OBJ_NAME *, void *))doall;
  doall_conv((OBJ_NAME *)node, arg);
}

c_pp "__attribute__((unused))"
c_fn static inline void lh_OBJ_NAME_doall(struct lhash_st_OBJ_NAME * lh, void (*doall)(OBJ_NAME *)) {
  OPENSSL_LH_doall((OPENSSL_LHASH *)lh, (OPENSSL_LH_DOALL_FUNC)doall);
}

c_pp "__attribute__((unused))"
c_fn static inline struct lhash_st_OBJ_NAME * lh_OBJ_NAME_new(unsigned long (*hfn)(const OBJ_NAME *), int (*cfn)(const OBJ_NAME *, const OBJ_NAME *)) {
  return (struct lhash_st_OBJ_NAME *)OPENSSL_LH_set_thunks(OPENSSL_LH_new((OPENSSL_LH_HASHFUNC)hfn, (OPENSSL_LH_COMPFUNC)cfn), lh_OBJ_NAME_hfn_thunk, lh_OBJ_NAME_cfn_thunk, lh_OBJ_NAME_doall_thunk, lh_OBJ_NAME_doall_arg_thunk);
}

c_global static struct lhash_st_OBJ_NAME * names_lh = ((void *)0);

c_global static int names_type_num = 7;

c_global static CRYPTO_RWLOCK * obj_lock = ((void *)0);

c_global static struct stack_st_NAME_FUNCS * name_funcs_stack;

c_proto static unsigned long obj_name_hash(const OBJ_NAME * a);

c_proto static int obj_name_cmp(const OBJ_NAME * a, const OBJ_NAME * b);

c_global static CRYPTO_ONCE init = 0;

c_proto static int o_names_init(void);

c_global static int o_names_init_ossl_ret_ = 0;

c_fn static void o_names_init_ossl_(void) {
  o_names_init_ossl_ret_ = o_names_init();
}

c_fn static int o_names_init(void) {
  names_lh = ((void *)0);
  obj_lock = CRYPTO_THREAD_lock_new();
  if (obj_lock != ((void *)0))
    names_lh = lh_OBJ_NAME_new(obj_name_hash, obj_name_cmp);
  if (names_lh == ((void *)0)) {
    CRYPTO_THREAD_lock_free(obj_lock);
    obj_lock = ((void *)0);
  }
  return names_lh != ((void *)0) && obj_lock != ((void *)0);
}

c_fn int OBJ_NAME_init(void) {
  return (CRYPTO_THREAD_run_once(&init, o_names_init_ossl_) ? o_names_init_ossl_ret_ : 0);
}

c_fn int OBJ_NAME_new_index(unsigned long (*hash_func)(const char *), int (*cmp_func)(const char *, const char *), void (*free_func)(const char *, int, const char *)) {
  int ret = 0;
  int i;
  int push;
  NAME_FUNCS * name_funcs;
  if (!OBJ_NAME_init())
    return 0;
  if (!CRYPTO_THREAD_write_lock(obj_lock))
    return 0;
  if (name_funcs_stack == ((void *)0))
    name_funcs_stack = sk_NAME_FUNCS_new_null();
  if (name_funcs_stack == ((void *)0)) {
    goto out;
  }
  ret = names_type_num;
  names_type_num++;
  for (i = sk_NAME_FUNCS_num(name_funcs_stack); i < names_type_num; i++) {
    name_funcs = CRYPTO_zalloc((sizeof((*name_funcs))), "crypto/objects/o_names.c", 84);
    if (name_funcs == ((void *)0)) {
      ret = 0;
      goto out;
    }
    name_funcs->hash_func = ossl_lh_strcasehash;
    name_funcs->cmp_func = OPENSSL_strcasecmp;
    push = sk_NAME_FUNCS_push(name_funcs_stack, name_funcs);
    if (!push) {
      (ERR_new(), ERR_set_debug("crypto/objects/o_names.c", 94, __func__), ERR_set_error)((8), ((15 | (2 << 18L))), ((void *)0));
      CRYPTO_free(name_funcs, "crypto/objects/o_names.c", 95);
      ret = 0;
      goto out;
    }
  }
  name_funcs = sk_NAME_FUNCS_value(name_funcs_stack, ret);
  if (hash_func != ((void *)0))
    name_funcs->hash_func = hash_func;
  if (cmp_func != ((void *)0))
    name_funcs->cmp_func = cmp_func;
  if (free_func != ((void *)0))
    name_funcs->free_func = free_func;
  out:
  CRYPTO_THREAD_unlock(obj_lock);
  return ret;
}

c_fn static int obj_name_cmp(const OBJ_NAME * a, const OBJ_NAME * b) {
  int ret;
  ret = a->type - b->type;
  if (ret == 0) {
    if ((name_funcs_stack != ((void *)0)) && (sk_NAME_FUNCS_num(name_funcs_stack) > a->type)) {
      ret = sk_NAME_FUNCS_value(name_funcs_stack, a->type)->cmp_func(a->name, b->name);
    } else
      ret = OPENSSL_strcasecmp(a->name, b->name);
  }
  return ret;
}

c_fn static unsigned long obj_name_hash(const OBJ_NAME * a) {
  unsigned long ret;
  if ((name_funcs_stack != ((void *)0)) && (sk_NAME_FUNCS_num(name_funcs_stack) > a->type)) {
    ret = sk_NAME_FUNCS_value(name_funcs_stack, a->type)->hash_func(a->name);
  } else {
    ret = ossl_lh_strcasehash(a->name);
  }
  ret ^= a->type;
  return ret;
}

c_fn const char * OBJ_NAME_get(const char * name, int type) {
  OBJ_NAME on;
  OBJ_NAME * ret;
  int num = 0;
  int alias;
  const char * value = ((void *)0);
  if (name == ((void *)0))
    return ((void *)0);
  if (!OBJ_NAME_init())
    return ((void *)0);
  if (!CRYPTO_THREAD_read_lock(obj_lock))
    return ((void *)0);
  alias = type & 32768;
  type &= ~32768;
  on.name = name;
  on.type = type;
  for (; ; ) {
    ret = lh_OBJ_NAME_retrieve(names_lh, &on);
    if (ret == ((void *)0))
      break;
    if ((ret->alias) && !alias) {
      if (++num > 10)
        break;
      on.name = ret->data;
    } else {
      value = ret->data;
      break;
    }
  }
  CRYPTO_THREAD_unlock(obj_lock);
  return value;
}

c_fn int OBJ_NAME_add(const char * name, int type, const char * data) {
  OBJ_NAME * onp;
  OBJ_NAME * ret;
  int alias;
  int ok = 0;
  if (!OBJ_NAME_init())
    return 0;
  alias = type & 32768;
  type &= ~32768;
  onp = CRYPTO_malloc((sizeof((*onp))), "crypto/objects/o_names.c", 194);
  if (onp == ((void *)0))
    return 0;
  onp->name = name;
  onp->alias = alias;
  onp->type = type;
  onp->data = data;
  if (!CRYPTO_THREAD_write_lock(obj_lock)) {
    CRYPTO_free(onp, "crypto/objects/o_names.c", 204);
    return 0;
  }
  ret = lh_OBJ_NAME_insert(names_lh, onp);
  if (ret != ((void *)0)) {
    if ((name_funcs_stack != ((void *)0)) && (sk_NAME_FUNCS_num(name_funcs_stack) > ret->type)) {
      sk_NAME_FUNCS_value(name_funcs_stack, ret->type)->free_func(ret->name, ret->type, ret->data);
    }
    CRYPTO_free(ret, "crypto/objects/o_names.c", 222);
  } else {
    if (lh_OBJ_NAME_error(names_lh)) {
      CRYPTO_free(onp, "crypto/objects/o_names.c", 226);
      goto unlock;
    }
  }
  ok = 1;
  unlock:
  CRYPTO_THREAD_unlock(obj_lock);
  return ok;
}

c_fn int OBJ_NAME_remove(const char * name, int type) {
  OBJ_NAME on;
  OBJ_NAME * ret;
  int ok = 0;
  if (!OBJ_NAME_init())
    return 0;
  if (!CRYPTO_THREAD_write_lock(obj_lock))
    return 0;
  type &= ~32768;
  on.name = name;
  on.type = type;
  ret = lh_OBJ_NAME_delete(names_lh, &on);
  if (ret != ((void *)0)) {
    if ((name_funcs_stack != ((void *)0)) && (sk_NAME_FUNCS_num(name_funcs_stack) > ret->type)) {
      sk_NAME_FUNCS_value(name_funcs_stack, ret->type)->free_func(ret->name, ret->type, ret->data);
    }
    CRYPTO_free(ret, "crypto/objects/o_names.c", 266);
    ok = 1;
  }
  CRYPTO_THREAD_unlock(obj_lock);
  return ok;
}

c_typedef struct {
  int type;
  void (*fn)(const OBJ_NAME *, void *);
  void * arg;
} OBJ_DOALL;

c_fn static void do_all_fn(const OBJ_NAME * name, OBJ_DOALL * d) {
  if (name->type == d->type)
    d->fn(name, d->arg);
}

c_pp "__attribute__((unused))"
c_fn static inline void lh_OBJ_NAME_doall_OBJ_DOALL_thunk(void * node, void * arg, OPENSSL_LH_DOALL_FUNCARG fn) {
  void (*fn_conv)(const OBJ_NAME *, OBJ_DOALL *) = (void (*)(const OBJ_NAME *, OBJ_DOALL *))fn;
  fn_conv((const OBJ_NAME *)node, (OBJ_DOALL *)arg);
}

c_pp "__attribute__((unused))"
c_fn static inline void lh_OBJ_NAME_doall_OBJ_DOALL(struct lhash_st_OBJ_NAME * lh, void (*fn)(const OBJ_NAME *, OBJ_DOALL *), OBJ_DOALL * arg) {
  OPENSSL_LH_doall_arg_thunk((OPENSSL_LHASH *)lh, lh_OBJ_NAME_doall_OBJ_DOALL_thunk, (OPENSSL_LH_DOALL_FUNCARG)fn, (void *)arg);
}

c_fwd struct lhash_st_OBJ_NAME;

c_fn void OBJ_NAME_do_all(int type, void (*fn)(const OBJ_NAME *, void *), void * arg) {
  OBJ_DOALL d;
  d.type = type;
  d.fn = fn;
  d.arg = arg;
  lh_OBJ_NAME_doall_OBJ_DOALL(names_lh, do_all_fn, &d);
}

c_struct doall_sorted {
  int type;
  int n;
  const OBJ_NAME * * names;
};

c_fn static void do_all_sorted_fn(const OBJ_NAME * name, void * d_) {
  struct doall_sorted * d = d_;
  if (name->type != d->type)
    return;
  d->names[d->n++] = name;
}

c_fn static int do_all_sorted_cmp(const void * n1_, const void * n2_) {
  const OBJ_NAME *const * n1 = n1_;
  const OBJ_NAME *const * n2 = n2_;
  return strcmp((*n1)->name, (*n2)->name);
}

c_fn void OBJ_NAME_do_all_sorted(int type, void (*fn)(const OBJ_NAME *, void *), void * arg) {
  struct doall_sorted d;
  int n;
  d.type = type;
  d.names = CRYPTO_malloc_array(lh_OBJ_NAME_num_items(names_lh), (sizeof((*d.names))), "crypto/objects/o_names.c", 332);
  if (d.names != ((void *)0)) {
    d.n = 0;
    OBJ_NAME_do_all(type, do_all_sorted_fn, &d);
    qsort((void *)d.names, d.n, (sizeof((*d.names))), do_all_sorted_cmp);
    for (n = 0; n < d.n; ++n)
      fn(d.names[n], arg);
    CRYPTO_free((void *)d.names, "crypto/objects/o_names.c", 343);
  }
}

c_global static int free_type;

c_fn static void names_lh_free_doall(OBJ_NAME * onp) {
  if (onp == ((void *)0))
    return;
  if (free_type < 0 || free_type == onp->type)
    OBJ_NAME_remove(onp->name, onp->type);
}

c_fn static void name_funcs_free(NAME_FUNCS * ptr) {
  CRYPTO_free(ptr, "crypto/objects/o_names.c", 360);
}

c_fn void OBJ_NAME_cleanup(int type) {
  unsigned long down_load;
  if (names_lh == ((void *)0))
    return;
  free_type = type;
  down_load = lh_OBJ_NAME_get_down_load(names_lh);
  lh_OBJ_NAME_set_down_load(names_lh, 0);
  lh_OBJ_NAME_doall(names_lh, names_lh_free_doall);
  if (type < 0) {
    lh_OBJ_NAME_free(names_lh);
    sk_NAME_FUNCS_pop_free(name_funcs_stack, name_funcs_free);
    CRYPTO_THREAD_lock_free(obj_lock);
    names_lh = ((void *)0);
    name_funcs_stack = ((void *)0);
    obj_lock = ((void *)0);
  } else
    lh_OBJ_NAME_set_down_load(names_lh, down_load);
}

c_tu_end sourceTU

end OpenSSL.CryptoObjects.ONames
