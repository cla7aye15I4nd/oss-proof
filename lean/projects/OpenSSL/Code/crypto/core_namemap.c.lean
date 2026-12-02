import C99.DSL

set_option maxRecDepth 2000000
set_option maxHeartbeats 0

namespace OpenSSL.Crypto.CoreNamemap

open C99

c_tu_begin sourceTU "crypto/core_namemap.c"


c_typedef unsigned long size_t;

c_typedef unsigned int __uint32_t;

c_typedef unsigned long __uint64_t;

c_pp "extern void * memcpy(void *restrict, const void *restrict, size_t) __attribute__((nothrow, nonnull(1, 2)));"
c_proto extern void * memcpy(void * __dest, const void * __src, size_t __n);

c_pp "extern void * memset(void *, int, size_t) __attribute__((nothrow, nonnull(1)));"
c_proto extern void * memset(void * __s, int __c, size_t __n);

c_pp "extern void * memchr(const void *, int, size_t) __attribute__((nothrow, pure, nonnull(1)));"
c_proto extern void * memchr(const void * __s, int __c, size_t __n);

c_pp "extern char * strchr(const char *, int) __attribute__((nothrow, pure, nonnull(1)));"
c_proto extern char * strchr(const char * __s, int __c);

c_pp "extern unsigned long strlen(const char *) __attribute__((nothrow, pure, nonnull(1)));"
c_proto extern unsigned long strlen(const char * __s);

c_typedef __uint32_t uint32_t;

c_typedef __uint64_t uint64_t;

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

c_fwd struct stack_st_OPENSSL_STRING;

c_typedef void (*sk_OPENSSL_STRING_freefunc)(char *);

c_typedef char * (*sk_OPENSSL_STRING_copyfunc)(const char *);

c_fn static inline void sk_OPENSSL_STRING_freefunc_thunk(OPENSSL_sk_freefunc freefunc_arg, void * ptr) {
  sk_OPENSSL_STRING_freefunc freefunc = (sk_OPENSSL_STRING_freefunc)freefunc_arg;
  freefunc((char *)ptr);
}

c_fn static inline void * sk_OPENSSL_STRING_copyfunc_thunk(OPENSSL_sk_copyfunc copyfunc_arg, const void * ptr) {
  sk_OPENSSL_STRING_copyfunc copyfunc = (sk_OPENSSL_STRING_copyfunc)copyfunc_arg;
  return (void *)copyfunc((const char *)ptr);
}

c_fn static inline int sk_OPENSSL_STRING_cmpfunc_thunk(int (*cmp)(const void *, const void *), const void * a, const void * b) {
  int (*realcmp)(const char *const *, const char *const *) = (int (*)(const char *const *, const char *const *))(cmp);
  const char *const * at = (const char *const *)a;
  const char *const * bt = (const char *const *)b;
  return realcmp(at, bt);
}

c_pp "__attribute__((unused))"
c_fn static inline char * ossl_check_OPENSSL_STRING_type(char * ptr) {
  return ptr;
}

c_pp "__attribute__((unused))"
c_fn static inline const OPENSSL_STACK * ossl_check_const_OPENSSL_STRING_sk_type(const struct stack_st_OPENSSL_STRING * sk) {
  return (const OPENSSL_STACK *)sk;
}

c_pp "__attribute__((unused))"
c_fn static inline OPENSSL_STACK * ossl_check_OPENSSL_STRING_sk_type(struct stack_st_OPENSSL_STRING * sk) {
  return (OPENSSL_STACK *)sk;
}

c_pp "__attribute__((unused))"
c_fn static inline OPENSSL_sk_freefunc ossl_check_OPENSSL_STRING_freefunc_type(sk_OPENSSL_STRING_freefunc fr) {
  return (OPENSSL_sk_freefunc)fr;
}

c_fwd struct ossl_provider_st;

c_typedef struct ossl_provider_st OSSL_PROVIDER;

c_fwd struct asn1_object_st;

c_typedef struct asn1_object_st ASN1_OBJECT;

c_fwd struct evp_cipher_st;

c_typedef struct evp_cipher_st EVP_CIPHER;

c_fwd struct evp_md_st;

c_typedef struct evp_md_st EVP_MD;

c_fwd struct evp_pkey_asn1_method_st;

c_typedef struct evp_pkey_asn1_method_st EVP_PKEY_ASN1_METHOD;

c_fwd struct ossl_init_settings_st;

c_typedef struct ossl_init_settings_st OPENSSL_INIT_SETTINGS;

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

c_typedef void CRYPTO_RWLOCK;

c_proto CRYPTO_RWLOCK * CRYPTO_THREAD_lock_new(void);

c_proto int CRYPTO_THREAD_read_lock(CRYPTO_RWLOCK * lock);

c_proto int CRYPTO_THREAD_write_lock(CRYPTO_RWLOCK * lock);

c_proto int CRYPTO_THREAD_unlock(CRYPTO_RWLOCK * lock);

c_proto void CRYPTO_THREAD_lock_free(CRYPTO_RWLOCK * lock);

c_pp "void * CRYPTO_malloc(size_t, const char *, int) __attribute__((malloc));"
c_proto void * CRYPTO_malloc(size_t num, const char * file, int line);

c_pp "void * CRYPTO_zalloc(size_t, const char *, int) __attribute__((malloc));"
c_proto void * CRYPTO_zalloc(size_t num, const char * file, int line);

c_proto char * CRYPTO_strdup(const char * str, const char * file, int line);

c_proto void CRYPTO_free(void * ptr, const char * file, int line);

c_proto int OPENSSL_init_crypto(uint64_t opts, const OPENSSL_INIT_SETTINGS * settings);

c_proto void ERR_new(void);

c_proto void ERR_set_debug(const char * file, int line, const char * func);

c_proto void ERR_set_error(int lib, int reason, const char * fmt, ...);

c_proto void * ossl_lib_ctx_get_data(OSSL_LIB_CTX * arg0, int arg1);

c_fwd struct ossl_namemap_st;

c_typedef struct ossl_namemap_st OSSL_NAMEMAP;

c_proto OSSL_NAMEMAP * ossl_namemap_stored(OSSL_LIB_CTX * libctx);

c_proto OSSL_NAMEMAP * ossl_namemap_new(OSSL_LIB_CTX * libctx);

c_proto void ossl_namemap_free(OSSL_NAMEMAP * namemap);

c_proto int ossl_namemap_empty(OSSL_NAMEMAP * namemap);

c_proto int ossl_namemap_add_name(OSSL_NAMEMAP * namemap, int number, const char * name);

c_proto int ossl_namemap_name2num(const OSSL_NAMEMAP * namemap, const char * name);

c_enum memory_order {
  memory_order_relaxed = 0,
  memory_order_consume = 1,
  memory_order_acquire = 2,
  memory_order_release = 3,
  memory_order_acq_rel = 4,
  memory_order_seq_cst = 5
};

c_pp "__attribute__((unused))"
c_fn static inline uint64_t ossl_hash_mix64(uint64_t x) {
  x ^= x >> 30;
  x *= 13787848793156543929ULL;
  x ^= x >> 27;
  x *= 10723151780598845931ULL;
  x ^= x >> 31;
  return x;
}

c_fwd struct ossl_qnode_st;

c_typedef struct ossl_qnode_st OSSL_QNODE;

c_struct ossl_qnode_st {
  OSSL_QNODE * next;
  OSSL_QNODE * * prev;
};

c_struct ossl_queue_st {
  OSSL_QNODE * head;
};

c_typedef struct ossl_queue_st OSSL_QUEUE;

c_fn static inline void ossl_qnode_init(OSSL_QNODE * n) {
  n->next = ((void *)0);
  n->prev = ((void *)0);
}

c_fn static inline void ossl_queue_init(OSSL_QUEUE * a) {
  a->head = ((void *)0);
}

c_pp "__attribute__((unused))"
c_fn static inline int ossl_qnode_hashed(const OSSL_QNODE * n) {
  return n->prev != ((void *)0);
}

c_pp "__attribute__((unused))"
c_fn static inline OSSL_QNODE * ossl_qnode_prev(const OSSL_QUEUE * q, const OSSL_QNODE * n) {
  ((void)(0));
  if ((const void *)n->prev == (const void *)&q->head)
    return ((void *)0);
  return ((OSSL_QNODE *)((char *)(n->prev) - __builtin_offsetof(OSSL_QNODE, next)));
}

c_fn static inline void ossl_queue_add_head(OSSL_QUEUE * q, OSSL_QNODE * n) {
  OSSL_QNODE * head = q->head;
  ((void)(0));
  n->next = head;
  if (head != ((void *)0))
    head->prev = &n->next;
  q->head = n;
  n->prev = &q->head;
}

c_fn static inline void ossl_qnode_add_before(OSSL_QNODE * c, OSSL_QNODE * n) {
  ((void)(0));
  c->prev = n->prev;
  c->next = n;
  n->prev = &c->next;
  *(c->prev) = c;
}

c_fn static inline void ossl_qnode_add_behind(OSSL_QNODE * c, OSSL_QNODE * p) {
  ((void)(0));
  c->next = p->next;
  p->next = c;
  c->prev = &p->next;
  if (c->next != ((void *)0))
    c->next->prev = &c->next;
}

c_fn static inline void ossl_qnode_unlink(OSSL_QNODE * n) {
  OSSL_QNODE * next = n->next;
  OSSL_QNODE * * prev = n->prev;
  *prev = next;
  if (next != ((void *)0))
    next->prev = prev;
}

c_fn static inline void ossl_qnode_del(OSSL_QNODE * n) {
  ((void)(0));
  ossl_qnode_unlink(n);
  ossl_qnode_init(n);
}

c_fn static inline void ossl_qnode_del_init(OSSL_QNODE * n) {
  if (ossl_qnode_hashed(n))
    ossl_qnode_del(n);
}

c_proto void ossl_rcu_assign_uptr(void * * p, void * * v);

c_pp "__attribute__((unused))"
c_fn static inline void ossl_htable_init_buckets(OSSL_QUEUE * buckets, size_t n) {
  size_t i;
  for (i = 0; i < n; i++)
    ossl_queue_init(&buckets[i]);
}

c_pp "__attribute__((unused))"
c_fn static inline void ossl_queue_add_head_rcu(OSSL_QUEUE * q, OSSL_QNODE * n) {
  OSSL_QNODE * head = q->head;
  ((void)(0));
  n->next = head;
  n->prev = &q->head;
  if (head != ((void *)0))
    head->prev = &n->next;
  ossl_rcu_assign_uptr((void * *)&q->head, (void * *)&n);
}

c_pp "__attribute__((unused))"
c_fn static inline OSSL_QNODE * ossl_queue_head_rcu(const OSSL_QUEUE * q) {
  return __atomic_load_n((&((OSSL_QUEUE *)q)->head), 2);
}

c_pp "__attribute__((unused))"
c_fn static inline OSSL_QNODE * ossl_qnode_next_rcu(const OSSL_QNODE * n) {
  return __atomic_load_n((&((OSSL_QNODE *)n)->next), 2);
}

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

c_typedef_fn void * OSSL_FUNC_cipher_newctx_fn(void *);

c_typedef_fn int OSSL_FUNC_cipher_encrypt_init_fn(void *, const unsigned char *, size_t, const unsigned char *, size_t, const OSSL_PARAM *);

c_typedef_fn int OSSL_FUNC_cipher_decrypt_init_fn(void *, const unsigned char *, size_t, const unsigned char *, size_t, const OSSL_PARAM *);

c_typedef_fn int OSSL_FUNC_cipher_update_fn(void *, unsigned char *, size_t *, size_t, const unsigned char *, size_t);

c_typedef_fn int OSSL_FUNC_cipher_final_fn(void *, unsigned char *, size_t *, size_t);

c_typedef_fn int OSSL_FUNC_cipher_cipher_fn(void *, unsigned char *, size_t *, size_t, const unsigned char *, size_t);

c_typedef_fn int OSSL_FUNC_cipher_pipeline_encrypt_init_fn(void *, const unsigned char *, size_t, size_t, const unsigned char * *, size_t, const OSSL_PARAM *);

c_typedef_fn int OSSL_FUNC_cipher_pipeline_decrypt_init_fn(void *, const unsigned char *, size_t, size_t, const unsigned char * *, size_t, const OSSL_PARAM *);

c_typedef_fn int OSSL_FUNC_cipher_pipeline_update_fn(void *, size_t, unsigned char * *, size_t *, const size_t *, const unsigned char * *, const size_t *);

c_typedef_fn int OSSL_FUNC_cipher_pipeline_final_fn(void *, size_t, unsigned char * *, size_t *, const size_t *);

c_typedef_fn void OSSL_FUNC_cipher_freectx_fn(void *);

c_typedef_fn void * OSSL_FUNC_cipher_dupctx_fn(void *);

c_typedef_fn int OSSL_FUNC_cipher_get_params_fn(OSSL_PARAM *);

c_typedef_fn int OSSL_FUNC_cipher_get_ctx_params_fn(void *, OSSL_PARAM *);

c_typedef_fn int OSSL_FUNC_cipher_set_ctx_params_fn(void *, const OSSL_PARAM *);

c_typedef_fn const OSSL_PARAM * OSSL_FUNC_cipher_gettable_params_fn(void *);

c_typedef_fn const OSSL_PARAM * OSSL_FUNC_cipher_settable_ctx_params_fn(void *, void *);

c_typedef_fn const OSSL_PARAM * OSSL_FUNC_cipher_gettable_ctx_params_fn(void *, void *);

c_typedef_fn int OSSL_FUNC_cipher_encrypt_skey_init_fn(void *, void *, const unsigned char *, size_t, const OSSL_PARAM *);

c_typedef_fn int OSSL_FUNC_cipher_decrypt_skey_init_fn(void *, void *, const unsigned char *, size_t, const OSSL_PARAM *);

c_struct obj_name_st {
  int type;
  int alias;
  const char * name;
  const char * data;
};

c_typedef struct obj_name_st OBJ_NAME;

c_proto const char * OBJ_NAME_get(const char * name, int type);

c_proto void OBJ_NAME_do_all(int type, void (*fn)(const OBJ_NAME *, void *), void * arg);

c_proto ASN1_OBJECT * OBJ_nid2obj(int n);

c_proto const char * OBJ_nid2ln(int n);

c_proto const char * OBJ_nid2sn(int n);

c_proto int OBJ_obj2txt(char * buf, int buf_len, const ASN1_OBJECT * a, int no_name);

c_proto int EVP_MD_get_type(const EVP_MD * md);

c_proto int EVP_CIPHER_get_type(const EVP_CIPHER * cipher);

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

c_struct evp_cipher_st {
  int nid;
  int block_size;
  int key_len;
  int iv_len;
  unsigned long flags;
  int origin;
  int name_id;
  char * type_name;
  const char * description;
  OSSL_PROVIDER * prov;
  CRYPTO_REF_COUNT refcnt;
  OSSL_FUNC_cipher_newctx_fn * newctx;
  OSSL_FUNC_cipher_encrypt_init_fn * einit;
  OSSL_FUNC_cipher_decrypt_init_fn * dinit;
  OSSL_FUNC_cipher_update_fn * cupdate;
  OSSL_FUNC_cipher_final_fn * cfinal;
  OSSL_FUNC_cipher_cipher_fn * ccipher;
  OSSL_FUNC_cipher_pipeline_encrypt_init_fn * p_einit;
  OSSL_FUNC_cipher_pipeline_decrypt_init_fn * p_dinit;
  OSSL_FUNC_cipher_pipeline_update_fn * p_cupdate;
  OSSL_FUNC_cipher_pipeline_final_fn * p_cfinal;
  OSSL_FUNC_cipher_freectx_fn * freectx;
  OSSL_FUNC_cipher_dupctx_fn * dupctx;
  OSSL_FUNC_cipher_get_params_fn * get_params;
  OSSL_FUNC_cipher_get_ctx_params_fn * get_ctx_params;
  OSSL_FUNC_cipher_set_ctx_params_fn * set_ctx_params;
  OSSL_FUNC_cipher_gettable_params_fn * gettable_params;
  OSSL_FUNC_cipher_gettable_ctx_params_fn * gettable_ctx_params;
  OSSL_FUNC_cipher_settable_ctx_params_fn * settable_ctx_params;
  OSSL_FUNC_cipher_encrypt_skey_init_fn * einit_skey;
  OSSL_FUNC_cipher_decrypt_skey_init_fn * dinit_skey;
};

c_proto int evp_pkey_asn1_get_count(void);

c_proto const EVP_PKEY_ASN1_METHOD * evp_pkey_asn1_get0(int idx);

c_proto int evp_pkey_asn1_get0_info(int * ppkey_id, int * ppkey_base_id, int * ppkey_flags, const char * * pinfo, const char * * ppem_str, const EVP_PKEY_ASN1_METHOD * ameth);

c_struct namemap_entry_st {
  OSSL_QNODE ossl_queue_namenum;
  uint64_t hash;
  size_t keylen;
  int number;
  char name[1];
};

c_typedef struct namemap_entry_st NAMEMAP_ENTRY;

c_pp "__attribute__((unused))"
c_fn static inline NAMEMAP_ENTRY * ossl_queue_namenum_entry(OSSL_QNODE * n) {
  return ((n) == ((void *)0) ? ((void *)0) : ((NAMEMAP_ENTRY *)((char *)(n) - __builtin_offsetof(NAMEMAP_ENTRY, ossl_queue_namenum))));
}

c_pp "__attribute__((unused))"
c_fn static inline void ossl_queue_namenum_init_elem(NAMEMAP_ENTRY * e) {
  ossl_qnode_init(&e->ossl_queue_namenum);
}

c_pp "__attribute__((unused))"
c_fn static inline int ossl_queue_namenum_hashed(const NAMEMAP_ENTRY * e) {
  return ossl_qnode_hashed(&e->ossl_queue_namenum);
}

c_pp "__attribute__((unused))"
c_fn static inline NAMEMAP_ENTRY * ossl_queue_namenum_head(const OSSL_QUEUE * l) {
  return ossl_queue_namenum_entry(l->head);
}

c_pp "__attribute__((unused))"
c_fn static inline NAMEMAP_ENTRY * ossl_queue_namenum_next(const NAMEMAP_ENTRY * e) {
  return ossl_queue_namenum_entry(e->ossl_queue_namenum.next);
}

c_pp "__attribute__((unused))"
c_fn static inline NAMEMAP_ENTRY * ossl_queue_namenum_prev(const OSSL_QUEUE * a, const NAMEMAP_ENTRY * e) {
  OSSL_QNODE * n = ossl_qnode_prev(a, &e->ossl_queue_namenum);
  return ossl_queue_namenum_entry(n);
}

c_pp "__attribute__((unused))"
c_fn static inline void ossl_queue_namenum_add(OSSL_QUEUE * l, NAMEMAP_ENTRY * e) {
  ossl_queue_add_head(l, &e->ossl_queue_namenum);
}

c_pp "__attribute__((unused))"
c_fn static inline void ossl_queue_namenum_add_before(NAMEMAP_ENTRY * e, NAMEMAP_ENTRY * next) {
  ossl_qnode_add_before(&e->ossl_queue_namenum, &next->ossl_queue_namenum);
}

c_pp "__attribute__((unused))"
c_fn static inline void ossl_queue_namenum_add_behind(NAMEMAP_ENTRY * e, NAMEMAP_ENTRY * prev) {
  ossl_qnode_add_behind(&e->ossl_queue_namenum, &prev->ossl_queue_namenum);
}

c_pp "__attribute__((unused))"
c_fn static inline void ossl_queue_namenum_del(NAMEMAP_ENTRY * e) {
  ossl_qnode_del(&e->ossl_queue_namenum);
}

c_pp "__attribute__((unused))"
c_fn static inline void ossl_queue_namenum_del_init(NAMEMAP_ENTRY * e) {
  ossl_qnode_del_init(&e->ossl_queue_namenum);
}

c_pp "__attribute__((unused))"
c_fn static inline void ossl_queue_namenum_add_tail(OSSL_QUEUE * l, NAMEMAP_ENTRY * * tail, NAMEMAP_ENTRY * e) {
  ((void)(0));
  if (*tail == ((void *)0))
    ossl_queue_namenum_add(l, e);
  else
    ossl_queue_namenum_add_behind(e, *tail);
  *tail = e;
}

c_pp "__attribute__((unused))"
c_fn static inline void ossl_queue_namenum_del_keep_tail(const OSSL_QUEUE * l, NAMEMAP_ENTRY * * tail, NAMEMAP_ENTRY * e) {
  if (e == *tail)
    *tail = ossl_queue_namenum_prev(l, e);
  ossl_queue_namenum_del(e);
}

c_fwd struct ossl_queue_dummy_st_namenum;

c_typedef char ossl_htable_namenum_bits_check[1];

c_struct ossl_htable_namenum_st {
  OSSL_QUEUE buckets[1024];
  size_t num;
};

c_typedef struct ossl_htable_namenum_st OSSL_HTABLE_namenum;

c_pp "__attribute__((unused))"
c_fn static inline void ossl_htable_namenum_init(OSSL_HTABLE_namenum * ht) {
  ossl_htable_init_buckets(ht->buckets, ((sizeof(((ht)->buckets))) / (sizeof((((ht)->buckets)[0])))));
  ht->num = 0;
}

c_typedef char ossl_htable_namenum_fixed_size;

c_pp "__attribute__((unused))"
c_fn static inline size_t ossl_htable_namenum_num_buckets(const OSSL_HTABLE_namenum * ht) {
  return ((sizeof(((ht)->buckets))) / (sizeof((((ht)->buckets)[0]))));
}

c_pp "__attribute__((unused))"
c_fn static inline OSSL_QUEUE * ossl_htable_namenum_bucket(const OSSL_HTABLE_namenum * ht, uint64_t hash) {
  return (OSSL_QUEUE *)(&(ht)->buckets[(hash) & ((uint64_t)((sizeof(((ht)->buckets))) / (sizeof((((ht)->buckets)[0])))) - 1)]);
}

c_pp "__attribute__((unused))"
c_fn static inline int ossl_htable_namenum_hash_eq(const NAMEMAP_ENTRY * el, uint64_t hash) {
  (void)el;
  (void)hash;
  return 1;
}

c_pp "__attribute__((unused))"
c_fn static inline void ossl_htable_namenum_cleanup(OSSL_HTABLE_namenum * ht) {
  (void)ht;
}

c_pp "__attribute__((unused))"
c_fn static inline void ossl_htable_namenum_add(OSSL_HTABLE_namenum * ht, NAMEMAP_ENTRY * el, uint64_t hash) {
  ossl_queue_namenum_add((&(ht)->buckets[(hash) & ((uint64_t)((sizeof(((ht)->buckets))) / (sizeof((((ht)->buckets)[0])))) - 1)]), el);
  ht->num++;
}

c_pp "__attribute__((unused))"
c_fn static inline void ossl_htable_namenum_del(OSSL_HTABLE_namenum * ht, NAMEMAP_ENTRY * el) {
  ossl_queue_namenum_del(el);
  ht->num.-;
}

c_pp "__attribute__((unused))"
c_fn static inline void ossl_htable_namenum_ruc(OSSL_HTABLE_namenum * ht, NAMEMAP_ENTRY * el, uint64_t hash) {
  ossl_queue_namenum_del(el);
  ossl_queue_namenum_add((&(ht)->buckets[(hash) & ((uint64_t)((sizeof(((ht)->buckets))) / (sizeof((((ht)->buckets)[0])))) - 1)]), el);
}

c_pp "__attribute__((unused))"
c_fn static inline NAMEMAP_ENTRY * ossl_htable_namenum_head(const OSSL_HTABLE_namenum * ht, uint64_t hash) {
  return ossl_queue_namenum_head(ossl_htable_namenum_bucket(ht, hash));
}

c_pp "__attribute__((unused))"
c_fn static inline void ossl_htable_namenum_doall_arg(OSSL_HTABLE_namenum * ht, void (*fn)(NAMEMAP_ENTRY *, void *), void * arg) {
  NAMEMAP_ENTRY * p;
  NAMEMAP_ENTRY * pn;
  size_t i;
  size_t n = ossl_htable_namenum_num_buckets(ht);
  for (i = 0; i < n; i++)
    for ((p) = ossl_queue_namenum_head(ossl_htable_namenum_bucket(ht, i)); (p) != ((void *)0) && (((pn) = ossl_queue_namenum_next(p)), 1); (p) = (pn))
      fn(p, arg);
}

c_fwd struct ossl_htable_dummy_st_namenum;

c_typedef ossl_htable_namenum_fixed_size ossl_htable_namenum_rcu_check;

c_pp "__attribute__((unused))"
c_fn static inline void ossl_htable_namenum_add_rcu(OSSL_HTABLE_namenum * ht, NAMEMAP_ENTRY * el, uint64_t hash) {
  ossl_queue_add_head_rcu(ossl_htable_namenum_bucket(ht, hash), &el->ossl_queue_namenum);
  ht->num++;
}

c_pp "__attribute__((unused))"
c_fn static inline NAMEMAP_ENTRY * ossl_htable_namenum_head_rcu(const OSSL_HTABLE_namenum * ht, uint64_t hash) {
  return ossl_queue_namenum_entry(ossl_queue_head_rcu(ossl_htable_namenum_bucket(ht, hash)));
}

c_pp "__attribute__((unused))"
c_fn static inline NAMEMAP_ENTRY * ossl_htable_namenum_next_rcu(const NAMEMAP_ENTRY * el) {
  return ossl_queue_namenum_entry(ossl_qnode_next_rcu(&el->ossl_queue_namenum));
}

c_fwd struct ossl_htable_rcu_dummy_st_namenum;

c_fn static inline uint64_t namemap_fold64(const char * p) {
  uint64_t w;
  memcpy(&w, p, (sizeof((w))));
  return w & (223U * 72340172838076673ULL);
}

c_fn static inline uint32_t namemap_fold32(const char * p) {
  uint32_t w;
  memcpy(&w, p, (sizeof((w))));
  return w & (223U * 16843009U);
}

c_fn static inline uint64_t namemap_fold_short(const char * p, size_t len) {
  if (len >= 4)
    return namemap_fold32(p) | (uint64_t)namemap_fold32(p + len - 4) << 32;
  if (len == 0)
    return 0;
  return ((unsigned char)p[0] & 223U) | ((unsigned char)p[len >> 1] & 223U) << 8 | ((unsigned char)p[len - 1] & 223U) << 16;
}

c_fn static inline uint64_t namemap_hash_word(uint64_t h, uint64_t w) {
  h = (h ^ w) * 11400714819323198485ULL;
  return h ^ (h >> 32);
}

c_fn static inline uint64_t namemap_hash(const char * name, size_t keylen) {
  uint64_t h = keylen * 11400714819323198485ULL;
  size_t i;
  if (keylen >= (sizeof(uint64_t))) {
    for (i = 0; i + (sizeof(uint64_t)) < keylen; i += (sizeof(uint64_t)))
      h = namemap_hash_word(h, namemap_fold64(name + i));
    h = namemap_hash_word(h, namemap_fold64(name + keylen - (sizeof(uint64_t))));
  } else {
    h = namemap_hash_word(h, namemap_fold_short(name, keylen));
  }
  return ossl_hash_mix64(h);
}

c_fn static inline int namemap_key_eq(const NAMEMAP_ENTRY * e, uint64_t hash, const char * name, size_t keylen) {
  size_t i;
  if (e->hash != hash || e->keylen != keylen)
    return 0;
  if (keylen < (sizeof(uint64_t)))
    return namemap_fold_short(e->name, keylen) == namemap_fold_short(name, keylen);
  for (i = 0; i + (sizeof(uint64_t)) < keylen; i += (sizeof(uint64_t)))
    if (namemap_fold64(e->name + i) != namemap_fold64(name + i))
      return 0;
  return namemap_fold64(e->name + keylen - (sizeof(uint64_t))) == namemap_fold64(name + keylen - (sizeof(uint64_t)));
}

c_typedef struct stack_st_OPENSSL_STRING NAMES;

c_fwd struct stack_st_NAMES;

c_typedef int (*sk_NAMES_compfunc)(const NAMES *const *, const NAMES *const *);

c_typedef void (*sk_NAMES_freefunc)(NAMES *);

c_typedef NAMES * (*sk_NAMES_copyfunc)(const NAMES *);

c_fn static inline void sk_NAMES_freefunc_thunk(OPENSSL_sk_freefunc freefunc_arg, void * ptr) {
  sk_NAMES_freefunc freefunc = (sk_NAMES_freefunc)freefunc_arg;
  freefunc((NAMES *)ptr);
}

c_fn static inline void * sk_NAMES_copyfunc_thunk(OPENSSL_sk_copyfunc copyfunc_arg, const void * ptr) {
  sk_NAMES_copyfunc copyfunc = (sk_NAMES_copyfunc)copyfunc_arg;
  return (void *)copyfunc((const NAMES *)ptr);
}

c_fn static inline int sk_NAMES_cmpfunc_thunk(int (*cmp)(const void *, const void *), const void * a, const void * b) {
  int (*realcmp)(const NAMES *const *, const NAMES *const *) = (int (*)(const NAMES *const *, const NAMES *const *))(cmp);
  const NAMES *const * at = (const NAMES *const *)a;
  const NAMES *const * bt = (const NAMES *const *)b;
  return realcmp(at, bt);
}

c_pp "__attribute__((unused))"
c_fn static inline int sk_NAMES_num(const struct stack_st_NAMES * sk) {
  return OPENSSL_sk_num((const OPENSSL_STACK *)sk);
}

c_pp "__attribute__((unused))"
c_fn static inline NAMES * sk_NAMES_value(const struct stack_st_NAMES * sk, int idx) {
  return (NAMES *)OPENSSL_sk_value((const OPENSSL_STACK *)sk, idx);
}

c_pp "__attribute__((unused))"
c_fn static inline struct stack_st_NAMES * sk_NAMES_new(sk_NAMES_compfunc compare) {
  OPENSSL_STACK * ret = OPENSSL_sk_new((OPENSSL_sk_compfunc)compare);
  OPENSSL_sk_freefunc_thunk f_thunk;
  f_thunk = (OPENSSL_sk_freefunc_thunk)sk_NAMES_freefunc_thunk;
  OPENSSL_sk_set_cmp_thunks(ret, sk_NAMES_cmpfunc_thunk);
  OPENSSL_sk_set_copy_thunks(ret, sk_NAMES_copyfunc_thunk);
  return (struct stack_st_NAMES *)OPENSSL_sk_set_thunks(ret, f_thunk);
}

c_pp "__attribute__((unused))"
c_fn static inline struct stack_st_NAMES * sk_NAMES_new_null(void) {
  OPENSSL_STACK * ret = OPENSSL_sk_new_null();
  OPENSSL_sk_freefunc_thunk f_thunk;
  f_thunk = (OPENSSL_sk_freefunc_thunk)sk_NAMES_freefunc_thunk;
  OPENSSL_sk_set_cmp_thunks(ret, sk_NAMES_cmpfunc_thunk);
  OPENSSL_sk_set_copy_thunks(ret, sk_NAMES_copyfunc_thunk);
  return (struct stack_st_NAMES *)OPENSSL_sk_set_thunks(ret, f_thunk);
}

c_pp "__attribute__((unused))"
c_fn static inline struct stack_st_NAMES * sk_NAMES_new_reserve(sk_NAMES_compfunc compare, int n) {
  OPENSSL_STACK * ret = OPENSSL_sk_new_reserve((OPENSSL_sk_compfunc)compare, n);
  OPENSSL_sk_freefunc_thunk f_thunk;
  f_thunk = (OPENSSL_sk_freefunc_thunk)sk_NAMES_freefunc_thunk;
  OPENSSL_sk_set_cmp_thunks(ret, sk_NAMES_cmpfunc_thunk);
  OPENSSL_sk_set_copy_thunks(ret, sk_NAMES_copyfunc_thunk);
  return (struct stack_st_NAMES *)OPENSSL_sk_set_thunks(ret, f_thunk);
}

c_pp "__attribute__((unused))"
c_fn static inline int sk_NAMES_reserve(struct stack_st_NAMES * sk, int n) {
  return OPENSSL_sk_reserve((OPENSSL_STACK *)sk, n);
}

c_pp "__attribute__((unused))"
c_fn static inline void sk_NAMES_free(struct stack_st_NAMES * sk) {
  OPENSSL_sk_free((OPENSSL_STACK *)sk);
}

c_pp "__attribute__((unused))"
c_fn static inline void sk_NAMES_zero(struct stack_st_NAMES * sk) {
  OPENSSL_sk_zero((OPENSSL_STACK *)sk);
}

c_pp "__attribute__((unused))"
c_fn static inline NAMES * sk_NAMES_delete(struct stack_st_NAMES * sk, int i) {
  return (NAMES *)OPENSSL_sk_delete((OPENSSL_STACK *)sk, i);
}

c_pp "__attribute__((unused))"
c_fn static inline NAMES * sk_NAMES_delete_ptr(struct stack_st_NAMES * sk, NAMES * ptr) {
  return (NAMES *)OPENSSL_sk_delete_ptr((OPENSSL_STACK *)sk, (const void *)ptr);
}

c_pp "__attribute__((unused))"
c_fn static inline int sk_NAMES_push(struct stack_st_NAMES * sk, NAMES * ptr) {
  return OPENSSL_sk_push((OPENSSL_STACK *)sk, (const void *)ptr);
}

c_pp "__attribute__((unused))"
c_fn static inline int sk_NAMES_unshift(struct stack_st_NAMES * sk, NAMES * ptr) {
  return OPENSSL_sk_unshift((OPENSSL_STACK *)sk, (const void *)ptr);
}

c_pp "__attribute__((unused))"
c_fn static inline NAMES * sk_NAMES_pop(struct stack_st_NAMES * sk) {
  return (NAMES *)OPENSSL_sk_pop((OPENSSL_STACK *)sk);
}

c_pp "__attribute__((unused))"
c_fn static inline NAMES * sk_NAMES_shift(struct stack_st_NAMES * sk) {
  return (NAMES *)OPENSSL_sk_shift((OPENSSL_STACK *)sk);
}

c_pp "__attribute__((unused))"
c_fn static inline void sk_NAMES_pop_free(struct stack_st_NAMES * sk, sk_NAMES_freefunc freefunc) {
  OPENSSL_sk_freefunc_thunk f_thunk;
  f_thunk = (OPENSSL_sk_freefunc_thunk)sk_NAMES_freefunc_thunk;
  sk = (struct stack_st_NAMES *)OPENSSL_sk_set_thunks((OPENSSL_STACK *)sk, f_thunk);
  OPENSSL_sk_pop_free((OPENSSL_STACK *)sk, (OPENSSL_sk_freefunc)freefunc);
}

c_pp "__attribute__((unused))"
c_fn static inline int sk_NAMES_insert(struct stack_st_NAMES * sk, NAMES * ptr, int idx) {
  return OPENSSL_sk_insert((OPENSSL_STACK *)sk, (const void *)ptr, idx);
}

c_pp "__attribute__((unused))"
c_fn static inline NAMES * sk_NAMES_set(struct stack_st_NAMES * sk, int idx, NAMES * ptr) {
  return (NAMES *)OPENSSL_sk_set((OPENSSL_STACK *)sk, idx, (const void *)ptr);
}

c_pp "__attribute__((unused))"
c_fn static inline int sk_NAMES_find(const struct stack_st_NAMES * sk, NAMES * ptr) {
  return OPENSSL_sk_find((const OPENSSL_STACK *)sk, (const void *)ptr);
}

c_pp "__attribute__((unused))"
c_fn static inline int sk_NAMES_find_ex(const struct stack_st_NAMES * sk, NAMES * ptr) {
  return OPENSSL_sk_find_ex((const OPENSSL_STACK *)sk, (const void *)ptr);
}

c_pp "__attribute__((unused))"
c_fn static inline int sk_NAMES_find_all(const struct stack_st_NAMES * sk, NAMES * ptr, int * pnum) {
  return OPENSSL_sk_find_all((const OPENSSL_STACK *)sk, (const void *)ptr, pnum);
}

c_pp "__attribute__((unused))"
c_fn static inline void sk_NAMES_sort(struct stack_st_NAMES * sk) {
  OPENSSL_sk_sort((OPENSSL_STACK *)sk);
}

c_pp "__attribute__((unused))"
c_fn static inline int sk_NAMES_is_sorted(const struct stack_st_NAMES * sk) {
  return OPENSSL_sk_is_sorted((const OPENSSL_STACK *)sk);
}

c_pp "__attribute__((unused))"
c_fn static inline struct stack_st_NAMES * sk_NAMES_dup(const struct stack_st_NAMES * sk) {
  OPENSSL_STACK * ret = OPENSSL_sk_dup((const OPENSSL_STACK *)sk);
  OPENSSL_sk_freefunc_thunk f_thunk;
  f_thunk = (OPENSSL_sk_freefunc_thunk)sk_NAMES_freefunc_thunk;
  OPENSSL_sk_set_cmp_thunks(ret, sk_NAMES_cmpfunc_thunk);
  OPENSSL_sk_set_copy_thunks(ret, sk_NAMES_copyfunc_thunk);
  return (struct stack_st_NAMES *)OPENSSL_sk_set_thunks(ret, f_thunk);
}

c_pp "__attribute__((unused))"
c_fn static inline struct stack_st_NAMES * sk_NAMES_deep_copy(const struct stack_st_NAMES * sk, sk_NAMES_copyfunc copyfunc, sk_NAMES_freefunc freefunc) {
  OPENSSL_STACK * ret = OPENSSL_sk_deep_copy((const OPENSSL_STACK *)sk, (OPENSSL_sk_copyfunc)copyfunc, (OPENSSL_sk_freefunc)freefunc);
  OPENSSL_sk_freefunc_thunk f_thunk;
  f_thunk = (OPENSSL_sk_freefunc_thunk)sk_NAMES_freefunc_thunk;
  OPENSSL_sk_set_cmp_thunks(ret, sk_NAMES_cmpfunc_thunk);
  OPENSSL_sk_set_copy_thunks(ret, sk_NAMES_copyfunc_thunk);
  return (struct stack_st_NAMES *)OPENSSL_sk_set_thunks(ret, f_thunk);
}

c_pp "__attribute__((unused))"
c_fn static inline sk_NAMES_compfunc sk_NAMES_set_cmp_func(struct stack_st_NAMES * sk, sk_NAMES_compfunc compare) {
  return (sk_NAMES_compfunc)OPENSSL_sk_set_cmp_func((OPENSSL_STACK *)sk, (OPENSSL_sk_compfunc)compare);
}

c_struct ossl_namemap_st {
  unsigned int stored : 1;
  CRYPTO_RWLOCK * lock;
  struct stack_st_NAMES * numnames;
  _Atomic(int) max_number;
  OSSL_HTABLE_namenum namenum_ht;
};

c_fn static void name_string_free(char * name) {
  CRYPTO_free(((NAMEMAP_ENTRY *)((char *)(name) - __builtin_offsetof(NAMEMAP_ENTRY, name))), "crypto/core_namemap.c", 166);
}

c_fn static void names_free(NAMES * n) {
  OPENSSL_sk_pop_free(ossl_check_OPENSSL_STRING_sk_type(n), ossl_check_OPENSSL_STRING_freefunc_type(name_string_free));
}

c_fn void * ossl_stored_namemap_new(OSSL_LIB_CTX * libctx) {
  OSSL_NAMEMAP * namemap = ossl_namemap_new(libctx);
  if (namemap != ((void *)0))
    namemap->stored = 1;
  return namemap;
}

c_fn void ossl_stored_namemap_free(void * vnamemap) {
  OSSL_NAMEMAP * namemap = vnamemap;
  if (namemap != ((void *)0)) {
    namemap->stored = 0;
    ossl_namemap_free(namemap);
  }
}

c_fn int ossl_namemap_empty(OSSL_NAMEMAP * namemap) {
  return namemap == ((void *)0) || __c11_atomic_load((&namemap->max_number), memory_order_relaxed) == 0;
}

c_fn int ossl_namemap_doall_names(const OSSL_NAMEMAP * namemap, int number, void (*fn)(const char *, void *), void * data) {
  int i;
  NAMES * names;
  if (namemap == ((void *)0) || number <= 0)
    return 0;
  if (!CRYPTO_THREAD_read_lock(namemap->lock))
    return 0;
  names = sk_NAMES_value(namemap->numnames, number - 1);
  if (names != ((void *)0))
    names = ((struct stack_st_OPENSSL_STRING *)OPENSSL_sk_set_thunks(OPENSSL_sk_set_copy_thunks(OPENSSL_sk_set_cmp_thunks(OPENSSL_sk_dup(ossl_check_const_OPENSSL_STRING_sk_type(names)), sk_OPENSSL_STRING_cmpfunc_thunk), sk_OPENSSL_STRING_copyfunc_thunk), sk_OPENSSL_STRING_freefunc_thunk));
  CRYPTO_THREAD_unlock(namemap->lock);
  if (names == ((void *)0))
    return 0;
  for (i = 0; i < OPENSSL_sk_num(ossl_check_const_OPENSSL_STRING_sk_type(names)); i++)
    fn(((char *)OPENSSL_sk_value(ossl_check_const_OPENSSL_STRING_sk_type(names), (i))), data);
  OPENSSL_sk_free(ossl_check_OPENSSL_STRING_sk_type(names));
  return i > 0;
}

c_fn static inline int namemap_find(const OSSL_NAMEMAP * namemap, const char * name, size_t name_len) {
  const NAMEMAP_ENTRY * e;
  uint64_t hash;
  if (namemap == ((void *)0))
    namemap = ossl_namemap_stored(((void *)0));
  if (namemap == ((void *)0))
    return 0;
  if (name_len > 64)
    name_len = 64;
  hash = namemap_hash(name, name_len);
  do {
    const uint64_t ossl_htable_find_hash_ = (hash);
    for ((e) = ossl_htable_namenum_head_rcu((&namemap->namenum_ht), (ossl_htable_find_hash_)); (e) != ((void *)0); (e) = ossl_htable_namenum_next_rcu(e))
      if (namemap_key_eq(e, hash, name, name_len))
        break;
  } while (0);
  return e != ((void *)0) ? e->number : 0;
}

c_fn int ossl_namemap_name2num(const OSSL_NAMEMAP * namemap, const char * name) {
  if (name == ((void *)0))
    return 0;
  return namemap_find(namemap, name, strlen(name));
}

c_fn int ossl_namemap_name2num_n(const OSSL_NAMEMAP * namemap, const char * name, size_t name_len) {
  char key[64];
  const char * end = ((void *)0);
  if (name_len > 64)
    name_len = 64;
  if (name == ((void *)0) || (end = memchr(name, '\x00', name_len)) != ((void *)0)) {
    memset(key, 0, (sizeof((key))));
    if (end != ((void *)0))
      memcpy(key, name, end - name);
    name = key;
  }
  return namemap_find(namemap, name, name_len);
}

c_fn const char * ossl_namemap_num2name(const OSSL_NAMEMAP * namemap, int number, int idx) {
  NAMES * names;
  const char * ret = ((void *)0);
  if (namemap == ((void *)0) || number <= 0)
    return ((void *)0);
  if (!CRYPTO_THREAD_read_lock(namemap->lock))
    return ((void *)0);
  names = sk_NAMES_value(namemap->numnames, number - 1);
  if (names != ((void *)0))
    ret = ((char *)OPENSSL_sk_value(ossl_check_const_OPENSSL_STRING_sk_type(names), (idx)));
  CRYPTO_THREAD_unlock(namemap->lock);
  return ret;
}

c_fn static int numname_insert(OSSL_NAMEMAP * namemap, int number, char * name) {
  NAMES * names;
  if (number > 0) {
    names = sk_NAMES_value(namemap->numnames, number - 1);
    if (!__builtin_expect(!!((names != ((void *)0)) != 0), 1)) {
      return 0;
    }
  } else {
    names = ((struct stack_st_OPENSSL_STRING *)OPENSSL_sk_set_thunks(OPENSSL_sk_set_copy_thunks(OPENSSL_sk_set_cmp_thunks(OPENSSL_sk_new_null(), sk_OPENSSL_STRING_cmpfunc_thunk), sk_OPENSSL_STRING_copyfunc_thunk), sk_OPENSSL_STRING_freefunc_thunk));
    if (names == ((void *)0))
      return 0;
  }
  if (number <= 0) {
    if (!OPENSSL_sk_reserve(ossl_check_OPENSSL_STRING_sk_type(names), (1)) || !sk_NAMES_push(namemap->numnames, names)) {
      OPENSSL_sk_free(ossl_check_OPENSSL_STRING_sk_type(names));
      return 0;
    }
    number = sk_NAMES_num(namemap->numnames);
  }
  if (!OPENSSL_sk_push(ossl_check_OPENSSL_STRING_sk_type(names), ossl_check_OPENSSL_STRING_type(name)))
    return 0;
  return number;
}

c_fn static int namemap_add_name(OSSL_NAMEMAP * namemap, int number, const char * name) {
  int ret;
  size_t len = strlen(name);
  NAMEMAP_ENTRY * e;
  if ((ret = ossl_namemap_name2num(namemap, name)) != 0)
    return ret;
  if ((e = CRYPTO_malloc((sizeof((*e))) + len, "crypto/core_namemap.c", 389)) == ((void *)0))
    return 0;
  ossl_queue_namenum_init_elem(e);
  memcpy(e->name, name, len + 1);
  e->keylen = len > 64 ? 64 : len;
  e->hash = namemap_hash(name, e->keylen);
  if ((number = numname_insert(namemap, number, e->name)) == 0) {
    CRYPTO_free(e, "crypto/core_namemap.c", 397);
    return 0;
  }
  e->number = number;
  __c11_atomic_store((&namemap->max_number), (number), memory_order_relaxed);
  ossl_htable_namenum_add_rcu(&namemap->namenum_ht, e, e->hash);
  return number;
}

c_fn int ossl_namemap_add_name(OSSL_NAMEMAP * namemap, int number, const char * name) {
  int tmp_number;
  if (namemap == ((void *)0))
    namemap = ossl_namemap_stored(((void *)0));
  if (name == ((void *)0) || *name == 0 || namemap == ((void *)0))
    return 0;
  if (!CRYPTO_THREAD_write_lock(namemap->lock))
    return 0;
  tmp_number = namemap_add_name(namemap, number, name);
  CRYPTO_THREAD_unlock(namemap->lock);
  return tmp_number;
}

c_fn int ossl_namemap_add_names(OSSL_NAMEMAP * namemap, int number, const char * names, const char separator) {
  char * tmp;
  char * p;
  char * q;
  char * endp;
  if (!__builtin_expect(!!((namemap != ((void *)0)) != 0), 1)) {
    (ERR_new(), ERR_set_debug("crypto/core_namemap.c", 437, __func__), ERR_set_error)((15), ((258 | ((1 << 18L) | (2 << 18L)))), ((void *)0));
    return 0;
  }
  if ((tmp = CRYPTO_strdup(names, "crypto/core_namemap.c", 441)) == ((void *)0))
    return 0;
  if (!CRYPTO_THREAD_write_lock(namemap->lock)) {
    CRYPTO_free(tmp, "crypto/core_namemap.c", 445);
    return 0;
  }
  for (p = tmp; *p != '\x00'; p = q) {
    int this_number;
    size_t l;
    if ((q = strchr(p, separator)) == ((void *)0)) {
      l = strlen(p);
      q = p + l;
    } else {
      l = q - p;
      *q++ = '\x00';
    }
    if (*p == '\x00') {
      (ERR_new(), ERR_set_debug("crypto/core_namemap.c", 465, __func__), ERR_set_error)((15), (117), ((void *)0));
      number = 0;
      goto end;
    }
    this_number = ossl_namemap_name2num(namemap, p);
    if (number == 0) {
      number = this_number;
    } else
      if (this_number != 0 && this_number != number) {
        (ERR_new(), ERR_set_debug("crypto/core_namemap.c", 475, __func__), ERR_set_error)(15, 118, "\"%s\" has an existing different identity %d (from \"%s\")", p, this_number, names);
        number = 0;
        goto end;
      }
  }
  endp = p;
  for (p = tmp; p < endp; p = q) {
    int this_number;
    q = p + strlen(p) + 1;
    this_number = namemap_add_name(namemap, number, p);
    if (number == 0) {
      number = this_number;
    } else
      if (this_number != number) {
        (ERR_new(), ERR_set_debug("crypto/core_namemap.c", 494, __func__), ERR_set_error)(15, (259 | ((1 << 18L) | (2 << 18L))), "Got number %d when expecting %d", this_number, number);
        number = 0;
        goto end;
      }
  }
  end:
  CRYPTO_THREAD_unlock(namemap->lock);
  CRYPTO_free(tmp, "crypto/core_namemap.c", 504);
  return number;
}

c_fn static void get_legacy_evp_names(int base_nid, int nid, const char * pem_name, void * arg) {
  int num = 0;
  ASN1_OBJECT * obj;
  if (base_nid != 0) {
    num = ossl_namemap_add_name(arg, num, OBJ_nid2sn(base_nid));
    num = ossl_namemap_add_name(arg, num, OBJ_nid2ln(base_nid));
  }
  if (nid != 0) {
    num = ossl_namemap_add_name(arg, num, OBJ_nid2sn(nid));
    num = ossl_namemap_add_name(arg, num, OBJ_nid2ln(nid));
    if ((obj = OBJ_nid2obj(nid)) != ((void *)0)) {
      char txtoid[50];
      if (OBJ_obj2txt(txtoid, (sizeof((txtoid))), obj, 1) > 0)
        num = ossl_namemap_add_name(arg, num, txtoid);
    }
  }
  if (pem_name != ((void *)0))
    num = ossl_namemap_add_name(arg, num, pem_name);
}

c_fn static void get_legacy_cipher_names(const OBJ_NAME * on, void * arg) {
  const EVP_CIPHER * cipher = (void *)OBJ_NAME_get(on->name, on->type);
  if (cipher != ((void *)0))
    get_legacy_evp_names(0, EVP_CIPHER_get_type(cipher), ((void *)0), arg);
}

c_fn static void get_legacy_md_names(const OBJ_NAME * on, void * arg) {
  const EVP_MD * md = (void *)OBJ_NAME_get(on->name, on->type);
  if (md != ((void *)0))
    get_legacy_evp_names(0, EVP_MD_get_type(md), ((void *)0), arg);
}

c_fn static void get_legacy_pkey_meth_names(const EVP_PKEY_ASN1_METHOD * ameth, void * arg) {
  int nid = 0;
  int base_nid = 0;
  int flags = 0;
  const char * pem_name = ((void *)0);
  evp_pkey_asn1_get0_info(&nid, &base_nid, &flags, ((void *)0), &pem_name, ameth);
  if (nid != 0) {
    if ((flags & 1) == 0) {
      switch (nid) {
      case 920:
        get_legacy_evp_names(0, nid, "DHX", arg);
      default:
        get_legacy_evp_names(0, nid, pem_name, arg);
      }
    } else {
      switch (nid) {
      case 1172:
        get_legacy_evp_names(0, nid, pem_name, arg);
      break;
      default:
        get_legacy_evp_names(base_nid, nid, pem_name, arg);
      }
    }
  }
}

c_fn OSSL_NAMEMAP * ossl_namemap_stored(OSSL_LIB_CTX * libctx) {
  int nms;
  OSSL_NAMEMAP * namemap = ossl_lib_ctx_get_data(libctx, 4);
  if (namemap == ((void *)0))
    return ((void *)0);
  nms = ossl_namemap_empty(namemap);
  if (nms < 0) {
    return ((void *)0);
  }
  if (nms == 1) {
    int num;
    OPENSSL_init_crypto(4L | 8L, ((void *)0));
    OBJ_NAME_do_all(2, get_legacy_cipher_names, namemap);
    OBJ_NAME_do_all(1, get_legacy_md_names, namemap);
    num = ossl_namemap_add_name(namemap, 0, "RSA-PSS");
    if (num != 0) {
      ossl_namemap_add_name(namemap, num, "rsassaPss");
      ossl_namemap_add_name(namemap, num, "RSASSA-PSS");
      ossl_namemap_add_name(namemap, num, "1.2.840.113549.1.1.10");
    }
    {
      int i;
      int end;
      for (i = 0, end = evp_pkey_asn1_get_count(); i < end; i++)
        get_legacy_pkey_meth_names(evp_pkey_asn1_get0(i), namemap);
    }
  }
  return namemap;
}

c_fn OSSL_NAMEMAP * ossl_namemap_new(OSSL_LIB_CTX * libctx) {
  OSSL_NAMEMAP * namemap;
  if ((namemap = CRYPTO_zalloc((sizeof((*namemap))), "crypto/core_namemap.c", 667)) == ((void *)0))
    goto err;
  ossl_htable_namenum_init(&namemap->namenum_ht);
  if ((namemap->lock = CRYPTO_THREAD_lock_new()) == ((void *)0))
    goto err;
  if ((namemap->numnames = sk_NAMES_new_null()) == ((void *)0))
    goto err;
  return namemap;
  err:
  ossl_namemap_free(namemap);
  return ((void *)0);
}

c_fn void ossl_namemap_free(OSSL_NAMEMAP * namemap) {
  if (namemap == ((void *)0) || namemap->stored)
    return;
  sk_NAMES_pop_free(namemap->numnames, names_free);
  CRYPTO_THREAD_lock_free(namemap->lock);
  CRYPTO_free(namemap, "crypto/core_namemap.c", 693);
}

c_tu_end sourceTU

end OpenSSL.Crypto.CoreNamemap
