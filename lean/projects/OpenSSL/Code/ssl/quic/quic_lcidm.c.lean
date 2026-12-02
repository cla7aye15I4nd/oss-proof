import C99.DSL

set_option maxRecDepth 2000000
set_option maxHeartbeats 0

namespace OpenSSL.SslQuic.QuicLcidm

open C99

c_tu_begin sourceTU "ssl/quic/quic_lcidm.c"


c_typedef unsigned char __uint8_t;

c_typedef unsigned long __uint64_t;

c_typedef __uint8_t uint8_t;

c_typedef __uint64_t uint64_t;

c_typedef unsigned long uintptr_t;

c_typedef unsigned long size_t;

c_fwd struct ossl_lib_ctx_st;

c_typedef struct ossl_lib_ctx_st OSSL_LIB_CTX;

c_pp "void * CRYPTO_zalloc(size_t, const char *, int) __attribute__((malloc));"
c_proto void * CRYPTO_zalloc(size_t num, const char * file, int line);

c_proto void CRYPTO_free(void * ptr, const char * file, int line);

c_pp "extern void * memcpy(void *restrict, const void *restrict, size_t) __attribute__((nothrow, nonnull(1, 2)));"
c_proto extern void * memcpy(void * __dest, const void * __src, size_t __n);

c_pp "extern int memcmp(const void *, const void *, size_t) __attribute__((nothrow, pure, nonnull(1, 2)));"
c_proto extern int memcmp(const void * __s1, const void * __s2, size_t __n);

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

c_proto void OPENSSL_LH_flush(OPENSSL_LHASH * lh);

c_proto void * OPENSSL_LH_insert(OPENSSL_LHASH * lh, void * data);

c_proto void * OPENSSL_LH_delete(OPENSSL_LHASH * lh, const void * data);

c_proto void * OPENSSL_LH_retrieve(OPENSSL_LHASH * lh, const void * data);

c_proto void OPENSSL_LH_doall(OPENSSL_LHASH * lh, OPENSSL_LH_DOALL_FUNC func);

c_proto void OPENSSL_LH_doall_arg(OPENSSL_LHASH * lh, OPENSSL_LH_DOALL_FUNCARG func, void * arg);

c_proto unsigned long OPENSSL_LH_num_items(const OPENSSL_LHASH * lh);

c_proto unsigned long OPENSSL_LH_get_down_load(const OPENSSL_LHASH * lh);

c_proto void OPENSSL_LH_set_down_load(OPENSSL_LHASH * lh, unsigned long down_load);

c_struct quic_conn_id_st {
  unsigned char id_len;
  unsigned char id[20];
};

c_typedef struct quic_conn_id_st QUIC_CONN_ID;

c_pp "__attribute__((unused))"
c_fn static inline int ossl_quic_conn_id_eq(const QUIC_CONN_ID * a, const QUIC_CONN_ID * b) {
  if (a->id_len != b->id_len || a->id_len > 20)
    return 0;
  return memcmp(a->id, b->id, a->id_len) == 0;
}

c_proto int ossl_quic_gen_rand_conn_id(OSSL_LIB_CTX * libctx, size_t len, QUIC_CONN_ID * cid);

c_typedef struct {
  unsigned char token[16];
} QUIC_STATELESS_RESET_TOKEN;

c_struct ossl_quic_frame_new_conn_id_st {
  uint64_t seq_num;
  uint64_t retire_prior_to;
  QUIC_CONN_ID conn_id;
  QUIC_STATELESS_RESET_TOKEN stateless_reset;
};

c_typedef struct ossl_quic_frame_new_conn_id_st OSSL_QUIC_FRAME_NEW_CONN_ID;

c_fwd struct quic_lcidm_st;

c_typedef struct quic_lcidm_st QUIC_LCIDM;

c_proto int ossl_quic_lcidm_lookup(QUIC_LCIDM * lcidm, const QUIC_CONN_ID * lcid, uint64_t * seq_num, void * * opaque);

c_pp "__attribute__((unused))"
c_fn static inline uint64_t ossl_hash_mix64(uint64_t x) {
  x ^= x >> 30;
  x *= 13787848793156543929ULL;
  x ^= x >> 27;
  x *= 10723151780598845931ULL;
  x ^= x >> 31;
  return x;
}

c_pp "__attribute__((unused))"
c_fn static inline unsigned long ossl_lh_hash_u64(uint64_t x) {
  x = ossl_hash_mix64(x);
  return (unsigned long)x;
}

c_pp "__attribute__((unused))"
c_fn static inline unsigned long ossl_lh_hash_ptr(const void * p) {
  return ossl_lh_hash_u64((uint64_t)(uintptr_t)p);
}

c_fwd struct siphash_st;

c_typedef struct siphash_st SIPHASH;

c_proto int SipHash_set_hash_size(SIPHASH * ctx, size_t hash_size);

c_proto int SipHash_Init(SIPHASH * ctx, const unsigned char * k, int crounds, int drounds);

c_proto void SipHash_Update(SIPHASH * ctx, const unsigned char * in, size_t inlen);

c_proto int SipHash_Final(SIPHASH * ctx, unsigned char * out, size_t outlen);

c_struct siphash_st {
  uint64_t total_inlen;
  uint64_t v0;
  uint64_t v1;
  uint64_t v2;
  uint64_t v3;
  unsigned int len;
  unsigned int hash_size;
  unsigned int crounds;
  unsigned int drounds;
  unsigned char leavings[8];
};

c_proto int RAND_bytes_ex(OSSL_LIB_CTX * ctx, unsigned char * buf, size_t num, unsigned int strength);

c_fwd struct quic_lcidm_conn_st;

c_typedef struct quic_lcidm_conn_st QUIC_LCIDM_CONN;

c_enum { LCID_TYPE_ODCID, LCID_TYPE_INITIAL, LCID_TYPE_NCID };

c_struct quic_lcid_st {
  QUIC_CONN_ID cid;
  uint64_t seq_num;
  uint64_t * hash_key;
  QUIC_LCIDM_CONN * conn;
  unsigned int type : 2;
};

c_typedef struct quic_lcid_st QUIC_LCID;

c_fwd union lh_QUIC_LCID_dummy;

c_union lh_QUIC_LCID_dummy {
  void * d1;
  unsigned long d2;
  int d3;
};

c_struct lhash_st_QUIC_LCID {
  union lh_QUIC_LCID_dummy dummy;
};

c_fn static unsigned long lh_QUIC_LCID_hfn_thunk(const void * data, OPENSSL_LH_HASHFUNC hfn) {
  unsigned long (*hfn_conv)(const QUIC_LCID *) = (unsigned long (*)(const QUIC_LCID *))hfn;
  return hfn_conv((const QUIC_LCID *)data);
}

c_fn static int lh_QUIC_LCID_cfn_thunk(const void * da, const void * db, OPENSSL_LH_COMPFUNC cfn) {
  int (*cfn_conv)(const QUIC_LCID *, const QUIC_LCID *) = (int (*)(const QUIC_LCID *, const QUIC_LCID *))cfn;
  return cfn_conv((const QUIC_LCID *)da, (const QUIC_LCID *)db);
}

c_pp "__attribute__((unused))"
c_fn static inline void lh_QUIC_LCID_free(struct lhash_st_QUIC_LCID * lh) {
  OPENSSL_LH_free((OPENSSL_LHASH *)lh);
}

c_pp "__attribute__((unused))"
c_fn static inline void lh_QUIC_LCID_flush(struct lhash_st_QUIC_LCID * lh) {
  OPENSSL_LH_flush((OPENSSL_LHASH *)lh);
}

c_pp "__attribute__((unused))"
c_fn static inline QUIC_LCID * lh_QUIC_LCID_insert(struct lhash_st_QUIC_LCID * lh, QUIC_LCID * d) {
  return (QUIC_LCID *)OPENSSL_LH_insert((OPENSSL_LHASH *)lh, d);
}

c_pp "__attribute__((unused))"
c_fn static inline QUIC_LCID * lh_QUIC_LCID_delete(struct lhash_st_QUIC_LCID * lh, const QUIC_LCID * d) {
  return (QUIC_LCID *)OPENSSL_LH_delete((OPENSSL_LHASH *)lh, d);
}

c_pp "__attribute__((unused))"
c_fn static inline QUIC_LCID * lh_QUIC_LCID_retrieve(struct lhash_st_QUIC_LCID * lh, const QUIC_LCID * d) {
  return (QUIC_LCID *)OPENSSL_LH_retrieve((OPENSSL_LHASH *)lh, d);
}

c_pp "__attribute__((unused))"
c_fn static inline int lh_QUIC_LCID_error(struct lhash_st_QUIC_LCID * lh) {
  return OPENSSL_LH_error((OPENSSL_LHASH *)lh);
}

c_pp "__attribute__((unused))"
c_fn static inline unsigned long lh_QUIC_LCID_num_items(struct lhash_st_QUIC_LCID * lh) {
  return OPENSSL_LH_num_items((OPENSSL_LHASH *)lh);
}

c_pp "__attribute__((unused))"
c_fn static inline unsigned long lh_QUIC_LCID_get_down_load(struct lhash_st_QUIC_LCID * lh) {
  return OPENSSL_LH_get_down_load((OPENSSL_LHASH *)lh);
}

c_pp "__attribute__((unused))"
c_fn static inline void lh_QUIC_LCID_set_down_load(struct lhash_st_QUIC_LCID * lh, unsigned long dl) {
  OPENSSL_LH_set_down_load((OPENSSL_LHASH *)lh, dl);
}

c_pp "__attribute__((unused))"
c_fn static inline void lh_QUIC_LCID_doall_thunk(void * node, OPENSSL_LH_DOALL_FUNC doall) {
  void (*doall_conv)(QUIC_LCID *) = (void (*)(QUIC_LCID *))doall;
  doall_conv((QUIC_LCID *)node);
}

c_pp "__attribute__((unused))"
c_fn static inline void lh_QUIC_LCID_doall_arg_thunk(void * node, void * arg, OPENSSL_LH_DOALL_FUNCARG doall) {
  void (*doall_conv)(QUIC_LCID *, void *) = (void (*)(QUIC_LCID *, void *))doall;
  doall_conv((QUIC_LCID *)node, arg);
}

c_pp "__attribute__((unused))"
c_fn static inline void lh_QUIC_LCID_doall(struct lhash_st_QUIC_LCID * lh, void (*doall)(QUIC_LCID *)) {
  OPENSSL_LH_doall((OPENSSL_LHASH *)lh, (OPENSSL_LH_DOALL_FUNC)doall);
}

c_pp "__attribute__((unused))"
c_fn static inline struct lhash_st_QUIC_LCID * lh_QUIC_LCID_new(unsigned long (*hfn)(const QUIC_LCID *), int (*cfn)(const QUIC_LCID *, const QUIC_LCID *)) {
  return (struct lhash_st_QUIC_LCID *)OPENSSL_LH_set_thunks(OPENSSL_LH_new((OPENSSL_LH_HASHFUNC)hfn, (OPENSSL_LH_COMPFUNC)cfn), lh_QUIC_LCID_hfn_thunk, lh_QUIC_LCID_cfn_thunk, lh_QUIC_LCID_doall_thunk, lh_QUIC_LCID_doall_arg_thunk);
}

c_pp "__attribute__((unused))"
c_fn static inline void lh_QUIC_LCID_doall_arg(struct lhash_st_QUIC_LCID * lh, void (*doallarg)(QUIC_LCID *, void *), void * arg) {
  OPENSSL_LH_doall_arg((OPENSSL_LHASH *)lh, (OPENSSL_LH_DOALL_FUNCARG)doallarg, arg);
}

c_fwd struct lhash_st_QUIC_LCID;

c_fwd union lh_QUIC_LCIDM_CONN_dummy;

c_union lh_QUIC_LCIDM_CONN_dummy {
  void * d1;
  unsigned long d2;
  int d3;
};

c_struct lhash_st_QUIC_LCIDM_CONN {
  union lh_QUIC_LCIDM_CONN_dummy dummy;
};

c_fn static unsigned long lh_QUIC_LCIDM_CONN_hfn_thunk(const void * data, OPENSSL_LH_HASHFUNC hfn) {
  unsigned long (*hfn_conv)(const QUIC_LCIDM_CONN *) = (unsigned long (*)(const QUIC_LCIDM_CONN *))hfn;
  return hfn_conv((const QUIC_LCIDM_CONN *)data);
}

c_fn static int lh_QUIC_LCIDM_CONN_cfn_thunk(const void * da, const void * db, OPENSSL_LH_COMPFUNC cfn) {
  int (*cfn_conv)(const QUIC_LCIDM_CONN *, const QUIC_LCIDM_CONN *) = (int (*)(const QUIC_LCIDM_CONN *, const QUIC_LCIDM_CONN *))cfn;
  return cfn_conv((const QUIC_LCIDM_CONN *)da, (const QUIC_LCIDM_CONN *)db);
}

c_pp "__attribute__((unused))"
c_fn static inline void lh_QUIC_LCIDM_CONN_free(struct lhash_st_QUIC_LCIDM_CONN * lh) {
  OPENSSL_LH_free((OPENSSL_LHASH *)lh);
}

c_pp "__attribute__((unused))"
c_fn static inline void lh_QUIC_LCIDM_CONN_flush(struct lhash_st_QUIC_LCIDM_CONN * lh) {
  OPENSSL_LH_flush((OPENSSL_LHASH *)lh);
}

c_pp "__attribute__((unused))"
c_fn static inline QUIC_LCIDM_CONN * lh_QUIC_LCIDM_CONN_insert(struct lhash_st_QUIC_LCIDM_CONN * lh, QUIC_LCIDM_CONN * d) {
  return (QUIC_LCIDM_CONN *)OPENSSL_LH_insert((OPENSSL_LHASH *)lh, d);
}

c_pp "__attribute__((unused))"
c_fn static inline QUIC_LCIDM_CONN * lh_QUIC_LCIDM_CONN_delete(struct lhash_st_QUIC_LCIDM_CONN * lh, const QUIC_LCIDM_CONN * d) {
  return (QUIC_LCIDM_CONN *)OPENSSL_LH_delete((OPENSSL_LHASH *)lh, d);
}

c_pp "__attribute__((unused))"
c_fn static inline QUIC_LCIDM_CONN * lh_QUIC_LCIDM_CONN_retrieve(struct lhash_st_QUIC_LCIDM_CONN * lh, const QUIC_LCIDM_CONN * d) {
  return (QUIC_LCIDM_CONN *)OPENSSL_LH_retrieve((OPENSSL_LHASH *)lh, d);
}

c_pp "__attribute__((unused))"
c_fn static inline int lh_QUIC_LCIDM_CONN_error(struct lhash_st_QUIC_LCIDM_CONN * lh) {
  return OPENSSL_LH_error((OPENSSL_LHASH *)lh);
}

c_pp "__attribute__((unused))"
c_fn static inline unsigned long lh_QUIC_LCIDM_CONN_num_items(struct lhash_st_QUIC_LCIDM_CONN * lh) {
  return OPENSSL_LH_num_items((OPENSSL_LHASH *)lh);
}

c_pp "__attribute__((unused))"
c_fn static inline unsigned long lh_QUIC_LCIDM_CONN_get_down_load(struct lhash_st_QUIC_LCIDM_CONN * lh) {
  return OPENSSL_LH_get_down_load((OPENSSL_LHASH *)lh);
}

c_pp "__attribute__((unused))"
c_fn static inline void lh_QUIC_LCIDM_CONN_set_down_load(struct lhash_st_QUIC_LCIDM_CONN * lh, unsigned long dl) {
  OPENSSL_LH_set_down_load((OPENSSL_LHASH *)lh, dl);
}

c_pp "__attribute__((unused))"
c_fn static inline void lh_QUIC_LCIDM_CONN_doall_thunk(void * node, OPENSSL_LH_DOALL_FUNC doall) {
  void (*doall_conv)(QUIC_LCIDM_CONN *) = (void (*)(QUIC_LCIDM_CONN *))doall;
  doall_conv((QUIC_LCIDM_CONN *)node);
}

c_pp "__attribute__((unused))"
c_fn static inline void lh_QUIC_LCIDM_CONN_doall_arg_thunk(void * node, void * arg, OPENSSL_LH_DOALL_FUNCARG doall) {
  void (*doall_conv)(QUIC_LCIDM_CONN *, void *) = (void (*)(QUIC_LCIDM_CONN *, void *))doall;
  doall_conv((QUIC_LCIDM_CONN *)node, arg);
}

c_pp "__attribute__((unused))"
c_fn static inline void lh_QUIC_LCIDM_CONN_doall(struct lhash_st_QUIC_LCIDM_CONN * lh, void (*doall)(QUIC_LCIDM_CONN *)) {
  OPENSSL_LH_doall((OPENSSL_LHASH *)lh, (OPENSSL_LH_DOALL_FUNC)doall);
}

c_pp "__attribute__((unused))"
c_fn static inline struct lhash_st_QUIC_LCIDM_CONN * lh_QUIC_LCIDM_CONN_new(unsigned long (*hfn)(const QUIC_LCIDM_CONN *), int (*cfn)(const QUIC_LCIDM_CONN *, const QUIC_LCIDM_CONN *)) {
  return (struct lhash_st_QUIC_LCIDM_CONN *)OPENSSL_LH_set_thunks(OPENSSL_LH_new((OPENSSL_LH_HASHFUNC)hfn, (OPENSSL_LH_COMPFUNC)cfn), lh_QUIC_LCIDM_CONN_hfn_thunk, lh_QUIC_LCIDM_CONN_cfn_thunk, lh_QUIC_LCIDM_CONN_doall_thunk, lh_QUIC_LCIDM_CONN_doall_arg_thunk);
}

c_pp "__attribute__((unused))"
c_fn static inline void lh_QUIC_LCIDM_CONN_doall_arg(struct lhash_st_QUIC_LCIDM_CONN * lh, void (*doallarg)(QUIC_LCIDM_CONN *, void *), void * arg) {
  OPENSSL_LH_doall_arg((OPENSSL_LHASH *)lh, (OPENSSL_LH_DOALL_FUNCARG)doallarg, arg);
}

c_fwd struct lhash_st_QUIC_LCIDM_CONN;

c_struct quic_lcidm_conn_st {
  size_t num_active_lcid;
  struct lhash_st_QUIC_LCID * lcids;
  void * opaque;
  QUIC_LCID * odcid_lcid_obj;
  uint64_t next_seq_num;
  unsigned int done_odcid : 1;
};

c_struct quic_lcidm_st {
  OSSL_LIB_CTX * libctx;
  uint64_t hash_key[2];
  struct lhash_st_QUIC_LCID * lcids;
  struct lhash_st_QUIC_LCIDM_CONN * conns;
  size_t lcid_len;
};

c_fn static unsigned long lcid_hash(const QUIC_LCID * lcid_obj) {
  SIPHASH siphash = { 0 };
  unsigned long hashval = 0;
  unsigned char digest[8];
  if (!SipHash_set_hash_size(&siphash, 8))
    goto out;
  if (!SipHash_Init(&siphash, (uint8_t *)lcid_obj->hash_key, 0, 0))
    goto out;
  SipHash_Update(&siphash, lcid_obj->cid.id, lcid_obj->cid.id_len);
  if (!SipHash_Final(&siphash, digest, 8))
    goto out;
  memcpy(&hashval, digest, (sizeof((hashval))) < (sizeof((digest))) ? (sizeof((hashval))) : (sizeof((digest))));
  out:
  return hashval;
}

c_fn static int lcid_comp(const QUIC_LCID * a, const QUIC_LCID * b) {
  return !ossl_quic_conn_id_eq(&a->cid, &b->cid);
}

c_fn static unsigned long lcidm_conn_hash(const QUIC_LCIDM_CONN * conn) {
  return ossl_lh_hash_ptr(conn->opaque);
}

c_fn static int lcidm_conn_comp(const QUIC_LCIDM_CONN * a, const QUIC_LCIDM_CONN * b) {
  return a->opaque != b->opaque;
}

c_fn QUIC_LCIDM * ossl_quic_lcidm_new(OSSL_LIB_CTX * libctx, size_t lcid_len) {
  QUIC_LCIDM * lcidm = ((void *)0);
  if (lcid_len > 20)
    goto err;
  if ((lcidm = CRYPTO_zalloc((sizeof((*lcidm))), "ssl/quic/quic_lcidm.c", 119)) == ((void *)0))
    goto err;
  if (!RAND_bytes_ex(libctx, (unsigned char *)&lcidm->hash_key, (sizeof(uint64_t)) * 2, 0))
    goto err;
  if ((lcidm->lcids = lh_QUIC_LCID_new(lcid_hash, lcid_comp)) == ((void *)0))
    goto err;
  if ((lcidm->conns = lh_QUIC_LCIDM_CONN_new(lcidm_conn_hash, lcidm_conn_comp)) == ((void *)0))
    goto err;
  lcidm->libctx = libctx;
  lcidm->lcid_len = lcid_len;
  return lcidm;
  err:
  if (lcidm != ((void *)0)) {
    lh_QUIC_LCID_free(lcidm->lcids);
    lh_QUIC_LCIDM_CONN_free(lcidm->conns);
    CRYPTO_free(lcidm, "ssl/quic/quic_lcidm.c", 143);
  }
  return ((void *)0);
}

c_proto static void lcidm_delete_conn(QUIC_LCIDM * lcidm, QUIC_LCIDM_CONN * conn);

c_fn static void lcidm_delete_conn_(QUIC_LCIDM_CONN * conn, void * arg) {
  lcidm_delete_conn((QUIC_LCIDM *)arg, conn);
}

c_fn void ossl_quic_lcidm_free(QUIC_LCIDM * lcidm) {
  if (lcidm == ((void *)0))
    return;
  lh_QUIC_LCIDM_CONN_set_down_load(lcidm->conns, 0);
  lh_QUIC_LCIDM_CONN_doall_arg(lcidm->conns, lcidm_delete_conn_, lcidm);
  lh_QUIC_LCID_free(lcidm->lcids);
  lh_QUIC_LCIDM_CONN_free(lcidm->conns);
  CRYPTO_free(lcidm, "ssl/quic/quic_lcidm.c", 183);
}

c_fn static QUIC_LCID * lcidm_get0_lcid(const QUIC_LCIDM * lcidm, const QUIC_CONN_ID * lcid) {
  QUIC_LCID key;
  key.cid = *lcid;
  key.hash_key = (uint64_t *)lcidm->hash_key;
  if (key.cid.id_len > 20)
    return ((void *)0);
  return lh_QUIC_LCID_retrieve(lcidm->lcids, &key);
}

c_fn static QUIC_LCIDM_CONN * lcidm_get0_conn(const QUIC_LCIDM * lcidm, void * opaque) {
  QUIC_LCIDM_CONN key;
  key.opaque = opaque;
  return lh_QUIC_LCIDM_CONN_retrieve(lcidm->conns, &key);
}

c_fn static QUIC_LCIDM_CONN * lcidm_upsert_conn(const QUIC_LCIDM * lcidm, void * opaque) {
  QUIC_LCIDM_CONN * conn = lcidm_get0_conn(lcidm, opaque);
  if (conn != ((void *)0))
    return conn;
  if ((conn = CRYPTO_zalloc((sizeof((*conn))), "ssl/quic/quic_lcidm.c", 215)) == ((void *)0))
    goto err;
  if ((conn->lcids = lh_QUIC_LCID_new(lcid_hash, lcid_comp)) == ((void *)0))
    goto err;
  conn->opaque = opaque;
  lh_QUIC_LCIDM_CONN_insert(lcidm->conns, conn);
  if (lh_QUIC_LCIDM_CONN_error(lcidm->conns))
    goto err;
  return conn;
  err:
  if (conn != ((void *)0)) {
    lh_QUIC_LCID_free(conn->lcids);
    CRYPTO_free(conn, "ssl/quic/quic_lcidm.c", 232);
  }
  return ((void *)0);
}

c_fn static void lcidm_delete_conn_lcid(QUIC_LCIDM * lcidm, QUIC_LCID * lcid_obj) {
  lh_QUIC_LCID_delete(lcidm->lcids, lcid_obj);
  lh_QUIC_LCID_delete(lcid_obj->conn->lcids, lcid_obj);
  ((void)(0));
  .-lcid_obj->conn->num_active_lcid;
  CRYPTO_free(lcid_obj, "ssl/quic/quic_lcidm.c", 243);
}

c_fn static void lcidm_delete_conn_lcid_(QUIC_LCID * lcid_obj, void * arg) {
  lcidm_delete_conn_lcid((QUIC_LCIDM *)arg, lcid_obj);
}

c_fn static void lcidm_delete_conn(QUIC_LCIDM * lcidm, QUIC_LCIDM_CONN * conn) {
  lh_QUIC_LCID_set_down_load(conn->lcids, 0);
  lh_QUIC_LCID_doall_arg(conn->lcids, lcidm_delete_conn_lcid_, lcidm);
  lh_QUIC_LCIDM_CONN_delete(lcidm->conns, conn);
  lh_QUIC_LCID_free(conn->lcids);
  CRYPTO_free(conn, "ssl/quic/quic_lcidm.c", 260);
}

c_fn static QUIC_LCID * lcidm_conn_new_lcid(QUIC_LCIDM * lcidm, QUIC_LCIDM_CONN * conn, const QUIC_CONN_ID * lcid) {
  QUIC_LCID * lcid_obj = ((void *)0);
  if (lcid->id_len > 20)
    return ((void *)0);
  if ((lcid_obj = CRYPTO_zalloc((sizeof((*lcid_obj))), "ssl/quic/quic_lcidm.c", 271)) == ((void *)0))
    goto err;
  lcid_obj->cid = *lcid;
  lcid_obj->conn = conn;
  lcid_obj->hash_key = lcidm->hash_key;
  lh_QUIC_LCID_insert(conn->lcids, lcid_obj);
  if (lh_QUIC_LCID_error(conn->lcids))
    goto err;
  lh_QUIC_LCID_insert(lcidm->lcids, lcid_obj);
  if (lh_QUIC_LCID_error(lcidm->lcids)) {
    lh_QUIC_LCID_delete(conn->lcids, lcid_obj);
    goto err;
  }
  ++conn->num_active_lcid;
  return lcid_obj;
  err:
  CRYPTO_free(lcid_obj, "ssl/quic/quic_lcidm.c", 292);
  return ((void *)0);
}

c_fn size_t ossl_quic_lcidm_get_lcid_len(const QUIC_LCIDM * lcidm) {
  return lcidm->lcid_len;
}

c_fn size_t ossl_quic_lcidm_get_num_active_lcid(const QUIC_LCIDM * lcidm, void * opaque) {
  QUIC_LCIDM_CONN * conn;
  conn = lcidm_get0_conn(lcidm, opaque);
  if (conn == ((void *)0))
    return 0;
  return conn->num_active_lcid;
}

c_fn static int lcidm_generate_cid(QUIC_LCIDM * lcidm, QUIC_CONN_ID * cid) {
  return ossl_quic_gen_rand_conn_id(lcidm->libctx, lcidm->lcid_len, cid);
}

c_fn static int lcidm_generate(QUIC_LCIDM * lcidm, void * opaque, unsigned int type, QUIC_CONN_ID * lcid_out, uint64_t * seq_num) {
  QUIC_LCIDM_CONN * conn;
  QUIC_LCID key;
  QUIC_LCID * lcid_obj;
  size_t i;
  if ((conn = lcidm_upsert_conn(lcidm, opaque)) == ((void *)0))
    return 0;
  if ((type == LCID_TYPE_INITIAL && conn->next_seq_num > 0) || conn->next_seq_num > (((uint64_t)1 << 62) - 1))
    return 0;
  i = 0;
  do {
    if (i++ >= 8)
      return 0;
    if (!lcidm_generate_cid(lcidm, lcid_out))
      return 0;
    key.cid = *lcid_out;
    key.hash_key = lcidm->hash_key;
  } while (lh_QUIC_LCID_retrieve(lcidm->lcids, &key) != ((void *)0));
  if ((lcid_obj = lcidm_conn_new_lcid(lcidm, conn, lcid_out)) == ((void *)0))
    return 0;
  lcid_obj->seq_num = conn->next_seq_num;
  lcid_obj->type = type;
  if (seq_num != ((void *)0))
    *seq_num = lcid_obj->seq_num;
  ++conn->next_seq_num;
  return 1;
}

c_fn int ossl_quic_lcidm_enrol_odcid(QUIC_LCIDM * lcidm, void * opaque, const QUIC_CONN_ID * initial_odcid) {
  QUIC_LCIDM_CONN * conn;
  QUIC_LCID key;
  QUIC_LCID * lcid_obj;
  if (initial_odcid == ((void *)0) || initial_odcid->id_len < 8 || initial_odcid->id_len > 20)
    return 0;
  if ((conn = lcidm_upsert_conn(lcidm, opaque)) == ((void *)0))
    return 0;
  if (conn->done_odcid)
    return 0;
  key.cid = *initial_odcid;
  key.hash_key = lcidm->hash_key;
  if (lh_QUIC_LCID_retrieve(lcidm->lcids, &key) != ((void *)0))
    return 0;
  if ((lcid_obj = lcidm_conn_new_lcid(lcidm, conn, initial_odcid)) == ((void *)0))
    return 0;
  lcid_obj->seq_num = (18446744073709551615UL);
  lcid_obj->type = LCID_TYPE_ODCID;
  conn->odcid_lcid_obj = lcid_obj;
  conn->done_odcid = 1;
  return 1;
}

c_fn int ossl_quic_lcidm_generate_initial(QUIC_LCIDM * lcidm, void * opaque, QUIC_CONN_ID * initial_lcid) {
  return lcidm_generate(lcidm, opaque, LCID_TYPE_INITIAL, initial_lcid, ((void *)0));
}

c_fn int ossl_quic_lcidm_bind_channel(QUIC_LCIDM * lcidm, void * opaque, const QUIC_CONN_ID * lcid) {
  QUIC_LCIDM_CONN * conn;
  QUIC_LCID * lcid_obj;
  if (ossl_quic_lcidm_lookup(lcidm, lcid, ((void *)0), ((void *)0)) != 0)
    return 0;
  if ((conn = lcidm_upsert_conn(lcidm, opaque)) == ((void *)0))
    return 0;
  if ((lcid_obj = lcidm_conn_new_lcid(lcidm, conn, lcid)) == ((void *)0)) {
    lcidm_delete_conn(lcidm, conn);
    return 0;
  }
  lcid_obj->seq_num = conn->next_seq_num;
  lcid_obj->type = LCID_TYPE_INITIAL;
  conn->next_seq_num++;
  return 1;
}

c_fn int ossl_quic_lcidm_generate(QUIC_LCIDM * lcidm, void * opaque, OSSL_QUIC_FRAME_NEW_CONN_ID * ncid_frame) {
  ncid_frame->seq_num = 0;
  ncid_frame->retire_prior_to = 0;
  return lcidm_generate(lcidm, opaque, LCID_TYPE_NCID, &ncid_frame->conn_id, &ncid_frame->seq_num);
}

c_fn int ossl_quic_lcidm_retire_odcid(QUIC_LCIDM * lcidm, void * opaque) {
  QUIC_LCIDM_CONN * conn;
  if ((conn = lcidm_upsert_conn(lcidm, opaque)) == ((void *)0))
    return 0;
  if (conn->odcid_lcid_obj == ((void *)0))
    return 0;
  lcidm_delete_conn_lcid(lcidm, conn->odcid_lcid_obj);
  conn->odcid_lcid_obj = ((void *)0);
  return 1;
}

c_struct retire_args {
  QUIC_LCID * earliest_seq_num_lcid_obj;
  uint64_t earliest_seq_num;
  uint64_t retire_prior_to;
};

c_fn static void retire_for_conn(QUIC_LCID * lcid_obj, void * arg) {
  struct retire_args * args = arg;
  if (lcid_obj->type == LCID_TYPE_ODCID || lcid_obj->seq_num >= args->retire_prior_to)
    return;
  if (lcid_obj->seq_num < args->earliest_seq_num) {
    args->earliest_seq_num = lcid_obj->seq_num;
    args->earliest_seq_num_lcid_obj = lcid_obj;
  }
}

c_fn int ossl_quic_lcidm_retire(QUIC_LCIDM * lcidm, void * opaque, uint64_t retire_prior_to, const QUIC_CONN_ID * containing_pkt_dcid, QUIC_CONN_ID * retired_lcid, uint64_t * retired_seq_num, int * did_retire) {
  QUIC_LCIDM_CONN key;
  QUIC_LCIDM_CONN * conn;
  struct retire_args args = { 0 };
  key.opaque = opaque;
  if (did_retire == ((void *)0))
    return 0;
  *did_retire = 0;
  if ((conn = lh_QUIC_LCIDM_CONN_retrieve(lcidm->conns, &key)) == ((void *)0))
    return 1;
  args.retire_prior_to = retire_prior_to;
  args.earliest_seq_num = (18446744073709551615UL);
  lh_QUIC_LCID_doall_arg(conn->lcids, retire_for_conn, &args);
  if (args.earliest_seq_num_lcid_obj == ((void *)0))
    return 1;
  if (containing_pkt_dcid != ((void *)0) && ossl_quic_conn_id_eq(&args.earliest_seq_num_lcid_obj->cid, containing_pkt_dcid))
    return 0;
  *did_retire = 1;
  if (retired_lcid != ((void *)0))
    *retired_lcid = args.earliest_seq_num_lcid_obj->cid;
  if (retired_seq_num != ((void *)0))
    *retired_seq_num = args.earliest_seq_num_lcid_obj->seq_num;
  lcidm_delete_conn_lcid(lcidm, args.earliest_seq_num_lcid_obj);
  return 1;
}

c_fn int ossl_quic_lcidm_cull(QUIC_LCIDM * lcidm, void * opaque) {
  QUIC_LCIDM_CONN key;
  QUIC_LCIDM_CONN * conn;
  key.opaque = opaque;
  if ((conn = lh_QUIC_LCIDM_CONN_retrieve(lcidm->conns, &key)) == ((void *)0))
    return 0;
  lcidm_delete_conn(lcidm, conn);
  return 1;
}

c_fn int ossl_quic_lcidm_lookup(QUIC_LCIDM * lcidm, const QUIC_CONN_ID * lcid, uint64_t * seq_num, void * * opaque) {
  QUIC_LCID * lcid_obj;
  if (lcid == ((void *)0))
    return 0;
  if ((lcid_obj = lcidm_get0_lcid(lcidm, lcid)) == ((void *)0))
    return 0;
  if (seq_num != ((void *)0))
    *seq_num = lcid_obj->seq_num;
  if (opaque != ((void *)0))
    *opaque = lcid_obj->conn->opaque;
  return 1;
}

c_fn int ossl_quic_lcidm_debug_remove(QUIC_LCIDM * lcidm, const QUIC_CONN_ID * lcid) {
  QUIC_LCID key;
  QUIC_LCID * lcid_obj;
  key.cid = *lcid;
  key.hash_key = lcidm->hash_key;
  if ((lcid_obj = lh_QUIC_LCID_retrieve(lcidm->lcids, &key)) == ((void *)0))
    return 0;
  lcidm_delete_conn_lcid(lcidm, lcid_obj);
  return 1;
}

c_fn int ossl_quic_lcidm_debug_add(QUIC_LCIDM * lcidm, void * opaque, const QUIC_CONN_ID * lcid, uint64_t seq_num) {
  QUIC_LCIDM_CONN * conn;
  QUIC_LCID key;
  QUIC_LCID * lcid_obj;
  if (lcid == ((void *)0) || lcid->id_len > 20)
    return 0;
  if ((conn = lcidm_upsert_conn(lcidm, opaque)) == ((void *)0))
    return 0;
  key.cid = *lcid;
  key.hash_key = lcidm->hash_key;
  if (lh_QUIC_LCID_retrieve(lcidm->lcids, &key) != ((void *)0))
    return 0;
  if ((lcid_obj = lcidm_conn_new_lcid(lcidm, conn, lcid)) == ((void *)0))
    return 0;
  lcid_obj->seq_num = seq_num;
  lcid_obj->type = LCID_TYPE_NCID;
  return 1;
}

c_fn int ossl_quic_lcidm_get_unused_cid(QUIC_LCIDM * lcidm, QUIC_CONN_ID * cid) {
  int i;
  for (i = 0; i < 10; i++) {
    if (lcidm_generate_cid(lcidm, cid) && lcidm_get0_lcid(lcidm, cid) == ((void *)0))
      return 1;
  }
  return 0;
}

c_tu_end sourceTU

end OpenSSL.SslQuic.QuicLcidm
