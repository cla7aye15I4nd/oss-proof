import C99.DSL

set_option maxRecDepth 2000000
set_option maxHeartbeats 0

namespace OpenSSL.Ssl.DtlsConnLookup

open C99

c_tu_begin sourceTU "ssl/dtls_conn_lookup.c"


c_typedef unsigned long size_t;

c_typedef unsigned char __uint8_t;

c_typedef unsigned short __uint16_t;

c_typedef unsigned int __uint32_t;

c_typedef unsigned long __uint64_t;

c_typedef __uint8_t uint8_t;

c_typedef __uint16_t uint16_t;

c_typedef __uint32_t uint32_t;

c_typedef __uint64_t uint64_t;

c_fwd struct ssl_st;

c_typedef struct ssl_st SSL;

c_pp "void * CRYPTO_zalloc(size_t, const char *, int) __attribute__((malloc));"
c_proto void * CRYPTO_zalloc(size_t num, const char * file, int line);

c_proto void * CRYPTO_memdup(const void * str, size_t siz, const char * file, int line);

c_proto void CRYPTO_free(void * ptr, const char * file, int line);

c_fwd union bio_addr_st;

c_typedef union bio_addr_st BIO_ADDR;

c_proto int BIO_ADDR_copy(BIO_ADDR * dst, const BIO_ADDR * src);

c_proto int BIO_ADDR_family(const BIO_ADDR * ap);

c_proto int BIO_ADDR_rawaddress(const BIO_ADDR * ap, void * p, size_t * l);

c_proto unsigned short BIO_ADDR_rawport(const BIO_ADDR * ap);

c_pp "extern void * memcpy(void *restrict, const void *restrict, size_t) __attribute__((nothrow, nonnull(1, 2)));"
c_proto extern void * memcpy(void * __dest, const void * __src, size_t __n);

c_pp "extern void * memset(void *, int, size_t) __attribute__((nothrow, nonnull(1)));"
c_proto extern void * memset(void * __s, int __c, size_t __n);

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

c_proto void OPENSSL_LH_doall_arg_thunk(OPENSSL_LHASH * lh, OPENSSL_LH_DOALL_FUNCARG_THUNK daaw, OPENSSL_LH_DOALL_FUNCARG fn, void * arg);

c_proto unsigned long OPENSSL_LH_num_items(const OPENSSL_LHASH * lh);

c_proto unsigned long OPENSSL_LH_get_down_load(const OPENSSL_LHASH * lh);

c_proto void OPENSSL_LH_set_down_load(OPENSSL_LHASH * lh, unsigned long down_load);

c_proto int RAND_priv_bytes(unsigned char * buf, int num);

c_typedef unsigned short sa_family_t;

c_pp "struct __attribute__((may_alias)) sockaddr;"
c_struct sockaddr {
  sa_family_t sa_family;
  char sa_data[14];
};

c_typedef uint32_t in_addr_t;

c_struct in_addr {
  in_addr_t s_addr;
};

c_typedef uint16_t in_port_t;

c_struct in6_addr {
  union {
    uint8_t __u6_addr8[16];
    uint16_t __u6_addr16[8];
    uint32_t __u6_addr32[4];
  } __in6_u;
};

c_pp "struct __attribute__((may_alias)) sockaddr_in;"
c_struct sockaddr_in {
  sa_family_t sin_family;
  in_port_t sin_port;
  struct in_addr sin_addr;
  unsigned char sin_zero[8];
};

c_pp "struct __attribute__((may_alias)) sockaddr_in6;"
c_struct sockaddr_in6 {
  sa_family_t sin6_family;
  in_port_t sin6_port;
  uint32_t sin6_flowinfo;
  struct in6_addr sin6_addr;
  uint32_t sin6_scope_id;
};

c_pp "struct __attribute__((may_alias)) sockaddr_un;"
c_struct sockaddr_un {
  sa_family_t sun_family;
  char sun_path[108];
};

c_union bio_addr_st {
  struct sockaddr sa;
  struct sockaddr_in6 s_in6;
  struct sockaddr_in s_in;
  struct sockaddr_un s_un;
};

c_typedef struct {
  uint64_t t;
} OSSL_TIME;

c_fwd struct dgram_urxe_st;

c_typedef struct dgram_urxe_st DGRAM_URXE;

c_struct dgram_urxe_st {
  struct {
    DGRAM_URXE * next;
    DGRAM_URXE * prev;
  } ossl_list_urxe;
  size_t data_len;
  size_t alloc_len;
  uint64_t processed;
  uint64_t hpr_removed;
  uint64_t datagram_id;
  BIO_ADDR peer;
  BIO_ADDR local;
  OSSL_TIME time;
  char deferred;
  char demux_state;
};

c_fwd struct dgram_conn_lookup_st;

c_typedef struct dgram_conn_lookup_st DGRAM_CONN_LOOKUP;

c_fwd struct dgram_conn_lookup_methods_st;

c_typedef struct dgram_conn_lookup_methods_st DGRAM_CONN_LOOKUP_METHODS;

c_typedef void (*ossl_dgram_conn_lookup_iter_fn)(SSL *, const BIO_ADDR *, void *);

c_struct dgram_conn_lookup_methods_st {
  SSL * (*lookup)(DGRAM_CONN_LOOKUP *, const DGRAM_URXE *);
  int (*register_conn)(DGRAM_CONN_LOOKUP *, const DGRAM_URXE *, SSL *);
  int (*register_conn_addr)(DGRAM_CONN_LOOKUP *, const BIO_ADDR *, SSL *);
  int (*unregister_conn)(DGRAM_CONN_LOOKUP *, const BIO_ADDR *);
  void (*foreach)(DGRAM_CONN_LOOKUP *, ossl_dgram_conn_lookup_iter_fn, void *);
  void (*free)(DGRAM_CONN_LOOKUP *);
  size_t (*num_items)(const DGRAM_CONN_LOOKUP *);
};

c_struct dgram_conn_lookup_st {
  const DGRAM_CONN_LOOKUP_METHODS * methods;
  void * impl_data;
};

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

c_struct dgram_conn_entry_st {
  BIO_ADDR peer;
  SSL * ssl;
  uint8_t * hashkey;
  size_t hashkey_len;
  uint64_t * siphash_key;
};

c_typedef struct dgram_conn_entry_st DGRAM_CONN_ENTRY;

c_fwd union lh_DGRAM_CONN_ENTRY_dummy;

c_union lh_DGRAM_CONN_ENTRY_dummy {
  void * d1;
  unsigned long d2;
  int d3;
};

c_struct lhash_st_DGRAM_CONN_ENTRY {
  union lh_DGRAM_CONN_ENTRY_dummy dummy;
};

c_fn static unsigned long lh_DGRAM_CONN_ENTRY_hfn_thunk(const void * data, OPENSSL_LH_HASHFUNC hfn) {
  unsigned long (*hfn_conv)(const DGRAM_CONN_ENTRY *) = (unsigned long (*)(const DGRAM_CONN_ENTRY *))hfn;
  return hfn_conv((const DGRAM_CONN_ENTRY *)data);
}

c_fn static int lh_DGRAM_CONN_ENTRY_cfn_thunk(const void * da, const void * db, OPENSSL_LH_COMPFUNC cfn) {
  int (*cfn_conv)(const DGRAM_CONN_ENTRY *, const DGRAM_CONN_ENTRY *) = (int (*)(const DGRAM_CONN_ENTRY *, const DGRAM_CONN_ENTRY *))cfn;
  return cfn_conv((const DGRAM_CONN_ENTRY *)da, (const DGRAM_CONN_ENTRY *)db);
}

c_pp "__attribute__((unused))"
c_fn static inline void lh_DGRAM_CONN_ENTRY_free(struct lhash_st_DGRAM_CONN_ENTRY * lh) {
  OPENSSL_LH_free((OPENSSL_LHASH *)lh);
}

c_pp "__attribute__((unused))"
c_fn static inline void lh_DGRAM_CONN_ENTRY_flush(struct lhash_st_DGRAM_CONN_ENTRY * lh) {
  OPENSSL_LH_flush((OPENSSL_LHASH *)lh);
}

c_pp "__attribute__((unused))"
c_fn static inline DGRAM_CONN_ENTRY * lh_DGRAM_CONN_ENTRY_insert(struct lhash_st_DGRAM_CONN_ENTRY * lh, DGRAM_CONN_ENTRY * d) {
  return (DGRAM_CONN_ENTRY *)OPENSSL_LH_insert((OPENSSL_LHASH *)lh, d);
}

c_pp "__attribute__((unused))"
c_fn static inline DGRAM_CONN_ENTRY * lh_DGRAM_CONN_ENTRY_delete(struct lhash_st_DGRAM_CONN_ENTRY * lh, const DGRAM_CONN_ENTRY * d) {
  return (DGRAM_CONN_ENTRY *)OPENSSL_LH_delete((OPENSSL_LHASH *)lh, d);
}

c_pp "__attribute__((unused))"
c_fn static inline DGRAM_CONN_ENTRY * lh_DGRAM_CONN_ENTRY_retrieve(struct lhash_st_DGRAM_CONN_ENTRY * lh, const DGRAM_CONN_ENTRY * d) {
  return (DGRAM_CONN_ENTRY *)OPENSSL_LH_retrieve((OPENSSL_LHASH *)lh, d);
}

c_pp "__attribute__((unused))"
c_fn static inline int lh_DGRAM_CONN_ENTRY_error(struct lhash_st_DGRAM_CONN_ENTRY * lh) {
  return OPENSSL_LH_error((OPENSSL_LHASH *)lh);
}

c_pp "__attribute__((unused))"
c_fn static inline unsigned long lh_DGRAM_CONN_ENTRY_num_items(struct lhash_st_DGRAM_CONN_ENTRY * lh) {
  return OPENSSL_LH_num_items((OPENSSL_LHASH *)lh);
}

c_pp "__attribute__((unused))"
c_fn static inline unsigned long lh_DGRAM_CONN_ENTRY_get_down_load(struct lhash_st_DGRAM_CONN_ENTRY * lh) {
  return OPENSSL_LH_get_down_load((OPENSSL_LHASH *)lh);
}

c_pp "__attribute__((unused))"
c_fn static inline void lh_DGRAM_CONN_ENTRY_set_down_load(struct lhash_st_DGRAM_CONN_ENTRY * lh, unsigned long dl) {
  OPENSSL_LH_set_down_load((OPENSSL_LHASH *)lh, dl);
}

c_pp "__attribute__((unused))"
c_fn static inline void lh_DGRAM_CONN_ENTRY_doall_thunk(void * node, OPENSSL_LH_DOALL_FUNC doall) {
  void (*doall_conv)(DGRAM_CONN_ENTRY *) = (void (*)(DGRAM_CONN_ENTRY *))doall;
  doall_conv((DGRAM_CONN_ENTRY *)node);
}

c_pp "__attribute__((unused))"
c_fn static inline void lh_DGRAM_CONN_ENTRY_doall_arg_thunk(void * node, void * arg, OPENSSL_LH_DOALL_FUNCARG doall) {
  void (*doall_conv)(DGRAM_CONN_ENTRY *, void *) = (void (*)(DGRAM_CONN_ENTRY *, void *))doall;
  doall_conv((DGRAM_CONN_ENTRY *)node, arg);
}

c_pp "__attribute__((unused))"
c_fn static inline void lh_DGRAM_CONN_ENTRY_doall(struct lhash_st_DGRAM_CONN_ENTRY * lh, void (*doall)(DGRAM_CONN_ENTRY *)) {
  OPENSSL_LH_doall((OPENSSL_LHASH *)lh, (OPENSSL_LH_DOALL_FUNC)doall);
}

c_pp "__attribute__((unused))"
c_fn static inline struct lhash_st_DGRAM_CONN_ENTRY * lh_DGRAM_CONN_ENTRY_new(unsigned long (*hfn)(const DGRAM_CONN_ENTRY *), int (*cfn)(const DGRAM_CONN_ENTRY *, const DGRAM_CONN_ENTRY *)) {
  return (struct lhash_st_DGRAM_CONN_ENTRY *)OPENSSL_LH_set_thunks(OPENSSL_LH_new((OPENSSL_LH_HASHFUNC)hfn, (OPENSSL_LH_COMPFUNC)cfn), lh_DGRAM_CONN_ENTRY_hfn_thunk, lh_DGRAM_CONN_ENTRY_cfn_thunk, lh_DGRAM_CONN_ENTRY_doall_thunk, lh_DGRAM_CONN_ENTRY_doall_arg_thunk);
}

c_pp "__attribute__((unused))"
c_fn static inline void lh_DGRAM_CONN_ENTRY_doall_arg(struct lhash_st_DGRAM_CONN_ENTRY * lh, void (*doallarg)(DGRAM_CONN_ENTRY *, void *), void * arg) {
  OPENSSL_LH_doall_arg((OPENSSL_LHASH *)lh, (OPENSSL_LH_DOALL_FUNCARG)doallarg, arg);
}

c_fwd struct lhash_st_DGRAM_CONN_ENTRY;

c_struct addr_lookup_data_st {
  struct lhash_st_DGRAM_CONN_ENTRY * htable;
  uint64_t hash_key[2];
};

c_typedef struct addr_lookup_data_st ADDR_LOOKUP_DATA;

c_fn static int build_hashkey_into(const BIO_ADDR * peer, uint8_t * hashkey, size_t capacity, size_t * out_len) {
  size_t addr_len = 0;
  size_t header_len = (sizeof(int)) + (sizeof(uint16_t));
  int family = BIO_ADDR_family(peer);
  uint16_t port;
  if (family == 0) {
    if (capacity < (sizeof((family))))
      return 0;
    memcpy(hashkey, &family, (sizeof((family))));
    *out_len = (sizeof((family)));
    return 1;
  }
  if (!BIO_ADDR_rawaddress(peer, ((void *)0), &addr_len) || capacity < header_len || addr_len > capacity - header_len)
    return 0;
  port = BIO_ADDR_rawport(peer);
  memcpy(hashkey, &family, (sizeof((family))));
  memcpy(hashkey + (sizeof((family))), &port, (sizeof((port))));
  if (!BIO_ADDR_rawaddress(peer, hashkey + header_len, ((void *)0)))
    return 0;
  *out_len = header_len + addr_len;
  return 1;
}

c_fn static uint8_t * build_hashkey(const BIO_ADDR * peer, size_t * out_len) {
  uint8_t hashkey[118];
  if (!build_hashkey_into(peer, hashkey, (sizeof((hashkey))), out_len))
    return ((void *)0);
  return CRYPTO_memdup((hashkey), *out_len, "ssl/dtls_conn_lookup.c", 90);
}

c_fn static unsigned long conn_entry_hash(const DGRAM_CONN_ENTRY * e) {
  SIPHASH siphash = { 0 };
  unsigned long hashval = 0;
  if (e->hashkey == ((void *)0) || e->hashkey_len == 0 || e->siphash_key == ((void *)0))
    return 0;
  if (!SipHash_set_hash_size(&siphash, (sizeof(unsigned long))))
    return 0;
  if (!SipHash_Init(&siphash, (const unsigned char *)e->siphash_key, 0, 0))
    return 0;
  SipHash_Update(&siphash, e->hashkey, e->hashkey_len);
  if (!SipHash_Final(&siphash, (unsigned char *)&hashval, (sizeof(unsigned long))))
    return 0;
  return hashval;
}

c_fn static int conn_entry_cmp(const DGRAM_CONN_ENTRY * a, const DGRAM_CONN_ENTRY * b) {
  if (a->hashkey_len != b->hashkey_len)
    return 1;
  if (a->hashkey == ((void *)0) || b->hashkey == ((void *)0))
    return (a->hashkey == b->hashkey) ? 0 : 1;
  return memcmp(a->hashkey, b->hashkey, a->hashkey_len);
}

c_fn static void conn_entry_free(DGRAM_CONN_ENTRY * e) {
  if (e == ((void *)0))
    return;
  CRYPTO_free(e->hashkey, "ssl/dtls_conn_lookup.c", 137);
  CRYPTO_free(e, "ssl/dtls_conn_lookup.c", 138);
}

c_fn static void conn_entry_free_cb(DGRAM_CONN_ENTRY * e) {
  conn_entry_free(e);
}

c_fn static SSL * addr_lookup(DGRAM_CONN_LOOKUP * lookup, const DGRAM_URXE * e) {
  ADDR_LOOKUP_DATA * data;
  DGRAM_CONN_ENTRY key;
  DGRAM_CONN_ENTRY * result;
  if (lookup == ((void *)0) || lookup->impl_data == ((void *)0) || e == ((void *)0))
    return ((void *)0);
  data = (ADDR_LOOKUP_DATA *)lookup->impl_data;
  memset(&key, 0, (sizeof((key))));
  BIO_ADDR_copy(&key.peer, &e->peer);
  key.hashkey = build_hashkey(&e->peer, &key.hashkey_len);
  if (key.hashkey == ((void *)0))
    return ((void *)0);
  key.siphash_key = data->hash_key;
  result = lh_DGRAM_CONN_ENTRY_retrieve(data->htable, &key);
  CRYPTO_free(key.hashkey, "ssl/dtls_conn_lookup.c", 176);
  if (result == ((void *)0))
    return ((void *)0);
  return result->ssl;
}

c_fn static int addr_register_conn(DGRAM_CONN_LOOKUP * lookup, const DGRAM_URXE * e, SSL * ssl) {
  ADDR_LOOKUP_DATA * data;
  DGRAM_CONN_ENTRY * entry;
  DGRAM_CONN_ENTRY * old;
  if (lookup == ((void *)0) || lookup->impl_data == ((void *)0) || e == ((void *)0) || ssl == ((void *)0))
    return 0;
  data = (ADDR_LOOKUP_DATA *)lookup->impl_data;
  entry = CRYPTO_zalloc((sizeof((*entry))), "ssl/dtls_conn_lookup.c", 198);
  if (entry == ((void *)0))
    return 0;
  BIO_ADDR_copy(&entry->peer, &e->peer);
  entry->ssl = ssl;
  entry->hashkey = build_hashkey(&e->peer, &entry->hashkey_len);
  if (entry->hashkey == ((void *)0)) {
    CRYPTO_free(entry, "ssl/dtls_conn_lookup.c", 206);
    return 0;
  }
  entry->siphash_key = data->hash_key;
  old = lh_DGRAM_CONN_ENTRY_insert(data->htable, entry);
  if (lh_DGRAM_CONN_ENTRY_error(data->htable)) {
    conn_entry_free(entry);
    return 0;
  }
  if (!__builtin_expect(!!((old == ((void *)0)) != 0), 1))
    conn_entry_free(old);
  return 1;
}

c_fn static int addr_register_conn_addr(DGRAM_CONN_LOOKUP * lookup, const BIO_ADDR * peer, SSL * ssl) {
  ADDR_LOOKUP_DATA * data;
  DGRAM_CONN_ENTRY * entry;
  DGRAM_CONN_ENTRY * old;
  if (lookup == ((void *)0) || lookup->impl_data == ((void *)0) || peer == ((void *)0) || ssl == ((void *)0))
    return 0;
  data = (ADDR_LOOKUP_DATA *)lookup->impl_data;
  entry = CRYPTO_zalloc((sizeof((*entry))), "ssl/dtls_conn_lookup.c", 256);
  if (entry == ((void *)0))
    return 0;
  BIO_ADDR_copy(&entry->peer, peer);
  entry->ssl = ssl;
  entry->hashkey = build_hashkey(peer, &entry->hashkey_len);
  if (entry->hashkey == ((void *)0)) {
    CRYPTO_free(entry, "ssl/dtls_conn_lookup.c", 264);
    return 0;
  }
  entry->siphash_key = data->hash_key;
  old = lh_DGRAM_CONN_ENTRY_insert(data->htable, entry);
  if (lh_DGRAM_CONN_ENTRY_error(data->htable)) {
    conn_entry_free(entry);
    return 0;
  }
  if (!__builtin_expect(!!((old == ((void *)0)) != 0), 1))
    conn_entry_free(old);
  return 1;
}

c_fn static int addr_unregister_conn(DGRAM_CONN_LOOKUP * lookup, const BIO_ADDR * peer) {
  ADDR_LOOKUP_DATA * data;
  DGRAM_CONN_ENTRY lookup_key;
  DGRAM_CONN_ENTRY * removed;
  uint8_t hashkey[118];
  if (lookup == ((void *)0) || lookup->impl_data == ((void *)0) || peer == ((void *)0))
    return 0;
  data = (ADDR_LOOKUP_DATA *)lookup->impl_data;
  memset(&lookup_key, 0, (sizeof((lookup_key))));
  BIO_ADDR_copy(&lookup_key.peer, peer);
  if (!build_hashkey_into(peer, hashkey, (sizeof((hashkey))), &lookup_key.hashkey_len))
    return 0;
  lookup_key.hashkey = hashkey;
  lookup_key.siphash_key = data->hash_key;
  removed = lh_DGRAM_CONN_ENTRY_delete(data->htable, &lookup_key);
  if (removed != ((void *)0)) {
    conn_entry_free(removed);
    return 1;
  }
  return 0;
}

c_fn static void addr_free(DGRAM_CONN_LOOKUP * lookup) {
  ADDR_LOOKUP_DATA * data;
  if (lookup == ((void *)0))
    return;
  if (lookup->impl_data != ((void *)0)) {
    data = (ADDR_LOOKUP_DATA *)lookup->impl_data;
    if (data->htable != ((void *)0)) {
      lh_DGRAM_CONN_ENTRY_doall(data->htable, conn_entry_free_cb);
      lh_DGRAM_CONN_ENTRY_free(data->htable);
    }
    CRYPTO_free(data, "ssl/dtls_conn_lookup.c", 352);
  }
  CRYPTO_free(lookup, "ssl/dtls_conn_lookup.c", 355);
}

c_typedef struct {
  ossl_dgram_conn_lookup_iter_fn user_cb;
  void * user_arg;
} ADDR_FOREACH_CTX;

c_fn static void addr_foreach_cb(DGRAM_CONN_ENTRY * e, void * arg) {
  ADDR_FOREACH_CTX * ctx = arg;
  if (ctx->user_cb != ((void *)0))
    ctx->user_cb(e->ssl, &e->peer, ctx->user_arg);
}

c_pp "__attribute__((unused))"
c_fn static inline void lh_DGRAM_CONN_ENTRY_doall_void_thunk(void * node, void * arg, OPENSSL_LH_DOALL_FUNCARG fn) {
  void (*fn_conv)(DGRAM_CONN_ENTRY *, void *) = (void (*)(DGRAM_CONN_ENTRY *, void *))fn;
  fn_conv((DGRAM_CONN_ENTRY *)node, (void *)arg);
}

c_pp "__attribute__((unused))"
c_fn static inline void lh_DGRAM_CONN_ENTRY_doall_void(struct lhash_st_DGRAM_CONN_ENTRY * lh, void (*fn)(DGRAM_CONN_ENTRY *, void *), void * arg) {
  OPENSSL_LH_doall_arg_thunk((OPENSSL_LHASH *)lh, lh_DGRAM_CONN_ENTRY_doall_void_thunk, (OPENSSL_LH_DOALL_FUNCARG)fn, (void *)arg);
}

c_fwd struct lhash_st_DGRAM_CONN_ENTRY;

c_fn static void addr_foreach(DGRAM_CONN_LOOKUP * lookup, ossl_dgram_conn_lookup_iter_fn cb, void * arg) {
  ADDR_LOOKUP_DATA * data;
  ADDR_FOREACH_CTX ctx;
  if (lookup == ((void *)0) || lookup->impl_data == ((void *)0) || cb == ((void *)0))
    return;
  data = (ADDR_LOOKUP_DATA *)lookup->impl_data;
  ctx.user_cb = cb;
  ctx.user_arg = arg;
  lh_DGRAM_CONN_ENTRY_doall_void(data->htable, addr_foreach_cb, &ctx);
}

c_fn static size_t addr_num_items(const DGRAM_CONN_LOOKUP * lookup) {
  ADDR_LOOKUP_DATA * data;
  if (lookup == ((void *)0) || lookup->impl_data == ((void *)0))
    return 0;
  data = (ADDR_LOOKUP_DATA *)lookup->impl_data;
  return lh_DGRAM_CONN_ENTRY_num_items(data->htable);
}

c_global static const DGRAM_CONN_LOOKUP_METHODS addr_methods = { addr_lookup, addr_register_conn, addr_register_conn_addr, addr_unregister_conn, addr_foreach, addr_free, addr_num_items };

c_fn DGRAM_CONN_LOOKUP * ossl_dgram_conn_lookup_new_addr(void) {
  DGRAM_CONN_LOOKUP * lookup;
  ADDR_LOOKUP_DATA * data;
  lookup = CRYPTO_zalloc((sizeof((*lookup))), "ssl/dtls_conn_lookup.c", 427);
  if (lookup == ((void *)0))
    return ((void *)0);
  data = CRYPTO_zalloc((sizeof((*data))), "ssl/dtls_conn_lookup.c", 431);
  if (data == ((void *)0)) {
    CRYPTO_free(lookup, "ssl/dtls_conn_lookup.c", 433);
    return ((void *)0);
  }
  if (RAND_priv_bytes((unsigned char *)data->hash_key, (sizeof((data->hash_key)))) <= 0) {
    CRYPTO_free(data, "ssl/dtls_conn_lookup.c", 441);
    CRYPTO_free(lookup, "ssl/dtls_conn_lookup.c", 442);
    return ((void *)0);
  }
  data->htable = lh_DGRAM_CONN_ENTRY_new(conn_entry_hash, conn_entry_cmp);
  if (data->htable == ((void *)0)) {
    CRYPTO_free(data, "ssl/dtls_conn_lookup.c", 448);
    CRYPTO_free(lookup, "ssl/dtls_conn_lookup.c", 449);
    return ((void *)0);
  }
  lookup->methods = &addr_methods;
  lookup->impl_data = data;
  return lookup;
}

c_fn SSL * ossl_dgram_conn_lookup_find(DGRAM_CONN_LOOKUP * lookup, const DGRAM_URXE * e) {
  if (lookup == ((void *)0) || lookup->methods == ((void *)0) || lookup->methods->lookup == ((void *)0))
    return ((void *)0);
  return lookup->methods->lookup(lookup, e);
}

c_fn int ossl_dgram_conn_lookup_register(DGRAM_CONN_LOOKUP * lookup, const DGRAM_URXE * e, SSL * ssl) {
  if (lookup == ((void *)0) || lookup->methods == ((void *)0) || lookup->methods->register_conn == ((void *)0))
    return 0;
  return lookup->methods->register_conn(lookup, e, ssl);
}

c_fn int ossl_dgram_conn_lookup_register_addr(DGRAM_CONN_LOOKUP * lookup, const BIO_ADDR * peer, SSL * ssl) {
  if (lookup == ((void *)0) || lookup->methods == ((void *)0) || lookup->methods->register_conn_addr == ((void *)0))
    return 0;
  return lookup->methods->register_conn_addr(lookup, peer, ssl);
}

c_fn int ossl_dgram_conn_lookup_unregister(DGRAM_CONN_LOOKUP * lookup, const BIO_ADDR * peer) {
  if (lookup == ((void *)0) || lookup->methods == ((void *)0) || lookup->methods->unregister_conn == ((void *)0))
    return 0;
  return lookup->methods->unregister_conn(lookup, peer);
}

c_fn void ossl_dgram_conn_lookup_foreach(DGRAM_CONN_LOOKUP * lookup, ossl_dgram_conn_lookup_iter_fn cb, void * arg) {
  if (lookup == ((void *)0) || lookup->methods == ((void *)0) || lookup->methods->foreach == ((void *)0))
    return;
  lookup->methods->foreach(lookup, cb, arg);
}

c_fn void ossl_dgram_conn_lookup_free(DGRAM_CONN_LOOKUP * lookup) {
  if (lookup == ((void *)0) || lookup->methods == ((void *)0) || lookup->methods->free == ((void *)0))
    return;
  lookup->methods->free(lookup);
}

c_fn size_t ossl_dgram_conn_lookup_num_items(const DGRAM_CONN_LOOKUP * lookup) {
  if (lookup == ((void *)0) || lookup->methods == ((void *)0) || lookup->methods->num_items == ((void *)0))
    return 0;
  return lookup->methods->num_items(lookup);
}

c_tu_end sourceTU

end OpenSSL.Ssl.DtlsConnLookup
