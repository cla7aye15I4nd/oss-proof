import C99.DSL

set_option maxRecDepth 2000000
set_option maxHeartbeats 0

namespace OpenSSL.CryptoBio.BssDgramPair

open C99

c_tu_begin sourceTU "crypto/bio/bss_dgram_pair.c"


c_typedef unsigned long size_t;

c_typedef unsigned char __uint8_t;

c_typedef unsigned short __uint16_t;

c_typedef unsigned int __uint32_t;

c_typedef unsigned long __uint64_t;

c_typedef long __ssize_t;

c_typedef __ssize_t ssize_t;

c_typedef __uint8_t uint8_t;

c_typedef __uint16_t uint16_t;

c_typedef __uint32_t uint32_t;

c_typedef __uint64_t uint64_t;

c_typedef ssize_t ossl_ssize_t;

c_fwd struct bio_st;

c_typedef struct bio_st BIO;

c_fwd struct crypto_ex_data_st;

c_typedef struct crypto_ex_data_st CRYPTO_EX_DATA;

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

c_fwd struct stack_st_void;

c_struct crypto_ex_data_st {
  OSSL_LIB_CTX * ctx;
  struct stack_st_void * sk;
};

c_fwd struct stack_st_void;

c_pp "void * CRYPTO_malloc(size_t, const char *, int) __attribute__((malloc));"
c_proto void * CRYPTO_malloc(size_t num, const char * file, int line);

c_pp "void * CRYPTO_zalloc(size_t, const char *, int) __attribute__((malloc));"
c_proto void * CRYPTO_zalloc(size_t num, const char * file, int line);

c_proto void CRYPTO_free(void * ptr, const char * file, int line);

c_proto void * CRYPTO_realloc(void * addr, size_t num, const char * file, int line);

c_pp "extern void * memcpy(void *restrict, const void *restrict, size_t) __attribute__((nothrow, nonnull(1, 2)));"
c_proto extern void * memcpy(void * __dest, const void * __src, size_t __n);

c_pp "extern void * memmove(void *, const void *, size_t) __attribute__((nothrow, nonnull(1, 2)));"
c_proto extern void * memmove(void * __dest, const void * __src, size_t __n);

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

c_typedef union bio_addr_st BIO_ADDR;

c_proto void BIO_set_flags(BIO * b, int flags);

c_proto void BIO_clear_flags(BIO * b, int flags);

c_typedef long (*BIO_callback_fn)(BIO *, int, const char *, int, long, long);

c_typedef long (*BIO_callback_fn_ex)(BIO *, int, const char *, size_t, int, long, int, size_t *);

c_fwd struct bio_method_st;

c_typedef struct bio_method_st BIO_METHOD;

c_typedef_fn int BIO_info_cb(BIO *, int, int);

c_struct bio_msg_st {
  void * data;
  size_t data_len;
  BIO_ADDR * peer;
  BIO_ADDR * local;
  uint64_t flags;
};

c_typedef struct bio_msg_st BIO_MSG;

c_proto BIO * BIO_new(const BIO_METHOD * type);

c_proto int BIO_free(BIO * a);

c_proto long BIO_ctrl(BIO * bp, int cmd, long larg, void * parg);

c_proto const BIO_METHOD * BIO_s_dgram_pair(void);

c_proto void BIO_ADDR_free(BIO_ADDR * arg0);

c_proto void ERR_new(void);

c_proto void ERR_set_debug(const char * file, int line, const char * func);

c_proto void ERR_set_error(int lib, int reason, const char * fmt, ...);

c_struct bio_method_st {
  int type;
  char * name;
  int (*bwrite)(BIO *, const char *, size_t, size_t *);
  int (*bwrite_old)(BIO *, const char *, int);
  int (*bread)(BIO *, char *, size_t, size_t *);
  int (*bread_old)(BIO *, char *, int);
  int (*bputs)(BIO *, const char *);
  int (*bgets)(BIO *, char *, int);
  long (*ctrl)(BIO *, int, long, void *);
  int (*create)(BIO *);
  int (*destroy)(BIO *);
  long (*callback_ctrl)(BIO *, int, BIO_info_cb *);
  int (*bsendmmsg)(BIO *, BIO_MSG *, size_t, size_t, uint64_t, size_t *);
  int (*brecvmmsg)(BIO *, BIO_MSG *, size_t, size_t, uint64_t, size_t *);
};

c_proto int bwrite_conv(BIO * bio, const char * data, size_t datal, size_t * written);

c_proto int bread_conv(BIO * bio, char * data, size_t datal, size_t * read);

c_enum memory_order {
  memory_order_relaxed = 0,
  memory_order_consume = 1,
  memory_order_acquire = 2,
  memory_order_release = 3,
  memory_order_acq_rel = 4,
  memory_order_seq_cst = 5
};

c_typedef struct {
  _Atomic(int) val;
} CRYPTO_REF_COUNT;

c_fn static inline int CRYPTO_DOWN_REF(CRYPTO_REF_COUNT * refcnt, int * ret) {
  *ret = __c11_atomic_fetch_sub(&refcnt->val, 1, memory_order_release) - 1;
  if (*ret == 0)
    __c11_atomic_thread_fence(memory_order_acquire);
  return 1;
}

c_pp "__attribute__((unused))"
c_fn static inline int CRYPTO_NEW_REF(CRYPTO_REF_COUNT * refcnt, int n) {
  refcnt->val = n;
  return 1;
}

c_pp "__attribute__((unused))"
c_fn static inline void CRYPTO_FREE_REF(CRYPTO_REF_COUNT * refcnt) {
}

c_struct bio_st {
  OSSL_LIB_CTX * libctx;
  const BIO_METHOD * method;
  BIO_callback_fn callback;
  BIO_callback_fn_ex callback_ex;
  char * cb_arg;
  int init;
  int shutdown;
  int flags;
  int retry_reason;
  int num;
  void * ptr;
  struct bio_st * next_bio;
  struct bio_st * prev_bio;
  CRYPTO_REF_COUNT references;
  uint64_t num_read;
  uint64_t num_write;
  CRYPTO_EX_DATA ex_data;
};

c_pp "__attribute__((unused))"
c_fn static inline size_t safe_add_size_t(size_t a, size_t b, int * err) {
  size_t r;
  if (!__builtin_add_overflow(a, b, &r))
    return r;
  *err |= 1;
  return a + b;
}

c_pp "__attribute__((unused))"
c_fn static inline size_t safe_sub_size_t(size_t a, size_t b, int * err) {
  if (b > a)
    *err |= 1;
  return a - b;
}

c_pp "__attribute__((unused))"
c_fn static inline size_t safe_mul_size_t(size_t a, size_t b, int * err) {
  size_t r;
  if (!__builtin_mul_overflow(a, b, &r))
    return r;
  *err |= 1;
  return r;
}

c_pp "__attribute__((unused))"
c_fn static inline size_t safe_div_size_t(size_t a, size_t b, int * err) {
  if (b != 0)
    return a / b;
  *err |= 1;
  return ((size_t)~(size_t)0);
}

c_pp "__attribute__((unused))"
c_fn static inline size_t safe_mod_size_t(size_t a, size_t b, int * err) {
  if (b != 0)
    return a % b;
  *err |= 1;
  return 0;
}

c_pp "__attribute__((unused))"
c_fn static inline size_t safe_div_round_up_size_t(size_t a, size_t b, int * errp) {
  size_t x;
  int * err;
  int err_local = 0;
  err = errp != ((void *)0) ? errp : &err_local;
  if (b > 0 && a > 0) {
    if (a < ((size_t)~(size_t)0) - b)
      return (a + b - 1) / b;
    return a / b + (a % b != 0);
  }
  if (b == 0) {
    *err |= 1;
    return a == 0 ? 0 : ((size_t)~(size_t)0);
  }
  if (a == 0)
    return 0;
  x = safe_mod_size_t(a, b, err);
  return safe_add_size_t(safe_div_size_t(a, b, err), x != 0, err);
}

c_pp "__attribute__((unused))"
c_fn static inline size_t safe_muldiv_size_t(size_t a, size_t b, size_t c, int * err) {
  int e2 = 0;
  size_t q;
  size_t r;
  size_t x;
  size_t y;
  if (c == 0) {
    *err |= 1;
    return a == 0 || b == 0 ? 0 : ((size_t)~(size_t)0);
  }
  x = safe_mul_size_t(a, b, &e2);
  if (!e2)
    return x / c;
  x = a / c;
  y = a % c;
  q = r = 0;
  e2 = 0;
  while (b != 0) {
    if (b % 2 != 0) {
      q = safe_add_size_t(q, x, &e2);
      if (r >= c - y) {
        r -= c - y;
        q = safe_add_size_t(q, 1, &e2);
      } else {
        r += y;
      }
      if (e2)
        goto overflow;
    }
    b /= 2;
    if (b == 0)
      break;
    x = safe_add_size_t(x, x, &e2);
    if (y >= c - y) {
      y -= c - y;
      x = safe_add_size_t(x, 1, &e2);
    } else {
      y += y;
    }
    if (e2)
      goto overflow;
  }
  return q;
  overflow:
  *err |= 1;
  return ((size_t)~(size_t)0);
}

c_pp "__attribute__((unused))"
c_fn static inline size_t safe_neg_size_t(size_t a, int * err) {
  if (a == 0)
    return a;
  *err |= 1;
  return 1 + ~a;
}

c_pp "__attribute__((unused))"
c_fn static inline size_t safe_abs_size_t(size_t a, int * err) {
  return a;
}

c_struct ring_buf {
  unsigned char * start;
  size_t len;
  size_t count;
  size_t idx[2];
};

c_fn static int ring_buf_init(struct ring_buf * r, size_t nbytes) {
  r->start = CRYPTO_malloc(nbytes, "crypto/bio/bss_dgram_pair.c", 50);
  if (r->start == ((void *)0))
    return 0;
  r->len = nbytes;
  r->idx[0] = r->idx[1] = r->count = 0;
  return 1;
}

c_fn static void ring_buf_destroy(struct ring_buf * r) {
  CRYPTO_free(r->start, "crypto/bio/bss_dgram_pair.c", 61);
  r->start = ((void *)0);
  r->len = 0;
  r->count = 0;
}

c_fn static void ring_buf_head_tail(struct ring_buf * r, int idx, uint8_t * * buf, size_t * len) {
  size_t max_len = r->len - r->idx[idx];
  if (idx == 0 && max_len > r->len - r->count)
    max_len = r->len - r->count;
  if (idx == 1 && max_len > r->count)
    max_len = r->count;
  *buf = (uint8_t *)r->start + r->idx[idx];
  *len = max_len;
}

c_fn static void ring_buf_push_pop(struct ring_buf * r, int idx, size_t num_bytes) {
  size_t new_idx;
  if (!__builtin_expect(!!((num_bytes <= r->len - r->idx[idx]) != 0), 1))
    return;
  if (!__builtin_expect(!!((idx != 0 ? num_bytes <= r->count : num_bytes + r->count <= r->len) != 0), 1))
    return;
  new_idx = r->idx[idx] + num_bytes;
  if (new_idx == r->len)
    new_idx = 0;
  r->idx[idx] = new_idx;
  if (idx != 0)
    r->count -= num_bytes;
  else
    r->count += num_bytes;
}

c_fn static void ring_buf_clear(struct ring_buf * r) {
  r->idx[0] = r->idx[1] = r->count = 0;
}

c_fn static int ring_buf_resize(struct ring_buf * r, size_t nbytes) {
  unsigned char * new_start;
  if (r->start == ((void *)0))
    return ring_buf_init(r, nbytes);
  if (nbytes == r->len)
    return 1;
  if (r->count > 0 && nbytes < r->len)
    return 0;
  new_start = CRYPTO_realloc(r->start, nbytes, "crypto/bio/bss_dgram_pair.c", 147);
  if (new_start == ((void *)0))
    return 0;
  if (r->count > 0) {
    if (r->idx[0] <= r->idx[1]) {
      size_t offset = nbytes - r->len;
      memmove(new_start + r->idx[1] + offset, new_start + r->idx[1], r->len - r->idx[1]);
      r->idx[1] += offset;
    }
  } else {
    r->idx[0] = r->idx[1] = 0;
  }
  r->start = new_start;
  r->len = nbytes;
  return 1;
}

c_fwd struct bio_dgram_pair_st;

c_proto static int dgram_pair_write(BIO * bio, const char * buf, int sz_);

c_proto static int dgram_pair_read(BIO * bio, char * buf, int sz_);

c_proto static int dgram_mem_read(BIO * bio, char * buf, int sz_);

c_proto static long dgram_pair_ctrl(BIO * bio, int cmd, long num, void * ptr);

c_proto static long dgram_mem_ctrl(BIO * bio, int cmd, long num, void * ptr);

c_proto static int dgram_pair_init(BIO * bio);

c_proto static int dgram_mem_init(BIO * bio);

c_proto static int dgram_pair_free(BIO * bio);

c_proto static int dgram_pair_sendmmsg(BIO * b, BIO_MSG * msg, size_t stride, size_t num_msg, uint64_t flags, size_t * num_processed);

c_proto static int dgram_pair_recvmmsg(BIO * b, BIO_MSG * msg, size_t stride, size_t num_msg, uint64_t flags, size_t * num_processed);

c_proto static int dgram_pair_ctrl_destroy_bio_pair(BIO * bio1);

c_proto static size_t dgram_pair_read_inner(struct ring_buf * rbufptr, uint8_t * buf, size_t sz);

c_global static const BIO_METHOD dgram_pair_method = {
  (26 | 1024), "BIO dgram pair", bwrite_conv, dgram_pair_write, bread_conv, dgram_pair_read, ((void *)0), ((void *)0),
  dgram_pair_ctrl, dgram_pair_init, dgram_pair_free, ((void *)0), dgram_pair_sendmmsg, dgram_pair_recvmmsg
};

c_global static const BIO_METHOD dgram_mem_method = {
  (27 | 1024), "BIO dgram mem", bwrite_conv, dgram_pair_write, bread_conv, dgram_mem_read, ((void *)0), ((void *)0),
  dgram_mem_ctrl, dgram_mem_init, dgram_pair_free, ((void *)0), dgram_pair_sendmmsg, dgram_pair_recvmmsg
};

c_fn const BIO_METHOD * BIO_s_dgram_pair(void) {
  return &dgram_pair_method;
}

c_fn const BIO_METHOD * BIO_s_dgram_mem(void) {
  return &dgram_mem_method;
}

c_struct dgram_hdr {
  size_t len;
  BIO_ADDR src_addr;
  BIO_ADDR dst_addr;
};

c_struct rbuf_map_st {
  struct bio_dgram_pair_st * self;
  struct ring_buf rbuf;
  uint32_t cap;
  CRYPTO_RWLOCK * lock;
};

c_struct bio_dgram_peer_st {
  CRYPTO_REF_COUNT ref_cnt;
  int peer_state;
  CRYPTO_RWLOCK * peerlock;
  struct rbuf_map_st map[2];
};

c_struct bio_dgram_pair_st {
  struct bio_dgram_peer_st * pair;
  struct ring_buf rbuf;
  size_t req_buf_len;
  size_t mtu;
  uint32_t cap;
  BIO_ADDR * local_addr;
  CRYPTO_RWLOCK * lock;
  unsigned int no_trunc : 1;
  unsigned int local_addr_enable : 1;
  unsigned int role : 1;
  unsigned int grows_on_write : 1;
};

c_fn static struct rbuf_map_st * dgram_rbuf_map_get_self(struct bio_dgram_pair_st * self) {
  if (self->pair->map[0].self == self)
    return &self->pair->map[0];
  return &self->pair->map[1];
}

c_fn static struct rbuf_map_st * dgram_rbuf_map_get_peer(struct bio_dgram_pair_st * self) {
  if (self->pair->map[0].self == self)
    return &self->pair->map[1];
  return &self->pair->map[0];
}

c_fn static void dgram_bio_get_self_data(struct bio_dgram_pair_st * self, struct ring_buf * * rbufptr, CRYPTO_RWLOCK * * lock) {
  struct rbuf_map_st * map;
  CRYPTO_RWLOCK * mylock;
  struct ring_buf * myrbuf;
  if ((self->pair != ((void *)0))) {
    map = dgram_rbuf_map_get_self(self);
    mylock = map->lock;
    myrbuf = &map->rbuf;
  } else {
    mylock = self->lock;
    myrbuf = &self->rbuf;
  }
  if (lock != ((void *)0))
    *lock = mylock;
  if (rbufptr != ((void *)0))
    *rbufptr = myrbuf;
}

c_fn static void dgram_bio_get_peer_data(struct bio_dgram_pair_st * self, struct ring_buf * * rbufptr, CRYPTO_RWLOCK * * lock, uint32_t * caps, struct bio_dgram_pair_st * * peer) {
  struct rbuf_map_st * map;
  CRYPTO_RWLOCK * mylock;
  struct ring_buf * myrbuf;
  struct bio_dgram_pair_st * mypeer;
  uint32_t mycaps;
  if ((self->pair != ((void *)0))) {
    map = dgram_rbuf_map_get_peer(self);
    mylock = map->lock;
    myrbuf = &map->rbuf;
    mypeer = map->self;
    mycaps = map->cap;
  } else {
    mylock = self->lock;
    myrbuf = &self->rbuf;
    mypeer = self;
    mycaps = self->cap;
  }
  if (lock != ((void *)0))
    *lock = mylock;
  if (rbufptr != ((void *)0))
    *rbufptr = myrbuf;
  if (peer != ((void *)0))
    *peer = mypeer;
  if (caps != ((void *)0))
    *caps = mycaps;
}

c_fn static int dgram_pair_init(BIO * bio) {
  struct bio_dgram_pair_st * b = CRYPTO_zalloc((sizeof((*b))), "crypto/bio/bss_dgram_pair.c", 428);
  if (b == ((void *)0))
    return 0;
  b->mtu = 1472;
  b->req_buf_len = 9 * ((sizeof(struct dgram_hdr)) + b->mtu);
  b->lock = CRYPTO_THREAD_lock_new();
  if (b->lock == ((void *)0)) {
    CRYPTO_free(b, "crypto/bio/bss_dgram_pair.c", 439);
    return 0;
  }
  bio->ptr = b;
  return 1;
}

c_fn static int dgram_mem_init(BIO * bio) {
  struct bio_dgram_pair_st * b;
  if (!dgram_pair_init(bio))
    return 0;
  b = bio->ptr;
  if (ring_buf_init(&b->rbuf, b->req_buf_len) == 0) {
    dgram_pair_free(bio);
    (ERR_new(), ERR_set_debug("crypto/bio/bss_dgram_pair.c", 459, __func__), ERR_set_error)((32), ((32 | (2 << 18L))), ((void *)0));
    return 0;
  }
  b->grows_on_write = 1;
  bio->init = 1;
  return 1;
}

c_fn static int dgram_pair_free(BIO * bio) {
  struct bio_dgram_pair_st * b;
  if (bio == ((void *)0))
    return 0;
  b = bio->ptr;
  if (!__builtin_expect(!!((b != ((void *)0)) != 0), 1))
    return 0;
  dgram_pair_ctrl_destroy_bio_pair(bio);
  ring_buf_destroy(&b->rbuf);
  BIO_ADDR_free(b->local_addr);
  CRYPTO_THREAD_lock_free(b->lock);
  CRYPTO_free(b, "crypto/bio/bss_dgram_pair.c", 486);
  return 1;
}

c_fn static int dgram_pair_ctrl_make_bio_pair(BIO * bio1, BIO * bio2) {
  struct bio_dgram_pair_st * b1;
  struct bio_dgram_pair_st * b2;
  struct bio_dgram_peer_st * pair;
  if (bio1 == ((void *)0) || bio2 == ((void *)0) || bio1 == bio2) {
    (ERR_new(), ERR_set_debug("crypto/bio/bss_dgram_pair.c", 498, __func__), ERR_set_error)((32), (125), ((void *)0));
    return 0;
  }
  if (bio1->method != &dgram_pair_method || bio2->method != &dgram_pair_method) {
    (ERR_new(), ERR_set_debug("crypto/bio/bss_dgram_pair.c", 504, __func__), ERR_set_error)(32, 125, "both BIOs must be BIO_dgram_pair");
    return 0;
  }
  b1 = bio1->ptr;
  b2 = bio2->ptr;
  if (!__builtin_expect(!!((b1 != ((void *)0) && b2 != ((void *)0)) != 0), 1)) {
    (ERR_new(), ERR_set_debug("crypto/bio/bss_dgram_pair.c", 513, __func__), ERR_set_error)((32), (120), ((void *)0));
    return 0;
  }
  if (b1->pair != ((void *)0) || b2->pair != ((void *)0)) {
    (ERR_new(), ERR_set_debug("crypto/bio/bss_dgram_pair.c", 522, __func__), ERR_set_error)(32, 123, "cannot associate a BIO_dgram_pair which is already in use");
    return 0;
  }
  if (!__builtin_expect(!!((b1->req_buf_len >= (1024) && b2->req_buf_len >= (1024)) != 0), 1)) {
    (ERR_new(), ERR_set_debug("crypto/bio/bss_dgram_pair.c", 529, __func__), ERR_set_error)((32), (120), ((void *)0));
    return 0;
  }
  pair = CRYPTO_zalloc((sizeof((*pair))), "crypto/bio/bss_dgram_pair.c", 540);
  if (pair == ((void *)0)) {
    (ERR_new(), ERR_set_debug("crypto/bio/bss_dgram_pair.c", 542, __func__), ERR_set_error)((32), (120), ((void *)0));
    return 0;
  }
  if (!CRYPTO_NEW_REF(&pair->ref_cnt, 2)) {
    CRYPTO_free(pair, "crypto/bio/bss_dgram_pair.c", 546);
    (ERR_new(), ERR_set_debug("crypto/bio/bss_dgram_pair.c", 547, __func__), ERR_set_error)((32), (120), ((void *)0));
    return 0;
  }
  pair->peerlock = CRYPTO_THREAD_lock_new();
  if (pair->peerlock == ((void *)0)) {
    CRYPTO_FREE_REF(&pair->ref_cnt);
    CRYPTO_free(pair->peerlock, "crypto/bio/bss_dgram_pair.c", 553);
    CRYPTO_free(pair, "crypto/bio/bss_dgram_pair.c", 554);
    return 0;
  }
  if (ring_buf_init(&pair->map[0].rbuf, b1->req_buf_len) == 0) {
    CRYPTO_FREE_REF(&pair->ref_cnt);
    CRYPTO_THREAD_lock_free(pair->peerlock);
    CRYPTO_free(pair, "crypto/bio/bss_dgram_pair.c", 561);
    (ERR_new(), ERR_set_debug("crypto/bio/bss_dgram_pair.c", 562, __func__), ERR_set_error)((32), (120), ((void *)0));
    return 0;
  }
  if (ring_buf_init(&pair->map[1].rbuf, b2->req_buf_len) == 0) {
    CRYPTO_FREE_REF(&pair->ref_cnt);
    CRYPTO_THREAD_lock_free(pair->peerlock);
    CRYPTO_free(pair->map[0].rbuf.start, "crypto/bio/bss_dgram_pair.c", 569);
    CRYPTO_free(pair, "crypto/bio/bss_dgram_pair.c", 570);
    (ERR_new(), ERR_set_debug("crypto/bio/bss_dgram_pair.c", 571, __func__), ERR_set_error)((32), (120), ((void *)0));
    return 0;
  }
  ring_buf_destroy(&b1->rbuf);
  ring_buf_destroy(&b2->rbuf);
  pair->map[0].lock = CRYPTO_THREAD_lock_new();
  pair->map[1].lock = CRYPTO_THREAD_lock_new();
  if (pair->map[0].lock == ((void *)0) || pair->map[1].lock == ((void *)0)) {
    CRYPTO_THREAD_lock_free(pair->map[0].lock);
    CRYPTO_THREAD_lock_free(pair->map[1].lock);
    CRYPTO_THREAD_lock_free(pair->peerlock);
    CRYPTO_FREE_REF(&pair->ref_cnt);
    CRYPTO_free(pair->map[0].rbuf.start, "crypto/bio/bss_dgram_pair.c", 583);
    CRYPTO_free(pair->map[1].rbuf.start, "crypto/bio/bss_dgram_pair.c", 584);
    CRYPTO_free(pair, "crypto/bio/bss_dgram_pair.c", 585);
    (ERR_new(), ERR_set_debug("crypto/bio/bss_dgram_pair.c", 586, __func__), ERR_set_error)((32), (120), ((void *)0));
    return 0;
  }
  pair->map[0].self = b1;
  pair->map[1].self = b2;
  pair->map[0].cap = b1->cap;
  pair->map[1].cap = b2->cap;
  ;
  b1->pair = pair;
  b2->pair = pair;
  b1->role = 0;
  b2->role = 1;
  bio1->init = 1;
  bio2->init = 1;
  return 1;
}

c_fn static int dgram_pair_ctrl_set_pcap_file(BIO * bio, void * ptr) {
  int ret = 0;
  return ret;
}

c_fn static int dgram_pair_ctrl_destroy_bio_pair(BIO * bio1) {
  struct bio_dgram_pair_st * b1 = bio1->ptr;
  int ref;
  int newval = 1;
  if (b1->pair == ((void *)0))
    return 1;
  ring_buf_destroy(&b1->rbuf);
  bio1->init = 0;
  if (ring_buf_init(&b1->rbuf, b1->req_buf_len) == 0)
    return 0;
  if (!CRYPTO_atomic_store_int(&b1->pair->peer_state, newval, b1->pair->peerlock))
    return 0;
  if (!CRYPTO_DOWN_REF(&b1->pair->ref_cnt, &ref))
    return 0;
  if (ref == 0) {
    CRYPTO_FREE_REF(&b1->pair->ref_cnt);
    CRYPTO_THREAD_lock_free(b1->pair->map[0].lock);
    CRYPTO_THREAD_lock_free(b1->pair->map[1].lock);
    CRYPTO_THREAD_lock_free(b1->pair->peerlock);
    ring_buf_destroy(&b1->pair->map[0].rbuf);
    ring_buf_destroy(&b1->pair->map[1].rbuf);
    CRYPTO_free(b1->pair, "crypto/bio/bss_dgram_pair.c", 708);
  }
  ;
  b1->pair = ((void *)0);
  return 1;
}

c_fn static int dgram_pair_ctrl_eof(BIO * bio) {
  struct bio_dgram_pair_st * b = bio->ptr;
  struct bio_dgram_pair_st * peerb = ((void *)0);
  int peer_state;
  if (!__builtin_expect(!!((b != ((void *)0)) != 0), 1))
    return -1;
  if (!bio->init)
    return 1;
  if (!(b->pair != ((void *)0)))
    return 0;
  if (!CRYPTO_atomic_load_int(&b->pair->peer_state, &peer_state, b->pair->peerlock))
    return -1;
  if (peer_state == 1)
    return 1;
  dgram_bio_get_peer_data(b, ((void *)0), ((void *)0), ((void *)0), &peerb);
  if (!__builtin_expect(!!((peerb != ((void *)0)) != 0), 1))
    return -1;
  return 0;
}

c_fn static int dgram_pair_ctrl_set_write_buf_size(BIO * bio, size_t len) {
  struct bio_dgram_pair_st * b = bio->ptr;
  if (b->pair != ((void *)0)) {
    (ERR_new(), ERR_set_debug("crypto/bio/bss_dgram_pair.c", 761, __func__), ERR_set_error)((32), (123), ((void *)0));
    return 0;
  }
  if (len < (1024))
    len = (1024);
  if (b->rbuf.start != ((void *)0)) {
    if (!ring_buf_resize(&b->rbuf, len))
      return 0;
  }
  b->req_buf_len = len;
  b->grows_on_write = 0;
  return 1;
}

c_fn static int dgram_pair_ctrl_reset(BIO * bio) {
  struct bio_dgram_pair_st * b = bio->ptr;
  ring_buf_clear(&b->rbuf);
  return 1;
}

c_fn static size_t dgram_pair_ctrl_pending(BIO * bio) {
  size_t saved_idx;
  size_t saved_count;
  struct bio_dgram_pair_st * b = bio->ptr;
  struct bio_dgram_pair_st * readb;
  struct dgram_hdr hdr;
  size_t l;
  struct ring_buf * rbufptr;
  CRYPTO_RWLOCK * lock;
  int peer_state;
  if (!bio->init)
    return 0;
  if ((b->pair != ((void *)0))) {
    if (!CRYPTO_atomic_load_int(&b->pair->peer_state, &peer_state, b->pair->peerlock))
      return 0;
    if (peer_state == 1)
      return 0;
  }
  dgram_bio_get_peer_data(b, &rbufptr, &lock, ((void *)0), &readb);
  if (CRYPTO_THREAD_write_lock(lock) == 0)
    return 0;
  saved_idx = rbufptr->idx[1];
  saved_count = rbufptr->count;
  l = dgram_pair_read_inner(rbufptr, (uint8_t *)&hdr, (sizeof((hdr))));
  rbufptr->idx[1] = saved_idx;
  rbufptr->count = saved_count;
  CRYPTO_THREAD_unlock(lock);
  if (!__builtin_expect(!!((l == 0 || l == (sizeof((hdr)))) != 0), 1))
    return 0;
  return l > 0 ? hdr.len : 0;
}

c_fn static size_t dgram_pair_ctrl_get_write_guarantee(BIO * bio) {
  size_t l;
  struct bio_dgram_pair_st * b = bio->ptr;
  struct ring_buf * rbufptr;
  CRYPTO_RWLOCK * lock;
  dgram_bio_get_peer_data(b, &rbufptr, &lock, ((void *)0), ((void *)0));
  if (CRYPTO_THREAD_read_lock(lock) == 0)
    return 0;
  l = rbufptr->len - rbufptr->count;
  if (l >= (sizeof(struct dgram_hdr)))
    l -= (sizeof(struct dgram_hdr));
  if (l < b->mtu)
    l = 0;
  CRYPTO_THREAD_unlock(lock);
  return l;
}

c_fn static int dgram_pair_ctrl_get_local_addr_cap(BIO * bio) {
  struct bio_dgram_pair_st * b = bio->ptr;
  struct bio_dgram_pair_st * readb;
  int peer_state;
  uint32_t caps;
  if (!bio->init)
    return 0;
  if ((b->pair != ((void *)0))) {
    if (!CRYPTO_atomic_load_int(&b->pair->peer_state, &peer_state, b->pair->peerlock))
      return 0;
    if (peer_state == 1)
      return 0;
  }
  dgram_bio_get_peer_data(b, ((void *)0), ((void *)0), &caps, &readb);
  return (~caps & ((1U << 0) | (1U << 3))) == 0;
}

c_fn static int dgram_pair_ctrl_get_effective_caps(BIO * bio) {
  struct bio_dgram_pair_st * b = bio->ptr;
  struct bio_dgram_pair_st * peerb;
  int peer_state;
  uint32_t caps;
  if (b->pair == ((void *)0))
    return 0;
  if (!CRYPTO_atomic_load_int(&b->pair->peer_state, &peer_state, b->pair->peerlock))
    return 0;
  if (peer_state == 1)
    return 0;
  dgram_bio_get_peer_data(b, ((void *)0), ((void *)0), &caps, &peerb);
  return caps;
}

c_fn static uint32_t dgram_pair_ctrl_get_caps(BIO * bio) {
  struct bio_dgram_pair_st * b = bio->ptr;
  return b->cap;
}

c_fn static int dgram_pair_ctrl_set_caps(BIO * bio, uint32_t caps) {
  struct bio_dgram_pair_st * b = bio->ptr;
  struct rbuf_map_st * map;
  b->cap = caps;
  if ((b->pair != ((void *)0))) {
    map = dgram_rbuf_map_get_self(b);
    map->cap = caps;
  }
  return 1;
}

c_fn static int dgram_pair_ctrl_get_local_addr_enable(BIO * bio) {
  struct bio_dgram_pair_st * b = bio->ptr;
  return b->local_addr_enable;
}

c_fn static int dgram_pair_ctrl_set_local_addr_enable(BIO * bio, int enable) {
  struct bio_dgram_pair_st * b = bio->ptr;
  if (dgram_pair_ctrl_get_local_addr_cap(bio) == 0)
    return 0;
  b->local_addr_enable = (enable != 0 ? 1 : 0);
  return 1;
}

c_fn static int dgram_pair_ctrl_get_mtu(BIO * bio) {
  struct bio_dgram_pair_st * b = bio->ptr;
  return (int)b->mtu;
}

c_fn static int dgram_pair_ctrl_set_mtu(BIO * bio, size_t mtu) {
  struct bio_dgram_pair_st * b = bio->ptr;
  struct bio_dgram_pair_st * peerb;
  int peer_state;
  b->mtu = mtu;
  if ((b->pair != ((void *)0))) {
    if (!CRYPTO_atomic_load_int(&b->pair->peer_state, &peer_state, b->pair->peerlock))
      return 0;
    if (peer_state == 0) {
      dgram_bio_get_peer_data(b, ((void *)0), ((void *)0), ((void *)0), &peerb);
      peerb->mtu = mtu;
    }
  }
  return 1;
}

c_fn static int dgram_pair_ctrl_set0_local_addr(BIO * bio, BIO_ADDR * addr) {
  struct bio_dgram_pair_st * b = bio->ptr;
  BIO_ADDR_free(b->local_addr);
  b->local_addr = addr;
  return 1;
}

c_fn static long dgram_mem_ctrl(BIO * bio, int cmd, long num, void * ptr) {
  long ret = 1;
  struct bio_dgram_pair_st * b = bio->ptr;
  if (!__builtin_expect(!!((b != ((void *)0)) != 0), 1))
    return 0;
  switch (cmd) {
  case 136:
    ret = (long)dgram_pair_ctrl_set_write_buf_size(bio, (size_t)num);
  break;
  case 137:
    ret = (long)b->req_buf_len;
  break;
  case 1:
    dgram_pair_ctrl_reset(bio);
  break;
  case 140:
    ret = (long)dgram_pair_ctrl_get_write_guarantee(bio);
  break;
  case 10:
    ret = (long)dgram_pair_ctrl_pending(bio);
  break;
  case 11:
    break;
  case 88:
    ret = (long)b->no_trunc;
  break;
  case 89:
    b->no_trunc = (num > 0);
  break;
  case 83:
    *(int *)ptr = (int)dgram_pair_ctrl_get_local_addr_enable(bio);
  break;
  case 84:
    ret = (long)dgram_pair_ctrl_set_local_addr_enable(bio, num);
  break;
  case 82:
    ret = (long)dgram_pair_ctrl_get_local_addr_cap(bio);
  break;
  case 85:
  case 86:
    ret = (long)dgram_pair_ctrl_get_caps(bio);
  break;
  case 87:
    ret = (long)dgram_pair_ctrl_set_caps(bio, (uint32_t)num);
  break;
  case 41:
    ret = (long)dgram_pair_ctrl_get_mtu(bio);
  break;
  case 42:
    ret = (long)dgram_pair_ctrl_set_mtu(bio, (uint32_t)num);
  break;
  case 94:
    ret = (long)dgram_pair_ctrl_set0_local_addr(bio, (BIO_ADDR *)ptr);
  break;
  case 2:
    ret = (long)dgram_pair_ctrl_eof(bio);
  break;
  default:
    ret = 0;
  break;
  }
  return ret;
}

c_fn static long dgram_pair_ctrl(BIO * bio, int cmd, long num, void * ptr) {
  long ret = 1;
  switch (cmd) {
  case 138:
    ret = (long)dgram_pair_ctrl_make_bio_pair(bio, (BIO *)ptr);
  break;
  case 139:
    dgram_pair_ctrl_destroy_bio_pair(bio);
  break;
  case 85:
    ret = (long)dgram_pair_ctrl_get_effective_caps(bio);
  break;
  case 95:
    ret = dgram_pair_ctrl_set_pcap_file(bio, ptr);
  break;
  default:
    ret = dgram_mem_ctrl(bio, cmd, num, ptr);
  break;
  }
  return ret;
}

c_fn int BIO_new_bio_dgram_pair(BIO * * pbio1, size_t writebuf1, BIO * * pbio2, size_t writebuf2) {
  int ret = 0;
  long r;
  BIO * bio1 = ((void *)0);
  BIO * bio2 = ((void *)0);
  if (writebuf1 > 9223372036854775807L || writebuf2 > 9223372036854775807L)
    goto err;
  bio1 = BIO_new(BIO_s_dgram_pair());
  if (bio1 == ((void *)0))
    goto err;
  bio2 = BIO_new(BIO_s_dgram_pair());
  if (bio2 == ((void *)0))
    goto err;
  if (writebuf1 > 0) {
    r = (int)BIO_ctrl(bio1, 136, (long)writebuf1, ((void *)0));
    if (r == 0)
      goto err;
  }
  if (writebuf2 > 0) {
    r = (int)BIO_ctrl(bio2, 136, (long)writebuf2, ((void *)0));
    if (r == 0)
      goto err;
  }
  r = (int)BIO_ctrl(bio1, 138, 0, bio2);
  if (r == 0)
    goto err;
  ret = 1;
  err:
  if (ret == 0) {
    BIO_free(bio1);
    bio1 = ((void *)0);
    BIO_free(bio2);
    bio2 = ((void *)0);
  }
  *pbio1 = bio1;
  *pbio2 = bio2;
  return ret;
}

c_fn static size_t dgram_pair_read_inner(struct ring_buf * rbufptr, uint8_t * buf, size_t sz) {
  size_t total_read = 0;
  while (sz > 0) {
    uint8_t * src_buf = ((void *)0);
    size_t src_len = 0;
    ring_buf_head_tail((rbufptr), 1, (&src_buf), (&src_len));
    if (src_len == 0)
      break;
    if (src_len > sz)
      src_len = sz;
    if (buf != ((void *)0))
      memcpy(buf, src_buf, src_len);
    ring_buf_push_pop((rbufptr), 1, (src_len));
    if (buf != ((void *)0))
      buf += src_len;
    total_read += src_len;
    sz -= src_len;
  }
  return total_read;
}

c_fn static ossl_ssize_t dgram_pair_read_actual(BIO * bio, char * buf, size_t sz, BIO_ADDR * local, BIO_ADDR * peer, int is_multi) {
  size_t l;
  size_t trunc = 0;
  size_t saved_idx;
  size_t saved_count;
  struct bio_dgram_pair_st * b = bio->ptr;
  struct dgram_hdr hdr;
  struct ring_buf * rbufptr;
  if (!is_multi)
    BIO_clear_flags(bio, ((1 | 2 | 4) | 8));
  if (!bio->init)
    return -120;
  if (!__builtin_expect(!!((b != ((void *)0)) != 0), 1))
    return -104;
  dgram_bio_get_peer_data(b, &rbufptr, ((void *)0), ((void *)0), ((void *)0));
  if (!__builtin_expect(!!((rbufptr->start != ((void *)0)) != 0), 1))
    return -104;
  if (sz > 0 && buf == ((void *)0))
    return -125;
  if (local != ((void *)0) && b->local_addr_enable == 0)
    return -111;
  saved_idx = rbufptr->idx[1];
  saved_count = rbufptr->count;
  l = dgram_pair_read_inner(rbufptr, (uint8_t *)&hdr, (sizeof((hdr))));
  if (l == 0) {
    if (!is_multi)
      BIO_set_flags(bio, (1 | 8));
    return -112;
  }
  if (!__builtin_expect(!!((l == (sizeof((hdr)))) != 0), 1))
    return -124;
  if (sz > hdr.len) {
    sz = hdr.len;
  } else
    if (sz < hdr.len) {
      trunc = hdr.len - sz;
      if (b->no_trunc) {
        rbufptr->idx[1] = saved_idx;
        rbufptr->count = saved_count;
        return -112;
      }
    }
  l = dgram_pair_read_inner(rbufptr, (uint8_t *)buf, sz);
  if (!__builtin_expect(!!((l == sz) != 0), 1))
    return -104;
  if (trunc > 0 && !__builtin_expect(!!((dgram_pair_read_inner(rbufptr, ((void *)0), trunc) == trunc) != 0), 1))
    return -104;
  if (local != ((void *)0))
    *local = hdr.dst_addr;
  if (peer != ((void *)0))
    *peer = hdr.src_addr;
  return (ossl_ssize_t)l;
}

c_fn static int dgram_pair_lock_both_write(struct bio_dgram_pair_st * a, struct bio_dgram_pair_st * b) {
  struct bio_dgram_pair_st * x;
  struct bio_dgram_pair_st * y;
  if ((b->pair != ((void *)0))) {
    if (CRYPTO_THREAD_write_lock(b->pair->map[0].lock) == 0)
      return 0;
    if (CRYPTO_THREAD_write_lock(b->pair->map[1].lock) == 0) {
      CRYPTO_THREAD_unlock(b->pair->map[0].lock);
      return 0;
    }
  } else {
    x = (a->role == 1) ? a : b;
    y = (a->role == 1) ? b : a;
    if (!__builtin_expect(!!((a->role != b->role) != 0), 1))
      return 0;
    if (!__builtin_expect(!!((a != b && x != y) != 0), 1))
      return 0;
    if (CRYPTO_THREAD_write_lock(x->lock) == 0)
      return 0;
    if (CRYPTO_THREAD_write_lock(y->lock) == 0) {
      CRYPTO_THREAD_unlock(x->lock);
      return 0;
    }
  }
  return 1;
}

c_fn static void dgram_pair_unlock_both(struct bio_dgram_pair_st * a, struct bio_dgram_pair_st * b) {
  if ((b->pair != ((void *)0))) {
    CRYPTO_THREAD_unlock(b->pair->map[0].lock);
    CRYPTO_THREAD_unlock(b->pair->map[1].lock);
  } else {
    CRYPTO_THREAD_unlock(a->lock);
    CRYPTO_THREAD_unlock(b->lock);
  }
}

c_fn static int dgram_pair_read(BIO * bio, char * buf, int sz_) {
  int ret;
  ossl_ssize_t l;
  struct bio_dgram_pair_st * b = bio->ptr;
  struct bio_dgram_pair_st * peerb;
  int peer_state;
  if (sz_ < 0) {
    (ERR_new(), ERR_set_debug("crypto/bio/bss_dgram_pair.c", 1371, __func__), ERR_set_error)((32), (125), ((void *)0));
    return -1;
  }
  if (b->pair == ((void *)0)) {
    (ERR_new(), ERR_set_debug("crypto/bio/bss_dgram_pair.c", 1376, __func__), ERR_set_error)((32), (120), ((void *)0));
    return -1;
  }
  if (!CRYPTO_atomic_load_int(&b->pair->peer_state, &peer_state, b->pair->peerlock))
    return -1;
  if (peer_state == 1) {
    (ERR_new(), ERR_set_debug("crypto/bio/bss_dgram_pair.c", 1384, __func__), ERR_set_error)((32), (124), ((void *)0));
    return -1;
  }
  dgram_bio_get_peer_data(b, ((void *)0), ((void *)0), ((void *)0), &peerb);
  if (dgram_pair_lock_both_write(peerb, b) == 0) {
    (ERR_new(), ERR_set_debug("crypto/bio/bss_dgram_pair.c", 1396, __func__), ERR_set_error)((32), ((272 | ((1 << 18L) | (2 << 18L)))), ((void *)0));
    return -1;
  }
  l = dgram_pair_read_actual(bio, buf, (size_t)sz_, ((void *)0), ((void *)0), 0);
  if (l < 0) {
    if (l != -112)
      (ERR_new(), ERR_set_debug("crypto/bio/bss_dgram_pair.c", 1403, __func__), ERR_set_error)((32), ((int)-l), ((void *)0));
    ret = -1;
  } else {
    ret = (int)l;
  }
  dgram_pair_unlock_both(peerb, b);
  return ret;
}

c_fn static int dgram_pair_recvmmsg(BIO * bio, BIO_MSG * msg, size_t stride, size_t num_msg, uint64_t flags, size_t * num_processed) {
  int ret;
  ossl_ssize_t l;
  BIO_MSG * m;
  size_t i;
  struct bio_dgram_pair_st * b = bio->ptr;
  struct bio_dgram_pair_st * readb;
  CRYPTO_RWLOCK * lock;
  int peer_state;
  if (num_msg == 0) {
    *num_processed = 0;
    return 1;
  }
  if (!bio->init) {
    (ERR_new(), ERR_set_debug("crypto/bio/bss_dgram_pair.c", 1433, __func__), ERR_set_error)((32), (124), ((void *)0));
    *num_processed = 0;
    return 0;
  }
  if ((b->pair != ((void *)0))) {
    if (!CRYPTO_atomic_load_int(&b->pair->peer_state, &peer_state, b->pair->peerlock)) {
      *num_processed = 0;
      return 0;
    }
    if (peer_state == 1) {
      *num_processed = 0;
      (ERR_new(), ERR_set_debug("crypto/bio/bss_dgram_pair.c", 1446, __func__), ERR_set_error)((32), (124), ((void *)0));
      return 0;
    }
  }
  dgram_bio_get_peer_data(b, ((void *)0), &lock, ((void *)0), &readb);
  if (CRYPTO_THREAD_write_lock(lock) == 0) {
    (ERR_new(), ERR_set_debug("crypto/bio/bss_dgram_pair.c", 1453, __func__), ERR_set_error)((32), ((272 | ((1 << 18L) | (2 << 18L)))), ((void *)0));
    *num_processed = 0;
    return 0;
  }
  for (i = 0; i < num_msg; ++i) {
    m = &(*(BIO_MSG *)((char *)(msg) + (i) * stride));
    l = dgram_pair_read_actual(bio, m->data, m->data_len, m->local, m->peer, 1);
    if (l < 0) {
      *num_processed = i;
      if (i > 0) {
        ret = 1;
      } else {
        (ERR_new(), ERR_set_debug("crypto/bio/bss_dgram_pair.c", 1467, __func__), ERR_set_error)((32), ((int)-l), ((void *)0));
        ret = 0;
      }
      goto out;
    }
    m->data_len = l;
    m->flags = 0;
  }
  *num_processed = i;
  ret = 1;
  out:
  CRYPTO_THREAD_unlock(lock);
  return ret;
}

c_fn static int dgram_mem_read(BIO * bio, char * buf, int sz_) {
  int ret;
  ossl_ssize_t l;
  struct bio_dgram_pair_st * b = bio->ptr;
  if (sz_ < 0) {
    (ERR_new(), ERR_set_debug("crypto/bio/bss_dgram_pair.c", 1492, __func__), ERR_set_error)((32), (125), ((void *)0));
    return -1;
  }
  if (CRYPTO_THREAD_write_lock(b->lock) == 0) {
    (ERR_new(), ERR_set_debug("crypto/bio/bss_dgram_pair.c", 1497, __func__), ERR_set_error)((32), ((272 | ((1 << 18L) | (2 << 18L)))), ((void *)0));
    return -1;
  }
  l = dgram_pair_read_actual(bio, buf, (size_t)sz_, ((void *)0), ((void *)0), 0);
  if (l < 0) {
    if (l != -112)
      (ERR_new(), ERR_set_debug("crypto/bio/bss_dgram_pair.c", 1504, __func__), ERR_set_error)((32), ((int)-l), ((void *)0));
    ret = -1;
  } else {
    ret = (int)l;
  }
  CRYPTO_THREAD_unlock(b->lock);
  return ret;
}

c_global static const size_t max_rbuf_size = (18446744073709551615UL) / 2;

c_fn static inline size_t compute_rbuf_growth(size_t target, size_t current) {
  int err = 0;
  while (current < target) {
    if (current >= max_rbuf_size)
      return 0;
    current = safe_muldiv_size_t(current, 8, 5, &err);
    if (err)
      return 0;
    if (current >= max_rbuf_size)
      current = max_rbuf_size;
  }
  return current;
}

c_fn static size_t dgram_pair_write_inner(struct bio_dgram_pair_st * b, const uint8_t * buf, size_t sz) {
  size_t total_written = 0;
  struct ring_buf * rbufptr;
  dgram_bio_get_self_data(b, &rbufptr, ((void *)0));
  while (sz > 0) {
    size_t dst_len;
    uint8_t * dst_buf;
    ring_buf_head_tail((rbufptr), 0, (&dst_buf), (&dst_len));
    if (dst_len == 0) {
      size_t new_len;
      if (!b->grows_on_write)
        break;
      new_len = compute_rbuf_growth(b->req_buf_len + sz, b->req_buf_len);
      if (new_len == 0 || !ring_buf_resize(rbufptr, new_len))
        break;
      b->req_buf_len = new_len;
    }
    if (dst_len > sz)
      dst_len = sz;
    memcpy(dst_buf, buf, dst_len);
    ring_buf_push_pop((rbufptr), 0, (dst_len));
    buf += dst_len;
    sz -= dst_len;
    total_written += dst_len;
  }
  return total_written;
}

c_fn static ossl_ssize_t dgram_pair_write_actual(BIO * bio, const char * buf, size_t sz, const BIO_ADDR * local, const BIO_ADDR * peer, int is_multi) {
  static const BIO_ADDR zero_addr;
  size_t saved_idx;
  size_t saved_count;
  struct bio_dgram_pair_st * b = bio->ptr;
  struct dgram_hdr hdr = { 0 };
  struct ring_buf * rbufptr;
  int peer_state;
  uint32_t caps;
  if (!is_multi)
    BIO_clear_flags(bio, ((1 | 2 | 4) | 8));
  if (!bio->init)
    return -120;
  if ((b->pair != ((void *)0))) {
    if (!CRYPTO_atomic_load_int(&b->pair->peer_state, &peer_state, b->pair->peerlock))
      return -120;
    if (peer_state == 1)
      return -124;
  }
  dgram_bio_get_self_data(b, &rbufptr, ((void *)0));
  if (!__builtin_expect(!!((b != ((void *)0) && rbufptr->start != ((void *)0)) != 0), 1))
    return -104;
  if (sz > 0 && buf == ((void *)0))
    return -125;
  if (local != ((void *)0) && b->local_addr_enable == 0)
    return -111;
  dgram_bio_get_peer_data(b, ((void *)0), ((void *)0), &caps, ((void *)0));
  if (peer != ((void *)0) && (caps & (1U << 1)) == 0)
    return -151;
  hdr.len = sz;
  hdr.dst_addr = (peer != ((void *)0) ? *peer : zero_addr);
  if (local == ((void *)0))
    local = b->local_addr;
  hdr.src_addr = (local != ((void *)0) ? *local : zero_addr);
  saved_idx = rbufptr->idx[0];
  saved_count = rbufptr->count;
  if (dgram_pair_write_inner(b, (const uint8_t *)&hdr, (sizeof((hdr)))) != (sizeof((hdr))) || dgram_pair_write_inner(b, (const uint8_t *)buf, sz) != sz) {
    rbufptr->idx[0] = saved_idx;
    rbufptr->count = saved_count;
    if (!is_multi)
      BIO_set_flags(bio, (2 | 8));
    return -112;
  }
  return sz;
}

c_fn static int dgram_pair_write(BIO * bio, const char * buf, int sz_) {
  int ret;
  ossl_ssize_t l;
  struct bio_dgram_pair_st * b = bio->ptr;
  CRYPTO_RWLOCK * lock;
  if (sz_ < 0) {
    (ERR_new(), ERR_set_debug("crypto/bio/bss_dgram_pair.c", 1760, __func__), ERR_set_error)((32), (125), ((void *)0));
    return -1;
  }
  dgram_bio_get_self_data(b, ((void *)0), &lock);
  if (CRYPTO_THREAD_write_lock(lock) == 0) {
    (ERR_new(), ERR_set_debug("crypto/bio/bss_dgram_pair.c", 1767, __func__), ERR_set_error)((32), ((272 | ((1 << 18L) | (2 << 18L)))), ((void *)0));
    return -1;
  }
  l = dgram_pair_write_actual(bio, buf, (size_t)sz_, ((void *)0), ((void *)0), 0);
  if (l < 0) {
    (ERR_new(), ERR_set_debug("crypto/bio/bss_dgram_pair.c", 1773, __func__), ERR_set_error)((32), ((int)-l), ((void *)0));
    ret = -1;
  } else {
    ret = (int)l;
  }
  CRYPTO_THREAD_unlock(lock);
  return ret;
}

c_fn static int dgram_pair_sendmmsg(BIO * bio, BIO_MSG * msg, size_t stride, size_t num_msg, uint64_t flags, size_t * num_processed) {
  ossl_ssize_t l;
  BIO_MSG * m;
  size_t i;
  struct bio_dgram_pair_st * b = bio->ptr;
  int ret = 0;
  CRYPTO_RWLOCK * lock;
  if (num_msg == 0) {
    *num_processed = 0;
    return 1;
  }
  dgram_bio_get_self_data(b, ((void *)0), &lock);
  if (CRYPTO_THREAD_write_lock(lock) == 0) {
    (ERR_new(), ERR_set_debug("crypto/bio/bss_dgram_pair.c", 1803, __func__), ERR_set_error)((32), ((272 | ((1 << 18L) | (2 << 18L)))), ((void *)0));
    *num_processed = 0;
    return 0;
  }
  for (i = 0; i < num_msg; ++i) {
    m = &(*(BIO_MSG *)((char *)(msg) + (i) * stride));
    l = dgram_pair_write_actual(bio, m->data, m->data_len, m->local, m->peer, 1);
    if (l < 0) {
      *num_processed = i;
      if (i > 0) {
        ret = 1;
      } else {
        (ERR_new(), ERR_set_debug("crypto/bio/bss_dgram_pair.c", 1817, __func__), ERR_set_error)((32), ((int)-l), ((void *)0));
      }
      goto out;
    }
    m->flags = 0;
  }
  *num_processed = i;
  ret = 1;
  out:
  CRYPTO_THREAD_unlock(lock);
  return ret;
}

c_tu_end sourceTU

end OpenSSL.CryptoBio.BssDgramPair
