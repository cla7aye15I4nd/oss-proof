import C99.DSL

set_option maxRecDepth 2000000
set_option maxHeartbeats 0

namespace Ngtcp2.Dcidtr

open C99

c_tu_begin sourceTU "lib/ngtcp2_dcidtr.c"


c_typedef unsigned long size_t;

c_typedef unsigned char __uint8_t;

c_typedef unsigned short __uint16_t;

c_typedef unsigned int __uint32_t;

c_typedef unsigned long __uint64_t;

c_typedef unsigned int __socklen_t;

c_typedef __uint8_t uint8_t;

c_typedef __uint16_t uint16_t;

c_typedef __uint32_t uint32_t;

c_typedef __uint64_t uint64_t;

c_typedef __socklen_t socklen_t;

c_typedef unsigned short sa_family_t;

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

c_struct sockaddr_in {
  sa_family_t sin_family;
  in_port_t sin_port;
  struct in_addr sin_addr;
  unsigned char sin_zero[8];
};

c_struct sockaddr_in6 {
  sa_family_t sin6_family;
  in_port_t sin6_port;
  uint32_t sin6_flowinfo;
  struct in6_addr sin6_addr;
  uint32_t sin6_scope_id;
};

c_typedef void * (*ngtcp2_malloc)(size_t, void *);

c_typedef void (*ngtcp2_free)(void *, void *);

c_typedef void * (*ngtcp2_calloc)(size_t, size_t, void *);

c_typedef void * (*ngtcp2_realloc)(void *, size_t, void *);

c_struct ngtcp2_mem {
  void * user_data;
  ngtcp2_malloc malloc;
  ngtcp2_free free;
  ngtcp2_calloc calloc;
  ngtcp2_realloc realloc;
};

c_typedef struct ngtcp2_mem ngtcp2_mem;

c_typedef uint64_t ngtcp2_tstamp;

c_typedef uint64_t ngtcp2_duration;

c_struct ngtcp2_cid {
  size_t datalen;
  uint8_t data[20];
};

c_typedef struct ngtcp2_cid ngtcp2_cid;

c_proto int ngtcp2_cid_eq(const ngtcp2_cid * a, const ngtcp2_cid * b);

c_struct ngtcp2_stateless_reset_token {
  uint8_t data[16];
};

c_typedef struct ngtcp2_stateless_reset_token ngtcp2_stateless_reset_token;

c_typedef struct sockaddr ngtcp2_sockaddr;

c_typedef struct sockaddr_in ngtcp2_sockaddr_in;

c_typedef struct sockaddr_in6 ngtcp2_sockaddr_in6;

c_typedef socklen_t ngtcp2_socklen;

c_union ngtcp2_sockaddr_union {
  ngtcp2_sockaddr sa;
  ngtcp2_sockaddr_in in;
  ngtcp2_sockaddr_in6 in6;
};

c_typedef union ngtcp2_sockaddr_union ngtcp2_sockaddr_union;

c_struct ngtcp2_addr {
  ngtcp2_sockaddr * addr;
  ngtcp2_socklen addrlen;
};

c_typedef struct ngtcp2_addr ngtcp2_addr;

c_struct ngtcp2_path {
  ngtcp2_addr local;
  ngtcp2_addr remote;
  void * user_data;
};

c_typedef struct ngtcp2_path ngtcp2_path;

c_struct ngtcp2_path_storage {
  ngtcp2_path path;
  ngtcp2_sockaddr_union local_addrbuf;
  ngtcp2_sockaddr_union remote_addrbuf;
};

c_typedef struct ngtcp2_path_storage ngtcp2_path_storage;

c_struct ngtcp2_cid_token2 {
  uint64_t seq;
  ngtcp2_cid cid;
  ngtcp2_path_storage ps;
  ngtcp2_stateless_reset_token token;
  uint8_t token_present;
};

c_typedef struct ngtcp2_cid_token2 ngtcp2_cid_token2;

c_struct ngtcp2_cid_token3 {
  uint64_t seq;
  ngtcp2_cid cid;
  ngtcp2_stateless_reset_token token;
  uint8_t token_present;
};

c_typedef struct ngtcp2_cid_token3 ngtcp2_cid_token3;

c_proto int ngtcp2_path_eq(const ngtcp2_path * a, const ngtcp2_path * b);

c_struct ngtcp2_dcid {
  uint64_t seq;
  ngtcp2_cid cid;
  ngtcp2_path_storage ps;
  ngtcp2_tstamp retired_ts;
  ngtcp2_tstamp bound_ts;
  uint64_t bytes_sent;
  uint64_t bytes_recv;
  size_t max_udp_payload_size;
  uint64_t scid_seq;
  uint8_t flags;
  ngtcp2_stateless_reset_token token;
};

c_typedef struct ngtcp2_dcid ngtcp2_dcid;

c_proto void ngtcp2_cid_zero(ngtcp2_cid * cid);

c_proto void ngtcp2_dcid_init(ngtcp2_dcid * dcid, uint64_t seq, const ngtcp2_cid * cid, const ngtcp2_stateless_reset_token * token);

c_proto void ngtcp2_dcid_set_path(ngtcp2_dcid * dcid, const ngtcp2_path * path);

c_proto void ngtcp2_dcid_copy(ngtcp2_dcid * dest, const ngtcp2_dcid * src);

c_proto void ngtcp2_dcid_copy_cid_token(ngtcp2_dcid * dest, const ngtcp2_dcid * src);

c_proto int ngtcp2_dcid_verify_stateless_reset_token(const ngtcp2_dcid * dcid, const ngtcp2_path * path, const ngtcp2_stateless_reset_token * token);

c_proto void ngtcp2_cid_token2_from_dcid(ngtcp2_cid_token2 * dest, const ngtcp2_dcid * src);

c_struct ngtcp2_ringbuf {
  uint8_t * buf;
  const ngtcp2_mem * mem;
  size_t mask;
  size_t size;
  size_t first;
  size_t len;
};

c_typedef struct ngtcp2_ringbuf ngtcp2_ringbuf;

c_proto void ngtcp2_ringbuf_buf_init(ngtcp2_ringbuf * rb, size_t nmemb, size_t size, uint8_t * buf, const ngtcp2_mem * mem);

c_proto void * ngtcp2_ringbuf_push_back(ngtcp2_ringbuf * rb);

c_proto void ngtcp2_ringbuf_pop_front(ngtcp2_ringbuf * rb);

c_proto void ngtcp2_ringbuf_pop_back(ngtcp2_ringbuf * rb);

c_proto void ngtcp2_ringbuf_resize(ngtcp2_ringbuf * rb, size_t len);

c_proto void * ngtcp2_ringbuf_get(const ngtcp2_ringbuf * rb, size_t offset);

c_fn static inline size_t ngtcp2_ringbuf_len(const ngtcp2_ringbuf * rb) {
  return rb->len;
}

c_proto int ngtcp2_ringbuf_full(const ngtcp2_ringbuf * rb);

c_struct ngtcp2_static_ringbuf_dcid_bound {
  ngtcp2_ringbuf rb;
  uint8_t buf[832];
};

c_typedef struct ngtcp2_static_ringbuf_dcid_bound ngtcp2_static_ringbuf_dcid_bound;

c_fn static inline void ngtcp2_static_ringbuf_dcid_bound_init(ngtcp2_static_ringbuf_dcid_bound * srb) {
  ngtcp2_ringbuf_buf_init(&srb->rb, (4), ((sizeof(ngtcp2_dcid))), srb->buf, ((void *)0));
}

c_struct ngtcp2_static_ringbuf_dcid_unused {
  ngtcp2_ringbuf rb;
  uint8_t buf[1664];
};

c_typedef struct ngtcp2_static_ringbuf_dcid_unused ngtcp2_static_ringbuf_dcid_unused;

c_fn static inline void ngtcp2_static_ringbuf_dcid_unused_init(ngtcp2_static_ringbuf_dcid_unused * srb) {
  ngtcp2_ringbuf_buf_init(&srb->rb, (8), ((sizeof(ngtcp2_dcid))), srb->buf, ((void *)0));
}

c_struct ngtcp2_static_ringbuf_dcid_retired {
  ngtcp2_ringbuf rb;
  uint8_t buf[416];
};

c_typedef struct ngtcp2_static_ringbuf_dcid_retired ngtcp2_static_ringbuf_dcid_retired;

c_fn static inline void ngtcp2_static_ringbuf_dcid_retired_init(ngtcp2_static_ringbuf_dcid_retired * srb) {
  ngtcp2_ringbuf_buf_init(&srb->rb, (2), ((sizeof(ngtcp2_dcid))), srb->buf, ((void *)0));
}

c_struct ngtcp2_dcidtr {
  ngtcp2_static_ringbuf_dcid_unused unused;
  ngtcp2_static_ringbuf_dcid_bound bound;
  ngtcp2_static_ringbuf_dcid_retired retired;
  struct {
    uint64_t seqs[16];
    size_t len;
  } retire_unacked;
  struct {
    ngtcp2_cid_token3 cid_tokens[8];
    size_t len;
  } active;
};

c_typedef struct ngtcp2_dcidtr ngtcp2_dcidtr;

c_typedef int (*ngtcp2_dcidtr_cb)(ngtcp2_dcid *, void *);

c_proto void ngtcp2_dcidtr_init(ngtcp2_dcidtr * dtr);

c_proto int ngtcp2_dcidtr_track_retired_seq(ngtcp2_dcidtr * dtr, uint64_t seq);

c_proto void ngtcp2_dcidtr_untrack_retired_seq(ngtcp2_dcidtr * dtr, uint64_t seq);

c_proto int ngtcp2_dcidtr_check_retired_seq_tracked(const ngtcp2_dcidtr * dtr, uint64_t seq);

c_proto ngtcp2_dcid * ngtcp2_dcidtr_find_bound_dcid(const ngtcp2_dcidtr * dtr, const ngtcp2_path * path);

c_proto ngtcp2_dcid * ngtcp2_dcidtr_bind_zerolen_dcid(ngtcp2_dcidtr * dtr, const ngtcp2_path * path);

c_proto int ngtcp2_dcidtr_bind_dcid(ngtcp2_dcidtr * dtr, ngtcp2_dcid * * pdest, const ngtcp2_path * path, ngtcp2_tstamp ts, ngtcp2_dcidtr_cb on_retire, void * user_data);

c_proto int ngtcp2_dcidtr_verify_stateless_reset(const ngtcp2_dcidtr * dtr, const ngtcp2_path * path, const ngtcp2_stateless_reset_token * token);

c_proto int ngtcp2_dcidtr_verify_cid_uniqueness(const ngtcp2_dcidtr * dtr, const ngtcp2_cid * cid);

c_proto int ngtcp2_dcidtr_retire_unused_or_bound_dcid_prior_to(ngtcp2_dcidtr * dtr, uint64_t seq, ngtcp2_dcidtr_cb on_retire, void * user_data);

c_proto int ngtcp2_dcidtr_retire_active_dcid(ngtcp2_dcidtr * dtr, const ngtcp2_dcid * dcid, ngtcp2_tstamp ts, ngtcp2_dcidtr_cb on_deactivate, void * user_data);

c_proto int ngtcp2_dcidtr_retire_stale_bound_dcid(ngtcp2_dcidtr * dtr, ngtcp2_duration timeout, ngtcp2_tstamp ts, ngtcp2_dcidtr_cb on_retire, void * user_data);

c_proto int ngtcp2_dcidtr_remove_stale_retired_dcid(ngtcp2_dcidtr * dtr, ngtcp2_duration timeout, ngtcp2_tstamp ts, ngtcp2_dcidtr_cb on_deactivate, void * user_data);

c_proto void ngtcp2_dcidtr_clear_retired_dcid(ngtcp2_dcidtr * dtr);

c_proto int ngtcp2_dcidtr_pop_bound_dcid(ngtcp2_dcidtr * dtr, ngtcp2_dcid * dest, const ngtcp2_path * path);

c_proto int ngtcp2_dcidtr_push_bound_dcid(ngtcp2_dcidtr * dtr, const ngtcp2_dcid * dcid, ngtcp2_tstamp ts, ngtcp2_dcidtr_cb on_retire, void * user_data);

c_proto ngtcp2_tstamp ngtcp2_dcidtr_earliest_bound_ts(const ngtcp2_dcidtr * dtr);

c_proto ngtcp2_tstamp ngtcp2_dcidtr_earliest_retired_ts(const ngtcp2_dcidtr * dtr);

c_proto void ngtcp2_dcidtr_push_unused(ngtcp2_dcidtr * dtr, uint64_t seq, const ngtcp2_cid * cid, const ngtcp2_stateless_reset_token * token);

c_proto void ngtcp2_dcidtr_pop_unused_cid_token(ngtcp2_dcidtr * dtr, ngtcp2_dcid * dcid);

c_proto void ngtcp2_dcidtr_pop_unused(ngtcp2_dcidtr * dtr, ngtcp2_dcid * dcid);

c_proto int ngtcp2_dcidtr_check_path_retired(const ngtcp2_dcidtr * dtr, const ngtcp2_path * path);

c_proto size_t ngtcp2_dcidtr_unused_len(const ngtcp2_dcidtr * dtr);

c_proto size_t ngtcp2_dcidtr_bound_len(const ngtcp2_dcidtr * dtr);

c_proto size_t ngtcp2_dcidtr_activated_bound_len(const ngtcp2_dcidtr * dtr);

c_proto size_t ngtcp2_dcidtr_get_activated_bound_dcid(const ngtcp2_dcidtr * dtr, ngtcp2_cid_token2 * dest);

c_proto size_t ngtcp2_dcidtr_retired_len(const ngtcp2_dcidtr * dtr);

c_proto size_t ngtcp2_dcidtr_unused_or_bound_len(const ngtcp2_dcidtr * dtr);

c_proto int ngtcp2_dcidtr_unused_full(const ngtcp2_dcidtr * dtr);

c_proto int ngtcp2_dcidtr_unused_empty(const ngtcp2_dcidtr * dtr);

c_proto int ngtcp2_dcidtr_bound_full(const ngtcp2_dcidtr * dtr);

c_proto void ngtcp2_dcidtr_track_active_cid_token(ngtcp2_dcidtr * dtr, const ngtcp2_dcid * dcid);

c_proto void ngtcp2_dcidtr_untrack_active_cid_token(ngtcp2_dcidtr * dtr, uint64_t seq);

c_proto size_t ngtcp2_dcidtr_tracked_active_cid_token_len(const ngtcp2_dcidtr * dtr);

c_proto size_t ngtcp2_dcidtr_get_tracked_active_cid_token(const ngtcp2_dcidtr * dtr, ngtcp2_cid_token3 * dest);

c_pp "extern void __assert_fail(const char *, const char *, unsigned int, const char *) __attribute__((nothrow, noreturn));"
c_proto extern void __assert_fail(const char * __assertion, const char * __file, unsigned int __line, const char * __function);

c_pp "extern void * memcpy(void *restrict, const void *restrict, size_t) __attribute__((nothrow, nonnull(1, 2)));"
c_proto extern void * memcpy(void * __dest, const void * __src, size_t __n);

c_fn static inline int ngtcp2_tstamp_elapsed(ngtcp2_tstamp base, ngtcp2_duration d, ngtcp2_tstamp ts) {
  return base != (18446744073709551615UL) && base < (18446744073709551615UL) - d && base + d <= ts;
}

c_fn static inline int ngtcp2_tstamp_not_elapsed(ngtcp2_tstamp base, ngtcp2_duration d, ngtcp2_tstamp ts) {
  return base != (18446744073709551615UL) && (base >= (18446744073709551615UL) - d || base + d > ts);
}

c_fn static inline long long ngtcp2_max_long_long_int(long long a, long long b) {
  return a < b ? b : a;
}

c_fn static inline long ngtcp2_max_long_int(long a, long b) {
  return a < b ? b : a;
}

c_fn static inline int ngtcp2_max_int(int a, int b) {
  return a < b ? b : a;
}

c_fn static inline short ngtcp2_max_short_int(short a, short b) {
  return a < b ? b : a;
}

c_fn static inline signed char ngtcp2_max_signed_char(signed char a, signed char b) {
  return a < b ? b : a;
}

c_fn static inline char ngtcp2_max_char(char a, char b) {
  return a < b ? b : a;
}

c_fn static inline unsigned long long ngtcp2_max_unsigned_long_long_int(unsigned long long a, unsigned long long b) {
  return a < b ? b : a;
}

c_fn static inline unsigned long ngtcp2_max_unsigned_long_int(unsigned long a, unsigned long b) {
  return a < b ? b : a;
}

c_fn static inline unsigned int ngtcp2_max_unsigned_int(unsigned int a, unsigned int b) {
  return a < b ? b : a;
}

c_fn static inline unsigned short ngtcp2_max_unsigned_short_int(unsigned short a, unsigned short b) {
  return a < b ? b : a;
}

c_fn static inline unsigned char ngtcp2_max_unsigned_char(unsigned char a, unsigned char b) {
  return a < b ? b : a;
}

c_fn static inline long long ngtcp2_min_long_long_int(long long a, long long b) {
  return a < b ? a : b;
}

c_fn static inline long ngtcp2_min_long_int(long a, long b) {
  return a < b ? a : b;
}

c_fn static inline int ngtcp2_min_int(int a, int b) {
  return a < b ? a : b;
}

c_fn static inline short ngtcp2_min_short_int(short a, short b) {
  return a < b ? a : b;
}

c_fn static inline signed char ngtcp2_min_signed_char(signed char a, signed char b) {
  return a < b ? a : b;
}

c_fn static inline char ngtcp2_min_char(char a, char b) {
  return a < b ? a : b;
}

c_fn static inline unsigned long long ngtcp2_min_unsigned_long_long_int(unsigned long long a, unsigned long long b) {
  return a < b ? a : b;
}

c_fn static inline unsigned long ngtcp2_min_unsigned_long_int(unsigned long a, unsigned long b) {
  return a < b ? a : b;
}

c_fn static inline unsigned int ngtcp2_min_unsigned_int(unsigned int a, unsigned int b) {
  return a < b ? a : b;
}

c_fn static inline unsigned short ngtcp2_min_unsigned_short_int(unsigned short a, unsigned short b) {
  return a < b ? a : b;
}

c_fn static inline unsigned char ngtcp2_min_unsigned_char(unsigned char a, unsigned char b) {
  return a < b ? a : b;
}

c_fn void ngtcp2_dcidtr_init(ngtcp2_dcidtr * dtr) {
  ngtcp2_static_ringbuf_dcid_unused_init(&dtr->unused);
  ngtcp2_static_ringbuf_dcid_bound_init(&dtr->bound);
  ngtcp2_static_ringbuf_dcid_retired_init(&dtr->retired);
  dtr->retire_unacked.len = 0;
  dtr->active.len = 0;
}

c_fn int ngtcp2_dcidtr_track_retired_seq(ngtcp2_dcidtr * dtr, uint64_t seq) {
  if (dtr->retire_unacked.len >= ((sizeof((dtr->retire_unacked.seqs))) / (sizeof((dtr->retire_unacked.seqs[0]))))) {
    return -210;
  }
  dtr->retire_unacked.seqs[dtr->retire_unacked.len++] = seq;
  return 0;
}

c_fn void ngtcp2_dcidtr_untrack_retired_seq(ngtcp2_dcidtr * dtr, uint64_t seq) {
  size_t i;
  for (i = 0; i < dtr->retire_unacked.len; ++i) {
    if (dtr->retire_unacked.seqs[i] != seq) {
      continue;
    }
    if (i != dtr->retire_unacked.len - 1) {
      dtr->retire_unacked.seqs[i] = dtr->retire_unacked.seqs[dtr->retire_unacked.len - 1];
    }
    .-dtr->retire_unacked.len;
    return;
  }
}

c_fn int ngtcp2_dcidtr_check_retired_seq_tracked(const ngtcp2_dcidtr * dtr, uint64_t seq) {
  size_t i;
  for (i = 0; i < dtr->retire_unacked.len; ++i) {
    if (dtr->retire_unacked.seqs[i] == seq) {
      return 1;
    }
  }
  return 0;
}

c_fn static int dcidtr_on_retire(ngtcp2_dcidtr * dtr, ngtcp2_dcid * dcid, ngtcp2_dcidtr_cb on_retire, void * user_data) {
  int rv;
  if (ngtcp2_dcidtr_check_retired_seq_tracked(dtr, dcid->seq)) {
    return 0;
  }
  rv = ngtcp2_dcidtr_track_retired_seq(dtr, dcid->seq);
  if (rv != 0) {
    return rv;
  }
  if (!on_retire) {
    return 0;
  }
  return on_retire(dcid, user_data);
}

c_fn ngtcp2_dcid * ngtcp2_dcidtr_find_bound_dcid(const ngtcp2_dcidtr * dtr, const ngtcp2_path * path) {
  ngtcp2_dcid * dcid;
  const ngtcp2_ringbuf * rb = &dtr->bound.rb;
  size_t i;
  size_t len = ngtcp2_ringbuf_len(rb);
  for (i = 0; i < len; ++i) {
    dcid = ngtcp2_ringbuf_get(rb, i);
    if (ngtcp2_path_eq(&dcid->ps.path, path)) {
      return dcid;
    }
  }
  return ((void *)0);
}

c_fn ngtcp2_dcid * ngtcp2_dcidtr_bind_zerolen_dcid(ngtcp2_dcidtr * dtr, const ngtcp2_path * path) {
  ngtcp2_dcid * dcid = ngtcp2_ringbuf_push_back(&dtr->bound.rb);
  ngtcp2_cid cid;
  ngtcp2_cid_zero(&cid);
  ngtcp2_dcid_init(dcid, 0, &cid, ((void *)0));
  ngtcp2_dcid_set_path(dcid, path);
  return dcid;
}

c_fn int ngtcp2_dcidtr_bind_dcid(ngtcp2_dcidtr * dtr, ngtcp2_dcid * * pdest, const ngtcp2_path * path, ngtcp2_tstamp ts, ngtcp2_dcidtr_cb on_retire, void * user_data) {
  const ngtcp2_dcid * src;
  ngtcp2_dcid * dest;
  int rv;
  if (ngtcp2_ringbuf_full(&dtr->bound.rb)) {
    rv = dcidtr_on_retire(dtr, ngtcp2_ringbuf_get(&dtr->bound.rb, 0), on_retire, user_data);
    if (rv != 0) {
      return rv;
    }
  }
  src = ngtcp2_ringbuf_get(&dtr->unused.rb, 0);
  dest = ngtcp2_ringbuf_push_back(&dtr->bound.rb);
  ngtcp2_dcid_copy(dest, src);
  dest->bound_ts = ts;
  ngtcp2_dcid_set_path(dest, path);
  ngtcp2_ringbuf_pop_front(&dtr->unused.rb);
  *pdest = dest;
  return 0;
}

c_fn int ngtcp2_dcidtr_verify_stateless_reset(const ngtcp2_dcidtr * dtr, const ngtcp2_path * path, const ngtcp2_stateless_reset_token * token) {
  const ngtcp2_dcid * dcid;
  const ngtcp2_ringbuf * rb = &dtr->bound.rb;
  size_t i;
  size_t len = ngtcp2_ringbuf_len(rb);
  for (i = 0; i < len; ++i) {
    dcid = ngtcp2_ringbuf_get(rb, i);
    if (ngtcp2_dcid_verify_stateless_reset_token(dcid, path, token) == 0) {
      return 0;
    }
  }
  return -201;
}

c_fn static int verify_cid_uniqueness(const ngtcp2_ringbuf * rb, const ngtcp2_cid * cid) {
  const ngtcp2_dcid * dcid;
  size_t i;
  size_t len = ngtcp2_ringbuf_len(rb);
  for (i = 0; i < len; ++i) {
    dcid = ngtcp2_ringbuf_get(rb, i);
    if (ngtcp2_cid_eq(&dcid->cid, cid)) {
      return -203;
    }
  }
  return 0;
}

c_fn int ngtcp2_dcidtr_verify_cid_uniqueness(const ngtcp2_dcidtr * dtr, const ngtcp2_cid * cid) {
  int rv;
  rv = verify_cid_uniqueness(&dtr->bound.rb, cid);
  if (rv != 0) {
    return rv;
  }
  return verify_cid_uniqueness(&dtr->unused.rb, cid);
}

c_fn static void remove_dcid_at(ngtcp2_ringbuf * rb, size_t at) {
  const ngtcp2_dcid * src;
  ngtcp2_dcid * dest;
  if (at == 0) {
    ngtcp2_ringbuf_pop_front(rb);
    return;
  }
  if (at == ngtcp2_ringbuf_len(rb) - 1) {
    ngtcp2_ringbuf_pop_back(rb);
    return;
  }
  src = ngtcp2_ringbuf_get(rb, ngtcp2_ringbuf_len(rb) - 1);
  dest = ngtcp2_ringbuf_get(rb, at);
  ngtcp2_dcid_copy(dest, src);
  ngtcp2_ringbuf_pop_back(rb);
}

c_fn static int dcidtr_retire_dcid_prior_to(ngtcp2_dcidtr * dtr, ngtcp2_ringbuf * rb, uint64_t seq, ngtcp2_dcidtr_cb on_retire, void * user_data) {
  size_t i;
  ngtcp2_dcid * dcid;
  int rv;
  for (i = 0; i < ngtcp2_ringbuf_len(rb); ) {
    dcid = ngtcp2_ringbuf_get(rb, i);
    if (dcid->seq >= seq) {
      ++i;
      continue;
    }
    rv = dcidtr_on_retire(dtr, dcid, on_retire, user_data);
    if (rv != 0) {
      return rv;
    }
    remove_dcid_at(rb, i);
  }
  return 0;
}

c_fn int ngtcp2_dcidtr_retire_unused_or_bound_dcid_prior_to(ngtcp2_dcidtr * dtr, uint64_t seq, ngtcp2_dcidtr_cb on_retire, void * user_data) {
  int rv;
  rv = dcidtr_retire_dcid_prior_to(dtr, &dtr->bound.rb, seq, on_retire, user_data);
  if (rv != 0) {
    return rv;
  }
  return dcidtr_retire_dcid_prior_to(dtr, &dtr->unused.rb, seq, on_retire, user_data);
}

c_fn int ngtcp2_dcidtr_retire_active_dcid(ngtcp2_dcidtr * dtr, const ngtcp2_dcid * dcid, ngtcp2_tstamp ts, ngtcp2_dcidtr_cb on_deactivate, void * user_data) {
  ngtcp2_ringbuf * rb = &dtr->retired.rb;
  ngtcp2_dcid * stale_dcid;
  ngtcp2_dcid * dest;
  int rv;
  ((void)(sizeof(((dcid->cid.datalen) ? 1 : 0))), __c_stmt_expr({ if (dcid->cid.datalen) { } else __assert_fail("dcid->cid.datalen", __FILE__, 277, __PRETTY_FUNCTION__); }));
  if (ngtcp2_ringbuf_full(rb)) {
    stale_dcid = ngtcp2_ringbuf_get(rb, 0);
    rv = on_deactivate(stale_dcid, user_data);
    if (rv != 0) {
      return rv;
    }
  }
  dest = ngtcp2_ringbuf_push_back(rb);
  ngtcp2_dcid_copy(dest, dcid);
  dest->retired_ts = ts;
  return dcidtr_on_retire(dtr, dest, ((void *)0), ((void *)0));
}

c_fn int ngtcp2_dcidtr_remove_stale_retired_dcid(ngtcp2_dcidtr * dtr, ngtcp2_duration timeout, ngtcp2_tstamp ts, ngtcp2_dcidtr_cb on_deactivate, void * user_data) {
  ngtcp2_ringbuf * rb = &dtr->retired.rb;
  ngtcp2_dcid * dcid;
  int rv;
  for (; ngtcp2_ringbuf_len(rb); ) {
    dcid = ngtcp2_ringbuf_get(rb, 0);
    if (ngtcp2_tstamp_not_elapsed(dcid->retired_ts, timeout, ts)) {
      break;
    }
    rv = on_deactivate(dcid, user_data);
    if (rv != 0) {
      return rv;
    }
    ngtcp2_ringbuf_pop_front(rb);
  }
  return 0;
}

c_fn void ngtcp2_dcidtr_clear_retired_dcid(ngtcp2_dcidtr * dtr) {
  ngtcp2_ringbuf_resize(&dtr->retired.rb, 0);
}

c_fn int ngtcp2_dcidtr_pop_bound_dcid(ngtcp2_dcidtr * dtr, ngtcp2_dcid * dest, const ngtcp2_path * path) {
  const ngtcp2_dcid * src;
  ngtcp2_ringbuf * rb = &dtr->bound.rb;
  size_t len = ngtcp2_ringbuf_len(rb);
  size_t i;
  for (i = 0; i < len; ++i) {
    src = ngtcp2_ringbuf_get(rb, i);
    if (ngtcp2_path_eq(&src->ps.path, path)) {
      ngtcp2_dcid_copy(dest, src);
      remove_dcid_at(rb, i);
      return 0;
    }
  }
  return -201;
}

c_fn int ngtcp2_dcidtr_push_bound_dcid(ngtcp2_dcidtr * dtr, const ngtcp2_dcid * dcid, ngtcp2_tstamp ts, ngtcp2_dcidtr_cb on_retire, void * user_data) {
  ngtcp2_ringbuf * rb = &dtr->bound.rb;
  ngtcp2_dcid * dest;
  int rv;
  if (ngtcp2_ringbuf_full(rb)) {
    rv = dcidtr_on_retire(dtr, ngtcp2_ringbuf_get(rb, 0), on_retire, user_data);
    if (rv != 0) {
      return rv;
    }
  }
  dest = ngtcp2_ringbuf_push_back(rb);
  ngtcp2_dcid_copy(dest, dcid);
  dest->bound_ts = ts;
  return 0;
}

c_fn int ngtcp2_dcidtr_retire_stale_bound_dcid(ngtcp2_dcidtr * dtr, ngtcp2_duration timeout, ngtcp2_tstamp ts, ngtcp2_dcidtr_cb on_retire, void * user_data) {
  ngtcp2_ringbuf * rb = &dtr->bound.rb;
  size_t i;
  ngtcp2_dcid * dcid;
  int rv;
  for (i = 0; i < ngtcp2_ringbuf_len(rb); ) {
    dcid = ngtcp2_ringbuf_get(rb, i);
    ((void)(sizeof(((dcid->cid.datalen) ? 1 : 0))), __c_stmt_expr({ if (dcid->cid.datalen) { } else __assert_fail("dcid->cid.datalen", __FILE__, 379, __PRETTY_FUNCTION__); }));
    if (ngtcp2_tstamp_not_elapsed(dcid->bound_ts, timeout, ts)) {
      ++i;
      continue;
    }
    rv = dcidtr_on_retire(dtr, dcid, on_retire, user_data);
    if (rv != 0) {
      return rv;
    }
    remove_dcid_at(rb, i);
  }
  return 0;
}

c_fn ngtcp2_tstamp ngtcp2_dcidtr_earliest_bound_ts(const ngtcp2_dcidtr * dtr) {
  const ngtcp2_ringbuf * rb = &dtr->bound.rb;
  size_t i;
  size_t len = ngtcp2_ringbuf_len(rb);
  ngtcp2_tstamp res = (18446744073709551615UL);
  const ngtcp2_dcid * dcid;
  for (i = 0; i < len; ++i) {
    dcid = ngtcp2_ringbuf_get(rb, i);
    ((void)(sizeof(((dcid->cid.datalen) ? 1 : 0))), __c_stmt_expr({ if (dcid->cid.datalen) { } else __assert_fail("dcid->cid.datalen", __FILE__, 406, __PRETTY_FUNCTION__); }));
    ((void)(sizeof(((dcid->bound_ts != (18446744073709551615UL)) ? 1 : 0))), __c_stmt_expr({ if (dcid->bound_ts != (18446744073709551615UL)) { } else __assert_fail("dcid->bound_ts != UINT64_MAX", __FILE__, 407, __PRETTY_FUNCTION__); }));
    res = ngtcp2_min_unsigned_long_int((res), (dcid->bound_ts));
  }
  return res;
}

c_fn ngtcp2_tstamp ngtcp2_dcidtr_earliest_retired_ts(const ngtcp2_dcidtr * dtr) {
  const ngtcp2_ringbuf * rb = &dtr->retired.rb;
  const ngtcp2_dcid * dcid;
  if (ngtcp2_ringbuf_len(rb) == 0) {
    return (18446744073709551615UL);
  }
  dcid = ngtcp2_ringbuf_get(rb, 0);
  return dcid->retired_ts;
}

c_fn void ngtcp2_dcidtr_push_unused(ngtcp2_dcidtr * dtr, uint64_t seq, const ngtcp2_cid * cid, const ngtcp2_stateless_reset_token * token) {
  ngtcp2_dcid * dcid = ngtcp2_ringbuf_push_back(&dtr->unused.rb);
  ngtcp2_dcid_init(dcid, seq, cid, token);
}

c_fn void ngtcp2_dcidtr_pop_unused_cid_token(ngtcp2_dcidtr * dtr, ngtcp2_dcid * dest) {
  ngtcp2_ringbuf * rb = &dtr->unused.rb;
  const ngtcp2_dcid * src;
  ((void)(sizeof(((ngtcp2_ringbuf_len(rb)) ? 1 : 0))), __c_stmt_expr({ if (ngtcp2_ringbuf_len(rb)) { } else __assert_fail("ngtcp2_ringbuf_len(rb)", __FILE__, 440, __PRETTY_FUNCTION__); }));
  src = ngtcp2_ringbuf_get(rb, 0);
  dest->flags = 0U;
  ngtcp2_dcid_copy_cid_token(dest, src);
  ngtcp2_ringbuf_pop_front(rb);
}

c_fn void ngtcp2_dcidtr_pop_unused(ngtcp2_dcidtr * dtr, ngtcp2_dcid * dest) {
  ngtcp2_ringbuf * rb = &dtr->unused.rb;
  const ngtcp2_dcid * src;
  ((void)(sizeof(((ngtcp2_ringbuf_len(rb)) ? 1 : 0))), __c_stmt_expr({ if (ngtcp2_ringbuf_len(rb)) { } else __assert_fail("ngtcp2_ringbuf_len(rb)", __FILE__, 454, __PRETTY_FUNCTION__); }));
  src = ngtcp2_ringbuf_get(rb, 0);
  ngtcp2_dcid_copy(dest, src);
  ngtcp2_ringbuf_pop_front(rb);
}

c_fn int ngtcp2_dcidtr_check_path_retired(const ngtcp2_dcidtr * dtr, const ngtcp2_path * path) {
  const ngtcp2_ringbuf * rb = &dtr->retired.rb;
  size_t i;
  size_t len = ngtcp2_ringbuf_len(rb);
  const ngtcp2_dcid * dcid;
  for (i = 0; i < len; ++i) {
    dcid = ngtcp2_ringbuf_get(rb, i);
    if (ngtcp2_path_eq(&dcid->ps.path, path)) {
      return 1;
    }
  }
  return 0;
}

c_fn size_t ngtcp2_dcidtr_unused_len(const ngtcp2_dcidtr * dtr) {
  return ngtcp2_ringbuf_len(&dtr->unused.rb);
}

c_fn size_t ngtcp2_dcidtr_bound_len(const ngtcp2_dcidtr * dtr) {
  return ngtcp2_ringbuf_len(&dtr->bound.rb);
}

c_fn size_t ngtcp2_dcidtr_activated_bound_len(const ngtcp2_dcidtr * dtr) {
  const ngtcp2_ringbuf * rb = &dtr->bound.rb;
  const ngtcp2_dcid * dcid;
  size_t i;
  size_t len = ngtcp2_ringbuf_len(rb);
  size_t n = 0;
  for (i = 0; i < len; ++i) {
    dcid = ngtcp2_ringbuf_get(rb, i);
    if (dcid->flags & 4U) {
      ++n;
    }
  }
  return n;
}

c_fn size_t ngtcp2_dcidtr_get_activated_bound_dcid(const ngtcp2_dcidtr * dtr, ngtcp2_cid_token2 * dest) {
  const ngtcp2_ringbuf * rb = &dtr->bound.rb;
  const ngtcp2_dcid * dcid;
  ngtcp2_cid_token2 * orig = dest;
  size_t i;
  size_t len = ngtcp2_ringbuf_len(rb);
  for (i = 0; i < len; ++i) {
    dcid = ngtcp2_ringbuf_get(rb, i);
    if (dcid->flags & 4U) {
      ngtcp2_cid_token2_from_dcid(dest++, dcid);
    }
  }
  return (size_t)(dest - orig);
}

c_fn size_t ngtcp2_dcidtr_retired_len(const ngtcp2_dcidtr * dtr) {
  return ngtcp2_ringbuf_len(&dtr->retired.rb);
}

c_fn size_t ngtcp2_dcidtr_unused_or_bound_len(const ngtcp2_dcidtr * dtr) {
  return ngtcp2_ringbuf_len(&dtr->unused.rb) + ngtcp2_ringbuf_len(&dtr->bound.rb);
}

c_fn int ngtcp2_dcidtr_unused_full(const ngtcp2_dcidtr * dtr) {
  return ngtcp2_ringbuf_full(&dtr->unused.rb);
}

c_fn int ngtcp2_dcidtr_unused_empty(const ngtcp2_dcidtr * dtr) {
  return ngtcp2_ringbuf_len(&dtr->unused.rb) == 0;
}

c_fn int ngtcp2_dcidtr_bound_full(const ngtcp2_dcidtr * dtr) {
  return ngtcp2_ringbuf_full(&dtr->bound.rb);
}

c_fn static size_t dcidtr_find_active_cid_token(ngtcp2_dcidtr * dtr, uint64_t seq) {
  size_t i;
  for (i = 0; i < dtr->active.len && dtr->active.cid_tokens[i].seq != seq; ++i)
    ;
  return i;
}

c_fn void ngtcp2_dcidtr_track_active_cid_token(ngtcp2_dcidtr * dtr, const ngtcp2_dcid * dcid) {
  ngtcp2_cid_token3 * dest;
  size_t i;
  i = dcidtr_find_active_cid_token(dtr, dcid->seq);
  if (i < dtr->active.len) {
    return;
  }
  ((void)(sizeof(((dtr->active.len < 8) ? 1 : 0))), __c_stmt_expr({ if (dtr->active.len < 8) { } else __assert_fail("dtr->active.len < NGTCP2_DCIDTR_MAX_UNUSED_DCID_SIZE", __FILE__, 560, __PRETTY_FUNCTION__); }));
  dest = &dtr->active.cid_tokens[dtr->active.len++];
  dest->seq = dcid->seq;
  dest->cid = dcid->cid;
  if (dcid->flags & 2U) {
    dest->token = dcid->token;
    dest->token_present = 1;
  } else {
    dest->token_present = 0;
  }
}

c_fn void ngtcp2_dcidtr_untrack_active_cid_token(ngtcp2_dcidtr * dtr, uint64_t seq) {
  size_t i;
  i = dcidtr_find_active_cid_token(dtr, seq);
  if (i == dtr->active.len) {
    return;
  }
  .-dtr->active.len;
  if (i != dtr->active.len) {
    dtr->active.cid_tokens[i] = dtr->active.cid_tokens[dtr->active.len];
  }
}

c_fn size_t ngtcp2_dcidtr_tracked_active_cid_token_len(const ngtcp2_dcidtr * dtr) {
  return dtr->active.len;
}

c_fn size_t ngtcp2_dcidtr_get_tracked_active_cid_token(const ngtcp2_dcidtr * dtr, ngtcp2_cid_token3 * dest) {
  memcpy(dest, dtr->active.cid_tokens, dtr->active.len * (sizeof((*dest))));
  return dtr->active.len;
}

c_tu_end sourceTU

end Ngtcp2.Dcidtr
