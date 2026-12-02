import C99.DSL

set_option maxRecDepth 2000000
set_option maxHeartbeats 0

namespace Ngtcp2.FrameChain

open C99

c_tu_begin sourceTU "lib/ngtcp2_frame_chain.c"


c_typedef unsigned long size_t;

c_typedef unsigned char __uint8_t;

c_typedef unsigned int __uint32_t;

c_typedef long __int64_t;

c_typedef unsigned long __uint64_t;

c_typedef __int64_t int64_t;

c_typedef __uint8_t uint8_t;

c_typedef __uint32_t uint32_t;

c_typedef __uint64_t uint64_t;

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

c_typedef uint64_t ngtcp2_duration;

c_struct ngtcp2_cid {
  size_t datalen;
  uint8_t data[20];
};

c_typedef struct ngtcp2_cid ngtcp2_cid;

c_struct ngtcp2_vec {
  uint8_t * base;
  size_t len;
};

c_typedef struct ngtcp2_vec ngtcp2_vec;

c_struct ngtcp2_stateless_reset_token {
  uint8_t data[16];
};

c_typedef struct ngtcp2_stateless_reset_token ngtcp2_stateless_reset_token;

c_struct ngtcp2_path_challenge_data {
  uint8_t data[8];
};

c_typedef struct ngtcp2_path_challenge_data ngtcp2_path_challenge_data;

c_struct ngtcp2_frame_hd {
  uint64_t type;
};

c_typedef struct ngtcp2_frame_hd ngtcp2_frame_hd;

c_struct ngtcp2_stream {
  uint64_t type;
  uint8_t flags;
  int fin;
  int64_t stream_id;
  uint64_t offset;
  size_t datacnt;
  ngtcp2_vec * data;
};

c_typedef struct ngtcp2_stream ngtcp2_stream;

c_struct ngtcp2_ack_range {
  uint64_t gap;
  uint64_t len;
};

c_typedef struct ngtcp2_ack_range ngtcp2_ack_range;

c_struct ngtcp2_ack {
  uint64_t type;
  int64_t largest_ack;
  uint64_t ack_delay;
  ngtcp2_duration ack_delay_unscaled;
  struct {
    uint64_t ect0;
    uint64_t ect1;
    uint64_t ce;
  } ecn;
  uint64_t first_ack_range;
  size_t rangecnt;
  ngtcp2_ack_range * ranges;
};

c_typedef struct ngtcp2_ack ngtcp2_ack;

c_struct ngtcp2_padding {
  uint64_t type;
  size_t len;
};

c_typedef struct ngtcp2_padding ngtcp2_padding;

c_struct ngtcp2_reset_stream {
  uint64_t type;
  int64_t stream_id;
  uint64_t app_error_code;
  uint64_t final_size;
};

c_typedef struct ngtcp2_reset_stream ngtcp2_reset_stream;

c_struct ngtcp2_connection_close {
  uint64_t type;
  uint64_t error_code;
  uint64_t frame_type;
  size_t reasonlen;
  uint8_t * reason;
};

c_typedef struct ngtcp2_connection_close ngtcp2_connection_close;

c_struct ngtcp2_max_data {
  uint64_t type;
  uint64_t max_data;
};

c_typedef struct ngtcp2_max_data ngtcp2_max_data;

c_struct ngtcp2_max_stream_data {
  uint64_t type;
  int64_t stream_id;
  uint64_t max_stream_data;
};

c_typedef struct ngtcp2_max_stream_data ngtcp2_max_stream_data;

c_struct ngtcp2_max_streams {
  uint64_t type;
  uint64_t max_streams;
};

c_typedef struct ngtcp2_max_streams ngtcp2_max_streams;

c_struct ngtcp2_ping {
  uint64_t type;
};

c_typedef struct ngtcp2_ping ngtcp2_ping;

c_struct ngtcp2_data_blocked {
  uint64_t type;
  uint64_t max_data;
};

c_typedef struct ngtcp2_data_blocked ngtcp2_data_blocked;

c_struct ngtcp2_stream_data_blocked {
  uint64_t type;
  int64_t stream_id;
  uint64_t max_stream_data;
};

c_typedef struct ngtcp2_stream_data_blocked ngtcp2_stream_data_blocked;

c_struct ngtcp2_streams_blocked {
  uint64_t type;
  uint64_t max_streams;
};

c_typedef struct ngtcp2_streams_blocked ngtcp2_streams_blocked;

c_struct ngtcp2_new_connection_id {
  uint64_t type;
  uint64_t seq;
  uint64_t retire_prior_to;
  ngtcp2_cid cid;
  ngtcp2_stateless_reset_token token;
};

c_typedef struct ngtcp2_new_connection_id ngtcp2_new_connection_id;

c_struct ngtcp2_stop_sending {
  uint64_t type;
  int64_t stream_id;
  uint64_t app_error_code;
};

c_typedef struct ngtcp2_stop_sending ngtcp2_stop_sending;

c_struct ngtcp2_path_challenge {
  uint64_t type;
  ngtcp2_path_challenge_data data;
};

c_typedef struct ngtcp2_path_challenge ngtcp2_path_challenge;

c_struct ngtcp2_path_response {
  uint64_t type;
  ngtcp2_path_challenge_data data;
};

c_typedef struct ngtcp2_path_response ngtcp2_path_response;

c_struct ngtcp2_new_token {
  uint64_t type;
  uint64_t seq;
  uint8_t * token;
  size_t tokenlen;
};

c_typedef struct ngtcp2_new_token ngtcp2_new_token;

c_struct ngtcp2_retire_connection_id {
  uint64_t type;
  uint64_t seq;
};

c_typedef struct ngtcp2_retire_connection_id ngtcp2_retire_connection_id;

c_struct ngtcp2_handshake_done {
  uint64_t type;
};

c_typedef struct ngtcp2_handshake_done ngtcp2_handshake_done;

c_struct ngtcp2_datagram {
  uint64_t type;
  uint64_t dgram_id;
  size_t datacnt;
  ngtcp2_vec * data;
};

c_typedef struct ngtcp2_datagram ngtcp2_datagram;

c_union ngtcp2_frame {
  ngtcp2_frame_hd hd;
  ngtcp2_stream stream;
  ngtcp2_ack ack;
  ngtcp2_padding padding;
  ngtcp2_reset_stream reset_stream;
  ngtcp2_connection_close connection_close;
  ngtcp2_max_data max_data;
  ngtcp2_max_stream_data max_stream_data;
  ngtcp2_max_streams max_streams;
  ngtcp2_ping ping;
  ngtcp2_data_blocked data_blocked;
  ngtcp2_stream_data_blocked stream_data_blocked;
  ngtcp2_streams_blocked streams_blocked;
  ngtcp2_new_connection_id new_connection_id;
  ngtcp2_stop_sending stop_sending;
  ngtcp2_path_challenge path_challenge;
  ngtcp2_path_response path_response;
  ngtcp2_new_token new_token;
  ngtcp2_retire_connection_id retire_connection_id;
  ngtcp2_handshake_done handshake_done;
  ngtcp2_datagram datagram;
};

c_typedef union ngtcp2_frame ngtcp2_frame;

c_struct ngtcp2_buf {
  uint8_t * begin;
  uint8_t * end;
  uint8_t * pos;
  uint8_t * last;
};

c_typedef struct ngtcp2_buf ngtcp2_buf;

c_fn static inline size_t ngtcp2_buf_left(const ngtcp2_buf * buf) {
  return (size_t)(buf->end - buf->last);
}

c_fwd struct ngtcp2_memblock_hd;

c_typedef struct ngtcp2_memblock_hd ngtcp2_memblock_hd;

c_struct ngtcp2_memblock_hd {
  union {
    ngtcp2_memblock_hd * next;
    uint64_t pad;
  } ;
};

c_struct ngtcp2_balloc {
  const ngtcp2_mem * mem;
  size_t blklen;
  ngtcp2_memblock_hd * head;
  ngtcp2_buf buf;
};

c_typedef struct ngtcp2_balloc ngtcp2_balloc;

c_proto int ngtcp2_balloc_get(ngtcp2_balloc * balloc, void * * pbuf, size_t n);

c_fwd struct ngtcp2_opl_entry;

c_typedef struct ngtcp2_opl_entry ngtcp2_opl_entry;

c_struct ngtcp2_opl_entry {
  ngtcp2_opl_entry * next;
};

c_struct ngtcp2_opl {
  ngtcp2_opl_entry * head;
};

c_typedef struct ngtcp2_opl ngtcp2_opl;

c_proto void ngtcp2_opl_push(ngtcp2_opl * opl, ngtcp2_opl_entry * ent);

c_proto ngtcp2_opl_entry * ngtcp2_opl_pop(ngtcp2_opl * opl);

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

c_proto void * ngtcp2_mem_malloc(const ngtcp2_mem * mem, size_t size);

c_proto void ngtcp2_mem_free(const ngtcp2_mem * mem, void * ptr);

c_proto void * ngtcp2_mem_calloc(const ngtcp2_mem * mem, size_t nmemb, size_t size);

c_struct ngtcp2_objalloc {
  ngtcp2_balloc balloc;
  ngtcp2_opl opl;
};

c_typedef struct ngtcp2_objalloc ngtcp2_objalloc;

c_proto void ngtcp2_objalloc_init(ngtcp2_objalloc * objalloc, size_t blklen, const ngtcp2_mem * mem);

c_struct ngtcp2_frame_chain_binder {
  size_t refcount;
  uint32_t flags;
};

c_typedef struct ngtcp2_frame_chain_binder ngtcp2_frame_chain_binder;

c_proto int ngtcp2_frame_chain_binder_new(ngtcp2_frame_chain_binder * * pbinder, const ngtcp2_mem * mem);

c_fwd struct ngtcp2_frame_chain;

c_typedef struct ngtcp2_frame_chain ngtcp2_frame_chain;

c_struct ngtcp2_frame_chain {
  union {
    struct {
      ngtcp2_frame_chain * next;
      ngtcp2_frame_chain_binder * binder;
      uint32_t flags;
      ngtcp2_frame fr;
      uint8_t buf[64];
    } ;
    ngtcp2_opl_entry oplent;
  } ;
};

c_fn static inline void ngtcp2_objalloc_frame_chain_init(ngtcp2_objalloc * objalloc, size_t nmemb, const ngtcp2_mem * mem) {
  ngtcp2_objalloc_init(objalloc, (((sizeof(ngtcp2_frame_chain)) + 15U) & ~(size_t)15U) * nmemb, mem);
}

c_proto ngtcp2_frame_chain * ngtcp2_objalloc_frame_chain_get(ngtcp2_objalloc * objalloc);

c_proto ngtcp2_frame_chain * ngtcp2_objalloc_frame_chain_len_get(ngtcp2_objalloc * objalloc, size_t len);

c_fn static inline void ngtcp2_objalloc_frame_chain_release(ngtcp2_objalloc * objalloc, ngtcp2_frame_chain * obj) {
  ngtcp2_opl_push(&objalloc->opl, &obj->oplent);
}

c_proto int ngtcp2_bind_frame_chains(ngtcp2_frame_chain * a, ngtcp2_frame_chain * b, const ngtcp2_mem * mem);

c_proto int ngtcp2_frame_chain_objalloc_new(ngtcp2_frame_chain * * pfrc, ngtcp2_objalloc * objalloc);

c_proto int ngtcp2_frame_chain_extralen_new(ngtcp2_frame_chain * * pfrc, size_t extralen, const ngtcp2_mem * mem);

c_proto int ngtcp2_frame_chain_stream_datacnt_objalloc_new(ngtcp2_frame_chain * * pfrc, size_t datacnt, ngtcp2_objalloc * objalloc, const ngtcp2_mem * mem);

c_proto int ngtcp2_frame_chain_new_token_objalloc_new(ngtcp2_frame_chain * * pfrc, const uint8_t * token, size_t tokenlen, ngtcp2_objalloc * objalloc, const ngtcp2_mem * mem);

c_proto void ngtcp2_frame_chain_objalloc_del(ngtcp2_frame_chain * frc, ngtcp2_objalloc * objalloc, const ngtcp2_mem * mem);

c_proto void ngtcp2_frame_chain_init(ngtcp2_frame_chain * frc, uint32_t flags);

c_proto void ngtcp2_frame_chain_list_objalloc_del(ngtcp2_frame_chain * frc, ngtcp2_objalloc * objalloc, const ngtcp2_mem * mem);

c_pp "extern void * memcpy(void *restrict, const void *restrict, size_t) __attribute__((nothrow, nonnull(1, 2)));"
c_proto extern void * memcpy(void * __dest, const void * __src, size_t __n);

c_pp "extern void __assert_fail(const char *, const char *, unsigned int, const char *) __attribute__((nothrow, noreturn));"
c_proto extern void __assert_fail(const char * __assertion, const char * __file, unsigned int __line, const char * __function);

c_fn ngtcp2_frame_chain * ngtcp2_objalloc_frame_chain_get(ngtcp2_objalloc * objalloc) {
  ngtcp2_opl_entry * oplent = ngtcp2_opl_pop(&objalloc->opl);
  ngtcp2_frame_chain * obj;
  int rv;
  if (!oplent) {
    rv = ngtcp2_balloc_get(&objalloc->balloc, (void * *)&obj, (sizeof(ngtcp2_frame_chain)));
    if (rv != 0) {
      return ((void *)0);
    }
    return obj;
  }
  return ((ngtcp2_frame_chain *)(void *)((char *)(oplent) - __builtin_offsetof(ngtcp2_frame_chain, oplent)));
}

c_fn ngtcp2_frame_chain * ngtcp2_objalloc_frame_chain_len_get(ngtcp2_objalloc * objalloc, size_t len) {
  ngtcp2_opl_entry * oplent = ngtcp2_opl_pop(&objalloc->opl);
  ngtcp2_frame_chain * obj;
  int rv;
  if (!oplent) {
    rv = ngtcp2_balloc_get(&objalloc->balloc, (void * *)&obj, len);
    if (rv != 0) {
      return ((void *)0);
    }
    return obj;
  }
  return ((ngtcp2_frame_chain *)(void *)((char *)(oplent) - __builtin_offsetof(ngtcp2_frame_chain, oplent)));
}

c_fn int ngtcp2_frame_chain_objalloc_new(ngtcp2_frame_chain * * pfrc, ngtcp2_objalloc * objalloc) {
  *pfrc = ngtcp2_objalloc_frame_chain_get(objalloc);
  if (*pfrc == ((void *)0)) {
    return -501;
  }
  ngtcp2_frame_chain_init(*pfrc, 0U);
  return 0;
}

c_fn int ngtcp2_frame_chain_extralen_new(ngtcp2_frame_chain * * pfrc, size_t extralen, const ngtcp2_mem * mem) {
  *pfrc = ngtcp2_mem_malloc(mem, (sizeof(ngtcp2_frame_chain)) + extralen);
  if (*pfrc == ((void *)0)) {
    return -501;
  }
  ngtcp2_frame_chain_init(*pfrc, 1U);
  return 0;
}

c_fn int ngtcp2_frame_chain_stream_datacnt_objalloc_new(ngtcp2_frame_chain * * pfrc, size_t datacnt, ngtcp2_objalloc * objalloc, const ngtcp2_mem * mem) {
  int rv;
  if (datacnt > 4) {
    rv = ngtcp2_frame_chain_extralen_new(pfrc, (sizeof(ngtcp2_vec)) * (datacnt - 4), mem);
  } else {
    rv = ngtcp2_frame_chain_objalloc_new(pfrc, objalloc);
  }
  if (rv != 0) {
    return rv;
  }
  (*pfrc)->fr.stream.data = (ngtcp2_vec *)(void *)((uint8_t *)*pfrc + __builtin_offsetof(ngtcp2_frame_chain, buf));
  return 0;
}

c_fn int ngtcp2_frame_chain_new_token_objalloc_new(ngtcp2_frame_chain * * pfrc, const uint8_t * token, size_t tokenlen, ngtcp2_objalloc * objalloc, const ngtcp2_mem * mem) {
  int rv;
  uint8_t * p;
  ngtcp2_frame * fr;
  if (tokenlen > (4 * (sizeof(ngtcp2_vec)))) {
    rv = ngtcp2_frame_chain_extralen_new(pfrc, tokenlen - (4 * (sizeof(ngtcp2_vec))), mem);
  } else {
    rv = ngtcp2_frame_chain_objalloc_new(pfrc, objalloc);
  }
  if (rv != 0) {
    return rv;
  }
  fr = &(*pfrc)->fr;
  fr->new_token.type = 7U;
  p = (uint8_t *)*pfrc + __builtin_offsetof(ngtcp2_frame_chain, buf);
  memcpy(p, token, tokenlen);
  fr->new_token.token = p;
  fr->new_token.tokenlen = tokenlen;
  return 0;
}

c_fn void ngtcp2_frame_chain_objalloc_del(ngtcp2_frame_chain * frc, ngtcp2_objalloc * objalloc, const ngtcp2_mem * mem) {
  ngtcp2_frame_chain_binder * binder;
  if (frc == ((void *)0)) {
    return;
  }
  binder = frc->binder;
  if (binder && .-binder->refcount == 0) {
    ngtcp2_mem_free(mem, binder);
  }
  if (frc->flags & 1U) {
    ngtcp2_mem_free(mem, frc);
    return;
  }
  ngtcp2_objalloc_frame_chain_release(objalloc, frc);
}

c_fn void ngtcp2_frame_chain_init(ngtcp2_frame_chain * frc, uint32_t flags) {
  frc->next = ((void *)0);
  frc->binder = ((void *)0);
  frc->flags = flags;
}

c_fn void ngtcp2_frame_chain_list_objalloc_del(ngtcp2_frame_chain * frc, ngtcp2_objalloc * objalloc, const ngtcp2_mem * mem) {
  ngtcp2_frame_chain * next;
  for (; frc; frc = next) {
    next = frc->next;
    ngtcp2_frame_chain_objalloc_del(frc, objalloc, mem);
  }
}

c_fn int ngtcp2_frame_chain_binder_new(ngtcp2_frame_chain_binder * * pbinder, const ngtcp2_mem * mem) {
  *pbinder = ngtcp2_mem_calloc(mem, 1, (sizeof(ngtcp2_frame_chain_binder)));
  if (*pbinder == ((void *)0)) {
    return -501;
  }
  return 0;
}

c_fn int ngtcp2_bind_frame_chains(ngtcp2_frame_chain * a, ngtcp2_frame_chain * b, const ngtcp2_mem * mem) {
  ngtcp2_frame_chain_binder * binder;
  int rv;
  ((void)(sizeof(((b->binder == ((void *)0)) ? 1 : 0))), __c_stmt_expr({ if (b->binder == ((void *)0)) { } else __assert_fail("b->binder == NULL", __FILE__, 168, __PRETTY_FUNCTION__); }));
  if (a->binder == ((void *)0)) {
    rv = ngtcp2_frame_chain_binder_new(&binder, mem);
    if (rv != 0) {
      return rv;
    }
    a->binder = binder;
    ++a->binder->refcount;
  }
  b->binder = a->binder;
  ++b->binder->refcount;
  return 0;
}

c_tu_end sourceTU

end Ngtcp2.FrameChain
