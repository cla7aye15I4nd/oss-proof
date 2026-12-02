import C99.DSL
import Nghttp2.Contract

set_option maxRecDepth 2000000
set_option maxHeartbeats 0

namespace Nghttp2.Lib.HdHuffman

open C99

c_spec_lib C99.Spec
c_spec_pred struct_cell [tags, owned, m] := Nghttp2.Spec.StructCell
c_spec_pred field_init [tags, m] := Nghttp2.Spec.FieldInit
c_spec_pred field_eq [tags, m'] := Nghttp2.Spec.FieldEq

c_tu_begin hdHuffmanTU "lib/nghttp2_hd_huffman.c"


c_typedef unsigned long size_t;

c_typedef unsigned char __uint8_t;

c_typedef unsigned short __uint16_t;

c_typedef unsigned int __uint32_t;

c_typedef unsigned long __uint64_t;

c_fn static inline __uint32_t __bswap_32(__uint32_t __bsx) {
  return ((((__bsx) & 4278190080U) >> 24) | (((__bsx) & 16711680U) >> 8) | (((__bsx) & 65280U) << 8) | (((__bsx) & 255U) << 24));
}

c_typedef __uint8_t uint8_t;

c_typedef __uint16_t uint16_t;

c_typedef __uint32_t uint32_t;

c_typedef __uint64_t uint64_t;

c_typedef long ptrdiff_t;

c_typedef ptrdiff_t nghttp2_ssize;

c_enum {
  NGHTTP2_ERR_INVALID_ARGUMENT = -501,
  NGHTTP2_ERR_BUFFER_ERROR = -502,
  NGHTTP2_ERR_UNSUPPORTED_VERSION = -503,
  NGHTTP2_ERR_WOULDBLOCK = -504,
  NGHTTP2_ERR_PROTO = -505,
  NGHTTP2_ERR_INVALID_FRAME = -506,
  NGHTTP2_ERR_EOF = -507,
  NGHTTP2_ERR_DEFERRED = -508,
  NGHTTP2_ERR_STREAM_ID_NOT_AVAILABLE = -509,
  NGHTTP2_ERR_STREAM_CLOSED = -510,
  NGHTTP2_ERR_STREAM_CLOSING = -511,
  NGHTTP2_ERR_STREAM_SHUT_WR = -512,
  NGHTTP2_ERR_INVALID_STREAM_ID = -513,
  NGHTTP2_ERR_INVALID_STREAM_STATE = -514,
  NGHTTP2_ERR_DEFERRED_DATA_EXIST = -515,
  NGHTTP2_ERR_START_STREAM_NOT_ALLOWED = -516,
  NGHTTP2_ERR_GOAWAY_ALREADY_SENT = -517,
  NGHTTP2_ERR_INVALID_HEADER_BLOCK = -518,
  NGHTTP2_ERR_INVALID_STATE = -519,
  NGHTTP2_ERR_TEMPORAL_CALLBACK_FAILURE = -521,
  NGHTTP2_ERR_FRAME_SIZE_ERROR = -522,
  NGHTTP2_ERR_HEADER_COMP = -523,
  NGHTTP2_ERR_FLOW_CONTROL = -524,
  NGHTTP2_ERR_INSUFF_BUFSIZE = -525,
  NGHTTP2_ERR_PAUSE = -526,
  NGHTTP2_ERR_TOO_MANY_INFLIGHT_SETTINGS = -527,
  NGHTTP2_ERR_PUSH_DISABLED = -528,
  NGHTTP2_ERR_DATA_EXIST = -529,
  NGHTTP2_ERR_SESSION_CLOSING = -530,
  NGHTTP2_ERR_HTTP_HEADER = -531,
  NGHTTP2_ERR_HTTP_MESSAGING = -532,
  NGHTTP2_ERR_REFUSED_STREAM = -533,
  NGHTTP2_ERR_INTERNAL = -534,
  NGHTTP2_ERR_CANCEL = -535,
  NGHTTP2_ERR_SETTINGS_EXPECTED = -536,
  NGHTTP2_ERR_TOO_MANY_SETTINGS = -537,
  NGHTTP2_ERR_FATAL = -900,
  NGHTTP2_ERR_NOMEM = -901,
  NGHTTP2_ERR_CALLBACK_FAILURE = -902,
  NGHTTP2_ERR_BAD_CLIENT_MAGIC = -903,
  NGHTTP2_ERR_FLOODED = -904,
  NGHTTP2_ERR_TOO_MANY_CONTINUATIONS = -905
};

c_typedef void * (*nghttp2_malloc)(size_t, void *);

c_typedef void (*nghttp2_free)(void *, void *);

c_typedef void * (*nghttp2_calloc)(size_t, size_t, void *);

c_typedef void * (*nghttp2_realloc)(void *, size_t, void *);

c_typedef struct {
  void * mem_user_data;
  nghttp2_malloc malloc;
  nghttp2_free free;
  nghttp2_calloc calloc;
  nghttp2_realloc realloc;
} nghttp2_mem;

c_typedef struct {
  uint16_t fstate;
  uint8_t flags;
  uint8_t sym;
} nghttp2_huff_decode;

c_typedef struct {
  uint16_t fstate;
  uint8_t flags;
} nghttp2_hd_huff_decode_context;

c_typedef struct {
  uint32_t nbits;
  uint32_t code;
} nghttp2_huff_sym;

c_global extern const nghttp2_huff_sym huff_sym_table[];

c_global extern const nghttp2_huff_decode huff_decode_table[][16];

c_fn static inline size_t nghttp2_huff_estimate_decode_length(size_t len) {
  return len * 8 / 5;
}

c_pp "extern void * memcpy(void *restrict, const void *restrict, size_t) __attribute__((nothrow, nonnull(1, 2)));"
c_proto extern void * memcpy(void * __dest, const void * __src, size_t __n);

c_typedef struct {
  uint8_t * begin;
  uint8_t * end;
  uint8_t * pos;
  uint8_t * last;
  uint8_t * mark;
} nghttp2_buf;

c_fwd struct nghttp2_buf_chain;

c_typedef struct nghttp2_buf_chain nghttp2_buf_chain;

c_struct nghttp2_buf_chain {
  nghttp2_buf_chain * next;
  nghttp2_buf buf;
};

c_typedef struct {
  nghttp2_buf_chain * head;
  nghttp2_buf_chain * cur;
  nghttp2_mem * mem;
  size_t chunk_length;
  size_t max_chunk;
  size_t chunk_used;
  size_t chunk_keep;
  size_t offset;
} nghttp2_bufs;

c_proto int nghttp2_bufs_addb(nghttp2_bufs * bufs, uint8_t b);

c_proto size_t nghttp2_hd_huff_encode_count(const uint8_t * src, size_t len);

c_proto int nghttp2_hd_huff_encode(nghttp2_bufs * bufs, const uint8_t * src, size_t srclen);

c_proto void nghttp2_hd_huff_decode_context_init(nghttp2_hd_huff_decode_context * ctx);

c_proto nghttp2_ssize nghttp2_hd_huff_decode(nghttp2_hd_huff_decode_context * ctx, nghttp2_buf * buf, const uint8_t * src, size_t srclen, int fin);

c_proto int nghttp2_hd_huff_decode_failure_state(nghttp2_hd_huff_decode_context * ctx);

c_fn size_t nghttp2_hd_huff_encode_count(const uint8_t * src, size_t len) {
  size_t i;
  size_t nbits = 0;
  for (i = 0; i < len; ++i) {
    nbits += huff_sym_table[src[i]].nbits;
  }
  return (nbits + 7) / 8;
}

c_fn int nghttp2_hd_huff_encode(nghttp2_bufs * bufs, const uint8_t * src, size_t srclen) {
  const nghttp2_huff_sym * sym;
  const uint8_t * end = src + srclen;
  uint64_t code = 0;
  uint32_t x;
  size_t nbits = 0;
  size_t avail;
  int rv;
  avail = ((size_t)((&(bufs)->cur->buf)->end - (&(bufs)->cur->buf)->last));
  for (; src != end; ) {
    sym = &huff_sym_table[*src++];
    code |= (uint64_t)sym->code << (32 - nbits);
    nbits += sym->nbits;
    if (nbits < 32) {
      continue;
    }
    if (avail >= 4) {
      x = __bswap_32((uint32_t)(code >> 32));
      memcpy(bufs->cur->buf.last, &x, 4);
      bufs->cur->buf.last += 4;
      avail -= 4;
      code <<= 32;
      nbits -= 32;
      continue;
    }
    for (; nbits >= 8; ) {
      rv = nghttp2_bufs_addb(bufs, (uint8_t)(code >> 56));
      if (rv != 0) {
        return rv;
      }
      code <<= 8;
      nbits -= 8;
    }
    avail = ((size_t)((&(bufs)->cur->buf)->end - (&(bufs)->cur->buf)->last));
  }
  for (; nbits >= 8; ) {
    rv = nghttp2_bufs_addb(bufs, (uint8_t)(code >> 56));
    if (rv != 0) {
      return rv;
    }
    code <<= 8;
    nbits -= 8;
  }
  if (nbits) {
    rv = nghttp2_bufs_addb(bufs, (uint8_t)((uint8_t)(code >> 56) | ((1 << (8 - nbits)) - 1)));
    if (rv != 0) {
      return rv;
    }
  }
  return 0;
}

c_fn void nghttp2_hd_huff_decode_context_init(nghttp2_hd_huff_decode_context * ctx)
  requires struct_cell(ctx, lean("nghttp2_hd_huff_decode_context"));
  modifies ctx;
  ensures field_eq(ctx, lean("nghttp2_hd_huff_decode_context"), lean("fstate"), lean(Machine.Val.int .u16 0)) &&
          field_eq(ctx, lean("nghttp2_hd_huff_decode_context"), lean("flags"), lean(Machine.Val.int .u8 1));
{
  ctx->fstate = 0;
  ctx->flags = 1U;
}

c_fn nghttp2_ssize nghttp2_hd_huff_decode(nghttp2_hd_huff_decode_context * ctx, nghttp2_buf * buf, const uint8_t * src, size_t srclen, int final) {
  const uint8_t * end = src + srclen;
  nghttp2_huff_decode t = { ctx->fstate, ctx->flags, 0 };
  uint8_t c;
  for (; src != end; ) {
    c = *src++;
    t = huff_decode_table[t.fstate][c >> 4];
    if (t.flags & 2U) {
      *buf->last++ = t.sym;
    }
    t = huff_decode_table[t.fstate][c & 15];
    if (t.flags & 2U) {
      *buf->last++ = t.sym;
    }
  }
  ctx->fstate = t.fstate;
  ctx->flags = t.flags;
  if (final && !(ctx->flags & 1U)) {
    return NGHTTP2_ERR_HEADER_COMP;
  }
  return (nghttp2_ssize)srclen;
}

c_fn int nghttp2_hd_huff_decode_failure_state(nghttp2_hd_huff_decode_context * ctx)
  requires field_init(ctx, lean("nghttp2_hd_huff_decode_context"), lean("fstate"));
  modifies nothing;
  ensures ret == 0 || ret == 1;
{
  return ctx->fstate == 256;
}

c_tu_end hdHuffmanTU

end Nghttp2.Lib.HdHuffman
