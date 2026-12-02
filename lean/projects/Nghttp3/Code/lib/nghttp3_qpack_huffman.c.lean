import C99.DSL

set_option maxRecDepth 2000000
set_option maxHeartbeats 0

namespace Nghttp3.Lib.QpackHuffman

open C99

c_tu_begin qpackHuffmanTU "lib/nghttp3_qpack_huffman.c"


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

c_typedef ptrdiff_t nghttp3_ssize;

c_struct nghttp3_qpack_huffman_sym {
  uint32_t nbits;
  uint32_t code;
};

c_typedef struct nghttp3_qpack_huffman_sym nghttp3_qpack_huffman_sym;

c_global extern const nghttp3_qpack_huffman_sym huffman_sym_table[];

c_proto size_t nghttp3_qpack_huffman_encode_count(const uint8_t * src, size_t len);

c_proto uint8_t * nghttp3_qpack_huffman_encode(uint8_t * dest, const uint8_t * src, size_t srclen);

c_struct nghttp3_qpack_huffman_decode_node {
  uint16_t fstate;
  uint8_t flags;
  uint8_t sym;
};

c_typedef struct nghttp3_qpack_huffman_decode_node nghttp3_qpack_huffman_decode_node;

c_struct nghttp3_qpack_huffman_decode_context {
  uint16_t fstate;
  uint8_t flags;
};

c_typedef struct nghttp3_qpack_huffman_decode_context nghttp3_qpack_huffman_decode_context;

c_global extern const nghttp3_qpack_huffman_decode_node qpack_huffman_decode_table[][16];

c_proto void nghttp3_qpack_huffman_decode_context_init(nghttp3_qpack_huffman_decode_context * ctx);

c_proto nghttp3_ssize nghttp3_qpack_huffman_decode(nghttp3_qpack_huffman_decode_context * ctx, uint8_t * dest, const uint8_t * src, size_t srclen, int fin);

c_proto int nghttp3_qpack_huffman_decode_failure_state(const nghttp3_qpack_huffman_decode_context * ctx);

c_fn static inline size_t nghttp3_qpack_huffman_estimate_decode_length(size_t len) {
  return len * 8 / 5;
}

c_pp "extern void * memcpy(void *restrict, const void *restrict, size_t) __attribute__((nothrow, nonnull(1, 2)));"
c_proto extern void * memcpy(void * __dest, const void * __src, size_t __n);

c_fn size_t nghttp3_qpack_huffman_encode_count(const uint8_t * src, size_t len) {
  size_t i;
  size_t nbits = 0;
  for (i = 0; i < len; ++i) {
    nbits += huffman_sym_table[src[i]].nbits;
  }
  return (nbits + 7) / 8;
}

c_fn uint8_t * nghttp3_qpack_huffman_encode(uint8_t * dest, const uint8_t * src, size_t srclen) {
  const nghttp3_qpack_huffman_sym * sym;
  const uint8_t * end = src + srclen;
  uint64_t code = 0;
  size_t nbits = 0;
  uint32_t x;
  for (; src != end; ) {
    sym = &huffman_sym_table[*src++];
    code |= (uint64_t)sym->code << (32 - nbits);
    nbits += sym->nbits;
    if (nbits < 32) {
      continue;
    }
    x = __bswap_32((uint32_t)(code >> 32));
    memcpy(dest, &x, 4);
    dest += 4;
    code <<= 32;
    nbits -= 32;
  }
  for (; nbits >= 8; ) {
    *dest++ = (uint8_t)(code >> 56);
    code <<= 8;
    nbits -= 8;
  }
  if (nbits) {
    *dest++ = (uint8_t)((uint8_t)(code >> 56) | ((1 << (8 - nbits)) - 1));
  }
  return dest;
}

c_fn void nghttp3_qpack_huffman_decode_context_init(nghttp3_qpack_huffman_decode_context * ctx) {
  *ctx = (nghttp3_qpack_huffman_decode_context){ 0, 1U };
}

c_fn nghttp3_ssize nghttp3_qpack_huffman_decode(nghttp3_qpack_huffman_decode_context * ctx, uint8_t * dest, const uint8_t * src, size_t srclen, int fin) {
  uint8_t * p = dest;
  const uint8_t * end = src + srclen;
  nghttp3_qpack_huffman_decode_node t = { ctx->fstate, ctx->flags, 0 };
  uint8_t c;
  for (; src != end; ) {
    c = *src++;
    t = qpack_huffman_decode_table[t.fstate][c >> 4];
    if (t.flags & 2U) {
      *p++ = t.sym;
    }
    t = qpack_huffman_decode_table[t.fstate][c & 15U];
    if (t.flags & 2U) {
      *p++ = t.sym;
    }
  }
  ctx->fstate = t.fstate;
  ctx->flags = t.flags;
  if (fin && !(ctx->flags & 1U)) {
    return -108;
  }
  return p - dest;
}

c_fn int nghttp3_qpack_huffman_decode_failure_state(const nghttp3_qpack_huffman_decode_context * ctx) {
  return ctx->fstate == 256U;
}

c_tu_end qpackHuffmanTU

end Nghttp3.Lib.QpackHuffman
