import C99.DSL

set_option maxRecDepth 2000000
set_option maxHeartbeats 0

namespace OpenSSL.CryptoPoly1305.Poly1305

open C99

c_tu_begin sourceTU "crypto/poly1305/poly1305.c"


c_typedef unsigned long size_t;

c_pp "extern void * memcpy(void *restrict, const void *restrict, size_t) __attribute__((nothrow, nonnull(1, 2)));"
c_proto extern void * memcpy(void * __dest, const void * __src, size_t __n);

c_proto void OPENSSL_cleanse(void * ptr, size_t len);

c_fwd struct poly1305_context;

c_typedef struct poly1305_context POLY1305;

c_typedef void (*poly1305_blocks_f)(void *, const unsigned char *, size_t, unsigned int);

c_typedef void (*poly1305_emit_f)(void *, unsigned char *, const unsigned int *);

c_struct poly1305_context {
  double opaque[24];
  unsigned int nonce[4];
  unsigned char data[16];
  size_t num;
  struct {
    poly1305_blocks_f blocks;
    poly1305_emit_f emit;
  } func;
};

c_fn size_t Poly1305_ctx_size(void) {
  return (sizeof(struct poly1305_context));
}

c_fn static unsigned int U8TOU32(const unsigned char * p) {
  return (((unsigned int)(p[0] & 255)) | ((unsigned int)(p[1] & 255) << 8) | ((unsigned int)(p[2] & 255) << 16) | ((unsigned int)(p[3] & 255) << 24));
}

c_proto int poly1305_init(void * ctx, const unsigned char * key, void * func);

c_proto void poly1305_blocks(void * ctx, const unsigned char * inp, size_t len, unsigned int padbit);

c_proto void poly1305_emit(void * ctx, unsigned char * mac, const unsigned int * nonce);

c_fn void Poly1305_Init(POLY1305 * ctx, const unsigned char * key) {
  ctx->nonce[0] = U8TOU32(&key[16]);
  ctx->nonce[1] = U8TOU32(&key[20]);
  ctx->nonce[2] = U8TOU32(&key[24]);
  ctx->nonce[3] = U8TOU32(&key[28]);
  if (!poly1305_init(ctx->opaque, key, &ctx->func)) {
    ctx->func.blocks = poly1305_blocks;
    ctx->func.emit = poly1305_emit;
  }
  ctx->num = 0;
}

c_fn void Poly1305_Update(POLY1305 * ctx, const unsigned char * inp, size_t len) {
  poly1305_blocks_f poly1305_blocks_p = ctx->func.blocks;
  size_t rem;
  size_t num;
  if ((num = ctx->num)) {
    rem = 16 - num;
    if (len >= rem) {
      memcpy(ctx->data + num, inp, rem);
      (*poly1305_blocks_p)(ctx->opaque, ctx->data, 16, 1);
      inp += rem;
      len -= rem;
    } else {
      memcpy(ctx->data + num, inp, len);
      ctx->num = num + len;
      return;
    }
  }
  rem = len % 16;
  len -= rem;
  if (len >= 16) {
    (*poly1305_blocks_p)(ctx->opaque, inp, len, 1);
    inp += len;
  }
  if (rem)
    memcpy(ctx->data, inp, rem);
  ctx->num = rem;
}

c_fn void Poly1305_Final(POLY1305 * ctx, unsigned char * mac) {
  poly1305_blocks_f poly1305_blocks_p = ctx->func.blocks;
  poly1305_emit_f poly1305_emit_p = ctx->func.emit;
  size_t num;
  if ((num = ctx->num)) {
    ctx->data[num++] = 1;
    while (num < 16)
      ctx->data[num++] = 0;
    (*poly1305_blocks_p)(ctx->opaque, ctx->data, 16, 0);
  }
  (*poly1305_emit_p)(ctx->opaque, mac, ctx->nonce);
  OPENSSL_cleanse(ctx, (sizeof((*ctx))));
}

c_tu_end sourceTU

end OpenSSL.CryptoPoly1305.Poly1305
