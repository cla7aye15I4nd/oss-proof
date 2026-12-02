import C99.DSL

set_option maxRecDepth 2000000
set_option maxHeartbeats 0

namespace OpenSSL.CryptoModes.Ocb128

open C99

c_tu_begin sourceTU "crypto/modes/ocb128.c"


c_typedef unsigned long size_t;

c_pp "extern void * memcpy(void *restrict, const void *restrict, size_t) __attribute__((nothrow, nonnull(1, 2)));"
c_proto extern void * memcpy(void * __dest, const void * __src, size_t __n);

c_pp "extern void * memset(void *, int, size_t) __attribute__((nothrow, nonnull(1)));"
c_proto extern void * memset(void * __s, int __c, size_t __n);

c_typedef unsigned int __uint32_t;

c_typedef unsigned long __uint64_t;

c_typedef __uint32_t uint32_t;

c_typedef __uint64_t uint64_t;

c_pp "void * CRYPTO_malloc(size_t, const char *, int) __attribute__((malloc));"
c_proto void * CRYPTO_malloc(size_t num, const char * file, int line);

c_pp "void * CRYPTO_malloc_array(size_t, size_t, const char *, int) __attribute__((malloc));"
c_proto void * CRYPTO_malloc_array(size_t num, size_t size, const char * file, int line);

c_proto void CRYPTO_free(void * ptr, const char * file, int line);

c_proto void CRYPTO_clear_free(void * ptr, size_t num, const char * file, int line);

c_proto void * CRYPTO_realloc_array(void * addr, size_t num, size_t size, const char * file, int line);

c_proto void OPENSSL_cleanse(void * ptr, size_t len);

c_proto int CRYPTO_memcmp(const void * in_a, const void * in_b, size_t len);

c_typedef void (*block128_f)(const unsigned char *, unsigned char *, const void *);

c_fwd struct ocb128_context;

c_typedef struct ocb128_context OCB128_CONTEXT;

c_typedef const unsigned char c2lean_arr_1[16];

c_typedef void (*ocb128_f)(const unsigned char *, unsigned char *, size_t, const void *, size_t, unsigned char *, c2lean_arr_1 *, unsigned char *);

c_proto int CRYPTO_ocb128_init(OCB128_CONTEXT * ctx, void * keyenc, void * keydec, block128_f encrypt, block128_f decrypt, ocb128_f stream);

c_typedef union {
  uint64_t a[2];
  unsigned char c[16];
} OCB_BLOCK;

c_struct ocb128_context {
  block128_f encrypt;
  block128_f decrypt;
  void * keyenc;
  void * keydec;
  ocb128_f stream;
  size_t l_index;
  size_t max_l_index;
  OCB_BLOCK l_star;
  OCB_BLOCK l_dollar;
  OCB_BLOCK * l;
  struct {
    uint64_t blocks_hashed;
    uint64_t blocks_processed;
    OCB_BLOCK offset_aad;
    OCB_BLOCK sum;
    OCB_BLOCK offset;
    OCB_BLOCK checksum;
  } sess;
};

c_fn static uint32_t ocb_ntz(uint64_t n) {
  uint32_t cnt = 0;
  while (!(n & 1)) {
    n >>= 1;
    cnt++;
  }
  return cnt;
}

c_fn static void ocb_block_lshift(const unsigned char * in, size_t shift, unsigned char * out) {
  int i;
  unsigned char carry = 0;
  unsigned char carry_next;
  for (i = 15; i >= 0; i.-) {
    carry_next = in[i] >> (8 - shift);
    out[i] = (in[i] << shift) | carry;
    carry = carry_next;
  }
}

c_fn static void ocb_double(OCB_BLOCK * in, OCB_BLOCK * out) {
  unsigned char mask;
  mask = in->c[0] & 128;
  mask >>= 7;
  mask = (0 - mask) & 135;
  ocb_block_lshift(in->c, 1, out->c);
  out->c[15] ^= mask;
}

c_fn static void ocb_block_xor(const unsigned char * in1, const unsigned char * in2, size_t len, unsigned char * out) {
  size_t i;
  for (i = 0; i < len; i++) {
    out[i] = in1[i] ^ in2[i];
  }
}

c_fn static OCB_BLOCK * ocb_lookup_l(OCB128_CONTEXT * ctx, size_t idx) {
  size_t l_index = ctx->l_index;
  if (idx <= l_index) {
    return ctx->l + idx;
  }
  if (idx >= ctx->max_l_index) {
    void * tmp_ptr;
    ctx->max_l_index += (idx - ctx->max_l_index + 4) & ~3;
    tmp_ptr = CRYPTO_realloc_array(ctx->l, ctx->max_l_index, (sizeof(OCB_BLOCK)), "crypto/modes/ocb128.c", 113);
    if (tmp_ptr == ((void *)0))
      return ((void *)0);
    ctx->l = tmp_ptr;
  }
  while (l_index < idx) {
    ocb_double(ctx->l + l_index, ctx->l + l_index + 1);
    l_index++;
  }
  ctx->l_index = l_index;
  return ctx->l + idx;
}

c_fn OCB128_CONTEXT * CRYPTO_ocb128_new(void * keyenc, void * keydec, block128_f encrypt, block128_f decrypt, ocb128_f stream) {
  OCB128_CONTEXT * octx;
  int ret;
  if ((octx = CRYPTO_malloc((sizeof((*octx))), "crypto/modes/ocb128.c", 137)) != ((void *)0)) {
    ret = CRYPTO_ocb128_init(octx, keyenc, keydec, encrypt, decrypt, stream);
    if (ret)
      return octx;
    CRYPTO_free(octx, "crypto/modes/ocb128.c", 142);
  }
  return ((void *)0);
}

c_fn int CRYPTO_ocb128_init(OCB128_CONTEXT * ctx, void * keyenc, void * keydec, block128_f encrypt, block128_f decrypt, ocb128_f stream) {
  memset(ctx, 0, (sizeof((*ctx))));
  ctx->l_index = 0;
  ctx->max_l_index = 5;
  if ((ctx->l = CRYPTO_malloc_array(ctx->max_l_index, 16, "crypto/modes/ocb128.c", 158)) == ((void *)0))
    return 0;
  ctx->encrypt = encrypt;
  ctx->decrypt = decrypt;
  ctx->stream = stream;
  ctx->keyenc = keyenc;
  ctx->keydec = keydec;
  ctx->encrypt(ctx->l_star.c, ctx->l_star.c, ctx->keyenc);
  ocb_double(&ctx->l_star, &ctx->l_dollar);
  ocb_double(&ctx->l_dollar, ctx->l);
  ocb_double(ctx->l, ctx->l + 1);
  ocb_double(ctx->l + 1, ctx->l + 2);
  ocb_double(ctx->l + 2, ctx->l + 3);
  ocb_double(ctx->l + 3, ctx->l + 4);
  ctx->l_index = 4;
  return 1;
}

c_fn int CRYPTO_ocb128_copy_ctx(OCB128_CONTEXT * dest, OCB128_CONTEXT * src, void * keyenc, void * keydec) {
  memcpy(dest, src, (sizeof(OCB128_CONTEXT)));
  if (keyenc)
    dest->keyenc = keyenc;
  if (keydec)
    dest->keydec = keydec;
  if (src->l) {
    if ((dest->l = CRYPTO_malloc_array(src->max_l_index, 16, "crypto/modes/ocb128.c", 203)) == ((void *)0))
      return 0;
    memcpy(dest->l, src->l, (src->l_index + 1) * 16);
  }
  return 1;
}

c_fn int CRYPTO_ocb128_setiv(OCB128_CONTEXT * ctx, const unsigned char * iv, size_t len, size_t taglen) {
  unsigned char ktop[16];
  unsigned char tmp[16];
  unsigned char mask;
  unsigned char stretch[24];
  unsigned char nonce[16];
  size_t bottom;
  size_t shift;
  if ((len > 15) || (len < 1) || (taglen > 16) || (taglen < 1)) {
    return -1;
  }
  memset(&ctx->sess, 0, (sizeof((ctx->sess))));
  nonce[0] = ((taglen * 8) % 128) << 1;
  memset(nonce + 1, 0, 15);
  memcpy(nonce + 16 - len, iv, len);
  nonce[15 - len] |= 1;
  memcpy(tmp, nonce, 16);
  tmp[15] &= 192;
  ctx->encrypt(tmp, ktop, ctx->keyenc);
  memcpy(stretch, ktop, 16);
  ocb_block_xor(ktop, ktop + 1, 8, stretch + 16);
  bottom = nonce[15] & 63;
  shift = bottom % 8;
  ocb_block_lshift(stretch + (bottom / 8), shift, ctx->sess.offset.c);
  mask = 255;
  mask <<= 8 - shift;
  ctx->sess.offset.c[15] |= (*(stretch + (bottom / 8) + 16) & mask) >> (8 - shift);
  return 1;
}

c_fn int CRYPTO_ocb128_aad(OCB128_CONTEXT * ctx, const unsigned char * aad, size_t len) {
  uint64_t i;
  uint64_t all_num_blocks;
  size_t num_blocks;
  size_t last_len;
  OCB_BLOCK tmp;
  num_blocks = len / 16;
  all_num_blocks = num_blocks + ctx->sess.blocks_hashed;
  for (i = ctx->sess.blocks_hashed + 1; i <= all_num_blocks; i++) {
    OCB_BLOCK * lookup;
    lookup = ocb_lookup_l(ctx, ocb_ntz(i));
    if (lookup == ((void *)0))
      return 0;
    ((&ctx->sess.offset_aad)->a[0] = (&ctx->sess.offset_aad)->a[0] ^ (lookup)->a[0], (&ctx->sess.offset_aad)->a[1] = (&ctx->sess.offset_aad)->a[1] ^ (lookup)->a[1]);
    memcpy(tmp.c, aad, 16);
    aad += 16;
    ((&tmp)->a[0] = (&ctx->sess.offset_aad)->a[0] ^ (&tmp)->a[0], (&tmp)->a[1] = (&ctx->sess.offset_aad)->a[1] ^ (&tmp)->a[1]);
    ctx->encrypt(tmp.c, tmp.c, ctx->keyenc);
    ((&ctx->sess.sum)->a[0] = (&tmp)->a[0] ^ (&ctx->sess.sum)->a[0], (&ctx->sess.sum)->a[1] = (&tmp)->a[1] ^ (&ctx->sess.sum)->a[1]);
  }
  last_len = len % 16;
  if (last_len > 0) {
    ((&ctx->sess.offset_aad)->a[0] = (&ctx->sess.offset_aad)->a[0] ^ (&ctx->l_star)->a[0], (&ctx->sess.offset_aad)->a[1] = (&ctx->sess.offset_aad)->a[1] ^ (&ctx->l_star)->a[1]);
    memset(tmp.c, 0, 16);
    memcpy(tmp.c, aad, last_len);
    tmp.c[last_len] = 128;
    ((&tmp)->a[0] = (&ctx->sess.offset_aad)->a[0] ^ (&tmp)->a[0], (&tmp)->a[1] = (&ctx->sess.offset_aad)->a[1] ^ (&tmp)->a[1]);
    ctx->encrypt(tmp.c, tmp.c, ctx->keyenc);
    ((&ctx->sess.sum)->a[0] = (&tmp)->a[0] ^ (&ctx->sess.sum)->a[0], (&ctx->sess.sum)->a[1] = (&tmp)->a[1] ^ (&ctx->sess.sum)->a[1]);
  }
  ctx->sess.blocks_hashed = all_num_blocks;
  return 1;
}

c_fn int CRYPTO_ocb128_encrypt(OCB128_CONTEXT * ctx, const unsigned char * in, unsigned char * out, size_t len) {
  uint64_t i;
  uint64_t all_num_blocks;
  size_t num_blocks;
  size_t last_len;
  num_blocks = len / 16;
  all_num_blocks = num_blocks + ctx->sess.blocks_processed;
  if (num_blocks && all_num_blocks == (size_t)all_num_blocks && ctx->stream != ((void *)0)) {
    size_t max_idx = 0;
    size_t top = (size_t)all_num_blocks;
    size_t processed_bytes = 0;
    while (top >>= 1)
      max_idx++;
    if (ocb_lookup_l(ctx, max_idx) == ((void *)0))
      return 0;
    ctx->stream(in, out, num_blocks, ctx->keyenc, (size_t)ctx->sess.blocks_processed + 1, ctx->sess.offset.c, (c2lean_arr_1 *)ctx->l, ctx->sess.checksum.c);
    processed_bytes = num_blocks * 16;
    in += processed_bytes;
    out += processed_bytes;
  } else {
    for (i = ctx->sess.blocks_processed + 1; i <= all_num_blocks; i++) {
      OCB_BLOCK * lookup;
      OCB_BLOCK tmp;
      lookup = ocb_lookup_l(ctx, ocb_ntz(i));
      if (lookup == ((void *)0))
        return 0;
      ((&ctx->sess.offset)->a[0] = (&ctx->sess.offset)->a[0] ^ (lookup)->a[0], (&ctx->sess.offset)->a[1] = (&ctx->sess.offset)->a[1] ^ (lookup)->a[1]);
      memcpy(tmp.c, in, 16);
      in += 16;
      ((&ctx->sess.checksum)->a[0] = (&tmp)->a[0] ^ (&ctx->sess.checksum)->a[0], (&ctx->sess.checksum)->a[1] = (&tmp)->a[1] ^ (&ctx->sess.checksum)->a[1]);
      ((&tmp)->a[0] = (&ctx->sess.offset)->a[0] ^ (&tmp)->a[0], (&tmp)->a[1] = (&ctx->sess.offset)->a[1] ^ (&tmp)->a[1]);
      ctx->encrypt(tmp.c, tmp.c, ctx->keyenc);
      ((&tmp)->a[0] = (&ctx->sess.offset)->a[0] ^ (&tmp)->a[0], (&tmp)->a[1] = (&ctx->sess.offset)->a[1] ^ (&tmp)->a[1]);
      memcpy(out, tmp.c, 16);
      out += 16;
    }
  }
  last_len = len % 16;
  if (last_len > 0) {
    OCB_BLOCK pad;
    ((&ctx->sess.offset)->a[0] = (&ctx->sess.offset)->a[0] ^ (&ctx->l_star)->a[0], (&ctx->sess.offset)->a[1] = (&ctx->sess.offset)->a[1] ^ (&ctx->l_star)->a[1]);
    ctx->encrypt(ctx->sess.offset.c, pad.c, ctx->keyenc);
    ocb_block_xor(in, pad.c, last_len, out);
    memset(pad.c, 0, 16);
    memcpy(pad.c, in, last_len);
    pad.c[last_len] = 128;
    ((&ctx->sess.checksum)->a[0] = (&pad)->a[0] ^ (&ctx->sess.checksum)->a[0], (&ctx->sess.checksum)->a[1] = (&pad)->a[1] ^ (&ctx->sess.checksum)->a[1]);
  }
  ctx->sess.blocks_processed = all_num_blocks;
  return 1;
}

c_fn int CRYPTO_ocb128_decrypt(OCB128_CONTEXT * ctx, const unsigned char * in, unsigned char * out, size_t len) {
  uint64_t i;
  uint64_t all_num_blocks;
  size_t num_blocks;
  size_t last_len;
  num_blocks = len / 16;
  all_num_blocks = num_blocks + ctx->sess.blocks_processed;
  if (num_blocks && all_num_blocks == (size_t)all_num_blocks && ctx->stream != ((void *)0)) {
    size_t max_idx = 0;
    size_t top = (size_t)all_num_blocks;
    size_t processed_bytes = 0;
    while (top >>= 1)
      max_idx++;
    if (ocb_lookup_l(ctx, max_idx) == ((void *)0))
      return 0;
    ctx->stream(in, out, num_blocks, ctx->keydec, (size_t)ctx->sess.blocks_processed + 1, ctx->sess.offset.c, (c2lean_arr_1 *)ctx->l, ctx->sess.checksum.c);
    processed_bytes = num_blocks * 16;
    in += processed_bytes;
    out += processed_bytes;
  } else {
    OCB_BLOCK tmp;
    for (i = ctx->sess.blocks_processed + 1; i <= all_num_blocks; i++) {
      OCB_BLOCK * lookup = ocb_lookup_l(ctx, ocb_ntz(i));
      if (lookup == ((void *)0))
        return 0;
      ((&ctx->sess.offset)->a[0] = (&ctx->sess.offset)->a[0] ^ (lookup)->a[0], (&ctx->sess.offset)->a[1] = (&ctx->sess.offset)->a[1] ^ (lookup)->a[1]);
      memcpy(tmp.c, in, 16);
      in += 16;
      ((&tmp)->a[0] = (&ctx->sess.offset)->a[0] ^ (&tmp)->a[0], (&tmp)->a[1] = (&ctx->sess.offset)->a[1] ^ (&tmp)->a[1]);
      ctx->decrypt(tmp.c, tmp.c, ctx->keydec);
      ((&tmp)->a[0] = (&ctx->sess.offset)->a[0] ^ (&tmp)->a[0], (&tmp)->a[1] = (&ctx->sess.offset)->a[1] ^ (&tmp)->a[1]);
      ((&ctx->sess.checksum)->a[0] = (&tmp)->a[0] ^ (&ctx->sess.checksum)->a[0], (&ctx->sess.checksum)->a[1] = (&tmp)->a[1] ^ (&ctx->sess.checksum)->a[1]);
      memcpy(out, tmp.c, 16);
      out += 16;
    }
  }
  last_len = len % 16;
  if (last_len > 0) {
    OCB_BLOCK pad;
    ((&ctx->sess.offset)->a[0] = (&ctx->sess.offset)->a[0] ^ (&ctx->l_star)->a[0], (&ctx->sess.offset)->a[1] = (&ctx->sess.offset)->a[1] ^ (&ctx->l_star)->a[1]);
    ctx->encrypt(ctx->sess.offset.c, pad.c, ctx->keyenc);
    ocb_block_xor(in, pad.c, last_len, out);
    memset(pad.c, 0, 16);
    memcpy(pad.c, out, last_len);
    pad.c[last_len] = 128;
    ((&ctx->sess.checksum)->a[0] = (&pad)->a[0] ^ (&ctx->sess.checksum)->a[0], (&ctx->sess.checksum)->a[1] = (&pad)->a[1] ^ (&ctx->sess.checksum)->a[1]);
  }
  ctx->sess.blocks_processed = all_num_blocks;
  return 1;
}

c_fn static int ocb_finish(OCB128_CONTEXT * ctx, unsigned char * tag, size_t len, int write) {
  OCB_BLOCK tmp;
  if (len > 16 || len < 1) {
    return -1;
  }
  ((&tmp)->a[0] = (&ctx->sess.checksum)->a[0] ^ (&ctx->sess.offset)->a[0], (&tmp)->a[1] = (&ctx->sess.checksum)->a[1] ^ (&ctx->sess.offset)->a[1]);
  ((&tmp)->a[0] = (&ctx->l_dollar)->a[0] ^ (&tmp)->a[0], (&tmp)->a[1] = (&ctx->l_dollar)->a[1] ^ (&tmp)->a[1]);
  ctx->encrypt(tmp.c, tmp.c, ctx->keyenc);
  ((&tmp)->a[0] = (&tmp)->a[0] ^ (&ctx->sess.sum)->a[0], (&tmp)->a[1] = (&tmp)->a[1] ^ (&ctx->sess.sum)->a[1]);
  if (write) {
    memcpy(tag, &tmp, len);
    return 1;
  } else {
    return CRYPTO_memcmp(&tmp, tag, len);
  }
}

c_fn int CRYPTO_ocb128_finish(OCB128_CONTEXT * ctx, const unsigned char * tag, size_t len) {
  return ocb_finish(ctx, (unsigned char *)tag, len, 0);
}

c_fn int CRYPTO_ocb128_tag(OCB128_CONTEXT * ctx, unsigned char * tag, size_t len) {
  return ocb_finish(ctx, tag, len, 1);
}

c_fn void CRYPTO_ocb128_cleanup(OCB128_CONTEXT * ctx) {
  if (ctx) {
    CRYPTO_clear_free(ctx->l, ctx->max_l_index * 16, "crypto/modes/ocb128.c", 562);
    OPENSSL_cleanse(ctx, (sizeof((*ctx))));
  }
}

c_tu_end sourceTU

end OpenSSL.CryptoModes.Ocb128
