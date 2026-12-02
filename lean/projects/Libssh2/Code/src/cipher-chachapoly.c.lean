import C99.DSL

set_option maxRecDepth 2000000
set_option maxHeartbeats 0

namespace Libssh2.CipherChachapoly

open C99

c_tu_begin sourceTU "src/cipher-chachapoly.c"


c_typedef unsigned long size_t;

c_typedef unsigned int __uint32_t;

c_pp "extern void * memset(void *, int, size_t) __attribute__((nothrow, nonnull(1)));"
c_proto extern void * memset(void * __s, int __c, size_t __n);

c_pp "extern void explicit_bzero(void *, size_t) __attribute__((nothrow, nonnull(1)));"
c_proto extern void explicit_bzero(void * __s, size_t __n);

c_typedef __uint32_t uint32_t;

c_typedef unsigned long long libssh2_uint64_t;

c_proto uint32_t ssh2_ntohu32(const unsigned char * buf);

c_proto void ssh2_store_u64(unsigned char * * buf, libssh2_uint64_t value);

c_typedef unsigned char u8;

c_typedef unsigned int u32;

c_struct chacha_ctx {
  u32 input[16];
};

c_proto void chacha_keysetup(struct chacha_ctx * x, const u8 * k, u32 kbits);

c_proto void chacha_ivsetup(struct chacha_ctx * x, const u8 * iv, const u8 * counter);

c_proto void chacha_encrypt_bytes(struct chacha_ctx * x, const u8 * m, u8 * c, size_t bytes);

c_proto void poly1305_auth(unsigned char * out, const unsigned char * m, size_t inlen, const unsigned char * key);

c_struct chachapoly_ctx {
  struct chacha_ctx main_ctx;
  struct chacha_ctx header_ctx;
};

c_proto int chachapoly_init(struct chachapoly_ctx * ctx, const unsigned char * key, size_t keylen);

c_proto int chachapoly_crypt(struct chachapoly_ctx * ctx, libssh2_uint64_t seqnr, unsigned char * dest, const unsigned char * src, size_t len, size_t aadlen, int do_encrypt);

c_proto int chachapoly_get_length(struct chachapoly_ctx * ctx, unsigned int * plenp, libssh2_uint64_t seqnr, const unsigned char * cp, size_t len);

c_fn static int chachapoly_timingsafe_bcmp(const void * b1, const void * b2, size_t n) {
  const unsigned char * p1 = b1;
  const unsigned char * p2 = b2;
  int ret = 0;
  for (; n > 0; n.-)
    ret |= *p1++ ^ *p2++;
  return ret != 0;
}

c_fn int chachapoly_init(struct chachapoly_ctx * ctx, const unsigned char * key, size_t keylen) {
  if (keylen != (32 + 32))
    return (-34);
  chacha_keysetup(&ctx->main_ctx, key, 256);
  chacha_keysetup(&ctx->header_ctx, key + 32, 256);
  return 0;
}

c_fn int chachapoly_crypt(struct chachapoly_ctx * ctx, libssh2_uint64_t seqnr, unsigned char * dest, const unsigned char * src, size_t len, size_t aadlen, int do_encrypt) {
  static const unsigned char one[8] = { 1, 0, 0, 0, 0, 0, 0, 0 };
  unsigned char seqbuf[8];
  unsigned char expected_tag[16];
  unsigned char poly_key[32];
  int r = (-12);
  unsigned char * ptr = ((void *)0);
  memset(poly_key, 0, (sizeof((poly_key))));
  ptr = &seqbuf[0];
  ssh2_store_u64(&ptr, seqnr);
  chacha_ivsetup(&ctx->main_ctx, seqbuf, ((void *)0));
  chacha_encrypt_bytes(&ctx->main_ctx, poly_key, poly_key, (sizeof((poly_key))));
  if (!do_encrypt) {
    const unsigned char * tag = src + aadlen + len;
    poly1305_auth(expected_tag, src, aadlen + len, poly_key);
    if (chachapoly_timingsafe_bcmp(expected_tag, tag, 16))
      goto out;
  }
  if (aadlen) {
    chacha_ivsetup(&ctx->header_ctx, seqbuf, ((void *)0));
    chacha_encrypt_bytes(&ctx->header_ctx, src, dest, aadlen);
  }
  chacha_ivsetup(&ctx->main_ctx, seqbuf, one);
  chacha_encrypt_bytes(&ctx->main_ctx, src + aadlen, dest + aadlen, len);
  if (do_encrypt)
    poly1305_auth(dest + aadlen + len, dest, aadlen + len, poly_key);
  r = 0;
  out:
  explicit_bzero(expected_tag, (sizeof((expected_tag))));
  explicit_bzero(seqbuf, (sizeof((seqbuf))));
  explicit_bzero(poly_key, (sizeof((poly_key))));
  return r;
}

c_fn int chachapoly_get_length(struct chachapoly_ctx * ctx, unsigned int * plenp, libssh2_uint64_t seqnr, const unsigned char * cp, size_t len) {
  unsigned char buf[4];
  unsigned char seqbuf[8];
  unsigned char * ptr = ((void *)0);
  if (len < 4)
    return -1;
  ptr = &seqbuf[0];
  ssh2_store_u64(&ptr, seqnr);
  chacha_ivsetup(&ctx->header_ctx, seqbuf, ((void *)0));
  chacha_encrypt_bytes(&ctx->header_ctx, cp, buf, 4);
  *plenp = ssh2_ntohu32(buf);
  return 0;
}

c_tu_end sourceTU

end Libssh2.CipherChachapoly
