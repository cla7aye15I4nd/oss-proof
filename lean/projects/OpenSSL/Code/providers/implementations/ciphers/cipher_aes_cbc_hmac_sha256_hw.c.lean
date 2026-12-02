import C99.DSL

set_option maxRecDepth 2000000
set_option maxHeartbeats 0

namespace OpenSSL.ProvidersImplementationsCiphers.CipherAesCbcHmacSha256Hw

open C99

c_tu_begin sourceTU "providers/implementations/ciphers/cipher_aes_cbc_hmac_sha256_hw.c"


c_typedef unsigned long size_t;

c_typedef unsigned char __uint8_t;

c_typedef unsigned int __uint32_t;

c_typedef unsigned long __uint64_t;

c_typedef __uint8_t uint8_t;

c_typedef __uint32_t uint32_t;

c_typedef __uint64_t uint64_t;

c_fwd struct ossl_lib_ctx_st;

c_typedef struct ossl_lib_ctx_st OSSL_LIB_CTX;

c_proto void OPENSSL_cleanse(void * ptr, size_t len);

c_pp "void OPENSSL_die(const char *, const char *, int) __attribute__((noreturn));"
c_proto void OPENSSL_die(const char * assertion, const char * file, int line);

c_pp "extern void * memcpy(void *restrict, const void *restrict, size_t) __attribute__((nothrow, nonnull(1, 2)));"
c_proto extern void * memcpy(void * __dest, const void * __src, size_t __n);

c_pp "extern void * memset(void *, int, size_t) __attribute__((nothrow, nonnull(1)));"
c_proto extern void * memset(void * __s, int __c, size_t __n);

c_typedef struct {
  unsigned char * out;
  const unsigned char * inp;
  size_t len;
  unsigned int interleave;
} EVP_CTRL_TLS1_1_MULTIBLOCK_PARAM;

c_global extern unsigned int OPENSSL_ia32cap_P[];

c_typedef void (*block128_f)(const unsigned char *, unsigned char *, const void *);

c_typedef void (*cbc128_f)(const unsigned char *, unsigned char *, size_t, const void *, unsigned char *, int);

c_typedef void (*ecb128_f)(const unsigned char *, unsigned char *, size_t, const void *, int);

c_typedef void (*ctr128_f)(const unsigned char *, unsigned char *, size_t, const void *, const unsigned char *);

c_fwd struct prov_cipher_hw_st;

c_typedef struct prov_cipher_hw_st PROV_CIPHER_HW;

c_fwd struct prov_cipher_ctx_st;

c_typedef struct prov_cipher_ctx_st PROV_CIPHER_CTX;

c_typedef_fn int PROV_CIPHER_HW_FN(PROV_CIPHER_CTX *, unsigned char *, const unsigned char *, size_t);

c_struct prov_cipher_ctx_st {
  unsigned char oiv[16];
  unsigned char buf[16];
  unsigned char iv[16];
  block128_f block;
  union {
    cbc128_f cbc;
    ctr128_f ctr;
    ecb128_f ecb;
  } stream;
  unsigned int mode;
  size_t keylen;
  size_t ivlen;
  size_t blocksize;
  size_t bufsz;
  unsigned int cts_mode;
  unsigned int pad : 1;
  unsigned int enc : 1;
  unsigned int iv_set : 1;
  unsigned int key_set : 1;
  unsigned int updated : 1;
  unsigned int variable_keylength : 1;
  unsigned int inverse_cipher : 1;
  unsigned int use_bits : 1;
  unsigned int tlsversion;
  unsigned char * tlsmac;
  int alloced;
  size_t tlsmacsize;
  int removetlspad;
  size_t removetlsfixed;
  unsigned int num;
  const PROV_CIPHER_HW * hw;
  const void * ks;
  OSSL_LIB_CTX * libctx;
};

c_struct prov_cipher_hw_st {
  int (*init)(PROV_CIPHER_CTX *, const uint8_t *, size_t);
  PROV_CIPHER_HW_FN * cipher;
  void (*copyctx)(PROV_CIPHER_CTX *, const PROV_CIPHER_CTX *);
};

c_struct aes_key_st {
  unsigned int rd_key[60];
  int rounds;
};

c_typedef struct aes_key_st AES_KEY;

c_proto int aesni_set_encrypt_key(const unsigned char * userKey, int bits, AES_KEY * key);

c_proto int aesni_set_decrypt_key(const unsigned char * userKey, int bits, AES_KEY * key);

c_proto void aesni_cbc_encrypt(const unsigned char * in, unsigned char * out, size_t length, const AES_KEY * key, unsigned char * ivec, int enc);

c_struct prov_cipher_hw_aes_hmac_sha_ctx_st {
  PROV_CIPHER_HW base;
  void (*init_mac_key)(void *, const unsigned char *, size_t);
  int (*set_tls1_aad)(void *, unsigned char *, int);
  int (*tls1_multiblock_max_bufsize)(void *);
  int (*tls1_multiblock_aad)(void *, EVP_CTRL_TLS1_1_MULTIBLOCK_PARAM *);
  int (*tls1_multiblock_encrypt)(void *, EVP_CTRL_TLS1_1_MULTIBLOCK_PARAM *);
};

c_typedef struct prov_cipher_hw_aes_hmac_sha_ctx_st PROV_CIPHER_HW_AES_HMAC_SHA;

c_typedef unsigned int SHA_LONG;

c_struct SHA256state_st {
  SHA_LONG h[8];
  SHA_LONG Nl;
  SHA_LONG Nh;
  SHA_LONG data[16];
  unsigned int num;
  unsigned int md_len;
};

c_typedef struct SHA256state_st SHA256_CTX;

c_proto extern int SHA256_Init(SHA256_CTX * c);

c_proto extern int SHA256_Update(SHA256_CTX * c, const void * data, size_t len);

c_proto extern int SHA256_Final(unsigned char * md, SHA256_CTX * c);

c_struct prov_aes_hmac_sha_ctx_st {
  PROV_CIPHER_CTX base;
  AES_KEY ks;
  size_t payload_length;
  union {
    unsigned int tls_ver;
    unsigned char tls_aad[16];
  } aux;
  const PROV_CIPHER_HW_AES_HMAC_SHA * hw;
  unsigned int multiblock_interleave;
  unsigned int multiblock_aad_packlen;
  size_t multiblock_max_send_fragment;
  size_t multiblock_encrypt_len;
  size_t tls_aad_pad;
};

c_typedef struct prov_aes_hmac_sha_ctx_st PROV_AES_HMAC_SHA_CTX;

c_struct prov_aes_hmac_sha256_ctx_st {
  PROV_AES_HMAC_SHA_CTX base_ctx;
  SHA256_CTX head;
  SHA256_CTX tail;
  SHA256_CTX md;
};

c_typedef struct prov_aes_hmac_sha256_ctx_st PROV_AES_HMAC_SHA256_CTX;

c_proto int RAND_bytes_ex(OSSL_LIB_CTX * ctx, unsigned char * buf, size_t num, unsigned int strength);

c_proto static inline unsigned int constant_time_msb(unsigned int a);

c_proto static inline unsigned int constant_time_lt(unsigned int a, unsigned int b);

c_proto static inline unsigned int constant_time_ge(unsigned int a, unsigned int b);

c_proto static inline unsigned int constant_time_select(unsigned int mask, unsigned int a, unsigned int b);

c_fn static inline unsigned int constant_time_msb(unsigned int a) {
  return 0 - (a >> ((sizeof((a))) * 8 - 1));
}

c_fn static inline unsigned int constant_time_lt(unsigned int a, unsigned int b) {
  return constant_time_msb(a ^ ((a ^ b) | ((a - b) ^ b)));
}

c_fn static inline unsigned int constant_time_ge(unsigned int a, unsigned int b) {
  return ~constant_time_lt(a, b);
}

c_fn static inline unsigned int value_barrier(unsigned int a) {
  unsigned int r;
  __asm__("" : "=r"(r) : "0"(a));
  return r;
}

c_fn static inline unsigned int constant_time_select(unsigned int mask, unsigned int a, unsigned int b) {
  return (value_barrier(mask) & a) | (value_barrier(~mask) & b);
}

c_proto void sha256_block_data_order(void * c, const void * p, size_t len);

c_proto int aesni_cbc_sha256_enc(const void * inp, void * out, size_t blocks, const AES_KEY * key, unsigned char * iv, SHA256_CTX * ctx, const void * in0);

c_fn int ossl_cipher_capable_aes_cbc_hmac_sha256(void) {
  return (OPENSSL_ia32cap_P[1] & (1 << (57 - 32))) && aesni_cbc_sha256_enc(((void *)0), ((void *)0), 0, ((void *)0), ((void *)0), ((void *)0), ((void *)0));
}

c_fn static int aesni_cbc_hmac_sha256_init_key(PROV_CIPHER_CTX * vctx, const unsigned char * key, size_t keylen) {
  int ret;
  PROV_AES_HMAC_SHA_CTX * ctx = (PROV_AES_HMAC_SHA_CTX *)vctx;
  PROV_AES_HMAC_SHA256_CTX * sctx = (PROV_AES_HMAC_SHA256_CTX *)vctx;
  if (ctx->base.enc)
    ret = aesni_set_encrypt_key(key, (int)(ctx->base.keylen * 8), &ctx->ks);
  else
    ret = aesni_set_decrypt_key(key, (int)(ctx->base.keylen * 8), &ctx->ks);
  SHA256_Init(&sctx->head);
  sctx->tail = sctx->head;
  sctx->md = sctx->head;
  ctx->payload_length = ((size_t)-1);
  vctx->removetlspad = 1;
  vctx->removetlsfixed = 32 + 16;
  return ret < 0 ? 0 : 1;
}

c_fn static void sha256_update(SHA256_CTX * c, const void * data, size_t len) {
  const unsigned char * ptr = data;
  size_t res;
  if ((res = c->num)) {
    res = (16 * 4) - res;
    if (len < res)
      res = len;
    SHA256_Update(c, ptr, res);
    ptr += res;
    len -= res;
  }
  res = len % (16 * 4);
  len -= res;
  if (len) {
    sha256_block_data_order(c, ptr, len / (16 * 4));
    ptr += len;
    c->Nh += (unsigned int)(len >> 29);
    c->Nl += (unsigned int)(len <<= 3);
    if (c->Nl < (unsigned int)len)
      c->Nh++;
  }
  if (res)
    SHA256_Update(c, ptr, res);
}

c_typedef struct {
  unsigned int A[8];
  unsigned int B[8];
  unsigned int C[8];
  unsigned int D[8];
  unsigned int E[8];
  unsigned int F[8];
  unsigned int G[8];
  unsigned int H[8];
} SHA256_MB_CTX;

c_typedef struct {
  const unsigned char * ptr;
  int blocks;
} HASH_DESC;

c_typedef struct {
  const unsigned char * inp;
  unsigned char * out;
  int blocks;
  uint64_t iv[2];
} CIPH_DESC;

c_proto void sha256_multi_block(SHA256_MB_CTX * arg0, const HASH_DESC * arg1, int arg2);

c_proto void aesni_multi_cbc_encrypt(CIPH_DESC * arg0, void * arg1, int arg2);

c_union c2lean_anon_1 {
  uint64_t q[16];
  uint32_t d[32];
  uint8_t c[128];
};

c_fn static size_t tls1_multi_block_encrypt(void * vctx, unsigned char * out, const unsigned char * inp, size_t inp_len, int n4x) {
  PROV_AES_HMAC_SHA_CTX * ctx = (PROV_AES_HMAC_SHA_CTX *)vctx;
  PROV_AES_HMAC_SHA256_CTX * sctx = (PROV_AES_HMAC_SHA256_CTX *)vctx;
  HASH_DESC hash_d[8];
  HASH_DESC edges[8];
  CIPH_DESC ciph_d[8];
  unsigned char storage[288];
  union c2lean_anon_1 blocks[8];
  SHA256_MB_CTX * mctx;
  unsigned int frag;
  unsigned int last;
  unsigned int packlen;
  unsigned int i;
  unsigned int x4 = 4 * n4x;
  unsigned int minblocks;
  unsigned int processed = 0;
  size_t ret = 0;
  uint8_t * IVs;
  uint64_t seqnum;
  if (RAND_bytes_ex(ctx->base.libctx, (IVs = blocks[0].c), 16 * x4, 0) <= 0)
    return 0;
  mctx = (SHA256_MB_CTX *)(storage + 32 - ((size_t)storage % 32));
  frag = (unsigned int)inp_len >> (1 + n4x);
  last = (unsigned int)inp_len + frag - (frag << (1 + n4x));
  if (last > frag && ((last + 13 + 9) % 64) < (x4 - 1)) {
    frag++;
    last -= x4 - 1;
  }
  packlen = 5 + 16 + ((frag + 32 + 16) & -16);
  hash_d[0].ptr = inp;
  ciph_d[0].inp = inp;
  ciph_d[0].out = out + 5 + 16;
  memcpy(ciph_d[0].out - 16, IVs, 16);
  memcpy(ciph_d[0].iv, IVs, 16);
  IVs += 16;
  for (i = 1; i < x4; i++) {
    ciph_d[i].inp = hash_d[i].ptr = hash_d[i - 1].ptr + frag;
    ciph_d[i].out = ciph_d[i - 1].out + packlen;
    memcpy(ciph_d[i].out - 16, IVs, 16);
    memcpy(ciph_d[i].iv, IVs, 16);
    IVs += 16;
  }
  memcpy(blocks[0].c, sctx->md.data, 8);
  seqnum = __c_stmt_expr({ uint64_t ret_ = (blocks[0].q[0]); __asm__("bswapq %0" : "+r"(ret_) : ); ret_; });
  for (i = 0; i < x4; i++) {
    unsigned int len = (i == (x4 - 1) ? last : frag);
    mctx->A[i] = sctx->md.h[0];
    mctx->B[i] = sctx->md.h[1];
    mctx->C[i] = sctx->md.h[2];
    mctx->D[i] = sctx->md.h[3];
    mctx->E[i] = sctx->md.h[4];
    mctx->F[i] = sctx->md.h[5];
    mctx->G[i] = sctx->md.h[6];
    mctx->H[i] = sctx->md.h[7];
    blocks[i].q[0] = __c_stmt_expr({ uint64_t ret_ = (seqnum + i); __asm__("bswapq %0" : "+r"(ret_) : ); ret_; });
    blocks[i].c[8] = ((uint8_t *)sctx->md.data)[8];
    blocks[i].c[9] = ((uint8_t *)sctx->md.data)[9];
    blocks[i].c[10] = ((uint8_t *)sctx->md.data)[10];
    blocks[i].c[11] = (uint8_t)(len >> 8);
    blocks[i].c[12] = (uint8_t)(len);
    memcpy(blocks[i].c + 13, hash_d[i].ptr, 64 - 13);
    hash_d[i].ptr += 64 - 13;
    hash_d[i].blocks = (len - (64 - 13)) / 64;
    edges[i].ptr = blocks[i].c;
    edges[i].blocks = 1;
  }
  sha256_multi_block(mctx, edges, n4x);
  minblocks = ((frag <= last ? frag : last) - (64 - 13)) / 64;
  if (minblocks > 2048 / 64) {
    for (i = 0; i < x4; i++) {
      edges[i].ptr = hash_d[i].ptr;
      edges[i].blocks = 2048 / 64;
      ciph_d[i].blocks = 2048 / 16;
    }
    do {
      sha256_multi_block(mctx, edges, n4x);
      aesni_multi_cbc_encrypt(ciph_d, &ctx->ks, n4x);
      for (i = 0; i < x4; i++) {
        edges[i].ptr = hash_d[i].ptr += 2048;
        hash_d[i].blocks -= 2048 / 64;
        edges[i].blocks = 2048 / 64;
        ciph_d[i].inp += 2048;
        ciph_d[i].out += 2048;
        ciph_d[i].blocks = 2048 / 16;
        memcpy(ciph_d[i].iv, ciph_d[i].out - 16, 16);
      }
      processed += 2048;
      minblocks -= 2048 / 64;
    } while (minblocks > 2048 / 64);
  }
  sha256_multi_block(mctx, hash_d, n4x);
  memset(blocks, 0, (sizeof((blocks))));
  for (i = 0; i < x4; i++) {
    unsigned int len = (i == (x4 - 1) ? last : frag);
    unsigned int off = hash_d[i].blocks * 64;
    const unsigned char * ptr = hash_d[i].ptr + off;
    off = (len - processed) - (64 - 13) - off;
    memcpy(blocks[i].c, ptr, off);
    blocks[i].c[off] = 128;
    len += 64 + 13;
    len *= 8;
    if (off < (64 - 8)) {
      blocks[i].d[15] = __c_stmt_expr({ uint32_t ret_ = (len); __asm__("bswapl %0" : "+r"(ret_) : ); ret_; });
      edges[i].blocks = 1;
    } else {
      blocks[i].d[31] = __c_stmt_expr({ uint32_t ret_ = (len); __asm__("bswapl %0" : "+r"(ret_) : ); ret_; });
      edges[i].blocks = 2;
    }
    edges[i].ptr = blocks[i].c;
  }
  sha256_multi_block(mctx, edges, n4x);
  memset(blocks, 0, (sizeof((blocks))));
  for (i = 0; i < x4; i++) {
    blocks[i].d[0] = __c_stmt_expr({ uint32_t ret_ = (mctx->A[i]); __asm__("bswapl %0" : "+r"(ret_) : ); ret_; });
    mctx->A[i] = sctx->tail.h[0];
    blocks[i].d[1] = __c_stmt_expr({ uint32_t ret_ = (mctx->B[i]); __asm__("bswapl %0" : "+r"(ret_) : ); ret_; });
    mctx->B[i] = sctx->tail.h[1];
    blocks[i].d[2] = __c_stmt_expr({ uint32_t ret_ = (mctx->C[i]); __asm__("bswapl %0" : "+r"(ret_) : ); ret_; });
    mctx->C[i] = sctx->tail.h[2];
    blocks[i].d[3] = __c_stmt_expr({ uint32_t ret_ = (mctx->D[i]); __asm__("bswapl %0" : "+r"(ret_) : ); ret_; });
    mctx->D[i] = sctx->tail.h[3];
    blocks[i].d[4] = __c_stmt_expr({ uint32_t ret_ = (mctx->E[i]); __asm__("bswapl %0" : "+r"(ret_) : ); ret_; });
    mctx->E[i] = sctx->tail.h[4];
    blocks[i].d[5] = __c_stmt_expr({ uint32_t ret_ = (mctx->F[i]); __asm__("bswapl %0" : "+r"(ret_) : ); ret_; });
    mctx->F[i] = sctx->tail.h[5];
    blocks[i].d[6] = __c_stmt_expr({ uint32_t ret_ = (mctx->G[i]); __asm__("bswapl %0" : "+r"(ret_) : ); ret_; });
    mctx->G[i] = sctx->tail.h[6];
    blocks[i].d[7] = __c_stmt_expr({ uint32_t ret_ = (mctx->H[i]); __asm__("bswapl %0" : "+r"(ret_) : ); ret_; });
    mctx->H[i] = sctx->tail.h[7];
    blocks[i].c[32] = 128;
    blocks[i].d[15] = __c_stmt_expr({ uint32_t ret_ = ((64 + 32) * 8); __asm__("bswapl %0" : "+r"(ret_) : ); ret_; });
    edges[i].ptr = blocks[i].c;
    edges[i].blocks = 1;
  }
  sha256_multi_block(mctx, edges, n4x);
  for (i = 0; i < x4; i++) {
    unsigned int len = (i == (x4 - 1) ? last : frag);
    unsigned int pad;
    unsigned int j;
    unsigned char * out0 = out;
    memcpy(ciph_d[i].out, ciph_d[i].inp, len - processed);
    ciph_d[i].inp = ciph_d[i].out;
    out += 5 + 16 + len;
    *(uint32_t *)(out + 0) = __c_stmt_expr({ uint32_t ret_ = (mctx->A[i]); __asm__("bswapl %0" : "+r"(ret_) : ); ret_; });
    *(uint32_t *)(out + 4) = __c_stmt_expr({ uint32_t ret_ = (mctx->B[i]); __asm__("bswapl %0" : "+r"(ret_) : ); ret_; });
    *(uint32_t *)(out + 8) = __c_stmt_expr({ uint32_t ret_ = (mctx->C[i]); __asm__("bswapl %0" : "+r"(ret_) : ); ret_; });
    *(uint32_t *)(out + 12) = __c_stmt_expr({ uint32_t ret_ = (mctx->D[i]); __asm__("bswapl %0" : "+r"(ret_) : ); ret_; });
    *(uint32_t *)(out + 16) = __c_stmt_expr({ uint32_t ret_ = (mctx->E[i]); __asm__("bswapl %0" : "+r"(ret_) : ); ret_; });
    *(uint32_t *)(out + 20) = __c_stmt_expr({ uint32_t ret_ = (mctx->F[i]); __asm__("bswapl %0" : "+r"(ret_) : ); ret_; });
    *(uint32_t *)(out + 24) = __c_stmt_expr({ uint32_t ret_ = (mctx->G[i]); __asm__("bswapl %0" : "+r"(ret_) : ); ret_; });
    *(uint32_t *)(out + 28) = __c_stmt_expr({ uint32_t ret_ = (mctx->H[i]); __asm__("bswapl %0" : "+r"(ret_) : ); ret_; });
    out += 32;
    len += 32;
    pad = 15 - len % 16;
    for (j = 0; j <= pad; j++)
      *(out++) = pad;
    len += pad + 1;
    ciph_d[i].blocks = (len - processed) / 16;
    len += 16;
    out0[0] = ((uint8_t *)sctx->md.data)[8];
    out0[1] = ((uint8_t *)sctx->md.data)[9];
    out0[2] = ((uint8_t *)sctx->md.data)[10];
    out0[3] = (uint8_t)(len >> 8);
    out0[4] = (uint8_t)(len);
    ret += len + 5;
    inp += frag;
  }
  aesni_multi_cbc_encrypt(ciph_d, &ctx->ks, n4x);
  OPENSSL_cleanse(blocks, (sizeof((blocks))));
  OPENSSL_cleanse(mctx, (sizeof((*mctx))));
  ctx->multiblock_encrypt_len = ret;
  return ret;
}

c_union c2lean_anon_2 {
  unsigned int u[8];
  unsigned char c[96];
};

c_union c2lean_anon_3 {
  unsigned int u[16];
  unsigned char c[64];
};

c_fn static int aesni_cbc_hmac_sha256_cipher(PROV_CIPHER_CTX * vctx, unsigned char * out, const unsigned char * in, size_t len) {
  PROV_AES_HMAC_SHA_CTX * ctx = (PROV_AES_HMAC_SHA_CTX *)vctx;
  PROV_AES_HMAC_SHA256_CTX * sctx = (PROV_AES_HMAC_SHA256_CTX *)vctx;
  unsigned int l;
  size_t plen = ctx->payload_length;
  size_t iv = 0;
  size_t aes_off = 0;
  size_t blocks;
  size_t sha_off = (16 * 4) - sctx->md.num;
  ctx->payload_length = ((size_t)-1);
  if (len % 16)
    return 0;
  if (ctx->base.enc) {
    if (plen == ((size_t)-1))
      plen = len;
    else
      if (len != ((plen + 32 + 16) & -16))
        return 0;
      else
        if (ctx->aux.tls_ver >= 770)
          iv = 16;
    if (((OPENSSL_ia32cap_P[2] & (1 << 29)) || ((OPENSSL_ia32cap_P[1] & (1 << (60 - 32))) && ((OPENSSL_ia32cap_P[1] & (1 << (43 - 32))) | (OPENSSL_ia32cap_P[0] & (1 << 30))))) && plen > (sha_off + iv) && (blocks = (plen - (sha_off + iv)) / (16 * 4))) {
      sha256_update(&sctx->md, in + iv, sha_off);
      (void)aesni_cbc_sha256_enc(in, out, blocks, &ctx->ks, ctx->base.iv, &sctx->md, in + iv + sha_off);
      blocks *= (16 * 4);
      aes_off += blocks;
      sha_off += blocks;
      sctx->md.Nh += (unsigned int)(blocks >> 29);
      sctx->md.Nl += (unsigned int)(blocks <<= 3);
      if (sctx->md.Nl < (unsigned int)blocks)
        sctx->md.Nh++;
    } else {
      sha_off = 0;
    }
    sha_off += iv;
    sha256_update(&sctx->md, in + sha_off, plen - sha_off);
    if (plen != len) {
      if (in != out)
        memcpy(out + aes_off, in + aes_off, plen - aes_off);
      SHA256_Final(out + plen, &sctx->md);
      sctx->md = sctx->tail;
      sha256_update(&sctx->md, out + plen, 32);
      SHA256_Final(out + plen, &sctx->md);
      plen += 32;
      for (l = (unsigned int)(len - plen - 1); plen < len; plen++)
        out[plen] = l;
      aesni_cbc_encrypt(out + aes_off, out + aes_off, len - aes_off, &ctx->ks, ctx->base.iv, 1);
    } else {
      aesni_cbc_encrypt(in + aes_off, out + aes_off, len - aes_off, &ctx->ks, ctx->base.iv, 1);
    }
  } else {
    union c2lean_anon_2 mac;
    union c2lean_anon_2 * pmac;
    pmac = (void *)(((size_t)mac.c + 63) & ((size_t)0 - 64));
    aesni_cbc_encrypt(in, out, len, &ctx->ks, ctx->base.iv, 0);
    if (plen != ((size_t)-1)) {
      size_t inp_len;
      size_t mask;
      size_t j;
      size_t i;
      unsigned int res;
      unsigned int maxpad;
      unsigned int pad;
      unsigned int bitlen;
      int ret = 1;
      union c2lean_anon_3 * data = (void *)sctx->md.data;
      if ((ctx->aux.tls_aad[plen - 4] << 8 | ctx->aux.tls_aad[plen - 3]) >= 770)
        iv = 16;
      if (len < (iv + 32 + 1))
        return 0;
      out += iv;
      len -= iv;
      pad = out[len - 1];
      maxpad = (unsigned int)(len - (32 + 1));
      maxpad |= (255 - maxpad) >> ((sizeof((maxpad))) * 8 - 8);
      maxpad &= 255;
      mask = constant_time_ge(maxpad, pad);
      ret &= mask;
      pad = constant_time_select((unsigned int)mask, pad, maxpad);
      inp_len = len - (32 + pad + 1);
      ctx->aux.tls_aad[plen - 2] = (unsigned char)(inp_len >> 8);
      ctx->aux.tls_aad[plen - 1] = (unsigned char)(inp_len);
      sctx->md = sctx->head;
      sha256_update(&sctx->md, ctx->aux.tls_aad, plen);
      len -= 32;
      if (len >= (256 + (16 * 4))) {
        j = (len - (256 + (16 * 4))) & (0 - (16 * 4));
        j += (16 * 4) - sctx->md.num;
        sha256_update(&sctx->md, out, j);
        out += j;
        len -= j;
        inp_len -= j;
      }
      bitlen = sctx->md.Nl + (unsigned int)(inp_len << 3);
      bitlen = __c_stmt_expr({ uint32_t ret_ = (bitlen); __asm__("bswapl %0" : "+r"(ret_) : ); ret_; });
      pmac->u[0] = 0;
      pmac->u[1] = 0;
      pmac->u[2] = 0;
      pmac->u[3] = 0;
      pmac->u[4] = 0;
      pmac->u[5] = 0;
      pmac->u[6] = 0;
      pmac->u[7] = 0;
      for (res = sctx->md.num, j = 0; j < len; j++) {
        size_t c = out[j];
        mask = (j - inp_len) >> ((sizeof((j))) * 8 - 8);
        c &= mask;
        c |= 128 & ~mask & ~((inp_len - j) >> ((sizeof((j))) * 8 - 8));
        data->c[res++] = (unsigned char)c;
        if (res != (16 * 4))
          continue;
        mask = 0 - ((inp_len + 7 - j) >> ((sizeof((j))) * 8 - 1));
        data->u[16 - 1] |= bitlen & mask;
        sha256_block_data_order(&sctx->md, data, 1);
        mask &= 0 - ((j - inp_len - 72) >> ((sizeof((j))) * 8 - 1));
        pmac->u[0] |= sctx->md.h[0] & mask;
        pmac->u[1] |= sctx->md.h[1] & mask;
        pmac->u[2] |= sctx->md.h[2] & mask;
        pmac->u[3] |= sctx->md.h[3] & mask;
        pmac->u[4] |= sctx->md.h[4] & mask;
        pmac->u[5] |= sctx->md.h[5] & mask;
        pmac->u[6] |= sctx->md.h[6] & mask;
        pmac->u[7] |= sctx->md.h[7] & mask;
        res = 0;
      }
      for (i = res; i < (16 * 4); i++, j++)
        data->c[i] = 0;
      if (res > (16 * 4) - 8) {
        mask = 0 - ((inp_len + 8 - j) >> ((sizeof((j))) * 8 - 1));
        data->u[16 - 1] |= bitlen & mask;
        sha256_block_data_order(&sctx->md, data, 1);
        mask &= 0 - ((j - inp_len - 73) >> ((sizeof((j))) * 8 - 1));
        pmac->u[0] |= sctx->md.h[0] & mask;
        pmac->u[1] |= sctx->md.h[1] & mask;
        pmac->u[2] |= sctx->md.h[2] & mask;
        pmac->u[3] |= sctx->md.h[3] & mask;
        pmac->u[4] |= sctx->md.h[4] & mask;
        pmac->u[5] |= sctx->md.h[5] & mask;
        pmac->u[6] |= sctx->md.h[6] & mask;
        pmac->u[7] |= sctx->md.h[7] & mask;
        memset(data, 0, (16 * 4));
        j += 64;
      }
      data->u[16 - 1] = bitlen;
      sha256_block_data_order(&sctx->md, data, 1);
      mask = 0 - ((j - inp_len - 73) >> ((sizeof((j))) * 8 - 1));
      pmac->u[0] |= sctx->md.h[0] & mask;
      pmac->u[1] |= sctx->md.h[1] & mask;
      pmac->u[2] |= sctx->md.h[2] & mask;
      pmac->u[3] |= sctx->md.h[3] & mask;
      pmac->u[4] |= sctx->md.h[4] & mask;
      pmac->u[5] |= sctx->md.h[5] & mask;
      pmac->u[6] |= sctx->md.h[6] & mask;
      pmac->u[7] |= sctx->md.h[7] & mask;
      pmac->u[0] = __c_stmt_expr({ uint32_t ret_ = (pmac->u[0]); __asm__("bswapl %0" : "+r"(ret_) : ); ret_; });
      pmac->u[1] = __c_stmt_expr({ uint32_t ret_ = (pmac->u[1]); __asm__("bswapl %0" : "+r"(ret_) : ); ret_; });
      pmac->u[2] = __c_stmt_expr({ uint32_t ret_ = (pmac->u[2]); __asm__("bswapl %0" : "+r"(ret_) : ); ret_; });
      pmac->u[3] = __c_stmt_expr({ uint32_t ret_ = (pmac->u[3]); __asm__("bswapl %0" : "+r"(ret_) : ); ret_; });
      pmac->u[4] = __c_stmt_expr({ uint32_t ret_ = (pmac->u[4]); __asm__("bswapl %0" : "+r"(ret_) : ); ret_; });
      pmac->u[5] = __c_stmt_expr({ uint32_t ret_ = (pmac->u[5]); __asm__("bswapl %0" : "+r"(ret_) : ); ret_; });
      pmac->u[6] = __c_stmt_expr({ uint32_t ret_ = (pmac->u[6]); __asm__("bswapl %0" : "+r"(ret_) : ); ret_; });
      pmac->u[7] = __c_stmt_expr({ uint32_t ret_ = (pmac->u[7]); __asm__("bswapl %0" : "+r"(ret_) : ); ret_; });
      len += 32;
      sctx->md = sctx->tail;
      sha256_update(&sctx->md, pmac->c, 32);
      SHA256_Final(pmac->c, &sctx->md);
      out += inp_len;
      len -= inp_len;
      {
        unsigned char * p = out + len - 1 - maxpad - 32;
        size_t off = out - p;
        unsigned int c;
        unsigned int cmask;
        for (res = 0, i = 0, j = 0; j < maxpad + 32; j++) {
          c = p[j];
          cmask = ((int)(j - off - 32)) >> ((sizeof(int)) * 8 - 1);
          res |= (c ^ pad) & ~cmask;
          cmask &= ((int)(off - 1 - j)) >> ((sizeof(int)) * 8 - 1);
          res |= (c ^ pmac->c[i]) & cmask;
          i += 1 & cmask;
        }
        res = 0 - ((0 - res) >> ((sizeof((res))) * 8 - 1));
        ret &= (int)~res;
      }
      return ret;
    } else {
      sha256_update(&sctx->md, out, len);
    }
  }
  return 1;
}

c_fn static void aesni_cbc_hmac_sha256_set_mac_key(void * vctx, const unsigned char * mackey, size_t len) {
  PROV_AES_HMAC_SHA256_CTX * ctx = (PROV_AES_HMAC_SHA256_CTX *)vctx;
  unsigned int i;
  unsigned char hmac_key[64];
  memset(hmac_key, 0, (sizeof((hmac_key))));
  if (len > (sizeof((hmac_key)))) {
    SHA256_Init(&ctx->head);
    sha256_update(&ctx->head, mackey, len);
    SHA256_Final(hmac_key, &ctx->head);
  } else {
    memcpy(hmac_key, mackey, len);
  }
  for (i = 0; i < (sizeof((hmac_key))); i++)
    hmac_key[i] ^= 54;
  SHA256_Init(&ctx->head);
  sha256_update(&ctx->head, hmac_key, (sizeof((hmac_key))));
  for (i = 0; i < (sizeof((hmac_key))); i++)
    hmac_key[i] ^= 54 ^ 92;
  SHA256_Init(&ctx->tail);
  sha256_update(&ctx->tail, hmac_key, (sizeof((hmac_key))));
  OPENSSL_cleanse(hmac_key, (sizeof((hmac_key))));
}

c_fn static int aesni_cbc_hmac_sha256_set_tls1_aad(void * vctx, unsigned char * aad_rec, int aad_len) {
  PROV_AES_HMAC_SHA_CTX * ctx = (PROV_AES_HMAC_SHA_CTX *)vctx;
  PROV_AES_HMAC_SHA256_CTX * sctx = (PROV_AES_HMAC_SHA256_CTX *)vctx;
  unsigned char * p = aad_rec;
  unsigned int len;
  if (aad_len != 13)
    return -1;
  len = p[aad_len - 2] << 8 | p[aad_len - 1];
  if (ctx->base.enc) {
    ctx->payload_length = len;
    if ((ctx->aux.tls_ver = p[aad_len - 4] << 8 | p[aad_len - 3]) >= 770) {
      if (len < 16)
        return 0;
      len -= 16;
      p[aad_len - 2] = len >> 8;
      p[aad_len - 1] = len;
    }
    sctx->md = sctx->head;
    sha256_update(&sctx->md, p, aad_len);
    ctx->tls_aad_pad = (int)(((len + 32 + 16) & -16) - len);
    return 1;
  } else {
    memcpy(ctx->aux.tls_aad, p, aad_len);
    ctx->payload_length = aad_len;
    ctx->tls_aad_pad = 32;
    return 1;
  }
}

c_fn static int aesni_cbc_hmac_sha256_tls1_multiblock_max_bufsize(void * vctx) {
  PROV_AES_HMAC_SHA_CTX * ctx = (PROV_AES_HMAC_SHA_CTX *)vctx;
  (void)((ctx->multiblock_max_send_fragment != 0) ? 0 : (OPENSSL_die("assertion failed: ctx->multiblock_max_send_fragment != 0", "providers/implementations/ciphers/cipher_aes_cbc_hmac_sha256_hw.c", 753), 1));
  return (int)(5 + 16 + (((int)ctx->multiblock_max_send_fragment + 32 + 16) & -16));
}

c_fn static int aesni_cbc_hmac_sha256_tls1_multiblock_aad(void * vctx, EVP_CTRL_TLS1_1_MULTIBLOCK_PARAM * param) {
  PROV_AES_HMAC_SHA_CTX * ctx = (PROV_AES_HMAC_SHA_CTX *)vctx;
  PROV_AES_HMAC_SHA256_CTX * sctx = (PROV_AES_HMAC_SHA256_CTX *)vctx;
  unsigned int n4x = 1;
  unsigned int x4;
  unsigned int frag;
  unsigned int last;
  unsigned int packlen;
  unsigned int inp_len;
  inp_len = param->inp[11] << 8 | param->inp[12];
  if (ctx->base.enc) {
    if ((param->inp[9] << 8 | param->inp[10]) < 770)
      return -1;
    if (inp_len) {
      if (inp_len < 4096)
        return 0;
      if (inp_len >= 8192 && OPENSSL_ia32cap_P[2] & (1 << 5))
        n4x = 2;
    } else
      if ((n4x = param->interleave / 4) && n4x <= 2)
        inp_len = (unsigned int)param->len;
      else
        return -1;
    sctx->md = sctx->head;
    sha256_update(&sctx->md, param->inp, 13);
    x4 = 4 * n4x;
    n4x += 1;
    frag = inp_len >> n4x;
    last = inp_len + frag - (frag << n4x);
    if (last > frag && ((last + 13 + 9) % 64 < (x4 - 1))) {
      frag++;
      last -= x4 - 1;
    }
    packlen = 5 + 16 + ((frag + 32 + 16) & -16);
    packlen = (packlen << n4x) - packlen;
    packlen += 5 + 16 + ((last + 32 + 16) & -16);
    param->interleave = x4;
    ctx->multiblock_interleave = x4;
    ctx->multiblock_aad_packlen = packlen;
    return 1;
  }
  return -1;
}

c_fn static int aesni_cbc_hmac_sha256_tls1_multiblock_encrypt(void * ctx, EVP_CTRL_TLS1_1_MULTIBLOCK_PARAM * param) {
  return (int)tls1_multi_block_encrypt(ctx, param->out, param->inp, param->len, param->interleave / 4);
}

c_global static const PROV_CIPHER_HW_AES_HMAC_SHA cipher_hw_aes_hmac_sha256 = { { aesni_cbc_hmac_sha256_init_key, aesni_cbc_hmac_sha256_cipher }, aesni_cbc_hmac_sha256_set_mac_key, aesni_cbc_hmac_sha256_set_tls1_aad, aesni_cbc_hmac_sha256_tls1_multiblock_max_bufsize, aesni_cbc_hmac_sha256_tls1_multiblock_aad, aesni_cbc_hmac_sha256_tls1_multiblock_encrypt };

c_fn const PROV_CIPHER_HW_AES_HMAC_SHA * ossl_prov_cipher_hw_aes_cbc_hmac_sha256(void) {
  return &cipher_hw_aes_hmac_sha256;
}

c_tu_end sourceTU

end OpenSSL.ProvidersImplementationsCiphers.CipherAesCbcHmacSha256Hw
