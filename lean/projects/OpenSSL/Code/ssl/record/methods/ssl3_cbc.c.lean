import C99.DSL

set_option maxRecDepth 2000000
set_option maxHeartbeats 0

namespace OpenSSL.SslRecordMethods.Ssl3Cbc

open C99

c_tu_begin sourceTU "ssl/record/methods/ssl3_cbc.c"


c_typedef unsigned long size_t;

c_pp "extern void * memcpy(void *restrict, const void *restrict, size_t) __attribute__((nothrow, nonnull(1, 2)));"
c_proto extern void * memcpy(void * __dest, const void * __src, size_t __n);

c_pp "extern void * memset(void *, int, size_t) __attribute__((nothrow, nonnull(1)));"
c_proto extern void * memset(void * __s, int __c, size_t __n);

c_typedef unsigned long __uintmax_t;

c_typedef __uintmax_t uintmax_t;

c_typedef uintmax_t ossl_uintmax_t;

c_fwd struct evp_md_st;

c_typedef struct evp_md_st EVP_MD;

c_fwd struct evp_md_ctx_st;

c_typedef struct evp_md_ctx_st EVP_MD_CTX;

c_fwd struct engine_st;

c_typedef struct engine_st ENGINE;

c_proto int EVP_MD_is_a(const EVP_MD * md, const char * name);

c_proto EVP_MD_CTX * EVP_MD_CTX_new(void);

c_proto void EVP_MD_CTX_free(EVP_MD_CTX * ctx);

c_proto int EVP_DigestInit_ex(EVP_MD_CTX * ctx, const EVP_MD * type, ENGINE * impl);

c_proto int EVP_DigestUpdate(EVP_MD_CTX * ctx, const void * d, size_t cnt);

c_proto int EVP_DigestFinal(EVP_MD_CTX * ctx, unsigned char * md, unsigned int * s);

c_typedef unsigned int MD5_LONG;

c_struct MD5state_st {
  MD5_LONG A;
  MD5_LONG B;
  MD5_LONG C;
  MD5_LONG D;
  MD5_LONG Nl;
  MD5_LONG Nh;
  MD5_LONG data[16];
  unsigned int num;
};

c_typedef struct MD5state_st MD5_CTX;

c_proto extern int MD5_Init(MD5_CTX * c);

c_proto extern void MD5_Transform(MD5_CTX * c, const unsigned char * b);

c_typedef unsigned int SHA_LONG;

c_struct SHAstate_st {
  SHA_LONG h0;
  SHA_LONG h1;
  SHA_LONG h2;
  SHA_LONG h3;
  SHA_LONG h4;
  SHA_LONG Nl;
  SHA_LONG Nh;
  SHA_LONG data[16];
  unsigned int num;
};

c_typedef struct SHAstate_st SHA_CTX;

c_proto extern int SHA1_Init(SHA_CTX * c);

c_proto extern void SHA1_Transform(SHA_CTX * c, const unsigned char * data);

c_struct SHA256state_st {
  SHA_LONG h[8];
  SHA_LONG Nl;
  SHA_LONG Nh;
  SHA_LONG data[16];
  unsigned int num;
  unsigned int md_len;
};

c_typedef struct SHA256state_st SHA256_CTX;

c_proto extern int SHA224_Init(SHA256_CTX * c);

c_proto extern int SHA256_Init(SHA256_CTX * c);

c_proto extern void SHA256_Transform(SHA256_CTX * c, const unsigned char * data);

c_typedef unsigned long long SHA_LONG64;

c_struct SHA512state_st {
  SHA_LONG64 h[8];
  SHA_LONG64 Nl;
  SHA_LONG64 Nh;
  union {
    SHA_LONG64 d[16];
    unsigned char p[128];
  } u;
  unsigned int num;
  unsigned int md_len;
};

c_typedef struct SHA512state_st SHA512_CTX;

c_proto extern int SHA384_Init(SHA512_CTX * c);

c_proto extern int SHA512_Init(SHA512_CTX * c);

c_proto extern void SHA512_Transform(SHA512_CTX * c, const unsigned char * data);

c_proto static inline unsigned int constant_time_select(unsigned int mask, unsigned int a, unsigned int b);

c_proto static inline unsigned char constant_time_select_8(unsigned char mask, unsigned char a, unsigned char b);

c_fn static inline size_t constant_time_msb_s(size_t a) {
  return 0 - (a >> ((sizeof((a))) * 8 - 1));
}

c_fn static inline size_t constant_time_lt_s(size_t a, size_t b) {
  return constant_time_msb_s(a ^ ((a ^ b) | ((a - b) ^ b)));
}

c_fn static inline size_t constant_time_ge_s(size_t a, size_t b) {
  return ~constant_time_lt_s(a, b);
}

c_fn static inline unsigned char constant_time_ge_8_s(size_t a, size_t b) {
  return (unsigned char)constant_time_ge_s(a, b);
}

c_fn static inline size_t constant_time_is_zero_s(size_t a) {
  return constant_time_msb_s(~a & (a - 1));
}

c_fn static inline size_t constant_time_eq_s(size_t a, size_t b) {
  return constant_time_is_zero_s(a ^ b);
}

c_fn static inline unsigned char constant_time_eq_8_s(size_t a, size_t b) {
  return (unsigned char)constant_time_eq_s(a, b);
}

c_fn static inline unsigned int value_barrier(unsigned int a) {
  unsigned int r;
  __asm__("" : "=r"(r) : "0"(a));
  return r;
}

c_fn static inline unsigned int constant_time_select(unsigned int mask, unsigned int a, unsigned int b) {
  return (value_barrier(mask) & a) | (value_barrier(~mask) & b);
}

c_fn static inline unsigned char constant_time_select_8(unsigned char mask, unsigned char a, unsigned char b) {
  return (unsigned char)constant_time_select(mask, a, b);
}

c_fn static void tls1_md5_final_raw(void * ctx, unsigned char * md_out) {
  MD5_CTX * md5 = ctx;
  (*((md_out)++) = (unsigned char)(md5->A), *((md_out)++) = (unsigned char)(md5->A >> 8), *((md_out)++) = (unsigned char)(md5->A >> 16), *((md_out)++) = (unsigned char)(md5->A >> 24));
  (*((md_out)++) = (unsigned char)(md5->B), *((md_out)++) = (unsigned char)(md5->B >> 8), *((md_out)++) = (unsigned char)(md5->B >> 16), *((md_out)++) = (unsigned char)(md5->B >> 24));
  (*((md_out)++) = (unsigned char)(md5->C), *((md_out)++) = (unsigned char)(md5->C >> 8), *((md_out)++) = (unsigned char)(md5->C >> 16), *((md_out)++) = (unsigned char)(md5->C >> 24));
  (*((md_out)++) = (unsigned char)(md5->D), *((md_out)++) = (unsigned char)(md5->D >> 8), *((md_out)++) = (unsigned char)(md5->D >> 16), *((md_out)++) = (unsigned char)(md5->D >> 24));
}

c_fn static void tls1_md5_transform(void * ctx, const unsigned char * block) {
  MD5_Transform(ctx, block);
}

c_fn static void tls1_sha1_final_raw(void * ctx, unsigned char * md_out) {
  SHA_CTX * sha1 = ctx;
  (*((md_out)++) = (unsigned char)(((sha1->h0) >> 24) & 255), *((md_out)++) = (unsigned char)(((sha1->h0) >> 16) & 255), *((md_out)++) = (unsigned char)(((sha1->h0) >> 8) & 255), *((md_out)++) = (unsigned char)(((sha1->h0)) & 255));
  (*((md_out)++) = (unsigned char)(((sha1->h1) >> 24) & 255), *((md_out)++) = (unsigned char)(((sha1->h1) >> 16) & 255), *((md_out)++) = (unsigned char)(((sha1->h1) >> 8) & 255), *((md_out)++) = (unsigned char)(((sha1->h1)) & 255));
  (*((md_out)++) = (unsigned char)(((sha1->h2) >> 24) & 255), *((md_out)++) = (unsigned char)(((sha1->h2) >> 16) & 255), *((md_out)++) = (unsigned char)(((sha1->h2) >> 8) & 255), *((md_out)++) = (unsigned char)(((sha1->h2)) & 255));
  (*((md_out)++) = (unsigned char)(((sha1->h3) >> 24) & 255), *((md_out)++) = (unsigned char)(((sha1->h3) >> 16) & 255), *((md_out)++) = (unsigned char)(((sha1->h3) >> 8) & 255), *((md_out)++) = (unsigned char)(((sha1->h3)) & 255));
  (*((md_out)++) = (unsigned char)(((sha1->h4) >> 24) & 255), *((md_out)++) = (unsigned char)(((sha1->h4) >> 16) & 255), *((md_out)++) = (unsigned char)(((sha1->h4) >> 8) & 255), *((md_out)++) = (unsigned char)(((sha1->h4)) & 255));
}

c_fn static void tls1_sha256_final_raw(void * ctx, unsigned char * md_out) {
  SHA256_CTX * sha256 = ctx;
  unsigned int i;
  for (i = 0; i < 8; i++)
    (*((md_out)++) = (unsigned char)(((sha256->h[i]) >> 24) & 255), *((md_out)++) = (unsigned char)(((sha256->h[i]) >> 16) & 255), *((md_out)++) = (unsigned char)(((sha256->h[i]) >> 8) & 255), *((md_out)++) = (unsigned char)(((sha256->h[i])) & 255));
}

c_fn static void tls1_sha512_final_raw(void * ctx, unsigned char * md_out) {
  SHA512_CTX * sha512 = ctx;
  unsigned int i;
  for (i = 0; i < 8; i++)
    (*((md_out)++) = (unsigned char)(((sha512->h[i]) >> 56) & 255), *((md_out)++) = (unsigned char)(((sha512->h[i]) >> 48) & 255), *((md_out)++) = (unsigned char)(((sha512->h[i]) >> 40) & 255), *((md_out)++) = (unsigned char)(((sha512->h[i]) >> 32) & 255), *((md_out)++) = (unsigned char)(((sha512->h[i]) >> 24) & 255), *((md_out)++) = (unsigned char)(((sha512->h[i]) >> 16) & 255), *((md_out)++) = (unsigned char)(((sha512->h[i]) >> 8) & 255), *((md_out)++) = (unsigned char)(((sha512->h[i])) & 255));
}

c_fn static void tls1_sha1_transform(void * ctx, const unsigned char * block) {
  SHA1_Transform(ctx, block);
}

c_fn static void tls1_sha256_transform(void * ctx, const unsigned char * block) {
  SHA256_Transform(ctx, block);
}

c_fn static void tls1_sha512_transform(void * ctx, const unsigned char * block) {
  SHA512_Transform(ctx, block);
}

c_union c2lean_anon_1 {
  double align;
  ossl_uintmax_t align_int;
  void * align_ptr;
  unsigned char c[216];
};

c_fn int ssl3_cbc_digest_record(const EVP_MD * md, unsigned char * md_out, size_t * md_out_size, const unsigned char * header, const unsigned char * data, size_t data_size, size_t data_plus_mac_plus_padding_size, const unsigned char * mac_secret, size_t mac_secret_length) {
  union c2lean_anon_1 md_state;
  void (*md_final_raw)(void *, unsigned char *);
  void (*md_transform)(void *, const unsigned char *);
  size_t md_size;
  size_t md_block_size = 64;
  size_t header_length;
  size_t variance_blocks;
  size_t len;
  size_t max_mac_bytes;
  size_t num_blocks;
  size_t num_starting_blocks;
  size_t k;
  size_t mac_end_offset;
  size_t c;
  size_t index_a;
  size_t index_b;
  size_t bits;
  unsigned char length_bytes[16];
  unsigned char hmac_pad[128];
  unsigned char first_block[128];
  unsigned char mac_out[64];
  size_t i;
  size_t j;
  unsigned int md_out_size_u;
  EVP_MD_CTX * md_ctx = ((void *)0);
  size_t md_length_size = 8;
  char length_is_big_endian = 1;
  int ret = 0;
  if (!__builtin_expect(!!((data_plus_mac_plus_padding_size < 1024 * 1024) != 0), 1))
    return 0;
  if (EVP_MD_is_a(md, "MD5")) {
    if (MD5_Init((MD5_CTX *)md_state.c) <= 0)
      return 0;
    md_final_raw = tls1_md5_final_raw;
    md_transform = tls1_md5_transform;
    md_size = 16;
    length_is_big_endian = 0;
  } else
    if (EVP_MD_is_a(md, "SHA1")) {
      if (SHA1_Init((SHA_CTX *)md_state.c) <= 0)
        return 0;
      md_final_raw = tls1_sha1_final_raw;
      md_transform = tls1_sha1_transform;
      md_size = 20;
    } else
      if (EVP_MD_is_a(md, "SHA2-224")) {
        if (SHA224_Init((SHA256_CTX *)md_state.c) <= 0)
          return 0;
        md_final_raw = tls1_sha256_final_raw;
        md_transform = tls1_sha256_transform;
        md_size = 224 / 8;
      } else
        if (EVP_MD_is_a(md, "SHA2-256")) {
          if (SHA256_Init((SHA256_CTX *)md_state.c) <= 0)
            return 0;
          md_final_raw = tls1_sha256_final_raw;
          md_transform = tls1_sha256_transform;
          md_size = 32;
        } else
          if (EVP_MD_is_a(md, "SHA2-384")) {
            if (SHA384_Init((SHA512_CTX *)md_state.c) <= 0)
              return 0;
            md_final_raw = tls1_sha512_final_raw;
            md_transform = tls1_sha512_transform;
            md_size = 384 / 8;
            md_block_size = 128;
            md_length_size = 16;
          } else
            if (EVP_MD_is_a(md, "SHA2-512")) {
              if (SHA512_Init((SHA512_CTX *)md_state.c) <= 0)
                return 0;
              md_final_raw = tls1_sha512_final_raw;
              md_transform = tls1_sha512_transform;
              md_size = 64;
              md_block_size = 128;
              md_length_size = 16;
            } else {
              if (md_out_size != ((void *)0))
                *md_out_size = 0;
              return __builtin_expect(!!((0) != 0), 1);
            }
  if (!__builtin_expect(!!((md_length_size <= 16) != 0), 1) || !__builtin_expect(!!((md_block_size <= 128) != 0), 1) || !__builtin_expect(!!((md_size <= 64) != 0), 1))
    return 0;
  header_length = 13;
  variance_blocks = ((255 + 1 + md_size + md_block_size - 1) / md_block_size) + 1;
  len = data_plus_mac_plus_padding_size + header_length;
  max_mac_bytes = len - md_size - 1;
  num_blocks = (max_mac_bytes + 1 + md_length_size + md_block_size - 1) / md_block_size;
  num_starting_blocks = 0;
  k = 0;
  mac_end_offset = data_size + header_length;
  c = mac_end_offset % md_block_size;
  index_a = mac_end_offset / md_block_size;
  index_b = (mac_end_offset + md_length_size) / md_block_size;
  if (num_blocks > variance_blocks) {
    num_starting_blocks = num_blocks - variance_blocks;
    k = md_block_size * num_starting_blocks;
  }
  bits = 8 * mac_end_offset;
  bits += 8 * md_block_size;
  memset(hmac_pad, 0, md_block_size);
  if (!__builtin_expect(!!((mac_secret_length <= (sizeof((hmac_pad)))) != 0), 1))
    return 0;
  memcpy(hmac_pad, mac_secret, mac_secret_length);
  for (i = 0; i < md_block_size; i++)
    hmac_pad[i] ^= 54;
  md_transform(md_state.c, hmac_pad);
  if (length_is_big_endian) {
    memset(length_bytes, 0, md_length_size - 4);
    length_bytes[md_length_size - 4] = (unsigned char)(bits >> 24);
    length_bytes[md_length_size - 3] = (unsigned char)(bits >> 16);
    length_bytes[md_length_size - 2] = (unsigned char)(bits >> 8);
    length_bytes[md_length_size - 1] = (unsigned char)bits;
  } else {
    memset(length_bytes, 0, md_length_size);
    length_bytes[md_length_size - 5] = (unsigned char)(bits >> 24);
    length_bytes[md_length_size - 6] = (unsigned char)(bits >> 16);
    length_bytes[md_length_size - 7] = (unsigned char)(bits >> 8);
    length_bytes[md_length_size - 8] = (unsigned char)bits;
  }
  if (k > 0) {
    memcpy(first_block, header, 13);
    memcpy(first_block + 13, data, md_block_size - 13);
    md_transform(md_state.c, first_block);
    for (i = 1; i < k / md_block_size; i++)
      md_transform(md_state.c, data + md_block_size * i - 13);
  }
  memset(mac_out, 0, (sizeof((mac_out))));
  for (i = num_starting_blocks; i <= num_starting_blocks + variance_blocks; i++) {
    unsigned char block[128];
    unsigned char is_block_a = constant_time_eq_8_s(i, index_a);
    unsigned char is_block_b = constant_time_eq_8_s(i, index_b);
    for (j = 0; j < md_block_size; j++) {
      unsigned char b = 0;
      unsigned char is_past_c;
      unsigned char is_past_cp1;
      if (k < header_length)
        b = header[k];
      else
        if (k < data_plus_mac_plus_padding_size + header_length)
          b = data[k - header_length];
      k++;
      is_past_c = is_block_a & constant_time_ge_8_s(j, c);
      is_past_cp1 = is_block_a & constant_time_ge_8_s(j, c + 1);
      b = constant_time_select_8(is_past_c, 128, b);
      b = b & ~is_past_cp1;
      b &= ~is_block_b | is_block_a;
      if (j >= md_block_size - md_length_size) {
        b = constant_time_select_8(is_block_b, length_bytes[j - (md_block_size - md_length_size)], b);
      }
      block[j] = b;
    }
    md_transform(md_state.c, block);
    md_final_raw(md_state.c, block);
    for (j = 0; j < md_size; j++)
      mac_out[j] |= block[j] & is_block_b;
  }
  md_ctx = EVP_MD_CTX_new();
  if (md_ctx == ((void *)0))
    goto err;
  if (EVP_DigestInit_ex(md_ctx, md, ((void *)0)) <= 0)
    goto err;
  for (i = 0; i < md_block_size; i++)
    hmac_pad[i] ^= 106;
  if (EVP_DigestUpdate(md_ctx, hmac_pad, md_block_size) <= 0 || EVP_DigestUpdate(md_ctx, mac_out, md_size) <= 0)
    goto err;
  ret = EVP_DigestFinal(md_ctx, md_out, &md_out_size_u);
  if (ret && md_out_size)
    *md_out_size = md_out_size_u;
  ret = 1;
  err:
  EVP_MD_CTX_free(md_ctx);
  return ret;
}

c_tu_end sourceTU

end OpenSSL.SslRecordMethods.Ssl3Cbc
