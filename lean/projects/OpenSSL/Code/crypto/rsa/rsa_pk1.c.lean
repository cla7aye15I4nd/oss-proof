import C99.DSL

set_option maxRecDepth 2000000
set_option maxHeartbeats 0

namespace OpenSSL.CryptoRsa.RsaPk1

open C99

c_tu_begin sourceTU "crypto/rsa/rsa_pk1.c"


c_typedef unsigned long size_t;

c_typedef unsigned short __uint16_t;

c_pp "extern void * memcpy(void *restrict, const void *restrict, size_t) __attribute__((nothrow, nonnull(1, 2)));"
c_proto extern void * memcpy(void * __dest, const void * __src, size_t __n);

c_pp "extern void * memset(void *, int, size_t) __attribute__((nothrow, nonnull(1)));"
c_proto extern void * memset(void * __s, int __c, size_t __n);

c_typedef __uint16_t uint16_t;

c_proto static inline unsigned int constant_time_msb(unsigned int a);

c_proto static inline unsigned int constant_time_lt(unsigned int a, unsigned int b);

c_proto static inline unsigned int constant_time_ge(unsigned int a, unsigned int b);

c_proto static inline unsigned int constant_time_is_zero(unsigned int a);

c_proto static inline unsigned char constant_time_is_zero_8(unsigned int a);

c_proto static inline unsigned int constant_time_eq(unsigned int a, unsigned int b);

c_proto static inline unsigned int constant_time_select(unsigned int mask, unsigned int a, unsigned int b);

c_proto static inline unsigned char constant_time_select_8(unsigned char mask, unsigned char a, unsigned char b);

c_proto static inline int constant_time_select_int(unsigned int mask, int a, int b);

c_fn static inline unsigned int constant_time_msb(unsigned int a) {
  return 0 - (a >> ((sizeof((a))) * 8 - 1));
}

c_fn static inline unsigned int constant_time_lt(unsigned int a, unsigned int b) {
  return constant_time_msb(a ^ ((a ^ b) | ((a - b) ^ b)));
}

c_fn static inline unsigned int constant_time_ge(unsigned int a, unsigned int b) {
  return ~constant_time_lt(a, b);
}

c_fn static inline unsigned int constant_time_is_zero(unsigned int a) {
  return constant_time_msb(~a & (a - 1));
}

c_fn static inline unsigned char constant_time_is_zero_8(unsigned int a) {
  return (unsigned char)constant_time_is_zero(a);
}

c_fn static inline unsigned int constant_time_eq(unsigned int a, unsigned int b) {
  return constant_time_is_zero(a ^ b);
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

c_fn static inline int constant_time_select_int(unsigned int mask, int a, int b) {
  return (int)constant_time_select(mask, (unsigned int)(a), (unsigned int)(b));
}

c_proto void err_clear_last_constant_time(int clear);

c_fwd struct evp_md_st;

c_typedef struct evp_md_st EVP_MD;

c_fwd struct hmac_ctx_st;

c_typedef struct hmac_ctx_st HMAC_CTX;

c_fwd struct engine_st;

c_typedef struct engine_st ENGINE;

c_fwd struct ossl_lib_ctx_st;

c_typedef struct ossl_lib_ctx_st OSSL_LIB_CTX;

c_pp "void * CRYPTO_malloc(size_t, const char *, int) __attribute__((malloc));"
c_proto void * CRYPTO_malloc(size_t num, const char * file, int line);

c_proto void CRYPTO_free(void * ptr, const char * file, int line);

c_proto void CRYPTO_clear_free(void * ptr, size_t num, const char * file, int line);

c_proto EVP_MD * EVP_MD_fetch(OSSL_LIB_CTX * ctx, const char * algorithm, const char * properties);

c_proto void EVP_MD_free(EVP_MD * md);

c_proto int RAND_priv_bytes_ex(OSSL_LIB_CTX * ctx, unsigned char * buf, size_t num, unsigned int strength);

c_proto int RAND_bytes_ex(OSSL_LIB_CTX * ctx, unsigned char * buf, size_t num, unsigned int strength);

c_proto extern HMAC_CTX * HMAC_CTX_new(void);

c_proto extern void HMAC_CTX_free(HMAC_CTX * ctx);

c_proto extern int HMAC_Init_ex(HMAC_CTX * ctx, const void * key, int len, const EVP_MD * md, ENGINE * impl);

c_proto extern int HMAC_Update(HMAC_CTX * ctx, const unsigned char * data, size_t len);

c_proto extern int HMAC_Final(HMAC_CTX * ctx, unsigned char * md, unsigned int * len);

c_proto void ERR_new(void);

c_proto void ERR_set_debug(const char * file, int line, const char * func);

c_proto void ERR_set_error(int lib, int reason, const char * fmt, ...);

c_proto int ossl_rsa_padding_add_PKCS1_type_2_ex(OSSL_LIB_CTX * libctx, unsigned char * to, int tlen, const unsigned char * from, int flen);

c_fn int RSA_padding_add_PKCS1_type_1(unsigned char * to, int tlen, const unsigned char * from, int flen) {
  int j;
  unsigned char * p;
  if (flen > (tlen - 11)) {
    (ERR_new(), ERR_set_debug("crypto/rsa/rsa_pk1.c", 38, __func__), ERR_set_error)((4), (110), ((void *)0));
    return 0;
  }
  p = (unsigned char *)to;
  *(p++) = 0;
  *(p++) = 1;
  j = tlen - 3 - flen;
  memset(p, 255, j);
  p += j;
  *(p++) = '\x00';
  memcpy(p, from, (unsigned int)flen);
  return 1;
}

c_fn int RSA_padding_check_PKCS1_type_1(unsigned char * to, int tlen, const unsigned char * from, int flen, int num) {
  int i;
  int j;
  const unsigned char * p;
  p = from;
  if (num < 11)
    return -1;
  if (num == flen) {
    if ((*p++) != 0) {
      (ERR_new(), ERR_set_debug("crypto/rsa/rsa_pk1.c", 78, __func__), ERR_set_error)((4), (138), ((void *)0));
      return -1;
    }
    flen.-;
  }
  if ((num != (flen + 1)) || (*(p++) != 1)) {
    (ERR_new(), ERR_set_debug("crypto/rsa/rsa_pk1.c", 85, __func__), ERR_set_error)((4), (106), ((void *)0));
    return -1;
  }
  j = flen - 1;
  for (i = 0; i < j; i++) {
    if (*p != 255) {
      if (*p == 0) {
        p++;
        break;
      } else {
        (ERR_new(), ERR_set_debug("crypto/rsa/rsa_pk1.c", 97, __func__), ERR_set_error)((4), (102), ((void *)0));
        return -1;
      }
    }
    p++;
  }
  if (i == j) {
    (ERR_new(), ERR_set_debug("crypto/rsa/rsa_pk1.c", 105, __func__), ERR_set_error)((4), (113), ((void *)0));
    return -1;
  }
  if (i < 8) {
    (ERR_new(), ERR_set_debug("crypto/rsa/rsa_pk1.c", 110, __func__), ERR_set_error)((4), (103), ((void *)0));
    return -1;
  }
  i++;
  j -= i;
  if (j > tlen) {
    (ERR_new(), ERR_set_debug("crypto/rsa/rsa_pk1.c", 116, __func__), ERR_set_error)((4), (109), ((void *)0));
    return -1;
  }
  memcpy(to, p, (unsigned int)j);
  return j;
}

c_fn int ossl_rsa_padding_add_PKCS1_type_2_ex(OSSL_LIB_CTX * libctx, unsigned char * to, int tlen, const unsigned char * from, int flen) {
  int i;
  int j;
  unsigned char * p;
  if (flen > (tlen - 11)) {
    (ERR_new(), ERR_set_debug("crypto/rsa/rsa_pk1.c", 132, __func__), ERR_set_error)((4), (110), ((void *)0));
    return 0;
  } else
    if (flen < 0) {
      (ERR_new(), ERR_set_debug("crypto/rsa/rsa_pk1.c", 135, __func__), ERR_set_error)((4), (181), ((void *)0));
      return 0;
    }
  p = (unsigned char *)to;
  *(p++) = 0;
  *(p++) = 2;
  j = tlen - 3 - flen;
  if (RAND_bytes_ex(libctx, p, j, 0) <= 0)
    return 0;
  for (i = 0; i < j; i++) {
    if (*p == '\x00')
      do {
        if (RAND_bytes_ex(libctx, p, 1, 0) <= 0)
          return 0;
      } while (*p == '\x00');
    p++;
  }
  *(p++) = '\x00';
  memcpy(p, from, (unsigned int)flen);
  return 1;
}

c_fn int RSA_padding_add_PKCS1_type_2(unsigned char * to, int tlen, const unsigned char * from, int flen) {
  return ossl_rsa_padding_add_PKCS1_type_2_ex(((void *)0), to, tlen, from, flen);
}

c_fn int RSA_padding_check_PKCS1_type_2(unsigned char * to, int tlen, const unsigned char * from, int flen, int num) {
  int i;
  unsigned char * em = ((void *)0);
  unsigned int good;
  unsigned int found_zero_byte;
  unsigned int mask;
  int zero_index = 0;
  int msg_index;
  int mlen = -1;
  if (tlen <= 0 || flen <= 0)
    return -1;
  if (flen > num || num < 11) {
    (ERR_new(), ERR_set_debug("crypto/rsa/rsa_pk1.c", 189, __func__), ERR_set_error)((4), (159), ((void *)0));
    return -1;
  }
  em = CRYPTO_malloc(num, "crypto/rsa/rsa_pk1.c", 193);
  if (em == ((void *)0))
    return -1;
  for (from += flen, em += num, i = 0; i < num; i++) {
    mask = ~constant_time_is_zero(flen);
    flen -= 1 & mask;
    from -= 1 & mask;
    *.-em = *from & mask;
  }
  good = constant_time_is_zero(em[0]);
  good &= constant_time_eq(em[1], 2);
  found_zero_byte = 0;
  for (i = 2; i < num; i++) {
    unsigned int equals0 = constant_time_is_zero(em[i]);
    zero_index = constant_time_select_int(~found_zero_byte & equals0, i, zero_index);
    found_zero_byte |= equals0;
  }
  good &= constant_time_ge(zero_index, 2 + 8);
  msg_index = zero_index + 1;
  mlen = num - msg_index;
  good &= constant_time_ge(tlen, mlen);
  tlen = constant_time_select_int(constant_time_lt(num - 11, tlen), num - 11, tlen);
  for (msg_index = 1; msg_index < num - 11; msg_index <<= 1) {
    mask = ~constant_time_eq(msg_index & (num - 11 - mlen), 0);
    for (i = 11; i < num - msg_index; i++)
      em[i] = constant_time_select_8(mask, em[i + msg_index], em[i]);
  }
  for (i = 0; i < tlen; i++) {
    mask = good & constant_time_lt(i, mlen);
    to[i] = constant_time_select_8(mask, em[i + 11], to[i]);
  }
  CRYPTO_clear_free(em, num, "crypto/rsa/rsa_pk1.c", 263);
  (ERR_new(), ERR_set_debug("crypto/rsa/rsa_pk1.c", 270, __func__), ERR_set_error)((4), (159), ((void *)0));
  err_clear_last_constant_time(1 & good);
  return constant_time_select_int(good, mlen, -1);
}

c_fn static int ossl_rsa_prf(OSSL_LIB_CTX * ctx, unsigned char * to, int tlen, const char * label, int llen, const unsigned char * kdk, uint16_t bitlen) {
  int pos;
  int ret = -1;
  uint16_t iter = 0;
  unsigned char be_iter[2];
  unsigned char be_bitlen[2];
  HMAC_CTX * hmac = ((void *)0);
  EVP_MD * md = ((void *)0);
  unsigned char hmac_out[32];
  unsigned int md_len;
  if (tlen * 8 != bitlen) {
    (ERR_new(), ERR_set_debug("crypto/rsa/rsa_pk1.c", 294, __func__), ERR_set_error)((4), ((259 | ((1 << 18L) | (2 << 18L)))), ((void *)0));
    return ret;
  }
  be_bitlen[0] = (bitlen >> 8) & 255;
  be_bitlen[1] = bitlen & 255;
  hmac = HMAC_CTX_new();
  if (hmac == ((void *)0)) {
    (ERR_new(), ERR_set_debug("crypto/rsa/rsa_pk1.c", 303, __func__), ERR_set_error)((4), ((259 | ((1 << 18L) | (2 << 18L)))), ((void *)0));
    goto err;
  }
  md = EVP_MD_fetch(ctx, "sha256", ((void *)0));
  if (md == ((void *)0)) {
    (ERR_new(), ERR_set_debug("crypto/rsa/rsa_pk1.c", 316, __func__), ERR_set_error)((4), ((259 | ((1 << 18L) | (2 << 18L)))), ((void *)0));
    goto err;
  }
  if (HMAC_Init_ex(hmac, kdk, 32, md, ((void *)0)) <= 0) {
    (ERR_new(), ERR_set_debug("crypto/rsa/rsa_pk1.c", 321, __func__), ERR_set_error)((4), ((259 | ((1 << 18L) | (2 << 18L)))), ((void *)0));
    goto err;
  }
  for (pos = 0; pos < tlen; pos += 32, iter++) {
    if (HMAC_Init_ex(hmac, ((void *)0), 0, ((void *)0), ((void *)0)) <= 0) {
      (ERR_new(), ERR_set_debug("crypto/rsa/rsa_pk1.c", 327, __func__), ERR_set_error)((4), ((259 | ((1 << 18L) | (2 << 18L)))), ((void *)0));
      goto err;
    }
    be_iter[0] = (iter >> 8) & 255;
    be_iter[1] = iter & 255;
    if (HMAC_Update(hmac, be_iter, (sizeof((be_iter)))) <= 0) {
      (ERR_new(), ERR_set_debug("crypto/rsa/rsa_pk1.c", 335, __func__), ERR_set_error)((4), ((259 | ((1 << 18L) | (2 << 18L)))), ((void *)0));
      goto err;
    }
    if (HMAC_Update(hmac, (unsigned char *)label, llen) <= 0) {
      (ERR_new(), ERR_set_debug("crypto/rsa/rsa_pk1.c", 339, __func__), ERR_set_error)((4), ((259 | ((1 << 18L) | (2 << 18L)))), ((void *)0));
      goto err;
    }
    if (HMAC_Update(hmac, be_bitlen, (sizeof((be_bitlen)))) <= 0) {
      (ERR_new(), ERR_set_debug("crypto/rsa/rsa_pk1.c", 343, __func__), ERR_set_error)((4), ((259 | ((1 << 18L) | (2 << 18L)))), ((void *)0));
      goto err;
    }
    md_len = 32;
    if (pos + 32 > tlen) {
      if (HMAC_Final(hmac, hmac_out, &md_len) <= 0) {
        (ERR_new(), ERR_set_debug("crypto/rsa/rsa_pk1.c", 355, __func__), ERR_set_error)((4), ((259 | ((1 << 18L) | (2 << 18L)))), ((void *)0));
        goto err;
      }
      memcpy(to + pos, hmac_out, tlen - pos);
    } else {
      if (HMAC_Final(hmac, to + pos, &md_len) <= 0) {
        (ERR_new(), ERR_set_debug("crypto/rsa/rsa_pk1.c", 361, __func__), ERR_set_error)((4), ((259 | ((1 << 18L) | (2 << 18L)))), ((void *)0));
        goto err;
      }
    }
  }
  ret = 0;
  err:
  HMAC_CTX_free(hmac);
  EVP_MD_free(md);
  return ret;
}

c_fn int ossl_rsa_padding_check_PKCS1_type_2(OSSL_LIB_CTX * ctx, unsigned char * to, int tlen, const unsigned char * from, int flen, int num, unsigned char * kdk) {
  unsigned char * synthetic = ((void *)0);
  int synthetic_length;
  uint16_t len_candidate;
  unsigned char candidate_lengths[256];
  uint16_t len_mask;
  uint16_t max_sep_offset;
  int synth_msg_index = 0;
  int ret = -1;
  int i;
  int j;
  unsigned int good;
  unsigned int found_zero_byte;
  int zero_index = 0;
  int msg_index;
  if (num != flen || tlen <= 0 || flen <= 0) {
    (ERR_new(), ERR_set_debug("crypto/rsa/rsa_pk1.c", 419, __func__), ERR_set_error)((4), ((259 | ((1 << 18L) | (2 << 18L)))), ((void *)0));
    return -1;
  }
  synthetic = CRYPTO_malloc(flen, "crypto/rsa/rsa_pk1.c", 424);
  if (synthetic == ((void *)0)) {
    (ERR_new(), ERR_set_debug("crypto/rsa/rsa_pk1.c", 426, __func__), ERR_set_error)((4), ((256 | ((1 << 18L) | (2 << 18L)))), ((void *)0));
    return -1;
  }
  if (ossl_rsa_prf(ctx, synthetic, flen, "message", 7, kdk, flen * 8) < 0)
    goto err;
  if (ossl_rsa_prf(ctx, candidate_lengths, (sizeof((candidate_lengths))), "length", 6, kdk, 128 * (sizeof((len_candidate))) * 8) < 0)
    goto err;
  len_mask = max_sep_offset = flen - 2 - 8;
  len_mask |= len_mask >> 1;
  len_mask |= len_mask >> 2;
  len_mask |= len_mask >> 4;
  len_mask |= len_mask >> 8;
  synthetic_length = 0;
  for (i = 0; i < 128 * (int)(sizeof((len_candidate))); i += (sizeof((len_candidate)))) {
    len_candidate = (candidate_lengths[i] << 8) | candidate_lengths[i + 1];
    len_candidate &= len_mask;
    synthetic_length = constant_time_select_int(constant_time_lt(len_candidate, max_sep_offset), len_candidate, synthetic_length);
  }
  synth_msg_index = flen - synthetic_length;
  good = constant_time_is_zero(from[0]);
  good &= constant_time_eq(from[1], 2);
  found_zero_byte = 0;
  for (i = 2; i < flen; i++) {
    unsigned int equals0 = constant_time_is_zero(from[i]);
    zero_index = constant_time_select_int(~found_zero_byte & equals0, i, zero_index);
    found_zero_byte |= equals0;
  }
  good &= constant_time_ge(zero_index, 2 + 8);
  msg_index = zero_index + 1;
  good &= constant_time_ge(tlen, num - msg_index);
  msg_index = constant_time_select_int(good, msg_index, synth_msg_index);
  for (i = msg_index, j = 0; i < flen && j < tlen; i++, j++)
    to[j] = constant_time_select_8(good, from[i], synthetic[i]);
  ret = j;
  err:
  if (ret < 0)
    (ERR_new(), ERR_set_debug("crypto/rsa/rsa_pk1.c", 520, __func__), ERR_set_error)((4), ((259 | ((1 << 18L) | (2 << 18L)))), ((void *)0));
  CRYPTO_free(synthetic, "crypto/rsa/rsa_pk1.c", 521);
  return ret;
}

c_fn int ossl_rsa_padding_check_PKCS1_type_2_TLS(OSSL_LIB_CTX * libctx, unsigned char * to, size_t tlen, const unsigned char * from, size_t flen, int client_version, int alt_version) {
  unsigned int i;
  unsigned int good;
  unsigned int version_good;
  unsigned char rand_premaster_secret[48];
  if (flen < 11 + 48 || tlen < 48) {
    (ERR_new(), ERR_set_debug("crypto/rsa/rsa_pk1.c", 561, __func__), ERR_set_error)((4), (159), ((void *)0));
    return -1;
  }
  if (RAND_priv_bytes_ex(libctx, rand_premaster_secret, (sizeof((rand_premaster_secret))), 0) <= 0) {
    (ERR_new(), ERR_set_debug("crypto/rsa/rsa_pk1.c", 572, __func__), ERR_set_error)((4), ((259 | ((1 << 18L) | (2 << 18L)))), ((void *)0));
    return -1;
  }
  good = constant_time_is_zero(from[0]);
  good &= constant_time_eq(from[1], 2);
  for (i = 2; i < flen - 48 - 1; i++)
    good &= ~constant_time_is_zero_8(from[i]);
  good &= constant_time_is_zero_8(from[flen - 48 - 1]);
  version_good = constant_time_eq(from[flen - 48], (client_version >> 8) & 255);
  version_good &= constant_time_eq(from[flen - 48 + 1], client_version & 255);
  if (alt_version > 0) {
    unsigned int workaround_good;
    workaround_good = constant_time_eq(from[flen - 48], (alt_version >> 8) & 255);
    workaround_good &= constant_time_eq(from[flen - 48 + 1], alt_version & 255);
    version_good |= workaround_good;
  }
  good &= version_good;
  for (i = 0; i < 48; i++) {
    to[i] = constant_time_select_8(good, from[flen - 48 + i], rand_premaster_secret[i]);
  }
  return 48;
}

c_tu_end sourceTU

end OpenSSL.CryptoRsa.RsaPk1
