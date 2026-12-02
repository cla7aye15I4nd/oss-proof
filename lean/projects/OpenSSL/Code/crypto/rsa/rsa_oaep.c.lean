import C99.DSL

set_option maxRecDepth 2000000
set_option maxHeartbeats 0

namespace OpenSSL.CryptoRsa.RsaOaep

open C99

c_tu_begin sourceTU "crypto/rsa/rsa_oaep.c"


c_typedef unsigned long size_t;

c_pp "extern void * memcpy(void *restrict, const void *restrict, size_t) __attribute__((nothrow, nonnull(1, 2)));"
c_proto extern void * memcpy(void * __dest, const void * __src, size_t __n);

c_pp "extern void * memset(void *, int, size_t) __attribute__((nothrow, nonnull(1)));"
c_proto extern void * memset(void * __s, int __c, size_t __n);

c_proto static inline unsigned int constant_time_msb(unsigned int a);

c_proto static inline unsigned int constant_time_lt(unsigned int a, unsigned int b);

c_proto static inline unsigned int constant_time_ge(unsigned int a, unsigned int b);

c_proto static inline unsigned int constant_time_is_zero(unsigned int a);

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

c_fwd struct evp_md_ctx_st;

c_typedef struct evp_md_ctx_st EVP_MD_CTX;

c_fwd struct engine_st;

c_typedef struct engine_st ENGINE;

c_fwd struct ossl_lib_ctx_st;

c_typedef struct ossl_lib_ctx_st OSSL_LIB_CTX;

c_pp "void * CRYPTO_malloc(size_t, const char *, int) __attribute__((malloc));"
c_proto void * CRYPTO_malloc(size_t num, const char * file, int line);

c_proto void CRYPTO_clear_free(void * ptr, size_t num, const char * file, int line);

c_proto void OPENSSL_cleanse(void * ptr, size_t len);

c_proto int CRYPTO_memcmp(const void * in_a, const void * in_b, size_t len);

c_proto void ERR_new(void);

c_proto void ERR_set_debug(const char * file, int line, const char * func);

c_proto void ERR_set_error(int lib, int reason, const char * fmt, ...);

c_proto int EVP_MD_get_size(const EVP_MD * md);

c_proto EVP_MD_CTX * EVP_MD_CTX_new(void);

c_proto void EVP_MD_CTX_free(EVP_MD_CTX * ctx);

c_proto int EVP_DigestInit_ex(EVP_MD_CTX * ctx, const EVP_MD * type, ENGINE * impl);

c_proto int EVP_DigestUpdate(EVP_MD_CTX * ctx, const void * d, size_t cnt);

c_proto int EVP_DigestFinal_ex(EVP_MD_CTX * ctx, unsigned char * md, unsigned int * s);

c_proto int EVP_Digest(const void * data, size_t count, unsigned char * md, unsigned int * size, const EVP_MD * type, ENGINE * impl);

c_proto const EVP_MD * EVP_sha1(void);

c_proto int RAND_bytes_ex(OSSL_LIB_CTX * ctx, unsigned char * buf, size_t num, unsigned int strength);

c_proto extern int PKCS1_MGF1(unsigned char * mask, long len, const unsigned char * seed, long seedlen, const EVP_MD * dgst);

c_proto extern int RSA_padding_check_PKCS1_OAEP_mgf1(unsigned char * to, int tlen, const unsigned char * from, int flen, int num, const unsigned char * param, int plen, const EVP_MD * md, const EVP_MD * mgf1md);

c_proto int ossl_rsa_padding_add_PKCS1_OAEP_mgf1_ex(OSSL_LIB_CTX * libctx, unsigned char * to, int tlen, const unsigned char * from, int flen, const unsigned char * param, int plen, const EVP_MD * md, const EVP_MD * mgf1md);

c_fn int RSA_padding_add_PKCS1_OAEP(unsigned char * to, int tlen, const unsigned char * from, int flen, const unsigned char * param, int plen) {
  return ossl_rsa_padding_add_PKCS1_OAEP_mgf1_ex(((void *)0), to, tlen, from, flen, param, plen, ((void *)0), ((void *)0));
}

c_fn int ossl_rsa_padding_add_PKCS1_OAEP_mgf1_ex(OSSL_LIB_CTX * libctx, unsigned char * to, int tlen, const unsigned char * from, int flen, const unsigned char * param, int plen, const EVP_MD * md, const EVP_MD * mgf1md) {
  int rv = 0;
  int i;
  int emlen = tlen - 1;
  unsigned char * db;
  unsigned char * seed;
  unsigned char * dbmask = ((void *)0);
  unsigned char seedmask[64];
  int mdlen;
  int dbmask_len = 0;
  if (md == ((void *)0)) {
    md = EVP_sha1();
  }
  if (mgf1md == ((void *)0))
    mgf1md = md;
  mdlen = EVP_MD_get_size(md);
  if (mdlen <= 0) {
    (ERR_new(), ERR_set_debug("crypto/rsa/rsa_oaep.c", 93, __func__), ERR_set_error)((4), (181), ((void *)0));
    return 0;
  }
  if (flen > emlen - 2 * mdlen - 1) {
    (ERR_new(), ERR_set_debug("crypto/rsa/rsa_oaep.c", 99, __func__), ERR_set_error)((4), (110), ((void *)0));
    return 0;
  }
  if (emlen < 2 * mdlen + 1) {
    (ERR_new(), ERR_set_debug("crypto/rsa/rsa_oaep.c", 104, __func__), ERR_set_error)((4), (120), ((void *)0));
    return 0;
  }
  to[0] = 0;
  seed = to + 1;
  db = to + mdlen + 1;
  if (!EVP_Digest((void *)param, plen, db, ((void *)0), md, ((void *)0)))
    goto err;
  memset(db + mdlen, 0, emlen - flen - 2 * mdlen - 1);
  db[emlen - flen - mdlen - 1] = 1;
  memcpy(db + emlen - flen - mdlen, from, (unsigned int)flen);
  if (RAND_bytes_ex(libctx, seed, mdlen, 0) <= 0)
    goto err;
  dbmask_len = emlen - mdlen;
  dbmask = CRYPTO_malloc(dbmask_len, "crypto/rsa/rsa_oaep.c", 126);
  if (dbmask == ((void *)0))
    goto err;
  if (PKCS1_MGF1(dbmask, dbmask_len, seed, mdlen, mgf1md) < 0)
    goto err;
  for (i = 0; i < dbmask_len; i++)
    db[i] ^= dbmask[i];
  if (PKCS1_MGF1(seedmask, mdlen, db, dbmask_len, mgf1md) < 0)
    goto err;
  for (i = 0; i < mdlen; i++)
    seed[i] ^= seedmask[i];
  rv = 1;
  err:
  OPENSSL_cleanse(seedmask, (sizeof((seedmask))));
  CRYPTO_clear_free(dbmask, dbmask_len, "crypto/rsa/rsa_oaep.c", 147);
  return rv;
}

c_fn int RSA_padding_add_PKCS1_OAEP_mgf1(unsigned char * to, int tlen, const unsigned char * from, int flen, const unsigned char * param, int plen, const EVP_MD * md, const EVP_MD * mgf1md) {
  return ossl_rsa_padding_add_PKCS1_OAEP_mgf1_ex(((void *)0), to, tlen, from, flen, param, plen, md, mgf1md);
}

c_fn int RSA_padding_check_PKCS1_OAEP(unsigned char * to, int tlen, const unsigned char * from, int flen, int num, const unsigned char * param, int plen) {
  return RSA_padding_check_PKCS1_OAEP_mgf1(to, tlen, from, flen, num, param, plen, ((void *)0), ((void *)0));
}

c_fn int RSA_padding_check_PKCS1_OAEP_mgf1(unsigned char * to, int tlen, const unsigned char * from, int flen, int num, const unsigned char * param, int plen, const EVP_MD * md, const EVP_MD * mgf1md) {
  int i;
  int dblen = 0;
  int mlen = -1;
  int one_index = 0;
  int msg_index;
  unsigned int good = 0;
  unsigned int found_one_byte;
  unsigned int mask;
  const unsigned char * maskedseed;
  const unsigned char * maskeddb;
  unsigned char * db = ((void *)0);
  unsigned char * em = ((void *)0);
  unsigned char seed[64];
  unsigned char phash[64];
  int mdlen;
  if (md == ((void *)0)) {
    md = EVP_sha1();
  }
  if (mgf1md == ((void *)0))
    mgf1md = md;
  mdlen = EVP_MD_get_size(md);
  if (tlen <= 0 || flen <= 0 || mdlen <= 0)
    return -1;
  if (num < flen || num < 2 * mdlen + 2) {
    (ERR_new(), ERR_set_debug("crypto/rsa/rsa_oaep.c", 222, __func__), ERR_set_error)((4), (121), ((void *)0));
    return -1;
  }
  dblen = num - mdlen - 1;
  db = CRYPTO_malloc(dblen, "crypto/rsa/rsa_oaep.c", 227);
  if (db == ((void *)0))
    goto cleanup;
  em = CRYPTO_malloc(num, "crypto/rsa/rsa_oaep.c", 231);
  if (em == ((void *)0))
    goto cleanup;
  for (from += flen, em += num, i = 0; i < num; i++) {
    mask = ~constant_time_is_zero(flen);
    flen -= 1 & mask;
    from -= 1 & mask;
    *.-em = *from & mask;
  }
  good = constant_time_is_zero(em[0]);
  maskedseed = em + 1;
  maskeddb = em + 1 + mdlen;
  if (PKCS1_MGF1(seed, mdlen, maskeddb, dblen, mgf1md))
    goto cleanup;
  for (i = 0; i < mdlen; i++)
    seed[i] ^= maskedseed[i];
  if (PKCS1_MGF1(db, dblen, seed, mdlen, mgf1md))
    goto cleanup;
  for (i = 0; i < dblen; i++)
    db[i] ^= maskeddb[i];
  if (!EVP_Digest((void *)param, plen, phash, ((void *)0), md, ((void *)0)))
    goto cleanup;
  good &= constant_time_is_zero(CRYPTO_memcmp(db, phash, mdlen));
  found_one_byte = 0;
  for (i = mdlen; i < dblen; i++) {
    unsigned int equals1 = constant_time_eq(db[i], 1);
    unsigned int equals0 = constant_time_is_zero(db[i]);
    one_index = constant_time_select_int(~found_one_byte & equals1, i, one_index);
    found_one_byte |= equals1;
    good &= (found_one_byte | equals0);
  }
  good &= found_one_byte;
  msg_index = one_index + 1;
  mlen = dblen - msg_index;
  good &= constant_time_ge(tlen, mlen);
  tlen = constant_time_select_int(constant_time_lt(dblen - mdlen - 1, tlen), dblen - mdlen - 1, tlen);
  for (msg_index = 1; msg_index < dblen - mdlen - 1; msg_index <<= 1) {
    mask = ~constant_time_eq(msg_index & (dblen - mdlen - 1 - mlen), 0);
    for (i = mdlen + 1; i < dblen - msg_index; i++)
      db[i] = constant_time_select_8(mask, db[i + msg_index], db[i]);
  }
  for (i = 0; i < tlen; i++) {
    mask = good & constant_time_lt(i, mlen);
    to[i] = constant_time_select_8(mask, db[i + mdlen + 1], to[i]);
  }
  (ERR_new(), ERR_set_debug("crypto/rsa/rsa_oaep.c", 332, __func__), ERR_set_error)((4), (121), ((void *)0));
  err_clear_last_constant_time(1 & good);
  cleanup:
  OPENSSL_cleanse(seed, (sizeof((seed))));
  CRYPTO_clear_free(db, dblen, "crypto/rsa/rsa_oaep.c", 337);
  CRYPTO_clear_free(em, num, "crypto/rsa/rsa_oaep.c", 338);
  return constant_time_select_int(good, mlen, -1);
}

c_fn int PKCS1_MGF1(unsigned char * mask, long len, const unsigned char * seed, long seedlen, const EVP_MD * dgst) {
  long i;
  long outlen = 0;
  unsigned char cnt[4];
  EVP_MD_CTX * c = EVP_MD_CTX_new();
  unsigned char md[64];
  int mdlen;
  int rv = -1;
  if (c == ((void *)0))
    goto err;
  mdlen = EVP_MD_get_size(dgst);
  if (mdlen <= 0)
    goto err;
  for (i = 0; outlen < len; i++) {
    cnt[0] = (unsigned char)((i >> 24) & 255);
    cnt[1] = (unsigned char)((i >> 16) & 255);
    cnt[2] = (unsigned char)((i >> 8)) & 255;
    cnt[3] = (unsigned char)(i & 255);
    if (!EVP_DigestInit_ex(c, dgst, ((void *)0)) || !EVP_DigestUpdate(c, seed, seedlen) || !EVP_DigestUpdate(c, cnt, 4))
      goto err;
    if (outlen + mdlen <= len) {
      if (!EVP_DigestFinal_ex(c, mask + outlen, ((void *)0)))
        goto err;
      outlen += mdlen;
    } else {
      if (!EVP_DigestFinal_ex(c, md, ((void *)0)))
        goto err;
      memcpy(mask + outlen, md, len - outlen);
      outlen = len;
    }
  }
  rv = 0;
  err:
  OPENSSL_cleanse(md, (sizeof((md))));
  EVP_MD_CTX_free(c);
  return rv;
}

c_tu_end sourceTU

end OpenSSL.CryptoRsa.RsaOaep
