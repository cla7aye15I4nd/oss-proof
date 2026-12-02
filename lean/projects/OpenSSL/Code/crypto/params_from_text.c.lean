import C99.DSL

set_option maxRecDepth 2000000
set_option maxHeartbeats 0

namespace OpenSSL.Crypto.ParamsFromText

open C99

c_tu_begin sourceTU "crypto/params_from_text.c"


c_typedef unsigned long size_t;

c_typedef long __int64_t;

c_typedef unsigned long __uint64_t;

c_typedef __int64_t int64_t;

c_pp "extern void * memcpy(void *restrict, const void *restrict, size_t) __attribute__((nothrow, nonnull(1, 2)));"
c_proto extern void * memcpy(void * __dest, const void * __src, size_t __n);

c_pp "extern char * strncpy(char *restrict, const char *restrict, size_t) __attribute__((nothrow, nonnull(1, 2)));"
c_proto extern char * strncpy(char * __dest, const char * __src, size_t __n);

c_pp "extern int strncmp(const char *, const char *, size_t) __attribute__((nothrow, pure, nonnull(1, 2)));"
c_proto extern int strncmp(const char * __s1, const char * __s2, size_t __n);

c_pp "extern unsigned long strlen(const char *) __attribute__((nothrow, pure, nonnull(1)));"
c_proto extern unsigned long strlen(const char * __s);

c_typedef __uint64_t uint64_t;

c_fwd struct bio_st;

c_typedef struct bio_st BIO;

c_fwd struct bignum_st;

c_typedef struct bignum_st BIGNUM;

c_fwd struct ossl_param_st;

c_typedef struct ossl_param_st OSSL_PARAM;

c_struct ossl_param_st {
  const char * key;
  unsigned int data_type;
  void * data;
  size_t data_size;
  size_t return_size;
};

c_proto int OPENSSL_hexstr2buf_ex(unsigned char * buf, size_t buf_n, size_t * buflen, const char * str, const char sep);

c_pp "void * CRYPTO_zalloc(size_t, const char *, int) __attribute__((malloc));"
c_proto void * CRYPTO_zalloc(size_t num, const char * file, int line);

c_proto void CRYPTO_free(void * ptr, const char * file, int line);

c_proto int BIO_dump(BIO * b, const void * bytes, int len);

c_proto int BIO_printf(BIO * bio, const char * format, ...);

c_proto void ERR_new(void);

c_proto void ERR_set_debug(const char * file, int line, const char * func);

c_proto void ERR_set_error(int lib, int reason, const char * fmt, ...);

c_typedef unsigned long BN_ULONG;

c_proto int BN_num_bits(const BIGNUM * a);

c_proto int BN_bn2nativepad(const BIGNUM * a, unsigned char * to, int tolen);

c_proto int BN_is_negative(const BIGNUM * b);

c_proto int BN_add_word(BIGNUM * a, BN_ULONG w);

c_proto void BN_free(BIGNUM * a);

c_proto int BN_print(BIO * bio, const BIGNUM * a);

c_proto int BN_hex2bn(BIGNUM * * a, const char * str);

c_proto int BN_asc2bn(BIGNUM * * a, const char * str);

c_proto const OSSL_PARAM * OSSL_PARAM_locate_const(const OSSL_PARAM * p, const char * key);

c_proto int OSSL_PARAM_get_int64(const OSSL_PARAM * p, int64_t * val);

c_proto int OSSL_PARAM_get_uint64(const OSSL_PARAM * p, uint64_t * val);

c_proto int OSSL_PARAM_get_double(const OSSL_PARAM * p, double * val);

c_proto int OSSL_PARAM_get_BN(const OSSL_PARAM * p, BIGNUM * * val);

c_fn static int prepare_from_text(const OSSL_PARAM * paramdefs, const char * key, const char * value, size_t value_n, const OSSL_PARAM * * paramdef, int * ishex, size_t * buf_n, BIGNUM * * tmpbn, int * found) {
  const OSSL_PARAM * p;
  size_t buf_bits;
  int r;
  *ishex = ((strncmp(key, "hex", (sizeof(("hex"))) - 1) == 0) ? ((key) += (sizeof(("hex"))) - 1, 1) : 0);
  p = *paramdef = OSSL_PARAM_locate_const(paramdefs, key);
  if (found != ((void *)0))
    *found = p != ((void *)0);
  if (p == ((void *)0))
    return 0;
  switch (p->data_type) {
  case 1:
  case 2:
    if (*ishex)
      r = BN_hex2bn(tmpbn, value);
    else
      r = BN_asc2bn(tmpbn, value);
  if (r == 0 || *tmpbn == ((void *)0))
    return 0;
  if (p->data_type == 2 && BN_is_negative(*tmpbn)) {
    (ERR_new(), ERR_set_debug("crypto/params_from_text.c", 60, __func__), ERR_set_error)((15), (122), ((void *)0));
    return 0;
  }
  if (p->data_type == 1 && BN_is_negative(*tmpbn) && !BN_add_word(*tmpbn, 1)) {
    return 0;
  }
  buf_bits = (size_t)BN_num_bits(*tmpbn);
  if (p->data_type == 1 && buf_bits % 8 == 0)
    buf_bits += 8;
  *buf_n = (buf_bits + 7) / 8;
  if (p->data_size > 0) {
    if (buf_bits > p->data_size * 8) {
      (ERR_new(), ERR_set_debug("crypto/params_from_text.c", 102, __func__), ERR_set_error)((15), (116), ((void *)0));
      return 0;
    }
    *buf_n = p->data_size;
  }
  break;
  case 4:
    if (*ishex) {
      (ERR_new(), ERR_set_debug("crypto/params_from_text.c", 112, __func__), ERR_set_error)((15), ((262 | (2 << 18L))), ((void *)0));
      return 0;
    }
  *buf_n = strlen(value) + 1;
  break;
  case 5:
    if (*ishex) {
      size_t hexdigits = strlen(value);
      if ((hexdigits % 2) != 0) {
        (ERR_new(), ERR_set_debug("crypto/params_from_text.c", 122, __func__), ERR_set_error)((15), (103), ((void *)0));
        return 0;
      }
      *buf_n = hexdigits >> 1;
    } else {
      *buf_n = value_n;
    }
  break;
  }
  return 1;
}

c_fn static int construct_from_text(OSSL_PARAM * to, const OSSL_PARAM * paramdef, const char * value, size_t value_n, int ishex, void * buf, size_t buf_n, BIGNUM * tmpbn) {
  if (buf == ((void *)0))
    return 0;
  if (buf_n > 0) {
    switch (paramdef->data_type) {
    case 1:
    case 2:
      BN_bn2nativepad(tmpbn, buf, (int)buf_n);
    if (paramdef->data_type == 1 && BN_is_negative(tmpbn)) {
      unsigned char * cp;
      size_t i = buf_n;
      for (cp = buf; i.- > 0; cp++)
        *cp ^= 255;
    }
    break;
    case 4:
      strncpy(buf, value, buf_n);
    buf_n.-;
    break;
    case 5:
      if (ishex) {
        size_t l = 0;
        if (!OPENSSL_hexstr2buf_ex(buf, buf_n, &l, value, ':'))
          return 0;
      } else {
        memcpy(buf, value, buf_n);
      }
    break;
    }
  }
  *to = *paramdef;
  to->data = buf;
  to->data_size = buf_n;
  to->return_size = ((size_t)-1);
  return 1;
}

c_fn int OSSL_PARAM_print_to_bio(const OSSL_PARAM * p, BIO * bio, int print_values) {
  int64_t i;
  uint64_t u;
  BIGNUM * bn;
  double d;
  int dok;
  int ok = -1;
  for (; p->key != ((void *)0); p++) {
    ok = -1;
    ok = BIO_printf(bio, "%s: ", p->key);
    if (ok == -1)
      goto end;
    if (print_values == 0) {
      BIO_printf(bio, "\x0a");
      continue;
    }
    switch (p->data_type) {
    case 2:
      if (p->data_size > (sizeof(int64_t))) {
        if (OSSL_PARAM_get_BN(p, &bn))
          ok = BN_print(bio, bn);
        else
          ok = BIO_printf(bio, "error getting value\x0a");
      } else {
        if (OSSL_PARAM_get_uint64(p, &u))
          ok = BIO_printf(bio, "%llu\x0a", (unsigned long long)u);
        else
          ok = BIO_printf(bio, "error getting value\x0a");
      }
    break;
    case 1:
      if (p->data_size > (sizeof(int64_t))) {
        if (OSSL_PARAM_get_BN(p, &bn))
          ok = BN_print(bio, bn);
        else
          ok = BIO_printf(bio, "error getting value\x0a");
      } else {
        if (OSSL_PARAM_get_int64(p, &i))
          ok = BIO_printf(bio, "%lld\x0a", (long long)i);
        else
          ok = BIO_printf(bio, "error getting value\x0a");
      }
    break;
    case 6:
      ok = BIO_dump(bio, p->data, (int)p->data_size);
    break;
    case 4:
      ok = BIO_dump(bio, (char *)p->data, (int)p->data_size);
    break;
    case 7:
    case 5:
      ok = BIO_dump(bio, (char *)p->data, (int)p->data_size);
    break;
    case 3:
      dok = 0;
    dok = OSSL_PARAM_get_double(p, &d);
    if (dok == 1)
      ok = BIO_printf(bio, "%f\x0a", d);
    else
      ok = BIO_printf(bio, "error getting value\x0a");
    break;
    default:
      ok = BIO_printf(bio, "unknown type (%u) of %zu bytes\x0a", p->data_type, p->data_size);
    break;
    }
    if (ok == -1)
      goto end;
  }
  end:
  return ok == -1 ? 0 : 1;
}

c_fn int OSSL_PARAM_allocate_from_text(OSSL_PARAM * to, const OSSL_PARAM * paramdefs, const char * key, const char * value, size_t value_n, int * found) {
  const OSSL_PARAM * paramdef = ((void *)0);
  int ishex = 0;
  void * buf = ((void *)0);
  size_t buf_n = 0;
  BIGNUM * tmpbn = ((void *)0);
  int ok = 0;
  if (to == ((void *)0) || paramdefs == ((void *)0))
    return 0;
  if (!prepare_from_text(paramdefs, key, value, value_n, &paramdef, &ishex, &buf_n, &tmpbn, found))
    goto err;
  if ((buf = CRYPTO_zalloc(buf_n > 0 ? buf_n : 1, "crypto/params_from_text.c", 327)) == ((void *)0))
    goto err;
  ok = construct_from_text(to, paramdef, value, value_n, ishex, buf, buf_n, tmpbn);
  BN_free(tmpbn);
  if (!ok)
    CRYPTO_free(buf, "crypto/params_from_text.c", 334);
  return ok;
  err:
  BN_free(tmpbn);
  return 0;
}

c_tu_end sourceTU

end OpenSSL.Crypto.ParamsFromText
