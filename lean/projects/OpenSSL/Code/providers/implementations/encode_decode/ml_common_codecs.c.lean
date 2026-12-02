import C99.DSL

set_option maxRecDepth 2000000
set_option maxHeartbeats 0

namespace OpenSSL.ProvidersImplementationsEncodeDecode.MlCommonCodecs

open C99

c_tu_begin sourceTU "providers/implementations/encode_decode/ml_common_codecs.c"


c_typedef unsigned long size_t;

c_pp "extern unsigned long strcspn(const char *, const char *) __attribute__((nothrow, pure, nonnull(1, 2)));"
c_proto extern unsigned long strcspn(const char * __s, const char * __reject);

c_pp "extern unsigned long strspn(const char *, const char *) __attribute__((nothrow, pure, nonnull(1, 2)));"
c_proto extern unsigned long strspn(const char * __s, const char * __accept);

c_typedef unsigned short __uint16_t;

c_typedef unsigned int __uint32_t;

c_typedef int (*__compar_fn_t)(const void *, const void *);

c_pp "extern void qsort(void *, size_t, size_t, __compar_fn_t) __attribute__((nonnull(1, 4)));"
c_proto extern void qsort(void * __base, size_t __nmemb, size_t __size, __compar_fn_t __compar);

c_typedef __uint16_t uint16_t;

c_typedef __uint32_t uint32_t;

c_proto int OPENSSL_strncasecmp(const char * s1, const char * s2, size_t n);

c_pp "void * CRYPTO_calloc(size_t, size_t, const char *, int) __attribute__((malloc));"
c_proto void * CRYPTO_calloc(size_t num, size_t size, const char * file, int line);

c_proto void CRYPTO_free(void * ptr, const char * file, int line);

c_proto void ERR_new(void);

c_proto void ERR_set_debug(const char * file, int line, const char * func);

c_proto void ERR_set_error(int lib, int reason, const char * fmt, ...);

c_typedef struct {
  const char * p8_name;
  size_t p8_bytes;
  int p8_shift;
  uint32_t p8_magic;
  uint16_t seed_magic;
  size_t seed_offset;
  size_t seed_length;
  uint32_t priv_magic;
  size_t priv_offset;
  size_t priv_length;
  size_t pub_offset;
  size_t pub_length;
} ML_COMMON_PKCS8_FMT;

c_typedef struct {
  const ML_COMMON_PKCS8_FMT * fmt;
  int pref;
} ML_COMMON_PKCS8_FMT_PREF;

c_fn static int pref_cmp(const void * va, const void * vb) {
  const ML_COMMON_PKCS8_FMT_PREF * a = va;
  const ML_COMMON_PKCS8_FMT_PREF * b = vb;
  if (a->pref > 0 && b->pref > 0)
    return a->pref - b->pref;
  return b->pref - a->pref;
}

c_fn ML_COMMON_PKCS8_FMT_PREF * ossl_ml_common_pkcs8_fmt_order(const char * algorithm_name, const ML_COMMON_PKCS8_FMT * p8fmt, const char * direction, const char * formats) {
  ML_COMMON_PKCS8_FMT_PREF * ret;
  int i;
  int count = 0;
  const char * fmt = formats;
  const char * end;
  const char * sep = "\x09 ,";
  if ((ret = CRYPTO_calloc(6 + 1, (sizeof((*ret))), "providers/implementations/encode_decode/ml_common_codecs.c", 45)) == ((void *)0))
    return ((void *)0);
  for (i = 0; i < 6; ++i) {
    ret[i].fmt = &p8fmt[i];
    ret[i].pref = 0;
  }
  if (formats == ((void *)0))
    return ret;
  do {
    if (*(fmt += strspn(fmt, sep)) == '\x00')
      break;
    end = fmt + strcspn(fmt, sep);
    for (i = 0; i < 6; ++i) {
      if (ret[i].pref > 0 || OPENSSL_strncasecmp(ret[i].fmt->p8_name, fmt, (end - fmt)) != 0)
        continue;
      ret[i].pref = ++count;
      break;
    }
    fmt = end;
  } while (count < 6);
  if (count == 0) {
    CRYPTO_free(ret, "providers/implementations/encode_decode/ml_common_codecs.c", 82);
    (ERR_new(), ERR_set_debug("providers/implementations/encode_decode/ml_common_codecs.c", 83, __func__), ERR_set_error)(57, 245, "no %s private key %s formats are enabled", algorithm_name, direction);
    return ((void *)0);
  }
  qsort(ret, 6, (sizeof((*ret))), pref_cmp);
  ret[count].fmt = ((void *)0);
  return ret;
}

c_tu_end sourceTU

end OpenSSL.ProvidersImplementationsEncodeDecode.MlCommonCodecs
