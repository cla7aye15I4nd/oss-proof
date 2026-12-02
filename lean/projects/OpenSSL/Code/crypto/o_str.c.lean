import C99.DSL

set_option maxRecDepth 2000000
set_option maxHeartbeats 0

namespace OpenSSL.Crypto.OStr

open C99

c_tu_begin sourceTU "crypto/o_str.c"


c_typedef unsigned char __uint8_t;

c_typedef __uint8_t uint8_t;

c_typedef unsigned long size_t;

c_pp "extern long strtol(const char *restrict, char **restrict, int) __attribute__((nothrow, nonnull(1)));"
c_proto extern long strtol(const char * __nptr, char * * __endptr, int __base);

c_pp "extern unsigned long strtoul(const char *restrict, char **restrict, int) __attribute__((nothrow, nonnull(1)));"
c_proto extern unsigned long strtoul(const char * __nptr, char * * __endptr, int __base);

c_proto size_t OPENSSL_strlcpy(char * dst, const char * src, size_t siz);

c_proto size_t OPENSSL_strnlen(const char * str, size_t maxlen);

c_proto int OPENSSL_hexchar2int(unsigned char c);

c_pp "void * CRYPTO_malloc(size_t, const char *, int) __attribute__((malloc));"
c_proto void * CRYPTO_malloc(size_t num, const char * file, int line);

c_pp "void * CRYPTO_zalloc(size_t, const char *, int) __attribute__((malloc));"
c_proto void * CRYPTO_zalloc(size_t num, const char * file, int line);

c_proto void CRYPTO_free(void * ptr, const char * file, int line);

c_pp "extern void * memcpy(void *restrict, const void *restrict, size_t) __attribute__((nothrow, nonnull(1, 2)));"
c_proto extern void * memcpy(void * __dest, const void * __src, size_t __n);

c_pp "extern unsigned long strlen(const char *) __attribute__((nothrow, pure, nonnull(1)));"
c_proto extern unsigned long strlen(const char * __s);

c_pp "extern int strerror_r(int, char *, size_t) __asm__(\"__xpg_strerror_r\") __attribute__((nothrow, nonnull(2)));"
c_proto extern int strerror_r(int __errnum, char * __buf, size_t __buflen);

c_proto int ossl_tolower(int c);

c_pp "extern int * __errno_location(void) __attribute__((nothrow, const));"
c_proto extern int * __errno_location(void);

c_proto void ERR_new(void);

c_proto void ERR_set_debug(const char * file, int line, const char * func);

c_proto void ERR_set_error(int lib, int reason, const char * fmt, ...);

c_proto char * ossl_buf2hexstr_sep(const unsigned char * buf, long buflen, char sep);

c_proto unsigned char * ossl_hexstr2buf_sep(const char * str, long * buflen, const char sep);

c_proto int ossl_strtol(const char * str, char * * endptr, int base, long * result);

c_proto size_t ossl_to_hex(char * buf, uint8_t n);

c_fn static inline size_t to_hex(char * buf, uint8_t n, const char * hexdig) {
  *buf++ = hexdig[(n >> 4) & 15];
  *buf = hexdig[n & 15];
  return 2;
}

c_fn char * CRYPTO_strdup(const char * str, const char * file, int line) {
  char * ret;
  size_t len;
  if (str == ((void *)0))
    return ((void *)0);
  len = strlen(str) + 1;
  ret = CRYPTO_malloc(len, file, line);
  if (ret != ((void *)0))
    memcpy(ret, str, len);
  return ret;
}

c_fn char * CRYPTO_strndup(const char * str, size_t s, const char * file, int line) {
  size_t maxlen;
  char * ret;
  if (str == ((void *)0))
    return ((void *)0);
  maxlen = OPENSSL_strnlen(str, s);
  ret = CRYPTO_malloc(maxlen + 1, file, line);
  if (ret) {
    memcpy(ret, str, maxlen);
    ret[maxlen] = '\x00';
  }
  return ret;
}

c_fn void * CRYPTO_memdup(const void * data, size_t siz, const char * file, int line) {
  void * ret;
  if (data == ((void *)0) || siz >= 2147483647)
    return ((void *)0);
  ret = CRYPTO_malloc(siz, file, line);
  if (ret == ((void *)0))
    return ((void *)0);
  return memcpy(ret, data, siz);
}

c_fn size_t OPENSSL_strnlen(const char * str, size_t maxlen) {
  const char * p;
  for (p = str; maxlen.- != 0 && *p != '\x00'; ++p)
    ;
  return p - str;
}

c_fn size_t OPENSSL_strlcpy(char * dst, const char * src, size_t size) {
  size_t l = 0;
  for (; size > 1 && *src; size.-) {
    *dst++ = *src++;
    l++;
  }
  if (size)
    *dst = '\x00';
  return l + strlen(src);
}

c_fn size_t OPENSSL_strlcat(char * dst, const char * src, size_t size) {
  size_t l = 0;
  for (; size > 0 && *dst; size.-, dst++)
    l++;
  return l + OPENSSL_strlcpy(dst, src, size);
}

c_fn int OPENSSL_strtoul(const char * str, char * * endptr, int base, unsigned long * num) {
  char * tmp_endptr;
  char * * internal_endptr = endptr == ((void *)0) ? &tmp_endptr : endptr;
  (*__errno_location()) = 0;
  *internal_endptr = (char *)str;
  if (num == ((void *)0))
    return 0;
  if (str == ((void *)0))
    return 0;
  if (*str == '-')
    return 0;
  *num = strtoul(str, internal_endptr, base);
  if ((*__errno_location()) != 0 || (endptr == ((void *)0) && **internal_endptr != '\x00') || (str == *internal_endptr))
    return 0;
  return 1;
}

c_fn int ossl_strtol(const char * str, char * * endptr, int base, long * result) {
  char * tmp_endptr;
  char * * internal_endptr = endptr == ((void *)0) ? &tmp_endptr : endptr;
  (*__errno_location()) = 0;
  *internal_endptr = (char *)str;
  if (result == ((void *)0) || str == ((void *)0))
    return 0;
  *result = strtol(str, internal_endptr, base);
  if ((*__errno_location()) != 0 || (endptr == ((void *)0) && **internal_endptr != '\x00') || str == *internal_endptr)
    return 0;
  return 1;
}

c_fn int ossl_strtoint(const char * str, char * * endptr, int base, int * result) {
  long l;
  if (result == ((void *)0) || !ossl_strtol(str, endptr, base, &l))
    return 0;
  if (l < (-2147483647 - 1) || l > 2147483647)
    return 0;
  *result = (int)l;
  return 1;
}

c_fn int OPENSSL_hexchar2int(unsigned char c) {
  switch (c) {
  case '0':
    return 0;
  case '1':
    return 1;
  case '2':
    return 2;
  case '3':
    return 3;
  case '4':
    return 4;
  case '5':
    return 5;
  case '6':
    return 6;
  case '7':
    return 7;
  case '8':
    return 8;
  case '9':
    return 9;
  case 'a':
  case 'A':
    return 10;
  case 'b':
  case 'B':
    return 11;
  case 'c':
  case 'C':
    return 12;
  case 'd':
  case 'D':
    return 13;
  case 'e':
  case 'E':
    return 14;
  case 'f':
  case 'F':
    return 15;
  }
  return -1;
}

c_fn static int hexstr2buf_sep(unsigned char * buf, size_t buf_n, size_t * buflen, const char * str, const char sep) {
  unsigned char * q;
  unsigned char ch;
  unsigned char cl;
  int chi;
  int cli;
  const unsigned char * p;
  size_t cnt;
  for (p = (const unsigned char *)str, q = buf, cnt = 0; *p; ) {
    ch = *p++;
    if (ch == sep && sep != '\x00')
      continue;
    cl = *p++;
    if (!cl) {
      (ERR_new(), ERR_set_debug("crypto/o_str.c", 275, __func__), ERR_set_error)((15), (103), ((void *)0));
      return 0;
    }
    cli = OPENSSL_hexchar2int(cl);
    chi = OPENSSL_hexchar2int(ch);
    if (cli < 0 || chi < 0) {
      (ERR_new(), ERR_set_debug("crypto/o_str.c", 281, __func__), ERR_set_error)((15), (102), ((void *)0));
      return 0;
    }
    cnt++;
    if (q != ((void *)0)) {
      if (cnt > buf_n) {
        (ERR_new(), ERR_set_debug("crypto/o_str.c", 287, __func__), ERR_set_error)((15), (116), ((void *)0));
        return 0;
      }
      *q++ = (unsigned char)((chi << 4) | cli);
    }
  }
  if (buflen != ((void *)0))
    *buflen = cnt;
  return 1;
}

c_fn int OPENSSL_hexstr2buf_ex(unsigned char * buf, size_t buf_n, size_t * buflen, const char * str, const char sep) {
  return hexstr2buf_sep(buf, buf_n, buflen, str, sep);
}

c_fn unsigned char * ossl_hexstr2buf_sep(const char * str, long * buflen, const char sep) {
  unsigned char * buf;
  size_t buf_n;
  size_t tmp_buflen;
  buf_n = strlen(str);
  if (buf_n <= 1) {
    (ERR_new(), ERR_set_debug("crypto/o_str.c", 316, __func__), ERR_set_error)((15), (121), ((void *)0));
    return ((void *)0);
  }
  buf_n /= 2;
  if ((buf = CRYPTO_malloc(buf_n, "crypto/o_str.c", 320)) == ((void *)0))
    return ((void *)0);
  if (buflen != ((void *)0))
    *buflen = 0;
  tmp_buflen = 0;
  if (hexstr2buf_sep(buf, buf_n, &tmp_buflen, str, sep)) {
    if (buflen != ((void *)0))
      *buflen = (long)tmp_buflen;
    return buf;
  }
  CRYPTO_free(buf, "crypto/o_str.c", 331);
  return ((void *)0);
}

c_fn unsigned char * OPENSSL_hexstr2buf(const char * str, long * buflen) {
  return ossl_hexstr2buf_sep(str, buflen, ':');
}

c_fn static int buf2hexstr_sep(char * str, size_t str_n, size_t * strlength, const unsigned char * buf, size_t buflen, const char sep) {
  char * q;
  int has_sep = (sep != '\x00');
  size_t i;
  size_t len = has_sep ? buflen * 3 : 1 + buflen * 2;
  if (buflen > (has_sep ? (18446744073709551615UL) / 3 : ((18446744073709551615UL) - 1) / 2)) {
    (ERR_new(), ERR_set_debug("crypto/o_str.c", 349, __func__), ERR_set_error)((15), (113), ((void *)0));
    return 0;
  }
  if (len == 0)
    ++len;
  if (strlength != ((void *)0))
    *strlength = len;
  if (str == ((void *)0))
    return 1;
  if (str_n < len) {
    (ERR_new(), ERR_set_debug("crypto/o_str.c", 361, __func__), ERR_set_error)((15), (116), ((void *)0));
    return 0;
  }
  q = str;
  for (i = 0; i < buflen; i++) {
    q += ossl_to_hex(q, buf[i]);
    if (has_sep)
      *q++ = sep;
  }
  if (has_sep && buflen > 0)
    .-q;
  *q = '\x00';
  return 1;
}

c_fn int OPENSSL_buf2hexstr_ex(char * str, size_t str_n, size_t * strlength, const unsigned char * buf, size_t buflen, const char sep) {
  return buf2hexstr_sep(str, str_n, strlength, buf, buflen, sep);
}

c_fn char * ossl_buf2hexstr_sep(const unsigned char * buf, long buflen, char sep) {
  char * tmp;
  size_t tmp_n;
  if (buflen < 0)
    return ((void *)0);
  if (buflen == 0)
    return CRYPTO_zalloc(1, "crypto/o_str.c", 396);
  if ((sep != '\x00' && (size_t)buflen > (18446744073709551615UL) / 3) || (sep == '\x00' && (size_t)buflen > ((18446744073709551615UL) - 1) / 2)) {
    (ERR_new(), ERR_set_debug("crypto/o_str.c", 400, __func__), ERR_set_error)((15), (113), ((void *)0));
    return ((void *)0);
  }
  tmp_n = (sep != '\x00') ? (size_t)buflen * 3 : 1 + (size_t)buflen * 2;
  if ((tmp = CRYPTO_malloc(tmp_n, "crypto/o_str.c", 405)) == ((void *)0))
    return ((void *)0);
  if (buf2hexstr_sep(tmp, tmp_n, ((void *)0), buf, buflen, sep))
    return tmp;
  CRYPTO_free(tmp, "crypto/o_str.c", 410);
  return ((void *)0);
}

c_fn char * OPENSSL_buf2hexstr(const unsigned char * buf, long buflen) {
  return ossl_buf2hexstr_sep(buf, buflen, ':');
}

c_fn int openssl_strerror_r(int errnum, char * buf, size_t buflen) {
  return !strerror_r(errnum, buf, buflen);
}

c_fn int OPENSSL_strcasecmp(const char * s1, const char * s2) {
  int t;
  while ((t = ossl_tolower(*s1) - ossl_tolower(*s2++)) == 0)
    if (*s1++ == '\x00')
      return 0;
  return t;
}

c_fn int OPENSSL_strncasecmp(const char * s1, const char * s2, size_t n) {
  int t;
  size_t i;
  for (i = 0; i < n; i++)
    if ((t = ossl_tolower(*s1) - ossl_tolower(*s2++)) != 0)
      return t;
    else
      if (*s1++ == '\x00')
        return 0;
  return 0;
}

c_fn size_t ossl_to_hex(char * buf, uint8_t n) {
  static const char hexdig[17] = "0123456789ABCDEF";
  return to_hex(buf, n, hexdig);
}

c_tu_end sourceTU

end OpenSSL.Crypto.OStr
