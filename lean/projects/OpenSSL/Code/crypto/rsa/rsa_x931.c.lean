import C99.DSL

set_option maxRecDepth 2000000
set_option maxHeartbeats 0

namespace OpenSSL.CryptoRsa.RsaX931

open C99

c_tu_begin sourceTU "crypto/rsa/rsa_x931.c"


c_typedef unsigned long size_t;

c_pp "extern void * memcpy(void *restrict, const void *restrict, size_t) __attribute__((nothrow, nonnull(1, 2)));"
c_proto extern void * memcpy(void * __dest, const void * __src, size_t __n);

c_pp "extern void * memset(void *, int, size_t) __attribute__((nothrow, nonnull(1)));"
c_proto extern void * memset(void * __s, int __c, size_t __n);

c_proto void ERR_new(void);

c_proto void ERR_set_debug(const char * file, int line, const char * func);

c_proto void ERR_set_error(int lib, int reason, const char * fmt, ...);

c_fn int RSA_padding_add_X931(unsigned char * to, int tlen, const unsigned char * from, int flen) {
  int j;
  unsigned char * p;
  j = tlen - flen - 2;
  if (j < 0) {
    (ERR_new(), ERR_set_debug("crypto/rsa/rsa_x931.c", 56, __func__), ERR_set_error)((4), (110), ((void *)0));
    return -1;
  }
  p = (unsigned char *)to;
  if (j == 0) {
    *p++ = 106;
  } else {
    *p++ = 107;
    if (j > 1) {
      memset(p, 187, j - 1);
      p += j - 1;
    }
    *p++ = 186;
  }
  memcpy(p, from, (unsigned int)flen);
  p += flen;
  *p = 204;
  return 1;
}

c_fn int RSA_padding_check_X931(unsigned char * to, int tlen, const unsigned char * from, int flen, int num) {
  int i = 0;
  int j;
  const unsigned char * p;
  p = from;
  if ((num != flen) || ((*p != 106) && (*p != 107))) {
    (ERR_new(), ERR_set_debug("crypto/rsa/rsa_x931.c", 87, __func__), ERR_set_error)((4), (137), ((void *)0));
    return -1;
  }
  if (*p++ == 107) {
    j = flen - 3;
    for (i = 0; i < j; i++) {
      unsigned char c = *p++;
      if (c == 186)
        break;
      if (c != 187) {
        (ERR_new(), ERR_set_debug("crypto/rsa/rsa_x931.c", 98, __func__), ERR_set_error)((4), (138), ((void *)0));
        return -1;
      }
    }
    j -= i;
    if (i == 0) {
      (ERR_new(), ERR_set_debug("crypto/rsa/rsa_x931.c", 106, __func__), ERR_set_error)((4), (138), ((void *)0));
      return -1;
    }
  } else {
    j = flen - 2;
  }
  if (p[j] != 204) {
    (ERR_new(), ERR_set_debug("crypto/rsa/rsa_x931.c", 115, __func__), ERR_set_error)((4), (139), ((void *)0));
    return -1;
  }
  memcpy(to, p, (unsigned int)j);
  return j;
}

c_fn int RSA_X931_hash_id(int nid) {
  switch (nid) {
  case 64:
    return 51;
  case 672:
    return 52;
  case 673:
    return 54;
  case 674:
    return 53;
  }
  return -1;
}

c_tu_end sourceTU

end OpenSSL.CryptoRsa.RsaX931
