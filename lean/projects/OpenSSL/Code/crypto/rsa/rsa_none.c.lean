import C99.DSL

set_option maxRecDepth 2000000
set_option maxHeartbeats 0

namespace OpenSSL.CryptoRsa.RsaNone

open C99

c_tu_begin sourceTU "crypto/rsa/rsa_none.c"


c_typedef unsigned long size_t;

c_pp "extern void * memcpy(void *restrict, const void *restrict, size_t) __attribute__((nothrow, nonnull(1, 2)));"
c_proto extern void * memcpy(void * __dest, const void * __src, size_t __n);

c_pp "extern void * memset(void *, int, size_t) __attribute__((nothrow, nonnull(1)));"
c_proto extern void * memset(void * __s, int __c, size_t __n);

c_proto void ERR_new(void);

c_proto void ERR_set_debug(const char * file, int line, const char * func);

c_proto void ERR_set_error(int lib, int reason, const char * fmt, ...);

c_fn int RSA_padding_add_none(unsigned char * to, int tlen, const unsigned char * from, int flen) {
  if (flen > tlen) {
    (ERR_new(), ERR_set_debug("crypto/rsa/rsa_none.c", 24, __func__), ERR_set_error)((4), (110), ((void *)0));
    return 0;
  }
  if (flen < tlen) {
    (ERR_new(), ERR_set_debug("crypto/rsa/rsa_none.c", 29, __func__), ERR_set_error)((4), (122), ((void *)0));
    return 0;
  }
  memcpy(to, from, (unsigned int)flen);
  return 1;
}

c_fn int RSA_padding_check_none(unsigned char * to, int tlen, const unsigned char * from, int flen, int num) {
  if (flen > tlen) {
    (ERR_new(), ERR_set_debug("crypto/rsa/rsa_none.c", 42, __func__), ERR_set_error)((4), (109), ((void *)0));
    return -1;
  }
  memset(to, 0, tlen - flen);
  memcpy(to + tlen - flen, from, flen);
  return tlen;
}

c_tu_end sourceTU

end OpenSSL.CryptoRsa.RsaNone
