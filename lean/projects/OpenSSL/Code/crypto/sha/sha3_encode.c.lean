import C99.DSL

set_option maxRecDepth 2000000
set_option maxHeartbeats 0

namespace OpenSSL.CryptoSha.Sha3Encode

open C99

c_tu_begin sourceTU "crypto/sha/sha3_encode.c"


c_typedef unsigned long size_t;

c_pp "extern void * memcpy(void *restrict, const void *restrict, size_t) __attribute__((nothrow, nonnull(1, 2)));"
c_proto extern void * memcpy(void * __dest, const void * __src, size_t __n);

c_pp "extern void * memset(void *, int, size_t) __attribute__((nothrow, nonnull(1)));"
c_proto extern void * memset(void * __s, int __c, size_t __n);

c_proto void ERR_new(void);

c_proto void ERR_set_debug(const char * file, int line, const char * func);

c_proto void ERR_set_error(int lib, int reason, const char * fmt, ...);

c_fn static unsigned int get_encode_size(size_t bits) {
  unsigned int cnt = 0;
  unsigned int sz = (sizeof(size_t));
  while (bits && (cnt < sz)) {
    ++cnt;
    bits >>= 8;
  }
  if (cnt == 0)
    cnt = 1;
  return cnt;
}

c_fn int ossl_sp800_185_right_encode(unsigned char * out, size_t out_max_len, size_t * out_len, size_t bits) {
  unsigned int len = get_encode_size(bits);
  int i;
  if (len >= out_max_len) {
    (ERR_new(), ERR_set_debug("crypto/sha/sha3_encode.c", 54, __func__), ERR_set_error)((57), (202), ((void *)0));
    return 0;
  }
  for (i = len - 1; i >= 0; .-i) {
    out[i] = (unsigned char)(bits & 255);
    bits >>= 8;
  }
  out[len] = (unsigned char)len;
  *out_len = len + 1;
  return 1;
}

c_fn int ossl_sp800_185_encode_string(unsigned char * out, size_t out_max_len, size_t * out_len, const unsigned char * in, size_t in_len) {
  if (in == ((void *)0)) {
    *out_len = 0;
  } else {
    size_t i;
    size_t bits;
    size_t len;
    size_t sz;
    bits = 8 * in_len;
    len = get_encode_size(bits);
    sz = 1 + len + in_len;
    if (sz > out_max_len) {
      (ERR_new(), ERR_set_debug("crypto/sha/sha3_encode.c", 92, __func__), ERR_set_error)((57), (202), ((void *)0));
      return 0;
    }
    out[0] = (unsigned char)len;
    for (i = len; i > 0; .-i) {
      out[i] = (bits & 255);
      bits >>= 8;
    }
    memcpy(out + len + 1, in, in_len);
    *out_len = sz;
  }
  return 1;
}

c_fn int ossl_sp800_185_bytepad(unsigned char * out, size_t out_len_max, size_t * out_len, const unsigned char * in1, size_t in1_len, const unsigned char * in2, size_t in2_len, size_t w) {
  size_t len;
  unsigned char * p = out;
  size_t sz;
  if (!__builtin_expect(!!((w <= 255) != 0), 1))
    return 0;
  sz = (2 + in1_len + (in2 != ((void *)0) ? in2_len : 0) + w - 1) / w * w;
  if (out_len_max != 0 && sz > out_len_max)
    return 0;
  if (out == ((void *)0)) {
    if (out_len == ((void *)0)) {
      (ERR_new(), ERR_set_debug("crypto/sha/sha3_encode.c", 132, __func__), ERR_set_error)((57), ((258 | ((1 << 18L) | (2 << 18L)))), ((void *)0));
      return 0;
    }
    *out_len = sz;
    return 1;
  }
  *p++ = 1;
  *p++ = (unsigned char)w;
  memcpy(p, in1, in1_len);
  p += in1_len;
  if (in2 != ((void *)0) && in2_len > 0) {
    memcpy(p, in2, in2_len);
    p += in2_len;
  }
  len = p - out;
  if (sz != len)
    memset(p, 0, sz - len);
  if (out_len != ((void *)0))
    *out_len = sz;
  return 1;
}

c_tu_end sourceTU

end OpenSSL.CryptoSha.Sha3Encode
