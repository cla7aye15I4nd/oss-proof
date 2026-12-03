import C99.DSL

set_option maxRecDepth 2000000
set_option maxHeartbeats 0

namespace Nghttp2.Lib.Alpn

open C99

c_tu_begin alpnTU "lib/nghttp2_alpn.c"


c_typedef unsigned long size_t;

c_typedef signed char __int8_t;

c_typedef unsigned char __uint8_t;

c_typedef short __int16_t;

c_typedef unsigned short __uint16_t;

c_typedef int __int32_t;

c_typedef unsigned int __uint32_t;

c_typedef long __int64_t;

c_typedef unsigned long __uint64_t;

c_typedef __int8_t int8_t;

c_typedef __int16_t int16_t;

c_typedef __int32_t int32_t;

c_typedef __int64_t int64_t;

c_typedef __uint8_t uint8_t;

c_typedef __uint16_t uint16_t;

c_typedef __uint32_t uint32_t;

c_typedef __uint64_t uint64_t;

c_proto int nghttp2_select_next_protocol(unsigned char * * out, unsigned char * outlen, const unsigned char * in, unsigned int inlen);

c_proto int nghttp2_select_alpn(const unsigned char * * out, unsigned char * outlen, const unsigned char * in, unsigned int inlen);

c_pp "extern int memcmp(const void *, const void *, size_t) __attribute__((nothrow, pure, nonnull(1, 2)));"
c_proto extern int memcmp(const void * __s1, const void * __s2, size_t __n);

c_fn static inline int8_t nghttp2_max_int8(int8_t a, int8_t b) {
  return a < b ? b : a;
}

c_fn static inline int16_t nghttp2_max_int16(int16_t a, int16_t b) {
  return a < b ? b : a;
}

c_fn static inline int32_t nghttp2_max_int32(int32_t a, int32_t b) {
  return a < b ? b : a;
}

c_fn static inline int64_t nghttp2_max_int64(int64_t a, int64_t b) {
  return a < b ? b : a;
}

c_fn static inline uint8_t nghttp2_max_uint8(uint8_t a, uint8_t b) {
  return a < b ? b : a;
}

c_fn static inline uint16_t nghttp2_max_uint16(uint16_t a, uint16_t b) {
  return a < b ? b : a;
}

c_fn static inline uint32_t nghttp2_max_uint32(uint32_t a, uint32_t b) {
  return a < b ? b : a;
}

c_fn static inline uint64_t nghttp2_max_uint64(uint64_t a, uint64_t b) {
  return a < b ? b : a;
}

c_fn static inline size_t nghttp2_max_size(size_t a, size_t b) {
  return a < b ? b : a;
}

c_fn static inline int8_t nghttp2_min_int8(int8_t a, int8_t b) {
  return a < b ? a : b;
}

c_fn static inline int16_t nghttp2_min_int16(int16_t a, int16_t b) {
  return a < b ? a : b;
}

c_fn static inline int32_t nghttp2_min_int32(int32_t a, int32_t b) {
  return a < b ? a : b;
}

c_fn static inline int64_t nghttp2_min_int64(int64_t a, int64_t b) {
  return a < b ? a : b;
}

c_fn static inline uint8_t nghttp2_min_uint8(uint8_t a, uint8_t b) {
  return a < b ? a : b;
}

c_fn static inline uint16_t nghttp2_min_uint16(uint16_t a, uint16_t b) {
  return a < b ? a : b;
}

c_fn static inline uint32_t nghttp2_min_uint32(uint32_t a, uint32_t b) {
  return a < b ? a : b;
}

c_fn static inline uint64_t nghttp2_min_uint64(uint64_t a, uint64_t b) {
  return a < b ? a : b;
}

c_fn static inline size_t nghttp2_min_size(size_t a, size_t b) {
  return a < b ? a : b;
}

c_global extern const uint8_t nghttp2_downcase_tbl[];

c_fn static inline uint8_t nghttp2_downcase_byte(uint8_t c) {
  return nghttp2_downcase_tbl[c];
}

c_fn static int select_alpn(const unsigned char * * out, unsigned char * outlen, const unsigned char * in, unsigned int inlen, const char * key, unsigned int keylen) {
  unsigned int i;
  for (i = 0; i < inlen && keylen <= inlen - i; ) {
    if (memcmp(&in[i], key, keylen) == 0) {
      *out = (unsigned char *)&in[i + 1];
      *outlen = in[i];
      return 0;
    }
    if (inlen - i <= (unsigned int)in[i]) {
      break;
    }
    i += (unsigned int)(in[i] + 1);
  }
  return -1;
}

c_fn int nghttp2_select_next_protocol(unsigned char * * out, unsigned char * outlen, const unsigned char * in, unsigned int inlen) {
  if (select_alpn((const unsigned char * *)out, outlen, in, inlen, "\x02h2", ((sizeof(("\x02h2"))) - 1)) == 0) {
    return 1;
  }
  if (select_alpn((const unsigned char * *)out, outlen, in, inlen, "\x08http/1.1", ((sizeof(("\x08http/1.1"))) - 1)) == 0) {
    return 0;
  }
  return -1;
}

c_fn int nghttp2_select_alpn(const unsigned char * * out, unsigned char * outlen, const unsigned char * in, unsigned int inlen) {
  if (select_alpn(out, outlen, in, inlen, "\x02h2", ((sizeof(("\x02h2"))) - 1)) == 0) {
    return 1;
  }
  if (select_alpn(out, outlen, in, inlen, "\x08http/1.1", ((sizeof(("\x08http/1.1"))) - 1)) == 0) {
    return 0;
  }
  return -1;
}

c_tu_end alpnTU

end Nghttp2.Lib.Alpn
