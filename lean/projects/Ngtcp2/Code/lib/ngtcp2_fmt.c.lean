import C99.DSL

set_option maxRecDepth 2000000
set_option maxHeartbeats 0

namespace Ngtcp2.Fmt

open C99

c_tu_begin sourceTU "lib/ngtcp2_fmt.c"


c_typedef unsigned long size_t;

c_typedef unsigned char __uint8_t;

c_typedef unsigned short __uint16_t;

c_typedef unsigned int __uint32_t;

c_typedef long __int64_t;

c_typedef unsigned long __uint64_t;

c_typedef __int64_t int64_t;

c_typedef __uint8_t uint8_t;

c_typedef __uint16_t uint16_t;

c_typedef __uint32_t uint32_t;

c_typedef __uint64_t uint64_t;

c_typedef uint32_t in_addr_t;

c_struct in_addr {
  in_addr_t s_addr;
};

c_struct in6_addr {
  union {
    uint8_t __u6_addr8[16];
    uint16_t __u6_addr16[8];
    uint32_t __u6_addr32[4];
  } __in6_u;
};

c_struct ngtcp2_cid {
  size_t datalen;
  uint8_t data[20];
};

c_typedef struct ngtcp2_cid ngtcp2_cid;

c_struct ngtcp2_stateless_reset_token {
  uint8_t data[16];
};

c_typedef struct ngtcp2_stateless_reset_token ngtcp2_stateless_reset_token;

c_typedef struct in_addr ngtcp2_in_addr;

c_typedef struct in6_addr ngtcp2_in6_addr;

c_struct ngtcp2_path_challenge_data {
  uint8_t data[8];
};

c_typedef struct ngtcp2_path_challenge_data ngtcp2_path_challenge_data;

c_struct ngtcp2_fmt_hex {
  uint64_t n;
};

c_typedef struct ngtcp2_fmt_hex ngtcp2_fmt_hex;

c_fn static inline ngtcp2_fmt_hex ngtcp2_fmt_hex_init(uint64_t n) {
  return (ngtcp2_fmt_hex){ n };
}

c_fn static inline ngtcp2_fmt_hex ngtcp2_fmt_hex_signed_init(int64_t n) {
  return ngtcp2_fmt_hex_init((uint64_t)n);
}

c_fn static inline ngtcp2_fmt_hex ngtcp2_fmt_hex_long_int_init(long n) {
  return ngtcp2_fmt_hex_init((unsigned long)n);
}

c_fn static inline ngtcp2_fmt_hex ngtcp2_fmt_hex_int_init(int n) {
  return ngtcp2_fmt_hex_init((unsigned int)n);
}

c_fn static inline ngtcp2_fmt_hex ngtcp2_fmt_hex_short_int_init(short n) {
  return ngtcp2_fmt_hex_init((unsigned short)n);
}

c_fn static inline ngtcp2_fmt_hex ngtcp2_fmt_hex_signed_char_init(signed char n) {
  return ngtcp2_fmt_hex_init((unsigned char)n);
}

c_fn static inline ngtcp2_fmt_hex ngtcp2_fmt_hex_char_init(char n) {
  return ngtcp2_fmt_hex_init((unsigned char)n);
}

c_struct ngtcp2_fmt_hexw {
  uint64_t n;
  size_t width;
};

c_typedef struct ngtcp2_fmt_hexw ngtcp2_fmt_hexw;

c_fn static inline ngtcp2_fmt_hexw ngtcp2_fmt_hexw_init(uint64_t n, size_t width) {
  return (ngtcp2_fmt_hexw){ n, width };
}

c_fn static inline ngtcp2_fmt_hexw ngtcp2_fmt_hexw_signed_init(int64_t n, size_t width) {
  return ngtcp2_fmt_hexw_init((uint64_t)n, width);
}

c_fn static inline ngtcp2_fmt_hexw ngtcp2_fmt_hexw_long_int_init(long n, size_t width) {
  return ngtcp2_fmt_hexw_init((unsigned long)n, width);
}

c_fn static inline ngtcp2_fmt_hexw ngtcp2_fmt_hexw_int_init(int n, size_t width) {
  return ngtcp2_fmt_hexw_init((unsigned int)n, width);
}

c_fn static inline ngtcp2_fmt_hexw ngtcp2_fmt_hexw_short_int_init(short n, size_t width) {
  return ngtcp2_fmt_hexw_init((unsigned short)n, width);
}

c_fn static inline ngtcp2_fmt_hexw ngtcp2_fmt_hexw_signed_char_init(signed char n, size_t width) {
  return ngtcp2_fmt_hexw_init((unsigned char)n, width);
}

c_fn static inline ngtcp2_fmt_hexw ngtcp2_fmt_hexw_char_init(char n, size_t width) {
  return ngtcp2_fmt_hexw_init((unsigned char)n, width);
}

c_struct ngtcp2_fmt_uint64w {
  uint64_t n;
  size_t width;
};

c_typedef struct ngtcp2_fmt_uint64w ngtcp2_fmt_uint64w;

c_fn static inline ngtcp2_fmt_uint64w uintw(uint64_t n, size_t width) {
  return (ngtcp2_fmt_uint64w){ n, width };
}

c_struct ngtcp2_fmt_bhex {
  const uint8_t * data;
  size_t len;
};

c_typedef struct ngtcp2_fmt_bhex ngtcp2_fmt_bhex;

c_fn static inline ngtcp2_fmt_bhex bhex(const uint8_t * data, size_t len) {
  return (ngtcp2_fmt_bhex){ data, len };
}

c_struct ngtcp2_fmt_printable_ascii {
  const uint8_t * data;
  size_t len;
};

c_typedef struct ngtcp2_fmt_printable_ascii ngtcp2_fmt_printable_ascii;

c_fn static inline ngtcp2_fmt_printable_ascii ascii(const uint8_t * data, size_t len) {
  return (ngtcp2_fmt_printable_ascii){ data, len };
}

c_proto char * ngtcp2_fmt_write_int64(char * dest, int64_t n);

c_proto char * ngtcp2_fmt_write_uint64(char * dest, uint64_t n);

c_proto char * ngtcp2_fmt_write_char(char * dest, char c);

c_proto char * ngtcp2_fmt_write_str(char * dest, const char * s);

c_proto char * ngtcp2_fmt_write_uint64w(char * dest, ngtcp2_fmt_uint64w f);

c_proto char * ngtcp2_fmt_write_hex(char * dest, ngtcp2_fmt_hex f);

c_proto char * ngtcp2_fmt_write_hexw(char * dest, ngtcp2_fmt_hexw f);

c_proto char * ngtcp2_fmt_write_cid(char * dest, const ngtcp2_cid * cid);

c_proto char * ngtcp2_fmt_write_stateless_reset_token(char * dest, const ngtcp2_stateless_reset_token * token);

c_proto char * ngtcp2_fmt_write_path_challenge_data(char * dest, const ngtcp2_path_challenge_data * data);

c_proto char * ngtcp2_fmt_write_bhex(char * dest, ngtcp2_fmt_bhex f);

c_proto char * ngtcp2_fmt_write_in_addr(char * dest, const ngtcp2_in_addr * addr);

c_proto char * ngtcp2_fmt_write_in6_addr(char * dest, const ngtcp2_in6_addr * addr);

c_proto char * ngtcp2_fmt_write_printable_ascii(char * dest, const ngtcp2_fmt_printable_ascii f);

c_pp "extern unsigned long strlen(const char *) __attribute__((nothrow, pure, nonnull(1)));"
c_proto extern unsigned long strlen(const char * __s);

c_proto void * ngtcp2_cpymem(void * dest, const void * src, size_t n);

c_proto uint8_t * ngtcp2_setmem(uint8_t * dest, uint8_t b, size_t n);

c_proto uint8_t * ngtcp2_encode_hex(uint8_t * dest, const uint8_t * data, size_t len);

c_proto size_t ngtcp2_encode_uint_hexlen(uint64_t n);

c_proto uint8_t * ngtcp2_encode_uint_hex(uint8_t * dest, uint64_t n);

c_proto uint8_t * ngtcp2_encode_ipv4(uint8_t * dest, const ngtcp2_in_addr * addr);

c_proto uint8_t * ngtcp2_encode_ipv6(uint8_t * dest, const ngtcp2_in6_addr * addr);

c_proto uint8_t * ngtcp2_encode_printable_ascii(uint8_t * dest, const uint8_t * data, size_t len);

c_proto size_t ngtcp2_encode_uintlen(uint64_t n);

c_proto uint8_t * ngtcp2_encode_uint(uint8_t * dest, uint64_t n);

c_fn char * ngtcp2_fmt_write_int64(char * dest, int64_t n) {
  if (n < 0) {
    *dest++ = '-';
    return ngtcp2_fmt_write_uint64(dest, 0 - (uint64_t)n);
  }
  return ngtcp2_fmt_write_uint64(dest, (uint64_t)n);
}

c_fn char * ngtcp2_fmt_write_uint64(char * dest, uint64_t n) {
  return (char *)ngtcp2_encode_uint((uint8_t *)dest, n);
}

c_fn char * ngtcp2_fmt_write_char(char * dest, char c) {
  *dest++ = c;
  return dest;
}

c_fn char * ngtcp2_fmt_write_str(char * dest, const char * s) {
  return ngtcp2_cpymem(dest, s, strlen(s));
}

c_fn static char * fill_zero(char * dest, size_t len, size_t width) {
  if (len < width) {
    return (char *)ngtcp2_setmem((uint8_t *)dest, '0', width - len);
  }
  return dest;
}

c_fn char * ngtcp2_fmt_write_uint64w(char * dest, ngtcp2_fmt_uint64w f) {
  size_t len = ngtcp2_encode_uintlen(f.n);
  return (char *)ngtcp2_encode_uint((uint8_t *)fill_zero(dest, len, f.width), f.n);
}

c_fn char * ngtcp2_fmt_write_hex(char * dest, ngtcp2_fmt_hex f) {
  return (char *)ngtcp2_encode_uint_hex((uint8_t *)dest, f.n);
}

c_fn char * ngtcp2_fmt_write_hexw(char * dest, ngtcp2_fmt_hexw f) {
  size_t len = ngtcp2_encode_uint_hexlen(f.n);
  return (char *)ngtcp2_encode_uint_hex((uint8_t *)fill_zero(dest, len, f.width), f.n);
}

c_fn char * ngtcp2_fmt_write_cid(char * dest, const ngtcp2_cid * cid) {
  return (char *)ngtcp2_encode_hex((uint8_t *)dest, cid->data, cid->datalen);
}

c_fn char * ngtcp2_fmt_write_stateless_reset_token(char * dest, const ngtcp2_stateless_reset_token * token) {
  return (char *)ngtcp2_encode_hex((uint8_t *)dest, token->data, (sizeof((token->data))));
}

c_fn char * ngtcp2_fmt_write_path_challenge_data(char * dest, const ngtcp2_path_challenge_data * data) {
  return (char *)ngtcp2_encode_hex((uint8_t *)dest, data->data, (sizeof((data->data))));
}

c_fn char * ngtcp2_fmt_write_bhex(char * dest, ngtcp2_fmt_bhex f) {
  return (char *)ngtcp2_encode_hex((uint8_t *)dest, f.data, f.len);
}

c_fn char * ngtcp2_fmt_write_in_addr(char * dest, const ngtcp2_in_addr * addr) {
  return (char *)ngtcp2_encode_ipv4((uint8_t *)dest, addr);
}

c_fn char * ngtcp2_fmt_write_in6_addr(char * dest, const ngtcp2_in6_addr * addr) {
  return (char *)ngtcp2_encode_ipv6((uint8_t *)dest, addr);
}

c_fn char * ngtcp2_fmt_write_printable_ascii(char * dest, const ngtcp2_fmt_printable_ascii f) {
  return (char *)ngtcp2_encode_printable_ascii((uint8_t *)dest, f.data, f.len);
}

c_tu_end sourceTU

end Ngtcp2.Fmt
