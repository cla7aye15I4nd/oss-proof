import C99.DSL

set_option maxRecDepth 2000000
set_option maxHeartbeats 0

namespace Krb5.LibRpc.GetMyaddress

open C99

c_tu_begin sourceTU "src/lib/rpc/get_myaddress.c"


c_typedef unsigned long size_t;

c_pp "extern void * memset(void *, int, size_t) __attribute__((nothrow, nonnull(1)));"
c_proto extern void * memset(void * __s, int __c, size_t __n);

c_typedef unsigned short __u_short;

c_typedef unsigned short __uint16_t;

c_typedef unsigned int __uint32_t;

c_typedef __u_short u_short;

c_fn static inline __uint16_t __bswap_16(__uint16_t __bsx) {
  return ((__uint16_t)((((__bsx) >> 8) & 255) | (((__bsx) & 255) << 8)));
}

c_fn static inline __uint32_t __bswap_32(__uint32_t __bsx) {
  return ((((__bsx) & 4278190080U) >> 24) | (((__bsx) & 16711680U) >> 8) | (((__bsx) & 65280U) << 8) | (((__bsx) & 255U) << 24));
}

c_typedef __uint16_t uint16_t;

c_typedef __uint32_t uint32_t;

c_typedef unsigned short sa_family_t;

c_typedef uint32_t in_addr_t;

c_struct in_addr {
  in_addr_t s_addr;
};

c_typedef uint16_t in_port_t;

c_pp "struct __attribute__((may_alias)) sockaddr_in;"
c_struct sockaddr_in {
  sa_family_t sin_family;
  in_port_t sin_port;
  struct in_addr sin_addr;
  unsigned char sin_zero[8];
};

c_proto extern int gssrpc_get_myaddress(struct sockaddr_in * arg0);

c_fn int gssrpc_get_myaddress(struct sockaddr_in * addr) {
  memset(addr, 0, (sizeof((*addr))));
  addr->sin_family = 2;
  addr->sin_port = __bswap_16(((u_short)111));
  addr->sin_addr.s_addr = __bswap_32(((in_addr_t)2130706433));
  return (0);
}

c_tu_end sourceTU

end Krb5.LibRpc.GetMyaddress
