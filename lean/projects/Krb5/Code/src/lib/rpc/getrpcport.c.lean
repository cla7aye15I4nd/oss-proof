import C99.DSL

set_option maxRecDepth 2000000
set_option maxHeartbeats 0

namespace Krb5.LibRpc.Getrpcport

open C99

c_tu_begin sourceTU "src/lib/rpc/getrpcport.c"


c_typedef unsigned long size_t;

c_typedef unsigned short __u_short;

c_typedef unsigned short __uint16_t;

c_typedef unsigned int __uint32_t;

c_pp "extern void * memmove(void *, const void *, size_t) __attribute__((nothrow, nonnull(1, 2)));"
c_proto extern void * memmove(void * __dest, const void * __src, size_t __n);

c_pp "extern void * memset(void *, int, size_t) __attribute__((nothrow, nonnull(1)));"
c_proto extern void * memset(void * __s, int __c, size_t __n);

c_typedef __u_short u_short;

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

c_typedef uint32_t rpcprog_t;

c_typedef uint32_t rpcvers_t;

c_typedef uint32_t rpcprot_t;

c_proto extern int gssrpc_getrpcport(char * arg0, rpcprog_t arg1, rpcvers_t arg2, rpcprot_t arg3);

c_proto extern u_short gssrpc_pmap_getport(struct sockaddr_in * arg0, rpcprog_t arg1, rpcvers_t arg2, rpcprot_t arg3);

c_struct hostent {
  char * h_name;
  char * * h_aliases;
  int h_addrtype;
  int h_length;
  char * * h_addr_list;
};

c_proto extern struct hostent * gethostbyname(const char * __name);

c_fn int gssrpc_getrpcport(char * host, rpcprog_t prognum, rpcvers_t versnum, rpcprot_t proto) {
  struct sockaddr_in addr;
  struct hostent * hp;
  if ((hp = gethostbyname(host)) == ((void *)0))
    return (0);
  memset(&addr, 0, (sizeof((addr))));
  memmove((char *)&addr.sin_addr, hp->h_addr_list[0], (sizeof((addr.sin_addr))));
  addr.sin_family = 2;
  addr.sin_port = 0;
  return (gssrpc_pmap_getport(&addr, prognum, versnum, proto));
}

c_tu_end sourceTU

end Krb5.LibRpc.Getrpcport
