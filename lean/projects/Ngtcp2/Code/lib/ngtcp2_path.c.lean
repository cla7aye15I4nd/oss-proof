import C99.DSL

set_option maxRecDepth 2000000
set_option maxHeartbeats 0

namespace Ngtcp2.Path

open C99

c_tu_begin sourceTU "lib/ngtcp2_path.c"

c_typedef unsigned char __uint8_t;

c_typedef unsigned short __uint16_t;

c_typedef unsigned int __uint32_t;

c_typedef unsigned int __socklen_t;

c_typedef __uint8_t uint8_t;

c_typedef __uint16_t uint16_t;

c_typedef __uint32_t uint32_t;

c_typedef __socklen_t socklen_t;

c_typedef unsigned short sa_family_t;

c_struct sockaddr {
  sa_family_t sa_family;
  char sa_data[14];
};

c_typedef uint32_t in_addr_t;

c_struct in_addr {
  in_addr_t s_addr;
};

c_typedef uint16_t in_port_t;

c_struct in6_addr {
  union {
    uint8_t __u6_addr8[16];
    uint16_t __u6_addr16[8];
    uint32_t __u6_addr32[4];
  } __in6_u;
};

c_struct sockaddr_in {
  sa_family_t sin_family;
  in_port_t sin_port;
  struct in_addr sin_addr;
  unsigned char sin_zero[8];
};

c_struct sockaddr_in6 {
  sa_family_t sin6_family;
  in_port_t sin6_port;
  uint32_t sin6_flowinfo;
  struct in6_addr sin6_addr;
  uint32_t sin6_scope_id;
};

c_typedef struct sockaddr ngtcp2_sockaddr;

c_typedef struct sockaddr_in ngtcp2_sockaddr_in;

c_typedef struct sockaddr_in6 ngtcp2_sockaddr_in6;

c_typedef socklen_t ngtcp2_socklen;

c_union ngtcp2_sockaddr_union {
  ngtcp2_sockaddr sa;
  ngtcp2_sockaddr_in in;
  ngtcp2_sockaddr_in6 in6;
};

c_typedef union ngtcp2_sockaddr_union ngtcp2_sockaddr_union;

c_struct ngtcp2_addr {
  ngtcp2_sockaddr * addr;
  ngtcp2_socklen addrlen;
};

c_typedef struct ngtcp2_addr ngtcp2_addr;

c_struct ngtcp2_path {
  ngtcp2_addr local;
  ngtcp2_addr remote;
  void * user_data;
};

c_typedef struct ngtcp2_path ngtcp2_path;

c_struct ngtcp2_path_storage {
  ngtcp2_path path;
  ngtcp2_sockaddr_union local_addrbuf;
  ngtcp2_sockaddr_union remote_addrbuf;
};

c_typedef struct ngtcp2_path_storage ngtcp2_path_storage;

c_proto ngtcp2_addr * ngtcp2_addr_init(ngtcp2_addr * dest, const ngtcp2_sockaddr * addr, ngtcp2_socklen addrlen);

c_proto void ngtcp2_addr_copy_byte(ngtcp2_addr * dest, const ngtcp2_sockaddr * addr, ngtcp2_socklen addrlen);

c_proto void ngtcp2_path_storage_init(ngtcp2_path_storage * ps, const ngtcp2_sockaddr * local_addr, ngtcp2_socklen local_addrlen, const ngtcp2_sockaddr * remote_addr, ngtcp2_socklen remote_addrlen, void * user_data);

c_proto void ngtcp2_path_storage_zero(ngtcp2_path_storage * ps);

c_proto void ngtcp2_path_copy(ngtcp2_path * dest, const ngtcp2_path * src);

c_proto int ngtcp2_path_eq(const ngtcp2_path * a, const ngtcp2_path * b);

c_proto void ngtcp2_path_storage_init2(ngtcp2_path_storage * ps, const ngtcp2_path * path);

c_proto void ngtcp2_addr_copy(ngtcp2_addr * dest, const ngtcp2_addr * src);

c_proto int ngtcp2_addr_eq(const ngtcp2_addr * a, const ngtcp2_addr * b);

c_fn void ngtcp2_path_copy(ngtcp2_path * dest, const ngtcp2_path * src) {
  ngtcp2_addr_copy(&dest->local, &src->local);
  ngtcp2_addr_copy(&dest->remote, &src->remote);
  dest->user_data = src->user_data;
}

c_fn int ngtcp2_path_eq(const ngtcp2_path * a, const ngtcp2_path * b) {
  return ngtcp2_addr_eq(&a->local, &b->local) && ngtcp2_addr_eq(&a->remote, &b->remote);
}

c_fn void ngtcp2_path_storage_init(ngtcp2_path_storage * ps, const ngtcp2_sockaddr * local_addr, ngtcp2_socklen local_addrlen, const ngtcp2_sockaddr * remote_addr, ngtcp2_socklen remote_addrlen, void * user_data) {
  ngtcp2_addr_init(&ps->path.local, (const ngtcp2_sockaddr *)&ps->local_addrbuf, 0);
  ngtcp2_addr_init(&ps->path.remote, (const ngtcp2_sockaddr *)&ps->remote_addrbuf, 0);
  ngtcp2_addr_copy_byte(&ps->path.local, local_addr, local_addrlen);
  ngtcp2_addr_copy_byte(&ps->path.remote, remote_addr, remote_addrlen);
  ps->path.user_data = user_data;
}

c_fn void ngtcp2_path_storage_init2(ngtcp2_path_storage * ps, const ngtcp2_path * path) {
  ngtcp2_path_storage_init(ps, path->local.addr, path->local.addrlen, path->remote.addr, path->remote.addrlen, path->user_data);
}

c_fn void ngtcp2_path_storage_zero(ngtcp2_path_storage * ps) {
  ngtcp2_addr_init(&ps->path.local, (const ngtcp2_sockaddr *)&ps->local_addrbuf, 0);
  ngtcp2_addr_init(&ps->path.remote, (const ngtcp2_sockaddr *)&ps->remote_addrbuf, 0);
  ps->path.user_data = ((void *)0);
}

c_tu_end sourceTU

end Ngtcp2.Path
