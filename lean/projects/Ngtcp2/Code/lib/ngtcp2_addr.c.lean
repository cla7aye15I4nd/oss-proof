import C99.DSL
import Ngtcp2.Contract

set_option maxRecDepth 2000000
set_option maxHeartbeats 0

namespace Ngtcp2.Addr

open C99 Machine

c_spec_lib C99.Spec
c_spec_pred struct_valid [tags, m] := Ngtcp2.Spec.StructValid
c_spec_pred struct_valid_out [tags, m'] := Ngtcp2.Spec.StructValid
c_spec_pred struct_writable [tags, owned, m] := Ngtcp2.Spec.StructWritable
c_spec_pred struct_mut_valid [tags, owned, m] := Ngtcp2.Spec.StructMutValid

c_tu_begin sourceTU "lib/ngtcp2_addr.c"


c_typedef unsigned long size_t;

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

c_struct ngtcp2_addr {
  ngtcp2_sockaddr * addr;
  ngtcp2_socklen addrlen;
};

c_typedef struct ngtcp2_addr ngtcp2_addr;

c_proto ngtcp2_addr * ngtcp2_addr_init(ngtcp2_addr * dest, const ngtcp2_sockaddr * addr, ngtcp2_socklen addrlen);

c_proto void ngtcp2_addr_copy_byte(ngtcp2_addr * dest, const ngtcp2_sockaddr * addr, ngtcp2_socklen addrlen);

c_proto void ngtcp2_addr_copy(ngtcp2_addr * dest, const ngtcp2_addr * src);

c_proto int ngtcp2_addr_eq(const ngtcp2_addr * a, const ngtcp2_addr * b);

c_proto uint32_t ngtcp2_addr_cmp(const ngtcp2_addr * a, const ngtcp2_addr * b);

c_proto int ngtcp2_addr_empty(const ngtcp2_addr * addr);

c_proto int ngtcp2_sockaddr_eq(const ngtcp2_sockaddr * a, const ngtcp2_sockaddr * b);

c_pp "extern void * memcpy(void *restrict, const void *restrict, size_t) __attribute__((nothrow, nonnull(1, 2)));"
c_proto extern void * memcpy(void * __dest, const void * __src, size_t __n);

c_pp "extern int memcmp(const void *, const void *, size_t) __attribute__((nothrow, pure, nonnull(1, 2)));"
c_proto extern int memcmp(const void * __s1, const void * __s2, size_t __n);

c_pp "void ngtcp2_unreachable_fail(const char *, int, const char *) __attribute__((noreturn));"
c_proto void ngtcp2_unreachable_fail(const char * file, int line, const char * func);

c_fn ngtcp2_addr * ngtcp2_addr_init(ngtcp2_addr * dest, const ngtcp2_sockaddr * addr, ngtcp2_socklen addrlen) {
  *dest = (ngtcp2_addr){ (ngtcp2_sockaddr *)addr, addrlen };
  return dest;
}

c_fn void ngtcp2_addr_copy(ngtcp2_addr * dest, const ngtcp2_addr * src) {
  dest->addrlen = src->addrlen;
  if (src->addrlen) {
    memcpy(dest->addr, src->addr, (size_t)src->addrlen);
  }
}

c_fn void ngtcp2_addr_copy_byte(ngtcp2_addr * dest, const ngtcp2_sockaddr * addr, ngtcp2_socklen addrlen) {
  dest->addrlen = addrlen;
  if (addrlen) {
    memcpy(dest->addr, addr, (size_t)addrlen);
  }
}

c_fn int ngtcp2_sockaddr_eq(const ngtcp2_sockaddr * a, const ngtcp2_sockaddr * b) {
  if (a->sa_family != b->sa_family) {
    return 0;
  }
  switch (a->sa_family) {
  case 2:
    {
      const ngtcp2_sockaddr_in * ai = (void *)a;
      const ngtcp2_sockaddr_in * bi = (void *)b;
      return ai->sin_port == bi->sin_port && memcmp(&ai->sin_addr, &bi->sin_addr, (sizeof((ai->sin_addr)))) == 0;
    }
  case 10:
    {
      const ngtcp2_sockaddr_in6 * ai = (void *)a;
      const ngtcp2_sockaddr_in6 * bi = (void *)b;
      return ai->sin6_port == bi->sin6_port && memcmp(&ai->sin6_addr, &bi->sin6_addr, (sizeof((ai->sin6_addr)))) == 0;
    }
  default:
    ngtcp2_unreachable_fail("ngtcp2_addr.c", 74, __func__);
  }
}

c_fn int ngtcp2_addr_eq(const ngtcp2_addr * a, const ngtcp2_addr * b) {
  if (a->addrlen == 0 || b->addrlen == 0) {
    return a->addrlen == b->addrlen;
  }
  if (a->addr == ((void *)0) || b->addr == ((void *)0) || a->addrlen < (ngtcp2_socklen)(sizeof((a->addr->sa_family))) || b->addrlen < (ngtcp2_socklen)(sizeof((b->addr->sa_family))) || a->addr->sa_family != b->addr->sa_family) {
    return 0;
  }
  switch (a->addr->sa_family) {
  case 2:
    if (a->addrlen < (ngtcp2_socklen)(sizeof(ngtcp2_sockaddr_in)) || b->addrlen < (ngtcp2_socklen)(sizeof(ngtcp2_sockaddr_in))) {
      return 0;
    }
    return ngtcp2_sockaddr_eq(a->addr, b->addr);
  case 10:
    if (a->addrlen < (ngtcp2_socklen)(sizeof(ngtcp2_sockaddr_in6)) || b->addrlen < (ngtcp2_socklen)(sizeof(ngtcp2_sockaddr_in6))) {
      return 0;
    }
    return ngtcp2_sockaddr_eq(a->addr, b->addr);
  default:
    return 0;
  }
}

c_fn uint32_t ngtcp2_addr_cmp(const ngtcp2_addr * aa, const ngtcp2_addr * bb) {
  uint32_t flags = 0U;
  const ngtcp2_sockaddr * a = aa->addr;
  const ngtcp2_sockaddr * b = bb->addr;
  if (a->sa_family != b->sa_family) {
    return 4U;
  }
  switch (a->sa_family) {
  case 2:
    {
      const ngtcp2_sockaddr_in * ai = (void *)a;
      const ngtcp2_sockaddr_in * bi = (void *)b;
      if (memcmp(&ai->sin_addr, &bi->sin_addr, (sizeof((ai->sin_addr))))) {
        flags |= 1U;
      }
      if (ai->sin_port != bi->sin_port) {
        flags |= 2U;
      }
      return flags;
    }
  case 10:
    {
      const ngtcp2_sockaddr_in6 * ai = (void *)a;
      const ngtcp2_sockaddr_in6 * bi = (void *)b;
      if (memcmp(&ai->sin6_addr, &bi->sin6_addr, (sizeof((ai->sin6_addr))))) {
        flags |= 1U;
      }
      if (ai->sin6_port != bi->sin6_port) {
        flags |= 2U;
      }
      return flags;
    }
  default:
    ngtcp2_unreachable_fail("ngtcp2_addr.c", 139, __func__);
  }
}

c_fn int ngtcp2_addr_empty(const ngtcp2_addr * addr)
  requires struct_valid(addr, lean("ngtcp2_addr"));
  ensures true;
{
  return addr->addrlen == 0;
}

c_tu_end sourceTU

end Ngtcp2.Addr
