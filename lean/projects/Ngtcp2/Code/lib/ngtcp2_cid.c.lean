import C99.DSL
import Ngtcp2.Contract

set_option maxRecDepth 2000000
set_option maxHeartbeats 0

namespace Ngtcp2.Cid

open C99 Machine

c_spec_lib C99.Spec
c_spec_pred struct_valid [tags, m] := Ngtcp2.Spec.StructValid
c_spec_pred struct_valid_out [tags, m'] := Ngtcp2.Spec.StructValid
c_spec_pred struct_writable [tags, owned, m] := Ngtcp2.Spec.StructWritable
c_spec_pred struct_mut_valid [tags, owned, m] := Ngtcp2.Spec.StructMutValid

c_tu_begin sourceTU "lib/ngtcp2_cid.c"


c_typedef unsigned long size_t;

c_typedef unsigned char __uint8_t;

c_typedef unsigned short __uint16_t;

c_typedef unsigned int __uint32_t;

c_typedef unsigned long __uint64_t;

c_typedef unsigned int __socklen_t;

c_typedef __uint8_t uint8_t;

c_typedef __uint16_t uint16_t;

c_typedef __uint32_t uint32_t;

c_typedef __uint64_t uint64_t;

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

c_typedef uint64_t ngtcp2_tstamp;

c_struct ngtcp2_cid {
  size_t datalen;
  uint8_t data[20];
};

c_typedef struct ngtcp2_cid ngtcp2_cid;

c_proto void ngtcp2_cid_init(ngtcp2_cid * cid, const uint8_t * data, size_t datalen);

c_proto int ngtcp2_cid_eq(const ngtcp2_cid * a, const ngtcp2_cid * b);

c_struct ngtcp2_stateless_reset_token {
  uint8_t data[16];
};

c_typedef struct ngtcp2_stateless_reset_token ngtcp2_stateless_reset_token;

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

c_struct ngtcp2_cid_token2 {
  uint64_t seq;
  ngtcp2_cid cid;
  ngtcp2_path_storage ps;
  ngtcp2_stateless_reset_token token;
  uint8_t token_present;
};

c_typedef struct ngtcp2_cid_token2 ngtcp2_cid_token2;

c_proto void ngtcp2_path_storage_zero(ngtcp2_path_storage * ps);

c_proto void ngtcp2_path_copy(ngtcp2_path * dest, const ngtcp2_path * src);

c_proto int ngtcp2_path_eq(const ngtcp2_path * a, const ngtcp2_path * b);

c_struct ngtcp2_pq_entry {
  size_t index;
};

c_typedef struct ngtcp2_pq_entry ngtcp2_pq_entry;

c_proto void ngtcp2_path_storage_init2(ngtcp2_path_storage * ps, const ngtcp2_path * path);

c_struct ngtcp2_scid {
  ngtcp2_pq_entry pe;
  uint64_t seq;
  ngtcp2_cid cid;
  ngtcp2_tstamp retired_ts;
  uint8_t flags;
};

c_typedef struct ngtcp2_scid ngtcp2_scid;

c_struct ngtcp2_dcid {
  uint64_t seq;
  ngtcp2_cid cid;
  ngtcp2_path_storage ps;
  ngtcp2_tstamp retired_ts;
  ngtcp2_tstamp bound_ts;
  uint64_t bytes_sent;
  uint64_t bytes_recv;
  size_t max_udp_payload_size;
  uint64_t scid_seq;
  uint8_t flags;
  ngtcp2_stateless_reset_token token;
};

c_typedef struct ngtcp2_dcid ngtcp2_dcid;

c_proto void ngtcp2_cid_zero(ngtcp2_cid * cid);

c_proto int ngtcp2_cid_less(const ngtcp2_cid * lhs, const ngtcp2_cid * rhs);

c_proto int ngtcp2_cid_empty(const ngtcp2_cid * cid);

c_proto void ngtcp2_scid_init(ngtcp2_scid * scid, uint64_t seq, const ngtcp2_cid * cid);

c_proto void ngtcp2_scid_copy(ngtcp2_scid * dest, const ngtcp2_scid * src);

c_proto void ngtcp2_dcid_init(ngtcp2_dcid * dcid, uint64_t seq, const ngtcp2_cid * cid, const ngtcp2_stateless_reset_token * token);

c_proto void ngtcp2_dcid_set_token(ngtcp2_dcid * dcid, const ngtcp2_stateless_reset_token * token);

c_proto void ngtcp2_dcid_set_path(ngtcp2_dcid * dcid, const ngtcp2_path * path);

c_proto void ngtcp2_dcid_copy(ngtcp2_dcid * dest, const ngtcp2_dcid * src);

c_proto void ngtcp2_dcid_copy_cid_token(ngtcp2_dcid * dest, const ngtcp2_dcid * src);

c_proto int ngtcp2_dcid_verify_stateless_reset_token(const ngtcp2_dcid * dcid, const ngtcp2_path * path, const ngtcp2_stateless_reset_token * token);

c_struct ngtcp2_path_history_entry {
  ngtcp2_path_storage ps;
  size_t max_udp_payload_size;
  ngtcp2_tstamp ts;
};

c_typedef struct ngtcp2_path_history_entry ngtcp2_path_history_entry;

c_proto void ngtcp2_dcid_apply_validated_path(ngtcp2_dcid * dcid, const ngtcp2_path_history_entry * ent);

c_proto void ngtcp2_cid_token2_from_dcid(ngtcp2_cid_token2 * dest, const ngtcp2_dcid * src);

c_pp "extern void __assert_fail(const char *, const char *, unsigned int, const char *) __attribute__((nothrow, noreturn));"
c_proto extern void __assert_fail(const char * __assertion, const char * __file, unsigned int __line, const char * __function);

c_pp "extern int memcmp(const void *, const void *, size_t) __attribute__((nothrow, pure, nonnull(1, 2)));"
c_proto extern int memcmp(const void * __s1, const void * __s2, size_t __n);

c_proto void * ngtcp2_cpymem(void * dest, const void * src, size_t n);

c_proto int ngtcp2_cmemeq(const uint8_t * a, const uint8_t * b, size_t n);

c_fn void ngtcp2_cid_zero(ngtcp2_cid * cid) {
  *cid = (ngtcp2_cid){ 0, { 0 } };
}

c_fn void ngtcp2_cid_init(ngtcp2_cid * cid, const uint8_t * data, size_t datalen) {
  ((void)(sizeof(((datalen <= 20) ? 1 : 0))), __c_stmt_expr({ if (datalen <= 20) { } else __assert_fail("datalen <= NGTCP2_MAX_CIDLEN", __FILE__, 37, __PRETTY_FUNCTION__); }));
  cid->datalen = datalen;
  if (datalen) {
    ngtcp2_cpymem(cid->data, data, datalen);
  }
}

c_fn int ngtcp2_cid_eq(const ngtcp2_cid * cid, const ngtcp2_cid * other) {
  return cid->datalen == other->datalen && 0 == memcmp(cid->data, other->data, cid->datalen);
}

c_fn int ngtcp2_cid_less(const ngtcp2_cid * lhs, const ngtcp2_cid * rhs) {
  int s = lhs->datalen < rhs->datalen;
  size_t n = s ? lhs->datalen : rhs->datalen;
  int c = memcmp(lhs->data, rhs->data, n);
  return c < 0 || (c == 0 && s);
}

c_fn int ngtcp2_cid_empty(const ngtcp2_cid * cid)
  requires struct_valid(cid, lean("ngtcp2_cid"));
  ensures true;
{
  return cid->datalen == 0;
}

c_fn void ngtcp2_scid_init(ngtcp2_scid * scid, uint64_t seq, const ngtcp2_cid * cid) {
  *scid = (ngtcp2_scid){ { (18446744073709551615UL) }, seq, *cid, (18446744073709551615UL), 0U };
}

c_fn void ngtcp2_scid_copy(ngtcp2_scid * dest, const ngtcp2_scid * src) {
  ngtcp2_scid_init(dest, src->seq, &src->cid);
  dest->retired_ts = src->retired_ts;
  dest->flags = src->flags;
}

c_fn void ngtcp2_dcid_init(ngtcp2_dcid * dcid, uint64_t seq, const ngtcp2_cid * cid, const ngtcp2_stateless_reset_token * token) {
  dcid->seq = seq;
  dcid->cid = *cid;
  if (token) {
    dcid->token = *token;
    dcid->flags = 2U;
  } else {
    dcid->flags = 0U;
  }
  ngtcp2_path_storage_zero(&dcid->ps);
  dcid->retired_ts = (18446744073709551615UL);
  dcid->bound_ts = (18446744073709551615UL);
  dcid->bytes_sent = 0;
  dcid->bytes_recv = 0;
  dcid->max_udp_payload_size = 1200;
  dcid->scid_seq = 0;
}

c_fn void ngtcp2_dcid_set_token(ngtcp2_dcid * dcid, const ngtcp2_stateless_reset_token * token) {
  ((void)(sizeof(((token) ? 1 : 0))), __c_stmt_expr({ if (token) { } else __assert_fail("token", __FILE__, 100, __PRETTY_FUNCTION__); }));
  dcid->flags |= 2U;
  dcid->token = *token;
}

c_fn void ngtcp2_dcid_set_path(ngtcp2_dcid * dcid, const ngtcp2_path * path) {
  ngtcp2_path_copy(&dcid->ps.path, path);
}

c_fn void ngtcp2_dcid_copy(ngtcp2_dcid * dest, const ngtcp2_dcid * src) {
  ngtcp2_dcid_init(dest, src->seq, &src->cid, (src->flags & 2U) ? &src->token : ((void *)0));
  ngtcp2_path_copy(&dest->ps.path, &src->ps.path);
  dest->retired_ts = src->retired_ts;
  dest->bound_ts = src->bound_ts;
  dest->flags = src->flags;
  dest->bytes_sent = src->bytes_sent;
  dest->bytes_recv = src->bytes_recv;
  dest->max_udp_payload_size = src->max_udp_payload_size;
  dest->scid_seq = src->scid_seq;
}

c_fn void ngtcp2_dcid_copy_cid_token(ngtcp2_dcid * dest, const ngtcp2_dcid * src) {
  dest->seq = src->seq;
  dest->cid = src->cid;
  if (src->flags & 2U) {
    dest->flags |= 2U;
    dest->token = src->token;
  } else
    if (dest->flags & 2U) {
      dest->flags &= (uint8_t)~2U;
    }
}

c_fn int ngtcp2_dcid_verify_stateless_reset_token(const ngtcp2_dcid * dcid, const ngtcp2_path * path, const ngtcp2_stateless_reset_token * token) {
  return ngtcp2_path_eq(&dcid->ps.path, path) && (dcid->flags & 2U) && ngtcp2_cmemeq(dcid->token.data, token->data, (sizeof((token->data)))) ? 0 : -201;
}

c_fn void ngtcp2_dcid_apply_validated_path(ngtcp2_dcid * dcid, const ngtcp2_path_history_entry * ent) {
  dcid->flags |= 1U;
  dcid->max_udp_payload_size = ent->max_udp_payload_size;
}

c_fn void ngtcp2_cid_token2_from_dcid(ngtcp2_cid_token2 * dest, const ngtcp2_dcid * src) {
  dest->seq = src->seq;
  dest->cid = src->cid;
  ngtcp2_path_storage_init2(&dest->ps, &src->ps.path);
  if ((dest->token_present = (src->flags & 2U) != 0)) {
    dest->token = src->token;
  }
}

c_tu_end sourceTU

end Ngtcp2.Cid
