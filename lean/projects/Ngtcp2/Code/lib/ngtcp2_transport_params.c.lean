import C99.DSL

set_option maxRecDepth 2000000
set_option maxHeartbeats 0

namespace Ngtcp2.TransportParams

open C99

c_tu_begin sourceTU "lib/ngtcp2_transport_params.c"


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

c_typedef long ptrdiff_t;

c_typedef unsigned short sa_family_t;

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

c_typedef ptrdiff_t ngtcp2_ssize;

c_typedef void * (*ngtcp2_malloc)(size_t, void *);

c_typedef void (*ngtcp2_free)(void *, void *);

c_typedef void * (*ngtcp2_calloc)(size_t, size_t, void *);

c_typedef void * (*ngtcp2_realloc)(void *, size_t, void *);

c_struct ngtcp2_mem {
  void * user_data;
  ngtcp2_malloc malloc;
  ngtcp2_free free;
  ngtcp2_calloc calloc;
  ngtcp2_realloc realloc;
};

c_typedef struct ngtcp2_mem ngtcp2_mem;

c_typedef uint64_t ngtcp2_duration;

c_struct ngtcp2_cid {
  size_t datalen;
  uint8_t data[20];
};

c_typedef struct ngtcp2_cid ngtcp2_cid;

c_proto void ngtcp2_cid_init(ngtcp2_cid * cid, const uint8_t * data, size_t datalen);

c_typedef struct sockaddr_in ngtcp2_sockaddr_in;

c_typedef struct sockaddr_in6 ngtcp2_sockaddr_in6;

c_struct ngtcp2_preferred_addr {
  ngtcp2_cid cid;
  ngtcp2_sockaddr_in ipv4;
  ngtcp2_sockaddr_in6 ipv6;
  uint8_t ipv4_present;
  uint8_t ipv6_present;
  uint8_t stateless_reset_token[16];
};

c_typedef struct ngtcp2_preferred_addr ngtcp2_preferred_addr;

c_struct ngtcp2_version_info {
  uint32_t chosen_version;
  const uint8_t * available_versions;
  size_t available_versionslen;
};

c_typedef struct ngtcp2_version_info ngtcp2_version_info;

c_struct ngtcp2_transport_params {
  ngtcp2_preferred_addr preferred_addr;
  ngtcp2_cid original_dcid;
  ngtcp2_cid initial_scid;
  ngtcp2_cid retry_scid;
  uint64_t initial_max_stream_data_bidi_local;
  uint64_t initial_max_stream_data_bidi_remote;
  uint64_t initial_max_stream_data_uni;
  uint64_t initial_max_data;
  uint64_t initial_max_streams_bidi;
  uint64_t initial_max_streams_uni;
  ngtcp2_duration max_idle_timeout;
  uint64_t max_udp_payload_size;
  uint64_t active_connection_id_limit;
  uint64_t ack_delay_exponent;
  ngtcp2_duration max_ack_delay;
  uint64_t max_datagram_frame_size;
  uint8_t stateless_reset_token_present;
  uint8_t disable_active_migration;
  uint8_t original_dcid_present;
  uint8_t initial_scid_present;
  uint8_t retry_scid_present;
  uint8_t preferred_addr_present;
  uint8_t stateless_reset_token[16];
  uint8_t grease_quic_bit;
  ngtcp2_version_info version_info;
  uint8_t version_info_present;
};

c_typedef struct ngtcp2_transport_params ngtcp2_transport_params;

c_proto ngtcp2_ssize ngtcp2_transport_params_encode_versioned(uint8_t * dest, size_t destlen, int transport_params_version, const ngtcp2_transport_params * params);

c_proto int ngtcp2_transport_params_decode_versioned(int transport_params_version, ngtcp2_transport_params * params, const uint8_t * data, size_t datalen);

c_proto int ngtcp2_transport_params_decode_new(ngtcp2_transport_params * * pparams, const uint8_t * data, size_t datalen, const ngtcp2_mem * mem);

c_proto void ngtcp2_transport_params_del(ngtcp2_transport_params * params, const ngtcp2_mem * mem);

c_proto void ngtcp2_transport_params_default_versioned(int transport_params_version, ngtcp2_transport_params * params);

c_proto const ngtcp2_mem * ngtcp2_mem_default(void);

c_typedef uint64_t ngtcp2_transport_param_id;

c_proto int ngtcp2_transport_params_copy_new(ngtcp2_transport_params * * pdest, const ngtcp2_transport_params * src, const ngtcp2_mem * mem);

c_proto const ngtcp2_transport_params * ngtcp2_transport_params_convert_to_latest(ngtcp2_transport_params * dest, int transport_params_version, const ngtcp2_transport_params * src);

c_proto void ngtcp2_transport_params_convert_to_old(int transport_params_version, ngtcp2_transport_params * dest, const ngtcp2_transport_params * src);

c_pp "extern void * memcpy(void *restrict, const void *restrict, size_t) __attribute__((nothrow, nonnull(1, 2)));"
c_proto extern void * memcpy(void * __dest, const void * __src, size_t __n);

c_pp "extern void * memset(void *, int, size_t) __attribute__((nothrow, nonnull(1)));"
c_proto extern void * memset(void * __s, int __c, size_t __n);

c_pp "extern int memcmp(const void *, const void *, size_t) __attribute__((nothrow, pure, nonnull(1, 2)));"
c_proto extern int memcmp(const void * __s1, const void * __s2, size_t __n);

c_pp "extern void __assert_fail(const char *, const char *, unsigned int, const char *) __attribute__((nothrow, noreturn));"
c_proto extern void __assert_fail(const char * __assertion, const char * __file, unsigned int __line, const char * __function);

c_proto const uint8_t * ngtcp2_get_uint32be(uint32_t * dest, const uint8_t * p);

c_proto const uint8_t * ngtcp2_get_uint16(uint16_t * dest, const uint8_t * p);

c_proto const uint8_t * ngtcp2_get_uvarint(uint64_t * dest, const uint8_t * p);

c_fn static inline const uint8_t * ngtcp2_get_varint(int64_t * dest, const uint8_t * p) {
  uint64_t n;
  p = ngtcp2_get_uvarint(&n, p);
  *dest = (int64_t)n;
  return p;
}

c_proto uint8_t * ngtcp2_put_uint32be(uint8_t * p, uint32_t n);

c_proto uint8_t * ngtcp2_put_uint16(uint8_t * p, uint16_t n);

c_proto uint8_t * ngtcp2_put_uvarint(uint8_t * p, uint64_t n);

c_proto size_t ngtcp2_get_uvarintlen(const uint8_t * p);

c_proto size_t ngtcp2_put_uvarintlen(uint64_t n);

c_proto void * ngtcp2_cpymem(void * dest, const void * src, size_t n);

c_proto const void * ngtcp2_get_bytes(void * dest, const void * src, size_t n);

c_proto void * ngtcp2_mem_malloc(const ngtcp2_mem * mem, size_t size);

c_proto void ngtcp2_mem_free(const ngtcp2_mem * mem, void * ptr);

c_pp "void ngtcp2_unreachable_fail(const char *, int, const char *) __attribute__((noreturn));"
c_proto void ngtcp2_unreachable_fail(const char * file, int line, const char * func);

c_fn void ngtcp2_transport_params_default_versioned(int transport_params_version, ngtcp2_transport_params * params) {
  size_t len;
  switch (transport_params_version) {
  case 1:
    len = (sizeof((*params)));
  break;
  default:
    ngtcp2_unreachable_fail("ngtcp2_transport_params.c", 45, __func__);
  }
  memset(params, 0, len);
  switch (transport_params_version) {
  case 1:
    params->max_udp_payload_size = 65527;
  params->active_connection_id_limit = 2;
  params->ack_delay_exponent = 3;
  params->max_ack_delay = (25 * ((ngtcp2_duration)(1000ULL * ((ngtcp2_duration)(1000ULL * ((ngtcp2_duration)1ULL))))));
  break;
  }
}

c_fn static size_t varint_paramlen(ngtcp2_transport_param_id id, uint64_t param) {
  size_t valuelen = ngtcp2_put_uvarintlen(param);
  return ngtcp2_put_uvarintlen(id) + ngtcp2_put_uvarintlen(valuelen) + valuelen;
}

c_fn static uint8_t * write_varint_param(uint8_t * p, ngtcp2_transport_param_id id, uint64_t value) {
  p = ngtcp2_put_uvarint(p, id);
  p = ngtcp2_put_uvarint(p, ngtcp2_put_uvarintlen(value));
  return ngtcp2_put_uvarint(p, value);
}

c_fn static size_t zero_paramlen(ngtcp2_transport_param_id id) {
  return ngtcp2_put_uvarintlen(id) + 1;
}

c_fn static uint8_t * write_zero_param(uint8_t * p, ngtcp2_transport_param_id id) {
  p = ngtcp2_put_uvarint(p, id);
  *p++ = 0;
  return p;
}

c_fn static size_t cid_paramlen(ngtcp2_transport_param_id id, const ngtcp2_cid * cid) {
  return ngtcp2_put_uvarintlen(id) + ngtcp2_put_uvarintlen(cid->datalen) + cid->datalen;
}

c_fn static uint8_t * write_cid_param(uint8_t * p, ngtcp2_transport_param_id id, const ngtcp2_cid * cid) {
  ((void)(sizeof(((cid->datalen == 0 || cid->datalen >= 1) ? 1 : 0))), __c_stmt_expr({ if (cid->datalen == 0 || cid->datalen >= 1) { } else __assert_fail("cid->datalen == 0 || cid->datalen >= NGTCP2_MIN_CIDLEN", __FILE__, 117, __PRETTY_FUNCTION__); }));
  ((void)(sizeof(((cid->datalen <= 20) ? 1 : 0))), __c_stmt_expr({ if (cid->datalen <= 20) { } else __assert_fail("cid->datalen <= NGTCP2_MAX_CIDLEN", __FILE__, 118, __PRETTY_FUNCTION__); }));
  p = ngtcp2_put_uvarint(p, id);
  p = ngtcp2_put_uvarint(p, cid->datalen);
  if (cid->datalen) {
    p = ngtcp2_cpymem(p, cid->data, cid->datalen);
  }
  return p;
}

c_global static const uint8_t empty_address[16];

c_fn ngtcp2_ssize ngtcp2_transport_params_encode_versioned(uint8_t * dest, size_t destlen, int transport_params_version, const ngtcp2_transport_params * params) {
  uint8_t * p;
  size_t len = 0;
  size_t preferred_addrlen = 0;
  size_t version_infolen = 0;
  const ngtcp2_sockaddr_in * sa_in;
  const ngtcp2_sockaddr_in6 * sa_in6;
  ngtcp2_transport_params paramsbuf;
  params = ngtcp2_transport_params_convert_to_latest(&paramsbuf, transport_params_version, params);
  if (params->original_dcid_present) {
    len += cid_paramlen(0U, &params->original_dcid);
  }
  if (params->stateless_reset_token_present) {
    len += ngtcp2_put_uvarintlen(2U) + ngtcp2_put_uvarintlen((sizeof((params->stateless_reset_token)))) + (sizeof((params->stateless_reset_token)));
  }
  if (params->preferred_addr_present) {
    ((void)(sizeof(((params->preferred_addr.cid.datalen >= 1) ? 1 : 0))), __c_stmt_expr({ if (params->preferred_addr.cid.datalen >= 1) { } else __assert_fail("params->preferred_addr.cid.datalen >= NGTCP2_MIN_CIDLEN", __FILE__, 158, __PRETTY_FUNCTION__); }));
    ((void)(sizeof(((params->preferred_addr.cid.datalen <= 20) ? 1 : 0))), __c_stmt_expr({ if (params->preferred_addr.cid.datalen <= 20) { } else __assert_fail("params->preferred_addr.cid.datalen <= NGTCP2_MAX_CIDLEN", __FILE__, 159, __PRETTY_FUNCTION__); }));
    preferred_addrlen = 4 + 2 + 16 + 2 + 1 + params->preferred_addr.cid.datalen + (sizeof((params->preferred_addr.stateless_reset_token)));
    len += ngtcp2_put_uvarintlen(13U) + ngtcp2_put_uvarintlen(preferred_addrlen) + preferred_addrlen;
  }
  if (params->retry_scid_present) {
    len += cid_paramlen(16U, &params->retry_scid);
  }
  if (params->initial_scid_present) {
    len += cid_paramlen(15U, &params->initial_scid);
  }
  if (params->initial_max_stream_data_bidi_local) {
    len += varint_paramlen(5U, params->initial_max_stream_data_bidi_local);
  }
  if (params->initial_max_stream_data_bidi_remote) {
    len += varint_paramlen(6U, params->initial_max_stream_data_bidi_remote);
  }
  if (params->initial_max_stream_data_uni) {
    len += varint_paramlen(7U, params->initial_max_stream_data_uni);
  }
  if (params->initial_max_data) {
    len += varint_paramlen(4U, params->initial_max_data);
  }
  if (params->initial_max_streams_bidi) {
    len += varint_paramlen(8U, params->initial_max_streams_bidi);
  }
  if (params->initial_max_streams_uni) {
    len += varint_paramlen(9U, params->initial_max_streams_uni);
  }
  if (params->max_udp_payload_size != 65527) {
    len += varint_paramlen(3U, params->max_udp_payload_size);
  }
  if (params->ack_delay_exponent != 3) {
    len += varint_paramlen(10U, params->ack_delay_exponent);
  }
  if (params->disable_active_migration) {
    len += zero_paramlen(12U);
  }
  if (params->max_ack_delay != (25 * ((ngtcp2_duration)(1000ULL * ((ngtcp2_duration)(1000ULL * ((ngtcp2_duration)1ULL))))))) {
    len += varint_paramlen(11U, params->max_ack_delay / ((ngtcp2_duration)(1000ULL * ((ngtcp2_duration)(1000ULL * ((ngtcp2_duration)1ULL))))));
  }
  if (params->max_idle_timeout) {
    len += varint_paramlen(1U, params->max_idle_timeout / ((ngtcp2_duration)(1000ULL * ((ngtcp2_duration)(1000ULL * ((ngtcp2_duration)1ULL))))));
  }
  if (params->active_connection_id_limit && params->active_connection_id_limit != 2) {
    len += varint_paramlen(14U, params->active_connection_id_limit);
  }
  if (params->max_datagram_frame_size) {
    len += varint_paramlen(32U, params->max_datagram_frame_size);
  }
  if (params->grease_quic_bit) {
    len += zero_paramlen(10930U);
  }
  if (params->version_info_present) {
    version_infolen = (sizeof(uint32_t)) + params->version_info.available_versionslen;
    len += ngtcp2_put_uvarintlen(17U) + ngtcp2_put_uvarintlen(version_infolen) + version_infolen;
  }
  if (dest == ((void *)0) && destlen == 0) {
    return (ngtcp2_ssize)len;
  }
  if (destlen < len) {
    return -202;
  }
  p = dest;
  if (params->original_dcid_present) {
    p = write_cid_param(p, 0U, &params->original_dcid);
  }
  if (params->stateless_reset_token_present) {
    p = ngtcp2_put_uvarint(p, 2U);
    p = ngtcp2_put_uvarint(p, (sizeof((params->stateless_reset_token))));
    p = ngtcp2_cpymem(p, params->stateless_reset_token, (sizeof((params->stateless_reset_token))));
  }
  if (params->preferred_addr_present) {
    p = ngtcp2_put_uvarint(p, 13U);
    p = ngtcp2_put_uvarint(p, preferred_addrlen);
    if (params->preferred_addr.ipv4_present) {
      sa_in = &params->preferred_addr.ipv4;
      p = ngtcp2_cpymem(p, &sa_in->sin_addr, (sizeof((sa_in->sin_addr))));
      p = ngtcp2_put_uint16(p, sa_in->sin_port);
    } else {
      p = ngtcp2_cpymem(p, empty_address, (sizeof((sa_in->sin_addr))));
      p = ngtcp2_put_uint16(p, 0);
    }
    if (params->preferred_addr.ipv6_present) {
      sa_in6 = &params->preferred_addr.ipv6;
      p = ngtcp2_cpymem(p, &sa_in6->sin6_addr, (sizeof((sa_in6->sin6_addr))));
      p = ngtcp2_put_uint16(p, sa_in6->sin6_port);
    } else {
      p = ngtcp2_cpymem(p, empty_address, (sizeof((sa_in6->sin6_addr))));
      p = ngtcp2_put_uint16(p, 0);
    }
    *p++ = (uint8_t)params->preferred_addr.cid.datalen;
    if (params->preferred_addr.cid.datalen) {
      p = ngtcp2_cpymem(p, params->preferred_addr.cid.data, params->preferred_addr.cid.datalen);
    }
    p = ngtcp2_cpymem(p, params->preferred_addr.stateless_reset_token, (sizeof((params->preferred_addr.stateless_reset_token))));
  }
  if (params->retry_scid_present) {
    p = write_cid_param(p, 16U, &params->retry_scid);
  }
  if (params->initial_scid_present) {
    p = write_cid_param(p, 15U, &params->initial_scid);
  }
  if (params->initial_max_stream_data_bidi_local) {
    p = write_varint_param(p, 5U, params->initial_max_stream_data_bidi_local);
  }
  if (params->initial_max_stream_data_bidi_remote) {
    p = write_varint_param(p, 6U, params->initial_max_stream_data_bidi_remote);
  }
  if (params->initial_max_stream_data_uni) {
    p = write_varint_param(p, 7U, params->initial_max_stream_data_uni);
  }
  if (params->initial_max_data) {
    p = write_varint_param(p, 4U, params->initial_max_data);
  }
  if (params->initial_max_streams_bidi) {
    p = write_varint_param(p, 8U, params->initial_max_streams_bidi);
  }
  if (params->initial_max_streams_uni) {
    p = write_varint_param(p, 9U, params->initial_max_streams_uni);
  }
  if (params->max_udp_payload_size != 65527) {
    p = write_varint_param(p, 3U, params->max_udp_payload_size);
  }
  if (params->ack_delay_exponent != 3) {
    p = write_varint_param(p, 10U, params->ack_delay_exponent);
  }
  if (params->disable_active_migration) {
    p = write_zero_param(p, 12U);
  }
  if (params->max_ack_delay != (25 * ((ngtcp2_duration)(1000ULL * ((ngtcp2_duration)(1000ULL * ((ngtcp2_duration)1ULL))))))) {
    p = write_varint_param(p, 11U, params->max_ack_delay / ((ngtcp2_duration)(1000ULL * ((ngtcp2_duration)(1000ULL * ((ngtcp2_duration)1ULL))))));
  }
  if (params->max_idle_timeout) {
    p = write_varint_param(p, 1U, params->max_idle_timeout / ((ngtcp2_duration)(1000ULL * ((ngtcp2_duration)(1000ULL * ((ngtcp2_duration)1ULL))))));
  }
  if (params->active_connection_id_limit && params->active_connection_id_limit != 2) {
    p = write_varint_param(p, 14U, params->active_connection_id_limit);
  }
  if (params->max_datagram_frame_size) {
    p = write_varint_param(p, 32U, params->max_datagram_frame_size);
  }
  if (params->grease_quic_bit) {
    p = write_zero_param(p, 10930U);
  }
  if (params->version_info_present) {
    p = ngtcp2_put_uvarint(p, 17U);
    p = ngtcp2_put_uvarint(p, version_infolen);
    p = ngtcp2_put_uint32be(p, params->version_info.chosen_version);
    if (params->version_info.available_versionslen) {
      p = ngtcp2_cpymem(p, params->version_info.available_versions, params->version_info.available_versionslen);
    }
  }
  ((void)(sizeof((((size_t)(p - dest) == len) ? 1 : 0))), __c_stmt_expr({ if ((size_t)(p - dest) == len) { } else __assert_fail("(size_t)(p - dest) == len", __FILE__, 391, __PRETTY_FUNCTION__); }));
  return (ngtcp2_ssize)len;
}

c_fn static int decode_varint(uint64_t * pdest, const uint8_t * * pp, const uint8_t * end) {
  const uint8_t * p = *pp;
  size_t len;
  if (p == end) {
    return -1;
  }
  len = ngtcp2_get_uvarintlen(p);
  if ((size_t)(end - p) < len) {
    return -1;
  }
  *pp = ngtcp2_get_uvarint(pdest, p);
  return 0;
}

c_fn static int decode_varint_param(uint64_t * pdest, const uint8_t * * pp, const uint8_t * end) {
  const uint8_t * p = *pp;
  uint64_t valuelen;
  if (decode_varint(&valuelen, &p, end) != 0) {
    return -1;
  }
  if (p == end) {
    return -1;
  }
  if ((uint64_t)(end - p) < valuelen) {
    return -1;
  }
  if (ngtcp2_get_uvarintlen(p) != valuelen) {
    return -1;
  }
  *pp = ngtcp2_get_uvarint(pdest, p);
  return 0;
}

c_fn static int decode_zero_param(const uint8_t * * pp, const uint8_t * end) {
  if (*pp == end || **pp != 0) {
    return -1;
  }
  ++*pp;
  return 0;
}

c_fn static int decode_cid_param(ngtcp2_cid * pdest, const uint8_t * * pp, const uint8_t * end) {
  const uint8_t * p = *pp;
  uint64_t valuelen;
  if (decode_varint(&valuelen, &p, end) != 0) {
    return -216;
  }
  if ((valuelen != 0 && valuelen < 1) || valuelen > 20 || (size_t)(end - p) < valuelen) {
    return -216;
  }
  ngtcp2_cid_init(pdest, p, (size_t)valuelen);
  p += valuelen;
  *pp = p;
  return 0;
}

c_fn int ngtcp2_transport_params_decode_versioned(int transport_params_version, ngtcp2_transport_params * dest, const uint8_t * data, size_t datalen) {
  const uint8_t * p;
  const uint8_t * end;
  const uint8_t * lend;
  size_t len;
  uint64_t param_type;
  uint64_t valuelen;
  int rv;
  ngtcp2_sockaddr_in * sa_in;
  ngtcp2_sockaddr_in6 * sa_in6;
  uint32_t version;
  ngtcp2_transport_params * params;
  ngtcp2_transport_params paramsbuf;
  if (transport_params_version == 1) {
    params = dest;
  } else {
    params = &paramsbuf;
  }
  *params = (ngtcp2_transport_params){
  { 0 }, { 0 }, { 0 }, { 0 }, 0, 0, 0, 0,
  0, 0, 0, 65527, 2, 3, (25 * ((ngtcp2_duration)(1000ULL * ((ngtcp2_duration)(1000ULL * ((ngtcp2_duration)1ULL)))))), 0,
  0, 0, 0, 0, 0, 0, { 0 }, 0,
  { 0 }, 0
};
  if (datalen == 0) {
    goto fin;
  }
  p = end = data;
  end += datalen;
  for (; (size_t)(end - p) >= 2; ) {
    if (decode_varint(&param_type, &p, end) != 0) {
      return -216;
    }
    switch (param_type) {
    case 5U:
      if (decode_varint_param(&params->initial_max_stream_data_bidi_local, &p, end) != 0) {
        return -216;
      }
    break;
    case 6U:
      if (decode_varint_param(&params->initial_max_stream_data_bidi_remote, &p, end) != 0) {
        return -216;
      }
    break;
    case 7U:
      if (decode_varint_param(&params->initial_max_stream_data_uni, &p, end) != 0) {
        return -216;
      }
    break;
    case 4U:
      if (decode_varint_param(&params->initial_max_data, &p, end) != 0) {
        return -216;
      }
    break;
    case 8U:
      if (decode_varint_param(&params->initial_max_streams_bidi, &p, end) != 0) {
        return -216;
      }
    if (params->initial_max_streams_bidi > (1LL << 60)) {
      return -216;
    }
    break;
    case 9U:
      if (decode_varint_param(&params->initial_max_streams_uni, &p, end) != 0) {
        return -216;
      }
    if (params->initial_max_streams_uni > (1LL << 60)) {
      return -216;
    }
    break;
    case 1U:
      if (decode_varint_param(&params->max_idle_timeout, &p, end) != 0) {
        return -216;
      }
    if (params->max_idle_timeout > (18446744073709551615UL) / ((ngtcp2_duration)(1000ULL * ((ngtcp2_duration)(1000ULL * ((ngtcp2_duration)1ULL)))))) {
      params->max_idle_timeout = (18446744073709551615UL) / ((ngtcp2_duration)(1000ULL * ((ngtcp2_duration)(1000ULL * ((ngtcp2_duration)1ULL))))) * ((ngtcp2_duration)(1000ULL * ((ngtcp2_duration)(1000ULL * ((ngtcp2_duration)1ULL)))));
    } else {
      params->max_idle_timeout *= ((ngtcp2_duration)(1000ULL * ((ngtcp2_duration)(1000ULL * ((ngtcp2_duration)1ULL)))));
    }
    break;
    case 3U:
      if (decode_varint_param(&params->max_udp_payload_size, &p, end) != 0) {
        return -216;
      }
    break;
    case 2U:
      if (decode_varint(&valuelen, &p, end) != 0) {
        return -216;
      }
    if ((size_t)valuelen != (sizeof((params->stateless_reset_token)))) {
      return -216;
    }
    if ((size_t)(end - p) < (sizeof((params->stateless_reset_token)))) {
      return -216;
    }
    p = ngtcp2_get_bytes(params->stateless_reset_token, p, (sizeof((params->stateless_reset_token))));
    params->stateless_reset_token_present = 1;
    break;
    case 10U:
      if (decode_varint_param(&params->ack_delay_exponent, &p, end) != 0) {
        return -216;
      }
    if (params->ack_delay_exponent > 20) {
      return -216;
    }
    break;
    case 13U:
      if (decode_varint(&valuelen, &p, end) != 0) {
        return -216;
      }
    if ((size_t)(end - p) < valuelen) {
      return -216;
    }
    len = 4 + 2 + 16 + 2 + 1 + (sizeof((params->preferred_addr.stateless_reset_token)));
    if (valuelen < len) {
      return -216;
    }
    sa_in = &params->preferred_addr.ipv4;
    p = ngtcp2_get_bytes(&sa_in->sin_addr, p, (sizeof((sa_in->sin_addr))));
    p = ngtcp2_get_uint16(&sa_in->sin_port, p);
    if (sa_in->sin_port || memcmp(empty_address, &sa_in->sin_addr, (sizeof((sa_in->sin_addr)))) != 0) {
      sa_in->sin_family = 2;
      params->preferred_addr.ipv4_present = 1;
    }
    sa_in6 = &params->preferred_addr.ipv6;
    p = ngtcp2_get_bytes(&sa_in6->sin6_addr, p, (sizeof((sa_in6->sin6_addr))));
    p = ngtcp2_get_uint16(&sa_in6->sin6_port, p);
    if (sa_in6->sin6_port || memcmp(empty_address, &sa_in6->sin6_addr, (sizeof((sa_in6->sin6_addr)))) != 0) {
      sa_in6->sin6_family = 10;
      params->preferred_addr.ipv6_present = 1;
    }
    params->preferred_addr.cid.datalen = *p++;
    len += params->preferred_addr.cid.datalen;
    if (valuelen != len || params->preferred_addr.cid.datalen > 20 || params->preferred_addr.cid.datalen < 1) {
      return -216;
    }
    if (params->preferred_addr.cid.datalen) {
      p = ngtcp2_get_bytes(params->preferred_addr.cid.data, p, params->preferred_addr.cid.datalen);
    }
    p = ngtcp2_get_bytes(params->preferred_addr.stateless_reset_token, p, (sizeof((params->preferred_addr.stateless_reset_token))));
    params->preferred_addr_present = 1;
    break;
    case 12U:
      if (decode_zero_param(&p, end) != 0) {
        return -216;
      }
    params->disable_active_migration = 1;
    break;
    case 0U:
      rv = decode_cid_param(&params->original_dcid, &p, end);
    if (rv != 0) {
      return rv;
    }
    params->original_dcid_present = 1;
    break;
    case 16U:
      rv = decode_cid_param(&params->retry_scid, &p, end);
    if (rv != 0) {
      return rv;
    }
    params->retry_scid_present = 1;
    break;
    case 15U:
      rv = decode_cid_param(&params->initial_scid, &p, end);
    if (rv != 0) {
      return rv;
    }
    params->initial_scid_present = 1;
    break;
    case 11U:
      if (decode_varint_param(&params->max_ack_delay, &p, end) != 0) {
        return -216;
      }
    if (params->max_ack_delay >= 16384) {
      return -216;
    }
    params->max_ack_delay *= ((ngtcp2_duration)(1000ULL * ((ngtcp2_duration)(1000ULL * ((ngtcp2_duration)1ULL)))));
    break;
    case 14U:
      if (decode_varint_param(&params->active_connection_id_limit, &p, end) != 0) {
        return -216;
      }
    break;
    case 32U:
      if (decode_varint_param(&params->max_datagram_frame_size, &p, end) != 0) {
        return -216;
      }
    break;
    case 10930U:
      if (decode_zero_param(&p, end) != 0) {
        return -216;
      }
    params->grease_quic_bit = 1;
    break;
    case 17U:
      if (decode_varint(&valuelen, &p, end) != 0) {
        return -216;
      }
    if ((size_t)(end - p) < valuelen) {
      return -216;
    }
    if (valuelen < (sizeof(uint32_t)) || (valuelen & 3U)) {
      return -216;
    }
    p = ngtcp2_get_uint32be(&params->version_info.chosen_version, p);
    if (params->version_info.chosen_version == 0) {
      return -216;
    }
    if (valuelen > (sizeof(uint32_t))) {
      params->version_info.available_versions = (uint8_t *)p;
      params->version_info.available_versionslen = (size_t)valuelen - (sizeof(uint32_t));
      for (lend = p + (valuelen - (sizeof(uint32_t))); p != lend; ) {
        p = ngtcp2_get_uint32be(&version, p);
        if (version == 0) {
          return -216;
        }
      }
    }
    params->version_info_present = 1;
    break;
    default:
      if (decode_varint(&valuelen, &p, end) != 0) {
        return -216;
      }
    if ((size_t)(end - p) < valuelen) {
      return -216;
    }
    p += valuelen;
    break;
    }
  }
  if (end - p != 0) {
    return -216;
  }
  fin:
  if (transport_params_version != 1) {
    ngtcp2_transport_params_convert_to_old(transport_params_version, dest, params);
  }
  return 0;
}

c_fn static int transport_params_copy_new(ngtcp2_transport_params * * pdest, const ngtcp2_transport_params * src, const ngtcp2_mem * mem) {
  size_t len = (sizeof((**pdest)));
  ngtcp2_transport_params * dest;
  uint8_t * p;
  if (src->version_info_present) {
    len += src->version_info.available_versionslen;
  }
  dest = ngtcp2_mem_malloc(mem, len);
  if (dest == ((void *)0)) {
    return -501;
  }
  *dest = *src;
  if (src->version_info_present && src->version_info.available_versionslen) {
    p = (uint8_t *)dest + (sizeof((*dest)));
    memcpy(p, src->version_info.available_versions, src->version_info.available_versionslen);
    dest->version_info.available_versions = p;
  }
  *pdest = dest;
  return 0;
}

c_fn int ngtcp2_transport_params_decode_new(ngtcp2_transport_params * * pparams, const uint8_t * data, size_t datalen, const ngtcp2_mem * mem) {
  int rv;
  ngtcp2_transport_params params;
  rv = ngtcp2_transport_params_decode_versioned(1, (&params), (data), (datalen));
  if (rv < 0) {
    return rv;
  }
  if (mem == ((void *)0)) {
    mem = ngtcp2_mem_default();
  }
  return transport_params_copy_new(pparams, &params, mem);
}

c_fn void ngtcp2_transport_params_del(ngtcp2_transport_params * params, const ngtcp2_mem * mem) {
  if (params == ((void *)0)) {
    return;
  }
  if (mem == ((void *)0)) {
    mem = ngtcp2_mem_default();
  }
  ngtcp2_mem_free(mem, params);
}

c_fn int ngtcp2_transport_params_copy_new(ngtcp2_transport_params * * pdest, const ngtcp2_transport_params * src, const ngtcp2_mem * mem) {
  if (src == ((void *)0)) {
    *pdest = ((void *)0);
    return 0;
  }
  return transport_params_copy_new(pdest, src, mem);
}

c_fn static void transport_params_copy(ngtcp2_transport_params * dest, const ngtcp2_transport_params * src, int transport_params_version) {
  ((void)(sizeof(((transport_params_version != 1) ? 1 : 0))), __c_stmt_expr({ if (transport_params_version != 1) { } else __assert_fail("transport_params_version != NGTCP2_TRANSPORT_PARAMS_VERSION", __FILE__, 867, __PRETTY_FUNCTION__); }));
  switch (transport_params_version) {
  case 1:
    memcpy(dest, src, __builtin_offsetof(ngtcp2_transport_params, version_info_present) + (sizeof((src->version_info_present))));
  break;
  }
}

c_fn const ngtcp2_transport_params * ngtcp2_transport_params_convert_to_latest(ngtcp2_transport_params * dest, int transport_params_version, const ngtcp2_transport_params * src) {
  if (transport_params_version == 1) {
    return src;
  }
  ngtcp2_transport_params_default_versioned(1, (dest));
  transport_params_copy(dest, src, transport_params_version);
  return dest;
}

c_fn void ngtcp2_transport_params_convert_to_old(int transport_params_version, ngtcp2_transport_params * dest, const ngtcp2_transport_params * src) {
  ((void)(sizeof(((transport_params_version != 1) ? 1 : 0))), __c_stmt_expr({ if (transport_params_version != 1) { } else __assert_fail("transport_params_version != NGTCP2_TRANSPORT_PARAMS_VERSION", __FILE__, 897, __PRETTY_FUNCTION__); }));
  transport_params_copy(dest, src, transport_params_version);
}

c_tu_end sourceTU

end Ngtcp2.TransportParams
