import C99.DSL
import Ngtcp2.Contract

set_option maxRecDepth 2000000
set_option maxHeartbeats 0

namespace Ngtcp2.Pmtud

open C99 Machine

c_spec_lib C99.Spec
c_spec_pred struct_valid [tags, m] := Ngtcp2.Spec.StructValid
c_spec_pred struct_valid_out [tags, m'] := Ngtcp2.Spec.StructValid
c_spec_pred struct_writable [tags, owned, m] := Ngtcp2.Spec.StructWritable
c_spec_pred struct_mut_valid [tags, owned, m] := Ngtcp2.Spec.StructMutValid

c_tu_begin sourceTU "lib/ngtcp2_pmtud.c"


c_typedef unsigned long size_t;

c_typedef unsigned short __uint16_t;

c_typedef long __int64_t;

c_typedef unsigned long __uint64_t;

c_typedef __int64_t int64_t;

c_typedef __uint16_t uint16_t;

c_typedef __uint64_t uint64_t;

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

c_typedef uint64_t ngtcp2_tstamp;

c_typedef uint64_t ngtcp2_duration;

c_struct ngtcp2_pmtud {
  const ngtcp2_mem * mem;
  size_t mtu_idx;
  size_t num_pkts_sent;
  ngtcp2_tstamp expiry;
  int64_t tx_pkt_num;
  size_t max_udp_payload_size;
  size_t hard_max_udp_payload_size;
  size_t min_fail_udp_payload_size;
  const uint16_t * probes;
  size_t probeslen;
};

c_typedef struct ngtcp2_pmtud ngtcp2_pmtud;

c_proto int ngtcp2_pmtud_new(ngtcp2_pmtud * * ppmtud, size_t max_udp_payload_size, size_t hard_max_udp_payload_size, int64_t tx_pkt_num, const uint16_t * pmtud_probes, size_t pmtud_probeslen, const ngtcp2_mem * mem);

c_proto void ngtcp2_pmtud_del(ngtcp2_pmtud * pmtud);

c_proto size_t ngtcp2_pmtud_probelen(ngtcp2_pmtud * pmtud);

c_proto void ngtcp2_pmtud_probe_sent(ngtcp2_pmtud * pmtud, ngtcp2_duration pto, ngtcp2_tstamp ts);

c_proto int ngtcp2_pmtud_require_probe(ngtcp2_pmtud * pmtud);

c_proto void ngtcp2_pmtud_probe_success(ngtcp2_pmtud * pmtud, size_t payloadlen);

c_proto void ngtcp2_pmtud_handle_expiry(ngtcp2_pmtud * pmtud, ngtcp2_tstamp ts);

c_proto int ngtcp2_pmtud_finished(ngtcp2_pmtud * pmtud);

c_pp "extern void __assert_fail(const char *, const char *, unsigned int, const char *) __attribute__((nothrow, noreturn));"
c_proto extern void __assert_fail(const char * __assertion, const char * __file, unsigned int __line, const char * __function);

c_proto void * ngtcp2_mem_malloc(const ngtcp2_mem * mem, size_t size);

c_proto void ngtcp2_mem_free(const ngtcp2_mem * mem, void * ptr);

c_fn static inline long long ngtcp2_max_long_long_int(long long a, long long b) {
  return a < b ? b : a;
}

c_fn static inline long ngtcp2_max_long_int(long a, long b) {
  return a < b ? b : a;
}

c_fn static inline int ngtcp2_max_int(int a, int b) {
  return a < b ? b : a;
}

c_fn static inline short ngtcp2_max_short_int(short a, short b) {
  return a < b ? b : a;
}

c_fn static inline signed char ngtcp2_max_signed_char(signed char a, signed char b) {
  return a < b ? b : a;
}

c_fn static inline char ngtcp2_max_char(char a, char b) {
  return a < b ? b : a;
}

c_fn static inline unsigned long long ngtcp2_max_unsigned_long_long_int(unsigned long long a, unsigned long long b) {
  return a < b ? b : a;
}

c_fn static inline unsigned long ngtcp2_max_unsigned_long_int(unsigned long a, unsigned long b) {
  return a < b ? b : a;
}

c_fn static inline unsigned int ngtcp2_max_unsigned_int(unsigned int a, unsigned int b) {
  return a < b ? b : a;
}

c_fn static inline unsigned short ngtcp2_max_unsigned_short_int(unsigned short a, unsigned short b) {
  return a < b ? b : a;
}

c_fn static inline unsigned char ngtcp2_max_unsigned_char(unsigned char a, unsigned char b) {
  return a < b ? b : a;
}

c_fn static inline long long ngtcp2_min_long_long_int(long long a, long long b) {
  return a < b ? a : b;
}

c_fn static inline long ngtcp2_min_long_int(long a, long b) {
  return a < b ? a : b;
}

c_fn static inline int ngtcp2_min_int(int a, int b) {
  return a < b ? a : b;
}

c_fn static inline short ngtcp2_min_short_int(short a, short b) {
  return a < b ? a : b;
}

c_fn static inline signed char ngtcp2_min_signed_char(signed char a, signed char b) {
  return a < b ? a : b;
}

c_fn static inline char ngtcp2_min_char(char a, char b) {
  return a < b ? a : b;
}

c_fn static inline unsigned long long ngtcp2_min_unsigned_long_long_int(unsigned long long a, unsigned long long b) {
  return a < b ? a : b;
}

c_fn static inline unsigned long ngtcp2_min_unsigned_long_int(unsigned long a, unsigned long b) {
  return a < b ? a : b;
}

c_fn static inline unsigned int ngtcp2_min_unsigned_int(unsigned int a, unsigned int b) {
  return a < b ? a : b;
}

c_fn static inline unsigned short ngtcp2_min_unsigned_short_int(unsigned short a, unsigned short b) {
  return a < b ? a : b;
}

c_fn static inline unsigned char ngtcp2_min_unsigned_char(unsigned char a, unsigned char b) {
  return a < b ? a : b;
}

c_global static uint16_t pmtud_default_probes[4] = { 1454 - 48, 1390 - 48, 1280 - 48, 1492 - 48 };

c_fn int ngtcp2_pmtud_new(ngtcp2_pmtud * * ppmtud, size_t max_udp_payload_size, size_t hard_max_udp_payload_size, int64_t tx_pkt_num, const uint16_t * probes, size_t probeslen, const ngtcp2_mem * mem) {
  ngtcp2_pmtud * pmtud = ngtcp2_mem_malloc(mem, (sizeof(ngtcp2_pmtud)));
  if (pmtud == ((void *)0)) {
    return -501;
  }
  pmtud->mem = mem;
  pmtud->mtu_idx = 0;
  pmtud->num_pkts_sent = 0;
  pmtud->expiry = (18446744073709551615UL);
  pmtud->tx_pkt_num = tx_pkt_num;
  pmtud->max_udp_payload_size = max_udp_payload_size;
  pmtud->hard_max_udp_payload_size = hard_max_udp_payload_size;
  pmtud->min_fail_udp_payload_size = (18446744073709551615UL);
  if (probeslen) {
    pmtud->probes = probes;
    pmtud->probeslen = probeslen;
  } else {
    pmtud->probes = pmtud_default_probes;
    pmtud->probeslen = ((sizeof((pmtud_default_probes))) / (sizeof((pmtud_default_probes[0]))));
  }
  for (; pmtud->mtu_idx < pmtud->probeslen; ++pmtud->mtu_idx) {
    if (pmtud->probes[pmtud->mtu_idx] > pmtud->hard_max_udp_payload_size) {
      continue;
    }
    if (pmtud->probes[pmtud->mtu_idx] > pmtud->max_udp_payload_size) {
      break;
    }
  }
  *ppmtud = pmtud;
  return 0;
}

c_fn void ngtcp2_pmtud_del(ngtcp2_pmtud * pmtud) {
  if (!pmtud) {
    return;
  }
  ngtcp2_mem_free(pmtud->mem, pmtud);
}

c_fn size_t ngtcp2_pmtud_probelen(ngtcp2_pmtud * pmtud) {
  ((void)(sizeof(((pmtud->mtu_idx < pmtud->probeslen) ? 1 : 0))), __c_stmt_expr({ if (pmtud->mtu_idx < pmtud->probeslen) { } else __assert_fail("pmtud->mtu_idx < pmtud->probeslen", __FILE__, 94, __PRETTY_FUNCTION__); }));
  return pmtud->probes[pmtud->mtu_idx];
}

c_fn void ngtcp2_pmtud_probe_sent(ngtcp2_pmtud * pmtud, ngtcp2_duration pto, ngtcp2_tstamp ts) {
  ngtcp2_tstamp timeout;
  if (++pmtud->num_pkts_sent < 3) {
    timeout = pto;
  } else {
    timeout = 3 * pto;
  }
  pmtud->expiry = ts + timeout;
}

c_fn int ngtcp2_pmtud_require_probe(ngtcp2_pmtud * pmtud)
  requires struct_valid(pmtud, lean("ngtcp2_pmtud"));
  ensures true;
{
  return pmtud->expiry == (18446744073709551615UL);
}

c_fn static void pmtud_next_probe(ngtcp2_pmtud * pmtud) {
  ((void)(sizeof(((pmtud->mtu_idx < pmtud->probeslen) ? 1 : 0))), __c_stmt_expr({ if (pmtud->mtu_idx < pmtud->probeslen) { } else __assert_fail("pmtud->mtu_idx < pmtud->probeslen", __FILE__, 117, __PRETTY_FUNCTION__); }));
  ++pmtud->mtu_idx;
  pmtud->num_pkts_sent = 0;
  pmtud->expiry = (18446744073709551615UL);
  for (; pmtud->mtu_idx < pmtud->probeslen; ++pmtud->mtu_idx) {
    if (pmtud->probes[pmtud->mtu_idx] <= pmtud->max_udp_payload_size || pmtud->probes[pmtud->mtu_idx] > pmtud->hard_max_udp_payload_size) {
      continue;
    }
    if (pmtud->probes[pmtud->mtu_idx] < pmtud->min_fail_udp_payload_size) {
      break;
    }
  }
}

c_fn void ngtcp2_pmtud_probe_success(ngtcp2_pmtud * pmtud, size_t payloadlen) {
  pmtud->max_udp_payload_size = ngtcp2_max_unsigned_long_int((pmtud->max_udp_payload_size), (payloadlen));
  ((void)(sizeof(((pmtud->mtu_idx < pmtud->probeslen) ? 1 : 0))), __c_stmt_expr({ if (pmtud->mtu_idx < pmtud->probeslen) { } else __assert_fail("pmtud->mtu_idx < pmtud->probeslen", __FILE__, 139, __PRETTY_FUNCTION__); }));
  if (pmtud->probes[pmtud->mtu_idx] > pmtud->max_udp_payload_size) {
    return;
  }
  pmtud_next_probe(pmtud);
}

c_fn void ngtcp2_pmtud_handle_expiry(ngtcp2_pmtud * pmtud, ngtcp2_tstamp ts) {
  if (ts < pmtud->expiry) {
    return;
  }
  pmtud->expiry = (18446744073709551615UL);
  if (pmtud->num_pkts_sent < 3) {
    return;
  }
  pmtud->min_fail_udp_payload_size = ngtcp2_min_unsigned_long_int((pmtud->min_fail_udp_payload_size), (pmtud->probes[pmtud->mtu_idx]));
  pmtud_next_probe(pmtud);
}

c_fn int ngtcp2_pmtud_finished(ngtcp2_pmtud * pmtud)
  requires struct_valid(pmtud, lean("ngtcp2_pmtud"));
  ensures true;
{
  return pmtud->mtu_idx >= pmtud->probeslen;
}

c_tu_end sourceTU

end Ngtcp2.Pmtud
