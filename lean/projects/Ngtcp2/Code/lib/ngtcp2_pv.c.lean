import C99.DSL
import Ngtcp2.Contract

set_option maxRecDepth 2000000
set_option maxHeartbeats 0

namespace Ngtcp2.Pv

open C99 Machine

c_spec_lib C99.Spec
c_spec_pred struct_valid [tags, m] := Ngtcp2.Spec.StructValid
c_spec_pred struct_valid_out [tags, m'] := Ngtcp2.Spec.StructValid
c_spec_pred struct_writable [tags, owned, m] := Ngtcp2.Spec.StructWritable
c_spec_pred struct_mut_valid [tags, owned, m] := Ngtcp2.Spec.StructMutValid

c_tu_begin sourceTU "lib/ngtcp2_pv.c"


c_typedef unsigned long size_t;

c_typedef unsigned char __uint8_t;

c_typedef unsigned short __uint16_t;

c_typedef unsigned int __uint32_t;

c_typedef long __int64_t;

c_typedef unsigned long __uint64_t;

c_typedef unsigned int __socklen_t;

c_typedef __int64_t int64_t;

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

c_struct ngtcp2_cid {
  size_t datalen;
  uint8_t data[20];
};

c_typedef struct ngtcp2_cid ngtcp2_cid;

c_struct ngtcp2_stateless_reset_token {
  uint8_t data[16];
};

c_typedef struct ngtcp2_stateless_reset_token ngtcp2_stateless_reset_token;

c_typedef struct sockaddr ngtcp2_sockaddr;

c_typedef struct sockaddr_in ngtcp2_sockaddr_in;

c_typedef struct in_addr ngtcp2_in_addr;

c_typedef struct sockaddr_in6 ngtcp2_sockaddr_in6;

c_typedef struct in6_addr ngtcp2_in6_addr;

c_typedef socklen_t ngtcp2_socklen;

c_union ngtcp2_sockaddr_union {
  ngtcp2_sockaddr sa;
  ngtcp2_sockaddr_in in;
  ngtcp2_sockaddr_in6 in6;
};

c_typedef union ngtcp2_sockaddr_union ngtcp2_sockaddr_union;

c_typedef void (*ngtcp2_printf)(void *, const char *, ...);

c_typedef void (*ngtcp2_log_write)(void *, char *, size_t);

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

c_struct ngtcp2_path_challenge_data {
  uint8_t data[8];
};

c_typedef struct ngtcp2_path_challenge_data ngtcp2_path_challenge_data;

c_proto void * ngtcp2_mem_malloc(const ngtcp2_mem * mem, size_t size);

c_proto void ngtcp2_mem_free(const ngtcp2_mem * mem, void * ptr);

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

c_proto void ngtcp2_dcid_copy(ngtcp2_dcid * dest, const ngtcp2_dcid * src);

c_struct ngtcp2_ringbuf {
  uint8_t * buf;
  const ngtcp2_mem * mem;
  size_t mask;
  size_t size;
  size_t first;
  size_t len;
};

c_typedef struct ngtcp2_ringbuf ngtcp2_ringbuf;

c_proto void ngtcp2_ringbuf_buf_init(ngtcp2_ringbuf * rb, size_t nmemb, size_t size, uint8_t * buf, const ngtcp2_mem * mem);

c_proto void * ngtcp2_ringbuf_push_back(ngtcp2_ringbuf * rb);

c_proto void * ngtcp2_ringbuf_get(const ngtcp2_ringbuf * rb, size_t offset);

c_fn static inline size_t ngtcp2_ringbuf_len(const ngtcp2_ringbuf * rb) {
  return rb->len;
}

c_fwd struct ngtcp2_log;

c_typedef struct ngtcp2_log ngtcp2_log;

c_struct ngtcp2_pv_entry {
  ngtcp2_tstamp expiry;
  uint8_t flags;
  ngtcp2_path_challenge_data data;
};

c_typedef struct ngtcp2_pv_entry ngtcp2_pv_entry;

c_proto void ngtcp2_pv_entry_init(ngtcp2_pv_entry * pvent, const ngtcp2_path_challenge_data * data, ngtcp2_tstamp expiry, uint8_t flags);

c_fwd struct ngtcp2_pv;

c_typedef struct ngtcp2_pv ngtcp2_pv;

c_struct ngtcp2_static_ringbuf_pv_ents {
  ngtcp2_ringbuf rb;
  uint8_t buf[192];
};

c_typedef struct ngtcp2_static_ringbuf_pv_ents ngtcp2_static_ringbuf_pv_ents;

c_fn static inline void ngtcp2_static_ringbuf_pv_ents_init(ngtcp2_static_ringbuf_pv_ents * srb) {
  ngtcp2_ringbuf_buf_init(&srb->rb, (8), ((sizeof(ngtcp2_pv_entry))), srb->buf, ((void *)0));
}

c_struct ngtcp2_pv {
  const ngtcp2_mem * mem;
  ngtcp2_log * log;
  ngtcp2_dcid dcid;
  ngtcp2_dcid fallback_dcid;
  ngtcp2_static_ringbuf_pv_ents ents;
  ngtcp2_duration timeout;
  ngtcp2_duration fallback_pto;
  ngtcp2_tstamp started_ts;
  size_t round;
  size_t probe_pkt_left;
  uint8_t flags;
};

c_proto int ngtcp2_pv_new(ngtcp2_pv * * ppv, const ngtcp2_dcid * dcid, ngtcp2_duration timeout, uint8_t flags, ngtcp2_log * log, const ngtcp2_mem * mem);

c_proto void ngtcp2_pv_del(ngtcp2_pv * pv);

c_proto void ngtcp2_pv_add_entry(ngtcp2_pv * pv, const ngtcp2_path_challenge_data * data, ngtcp2_tstamp expiry, uint8_t flags, ngtcp2_tstamp ts);

c_proto int ngtcp2_pv_validate(ngtcp2_pv * pv, uint8_t * pflags, const ngtcp2_path_challenge_data * data);

c_proto void ngtcp2_pv_handle_entry_expiry(ngtcp2_pv * pv, ngtcp2_tstamp ts);

c_proto int ngtcp2_pv_should_send_probe(ngtcp2_pv * pv);

c_proto int ngtcp2_pv_validation_timed_out(ngtcp2_pv * pv, ngtcp2_tstamp ts);

c_proto ngtcp2_tstamp ngtcp2_pv_next_expiry(ngtcp2_pv * pv);

c_proto void ngtcp2_pv_cancel_expired_timer(ngtcp2_pv * pv, ngtcp2_tstamp ts);

c_proto void ngtcp2_pv_set_fallback(ngtcp2_pv * pv, const ngtcp2_dcid * dcid, ngtcp2_duration pto);

c_pp "extern void __assert_fail(const char *, const char *, unsigned int, const char *) __attribute__((nothrow, noreturn));"
c_proto extern void __assert_fail(const char * __assertion, const char * __file, unsigned int __line, const char * __function);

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

c_struct ngtcp2_log {
  ngtcp2_log_write log_write;
  ngtcp2_printf log_printf;
  uint8_t events;
  ngtcp2_tstamp ts;
  ngtcp2_tstamp last_ts;
  void * user_data;
  char scid[41];
  char * buf;
};

c_enum ngtcp2_log_event {
  NGTCP2_LOG_EVENT_NONE,
  NGTCP2_LOG_EVENT_CON = 1,
  NGTCP2_LOG_EVENT_PKT = 2,
  NGTCP2_LOG_EVENT_FRM = 4,
  NGTCP2_LOG_EVENT_LDC = 8,
  NGTCP2_LOG_EVENT_CRY = 16,
  NGTCP2_LOG_EVENT_PTV = 32,
  NGTCP2_LOG_EVENT_CCA = 64
};

c_typedef enum ngtcp2_log_event ngtcp2_log_event;

c_proto uint64_t ngtcp2_log_timestamp(const ngtcp2_log * log);

c_fn static inline const char * ngtcp2_log_event_str(ngtcp2_log_event ev) {
  switch (ev) {
  case NGTCP2_LOG_EVENT_CON:
    return "con";
  case NGTCP2_LOG_EVENT_PKT:
    return "pkt";
  case NGTCP2_LOG_EVENT_FRM:
    return "frm";
  case NGTCP2_LOG_EVENT_LDC:
    return "ldc";
  case NGTCP2_LOG_EVENT_CRY:
    return "cry";
  case NGTCP2_LOG_EVENT_PTV:
    return "ptv";
  case NGTCP2_LOG_EVENT_CCA:
    return "cca";
  case NGTCP2_LOG_EVENT_NONE:
  default:
    return "non";
  }
}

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

c_proto int ngtcp2_cmemeq(const uint8_t * a, const uint8_t * b, size_t n);

c_fn void ngtcp2_pv_entry_init(ngtcp2_pv_entry * pvent, const ngtcp2_path_challenge_data * data, ngtcp2_tstamp expiry, uint8_t flags) {
  *pvent = (ngtcp2_pv_entry){ expiry, flags, *data };
}

c_fn int ngtcp2_pv_new(ngtcp2_pv * * ppv, const ngtcp2_dcid * dcid, ngtcp2_duration timeout, uint8_t flags, ngtcp2_log * log, const ngtcp2_mem * mem) {
  (*ppv) = ngtcp2_mem_malloc(mem, (sizeof(ngtcp2_pv)));
  if (*ppv == ((void *)0)) {
    return -501;
  }
  ngtcp2_static_ringbuf_pv_ents_init(&(*ppv)->ents);
  ngtcp2_dcid_copy(&(*ppv)->dcid, dcid);
  (*ppv)->mem = mem;
  (*ppv)->log = log;
  (*ppv)->timeout = timeout;
  (*ppv)->fallback_pto = 0;
  (*ppv)->started_ts = (18446744073709551615UL);
  (*ppv)->probe_pkt_left = 2;
  (*ppv)->round = 0;
  (*ppv)->flags = flags;
  return 0;
}

c_fn void ngtcp2_pv_del(ngtcp2_pv * pv) {
  if (pv == ((void *)0)) {
    return;
  }
  ngtcp2_mem_free(pv->mem, pv);
}

c_fn void ngtcp2_pv_add_entry(ngtcp2_pv * pv, const ngtcp2_path_challenge_data * data, ngtcp2_tstamp expiry, uint8_t flags, ngtcp2_tstamp ts) {
  ngtcp2_pv_entry * ent;
  ((void)(sizeof(((pv->probe_pkt_left) ? 1 : 0))), __c_stmt_expr({ if (pv->probe_pkt_left) { } else __assert_fail("pv->probe_pkt_left", __FILE__, 82, __PRETTY_FUNCTION__); }));
  if (ngtcp2_ringbuf_len(&pv->ents.rb) == 0) {
    pv->started_ts = ts;
  }
  ent = ngtcp2_ringbuf_push_back(&pv->ents.rb);
  ngtcp2_pv_entry_init(ent, data, expiry, flags);
  pv->flags &= (uint8_t)~2U;
  .-pv->probe_pkt_left;
}

c_fn int ngtcp2_pv_validate(ngtcp2_pv * pv, uint8_t * pflags, const ngtcp2_path_challenge_data * data) {
  size_t len = ngtcp2_ringbuf_len(&pv->ents.rb);
  size_t i;
  ngtcp2_pv_entry * ent;
  if (len == 0) {
    return -204;
  }
  for (i = 0; i < len; ++i) {
    ent = ngtcp2_ringbuf_get(&pv->ents.rb, i);
    if (ngtcp2_cmemeq(ent->data.data, data->data, (sizeof((ent->data.data))))) {
      *pflags = ent->flags;
      do {
        if ((!((pv->log))->log_write && !((pv->log))->log_printf) || !(((pv->log))->events & ((NGTCP2_LOG_EVENT_PTV)))) {
          break;
        }
        do {
          size_t log_nwrite;
          do {
            char * fmt_destp = (char *)((((pv->log)))->buf);
            (fmt_destp) = ngtcp2_fmt_write_str(((fmt_destp)), (("I")));
            (fmt_destp) = ngtcp2_fmt_write_uint64w(((fmt_destp)), ((uintw(ngtcp2_log_timestamp((((pv->log)))), 8))));
            (fmt_destp) = ngtcp2_fmt_write_str(((fmt_destp)), ((" 0x")));
            (fmt_destp) = ngtcp2_fmt_write_str(((fmt_destp)), ((((((pv->log))))->scid)));
            (fmt_destp) = ngtcp2_fmt_write_str(((fmt_destp)), ((" ")));
            (fmt_destp) = ngtcp2_fmt_write_str(((fmt_destp)), ((ngtcp2_log_event_str((((NGTCP2_LOG_EVENT_PTV)))))));
            (fmt_destp) = ngtcp2_fmt_write_str(((fmt_destp)), ((" ")));
            (fmt_destp) = ngtcp2_fmt_write_str(((fmt_destp)), ((("path has been validated"))));
            *fmt_destp = '\x00';
            *(&log_nwrite) = (size_t)(fmt_destp - (char *)((((pv->log)))->buf));
          } while (0);
          if ((((pv->log)))->log_write) {
            (((pv->log)))->log_write((((pv->log)))->user_data, (((pv->log)))->buf, log_nwrite);
          } else {
            (((pv->log)))->log_printf((((pv->log)))->user_data, "%s", (((pv->log)))->buf);
          }
        } while (0);
      } while (0);
      return 0;
    }
  }
  return -201;
}

c_fn void ngtcp2_pv_handle_entry_expiry(ngtcp2_pv * pv, ngtcp2_tstamp ts) {
  ngtcp2_pv_entry * ent;
  if (ngtcp2_ringbuf_len(&pv->ents.rb) == 0 || pv->probe_pkt_left == 2) {
    return;
  }
  ent = ngtcp2_ringbuf_get(&pv->ents.rb, ngtcp2_ringbuf_len(&pv->ents.rb) - 1);
  if (ent->expiry > ts) {
    return;
  }
  ++pv->round;
  pv->round = ngtcp2_min_unsigned_long_int((pv->round), (10));
  pv->probe_pkt_left = 2;
}

c_fn int ngtcp2_pv_should_send_probe(ngtcp2_pv * pv)
  requires struct_valid(pv, lean("ngtcp2_pv"));
  ensures true;
{
  return pv->probe_pkt_left > 0;
}

c_fn int ngtcp2_pv_validation_timed_out(ngtcp2_pv * pv, ngtcp2_tstamp ts) {
  ngtcp2_tstamp t;
  ngtcp2_pv_entry * ent;
  if (pv->started_ts == (18446744073709551615UL)) {
    return 0;
  }
  ((void)(sizeof(((ngtcp2_ringbuf_len(&pv->ents.rb)) ? 1 : 0))), __c_stmt_expr({ if (ngtcp2_ringbuf_len(&pv->ents.rb)) { } else __assert_fail("ngtcp2_ringbuf_len(&pv->ents.rb)", __FILE__, 153, __PRETTY_FUNCTION__); }));
  ent = ngtcp2_ringbuf_get(&pv->ents.rb, ngtcp2_ringbuf_len(&pv->ents.rb) - 1);
  t = pv->started_ts + pv->timeout;
  t = ngtcp2_max_unsigned_long_int((t), (ent->expiry));
  return t <= ts;
}

c_fn ngtcp2_tstamp ngtcp2_pv_next_expiry(ngtcp2_pv * pv) {
  ngtcp2_pv_entry * ent;
  if (ngtcp2_ringbuf_len(&pv->ents.rb) == 0) {
    return (18446744073709551615UL);
  }
  ent = ngtcp2_ringbuf_get(&pv->ents.rb, ngtcp2_ringbuf_len(&pv->ents.rb) - 1);
  if (pv->flags & 2U) {
    return ngtcp2_max_unsigned_long_int((pv->started_ts + pv->timeout), (ent->expiry));
  }
  return ent->expiry;
}

c_fn void ngtcp2_pv_cancel_expired_timer(ngtcp2_pv * pv, ngtcp2_tstamp ts) {
  ngtcp2_tstamp expiry = ngtcp2_pv_next_expiry(pv);
  if (expiry > ts) {
    return;
  }
  pv->flags |= 2U;
}

c_fn void ngtcp2_pv_set_fallback(ngtcp2_pv * pv, const ngtcp2_dcid * dcid, ngtcp2_duration pto) {
  pv->flags |= 4U;
  ngtcp2_dcid_copy(&pv->fallback_dcid, dcid);
  pv->fallback_pto = pto;
}

c_tu_end sourceTU

end Ngtcp2.Pv
