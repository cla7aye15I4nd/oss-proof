import C99.DSL

set_option maxRecDepth 2000000
set_option maxHeartbeats 0

namespace Krb5.LibKrb5Krb.Authdata

open C99

c_tu_begin sourceTU "src/lib/krb5/krb/authdata.c"


c_typedef unsigned char __uint8_t;

c_typedef unsigned short __uint16_t;

c_typedef int __int32_t;

c_typedef unsigned int __uint32_t;

c_typedef unsigned long __uint64_t;

c_typedef long __off_t;

c_typedef long __off64_t;

c_typedef long __time_t;

c_typedef long __ssize_t;

c_typedef unsigned int __socklen_t;

c_typedef __ssize_t ssize_t;

c_typedef __time_t time_t;

c_typedef unsigned long size_t;

c_typedef __int32_t int32_t;

c_fn static inline __uint16_t __bswap_16(__uint16_t __bsx) {
  return ((__uint16_t)((((__bsx) >> 8) & 255) | (((__bsx) & 255) << 8)));
}

c_fn static inline __uint32_t __bswap_32(__uint32_t __bsx) {
  return ((((__bsx) & 4278190080U) >> 24) | (((__bsx) & 16711680U) >> 8) | (((__bsx) & 65280U) << 8) | (((__bsx) & 255U) << 24));
}

c_fn static inline __uint64_t __bswap_64(__uint64_t __bsx) {
  return ((((__bsx) & 18374686479671623680ULL) >> 56) | (((__bsx) & 71776119061217280ULL) >> 40) | (((__bsx) & 280375465082880ULL) >> 24) | (((__bsx) & 1095216660480ULL) >> 8) | (((__bsx) & 4278190080ULL) << 8) | (((__bsx) & 16711680ULL) << 24) | (((__bsx) & 65280ULL) << 40) | (((__bsx) & 255ULL) << 56));
}

c_struct __pthread_internal_list {
  struct __pthread_internal_list * __prev;
  struct __pthread_internal_list * __next;
};

c_typedef struct __pthread_internal_list __pthread_list_t;

c_struct __pthread_mutex_s {
  int __lock;
  unsigned int __count;
  int __owner;
  unsigned int __nusers;
  int __kind;
  short __spins;
  short __unused;
  __pthread_list_t __list;
};

c_typedef union {
  struct __pthread_mutex_s __data;
  char __size[40];
  long __align;
} pthread_mutex_t;

c_pp "extern void __assert_fail(const char *, const char *, unsigned int, const char *) __attribute__((nothrow, cold, noreturn));"
c_proto extern void __assert_fail(const char * __assertion, const char * __file, unsigned int __line, const char * __function);

c_proto extern _Bool __assert_single_arg(_Bool arg0);

c_pp "extern void * memcpy(void *restrict, const void *restrict, size_t) __attribute__((nothrow, nonnull(1, 2)));"
c_proto extern void * memcpy(void * __dest, const void * __src, size_t __n);

c_pp "extern void * memmove(void *, const void *, size_t) __attribute__((nothrow, nonnull(1, 2)));"
c_proto extern void * memmove(void * __dest, const void * __src, size_t __n);

c_pp "extern void * memset(void *, int, size_t) __attribute__((nothrow, nonnull(1)));"
c_proto extern void * memset(void * __s, int __c, size_t __n);

c_pp "extern int memcmp(const void *, const void *, size_t) __attribute__((nothrow, pure, nonnull(1, 2)));"
c_proto extern int memcmp(const void * __s1, const void * __s2, size_t __n);

c_pp "extern int strcmp(const char *, const char *) __attribute__((nothrow, pure, nonnull(1, 2)));"
c_proto extern int strcmp(const char * __s1, const char * __s2);

c_pp "extern unsigned long strlen(const char *) __attribute__((nothrow, pure, nonnull(1)));"
c_proto extern unsigned long strlen(const char * __s);

c_pp "extern char * strerror(int) __attribute__((nothrow));"
c_proto extern char * strerror(int __errnum);

c_pp "extern void explicit_bzero(void *, size_t) __attribute__((nothrow, nonnull(1)));"
c_proto extern void explicit_bzero(void * __s, size_t __n);

c_typedef __uint8_t uint8_t;

c_typedef __uint16_t uint16_t;

c_typedef __uint32_t uint32_t;

c_typedef __uint64_t uint64_t;

c_pp "extern void * malloc(size_t) __attribute__((nothrow, malloc));"
c_proto extern void * malloc(size_t __size);

c_pp "extern void * calloc(size_t, size_t) __attribute__((nothrow, malloc));"
c_proto extern void * calloc(size_t __nmemb, size_t __size);

c_pp "extern void * realloc(void *, size_t) __attribute__((nothrow));"
c_proto extern void * realloc(void * __ptr, size_t __size);

c_pp "extern void free(void *) __attribute__((nothrow));"
c_proto extern void free(void * __ptr);

c_pp "extern void abort(void) __attribute__((nothrow, cold, noreturn));"
c_proto extern void abort(void);

c_fwd struct _IO_FILE;

c_fwd struct _IO_FILE;

c_typedef struct _IO_FILE FILE;

c_fwd struct _IO_FILE;

c_fwd struct _IO_marker;

c_fwd struct _IO_codecvt;

c_fwd struct _IO_wide_data;

c_typedef void _IO_lock_t;

c_struct _IO_FILE {
  int _flags;
  char * _IO_read_ptr;
  char * _IO_read_end;
  char * _IO_read_base;
  char * _IO_write_base;
  char * _IO_write_ptr;
  char * _IO_write_end;
  char * _IO_buf_base;
  char * _IO_buf_end;
  char * _IO_save_base;
  char * _IO_backup_base;
  char * _IO_save_end;
  struct _IO_marker * _markers;
  struct _IO_FILE * _chain;
  int _fileno;
  int _flags2 : 24;
  char _short_backupbuf[1];
  __off_t _old_offset;
  unsigned short _cur_column;
  signed char _vtable_offset;
  char _shortbuf[1];
  _IO_lock_t * _lock;
  __off64_t _offset;
  struct _IO_codecvt * _codecvt;
  struct _IO_wide_data * _wide_data;
  struct _IO_FILE * _freeres_list;
  void * _freeres_buf;
  struct _IO_FILE * * _prevchain;
  int _mode;
  int _unused3;
  __uint64_t _total_written;
  char _unused2[8];
};

c_global extern FILE * stderr;

c_pp "extern int fprintf(FILE *restrict, const char *restrict, ...) __attribute__((nonnull(1)));"
c_proto extern int fprintf(FILE * __stream, const char * __format, ...);

c_struct iovec {
  void * iov_base;
  size_t iov_len;
};

c_typedef __socklen_t socklen_t;

c_typedef char k5_os_nothread_mutex;

c_fn static inline int k5_os_nothread_mutex_finish_init(k5_os_nothread_mutex * m) {
  return 0;
}

c_fn static inline int k5_os_nothread_mutex_init(k5_os_nothread_mutex * m) {
  return 0;
}

c_fn static inline int k5_os_nothread_mutex_destroy(k5_os_nothread_mutex * m) {
  return 0;
}

c_fn static inline int k5_os_nothread_mutex_lock(k5_os_nothread_mutex * m) {
  return 0;
}

c_fn static inline int k5_os_nothread_mutex_unlock(k5_os_nothread_mutex * m) {
  return 0;
}

c_typedef pthread_mutex_t k5_os_mutex;

c_proto int k5_os_mutex_init(k5_os_mutex * m);

c_proto int k5_os_mutex_lock(k5_os_mutex * m);

c_proto int k5_os_mutex_unlock(k5_os_mutex * m);

c_typedef k5_os_mutex k5_mutex_t;

c_fn static inline int k5_mutex_init(k5_mutex_t * m) {
  return k5_os_mutex_init(m);
}

c_fn static inline int k5_mutex_finish_init(k5_mutex_t * m) {
  return (0);
}

c_fn static inline void k5_mutex_lock(k5_mutex_t * m) {
  int r = k5_os_mutex_lock(m);
  if (r != 0) {
    fprintf(stderr, "k5_mutex_lock: Received error %d (%s)\x0a", r, strerror(r));
  }
  ((void)(sizeof((__assert_single_arg(r == 0)))), __c_stmt_expr({ if (r == 0) { } else __assert_fail("r == 0", "../../../include/k5-thread.h", 376, __PRETTY_FUNCTION__); }));
}

c_fn static inline void k5_mutex_unlock(k5_mutex_t * m) {
  int r = k5_os_mutex_unlock(m);
  if (r != 0) {
    fprintf(stderr, "k5_mutex_unlock: Received error %d (%s)\x0a", r, strerror(r));
  }
  ((void)(sizeof((__assert_single_arg(r == 0)))), __c_stmt_expr({ if (r == 0) { } else __assert_fail("r == 0", "../../../include/k5-thread.h", 388, __PRETTY_FUNCTION__); }));
}

c_struct c2lean_cast_1 {
  uint16_t i;
} c_packed;

c_fn static inline void store_16_be(unsigned int val, void * vp) {
  unsigned char * p = (unsigned char *)vp;
  (((struct c2lean_cast_1 *)(p))->i = (__bswap_16(val)));
}

c_struct c2lean_cast_2 {
  uint32_t i;
} c_packed;

c_fn static inline void store_32_be(unsigned int val, void * vp) {
  unsigned char * p = (unsigned char *)vp;
  (((struct c2lean_cast_2 *)(p))->i = (__bswap_32(val)));
}

c_struct c2lean_cast_3 {
  uint64_t i;
} c_packed;

c_fn static inline void store_64_be(uint64_t val, void * vp) {
  unsigned char * p = (unsigned char *)vp;
  (((struct c2lean_cast_3 *)(p))->i = (__bswap_64(val)));
}

c_fn static inline unsigned short load_16_be(const void * cvp) {
  const unsigned char * p = (const unsigned char *)cvp;
  return __bswap_16((((const struct c2lean_cast_1 *)(p))->i));
}

c_fn static inline unsigned int load_32_be(const void * cvp) {
  const unsigned char * p = (const unsigned char *)cvp;
  return __bswap_32((((const struct c2lean_cast_2 *)(p))->i));
}

c_fn static inline uint64_t load_64_be(const void * cvp) {
  const unsigned char * p = (const unsigned char *)cvp;
  return __bswap_64((((const struct c2lean_cast_3 *)(p))->i));
}

c_fn static inline void store_16_le(unsigned int val, void * vp) {
  unsigned char * p = (unsigned char *)vp;
  (((struct c2lean_cast_1 *)(p))->i = (val));
}

c_fn static inline void store_32_le(unsigned int val, void * vp) {
  unsigned char * p = (unsigned char *)vp;
  (((struct c2lean_cast_2 *)(p))->i = (val));
}

c_fn static inline void store_64_le(uint64_t val, void * vp) {
  unsigned char * p = (unsigned char *)vp;
  (((struct c2lean_cast_3 *)(p))->i = (val));
}

c_fn static inline unsigned short load_16_le(const void * cvp) {
  const unsigned char * p = (const unsigned char *)cvp;
  return (((const struct c2lean_cast_1 *)(p))->i);
}

c_fn static inline unsigned int load_32_le(const void * cvp) {
  const unsigned char * p = (const unsigned char *)cvp;
  return (((const struct c2lean_cast_2 *)(p))->i);
}

c_fn static inline uint64_t load_64_le(const void * cvp) {
  const unsigned char * p = (const unsigned char *)cvp;
  return (((const struct c2lean_cast_3 *)(p))->i);
}

c_fn static inline void store_16_n(unsigned int val, void * vp) {
  uint16_t n = val;
  memcpy(vp, &n, 2);
}

c_fn static inline void store_32_n(unsigned int val, void * vp) {
  uint32_t n = val;
  memcpy(vp, &n, 4);
}

c_fn static inline void store_64_n(uint64_t val, void * vp) {
  uint64_t n = val;
  memcpy(vp, &n, 8);
}

c_fn static inline unsigned short load_16_n(const void * p) {
  uint16_t n;
  memcpy(&n, p, 2);
  return n;
}

c_fn static inline unsigned int load_32_n(const void * p) {
  uint32_t n;
  memcpy(&n, p, 4);
  return n;
}

c_fn static inline uint64_t load_64_n(const void * p) {
  uint64_t n;
  memcpy(&n, p, 8);
  return n;
}

c_fn static inline uint64_t k5_htonll(uint64_t val) {
  return __bswap_64(val);
}

c_fn static inline uint64_t k5_ntohll(uint64_t val) {
  return k5_htonll(val);
}

c_fwd struct _profile_t;

c_typedef uint8_t krb5_octet;

c_typedef int32_t krb5_int32;

c_typedef uint32_t krb5_ui_4;

c_typedef unsigned int krb5_boolean;

c_typedef unsigned int krb5_kvno;

c_typedef krb5_int32 krb5_addrtype;

c_typedef krb5_int32 krb5_enctype;

c_typedef krb5_int32 krb5_cksumtype;

c_typedef krb5_int32 krb5_authdatatype;

c_typedef krb5_int32 krb5_flags;

c_typedef krb5_int32 krb5_timestamp;

c_typedef krb5_int32 krb5_deltat;

c_typedef krb5_int32 krb5_error_code;

c_typedef krb5_error_code krb5_magic;

c_struct _krb5_data {
  krb5_magic magic;
  unsigned int length;
  char * data;
};

c_typedef struct _krb5_data krb5_data;

c_struct krb5_principal_data {
  krb5_magic magic;
  krb5_data realm;
  krb5_data * data;
  krb5_int32 length;
  krb5_int32 type;
};

c_typedef struct krb5_principal_data krb5_principal_data;

c_typedef krb5_principal_data * krb5_principal;

c_typedef const krb5_principal_data * krb5_const_principal;

c_struct _krb5_address {
  krb5_magic magic;
  krb5_addrtype addrtype;
  unsigned int length;
  krb5_octet * contents;
};

c_typedef struct _krb5_address krb5_address;

c_fwd struct _krb5_context;

c_typedef struct _krb5_context * krb5_context;

c_fwd struct _krb5_auth_context;

c_typedef struct _krb5_auth_context * krb5_auth_context;

c_struct _krb5_keyblock {
  krb5_magic magic;
  krb5_enctype enctype;
  unsigned int length;
  krb5_octet * contents;
};

c_typedef struct _krb5_keyblock krb5_keyblock;

c_fwd struct krb5_key_st;

c_typedef struct krb5_key_st * krb5_key;

c_struct _krb5_checksum {
  krb5_magic magic;
  krb5_cksumtype checksum_type;
  unsigned int length;
  krb5_octet * contents;
};

c_typedef struct _krb5_checksum krb5_checksum;

c_struct _krb5_enc_data {
  krb5_magic magic;
  krb5_enctype enctype;
  krb5_kvno kvno;
  krb5_data ciphertext;
};

c_typedef struct _krb5_enc_data krb5_enc_data;

c_struct _krb5_ticket_times {
  krb5_timestamp authtime;
  krb5_timestamp starttime;
  krb5_timestamp endtime;
  krb5_timestamp renew_till;
};

c_typedef struct _krb5_ticket_times krb5_ticket_times;

c_struct _krb5_authdata {
  krb5_magic magic;
  krb5_authdatatype ad_type;
  unsigned int length;
  krb5_octet * contents;
};

c_typedef struct _krb5_authdata krb5_authdata;

c_struct _krb5_transited {
  krb5_magic magic;
  krb5_octet tr_type;
  krb5_data tr_contents;
};

c_typedef struct _krb5_transited krb5_transited;

c_struct _krb5_enc_tkt_part {
  krb5_magic magic;
  krb5_flags flags;
  krb5_keyblock * session;
  krb5_principal client;
  krb5_transited transited;
  krb5_ticket_times times;
  krb5_address * * caddrs;
  krb5_authdata * * authorization_data;
};

c_typedef struct _krb5_enc_tkt_part krb5_enc_tkt_part;

c_struct _krb5_ticket {
  krb5_magic magic;
  krb5_principal server;
  krb5_enc_data enc_part;
  krb5_enc_tkt_part * enc_part2;
};

c_typedef struct _krb5_ticket krb5_ticket;

c_struct _krb5_authenticator {
  krb5_magic magic;
  krb5_principal client;
  krb5_checksum * checksum;
  krb5_int32 cusec;
  krb5_timestamp ctime;
  krb5_keyblock * subkey;
  krb5_ui_4 seq_number;
  krb5_authdata * * authorization_data;
};

c_typedef struct _krb5_authenticator krb5_authenticator;

c_struct _krb5_ap_req {
  krb5_magic magic;
  krb5_flags ap_options;
  krb5_ticket * ticket;
  krb5_enc_data authenticator;
};

c_typedef struct _krb5_ap_req krb5_ap_req;

c_typedef krb5_error_code (*krb5_mk_req_checksum_func)(krb5_context, krb5_auth_context, void *, krb5_data * *);

c_fwd struct krb5_rc_st;

c_typedef struct krb5_rc_st * krb5_rcache;

c_proto krb5_error_code krb5_find_authdata(krb5_context context, krb5_authdata *const * ticket_authdata, krb5_authdata *const * ap_req_authdata, krb5_authdatatype ad_type, krb5_authdata * * * results);

c_proto void krb5_free_principal(krb5_context context, krb5_principal val);

c_proto void krb5_free_authdata(krb5_context context, krb5_authdata * * val);

c_proto void krb5_free_data(krb5_context context, krb5_data * val);

c_typedef krb5_int32 krb5_prompt_type;

c_proto krb5_error_code krb5_verify_authdata_kdc_issued(krb5_context context, const krb5_keyblock * key, const krb5_authdata * ad_kdcissued, krb5_principal * issuer, krb5_authdata * * * authdata);

c_struct _krb5_trace_info {
  const char * message;
};

c_typedef struct _krb5_trace_info krb5_trace_info;

c_typedef void (*krb5_trace_callback)(krb5_context, const krb5_trace_info *, void *);

c_typedef krb5_error_code (*krb5_pre_send_fn)(krb5_context, void *, const krb5_data *, const krb5_data *, krb5_data * *, krb5_data * *);

c_typedef krb5_error_code (*krb5_post_recv_fn)(krb5_context, void *, krb5_error_code, const krb5_data *, const krb5_data *, const krb5_data *, krb5_data * *);

c_typedef struct _profile_t * profile_t;

c_typedef unsigned short sa_family_t;

c_pp "struct __attribute__((may_alias)) sockaddr;"
c_struct sockaddr {
  sa_family_t sa_family;
  char sa_data[14];
};

c_pp "struct __attribute__((may_alias)) sockaddr_storage;"
c_struct sockaddr_storage {
  sa_family_t ss_family;
  char __ss_padding[118];
  unsigned long __ss_align;
};

c_enum {
  MSG_OOB = 1,
  MSG_PEEK = 2,
  MSG_DONTROUTE = 4,
  MSG_TRYHARD = 4,
  MSG_CTRUNC = 8,
  MSG_PROXY = 16,
  MSG_TRUNC = 32,
  MSG_DONTWAIT = 64,
  MSG_EOR = 128,
  MSG_WAITALL = 256,
  MSG_FIN = 512,
  MSG_SYN = 1024,
  MSG_CONFIRM = 2048,
  MSG_RST = 4096,
  MSG_ERRQUEUE = 8192,
  MSG_NOSIGNAL = 16384,
  MSG_MORE = 32768,
  MSG_WAITFORONE = 65536,
  MSG_BATCH = 262144,
  MSG_SOCK_DEVMEM = 33554432,
  MSG_ZEROCOPY = 67108864,
  MSG_FASTOPEN = 536870912,
  MSG_CMSG_CLOEXEC = 1073741824
};

c_struct msghdr {
  void * msg_name;
  socklen_t msg_namelen;
  struct iovec * msg_iov;
  size_t msg_iovlen;
  void * msg_control;
  size_t msg_controllen;
  int msg_flags;
};

c_typedef union {
  const struct sockaddr * restrict __sockaddr__;
  const struct sockaddr_at * restrict __sockaddr_at__;
  const struct sockaddr_ax25 * restrict __sockaddr_ax25__;
  const struct sockaddr_dl * restrict __sockaddr_dl__;
  const struct sockaddr_eon * restrict __sockaddr_eon__;
  const struct sockaddr_in * restrict __sockaddr_in__;
  const struct sockaddr_in6 * restrict __sockaddr_in6__;
  const struct sockaddr_inarp * restrict __sockaddr_inarp__;
  const struct sockaddr_ipx * restrict __sockaddr_ipx__;
  const struct sockaddr_iso * restrict __sockaddr_iso__;
  const struct sockaddr_ns * restrict __sockaddr_ns__;
  const struct sockaddr_un * restrict __sockaddr_un__;
  const struct sockaddr_x25 * restrict __sockaddr_x25__;
} __CONST_SOCKADDR_ARG;

c_proto extern int connect(int __fd, __CONST_SOCKADDR_ARG __addr, socklen_t __len);

c_proto extern ssize_t sendmsg(int __fd, const struct msghdr * __message, int __flags);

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

c_pp "struct __attribute__((may_alias)) sockaddr_in;"
c_struct sockaddr_in {
  sa_family_t sin_family;
  in_port_t sin_port;
  struct in_addr sin_addr;
  unsigned char sin_zero[8];
};

c_pp "struct __attribute__((may_alias)) sockaddr_in6;"
c_struct sockaddr_in6 {
  sa_family_t sin6_family;
  in_port_t sin6_port;
  uint32_t sin6_flowinfo;
  struct in6_addr sin6_addr;
  uint32_t sin6_scope_id;
};

c_pp "struct __attribute__((may_alias)) sockaddr_un;"
c_struct sockaddr_un {
  sa_family_t sun_family;
  char sun_path[108];
};

c_typedef struct iovec sg_buf;

c_fn static inline int socket_connect(int fd, const struct sockaddr * addr, socklen_t addrlen) {
  int st;
  st = connect(fd, (__CONST_SOCKADDR_ARG){ .__sockaddr__ = addr }, addrlen);
  if (st == -1)
    return st;
  return st;
}

c_fn static inline ssize_t socket_sendmsg(int fd, sg_buf * iov, int iovcnt) {
  struct msghdr msg;
  int flags = 0;
  flags |= MSG_NOSIGNAL;
  memset(&msg, 0, (sizeof((msg))));
  msg.msg_iov = iov;
  msg.msg_iovlen = iovcnt;
  return sendmsg(fd, &msg, flags);
}

c_fn static inline const struct sockaddr_in * sa2sin(const struct sockaddr * sa) {
  return (const struct sockaddr_in *)(void *)sa;
}

c_fn static inline const struct sockaddr_in6 * sa2sin6(const struct sockaddr * sa) {
  return (const struct sockaddr_in6 *)(void *)sa;
}

c_fn static inline struct sockaddr * ss2sa(struct sockaddr_storage * ss) {
  return (struct sockaddr *)ss;
}

c_fn static inline struct sockaddr_in * ss2sin(struct sockaddr_storage * ss) {
  return (struct sockaddr_in *)ss;
}

c_fn static inline struct sockaddr_in6 * ss2sin6(struct sockaddr_storage * ss) {
  return (struct sockaddr_in6 *)ss;
}

c_fn static inline const struct sockaddr_un * sa2sun(const struct sockaddr * sa) {
  return (const struct sockaddr_un *)(void *)sa;
}

c_fn static inline struct sockaddr_un * ss2sun(struct sockaddr_storage * ss) {
  return (struct sockaddr_un *)ss;
}

c_fn static inline void sa_setport(struct sockaddr * sa, uint16_t port) {
  if (sa->sa_family == 2)
    ((struct sockaddr_in *)sa2sin(sa))->sin_port = __bswap_16(port);
  else
    if (sa->sa_family == 10)
      ((struct sockaddr_in6 *)sa2sin6(sa))->sin6_port = __bswap_16(port);
}

c_fn static inline uint16_t sa_getport(const struct sockaddr * sa) {
  if (sa->sa_family == 2)
    return __bswap_16(sa2sin(sa)->sin_port);
  else
    if (sa->sa_family == 10)
      return __bswap_16(sa2sin6(sa)->sin6_port);
    else
      return 0;
}

c_fn static inline int sa_is_inet(const struct sockaddr * sa) {
  return sa->sa_family == 2 || sa->sa_family == 10;
}

c_fn static inline int sa_is_wildcard(const struct sockaddr * sa) {
  if (sa->sa_family == 10)
    return (__c_stmt_expr({ const struct in6_addr * __a = (const struct in6_addr *)(&sa2sin6(sa)->sin6_addr); __a->__in6_u.__u6_addr32[0] == 0 && __a->__in6_u.__u6_addr32[1] == 0 && __a->__in6_u.__u6_addr32[2] == 0 && __a->__in6_u.__u6_addr32[3] == 0; }));
  else
    if (sa->sa_family == 2)
      return sa2sin(sa)->sin_addr.s_addr == ((in_addr_t)0);
  return 0;
}

c_fn static inline socklen_t sa_socklen(const struct sockaddr * sa) {
  if (sa->sa_family == 10)
    return (sizeof(struct sockaddr_in6));
  else
    if (sa->sa_family == 2)
      return (sizeof(struct sockaddr_in));
    else
      if (sa->sa_family == 1)
        return (sizeof(struct sockaddr_un));
      else
        abort();
}

c_fn static inline _Bool sa_equal(const struct sockaddr * a, const struct sockaddr * b) {
  if (a == ((void *)0) || b == ((void *)0) || a->sa_family != b->sa_family)
    return 0;
  if (a->sa_family == 2) {
    const struct sockaddr_in * x = sa2sin(a);
    const struct sockaddr_in * y = sa2sin(b);
    if (x->sin_port != y->sin_port)
      return 0;
    return memcmp(&x->sin_addr, &y->sin_addr, (sizeof((x->sin_addr)))) == 0;
  } else
    if (a->sa_family == 10) {
      const struct sockaddr_in6 * x = sa2sin6(a);
      const struct sockaddr_in6 * y = sa2sin6(b);
      if (x->sin6_port != y->sin6_port)
        return 0;
      return memcmp(&x->sin6_addr, &y->sin6_addr, (sizeof((x->sin6_addr)))) == 0;
    } else
      if (a->sa_family == 1) {
        const struct sockaddr_un * x = sa2sun(a);
        const struct sockaddr_un * y = sa2sun(b);
        return strcmp(x->sun_path, y->sun_path) == 0;
      }
  return 0;
}

c_struct errinfo {
  long code;
  char * msg;
};

c_enum k5buftype { K5BUF_ERROR, K5BUF_FIXED, K5BUF_DYNAMIC, K5BUF_DYNAMIC_ZAP };

c_struct k5buf {
  enum k5buftype buftype;
  void * data;
  size_t space;
  size_t len;
};

c_proto void k5_buf_add_len(struct k5buf * buf, const void * data, size_t len);

c_proto void * k5_buf_get_space(struct k5buf * buf, size_t len);

c_fn static inline void k5_buf_add_byte(struct k5buf * buf, uint8_t val) {
  k5_buf_add_len(buf, &val, 1);
}

c_fn static inline void k5_buf_add_uint16_be(struct k5buf * buf, uint16_t val) {
  void * p = k5_buf_get_space(buf, 2);
  if (p != ((void *)0))
    store_16_be(val, p);
}

c_fn static inline void k5_buf_add_uint16_le(struct k5buf * buf, uint16_t val) {
  void * p = k5_buf_get_space(buf, 2);
  if (p != ((void *)0))
    store_16_le(val, p);
}

c_fn static inline void k5_buf_add_uint32_be(struct k5buf * buf, uint32_t val) {
  void * p = k5_buf_get_space(buf, 4);
  if (p != ((void *)0))
    store_32_be(val, p);
}

c_fn static inline void k5_buf_add_uint32_le(struct k5buf * buf, uint32_t val) {
  void * p = k5_buf_get_space(buf, 4);
  if (p != ((void *)0))
    store_32_le(val, p);
}

c_fn static inline void k5_buf_add_uint64_be(struct k5buf * buf, uint64_t val) {
  void * p = k5_buf_get_space(buf, 8);
  if (p != ((void *)0))
    store_64_be(val, p);
}

c_fn static inline void k5_buf_add_uint64_le(struct k5buf * buf, uint64_t val) {
  void * p = k5_buf_get_space(buf, 8);
  if (p != ((void *)0))
    store_64_le(val, p);
}

c_struct derived_key {
  krb5_data constant;
  krb5_key dkey;
  struct derived_key * next;
};

c_struct krb5_key_st {
  krb5_keyblock keyblock;
  int refcount;
  struct derived_key * derived;
  void * cache;
};

c_fn static inline void zapfree(void * ptr, size_t len) {
  if (ptr != ((void *)0)) {
    explicit_bzero(ptr, len);
    free(ptr);
  }
}

c_fn static inline void zapfreestr(void * str) {
  if (str != ((void *)0)) {
    explicit_bzero(str, strlen((char *)str));
    free(str);
  }
}

c_fn static inline void zapfreedata(krb5_data * data) {
  if (data != ((void *)0)) {
    zapfree(data->data, data->length);
    free(data);
  }
}

c_struct _krb5_os_context {
  krb5_magic magic;
  krb5_int32 time_offset;
  krb5_int32 usec_offset;
  krb5_int32 os_flags;
  char * default_ccname;
};

c_proto krb5_error_code k5_unwrap_cammac_svc(krb5_context context, const krb5_authdata * ad, const krb5_keyblock * key, krb5_authdata * * * adata_out);

c_fwd struct plugin_file_handle;

c_struct plugin_dir_handle {
  struct plugin_file_handle * * files;
};

c_proto long krb5int_open_plugin_dirs(const char *const * arg0, const char *const * arg1, struct plugin_dir_handle * arg2, struct errinfo * arg3);

c_proto void krb5int_close_plugin_dirs(struct plugin_dir_handle * arg0);

c_proto long krb5int_get_plugin_dir_data(struct plugin_dir_handle * arg0, const char * arg1, void * * * arg2, struct errinfo * arg3);

c_proto void krb5int_free_plugin_dir_data(void * * arg0);

c_typedef krb5_error_code (*authdata_client_plugin_init_proc)(krb5_context, void * *);

c_fwd struct _krb5_authdata_context;

c_typedef void (*authdata_client_plugin_flags_proc)(krb5_context, void *, krb5_authdatatype, krb5_flags *);

c_typedef void (*authdata_client_plugin_fini_proc)(krb5_context, void *);

c_typedef krb5_error_code (*authdata_client_request_init_proc)(krb5_context, struct _krb5_authdata_context *, void *, void * *);

c_typedef void (*authdata_client_request_fini_proc)(krb5_context, struct _krb5_authdata_context *, void *, void *);

c_typedef krb5_error_code (*authdata_client_import_authdata_proc)(krb5_context, struct _krb5_authdata_context *, void *, void *, krb5_authdata * *, krb5_boolean, krb5_const_principal);

c_typedef krb5_error_code (*authdata_client_export_authdata_proc)(krb5_context, struct _krb5_authdata_context *, void *, void *, krb5_flags, krb5_authdata * * *);

c_typedef krb5_error_code (*authdata_client_get_attribute_types_proc)(krb5_context, struct _krb5_authdata_context *, void *, void *, krb5_data * *);

c_typedef krb5_error_code (*authdata_client_get_attribute_proc)(krb5_context, struct _krb5_authdata_context *, void *, void *, const krb5_data *, krb5_boolean *, krb5_boolean *, krb5_data *, krb5_data *, int *);

c_typedef krb5_error_code (*authdata_client_set_attribute_proc)(krb5_context, struct _krb5_authdata_context *, void *, void *, krb5_boolean, const krb5_data *, const krb5_data *);

c_typedef krb5_error_code (*authdata_client_delete_attribute_proc)(krb5_context, struct _krb5_authdata_context *, void *, void *, const krb5_data *);

c_typedef krb5_error_code (*authdata_client_export_internal_proc)(krb5_context, struct _krb5_authdata_context *, void *, void *, krb5_boolean, void * *);

c_typedef void (*authdata_client_free_internal_proc)(krb5_context, struct _krb5_authdata_context *, void *, void *, void *);

c_typedef krb5_error_code (*authdata_client_verify_proc)(krb5_context, struct _krb5_authdata_context *, void *, void *, const krb5_auth_context *, const krb5_keyblock *, const krb5_ap_req *);

c_typedef krb5_error_code (*authdata_client_size_proc)(krb5_context, struct _krb5_authdata_context *, void *, void *, size_t *);

c_typedef krb5_error_code (*authdata_client_externalize_proc)(krb5_context, struct _krb5_authdata_context *, void *, void *, krb5_octet * *, size_t *);

c_typedef krb5_error_code (*authdata_client_internalize_proc)(krb5_context, struct _krb5_authdata_context *, void *, void *, krb5_octet * *, size_t *);

c_typedef krb5_error_code (*authdata_client_copy_proc)(krb5_context, struct _krb5_authdata_context *, void *, void *, void *, void *);

c_struct krb5plugin_authdata_client_ftable_v0 {
  const char * name;
  krb5_authdatatype * ad_type_list;
  authdata_client_plugin_init_proc init;
  authdata_client_plugin_fini_proc fini;
  authdata_client_plugin_flags_proc flags;
  authdata_client_request_init_proc request_init;
  authdata_client_request_fini_proc request_fini;
  authdata_client_get_attribute_types_proc get_attribute_types;
  authdata_client_get_attribute_proc get_attribute;
  authdata_client_set_attribute_proc set_attribute;
  authdata_client_delete_attribute_proc delete_attribute;
  authdata_client_export_authdata_proc export_authdata;
  authdata_client_import_authdata_proc import_authdata;
  authdata_client_export_internal_proc export_internal;
  authdata_client_free_internal_proc free_internal;
  authdata_client_verify_proc verify;
  authdata_client_size_proc size;
  authdata_client_externalize_proc externalize;
  authdata_client_internalize_proc internalize;
  authdata_client_copy_proc copy;
};

c_typedef struct krb5plugin_authdata_client_ftable_v0 krb5plugin_authdata_client_ftable_v0;

c_fwd struct _krb5_authdata_context_module;

c_struct _krb5_authdata_context_module {
  krb5_authdatatype ad_type;
  void * plugin_context;
  authdata_client_plugin_fini_proc client_fini;
  krb5_flags flags;
  krb5plugin_authdata_client_ftable_v0 * ftable;
  authdata_client_request_init_proc client_req_init;
  authdata_client_request_fini_proc client_req_fini;
  const char * name;
  void * request_context;
  void * * request_context_pp;
};

c_struct _krb5_authdata_context {
  krb5_magic magic;
  int n_modules;
  struct _krb5_authdata_context_module * modules;
  struct plugin_dir_handle plugins;
};

c_typedef struct _krb5_authdata_context * krb5_authdata_context;

c_proto void krb5int_free_data_list(krb5_context context, krb5_data * data);

c_proto krb5_error_code krb5_authdata_context_init(krb5_context kcontext, krb5_authdata_context * pcontext);

c_proto void krb5_authdata_context_free(krb5_context kcontext, krb5_authdata_context context);

c_proto krb5_error_code krb5_authdata_get_attribute_types(krb5_context kcontext, krb5_authdata_context context, krb5_data * * attrs);

c_proto krb5_error_code krb5_authdata_get_attribute(krb5_context kcontext, krb5_authdata_context context, const krb5_data * attribute, krb5_boolean * authenticated, krb5_boolean * complete, krb5_data * value, krb5_data * display_value, int * more);

c_proto krb5_error_code krb5_authdata_set_attribute(krb5_context kcontext, krb5_authdata_context context, krb5_boolean complete, const krb5_data * attribute, const krb5_data * value);

c_proto krb5_error_code krb5_authdata_delete_attribute(krb5_context kcontext, krb5_authdata_context context, const krb5_data * attribute);

c_proto krb5_error_code krb5_authdata_import_attributes(krb5_context kcontext, krb5_authdata_context context, krb5_flags usage, const krb5_data * attributes);

c_proto krb5_error_code krb5_authdata_export_attributes(krb5_context kcontext, krb5_authdata_context context, krb5_flags usage, krb5_data * * pattributes);

c_proto krb5_error_code krb5_authdata_export_internal(krb5_context kcontext, krb5_authdata_context context, krb5_boolean restrict_authenticated, const char * module, void * * ptr);

c_proto krb5_error_code krb5_authdata_context_copy(krb5_context kcontext, krb5_authdata_context src, krb5_authdata_context * dst);

c_proto krb5_error_code krb5_authdata_free_internal(krb5_context kcontext, krb5_authdata_context context, const char * module, void * ptr);

c_fwd struct plugin_mapping;

c_struct plugin_interface {
  struct plugin_mapping * * modules;
  krb5_boolean configured;
};

c_enum dns_canonhost { CANONHOST_FALSE = 0, CANONHOST_TRUE = 1, CANONHOST_FALLBACK = 2 };

c_fwd struct _kdb5_dal_handle;

c_typedef struct _kdb5_dal_handle kdb5_dal_handle;

c_fwd struct _kdb_log_context;

c_fwd struct krb5_preauth_context_st;

c_typedef struct krb5_preauth_context_st * krb5_preauth_context;

c_fwd struct ccselect_module_handle;

c_fwd struct localauth_module_handle;

c_fwd struct hostrealm_module_handle;

c_fwd struct k5_tls_vtable_st;

c_struct _krb5_context {
  krb5_magic magic;
  krb5_enctype * tgs_etypes;
  struct _krb5_os_context os_context;
  char * default_realm;
  profile_t profile;
  kdb5_dal_handle * dal_handle;
  krb5_deltat clockskew;
  krb5_deltat req_timeout;
  krb5_flags kdc_default_options;
  krb5_flags library_options;
  krb5_boolean profile_secure;
  int fcc_default_format;
  krb5_prompt_type * prompt_types;
  int udp_pref_limit;
  krb5_boolean use_conf_ktypes;
  struct plugin_dir_handle libkrb5_plugins;
  krb5_preauth_context preauth_context;
  struct ccselect_module_handle * * ccselect_handles;
  struct localauth_module_handle * * localauth_handles;
  struct hostrealm_module_handle * * hostrealm_handles;
  struct k5_tls_vtable_st * tls;
  struct errinfo err;
  char * err_fmt;
  struct _kdb_log_context * kdblog_context;
  krb5_boolean allow_weak_crypto;
  krb5_boolean allow_des3;
  krb5_boolean allow_rc4;
  krb5_boolean ignore_acceptor_hostname;
  krb5_boolean enforce_ok_as_delegate;
  enum dns_canonhost dns_canonicalize_hostname;
  krb5_trace_callback trace_callback;
  void * trace_callback_data;
  krb5_pre_send_fn kdc_send_hook;
  void * kdc_send_hook_data;
  krb5_post_recv_fn kdc_recv_hook;
  void * kdc_recv_hook_data;
  struct plugin_interface plugins[13];
  char * plugin_base_dir;
};

c_proto krb5_error_code k5_size_authdata_context(krb5_context kcontext, krb5_authdata_context context, size_t * sizep);

c_proto krb5_error_code k5_externalize_authdata_context(krb5_context kcontext, krb5_authdata_context context, krb5_octet * * buffer, size_t * lenremain);

c_proto krb5_error_code k5_internalize_authdata_context(krb5_context kcontext, krb5_authdata_context * ptr, krb5_octet * * buffer, size_t * lenremain);

c_proto krb5_error_code krb5_ser_pack_int32(krb5_int32 arg0, krb5_octet * * arg1, size_t * arg2);

c_proto krb5_error_code krb5_ser_unpack_int32(krb5_int32 * arg0, krb5_octet * * arg1, size_t * arg2);

c_proto krb5_error_code k5_ser_unpack_len(size_t * len_out, krb5_octet * * bufp, size_t * remainp);

c_proto krb5_error_code krb5_ser_pack_bytes(krb5_octet * arg0, size_t arg1, krb5_octet * * arg2, size_t * arg3);

c_fn static inline int data_eq(krb5_data d1, krb5_data d2) {
  return (d1.length == d2.length && (d1.length == 0 || !memcmp(d1.data, d2.data, d1.length)));
}

c_fn static inline int data_eq_string(krb5_data d, const char * s) {
  return (d.length == strlen(s) && (d.length == 0 || !memcmp(d.data, s, d.length)));
}

c_fn static inline krb5_data make_data(void * data, unsigned int len) {
  krb5_data d;
  d.magic = (-1760647422L);
  d.data = (char *)data;
  d.length = len;
  return d;
}

c_fn static inline krb5_data empty_data(void) {
  return make_data(((void *)0), 0);
}

c_fn static inline krb5_data string2data(char * str) {
  return make_data(str, strlen(str));
}

c_fn static inline krb5_error_code alloc_data(krb5_data * data, unsigned int len) {
  char * ptr = (char *)calloc((len > 0) ? len : 1, 1);
  if (ptr == ((void *)0))
    return 12;
  data->magic = (-1760647422L);
  data->data = ptr;
  data->length = len;
  return 0;
}

c_fn static inline int authdata_eq(krb5_authdata a1, krb5_authdata a2) {
  return (a1.ad_type == a2.ad_type && a1.length == a2.length && (a1.length == 0 || !memcmp(a1.contents, a2.contents, a1.length)));
}

c_fn static inline void * k5calloc(size_t nmemb, size_t size, krb5_error_code * code) {
  void * ptr;
  ptr = calloc(nmemb ? nmemb : 1, size ? size : 1);
  *code = (ptr == ((void *)0)) ? 12 : 0;
  return ptr;
}

c_fn static inline void * k5alloc(size_t size, krb5_error_code * code) {
  return k5calloc(1, size, code);
}

c_fn static inline void * k5memdup(const void * in, size_t len, krb5_error_code * code) {
  void * ptr = k5alloc(len, code);
  if (ptr != ((void *)0) && len > 0)
    memcpy(ptr, in, len);
  return ptr;
}

c_fn static inline void * k5memdup0(const void * in, size_t len, krb5_error_code * code) {
  void * ptr = k5alloc(len + 1, code);
  if (ptr != ((void *)0) && len > 0)
    memcpy(ptr, in, len);
  return ptr;
}

c_fn static inline void k5memcpy(void * dest, const void * src, size_t len) {
  if (len > 0)
    memcpy(dest, src, len);
}

c_fn static inline void k5memmove(void * dest, const void * src, size_t len) {
  if (len > 0)
    memmove(dest, src, len);
}

c_fn static inline time_t ts2tt(krb5_timestamp timestamp) {
  return (time_t)(uint32_t)timestamp;
}

c_fn static inline krb5_deltat ts_delta(krb5_timestamp a, krb5_timestamp b) {
  return (krb5_deltat)((uint32_t)a - (uint32_t)b);
}

c_fn static inline uint32_t ts_interval(krb5_timestamp start, krb5_timestamp end) {
  if ((uint32_t)start > (uint32_t)end)
    return 0;
  return (uint32_t)end - (uint32_t)start;
}

c_fn static inline krb5_timestamp ts_incr(krb5_timestamp ts, krb5_deltat delta) {
  return (krb5_timestamp)((uint32_t)ts + (uint32_t)delta);
}

c_fn static inline krb5_boolean ts_after(krb5_timestamp a, krb5_timestamp b) {
  return (uint32_t)a > (uint32_t)b;
}

c_fn static inline krb5_boolean ts_within(krb5_timestamp a, krb5_timestamp b, krb5_deltat d) {
  return !ts_after(a, ts_incr(b, d)) && !ts_after(b, ts_incr(a, d));
}

c_proto krb5_error_code krb5int_authdata_verify(krb5_context context, krb5_authdata_context arg1, krb5_flags usage, const krb5_auth_context * auth_context, const krb5_keyblock * key, const krb5_ap_req * ap_req);

c_global extern krb5plugin_authdata_client_ftable_v0 k5_mspac_ad_client_ftable;

c_global extern krb5plugin_authdata_client_ftable_v0 k5_authind_ad_client_ftable;

c_fwd struct k5_memrcache_st;

c_typedef struct k5_memrcache_st * k5_memrcache;

c_struct _krb5_auth_context {
  krb5_magic magic;
  krb5_address * remote_addr;
  krb5_address * remote_port;
  krb5_address * local_addr;
  krb5_address * local_port;
  krb5_key key;
  krb5_key send_subkey;
  krb5_key recv_subkey;
  krb5_int32 auth_context_flags;
  krb5_ui_4 remote_seq_number;
  krb5_ui_4 local_seq_number;
  krb5_authenticator * authentp;
  krb5_cksumtype req_cksumtype;
  krb5_cksumtype safe_cksumtype;
  krb5_data cstate;
  krb5_rcache rcache;
  k5_memrcache memrcache;
  krb5_enctype * permitted_etypes;
  krb5_mk_req_checksum_func checksum_func;
  void * checksum_func_data;
  krb5_enctype negotiated_etype;
  krb5_authdata_context ad_context;
};

c_proto krb5_error_code krb5int_copy_authdatum(krb5_context arg0, const krb5_authdata * arg1, krb5_authdata * * arg2);

c_global static const char * objdirs[2] = { "/usr/local/lib/krb5/plugins/authdata", ((void *)0) };

c_global static krb5plugin_authdata_client_ftable_v0 * authdata_systems[3] = { &k5_mspac_ad_client_ftable, &k5_authind_ad_client_ftable, ((void *)0) };

c_fn static inline int k5_ad_module_count(krb5plugin_authdata_client_ftable_v0 * table) {
  int i;
  if (table->ad_type_list == ((void *)0))
    return 0;
  for (i = 0; table->ad_type_list[i]; i++)
    ;
  return i;
}

c_fn static krb5_error_code k5_ad_init_modules(krb5_context kcontext, krb5_authdata_context context, krb5plugin_authdata_client_ftable_v0 * table, int * module_count) {
  int j;
  int k = *module_count;
  krb5_error_code code;
  void * plugin_context = ((void *)0);
  void * * rcpp = ((void *)0);
  if (table->ad_type_list == ((void *)0)) {
    return 2;
  }
  if (table->init == ((void *)0))
    return 38;
  code = (*table->init)(kcontext, &plugin_context);
  if (code != 0) {
    return code;
  }
  for (j = 0; table->ad_type_list[j] != 0; j++) {
    context->modules[k].ad_type = table->ad_type_list[j];
    context->modules[k].plugin_context = plugin_context;
    if (j == 0)
      context->modules[k].client_fini = table->fini;
    else
      context->modules[k].client_fini = ((void *)0);
    context->modules[k].ftable = table;
    context->modules[k].name = table->name;
    if (table->flags != ((void *)0)) {
      (*table->flags)(kcontext, plugin_context, context->modules[k].ad_type, &context->modules[k].flags);
    } else {
      context->modules[k].flags = 0;
    }
    context->modules[k].request_context = ((void *)0);
    if (j == 0) {
      context->modules[k].client_req_init = table->request_init;
      context->modules[k].client_req_fini = table->request_fini;
      rcpp = &context->modules[k].request_context;
      code = (*table->request_init)(kcontext, context, plugin_context, rcpp);
      if ((code != 0 && code != 12) && (context->modules[k].flags & 16))
        code = 0;
      if (code != 0)
        break;
    } else {
      context->modules[k].client_req_init = ((void *)0);
      context->modules[k].client_req_fini = ((void *)0);
    }
    context->modules[k].request_context_pp = rcpp;
    k++;
  }
  *module_count = k;
  return code;
}

c_fn static krb5_error_code k5_ad_size(krb5_context kcontext, krb5_authdata_context context, krb5_flags flags, size_t * sizep) {
  int i;
  krb5_error_code code = 0;
  *sizep += (sizeof(krb5_int32));
  for (i = 0; i < context->n_modules; i++) {
    struct _krb5_authdata_context_module * module = &context->modules[i];
    size_t size;
    if ((module->flags & flags) == 0)
      continue;
    if (!((module)->client_req_init != ((void *)0)))
      continue;
    if (module->ftable->size == ((void *)0))
      continue;
    ((void)(sizeof((__assert_single_arg(module->ftable->externalize != ((void *)0))))), __c_stmt_expr({ if (module->ftable->externalize != ((void *)0)) { } else __assert_fail("module->ftable->externalize != NULL", "authdata.c", 177, __PRETTY_FUNCTION__); }));
    size = (sizeof(krb5_int32)) + strlen(module->name);
    code = (*module->ftable->size)(kcontext, context, module->plugin_context, *(module->request_context_pp), &size);
    if (code != 0)
      break;
    *sizep += size;
  }
  return code;
}

c_fn static krb5_error_code k5_ad_externalize(krb5_context kcontext, krb5_authdata_context context, krb5_flags flags, krb5_octet * * buffer, size_t * lenremain) {
  int i;
  krb5_error_code code;
  krb5_int32 ad_count = 0;
  krb5_octet * bp;
  size_t remain;
  bp = *buffer;
  remain = *lenremain;
  code = krb5_ser_pack_int32(0, &bp, &remain);
  if (code != 0)
    return code;
  for (i = 0; i < context->n_modules; i++) {
    struct _krb5_authdata_context_module * module = &context->modules[i];
    size_t namelen;
    if ((module->flags & flags) == 0)
      continue;
    if (!((module)->client_req_init != ((void *)0)))
      continue;
    if (module->ftable->externalize == ((void *)0))
      continue;
    namelen = strlen(module->name);
    code = krb5_ser_pack_int32((krb5_int32)namelen, &bp, &remain);
    if (code != 0)
      break;
    code = krb5_ser_pack_bytes((krb5_octet *)module->name, namelen, &bp, &remain);
    if (code != 0)
      break;
    code = (*module->ftable->externalize)(kcontext, context, module->plugin_context, *(module->request_context_pp), &bp, &remain);
    if (code != 0)
      break;
    ad_count++;
  }
  if (code == 0) {
    krb5_ser_pack_int32(ad_count, buffer, lenremain);
    *buffer = bp;
    *lenremain = remain;
  }
  return code;
}

c_fn static struct _krb5_authdata_context_module * k5_ad_find_module(krb5_context kcontext, krb5_authdata_context context, krb5_flags flags, const krb5_data * name) {
  int i;
  struct _krb5_authdata_context_module * ret = ((void *)0);
  for (i = 0; i < context->n_modules; i++) {
    struct _krb5_authdata_context_module * module = &context->modules[i];
    if ((module->flags & flags) == 0)
      continue;
    if (!((module)->client_req_init != ((void *)0)))
      continue;
    if (!data_eq_string(*name, module->name))
      continue;
    ret = module;
    break;
  }
  return ret;
}

c_fn static krb5_error_code k5_ad_internalize(krb5_context kcontext, krb5_authdata_context context, krb5_flags flags, krb5_octet * * buffer, size_t * lenremain) {
  krb5_error_code code = 0;
  krb5_octet * bp;
  size_t remain;
  size_t count;
  size_t i;
  bp = *buffer;
  remain = *lenremain;
  code = k5_ser_unpack_len(&count, &bp, &remain);
  if (code != 0)
    return code;
  for (i = 0; i < count; i++) {
    struct _krb5_authdata_context_module * module;
    size_t namelen;
    krb5_data name;
    code = k5_ser_unpack_len(&namelen, &bp, &remain);
    if (code != 0)
      break;
    name.length = namelen;
    name.data = (char *)bp;
    module = k5_ad_find_module(kcontext, context, flags, &name);
    if (module == ((void *)0) || module->ftable->internalize == ((void *)0)) {
      code = 22;
      break;
    }
    bp += namelen;
    remain -= namelen;
    code = (*module->ftable->internalize)(kcontext, context, module->plugin_context, *(module->request_context_pp), &bp, &remain);
    if (code != 0)
      break;
  }
  if (code == 0) {
    *buffer = bp;
    *lenremain = remain;
  }
  return code;
}

c_fn krb5_error_code krb5_authdata_context_init(krb5_context kcontext, krb5_authdata_context * pcontext) {
  int n_modules;
  int n_tables;
  int i;
  int k;
  void * * tables = ((void *)0);
  krb5plugin_authdata_client_ftable_v0 * table;
  krb5_authdata_context context = ((void *)0);
  int internal_count = 0;
  struct plugin_dir_handle plugins;
  krb5_error_code code;
  *pcontext = ((void *)0);
  memset(&plugins, 0, (sizeof((plugins))));
  n_modules = 0;
  for (n_tables = 0; authdata_systems[n_tables] != ((void *)0); n_tables++) {
    n_modules += k5_ad_module_count(authdata_systems[n_tables]);
  }
  internal_count = n_tables;
  if (((&plugins)->files != ((void *)0)) == 0 && krb5int_open_plugin_dirs(objdirs, ((void *)0), &plugins, &kcontext->err) == 0 && krb5int_get_plugin_dir_data(&plugins, "authdata_client_0", &tables, &kcontext->err) == 0 && tables != ((void *)0)) {
    for (; tables[n_tables - internal_count] != ((void *)0); n_tables++) {
      table = tables[n_tables - internal_count];
      n_modules += k5_ad_module_count(table);
    }
  }
  context = calloc(1, (sizeof((*context))));
  if (context == ((void *)0)) {
    code = 12;
    goto cleanup;
  }
  context->magic = (-1760647364L);
  context->modules = calloc(n_modules, (sizeof((context->modules[0]))));
  if (context->modules == ((void *)0)) {
    code = 12;
    goto cleanup;
  }
  context->n_modules = n_modules;
  for (i = 0, k = 0, code = 0; i < n_tables - internal_count; i++) {
    code = k5_ad_init_modules(kcontext, context, tables[i], &k);
    if (code != 0)
      goto cleanup;
  }
  for (i = 0; i < internal_count; i++) {
    code = k5_ad_init_modules(kcontext, context, authdata_systems[i], &k);
    if (code != 0)
      goto cleanup;
  }
  context->plugins = plugins;
  cleanup:
  if (tables != ((void *)0))
    krb5int_free_plugin_dir_data(tables);
  if (code != 0) {
    krb5int_close_plugin_dirs(&plugins);
    krb5_authdata_context_free(kcontext, context);
  } else {
    *pcontext = context;
  }
  return code;
}

c_fn void krb5_authdata_context_free(krb5_context kcontext, krb5_authdata_context context) {
  int i;
  if (context == ((void *)0))
    return;
  for (i = 0; i < context->n_modules; i++) {
    struct _krb5_authdata_context_module * module = &context->modules[i];
    if (module->client_req_fini != ((void *)0) && module->request_context != ((void *)0))
      (*module->client_req_fini)(kcontext, context, module->plugin_context, module->request_context);
    if (module->client_fini != ((void *)0))
      (*module->client_fini)(kcontext, module->plugin_context);
    memset(module, 0, (sizeof((*module))));
  }
  if (context->modules != ((void *)0)) {
    free(context->modules);
    context->modules = ((void *)0);
  }
  krb5int_close_plugin_dirs(&context->plugins);
  zapfree(context, (sizeof((*context))));
}

c_fn krb5_error_code krb5_authdata_import_attributes(krb5_context kcontext, krb5_authdata_context context, krb5_flags usage, const krb5_data * attrs) {
  krb5_octet * bp;
  size_t remain;
  bp = (krb5_octet *)attrs->data;
  remain = attrs->length;
  return k5_ad_internalize(kcontext, context, usage, &bp, &remain);
}

c_fn static krb5_error_code k5_get_kdc_issued_authdata(krb5_context kcontext, const krb5_ap_req * ap_req, krb5_principal * kdc_issuer, krb5_authdata * * * kdc_issued_authdata) {
  krb5_error_code code;
  krb5_authdata * * authdata;
  krb5_authdata * * ticket_authdata;
  *kdc_issuer = ((void *)0);
  *kdc_issued_authdata = ((void *)0);
  ticket_authdata = ap_req->ticket->enc_part2->authorization_data;
  code = krb5_find_authdata(kcontext, ticket_authdata, ((void *)0), 4, &authdata);
  if (code != 0 || authdata == ((void *)0))
    return code;
  code = krb5_verify_authdata_kdc_issued(kcontext, ap_req->ticket->enc_part2->session, authdata[0], kdc_issuer, kdc_issued_authdata);
  if (code == (-1765328353L) || code == (-1765328334L) || code == (-1765328196L) || code == (-1765328194L))
    code = 0;
  krb5_free_authdata(kcontext, authdata);
  return code;
}

c_fn static krb5_error_code extract_cammacs(krb5_context kcontext, krb5_authdata * * cammacs, const krb5_keyblock * key, krb5_authdata * * * ad_out) {
  krb5_error_code ret = 0;
  krb5_authdata * * list = ((void *)0);
  krb5_authdata * * elements = ((void *)0);
  krb5_authdata * * new_list;
  size_t i;
  size_t n_elements;
  size_t count = 0;
  *ad_out = ((void *)0);
  for (i = 0; cammacs != ((void *)0) && cammacs[i] != ((void *)0); i++) {
    ret = k5_unwrap_cammac_svc(kcontext, cammacs[i], key, &elements);
    if (ret && ret != (-1765328353L))
      goto cleanup;
    ret = 0;
    if (elements == ((void *)0))
      continue;
    for (n_elements = 0; elements[n_elements] != ((void *)0); n_elements++)
      ;
    new_list = realloc(list, (count + n_elements + 1) * (sizeof((*list))));
    if (new_list == ((void *)0)) {
      ret = 12;
      goto cleanup;
    }
    list = new_list;
    memcpy(list + count, elements, n_elements * (sizeof((*list))));
    count += n_elements;
    list[count] = ((void *)0);
    free(elements);
    elements = ((void *)0);
  }
  *ad_out = list;
  list = ((void *)0);
  cleanup:
  krb5_free_authdata(kcontext, list);
  krb5_free_authdata(kcontext, elements);
  return ret;
}

c_fn static krb5_error_code get_cammac_authdata(krb5_context kcontext, const krb5_ap_req * ap_req, const krb5_keyblock * key, krb5_authdata * * * elems_out) {
  krb5_error_code ret = 0;
  krb5_authdata * * ticket_authdata;
  krb5_authdata * * cammacs;
  krb5_authdata * * elements;
  *elems_out = ((void *)0);
  ticket_authdata = ap_req->ticket->enc_part2->authorization_data;
  ret = krb5_find_authdata(kcontext, ticket_authdata, ((void *)0), 96, &cammacs);
  if (ret || cammacs == ((void *)0))
    return ret;
  ret = extract_cammacs(kcontext, cammacs, key, &elements);
  if (!ret)
    *elems_out = elements;
  krb5_free_authdata(kcontext, cammacs);
  return ret;
}

c_fn krb5_error_code krb5int_authdata_verify(krb5_context kcontext, krb5_authdata_context context, krb5_flags usage, const krb5_auth_context * auth_context, const krb5_keyblock * key, const krb5_ap_req * ap_req) {
  int i;
  krb5_error_code code = 0;
  krb5_authdata * * authen_authdata;
  krb5_authdata * * ticket_authdata;
  krb5_principal kdc_issuer = ((void *)0);
  krb5_authdata * * kdc_issued_authdata = ((void *)0);
  krb5_authdata * * cammac_authdata = ((void *)0);
  authen_authdata = (*auth_context)->authentp->authorization_data;
  ticket_authdata = ap_req->ticket->enc_part2->authorization_data;
  code = k5_get_kdc_issued_authdata(kcontext, ap_req, &kdc_issuer, &kdc_issued_authdata);
  if (code)
    goto cleanup;
  code = get_cammac_authdata(kcontext, ap_req, key, &cammac_authdata);
  if (code)
    goto cleanup;
  for (i = 0; i < context->n_modules; i++) {
    struct _krb5_authdata_context_module * module = &context->modules[i];
    krb5_authdata * * authdata = ((void *)0);
    krb5_boolean kdc_issued_flag = 0;
    if ((module->flags & usage) == 0)
      continue;
    if (module->ftable->import_authdata == ((void *)0))
      continue;
    if (kdc_issued_authdata != ((void *)0) && (module->flags & 8)) {
      code = krb5_find_authdata(kcontext, kdc_issued_authdata, ((void *)0), module->ad_type, &authdata);
      if (code != 0)
        break;
      kdc_issued_flag = 1;
    }
    if (cammac_authdata != ((void *)0) && (module->flags & 32)) {
      code = krb5_find_authdata(kcontext, cammac_authdata, ((void *)0), module->ad_type, &authdata);
      if (code)
        break;
      kdc_issued_flag = 1;
    }
    if (authdata == ((void *)0)) {
      krb5_boolean ticket_usage = 0;
      krb5_boolean authen_usage = 0;
      if (module->flags & (1 | 2))
        ticket_usage = 1;
      if (module->flags & 4)
        authen_usage = 1;
      code = krb5_find_authdata(kcontext, ticket_usage ? ticket_authdata : ((void *)0), authen_usage ? authen_authdata : ((void *)0), module->ad_type, &authdata);
      if (code != 0)
        break;
    }
    if (authdata == ((void *)0)) {
      if (!(module->flags & 64))
        continue;
    } else {
      ((void)(sizeof((__assert_single_arg(authdata[0] != ((void *)0))))), __c_stmt_expr({ if (authdata[0] != ((void *)0)) { } else __assert_fail("authdata[0] != NULL", "authdata.c", 691, __PRETTY_FUNCTION__); }));
    }
    code = (*module->ftable->import_authdata)(kcontext, context, module->plugin_context, *(module->request_context_pp), authdata, kdc_issued_flag, kdc_issuer);
    if (code == 0 && module->ftable->verify != ((void *)0)) {
      code = (*module->ftable->verify)(kcontext, context, module->plugin_context, *(module->request_context_pp), auth_context, key, ap_req);
    }
    if (code != 0 && (module->flags & 16))
      code = 0;
    krb5_free_authdata(kcontext, authdata);
    if (code != 0)
      break;
  }
  cleanup:
  krb5_free_principal(kcontext, kdc_issuer);
  krb5_free_authdata(kcontext, kdc_issued_authdata);
  krb5_free_authdata(kcontext, cammac_authdata);
  return code;
}

c_fn static krb5_error_code k5_merge_data_list(krb5_data * * dst, krb5_data * src, size_t * len) {
  size_t i;
  krb5_data * d;
  if (src == ((void *)0))
    return 0;
  for (i = 0; src[i].data != ((void *)0); i++)
    ;
  d = realloc(*dst, (*len + i + 1) * (sizeof(krb5_data)));
  if (d == ((void *)0))
    return 12;
  memcpy(&d[*len], src, i * (sizeof(krb5_data)));
  *len += i;
  d[*len].data = ((void *)0);
  d[*len].length = 0;
  *dst = d;
  return 0;
}

c_fn krb5_error_code krb5_authdata_get_attribute_types(krb5_context kcontext, krb5_authdata_context context, krb5_data * * out_attrs) {
  int i;
  krb5_error_code code = 0;
  krb5_data * attrs = ((void *)0);
  size_t attrs_len = 0;
  for (i = 0; i < context->n_modules; i++) {
    struct _krb5_authdata_context_module * module = &context->modules[i];
    krb5_data * attrs2 = ((void *)0);
    if (module->ftable->get_attribute_types == ((void *)0))
      continue;
    if ((*module->ftable->get_attribute_types)(kcontext, context, module->plugin_context, *(module->request_context_pp), &attrs2))
      continue;
    code = k5_merge_data_list(&attrs, attrs2, &attrs_len);
    if (code != 0) {
      krb5int_free_data_list(kcontext, attrs2);
      break;
    }
    if (attrs2 != ((void *)0))
      free(attrs2);
  }
  if (code != 0) {
    krb5int_free_data_list(kcontext, attrs);
    attrs = ((void *)0);
  }
  *out_attrs = attrs;
  return code;
}

c_fn krb5_error_code krb5_authdata_get_attribute(krb5_context kcontext, krb5_authdata_context context, const krb5_data * attribute, krb5_boolean * authenticated, krb5_boolean * complete, krb5_data * value, krb5_data * display_value, int * more) {
  int i;
  krb5_error_code code = 2;
  *authenticated = 0;
  *complete = 0;
  value->data = ((void *)0);
  value->length = 0;
  display_value->data = ((void *)0);
  display_value->length = 0;
  for (i = 0; i < context->n_modules; i++) {
    struct _krb5_authdata_context_module * module = &context->modules[i];
    if (module->ftable->get_attribute == ((void *)0))
      continue;
    code = (*module->ftable->get_attribute)(kcontext, context, module->plugin_context, *(module->request_context_pp), attribute, authenticated, complete, value, display_value, more);
    if (code == 0)
      break;
  }
  if (code != 0)
    *more = 0;
  return code;
}

c_fn krb5_error_code krb5_authdata_set_attribute(krb5_context kcontext, krb5_authdata_context context, krb5_boolean complete, const krb5_data * attribute, const krb5_data * value) {
  int i;
  krb5_error_code code = 0;
  int found = 0;
  for (i = 0; i < context->n_modules; i++) {
    struct _krb5_authdata_context_module * module = &context->modules[i];
    if (module->ftable->set_attribute == ((void *)0))
      continue;
    code = (*module->ftable->set_attribute)(kcontext, context, module->plugin_context, *(module->request_context_pp), complete, attribute, value);
    if (code == 2)
      code = 0;
    else
      if (code == 0)
        found++;
      else
        break;
  }
  if (code == 0 && found == 0)
    code = 2;
  return code;
}

c_fn krb5_error_code krb5_authdata_delete_attribute(krb5_context kcontext, krb5_authdata_context context, const krb5_data * attribute) {
  int i;
  krb5_error_code code = 2;
  int found = 0;
  for (i = 0; i < context->n_modules; i++) {
    struct _krb5_authdata_context_module * module = &context->modules[i];
    if (module->ftable->delete_attribute == ((void *)0))
      continue;
    code = (*module->ftable->delete_attribute)(kcontext, context, module->plugin_context, *(module->request_context_pp), attribute);
    if (code == 2)
      code = 0;
    else
      if (code == 0)
        found++;
      else
        break;
  }
  if (code == 0 && found == 0)
    code = 2;
  return code;
}

c_fn krb5_error_code krb5_authdata_export_attributes(krb5_context kcontext, krb5_authdata_context context, krb5_flags flags, krb5_data * * attrsp) {
  krb5_error_code code;
  size_t required = 0;
  krb5_octet * bp;
  size_t remain;
  krb5_data * attrs;
  code = k5_ad_size(kcontext, context, 47, &required);
  if (code != 0)
    return code;
  attrs = malloc((sizeof((*attrs))));
  if (attrs == ((void *)0))
    return 12;
  attrs->magic = (-1760647422L);
  attrs->length = 0;
  attrs->data = malloc(required);
  if (attrs->data == ((void *)0)) {
    free(attrs);
    return 12;
  }
  bp = (krb5_octet *)attrs->data;
  remain = required;
  code = k5_ad_externalize(kcontext, context, 47, &bp, &remain);
  if (code != 0) {
    krb5_free_data(kcontext, attrs);
    return code;
  }
  attrs->length = (bp - (krb5_octet *)attrs->data);
  *attrsp = attrs;
  return 0;
}

c_fn krb5_error_code krb5_authdata_export_internal(krb5_context kcontext, krb5_authdata_context context, krb5_boolean restrict_authenticated, const char * module_name, void * * ptr) {
  krb5_error_code code;
  krb5_data name;
  struct _krb5_authdata_context_module * module;
  *ptr = ((void *)0);
  name = make_data((char *)module_name, strlen(module_name));
  module = k5_ad_find_module(kcontext, context, 47, &name);
  if (module == ((void *)0))
    return 2;
  if (module->ftable->export_internal == ((void *)0))
    return 2;
  code = (*module->ftable->export_internal)(kcontext, context, module->plugin_context, *(module->request_context_pp), restrict_authenticated, ptr);
  return code;
}

c_fn krb5_error_code krb5_authdata_free_internal(krb5_context kcontext, krb5_authdata_context context, const char * module_name, void * ptr) {
  krb5_data name;
  struct _krb5_authdata_context_module * module;
  name = make_data((char *)module_name, strlen(module_name));
  module = k5_ad_find_module(kcontext, context, 47, &name);
  if (module == ((void *)0))
    return 2;
  if (module->ftable->free_internal == ((void *)0))
    return 2;
  (*module->ftable->free_internal)(kcontext, context, module->plugin_context, *(module->request_context_pp), ptr);
  return 0;
}

c_fn static krb5_error_code k5_copy_ad_module_data(krb5_context kcontext, krb5_authdata_context context, struct _krb5_authdata_context_module * src_module, krb5_authdata_context dst) {
  int i;
  krb5_error_code code;
  struct _krb5_authdata_context_module * dst_module = ((void *)0);
  for (i = 0; i < dst->n_modules; i++) {
    struct _krb5_authdata_context_module * module = &dst->modules[i];
    if (module->ftable == src_module->ftable) {
      dst_module = module;
      break;
    }
  }
  if (dst_module == ((void *)0))
    return 2;
  if (!((dst_module)->client_req_init != ((void *)0)))
    return 0;
  ((void)(sizeof((__assert_single_arg(strcmp(dst_module->name, src_module->name) == 0)))), __c_stmt_expr({ if (strcmp(dst_module->name, src_module->name) == 0) { } else __assert_fail("strcmp(dst_module->name, src_module->name) == 0", "authdata.c", 1049, __PRETTY_FUNCTION__); }));
  if (src_module->ftable->copy == ((void *)0)) {
    size_t size = 0;
    size_t remain;
    krb5_octet * contents;
    krb5_octet * bp;
    ((void)(sizeof((__assert_single_arg(src_module->ftable->size != ((void *)0))))), __c_stmt_expr({ if (src_module->ftable->size != ((void *)0)) { } else __assert_fail("src_module->ftable->size != NULL", "authdata.c", 1056, __PRETTY_FUNCTION__); }));
    ((void)(sizeof((__assert_single_arg(src_module->ftable->externalize != ((void *)0))))), __c_stmt_expr({ if (src_module->ftable->externalize != ((void *)0)) { } else __assert_fail("src_module->ftable->externalize != NULL", "authdata.c", 1057, __PRETTY_FUNCTION__); }));
    ((void)(sizeof((__assert_single_arg(dst_module->ftable->internalize != ((void *)0))))), __c_stmt_expr({ if (dst_module->ftable->internalize != ((void *)0)) { } else __assert_fail("dst_module->ftable->internalize != NULL", "authdata.c", 1058, __PRETTY_FUNCTION__); }));
    code = (*src_module->ftable->size)(kcontext, context, src_module->plugin_context, src_module->request_context, &size);
    if (code != 0)
      return code;
    contents = malloc(size);
    if (contents == ((void *)0))
      return 12;
    bp = contents;
    remain = size;
    code = (*src_module->ftable->externalize)(kcontext, context, src_module->plugin_context, *(src_module->request_context_pp), &bp, &remain);
    if (code != 0) {
      free(contents);
      return code;
    }
    remain = (bp - contents);
    bp = contents;
    code = (*dst_module->ftable->internalize)(kcontext, context, dst_module->plugin_context, *(dst_module->request_context_pp), &bp, &remain);
    if (code != 0) {
      free(contents);
      return code;
    }
    free(contents);
  } else {
    ((void)(sizeof((__assert_single_arg(src_module->request_context_pp == &src_module->request_context)))), __c_stmt_expr({ if (src_module->request_context_pp == &src_module->request_context) { } else __assert_fail("src_module->request_context_pp == &src_module->request_context", "authdata.c", 1102, __PRETTY_FUNCTION__); }));
    ((void)(sizeof((__assert_single_arg(dst_module->request_context_pp == &dst_module->request_context)))), __c_stmt_expr({ if (dst_module->request_context_pp == &dst_module->request_context) { } else __assert_fail("dst_module->request_context_pp == &dst_module->request_context", "authdata.c", 1103, __PRETTY_FUNCTION__); }));
    code = (*src_module->ftable->copy)(kcontext, context, src_module->plugin_context, src_module->request_context, dst_module->plugin_context, dst_module->request_context);
  }
  return code;
}

c_fn krb5_error_code krb5_authdata_context_copy(krb5_context kcontext, krb5_authdata_context src, krb5_authdata_context * pdst) {
  int i;
  krb5_error_code code;
  krb5_authdata_context dst;
  code = krb5_authdata_context_init(kcontext, &dst);
  if (code != 0)
    return code;
  for (i = 0; i < src->n_modules; i++) {
    struct _krb5_authdata_context_module * module = &src->modules[i];
    code = k5_copy_ad_module_data(kcontext, src, module, dst);
    if (code != 0)
      break;
  }
  if (code != 0) {
    krb5_authdata_context_free(kcontext, dst);
    return code;
  }
  *pdst = dst;
  return 0;
}

c_fn krb5_error_code k5_size_authdata_context(krb5_context kcontext, krb5_authdata_context context, size_t * sizep) {
  krb5_error_code code;
  code = k5_ad_size(kcontext, context, 47, sizep);
  if (code != 0)
    return code;
  *sizep += 2 * (sizeof(krb5_int32));
  return 0;
}

c_fn krb5_error_code k5_externalize_authdata_context(krb5_context kcontext, krb5_authdata_context context, krb5_octet * * buffer, size_t * lenremain) {
  krb5_error_code code;
  krb5_octet * bp;
  size_t remain;
  bp = *buffer;
  remain = *lenremain;
  code = krb5_ser_pack_int32((-1760647364L), &bp, &remain);
  if (code != 0)
    return code;
  code = k5_ad_externalize(kcontext, context, 47, &bp, &remain);
  if (code != 0)
    return code;
  code = krb5_ser_pack_int32((-1760647364L), &bp, &remain);
  if (code != 0)
    return code;
  *buffer = bp;
  *lenremain = remain;
  return 0;
}

c_fn krb5_error_code k5_internalize_authdata_context(krb5_context kcontext, krb5_authdata_context * ptr, krb5_octet * * buffer, size_t * lenremain) {
  krb5_error_code code;
  krb5_authdata_context context;
  krb5_int32 ibuf;
  krb5_octet * bp;
  size_t remain;
  bp = *buffer;
  remain = *lenremain;
  code = krb5_ser_unpack_int32(&ibuf, &bp, &remain);
  if (code != 0)
    return code;
  if (ibuf != (-1760647364L))
    return 22;
  code = krb5_authdata_context_init(kcontext, &context);
  if (code != 0)
    return code;
  code = k5_ad_internalize(kcontext, context, 47, &bp, &remain);
  if (code != 0) {
    krb5_authdata_context_free(kcontext, context);
    return code;
  }
  code = krb5_ser_unpack_int32(&ibuf, &bp, &remain);
  if (code != 0) {
    krb5_authdata_context_free(kcontext, context);
    return code;
  }
  if (ibuf != (-1760647364L)) {
    krb5_authdata_context_free(kcontext, context);
    return 22;
  }
  *buffer = bp;
  *lenremain = remain;
  *ptr = context;
  return 0;
}

c_fn krb5_error_code krb5int_copy_authdatum(krb5_context context, const krb5_authdata * inad, krb5_authdata * * outad) {
  krb5_authdata * tmpad;
  if (!(tmpad = (krb5_authdata *)malloc((sizeof((*tmpad))))))
    return 12;
  *tmpad = *inad;
  if (!(tmpad->contents = (krb5_octet *)malloc(inad->length))) {
    free(tmpad);
    return 12;
  }
  memcpy(tmpad->contents, inad->contents, inad->length);
  *outad = tmpad;
  return 0;
}

c_fn void krb5_free_authdata(krb5_context context, krb5_authdata * * val) {
  krb5_authdata * * temp;
  if (val == ((void *)0))
    return;
  for (temp = val; *temp; temp++) {
    free((*temp)->contents);
    free(*temp);
  }
  free(val);
}

c_tu_end sourceTU

end Krb5.LibKrb5Krb.Authdata
