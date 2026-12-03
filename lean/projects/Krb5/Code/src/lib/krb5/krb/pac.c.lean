import C99.DSL

set_option maxRecDepth 2000000
set_option maxHeartbeats 0

namespace Krb5.LibKrb5Krb.Pac

open C99

c_tu_begin sourceTU "src/lib/krb5/krb/pac.c"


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

c_pp "extern int strncasecmp(const char *, const char *, size_t) __attribute__((nothrow, pure, nonnull(1, 2)));"
c_proto extern int strncasecmp(const char * __s1, const char * __s2, size_t __n);

c_pp "extern void explicit_bzero(void *, size_t) __attribute__((nothrow, nonnull(1)));"
c_proto extern void explicit_bzero(void * __s, size_t __n);

c_pp "extern int * __errno_location(void) __attribute__((nothrow, const));"
c_proto extern int * __errno_location(void);

c_typedef __uint8_t uint8_t;

c_typedef __uint16_t uint16_t;

c_typedef __uint32_t uint32_t;

c_typedef __uint64_t uint64_t;

c_pp "extern unsigned long strtoul(const char *restrict, char **restrict, int) __attribute__((nothrow, nonnull(1)));"
c_proto extern unsigned long strtoul(const char * __nptr, char * * __endptr, int __base);

c_pp "extern unsigned long strtoul(const char *restrict, char **restrict, int) __asm__(\"__isoc23_strtoul\") __attribute__((nonnull(1), nothrow, nonnull(1)));"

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

c_pp "extern int asprintf(char **restrict, const char *restrict, ...) __attribute__((nothrow));"
c_proto extern int asprintf(char * * __ptr, const char * __fmt, ...);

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

c_typedef krb5_int32 krb5_keyusage;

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

c_proto krb5_error_code krb5_c_verify_checksum(krb5_context context, const krb5_keyblock * key, krb5_keyusage usage, const krb5_data * data, const krb5_checksum * cksum, krb5_boolean * valid);

c_proto krb5_error_code krb5_c_checksum_length(krb5_context context, krb5_cksumtype cksumtype, size_t * length);

c_proto krb5_boolean krb5_c_is_keyed_cksum(krb5_cksumtype ctype);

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

c_struct _krb5_ap_req {
  krb5_magic magic;
  krb5_flags ap_options;
  krb5_ticket * ticket;
  krb5_enc_data authenticator;
};

c_typedef struct _krb5_ap_req krb5_ap_req;

c_proto krb5_error_code krb5_unparse_name_flags(krb5_context context, krb5_const_principal principal, int flags, char * * name);

c_proto void krb5_free_authdata(krb5_context context, krb5_authdata * * val);

c_proto void krb5_free_data(krb5_context context, krb5_data * val);

c_proto void krb5_free_unparsed_name(krb5_context context, char * val);

c_typedef krb5_int32 krb5_prompt_type;

c_proto krb5_error_code krb5_decode_authdata_container(krb5_context context, krb5_authdatatype type, const krb5_authdata * container, krb5_authdata * * * authdata);

c_proto krb5_error_code krb5_encode_authdata_container(krb5_context context, krb5_authdatatype type, krb5_authdata *const * authdata, krb5_authdata * * * container);

c_fwd struct krb5_pac_data;

c_typedef struct krb5_pac_data * krb5_pac;

c_proto krb5_error_code krb5_pac_add_buffer(krb5_context context, krb5_pac pac, krb5_ui_4 type, const krb5_data * data);

c_proto void krb5_pac_free(krb5_context context, krb5_pac pac);

c_proto krb5_error_code krb5_pac_get_buffer(krb5_context context, krb5_pac pac, krb5_ui_4 type, krb5_data * data);

c_proto krb5_error_code krb5_pac_get_types(krb5_context context, krb5_pac pac, size_t * len, krb5_ui_4 * * types);

c_proto krb5_error_code krb5_pac_init(krb5_context context, krb5_pac * pac);

c_proto krb5_error_code krb5_pac_parse(krb5_context context, const void * ptr, size_t len, krb5_pac * pac);

c_proto krb5_error_code krb5_pac_verify(krb5_context context, const krb5_pac pac, krb5_timestamp authtime, krb5_const_principal principal, const krb5_keyblock * server, const krb5_keyblock * privsvr);

c_proto krb5_error_code krb5_pac_verify_ext(krb5_context context, const krb5_pac pac, krb5_timestamp authtime, krb5_const_principal principal, const krb5_keyblock * server, const krb5_keyblock * privsvr, krb5_boolean with_realm);

c_proto krb5_error_code krb5_kdc_verify_ticket(krb5_context context, const krb5_enc_tkt_part * enc_tkt, krb5_const_principal server_princ, const krb5_keyblock * server, const krb5_keyblock * privsvr, krb5_pac * pac_out);

c_proto krb5_error_code krb5_pac_get_client_info(krb5_context context, const krb5_pac pac, krb5_timestamp * authtime_out, char * * princname_out);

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

c_proto void krb5int_trace(krb5_context context, const char * fmt, ...);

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

c_proto krb5_error_code krb5int_copy_data_contents(krb5_context arg0, const krb5_data * arg1, krb5_data * arg2);

c_fwd struct plugin_file_handle;

c_struct plugin_dir_handle {
  struct plugin_file_handle * * files;
};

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

c_proto krb5_error_code encode_krb5_enc_tkt_part(const krb5_enc_tkt_part * rep, krb5_data * * code);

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

c_proto krb5_boolean k5_pac_should_have_ticket_signature(krb5_const_principal sprinc);

c_proto int k5_utf16le_to_utf8(const uint8_t * utf16bytes, size_t nbytes, char * * utf8_out);

c_struct k5_pac_buffer {
  uint32_t type;
  uint32_t size;
  uint64_t offset;
};

c_struct krb5_pac_data {
  krb5_data data;
  krb5_boolean verified;
  uint32_t nbuffers;
  uint32_t version;
  struct k5_pac_buffer * buffers;
};

c_global extern krb5plugin_authdata_client_ftable_v0 k5_mspac_ad_client_ftable;

c_proto krb5_error_code k5_pac_locate_buffer(krb5_context context, const krb5_pac pac, krb5_ui_4 type, krb5_data * data);

c_proto krb5_error_code k5_pac_validate_client(krb5_context context, const krb5_pac pac, krb5_timestamp authtime, krb5_const_principal principal, krb5_boolean with_realm);

c_proto krb5_error_code k5_pac_add_buffer(krb5_context context, krb5_pac pac, krb5_ui_4 type, const krb5_data * data, krb5_boolean zerofill, krb5_data * out_data);

c_proto krb5_error_code k5_seconds_since_1970_to_time(krb5_timestamp elapsedSeconds, uint64_t * ntTime);

c_struct k5input {
  const unsigned char * ptr;
  size_t len;
  int32_t status;
};

c_fn static inline void k5_input_init(struct k5input * in, const void * ptr, size_t len) {
  in->ptr = ptr;
  in->len = len;
  in->status = 0;
}

c_fn static inline void k5_input_set_status(struct k5input * in, int32_t status) {
  if (!in->status)
    in->status = status;
}

c_fn static inline const unsigned char * k5_input_get_bytes(struct k5input * in, size_t len) {
  if (in->len < len)
    k5_input_set_status(in, 22);
  if (in->status)
    return ((void *)0);
  in->len -= len;
  in->ptr += len;
  return in->ptr - len;
}

c_fn static inline unsigned char k5_input_get_byte(struct k5input * in) {
  const unsigned char * ptr = k5_input_get_bytes(in, 1);
  return (ptr == ((void *)0)) ? '\x00' : *ptr;
}

c_fn static inline uint16_t k5_input_get_uint16_be(struct k5input * in) {
  const unsigned char * ptr = k5_input_get_bytes(in, 2);
  return (ptr == ((void *)0)) ? 0 : load_16_be(ptr);
}

c_fn static inline uint16_t k5_input_get_uint16_le(struct k5input * in) {
  const unsigned char * ptr = k5_input_get_bytes(in, 2);
  return (ptr == ((void *)0)) ? 0 : load_16_le(ptr);
}

c_fn static inline uint16_t k5_input_get_uint16_n(struct k5input * in) {
  const unsigned char * ptr = k5_input_get_bytes(in, 2);
  return (ptr == ((void *)0)) ? 0 : load_16_n(ptr);
}

c_fn static inline uint32_t k5_input_get_uint32_be(struct k5input * in) {
  const unsigned char * ptr = k5_input_get_bytes(in, 4);
  return (ptr == ((void *)0)) ? 0 : load_32_be(ptr);
}

c_fn static inline uint32_t k5_input_get_uint32_le(struct k5input * in) {
  const unsigned char * ptr = k5_input_get_bytes(in, 4);
  return (ptr == ((void *)0)) ? 0 : load_32_le(ptr);
}

c_fn static inline uint32_t k5_input_get_uint32_n(struct k5input * in) {
  const unsigned char * ptr = k5_input_get_bytes(in, 4);
  return (ptr == ((void *)0)) ? 0 : load_32_n(ptr);
}

c_fn static inline uint64_t k5_input_get_uint64_be(struct k5input * in) {
  const unsigned char * ptr = k5_input_get_bytes(in, 8);
  return (ptr == ((void *)0)) ? 0 : load_64_be(ptr);
}

c_fn static inline uint64_t k5_input_get_uint64_le(struct k5input * in) {
  const unsigned char * ptr = k5_input_get_bytes(in, 8);
  return (ptr == ((void *)0)) ? 0 : load_64_le(ptr);
}

c_fn krb5_error_code k5_pac_add_buffer(krb5_context context, krb5_pac pac, uint32_t type, const krb5_data * data, krb5_boolean zerofill, krb5_data * data_out) {
  struct k5_pac_buffer * nbufs;
  size_t header_len;
  size_t i;
  size_t lead_pad = 0;
  size_t pad = 0;
  char * ndata;
  char * bufdata;
  if (zerofill && data->data != ((void *)0))
    return 22;
  if (!zerofill && data->length > 0 && data->data == ((void *)0))
    return 22;
  if (k5_pac_locate_buffer(context, pac, type, ((void *)0)) == 0)
    return 17;
  if (pac->nbuffers >= 4096)
    return 34;
  nbufs = realloc(pac->buffers, (pac->nbuffers + 1) * (sizeof((*pac->buffers))));
  if (nbufs == ((void *)0))
    return 12;
  pac->buffers = nbufs;
  header_len = 8U + pac->nbuffers * 16;
  if (pac->data.length % 8)
    lead_pad = 8 - (pac->data.length % 8);
  if (data->length % 8)
    pad = 8 - (data->length % 8);
  ndata = realloc(pac->data.data, pac->data.length + 16 + lead_pad + data->length + pad);
  if (ndata == ((void *)0))
    return 12;
  pac->data.data = ndata;
  for (i = 0; i < pac->nbuffers; i++)
    pac->buffers[i].offset += 16;
  memmove(pac->data.data + header_len + 16, pac->data.data + header_len, pac->data.length - header_len);
  memset(pac->data.data + header_len, 0, 16);
  if (lead_pad > 0)
    memset(pac->data.data + pac->data.length + 16, 0, lead_pad);
  pac->buffers[i].type = type;
  pac->buffers[i].size = data->length;
  pac->buffers[i].offset = pac->data.length + 16 + lead_pad;
  ((void)(sizeof((__assert_single_arg((pac->buffers[i].offset % 8) == 0)))), __c_stmt_expr({ if ((pac->buffers[i].offset % 8) == 0) { } else __assert_fail("(pac->buffers[i].offset % PAC_ALIGNMENT) == 0", "pac.c", 95, __PRETTY_FUNCTION__); }));
  bufdata = pac->data.data + pac->buffers[i].offset;
  if (data->length > 0) {
    if (zerofill)
      memset(bufdata, 0, data->length);
    else
      memcpy(bufdata, data->data, data->length);
  }
  memset(bufdata + data->length, 0, pad);
  pac->nbuffers++;
  pac->data.length += 16 + lead_pad + data->length + pad;
  if (data_out != ((void *)0))
    *data_out = make_data(bufdata, data->length);
  pac->verified = 0;
  return 0;
}

c_fn krb5_error_code krb5_pac_add_buffer(krb5_context context, krb5_pac pac, uint32_t type, const krb5_data * data) {
  return k5_pac_add_buffer(context, pac, type, data, 0, ((void *)0));
}

c_fn void krb5_pac_free(krb5_context context, krb5_pac pac) {
  if (pac != ((void *)0)) {
    zapfree(pac->data.data, pac->data.length);
    free(pac->buffers);
    zapfree(pac, (sizeof((*pac))));
  }
}

c_fn krb5_error_code k5_pac_locate_buffer(krb5_context context, const krb5_pac pac, uint32_t type, krb5_data * data_out) {
  struct k5_pac_buffer * buffer = ((void *)0);
  size_t i;
  if (pac == ((void *)0))
    return 22;
  for (i = 0; i < pac->nbuffers; i++) {
    if (pac->buffers[i].type == type) {
      if (buffer == ((void *)0))
        buffer = &pac->buffers[i];
      else
        return 22;
    }
  }
  if (buffer == ((void *)0))
    return 2;
  ((void)(sizeof((__assert_single_arg(buffer->offset <= pac->data.length)))), __c_stmt_expr({ if (buffer->offset <= pac->data.length) { } else __assert_fail("buffer->offset <= pac->data.length", "pac.c", 160, __PRETTY_FUNCTION__); }));
  ((void)(sizeof((__assert_single_arg(buffer->size <= pac->data.length - buffer->offset)))), __c_stmt_expr({ if (buffer->size <= pac->data.length - buffer->offset) { } else __assert_fail("buffer->size <= pac->data.length - buffer->offset", "pac.c", 161, __PRETTY_FUNCTION__); }));
  if (data_out != ((void *)0))
    *data_out = make_data(pac->data.data + buffer->offset, buffer->size);
  return 0;
}

c_fn krb5_error_code krb5_pac_get_buffer(krb5_context context, krb5_pac pac, uint32_t type, krb5_data * data_out) {
  krb5_data d;
  krb5_error_code ret;
  ret = k5_pac_locate_buffer(context, pac, type, &d);
  if (ret)
    return ret;
  data_out->data = k5memdup(d.data, d.length, &ret);
  if (data_out->data == ((void *)0))
    return ret;
  data_out->length = d.length;
  return 0;
}

c_fn krb5_error_code krb5_pac_get_types(krb5_context context, krb5_pac pac, size_t * len_out, uint32_t * * types_out) {
  size_t i;
  *types_out = calloc(pac->nbuffers, (sizeof((**types_out))));
  if (*types_out == ((void *)0))
    return 12;
  *len_out = pac->nbuffers;
  for (i = 0; i < pac->nbuffers; i++)
    (*types_out)[i] = pac->buffers[i].type;
  return 0;
}

c_fn krb5_error_code krb5_pac_init(krb5_context context, krb5_pac * pac_out) {
  krb5_error_code ret;
  krb5_pac pac;
  *pac_out = ((void *)0);
  pac = malloc((sizeof((*pac))));
  if (pac == ((void *)0))
    return 12;
  pac->nbuffers = 0;
  pac->buffers = ((void *)0);
  pac->version = 0;
  pac->data.length = 8U;
  pac->data.data = k5alloc(pac->data.length, &ret);
  if (pac->data.data == ((void *)0)) {
    free(pac);
    return ret;
  }
  pac->verified = 0;
  *pac_out = pac;
  return 0;
}

c_fn static krb5_error_code copy_pac(krb5_context context, krb5_pac src, krb5_pac * dst_out) {
  krb5_error_code ret;
  krb5_pac pac;
  *dst_out = ((void *)0);
  pac = k5alloc((sizeof((*pac))), &ret);
  if (pac == ((void *)0))
    goto fail;
  pac->buffers = k5memdup(src->buffers, src->nbuffers * (sizeof((*pac->buffers))), &ret);
  if (pac->buffers == ((void *)0))
    goto fail;
  ret = krb5int_copy_data_contents(context, &src->data, &pac->data);
  if (ret)
    goto fail;
  pac->nbuffers = src->nbuffers;
  pac->version = src->version;
  pac->verified = src->verified;
  *dst_out = pac;
  return 0;
  fail:
  krb5_pac_free(context, pac);
  return ret;
}

c_fn krb5_error_code krb5_pac_parse(krb5_context context, const void * ptr, size_t len, krb5_pac * ppac) {
  krb5_error_code ret;
  size_t i;
  krb5_pac pac;
  size_t header_len;
  uint32_t nbuffers;
  uint32_t version;
  struct k5input in;
  char * ndata;
  *ppac = ((void *)0);
  k5_input_init(&in, ptr, len);
  nbuffers = k5_input_get_uint32_le(&in);
  version = k5_input_get_uint32_le(&in);
  if (in.status || version != 0)
    return 22;
  if (nbuffers < 1 || nbuffers > 4096)
    return 34;
  header_len = 8U + (nbuffers * 16);
  if (len < header_len)
    return 34;
  ret = krb5_pac_init(context, &pac);
  if (ret)
    return ret;
  pac->buffers = k5calloc(nbuffers, (sizeof((*pac->buffers))), &ret);
  if (ret)
    goto fail;
  pac->nbuffers = nbuffers;
  pac->version = version;
  for (i = 0; i < nbuffers; i++) {
    struct k5_pac_buffer * buffer = &pac->buffers[i];
    buffer->type = k5_input_get_uint32_le(&in);
    buffer->size = k5_input_get_uint32_le(&in);
    buffer->offset = k5_input_get_uint64_le(&in);
    if (in.status || buffer->offset % 8) {
      ret = 22;
      goto fail;
    }
    if (buffer->offset < header_len || buffer->offset > len || buffer->size > len - buffer->offset) {
      ret = 34;
      goto fail;
    }
  }
  ndata = realloc(pac->data.data, len);
  if (ndata == ((void *)0)) {
    krb5_pac_free(context, pac);
    return 12;
  }
  pac->data.data = ndata;
  memcpy(ndata, ptr, len);
  pac->data.length = len;
  *ppac = pac;
  return 0;
  fail:
  krb5_pac_free(context, pac);
  return ret;
}

c_fn static krb5_error_code k5_time_to_seconds_since_1970(uint64_t ntTime, krb5_timestamp * elapsedSeconds) {
  uint64_t abstime = ntTime / 10000000 - 11644473600LL;
  if (abstime > (4294967295U))
    return 34;
  *elapsedSeconds = abstime;
  return 0;
}

c_fn krb5_error_code k5_seconds_since_1970_to_time(krb5_timestamp elapsedSeconds, uint64_t * ntTime) {
  *ntTime = (uint32_t)elapsedSeconds;
  *ntTime += 11644473600LL;
  *ntTime *= 10000000;
  return 0;
}

c_fn krb5_error_code krb5_pac_get_client_info(krb5_context context, const krb5_pac pac, krb5_timestamp * authtime_out, char * * princname_out) {
  krb5_error_code ret;
  krb5_data client_info;
  char * pac_princname;
  unsigned char * p;
  krb5_timestamp pac_authtime;
  uint16_t pac_princname_length;
  uint64_t pac_nt_authtime;
  if (authtime_out != ((void *)0))
    *authtime_out = 0;
  *princname_out = ((void *)0);
  ret = k5_pac_locate_buffer(context, pac, 10, &client_info);
  if (ret)
    return ret;
  if (client_info.length < 10U)
    return 34;
  p = (unsigned char *)client_info.data;
  pac_nt_authtime = load_64_le(p);
  p += 8;
  pac_princname_length = load_16_le(p);
  p += 2;
  ret = k5_time_to_seconds_since_1970(pac_nt_authtime, &pac_authtime);
  if (ret)
    return ret;
  if (client_info.length < 10U + pac_princname_length || pac_princname_length % 2)
    return 34;
  ret = k5_utf16le_to_utf8(p, pac_princname_length, &pac_princname);
  if (ret)
    return ret;
  if (authtime_out != ((void *)0))
    *authtime_out = pac_authtime;
  *princname_out = pac_princname;
  return 0;
}

c_fn krb5_error_code k5_pac_validate_client(krb5_context context, const krb5_pac pac, krb5_timestamp authtime, krb5_const_principal principal, krb5_boolean with_realm) {
  krb5_error_code ret;
  char * pac_princname;
  char * princname;
  krb5_timestamp pac_authtime;
  int flags = 0;
  ret = krb5_pac_get_client_info(context, pac, &pac_authtime, &pac_princname);
  if (ret)
    return ret;
  flags = 4;
  if (!with_realm)
    flags |= 2;
  ret = krb5_unparse_name_flags(context, principal, flags, &princname);
  if (ret) {
    free(pac_princname);
    return ret;
  }
  if (pac_authtime != authtime || strcmp(pac_princname, princname) != 0)
    ret = (-1765328240L);
  free(pac_princname);
  krb5_free_unparsed_name(context, princname);
  return ret;
}

c_fn static krb5_error_code zero_signature(krb5_context context, const krb5_pac pac, uint32_t type, krb5_data * data) {
  struct k5_pac_buffer * buffer = ((void *)0);
  size_t i;
  ((void)(sizeof((__assert_single_arg(type == 6 || type == 7 || type == 19)))), __c_stmt_expr({ if (type == 6 || type == 7 || type == 19) { } else __assert_fail("type == KRB5_PAC_SERVER_CHECKSUM || type == KRB5_PAC_PRIVSVR_CHECKSUM || type == KRB5_PAC_FULL_CHECKSUM", "pac.c", 463, __PRETTY_FUNCTION__); }));
  ((void)(sizeof((__assert_single_arg(data->length >= pac->data.length)))), __c_stmt_expr({ if (data->length >= pac->data.length) { } else __assert_fail("data->length >= pac->data.length", "pac.c", 464, __PRETTY_FUNCTION__); }));
  for (i = 0; i < pac->nbuffers; i++) {
    if (pac->buffers[i].type == type) {
      buffer = &pac->buffers[i];
      break;
    }
  }
  if (buffer == ((void *)0))
    return 2;
  if (buffer->size < 4U)
    return (-1765328194L);
  if (buffer->size > pac->data.length || buffer->offset > pac->data.length - buffer->size)
    return 34;
  memset(data->data + buffer->offset + 4U, 0, buffer->size - 4U);
  return 0;
}

c_fn static krb5_error_code verify_checksum(krb5_context context, const krb5_pac pac, uint32_t buffer_type, const krb5_keyblock * key, krb5_keyusage usage, const krb5_data * data) {
  krb5_error_code ret;
  krb5_data buffer;
  krb5_cksumtype cksumtype;
  krb5_checksum checksum;
  krb5_boolean valid;
  size_t cksumlen;
  ret = k5_pac_locate_buffer(context, pac, buffer_type, &buffer);
  if (ret)
    return ret;
  if (buffer.length < 4U)
    return (-1765328194L);
  cksumtype = load_32_le(buffer.data);
  if (buffer_type == 6 && cksumtype == 14)
    return (-1765328369L);
  if (!krb5_c_is_keyed_cksum(cksumtype))
    return (-1765328324L);
  ret = krb5_c_checksum_length(context, cksumtype, &cksumlen);
  if (ret)
    return ret;
  if (cksumlen > buffer.length - 4U)
    return (-1765328194L);
  checksum.checksum_type = cksumtype;
  checksum.length = cksumlen;
  checksum.contents = (uint8_t *)buffer.data + 4U;
  ret = krb5_c_verify_checksum(context, key, usage, data, &checksum, &valid);
  return ret ? ret : (valid ? 0 : (-1765328343L));
}

c_fn static krb5_error_code verify_pac_checksums(krb5_context context, const krb5_pac pac, krb5_boolean expect_full_checksum, const krb5_keyblock * server, const krb5_keyblock * privsvr) {
  krb5_error_code ret;
  krb5_data copy;
  krb5_data server_checksum;
  ret = krb5int_copy_data_contents(context, &pac->data, &copy);
  if (ret)
    return ret;
  ret = zero_signature(context, pac, 6, &copy);
  if (ret)
    goto cleanup;
  ret = zero_signature(context, pac, 7, &copy);
  if (ret)
    goto cleanup;
  if (server != ((void *)0)) {
    ret = verify_checksum(context, pac, 6, server, 17, &copy);
    if (ret)
      goto cleanup;
  }
  if (privsvr != ((void *)0) && expect_full_checksum) {
    ret = zero_signature(context, pac, 19, &copy);
    if (ret)
      goto cleanup;
    ret = verify_checksum(context, pac, 19, privsvr, 17, &copy);
    if (ret)
      goto cleanup;
  }
  if (privsvr != ((void *)0)) {
    ret = k5_pac_locate_buffer(context, pac, 6, &server_checksum);
    if (ret)
      goto cleanup;
    if (server_checksum.length < 4U) {
      ret = (-1765328194L);
      goto cleanup;
    }
    server_checksum.data += 4U;
    server_checksum.length -= 4U;
    ret = verify_checksum(context, pac, 7, privsvr, 17, &server_checksum);
    if (ret)
      goto cleanup;
  }
  pac->verified = 1;
  cleanup:
  free(copy.data);
  return ret;
}

c_fn krb5_boolean k5_pac_should_have_ticket_signature(krb5_const_principal sprinc) {
  if (((sprinc)->length == 2 && data_eq_string((sprinc)->data[0], "krbtgt")))
    return 0;
  if (sprinc->length == 2 && data_eq_string(sprinc->data[0], "kadmin") && data_eq_string(sprinc->data[1], "changepw"))
    return 0;
  return 1;
}

c_fn krb5_error_code krb5_kdc_verify_ticket(krb5_context context, const krb5_enc_tkt_part * enc_tkt, krb5_const_principal server_princ, const krb5_keyblock * server, const krb5_keyblock * privsvr, krb5_pac * pac_out) {
  krb5_error_code ret;
  krb5_pac pac = ((void *)0);
  krb5_data * recoded_tkt = ((void *)0);
  krb5_authdata * * authdata = enc_tkt->authorization_data;
  krb5_authdata * orig;
  krb5_authdata * * ifrel = ((void *)0);
  krb5_authdata * * recoded_ifrel = ((void *)0);
  uint8_t z = 0;
  krb5_authdata zpac = { (-1760647414L), 128, 1, &z };
  krb5_boolean is_service_tkt;
  size_t i;
  size_t j;
  *pac_out = ((void *)0);
  if (authdata == ((void *)0))
    return 0;
  for (i = 0; authdata[i] != ((void *)0); i++) {
    if (authdata[i]->ad_type != 1)
      continue;
    ret = krb5_decode_authdata_container(context, 1, authdata[i], &ifrel);
    if (ret)
      goto cleanup;
    for (j = 0; ifrel[j] != ((void *)0); j++) {
      if (ifrel[j]->ad_type == 128)
        break;
    }
    if (ifrel[j] != ((void *)0))
      break;
    krb5_free_authdata(context, ifrel);
    ifrel = ((void *)0);
  }
  if (authdata[i] == ((void *)0)) {
    ret = 0;
    goto cleanup;
  }
  ret = krb5_pac_parse(context, ifrel[j]->contents, ifrel[j]->length, &pac);
  if (ret)
    goto cleanup;
  is_service_tkt = k5_pac_should_have_ticket_signature(server_princ);
  if (privsvr != ((void *)0) && is_service_tkt) {
    orig = ifrel[j];
    ifrel[j] = &zpac;
    ret = krb5_encode_authdata_container(context, 1, ifrel, &recoded_ifrel);
    ifrel[j] = orig;
    if (ret)
      goto cleanup;
    orig = authdata[i];
    authdata[i] = recoded_ifrel[0];
    ret = encode_krb5_enc_tkt_part(enc_tkt, &recoded_tkt);
    authdata[i] = orig;
    if (ret)
      goto cleanup;
    ret = verify_checksum(context, pac, 16, privsvr, 17, recoded_tkt);
    if (ret)
      goto cleanup;
  }
  ret = verify_pac_checksums(context, pac, is_service_tkt, server, privsvr);
  if (ret)
    goto cleanup;
  *pac_out = pac;
  pac = ((void *)0);
  cleanup:
  krb5_pac_free(context, pac);
  krb5_free_data(context, recoded_tkt);
  krb5_free_authdata(context, ifrel);
  krb5_free_authdata(context, recoded_ifrel);
  return ret;
}

c_fn krb5_error_code krb5_pac_verify(krb5_context context, const krb5_pac pac, krb5_timestamp authtime, krb5_const_principal principal, const krb5_keyblock * server, const krb5_keyblock * privsvr) {
  return krb5_pac_verify_ext(context, pac, authtime, principal, server, privsvr, 0);
}

c_fn krb5_error_code krb5_pac_verify_ext(krb5_context context, const krb5_pac pac, krb5_timestamp authtime, krb5_const_principal principal, const krb5_keyblock * server, const krb5_keyblock * privsvr, krb5_boolean with_realm) {
  krb5_error_code ret;
  if (principal != ((void *)0)) {
    ret = k5_pac_validate_client(context, pac, authtime, principal, with_realm);
    if (ret)
      return ret;
  }
  if (server != ((void *)0) || privsvr != ((void *)0)) {
    ret = verify_pac_checksums(context, pac, 0, server, privsvr);
    if (ret)
      return ret;
  }
  return 0;
}

c_struct mspac_context {
  krb5_pac pac;
};

c_fn static krb5_error_code mspac_init(krb5_context context, void * * plugin_context) {
  *plugin_context = ((void *)0);
  return 0;
}

c_fn static void mspac_flags(krb5_context context, void * plugin_context, krb5_authdatatype ad_type, krb5_flags * flags) {
  *flags = 2;
}

c_fn static void mspac_fini(krb5_context context, void * plugin_context) {
  return;
}

c_fn static krb5_error_code mspac_request_init(krb5_context context, krb5_authdata_context actx, void * plugin_context, void * * request_context) {
  struct mspac_context * pacctx;
  pacctx = malloc((sizeof((*pacctx))));
  if (pacctx == ((void *)0))
    return 12;
  pacctx->pac = ((void *)0);
  *request_context = pacctx;
  return 0;
}

c_fn static krb5_error_code mspac_import_authdata(krb5_context context, krb5_authdata_context actx, void * plugin_context, void * request_context, krb5_authdata * * authdata, krb5_boolean kdc_issued, krb5_const_principal kdc_issuer) {
  struct mspac_context * pacctx = (struct mspac_context *)request_context;
  if (kdc_issued)
    return 22;
  if (pacctx->pac != ((void *)0)) {
    krb5_pac_free(context, pacctx->pac);
    pacctx->pac = ((void *)0);
  }
  ((void)(sizeof((__assert_single_arg(authdata[0] != ((void *)0))))), __c_stmt_expr({ if (authdata[0] != ((void *)0)) { } else __assert_fail("authdata[0] != NULL", "pac.c", 805, __PRETTY_FUNCTION__); }));
  ((void)(sizeof((__assert_single_arg((authdata[0]->ad_type & 8191) == 128)))), __c_stmt_expr({ if ((authdata[0]->ad_type & 8191) == 128) { } else __assert_fail("(authdata[0]->ad_type & AD_TYPE_FIELD_TYPE_MASK) == KRB5_AUTHDATA_WIN2K_PAC", "pac.c", 807, __PRETTY_FUNCTION__); }));
  return krb5_pac_parse(context, authdata[0]->contents, authdata[0]->length, &pacctx->pac);
}

c_fn static krb5_error_code mspac_export_authdata(krb5_context context, krb5_authdata_context actx, void * plugin_context, void * request_context, krb5_flags usage, krb5_authdata * * * authdata_out) {
  struct mspac_context * pacctx = (struct mspac_context *)request_context;
  krb5_error_code code;
  krb5_authdata * * authdata;
  krb5_data data;
  if (pacctx->pac == ((void *)0))
    return 0;
  authdata = calloc(2, (sizeof(krb5_authdata *)));
  if (authdata == ((void *)0))
    return 12;
  authdata[0] = calloc(1, (sizeof(krb5_authdata)));
  if (authdata[0] == ((void *)0)) {
    free(authdata);
    return 12;
  }
  authdata[1] = ((void *)0);
  code = krb5int_copy_data_contents(context, &pacctx->pac->data, &data);
  if (code != 0) {
    krb5_free_authdata(context, authdata);
    return code;
  }
  authdata[0]->magic = (-1760647414L);
  authdata[0]->ad_type = 128;
  authdata[0]->length = data.length;
  authdata[0]->contents = (krb5_octet *)data.data;
  authdata[1] = ((void *)0);
  *authdata_out = authdata;
  return 0;
}

c_fn static krb5_error_code mspac_verify(krb5_context context, krb5_authdata_context actx, void * plugin_context, void * request_context, const krb5_auth_context * auth_context, const krb5_keyblock * key, const krb5_ap_req * req) {
  krb5_error_code ret;
  struct mspac_context * pacctx = (struct mspac_context *)request_context;
  if (pacctx->pac == ((void *)0))
    return 22;
  ret = krb5_pac_verify(context, pacctx->pac, req->ticket->enc_part2->times.authtime, req->ticket->enc_part2->client, key, ((void *)0));
  if (ret)
    do {
      if (context->trace_callback != ((void *)0))
        krb5int_trace(context, "PAC checksum verification failed: {kerr}", ret);
    } while (0);
  return 0;
}

c_fn static void mspac_request_fini(krb5_context context, krb5_authdata_context actx, void * plugin_context, void * request_context) {
  struct mspac_context * pacctx = (struct mspac_context *)request_context;
  if (pacctx != ((void *)0)) {
    krb5_pac_free(context, pacctx->pac);
    free(pacctx);
  }
}

c_struct c2lean_anon_1 {
  uint32_t type;
  krb5_data attribute;
};

c_global static struct c2lean_anon_1 mspac_attribute_types[8] = { { (uint32_t)-1, { (-1760647422L), ((sizeof((("urn:mspac:")))) - 1), "urn:mspac:" } }, { 1, { (-1760647422L), ((sizeof((("urn:mspac:logon-info")))) - 1), "urn:mspac:logon-info" } }, { 2, { (-1760647422L), ((sizeof((("urn:mspac:credentials-info")))) - 1), "urn:mspac:credentials-info" } }, { 6, { (-1760647422L), ((sizeof((("urn:mspac:server-checksum")))) - 1), "urn:mspac:server-checksum" } }, { 7, { (-1760647422L), ((sizeof((("urn:mspac:privsvr-checksum")))) - 1), "urn:mspac:privsvr-checksum" } }, { 10, { (-1760647422L), ((sizeof((("urn:mspac:client-info")))) - 1), "urn:mspac:client-info" } }, { 11, { (-1760647422L), ((sizeof((("urn:mspac:delegation-info")))) - 1), "urn:mspac:delegation-info" } }, { 12, { (-1760647422L), ((sizeof((("urn:mspac:upn-dns-info")))) - 1), "urn:mspac:upn-dns-info" } } };

c_fn static krb5_error_code mspac_type2attr(uint32_t type, krb5_data * attr) {
  unsigned int i;
  for (i = 0; i < ((sizeof((mspac_attribute_types))) / (sizeof((mspac_attribute_types[0])))); i++) {
    if (mspac_attribute_types[i].type == type) {
      *attr = mspac_attribute_types[i].attribute;
      return 0;
    }
  }
  return 2;
}

c_fn static krb5_error_code mspac_attr2type(const krb5_data * attr, uint32_t * type) {
  unsigned int i;
  for (i = 0; i < ((sizeof((mspac_attribute_types))) / (sizeof((mspac_attribute_types[0])))); i++) {
    if (attr->length == mspac_attribute_types[i].attribute.length && strncasecmp(attr->data, mspac_attribute_types[i].attribute.data, attr->length) == 0) {
      *type = mspac_attribute_types[i].type;
      return 0;
    }
  }
  if (attr->length > ((sizeof((("urn:mspac:")))) - 1) && strncasecmp(attr->data, "urn:mspac:", ((sizeof((("urn:mspac:")))) - 1)) == 0) {
    size_t numlen = attr->length - ((sizeof((("urn:mspac:")))) - 1);
    char * copy;
    char * endptr;
    krb5_error_code ret;
    unsigned long val;
    copy = k5memdup0(&attr->data[((sizeof((("urn:mspac:")))) - 1)], numlen, &ret);
    if (copy == ((void *)0))
      return ret;
    (*__errno_location()) = 0;
    val = strtoul(copy, &endptr, 10);
    if ((*__errno_location()) == 0 && val != 0 && val <= (4294967295U) && endptr == copy + numlen) {
      free(copy);
      *type = val;
      return 0;
    }
    free(copy);
  }
  return 2;
}

c_fn static krb5_error_code mspac_get_attribute_types(krb5_context context, krb5_authdata_context actx, void * plugin_context, void * request_context, krb5_data * * attrs_out) {
  struct mspac_context * pacctx = (struct mspac_context *)request_context;
  size_t i;
  size_t j;
  krb5_data * attrs;
  krb5_error_code ret;
  if (pacctx->pac == ((void *)0))
    return 2;
  attrs = calloc(1 + pacctx->pac->nbuffers + 1, (sizeof(krb5_data)));
  if (attrs == ((void *)0))
    return 12;
  j = 0;
  ret = krb5int_copy_data_contents(context, &mspac_attribute_types[0].attribute, &attrs[j++]);
  if (ret)
    goto fail;
  for (i = 0; i < pacctx->pac->nbuffers; i++) {
    krb5_data attr;
    ret = mspac_type2attr(pacctx->pac->buffers[i].type, &attr);
    if (!ret) {
      ret = krb5int_copy_data_contents(context, &attr, &attrs[j++]);
      if (ret)
        goto fail;
    } else {
      int length;
      length = asprintf(&attrs[j].data, "urn:mspac:%d", pacctx->pac->buffers[i].type);
      if (length < 0) {
        ret = 12;
        goto fail;
      }
      attrs[j++].length = length;
    }
  }
  attrs[j].data = ((void *)0);
  attrs[j].length = 0;
  *attrs_out = attrs;
  return 0;
  fail:
  krb5int_free_data_list(context, attrs);
  return ret;
}

c_fn static krb5_error_code mspac_get_attribute(krb5_context context, krb5_authdata_context actx, void * plugin_context, void * request_context, const krb5_data * attribute, krb5_boolean * authenticated, krb5_boolean * complete, krb5_data * value, krb5_data * display_value, int * more) {
  struct mspac_context * pacctx = (struct mspac_context *)request_context;
  krb5_error_code ret;
  uint32_t type;
  if (display_value != ((void *)0)) {
    display_value->data = ((void *)0);
    display_value->length = 0;
  }
  if (*more != -1 || pacctx->pac == ((void *)0))
    return 2;
  if (!pacctx->pac->verified) {
    do {
      if (context->trace_callback != ((void *)0))
        krb5int_trace(context, "Filtering out unverified MS PAC");
    } while (0);
    return 2;
  }
  ret = mspac_attr2type(attribute, &type);
  if (ret)
    return ret;
  if (type == (uint32_t)-1) {
    if (value != ((void *)0))
      ret = krb5int_copy_data_contents(context, &pacctx->pac->data, value);
    else
      ret = 0;
  } else {
    if (value != ((void *)0))
      ret = krb5_pac_get_buffer(context, pacctx->pac, type, value);
    else
      ret = k5_pac_locate_buffer(context, pacctx->pac, type, ((void *)0));
  }
  if (!ret) {
    *authenticated = pacctx->pac->verified;
    *complete = 1;
  }
  *more = 0;
  return ret;
}

c_fn static krb5_error_code mspac_set_attribute(krb5_context context, krb5_authdata_context actx, void * plugin_context, void * request_context, krb5_boolean complete, const krb5_data * attribute, const krb5_data * value) {
  struct mspac_context * pacctx = (struct mspac_context *)request_context;
  krb5_error_code ret;
  uint32_t type;
  if (pacctx->pac == ((void *)0))
    return 2;
  ret = mspac_attr2type(attribute, &type);
  if (ret)
    return ret;
  if (type == (uint32_t)-1) {
    krb5_pac newpac;
    ret = krb5_pac_parse(context, value->data, value->length, &newpac);
    if (ret)
      return ret;
    krb5_pac_free(context, pacctx->pac);
    pacctx->pac = newpac;
  } else {
    ret = krb5_pac_add_buffer(context, pacctx->pac, type, value);
  }
  return ret;
}

c_fn static krb5_error_code mspac_export_internal(krb5_context context, krb5_authdata_context actx, void * plugin_context, void * request_context, krb5_boolean restrict_authenticated, void * * ptr) {
  struct mspac_context * pacctx = (struct mspac_context *)request_context;
  krb5_error_code ret;
  krb5_pac pac;
  *ptr = ((void *)0);
  if (pacctx->pac == ((void *)0))
    return 2;
  if (restrict_authenticated && (pacctx->pac->verified) == 0)
    return 2;
  ret = krb5_pac_parse(context, pacctx->pac->data.data, pacctx->pac->data.length, &pac);
  if (!ret) {
    pac->verified = pacctx->pac->verified;
    *ptr = pac;
  }
  return ret;
}

c_fn static void mspac_free_internal(krb5_context context, krb5_authdata_context actx, void * plugin_context, void * request_context, void * ptr) {
  if (ptr != ((void *)0))
    krb5_pac_free(context, (krb5_pac)ptr);
  return;
}

c_fn static krb5_error_code mspac_size(krb5_context context, krb5_authdata_context actx, void * plugin_context, void * request_context, size_t * sizep) {
  struct mspac_context * pacctx = (struct mspac_context *)request_context;
  *sizep += (sizeof(int32_t));
  if (pacctx->pac != ((void *)0))
    *sizep += pacctx->pac->data.length;
  *sizep += (sizeof(int32_t));
  return 0;
}

c_fn static krb5_error_code mspac_externalize(krb5_context context, krb5_authdata_context actx, void * plugin_context, void * request_context, krb5_octet * * buffer, size_t * lenremain) {
  krb5_error_code ret = 0;
  struct mspac_context * pacctx = (struct mspac_context *)request_context;
  size_t required = 0;
  krb5_octet * bp;
  size_t remain;
  bp = *buffer;
  remain = *lenremain;
  if (pacctx->pac != ((void *)0)) {
    mspac_size(context, actx, plugin_context, request_context, &required);
    if (required <= remain) {
      krb5_ser_pack_int32(pacctx->pac->data.length, &bp, &remain);
      krb5_ser_pack_bytes((krb5_octet *)pacctx->pac->data.data, (size_t)pacctx->pac->data.length, &bp, &remain);
      krb5_ser_pack_int32(pacctx->pac->verified, &bp, &remain);
    } else {
      ret = 12;
    }
  } else {
    krb5_ser_pack_int32(0, &bp, &remain);
    krb5_ser_pack_int32(0, &bp, &remain);
  }
  *buffer = bp;
  *lenremain = remain;
  return ret;
}

c_fn static krb5_error_code mspac_internalize(krb5_context context, krb5_authdata_context actx, void * plugin_context, void * request_context, krb5_octet * * buffer, size_t * lenremain) {
  struct mspac_context * pacctx = (struct mspac_context *)request_context;
  krb5_error_code ret;
  int32_t ibuf;
  uint8_t * bp;
  size_t remain;
  size_t len;
  krb5_pac pac = ((void *)0);
  bp = *buffer;
  remain = *lenremain;
  ret = k5_ser_unpack_len(&len, &bp, &remain);
  if (ret)
    return ret;
  if (len > 0) {
    ret = krb5_pac_parse(context, bp, len, &pac);
    if (ret)
      return ret;
    bp += len;
    remain -= len;
  }
  ret = krb5_ser_unpack_int32(&ibuf, &bp, &remain);
  if (ret) {
    krb5_pac_free(context, pac);
    return ret;
  }
  if (pac != ((void *)0))
    pac->verified = (ibuf != 0);
  if (pacctx->pac != ((void *)0))
    krb5_pac_free(context, pacctx->pac);
  pacctx->pac = pac;
  *buffer = bp;
  *lenremain = remain;
  return 0;
}

c_fn static krb5_error_code mspac_copy(krb5_context context, krb5_authdata_context actx, void * plugin_context, void * request_context, void * dst_plugin_context, void * dst_request_context) {
  struct mspac_context * srcctx = (struct mspac_context *)request_context;
  struct mspac_context * dstctx = (struct mspac_context *)dst_request_context;
  krb5_error_code ret = 0;
  ((void)(sizeof((__assert_single_arg(dstctx != ((void *)0))))), __c_stmt_expr({ if (dstctx != ((void *)0)) { } else __assert_fail("dstctx != NULL", "pac.c", 1274, __PRETTY_FUNCTION__); }));
  ((void)(sizeof((__assert_single_arg(dstctx->pac == ((void *)0))))), __c_stmt_expr({ if (dstctx->pac == ((void *)0)) { } else __assert_fail("dstctx->pac == NULL", "pac.c", 1275, __PRETTY_FUNCTION__); }));
  if (srcctx->pac != ((void *)0))
    ret = copy_pac(context, srcctx->pac, &dstctx->pac);
  return ret;
}

c_global static krb5_authdatatype mspac_ad_types[2] = { 128, 0 };

c_global krb5plugin_authdata_client_ftable_v0 k5_mspac_ad_client_ftable = {
  "mspac", mspac_ad_types, mspac_init, mspac_fini, mspac_flags, mspac_request_init, mspac_request_fini, mspac_get_attribute_types,
  mspac_get_attribute, mspac_set_attribute, ((void *)0), mspac_export_authdata, mspac_import_authdata, mspac_export_internal, mspac_free_internal, mspac_verify,
  mspac_size, mspac_externalize, mspac_internalize, mspac_copy
};

c_tu_end sourceTU

end Krb5.LibKrb5Krb.Pac
