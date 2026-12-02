import C99.DSL

set_option maxRecDepth 2000000
set_option maxHeartbeats 0

namespace Krb5.LibKrb5Krb.S4uCreds

open C99

c_tu_begin sourceTU "src/lib/krb5/krb/s4u_creds.c"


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

c_pp "extern char * dcgettext(const char *, const char *, int) __attribute__((nothrow));"
c_proto extern char * dcgettext(const char * __domainname, const char * __msgid, int __category);

c_fwd struct _profile_t;

c_typedef uint8_t krb5_octet;

c_typedef int32_t krb5_int32;

c_typedef unsigned int krb5_boolean;

c_typedef unsigned int krb5_msgtype;

c_typedef unsigned int krb5_kvno;

c_typedef krb5_int32 krb5_addrtype;

c_typedef krb5_int32 krb5_enctype;

c_typedef krb5_int32 krb5_cksumtype;

c_typedef krb5_int32 krb5_authdatatype;

c_typedef krb5_int32 krb5_keyusage;

c_typedef krb5_int32 krb5_preauthtype;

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

c_proto krb5_boolean krb5_is_referral_realm(const krb5_data * r);

c_proto krb5_const_principal krb5_anonymous_principal(void);

c_struct _krb5_address {
  krb5_magic magic;
  krb5_addrtype addrtype;
  unsigned int length;
  krb5_octet * contents;
};

c_typedef struct _krb5_address krb5_address;

c_fwd struct _krb5_context;

c_typedef struct _krb5_context * krb5_context;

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

c_proto krb5_error_code krb5_c_make_checksum(krb5_context context, krb5_cksumtype cksumtype, const krb5_keyblock * key, krb5_keyusage usage, const krb5_data * input, krb5_checksum * cksum);

c_proto krb5_error_code krb5_c_verify_checksum(krb5_context context, const krb5_keyblock * key, krb5_keyusage usage, const krb5_data * data, const krb5_checksum * cksum, krb5_boolean * valid);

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

c_struct _krb5_creds {
  krb5_magic magic;
  krb5_principal client;
  krb5_principal server;
  krb5_keyblock keyblock;
  krb5_ticket_times times;
  krb5_boolean is_skey;
  krb5_flags ticket_flags;
  krb5_address * * addresses;
  krb5_data ticket;
  krb5_data second_ticket;
  krb5_authdata * * authdata;
};

c_typedef struct _krb5_creds krb5_creds;

c_struct _krb5_pa_data {
  krb5_magic magic;
  krb5_preauthtype pa_type;
  unsigned int length;
  krb5_octet * contents;
};

c_typedef struct _krb5_pa_data krb5_pa_data;

c_struct _krb5_kdc_req {
  krb5_magic magic;
  krb5_msgtype msg_type;
  krb5_pa_data * * padata;
  krb5_flags kdc_options;
  krb5_principal client;
  krb5_principal server;
  krb5_timestamp from;
  krb5_timestamp till;
  krb5_timestamp rtime;
  krb5_int32 nonce;
  int nktypes;
  krb5_enctype * ktype;
  krb5_address * * addresses;
  krb5_enc_data authorization_data;
  krb5_authdata * * unenc_authdata;
  krb5_ticket * * second_ticket;
};

c_typedef struct _krb5_kdc_req krb5_kdc_req;

c_fwd struct _krb5_ccache;

c_typedef struct _krb5_ccache * krb5_ccache;

c_proto krb5_error_code krb5_cc_store_cred(krb5_context context, krb5_ccache cache, krb5_creds * creds);

c_proto krb5_error_code krb5_get_credentials(krb5_context context, krb5_flags options, krb5_ccache ccache, krb5_creds * in_creds, krb5_creds * * out_creds);

c_proto krb5_error_code krb5_parse_name_flags(krb5_context context, const char * name, int flags, krb5_principal * principal_out);

c_proto krb5_error_code krb5_unparse_name(krb5_context context, krb5_const_principal principal, char * * name);

c_proto krb5_boolean krb5_realm_compare(krb5_context context, krb5_const_principal princ1, krb5_const_principal princ2);

c_proto krb5_boolean krb5_principal_compare(krb5_context context, krb5_const_principal princ1, krb5_const_principal princ2);

c_proto krb5_boolean krb5_principal_compare_any_realm(krb5_context context, krb5_const_principal princ1, krb5_const_principal princ2);

c_proto krb5_error_code krb5_copy_principal(krb5_context context, krb5_const_principal inprinc, krb5_principal * outprinc);

c_proto krb5_error_code krb5_copy_authdata(krb5_context context, krb5_authdata *const * in_authdat, krb5_authdata * * * out);

c_proto krb5_error_code krb5_build_principal_ext(krb5_context context, krb5_principal * princ, unsigned int rlen, const char * realm, ...);

c_proto void krb5_free_principal(krb5_context context, krb5_principal val);

c_proto void krb5_free_creds(krb5_context context, krb5_creds * val);

c_proto void krb5_free_checksum_contents(krb5_context context, krb5_checksum * val);

c_proto void krb5_free_keyblock(krb5_context context, krb5_keyblock * val);

c_proto void krb5_free_data(krb5_context context, krb5_data * val);

c_proto void krb5_free_data_contents(krb5_context context, krb5_data * val);

c_proto void krb5_free_unparsed_name(krb5_context context, char * val);

c_typedef krb5_int32 krb5_prompt_type;

c_proto void krb5_set_error_message(krb5_context ctx, krb5_error_code code, const char * fmt, ...);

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

c_struct _krb5_pa_pac_options {
  krb5_flags options;
};

c_typedef struct _krb5_pa_pac_options krb5_pa_pac_options;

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

c_struct _krb5_pa_for_user {
  krb5_principal user;
  krb5_checksum cksum;
  krb5_data auth_package;
};

c_typedef struct _krb5_pa_for_user krb5_pa_for_user;

c_struct _krb5_s4u_userid {
  krb5_int32 nonce;
  krb5_principal user;
  krb5_data subject_cert;
  krb5_flags options;
};

c_typedef struct _krb5_s4u_userid krb5_s4u_userid;

c_struct _krb5_pa_s4u_x509_user {
  krb5_s4u_userid user_id;
  krb5_checksum cksum;
};

c_typedef struct _krb5_pa_s4u_x509_user krb5_pa_s4u_x509_user;

c_proto krb5_pa_data * krb5int_find_pa_data(krb5_context arg0, krb5_pa_data *const * arg1, krb5_preauthtype arg2);

c_proto krb5_error_code k5_add_pa_data_from_data(krb5_pa_data * * * list, krb5_preauthtype pa_type, krb5_data * data);

c_proto krb5_error_code krb5int_copy_data_contents(krb5_context arg0, const krb5_data * arg1, krb5_data * arg2);

c_proto void krb5_free_pa_s4u_x509_user(krb5_context arg0, krb5_pa_s4u_x509_user * arg1);

c_fwd struct plugin_file_handle;

c_struct plugin_dir_handle {
  struct plugin_file_handle * * files;
};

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

c_proto krb5_error_code encode_krb5_ticket(const krb5_ticket * rep, krb5_data * * code);

c_proto krb5_error_code encode_krb5_pa_for_user(const krb5_pa_for_user * arg0, krb5_data * * arg1);

c_proto krb5_error_code encode_krb5_s4u_userid(const krb5_s4u_userid * arg0, krb5_data * * arg1);

c_proto krb5_error_code encode_krb5_pa_s4u_x509_user(const krb5_pa_s4u_x509_user * arg0, krb5_data * * arg1);

c_proto krb5_error_code encode_krb5_pa_pac_options(const krb5_pa_pac_options * arg0, krb5_data * * arg1);

c_proto krb5_error_code decode_krb5_pa_s4u_x509_user(const krb5_data * arg0, krb5_pa_s4u_x509_user * * arg1);

c_proto krb5_error_code decode_krb5_pa_pac_options(const krb5_data * arg0, krb5_pa_pac_options * * arg1);

c_proto extern krb5_error_code krb5int_c_mandatory_cksumtype(krb5_context arg0, krb5_enctype arg1, krb5_cksumtype * arg2);

c_proto krb5_error_code krb5_get_cred_via_tkt(krb5_context arg0, krb5_creds * arg1, krb5_flags arg2, krb5_address *const * arg3, krb5_creds * arg4, krb5_creds * * arg5);

c_proto void krb5_free_pa_data(krb5_context arg0, krb5_pa_data * * arg1);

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

c_proto krb5_error_code krb5_get_credentials_for_user(krb5_context context, krb5_flags options, krb5_ccache ccache, krb5_creds * in_creds, krb5_data * cert, krb5_creds * * out_creds);

c_proto krb5_error_code krb5_get_credentials_for_proxy(krb5_context context, krb5_flags options, krb5_ccache ccache, krb5_creds * in_creds, krb5_ticket * evidence_tkt, krb5_creds * * out_creds);

c_proto krb5_error_code krb5int_tgtname(krb5_context context, const krb5_data * arg1, const krb5_data * arg2, krb5_principal * arg3);

c_proto krb5_error_code k5_get_cached_cred(krb5_context context, krb5_flags options, krb5_ccache ccache, krb5_creds * in_creds, krb5_creds * * creds_out);

c_typedef krb5_error_code (*k5_pacb_fn)(krb5_context, krb5_keyblock *, krb5_kdc_req *, void *);

c_proto krb5_error_code krb5_get_cred_via_tkt_ext(krb5_context context, krb5_creds * tkt, krb5_flags kdcoptions, krb5_address *const * address, krb5_pa_data * * in_padata, krb5_creds * in_cred, k5_pacb_fn pacb_fn, void * pacb_data, krb5_pa_data * * * out_padata, krb5_pa_data * * * enc_padata, krb5_creds * * out_cred, krb5_keyblock * * out_subkey);

c_proto krb5_error_code k5_identify_realm(krb5_context context, krb5_principal client, const krb5_data * subject_cert, krb5_principal * client_out);

c_proto krb5_error_code k5_get_proxy_cred_from_kdc(krb5_context context, krb5_flags options, krb5_ccache ccache, krb5_creds * in_creds, krb5_creds * * out_creds);

c_struct canonprinc {
  krb5_const_principal princ;
  krb5_boolean no_hostrealm;
  krb5_boolean subst_defrealm;
  int step;
  char * canonhost;
  char * realm;
  krb5_principal_data copy;
  krb5_data components[2];
};

c_proto krb5_error_code k5_canonprinc(krb5_context context, struct canonprinc * iter, krb5_const_principal * princ_out);

c_fn static inline void free_canonprinc(struct canonprinc * iter) {
  free(iter->canonhost);
  free(iter->realm);
}

c_fn static krb5_error_code s4u_identify_user(krb5_context context, krb5_creds * in_creds, krb5_data * subject_cert, krb5_principal * canon_user) {
  krb5_principal_data client;
  krb5_data empty_name = empty_data();
  *canon_user = ((void *)0);
  if (in_creds->client == ((void *)0) && subject_cert == ((void *)0)) {
    return 22;
  }
  if (in_creds->client != ((void *)0) && in_creds->client->type != 10) {
    int anonymous;
    anonymous = krb5_principal_compare(context, in_creds->client, krb5_anonymous_principal());
    return krb5_copy_principal(context, anonymous ? in_creds->server : in_creds->client, canon_user);
  }
  if (in_creds->client != ((void *)0)) {
    client = *in_creds->client;
    client.realm = in_creds->server->realm;
    return k5_identify_realm(context, &client, ((void *)0), canon_user);
  }
  client.magic = (-1760647423L);
  client.realm = in_creds->server->realm;
  client.data = &empty_name;
  client.length = 1;
  client.type = 6;
  return k5_identify_realm(context, &client, subject_cert, canon_user);
}

c_fn static krb5_error_code make_pa_for_user_checksum(krb5_context context, krb5_keyblock * key, krb5_pa_for_user * req, krb5_checksum * cksum) {
  krb5_error_code code;
  int i;
  char * p;
  krb5_data data;
  data.length = 4;
  for (i = 0; i < req->user->length; i++)
    data.length += req->user->data[i].length;
  data.length += req->user->realm.length;
  data.length += req->auth_package.length;
  p = data.data = malloc(data.length);
  if (data.data == ((void *)0))
    return 12;
  p[0] = (req->user->type >> 0) & 255;
  p[1] = (req->user->type >> 8) & 255;
  p[2] = (req->user->type >> 16) & 255;
  p[3] = (req->user->type >> 24) & 255;
  p += 4;
  for (i = 0; i < req->user->length; i++) {
    if (req->user->data[i].length > 0)
      memcpy(p, req->user->data[i].data, req->user->data[i].length);
    p += req->user->data[i].length;
  }
  if (req->user->realm.length > 0)
    memcpy(p, req->user->realm.data, req->user->realm.length);
  p += req->user->realm.length;
  if (req->auth_package.length > 0)
    memcpy(p, req->auth_package.data, req->auth_package.length);
  code = krb5_c_make_checksum(context, -138, key, 17, &data, cksum);
  free(data.data);
  return code;
}

c_fn static krb5_error_code build_pa_for_user(krb5_context context, krb5_creds * tgt, krb5_s4u_userid * userid, krb5_pa_data * * out_padata) {
  krb5_error_code code;
  krb5_pa_data * padata;
  krb5_pa_for_user for_user;
  krb5_data * for_user_data = ((void *)0);
  char package[9] = "Kerberos";
  if (userid->user == ((void *)0))
    return 22;
  memset(&for_user, 0, (sizeof((for_user))));
  for_user.user = userid->user;
  for_user.auth_package.data = package;
  for_user.auth_package.length = (sizeof((package))) - 1;
  code = make_pa_for_user_checksum(context, &tgt->keyblock, &for_user, &for_user.cksum);
  if (code != 0)
    goto cleanup;
  code = encode_krb5_pa_for_user(&for_user, &for_user_data);
  if (code != 0)
    goto cleanup;
  padata = malloc((sizeof((*padata))));
  if (padata == ((void *)0)) {
    code = 12;
    goto cleanup;
  }
  padata->magic = (-1760647406L);
  padata->pa_type = 129;
  padata->length = for_user_data->length;
  padata->contents = (krb5_octet *)for_user_data->data;
  free(for_user_data);
  for_user_data = ((void *)0);
  *out_padata = padata;
  cleanup:
  if (for_user.cksum.contents != ((void *)0))
    krb5_free_checksum_contents(context, &for_user.cksum);
  krb5_free_data(context, for_user_data);
  return code;
}

c_fn static krb5_error_code build_pa_s4u_x509_user(krb5_context context, krb5_keyblock * subkey, krb5_kdc_req * tgsreq, void * gcvt_data) {
  krb5_error_code code;
  krb5_pa_s4u_x509_user * s4u_user = (krb5_pa_s4u_x509_user *)gcvt_data;
  krb5_data * data = ((void *)0);
  krb5_cksumtype cksumtype;
  size_t i;
  ((void)(sizeof((__assert_single_arg(s4u_user->cksum.contents == ((void *)0))))), __c_stmt_expr({ if (s4u_user->cksum.contents == ((void *)0)) { } else __assert_fail("s4u_user->cksum.contents == NULL", "s4u_creds.c", 210, __PRETTY_FUNCTION__); }));
  s4u_user->user_id.nonce = tgsreq->nonce;
  code = encode_krb5_s4u_userid(&s4u_user->user_id, &data);
  if (code != 0)
    goto cleanup;
  if (subkey->enctype == 23 || subkey->enctype == 24) {
    cksumtype = 2;
  } else {
    code = krb5int_c_mandatory_cksumtype(context, subkey->enctype, &cksumtype);
  }
  if (code != 0)
    goto cleanup;
  code = krb5_c_make_checksum(context, cksumtype, subkey, 26, data, &s4u_user->cksum);
  if (code != 0)
    goto cleanup;
  krb5_free_data(context, data);
  data = ((void *)0);
  code = encode_krb5_pa_s4u_x509_user(s4u_user, &data);
  if (code != 0)
    goto cleanup;
  ((void)(sizeof((__assert_single_arg(tgsreq->padata != ((void *)0))))), __c_stmt_expr({ if (tgsreq->padata != ((void *)0)) { } else __assert_fail("tgsreq->padata != NULL", "s4u_creds.c", 244, __PRETTY_FUNCTION__); }));
  for (i = 0; tgsreq->padata[i] != ((void *)0); i++) {
    if (tgsreq->padata[i]->pa_type == 130)
      break;
  }
  ((void)(sizeof((__assert_single_arg(tgsreq->padata[i] != ((void *)0))))), __c_stmt_expr({ if (tgsreq->padata[i] != ((void *)0)) { } else __assert_fail("tgsreq->padata[i] != NULL", "s4u_creds.c", 249, __PRETTY_FUNCTION__); }));
  free(tgsreq->padata[i]->contents);
  tgsreq->padata[i]->length = data->length;
  tgsreq->padata[i]->contents = (krb5_octet *)data->data;
  free(data);
  data = ((void *)0);
  cleanup:
  if (code != 0 && s4u_user->cksum.contents != ((void *)0)) {
    krb5_free_checksum_contents(context, &s4u_user->cksum);
    s4u_user->cksum.contents = ((void *)0);
  }
  krb5_free_data(context, data);
  return code;
}

c_fn static krb5_error_code verify_s4u2self_reply(krb5_context context, krb5_keyblock * subkey, krb5_pa_s4u_x509_user * req_s4u_user, krb5_pa_data * * rep_padata, krb5_pa_data * * enc_padata, krb5_boolean update_req_user) {
  krb5_error_code code;
  krb5_pa_data * rep_s4u_padata;
  krb5_pa_data * enc_s4u_padata;
  krb5_pa_s4u_x509_user * rep_s4u_user = ((void *)0);
  krb5_data data;
  krb5_data * datap = ((void *)0);
  krb5_keyusage usage;
  krb5_boolean valid;
  krb5_boolean not_newer;
  ((void)(sizeof((__assert_single_arg(req_s4u_user != ((void *)0))))), __c_stmt_expr({ if (req_s4u_user != ((void *)0)) { } else __assert_fail("req_s4u_user != NULL", "s4u_creds.c", 288, __PRETTY_FUNCTION__); }));
  switch (subkey->enctype) {
  case 16:
  case 6:
  case 23:
  case 24:
    not_newer = 1;
  break;
  default:
    not_newer = 0;
  break;
  }
  enc_s4u_padata = krb5int_find_pa_data(context, enc_padata, 130);
  rep_s4u_padata = krb5int_find_pa_data(context, rep_padata, 130);
  if (rep_s4u_padata == ((void *)0))
    return (enc_s4u_padata != ((void *)0)) ? (-1765328237L) : 0;
  data.length = rep_s4u_padata->length;
  data.data = (char *)rep_s4u_padata->contents;
  code = decode_krb5_pa_s4u_x509_user(&data, &rep_s4u_user);
  if (code != 0)
    goto cleanup;
  if (rep_s4u_user->user_id.nonce != req_s4u_user->user_id.nonce) {
    code = (-1765328237L);
    goto cleanup;
  }
  code = encode_krb5_s4u_userid(&rep_s4u_user->user_id, &datap);
  if (code != 0)
    goto cleanup;
  if (rep_s4u_user->user_id.options & 536870912)
    usage = 27;
  else
    usage = 26;
  code = krb5_c_verify_checksum(context, subkey, usage, datap, &rep_s4u_user->cksum, &valid);
  if (code != 0)
    goto cleanup;
  if (valid == 0) {
    code = (-1765328237L);
    goto cleanup;
  }
  if (rep_s4u_user->user_id.user == ((void *)0) || rep_s4u_user->user_id.user->length == 0) {
    code = (-1765328237L);
    goto cleanup;
  }
  if (update_req_user) {
    krb5_free_principal(context, req_s4u_user->user_id.user);
    code = krb5_copy_principal(context, rep_s4u_user->user_id.user, &req_s4u_user->user_id.user);
    if (code != 0)
      goto cleanup;
  } else
    if (!krb5_principal_compare(context, rep_s4u_user->user_id.user, req_s4u_user->user_id.user)) {
      code = (-1765328237L);
      goto cleanup;
    }
  if (not_newer) {
    if (enc_s4u_padata == ((void *)0)) {
      if (rep_s4u_user->user_id.options & 536870912) {
        code = (-1765328237L);
        goto cleanup;
      }
    } else {
      if (enc_s4u_padata->length != req_s4u_user->cksum.length + rep_s4u_user->cksum.length) {
        code = (-1765328237L);
        goto cleanup;
      }
      if (memcmp(enc_s4u_padata->contents, req_s4u_user->cksum.contents, req_s4u_user->cksum.length) || memcmp(&enc_s4u_padata->contents[req_s4u_user->cksum.length], rep_s4u_user->cksum.contents, rep_s4u_user->cksum.length)) {
        code = (-1765328237L);
        goto cleanup;
      }
    }
  } else
    if (!krb5_c_is_keyed_cksum(rep_s4u_user->cksum.checksum_type)) {
      code = (-1765328334L);
      goto cleanup;
    }
  cleanup:
  krb5_free_pa_s4u_x509_user(context, rep_s4u_user);
  krb5_free_data(context, datap);
  return code;
}

c_fn static krb5_error_code convert_to_enterprise(krb5_context context, krb5_principal princ, krb5_principal * eprinc_out) {
  krb5_error_code code;
  char * str;
  *eprinc_out = ((void *)0);
  code = krb5_unparse_name(context, princ, &str);
  if (code != 0)
    return code;
  code = krb5_parse_name_flags(context, str, 4 | 8, eprinc_out);
  krb5_free_unparsed_name(context, str);
  return code;
}

c_fn static krb5_error_code krb5_get_self_cred_from_kdc(krb5_context context, krb5_flags options, krb5_ccache ccache, krb5_creds * in_creds, krb5_data * subject_cert, krb5_data * user_realm, krb5_creds * * out_creds) {
  krb5_error_code code;
  krb5_principal tgs = ((void *)0);
  krb5_principal eprinc = ((void *)0);
  krb5_principal_data sprinc;
  krb5_creds tgtq;
  krb5_creds s4u_creds;
  krb5_creds * tgt = ((void *)0);
  krb5_creds * tgtptr;
  krb5_creds * referral_tgts[10];
  krb5_pa_s4u_x509_user s4u_user;
  int referral_count = 0;
  int i;
  krb5_flags kdcopt;
  memset(&tgtq, 0, (sizeof((tgtq))));
  memset(referral_tgts, 0, (sizeof((referral_tgts))));
  *out_creds = ((void *)0);
  memset(&s4u_user, 0, (sizeof((s4u_user))));
  if (in_creds->client != ((void *)0) && in_creds->client->length > 0) {
    if (in_creds->client->type == 10) {
      code = krb5_build_principal_ext(context, &s4u_user.user_id.user, user_realm->length, user_realm->data, in_creds->client->data[0].length, in_creds->client->data[0].data, 0);
      if (code != 0)
        goto cleanup;
      s4u_user.user_id.user->type = 10;
    } else {
      code = krb5_copy_principal(context, in_creds->client, &s4u_user.user_id.user);
      if (code != 0)
        goto cleanup;
    }
  } else {
    code = krb5_build_principal_ext(context, &s4u_user.user_id.user, user_realm->length, user_realm->data, 0);
    if (code != 0)
      goto cleanup;
  }
  if (subject_cert != ((void *)0))
    s4u_user.user_id.subject_cert = *subject_cert;
  s4u_user.user_id.options = 536870912;
  code = krb5int_tgtname(context, user_realm, &in_creds->server->realm, &tgs);
  if (code != 0)
    goto cleanup;
  tgtq.client = in_creds->server;
  tgtq.server = tgs;
  code = krb5_get_credentials(context, options, ccache, &tgtq, &tgt);
  if (code != 0)
    goto cleanup;
  tgtptr = tgt;
  code = convert_to_enterprise(context, in_creds->server, &eprinc);
  if (code != 0)
    goto cleanup;
  s4u_creds = *in_creds;
  s4u_creds.client = in_creds->server;
  kdcopt = 0;
  if (options & 4)
    kdcopt |= 65536;
  if (options & 16)
    kdcopt |= 1073741824;
  if (options & 32)
    kdcopt |= 32;
  for (referral_count = 0; referral_count < 10; referral_count++) {
    krb5_pa_data * * in_padata = ((void *)0);
    krb5_pa_data * * out_padata = ((void *)0);
    krb5_pa_data * * enc_padata = ((void *)0);
    krb5_keyblock * subkey = ((void *)0);
    in_padata = k5calloc(3, (sizeof(krb5_pa_data *)), &code);
    if (in_padata == ((void *)0))
      goto cleanup;
    in_padata[0] = k5alloc((sizeof(krb5_pa_data)), &code);
    if (in_padata[0] == ((void *)0)) {
      krb5_free_pa_data(context, in_padata);
      goto cleanup;
    }
    in_padata[0]->magic = (-1760647406L);
    in_padata[0]->pa_type = 130;
    in_padata[0]->length = 0;
    in_padata[0]->contents = ((void *)0);
    if (s4u_user.user_id.user != ((void *)0) && s4u_user.user_id.user->length) {
      code = build_pa_for_user(context, tgtptr, &s4u_user.user_id, &in_padata[1]);
      if (code == (-1765328206L))
        code = 0;
      if (code != 0) {
        krb5_free_pa_data(context, in_padata);
        goto cleanup;
      }
    }
    if (data_eq(tgtptr->server->data[1], in_creds->server->realm)) {
      s4u_creds.server = in_creds->server;
    } else {
      sprinc = *eprinc;
      sprinc.realm = tgtptr->server->data[1];
      s4u_creds.server = &sprinc;
    }
    code = krb5_get_cred_via_tkt_ext(context, tgtptr, 65536 | (tgtptr->ticket_flags & 1417674752) | kdcopt, tgtptr->addresses, in_padata, &s4u_creds, build_pa_s4u_x509_user, &s4u_user, &out_padata, &enc_padata, out_creds, &subkey);
    if (code != 0) {
      krb5_free_checksum_contents(context, &s4u_user.cksum);
      krb5_free_pa_data(context, in_padata);
      goto cleanup;
    }
    code = verify_s4u2self_reply(context, subkey, &s4u_user, out_padata, enc_padata, referral_count == 0);
    krb5_free_checksum_contents(context, &s4u_user.cksum);
    krb5_free_pa_data(context, in_padata);
    krb5_free_pa_data(context, out_padata);
    krb5_free_pa_data(context, enc_padata);
    krb5_free_keyblock(context, subkey);
    if (code != 0)
      goto cleanup;
    s4u_creds.authdata = ((void *)0);
    s4u_user.user_id.subject_cert = empty_data();
    if (krb5_principal_compare_any_realm(context, in_creds->server, (*out_creds)->server)) {
      if (!krb5_principal_compare(context, (*out_creds)->client, s4u_user.user_id.user))
        code = (-1765328237L);
      goto cleanup;
    } else
      if ((((*out_creds)->server)->length == 2 && data_eq_string(((*out_creds)->server)->data[0], "krbtgt"))) {
        krb5_data * r1 = &tgtptr->server->data[1];
        krb5_data * r2 = &(*out_creds)->server->data[1];
        if (data_eq(*r1, *r2)) {
          krb5_free_creds(context, *out_creds);
          *out_creds = ((void *)0);
          code = (-1765328167L);
          break;
        }
        for (i = 0; i < referral_count; i++) {
          if (krb5_principal_compare(context, (*out_creds)->server, referral_tgts[i]->server)) {
            code = (-1765328228L);
            goto cleanup;
          }
        }
        tgtptr = *out_creds;
        referral_tgts[referral_count] = *out_creds;
        *out_creds = ((void *)0);
      } else {
        krb5_free_creds(context, *out_creds);
        *out_creds = ((void *)0);
        code = (-1765328240L);
        break;
      }
  }
  cleanup:
  for (i = 0; i < 10; i++) {
    if (referral_tgts[i] != ((void *)0))
      krb5_free_creds(context, referral_tgts[i]);
  }
  krb5_free_principal(context, tgs);
  krb5_free_principal(context, eprinc);
  krb5_free_creds(context, tgt);
  krb5_free_principal(context, s4u_user.user_id.user);
  krb5_free_checksum_contents(context, &s4u_user.cksum);
  return code;
}

c_fn krb5_error_code krb5_get_credentials_for_user(krb5_context context, krb5_flags options, krb5_ccache ccache, krb5_creds * in_creds, krb5_data * subject_cert, krb5_creds * * out_creds) {
  krb5_error_code code;
  krb5_principal realm = ((void *)0);
  *out_creds = ((void *)0);
  if (options & 64) {
    code = 22;
    goto cleanup;
  }
  if (in_creds->client != ((void *)0)) {
    code = krb5_get_credentials(context, options | 2, ccache, in_creds, out_creds);
    if ((code != (-1765328243L) && code != (-1765328184L)) || (options & 2))
      goto cleanup;
  } else
    if (options & 2) {
      code = (-1765328243L);
      goto cleanup;
    }
  code = s4u_identify_user(context, in_creds, subject_cert, &realm);
  if (code != 0)
    goto cleanup;
  if (in_creds->client != ((void *)0) && in_creds->client->type == 10) {
    krb5_creds mcreds = *in_creds;
    mcreds.client = realm;
    code = krb5_get_credentials(context, options | 2, ccache, &mcreds, out_creds);
    if (code != (-1765328243L) && code != (-1765328184L))
      goto cleanup;
  }
  code = krb5_get_self_cred_from_kdc(context, options, ccache, in_creds, subject_cert, &realm->realm, out_creds);
  if (code != 0)
    goto cleanup;
  ((void)(sizeof((__assert_single_arg(*out_creds != ((void *)0))))), __c_stmt_expr({ if (*out_creds != ((void *)0)) { } else __assert_fail("*out_creds != NULL", "s4u_creds.c", 696, __PRETTY_FUNCTION__); }));
  if (in_creds->client == ((void *)0) || !krb5_principal_compare(context, in_creds->client, (*out_creds)->client)) {
    krb5_creds * old_creds;
    krb5_creds mcreds = *in_creds;
    mcreds.client = (*out_creds)->client;
    code = krb5_get_credentials(context, options | 2, ccache, &mcreds, &old_creds);
    if (code == 0) {
      krb5_free_creds(context, *out_creds);
      *out_creds = old_creds;
      options |= 8;
    } else
      if (code != (-1765328243L) && code != (-1765328184L)) {
        goto cleanup;
      }
  }
  code = krb5_copy_authdata(context, in_creds->authdata, &(*out_creds)->authdata);
  if (code)
    goto cleanup;
  if ((options & 8) == 0) {
    code = krb5_cc_store_cred(context, ccache, *out_creds);
    if (code != 0)
      goto cleanup;
  }
  cleanup:
  if (code != 0 && *out_creds != ((void *)0)) {
    krb5_free_creds(context, *out_creds);
    *out_creds = ((void *)0);
  }
  krb5_free_principal(context, realm);
  return code;
}

c_fn static krb5_error_code check_rbcd_support(krb5_context context, krb5_pa_data * * padata) {
  krb5_error_code code;
  krb5_pa_data * pa;
  krb5_pa_pac_options * pac_options;
  krb5_data der_pac_options;
  pa = krb5int_find_pa_data(context, padata, 167);
  if (pa == ((void *)0))
    return (-1765328368L);
  der_pac_options = make_data(pa->contents, pa->length);
  code = decode_krb5_pa_pac_options(&der_pac_options, &pac_options);
  if (code)
    return code;
  if (!(pac_options->options & 268435456))
    code = (-1765328368L);
  free(pac_options);
  return code;
}

c_fn static krb5_error_code add_rbcd_padata(krb5_context context, krb5_pa_data * * * in_padata) {
  krb5_error_code code;
  krb5_pa_pac_options pac_options;
  krb5_data * der_pac_options = ((void *)0);
  memset(&pac_options, 0, (sizeof((pac_options))));
  pac_options.options |= 268435456;
  code = encode_krb5_pa_pac_options(&pac_options, &der_pac_options);
  if (code)
    return code;
  code = k5_add_pa_data_from_data(in_padata, 167, der_pac_options);
  krb5_free_data(context, der_pac_options);
  return code;
}

c_fn static krb5_error_code get_client_tgt(krb5_context context, krb5_flags options, krb5_ccache ccache, krb5_principal client, krb5_creds * * tgt_out) {
  krb5_error_code code;
  krb5_principal tgs;
  krb5_creds mcreds;
  *tgt_out = ((void *)0);
  code = krb5int_tgtname(context, &client->realm, &client->realm, &tgs);
  if (code)
    return code;
  memset(&mcreds, 0, (sizeof((mcreds))));
  mcreds.client = client;
  mcreds.server = tgs;
  code = krb5_get_credentials(context, options, ccache, &mcreds, tgt_out);
  krb5_free_principal(context, tgs);
  return code;
}

c_fn static krb5_error_code normalize_server_princ(krb5_context context, const krb5_data * realm, krb5_principal req_server, krb5_principal * out_server) {
  krb5_error_code code;
  krb5_principal server;
  *out_server = ((void *)0);
  code = krb5_copy_principal(context, req_server, &server);
  if (code)
    return code;
  if (krb5_is_referral_realm(&server->realm)) {
    krb5_free_data_contents(context, &server->realm);
    code = krb5int_copy_data_contents(context, realm, &server->realm);
    if (code) {
      krb5_free_principal(context, server);
      return code;
    }
  }
  *out_server = server;
  return 0;
}

c_fn static krb5_error_code check_referral_path(krb5_context context, krb5_principal server, krb5_creds * * referral_list, int referral_count) {
  int i;
  for (i = 0; i < referral_count; i++) {
    if (krb5_principal_compare(context, server, referral_list[i]->server))
      return (-1765328228L);
  }
  return 0;
}

c_fn static krb5_error_code chase_referrals(krb5_context context, krb5_creds * in_creds, krb5_flags kdcopt, krb5_creds * * tgt_inout, krb5_creds * * creds_out) {
  krb5_error_code code;
  krb5_creds * referral_tgts[10] = { ((void *)0) };
  krb5_creds mcreds;
  krb5_creds * tgt;
  krb5_creds * tkt = ((void *)0);
  krb5_principal_data server;
  int referral_count = 0;
  int i;
  tgt = *tgt_inout;
  *tgt_inout = ((void *)0);
  *creds_out = ((void *)0);
  mcreds = *in_creds;
  server = *in_creds->server;
  mcreds.server = &server;
  for (referral_count = 0; referral_count < 10; referral_count++) {
    code = krb5_get_cred_via_tkt(context, tgt, kdcopt, tgt->addresses, &mcreds, &tkt);
    if (code)
      goto cleanup;
    if (krb5_principal_compare_any_realm(context, mcreds.server, tkt->server)) {
      *creds_out = tkt;
      *tgt_inout = tgt;
      tkt = tgt = ((void *)0);
      goto cleanup;
    }
    if (!((tkt->server)->length == 2 && data_eq_string((tkt->server)->data[0], "krbtgt"))) {
      code = (-1765328240L);
      goto cleanup;
    }
    if (data_eq(tgt->server->data[1], tkt->server->data[1])) {
      code = (-1765328167L);
      goto cleanup;
    }
    code = check_referral_path(context, tkt->server, referral_tgts, referral_count);
    if (code)
      goto cleanup;
    referral_tgts[referral_count] = tgt;
    tgt = tkt;
    tkt = ((void *)0);
    server.realm = tgt->server->data[1];
  }
  code = (-1765328237L);
  cleanup:
  for (i = 0; i < 10; i++)
    krb5_free_creds(context, referral_tgts[i]);
  krb5_free_creds(context, tkt);
  krb5_free_creds(context, tgt);
  return code;
}

c_fn static krb5_error_code get_tgt_to_target_realm(krb5_context context, krb5_creds * in_creds, krb5_flags req_kdcopt, krb5_creds * * tgt_inout) {
  krb5_error_code code;
  krb5_flags kdcopt;
  krb5_creds mcreds;
  krb5_creds * out;
  mcreds = *in_creds;
  mcreds.second_ticket = empty_data();
  kdcopt = ((*tgt_inout)->ticket_flags & 1417674752) | req_kdcopt;
  code = chase_referrals(context, &mcreds, kdcopt, tgt_inout, &out);
  krb5_free_creds(context, out);
  return code;
}

c_fn static krb5_error_code get_target_realm_proxy_tgt(krb5_context context, const krb5_data * realm, krb5_flags req_kdcopt, krb5_creds * * tgt_inout) {
  krb5_error_code code;
  krb5_creds mcreds;
  krb5_creds * out;
  krb5_principal tgs;
  krb5_flags flags;
  if (data_eq(*realm, (*tgt_inout)->server->data[1]))
    return 0;
  code = krb5int_tgtname(context, realm, &(*tgt_inout)->server->data[1], &tgs);
  if (code)
    return code;
  memset(&mcreds, 0, (sizeof((mcreds))));
  mcreds.client = (*tgt_inout)->client;
  mcreds.server = tgs;
  flags = req_kdcopt | ((*tgt_inout)->ticket_flags & 1417674752);
  code = chase_referrals(context, &mcreds, flags, tgt_inout, &out);
  krb5_free_principal(context, tgs);
  if (code)
    return code;
  krb5_free_creds(context, *tgt_inout);
  *tgt_inout = out;
  return 0;
}

c_fn static krb5_error_code get_proxy_cred_from_kdc(krb5_context context, krb5_flags options, krb5_ccache ccache, krb5_creds * in_creds, krb5_creds * * out_creds) {
  krb5_error_code code;
  krb5_flags flags;
  krb5_flags req_kdcopt = 0;
  krb5_principal server = ((void *)0);
  krb5_pa_data * * in_padata = ((void *)0);
  krb5_pa_data * * enc_padata = ((void *)0);
  krb5_creds mcreds;
  krb5_creds * tgt = ((void *)0);
  krb5_creds * tkt = ((void *)0);
  *out_creds = ((void *)0);
  if (in_creds->second_ticket.length == 0 || (options & 64) == 0)
    return 22;
  options &= ~64;
  code = get_client_tgt(context, options, ccache, in_creds->client, &tgt);
  if (code)
    goto cleanup;
  code = normalize_server_princ(context, &in_creds->client->realm, in_creds->server, &server);
  if (code)
    goto cleanup;
  code = add_rbcd_padata(context, &in_padata);
  if (code)
    goto cleanup;
  if (options & 4)
    req_kdcopt |= 65536;
  if (options & 16)
    req_kdcopt |= 1073741824;
  if (options & 32)
    req_kdcopt |= 32;
  mcreds = *in_creds;
  mcreds.server = server;
  flags = req_kdcopt | (tgt->ticket_flags & 1417674752) | 131072 | 65536;
  code = krb5_get_cred_via_tkt_ext(context, tgt, flags, tgt->addresses, in_padata, &mcreds, ((void *)0), ((void *)0), ((void *)0), &enc_padata, &tkt, ((void *)0));
  if (code == (-1765328353L) && !krb5_realm_compare(context, in_creds->client, server)) {
    krb5_set_error_message(context, code, dcgettext("mit-krb5", "Realm specified but S4U2Proxy must use referral realm", 5));
  }
  if (code)
    goto cleanup;
  if (!krb5_principal_compare_any_realm(context, server, tkt->server)) {
    if (!((tkt->server)->length == 2 && data_eq_string((tkt->server)->data[0], "krbtgt"))) {
      code = (-1765328240L);
      goto cleanup;
    }
    mcreds.authdata = ((void *)0);
    code = check_rbcd_support(context, enc_padata);
    if (code)
      goto cleanup;
    krb5_free_pa_data(context, enc_padata);
    enc_padata = ((void *)0);
    code = get_tgt_to_target_realm(context, &mcreds, req_kdcopt, &tgt);
    if (code)
      goto cleanup;
    code = get_target_realm_proxy_tgt(context, &tgt->server->data[1], req_kdcopt, &tkt);
    if (code)
      goto cleanup;
    krb5_free_data_contents(context, &server->realm);
    code = krb5int_copy_data_contents(context, &tgt->server->data[1], &server->realm);
    if (code)
      goto cleanup;
    mcreds.second_ticket = tkt->ticket;
    tkt->ticket = empty_data();
    krb5_free_creds(context, tkt);
    tkt = ((void *)0);
    flags = req_kdcopt | (tgt->ticket_flags & 1417674752) | 131072 | 65536;
    code = krb5_get_cred_via_tkt_ext(context, tgt, flags, tgt->addresses, in_padata, &mcreds, ((void *)0), ((void *)0), ((void *)0), &enc_padata, &tkt, ((void *)0));
    free(mcreds.second_ticket.data);
    if (code)
      goto cleanup;
    code = check_rbcd_support(context, enc_padata);
    if (code)
      goto cleanup;
    if (!krb5_principal_compare(context, server, tkt->server)) {
      code = (-1765328240L);
      goto cleanup;
    }
    krb5_free_data_contents(context, &tkt->second_ticket);
    code = krb5int_copy_data_contents(context, &in_creds->second_ticket, &tkt->second_ticket);
    if (code)
      goto cleanup;
  }
  code = krb5_copy_authdata(context, in_creds->authdata, &tkt->authdata);
  if (code)
    goto cleanup;
  *out_creds = tkt;
  tkt = ((void *)0);
  cleanup:
  krb5_free_creds(context, tgt);
  krb5_free_creds(context, tkt);
  krb5_free_principal(context, server);
  krb5_free_pa_data(context, in_padata);
  krb5_free_pa_data(context, enc_padata);
  return code;
}

c_fn krb5_error_code k5_get_proxy_cred_from_kdc(krb5_context context, krb5_flags options, krb5_ccache ccache, krb5_creds * in_creds, krb5_creds * * out_creds) {
  krb5_error_code code;
  krb5_const_principal canonprinc;
  krb5_creds copy;
  krb5_creds * creds;
  struct canonprinc iter = { in_creds->server, 1, 0, 0, 0, 0, { 0 }, { 0 } };
  *out_creds = ((void *)0);
  code = k5_get_cached_cred(context, options, ccache, in_creds, out_creds);
  if ((code != (-1765328243L) && code != (-1765328184L)) || options & 2)
    return code;
  copy = *in_creds;
  while ((code = k5_canonprinc(context, &iter, &canonprinc)) == 0 && canonprinc != ((void *)0)) {
    copy.server = (krb5_principal)canonprinc;
    code = get_proxy_cred_from_kdc(context, options, ccache, &copy, &creds);
    if (code != (-1765328377L))
      break;
  }
  if (!code && canonprinc == ((void *)0))
    code = (-1765328377L);
  free_canonprinc(&iter);
  if (code)
    return code;
  krb5_free_principal(context, creds->server);
  creds->server = ((void *)0);
  code = krb5_copy_principal(context, in_creds->server, &creds->server);
  if (code) {
    krb5_free_creds(context, creds);
    return code;
  }
  if (!(options & 8))
    (void)krb5_cc_store_cred(context, ccache, creds);
  *out_creds = creds;
  return 0;
}

c_fn krb5_error_code krb5_get_credentials_for_proxy(krb5_context context, krb5_flags options, krb5_ccache ccache, krb5_creds * in_creds, krb5_ticket * evidence_tkt, krb5_creds * * out_creds) {
  krb5_error_code code;
  krb5_data * evidence_tkt_data = ((void *)0);
  krb5_creds s4u_creds;
  *out_creds = ((void *)0);
  if (in_creds == ((void *)0) || in_creds->client == ((void *)0) || evidence_tkt == ((void *)0)) {
    code = 22;
    goto cleanup;
  }
  if (evidence_tkt->enc_part2 != ((void *)0) && !krb5_principal_compare(context, evidence_tkt->enc_part2->client, in_creds->client)) {
    code = 22;
    goto cleanup;
  }
  code = encode_krb5_ticket(evidence_tkt, &evidence_tkt_data);
  if (code != 0)
    goto cleanup;
  s4u_creds = *in_creds;
  s4u_creds.client = evidence_tkt->server;
  s4u_creds.second_ticket = *evidence_tkt_data;
  code = k5_get_proxy_cred_from_kdc(context, options | 64, ccache, &s4u_creds, out_creds);
  if (code != 0)
    goto cleanup;
  if (!krb5_principal_compare(context, in_creds->client, (*out_creds)->client)) {
    code = (-1765328237L);
    goto cleanup;
  }
  cleanup:
  if (*out_creds != ((void *)0) && code != 0) {
    krb5_free_creds(context, *out_creds);
    *out_creds = ((void *)0);
  }
  if (evidence_tkt_data != ((void *)0))
    krb5_free_data(context, evidence_tkt_data);
  return code;
}

c_tu_end sourceTU

end Krb5.LibKrb5Krb.S4uCreds
