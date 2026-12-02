import C99.DSL

set_option maxRecDepth 2000000
set_option maxHeartbeats 0

namespace Krb5.LibKadm5Clnt.ClientInit

open C99

c_tu_begin sourceTU "src/lib/kadm5/clnt/client_init.c"


c_typedef unsigned int __u_int;

c_typedef unsigned char __uint8_t;

c_typedef unsigned short __uint16_t;

c_typedef int __int32_t;

c_typedef unsigned int __uint32_t;

c_typedef unsigned long __uint64_t;

c_typedef long __off_t;

c_typedef long __off64_t;

c_typedef long __time_t;

c_typedef long __suseconds_t;

c_typedef long __ssize_t;

c_typedef char * __caddr_t;

c_typedef unsigned int __socklen_t;

c_typedef __u_int u_int;

c_typedef __ssize_t ssize_t;

c_typedef __caddr_t caddr_t;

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

c_struct timeval {
  __time_t tv_sec;
  __suseconds_t tv_usec;
};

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

c_pp "extern char * strdup(const char *) __attribute__((nothrow, malloc, nonnull(1)));"
c_proto extern char * strdup(const char * __s);

c_pp "extern char * strstr(const char *, const char *) __attribute__((nothrow, pure, nonnull(1, 2)));"
c_proto extern char * strstr(const char * __haystack, const char * __needle);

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

c_pp "extern int snprintf(char *restrict, size_t, const char *restrict, ...) __attribute__((nothrow));"
c_proto extern int snprintf(char * __s, size_t __maxlen, const char * __format, ...);

c_pp "extern int asprintf(char **restrict, const char *restrict, ...) __attribute__((nothrow));"
c_proto extern int asprintf(char * * __ptr, const char * __fmt, ...);

c_struct iovec {
  void * iov_base;
  size_t iov_len;
};

c_typedef __socklen_t socklen_t;

c_proto extern int close(int __fd);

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

c_typedef krb5_int32 krb5_authdatatype;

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

c_typedef void * krb5_pointer;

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

c_struct _krb5_keyblock {
  krb5_magic magic;
  krb5_enctype enctype;
  unsigned int length;
  krb5_octet * contents;
};

c_typedef struct _krb5_keyblock krb5_keyblock;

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

c_fwd struct _krb5_ccache;

c_typedef struct _krb5_ccache * krb5_ccache;

c_proto const char * krb5_cc_get_name(krb5_context context, krb5_ccache cache);

c_proto krb5_error_code krb5_cc_initialize(krb5_context context, krb5_ccache cache, krb5_principal principal);

c_proto krb5_error_code krb5_cc_destroy(krb5_context context, krb5_ccache cache);

c_proto krb5_error_code krb5_cc_close(krb5_context context, krb5_ccache cache);

c_proto krb5_error_code krb5_cc_retrieve_cred(krb5_context context, krb5_ccache cache, krb5_flags flags, krb5_creds * mcreds, krb5_creds * creds);

c_proto const char * krb5_cc_get_type(krb5_context context, krb5_ccache cache);

c_typedef krb5_pointer krb5_kt_cursor;

c_struct krb5_keytab_entry_st {
  krb5_magic magic;
  krb5_principal principal;
  krb5_timestamp timestamp;
  krb5_kvno vno;
  krb5_keyblock key;
};

c_typedef struct krb5_keytab_entry_st krb5_keytab_entry;

c_fwd struct _krb5_kt;

c_typedef struct _krb5_kt * krb5_keytab;

c_proto krb5_error_code krb5_kt_close(krb5_context context, krb5_keytab keytab);

c_proto krb5_error_code krb5_init_context(krb5_context * context);

c_proto krb5_error_code krb5_parse_name(krb5_context context, const char * name, krb5_principal * principal_out);

c_proto krb5_error_code krb5_parse_name_flags(krb5_context context, const char * name, int flags, krb5_principal * principal_out);

c_proto krb5_error_code krb5_set_principal_realm(krb5_context context, krb5_principal principal, const char * realm);

c_proto krb5_error_code krb5_kt_resolve(krb5_context context, const char * name, krb5_keytab * ktid);

c_proto krb5_error_code krb5_cc_resolve(krb5_context context, const char * name, krb5_ccache * cache);

c_proto void krb5_free_principal(krb5_context context, krb5_principal val);

c_proto void krb5_free_cred_contents(krb5_context context, krb5_creds * val);

c_struct _krb5_prompt {
  char * prompt;
  int hidden;
  krb5_data * reply;
};

c_typedef struct _krb5_prompt krb5_prompt;

c_typedef krb5_error_code (*krb5_prompter_fct)(krb5_context, void *, const char *, const char *, int, krb5_prompt *);

c_proto krb5_error_code krb5_prompter_posix(krb5_context context, void * data, const char * name, const char * banner, int num_prompts, krb5_prompt * prompts);

c_struct _krb5_get_init_creds_opt {
  krb5_flags flags;
  krb5_deltat tkt_life;
  krb5_deltat renew_life;
  int forwardable;
  int proxiable;
  krb5_enctype * etype_list;
  int etype_list_length;
  krb5_address * * address_list;
  krb5_preauthtype * preauth_list;
  int preauth_list_length;
  krb5_data * salt;
};

c_typedef struct _krb5_get_init_creds_opt krb5_get_init_creds_opt;

c_proto krb5_error_code krb5_get_init_creds_opt_alloc(krb5_context context, krb5_get_init_creds_opt * * opt);

c_proto void krb5_get_init_creds_opt_free(krb5_context context, krb5_get_init_creds_opt * opt);

c_proto void krb5_get_init_creds_opt_set_forwardable(krb5_get_init_creds_opt * opt, int forwardable);

c_proto void krb5_get_init_creds_opt_set_proxiable(krb5_get_init_creds_opt * opt, int proxiable);

c_proto void krb5_get_init_creds_opt_set_anonymous(krb5_get_init_creds_opt * opt, int anonymous);

c_proto krb5_error_code krb5_get_init_creds_opt_set_out_ccache(krb5_context context, krb5_get_init_creds_opt * opt, krb5_ccache ccache);

c_proto krb5_error_code krb5_get_init_creds_password(krb5_context context, krb5_creds * creds, krb5_principal client, const char * password, krb5_prompter_fct prompter, void * data, krb5_deltat start_time, const char * in_tkt_service, krb5_get_init_creds_opt * k5_gic_options);

c_proto krb5_error_code krb5_get_init_creds_keytab(krb5_context context, krb5_creds * creds, krb5_principal client, krb5_keytab arg_keytab, krb5_deltat start_time, const char * in_tkt_service, krb5_get_init_creds_opt * k5_gic_options);

c_typedef krb5_int32 krb5_prompt_type;

c_struct _krb5_trace_info {
  const char * message;
};

c_typedef struct _krb5_trace_info krb5_trace_info;

c_typedef void (*krb5_trace_callback)(krb5_context, const krb5_trace_info *, void *);

c_typedef krb5_error_code (*krb5_pre_send_fn)(krb5_context, void *, const krb5_data *, const krb5_data *, krb5_data * *, krb5_data * *);

c_typedef krb5_error_code (*krb5_post_recv_fn)(krb5_context, void *, krb5_error_code, const krb5_data *, const krb5_data *, const krb5_data *, krb5_data * *);

c_typedef struct _profile_t * profile_t;

c_enum __socket_type {
  SOCK_STREAM = 1,
  SOCK_DGRAM = 2,
  SOCK_RAW = 3,
  SOCK_RDM = 4,
  SOCK_SEQPACKET = 5,
  SOCK_DCCP = 6,
  SOCK_PACKET = 10,
  SOCK_CLOEXEC = 524288,
  SOCK_NONBLOCK = 2048
};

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

c_pp "extern int socket(int, int, int) __attribute__((nothrow));"
c_proto extern int socket(int __domain, int __type, int __protocol);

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

c_struct addrinfo {
  int ai_flags;
  int ai_family;
  int ai_socktype;
  int ai_protocol;
  socklen_t ai_addrlen;
  struct sockaddr * ai_addr;
  char * ai_canonname;
  struct addrinfo * ai_next;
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

c_struct _krb5_kt_ops {
  krb5_magic magic;
  char * prefix;
  krb5_error_code (*resolve)(krb5_context, const char *, krb5_keytab *);
  krb5_error_code (*get_name)(krb5_context, krb5_keytab, char *, unsigned int);
  krb5_error_code (*close)(krb5_context, krb5_keytab);
  krb5_error_code (*get)(krb5_context, krb5_keytab, krb5_const_principal, krb5_kvno, krb5_enctype, krb5_keytab_entry *);
  krb5_error_code (*start_seq_get)(krb5_context, krb5_keytab, krb5_kt_cursor *);
  krb5_error_code (*get_next)(krb5_context, krb5_keytab, krb5_keytab_entry *, krb5_kt_cursor *);
  krb5_error_code (*end_get)(krb5_context, krb5_keytab, krb5_kt_cursor *);
  krb5_error_code (*add)(krb5_context, krb5_keytab, krb5_keytab_entry *);
  krb5_error_code (*remove)(krb5_context, krb5_keytab, krb5_keytab_entry *);
};

c_struct _krb5_kt {
  krb5_magic magic;
  const struct _krb5_kt_ops * ops;
  krb5_pointer data;
};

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

c_proto extern int krb5int_getaddrinfo(const char * node, const char * service, const struct addrinfo * hints, struct addrinfo * * aip);

c_proto extern void krb5int_freeaddrinfo(struct addrinfo * ai);

c_typedef uint32_t rpcprog_t;

c_typedef uint32_t rpcvers_t;

c_typedef uint32_t rpcproc_t;

c_typedef int32_t rpc_inline_t;

c_typedef int bool_t;

c_typedef int enum_t;

c_enum xdr_op { XDR_ENCODE = 0, XDR_DECODE = 1, XDR_FREE = 2 };

c_fwd struct xdr_ops;

c_fwd struct XDR;

c_struct xdr_ops {
  bool_t (*x_getlong)(struct XDR *, long *);
  bool_t (*x_putlong)(struct XDR *, long *);
  bool_t (*x_getbytes)(struct XDR *, caddr_t, u_int);
  bool_t (*x_putbytes)(struct XDR *, caddr_t, u_int);
  u_int (*x_getpostn)(struct XDR *);
  bool_t (*x_setpostn)(struct XDR *, u_int);
  rpc_inline_t * (*x_inline)(struct XDR *, int);
  void (*x_destroy)(struct XDR *);
};

c_struct XDR {
  enum xdr_op x_op;
  struct xdr_ops * x_ops;
  caddr_t x_public;
  void * x_private;
  caddr_t x_base;
  int x_handy;
};

c_typedef struct XDR XDR;

c_typedef bool_t (*xdrproc_t)(XDR *, void *);

c_enum auth_stat {
  AUTH_OK = 0,
  AUTH_BADCRED = 1,
  AUTH_REJECTEDCRED = 2,
  AUTH_BADVERF = 3,
  AUTH_REJECTEDVERF = 4,
  AUTH_TOOWEAK = 5,
  AUTH_INVALIDRESP = 6,
  AUTH_FAILED = 7,
  RPCSEC_GSS_CREDPROBLEM = 13,
  RPCSEC_GSS_CTXPROBLEM = 14
};

c_union des_block {
  char c[8];
};

c_struct opaque_auth {
  enum_t oa_flavor;
  caddr_t oa_base;
  u_int oa_length;
};

c_fwd struct rpc_msg;

c_fwd struct auth_ops;

c_fwd struct AUTH;

c_struct auth_ops {
  void (*ah_nextverf)(struct AUTH *);
  int (*ah_marshal)(struct AUTH *, XDR *);
  int (*ah_validate)(struct AUTH *, struct opaque_auth *);
  int (*ah_refresh)(struct AUTH *, struct rpc_msg *);
  void (*ah_destroy)(struct AUTH *);
  int (*ah_wrap)(struct AUTH *, XDR *, xdrproc_t, caddr_t);
  int (*ah_unwrap)(struct AUTH *, XDR *, xdrproc_t, caddr_t);
};

c_struct AUTH {
  struct opaque_auth ah_cred;
  struct opaque_auth ah_verf;
  union des_block ah_key;
  struct auth_ops * ah_ops;
  void * ah_private;
};

c_typedef struct AUTH AUTH;

c_enum clnt_stat {
  RPC_SUCCESS = 0,
  RPC_CANTENCODEARGS = 1,
  RPC_CANTDECODERES = 2,
  RPC_CANTSEND = 3,
  RPC_CANTRECV = 4,
  RPC_TIMEDOUT = 5,
  RPC_VERSMISMATCH = 6,
  RPC_AUTHERROR = 7,
  RPC_PROGUNAVAIL = 8,
  RPC_PROGVERSMISMATCH = 9,
  RPC_PROCUNAVAIL = 10,
  RPC_CANTDECODEARGS = 11,
  RPC_SYSTEMERROR = 12,
  RPC_UNKNOWNHOST = 13,
  RPC_UNKNOWNPROTO = 17,
  RPC_PMAPFAILURE = 14,
  RPC_PROGNOTREGISTERED = 15,
  RPC_FAILED = 16
};

c_struct rpc_err {
  enum clnt_stat re_status;
  union {
    int RE_errno;
    enum auth_stat RE_why;
    struct {
      rpcvers_t low;
      rpcvers_t high;
    } RE_vers;
    struct {
      int32_t s1;
      int32_t s2;
    } RE_lb;
  } ru;
};

c_fwd struct clnt_ops;

c_fwd struct CLIENT;

c_struct clnt_ops {
  enum clnt_stat (*cl_call)(struct CLIENT *, rpcproc_t, xdrproc_t, void *, xdrproc_t, void *, struct timeval);
  void (*cl_abort)(struct CLIENT *);
  void (*cl_geterr)(struct CLIENT *, struct rpc_err *);
  bool_t (*cl_freeres)(struct CLIENT *, xdrproc_t, void *);
  void (*cl_destroy)(struct CLIENT *);
  bool_t (*cl_control)(struct CLIENT *, int, void *);
};

c_struct CLIENT {
  AUTH * cl_auth;
  struct clnt_ops * cl_ops;
  void * cl_private;
};

c_typedef struct CLIENT CLIENT;

c_proto extern CLIENT * gssrpc_clnttcp_create(struct sockaddr_in * arg0, rpcprog_t arg1, rpcvers_t arg2, int * arg3, u_int arg4, u_int arg5);

c_enum msg_type { CALL = 0, REPLY = 1 };

c_enum reply_stat { MSG_ACCEPTED = 0, MSG_DENIED = 1 };

c_enum accept_stat {
  SUCCESS = 0,
  PROG_UNAVAIL = 1,
  PROG_MISMATCH = 2,
  PROC_UNAVAIL = 3,
  GARBAGE_ARGS = 4,
  SYSTEM_ERR = 5
};

c_enum reject_stat { RPC_MISMATCH = 0, AUTH_ERROR = 1 };

c_struct accepted_reply {
  struct opaque_auth ar_verf;
  enum accept_stat ar_stat;
  union {
    struct {
      rpcvers_t low;
      rpcvers_t high;
    } AR_versions;
    struct {
      caddr_t where;
      xdrproc_t proc;
    } AR_results;
  } ru;
};

c_struct rejected_reply {
  enum reject_stat rj_stat;
  union {
    struct {
      rpcvers_t low;
      rpcvers_t high;
    } RJ_versions;
    enum auth_stat RJ_why;
  } ru;
};

c_struct reply_body {
  enum reply_stat rp_stat;
  union {
    struct accepted_reply RP_ar;
    struct rejected_reply RP_dr;
  } ru;
};

c_struct call_body {
  rpcvers_t cb_rpcvers;
  rpcprog_t cb_prog;
  rpcvers_t cb_vers;
  rpcproc_t cb_proc;
  struct opaque_auth cb_cred;
  struct opaque_auth cb_verf;
};

c_struct rpc_msg {
  uint32_t rm_xid;
  enum msg_type rm_direction;
  union {
    struct call_body RM_cmb;
    struct reply_body RM_rmb;
  } ru;
};

c_fwd struct gss_name_struct;

c_typedef struct gss_name_struct * gss_name_t;

c_fwd struct gss_cred_id_struct;

c_typedef struct gss_cred_id_struct * gss_cred_id_t;

c_typedef uint32_t gss_uint32;

c_typedef gss_uint32 OM_uint32;

c_struct gss_OID_desc_struct {
  OM_uint32 length;
  void * elements;
};

c_typedef struct gss_OID_desc_struct * gss_OID;

c_struct gss_OID_set_desc_struct {
  size_t count;
  gss_OID elements;
};

c_typedef struct gss_OID_set_desc_struct * gss_OID_set;

c_struct gss_buffer_desc_struct {
  size_t length;
  void * value;
};

c_typedef struct gss_buffer_desc_struct gss_buffer_desc;

c_typedef struct gss_buffer_desc_struct * gss_buffer_t;

c_typedef OM_uint32 gss_qop_t;

c_typedef int gss_cred_usage_t;

c_proto OM_uint32 gss_acquire_cred(OM_uint32 * arg0, gss_name_t arg1, OM_uint32 arg2, gss_OID_set arg3, gss_cred_usage_t arg4, gss_cred_id_t * arg5, gss_OID_set * arg6, OM_uint32 * arg7);

c_proto OM_uint32 gss_release_cred(OM_uint32 * arg0, gss_cred_id_t * arg1);

c_proto OM_uint32 gss_import_name(OM_uint32 * arg0, gss_buffer_t arg1, gss_OID arg2, gss_name_t * arg3);

c_proto OM_uint32 gss_release_name(OM_uint32 * arg0, gss_name_t * arg1);

c_typedef enum { RPCSEC_GSS_SVC_NONE = 1, RPCSEC_GSS_SVC_INTEGRITY = 2, RPCSEC_GSS_SVC_PRIVACY = 3 } rpc_gss_svc_t;

c_struct rpc_gss_sec {
  gss_OID mech;
  gss_qop_t qop;
  rpc_gss_svc_t svc;
  gss_cred_id_t cred;
  uint32_t req_flags;
};

c_proto AUTH * gssrpc_authgss_create(CLIENT * arg0, gss_name_t arg1, struct rpc_gss_sec * arg2);

c_struct __krb5_key_salt_tuple {
  krb5_enctype ks_enctype;
  krb5_int32 ks_salttype;
};

c_typedef struct __krb5_key_salt_tuple krb5_key_salt_tuple;

c_proto extern void initialize_ovk_error_table(void);

c_proto extern void initialize_ovku_error_table(void);

c_typedef long kadm5_ret_t;

c_struct _kadm5_config_params {
  long mask;
  char * realm;
  int kadmind_port;
  int kpasswd_port;
  char * admin_server;
  char * dbname;
  char * acl_file;
  char * dict_file;
  int mkey_from_kbd;
  char * stash_file;
  char * mkey_name;
  krb5_enctype enctype;
  krb5_deltat max_life;
  krb5_deltat max_rlife;
  krb5_timestamp expiration;
  krb5_flags flags;
  krb5_key_salt_tuple * keysalts;
  krb5_int32 num_keysalts;
  krb5_kvno kvno;
  bool_t iprop_enabled;
  uint32_t iprop_ulogsize;
  krb5_deltat iprop_poll_time;
  char * iprop_logfile;
  int iprop_port;
  int iprop_resync_timeout;
  char * kadmind_listen;
  char * kpasswd_listen;
  char * iprop_listen;
};

c_typedef struct _kadm5_config_params kadm5_config_params;

c_proto krb5_error_code kadm5_get_config_params(krb5_context context, int use_kdc_config, kadm5_config_params * params_in, kadm5_config_params * params_out);

c_proto krb5_error_code kadm5_free_config_params(krb5_context context, kadm5_config_params * params);

c_proto krb5_error_code kadm5_get_admin_service_name(krb5_context arg0, char * arg1, char * arg2, size_t arg3);

c_proto kadm5_ret_t kadm5_init(krb5_context context, char * client_name, char * pass, char * service_name, kadm5_config_params * params, krb5_ui_4 struct_version, krb5_ui_4 api_version, char * * db_args, void * * server_handle);

c_proto kadm5_ret_t kadm5_init_anonymous(krb5_context context, char * client_name, char * service_name, kadm5_config_params * params, krb5_ui_4 struct_version, krb5_ui_4 api_version, char * * db_args, void * * server_handle);

c_proto kadm5_ret_t kadm5_init_with_password(krb5_context context, char * client_name, char * pass, char * service_name, kadm5_config_params * params, krb5_ui_4 struct_version, krb5_ui_4 api_version, char * * db_args, void * * server_handle);

c_proto kadm5_ret_t kadm5_init_with_skey(krb5_context context, char * client_name, char * keytab, char * service_name, kadm5_config_params * params, krb5_ui_4 struct_version, krb5_ui_4 api_version, char * * db_args, void * * server_handle);

c_proto kadm5_ret_t kadm5_init_with_creds(krb5_context context, char * client_name, krb5_ccache cc, char * service_name, kadm5_config_params * params, krb5_ui_4 struct_version, krb5_ui_4 api_version, char * * db_args, void * * server_handle);

c_proto kadm5_ret_t kadm5_lock(void * server_handle);

c_proto kadm5_ret_t kadm5_unlock(void * server_handle);

c_proto kadm5_ret_t kadm5_flush(void * server_handle);

c_proto kadm5_ret_t kadm5_destroy(void * server_handle);

c_proto krb5_error_code kadm5_init_krb5_context(krb5_context * arg0);

c_proto krb5_error_code kadm5_init_iprop(void * server_handle, char * * db_args);

c_struct generic_ret {
  krb5_ui_4 api_version;
  kadm5_ret_t code;
};

c_typedef struct generic_ret generic_ret;

c_proto extern enum clnt_stat init_2(void * arg0, generic_ret * arg1, CLIENT * arg2);

c_proto int _kadm5_check_handle(void * handle);

c_struct _kadm5_server_handle_t {
  krb5_ui_4 magic_number;
  krb5_ui_4 struct_version;
  krb5_ui_4 api_version;
  char * cache_name;
  int destroy_cache;
  CLIENT * clnt;
  int client_socket;
  krb5_context context;
  gss_cred_id_t cred;
  kadm5_config_params params;
  struct _kadm5_server_handle_t * lhandle;
};

c_typedef struct _kadm5_server_handle_t * kadm5_server_handle_t;

c_global extern const gss_OID gss_mech_krb5;

c_global extern const gss_OID gss_nt_krb5_principal;

c_proto OM_uint32 gss_krb5_ccache_name(OM_uint32 * minor_status, const char * name, const char * * out_name);

c_proto AUTH * gssrpc_auth_gssapi_create(CLIENT * clnt, OM_uint32 * major_status, OM_uint32 * minor_status, gss_cred_id_t claimant_cred_handle, gss_name_t target_name, gss_OID mech_type, OM_uint32 req_flags, OM_uint32 time_req, gss_OID * actual_mech_type, OM_uint32 * ret_flags, OM_uint32 * time_rec);

c_enum init_type { INIT_PASS, INIT_SKEY, INIT_CREDS, INIT_ANONYMOUS };

c_proto static kadm5_ret_t init_any(krb5_context context, char * client_name, enum init_type init_type, char * pass, krb5_ccache ccache_in, char * service_name, kadm5_config_params * params, krb5_ui_4 struct_version, krb5_ui_4 api_version, char * * db_args, void * * server_handle);

c_proto static kadm5_ret_t get_init_creds(kadm5_server_handle_t handle, krb5_principal client, enum init_type init_type, char * pass, krb5_ccache ccache_in, char * svcname_in, char * realm, krb5_principal * server_out);

c_proto static kadm5_ret_t gic_iter(kadm5_server_handle_t handle, enum init_type init_type, krb5_ccache ccache, krb5_principal client, char * pass, char * svcname, char * realm, krb5_principal * server_out);

c_proto static kadm5_ret_t connect_to_server(const char * hostname, int port, int * fd);

c_proto static kadm5_ret_t setup_gss(kadm5_server_handle_t handle, kadm5_config_params * params_in, krb5_principal client, krb5_principal server);

c_proto static void rpc_auth(kadm5_server_handle_t handle, kadm5_config_params * params_in, gss_cred_id_t gss_client_creds, gss_name_t gss_target);

c_fn kadm5_ret_t kadm5_init_with_creds(krb5_context context, char * client_name, krb5_ccache ccache, char * service_name, kadm5_config_params * params, krb5_ui_4 struct_version, krb5_ui_4 api_version, char * * db_args, void * * server_handle) {
  return init_any(context, client_name, INIT_CREDS, ((void *)0), ccache, service_name, params, struct_version, api_version, db_args, server_handle);
}

c_fn kadm5_ret_t kadm5_init_with_password(krb5_context context, char * client_name, char * pass, char * service_name, kadm5_config_params * params, krb5_ui_4 struct_version, krb5_ui_4 api_version, char * * db_args, void * * server_handle) {
  return init_any(context, client_name, INIT_PASS, pass, ((void *)0), service_name, params, struct_version, api_version, db_args, server_handle);
}

c_fn kadm5_ret_t kadm5_init_anonymous(krb5_context context, char * client_name, char * service_name, kadm5_config_params * params, krb5_ui_4 struct_version, krb5_ui_4 api_version, char * * db_args, void * * server_handle) {
  return init_any(context, client_name, INIT_ANONYMOUS, ((void *)0), ((void *)0), service_name, params, struct_version, api_version, db_args, server_handle);
}

c_fn kadm5_ret_t kadm5_init(krb5_context context, char * client_name, char * pass, char * service_name, kadm5_config_params * params, krb5_ui_4 struct_version, krb5_ui_4 api_version, char * * db_args, void * * server_handle) {
  return init_any(context, client_name, INIT_PASS, pass, ((void *)0), service_name, params, struct_version, api_version, db_args, server_handle);
}

c_fn kadm5_ret_t kadm5_init_with_skey(krb5_context context, char * client_name, char * keytab, char * service_name, kadm5_config_params * params, krb5_ui_4 struct_version, krb5_ui_4 api_version, char * * db_args, void * * server_handle) {
  return init_any(context, client_name, INIT_SKEY, keytab, ((void *)0), service_name, params, struct_version, api_version, db_args, server_handle);
}

c_fn static kadm5_ret_t free_handle(kadm5_server_handle_t handle) {
  kadm5_ret_t ret = 0;
  OM_uint32 minor_stat;
  krb5_ccache ccache;
  if (handle == ((void *)0))
    return 0;
  if (handle->destroy_cache && handle->cache_name != ((void *)0)) {
    ret = krb5_cc_resolve(handle->context, handle->cache_name, &ccache);
    if (!ret)
      ret = krb5_cc_destroy(handle->context, ccache);
  }
  free(handle->cache_name);
  (void)gss_release_cred(&minor_stat, &handle->cred);
  if (handle->clnt != ((void *)0) && handle->clnt->cl_auth != ((void *)0))
    ((*((handle->clnt->cl_auth)->ah_ops->ah_destroy))(handle->clnt->cl_auth));
  if (handle->clnt != ((void *)0))
    ((*(handle->clnt)->cl_ops->cl_destroy)(handle->clnt));
  if (handle->client_socket != -1)
    close(handle->client_socket);
  free(handle->lhandle);
  kadm5_free_config_params(handle->context, &handle->params);
  free(handle);
  return ret;
}

c_fn static kadm5_ret_t init_any(krb5_context context, char * client_name, enum init_type init_type, char * pass, krb5_ccache ccache_in, char * service_name, kadm5_config_params * params_in, krb5_ui_4 struct_version, krb5_ui_4 api_version, char * * db_args, void * * server_handle) {
  int fd = -1;
  krb5_boolean iprop_enable;
  int port;
  rpcprog_t rpc_prog;
  rpcvers_t rpc_vers;
  krb5_principal client = ((void *)0);
  krb5_principal server = ((void *)0);
  struct timeval timeout;
  kadm5_server_handle_t handle = ((void *)0);
  kadm5_config_params params_local;
  krb5_error_code code;
  generic_ret r = { 0, 0 };
  initialize_ovk_error_table();
  initialize_ovku_error_table();
  if (server_handle == ((void *)0) || client_name == ((void *)0))
    return 22;
  {
    if ((struct_version & 4294967040U) != 305419776)
      return (43787552L);
    if (struct_version < (305419776 | 1))
      return (43787553L);
    if (struct_version > (305419776 | 1))
      return (43787554L);
    if ((api_version & 4294967040U) != 305420032)
      return (43787555L);
    if (api_version < (305420032 | 2))
      return (43787556L);
    if (api_version > (305420032 | 4))
      return (43787558L);
  }
  ;
  handle = k5alloc((sizeof((*handle))), &code);
  if (handle == ((void *)0))
    goto cleanup;
  handle->lhandle = k5alloc((sizeof((*handle))), &code);
  if (handle->lhandle == ((void *)0))
    goto cleanup;
  handle->magic_number = 305420288;
  handle->struct_version = struct_version;
  handle->api_version = api_version;
  handle->clnt = 0;
  handle->client_socket = -1;
  handle->cache_name = 0;
  handle->destroy_cache = 0;
  handle->context = 0;
  handle->cred = ((gss_cred_id_t)0);
  *handle->lhandle = *handle;
  handle->lhandle->api_version = (305420032 | 4);
  handle->lhandle->struct_version = (305419776 | 1);
  handle->lhandle->lhandle = handle->lhandle;
  handle->context = context;
  memset(&params_local, 0, (sizeof((params_local))));
  code = kadm5_get_config_params(handle->context, 0, params_in, &handle->params);
  if (code)
    goto cleanup;
  if ((handle->params.mask & (1 | 65536 | 16384)) != (1 | 65536 | 16384)) {
    code = (43787574L);
    goto cleanup;
  }
  code = krb5_parse_name(handle->context, client_name, &client);
  if (code)
    goto cleanup;
  if ((init_type == INIT_SKEY && client->realm.length == 0) || (client->length == 2 && data_eq_string(client->data[0], "kiprop")))
    client->type = 3;
  code = get_init_creds(handle, client, init_type, pass, ccache_in, service_name, handle->params.realm, &server);
  if (code)
    goto cleanup;
  iprop_enable = (service_name != ((void *)0) && strstr(service_name, "kiprop") != ((void *)0) && strstr(client_name, "kiprop") != ((void *)0));
  if (iprop_enable) {
    port = handle->params.iprop_port;
    rpc_prog = 100423;
    rpc_vers = 1;
  } else {
    port = handle->params.kadmind_port;
    rpc_prog = 2112;
    rpc_vers = 2;
  }
  code = connect_to_server(handle->params.admin_server, port, &fd);
  if (code)
    goto cleanup;
  handle->clnt = gssrpc_clnttcp_create(((void *)0), rpc_prog, rpc_vers, &fd, 0, 0);
  if (handle->clnt == ((void *)0)) {
    code = (43787528L);
    goto cleanup;
  }
  timeout.tv_sec = 3600;
  timeout.tv_usec = 0;
  (void)((*(handle->clnt)->cl_ops->cl_control)(handle->clnt, 1, &timeout));
  handle->client_socket = fd;
  handle->lhandle->clnt = handle->clnt;
  handle->lhandle->client_socket = fd;
  code = setup_gss(handle, params_in, (init_type == INIT_CREDS) ? client : ((void *)0), server);
  if (code)
    goto cleanup;
  if (iprop_enable) {
    code = 0;
    *server_handle = handle;
    handle = ((void *)0);
    goto cleanup;
  }
  if (init_2(&handle->api_version, &r, handle->clnt)) {
    code = (43787528L);
    goto cleanup;
  }
  if (r.code == (43787559L) && handle->api_version == (305420032 | 4)) {
    handle->api_version = (305420032 | 3);
    memset(&r, 0, (sizeof(generic_ret)));
    if (init_2(&handle->api_version, &r, handle->clnt)) {
      code = (43787528L);
      goto cleanup;
    }
  }
  if (r.code == (43787559L) && handle->api_version == (305420032 | 3)) {
    handle->api_version = (305420032 | 2);
    memset(&r, 0, (sizeof(generic_ret)));
    if (init_2(&handle->api_version, &r, handle->clnt)) {
      code = (43787528L);
      goto cleanup;
    }
  }
  if (r.code) {
    code = r.code;
    goto cleanup;
  }
  *server_handle = handle;
  handle = ((void *)0);
  cleanup:
  krb5_free_principal(context, client);
  krb5_free_principal(context, server);
  (void)free_handle(handle);
  return code;
}

c_fn static kadm5_ret_t get_init_creds(kadm5_server_handle_t handle, krb5_principal client, enum init_type init_type, char * pass, krb5_ccache ccache_in, char * svcname_in, char * realm, krb5_principal * server_out) {
  kadm5_ret_t code;
  krb5_ccache ccache = ((void *)0);
  char * svcname;
  char svcbuf[8192];
  *server_out = ((void *)0);
  if (init_type == INIT_CREDS) {
    ccache = ccache_in;
    if (asprintf(&handle->cache_name, "%s:%s", krb5_cc_get_type(handle->context, ccache), krb5_cc_get_name(handle->context, ccache)) < 0) {
      handle->cache_name = ((void *)0);
      code = 12;
      goto error;
    }
  } else {
    static int counter = 0;
    if (asprintf(&handle->cache_name, "MEMORY:kadm5_%u", counter++) < 0) {
      handle->cache_name = ((void *)0);
      code = 12;
      goto error;
    }
    code = krb5_cc_resolve(handle->context, handle->cache_name, &ccache);
    if (code)
      goto error;
    code = krb5_cc_initialize(handle->context, ccache, client);
    if (code)
      goto error;
    handle->destroy_cache = 1;
  }
  handle->lhandle->cache_name = handle->cache_name;
  svcname = (svcname_in != ((void *)0)) ? svcname_in : "kadmin/admin";
  code = gic_iter(handle, init_type, ccache, client, pass, svcname, realm, server_out);
  if ((code == (-1765328377L) || code == (-1765328243L)) && svcname_in == ((void *)0)) {
    code = kadm5_get_admin_service_name(handle->context, handle->params.realm, svcbuf, (sizeof((svcbuf))));
    if (code)
      goto error;
    code = gic_iter(handle, init_type, ccache, client, pass, svcbuf, realm, server_out);
  }
  if (code == (-1765328353L))
    code = (43787549L);
  if (code == (-1765328377L))
    code = (43787560L);
  error:
  if (ccache != ((void *)0) && init_type != INIT_CREDS)
    krb5_cc_close(handle->context, ccache);
  return code;
}

c_fn static kadm5_ret_t gic_iter(kadm5_server_handle_t handle, enum init_type init_type, krb5_ccache ccache, krb5_principal client, char * pass, char * svcname, char * realm, krb5_principal * server_out) {
  kadm5_ret_t code;
  krb5_context ctx;
  krb5_keytab kt;
  krb5_get_init_creds_opt * opt = ((void *)0);
  krb5_creds mcreds;
  krb5_creds outcreds;
  *server_out = ((void *)0);
  ctx = handle->context;
  kt = ((void *)0);
  memset(&opt, 0, (sizeof((opt))));
  memset(&mcreds, 0, (sizeof((mcreds))));
  memset(&outcreds, 0, (sizeof((outcreds))));
  if (init_type != INIT_CREDS) {
    code = krb5_get_init_creds_opt_alloc(ctx, &opt);
    if (code)
      goto error;
    krb5_get_init_creds_opt_set_forwardable(opt, 0);
    krb5_get_init_creds_opt_set_proxiable(opt, 0);
    krb5_get_init_creds_opt_set_out_ccache(ctx, opt, ccache);
    if (init_type == INIT_ANONYMOUS)
      krb5_get_init_creds_opt_set_anonymous(opt, 1);
  }
  if (init_type == INIT_PASS || init_type == INIT_ANONYMOUS) {
    code = krb5_get_init_creds_password(ctx, &outcreds, client, pass, krb5_prompter_posix, ((void *)0), 0, svcname, opt);
    if (code)
      goto error;
  } else
    if (init_type == INIT_SKEY) {
      if (pass) {
        code = krb5_kt_resolve(ctx, pass, &kt);
        if (code)
          goto error;
      }
      code = krb5_get_init_creds_keytab(ctx, &outcreds, client, kt, 0, svcname, opt);
      if (pass)
        krb5_kt_close(ctx, kt);
      if (code)
        goto error;
    } else
      if (init_type == INIT_CREDS) {
        mcreds.client = client;
        code = krb5_parse_name_flags(ctx, svcname, 8, &mcreds.server);
        if (code)
          goto error;
        code = krb5_set_principal_realm(ctx, mcreds.server, realm);
        if (code)
          goto error;
        code = krb5_cc_retrieve_cred(ctx, ccache, 0, &mcreds, &outcreds);
        krb5_free_principal(ctx, mcreds.server);
        if (code)
          goto error;
      } else {
        code = 22;
        goto error;
      }
  *server_out = outcreds.server;
  outcreds.server = ((void *)0);
  error:
  krb5_free_cred_contents(ctx, &outcreds);
  if (opt)
    krb5_get_init_creds_opt_free(ctx, opt);
  return code;
}

c_fn static kadm5_ret_t connect_to_server(const char * hostname, int port, int * fd) {
  struct addrinfo hint;
  struct addrinfo * addrs;
  struct addrinfo * a;
  char portbuf[32];
  int err;
  int s;
  kadm5_ret_t code;
  (void)snprintf(portbuf, (sizeof((portbuf))), "%d", port);
  memset(&hint, 0, (sizeof((hint))));
  hint.ai_socktype = SOCK_STREAM;
  hint.ai_flags = 32;
  hint.ai_flags |= 1024;
  err = krb5int_getaddrinfo(hostname, portbuf, &hint, &addrs);
  if (err != 0)
    return (43787576L);
  for (a = addrs; a != ((void *)0); a = a->ai_next) {
    s = socket(a->ai_family, a->ai_socktype, 0);
    if (s == -1) {
      code = (43787520L);
      goto cleanup;
    }
    err = connect(s, (__CONST_SOCKADDR_ARG){ .__sockaddr__ = a->ai_addr }, a->ai_addrlen);
    if (err == 0) {
      *fd = s;
      code = 0;
      goto cleanup;
    }
    close(s);
  }
  code = (43787528L);
  cleanup:
  krb5int_freeaddrinfo(addrs);
  return code;
}

c_fn static kadm5_ret_t setup_gss(kadm5_server_handle_t handle, kadm5_config_params * params_in, krb5_principal client, krb5_principal server) {
  OM_uint32 gssstat;
  OM_uint32 minor_stat;
  gss_buffer_desc buf;
  gss_name_t gss_client;
  gss_name_t gss_target;
  const char * c_ccname_orig;
  char * ccname_orig;
  ccname_orig = ((void *)0);
  gss_client = gss_target = ((gss_name_t)0);
  gssstat = gss_krb5_ccache_name(&minor_stat, handle->cache_name, &c_ccname_orig);
  if (gssstat != 0)
    goto error;
  if (c_ccname_orig)
    ccname_orig = strdup(c_ccname_orig);
  else
    ccname_orig = 0;
  buf.value = &server;
  buf.length = (sizeof((server)));
  gssstat = gss_import_name(&minor_stat, &buf, (gss_OID)gss_nt_krb5_principal, &gss_target);
  if (gssstat != 0)
    goto error;
  if (client != ((void *)0)) {
    buf.value = &client;
    buf.length = (sizeof((client)));
    gssstat = gss_import_name(&minor_stat, &buf, (gss_OID)gss_nt_krb5_principal, &gss_client);
  } else
    gss_client = ((gss_name_t)0);
  if (gssstat != 0)
    goto error;
  gssstat = gss_acquire_cred(&minor_stat, gss_client, 0, ((gss_OID_set)0), 1, &handle->cred, ((void *)0), ((void *)0));
  if (gssstat != 0)
    goto error;
  rpc_auth(handle, params_in, handle->cred, gss_target);
  error:
  if (gss_client)
    gss_release_name(&minor_stat, &gss_client);
  if (gss_target)
    gss_release_name(&minor_stat, &gss_target);
  if (ccname_orig) {
    gssstat = gss_krb5_ccache_name(&minor_stat, ccname_orig, ((void *)0));
    if (gssstat) {
      return (43787566L);
    }
    free(ccname_orig);
  } else {
    gssstat = gss_krb5_ccache_name(&minor_stat, ((void *)0), ((void *)0));
    if (gssstat) {
      return (43787566L);
    }
  }
  if (handle->clnt->cl_auth == ((void *)0)) {
    return (43787566L);
  }
  return 0;
}

c_fn static void rpc_auth(kadm5_server_handle_t handle, kadm5_config_params * params_in, gss_cred_id_t gss_client_creds, gss_name_t gss_target) {
  OM_uint32 gssstat;
  OM_uint32 minor_stat;
  struct rpc_gss_sec sec;
  if (params_in != ((void *)0) && (params_in->mask & 2097152))
    return;
  if (params_in == ((void *)0) || !(params_in->mask & 1048576)) {
    sec.mech = (gss_OID)gss_mech_krb5;
    sec.qop = 0;
    sec.svc = RPCSEC_GSS_SVC_PRIVACY;
    sec.cred = gss_client_creds;
    sec.req_flags = 2 | 4;
    handle->clnt->cl_auth = gssrpc_authgss_create(handle->clnt, gss_target, &sec);
    if (handle->clnt->cl_auth != ((void *)0))
      return;
  }
  if (params_in != ((void *)0) && (params_in->mask & 4194304))
    return;
  handle->clnt->cl_auth = gssrpc_auth_gssapi_create(handle->clnt, &gssstat, &minor_stat, gss_client_creds, gss_target, (gss_OID)gss_mech_krb5, 2 | 4, 0, ((void *)0), ((void *)0), ((void *)0));
}

c_fn kadm5_ret_t kadm5_destroy(void * server_handle) {
  {
    kadm5_server_handle_t srvr = server_handle;
    if (srvr == ((void *)0))
      return (43787551L);
    if (srvr->magic_number != 305420288)
      return (43787551L);
    {
      if ((srvr->struct_version & 4294967040U) != 305419776)
        return (43787552L);
      if (srvr->struct_version < (305419776 | 1))
        return (43787553L);
      if (srvr->struct_version > (305419776 | 1))
        return (43787554L);
      if ((srvr->api_version & 4294967040U) != 305420032)
        return (43787555L);
      if (srvr->api_version < (305420032 | 2))
        return (43787556L);
      if (srvr->api_version > (305420032 | 4))
        return (43787558L);
    }
    ;
  }
  {
    kadm5_server_handle_t srvr = (kadm5_server_handle_t)server_handle;
    if (!srvr->clnt)
      return (43787551L);
    if (!srvr->cache_name)
      return (43787551L);
    if (!srvr->lhandle)
      return (43787551L);
  }
  ;
  return free_handle(server_handle);
}

c_fn kadm5_ret_t kadm5_lock(void * server_handle) {
  return 22;
}

c_fn kadm5_ret_t kadm5_unlock(void * server_handle) {
  return 22;
}

c_fn kadm5_ret_t kadm5_flush(void * server_handle) {
  return 0;
}

c_fn int _kadm5_check_handle(void * handle) {
  {
    kadm5_server_handle_t srvr = handle;
    if (srvr == ((void *)0))
      return (43787551L);
    if (srvr->magic_number != 305420288)
      return (43787551L);
    {
      if ((srvr->struct_version & 4294967040U) != 305419776)
        return (43787552L);
      if (srvr->struct_version < (305419776 | 1))
        return (43787553L);
      if (srvr->struct_version > (305419776 | 1))
        return (43787554L);
      if ((srvr->api_version & 4294967040U) != 305420032)
        return (43787555L);
      if (srvr->api_version < (305420032 | 2))
        return (43787556L);
      if (srvr->api_version > (305420032 | 4))
        return (43787558L);
    }
    ;
  }
  {
    kadm5_server_handle_t srvr = (kadm5_server_handle_t)handle;
    if (!srvr->clnt)
      return (43787551L);
    if (!srvr->cache_name)
      return (43787551L);
    if (!srvr->lhandle)
      return (43787551L);
  }
  ;
  return 0;
}

c_fn krb5_error_code kadm5_init_krb5_context(krb5_context * ctx) {
  return krb5_init_context(ctx);
}

c_fn krb5_error_code kadm5_init_iprop(void * handle, char * * db_args) {
  return (0);
}

c_tu_end sourceTU

end Krb5.LibKadm5Clnt.ClientInit
