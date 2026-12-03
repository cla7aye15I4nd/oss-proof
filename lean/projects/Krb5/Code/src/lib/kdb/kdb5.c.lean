import C99.DSL

set_option maxRecDepth 2000000
set_option maxHeartbeats 0

namespace Krb5.LibKdb.Kdb5

open C99

c_tu_begin sourceTU "src/lib/kdb/kdb5.c"


c_typedef unsigned int __u_int;

c_typedef unsigned char __uint8_t;

c_typedef short __int16_t;

c_typedef unsigned short __uint16_t;

c_typedef int __int32_t;

c_typedef unsigned int __uint32_t;

c_typedef unsigned long __uint64_t;

c_typedef long __off_t;

c_typedef long __off64_t;

c_typedef long __time_t;

c_typedef long __ssize_t;

c_typedef unsigned int __socklen_t;

c_typedef __u_int u_int;

c_typedef __ssize_t ssize_t;

c_typedef __time_t time_t;

c_typedef unsigned long size_t;

c_typedef __int16_t int16_t;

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

c_typedef int pthread_once_t;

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

c_pp "extern void * memchr(const void *, int, size_t) __attribute__((nothrow, pure, nonnull(1)));"
c_proto extern void * memchr(const void * __s, int __c, size_t __n);

c_pp "extern int strcmp(const char *, const char *) __attribute__((nothrow, pure, nonnull(1, 2)));"
c_proto extern int strcmp(const char * __s1, const char * __s2);

c_pp "extern char * strdup(const char *) __attribute__((nothrow, malloc, nonnull(1)));"
c_proto extern char * strdup(const char * __s);

c_pp "extern unsigned long strlen(const char *) __attribute__((nothrow, pure, nonnull(1)));"
c_proto extern unsigned long strlen(const char * __s);

c_pp "extern char * strerror(int) __attribute__((nothrow));"
c_proto extern char * strerror(int __errnum);

c_pp "extern void explicit_bzero(void *, size_t) __attribute__((nothrow, nonnull(1)));"
c_proto extern void explicit_bzero(void * __s, size_t __n);

c_pp "extern size_t strlcpy(char *restrict, const char *restrict, size_t) __attribute__((nothrow, nonnull(1, 2)));"
c_proto extern size_t strlcpy(char * __dest, const char * __src, size_t __n);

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

c_typedef unsigned char k5_os_nothread_once_t;

c_enum {
  PTHREAD_MUTEX_TIMED_NP,
  PTHREAD_MUTEX_RECURSIVE_NP,
  PTHREAD_MUTEX_ERRORCHECK_NP,
  PTHREAD_MUTEX_ADAPTIVE_NP,
  PTHREAD_MUTEX_NORMAL = 0,
  PTHREAD_MUTEX_RECURSIVE = 1,
  PTHREAD_MUTEX_ERRORCHECK = 2,
  PTHREAD_MUTEX_DEFAULT = 0,
  PTHREAD_MUTEX_FAST_NP = 0
};

c_typedef struct {
  pthread_once_t o;
  k5_os_nothread_once_t n;
} k5_once_t;

c_proto int k5_once(k5_once_t * once, void (*fn)(void));

c_typedef pthread_mutex_t k5_os_mutex;

c_proto int k5_os_mutex_init(k5_os_mutex * m);

c_proto int k5_os_mutex_destroy(k5_os_mutex * m);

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
  ((void)(sizeof((__assert_single_arg(r == 0)))), __c_stmt_expr({ if (r == 0) { } else __assert_fail("r == 0", "../../include/k5-thread.h", 376, __PRETTY_FUNCTION__); }));
}

c_fn static inline void k5_mutex_unlock(k5_mutex_t * m) {
  int r = k5_os_mutex_unlock(m);
  if (r != 0) {
    fprintf(stderr, "k5_mutex_unlock: Received error %d (%s)\x0a", r, strerror(r));
  }
  ((void)(sizeof((__assert_single_arg(r == 0)))), __c_stmt_expr({ if (r == 0) { } else __assert_fail("r == 0", "../../include/k5-thread.h", 388, __PRETTY_FUNCTION__); }));
}

c_typedef struct {
  k5_once_t once;
  int error;
  int did_run;
  void (*fn)(void);
} k5_init_t;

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

c_typedef int16_t krb5_int16;

c_typedef uint16_t krb5_ui_2;

c_typedef int32_t krb5_int32;

c_typedef uint32_t krb5_ui_4;

c_typedef unsigned int krb5_boolean;

c_typedef unsigned int krb5_msgtype;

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

c_struct _krb5_enc_data {
  krb5_magic magic;
  krb5_enctype enctype;
  krb5_kvno kvno;
  krb5_data ciphertext;
};

c_typedef struct _krb5_enc_data krb5_enc_data;

c_proto krb5_error_code krb5_c_string_to_key(krb5_context context, krb5_enctype enctype, const krb5_data * string, const krb5_data * salt, krb5_keyblock * key);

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

c_proto krb5_error_code krb5_parse_name(krb5_context context, const char * name, krb5_principal * principal_out);

c_proto krb5_error_code krb5_unparse_name(krb5_context context, krb5_const_principal principal, char * * name);

c_proto krb5_boolean krb5_principal_compare(krb5_context context, krb5_const_principal princ1, krb5_const_principal princ2);

c_proto krb5_error_code krb5_copy_data(krb5_context context, const krb5_data * indata, krb5_data * * outdata);

c_proto krb5_error_code krb5_copy_principal(krb5_context context, krb5_const_principal inprinc, krb5_principal * outprinc);

c_proto krb5_error_code krb5_principal2salt(krb5_context context, krb5_const_principal pr, krb5_data * ret);

c_proto void krb5_free_principal(krb5_context context, krb5_principal val);

c_proto void krb5_free_keyblock_contents(krb5_context context, krb5_keyblock * key);

c_proto void krb5_free_unparsed_name(krb5_context context, char * val);

c_proto krb5_error_code krb5_timeofday(krb5_context context, krb5_timestamp * timeret);

c_proto krb5_error_code krb5_get_default_realm(krb5_context context, char * * lrealm);

c_proto void krb5_free_default_realm(krb5_context context, char * lrealm);

c_proto krb5_error_code krb5_read_password(krb5_context context, const char * prompt, const char * prompt2, char * return_pwd, unsigned int * size_return);

c_typedef krb5_int32 krb5_prompt_type;

c_proto void krb5_set_error_message(krb5_context ctx, krb5_error_code code, const char * fmt, ...);

c_proto void krb5_prepend_error_message(krb5_context ctx, krb5_error_code code, const char * fmt, ...);

c_proto void krb5_clear_error_message(krb5_context ctx);

c_fwd struct krb5_pac_data;

c_typedef struct krb5_pac_data * krb5_pac;

c_struct _krb5_trace_info {
  const char * message;
};

c_typedef struct _krb5_trace_info krb5_trace_info;

c_typedef void (*krb5_trace_callback)(krb5_context, const krb5_trace_info *, void *);

c_typedef krb5_error_code (*krb5_pre_send_fn)(krb5_context, void *, const krb5_data *, const krb5_data *, krb5_data * *, krb5_data * *);

c_typedef krb5_error_code (*krb5_post_recv_fn)(krb5_context, void *, krb5_error_code, const krb5_data *, const krb5_data *, const krb5_data *, krb5_data * *);

c_typedef struct _profile_t * profile_t;

c_proto long profile_get_string(profile_t profile, const char * name, const char * subname, const char * subsubname, const char * def_val, char * * ret_string);

c_proto void profile_release_string(char * str);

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

c_proto void k5_buf_init_dynamic(struct k5buf * buf);

c_proto void k5_buf_add_len(struct k5buf * buf, const void * data, size_t len);

c_proto void * k5_buf_get_space(struct k5buf * buf, size_t len);

c_proto int k5_buf_status(struct k5buf * buf);

c_proto void k5_buf_free(struct k5buf * buf);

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

c_proto void krb5int_close_plugin_dirs(struct plugin_dir_handle * arg0);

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

c_fwd struct _krb5_key_data;

c_proto krb5_error_code krb5_principal2salt_norealm(krb5_context arg0, krb5_const_principal arg1, krb5_data * arg2);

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

c_struct _krb5_tl_data {
  struct _krb5_tl_data * tl_data_next;
  krb5_int16 tl_data_type;
  krb5_ui_2 tl_data_length;
  krb5_octet * tl_data_contents;
};

c_typedef struct _krb5_tl_data krb5_tl_data;

c_struct krb5_string_attr_st {
  char * key;
  char * value;
};

c_typedef struct krb5_string_attr_st krb5_string_attr;

c_struct _krb5_key_data {
  krb5_int16 key_data_ver;
  krb5_ui_2 key_data_kvno;
  krb5_int16 key_data_type[2];
  krb5_ui_2 key_data_length[2];
  krb5_octet * key_data_contents[2];
};

c_typedef struct _krb5_key_data krb5_key_data;

c_struct _krb5_keysalt {
  krb5_int16 type;
  krb5_data data;
};

c_typedef struct _krb5_keysalt krb5_keysalt;

c_struct _krb5_db_entry_new {
  krb5_magic magic;
  krb5_ui_2 len;
  krb5_ui_4 mask;
  krb5_flags attributes;
  krb5_deltat max_life;
  krb5_deltat max_renewable_life;
  krb5_timestamp expiration;
  krb5_timestamp pw_expiration;
  krb5_timestamp last_success;
  krb5_timestamp last_failed;
  krb5_kvno fail_auth_count;
  krb5_int16 n_tl_data;
  krb5_int16 n_key_data;
  krb5_ui_2 e_length;
  krb5_octet * e_data;
  krb5_principal princ;
  krb5_tl_data * tl_data;
  krb5_key_data * key_data;
};

c_typedef struct _krb5_db_entry_new krb5_db_entry;

c_struct _osa_policy_ent_t {
  int version;
  char * name;
  krb5_ui_4 pw_min_life;
  krb5_ui_4 pw_max_life;
  krb5_ui_4 pw_min_length;
  krb5_ui_4 pw_min_classes;
  krb5_ui_4 pw_history_num;
  krb5_ui_4 policy_refcnt;
  krb5_ui_4 pw_max_fail;
  krb5_ui_4 pw_failcnt_interval;
  krb5_ui_4 pw_lockout_duration;
  krb5_ui_4 attributes;
  krb5_ui_4 max_life;
  krb5_ui_4 max_renewable_life;
  char * allowed_keysalts;
  krb5_int16 n_tl_data;
  krb5_tl_data * tl_data;
};

c_typedef struct _osa_policy_ent_t * osa_policy_ent_t;

c_typedef void (*osa_adb_iter_policy_func)(void *, osa_policy_ent_t);

c_struct __krb5_key_salt_tuple {
  krb5_enctype ks_enctype;
  krb5_int32 ks_salttype;
};

c_typedef struct __krb5_key_salt_tuple krb5_key_salt_tuple;

c_struct _krb5_actkvno_node {
  struct _krb5_actkvno_node * next;
  krb5_kvno act_kvno;
  krb5_timestamp act_time;
};

c_typedef struct _krb5_actkvno_node krb5_actkvno_node;

c_struct _krb5_mkey_aux_node {
  struct _krb5_mkey_aux_node * next;
  krb5_kvno mkey_kvno;
  krb5_key_data latest_mkey;
};

c_typedef struct _krb5_mkey_aux_node krb5_mkey_aux_node;

c_struct _krb5_keylist_node {
  krb5_keyblock keyblock;
  krb5_kvno kvno;
  struct _krb5_keylist_node * next;
};

c_typedef struct _krb5_keylist_node krb5_keylist_node;

c_global extern char * krb5_mkey_pwd_prompt1;

c_global extern char * krb5_mkey_pwd_prompt2;

c_proto krb5_error_code krb5_db_load_module(krb5_context kcontext, const char * name);

c_proto krb5_error_code krb5_db_setup_lib_handle(krb5_context kcontext);

c_proto krb5_error_code krb5_db_open(krb5_context kcontext, char * * db_args, int mode);

c_proto krb5_error_code krb5_db_create(krb5_context kcontext, char * * db_args);

c_proto krb5_error_code krb5_db_inited(krb5_context kcontext);

c_proto krb5_error_code krb5_db_fini(krb5_context kcontext);

c_proto krb5_error_code krb5_db_destroy(krb5_context kcontext, char * * db_args);

c_proto krb5_error_code krb5_db_promote(krb5_context kcontext, char * * db_args);

c_proto krb5_error_code krb5_db_get_age(krb5_context kcontext, char * db_name, time_t * t);

c_proto krb5_error_code krb5_db_lock(krb5_context kcontext, int lock_mode);

c_proto krb5_error_code krb5_db_unlock(krb5_context kcontext);

c_proto krb5_error_code krb5_db_get_principal(krb5_context kcontext, krb5_const_principal search_for, unsigned int flags, krb5_db_entry * * entry);

c_proto void krb5_db_free_principal(krb5_context kcontext, krb5_db_entry * entry);

c_proto krb5_error_code krb5_db_put_principal(krb5_context kcontext, krb5_db_entry * entry);

c_proto krb5_error_code krb5_db_delete_principal(krb5_context kcontext, krb5_principal search_for);

c_proto krb5_error_code krb5_db_rename_principal(krb5_context kcontext, krb5_principal source, krb5_principal target);

c_proto krb5_error_code krb5_db_iterate(krb5_context kcontext, char * match_entry, int (*func)(krb5_pointer, krb5_db_entry *), krb5_pointer func_arg, krb5_flags iterflags);

c_proto krb5_error_code krb5_db_store_master_key(krb5_context kcontext, char * keyfile, krb5_principal mname, krb5_kvno kvno, krb5_keyblock * key, char * master_pwd);

c_proto krb5_error_code krb5_db_store_master_key_list(krb5_context kcontext, char * keyfile, krb5_principal mname, char * master_pwd);

c_proto krb5_error_code krb5_db_fetch_mkey(krb5_context context, krb5_principal mname, krb5_enctype etype, krb5_boolean fromkeyboard, krb5_boolean twice, char * db_args, krb5_kvno * kvno, krb5_data * salt, krb5_keyblock * key);

c_proto krb5_error_code krb5_db_fetch_mkey_list(krb5_context context, krb5_principal mname, const krb5_keyblock * mkey);

c_proto krb5_error_code krb5_dbe_find_enctype(krb5_context kcontext, krb5_db_entry * dbentp, krb5_int32 ktype, krb5_int32 stype, krb5_int32 kvno, krb5_key_data * * kdatap);

c_proto krb5_error_code krb5_dbe_search_enctype(krb5_context kcontext, krb5_db_entry * dbentp, krb5_int32 * start, krb5_int32 ktype, krb5_int32 stype, krb5_int32 kvno, krb5_key_data * * kdatap);

c_proto krb5_error_code krb5_db_setup_mkey_name(krb5_context context, const char * keyname, const char * realm, char * * fullname, krb5_principal * principal);

c_proto krb5_error_code krb5_dbe_decrypt_key_data(krb5_context context, const krb5_keyblock * mkey, const krb5_key_data * key_data, krb5_keyblock * dbkey, krb5_keysalt * keysalt);

c_proto krb5_error_code krb5_dbe_encrypt_key_data(krb5_context context, const krb5_keyblock * mkey, const krb5_keyblock * dbkey, const krb5_keysalt * keysalt, int keyver, krb5_key_data * key_data);

c_proto krb5_error_code krb5_dbe_fetch_act_key_list(krb5_context context, krb5_principal princ, krb5_actkvno_node * * act_key_list);

c_proto krb5_error_code krb5_dbe_find_act_mkey(krb5_context context, krb5_actkvno_node * act_mkey_list, krb5_kvno * act_kvno, krb5_keyblock * * act_mkey);

c_proto krb5_error_code krb5_dbe_find_mkey(krb5_context context, krb5_db_entry * entry, krb5_keyblock * * mkey);

c_proto krb5_error_code krb5_dbe_lookup_mkvno(krb5_context context, krb5_db_entry * entry, krb5_kvno * mkvno);

c_proto krb5_keylist_node * krb5_db_mkey_list_alias(krb5_context kcontext);

c_proto krb5_error_code krb5_dbe_get_mkvno(krb5_context context, krb5_db_entry * entry, krb5_kvno * mkvno);

c_proto krb5_error_code krb5_dbe_lookup_mod_princ_data(krb5_context context, krb5_db_entry * entry, krb5_timestamp * mod_time, krb5_principal * mod_princ);

c_proto krb5_error_code krb5_dbe_lookup_mkey_aux(krb5_context context, krb5_db_entry * entry, krb5_mkey_aux_node * * mkey_aux_data_list);

c_proto krb5_error_code krb5_dbe_update_mkvno(krb5_context context, krb5_db_entry * entry, krb5_kvno mkvno);

c_proto krb5_error_code krb5_dbe_lookup_actkvno(krb5_context context, krb5_db_entry * entry, krb5_actkvno_node * * actkvno_list);

c_proto krb5_error_code krb5_dbe_update_mkey_aux(krb5_context context, krb5_db_entry * entry, krb5_mkey_aux_node * mkey_aux_data_list);

c_proto krb5_error_code krb5_dbe_update_actkvno(krb5_context context, krb5_db_entry * entry, const krb5_actkvno_node * actkvno_list);

c_proto krb5_error_code krb5_dbe_update_last_pwd_change(krb5_context context, krb5_db_entry * entry, krb5_timestamp stamp);

c_proto krb5_error_code krb5_dbe_update_last_admin_unlock(krb5_context context, krb5_db_entry * entry, krb5_timestamp stamp);

c_proto krb5_error_code krb5_dbe_lookup_tl_data(krb5_context context, krb5_db_entry * entry, krb5_tl_data * ret_tl_data);

c_proto krb5_error_code krb5_dbe_create_key_data(krb5_context context, krb5_db_entry * entry);

c_proto krb5_error_code krb5_dbe_update_mod_princ_data(krb5_context context, krb5_db_entry * entry, krb5_timestamp mod_date, krb5_const_principal mod_princ);

c_proto void * krb5_db_alloc(krb5_context kcontext, void * ptr, size_t size);

c_proto void krb5_db_free(krb5_context kcontext, void * ptr);

c_proto krb5_error_code krb5_dbe_lookup_last_pwd_change(krb5_context context, krb5_db_entry * entry, krb5_timestamp * stamp);

c_proto krb5_error_code krb5_dbe_lookup_last_admin_unlock(krb5_context context, krb5_db_entry * entry, krb5_timestamp * stamp);

c_proto krb5_error_code krb5_dbe_get_strings(krb5_context context, krb5_db_entry * entry, krb5_string_attr * * strings_out, int * count_out);

c_proto krb5_error_code krb5_dbe_get_string(krb5_context context, krb5_db_entry * entry, const char * key, char * * value_out);

c_proto krb5_error_code krb5_dbe_set_string(krb5_context context, krb5_db_entry * entry, const char * key, const char * value);

c_proto krb5_error_code krb5_dbe_delete_tl_data(krb5_context context, krb5_db_entry * entry, krb5_int16 tl_data_type);

c_proto krb5_error_code krb5_db_update_tl_data(krb5_context context, krb5_int16 * n_tl_datap, krb5_tl_data * * tl_datap, krb5_tl_data * new_tl_data);

c_proto krb5_error_code krb5_dbe_update_tl_data(krb5_context context, krb5_db_entry * entry, krb5_tl_data * new_tl_data);

c_proto krb5_error_code krb5_dbe_compute_salt(krb5_context context, const krb5_key_data * key, krb5_const_principal princ, krb5_int16 * salttype_out, krb5_data * * salt_out);

c_proto krb5_error_code krb5_dbe_specialize_salt(krb5_context context, krb5_db_entry * entry);

c_proto krb5_error_code krb5_dbe_cpw(krb5_context kcontext, krb5_keyblock * master_key, krb5_key_salt_tuple * ks_tuple, int ks_tuple_count, char * passwd, int new_kvno, unsigned int keepold, krb5_db_entry * db_entry);

c_proto krb5_error_code krb5_db_check_transited_realms(krb5_context kcontext, const krb5_data * tr_contents, const krb5_data * client_realm, const krb5_data * server_realm);

c_proto krb5_error_code krb5_db_check_policy_as(krb5_context kcontext, krb5_kdc_req * request, krb5_db_entry * client, krb5_db_entry * server, krb5_timestamp kdc_time, const char * * status, krb5_pa_data * * * e_data);

c_proto krb5_error_code krb5_db_check_policy_tgs(krb5_context kcontext, krb5_kdc_req * request, krb5_db_entry * server, krb5_ticket * ticket, const char * * status, krb5_pa_data * * * e_data);

c_proto void krb5_db_audit_as_req(krb5_context kcontext, krb5_kdc_req * request, const krb5_address * local_addr, const krb5_address * remote_addr, krb5_db_entry * client, krb5_db_entry * server, krb5_timestamp authtime, krb5_error_code error_code);

c_proto void krb5_db_refresh_config(krb5_context kcontext);

c_proto krb5_error_code krb5_db_check_allowed_to_delegate(krb5_context kcontext, krb5_const_principal client, const krb5_db_entry * server, krb5_const_principal proxy);

c_proto krb5_error_code krb5_db_get_s4u_x509_principal(krb5_context kcontext, const krb5_data * client_cert, krb5_const_principal in_princ, unsigned int flags, krb5_db_entry * * entry);

c_proto krb5_error_code krb5_db_allowed_to_delegate_from(krb5_context context, krb5_const_principal client, krb5_const_principal server, krb5_pac server_pac, const krb5_db_entry * proxy);

c_proto void krb5_dbe_sort_key_data(krb5_key_data * key_data, size_t key_data_length);

c_proto krb5_error_code krb5_db_issue_pac(krb5_context context, unsigned int flags, krb5_db_entry * client, krb5_keyblock * replaced_reply_key, krb5_db_entry * server, krb5_db_entry * krbtgt, krb5_timestamp authtime, krb5_pac old_pac, krb5_pac new_pac, krb5_data * * * auth_indicators);

c_proto krb5_error_code krb5_dbe_def_search_enctype(krb5_context kcontext, krb5_db_entry * dbentp, krb5_int32 * start, krb5_int32 ktype, krb5_int32 stype, krb5_int32 kvno, krb5_key_data * * kdatap);

c_proto krb5_error_code krb5_def_store_mkey_list(krb5_context context, char * keyfile, krb5_principal mname, krb5_keylist_node * keylist, char * master_pwd);

c_proto krb5_error_code krb5_db_def_fetch_mkey(krb5_context context, krb5_principal mname, krb5_keyblock * key, krb5_kvno * kvno, char * db_args);

c_proto krb5_error_code krb5_def_fetch_mkey_list(krb5_context context, krb5_principal mprinc, const krb5_keyblock * mkey, krb5_keylist_node * * mkeys_list);

c_proto krb5_error_code krb5_dbe_def_cpw(krb5_context context, krb5_keyblock * master_key, krb5_key_salt_tuple * ks_tuple, int ks_tuple_count, char * passwd, int new_kvno, unsigned int keepold, krb5_db_entry * db_entry);

c_proto krb5_error_code krb5_dbe_def_decrypt_key_data(krb5_context context, const krb5_keyblock * mkey, const krb5_key_data * key_data, krb5_keyblock * dbkey, krb5_keysalt * keysalt);

c_proto krb5_error_code krb5_dbe_def_encrypt_key_data(krb5_context context, const krb5_keyblock * mkey, const krb5_keyblock * dbkey, const krb5_keysalt * keysalt, int keyver, krb5_key_data * key_data);

c_proto krb5_error_code krb5_db_def_rename_principal(krb5_context kcontext, krb5_const_principal source, krb5_const_principal target);

c_proto krb5_error_code krb5_db_create_policy(krb5_context kcontext, osa_policy_ent_t policy);

c_proto krb5_error_code krb5_db_get_policy(krb5_context kcontext, char * name, osa_policy_ent_t * policy);

c_proto krb5_error_code krb5_db_put_policy(krb5_context kcontext, osa_policy_ent_t policy);

c_proto krb5_error_code krb5_db_iter_policy(krb5_context kcontext, char * match_entry, osa_adb_iter_policy_func func, void * data);

c_proto krb5_error_code krb5_db_delete_policy(krb5_context kcontext, char * policy);

c_proto void krb5_db_free_policy(krb5_context kcontext, osa_policy_ent_t policy);

c_proto krb5_error_code krb5_db_set_context(krb5_context arg0, void * db_context);

c_proto krb5_error_code krb5_db_get_context(krb5_context arg0, void * * db_context);

c_proto void krb5_dbe_free_key_data_contents(krb5_context arg0, krb5_key_data * arg1);

c_proto void krb5_dbe_free_key_list(krb5_context arg0, krb5_keylist_node * arg1);

c_proto void krb5_dbe_free_actkvno_list(krb5_context arg0, krb5_actkvno_node * arg1);

c_proto void krb5_dbe_free_mkey_aux_list(krb5_context arg0, krb5_mkey_aux_node * arg1);

c_proto void krb5_dbe_free_tl_data(krb5_context arg0, krb5_tl_data * arg1);

c_proto void krb5_dbe_free_strings(krb5_context arg0, krb5_string_attr * arg1, int count);

c_proto void krb5_dbe_free_string(krb5_context arg0, char * arg1);

c_proto krb5_error_code krb5_dbe_make_alias_entry(krb5_context context, krb5_const_principal alias, krb5_const_principal target, krb5_db_entry * * out);

c_proto krb5_error_code krb5_dbe_read_alias(krb5_context context, krb5_db_entry * entry, krb5_principal * target_out);

c_typedef int (*c2lean_fp_1)(krb5_pointer, krb5_db_entry *);

c_struct _kdb_vftabl {
  short maj_ver;
  short min_ver;
  krb5_error_code (*init_library)(void);
  krb5_error_code (*fini_library)(void);
  krb5_error_code (*init_module)(krb5_context, char *, char * *, int);
  krb5_error_code (*fini_module)(krb5_context);
  krb5_error_code (*create)(krb5_context, char *, char * *);
  krb5_error_code (*destroy)(krb5_context, char *, char * *);
  krb5_error_code (*get_age)(krb5_context, char *, time_t *);
  krb5_error_code (*lock)(krb5_context, int);
  krb5_error_code (*unlock)(krb5_context);
  krb5_error_code (*get_principal)(krb5_context, krb5_const_principal, unsigned int, krb5_db_entry * *);
  krb5_error_code (*put_principal)(krb5_context, krb5_db_entry *, char * *);
  krb5_error_code (*delete_principal)(krb5_context, krb5_const_principal);
  krb5_error_code (*rename_principal)(krb5_context, krb5_const_principal, krb5_const_principal);
  krb5_error_code (*iterate)(krb5_context, char *, c2lean_fp_1, krb5_pointer, krb5_flags);
  krb5_error_code (*create_policy)(krb5_context, osa_policy_ent_t);
  krb5_error_code (*get_policy)(krb5_context, char *, osa_policy_ent_t *);
  krb5_error_code (*put_policy)(krb5_context, osa_policy_ent_t);
  krb5_error_code (*iter_policy)(krb5_context, char *, osa_adb_iter_policy_func, void *);
  krb5_error_code (*delete_policy)(krb5_context, char *);
  krb5_error_code (*fetch_master_key)(krb5_context, krb5_principal, krb5_keyblock *, krb5_kvno *, char *);
  krb5_error_code (*fetch_master_key_list)(krb5_context, krb5_principal, const krb5_keyblock *, krb5_keylist_node * *);
  krb5_error_code (*store_master_key_list)(krb5_context, char *, krb5_principal, krb5_keylist_node *, char *);
  krb5_error_code (*dbe_search_enctype)(krb5_context, krb5_db_entry *, krb5_int32 *, krb5_int32, krb5_int32, krb5_int32, krb5_key_data * *);
  krb5_error_code (*change_pwd)(krb5_context, krb5_keyblock *, krb5_key_salt_tuple *, int, char *, int, unsigned int, krb5_db_entry *);
  krb5_error_code (*promote_db)(krb5_context, char *, char * *);
  krb5_error_code (*decrypt_key_data)(krb5_context, const krb5_keyblock *, const krb5_key_data *, krb5_keyblock *, krb5_keysalt *);
  krb5_error_code (*encrypt_key_data)(krb5_context, const krb5_keyblock *, const krb5_keyblock *, const krb5_keysalt *, int, krb5_key_data *);
  krb5_error_code (*check_transited_realms)(krb5_context, const krb5_data *, const krb5_data *, const krb5_data *);
  krb5_error_code (*check_policy_as)(krb5_context, krb5_kdc_req *, krb5_db_entry *, krb5_db_entry *, krb5_timestamp, const char * *, krb5_pa_data * * *);
  krb5_error_code (*check_policy_tgs)(krb5_context, krb5_kdc_req *, krb5_db_entry *, krb5_ticket *, const char * *, krb5_pa_data * * *);
  void (*audit_as_req)(krb5_context, krb5_kdc_req *, const krb5_address *, const krb5_address *, krb5_db_entry *, krb5_db_entry *, krb5_timestamp, krb5_error_code);
  void (*refresh_config)(krb5_context);
  krb5_error_code (*check_allowed_to_delegate)(krb5_context, krb5_const_principal, const krb5_db_entry *, krb5_const_principal);
  void (*free_principal_e_data)(krb5_context, krb5_octet *);
  krb5_error_code (*get_s4u_x509_principal)(krb5_context, const krb5_data *, krb5_const_principal, unsigned int, krb5_db_entry * *);
  krb5_error_code (*allowed_to_delegate_from)(krb5_context, krb5_const_principal, krb5_const_principal, krb5_pac, const krb5_db_entry *);
  krb5_error_code (*issue_pac)(krb5_context, unsigned int, krb5_db_entry *, krb5_keyblock *, krb5_db_entry *, krb5_db_entry *, krb5_timestamp, krb5_pac, krb5_pac, krb5_data * * *);
};

c_typedef struct _kdb_vftabl kdb_vftabl;

c_struct _db_library {
  char name[128];
  int reference_cnt;
  struct plugin_dir_handle dl_dir_handle;
  kdb_vftabl vftabl;
  struct _db_library * next;
  struct _db_library * prev;
};

c_typedef struct _db_library * db_library;

c_struct _kdb5_dal_handle {
  void * db_context;
  db_library lib_handle;
  krb5_keylist_node * master_keylist;
  krb5_principal master_princ;
};

c_enum iprop_role { IPROP_NULL = 0, IPROP_PRIMARY = 1, IPROP_REPLICA = 2 };

c_typedef enum iprop_role iprop_role;

c_typedef int bool_t;

c_typedef struct {
  u_int utf8str_t_len;
  char * utf8str_t_val;
} utf8str_t;

c_typedef uint32_t kdb_sno_t;

c_struct kdbe_time_t {
  uint32_t seconds;
  uint32_t useconds;
};

c_typedef struct kdbe_time_t kdbe_time_t;

c_struct kdbe_key_t {
  int32_t k_ver;
  int32_t k_kvno;
  struct {
    u_int k_enctype_len;
    int32_t * k_enctype_val;
  } k_enctype;
  struct {
    u_int k_contents_len;
    utf8str_t * k_contents_val;
  } k_contents;
};

c_typedef struct kdbe_key_t kdbe_key_t;

c_struct kdbe_data_t {
  int32_t k_magic;
  utf8str_t k_data;
};

c_typedef struct kdbe_data_t kdbe_data_t;

c_struct kdbe_princ_t {
  utf8str_t k_realm;
  struct {
    u_int k_components_len;
    kdbe_data_t * k_components_val;
  } k_components;
  int32_t k_nametype;
};

c_typedef struct kdbe_princ_t kdbe_princ_t;

c_struct kdbe_tl_t {
  int16_t tl_type;
  struct {
    u_int tl_data_len;
    char * tl_data_val;
  } tl_data;
};

c_typedef struct kdbe_tl_t kdbe_tl_t;

c_typedef struct {
  u_int kdbe_pw_hist_t_len;
  kdbe_key_t * kdbe_pw_hist_t_val;
} kdbe_pw_hist_t;

c_enum kdbe_attr_type_t {
  AT_ATTRFLAGS = 0,
  AT_MAX_LIFE = 1,
  AT_MAX_RENEW_LIFE = 2,
  AT_EXP = 3,
  AT_PW_EXP = 4,
  AT_LAST_SUCCESS = 5,
  AT_LAST_FAILED = 6,
  AT_FAIL_AUTH_COUNT = 7,
  AT_PRINC = 8,
  AT_KEYDATA = 9,
  AT_TL_DATA = 10,
  AT_LEN = 11,
  AT_MOD_PRINC = 12,
  AT_MOD_TIME = 13,
  AT_MOD_WHERE = 14,
  AT_PW_LAST_CHANGE = 15,
  AT_PW_POLICY = 16,
  AT_PW_POLICY_SWITCH = 17,
  AT_PW_HIST_KVNO = 18,
  AT_PW_HIST = 19
};

c_typedef enum kdbe_attr_type_t kdbe_attr_type_t;

c_struct kdbe_val_t {
  kdbe_attr_type_t av_type;
  union {
    uint32_t av_attrflags;
    uint32_t av_max_life;
    uint32_t av_max_renew_life;
    uint32_t av_exp;
    uint32_t av_pw_exp;
    uint32_t av_last_success;
    uint32_t av_last_failed;
    uint32_t av_fail_auth_count;
    kdbe_princ_t av_princ;
    struct {
      u_int av_keydata_len;
      kdbe_key_t * av_keydata_val;
    } av_keydata;
    struct {
      u_int av_tldata_len;
      kdbe_tl_t * av_tldata_val;
    } av_tldata;
    int16_t av_len;
    uint32_t av_pw_last_change;
    kdbe_princ_t av_mod_princ;
    uint32_t av_mod_time;
    utf8str_t av_mod_where;
    utf8str_t av_pw_policy;
    bool_t av_pw_policy_switch;
    uint32_t av_pw_hist_kvno;
    struct {
      u_int av_pw_hist_len;
      kdbe_pw_hist_t * av_pw_hist_val;
    } av_pw_hist;
    struct {
      u_int av_extension_len;
      char * av_extension_val;
    } av_extension;
  } kdbe_val_t_u;
};

c_typedef struct kdbe_val_t kdbe_val_t;

c_typedef struct {
  u_int kdbe_t_len;
  kdbe_val_t * kdbe_t_val;
} kdbe_t;

c_struct kdb_incr_update_t {
  utf8str_t kdb_princ_name;
  kdb_sno_t kdb_entry_sno;
  kdbe_time_t kdb_time;
  kdbe_t kdb_update;
  bool_t kdb_deleted;
  bool_t kdb_commit;
  struct {
    u_int kdb_kdcs_seen_by_len;
    utf8str_t * kdb_kdcs_seen_by_val;
  } kdb_kdcs_seen_by;
  struct {
    u_int kdb_futures_len;
    char * kdb_futures_val;
  } kdb_futures;
};

c_typedef struct kdb_incr_update_t kdb_incr_update_t;

c_proto krb5_error_code ulog_init_header(krb5_context context);

c_proto krb5_error_code ulog_add_update(krb5_context context, kdb_incr_update_t * upd);

c_proto krb5_error_code ulog_conv_2logentry(krb5_context context, krb5_db_entry * entry, kdb_incr_update_t * update);

c_proto void ulog_free_entries(kdb_incr_update_t * updates, int no_of_updates);

c_struct kdb_hlog {
  uint32_t kdb_hmagic;
  uint16_t db_version_num;
  uint32_t kdb_num;
  kdbe_time_t kdb_first_time;
  kdbe_time_t kdb_last_time;
  kdb_sno_t kdb_first_sno;
  kdb_sno_t kdb_last_sno;
  uint16_t kdb_state;
  uint16_t kdb_block;
};

c_typedef struct kdb_hlog kdb_hlog_t;

c_struct kdb_ent_header {
  uint32_t kdb_umagic;
  kdb_sno_t kdb_entry_sno;
  kdbe_time_t kdb_time;
  bool_t kdb_commit;
  uint32_t kdb_entry_size;
  uint8_t entry_data[4];
};

c_typedef struct kdb_ent_header kdb_ent_header_t;

c_struct _kdb_log_context {
  iprop_role iproprole;
  kdb_hlog_t * ulog;
  uint32_t ulogentries;
  int ulogfd;
};

c_typedef struct _kdb_log_context kdb_log_context;

c_fn static inline uint8_t * ulog_record_ptr(kdb_hlog_t * ulog, size_t i, size_t bsize) {
  return (uint8_t *)ulog + (sizeof((*ulog))) + i * bsize;
}

c_fn static inline kdb_ent_header_t * ulog_index(kdb_hlog_t * ulog, size_t i) {
  return (void *)ulog_record_ptr(ulog, i, ulog->kdb_block);
}

c_proto krb5_error_code krb5int_put_principal_no_log(krb5_context kcontext, krb5_db_entry * entries);

c_proto krb5_error_code krb5int_delete_principal_no_log(krb5_context kcontext, krb5_principal search_for);

c_proto extern void initialize_adb_error_table(void);

c_global static k5_mutex_t db_lock = { .__data = { 0, 0, 0, 0, PTHREAD_MUTEX_TIMED_NP, 0, 0, { ((void *)0), ((void *)0) } } };

c_global static db_library lib_list;

c_proto static int kdb_init_lock_list(void);

c_proto static void kdb_init_lock_list__aux(void);

c_global static k5_init_t kdb_init_lock_list__once = { { 0, 2 }, 0, 0, kdb_init_lock_list__aux };

c_fn static void kdb_init_lock_list__aux(void) {
  kdb_init_lock_list__once.did_run = 1;
  kdb_init_lock_list__once.error = kdb_init_lock_list();
}

c_proto static void kdb_fini_lock_list(void);

c_fn static void free_mkey_list(krb5_context context, krb5_keylist_node * mkey_list) {
  krb5_keylist_node * cur;
  krb5_keylist_node * next;
  for (cur = mkey_list; cur != ((void *)0); cur = next) {
    next = cur->next;
    krb5_free_keyblock_contents(context, &cur->keyblock);
    free(cur);
  }
}

c_fn static int kdb_init_lock_list(void) {
  return k5_mutex_finish_init(&db_lock);
}

c_fn static int kdb_lock_list(void) {
  int err;
  err = (__c_stmt_expr({ k5_init_t * k5int_i = (&kdb_init_lock_list__once); int k5int_err = k5_once(&k5int_i->once, k5int_i->fn); (k5int_err ? k5int_err : (((void)(sizeof((__assert_single_arg(k5int_i->did_run != 0)))), __c_stmt_expr({ if (k5int_i->did_run != 0) { } else __assert_fail("k5int_i->did_run != 0", "kdb5.c", 87, __PRETTY_FUNCTION__); })), k5int_i->error)); }));
  if (err)
    return err;
  k5_mutex_lock(&db_lock);
  return 0;
}

c_pp "__attribute__((unused))"
c_fn static void kdb_fini_lock_list(void) {
  if ((kdb_init_lock_list__once.did_run && kdb_init_lock_list__once.error == 0))
    (k5_os_mutex_destroy(&db_lock));
}

c_fn static void kdb_unlock_list(void) {
  k5_mutex_unlock(&db_lock);
}

c_fn static inline krb5_boolean logging(krb5_context context) {
  kdb_log_context * log_ctx = context->kdblog_context;
  return log_ctx != ((void *)0) && log_ctx->iproprole == IPROP_PRIMARY && log_ctx->ulog != ((void *)0);
}

c_fn void krb5_dbe_free_key_data_contents(krb5_context context, krb5_key_data * key) {
  int i;
  int idx;
  if (key) {
    idx = (key->key_data_ver == 1 ? 1 : 2);
    for (i = 0; i < idx; i++) {
      if (key->key_data_contents[i]) {
        explicit_bzero(key->key_data_contents[i], key->key_data_length[i]);
        free(key->key_data_contents[i]);
      }
    }
  }
  return;
}

c_fn void krb5_dbe_free_key_list(krb5_context context, krb5_keylist_node * val) {
  krb5_keylist_node * temp = val;
  krb5_keylist_node * prev;
  while (temp != ((void *)0)) {
    prev = temp;
    temp = temp->next;
    krb5_free_keyblock_contents(context, &(prev->keyblock));
    free(prev);
  }
}

c_fn void krb5_dbe_free_actkvno_list(krb5_context context, krb5_actkvno_node * val) {
  krb5_actkvno_node * temp = val;
  krb5_actkvno_node * prev;
  while (temp != ((void *)0)) {
    prev = temp;
    temp = temp->next;
    free(prev);
  }
}

c_fn void krb5_dbe_free_mkey_aux_list(krb5_context context, krb5_mkey_aux_node * val) {
  krb5_mkey_aux_node * temp = val;
  krb5_mkey_aux_node * prev;
  while (temp != ((void *)0)) {
    prev = temp;
    temp = temp->next;
    krb5_dbe_free_key_data_contents(context, &prev->latest_mkey);
    free(prev);
  }
}

c_fn void krb5_dbe_free_tl_data(krb5_context context, krb5_tl_data * tl_data) {
  if (tl_data) {
    if (tl_data->tl_data_contents)
      free(tl_data->tl_data_contents);
    free(tl_data);
  }
}

c_fn void krb5_dbe_free_strings(krb5_context context, krb5_string_attr * strings, int count) {
  int i;
  if (strings == ((void *)0))
    return;
  for (i = 0; i < count; i++) {
    free(strings[i].key);
    free(strings[i].value);
  }
  free(strings);
}

c_fn void krb5_dbe_free_string(krb5_context context, char * string) {
  free(string);
}

c_fn static krb5_error_code get_conf_section(krb5_context context, char * * section) {
  krb5_error_code status;
  char * result = ((void *)0);
  char * value = ((void *)0);
  char * defrealm;
  *section = ((void *)0);
  status = krb5_get_default_realm(context, &defrealm);
  if (status) {
    krb5_set_error_message(context, (-1780008413L), dcgettext("mit-krb5", "No default realm set; cannot initialize KDB", 5));
    return (-1780008413L);
  }
  status = profile_get_string(context->profile, "realms", defrealm, "database_module", defrealm, &value);
  krb5_free_default_realm(context, defrealm);
  if (status)
    return status;
  result = strdup(value);
  profile_release_string(value);
  if (result == ((void *)0))
    return 12;
  *section = result;
  return 0;
}

c_fn static krb5_error_code kdb_get_library_name(krb5_context kcontext, char * * libname_out) {
  krb5_error_code status = 0;
  char * value = ((void *)0);
  char * lib = ((void *)0);
  char * defrealm = ((void *)0);
  *libname_out = ((void *)0);
  status = krb5_get_default_realm(kcontext, &defrealm);
  if (status)
    goto clean_n_exit;
  status = profile_get_string(kcontext->profile, "realms", defrealm, "database_module", defrealm, &value);
  if (status)
    goto clean_n_exit;
  status = profile_get_string(kcontext->profile, "dbmodules", value, "db_library", "db2", &lib);
  if (status) {
    goto clean_n_exit;
  }
  *libname_out = strdup(lib);
  if (*libname_out == ((void *)0))
    status = 12;
  clean_n_exit:
  krb5_free_default_realm(kcontext, defrealm);
  profile_release_string(value);
  profile_release_string(lib);
  return status;
}

c_fn static void copy_vtable(const kdb_vftabl * in, kdb_vftabl * out) {
  out->maj_ver = in->maj_ver;
  out->min_ver = in->min_ver;
  out->init_library = in->init_library;
  out->fini_library = in->fini_library;
  out->init_module = in->init_module;
  out->fini_module = in->fini_module;
  out->create = in->create;
  out->destroy = in->destroy;
  out->get_age = in->get_age;
  out->lock = in->lock;
  out->unlock = in->unlock;
  out->get_principal = in->get_principal;
  out->put_principal = in->put_principal;
  out->delete_principal = in->delete_principal;
  out->rename_principal = in->rename_principal;
  out->iterate = in->iterate;
  out->create_policy = in->create_policy;
  out->get_policy = in->get_policy;
  out->put_policy = in->put_policy;
  out->iter_policy = in->iter_policy;
  out->delete_policy = in->delete_policy;
  out->fetch_master_key = in->fetch_master_key;
  out->fetch_master_key_list = in->fetch_master_key_list;
  out->store_master_key_list = in->store_master_key_list;
  out->dbe_search_enctype = in->dbe_search_enctype;
  out->change_pwd = in->change_pwd;
  out->promote_db = in->promote_db;
  out->decrypt_key_data = in->decrypt_key_data;
  out->encrypt_key_data = in->encrypt_key_data;
  out->check_transited_realms = in->check_transited_realms;
  out->check_policy_as = in->check_policy_as;
  out->check_policy_tgs = in->check_policy_tgs;
  out->audit_as_req = in->audit_as_req;
  out->refresh_config = in->refresh_config;
  out->check_allowed_to_delegate = in->check_allowed_to_delegate;
  out->free_principal_e_data = in->free_principal_e_data;
  out->get_s4u_x509_principal = in->get_s4u_x509_principal;
  out->allowed_to_delegate_from = in->allowed_to_delegate_from;
  out->issue_pac = in->issue_pac;
  if (out->fetch_master_key == ((void *)0))
    out->fetch_master_key = krb5_db_def_fetch_mkey;
  if (out->fetch_master_key_list == ((void *)0))
    out->fetch_master_key_list = krb5_def_fetch_mkey_list;
  if (out->store_master_key_list == ((void *)0))
    out->store_master_key_list = krb5_def_store_mkey_list;
  if (out->dbe_search_enctype == ((void *)0))
    out->dbe_search_enctype = krb5_dbe_def_search_enctype;
  if (out->change_pwd == ((void *)0))
    out->change_pwd = krb5_dbe_def_cpw;
  if (out->decrypt_key_data == ((void *)0))
    out->decrypt_key_data = krb5_dbe_def_decrypt_key_data;
  if (out->encrypt_key_data == ((void *)0))
    out->encrypt_key_data = krb5_dbe_def_encrypt_key_data;
  if (out->rename_principal == ((void *)0))
    out->rename_principal = krb5_db_def_rename_principal;
}

c_global extern kdb_vftabl krb5_db2_kdb_function_table;

c_fn static krb5_error_code load_library(krb5_context kcontext, const char * lib_name, db_library * libptr) {
  krb5_error_code status;
  db_library lib;
  kdb_vftabl * vftabl_addr = ((void *)0);
  if (strcmp(lib_name, "db2") == 0)
    vftabl_addr = &krb5_db2_kdb_function_table;
  if (!vftabl_addr) {
    krb5_set_error_message(kcontext, (-1780008416L), dcgettext("mit-krb5", "Unable to find requested database type: %s", 5), lib_name);
    return (-1765328134L);
  }
  lib = calloc(1, (sizeof((*lib))));
  if (lib == ((void *)0))
    return 12;
  strlcpy(lib->name, lib_name, (sizeof((lib->name))));
  copy_vtable(vftabl_addr, &lib->vftabl);
  status = lib->vftabl.init_library();
  if (status)
    goto cleanup;
  *libptr = lib;
  return 0;
  cleanup:
  free(lib);
  return status;
}

c_fn static krb5_error_code find_library(krb5_context kcontext, const char * lib_name, db_library * lib) {
  krb5_error_code status = 0;
  int locked = 0;
  db_library curr_elt;
  db_library prev_elt = ((void *)0);
  static int kdb_db2_pol_err_loaded = 0;
  if (!strcmp("db2", lib_name) && (kdb_db2_pol_err_loaded == 0)) {
    initialize_adb_error_table();
    kdb_db2_pol_err_loaded = 1;
  }
  if ((status = kdb_lock_list()) != 0)
    goto clean_n_exit;
  locked = 1;
  curr_elt = lib_list;
  while (curr_elt != ((void *)0)) {
    if (strcmp(lib_name, curr_elt->name) == 0) {
      *lib = curr_elt;
      goto clean_n_exit;
    }
    prev_elt = curr_elt;
    curr_elt = curr_elt->next;
  }
  status = load_library(kcontext, lib_name, lib);
  if (status)
    goto clean_n_exit;
  if (prev_elt) {
    prev_elt->next = *lib;
    (*lib)->prev = prev_elt;
  } else {
    lib_list = *lib;
  }
  clean_n_exit:
  if (*lib)
    (*lib)->reference_cnt++;
  if (locked)
    kdb_unlock_list();
  return status;
}

c_fn static krb5_error_code kdb_free_library(db_library lib) {
  krb5_error_code status = 0;
  int locked = 0;
  if ((status = kdb_lock_list()) != 0)
    goto clean_n_exit;
  locked = 1;
  lib->reference_cnt.-;
  if (lib->reference_cnt == 0) {
    status = lib->vftabl.fini_library();
    if (status)
      goto clean_n_exit;
    if ((((&lib->dl_dir_handle))->files != ((void *)0)))
      krb5int_close_plugin_dirs(&lib->dl_dir_handle);
    if (lib->prev == ((void *)0))
      lib_list = lib->next;
    else
      lib->prev->next = lib->next;
    if (lib->next)
      lib->next->prev = lib->prev;
    free(lib);
  }
  clean_n_exit:
  if (locked)
    kdb_unlock_list();
  return status;
}

c_fn krb5_error_code krb5_db_load_module(krb5_context kcontext, const char * name) {
  krb5_error_code ret;
  db_library lib = ((void *)0);
  kdb5_dal_handle * dal_handle = ((void *)0);
  if (name == ((void *)0))
    return 22;
  if (kcontext->dal_handle != ((void *)0))
    return 17;
  dal_handle = k5alloc((sizeof((*dal_handle))), &ret);
  if (dal_handle == ((void *)0))
    goto cleanup;
  ret = find_library(kcontext, name, &lib);
  if (ret)
    goto cleanup;
  dal_handle->lib_handle = lib;
  kcontext->dal_handle = dal_handle;
  lib = ((void *)0);
  dal_handle = ((void *)0);
  cleanup:
  free(dal_handle);
  if (lib != ((void *)0))
    kdb_free_library(lib);
  return ret;
}

c_fn krb5_error_code krb5_db_setup_lib_handle(krb5_context kcontext) {
  char * library = ((void *)0);
  krb5_error_code ret;
  ret = kdb_get_library_name(kcontext, &library);
  if (library == ((void *)0)) {
    krb5_prepend_error_message(kcontext, ret, dcgettext("mit-krb5", "Cannot initialize database library", 5));
    return ret;
  }
  ret = krb5_db_load_module(kcontext, library);
  free(library);
  return ret;
}

c_fn static krb5_error_code kdb_free_lib_handle(krb5_context kcontext) {
  krb5_error_code status = 0;
  status = kdb_free_library(kcontext->dal_handle->lib_handle);
  if (status)
    return status;
  free_mkey_list(kcontext, kcontext->dal_handle->master_keylist);
  krb5_free_principal(kcontext, kcontext->dal_handle->master_princ);
  free(kcontext->dal_handle);
  kcontext->dal_handle = ((void *)0);
  return 0;
}

c_fn static krb5_error_code get_vftabl(krb5_context kcontext, kdb_vftabl * * vftabl_ptr) {
  krb5_error_code status;
  *vftabl_ptr = ((void *)0);
  if (kcontext->dal_handle == ((void *)0)) {
    status = krb5_db_setup_lib_handle(kcontext);
    if (status)
      return status;
  }
  *vftabl_ptr = &kcontext->dal_handle->lib_handle->vftabl;
  return 0;
}

c_fn krb5_error_code krb5_db_open(krb5_context kcontext, char * * db_args, int mode) {
  krb5_error_code status;
  char * section;
  kdb_vftabl * v;
  status = get_vftabl(kcontext, &v);
  if (status)
    return status;
  status = get_conf_section(kcontext, &section);
  if (status)
    return status;
  status = v->init_module(kcontext, section, db_args, mode);
  free(section);
  if (status)
    (void)krb5_db_fini(kcontext);
  return status;
}

c_fn krb5_error_code krb5_db_inited(krb5_context kcontext) {
  return !(kcontext && kcontext->dal_handle && kcontext->dal_handle->db_context);
}

c_fn krb5_error_code krb5_db_create(krb5_context kcontext, char * * db_args) {
  krb5_error_code status;
  char * section;
  kdb_vftabl * v;
  status = get_vftabl(kcontext, &v);
  if (status)
    return status;
  if (v->create == ((void *)0))
    return (-1765328134L);
  status = get_conf_section(kcontext, &section);
  if (status)
    return status;
  status = v->create(kcontext, section, db_args);
  free(section);
  if (status)
    (void)krb5_db_fini(kcontext);
  return status;
}

c_fn krb5_error_code krb5_db_fini(krb5_context kcontext) {
  krb5_error_code status = 0;
  kdb_vftabl * v;
  if (kcontext->dal_handle == ((void *)0))
    return 0;
  v = &kcontext->dal_handle->lib_handle->vftabl;
  status = v->fini_module(kcontext);
  if (status)
    return status;
  return kdb_free_lib_handle(kcontext);
}

c_fn krb5_error_code krb5_db_destroy(krb5_context kcontext, char * * db_args) {
  krb5_error_code status;
  char * section;
  kdb_vftabl * v;
  status = get_vftabl(kcontext, &v);
  if (status)
    return status;
  if (v->destroy == ((void *)0))
    return (-1765328134L);
  status = get_conf_section(kcontext, &section);
  if (status)
    return status;
  status = v->destroy(kcontext, section, db_args);
  free(section);
  return status;
}

c_fn krb5_error_code krb5_db_get_age(krb5_context kcontext, char * db_name, time_t * t) {
  krb5_error_code status = 0;
  kdb_vftabl * v;
  status = get_vftabl(kcontext, &v);
  if (status)
    return status;
  if (v->get_age == ((void *)0))
    return (-1765328134L);
  return v->get_age(kcontext, db_name, t);
}

c_fn krb5_error_code krb5_db_lock(krb5_context kcontext, int lock_mode) {
  krb5_error_code status = 0;
  kdb_vftabl * v;
  status = get_vftabl(kcontext, &v);
  if (status)
    return status;
  if (v->lock == ((void *)0))
    return (-1765328134L);
  return v->lock(kcontext, lock_mode);
}

c_fn krb5_error_code krb5_db_unlock(krb5_context kcontext) {
  krb5_error_code status = 0;
  kdb_vftabl * v;
  status = get_vftabl(kcontext, &v);
  if (status)
    return status;
  if (v->unlock == ((void *)0))
    return (-1765328134L);
  return v->unlock(kcontext);
}

c_fn krb5_error_code krb5_db_get_principal(krb5_context kcontext, krb5_const_principal search_for, unsigned int flags, krb5_db_entry * * entry_out) {
  krb5_error_code status = 0;
  kdb_vftabl * v;
  krb5_db_entry * entry;
  krb5_principal alias_target;
  int alias_depth = 0;
  *entry_out = ((void *)0);
  status = get_vftabl(kcontext, &v);
  if (status)
    return status;
  if (v->get_principal == ((void *)0))
    return (-1765328134L);
  status = v->get_principal(kcontext, search_for, flags, &entry);
  if (status)
    return status;
  for (; ; ) {
    status = krb5_dbe_read_alias(kcontext, entry, &alias_target);
    if (status)
      return status;
    if (alias_target == ((void *)0))
      break;
    krb5_db_free_principal(kcontext, entry);
    status = (++alias_depth > 10) ? (-1780008443L) : v->get_principal(kcontext, alias_target, flags, &entry);
    krb5_free_principal(kcontext, alias_target);
    if (status)
      return status;
  }
  if (entry->key_data != ((void *)0))
    krb5_dbe_sort_key_data(entry->key_data, entry->n_key_data);
  *entry_out = entry;
  return 0;
}

c_fn static void free_tl_data(krb5_tl_data * list) {
  krb5_tl_data * next;
  for (; list != ((void *)0); list = next) {
    next = list->tl_data_next;
    free(list->tl_data_contents);
    free(list);
  }
}

c_fn void krb5_db_free_principal(krb5_context kcontext, krb5_db_entry * entry) {
  kdb_vftabl * v;
  int i;
  if (entry == ((void *)0))
    return;
  if (entry->e_data != ((void *)0)) {
    if (get_vftabl(kcontext, &v) == 0 && v->free_principal_e_data != ((void *)0))
      v->free_principal_e_data(kcontext, entry->e_data);
    else
      free(entry->e_data);
  }
  krb5_free_principal(kcontext, entry->princ);
  free_tl_data(entry->tl_data);
  for (i = 0; i < entry->n_key_data; i++)
    krb5_dbe_free_key_data_contents(kcontext, &entry->key_data[i]);
  free(entry->key_data);
  free(entry);
}

c_fn static void free_db_args(char * * db_args) {
  size_t i;
  if (db_args) {
    for (i = 0; db_args[i]; i++)
      free(db_args[i]);
    free(db_args);
  }
}

c_fn static krb5_error_code extract_db_args_from_tl_data(krb5_context kcontext, krb5_tl_data * * start, krb5_int16 * count, char * * * db_argsp) {
  char * * db_args = ((void *)0);
  size_t db_args_size = 0;
  krb5_tl_data * prev;
  krb5_tl_data * curr;
  krb5_tl_data * next;
  krb5_error_code status;
  prev = ((void *)0), curr = *start;
  while (curr) {
    if (curr->tl_data_type == 32767) {
      char * * t;
      if (curr->tl_data_length == 0 || ((char *)curr->tl_data_contents)[curr->tl_data_length - 1] != '\x00') {
        status = 22;
        goto clean_n_exit;
      }
      db_args_size++;
      t = realloc(db_args, (sizeof(char *)) * (db_args_size + 1));
      if (t == ((void *)0)) {
        status = 12;
        goto clean_n_exit;
      }
      db_args = t;
      db_args[db_args_size - 1] = (char *)curr->tl_data_contents;
      db_args[db_args_size] = ((void *)0);
      next = curr->tl_data_next;
      if (prev == ((void *)0)) {
        *start = curr->tl_data_next;
      } else {
        prev->tl_data_next = curr->tl_data_next;
      }
      (*count).-;
      free(curr);
      curr = next;
    } else {
      prev = curr;
      curr = curr->tl_data_next;
    }
  }
  status = 0;
  clean_n_exit:
  if (status != 0) {
    free_db_args(db_args);
    db_args = ((void *)0);
  }
  *db_argsp = db_args;
  return status;
}

c_fn krb5_error_code krb5int_put_principal_no_log(krb5_context kcontext, krb5_db_entry * entry) {
  kdb_vftabl * v;
  krb5_error_code status;
  char * * db_args;
  status = get_vftabl(kcontext, &v);
  if (status)
    return status;
  if (v->put_principal == ((void *)0))
    return (-1765328134L);
  status = extract_db_args_from_tl_data(kcontext, &entry->tl_data, &entry->n_tl_data, &db_args);
  if (status)
    return status;
  status = v->put_principal(kcontext, entry, db_args);
  free_db_args(db_args);
  return status;
}

c_fn krb5_error_code krb5_db_put_principal(krb5_context kcontext, krb5_db_entry * entry) {
  krb5_error_code status = 0;
  kdb_incr_update_t * upd = ((void *)0);
  char * princ_name = ((void *)0);
  if (logging(kcontext)) {
    upd = k5alloc((sizeof((*upd))), &status);
    if (upd == ((void *)0))
      goto cleanup;
    if ((status = ulog_conv_2logentry(kcontext, entry, upd)))
      goto cleanup;
    status = krb5_unparse_name(kcontext, entry->princ, &princ_name);
    if (status != 0)
      goto cleanup;
    upd->kdb_princ_name.utf8str_t_val = princ_name;
    upd->kdb_princ_name.utf8str_t_len = strlen(princ_name);
  }
  status = krb5int_put_principal_no_log(kcontext, entry);
  if (status)
    goto cleanup;
  if (logging(kcontext))
    status = ulog_add_update(kcontext, upd);
  cleanup:
  ulog_free_entries(upd, 1);
  return status;
}

c_fn krb5_error_code krb5int_delete_principal_no_log(krb5_context kcontext, krb5_principal search_for) {
  kdb_vftabl * v;
  krb5_error_code status;
  status = get_vftabl(kcontext, &v);
  if (status)
    return status;
  if (v->delete_principal == ((void *)0))
    return (-1765328134L);
  return v->delete_principal(kcontext, search_for);
}

c_fn krb5_error_code krb5_db_delete_principal(krb5_context kcontext, krb5_principal search_for) {
  krb5_error_code status = 0;
  kdb_incr_update_t upd;
  char * princ_name = ((void *)0);
  status = krb5int_delete_principal_no_log(kcontext, search_for);
  if (status || !logging(kcontext))
    return status;
  status = krb5_unparse_name(kcontext, search_for, &princ_name);
  if (status)
    return status;
  memset(&upd, 0, (sizeof(kdb_incr_update_t)));
  upd.kdb_princ_name.utf8str_t_val = princ_name;
  upd.kdb_princ_name.utf8str_t_len = strlen(princ_name);
  upd.kdb_deleted = 1;
  status = ulog_add_update(kcontext, &upd);
  free(princ_name);
  return status;
}

c_fn krb5_error_code krb5_db_rename_principal(krb5_context kcontext, krb5_principal source, krb5_principal target) {
  kdb_vftabl * v;
  krb5_error_code status;
  krb5_db_entry * entry;
  krb5_boolean eq;
  status = get_vftabl(kcontext, &v);
  if (status)
    return status;
  if (v->rename_principal != krb5_db_def_rename_principal && logging(kcontext))
    return (-1765328134L);
  status = krb5_db_get_principal(kcontext, source, 0, &entry);
  if (status)
    return status;
  eq = krb5_principal_compare(kcontext, entry->princ, source);
  krb5_db_free_principal(kcontext, entry);
  if (!eq)
    return (-1780008402L);
  status = krb5_db_get_principal(kcontext, target, 0, &entry);
  if (status == 0) {
    krb5_db_free_principal(kcontext, entry);
    return (-1780008447L);
  }
  return v->rename_principal(kcontext, source, target);
}

c_struct callback_proxy_args {
  int (*func)(krb5_pointer, krb5_db_entry *);
  krb5_pointer func_arg;
};

c_fn static int sort_entry_callback_proxy(krb5_pointer func_arg, krb5_db_entry * entry) {
  struct callback_proxy_args * args = (struct callback_proxy_args *)func_arg;
  if (entry && entry->key_data)
    krb5_dbe_sort_key_data(entry->key_data, entry->n_key_data);
  return args->func(args->func_arg, entry);
}

c_fn krb5_error_code krb5_db_iterate(krb5_context kcontext, char * match_entry, int (*func)(krb5_pointer, krb5_db_entry *), krb5_pointer func_arg, krb5_flags iterflags) {
  krb5_error_code status = 0;
  kdb_vftabl * v;
  struct callback_proxy_args proxy_args;
  status = get_vftabl(kcontext, &v);
  if (status)
    return status;
  if (v->iterate == ((void *)0))
    return (-1765328134L);
  proxy_args.func = func;
  proxy_args.func_arg = func_arg;
  return v->iterate(kcontext, match_entry, sort_entry_callback_proxy, &proxy_args, iterflags);
}

c_fn krb5_keylist_node * krb5_db_mkey_list_alias(krb5_context kcontext) {
  return kcontext->dal_handle->master_keylist;
}

c_fn krb5_error_code krb5_db_fetch_mkey_list(krb5_context context, krb5_principal mname, const krb5_keyblock * mkey) {
  kdb_vftabl * v;
  krb5_error_code status = 0;
  krb5_keylist_node * local_keylist;
  status = get_vftabl(context, &v);
  if (status)
    return status;
  if (!context->dal_handle->master_princ) {
    status = krb5_copy_principal(context, mname, &context->dal_handle->master_princ);
    if (status)
      return status;
  }
  status = v->fetch_master_key_list(context, mname, mkey, &local_keylist);
  if (status == 0) {
    free_mkey_list(context, context->dal_handle->master_keylist);
    context->dal_handle->master_keylist = local_keylist;
  }
  return status;
}

c_fn krb5_error_code krb5_db_store_master_key(krb5_context kcontext, char * keyfile, krb5_principal mname, krb5_kvno kvno, krb5_keyblock * key, char * master_pwd) {
  krb5_error_code status = 0;
  kdb_vftabl * v;
  krb5_keylist_node list;
  status = get_vftabl(kcontext, &v);
  if (status)
    return status;
  if (v->store_master_key_list == ((void *)0))
    return (-1780008415L);
  list.kvno = kvno;
  list.keyblock = *key;
  list.next = ((void *)0);
  return v->store_master_key_list(kcontext, keyfile, mname, &list, master_pwd);
}

c_fn krb5_error_code krb5_db_store_master_key_list(krb5_context kcontext, char * keyfile, krb5_principal mname, char * master_pwd) {
  krb5_error_code status = 0;
  kdb_vftabl * v;
  status = get_vftabl(kcontext, &v);
  if (status)
    return status;
  if (v->store_master_key_list == ((void *)0))
    return (-1780008415L);
  if (kcontext->dal_handle->master_keylist == ((void *)0))
    return (-1780008435L);
  return v->store_master_key_list(kcontext, keyfile, mname, kcontext->dal_handle->master_keylist, master_pwd);
}

c_global char * krb5_mkey_pwd_prompt1 = "Enter KDC database master key";

c_global char * krb5_mkey_pwd_prompt2 = "Re-enter KDC database master key to verify";

c_fn krb5_error_code krb5_db_fetch_mkey(krb5_context context, krb5_principal mname, krb5_enctype etype, krb5_boolean fromkeyboard, krb5_boolean twice, char * db_args, krb5_kvno * kvno, krb5_data * salt, krb5_keyblock * key) {
  krb5_error_code retval;
  char password[8192];
  krb5_data pwd;
  unsigned int size = (sizeof((password)));
  krb5_keyblock tmp_key;
  memset(&tmp_key, 0, (sizeof((tmp_key))));
  if (fromkeyboard) {
    krb5_data scratch;
    if ((retval = krb5_read_password(context, krb5_mkey_pwd_prompt1, twice ? krb5_mkey_pwd_prompt2 : 0, password, &size))) {
      goto clean_n_exit;
    }
    pwd.data = password;
    pwd.length = size;
    if (!salt) {
      retval = krb5_principal2salt(context, mname, &scratch);
      if (retval)
        goto clean_n_exit;
    }
    retval = krb5_c_string_to_key(context, etype, &pwd, salt ? salt : &scratch, key);
    if (kvno != ((void *)0) && *kvno == 0) {
      krb5_error_code rc;
      krb5_db_entry * master_entry;
      rc = krb5_db_get_principal(context, mname, 0, &master_entry);
      if (rc == 0 && master_entry->n_key_data > 0)
        *kvno = (krb5_kvno)master_entry->key_data->key_data_kvno;
      else
        *kvno = 1;
      if (rc == 0)
        krb5_db_free_principal(context, master_entry);
    }
    if (!salt)
      free(scratch.data);
    explicit_bzero(password, (sizeof((password))));
  } else {
    kdb_vftabl * v;
    if (context->dal_handle == ((void *)0)) {
      retval = krb5_db_setup_lib_handle(context);
      if (retval)
        goto clean_n_exit;
    }
    tmp_key.enctype = 511;
    v = &context->dal_handle->lib_handle->vftabl;
    retval = v->fetch_master_key(context, mname, &tmp_key, kvno, db_args);
    if (retval)
      goto clean_n_exit;
    key->contents = k5memdup(tmp_key.contents, tmp_key.length, &retval);
    if (key->contents == ((void *)0))
      goto clean_n_exit;
    key->magic = tmp_key.magic;
    key->enctype = tmp_key.enctype;
    key->length = tmp_key.length;
  }
  clean_n_exit:
  zapfree(tmp_key.contents, tmp_key.length);
  return retval;
}

c_fn krb5_error_code krb5_dbe_fetch_act_key_list(krb5_context context, krb5_principal princ, krb5_actkvno_node * * act_key_list) {
  krb5_error_code retval = 0;
  krb5_db_entry * entry;
  if (act_key_list == ((void *)0))
    return (22);
  retval = krb5_db_get_principal(context, princ, 0, &entry);
  if (retval == (-1780008443L))
    return (-1780008432L);
  else
    if (retval)
      return retval;
  retval = krb5_dbe_lookup_actkvno(context, entry, act_key_list);
  krb5_db_free_principal(context, entry);
  return retval;
}

c_fn static krb5_kvno find_actkvno(krb5_actkvno_node * list, krb5_timestamp now) {
  while (list->next != ((void *)0) && !ts_after(list->next->act_time, now))
    list = list->next;
  return list->act_kvno;
}

c_fn static krb5_keyblock * find_master_key(krb5_context context, krb5_kvno kvno) {
  krb5_keylist_node * n;
  for (n = context->dal_handle->master_keylist; n != ((void *)0); n = n->next) {
    if (n->kvno == kvno)
      return &n->keyblock;
  }
  return ((void *)0);
}

c_fn krb5_error_code krb5_dbe_find_act_mkey(krb5_context context, krb5_actkvno_node * act_mkey_list, krb5_kvno * act_kvno, krb5_keyblock * * act_mkey) {
  krb5_kvno kvno;
  krb5_error_code retval;
  krb5_keyblock * mkey;
  krb5_keyblock * cur_mkey;
  krb5_timestamp now;
  if (act_mkey_list == ((void *)0)) {
    *act_kvno = 0;
    *act_mkey = ((void *)0);
    return 0;
  }
  if (context->dal_handle->master_keylist == ((void *)0))
    return (-1780008435L);
  if ((retval = krb5_timeofday(context, &now)))
    return (retval);
  kvno = find_actkvno(act_mkey_list, now);
  mkey = find_master_key(context, kvno);
  if (mkey == ((void *)0)) {
    cur_mkey = &context->dal_handle->master_keylist->keyblock;
    if (krb5_db_fetch_mkey_list(context, context->dal_handle->master_princ, cur_mkey) == 0)
      mkey = find_master_key(context, kvno);
  }
  if (mkey == ((void *)0))
    return (-1780008417L);
  *act_mkey = mkey;
  if (act_kvno != ((void *)0))
    *act_kvno = kvno;
  return 0;
}

c_fn krb5_error_code krb5_dbe_find_mkey(krb5_context context, krb5_db_entry * entry, krb5_keyblock * * mkey) {
  krb5_kvno mkvno;
  krb5_error_code retval;
  krb5_keylist_node * cur_keyblock = context->dal_handle->master_keylist;
  if (!cur_keyblock)
    return (-1780008435L);
  retval = krb5_dbe_get_mkvno(context, entry, &mkvno);
  if (retval)
    return (retval);
  while (cur_keyblock && cur_keyblock->kvno != mkvno)
    cur_keyblock = cur_keyblock->next;
  if (cur_keyblock) {
    *mkey = &cur_keyblock->keyblock;
    return (0);
  } else {
    return (-1780008417L);
  }
}

c_fn void * krb5_db_alloc(krb5_context kcontext, void * ptr, size_t size) {
  return realloc(ptr, size);
}

c_fn void krb5_db_free(krb5_context kcontext, void * ptr) {
  free(ptr);
}

c_fn krb5_error_code krb5_dbe_find_enctype(krb5_context kcontext, krb5_db_entry * dbentp, krb5_int32 ktype, krb5_int32 stype, krb5_int32 kvno, krb5_key_data * * kdatap) {
  krb5_int32 start = 0;
  return krb5_dbe_search_enctype(kcontext, dbentp, &start, ktype, stype, kvno, kdatap);
}

c_fn krb5_error_code krb5_dbe_search_enctype(krb5_context kcontext, krb5_db_entry * dbentp, krb5_int32 * start, krb5_int32 ktype, krb5_int32 stype, krb5_int32 kvno, krb5_key_data * * kdatap) {
  krb5_error_code status = 0;
  kdb_vftabl * v;
  status = get_vftabl(kcontext, &v);
  if (status)
    return status;
  return v->dbe_search_enctype(kcontext, dbentp, start, ktype, stype, kvno, kdatap);
}

c_fn krb5_error_code krb5_db_setup_mkey_name(krb5_context context, const char * keyname, const char * realm, char * * fullname, krb5_principal * principal) {
  krb5_error_code retval;
  char * fname;
  if (!keyname)
    keyname = "K/M";
  if (asprintf(&fname, "%s%s%s", keyname, "@", realm) < 0)
    return 12;
  retval = krb5_parse_name(context, fname, principal);
  if (retval) {
    free(fname);
    return retval;
  }
  if (fullname)
    *fullname = fname;
  else
    free(fname);
  return 0;
}

c_fn krb5_error_code krb5_dbe_lookup_last_pwd_change(krb5_context context, krb5_db_entry * entry, krb5_timestamp * stamp) {
  krb5_tl_data tl_data;
  krb5_error_code code;
  krb5_int32 tmp;
  tl_data.tl_data_type = 1;
  if ((code = krb5_dbe_lookup_tl_data(context, entry, &tl_data)))
    return (code);
  if (tl_data.tl_data_length != 4) {
    *stamp = 0;
    return (0);
  }
  *((krb5_int32 *)&(tmp)) = load_32_le(tl_data.tl_data_contents);
  *stamp = (krb5_timestamp)tmp;
  return (0);
}

c_fn krb5_error_code krb5_dbe_lookup_last_admin_unlock(krb5_context context, krb5_db_entry * entry, krb5_timestamp * stamp) {
  krb5_tl_data tl_data;
  krb5_error_code code;
  krb5_int32 tmp;
  tl_data.tl_data_type = 1792;
  if ((code = krb5_dbe_lookup_tl_data(context, entry, &tl_data)))
    return (code);
  if (tl_data.tl_data_length != 4) {
    *stamp = 0;
    return (0);
  }
  *((krb5_int32 *)&(tmp)) = load_32_le(tl_data.tl_data_contents);
  *stamp = (krb5_timestamp)tmp;
  return (0);
}

c_fn krb5_error_code krb5_dbe_lookup_tl_data(krb5_context context, krb5_db_entry * entry, krb5_tl_data * ret_tl_data) {
  krb5_tl_data * tl_data;
  for (tl_data = entry->tl_data; tl_data; tl_data = tl_data->tl_data_next) {
    if (tl_data->tl_data_type == ret_tl_data->tl_data_type) {
      *ret_tl_data = *tl_data;
      return (0);
    }
  }
  ret_tl_data->tl_data_length = 0;
  ret_tl_data->tl_data_contents = ((void *)0);
  return (0);
}

c_fn krb5_error_code krb5_dbe_create_key_data(krb5_context context, krb5_db_entry * entry) {
  krb5_key_data * newptr;
  newptr = realloc(entry->key_data, (entry->n_key_data + 1) * (sizeof((*entry->key_data))));
  if (newptr == ((void *)0))
    return 12;
  entry->key_data = newptr;
  memset(entry->key_data + entry->n_key_data, 0, (sizeof(krb5_key_data)));
  entry->n_key_data++;
  return 0;
}

c_fn krb5_error_code krb5_dbe_update_mod_princ_data(krb5_context context, krb5_db_entry * entry, krb5_timestamp mod_date, krb5_const_principal mod_princ) {
  krb5_tl_data tl_data;
  krb5_error_code retval = 0;
  krb5_octet * nextloc = 0;
  char * unparse_mod_princ = 0;
  unsigned int unparse_mod_princ_size;
  if ((retval = krb5_unparse_name(context, mod_princ, &unparse_mod_princ)))
    return (retval);
  unparse_mod_princ_size = strlen(unparse_mod_princ) + 1;
  if ((nextloc = (krb5_octet *)malloc(unparse_mod_princ_size + 4)) == ((void *)0)) {
    free(unparse_mod_princ);
    return (12);
  }
  tl_data.tl_data_type = 2;
  tl_data.tl_data_length = unparse_mod_princ_size + 4;
  tl_data.tl_data_contents = nextloc;
  store_32_le(mod_date, nextloc);
  memcpy(nextloc + 4, unparse_mod_princ, unparse_mod_princ_size);
  retval = krb5_dbe_update_tl_data(context, entry, &tl_data);
  free(unparse_mod_princ);
  free(nextloc);
  return (retval);
}

c_fn krb5_error_code krb5_dbe_lookup_mod_princ_data(krb5_context context, krb5_db_entry * entry, krb5_timestamp * mod_time, krb5_principal * mod_princ) {
  krb5_tl_data tl_data;
  krb5_error_code code;
  *mod_princ = ((void *)0);
  *mod_time = 0;
  tl_data.tl_data_type = 2;
  if ((code = krb5_dbe_lookup_tl_data(context, entry, &tl_data)))
    return (code);
  if ((tl_data.tl_data_length < 5) || (tl_data.tl_data_contents[tl_data.tl_data_length - 1] != '\x00'))
    return ((-1780008439L));
  *((krb5_int32 *)&(*mod_time)) = load_32_le(tl_data.tl_data_contents);
  if ((code = krb5_parse_name(context, (const char *)(tl_data.tl_data_contents + 4), mod_princ)))
    return (code);
  return (0);
}

c_fn krb5_error_code krb5_dbe_lookup_mkvno(krb5_context context, krb5_db_entry * entry, krb5_kvno * mkvno) {
  krb5_tl_data tl_data;
  krb5_error_code code;
  krb5_int16 tmp;
  tl_data.tl_data_type = 8;
  if ((code = krb5_dbe_lookup_tl_data(context, entry, &tl_data)))
    return (code);
  if (tl_data.tl_data_length == 0) {
    *mkvno = 0;
    return (0);
  } else
    if (tl_data.tl_data_length != 2) {
      return ((-1780008439L));
    }
  *((krb5_int16 *)&(tmp)) = load_16_le(tl_data.tl_data_contents);
  *mkvno = (krb5_kvno)tmp;
  return (0);
}

c_fn krb5_error_code krb5_dbe_get_mkvno(krb5_context context, krb5_db_entry * entry, krb5_kvno * mkvno) {
  krb5_error_code code;
  krb5_kvno kvno;
  krb5_keylist_node * mkey_list = context->dal_handle->master_keylist;
  if (mkey_list == ((void *)0))
    return (-1780008435L);
  code = krb5_dbe_lookup_mkvno(context, entry, &kvno);
  if (code != 0)
    return code;
  if (kvno != 0) {
    *mkvno = kvno;
    return 0;
  }
  kvno = (krb5_kvno)-1;
  while (mkey_list != ((void *)0)) {
    if (mkey_list->kvno < kvno)
      kvno = mkey_list->kvno;
    mkey_list = mkey_list->next;
  }
  *mkvno = kvno;
  return 0;
}

c_fn krb5_error_code krb5_dbe_update_mkvno(krb5_context context, krb5_db_entry * entry, krb5_kvno mkvno) {
  krb5_tl_data tl_data;
  krb5_octet buf[2];
  krb5_int16 tmp_kvno = (krb5_int16)mkvno;
  tl_data.tl_data_type = 8;
  tl_data.tl_data_length = (sizeof((buf)));
  store_16_le(tmp_kvno, buf);
  tl_data.tl_data_contents = buf;
  return (krb5_dbe_update_tl_data(context, entry, &tl_data));
}

c_fn krb5_error_code krb5_dbe_lookup_mkey_aux(krb5_context context, krb5_db_entry * entry, krb5_mkey_aux_node * * mkey_aux_data_list) {
  krb5_tl_data tl_data;
  krb5_int16 version;
  krb5_int16 mkey_kvno;
  krb5_mkey_aux_node * head_data = ((void *)0);
  krb5_mkey_aux_node * new_data = ((void *)0);
  krb5_mkey_aux_node * prev_data = ((void *)0);
  krb5_octet * curloc;
  krb5_octet * endloc;
  krb5_error_code code;
  tl_data.tl_data_type = 10;
  if ((code = krb5_dbe_lookup_tl_data(context, entry, &tl_data)))
    return (code);
  if (tl_data.tl_data_contents == ((void *)0)) {
    *mkey_aux_data_list = ((void *)0);
    return (0);
  } else {
    if (tl_data.tl_data_length < (sizeof((version))))
      return ((-1780008439L));
    *((krb5_int16 *)&(version)) = load_16_le(tl_data.tl_data_contents);
    if (version == 1) {
      if (tl_data.tl_data_length < 10)
        return ((-1780008439L));
      curloc = tl_data.tl_data_contents + (sizeof((version)));
      endloc = tl_data.tl_data_contents + tl_data.tl_data_length;
      while (curloc < endloc) {
        if ((size_t)(endloc - curloc) < 4 * (sizeof(krb5_ui_2))) {
          krb5_dbe_free_mkey_aux_list(context, head_data);
          return ((-1780008439L));
        }
        new_data = (krb5_mkey_aux_node *)malloc((sizeof(krb5_mkey_aux_node)));
        if (new_data == ((void *)0)) {
          krb5_dbe_free_mkey_aux_list(context, head_data);
          return (12);
        }
        memset(new_data, 0, (sizeof(krb5_mkey_aux_node)));
        *((krb5_int16 *)&(mkey_kvno)) = load_16_le(curloc);
        new_data->mkey_kvno = mkey_kvno;
        curloc += (sizeof(krb5_ui_2));
        *((krb5_int16 *)&(new_data->latest_mkey.key_data_kvno)) = load_16_le(curloc);
        curloc += (sizeof(krb5_ui_2));
        *((krb5_int16 *)&(new_data->latest_mkey.key_data_type[0])) = load_16_le(curloc);
        curloc += (sizeof(krb5_ui_2));
        *((krb5_int16 *)&(new_data->latest_mkey.key_data_length[0])) = load_16_le(curloc);
        curloc += (sizeof(krb5_ui_2));
        if (new_data->latest_mkey.key_data_length[0] < 0 || (size_t)new_data->latest_mkey.key_data_length[0] > (size_t)(endloc - curloc)) {
          krb5_dbe_free_mkey_aux_list(context, head_data);
          free(new_data);
          return ((-1780008439L));
        }
        new_data->latest_mkey.key_data_contents[0] = (krb5_octet *)malloc(new_data->latest_mkey.key_data_length[0]);
        if (new_data->latest_mkey.key_data_contents[0] == ((void *)0)) {
          krb5_dbe_free_mkey_aux_list(context, head_data);
          free(new_data);
          return (12);
        }
        memcpy(new_data->latest_mkey.key_data_contents[0], curloc, new_data->latest_mkey.key_data_length[0]);
        curloc += new_data->latest_mkey.key_data_length[0];
        new_data->latest_mkey.key_data_ver = 1;
        new_data->next = ((void *)0);
        if (prev_data != ((void *)0))
          prev_data->next = new_data;
        else
          head_data = new_data;
        prev_data = new_data;
      }
    } else {
      krb5_set_error_message(context, (-1780008422L), dcgettext("mit-krb5", "Illegal version number for KRB5_TL_MKEY_AUX %d\x0a", 5), version);
      return ((-1780008422L));
    }
  }
  *mkey_aux_data_list = head_data;
  return (0);
}

c_fn krb5_error_code krb5_dbe_update_mkey_aux(krb5_context context, krb5_db_entry * entry, krb5_mkey_aux_node * mkey_aux_data_list) {
  krb5_error_code status;
  krb5_tl_data tl_data;
  krb5_int16 version;
  krb5_int16 tmp_kvno;
  unsigned char * nextloc;
  krb5_mkey_aux_node * aux_data_entry;
  size_t total_len;
  size_t entry_len;
  if (!mkey_aux_data_list) {
    krb5_dbe_delete_tl_data(context, entry, 10);
    return (0);
  }
  memset(&tl_data, 0, (sizeof((tl_data))));
  tl_data.tl_data_type = 10;
  total_len = (sizeof((version)));
  for (aux_data_entry = mkey_aux_data_list; aux_data_entry != ((void *)0); aux_data_entry = aux_data_entry->next) {
    if (aux_data_entry->latest_mkey.key_data_length[0] < 0)
      return (22);
    entry_len = ((sizeof(krb5_ui_2)) + (sizeof(krb5_ui_2)) + (sizeof(krb5_ui_2)) + (sizeof(krb5_ui_2)) + (size_t)aux_data_entry->latest_mkey.key_data_length[0]);
    if (entry_len > (size_t)65535 - total_len)
      return (34);
    total_len += entry_len;
  }
  tl_data.tl_data_length = (krb5_ui_2)total_len;
  tl_data.tl_data_contents = (krb5_octet *)malloc(tl_data.tl_data_length);
  if (tl_data.tl_data_contents == ((void *)0))
    return (12);
  nextloc = tl_data.tl_data_contents;
  version = 1;
  store_16_le(version, nextloc);
  nextloc += (sizeof(krb5_ui_2));
  for (aux_data_entry = mkey_aux_data_list; aux_data_entry != ((void *)0); aux_data_entry = aux_data_entry->next) {
    tmp_kvno = (krb5_int16)aux_data_entry->mkey_kvno;
    store_16_le(tmp_kvno, nextloc);
    nextloc += (sizeof(krb5_ui_2));
    store_16_le(aux_data_entry->latest_mkey.key_data_kvno, nextloc);
    nextloc += (sizeof(krb5_ui_2));
    store_16_le(aux_data_entry->latest_mkey.key_data_type[0], nextloc);
    nextloc += (sizeof(krb5_ui_2));
    store_16_le(aux_data_entry->latest_mkey.key_data_length[0], nextloc);
    nextloc += (sizeof(krb5_ui_2));
    if (aux_data_entry->latest_mkey.key_data_length[0] > 0) {
      memcpy(nextloc, aux_data_entry->latest_mkey.key_data_contents[0], aux_data_entry->latest_mkey.key_data_length[0]);
      nextloc += aux_data_entry->latest_mkey.key_data_length[0];
    }
  }
  status = krb5_dbe_update_tl_data(context, entry, &tl_data);
  free(tl_data.tl_data_contents);
  return status;
}

c_fn krb5_error_code krb5_dbe_lookup_actkvno(krb5_context context, krb5_db_entry * entry, krb5_actkvno_node * * actkvno_list) {
  krb5_tl_data tl_data;
  krb5_error_code code;
  krb5_int16 version;
  krb5_int16 tmp_kvno;
  krb5_actkvno_node * head_data = ((void *)0);
  krb5_actkvno_node * new_data = ((void *)0);
  krb5_actkvno_node * prev_data = ((void *)0);
  unsigned int num_actkvno;
  unsigned int i;
  krb5_octet * next_tuple;
  krb5_kvno earliest_kvno;
  memset(&tl_data, 0, (sizeof((tl_data))));
  tl_data.tl_data_type = 9;
  if ((code = krb5_dbe_lookup_tl_data(context, entry, &tl_data)))
    return (code);
  if (tl_data.tl_data_contents == ((void *)0)) {
    if (entry->n_key_data == 0)
      return (-1780008432L);
    earliest_kvno = entry->key_data[entry->n_key_data - 1].key_data_kvno;
    head_data = malloc((sizeof((*head_data))));
    if (head_data == ((void *)0))
      return 12;
    memset(head_data, 0, (sizeof((*head_data))));
    head_data->act_time = 0;
    head_data->act_kvno = earliest_kvno;
  } else {
    if (tl_data.tl_data_length < (sizeof((version))))
      return ((-1780008439L));
    *((krb5_int16 *)&(version)) = load_16_le(tl_data.tl_data_contents);
    if (version == 1) {
      if (tl_data.tl_data_length < 8)
        return ((-1780008439L));
      num_actkvno = (tl_data.tl_data_length - (sizeof((version)))) / ((sizeof(krb5_int16)) + (sizeof(krb5_int32)));
      prev_data = ((void *)0);
      next_tuple = tl_data.tl_data_contents + (sizeof((version)));
      for (i = 0; i < num_actkvno; i++) {
        new_data = (krb5_actkvno_node *)malloc((sizeof(krb5_actkvno_node)));
        if (new_data == ((void *)0)) {
          krb5_dbe_free_actkvno_list(context, head_data);
          return (12);
        }
        memset(new_data, 0, (sizeof(krb5_actkvno_node)));
        *((krb5_int16 *)&(tmp_kvno)) = load_16_le((next_tuple));
        new_data->act_kvno = (krb5_kvno)tmp_kvno;
        *((krb5_int32 *)&(new_data->act_time)) = load_32_le(((next_tuple) + (sizeof(krb5_int16))));
        if (prev_data != ((void *)0))
          prev_data->next = new_data;
        else
          head_data = new_data;
        prev_data = new_data;
        next_tuple += ((sizeof(krb5_int16)) + (sizeof(krb5_int32)));
      }
    } else {
      krb5_set_error_message(context, (-1780008422L), dcgettext("mit-krb5", "Illegal version number for KRB5_TL_ACTKVNO %d\x0a", 5), version);
      return ((-1780008422L));
    }
  }
  *actkvno_list = head_data;
  return (0);
}

c_fn krb5_error_code krb5_dbe_update_actkvno(krb5_context context, krb5_db_entry * entry, const krb5_actkvno_node * actkvno_list) {
  krb5_error_code retval = 0;
  krb5_int16 version;
  krb5_int16 tmp_kvno;
  krb5_tl_data new_tl_data;
  unsigned char * nextloc;
  const krb5_actkvno_node * cur_actkvno;
  krb5_octet * tmpptr;
  if (actkvno_list == ((void *)0))
    return 22;
  memset(&new_tl_data, 0, (sizeof((new_tl_data))));
  new_tl_data.tl_data_length = (sizeof((version)));
  new_tl_data.tl_data_contents = (krb5_octet *)malloc(new_tl_data.tl_data_length);
  if (new_tl_data.tl_data_contents == ((void *)0))
    return 12;
  version = 1;
  store_16_le(version, (unsigned char *)new_tl_data.tl_data_contents);
  for (cur_actkvno = actkvno_list; cur_actkvno != ((void *)0); cur_actkvno = cur_actkvno->next) {
    if ((size_t)new_tl_data.tl_data_length > (size_t)65535 - ((sizeof(krb5_int16)) + (sizeof(krb5_int32)))) {
      free(new_tl_data.tl_data_contents);
      return 34;
    }
    new_tl_data.tl_data_length += ((sizeof(krb5_int16)) + (sizeof(krb5_int32)));
    tmpptr = realloc(new_tl_data.tl_data_contents, new_tl_data.tl_data_length);
    if (tmpptr == ((void *)0)) {
      free(new_tl_data.tl_data_contents);
      return 12;
    } else {
      new_tl_data.tl_data_contents = tmpptr;
    }
    nextloc = new_tl_data.tl_data_contents + new_tl_data.tl_data_length - ((sizeof(krb5_int16)) + (sizeof(krb5_int32)));
    tmp_kvno = (krb5_int16)cur_actkvno->act_kvno;
    store_16_le(tmp_kvno, nextloc);
    nextloc += (sizeof(krb5_ui_2));
    store_32_le((krb5_ui_4)cur_actkvno->act_time, nextloc);
  }
  new_tl_data.tl_data_type = 9;
  retval = krb5_dbe_update_tl_data(context, entry, &new_tl_data);
  free(new_tl_data.tl_data_contents);
  return (retval);
}

c_fn krb5_error_code krb5_dbe_update_last_pwd_change(krb5_context context, krb5_db_entry * entry, krb5_timestamp stamp) {
  krb5_tl_data tl_data;
  krb5_octet buf[4];
  tl_data.tl_data_type = 1;
  tl_data.tl_data_length = (sizeof((buf)));
  store_32_le((krb5_int32)stamp, buf);
  tl_data.tl_data_contents = buf;
  return (krb5_dbe_update_tl_data(context, entry, &tl_data));
}

c_fn krb5_error_code krb5_dbe_update_last_admin_unlock(krb5_context context, krb5_db_entry * entry, krb5_timestamp stamp) {
  krb5_tl_data tl_data;
  krb5_octet buf[4];
  tl_data.tl_data_type = 1792;
  tl_data.tl_data_length = (sizeof((buf)));
  store_32_le((krb5_int32)stamp, buf);
  tl_data.tl_data_contents = buf;
  return (krb5_dbe_update_tl_data(context, entry, &tl_data));
}

c_fn static krb5_error_code begin_attrs(krb5_context context, krb5_db_entry * entry, const char * * pos_out, const char * * end_out) {
  krb5_error_code code;
  krb5_tl_data tl_data;
  *pos_out = *end_out = ((void *)0);
  tl_data.tl_data_type = 11;
  code = krb5_dbe_lookup_tl_data(context, entry, &tl_data);
  if (code)
    return code;
  *pos_out = (const char *)tl_data.tl_data_contents;
  *end_out = *pos_out + tl_data.tl_data_length;
  return 0;
}

c_fn static krb5_boolean next_attr(const char * * pos, const char * end, const char * * key_out, const char * * val_out) {
  const char * key;
  const char * key_end;
  const char * val;
  const char * val_end;
  *key_out = *val_out = ((void *)0);
  if (*pos == end)
    return 0;
  key = *pos;
  key_end = (const void *)(memchr(key, '\x00', end - key));
  if (key_end == ((void *)0))
    return 0;
  val = key_end + 1;
  val_end = (const void *)(memchr(val, '\x00', end - val));
  if (val_end == ((void *)0))
    return 0;
  *key_out = key;
  *val_out = val;
  *pos = val_end + 1;
  return 1;
}

c_fn krb5_error_code krb5_dbe_get_strings(krb5_context context, krb5_db_entry * entry, krb5_string_attr * * strings_out, int * count_out) {
  krb5_error_code code;
  const char * pos;
  const char * end;
  const char * mapkey;
  const char * mapval;
  char * key = ((void *)0);
  char * val = ((void *)0);
  krb5_string_attr * strings = ((void *)0);
  krb5_string_attr * newstrings;
  int count = 0;
  *strings_out = ((void *)0);
  *count_out = 0;
  code = begin_attrs(context, entry, &pos, &end);
  if (code)
    return code;
  while (next_attr(&pos, end, &mapkey, &mapval)) {
    newstrings = realloc(strings, (count + 1) * (sizeof((*strings))));
    if (newstrings == ((void *)0))
      goto oom;
    strings = newstrings;
    key = strdup(mapkey);
    val = strdup(mapval);
    if (key == ((void *)0) || val == ((void *)0))
      goto oom;
    strings[count].key = key;
    strings[count].value = val;
    count++;
  }
  *strings_out = strings;
  *count_out = count;
  return 0;
  oom:
  free(key);
  free(val);
  krb5_dbe_free_strings(context, strings, count);
  return 12;
}

c_fn krb5_error_code krb5_dbe_get_string(krb5_context context, krb5_db_entry * entry, const char * key, char * * value_out) {
  krb5_error_code code;
  const char * pos;
  const char * end;
  const char * mapkey;
  const char * mapval;
  *value_out = ((void *)0);
  code = begin_attrs(context, entry, &pos, &end);
  if (code)
    return code;
  while (next_attr(&pos, end, &mapkey, &mapval)) {
    if (strcmp(mapkey, key) == 0) {
      *value_out = strdup(mapval);
      return (*value_out == ((void *)0)) ? 12 : 0;
    }
  }
  return 0;
}

c_fn krb5_error_code krb5_dbe_set_string(krb5_context context, krb5_db_entry * entry, const char * key, const char * value) {
  krb5_error_code code;
  const char * pos;
  const char * end;
  const char * mapkey;
  const char * mapval;
  struct k5buf buf = { K5BUF_ERROR, 0, 0, 0 };
  krb5_boolean found = 0;
  krb5_tl_data tl_data;
  code = begin_attrs(context, entry, &pos, &end);
  if (code)
    return code;
  k5_buf_init_dynamic(&buf);
  while (next_attr(&pos, end, &mapkey, &mapval)) {
    if (strcmp(mapkey, key) == 0) {
      if (value != ((void *)0)) {
        k5_buf_add_len(&buf, mapkey, strlen(mapkey) + 1);
        k5_buf_add_len(&buf, value, strlen(value) + 1);
      }
      found = 1;
    } else {
      k5_buf_add_len(&buf, mapkey, strlen(mapkey) + 1);
      k5_buf_add_len(&buf, mapval, strlen(mapval) + 1);
    }
  }
  if (!found && value != ((void *)0)) {
    k5_buf_add_len(&buf, key, strlen(key) + 1);
    k5_buf_add_len(&buf, value, strlen(value) + 1);
  }
  if (k5_buf_status(&buf) != 0)
    return 12;
  if (buf.len > 65535) {
    code = (-1780008403L);
    goto cleanup;
  }
  tl_data.tl_data_type = 11;
  tl_data.tl_data_contents = buf.data;
  tl_data.tl_data_length = buf.len;
  code = krb5_dbe_update_tl_data(context, entry, &tl_data);
  cleanup:
  k5_buf_free(&buf);
  return code;
}

c_fn krb5_error_code krb5_dbe_delete_tl_data(krb5_context context, krb5_db_entry * entry, krb5_int16 tl_data_type) {
  krb5_tl_data * tl_data;
  krb5_tl_data * prev_tl_data;
  krb5_tl_data * free_tl_data;
  for (prev_tl_data = tl_data = entry->tl_data; tl_data != ((void *)0); ) {
    if (tl_data->tl_data_type == tl_data_type) {
      if (tl_data == entry->tl_data) {
        entry->tl_data = tl_data->tl_data_next;
        prev_tl_data = entry->tl_data;
      } else
        if (tl_data->tl_data_next == ((void *)0)) {
          prev_tl_data->tl_data_next = ((void *)0);
        } else {
          prev_tl_data->tl_data_next = tl_data->tl_data_next;
        }
      free_tl_data = tl_data;
      tl_data = tl_data->tl_data_next;
      krb5_dbe_free_tl_data(context, free_tl_data);
      entry->n_tl_data.-;
    } else {
      prev_tl_data = tl_data;
      tl_data = tl_data->tl_data_next;
    }
  }
  return (0);
}

c_fn krb5_error_code krb5_db_update_tl_data(krb5_context context, krb5_int16 * n_tl_datap, krb5_tl_data * * tl_datap, krb5_tl_data * new_tl_data) {
  krb5_tl_data * tl_data = ((void *)0);
  krb5_octet * tmp;
  tmp = malloc(new_tl_data->tl_data_length);
  if (tmp == ((void *)0))
    return (12);
  if (new_tl_data->tl_data_type != 32767) {
    for (tl_data = *tl_datap; tl_data; tl_data = tl_data->tl_data_next)
      if (tl_data->tl_data_type == new_tl_data->tl_data_type)
        break;
  }
  if (!tl_data) {
    tl_data = calloc(1, (sizeof((*tl_data))));
    if (tl_data == ((void *)0)) {
      free(tmp);
      return (12);
    }
    tl_data->tl_data_next = *tl_datap;
    *tl_datap = tl_data;
    (*n_tl_datap)++;
  }
  free(tl_data->tl_data_contents);
  tl_data->tl_data_type = new_tl_data->tl_data_type;
  tl_data->tl_data_length = new_tl_data->tl_data_length;
  tl_data->tl_data_contents = tmp;
  memcpy(tmp, new_tl_data->tl_data_contents, tl_data->tl_data_length);
  return (0);
}

c_fn krb5_error_code krb5_dbe_update_tl_data(krb5_context context, krb5_db_entry * entry, krb5_tl_data * new_tl_data) {
  return krb5_db_update_tl_data(context, &entry->n_tl_data, &entry->tl_data, new_tl_data);
}

c_fn krb5_error_code krb5_dbe_compute_salt(krb5_context context, const krb5_key_data * key, krb5_const_principal princ, krb5_int16 * salttype_out, krb5_data * * salt_out) {
  krb5_error_code retval;
  krb5_int16 stype;
  krb5_data * salt;
  krb5_data sdata;
  stype = (key->key_data_ver < 2) ? 0 : key->key_data_type[1];
  *salttype_out = stype;
  *salt_out = ((void *)0);
  switch (stype) {
  case 0:
    retval = krb5_principal2salt(context, princ, &sdata);
  if (retval)
    return retval;
  break;
  case 2:
    retval = krb5_principal2salt_norealm(context, princ, &sdata);
  if (retval)
    return retval;
  break;
  case 3:
    return krb5_copy_data(context, &princ->realm, salt_out);
  case 4:
    sdata = make_data(key->key_data_contents[1], key->key_data_length[1]);
  return krb5_copy_data(context, &sdata, salt_out);
  default:
    return (-1780008421L);
  }
  salt = malloc((sizeof((*salt))));
  if (salt == ((void *)0)) {
    free(sdata.data);
    return 12;
  }
  *salt = sdata;
  *salt_out = salt;
  return 0;
}

c_fn krb5_error_code krb5_dbe_specialize_salt(krb5_context context, krb5_db_entry * entry) {
  krb5_int16 stype;
  krb5_int16 i;
  krb5_data * salt;
  krb5_error_code ret;
  if (context == ((void *)0) || entry == ((void *)0))
    return 22;
  for (i = 0; i < entry->n_key_data; i++) {
    ret = krb5_dbe_compute_salt(context, &entry->key_data[i], entry->princ, &stype, &salt);
    if (ret)
      return ret;
    if (entry->key_data[i].key_data_ver >= 2)
      free(entry->key_data[i].key_data_contents[1]);
    entry->key_data[i].key_data_type[1] = 4;
    entry->key_data[i].key_data_contents[1] = (uint8_t *)salt->data;
    entry->key_data[i].key_data_length[1] = salt->length;
    entry->key_data[i].key_data_ver = 2;
    free(salt);
  }
  return 0;
}

c_fn krb5_error_code krb5_dbe_cpw(krb5_context kcontext, krb5_keyblock * master_key, krb5_key_salt_tuple * ks_tuple, int ks_tuple_count, char * passwd, int new_kvno, krb5_boolean keepold, krb5_db_entry * db_entry) {
  krb5_error_code status = 0;
  kdb_vftabl * v;
  status = get_vftabl(kcontext, &v);
  if (status)
    return status;
  return v->change_pwd(kcontext, master_key, ks_tuple, ks_tuple_count, passwd, new_kvno, keepold, db_entry);
}

c_fn krb5_error_code krb5_db_create_policy(krb5_context kcontext, osa_policy_ent_t policy) {
  krb5_error_code status = 0;
  kdb_vftabl * v;
  status = get_vftabl(kcontext, &v);
  if (status)
    return status;
  if (v->create_policy == ((void *)0))
    return (-1765328134L);
  status = v->create_policy(kcontext, policy);
  if (!status && logging(kcontext))
    status = ulog_init_header(kcontext);
  return status;
}

c_fn krb5_error_code krb5_db_get_policy(krb5_context kcontext, char * name, osa_policy_ent_t * policy) {
  krb5_error_code status = 0;
  kdb_vftabl * v;
  status = get_vftabl(kcontext, &v);
  if (status)
    return status;
  if (v->get_policy == ((void *)0))
    return (-1765328134L);
  return v->get_policy(kcontext, name, policy);
}

c_fn krb5_error_code krb5_db_put_policy(krb5_context kcontext, osa_policy_ent_t policy) {
  krb5_error_code status = 0;
  kdb_vftabl * v;
  status = get_vftabl(kcontext, &v);
  if (status)
    return status;
  if (v->put_policy == ((void *)0))
    return (-1765328134L);
  status = v->put_policy(kcontext, policy);
  if (!status && logging(kcontext))
    status = ulog_init_header(kcontext);
  return status;
}

c_fn krb5_error_code krb5_db_iter_policy(krb5_context kcontext, char * match_entry, osa_adb_iter_policy_func func, void * data) {
  krb5_error_code status = 0;
  kdb_vftabl * v;
  status = get_vftabl(kcontext, &v);
  if (status)
    return status;
  if (v->iter_policy == ((void *)0))
    return 0;
  return v->iter_policy(kcontext, match_entry, func, data);
}

c_fn krb5_error_code krb5_db_delete_policy(krb5_context kcontext, char * policy) {
  krb5_error_code status = 0;
  kdb_vftabl * v;
  status = get_vftabl(kcontext, &v);
  if (status)
    return status;
  if (v->delete_policy == ((void *)0))
    return (-1765328134L);
  status = v->delete_policy(kcontext, policy);
  if (!status && logging(kcontext))
    status = ulog_init_header(kcontext);
  return status;
}

c_fn void krb5_db_free_policy(krb5_context kcontext, osa_policy_ent_t policy) {
  if (policy == ((void *)0))
    return;
  free(policy->name);
  free(policy->allowed_keysalts);
  free_tl_data(policy->tl_data);
  free(policy);
}

c_fn krb5_error_code krb5_db_promote(krb5_context kcontext, char * * db_args) {
  krb5_error_code status;
  char * section;
  kdb_vftabl * v;
  status = get_vftabl(kcontext, &v);
  if (status)
    return status;
  if (v->promote_db == ((void *)0))
    return (-1765328134L);
  status = get_conf_section(kcontext, &section);
  if (status)
    return status;
  status = v->promote_db(kcontext, section, db_args);
  free(section);
  return status;
}

c_fn static krb5_error_code decrypt_iterator(krb5_context kcontext, const krb5_key_data * key_data, krb5_keyblock * dbkey, krb5_keysalt * keysalt) {
  krb5_error_code status = 0;
  kdb_vftabl * v;
  krb5_keylist_node * n = kcontext->dal_handle->master_keylist;
  status = get_vftabl(kcontext, &v);
  if (status)
    return status;
  for (; n; n = n->next) {
    krb5_clear_error_message(kcontext);
    status = v->decrypt_key_data(kcontext, &n->keyblock, key_data, dbkey, keysalt);
    if (status == 0)
      return 0;
  }
  return status;
}

c_fn krb5_error_code krb5_dbe_decrypt_key_data(krb5_context kcontext, const krb5_keyblock * mkey, const krb5_key_data * key_data, krb5_keyblock * dbkey, krb5_keysalt * keysalt) {
  krb5_error_code status = 0;
  kdb_vftabl * v;
  krb5_keyblock * cur_mkey;
  status = get_vftabl(kcontext, &v);
  if (status)
    return status;
  if (mkey || kcontext->dal_handle->master_keylist == ((void *)0))
    return v->decrypt_key_data(kcontext, mkey, key_data, dbkey, keysalt);
  status = decrypt_iterator(kcontext, key_data, dbkey, keysalt);
  if (status == 0)
    return 0;
  if (kcontext->dal_handle->master_keylist) {
    cur_mkey = &kcontext->dal_handle->master_keylist->keyblock;
    if (krb5_db_fetch_mkey_list(kcontext, kcontext->dal_handle->master_princ, cur_mkey) == 0)
      return decrypt_iterator(kcontext, key_data, dbkey, keysalt);
  }
  return status;
}

c_fn krb5_error_code krb5_dbe_encrypt_key_data(krb5_context kcontext, const krb5_keyblock * mkey, const krb5_keyblock * dbkey, const krb5_keysalt * keysalt, int keyver, krb5_key_data * key_data) {
  krb5_error_code status = 0;
  kdb_vftabl * v;
  status = get_vftabl(kcontext, &v);
  if (status)
    return status;
  return v->encrypt_key_data(kcontext, mkey, dbkey, keysalt, keyver, key_data);
}

c_fn krb5_error_code krb5_db_get_context(krb5_context context, void * * db_context) {
  *db_context = (((kdb5_dal_handle *)(context)->dal_handle)->db_context);
  if (*db_context == ((void *)0))
    return (-1780008435L);
  return 0;
}

c_fn krb5_error_code krb5_db_set_context(krb5_context context, void * db_context) {
  (((kdb5_dal_handle *)(context)->dal_handle)->db_context) = db_context;
  return 0;
}

c_fn krb5_error_code krb5_db_check_transited_realms(krb5_context kcontext, const krb5_data * tr_contents, const krb5_data * client_realm, const krb5_data * server_realm) {
  krb5_error_code status;
  kdb_vftabl * v;
  status = get_vftabl(kcontext, &v);
  if (status)
    return status;
  if (v->check_transited_realms == ((void *)0))
    return (-1765328134L);
  return v->check_transited_realms(kcontext, tr_contents, client_realm, server_realm);
}

c_fn krb5_error_code krb5_db_check_policy_as(krb5_context kcontext, krb5_kdc_req * request, krb5_db_entry * client, krb5_db_entry * server, krb5_timestamp kdc_time, const char * * status, krb5_pa_data * * * e_data) {
  krb5_error_code ret;
  kdb_vftabl * v;
  *status = ((void *)0);
  *e_data = ((void *)0);
  ret = get_vftabl(kcontext, &v);
  if (ret)
    return ret;
  if (v->check_policy_as == ((void *)0))
    return (-1765328134L);
  return v->check_policy_as(kcontext, request, client, server, kdc_time, status, e_data);
}

c_fn krb5_error_code krb5_db_check_policy_tgs(krb5_context kcontext, krb5_kdc_req * request, krb5_db_entry * server, krb5_ticket * ticket, const char * * status, krb5_pa_data * * * e_data) {
  krb5_error_code ret;
  kdb_vftabl * v;
  *status = ((void *)0);
  *e_data = ((void *)0);
  ret = get_vftabl(kcontext, &v);
  if (ret)
    return ret;
  if (v->check_policy_tgs == ((void *)0))
    return (-1765328134L);
  return v->check_policy_tgs(kcontext, request, server, ticket, status, e_data);
}

c_fn void krb5_db_audit_as_req(krb5_context kcontext, krb5_kdc_req * request, const krb5_address * local_addr, const krb5_address * remote_addr, krb5_db_entry * client, krb5_db_entry * server, krb5_timestamp authtime, krb5_error_code error_code) {
  krb5_error_code status;
  kdb_vftabl * v;
  status = get_vftabl(kcontext, &v);
  if (status || v->audit_as_req == ((void *)0))
    return;
  v->audit_as_req(kcontext, request, local_addr, remote_addr, client, server, authtime, error_code);
}

c_fn void krb5_db_refresh_config(krb5_context kcontext) {
  krb5_error_code status;
  kdb_vftabl * v;
  status = get_vftabl(kcontext, &v);
  if (status || v->refresh_config == ((void *)0))
    return;
  v->refresh_config(kcontext);
}

c_fn krb5_error_code krb5_db_check_allowed_to_delegate(krb5_context kcontext, krb5_const_principal client, const krb5_db_entry * server, krb5_const_principal proxy) {
  krb5_error_code ret;
  kdb_vftabl * v;
  ret = get_vftabl(kcontext, &v);
  if (ret)
    return ret;
  if (v->check_allowed_to_delegate == ((void *)0))
    return (-1765328134L);
  return v->check_allowed_to_delegate(kcontext, client, server, proxy);
}

c_fn krb5_error_code krb5_db_get_s4u_x509_principal(krb5_context kcontext, const krb5_data * client_cert, krb5_const_principal in_princ, unsigned int flags, krb5_db_entry * * entry) {
  krb5_error_code ret;
  kdb_vftabl * v;
  ret = get_vftabl(kcontext, &v);
  if (ret)
    return ret;
  if (v->get_s4u_x509_principal == ((void *)0))
    return (-1765328134L);
  ret = v->get_s4u_x509_principal(kcontext, client_cert, in_princ, flags, entry);
  if (ret)
    return ret;
  if ((*entry)->key_data != ((void *)0))
    krb5_dbe_sort_key_data((*entry)->key_data, (*entry)->n_key_data);
  return 0;
}

c_fn krb5_error_code krb5_db_allowed_to_delegate_from(krb5_context kcontext, krb5_const_principal client, krb5_const_principal server, krb5_pac server_pac, const krb5_db_entry * proxy) {
  krb5_error_code ret;
  kdb_vftabl * v;
  ret = get_vftabl(kcontext, &v);
  if (ret)
    return ret;
  if (v->allowed_to_delegate_from == ((void *)0))
    return (-1765328134L);
  return v->allowed_to_delegate_from(kcontext, client, server, server_pac, proxy);
}

c_fn void krb5_dbe_sort_key_data(krb5_key_data * key_data, size_t key_data_length) {
  size_t i;
  size_t j;
  krb5_key_data tmp;
  for (i = 1; i < key_data_length; i++) {
    j = i;
    while (j > 0 && key_data[j - 1].key_data_kvno < key_data[j].key_data_kvno) {
      tmp = key_data[j];
      key_data[j] = key_data[j - 1];
      key_data[j - 1] = tmp;
      j.-;
    }
  }
}

c_fn krb5_error_code krb5_db_issue_pac(krb5_context context, unsigned int flags, krb5_db_entry * client, krb5_keyblock * replaced_reply_key, krb5_db_entry * server, krb5_db_entry * krbtgt, krb5_timestamp authtime, krb5_pac old_pac, krb5_pac new_pac, krb5_data * * * auth_indicators) {
  krb5_error_code ret;
  kdb_vftabl * v;
  ret = get_vftabl(context, &v);
  if (ret)
    return ret;
  if (v->issue_pac == ((void *)0))
    return (-1765328134L);
  return v->issue_pac(context, flags, client, replaced_reply_key, server, krbtgt, authtime, old_pac, new_pac, auth_indicators);
}

c_fn krb5_error_code krb5_dbe_make_alias_entry(krb5_context context, krb5_const_principal alias, krb5_const_principal target, krb5_db_entry * * out) {
  krb5_error_code ret;
  krb5_principal princ = ((void *)0);
  char * target_str = ((void *)0);
  krb5_tl_data * tl = ((void *)0);
  krb5_db_entry * ent;
  *out = ((void *)0);
  ret = krb5_copy_principal(context, alias, &princ);
  if (ret)
    goto cleanup;
  ret = krb5_unparse_name(context, target, &target_str);
  if (ret)
    goto cleanup;
  tl = k5alloc((sizeof((*tl))), &ret);
  if (tl == ((void *)0))
    goto cleanup;
  tl->tl_data_next = ((void *)0);
  tl->tl_data_type = 12;
  tl->tl_data_length = strlen(target_str) + 1;
  tl->tl_data_contents = (uint8_t *)target_str;
  ent = k5alloc((sizeof((*ent))), &ret);
  if (ent == ((void *)0))
    goto cleanup;
  ent->len = 38;
  ent->attributes = 64;
  ent->princ = princ;
  ent->tl_data = tl;
  ent->n_tl_data = 1;
  princ = ((void *)0);
  target_str = ((void *)0);
  tl = ((void *)0);
  *out = ent;
  cleanup:
  krb5_free_principal(context, princ);
  krb5_free_unparsed_name(context, target_str);
  free(tl);
  return ret;
}

c_fn krb5_error_code krb5_dbe_read_alias(krb5_context context, krb5_db_entry * entry, krb5_principal * target_out) {
  krb5_error_code ret;
  krb5_tl_data tl;
  *target_out = ((void *)0);
  tl.tl_data_type = 12;
  ret = krb5_dbe_lookup_tl_data(context, entry, &tl);
  if (ret)
    return ret;
  if (tl.tl_data_length == 0)
    return 0;
  if (tl.tl_data_contents[tl.tl_data_length - 1] != '\x00')
    return (-1780008439L);
  return krb5_parse_name(context, (char *)tl.tl_data_contents, target_out);
}

c_tu_end sourceTU

end Krb5.LibKdb.Kdb5
