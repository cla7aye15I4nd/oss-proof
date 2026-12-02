import C99.DSL

set_option maxRecDepth 2000000
set_option maxHeartbeats 0

namespace Krb5.LibKrb5Keytab.KtFile

open C99

c_tu_begin sourceTU "src/lib/krb5/keytab/kt_file.c"


c_typedef unsigned short __u_short;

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

c_typedef __u_short u_short;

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

c_pp "extern int fclose(FILE *) __attribute__((nonnull(1)));"
c_proto extern int fclose(FILE * __stream);

c_proto extern int fflush(FILE * __stream);

c_pp "extern FILE * fopen(const char *restrict, const char *restrict) __attribute__((malloc));"
c_proto extern FILE * fopen(const char * __filename, const char * __modes);

c_pp "extern void setbuf(FILE *restrict, char *restrict) __attribute__((nothrow, nonnull(1)));"
c_proto extern void setbuf(FILE * __stream, char * __buf);

c_pp "extern int fprintf(FILE *restrict, const char *restrict, ...) __attribute__((nonnull(1)));"
c_proto extern int fprintf(FILE * __stream, const char * __format, ...);

c_pp "extern int snprintf(char *restrict, size_t, const char *restrict, ...) __attribute__((nothrow));"
c_proto extern int snprintf(char * __s, size_t __maxlen, const char * __format, ...);

c_pp "extern unsigned long fread(void *restrict, size_t, size_t, FILE *restrict) __attribute__((nonnull(4)));"
c_proto extern unsigned long fread(void * __ptr, size_t __size, size_t __n, FILE * __stream);

c_pp "extern unsigned long fwrite(const void *restrict, size_t, size_t, FILE *restrict) __attribute__((nonnull(4)));"
c_proto extern unsigned long fwrite(const void * __ptr, size_t __size, size_t __n, FILE * __s);

c_pp "extern int fseek(FILE *, long, int) __attribute__((nonnull(1)));"
c_proto extern int fseek(FILE * __stream, long __off, int __whence);

c_pp "extern long ftell(FILE *) __attribute__((nonnull(1)));"
c_proto extern long ftell(FILE * __stream);

c_pp "extern int feof(FILE *) __attribute__((nothrow, nonnull(1)));"
c_proto extern int feof(FILE * __stream);

c_pp "extern int fileno(FILE *) __attribute__((nothrow, nonnull(1)));"
c_proto extern int fileno(FILE * __stream);

c_struct iovec {
  void * iov_base;
  size_t iov_len;
};

c_proto extern int fcntl(int __fd, int __cmd, ...);

c_pp "extern int * __errno_location(void) __attribute__((nothrow, const));"
c_proto extern int * __errno_location(void);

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

c_typedef int16_t krb5_int16;

c_typedef int32_t krb5_int32;

c_typedef unsigned int krb5_boolean;

c_typedef unsigned int krb5_kvno;

c_typedef krb5_int32 krb5_enctype;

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

c_fwd struct _krb5_context;

c_typedef struct _krb5_context * krb5_context;

c_struct _krb5_keyblock {
  krb5_magic magic;
  krb5_enctype enctype;
  unsigned int length;
  krb5_octet * contents;
};

c_typedef struct _krb5_keyblock krb5_keyblock;

c_struct _krb5_authdata {
  krb5_magic magic;
  krb5_authdatatype ad_type;
  unsigned int length;
  krb5_octet * contents;
};

c_typedef struct _krb5_authdata krb5_authdata;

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

c_proto krb5_error_code krb5_unparse_name(krb5_context context, krb5_const_principal principal, char * * name);

c_proto krb5_boolean krb5_principal_compare(krb5_context context, krb5_const_principal princ1, krb5_const_principal princ2);

c_proto krb5_error_code krb5_kt_free_entry(krb5_context context, krb5_keytab_entry * entry);

c_proto void krb5_free_principal(krb5_context context, krb5_principal val);

c_proto krb5_error_code krb5_timeofday(krb5_context context, krb5_timestamp * timeret);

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

c_proto krb5_error_code krb5_lock_file(krb5_context arg0, int arg1, int arg2);

c_proto krb5_error_code krb5_unlock_file(krb5_context arg0, int arg1);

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

c_typedef struct _krb5_kt_ops krb5_kt_ops;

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

c_fn static inline void free_canonprinc(struct canonprinc * iter) {
  free(iter->canonhost);
  free(iter->realm);
}

c_proto krb5_error_code k5_create_secure_file(krb5_context arg0, const char * pathname);

c_proto krb5_error_code k5_sync_disk_file(krb5_context arg0, FILE * fp);

c_struct _krb5_ktfile_data {
  char * name;
  FILE * openf;
  char iobuf[8192];
  int version;
  unsigned int iter_count;
  long start_offset;
  k5_mutex_t lock;
};

c_typedef struct _krb5_ktfile_data krb5_ktfile_data;

c_global extern const struct _krb5_kt_ops krb5_ktf_ops;

c_global extern const struct _krb5_kt_ops krb5_ktf_writable_ops;

c_proto static krb5_error_code krb5_ktfile_resolve(krb5_context arg0, const char * arg1, krb5_keytab * arg2);

c_proto static krb5_error_code krb5_ktfile_get_name(krb5_context arg0, krb5_keytab arg1, char * arg2, unsigned int arg3);

c_proto static krb5_error_code krb5_ktfile_close(krb5_context arg0, krb5_keytab arg1);

c_proto static krb5_error_code krb5_ktfile_get_entry(krb5_context arg0, krb5_keytab arg1, krb5_const_principal arg2, krb5_kvno arg3, krb5_enctype arg4, krb5_keytab_entry * arg5);

c_proto static krb5_error_code krb5_ktfile_start_seq_get(krb5_context arg0, krb5_keytab arg1, krb5_kt_cursor * arg2);

c_proto static krb5_error_code krb5_ktfile_get_next(krb5_context arg0, krb5_keytab arg1, krb5_keytab_entry * arg2, krb5_kt_cursor * arg3);

c_proto static krb5_error_code krb5_ktfile_end_get(krb5_context arg0, krb5_keytab arg1, krb5_kt_cursor * arg2);

c_proto static krb5_error_code krb5_ktfile_add(krb5_context arg0, krb5_keytab arg1, krb5_keytab_entry * arg2);

c_proto static krb5_error_code krb5_ktfile_remove(krb5_context arg0, krb5_keytab arg1, krb5_keytab_entry * arg2);

c_proto static krb5_error_code krb5_ktfileint_openr(krb5_context arg0, krb5_keytab arg1);

c_proto static krb5_error_code krb5_ktfileint_openw(krb5_context arg0, krb5_keytab arg1);

c_proto static krb5_error_code krb5_ktfileint_close(krb5_context arg0, krb5_keytab arg1);

c_proto static krb5_error_code krb5_ktfileint_read_entry(krb5_context arg0, krb5_keytab arg1, krb5_keytab_entry * arg2);

c_proto static krb5_error_code krb5_ktfileint_write_entry(krb5_context arg0, krb5_keytab arg1, krb5_keytab_entry * arg2);

c_proto static krb5_error_code krb5_ktfileint_delete_entry(krb5_context arg0, krb5_keytab arg1, krb5_int32 arg2);

c_proto static krb5_error_code krb5_ktfileint_internal_read_entry(krb5_context arg0, krb5_keytab arg1, krb5_keytab_entry * arg2, krb5_int32 * arg3);

c_proto static krb5_error_code krb5_ktfileint_size_entry(krb5_context arg0, krb5_keytab_entry * arg1, krb5_int32 * arg2);

c_proto static krb5_error_code krb5_ktfileint_find_slot(krb5_context arg0, krb5_keytab arg1, krb5_int32 * arg2, krb5_int32 * arg3);

c_fn static krb5_error_code krb5_ktfile_resolve(krb5_context context, const char * name, krb5_keytab * id_out) {
  krb5_ktfile_data * data = ((void *)0);
  krb5_error_code err = 12;
  krb5_keytab id;
  *id_out = ((void *)0);
  id = calloc(1, (sizeof((*id))));
  if (id == ((void *)0))
    return 12;
  id->ops = &krb5_ktf_ops;
  data = calloc(1, (sizeof(krb5_ktfile_data)));
  if (data == ((void *)0))
    goto cleanup;
  data->name = strdup(name);
  if (data->name == ((void *)0))
    goto cleanup;
  err = k5_mutex_init(&data->lock);
  if (err)
    goto cleanup;
  data->openf = 0;
  data->version = 0;
  data->iter_count = 0;
  id->data = (krb5_pointer)data;
  id->magic = (-1760647382L);
  *id_out = id;
  return 0;
  cleanup:
  if (data)
    free(data->name);
  free(data);
  free(id);
  return err;
}

c_fn static krb5_error_code krb5_ktfile_close(krb5_context context, krb5_keytab id) {
  free((((krb5_ktfile_data *)(id)->data)->name));
  explicit_bzero((((krb5_ktfile_data *)(id)->data)->iobuf), 8192);
  (k5_os_mutex_destroy(&((krb5_ktfile_data *)id->data)->lock));
  free(id->data);
  id->ops = 0;
  free(id);
  return (0);
}

c_fn static krb5_boolean more_recent(const krb5_keytab_entry * k1, const krb5_keytab_entry * k2) {
  if (!ts_after(k2->timestamp, k1->timestamp) && k1->vno < 128 && k2->vno > 240)
    return 1;
  if (!ts_after(k1->timestamp, k2->timestamp) && k1->vno > 240 && k2->vno < 128)
    return 0;
  return k1->vno > k2->vno;
}

c_fn static krb5_error_code krb5_ktfile_get_entry(krb5_context context, krb5_keytab id, krb5_const_principal principal, krb5_kvno kvno, krb5_enctype enctype, krb5_keytab_entry * entry) {
  krb5_keytab_entry cur_entry;
  krb5_keytab_entry new_entry;
  krb5_error_code kerror = 0;
  int found_wrong_kvno = 0;
  int was_open;
  char * princname;
  k5_mutex_lock(&((krb5_ktfile_data *)(id)->data)->lock);
  if ((((krb5_ktfile_data *)(id)->data)->openf) != ((void *)0)) {
    was_open = 1;
    if (fseek((((krb5_ktfile_data *)(id)->data)->openf), (((krb5_ktfile_data *)(id)->data)->start_offset), 0) == -1) {
      k5_mutex_unlock(&((krb5_ktfile_data *)(id)->data)->lock);
      return (*__errno_location());
    }
  } else {
    was_open = 0;
    if ((kerror = krb5_ktfileint_openr(context, id))) {
      k5_mutex_unlock(&((krb5_ktfile_data *)(id)->data)->lock);
      return (kerror);
    }
  }
  cur_entry.principal = 0;
  cur_entry.vno = 0;
  cur_entry.key.contents = 0;
  while (1) {
    if ((kerror = krb5_ktfileint_read_entry(context, id, &new_entry)))
      break;
    if (!krb5_principal_compare(context, principal, new_entry.principal)) {
      krb5_kt_free_entry(context, &new_entry);
      continue;
    }
    if (enctype != 0 && enctype != new_entry.key.enctype) {
      krb5_kt_free_entry(context, &new_entry);
      continue;
    }
    if (kvno == 0 || new_entry.vno == 0) {
      if (cur_entry.principal == ((void *)0) || more_recent(&new_entry, &cur_entry)) {
        krb5_kt_free_entry(context, &cur_entry);
        cur_entry = new_entry;
      } else {
        krb5_kt_free_entry(context, &new_entry);
      }
    } else {
      if (new_entry.vno == kvno) {
        krb5_kt_free_entry(context, &cur_entry);
        cur_entry = new_entry;
        if (new_entry.vno == kvno)
          break;
      } else
        if (new_entry.vno == (kvno & 255) && cur_entry.principal == ((void *)0)) {
          cur_entry = new_entry;
        } else {
          found_wrong_kvno++;
          krb5_kt_free_entry(context, &new_entry);
        }
    }
  }
  if (kerror == (-1765328202L)) {
    if (cur_entry.principal)
      kerror = 0;
    else
      if (found_wrong_kvno)
        kerror = (-1765328154L);
      else {
        kerror = (-1765328203L);
        if (krb5_unparse_name(context, principal, &princname) == 0) {
          krb5_set_error_message(context, kerror, dcgettext("mit-krb5", "No key table entry found for %s", 5), princname);
          free(princname);
        }
      }
  }
  if (kerror) {
    if (was_open == 0)
      (void)krb5_ktfileint_close(context, id);
    k5_mutex_unlock(&((krb5_ktfile_data *)(id)->data)->lock);
    krb5_kt_free_entry(context, &cur_entry);
    return kerror;
  }
  if (was_open == 0 && (kerror = krb5_ktfileint_close(context, id)) != 0) {
    k5_mutex_unlock(&((krb5_ktfile_data *)(id)->data)->lock);
    krb5_kt_free_entry(context, &cur_entry);
    return kerror;
  }
  k5_mutex_unlock(&((krb5_ktfile_data *)(id)->data)->lock);
  *entry = cur_entry;
  return 0;
}

c_fn static krb5_error_code krb5_ktfile_get_name(krb5_context context, krb5_keytab id, char * name, unsigned int len) {
  int result;
  memset(name, 0, len);
  result = snprintf(name, len, "%s:%s", id->ops->prefix, (((krb5_ktfile_data *)(id)->data)->name));
  if (((unsigned int)(result) >= (size_t)(len)))
    return ((-1765328155L));
  return (0);
}

c_fn static krb5_error_code krb5_ktfile_start_seq_get(krb5_context context, krb5_keytab id, krb5_kt_cursor * cursorp) {
  krb5_error_code retval;
  long * fileoff;
  k5_mutex_lock(&((krb5_ktfile_data *)(id)->data)->lock);
  if ((((krb5_ktfile_data *)(id)->data)->iter_count) == 0) {
    if ((retval = krb5_ktfileint_openr(context, id))) {
      k5_mutex_unlock(&((krb5_ktfile_data *)(id)->data)->lock);
      return retval;
    }
  }
  if (!(fileoff = (long *)malloc((sizeof((*fileoff)))))) {
    if ((((krb5_ktfile_data *)(id)->data)->iter_count) == 0)
      krb5_ktfileint_close(context, id);
    k5_mutex_unlock(&((krb5_ktfile_data *)(id)->data)->lock);
    return 12;
  }
  *fileoff = (((krb5_ktfile_data *)(id)->data)->start_offset);
  (((krb5_ktfile_data *)(id)->data)->iter_count)++;
  if ((((krb5_ktfile_data *)(id)->data)->iter_count) == 0) {
    (((krb5_ktfile_data *)(id)->data)->iter_count).-;
    k5_mutex_unlock(&((krb5_ktfile_data *)(id)->data)->lock);
    free(fileoff);
    krb5_set_error_message(context, (-1765328200L), "Too many keytab iterators active");
    return (-1765328200L);
  }
  *cursorp = (krb5_kt_cursor)fileoff;
  k5_mutex_unlock(&((krb5_ktfile_data *)(id)->data)->lock);
  return 0;
}

c_fn static krb5_error_code krb5_ktfile_get_next(krb5_context context, krb5_keytab id, krb5_keytab_entry * entry, krb5_kt_cursor * cursor) {
  long * fileoff = (long *)*cursor;
  krb5_keytab_entry cur_entry;
  krb5_error_code kerror;
  k5_mutex_lock(&((krb5_ktfile_data *)(id)->data)->lock);
  if ((((krb5_ktfile_data *)(id)->data)->openf) == ((void *)0)) {
    k5_mutex_unlock(&((krb5_ktfile_data *)(id)->data)->lock);
    return (-1765328200L);
  }
  if (fseek((((krb5_ktfile_data *)(id)->data)->openf), *fileoff, 0) == -1) {
    k5_mutex_unlock(&((krb5_ktfile_data *)(id)->data)->lock);
    return (-1765328202L);
  }
  if ((kerror = krb5_ktfileint_read_entry(context, id, &cur_entry))) {
    k5_mutex_unlock(&((krb5_ktfile_data *)(id)->data)->lock);
    return kerror;
  }
  *fileoff = ftell((((krb5_ktfile_data *)(id)->data)->openf));
  *entry = cur_entry;
  k5_mutex_unlock(&((krb5_ktfile_data *)(id)->data)->lock);
  return 0;
}

c_fn static krb5_error_code krb5_ktfile_end_get(krb5_context context, krb5_keytab id, krb5_kt_cursor * cursor) {
  krb5_error_code kerror;
  free(*cursor);
  k5_mutex_lock(&((krb5_ktfile_data *)(id)->data)->lock);
  (((krb5_ktfile_data *)(id)->data)->iter_count).-;
  if ((((krb5_ktfile_data *)(id)->data)->openf) != ((void *)0) && (((krb5_ktfile_data *)(id)->data)->iter_count) == 0)
    kerror = krb5_ktfileint_close(context, id);
  else
    kerror = 0;
  k5_mutex_unlock(&((krb5_ktfile_data *)(id)->data)->lock);
  return kerror;
}

c_fn static krb5_error_code krb5_ktfile_add(krb5_context context, krb5_keytab id, krb5_keytab_entry * entry) {
  krb5_error_code retval;
  k5_mutex_lock(&((krb5_ktfile_data *)(id)->data)->lock);
  if ((((krb5_ktfile_data *)(id)->data)->openf)) {
    k5_mutex_unlock(&((krb5_ktfile_data *)(id)->data)->lock);
    krb5_set_error_message(context, (-1765328200L), dcgettext("mit-krb5", "Cannot change keytab with keytab iterators active", 5));
    return (-1765328200L);
  }
  if ((retval = krb5_ktfileint_openw(context, id))) {
    k5_mutex_unlock(&((krb5_ktfile_data *)(id)->data)->lock);
    return retval;
  }
  if (fseek((((krb5_ktfile_data *)(id)->data)->openf), 0, 2) == -1) {
    k5_mutex_unlock(&((krb5_ktfile_data *)(id)->data)->lock);
    return (-1765328202L);
  }
  retval = krb5_ktfileint_write_entry(context, id, entry);
  krb5_ktfileint_close(context, id);
  k5_mutex_unlock(&((krb5_ktfile_data *)(id)->data)->lock);
  return retval;
}

c_fn static krb5_error_code krb5_ktfile_remove(krb5_context context, krb5_keytab id, krb5_keytab_entry * entry) {
  krb5_keytab_entry cur_entry;
  krb5_error_code kerror;
  krb5_int32 delete_point;
  k5_mutex_lock(&((krb5_ktfile_data *)(id)->data)->lock);
  if ((((krb5_ktfile_data *)(id)->data)->openf)) {
    k5_mutex_unlock(&((krb5_ktfile_data *)(id)->data)->lock);
    krb5_set_error_message(context, (-1765328200L), dcgettext("mit-krb5", "Cannot change keytab with keytab iterators active", 5));
    return (-1765328200L);
  }
  if ((kerror = krb5_ktfileint_openw(context, id))) {
    k5_mutex_unlock(&((krb5_ktfile_data *)(id)->data)->lock);
    return kerror;
  }
  while (1) {
    if ((kerror = krb5_ktfileint_internal_read_entry(context, id, &cur_entry, &delete_point)))
      break;
    if ((entry->vno == cur_entry.vno) && (entry->key.enctype == cur_entry.key.enctype) && krb5_principal_compare(context, entry->principal, cur_entry.principal)) {
      krb5_kt_free_entry(context, &cur_entry);
      break;
    }
    krb5_kt_free_entry(context, &cur_entry);
  }
  if (kerror == (-1765328202L))
    kerror = (-1765328203L);
  if (kerror) {
    (void)krb5_ktfileint_close(context, id);
    k5_mutex_unlock(&((krb5_ktfile_data *)(id)->data)->lock);
    return kerror;
  }
  kerror = krb5_ktfileint_delete_entry(context, id, delete_point);
  if (kerror) {
    (void)krb5_ktfileint_close(context, id);
  } else {
    kerror = krb5_ktfileint_close(context, id);
  }
  k5_mutex_unlock(&((krb5_ktfile_data *)(id)->data)->lock);
  return kerror;
}

c_global const struct _krb5_kt_ops krb5_ktf_ops = {
  0, "FILE", krb5_ktfile_resolve, krb5_ktfile_get_name, krb5_ktfile_close, krb5_ktfile_get_entry, krb5_ktfile_start_seq_get, krb5_ktfile_get_next,
  krb5_ktfile_end_get, krb5_ktfile_add, krb5_ktfile_remove
};

c_global const struct _krb5_kt_ops krb5_ktf_writable_ops = {
  0, "WRFILE", krb5_ktfile_resolve, krb5_ktfile_get_name, krb5_ktfile_close, krb5_ktfile_get_entry, krb5_ktfile_start_seq_get, krb5_ktfile_get_next,
  krb5_ktfile_end_get, krb5_ktfile_add, krb5_ktfile_remove
};

c_global const krb5_kt_ops krb5_kt_dfl_ops = {
  0, "FILE", krb5_ktfile_resolve, krb5_ktfile_get_name, krb5_ktfile_close, krb5_ktfile_get_entry, krb5_ktfile_start_seq_get, krb5_ktfile_get_next,
  krb5_ktfile_end_get, 0, 0
};

c_typedef krb5_int16 krb5_kt_vno;

c_fn static krb5_error_code krb5_ktfileint_open(krb5_context context, krb5_keytab id, int mode) {
  krb5_error_code kerror;
  krb5_kt_vno kt_vno;
  int writevno = 0;
  ((void)(&((krb5_ktfile_data *)(id)->data)->lock));
  (*__errno_location()) = 0;
  (((krb5_ktfile_data *)(id)->data)->openf) = fopen((((krb5_ktfile_data *)(id)->data)->name), (mode == 2) ? "rb+" : "rb");
  if (!(((krb5_ktfile_data *)(id)->data)->openf)) {
    if ((mode == 2) && ((*__errno_location()) == 2)) {
      k5_create_secure_file(context, (((krb5_ktfile_data *)(id)->data)->name));
      (*__errno_location()) = 0;
      (((krb5_ktfile_data *)(id)->data)->openf) = fopen((((krb5_ktfile_data *)(id)->data)->name), "rb+");
      if (!(((krb5_ktfile_data *)(id)->data)->openf))
        goto report_errno;
      writevno = 1;
    } else {
      report_errno:
      switch ((*__errno_location())) {
      case 0:
        return 24;
      case 2:
        krb5_set_error_message(context, 2, dcgettext("mit-krb5", "Key table file '%s' not found", 5), (((krb5_ktfile_data *)(id)->data)->name));
      return 2;
      default:
        return (*__errno_location());
      }
    }
  }
  ((void)fcntl((fileno((((krb5_ktfile_data *)(id)->data)->openf))), 2, 1));
  if ((kerror = krb5_lock_file(context, fileno((((krb5_ktfile_data *)(id)->data)->openf)), mode))) {
    (void)fclose((((krb5_ktfile_data *)(id)->data)->openf));
    (((krb5_ktfile_data *)(id)->data)->openf) = 0;
    return kerror;
  }
  setbuf((((krb5_ktfile_data *)(id)->data)->openf), (((krb5_ktfile_data *)(id)->data)->iobuf));
  if (writevno) {
    kt_vno = __bswap_16(((krb5_kt_vno)1282));
    (((krb5_ktfile_data *)(id)->data)->version) = ((krb5_kt_vno)1282);
    if (!fwrite(&kt_vno, (sizeof((kt_vno))), 1, (((krb5_ktfile_data *)(id)->data)->openf))) {
      kerror = (*__errno_location());
      (void)krb5_unlock_file(context, fileno((((krb5_ktfile_data *)(id)->data)->openf)));
      (void)fclose((((krb5_ktfile_data *)(id)->data)->openf));
      (((krb5_ktfile_data *)(id)->data)->openf) = 0;
      return kerror;
    }
  } else {
    if (!fread(&kt_vno, (sizeof((kt_vno))), 1, (((krb5_ktfile_data *)(id)->data)->openf))) {
      if (feof((((krb5_ktfile_data *)(id)->data)->openf)))
        kerror = (-1765328171L);
      else
        kerror = (*__errno_location());
      (void)krb5_unlock_file(context, fileno((((krb5_ktfile_data *)(id)->data)->openf)));
      (void)fclose((((krb5_ktfile_data *)(id)->data)->openf));
      (((krb5_ktfile_data *)(id)->data)->openf) = 0;
      return kerror;
    }
    kt_vno = (((krb5_ktfile_data *)(id)->data)->version) = __bswap_16(kt_vno);
    if ((kt_vno != 1282) && (kt_vno != 1281)) {
      (void)krb5_unlock_file(context, fileno((((krb5_ktfile_data *)(id)->data)->openf)));
      (void)fclose((((krb5_ktfile_data *)(id)->data)->openf));
      (((krb5_ktfile_data *)(id)->data)->openf) = 0;
      return (-1765328171L);
    }
  }
  (((krb5_ktfile_data *)(id)->data)->start_offset) = ftell((((krb5_ktfile_data *)(id)->data)->openf));
  return 0;
}

c_fn static krb5_error_code krb5_ktfileint_openr(krb5_context context, krb5_keytab id) {
  return krb5_ktfileint_open(context, id, 1);
}

c_fn static krb5_error_code krb5_ktfileint_openw(krb5_context context, krb5_keytab id) {
  return krb5_ktfileint_open(context, id, 2);
}

c_fn static krb5_error_code krb5_ktfileint_close(krb5_context context, krb5_keytab id) {
  krb5_error_code kerror;
  ((void)(&((krb5_ktfile_data *)(id)->data)->lock));
  if (!(((krb5_ktfile_data *)(id)->data)->openf))
    return 0;
  kerror = krb5_unlock_file(context, fileno((((krb5_ktfile_data *)(id)->data)->openf)));
  (void)fclose((((krb5_ktfile_data *)(id)->data)->openf));
  (((krb5_ktfile_data *)(id)->data)->openf) = 0;
  return kerror;
}

c_fn static krb5_error_code krb5_ktfileint_delete_entry(krb5_context context, krb5_keytab id, krb5_int32 delete_point) {
  krb5_int32 size;
  krb5_int32 len;
  char iobuf[8192];
  ((void)(&((krb5_ktfile_data *)(id)->data)->lock));
  if (fseek((((krb5_ktfile_data *)(id)->data)->openf), delete_point, 0)) {
    return (*__errno_location());
  }
  if (!fread(&size, (sizeof((size))), 1, (((krb5_ktfile_data *)(id)->data)->openf))) {
    return (-1765328202L);
  }
  if ((((krb5_ktfile_data *)(id)->data)->version) != 1281)
    size = __bswap_32(size);
  if (size > 0) {
    krb5_int32 minus_size = -size;
    if ((((krb5_ktfile_data *)(id)->data)->version) != 1281)
      minus_size = __bswap_32(minus_size);
    if (fseek((((krb5_ktfile_data *)(id)->data)->openf), delete_point, 0)) {
      return (*__errno_location());
    }
    if (!fwrite(&minus_size, (sizeof((minus_size))), 1, (((krb5_ktfile_data *)(id)->data)->openf))) {
      return (-1765328200L);
    }
    if (size < 8192) {
      len = size;
    } else {
      len = 8192;
    }
    memset(iobuf, 0, (size_t)len);
    while (size > 0) {
      if (!fwrite(iobuf, 1, (size_t)len, (((krb5_ktfile_data *)(id)->data)->openf))) {
        return (-1765328200L);
      }
      size -= len;
      if (size < len) {
        len = size;
      }
    }
    return k5_sync_disk_file(context, (((krb5_ktfile_data *)(id)->data)->openf));
  }
  return 0;
}

c_fn static krb5_error_code krb5_ktfileint_internal_read_entry(krb5_context context, krb5_keytab id, krb5_keytab_entry * ret_entry, krb5_int32 * delete_point) {
  krb5_octet vno;
  krb5_int16 count;
  unsigned int u_count;
  unsigned int u_princ_size;
  krb5_int16 enctype;
  krb5_int16 princ_size;
  int i;
  krb5_int32 size;
  krb5_int32 start_pos;
  krb5_int32 pos;
  krb5_error_code error;
  char * tmpdata;
  krb5_data * princ;
  uint32_t vno32;
  ((void)(&((krb5_ktfile_data *)(id)->data)->lock));
  memset(ret_entry, 0, (sizeof(krb5_keytab_entry)));
  ret_entry->magic = (-1760647389L);
  if (fseek((((krb5_ktfile_data *)(id)->data)->openf), 0L, 1) < 0) {
    return (*__errno_location());
  }
  do {
    *delete_point = ftell((((krb5_ktfile_data *)(id)->data)->openf));
    if (!fread(&size, (sizeof((size))), 1, (((krb5_ktfile_data *)(id)->data)->openf))) {
      return (-1765328202L);
    }
    if ((((krb5_ktfile_data *)(id)->data)->version) != 1281)
      size = __bswap_32(size);
    if (size < 0) {
      if (size == (-2147483647 - 1))
        return (-1765328149L);
      if (fseek((((krb5_ktfile_data *)(id)->data)->openf), -size, 1)) {
        return (*__errno_location());
      }
    }
  } while (size < 0);
  if (size == 0) {
    return (-1765328202L);
  }
  start_pos = ftell((((krb5_ktfile_data *)(id)->data)->openf));
  if (size > (2147483647) - start_pos)
    return (-1765328149L);
  if (!fread(&count, (sizeof((count))), 1, (((krb5_ktfile_data *)(id)->data)->openf)))
    return (-1765328202L);
  if ((((krb5_ktfile_data *)(id)->data)->version) == 1281) {
    count -= 1;
  } else {
    count = __bswap_16(count);
  }
  if (!count || (count < 0))
    return (-1765328202L);
  ret_entry->principal = k5alloc((sizeof((*ret_entry->principal))), &error);
  if (!ret_entry->principal)
    return 12;
  u_count = count;
  ret_entry->principal->magic = (-1760647423L);
  ret_entry->principal->length = u_count;
  ret_entry->principal->data = (krb5_data *)calloc(u_count, (sizeof(krb5_data)));
  if (!ret_entry->principal->data) {
    free(ret_entry->principal);
    ret_entry->principal = 0;
    return 12;
  }
  if (!fread(&princ_size, (sizeof((princ_size))), 1, (((krb5_ktfile_data *)(id)->data)->openf))) {
    error = (-1765328202L);
    goto fail;
  }
  if ((((krb5_ktfile_data *)(id)->data)->version) != 1281)
    princ_size = __bswap_16(princ_size);
  if (!princ_size || (princ_size < 0)) {
    error = (-1765328202L);
    goto fail;
  }
  u_princ_size = princ_size;
  ret_entry->principal->realm.length = u_princ_size;
  tmpdata = malloc(u_princ_size + 1);
  if (!tmpdata) {
    error = 12;
    goto fail;
  }
  if (fread(tmpdata, 1, u_princ_size, (((krb5_ktfile_data *)(id)->data)->openf)) != (size_t)princ_size) {
    free(tmpdata);
    error = (-1765328202L);
    goto fail;
  }
  tmpdata[princ_size] = 0;
  ret_entry->principal->realm.data = tmpdata;
  for (i = 0; i < count; i++) {
    princ = &ret_entry->principal->data[i];
    if (!fread(&princ_size, (sizeof((princ_size))), 1, (((krb5_ktfile_data *)(id)->data)->openf))) {
      error = (-1765328202L);
      goto fail;
    }
    if ((((krb5_ktfile_data *)(id)->data)->version) != 1281)
      princ_size = __bswap_16(princ_size);
    if (!princ_size || (princ_size < 0)) {
      error = (-1765328202L);
      goto fail;
    }
    u_princ_size = princ_size;
    princ->length = u_princ_size;
    princ->data = malloc(u_princ_size + 1);
    if (!princ->data) {
      error = 12;
      goto fail;
    }
    if (!fread(princ->data, (sizeof(char)), u_princ_size, (((krb5_ktfile_data *)(id)->data)->openf))) {
      error = (-1765328202L);
      goto fail;
    }
    princ->data[princ_size] = 0;
  }
  if ((((krb5_ktfile_data *)(id)->data)->version) != 1281) {
    if (!fread(&ret_entry->principal->type, (sizeof((ret_entry->principal->type))), 1, (((krb5_ktfile_data *)(id)->data)->openf))) {
      error = (-1765328202L);
      goto fail;
    }
    ret_entry->principal->type = __bswap_32(ret_entry->principal->type);
  }
  if (!fread(&ret_entry->timestamp, (sizeof((ret_entry->timestamp))), 1, (((krb5_ktfile_data *)(id)->data)->openf))) {
    error = (-1765328202L);
    goto fail;
  }
  if ((((krb5_ktfile_data *)(id)->data)->version) != 1281)
    ret_entry->timestamp = __bswap_32(ret_entry->timestamp);
  if (!fread(&vno, (sizeof((vno))), 1, (((krb5_ktfile_data *)(id)->data)->openf))) {
    error = (-1765328202L);
    goto fail;
  }
  ret_entry->vno = (krb5_kvno)vno;
  if (!fread(&enctype, (sizeof((enctype))), 1, (((krb5_ktfile_data *)(id)->data)->openf))) {
    error = (-1765328202L);
    goto fail;
  }
  if ((((krb5_ktfile_data *)(id)->data)->version) != 1281)
    enctype = __bswap_16(enctype);
  ret_entry->key.enctype = (krb5_enctype)enctype;
  ret_entry->key.magic = (-1760647421L);
  if (!fread(&count, (sizeof((count))), 1, (((krb5_ktfile_data *)(id)->data)->openf))) {
    error = (-1765328202L);
    goto fail;
  }
  if ((((krb5_ktfile_data *)(id)->data)->version) != 1281)
    count = __bswap_16(count);
  if (!count || (count < 0)) {
    error = (-1765328202L);
    goto fail;
  }
  u_count = count;
  ret_entry->key.length = u_count;
  ret_entry->key.contents = (krb5_octet *)malloc(u_count);
  if (!ret_entry->key.contents) {
    error = 12;
    goto fail;
  }
  if (!fread(ret_entry->key.contents, (sizeof(krb5_octet)), count, (((krb5_ktfile_data *)(id)->data)->openf))) {
    error = (-1765328202L);
    goto fail;
  }
  pos = ftell((((krb5_ktfile_data *)(id)->data)->openf));
  if (pos - start_pos + 4 <= size) {
    if (!fread(&vno32, (sizeof((vno32))), 1, (((krb5_ktfile_data *)(id)->data)->openf))) {
      error = (-1765328202L);
      goto fail;
    }
    if ((((krb5_ktfile_data *)(id)->data)->version) != 1281)
      vno32 = __bswap_32(vno32);
    if (vno32)
      ret_entry->vno = vno32;
  }
  if (fseek((((krb5_ktfile_data *)(id)->data)->openf), start_pos + size, 0) == -1) {
    error = (*__errno_location());
    goto fail;
  }
  return 0;
  fail:
  krb5_free_principal(context, ret_entry->principal);
  free(ret_entry->key.contents);
  memset(ret_entry, 0, (sizeof((*ret_entry))));
  return error;
}

c_fn static krb5_error_code krb5_ktfileint_read_entry(krb5_context context, krb5_keytab id, krb5_keytab_entry * entryp) {
  krb5_int32 delete_point;
  return krb5_ktfileint_internal_read_entry(context, id, entryp, &delete_point);
}

c_fn static krb5_error_code krb5_ktfileint_write_entry(krb5_context context, krb5_keytab id, krb5_keytab_entry * entry) {
  krb5_octet vno;
  krb5_data * princ;
  krb5_int16 count;
  krb5_int16 size;
  krb5_int16 enctype;
  krb5_error_code retval = 0;
  krb5_timestamp timestamp;
  krb5_int32 princ_type;
  krb5_int32 size_needed;
  krb5_int32 commit_point = -1;
  uint32_t vno32;
  int i;
  ((void)(&((krb5_ktfile_data *)(id)->data)->lock));
  retval = krb5_ktfileint_size_entry(context, entry, &size_needed);
  if (retval)
    return retval;
  retval = krb5_ktfileint_find_slot(context, id, &size_needed, &commit_point);
  if (retval)
    return retval;
  if (fseek((((krb5_ktfile_data *)(id)->data)->openf), 0L, 1) < 0) {
    return (*__errno_location());
  }
  if ((((krb5_ktfile_data *)(id)->data)->version) == 1281) {
    count = (krb5_int16)entry->principal->length + 1;
  } else {
    count = __bswap_16((u_short)entry->principal->length);
  }
  if (!fwrite(&count, (sizeof((count))), 1, (((krb5_ktfile_data *)(id)->data)->openf))) {
    abend:
    return (-1765328200L);
  }
  size = entry->principal->realm.length;
  if ((((krb5_ktfile_data *)(id)->data)->version) != 1281)
    size = __bswap_16(size);
  if (!fwrite(&size, (sizeof((size))), 1, (((krb5_ktfile_data *)(id)->data)->openf))) {
    goto abend;
  }
  if (!fwrite(entry->principal->realm.data, (sizeof(char)), entry->principal->realm.length, (((krb5_ktfile_data *)(id)->data)->openf))) {
    goto abend;
  }
  count = (krb5_int16)entry->principal->length;
  for (i = 0; i < count; i++) {
    princ = &entry->principal->data[i];
    size = princ->length;
    if ((((krb5_ktfile_data *)(id)->data)->version) != 1281)
      size = __bswap_16(size);
    if (!fwrite(&size, (sizeof((size))), 1, (((krb5_ktfile_data *)(id)->data)->openf))) {
      goto abend;
    }
    if (!fwrite(princ->data, (sizeof(char)), princ->length, (((krb5_ktfile_data *)(id)->data)->openf))) {
      goto abend;
    }
  }
  if ((((krb5_ktfile_data *)(id)->data)->version) != 1281) {
    princ_type = __bswap_32(entry->principal->type);
    if (!fwrite(&princ_type, (sizeof((princ_type))), 1, (((krb5_ktfile_data *)(id)->data)->openf))) {
      goto abend;
    }
  }
  if (krb5_timeofday(context, &entry->timestamp)) {
    entry->timestamp = 0;
  }
  if ((((krb5_ktfile_data *)(id)->data)->version) == 1281)
    timestamp = entry->timestamp;
  else
    timestamp = __bswap_32(entry->timestamp);
  if (!fwrite(&timestamp, (sizeof((timestamp))), 1, (((krb5_ktfile_data *)(id)->data)->openf))) {
    goto abend;
  }
  vno = (krb5_octet)entry->vno;
  if (!fwrite(&vno, (sizeof((vno))), 1, (((krb5_ktfile_data *)(id)->data)->openf))) {
    goto abend;
  }
  if ((((krb5_ktfile_data *)(id)->data)->version) == 1281)
    enctype = entry->key.enctype;
  else
    enctype = __bswap_16(entry->key.enctype);
  if (!fwrite(&enctype, (sizeof((enctype))), 1, (((krb5_ktfile_data *)(id)->data)->openf))) {
    goto abend;
  }
  if ((((krb5_ktfile_data *)(id)->data)->version) == 1281)
    size = entry->key.length;
  else
    size = __bswap_16(entry->key.length);
  if (!fwrite(&size, (sizeof((size))), 1, (((krb5_ktfile_data *)(id)->data)->openf))) {
    goto abend;
  }
  if (!fwrite(entry->key.contents, (sizeof(krb5_octet)), entry->key.length, (((krb5_ktfile_data *)(id)->data)->openf))) {
    goto abend;
  }
  vno32 = entry->vno;
  if ((((krb5_ktfile_data *)(id)->data)->version) != 1281)
    vno32 = __bswap_32(vno32);
  if (!fwrite(&vno32, (sizeof((vno32))), 1, (((krb5_ktfile_data *)(id)->data)->openf)))
    goto abend;
  if (fflush((((krb5_ktfile_data *)(id)->data)->openf)))
    goto abend;
  retval = k5_sync_disk_file(context, (((krb5_ktfile_data *)(id)->data)->openf));
  if (retval) {
    return retval;
  }
  if (fseek((((krb5_ktfile_data *)(id)->data)->openf), commit_point, 0)) {
    return (*__errno_location());
  }
  if ((((krb5_ktfile_data *)(id)->data)->version) != 1281)
    size_needed = __bswap_32(size_needed);
  if (!fwrite(&size_needed, (sizeof((size_needed))), 1, (((krb5_ktfile_data *)(id)->data)->openf))) {
    goto abend;
  }
  if (fflush((((krb5_ktfile_data *)(id)->data)->openf)))
    goto abend;
  retval = k5_sync_disk_file(context, (((krb5_ktfile_data *)(id)->data)->openf));
  return retval;
}

c_fn static krb5_error_code krb5_ktfileint_size_entry(krb5_context context, krb5_keytab_entry * entry, krb5_int32 * size_needed) {
  krb5_int16 count;
  krb5_int32 total_size;
  krb5_int32 i;
  krb5_error_code retval = 0;
  count = (krb5_int16)entry->principal->length;
  total_size = (sizeof((count)));
  total_size += entry->principal->realm.length + (sizeof(krb5_int16));
  for (i = 0; i < count; i++)
    total_size += entry->principal->data[i].length + (sizeof(krb5_int16));
  total_size += (sizeof((entry->principal->type)));
  total_size += (sizeof((entry->timestamp)));
  total_size += (sizeof(krb5_octet));
  total_size += (sizeof(krb5_int16));
  total_size += (sizeof(krb5_int16)) + entry->key.length;
  total_size += (sizeof(uint32_t));
  *size_needed = total_size;
  return retval;
}

c_fn static krb5_error_code krb5_ktfileint_find_slot(krb5_context context, krb5_keytab id, krb5_int32 * size_needed, krb5_int32 * commit_point_ptr) {
  FILE * fp;
  krb5_int32 size;
  krb5_int32 zero_point;
  krb5_int32 commit_point;
  krb5_kt_vno kt_vno;
  ((void)(&((krb5_ktfile_data *)(id)->data)->lock));
  fp = (((krb5_ktfile_data *)(id)->data)->openf);
  if (fseek(fp, 0, 0))
    return (*__errno_location());
  if (!fread(&kt_vno, (sizeof((kt_vno))), 1, fp))
    return (*__errno_location());
  for (; ; ) {
    commit_point = ftell(fp);
    if (commit_point == -1)
      return (*__errno_location());
    if (!fread(&size, (sizeof((size))), 1, fp)) {
      if (fseek(fp, 0, 1))
        return (*__errno_location());
      size = 0;
      if (!fwrite(&size, (sizeof((size))), 1, fp))
        return (*__errno_location());
      break;
    }
    if ((((krb5_ktfile_data *)(id)->data)->version) != 1281)
      size = __bswap_32(size);
    if (size > 0) {
      if (fseek(fp, size, 1))
        return (*__errno_location());
    } else
      if (size < 0) {
        if (size == (-2147483647 - 1))
          return (-1765328149L);
        size = -size;
        if (size >= *size_needed) {
          *size_needed = size;
          break;
        } else {
          if (fseek(fp, size, 1))
            return (*__errno_location());
        }
      } else {
        zero_point = ftell(fp);
        if (zero_point == -1)
          return (*__errno_location());
        if (fseek(fp, *size_needed, 1))
          return (*__errno_location());
        if (!fwrite(&size, (sizeof((size))), 1, fp))
          return (*__errno_location());
        if (fseek(fp, zero_point, 0))
          return (*__errno_location());
        break;
      }
  }
  *commit_point_ptr = commit_point;
  return 0;
}

c_tu_end sourceTU

end Krb5.LibKrb5Keytab.KtFile
