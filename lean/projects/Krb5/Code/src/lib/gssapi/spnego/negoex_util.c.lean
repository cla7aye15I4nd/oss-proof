import C99.DSL

set_option maxRecDepth 2000000
set_option maxHeartbeats 0

namespace Krb5.LibGssapiSpnego.NegoexUtil

open C99

c_tu_begin sourceTU "src/lib/gssapi/spnego/negoex_util.c"


c_fwd struct spnego_ctx_st;

c_typedef struct spnego_ctx_st * spnego_gss_ctx_id_t;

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

c_typedef __int32_t int32_t;

c_typedef __uint8_t uint8_t;

c_typedef __uint16_t uint16_t;

c_typedef __uint32_t uint32_t;

c_typedef __uint64_t uint64_t;

c_typedef unsigned long size_t;

c_typedef __ssize_t ssize_t;

c_typedef __time_t time_t;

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

c_fwd struct gss_name_struct;

c_typedef struct gss_name_struct * gss_name_t;

c_fwd struct gss_cred_id_struct;

c_typedef struct gss_cred_id_struct * gss_cred_id_t;

c_fwd struct gss_ctx_id_struct;

c_typedef struct gss_ctx_id_struct * gss_ctx_id_t;

c_typedef uint32_t gss_uint32;

c_typedef gss_uint32 OM_uint32;

c_struct gss_OID_desc_struct {
  OM_uint32 length;
  void * elements;
};

c_typedef struct gss_OID_desc_struct gss_OID_desc;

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

c_proto OM_uint32 gss_delete_sec_context(OM_uint32 * arg0, gss_ctx_id_t * arg1, gss_buffer_t arg2);

c_proto OM_uint32 gss_release_buffer(OM_uint32 * arg0, gss_buffer_t arg1);

c_typedef const gss_buffer_desc * gss_const_buffer_t;

c_typedef const gss_OID_desc * gss_const_OID;

c_pp "extern void __assert_fail(const char *, const char *, unsigned int, const char *) __attribute__((nothrow, cold, noreturn));"
c_proto extern void __assert_fail(const char * __assertion, const char * __file, unsigned int __line, const char * __function);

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
  ((void)(sizeof(((r == 0) ? 1 : 0))), __c_stmt_expr({ if (r == 0) { } else __assert_fail("r == 0", "../../../include/k5-thread.h", 376, __PRETTY_FUNCTION__); }));
}

c_fn static inline void k5_mutex_unlock(k5_mutex_t * m) {
  int r = k5_os_mutex_unlock(m);
  if (r != 0) {
    fprintf(stderr, "k5_mutex_unlock: Received error %d (%s)\x0a", r, strerror(r));
  }
  ((void)(sizeof(((r == 0) ? 1 : 0))), __c_stmt_expr({ if (r == 0) { } else __assert_fail("r == 0", "../../../include/k5-thread.h", 388, __PRETTY_FUNCTION__); }));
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

c_typedef unsigned int krb5_boolean;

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

c_fwd struct _krb5_context;

c_typedef struct _krb5_context * krb5_context;

c_struct _krb5_keyblock {
  krb5_magic magic;
  krb5_enctype enctype;
  unsigned int length;
  krb5_octet * contents;
};

c_typedef struct _krb5_keyblock krb5_keyblock;

c_proto krb5_error_code krb5_c_random_make_octets(krb5_context context, krb5_data * data);

c_struct _krb5_authdata {
  krb5_magic magic;
  krb5_authdatatype ad_type;
  unsigned int length;
  krb5_octet * contents;
};

c_typedef struct _krb5_authdata krb5_authdata;

c_proto krb5_error_code krb5_init_context(krb5_context * context);

c_proto void krb5_free_context(krb5_context context);

c_proto void krb5_free_keyblock_contents(krb5_context context, krb5_keyblock * key);

c_typedef krb5_int32 krb5_prompt_type;

c_struct _krb5_trace_info {
  const char * message;
};

c_typedef struct _krb5_trace_info krb5_trace_info;

c_typedef void (*krb5_trace_callback)(krb5_context, const krb5_trace_info *, void *);

c_typedef krb5_error_code (*krb5_pre_send_fn)(krb5_context, void *, const krb5_data *, const krb5_data *, krb5_data * *, krb5_data * *);

c_typedef krb5_error_code (*krb5_post_recv_fn)(krb5_context, void *, krb5_error_code, const krb5_data *, const krb5_data *, const krb5_data *, krb5_data * *);

c_typedef struct _profile_t * profile_t;

c_struct iovec {
  void * iov_base;
  size_t iov_len;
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

c_proto extern int connect(int __fd, const struct sockaddr * __addr, socklen_t __len);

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
  st = connect(fd, addr, addrlen);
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

c_proto void k5_buf_add(struct k5buf * buf, const char * data);

c_proto void k5_buf_add_len(struct k5buf * buf, const void * data, size_t len);

c_proto void k5_buf_add_fmt(struct k5buf * buf, const char * fmt, ...);

c_proto char * k5_buf_cstring(struct k5buf * buf);

c_proto void * k5_buf_get_space(struct k5buf * buf, size_t len);

c_proto void k5_buf_truncate(struct k5buf * buf, size_t len);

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

c_typedef uint8_t auth_scheme[16];

c_typedef uint8_t conversation_id[16];

c_enum message_type {
  INITIATOR_NEGO = 0,
  ACCEPTOR_NEGO,
  INITIATOR_META_DATA,
  ACCEPTOR_META_DATA,
  CHALLENGE,
  AP_REQUEST,
  VERIFY,
  ALERT
};

c_struct nego_message {
  uint8_t random[32];
  const uint8_t * schemes;
  uint16_t nschemes;
};

c_struct exchange_message {
  auth_scheme scheme;
  gss_buffer_desc token;
};

c_struct verify_message {
  auth_scheme scheme;
  uint32_t cksum_type;
  const uint8_t * cksum;
  size_t cksum_len;
  size_t offset_in_token;
};

c_struct alert_message {
  auth_scheme scheme;
  int verify_no_key;
};

c_struct negoex_message {
  uint32_t type;
  union {
    struct nego_message n;
    struct exchange_message e;
    struct verify_message v;
    struct alert_message a;
  } u;
};

c_struct negoex_auth_mech {
  struct {
    struct negoex_auth_mech * tqe_next;
    struct negoex_auth_mech * * tqe_prev;
  } links;
  gss_OID oid;
  auth_scheme scheme;
  gss_ctx_id_t mech_context;
  gss_buffer_desc metadata;
  krb5_keyblock key;
  krb5_keyblock verify_key;
  int complete;
  int sent_checksum;
  int verified_checksum;
};

c_proto OM_uint32 negoex_parse_token(OM_uint32 * minor, spnego_gss_ctx_id_t ctx, gss_const_buffer_t token, struct negoex_message * * messages_out, size_t * count_out);

c_proto struct nego_message * negoex_locate_nego_message(struct negoex_message * messages, size_t nmessages, enum message_type type);

c_proto struct exchange_message * negoex_locate_exchange_message(struct negoex_message * messages, size_t nmessages, enum message_type type);

c_proto struct verify_message * negoex_locate_verify_message(struct negoex_message * messages, size_t nmessages);

c_proto struct alert_message * negoex_locate_alert_message(struct negoex_message * messages, size_t nmessages);

c_proto void negoex_add_nego_message(spnego_gss_ctx_id_t ctx, enum message_type type, uint8_t * random);

c_proto void negoex_add_exchange_message(spnego_gss_ctx_id_t ctx, enum message_type type, const uint8_t * scheme, gss_buffer_t token);

c_proto void negoex_add_verify_message(spnego_gss_ctx_id_t ctx, const uint8_t * scheme, uint32_t cksum_type, const uint8_t * cksum, uint32_t cksum_len);

c_proto void negoex_add_verify_no_key_alert(spnego_gss_ctx_id_t ctx, const uint8_t * scheme);

c_proto OM_uint32 negoex_random(OM_uint32 * minor, spnego_gss_ctx_id_t ctx, unsigned char * data, size_t length);

c_proto void negoex_prep_context_for_spnego(spnego_gss_ctx_id_t ctx);

c_proto OM_uint32 negoex_prep_context_for_negoex(OM_uint32 * minor, spnego_gss_ctx_id_t ctx);

c_proto void negoex_release_context(spnego_gss_ctx_id_t ctx);

c_proto OM_uint32 negoex_add_auth_mech(OM_uint32 * minor, spnego_gss_ctx_id_t ctx, gss_const_OID oid, uint8_t * scheme);

c_proto void negoex_delete_auth_mech(spnego_gss_ctx_id_t ctx, struct negoex_auth_mech * mech);

c_proto void negoex_select_auth_mech(spnego_gss_ctx_id_t ctx, struct negoex_auth_mech * mech);

c_proto struct negoex_auth_mech * negoex_locate_auth_scheme(spnego_gss_ctx_id_t ctx, const uint8_t * scheme);

c_proto void negoex_common_auth_schemes(spnego_gss_ctx_id_t ctx, const uint8_t * schemes, uint16_t nschemes);

c_proto void negoex_restrict_auth_schemes(spnego_gss_ctx_id_t ctx, const uint8_t * schemes, uint16_t nschemes);

c_fwd struct negoex_mech_list;

c_struct negoex_mech_list {
  struct negoex_auth_mech * tqh_first;
  struct negoex_auth_mech * * tqh_last;
};

c_struct spnego_ctx_st {
  OM_uint32 magic_num;
  gss_buffer_desc DER_mechTypes;
  gss_OID_set mech_set;
  gss_OID internal_mech;
  gss_ctx_id_t ctx_handle;
  int mic_reqd;
  int mic_sent;
  int mic_rcvd;
  int firstpass;
  int mech_complete;
  int nego_done;
  int initiate;
  int opened;
  OM_uint32 ctx_flags;
  gss_name_t internal_name;
  gss_OID actual_mech;
  gss_cred_id_t deleg_cred;
  int negoex_step;
  struct k5buf negoex_transcript;
  uint32_t negoex_seqnum;
  conversation_id negoex_conv_id;
  struct negoex_mech_list negoex_mechs;
  krb5_context kctx;
};

c_fn static inline void gssalloc_free(void * value) {
  free(value);
}

c_fn static inline void * gssalloc_malloc(size_t size) {
  return malloc(size);
}

c_fn static inline void * gssalloc_calloc(size_t count, size_t size) {
  return calloc(count, size);
}

c_fn static inline void * gssalloc_realloc(void * value, size_t size) {
  return realloc(value, size);
}

c_fn static inline char * gssalloc_strdup(const char * str) {
  size_t size = strlen(str) + 1;
  char * copy = gssalloc_malloc(size);
  if (copy) {
    memcpy(copy, str, size);
    copy[size - 1] = '\x00';
  }
  return copy;
}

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

c_proto OM_uint32 generic_gss_release_oid(OM_uint32 * arg0, gss_OID * arg1);

c_proto OM_uint32 generic_gss_copy_oid(OM_uint32 * arg0, const gss_OID_desc *const arg1, gss_OID * arg2);

c_fn static inline OM_uint32 k5buf_to_gss(OM_uint32 * minor, struct k5buf * input_k5buf, gss_buffer_t output_buffer) {
  OM_uint32 status = 0;
  if (k5_buf_status(input_k5buf) != 0) {
    *minor = 12;
    return (((OM_uint32)13UL) << 16);
  }
  output_buffer->length = input_k5buf->len;
  output_buffer->value = input_k5buf->data;
  memset(input_k5buf, 0, (sizeof((*input_k5buf))));
  return status;
}

c_proto static void release_auth_mech(struct negoex_auth_mech * mech);

c_fn OM_uint32 negoex_random(OM_uint32 * minor, spnego_gss_ctx_id_t ctx, uint8_t * data, size_t length) {
  krb5_data d = make_data(data, length);
  *minor = krb5_c_random_make_octets(ctx->kctx, &d);
  return *minor ? (((OM_uint32)13UL) << 16) : 0;
}

c_fn void negoex_prep_context_for_spnego(spnego_gss_ctx_id_t ctx) {
  struct negoex_auth_mech * mech;
  mech = ((&ctx->negoex_mechs)->tqh_first);
  if (mech == ((void *)0) || mech->mech_context == ((gss_ctx_id_t)0))
    return;
  ((void)(sizeof(((ctx->ctx_handle == ((gss_ctx_id_t)0)) ? 1 : 0))), __c_stmt_expr({ if (ctx->ctx_handle == ((gss_ctx_id_t)0)) { } else __assert_fail("ctx->ctx_handle == GSS_C_NO_CONTEXT", "negoex_util.c", 64, __PRETTY_FUNCTION__); }));
  ctx->ctx_handle = mech->mech_context;
  mech->mech_context = ((gss_ctx_id_t)0);
}

c_fn OM_uint32 negoex_prep_context_for_negoex(OM_uint32 * minor, spnego_gss_ctx_id_t ctx) {
  krb5_error_code ret;
  struct negoex_auth_mech * mech;
  if (ctx->kctx != ((void *)0)) {
    if (ctx->ctx_handle != ((gss_ctx_id_t)0)) {
      mech = ((&ctx->negoex_mechs)->tqh_first);
      ((void)(sizeof(((mech != ((void *)0) && mech->mech_context == ((gss_ctx_id_t)0)) ? 1 : 0))), __c_stmt_expr({ if (mech != ((void *)0) && mech->mech_context == ((gss_ctx_id_t)0)) { } else __assert_fail("mech != NULL && mech->mech_context == GSS_C_NO_CONTEXT", "negoex_util.c", 80, __PRETTY_FUNCTION__); }));
      mech->mech_context = ctx->ctx_handle;
      ctx->ctx_handle = ((gss_ctx_id_t)0);
    }
    return 0;
  }
  ret = krb5_init_context(&ctx->kctx);
  if (ret) {
    *minor = ret;
    return (((OM_uint32)13UL) << 16);
  }
  k5_buf_init_dynamic(&ctx->negoex_transcript);
  return 0;
}

c_fn static void release_all_mechs(spnego_gss_ctx_id_t ctx) {
  struct negoex_auth_mech * mech;
  struct negoex_auth_mech * next;
  for ((mech) = ((&ctx->negoex_mechs)->tqh_first); (mech) != ((void *)0) && ((next) = ((mech)->links.tqe_next), 1); (mech) = (next))
    release_auth_mech(mech);
  do {
    (&ctx->negoex_mechs)->tqh_first = ((void *)0);
    (&ctx->negoex_mechs)->tqh_last = &(&ctx->negoex_mechs)->tqh_first;
  } while (0);
}

c_fn void negoex_release_context(spnego_gss_ctx_id_t ctx) {
  k5_buf_free(&ctx->negoex_transcript);
  release_all_mechs(ctx);
  krb5_free_context(ctx->kctx);
  ctx->kctx = ((void *)0);
}

c_fn static const char * typestr(enum message_type type) {
  if (type == INITIATOR_NEGO)
    return "INITIATOR_NEGO";
  else
    if (type == ACCEPTOR_NEGO)
      return "ACCEPTOR_NEGO";
    else
      if (type == INITIATOR_META_DATA)
        return "INITIATOR_META_DATA";
      else
        if (type == ACCEPTOR_META_DATA)
          return "ACCEPTOR_META_DATA";
        else
          if (type == CHALLENGE)
            return "CHALLENGE";
          else
            if (type == AP_REQUEST)
              return "AP_REQUEST";
            else
              if (type == VERIFY)
                return "VERIFY";
              else
                if (type == ALERT)
                  return "ALERT";
                else
                  return "UNKNOWN";
}

c_fn static void add_guid(struct k5buf * buf, const uint8_t * guid) {
  uint32_t data1 = load_32_le(guid);
  uint16_t data2 = load_16_le(guid + 4);
  uint16_t data3 = load_16_le(guid + 6);
  k5_buf_add_fmt(buf, "%08x-%04x-%04x-%02x%02x-%02x%02x%02x%02x%02x%02x", data1, data2, data3, guid[8], guid[9], guid[10], guid[11], guid[12], guid[13], guid[14], guid[15]);
}

c_fn static char * guid_to_string(const uint8_t * guid) {
  struct k5buf buf;
  k5_buf_init_dynamic(&buf);
  add_guid(&buf, guid);
  return k5_buf_cstring(&buf);
}

c_fn static inline const uint8_t * vector_base(size_t offset, size_t count, size_t width, const uint8_t * msg_base, size_t msg_len) {
  if (offset > msg_len || count > (msg_len - offset) / width)
    return ((void *)0);
  return msg_base + offset;
}

c_fn static void trace_received_message(spnego_gss_ctx_id_t ctx, const struct negoex_message * msg) {
  struct k5buf buf;
  uint16_t i;
  char * info = ((void *)0);
  if (msg->type == INITIATOR_NEGO || msg->type == ACCEPTOR_NEGO) {
    k5_buf_init_dynamic(&buf);
    for (i = 0; i < msg->u.n.nschemes; i++) {
      add_guid(&buf, msg->u.n.schemes + i * 16);
      if (i + 1 < msg->u.n.nschemes)
        k5_buf_add(&buf, " ");
    }
    info = k5_buf_cstring(&buf);
  } else
    if (msg->type == INITIATOR_META_DATA || msg->type == ACCEPTOR_META_DATA || msg->type == CHALLENGE || msg->type == AP_REQUEST) {
      info = guid_to_string(msg->u.e.scheme);
    } else
      if (msg->type == VERIFY) {
        info = guid_to_string(msg->u.v.scheme);
      } else
        if (msg->type == ALERT) {
          info = guid_to_string(msg->u.a.scheme);
        }
  if (info == ((void *)0))
    return;
  do {
    if (ctx->kctx->trace_callback != ((void *)0))
      krb5int_trace(ctx->kctx, "NegoEx received [{int}]{str}: {str}", (int)ctx->negoex_seqnum - 1, typestr(msg->type), info);
  } while (0);
  free(info);
}

c_fn static void trace_outgoing_message(spnego_gss_ctx_id_t ctx, enum message_type type, const uint8_t * guid) {
  char * info = guid_to_string(guid);
  if (info == ((void *)0))
    return;
  do {
    if (ctx->kctx->trace_callback != ((void *)0))
      krb5int_trace(ctx->kctx, "NegoEx sending [{int}]{str}: {str}", (int)ctx->negoex_seqnum - 1, typestr(type), info);
  } while (0);
  free(info);
}

c_fn static OM_uint32 parse_nego_message(OM_uint32 * minor, struct k5input * in, const uint8_t * msg_base, size_t msg_len, struct nego_message * msg) {
  const uint8_t * p;
  uint64_t protocol_version;
  uint32_t extension_type;
  size_t offset;
  size_t count;
  size_t i;
  p = k5_input_get_bytes(in, (sizeof((msg->random))));
  if (p != ((void *)0))
    memcpy(msg->random, p, (sizeof((msg->random))));
  protocol_version = k5_input_get_uint64_le(in);
  if (protocol_version != 0) {
    *minor = 536870936;
    return (((OM_uint32)16UL) << 16);
  }
  offset = k5_input_get_uint32_le(in);
  count = k5_input_get_uint16_le(in);
  msg->schemes = vector_base(offset, count, 16, msg_base, msg_len);
  msg->nschemes = count;
  if (msg->schemes == ((void *)0)) {
    *minor = 536870920;
    return (((OM_uint32)9UL) << 16);
  }
  offset = k5_input_get_uint32_le(in);
  count = k5_input_get_uint16_le(in);
  p = vector_base(offset, count, 12, msg_base, msg_len);
  if (p == ((void *)0)) {
    *minor = 536870920;
    return (((OM_uint32)9UL) << 16);
  }
  for (i = 0; i < count; i++) {
    extension_type = load_32_le(p + i * 12);
    if (extension_type & 2147483648U) {
      *minor = 536870935;
      return (((OM_uint32)16UL) << 16);
    }
  }
  return 0;
}

c_fn static OM_uint32 parse_exchange_message(OM_uint32 * minor, struct k5input * in, const uint8_t * msg_base, size_t msg_len, struct exchange_message * msg) {
  const uint8_t * p;
  size_t offset;
  size_t len;
  p = k5_input_get_bytes(in, 16);
  if (p != ((void *)0))
    memcpy(msg->scheme, p, 16);
  offset = k5_input_get_uint32_le(in);
  len = k5_input_get_uint32_le(in);
  p = vector_base(offset, len, 1, msg_base, msg_len);
  if (p == ((void *)0)) {
    *minor = 536870920;
    return (((OM_uint32)9UL) << 16);
  }
  msg->token.value = (void *)p;
  msg->token.length = len;
  return 0;
}

c_fn static OM_uint32 parse_verify_message(OM_uint32 * minor, struct k5input * in, const uint8_t * msg_base, size_t msg_len, size_t token_offset, struct verify_message * msg) {
  const uint8_t * p;
  size_t offset;
  size_t len;
  uint32_t hdrlen;
  uint32_t cksum_scheme;
  p = k5_input_get_bytes(in, 16);
  if (p != ((void *)0))
    memcpy(msg->scheme, p, 16);
  hdrlen = k5_input_get_uint32_le(in);
  if (hdrlen != 20) {
    *minor = 536870920;
    return (((OM_uint32)9UL) << 16);
  }
  cksum_scheme = k5_input_get_uint32_le(in);
  if (cksum_scheme != 1) {
    *minor = 536870933;
    return (((OM_uint32)16UL) << 16);
  }
  msg->cksum_type = k5_input_get_uint32_le(in);
  offset = k5_input_get_uint32_le(in);
  len = k5_input_get_uint32_le(in);
  msg->cksum = vector_base(offset, len, 1, msg_base, msg_len);
  msg->cksum_len = len;
  if (msg->cksum == ((void *)0)) {
    *minor = 536870920;
    return (((OM_uint32)9UL) << 16);
  }
  msg->offset_in_token = token_offset;
  return 0;
}

c_fn static OM_uint32 parse_alert_message(OM_uint32 * minor, struct k5input * in, const uint8_t * msg_base, size_t msg_len, struct alert_message * msg) {
  const uint8_t * p;
  uint32_t atype;
  uint32_t reason;
  size_t alerts_offset;
  size_t nalerts;
  size_t value_offset;
  size_t value_len;
  size_t i;
  struct k5input alerts_in;
  struct k5input pulse_in;
  p = k5_input_get_bytes(in, 16);
  if (p != ((void *)0))
    memcpy(msg->scheme, p, 16);
  (void)k5_input_get_uint32_le(in);
  alerts_offset = k5_input_get_uint32_le(in);
  nalerts = k5_input_get_uint32_le(in);
  p = vector_base(alerts_offset, nalerts, 12, msg_base, msg_len);
  if (p == ((void *)0)) {
    *minor = 536870920;
    return (((OM_uint32)9UL) << 16);
  }
  msg->verify_no_key = 0;
  k5_input_init(&alerts_in, p, nalerts * 12);
  for (i = 0; i < nalerts; i++) {
    atype = k5_input_get_uint32_le(&alerts_in);
    value_offset = k5_input_get_uint32_le(&alerts_in);
    value_len = k5_input_get_uint32_le(&alerts_in);
    p = vector_base(value_offset, value_len, 1, msg_base, msg_len);
    if (p == ((void *)0)) {
      *minor = 536870920;
      return (((OM_uint32)9UL) << 16);
    }
    if (atype == 1 && value_len >= 8) {
      k5_input_init(&pulse_in, p, value_len);
      (void)k5_input_get_uint32_le(&pulse_in);
      reason = k5_input_get_uint32_le(&pulse_in);
      if (reason == 1)
        msg->verify_no_key = 1;
    }
  }
  return 0;
}

c_fn static OM_uint32 parse_message(OM_uint32 * minor, spnego_gss_ctx_id_t ctx, struct k5input * in, const uint8_t * token_base, struct negoex_message * msg) {
  OM_uint32 major;
  const uint8_t * msg_base = in->ptr;
  const uint8_t * conv_id;
  size_t token_remaining = in->len;
  size_t header_len;
  size_t msg_len;
  uint64_t signature;
  uint32_t type;
  uint32_t seqnum;
  signature = k5_input_get_uint64_le(in);
  type = k5_input_get_uint32_le(in);
  seqnum = k5_input_get_uint32_le(in);
  header_len = k5_input_get_uint32_le(in);
  msg_len = k5_input_get_uint32_le(in);
  conv_id = k5_input_get_bytes(in, 16);
  if (in->status || msg_len > token_remaining || header_len < (size_t)(in->ptr - msg_base) || header_len > msg_len) {
    *minor = 536870920;
    return (((OM_uint32)9UL) << 16);
  }
  if (signature != 6004521257897772366ULL) {
    *minor = 536870918;
    return (((OM_uint32)9UL) << 16);
  }
  if (seqnum != ctx->negoex_seqnum) {
    *minor = 536870937;
    return (((OM_uint32)9UL) << 16);
  }
  if (seqnum == 0) {
    memcpy(ctx->negoex_conv_id, conv_id, 16);
  } else
    if (!(memcmp(conv_id, ctx->negoex_conv_id, 16) == 0)) {
      *minor = 536870921;
      return (((OM_uint32)9UL) << 16);
    }
  in->len = header_len - (in->ptr - msg_base);
  msg->type = type;
  if (type == INITIATOR_NEGO || type == ACCEPTOR_NEGO) {
    major = parse_nego_message(minor, in, msg_base, msg_len, &msg->u.n);
  } else
    if (type == INITIATOR_META_DATA || type == ACCEPTOR_META_DATA || type == CHALLENGE || type == AP_REQUEST) {
      major = parse_exchange_message(minor, in, msg_base, msg_len, &msg->u.e);
    } else
      if (type == VERIFY) {
        major = parse_verify_message(minor, in, msg_base, msg_len, msg_base - token_base, &msg->u.v);
      } else
        if (type == ALERT) {
          major = parse_alert_message(minor, in, msg_base, msg_len, &msg->u.a);
        } else {
          *minor = 536870919;
          return (((OM_uint32)9UL) << 16);
        }
  if (major != 0)
    return major;
  if (!in->status)
    k5_input_init(in, msg_base + msg_len, token_remaining - msg_len);
  ctx->negoex_seqnum++;
  trace_received_message(ctx, msg);
  return 0;
}

c_fn OM_uint32 negoex_parse_token(OM_uint32 * minor, spnego_gss_ctx_id_t ctx, gss_const_buffer_t token, struct negoex_message * * messages_out, size_t * count_out) {
  OM_uint32 major = 0;
  size_t count = 0;
  struct k5input in;
  struct negoex_message * messages = ((void *)0);
  struct negoex_message * newptr;
  *messages_out = ((void *)0);
  *count_out = 0;
  ((void)(sizeof(((token != ((gss_buffer_t)0)) ? 1 : 0))), __c_stmt_expr({ if (token != ((gss_buffer_t)0)) { } else __assert_fail("token != GSS_C_NO_BUFFER", "negoex_util.c", 469, __PRETTY_FUNCTION__); }));
  k5_input_init(&in, token->value, token->length);
  while (in.status == 0 && in.len > 0) {
    newptr = realloc(messages, (count + 1) * (sizeof((*newptr))));
    if (newptr == ((void *)0)) {
      free(messages);
      *minor = 12;
      return (((OM_uint32)13UL) << 16);
    }
    messages = newptr;
    major = parse_message(minor, ctx, &in, token->value, &messages[count]);
    if (major != 0)
      break;
    count++;
  }
  if (in.status) {
    *minor = 536870920;
    major = (((OM_uint32)9UL) << 16);
  }
  if (major != 0) {
    free(messages);
    return major;
  }
  *messages_out = messages;
  *count_out = count;
  return 0;
}

c_fn static struct negoex_message * locate_message(struct negoex_message * messages, size_t nmessages, enum message_type type) {
  uint32_t i;
  for (i = 0; i < nmessages; i++) {
    if (messages[i].type == type)
      return &messages[i];
  }
  return ((void *)0);
}

c_fn struct nego_message * negoex_locate_nego_message(struct negoex_message * messages, size_t nmessages, enum message_type type) {
  struct negoex_message * msg = locate_message(messages, nmessages, type);
  return (msg == ((void *)0)) ? ((void *)0) : &msg->u.n;
}

c_fn struct exchange_message * negoex_locate_exchange_message(struct negoex_message * messages, size_t nmessages, enum message_type type) {
  struct negoex_message * msg = locate_message(messages, nmessages, type);
  return (msg == ((void *)0)) ? ((void *)0) : &msg->u.e;
}

c_fn struct verify_message * negoex_locate_verify_message(struct negoex_message * messages, size_t nmessages) {
  struct negoex_message * msg = locate_message(messages, nmessages, VERIFY);
  return (msg == ((void *)0)) ? ((void *)0) : &msg->u.v;
}

c_fn struct alert_message * negoex_locate_alert_message(struct negoex_message * messages, size_t nmessages) {
  struct negoex_message * msg = locate_message(messages, nmessages, ALERT);
  return (msg == ((void *)0)) ? ((void *)0) : &msg->u.a;
}

c_fn static void put_message_header(spnego_gss_ctx_id_t ctx, enum message_type type, uint32_t payload_len, uint32_t * payload_start_out) {
  size_t header_len;
  if (type == INITIATOR_NEGO || type == ACCEPTOR_NEGO)
    header_len = 96;
  else
    if (type == INITIATOR_META_DATA || type == ACCEPTOR_META_DATA || type == CHALLENGE || type == AP_REQUEST)
      header_len = 64;
    else
      if (type == VERIFY)
        header_len = 80;
      else
        if (type == ALERT)
          header_len = 72;
        else
          abort();
  k5_buf_add_uint64_le(&ctx->negoex_transcript, 6004521257897772366ULL);
  k5_buf_add_uint32_le(&ctx->negoex_transcript, type);
  k5_buf_add_uint32_le(&ctx->negoex_transcript, ctx->negoex_seqnum++);
  k5_buf_add_uint32_le(&ctx->negoex_transcript, header_len);
  k5_buf_add_uint32_le(&ctx->negoex_transcript, header_len + payload_len);
  k5_buf_add_len(&ctx->negoex_transcript, ctx->negoex_conv_id, 16);
  *payload_start_out = header_len;
}

c_fn void negoex_add_nego_message(spnego_gss_ctx_id_t ctx, enum message_type type, uint8_t * random) {
  struct negoex_auth_mech * mech;
  uint32_t payload_start;
  uint32_t seqnum = ctx->negoex_seqnum;
  uint16_t nschemes;
  struct k5buf buf;
  nschemes = 0;
  for ((mech) = ((&ctx->negoex_mechs)->tqh_first); (mech); (mech) = ((mech)->links.tqe_next))
    nschemes++;
  put_message_header(ctx, type, nschemes * 16, &payload_start);
  k5_buf_add_len(&ctx->negoex_transcript, random, 32);
  k5_buf_add_uint64_le(&ctx->negoex_transcript, 0);
  k5_buf_add_uint32_le(&ctx->negoex_transcript, payload_start);
  k5_buf_add_uint16_le(&ctx->negoex_transcript, nschemes);
  k5_buf_add_uint32_le(&ctx->negoex_transcript, payload_start);
  k5_buf_add_uint16_le(&ctx->negoex_transcript, 0);
  k5_buf_add_len(&ctx->negoex_transcript, "\x00\x00\x00\x00", 4);
  k5_buf_init_dynamic(&buf);
  for ((mech) = ((&ctx->negoex_mechs)->tqh_first); (mech); (mech) = ((mech)->links.tqe_next)) {
    k5_buf_add_len(&ctx->negoex_transcript, mech->scheme, 16);
    add_guid(&buf, mech->scheme);
    k5_buf_add(&buf, " ");
  }
  if (buf.len > 0) {
    k5_buf_truncate(&buf, buf.len - 1);
    do {
      if (ctx->kctx->trace_callback != ((void *)0))
        krb5int_trace(ctx->kctx, "NegoEx sending [{int}]{str}: {str}", (int)seqnum, typestr(type), k5_buf_cstring(&buf));
    } while (0);
    k5_buf_free(&buf);
  }
}

c_fn void negoex_add_exchange_message(spnego_gss_ctx_id_t ctx, enum message_type type, const uint8_t * scheme, gss_buffer_t token) {
  uint32_t payload_start;
  put_message_header(ctx, type, token->length, &payload_start);
  k5_buf_add_len(&ctx->negoex_transcript, scheme, 16);
  k5_buf_add_uint32_le(&ctx->negoex_transcript, payload_start);
  k5_buf_add_uint32_le(&ctx->negoex_transcript, token->length);
  k5_buf_add_len(&ctx->negoex_transcript, token->value, token->length);
  trace_outgoing_message(ctx, type, scheme);
}

c_fn void negoex_add_verify_message(spnego_gss_ctx_id_t ctx, const uint8_t * scheme, uint32_t cksum_type, const uint8_t * cksum, uint32_t cksum_len) {
  uint32_t payload_start;
  put_message_header(ctx, VERIFY, cksum_len, &payload_start);
  k5_buf_add_len(&ctx->negoex_transcript, scheme, 16);
  k5_buf_add_uint32_le(&ctx->negoex_transcript, 20);
  k5_buf_add_uint32_le(&ctx->negoex_transcript, 1);
  k5_buf_add_uint32_le(&ctx->negoex_transcript, cksum_type);
  k5_buf_add_uint32_le(&ctx->negoex_transcript, payload_start);
  k5_buf_add_uint32_le(&ctx->negoex_transcript, cksum_len);
  k5_buf_add_len(&ctx->negoex_transcript, "\x00\x00\x00\x00", 4);
  k5_buf_add_len(&ctx->negoex_transcript, cksum, cksum_len);
  trace_outgoing_message(ctx, VERIFY, scheme);
}

c_fn void negoex_add_verify_no_key_alert(spnego_gss_ctx_id_t ctx, const uint8_t * scheme) {
  uint32_t payload_start;
  put_message_header(ctx, ALERT, 12 + 8, &payload_start);
  k5_buf_add_len(&ctx->negoex_transcript, scheme, 16);
  k5_buf_add_uint32_le(&ctx->negoex_transcript, 0);
  k5_buf_add_uint32_le(&ctx->negoex_transcript, payload_start);
  k5_buf_add_uint16_le(&ctx->negoex_transcript, 1);
  k5_buf_add_len(&ctx->negoex_transcript, "\x00\x00\x00\x00\x00\x00", 6);
  k5_buf_add_uint32_le(&ctx->negoex_transcript, 1);
  k5_buf_add_uint32_le(&ctx->negoex_transcript, payload_start + 12);
  k5_buf_add_uint32_le(&ctx->negoex_transcript, 8);
  k5_buf_add_uint32_le(&ctx->negoex_transcript, 8);
  k5_buf_add_uint32_le(&ctx->negoex_transcript, 1);
  trace_outgoing_message(ctx, ALERT, scheme);
}

c_fn static void release_auth_mech(struct negoex_auth_mech * mech) {
  OM_uint32 tmpmin;
  if (mech == ((void *)0))
    return;
  gss_delete_sec_context(&tmpmin, &mech->mech_context, ((void *)0));
  generic_gss_release_oid(&tmpmin, &mech->oid);
  gss_release_buffer(&tmpmin, &mech->metadata);
  krb5_free_keyblock_contents(((void *)0), &mech->key);
  krb5_free_keyblock_contents(((void *)0), &mech->verify_key);
  free(mech);
}

c_fn void negoex_delete_auth_mech(spnego_gss_ctx_id_t ctx, struct negoex_auth_mech * mech) {
  do {
    if (((mech)->links.tqe_next) != ((void *)0))
      (mech)->links.tqe_next->links.tqe_prev = (mech)->links.tqe_prev;
    else
      (&ctx->negoex_mechs)->tqh_last = (mech)->links.tqe_prev;
    *(mech)->links.tqe_prev = (mech)->links.tqe_next;
  } while (0);
  release_auth_mech(mech);
}

c_fn void negoex_select_auth_mech(spnego_gss_ctx_id_t ctx, struct negoex_auth_mech * mech) {
  ((void)(sizeof(((mech != ((void *)0)) ? 1 : 0))), __c_stmt_expr({ if (mech != ((void *)0)) { } else __assert_fail("mech != NULL", "negoex_util.c", 727, __PRETTY_FUNCTION__); }));
  do {
    if (((mech)->links.tqe_next) != ((void *)0))
      (mech)->links.tqe_next->links.tqe_prev = (mech)->links.tqe_prev;
    else
      (&ctx->negoex_mechs)->tqh_last = (mech)->links.tqe_prev;
    *(mech)->links.tqe_prev = (mech)->links.tqe_next;
  } while (0);
  release_all_mechs(ctx);
  do {
    if (((mech)->links.tqe_next = (&ctx->negoex_mechs)->tqh_first) != ((void *)0))
      (&ctx->negoex_mechs)->tqh_first->links.tqe_prev = &(mech)->links.tqe_next;
    else
      (&ctx->negoex_mechs)->tqh_last = &(mech)->links.tqe_next;
    (&ctx->negoex_mechs)->tqh_first = (mech);
    (mech)->links.tqe_prev = &(&ctx->negoex_mechs)->tqh_first;
  } while (0);
}

c_fn OM_uint32 negoex_add_auth_mech(OM_uint32 * minor, spnego_gss_ctx_id_t ctx, gss_const_OID oid, uint8_t * scheme) {
  OM_uint32 major;
  struct negoex_auth_mech * mech;
  mech = calloc(1, (sizeof((*mech))));
  if (mech == ((void *)0)) {
    *minor = 12;
    return (((OM_uint32)13UL) << 16);
  }
  major = generic_gss_copy_oid(minor, (gss_OID)oid, &mech->oid);
  if (major != 0) {
    free(mech);
    return major;
  }
  memcpy(mech->scheme, scheme, 16);
  do {
    (mech)->links.tqe_next = ((void *)0);
    (mech)->links.tqe_prev = (&ctx->negoex_mechs)->tqh_last;
    *(&ctx->negoex_mechs)->tqh_last = (mech);
    (&ctx->negoex_mechs)->tqh_last = &(mech)->links.tqe_next;
  } while (0);
  *minor = 0;
  return 0;
}

c_fn struct negoex_auth_mech * negoex_locate_auth_scheme(spnego_gss_ctx_id_t ctx, const uint8_t * scheme) {
  struct negoex_auth_mech * mech;
  for ((mech) = ((&ctx->negoex_mechs)->tqh_first); (mech); (mech) = ((mech)->links.tqe_next)) {
    if (memcmp(mech->scheme, scheme, 16) == 0)
      return mech;
  }
  return ((void *)0);
}

c_fn void negoex_common_auth_schemes(spnego_gss_ctx_id_t ctx, const uint8_t * schemes, uint16_t nschemes) {
  struct negoex_mech_list list;
  struct negoex_auth_mech * mech;
  uint16_t i;
  do {
    (&list)->tqh_first = ((void *)0);
    (&list)->tqh_last = &(&list)->tqh_first;
  } while (0);
  for (i = 0; i < nschemes; i++) {
    mech = negoex_locate_auth_scheme(ctx, schemes + i * 16);
    if (mech == ((void *)0))
      continue;
    do {
      if (((mech)->links.tqe_next) != ((void *)0))
        (mech)->links.tqe_next->links.tqe_prev = (mech)->links.tqe_prev;
      else
        (&ctx->negoex_mechs)->tqh_last = (mech)->links.tqe_prev;
      *(mech)->links.tqe_prev = (mech)->links.tqe_next;
    } while (0);
    do {
      (mech)->links.tqe_next = ((void *)0);
      (mech)->links.tqe_prev = (&list)->tqh_last;
      *(&list)->tqh_last = (mech);
      (&list)->tqh_last = &(mech)->links.tqe_next;
    } while (0);
  }
  release_all_mechs(ctx);
  do {
    if (!((&list)->tqh_first == ((void *)0))) {
      *(&ctx->negoex_mechs)->tqh_last = (&list)->tqh_first;
      (&list)->tqh_first->links.tqe_prev = (&ctx->negoex_mechs)->tqh_last;
      (&ctx->negoex_mechs)->tqh_last = (&list)->tqh_last;
      do {
        ((&list))->tqh_first = ((void *)0);
        ((&list))->tqh_last = &((&list))->tqh_first;
      } while (0);
    }
  } while (0);
}

c_fn void negoex_restrict_auth_schemes(spnego_gss_ctx_id_t ctx, const uint8_t * schemes, uint16_t nschemes) {
  struct negoex_auth_mech * mech;
  struct negoex_auth_mech * next;
  uint16_t i;
  int found;
  for ((mech) = ((&ctx->negoex_mechs)->tqh_first); (mech) != ((void *)0) && ((next) = ((mech)->links.tqe_next), 1); (mech) = (next)) {
    found = 0;
    for (i = 0; i < nschemes && !found; i++) {
      if (memcmp(mech->scheme, schemes + i * 16, 16) == 0)
        found = 1;
    }
    if (!found)
      negoex_delete_auth_mech(ctx, mech);
  }
}

c_tu_end sourceTU

end Krb5.LibGssapiSpnego.NegoexUtil
