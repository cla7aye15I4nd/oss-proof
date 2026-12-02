import C99.DSL

set_option maxRecDepth 2000000
set_option maxHeartbeats 0

namespace Krb5.LibGssapiSpnego.NegoexCtx

open C99

c_tu_begin sourceTU "src/lib/gssapi/spnego/negoex_ctx.c"


c_pp "extern void __assert_fail(const char *, const char *, unsigned int, const char *) __attribute__((nothrow, cold, noreturn));"
c_proto extern void __assert_fail(const char * __assertion, const char * __file, unsigned int __line, const char * __function);

c_proto extern _Bool __assert_single_arg(_Bool arg0);

c_typedef unsigned long size_t;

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

c_pp "extern char * secure_getenv(const char *) __attribute__((nothrow, nonnull(1)));"
c_proto extern char * secure_getenv(const char * __name);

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

c_fwd struct spnego_ctx_st;

c_typedef struct spnego_ctx_st * spnego_gss_ctx_id_t;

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

c_struct gss_channel_bindings_struct {
  OM_uint32 initiator_addrtype;
  gss_buffer_desc initiator_address;
  OM_uint32 acceptor_addrtype;
  gss_buffer_desc acceptor_address;
  gss_buffer_desc application_data;
};

c_typedef struct gss_channel_bindings_struct * gss_channel_bindings_t;

c_proto OM_uint32 gss_release_cred(OM_uint32 * arg0, gss_cred_id_t * arg1);

c_proto OM_uint32 gss_init_sec_context(OM_uint32 * arg0, gss_cred_id_t arg1, gss_ctx_id_t * arg2, gss_name_t arg3, gss_OID arg4, OM_uint32 arg5, OM_uint32 arg6, gss_channel_bindings_t arg7, gss_buffer_t arg8, gss_OID * arg9, gss_buffer_t arg10, OM_uint32 * arg11, OM_uint32 * arg12);

c_proto OM_uint32 gss_accept_sec_context(OM_uint32 * arg0, gss_ctx_id_t * arg1, gss_cred_id_t arg2, gss_buffer_t arg3, gss_channel_bindings_t arg4, gss_name_t * arg5, gss_OID * arg6, gss_buffer_t arg7, OM_uint32 * arg8, OM_uint32 * arg9, gss_cred_id_t * arg10);

c_proto OM_uint32 gss_delete_sec_context(OM_uint32 * arg0, gss_ctx_id_t * arg1, gss_buffer_t arg2);

c_proto OM_uint32 gss_release_name(OM_uint32 * arg0, gss_name_t * arg1);

c_proto OM_uint32 gss_release_buffer(OM_uint32 * arg0, gss_buffer_t arg1);

c_typedef const gss_buffer_desc * gss_const_buffer_t;

c_typedef const gss_OID_desc * gss_const_OID;

c_struct gss_buffer_set_desc_struct {
  size_t count;
  gss_buffer_desc * elements;
};

c_typedef struct gss_buffer_set_desc_struct * gss_buffer_set_t;

c_proto OM_uint32 gss_release_buffer_set(OM_uint32 * arg0, gss_buffer_set_t * arg1);

c_proto OM_uint32 gss_inquire_sec_context_by_oid(OM_uint32 * arg0, const gss_ctx_id_t arg1, const gss_OID arg2, gss_buffer_set_t * arg3);

c_global extern gss_OID GSS_C_INQ_NEGOEX_KEY;

c_global extern gss_OID GSS_C_INQ_NEGOEX_VERIFY_KEY;

c_proto OM_uint32 gssspi_query_meta_data(OM_uint32 * minor_status, gss_const_OID mech_oid, gss_cred_id_t cred_handle, gss_ctx_id_t * context_handle, const gss_name_t targ_name, OM_uint32 req_flags, gss_buffer_t meta_data);

c_proto OM_uint32 gssspi_exchange_meta_data(OM_uint32 * minor_status, gss_const_OID mech_oid, gss_cred_id_t cred_handle, gss_ctx_id_t * context_handle, const gss_name_t targ_name, OM_uint32 req_flags, gss_const_buffer_t meta_data);

c_fwd struct _profile_t;

c_typedef uint8_t krb5_octet;

c_typedef int32_t krb5_int32;

c_typedef unsigned int krb5_boolean;

c_typedef krb5_int32 krb5_enctype;

c_typedef krb5_int32 krb5_cksumtype;

c_typedef krb5_int32 krb5_authdatatype;

c_typedef krb5_int32 krb5_keyusage;

c_typedef krb5_int32 krb5_cryptotype;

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

c_struct _krb5_checksum {
  krb5_magic magic;
  krb5_cksumtype checksum_type;
  unsigned int length;
  krb5_octet * contents;
};

c_typedef struct _krb5_checksum krb5_checksum;

c_struct _krb5_crypto_iov {
  krb5_cryptotype flags;
  krb5_data data;
};

c_typedef struct _krb5_crypto_iov krb5_crypto_iov;

c_proto krb5_error_code krb5_c_make_checksum(krb5_context context, krb5_cksumtype cksumtype, const krb5_keyblock * key, krb5_keyusage usage, const krb5_data * input, krb5_checksum * cksum);

c_proto krb5_boolean krb5_c_is_keyed_cksum(krb5_cksumtype ctype);

c_proto krb5_error_code krb5_c_verify_checksum_iov(krb5_context context, krb5_cksumtype cksumtype, const krb5_keyblock * key, krb5_keyusage usage, const krb5_crypto_iov * data, size_t num_data, krb5_boolean * valid);

c_struct _krb5_authdata {
  krb5_magic magic;
  krb5_authdatatype ad_type;
  unsigned int length;
  krb5_octet * contents;
};

c_typedef struct _krb5_authdata krb5_authdata;

c_proto void krb5_free_checksum_contents(krb5_context context, krb5_checksum * val);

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

c_proto int k5_buf_status(struct k5buf * buf);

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

c_proto void negoex_delete_auth_mech(spnego_gss_ctx_id_t ctx, struct negoex_auth_mech * mech);

c_proto void negoex_select_auth_mech(spnego_gss_ctx_id_t ctx, struct negoex_auth_mech * mech);

c_proto struct negoex_auth_mech * negoex_locate_auth_scheme(spnego_gss_ctx_id_t ctx, const uint8_t * scheme);

c_proto void negoex_common_auth_schemes(spnego_gss_ctx_id_t ctx, const uint8_t * schemes, uint16_t nschemes);

c_proto void negoex_restrict_auth_schemes(spnego_gss_ctx_id_t ctx, const uint8_t * schemes, uint16_t nschemes);

c_proto OM_uint32 negoex_init(OM_uint32 * minor, spnego_gss_ctx_id_t ctx, gss_cred_id_t cred, gss_name_t target_name, OM_uint32 req_flags, OM_uint32 time_req, gss_buffer_t input_token, gss_channel_bindings_t bindings, gss_buffer_t output_token, OM_uint32 * time_rec);

c_proto OM_uint32 negoex_accept(OM_uint32 * minor, spnego_gss_ctx_id_t ctx, gss_cred_id_t cred, gss_buffer_t input_token, gss_channel_bindings_t bindings, gss_buffer_t output_token, OM_uint32 * time_rec, gss_cred_id_t * deleg_cred);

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

c_fn static void zero_and_release_buffer_set(gss_buffer_set_t * pbuffers) {
  OM_uint32 tmpmin;
  gss_buffer_set_t buffers = *pbuffers;
  uint32_t i;
  if (buffers != ((gss_buffer_set_t)0)) {
    for (i = 0; i < buffers->count; i++)
      explicit_bzero(buffers->elements[i].value, buffers->elements[i].length);
    gss_release_buffer_set(&tmpmin, &buffers);
  }
  *pbuffers = ((gss_buffer_set_t)0);
}

c_fn static OM_uint32 buffer_set_to_key(OM_uint32 * minor, gss_buffer_set_t buffers, krb5_keyblock * key) {
  krb5_error_code ret;
  if (buffers->count != 2 || buffers->elements[1].length != 4) {
    *minor = 536870932;
    return (((OM_uint32)13UL) << 16);
  }
  krb5_free_keyblock_contents(((void *)0), key);
  key->contents = k5memdup(buffers->elements[0].value, buffers->elements[0].length, &ret);
  if (key->contents == ((void *)0)) {
    *minor = ret;
    return (((OM_uint32)13UL) << 16);
  }
  key->length = buffers->elements[0].length;
  key->enctype = load_32_le(buffers->elements[1].value);
  return 0;
}

c_fn static OM_uint32 get_session_keys(OM_uint32 * minor, struct negoex_auth_mech * mech) {
  OM_uint32 major;
  OM_uint32 tmpmin;
  gss_buffer_set_t buffers = ((gss_buffer_set_t)0);
  major = gss_inquire_sec_context_by_oid(&tmpmin, mech->mech_context, GSS_C_INQ_NEGOEX_KEY, &buffers);
  if (major == 0) {
    major = buffer_set_to_key(minor, buffers, &mech->key);
    zero_and_release_buffer_set(&buffers);
    if (major != 0)
      return major;
  }
  major = gss_inquire_sec_context_by_oid(&tmpmin, mech->mech_context, GSS_C_INQ_NEGOEX_VERIFY_KEY, &buffers);
  if (major == 0) {
    major = buffer_set_to_key(minor, buffers, &mech->verify_key);
    zero_and_release_buffer_set(&buffers);
    if (major != 0)
      return major;
  }
  return 0;
}

c_fn static OM_uint32 emit_initiator_nego(OM_uint32 * minor, spnego_gss_ctx_id_t ctx) {
  OM_uint32 major;
  uint8_t random[32];
  major = negoex_random(minor, ctx, random, 32);
  if (major != 0)
    return major;
  negoex_add_nego_message(ctx, INITIATOR_NEGO, random);
  return 0;
}

c_fn static OM_uint32 process_initiator_nego(OM_uint32 * minor, spnego_gss_ctx_id_t ctx, struct negoex_message * messages, size_t nmessages) {
  struct nego_message * msg;
  ((void)(sizeof((__assert_single_arg(!ctx->initiate && ctx->negoex_step == 1)))), __c_stmt_expr({ if (!ctx->initiate && ctx->negoex_step == 1) { } else __assert_fail("!ctx->initiate && ctx->negoex_step == 1", "negoex_ctx.c", 146, __PRETTY_FUNCTION__); }));
  msg = negoex_locate_nego_message(messages, nmessages, INITIATOR_NEGO);
  if (msg == ((void *)0)) {
    *minor = 536870929;
    return (((OM_uint32)9UL) << 16);
  }
  negoex_restrict_auth_schemes(ctx, msg->schemes, msg->nschemes);
  return 0;
}

c_fn static OM_uint32 emit_acceptor_nego(OM_uint32 * minor, spnego_gss_ctx_id_t ctx) {
  OM_uint32 major;
  uint8_t random[32];
  major = negoex_random(minor, ctx, random, 32);
  if (major != 0)
    return major;
  negoex_add_nego_message(ctx, ACCEPTOR_NEGO, random);
  return 0;
}

c_fn static OM_uint32 process_acceptor_nego(OM_uint32 * minor, spnego_gss_ctx_id_t ctx, struct negoex_message * messages, size_t nmessages) {
  struct nego_message * msg;
  msg = negoex_locate_nego_message(messages, nmessages, ACCEPTOR_NEGO);
  if (msg == ((void *)0)) {
    *minor = 536870929;
    return (((OM_uint32)9UL) << 16);
  }
  negoex_common_auth_schemes(ctx, msg->schemes, msg->nschemes);
  return 0;
}

c_fn static void query_meta_data(spnego_gss_ctx_id_t ctx, gss_cred_id_t cred, gss_name_t target, OM_uint32 req_flags) {
  OM_uint32 major;
  OM_uint32 minor;
  struct negoex_auth_mech * p;
  struct negoex_auth_mech * next;
  for ((p) = ((&ctx->negoex_mechs)->tqh_first); (p) != ((void *)0) && ((next) = ((p)->links.tqe_next), 1); (p) = (next)) {
    major = gssspi_query_meta_data(&minor, p->oid, cred, &p->mech_context, target, req_flags, &p->metadata);
    if (major != 0)
      negoex_delete_auth_mech(ctx, p);
  }
}

c_fn static void exchange_meta_data(spnego_gss_ctx_id_t ctx, gss_cred_id_t cred, gss_name_t target, OM_uint32 req_flags, struct negoex_message * messages, size_t nmessages) {
  OM_uint32 major;
  OM_uint32 minor;
  struct negoex_auth_mech * mech;
  enum message_type type;
  struct exchange_message * msg;
  uint32_t i;
  type = ctx->initiate ? ACCEPTOR_META_DATA : INITIATOR_META_DATA;
  for (i = 0; i < nmessages; i++) {
    if (messages[i].type != type)
      continue;
    msg = &messages[i].u.e;
    mech = negoex_locate_auth_scheme(ctx, msg->scheme);
    if (mech == ((void *)0))
      continue;
    major = gssspi_exchange_meta_data(&minor, mech->oid, cred, &mech->mech_context, target, req_flags, &msg->token);
    if (major != 0)
      negoex_delete_auth_mech(ctx, mech);
  }
}

c_fn static void check_optimistic_result(spnego_gss_ctx_id_t ctx, struct negoex_message * messages, size_t nmessages) {
  struct negoex_auth_mech * mech;
  OM_uint32 tmpmin;
  ((void)(sizeof((__assert_single_arg(ctx->initiate && ctx->negoex_step == 2)))), __c_stmt_expr({ if (ctx->initiate && ctx->negoex_step == 2) { } else __assert_fail("ctx->initiate && ctx->negoex_step == 2", "negoex_ctx.c", 250, __PRETTY_FUNCTION__); }));
  mech = ((&ctx->negoex_mechs)->tqh_first);
  if (mech == ((void *)0) || mech->mech_context == ((gss_ctx_id_t)0))
    return;
  if (negoex_locate_exchange_message(messages, nmessages, CHALLENGE) != ((void *)0) || negoex_locate_verify_message(messages, nmessages) != ((void *)0)) {
    negoex_select_auth_mech(ctx, mech);
  } else {
    (void)gss_delete_sec_context(&tmpmin, &mech->mech_context, ((void *)0));
    krb5_free_keyblock_contents(((void *)0), &mech->key);
    krb5_free_keyblock_contents(((void *)0), &mech->verify_key);
    mech->complete = mech->sent_checksum = 0;
  }
}

c_fn static OM_uint32 mech_init(OM_uint32 * minor, spnego_gss_ctx_id_t ctx, gss_cred_id_t cred, gss_name_t target, OM_uint32 req_flags, OM_uint32 time_req, struct negoex_message * messages, size_t nmessages, gss_channel_bindings_t bindings, gss_buffer_t output_token, OM_uint32 * time_rec) {
  OM_uint32 major;
  OM_uint32 first_major = 0;
  OM_uint32 first_minor = 0;
  struct negoex_auth_mech * mech = ((void *)0);
  gss_buffer_t input_token = ((gss_buffer_t)0);
  struct exchange_message * msg;
  int first_mech;
  output_token->value = ((void *)0);
  output_token->length = 0;
  if (ctx->negoex_step == 1 && secure_getenv("NEGOEX_NO_OPTIMISTIC_TOKEN") != ((void *)0))
    return 0;
  if ((&ctx->negoex_mechs)->tqh_first == ((void *)0)) {
    *minor = 536870931;
    return (((OM_uint32)13UL) << 16);
  }
  mech = ((&ctx->negoex_mechs)->tqh_first);
  msg = negoex_locate_exchange_message(messages, nmessages, CHALLENGE);
  if (msg != ((void *)0) && (memcmp(msg->scheme, mech->scheme, 16) == 0))
    input_token = &msg->token;
  if (mech->complete)
    return 0;
  first_mech = 1;
  while (!((&ctx->negoex_mechs)->tqh_first == ((void *)0))) {
    mech = ((&ctx->negoex_mechs)->tqh_first);
    major = gss_init_sec_context(minor, cred, &mech->mech_context, target, mech->oid, req_flags, time_req, bindings, input_token, &ctx->actual_mech, output_token, &ctx->ctx_flags, time_rec);
    if (major == 0)
      mech->complete = 1;
    if (!((major) & ((((OM_uint32)255UL) << 24) | (((OM_uint32)255UL) << 16))))
      return get_session_keys(minor, mech);
    if (first_mech) {
      first_major = major;
      first_minor = *minor;
    }
    negoex_delete_auth_mech(ctx, mech);
    first_mech = 0;
    input_token = ((gss_buffer_t)0);
  }
  if ((&ctx->negoex_mechs)->tqh_first == ((void *)0)) {
    major = first_major;
    *minor = first_minor;
  }
  return major;
}

c_fn static OM_uint32 mech_accept(OM_uint32 * minor, spnego_gss_ctx_id_t ctx, gss_cred_id_t cred, struct negoex_message * messages, size_t nmessages, gss_channel_bindings_t bindings, gss_buffer_t output_token, OM_uint32 * time_rec, gss_cred_id_t * deleg_cred) {
  OM_uint32 major;
  OM_uint32 tmpmin;
  struct negoex_auth_mech * mech;
  struct exchange_message * msg;
  ((void)(sizeof((__assert_single_arg(!ctx->initiate && !((&ctx->negoex_mechs)->tqh_first == ((void *)0)))))), __c_stmt_expr({ if (!ctx->initiate && !((&ctx->negoex_mechs)->tqh_first == ((void *)0))) { } else __assert_fail("!ctx->initiate && !K5_TAILQ_EMPTY(&ctx->negoex_mechs)", "negoex_ctx.c", 362, __PRETTY_FUNCTION__); }));
  msg = negoex_locate_exchange_message(messages, nmessages, AP_REQUEST);
  if (msg == ((void *)0)) {
    if (ctx->negoex_step == 1 || ((&ctx->negoex_mechs)->tqh_first)->complete)
      return 0;
    *minor = 536870930;
    return (((OM_uint32)9UL) << 16);
  }
  if (ctx->negoex_step == 1) {
    mech = ((&ctx->negoex_mechs)->tqh_first);
    if (!(memcmp(msg->scheme, mech->scheme, 16) == 0))
      return 0;
  } else {
    mech = negoex_locate_auth_scheme(ctx, msg->scheme);
    if (mech == ((void *)0)) {
      *minor = 536870931;
      return (((OM_uint32)13UL) << 16);
    }
    negoex_select_auth_mech(ctx, mech);
  }
  if (mech->complete)
    return 0;
  if (ctx->internal_name != ((gss_name_t)0))
    gss_release_name(&tmpmin, &ctx->internal_name);
  if (deleg_cred != ((void *)0) && *deleg_cred != ((gss_cred_id_t)0))
    gss_release_cred(&tmpmin, deleg_cred);
  major = gss_accept_sec_context(minor, &mech->mech_context, cred, &msg->token, bindings, &ctx->internal_name, &ctx->actual_mech, output_token, &ctx->ctx_flags, time_rec, deleg_cred);
  if (major == 0)
    mech->complete = 1;
  if (!((major) & ((((OM_uint32)255UL) << 24) | (((OM_uint32)255UL) << 16)))) {
    major = get_session_keys(minor, mech);
  } else
    if (ctx->negoex_step == 1) {
      major = 0;
      *minor = 0;
      gss_release_buffer(&tmpmin, output_token);
      gss_delete_sec_context(&tmpmin, &mech->mech_context, ((gss_buffer_t)0));
    }
  return major;
}

c_fn static krb5_keyusage verify_keyusage(spnego_gss_ctx_id_t ctx, int make_checksum) {
  return (ctx->initiate ^ !make_checksum) ? 25 : 23;
}

c_fn static OM_uint32 verify_checksum(OM_uint32 * minor, spnego_gss_ctx_id_t ctx, struct negoex_message * messages, size_t nmessages, gss_buffer_t input_token, int * send_alert_out) {
  krb5_error_code ret;
  struct negoex_auth_mech * mech = ((&ctx->negoex_mechs)->tqh_first);
  struct verify_message * msg;
  krb5_crypto_iov iov[3];
  krb5_keyusage usage = verify_keyusage(ctx, 0);
  krb5_boolean valid;
  *send_alert_out = 0;
  ((void)(sizeof((__assert_single_arg(mech != ((void *)0))))), __c_stmt_expr({ if (mech != ((void *)0)) { } else __assert_fail("mech != NULL", "negoex_ctx.c", 441, __PRETTY_FUNCTION__); }));
  msg = negoex_locate_verify_message(messages, nmessages);
  if (msg == ((void *)0) || !(memcmp(msg->scheme, mech->scheme, 16) == 0))
    return 0;
  if (mech->verify_key.enctype == 0) {
    *send_alert_out = 1;
    return 0;
  }
  ((void)(sizeof((__assert_single_arg(input_token != ((void *)0))))), __c_stmt_expr({ if (input_token != ((void *)0)) { } else __assert_fail("input_token != NULL", "negoex_ctx.c", 458, __PRETTY_FUNCTION__); }));
  iov[0].flags = 2;
  iov[0].data = make_data(ctx->negoex_transcript.data, ctx->negoex_transcript.len);
  iov[1].flags = 2;
  iov[1].data = make_data(input_token->value, msg->offset_in_token);
  iov[2].flags = 6;
  iov[2].data = make_data((uint8_t *)msg->cksum, msg->cksum_len);
  ret = krb5_c_verify_checksum_iov(ctx->kctx, msg->cksum_type, &mech->verify_key, usage, iov, 3, &valid);
  if (ret) {
    *minor = ret;
    return (((OM_uint32)13UL) << 16);
  }
  if (!valid || !krb5_c_is_keyed_cksum(msg->cksum_type)) {
    *minor = 536870934;
    return (((OM_uint32)6UL) << 16);
  }
  mech->verified_checksum = 1;
  return 0;
}

c_fn static OM_uint32 make_checksum(OM_uint32 * minor, spnego_gss_ctx_id_t ctx) {
  krb5_error_code ret;
  krb5_data d;
  krb5_keyusage usage = verify_keyusage(ctx, 1);
  krb5_checksum cksum;
  struct negoex_auth_mech * mech = ((&ctx->negoex_mechs)->tqh_first);
  ((void)(sizeof((__assert_single_arg(mech != ((void *)0))))), __c_stmt_expr({ if (mech != ((void *)0)) { } else __assert_fail("mech != NULL", "negoex_ctx.c", 491, __PRETTY_FUNCTION__); }));
  if (mech->key.enctype == 0) {
    if (mech->complete) {
      *minor = 536870932;
      return (((OM_uint32)16UL) << 16);
    } else {
      return 0;
    }
  }
  d = make_data(ctx->negoex_transcript.data, ctx->negoex_transcript.len);
  ret = krb5_c_make_checksum(ctx->kctx, 0, &mech->key, usage, &d, &cksum);
  if (ret) {
    *minor = ret;
    return (((OM_uint32)13UL) << 16);
  }
  negoex_add_verify_message(ctx, mech->scheme, cksum.checksum_type, cksum.contents, cksum.length);
  mech->sent_checksum = 1;
  krb5_free_checksum_contents(ctx->kctx, &cksum);
  return 0;
}

c_fn static void process_alerts(spnego_gss_ctx_id_t ctx, struct negoex_message * messages, uint32_t nmessages) {
  struct alert_message * msg;
  struct negoex_auth_mech * mech;
  msg = negoex_locate_alert_message(messages, nmessages);
  if (msg != ((void *)0) && msg->verify_no_key) {
    mech = negoex_locate_auth_scheme(ctx, msg->scheme);
    if (mech != ((void *)0)) {
      mech->sent_checksum = 0;
      krb5_free_keyblock_contents(((void *)0), &mech->key);
      krb5_free_keyblock_contents(((void *)0), &mech->verify_key);
    }
  }
}

c_fn static OM_uint32 make_output_token(OM_uint32 * minor, spnego_gss_ctx_id_t ctx, gss_buffer_t mech_output_token, int send_alert, gss_buffer_t output_token) {
  OM_uint32 major;
  struct negoex_auth_mech * mech;
  enum message_type type;
  size_t old_transcript_len = ctx->negoex_transcript.len;
  output_token->length = 0;
  output_token->value = ((void *)0);
  if (mech_output_token->length == 0 && ((&ctx->negoex_mechs)->tqh_first)->sent_checksum)
    return 0;
  if (ctx->negoex_step == 1) {
    if (ctx->initiate)
      major = emit_initiator_nego(minor, ctx);
    else
      major = emit_acceptor_nego(minor, ctx);
    if (major != 0)
      return major;
    type = ctx->initiate ? INITIATOR_META_DATA : ACCEPTOR_META_DATA;
    for ((mech) = ((&ctx->negoex_mechs)->tqh_first); (mech); (mech) = ((mech)->links.tqe_next)) {
      if (mech->metadata.length > 0) {
        negoex_add_exchange_message(ctx, type, mech->scheme, &mech->metadata);
      }
    }
  }
  mech = ((&ctx->negoex_mechs)->tqh_first);
  if (mech_output_token->length > 0) {
    type = ctx->initiate ? AP_REQUEST : CHALLENGE;
    negoex_add_exchange_message(ctx, type, mech->scheme, mech_output_token);
  }
  if (send_alert)
    negoex_add_verify_no_key_alert(ctx, mech->scheme);
  if (!mech->sent_checksum) {
    major = make_checksum(minor, ctx);
    if (major != 0)
      return major;
  }
  if (ctx->negoex_transcript.data == ((void *)0)) {
    *minor = 12;
    return (((OM_uint32)13UL) << 16);
  }
  output_token->length = ctx->negoex_transcript.len - old_transcript_len;
  output_token->value = gssalloc_malloc(output_token->length);
  if (output_token->value == ((void *)0)) {
    *minor = 12;
    return (((OM_uint32)13UL) << 16);
  }
  memcpy(output_token->value, (uint8_t *)ctx->negoex_transcript.data + old_transcript_len, output_token->length);
  return 0;
}

c_fn OM_uint32 negoex_init(OM_uint32 * minor, spnego_gss_ctx_id_t ctx, gss_cred_id_t cred, gss_name_t target_name, OM_uint32 req_flags, OM_uint32 time_req, gss_buffer_t input_token, gss_channel_bindings_t bindings, gss_buffer_t output_token, OM_uint32 * time_rec) {
  OM_uint32 major;
  OM_uint32 tmpmin;
  gss_buffer_desc mech_output_token = { 0, ((void *)0) };
  struct negoex_message * messages = ((void *)0);
  struct negoex_auth_mech * mech;
  size_t nmessages = 0;
  int send_alert = 0;
  if (ctx->negoex_step == 0 && input_token != ((gss_buffer_t)0) && input_token->length != 0)
    return (((OM_uint32)9UL) << 16);
  major = negoex_prep_context_for_negoex(minor, ctx);
  if (major != 0)
    goto cleanup;
  ctx->negoex_step++;
  if (input_token != ((gss_buffer_t)0) && input_token->length > 0) {
    major = negoex_parse_token(minor, ctx, input_token, &messages, &nmessages);
    if (major != 0)
      goto cleanup;
  }
  process_alerts(ctx, messages, nmessages);
  if (ctx->negoex_step == 1) {
    major = negoex_random(minor, ctx, ctx->negoex_conv_id, 16);
    if (major != 0)
      goto cleanup;
    query_meta_data(ctx, cred, target_name, req_flags);
  } else
    if (ctx->negoex_step == 2) {
      check_optimistic_result(ctx, messages, nmessages);
      exchange_meta_data(ctx, cred, target_name, req_flags, messages, nmessages);
      major = process_acceptor_nego(minor, ctx, messages, nmessages);
      if (major != 0)
        goto cleanup;
    }
  major = mech_init(minor, ctx, cred, target_name, req_flags, time_req, messages, nmessages, bindings, &mech_output_token, time_rec);
  if (major != 0)
    goto cleanup;
  ((void)(sizeof((__assert_single_arg(!((&ctx->negoex_mechs)->tqh_first == ((void *)0)))))), __c_stmt_expr({ if (!((&ctx->negoex_mechs)->tqh_first == ((void *)0))) { } else __assert_fail("!K5_TAILQ_EMPTY(&ctx->negoex_mechs)", "negoex_ctx.c", 671, __PRETTY_FUNCTION__); }));
  if (ctx->negoex_step == 2)
    negoex_select_auth_mech(ctx, ((&ctx->negoex_mechs)->tqh_first));
  major = verify_checksum(minor, ctx, messages, nmessages, input_token, &send_alert);
  if (major != 0)
    goto cleanup;
  if (input_token != ((gss_buffer_t)0)) {
    k5_buf_add_len(&ctx->negoex_transcript, input_token->value, input_token->length);
  }
  major = make_output_token(minor, ctx, &mech_output_token, send_alert, output_token);
  if (major != 0)
    goto cleanup;
  mech = ((&ctx->negoex_mechs)->tqh_first);
  major = (mech->complete && mech->verified_checksum) ? 0 : (1 << (0 + 0));
  cleanup:
  free(messages);
  gss_release_buffer(&tmpmin, &mech_output_token);
  negoex_prep_context_for_spnego(ctx);
  return major;
}

c_fn OM_uint32 negoex_accept(OM_uint32 * minor, spnego_gss_ctx_id_t ctx, gss_cred_id_t cred, gss_buffer_t input_token, gss_channel_bindings_t bindings, gss_buffer_t output_token, OM_uint32 * time_rec, gss_cred_id_t * deleg_cred) {
  OM_uint32 major;
  OM_uint32 tmpmin;
  gss_buffer_desc mech_output_token = { 0, ((void *)0) };
  struct negoex_message * messages = ((void *)0);
  struct negoex_auth_mech * mech;
  size_t nmessages;
  int send_alert = 0;
  if (input_token == ((gss_buffer_t)0) || input_token->length == 0) {
    major = (((OM_uint32)9UL) << 16);
    goto cleanup;
  }
  major = negoex_prep_context_for_negoex(minor, ctx);
  if (major != 0)
    goto cleanup;
  ctx->negoex_step++;
  major = negoex_parse_token(minor, ctx, input_token, &messages, &nmessages);
  if (major != 0)
    goto cleanup;
  process_alerts(ctx, messages, nmessages);
  if (ctx->negoex_step == 1) {
    major = process_initiator_nego(minor, ctx, messages, nmessages);
    if (major != 0)
      goto cleanup;
    exchange_meta_data(ctx, cred, ((gss_name_t)0), 0, messages, nmessages);
    query_meta_data(ctx, cred, ((gss_name_t)0), 0);
    if ((&ctx->negoex_mechs)->tqh_first == ((void *)0)) {
      *minor = 536870931;
      major = (((OM_uint32)13UL) << 16);
      goto cleanup;
    }
  }
  major = mech_accept(minor, ctx, cred, messages, nmessages, bindings, &mech_output_token, time_rec, deleg_cred);
  if (major != 0 && mech_output_token.length == 0)
    goto cleanup;
  if (major == 0) {
    major = verify_checksum(minor, ctx, messages, nmessages, input_token, &send_alert);
    if (major != 0)
      goto cleanup;
  }
  k5_buf_add_len(&ctx->negoex_transcript, input_token->value, input_token->length);
  major = make_output_token(minor, ctx, &mech_output_token, send_alert, output_token);
  if (major != 0)
    goto cleanup;
  mech = ((&ctx->negoex_mechs)->tqh_first);
  major = (mech->complete && mech->verified_checksum) ? 0 : (1 << (0 + 0));
  cleanup:
  free(messages);
  gss_release_buffer(&tmpmin, &mech_output_token);
  negoex_prep_context_for_spnego(ctx);
  return major;
}

c_tu_end sourceTU

end Krb5.LibGssapiSpnego.NegoexCtx
