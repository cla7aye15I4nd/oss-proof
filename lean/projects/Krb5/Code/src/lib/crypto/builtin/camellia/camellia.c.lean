import C99.DSL

set_option maxRecDepth 2000000
set_option maxHeartbeats 0

namespace Krb5.LibCryptoBuiltinCamellia.Camellia

open C99

c_tu_begin sourceTU "src/lib/crypto/builtin/camellia/camellia.c"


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

c_typedef __ssize_t ssize_t;

c_typedef __time_t time_t;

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

c_pp "extern void * calloc(size_t, size_t) __attribute__((nothrow, malloc));"
c_proto extern void * calloc(size_t __nmemb, size_t __size);

c_pp "extern void free(void *) __attribute__((nothrow));"
c_proto extern void free(void * __ptr);

c_pp "extern void abort(void) __attribute__((nothrow, cold, noreturn));"
c_proto extern void abort(void);

c_typedef __uint8_t uint8_t;

c_typedef __uint16_t uint16_t;

c_typedef __uint32_t uint32_t;

c_typedef __uint64_t uint64_t;

c_typedef uint32_t u32;

c_typedef uint8_t u8;

c_proto void k5_camellia_setup128(const unsigned char * key, u32 * subkey);

c_proto void k5_camellia_setup192(const unsigned char * key, u32 * subkey);

c_proto void k5_camellia_setup256(const unsigned char * key, u32 * subkey);

c_proto void k5_camellia_encrypt128(const u32 * subkey, u32 * io);

c_proto void k5_camellia_decrypt128(const u32 * subkey, u32 * io);

c_proto void k5_camellia_encrypt256(const u32 * subkey, u32 * io);

c_proto void k5_camellia_decrypt256(const u32 * subkey, u32 * io);

c_proto void k5_Camellia_Ekeygen(const int keyBitLength, const unsigned char * rawKey, unsigned int * keyTable);

c_proto void k5_Camellia_EncryptBlock(const int keyBitLength, const unsigned char * plaintext, const unsigned int * keyTable, unsigned char * cipherText);

c_proto void k5_Camellia_DecryptBlock(const int keyBitLength, const unsigned char * cipherText, const unsigned int * keyTable, unsigned char * plaintext);

c_typedef uint16_t cam_fret;

c_typedef struct {
  uint32_t k_sch[68];
  int keybitlen;
} camellia_ctx;

c_proto cam_fret krb5int_camellia_blk_len(unsigned int blen, camellia_ctx * cx);

c_proto cam_fret krb5int_camellia_enc_key(const unsigned char * in_key, unsigned int klen, camellia_ctx * cx);

c_proto cam_fret krb5int_camellia_enc_blk(const unsigned char * in_blk, unsigned char * out_blk, const camellia_ctx * cx);

c_proto cam_fret krb5int_camellia_dec_key(const unsigned char * in_key, unsigned int klen, camellia_ctx * cx);

c_proto cam_fret krb5int_camellia_dec_blk(const unsigned char * in_blk, unsigned char * out_blk, const camellia_ctx * cx);

c_pp "extern void __assert_fail(const char *, const char *, unsigned int, const char *) __attribute__((nothrow, cold, noreturn));"
c_proto extern void __assert_fail(const char * __assertion, const char * __file, unsigned int __line, const char * __function);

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
  ((void)(sizeof(((r == 0) ? 1 : 0))), __c_stmt_expr({ if (r == 0) { } else __assert_fail("r == 0", "../../../../include/k5-thread.h", 376, __PRETTY_FUNCTION__); }));
}

c_fn static inline void k5_mutex_unlock(k5_mutex_t * m) {
  int r = k5_os_mutex_unlock(m);
  if (r != 0) {
    fprintf(stderr, "k5_mutex_unlock: Received error %d (%s)\x0a", r, strerror(r));
  }
  ((void)(sizeof(((r == 0) ? 1 : 0))), __c_stmt_expr({ if (r == 0) { } else __assert_fail("r == 0", "../../../../include/k5-thread.h", 388, __PRETTY_FUNCTION__); }));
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

c_struct _krb5_keyblock {
  krb5_magic magic;
  krb5_enctype enctype;
  unsigned int length;
  krb5_octet * contents;
};

c_typedef struct _krb5_keyblock krb5_keyblock;

c_fwd struct krb5_key_st;

c_typedef struct krb5_key_st * krb5_key;

c_struct _krb5_crypto_iov {
  krb5_cryptotype flags;
  krb5_data data;
};

c_typedef struct _krb5_crypto_iov krb5_crypto_iov;

c_struct _krb5_authdata {
  krb5_magic magic;
  krb5_authdatatype ad_type;
  unsigned int length;
  krb5_octet * contents;
};

c_typedef struct _krb5_authdata krb5_authdata;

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

c_struct krb5_enc_provider {
  size_t block_size;
  size_t keybytes;
  size_t keylength;
  krb5_error_code (*encrypt)(krb5_key, const krb5_data *, krb5_crypto_iov *, size_t);
  krb5_error_code (*decrypt)(krb5_key, const krb5_data *, krb5_crypto_iov *, size_t);
  krb5_error_code (*cbc_mac)(krb5_key, const krb5_crypto_iov *, size_t, const krb5_data *, krb5_data *);
  krb5_error_code (*init_state)(const krb5_keyblock *, krb5_keyusage, krb5_data *);
  void (*free_state)(krb5_data *);
  void (*key_cleanup)(krb5_key);
};

c_struct krb5_hash_provider {
  char hash_name[8];
  size_t hashsize;
  size_t blocksize;
  krb5_error_code (*hash)(const krb5_crypto_iov *, size_t, krb5_data *);
};

c_fwd struct krb5_keytypes;

c_typedef unsigned int (*crypto_length_func)(const struct krb5_keytypes *, krb5_cryptotype);

c_typedef krb5_error_code (*crypt_func)(const struct krb5_keytypes *, krb5_key, krb5_keyusage, const krb5_data *, krb5_crypto_iov *, size_t);

c_typedef krb5_error_code (*str2key_func)(const struct krb5_keytypes *, const krb5_data *, const krb5_data *, const krb5_data *, krb5_keyblock *);

c_typedef krb5_error_code (*rand2key_func)(const krb5_data *, krb5_keyblock *);

c_typedef krb5_error_code (*prf_func)(const struct krb5_keytypes *, krb5_key, const krb5_data *, krb5_data *);

c_struct krb5_keytypes {
  krb5_enctype etype;
  char * name;
  char * aliases[2];
  char * out_string;
  const struct krb5_enc_provider * enc;
  const struct krb5_hash_provider * hash;
  size_t prf_length;
  crypto_length_func crypto_length;
  crypt_func encrypt;
  crypt_func decrypt;
  str2key_func str2key;
  rand2key_func rand2key;
  prf_func prf;
  krb5_cksumtype required_ctype;
  krb5_flags flags;
  unsigned int ssf;
};

c_global extern const struct krb5_keytypes krb5int_enctypes_list[];

c_global extern const int krb5int_enctypes_length;

c_fwd struct krb5_cksumtypes;

c_typedef krb5_error_code (*checksum_func)(const struct krb5_cksumtypes *, krb5_key, krb5_keyusage, const krb5_crypto_iov *, size_t, krb5_data *);

c_typedef krb5_error_code (*verify_func)(const struct krb5_cksumtypes *, krb5_key, krb5_keyusage, const krb5_crypto_iov *, size_t, const krb5_data *, krb5_boolean *);

c_struct krb5_cksumtypes {
  krb5_cksumtype ctype;
  char * name;
  char * aliases[2];
  char * out_string;
  const struct krb5_enc_provider * enc;
  const struct krb5_hash_provider * hash;
  checksum_func checksum;
  verify_func verify;
  unsigned int compute_size;
  unsigned int output_size;
  krb5_flags flags;
};

c_global extern const struct krb5_cksumtypes krb5int_cksumtypes_list[];

c_global extern const size_t krb5int_cksumtypes_length;

c_struct iov_cursor {
  const krb5_crypto_iov * iov;
  size_t iov_count;
  size_t block_size;
  krb5_boolean signing;
  size_t in_iov;
  size_t in_pos;
  size_t out_iov;
  size_t out_pos;
};

c_fn static inline const struct krb5_keytypes * find_enctype(krb5_enctype enctype) {
  int i;
  for (i = 0; i < krb5int_enctypes_length; i++) {
    if (krb5int_enctypes_list[i].etype == enctype)
      break;
  }
  if (i == krb5int_enctypes_length)
    return ((void *)0);
  return &krb5int_enctypes_list[i];
}

c_fn static inline const struct krb5_cksumtypes * find_cksumtype(krb5_cksumtype ctype) {
  size_t i;
  for (i = 0; i < krb5int_cksumtypes_length; i++) {
    if (krb5int_cksumtypes_list[i].ctype == ctype)
      break;
  }
  if (i == krb5int_cksumtypes_length)
    return ((void *)0);
  return &krb5int_cksumtypes_list[i];
}

c_fn static inline krb5_error_code verify_key(const struct krb5_cksumtypes * ctp, krb5_key key) {
  const struct krb5_keytypes * ktp;
  ktp = key ? find_enctype(key->keyblock.enctype) : ((void *)0);
  if (ctp->enc != ((void *)0) && (!ktp || ktp->enc != ctp->enc))
    return (-1765328196L);
  if (key && (!ktp || key->keyblock.length != ktp->enc->keylength))
    return (-1765328195L);
  return 0;
}

c_fn static inline krb5_error_code encrypt_block(const struct krb5_enc_provider * enc, krb5_key key, krb5_data * block) {
  krb5_crypto_iov iov;
  if (block->length != enc->block_size || enc->block_size == 1)
    return 22;
  iov.flags = 2;
  iov.data = *block;
  if (enc->cbc_mac != ((void *)0))
    return enc->cbc_mac(key, &iov, 1, ((void *)0), block);
  else
    return enc->encrypt(key, 0, &iov, 1);
}

c_fn static inline size_t iov_total_length(const krb5_crypto_iov * data, size_t num_data, krb5_boolean signing) {
  size_t i;
  size_t total = 0;
  for (i = 0; i < num_data; i++) {
    if (signing ? ((((&data[i])->flags == 1) || ((&data[i])->flags == 2 || (&data[i])->flags == 4)) || (&data[i])->flags == 3) : (((&data[i])->flags == 1) || ((&data[i])->flags == 2 || (&data[i])->flags == 4)))
      total += data[i].data.length;
  }
  return total;
}

c_fn static inline size_t iov_cursor_contig_blocks(struct iov_cursor * c) {
  return (c->iov[c->in_iov].data.length - c->in_pos) / c->block_size;
}

c_fn static inline unsigned char * iov_cursor_ptr(struct iov_cursor * c) {
  return (unsigned char *)&c->iov[c->in_iov].data.data[c->in_pos];
}

c_fn static inline void iov_cursor_advance(struct iov_cursor * c, size_t nblocks) {
  c->in_pos += nblocks * c->block_size;
  c->out_pos += nblocks * c->block_size;
}

c_global static const u32 camellia_sp1110[256] = {
  1886416896, 2189591040U, 741092352, 3974949888U, 3014898432U, 656877312, 3233857536U, 3857048832U,
  3840205824U, 2240120064U, 1465341696, 892679424, 3941263872U, 202116096, 2930683392U, 1094795520,
  589505280, 4025478912U, 1802201856, 2475922176U, 1162167552, 421075200, 2779096320U, 555819264,
  3991792896U, 235802112, 1330597632, 1313754624, 488447232, 1701143808, 2459079168U, 3183328512U,
  2256963072U, 3099113472U, 2947526400U, 2408550144U, 2088532992, 3958106880U, 522133248, 3469659648U,
  1044266496, 808464384, 3705461760U, 1600085760, 1583242752, 3318072576U, 185273088, 437918208,
  2795939328U, 3789676800U, 960051456, 3402287616U, 3587560704U, 1195853568, 1566399744, 1027423488,
  3654932736U, 16843008, 1515870720, 3604403712U, 1364283648, 1448498688, 1819044864, 1296911616,
  2341178112U, 218959104, 2593823232U, 1717986816, 4227595008U, 3435973632U, 2964369408U, 757935360,
  1953788928, 303174144, 724249344, 538976256, 4042321920U, 2981212416U, 2223277056U, 2576980224U,
  3755990784U, 1280068608, 3419130624U, 3267543552U, 875836416, 2122219008, 1987474944, 84215040,
  1835887872, 3082270464U, 2846468352U, 825307392, 3520188672U, 387389184, 67372032, 3621246720U,
  336860160, 1482184704, 976894464, 1633771776, 3739147776U, 454761216, 286331136, 471604224,
  842150400, 252645120, 2627509248U, 370546176, 1397969664, 404232192, 4076007936U, 572662272,
  4278124032U, 1145324544, 3486502656U, 2998055424U, 3284386560U, 3048584448U, 2054846976, 2442236160U,
  606348288, 134744064, 3907577856U, 2829625344U, 1616928768, 4244438016U, 1768515840, 1347440640,
  2863311360U, 3503345664U, 2694881280U, 2105376000, 2711724288U, 2307492096U, 1650614784, 2543294208U,
  1414812672, 1532713728, 505290240, 2509608192U, 3772833792U, 4294967040U, 1684300800, 3537031680U,
  269488128, 3301229568U, 0, 1212696576, 2745410304U, 4160222976U, 1970631936, 3688618752U,
  2324335104U, 50529024, 3873891840U, 3671775744U, 151587072, 1061109504, 3722304768U, 2492765184U,
  2273806080U, 1549556736, 2206434048U, 33686016, 3452816640U, 1246382592, 2425393152U, 858993408,
  1936945920, 1734829824, 4143379968U, 4092850944U, 2644352256U, 2139062016, 3217014528U, 3806519808U,
  1381126656, 2610666240U, 3638089728U, 640034304, 3368601600U, 926365440, 3334915584U, 993737472,
  2172748032U, 2526451200U, 1869573888, 1263225600, 320017152, 3200171520U, 1667457792, 774778368,
  3924420864U, 2038003968, 2812782336U, 2358021120U, 2678038272U, 1852730880, 3166485504U, 2391707136U,
  690563328, 4126536960U, 4193908992U, 3065427456U, 791621376, 4261281024U, 3031741440U, 1499027712,
  2021160960, 2560137216U, 101058048, 1785358848, 3890734848U, 1179010560, 1903259904, 3132799488U,
  3570717696U, 623191296, 2880154368U, 1111638528, 2290649088U, 2728567296U, 2374864128U, 4210752000U,
  1920102912, 117901056, 3115956480U, 1431655680, 4177065984U, 4008635904U, 2896997376U, 168430080,
  909522432, 1229539584, 707406336, 1751672832, 1010580480, 943208448, 4059164928U, 2762253312U,
  1077952512, 673720320, 3553874688U, 2071689984, 3149642496U, 3385444608U, 1128481536, 3250700544U,
  353703168, 3823362816U, 2913840384U, 4109693952U, 2004317952, 3351758592U, 2155905024U, 2661195264U
};

c_global static const u32 camellia_sp0222[256] = {
  14737632, 328965, 5789784, 14277081, 6776679, 5131854, 8487297, 13355979,
  13224393, 723723, 11447982, 6974058, 14013909, 1579032, 6118749, 8553090,
  4605510, 14671839, 14079702, 2565927, 9079434, 3289650, 4934475, 4342338,
  14408667, 1842204, 10395294, 10263708, 3815994, 13290186, 2434341, 8092539,
  855309, 7434609, 6250335, 2039583, 16316664, 14145495, 4079166, 10329501,
  8158332, 6316128, 12171705, 12500670, 12369084, 9145227, 1447446, 3421236,
  5066061, 12829635, 7500402, 9803157, 11250603, 9342606, 12237498, 8026746,
  11776947, 131586, 11842740, 11382189, 10658466, 11316396, 14211288, 10132122,
  1513239, 1710618, 3487029, 13421772, 16250871, 10066329, 6381921, 5921370,
  15263976, 2368548, 5658198, 4210752, 14803425, 6513507, 592137, 3355443,
  12566463, 10000536, 9934743, 8750469, 6842472, 16579836, 15527148, 657930,
  14342874, 7303023, 5460819, 6447714, 10724259, 3026478, 526344, 11513775,
  2631720, 11579568, 7631988, 12763842, 12434877, 3552822, 2236962, 3684408,
  6579300, 1973790, 3750201, 2894892, 10921638, 3158064, 15066597, 4473924,
  16645629, 8947848, 10461087, 6645093, 8882055, 7039851, 16053492, 2302755,
  4737096, 1052688, 13750737, 5329233, 12632256, 16382457, 13816530, 10526880,
  5592405, 10592673, 4276545, 16448250, 4408131, 1250067, 12895428, 3092271,
  11053224, 11974326, 3947580, 2829099, 12698049, 16777215, 13158600, 10855845,
  2105376, 9013641, 0, 9474192, 4671303, 15724527, 15395562, 12040119,
  1381653, 394758, 13487565, 11908533, 1184274, 8289918, 12303291, 2697513,
  986895, 12105912, 460551, 263172, 10197915, 9737364, 2171169, 6710886,
  15132390, 13553358, 15592941, 15198183, 3881787, 16711422, 8355711, 12961221,
  10790052, 3618615, 11645361, 5000268, 9539985, 7237230, 9276813, 7763574,
  197379, 2960685, 14606046, 9868950, 2500134, 8224125, 13027014, 6052956,
  13882323, 15921906, 5197647, 1644825, 4144959, 14474460, 7960953, 1907997,
  5395026, 15461355, 15987699, 7171437, 6184542, 16514043, 6908265, 11711154,
  15790320, 3223857, 789516, 13948116, 13619151, 9211020, 14869218, 7697781,
  11119017, 4868682, 5723991, 8684676, 1118481, 4539717, 1776411, 16119285,
  15000804, 921102, 7566195, 11184810, 15856113, 14540253, 5855577, 1315860,
  7105644, 9605778, 5526612, 13684944, 7895160, 7368816, 14935011, 4802889,
  8421504, 5263440, 10987431, 16185078, 7829367, 9671571, 8816262, 8618883,
  2763306, 13092807, 5987163, 15329769, 15658734, 9408399, 65793, 4013373
};

c_global static const u32 camellia_sp3033[256] = {
  939538488, 1090535745, 369104406, 1979741814, 3640711641U, 2466288531U, 1610637408, 4060148466U,
  1912631922, 3254829762U, 2868947883U, 2583730842U, 1962964341, 100664838, 1459640151, 2684395680U,
  2432733585U, 4144035831U, 3036722613U, 3372272073U, 2717950626U, 2348846220U, 3523269330U, 2415956112U,
  4127258358U, 117442311, 2801837991U, 654321447, 2382401166U, 2986390194U, 1224755529, 3724599006U,
  1124090691, 1543527516, 3607156695U, 3338717127U, 1040203326, 4110480885U, 2399178639U, 1728079719,
  520101663, 402659352, 1845522030, 2936057775U, 788541231, 3791708898U, 2231403909U, 218107149,
  1392530259, 4026593520U, 2617285788U, 1694524773, 3925928682U, 2734728099U, 2919280302U, 2650840734U,
  3959483628U, 2147516544U, 754986285, 1795189611, 2818615464U, 721431339, 905983542, 2785060518U,
  3305162181U, 2248181382U, 1291865421, 855651123, 4244700669U, 1711302246, 1476417624, 2516620950U,
  973093434, 150997257, 2499843477U, 268439568, 2013296760, 3623934168U, 1107313218, 3422604492U,
  4009816047U, 637543974, 3842041317U, 1627414881, 436214298, 1056980799, 989870907, 2181071490U,
  3053500086U, 3674266587U, 3556824276U, 2550175896U, 3892373736U, 2332068747U, 33554946, 3942706155U,
  167774730, 738208812, 486546717, 2952835248U, 1862299503, 2365623693U, 2281736328U, 234884622,
  419436825, 2264958855U, 1308642894, 184552203, 2835392937U, 201329676, 2030074233, 285217041,
  2130739071, 570434082, 3875596263U, 1493195097, 3774931425U, 3657489114U, 1023425853, 3355494600U,
  301994514, 67109892, 1946186868, 1409307732, 805318704, 2113961598, 3019945140U, 671098920,
  1426085205, 1744857192, 1342197840, 3187719870U, 3489714384U, 3288384708U, 822096177, 3405827019U,
  704653866, 2902502829U, 251662095, 3389049546U, 1879076976, 4278255615U, 838873650, 1761634665,
  134219784, 1644192354, 0, 603989028, 3506491857U, 4211145723U, 3120609978U, 3976261101U,
  1157645637, 2164294017U, 1929409395, 1828744557, 2214626436U, 2667618207U, 3993038574U, 1241533002,
  3271607235U, 771763758, 3238052289U, 16777473, 3858818790U, 620766501, 1207978056, 2566953369U,
  3103832505U, 3003167667U, 2063629179, 4177590777U, 3456159438U, 3204497343U, 3741376479U, 1895854449,
  687876393, 3439381965U, 1811967084, 318771987, 1677747300, 2600508315U, 1660969827, 2634063261U,
  3221274816U, 1258310475, 3070277559U, 2768283045U, 2298513801U, 1593859935, 2969612721U, 385881879,
  4093703412U, 3154164924U, 3540046803U, 1174423110, 3472936911U, 922761015, 1577082462, 1191200583,
  2483066004U, 4194368250U, 4227923196U, 1526750043, 2533398423U, 4261478142U, 1509972570, 2885725356U,
  1006648380, 1275087948, 50332419, 889206069, 4076925939U, 587211555, 3087055032U, 1560304989,
  1778412138, 2449511058U, 3573601749U, 553656609, 1140868164, 1358975313, 3321939654U, 2097184125,
  956315961, 2197848963U, 3691044060U, 2852170410U, 2080406652, 1996519287, 1442862678, 83887365,
  452991771, 2751505572U, 352326933, 872428596, 503324190, 469769244, 4160813304U, 1375752786,
  536879136, 335549460, 3909151209U, 3170942397U, 3707821533U, 3825263844U, 2701173153U, 3758153952U,
  2315291274U, 4043370993U, 3590379222U, 2046851706, 3137387451U, 3808486371U, 1073758272, 1325420367
};

c_global static const u32 camellia_sp4404[256] = {
  1886388336, 741081132, 3014852787U, 3233808576U, 3840147684U, 1465319511, 3941204202U, 2930639022U,
  589496355, 1802174571, 1162149957, 2779054245U, 3991732461U, 1330577487, 488439837, 2459041938U,
  2256928902U, 2947481775U, 2088501372, 522125343, 1044250686, 3705405660U, 1583218782, 185270283,
  2795896998U, 960036921, 3587506389U, 1566376029, 3654877401U, 1515847770, 1364262993, 1819017324,
  2341142667U, 2593783962U, 4227531003U, 2964324528U, 1953759348, 724238379, 4042260720U, 2223243396U,
  3755933919U, 3419078859U, 875823156, 1987444854, 1835860077, 2846425257U, 3520135377U, 67371012,
  336855060, 976879674, 3739091166U, 286326801, 842137650, 2627469468U, 1397948499, 4075946226U,
  4278059262U, 3486449871U, 3284336835U, 2054815866, 606339108, 3907518696U, 1616904288, 1768489065,
  2863268010U, 2694840480U, 2711683233U, 1650589794, 1414791252, 505282590, 3772776672U, 1684275300,
  269484048, 0, 2745368739U, 1970602101, 2324299914U, 3873833190U, 151584777, 3722248413U,
  2273771655U, 2206400643U, 3452764365U, 2425356432U, 1936916595, 4143317238U, 2644312221U, 3216965823U,
  1381105746, 3638034648U, 3368550600U, 3334865094U, 2172715137U, 1869545583, 320012307, 1667432547,
  3924361449U, 2812739751U, 2677997727U, 3166437564U, 690552873, 4193845497U, 791609391, 3031695540U,
  2021130360, 101056518, 3890675943U, 1903231089, 3570663636U, 2880110763U, 2290614408U, 2374828173U,
  1920073842, 3115909305U, 4177002744U, 2896953516U, 909508662, 707395626, 1010565180, 4059103473U,
  1077936192, 3553820883U, 3149594811U, 1128464451, 353697813, 2913796269U, 2004287607, 2155872384U,
  2189557890U, 3974889708U, 656867367, 3856990437U, 2240086149U, 892665909, 202113036, 1094778945,
  4025417967U, 2475884691U, 421068825, 555810849, 235798542, 1313734734, 1701118053, 3183280317U,
  3099066552U, 2408513679U, 3958046955U, 3469607118U, 808452144, 1600061535, 3318022341U, 437911578,
  3789619425U, 3402236106U, 1195835463, 1027407933, 16842753, 3604349142U, 1448476758, 1296891981,
  218955789, 1717960806, 3435921612U, 757923885, 303169554, 538968096, 2981167281U, 2576941209U,
  1280049228, 3267494082U, 2122186878, 84213765, 3082223799U, 825294897, 387383319, 3621191895U,
  1482162264, 1633747041, 454754331, 471597084, 252641295, 370540566, 404226072, 572653602,
  1145307204, 2998010034U, 3048538293U, 2442199185U, 134742024, 2829582504U, 4244373756U, 1347420240,
  3503292624U, 2105344125, 2307457161U, 2543255703U, 1532690523, 2509570197U, 4294902015U, 3536978130U,
  3301179588U, 1212678216, 4160159991U, 3688562907U, 50528259, 3671720154U, 1061093439, 2492727444U,
  1549533276, 33685506, 1246363722, 858980403, 1734803559, 4092788979U, 2139029631, 3806462178U,
  2610626715U, 640024614, 926351415, 993722427, 2526412950U, 1263206475, 3200123070U, 774766638,
  2037973113, 2357985420U, 1852702830, 2391670926U, 4126474485U, 3065381046U, 4261216509U, 1499005017,
  2560098456U, 1785331818, 1178992710, 3132752058U, 623181861, 1111621698, 2728525986U, 4210688250U,
  117899271, 1431634005, 4008575214U, 168427530, 1229520969, 1751646312, 943194168, 2762211492U,
  673710120, 2071658619, 3385393353U, 3250651329U, 3823304931U, 4109631732U, 3351707847U, 2661154974U
};

c_fn void k5_camellia_setup128(const unsigned char * key, u32 * subkey) {
  u32 kll;
  u32 klr;
  u32 krl;
  u32 krr;
  u32 il;
  u32 ir;
  u32 t0;
  u32 t1;
  u32 w0;
  u32 w1;
  u32 kw4l;
  u32 kw4r;
  u32 dw;
  u32 tl;
  u32 tr;
  u32 subL[26];
  u32 subR[26];
  kll = (((u32)(key)[0] << 24) ^ ((u32)(key)[1] << 16) ^ ((u32)(key)[2] << 8) ^ ((u32)(key)[3]));
  klr = (((u32)(key + 4)[0] << 24) ^ ((u32)(key + 4)[1] << 16) ^ ((u32)(key + 4)[2] << 8) ^ ((u32)(key + 4)[3]));
  krl = (((u32)(key + 8)[0] << 24) ^ ((u32)(key + 8)[1] << 16) ^ ((u32)(key + 8)[2] << 8) ^ ((u32)(key + 8)[3]));
  krr = (((u32)(key + 12)[0] << 24) ^ ((u32)(key + 12)[1] << 16) ^ ((u32)(key + 12)[2] << 8) ^ ((u32)(key + 12)[3]));
  subL[(0)] = kll;
  subR[(0)] = klr;
  subL[(1)] = krl;
  subR[(1)] = krr;
  do {
    w0 = kll;
    kll = (kll << 15) + (klr >> (32 - 15));
    klr = (klr << 15) + (krl >> (32 - 15));
    krl = (krl << 15) + (krr >> (32 - 15));
    krr = (krr << 15) + (w0 >> (32 - 15));
  } while (0);
  subL[(4)] = kll;
  subR[(4)] = klr;
  subL[(5)] = krl;
  subR[(5)] = krr;
  do {
    w0 = kll;
    kll = (kll << 30) + (klr >> (32 - 30));
    klr = (klr << 30) + (krl >> (32 - 30));
    krl = (krl << 30) + (krr >> (32 - 30));
    krr = (krr << 30) + (w0 >> (32 - 30));
  } while (0);
  subL[(10)] = kll;
  subR[(10)] = klr;
  subL[(11)] = krl;
  subR[(11)] = krr;
  do {
    w0 = kll;
    kll = (kll << 15) + (klr >> (32 - 15));
    klr = (klr << 15) + (krl >> (32 - 15));
    krl = (krl << 15) + (krr >> (32 - 15));
    krr = (krr << 15) + (w0 >> (32 - 15));
  } while (0);
  subL[(13)] = krl;
  subR[(13)] = krr;
  do {
    w0 = kll;
    kll = (kll << 17) + (klr >> (32 - 17));
    klr = (klr << 17) + (krl >> (32 - 17));
    krl = (krl << 17) + (krr >> (32 - 17));
    krr = (krr << 17) + (w0 >> (32 - 17));
  } while (0);
  subL[(16)] = kll;
  subR[(16)] = klr;
  subL[(17)] = krl;
  subR[(17)] = krr;
  do {
    w0 = kll;
    kll = (kll << 17) + (klr >> (32 - 17));
    klr = (klr << 17) + (krl >> (32 - 17));
    krl = (krl << 17) + (krr >> (32 - 17));
    krr = (krr << 17) + (w0 >> (32 - 17));
  } while (0);
  subL[(18)] = kll;
  subR[(18)] = klr;
  subL[(19)] = krl;
  subR[(19)] = krr;
  do {
    w0 = kll;
    kll = (kll << 17) + (klr >> (32 - 17));
    klr = (klr << 17) + (krl >> (32 - 17));
    krl = (krl << 17) + (krr >> (32 - 17));
    krr = (krr << 17) + (w0 >> (32 - 17));
  } while (0);
  subL[(22)] = kll;
  subR[(22)] = klr;
  subL[(23)] = krl;
  subR[(23)] = krr;
  kll = subL[(0)];
  klr = subR[(0)];
  krl = subL[(1)];
  krr = subR[(1)];
  do {
    il = kll ^ (2694735487L);
    ir = klr ^ (1003262091L);
    t0 = il >> 16;
    t1 = ir >> 16;
    w0 = (camellia_sp1110[(ir & 255)]) ^ (camellia_sp0222[((t1 >> 8) & 255)]) ^ (camellia_sp3033[(t1 & 255)]) ^ (camellia_sp4404[((ir >> 8) & 255)]);
    w1 = (camellia_sp1110[((t0 >> 8) & 255)]) ^ (camellia_sp0222[(t0 & 255)]) ^ (camellia_sp3033[((il >> 8) & 255)]) ^ (camellia_sp4404[(il & 255)]);
    w0 ^= w1;
    w1 = (((w1) >> 8) + ((w1) << 24));
    w1 ^= w0;
  } while (0);
  krl ^= w0;
  krr ^= w1;
  do {
    il = krl ^ (3061508184L);
    ir = krr ^ (1286239154L);
    t0 = il >> 16;
    t1 = ir >> 16;
    kll = (camellia_sp1110[(ir & 255)]) ^ (camellia_sp0222[((t1 >> 8) & 255)]) ^ (camellia_sp3033[(t1 & 255)]) ^ (camellia_sp4404[((ir >> 8) & 255)]);
    klr = (camellia_sp1110[((t0 >> 8) & 255)]) ^ (camellia_sp0222[(t0 & 255)]) ^ (camellia_sp3033[((il >> 8) & 255)]) ^ (camellia_sp4404[(il & 255)]);
    kll ^= klr;
    klr = (((klr) >> 8) + ((klr) << 24));
    klr ^= kll;
  } while (0);
  do {
    il = kll ^ (3337565999L);
    ir = klr ^ (3914302142L);
    t0 = il >> 16;
    t1 = ir >> 16;
    krl = (camellia_sp1110[(ir & 255)]) ^ (camellia_sp0222[((t1 >> 8) & 255)]) ^ (camellia_sp3033[(t1 & 255)]) ^ (camellia_sp4404[((ir >> 8) & 255)]);
    krr = (camellia_sp1110[((t0 >> 8) & 255)]) ^ (camellia_sp0222[(t0 & 255)]) ^ (camellia_sp3033[((il >> 8) & 255)]) ^ (camellia_sp4404[(il & 255)]);
    krl ^= krr;
    krr = (((krr) >> 8) + ((krr) << 24));
    krr ^= krl;
  } while (0);
  krl ^= w0;
  krr ^= w1;
  do {
    il = krl ^ (1426019237L);
    ir = krr ^ (4057165596L);
    t0 = il >> 16;
    t1 = ir >> 16;
    w0 = (camellia_sp1110[(ir & 255)]) ^ (camellia_sp0222[((t1 >> 8) & 255)]) ^ (camellia_sp3033[(t1 & 255)]) ^ (camellia_sp4404[((ir >> 8) & 255)]);
    w1 = (camellia_sp1110[((t0 >> 8) & 255)]) ^ (camellia_sp0222[(t0 & 255)]) ^ (camellia_sp3033[((il >> 8) & 255)]) ^ (camellia_sp4404[(il & 255)]);
    w0 ^= w1;
    w1 = (((w1) >> 8) + ((w1) << 24));
    w1 ^= w0;
  } while (0);
  kll ^= w0;
  klr ^= w1;
  subL[(2)] = kll;
  subR[(2)] = klr;
  subL[(3)] = krl;
  subR[(3)] = krr;
  do {
    w0 = kll;
    kll = (kll << 15) + (klr >> (32 - 15));
    klr = (klr << 15) + (krl >> (32 - 15));
    krl = (krl << 15) + (krr >> (32 - 15));
    krr = (krr << 15) + (w0 >> (32 - 15));
  } while (0);
  subL[(6)] = kll;
  subR[(6)] = klr;
  subL[(7)] = krl;
  subR[(7)] = krr;
  do {
    w0 = kll;
    kll = (kll << 15) + (klr >> (32 - 15));
    klr = (klr << 15) + (krl >> (32 - 15));
    krl = (krl << 15) + (krr >> (32 - 15));
    krr = (krr << 15) + (w0 >> (32 - 15));
  } while (0);
  subL[(8)] = kll;
  subR[(8)] = klr;
  subL[(9)] = krl;
  subR[(9)] = krr;
  do {
    w0 = kll;
    kll = (kll << 15) + (klr >> (32 - 15));
    klr = (klr << 15) + (krl >> (32 - 15));
    krl = (krl << 15) + (krr >> (32 - 15));
    krr = (krr << 15) + (w0 >> (32 - 15));
  } while (0);
  subL[(12)] = kll;
  subR[(12)] = klr;
  do {
    w0 = kll;
    kll = (kll << 15) + (klr >> (32 - 15));
    klr = (klr << 15) + (krl >> (32 - 15));
    krl = (krl << 15) + (krr >> (32 - 15));
    krr = (krr << 15) + (w0 >> (32 - 15));
  } while (0);
  subL[(14)] = kll;
  subR[(14)] = klr;
  subL[(15)] = krl;
  subR[(15)] = krr;
  do {
    w0 = kll;
    w1 = klr;
    kll = (klr << (34 - 32)) + (krl >> (64 - 34));
    klr = (krl << (34 - 32)) + (krr >> (64 - 34));
    krl = (krr << (34 - 32)) + (w0 >> (64 - 34));
    krr = (w0 << (34 - 32)) + (w1 >> (64 - 34));
  } while (0);
  subL[(20)] = kll;
  subR[(20)] = klr;
  subL[(21)] = krl;
  subR[(21)] = krr;
  do {
    w0 = kll;
    kll = (kll << 17) + (klr >> (32 - 17));
    klr = (klr << 17) + (krl >> (32 - 17));
    krl = (krl << 17) + (krr >> (32 - 17));
    krr = (krr << 17) + (w0 >> (32 - 17));
  } while (0);
  subL[(24)] = kll;
  subR[(24)] = klr;
  subL[(25)] = krl;
  subR[(25)] = krr;
  subL[(3)] ^= subL[(1)];
  subR[(3)] ^= subR[(1)];
  subL[(5)] ^= subL[(1)];
  subR[(5)] ^= subR[(1)];
  subL[(7)] ^= subL[(1)];
  subR[(7)] ^= subR[(1)];
  subL[(1)] ^= subR[(1)] & ~subR[(9)];
  dw = subL[(1)] & subL[(9)], subR[(1)] ^= (((dw) << 1) + ((dw) >> 31));
  subL[(11)] ^= subL[(1)];
  subR[(11)] ^= subR[(1)];
  subL[(13)] ^= subL[(1)];
  subR[(13)] ^= subR[(1)];
  subL[(15)] ^= subL[(1)];
  subR[(15)] ^= subR[(1)];
  subL[(1)] ^= subR[(1)] & ~subR[(17)];
  dw = subL[(1)] & subL[(17)], subR[(1)] ^= (((dw) << 1) + ((dw) >> 31));
  subL[(19)] ^= subL[(1)];
  subR[(19)] ^= subR[(1)];
  subL[(21)] ^= subL[(1)];
  subR[(21)] ^= subR[(1)];
  subL[(23)] ^= subL[(1)];
  subR[(23)] ^= subR[(1)];
  subL[(24)] ^= subL[(1)];
  subR[(24)] ^= subR[(1)];
  kw4l = subL[(25)];
  kw4r = subR[(25)];
  subL[(22)] ^= kw4l;
  subR[(22)] ^= kw4r;
  subL[(20)] ^= kw4l;
  subR[(20)] ^= kw4r;
  subL[(18)] ^= kw4l;
  subR[(18)] ^= kw4r;
  kw4l ^= kw4r & ~subR[(16)];
  dw = kw4l & subL[(16)], kw4r ^= (((dw) << 1) + ((dw) >> 31));
  subL[(14)] ^= kw4l;
  subR[(14)] ^= kw4r;
  subL[(12)] ^= kw4l;
  subR[(12)] ^= kw4r;
  subL[(10)] ^= kw4l;
  subR[(10)] ^= kw4r;
  kw4l ^= kw4r & ~subR[(8)];
  dw = kw4l & subL[(8)], kw4r ^= (((dw) << 1) + ((dw) >> 31));
  subL[(6)] ^= kw4l;
  subR[(6)] ^= kw4r;
  subL[(4)] ^= kw4l;
  subR[(4)] ^= kw4r;
  subL[(2)] ^= kw4l;
  subR[(2)] ^= kw4r;
  subL[(0)] ^= kw4l;
  subR[(0)] ^= kw4r;
  (subkey[(0) * 2]) = subL[(0)] ^ subL[(2)];
  (subkey[(0) * 2 + 1]) = subR[(0)] ^ subR[(2)];
  (subkey[(2) * 2]) = subL[(3)];
  (subkey[(2) * 2 + 1]) = subR[(3)];
  (subkey[(3) * 2]) = subL[(2)] ^ subL[(4)];
  (subkey[(3) * 2 + 1]) = subR[(2)] ^ subR[(4)];
  (subkey[(4) * 2]) = subL[(3)] ^ subL[(5)];
  (subkey[(4) * 2 + 1]) = subR[(3)] ^ subR[(5)];
  (subkey[(5) * 2]) = subL[(4)] ^ subL[(6)];
  (subkey[(5) * 2 + 1]) = subR[(4)] ^ subR[(6)];
  (subkey[(6) * 2]) = subL[(5)] ^ subL[(7)];
  (subkey[(6) * 2 + 1]) = subR[(5)] ^ subR[(7)];
  tl = subL[(10)] ^ (subR[(10)] & ~subR[(8)]);
  dw = tl & subL[(8)], tr = subR[(10)] ^ (((dw) << 1) + ((dw) >> 31));
  (subkey[(7) * 2]) = subL[(6)] ^ tl;
  (subkey[(7) * 2 + 1]) = subR[(6)] ^ tr;
  (subkey[(8) * 2]) = subL[(8)];
  (subkey[(8) * 2 + 1]) = subR[(8)];
  (subkey[(9) * 2]) = subL[(9)];
  (subkey[(9) * 2 + 1]) = subR[(9)];
  tl = subL[(7)] ^ (subR[(7)] & ~subR[(9)]);
  dw = tl & subL[(9)], tr = subR[(7)] ^ (((dw) << 1) + ((dw) >> 31));
  (subkey[(10) * 2]) = tl ^ subL[(11)];
  (subkey[(10) * 2 + 1]) = tr ^ subR[(11)];
  (subkey[(11) * 2]) = subL[(10)] ^ subL[(12)];
  (subkey[(11) * 2 + 1]) = subR[(10)] ^ subR[(12)];
  (subkey[(12) * 2]) = subL[(11)] ^ subL[(13)];
  (subkey[(12) * 2 + 1]) = subR[(11)] ^ subR[(13)];
  (subkey[(13) * 2]) = subL[(12)] ^ subL[(14)];
  (subkey[(13) * 2 + 1]) = subR[(12)] ^ subR[(14)];
  (subkey[(14) * 2]) = subL[(13)] ^ subL[(15)];
  (subkey[(14) * 2 + 1]) = subR[(13)] ^ subR[(15)];
  tl = subL[(18)] ^ (subR[(18)] & ~subR[(16)]);
  dw = tl & subL[(16)], tr = subR[(18)] ^ (((dw) << 1) + ((dw) >> 31));
  (subkey[(15) * 2]) = subL[(14)] ^ tl;
  (subkey[(15) * 2 + 1]) = subR[(14)] ^ tr;
  (subkey[(16) * 2]) = subL[(16)];
  (subkey[(16) * 2 + 1]) = subR[(16)];
  (subkey[(17) * 2]) = subL[(17)];
  (subkey[(17) * 2 + 1]) = subR[(17)];
  tl = subL[(15)] ^ (subR[(15)] & ~subR[(17)]);
  dw = tl & subL[(17)], tr = subR[(15)] ^ (((dw) << 1) + ((dw) >> 31));
  (subkey[(18) * 2]) = tl ^ subL[(19)];
  (subkey[(18) * 2 + 1]) = tr ^ subR[(19)];
  (subkey[(19) * 2]) = subL[(18)] ^ subL[(20)];
  (subkey[(19) * 2 + 1]) = subR[(18)] ^ subR[(20)];
  (subkey[(20) * 2]) = subL[(19)] ^ subL[(21)];
  (subkey[(20) * 2 + 1]) = subR[(19)] ^ subR[(21)];
  (subkey[(21) * 2]) = subL[(20)] ^ subL[(22)];
  (subkey[(21) * 2 + 1]) = subR[(20)] ^ subR[(22)];
  (subkey[(22) * 2]) = subL[(21)] ^ subL[(23)];
  (subkey[(22) * 2 + 1]) = subR[(21)] ^ subR[(23)];
  (subkey[(23) * 2]) = subL[(22)];
  (subkey[(23) * 2 + 1]) = subR[(22)];
  (subkey[(24) * 2]) = subL[(24)] ^ subL[(23)];
  (subkey[(24) * 2 + 1]) = subR[(24)] ^ subR[(23)];
  dw = (subkey[(2) * 2]) ^ (subkey[(2) * 2 + 1]), dw = (((dw) << 8) + ((dw) >> 24));
  (subkey[(2) * 2 + 1]) = (subkey[(2) * 2]) ^ dw, (subkey[(2) * 2]) = dw;
  dw = (subkey[(3) * 2]) ^ (subkey[(3) * 2 + 1]), dw = (((dw) << 8) + ((dw) >> 24));
  (subkey[(3) * 2 + 1]) = (subkey[(3) * 2]) ^ dw, (subkey[(3) * 2]) = dw;
  dw = (subkey[(4) * 2]) ^ (subkey[(4) * 2 + 1]), dw = (((dw) << 8) + ((dw) >> 24));
  (subkey[(4) * 2 + 1]) = (subkey[(4) * 2]) ^ dw, (subkey[(4) * 2]) = dw;
  dw = (subkey[(5) * 2]) ^ (subkey[(5) * 2 + 1]), dw = (((dw) << 8) + ((dw) >> 24));
  (subkey[(5) * 2 + 1]) = (subkey[(5) * 2]) ^ dw, (subkey[(5) * 2]) = dw;
  dw = (subkey[(6) * 2]) ^ (subkey[(6) * 2 + 1]), dw = (((dw) << 8) + ((dw) >> 24));
  (subkey[(6) * 2 + 1]) = (subkey[(6) * 2]) ^ dw, (subkey[(6) * 2]) = dw;
  dw = (subkey[(7) * 2]) ^ (subkey[(7) * 2 + 1]), dw = (((dw) << 8) + ((dw) >> 24));
  (subkey[(7) * 2 + 1]) = (subkey[(7) * 2]) ^ dw, (subkey[(7) * 2]) = dw;
  dw = (subkey[(10) * 2]) ^ (subkey[(10) * 2 + 1]), dw = (((dw) << 8) + ((dw) >> 24));
  (subkey[(10) * 2 + 1]) = (subkey[(10) * 2]) ^ dw, (subkey[(10) * 2]) = dw;
  dw = (subkey[(11) * 2]) ^ (subkey[(11) * 2 + 1]), dw = (((dw) << 8) + ((dw) >> 24));
  (subkey[(11) * 2 + 1]) = (subkey[(11) * 2]) ^ dw, (subkey[(11) * 2]) = dw;
  dw = (subkey[(12) * 2]) ^ (subkey[(12) * 2 + 1]), dw = (((dw) << 8) + ((dw) >> 24));
  (subkey[(12) * 2 + 1]) = (subkey[(12) * 2]) ^ dw, (subkey[(12) * 2]) = dw;
  dw = (subkey[(13) * 2]) ^ (subkey[(13) * 2 + 1]), dw = (((dw) << 8) + ((dw) >> 24));
  (subkey[(13) * 2 + 1]) = (subkey[(13) * 2]) ^ dw, (subkey[(13) * 2]) = dw;
  dw = (subkey[(14) * 2]) ^ (subkey[(14) * 2 + 1]), dw = (((dw) << 8) + ((dw) >> 24));
  (subkey[(14) * 2 + 1]) = (subkey[(14) * 2]) ^ dw, (subkey[(14) * 2]) = dw;
  dw = (subkey[(15) * 2]) ^ (subkey[(15) * 2 + 1]), dw = (((dw) << 8) + ((dw) >> 24));
  (subkey[(15) * 2 + 1]) = (subkey[(15) * 2]) ^ dw, (subkey[(15) * 2]) = dw;
  dw = (subkey[(18) * 2]) ^ (subkey[(18) * 2 + 1]), dw = (((dw) << 8) + ((dw) >> 24));
  (subkey[(18) * 2 + 1]) = (subkey[(18) * 2]) ^ dw, (subkey[(18) * 2]) = dw;
  dw = (subkey[(19) * 2]) ^ (subkey[(19) * 2 + 1]), dw = (((dw) << 8) + ((dw) >> 24));
  (subkey[(19) * 2 + 1]) = (subkey[(19) * 2]) ^ dw, (subkey[(19) * 2]) = dw;
  dw = (subkey[(20) * 2]) ^ (subkey[(20) * 2 + 1]), dw = (((dw) << 8) + ((dw) >> 24));
  (subkey[(20) * 2 + 1]) = (subkey[(20) * 2]) ^ dw, (subkey[(20) * 2]) = dw;
  dw = (subkey[(21) * 2]) ^ (subkey[(21) * 2 + 1]), dw = (((dw) << 8) + ((dw) >> 24));
  (subkey[(21) * 2 + 1]) = (subkey[(21) * 2]) ^ dw, (subkey[(21) * 2]) = dw;
  dw = (subkey[(22) * 2]) ^ (subkey[(22) * 2 + 1]), dw = (((dw) << 8) + ((dw) >> 24));
  (subkey[(22) * 2 + 1]) = (subkey[(22) * 2]) ^ dw, (subkey[(22) * 2]) = dw;
  dw = (subkey[(23) * 2]) ^ (subkey[(23) * 2 + 1]), dw = (((dw) << 8) + ((dw) >> 24));
  (subkey[(23) * 2 + 1]) = (subkey[(23) * 2]) ^ dw, (subkey[(23) * 2]) = dw;
  return;
}

c_fn void k5_camellia_setup256(const unsigned char * key, u32 * subkey) {
  u32 kll;
  u32 klr;
  u32 krl;
  u32 krr;
  u32 krll;
  u32 krlr;
  u32 krrl;
  u32 krrr;
  u32 il;
  u32 ir;
  u32 t0;
  u32 t1;
  u32 w0;
  u32 w1;
  u32 kw4l;
  u32 kw4r;
  u32 dw;
  u32 tl;
  u32 tr;
  u32 subL[34];
  u32 subR[34];
  kll = (((u32)(key)[0] << 24) ^ ((u32)(key)[1] << 16) ^ ((u32)(key)[2] << 8) ^ ((u32)(key)[3]));
  klr = (((u32)(key + 4)[0] << 24) ^ ((u32)(key + 4)[1] << 16) ^ ((u32)(key + 4)[2] << 8) ^ ((u32)(key + 4)[3]));
  krl = (((u32)(key + 8)[0] << 24) ^ ((u32)(key + 8)[1] << 16) ^ ((u32)(key + 8)[2] << 8) ^ ((u32)(key + 8)[3]));
  krr = (((u32)(key + 12)[0] << 24) ^ ((u32)(key + 12)[1] << 16) ^ ((u32)(key + 12)[2] << 8) ^ ((u32)(key + 12)[3]));
  krll = (((u32)(key + 16)[0] << 24) ^ ((u32)(key + 16)[1] << 16) ^ ((u32)(key + 16)[2] << 8) ^ ((u32)(key + 16)[3]));
  krlr = (((u32)(key + 20)[0] << 24) ^ ((u32)(key + 20)[1] << 16) ^ ((u32)(key + 20)[2] << 8) ^ ((u32)(key + 20)[3]));
  krrl = (((u32)(key + 24)[0] << 24) ^ ((u32)(key + 24)[1] << 16) ^ ((u32)(key + 24)[2] << 8) ^ ((u32)(key + 24)[3]));
  krrr = (((u32)(key + 28)[0] << 24) ^ ((u32)(key + 28)[1] << 16) ^ ((u32)(key + 28)[2] << 8) ^ ((u32)(key + 28)[3]));
  subL[(0)] = kll;
  subR[(0)] = klr;
  subL[(1)] = krl;
  subR[(1)] = krr;
  do {
    w0 = kll;
    w1 = klr;
    kll = (klr << (45 - 32)) + (krl >> (64 - 45));
    klr = (krl << (45 - 32)) + (krr >> (64 - 45));
    krl = (krr << (45 - 32)) + (w0 >> (64 - 45));
    krr = (w0 << (45 - 32)) + (w1 >> (64 - 45));
  } while (0);
  subL[(12)] = kll;
  subR[(12)] = klr;
  subL[(13)] = krl;
  subR[(13)] = krr;
  do {
    w0 = kll;
    kll = (kll << 15) + (klr >> (32 - 15));
    klr = (klr << 15) + (krl >> (32 - 15));
    krl = (krl << 15) + (krr >> (32 - 15));
    krr = (krr << 15) + (w0 >> (32 - 15));
  } while (0);
  subL[(16)] = kll;
  subR[(16)] = klr;
  subL[(17)] = krl;
  subR[(17)] = krr;
  do {
    w0 = kll;
    kll = (kll << 17) + (klr >> (32 - 17));
    klr = (klr << 17) + (krl >> (32 - 17));
    krl = (krl << 17) + (krr >> (32 - 17));
    krr = (krr << 17) + (w0 >> (32 - 17));
  } while (0);
  subL[(22)] = kll;
  subR[(22)] = klr;
  subL[(23)] = krl;
  subR[(23)] = krr;
  do {
    w0 = kll;
    w1 = klr;
    kll = (klr << (34 - 32)) + (krl >> (64 - 34));
    klr = (krl << (34 - 32)) + (krr >> (64 - 34));
    krl = (krr << (34 - 32)) + (w0 >> (64 - 34));
    krr = (w0 << (34 - 32)) + (w1 >> (64 - 34));
  } while (0);
  subL[(30)] = kll;
  subR[(30)] = klr;
  subL[(31)] = krl;
  subR[(31)] = krr;
  do {
    w0 = krll;
    krll = (krll << 15) + (krlr >> (32 - 15));
    krlr = (krlr << 15) + (krrl >> (32 - 15));
    krrl = (krrl << 15) + (krrr >> (32 - 15));
    krrr = (krrr << 15) + (w0 >> (32 - 15));
  } while (0);
  subL[(4)] = krll;
  subR[(4)] = krlr;
  subL[(5)] = krrl;
  subR[(5)] = krrr;
  do {
    w0 = krll;
    krll = (krll << 15) + (krlr >> (32 - 15));
    krlr = (krlr << 15) + (krrl >> (32 - 15));
    krrl = (krrl << 15) + (krrr >> (32 - 15));
    krrr = (krrr << 15) + (w0 >> (32 - 15));
  } while (0);
  subL[(8)] = krll;
  subR[(8)] = krlr;
  subL[(9)] = krrl;
  subR[(9)] = krrr;
  do {
    w0 = krll;
    krll = (krll << 30) + (krlr >> (32 - 30));
    krlr = (krlr << 30) + (krrl >> (32 - 30));
    krrl = (krrl << 30) + (krrr >> (32 - 30));
    krrr = (krrr << 30) + (w0 >> (32 - 30));
  } while (0);
  subL[(18)] = krll;
  subR[(18)] = krlr;
  subL[(19)] = krrl;
  subR[(19)] = krrr;
  do {
    w0 = krll;
    w1 = krlr;
    krll = (krlr << (34 - 32)) + (krrl >> (64 - 34));
    krlr = (krrl << (34 - 32)) + (krrr >> (64 - 34));
    krrl = (krrr << (34 - 32)) + (w0 >> (64 - 34));
    krrr = (w0 << (34 - 32)) + (w1 >> (64 - 34));
  } while (0);
  subL[(26)] = krll;
  subR[(26)] = krlr;
  subL[(27)] = krrl;
  subR[(27)] = krrr;
  do {
    w0 = krll;
    w1 = krlr;
    krll = (krlr << (34 - 32)) + (krrl >> (64 - 34));
    krlr = (krrl << (34 - 32)) + (krrr >> (64 - 34));
    krrl = (krrr << (34 - 32)) + (w0 >> (64 - 34));
    krrr = (w0 << (34 - 32)) + (w1 >> (64 - 34));
  } while (0);
  kll = subL[(0)] ^ krll;
  klr = subR[(0)] ^ krlr;
  krl = subL[(1)] ^ krrl;
  krr = subR[(1)] ^ krrr;
  do {
    il = kll ^ (2694735487L);
    ir = klr ^ (1003262091L);
    t0 = il >> 16;
    t1 = ir >> 16;
    w0 = (camellia_sp1110[(ir & 255)]) ^ (camellia_sp0222[((t1 >> 8) & 255)]) ^ (camellia_sp3033[(t1 & 255)]) ^ (camellia_sp4404[((ir >> 8) & 255)]);
    w1 = (camellia_sp1110[((t0 >> 8) & 255)]) ^ (camellia_sp0222[(t0 & 255)]) ^ (camellia_sp3033[((il >> 8) & 255)]) ^ (camellia_sp4404[(il & 255)]);
    w0 ^= w1;
    w1 = (((w1) >> 8) + ((w1) << 24));
    w1 ^= w0;
  } while (0);
  krl ^= w0;
  krr ^= w1;
  do {
    il = krl ^ (3061508184L);
    ir = krr ^ (1286239154L);
    t0 = il >> 16;
    t1 = ir >> 16;
    kll = (camellia_sp1110[(ir & 255)]) ^ (camellia_sp0222[((t1 >> 8) & 255)]) ^ (camellia_sp3033[(t1 & 255)]) ^ (camellia_sp4404[((ir >> 8) & 255)]);
    klr = (camellia_sp1110[((t0 >> 8) & 255)]) ^ (camellia_sp0222[(t0 & 255)]) ^ (camellia_sp3033[((il >> 8) & 255)]) ^ (camellia_sp4404[(il & 255)]);
    kll ^= klr;
    klr = (((klr) >> 8) + ((klr) << 24));
    klr ^= kll;
  } while (0);
  kll ^= krll;
  klr ^= krlr;
  do {
    il = kll ^ (3337565999L);
    ir = klr ^ (3914302142L);
    t0 = il >> 16;
    t1 = ir >> 16;
    krl = (camellia_sp1110[(ir & 255)]) ^ (camellia_sp0222[((t1 >> 8) & 255)]) ^ (camellia_sp3033[(t1 & 255)]) ^ (camellia_sp4404[((ir >> 8) & 255)]);
    krr = (camellia_sp1110[((t0 >> 8) & 255)]) ^ (camellia_sp0222[(t0 & 255)]) ^ (camellia_sp3033[((il >> 8) & 255)]) ^ (camellia_sp4404[(il & 255)]);
    krl ^= krr;
    krr = (((krr) >> 8) + ((krr) << 24));
    krr ^= krl;
  } while (0);
  krl ^= w0 ^ krrl;
  krr ^= w1 ^ krrr;
  do {
    il = krl ^ (1426019237L);
    ir = krr ^ (4057165596L);
    t0 = il >> 16;
    t1 = ir >> 16;
    w0 = (camellia_sp1110[(ir & 255)]) ^ (camellia_sp0222[((t1 >> 8) & 255)]) ^ (camellia_sp3033[(t1 & 255)]) ^ (camellia_sp4404[((ir >> 8) & 255)]);
    w1 = (camellia_sp1110[((t0 >> 8) & 255)]) ^ (camellia_sp0222[(t0 & 255)]) ^ (camellia_sp3033[((il >> 8) & 255)]) ^ (camellia_sp4404[(il & 255)]);
    w0 ^= w1;
    w1 = (((w1) >> 8) + ((w1) << 24));
    w1 ^= w0;
  } while (0);
  kll ^= w0;
  klr ^= w1;
  krll ^= kll;
  krlr ^= klr;
  krrl ^= krl;
  krrr ^= krr;
  do {
    il = krll ^ (283453434L);
    ir = krlr ^ (3731369245L);
    t0 = il >> 16;
    t1 = ir >> 16;
    w0 = (camellia_sp1110[(ir & 255)]) ^ (camellia_sp0222[((t1 >> 8) & 255)]) ^ (camellia_sp3033[(t1 & 255)]) ^ (camellia_sp4404[((ir >> 8) & 255)]);
    w1 = (camellia_sp1110[((t0 >> 8) & 255)]) ^ (camellia_sp0222[(t0 & 255)]) ^ (camellia_sp3033[((il >> 8) & 255)]) ^ (camellia_sp4404[(il & 255)]);
    w0 ^= w1;
    w1 = (((w1) >> 8) + ((w1) << 24));
    w1 ^= w0;
  } while (0);
  krrl ^= w0;
  krrr ^= w1;
  do {
    il = krrl ^ (2958461122L);
    ir = krrr ^ (3018244605L);
    t0 = il >> 16;
    t1 = ir >> 16;
    w0 = (camellia_sp1110[(ir & 255)]) ^ (camellia_sp0222[((t1 >> 8) & 255)]) ^ (camellia_sp3033[(t1 & 255)]) ^ (camellia_sp4404[((ir >> 8) & 255)]);
    w1 = (camellia_sp1110[((t0 >> 8) & 255)]) ^ (camellia_sp0222[(t0 & 255)]) ^ (camellia_sp3033[((il >> 8) & 255)]) ^ (camellia_sp4404[(il & 255)]);
    w0 ^= w1;
    w1 = (((w1) >> 8) + ((w1) << 24));
    w1 ^= w0;
  } while (0);
  krll ^= w0;
  krlr ^= w1;
  do {
    w0 = kll;
    kll = (kll << 15) + (klr >> (32 - 15));
    klr = (klr << 15) + (krl >> (32 - 15));
    krl = (krl << 15) + (krr >> (32 - 15));
    krr = (krr << 15) + (w0 >> (32 - 15));
  } while (0);
  subL[(6)] = kll;
  subR[(6)] = klr;
  subL[(7)] = krl;
  subR[(7)] = krr;
  do {
    w0 = kll;
    kll = (kll << 30) + (klr >> (32 - 30));
    klr = (klr << 30) + (krl >> (32 - 30));
    krl = (krl << 30) + (krr >> (32 - 30));
    krr = (krr << 30) + (w0 >> (32 - 30));
  } while (0);
  subL[(14)] = kll;
  subR[(14)] = klr;
  subL[(15)] = krl;
  subR[(15)] = krr;
  subL[(24)] = klr;
  subR[(24)] = krl;
  subL[(25)] = krr;
  subR[(25)] = kll;
  do {
    w0 = kll;
    w1 = klr;
    kll = (klr << (49 - 32)) + (krl >> (64 - 49));
    klr = (krl << (49 - 32)) + (krr >> (64 - 49));
    krl = (krr << (49 - 32)) + (w0 >> (64 - 49));
    krr = (w0 << (49 - 32)) + (w1 >> (64 - 49));
  } while (0);
  subL[(28)] = kll;
  subR[(28)] = klr;
  subL[(29)] = krl;
  subR[(29)] = krr;
  subL[(2)] = krll;
  subR[(2)] = krlr;
  subL[(3)] = krrl;
  subR[(3)] = krrr;
  do {
    w0 = krll;
    krll = (krll << 30) + (krlr >> (32 - 30));
    krlr = (krlr << 30) + (krrl >> (32 - 30));
    krrl = (krrl << 30) + (krrr >> (32 - 30));
    krrr = (krrr << 30) + (w0 >> (32 - 30));
  } while (0);
  subL[(10)] = krll;
  subR[(10)] = krlr;
  subL[(11)] = krrl;
  subR[(11)] = krrr;
  do {
    w0 = krll;
    krll = (krll << 30) + (krlr >> (32 - 30));
    krlr = (krlr << 30) + (krrl >> (32 - 30));
    krrl = (krrl << 30) + (krrr >> (32 - 30));
    krrr = (krrr << 30) + (w0 >> (32 - 30));
  } while (0);
  subL[(20)] = krll;
  subR[(20)] = krlr;
  subL[(21)] = krrl;
  subR[(21)] = krrr;
  do {
    w0 = krll;
    w1 = krlr;
    krll = (krlr << (51 - 32)) + (krrl >> (64 - 51));
    krlr = (krrl << (51 - 32)) + (krrr >> (64 - 51));
    krrl = (krrr << (51 - 32)) + (w0 >> (64 - 51));
    krrr = (w0 << (51 - 32)) + (w1 >> (64 - 51));
  } while (0);
  subL[(32)] = krll;
  subR[(32)] = krlr;
  subL[(33)] = krrl;
  subR[(33)] = krrr;
  subL[(3)] ^= subL[(1)];
  subR[(3)] ^= subR[(1)];
  subL[(5)] ^= subL[(1)];
  subR[(5)] ^= subR[(1)];
  subL[(7)] ^= subL[(1)];
  subR[(7)] ^= subR[(1)];
  subL[(1)] ^= subR[(1)] & ~subR[(9)];
  dw = subL[(1)] & subL[(9)], subR[(1)] ^= (((dw) << 1) + ((dw) >> 31));
  subL[(11)] ^= subL[(1)];
  subR[(11)] ^= subR[(1)];
  subL[(13)] ^= subL[(1)];
  subR[(13)] ^= subR[(1)];
  subL[(15)] ^= subL[(1)];
  subR[(15)] ^= subR[(1)];
  subL[(1)] ^= subR[(1)] & ~subR[(17)];
  dw = subL[(1)] & subL[(17)], subR[(1)] ^= (((dw) << 1) + ((dw) >> 31));
  subL[(19)] ^= subL[(1)];
  subR[(19)] ^= subR[(1)];
  subL[(21)] ^= subL[(1)];
  subR[(21)] ^= subR[(1)];
  subL[(23)] ^= subL[(1)];
  subR[(23)] ^= subR[(1)];
  subL[(1)] ^= subR[(1)] & ~subR[(25)];
  dw = subL[(1)] & subL[(25)], subR[(1)] ^= (((dw) << 1) + ((dw) >> 31));
  subL[(27)] ^= subL[(1)];
  subR[(27)] ^= subR[(1)];
  subL[(29)] ^= subL[(1)];
  subR[(29)] ^= subR[(1)];
  subL[(31)] ^= subL[(1)];
  subR[(31)] ^= subR[(1)];
  subL[(32)] ^= subL[(1)];
  subR[(32)] ^= subR[(1)];
  kw4l = subL[(33)];
  kw4r = subR[(33)];
  subL[(30)] ^= kw4l;
  subR[(30)] ^= kw4r;
  subL[(28)] ^= kw4l;
  subR[(28)] ^= kw4r;
  subL[(26)] ^= kw4l;
  subR[(26)] ^= kw4r;
  kw4l ^= kw4r & ~subR[(24)];
  dw = kw4l & subL[(24)], kw4r ^= (((dw) << 1) + ((dw) >> 31));
  subL[(22)] ^= kw4l;
  subR[(22)] ^= kw4r;
  subL[(20)] ^= kw4l;
  subR[(20)] ^= kw4r;
  subL[(18)] ^= kw4l;
  subR[(18)] ^= kw4r;
  kw4l ^= kw4r & ~subR[(16)];
  dw = kw4l & subL[(16)], kw4r ^= (((dw) << 1) + ((dw) >> 31));
  subL[(14)] ^= kw4l;
  subR[(14)] ^= kw4r;
  subL[(12)] ^= kw4l;
  subR[(12)] ^= kw4r;
  subL[(10)] ^= kw4l;
  subR[(10)] ^= kw4r;
  kw4l ^= kw4r & ~subR[(8)];
  dw = kw4l & subL[(8)], kw4r ^= (((dw) << 1) + ((dw) >> 31));
  subL[(6)] ^= kw4l;
  subR[(6)] ^= kw4r;
  subL[(4)] ^= kw4l;
  subR[(4)] ^= kw4r;
  subL[(2)] ^= kw4l;
  subR[(2)] ^= kw4r;
  subL[(0)] ^= kw4l;
  subR[(0)] ^= kw4r;
  (subkey[(0) * 2]) = subL[(0)] ^ subL[(2)];
  (subkey[(0) * 2 + 1]) = subR[(0)] ^ subR[(2)];
  (subkey[(2) * 2]) = subL[(3)];
  (subkey[(2) * 2 + 1]) = subR[(3)];
  (subkey[(3) * 2]) = subL[(2)] ^ subL[(4)];
  (subkey[(3) * 2 + 1]) = subR[(2)] ^ subR[(4)];
  (subkey[(4) * 2]) = subL[(3)] ^ subL[(5)];
  (subkey[(4) * 2 + 1]) = subR[(3)] ^ subR[(5)];
  (subkey[(5) * 2]) = subL[(4)] ^ subL[(6)];
  (subkey[(5) * 2 + 1]) = subR[(4)] ^ subR[(6)];
  (subkey[(6) * 2]) = subL[(5)] ^ subL[(7)];
  (subkey[(6) * 2 + 1]) = subR[(5)] ^ subR[(7)];
  tl = subL[(10)] ^ (subR[(10)] & ~subR[(8)]);
  dw = tl & subL[(8)], tr = subR[(10)] ^ (((dw) << 1) + ((dw) >> 31));
  (subkey[(7) * 2]) = subL[(6)] ^ tl;
  (subkey[(7) * 2 + 1]) = subR[(6)] ^ tr;
  (subkey[(8) * 2]) = subL[(8)];
  (subkey[(8) * 2 + 1]) = subR[(8)];
  (subkey[(9) * 2]) = subL[(9)];
  (subkey[(9) * 2 + 1]) = subR[(9)];
  tl = subL[(7)] ^ (subR[(7)] & ~subR[(9)]);
  dw = tl & subL[(9)], tr = subR[(7)] ^ (((dw) << 1) + ((dw) >> 31));
  (subkey[(10) * 2]) = tl ^ subL[(11)];
  (subkey[(10) * 2 + 1]) = tr ^ subR[(11)];
  (subkey[(11) * 2]) = subL[(10)] ^ subL[(12)];
  (subkey[(11) * 2 + 1]) = subR[(10)] ^ subR[(12)];
  (subkey[(12) * 2]) = subL[(11)] ^ subL[(13)];
  (subkey[(12) * 2 + 1]) = subR[(11)] ^ subR[(13)];
  (subkey[(13) * 2]) = subL[(12)] ^ subL[(14)];
  (subkey[(13) * 2 + 1]) = subR[(12)] ^ subR[(14)];
  (subkey[(14) * 2]) = subL[(13)] ^ subL[(15)];
  (subkey[(14) * 2 + 1]) = subR[(13)] ^ subR[(15)];
  tl = subL[(18)] ^ (subR[(18)] & ~subR[(16)]);
  dw = tl & subL[(16)], tr = subR[(18)] ^ (((dw) << 1) + ((dw) >> 31));
  (subkey[(15) * 2]) = subL[(14)] ^ tl;
  (subkey[(15) * 2 + 1]) = subR[(14)] ^ tr;
  (subkey[(16) * 2]) = subL[(16)];
  (subkey[(16) * 2 + 1]) = subR[(16)];
  (subkey[(17) * 2]) = subL[(17)];
  (subkey[(17) * 2 + 1]) = subR[(17)];
  tl = subL[(15)] ^ (subR[(15)] & ~subR[(17)]);
  dw = tl & subL[(17)], tr = subR[(15)] ^ (((dw) << 1) + ((dw) >> 31));
  (subkey[(18) * 2]) = tl ^ subL[(19)];
  (subkey[(18) * 2 + 1]) = tr ^ subR[(19)];
  (subkey[(19) * 2]) = subL[(18)] ^ subL[(20)];
  (subkey[(19) * 2 + 1]) = subR[(18)] ^ subR[(20)];
  (subkey[(20) * 2]) = subL[(19)] ^ subL[(21)];
  (subkey[(20) * 2 + 1]) = subR[(19)] ^ subR[(21)];
  (subkey[(21) * 2]) = subL[(20)] ^ subL[(22)];
  (subkey[(21) * 2 + 1]) = subR[(20)] ^ subR[(22)];
  (subkey[(22) * 2]) = subL[(21)] ^ subL[(23)];
  (subkey[(22) * 2 + 1]) = subR[(21)] ^ subR[(23)];
  tl = subL[(26)] ^ (subR[(26)] & ~subR[(24)]);
  dw = tl & subL[(24)], tr = subR[(26)] ^ (((dw) << 1) + ((dw) >> 31));
  (subkey[(23) * 2]) = subL[(22)] ^ tl;
  (subkey[(23) * 2 + 1]) = subR[(22)] ^ tr;
  (subkey[(24) * 2]) = subL[(24)];
  (subkey[(24) * 2 + 1]) = subR[(24)];
  (subkey[(25) * 2]) = subL[(25)];
  (subkey[(25) * 2 + 1]) = subR[(25)];
  tl = subL[(23)] ^ (subR[(23)] & ~subR[(25)]);
  dw = tl & subL[(25)], tr = subR[(23)] ^ (((dw) << 1) + ((dw) >> 31));
  (subkey[(26) * 2]) = tl ^ subL[(27)];
  (subkey[(26) * 2 + 1]) = tr ^ subR[(27)];
  (subkey[(27) * 2]) = subL[(26)] ^ subL[(28)];
  (subkey[(27) * 2 + 1]) = subR[(26)] ^ subR[(28)];
  (subkey[(28) * 2]) = subL[(27)] ^ subL[(29)];
  (subkey[(28) * 2 + 1]) = subR[(27)] ^ subR[(29)];
  (subkey[(29) * 2]) = subL[(28)] ^ subL[(30)];
  (subkey[(29) * 2 + 1]) = subR[(28)] ^ subR[(30)];
  (subkey[(30) * 2]) = subL[(29)] ^ subL[(31)];
  (subkey[(30) * 2 + 1]) = subR[(29)] ^ subR[(31)];
  (subkey[(31) * 2]) = subL[(30)];
  (subkey[(31) * 2 + 1]) = subR[(30)];
  (subkey[(32) * 2]) = subL[(32)] ^ subL[(31)];
  (subkey[(32) * 2 + 1]) = subR[(32)] ^ subR[(31)];
  dw = (subkey[(2) * 2]) ^ (subkey[(2) * 2 + 1]), dw = (((dw) << 8) + ((dw) >> 24));
  (subkey[(2) * 2 + 1]) = (subkey[(2) * 2]) ^ dw, (subkey[(2) * 2]) = dw;
  dw = (subkey[(3) * 2]) ^ (subkey[(3) * 2 + 1]), dw = (((dw) << 8) + ((dw) >> 24));
  (subkey[(3) * 2 + 1]) = (subkey[(3) * 2]) ^ dw, (subkey[(3) * 2]) = dw;
  dw = (subkey[(4) * 2]) ^ (subkey[(4) * 2 + 1]), dw = (((dw) << 8) + ((dw) >> 24));
  (subkey[(4) * 2 + 1]) = (subkey[(4) * 2]) ^ dw, (subkey[(4) * 2]) = dw;
  dw = (subkey[(5) * 2]) ^ (subkey[(5) * 2 + 1]), dw = (((dw) << 8) + ((dw) >> 24));
  (subkey[(5) * 2 + 1]) = (subkey[(5) * 2]) ^ dw, (subkey[(5) * 2]) = dw;
  dw = (subkey[(6) * 2]) ^ (subkey[(6) * 2 + 1]), dw = (((dw) << 8) + ((dw) >> 24));
  (subkey[(6) * 2 + 1]) = (subkey[(6) * 2]) ^ dw, (subkey[(6) * 2]) = dw;
  dw = (subkey[(7) * 2]) ^ (subkey[(7) * 2 + 1]), dw = (((dw) << 8) + ((dw) >> 24));
  (subkey[(7) * 2 + 1]) = (subkey[(7) * 2]) ^ dw, (subkey[(7) * 2]) = dw;
  dw = (subkey[(10) * 2]) ^ (subkey[(10) * 2 + 1]), dw = (((dw) << 8) + ((dw) >> 24));
  (subkey[(10) * 2 + 1]) = (subkey[(10) * 2]) ^ dw, (subkey[(10) * 2]) = dw;
  dw = (subkey[(11) * 2]) ^ (subkey[(11) * 2 + 1]), dw = (((dw) << 8) + ((dw) >> 24));
  (subkey[(11) * 2 + 1]) = (subkey[(11) * 2]) ^ dw, (subkey[(11) * 2]) = dw;
  dw = (subkey[(12) * 2]) ^ (subkey[(12) * 2 + 1]), dw = (((dw) << 8) + ((dw) >> 24));
  (subkey[(12) * 2 + 1]) = (subkey[(12) * 2]) ^ dw, (subkey[(12) * 2]) = dw;
  dw = (subkey[(13) * 2]) ^ (subkey[(13) * 2 + 1]), dw = (((dw) << 8) + ((dw) >> 24));
  (subkey[(13) * 2 + 1]) = (subkey[(13) * 2]) ^ dw, (subkey[(13) * 2]) = dw;
  dw = (subkey[(14) * 2]) ^ (subkey[(14) * 2 + 1]), dw = (((dw) << 8) + ((dw) >> 24));
  (subkey[(14) * 2 + 1]) = (subkey[(14) * 2]) ^ dw, (subkey[(14) * 2]) = dw;
  dw = (subkey[(15) * 2]) ^ (subkey[(15) * 2 + 1]), dw = (((dw) << 8) + ((dw) >> 24));
  (subkey[(15) * 2 + 1]) = (subkey[(15) * 2]) ^ dw, (subkey[(15) * 2]) = dw;
  dw = (subkey[(18) * 2]) ^ (subkey[(18) * 2 + 1]), dw = (((dw) << 8) + ((dw) >> 24));
  (subkey[(18) * 2 + 1]) = (subkey[(18) * 2]) ^ dw, (subkey[(18) * 2]) = dw;
  dw = (subkey[(19) * 2]) ^ (subkey[(19) * 2 + 1]), dw = (((dw) << 8) + ((dw) >> 24));
  (subkey[(19) * 2 + 1]) = (subkey[(19) * 2]) ^ dw, (subkey[(19) * 2]) = dw;
  dw = (subkey[(20) * 2]) ^ (subkey[(20) * 2 + 1]), dw = (((dw) << 8) + ((dw) >> 24));
  (subkey[(20) * 2 + 1]) = (subkey[(20) * 2]) ^ dw, (subkey[(20) * 2]) = dw;
  dw = (subkey[(21) * 2]) ^ (subkey[(21) * 2 + 1]), dw = (((dw) << 8) + ((dw) >> 24));
  (subkey[(21) * 2 + 1]) = (subkey[(21) * 2]) ^ dw, (subkey[(21) * 2]) = dw;
  dw = (subkey[(22) * 2]) ^ (subkey[(22) * 2 + 1]), dw = (((dw) << 8) + ((dw) >> 24));
  (subkey[(22) * 2 + 1]) = (subkey[(22) * 2]) ^ dw, (subkey[(22) * 2]) = dw;
  dw = (subkey[(23) * 2]) ^ (subkey[(23) * 2 + 1]), dw = (((dw) << 8) + ((dw) >> 24));
  (subkey[(23) * 2 + 1]) = (subkey[(23) * 2]) ^ dw, (subkey[(23) * 2]) = dw;
  dw = (subkey[(26) * 2]) ^ (subkey[(26) * 2 + 1]), dw = (((dw) << 8) + ((dw) >> 24));
  (subkey[(26) * 2 + 1]) = (subkey[(26) * 2]) ^ dw, (subkey[(26) * 2]) = dw;
  dw = (subkey[(27) * 2]) ^ (subkey[(27) * 2 + 1]), dw = (((dw) << 8) + ((dw) >> 24));
  (subkey[(27) * 2 + 1]) = (subkey[(27) * 2]) ^ dw, (subkey[(27) * 2]) = dw;
  dw = (subkey[(28) * 2]) ^ (subkey[(28) * 2 + 1]), dw = (((dw) << 8) + ((dw) >> 24));
  (subkey[(28) * 2 + 1]) = (subkey[(28) * 2]) ^ dw, (subkey[(28) * 2]) = dw;
  dw = (subkey[(29) * 2]) ^ (subkey[(29) * 2 + 1]), dw = (((dw) << 8) + ((dw) >> 24));
  (subkey[(29) * 2 + 1]) = (subkey[(29) * 2]) ^ dw, (subkey[(29) * 2]) = dw;
  dw = (subkey[(30) * 2]) ^ (subkey[(30) * 2 + 1]), dw = (((dw) << 8) + ((dw) >> 24));
  (subkey[(30) * 2 + 1]) = (subkey[(30) * 2]) ^ dw, (subkey[(30) * 2]) = dw;
  dw = (subkey[(31) * 2]) ^ (subkey[(31) * 2 + 1]), dw = (((dw) << 8) + ((dw) >> 24));
  (subkey[(31) * 2 + 1]) = (subkey[(31) * 2]) ^ dw, (subkey[(31) * 2]) = dw;
  return;
}

c_fn void k5_camellia_setup192(const unsigned char * key, u32 * subkey) {
  unsigned char kk[32];
  u32 krll;
  u32 krlr;
  u32 krrl;
  u32 krrr;
  memcpy(kk, key, 24);
  memcpy((unsigned char *)&krll, key + 16, 4);
  memcpy((unsigned char *)&krlr, key + 20, 4);
  krrl = ~krll;
  krrr = ~krlr;
  memcpy(kk + 24, (unsigned char *)&krrl, 4);
  memcpy(kk + 28, (unsigned char *)&krrr, 4);
  k5_camellia_setup256(kk, subkey);
  return;
}

c_fn void k5_camellia_encrypt128(const u32 * subkey, u32 * io) {
  u32 il;
  u32 ir;
  u32 t0;
  u32 t1;
  io[0] ^= (subkey[(0) * 2]);
  io[1] ^= (subkey[(0) * 2 + 1]);
  do {
    ir = (camellia_sp1110[(io[1] & 255)]) ^ (camellia_sp0222[((io[1] >> 24) & 255)]) ^ (camellia_sp3033[((io[1] >> 16) & 255)]) ^ (camellia_sp4404[((io[1] >> 8) & 255)]);
    il = (camellia_sp1110[((io[0] >> 24) & 255)]) ^ (camellia_sp0222[((io[0] >> 16) & 255)]) ^ (camellia_sp3033[((io[0] >> 8) & 255)]) ^ (camellia_sp4404[(io[0] & 255)]);
    il ^= (subkey[(2) * 2]);
    ir ^= (subkey[(2) * 2 + 1]);
    ir ^= il;
    il = (((il) >> 8) + ((il) << 24));
    il ^= ir;
    io[2] ^= ir;
    io[3] ^= il;
  } while (0);
  do {
    ir = (camellia_sp1110[(io[3] & 255)]) ^ (camellia_sp0222[((io[3] >> 24) & 255)]) ^ (camellia_sp3033[((io[3] >> 16) & 255)]) ^ (camellia_sp4404[((io[3] >> 8) & 255)]);
    il = (camellia_sp1110[((io[2] >> 24) & 255)]) ^ (camellia_sp0222[((io[2] >> 16) & 255)]) ^ (camellia_sp3033[((io[2] >> 8) & 255)]) ^ (camellia_sp4404[(io[2] & 255)]);
    il ^= (subkey[(3) * 2]);
    ir ^= (subkey[(3) * 2 + 1]);
    ir ^= il;
    il = (((il) >> 8) + ((il) << 24));
    il ^= ir;
    io[0] ^= ir;
    io[1] ^= il;
  } while (0);
  do {
    ir = (camellia_sp1110[(io[1] & 255)]) ^ (camellia_sp0222[((io[1] >> 24) & 255)]) ^ (camellia_sp3033[((io[1] >> 16) & 255)]) ^ (camellia_sp4404[((io[1] >> 8) & 255)]);
    il = (camellia_sp1110[((io[0] >> 24) & 255)]) ^ (camellia_sp0222[((io[0] >> 16) & 255)]) ^ (camellia_sp3033[((io[0] >> 8) & 255)]) ^ (camellia_sp4404[(io[0] & 255)]);
    il ^= (subkey[(4) * 2]);
    ir ^= (subkey[(4) * 2 + 1]);
    ir ^= il;
    il = (((il) >> 8) + ((il) << 24));
    il ^= ir;
    io[2] ^= ir;
    io[3] ^= il;
  } while (0);
  do {
    ir = (camellia_sp1110[(io[3] & 255)]) ^ (camellia_sp0222[((io[3] >> 24) & 255)]) ^ (camellia_sp3033[((io[3] >> 16) & 255)]) ^ (camellia_sp4404[((io[3] >> 8) & 255)]);
    il = (camellia_sp1110[((io[2] >> 24) & 255)]) ^ (camellia_sp0222[((io[2] >> 16) & 255)]) ^ (camellia_sp3033[((io[2] >> 8) & 255)]) ^ (camellia_sp4404[(io[2] & 255)]);
    il ^= (subkey[(5) * 2]);
    ir ^= (subkey[(5) * 2 + 1]);
    ir ^= il;
    il = (((il) >> 8) + ((il) << 24));
    il ^= ir;
    io[0] ^= ir;
    io[1] ^= il;
  } while (0);
  do {
    ir = (camellia_sp1110[(io[1] & 255)]) ^ (camellia_sp0222[((io[1] >> 24) & 255)]) ^ (camellia_sp3033[((io[1] >> 16) & 255)]) ^ (camellia_sp4404[((io[1] >> 8) & 255)]);
    il = (camellia_sp1110[((io[0] >> 24) & 255)]) ^ (camellia_sp0222[((io[0] >> 16) & 255)]) ^ (camellia_sp3033[((io[0] >> 8) & 255)]) ^ (camellia_sp4404[(io[0] & 255)]);
    il ^= (subkey[(6) * 2]);
    ir ^= (subkey[(6) * 2 + 1]);
    ir ^= il;
    il = (((il) >> 8) + ((il) << 24));
    il ^= ir;
    io[2] ^= ir;
    io[3] ^= il;
  } while (0);
  do {
    ir = (camellia_sp1110[(io[3] & 255)]) ^ (camellia_sp0222[((io[3] >> 24) & 255)]) ^ (camellia_sp3033[((io[3] >> 16) & 255)]) ^ (camellia_sp4404[((io[3] >> 8) & 255)]);
    il = (camellia_sp1110[((io[2] >> 24) & 255)]) ^ (camellia_sp0222[((io[2] >> 16) & 255)]) ^ (camellia_sp3033[((io[2] >> 8) & 255)]) ^ (camellia_sp4404[(io[2] & 255)]);
    il ^= (subkey[(7) * 2]);
    ir ^= (subkey[(7) * 2 + 1]);
    ir ^= il;
    il = (((il) >> 8) + ((il) << 24));
    il ^= ir;
    io[0] ^= ir;
    io[1] ^= il;
  } while (0);
  do {
    t0 = (subkey[(8) * 2]);
    t0 &= io[0];
    io[1] ^= (((t0) << 1) + ((t0) >> 31));
    t1 = (subkey[(8) * 2 + 1]);
    t1 |= io[1];
    io[0] ^= t1;
    il = (subkey[(9) * 2 + 1]);
    il |= io[3];
    io[2] ^= il;
    ir = (subkey[(9) * 2]);
    ir &= io[2];
    io[3] ^= (((ir) << 1) + ((ir) >> 31));
  } while (0);
  do {
    ir = (camellia_sp1110[(io[1] & 255)]) ^ (camellia_sp0222[((io[1] >> 24) & 255)]) ^ (camellia_sp3033[((io[1] >> 16) & 255)]) ^ (camellia_sp4404[((io[1] >> 8) & 255)]);
    il = (camellia_sp1110[((io[0] >> 24) & 255)]) ^ (camellia_sp0222[((io[0] >> 16) & 255)]) ^ (camellia_sp3033[((io[0] >> 8) & 255)]) ^ (camellia_sp4404[(io[0] & 255)]);
    il ^= (subkey[(10) * 2]);
    ir ^= (subkey[(10) * 2 + 1]);
    ir ^= il;
    il = (((il) >> 8) + ((il) << 24));
    il ^= ir;
    io[2] ^= ir;
    io[3] ^= il;
  } while (0);
  do {
    ir = (camellia_sp1110[(io[3] & 255)]) ^ (camellia_sp0222[((io[3] >> 24) & 255)]) ^ (camellia_sp3033[((io[3] >> 16) & 255)]) ^ (camellia_sp4404[((io[3] >> 8) & 255)]);
    il = (camellia_sp1110[((io[2] >> 24) & 255)]) ^ (camellia_sp0222[((io[2] >> 16) & 255)]) ^ (camellia_sp3033[((io[2] >> 8) & 255)]) ^ (camellia_sp4404[(io[2] & 255)]);
    il ^= (subkey[(11) * 2]);
    ir ^= (subkey[(11) * 2 + 1]);
    ir ^= il;
    il = (((il) >> 8) + ((il) << 24));
    il ^= ir;
    io[0] ^= ir;
    io[1] ^= il;
  } while (0);
  do {
    ir = (camellia_sp1110[(io[1] & 255)]) ^ (camellia_sp0222[((io[1] >> 24) & 255)]) ^ (camellia_sp3033[((io[1] >> 16) & 255)]) ^ (camellia_sp4404[((io[1] >> 8) & 255)]);
    il = (camellia_sp1110[((io[0] >> 24) & 255)]) ^ (camellia_sp0222[((io[0] >> 16) & 255)]) ^ (camellia_sp3033[((io[0] >> 8) & 255)]) ^ (camellia_sp4404[(io[0] & 255)]);
    il ^= (subkey[(12) * 2]);
    ir ^= (subkey[(12) * 2 + 1]);
    ir ^= il;
    il = (((il) >> 8) + ((il) << 24));
    il ^= ir;
    io[2] ^= ir;
    io[3] ^= il;
  } while (0);
  do {
    ir = (camellia_sp1110[(io[3] & 255)]) ^ (camellia_sp0222[((io[3] >> 24) & 255)]) ^ (camellia_sp3033[((io[3] >> 16) & 255)]) ^ (camellia_sp4404[((io[3] >> 8) & 255)]);
    il = (camellia_sp1110[((io[2] >> 24) & 255)]) ^ (camellia_sp0222[((io[2] >> 16) & 255)]) ^ (camellia_sp3033[((io[2] >> 8) & 255)]) ^ (camellia_sp4404[(io[2] & 255)]);
    il ^= (subkey[(13) * 2]);
    ir ^= (subkey[(13) * 2 + 1]);
    ir ^= il;
    il = (((il) >> 8) + ((il) << 24));
    il ^= ir;
    io[0] ^= ir;
    io[1] ^= il;
  } while (0);
  do {
    ir = (camellia_sp1110[(io[1] & 255)]) ^ (camellia_sp0222[((io[1] >> 24) & 255)]) ^ (camellia_sp3033[((io[1] >> 16) & 255)]) ^ (camellia_sp4404[((io[1] >> 8) & 255)]);
    il = (camellia_sp1110[((io[0] >> 24) & 255)]) ^ (camellia_sp0222[((io[0] >> 16) & 255)]) ^ (camellia_sp3033[((io[0] >> 8) & 255)]) ^ (camellia_sp4404[(io[0] & 255)]);
    il ^= (subkey[(14) * 2]);
    ir ^= (subkey[(14) * 2 + 1]);
    ir ^= il;
    il = (((il) >> 8) + ((il) << 24));
    il ^= ir;
    io[2] ^= ir;
    io[3] ^= il;
  } while (0);
  do {
    ir = (camellia_sp1110[(io[3] & 255)]) ^ (camellia_sp0222[((io[3] >> 24) & 255)]) ^ (camellia_sp3033[((io[3] >> 16) & 255)]) ^ (camellia_sp4404[((io[3] >> 8) & 255)]);
    il = (camellia_sp1110[((io[2] >> 24) & 255)]) ^ (camellia_sp0222[((io[2] >> 16) & 255)]) ^ (camellia_sp3033[((io[2] >> 8) & 255)]) ^ (camellia_sp4404[(io[2] & 255)]);
    il ^= (subkey[(15) * 2]);
    ir ^= (subkey[(15) * 2 + 1]);
    ir ^= il;
    il = (((il) >> 8) + ((il) << 24));
    il ^= ir;
    io[0] ^= ir;
    io[1] ^= il;
  } while (0);
  do {
    t0 = (subkey[(16) * 2]);
    t0 &= io[0];
    io[1] ^= (((t0) << 1) + ((t0) >> 31));
    t1 = (subkey[(16) * 2 + 1]);
    t1 |= io[1];
    io[0] ^= t1;
    il = (subkey[(17) * 2 + 1]);
    il |= io[3];
    io[2] ^= il;
    ir = (subkey[(17) * 2]);
    ir &= io[2];
    io[3] ^= (((ir) << 1) + ((ir) >> 31));
  } while (0);
  do {
    ir = (camellia_sp1110[(io[1] & 255)]) ^ (camellia_sp0222[((io[1] >> 24) & 255)]) ^ (camellia_sp3033[((io[1] >> 16) & 255)]) ^ (camellia_sp4404[((io[1] >> 8) & 255)]);
    il = (camellia_sp1110[((io[0] >> 24) & 255)]) ^ (camellia_sp0222[((io[0] >> 16) & 255)]) ^ (camellia_sp3033[((io[0] >> 8) & 255)]) ^ (camellia_sp4404[(io[0] & 255)]);
    il ^= (subkey[(18) * 2]);
    ir ^= (subkey[(18) * 2 + 1]);
    ir ^= il;
    il = (((il) >> 8) + ((il) << 24));
    il ^= ir;
    io[2] ^= ir;
    io[3] ^= il;
  } while (0);
  do {
    ir = (camellia_sp1110[(io[3] & 255)]) ^ (camellia_sp0222[((io[3] >> 24) & 255)]) ^ (camellia_sp3033[((io[3] >> 16) & 255)]) ^ (camellia_sp4404[((io[3] >> 8) & 255)]);
    il = (camellia_sp1110[((io[2] >> 24) & 255)]) ^ (camellia_sp0222[((io[2] >> 16) & 255)]) ^ (camellia_sp3033[((io[2] >> 8) & 255)]) ^ (camellia_sp4404[(io[2] & 255)]);
    il ^= (subkey[(19) * 2]);
    ir ^= (subkey[(19) * 2 + 1]);
    ir ^= il;
    il = (((il) >> 8) + ((il) << 24));
    il ^= ir;
    io[0] ^= ir;
    io[1] ^= il;
  } while (0);
  do {
    ir = (camellia_sp1110[(io[1] & 255)]) ^ (camellia_sp0222[((io[1] >> 24) & 255)]) ^ (camellia_sp3033[((io[1] >> 16) & 255)]) ^ (camellia_sp4404[((io[1] >> 8) & 255)]);
    il = (camellia_sp1110[((io[0] >> 24) & 255)]) ^ (camellia_sp0222[((io[0] >> 16) & 255)]) ^ (camellia_sp3033[((io[0] >> 8) & 255)]) ^ (camellia_sp4404[(io[0] & 255)]);
    il ^= (subkey[(20) * 2]);
    ir ^= (subkey[(20) * 2 + 1]);
    ir ^= il;
    il = (((il) >> 8) + ((il) << 24));
    il ^= ir;
    io[2] ^= ir;
    io[3] ^= il;
  } while (0);
  do {
    ir = (camellia_sp1110[(io[3] & 255)]) ^ (camellia_sp0222[((io[3] >> 24) & 255)]) ^ (camellia_sp3033[((io[3] >> 16) & 255)]) ^ (camellia_sp4404[((io[3] >> 8) & 255)]);
    il = (camellia_sp1110[((io[2] >> 24) & 255)]) ^ (camellia_sp0222[((io[2] >> 16) & 255)]) ^ (camellia_sp3033[((io[2] >> 8) & 255)]) ^ (camellia_sp4404[(io[2] & 255)]);
    il ^= (subkey[(21) * 2]);
    ir ^= (subkey[(21) * 2 + 1]);
    ir ^= il;
    il = (((il) >> 8) + ((il) << 24));
    il ^= ir;
    io[0] ^= ir;
    io[1] ^= il;
  } while (0);
  do {
    ir = (camellia_sp1110[(io[1] & 255)]) ^ (camellia_sp0222[((io[1] >> 24) & 255)]) ^ (camellia_sp3033[((io[1] >> 16) & 255)]) ^ (camellia_sp4404[((io[1] >> 8) & 255)]);
    il = (camellia_sp1110[((io[0] >> 24) & 255)]) ^ (camellia_sp0222[((io[0] >> 16) & 255)]) ^ (camellia_sp3033[((io[0] >> 8) & 255)]) ^ (camellia_sp4404[(io[0] & 255)]);
    il ^= (subkey[(22) * 2]);
    ir ^= (subkey[(22) * 2 + 1]);
    ir ^= il;
    il = (((il) >> 8) + ((il) << 24));
    il ^= ir;
    io[2] ^= ir;
    io[3] ^= il;
  } while (0);
  do {
    ir = (camellia_sp1110[(io[3] & 255)]) ^ (camellia_sp0222[((io[3] >> 24) & 255)]) ^ (camellia_sp3033[((io[3] >> 16) & 255)]) ^ (camellia_sp4404[((io[3] >> 8) & 255)]);
    il = (camellia_sp1110[((io[2] >> 24) & 255)]) ^ (camellia_sp0222[((io[2] >> 16) & 255)]) ^ (camellia_sp3033[((io[2] >> 8) & 255)]) ^ (camellia_sp4404[(io[2] & 255)]);
    il ^= (subkey[(23) * 2]);
    ir ^= (subkey[(23) * 2 + 1]);
    ir ^= il;
    il = (((il) >> 8) + ((il) << 24));
    il ^= ir;
    io[0] ^= ir;
    io[1] ^= il;
  } while (0);
  io[2] ^= (subkey[(24) * 2]);
  io[3] ^= (subkey[(24) * 2 + 1]);
  t0 = io[0];
  t1 = io[1];
  io[0] = io[2];
  io[1] = io[3];
  io[2] = t0;
  io[3] = t1;
  return;
}

c_fn void k5_camellia_decrypt128(const u32 * subkey, u32 * io) {
  u32 il;
  u32 ir;
  u32 t0;
  u32 t1;
  io[0] ^= (subkey[(24) * 2]);
  io[1] ^= (subkey[(24) * 2 + 1]);
  do {
    ir = (camellia_sp1110[(io[1] & 255)]) ^ (camellia_sp0222[((io[1] >> 24) & 255)]) ^ (camellia_sp3033[((io[1] >> 16) & 255)]) ^ (camellia_sp4404[((io[1] >> 8) & 255)]);
    il = (camellia_sp1110[((io[0] >> 24) & 255)]) ^ (camellia_sp0222[((io[0] >> 16) & 255)]) ^ (camellia_sp3033[((io[0] >> 8) & 255)]) ^ (camellia_sp4404[(io[0] & 255)]);
    il ^= (subkey[(23) * 2]);
    ir ^= (subkey[(23) * 2 + 1]);
    ir ^= il;
    il = (((il) >> 8) + ((il) << 24));
    il ^= ir;
    io[2] ^= ir;
    io[3] ^= il;
  } while (0);
  do {
    ir = (camellia_sp1110[(io[3] & 255)]) ^ (camellia_sp0222[((io[3] >> 24) & 255)]) ^ (camellia_sp3033[((io[3] >> 16) & 255)]) ^ (camellia_sp4404[((io[3] >> 8) & 255)]);
    il = (camellia_sp1110[((io[2] >> 24) & 255)]) ^ (camellia_sp0222[((io[2] >> 16) & 255)]) ^ (camellia_sp3033[((io[2] >> 8) & 255)]) ^ (camellia_sp4404[(io[2] & 255)]);
    il ^= (subkey[(22) * 2]);
    ir ^= (subkey[(22) * 2 + 1]);
    ir ^= il;
    il = (((il) >> 8) + ((il) << 24));
    il ^= ir;
    io[0] ^= ir;
    io[1] ^= il;
  } while (0);
  do {
    ir = (camellia_sp1110[(io[1] & 255)]) ^ (camellia_sp0222[((io[1] >> 24) & 255)]) ^ (camellia_sp3033[((io[1] >> 16) & 255)]) ^ (camellia_sp4404[((io[1] >> 8) & 255)]);
    il = (camellia_sp1110[((io[0] >> 24) & 255)]) ^ (camellia_sp0222[((io[0] >> 16) & 255)]) ^ (camellia_sp3033[((io[0] >> 8) & 255)]) ^ (camellia_sp4404[(io[0] & 255)]);
    il ^= (subkey[(21) * 2]);
    ir ^= (subkey[(21) * 2 + 1]);
    ir ^= il;
    il = (((il) >> 8) + ((il) << 24));
    il ^= ir;
    io[2] ^= ir;
    io[3] ^= il;
  } while (0);
  do {
    ir = (camellia_sp1110[(io[3] & 255)]) ^ (camellia_sp0222[((io[3] >> 24) & 255)]) ^ (camellia_sp3033[((io[3] >> 16) & 255)]) ^ (camellia_sp4404[((io[3] >> 8) & 255)]);
    il = (camellia_sp1110[((io[2] >> 24) & 255)]) ^ (camellia_sp0222[((io[2] >> 16) & 255)]) ^ (camellia_sp3033[((io[2] >> 8) & 255)]) ^ (camellia_sp4404[(io[2] & 255)]);
    il ^= (subkey[(20) * 2]);
    ir ^= (subkey[(20) * 2 + 1]);
    ir ^= il;
    il = (((il) >> 8) + ((il) << 24));
    il ^= ir;
    io[0] ^= ir;
    io[1] ^= il;
  } while (0);
  do {
    ir = (camellia_sp1110[(io[1] & 255)]) ^ (camellia_sp0222[((io[1] >> 24) & 255)]) ^ (camellia_sp3033[((io[1] >> 16) & 255)]) ^ (camellia_sp4404[((io[1] >> 8) & 255)]);
    il = (camellia_sp1110[((io[0] >> 24) & 255)]) ^ (camellia_sp0222[((io[0] >> 16) & 255)]) ^ (camellia_sp3033[((io[0] >> 8) & 255)]) ^ (camellia_sp4404[(io[0] & 255)]);
    il ^= (subkey[(19) * 2]);
    ir ^= (subkey[(19) * 2 + 1]);
    ir ^= il;
    il = (((il) >> 8) + ((il) << 24));
    il ^= ir;
    io[2] ^= ir;
    io[3] ^= il;
  } while (0);
  do {
    ir = (camellia_sp1110[(io[3] & 255)]) ^ (camellia_sp0222[((io[3] >> 24) & 255)]) ^ (camellia_sp3033[((io[3] >> 16) & 255)]) ^ (camellia_sp4404[((io[3] >> 8) & 255)]);
    il = (camellia_sp1110[((io[2] >> 24) & 255)]) ^ (camellia_sp0222[((io[2] >> 16) & 255)]) ^ (camellia_sp3033[((io[2] >> 8) & 255)]) ^ (camellia_sp4404[(io[2] & 255)]);
    il ^= (subkey[(18) * 2]);
    ir ^= (subkey[(18) * 2 + 1]);
    ir ^= il;
    il = (((il) >> 8) + ((il) << 24));
    il ^= ir;
    io[0] ^= ir;
    io[1] ^= il;
  } while (0);
  do {
    t0 = (subkey[(17) * 2]);
    t0 &= io[0];
    io[1] ^= (((t0) << 1) + ((t0) >> 31));
    t1 = (subkey[(17) * 2 + 1]);
    t1 |= io[1];
    io[0] ^= t1;
    il = (subkey[(16) * 2 + 1]);
    il |= io[3];
    io[2] ^= il;
    ir = (subkey[(16) * 2]);
    ir &= io[2];
    io[3] ^= (((ir) << 1) + ((ir) >> 31));
  } while (0);
  do {
    ir = (camellia_sp1110[(io[1] & 255)]) ^ (camellia_sp0222[((io[1] >> 24) & 255)]) ^ (camellia_sp3033[((io[1] >> 16) & 255)]) ^ (camellia_sp4404[((io[1] >> 8) & 255)]);
    il = (camellia_sp1110[((io[0] >> 24) & 255)]) ^ (camellia_sp0222[((io[0] >> 16) & 255)]) ^ (camellia_sp3033[((io[0] >> 8) & 255)]) ^ (camellia_sp4404[(io[0] & 255)]);
    il ^= (subkey[(15) * 2]);
    ir ^= (subkey[(15) * 2 + 1]);
    ir ^= il;
    il = (((il) >> 8) + ((il) << 24));
    il ^= ir;
    io[2] ^= ir;
    io[3] ^= il;
  } while (0);
  do {
    ir = (camellia_sp1110[(io[3] & 255)]) ^ (camellia_sp0222[((io[3] >> 24) & 255)]) ^ (camellia_sp3033[((io[3] >> 16) & 255)]) ^ (camellia_sp4404[((io[3] >> 8) & 255)]);
    il = (camellia_sp1110[((io[2] >> 24) & 255)]) ^ (camellia_sp0222[((io[2] >> 16) & 255)]) ^ (camellia_sp3033[((io[2] >> 8) & 255)]) ^ (camellia_sp4404[(io[2] & 255)]);
    il ^= (subkey[(14) * 2]);
    ir ^= (subkey[(14) * 2 + 1]);
    ir ^= il;
    il = (((il) >> 8) + ((il) << 24));
    il ^= ir;
    io[0] ^= ir;
    io[1] ^= il;
  } while (0);
  do {
    ir = (camellia_sp1110[(io[1] & 255)]) ^ (camellia_sp0222[((io[1] >> 24) & 255)]) ^ (camellia_sp3033[((io[1] >> 16) & 255)]) ^ (camellia_sp4404[((io[1] >> 8) & 255)]);
    il = (camellia_sp1110[((io[0] >> 24) & 255)]) ^ (camellia_sp0222[((io[0] >> 16) & 255)]) ^ (camellia_sp3033[((io[0] >> 8) & 255)]) ^ (camellia_sp4404[(io[0] & 255)]);
    il ^= (subkey[(13) * 2]);
    ir ^= (subkey[(13) * 2 + 1]);
    ir ^= il;
    il = (((il) >> 8) + ((il) << 24));
    il ^= ir;
    io[2] ^= ir;
    io[3] ^= il;
  } while (0);
  do {
    ir = (camellia_sp1110[(io[3] & 255)]) ^ (camellia_sp0222[((io[3] >> 24) & 255)]) ^ (camellia_sp3033[((io[3] >> 16) & 255)]) ^ (camellia_sp4404[((io[3] >> 8) & 255)]);
    il = (camellia_sp1110[((io[2] >> 24) & 255)]) ^ (camellia_sp0222[((io[2] >> 16) & 255)]) ^ (camellia_sp3033[((io[2] >> 8) & 255)]) ^ (camellia_sp4404[(io[2] & 255)]);
    il ^= (subkey[(12) * 2]);
    ir ^= (subkey[(12) * 2 + 1]);
    ir ^= il;
    il = (((il) >> 8) + ((il) << 24));
    il ^= ir;
    io[0] ^= ir;
    io[1] ^= il;
  } while (0);
  do {
    ir = (camellia_sp1110[(io[1] & 255)]) ^ (camellia_sp0222[((io[1] >> 24) & 255)]) ^ (camellia_sp3033[((io[1] >> 16) & 255)]) ^ (camellia_sp4404[((io[1] >> 8) & 255)]);
    il = (camellia_sp1110[((io[0] >> 24) & 255)]) ^ (camellia_sp0222[((io[0] >> 16) & 255)]) ^ (camellia_sp3033[((io[0] >> 8) & 255)]) ^ (camellia_sp4404[(io[0] & 255)]);
    il ^= (subkey[(11) * 2]);
    ir ^= (subkey[(11) * 2 + 1]);
    ir ^= il;
    il = (((il) >> 8) + ((il) << 24));
    il ^= ir;
    io[2] ^= ir;
    io[3] ^= il;
  } while (0);
  do {
    ir = (camellia_sp1110[(io[3] & 255)]) ^ (camellia_sp0222[((io[3] >> 24) & 255)]) ^ (camellia_sp3033[((io[3] >> 16) & 255)]) ^ (camellia_sp4404[((io[3] >> 8) & 255)]);
    il = (camellia_sp1110[((io[2] >> 24) & 255)]) ^ (camellia_sp0222[((io[2] >> 16) & 255)]) ^ (camellia_sp3033[((io[2] >> 8) & 255)]) ^ (camellia_sp4404[(io[2] & 255)]);
    il ^= (subkey[(10) * 2]);
    ir ^= (subkey[(10) * 2 + 1]);
    ir ^= il;
    il = (((il) >> 8) + ((il) << 24));
    il ^= ir;
    io[0] ^= ir;
    io[1] ^= il;
  } while (0);
  do {
    t0 = (subkey[(9) * 2]);
    t0 &= io[0];
    io[1] ^= (((t0) << 1) + ((t0) >> 31));
    t1 = (subkey[(9) * 2 + 1]);
    t1 |= io[1];
    io[0] ^= t1;
    il = (subkey[(8) * 2 + 1]);
    il |= io[3];
    io[2] ^= il;
    ir = (subkey[(8) * 2]);
    ir &= io[2];
    io[3] ^= (((ir) << 1) + ((ir) >> 31));
  } while (0);
  do {
    ir = (camellia_sp1110[(io[1] & 255)]) ^ (camellia_sp0222[((io[1] >> 24) & 255)]) ^ (camellia_sp3033[((io[1] >> 16) & 255)]) ^ (camellia_sp4404[((io[1] >> 8) & 255)]);
    il = (camellia_sp1110[((io[0] >> 24) & 255)]) ^ (camellia_sp0222[((io[0] >> 16) & 255)]) ^ (camellia_sp3033[((io[0] >> 8) & 255)]) ^ (camellia_sp4404[(io[0] & 255)]);
    il ^= (subkey[(7) * 2]);
    ir ^= (subkey[(7) * 2 + 1]);
    ir ^= il;
    il = (((il) >> 8) + ((il) << 24));
    il ^= ir;
    io[2] ^= ir;
    io[3] ^= il;
  } while (0);
  do {
    ir = (camellia_sp1110[(io[3] & 255)]) ^ (camellia_sp0222[((io[3] >> 24) & 255)]) ^ (camellia_sp3033[((io[3] >> 16) & 255)]) ^ (camellia_sp4404[((io[3] >> 8) & 255)]);
    il = (camellia_sp1110[((io[2] >> 24) & 255)]) ^ (camellia_sp0222[((io[2] >> 16) & 255)]) ^ (camellia_sp3033[((io[2] >> 8) & 255)]) ^ (camellia_sp4404[(io[2] & 255)]);
    il ^= (subkey[(6) * 2]);
    ir ^= (subkey[(6) * 2 + 1]);
    ir ^= il;
    il = (((il) >> 8) + ((il) << 24));
    il ^= ir;
    io[0] ^= ir;
    io[1] ^= il;
  } while (0);
  do {
    ir = (camellia_sp1110[(io[1] & 255)]) ^ (camellia_sp0222[((io[1] >> 24) & 255)]) ^ (camellia_sp3033[((io[1] >> 16) & 255)]) ^ (camellia_sp4404[((io[1] >> 8) & 255)]);
    il = (camellia_sp1110[((io[0] >> 24) & 255)]) ^ (camellia_sp0222[((io[0] >> 16) & 255)]) ^ (camellia_sp3033[((io[0] >> 8) & 255)]) ^ (camellia_sp4404[(io[0] & 255)]);
    il ^= (subkey[(5) * 2]);
    ir ^= (subkey[(5) * 2 + 1]);
    ir ^= il;
    il = (((il) >> 8) + ((il) << 24));
    il ^= ir;
    io[2] ^= ir;
    io[3] ^= il;
  } while (0);
  do {
    ir = (camellia_sp1110[(io[3] & 255)]) ^ (camellia_sp0222[((io[3] >> 24) & 255)]) ^ (camellia_sp3033[((io[3] >> 16) & 255)]) ^ (camellia_sp4404[((io[3] >> 8) & 255)]);
    il = (camellia_sp1110[((io[2] >> 24) & 255)]) ^ (camellia_sp0222[((io[2] >> 16) & 255)]) ^ (camellia_sp3033[((io[2] >> 8) & 255)]) ^ (camellia_sp4404[(io[2] & 255)]);
    il ^= (subkey[(4) * 2]);
    ir ^= (subkey[(4) * 2 + 1]);
    ir ^= il;
    il = (((il) >> 8) + ((il) << 24));
    il ^= ir;
    io[0] ^= ir;
    io[1] ^= il;
  } while (0);
  do {
    ir = (camellia_sp1110[(io[1] & 255)]) ^ (camellia_sp0222[((io[1] >> 24) & 255)]) ^ (camellia_sp3033[((io[1] >> 16) & 255)]) ^ (camellia_sp4404[((io[1] >> 8) & 255)]);
    il = (camellia_sp1110[((io[0] >> 24) & 255)]) ^ (camellia_sp0222[((io[0] >> 16) & 255)]) ^ (camellia_sp3033[((io[0] >> 8) & 255)]) ^ (camellia_sp4404[(io[0] & 255)]);
    il ^= (subkey[(3) * 2]);
    ir ^= (subkey[(3) * 2 + 1]);
    ir ^= il;
    il = (((il) >> 8) + ((il) << 24));
    il ^= ir;
    io[2] ^= ir;
    io[3] ^= il;
  } while (0);
  do {
    ir = (camellia_sp1110[(io[3] & 255)]) ^ (camellia_sp0222[((io[3] >> 24) & 255)]) ^ (camellia_sp3033[((io[3] >> 16) & 255)]) ^ (camellia_sp4404[((io[3] >> 8) & 255)]);
    il = (camellia_sp1110[((io[2] >> 24) & 255)]) ^ (camellia_sp0222[((io[2] >> 16) & 255)]) ^ (camellia_sp3033[((io[2] >> 8) & 255)]) ^ (camellia_sp4404[(io[2] & 255)]);
    il ^= (subkey[(2) * 2]);
    ir ^= (subkey[(2) * 2 + 1]);
    ir ^= il;
    il = (((il) >> 8) + ((il) << 24));
    il ^= ir;
    io[0] ^= ir;
    io[1] ^= il;
  } while (0);
  io[2] ^= (subkey[(0) * 2]);
  io[3] ^= (subkey[(0) * 2 + 1]);
  t0 = io[0];
  t1 = io[1];
  io[0] = io[2];
  io[1] = io[3];
  io[2] = t0;
  io[3] = t1;
  return;
}

c_fn void k5_camellia_encrypt256(const u32 * subkey, u32 * io) {
  u32 il;
  u32 ir;
  u32 t0;
  u32 t1;
  io[0] ^= (subkey[(0) * 2]);
  io[1] ^= (subkey[(0) * 2 + 1]);
  do {
    ir = (camellia_sp1110[(io[1] & 255)]) ^ (camellia_sp0222[((io[1] >> 24) & 255)]) ^ (camellia_sp3033[((io[1] >> 16) & 255)]) ^ (camellia_sp4404[((io[1] >> 8) & 255)]);
    il = (camellia_sp1110[((io[0] >> 24) & 255)]) ^ (camellia_sp0222[((io[0] >> 16) & 255)]) ^ (camellia_sp3033[((io[0] >> 8) & 255)]) ^ (camellia_sp4404[(io[0] & 255)]);
    il ^= (subkey[(2) * 2]);
    ir ^= (subkey[(2) * 2 + 1]);
    ir ^= il;
    il = (((il) >> 8) + ((il) << 24));
    il ^= ir;
    io[2] ^= ir;
    io[3] ^= il;
  } while (0);
  do {
    ir = (camellia_sp1110[(io[3] & 255)]) ^ (camellia_sp0222[((io[3] >> 24) & 255)]) ^ (camellia_sp3033[((io[3] >> 16) & 255)]) ^ (camellia_sp4404[((io[3] >> 8) & 255)]);
    il = (camellia_sp1110[((io[2] >> 24) & 255)]) ^ (camellia_sp0222[((io[2] >> 16) & 255)]) ^ (camellia_sp3033[((io[2] >> 8) & 255)]) ^ (camellia_sp4404[(io[2] & 255)]);
    il ^= (subkey[(3) * 2]);
    ir ^= (subkey[(3) * 2 + 1]);
    ir ^= il;
    il = (((il) >> 8) + ((il) << 24));
    il ^= ir;
    io[0] ^= ir;
    io[1] ^= il;
  } while (0);
  do {
    ir = (camellia_sp1110[(io[1] & 255)]) ^ (camellia_sp0222[((io[1] >> 24) & 255)]) ^ (camellia_sp3033[((io[1] >> 16) & 255)]) ^ (camellia_sp4404[((io[1] >> 8) & 255)]);
    il = (camellia_sp1110[((io[0] >> 24) & 255)]) ^ (camellia_sp0222[((io[0] >> 16) & 255)]) ^ (camellia_sp3033[((io[0] >> 8) & 255)]) ^ (camellia_sp4404[(io[0] & 255)]);
    il ^= (subkey[(4) * 2]);
    ir ^= (subkey[(4) * 2 + 1]);
    ir ^= il;
    il = (((il) >> 8) + ((il) << 24));
    il ^= ir;
    io[2] ^= ir;
    io[3] ^= il;
  } while (0);
  do {
    ir = (camellia_sp1110[(io[3] & 255)]) ^ (camellia_sp0222[((io[3] >> 24) & 255)]) ^ (camellia_sp3033[((io[3] >> 16) & 255)]) ^ (camellia_sp4404[((io[3] >> 8) & 255)]);
    il = (camellia_sp1110[((io[2] >> 24) & 255)]) ^ (camellia_sp0222[((io[2] >> 16) & 255)]) ^ (camellia_sp3033[((io[2] >> 8) & 255)]) ^ (camellia_sp4404[(io[2] & 255)]);
    il ^= (subkey[(5) * 2]);
    ir ^= (subkey[(5) * 2 + 1]);
    ir ^= il;
    il = (((il) >> 8) + ((il) << 24));
    il ^= ir;
    io[0] ^= ir;
    io[1] ^= il;
  } while (0);
  do {
    ir = (camellia_sp1110[(io[1] & 255)]) ^ (camellia_sp0222[((io[1] >> 24) & 255)]) ^ (camellia_sp3033[((io[1] >> 16) & 255)]) ^ (camellia_sp4404[((io[1] >> 8) & 255)]);
    il = (camellia_sp1110[((io[0] >> 24) & 255)]) ^ (camellia_sp0222[((io[0] >> 16) & 255)]) ^ (camellia_sp3033[((io[0] >> 8) & 255)]) ^ (camellia_sp4404[(io[0] & 255)]);
    il ^= (subkey[(6) * 2]);
    ir ^= (subkey[(6) * 2 + 1]);
    ir ^= il;
    il = (((il) >> 8) + ((il) << 24));
    il ^= ir;
    io[2] ^= ir;
    io[3] ^= il;
  } while (0);
  do {
    ir = (camellia_sp1110[(io[3] & 255)]) ^ (camellia_sp0222[((io[3] >> 24) & 255)]) ^ (camellia_sp3033[((io[3] >> 16) & 255)]) ^ (camellia_sp4404[((io[3] >> 8) & 255)]);
    il = (camellia_sp1110[((io[2] >> 24) & 255)]) ^ (camellia_sp0222[((io[2] >> 16) & 255)]) ^ (camellia_sp3033[((io[2] >> 8) & 255)]) ^ (camellia_sp4404[(io[2] & 255)]);
    il ^= (subkey[(7) * 2]);
    ir ^= (subkey[(7) * 2 + 1]);
    ir ^= il;
    il = (((il) >> 8) + ((il) << 24));
    il ^= ir;
    io[0] ^= ir;
    io[1] ^= il;
  } while (0);
  do {
    t0 = (subkey[(8) * 2]);
    t0 &= io[0];
    io[1] ^= (((t0) << 1) + ((t0) >> 31));
    t1 = (subkey[(8) * 2 + 1]);
    t1 |= io[1];
    io[0] ^= t1;
    il = (subkey[(9) * 2 + 1]);
    il |= io[3];
    io[2] ^= il;
    ir = (subkey[(9) * 2]);
    ir &= io[2];
    io[3] ^= (((ir) << 1) + ((ir) >> 31));
  } while (0);
  do {
    ir = (camellia_sp1110[(io[1] & 255)]) ^ (camellia_sp0222[((io[1] >> 24) & 255)]) ^ (camellia_sp3033[((io[1] >> 16) & 255)]) ^ (camellia_sp4404[((io[1] >> 8) & 255)]);
    il = (camellia_sp1110[((io[0] >> 24) & 255)]) ^ (camellia_sp0222[((io[0] >> 16) & 255)]) ^ (camellia_sp3033[((io[0] >> 8) & 255)]) ^ (camellia_sp4404[(io[0] & 255)]);
    il ^= (subkey[(10) * 2]);
    ir ^= (subkey[(10) * 2 + 1]);
    ir ^= il;
    il = (((il) >> 8) + ((il) << 24));
    il ^= ir;
    io[2] ^= ir;
    io[3] ^= il;
  } while (0);
  do {
    ir = (camellia_sp1110[(io[3] & 255)]) ^ (camellia_sp0222[((io[3] >> 24) & 255)]) ^ (camellia_sp3033[((io[3] >> 16) & 255)]) ^ (camellia_sp4404[((io[3] >> 8) & 255)]);
    il = (camellia_sp1110[((io[2] >> 24) & 255)]) ^ (camellia_sp0222[((io[2] >> 16) & 255)]) ^ (camellia_sp3033[((io[2] >> 8) & 255)]) ^ (camellia_sp4404[(io[2] & 255)]);
    il ^= (subkey[(11) * 2]);
    ir ^= (subkey[(11) * 2 + 1]);
    ir ^= il;
    il = (((il) >> 8) + ((il) << 24));
    il ^= ir;
    io[0] ^= ir;
    io[1] ^= il;
  } while (0);
  do {
    ir = (camellia_sp1110[(io[1] & 255)]) ^ (camellia_sp0222[((io[1] >> 24) & 255)]) ^ (camellia_sp3033[((io[1] >> 16) & 255)]) ^ (camellia_sp4404[((io[1] >> 8) & 255)]);
    il = (camellia_sp1110[((io[0] >> 24) & 255)]) ^ (camellia_sp0222[((io[0] >> 16) & 255)]) ^ (camellia_sp3033[((io[0] >> 8) & 255)]) ^ (camellia_sp4404[(io[0] & 255)]);
    il ^= (subkey[(12) * 2]);
    ir ^= (subkey[(12) * 2 + 1]);
    ir ^= il;
    il = (((il) >> 8) + ((il) << 24));
    il ^= ir;
    io[2] ^= ir;
    io[3] ^= il;
  } while (0);
  do {
    ir = (camellia_sp1110[(io[3] & 255)]) ^ (camellia_sp0222[((io[3] >> 24) & 255)]) ^ (camellia_sp3033[((io[3] >> 16) & 255)]) ^ (camellia_sp4404[((io[3] >> 8) & 255)]);
    il = (camellia_sp1110[((io[2] >> 24) & 255)]) ^ (camellia_sp0222[((io[2] >> 16) & 255)]) ^ (camellia_sp3033[((io[2] >> 8) & 255)]) ^ (camellia_sp4404[(io[2] & 255)]);
    il ^= (subkey[(13) * 2]);
    ir ^= (subkey[(13) * 2 + 1]);
    ir ^= il;
    il = (((il) >> 8) + ((il) << 24));
    il ^= ir;
    io[0] ^= ir;
    io[1] ^= il;
  } while (0);
  do {
    ir = (camellia_sp1110[(io[1] & 255)]) ^ (camellia_sp0222[((io[1] >> 24) & 255)]) ^ (camellia_sp3033[((io[1] >> 16) & 255)]) ^ (camellia_sp4404[((io[1] >> 8) & 255)]);
    il = (camellia_sp1110[((io[0] >> 24) & 255)]) ^ (camellia_sp0222[((io[0] >> 16) & 255)]) ^ (camellia_sp3033[((io[0] >> 8) & 255)]) ^ (camellia_sp4404[(io[0] & 255)]);
    il ^= (subkey[(14) * 2]);
    ir ^= (subkey[(14) * 2 + 1]);
    ir ^= il;
    il = (((il) >> 8) + ((il) << 24));
    il ^= ir;
    io[2] ^= ir;
    io[3] ^= il;
  } while (0);
  do {
    ir = (camellia_sp1110[(io[3] & 255)]) ^ (camellia_sp0222[((io[3] >> 24) & 255)]) ^ (camellia_sp3033[((io[3] >> 16) & 255)]) ^ (camellia_sp4404[((io[3] >> 8) & 255)]);
    il = (camellia_sp1110[((io[2] >> 24) & 255)]) ^ (camellia_sp0222[((io[2] >> 16) & 255)]) ^ (camellia_sp3033[((io[2] >> 8) & 255)]) ^ (camellia_sp4404[(io[2] & 255)]);
    il ^= (subkey[(15) * 2]);
    ir ^= (subkey[(15) * 2 + 1]);
    ir ^= il;
    il = (((il) >> 8) + ((il) << 24));
    il ^= ir;
    io[0] ^= ir;
    io[1] ^= il;
  } while (0);
  do {
    t0 = (subkey[(16) * 2]);
    t0 &= io[0];
    io[1] ^= (((t0) << 1) + ((t0) >> 31));
    t1 = (subkey[(16) * 2 + 1]);
    t1 |= io[1];
    io[0] ^= t1;
    il = (subkey[(17) * 2 + 1]);
    il |= io[3];
    io[2] ^= il;
    ir = (subkey[(17) * 2]);
    ir &= io[2];
    io[3] ^= (((ir) << 1) + ((ir) >> 31));
  } while (0);
  do {
    ir = (camellia_sp1110[(io[1] & 255)]) ^ (camellia_sp0222[((io[1] >> 24) & 255)]) ^ (camellia_sp3033[((io[1] >> 16) & 255)]) ^ (camellia_sp4404[((io[1] >> 8) & 255)]);
    il = (camellia_sp1110[((io[0] >> 24) & 255)]) ^ (camellia_sp0222[((io[0] >> 16) & 255)]) ^ (camellia_sp3033[((io[0] >> 8) & 255)]) ^ (camellia_sp4404[(io[0] & 255)]);
    il ^= (subkey[(18) * 2]);
    ir ^= (subkey[(18) * 2 + 1]);
    ir ^= il;
    il = (((il) >> 8) + ((il) << 24));
    il ^= ir;
    io[2] ^= ir;
    io[3] ^= il;
  } while (0);
  do {
    ir = (camellia_sp1110[(io[3] & 255)]) ^ (camellia_sp0222[((io[3] >> 24) & 255)]) ^ (camellia_sp3033[((io[3] >> 16) & 255)]) ^ (camellia_sp4404[((io[3] >> 8) & 255)]);
    il = (camellia_sp1110[((io[2] >> 24) & 255)]) ^ (camellia_sp0222[((io[2] >> 16) & 255)]) ^ (camellia_sp3033[((io[2] >> 8) & 255)]) ^ (camellia_sp4404[(io[2] & 255)]);
    il ^= (subkey[(19) * 2]);
    ir ^= (subkey[(19) * 2 + 1]);
    ir ^= il;
    il = (((il) >> 8) + ((il) << 24));
    il ^= ir;
    io[0] ^= ir;
    io[1] ^= il;
  } while (0);
  do {
    ir = (camellia_sp1110[(io[1] & 255)]) ^ (camellia_sp0222[((io[1] >> 24) & 255)]) ^ (camellia_sp3033[((io[1] >> 16) & 255)]) ^ (camellia_sp4404[((io[1] >> 8) & 255)]);
    il = (camellia_sp1110[((io[0] >> 24) & 255)]) ^ (camellia_sp0222[((io[0] >> 16) & 255)]) ^ (camellia_sp3033[((io[0] >> 8) & 255)]) ^ (camellia_sp4404[(io[0] & 255)]);
    il ^= (subkey[(20) * 2]);
    ir ^= (subkey[(20) * 2 + 1]);
    ir ^= il;
    il = (((il) >> 8) + ((il) << 24));
    il ^= ir;
    io[2] ^= ir;
    io[3] ^= il;
  } while (0);
  do {
    ir = (camellia_sp1110[(io[3] & 255)]) ^ (camellia_sp0222[((io[3] >> 24) & 255)]) ^ (camellia_sp3033[((io[3] >> 16) & 255)]) ^ (camellia_sp4404[((io[3] >> 8) & 255)]);
    il = (camellia_sp1110[((io[2] >> 24) & 255)]) ^ (camellia_sp0222[((io[2] >> 16) & 255)]) ^ (camellia_sp3033[((io[2] >> 8) & 255)]) ^ (camellia_sp4404[(io[2] & 255)]);
    il ^= (subkey[(21) * 2]);
    ir ^= (subkey[(21) * 2 + 1]);
    ir ^= il;
    il = (((il) >> 8) + ((il) << 24));
    il ^= ir;
    io[0] ^= ir;
    io[1] ^= il;
  } while (0);
  do {
    ir = (camellia_sp1110[(io[1] & 255)]) ^ (camellia_sp0222[((io[1] >> 24) & 255)]) ^ (camellia_sp3033[((io[1] >> 16) & 255)]) ^ (camellia_sp4404[((io[1] >> 8) & 255)]);
    il = (camellia_sp1110[((io[0] >> 24) & 255)]) ^ (camellia_sp0222[((io[0] >> 16) & 255)]) ^ (camellia_sp3033[((io[0] >> 8) & 255)]) ^ (camellia_sp4404[(io[0] & 255)]);
    il ^= (subkey[(22) * 2]);
    ir ^= (subkey[(22) * 2 + 1]);
    ir ^= il;
    il = (((il) >> 8) + ((il) << 24));
    il ^= ir;
    io[2] ^= ir;
    io[3] ^= il;
  } while (0);
  do {
    ir = (camellia_sp1110[(io[3] & 255)]) ^ (camellia_sp0222[((io[3] >> 24) & 255)]) ^ (camellia_sp3033[((io[3] >> 16) & 255)]) ^ (camellia_sp4404[((io[3] >> 8) & 255)]);
    il = (camellia_sp1110[((io[2] >> 24) & 255)]) ^ (camellia_sp0222[((io[2] >> 16) & 255)]) ^ (camellia_sp3033[((io[2] >> 8) & 255)]) ^ (camellia_sp4404[(io[2] & 255)]);
    il ^= (subkey[(23) * 2]);
    ir ^= (subkey[(23) * 2 + 1]);
    ir ^= il;
    il = (((il) >> 8) + ((il) << 24));
    il ^= ir;
    io[0] ^= ir;
    io[1] ^= il;
  } while (0);
  do {
    t0 = (subkey[(24) * 2]);
    t0 &= io[0];
    io[1] ^= (((t0) << 1) + ((t0) >> 31));
    t1 = (subkey[(24) * 2 + 1]);
    t1 |= io[1];
    io[0] ^= t1;
    il = (subkey[(25) * 2 + 1]);
    il |= io[3];
    io[2] ^= il;
    ir = (subkey[(25) * 2]);
    ir &= io[2];
    io[3] ^= (((ir) << 1) + ((ir) >> 31));
  } while (0);
  do {
    ir = (camellia_sp1110[(io[1] & 255)]) ^ (camellia_sp0222[((io[1] >> 24) & 255)]) ^ (camellia_sp3033[((io[1] >> 16) & 255)]) ^ (camellia_sp4404[((io[1] >> 8) & 255)]);
    il = (camellia_sp1110[((io[0] >> 24) & 255)]) ^ (camellia_sp0222[((io[0] >> 16) & 255)]) ^ (camellia_sp3033[((io[0] >> 8) & 255)]) ^ (camellia_sp4404[(io[0] & 255)]);
    il ^= (subkey[(26) * 2]);
    ir ^= (subkey[(26) * 2 + 1]);
    ir ^= il;
    il = (((il) >> 8) + ((il) << 24));
    il ^= ir;
    io[2] ^= ir;
    io[3] ^= il;
  } while (0);
  do {
    ir = (camellia_sp1110[(io[3] & 255)]) ^ (camellia_sp0222[((io[3] >> 24) & 255)]) ^ (camellia_sp3033[((io[3] >> 16) & 255)]) ^ (camellia_sp4404[((io[3] >> 8) & 255)]);
    il = (camellia_sp1110[((io[2] >> 24) & 255)]) ^ (camellia_sp0222[((io[2] >> 16) & 255)]) ^ (camellia_sp3033[((io[2] >> 8) & 255)]) ^ (camellia_sp4404[(io[2] & 255)]);
    il ^= (subkey[(27) * 2]);
    ir ^= (subkey[(27) * 2 + 1]);
    ir ^= il;
    il = (((il) >> 8) + ((il) << 24));
    il ^= ir;
    io[0] ^= ir;
    io[1] ^= il;
  } while (0);
  do {
    ir = (camellia_sp1110[(io[1] & 255)]) ^ (camellia_sp0222[((io[1] >> 24) & 255)]) ^ (camellia_sp3033[((io[1] >> 16) & 255)]) ^ (camellia_sp4404[((io[1] >> 8) & 255)]);
    il = (camellia_sp1110[((io[0] >> 24) & 255)]) ^ (camellia_sp0222[((io[0] >> 16) & 255)]) ^ (camellia_sp3033[((io[0] >> 8) & 255)]) ^ (camellia_sp4404[(io[0] & 255)]);
    il ^= (subkey[(28) * 2]);
    ir ^= (subkey[(28) * 2 + 1]);
    ir ^= il;
    il = (((il) >> 8) + ((il) << 24));
    il ^= ir;
    io[2] ^= ir;
    io[3] ^= il;
  } while (0);
  do {
    ir = (camellia_sp1110[(io[3] & 255)]) ^ (camellia_sp0222[((io[3] >> 24) & 255)]) ^ (camellia_sp3033[((io[3] >> 16) & 255)]) ^ (camellia_sp4404[((io[3] >> 8) & 255)]);
    il = (camellia_sp1110[((io[2] >> 24) & 255)]) ^ (camellia_sp0222[((io[2] >> 16) & 255)]) ^ (camellia_sp3033[((io[2] >> 8) & 255)]) ^ (camellia_sp4404[(io[2] & 255)]);
    il ^= (subkey[(29) * 2]);
    ir ^= (subkey[(29) * 2 + 1]);
    ir ^= il;
    il = (((il) >> 8) + ((il) << 24));
    il ^= ir;
    io[0] ^= ir;
    io[1] ^= il;
  } while (0);
  do {
    ir = (camellia_sp1110[(io[1] & 255)]) ^ (camellia_sp0222[((io[1] >> 24) & 255)]) ^ (camellia_sp3033[((io[1] >> 16) & 255)]) ^ (camellia_sp4404[((io[1] >> 8) & 255)]);
    il = (camellia_sp1110[((io[0] >> 24) & 255)]) ^ (camellia_sp0222[((io[0] >> 16) & 255)]) ^ (camellia_sp3033[((io[0] >> 8) & 255)]) ^ (camellia_sp4404[(io[0] & 255)]);
    il ^= (subkey[(30) * 2]);
    ir ^= (subkey[(30) * 2 + 1]);
    ir ^= il;
    il = (((il) >> 8) + ((il) << 24));
    il ^= ir;
    io[2] ^= ir;
    io[3] ^= il;
  } while (0);
  do {
    ir = (camellia_sp1110[(io[3] & 255)]) ^ (camellia_sp0222[((io[3] >> 24) & 255)]) ^ (camellia_sp3033[((io[3] >> 16) & 255)]) ^ (camellia_sp4404[((io[3] >> 8) & 255)]);
    il = (camellia_sp1110[((io[2] >> 24) & 255)]) ^ (camellia_sp0222[((io[2] >> 16) & 255)]) ^ (camellia_sp3033[((io[2] >> 8) & 255)]) ^ (camellia_sp4404[(io[2] & 255)]);
    il ^= (subkey[(31) * 2]);
    ir ^= (subkey[(31) * 2 + 1]);
    ir ^= il;
    il = (((il) >> 8) + ((il) << 24));
    il ^= ir;
    io[0] ^= ir;
    io[1] ^= il;
  } while (0);
  io[2] ^= (subkey[(32) * 2]);
  io[3] ^= (subkey[(32) * 2 + 1]);
  t0 = io[0];
  t1 = io[1];
  io[0] = io[2];
  io[1] = io[3];
  io[2] = t0;
  io[3] = t1;
  return;
}

c_fn void k5_camellia_decrypt256(const u32 * subkey, u32 * io) {
  u32 il;
  u32 ir;
  u32 t0;
  u32 t1;
  io[0] ^= (subkey[(32) * 2]);
  io[1] ^= (subkey[(32) * 2 + 1]);
  do {
    ir = (camellia_sp1110[(io[1] & 255)]) ^ (camellia_sp0222[((io[1] >> 24) & 255)]) ^ (camellia_sp3033[((io[1] >> 16) & 255)]) ^ (camellia_sp4404[((io[1] >> 8) & 255)]);
    il = (camellia_sp1110[((io[0] >> 24) & 255)]) ^ (camellia_sp0222[((io[0] >> 16) & 255)]) ^ (camellia_sp3033[((io[0] >> 8) & 255)]) ^ (camellia_sp4404[(io[0] & 255)]);
    il ^= (subkey[(31) * 2]);
    ir ^= (subkey[(31) * 2 + 1]);
    ir ^= il;
    il = (((il) >> 8) + ((il) << 24));
    il ^= ir;
    io[2] ^= ir;
    io[3] ^= il;
  } while (0);
  do {
    ir = (camellia_sp1110[(io[3] & 255)]) ^ (camellia_sp0222[((io[3] >> 24) & 255)]) ^ (camellia_sp3033[((io[3] >> 16) & 255)]) ^ (camellia_sp4404[((io[3] >> 8) & 255)]);
    il = (camellia_sp1110[((io[2] >> 24) & 255)]) ^ (camellia_sp0222[((io[2] >> 16) & 255)]) ^ (camellia_sp3033[((io[2] >> 8) & 255)]) ^ (camellia_sp4404[(io[2] & 255)]);
    il ^= (subkey[(30) * 2]);
    ir ^= (subkey[(30) * 2 + 1]);
    ir ^= il;
    il = (((il) >> 8) + ((il) << 24));
    il ^= ir;
    io[0] ^= ir;
    io[1] ^= il;
  } while (0);
  do {
    ir = (camellia_sp1110[(io[1] & 255)]) ^ (camellia_sp0222[((io[1] >> 24) & 255)]) ^ (camellia_sp3033[((io[1] >> 16) & 255)]) ^ (camellia_sp4404[((io[1] >> 8) & 255)]);
    il = (camellia_sp1110[((io[0] >> 24) & 255)]) ^ (camellia_sp0222[((io[0] >> 16) & 255)]) ^ (camellia_sp3033[((io[0] >> 8) & 255)]) ^ (camellia_sp4404[(io[0] & 255)]);
    il ^= (subkey[(29) * 2]);
    ir ^= (subkey[(29) * 2 + 1]);
    ir ^= il;
    il = (((il) >> 8) + ((il) << 24));
    il ^= ir;
    io[2] ^= ir;
    io[3] ^= il;
  } while (0);
  do {
    ir = (camellia_sp1110[(io[3] & 255)]) ^ (camellia_sp0222[((io[3] >> 24) & 255)]) ^ (camellia_sp3033[((io[3] >> 16) & 255)]) ^ (camellia_sp4404[((io[3] >> 8) & 255)]);
    il = (camellia_sp1110[((io[2] >> 24) & 255)]) ^ (camellia_sp0222[((io[2] >> 16) & 255)]) ^ (camellia_sp3033[((io[2] >> 8) & 255)]) ^ (camellia_sp4404[(io[2] & 255)]);
    il ^= (subkey[(28) * 2]);
    ir ^= (subkey[(28) * 2 + 1]);
    ir ^= il;
    il = (((il) >> 8) + ((il) << 24));
    il ^= ir;
    io[0] ^= ir;
    io[1] ^= il;
  } while (0);
  do {
    ir = (camellia_sp1110[(io[1] & 255)]) ^ (camellia_sp0222[((io[1] >> 24) & 255)]) ^ (camellia_sp3033[((io[1] >> 16) & 255)]) ^ (camellia_sp4404[((io[1] >> 8) & 255)]);
    il = (camellia_sp1110[((io[0] >> 24) & 255)]) ^ (camellia_sp0222[((io[0] >> 16) & 255)]) ^ (camellia_sp3033[((io[0] >> 8) & 255)]) ^ (camellia_sp4404[(io[0] & 255)]);
    il ^= (subkey[(27) * 2]);
    ir ^= (subkey[(27) * 2 + 1]);
    ir ^= il;
    il = (((il) >> 8) + ((il) << 24));
    il ^= ir;
    io[2] ^= ir;
    io[3] ^= il;
  } while (0);
  do {
    ir = (camellia_sp1110[(io[3] & 255)]) ^ (camellia_sp0222[((io[3] >> 24) & 255)]) ^ (camellia_sp3033[((io[3] >> 16) & 255)]) ^ (camellia_sp4404[((io[3] >> 8) & 255)]);
    il = (camellia_sp1110[((io[2] >> 24) & 255)]) ^ (camellia_sp0222[((io[2] >> 16) & 255)]) ^ (camellia_sp3033[((io[2] >> 8) & 255)]) ^ (camellia_sp4404[(io[2] & 255)]);
    il ^= (subkey[(26) * 2]);
    ir ^= (subkey[(26) * 2 + 1]);
    ir ^= il;
    il = (((il) >> 8) + ((il) << 24));
    il ^= ir;
    io[0] ^= ir;
    io[1] ^= il;
  } while (0);
  do {
    t0 = (subkey[(25) * 2]);
    t0 &= io[0];
    io[1] ^= (((t0) << 1) + ((t0) >> 31));
    t1 = (subkey[(25) * 2 + 1]);
    t1 |= io[1];
    io[0] ^= t1;
    il = (subkey[(24) * 2 + 1]);
    il |= io[3];
    io[2] ^= il;
    ir = (subkey[(24) * 2]);
    ir &= io[2];
    io[3] ^= (((ir) << 1) + ((ir) >> 31));
  } while (0);
  do {
    ir = (camellia_sp1110[(io[1] & 255)]) ^ (camellia_sp0222[((io[1] >> 24) & 255)]) ^ (camellia_sp3033[((io[1] >> 16) & 255)]) ^ (camellia_sp4404[((io[1] >> 8) & 255)]);
    il = (camellia_sp1110[((io[0] >> 24) & 255)]) ^ (camellia_sp0222[((io[0] >> 16) & 255)]) ^ (camellia_sp3033[((io[0] >> 8) & 255)]) ^ (camellia_sp4404[(io[0] & 255)]);
    il ^= (subkey[(23) * 2]);
    ir ^= (subkey[(23) * 2 + 1]);
    ir ^= il;
    il = (((il) >> 8) + ((il) << 24));
    il ^= ir;
    io[2] ^= ir;
    io[3] ^= il;
  } while (0);
  do {
    ir = (camellia_sp1110[(io[3] & 255)]) ^ (camellia_sp0222[((io[3] >> 24) & 255)]) ^ (camellia_sp3033[((io[3] >> 16) & 255)]) ^ (camellia_sp4404[((io[3] >> 8) & 255)]);
    il = (camellia_sp1110[((io[2] >> 24) & 255)]) ^ (camellia_sp0222[((io[2] >> 16) & 255)]) ^ (camellia_sp3033[((io[2] >> 8) & 255)]) ^ (camellia_sp4404[(io[2] & 255)]);
    il ^= (subkey[(22) * 2]);
    ir ^= (subkey[(22) * 2 + 1]);
    ir ^= il;
    il = (((il) >> 8) + ((il) << 24));
    il ^= ir;
    io[0] ^= ir;
    io[1] ^= il;
  } while (0);
  do {
    ir = (camellia_sp1110[(io[1] & 255)]) ^ (camellia_sp0222[((io[1] >> 24) & 255)]) ^ (camellia_sp3033[((io[1] >> 16) & 255)]) ^ (camellia_sp4404[((io[1] >> 8) & 255)]);
    il = (camellia_sp1110[((io[0] >> 24) & 255)]) ^ (camellia_sp0222[((io[0] >> 16) & 255)]) ^ (camellia_sp3033[((io[0] >> 8) & 255)]) ^ (camellia_sp4404[(io[0] & 255)]);
    il ^= (subkey[(21) * 2]);
    ir ^= (subkey[(21) * 2 + 1]);
    ir ^= il;
    il = (((il) >> 8) + ((il) << 24));
    il ^= ir;
    io[2] ^= ir;
    io[3] ^= il;
  } while (0);
  do {
    ir = (camellia_sp1110[(io[3] & 255)]) ^ (camellia_sp0222[((io[3] >> 24) & 255)]) ^ (camellia_sp3033[((io[3] >> 16) & 255)]) ^ (camellia_sp4404[((io[3] >> 8) & 255)]);
    il = (camellia_sp1110[((io[2] >> 24) & 255)]) ^ (camellia_sp0222[((io[2] >> 16) & 255)]) ^ (camellia_sp3033[((io[2] >> 8) & 255)]) ^ (camellia_sp4404[(io[2] & 255)]);
    il ^= (subkey[(20) * 2]);
    ir ^= (subkey[(20) * 2 + 1]);
    ir ^= il;
    il = (((il) >> 8) + ((il) << 24));
    il ^= ir;
    io[0] ^= ir;
    io[1] ^= il;
  } while (0);
  do {
    ir = (camellia_sp1110[(io[1] & 255)]) ^ (camellia_sp0222[((io[1] >> 24) & 255)]) ^ (camellia_sp3033[((io[1] >> 16) & 255)]) ^ (camellia_sp4404[((io[1] >> 8) & 255)]);
    il = (camellia_sp1110[((io[0] >> 24) & 255)]) ^ (camellia_sp0222[((io[0] >> 16) & 255)]) ^ (camellia_sp3033[((io[0] >> 8) & 255)]) ^ (camellia_sp4404[(io[0] & 255)]);
    il ^= (subkey[(19) * 2]);
    ir ^= (subkey[(19) * 2 + 1]);
    ir ^= il;
    il = (((il) >> 8) + ((il) << 24));
    il ^= ir;
    io[2] ^= ir;
    io[3] ^= il;
  } while (0);
  do {
    ir = (camellia_sp1110[(io[3] & 255)]) ^ (camellia_sp0222[((io[3] >> 24) & 255)]) ^ (camellia_sp3033[((io[3] >> 16) & 255)]) ^ (camellia_sp4404[((io[3] >> 8) & 255)]);
    il = (camellia_sp1110[((io[2] >> 24) & 255)]) ^ (camellia_sp0222[((io[2] >> 16) & 255)]) ^ (camellia_sp3033[((io[2] >> 8) & 255)]) ^ (camellia_sp4404[(io[2] & 255)]);
    il ^= (subkey[(18) * 2]);
    ir ^= (subkey[(18) * 2 + 1]);
    ir ^= il;
    il = (((il) >> 8) + ((il) << 24));
    il ^= ir;
    io[0] ^= ir;
    io[1] ^= il;
  } while (0);
  do {
    t0 = (subkey[(17) * 2]);
    t0 &= io[0];
    io[1] ^= (((t0) << 1) + ((t0) >> 31));
    t1 = (subkey[(17) * 2 + 1]);
    t1 |= io[1];
    io[0] ^= t1;
    il = (subkey[(16) * 2 + 1]);
    il |= io[3];
    io[2] ^= il;
    ir = (subkey[(16) * 2]);
    ir &= io[2];
    io[3] ^= (((ir) << 1) + ((ir) >> 31));
  } while (0);
  do {
    ir = (camellia_sp1110[(io[1] & 255)]) ^ (camellia_sp0222[((io[1] >> 24) & 255)]) ^ (camellia_sp3033[((io[1] >> 16) & 255)]) ^ (camellia_sp4404[((io[1] >> 8) & 255)]);
    il = (camellia_sp1110[((io[0] >> 24) & 255)]) ^ (camellia_sp0222[((io[0] >> 16) & 255)]) ^ (camellia_sp3033[((io[0] >> 8) & 255)]) ^ (camellia_sp4404[(io[0] & 255)]);
    il ^= (subkey[(15) * 2]);
    ir ^= (subkey[(15) * 2 + 1]);
    ir ^= il;
    il = (((il) >> 8) + ((il) << 24));
    il ^= ir;
    io[2] ^= ir;
    io[3] ^= il;
  } while (0);
  do {
    ir = (camellia_sp1110[(io[3] & 255)]) ^ (camellia_sp0222[((io[3] >> 24) & 255)]) ^ (camellia_sp3033[((io[3] >> 16) & 255)]) ^ (camellia_sp4404[((io[3] >> 8) & 255)]);
    il = (camellia_sp1110[((io[2] >> 24) & 255)]) ^ (camellia_sp0222[((io[2] >> 16) & 255)]) ^ (camellia_sp3033[((io[2] >> 8) & 255)]) ^ (camellia_sp4404[(io[2] & 255)]);
    il ^= (subkey[(14) * 2]);
    ir ^= (subkey[(14) * 2 + 1]);
    ir ^= il;
    il = (((il) >> 8) + ((il) << 24));
    il ^= ir;
    io[0] ^= ir;
    io[1] ^= il;
  } while (0);
  do {
    ir = (camellia_sp1110[(io[1] & 255)]) ^ (camellia_sp0222[((io[1] >> 24) & 255)]) ^ (camellia_sp3033[((io[1] >> 16) & 255)]) ^ (camellia_sp4404[((io[1] >> 8) & 255)]);
    il = (camellia_sp1110[((io[0] >> 24) & 255)]) ^ (camellia_sp0222[((io[0] >> 16) & 255)]) ^ (camellia_sp3033[((io[0] >> 8) & 255)]) ^ (camellia_sp4404[(io[0] & 255)]);
    il ^= (subkey[(13) * 2]);
    ir ^= (subkey[(13) * 2 + 1]);
    ir ^= il;
    il = (((il) >> 8) + ((il) << 24));
    il ^= ir;
    io[2] ^= ir;
    io[3] ^= il;
  } while (0);
  do {
    ir = (camellia_sp1110[(io[3] & 255)]) ^ (camellia_sp0222[((io[3] >> 24) & 255)]) ^ (camellia_sp3033[((io[3] >> 16) & 255)]) ^ (camellia_sp4404[((io[3] >> 8) & 255)]);
    il = (camellia_sp1110[((io[2] >> 24) & 255)]) ^ (camellia_sp0222[((io[2] >> 16) & 255)]) ^ (camellia_sp3033[((io[2] >> 8) & 255)]) ^ (camellia_sp4404[(io[2] & 255)]);
    il ^= (subkey[(12) * 2]);
    ir ^= (subkey[(12) * 2 + 1]);
    ir ^= il;
    il = (((il) >> 8) + ((il) << 24));
    il ^= ir;
    io[0] ^= ir;
    io[1] ^= il;
  } while (0);
  do {
    ir = (camellia_sp1110[(io[1] & 255)]) ^ (camellia_sp0222[((io[1] >> 24) & 255)]) ^ (camellia_sp3033[((io[1] >> 16) & 255)]) ^ (camellia_sp4404[((io[1] >> 8) & 255)]);
    il = (camellia_sp1110[((io[0] >> 24) & 255)]) ^ (camellia_sp0222[((io[0] >> 16) & 255)]) ^ (camellia_sp3033[((io[0] >> 8) & 255)]) ^ (camellia_sp4404[(io[0] & 255)]);
    il ^= (subkey[(11) * 2]);
    ir ^= (subkey[(11) * 2 + 1]);
    ir ^= il;
    il = (((il) >> 8) + ((il) << 24));
    il ^= ir;
    io[2] ^= ir;
    io[3] ^= il;
  } while (0);
  do {
    ir = (camellia_sp1110[(io[3] & 255)]) ^ (camellia_sp0222[((io[3] >> 24) & 255)]) ^ (camellia_sp3033[((io[3] >> 16) & 255)]) ^ (camellia_sp4404[((io[3] >> 8) & 255)]);
    il = (camellia_sp1110[((io[2] >> 24) & 255)]) ^ (camellia_sp0222[((io[2] >> 16) & 255)]) ^ (camellia_sp3033[((io[2] >> 8) & 255)]) ^ (camellia_sp4404[(io[2] & 255)]);
    il ^= (subkey[(10) * 2]);
    ir ^= (subkey[(10) * 2 + 1]);
    ir ^= il;
    il = (((il) >> 8) + ((il) << 24));
    il ^= ir;
    io[0] ^= ir;
    io[1] ^= il;
  } while (0);
  do {
    t0 = (subkey[(9) * 2]);
    t0 &= io[0];
    io[1] ^= (((t0) << 1) + ((t0) >> 31));
    t1 = (subkey[(9) * 2 + 1]);
    t1 |= io[1];
    io[0] ^= t1;
    il = (subkey[(8) * 2 + 1]);
    il |= io[3];
    io[2] ^= il;
    ir = (subkey[(8) * 2]);
    ir &= io[2];
    io[3] ^= (((ir) << 1) + ((ir) >> 31));
  } while (0);
  do {
    ir = (camellia_sp1110[(io[1] & 255)]) ^ (camellia_sp0222[((io[1] >> 24) & 255)]) ^ (camellia_sp3033[((io[1] >> 16) & 255)]) ^ (camellia_sp4404[((io[1] >> 8) & 255)]);
    il = (camellia_sp1110[((io[0] >> 24) & 255)]) ^ (camellia_sp0222[((io[0] >> 16) & 255)]) ^ (camellia_sp3033[((io[0] >> 8) & 255)]) ^ (camellia_sp4404[(io[0] & 255)]);
    il ^= (subkey[(7) * 2]);
    ir ^= (subkey[(7) * 2 + 1]);
    ir ^= il;
    il = (((il) >> 8) + ((il) << 24));
    il ^= ir;
    io[2] ^= ir;
    io[3] ^= il;
  } while (0);
  do {
    ir = (camellia_sp1110[(io[3] & 255)]) ^ (camellia_sp0222[((io[3] >> 24) & 255)]) ^ (camellia_sp3033[((io[3] >> 16) & 255)]) ^ (camellia_sp4404[((io[3] >> 8) & 255)]);
    il = (camellia_sp1110[((io[2] >> 24) & 255)]) ^ (camellia_sp0222[((io[2] >> 16) & 255)]) ^ (camellia_sp3033[((io[2] >> 8) & 255)]) ^ (camellia_sp4404[(io[2] & 255)]);
    il ^= (subkey[(6) * 2]);
    ir ^= (subkey[(6) * 2 + 1]);
    ir ^= il;
    il = (((il) >> 8) + ((il) << 24));
    il ^= ir;
    io[0] ^= ir;
    io[1] ^= il;
  } while (0);
  do {
    ir = (camellia_sp1110[(io[1] & 255)]) ^ (camellia_sp0222[((io[1] >> 24) & 255)]) ^ (camellia_sp3033[((io[1] >> 16) & 255)]) ^ (camellia_sp4404[((io[1] >> 8) & 255)]);
    il = (camellia_sp1110[((io[0] >> 24) & 255)]) ^ (camellia_sp0222[((io[0] >> 16) & 255)]) ^ (camellia_sp3033[((io[0] >> 8) & 255)]) ^ (camellia_sp4404[(io[0] & 255)]);
    il ^= (subkey[(5) * 2]);
    ir ^= (subkey[(5) * 2 + 1]);
    ir ^= il;
    il = (((il) >> 8) + ((il) << 24));
    il ^= ir;
    io[2] ^= ir;
    io[3] ^= il;
  } while (0);
  do {
    ir = (camellia_sp1110[(io[3] & 255)]) ^ (camellia_sp0222[((io[3] >> 24) & 255)]) ^ (camellia_sp3033[((io[3] >> 16) & 255)]) ^ (camellia_sp4404[((io[3] >> 8) & 255)]);
    il = (camellia_sp1110[((io[2] >> 24) & 255)]) ^ (camellia_sp0222[((io[2] >> 16) & 255)]) ^ (camellia_sp3033[((io[2] >> 8) & 255)]) ^ (camellia_sp4404[(io[2] & 255)]);
    il ^= (subkey[(4) * 2]);
    ir ^= (subkey[(4) * 2 + 1]);
    ir ^= il;
    il = (((il) >> 8) + ((il) << 24));
    il ^= ir;
    io[0] ^= ir;
    io[1] ^= il;
  } while (0);
  do {
    ir = (camellia_sp1110[(io[1] & 255)]) ^ (camellia_sp0222[((io[1] >> 24) & 255)]) ^ (camellia_sp3033[((io[1] >> 16) & 255)]) ^ (camellia_sp4404[((io[1] >> 8) & 255)]);
    il = (camellia_sp1110[((io[0] >> 24) & 255)]) ^ (camellia_sp0222[((io[0] >> 16) & 255)]) ^ (camellia_sp3033[((io[0] >> 8) & 255)]) ^ (camellia_sp4404[(io[0] & 255)]);
    il ^= (subkey[(3) * 2]);
    ir ^= (subkey[(3) * 2 + 1]);
    ir ^= il;
    il = (((il) >> 8) + ((il) << 24));
    il ^= ir;
    io[2] ^= ir;
    io[3] ^= il;
  } while (0);
  do {
    ir = (camellia_sp1110[(io[3] & 255)]) ^ (camellia_sp0222[((io[3] >> 24) & 255)]) ^ (camellia_sp3033[((io[3] >> 16) & 255)]) ^ (camellia_sp4404[((io[3] >> 8) & 255)]);
    il = (camellia_sp1110[((io[2] >> 24) & 255)]) ^ (camellia_sp0222[((io[2] >> 16) & 255)]) ^ (camellia_sp3033[((io[2] >> 8) & 255)]) ^ (camellia_sp4404[(io[2] & 255)]);
    il ^= (subkey[(2) * 2]);
    ir ^= (subkey[(2) * 2 + 1]);
    ir ^= il;
    il = (((il) >> 8) + ((il) << 24));
    il ^= ir;
    io[0] ^= ir;
    io[1] ^= il;
  } while (0);
  io[2] ^= (subkey[(0) * 2]);
  io[3] ^= (subkey[(0) * 2 + 1]);
  t0 = io[0];
  t1 = io[1];
  io[0] = io[2];
  io[1] = io[3];
  io[2] = t0;
  io[3] = t1;
  return;
}

c_fn void k5_Camellia_Ekeygen(const int keyBitLength, const unsigned char * rawKey, unsigned int * keyTable) {
  switch (keyBitLength) {
  case 128:
    k5_camellia_setup128(rawKey, keyTable);
  break;
  case 192:
    k5_camellia_setup192(rawKey, keyTable);
  break;
  case 256:
    k5_camellia_setup256(rawKey, keyTable);
  break;
  default:
    break;
  }
}

c_fn void k5_Camellia_EncryptBlock(const int keyBitLength, const unsigned char * plaintext, const unsigned int * keyTable, unsigned char * ciphertext) {
  u32 tmp[4];
  tmp[0] = (((u32)(plaintext)[0] << 24) ^ ((u32)(plaintext)[1] << 16) ^ ((u32)(plaintext)[2] << 8) ^ ((u32)(plaintext)[3]));
  tmp[1] = (((u32)(plaintext + 4)[0] << 24) ^ ((u32)(plaintext + 4)[1] << 16) ^ ((u32)(plaintext + 4)[2] << 8) ^ ((u32)(plaintext + 4)[3]));
  tmp[2] = (((u32)(plaintext + 8)[0] << 24) ^ ((u32)(plaintext + 8)[1] << 16) ^ ((u32)(plaintext + 8)[2] << 8) ^ ((u32)(plaintext + 8)[3]));
  tmp[3] = (((u32)(plaintext + 12)[0] << 24) ^ ((u32)(plaintext + 12)[1] << 16) ^ ((u32)(plaintext + 12)[2] << 8) ^ ((u32)(plaintext + 12)[3]));
  switch (keyBitLength) {
  case 128:
    k5_camellia_encrypt128(keyTable, tmp);
  break;
  case 192:
  case 256:
    k5_camellia_encrypt256(keyTable, tmp);
  break;
  default:
    break;
  }
  {
    (ciphertext)[0] = (u8)((tmp[0]) >> 24);
    (ciphertext)[1] = (u8)((tmp[0]) >> 16);
    (ciphertext)[2] = (u8)((tmp[0]) >> 8);
    (ciphertext)[3] = (u8)(tmp[0]);
  }
  ;
  {
    (ciphertext + 4)[0] = (u8)((tmp[1]) >> 24);
    (ciphertext + 4)[1] = (u8)((tmp[1]) >> 16);
    (ciphertext + 4)[2] = (u8)((tmp[1]) >> 8);
    (ciphertext + 4)[3] = (u8)(tmp[1]);
  }
  ;
  {
    (ciphertext + 8)[0] = (u8)((tmp[2]) >> 24);
    (ciphertext + 8)[1] = (u8)((tmp[2]) >> 16);
    (ciphertext + 8)[2] = (u8)((tmp[2]) >> 8);
    (ciphertext + 8)[3] = (u8)(tmp[2]);
  }
  ;
  {
    (ciphertext + 12)[0] = (u8)((tmp[3]) >> 24);
    (ciphertext + 12)[1] = (u8)((tmp[3]) >> 16);
    (ciphertext + 12)[2] = (u8)((tmp[3]) >> 8);
    (ciphertext + 12)[3] = (u8)(tmp[3]);
  }
  ;
}

c_fn void k5_Camellia_DecryptBlock(const int keyBitLength, const unsigned char * ciphertext, const unsigned int * keyTable, unsigned char * plaintext) {
  u32 tmp[4];
  tmp[0] = (((u32)(ciphertext)[0] << 24) ^ ((u32)(ciphertext)[1] << 16) ^ ((u32)(ciphertext)[2] << 8) ^ ((u32)(ciphertext)[3]));
  tmp[1] = (((u32)(ciphertext + 4)[0] << 24) ^ ((u32)(ciphertext + 4)[1] << 16) ^ ((u32)(ciphertext + 4)[2] << 8) ^ ((u32)(ciphertext + 4)[3]));
  tmp[2] = (((u32)(ciphertext + 8)[0] << 24) ^ ((u32)(ciphertext + 8)[1] << 16) ^ ((u32)(ciphertext + 8)[2] << 8) ^ ((u32)(ciphertext + 8)[3]));
  tmp[3] = (((u32)(ciphertext + 12)[0] << 24) ^ ((u32)(ciphertext + 12)[1] << 16) ^ ((u32)(ciphertext + 12)[2] << 8) ^ ((u32)(ciphertext + 12)[3]));
  switch (keyBitLength) {
  case 128:
    k5_camellia_decrypt128(keyTable, tmp);
  break;
  case 192:
  case 256:
    k5_camellia_decrypt256(keyTable, tmp);
  break;
  default:
    break;
  }
  {
    (plaintext)[0] = (u8)((tmp[0]) >> 24);
    (plaintext)[1] = (u8)((tmp[0]) >> 16);
    (plaintext)[2] = (u8)((tmp[0]) >> 8);
    (plaintext)[3] = (u8)(tmp[0]);
  }
  ;
  {
    (plaintext + 4)[0] = (u8)((tmp[1]) >> 24);
    (plaintext + 4)[1] = (u8)((tmp[1]) >> 16);
    (plaintext + 4)[2] = (u8)((tmp[1]) >> 8);
    (plaintext + 4)[3] = (u8)(tmp[1]);
  }
  ;
  {
    (plaintext + 8)[0] = (u8)((tmp[2]) >> 24);
    (plaintext + 8)[1] = (u8)((tmp[2]) >> 16);
    (plaintext + 8)[2] = (u8)((tmp[2]) >> 8);
    (plaintext + 8)[3] = (u8)(tmp[2]);
  }
  ;
  {
    (plaintext + 12)[0] = (u8)((tmp[3]) >> 24);
    (plaintext + 12)[1] = (u8)((tmp[3]) >> 16);
    (plaintext + 12)[2] = (u8)((tmp[3]) >> 8);
    (plaintext + 12)[3] = (u8)(tmp[3]);
  }
  ;
}

c_fn cam_fret krb5int_camellia_blk_len(unsigned int blen, camellia_ctx * cx) {
  if (blen != 16)
    return 1;
  return 1;
}

c_fn cam_fret krb5int_camellia_enc_key(const unsigned char * in_key, unsigned int klen, camellia_ctx * cx) {
  switch (klen) {
  case 16:
    k5_camellia_setup128(in_key, cx->k_sch);
  cx->keybitlen = 128;
  break;
  case 24:
    k5_camellia_setup192(in_key, cx->k_sch);
  cx->keybitlen = 192;
  break;
  case 32:
    k5_camellia_setup256(in_key, cx->k_sch);
  cx->keybitlen = 256;
  break;
  default:
    return 1;
  }
  return 1;
}

c_fn cam_fret krb5int_camellia_enc_blk(const unsigned char * in_blk, unsigned char * out_blk, const camellia_ctx * cx) {
  k5_Camellia_EncryptBlock(cx->keybitlen, in_blk, cx->k_sch, out_blk);
  return 1;
}

c_fn cam_fret krb5int_camellia_dec_key(const unsigned char * in_key, unsigned int klen, camellia_ctx * cx) {
  switch (klen) {
  case 16:
    k5_camellia_setup128(in_key, cx->k_sch);
  cx->keybitlen = 128;
  break;
  case 24:
    k5_camellia_setup192(in_key, cx->k_sch);
  cx->keybitlen = 192;
  break;
  case 32:
    k5_camellia_setup256(in_key, cx->k_sch);
  cx->keybitlen = 256;
  break;
  default:
    return 1;
  }
  return 1;
}

c_fn cam_fret krb5int_camellia_dec_blk(const unsigned char * in_blk, unsigned char * out_blk, const camellia_ctx * cx) {
  k5_Camellia_DecryptBlock(cx->keybitlen, in_blk, cx->k_sch, out_blk);
  return 1;
}

c_tu_end sourceTU

end Krb5.LibCryptoBuiltinCamellia.Camellia
