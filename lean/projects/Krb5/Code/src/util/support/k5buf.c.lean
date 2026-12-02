import C99.DSL

set_option maxRecDepth 2000000
set_option maxHeartbeats 0

namespace Krb5.UtilSupport.K5buf

open C99

c_tu_begin sourceTU "src/util/support/k5buf.c"

c_include "stdarg.h"


c_pp "extern void __assert_fail(const char *, const char *, unsigned int, const char *) __attribute__((nothrow, cold, noreturn));"
c_proto extern void __assert_fail(const char * __assertion, const char * __file, unsigned int __line, const char * __function);

c_proto extern _Bool __assert_single_arg(_Bool arg0);

c_typedef unsigned long size_t;

c_pp "extern void * memcpy(void *restrict, const void *restrict, size_t) __attribute__((nothrow, nonnull(1, 2)));"
c_proto extern void * memcpy(void * __dest, const void * __src, size_t __n);

c_pp "extern unsigned long strlen(const char *) __attribute__((nothrow, pure, nonnull(1)));"
c_proto extern unsigned long strlen(const char * __s);

c_pp "extern char * strerror(int) __attribute__((nothrow));"
c_proto extern char * strerror(int __errnum);

c_pp "extern void explicit_bzero(void *, size_t) __attribute__((nothrow, nonnull(1)));"
c_proto extern void explicit_bzero(void * __s, size_t __n);

c_fwd struct __va_list_tag;

c_typedef unsigned char __uint8_t;

c_typedef unsigned short __uint16_t;

c_typedef unsigned int __uint32_t;

c_typedef unsigned long __uint64_t;

c_typedef long __off_t;

c_typedef long __off64_t;

c_typedef __uint8_t uint8_t;

c_typedef __uint16_t uint16_t;

c_typedef __uint32_t uint32_t;

c_typedef __uint64_t uint64_t;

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

c_pp "extern void * realloc(void *, size_t) __attribute__((nothrow));"
c_proto extern void * realloc(void * __ptr, size_t __size);

c_pp "extern void free(void *) __attribute__((nothrow));"
c_proto extern void free(void * __ptr);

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

c_pp "extern int vsnprintf(char *restrict, size_t, const char *restrict, __builtin_va_list ) __attribute__((nothrow));"
c_proto extern int vsnprintf(char * __s, size_t __maxlen, const char * __format, va_list __arg);

c_pp "extern int vasprintf(char **restrict, const char *restrict, __builtin_va_list ) __attribute__((nothrow));"
c_proto extern int vasprintf(char * * __ptr, const char * __f, va_list __arg);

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
  ((void)(sizeof((__assert_single_arg(r == 0)))), __c_stmt_expr({ if (r == 0) { } else __assert_fail("r == 0", "../../include/k5-thread.h", 376, __PRETTY_FUNCTION__); }));
}

c_fn static inline void k5_mutex_unlock(k5_mutex_t * m) {
  int r = k5_os_mutex_unlock(m);
  if (r != 0) {
    fprintf(stderr, "k5_mutex_unlock: Received error %d (%s)\x0a", r, strerror(r));
  }
  ((void)(sizeof((__assert_single_arg(r == 0)))), __c_stmt_expr({ if (r == 0) { } else __assert_fail("r == 0", "../../include/k5-thread.h", 388, __PRETTY_FUNCTION__); }));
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

c_enum k5buftype { K5BUF_ERROR, K5BUF_FIXED, K5BUF_DYNAMIC, K5BUF_DYNAMIC_ZAP };

c_struct k5buf {
  enum k5buftype buftype;
  void * data;
  size_t space;
  size_t len;
};

c_proto void k5_buf_init_fixed(struct k5buf * buf, void * data, size_t space);

c_proto void k5_buf_init_dynamic(struct k5buf * buf);

c_proto void k5_buf_init_dynamic_zap(struct k5buf * buf);

c_proto void k5_buf_add(struct k5buf * buf, const char * data);

c_proto void k5_buf_add_len(struct k5buf * buf, const void * data, size_t len);

c_proto void k5_buf_add_fmt(struct k5buf * buf, const char * fmt, ...);

c_proto void k5_buf_add_vfmt(struct k5buf * buf, const char * fmt, va_list ap);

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

c_fn static inline char * endptr(struct k5buf * buf) {
  return (char *)buf->data + buf->len;
}

c_fn static inline void set_error(struct k5buf * buf) {
  buf->buftype = K5BUF_ERROR;
  buf->data = ((void *)0);
  buf->space = buf->len = 0;
}

c_fn static int ensure_space(struct k5buf * buf, size_t len) {
  size_t new_space;
  char * new_data;
  if (buf->buftype == K5BUF_ERROR)
    return 0;
  if (buf->space - buf->len >= len)
    return 1;
  if (buf->buftype == K5BUF_FIXED)
    goto error_exit;
  ((void)(sizeof((__assert_single_arg(buf->buftype == K5BUF_DYNAMIC || buf->buftype == K5BUF_DYNAMIC_ZAP)))), __c_stmt_expr({ if (buf->buftype == K5BUF_DYNAMIC || buf->buftype == K5BUF_DYNAMIC_ZAP) { } else __assert_fail("buf->buftype == K5BUF_DYNAMIC || buf->buftype == K5BUF_DYNAMIC_ZAP", "k5buf.c", 80, __PRETTY_FUNCTION__); }));
  new_space = buf->space * 2;
  while (new_space - buf->len < len) {
    if (new_space > (18446744073709551615UL) / 2)
      goto error_exit;
    new_space *= 2;
  }
  if (buf->buftype == K5BUF_DYNAMIC_ZAP) {
    new_data = malloc(new_space);
    if (new_data == ((void *)0))
      goto error_exit;
    memcpy(new_data, buf->data, buf->len);
    explicit_bzero(buf->data, buf->len);
    free(buf->data);
  } else {
    new_data = realloc(buf->data, new_space);
    if (new_data == ((void *)0))
      goto error_exit;
  }
  buf->data = new_data;
  buf->space = new_space;
  return 1;
  error_exit:
  if (buf->buftype == K5BUF_DYNAMIC_ZAP)
    explicit_bzero(buf->data, buf->len);
  if (buf->buftype == K5BUF_DYNAMIC_ZAP || buf->buftype == K5BUF_DYNAMIC)
    free(buf->data);
  set_error(buf);
  return 0;
}

c_fn void k5_buf_init_fixed(struct k5buf * buf, void * data, size_t space) {
  ((void)(sizeof((__assert_single_arg(space > 0)))), __c_stmt_expr({ if (space > 0) { } else __assert_fail("space > 0", "k5buf.c", 116, __PRETTY_FUNCTION__); }));
  buf->buftype = K5BUF_FIXED;
  buf->data = data;
  buf->space = space;
  buf->len = 0;
}

c_fn void k5_buf_init_dynamic(struct k5buf * buf) {
  buf->buftype = K5BUF_DYNAMIC;
  buf->space = 128;
  buf->data = malloc(buf->space);
  if (buf->data == ((void *)0)) {
    set_error(buf);
    return;
  }
  buf->len = 0;
}

c_fn void k5_buf_init_dynamic_zap(struct k5buf * buf) {
  k5_buf_init_dynamic(buf);
  if (buf->buftype == K5BUF_DYNAMIC)
    buf->buftype = K5BUF_DYNAMIC_ZAP;
}

c_fn void k5_buf_add(struct k5buf * buf, const char * data) {
  k5_buf_add_len(buf, data, strlen(data));
}

c_fn void k5_buf_add_len(struct k5buf * buf, const void * data, size_t len) {
  if (!ensure_space(buf, len))
    return;
  if (len > 0)
    memcpy(endptr(buf), data, len);
  buf->len += len;
}

c_fn void k5_buf_add_vfmt(struct k5buf * buf, const char * fmt, va_list ap) {
  va_list apcopy;
  int r;
  size_t remaining;
  char * tmp;
  if (buf->buftype == K5BUF_ERROR)
    return;
  remaining = buf->space - buf->len;
  if (buf->buftype == K5BUF_FIXED) {
    r = vsnprintf(endptr(buf), remaining, fmt, ap);
    if (((unsigned int)(r) >= (size_t)(remaining)))
      set_error(buf);
    else
      buf->len += (unsigned int)r;
    return;
  }
  ((void)(sizeof((__assert_single_arg(buf->buftype == K5BUF_DYNAMIC || buf->buftype == K5BUF_DYNAMIC_ZAP)))), __c_stmt_expr({ if (buf->buftype == K5BUF_DYNAMIC || buf->buftype == K5BUF_DYNAMIC_ZAP) { } else __assert_fail("buf->buftype == K5BUF_DYNAMIC || buf->buftype == K5BUF_DYNAMIC_ZAP", "k5buf.c", 183, __PRETTY_FUNCTION__); }));
  __builtin_va_copy(apcopy, ap);
  r = vsnprintf(endptr(buf), remaining, fmt, apcopy);
  __builtin_va_end(apcopy);
  if (!((unsigned int)(r) >= (size_t)(remaining))) {
    buf->len += (unsigned int)r;
    return;
  }
  if (r >= 0) {
    if (!ensure_space(buf, r + 1))
      return;
    remaining = buf->space - buf->len;
    r = vsnprintf(endptr(buf), remaining, fmt, ap);
    if (((unsigned int)(r) >= (size_t)(remaining)))
      k5_buf_free(buf);
    else
      buf->len += (unsigned int)r;
    return;
  }
  r = vasprintf(&tmp, fmt, ap);
  if (r < 0) {
    k5_buf_free(buf);
    return;
  }
  if (ensure_space(buf, r)) {
    memcpy(endptr(buf), tmp, r);
    buf->len += r;
  }
  if (buf->buftype == K5BUF_DYNAMIC_ZAP)
    explicit_bzero(tmp, strlen(tmp));
  free(tmp);
}

c_fn void k5_buf_add_fmt(struct k5buf * buf, const char * fmt, ...) {
  va_list ap;
  __builtin_va_start(ap, fmt);
  k5_buf_add_vfmt(buf, fmt, ap);
  __builtin_va_end(ap);
}

c_fn char * k5_buf_cstring(struct k5buf * buf) {
  if (!ensure_space(buf, 1))
    return ((void *)0);
  *endptr(buf) = '\x00';
  return buf->data;
}

c_fn void * k5_buf_get_space(struct k5buf * buf, size_t len) {
  if (!ensure_space(buf, len))
    return ((void *)0);
  buf->len += len;
  return endptr(buf) - len;
}

c_fn void k5_buf_truncate(struct k5buf * buf, size_t len) {
  if (buf->buftype == K5BUF_ERROR)
    return;
  ((void)(sizeof((__assert_single_arg(len <= buf->len)))), __c_stmt_expr({ if (len <= buf->len) { } else __assert_fail("len <= buf->len", "k5buf.c", 255, __PRETTY_FUNCTION__); }));
  buf->len = len;
}

c_fn int k5_buf_status(struct k5buf * buf) {
  return (buf->buftype == K5BUF_ERROR) ? 12 : 0;
}

c_fn void k5_buf_free(struct k5buf * buf) {
  if (buf->buftype == K5BUF_ERROR)
    return;
  ((void)(sizeof((__assert_single_arg(buf->buftype == K5BUF_DYNAMIC || buf->buftype == K5BUF_DYNAMIC_ZAP)))), __c_stmt_expr({ if (buf->buftype == K5BUF_DYNAMIC || buf->buftype == K5BUF_DYNAMIC_ZAP) { } else __assert_fail("buf->buftype == K5BUF_DYNAMIC || buf->buftype == K5BUF_DYNAMIC_ZAP", "k5buf.c", 270, __PRETTY_FUNCTION__); }));
  if (buf->buftype == K5BUF_DYNAMIC_ZAP)
    explicit_bzero(buf->data, buf->len);
  free(buf->data);
  set_error(buf);
}

c_tu_end sourceTU

end Krb5.UtilSupport.K5buf
