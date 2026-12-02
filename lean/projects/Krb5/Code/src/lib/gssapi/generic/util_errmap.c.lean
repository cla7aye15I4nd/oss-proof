import C99.DSL

set_option maxRecDepth 2000000
set_option maxHeartbeats 0

namespace Krb5.LibGssapiGeneric.UtilErrmap

open C99

c_tu_begin sourceTU "src/lib/gssapi/generic/util_errmap.c"


c_typedef unsigned long size_t;

c_typedef unsigned char __uint8_t;

c_typedef unsigned short __uint16_t;

c_typedef int __int32_t;

c_typedef unsigned int __uint32_t;

c_typedef unsigned long __uint64_t;

c_typedef long __off_t;

c_typedef long __off64_t;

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

c_pp "extern void __assert_fail(const char *, const char *, unsigned int, const char *) __attribute__((nothrow, cold, noreturn));"
c_proto extern void __assert_fail(const char * __assertion, const char * __file, unsigned int __line, const char * __function);

c_proto extern _Bool __assert_single_arg(_Bool arg0);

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

c_pp "extern void * memcpy(void *restrict, const void *restrict, size_t) __attribute__((nothrow, nonnull(1, 2)));"
c_proto extern void * memcpy(void * __dest, const void * __src, size_t __n);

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

c_typedef __uint8_t uint8_t;

c_typedef __uint16_t uint16_t;

c_typedef __uint32_t uint32_t;

c_typedef __uint64_t uint64_t;

c_typedef uint32_t gss_uint32;

c_typedef gss_uint32 OM_uint32;

c_struct gss_OID_desc_struct {
  OM_uint32 length;
  void * elements;
};

c_typedef struct gss_OID_desc_struct gss_OID_desc;

c_typedef struct gss_OID_desc_struct * gss_OID;

c_struct gss_buffer_desc_struct {
  size_t length;
  void * value;
};

c_typedef struct gss_buffer_desc_struct gss_buffer_desc;

c_typedef struct gss_buffer_desc_struct * gss_buffer_t;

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

c_proto OM_uint32 generic_gss_release_buffer(OM_uint32 * arg0, gss_buffer_t arg1);

c_proto OM_uint32 generic_gss_oid_to_str(OM_uint32 * arg0, const gss_OID_desc *const arg1, gss_buffer_t arg2);

c_proto int gssint_mecherrmap_init(void);

c_proto void gssint_mecherrmap_destroy(void);

c_proto OM_uint32 gssint_mecherrmap_map(OM_uint32 minor, const gss_OID_desc * oid);

c_proto int gssint_mecherrmap_get(OM_uint32 minor, gss_OID mech_oid, OM_uint32 * mech_minor);

c_proto OM_uint32 gssint_mecherrmap_map_errcode(OM_uint32 errcode);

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

c_proto int gssint_mechglue_initialize_library(void);

c_struct mecherror {
  gss_OID_desc mech;
  OM_uint32 code;
};

c_fn static inline int cmp_OM_uint32(OM_uint32 m1, OM_uint32 m2) {
  if (m1 < m2)
    return -1;
  else
    if (m1 > m2)
      return 1;
    else
      return 0;
}

c_fn static inline int mecherror_cmp(struct mecherror m1, struct mecherror m2) {
  if (m1.code < m2.code)
    return -1;
  if (m1.code > m2.code)
    return 1;
  if (m1.mech.length < m2.mech.length)
    return -1;
  if (m1.mech.length > m2.mech.length)
    return 1;
  if (m1.mech.length == 0)
    return 0;
  return memcmp(m1.mech.elements, m2.mech.elements, m1.mech.length);
}

c_fn static void print_OM_uint32(OM_uint32 value, FILE * f) {
  fprintf(f, "%lu", (unsigned long)value);
}

c_fn static inline int mecherror_copy(struct mecherror * dest, struct mecherror src) {
  *dest = src;
  if (src.mech.length > 0) {
    dest->mech.elements = malloc(src.mech.length);
    if (dest->mech.elements == ((void *)0))
      return 12;
    memcpy(dest->mech.elements, src.mech.elements, src.mech.length);
  } else {
    dest->mech.elements = ((void *)0);
  }
  return 0;
}

c_struct c2lean_anon_1 {
  const char * oidstr;
  const char * name;
};

c_fn static void mecherror_print(struct mecherror value, FILE * f) {
  OM_uint32 minor;
  gss_buffer_desc str;
  static const struct c2lean_anon_1 mechnames[4] = { { "{ 1 2 840 113554 1 2 2 }", "krb5-new" }, { "{ 1 3 5 1 5 2 }", "krb5-old" }, { "{ 1 2 840 48018 1 2 2 }", "krb5-microsoft" }, { "{ 1 3 6 1 5 5 2 }", "spnego" } };
  unsigned int i;
  fprintf(f, "%lu@", (unsigned long)value.code);
  if (value.mech.length == 0) {
    fprintf(f, "(com_err)");
    return;
  }
  fprintf(f, "%p=", value.mech.elements);
  if (generic_gss_oid_to_str(&minor, &value.mech, &str)) {
    fprintf(f, "(error in conversion)");
    return;
  }
  for (i = 0; i < (sizeof((mechnames))) / (sizeof((mechnames[0]))); i++) {
    if (!strcmp(str.value, mechnames[i].oidstr) && mechnames[i].name != 0) {
      fprintf(f, "%s", mechnames[i].name);
      break;
    }
  }
  if (i == (sizeof((mechnames))) / (sizeof((mechnames[0]))))
    fprintf(f, "%s", (char *)str.value);
  generic_gss_release_buffer(&minor, &str);
}

c_struct mecherrmap__pair {
  OM_uint32 l;
  struct mecherror r;
};

c_struct mecherrmap__pairarray__header {
  size_t allocated;
  struct mecherrmap__pair * elts;
};

c_typedef struct mecherrmap__pairarray__header mecherrmap__pairarray;

c_fn static inline int mecherrmap__pairarray_init(mecherrmap__pairarray * arr) {
  arr->elts = calloc(10, (sizeof(struct mecherrmap__pair)));
  if (arr->elts == ((void *)0))
    return 12;
  arr->allocated = 10;
  return 0;
}

c_fn static inline long mecherrmap__pairarray_size(mecherrmap__pairarray * arr) {
  return arr->allocated;
}

c_fn static inline unsigned long mecherrmap__pairarray_max_size(mecherrmap__pairarray * arr) {
  size_t upper_bound;
  upper_bound = (18446744073709551615UL) / (sizeof((*arr->elts)));
  if (upper_bound > (9223372036854775807L * 2UL + 1UL))
    upper_bound = (9223372036854775807L * 2UL + 1UL);
  return (unsigned long)upper_bound;
}

c_fn static inline int mecherrmap__pairarray_grow(mecherrmap__pairarray * arr, unsigned long newcount) {
  size_t oldsize = (sizeof((*arr->elts))) * arr->allocated;
  size_t newsize;
  void * ptr;
  if (newcount > 9223372036854775807L)
    return -1;
  if (newcount < arr->allocated)
    return 0;
  if (newcount > mecherrmap__pairarray_max_size(arr))
    return -1;
  newsize = (sizeof((*arr->elts))) * newcount;
  ptr = realloc(arr->elts, newsize);
  if (ptr == ((void *)0))
    return -1;
  memset((char *)ptr + oldsize, 0, newsize - oldsize);
  arr->elts = ptr;
  arr->allocated = newcount;
  return 0;
}

c_fn static inline struct mecherrmap__pair * mecherrmap__pairarray_getaddr(mecherrmap__pairarray * arr, long idx) {
  if (idx < 0 || (unsigned long)idx >= arr->allocated)
    abort();
  return arr->elts + idx;
}

c_fn static inline void mecherrmap__pairarray_set(mecherrmap__pairarray * arr, long idx, struct mecherrmap__pair value) {
  struct mecherrmap__pair * newvalp;
  newvalp = mecherrmap__pairarray_getaddr(arr, idx);
  *newvalp = value;
}

c_fn static inline struct mecherrmap__pair mecherrmap__pairarray_get(mecherrmap__pairarray * arr, long idx) {
  return *mecherrmap__pairarray_getaddr(arr, idx);
}

c_fn static inline void mecherrmap__pairarray_destroy(mecherrmap__pairarray * arr) {
  free(arr->elts);
  arr->elts = 0;
}

c_typedef OM_uint32 mecherrmap__left_t;

c_typedef struct mecherror mecherrmap__right_t;

c_typedef struct {
  mecherrmap__pairarray a;
  long nextidx;
} mecherrmap;

c_fn static inline int mecherrmap_init(mecherrmap * m) {
  m->nextidx = 0;
  return mecherrmap__pairarray_init(&m->a);
}

c_fn static inline long mecherrmap_size(mecherrmap * m) {
  return mecherrmap__pairarray_size(&m->a);
}

c_fn static inline void mecherrmap_foreach(mecherrmap * m, int (*fn)(OM_uint32, struct mecherror, void *), void * p) {
  long i;
  long sz;
  sz = m->nextidx;
  for (i = 0; i < sz; i++) {
    struct mecherrmap__pair * pair;
    pair = mecherrmap__pairarray_getaddr(&m->a, i);
    if ((*fn)(pair->l, pair->r, p) != 0)
      break;
  }
}

c_fn static inline int mecherrmap_add(mecherrmap * m, OM_uint32 l, struct mecherror r) {
  long i;
  long sz;
  struct mecherrmap__pair newpair;
  int err;
  sz = m->nextidx;
  for (i = 0; i < sz; i++) {
    struct mecherrmap__pair * pair;
    pair = mecherrmap__pairarray_getaddr(&m->a, i);
    ((void)(sizeof((__assert_single_arg((*cmp_OM_uint32)(l, pair->l) != 0)))), __c_stmt_expr({ if ((*cmp_OM_uint32)(l, pair->l) != 0) { } else __assert_fail("(*cmp_OM_uint32)(l, pair->l) != 0", "./errmap.h", 194, __PRETTY_FUNCTION__); }));
    if ((*cmp_OM_uint32)(l, pair->l) == 0)
      abort();
    ((void)(sizeof((__assert_single_arg((*mecherror_cmp)(r, pair->r) != 0)))), __c_stmt_expr({ if ((*mecherror_cmp)(r, pair->r) != 0) { } else __assert_fail("(*mecherror_cmp)(r, pair->r) != 0", "./errmap.h", 197, __PRETTY_FUNCTION__); }));
    if ((*mecherror_cmp)(r, pair->r) == 0)
      abort();
  }
  newpair.l = l;
  newpair.r = r;
  if (sz >= 9223372036854775807L - 1)
    return 12;
  err = mecherrmap__pairarray_grow(&m->a, sz + 1);
  if (err)
    return err;
  mecherrmap__pairarray_set(&m->a, sz, newpair);
  m->nextidx++;
  return 0;
}

c_fn static inline const mecherrmap__right_t * mecherrmap_findleft(mecherrmap * m, OM_uint32 l) {
  long i;
  long sz;
  sz = mecherrmap_size(m);
  for (i = 0; i < sz; i++) {
    struct mecherrmap__pair * pair;
    pair = mecherrmap__pairarray_getaddr(&m->a, i);
    if ((*cmp_OM_uint32)(l, pair->l) == 0)
      return &pair->r;
  }
  return 0;
}

c_fn static inline const mecherrmap__left_t * mecherrmap_findright(mecherrmap * m, struct mecherror r) {
  long i;
  long sz;
  sz = mecherrmap_size(m);
  for (i = 0; i < sz; i++) {
    struct mecherrmap__pair * pair;
    pair = mecherrmap__pairarray_getaddr(&m->a, i);
    if ((*mecherror_cmp)(r, pair->r) == 0)
      return &pair->l;
  }
  return 0;
}

c_struct mecherrmap__printstat {
  FILE * f;
  int comma;
};

c_fn static inline int mecherrmap__printone(OM_uint32 l, struct mecherror r, void * p) {
  struct mecherrmap__printstat * ps = p;
  fprintf(ps->f, ps->comma ? ", (" : "(");
  ps->comma = 1;
  (*print_OM_uint32)(l, ps->f);
  fprintf(ps->f, ",");
  (*mecherror_print)(r, ps->f);
  fprintf(ps->f, ")");
  return 0;
}

c_fn static inline void mecherrmap_printmap(mecherrmap * m, FILE * f) {
  struct mecherrmap__printstat ps;
  ps.comma = 0;
  ps.f = f;
  fprintf(f, "(");
  mecherrmap_foreach(m, mecherrmap__printone, &ps);
  fprintf(f, ")");
}

c_fn static inline void mecherrmap_destroy(mecherrmap * m) {
  mecherrmap__pairarray_destroy(&m->a);
}

c_global static mecherrmap m;

c_global static k5_mutex_t mutex = { .__data = { 0, 0, 0, 0, PTHREAD_MUTEX_TIMED_NP, 0, 0, { ((void *)0), ((void *)0) } } };

c_global static OM_uint32 next_fake = 100000;

c_fn int gssint_mecherrmap_init(void) {
  int err;
  err = mecherrmap_init(&m);
  if (err)
    return err;
  err = k5_mutex_finish_init(&mutex);
  if (err) {
    mecherrmap_destroy(&m);
    return err;
  }
  return 0;
}

c_fn static int free_one(OM_uint32 i, struct mecherror value, void * p) {
  free(value.mech.elements);
  return 0;
}

c_fn void gssint_mecherrmap_destroy(void) {
  mecherrmap_foreach(&m, free_one, ((void *)0));
  mecherrmap_destroy(&m);
  (k5_os_mutex_destroy(&mutex));
}

c_fn OM_uint32 gssint_mecherrmap_map(OM_uint32 minor, const gss_OID_desc * oid) {
  const struct mecherror * mep;
  struct mecherror me;
  struct mecherror me_copy;
  const OM_uint32 * p;
  int err;
  OM_uint32 new_status;
  if (gssint_mechglue_initialize_library() != 0)
    return 0;
  me.code = minor;
  me.mech = *oid;
  k5_mutex_lock(&mutex);
  p = mecherrmap_findright(&m, me);
  if (p != ((void *)0)) {
    k5_mutex_unlock(&mutex);
    return *p;
  }
  mep = mecherrmap_findleft(&m, minor);
  if (mep == ((void *)0)) {
    new_status = minor;
  } else {
    do {
      next_fake++;
      new_status = next_fake;
      if (new_status == 0)
        ;
    } while (mecherrmap_findleft(&m, new_status) != ((void *)0));
  }
  err = mecherror_copy(&me_copy, me);
  if (err) {
    k5_mutex_unlock(&mutex);
    return err;
  }
  err = mecherrmap_add(&m, new_status, me_copy);
  k5_mutex_unlock(&mutex);
  if (err)
    free(me_copy.mech.elements);
  if (err)
    return 0;
  else
    return new_status;
}

c_global static gss_OID_desc no_oid = { 0, 0 };

c_fn OM_uint32 gssint_mecherrmap_map_errcode(OM_uint32 errcode) {
  return gssint_mecherrmap_map(errcode, &no_oid);
}

c_fn int gssint_mecherrmap_get(OM_uint32 minor, gss_OID mech_oid, OM_uint32 * mech_minor) {
  const struct mecherror * p;
  if (minor == 0 || gssint_mechglue_initialize_library() != 0) {
    return 22;
  }
  k5_mutex_lock(&mutex);
  p = mecherrmap_findleft(&m, minor);
  k5_mutex_unlock(&mutex);
  if (!p) {
    return 22;
  }
  *mech_oid = p->mech;
  *mech_minor = p->code;
  return 0;
}

c_tu_end sourceTU

end Krb5.LibGssapiGeneric.UtilErrmap
