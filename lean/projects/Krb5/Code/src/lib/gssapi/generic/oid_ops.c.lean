import C99.DSL

set_option maxRecDepth 2000000
set_option maxHeartbeats 0

namespace Krb5.LibGssapiGeneric.OidOps

open C99

c_tu_begin sourceTU "src/lib/gssapi/generic/oid_ops.c"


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

c_struct gss_OID_set_desc_struct {
  size_t count;
  gss_OID elements;
};

c_typedef struct gss_OID_set_desc_struct gss_OID_set_desc;

c_typedef struct gss_OID_set_desc_struct * gss_OID_set;

c_struct gss_buffer_desc_struct {
  size_t length;
  void * value;
};

c_typedef struct gss_buffer_desc_struct * gss_buffer_t;

c_global extern gss_OID GSS_C_NT_USER_NAME;

c_global extern gss_OID GSS_C_NT_MACHINE_UID_NAME;

c_global extern gss_OID GSS_C_NT_STRING_UID_NAME;

c_global extern gss_OID GSS_C_NT_HOSTBASED_SERVICE;

c_global extern gss_OID GSS_C_NT_ANONYMOUS;

c_global extern gss_OID GSS_C_NT_EXPORT_NAME;

c_global extern gss_OID gss_nt_service_name;

c_global extern gss_OID GSS_C_NT_COMPOSITE_EXPORT;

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

c_proto void k5_buf_init_dynamic(struct k5buf * buf);

c_proto void k5_buf_add(struct k5buf * buf, const char * data);

c_proto void k5_buf_add_len(struct k5buf * buf, const void * data, size_t len);

c_proto void k5_buf_add_fmt(struct k5buf * buf, const char * fmt, ...);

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

c_proto OM_uint32 generic_gss_release_oid_set(OM_uint32 * arg0, gss_OID_set * arg1);

c_proto OM_uint32 generic_gss_release_oid(OM_uint32 * arg0, gss_OID * arg1);

c_proto OM_uint32 generic_gss_copy_oid(OM_uint32 * arg0, const gss_OID_desc *const arg1, gss_OID * arg2);

c_proto OM_uint32 generic_gss_create_empty_oid_set(OM_uint32 * arg0, gss_OID_set * arg1);

c_proto OM_uint32 generic_gss_add_oid_set_member(OM_uint32 * arg0, const gss_OID_desc *const arg1, gss_OID_set * arg2);

c_proto OM_uint32 generic_gss_test_oid_set_member(OM_uint32 * arg0, const gss_OID_desc *const arg1, gss_OID_set arg2, int * arg3);

c_proto OM_uint32 generic_gss_oid_to_str(OM_uint32 * arg0, const gss_OID_desc *const arg1, gss_buffer_t arg2);

c_proto OM_uint32 generic_gss_str_to_oid(OM_uint32 * arg0, gss_buffer_t arg1, gss_OID * arg2);

c_proto OM_uint32 generic_gss_oid_compose(OM_uint32 * arg0, const char * arg1, size_t arg2, int arg3, gss_OID_desc * arg4);

c_proto OM_uint32 generic_gss_oid_decompose(OM_uint32 * arg0, const char * arg1, size_t arg2, gss_OID_desc * arg3, int * arg4);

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

c_proto OM_uint32 generic_gss_copy_oid_set(OM_uint32 * arg0, const gss_OID_set_desc *const arg1, gss_OID_set * arg2);

c_enum {
  _ISupper = ((0) < 8 ? ((1 << (0)) << 8) : ((1 << (0)) >> 8)),
  _ISlower = ((1) < 8 ? ((1 << (1)) << 8) : ((1 << (1)) >> 8)),
  _ISalpha = ((2) < 8 ? ((1 << (2)) << 8) : ((1 << (2)) >> 8)),
  _ISdigit = ((3) < 8 ? ((1 << (3)) << 8) : ((1 << (3)) >> 8)),
  _ISxdigit = ((4) < 8 ? ((1 << (4)) << 8) : ((1 << (4)) >> 8)),
  _ISspace = ((5) < 8 ? ((1 << (5)) << 8) : ((1 << (5)) >> 8)),
  _ISprint = ((6) < 8 ? ((1 << (6)) << 8) : ((1 << (6)) >> 8)),
  _ISgraph = ((7) < 8 ? ((1 << (7)) << 8) : ((1 << (7)) >> 8)),
  _ISblank = ((8) < 8 ? ((1 << (8)) << 8) : ((1 << (8)) >> 8)),
  _IScntrl = ((9) < 8 ? ((1 << (9)) << 8) : ((1 << (9)) >> 8)),
  _ISpunct = ((10) < 8 ? ((1 << (10)) << 8) : ((1 << (10)) >> 8)),
  _ISalnum = ((11) < 8 ? ((1 << (11)) << 8) : ((1 << (11)) >> 8))
};

c_pp "extern const unsigned short ** __ctype_b_loc(void) __attribute__((nothrow, const));"
c_proto extern const unsigned short * * __ctype_b_loc(void);

c_fn OM_uint32 generic_gss_release_oid(OM_uint32 * minor_status, gss_OID * oid) {
  *minor_status = 0;
  if (oid == ((void *)0) || *oid == ((gss_OID)0))
    return (0);
  if ((*oid != GSS_C_NT_USER_NAME) && (*oid != GSS_C_NT_MACHINE_UID_NAME) && (*oid != GSS_C_NT_STRING_UID_NAME) && (*oid != GSS_C_NT_HOSTBASED_SERVICE) && (*oid != GSS_C_NT_ANONYMOUS) && (*oid != GSS_C_NT_EXPORT_NAME) && (*oid != GSS_C_NT_COMPOSITE_EXPORT) && (*oid != gss_nt_service_name)) {
    free((*oid)->elements);
    free(*oid);
  }
  *oid = ((gss_OID)0);
  return (0);
}

c_fn OM_uint32 generic_gss_copy_oid(OM_uint32 * minor_status, const gss_OID_desc *const oid, gss_OID * new_oid) {
  gss_OID p;
  *minor_status = 0;
  p = (gss_OID)malloc((sizeof(gss_OID_desc)));
  if (!p) {
    *minor_status = 12;
    return (((OM_uint32)13UL) << 16);
  }
  p->length = oid->length;
  p->elements = malloc(p->length);
  if (!p->elements) {
    free(p);
    return (((OM_uint32)13UL) << 16);
  }
  memcpy(p->elements, oid->elements, p->length);
  *new_oid = p;
  return (0);
}

c_fn OM_uint32 generic_gss_create_empty_oid_set(OM_uint32 * minor_status, gss_OID_set * oid_set) {
  *minor_status = 0;
  if (oid_set == ((void *)0))
    return (((OM_uint32)2UL) << 24);
  if ((*oid_set = (gss_OID_set)gssalloc_malloc((sizeof(gss_OID_set_desc))))) {
    memset(*oid_set, 0, (sizeof(gss_OID_set_desc)));
    return (0);
  } else {
    *minor_status = 12;
    return ((((OM_uint32)13UL) << 16));
  }
}

c_fn OM_uint32 generic_gss_add_oid_set_member(OM_uint32 * minor_status, const gss_OID_desc *const member_oid, gss_OID_set * oid_set) {
  gss_OID elist;
  gss_OID lastel;
  *minor_status = 0;
  if (member_oid == ((void *)0) || member_oid->length == 0 || member_oid->elements == ((void *)0))
    return ((((OM_uint32)1UL) << 24));
  if (oid_set == ((void *)0))
    return (((OM_uint32)2UL) << 24);
  elist = (*oid_set)->elements;
  if (((*oid_set)->elements = (gss_OID)gssalloc_malloc(((*oid_set)->count + 1) * (sizeof(gss_OID_desc))))) {
    if (elist)
      memcpy((*oid_set)->elements, elist, ((*oid_set)->count * (sizeof(gss_OID_desc))));
    lastel = &(*oid_set)->elements[(*oid_set)->count];
    if ((lastel->elements = (void *)gssalloc_malloc((size_t)member_oid->length))) {
      memcpy(lastel->elements, member_oid->elements, (size_t)member_oid->length);
      lastel->length = member_oid->length;
      (*oid_set)->count++;
      if (elist)
        gssalloc_free(elist);
      *minor_status = 0;
      return (0);
    } else
      gssalloc_free((*oid_set)->elements);
  }
  (*oid_set)->elements = elist;
  *minor_status = 12;
  return ((((OM_uint32)13UL) << 16));
}

c_fn OM_uint32 generic_gss_test_oid_set_member(OM_uint32 * minor_status, const gss_OID_desc *const member, gss_OID_set set, int * present) {
  OM_uint32 i;
  int result;
  *minor_status = 0;
  if (member == ((void *)0) || set == ((void *)0))
    return ((((OM_uint32)1UL) << 24));
  if (present == ((void *)0))
    return ((((OM_uint32)2UL) << 24));
  result = 0;
  for (i = 0; i < set->count; i++) {
    if ((set->elements[i].length == member->length) && !memcmp(set->elements[i].elements, member->elements, (size_t)member->length)) {
      result = 1;
      break;
    }
  }
  *present = result;
  return (0);
}

c_fn OM_uint32 generic_gss_oid_to_str(OM_uint32 * minor_status, const gss_OID_desc *const oid, gss_buffer_t oid_str) {
  unsigned long number;
  unsigned long n;
  OM_uint32 i;
  int first;
  unsigned char * cp;
  struct k5buf buf;
  *minor_status = 0;
  if (oid_str != ((gss_buffer_t)0)) {
    oid_str->length = 0;
    oid_str->value = ((void *)0);
  }
  if (oid == ((void *)0) || oid->length == 0 || oid->elements == ((void *)0))
    return ((((OM_uint32)1UL) << 24));
  if (oid_str == ((gss_buffer_t)0))
    return ((((OM_uint32)2UL) << 24));
  cp = (unsigned char *)oid->elements;
  number = (unsigned long)cp[0];
  k5_buf_init_dynamic(&buf);
  k5_buf_add(&buf, "{ ");
  number = 0;
  cp = (unsigned char *)oid->elements;
  first = 1;
  for (i = 0; i < oid->length; i++) {
    number = (number << 7) | (cp[i] & 127);
    if ((cp[i] & 128) == 0) {
      if (first) {
        n = (number < 40) ? 0 : (number < 80) ? 1 : 2;
        k5_buf_add_fmt(&buf, "%lu %lu ", n, number - (n * 40));
        first = 0;
      } else {
        k5_buf_add_fmt(&buf, "%lu ", number);
      }
      number = 0;
    }
  }
  k5_buf_add_len(&buf, "}\x00", 2);
  return k5buf_to_gss(minor_status, &buf, oid_str);
}

c_fn static size_t arc_encoded_length(unsigned long arc) {
  size_t len = 1;
  for (arc >>= 7; arc; arc >>= 7)
    len++;
  return len;
}

c_fn static void arc_encode(unsigned long arc, unsigned char * * bufp) {
  unsigned char * p;
  p = *bufp = *bufp + arc_encoded_length(arc);
  *.-p = arc & 127;
  for (arc >>= 7; arc; arc >>= 7)
    *.-p = (arc & 127) | 128;
}

c_fn static int get_arc(const unsigned char * * bufp, const unsigned char * end, unsigned long * arc_out) {
  const unsigned char * p = *bufp;
  unsigned long arc = 0;
  unsigned long newval;
  if (p == end || !((*__ctype_b_loc())[(int)((*p))] & (unsigned short)_ISdigit))
    return 0;
  for (; p < end && ((*__ctype_b_loc())[(int)((*p))] & (unsigned short)_ISdigit); p++) {
    newval = arc * 10 + (*p - '0');
    if (newval < arc)
      return 0;
    arc = newval;
  }
  while (p < end && (((*__ctype_b_loc())[(int)((*p))] & (unsigned short)_ISspace) || *p == '.'))
    p++;
  *bufp = p;
  *arc_out = arc;
  return 1;
}

c_fn OM_uint32 generic_gss_str_to_oid(OM_uint32 * minor_status, gss_buffer_t oid_str, gss_OID * oid_out) {
  const unsigned char * p;
  const unsigned char * end;
  const unsigned char * arc3_start;
  unsigned char * out;
  unsigned long arc;
  unsigned long arc1;
  unsigned long arc2;
  size_t nbytes;
  int brace = 0;
  gss_OID oid;
  *minor_status = 0;
  if (oid_out != ((void *)0))
    *oid_out = ((gss_OID)0);
  if (((oid_str) == ((void *)0) || (oid_str)->value == ((void *)0) || (oid_str)->length == 0))
    return ((((OM_uint32)1UL) << 24));
  if (oid_out == ((void *)0))
    return ((((OM_uint32)2UL) << 24));
  brace = 0;
  p = oid_str->value;
  end = p + oid_str->length;
  while (p < end && ((*__ctype_b_loc())[(int)((*p))] & (unsigned short)_ISspace))
    p++;
  if (p < end && *p == '{') {
    brace = 1;
    p++;
  }
  while (p < end && ((*__ctype_b_loc())[(int)((*p))] & (unsigned short)_ISspace))
    p++;
  if (!get_arc(&p, end, &arc1) || !get_arc(&p, end, &arc2))
    return ((((OM_uint32)13UL) << 16));
  if (arc1 > 2 || (arc1 < 2 && arc2 > 39) || arc2 > (9223372036854775807L * 2UL + 1UL) - 80)
    return ((((OM_uint32)13UL) << 16));
  arc3_start = p;
  nbytes = arc_encoded_length(arc1 * 40 + arc2);
  while (get_arc(&p, end, &arc))
    nbytes += arc_encoded_length(arc);
  if (brace && (p == end || *p != '}'))
    return ((((OM_uint32)13UL) << 16));
  oid = malloc((sizeof((*oid))));
  if (oid == ((void *)0))
    return ((((OM_uint32)13UL) << 16));
  oid->elements = malloc(nbytes);
  if (oid->elements == ((void *)0)) {
    free(oid);
    return ((((OM_uint32)13UL) << 16));
  }
  oid->length = nbytes;
  out = oid->elements;
  arc_encode(arc1 * 40 + arc2, &out);
  p = arc3_start;
  while (get_arc(&p, end, &arc))
    arc_encode(arc, &out);
  ((void)(sizeof((__assert_single_arg(out - nbytes == oid->elements)))), __c_stmt_expr({ if (out - nbytes == oid->elements) { } else __assert_fail("out - nbytes == oid->elements", "oid_ops.c", 408, __PRETTY_FUNCTION__); }));
  *oid_out = oid;
  return (0);
}

c_fn OM_uint32 generic_gss_oid_compose(OM_uint32 * minor_status, const char * prefix, size_t prefix_len, int suffix, gss_OID_desc * oid) {
  int osuffix;
  int i;
  size_t nbytes;
  unsigned char * op;
  if (oid == ((gss_OID)0) || suffix < 0) {
    *minor_status = 22;
    return (((OM_uint32)13UL) << 16);
  }
  if (oid->length < prefix_len) {
    *minor_status = 34;
    return (((OM_uint32)13UL) << 16);
  }
  memcpy(oid->elements, prefix, prefix_len);
  nbytes = 0;
  osuffix = suffix;
  while (suffix) {
    nbytes++;
    suffix >>= 7;
  }
  suffix = osuffix;
  if (oid->length < prefix_len + nbytes) {
    *minor_status = 34;
    return (((OM_uint32)13UL) << 16);
  }
  op = (unsigned char *)oid->elements + prefix_len + nbytes;
  i = -1;
  while (suffix) {
    op[i] = (unsigned char)suffix & 127;
    if (i != -1)
      op[i] |= 128;
    i.-;
    suffix >>= 7;
  }
  oid->length = prefix_len + nbytes;
  *minor_status = 0;
  return 0;
}

c_fn OM_uint32 generic_gss_oid_decompose(OM_uint32 * minor_status, const char * prefix, size_t prefix_len, gss_OID_desc * oid, int * suffix) {
  size_t i;
  size_t slen;
  unsigned char * op;
  unsigned int val;
  if (oid->length < prefix_len || memcmp(oid->elements, prefix, prefix_len) != 0) {
    return (((OM_uint32)1UL) << 16);
  }
  op = (unsigned char *)oid->elements + prefix_len;
  *suffix = 0;
  val = 0;
  slen = oid->length - prefix_len;
  for (i = 0; i < slen; i++) {
    if (val > ((unsigned int)2147483647 - (op[i] & 127)) >> 7) {
      *minor_status = 34;
      return (((OM_uint32)13UL) << 16);
    }
    val = (val << 7) | (op[i] & 127);
    if (i + 1 != slen && (op[i] & 128) == 0) {
      *minor_status = 22;
      return (((OM_uint32)13UL) << 16);
    }
  }
  *suffix = (int)val;
  return 0;
}

c_fn OM_uint32 generic_gss_copy_oid_set(OM_uint32 * minor_status, const gss_OID_set_desc *const oidset, gss_OID_set * new_oidset) {
  gss_OID_set_desc * copy;
  OM_uint32 minor = 0;
  OM_uint32 major = 0;
  OM_uint32 i;
  if (minor_status != ((void *)0))
    *minor_status = 0;
  if (new_oidset != ((void *)0))
    *new_oidset = ((gss_OID_set)0);
  if (oidset == ((gss_OID_set)0))
    return ((((OM_uint32)1UL) << 24));
  if (new_oidset == ((void *)0))
    return ((((OM_uint32)2UL) << 24));
  if ((copy = (gss_OID_set_desc *)gssalloc_calloc(1, (sizeof((*copy))))) == ((void *)0)) {
    major = (((OM_uint32)13UL) << 16);
    goto done;
  }
  if ((copy->elements = (gss_OID_desc *)gssalloc_calloc(oidset->count, (sizeof((*copy->elements))))) == ((void *)0)) {
    major = (((OM_uint32)13UL) << 16);
    goto done;
  }
  copy->count = oidset->count;
  for (i = 0; i < copy->count; i++) {
    gss_OID_desc * out = &copy->elements[i];
    gss_OID_desc * in = &oidset->elements[i];
    if ((out->elements = (void *)gssalloc_malloc(in->length)) == ((void *)0)) {
      major = (((OM_uint32)13UL) << 16);
      goto done;
    }
    (void)memcpy(out->elements, in->elements, in->length);
    out->length = in->length;
  }
  *new_oidset = copy;
  done:
  if (major != 0) {
    (void)generic_gss_release_oid_set(&minor, &copy);
  }
  return (major);
}

c_tu_end sourceTU

end Krb5.LibGssapiGeneric.OidOps
