import C99.DSL

set_option maxRecDepth 2000000
set_option maxHeartbeats 0

namespace Krb5.LibGssapiMechglue.GAcquireCred

open C99

c_tu_begin sourceTU "src/lib/gssapi/mechglue/g_acquire_cred.c"


c_typedef unsigned char __uint8_t;

c_typedef unsigned short __uint16_t;

c_typedef int __int32_t;

c_typedef unsigned int __uint32_t;

c_typedef unsigned long __uint64_t;

c_typedef long __off_t;

c_typedef long __off64_t;

c_typedef long __ssize_t;

c_typedef __int32_t int32_t;

c_typedef __uint8_t uint8_t;

c_typedef __uint16_t uint16_t;

c_typedef __uint32_t uint32_t;

c_typedef __uint64_t uint64_t;

c_typedef unsigned long size_t;

c_typedef __ssize_t ssize_t;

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

c_typedef struct gss_OID_set_desc_struct gss_OID_set_desc;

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

c_typedef OM_uint32 gss_qop_t;

c_typedef int gss_cred_usage_t;

c_proto OM_uint32 gss_acquire_cred(OM_uint32 * arg0, gss_name_t arg1, OM_uint32 arg2, gss_OID_set arg3, gss_cred_usage_t arg4, gss_cred_id_t * arg5, gss_OID_set * arg6, OM_uint32 * arg7);

c_proto OM_uint32 gss_release_cred(OM_uint32 * arg0, gss_cred_id_t * arg1);

c_proto OM_uint32 gss_release_buffer(OM_uint32 * arg0, gss_buffer_t arg1);

c_proto OM_uint32 gss_add_cred(OM_uint32 * arg0, gss_cred_id_t arg1, gss_name_t arg2, gss_OID arg3, gss_cred_usage_t arg4, OM_uint32 arg5, OM_uint32 arg6, gss_cred_id_t * arg7, gss_OID_set * arg8, OM_uint32 * arg9, OM_uint32 * arg10);

c_typedef const gss_buffer_desc * gss_const_buffer_t;

c_typedef const gss_OID_desc * gss_const_OID;

c_typedef const gss_OID_set_desc * gss_const_OID_set;

c_proto OM_uint32 gss_indicate_mechs_by_attrs(OM_uint32 * arg0, gss_const_OID_set arg1, gss_const_OID_set arg2, gss_const_OID_set arg3, gss_OID_set * arg4);

c_global extern gss_const_OID GSS_C_MA_DEPRECATED;

c_global extern gss_const_OID GSS_C_MA_NOT_DFLT_MECH;

c_struct gss_buffer_set_desc_struct {
  size_t count;
  gss_buffer_desc * elements;
};

c_typedef struct gss_buffer_set_desc_struct * gss_buffer_set_t;

c_struct gss_iov_buffer_desc_struct {
  OM_uint32 type;
  gss_buffer_desc buffer;
};

c_typedef struct gss_iov_buffer_desc_struct gss_iov_buffer_desc;

c_fwd struct gss_any;

c_typedef struct gss_any * gss_any_t;

c_struct gss_key_value_element_struct {
  const char * key;
  const char * value;
};

c_typedef struct gss_key_value_element_struct gss_key_value_element_desc;

c_struct gss_key_value_set_struct {
  OM_uint32 count;
  gss_key_value_element_desc * elements;
};

c_typedef struct gss_key_value_set_struct gss_key_value_set_desc;

c_typedef const gss_key_value_set_desc * gss_const_key_value_set_t;

c_proto OM_uint32 gss_acquire_cred_from(OM_uint32 * arg0, gss_name_t arg1, OM_uint32 arg2, gss_OID_set arg3, gss_cred_usage_t arg4, gss_const_key_value_set_t arg5, gss_cred_id_t * arg6, gss_OID_set * arg7, OM_uint32 * arg8);

c_proto OM_uint32 gss_add_cred_from(OM_uint32 * arg0, gss_cred_id_t arg1, gss_name_t arg2, gss_OID arg3, gss_cred_usage_t arg4, OM_uint32 arg5, OM_uint32 arg6, gss_const_key_value_set_t arg7, gss_cred_id_t * arg8, gss_OID_set * arg9, OM_uint32 * arg10, OM_uint32 * arg11);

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

c_proto OM_uint32 generic_gss_release_oid_set(OM_uint32 * arg0, gss_OID_set * arg1);

c_proto OM_uint32 gssint_mecherrmap_map(OM_uint32 minor, const gss_OID_desc * oid);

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

c_struct gss_name_struct {
  struct gss_name_struct * loopback;
  gss_OID name_type;
  gss_buffer_t external_name;
  gss_OID mech_type;
  gss_name_t mech_name;
};

c_typedef struct gss_name_struct * gss_union_name_t;

c_struct gss_cred_id_struct {
  struct gss_cred_id_struct * loopback;
  int count;
  gss_OID mechs_array;
  gss_cred_id_t * cred_array;
};

c_typedef struct gss_cred_id_struct gss_union_cred_desc;

c_typedef struct gss_cred_id_struct * gss_union_cred_t;

c_struct gss_config {
  gss_OID_desc mech_type;
  void * context;
  OM_uint32 (*gss_acquire_cred)(OM_uint32 *, gss_name_t, OM_uint32, gss_OID_set, int, gss_cred_id_t *, gss_OID_set *, OM_uint32 *);
  OM_uint32 (*gss_release_cred)(OM_uint32 *, gss_cred_id_t *);
  OM_uint32 (*gss_init_sec_context)(OM_uint32 *, gss_cred_id_t, gss_ctx_id_t *, gss_name_t, gss_OID, OM_uint32, OM_uint32, gss_channel_bindings_t, gss_buffer_t, gss_OID *, gss_buffer_t, OM_uint32 *, OM_uint32 *);
  OM_uint32 (*gss_accept_sec_context)(OM_uint32 *, gss_ctx_id_t *, gss_cred_id_t, gss_buffer_t, gss_channel_bindings_t, gss_name_t *, gss_OID *, gss_buffer_t, OM_uint32 *, OM_uint32 *, gss_cred_id_t *);
  OM_uint32 (*gss_process_context_token)(OM_uint32 *, gss_ctx_id_t, gss_buffer_t);
  OM_uint32 (*gss_delete_sec_context)(OM_uint32 *, gss_ctx_id_t *, gss_buffer_t);
  OM_uint32 (*gss_context_time)(OM_uint32 *, gss_ctx_id_t, OM_uint32 *);
  OM_uint32 (*gss_get_mic)(OM_uint32 *, gss_ctx_id_t, gss_qop_t, gss_buffer_t, gss_buffer_t);
  OM_uint32 (*gss_verify_mic)(OM_uint32 *, gss_ctx_id_t, gss_buffer_t, gss_buffer_t, gss_qop_t *);
  OM_uint32 (*gss_wrap)(OM_uint32 *, gss_ctx_id_t, int, gss_qop_t, gss_buffer_t, int *, gss_buffer_t);
  OM_uint32 (*gss_unwrap)(OM_uint32 *, gss_ctx_id_t, gss_buffer_t, gss_buffer_t, int *, gss_qop_t *);
  OM_uint32 (*gss_display_status)(OM_uint32 *, OM_uint32, int, gss_OID, OM_uint32 *, gss_buffer_t);
  OM_uint32 (*gss_indicate_mechs)(OM_uint32 *, gss_OID_set *);
  OM_uint32 (*gss_compare_name)(OM_uint32 *, gss_name_t, gss_name_t, int *);
  OM_uint32 (*gss_display_name)(OM_uint32 *, gss_name_t, gss_buffer_t, gss_OID *);
  OM_uint32 (*gss_import_name)(OM_uint32 *, gss_buffer_t, gss_OID, gss_name_t *);
  OM_uint32 (*gss_release_name)(OM_uint32 *, gss_name_t *);
  OM_uint32 (*gss_inquire_cred)(OM_uint32 *, gss_cred_id_t, gss_name_t *, OM_uint32 *, int *, gss_OID_set *);
  OM_uint32 (*gss_add_cred)(OM_uint32 *, gss_cred_id_t, gss_name_t, gss_OID, gss_cred_usage_t, OM_uint32, OM_uint32, gss_cred_id_t *, gss_OID_set *, OM_uint32 *, OM_uint32 *);
  OM_uint32 (*gss_export_sec_context)(OM_uint32 *, gss_ctx_id_t *, gss_buffer_t);
  OM_uint32 (*gss_import_sec_context)(OM_uint32 *, gss_buffer_t, gss_ctx_id_t *);
  OM_uint32 (*gss_inquire_cred_by_mech)(OM_uint32 *, gss_cred_id_t, gss_OID, gss_name_t *, OM_uint32 *, OM_uint32 *, gss_cred_usage_t *);
  OM_uint32 (*gss_inquire_names_for_mech)(OM_uint32 *, gss_OID, gss_OID_set *);
  OM_uint32 (*gss_inquire_context)(OM_uint32 *, gss_ctx_id_t, gss_name_t *, gss_name_t *, OM_uint32 *, gss_OID *, OM_uint32 *, int *, int *);
  OM_uint32 (*gss_internal_release_oid)(OM_uint32 *, gss_OID *);
  OM_uint32 (*gss_wrap_size_limit)(OM_uint32 *, gss_ctx_id_t, int, gss_qop_t, OM_uint32, OM_uint32 *);
  OM_uint32 (*gss_localname)(OM_uint32 *, const gss_name_t, gss_const_OID, gss_buffer_t);
  OM_uint32 (*gssspi_authorize_localname)(OM_uint32 *, const gss_name_t, gss_const_buffer_t, gss_const_OID);
  OM_uint32 (*gss_export_name)(OM_uint32 *, const gss_name_t, gss_buffer_t);
  OM_uint32 (*gss_duplicate_name)(OM_uint32 *, const gss_name_t, gss_name_t *);
  OM_uint32 (*gss_store_cred)(OM_uint32 *, const gss_cred_id_t, gss_cred_usage_t, const gss_OID, OM_uint32, OM_uint32, gss_OID_set *, gss_cred_usage_t *);
  OM_uint32 (*gss_inquire_sec_context_by_oid)(OM_uint32 *, const gss_ctx_id_t, const gss_OID, gss_buffer_set_t *);
  OM_uint32 (*gss_inquire_cred_by_oid)(OM_uint32 *, const gss_cred_id_t, const gss_OID, gss_buffer_set_t *);
  OM_uint32 (*gss_set_sec_context_option)(OM_uint32 *, gss_ctx_id_t *, const gss_OID, const gss_buffer_t);
  OM_uint32 (*gssspi_set_cred_option)(OM_uint32 *, gss_cred_id_t *, const gss_OID, const gss_buffer_t);
  OM_uint32 (*gssspi_mech_invoke)(OM_uint32 *, const gss_OID, const gss_OID, gss_buffer_t);
  OM_uint32 (*gss_wrap_aead)(OM_uint32 *, gss_ctx_id_t, int, gss_qop_t, gss_buffer_t, gss_buffer_t, int *, gss_buffer_t);
  OM_uint32 (*gss_unwrap_aead)(OM_uint32 *, gss_ctx_id_t, gss_buffer_t, gss_buffer_t, gss_buffer_t, int *, gss_qop_t *);
  OM_uint32 (*gss_wrap_iov)(OM_uint32 *, gss_ctx_id_t, int, gss_qop_t, int *, gss_iov_buffer_desc *, int);
  OM_uint32 (*gss_unwrap_iov)(OM_uint32 *, gss_ctx_id_t, int *, gss_qop_t *, gss_iov_buffer_desc *, int);
  OM_uint32 (*gss_wrap_iov_length)(OM_uint32 *, gss_ctx_id_t, int, gss_qop_t, int *, gss_iov_buffer_desc *, int);
  OM_uint32 (*gss_complete_auth_token)(OM_uint32 *, const gss_ctx_id_t, gss_buffer_t);
  OM_uint32 (*gss_acquire_cred_impersonate_name)(OM_uint32 *, const gss_cred_id_t, const gss_name_t, OM_uint32, const gss_OID_set, gss_cred_usage_t, gss_cred_id_t *, gss_OID_set *, OM_uint32 *);
  OM_uint32 (*gss_add_cred_impersonate_name)(OM_uint32 *, gss_cred_id_t, const gss_cred_id_t, const gss_name_t, const gss_OID, gss_cred_usage_t, OM_uint32, OM_uint32, gss_cred_id_t *, gss_OID_set *, OM_uint32 *, OM_uint32 *);
  OM_uint32 (*gss_display_name_ext)(OM_uint32 *, gss_name_t, gss_OID, gss_buffer_t);
  OM_uint32 (*gss_inquire_name)(OM_uint32 *, gss_name_t, int *, gss_OID *, gss_buffer_set_t *);
  OM_uint32 (*gss_get_name_attribute)(OM_uint32 *, gss_name_t, gss_buffer_t, int *, int *, gss_buffer_t, gss_buffer_t, int *);
  OM_uint32 (*gss_set_name_attribute)(OM_uint32 *, gss_name_t, int, gss_buffer_t, gss_buffer_t);
  OM_uint32 (*gss_delete_name_attribute)(OM_uint32 *, gss_name_t, gss_buffer_t);
  OM_uint32 (*gss_export_name_composite)(OM_uint32 *, gss_name_t, gss_buffer_t);
  OM_uint32 (*gss_map_name_to_any)(OM_uint32 *, gss_name_t, int, gss_buffer_t, gss_any_t *);
  OM_uint32 (*gss_release_any_name_mapping)(OM_uint32 *, gss_name_t, gss_buffer_t, gss_any_t *);
  OM_uint32 (*gss_pseudo_random)(OM_uint32 *, gss_ctx_id_t, int, const gss_buffer_t, ssize_t, gss_buffer_t);
  OM_uint32 (*gss_set_neg_mechs)(OM_uint32 *, gss_cred_id_t, const gss_OID_set);
  OM_uint32 (*gss_inquire_saslname_for_mech)(OM_uint32 *, const gss_OID, gss_buffer_t, gss_buffer_t, gss_buffer_t);
  OM_uint32 (*gss_inquire_mech_for_saslname)(OM_uint32 *, const gss_buffer_t, gss_OID *);
  OM_uint32 (*gss_inquire_attrs_for_mech)(OM_uint32 *, gss_const_OID, gss_OID_set *, gss_OID_set *);
  OM_uint32 (*gss_acquire_cred_from)(OM_uint32 *, gss_name_t, OM_uint32, gss_OID_set, gss_cred_usage_t, gss_const_key_value_set_t, gss_cred_id_t *, gss_OID_set *, OM_uint32 *);
  OM_uint32 (*gss_store_cred_into)(OM_uint32 *, gss_cred_id_t, gss_cred_usage_t, gss_OID, OM_uint32, OM_uint32, gss_const_key_value_set_t, gss_OID_set *, gss_cred_usage_t *);
  OM_uint32 (*gssspi_acquire_cred_with_password)(OM_uint32 *, const gss_name_t, const gss_buffer_t, OM_uint32, const gss_OID_set, int, gss_cred_id_t *, gss_OID_set *, OM_uint32 *);
  OM_uint32 (*gss_export_cred)(OM_uint32 *, gss_cred_id_t, gss_buffer_t);
  OM_uint32 (*gss_import_cred)(OM_uint32 *, gss_buffer_t, gss_cred_id_t *);
  OM_uint32 (*gssspi_import_sec_context_by_mech)(OM_uint32 *, gss_OID, gss_buffer_t, gss_ctx_id_t *);
  OM_uint32 (*gssspi_import_name_by_mech)(OM_uint32 *, gss_OID, gss_buffer_t, gss_OID, gss_name_t *);
  OM_uint32 (*gssspi_import_cred_by_mech)(OM_uint32 *, gss_OID, gss_buffer_t, gss_cred_id_t *);
  OM_uint32 (*gss_get_mic_iov)(OM_uint32 *, gss_ctx_id_t, gss_qop_t, gss_iov_buffer_desc *, int);
  OM_uint32 (*gss_verify_mic_iov)(OM_uint32 *, gss_ctx_id_t, gss_qop_t *, gss_iov_buffer_desc *, int);
  OM_uint32 (*gss_get_mic_iov_length)(OM_uint32 *, gss_ctx_id_t, gss_qop_t, gss_iov_buffer_desc *, int);
  OM_uint32 (*gssspi_query_meta_data)(OM_uint32 *, gss_const_OID, gss_cred_id_t, gss_ctx_id_t *, const gss_name_t, OM_uint32, gss_buffer_t);
  OM_uint32 (*gssspi_exchange_meta_data)(OM_uint32 *, gss_const_OID, gss_cred_id_t, gss_ctx_id_t *, const gss_name_t, OM_uint32, gss_const_buffer_t);
  OM_uint32 (*gssspi_query_mechanism_info)(OM_uint32 *, gss_const_OID, unsigned char *);
};

c_typedef struct gss_config * gss_mechanism;

c_proto OM_uint32 gssint_select_mech_type(OM_uint32 * minor, gss_const_OID in_oid, gss_OID * selected_oid);

c_proto gss_OID gssint_get_public_oid(gss_const_OID internal_oid);

c_proto OM_uint32 gssint_make_public_oid_set(OM_uint32 * minor_status, gss_OID oids, int count, gss_OID_set * public_set);

c_proto gss_mechanism gssint_get_mechanism(gss_const_OID arg0);

c_proto OM_uint32 gssint_import_internal_name(OM_uint32 * arg0, gss_OID arg1, gss_union_name_t arg2, gss_name_t * arg3);

c_proto OM_uint32 gssint_release_internal_name(OM_uint32 * arg0, gss_OID arg1, gss_name_t * arg2);

c_proto gss_cred_id_t gssint_get_mechanism_cred(gss_union_cred_t arg0, gss_OID arg1);

c_fn static OM_uint32 val_acq_cred_args(OM_uint32 * minor_status, gss_name_t desired_name, OM_uint32 time_req, gss_OID_set desired_mechs, int cred_usage, gss_const_key_value_set_t cred_store, gss_cred_id_t * output_cred_handle, gss_OID_set * actual_mechs, OM_uint32 * time_rec) {
  if (minor_status != ((void *)0))
    *minor_status = 0;
  if (output_cred_handle != ((void *)0))
    *output_cred_handle = ((gss_cred_id_t)0);
  if (actual_mechs != ((void *)0))
    *actual_mechs = ((gss_OID_set)0);
  if (time_rec != ((void *)0))
    *time_rec = 0;
  if (minor_status == ((void *)0))
    return ((((OM_uint32)2UL) << 24));
  if (output_cred_handle == ((void *)0))
    return ((((OM_uint32)2UL) << 24));
  if (cred_usage != 2 && cred_usage != 1 && cred_usage != 0) {
    if (minor_status) {
      *minor_status = 22;
      (*(minor_status) = gssint_mecherrmap_map_errcode(*(minor_status)));
    }
    return (((OM_uint32)13UL) << 16);
  }
  return (0);
}

c_fn OM_uint32 gss_acquire_cred(OM_uint32 * minor_status, gss_name_t desired_name, OM_uint32 time_req, gss_OID_set desired_mechs, int cred_usage, gss_cred_id_t * output_cred_handle, gss_OID_set * actual_mechs, OM_uint32 * time_rec) {
  return gss_acquire_cred_from(minor_status, desired_name, time_req, desired_mechs, cred_usage, ((void *)0), output_cred_handle, actual_mechs, time_rec);
}

c_fn OM_uint32 gss_acquire_cred_from(OM_uint32 * minor_status, gss_name_t desired_name, OM_uint32 time_req, gss_OID_set desired_mechs, int cred_usage, gss_const_key_value_set_t cred_store, gss_cred_id_t * output_cred_handle, gss_OID_set * actual_mechs, OM_uint32 * time_rec) {
  OM_uint32 major = (((OM_uint32)13UL) << 16);
  OM_uint32 tmpMinor;
  OM_uint32 first_major = 0;
  OM_uint32 first_minor = 0;
  OM_uint32 initTimeOut = 0;
  OM_uint32 acceptTimeOut = 0;
  OM_uint32 outTime = ((OM_uint32)4294967295UL);
  gss_OID_set mechs = ((gss_OID_set)0);
  gss_OID_set_desc except_attrs;
  gss_OID_desc attr_oids[2];
  unsigned int i;
  gss_union_cred_t creds = ((void *)0);
  major = val_acq_cred_args(minor_status, desired_name, time_req, desired_mechs, cred_usage, cred_store, output_cred_handle, actual_mechs, time_rec);
  if (major != 0)
    goto cleanup;
  if (desired_mechs == ((gss_OID_set)0)) {
    attr_oids[0] = *GSS_C_MA_DEPRECATED;
    attr_oids[1] = *GSS_C_MA_NOT_DFLT_MECH;
    except_attrs.count = 2;
    except_attrs.elements = attr_oids;
    major = gss_indicate_mechs_by_attrs(minor_status, ((gss_OID_set)0), &except_attrs, ((gss_OID_set)0), &mechs);
    if (major != 0)
      goto cleanup;
  } else
    mechs = desired_mechs;
  if (mechs->count == 0) {
    major = (((OM_uint32)1UL) << 16);
    goto cleanup;
  }
  creds = (gss_union_cred_t)calloc(1, (sizeof(gss_union_cred_desc)));
  if (creds == ((void *)0)) {
    major = (((OM_uint32)13UL) << 16);
    *minor_status = 12;
    goto cleanup;
  }
  creds->count = 0;
  creds->loopback = creds;
  for (i = 0, major = (((OM_uint32)16UL) << 16); i < mechs->count; i++) {
    major = gss_add_cred_from(&tmpMinor, (gss_cred_id_t)creds, desired_name, &mechs->elements[i], cred_usage, time_req, time_req, cred_store, ((void *)0), ((void *)0), time_rec ? &initTimeOut : ((void *)0), time_rec ? &acceptTimeOut : ((void *)0));
    if (major == 0) {
      if (cred_usage == 2) {
        if (outTime > acceptTimeOut)
          outTime = acceptTimeOut;
      } else
        if (cred_usage == 1) {
          if (outTime > initTimeOut)
            outTime = initTimeOut;
        } else {
          if (initTimeOut > acceptTimeOut)
            outTime = (outTime > acceptTimeOut) ? acceptTimeOut : outTime;
          else
            outTime = (outTime > initTimeOut) ? initTimeOut : outTime;
        }
    } else
      if (first_major == 0) {
        first_major = major;
        first_minor = tmpMinor;
      }
  }
  if (creds->count < 1) {
    major = first_major;
    *minor_status = first_minor;
    goto cleanup;
  }
  major = 0;
  if (actual_mechs != ((void *)0)) {
    major = gssint_make_public_oid_set(minor_status, creds->mechs_array, creds->count, actual_mechs);
    if (((major) & ((((OM_uint32)255UL) << 24) | (((OM_uint32)255UL) << 16))))
      goto cleanup;
  }
  if (time_rec)
    *time_rec = outTime;
  *output_cred_handle = (gss_cred_id_t)creds;
  cleanup:
  if (((major) & ((((OM_uint32)255UL) << 24) | (((OM_uint32)255UL) << 16))))
    gss_release_cred(&tmpMinor, (gss_cred_id_t *)&creds);
  if (desired_mechs == ((gss_OID_set)0))
    generic_gss_release_oid_set(&tmpMinor, &mechs);
  return (major);
}

c_fn static OM_uint32 val_add_cred_args(OM_uint32 * minor_status, gss_cred_id_t input_cred_handle, gss_name_t desired_name, gss_OID desired_mech, gss_cred_usage_t cred_usage, gss_const_key_value_set_t cred_store, OM_uint32 initiator_time_req, OM_uint32 acceptor_time_req, gss_cred_id_t * output_cred_handle, gss_OID_set * actual_mechs, OM_uint32 * initiator_time_rec, OM_uint32 * acceptor_time_rec) {
  if (minor_status != ((void *)0))
    *minor_status = 0;
  if (output_cred_handle != ((void *)0))
    *output_cred_handle = ((gss_cred_id_t)0);
  if (actual_mechs != ((void *)0))
    *actual_mechs = ((gss_OID_set)0);
  if (acceptor_time_rec != ((void *)0))
    *acceptor_time_rec = 0;
  if (initiator_time_rec != ((void *)0))
    *initiator_time_rec = 0;
  if (minor_status == ((void *)0))
    return ((((OM_uint32)2UL) << 24));
  if (input_cred_handle == ((gss_cred_id_t)0) && output_cred_handle == ((void *)0))
    return ((((OM_uint32)2UL) << 24) | (((OM_uint32)7UL) << 16));
  if (cred_usage != 2 && cred_usage != 1 && cred_usage != 0) {
    if (minor_status) {
      *minor_status = 22;
      (*(minor_status) = gssint_mecherrmap_map_errcode(*(minor_status)));
    }
    return (((OM_uint32)13UL) << 16);
  }
  return (0);
}

c_fn static OM_uint32 copy_mech_cred(OM_uint32 * minor_status, gss_cred_id_t cred_in, gss_OID mech_oid, gss_cred_id_t * cred_out) {
  OM_uint32 status;
  OM_uint32 tmpmin;
  gss_mechanism mech;
  gss_buffer_desc buf;
  gss_name_t name;
  OM_uint32 life;
  gss_cred_usage_t usage;
  gss_OID_set_desc oidset;
  mech = gssint_get_mechanism(mech_oid);
  if (mech == ((void *)0))
    return ((((OM_uint32)1UL) << 16));
  if (mech->gss_export_cred != ((void *)0) && mech->gss_import_cred != ((void *)0)) {
    status = mech->gss_export_cred(minor_status, cred_in, &buf);
    if (status != 0)
      return (status);
    status = mech->gss_import_cred(minor_status, &buf, cred_out);
    (void)gss_release_buffer(&tmpmin, &buf);
  } else
    if (mech->gss_inquire_cred != ((void *)0) && mech->gss_acquire_cred != ((void *)0)) {
      status = mech->gss_inquire_cred(minor_status, cred_in, &name, &life, &usage, ((void *)0));
      if (status != 0) {
        (*(minor_status) = gssint_mecherrmap_map(*(minor_status), &(mech)->mech_type));
        return (status);
      }
      oidset.count = 1;
      oidset.elements = gssint_get_public_oid(mech_oid);
      status = mech->gss_acquire_cred(minor_status, name, life, &oidset, usage, cred_out, ((void *)0), ((void *)0));
      if (status != 0)
        (*(minor_status) = gssint_mecherrmap_map(*(minor_status), &(mech)->mech_type));
      (void)gssint_release_internal_name(&tmpmin, &mech->mech_type, &name);
    } else {
      status = (((OM_uint32)16UL) << 16);
    }
  return (status);
}

c_fn static OM_uint32 copy_union_cred(OM_uint32 * minor_status, gss_cred_id_t cred_in, gss_union_cred_t * cred_out) {
  OM_uint32 status;
  OM_uint32 tmpmin;
  gss_union_cred_t cred = (gss_union_cred_t)cred_in;
  gss_union_cred_t ncred = ((void *)0);
  gss_cred_id_t tmpcred;
  int i;
  ncred = calloc(1, (sizeof((*ncred))));
  if (ncred == ((void *)0))
    goto oom;
  ncred->loopback = ncred;
  if (cred->count > 0) {
    ncred->mechs_array = calloc(cred->count, (sizeof((*ncred->mechs_array))));
    ncred->cred_array = calloc(cred->count, (sizeof((*ncred->cred_array))));
    if (ncred->mechs_array == ((void *)0) || ncred->cred_array == ((void *)0))
      goto oom;
  }
  for (i = 0; i < cred->count; i++) {
    ncred->mechs_array[i].elements = malloc(cred->mechs_array[i].length);
    if (ncred->mechs_array[i].elements == ((void *)0))
      goto oom;
    do {
      memcpy((&ncred->mechs_array[i])->elements, (&cred->mechs_array[i])->elements, (&cred->mechs_array[i])->length);
      (&ncred->mechs_array[i])->length = (&cred->mechs_array[i])->length;
    } while (0);
    status = copy_mech_cred(minor_status, cred->cred_array[i], &cred->mechs_array[i], &ncred->cred_array[i]);
    if (status != 0) {
      free(ncred->mechs_array[i].elements);
      ncred->mechs_array[i].elements = ((void *)0);
      ncred->mechs_array[i].length = 0;
      goto error;
    }
    ncred->count++;
  }
  *cred_out = ncred;
  return 0;
  oom:
  status = (((OM_uint32)13UL) << 16);
  *minor_status = 12;
  error:
  if (ncred != ((void *)0)) {
    tmpcred = (gss_cred_id_t)ncred;
    (void)gss_release_cred(&tmpmin, &tmpcred);
  }
  return status;
}

c_fn OM_uint32 gss_add_cred(OM_uint32 * minor_status, gss_cred_id_t input_cred_handle, gss_name_t desired_name, gss_OID desired_mech, gss_cred_usage_t cred_usage, OM_uint32 initiator_time_req, OM_uint32 acceptor_time_req, gss_cred_id_t * output_cred_handle, gss_OID_set * actual_mechs, OM_uint32 * initiator_time_rec, OM_uint32 * acceptor_time_rec) {
  return gss_add_cred_from(minor_status, input_cred_handle, desired_name, desired_mech, cred_usage, initiator_time_req, acceptor_time_req, ((void *)0), output_cred_handle, actual_mechs, initiator_time_rec, acceptor_time_rec);
}

c_fn OM_uint32 gss_add_cred_from(OM_uint32 * minor_status, gss_cred_id_t input_cred_handle, gss_name_t desired_name, gss_OID desired_mech, gss_cred_usage_t cred_usage, OM_uint32 initiator_time_req, OM_uint32 acceptor_time_req, gss_const_key_value_set_t cred_store, gss_cred_id_t * output_cred_handle, gss_OID_set * actual_mechs, OM_uint32 * initiator_time_rec, OM_uint32 * acceptor_time_rec) {
  OM_uint32 status;
  OM_uint32 temp_minor_status;
  OM_uint32 time_req;
  OM_uint32 time_rec = 0;
  OM_uint32 * time_recp = ((void *)0);
  gss_union_name_t union_name;
  gss_union_cred_t union_cred;
  gss_name_t internal_name = ((gss_name_t)0);
  gss_name_t allocated_name = ((gss_name_t)0);
  gss_mechanism mech;
  gss_cred_id_t cred = ((void *)0);
  gss_cred_id_t tmpcred;
  void * newptr;
  void * oidbuf = ((void *)0);
  gss_OID_set_desc target_mechs;
  gss_OID selected_mech = ((gss_OID)0);
  status = val_add_cred_args(minor_status, input_cred_handle, desired_name, desired_mech, cred_usage, cred_store, initiator_time_req, acceptor_time_req, output_cred_handle, actual_mechs, initiator_time_rec, acceptor_time_rec);
  if (status != 0)
    return (status);
  status = gssint_select_mech_type(minor_status, desired_mech, &selected_mech);
  if (status != 0)
    return (status);
  mech = gssint_get_mechanism(selected_mech);
  if (!mech)
    return (((OM_uint32)1UL) << 16);
  else
    if (!mech->gss_acquire_cred)
      return ((((OM_uint32)16UL) << 16));
  union_cred = (gss_union_cred_t)input_cred_handle;
  if (union_cred != ((void *)0) && gssint_get_mechanism_cred(union_cred, selected_mech) != ((gss_cred_id_t)0))
    return ((((OM_uint32)17UL) << 16));
  if (union_cred == ((void *)0)) {
    union_cred = malloc((sizeof(gss_union_cred_desc)));
    if (union_cred == ((void *)0))
      return ((((OM_uint32)13UL) << 16));
    (void)memset(union_cred, 0, (sizeof(gss_union_cred_desc)));
    union_cred->loopback = union_cred;
  } else
    if (output_cred_handle != ((void *)0)) {
      status = copy_union_cred(minor_status, input_cred_handle, &union_cred);
      if (status != 0)
        return (status);
    }
  if (desired_name != ((gss_name_t)0)) {
    union_name = (gss_union_name_t)desired_name;
    if (union_name->mech_type && (((union_name->mech_type)->length == (selected_mech)->length) && (memcmp((union_name->mech_type)->elements, (selected_mech)->elements, (union_name->mech_type)->length) == 0))) {
      internal_name = union_name->mech_name;
    } else {
      if (gssint_import_internal_name(minor_status, selected_mech, union_name, &allocated_name) != 0) {
        status = (((OM_uint32)2UL) << 16);
        goto errout;
      }
      internal_name = allocated_name;
    }
  }
  if (cred_usage == 2)
    time_req = acceptor_time_req;
  else
    if (cred_usage == 1)
      time_req = initiator_time_req;
    else
      if (cred_usage == 0)
        time_req = (acceptor_time_req > initiator_time_req) ? acceptor_time_req : initiator_time_req;
      else
        time_req = 0;
  target_mechs.count = 1;
  target_mechs.elements = gssint_get_public_oid(selected_mech);
  if (target_mechs.elements == ((void *)0)) {
    status = (((OM_uint32)13UL) << 16);
    goto errout;
  }
  if (initiator_time_rec != ((void *)0) || acceptor_time_rec != ((void *)0))
    time_recp = &time_rec;
  if (mech->gss_acquire_cred_from) {
    status = mech->gss_acquire_cred_from(minor_status, internal_name, time_req, &target_mechs, cred_usage, cred_store, &cred, ((void *)0), time_recp);
  } else
    if (cred_store == ((gss_const_key_value_set_t)0)) {
      status = mech->gss_acquire_cred(minor_status, internal_name, time_req, &target_mechs, cred_usage, &cred, ((void *)0), time_recp);
    } else {
      status = (((OM_uint32)16UL) << 16);
      goto errout;
    }
  if (status != 0) {
    (*(minor_status) = gssint_mecherrmap_map(*(minor_status), &(mech)->mech_type));
    goto errout;
  }
  newptr = realloc(union_cred->mechs_array, (union_cred->count + 1) * (sizeof(gss_OID_desc)));
  if (newptr == ((void *)0)) {
    status = (((OM_uint32)13UL) << 16);
    goto errout;
  }
  union_cred->mechs_array = newptr;
  newptr = realloc(union_cred->cred_array, (union_cred->count + 1) * (sizeof(gss_cred_id_t)));
  if (newptr == ((void *)0)) {
    status = (((OM_uint32)13UL) << 16);
    goto errout;
  }
  union_cred->cred_array = newptr;
  if (acceptor_time_rec)
    if (cred_usage == 2 || cred_usage == 0)
      *acceptor_time_rec = time_rec;
  if (initiator_time_rec)
    if (cred_usage == 1 || cred_usage == 0)
      *initiator_time_rec = time_rec;
  oidbuf = malloc(selected_mech->length);
  if (oidbuf == ((void *)0)) {
    status = (((OM_uint32)13UL) << 16);
    goto errout;
  }
  union_cred->mechs_array[union_cred->count].elements = oidbuf;
  do {
    memcpy((&union_cred->mechs_array[union_cred->count])->elements, (selected_mech)->elements, (selected_mech)->length);
    (&union_cred->mechs_array[union_cred->count])->length = (selected_mech)->length;
  } while (0);
  if (actual_mechs != ((void *)0)) {
    status = gssint_make_public_oid_set(minor_status, union_cred->mechs_array, union_cred->count + 1, actual_mechs);
    if (((status) & ((((OM_uint32)255UL) << 24) | (((OM_uint32)255UL) << 16))))
      goto errout;
  }
  union_cred->cred_array[union_cred->count] = cred;
  union_cred->count++;
  if (output_cred_handle != ((void *)0))
    *output_cred_handle = (gss_cred_id_t)union_cred;
  if (allocated_name)
    (void)gssint_release_internal_name(&temp_minor_status, selected_mech, &allocated_name);
  return (0);
  errout:
  if (cred != ((void *)0) && mech->gss_release_cred)
    mech->gss_release_cred(&temp_minor_status, &cred);
  if (allocated_name)
    (void)gssint_release_internal_name(&temp_minor_status, selected_mech, &allocated_name);
  if (output_cred_handle != ((void *)0) && union_cred != ((void *)0)) {
    tmpcred = union_cred;
    (void)gss_release_cred(&temp_minor_status, &tmpcred);
  }
  free(oidbuf);
  return (status);
}

c_tu_end sourceTU

end Krb5.LibGssapiMechglue.GAcquireCred
