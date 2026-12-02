import C99.DSL

set_option maxRecDepth 2000000
set_option maxHeartbeats 0

namespace Krb5.LibGssapiMechglue.GGlue

open C99

c_tu_begin sourceTU "src/lib/gssapi/mechglue/g_glue.c"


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

c_proto OM_uint32 gss_release_buffer(OM_uint32 * arg0, gss_buffer_t arg1);

c_proto OM_uint32 gss_release_oid(OM_uint32 * arg0, gss_OID * arg1);

c_typedef const gss_buffer_desc * gss_const_buffer_t;

c_typedef const gss_OID_desc * gss_const_OID;

c_struct gss_buffer_set_desc_struct {
  size_t count;
  gss_buffer_desc * elements;
};

c_typedef struct gss_buffer_set_desc_struct * gss_buffer_set_t;

c_proto OM_uint32 gss_release_buffer_set(OM_uint32 * arg0, gss_buffer_set_t * arg1);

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

c_proto void k5_buf_init_fixed(struct k5buf * buf, void * data, size_t space);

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

c_proto int gssint_g_get_token_header(struct k5input * in, gss_OID oid_out, size_t * token_len_out);

c_proto OM_uint32 generic_gss_copy_oid(OM_uint32 * arg0, const gss_OID_desc *const arg1, gss_OID * arg2);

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

c_struct gss_union_ctx_id_struct {
  struct gss_union_ctx_id_struct * loopback;
  gss_OID mech_type;
  gss_ctx_id_t internal_ctx_id;
};

c_typedef struct gss_union_ctx_id_struct * gss_union_ctx_id_t;

c_struct gss_name_struct {
  struct gss_name_struct * loopback;
  gss_OID name_type;
  gss_buffer_t external_name;
  gss_OID mech_type;
  gss_name_t mech_name;
};

c_typedef struct gss_name_struct gss_union_name_desc;

c_typedef struct gss_name_struct * gss_union_name_t;

c_struct gss_cred_id_struct {
  struct gss_cred_id_struct * loopback;
  int count;
  gss_OID mechs_array;
  gss_cred_id_t * cred_array;
};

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

c_proto gss_OID gssint_get_public_oid(gss_const_OID internal_oid);

c_proto gss_mechanism gssint_get_mechanism(gss_const_OID arg0);

c_proto OM_uint32 gssint_get_mech_type(gss_OID arg0, gss_buffer_t arg1);

c_proto OM_uint32 gssint_import_internal_name(OM_uint32 * arg0, gss_OID arg1, gss_union_name_t arg2, gss_name_t * arg3);

c_proto OM_uint32 gssint_export_internal_name(OM_uint32 * arg0, const gss_OID arg1, const gss_name_t arg2, gss_buffer_t arg3);

c_proto OM_uint32 gssint_display_internal_name(OM_uint32 * arg0, gss_OID arg1, gss_name_t arg2, gss_buffer_t arg3, gss_OID * arg4);

c_proto OM_uint32 gssint_release_internal_name(OM_uint32 * arg0, gss_OID arg1, gss_name_t * arg2);

c_proto OM_uint32 gssint_delete_internal_sec_context(OM_uint32 * arg0, gss_OID arg1, gss_ctx_id_t * arg2, gss_buffer_t arg3);

c_proto OM_uint32 gssint_convert_name_to_union_name(OM_uint32 * arg0, gss_mechanism arg1, gss_name_t arg2, gss_name_t * arg3);

c_proto gss_cred_id_t gssint_get_mechanism_cred(gss_union_cred_t arg0, gss_OID arg1);

c_proto OM_uint32 gssint_create_copy_buffer(const gss_buffer_t arg0, gss_buffer_t * arg1, int arg2);

c_proto OM_uint32 gssint_create_union_context(OM_uint32 * minor, gss_const_OID arg1, gss_union_ctx_id_t * arg2);

c_fn static inline size_t k5_der_len_len(size_t len) {
  size_t llen;
  if (len < 128)
    return 1;
  llen = 1;
  while (len > 0) {
    len >>= 8;
    llen++;
  }
  return llen;
}

c_fn static inline size_t k5_der_value_len(size_t contents_len) {
  return 1 + k5_der_len_len(contents_len) + contents_len;
}

c_fn static inline void k5_der_add_taglen(struct k5buf * buf, uint8_t idbyte, size_t len) {
  uint8_t * p;
  size_t llen = k5_der_len_len(len);
  p = k5_buf_get_space(buf, 1 + llen);
  if (p == ((void *)0))
    return;
  *p++ = idbyte;
  if (len < 128) {
    *p = len;
  } else {
    *p = 128 | (llen - 1);
    p += llen;
    while (len > 0) {
      *.-p = len & 255;
      len >>= 8;
    }
  }
}

c_fn static inline void k5_der_add_value(struct k5buf * buf, uint8_t idbyte, const void * contents, size_t len) {
  k5_der_add_taglen(buf, idbyte, len);
  k5_buf_add_len(buf, contents, len);
}

c_fn static inline _Bool k5_der_get_taglen(struct k5input * in, uint8_t idbyte, size_t * len_out) {
  uint8_t lenbyte;
  uint8_t i;
  size_t len;
  if (in->status || in->len == 0 || *in->ptr != idbyte)
    return 0;
  (void)k5_input_get_byte(in);
  lenbyte = k5_input_get_byte(in);
  if (lenbyte < 128) {
    len = lenbyte;
  } else {
    len = 0;
    for (i = 0; i < (lenbyte & 127); i++) {
      if (len > ((18446744073709551615UL) >> 8)) {
        k5_input_set_status(in, 75);
        return 0;
      }
      len = (len << 8) | k5_input_get_byte(in);
    }
  }
  if (in->status)
    return 0;
  *len_out = len;
  return 1;
}

c_fn static inline _Bool k5_der_get_value(struct k5input * in, uint8_t idbyte, struct k5input * contents_out) {
  size_t len;
  const void * bytes;
  if (!k5_der_get_taglen(in, idbyte, &len))
    return 0;
  bytes = k5_input_get_bytes(in, len);
  if (bytes == ((void *)0))
    return 0;
  k5_input_init(contents_out, bytes, len);
  return 1;
}

c_global extern gss_mechanism * gssint_mechs_array;

c_global static gss_OID_desc gss_ntlm_mechanism_oid_desc = { 10, (void *)__c_bytes "2b06010401823702020a" };

c_global static gss_OID_desc gss_spnego_mechanism_oid_desc = { 6, (void *)"+\x06\x01\x05\x05\x02" };

c_global static gss_OID_desc gss_krb5_mechanism_oid_desc = { 9, (void *)__c_bytes "2a864886f712010202" };

c_fn OM_uint32 gssint_get_mech_type(gss_OID OID, gss_buffer_t token) {
  struct k5input in;
  size_t tlen;
  if (token->length >= (sizeof(("NTLMSSP"))) && memcmp(token->value, "NTLMSSP", (sizeof(("NTLMSSP")))) == 0) {
    *OID = gss_ntlm_mechanism_oid_desc;
  } else
    if (token->length != 0 && ((char *)token->value)[0] == 110) {
      *OID = gss_krb5_mechanism_oid_desc;
    } else
      if (token->length == 0) {
        *OID = gss_spnego_mechanism_oid_desc;
      } else {
        k5_input_init(&in, token->value, token->length);
        return (gssint_g_get_token_header(&in, OID, &tlen) ? 0 : (((OM_uint32)9UL) << 16));
      }
  return (0);
}

c_fn static OM_uint32 import_internal_attributes(OM_uint32 * minor, gss_mechanism dmech, gss_union_name_t sname, gss_name_t dname) {
  OM_uint32 major;
  OM_uint32 tmpMinor;
  gss_mechanism smech;
  gss_buffer_set_t attrs = ((gss_buffer_set_t)0);
  size_t i;
  if (sname->mech_name == ((gss_name_t)0))
    return ((((OM_uint32)16UL) << 16));
  smech = gssint_get_mechanism(sname->mech_type);
  if (smech == ((void *)0))
    return ((((OM_uint32)1UL) << 16));
  if (smech->gss_inquire_name == ((void *)0) || smech->gss_get_name_attribute == ((void *)0))
    return ((((OM_uint32)16UL) << 16));
  if (dmech->gss_set_name_attribute == ((void *)0))
    return ((((OM_uint32)16UL) << 16));
  major = smech->gss_inquire_name(minor, sname->mech_name, ((void *)0), ((void *)0), &attrs);
  if (((major) & ((((OM_uint32)255UL) << 24) | (((OM_uint32)255UL) << 16))) || attrs == ((gss_buffer_set_t)0)) {
    gss_release_buffer_set(&tmpMinor, &attrs);
    return (major);
  }
  for (i = 0; i < attrs->count; i++) {
    int more = -1;
    while (more != 0) {
      gss_buffer_desc value;
      gss_buffer_desc display_value;
      int authenticated;
      int complete;
      major = smech->gss_get_name_attribute(minor, sname->mech_name, &attrs->elements[i], &authenticated, &complete, &value, &display_value, &more);
      if (((major) & ((((OM_uint32)255UL) << 24) | (((OM_uint32)255UL) << 16))))
        continue;
      if (authenticated) {
        dmech->gss_set_name_attribute(minor, dname, complete, &attrs->elements[i], &value);
      }
      gss_release_buffer(&tmpMinor, &value);
      gss_release_buffer(&tmpMinor, &display_value);
    }
  }
  gss_release_buffer_set(&tmpMinor, &attrs);
  return (0);
}

c_fn OM_uint32 gssint_import_internal_name(OM_uint32 * minor_status, gss_OID mech_type, gss_union_name_t union_name, gss_name_t * internal_name) {
  OM_uint32 status;
  OM_uint32 tmpMinor;
  gss_mechanism mech;
  gss_OID public_mech;
  mech = gssint_get_mechanism(mech_type);
  if (mech == ((void *)0))
    return ((((OM_uint32)1UL) << 16));
  if (union_name->mech_type != ((gss_OID)0) && union_name->mech_name != ((gss_name_t)0) && (((union_name->mech_type)->length == (mech_type)->length) && (memcmp((union_name->mech_type)->elements, (mech_type)->elements, (union_name->mech_type)->length) == 0)) && mech->gss_duplicate_name != ((void *)0)) {
    status = mech->gss_duplicate_name(minor_status, union_name->mech_name, internal_name);
    if (status != (((OM_uint32)16UL) << 16)) {
      if (status != 0)
        (*(minor_status) = gssint_mecherrmap_map(*(minor_status), &(mech)->mech_type));
      return (status);
    }
  }
  if (mech->gssspi_import_name_by_mech) {
    public_mech = gssint_get_public_oid(mech_type);
    status = mech->gssspi_import_name_by_mech(minor_status, public_mech, union_name->external_name, union_name->name_type, internal_name);
  } else
    if (mech->gss_import_name) {
      status = mech->gss_import_name(minor_status, union_name->external_name, union_name->name_type, internal_name);
    } else {
      return ((((OM_uint32)16UL) << 16));
    }
  if (status == 0) {
    (void)import_internal_attributes(&tmpMinor, mech, union_name, *internal_name);
  } else {
    (*(minor_status) = gssint_mecherrmap_map(*(minor_status), &(mech)->mech_type));
  }
  return (status);
}

c_fn OM_uint32 gssint_export_internal_name(OM_uint32 * minor_status, const gss_OID mech_type, const gss_name_t internal_name, gss_buffer_t name_buf) {
  OM_uint32 status;
  gss_mechanism mech;
  gss_buffer_desc dispName;
  gss_OID nameOid;
  int mech_der_len = 0;
  struct k5buf buf;
  mech = gssint_get_mechanism(mech_type);
  if (!mech)
    return ((((OM_uint32)1UL) << 16));
  if (mech->gss_export_name) {
    status = mech->gss_export_name(minor_status, internal_name, name_buf);
    if (status != 0)
      (*(minor_status) = gssint_mecherrmap_map(*(minor_status), &(mech)->mech_type));
    return status;
  }
  if (!mech->gss_display_name)
    return ((((OM_uint32)16UL) << 16));
  if ((status = mech->gss_display_name(minor_status, internal_name, &dispName, &nameOid)) != 0) {
    (*(minor_status) = gssint_mecherrmap_map(*(minor_status), &(mech)->mech_type));
    return (status);
  }
  mech_der_len = k5_der_value_len(mech_type->length);
  name_buf->length = 2 + 2 + mech_der_len + 4 + dispName.length;
  name_buf->value = gssalloc_malloc(name_buf->length);
  if (name_buf->value == ((void *)0)) {
    name_buf->length = 0;
    (void)gss_release_buffer(&status, &dispName);
    return ((((OM_uint32)13UL) << 16));
  }
  k5_buf_init_fixed(&buf, name_buf->value, name_buf->length);
  k5_buf_add_len(&buf, "\x04\x01", 2);
  k5_buf_add_uint16_be(&buf, mech_der_len);
  k5_der_add_value(&buf, 6, mech_type->elements, mech_type->length);
  k5_buf_add_uint32_be(&buf, dispName.length);
  k5_buf_add_len(&buf, dispName.value, dispName.length);
  ((void)(sizeof((__assert_single_arg(buf.len == name_buf->length)))), __c_stmt_expr({ if (buf.len == name_buf->length) { } else __assert_fail("buf.len == name_buf->length", "g_glue.c", 282, __PRETTY_FUNCTION__); }));
  (void)gss_release_buffer(minor_status, &dispName);
  return (0);
}

c_fn OM_uint32 gssint_display_internal_name(OM_uint32 * minor_status, gss_OID mech_type, gss_name_t internal_name, gss_buffer_t external_name, gss_OID * name_type) {
  OM_uint32 status;
  gss_mechanism mech;
  mech = gssint_get_mechanism(mech_type);
  if (mech) {
    if (mech->gss_display_name) {
      status = mech->gss_display_name(minor_status, internal_name, external_name, name_type);
      if (status != 0)
        (*(minor_status) = gssint_mecherrmap_map(*(minor_status), &(mech)->mech_type));
    } else
      status = (((OM_uint32)16UL) << 16);
    return (status);
  }
  return ((((OM_uint32)1UL) << 16));
}

c_fn OM_uint32 gssint_release_internal_name(OM_uint32 * minor_status, gss_OID mech_type, gss_name_t * internal_name) {
  OM_uint32 status;
  gss_mechanism mech;
  mech = gssint_get_mechanism(mech_type);
  if (mech) {
    if (mech->gss_release_name) {
      status = mech->gss_release_name(minor_status, internal_name);
      if (status != 0)
        (*(minor_status) = gssint_mecherrmap_map(*(minor_status), &(mech)->mech_type));
    } else
      status = (((OM_uint32)16UL) << 16);
    return (status);
  }
  return ((((OM_uint32)1UL) << 16));
}

c_fn OM_uint32 gssint_delete_internal_sec_context(OM_uint32 * minor_status, gss_OID mech_type, gss_ctx_id_t * internal_ctx, gss_buffer_t output_token) {
  OM_uint32 status;
  gss_mechanism mech;
  mech = gssint_get_mechanism(mech_type);
  if (mech) {
    if (mech->gss_delete_sec_context)
      status = mech->gss_delete_sec_context(minor_status, internal_ctx, output_token);
    else
      status = (((OM_uint32)16UL) << 16);
    return (status);
  }
  return ((((OM_uint32)1UL) << 16));
}

c_fn OM_uint32 gssint_convert_name_to_union_name(OM_uint32 * minor_status, gss_mechanism mech, gss_name_t internal_name, gss_name_t * external_name) {
  OM_uint32 major_status;
  OM_uint32 tmp;
  gss_union_name_t union_name;
  gss_OID name_type;
  union_name = (gss_union_name_t)malloc((sizeof(gss_union_name_desc)));
  if (!union_name) {
    major_status = (((OM_uint32)13UL) << 16);
    *minor_status = 12;
    (*(minor_status) = gssint_mecherrmap_map_errcode(*(minor_status)));
    goto allocation_failure;
  }
  union_name->mech_type = 0;
  union_name->mech_name = internal_name;
  union_name->name_type = 0;
  union_name->external_name = 0;
  major_status = generic_gss_copy_oid(minor_status, &mech->mech_type, &union_name->mech_type);
  if (major_status != 0) {
    (*(minor_status) = gssint_mecherrmap_map_errcode(*(minor_status)));
    goto allocation_failure;
  }
  union_name->external_name = (gss_buffer_t)malloc((sizeof(gss_buffer_desc)));
  if (!union_name->external_name) {
    major_status = (((OM_uint32)13UL) << 16);
    goto allocation_failure;
  }
  union_name->external_name->length = 0;
  union_name->external_name->value = ((void *)0);
  major_status = mech->gss_display_name(minor_status, internal_name, union_name->external_name, &name_type);
  if (major_status != 0) {
    (*(minor_status) = gssint_mecherrmap_map(*(minor_status), &(mech)->mech_type));
    goto allocation_failure;
  }
  major_status = generic_gss_copy_oid(minor_status, name_type, &union_name->name_type);
  if (major_status != 0) {
    (*(minor_status) = gssint_mecherrmap_map_errcode(*(minor_status)));
    goto allocation_failure;
  }
  union_name->loopback = union_name;
  *external_name = union_name;
  return (0);
  allocation_failure:
  if (union_name) {
    if (union_name->external_name) {
      if (union_name->external_name->value)
        free(union_name->external_name->value);
      free(union_name->external_name);
    }
    if (union_name->name_type)
      gss_release_oid(&tmp, &union_name->name_type);
    if (union_name->mech_type)
      gss_release_oid(&tmp, &union_name->mech_type);
    free(union_name);
  }
  if (internal_name)
    (void)gssint_release_internal_name(&tmp, &mech->mech_type, &internal_name);
  return (major_status);
}

c_fn gss_cred_id_t gssint_get_mechanism_cred(gss_union_cred_t union_cred, gss_OID mech_type) {
  int i;
  if (union_cred == ((gss_cred_id_t)0))
    return ((gss_cred_id_t)0);
  for (i = 0; i < union_cred->count; i++) {
    if ((((mech_type)->length == (&union_cred->mechs_array[i])->length) && (memcmp((mech_type)->elements, (&union_cred->mechs_array[i])->elements, (mech_type)->length) == 0)))
      return union_cred->cred_array[i];
  }
  return ((gss_cred_id_t)0);
}

c_fn OM_uint32 gssint_create_copy_buffer(const gss_buffer_t srcBuf, gss_buffer_t * destBuf, int addNullChar) {
  gss_buffer_t aBuf;
  unsigned int len;
  if (destBuf == ((void *)0))
    return ((((OM_uint32)2UL) << 24));
  *destBuf = 0;
  aBuf = (gss_buffer_t)malloc((sizeof(gss_buffer_desc)));
  if (!aBuf)
    return ((((OM_uint32)13UL) << 16));
  if (addNullChar)
    len = srcBuf->length + 1;
  else
    len = srcBuf->length;
  if (!(aBuf->value = (void *)gssalloc_malloc(len))) {
    free(aBuf);
    return ((((OM_uint32)13UL) << 16));
  }
  (void)memcpy(aBuf->value, srcBuf->value, srcBuf->length);
  aBuf->length = srcBuf->length;
  *destBuf = aBuf;
  if (addNullChar)
    ((char *)aBuf->value)[aBuf->length] = '\x00';
  return (0);
}

c_fn OM_uint32 gssint_create_union_context(OM_uint32 * minor, gss_const_OID mech_oid, gss_union_ctx_id_t * ctx_out) {
  OM_uint32 status;
  gss_union_ctx_id_t ctx;
  *ctx_out = ((void *)0);
  ctx = calloc(1, (sizeof((*ctx))));
  if (ctx == ((void *)0)) {
    *minor = 12;
    return (((OM_uint32)13UL) << 16);
  }
  status = generic_gss_copy_oid(minor, mech_oid, &ctx->mech_type);
  if (status != 0) {
    free(ctx);
    return status;
  }
  ctx->loopback = ctx;
  ctx->internal_ctx_id = ((gss_ctx_id_t)0);
  *ctx_out = ctx;
  return 0;
}

c_tu_end sourceTU

end Krb5.LibGssapiMechglue.GGlue
