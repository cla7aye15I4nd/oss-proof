import C99.DSL

set_option maxRecDepth 2000000
set_option maxHeartbeats 0

namespace Krb5.LibGssapiMechglue.GAcquireCredImpName

open C99

c_tu_begin sourceTU "src/lib/gssapi/mechglue/g_acquire_cred_imp_name.c"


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

c_proto OM_uint32 gss_release_cred(OM_uint32 * arg0, gss_cred_id_t * arg1);

c_proto OM_uint32 gss_release_oid_set(OM_uint32 * arg0, gss_OID_set * arg1);

c_proto OM_uint32 gss_create_empty_oid_set(OM_uint32 * arg0, gss_OID_set * arg1);

c_proto OM_uint32 gss_add_oid_set_member(OM_uint32 * arg0, gss_OID arg1, gss_OID_set * arg2);

c_typedef const gss_buffer_desc * gss_const_buffer_t;

c_typedef const gss_OID_desc * gss_const_OID;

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

c_proto OM_uint32 gss_acquire_cred_impersonate_name(OM_uint32 * arg0, const gss_cred_id_t arg1, const gss_name_t arg2, OM_uint32 arg3, const gss_OID_set arg4, gss_cred_usage_t arg5, gss_cred_id_t * arg6, gss_OID_set * arg7, OM_uint32 * arg8);

c_proto OM_uint32 gss_add_cred_impersonate_name(OM_uint32 * arg0, gss_cred_id_t arg1, const gss_cred_id_t arg2, const gss_name_t arg3, const gss_OID arg4, gss_cred_usage_t arg5, OM_uint32 arg6, OM_uint32 arg7, gss_cred_id_t * arg8, gss_OID_set * arg9, OM_uint32 * arg10, OM_uint32 * arg11);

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

c_proto OM_uint32 generic_gss_copy_oid_set(OM_uint32 * arg0, const gss_OID_set_desc *const arg1, gss_OID_set * arg2);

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

c_fn static OM_uint32 val_acq_cred_impersonate_name_args(OM_uint32 * minor_status, const gss_cred_id_t impersonator_cred_handle, const gss_name_t desired_name, OM_uint32 time_req, gss_OID_set desired_mechs, gss_cred_usage_t cred_usage, gss_cred_id_t * output_cred_handle, gss_OID_set * actual_mechs, OM_uint32 * time_rec) {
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
  if (impersonator_cred_handle == ((gss_cred_id_t)0))
    return ((((OM_uint32)1UL) << 24) | (((OM_uint32)7UL) << 16));
  if (desired_name == ((gss_name_t)0))
    return ((((OM_uint32)1UL) << 24) | (((OM_uint32)2UL) << 16));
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

c_fn OM_uint32 gss_acquire_cred_impersonate_name(OM_uint32 * minor_status, const gss_cred_id_t impersonator_cred_handle, const gss_name_t desired_name, OM_uint32 time_req, const gss_OID_set desired_mechs, gss_cred_usage_t cred_usage, gss_cred_id_t * output_cred_handle, gss_OID_set * actual_mechs, OM_uint32 * time_rec) {
  OM_uint32 major = (((OM_uint32)13UL) << 16);
  OM_uint32 initTimeOut;
  OM_uint32 acceptTimeOut;
  OM_uint32 outTime = ((OM_uint32)4294967295UL);
  gss_OID_set_desc default_OID_set;
  gss_OID_set mechs;
  gss_OID_desc default_OID;
  gss_mechanism mech;
  unsigned int i;
  gss_union_cred_t creds;
  major = val_acq_cred_impersonate_name_args(minor_status, impersonator_cred_handle, desired_name, time_req, desired_mechs, cred_usage, output_cred_handle, actual_mechs, time_rec);
  if (major != 0)
    return (major);
  major = (((OM_uint32)13UL) << 16);
  if (desired_mechs == ((gss_OID_set)0)) {
    mech = gssint_get_mechanism(((void *)0));
    if (mech == ((void *)0))
      return ((((OM_uint32)1UL) << 16));
    mechs = &default_OID_set;
    default_OID_set.count = 1;
    default_OID_set.elements = &default_OID;
    default_OID.length = mech->mech_type.length;
    default_OID.elements = mech->mech_type.elements;
  } else
    mechs = desired_mechs;
  if (mechs->count == 0)
    return ((((OM_uint32)1UL) << 16));
  creds = (gss_union_cred_t)malloc((sizeof(gss_union_cred_desc)));
  if (creds == ((void *)0))
    return ((((OM_uint32)13UL) << 16));
  (void)memset(creds, 0, (sizeof(gss_union_cred_desc)));
  creds->loopback = creds;
  for (i = 0; i < mechs->count; i++) {
    major = gss_add_cred_impersonate_name(minor_status, (gss_cred_id_t)creds, impersonator_cred_handle, desired_name, &mechs->elements[i], cred_usage, time_req, time_req, ((void *)0), ((void *)0), &initTimeOut, &acceptTimeOut);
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
    }
  }
  if (creds->count < 1) {
    free(creds);
    return (major);
  }
  if (actual_mechs != ((void *)0)) {
    gss_OID_set_desc oids;
    oids.count = creds->count;
    oids.elements = creds->mechs_array;
    major = generic_gss_copy_oid_set(minor_status, &oids, actual_mechs);
    if (((major) & ((((OM_uint32)255UL) << 24) | (((OM_uint32)255UL) << 16)))) {
      (void)gss_release_cred(minor_status, (gss_cred_id_t *)&creds);
      return (major);
    }
  }
  if (time_rec)
    *time_rec = outTime;
  creds->loopback = creds;
  *output_cred_handle = (gss_cred_id_t)creds;
  return (0);
}

c_fn static OM_uint32 val_add_cred_impersonate_name_args(OM_uint32 * minor_status, gss_cred_id_t input_cred_handle, const gss_cred_id_t impersonator_cred_handle, gss_name_t desired_name, gss_OID desired_mech, gss_cred_usage_t cred_usage, OM_uint32 initiator_time_req, OM_uint32 acceptor_time_req, gss_cred_id_t * output_cred_handle, gss_OID_set * actual_mechs, OM_uint32 * initiator_time_rec, OM_uint32 * acceptor_time_rec) {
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
  if (impersonator_cred_handle == ((gss_cred_id_t)0))
    return ((((OM_uint32)1UL) << 24) | (((OM_uint32)7UL) << 16));
  if (desired_name == ((gss_name_t)0))
    return ((((OM_uint32)1UL) << 24) | (((OM_uint32)2UL) << 16));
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

c_fn OM_uint32 gss_add_cred_impersonate_name(OM_uint32 * minor_status, gss_cred_id_t input_cred_handle, const gss_cred_id_t impersonator_cred_handle, const gss_name_t desired_name, const gss_OID desired_mech, gss_cred_usage_t cred_usage, OM_uint32 initiator_time_req, OM_uint32 acceptor_time_req, gss_cred_id_t * output_cred_handle, gss_OID_set * actual_mechs, OM_uint32 * initiator_time_rec, OM_uint32 * acceptor_time_rec) {
  OM_uint32 status;
  OM_uint32 temp_minor_status;
  OM_uint32 time_req;
  OM_uint32 time_rec;
  gss_union_name_t union_name;
  gss_union_cred_t new_union_cred;
  gss_union_cred_t union_cred;
  gss_cred_id_t mech_impersonator_cred;
  gss_name_t internal_name = ((gss_name_t)0);
  gss_name_t allocated_name = ((gss_name_t)0);
  gss_mechanism mech;
  gss_cred_id_t cred = ((void *)0);
  gss_OID new_mechs_array = ((void *)0);
  gss_cred_id_t * new_cred_array = ((void *)0);
  gss_OID_set target_mechs = ((gss_OID_set)0);
  gss_OID selected_mech = ((gss_OID)0);
  status = val_add_cred_impersonate_name_args(minor_status, input_cred_handle, impersonator_cred_handle, desired_name, desired_mech, cred_usage, initiator_time_req, acceptor_time_req, output_cred_handle, actual_mechs, initiator_time_rec, acceptor_time_rec);
  if (status != 0)
    return (status);
  status = gssint_select_mech_type(minor_status, desired_mech, &selected_mech);
  if (status != 0)
    return status;
  mech = gssint_get_mechanism(selected_mech);
  if (!mech)
    return (((OM_uint32)1UL) << 16);
  else
    if (!mech->gss_acquire_cred_impersonate_name)
      return ((((OM_uint32)16UL) << 16));
  if (input_cred_handle == ((gss_cred_id_t)0)) {
    union_cred = malloc((sizeof(gss_union_cred_desc)));
    if (union_cred == ((void *)0))
      return ((((OM_uint32)13UL) << 16));
    (void)memset(union_cred, 0, (sizeof(gss_union_cred_desc)));
    internal_name = ((gss_name_t)0);
  } else {
    union_cred = (gss_union_cred_t)input_cred_handle;
    if (gssint_get_mechanism_cred(union_cred, selected_mech) != ((gss_cred_id_t)0))
      return ((((OM_uint32)17UL) << 16));
  }
  mech_impersonator_cred = gssint_get_mechanism_cred((gss_union_cred_t)impersonator_cred_handle, selected_mech);
  if (mech_impersonator_cred == ((gss_cred_id_t)0))
    return ((((OM_uint32)7UL) << 16));
  union_name = (gss_union_name_t)desired_name;
  if (union_name->mech_type && (((union_name->mech_type)->length == (selected_mech)->length) && (memcmp((union_name->mech_type)->elements, (selected_mech)->elements, (union_name->mech_type)->length) == 0)))
    internal_name = union_name->mech_name;
  else {
    if (gssint_import_internal_name(minor_status, selected_mech, union_name, &allocated_name) != 0)
      return ((((OM_uint32)2UL) << 16));
    internal_name = allocated_name;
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
  status = gss_create_empty_oid_set(minor_status, &target_mechs);
  if (status != 0)
    goto errout;
  status = gss_add_oid_set_member(minor_status, gssint_get_public_oid(selected_mech), &target_mechs);
  if (status != 0)
    goto errout;
  status = mech->gss_acquire_cred_impersonate_name(minor_status, mech_impersonator_cred, internal_name, time_req, target_mechs, cred_usage, &cred, ((void *)0), &time_rec);
  if (status != 0) {
    (*(minor_status) = gssint_mecherrmap_map(*(minor_status), &(mech)->mech_type));
    goto errout;
  }
  new_mechs_array = (gss_OID)malloc((sizeof(gss_OID_desc)) * (union_cred->count + 1));
  new_cred_array = (gss_cred_id_t *)malloc((sizeof(gss_cred_id_t)) * (union_cred->count + 1));
  if (!new_mechs_array || !new_cred_array) {
    status = (((OM_uint32)13UL) << 16);
    goto errout;
  }
  if (acceptor_time_rec)
    if (cred_usage == 2 || cred_usage == 0)
      *acceptor_time_rec = time_rec;
  if (initiator_time_rec)
    if (cred_usage == 1 || cred_usage == 0)
      *initiator_time_rec = time_rec;
  if (union_cred->count > 0) {
    memcpy(new_mechs_array, union_cred->mechs_array, (sizeof(gss_OID_desc)) * union_cred->count);
    memcpy(new_cred_array, union_cred->cred_array, (sizeof(gss_cred_id_t)) * union_cred->count);
  }
  new_cred_array[union_cred->count] = cred;
  if ((new_mechs_array[union_cred->count].elements = malloc(selected_mech->length)) == ((void *)0))
    goto errout;
  do {
    memcpy((&new_mechs_array[union_cred->count])->elements, (selected_mech)->elements, (selected_mech)->length);
    (&new_mechs_array[union_cred->count])->length = (selected_mech)->length;
  } while (0);
  if (actual_mechs != ((void *)0)) {
    status = gssint_make_public_oid_set(minor_status, new_mechs_array, union_cred->count + 1, actual_mechs);
    if (((status) & ((((OM_uint32)255UL) << 24) | (((OM_uint32)255UL) << 16)))) {
      free(new_mechs_array[union_cred->count].elements);
      goto errout;
    }
  }
  if (output_cred_handle == ((void *)0)) {
    free(union_cred->mechs_array);
    free(union_cred->cred_array);
    new_union_cred = union_cred;
  } else {
    new_union_cred = malloc((sizeof(gss_union_cred_desc)));
    if (new_union_cred == ((void *)0)) {
      free(new_mechs_array[union_cred->count].elements);
      goto errout;
    }
    *new_union_cred = *union_cred;
    *output_cred_handle = (gss_cred_id_t)new_union_cred;
  }
  new_union_cred->mechs_array = new_mechs_array;
  new_union_cred->cred_array = new_cred_array;
  new_union_cred->count++;
  new_union_cred->loopback = new_union_cred;
  if (allocated_name)
    (void)gssint_release_internal_name(&temp_minor_status, selected_mech, &allocated_name);
  if (target_mechs)
    (void)gss_release_oid_set(&temp_minor_status, &target_mechs);
  return (0);
  errout:
  if (new_mechs_array)
    free(new_mechs_array);
  if (new_cred_array)
    free(new_cred_array);
  if (cred != ((void *)0) && mech->gss_release_cred)
    mech->gss_release_cred(&temp_minor_status, &cred);
  if (allocated_name)
    (void)gssint_release_internal_name(&temp_minor_status, selected_mech, &allocated_name);
  if (target_mechs)
    (void)gss_release_oid_set(&temp_minor_status, &target_mechs);
  if (input_cred_handle == ((gss_cred_id_t)0) && union_cred)
    free(union_cred);
  return (status);
}

c_tu_end sourceTU

end Krb5.LibGssapiMechglue.GAcquireCredImpName
