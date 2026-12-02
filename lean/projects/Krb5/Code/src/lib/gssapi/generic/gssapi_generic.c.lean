import C99.DSL

set_option maxRecDepth 2000000
set_option maxHeartbeats 0

namespace Krb5.LibGssapiGeneric.GssapiGeneric

open C99

c_tu_begin sourceTU "src/lib/gssapi/generic/gssapi_generic.c"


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

c_typedef struct gss_buffer_desc_struct gss_buffer_desc;

c_typedef struct gss_buffer_desc_struct * gss_buffer_t;

c_global extern gss_OID GSS_C_NT_USER_NAME;

c_global extern gss_OID GSS_C_NT_MACHINE_UID_NAME;

c_global extern gss_OID GSS_C_NT_STRING_UID_NAME;

c_global extern gss_OID GSS_C_NT_HOSTBASED_SERVICE_X;

c_global extern gss_OID GSS_C_NT_HOSTBASED_SERVICE;

c_global extern gss_OID GSS_C_NT_ANONYMOUS;

c_global extern gss_OID GSS_C_NT_EXPORT_NAME;

c_typedef const gss_OID_desc * gss_const_OID;

c_global extern gss_const_OID GSS_C_MA_MECH_CONCRETE;

c_global extern gss_const_OID GSS_C_MA_MECH_PSEUDO;

c_global extern gss_const_OID GSS_C_MA_MECH_COMPOSITE;

c_global extern gss_const_OID GSS_C_MA_MECH_NEGO;

c_global extern gss_const_OID GSS_C_MA_MECH_GLUE;

c_global extern gss_const_OID GSS_C_MA_NOT_MECH;

c_global extern gss_const_OID GSS_C_MA_DEPRECATED;

c_global extern gss_const_OID GSS_C_MA_NOT_DFLT_MECH;

c_global extern gss_const_OID GSS_C_MA_ITOK_FRAMED;

c_global extern gss_const_OID GSS_C_MA_AUTH_INIT;

c_global extern gss_const_OID GSS_C_MA_AUTH_TARG;

c_global extern gss_const_OID GSS_C_MA_AUTH_INIT_INIT;

c_global extern gss_const_OID GSS_C_MA_AUTH_TARG_INIT;

c_global extern gss_const_OID GSS_C_MA_AUTH_INIT_ANON;

c_global extern gss_const_OID GSS_C_MA_AUTH_TARG_ANON;

c_global extern gss_const_OID GSS_C_MA_DELEG_CRED;

c_global extern gss_const_OID GSS_C_MA_INTEG_PROT;

c_global extern gss_const_OID GSS_C_MA_CONF_PROT;

c_global extern gss_const_OID GSS_C_MA_MIC;

c_global extern gss_const_OID GSS_C_MA_WRAP;

c_global extern gss_const_OID GSS_C_MA_PROT_READY;

c_global extern gss_const_OID GSS_C_MA_REPLAY_DET;

c_global extern gss_const_OID GSS_C_MA_OOS_DET;

c_global extern gss_const_OID GSS_C_MA_CBINDINGS;

c_global extern gss_const_OID GSS_C_MA_PFS;

c_global extern gss_const_OID GSS_C_MA_COMPRESS;

c_global extern gss_const_OID GSS_C_MA_CTX_TRANS;

c_global extern gss_OID gss_nt_user_name;

c_global extern gss_OID gss_nt_machine_uid_name;

c_global extern gss_OID gss_nt_string_uid_name;

c_global extern gss_OID gss_nt_service_name_v2;

c_global extern gss_OID gss_nt_service_name;

c_global extern gss_OID gss_nt_exported_name;

c_global extern gss_OID GSS_C_INQ_SSPI_SESSION_KEY;

c_global extern gss_OID GSS_C_INQ_ODBC_SESSION_KEY;

c_global extern gss_OID GSS_C_INQ_NEGOEX_KEY;

c_global extern gss_OID GSS_C_INQ_NEGOEX_VERIFY_KEY;

c_global extern gss_buffer_t GSS_C_ATTR_LOCAL_LOGIN_USER;

c_global extern gss_OID GSS_C_NT_COMPOSITE_EXPORT;

c_global extern gss_const_OID GSS_C_MA_NEGOEX_AND_SPNEGO;

c_global extern gss_OID GSS_C_SEC_CONTEXT_SASL_SSF;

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

c_proto int gssint_g_make_string_buffer(const char * str, gss_buffer_t buffer);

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

c_global extern gss_OID_set gss_ma_known_attrs;

c_proto OM_uint32 generic_gss_display_mech_attr(OM_uint32 * minor_status, gss_const_OID mech_attr, gss_buffer_t name, gss_buffer_t short_desc, gss_buffer_t long_desc);

c_global static const gss_OID_desc const_oids[41] = {
  { 10, (void *)__c_bytes "2a864886f71201020101" }, { 10, (void *)__c_bytes "2a864886f71201020102" }, { 10, (void *)__c_bytes "2a864886f71201020103" }, { 6, (void *)"+\x06\x01\x05\x06\x02" }, { 10, (void *)__c_bytes "2a864886f71201020104" }, { 6, (void *)"+\x06\x01\x05\x06\x03" }, { 6, (void *)"+\x06\x01\x05\x06\x04" }, { 6, (void *)"+\x06\x01\x05\x06\x06" },
  { 11, (void *)__c_bytes "2a864886f7120102020505" }, { 11, (void *)__c_bytes "2a864886f7120102020510" }, { 11, (void *)__c_bytes "2a864886f7120102020511" }, { 7, (void *)"+\x06\x01\x05\x05\x0d\x01" }, { 7, (void *)"+\x06\x01\x05\x05\x0d\x02" }, { 7, (void *)"+\x06\x01\x05\x05\x0d\x03" }, { 7, (void *)"+\x06\x01\x05\x05\x0d\x04" }, { 7, (void *)"+\x06\x01\x05\x05\x0d\x05" },
  { 7, (void *)"+\x06\x01\x05\x05\x0d\x06" }, { 7, (void *)"+\x06\x01\x05\x05\x0d\x07" }, { 7, (void *)"+\x06\x01\x05\x05\x0d\x08" }, { 7, (void *)"+\x06\x01\x05\x05\x0d\x09" }, { 7, (void *)"+\x06\x01\x05\x05\x0d\x0a" }, { 7, (void *)"+\x06\x01\x05\x05\x0d\x0b" }, { 7, (void *)"+\x06\x01\x05\x05\x0d\x0c" }, { 7, (void *)"+\x06\x01\x05\x05\x0d\x0d" },
  { 7, (void *)"+\x06\x01\x05\x05\x0d\x0e" }, { 7, (void *)"+\x06\x01\x05\x05\x0d\x0f" }, { 7, (void *)"+\x06\x01\x05\x05\x0d\x10" }, { 7, (void *)"+\x06\x01\x05\x05\x0d\x11" }, { 7, (void *)"+\x06\x01\x05\x05\x0d\x12" }, { 7, (void *)"+\x06\x01\x05\x05\x0d\x13" }, { 7, (void *)"+\x06\x01\x05\x05\x0d\x14" }, { 7, (void *)"+\x06\x01\x05\x05\x0d\x15" },
  { 7, (void *)"+\x06\x01\x05\x05\x0d\x16" }, { 7, (void *)"+\x06\x01\x05\x05\x0d\x17" }, { 7, (void *)"+\x06\x01\x05\x05\x0d\x18" }, { 7, (void *)"+\x06\x01\x05\x05\x0d\x19" }, { 7, (void *)"+\x06\x01\x05\x05\x0d\x1a" }, { 7, (void *)"+\x06\x01\x05\x05\x0d\x1b" }, { 11, (void *)__c_bytes "2a864886f7120102020512" }, { 11, (void *)__c_bytes "2a864886f712010202050f" },
  { 11, (void *)__c_bytes "2a864886f71201020205050b" }
};

c_global gss_OID GSS_C_NT_USER_NAME = ((gss_OID_desc *)const_oids) + 0;

c_global gss_OID gss_nt_user_name = ((gss_OID_desc *)const_oids) + 0;

c_global gss_OID GSS_C_NT_MACHINE_UID_NAME = ((gss_OID_desc *)const_oids) + 1;

c_global gss_OID gss_nt_machine_uid_name = ((gss_OID_desc *)const_oids) + 1;

c_global gss_OID GSS_C_NT_STRING_UID_NAME = ((gss_OID_desc *)const_oids) + 2;

c_global gss_OID gss_nt_string_uid_name = ((gss_OID_desc *)const_oids) + 2;

c_global gss_OID GSS_C_NT_HOSTBASED_SERVICE_X = ((gss_OID_desc *)const_oids) + 3;

c_global gss_OID gss_nt_service_name_v2 = ((gss_OID_desc *)const_oids) + 3;

c_global gss_OID GSS_C_NT_HOSTBASED_SERVICE = ((gss_OID_desc *)const_oids) + 4;

c_global gss_OID gss_nt_service_name = ((gss_OID_desc *)const_oids) + 4;

c_global gss_OID GSS_C_NT_ANONYMOUS = ((gss_OID_desc *)const_oids) + 5;

c_global gss_OID GSS_C_NT_EXPORT_NAME = ((gss_OID_desc *)const_oids) + 6;

c_global gss_OID gss_nt_exported_name = ((gss_OID_desc *)const_oids) + 6;

c_global gss_OID GSS_C_NT_COMPOSITE_EXPORT = ((gss_OID_desc *)const_oids) + 7;

c_global gss_OID GSS_C_INQ_SSPI_SESSION_KEY = ((gss_OID_desc *)const_oids) + 8;

c_global gss_OID GSS_C_INQ_NEGOEX_KEY = ((gss_OID_desc *)const_oids) + 9;

c_global gss_OID GSS_C_INQ_NEGOEX_VERIFY_KEY = ((gss_OID_desc *)const_oids) + 10;

c_global gss_const_OID GSS_C_MA_MECH_CONCRETE = ((gss_OID_desc *)const_oids) + 11;

c_global gss_const_OID GSS_C_MA_MECH_PSEUDO = ((gss_OID_desc *)const_oids) + 12;

c_global gss_const_OID GSS_C_MA_MECH_COMPOSITE = ((gss_OID_desc *)const_oids) + 13;

c_global gss_const_OID GSS_C_MA_MECH_NEGO = ((gss_OID_desc *)const_oids) + 14;

c_global gss_const_OID GSS_C_MA_MECH_GLUE = ((gss_OID_desc *)const_oids) + 15;

c_global gss_const_OID GSS_C_MA_NOT_MECH = ((gss_OID_desc *)const_oids) + 16;

c_global gss_const_OID GSS_C_MA_DEPRECATED = ((gss_OID_desc *)const_oids) + 17;

c_global gss_const_OID GSS_C_MA_NOT_DFLT_MECH = ((gss_OID_desc *)const_oids) + 18;

c_global gss_const_OID GSS_C_MA_ITOK_FRAMED = ((gss_OID_desc *)const_oids) + 19;

c_global gss_const_OID GSS_C_MA_AUTH_INIT = ((gss_OID_desc *)const_oids) + 20;

c_global gss_const_OID GSS_C_MA_AUTH_TARG = ((gss_OID_desc *)const_oids) + 21;

c_global gss_const_OID GSS_C_MA_AUTH_INIT_INIT = ((gss_OID_desc *)const_oids) + 22;

c_global gss_const_OID GSS_C_MA_AUTH_TARG_INIT = ((gss_OID_desc *)const_oids) + 23;

c_global gss_const_OID GSS_C_MA_AUTH_INIT_ANON = ((gss_OID_desc *)const_oids) + 24;

c_global gss_const_OID GSS_C_MA_AUTH_TARG_ANON = ((gss_OID_desc *)const_oids) + 25;

c_global gss_const_OID GSS_C_MA_DELEG_CRED = ((gss_OID_desc *)const_oids) + 26;

c_global gss_const_OID GSS_C_MA_INTEG_PROT = ((gss_OID_desc *)const_oids) + 27;

c_global gss_const_OID GSS_C_MA_CONF_PROT = ((gss_OID_desc *)const_oids) + 28;

c_global gss_const_OID GSS_C_MA_MIC = ((gss_OID_desc *)const_oids) + 29;

c_global gss_const_OID GSS_C_MA_WRAP = ((gss_OID_desc *)const_oids) + 30;

c_global gss_const_OID GSS_C_MA_PROT_READY = ((gss_OID_desc *)const_oids) + 31;

c_global gss_const_OID GSS_C_MA_REPLAY_DET = ((gss_OID_desc *)const_oids) + 32;

c_global gss_const_OID GSS_C_MA_OOS_DET = ((gss_OID_desc *)const_oids) + 33;

c_global gss_const_OID GSS_C_MA_CBINDINGS = ((gss_OID_desc *)const_oids) + 34;

c_global gss_const_OID GSS_C_MA_PFS = ((gss_OID_desc *)const_oids) + 35;

c_global gss_const_OID GSS_C_MA_COMPRESS = ((gss_OID_desc *)const_oids) + 36;

c_global gss_const_OID GSS_C_MA_CTX_TRANS = ((gss_OID_desc *)const_oids) + 37;

c_global gss_const_OID GSS_C_MA_NEGOEX_AND_SPNEGO = ((gss_OID_desc *)const_oids) + 38;

c_global gss_OID GSS_C_SEC_CONTEXT_SASL_SSF = ((gss_OID_desc *)const_oids) + 39;

c_global gss_OID GSS_C_INQ_ODBC_SESSION_KEY = ((gss_OID_desc *)const_oids) + 40;

c_global static gss_OID_set_desc gss_ma_known_attrs_desc = { 28, ((gss_OID_desc *)const_oids) + 11 };

c_global gss_OID_set gss_ma_known_attrs = &gss_ma_known_attrs_desc;

c_struct mech_attr_info_desc {
  gss_OID mech_attr;
  const char * name;
  const char * short_desc;
  const char * long_desc;
};

c_global static struct mech_attr_info_desc mech_attr_info[28] = {
  { ((gss_OID_desc *)const_oids) + 11, "GSS_C_MA_MECH_CONCRETE", "concrete-mech", "Mechanism is neither a pseudo-mechanism nor a composite mechanism." }, { ((gss_OID_desc *)const_oids) + 12, "GSS_C_MA_MECH_PSEUDO", "pseudo-mech", "Mechanism is a pseudo-mechanism." }, { ((gss_OID_desc *)const_oids) + 13, "GSS_C_MA_MECH_COMPOSITE", "composite-mech", "Mechanism is a composite of other mechanisms." }, { ((gss_OID_desc *)const_oids) + 14, "GSS_C_MA_MECH_NEGO", "mech-negotiation-mech", "Mechanism negotiates other mechanisms." }, { ((gss_OID_desc *)const_oids) + 15, "GSS_C_MA_MECH_GLUE", "mech-glue", "OID is not a mechanism but the GSS-API itself." }, { ((gss_OID_desc *)const_oids) + 16, "GSS_C_MA_NOT_MECH", "not-mech", "Known OID but not a mechanism OID." }, { ((gss_OID_desc *)const_oids) + 17, "GSS_C_MA_DEPRECATED", "mech-deprecated", "Mechanism is deprecated." }, { ((gss_OID_desc *)const_oids) + 18, "GSS_C_MA_NOT_DFLT_MECH", "mech-not-default", "Mechanism must not be used as a default mechanism." },
  { ((gss_OID_desc *)const_oids) + 19, "GSS_C_MA_ITOK_FRAMED", "initial-is-framed", "Mechanism's initial contexts are properly framed." }, { ((gss_OID_desc *)const_oids) + 20, "GSS_C_MA_AUTH_INIT", "auth-init-princ", "Mechanism supports authentication of initiator to acceptor." }, { ((gss_OID_desc *)const_oids) + 21, "GSS_C_MA_AUTH_TARG", "auth-targ-princ", "Mechanism supports authentication of acceptor to initiator." }, { ((gss_OID_desc *)const_oids) + 22, "GSS_C_MA_AUTH_INIT_INIT", "auth-init-princ-initial", "Mechanism supports authentication of initiator using initial credentials." }, { ((gss_OID_desc *)const_oids) + 23, "GSS_C_MA_AUTH_TARG_INIT", "auth-target-princ-initial", "Mechanism supports authentication of acceptor using initial credentials." }, { ((gss_OID_desc *)const_oids) + 24, "GSS_C_MA_AUTH_INIT_ANON", "auth-init-princ-anon", "Mechanism supports GSS_C_NT_ANONYMOUS as an initiator name." }, { ((gss_OID_desc *)const_oids) + 25, "GSS_C_MA_AUTH_TARG_ANON", "auth-targ-princ-anon", "Mechanism supports GSS_C_NT_ANONYMOUS as an acceptor name." }, { ((gss_OID_desc *)const_oids) + 26, "GSS_C_MA_DELEG_CRED", "deleg-cred", "Mechanism supports credential delegation." },
  { ((gss_OID_desc *)const_oids) + 27, "GSS_C_MA_INTEG_PROT", "integ-prot", "Mechanism supports per-message integrity protection." }, { ((gss_OID_desc *)const_oids) + 28, "GSS_C_MA_CONF_PROT", "conf-prot", "Mechanism supports per-message confidentiality protection." }, { ((gss_OID_desc *)const_oids) + 29, "GSS_C_MA_MIC", "mic", "Mechanism supports Message Integrity Code (MIC) tokens." }, { ((gss_OID_desc *)const_oids) + 30, "GSS_C_MA_WRAP", "wrap", "Mechanism supports wrap tokens." }, { ((gss_OID_desc *)const_oids) + 31, "GSS_C_MA_PROT_READY", "prot-ready", "Mechanism supports per-message proteciton prior to full context establishment." }, { ((gss_OID_desc *)const_oids) + 32, "GSS_C_MA_REPLAY_DET", "replay-detection", "Mechanism supports replay detection." }, { ((gss_OID_desc *)const_oids) + 33, "GSS_C_MA_OOS_DET", "oos-detection", "Mechanism supports out-of-sequence detection." }, { ((gss_OID_desc *)const_oids) + 34, "GSS_C_MA_CBINDINGS", "channel-bindings", "Mechanism supports channel bindings." },
  { ((gss_OID_desc *)const_oids) + 35, "GSS_C_MA_PFS", "pfs", "Mechanism supports Perfect Forward Security." }, { ((gss_OID_desc *)const_oids) + 36, "GSS_C_MA_COMPRESS", "compress", "Mechanism supports compression of data inputs to gss_wrap()." }, { ((gss_OID_desc *)const_oids) + 37, "GSS_C_MA_CTX_TRANS", "context-transfer", "Mechanism supports security context export/import." }, { ((gss_OID_desc *)const_oids) + 38, "GSS_C_MA_NEGOEX_AND_SPNEGO", "negoex-only", "NegoEx mechanism should also be negotiable through SPNEGO." }
};

c_fn OM_uint32 generic_gss_display_mech_attr(OM_uint32 * minor_status, gss_const_OID mech_attr, gss_buffer_t name, gss_buffer_t short_desc, gss_buffer_t long_desc) {
  size_t i;
  if (minor_status != ((void *)0))
    *minor_status = 0;
  if (name != ((gss_buffer_t)0)) {
    name->length = 0;
    name->value = ((void *)0);
  }
  if (short_desc != ((gss_buffer_t)0)) {
    short_desc->length = 0;
    short_desc->value = ((void *)0);
  }
  if (long_desc != ((gss_buffer_t)0)) {
    long_desc->length = 0;
    long_desc->value = ((void *)0);
  }
  if (minor_status == ((void *)0))
    return (((OM_uint32)2UL) << 24);
  for (i = 0; i < (sizeof((mech_attr_info))) / (sizeof((mech_attr_info[0]))); i++) {
    struct mech_attr_info_desc * mai = &mech_attr_info[i];
    if ((((mech_attr)->length == (mai->mech_attr)->length) && (memcmp((mech_attr)->elements, (mai->mech_attr)->elements, (mech_attr)->length) == 0))) {
      if (name != ((gss_buffer_t)0) && !gssint_g_make_string_buffer(mai->name, name)) {
        *minor_status = 12;
        return (((OM_uint32)13UL) << 16);
      }
      if (short_desc != ((gss_buffer_t)0) && !gssint_g_make_string_buffer(mai->short_desc, short_desc)) {
        *minor_status = 12;
        return (((OM_uint32)13UL) << 16);
      }
      if (long_desc != ((gss_buffer_t)0) && !gssint_g_make_string_buffer(mai->long_desc, long_desc)) {
        *minor_status = 12;
        return (((OM_uint32)13UL) << 16);
      }
      return 0;
    }
  }
  return (((OM_uint32)19UL) << 16);
}

c_global static gss_buffer_desc const_attrs[1] = { { (sizeof(("local-login-user"))) - 1, "local-login-user" } };

c_global gss_buffer_t GSS_C_ATTR_LOCAL_LOGIN_USER = &const_attrs[0];

c_tu_end sourceTU

end Krb5.LibGssapiGeneric.GssapiGeneric
