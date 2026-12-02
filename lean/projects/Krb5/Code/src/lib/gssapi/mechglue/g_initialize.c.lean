import C99.DSL

set_option maxRecDepth 2000000
set_option maxHeartbeats 0

namespace Krb5.LibGssapiMechglue.GInitialize

open C99

c_tu_begin sourceTU "src/lib/gssapi/mechglue/g_initialize.c"


c_typedef unsigned char __uint8_t;

c_typedef unsigned short __uint16_t;

c_typedef int __int32_t;

c_typedef unsigned int __uint32_t;

c_typedef unsigned long __uint64_t;

c_typedef unsigned long __dev_t;

c_typedef unsigned int __uid_t;

c_typedef unsigned int __gid_t;

c_typedef unsigned long __ino_t;

c_typedef unsigned int __mode_t;

c_typedef unsigned long __nlink_t;

c_typedef long __off_t;

c_typedef long __off64_t;

c_typedef long __time_t;

c_typedef long __blksize_t;

c_typedef long __blkcnt_t;

c_typedef long __ssize_t;

c_typedef long __syscall_slong_t;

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

c_struct timespec {
  __time_t tv_sec;
  __syscall_slong_t tv_nsec;
};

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

c_typedef int pthread_once_t;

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

c_proto OM_uint32 gss_init_sec_context(OM_uint32 * arg0, gss_cred_id_t arg1, gss_ctx_id_t * arg2, gss_name_t arg3, gss_OID arg4, OM_uint32 arg5, OM_uint32 arg6, gss_channel_bindings_t arg7, gss_buffer_t arg8, gss_OID * arg9, gss_buffer_t arg10, OM_uint32 * arg11, OM_uint32 * arg12);

c_proto OM_uint32 gss_accept_sec_context(OM_uint32 * arg0, gss_ctx_id_t * arg1, gss_cred_id_t arg2, gss_buffer_t arg3, gss_channel_bindings_t arg4, gss_name_t * arg5, gss_OID * arg6, gss_buffer_t arg7, OM_uint32 * arg8, OM_uint32 * arg9, gss_cred_id_t * arg10);

c_proto OM_uint32 gss_process_context_token(OM_uint32 * arg0, gss_ctx_id_t arg1, gss_buffer_t arg2);

c_proto OM_uint32 gss_delete_sec_context(OM_uint32 * arg0, gss_ctx_id_t * arg1, gss_buffer_t arg2);

c_proto OM_uint32 gss_context_time(OM_uint32 * arg0, gss_ctx_id_t arg1, OM_uint32 * arg2);

c_proto OM_uint32 gss_get_mic(OM_uint32 * arg0, gss_ctx_id_t arg1, gss_qop_t arg2, gss_buffer_t arg3, gss_buffer_t arg4);

c_proto OM_uint32 gss_verify_mic(OM_uint32 * arg0, gss_ctx_id_t arg1, gss_buffer_t arg2, gss_buffer_t arg3, gss_qop_t * arg4);

c_proto OM_uint32 gss_wrap(OM_uint32 * arg0, gss_ctx_id_t arg1, int arg2, gss_qop_t arg3, gss_buffer_t arg4, int * arg5, gss_buffer_t arg6);

c_proto OM_uint32 gss_unwrap(OM_uint32 * arg0, gss_ctx_id_t arg1, gss_buffer_t arg2, gss_buffer_t arg3, int * arg4, gss_qop_t * arg5);

c_proto OM_uint32 gss_display_status(OM_uint32 * arg0, OM_uint32 arg1, int arg2, gss_OID arg3, OM_uint32 * arg4, gss_buffer_t arg5);

c_proto OM_uint32 gss_indicate_mechs(OM_uint32 * arg0, gss_OID_set * arg1);

c_proto OM_uint32 gss_compare_name(OM_uint32 * arg0, gss_name_t arg1, gss_name_t arg2, int * arg3);

c_proto OM_uint32 gss_display_name(OM_uint32 * arg0, gss_name_t arg1, gss_buffer_t arg2, gss_OID * arg3);

c_proto OM_uint32 gss_import_name(OM_uint32 * arg0, gss_buffer_t arg1, gss_OID arg2, gss_name_t * arg3);

c_proto OM_uint32 gss_release_name(OM_uint32 * arg0, gss_name_t * arg1);

c_proto OM_uint32 gss_release_oid_set(OM_uint32 * arg0, gss_OID_set * arg1);

c_proto OM_uint32 gss_inquire_cred(OM_uint32 * arg0, gss_cred_id_t arg1, gss_name_t * arg2, OM_uint32 * arg3, gss_cred_usage_t * arg4, gss_OID_set * arg5);

c_proto OM_uint32 gss_inquire_context(OM_uint32 * arg0, gss_ctx_id_t arg1, gss_name_t * arg2, gss_name_t * arg3, OM_uint32 * arg4, gss_OID * arg5, OM_uint32 * arg6, int * arg7, int * arg8);

c_proto OM_uint32 gss_wrap_size_limit(OM_uint32 * arg0, gss_ctx_id_t arg1, int arg2, gss_qop_t arg3, OM_uint32 arg4, OM_uint32 * arg5);

c_proto OM_uint32 gss_add_cred(OM_uint32 * arg0, gss_cred_id_t arg1, gss_name_t arg2, gss_OID arg3, gss_cred_usage_t arg4, OM_uint32 arg5, OM_uint32 arg6, gss_cred_id_t * arg7, gss_OID_set * arg8, OM_uint32 * arg9, OM_uint32 * arg10);

c_proto OM_uint32 gss_inquire_cred_by_mech(OM_uint32 * arg0, gss_cred_id_t arg1, gss_OID arg2, gss_name_t * arg3, OM_uint32 * arg4, OM_uint32 * arg5, gss_cred_usage_t * arg6);

c_proto OM_uint32 gss_export_sec_context(OM_uint32 * arg0, gss_ctx_id_t * arg1, gss_buffer_t arg2);

c_proto OM_uint32 gss_import_sec_context(OM_uint32 * arg0, gss_buffer_t arg1, gss_ctx_id_t * arg2);

c_proto OM_uint32 gss_release_oid(OM_uint32 * arg0, gss_OID * arg1);

c_proto OM_uint32 gss_test_oid_set_member(OM_uint32 * arg0, gss_OID arg1, gss_OID_set arg2, int * arg3);

c_proto OM_uint32 gss_inquire_names_for_mech(OM_uint32 * arg0, gss_OID arg1, gss_OID_set * arg2);

c_proto OM_uint32 gss_export_name(OM_uint32 * arg0, const gss_name_t arg1, gss_buffer_t arg2);

c_proto OM_uint32 gss_duplicate_name(OM_uint32 * arg0, const gss_name_t arg1, gss_name_t * arg2);

c_proto OM_uint32 gss_pseudo_random(OM_uint32 * arg0, gss_ctx_id_t arg1, int arg2, const gss_buffer_t arg3, ssize_t arg4, gss_buffer_t arg5);

c_proto OM_uint32 gss_store_cred(OM_uint32 * arg0, const gss_cred_id_t arg1, gss_cred_usage_t arg2, const gss_OID arg3, OM_uint32 arg4, OM_uint32 arg5, gss_OID_set * arg6, gss_cred_usage_t * arg7);

c_proto OM_uint32 gss_set_neg_mechs(OM_uint32 * arg0, gss_cred_id_t arg1, const gss_OID_set arg2);

c_typedef const gss_buffer_desc * gss_const_buffer_t;

c_typedef const gss_OID_desc * gss_const_OID;

c_proto OM_uint32 gss_inquire_attrs_for_mech(OM_uint32 * arg0, gss_const_OID arg1, gss_OID_set * arg2, gss_OID_set * arg3);

c_global extern gss_const_OID GSS_C_MA_DEPRECATED;

c_proto OM_uint32 gss_inquire_saslname_for_mech(OM_uint32 * arg0, const gss_OID arg1, gss_buffer_t arg2, gss_buffer_t arg3, gss_buffer_t arg4);

c_proto OM_uint32 gss_inquire_mech_for_saslname(OM_uint32 * arg0, const gss_buffer_t arg1, gss_OID * arg2);

c_proto OM_uint32 gss_localname(OM_uint32 * minor, const gss_name_t name, gss_const_OID mech_type, gss_buffer_t localname);

c_struct gss_buffer_set_desc_struct {
  size_t count;
  gss_buffer_desc * elements;
};

c_typedef struct gss_buffer_set_desc_struct * gss_buffer_set_t;

c_proto OM_uint32 gss_inquire_sec_context_by_oid(OM_uint32 * arg0, const gss_ctx_id_t arg1, const gss_OID arg2, gss_buffer_set_t * arg3);

c_proto OM_uint32 gss_inquire_cred_by_oid(OM_uint32 * arg0, const gss_cred_id_t arg1, const gss_OID arg2, gss_buffer_set_t * arg3);

c_proto OM_uint32 gss_set_sec_context_option(OM_uint32 * arg0, gss_ctx_id_t * arg1, const gss_OID arg2, const gss_buffer_t arg3);

c_proto OM_uint32 gss_export_cred(OM_uint32 * arg0, gss_cred_id_t arg1, gss_buffer_t arg2);

c_proto OM_uint32 gss_import_cred(OM_uint32 * arg0, gss_buffer_t arg1, gss_cred_id_t * arg2);

c_proto OM_uint32 gssspi_mech_invoke(OM_uint32 * arg0, const gss_OID arg1, const gss_OID arg2, gss_buffer_t arg3);

c_proto OM_uint32 gss_wrap_aead(OM_uint32 * arg0, gss_ctx_id_t arg1, int arg2, gss_qop_t arg3, gss_buffer_t arg4, gss_buffer_t arg5, int * arg6, gss_buffer_t arg7);

c_proto OM_uint32 gss_unwrap_aead(OM_uint32 * arg0, gss_ctx_id_t arg1, gss_buffer_t arg2, gss_buffer_t arg3, gss_buffer_t arg4, int * arg5, gss_qop_t * arg6);

c_proto OM_uint32 gss_complete_auth_token(OM_uint32 * minor_status, const gss_ctx_id_t context_handle, gss_buffer_t input_message_buffer);

c_struct gss_iov_buffer_desc_struct {
  OM_uint32 type;
  gss_buffer_desc buffer;
};

c_typedef struct gss_iov_buffer_desc_struct gss_iov_buffer_desc;

c_proto OM_uint32 gss_wrap_iov(OM_uint32 * arg0, gss_ctx_id_t arg1, int arg2, gss_qop_t arg3, int * arg4, gss_iov_buffer_desc * arg5, int arg6);

c_proto OM_uint32 gss_unwrap_iov(OM_uint32 * arg0, gss_ctx_id_t arg1, int * arg2, gss_qop_t * arg3, gss_iov_buffer_desc * arg4, int arg5);

c_proto OM_uint32 gss_wrap_iov_length(OM_uint32 * arg0, gss_ctx_id_t arg1, int arg2, gss_qop_t arg3, int * arg4, gss_iov_buffer_desc * arg5, int arg6);

c_proto OM_uint32 gss_get_mic_iov(OM_uint32 * arg0, gss_ctx_id_t arg1, gss_qop_t arg2, gss_iov_buffer_desc * arg3, int arg4);

c_proto OM_uint32 gss_get_mic_iov_length(OM_uint32 * arg0, gss_ctx_id_t arg1, gss_qop_t arg2, gss_iov_buffer_desc * arg3, int arg4);

c_proto OM_uint32 gss_verify_mic_iov(OM_uint32 * arg0, gss_ctx_id_t arg1, gss_qop_t * arg2, gss_iov_buffer_desc * arg3, int arg4);

c_proto OM_uint32 gss_acquire_cred_impersonate_name(OM_uint32 * arg0, const gss_cred_id_t arg1, const gss_name_t arg2, OM_uint32 arg3, const gss_OID_set arg4, gss_cred_usage_t arg5, gss_cred_id_t * arg6, gss_OID_set * arg7, OM_uint32 * arg8);

c_proto OM_uint32 gss_add_cred_impersonate_name(OM_uint32 * arg0, gss_cred_id_t arg1, const gss_cred_id_t arg2, const gss_name_t arg3, const gss_OID arg4, gss_cred_usage_t arg5, OM_uint32 arg6, OM_uint32 arg7, gss_cred_id_t * arg8, gss_OID_set * arg9, OM_uint32 * arg10, OM_uint32 * arg11);

c_proto OM_uint32 gss_display_name_ext(OM_uint32 * arg0, gss_name_t arg1, gss_OID arg2, gss_buffer_t arg3);

c_proto OM_uint32 gss_inquire_name(OM_uint32 * arg0, gss_name_t arg1, int * arg2, gss_OID * arg3, gss_buffer_set_t * arg4);

c_proto OM_uint32 gss_get_name_attribute(OM_uint32 * arg0, gss_name_t arg1, gss_buffer_t arg2, int * arg3, int * arg4, gss_buffer_t arg5, gss_buffer_t arg6, int * arg7);

c_proto OM_uint32 gss_set_name_attribute(OM_uint32 * arg0, gss_name_t arg1, int arg2, gss_buffer_t arg3, gss_buffer_t arg4);

c_proto OM_uint32 gss_delete_name_attribute(OM_uint32 * arg0, gss_name_t arg1, gss_buffer_t arg2);

c_proto OM_uint32 gss_export_name_composite(OM_uint32 * arg0, gss_name_t arg1, gss_buffer_t arg2);

c_fwd struct gss_any;

c_typedef struct gss_any * gss_any_t;

c_proto OM_uint32 gss_map_name_to_any(OM_uint32 * arg0, gss_name_t arg1, int arg2, gss_buffer_t arg3, gss_any_t * arg4);

c_proto OM_uint32 gss_release_any_name_mapping(OM_uint32 * arg0, gss_name_t arg1, gss_buffer_t arg2, gss_any_t * arg3);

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

c_proto OM_uint32 gss_store_cred_into(OM_uint32 * arg0, gss_cred_id_t arg1, gss_cred_usage_t arg2, gss_OID arg3, OM_uint32 arg4, OM_uint32 arg5, gss_const_key_value_set_t arg6, gss_OID_set * arg7, gss_cred_usage_t * arg8);

c_proto OM_uint32 gssspi_query_meta_data(OM_uint32 * minor_status, gss_const_OID mech_oid, gss_cred_id_t cred_handle, gss_ctx_id_t * context_handle, const gss_name_t targ_name, OM_uint32 req_flags, gss_buffer_t meta_data);

c_proto OM_uint32 gssspi_exchange_meta_data(OM_uint32 * minor_status, gss_const_OID mech_oid, gss_cred_id_t cred_handle, gss_ctx_id_t * context_handle, const gss_name_t targ_name, OM_uint32 req_flags, gss_const_buffer_t meta_data);

c_proto OM_uint32 gssspi_query_mechanism_info(OM_uint32 * minor_status, gss_const_OID mech_oid, unsigned char * auth_scheme);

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

c_pp "extern int fclose(FILE *) __attribute__((nonnull(1)));"
c_proto extern int fclose(FILE * __stream);

c_pp "extern FILE * fopen(const char *restrict, const char *restrict) __attribute__((malloc));"
c_proto extern FILE * fopen(const char * __filename, const char * __modes);

c_pp "extern int fprintf(FILE *restrict, const char *restrict, ...) __attribute__((nonnull(1)));"
c_proto extern int fprintf(FILE * __stream, const char * __format, ...);

c_pp "extern int snprintf(char *restrict, size_t, const char *restrict, ...) __attribute__((nothrow));"
c_proto extern int snprintf(char * __s, size_t __maxlen, const char * __format, ...);

c_pp "extern char * fgets(char *restrict, int, FILE *restrict) __attribute__((nonnull(3)));"
c_proto extern char * fgets(char * __s, int __n, FILE * __stream);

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

c_pp "extern char * strdup(const char *) __attribute__((nothrow, malloc, nonnull(1)));"
c_proto extern char * strdup(const char * __s);

c_pp "extern unsigned long strlen(const char *) __attribute__((nothrow, pure, nonnull(1)));"
c_proto extern unsigned long strlen(const char * __s);

c_pp "extern char * strerror(int) __attribute__((nothrow));"
c_proto extern char * strerror(int __errnum);

c_pp "extern void explicit_bzero(void *, size_t) __attribute__((nothrow, nonnull(1)));"
c_proto extern void explicit_bzero(void * __s, size_t __n);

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

c_typedef unsigned char k5_os_nothread_once_t;

c_pp "extern time_t time(time_t *) __attribute__((nothrow));"
c_proto extern time_t time(time_t * __timer);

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

c_typedef struct {
  pthread_once_t o;
  k5_os_nothread_once_t n;
} k5_once_t;

c_proto int k5_once(k5_once_t * once, void (*fn)(void));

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

c_typedef long errcode_t;

c_struct error_table {
  const char *const * msgs;
  long base;
  unsigned int n_msgs;
};

c_proto extern errcode_t add_error_table(const struct error_table * arg0);

c_proto extern errcode_t remove_error_table(const struct error_table * arg0);

c_global extern const struct error_table et_ggss_error_table;

c_struct iovec {
  void * iov_base;
  size_t iov_len;
};

c_struct stat {
  __dev_t st_dev;
  __ino_t st_ino;
  __nlink_t st_nlink;
  __mode_t st_mode;
  __uid_t st_uid;
  __gid_t st_gid;
  int __pad0;
  __dev_t st_rdev;
  __off_t st_size;
  __blksize_t st_blksize;
  __blkcnt_t st_blocks;
  struct timespec st_atim;
  struct timespec st_mtim;
  struct timespec st_ctim;
  __syscall_slong_t __glibc_reserved[3];
};

c_typedef __socklen_t socklen_t;

c_typedef struct {
  k5_once_t once;
  int error;
  int did_run;
  void (*fn)(void);
} k5_init_t;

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

c_proto OM_uint32 generic_gss_release_oid(OM_uint32 * arg0, gss_OID * arg1);

c_proto OM_uint32 generic_gss_create_empty_oid_set(OM_uint32 * arg0, gss_OID_set * arg1);

c_proto OM_uint32 generic_gss_add_oid_set_member(OM_uint32 * arg0, const gss_OID_desc *const arg1, gss_OID_set * arg2);

c_proto OM_uint32 generic_gss_str_to_oid(OM_uint32 * arg0, gss_buffer_t arg1, gss_OID * arg2);

c_proto int gssint_mecherrmap_init(void);

c_proto void gssint_mecherrmap_destroy(void);

c_proto OM_uint32 gssint_mecherrmap_map(OM_uint32 minor, const gss_OID_desc * oid);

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

c_struct gss_cred_id_struct {
  struct gss_cred_id_struct * loopback;
  int count;
  gss_OID mechs_array;
  gss_cred_id_t * cred_array;
};

c_proto int gssint_mechglue_initialize_library(void);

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

c_struct gss_mech_config {
  char * kmodName;
  char * uLibName;
  char * mechNameStr;
  char * optionStr;
  void * dl_handle;
  gss_OID mech_type;
  gss_mechanism mech;
  int priority;
  int freeMech;
  int is_interposer;
  gss_OID int_mech_type;
  gss_mechanism int_mech;
  struct gss_mech_config * next;
};

c_typedef struct gss_mech_config * gss_mech_info;

c_proto OM_uint32 gssint_select_mech_type(OM_uint32 * minor, gss_const_OID in_oid, gss_OID * selected_oid);

c_proto gss_OID gssint_get_public_oid(gss_const_OID internal_oid);

c_proto OM_uint32 gssint_make_public_oid_set(OM_uint32 * minor_status, gss_OID oids, int count, gss_OID_set * public_set);

c_proto gss_mechanism gssint_get_mechanism(gss_const_OID arg0);

c_proto char * gssint_get_modOptions(const gss_OID arg0);

c_proto int gssint_register_mechinfo(gss_mech_info template);

c_pp "extern int stat(const char *restrict, struct stat *restrict) __attribute__((nothrow, nonnull(1, 2)));"
c_proto extern int stat(const char * __file, struct stat * __buf);

c_pp "extern int lstat(const char *restrict, struct stat *restrict) __attribute__((nothrow, nonnull(1, 2)));"
c_proto extern int lstat(const char * __file, struct stat * __buf);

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

c_typedef unsigned long __size_t;

c_typedef struct {
  __size_t gl_pathc;
  char * * gl_pathv;
  __size_t gl_offs;
  int gl_flags;
  void (*gl_closedir)(void *);
  struct dirent * (*gl_readdir)(void *);
  void * (*gl_opendir)(const char *);
  int (*gl_lstat)(const char *, struct stat *);
  int (*gl_stat)(const char *, struct stat *);
} glob_t;

c_pp "extern int glob(const char *restrict, int, int (*)(const char *, int), glob_t *restrict) __attribute__((nothrow));"
c_proto extern int glob(const char * __pattern, int __flags, int (*__errfunc)(const char *, int), glob_t * __pglob);

c_pp "extern void globfree(glob_t *) __attribute__((nothrow));"
c_proto extern void globfree(glob_t * __pglob);

c_struct errinfo {
  long code;
  char * msg;
};

c_proto void k5_clear_error(struct errinfo * ep);

c_fwd struct plugin_file_handle;

c_proto long krb5int_open_plugin(const char * arg0, struct plugin_file_handle * * arg1, struct errinfo * arg2);

c_proto void krb5int_close_plugin(struct plugin_file_handle * arg0);

c_typedef void (*c2lean_fp_1)(void);

c_proto long krb5int_get_plugin_func(struct plugin_file_handle * arg0, const char * arg1, c2lean_fp_1 *arg2, struct errinfo * arg3);

c_typedef uint8_t krb5_octet;

c_typedef int32_t krb5_int32;

c_typedef unsigned int krb5_boolean;

c_typedef krb5_int32 krb5_authdatatype;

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

c_struct _krb5_authdata {
  krb5_magic magic;
  krb5_authdatatype ad_type;
  unsigned int length;
  krb5_octet * contents;
};

c_typedef struct _krb5_authdata krb5_authdata;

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

c_proto int gss_krb5int_lib_init(void);

c_proto void gss_krb5int_lib_fini(void);

c_fn static inline krb5_error_code data_to_gss(krb5_data * input_k5data, gss_buffer_t output_buffer) {
  krb5_error_code code = 0;
  output_buffer->length = input_k5data->length;
  output_buffer->value = input_k5data->data;
  *input_k5data = empty_data();
  return code;
}

c_proto int gss_spnegoint_lib_init(void);

c_proto void gss_spnegoint_lib_fini(void);

c_proto static void addConfigEntry(const char * oidStr, const char * oid, const char * sharedLib, const char * kernMod, const char * modOptions, const char * modType);

c_proto static gss_mech_info searchMechList(gss_const_OID arg0);

c_proto static void loadConfigFile(const char * arg0);

c_proto static void updateMechList(void);

c_proto static void initMechList(void);

c_proto static void loadInterMech(gss_mech_info aMech);

c_proto static void freeMechList(void);

c_proto static OM_uint32 build_mechSet(void);

c_proto static void free_mechSet(void);

c_global static gss_mech_info g_mechList = ((void *)0);

c_global static gss_mech_info g_mechListTail = ((void *)0);

c_global static k5_mutex_t g_mechListLock = { .__data = { 0, 0, 0, 0, PTHREAD_MUTEX_TIMED_NP, 0, 0, { ((void *)0), ((void *)0) } } };

c_global static time_t g_confFileModTime = (time_t)-1;

c_global static time_t g_confLastCall = (time_t)0;

c_global static gss_OID_set_desc g_mechSet = { 0, ((void *)0) };

c_global static k5_mutex_t g_mechSetLock = { .__data = { 0, 0, 0, 0, PTHREAD_MUTEX_TIMED_NP, 0, 0, { ((void *)0), ((void *)0) } } };

c_proto static int gssint_mechglue_init(void);

c_proto static void gssint_mechglue_init__aux(void);

c_global static k5_init_t gssint_mechglue_init__once = { { 0, 2 }, 0, 0, gssint_mechglue_init__aux };

c_fn static void gssint_mechglue_init__aux(void) {
  gssint_mechglue_init__once.did_run = 1;
  gssint_mechglue_init__once.error = gssint_mechglue_init();
}

c_proto static void gssint_mechglue_fini(void);

c_fn static int gssint_mechglue_init(void) {
  int err;
  add_error_table(&et_ggss_error_table);
  err = k5_mutex_finish_init(&g_mechSetLock);
  if (err)
    return err;
  err = k5_mutex_finish_init(&g_mechListLock);
  if (err)
    return err;
  err = gss_krb5int_lib_init();
  if (err)
    return err;
  err = gss_spnegoint_lib_init();
  if (err)
    return err;
  err = gssint_mecherrmap_init();
  return err;
}

c_pp "__attribute__((unused))"
c_fn static void gssint_mechglue_fini(void) {
  if (!(gssint_mechglue_init__once.did_run && gssint_mechglue_init__once.error == 0) || (0)) {
    return;
  }
  gss_spnegoint_lib_fini();
  gss_krb5int_lib_fini();
  (k5_os_mutex_destroy(&g_mechSetLock));
  (k5_os_mutex_destroy(&g_mechListLock));
  free_mechSet();
  freeMechList();
  remove_error_table(&et_ggss_error_table);
  gssint_mecherrmap_destroy();
}

c_fn int gssint_mechglue_initialize_library(void) {
  return (__c_stmt_expr({ k5_init_t * k5int_i = (&gssint_mechglue_init__once); int k5int_err = k5_once(&k5int_i->once, k5int_i->fn); (k5int_err ? k5int_err : (((void)(sizeof((__assert_single_arg(k5int_i->did_run != 0)))), __c_stmt_expr({ if (k5int_i->did_run != 0) { } else __assert_fail("k5int_i->did_run != 0", "g_initialize.c", 164, __PRETTY_FUNCTION__); })), k5int_i->error)); }));
}

c_fn OM_uint32 gss_release_oid(OM_uint32 * minor_status, gss_OID * oid) {
  OM_uint32 major;
  gss_mech_info aMech;
  if (minor_status != ((void *)0))
    *minor_status = 0;
  if (minor_status == ((void *)0) || oid == ((void *)0))
    return ((((OM_uint32)2UL) << 24));
  *minor_status = gssint_mechglue_initialize_library();
  if (*minor_status != 0)
    return ((((OM_uint32)13UL) << 16));
  k5_mutex_lock(&g_mechListLock);
  aMech = g_mechList;
  while (aMech != ((void *)0)) {
    if (aMech->mech && aMech->mech->gss_internal_release_oid) {
      major = aMech->mech->gss_internal_release_oid(minor_status, oid);
      if (major == 0) {
        k5_mutex_unlock(&g_mechListLock);
        return (0);
      }
      (*(minor_status) = gssint_mecherrmap_map(*(minor_status), &(aMech->mech)->mech_type));
    }
    aMech = aMech->next;
  }
  k5_mutex_unlock(&g_mechListLock);
  return (generic_gss_release_oid(minor_status, oid));
}

c_fn static int is_deprecated(gss_OID element) {
  OM_uint32 major;
  OM_uint32 minor;
  gss_OID_set mech_attrs = ((gss_OID_set)0);
  int deprecated = 0;
  major = gss_inquire_attrs_for_mech(&minor, element, &mech_attrs, ((void *)0));
  if (major == 0) {
    gss_test_oid_set_member(&minor, (gss_OID)GSS_C_MA_DEPRECATED, mech_attrs, &deprecated);
  }
  if (mech_attrs != ((gss_OID_set)0))
    gss_release_oid_set(&minor, &mech_attrs);
  return deprecated;
}

c_fn static void prune_deprecated(gss_OID_set mech_set) {
  OM_uint32 i;
  OM_uint32 j;
  j = 0;
  for (i = 0; i < mech_set->count; i++) {
    if (!is_deprecated(&mech_set->elements[i]))
      mech_set->elements[j++] = mech_set->elements[i];
    else
      gssalloc_free(mech_set->elements[i].elements);
  }
  mech_set->count = j;
}

c_fn OM_uint32 gss_indicate_mechs(OM_uint32 * minorStatus, gss_OID_set * mechSet_out) {
  OM_uint32 status;
  if (minorStatus != ((void *)0))
    *minorStatus = 0;
  if (mechSet_out != ((void *)0))
    *mechSet_out = ((gss_OID_set)0);
  if (minorStatus == ((void *)0) || mechSet_out == ((void *)0))
    return ((((OM_uint32)2UL) << 24));
  *minorStatus = gssint_mechglue_initialize_library();
  if (*minorStatus != 0)
    return ((((OM_uint32)13UL) << 16));
  if (build_mechSet())
    return (((OM_uint32)13UL) << 16);
  k5_mutex_lock(&g_mechSetLock);
  status = generic_gss_copy_oid_set(minorStatus, &g_mechSet, mechSet_out);
  k5_mutex_unlock(&g_mechSetLock);
  if (*mechSet_out != ((gss_OID_set)0))
    prune_deprecated(*mechSet_out);
  return (status);
}

c_fn static void free_mechSet(void) {
  unsigned int i;
  if (g_mechSet.count != 0) {
    for (i = 0; i < g_mechSet.count; i++)
      free(g_mechSet.elements[i].elements);
    free(g_mechSet.elements);
    g_mechSet.elements = ((void *)0);
    g_mechSet.count = 0;
  }
}

c_fn static OM_uint32 build_mechSet(void) {
  gss_mech_info mList;
  size_t i;
  size_t count;
  gss_OID curItem;
  k5_mutex_lock(&g_mechListLock);
  updateMechList();
  k5_mutex_lock(&g_mechSetLock);
  free_mechSet();
  mList = g_mechList;
  count = 0;
  while (mList != ((void *)0)) {
    count++;
    mList = mList->next;
  }
  if (count > 0) {
    g_mechSet.elements = (gss_OID)calloc(count, (sizeof(gss_OID_desc)));
    if (g_mechSet.elements == ((void *)0)) {
      k5_mutex_unlock(&g_mechSetLock);
      k5_mutex_unlock(&g_mechListLock);
      return ((((OM_uint32)13UL) << 16));
    }
    (void)memset(g_mechSet.elements, 0, count * (sizeof(gss_OID_desc)));
    count = 0;
    for (mList = g_mechList; mList != ((void *)0); mList = mList->next) {
      if (mList->is_interposer)
        continue;
      curItem = &(g_mechSet.elements[count]);
      curItem->elements = (void *)malloc(mList->mech_type->length);
      if (curItem->elements == ((void *)0)) {
        for (i = 0; i < count; i++) {
          free(g_mechSet.elements[i].elements);
        }
        free(g_mechSet.elements);
        g_mechSet.count = 0;
        g_mechSet.elements = ((void *)0);
        k5_mutex_unlock(&g_mechSetLock);
        k5_mutex_unlock(&g_mechListLock);
        return ((((OM_uint32)13UL) << 16));
      }
      do {
        memcpy((curItem)->elements, (mList->mech_type)->elements, (mList->mech_type)->length);
        (curItem)->length = (mList->mech_type)->length;
      } while (0);
      count++;
    }
    g_mechSet.count = count;
  }
  k5_mutex_unlock(&g_mechSetLock);
  k5_mutex_unlock(&g_mechListLock);
  return 0;
}

c_fn char * gssint_get_modOptions(const gss_OID oid) {
  gss_mech_info aMech;
  char * modOptions = ((void *)0);
  if (gssint_mechglue_initialize_library() != 0)
    return (((void *)0));
  k5_mutex_lock(&g_mechListLock);
  updateMechList();
  if ((aMech = searchMechList(oid)) == ((void *)0) || aMech->optionStr == ((void *)0)) {
    k5_mutex_unlock(&g_mechListLock);
    return (((void *)0));
  }
  if (aMech->optionStr)
    modOptions = strdup(aMech->optionStr);
  k5_mutex_unlock(&g_mechListLock);
  return (modOptions);
}

c_fn static time_t check_link_mtime(const char * filename, time_t * mtime_out) {
  struct stat st1;
  struct stat st2;
  if (lstat(filename, &st1) != 0)
    return (time_t)-1;
  if (!((((st1.st_mode)) & 61440) == (40960)))
    return st1.st_mtim.tv_sec;
  if (stat(filename, &st2) != 0)
    return (time_t)-1;
  return (st1.st_mtim.tv_sec > st2.st_mtim.tv_sec) ? st1.st_mtim.tv_sec : st2.st_mtim.tv_sec;
}

c_fn static void load_if_changed(const char * pathname, time_t last, time_t * highest) {
  time_t mtime;
  mtime = check_link_mtime(pathname, &mtime);
  if (mtime == (time_t)-1)
    return;
  if (mtime > *highest || *highest == (time_t)-1)
    *highest = mtime;
  if (mtime > last || last == (time_t)-1)
    loadConfigFile(pathname);
}

c_fn static void loadConfigFiles(void) {
  glob_t globbuf;
  time_t highest = (time_t)-1;
  time_t now;
  char * * path;
  const char * val;
  if (time(&now) == (time_t)-1 || now == g_confLastCall)
    return;
  g_confLastCall = now;
  val = secure_getenv("GSS_MECH_CONFIG");
  if (val != ((void *)0)) {
    load_if_changed(val, g_confFileModTime, &g_confFileModTime);
    return;
  }
  load_if_changed("/usr/local/etc/gss/mech", g_confFileModTime, &highest);
  memset(&globbuf, 0, (sizeof((globbuf))));
  if (glob("/usr/local/etc/gss/mech.d/*.conf", 0, ((void *)0), &globbuf) == 0) {
    for (path = globbuf.gl_pathv; *path != ((void *)0); path++)
      load_if_changed(*path, g_confFileModTime, &highest);
  }
  globfree(&globbuf);
  g_confFileModTime = highest;
}

c_fn static void updateMechList(void) {
  gss_mech_info minfo;
  loadConfigFiles();
  for (minfo = g_mechList; minfo != ((void *)0); minfo = minfo->next) {
    if (minfo->is_interposer && minfo->mech == ((void *)0))
      loadInterMech(minfo);
  }
}

c_fn static void initMechList(void) {
  static int lazy_init = 0;
  if (lazy_init == 0) {
    updateMechList();
    lazy_init = 1;
  }
}

c_fn static void releaseMechInfo(gss_mech_info * pCf) {
  gss_mech_info cf;
  OM_uint32 minor_status;
  if (*pCf == ((void *)0)) {
    return;
  }
  cf = *pCf;
  if (cf->kmodName != ((void *)0))
    free(cf->kmodName);
  if (cf->uLibName != ((void *)0))
    free(cf->uLibName);
  if (cf->mechNameStr != ((void *)0))
    free(cf->mechNameStr);
  if (cf->optionStr != ((void *)0))
    free(cf->optionStr);
  if (cf->mech_type != ((gss_OID)0) && cf->mech_type != &cf->mech->mech_type)
    generic_gss_release_oid(&minor_status, &cf->mech_type);
  if (cf->freeMech)
    zapfree(cf->mech, (sizeof((*cf->mech))));
  if (cf->dl_handle != ((void *)0))
    krb5int_close_plugin(cf->dl_handle);
  if (cf->int_mech_type != ((gss_OID)0))
    generic_gss_release_oid(&minor_status, &cf->int_mech_type);
  memset(cf, 0, (sizeof((*cf))));
  free(cf);
  *pCf = ((void *)0);
}

c_fn int gssint_register_mechinfo(gss_mech_info template) {
  gss_mech_info cf;
  gss_mech_info new_cf;
  new_cf = calloc(1, (sizeof((*new_cf))));
  if (new_cf == ((void *)0)) {
    return 12;
  }
  new_cf->dl_handle = template->dl_handle;
  new_cf->mech = (gss_mechanism)calloc(1, (sizeof(struct gss_config)));
  if (new_cf->mech == ((void *)0)) {
    releaseMechInfo(&new_cf);
    return 12;
  }
  *new_cf->mech = *template->mech;
  if (template->mech_type != ((void *)0))
    new_cf->mech->mech_type = *(template->mech_type);
  new_cf->mech_type = &new_cf->mech->mech_type;
  new_cf->priority = template->priority;
  new_cf->freeMech = 1;
  new_cf->next = ((void *)0);
  if (template->kmodName != ((void *)0)) {
    new_cf->kmodName = strdup(template->kmodName);
    if (new_cf->kmodName == ((void *)0)) {
      releaseMechInfo(&new_cf);
      return 12;
    }
  }
  if (template->uLibName != ((void *)0)) {
    new_cf->uLibName = strdup(template->uLibName);
    if (new_cf->uLibName == ((void *)0)) {
      releaseMechInfo(&new_cf);
      return 12;
    }
  }
  if (template->mechNameStr != ((void *)0)) {
    new_cf->mechNameStr = strdup(template->mechNameStr);
    if (new_cf->mechNameStr == ((void *)0)) {
      releaseMechInfo(&new_cf);
      return 12;
    }
  }
  if (template->optionStr != ((void *)0)) {
    new_cf->optionStr = strdup(template->optionStr);
    if (new_cf->optionStr == ((void *)0)) {
      releaseMechInfo(&new_cf);
      return 12;
    }
  }
  if (g_mechList == ((void *)0)) {
    g_mechList = new_cf;
    g_mechListTail = new_cf;
    return 0;
  } else
    if (new_cf->priority < g_mechList->priority) {
      new_cf->next = g_mechList;
      g_mechList = new_cf;
      return 0;
    }
  for (cf = g_mechList; cf != ((void *)0); cf = cf->next) {
    if (cf->next == ((void *)0) || new_cf->priority < cf->next->priority) {
      new_cf->next = cf->next;
      cf->next = new_cf;
      if (g_mechListTail == cf) {
        g_mechListTail = new_cf;
      }
      break;
    }
  }
  return 0;
}

c_fn static gss_mechanism build_dynamicMech(void * dl, const gss_OID mech_type) {
  gss_mechanism mech;
  mech = (gss_mechanism)calloc(1, (sizeof((*mech))));
  if (mech == ((void *)0)) {
    return ((void *)0);
  }
  do {
    do {
      struct errinfo errinfo;
      memset(&errinfo, 0, (sizeof((errinfo))));
      if (krb5int_get_plugin_func(dl, "gss_acquire_cred", (c2lean_fp_1 *)&(mech)->gss_acquire_cred, &errinfo) || errinfo.code) {
        (mech)->gss_acquire_cred = ((void *)0);
        k5_clear_error(&errinfo);
      }
    } while (0);
    if ((mech)->gss_acquire_cred == gss_acquire_cred)
      (mech)->gss_acquire_cred = ((void *)0);
  } while (0);
  do {
    do {
      struct errinfo errinfo;
      memset(&errinfo, 0, (sizeof((errinfo))));
      if (krb5int_get_plugin_func(dl, "gss_release_cred", (c2lean_fp_1 *)&(mech)->gss_release_cred, &errinfo) || errinfo.code) {
        (mech)->gss_release_cred = ((void *)0);
        k5_clear_error(&errinfo);
      }
    } while (0);
    if ((mech)->gss_release_cred == gss_release_cred)
      (mech)->gss_release_cred = ((void *)0);
  } while (0);
  do {
    do {
      struct errinfo errinfo;
      memset(&errinfo, 0, (sizeof((errinfo))));
      if (krb5int_get_plugin_func(dl, "gss_init_sec_context", (c2lean_fp_1 *)&(mech)->gss_init_sec_context, &errinfo) || errinfo.code) {
        (mech)->gss_init_sec_context = ((void *)0);
        k5_clear_error(&errinfo);
      }
    } while (0);
    if ((mech)->gss_init_sec_context == gss_init_sec_context)
      (mech)->gss_init_sec_context = ((void *)0);
  } while (0);
  do {
    do {
      struct errinfo errinfo;
      memset(&errinfo, 0, (sizeof((errinfo))));
      if (krb5int_get_plugin_func(dl, "gss_accept_sec_context", (c2lean_fp_1 *)&(mech)->gss_accept_sec_context, &errinfo) || errinfo.code) {
        (mech)->gss_accept_sec_context = ((void *)0);
        k5_clear_error(&errinfo);
      }
    } while (0);
    if ((mech)->gss_accept_sec_context == gss_accept_sec_context)
      (mech)->gss_accept_sec_context = ((void *)0);
  } while (0);
  do {
    do {
      struct errinfo errinfo;
      memset(&errinfo, 0, (sizeof((errinfo))));
      if (krb5int_get_plugin_func(dl, "gss_process_context_token", (c2lean_fp_1 *)&(mech)->gss_process_context_token, &errinfo) || errinfo.code) {
        (mech)->gss_process_context_token = ((void *)0);
        k5_clear_error(&errinfo);
      }
    } while (0);
    if ((mech)->gss_process_context_token == gss_process_context_token)
      (mech)->gss_process_context_token = ((void *)0);
  } while (0);
  do {
    do {
      struct errinfo errinfo;
      memset(&errinfo, 0, (sizeof((errinfo))));
      if (krb5int_get_plugin_func(dl, "gss_delete_sec_context", (c2lean_fp_1 *)&(mech)->gss_delete_sec_context, &errinfo) || errinfo.code) {
        (mech)->gss_delete_sec_context = ((void *)0);
        k5_clear_error(&errinfo);
      }
    } while (0);
    if ((mech)->gss_delete_sec_context == gss_delete_sec_context)
      (mech)->gss_delete_sec_context = ((void *)0);
  } while (0);
  do {
    do {
      struct errinfo errinfo;
      memset(&errinfo, 0, (sizeof((errinfo))));
      if (krb5int_get_plugin_func(dl, "gss_context_time", (c2lean_fp_1 *)&(mech)->gss_context_time, &errinfo) || errinfo.code) {
        (mech)->gss_context_time = ((void *)0);
        k5_clear_error(&errinfo);
      }
    } while (0);
    if ((mech)->gss_context_time == gss_context_time)
      (mech)->gss_context_time = ((void *)0);
  } while (0);
  do {
    do {
      struct errinfo errinfo;
      memset(&errinfo, 0, (sizeof((errinfo))));
      if (krb5int_get_plugin_func(dl, "gss_get_mic", (c2lean_fp_1 *)&(mech)->gss_get_mic, &errinfo) || errinfo.code) {
        (mech)->gss_get_mic = ((void *)0);
        k5_clear_error(&errinfo);
      }
    } while (0);
    if ((mech)->gss_get_mic == gss_get_mic)
      (mech)->gss_get_mic = ((void *)0);
  } while (0);
  do {
    do {
      struct errinfo errinfo;
      memset(&errinfo, 0, (sizeof((errinfo))));
      if (krb5int_get_plugin_func(dl, "gss_verify_mic", (c2lean_fp_1 *)&(mech)->gss_verify_mic, &errinfo) || errinfo.code) {
        (mech)->gss_verify_mic = ((void *)0);
        k5_clear_error(&errinfo);
      }
    } while (0);
    if ((mech)->gss_verify_mic == gss_verify_mic)
      (mech)->gss_verify_mic = ((void *)0);
  } while (0);
  do {
    do {
      struct errinfo errinfo;
      memset(&errinfo, 0, (sizeof((errinfo))));
      if (krb5int_get_plugin_func(dl, "gss_wrap", (c2lean_fp_1 *)&(mech)->gss_wrap, &errinfo) || errinfo.code) {
        (mech)->gss_wrap = ((void *)0);
        k5_clear_error(&errinfo);
      }
    } while (0);
    if ((mech)->gss_wrap == gss_wrap)
      (mech)->gss_wrap = ((void *)0);
  } while (0);
  do {
    do {
      struct errinfo errinfo;
      memset(&errinfo, 0, (sizeof((errinfo))));
      if (krb5int_get_plugin_func(dl, "gss_unwrap", (c2lean_fp_1 *)&(mech)->gss_unwrap, &errinfo) || errinfo.code) {
        (mech)->gss_unwrap = ((void *)0);
        k5_clear_error(&errinfo);
      }
    } while (0);
    if ((mech)->gss_unwrap == gss_unwrap)
      (mech)->gss_unwrap = ((void *)0);
  } while (0);
  do {
    do {
      struct errinfo errinfo;
      memset(&errinfo, 0, (sizeof((errinfo))));
      if (krb5int_get_plugin_func(dl, "gss_display_status", (c2lean_fp_1 *)&(mech)->gss_display_status, &errinfo) || errinfo.code) {
        (mech)->gss_display_status = ((void *)0);
        k5_clear_error(&errinfo);
      }
    } while (0);
    if ((mech)->gss_display_status == gss_display_status)
      (mech)->gss_display_status = ((void *)0);
  } while (0);
  do {
    do {
      struct errinfo errinfo;
      memset(&errinfo, 0, (sizeof((errinfo))));
      if (krb5int_get_plugin_func(dl, "gss_indicate_mechs", (c2lean_fp_1 *)&(mech)->gss_indicate_mechs, &errinfo) || errinfo.code) {
        (mech)->gss_indicate_mechs = ((void *)0);
        k5_clear_error(&errinfo);
      }
    } while (0);
    if ((mech)->gss_indicate_mechs == gss_indicate_mechs)
      (mech)->gss_indicate_mechs = ((void *)0);
  } while (0);
  do {
    do {
      struct errinfo errinfo;
      memset(&errinfo, 0, (sizeof((errinfo))));
      if (krb5int_get_plugin_func(dl, "gss_compare_name", (c2lean_fp_1 *)&(mech)->gss_compare_name, &errinfo) || errinfo.code) {
        (mech)->gss_compare_name = ((void *)0);
        k5_clear_error(&errinfo);
      }
    } while (0);
    if ((mech)->gss_compare_name == gss_compare_name)
      (mech)->gss_compare_name = ((void *)0);
  } while (0);
  do {
    do {
      struct errinfo errinfo;
      memset(&errinfo, 0, (sizeof((errinfo))));
      if (krb5int_get_plugin_func(dl, "gss_display_name", (c2lean_fp_1 *)&(mech)->gss_display_name, &errinfo) || errinfo.code) {
        (mech)->gss_display_name = ((void *)0);
        k5_clear_error(&errinfo);
      }
    } while (0);
    if ((mech)->gss_display_name == gss_display_name)
      (mech)->gss_display_name = ((void *)0);
  } while (0);
  do {
    do {
      struct errinfo errinfo;
      memset(&errinfo, 0, (sizeof((errinfo))));
      if (krb5int_get_plugin_func(dl, "gss_import_name", (c2lean_fp_1 *)&(mech)->gss_import_name, &errinfo) || errinfo.code) {
        (mech)->gss_import_name = ((void *)0);
        k5_clear_error(&errinfo);
      }
    } while (0);
    if ((mech)->gss_import_name == gss_import_name)
      (mech)->gss_import_name = ((void *)0);
  } while (0);
  do {
    do {
      struct errinfo errinfo;
      memset(&errinfo, 0, (sizeof((errinfo))));
      if (krb5int_get_plugin_func(dl, "gss_release_name", (c2lean_fp_1 *)&(mech)->gss_release_name, &errinfo) || errinfo.code) {
        (mech)->gss_release_name = ((void *)0);
        k5_clear_error(&errinfo);
      }
    } while (0);
    if ((mech)->gss_release_name == gss_release_name)
      (mech)->gss_release_name = ((void *)0);
  } while (0);
  do {
    do {
      struct errinfo errinfo;
      memset(&errinfo, 0, (sizeof((errinfo))));
      if (krb5int_get_plugin_func(dl, "gss_inquire_cred", (c2lean_fp_1 *)&(mech)->gss_inquire_cred, &errinfo) || errinfo.code) {
        (mech)->gss_inquire_cred = ((void *)0);
        k5_clear_error(&errinfo);
      }
    } while (0);
    if ((mech)->gss_inquire_cred == gss_inquire_cred)
      (mech)->gss_inquire_cred = ((void *)0);
  } while (0);
  do {
    do {
      struct errinfo errinfo;
      memset(&errinfo, 0, (sizeof((errinfo))));
      if (krb5int_get_plugin_func(dl, "gss_add_cred", (c2lean_fp_1 *)&(mech)->gss_add_cred, &errinfo) || errinfo.code) {
        (mech)->gss_add_cred = ((void *)0);
        k5_clear_error(&errinfo);
      }
    } while (0);
    if ((mech)->gss_add_cred == gss_add_cred)
      (mech)->gss_add_cred = ((void *)0);
  } while (0);
  do {
    do {
      struct errinfo errinfo;
      memset(&errinfo, 0, (sizeof((errinfo))));
      if (krb5int_get_plugin_func(dl, "gss_export_sec_context", (c2lean_fp_1 *)&(mech)->gss_export_sec_context, &errinfo) || errinfo.code) {
        (mech)->gss_export_sec_context = ((void *)0);
        k5_clear_error(&errinfo);
      }
    } while (0);
    if ((mech)->gss_export_sec_context == gss_export_sec_context)
      (mech)->gss_export_sec_context = ((void *)0);
  } while (0);
  do {
    do {
      struct errinfo errinfo;
      memset(&errinfo, 0, (sizeof((errinfo))));
      if (krb5int_get_plugin_func(dl, "gss_import_sec_context", (c2lean_fp_1 *)&(mech)->gss_import_sec_context, &errinfo) || errinfo.code) {
        (mech)->gss_import_sec_context = ((void *)0);
        k5_clear_error(&errinfo);
      }
    } while (0);
    if ((mech)->gss_import_sec_context == gss_import_sec_context)
      (mech)->gss_import_sec_context = ((void *)0);
  } while (0);
  do {
    do {
      struct errinfo errinfo;
      memset(&errinfo, 0, (sizeof((errinfo))));
      if (krb5int_get_plugin_func(dl, "gss_inquire_cred_by_mech", (c2lean_fp_1 *)&(mech)->gss_inquire_cred_by_mech, &errinfo) || errinfo.code) {
        (mech)->gss_inquire_cred_by_mech = ((void *)0);
        k5_clear_error(&errinfo);
      }
    } while (0);
    if ((mech)->gss_inquire_cred_by_mech == gss_inquire_cred_by_mech)
      (mech)->gss_inquire_cred_by_mech = ((void *)0);
  } while (0);
  do {
    do {
      struct errinfo errinfo;
      memset(&errinfo, 0, (sizeof((errinfo))));
      if (krb5int_get_plugin_func(dl, "gss_inquire_names_for_mech", (c2lean_fp_1 *)&(mech)->gss_inquire_names_for_mech, &errinfo) || errinfo.code) {
        (mech)->gss_inquire_names_for_mech = ((void *)0);
        k5_clear_error(&errinfo);
      }
    } while (0);
    if ((mech)->gss_inquire_names_for_mech == gss_inquire_names_for_mech)
      (mech)->gss_inquire_names_for_mech = ((void *)0);
  } while (0);
  do {
    do {
      struct errinfo errinfo;
      memset(&errinfo, 0, (sizeof((errinfo))));
      if (krb5int_get_plugin_func(dl, "gss_inquire_context", (c2lean_fp_1 *)&(mech)->gss_inquire_context, &errinfo) || errinfo.code) {
        (mech)->gss_inquire_context = ((void *)0);
        k5_clear_error(&errinfo);
      }
    } while (0);
    if ((mech)->gss_inquire_context == gss_inquire_context)
      (mech)->gss_inquire_context = ((void *)0);
  } while (0);
  do {
    struct errinfo errinfo;
    memset(&errinfo, 0, (sizeof((errinfo))));
    if (krb5int_get_plugin_func(dl, "gss_internal_release_oid", (c2lean_fp_1 *)&(mech)->gss_internal_release_oid, &errinfo) || errinfo.code) {
      (mech)->gss_internal_release_oid = ((void *)0);
      k5_clear_error(&errinfo);
    }
  } while (0);
  do {
    do {
      struct errinfo errinfo;
      memset(&errinfo, 0, (sizeof((errinfo))));
      if (krb5int_get_plugin_func(dl, "gss_wrap_size_limit", (c2lean_fp_1 *)&(mech)->gss_wrap_size_limit, &errinfo) || errinfo.code) {
        (mech)->gss_wrap_size_limit = ((void *)0);
        k5_clear_error(&errinfo);
      }
    } while (0);
    if ((mech)->gss_wrap_size_limit == gss_wrap_size_limit)
      (mech)->gss_wrap_size_limit = ((void *)0);
  } while (0);
  do {
    do {
      struct errinfo errinfo;
      memset(&errinfo, 0, (sizeof((errinfo))));
      if (krb5int_get_plugin_func(dl, "gss_localname", (c2lean_fp_1 *)&(mech)->gss_localname, &errinfo) || errinfo.code) {
        (mech)->gss_localname = ((void *)0);
        k5_clear_error(&errinfo);
      }
    } while (0);
    if ((mech)->gss_localname == gss_localname)
      (mech)->gss_localname = ((void *)0);
  } while (0);
  do {
    struct errinfo errinfo;
    memset(&errinfo, 0, (sizeof((errinfo))));
    if (krb5int_get_plugin_func(dl, "gssspi_authorize_localname", (c2lean_fp_1 *)&(mech)->gssspi_authorize_localname, &errinfo) || errinfo.code) {
      (mech)->gssspi_authorize_localname = ((void *)0);
      k5_clear_error(&errinfo);
    }
  } while (0);
  do {
    do {
      struct errinfo errinfo;
      memset(&errinfo, 0, (sizeof((errinfo))));
      if (krb5int_get_plugin_func(dl, "gss_export_name", (c2lean_fp_1 *)&(mech)->gss_export_name, &errinfo) || errinfo.code) {
        (mech)->gss_export_name = ((void *)0);
        k5_clear_error(&errinfo);
      }
    } while (0);
    if ((mech)->gss_export_name == gss_export_name)
      (mech)->gss_export_name = ((void *)0);
  } while (0);
  do {
    do {
      struct errinfo errinfo;
      memset(&errinfo, 0, (sizeof((errinfo))));
      if (krb5int_get_plugin_func(dl, "gss_duplicate_name", (c2lean_fp_1 *)&(mech)->gss_duplicate_name, &errinfo) || errinfo.code) {
        (mech)->gss_duplicate_name = ((void *)0);
        k5_clear_error(&errinfo);
      }
    } while (0);
    if ((mech)->gss_duplicate_name == gss_duplicate_name)
      (mech)->gss_duplicate_name = ((void *)0);
  } while (0);
  do {
    do {
      struct errinfo errinfo;
      memset(&errinfo, 0, (sizeof((errinfo))));
      if (krb5int_get_plugin_func(dl, "gss_store_cred", (c2lean_fp_1 *)&(mech)->gss_store_cred, &errinfo) || errinfo.code) {
        (mech)->gss_store_cred = ((void *)0);
        k5_clear_error(&errinfo);
      }
    } while (0);
    if ((mech)->gss_store_cred == gss_store_cred)
      (mech)->gss_store_cred = ((void *)0);
  } while (0);
  do {
    do {
      struct errinfo errinfo;
      memset(&errinfo, 0, (sizeof((errinfo))));
      if (krb5int_get_plugin_func(dl, "gss_inquire_sec_context_by_oid", (c2lean_fp_1 *)&(mech)->gss_inquire_sec_context_by_oid, &errinfo) || errinfo.code) {
        (mech)->gss_inquire_sec_context_by_oid = ((void *)0);
        k5_clear_error(&errinfo);
      }
    } while (0);
    if ((mech)->gss_inquire_sec_context_by_oid == gss_inquire_sec_context_by_oid)
      (mech)->gss_inquire_sec_context_by_oid = ((void *)0);
  } while (0);
  do {
    do {
      struct errinfo errinfo;
      memset(&errinfo, 0, (sizeof((errinfo))));
      if (krb5int_get_plugin_func(dl, "gss_inquire_cred_by_oid", (c2lean_fp_1 *)&(mech)->gss_inquire_cred_by_oid, &errinfo) || errinfo.code) {
        (mech)->gss_inquire_cred_by_oid = ((void *)0);
        k5_clear_error(&errinfo);
      }
    } while (0);
    if ((mech)->gss_inquire_cred_by_oid == gss_inquire_cred_by_oid)
      (mech)->gss_inquire_cred_by_oid = ((void *)0);
  } while (0);
  do {
    do {
      struct errinfo errinfo;
      memset(&errinfo, 0, (sizeof((errinfo))));
      if (krb5int_get_plugin_func(dl, "gss_set_sec_context_option", (c2lean_fp_1 *)&(mech)->gss_set_sec_context_option, &errinfo) || errinfo.code) {
        (mech)->gss_set_sec_context_option = ((void *)0);
        k5_clear_error(&errinfo);
      }
    } while (0);
    if ((mech)->gss_set_sec_context_option == gss_set_sec_context_option)
      (mech)->gss_set_sec_context_option = ((void *)0);
  } while (0);
  do {
    struct errinfo errinfo;
    memset(&errinfo, 0, (sizeof((errinfo))));
    if (krb5int_get_plugin_func(dl, "gssspi_set_cred_option", (c2lean_fp_1 *)&(mech)->gssspi_set_cred_option, &errinfo) || errinfo.code) {
      (mech)->gssspi_set_cred_option = ((void *)0);
      k5_clear_error(&errinfo);
    }
  } while (0);
  do {
    do {
      struct errinfo errinfo;
      memset(&errinfo, 0, (sizeof((errinfo))));
      if (krb5int_get_plugin_func(dl, "gssspi_mech_invoke", (c2lean_fp_1 *)&(mech)->gssspi_mech_invoke, &errinfo) || errinfo.code) {
        (mech)->gssspi_mech_invoke = ((void *)0);
        k5_clear_error(&errinfo);
      }
    } while (0);
    if ((mech)->gssspi_mech_invoke == gssspi_mech_invoke)
      (mech)->gssspi_mech_invoke = ((void *)0);
  } while (0);
  do {
    do {
      struct errinfo errinfo;
      memset(&errinfo, 0, (sizeof((errinfo))));
      if (krb5int_get_plugin_func(dl, "gss_wrap_aead", (c2lean_fp_1 *)&(mech)->gss_wrap_aead, &errinfo) || errinfo.code) {
        (mech)->gss_wrap_aead = ((void *)0);
        k5_clear_error(&errinfo);
      }
    } while (0);
    if ((mech)->gss_wrap_aead == gss_wrap_aead)
      (mech)->gss_wrap_aead = ((void *)0);
  } while (0);
  do {
    do {
      struct errinfo errinfo;
      memset(&errinfo, 0, (sizeof((errinfo))));
      if (krb5int_get_plugin_func(dl, "gss_unwrap_aead", (c2lean_fp_1 *)&(mech)->gss_unwrap_aead, &errinfo) || errinfo.code) {
        (mech)->gss_unwrap_aead = ((void *)0);
        k5_clear_error(&errinfo);
      }
    } while (0);
    if ((mech)->gss_unwrap_aead == gss_unwrap_aead)
      (mech)->gss_unwrap_aead = ((void *)0);
  } while (0);
  do {
    do {
      struct errinfo errinfo;
      memset(&errinfo, 0, (sizeof((errinfo))));
      if (krb5int_get_plugin_func(dl, "gss_wrap_iov", (c2lean_fp_1 *)&(mech)->gss_wrap_iov, &errinfo) || errinfo.code) {
        (mech)->gss_wrap_iov = ((void *)0);
        k5_clear_error(&errinfo);
      }
    } while (0);
    if ((mech)->gss_wrap_iov == gss_wrap_iov)
      (mech)->gss_wrap_iov = ((void *)0);
  } while (0);
  do {
    do {
      struct errinfo errinfo;
      memset(&errinfo, 0, (sizeof((errinfo))));
      if (krb5int_get_plugin_func(dl, "gss_unwrap_iov", (c2lean_fp_1 *)&(mech)->gss_unwrap_iov, &errinfo) || errinfo.code) {
        (mech)->gss_unwrap_iov = ((void *)0);
        k5_clear_error(&errinfo);
      }
    } while (0);
    if ((mech)->gss_unwrap_iov == gss_unwrap_iov)
      (mech)->gss_unwrap_iov = ((void *)0);
  } while (0);
  do {
    do {
      struct errinfo errinfo;
      memset(&errinfo, 0, (sizeof((errinfo))));
      if (krb5int_get_plugin_func(dl, "gss_wrap_iov_length", (c2lean_fp_1 *)&(mech)->gss_wrap_iov_length, &errinfo) || errinfo.code) {
        (mech)->gss_wrap_iov_length = ((void *)0);
        k5_clear_error(&errinfo);
      }
    } while (0);
    if ((mech)->gss_wrap_iov_length == gss_wrap_iov_length)
      (mech)->gss_wrap_iov_length = ((void *)0);
  } while (0);
  do {
    do {
      struct errinfo errinfo;
      memset(&errinfo, 0, (sizeof((errinfo))));
      if (krb5int_get_plugin_func(dl, "gss_complete_auth_token", (c2lean_fp_1 *)&(mech)->gss_complete_auth_token, &errinfo) || errinfo.code) {
        (mech)->gss_complete_auth_token = ((void *)0);
        k5_clear_error(&errinfo);
      }
    } while (0);
    if ((mech)->gss_complete_auth_token == gss_complete_auth_token)
      (mech)->gss_complete_auth_token = ((void *)0);
  } while (0);
  do {
    do {
      struct errinfo errinfo;
      memset(&errinfo, 0, (sizeof((errinfo))));
      if (krb5int_get_plugin_func(dl, "gss_acquire_cred_impersonate_name", (c2lean_fp_1 *)&(mech)->gss_acquire_cred_impersonate_name, &errinfo) || errinfo.code) {
        (mech)->gss_acquire_cred_impersonate_name = ((void *)0);
        k5_clear_error(&errinfo);
      }
    } while (0);
    if ((mech)->gss_acquire_cred_impersonate_name == gss_acquire_cred_impersonate_name)
      (mech)->gss_acquire_cred_impersonate_name = ((void *)0);
  } while (0);
  do {
    do {
      struct errinfo errinfo;
      memset(&errinfo, 0, (sizeof((errinfo))));
      if (krb5int_get_plugin_func(dl, "gss_add_cred_impersonate_name", (c2lean_fp_1 *)&(mech)->gss_add_cred_impersonate_name, &errinfo) || errinfo.code) {
        (mech)->gss_add_cred_impersonate_name = ((void *)0);
        k5_clear_error(&errinfo);
      }
    } while (0);
    if ((mech)->gss_add_cred_impersonate_name == gss_add_cred_impersonate_name)
      (mech)->gss_add_cred_impersonate_name = ((void *)0);
  } while (0);
  do {
    do {
      struct errinfo errinfo;
      memset(&errinfo, 0, (sizeof((errinfo))));
      if (krb5int_get_plugin_func(dl, "gss_display_name_ext", (c2lean_fp_1 *)&(mech)->gss_display_name_ext, &errinfo) || errinfo.code) {
        (mech)->gss_display_name_ext = ((void *)0);
        k5_clear_error(&errinfo);
      }
    } while (0);
    if ((mech)->gss_display_name_ext == gss_display_name_ext)
      (mech)->gss_display_name_ext = ((void *)0);
  } while (0);
  do {
    do {
      struct errinfo errinfo;
      memset(&errinfo, 0, (sizeof((errinfo))));
      if (krb5int_get_plugin_func(dl, "gss_inquire_name", (c2lean_fp_1 *)&(mech)->gss_inquire_name, &errinfo) || errinfo.code) {
        (mech)->gss_inquire_name = ((void *)0);
        k5_clear_error(&errinfo);
      }
    } while (0);
    if ((mech)->gss_inquire_name == gss_inquire_name)
      (mech)->gss_inquire_name = ((void *)0);
  } while (0);
  do {
    do {
      struct errinfo errinfo;
      memset(&errinfo, 0, (sizeof((errinfo))));
      if (krb5int_get_plugin_func(dl, "gss_get_name_attribute", (c2lean_fp_1 *)&(mech)->gss_get_name_attribute, &errinfo) || errinfo.code) {
        (mech)->gss_get_name_attribute = ((void *)0);
        k5_clear_error(&errinfo);
      }
    } while (0);
    if ((mech)->gss_get_name_attribute == gss_get_name_attribute)
      (mech)->gss_get_name_attribute = ((void *)0);
  } while (0);
  do {
    do {
      struct errinfo errinfo;
      memset(&errinfo, 0, (sizeof((errinfo))));
      if (krb5int_get_plugin_func(dl, "gss_set_name_attribute", (c2lean_fp_1 *)&(mech)->gss_set_name_attribute, &errinfo) || errinfo.code) {
        (mech)->gss_set_name_attribute = ((void *)0);
        k5_clear_error(&errinfo);
      }
    } while (0);
    if ((mech)->gss_set_name_attribute == gss_set_name_attribute)
      (mech)->gss_set_name_attribute = ((void *)0);
  } while (0);
  do {
    do {
      struct errinfo errinfo;
      memset(&errinfo, 0, (sizeof((errinfo))));
      if (krb5int_get_plugin_func(dl, "gss_delete_name_attribute", (c2lean_fp_1 *)&(mech)->gss_delete_name_attribute, &errinfo) || errinfo.code) {
        (mech)->gss_delete_name_attribute = ((void *)0);
        k5_clear_error(&errinfo);
      }
    } while (0);
    if ((mech)->gss_delete_name_attribute == gss_delete_name_attribute)
      (mech)->gss_delete_name_attribute = ((void *)0);
  } while (0);
  do {
    do {
      struct errinfo errinfo;
      memset(&errinfo, 0, (sizeof((errinfo))));
      if (krb5int_get_plugin_func(dl, "gss_export_name_composite", (c2lean_fp_1 *)&(mech)->gss_export_name_composite, &errinfo) || errinfo.code) {
        (mech)->gss_export_name_composite = ((void *)0);
        k5_clear_error(&errinfo);
      }
    } while (0);
    if ((mech)->gss_export_name_composite == gss_export_name_composite)
      (mech)->gss_export_name_composite = ((void *)0);
  } while (0);
  do {
    do {
      struct errinfo errinfo;
      memset(&errinfo, 0, (sizeof((errinfo))));
      if (krb5int_get_plugin_func(dl, "gss_map_name_to_any", (c2lean_fp_1 *)&(mech)->gss_map_name_to_any, &errinfo) || errinfo.code) {
        (mech)->gss_map_name_to_any = ((void *)0);
        k5_clear_error(&errinfo);
      }
    } while (0);
    if ((mech)->gss_map_name_to_any == gss_map_name_to_any)
      (mech)->gss_map_name_to_any = ((void *)0);
  } while (0);
  do {
    do {
      struct errinfo errinfo;
      memset(&errinfo, 0, (sizeof((errinfo))));
      if (krb5int_get_plugin_func(dl, "gss_release_any_name_mapping", (c2lean_fp_1 *)&(mech)->gss_release_any_name_mapping, &errinfo) || errinfo.code) {
        (mech)->gss_release_any_name_mapping = ((void *)0);
        k5_clear_error(&errinfo);
      }
    } while (0);
    if ((mech)->gss_release_any_name_mapping == gss_release_any_name_mapping)
      (mech)->gss_release_any_name_mapping = ((void *)0);
  } while (0);
  do {
    do {
      struct errinfo errinfo;
      memset(&errinfo, 0, (sizeof((errinfo))));
      if (krb5int_get_plugin_func(dl, "gss_pseudo_random", (c2lean_fp_1 *)&(mech)->gss_pseudo_random, &errinfo) || errinfo.code) {
        (mech)->gss_pseudo_random = ((void *)0);
        k5_clear_error(&errinfo);
      }
    } while (0);
    if ((mech)->gss_pseudo_random == gss_pseudo_random)
      (mech)->gss_pseudo_random = ((void *)0);
  } while (0);
  do {
    do {
      struct errinfo errinfo;
      memset(&errinfo, 0, (sizeof((errinfo))));
      if (krb5int_get_plugin_func(dl, "gss_set_neg_mechs", (c2lean_fp_1 *)&(mech)->gss_set_neg_mechs, &errinfo) || errinfo.code) {
        (mech)->gss_set_neg_mechs = ((void *)0);
        k5_clear_error(&errinfo);
      }
    } while (0);
    if ((mech)->gss_set_neg_mechs == gss_set_neg_mechs)
      (mech)->gss_set_neg_mechs = ((void *)0);
  } while (0);
  do {
    do {
      struct errinfo errinfo;
      memset(&errinfo, 0, (sizeof((errinfo))));
      if (krb5int_get_plugin_func(dl, "gss_inquire_saslname_for_mech", (c2lean_fp_1 *)&(mech)->gss_inquire_saslname_for_mech, &errinfo) || errinfo.code) {
        (mech)->gss_inquire_saslname_for_mech = ((void *)0);
        k5_clear_error(&errinfo);
      }
    } while (0);
    if ((mech)->gss_inquire_saslname_for_mech == gss_inquire_saslname_for_mech)
      (mech)->gss_inquire_saslname_for_mech = ((void *)0);
  } while (0);
  do {
    do {
      struct errinfo errinfo;
      memset(&errinfo, 0, (sizeof((errinfo))));
      if (krb5int_get_plugin_func(dl, "gss_inquire_mech_for_saslname", (c2lean_fp_1 *)&(mech)->gss_inquire_mech_for_saslname, &errinfo) || errinfo.code) {
        (mech)->gss_inquire_mech_for_saslname = ((void *)0);
        k5_clear_error(&errinfo);
      }
    } while (0);
    if ((mech)->gss_inquire_mech_for_saslname == gss_inquire_mech_for_saslname)
      (mech)->gss_inquire_mech_for_saslname = ((void *)0);
  } while (0);
  do {
    do {
      struct errinfo errinfo;
      memset(&errinfo, 0, (sizeof((errinfo))));
      if (krb5int_get_plugin_func(dl, "gss_inquire_attrs_for_mech", (c2lean_fp_1 *)&(mech)->gss_inquire_attrs_for_mech, &errinfo) || errinfo.code) {
        (mech)->gss_inquire_attrs_for_mech = ((void *)0);
        k5_clear_error(&errinfo);
      }
    } while (0);
    if ((mech)->gss_inquire_attrs_for_mech == gss_inquire_attrs_for_mech)
      (mech)->gss_inquire_attrs_for_mech = ((void *)0);
  } while (0);
  do {
    do {
      struct errinfo errinfo;
      memset(&errinfo, 0, (sizeof((errinfo))));
      if (krb5int_get_plugin_func(dl, "gss_acquire_cred_from", (c2lean_fp_1 *)&(mech)->gss_acquire_cred_from, &errinfo) || errinfo.code) {
        (mech)->gss_acquire_cred_from = ((void *)0);
        k5_clear_error(&errinfo);
      }
    } while (0);
    if ((mech)->gss_acquire_cred_from == gss_acquire_cred_from)
      (mech)->gss_acquire_cred_from = ((void *)0);
  } while (0);
  do {
    do {
      struct errinfo errinfo;
      memset(&errinfo, 0, (sizeof((errinfo))));
      if (krb5int_get_plugin_func(dl, "gss_store_cred_into", (c2lean_fp_1 *)&(mech)->gss_store_cred_into, &errinfo) || errinfo.code) {
        (mech)->gss_store_cred_into = ((void *)0);
        k5_clear_error(&errinfo);
      }
    } while (0);
    if ((mech)->gss_store_cred_into == gss_store_cred_into)
      (mech)->gss_store_cred_into = ((void *)0);
  } while (0);
  do {
    struct errinfo errinfo;
    memset(&errinfo, 0, (sizeof((errinfo))));
    if (krb5int_get_plugin_func(dl, "gssspi_acquire_cred_with_password", (c2lean_fp_1 *)&(mech)->gssspi_acquire_cred_with_password, &errinfo) || errinfo.code) {
      (mech)->gssspi_acquire_cred_with_password = ((void *)0);
      k5_clear_error(&errinfo);
    }
  } while (0);
  do {
    do {
      struct errinfo errinfo;
      memset(&errinfo, 0, (sizeof((errinfo))));
      if (krb5int_get_plugin_func(dl, "gss_export_cred", (c2lean_fp_1 *)&(mech)->gss_export_cred, &errinfo) || errinfo.code) {
        (mech)->gss_export_cred = ((void *)0);
        k5_clear_error(&errinfo);
      }
    } while (0);
    if ((mech)->gss_export_cred == gss_export_cred)
      (mech)->gss_export_cred = ((void *)0);
  } while (0);
  do {
    do {
      struct errinfo errinfo;
      memset(&errinfo, 0, (sizeof((errinfo))));
      if (krb5int_get_plugin_func(dl, "gss_import_cred", (c2lean_fp_1 *)&(mech)->gss_import_cred, &errinfo) || errinfo.code) {
        (mech)->gss_import_cred = ((void *)0);
        k5_clear_error(&errinfo);
      }
    } while (0);
    if ((mech)->gss_import_cred == gss_import_cred)
      (mech)->gss_import_cred = ((void *)0);
  } while (0);
  do {
    struct errinfo errinfo;
    memset(&errinfo, 0, (sizeof((errinfo))));
    if (krb5int_get_plugin_func(dl, "gssspi_import_sec_context_by_mech", (c2lean_fp_1 *)&(mech)->gssspi_import_sec_context_by_mech, &errinfo) || errinfo.code) {
      (mech)->gssspi_import_sec_context_by_mech = ((void *)0);
      k5_clear_error(&errinfo);
    }
  } while (0);
  do {
    struct errinfo errinfo;
    memset(&errinfo, 0, (sizeof((errinfo))));
    if (krb5int_get_plugin_func(dl, "gssspi_import_name_by_mech", (c2lean_fp_1 *)&(mech)->gssspi_import_name_by_mech, &errinfo) || errinfo.code) {
      (mech)->gssspi_import_name_by_mech = ((void *)0);
      k5_clear_error(&errinfo);
    }
  } while (0);
  do {
    struct errinfo errinfo;
    memset(&errinfo, 0, (sizeof((errinfo))));
    if (krb5int_get_plugin_func(dl, "gssspi_import_cred_by_mech", (c2lean_fp_1 *)&(mech)->gssspi_import_cred_by_mech, &errinfo) || errinfo.code) {
      (mech)->gssspi_import_cred_by_mech = ((void *)0);
      k5_clear_error(&errinfo);
    }
  } while (0);
  do {
    do {
      struct errinfo errinfo;
      memset(&errinfo, 0, (sizeof((errinfo))));
      if (krb5int_get_plugin_func(dl, "gssspi_query_meta_data", (c2lean_fp_1 *)&(mech)->gssspi_query_meta_data, &errinfo) || errinfo.code) {
        (mech)->gssspi_query_meta_data = ((void *)0);
        k5_clear_error(&errinfo);
      }
    } while (0);
    if ((mech)->gssspi_query_meta_data == gssspi_query_meta_data)
      (mech)->gssspi_query_meta_data = ((void *)0);
  } while (0);
  do {
    do {
      struct errinfo errinfo;
      memset(&errinfo, 0, (sizeof((errinfo))));
      if (krb5int_get_plugin_func(dl, "gssspi_exchange_meta_data", (c2lean_fp_1 *)&(mech)->gssspi_exchange_meta_data, &errinfo) || errinfo.code) {
        (mech)->gssspi_exchange_meta_data = ((void *)0);
        k5_clear_error(&errinfo);
      }
    } while (0);
    if ((mech)->gssspi_exchange_meta_data == gssspi_exchange_meta_data)
      (mech)->gssspi_exchange_meta_data = ((void *)0);
  } while (0);
  do {
    do {
      struct errinfo errinfo;
      memset(&errinfo, 0, (sizeof((errinfo))));
      if (krb5int_get_plugin_func(dl, "gssspi_query_mechanism_info", (c2lean_fp_1 *)&(mech)->gssspi_query_mechanism_info, &errinfo) || errinfo.code) {
        (mech)->gssspi_query_mechanism_info = ((void *)0);
        k5_clear_error(&errinfo);
      }
    } while (0);
    if ((mech)->gssspi_query_mechanism_info == gssspi_query_mechanism_info)
      (mech)->gssspi_query_mechanism_info = ((void *)0);
  } while (0);
  do {
    do {
      struct errinfo errinfo;
      memset(&errinfo, 0, (sizeof((errinfo))));
      if (krb5int_get_plugin_func(dl, "gss_get_mic_iov", (c2lean_fp_1 *)&(mech)->gss_get_mic_iov, &errinfo) || errinfo.code) {
        (mech)->gss_get_mic_iov = ((void *)0);
        k5_clear_error(&errinfo);
      }
    } while (0);
    if ((mech)->gss_get_mic_iov == gss_get_mic_iov)
      (mech)->gss_get_mic_iov = ((void *)0);
  } while (0);
  do {
    do {
      struct errinfo errinfo;
      memset(&errinfo, 0, (sizeof((errinfo))));
      if (krb5int_get_plugin_func(dl, "gss_verify_mic_iov", (c2lean_fp_1 *)&(mech)->gss_verify_mic_iov, &errinfo) || errinfo.code) {
        (mech)->gss_verify_mic_iov = ((void *)0);
        k5_clear_error(&errinfo);
      }
    } while (0);
    if ((mech)->gss_verify_mic_iov == gss_verify_mic_iov)
      (mech)->gss_verify_mic_iov = ((void *)0);
  } while (0);
  do {
    do {
      struct errinfo errinfo;
      memset(&errinfo, 0, (sizeof((errinfo))));
      if (krb5int_get_plugin_func(dl, "gss_get_mic_iov_length", (c2lean_fp_1 *)&(mech)->gss_get_mic_iov_length, &errinfo) || errinfo.code) {
        (mech)->gss_get_mic_iov_length = ((void *)0);
        k5_clear_error(&errinfo);
      }
    } while (0);
    if ((mech)->gss_get_mic_iov_length == gss_get_mic_iov_length)
      (mech)->gss_get_mic_iov_length = ((void *)0);
  } while (0);
  ((void)(sizeof((__assert_single_arg(mech_type != ((gss_OID)0))))), __c_stmt_expr({ if (mech_type != ((gss_OID)0)) { } else __assert_fail("mech_type != GSS_C_NO_OID", "g_initialize.c", 787, __PRETTY_FUNCTION__); }));
  mech->mech_type = *(mech_type);
  return mech;
}

c_fn static gss_mechanism build_interMech(void * dl, const gss_OID mech_type) {
  gss_mechanism mech;
  mech = calloc(1, (sizeof((*mech))));
  if (mech == ((void *)0)) {
    return ((void *)0);
  }
  do {
    struct errinfo errinfo;
    memset(&errinfo, 0, (sizeof((errinfo))));
    if (krb5int_get_plugin_func(dl, "gssi_acquire_cred", (c2lean_fp_1 *)&(mech)->gss_acquire_cred, &errinfo) || errinfo.code) {
      (mech)->gss_acquire_cred = ((void *)0);
      k5_clear_error(&errinfo);
    }
  } while (0);
  do {
    struct errinfo errinfo;
    memset(&errinfo, 0, (sizeof((errinfo))));
    if (krb5int_get_plugin_func(dl, "gssi_release_cred", (c2lean_fp_1 *)&(mech)->gss_release_cred, &errinfo) || errinfo.code) {
      (mech)->gss_release_cred = ((void *)0);
      k5_clear_error(&errinfo);
    }
  } while (0);
  do {
    struct errinfo errinfo;
    memset(&errinfo, 0, (sizeof((errinfo))));
    if (krb5int_get_plugin_func(dl, "gssi_init_sec_context", (c2lean_fp_1 *)&(mech)->gss_init_sec_context, &errinfo) || errinfo.code) {
      (mech)->gss_init_sec_context = ((void *)0);
      k5_clear_error(&errinfo);
    }
  } while (0);
  do {
    struct errinfo errinfo;
    memset(&errinfo, 0, (sizeof((errinfo))));
    if (krb5int_get_plugin_func(dl, "gssi_accept_sec_context", (c2lean_fp_1 *)&(mech)->gss_accept_sec_context, &errinfo) || errinfo.code) {
      (mech)->gss_accept_sec_context = ((void *)0);
      k5_clear_error(&errinfo);
    }
  } while (0);
  do {
    struct errinfo errinfo;
    memset(&errinfo, 0, (sizeof((errinfo))));
    if (krb5int_get_plugin_func(dl, "gssi_process_context_token", (c2lean_fp_1 *)&(mech)->gss_process_context_token, &errinfo) || errinfo.code) {
      (mech)->gss_process_context_token = ((void *)0);
      k5_clear_error(&errinfo);
    }
  } while (0);
  do {
    struct errinfo errinfo;
    memset(&errinfo, 0, (sizeof((errinfo))));
    if (krb5int_get_plugin_func(dl, "gssi_delete_sec_context", (c2lean_fp_1 *)&(mech)->gss_delete_sec_context, &errinfo) || errinfo.code) {
      (mech)->gss_delete_sec_context = ((void *)0);
      k5_clear_error(&errinfo);
    }
  } while (0);
  do {
    struct errinfo errinfo;
    memset(&errinfo, 0, (sizeof((errinfo))));
    if (krb5int_get_plugin_func(dl, "gssi_context_time", (c2lean_fp_1 *)&(mech)->gss_context_time, &errinfo) || errinfo.code) {
      (mech)->gss_context_time = ((void *)0);
      k5_clear_error(&errinfo);
    }
  } while (0);
  do {
    struct errinfo errinfo;
    memset(&errinfo, 0, (sizeof((errinfo))));
    if (krb5int_get_plugin_func(dl, "gssi_get_mic", (c2lean_fp_1 *)&(mech)->gss_get_mic, &errinfo) || errinfo.code) {
      (mech)->gss_get_mic = ((void *)0);
      k5_clear_error(&errinfo);
    }
  } while (0);
  do {
    struct errinfo errinfo;
    memset(&errinfo, 0, (sizeof((errinfo))));
    if (krb5int_get_plugin_func(dl, "gssi_verify_mic", (c2lean_fp_1 *)&(mech)->gss_verify_mic, &errinfo) || errinfo.code) {
      (mech)->gss_verify_mic = ((void *)0);
      k5_clear_error(&errinfo);
    }
  } while (0);
  do {
    struct errinfo errinfo;
    memset(&errinfo, 0, (sizeof((errinfo))));
    if (krb5int_get_plugin_func(dl, "gssi_wrap", (c2lean_fp_1 *)&(mech)->gss_wrap, &errinfo) || errinfo.code) {
      (mech)->gss_wrap = ((void *)0);
      k5_clear_error(&errinfo);
    }
  } while (0);
  do {
    struct errinfo errinfo;
    memset(&errinfo, 0, (sizeof((errinfo))));
    if (krb5int_get_plugin_func(dl, "gssi_unwrap", (c2lean_fp_1 *)&(mech)->gss_unwrap, &errinfo) || errinfo.code) {
      (mech)->gss_unwrap = ((void *)0);
      k5_clear_error(&errinfo);
    }
  } while (0);
  do {
    struct errinfo errinfo;
    memset(&errinfo, 0, (sizeof((errinfo))));
    if (krb5int_get_plugin_func(dl, "gssi_display_status", (c2lean_fp_1 *)&(mech)->gss_display_status, &errinfo) || errinfo.code) {
      (mech)->gss_display_status = ((void *)0);
      k5_clear_error(&errinfo);
    }
  } while (0);
  do {
    struct errinfo errinfo;
    memset(&errinfo, 0, (sizeof((errinfo))));
    if (krb5int_get_plugin_func(dl, "gssi_indicate_mechs", (c2lean_fp_1 *)&(mech)->gss_indicate_mechs, &errinfo) || errinfo.code) {
      (mech)->gss_indicate_mechs = ((void *)0);
      k5_clear_error(&errinfo);
    }
  } while (0);
  do {
    struct errinfo errinfo;
    memset(&errinfo, 0, (sizeof((errinfo))));
    if (krb5int_get_plugin_func(dl, "gssi_compare_name", (c2lean_fp_1 *)&(mech)->gss_compare_name, &errinfo) || errinfo.code) {
      (mech)->gss_compare_name = ((void *)0);
      k5_clear_error(&errinfo);
    }
  } while (0);
  do {
    struct errinfo errinfo;
    memset(&errinfo, 0, (sizeof((errinfo))));
    if (krb5int_get_plugin_func(dl, "gssi_display_name", (c2lean_fp_1 *)&(mech)->gss_display_name, &errinfo) || errinfo.code) {
      (mech)->gss_display_name = ((void *)0);
      k5_clear_error(&errinfo);
    }
  } while (0);
  do {
    struct errinfo errinfo;
    memset(&errinfo, 0, (sizeof((errinfo))));
    if (krb5int_get_plugin_func(dl, "gssi_import_name", (c2lean_fp_1 *)&(mech)->gss_import_name, &errinfo) || errinfo.code) {
      (mech)->gss_import_name = ((void *)0);
      k5_clear_error(&errinfo);
    }
  } while (0);
  do {
    struct errinfo errinfo;
    memset(&errinfo, 0, (sizeof((errinfo))));
    if (krb5int_get_plugin_func(dl, "gssi_release_name", (c2lean_fp_1 *)&(mech)->gss_release_name, &errinfo) || errinfo.code) {
      (mech)->gss_release_name = ((void *)0);
      k5_clear_error(&errinfo);
    }
  } while (0);
  do {
    struct errinfo errinfo;
    memset(&errinfo, 0, (sizeof((errinfo))));
    if (krb5int_get_plugin_func(dl, "gssi_inquire_cred", (c2lean_fp_1 *)&(mech)->gss_inquire_cred, &errinfo) || errinfo.code) {
      (mech)->gss_inquire_cred = ((void *)0);
      k5_clear_error(&errinfo);
    }
  } while (0);
  do {
    struct errinfo errinfo;
    memset(&errinfo, 0, (sizeof((errinfo))));
    if (krb5int_get_plugin_func(dl, "gssi_add_cred", (c2lean_fp_1 *)&(mech)->gss_add_cred, &errinfo) || errinfo.code) {
      (mech)->gss_add_cred = ((void *)0);
      k5_clear_error(&errinfo);
    }
  } while (0);
  do {
    struct errinfo errinfo;
    memset(&errinfo, 0, (sizeof((errinfo))));
    if (krb5int_get_plugin_func(dl, "gssi_export_sec_context", (c2lean_fp_1 *)&(mech)->gss_export_sec_context, &errinfo) || errinfo.code) {
      (mech)->gss_export_sec_context = ((void *)0);
      k5_clear_error(&errinfo);
    }
  } while (0);
  do {
    struct errinfo errinfo;
    memset(&errinfo, 0, (sizeof((errinfo))));
    if (krb5int_get_plugin_func(dl, "gssi_import_sec_context", (c2lean_fp_1 *)&(mech)->gss_import_sec_context, &errinfo) || errinfo.code) {
      (mech)->gss_import_sec_context = ((void *)0);
      k5_clear_error(&errinfo);
    }
  } while (0);
  do {
    struct errinfo errinfo;
    memset(&errinfo, 0, (sizeof((errinfo))));
    if (krb5int_get_plugin_func(dl, "gssi_inquire_cred_by_mech", (c2lean_fp_1 *)&(mech)->gss_inquire_cred_by_mech, &errinfo) || errinfo.code) {
      (mech)->gss_inquire_cred_by_mech = ((void *)0);
      k5_clear_error(&errinfo);
    }
  } while (0);
  do {
    struct errinfo errinfo;
    memset(&errinfo, 0, (sizeof((errinfo))));
    if (krb5int_get_plugin_func(dl, "gssi_inquire_names_for_mech", (c2lean_fp_1 *)&(mech)->gss_inquire_names_for_mech, &errinfo) || errinfo.code) {
      (mech)->gss_inquire_names_for_mech = ((void *)0);
      k5_clear_error(&errinfo);
    }
  } while (0);
  do {
    struct errinfo errinfo;
    memset(&errinfo, 0, (sizeof((errinfo))));
    if (krb5int_get_plugin_func(dl, "gssi_inquire_context", (c2lean_fp_1 *)&(mech)->gss_inquire_context, &errinfo) || errinfo.code) {
      (mech)->gss_inquire_context = ((void *)0);
      k5_clear_error(&errinfo);
    }
  } while (0);
  do {
    struct errinfo errinfo;
    memset(&errinfo, 0, (sizeof((errinfo))));
    if (krb5int_get_plugin_func(dl, "gssi_internal_release_oid", (c2lean_fp_1 *)&(mech)->gss_internal_release_oid, &errinfo) || errinfo.code) {
      (mech)->gss_internal_release_oid = ((void *)0);
      k5_clear_error(&errinfo);
    }
  } while (0);
  do {
    struct errinfo errinfo;
    memset(&errinfo, 0, (sizeof((errinfo))));
    if (krb5int_get_plugin_func(dl, "gssi_wrap_size_limit", (c2lean_fp_1 *)&(mech)->gss_wrap_size_limit, &errinfo) || errinfo.code) {
      (mech)->gss_wrap_size_limit = ((void *)0);
      k5_clear_error(&errinfo);
    }
  } while (0);
  do {
    struct errinfo errinfo;
    memset(&errinfo, 0, (sizeof((errinfo))));
    if (krb5int_get_plugin_func(dl, "gssi_localname", (c2lean_fp_1 *)&(mech)->gss_localname, &errinfo) || errinfo.code) {
      (mech)->gss_localname = ((void *)0);
      k5_clear_error(&errinfo);
    }
  } while (0);
  do {
    struct errinfo errinfo;
    memset(&errinfo, 0, (sizeof((errinfo))));
    if (krb5int_get_plugin_func(dl, "gssi_authorize_localname", (c2lean_fp_1 *)&(mech)->gssspi_authorize_localname, &errinfo) || errinfo.code) {
      (mech)->gssspi_authorize_localname = ((void *)0);
      k5_clear_error(&errinfo);
    }
  } while (0);
  do {
    struct errinfo errinfo;
    memset(&errinfo, 0, (sizeof((errinfo))));
    if (krb5int_get_plugin_func(dl, "gssi_export_name", (c2lean_fp_1 *)&(mech)->gss_export_name, &errinfo) || errinfo.code) {
      (mech)->gss_export_name = ((void *)0);
      k5_clear_error(&errinfo);
    }
  } while (0);
  do {
    struct errinfo errinfo;
    memset(&errinfo, 0, (sizeof((errinfo))));
    if (krb5int_get_plugin_func(dl, "gssi_duplicate_name", (c2lean_fp_1 *)&(mech)->gss_duplicate_name, &errinfo) || errinfo.code) {
      (mech)->gss_duplicate_name = ((void *)0);
      k5_clear_error(&errinfo);
    }
  } while (0);
  do {
    struct errinfo errinfo;
    memset(&errinfo, 0, (sizeof((errinfo))));
    if (krb5int_get_plugin_func(dl, "gssi_store_cred", (c2lean_fp_1 *)&(mech)->gss_store_cred, &errinfo) || errinfo.code) {
      (mech)->gss_store_cred = ((void *)0);
      k5_clear_error(&errinfo);
    }
  } while (0);
  do {
    struct errinfo errinfo;
    memset(&errinfo, 0, (sizeof((errinfo))));
    if (krb5int_get_plugin_func(dl, "gssi_inquire_sec_context_by_oid", (c2lean_fp_1 *)&(mech)->gss_inquire_sec_context_by_oid, &errinfo) || errinfo.code) {
      (mech)->gss_inquire_sec_context_by_oid = ((void *)0);
      k5_clear_error(&errinfo);
    }
  } while (0);
  do {
    struct errinfo errinfo;
    memset(&errinfo, 0, (sizeof((errinfo))));
    if (krb5int_get_plugin_func(dl, "gssi_inquire_cred_by_oid", (c2lean_fp_1 *)&(mech)->gss_inquire_cred_by_oid, &errinfo) || errinfo.code) {
      (mech)->gss_inquire_cred_by_oid = ((void *)0);
      k5_clear_error(&errinfo);
    }
  } while (0);
  do {
    struct errinfo errinfo;
    memset(&errinfo, 0, (sizeof((errinfo))));
    if (krb5int_get_plugin_func(dl, "gssi_set_sec_context_option", (c2lean_fp_1 *)&(mech)->gss_set_sec_context_option, &errinfo) || errinfo.code) {
      (mech)->gss_set_sec_context_option = ((void *)0);
      k5_clear_error(&errinfo);
    }
  } while (0);
  do {
    struct errinfo errinfo;
    memset(&errinfo, 0, (sizeof((errinfo))));
    if (krb5int_get_plugin_func(dl, "gssi_set_cred_option", (c2lean_fp_1 *)&(mech)->gssspi_set_cred_option, &errinfo) || errinfo.code) {
      (mech)->gssspi_set_cred_option = ((void *)0);
      k5_clear_error(&errinfo);
    }
  } while (0);
  do {
    struct errinfo errinfo;
    memset(&errinfo, 0, (sizeof((errinfo))));
    if (krb5int_get_plugin_func(dl, "gssi_mech_invoke", (c2lean_fp_1 *)&(mech)->gssspi_mech_invoke, &errinfo) || errinfo.code) {
      (mech)->gssspi_mech_invoke = ((void *)0);
      k5_clear_error(&errinfo);
    }
  } while (0);
  do {
    struct errinfo errinfo;
    memset(&errinfo, 0, (sizeof((errinfo))));
    if (krb5int_get_plugin_func(dl, "gssi_wrap_aead", (c2lean_fp_1 *)&(mech)->gss_wrap_aead, &errinfo) || errinfo.code) {
      (mech)->gss_wrap_aead = ((void *)0);
      k5_clear_error(&errinfo);
    }
  } while (0);
  do {
    struct errinfo errinfo;
    memset(&errinfo, 0, (sizeof((errinfo))));
    if (krb5int_get_plugin_func(dl, "gssi_unwrap_aead", (c2lean_fp_1 *)&(mech)->gss_unwrap_aead, &errinfo) || errinfo.code) {
      (mech)->gss_unwrap_aead = ((void *)0);
      k5_clear_error(&errinfo);
    }
  } while (0);
  do {
    struct errinfo errinfo;
    memset(&errinfo, 0, (sizeof((errinfo))));
    if (krb5int_get_plugin_func(dl, "gssi_wrap_iov", (c2lean_fp_1 *)&(mech)->gss_wrap_iov, &errinfo) || errinfo.code) {
      (mech)->gss_wrap_iov = ((void *)0);
      k5_clear_error(&errinfo);
    }
  } while (0);
  do {
    struct errinfo errinfo;
    memset(&errinfo, 0, (sizeof((errinfo))));
    if (krb5int_get_plugin_func(dl, "gssi_unwrap_iov", (c2lean_fp_1 *)&(mech)->gss_unwrap_iov, &errinfo) || errinfo.code) {
      (mech)->gss_unwrap_iov = ((void *)0);
      k5_clear_error(&errinfo);
    }
  } while (0);
  do {
    struct errinfo errinfo;
    memset(&errinfo, 0, (sizeof((errinfo))));
    if (krb5int_get_plugin_func(dl, "gssi_wrap_iov_length", (c2lean_fp_1 *)&(mech)->gss_wrap_iov_length, &errinfo) || errinfo.code) {
      (mech)->gss_wrap_iov_length = ((void *)0);
      k5_clear_error(&errinfo);
    }
  } while (0);
  do {
    struct errinfo errinfo;
    memset(&errinfo, 0, (sizeof((errinfo))));
    if (krb5int_get_plugin_func(dl, "gssi_complete_auth_token", (c2lean_fp_1 *)&(mech)->gss_complete_auth_token, &errinfo) || errinfo.code) {
      (mech)->gss_complete_auth_token = ((void *)0);
      k5_clear_error(&errinfo);
    }
  } while (0);
  do {
    struct errinfo errinfo;
    memset(&errinfo, 0, (sizeof((errinfo))));
    if (krb5int_get_plugin_func(dl, "gssi_acquire_cred_impersonate_name", (c2lean_fp_1 *)&(mech)->gss_acquire_cred_impersonate_name, &errinfo) || errinfo.code) {
      (mech)->gss_acquire_cred_impersonate_name = ((void *)0);
      k5_clear_error(&errinfo);
    }
  } while (0);
  do {
    struct errinfo errinfo;
    memset(&errinfo, 0, (sizeof((errinfo))));
    if (krb5int_get_plugin_func(dl, "gssi_add_cred_impersonate_name", (c2lean_fp_1 *)&(mech)->gss_add_cred_impersonate_name, &errinfo) || errinfo.code) {
      (mech)->gss_add_cred_impersonate_name = ((void *)0);
      k5_clear_error(&errinfo);
    }
  } while (0);
  do {
    struct errinfo errinfo;
    memset(&errinfo, 0, (sizeof((errinfo))));
    if (krb5int_get_plugin_func(dl, "gssi_display_name_ext", (c2lean_fp_1 *)&(mech)->gss_display_name_ext, &errinfo) || errinfo.code) {
      (mech)->gss_display_name_ext = ((void *)0);
      k5_clear_error(&errinfo);
    }
  } while (0);
  do {
    struct errinfo errinfo;
    memset(&errinfo, 0, (sizeof((errinfo))));
    if (krb5int_get_plugin_func(dl, "gssi_inquire_name", (c2lean_fp_1 *)&(mech)->gss_inquire_name, &errinfo) || errinfo.code) {
      (mech)->gss_inquire_name = ((void *)0);
      k5_clear_error(&errinfo);
    }
  } while (0);
  do {
    struct errinfo errinfo;
    memset(&errinfo, 0, (sizeof((errinfo))));
    if (krb5int_get_plugin_func(dl, "gssi_get_name_attribute", (c2lean_fp_1 *)&(mech)->gss_get_name_attribute, &errinfo) || errinfo.code) {
      (mech)->gss_get_name_attribute = ((void *)0);
      k5_clear_error(&errinfo);
    }
  } while (0);
  do {
    struct errinfo errinfo;
    memset(&errinfo, 0, (sizeof((errinfo))));
    if (krb5int_get_plugin_func(dl, "gssi_set_name_attribute", (c2lean_fp_1 *)&(mech)->gss_set_name_attribute, &errinfo) || errinfo.code) {
      (mech)->gss_set_name_attribute = ((void *)0);
      k5_clear_error(&errinfo);
    }
  } while (0);
  do {
    struct errinfo errinfo;
    memset(&errinfo, 0, (sizeof((errinfo))));
    if (krb5int_get_plugin_func(dl, "gssi_delete_name_attribute", (c2lean_fp_1 *)&(mech)->gss_delete_name_attribute, &errinfo) || errinfo.code) {
      (mech)->gss_delete_name_attribute = ((void *)0);
      k5_clear_error(&errinfo);
    }
  } while (0);
  do {
    struct errinfo errinfo;
    memset(&errinfo, 0, (sizeof((errinfo))));
    if (krb5int_get_plugin_func(dl, "gssi_export_name_composite", (c2lean_fp_1 *)&(mech)->gss_export_name_composite, &errinfo) || errinfo.code) {
      (mech)->gss_export_name_composite = ((void *)0);
      k5_clear_error(&errinfo);
    }
  } while (0);
  do {
    struct errinfo errinfo;
    memset(&errinfo, 0, (sizeof((errinfo))));
    if (krb5int_get_plugin_func(dl, "gssi_map_name_to_any", (c2lean_fp_1 *)&(mech)->gss_map_name_to_any, &errinfo) || errinfo.code) {
      (mech)->gss_map_name_to_any = ((void *)0);
      k5_clear_error(&errinfo);
    }
  } while (0);
  do {
    struct errinfo errinfo;
    memset(&errinfo, 0, (sizeof((errinfo))));
    if (krb5int_get_plugin_func(dl, "gssi_release_any_name_mapping", (c2lean_fp_1 *)&(mech)->gss_release_any_name_mapping, &errinfo) || errinfo.code) {
      (mech)->gss_release_any_name_mapping = ((void *)0);
      k5_clear_error(&errinfo);
    }
  } while (0);
  do {
    struct errinfo errinfo;
    memset(&errinfo, 0, (sizeof((errinfo))));
    if (krb5int_get_plugin_func(dl, "gssi_pseudo_random", (c2lean_fp_1 *)&(mech)->gss_pseudo_random, &errinfo) || errinfo.code) {
      (mech)->gss_pseudo_random = ((void *)0);
      k5_clear_error(&errinfo);
    }
  } while (0);
  do {
    struct errinfo errinfo;
    memset(&errinfo, 0, (sizeof((errinfo))));
    if (krb5int_get_plugin_func(dl, "gssi_set_neg_mechs", (c2lean_fp_1 *)&(mech)->gss_set_neg_mechs, &errinfo) || errinfo.code) {
      (mech)->gss_set_neg_mechs = ((void *)0);
      k5_clear_error(&errinfo);
    }
  } while (0);
  do {
    struct errinfo errinfo;
    memset(&errinfo, 0, (sizeof((errinfo))));
    if (krb5int_get_plugin_func(dl, "gssi_inquire_saslname_for_mech", (c2lean_fp_1 *)&(mech)->gss_inquire_saslname_for_mech, &errinfo) || errinfo.code) {
      (mech)->gss_inquire_saslname_for_mech = ((void *)0);
      k5_clear_error(&errinfo);
    }
  } while (0);
  do {
    struct errinfo errinfo;
    memset(&errinfo, 0, (sizeof((errinfo))));
    if (krb5int_get_plugin_func(dl, "gssi_inquire_mech_for_saslname", (c2lean_fp_1 *)&(mech)->gss_inquire_mech_for_saslname, &errinfo) || errinfo.code) {
      (mech)->gss_inquire_mech_for_saslname = ((void *)0);
      k5_clear_error(&errinfo);
    }
  } while (0);
  do {
    struct errinfo errinfo;
    memset(&errinfo, 0, (sizeof((errinfo))));
    if (krb5int_get_plugin_func(dl, "gssi_inquire_attrs_for_mech", (c2lean_fp_1 *)&(mech)->gss_inquire_attrs_for_mech, &errinfo) || errinfo.code) {
      (mech)->gss_inquire_attrs_for_mech = ((void *)0);
      k5_clear_error(&errinfo);
    }
  } while (0);
  do {
    struct errinfo errinfo;
    memset(&errinfo, 0, (sizeof((errinfo))));
    if (krb5int_get_plugin_func(dl, "gssi_acquire_cred_from", (c2lean_fp_1 *)&(mech)->gss_acquire_cred_from, &errinfo) || errinfo.code) {
      (mech)->gss_acquire_cred_from = ((void *)0);
      k5_clear_error(&errinfo);
    }
  } while (0);
  do {
    struct errinfo errinfo;
    memset(&errinfo, 0, (sizeof((errinfo))));
    if (krb5int_get_plugin_func(dl, "gssi_store_cred_into", (c2lean_fp_1 *)&(mech)->gss_store_cred_into, &errinfo) || errinfo.code) {
      (mech)->gss_store_cred_into = ((void *)0);
      k5_clear_error(&errinfo);
    }
  } while (0);
  do {
    struct errinfo errinfo;
    memset(&errinfo, 0, (sizeof((errinfo))));
    if (krb5int_get_plugin_func(dl, "gssi_acquire_cred_with_password", (c2lean_fp_1 *)&(mech)->gssspi_acquire_cred_with_password, &errinfo) || errinfo.code) {
      (mech)->gssspi_acquire_cred_with_password = ((void *)0);
      k5_clear_error(&errinfo);
    }
  } while (0);
  do {
    struct errinfo errinfo;
    memset(&errinfo, 0, (sizeof((errinfo))));
    if (krb5int_get_plugin_func(dl, "gssi_export_cred", (c2lean_fp_1 *)&(mech)->gss_export_cred, &errinfo) || errinfo.code) {
      (mech)->gss_export_cred = ((void *)0);
      k5_clear_error(&errinfo);
    }
  } while (0);
  do {
    struct errinfo errinfo;
    memset(&errinfo, 0, (sizeof((errinfo))));
    if (krb5int_get_plugin_func(dl, "gssi_import_cred", (c2lean_fp_1 *)&(mech)->gss_import_cred, &errinfo) || errinfo.code) {
      (mech)->gss_import_cred = ((void *)0);
      k5_clear_error(&errinfo);
    }
  } while (0);
  do {
    struct errinfo errinfo;
    memset(&errinfo, 0, (sizeof((errinfo))));
    if (krb5int_get_plugin_func(dl, "gssi_import_sec_context_by_mech", (c2lean_fp_1 *)&(mech)->gssspi_import_sec_context_by_mech, &errinfo) || errinfo.code) {
      (mech)->gssspi_import_sec_context_by_mech = ((void *)0);
      k5_clear_error(&errinfo);
    }
  } while (0);
  do {
    struct errinfo errinfo;
    memset(&errinfo, 0, (sizeof((errinfo))));
    if (krb5int_get_plugin_func(dl, "gssi_import_name_by_mech", (c2lean_fp_1 *)&(mech)->gssspi_import_name_by_mech, &errinfo) || errinfo.code) {
      (mech)->gssspi_import_name_by_mech = ((void *)0);
      k5_clear_error(&errinfo);
    }
  } while (0);
  do {
    struct errinfo errinfo;
    memset(&errinfo, 0, (sizeof((errinfo))));
    if (krb5int_get_plugin_func(dl, "gssi_import_cred_by_mech", (c2lean_fp_1 *)&(mech)->gssspi_import_cred_by_mech, &errinfo) || errinfo.code) {
      (mech)->gssspi_import_cred_by_mech = ((void *)0);
      k5_clear_error(&errinfo);
    }
  } while (0);
  do {
    struct errinfo errinfo;
    memset(&errinfo, 0, (sizeof((errinfo))));
    if (krb5int_get_plugin_func(dl, "gssi_get_mic_iov", (c2lean_fp_1 *)&(mech)->gss_get_mic_iov, &errinfo) || errinfo.code) {
      (mech)->gss_get_mic_iov = ((void *)0);
      k5_clear_error(&errinfo);
    }
  } while (0);
  do {
    struct errinfo errinfo;
    memset(&errinfo, 0, (sizeof((errinfo))));
    if (krb5int_get_plugin_func(dl, "gssi_verify_mic_iov", (c2lean_fp_1 *)&(mech)->gss_verify_mic_iov, &errinfo) || errinfo.code) {
      (mech)->gss_verify_mic_iov = ((void *)0);
      k5_clear_error(&errinfo);
    }
  } while (0);
  do {
    struct errinfo errinfo;
    memset(&errinfo, 0, (sizeof((errinfo))));
    if (krb5int_get_plugin_func(dl, "gssi_get_mic_iov_length", (c2lean_fp_1 *)&(mech)->gss_get_mic_iov_length, &errinfo) || errinfo.code) {
      (mech)->gss_get_mic_iov_length = ((void *)0);
      k5_clear_error(&errinfo);
    }
  } while (0);
  mech->mech_type = *mech_type;
  return mech;
}

c_fn static gss_OID interposed_oid(gss_OID pre, gss_OID real) {
  gss_OID o;
  o = (gss_OID)malloc((sizeof(gss_OID_desc)));
  if (!o)
    return ((void *)0);
  o->length = pre->length + real->length;
  o->elements = malloc(o->length);
  if (!o->elements) {
    free(o);
    return ((void *)0);
  }
  memcpy(o->elements, pre->elements, pre->length);
  memcpy((char *)o->elements + pre->length, real->elements, real->length);
  return o;
}

c_fn static void loadInterMech(gss_mech_info minfo) {
  struct plugin_file_handle * dl = ((void *)0);
  struct errinfo errinfo;
  gss_OID_set (*isym)(const gss_OID);
  gss_OID_set list;
  gss_OID oid;
  OM_uint32 min;
  gss_mech_info mi;
  size_t i;
  memset(&errinfo, 0, (sizeof((errinfo))));
  if (krb5int_open_plugin(minfo->uLibName, &dl, &errinfo) != 0 || errinfo.code != 0) {
    return;
  }
  if (krb5int_get_plugin_func(dl, "gss_mech_interposer", (c2lean_fp_1 *)&isym, &errinfo) != 0)
    goto cleanup;
  list = (*isym)(minfo->mech_type);
  if (!list)
    goto cleanup;
  minfo->mech = build_interMech(dl, minfo->mech_type);
  if (minfo->mech == ((void *)0))
    goto cleanup;
  minfo->freeMech = 1;
  for (i = 0; i < list->count; i++) {
    oid = &list->elements[i];
    mi = searchMechList(oid);
    if (mi == ((void *)0) || mi->int_mech_type != ((void *)0))
      continue;
    mi->int_mech_type = interposed_oid(minfo->mech_type, oid);
    if (mi->int_mech_type == ((void *)0))
      continue;
    mi->int_mech = minfo->mech;
  }
  (void)gss_release_oid_set(&min, &list);
  minfo->dl_handle = dl;
  dl = ((void *)0);
  cleanup:
  if (dl != ((void *)0))
    krb5int_close_plugin(dl);
  k5_clear_error(&errinfo);
}

c_fn static void freeMechList(void) {
  gss_mech_info cf;
  gss_mech_info next_cf;
  for (cf = g_mechList; cf != ((void *)0); cf = next_cf) {
    next_cf = cf->next;
    releaseMechInfo(&cf);
  }
}

c_fn OM_uint32 gssint_select_mech_type(OM_uint32 * minor, gss_const_OID oid, gss_OID * selected_oid) {
  gss_mech_info minfo;
  OM_uint32 status;
  *selected_oid = ((gss_OID)0);
  if (gssint_mechglue_initialize_library() != 0)
    return (((OM_uint32)13UL) << 16);
  k5_mutex_lock(&g_mechListLock);
  initMechList();
  minfo = g_mechList;
  if (oid == ((gss_OID)0))
    oid = minfo->mech_type;
  while (minfo != ((void *)0)) {
    if ((((minfo->mech_type)->length == (oid)->length) && (memcmp((minfo->mech_type)->elements, (oid)->elements, (minfo->mech_type)->length) == 0))) {
      if (minfo->int_mech_type != ((gss_OID)0))
        *selected_oid = minfo->int_mech_type;
      else
        *selected_oid = minfo->mech_type;
      status = 0;
      goto done;
    } else
      if ((minfo->int_mech_type != ((gss_OID)0)) && ((((minfo->int_mech_type)->length == (oid)->length) && (memcmp((minfo->int_mech_type)->elements, (oid)->elements, (minfo->int_mech_type)->length) == 0)))) {
        *selected_oid = minfo->mech_type;
        status = 0;
        goto done;
      }
    minfo = minfo->next;
  }
  status = (((OM_uint32)1UL) << 16);
  done:
  k5_mutex_unlock(&g_mechListLock);
  return status;
}

c_fn gss_OID gssint_get_public_oid(gss_const_OID oid) {
  gss_mech_info minfo;
  gss_OID public_oid = ((gss_OID)0);
  if (oid == ((gss_OID)0))
    return ((gss_OID)0);
  if (gssint_mechglue_initialize_library() != 0)
    return ((gss_OID)0);
  k5_mutex_lock(&g_mechListLock);
  for (minfo = g_mechList; minfo != ((void *)0); minfo = minfo->next) {
    if (minfo->is_interposer)
      continue;
    if ((((minfo->mech_type)->length == (oid)->length) && (memcmp((minfo->mech_type)->elements, (oid)->elements, (minfo->mech_type)->length) == 0)) || ((minfo->int_mech_type != ((gss_OID)0)) && ((((minfo->int_mech_type)->length == (oid)->length) && (memcmp((minfo->int_mech_type)->elements, (oid)->elements, (minfo->int_mech_type)->length) == 0))))) {
      public_oid = minfo->mech_type;
      break;
    }
  }
  k5_mutex_unlock(&g_mechListLock);
  return public_oid;
}

c_fn OM_uint32 gssint_make_public_oid_set(OM_uint32 * minor_status, gss_OID oids, int count, gss_OID_set * public_set) {
  OM_uint32 status;
  OM_uint32 tmpmin;
  gss_OID_set set;
  gss_OID public_oid;
  int i;
  *public_set = ((gss_OID_set)0);
  status = generic_gss_create_empty_oid_set(minor_status, &set);
  if (((status) & ((((OM_uint32)255UL) << 24) | (((OM_uint32)255UL) << 16))))
    return status;
  for (i = 0; i < count; i++) {
    public_oid = gssint_get_public_oid(&oids[i]);
    if (public_oid == ((gss_OID)0))
      continue;
    status = generic_gss_add_oid_set_member(minor_status, public_oid, &set);
    if (((status) & ((((OM_uint32)255UL) << 24) | (((OM_uint32)255UL) << 16)))) {
      (void)generic_gss_release_oid_set(&tmpmin, &set);
      return status;
    }
  }
  *public_set = set;
  return 0;
}

c_fn gss_mechanism gssint_get_mechanism(gss_const_OID oid) {
  gss_mech_info aMech;
  gss_mechanism (*sym)(const gss_OID);
  struct plugin_file_handle * dl;
  struct errinfo errinfo;
  if (gssint_mechglue_initialize_library() != 0)
    return (((void *)0));
  k5_mutex_lock(&g_mechListLock);
  aMech = g_mechList;
  if (oid == ((gss_OID)0))
    oid = aMech->mech_type;
  while (aMech != ((void *)0)) {
    if ((((aMech->mech_type)->length == (oid)->length) && (memcmp((aMech->mech_type)->elements, (oid)->elements, (aMech->mech_type)->length) == 0)) && aMech->mech) {
      k5_mutex_unlock(&g_mechListLock);
      return aMech->mech;
    } else
      if (aMech->int_mech_type != ((gss_OID)0) && (((aMech->int_mech_type)->length == (oid)->length) && (memcmp((aMech->int_mech_type)->elements, (oid)->elements, (aMech->int_mech_type)->length) == 0))) {
        k5_mutex_unlock(&g_mechListLock);
        return aMech->int_mech;
      }
    aMech = aMech->next;
  }
  updateMechList();
  aMech = searchMechList(oid);
  if (aMech == ((void *)0)) {
    k5_mutex_unlock(&g_mechListLock);
    return ((gss_mechanism)((void *)0));
  }
  if (aMech->mech) {
    k5_mutex_unlock(&g_mechListLock);
    return (aMech->mech);
  }
  memset(&errinfo, 0, (sizeof((errinfo))));
  if (krb5int_open_plugin(aMech->uLibName, &dl, &errinfo) != 0 || errinfo.code != 0) {
    k5_clear_error(&errinfo);
    k5_mutex_unlock(&g_mechListLock);
    return ((gss_mechanism)((void *)0));
  }
  if (krb5int_get_plugin_func(dl, "gss_mech_initialize", (c2lean_fp_1 *)&sym, &errinfo) == 0) {
    aMech->mech = (*sym)(aMech->mech_type);
  } else {
    k5_clear_error(&errinfo);
    aMech->mech = build_dynamicMech(dl, aMech->mech_type);
    aMech->freeMech = 1;
  }
  if (aMech->mech == ((void *)0)) {
    (void)krb5int_close_plugin(dl);
    k5_mutex_unlock(&g_mechListLock);
    return ((gss_mechanism)((void *)0));
  }
  aMech->dl_handle = dl;
  k5_mutex_unlock(&g_mechListLock);
  return (aMech->mech);
}

c_fn static gss_mech_info searchMechList(gss_const_OID oid) {
  gss_mech_info aMech = g_mechList;
  if (oid == ((gss_OID)0))
    return (aMech);
  while (aMech != ((void *)0)) {
    if ((((aMech->mech_type)->length == (oid)->length) && (memcmp((aMech->mech_type)->elements, (oid)->elements, (aMech->mech_type)->length) == 0)))
      return (aMech);
    aMech = aMech->next;
  }
  return ((gss_mech_info)((void *)0));
}

c_fn static char * skip_whitespace(char * str) {
  while (((*__ctype_b_loc())[(int)((*str))] & (unsigned short)_ISspace))
    str++;
  return str;
}

c_fn static char * delimit_ws(char * str) {
  while (*str != '\x00' && !((*__ctype_b_loc())[(int)((*str))] & (unsigned short)_ISspace))
    str++;
  if (*str != '\x00')
    *str++ = '\x00';
  return skip_whitespace(str);
}

c_fn static char * delimit(char * str, char delimiter) {
  while (*str != '\x00' && *str != delimiter)
    str++;
  if (*str != '\x00')
    *str++ = '\x00';
  return skip_whitespace(str);
}

c_fn static void loadConfigFile(const char * fileName) {
  char * sharedLib;
  char * kernMod;
  char * modOptions;
  char * modType;
  char * oid;
  char * next;
  char buffer[8192];
  char * oidStr;
  FILE * confFile;
  if ((confFile = fopen(fileName, "r")) == ((void *)0)) {
    return;
  }
  (void)memset(buffer, 0, (sizeof((buffer))));
  while (fgets(buffer, 8192, confFile) != ((void *)0)) {
    if (*buffer == '#')
      continue;
    oidStr = buffer;
    oid = delimit_ws(oidStr);
    if (*oid == '\x00')
      continue;
    sharedLib = delimit_ws(oid);
    if (*sharedLib == '\x00')
      continue;
    next = delimit_ws(sharedLib);
    if (*next != '\x00' && *next != '[' && *next != '<') {
      kernMod = next;
      next = delimit_ws(kernMod);
    } else {
      kernMod = ((void *)0);
    }
    if (*next == '[') {
      modOptions = next + 1;
      next = delimit(modOptions, ']');
    } else {
      modOptions = ((void *)0);
    }
    if (*next == '<') {
      modType = next + 1;
      (void)delimit(modType, '>');
    } else {
      modType = ((void *)0);
    }
    addConfigEntry(oidStr, oid, sharedLib, kernMod, modOptions, modType);
  }
  (void)fclose(confFile);
}

c_fn static void addConfigEntry(const char * oidStr, const char * oid, const char * sharedLib, const char * kernMod, const char * modOptions, const char * modType) {
  char sharedPath[8212];
  char * tmpStr;
  gss_OID mechOid;
  gss_mech_info aMech;
  gss_mech_info tmp;
  OM_uint32 minor;
  gss_buffer_desc oidBuf;
  if ((!oid) || (!oidStr)) {
    return;
  }
  oidBuf.value = (void *)oid;
  oidBuf.length = strlen(oid);
  if (generic_gss_str_to_oid(&minor, &oidBuf, &mechOid) != 0) {
    return;
  }
  aMech = searchMechList(mechOid);
  if (aMech && aMech->mech) {
    generic_gss_release_oid(&minor, &mechOid);
    return;
  }
  if (!*sharedLib) {
    generic_gss_release_oid(&minor, &mechOid);
    return;
  }
  if (sharedLib[0] == '/')
    snprintf(sharedPath, (sizeof((sharedPath))), "%s", sharedLib);
  else
    snprintf(sharedPath, (sizeof((sharedPath))), "%s%s", "/usr/local/lib/gss/", sharedLib);
  if (aMech) {
    if (aMech->kmodName) {
      free(aMech->kmodName);
      aMech->kmodName = ((void *)0);
    }
    if (aMech->optionStr) {
      free(aMech->optionStr);
      aMech->optionStr = ((void *)0);
    }
    if ((tmpStr = strdup(sharedPath)) != ((void *)0)) {
      if (aMech->uLibName)
        free(aMech->uLibName);
      aMech->uLibName = tmpStr;
    }
    if (kernMod)
      aMech->kmodName = strdup(kernMod);
    if (modOptions)
      aMech->optionStr = strdup(modOptions);
    generic_gss_release_oid(&minor, &mechOid);
    return;
  }
  aMech = calloc(1, (sizeof(struct gss_mech_config)));
  if (aMech == ((void *)0)) {
    generic_gss_release_oid(&minor, &mechOid);
    return;
  }
  aMech->mech_type = mechOid;
  aMech->uLibName = strdup(sharedPath);
  aMech->mechNameStr = strdup(oidStr);
  aMech->freeMech = 0;
  if (aMech->uLibName == ((void *)0) || aMech->mechNameStr == ((void *)0)) {
    if (aMech->uLibName)
      free(aMech->uLibName);
    if (aMech->mechNameStr)
      free(aMech->mechNameStr);
    generic_gss_release_oid(&minor, &mechOid);
    free(aMech);
    return;
  }
  if (kernMod)
    aMech->kmodName = strdup(kernMod);
  if (modOptions)
    aMech->optionStr = strdup(modOptions);
  if (modType && strcmp(modType, "interposer") == 0)
    aMech->is_interposer = 1;
  tmp = g_mechListTail;
  g_mechListTail = aMech;
  if (tmp != ((void *)0))
    tmp->next = aMech;
  if (g_mechList == ((void *)0))
    g_mechList = aMech;
}

c_tu_end sourceTU

end Krb5.LibGssapiMechglue.GInitialize
