import C99.DSL

set_option maxRecDepth 2000000
set_option maxHeartbeats 0

namespace Krb5.LibGssapiKrb5.AcquireCred

open C99

c_tu_begin sourceTU "src/lib/gssapi/krb5/acquire_cred.c"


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

c_typedef unsigned long size_t;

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

c_pp "extern void __assert_fail(const char *, const char *, unsigned int, const char *) __attribute__((nothrow, cold, noreturn));"
c_proto extern void __assert_fail(const char * __assertion, const char * __file, unsigned int __line, const char * __function);

c_proto extern _Bool __assert_single_arg(_Bool arg0);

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

c_typedef __uint8_t uint8_t;

c_typedef __uint16_t uint16_t;

c_typedef __uint32_t uint32_t;

c_typedef __uint64_t uint64_t;

c_pp "extern long atol(const char *) __attribute__((nothrow, pure, nonnull(1)));"
c_proto extern long atol(const char * __nptr);

c_pp "extern long strtol(const char *restrict, char **restrict, int) __attribute__((nothrow, nonnull(1)));"
c_proto extern long strtol(const char * __nptr, char * * __endptr, int __base);

c_pp "extern long strtol(const char *restrict, char **restrict, int) __asm__(\"__isoc23_strtol\") __attribute__((nonnull(1), nothrow, nonnull(1)));"

c_pp "extern inline long atol(const char *) __attribute__((pure, nonnull(1), gnu_inline, nothrow));"
c_pp "extern inline __attribute__((gnu_inline)) long atol(const char * __nptr) {"
c_pp "  return strtol(__nptr, (char * *)((void *)0), 10);"
c_pp "}"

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

c_pp "extern int snprintf(char *restrict, size_t, const char *restrict, ...) __attribute__((nothrow));"
c_proto extern int snprintf(char * __s, size_t __maxlen, const char * __format, ...);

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

c_pp "extern char * dcgettext(const char *, const char *, int) __attribute__((nothrow));"
c_proto extern char * dcgettext(const char * __domainname, const char * __msgid, int __category);

c_fwd struct _profile_t;

c_typedef uint8_t krb5_octet;

c_typedef int32_t krb5_int32;

c_typedef unsigned int krb5_boolean;

c_typedef unsigned int krb5_kvno;

c_typedef krb5_int32 krb5_addrtype;

c_typedef krb5_int32 krb5_enctype;

c_typedef krb5_int32 krb5_authdatatype;

c_typedef krb5_int32 krb5_preauthtype;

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

c_typedef void * krb5_pointer;

c_struct krb5_principal_data {
  krb5_magic magic;
  krb5_data realm;
  krb5_data * data;
  krb5_int32 length;
  krb5_int32 type;
};

c_typedef struct krb5_principal_data krb5_principal_data;

c_typedef krb5_principal_data * krb5_principal;

c_typedef const krb5_principal_data * krb5_const_principal;

c_struct _krb5_address {
  krb5_magic magic;
  krb5_addrtype addrtype;
  unsigned int length;
  krb5_octet * contents;
};

c_typedef struct _krb5_address krb5_address;

c_fwd struct _krb5_context;

c_typedef struct _krb5_context * krb5_context;

c_fwd struct _krb5_auth_context;

c_typedef struct _krb5_auth_context * krb5_auth_context;

c_struct _krb5_keyblock {
  krb5_magic magic;
  krb5_enctype enctype;
  unsigned int length;
  krb5_octet * contents;
};

c_typedef struct _krb5_keyblock krb5_keyblock;

c_struct _krb5_enc_data {
  krb5_magic magic;
  krb5_enctype enctype;
  krb5_kvno kvno;
  krb5_data ciphertext;
};

c_typedef struct _krb5_enc_data krb5_enc_data;

c_struct _krb5_ticket_times {
  krb5_timestamp authtime;
  krb5_timestamp starttime;
  krb5_timestamp endtime;
  krb5_timestamp renew_till;
};

c_typedef struct _krb5_ticket_times krb5_ticket_times;

c_struct _krb5_authdata {
  krb5_magic magic;
  krb5_authdatatype ad_type;
  unsigned int length;
  krb5_octet * contents;
};

c_typedef struct _krb5_authdata krb5_authdata;

c_struct _krb5_transited {
  krb5_magic magic;
  krb5_octet tr_type;
  krb5_data tr_contents;
};

c_typedef struct _krb5_transited krb5_transited;

c_struct _krb5_enc_tkt_part {
  krb5_magic magic;
  krb5_flags flags;
  krb5_keyblock * session;
  krb5_principal client;
  krb5_transited transited;
  krb5_ticket_times times;
  krb5_address * * caddrs;
  krb5_authdata * * authorization_data;
};

c_typedef struct _krb5_enc_tkt_part krb5_enc_tkt_part;

c_struct _krb5_ticket {
  krb5_magic magic;
  krb5_principal server;
  krb5_enc_data enc_part;
  krb5_enc_tkt_part * enc_part2;
};

c_typedef struct _krb5_ticket krb5_ticket;

c_struct _krb5_creds {
  krb5_magic magic;
  krb5_principal client;
  krb5_principal server;
  krb5_keyblock keyblock;
  krb5_ticket_times times;
  krb5_boolean is_skey;
  krb5_flags ticket_flags;
  krb5_address * * addresses;
  krb5_data ticket;
  krb5_data second_ticket;
  krb5_authdata * * authdata;
};

c_typedef struct _krb5_creds krb5_creds;

c_struct _krb5_ap_req {
  krb5_magic magic;
  krb5_flags ap_options;
  krb5_ticket * ticket;
  krb5_enc_data authenticator;
};

c_typedef struct _krb5_ap_req krb5_ap_req;

c_typedef krb5_pointer krb5_cc_cursor;

c_fwd struct _krb5_ccache;

c_typedef struct _krb5_ccache * krb5_ccache;

c_proto krb5_error_code krb5_cc_close(krb5_context context, krb5_ccache cache);

c_proto krb5_error_code krb5_cc_get_principal(krb5_context context, krb5_ccache cache, krb5_principal * principal);

c_proto krb5_error_code krb5_cc_start_seq_get(krb5_context context, krb5_ccache cache, krb5_cc_cursor * cursor);

c_proto krb5_error_code krb5_cc_next_cred(krb5_context context, krb5_ccache cache, krb5_cc_cursor * cursor, krb5_creds * creds);

c_proto krb5_error_code krb5_cc_end_seq_get(krb5_context context, krb5_ccache cache, krb5_cc_cursor * cursor);

c_proto krb5_error_code krb5_cc_set_flags(krb5_context context, krb5_ccache cache, krb5_flags flags);

c_proto const char * krb5_cc_get_type(krb5_context context, krb5_ccache cache);

c_proto krb5_error_code krb5_cccol_have_content(krb5_context context);

c_proto krb5_error_code krb5_cc_new_unique(krb5_context context, const char * type, const char * hint, krb5_ccache * id);

c_fwd struct krb5_rc_st;

c_typedef struct krb5_rc_st * krb5_rcache;

c_typedef krb5_pointer krb5_kt_cursor;

c_struct krb5_keytab_entry_st {
  krb5_magic magic;
  krb5_principal principal;
  krb5_timestamp timestamp;
  krb5_kvno vno;
  krb5_keyblock key;
};

c_typedef struct krb5_keytab_entry_st krb5_keytab_entry;

c_fwd struct _krb5_kt;

c_typedef struct _krb5_kt * krb5_keytab;

c_proto krb5_error_code krb5_kt_close(krb5_context context, krb5_keytab keytab);

c_proto krb5_error_code krb5_kt_get_entry(krb5_context context, krb5_keytab keytab, krb5_const_principal principal, krb5_kvno vno, krb5_enctype enctype, krb5_keytab_entry * entry);

c_proto krb5_error_code krb5_kt_have_content(krb5_context context, krb5_keytab keytab);

c_proto void krb5_free_context(krb5_context context);

c_proto krb5_error_code krb5_parse_name(krb5_context context, const char * name, krb5_principal * principal_out);

c_proto krb5_error_code krb5_unparse_name(krb5_context context, krb5_const_principal principal, char * * name);

c_proto krb5_boolean krb5_principal_compare(krb5_context context, krb5_const_principal princ1, krb5_const_principal princ2);

c_proto krb5_error_code krb5_get_server_rcache(krb5_context context, const krb5_data * piece, krb5_rcache * rcptr);

c_proto krb5_error_code krb5_build_principal_ext(krb5_context context, krb5_principal * princ, unsigned int rlen, const char * realm, ...);

c_proto krb5_error_code krb5_kt_resolve(krb5_context context, const char * name, krb5_keytab * ktid);

c_proto krb5_error_code krb5_kt_dup(krb5_context context, krb5_keytab in, krb5_keytab * out);

c_proto krb5_error_code krb5_kt_default(krb5_context context, krb5_keytab * id);

c_proto krb5_error_code krb5_kt_client_default(krb5_context context, krb5_keytab * keytab_out);

c_proto krb5_error_code krb5_kt_free_entry(krb5_context context, krb5_keytab_entry * entry);

c_proto krb5_error_code krb5_cc_resolve(krb5_context context, const char * name, krb5_ccache * cache);

c_proto krb5_error_code krb5_cc_dup(krb5_context context, krb5_ccache in, krb5_ccache * out);

c_proto krb5_error_code krb5_cc_default(krb5_context context, krb5_ccache * ccache);

c_proto krb5_error_code krb5_cc_set_config(krb5_context context, krb5_ccache id, krb5_const_principal principal, const char * key, krb5_data * data);

c_proto krb5_boolean krb5_is_config_principal(krb5_context context, krb5_const_principal principal);

c_proto krb5_boolean krb5_cc_support_switch(krb5_context context, const char * type);

c_proto krb5_error_code krb5_cc_cache_match(krb5_context context, krb5_principal client, krb5_ccache * cache_out);

c_proto krb5_error_code krb5_cc_select(krb5_context context, krb5_principal server, krb5_ccache * cache_out, krb5_principal * princ_out);

c_proto void krb5_free_principal(krb5_context context, krb5_principal val);

c_proto void krb5_free_cred_contents(krb5_context context, krb5_creds * val);

c_proto void krb5_free_data_contents(krb5_context context, krb5_data * val);

c_proto krb5_error_code krb5_timeofday(krb5_context context, krb5_timestamp * timeret);

c_struct _krb5_prompt {
  char * prompt;
  int hidden;
  krb5_data * reply;
};

c_typedef struct _krb5_prompt krb5_prompt;

c_typedef krb5_error_code (*krb5_prompter_fct)(krb5_context, void *, const char *, const char *, int, krb5_prompt *);

c_struct _krb5_get_init_creds_opt {
  krb5_flags flags;
  krb5_deltat tkt_life;
  krb5_deltat renew_life;
  int forwardable;
  int proxiable;
  krb5_enctype * etype_list;
  int etype_list_length;
  krb5_address * * address_list;
  krb5_preauthtype * preauth_list;
  int preauth_list_length;
  krb5_data * salt;
};

c_typedef struct _krb5_get_init_creds_opt krb5_get_init_creds_opt;

c_proto krb5_error_code krb5_get_init_creds_opt_alloc(krb5_context context, krb5_get_init_creds_opt * * opt);

c_proto void krb5_get_init_creds_opt_free(krb5_context context, krb5_get_init_creds_opt * opt);

c_proto krb5_error_code krb5_get_init_creds_opt_set_out_ccache(krb5_context context, krb5_get_init_creds_opt * opt, krb5_ccache ccache);

c_proto krb5_error_code krb5_get_init_creds_password(krb5_context context, krb5_creds * creds, krb5_principal client, const char * password, krb5_prompter_fct prompter, void * data, krb5_deltat start_time, const char * in_tkt_service, krb5_get_init_creds_opt * k5_gic_options);

c_proto krb5_error_code krb5_get_init_creds_keytab(krb5_context context, krb5_creds * creds, krb5_principal client, krb5_keytab arg_keytab, krb5_deltat start_time, const char * in_tkt_service, krb5_get_init_creds_opt * k5_gic_options);

c_struct _krb5_verify_init_creds_opt {
  krb5_flags flags;
  int ap_req_nofail;
};

c_typedef struct _krb5_verify_init_creds_opt krb5_verify_init_creds_opt;

c_proto void krb5_verify_init_creds_opt_init(krb5_verify_init_creds_opt * k5_vic_options);

c_proto void krb5_verify_init_creds_opt_set_ap_req_nofail(krb5_verify_init_creds_opt * k5_vic_options, int ap_req_nofail);

c_proto krb5_error_code krb5_verify_init_creds(krb5_context context, krb5_creds * creds, krb5_principal server, krb5_keytab keytab, krb5_ccache * ccache, krb5_verify_init_creds_opt * options);

c_typedef krb5_int32 krb5_prompt_type;

c_proto void krb5_set_error_message(krb5_context ctx, krb5_error_code code, const char * fmt, ...);

c_proto void krb5_clear_error_message(krb5_context ctx);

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

c_proto void krb5int_trace(krb5_context context, const char * fmt, ...);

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

c_proto krb5_error_code krb5int_copy_data_contents_add0(krb5_context arg0, const krb5_data * arg1, krb5_data * arg2);

c_fwd struct plugin_file_handle;

c_struct plugin_dir_handle {
  struct plugin_file_handle * * files;
};

c_typedef krb5_error_code (*authdata_client_plugin_init_proc)(krb5_context, void * *);

c_fwd struct _krb5_authdata_context;

c_typedef void (*authdata_client_plugin_flags_proc)(krb5_context, void *, krb5_authdatatype, krb5_flags *);

c_typedef void (*authdata_client_plugin_fini_proc)(krb5_context, void *);

c_typedef krb5_error_code (*authdata_client_request_init_proc)(krb5_context, struct _krb5_authdata_context *, void *, void * *);

c_typedef void (*authdata_client_request_fini_proc)(krb5_context, struct _krb5_authdata_context *, void *, void *);

c_typedef krb5_error_code (*authdata_client_import_authdata_proc)(krb5_context, struct _krb5_authdata_context *, void *, void *, krb5_authdata * *, krb5_boolean, krb5_const_principal);

c_typedef krb5_error_code (*authdata_client_export_authdata_proc)(krb5_context, struct _krb5_authdata_context *, void *, void *, krb5_flags, krb5_authdata * * *);

c_typedef krb5_error_code (*authdata_client_get_attribute_types_proc)(krb5_context, struct _krb5_authdata_context *, void *, void *, krb5_data * *);

c_typedef krb5_error_code (*authdata_client_get_attribute_proc)(krb5_context, struct _krb5_authdata_context *, void *, void *, const krb5_data *, krb5_boolean *, krb5_boolean *, krb5_data *, krb5_data *, int *);

c_typedef krb5_error_code (*authdata_client_set_attribute_proc)(krb5_context, struct _krb5_authdata_context *, void *, void *, krb5_boolean, const krb5_data *, const krb5_data *);

c_typedef krb5_error_code (*authdata_client_delete_attribute_proc)(krb5_context, struct _krb5_authdata_context *, void *, void *, const krb5_data *);

c_typedef krb5_error_code (*authdata_client_export_internal_proc)(krb5_context, struct _krb5_authdata_context *, void *, void *, krb5_boolean, void * *);

c_typedef void (*authdata_client_free_internal_proc)(krb5_context, struct _krb5_authdata_context *, void *, void *, void *);

c_typedef krb5_error_code (*authdata_client_verify_proc)(krb5_context, struct _krb5_authdata_context *, void *, void *, const krb5_auth_context *, const krb5_keyblock *, const krb5_ap_req *);

c_typedef krb5_error_code (*authdata_client_size_proc)(krb5_context, struct _krb5_authdata_context *, void *, void *, size_t *);

c_typedef krb5_error_code (*authdata_client_externalize_proc)(krb5_context, struct _krb5_authdata_context *, void *, void *, krb5_octet * *, size_t *);

c_typedef krb5_error_code (*authdata_client_internalize_proc)(krb5_context, struct _krb5_authdata_context *, void *, void *, krb5_octet * *, size_t *);

c_typedef krb5_error_code (*authdata_client_copy_proc)(krb5_context, struct _krb5_authdata_context *, void *, void *, void *, void *);

c_struct krb5plugin_authdata_client_ftable_v0 {
  const char * name;
  krb5_authdatatype * ad_type_list;
  authdata_client_plugin_init_proc init;
  authdata_client_plugin_fini_proc fini;
  authdata_client_plugin_flags_proc flags;
  authdata_client_request_init_proc request_init;
  authdata_client_request_fini_proc request_fini;
  authdata_client_get_attribute_types_proc get_attribute_types;
  authdata_client_get_attribute_proc get_attribute;
  authdata_client_set_attribute_proc set_attribute;
  authdata_client_delete_attribute_proc delete_attribute;
  authdata_client_export_authdata_proc export_authdata;
  authdata_client_import_authdata_proc import_authdata;
  authdata_client_export_internal_proc export_internal;
  authdata_client_free_internal_proc free_internal;
  authdata_client_verify_proc verify;
  authdata_client_size_proc size;
  authdata_client_externalize_proc externalize;
  authdata_client_internalize_proc internalize;
  authdata_client_copy_proc copy;
};

c_typedef struct krb5plugin_authdata_client_ftable_v0 krb5plugin_authdata_client_ftable_v0;

c_fwd struct _krb5_authdata_context_module;

c_struct _krb5_authdata_context_module {
  krb5_authdatatype ad_type;
  void * plugin_context;
  authdata_client_plugin_fini_proc client_fini;
  krb5_flags flags;
  krb5plugin_authdata_client_ftable_v0 * ftable;
  authdata_client_request_init_proc client_req_init;
  authdata_client_request_fini_proc client_req_fini;
  const char * name;
  void * request_context;
  void * * request_context_pp;
};

c_struct _krb5_authdata_context {
  krb5_magic magic;
  int n_modules;
  struct _krb5_authdata_context_module * modules;
  struct plugin_dir_handle plugins;
};

c_typedef struct _krb5_authdata_context * krb5_authdata_context;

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

c_proto krb5_error_code krb5int_cc_default(krb5_context arg0, krb5_ccache * arg1);

c_proto krb5_error_code k5_rc_resolve(krb5_context context, const char * name, krb5_rcache * rc_out);

c_proto void k5_rc_close(krb5_context context, krb5_rcache rc);

c_struct _krb5_kt_ops {
  krb5_magic magic;
  char * prefix;
  krb5_error_code (*resolve)(krb5_context, const char *, krb5_keytab *);
  krb5_error_code (*get_name)(krb5_context, krb5_keytab, char *, unsigned int);
  krb5_error_code (*close)(krb5_context, krb5_keytab);
  krb5_error_code (*get)(krb5_context, krb5_keytab, krb5_const_principal, krb5_kvno, krb5_enctype, krb5_keytab_entry *);
  krb5_error_code (*start_seq_get)(krb5_context, krb5_keytab, krb5_kt_cursor *);
  krb5_error_code (*get_next)(krb5_context, krb5_keytab, krb5_keytab_entry *, krb5_kt_cursor *);
  krb5_error_code (*end_get)(krb5_context, krb5_keytab, krb5_kt_cursor *);
  krb5_error_code (*add)(krb5_context, krb5_keytab, krb5_keytab_entry *);
  krb5_error_code (*remove)(krb5_context, krb5_keytab, krb5_keytab_entry *);
};

c_struct _krb5_kt {
  krb5_magic magic;
  const struct _krb5_kt_ops * ops;
  krb5_pointer data;
};

c_proto krb5_error_code k5_kt_get_principal(krb5_context context, krb5_keytab keytab, krb5_principal * princ_out);

c_proto krb5_error_code k5_kt_have_match(krb5_context context, krb5_keytab keytab, krb5_principal mprinc);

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

c_proto void k5_change_error_message_code(krb5_context ctx, krb5_error_code oldcode, krb5_error_code newcode);

c_proto krb5_boolean k5_sname_compare(krb5_context context, krb5_const_principal sname, krb5_const_principal princ);

c_fwd struct gss_name_struct;

c_typedef struct gss_name_struct * gss_name_t;

c_fwd struct gss_cred_id_struct;

c_typedef struct gss_cred_id_struct * gss_cred_id_t;

c_typedef uint32_t gss_uint32;

c_typedef gss_uint32 OM_uint32;

c_struct gss_OID_desc_struct {
  OM_uint32 length;
  void * elements;
};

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

c_typedef int gss_cred_usage_t;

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

c_struct _krb5_gss_name_rec {
  krb5_principal princ;
  char * service;
  char * host;
  int is_cert;
  k5_mutex_t lock;
  krb5_authdata_context ad_context;
};

c_typedef struct _krb5_gss_name_rec krb5_gss_name_rec;

c_typedef struct _krb5_gss_name_rec * krb5_gss_name_t;

c_struct _krb5_gss_cred_id_rec {
  k5_mutex_t lock;
  gss_cred_usage_t usage;
  krb5_gss_name_t name;
  krb5_principal acceptor_mprinc;
  krb5_principal impersonator;
  unsigned int default_identity : 1;
  unsigned int iakerb_mech : 1;
  unsigned int destroy_ccache : 1;
  unsigned int suppress_ci_flags : 1;
  krb5_keytab keytab;
  krb5_rcache rcache;
  krb5_ccache ccache;
  krb5_keytab client_keytab;
  krb5_boolean have_tgt;
  krb5_timestamp expire;
  krb5_timestamp refresh_time;
  krb5_enctype * req_enctypes;
  char * password;
};

c_typedef struct _krb5_gss_cred_id_rec krb5_gss_cred_id_rec;

c_typedef struct _krb5_gss_cred_id_rec * krb5_gss_cred_id_t;

c_global extern k5_mutex_t gssint_krb5_keytab_lock;

c_proto OM_uint32 kg_sync_ccache_name(krb5_context context, OM_uint32 * minor_status);

c_proto OM_uint32 kg_caller_provided_ccache_name(OM_uint32 * minor_status, int * out_caller_provided_name);

c_proto krb5_boolean kg_cred_time_to_refresh(krb5_context context, krb5_gss_cred_id_rec * cred);

c_proto void kg_cred_set_initial_refresh(krb5_context context, krb5_gss_cred_id_rec * cred, krb5_ticket_times * times);

c_proto OM_uint32 kg_cred_resolve(OM_uint32 * minor_status, krb5_context context, gss_cred_id_t cred_handle, gss_name_t target_name);

c_proto OM_uint32 krb5_gss_acquire_cred(OM_uint32 * arg0, gss_name_t arg1, OM_uint32 arg2, gss_OID_set arg3, gss_cred_usage_t arg4, gss_cred_id_t * arg5, gss_OID_set * arg6, OM_uint32 * arg7);

c_proto OM_uint32 iakerb_gss_acquire_cred(OM_uint32 * arg0, gss_name_t arg1, OM_uint32 arg2, gss_OID_set arg3, gss_cred_usage_t arg4, gss_cred_id_t * arg5, gss_OID_set * arg6, OM_uint32 * arg7);

c_proto OM_uint32 krb5_gss_acquire_cred_with_password(OM_uint32 * minor_status, const gss_name_t desired_name, const gss_buffer_t password, OM_uint32 time_req, const gss_OID_set desired_mechs, int cred_usage, gss_cred_id_t * output_cred_handle, gss_OID_set * actual_mechs, OM_uint32 * time_rec);

c_proto OM_uint32 iakerb_gss_acquire_cred_with_password(OM_uint32 * minor_status, const gss_name_t desired_name, const gss_buffer_t password, OM_uint32 time_req, const gss_OID_set desired_mechs, int cred_usage, gss_cred_id_t * output_cred_handle, gss_OID_set * actual_mechs, OM_uint32 * time_rec);

c_proto OM_uint32 iakerb_gss_acquire_cred_from(OM_uint32 * minor_status, const gss_name_t desired_name, OM_uint32 time_req, const gss_OID_set desired_mechs, gss_cred_usage_t cred_usage, gss_const_key_value_set_t cred_store, gss_cred_id_t * output_cred_handle, gss_OID_set * actual_mechs, OM_uint32 * time_rec);

c_proto OM_uint32 krb5_gss_validate_cred_1(OM_uint32 * arg0, gss_cred_id_t arg1, krb5_context arg2);

c_proto krb5_error_code kg_release_cred(krb5_context context, krb5_gss_cred_id_t cred);

c_proto krb5_error_code kg_init_name(krb5_context context, krb5_principal principal, char * service, char * host, krb5_authdata_context ad_context, krb5_flags flags, krb5_gss_name_t * name);

c_proto krb5_error_code kg_duplicate_name(krb5_context context, const krb5_gss_name_t src, krb5_gss_name_t * dst);

c_proto krb5_boolean kg_acceptor_princ(krb5_context context, krb5_gss_name_t name, krb5_principal * princ_out);

c_proto krb5_error_code krb5_gss_init_context(krb5_context * ctxp);

c_proto OM_uint32 gss_krb5int_register_acceptor_identity(OM_uint32 * arg0, const gss_OID arg1, const gss_OID arg2, gss_buffer_t arg3);

c_proto OM_uint32 gss_krb5int_set_cred_rcache(OM_uint32 * arg0, gss_cred_id_t * arg1, const gss_OID arg2, const gss_buffer_t arg3);

c_struct krb5_gss_import_cred_req {
  krb5_ccache id;
  krb5_principal keytab_principal;
  krb5_keytab keytab;
};

c_proto OM_uint32 gss_krb5int_import_cred(OM_uint32 * minor_status, gss_cred_id_t * cred, const gss_OID desired_oid, const gss_buffer_t value);

c_proto OM_uint32 gss_krb5int_initialize_library(void);

c_proto extern void krb5_gss_save_error_info(OM_uint32 minor_code, krb5_context ctx);

c_fn static inline krb5_error_code data_to_gss(krb5_data * input_k5data, gss_buffer_t output_buffer) {
  krb5_error_code code = 0;
  output_buffer->length = input_k5data->length;
  output_buffer->value = input_k5data->data;
  *input_k5data = empty_data();
  return code;
}

c_proto OM_uint32 kg_value_from_cred_store(gss_const_key_value_set_t cred_store, const char * type, const char * * value);

c_proto OM_uint32 krb5_gss_acquire_cred_from(OM_uint32 * arg0, const gss_name_t arg1, OM_uint32 arg2, const gss_OID_set arg3, gss_cred_usage_t arg4, gss_const_key_value_set_t arg5, gss_cred_id_t * arg6, gss_OID_set * arg7, OM_uint32 * arg8);

c_global k5_mutex_t gssint_krb5_keytab_lock = { .__data = { 0, 0, 0, 0, PTHREAD_MUTEX_TIMED_NP, 0, 0, { ((void *)0), ((void *)0) } } };

c_global static char * krb5_gss_keytab = ((void *)0);

c_fn OM_uint32 gss_krb5int_register_acceptor_identity(OM_uint32 * minor_status, const gss_OID desired_mech, const gss_OID desired_object, gss_buffer_t value) {
  char * new = ((void *)0);
  char * old;
  int err;
  err = gss_krb5int_initialize_library();
  if (err != 0)
    return (((OM_uint32)13UL) << 16);
  if (value->value != ((void *)0)) {
    new = strdup((char *)value->value);
    if (new == ((void *)0))
      return (((OM_uint32)13UL) << 16);
  }
  k5_mutex_lock(&gssint_krb5_keytab_lock);
  old = krb5_gss_keytab;
  krb5_gss_keytab = new;
  k5_mutex_unlock(&gssint_krb5_keytab_lock);
  free(old);
  return 0;
}

c_fn static krb5_error_code check_keytab(krb5_context context, krb5_keytab kt, krb5_gss_name_t name, krb5_principal mprinc) {
  krb5_error_code code;
  krb5_keytab_entry ent;
  char * princname;
  if (name->service == ((void *)0)) {
    code = krb5_kt_get_entry(context, kt, name->princ, 0, 0, &ent);
    if (code == 0)
      krb5_kt_free_entry(context, &ent);
    return code;
  }
  if (kt->ops->start_seq_get == ((void *)0))
    return 0;
  code = k5_kt_have_match(context, kt, mprinc);
  if (code == (-1765328203L)) {
    if (krb5_unparse_name(context, mprinc, &princname) == 0) {
      krb5_set_error_message(context, code, dcgettext("mit-krb5", "No key table entry found matching %s", 5), princname);
      free(princname);
    }
  }
  return code;
}

c_fn static OM_uint32 acquire_accept_cred(krb5_context context, OM_uint32 * minor_status, krb5_keytab req_keytab, const char * rcname, krb5_gss_cred_id_rec * cred) {
  OM_uint32 major;
  krb5_error_code code;
  krb5_keytab kt = ((void *)0);
  krb5_rcache rc = ((void *)0);
  ((void)(sizeof((__assert_single_arg(cred->keytab == ((void *)0))))), __c_stmt_expr({ if (cred->keytab == ((void *)0)) { } else __assert_fail("cred->keytab == NULL", "acquire_cred.c", 170, __PRETTY_FUNCTION__); }));
  if (rcname != ((void *)0)) {
    code = k5_rc_resolve(context, rcname, &rc);
    if (code) {
      major = (((OM_uint32)13UL) << 16);
      goto cleanup;
    }
  }
  if (req_keytab != ((void *)0)) {
    code = krb5_kt_dup(context, req_keytab, &kt);
  } else {
    k5_mutex_lock(&gssint_krb5_keytab_lock);
    if (krb5_gss_keytab != ((void *)0)) {
      code = krb5_kt_resolve(context, krb5_gss_keytab, &kt);
      k5_mutex_unlock(&gssint_krb5_keytab_lock);
    } else {
      k5_mutex_unlock(&gssint_krb5_keytab_lock);
      code = krb5_kt_default(context, &kt);
    }
  }
  if (code) {
    major = (((OM_uint32)7UL) << 16);
    goto cleanup;
  }
  if (cred->name != ((void *)0)) {
    code = kg_acceptor_princ(context, cred->name, &cred->acceptor_mprinc);
    if (code) {
      major = (((OM_uint32)13UL) << 16);
      goto cleanup;
    }
    code = check_keytab(context, kt, cred->name, cred->acceptor_mprinc);
    if (code) {
      if (code == (-1765328203L)) {
        k5_change_error_message_code(context, code, (39756033L));
        code = (39756033L);
      }
      major = (((OM_uint32)7UL) << 16);
      goto cleanup;
    }
    if (rc == ((void *)0)) {
      code = krb5_get_server_rcache(context, &cred->name->princ->data[0], &rc);
      if (code) {
        major = (((OM_uint32)13UL) << 16);
        goto cleanup;
      }
    }
  } else {
    code = krb5_kt_have_content(context, kt);
    if (code) {
      major = (((OM_uint32)7UL) << 16);
      goto cleanup;
    }
  }
  cred->keytab = kt;
  kt = ((void *)0);
  cred->rcache = rc;
  rc = ((void *)0);
  major = 0;
  cleanup:
  if (kt != ((void *)0))
    krb5_kt_close(context, kt);
  if (rc != ((void *)0))
    k5_rc_close(context, rc);
  *minor_status = code;
  return major;
}

c_fn static krb5_error_code scan_cc_config(krb5_context context, krb5_gss_cred_id_rec * cred, krb5_const_principal config_princ, const krb5_data * value) {
  krb5_error_code code;
  krb5_data data0 = empty_data();
  if (config_princ->length != 2)
    return 0;
  if (data_eq_string(config_princ->data[1], "proxy_impersonator") && cred->impersonator == ((void *)0)) {
    code = krb5int_copy_data_contents_add0(context, value, &data0);
    if (code)
      return code;
    code = krb5_parse_name(context, data0.data, &cred->impersonator);
    krb5_free_data_contents(context, &data0);
    if (code)
      return code;
  } else
    if (data_eq_string(config_princ->data[1], "refresh_time") && cred->refresh_time == 0) {
      code = krb5int_copy_data_contents_add0(context, value, &data0);
      if (code)
        return code;
      cred->refresh_time = atol(data0.data);
      krb5_free_data_contents(context, &data0);
    }
  return 0;
}

c_fn static krb5_boolean can_get_initial_creds(krb5_context context, krb5_gss_cred_id_rec * cred) {
  krb5_error_code code;
  if (cred->password != ((void *)0))
    return 1;
  if (cred->client_keytab == ((void *)0))
    return 0;
  if (cred->name == ((void *)0))
    return !krb5_kt_have_content(context, cred->client_keytab);
  code = k5_kt_have_match(context, cred->client_keytab, cred->name->princ);
  return code == 0;
}

c_fn static krb5_error_code scan_ccache(krb5_context context, krb5_gss_cred_id_rec * cred, krb5_boolean check_name) {
  krb5_error_code code;
  krb5_ccache ccache = cred->ccache;
  krb5_principal ccache_princ = ((void *)0);
  krb5_principal tgt_princ = ((void *)0);
  krb5_data * realm;
  krb5_cc_cursor cursor;
  krb5_creds creds;
  krb5_timestamp endtime;
  krb5_boolean is_tgt;
  code = krb5_cc_set_flags(context, ccache, 2);
  if (code)
    return code;
  code = krb5_cc_get_principal(context, ccache, &ccache_princ);
  if (code != 0)
    goto cleanup;
  if (cred->name == ((void *)0)) {
    code = kg_init_name(context, ccache_princ, ((void *)0), ((void *)0), ((void *)0), 1, &cred->name);
    if (code)
      goto cleanup;
    ccache_princ = ((void *)0);
  } else {
    if (check_name) {
      if (!k5_sname_compare(context, cred->name->princ, ccache_princ)) {
        code = (39756032L);
        goto cleanup;
      }
    }
    krb5_free_principal(context, cred->name->princ);
    cred->name->princ = ccache_princ;
    ccache_princ = ((void *)0);
  }
  ((void)(sizeof((__assert_single_arg(cred->name->princ != ((void *)0))))), __c_stmt_expr({ if (cred->name->princ != ((void *)0)) { } else __assert_fail("cred->name->princ != NULL", "acquire_cred.c", 395, __PRETTY_FUNCTION__); }));
  realm = (&(cred->name->princ)->realm);
  code = krb5_build_principal_ext(context, &tgt_princ, realm->length, realm->data, 6, "krbtgt", realm->length, realm->data, 0);
  if (code)
    return code;
  code = krb5_cc_start_seq_get(context, ccache, &cursor);
  if (code) {
    krb5_free_principal(context, tgt_princ);
    return code;
  }
  while (!(code = krb5_cc_next_cred(context, ccache, &cursor, &creds))) {
    if (krb5_is_config_principal(context, creds.server)) {
      code = scan_cc_config(context, cred, creds.server, &creds.ticket);
      krb5_free_cred_contents(context, &creds);
      if (code)
        break;
      continue;
    }
    is_tgt = krb5_principal_compare(context, tgt_princ, creds.server);
    endtime = creds.times.endtime;
    krb5_free_cred_contents(context, &creds);
    if (is_tgt)
      cred->have_tgt = 1;
    if (is_tgt || cred->expire == 0)
      cred->expire = endtime;
  }
  krb5_cc_end_seq_get(context, ccache, &cursor);
  if (code && code != (-1765328242L))
    goto cleanup;
  code = 0;
  if (cred->expire == 0 && !can_get_initial_creds(context, cred)) {
    code = (39756044L);
    goto cleanup;
  }
  cleanup:
  (void)krb5_cc_set_flags(context, ccache, 0);
  krb5_free_principal(context, ccache_princ);
  krb5_free_principal(context, tgt_princ);
  return code;
}

c_fn static krb5_error_code get_cache_for_name(krb5_context context, krb5_gss_cred_id_rec * cred) {
  krb5_error_code code;
  krb5_boolean can_get;
  krb5_boolean have_collection;
  krb5_ccache defcc = ((void *)0);
  krb5_principal princ = ((void *)0);
  const char * cctype;
  ((void)(sizeof((__assert_single_arg(cred->name != ((void *)0) && cred->ccache == ((void *)0))))), __c_stmt_expr({ if (cred->name != ((void *)0) && cred->ccache == ((void *)0)) { } else __assert_fail("cred->name != NULL && cred->ccache == NULL", "acquire_cred.c", 455, __PRETTY_FUNCTION__); }));
  can_get = can_get_initial_creds(context, cred);
  code = krb5_cc_cache_match(context, cred->name->princ, &cred->ccache);
  if (code == 0)
    return scan_ccache(context, cred, 0);
  if (code != (-1765328243L) || !can_get)
    return code;
  krb5_clear_error_message(context);
  code = krb5_cc_default(context, &defcc);
  if (code)
    return code;
  cctype = krb5_cc_get_type(context, defcc);
  have_collection = krb5_cc_support_switch(context, cctype);
  if (cred->password != ((void *)0) || !have_collection) {
    if (krb5_cc_get_principal(context, defcc, &princ) == (-1765328189L)) {
      cred->ccache = defcc;
      defcc = ((void *)0);
    }
    krb5_clear_error_message(context);
  }
  if (cred->ccache == ((void *)0)) {
    if (!have_collection) {
      code = (39756032L);
      goto cleanup;
    }
    code = krb5_cc_new_unique(context, cctype, ((void *)0), &cred->ccache);
    if (code)
      goto cleanup;
  }
  cleanup:
  krb5_free_principal(context, princ);
  if (defcc != ((void *)0))
    krb5_cc_close(context, defcc);
  return code;
}

c_fn static krb5_error_code get_name_from_client_keytab(krb5_context context, krb5_gss_cred_id_rec * cred) {
  krb5_error_code code;
  krb5_principal princ;
  ((void)(sizeof((__assert_single_arg(cred->name == ((void *)0))))), __c_stmt_expr({ if (cred->name == ((void *)0)) { } else __assert_fail("cred->name == NULL", "acquire_cred.c", 516, __PRETTY_FUNCTION__); }));
  if (cred->client_keytab == ((void *)0))
    return (-1765328203L);
  code = k5_kt_get_principal(context, cred->client_keytab, &princ);
  if (code)
    return code;
  code = kg_init_name(context, princ, ((void *)0), ((void *)0), ((void *)0), 1, &cred->name);
  if (code) {
    krb5_free_principal(context, princ);
    return code;
  }
  return 0;
}

c_fn static void set_refresh_time(krb5_context context, krb5_ccache ccache, krb5_timestamp refresh_time) {
  char buf[128];
  krb5_data d;
  snprintf(buf, (sizeof((buf))), "%u", (unsigned int)ts2tt(refresh_time));
  d = string2data(buf);
  (void)krb5_cc_set_config(context, ccache, ((void *)0), "refresh_time", &d);
  krb5_clear_error_message(context);
}

c_fn krb5_boolean kg_cred_time_to_refresh(krb5_context context, krb5_gss_cred_id_rec * cred) {
  krb5_timestamp now;
  krb5_timestamp soon;
  if (krb5_timeofday(context, &now))
    return 0;
  soon = ts_incr(now, 30);
  if (cred->refresh_time != 0 && !ts_after(cred->refresh_time, now)) {
    set_refresh_time(context, cred->ccache, soon);
    return 1;
  }
  if (ts_after(soon, cred->expire))
    return 1;
  return 0;
}

c_fn void kg_cred_set_initial_refresh(krb5_context context, krb5_gss_cred_id_rec * cred, krb5_ticket_times * times) {
  krb5_timestamp refresh;
  if (cred->password != ((void *)0))
    return;
  refresh = ts_incr(times->starttime, ts_delta(times->endtime, times->starttime) / 2);
  set_refresh_time(context, cred->ccache, refresh);
}

c_struct verify_params {
  krb5_principal princ;
  krb5_keytab keytab;
};

c_fn static krb5_error_code verify_initial_cred(krb5_context context, krb5_creds * creds, const struct verify_params * verify) {
  krb5_verify_init_creds_opt vopts;
  krb5_verify_init_creds_opt_init(&vopts);
  krb5_verify_init_creds_opt_set_ap_req_nofail(&vopts, 1);
  return krb5_verify_init_creds(context, creds, verify->princ, verify->keytab, ((void *)0), &vopts);
}

c_fn static krb5_error_code get_initial_cred(krb5_context context, const struct verify_params * verify, krb5_gss_cred_id_rec * cred) {
  krb5_error_code code;
  krb5_get_init_creds_opt * opt = ((void *)0);
  krb5_creds creds = {
    0, 0, 0, { 0 }, { 0 }, 0, 0, 0,
    { 0 }, { 0 }, 0
  };
  code = krb5_get_init_creds_opt_alloc(context, &opt);
  if (code)
    return code;
  code = krb5_get_init_creds_opt_set_out_ccache(context, opt, cred->ccache);
  if (code)
    goto cleanup;
  if (cred->password != ((void *)0)) {
    code = krb5_get_init_creds_password(context, &creds, cred->name->princ, cred->password, ((void *)0), ((void *)0), 0, ((void *)0), opt);
  } else
    if (cred->client_keytab != ((void *)0)) {
      code = krb5_get_init_creds_keytab(context, &creds, cred->name->princ, cred->client_keytab, 0, ((void *)0), opt);
    } else {
      code = (-1765328203L);
    }
  if (code)
    goto cleanup;
  if (cred->password != ((void *)0) && verify != ((void *)0)) {
    code = verify_initial_cred(context, &creds, verify);
    if (code)
      goto cleanup;
  }
  kg_cred_set_initial_refresh(context, cred, &creds.times);
  cred->have_tgt = 1;
  cred->expire = creds.times.endtime;
  krb5_free_principal(context, cred->name->princ);
  cred->name->princ = creds.client;
  creds.client = ((void *)0);
  cleanup:
  krb5_free_cred_contents(context, &creds);
  krb5_get_init_creds_opt_free(context, opt);
  return code;
}

c_fn static krb5_error_code maybe_get_initial_cred(krb5_context context, const struct verify_params * verify, krb5_gss_cred_id_rec * cred) {
  krb5_error_code code;
  if (cred->name == ((void *)0) || cred->iakerb_mech)
    return 0;
  if (cred->expire == 0 || kg_cred_time_to_refresh(context, cred)) {
    code = get_initial_cred(context, verify, cred);
    if (code && cred->expire == 0)
      return code;
    krb5_clear_error_message(context);
  }
  return 0;
}

c_fn static OM_uint32 acquire_init_cred(krb5_context context, OM_uint32 * minor_status, krb5_ccache req_ccache, gss_buffer_t password, krb5_keytab client_keytab, const struct verify_params * verify, krb5_gss_cred_id_rec * cred) {
  krb5_error_code code;
  krb5_data pwdata;
  krb5_data pwcopy;
  int caller_ccname = 0;
  if (((kg_sync_ccache_name(context, minor_status)) & ((((OM_uint32)255UL) << 24) | (((OM_uint32)255UL) << 16))))
    return (((OM_uint32)13UL) << 16);
  if (((kg_caller_provided_ccache_name(minor_status, &caller_ccname)) & ((((OM_uint32)255UL) << 24) | (((OM_uint32)255UL) << 16))))
    return (((OM_uint32)13UL) << 16);
  if (password != ((gss_buffer_t)0)) {
    pwdata = make_data(password->value, password->length);
    code = krb5int_copy_data_contents_add0(context, &pwdata, &pwcopy);
    if (code)
      goto error;
    cred->password = pwcopy.data;
    ((void)(sizeof((__assert_single_arg(req_ccache == ((void *)0))))), __c_stmt_expr({ if (req_ccache == ((void *)0)) { } else __assert_fail("req_ccache == NULL", "acquire_cred.c", 706, __PRETTY_FUNCTION__); }));
    code = krb5_cc_new_unique(context, "MEMORY", ((void *)0), &cred->ccache);
    if (code)
      goto error;
    cred->destroy_ccache = 1;
  } else
    if (req_ccache != ((void *)0)) {
      code = krb5_cc_dup(context, req_ccache, &cred->ccache);
      if (code)
        goto error;
    } else
      if (caller_ccname) {
        code = krb5int_cc_default(context, &cred->ccache);
        if (code)
          goto error;
      }
  if (client_keytab != ((void *)0)) {
    code = krb5_kt_dup(context, client_keytab, &cred->client_keytab);
  } else {
    code = krb5_kt_client_default(context, &cred->client_keytab);
    if (code) {
      do {
        if (context->trace_callback != ((void *)0))
          krb5int_trace(context, "Unable to resolve default client keytab: {kerr}", code);
      } while (0);
      krb5_clear_error_message(context);
      code = 0;
    }
  }
  if (code)
    goto error;
  if (cred->ccache != ((void *)0)) {
    code = scan_ccache(context, cred, 1);
    if (code == (-1765328189L)) {
      if (cred->name == ((void *)0)) {
        if (!get_name_from_client_keytab(context, cred))
          code = 0;
      } else
        if (can_get_initial_creds(context, cred)) {
          code = 0;
        }
    }
    if (code)
      goto error;
  } else
    if (cred->name != ((void *)0)) {
      code = get_cache_for_name(context, cred);
      if (code)
        goto error;
    }
  if (cred->name == ((void *)0) && !can_get_initial_creds(context, cred)) {
    code = krb5_cccol_have_content(context);
    if (code)
      goto error;
  }
  code = maybe_get_initial_cred(context, verify, cred);
  if (code)
    goto error;
  *minor_status = 0;
  return 0;
  error:
  *minor_status = code;
  return (((OM_uint32)7UL) << 16);
}

c_fn static OM_uint32 acquire_cred_context(krb5_context context, OM_uint32 * minor_status, gss_name_t desired_name, gss_buffer_t password, OM_uint32 time_req, gss_cred_usage_t cred_usage, krb5_ccache ccache, krb5_keytab client_keytab, krb5_keytab keytab, const char * rcname, const struct verify_params * verify, krb5_boolean iakerb, gss_cred_id_t * output_cred_handle, OM_uint32 * time_rec) {
  krb5_gss_cred_id_t cred = ((void *)0);
  krb5_gss_name_t name = (krb5_gss_name_t)desired_name;
  OM_uint32 ret;
  krb5_error_code code = 0;
  *output_cred_handle = ((gss_cred_id_t)0);
  if (time_rec)
    *time_rec = 0;
  cred = k5alloc((sizeof(krb5_gss_cred_id_rec)), &code);
  if (cred == ((void *)0))
    goto krb_error_out;
  cred->usage = cred_usage;
  cred->name = ((void *)0);
  cred->impersonator = ((void *)0);
  cred->iakerb_mech = iakerb;
  cred->default_identity = (name == ((void *)0));
  cred->keytab = ((void *)0);
  cred->destroy_ccache = 0;
  cred->suppress_ci_flags = 0;
  cred->ccache = ((void *)0);
  code = k5_mutex_init(&cred->lock);
  if (code)
    goto krb_error_out;
  switch (cred_usage) {
  case 1:
  case 2:
  case 0:
    break;
  default:
    ret = (((OM_uint32)13UL) << 16);
  *minor_status = (OM_uint32)(-2045022969L);
  goto error_out;
  }
  if (name != ((void *)0)) {
    code = kg_duplicate_name(context, name, &cred->name);
    if (code)
      goto krb_error_out;
  }
  if (cred_usage == 2 || cred_usage == 0) {
    ret = acquire_accept_cred(context, minor_status, keytab, rcname, cred);
    if (ret != 0)
      goto error_out;
  }
  if (cred_usage == 1 || cred_usage == 0) {
    ret = acquire_init_cred(context, minor_status, ccache, password, client_keytab, verify, cred);
    if (ret != 0)
      goto error_out;
  }
  ((void)(sizeof((__assert_single_arg(cred->default_identity || cred->name != ((void *)0))))), __c_stmt_expr({ if (cred->default_identity || cred->name != ((void *)0)) { } else __assert_fail("cred->default_identity || cred->name != NULL", "acquire_cred.c", 862, __PRETTY_FUNCTION__); }));
  if (cred_usage == 2) {
    if (time_rec)
      *time_rec = ((OM_uint32)4294967295UL);
  } else {
    krb5_timestamp now;
    code = krb5_timeofday(context, &now);
    if (code != 0)
      goto krb_error_out;
    if (time_rec) {
      ret = kg_cred_resolve(minor_status, context, (gss_cred_id_t)cred, ((gss_name_t)0));
      if (((ret) & ((((OM_uint32)255UL) << 24) | (((OM_uint32)255UL) << 16))))
        goto error_out;
      *time_rec = ts_interval(now, cred->expire);
      k5_mutex_unlock(&cred->lock);
    }
  }
  *minor_status = 0;
  *output_cred_handle = (gss_cred_id_t)cred;
  return 0;
  krb_error_out:
  *minor_status = code;
  ret = (((OM_uint32)13UL) << 16);
  error_out:
  kg_release_cred(context, cred);
  krb5_gss_save_error_info(*minor_status, context);
  return ret;
}

c_fn static OM_uint32 acquire_cred(OM_uint32 * minor_status, gss_name_t desired_name, gss_buffer_t password, OM_uint32 time_req, gss_cred_usage_t cred_usage, krb5_ccache ccache, krb5_keytab keytab, krb5_boolean iakerb, gss_cred_id_t * output_cred_handle, OM_uint32 * time_rec) {
  krb5_context context = ((void *)0);
  krb5_error_code code = 0;
  OM_uint32 ret;
  code = gss_krb5int_initialize_library();
  if (code) {
    *minor_status = code;
    ret = (((OM_uint32)13UL) << 16);
    goto out;
  }
  code = krb5_gss_init_context(&context);
  if (code) {
    *minor_status = code;
    ret = (((OM_uint32)13UL) << 16);
    goto out;
  }
  ret = acquire_cred_context(context, minor_status, desired_name, password, time_req, cred_usage, ccache, ((void *)0), keytab, ((void *)0), ((void *)0), iakerb, output_cred_handle, time_rec);
  out:
  krb5_free_context(context);
  return ret;
}

c_fn OM_uint32 kg_cred_resolve(OM_uint32 * minor_status, krb5_context context, gss_cred_id_t cred_handle, gss_name_t target_name) {
  OM_uint32 maj;
  krb5_error_code code;
  krb5_gss_cred_id_t cred = (krb5_gss_cred_id_t)cred_handle;
  krb5_gss_name_t tname = (krb5_gss_name_t)target_name;
  krb5_principal client_princ;
  *minor_status = 0;
  maj = krb5_gss_validate_cred_1(minor_status, cred_handle, context);
  if (maj != 0)
    return maj;
  ((void)(&cred->lock));
  if (cred->usage == 2 || cred->name != ((void *)0))
    return 0;
  ((void)(sizeof((__assert_single_arg(cred->ccache == ((void *)0))))), __c_stmt_expr({ if (cred->ccache == ((void *)0)) { } else __assert_fail("cred->ccache == NULL", "acquire_cred.c", 963, __PRETTY_FUNCTION__); }));
  if (tname != ((void *)0)) {
    code = krb5_cc_select(context, tname->princ, &cred->ccache, &client_princ);
    if (code && code != (-1765328243L))
      goto kerr;
    if (client_princ != ((void *)0)) {
      code = kg_init_name(context, client_princ, ((void *)0), ((void *)0), ((void *)0), 1, &cred->name);
      if (code) {
        krb5_free_principal(context, client_princ);
        goto kerr;
      }
    }
    if (cred->ccache != ((void *)0)) {
      code = scan_ccache(context, cred, 0);
      if (code)
        goto kerr;
    }
  }
  if (cred->name == ((void *)0)) {
    code = krb5int_cc_default(context, &cred->ccache);
    if (code)
      goto kerr;
    code = scan_ccache(context, cred, 0);
    if (code == (-1765328189L)) {
      krb5_cc_close(context, cred->ccache);
      cred->ccache = ((void *)0);
    } else
      if (code) {
        goto kerr;
      }
  }
  if (cred->name == ((void *)0)) {
    code = get_name_from_client_keytab(context, cred);
    if (code) {
      code = (39756044L);
      goto kerr;
    }
  }
  if (cred->name != ((void *)0) && cred->ccache == ((void *)0)) {
    code = get_cache_for_name(context, cred);
    if (code)
      goto kerr;
  }
  code = maybe_get_initial_cred(context, ((void *)0), cred);
  if (code)
    goto kerr;
  return 0;
  kerr:
  k5_mutex_unlock(&cred->lock);
  krb5_gss_save_error_info(code, context);
  *minor_status = code;
  return (((OM_uint32)7UL) << 16);
}

c_fn OM_uint32 gss_krb5int_set_cred_rcache(OM_uint32 * minor_status, gss_cred_id_t * cred_handle, const gss_OID desired_oid, const gss_buffer_t value) {
  krb5_gss_cred_id_t cred;
  krb5_error_code code;
  krb5_context context;
  krb5_rcache rcache;
  ((void)(sizeof((__assert_single_arg(value->length == (sizeof((rcache))))))), __c_stmt_expr({ if (value->length == (sizeof((rcache)))) { } else __assert_fail("value->length == sizeof(rcache)", "acquire_cred.c", 1044, __PRETTY_FUNCTION__); }));
  if (value->length != (sizeof((rcache))))
    return (((OM_uint32)13UL) << 16);
  rcache = (krb5_rcache)value->value;
  cred = (krb5_gss_cred_id_t)*cred_handle;
  code = krb5_gss_init_context(&context);
  if (code) {
    *minor_status = code;
    return (((OM_uint32)13UL) << 16);
  }
  if (cred->rcache != ((void *)0))
    k5_rc_close(context, cred->rcache);
  cred->rcache = rcache;
  krb5_free_context(context);
  *minor_status = 0;
  return 0;
}

c_fn OM_uint32 krb5_gss_acquire_cred(OM_uint32 * minor_status, gss_name_t desired_name, OM_uint32 time_req, gss_OID_set desired_mechs, gss_cred_usage_t cred_usage, gss_cred_id_t * output_cred_handle, gss_OID_set * actual_mechs, OM_uint32 * time_rec) {
  return acquire_cred(minor_status, desired_name, ((void *)0), time_req, cred_usage, ((void *)0), ((void *)0), 0, output_cred_handle, time_rec);
}

c_fn OM_uint32 iakerb_gss_acquire_cred(OM_uint32 * minor_status, gss_name_t desired_name, OM_uint32 time_req, gss_OID_set desired_mechs, gss_cred_usage_t cred_usage, gss_cred_id_t * output_cred_handle, gss_OID_set * actual_mechs, OM_uint32 * time_rec) {
  return acquire_cred(minor_status, desired_name, ((void *)0), time_req, cred_usage, ((void *)0), ((void *)0), 1, output_cred_handle, time_rec);
}

c_fn OM_uint32 krb5_gss_acquire_cred_with_password(OM_uint32 * minor_status, const gss_name_t desired_name, const gss_buffer_t password, OM_uint32 time_req, const gss_OID_set desired_mechs, int cred_usage, gss_cred_id_t * output_cred_handle, gss_OID_set * actual_mechs, OM_uint32 * time_rec) {
  return acquire_cred(minor_status, desired_name, password, time_req, cred_usage, ((void *)0), ((void *)0), 0, output_cred_handle, time_rec);
}

c_fn OM_uint32 iakerb_gss_acquire_cred_with_password(OM_uint32 * minor_status, const gss_name_t desired_name, const gss_buffer_t password, OM_uint32 time_req, const gss_OID_set desired_mechs, int cred_usage, gss_cred_id_t * output_cred_handle, gss_OID_set * actual_mechs, OM_uint32 * time_rec) {
  return acquire_cred(minor_status, desired_name, password, time_req, cred_usage, ((void *)0), ((void *)0), 1, output_cred_handle, time_rec);
}

c_fn OM_uint32 gss_krb5int_import_cred(OM_uint32 * minor_status, gss_cred_id_t * cred_handle, const gss_OID desired_oid, const gss_buffer_t value) {
  struct krb5_gss_import_cred_req * req;
  krb5_gss_name_rec name;
  OM_uint32 time_rec;
  krb5_error_code code;
  gss_cred_usage_t usage;
  gss_name_t desired_name = ((gss_name_t)0);
  ((void)(sizeof((__assert_single_arg(value->length == (sizeof((*req))))))), __c_stmt_expr({ if (value->length == (sizeof((*req)))) { } else __assert_fail("value->length == sizeof(*req)", "acquire_cred.c", 1141, __PRETTY_FUNCTION__); }));
  if (value->length != (sizeof((*req))))
    return (((OM_uint32)13UL) << 16);
  req = (struct krb5_gss_import_cred_req *)value->value;
  if (req->id != ((void *)0)) {
    usage = (req->keytab != ((void *)0)) ? 0 : 1;
  } else
    if (req->keytab != ((void *)0)) {
      usage = 2;
    } else {
      *minor_status = 22;
      return (((OM_uint32)13UL) << 16);
    }
  if (req->keytab_principal != ((void *)0)) {
    memset(&name, 0, (sizeof((name))));
    code = k5_mutex_init(&name.lock);
    if (code != 0) {
      *minor_status = code;
      return (((OM_uint32)13UL) << 16);
    }
    name.princ = req->keytab_principal;
    desired_name = (gss_name_t)&name;
  }
  code = acquire_cred(minor_status, desired_name, ((void *)0), ((OM_uint32)4294967295UL), usage, req->id, req->keytab, 0, cred_handle, &time_rec);
  if (req->keytab_principal != ((void *)0))
    (k5_os_mutex_destroy(&name.lock));
  return code;
}

c_fn static OM_uint32 acquire_cred_from(OM_uint32 * minor_status, const gss_name_t desired_name, OM_uint32 time_req, const gss_OID_set desired_mechs, gss_cred_usage_t cred_usage, gss_const_key_value_set_t cred_store, krb5_boolean iakerb, gss_cred_id_t * output_cred_handle, gss_OID_set * actual_mechs, OM_uint32 * time_rec) {
  krb5_context context = ((void *)0);
  krb5_error_code code = 0;
  krb5_keytab client_keytab = ((void *)0);
  krb5_keytab keytab = ((void *)0);
  krb5_ccache ccache = ((void *)0);
  krb5_principal verify_princ = ((void *)0);
  const char * rcname;
  const char * value;
  struct verify_params vparams = { ((void *)0), 0 };
  const struct verify_params * verify = ((void *)0);
  gss_buffer_desc pwbuf;
  gss_buffer_t password = ((void *)0);
  OM_uint32 ret;
  code = gss_krb5int_initialize_library();
  if (code) {
    *minor_status = code;
    ret = (((OM_uint32)13UL) << 16);
    goto out;
  }
  code = krb5_gss_init_context(&context);
  if (code) {
    *minor_status = code;
    ret = (((OM_uint32)13UL) << 16);
    goto out;
  }
  ret = kg_value_from_cred_store(cred_store, "ccache", &value);
  if (((ret) & ((((OM_uint32)255UL) << 24) | (((OM_uint32)255UL) << 16))))
    goto out;
  if (value) {
    code = krb5_cc_resolve(context, value, &ccache);
    if (code != 0) {
      *minor_status = code;
      ret = (((OM_uint32)7UL) << 16);
      goto out;
    }
  }
  ret = kg_value_from_cred_store(cred_store, "client_keytab", &value);
  if (((ret) & ((((OM_uint32)255UL) << 24) | (((OM_uint32)255UL) << 16))))
    goto out;
  if (value) {
    code = krb5_kt_resolve(context, value, &client_keytab);
    if (code != 0) {
      *minor_status = code;
      ret = (((OM_uint32)7UL) << 16);
      goto out;
    }
  }
  ret = kg_value_from_cred_store(cred_store, "keytab", &value);
  if (((ret) & ((((OM_uint32)255UL) << 24) | (((OM_uint32)255UL) << 16))))
    goto out;
  if (value) {
    code = krb5_kt_resolve(context, value, &keytab);
    if (code != 0) {
      *minor_status = code;
      ret = (((OM_uint32)7UL) << 16);
      goto out;
    }
  }
  ret = kg_value_from_cred_store(cred_store, "rcache", &rcname);
  if (((ret) & ((((OM_uint32)255UL) << 24) | (((OM_uint32)255UL) << 16))))
    goto out;
  ret = kg_value_from_cred_store(cred_store, "password", &value);
  if (((ret) & ((((OM_uint32)255UL) << 24) | (((OM_uint32)255UL) << 16))))
    goto out;
  if (value) {
    if (desired_name == ((gss_name_t)0)) {
      ret = (((OM_uint32)2UL) << 16);
      goto out;
    }
    if (cred_usage == 2 || ccache != ((void *)0) || client_keytab != ((void *)0)) {
      *minor_status = (OM_uint32)(-2045022969L);
      ret = (((OM_uint32)13UL) << 16);
      goto out;
    }
    pwbuf.length = strlen(value);
    pwbuf.value = (void *)value;
    password = &pwbuf;
  }
  ret = kg_value_from_cred_store(cred_store, "verify", &value);
  if (((ret) & ((((OM_uint32)255UL) << 24) | (((OM_uint32)255UL) << 16))))
    goto out;
  if (value != ((void *)0)) {
    if (iakerb || password == ((void *)0)) {
      *minor_status = (-2045022969L);
      ret = (((OM_uint32)13UL) << 16);
      goto out;
    }
    if (*value != '\x00') {
      code = krb5_parse_name(context, value, &verify_princ);
      if (code != 0) {
        *minor_status = code;
        ret = (((OM_uint32)13UL) << 16);
        goto out;
      }
    }
    vparams.princ = verify_princ;
    vparams.keytab = keytab;
    verify = &vparams;
  }
  ret = acquire_cred_context(context, minor_status, desired_name, password, time_req, cred_usage, ccache, client_keytab, keytab, rcname, verify, iakerb, output_cred_handle, time_rec);
  out:
  if (ccache != ((void *)0))
    krb5_cc_close(context, ccache);
  if (client_keytab != ((void *)0))
    krb5_kt_close(context, client_keytab);
  if (keytab != ((void *)0))
    krb5_kt_close(context, keytab);
  krb5_free_principal(context, verify_princ);
  krb5_free_context(context);
  return ret;
}

c_fn OM_uint32 krb5_gss_acquire_cred_from(OM_uint32 * minor_status, const gss_name_t desired_name, OM_uint32 time_req, const gss_OID_set desired_mechs, gss_cred_usage_t cred_usage, gss_const_key_value_set_t cred_store, gss_cred_id_t * output_cred_handle, gss_OID_set * actual_mechs, OM_uint32 * time_rec) {
  return acquire_cred_from(minor_status, desired_name, time_req, desired_mechs, cred_usage, cred_store, 0, output_cred_handle, actual_mechs, time_rec);
}

c_fn OM_uint32 iakerb_gss_acquire_cred_from(OM_uint32 * minor_status, const gss_name_t desired_name, OM_uint32 time_req, const gss_OID_set desired_mechs, gss_cred_usage_t cred_usage, gss_const_key_value_set_t cred_store, gss_cred_id_t * output_cred_handle, gss_OID_set * actual_mechs, OM_uint32 * time_rec) {
  return acquire_cred_from(minor_status, desired_name, time_req, desired_mechs, cred_usage, cred_store, 1, output_cred_handle, actual_mechs, time_rec);
}

c_tu_end sourceTU

end Krb5.LibGssapiKrb5.AcquireCred
