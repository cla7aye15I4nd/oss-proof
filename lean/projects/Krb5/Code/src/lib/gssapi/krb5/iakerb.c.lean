import C99.DSL

set_option maxRecDepth 2000000
set_option maxHeartbeats 0

namespace Krb5.LibGssapiKrb5.Iakerb

open C99

c_tu_begin sourceTU "src/lib/gssapi/krb5/iakerb.c"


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

c_typedef uint32_t krb5_ui_4;

c_typedef unsigned int krb5_boolean;

c_typedef unsigned int krb5_kvno;

c_typedef krb5_int32 krb5_addrtype;

c_typedef krb5_int32 krb5_enctype;

c_typedef krb5_int32 krb5_cksumtype;

c_typedef krb5_int32 krb5_authdatatype;

c_typedef krb5_int32 krb5_keyusage;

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

c_proto krb5_const_principal krb5_anonymous_principal(void);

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

c_fwd struct krb5_key_st;

c_typedef struct krb5_key_st * krb5_key;

c_struct _krb5_checksum {
  krb5_magic magic;
  krb5_cksumtype checksum_type;
  unsigned int length;
  krb5_octet * contents;
};

c_typedef struct _krb5_checksum krb5_checksum;

c_struct _krb5_enc_data {
  krb5_magic magic;
  krb5_enctype enctype;
  krb5_kvno kvno;
  krb5_data ciphertext;
};

c_typedef struct _krb5_enc_data krb5_enc_data;

c_proto krb5_error_code krb5_k_make_checksum(krb5_context context, krb5_cksumtype cksumtype, krb5_key key, krb5_keyusage usage, const krb5_data * input, krb5_checksum * cksum);

c_proto krb5_error_code krb5_k_verify_checksum(krb5_context context, krb5_key key, krb5_keyusage usage, const krb5_data * data, const krb5_checksum * cksum, krb5_boolean * valid);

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

c_struct _krb5_error {
  krb5_magic magic;
  krb5_timestamp ctime;
  krb5_int32 cusec;
  krb5_int32 susec;
  krb5_timestamp stime;
  krb5_ui_4 error;
  krb5_principal client;
  krb5_principal server;
  krb5_data text;
  krb5_data e_data;
};

c_typedef struct _krb5_error krb5_error;

c_struct _krb5_ap_req {
  krb5_magic magic;
  krb5_flags ap_options;
  krb5_ticket * ticket;
  krb5_enc_data authenticator;
};

c_typedef struct _krb5_ap_req krb5_ap_req;

c_fwd struct _krb5_ccache;

c_typedef struct _krb5_ccache * krb5_ccache;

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

c_proto void krb5_free_context(krb5_context context);

c_proto krb5_error_code krb5_get_credentials(krb5_context context, krb5_flags options, krb5_ccache ccache, krb5_creds * in_creds, krb5_creds * * out_creds);

c_proto krb5_error_code krb5_mk_error(krb5_context context, const krb5_error * dec_err, krb5_data * enc_err);

c_proto krb5_error_code krb5_rd_error(krb5_context context, const krb5_data * enc_errbuf, krb5_error * * dec_error);

c_proto void krb5_free_authdata(krb5_context context, krb5_authdata * * val);

c_proto void krb5_free_error(krb5_context context, krb5_error * val);

c_proto void krb5_free_creds(krb5_context context, krb5_creds * val);

c_proto void krb5_free_checksum_contents(krb5_context context, krb5_checksum * val);

c_proto void krb5_free_data(krb5_context context, krb5_data * val);

c_proto void krb5_free_data_contents(krb5_context context, krb5_data * val);

c_proto krb5_error_code krb5_timeofday(krb5_context context, krb5_timestamp * timeret);

c_proto krb5_error_code krb5_get_default_realm(krb5_context context, char * * lrealm);

c_proto void krb5_free_default_realm(krb5_context context, char * lrealm);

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

c_proto void krb5_get_init_creds_opt_set_tkt_life(krb5_get_init_creds_opt * opt, krb5_deltat tkt_life);

c_proto krb5_error_code krb5_get_init_creds_opt_set_out_ccache(krb5_context context, krb5_get_init_creds_opt * opt, krb5_ccache ccache);

c_fwd struct _krb5_init_creds_context;

c_typedef struct _krb5_init_creds_context * krb5_init_creds_context;

c_proto void krb5_init_creds_free(krb5_context context, krb5_init_creds_context ctx);

c_proto krb5_error_code krb5_init_creds_init(krb5_context context, krb5_principal client, krb5_prompter_fct prompter, void * data, krb5_deltat start_time, krb5_get_init_creds_opt * options, krb5_init_creds_context * ctx);

c_proto krb5_error_code krb5_init_creds_set_keytab(krb5_context context, krb5_init_creds_context ctx, krb5_keytab keytab);

c_proto krb5_error_code krb5_init_creds_step(krb5_context context, krb5_init_creds_context ctx, krb5_data * in, krb5_data * out, krb5_data * realm, unsigned int * flags);

c_proto krb5_error_code krb5_init_creds_set_password(krb5_context context, krb5_init_creds_context ctx, const char * password);

c_proto krb5_error_code krb5_init_creds_get_times(krb5_context context, krb5_init_creds_context ctx, krb5_ticket_times * times);

c_fwd struct _krb5_tkt_creds_context;

c_typedef struct _krb5_tkt_creds_context * krb5_tkt_creds_context;

c_proto krb5_error_code krb5_tkt_creds_init(krb5_context context, krb5_ccache ccache, krb5_creds * creds, krb5_flags options, krb5_tkt_creds_context * ctx);

c_proto void krb5_tkt_creds_free(krb5_context context, krb5_tkt_creds_context ctx);

c_proto krb5_error_code krb5_tkt_creds_step(krb5_context context, krb5_tkt_creds_context ctx, krb5_data * in, krb5_data * out, krb5_data * realm, unsigned int * flags);

c_proto krb5_error_code krb5_tkt_creds_get_times(krb5_context context, krb5_tkt_creds_context ctx, krb5_ticket_times * times);

c_typedef krb5_int32 krb5_prompt_type;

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

c_proto krb5_error_code krb5_sendto_kdc(krb5_context arg0, const krb5_data * arg1, const krb5_data * arg2, krb5_data * arg3, int * arg4, int arg5);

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

c_struct _krb5_os_context {
  krb5_magic magic;
  krb5_int32 time_offset;
  krb5_int32 usec_offset;
  krb5_int32 os_flags;
  char * default_ccname;
};

c_struct _krb5_iakerb_header {
  krb5_data target_realm;
  krb5_data * cookie;
};

c_typedef struct _krb5_iakerb_header krb5_iakerb_header;

c_struct _krb5_iakerb_finished {
  krb5_checksum checksum;
};

c_typedef struct _krb5_iakerb_finished krb5_iakerb_finished;

c_proto void krb5_free_iakerb_header(krb5_context arg0, krb5_iakerb_header * arg1);

c_proto void krb5_free_iakerb_finished(krb5_context arg0, krb5_iakerb_finished * arg1);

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

c_proto krb5_error_code krb5_authdata_export_authdata(krb5_context kcontext, krb5_authdata_context context, krb5_flags usage, krb5_authdata * * * pauthdata);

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

c_proto krb5_error_code encode_krb5_iakerb_header(const krb5_iakerb_header * arg0, krb5_data * * arg1);

c_proto krb5_error_code encode_krb5_iakerb_finished(const krb5_iakerb_finished * arg0, krb5_data * * arg1);

c_proto krb5_error_code decode_krb5_error(const krb5_data * output, krb5_error * * rep);

c_proto krb5_error_code decode_krb5_iakerb_header(const krb5_data * arg0, krb5_iakerb_header * * arg1);

c_proto krb5_error_code decode_krb5_iakerb_finished(const krb5_data * arg0, krb5_iakerb_finished * * arg1);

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

c_fwd struct g_seqnum_state_st;

c_typedef struct g_seqnum_state_st * g_seqnum_state;

c_proto unsigned int gssint_g_token_size(const gss_OID_desc * mech, unsigned int body_size);

c_proto void gssint_g_make_token_header(struct k5buf * buf, const gss_OID_desc * mech, size_t body_size, int tok_type);

c_proto int gssint_g_verify_token_header(struct k5input * in, gss_const_OID expected_mech);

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

c_global extern const gss_OID gss_mech_iakerb;

c_struct _krb5_gss_name_rec {
  krb5_principal princ;
  char * service;
  char * host;
  int is_cert;
  k5_mutex_t lock;
  krb5_authdata_context ad_context;
};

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

c_struct _krb5_gss_ctx_ext_rec {
  struct {
    krb5_data * conv;
    int verified;
  } iakerb;
};

c_typedef struct _krb5_gss_ctx_ext_rec krb5_gss_ctx_ext_rec;

c_typedef struct _krb5_gss_ctx_ext_rec * krb5_gss_ctx_ext_t;

c_struct _krb5_gss_ctx_id_rec {
  krb5_magic magic;
  unsigned int initiate : 1;
  unsigned int established : 1;
  unsigned int have_acceptor_subkey : 1;
  unsigned int seed_init : 1;
  unsigned int terminated : 1;
  OM_uint32 gss_flags;
  unsigned char seed[16];
  krb5_gss_name_t here;
  krb5_gss_name_t there;
  krb5_key subkey;
  int signalg;
  size_t cksum_size;
  int sealalg;
  krb5_key enc;
  krb5_key seq;
  krb5_ticket_times krb_times;
  krb5_flags krb_flags;
  uint64_t seq_send;
  uint64_t seq_recv;
  g_seqnum_state seqstate;
  krb5_context k5_context;
  krb5_auth_context auth_context;
  gss_OID_desc * mech_used;
  int proto;
  krb5_cksumtype cksumtype;
  krb5_key acceptor_subkey;
  krb5_cksumtype acceptor_subkey_cksumtype;
  int cred_rcache;
  krb5_authdata * * authdata;
};

c_typedef struct _krb5_gss_ctx_id_rec * krb5_gss_ctx_id_t;

c_proto krb5_boolean kg_cred_time_to_refresh(krb5_context context, krb5_gss_cred_id_rec * cred);

c_proto void kg_cred_set_initial_refresh(krb5_context context, krb5_gss_cred_id_rec * cred, krb5_ticket_times * times);

c_proto OM_uint32 kg_cred_resolve(OM_uint32 * minor_status, krb5_context context, gss_cred_id_t cred_handle, gss_name_t target_name);

c_proto OM_uint32 iakerb_gss_acquire_cred(OM_uint32 * arg0, gss_name_t arg1, OM_uint32 arg2, gss_OID_set arg3, gss_cred_usage_t arg4, gss_cred_id_t * arg5, gss_OID_set * arg6, OM_uint32 * arg7);

c_proto OM_uint32 krb5_gss_release_cred(OM_uint32 * arg0, gss_cred_id_t * arg1);

c_proto OM_uint32 krb5_gss_init_sec_context_ext(OM_uint32 * arg0, gss_cred_id_t arg1, gss_ctx_id_t * arg2, gss_name_t arg3, gss_OID arg4, OM_uint32 arg5, OM_uint32 arg6, gss_channel_bindings_t arg7, gss_buffer_t arg8, gss_OID * arg9, gss_buffer_t arg10, OM_uint32 * arg11, OM_uint32 * arg12, krb5_gss_ctx_ext_t arg13);

c_proto OM_uint32 krb5_gss_accept_sec_context_ext(OM_uint32 * arg0, gss_ctx_id_t * arg1, gss_cred_id_t arg2, gss_buffer_t arg3, gss_channel_bindings_t arg4, gss_name_t * arg5, gss_OID * arg6, gss_buffer_t arg7, OM_uint32 * arg8, OM_uint32 * arg9, gss_cred_id_t * arg10, krb5_gss_ctx_ext_t arg11);

c_proto OM_uint32 krb5_gss_inquire_sec_context_by_oid(OM_uint32 * arg0, const gss_ctx_id_t arg1, const gss_OID arg2, gss_buffer_set_t * arg3);

c_proto OM_uint32 krb5_gss_set_sec_context_option(OM_uint32 * arg0, gss_ctx_id_t * arg1, const gss_OID arg2, const gss_buffer_t arg3);

c_proto OM_uint32 krb5_gss_process_context_token(OM_uint32 * arg0, gss_ctx_id_t arg1, gss_buffer_t arg2);

c_proto OM_uint32 krb5_gss_delete_sec_context(OM_uint32 * arg0, gss_ctx_id_t * arg1, gss_buffer_t arg2);

c_proto OM_uint32 krb5_gss_context_time(OM_uint32 * arg0, gss_ctx_id_t arg1, OM_uint32 * arg2);

c_proto OM_uint32 krb5_gss_inquire_context(OM_uint32 * arg0, gss_ctx_id_t arg1, gss_name_t * arg2, gss_name_t * arg3, OM_uint32 * arg4, gss_OID * arg5, OM_uint32 * arg6, int * arg7, int * arg8);

c_proto OM_uint32 krb5_gss_get_mic(OM_uint32 * arg0, gss_ctx_id_t arg1, gss_qop_t arg2, gss_buffer_t arg3, gss_buffer_t arg4);

c_proto OM_uint32 krb5_gss_get_mic_iov(OM_uint32 * arg0, gss_ctx_id_t arg1, gss_qop_t arg2, gss_iov_buffer_desc * arg3, int arg4);

c_proto OM_uint32 krb5_gss_get_mic_iov_length(OM_uint32 * arg0, gss_ctx_id_t arg1, gss_qop_t arg2, gss_iov_buffer_desc * arg3, int arg4);

c_proto OM_uint32 krb5_gss_verify_mic(OM_uint32 * arg0, gss_ctx_id_t arg1, gss_buffer_t arg2, gss_buffer_t arg3, gss_qop_t * arg4);

c_proto OM_uint32 krb5_gss_verify_mic_iov(OM_uint32 * arg0, gss_ctx_id_t arg1, gss_qop_t * arg2, gss_iov_buffer_desc * arg3, int arg4);

c_proto OM_uint32 krb5_gss_wrap(OM_uint32 * arg0, gss_ctx_id_t arg1, int arg2, gss_qop_t arg3, gss_buffer_t arg4, int * arg5, gss_buffer_t arg6);

c_proto OM_uint32 krb5_gss_wrap_iov(OM_uint32 * arg0, gss_ctx_id_t arg1, int arg2, gss_qop_t arg3, int * arg4, gss_iov_buffer_desc * arg5, int arg6);

c_proto OM_uint32 krb5_gss_wrap_iov_length(OM_uint32 * arg0, gss_ctx_id_t arg1, int arg2, gss_qop_t arg3, int * arg4, gss_iov_buffer_desc * arg5, int arg6);

c_proto OM_uint32 krb5_gss_unwrap(OM_uint32 * arg0, gss_ctx_id_t arg1, gss_buffer_t arg2, gss_buffer_t arg3, int * arg4, gss_qop_t * arg5);

c_proto OM_uint32 krb5_gss_unwrap_iov(OM_uint32 * arg0, gss_ctx_id_t arg1, int * arg2, gss_qop_t * arg3, gss_iov_buffer_desc * arg4, int arg5);

c_proto OM_uint32 krb5_gss_wrap_size_limit(OM_uint32 * arg0, gss_ctx_id_t arg1, int arg2, gss_qop_t arg3, OM_uint32 arg4, OM_uint32 * arg5);

c_proto OM_uint32 krb5_gss_export_sec_context(OM_uint32 * arg0, gss_ctx_id_t * arg1, gss_buffer_t arg2);

c_proto OM_uint32 krb5_gss_import_sec_context(OM_uint32 * arg0, gss_buffer_t arg1, gss_ctx_id_t * arg2);

c_proto OM_uint32 krb5_gss_pseudo_random(OM_uint32 * minor_status, gss_ctx_id_t context, int prf_key, const gss_buffer_t prf_in, ssize_t desired_output_len, gss_buffer_t prf_out);

c_proto krb5_error_code krb5_gss_init_context(krb5_context * ctxp);

c_proto extern void krb5_gss_save_error_string(OM_uint32 minor_code, char * msg);

c_proto OM_uint32 iakerb_gss_init_sec_context(OM_uint32 * minor_status, gss_cred_id_t claimant_cred_handle, gss_ctx_id_t * context_handle, gss_name_t target_name, gss_OID mech_type, OM_uint32 req_flags, OM_uint32 time_req, gss_channel_bindings_t input_chan_bindings, gss_buffer_t input_token, gss_OID * actual_mech_type, gss_buffer_t output_token, OM_uint32 * ret_flags, OM_uint32 * time_rec);

c_proto OM_uint32 iakerb_gss_accept_sec_context(OM_uint32 * minor_status, gss_ctx_id_t * context_handler, gss_cred_id_t verifier_cred_handle, gss_buffer_t input_token, gss_channel_bindings_t input_chan_bindings, gss_name_t * src_name, gss_OID * mech_type, gss_buffer_t output_token, OM_uint32 * ret_flags, OM_uint32 * time_rec, gss_cred_id_t * delegated_cred_handle);

c_proto OM_uint32 iakerb_gss_delete_sec_context(OM_uint32 * minor_status, gss_ctx_id_t * context_handle, gss_buffer_t output_token);

c_proto krb5_error_code iakerb_make_finished(krb5_context context, krb5_key key, const krb5_data * conv, krb5_data * * finished);

c_proto krb5_error_code iakerb_verify_finished(krb5_context context, krb5_key key, const krb5_data * conv, const krb5_data * finished);

c_fn static inline krb5_error_code data_to_gss(krb5_data * input_k5data, gss_buffer_t output_buffer) {
  krb5_error_code code = 0;
  output_buffer->length = input_k5data->length;
  output_buffer->value = input_k5data->data;
  *input_k5data = empty_data();
  return code;
}

c_proto OM_uint32 iakerb_gss_process_context_token(OM_uint32 * minor_status, const gss_ctx_id_t context_handle, const gss_buffer_t token_buffer);

c_proto OM_uint32 iakerb_gss_context_time(OM_uint32 * minor_status, gss_ctx_id_t context_handle, OM_uint32 * time_rec);

c_proto OM_uint32 iakerb_gss_inquire_context(OM_uint32 * minor_status, gss_ctx_id_t context_handle, gss_name_t * src_name, gss_name_t * targ_name, OM_uint32 * lifetime_rec, gss_OID * mech_type, OM_uint32 * ctx_flags, int * locally_initiated, int * opened);

c_proto OM_uint32 iakerb_gss_get_mic(OM_uint32 * minor_status, gss_ctx_id_t context_handle, gss_qop_t qop_req, gss_buffer_t message_buffer, gss_buffer_t message_token);

c_proto OM_uint32 iakerb_gss_get_mic_iov(OM_uint32 * minor_status, gss_ctx_id_t context_handle, gss_qop_t qop_req, gss_iov_buffer_desc * iov, int iov_count);

c_proto OM_uint32 iakerb_gss_get_mic_iov_length(OM_uint32 * minor_status, gss_ctx_id_t context_handle, gss_qop_t qop_req, gss_iov_buffer_desc * iov, int iov_count);

c_proto OM_uint32 iakerb_gss_verify_mic(OM_uint32 * minor_status, gss_ctx_id_t context_handle, gss_buffer_t msg_buffer, gss_buffer_t token_buffer, gss_qop_t * qop_state);

c_proto OM_uint32 iakerb_gss_verify_mic_iov(OM_uint32 * minor_status, gss_ctx_id_t context_handle, gss_qop_t * qop_state, gss_iov_buffer_desc * iov, int iov_count);

c_proto OM_uint32 iakerb_gss_wrap(OM_uint32 * minor_status, gss_ctx_id_t context_handle, int conf_req_flag, gss_qop_t qop_req, gss_buffer_t input_message_buffer, int * conf_state, gss_buffer_t output_message_buffer);

c_proto OM_uint32 iakerb_gss_wrap_iov(OM_uint32 * minor_status, gss_ctx_id_t context_handle, int conf_req_flag, gss_qop_t qop_req, int * conf_state, gss_iov_buffer_desc * iov, int iov_count);

c_proto OM_uint32 iakerb_gss_wrap_iov_length(OM_uint32 * minor_status, gss_ctx_id_t context_handle, int conf_req_flag, gss_qop_t qop_req, int * conf_state, gss_iov_buffer_desc * iov, int iov_count);

c_proto OM_uint32 iakerb_gss_unwrap(OM_uint32 * minor_status, gss_ctx_id_t context_handle, gss_buffer_t input_message_buffer, gss_buffer_t output_message_buffer, int * conf_state, gss_qop_t * qop_state);

c_proto OM_uint32 iakerb_gss_unwrap_iov(OM_uint32 * minor_status, gss_ctx_id_t context_handle, int * conf_state, gss_qop_t * qop_state, gss_iov_buffer_desc * iov, int iov_count);

c_proto OM_uint32 iakerb_gss_wrap_size_limit(OM_uint32 * minor_status, gss_ctx_id_t context_handle, int conf_req_flag, gss_qop_t qop_req, OM_uint32 req_output_size, OM_uint32 * max_input_size);

c_proto OM_uint32 iakerb_gss_export_sec_context(OM_uint32 * minor_status, gss_ctx_id_t * context_handle, gss_buffer_t interprocess_token);

c_proto OM_uint32 iakerb_gss_import_sec_context(OM_uint32 * minor_status, const gss_buffer_t interprocess_token, gss_ctx_id_t * context_handle);

c_proto OM_uint32 iakerb_gss_inquire_sec_context_by_oid(OM_uint32 * minor_status, const gss_ctx_id_t context_handle, const gss_OID desired_object, gss_buffer_set_t * data_set);

c_proto OM_uint32 iakerb_gss_set_sec_context_option(OM_uint32 * minor_status, gss_ctx_id_t * context_handle, const gss_OID desired_object, const gss_buffer_t value);

c_proto OM_uint32 iakerb_gss_pseudo_random(OM_uint32 * minor_status, gss_ctx_id_t context_handle, int prf_key, const gss_buffer_t prf_in, ssize_t desired_output_len, gss_buffer_t prf_out);

c_enum iakerb_state { IAKERB_REALM_DISCOVERY, IAKERB_AS_REQ, IAKERB_TGS_REQ, IAKERB_AP_REQ };

c_struct _iakerb_ctx_id_rec {
  krb5_magic magic;
  krb5_context k5c;
  gss_cred_id_t defcred;
  enum iakerb_state state;
  krb5_init_creds_context icc;
  krb5_tkt_creds_context tcc;
  gss_ctx_id_t gssc;
  krb5_data conv;
  unsigned int count;
  int initiate;
  int established;
  krb5_get_init_creds_opt * gic_opts;
};

c_typedef struct _iakerb_ctx_id_rec iakerb_ctx_id_rec;

c_typedef iakerb_ctx_id_rec * iakerb_ctx_id_t;

c_fn static void iakerb_release_context(iakerb_ctx_id_t ctx) {
  OM_uint32 tmp;
  if (ctx == ((void *)0))
    return;
  krb5_gss_release_cred(&tmp, &ctx->defcred);
  krb5_init_creds_free(ctx->k5c, ctx->icc);
  krb5_tkt_creds_free(ctx->k5c, ctx->tcc);
  krb5_gss_delete_sec_context(&tmp, &ctx->gssc, ((void *)0));
  krb5_free_data_contents(ctx->k5c, &ctx->conv);
  krb5_get_init_creds_opt_free(ctx->k5c, ctx->gic_opts);
  krb5_free_context(ctx->k5c);
  free(ctx);
}

c_fn static krb5_error_code iakerb_mk_error(krb5_context context, gss_cred_id_t verifier_cred, int protocol_err, krb5_data * enc_err) {
  krb5_error error = {
    0, 0, 0, 0, 0, 0, 0, 0,
    { 0 }, { 0 }
  };
  krb5_gss_cred_id_t cred = (krb5_gss_cred_id_t)verifier_cred;
  error.error = protocol_err;
  if (cred != ((void *)0) && cred->name != ((void *)0))
    error.server = cred->name->princ;
  else
    error.server = (krb5_principal)krb5_anonymous_principal();
  return krb5_mk_error(context, &error, enc_err);
}

c_fn static krb5_error_code iakerb_rd_error(krb5_context context, const krb5_data * enc_err) {
  krb5_error_code ret;
  krb5_error * error;
  ret = krb5_rd_error(context, enc_err, &error);
  if (ret)
    return ret;
  if (error->error > 0 && error->error <= 127)
    ret = error->error + (-1765328384L);
  else
    ret = (-1765328324L);
  krb5_free_error(context, error);
  return ret;
}

c_fn krb5_error_code iakerb_make_finished(krb5_context context, krb5_key key, const krb5_data * conv, krb5_data * * finished) {
  krb5_error_code code;
  krb5_iakerb_finished iaf;
  *finished = ((void *)0);
  memset(&iaf, 0, (sizeof((iaf))));
  if (key == ((void *)0))
    return (-1765328375L);
  code = krb5_k_make_checksum(context, 0, key, 41, conv, &iaf.checksum);
  if (code != 0)
    return code;
  code = encode_krb5_iakerb_finished(&iaf, finished);
  krb5_free_checksum_contents(context, &iaf.checksum);
  return code;
}

c_fn krb5_error_code iakerb_verify_finished(krb5_context context, krb5_key key, const krb5_data * conv, const krb5_data * finished) {
  krb5_error_code code;
  krb5_iakerb_finished * iaf;
  krb5_boolean valid = 0;
  if (key == ((void *)0))
    return (-1765328375L);
  code = decode_krb5_iakerb_finished(finished, &iaf);
  if (code != 0)
    return code;
  code = krb5_k_verify_checksum(context, key, 41, conv, &iaf->checksum, &valid);
  if (code == 0 && valid == 0)
    code = (-1765328353L);
  krb5_free_iakerb_finished(context, iaf);
  return code;
}

c_fn static krb5_error_code iakerb_save_token(iakerb_ctx_id_t ctx, const gss_buffer_t token) {
  char * p;
  if (token->length > (2147483647 * 2U + 1U) - ctx->conv.length)
    return 12;
  p = realloc(ctx->conv.data, ctx->conv.length + token->length);
  if (p == ((void *)0))
    return 12;
  memcpy(p + ctx->conv.length, token->value, token->length);
  ctx->conv.data = p;
  ctx->conv.length += token->length;
  return 0;
}

c_fn static krb5_error_code iakerb_parse_token(iakerb_ctx_id_t ctx, const gss_buffer_t token, krb5_data * realm, krb5_data * * cookie, krb5_data * request) {
  krb5_error_code code;
  krb5_iakerb_header * iah = ((void *)0);
  const uint8_t * token_body;
  krb5_data data;
  struct k5input in;
  struct k5input seq;
  if (token == ((gss_buffer_t)0) || token->length == 0) {
    code = (-1765328194L);
    goto cleanup;
  }
  k5_input_init(&in, token->value, token->length);
  if (!gssint_g_verify_token_header(&in, gss_mech_iakerb) || k5_input_get_uint16_be(&in) != 1281) {
    code = (-2045022964L);
    goto cleanup;
  }
  token_body = in.ptr;
  if (!k5_der_get_value(&in, 48, &seq)) {
    code = (1859794438L);
    goto cleanup;
  }
  data = make_data((uint8_t *)token_body, seq.ptr + seq.len - token_body);
  code = decode_krb5_iakerb_header(&data, &iah);
  if (code != 0)
    goto cleanup;
  if (realm != ((void *)0)) {
    *realm = iah->target_realm;
    iah->target_realm.data = ((void *)0);
  }
  if (cookie != ((void *)0)) {
    *cookie = iah->cookie;
    iah->cookie = ((void *)0);
  }
  *request = make_data((uint8_t *)in.ptr, in.len);
  ((void)(sizeof((__assert_single_arg(request->data + request->length == (char *)token->value + token->length)))), __c_stmt_expr({ if (request->data + request->length == (char *)token->value + token->length) { } else __assert_fail("request->data + request->length == (char *)token->value + token->length", "iakerb.c", 258, __PRETTY_FUNCTION__); }));
  cleanup:
  krb5_free_iakerb_header(ctx->k5c, iah);
  return code;
}

c_fn static krb5_error_code iakerb_make_token(iakerb_ctx_id_t ctx, krb5_data * realm, krb5_data * cookie, krb5_data * request, gss_buffer_t token) {
  krb5_error_code code;
  krb5_iakerb_header iah;
  krb5_data * data = ((void *)0);
  char * p;
  unsigned int tokenSize;
  struct k5buf buf;
  token->value = ((void *)0);
  token->length = 0;
  iah.target_realm = *realm;
  iah.cookie = cookie;
  code = encode_krb5_iakerb_header(&iah, &data);
  if (code != 0)
    goto cleanup;
  p = realloc(data->data, data->length + request->length);
  if (p == ((void *)0)) {
    code = 12;
    goto cleanup;
  }
  data->data = p;
  if (request->length > 0)
    memcpy(data->data + data->length, request->data, request->length);
  data->length += request->length;
  tokenSize = gssint_g_token_size(gss_mech_iakerb, data->length);
  token->value = gssalloc_malloc(tokenSize);
  if (token->value == ((void *)0)) {
    code = 12;
    goto cleanup;
  }
  token->length = tokenSize;
  k5_buf_init_fixed(&buf, token->value, token->length);
  gssint_g_make_token_header(&buf, gss_mech_iakerb, data->length, 1281);
  k5_buf_add_len(&buf, data->data, data->length);
  ((void)(sizeof((__assert_single_arg(buf.len == token->length)))), __c_stmt_expr({ if (buf.len == token->length) { } else __assert_fail("buf.len == token->length", "iakerb.c", 322, __PRETTY_FUNCTION__); }));
  code = iakerb_save_token(ctx, token);
  if (code != 0)
    goto cleanup;
  ctx->count++;
  cleanup:
  krb5_free_data(ctx->k5c, data);
  return code;
}

c_fn static krb5_error_code iakerb_acceptor_realm(iakerb_ctx_id_t ctx, gss_cred_id_t verifier_cred, gss_buffer_t output_token) {
  krb5_error_code ret;
  OM_uint32 dummy;
  krb5_gss_cred_id_t cred = (krb5_gss_cred_id_t)verifier_cred;
  krb5_data realm = empty_data();
  krb5_data reply = empty_data();
  char * defrealm = ((void *)0);
  if (cred != ((void *)0) && cred->name != ((void *)0) && cred->name->princ->realm.length > 0) {
    realm = cred->name->princ->realm;
  } else {
    ret = krb5_get_default_realm(ctx->k5c, &defrealm);
    if (ret) {
      ret = iakerb_mk_error(ctx->k5c, verifier_cred, 85, &reply);
      if (ret)
        goto cleanup;
    } else {
      realm = string2data(defrealm);
    }
  }
  ret = iakerb_make_token(ctx, &realm, ((void *)0), &reply, output_token);
  if (ret)
    goto cleanup;
  cleanup:
  if (ret)
    gss_release_buffer(&dummy, output_token);
  krb5_free_default_realm(ctx->k5c, defrealm);
  krb5_free_data_contents(ctx->k5c, &reply);
  return ret;
}

c_fn static krb5_error_code iakerb_acceptor_step(iakerb_ctx_id_t ctx, gss_cred_id_t verifier_cred, const gss_buffer_t input_token, gss_buffer_t output_token) {
  krb5_error_code code;
  krb5_data request = empty_data();
  krb5_data reply = empty_data();
  krb5_data realm = empty_data();
  OM_uint32 tmp;
  int tcp_only;
  int use_primary;
  int protocol_err;
  krb5_ui_4 kdc_code;
  output_token->length = 0;
  output_token->value = ((void *)0);
  if (ctx->count >= (16 + 10)) {
    code = (-1765328228L);
    goto cleanup;
  }
  code = iakerb_parse_token(ctx, input_token, &realm, ((void *)0), &request);
  if (code != 0)
    goto cleanup;
  code = iakerb_save_token(ctx, input_token);
  if (code != 0)
    goto cleanup;
  if (realm.length == 0 && request.length == 0) {
    code = iakerb_acceptor_realm(ctx, verifier_cred, output_token);
    goto cleanup;
  } else
    if (realm.length == 0 || request.length == 0) {
      code = (-1765328194L);
      goto cleanup;
    }
  for (tcp_only = 0; tcp_only <= 1; tcp_only++) {
    use_primary = 0;
    code = krb5_sendto_kdc(ctx->k5c, &request, &realm, &reply, &use_primary, tcp_only);
    if (code == 0 && ((&reply != ((void *)0)) && (&reply)->length && ((((&reply)->data[0] & ~32) == ((30) | 64))))) {
      krb5_error * error;
      code = decode_krb5_error(&reply, &error);
      if (code != 0)
        goto cleanup;
      kdc_code = error->error;
      krb5_free_error(ctx->k5c, error);
      if (kdc_code == 52) {
        krb5_free_data_contents(ctx->k5c, &reply);
        reply = empty_data();
        continue;
      }
    }
    break;
  }
  if (code == (-1765328228L) || code == (-1765328230L)) {
    protocol_err = (code == (-1765328228L)) ? 86 : 85;
    code = iakerb_mk_error(ctx->k5c, verifier_cred, protocol_err, &reply);
    if (code != 0)
      goto cleanup;
  } else
    if (code != 0)
      goto cleanup;
  code = iakerb_make_token(ctx, &realm, ((void *)0), &reply, output_token);
  cleanup:
  if (code != 0)
    gss_release_buffer(&tmp, output_token);
  krb5_free_data_contents(ctx->k5c, &realm);
  krb5_free_data_contents(ctx->k5c, &reply);
  return code;
}

c_fn static krb5_error_code iakerb_init_creds_ctx(iakerb_ctx_id_t ctx, krb5_gss_cred_id_t cred, OM_uint32 time_req) {
  krb5_error_code code;
  if (cred->iakerb_mech == 0) {
    code = 22;
    goto cleanup;
  }
  ((void)(sizeof((__assert_single_arg(cred->name != ((void *)0))))), __c_stmt_expr({ if (cred->name != ((void *)0)) { } else __assert_fail("cred->name != NULL", "iakerb.c", 477, __PRETTY_FUNCTION__); }));
  ((void)(sizeof((__assert_single_arg(cred->name->princ != ((void *)0))))), __c_stmt_expr({ if (cred->name->princ != ((void *)0)) { } else __assert_fail("cred->name->princ != NULL", "iakerb.c", 478, __PRETTY_FUNCTION__); }));
  code = krb5_get_init_creds_opt_alloc(ctx->k5c, &ctx->gic_opts);
  if (code != 0)
    goto cleanup;
  if (time_req != 0 && time_req != ((OM_uint32)4294967295UL))
    krb5_get_init_creds_opt_set_tkt_life(ctx->gic_opts, time_req);
  code = krb5_get_init_creds_opt_set_out_ccache(ctx->k5c, ctx->gic_opts, cred->ccache);
  if (code != 0)
    goto cleanup;
  code = krb5_init_creds_init(ctx->k5c, cred->name->princ, ((void *)0), ((void *)0), 0, ctx->gic_opts, &ctx->icc);
  if (code != 0)
    goto cleanup;
  if (cred->password != ((void *)0)) {
    code = krb5_init_creds_set_password(ctx->k5c, ctx->icc, cred->password);
  } else
    if (cred->client_keytab != ((void *)0)) {
      code = krb5_init_creds_set_keytab(ctx->k5c, ctx->icc, cred->client_keytab);
    } else {
      code = (-1765328203L);
    }
  if (code != 0)
    goto cleanup;
  cleanup:
  return code;
}

c_fn static krb5_error_code iakerb_tkt_creds_ctx(iakerb_ctx_id_t ctx, krb5_gss_cred_id_t cred, krb5_gss_name_t name, OM_uint32 time_req) {
  krb5_error_code code;
  krb5_creds creds;
  krb5_timestamp now;
  ((void)(sizeof((__assert_single_arg(cred->name != ((void *)0))))), __c_stmt_expr({ if (cred->name != ((void *)0)) { } else __assert_fail("cred->name != NULL", "iakerb.c", 532, __PRETTY_FUNCTION__); }));
  ((void)(sizeof((__assert_single_arg(cred->name->princ != ((void *)0))))), __c_stmt_expr({ if (cred->name->princ != ((void *)0)) { } else __assert_fail("cred->name->princ != NULL", "iakerb.c", 533, __PRETTY_FUNCTION__); }));
  memset(&creds, 0, (sizeof((creds))));
  creds.client = cred->name->princ;
  creds.server = name->princ;
  if (time_req != 0 && time_req != ((OM_uint32)4294967295UL)) {
    code = krb5_timeofday(ctx->k5c, &now);
    if (code != 0)
      goto cleanup;
    creds.times.endtime = ts_incr(now, time_req);
  }
  if (cred->name->ad_context != ((void *)0)) {
    code = krb5_authdata_export_authdata(ctx->k5c, cred->name->ad_context, 2, &creds.authdata);
    if (code != 0)
      goto cleanup;
  }
  code = krb5_tkt_creds_init(ctx->k5c, cred->ccache, &creds, 0, &ctx->tcc);
  if (code != 0)
    goto cleanup;
  cleanup:
  krb5_free_authdata(ctx->k5c, creds.authdata);
  return code;
}

c_fn static krb5_error_code iakerb_initiator_step(iakerb_ctx_id_t ctx, krb5_gss_cred_id_t cred, krb5_gss_name_t name, OM_uint32 time_req, const gss_buffer_t input_token, gss_buffer_t output_token) {
  krb5_error_code code = 0;
  krb5_data in = empty_data();
  krb5_data out = empty_data();
  krb5_data realm = empty_data();
  krb5_data server_realm = empty_data();
  krb5_data * cookie = ((void *)0);
  OM_uint32 tmp;
  unsigned int flags = 0;
  krb5_ticket_times times;
  krb5_boolean first_token;
  output_token->length = 0;
  output_token->value = ((void *)0);
  first_token = (input_token == ((gss_buffer_t)0) || input_token->length == 0);
  if (!first_token) {
    code = iakerb_parse_token(ctx, input_token, &server_realm, &cookie, &in);
    if (code != 0)
      goto cleanup;
    code = iakerb_save_token(ctx, input_token);
    if (code != 0)
      goto cleanup;
    if (((&in != ((void *)0)) && (&in)->length && ((((&in)->data[0] & ~32) == ((30) | 64))))) {
      code = iakerb_rd_error(ctx->k5c, &in);
      if (code == (-1765328299L) && ctx->state == IAKERB_REALM_DISCOVERY) {
        krb5_gss_save_error_string(code, dcgettext("mit-krb5", "The IAKERB proxy could not determine its realm", 5));
      }
      if (code == (-1765328299L) || code == (-1765328298L))
        goto cleanup;
      code = 0;
    }
  }
  switch (ctx->state) {
  case IAKERB_REALM_DISCOVERY:
    if (first_token) {
      code = iakerb_make_token(ctx, &realm, cookie, &out, output_token);
      goto cleanup;
    }
  if (server_realm.length == 0) {
    code = (-1765328194L);
    goto cleanup;
  }
  krb5_free_data_contents(ctx->k5c, &cred->name->princ->realm);
  cred->name->princ->realm = server_realm;
  server_realm = empty_data();
  ctx->state = IAKERB_AS_REQ;
  case IAKERB_AS_REQ:
    if (ctx->icc == ((void *)0)) {
      code = iakerb_init_creds_ctx(ctx, cred, time_req);
      if (code != 0)
        goto cleanup;
    }
  code = krb5_init_creds_step(ctx->k5c, ctx->icc, &in, &out, &realm, &flags);
  if (code != 0) {
    if (cred->have_tgt) {
      ctx->state = IAKERB_TGS_REQ;
      krb5_clear_error_message(ctx->k5c);
    } else {
      goto cleanup;
    }
  } else
    if (!(flags & 1)) {
      krb5_init_creds_get_times(ctx->k5c, ctx->icc, &times);
      kg_cred_set_initial_refresh(ctx->k5c, cred, &times);
      cred->expire = times.endtime;
      krb5_init_creds_free(ctx->k5c, ctx->icc);
      ctx->icc = ((void *)0);
      ctx->state = IAKERB_TGS_REQ;
    } else
      break;
  in = empty_data();
  case IAKERB_TGS_REQ:
    if (ctx->tcc == ((void *)0)) {
      code = iakerb_tkt_creds_ctx(ctx, cred, name, time_req);
      if (code != 0)
        goto cleanup;
    }
  code = krb5_tkt_creds_step(ctx->k5c, ctx->tcc, &in, &out, &realm, &flags);
  if (code != 0)
    goto cleanup;
  if (!(flags & 1)) {
    krb5_tkt_creds_get_times(ctx->k5c, ctx->tcc, &times);
    cred->expire = times.endtime;
    krb5_tkt_creds_free(ctx->k5c, ctx->tcc);
    ctx->tcc = ((void *)0);
    ctx->state = IAKERB_AP_REQ;
  } else
    break;
  case IAKERB_AP_REQ:
    break;
  }
  if (out.length != 0) {
    ((void)(sizeof((__assert_single_arg(ctx->state != IAKERB_AP_REQ)))), __c_stmt_expr({ if (ctx->state != IAKERB_AP_REQ) { } else __assert_fail("ctx->state != IAKERB_AP_REQ", "iakerb.c", 696, __PRETTY_FUNCTION__); }));
    code = iakerb_make_token(ctx, &realm, cookie, &out, output_token);
  }
  cleanup:
  if (code != 0)
    gss_release_buffer(&tmp, output_token);
  krb5_free_data(ctx->k5c, cookie);
  krb5_free_data_contents(ctx->k5c, &out);
  krb5_free_data_contents(ctx->k5c, &server_realm);
  krb5_free_data_contents(ctx->k5c, &realm);
  return code;
}

c_fn static krb5_error_code iakerb_get_initial_state(iakerb_ctx_id_t ctx, krb5_gss_cred_id_t cred, krb5_gss_name_t target, OM_uint32 time_req, enum iakerb_state * state) {
  krb5_creds in_creds;
  krb5_creds * out_creds = ((void *)0);
  krb5_error_code code;
  if (cred->name->princ->realm.length == 0) {
    *state = IAKERB_REALM_DISCOVERY;
    return 0;
  }
  memset(&in_creds, 0, (sizeof((in_creds))));
  in_creds.client = cred->name->princ;
  in_creds.server = target->princ;
  if (cred->name->ad_context != ((void *)0)) {
    code = krb5_authdata_export_authdata(ctx->k5c, cred->name->ad_context, 2, &in_creds.authdata);
    if (code != 0)
      goto cleanup;
  }
  if (time_req != 0 && time_req != ((OM_uint32)4294967295UL)) {
    krb5_timestamp now;
    code = krb5_timeofday(ctx->k5c, &now);
    if (code != 0)
      goto cleanup;
    in_creds.times.endtime = ts_incr(now, time_req);
  }
  if (cred->expire == 0 || kg_cred_time_to_refresh(ctx->k5c, cred)) {
    *state = IAKERB_AS_REQ;
    code = 0;
    goto cleanup;
  }
  code = krb5_get_credentials(ctx->k5c, 2, cred->ccache, &in_creds, &out_creds);
  if (code == (-1765328243L) || code == (-1765328184L)) {
    *state = cred->have_tgt ? IAKERB_TGS_REQ : IAKERB_AS_REQ;
    code = 0;
  } else
    if (code == 0) {
      *state = IAKERB_AP_REQ;
      krb5_free_creds(ctx->k5c, out_creds);
    }
  cleanup:
  krb5_free_authdata(ctx->k5c, in_creds.authdata);
  return code;
}

c_fn static krb5_error_code iakerb_alloc_context(iakerb_ctx_id_t * pctx, int initiate) {
  iakerb_ctx_id_t ctx;
  krb5_error_code code;
  *pctx = ((void *)0);
  ctx = k5alloc((sizeof((*ctx))), &code);
  if (ctx == ((void *)0))
    goto cleanup;
  ctx->defcred = ((gss_cred_id_t)0);
  ctx->magic = (39756048L);
  ctx->state = IAKERB_AS_REQ;
  ctx->count = 0;
  ctx->initiate = initiate;
  ctx->established = 0;
  code = krb5_gss_init_context(&ctx->k5c);
  if (code != 0)
    goto cleanup;
  *pctx = ctx;
  cleanup:
  if (code != 0)
    iakerb_release_context(ctx);
  return code;
}

c_fn OM_uint32 iakerb_gss_delete_sec_context(OM_uint32 * minor_status, gss_ctx_id_t * context_handle, gss_buffer_t output_token) {
  iakerb_ctx_id_t iakerb_ctx = (iakerb_ctx_id_t)*context_handle;
  if (output_token != ((gss_buffer_t)0)) {
    output_token->length = 0;
    output_token->value = ((void *)0);
  }
  *minor_status = 0;
  *context_handle = ((gss_ctx_id_t)0);
  iakerb_release_context(iakerb_ctx);
  return 0;
}

c_fn static krb5_boolean iakerb_is_iakerb_token(const gss_buffer_t token) {
  struct k5input in;
  k5_input_init(&in, token->value, token->length);
  return gssint_g_verify_token_header(&in, gss_mech_iakerb) && k5_input_get_uint16_be(&in) == 1281;
}

c_fn static void iakerb_make_exts(iakerb_ctx_id_t ctx, krb5_gss_ctx_ext_rec * exts) {
  memset(exts, 0, (sizeof((*exts))));
  if (ctx->conv.length != 0)
    exts->iakerb.conv = &ctx->conv;
}

c_fn OM_uint32 iakerb_gss_accept_sec_context(OM_uint32 * minor_status, gss_ctx_id_t * context_handle, gss_cred_id_t verifier_cred_handle, gss_buffer_t input_token, gss_channel_bindings_t input_chan_bindings, gss_name_t * src_name, gss_OID * mech_type, gss_buffer_t output_token, OM_uint32 * ret_flags, OM_uint32 * time_rec, gss_cred_id_t * delegated_cred_handle) {
  OM_uint32 major_status = (((OM_uint32)13UL) << 16);
  OM_uint32 code;
  iakerb_ctx_id_t ctx;
  krb5_boolean first_token = (*context_handle == ((gss_ctx_id_t)0));
  if (first_token) {
    code = iakerb_alloc_context(&ctx, 0);
    if (code != 0)
      goto cleanup;
  } else
    ctx = (iakerb_ctx_id_t)*context_handle;
  if (iakerb_is_iakerb_token(input_token)) {
    if (ctx->gssc != ((gss_ctx_id_t)0)) {
      code = (-2045022960L);
      major_status = (((OM_uint32)9UL) << 16);
      goto cleanup;
    }
    code = iakerb_acceptor_step(ctx, verifier_cred_handle, input_token, output_token);
    if (code == (OM_uint32)(-1765328194L))
      major_status = (((OM_uint32)9UL) << 16);
    if (code != 0)
      goto cleanup;
    if (src_name != ((void *)0))
      *src_name = ((gss_name_t)0);
    if (ret_flags != ((void *)0))
      *ret_flags = 0;
    if (time_rec != ((void *)0))
      *time_rec = 0;
    if (delegated_cred_handle != ((void *)0))
      *delegated_cred_handle = ((gss_cred_id_t)0);
    major_status = (1 << (0 + 0));
  } else {
    krb5_gss_ctx_ext_rec exts;
    iakerb_make_exts(ctx, &exts);
    major_status = krb5_gss_accept_sec_context_ext(&code, &ctx->gssc, verifier_cred_handle, input_token, input_chan_bindings, src_name, ((void *)0), output_token, ret_flags, time_rec, delegated_cred_handle, &exts);
    if (major_status == 0)
      ctx->established = 1;
  }
  if (mech_type != ((void *)0))
    *mech_type = gss_mech_iakerb;
  cleanup:
  if (first_token) {
    if (((major_status) & ((((OM_uint32)255UL) << 24) | (((OM_uint32)255UL) << 16)))) {
      iakerb_release_context(ctx);
      *context_handle = ((gss_ctx_id_t)0);
    } else {
      *context_handle = (gss_ctx_id_t)ctx;
    }
  }
  *minor_status = code;
  return major_status;
}

c_fn OM_uint32 iakerb_gss_init_sec_context(OM_uint32 * minor_status, gss_cred_id_t claimant_cred_handle, gss_ctx_id_t * context_handle, gss_name_t target_name, gss_OID mech_type, OM_uint32 req_flags, OM_uint32 time_req, gss_channel_bindings_t input_chan_bindings, gss_buffer_t input_token, gss_OID * actual_mech_type, gss_buffer_t output_token, OM_uint32 * ret_flags, OM_uint32 * time_rec) {
  OM_uint32 major_status = (((OM_uint32)13UL) << 16);
  krb5_error_code code;
  iakerb_ctx_id_t ctx;
  krb5_gss_cred_id_t kcred;
  krb5_gss_name_t kname;
  krb5_boolean cred_locked = 0;
  int initialContextToken = (*context_handle == ((gss_ctx_id_t)0));
  if (initialContextToken) {
    code = iakerb_alloc_context(&ctx, 1);
    if (code != 0) {
      *minor_status = code;
      goto cleanup;
    }
    if (claimant_cred_handle == ((gss_cred_id_t)0)) {
      major_status = iakerb_gss_acquire_cred(minor_status, ((void *)0), ((OM_uint32)4294967295UL), ((gss_OID_set)0), 1, &ctx->defcred, ((void *)0), ((void *)0));
      if (((major_status) & ((((OM_uint32)255UL) << 24) | (((OM_uint32)255UL) << 16))))
        goto cleanup;
      claimant_cred_handle = ctx->defcred;
    }
  } else {
    ctx = (iakerb_ctx_id_t)*context_handle;
    if (claimant_cred_handle == ((gss_cred_id_t)0))
      claimant_cred_handle = ctx->defcred;
  }
  kname = (krb5_gss_name_t)target_name;
  major_status = kg_cred_resolve(minor_status, ctx->k5c, claimant_cred_handle, target_name);
  if (((major_status) & ((((OM_uint32)255UL) << 24) | (((OM_uint32)255UL) << 16))))
    goto cleanup;
  cred_locked = 1;
  kcred = (krb5_gss_cred_id_t)claimant_cred_handle;
  major_status = (((OM_uint32)13UL) << 16);
  if (initialContextToken) {
    code = iakerb_get_initial_state(ctx, kcred, kname, time_req, &ctx->state);
    if (code != 0) {
      *minor_status = code;
      goto cleanup;
    }
    *context_handle = (gss_ctx_id_t)ctx;
  }
  if (ctx->state != IAKERB_AP_REQ) {
    code = iakerb_initiator_step(ctx, kcred, kname, time_req, input_token, output_token);
    if (code == (-1765328194L))
      major_status = (((OM_uint32)9UL) << 16);
    if (code != 0) {
      *minor_status = code;
      goto cleanup;
    }
  }
  if (ctx->state == IAKERB_AP_REQ) {
    krb5_gss_ctx_ext_rec exts;
    if (cred_locked) {
      k5_mutex_unlock(&kcred->lock);
      cred_locked = 0;
    }
    iakerb_make_exts(ctx, &exts);
    if (ctx->gssc == ((gss_ctx_id_t)0))
      input_token = ((gss_buffer_t)0);
    major_status = krb5_gss_init_sec_context_ext(minor_status, (gss_cred_id_t)kcred, &ctx->gssc, target_name, (gss_OID)gss_mech_iakerb, req_flags, time_req, input_chan_bindings, input_token, ((void *)0), output_token, ret_flags, time_rec, &exts);
    if (major_status == 0)
      ctx->established = 1;
  } else {
    if (ret_flags != ((void *)0))
      *ret_flags = 0;
    if (time_rec != ((void *)0))
      *time_rec = 0;
    major_status = (1 << (0 + 0));
  }
  if (actual_mech_type != ((void *)0))
    *actual_mech_type = gss_mech_iakerb;
  cleanup:
  if (cred_locked)
    k5_mutex_unlock(&kcred->lock);
  if (initialContextToken && ((major_status) & ((((OM_uint32)255UL) << 24) | (((OM_uint32)255UL) << 16)))) {
    iakerb_release_context(ctx);
    *context_handle = ((gss_ctx_id_t)0);
  }
  return major_status;
}

c_fn OM_uint32 iakerb_gss_unwrap(OM_uint32 * minor_status, gss_ctx_id_t context_handle, gss_buffer_t input_message_buffer, gss_buffer_t output_message_buffer, int * conf_state, gss_qop_t * qop_state) {
  iakerb_ctx_id_t ctx = (iakerb_ctx_id_t)context_handle;
  if (ctx->gssc == ((gss_ctx_id_t)0))
    return (((OM_uint32)8UL) << 16);
  return krb5_gss_unwrap(minor_status, ctx->gssc, input_message_buffer, output_message_buffer, conf_state, qop_state);
}

c_fn OM_uint32 iakerb_gss_wrap(OM_uint32 * minor_status, gss_ctx_id_t context_handle, int conf_req_flag, gss_qop_t qop_req, gss_buffer_t input_message_buffer, int * conf_state, gss_buffer_t output_message_buffer) {
  iakerb_ctx_id_t ctx = (iakerb_ctx_id_t)context_handle;
  if (ctx->gssc == ((gss_ctx_id_t)0))
    return (((OM_uint32)8UL) << 16);
  return krb5_gss_wrap(minor_status, ctx->gssc, conf_req_flag, qop_req, input_message_buffer, conf_state, output_message_buffer);
}

c_fn OM_uint32 iakerb_gss_process_context_token(OM_uint32 * minor_status, const gss_ctx_id_t context_handle, const gss_buffer_t token_buffer) {
  iakerb_ctx_id_t ctx = (iakerb_ctx_id_t)context_handle;
  if (ctx->gssc == ((gss_ctx_id_t)0))
    return (((OM_uint32)9UL) << 16);
  return krb5_gss_process_context_token(minor_status, ctx->gssc, token_buffer);
}

c_fn OM_uint32 iakerb_gss_context_time(OM_uint32 * minor_status, gss_ctx_id_t context_handle, OM_uint32 * time_rec) {
  iakerb_ctx_id_t ctx = (iakerb_ctx_id_t)context_handle;
  if (ctx->gssc == ((gss_ctx_id_t)0))
    return (((OM_uint32)8UL) << 16);
  return krb5_gss_context_time(minor_status, ctx->gssc, time_rec);
}

c_fn OM_uint32 iakerb_gss_export_sec_context(OM_uint32 * minor_status, gss_ctx_id_t * context_handle, gss_buffer_t interprocess_token) {
  OM_uint32 maj;
  iakerb_ctx_id_t ctx = (iakerb_ctx_id_t)*context_handle;
  if (!ctx->established)
    return (((OM_uint32)16UL) << 16);
  maj = krb5_gss_export_sec_context(minor_status, &ctx->gssc, interprocess_token);
  if (ctx->gssc == ((gss_ctx_id_t)0)) {
    iakerb_release_context(ctx);
    *context_handle = ((gss_ctx_id_t)0);
  }
  return maj;
}

c_fn OM_uint32 iakerb_gss_import_sec_context(OM_uint32 * minor_status, gss_buffer_t interprocess_token, gss_ctx_id_t * context_handle) {
  OM_uint32 maj;
  OM_uint32 tmpmin;
  krb5_error_code code;
  gss_ctx_id_t gssc;
  krb5_gss_ctx_id_t kctx;
  iakerb_ctx_id_t ctx;
  maj = krb5_gss_import_sec_context(minor_status, interprocess_token, &gssc);
  if (maj != 0)
    return maj;
  kctx = (krb5_gss_ctx_id_t)gssc;
  if (!kctx->established) {
    krb5_gss_delete_sec_context(&tmpmin, &gssc, ((gss_buffer_t)0));
    return (((OM_uint32)13UL) << 16);
  }
  code = iakerb_alloc_context(&ctx, kctx->initiate);
  if (code != 0) {
    krb5_gss_delete_sec_context(&tmpmin, &gssc, ((gss_buffer_t)0));
    *minor_status = code;
    return (((OM_uint32)13UL) << 16);
  }
  ctx->gssc = gssc;
  ctx->established = 1;
  *context_handle = (gss_ctx_id_t)ctx;
  return 0;
}

c_fn OM_uint32 iakerb_gss_inquire_context(OM_uint32 * minor_status, gss_ctx_id_t context_handle, gss_name_t * src_name, gss_name_t * targ_name, OM_uint32 * lifetime_rec, gss_OID * mech_type, OM_uint32 * ctx_flags, int * initiate, int * opened) {
  OM_uint32 ret;
  iakerb_ctx_id_t ctx = (iakerb_ctx_id_t)context_handle;
  if (src_name != ((void *)0))
    *src_name = ((gss_name_t)0);
  if (targ_name != ((void *)0))
    *targ_name = ((gss_name_t)0);
  if (lifetime_rec != ((void *)0))
    *lifetime_rec = 0;
  if (mech_type != ((void *)0))
    *mech_type = (gss_OID)gss_mech_iakerb;
  if (ctx_flags != ((void *)0))
    *ctx_flags = 0;
  if (initiate != ((void *)0))
    *initiate = ctx->initiate;
  if (opened != ((void *)0))
    *opened = ctx->established;
  if (ctx->gssc == ((gss_ctx_id_t)0))
    return 0;
  ret = krb5_gss_inquire_context(minor_status, ctx->gssc, src_name, targ_name, lifetime_rec, mech_type, ctx_flags, initiate, opened);
  if (!ctx->established) {
    if (mech_type != ((void *)0))
      *mech_type = (gss_OID)gss_mech_iakerb;
    if (ctx_flags != ((void *)0))
      *ctx_flags &= ~256;
  }
  return ret;
}

c_fn OM_uint32 iakerb_gss_wrap_size_limit(OM_uint32 * minor_status, gss_ctx_id_t context_handle, int conf_req_flag, gss_qop_t qop_req, OM_uint32 req_output_size, OM_uint32 * max_input_size) {
  iakerb_ctx_id_t ctx = (iakerb_ctx_id_t)context_handle;
  if (ctx->gssc == ((gss_ctx_id_t)0))
    return (((OM_uint32)8UL) << 16);
  return krb5_gss_wrap_size_limit(minor_status, ctx->gssc, conf_req_flag, qop_req, req_output_size, max_input_size);
}

c_fn OM_uint32 iakerb_gss_get_mic(OM_uint32 * minor_status, gss_ctx_id_t context_handle, gss_qop_t qop_req, gss_buffer_t message_buffer, gss_buffer_t message_token) {
  iakerb_ctx_id_t ctx = (iakerb_ctx_id_t)context_handle;
  if (ctx->gssc == ((gss_ctx_id_t)0))
    return (((OM_uint32)8UL) << 16);
  return krb5_gss_get_mic(minor_status, ctx->gssc, qop_req, message_buffer, message_token);
}

c_fn OM_uint32 iakerb_gss_verify_mic(OM_uint32 * minor_status, gss_ctx_id_t context_handle, gss_buffer_t msg_buffer, gss_buffer_t token_buffer, gss_qop_t * qop_state) {
  iakerb_ctx_id_t ctx = (iakerb_ctx_id_t)context_handle;
  if (ctx->gssc == ((gss_ctx_id_t)0))
    return (((OM_uint32)8UL) << 16);
  return krb5_gss_verify_mic(minor_status, ctx->gssc, msg_buffer, token_buffer, qop_state);
}

c_fn OM_uint32 iakerb_gss_inquire_sec_context_by_oid(OM_uint32 * minor_status, const gss_ctx_id_t context_handle, const gss_OID desired_object, gss_buffer_set_t * data_set) {
  iakerb_ctx_id_t ctx = (iakerb_ctx_id_t)context_handle;
  if (ctx->gssc == ((gss_ctx_id_t)0))
    return (((OM_uint32)16UL) << 16);
  return krb5_gss_inquire_sec_context_by_oid(minor_status, ctx->gssc, desired_object, data_set);
}

c_fn OM_uint32 iakerb_gss_set_sec_context_option(OM_uint32 * minor_status, gss_ctx_id_t * context_handle, const gss_OID desired_object, const gss_buffer_t value) {
  iakerb_ctx_id_t ctx = (iakerb_ctx_id_t)*context_handle;
  if (ctx == ((void *)0) || ctx->gssc == ((gss_ctx_id_t)0))
    return (((OM_uint32)16UL) << 16);
  return krb5_gss_set_sec_context_option(minor_status, &ctx->gssc, desired_object, value);
}

c_fn OM_uint32 iakerb_gss_wrap_iov(OM_uint32 * minor_status, gss_ctx_id_t context_handle, int conf_req_flag, gss_qop_t qop_req, int * conf_state, gss_iov_buffer_desc * iov, int iov_count) {
  iakerb_ctx_id_t ctx = (iakerb_ctx_id_t)context_handle;
  if (ctx->gssc == ((gss_ctx_id_t)0))
    return (((OM_uint32)8UL) << 16);
  return krb5_gss_wrap_iov(minor_status, ctx->gssc, conf_req_flag, qop_req, conf_state, iov, iov_count);
}

c_fn OM_uint32 iakerb_gss_unwrap_iov(OM_uint32 * minor_status, gss_ctx_id_t context_handle, int * conf_state, gss_qop_t * qop_state, gss_iov_buffer_desc * iov, int iov_count) {
  iakerb_ctx_id_t ctx = (iakerb_ctx_id_t)context_handle;
  if (ctx->gssc == ((gss_ctx_id_t)0))
    return (((OM_uint32)8UL) << 16);
  return krb5_gss_unwrap_iov(minor_status, ctx->gssc, conf_state, qop_state, iov, iov_count);
}

c_fn OM_uint32 iakerb_gss_wrap_iov_length(OM_uint32 * minor_status, gss_ctx_id_t context_handle, int conf_req_flag, gss_qop_t qop_req, int * conf_state, gss_iov_buffer_desc * iov, int iov_count) {
  iakerb_ctx_id_t ctx = (iakerb_ctx_id_t)context_handle;
  if (ctx->gssc == ((gss_ctx_id_t)0))
    return (((OM_uint32)8UL) << 16);
  return krb5_gss_wrap_iov_length(minor_status, ctx->gssc, conf_req_flag, qop_req, conf_state, iov, iov_count);
}

c_fn OM_uint32 iakerb_gss_pseudo_random(OM_uint32 * minor_status, gss_ctx_id_t context_handle, int prf_key, const gss_buffer_t prf_in, ssize_t desired_output_len, gss_buffer_t prf_out) {
  iakerb_ctx_id_t ctx = (iakerb_ctx_id_t)context_handle;
  if (ctx->gssc == ((gss_ctx_id_t)0))
    return (((OM_uint32)8UL) << 16);
  return krb5_gss_pseudo_random(minor_status, ctx->gssc, prf_key, prf_in, desired_output_len, prf_out);
}

c_fn OM_uint32 iakerb_gss_get_mic_iov(OM_uint32 * minor_status, gss_ctx_id_t context_handle, gss_qop_t qop_req, gss_iov_buffer_desc * iov, int iov_count) {
  iakerb_ctx_id_t ctx = (iakerb_ctx_id_t)context_handle;
  if (ctx->gssc == ((gss_ctx_id_t)0))
    return (((OM_uint32)8UL) << 16);
  return krb5_gss_get_mic_iov(minor_status, ctx->gssc, qop_req, iov, iov_count);
}

c_fn OM_uint32 iakerb_gss_verify_mic_iov(OM_uint32 * minor_status, gss_ctx_id_t context_handle, gss_qop_t * qop_state, gss_iov_buffer_desc * iov, int iov_count) {
  iakerb_ctx_id_t ctx = (iakerb_ctx_id_t)context_handle;
  if (ctx->gssc == ((gss_ctx_id_t)0))
    return (((OM_uint32)8UL) << 16);
  return krb5_gss_verify_mic_iov(minor_status, ctx->gssc, qop_state, iov, iov_count);
}

c_fn OM_uint32 iakerb_gss_get_mic_iov_length(OM_uint32 * minor_status, gss_ctx_id_t context_handle, gss_qop_t qop_req, gss_iov_buffer_desc * iov, int iov_count) {
  iakerb_ctx_id_t ctx = (iakerb_ctx_id_t)context_handle;
  if (ctx->gssc == ((gss_ctx_id_t)0))
    return (((OM_uint32)8UL) << 16);
  return krb5_gss_get_mic_iov_length(minor_status, ctx->gssc, qop_req, iov, iov_count);
}

c_tu_end sourceTU

end Krb5.LibGssapiKrb5.Iakerb
