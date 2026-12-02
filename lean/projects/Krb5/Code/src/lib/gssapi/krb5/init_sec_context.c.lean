import C99.DSL

set_option maxRecDepth 2000000
set_option maxHeartbeats 0

namespace Krb5.LibGssapiKrb5.InitSecContext

open C99

c_tu_begin sourceTU "src/lib/gssapi/krb5/init_sec_context.c"


c_typedef unsigned char __uint8_t;

c_typedef short __int16_t;

c_typedef unsigned short __uint16_t;

c_typedef int __int32_t;

c_typedef unsigned int __uint32_t;

c_typedef long __int64_t;

c_typedef unsigned long __uint64_t;

c_typedef long __off_t;

c_typedef long __off64_t;

c_typedef long __time_t;

c_typedef long __ssize_t;

c_typedef unsigned int __socklen_t;

c_typedef __ssize_t ssize_t;

c_typedef __time_t time_t;

c_typedef unsigned long size_t;

c_typedef __int16_t int16_t;

c_typedef __int32_t int32_t;

c_typedef __int64_t int64_t;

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

c_fwd struct _profile_t;

c_typedef uint8_t krb5_octet;

c_typedef int16_t krb5_int16;

c_typedef uint16_t krb5_ui_2;

c_typedef int32_t krb5_int32;

c_typedef uint32_t krb5_ui_4;

c_typedef unsigned int krb5_boolean;

c_typedef unsigned int krb5_msgtype;

c_typedef unsigned int krb5_kvno;

c_typedef krb5_int32 krb5_addrtype;

c_typedef krb5_int32 krb5_enctype;

c_typedef krb5_int32 krb5_cksumtype;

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

c_proto krb5_error_code krb5_k_create_key(krb5_context context, const krb5_keyblock * key_data, krb5_key * out);

c_proto void krb5_k_free_key(krb5_context context, krb5_key key);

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

c_struct _krb5_pa_data {
  krb5_magic magic;
  krb5_preauthtype pa_type;
  unsigned int length;
  krb5_octet * contents;
};

c_typedef struct _krb5_pa_data krb5_pa_data;

c_struct _krb5_kdc_req {
  krb5_magic magic;
  krb5_msgtype msg_type;
  krb5_pa_data * * padata;
  krb5_flags kdc_options;
  krb5_principal client;
  krb5_principal server;
  krb5_timestamp from;
  krb5_timestamp till;
  krb5_timestamp rtime;
  krb5_int32 nonce;
  int nktypes;
  krb5_enctype * ktype;
  krb5_address * * addresses;
  krb5_enc_data authorization_data;
  krb5_authdata * * unenc_authdata;
  krb5_ticket * * second_ticket;
};

c_typedef struct _krb5_kdc_req krb5_kdc_req;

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

c_struct _krb5_ap_rep_enc_part {
  krb5_magic magic;
  krb5_timestamp ctime;
  krb5_int32 cusec;
  krb5_keyblock * subkey;
  krb5_ui_4 seq_number;
};

c_typedef struct _krb5_ap_rep_enc_part krb5_ap_rep_enc_part;

c_typedef krb5_error_code (*krb5_mk_req_checksum_func)(krb5_context, krb5_auth_context, void *, krb5_data * *);

c_fwd struct _krb5_ccache;

c_typedef struct _krb5_ccache * krb5_ccache;

c_proto krb5_error_code krb5_cc_retrieve_cred(krb5_context context, krb5_ccache cache, krb5_flags flags, krb5_creds * mcreds, krb5_creds * creds);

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

c_proto krb5_error_code krb5_init_context(krb5_context * context);

c_proto void krb5_free_context(krb5_context context);

c_proto krb5_error_code krb5_set_default_tgs_enctypes(krb5_context context, const krb5_enctype * etypes);

c_proto krb5_error_code krb5_get_credentials(krb5_context context, krb5_flags options, krb5_ccache ccache, krb5_creds * in_creds, krb5_creds * * out_creds);

c_proto krb5_error_code krb5_mk_req_extended(krb5_context context, krb5_auth_context * auth_context, krb5_flags ap_req_options, krb5_data * in_data, krb5_creds * in_creds, krb5_data * outbuf);

c_proto krb5_error_code krb5_mk_rep_dce(krb5_context context, krb5_auth_context auth_context, krb5_data * outbuf);

c_proto krb5_error_code krb5_rd_rep(krb5_context context, krb5_auth_context auth_context, const krb5_data * inbuf, krb5_ap_rep_enc_part * * repl);

c_proto krb5_error_code krb5_rd_error(krb5_context context, const krb5_data * enc_errbuf, krb5_error * * dec_error);

c_proto krb5_boolean krb5_principal_compare(krb5_context context, krb5_const_principal princ1, krb5_const_principal princ2);

c_proto krb5_boolean krb5_principal_compare_flags(krb5_context context, krb5_const_principal princ1, krb5_const_principal princ2, int flags);

c_proto void krb5_free_authdata(krb5_context context, krb5_authdata * * val);

c_proto void krb5_free_error(krb5_context context, krb5_error * val);

c_proto void krb5_free_creds(krb5_context context, krb5_creds * val);

c_proto void krb5_free_cred_contents(krb5_context context, krb5_creds * val);

c_proto void krb5_free_checksum_contents(krb5_context context, krb5_checksum * val);

c_proto void krb5_free_keyblock(krb5_context context, krb5_keyblock * val);

c_proto void krb5_free_ap_rep_enc_part(krb5_context context, krb5_ap_rep_enc_part * val);

c_proto void krb5_free_data(krb5_context context, krb5_data * val);

c_proto void krb5_free_data_contents(krb5_context context, krb5_data * val);

c_proto krb5_error_code krb5_timeofday(krb5_context context, krb5_timestamp * timeret);

c_proto krb5_error_code krb5_fwd_tgt_creds(krb5_context context, krb5_auth_context auth_context, const char * rhost, krb5_principal client, krb5_principal server, krb5_ccache cc, int forwardable, krb5_data * outbuf);

c_proto krb5_error_code krb5_auth_con_init(krb5_context context, krb5_auth_context * auth_context);

c_proto krb5_error_code krb5_auth_con_free(krb5_context context, krb5_auth_context auth_context);

c_proto krb5_error_code krb5_auth_con_setflags(krb5_context context, krb5_auth_context auth_context, krb5_int32 flags);

c_proto krb5_error_code krb5_auth_con_getflags(krb5_context context, krb5_auth_context auth_context, krb5_int32 * flags);

c_proto krb5_error_code krb5_auth_con_set_checksum_func(krb5_context context, krb5_auth_context auth_context, krb5_mk_req_checksum_func func, void * data);

c_proto krb5_error_code krb5_auth_con_setuseruserkey(krb5_context context, krb5_auth_context auth_context, krb5_keyblock * keyblock);

c_proto krb5_error_code krb5_auth_con_getsendsubkey(krb5_context ctx, krb5_auth_context ac, krb5_keyblock * * keyblock);

c_proto krb5_error_code krb5_auth_con_getsendsubkey_k(krb5_context ctx, krb5_auth_context ac, krb5_key * key);

c_proto krb5_error_code krb5_auth_con_setsendsubkey_k(krb5_context ctx, krb5_auth_context ac, krb5_key key);

c_proto krb5_error_code krb5_auth_con_getlocalseqnumber(krb5_context context, krb5_auth_context auth_context, krb5_int32 * seqnumber);

c_proto krb5_error_code krb5_auth_con_set_req_cksumtype(krb5_context context, krb5_auth_context auth_context, krb5_cksumtype cksumtype);

c_typedef krb5_int32 krb5_prompt_type;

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

c_proto void k5_buf_init_dynamic(struct k5buf * buf);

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

c_struct _krb5_algorithm_identifier {
  krb5_data algorithm;
  krb5_data parameters;
};

c_typedef struct _krb5_algorithm_identifier krb5_algorithm_identifier;

c_struct _krb5_pachecksum2 {
  krb5_data checksum;
  krb5_algorithm_identifier algorithmIdentifier;
};

c_typedef struct _krb5_pachecksum2 krb5_pachecksum2;

c_struct _krb5_pk_authenticator {
  krb5_int32 cusec;
  krb5_timestamp ctime;
  krb5_int32 nonce;
  krb5_data paChecksum;
  krb5_data * freshnessToken;
  krb5_pachecksum2 * paChecksum2;
};

c_typedef struct _krb5_pk_authenticator krb5_pk_authenticator;

c_struct _krb5_auth_pack {
  krb5_pk_authenticator pkAuthenticator;
  krb5_data clientPublicValue;
  krb5_algorithm_identifier * * supportedCMSTypes;
  krb5_data clientDHNonce;
  krb5_data * * supportedKDFs;
};

c_typedef struct _krb5_auth_pack krb5_auth_pack;

c_struct _krb5_external_principal_identifier {
  krb5_data subjectName;
  krb5_data issuerAndSerialNumber;
  krb5_data subjectKeyIdentifier;
};

c_typedef struct _krb5_external_principal_identifier krb5_external_principal_identifier;

c_struct _krb5_pa_pk_as_req {
  krb5_data signedAuthPack;
  krb5_external_principal_identifier * * trustedCertifiers;
  krb5_data kdcPkId;
};

c_typedef struct _krb5_pa_pk_as_req krb5_pa_pk_as_req;

c_struct _krb5_dh_rep_info {
  krb5_data dhSignedData;
  krb5_data serverDHNonce;
  krb5_data * kdfID;
};

c_typedef struct _krb5_dh_rep_info krb5_dh_rep_info;

c_struct _krb5_kdc_dh_key_info {
  krb5_data subjectPublicKey;
  krb5_int32 nonce;
  krb5_timestamp dhKeyExpiration;
};

c_typedef struct _krb5_kdc_dh_key_info krb5_kdc_dh_key_info;

c_struct _krb5_reply_key_pack {
  krb5_keyblock replyKey;
  krb5_checksum asChecksum;
};

c_typedef struct _krb5_reply_key_pack krb5_reply_key_pack;

c_fwd union krb5_pa_pk_as_rep_choices;

c_enum krb5_pa_pk_as_rep_selection { choice_pa_pk_as_rep_UNKNOWN = -1, choice_pa_pk_as_rep_dhInfo = 0, choice_pa_pk_as_rep_encKeyPack = 1 };

c_union krb5_pa_pk_as_rep_choices {
  krb5_dh_rep_info dh_Info;
  krb5_data encKeyPack;
};

c_struct _krb5_pa_pk_as_rep {
  enum krb5_pa_pk_as_rep_selection choice;
  union krb5_pa_pk_as_rep_choices u;
};

c_typedef struct _krb5_pa_pk_as_rep krb5_pa_pk_as_rep;

c_proto krb5_error_code krb5int_init_context_kdc(krb5_context * arg0);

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

c_fwd struct _krb5_key_data;

c_struct ldap_seqof_key_data {
  krb5_int32 mkvno;
  krb5_ui_2 kvno;
  struct _krb5_key_data * key_data;
  krb5_int16 n_key_data;
};

c_typedef struct ldap_seqof_key_data ldap_seqof_key_data;

c_struct _krb5int_access {
  krb5_error_code (*auth_con_get_subkey_enctype)(krb5_context, krb5_auth_context, krb5_enctype *);
  krb5_error_code (*mandatory_cksumtype)(krb5_context, krb5_enctype, krb5_cksumtype *);
  krb5_error_code (*ser_pack_int64)(int64_t, krb5_octet * *, size_t *);
  krb5_error_code (*ser_unpack_int64)(int64_t *, krb5_octet * *, size_t *);
  krb5_error_code (*asn1_ldap_encode_sequence_of_keys)(const ldap_seqof_key_data *, krb5_data * *);
  krb5_error_code (*asn1_ldap_decode_sequence_of_keys)(const krb5_data *, ldap_seqof_key_data * *);
  krb5_error_code (*encode_krb5_auth_pack)(const krb5_auth_pack *, krb5_data * *);
  krb5_error_code (*encode_krb5_kdc_dh_key_info)(const krb5_kdc_dh_key_info *, krb5_data * *);
  krb5_error_code (*encode_krb5_pa_pk_as_rep)(const krb5_pa_pk_as_rep *, krb5_data * *);
  krb5_error_code (*encode_krb5_pa_pk_as_req)(const krb5_pa_pk_as_req *, krb5_data * *);
  krb5_error_code (*encode_krb5_reply_key_pack)(const krb5_reply_key_pack *, krb5_data * *);
  krb5_error_code (*encode_krb5_td_dh_parameters)(krb5_algorithm_identifier *const *, krb5_data * *);
  krb5_error_code (*encode_krb5_td_trusted_certifiers)(krb5_external_principal_identifier *const *, krb5_data * *);
  krb5_error_code (*decode_krb5_auth_pack)(const krb5_data *, krb5_auth_pack * *);
  krb5_error_code (*decode_krb5_pa_pk_as_req)(const krb5_data *, krb5_pa_pk_as_req * *);
  krb5_error_code (*decode_krb5_pa_pk_as_rep)(const krb5_data *, krb5_pa_pk_as_rep * *);
  krb5_error_code (*decode_krb5_kdc_dh_key_info)(const krb5_data *, krb5_kdc_dh_key_info * *);
  krb5_error_code (*decode_krb5_principal_name)(const krb5_data *, krb5_principal_data * *);
  krb5_error_code (*decode_krb5_reply_key_pack)(const krb5_data *, krb5_reply_key_pack * *);
  krb5_error_code (*decode_krb5_td_dh_parameters)(const krb5_data *, krb5_algorithm_identifier * * *);
  krb5_error_code (*decode_krb5_td_trusted_certifiers)(const krb5_data *, krb5_external_principal_identifier * * *);
  krb5_error_code (*encode_krb5_kdc_req_body)(const krb5_kdc_req *, krb5_data * *);
  void (*free_kdc_req)(krb5_context, krb5_kdc_req *);
  void (*set_prompt_types)(krb5_context, krb5_prompt_type *);
};

c_typedef struct _krb5int_access krb5int_access;

c_proto krb5_error_code krb5int_accessor(krb5int_access * arg0, krb5_int32 arg1);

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

c_proto krb5_error_code krb5_auth_con_set_authdata_context(krb5_context context, krb5_auth_context auth_context, krb5_authdata_context ad_context);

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

c_typedef int gss_cred_usage_t;

c_typedef const gss_OID_desc * gss_const_OID;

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

c_fwd struct g_seqnum_state_st;

c_typedef struct g_seqnum_state_st * g_seqnum_state;

c_proto unsigned int gssint_g_token_size(const gss_OID_desc * mech, unsigned int body_size);

c_proto void gssint_g_make_token_header(struct k5buf * buf, const gss_OID_desc * mech, size_t body_size, int tok_type);

c_proto int gssint_g_verify_token_header(struct k5input * in, gss_const_OID expected_mech);

c_proto long gssint_g_seqstate_init(g_seqnum_state * state_out, uint64_t seqnum, int do_replay, int do_sequence, int wide);

c_proto OM_uint32 generic_gss_copy_oid(OM_uint32 * arg0, const gss_OID_desc *const arg1, gss_OID * arg2);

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

c_global extern const gss_OID gss_mech_krb5;

c_global extern const gss_OID gss_mech_krb5_old;

c_global extern const gss_OID gss_mech_krb5_wrong;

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

c_typedef struct _krb5_gss_ctx_id_rec krb5_gss_ctx_id_rec;

c_typedef struct _krb5_gss_ctx_id_rec * krb5_gss_ctx_id_t;

c_proto OM_uint32 kg_get_defcred(OM_uint32 * minor_status, gss_cred_id_t * cred);

c_proto krb5_error_code kg_checksum_channel_bindings(krb5_context context, gss_channel_bindings_t cb, krb5_checksum * cksum);

c_proto krb5_error_code kg_setup_keys(krb5_context context, krb5_gss_ctx_id_rec * ctx, krb5_key subkey, krb5_cksumtype * cksumtype);

c_proto OM_uint32 kg_sync_ccache_name(krb5_context context, OM_uint32 * minor_status);

c_proto OM_uint32 kg_cred_resolve(OM_uint32 * minor_status, krb5_context context, gss_cred_id_t cred_handle, gss_name_t target_name);

c_proto OM_uint32 krb5_gss_release_cred(OM_uint32 * arg0, gss_cred_id_t * arg1);

c_proto OM_uint32 krb5_gss_init_sec_context(OM_uint32 * arg0, gss_cred_id_t arg1, gss_ctx_id_t * arg2, gss_name_t arg3, gss_OID arg4, OM_uint32 arg5, OM_uint32 arg6, gss_channel_bindings_t arg7, gss_buffer_t arg8, gss_OID * arg9, gss_buffer_t arg10, OM_uint32 * arg11, OM_uint32 * arg12);

c_proto OM_uint32 krb5_gss_init_sec_context_ext(OM_uint32 * arg0, gss_cred_id_t arg1, gss_ctx_id_t * arg2, gss_name_t arg3, gss_OID arg4, OM_uint32 arg5, OM_uint32 arg6, gss_channel_bindings_t arg7, gss_buffer_t arg8, gss_OID * arg9, gss_buffer_t arg10, OM_uint32 * arg11, OM_uint32 * arg12, krb5_gss_ctx_ext_t arg13);

c_proto OM_uint32 krb5_gss_delete_sec_context(OM_uint32 * arg0, gss_ctx_id_t * arg1, gss_buffer_t arg2);

c_proto gss_OID krb5_gss_convert_static_mech_oid(gss_OID oid);

c_proto krb5_error_code kg_release_name(krb5_context context, krb5_gss_name_t * name);

c_proto krb5_error_code kg_duplicate_name(krb5_context context, const krb5_gss_name_t src, krb5_gss_name_t * dst);

c_proto krb5_boolean kg_compare_name(krb5_context context, krb5_gss_name_t name1, krb5_gss_name_t name2);

c_global extern k5_mutex_t kg_kdc_flag_mutex;

c_proto krb5_error_code krb5_gss_init_context(krb5_context * ctxp);

c_proto OM_uint32 krb5int_gss_use_kdc_context(OM_uint32 * arg0, const gss_OID arg1, const gss_OID arg2, gss_buffer_t arg3);

c_proto OM_uint32 gss_krb5int_initialize_library(void);

c_proto extern void krb5_gss_save_error_info(OM_uint32 minor_code, krb5_context ctx);

c_proto krb5_error_code iakerb_make_finished(krb5_context context, krb5_key key, const krb5_data * conv, krb5_data * * finished);

c_fn static inline krb5_error_code data_to_gss(krb5_data * input_k5data, gss_buffer_t output_buffer) {
  krb5_error_code code = 0;
  output_buffer->length = input_k5data->length;
  output_buffer->value = input_k5data->data;
  *input_k5data = empty_data();
  return code;
}

c_global int krb5_gss_dbg_client_expcreds = 0;

c_fn static krb5_error_code get_credentials(krb5_context context, krb5_gss_cred_id_t cred, krb5_gss_name_t server, krb5_timestamp now, krb5_timestamp endtime, krb5_creds * * out_creds) {
  krb5_error_code code;
  krb5_creds in_creds;
  krb5_creds evidence_creds;
  krb5_creds mcreds;
  krb5_creds * result_creds = ((void *)0);
  krb5_flags flags = 0;
  krb5_flags cmpflag = 0;
  krb5_principal_data server_data;
  *out_creds = ((void *)0);
  ((void)(&cred->lock));
  memset(&in_creds, 0, (sizeof(krb5_creds)));
  memset(&evidence_creds, 0, (sizeof(krb5_creds)));
  in_creds.client = in_creds.server = ((void *)0);
  ((void)(sizeof((__assert_single_arg(cred->name != ((void *)0))))), __c_stmt_expr({ if (cred->name != ((void *)0)) { } else __assert_fail("cred->name != NULL", "init_sec_context.c", 137, __PRETTY_FUNCTION__); }));
  server_data = *server->princ;
  if (cred->impersonator != ((void *)0) && server_data.type == 3)
    server_data.realm = empty_data();
  in_creds.server = &server_data;
  in_creds.client = cred->name->princ;
  in_creds.times.endtime = endtime;
  in_creds.authdata = ((void *)0);
  in_creds.keyblock.enctype = 0;
  if (cred->name->ad_context != ((void *)0)) {
    code = krb5_authdata_export_authdata(context, cred->name->ad_context, 2, &in_creds.authdata);
    if (code != 0)
      goto cleanup;
  }
  if (cred->impersonator != ((void *)0)) {
    if (server->princ->type == 3)
      cmpflag = 1;
    if (krb5_principal_compare_flags(context, cred->impersonator, server->princ, cmpflag)) {
      flags |= 2;
    } else {
      memset(&mcreds, 0, (sizeof((mcreds))));
      mcreds.magic = (-1760647408L);
      mcreds.server = cred->impersonator;
      mcreds.client = cred->name->princ;
      code = krb5_cc_retrieve_cred(context, cred->ccache, 32, &mcreds, &evidence_creds);
      if (code)
        goto cleanup;
      in_creds.client = cred->impersonator;
      in_creds.second_ticket = evidence_creds.ticket;
      flags = 4 | 64;
    }
  }
  if (cred->iakerb_mech)
    flags |= 2;
  code = krb5_get_credentials(context, flags, cred->ccache, &in_creds, &result_creds);
  if (code)
    goto cleanup;
  if (flags & 64) {
    if (!krb5_principal_compare(context, cred->name->princ, result_creds->client)) {
      code = (-1765328237L);
      goto cleanup;
    }
  }
  if (!krb5_gss_dbg_client_expcreds && ts_after(now, result_creds->times.endtime)) {
    code = (-1765328352L);
    goto cleanup;
  }
  *out_creds = result_creds;
  result_creds = ((void *)0);
  cleanup:
  krb5_free_authdata(context, in_creds.authdata);
  krb5_free_cred_contents(context, &evidence_creds);
  krb5_free_creds(context, result_creds);
  return code;
}

c_struct gss_checksum_data {
  krb5_gss_ctx_id_rec * ctx;
  krb5_gss_cred_id_t cred;
  krb5_checksum md5;
  krb5_data checksum_data;
  krb5_gss_ctx_ext_t exts;
};

c_fn static krb5_error_code make_gss_checksum(krb5_context context, krb5_auth_context auth_context, void * cksum_data, krb5_data * * out) {
  krb5_error_code code;
  krb5_int32 con_flags;
  struct gss_checksum_data * data = cksum_data;
  krb5_data credmsg;
  unsigned int junk;
  krb5_data * finished = ((void *)0);
  krb5_key send_subkey;
  struct k5buf buf;
  data->checksum_data = empty_data();
  credmsg.data = 0;
  if (data->ctx->gss_flags & 1) {
    krb5_auth_con_getflags(context, auth_context, &con_flags);
    krb5_auth_con_setflags(context, auth_context, con_flags & ~1);
    ((void)(sizeof((__assert_single_arg(data->cred->name != ((void *)0))))), __c_stmt_expr({ if (data->cred->name != ((void *)0)) { } else __assert_fail("data->cred->name != NULL", "init_sec_context.c", 271, __PRETTY_FUNCTION__); }));
    krb5_auth_con_getsendsubkey_k(context, auth_context, &send_subkey);
    krb5_auth_con_setsendsubkey_k(context, auth_context, ((void *)0));
    code = krb5_fwd_tgt_creds(context, auth_context, 0, data->cred->name->princ, data->ctx->there->princ, data->cred->ccache, 1, &credmsg);
    krb5_auth_con_setflags(context, auth_context, con_flags);
    krb5_auth_con_setsendsubkey_k(context, auth_context, send_subkey);
    krb5_k_free_key(context, send_subkey);
    if (code) {
      data->ctx->gss_flags &= ~(1 | 32768);
    } else {
      if (credmsg.length + 28 > 65535) {
        code = (-1765328323L);
        goto cleanup;
      }
    }
  }
  junk = 0;
  ((void)(sizeof((__assert_single_arg(data->exts != ((void *)0))))), __c_stmt_expr({ if (data->exts != ((void *)0)) { } else __assert_fail("data->exts != NULL", "init_sec_context.c", 318, __PRETTY_FUNCTION__); }));
  if (data->exts->iakerb.conv) {
    krb5_key key;
    code = krb5_auth_con_getsendsubkey_k(context, auth_context, &key);
    if (code != 0)
      goto cleanup;
    code = iakerb_make_finished(context, key, data->exts->iakerb.conv, &finished);
    if (code != 0) {
      krb5_k_free_key(context, key);
      goto cleanup;
    }
    krb5_k_free_key(context, key);
  }
  k5_buf_init_dynamic(&buf);
  k5_buf_add_uint32_le(&buf, data->md5.length);
  k5_buf_add_len(&buf, data->md5.contents, data->md5.length);
  k5_buf_add_uint32_le(&buf, data->ctx->gss_flags);
  if (credmsg.data != ((void *)0)) {
    k5_buf_add_uint16_le(&buf, 1);
    k5_buf_add_uint16_le(&buf, credmsg.length);
    k5_buf_add_len(&buf, credmsg.data, credmsg.length);
  }
  if (data->exts->iakerb.conv != ((void *)0)) {
    k5_buf_add_uint32_be(&buf, 2);
    k5_buf_add_uint32_be(&buf, finished->length);
    k5_buf_add_len(&buf, finished->data, finished->length);
  }
  while (junk.-)
    k5_buf_add_byte(&buf, 'i');
  code = k5_buf_status(&buf);
  if (code)
    goto cleanup;
  data->checksum_data = make_data(buf.data, buf.len);
  *out = &data->checksum_data;
  code = 0;
  cleanup:
  krb5_free_data_contents(context, &credmsg);
  krb5_free_data(context, finished);
  return code;
}

c_fn static krb5_error_code make_ap_req_v1(krb5_context context, krb5_gss_ctx_id_rec * ctx, krb5_gss_cred_id_t cred, krb5_creds * k_cred, krb5_authdata_context ad_context, gss_channel_bindings_t chan_bindings, gss_OID mech_type, int cbt_flag, gss_buffer_t token, krb5_gss_ctx_ext_t exts) {
  krb5_flags mk_req_flags = 0;
  krb5_error_code code;
  struct gss_checksum_data cksum_struct;
  krb5_checksum md5;
  krb5_data ap_req;
  unsigned char * t;
  unsigned int tlen;
  struct k5buf buf;
  ((void)(&cred->lock));
  ap_req.data = 0;
  if ((code = kg_checksum_channel_bindings(context, chan_bindings, &md5)))
    return (code);
  krb5_auth_con_set_req_cksumtype(context, ctx->auth_context, 32771);
  cksum_struct.md5 = md5;
  cksum_struct.ctx = ctx;
  cksum_struct.cred = cred;
  cksum_struct.checksum_data.data = ((void *)0);
  cksum_struct.exts = exts;
  krb5_auth_con_set_checksum_func(context, ctx->auth_context, make_gss_checksum, &cksum_struct);
  mk_req_flags = 1;
  if (ctx->gss_flags & 2)
    mk_req_flags |= 536870912 | 2;
  if (cbt_flag)
    mk_req_flags |= 4;
  krb5_auth_con_set_authdata_context(context, ctx->auth_context, ad_context);
  code = krb5_mk_req_extended(context, &ctx->auth_context, mk_req_flags, ((void *)0), k_cred, &ap_req);
  krb5_auth_con_set_authdata_context(context, ctx->auth_context, ((void *)0));
  krb5_free_checksum_contents(context, &cksum_struct.md5);
  krb5_free_data_contents(context, &cksum_struct.checksum_data);
  if (code)
    goto cleanup;
  ctx->krb_times = k_cred->times;
  ctx->krb_flags = k_cred->ticket_flags;
  if (ctx->gss_flags & 4096) {
    code = data_to_gss(&ap_req, token);
    if (code)
      goto cleanup;
  } else {
    tlen = gssint_g_token_size((gss_OID)mech_type, ap_req.length);
    t = gssalloc_malloc(tlen);
    if (t == ((void *)0)) {
      code = 12;
      goto cleanup;
    }
    k5_buf_init_fixed(&buf, t, tlen);
    gssint_g_make_token_header(&buf, mech_type, ap_req.length, 256);
    k5_buf_add_len(&buf, ap_req.data, ap_req.length);
    ((void)(sizeof((__assert_single_arg(buf.len == tlen)))), __c_stmt_expr({ if (buf.len == tlen) { } else __assert_fail("buf.len == tlen", "init_sec_context.c", 446, __PRETTY_FUNCTION__); }));
    token->length = tlen;
    token->value = (void *)t;
  }
  code = 0;
  cleanup:
  if (ap_req.data)
    krb5_free_data_contents(context, &ap_req);
  return (code);
}

c_fn static OM_uint32 kg_new_connection(OM_uint32 * minor_status, krb5_gss_cred_id_t cred, gss_ctx_id_t * context_handle, gss_name_t target_name, gss_OID mech_type, OM_uint32 req_flags, OM_uint32 time_req, gss_channel_bindings_t input_chan_bindings, gss_buffer_t input_token, gss_OID * actual_mech_type, gss_buffer_t output_token, OM_uint32 * ret_flags, OM_uint32 * time_rec, krb5_context context, krb5_gss_ctx_ext_t exts) {
  OM_uint32 major_status;
  krb5_error_code code;
  krb5_creds * k_cred = ((void *)0);
  krb5_gss_ctx_id_rec * ctx;
  krb5_gss_ctx_id_rec * ctx_free;
  krb5_timestamp now;
  gss_buffer_desc token;
  krb5_keyblock * keyblock;
  int cbt_flag = (req_flags & 2048) != 0;
  ((void)(&cred->lock));
  major_status = (((OM_uint32)13UL) << 16);
  token.length = 0;
  token.value = ((void *)0);
  if ((cred->usage != 1) && (cred->usage != 0)) {
    *minor_status = 0;
    return ((((OM_uint32)7UL) << 16));
  }
  if (input_token != ((gss_buffer_t)0) && input_token->length != 0) {
    *minor_status = 0;
    return ((((OM_uint32)9UL) << 16));
  }
  if ((ctx = (krb5_gss_ctx_id_rec *)malloc((sizeof(krb5_gss_ctx_id_rec)))) == ((void *)0)) {
    *minor_status = 12;
    return ((((OM_uint32)13UL) << 16));
  }
  memset(ctx, 0, (sizeof(krb5_gss_ctx_id_rec)));
  ctx->magic = (39756040L);
  ctx_free = ctx;
  if ((code = krb5_auth_con_init(context, &ctx->auth_context)))
    goto cleanup;
  krb5_auth_con_setflags(context, ctx->auth_context, 4);
  if (cred->req_enctypes) {
    if ((code = krb5_set_default_tgs_enctypes(context, cred->req_enctypes))) {
      goto cleanup;
    }
  }
  ctx->initiate = 1;
  ctx->seed_init = 0;
  ctx->seqstate = 0;
  if (context->enforce_ok_as_delegate && (req_flags & 1)) {
    req_flags &= ~1;
    req_flags |= 32768;
  }
  ctx->gss_flags = req_flags & (16 | 32 | 2 | 4 | 8 | 1 | 4096 | 8192 | 16384);
  ctx->gss_flags |= 256;
  if (!cred->suppress_ci_flags)
    ctx->gss_flags |= (16 | 32);
  if (req_flags & 4096)
    ctx->gss_flags |= 2;
  if ((code = krb5_timeofday(context, &now)))
    goto cleanup;
  if (time_req == 0 || time_req == ((OM_uint32)4294967295UL)) {
    ctx->krb_times.endtime = 0;
  } else {
    ctx->krb_times.endtime = ts_incr(now, time_req);
  }
  if ((code = kg_duplicate_name(context, cred->name, &ctx->here)))
    goto cleanup;
  if ((code = kg_duplicate_name(context, (krb5_gss_name_t)target_name, &ctx->there)))
    goto cleanup;
  code = get_credentials(context, cred, ctx->there, now, ctx->krb_times.endtime, &k_cred);
  if (code)
    goto cleanup;
  ctx->krb_times = k_cred->times;
  if ((req_flags & 32768) && (k_cred->ticket_flags & 262144))
    ctx->gss_flags |= 1 | 32768;
  if (generic_gss_copy_oid(minor_status, mech_type, &ctx->mech_used) != 0) {
    code = *minor_status;
    goto cleanup;
  }
  ctx->mech_used = krb5_gss_convert_static_mech_oid(ctx->mech_used);
  {
    krb5_int32 seq_temp;
    if ((code = make_ap_req_v1(context, ctx, cred, k_cred, ctx->here->ad_context, input_chan_bindings, mech_type, cbt_flag, &token, exts))) {
      if ((code == (-1765328189L)) || (code == (-1765328243L)) || (code == (39756044L)))
        major_status = (((OM_uint32)7UL) << 16);
      if (code == (-1765328352L))
        major_status = (((OM_uint32)11UL) << 16);
      goto cleanup;
    }
    krb5_auth_con_getlocalseqnumber(context, ctx->auth_context, &seq_temp);
    ctx->seq_send = (uint32_t)seq_temp;
    code = krb5_auth_con_getsendsubkey(context, ctx->auth_context, &keyblock);
    if (code != 0)
      goto cleanup;
    code = krb5_k_create_key(context, keyblock, &ctx->subkey);
    krb5_free_keyblock(context, keyblock);
    if (code != 0)
      goto cleanup;
  }
  ctx->enc = ((void *)0);
  ctx->seq = ((void *)0);
  ctx->have_acceptor_subkey = 0;
  code = kg_setup_keys(context, ctx, ctx->subkey, &ctx->cksumtype);
  if (code != 0)
    goto cleanup;
  if (!(ctx->gss_flags & 2)) {
    ctx->seq_recv = ctx->seq_send;
    code = gssint_g_seqstate_init(&ctx->seqstate, ctx->seq_recv, (ctx->gss_flags & 4) != 0, (ctx->gss_flags & 8) != 0, ctx->proto);
    if (code != 0)
      goto cleanup;
  }
  if (time_rec) {
    if ((code = krb5_timeofday(context, &now)))
      goto cleanup;
    *time_rec = ts_interval(now, ctx->krb_times.endtime);
  }
  *output_token = token;
  if (ret_flags)
    *ret_flags = ctx->gss_flags;
  if (actual_mech_type)
    *actual_mech_type = mech_type;
  *context_handle = (gss_ctx_id_t)ctx;
  ctx_free = ((void *)0);
  if (ctx->gss_flags & 2) {
    ctx->established = 0;
    major_status = (1 << (0 + 0));
  } else {
    ctx->gss_flags |= 128;
    ctx->established = 1;
    major_status = 0;
  }
  cleanup:
  krb5_free_creds(context, k_cred);
  if (ctx_free) {
    if (ctx_free->auth_context)
      krb5_auth_con_free(context, ctx_free->auth_context);
    if (ctx_free->here)
      kg_release_name(context, &ctx_free->here);
    if (ctx_free->there)
      kg_release_name(context, &ctx_free->there);
    if (ctx_free->subkey)
      krb5_k_free_key(context, ctx_free->subkey);
    free(ctx_free);
  }
  *minor_status = code;
  return (major_status);
}

c_fn static OM_uint32 mutual_auth(OM_uint32 * minor_status, gss_ctx_id_t * context_handle, gss_name_t target_name, gss_OID mech_type, OM_uint32 req_flags, OM_uint32 time_req, gss_channel_bindings_t input_chan_bindings, gss_buffer_t input_token, gss_OID * actual_mech_type, gss_buffer_t output_token, OM_uint32 * ret_flags, OM_uint32 * time_rec, krb5_context context) {
  OM_uint32 major_status;
  struct k5input in;
  uint16_t toktype;
  krb5_data body;
  krb5_ap_rep_enc_part * ap_rep_data;
  krb5_timestamp now;
  krb5_gss_ctx_id_rec * ctx;
  krb5_error * krb_error;
  krb5_error_code code;
  krb5int_access kaccess;
  major_status = (((OM_uint32)13UL) << 16);
  code = krb5int_accessor(&kaccess, (((krb5_int32)(((sizeof(krb5int_access)) & 65535) | (23 << 16))) & 4294967295U));
  if (code)
    goto fail;
  ctx = (krb5_gss_ctx_id_t)*context_handle;
  if ((ctx->established) || ((ctx->gss_flags & 2) == 0)) {
    code = (39756036L);
    goto fail;
  }
  if (!kg_compare_name(context, ctx->there, (krb5_gss_name_t)target_name)) {
    (void)krb5_gss_delete_sec_context(minor_status, context_handle, ((void *)0));
    code = 0;
    major_status = (((OM_uint32)2UL) << 16);
    goto fail;
  }
  if (input_token == ((gss_buffer_t)0)) {
    (void)krb5_gss_delete_sec_context(minor_status, context_handle, ((void *)0));
    code = 0;
    major_status = (((OM_uint32)9UL) << 16);
    goto fail;
  }
  if (ctx->gss_flags & 4096) {
    body = make_data(input_token->value, input_token->length);
  } else {
    k5_input_init(&in, input_token->value, input_token->length);
    if (!gssint_g_verify_token_header(&in, ctx->mech_used)) {
      *minor_status = 0;
      return ((((OM_uint32)9UL) << 16));
    }
    toktype = k5_input_get_uint16_be(&in);
    body = make_data((uint8_t *)in.ptr, in.len);
    if (toktype == 768) {
      code = krb5_rd_error(context, &body, &krb_error);
      if (code)
        goto fail;
      if (krb_error->error)
        code = (krb5_error_code)krb_error->error + (-1765328384L);
      else
        code = 0;
      krb5_free_error(context, krb_error);
      goto fail;
    } else
      if (toktype != 512) {
        *minor_status = 0;
        return ((((OM_uint32)9UL) << 16));
      }
  }
  code = krb5_rd_rep(context, ctx->auth_context, &body, &ap_rep_data);
  if (code) {
    krb5_auth_con_setuseruserkey(context, ctx->auth_context, &ctx->subkey->keyblock);
    if (krb5_rd_rep(context, ctx->auth_context, &body, &ap_rep_data) != 0)
      goto fail;
  }
  ctx->seq_recv = ap_rep_data->seq_number;
  code = gssint_g_seqstate_init(&ctx->seqstate, ctx->seq_recv, (ctx->gss_flags & 4) != 0, (ctx->gss_flags & 8) != 0, ctx->proto);
  if (code) {
    krb5_free_ap_rep_enc_part(context, ap_rep_data);
    goto fail;
  }
  if (ap_rep_data->subkey != ((void *)0) && (ctx->proto == 1 || (ctx->gss_flags & 4096) || ap_rep_data->subkey->enctype != ctx->subkey->keyblock.enctype)) {
    ctx->have_acceptor_subkey = 1;
    code = krb5_k_create_key(context, ap_rep_data->subkey, &ctx->acceptor_subkey);
    if (code) {
      krb5_free_ap_rep_enc_part(context, ap_rep_data);
      goto fail;
    }
    code = kg_setup_keys(context, ctx, ctx->acceptor_subkey, &ctx->acceptor_subkey_cksumtype);
    if (code) {
      krb5_free_ap_rep_enc_part(context, ap_rep_data);
      goto fail;
    }
  }
  krb5_free_ap_rep_enc_part(context, ap_rep_data);
  if (ctx->gss_flags & 4096) {
    krb5_data outbuf;
    code = krb5_mk_rep_dce(context, ctx->auth_context, &outbuf);
    if (code)
      goto fail;
    code = data_to_gss(&outbuf, output_token);
    if (code)
      goto fail;
  }
  ctx->established = 1;
  if (time_rec) {
    if ((code = krb5_timeofday(context, &now)))
      goto fail;
    *time_rec = ts_interval(now, ctx->krb_times.endtime);
  }
  if (ret_flags)
    *ret_flags = ctx->gss_flags;
  if (actual_mech_type)
    *actual_mech_type = mech_type;
  *minor_status = 0;
  return 0;
  fail:
  (void)krb5_gss_delete_sec_context(minor_status, context_handle, ((void *)0));
  *minor_status = code;
  return (major_status);
}

c_fn OM_uint32 krb5_gss_init_sec_context_ext(OM_uint32 * minor_status, gss_cred_id_t claimant_cred_handle, gss_ctx_id_t * context_handle, gss_name_t target_name, gss_OID mech_type, OM_uint32 req_flags, OM_uint32 time_req, gss_channel_bindings_t input_chan_bindings, gss_buffer_t input_token, gss_OID * actual_mech_type, gss_buffer_t output_token, OM_uint32 * ret_flags, OM_uint32 * time_rec, krb5_gss_ctx_ext_t exts) {
  krb5_context context;
  gss_cred_id_t defcred = ((gss_cred_id_t)0);
  krb5_gss_cred_id_t cred;
  krb5_error_code kerr;
  OM_uint32 major_status;
  OM_uint32 tmp_min_stat;
  if (*context_handle == ((gss_ctx_id_t)0)) {
    kerr = krb5_gss_init_context(&context);
    if (kerr) {
      *minor_status = kerr;
      return (((OM_uint32)13UL) << 16);
    }
    if (((kg_sync_ccache_name(context, minor_status)) & ((((OM_uint32)255UL) << 24) | (((OM_uint32)255UL) << 16)))) {
      krb5_gss_save_error_info(*minor_status, context);
      krb5_free_context(context);
      return (((OM_uint32)13UL) << 16);
    }
  } else {
    context = ((krb5_gss_ctx_id_rec *)*context_handle)->k5_context;
  }
  major_status = (((OM_uint32)13UL) << 16);
  output_token->length = 0;
  output_token->value = ((void *)0);
  if (actual_mech_type)
    *actual_mech_type = ((void *)0);
  if (mech_type == ((gss_OID)0) || (((mech_type)->length == (gss_mech_krb5)->length) && (memcmp((mech_type)->elements, (gss_mech_krb5)->elements, (mech_type)->length) == 0))) {
    mech_type = (gss_OID)gss_mech_krb5;
  } else
    if ((((mech_type)->length == (gss_mech_krb5_old)->length) && (memcmp((mech_type)->elements, (gss_mech_krb5_old)->elements, (mech_type)->length) == 0))) {
      mech_type = (gss_OID)gss_mech_krb5_old;
    } else
      if ((((mech_type)->length == (gss_mech_krb5_wrong)->length) && (memcmp((mech_type)->elements, (gss_mech_krb5_wrong)->elements, (mech_type)->length) == 0))) {
        mech_type = (gss_OID)gss_mech_krb5_wrong;
      } else
        if ((((mech_type)->length == (gss_mech_iakerb)->length) && (memcmp((mech_type)->elements, (gss_mech_iakerb)->elements, (mech_type)->length) == 0))) {
          mech_type = (gss_OID)gss_mech_iakerb;
        } else {
          *minor_status = 0;
          if (*context_handle == ((gss_ctx_id_t)0))
            krb5_free_context(context);
          return ((((OM_uint32)1UL) << 16));
        }
  if (*context_handle == ((gss_ctx_id_t)0)) {
    if (claimant_cred_handle == ((gss_cred_id_t)0)) {
      major_status = kg_get_defcred(minor_status, &defcred);
      if (major_status && ((major_status) & ((((OM_uint32)255UL) << 24) | (((OM_uint32)255UL) << 16)))) {
        if (*context_handle == ((gss_ctx_id_t)0))
          krb5_free_context(context);
        return (major_status);
      }
      claimant_cred_handle = defcred;
    }
    major_status = kg_cred_resolve(minor_status, context, claimant_cred_handle, target_name);
    if (((major_status) & ((((OM_uint32)255UL) << 24) | (((OM_uint32)255UL) << 16)))) {
      krb5_gss_save_error_info(*minor_status, context);
      krb5_gss_release_cred(&tmp_min_stat, &defcred);
      if (*context_handle == ((gss_ctx_id_t)0))
        krb5_free_context(context);
      return (major_status);
    }
    cred = (krb5_gss_cred_id_t)claimant_cred_handle;
    major_status = kg_new_connection(minor_status, cred, context_handle, target_name, mech_type, req_flags, time_req, input_chan_bindings, input_token, actual_mech_type, output_token, ret_flags, time_rec, context, exts);
    k5_mutex_unlock(&cred->lock);
    krb5_gss_release_cred(&tmp_min_stat, &defcred);
    if (*context_handle == ((gss_ctx_id_t)0)) {
      krb5_gss_save_error_info(*minor_status, context);
      krb5_free_context(context);
    } else
      ((krb5_gss_ctx_id_rec *)*context_handle)->k5_context = context;
  } else {
    major_status = mutual_auth(minor_status, context_handle, target_name, mech_type, req_flags, time_req, input_chan_bindings, input_token, actual_mech_type, output_token, ret_flags, time_rec, context);
  }
  return (major_status);
}

c_global k5_mutex_t kg_kdc_flag_mutex = { .__data = { 0, 0, 0, 0, PTHREAD_MUTEX_TIMED_NP, 0, 0, { ((void *)0), ((void *)0) } } };

c_global static int kdc_flag = 0;

c_fn krb5_error_code krb5_gss_init_context(krb5_context * ctxp) {
  krb5_error_code err;
  int is_kdc;
  err = gss_krb5int_initialize_library();
  if (err)
    return err;
  k5_mutex_lock(&kg_kdc_flag_mutex);
  is_kdc = kdc_flag;
  k5_mutex_unlock(&kg_kdc_flag_mutex);
  if (is_kdc)
    return krb5int_init_context_kdc(ctxp);
  return krb5_init_context(ctxp);
}

c_fn OM_uint32 krb5int_gss_use_kdc_context(OM_uint32 * minor_status, const gss_OID desired_mech, const gss_OID desired_object, gss_buffer_t value) {
  OM_uint32 err;
  *minor_status = 0;
  err = gss_krb5int_initialize_library();
  if (err)
    return err;
  k5_mutex_lock(&kg_kdc_flag_mutex);
  kdc_flag = 1;
  k5_mutex_unlock(&kg_kdc_flag_mutex);
  return 0;
}

c_fn OM_uint32 krb5_gss_init_sec_context(OM_uint32 * minor_status, gss_cred_id_t claimant_cred_handle, gss_ctx_id_t * context_handle, gss_name_t target_name, gss_OID mech_type, OM_uint32 req_flags, OM_uint32 time_req, gss_channel_bindings_t input_chan_bindings, gss_buffer_t input_token, gss_OID * actual_mech_type, gss_buffer_t output_token, OM_uint32 * ret_flags, OM_uint32 * time_rec) {
  krb5_gss_ctx_ext_rec exts;
  memset(&exts, 0, (sizeof((exts))));
  return krb5_gss_init_sec_context_ext(minor_status, claimant_cred_handle, context_handle, target_name, mech_type, req_flags, time_req, input_chan_bindings, input_token, actual_mech_type, output_token, ret_flags, time_rec, &exts);
}

c_tu_end sourceTU

end Krb5.LibGssapiKrb5.InitSecContext
