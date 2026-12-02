import C99.DSL

set_option maxRecDepth 2000000
set_option maxHeartbeats 0

namespace Krb5.LibGssapiKrb5.AcceptSecContext

open C99

c_tu_begin sourceTU "src/lib/gssapi/krb5/accept_sec_context.c"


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

c_proto int k5_bcmp(const void * p1, const void * p2, size_t n);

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

c_proto void krb5_k_free_key(krb5_context context, krb5_key key);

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

c_struct _krb5_authenticator {
  krb5_magic magic;
  krb5_principal client;
  krb5_checksum * checksum;
  krb5_int32 cusec;
  krb5_timestamp ctime;
  krb5_keyblock * subkey;
  krb5_ui_4 seq_number;
  krb5_authdata * * authorization_data;
};

c_typedef struct _krb5_authenticator krb5_authenticator;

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

c_struct krb5_replay_data {
  krb5_timestamp timestamp;
  krb5_int32 usec;
  krb5_ui_4 seq;
};

c_typedef struct krb5_replay_data krb5_replay_data;

c_fwd struct _krb5_ccache;

c_typedef struct _krb5_ccache * krb5_ccache;

c_proto krb5_error_code krb5_cc_initialize(krb5_context context, krb5_ccache cache, krb5_principal principal);

c_proto krb5_error_code krb5_cc_destroy(krb5_context context, krb5_ccache cache);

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

c_proto void krb5_free_context(krb5_context context);

c_proto void krb5_free_tgt_creds(krb5_context context, krb5_creds * * tgts);

c_proto krb5_error_code krb5_mk_rep(krb5_context context, krb5_auth_context auth_context, krb5_data * outbuf);

c_proto krb5_error_code krb5_rd_rep_dce(krb5_context context, krb5_auth_context auth_context, const krb5_data * inbuf, krb5_ui_4 * nonce);

c_proto krb5_error_code krb5_mk_error(krb5_context context, const krb5_error * dec_err, krb5_data * enc_err);

c_proto krb5_error_code krb5_find_authdata(krb5_context context, krb5_authdata *const * ticket_authdata, krb5_authdata *const * ap_req_authdata, krb5_authdatatype ad_type, krb5_authdata * * * results);

c_proto krb5_error_code krb5_merge_authdata(krb5_context context, krb5_authdata *const * inauthdat1, krb5_authdata *const * inauthdat2, krb5_authdata * * * outauthdat);

c_proto void krb5_free_authenticator(krb5_context context, krb5_authenticator * val);

c_proto void krb5_free_authdata(krb5_context context, krb5_authdata * * val);

c_proto void krb5_free_data(krb5_context context, krb5_data * val);

c_proto void krb5_free_data_contents(krb5_context context, krb5_data * val);

c_proto krb5_error_code krb5_us_timeofday(krb5_context context, krb5_timestamp * seconds, krb5_int32 * microseconds);

c_proto krb5_error_code krb5_timeofday(krb5_context context, krb5_timestamp * timeret);

c_proto krb5_error_code krb5_rd_cred(krb5_context context, krb5_auth_context auth_context, krb5_data * creddata, krb5_creds * * * creds_out, krb5_replay_data * rdata_out);

c_proto krb5_error_code krb5_auth_con_init(krb5_context context, krb5_auth_context * auth_context);

c_proto krb5_error_code krb5_auth_con_free(krb5_context context, krb5_auth_context auth_context);

c_proto krb5_error_code krb5_auth_con_setflags(krb5_context context, krb5_auth_context auth_context, krb5_int32 flags);

c_proto krb5_error_code krb5_auth_con_getflags(krb5_context context, krb5_auth_context auth_context, krb5_int32 * flags);

c_proto krb5_error_code krb5_auth_con_setaddrs(krb5_context context, krb5_auth_context auth_context, krb5_address * local_addr, krb5_address * remote_addr);

c_proto krb5_error_code krb5_auth_con_getkey_k(krb5_context context, krb5_auth_context auth_context, krb5_key * key);

c_proto krb5_error_code krb5_auth_con_getsendsubkey_k(krb5_context ctx, krb5_auth_context ac, krb5_key * key);

c_proto krb5_error_code krb5_auth_con_getrecvsubkey_k(krb5_context ctx, krb5_auth_context ac, krb5_key * key);

c_proto krb5_error_code krb5_auth_con_getlocalseqnumber(krb5_context context, krb5_auth_context auth_context, krb5_int32 * seqnumber);

c_proto krb5_error_code krb5_auth_con_getremoteseqnumber(krb5_context context, krb5_auth_context auth_context, krb5_int32 * seqnumber);

c_proto krb5_error_code krb5_auth_con_setrcache(krb5_context context, krb5_auth_context auth_context, krb5_rcache rcache);

c_proto krb5_error_code krb5_auth_con_getauthenticator(krb5_context context, krb5_auth_context auth_context, krb5_authenticator * * authenticator);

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

c_proto krb5_error_code encode_krb5_ticket(const krb5_ticket * rep, krb5_data * * code);

c_proto krb5_error_code decode_krb5_ap_req(const krb5_data * output, krb5_ap_req * * rep);

c_fwd struct _krb5_key_data;

c_struct ldap_seqof_key_data {
  krb5_int32 mkvno;
  krb5_ui_2 kvno;
  struct _krb5_key_data * key_data;
  krb5_int16 n_key_data;
};

c_typedef struct ldap_seqof_key_data ldap_seqof_key_data;

c_proto krb5_error_code k5_cc_store_primary_cred(krb5_context arg0, krb5_ccache arg1, krb5_creds * arg2);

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

c_proto void krb5_free_ap_req(krb5_context arg0, krb5_ap_req * arg1);

c_proto krb5_error_code krb5_rd_req_decoded(krb5_context arg0, krb5_auth_context * arg1, const krb5_ap_req * arg2, krb5_const_principal arg3, krb5_keytab arg4, krb5_flags * arg5, krb5_ticket * * arg6);

c_proto krb5_error_code krb5_auth_con_setpermetypes(krb5_context arg0, krb5_auth_context arg1, const krb5_enctype * arg2);

c_proto krb5_error_code krb5_auth_con_get_authdata_context(krb5_context context, krb5_auth_context auth_context, krb5_authdata_context * ad_context);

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

c_fwd struct g_seqnum_state_st;

c_typedef struct g_seqnum_state_st * g_seqnum_state;

c_proto unsigned int gssint_g_token_size(const gss_OID_desc * mech, unsigned int body_size);

c_proto void gssint_g_make_token_header(struct k5buf * buf, const gss_OID_desc * mech, size_t body_size, int tok_type);

c_proto int gssint_g_get_token_header(struct k5input * in, gss_OID oid_out, size_t * token_len_out);

c_proto long gssint_g_seqstate_init(g_seqnum_state * state_out, uint64_t seqnum, int do_replay, int do_sequence, int wide);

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

c_proto krb5_error_code kg_checksum_channel_bindings(krb5_context context, gss_channel_bindings_t cb, krb5_checksum * cksum);

c_proto krb5_error_code kg_setup_keys(krb5_context context, krb5_gss_ctx_id_rec * ctx, krb5_key subkey, krb5_cksumtype * cksumtype);

c_proto OM_uint32 kg_cred_resolve(OM_uint32 * minor_status, krb5_context context, gss_cred_id_t cred_handle, gss_name_t target_name);

c_proto OM_uint32 krb5_gss_acquire_cred(OM_uint32 * arg0, gss_name_t arg1, OM_uint32 arg2, gss_OID_set arg3, gss_cred_usage_t arg4, gss_cred_id_t * arg5, gss_OID_set * arg6, OM_uint32 * arg7);

c_proto OM_uint32 krb5_gss_release_cred(OM_uint32 * arg0, gss_cred_id_t * arg1);

c_proto OM_uint32 krb5_gss_accept_sec_context(OM_uint32 * arg0, gss_ctx_id_t * arg1, gss_cred_id_t arg2, gss_buffer_t arg3, gss_channel_bindings_t arg4, gss_name_t * arg5, gss_OID * arg6, gss_buffer_t arg7, OM_uint32 * arg8, OM_uint32 * arg9, gss_cred_id_t * arg10);

c_proto OM_uint32 krb5_gss_accept_sec_context_ext(OM_uint32 * arg0, gss_ctx_id_t * arg1, gss_cred_id_t arg2, gss_buffer_t arg3, gss_channel_bindings_t arg4, gss_name_t * arg5, gss_OID * arg6, gss_buffer_t arg7, OM_uint32 * arg8, OM_uint32 * arg9, gss_cred_id_t * arg10, krb5_gss_ctx_ext_t arg11);

c_proto OM_uint32 krb5_gss_delete_sec_context(OM_uint32 * arg0, gss_ctx_id_t * arg1, gss_buffer_t arg2);

c_proto krb5_error_code kg_release_cred(krb5_context context, krb5_gss_cred_id_t cred);

c_proto krb5_error_code kg_init_name(krb5_context context, krb5_principal principal, char * service, char * host, krb5_authdata_context ad_context, krb5_flags flags, krb5_gss_name_t * name);

c_proto krb5_error_code kg_release_name(krb5_context context, krb5_gss_name_t * name);

c_proto krb5_error_code kg_duplicate_name(krb5_context context, const krb5_gss_name_t src, krb5_gss_name_t * dst);

c_proto OM_uint32 kg_compose_deleg_cred(OM_uint32 * minor_status, krb5_gss_cred_id_t impersonator_cred, krb5_creds * subject_creds, OM_uint32 time_req, krb5_gss_cred_id_t * output_cred, OM_uint32 * time_rec, krb5_context context);

c_proto krb5_error_code krb5_gss_init_context(krb5_context * ctxp);

c_proto extern void krb5_gss_save_error_string(OM_uint32 minor_code, char * msg);

c_proto extern void krb5_gss_save_error_info(OM_uint32 minor_code, krb5_context ctx);

c_proto krb5_error_code iakerb_verify_finished(krb5_context context, krb5_key key, const krb5_data * conv, const krb5_data * finished);

c_fn static inline krb5_error_code data_to_gss(krb5_data * input_k5data, gss_buffer_t output_buffer) {
  krb5_error_code code = 0;
  output_buffer->length = input_k5data->length;
  output_buffer->value = input_k5data->data;
  *input_k5data = empty_data();
  return code;
}

c_fn static OM_uint32 create_constrained_deleg_creds(OM_uint32 * minor_status, krb5_gss_cred_id_t verifier_cred_handle, krb5_ticket * ticket, krb5_gss_cred_id_t * out_cred, krb5_context context) {
  OM_uint32 major_status;
  krb5_creds krb_creds;
  krb5_data * data;
  krb5_error_code code;
  ((void)(sizeof((__assert_single_arg(out_cred != ((void *)0))))), __c_stmt_expr({ if (out_cred != ((void *)0)) { } else __assert_fail("out_cred != NULL", "accept_sec_context.c", 128, __PRETTY_FUNCTION__); }));
  ((void)(sizeof((__assert_single_arg(verifier_cred_handle->usage == 0)))), __c_stmt_expr({ if (verifier_cred_handle->usage == 0) { } else __assert_fail("verifier_cred_handle->usage == GSS_C_BOTH", "accept_sec_context.c", 129, __PRETTY_FUNCTION__); }));
  memset(&krb_creds, 0, (sizeof((krb_creds))));
  krb_creds.client = ticket->enc_part2->client;
  krb_creds.server = ticket->server;
  krb_creds.keyblock = *(ticket->enc_part2->session);
  krb_creds.ticket_flags = ticket->enc_part2->flags;
  krb_creds.times = ticket->enc_part2->times;
  krb_creds.magic = (-1760647408L);
  krb_creds.authdata = ((void *)0);
  code = encode_krb5_ticket(ticket, &data);
  if (code) {
    *minor_status = code;
    return (((OM_uint32)13UL) << 16);
  }
  krb_creds.ticket = *data;
  major_status = kg_compose_deleg_cred(minor_status, verifier_cred_handle, &krb_creds, ((OM_uint32)4294967295UL), out_cred, ((void *)0), context);
  krb5_free_data(context, data);
  return major_status;
}

c_fn static krb5_error_code rd_and_store_for_creds(krb5_context context, krb5_auth_context auth_context, krb5_data * inbuf, krb5_gss_cred_id_t * out_cred) {
  krb5_creds * * creds = ((void *)0);
  krb5_error_code retval;
  krb5_ccache ccache = ((void *)0);
  krb5_gss_cred_id_t cred = ((void *)0);
  krb5_auth_context new_auth_ctx = ((void *)0);
  krb5_int32 flags_org;
  if (out_cred == ((void *)0))
    return 0;
  if ((retval = krb5_auth_con_getflags(context, auth_context, &flags_org)))
    return retval;
  krb5_auth_con_setflags(context, auth_context, 0);
  if (krb5_rd_cred(context, auth_context, inbuf, &creds, ((void *)0))) {
    if ((retval = krb5_auth_con_init(context, &new_auth_ctx)))
      goto cleanup;
    krb5_auth_con_setflags(context, new_auth_ctx, 0);
    if ((retval = krb5_rd_cred(context, new_auth_ctx, inbuf, &creds, ((void *)0))))
      goto cleanup;
  }
  if (creds[0] == ((void *)0))
    goto cleanup;
  if ((retval = krb5_cc_new_unique(context, "MEMORY", ((void *)0), &ccache))) {
    ccache = ((void *)0);
    goto cleanup;
  }
  if ((retval = krb5_cc_initialize(context, ccache, creds[0]->client)))
    goto cleanup;
  if ((retval = k5_cc_store_primary_cred(context, ccache, creds[0])))
    goto cleanup;
  cred = k5alloc((sizeof((*cred))), &retval);
  if (cred == ((void *)0))
    goto cleanup;
  retval = k5_mutex_init(&cred->lock);
  if (retval)
    goto cleanup;
  retval = kg_init_name(context, creds[0]->client, ((void *)0), ((void *)0), ((void *)0), 0, &cred->name);
  if (retval) {
    (k5_os_mutex_destroy(&cred->lock));
    goto cleanup;
  }
  cred->usage = 1;
  cred->keytab = ((void *)0);
  cred->expire = creds[0]->times.endtime;
  cred->ccache = ccache;
  cred->destroy_ccache = 1;
  ccache = ((void *)0);
  *out_cred = cred;
  cred = ((void *)0);
  cleanup:
  if (creds)
    krb5_free_tgt_creds(context, creds);
  if (ccache)
    (void)krb5_cc_destroy(context, ccache);
  free(cred);
  if (new_auth_ctx)
    krb5_auth_con_free(context, new_auth_ctx);
  krb5_auth_con_setflags(context, auth_context, flags_org);
  return retval;
}

c_fn static OM_uint32 kg_accept_dce(OM_uint32 * minor_status, gss_ctx_id_t * context_handle, gss_cred_id_t verifier_cred_handle, gss_buffer_t input_token, gss_channel_bindings_t input_chan_bindings, gss_name_t * src_name, gss_OID * mech_type, gss_buffer_t output_token, OM_uint32 * ret_flags, OM_uint32 * time_rec, gss_cred_id_t * delegated_cred_handle) {
  krb5_error_code code;
  krb5_gss_ctx_id_rec * ctx = 0;
  krb5_timestamp now;
  krb5_gss_name_t name = ((void *)0);
  krb5_ui_4 nonce = 0;
  krb5_data ap_rep;
  OM_uint32 major_status = (((OM_uint32)13UL) << 16);
  output_token->length = 0;
  output_token->value = ((void *)0);
  if (mech_type)
    *mech_type = ((gss_OID)0);
  if (delegated_cred_handle)
    *delegated_cred_handle = ((gss_cred_id_t)0);
  ctx = (krb5_gss_ctx_id_rec *)*context_handle;
  code = krb5_timeofday(ctx->k5_context, &now);
  if (code != 0) {
    major_status = (((OM_uint32)13UL) << 16);
    goto fail;
  }
  ap_rep.data = input_token->value;
  ap_rep.length = input_token->length;
  code = krb5_rd_rep_dce(ctx->k5_context, ctx->auth_context, &ap_rep, &nonce);
  if (code != 0) {
    major_status = (((OM_uint32)13UL) << 16);
    goto fail;
  }
  ctx->established = 1;
  if (src_name) {
    code = kg_duplicate_name(ctx->k5_context, ctx->there, &name);
    if (code) {
      major_status = (((OM_uint32)13UL) << 16);
      goto fail;
    }
    *src_name = (gss_name_t)name;
  }
  if (mech_type)
    *mech_type = ctx->mech_used;
  if (time_rec) {
    *time_rec = ts_interval(ts_incr(now, -ctx->k5_context->clockskew), ctx->krb_times.endtime);
  }
  if (ret_flags)
    *ret_flags = (ctx->gss_flags & ~1);
  *minor_status = 0;
  return 0;
  fail:
  (void)krb5_gss_delete_sec_context(minor_status, (gss_ctx_id_t *)&ctx, ((void *)0));
  *context_handle = ((gss_ctx_id_t)0);
  *minor_status = code;
  return major_status;
}

c_fn static krb5_error_code kg_process_extension(krb5_context context, krb5_auth_context auth_context, int ext_type, krb5_data * ext_data, krb5_gss_ctx_ext_t exts) {
  krb5_error_code code = 0;
  ((void)(sizeof((__assert_single_arg(exts != ((void *)0))))), __c_stmt_expr({ if (exts != ((void *)0)) { } else __assert_fail("exts != NULL", "accept_sec_context.c", 366, __PRETTY_FUNCTION__); }));
  switch (ext_type) {
  case 2:
    if (exts->iakerb.conv == ((void *)0)) {
      code = (-1765328344L);
    } else {
      krb5_key key;
      code = krb5_auth_con_getrecvsubkey_k(context, auth_context, &key);
      if (code != 0)
        break;
      code = iakerb_verify_finished(context, key, exts->iakerb.conv, ext_data);
      if (code == 0)
        exts->iakerb.verified = 1;
      krb5_k_free_key(context, key);
    }
  break;
  default:
    break;
  }
  return code;
}

c_global static const uint8_t null_cb[16];

c_fn static krb5_error_code check_cbt(krb5_context context, krb5_authdata *const * authdata, krb5_boolean * cbt_out) {
  krb5_error_code code;
  krb5_authdata * * ad;
  uint32_t ad_ap_options;
  const uint32_t KERB_AP_OPTIONS_CBT = 16384;
  *cbt_out = 0;
  code = krb5_find_authdata(context, ((void *)0), authdata, 143, &ad);
  if (code || ad == ((void *)0))
    return code;
  if (ad[1] != ((void *)0) || ad[0]->length != 4) {
    code = (-1765328344L);
  } else {
    ad_ap_options = load_32_le(ad[0]->contents);
    if (ad_ap_options & KERB_AP_OPTIONS_CBT)
      *cbt_out = 1;
  }
  krb5_free_authdata(context, ad);
  return code;
}

c_fn static OM_uint32 process_checksum(OM_uint32 * minor_status, krb5_context context, gss_channel_bindings_t acceptor_cb, krb5_auth_context auth_context, krb5_flags ap_req_options, krb5_authenticator * authenticator, krb5_gss_ctx_ext_t exts, krb5_gss_cred_id_t * deleg_out, krb5_ui_4 * flags_out, krb5_error_code * code_out) {
  krb5_error_code code = 0;
  OM_uint32 status;
  OM_uint32 option_id;
  OM_uint32 token_flags;
  size_t cb_len;
  size_t option_len;
  krb5_boolean valid;
  krb5_boolean client_cbt;
  krb5_boolean token_cb_present = 0;
  krb5_boolean cb_match = 0;
  krb5_key subkey;
  krb5_data option;
  krb5_data empty = empty_data();
  krb5_checksum cb_cksum;
  const uint8_t * token_cb;
  const uint8_t * option_bytes;
  struct k5input in;
  const krb5_checksum * cksum = authenticator->checksum;
  cb_cksum.contents = ((void *)0);
  if (cksum == ((void *)0)) {
    *flags_out = 0;
  } else
    if (cksum->checksum_type != 32771) {
      code = krb5_auth_con_getkey_k(context, auth_context, &subkey);
      if (code) {
        status = (((OM_uint32)13UL) << 16);
        goto fail;
      }
      code = krb5_k_verify_checksum(context, subkey, 10, &empty, cksum, &valid);
      krb5_k_free_key(context, subkey);
      if (code || !valid) {
        status = (((OM_uint32)6UL) << 16);
        goto fail;
      }
      *flags_out = 4 | 8;
      if (ap_req_options & 536870912)
        *flags_out |= 2;
    } else {
      if (cksum->length < (4 + 16 + 4)) {
        status = (((OM_uint32)4UL) << 16);
        goto fail;
      }
      k5_input_init(&in, cksum->contents, cksum->length);
      cb_len = k5_input_get_uint32_le(&in);
      if (cb_len != 16) {
        code = (39756038L);
        status = (((OM_uint32)13UL) << 16);
        goto fail;
      }
      token_cb = k5_input_get_bytes(&in, cb_len);
      if (acceptor_cb != ((gss_channel_bindings_t)0)) {
        code = kg_checksum_channel_bindings(context, acceptor_cb, &cb_cksum);
        if (code) {
          status = (((OM_uint32)4UL) << 16);
          goto fail;
        }
        ((void)(sizeof((__assert_single_arg(cb_cksum.length == cb_len)))), __c_stmt_expr({ if (cb_cksum.length == cb_len) { } else __assert_fail("cb_cksum.length == cb_len", "accept_sec_context.c", 528, __PRETTY_FUNCTION__); }));
        token_cb_present = (k5_bcmp(token_cb, null_cb, cb_len) != 0);
        cb_match = (k5_bcmp(token_cb, cb_cksum.contents, cb_len) == 0);
        if (token_cb_present && !cb_match) {
          status = (((OM_uint32)4UL) << 16);
          goto fail;
        }
      }
      token_flags = k5_input_get_uint32_le(&in);
      *flags_out = token_flags & (32 | 16 | 2 | 4 | 8 | 4096 | 8192 | 16384);
      if (cb_match)
        *flags_out |= 2048;
      if (in.len >= 4 && (token_flags & 1)) {
        option_id = k5_input_get_uint16_le(&in);
        option_len = k5_input_get_uint16_le(&in);
        option_bytes = k5_input_get_bytes(&in, option_len);
        option = make_data((uint8_t *)option_bytes, option_len);
        if (in.status) {
          code = (39756038L);
          status = (((OM_uint32)13UL) << 16);
          goto fail;
        }
        if (option_id != 1) {
          status = (((OM_uint32)13UL) << 16);
          goto fail;
        }
        code = rd_and_store_for_creds(context, auth_context, &option, deleg_out);
        if (code) {
          status = (((OM_uint32)13UL) << 16);
          goto fail;
        }
        *flags_out |= 1;
      }
      while (in.len > 0) {
        option_id = k5_input_get_uint32_be(&in);
        option_len = k5_input_get_uint32_be(&in);
        option_bytes = k5_input_get_bytes(&in, option_len);
        option = make_data((uint8_t *)option_bytes, option_len);
        if (in.status) {
          code = (39756038L);
          status = (((OM_uint32)13UL) << 16);
          goto fail;
        }
        code = kg_process_extension(context, auth_context, option_id, &option, exts);
        if (code) {
          status = (((OM_uint32)13UL) << 16);
          goto fail;
        }
      }
    }
  code = check_cbt(context, authenticator->authorization_data, &client_cbt);
  if (code) {
    status = (((OM_uint32)13UL) << 16);
    goto fail;
  }
  if (client_cbt && acceptor_cb != ((gss_channel_bindings_t)0) && !cb_match) {
    status = (((OM_uint32)4UL) << 16);
    goto fail;
  }
  status = 0;
  fail:
  free(cb_cksum.contents);
  *code_out = code;
  return status;
}

c_fn static OM_uint32 parse_init_token(gss_buffer_t input_token, gss_const_OID * mech_used_out, krb5_data * ap_req_out) {
  struct k5input in;
  gss_OID_desc mech;
  size_t tlen;
  k5_input_init(&in, input_token->value, input_token->length);
  if (!gssint_g_get_token_header(&in, &mech, &tlen) || tlen != input_token->length)
    return (-2045022964L);
  if (k5_input_get_uint16_be(&in) != 256)
    return (-2045022960L);
  if ((((&mech)->length == (gss_mech_krb5)->length) && (memcmp((&mech)->elements, (gss_mech_krb5)->elements, (&mech)->length) == 0)))
    *mech_used_out = gss_mech_krb5;
  else
    if ((((&mech)->length == (gss_mech_iakerb)->length) && (memcmp((&mech)->elements, (gss_mech_iakerb)->elements, (&mech)->length) == 0)))
      *mech_used_out = gss_mech_iakerb;
    else
      if ((((&mech)->length == (gss_mech_krb5_wrong)->length) && (memcmp((&mech)->elements, (gss_mech_krb5_wrong)->elements, (&mech)->length) == 0)))
        *mech_used_out = gss_mech_krb5_wrong;
      else
        if ((((&mech)->length == (gss_mech_krb5_old)->length) && (memcmp((&mech)->elements, (gss_mech_krb5_old)->elements, (&mech)->length) == 0)))
          *mech_used_out = gss_mech_krb5_old;
        else
          return (-2045022965L);
  *ap_req_out = make_data((uint8_t *)in.ptr, in.len);
  return 0;
}

c_fn static OM_uint32 kg_accept_krb5(OM_uint32 * minor_status, gss_ctx_id_t * context_handle, gss_cred_id_t verifier_cred_handle, gss_buffer_t input_token, gss_channel_bindings_t input_chan_bindings, gss_name_t * src_name, gss_OID * mech_type, gss_buffer_t output_token, OM_uint32 * ret_flags, OM_uint32 * time_rec, gss_cred_id_t * delegated_cred_handle, krb5_gss_ctx_ext_t exts) {
  krb5_context context;
  krb5_gss_cred_id_t cred = 0;
  krb5_data ap_rep;
  krb5_data ap_req;
  krb5_error_code code;
  krb5_address addr;
  krb5_address * paddr;
  krb5_authenticator * authdat = 0;
  krb5_gss_name_t name = ((void *)0);
  krb5_ui_4 gss_flags = 0;
  krb5_gss_ctx_id_rec * ctx = ((void *)0);
  krb5_timestamp now;
  gss_buffer_desc token;
  krb5_auth_context auth_context = ((void *)0);
  krb5_ticket * ticket = ((void *)0);
  const gss_OID_desc * mech_used = ((void *)0);
  OM_uint32 major_status;
  OM_uint32 tmp_minor_status;
  krb5_error krb_error_data;
  krb5_data scratch;
  gss_cred_id_t defcred = ((gss_cred_id_t)0);
  krb5_gss_cred_id_t deleg_cred = ((void *)0);
  krb5int_access kaccess;
  int cred_rcache = 0;
  int no_encap = 0;
  krb5_flags ap_req_options = 0;
  krb5_enctype negotiated_etype;
  krb5_authdata_context ad_context = ((void *)0);
  krb5_ap_req * request = ((void *)0);
  struct k5buf buf;
  code = krb5int_accessor(&kaccess, (((krb5_int32)(((sizeof(krb5int_access)) & 65535) | (23 << 16))) & 4294967295U));
  if (code) {
    *minor_status = code;
    return ((((OM_uint32)13UL) << 16));
  }
  code = krb5_gss_init_context(&context);
  if (code) {
    *minor_status = code;
    return (((OM_uint32)13UL) << 16);
  }
  if (src_name)
    *src_name = (gss_name_t)((void *)0);
  output_token->length = 0;
  output_token->value = ((void *)0);
  token.value = 0;
  ap_req.data = 0;
  ap_rep.data = 0;
  if (mech_type)
    *mech_type = ((gss_OID)0);
  if (delegated_cred_handle)
    *delegated_cred_handle = ((gss_cred_id_t)0);
  if (verifier_cred_handle == ((gss_cred_id_t)0)) {
    major_status = krb5_gss_acquire_cred(minor_status, ((gss_name_t)0), ((OM_uint32)4294967295UL), ((gss_OID_set)0), 2, &defcred, ((void *)0), ((void *)0));
    if (major_status != 0) {
      code = *minor_status;
      goto fail;
    }
    verifier_cred_handle = defcred;
  }
  major_status = kg_cred_resolve(minor_status, context, verifier_cred_handle, ((gss_name_t)0));
  if (((major_status) & ((((OM_uint32)255UL) << 24) | (((OM_uint32)255UL) << 16)))) {
    code = *minor_status;
    goto fail;
  }
  cred = (krb5_gss_cred_id_t)verifier_cred_handle;
  if ((cred->usage != 2) && (cred->usage != 0)) {
    code = 0;
    major_status = (((OM_uint32)7UL) << 16);
    goto fail;
  }
  code = parse_init_token(input_token, &mech_used, &ap_req);
  if (code == (-2045022960L)) {
    major_status = (1 << (0 + 0));
    code = (-1765328344L);
    mech_used = gss_mech_krb5;
    goto fail;
  } else
    if (code == (-2045022964L)) {
      ap_req = make_data(input_token->value, input_token->length);
      mech_used = gss_mech_krb5;
      no_encap = 1;
    } else
      if (code) {
        major_status = (((OM_uint32)9UL) << 16);
        goto fail;
      }
  if ((input_chan_bindings != ((gss_channel_bindings_t)0)) && (input_chan_bindings->initiator_addrtype == 2)) {
    addr.addrtype = 2;
    addr.length = input_chan_bindings->initiator_address.length;
    addr.contents = input_chan_bindings->initiator_address.value;
    paddr = &addr;
  } else {
    paddr = ((void *)0);
  }
  code = decode_krb5_ap_req(&ap_req, &request);
  if (code) {
    major_status = (((OM_uint32)13UL) << 16);
    goto done;
  }
  ticket = request->ticket;
  if ((code = krb5_auth_con_init(context, &auth_context))) {
    major_status = (((OM_uint32)13UL) << 16);
    krb5_gss_save_error_info((OM_uint32)code, context);
    goto fail;
  }
  if (cred->rcache) {
    cred_rcache = 1;
    if ((code = krb5_auth_con_setrcache(context, auth_context, cred->rcache))) {
      major_status = (((OM_uint32)13UL) << 16);
      goto fail;
    }
  }
  if ((code = krb5_auth_con_setaddrs(context, auth_context, ((void *)0), paddr))) {
    major_status = (((OM_uint32)13UL) << 16);
    goto fail;
  }
  if (cred->req_enctypes) {
    if ((code = krb5_auth_con_setpermetypes(context, auth_context, cred->req_enctypes))) {
      major_status = (((OM_uint32)13UL) << 16);
      goto fail;
    }
  }
  code = krb5_rd_req_decoded(context, &auth_context, request, cred->acceptor_mprinc, cred->keytab, &ap_req_options, ((void *)0));
  if (code) {
    major_status = (((OM_uint32)13UL) << 16);
    goto fail;
  }
  krb5_auth_con_setflags(context, auth_context, 4);
  krb5_auth_con_getauthenticator(context, auth_context, &authdat);
  major_status = process_checksum(minor_status, context, input_chan_bindings, auth_context, ap_req_options, authdat, exts, delegated_cred_handle ? &deleg_cred : ((void *)0), &gss_flags, &code);
  if (major_status != 0)
    goto fail;
  if (exts->iakerb.conv && !exts->iakerb.verified) {
    major_status = (((OM_uint32)6UL) << 16);
    goto fail;
  }
  if (no_encap != ((gss_flags & 4096) != 0)) {
    major_status = (((OM_uint32)9UL) << 16);
    goto fail;
  }
  if ((ctx = (krb5_gss_ctx_id_rec *)malloc((sizeof(krb5_gss_ctx_id_rec)))) == ((void *)0)) {
    code = 12;
    major_status = (((OM_uint32)13UL) << 16);
    goto fail;
  }
  memset(ctx, 0, (sizeof(krb5_gss_ctx_id_rec)));
  ctx->magic = (39756040L);
  ctx->mech_used = (gss_OID)mech_used;
  ctx->auth_context = auth_context;
  ctx->initiate = 0;
  ctx->gss_flags = gss_flags | 256;
  ctx->seed_init = 0;
  ctx->cred_rcache = cred_rcache;
  if ((code = krb5_merge_authdata(context, ticket->enc_part2->authorization_data, authdat->authorization_data, &ctx->authdata))) {
    major_status = (((OM_uint32)13UL) << 16);
    goto fail;
  }
  if ((code = kg_init_name(context, ticket->server, ((void *)0), ((void *)0), ((void *)0), 0, &ctx->here))) {
    major_status = (((OM_uint32)13UL) << 16);
    goto fail;
  }
  if ((code = krb5_auth_con_get_authdata_context(context, auth_context, &ad_context))) {
    major_status = (((OM_uint32)13UL) << 16);
    goto fail;
  }
  if ((code = kg_init_name(context, authdat->client, ((void *)0), ((void *)0), ad_context, 1, &ctx->there))) {
    major_status = (((OM_uint32)13UL) << 16);
    goto fail;
  }
  authdat->client = ((void *)0);
  krb5_auth_con_set_authdata_context(context, auth_context, ((void *)0));
  if ((code = krb5_auth_con_getrecvsubkey_k(context, auth_context, &ctx->subkey))) {
    major_status = (((OM_uint32)13UL) << 16);
    goto fail;
  }
  if (ctx->subkey == ((void *)0)) {
    if ((code = krb5_auth_con_getkey_k(context, auth_context, &ctx->subkey))) {
      major_status = (((OM_uint32)13UL) << 16);
      goto fail;
    }
  }
  if (ctx->subkey == ((void *)0)) {
    major_status = (((OM_uint32)13UL) << 16);
    code = (-1765328375L);
    goto fail;
  }
  ctx->enc = ((void *)0);
  ctx->seq = ((void *)0);
  ctx->have_acceptor_subkey = 0;
  if ((ctx->gss_flags & 4096) == 0) {
    code = kg_setup_keys(context, ctx, ctx->subkey, &ctx->cksumtype);
    if (code) {
      major_status = (((OM_uint32)13UL) << 16);
      goto fail;
    }
  }
  ctx->krb_times = ticket->enc_part2->times;
  ctx->krb_flags = ticket->enc_part2->flags;
  if (delegated_cred_handle != ((void *)0) && deleg_cred == ((void *)0) && cred->usage == 0) {
    major_status = create_constrained_deleg_creds(minor_status, cred, ticket, &deleg_cred, context);
    if (((major_status) & ((((OM_uint32)255UL) << 24) | (((OM_uint32)255UL) << 16))))
      goto fail;
    ctx->gss_flags |= 1;
  }
  {
    krb5_int32 seq_temp;
    krb5_auth_con_getremoteseqnumber(context, auth_context, &seq_temp);
    ctx->seq_recv = (uint32_t)seq_temp;
  }
  if ((code = krb5_timeofday(context, &now))) {
    major_status = (((OM_uint32)13UL) << 16);
    goto fail;
  }
  code = gssint_g_seqstate_init(&ctx->seqstate, ctx->seq_recv, (ctx->gss_flags & 4) != 0, (ctx->gss_flags & 8) != 0, ctx->proto);
  if (code) {
    major_status = (((OM_uint32)13UL) << 16);
    goto fail;
  }
  if (ctx->gss_flags & 4096)
    ctx->gss_flags |= 2;
  if (ctx->gss_flags & 2) {
    krb5_int32 seq_temp;
    int cfx_generate_subkey;
    if (ctx->proto == 0 && (ctx->gss_flags & 4096) == 0 && (ap_req_options & 1)) {
      code = (*kaccess.auth_con_get_subkey_enctype)(context, auth_context, &negotiated_etype);
      if (code != 0) {
        major_status = (((OM_uint32)13UL) << 16);
        goto fail;
      }
      switch (negotiated_etype) {
      case 16:
      case 23:
      case 24:
        ap_req_options &= ~(1);
      break;
      }
    }
    if (ctx->proto == 1 || (ctx->gss_flags & 4096) || (ap_req_options & 1))
      cfx_generate_subkey = 1;
    else
      cfx_generate_subkey = 0;
    if (cfx_generate_subkey) {
      krb5_int32 acflags;
      code = krb5_auth_con_getflags(context, auth_context, &acflags);
      if (code == 0) {
        acflags |= 32;
        code = krb5_auth_con_setflags(context, auth_context, acflags);
      }
      if (code) {
        major_status = (((OM_uint32)13UL) << 16);
        goto fail;
      }
    }
    if ((code = krb5_mk_rep(context, auth_context, &ap_rep))) {
      major_status = (((OM_uint32)13UL) << 16);
      goto fail;
    }
    krb5_auth_con_getlocalseqnumber(context, auth_context, &seq_temp);
    ctx->seq_send = (uint32_t)seq_temp;
    if (cfx_generate_subkey) {
      code = krb5_auth_con_getsendsubkey_k(context, auth_context, &ctx->acceptor_subkey);
      if (code != 0) {
        major_status = (((OM_uint32)13UL) << 16);
        goto fail;
      }
      ctx->have_acceptor_subkey = 1;
      code = kg_setup_keys(context, ctx, ctx->acceptor_subkey, &ctx->acceptor_subkey_cksumtype);
      if (code) {
        major_status = (((OM_uint32)13UL) << 16);
        goto fail;
      }
    }
    if (ctx->gss_flags & 4096) {
      ((void)(sizeof((__assert_single_arg(ctx->have_acceptor_subkey)))), __c_stmt_expr({ if (ctx->have_acceptor_subkey) { } else __assert_fail("ctx->have_acceptor_subkey", "accept_sec_context.c", 1056, __PRETTY_FUNCTION__); }));
      code = data_to_gss(&ap_rep, output_token);
      if (code) {
        major_status = (((OM_uint32)13UL) << 16);
        goto fail;
      }
      ctx->established = 0;
      *context_handle = (gss_ctx_id_t)ctx;
      *minor_status = 0;
      major_status = (1 << (0 + 0));
      goto fail;
    } else
      ctx->gss_flags |= 128;
    ctx->established = 1;
    token.length = gssint_g_token_size(mech_used, ap_rep.length);
    token.value = gssalloc_malloc(token.length);
    if (token.value == ((void *)0)) {
      major_status = (((OM_uint32)13UL) << 16);
      code = 12;
      goto fail;
    }
    k5_buf_init_fixed(&buf, token.value, token.length);
    gssint_g_make_token_header(&buf, mech_used, ap_rep.length, 512);
    k5_buf_add_len(&buf, ap_rep.data, ap_rep.length);
    ((void)(sizeof((__assert_single_arg(buf.len == token.length)))), __c_stmt_expr({ if (buf.len == token.length) { } else __assert_fail("buf.len == token.length", "accept_sec_context.c", 1091, __PRETTY_FUNCTION__); }));
    ctx->established = 1;
  } else {
    token.length = 0;
    token.value = ((void *)0);
    ctx->seq_send = ctx->seq_recv;
    ctx->established = 1;
  }
  if (src_name) {
    code = kg_duplicate_name(context, ctx->there, &name);
    if (code) {
      major_status = (((OM_uint32)13UL) << 16);
      goto fail;
    }
  }
  if (mech_type)
    *mech_type = (gss_OID)mech_used;
  if (time_rec) {
    *time_rec = ts_interval(ts_incr(now, -context->clockskew), ctx->krb_times.endtime);
  }
  if (ret_flags)
    *ret_flags = ctx->gss_flags;
  *context_handle = (gss_ctx_id_t)ctx;
  *output_token = token;
  if (src_name)
    *src_name = (gss_name_t)name;
  if (delegated_cred_handle)
    *delegated_cred_handle = (gss_cred_id_t)deleg_cred;
  *minor_status = 0;
  major_status = 0;
  fail:
  if (authdat)
    krb5_free_authenticator(context, authdat);
  if (auth_context && !ctx) {
    if (cred_rcache)
      (void)krb5_auth_con_setrcache(context, auth_context, ((void *)0));
    krb5_auth_con_free(context, auth_context);
  }
  if (ap_rep.data)
    krb5_free_data_contents(context, &ap_rep);
  if (major_status == 0 || (major_status == (1 << (0 + 0)) && code != (-1765328344L))) {
    ctx->k5_context = context;
    context = ((void *)0);
    goto done;
  }
  if (ctx)
    (void)krb5_gss_delete_sec_context(&tmp_minor_status, (gss_ctx_id_t *)&ctx, ((void *)0));
  (void)kg_release_cred(context, deleg_cred);
  if (token.value)
    free(token.value);
  if (name) {
    (void)kg_release_name(context, &name);
  }
  *minor_status = code;
  if (cred != ((void *)0) && request != ((void *)0) && ((gss_flags & 2) || (request->ap_options & 536870912) || major_status == (1 << (0 + 0)))) {
    unsigned int tmsglen;
    memset(&krb_error_data, 0, (sizeof((krb_error_data))));
    code -= (-1765328384L);
    if (code < 0 || code > 127)
      code = 60;
    krb_error_data.error = code;
    (void)krb5_us_timeofday(context, &krb_error_data.stime, &krb_error_data.susec);
    krb_error_data.server = ticket->server;
    code = krb5_mk_error(context, &krb_error_data, &scratch);
    if (code)
      goto done;
    tmsglen = scratch.length;
    token.length = gssint_g_token_size(mech_used, tmsglen);
    token.value = gssalloc_malloc(token.length);
    if (!token.value)
      goto done;
    k5_buf_init_fixed(&buf, token.value, token.length);
    gssint_g_make_token_header(&buf, mech_used, tmsglen, 768);
    k5_buf_add_len(&buf, scratch.data, scratch.length);
    ((void)(sizeof((__assert_single_arg(buf.len == token.length)))), __c_stmt_expr({ if (buf.len == token.length) { } else __assert_fail("buf.len == token.length", "accept_sec_context.c", 1209, __PRETTY_FUNCTION__); }));
    krb5_free_data_contents(context, &scratch);
    *output_token = token;
  }
  done:
  krb5_free_ap_req(context, request);
  if (cred)
    k5_mutex_unlock(&cred->lock);
  if (defcred)
    krb5_gss_release_cred(&tmp_minor_status, &defcred);
  if (context) {
    if (major_status && *minor_status)
      krb5_gss_save_error_info(*minor_status, context);
    krb5_free_context(context);
  }
  return (major_status);
}

c_fn OM_uint32 krb5_gss_accept_sec_context_ext(OM_uint32 * minor_status, gss_ctx_id_t * context_handle, gss_cred_id_t verifier_cred_handle, gss_buffer_t input_token, gss_channel_bindings_t input_chan_bindings, gss_name_t * src_name, gss_OID * mech_type, gss_buffer_t output_token, OM_uint32 * ret_flags, OM_uint32 * time_rec, gss_cred_id_t * delegated_cred_handle, krb5_gss_ctx_ext_t exts) {
  krb5_gss_ctx_id_rec * ctx = (krb5_gss_ctx_id_rec *)*context_handle;
  if (ctx != ((void *)0)) {
    if (ctx->established == 0 && (ctx->gss_flags & 4096)) {
      return kg_accept_dce(minor_status, context_handle, verifier_cred_handle, input_token, input_chan_bindings, src_name, mech_type, output_token, ret_flags, time_rec, delegated_cred_handle);
    } else {
      *minor_status = 22;
      krb5_gss_save_error_string(22, "accept_sec_context called with existing context handle");
      return (((OM_uint32)13UL) << 16);
    }
  }
  return kg_accept_krb5(minor_status, context_handle, verifier_cred_handle, input_token, input_chan_bindings, src_name, mech_type, output_token, ret_flags, time_rec, delegated_cred_handle, exts);
}

c_fn OM_uint32 krb5_gss_accept_sec_context(OM_uint32 * minor_status, gss_ctx_id_t * context_handle, gss_cred_id_t verifier_cred_handle, gss_buffer_t input_token, gss_channel_bindings_t input_chan_bindings, gss_name_t * src_name, gss_OID * mech_type, gss_buffer_t output_token, OM_uint32 * ret_flags, OM_uint32 * time_rec, gss_cred_id_t * delegated_cred_handle) {
  krb5_gss_ctx_ext_rec exts;
  memset(&exts, 0, (sizeof((exts))));
  return krb5_gss_accept_sec_context_ext(minor_status, context_handle, verifier_cred_handle, input_token, input_chan_bindings, src_name, mech_type, output_token, ret_flags, time_rec, delegated_cred_handle, &exts);
}

c_tu_end sourceTU

end Krb5.LibGssapiKrb5.AcceptSecContext
