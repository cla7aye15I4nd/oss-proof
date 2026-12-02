import C99.DSL

set_option maxRecDepth 2000000
set_option maxHeartbeats 0

namespace Krb5.LibKrb5Krb.Fast

open C99

c_tu_begin sourceTU "src/lib/krb5/krb/fast.c"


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

c_proto krb5_error_code krb5_c_decrypt(krb5_context context, const krb5_keyblock * key, krb5_keyusage usage, const krb5_data * cipher_state, const krb5_enc_data * input, krb5_data * output);

c_proto krb5_error_code krb5_c_fx_cf2_simple(krb5_context context, const krb5_keyblock * k1, const char * pepper1, const krb5_keyblock * k2, const char * pepper2, krb5_keyblock * * out);

c_proto krb5_error_code krb5_c_make_checksum(krb5_context context, krb5_cksumtype cksumtype, const krb5_keyblock * key, krb5_keyusage usage, const krb5_data * input, krb5_checksum * cksum);

c_proto krb5_error_code krb5_c_verify_checksum(krb5_context context, const krb5_keyblock * key, krb5_keyusage usage, const krb5_data * data, const krb5_checksum * cksum, krb5_boolean * valid);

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

c_struct _krb5_last_req_entry {
  krb5_magic magic;
  krb5_int32 lr_type;
  krb5_timestamp value;
};

c_typedef struct _krb5_last_req_entry krb5_last_req_entry;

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

c_struct _krb5_enc_kdc_rep_part {
  krb5_magic magic;
  krb5_msgtype msg_type;
  krb5_keyblock * session;
  krb5_last_req_entry * * last_req;
  krb5_int32 nonce;
  krb5_timestamp key_exp;
  krb5_flags flags;
  krb5_ticket_times times;
  krb5_principal server;
  krb5_address * * caddrs;
  krb5_pa_data * * enc_padata;
};

c_typedef struct _krb5_enc_kdc_rep_part krb5_enc_kdc_rep_part;

c_struct _krb5_kdc_rep {
  krb5_magic magic;
  krb5_msgtype msg_type;
  krb5_pa_data * * padata;
  krb5_principal client;
  krb5_ticket * ticket;
  krb5_enc_data enc_part;
  krb5_enc_kdc_rep_part * enc_part2;
};

c_typedef struct _krb5_kdc_rep krb5_kdc_rep;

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

c_fwd struct _krb5_ccache;

c_typedef struct _krb5_ccache * krb5_ccache;

c_proto krb5_error_code krb5_cc_close(krb5_context context, krb5_ccache cache);

c_proto krb5_error_code krb5_cc_get_principal(krb5_context context, krb5_ccache cache, krb5_principal * principal);

c_proto krb5_error_code krb5_get_credentials(krb5_context context, krb5_flags options, krb5_ccache ccache, krb5_creds * in_creds, krb5_creds * * out_creds);

c_proto krb5_error_code krb5_mk_req_extended(krb5_context context, krb5_auth_context * auth_context, krb5_flags ap_req_options, krb5_data * in_data, krb5_creds * in_creds, krb5_data * outbuf);

c_proto krb5_error_code krb5_copy_keyblock_contents(krb5_context context, const krb5_keyblock * from, krb5_keyblock * to);

c_proto krb5_error_code krb5_cc_resolve(krb5_context context, const char * name, krb5_ccache * cache);

c_proto krb5_error_code krb5_cc_get_config(krb5_context context, krb5_ccache id, krb5_const_principal principal, const char * key, krb5_data * data);

c_proto void krb5_free_principal(krb5_context context, krb5_principal val);

c_proto void krb5_free_error(krb5_context context, krb5_error * val);

c_proto void krb5_free_creds(krb5_context context, krb5_creds * val);

c_proto void krb5_free_cred_contents(krb5_context context, krb5_creds * val);

c_proto void krb5_free_checksum(krb5_context context, krb5_checksum * val);

c_proto void krb5_free_keyblock(krb5_context context, krb5_keyblock * val);

c_proto void krb5_free_keyblock_contents(krb5_context context, krb5_keyblock * key);

c_proto void krb5_free_data(krb5_context context, krb5_data * val);

c_proto void krb5_free_data_contents(krb5_context context, krb5_data * val);

c_proto krb5_error_code krb5_auth_con_free(krb5_context context, krb5_auth_context auth_context);

c_proto krb5_error_code krb5_auth_con_getsendsubkey(krb5_context ctx, krb5_auth_context ac, krb5_keyblock * * keyblock);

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

c_typedef krb5_int32 krb5_prompt_type;

c_proto void krb5_set_error_message(krb5_context ctx, krb5_error_code code, const char * fmt, ...);

c_proto void krb5_prepend_error_message(krb5_context ctx, krb5_error_code code, const char * fmt, ...);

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

c_proto krb5_error_code krb5_encrypt_helper(krb5_context context, const krb5_keyblock * key, krb5_keyusage keyusage, const krb5_data * plain, krb5_enc_data * cipher);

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

c_enum { KRB5_FAST_ARMOR_AP_REQUEST = 1 };

c_struct _krb5_fast_armor {
  krb5_int32 armor_type;
  krb5_data armor_value;
};

c_typedef struct _krb5_fast_armor krb5_fast_armor;

c_struct _krb5_fast_armored_req {
  krb5_magic magic;
  krb5_fast_armor * armor;
  krb5_checksum req_checksum;
  krb5_enc_data enc_part;
};

c_typedef struct _krb5_fast_armored_req krb5_fast_armored_req;

c_struct _krb5_fast_req {
  krb5_magic magic;
  krb5_flags fast_options;
  krb5_kdc_req * req_body;
};

c_typedef struct _krb5_fast_req krb5_fast_req;

c_struct _krb5_fast_finished {
  krb5_timestamp timestamp;
  krb5_int32 usec;
  krb5_principal client;
  krb5_checksum ticket_checksum;
};

c_typedef struct _krb5_fast_finished krb5_fast_finished;

c_struct _krb5_fast_response {
  krb5_magic magic;
  krb5_pa_data * * padata;
  krb5_keyblock * strengthen_key;
  krb5_fast_finished * finished;
  krb5_int32 nonce;
};

c_typedef struct _krb5_fast_response krb5_fast_response;

c_proto krb5_pa_data * krb5int_find_pa_data(krb5_context arg0, krb5_pa_data *const * arg1, krb5_preauthtype arg2);

c_proto void krb5_free_fast_armor(krb5_context arg0, krb5_fast_armor * arg1);

c_proto void krb5_free_fast_armored_req(krb5_context arg0, krb5_fast_armored_req * arg1);

c_proto void krb5_free_fast_response(krb5_context arg0, krb5_fast_response * arg1);

c_fwd struct plugin_file_handle;

c_struct plugin_dir_handle {
  struct plugin_file_handle * * files;
};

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

c_proto krb5_error_code encode_krb5_kdc_req_body(const krb5_kdc_req * rep, krb5_data * * code);

c_proto krb5_error_code encode_krb5_pa_fx_fast_request(const krb5_fast_armored_req * arg0, krb5_data * * arg1);

c_proto krb5_error_code encode_krb5_fast_req(const krb5_fast_req * arg0, krb5_data * * arg1);

c_proto krb5_error_code decode_krb5_checksum(const krb5_data * arg0, krb5_checksum * * arg1);

c_proto krb5_error_code decode_krb5_error(const krb5_data * output, krb5_error * * rep);

c_proto krb5_error_code decode_krb5_padata_sequence(const krb5_data * output, krb5_pa_data * * * rep);

c_proto krb5_error_code decode_krb5_typed_data(const krb5_data * arg0, krb5_pa_data * * * arg1);

c_proto krb5_error_code decode_krb5_pa_fx_fast_reply(const krb5_data * arg0, krb5_enc_data * * arg1);

c_proto krb5_error_code decode_krb5_fast_response(const krb5_data * arg0, krb5_fast_response * * arg1);

c_proto void krb5_free_pa_data(krb5_context arg0, krb5_pa_data * * arg1);

c_proto void krb5_free_enc_data(krb5_context arg0, krb5_enc_data * arg1);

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

c_fwd struct krb5int_fast_request_state;

c_proto krb5_error_code krb5int_tgtname(krb5_context context, const krb5_data * arg1, const krb5_data * arg2, krb5_principal * arg3);

c_proto const char * k5_gic_opt_get_fast_ccache_name(krb5_get_init_creds_opt * opt);

c_proto krb5_flags k5_gic_opt_get_fast_flags(krb5_get_init_creds_opt * opt);

c_struct krb5int_fast_request_state {
  krb5_kdc_req fast_outer_request;
  krb5_keyblock * armor_key;
  krb5_fast_armor * armor;
  krb5_ui_4 fast_state_flags;
  krb5_ui_4 fast_options;
  krb5_int32 nonce;
};

c_proto krb5_error_code krb5int_fast_prep_req_body(krb5_context context, struct krb5int_fast_request_state * state, krb5_kdc_req * request, krb5_data * * encoded_req_body);

c_typedef krb5_error_code (*kdc_req_encoder_proc)(const krb5_kdc_req *, krb5_data * *);

c_proto krb5_error_code krb5int_fast_prep_req(krb5_context context, struct krb5int_fast_request_state * state, krb5_kdc_req * request, const krb5_data * to_be_checksummed, kdc_req_encoder_proc encoder, krb5_data * * encoded_request);

c_proto krb5_error_code krb5int_fast_process_error(krb5_context context, struct krb5int_fast_request_state * state, krb5_error * * err_replyptr, krb5_pa_data * * * out_padata, krb5_boolean * retry);

c_proto krb5_error_code krb5int_fast_process_response(krb5_context context, struct krb5int_fast_request_state * state, krb5_kdc_rep * resp, krb5_keyblock * * strengthen_key);

c_proto krb5_error_code krb5int_fast_make_state(krb5_context context, struct krb5int_fast_request_state * * state);

c_proto void krb5int_fast_free_state(krb5_context context, struct krb5int_fast_request_state * state);

c_proto krb5_error_code krb5int_fast_as_armor(krb5_context context, struct krb5int_fast_request_state * state, krb5_get_init_creds_opt * opt, krb5_ccache auto_armor_ccache, krb5_kdc_req * request);

c_proto krb5_error_code krb5int_fast_reply_key(krb5_context context, const krb5_keyblock * strengthen_key, const krb5_keyblock * existing_key, krb5_keyblock * output_key);

c_proto krb5_error_code krb5int_fast_verify_nego(krb5_context context, struct krb5int_fast_request_state * state, krb5_kdc_rep * rep, krb5_data * request, krb5_keyblock * decrypting_key, krb5_boolean * fast_avail);

c_proto krb5_boolean k5_upgrade_to_fast_p(krb5_context context, struct krb5int_fast_request_state * state, krb5_pa_data * * padata);

c_proto krb5_error_code krb5int_fast_tgs_armor(krb5_context context, struct krb5int_fast_request_state * state, krb5_keyblock * subkey, krb5_keyblock * session_key, krb5_ccache ccache, krb5_data * target_realm);

c_fn static krb5_error_code fast_armor_ap_request(krb5_context context, struct krb5int_fast_request_state * state, krb5_ccache ccache, krb5_principal target_principal) {
  krb5_error_code retval = 0;
  krb5_creds creds;
  krb5_creds * out_creds = ((void *)0);
  krb5_auth_context authcontext = ((void *)0);
  krb5_data encoded_authenticator;
  krb5_fast_armor * armor = ((void *)0);
  krb5_keyblock * subkey = ((void *)0);
  krb5_keyblock * armor_key = ((void *)0);
  encoded_authenticator.data = ((void *)0);
  memset(&creds, 0, (sizeof((creds))));
  creds.server = target_principal;
  retval = krb5_cc_get_principal(context, ccache, &creds.client);
  if (retval == 0)
    retval = krb5_get_credentials(context, 0, ccache, &creds, &out_creds);
  if (retval == 0) {
    do {
      if (context->trace_callback != ((void *)0))
        krb5int_trace(context, "Armor ccache session key: {keyblock}", &out_creds->keyblock);
    } while (0);
    retval = krb5_mk_req_extended(context, &authcontext, 1, ((void *)0), out_creds, &encoded_authenticator);
  }
  if (retval == 0)
    retval = krb5_auth_con_getsendsubkey(context, authcontext, &subkey);
  if (retval == 0)
    retval = krb5_c_fx_cf2_simple(context, subkey, "subkeyarmor", &out_creds->keyblock, "ticketarmor", &armor_key);
  if (retval == 0) {
    do {
      if (context->trace_callback != ((void *)0))
        krb5int_trace(context, "FAST armor key: {keyblock}", armor_key);
    } while (0);
    armor = calloc(1, (sizeof(krb5_fast_armor)));
    if (armor == ((void *)0))
      retval = 12;
  }
  if (retval == 0) {
    armor->armor_type = KRB5_FAST_ARMOR_AP_REQUEST;
    armor->armor_value = encoded_authenticator;
    encoded_authenticator.data = ((void *)0);
    encoded_authenticator.length = 0;
    state->armor = armor;
    armor = ((void *)0);
    state->armor_key = armor_key;
    armor_key = ((void *)0);
  }
  krb5_free_keyblock(context, armor_key);
  krb5_free_keyblock(context, subkey);
  if (out_creds)
    krb5_free_creds(context, out_creds);
  creds.server = ((void *)0);
  krb5_free_cred_contents(context, &creds);
  if (encoded_authenticator.data)
    krb5_free_data_contents(context, &encoded_authenticator);
  krb5_auth_con_free(context, authcontext);
  return retval;
}

c_fn krb5_error_code krb5int_fast_tgs_armor(krb5_context context, struct krb5int_fast_request_state * state, krb5_keyblock * subkey, krb5_keyblock * session_key, krb5_ccache ccache, krb5_data * target_realm) {
  krb5_principal target_principal = ((void *)0);
  krb5_keyblock * existing_armor = ((void *)0);
  krb5_error_code retval = 0;
  if (ccache) {
    retval = krb5int_tgtname(context, target_realm, target_realm, &target_principal);
    if (retval == 0)
      retval = fast_armor_ap_request(context, state, ccache, target_principal);
    if (retval == 0) {
      existing_armor = state->armor_key;
      state->armor_key = ((void *)0);
      retval = krb5_c_fx_cf2_simple(context, existing_armor, "explicitarmor", subkey, "tgsarmor", &state->armor_key);
    }
  } else {
    retval = krb5_c_fx_cf2_simple(context, subkey, "subkeyarmor", session_key, "ticketarmor", &state->armor_key);
  }
  if (target_principal)
    krb5_free_principal(context, target_principal);
  krb5_free_keyblock(context, existing_armor);
  return retval;
}

c_fn krb5_error_code krb5int_fast_prep_req_body(krb5_context context, struct krb5int_fast_request_state * state, krb5_kdc_req * request, krb5_data * * encoded_request_body) {
  krb5_error_code retval = 0;
  krb5_data * local_encoded_request_body = ((void *)0);
  ((void)(sizeof((__assert_single_arg(state != ((void *)0))))), __c_stmt_expr({ if (state != ((void *)0)) { } else __assert_fail("state != NULL", "fast.c", 153, __PRETTY_FUNCTION__); }));
  *encoded_request_body = ((void *)0);
  if (state->armor_key == ((void *)0))
    return encode_krb5_kdc_req_body(request, encoded_request_body);
  state->fast_outer_request = *request;
  state->fast_outer_request.padata = ((void *)0);
  if (retval == 0)
    retval = encode_krb5_kdc_req_body(&state->fast_outer_request, &local_encoded_request_body);
  if (retval == 0) {
    *encoded_request_body = local_encoded_request_body;
    local_encoded_request_body = ((void *)0);
  }
  if (local_encoded_request_body != ((void *)0))
    krb5_free_data(context, local_encoded_request_body);
  return retval;
}

c_fn krb5_error_code krb5int_fast_as_armor(krb5_context context, struct krb5int_fast_request_state * state, krb5_get_init_creds_opt * opt, krb5_ccache armor_ccache, krb5_kdc_req * request) {
  krb5_error_code retval = 0;
  krb5_ccache ccache = ((void *)0);
  krb5_principal target_principal = ((void *)0);
  krb5_data * target_realm;
  krb5_data config_data = empty_data();
  const char * ccname = k5_gic_opt_get_fast_ccache_name(opt);
  krb5_flags fast_flags;
  krb5_clear_error_message(context);
  target_realm = &request->server->realm;
  if (armor_ccache == ((void *)0)) {
    if (ccname == ((void *)0))
      return 0;
    retval = krb5_cc_resolve(context, ccname, &ccache);
    if (retval)
      goto cleanup;
    armor_ccache = ccache;
  }
  do {
    if (context->trace_callback != ((void *)0))
      krb5int_trace(context, "FAST armor ccache: {ccache}", armor_ccache);
  } while (0);
  state->fast_state_flags |= (1L << 1);
  retval = krb5int_tgtname(context, target_realm, target_realm, &target_principal);
  if (retval)
    goto cleanup;
  retval = krb5_cc_get_config(context, armor_ccache, target_principal, "fast_avail", &config_data);
  if (!retval && config_data.data != ((void *)0)) {
    do {
      if (context->trace_callback != ((void *)0))
        krb5int_trace(context, "Using FAST due to armor ccache negotiation result");
    } while (0);
    state->fast_state_flags |= (1L << 0);
  }
  fast_flags = k5_gic_opt_get_fast_flags(opt);
  if (fast_flags & 1) {
    do {
      if (context->trace_callback != ((void *)0))
        krb5int_trace(context, "Using FAST due to KRB5_FAST_REQUIRED flag");
    } while (0);
    state->fast_state_flags |= (1L << 0);
  }
  retval = fast_armor_ap_request(context, state, armor_ccache, target_principal);
  if (retval)
    krb5_prepend_error_message(context, retval, dcgettext("mit-krb5", "Error constructing AP-REQ armor", 5));
  cleanup:
  if (ccache)
    krb5_cc_close(context, ccache);
  krb5_free_principal(context, target_principal);
  krb5_free_data_contents(context, &config_data);
  return retval;
}

c_fn static krb5_error_code make_tgs_outer_padata(krb5_pa_data * tgs, krb5_pa_data * fast, krb5_pa_data * * other, krb5_pa_data * * * out_padata) {
  krb5_pa_data * * pa_list;
  size_t i;
  *out_padata = ((void *)0);
  for (i = 0; other[i] != ((void *)0); i++)
    ;
  pa_list = calloc(i + 3, (sizeof((*pa_list))));
  if (pa_list == ((void *)0))
    return 12;
  pa_list[0] = tgs;
  pa_list[1] = fast;
  for (i = 0; other[i] != ((void *)0); i++)
    pa_list[i + 2] = other[i];
  *out_padata = pa_list;
  return 0;
}

c_fn krb5_error_code krb5int_fast_prep_req(krb5_context context, struct krb5int_fast_request_state * state, krb5_kdc_req * request, const krb5_data * to_be_checksummed, kdc_req_encoder_proc encoder, krb5_data * * encoded_request) {
  krb5_error_code retval = 0;
  krb5_pa_data * pa_array[2];
  krb5_pa_data * * pa_tgs_array = ((void *)0);
  krb5_pa_data pa[2];
  krb5_fast_req fast_req;
  krb5_pa_data * tgs = ((void *)0);
  krb5_fast_armored_req * armored_req = ((void *)0);
  krb5_data * encoded_fast_req = ((void *)0);
  krb5_data * encoded_armored_req = ((void *)0);
  krb5_data * local_encoded_result = ((void *)0);
  int i;
  int j;
  ((void)(sizeof((__assert_single_arg(state != ((void *)0))))), __c_stmt_expr({ if (state != ((void *)0)) { } else __assert_fail("state != NULL", "fast.c", 279, __PRETTY_FUNCTION__); }));
  ((void)(sizeof((__assert_single_arg(state->fast_outer_request.padata == ((void *)0))))), __c_stmt_expr({ if (state->fast_outer_request.padata == ((void *)0)) { } else __assert_fail("state->fast_outer_request.padata == NULL", "fast.c", 280, __PRETTY_FUNCTION__); }));
  memset(pa_array, 0, (sizeof((pa_array))));
  if (state->armor_key == ((void *)0)) {
    return encoder(request, encoded_request);
  }
  do {
    if (context->trace_callback != ((void *)0))
      krb5int_trace(context, "Encoding request body and padata into FAST request");
  } while (0);
  state->nonce = request->nonce;
  fast_req.req_body = request;
  if (fast_req.req_body->padata == ((void *)0)) {
    fast_req.req_body->padata = calloc(1, (sizeof(krb5_pa_data *)));
    if (fast_req.req_body->padata == ((void *)0))
      retval = 12;
  }
  fast_req.fast_options = state->fast_options;
  if (retval == 0 && (tgs = krb5int_find_pa_data(context, fast_req.req_body->padata, 1)) != ((void *)0)) {
    krb5_pa_data * * paptr = &fast_req.req_body->padata[0];
    for (i = 0, j = 0; paptr[j] != ((void *)0); j++) {
      if (paptr[j]->pa_type == 1)
        paptr[j] = ((void *)0);
      else
        paptr[i++] = paptr[j];
    }
    paptr[i] = ((void *)0);
  }
  if (retval == 0)
    retval = encode_krb5_fast_req(&fast_req, &encoded_fast_req);
  if (retval == 0) {
    armored_req = calloc(1, (sizeof(krb5_fast_armored_req)));
    if (armored_req == ((void *)0))
      retval = 12;
  }
  if (retval == 0)
    armored_req->armor = state->armor;
  if (retval == 0)
    retval = krb5_c_make_checksum(context, 0, state->armor_key, 50, to_be_checksummed, &armored_req->req_checksum);
  if (retval == 0)
    retval = krb5_encrypt_helper(context, state->armor_key, 51, encoded_fast_req, &armored_req->enc_part);
  if (retval == 0)
    retval = encode_krb5_pa_fx_fast_request(armored_req, &encoded_armored_req);
  if (retval == 0) {
    pa[0].pa_type = 136;
    pa[0].contents = (unsigned char *)encoded_armored_req->data;
    pa[0].length = encoded_armored_req->length;
    if (tgs) {
      retval = make_tgs_outer_padata(tgs, pa, request->padata, &pa_tgs_array);
      state->fast_outer_request.padata = pa_tgs_array;
    } else {
      pa_array[0] = &pa[0];
      state->fast_outer_request.padata = pa_array;
    }
  }
  if (retval == 0)
    retval = encoder(&state->fast_outer_request, &local_encoded_result);
  if (retval == 0) {
    *encoded_request = local_encoded_result;
    local_encoded_result = ((void *)0);
  }
  if (encoded_armored_req)
    krb5_free_data(context, encoded_armored_req);
  if (armored_req) {
    armored_req->armor = ((void *)0);
    krb5_free_fast_armored_req(context, armored_req);
  }
  if (encoded_fast_req)
    krb5_free_data(context, encoded_fast_req);
  if (local_encoded_result)
    krb5_free_data(context, local_encoded_result);
  if (tgs) {
    free(tgs->contents);
    free(tgs);
  }
  state->fast_outer_request.padata = ((void *)0);
  free(pa_tgs_array);
  return retval;
}

c_fn static krb5_error_code decrypt_fast_reply(krb5_context context, struct krb5int_fast_request_state * state, krb5_pa_data * * in_padata, krb5_fast_response * * response) {
  krb5_error_code retval = 0;
  krb5_data scratch;
  krb5_enc_data * encrypted_response = ((void *)0);
  krb5_pa_data * fx_reply = ((void *)0);
  krb5_fast_response * local_resp = ((void *)0);
  ((void)(sizeof((__assert_single_arg(state != ((void *)0))))), __c_stmt_expr({ if (state != ((void *)0)) { } else __assert_fail("state != NULL", "fast.c", 378, __PRETTY_FUNCTION__); }));
  ((void)(sizeof((__assert_single_arg(state->armor_key)))), __c_stmt_expr({ if (state->armor_key) { } else __assert_fail("state->armor_key", "fast.c", 379, __PRETTY_FUNCTION__); }));
  fx_reply = krb5int_find_pa_data(context, in_padata, 136);
  if (fx_reply == ((void *)0))
    retval = (-1765328132L);
  do {
    if (context->trace_callback != ((void *)0))
      krb5int_trace(context, "Decoding FAST response");
  } while (0);
  if (retval == 0) {
    scratch.data = (char *)fx_reply->contents;
    scratch.length = fx_reply->length;
    retval = decode_krb5_pa_fx_fast_reply(&scratch, &encrypted_response);
  }
  scratch.data = ((void *)0);
  if (retval == 0) {
    scratch.data = malloc(encrypted_response->ciphertext.length);
    if (scratch.data == ((void *)0))
      retval = 12;
    scratch.length = encrypted_response->ciphertext.length;
  }
  if (retval == 0)
    retval = krb5_c_decrypt(context, state->armor_key, 52, ((void *)0), encrypted_response, &scratch);
  if (retval != 0)
    krb5_prepend_error_message(context, retval, dcgettext("mit-krb5", "Failed to decrypt FAST reply", 5));
  if (retval == 0)
    retval = decode_krb5_fast_response(&scratch, &local_resp);
  if (retval == 0) {
    if (local_resp->nonce != state->nonce) {
      retval = (-1765328237L);
      krb5_set_error_message(context, retval, dcgettext("mit-krb5", "nonce modified in FAST response: KDC response modified", 5));
    }
  }
  if (retval == 0) {
    *response = local_resp;
    local_resp = ((void *)0);
  }
  if (scratch.data)
    free(scratch.data);
  if (encrypted_response)
    krb5_free_enc_data(context, encrypted_response);
  if (local_resp)
    krb5_free_fast_response(context, local_resp);
  return retval;
}

c_fn krb5_error_code krb5int_fast_process_error(krb5_context context, struct krb5int_fast_request_state * state, krb5_error * * err_replyptr, krb5_pa_data * * * out_padata, krb5_boolean * retry) {
  krb5_error_code retval = 0;
  krb5_error * err_reply = *err_replyptr;
  krb5_pa_data * fx_error_pa;
  krb5_pa_data * * result = ((void *)0);
  krb5_data scratch = empty_data();
  krb5_error * fx_error = ((void *)0);
  krb5_fast_response * fast_response = ((void *)0);
  if (out_padata)
    *out_padata = ((void *)0);
  if (retry)
    *retry = 0;
  if (state->armor_key) {
    retval = decode_krb5_padata_sequence(&err_reply->e_data, &result);
    if (retval == 0)
      retval = decrypt_fast_reply(context, state, result, &fast_response);
    if (retval) {
      if (retry != ((void *)0))
        *retry = 0;
      krb5_free_pa_data(context, result);
      return 0;
    }
    if (retval == 0) {
      fx_error_pa = krb5int_find_pa_data(context, fast_response->padata, 137);
      if (fx_error_pa == ((void *)0)) {
        krb5_set_error_message(context, (-1765328360L), dcgettext("mit-krb5", "Expecting FX_ERROR pa-data inside FAST container", 5));
        retval = (-1765328360L);
      }
    }
    if (retval == 0) {
      scratch = make_data(fx_error_pa->contents, fx_error_pa->length);
      retval = decode_krb5_error(&scratch, &fx_error);
    }
    if (retval == 0) {
      krb5_free_error(context, err_reply);
      *err_replyptr = fx_error;
      fx_error = ((void *)0);
      if (out_padata) {
        *out_padata = fast_response->padata;
        fast_response->padata = ((void *)0);
      }
      if (retry != ((void *)0)) {
        *retry = (*out_padata)[1] != ((void *)0);
        if (krb5int_find_pa_data(context, *out_padata, 133) == ((void *)0))
          *retry = 0;
      }
    }
  } else {
    if (retry)
      *retry = (err_reply->e_data.length > 0);
    if (out_padata) {
      retval = decode_krb5_padata_sequence(&err_reply->e_data, out_padata);
      if (retval != 0) {
        (void)decode_krb5_typed_data(&err_reply->e_data, out_padata);
        retval = 0;
      }
    }
  }
  krb5_free_pa_data(context, result);
  krb5_free_fast_response(context, fast_response);
  if (fx_error)
    krb5_free_error(context, fx_error);
  return retval;
}

c_fn krb5_error_code krb5int_fast_process_response(krb5_context context, struct krb5int_fast_request_state * state, krb5_kdc_rep * resp, krb5_keyblock * * strengthen_key) {
  krb5_error_code retval = 0;
  krb5_fast_response * fast_response = ((void *)0);
  krb5_data * encoded_ticket = ((void *)0);
  krb5_boolean cksum_valid;
  krb5_clear_error_message(context);
  *strengthen_key = ((void *)0);
  if (state->armor_key == 0)
    return 0;
  retval = decrypt_fast_reply(context, state, resp->padata, &fast_response);
  if (retval == 0) {
    if (fast_response->finished == 0) {
      retval = (-1765328237L);
      krb5_set_error_message(context, retval, dcgettext("mit-krb5", "FAST response missing finish message in KDC reply", 5));
    }
  }
  if (retval == 0)
    retval = encode_krb5_ticket(resp->ticket, &encoded_ticket);
  if (retval == 0)
    retval = krb5_c_verify_checksum(context, state->armor_key, 53, encoded_ticket, &fast_response->finished->ticket_checksum, &cksum_valid);
  if (retval == 0 && cksum_valid == 0) {
    retval = (-1765328237L);
    krb5_set_error_message(context, retval, dcgettext("mit-krb5", "Ticket modified in KDC reply", 5));
  }
  if (retval == 0) {
    krb5_free_principal(context, resp->client);
    resp->client = fast_response->finished->client;
    fast_response->finished->client = ((void *)0);
    *strengthen_key = fast_response->strengthen_key;
    fast_response->strengthen_key = ((void *)0);
    krb5_free_pa_data(context, resp->padata);
    resp->padata = fast_response->padata;
    fast_response->padata = ((void *)0);
  }
  if (fast_response)
    krb5_free_fast_response(context, fast_response);
  if (encoded_ticket)
    krb5_free_data(context, encoded_ticket);
  return retval;
}

c_fn krb5_error_code krb5int_fast_reply_key(krb5_context context, const krb5_keyblock * strengthen_key, const krb5_keyblock * existing_key, krb5_keyblock * out_key) {
  krb5_keyblock * key = ((void *)0);
  krb5_error_code retval = 0;
  krb5_free_keyblock_contents(context, out_key);
  if (strengthen_key) {
    retval = krb5_c_fx_cf2_simple(context, (krb5_keyblock *)strengthen_key, "strengthenkey", (krb5_keyblock *)existing_key, "replykey", &key);
    if (retval == 0) {
      do {
        if (context->trace_callback != ((void *)0))
          krb5int_trace(context, "FAST reply key: {keyblock}", key);
      } while (0);
      *out_key = *key;
      free(key);
    }
  } else {
    retval = krb5_copy_keyblock_contents(context, existing_key, out_key);
  }
  return retval;
}

c_fn krb5_error_code krb5int_fast_make_state(krb5_context context, struct krb5int_fast_request_state * * state) {
  struct krb5int_fast_request_state * local_state;
  local_state = malloc((sizeof(*local_state)));
  if (local_state == ((void *)0))
    return 12;
  memset(local_state, 0, (sizeof((*local_state))));
  *state = local_state;
  return 0;
}

c_fn void krb5int_fast_free_state(krb5_context context, struct krb5int_fast_request_state * state) {
  if (state == ((void *)0))
    return;
  krb5_free_keyblock(context, state->armor_key);
  krb5_free_fast_armor(context, state->armor);
  free(state);
}

c_fn krb5_error_code krb5int_fast_verify_nego(krb5_context context, struct krb5int_fast_request_state * state, krb5_kdc_rep * rep, krb5_data * request, krb5_keyblock * decrypting_key, krb5_boolean * fast_avail) {
  krb5_error_code retval = 0;
  krb5_checksum * checksum = ((void *)0);
  krb5_pa_data * pa;
  krb5_data scratch;
  krb5_boolean valid;
  *fast_avail = 0;
  if (rep->enc_part2->flags & 65536) {
    pa = krb5int_find_pa_data(context, rep->enc_part2->enc_padata, 149);
    if (pa == ((void *)0))
      retval = (-1765328237L);
    else {
      scratch.data = (char *)pa->contents;
      scratch.length = pa->length;
    }
    if (retval == 0)
      retval = decode_krb5_checksum(&scratch, &checksum);
    if (retval == 0)
      retval = krb5_c_verify_checksum(context, decrypting_key, 56, request, checksum, &valid);
    if (retval == 0 && valid == 0)
      retval = (-1765328237L);
    if (retval == 0) {
      pa = krb5int_find_pa_data(context, rep->enc_part2->enc_padata, 136);
      *fast_avail = (pa != ((void *)0));
    }
  }
  do {
    if (context->trace_callback != ((void *)0))
      krb5int_trace(context, "FAST negotiation: {str}available", (*fast_avail) ? "" : "un");
  } while (0);
  if (checksum)
    krb5_free_checksum(context, checksum);
  return retval;
}

c_fn krb5_boolean k5_upgrade_to_fast_p(krb5_context context, struct krb5int_fast_request_state * state, krb5_pa_data * * padata) {
  if (state->armor_key != ((void *)0))
    return 0;
  if (!(state->fast_state_flags & (1L << 1)))
    return 0;
  if (krb5int_find_pa_data(context, padata, 136) != ((void *)0))
    return 1;
  return 0;
}

c_tu_end sourceTU

end Krb5.LibKrb5Krb.Fast
