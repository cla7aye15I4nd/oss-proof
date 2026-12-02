import C99.DSL

set_option maxRecDepth 2000000
set_option maxHeartbeats 0

namespace Krb5.LibKrb5Krb.GetInTkt

open C99

c_tu_begin sourceTU "src/lib/krb5/krb/get_in_tkt.c"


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

c_pp "extern unsigned long strspn(const char *, const char *) __attribute__((nothrow, pure, nonnull(1, 2)));"
c_proto extern unsigned long strspn(const char * __s, const char * __accept);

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

c_pp "extern long strtol(const char *restrict, char **restrict, int) __attribute__((nothrow, nonnull(1)));"
c_proto extern long strtol(const char * __nptr, char * * __endptr, int __base);

c_pp "extern long strtol(const char *restrict, char **restrict, int) __asm__(\"__isoc23_strtol\") __attribute__((nonnull(1), nothrow, nonnull(1)));"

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

c_pp "extern int snprintf(char *restrict, size_t, const char *restrict, ...) __attribute__((nothrow));"
c_proto extern int snprintf(char * __s, size_t __maxlen, const char * __format, ...);

c_pp "extern int asprintf(char **restrict, const char *restrict, ...) __attribute__((nothrow));"
c_proto extern int asprintf(char * * __ptr, const char * __fmt, ...);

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

c_pp "extern time_t time(time_t *) __attribute__((nothrow));"
c_proto extern time_t time(time_t * __timer);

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

c_typedef const void * krb5_const_pointer;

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

c_proto krb5_error_code krb5_c_decrypt(krb5_context context, const krb5_keyblock * key, krb5_keyusage usage, const krb5_data * cipher_state, const krb5_enc_data * input, krb5_data * output);

c_proto krb5_error_code krb5_c_fx_cf2_simple(krb5_context context, const krb5_keyblock * k1, const char * pepper1, const krb5_keyblock * k2, const char * pepper2, krb5_keyblock * * out);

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

c_struct _krb5_pa_pac_req {
  krb5_boolean include_pac;
};

c_typedef struct _krb5_pa_pac_req krb5_pa_pac_req;

c_fwd struct _krb5_ccache;

c_typedef struct _krb5_ccache * krb5_ccache;

c_proto krb5_error_code krb5_cc_initialize(krb5_context context, krb5_ccache cache, krb5_principal principal);

c_proto krb5_error_code krb5_cc_destroy(krb5_context context, krb5_ccache cache);

c_proto krb5_error_code krb5_cc_store_cred(krb5_context context, krb5_ccache cache, krb5_creds * creds);

c_proto krb5_error_code krb5_cc_move(krb5_context context, krb5_ccache src, krb5_ccache dst);

c_proto krb5_error_code krb5_cc_new_unique(krb5_context context, const char * type, const char * hint, krb5_ccache * id);

c_proto krb5_error_code krb5_parse_name_flags(krb5_context context, const char * name, int flags, krb5_principal * principal_out);

c_proto krb5_error_code krb5_unparse_name(krb5_context context, krb5_const_principal principal, char * * name);

c_proto krb5_boolean krb5_realm_compare(krb5_context context, krb5_const_principal princ1, krb5_const_principal princ2);

c_proto krb5_boolean krb5_principal_compare(krb5_context context, krb5_const_principal princ1, krb5_const_principal princ2);

c_proto krb5_boolean krb5_principal_compare_any_realm(krb5_context context, krb5_const_principal princ1, krb5_const_principal princ2);

c_proto krb5_error_code krb5_copy_keyblock_contents(krb5_context context, const krb5_keyblock * from, krb5_keyblock * to);

c_proto krb5_error_code krb5_copy_principal(krb5_context context, krb5_const_principal inprinc, krb5_principal * outprinc);

c_proto krb5_error_code krb5_copy_addresses(krb5_context context, krb5_address *const * inaddr, krb5_address * * * outaddr);

c_proto krb5_error_code krb5_build_principal_ext(krb5_context context, krb5_principal * princ, unsigned int rlen, const char * realm, ...);

c_proto krb5_error_code krb5_principal2salt(krb5_context context, krb5_const_principal pr, krb5_data * ret);

c_proto krb5_error_code krb5_cc_get_config(krb5_context context, krb5_ccache id, krb5_const_principal principal, const char * key, krb5_data * data);

c_proto krb5_error_code krb5_cc_set_config(krb5_context context, krb5_ccache id, krb5_const_principal principal, const char * key, krb5_data * data);

c_proto void krb5_free_principal(krb5_context context, krb5_principal val);

c_proto void krb5_free_addresses(krb5_context context, krb5_address * * val);

c_proto void krb5_free_error(krb5_context context, krb5_error * val);

c_proto void krb5_free_cred_contents(krb5_context context, krb5_creds * val);

c_proto void krb5_free_keyblock(krb5_context context, krb5_keyblock * val);

c_proto void krb5_free_keyblock_contents(krb5_context context, krb5_keyblock * key);

c_proto void krb5_free_data(krb5_context context, krb5_data * val);

c_proto void krb5_free_data_contents(krb5_context context, krb5_data * val);

c_proto void krb5_free_unparsed_name(krb5_context context, char * val);

c_proto krb5_error_code krb5_us_timeofday(krb5_context context, krb5_timestamp * seconds, krb5_int32 * microseconds);

c_proto krb5_error_code krb5_timeofday(krb5_context context, krb5_timestamp * timeret);

c_proto krb5_error_code krb5_os_localaddr(krb5_context context, krb5_address * * * addr);

c_proto krb5_error_code krb5_string_to_deltat(char * string, krb5_deltat * deltatp);

c_proto krb5_error_code krb5_enctype_to_name(krb5_enctype enctype, krb5_boolean shortest, char * buffer, size_t buflen);

c_proto krb5_error_code krb5_timestamp_to_string(krb5_timestamp timestamp, char * buffer, size_t buflen);

c_struct _krb5_prompt {
  char * prompt;
  int hidden;
  krb5_data * reply;
};

c_typedef struct _krb5_prompt krb5_prompt;

c_typedef krb5_error_code (*krb5_prompter_fct)(krb5_context, void *, const char *, const char *, int, krb5_prompt *);

c_fwd struct krb5_responder_context_st;

c_typedef struct krb5_responder_context_st * krb5_responder_context;

c_typedef krb5_error_code (*krb5_responder_fn)(krb5_context, void *, krb5_responder_context);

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

c_proto void krb5_get_init_creds_opt_init(krb5_get_init_creds_opt * opt);

c_proto void krb5_get_init_creds_opt_set_tkt_life(krb5_get_init_creds_opt * opt, krb5_deltat tkt_life);

c_proto void krb5_get_init_creds_opt_set_renew_life(krb5_get_init_creds_opt * opt, krb5_deltat renew_life);

c_proto void krb5_get_init_creds_opt_set_forwardable(krb5_get_init_creds_opt * opt, int forwardable);

c_proto void krb5_get_init_creds_opt_set_proxiable(krb5_get_init_creds_opt * opt, int proxiable);

c_proto void krb5_get_init_creds_opt_set_canonicalize(krb5_get_init_creds_opt * opt, int canonicalize);

c_proto void krb5_get_init_creds_opt_set_anonymous(krb5_get_init_creds_opt * opt, int anonymous);

c_proto void krb5_get_init_creds_opt_set_etype_list(krb5_get_init_creds_opt * opt, krb5_enctype * etype_list, int etype_list_length);

c_proto void krb5_get_init_creds_opt_set_address_list(krb5_get_init_creds_opt * opt, krb5_address * * addresses);

c_proto void krb5_get_init_creds_opt_set_preauth_list(krb5_get_init_creds_opt * opt, krb5_preauthtype * preauth_list, int preauth_list_length);

c_proto krb5_error_code krb5_get_init_creds_opt_set_out_ccache(krb5_context context, krb5_get_init_creds_opt * opt, krb5_ccache ccache);

c_typedef void (*krb5_expire_callback_func)(krb5_context, void *, krb5_timestamp, krb5_timestamp, krb5_boolean);

c_fwd struct _krb5_init_creds_context;

c_typedef struct _krb5_init_creds_context * krb5_init_creds_context;

c_proto void krb5_init_creds_free(krb5_context context, krb5_init_creds_context ctx);

c_proto krb5_error_code krb5_init_creds_get(krb5_context context, krb5_init_creds_context ctx);

c_proto krb5_error_code krb5_init_creds_get_creds(krb5_context context, krb5_init_creds_context ctx, krb5_creds * creds);

c_proto krb5_error_code krb5_init_creds_get_error(krb5_context context, krb5_init_creds_context ctx, krb5_error * * error);

c_proto krb5_error_code krb5_init_creds_init(krb5_context context, krb5_principal client, krb5_prompter_fct prompter, void * data, krb5_deltat start_time, krb5_get_init_creds_opt * options, krb5_init_creds_context * ctx);

c_proto krb5_error_code krb5_init_creds_step(krb5_context context, krb5_init_creds_context ctx, krb5_data * in, krb5_data * out, krb5_data * realm, unsigned int * flags);

c_proto krb5_error_code krb5_init_creds_set_service(krb5_context context, krb5_init_creds_context ctx, const char * service);

c_proto krb5_error_code krb5_init_creds_get_times(krb5_context context, krb5_init_creds_context ctx, krb5_ticket_times * times);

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

c_proto long profile_get_boolean(profile_t profile, const char * name, const char * subname, const char * subsubname, int def_val, int * ret_default);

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

c_proto void k5_clear_error(struct errinfo * ep);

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

c_struct _krb5_fast_armor {
  krb5_int32 armor_type;
  krb5_data armor_value;
};

c_typedef struct _krb5_fast_armor krb5_fast_armor;

c_proto krb5_pa_data * krb5int_find_pa_data(krb5_context arg0, krb5_pa_data *const * arg1, krb5_preauthtype arg2);

c_proto krb5_error_code k5_add_pa_data_from_data(krb5_pa_data * * * list, krb5_preauthtype pa_type, krb5_data * data);

c_proto krb5_error_code k5_add_empty_pa_data(krb5_pa_data * * * list, krb5_preauthtype pa_type);

c_proto krb5_error_code krb5int_copy_data_contents(krb5_context arg0, const krb5_data * arg1, krb5_data * arg2);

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

c_proto krb5_error_code encode_krb5_as_req(const krb5_kdc_req * rep, krb5_data * * code);

c_proto krb5_error_code encode_krb5_kdc_req_body(const krb5_kdc_req * rep, krb5_data * * code);

c_proto krb5_error_code encode_krb5_pa_pac_req(const krb5_pa_pac_req * arg0, krb5_data * * arg1);

c_proto krb5_error_code decode_krb5_encryption_key(const krb5_data * output, krb5_keyblock * * rep);

c_proto krb5_error_code decode_krb5_as_rep(const krb5_data * output, krb5_kdc_rep * * rep);

c_proto krb5_error_code decode_krb5_error(const krb5_data * output, krb5_error * * rep);

c_proto krb5_error_code decode_krb5_enc_data(const krb5_data * output, krb5_enc_data * * rep);

c_proto krb5_error_code k5_cc_store_primary_cred(krb5_context arg0, krb5_ccache arg1, krb5_creds * arg2);

c_proto krb5_error_code krb5_get_default_in_tkt_ktypes(krb5_context arg0, krb5_enctype * * arg1);

c_proto krb5_boolean krb5int_c_deprecated_enctype(krb5_enctype arg0);

c_proto krb5_error_code krb5_kdc_rep_decrypt_proc(krb5_context arg0, const krb5_keyblock * arg1, krb5_const_pointer arg2, krb5_kdc_rep * arg3);

c_proto void krb5_free_kdc_req(krb5_context arg0, krb5_kdc_req * arg1);

c_proto void krb5_free_kdc_rep(krb5_context arg0, krb5_kdc_rep * arg1);

c_proto void krb5_free_pa_data(krb5_context arg0, krb5_pa_data * * arg1);

c_proto void krb5_free_enc_data(krb5_context arg0, krb5_enc_data * arg1);

c_proto krb5_error_code krb5_set_time_offsets(krb5_context arg0, krb5_timestamp arg1, krb5_int32 arg2);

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

c_fwd struct kdclist;

c_fwd struct k5_response_items_st;

c_typedef struct k5_response_items_st k5_response_items;

c_typedef krb5_error_code (*get_as_key_fn)(krb5_context, krb5_principal, krb5_enctype, krb5_prompter_fct, void *, krb5_data *, krb5_data *, krb5_keyblock *, void *, k5_response_items *);

c_proto krb5_error_code krb5int_libdefault_boolean(krb5_context arg0, const krb5_data * arg1, const char * arg2, int * arg3);

c_proto krb5_error_code krb5int_libdefault_string(krb5_context context, const krb5_data * realm, const char * option, char * * ret_value);

c_proto krb5_error_code k5_generate_nonce(krb5_context context, int32_t * out);

c_proto krb5_error_code k5_init_creds_get(krb5_context context, krb5_init_creds_context ctx, krb5_boolean use_primary, struct kdclist * kdcs);

c_proto krb5_error_code k5_init_creds_current_time(krb5_context context, krb5_init_creds_context ctx, krb5_boolean allow_unauth, krb5_timestamp * time_out, krb5_int32 * usec_out);

c_proto krb5_error_code k5_preauth(krb5_context context, krb5_init_creds_context ctx, krb5_pa_data * * in_padata, krb5_boolean must_preauth, krb5_pa_data * * * padata_out, krb5_preauthtype * pa_type_out);

c_proto krb5_error_code k5_preauth_tryagain(krb5_context context, krb5_init_creds_context ctx, krb5_preauthtype pa_type, krb5_error * err, krb5_pa_data * * err_padata, krb5_pa_data * * * padata_out);

c_proto krb5_error_code k5_preauth_note_failed(krb5_init_creds_context ctx, krb5_preauthtype pa_type);

c_proto void k5_preauth_prepare_request(krb5_context context, krb5_get_init_creds_opt * opt, krb5_kdc_req * request);

c_proto void k5_preauth_request_context_init(krb5_context context, krb5_init_creds_context ctx);

c_proto void k5_preauth_request_context_fini(krb5_context context, krb5_init_creds_context ctx);

c_proto krb5_error_code k5_preauth_check_context(krb5_context context, krb5_init_creds_context ctx);

c_proto krb5_error_code k5_response_items_new(k5_response_items * * ri_out);

c_proto void k5_response_items_free(k5_response_items * ri);

c_proto krb5_boolean k5_response_items_empty(const k5_response_items * ri);

c_proto void k5_save_ctx_error(krb5_context ctx, krb5_error_code code, struct errinfo * out);

c_proto krb5_error_code k5_restore_ctx_error(krb5_context ctx, struct errinfo * in);

c_proto krb5_error_code k5_get_init_creds(krb5_context context, krb5_creds * creds, krb5_principal client, krb5_prompter_fct prompter, void * prompter_data, krb5_deltat start_time, const char * in_tkt_service, krb5_get_init_creds_opt * options, get_as_key_fn gak, void * gak_data, krb5_kdc_rep * * as_reply);

c_proto krb5_error_code k5_identify_realm(krb5_context context, krb5_principal client, const krb5_data * subject_cert, krb5_principal * client_out);

c_proto krb5_error_code k5_populate_gic_opt(krb5_context context, krb5_get_init_creds_opt * * opt, krb5_flags options, krb5_address *const * addrs, krb5_enctype * ktypes, krb5_preauthtype * pre_auth_types, krb5_creds * creds);

c_proto krb5_error_code k5_copy_creds_contents(krb5_context arg0, const krb5_creds * arg1, krb5_creds * arg2);

c_proto size_t k5_count_etypes(const krb5_enctype * list);

c_proto krb5_ccache k5_gic_opt_get_in_ccache(krb5_get_init_creds_opt * opt);

c_proto krb5_ccache k5_gic_opt_get_out_ccache(krb5_get_init_creds_opt * opt);

c_proto const char * k5_gic_opt_get_fast_ccache_name(krb5_get_init_creds_opt * opt);

c_proto void k5_gic_opt_get_expire_cb(krb5_get_init_creds_opt * opt, krb5_expire_callback_func * cb_out, void * * data_out);

c_proto void k5_gic_opt_get_responder(krb5_get_init_creds_opt * opt, krb5_responder_fn * responder_out, void * * data_out);

c_proto int k5_gic_opt_pac_request(krb5_get_init_creds_opt * opt);

c_struct canonprinc {
  krb5_const_principal princ;
  krb5_boolean no_hostrealm;
  krb5_boolean subst_defrealm;
  int step;
  char * canonhost;
  char * realm;
  krb5_principal_data copy;
  krb5_data components[2];
};

c_fn static inline void free_canonprinc(struct canonprinc * iter) {
  free(iter->canonhost);
  free(iter->realm);
}

c_proto krb5_error_code k5_kdclist_create(struct kdclist * * kdcs_out);

c_proto krb5_boolean k5_kdclist_any_replicas(krb5_context context, struct kdclist * kdcs);

c_proto void k5_kdclist_free(struct kdclist * kdcs);

c_proto krb5_error_code k5_sendto_kdc(krb5_context context, const krb5_data * message, const krb5_data * realm, krb5_boolean use_primary, krb5_boolean no_udp, krb5_data * reply_out, struct kdclist * hist);

c_proto krb5_error_code k5_time_with_offset(krb5_timestamp offset, krb5_int32 offset_usec, krb5_timestamp * time_out, krb5_int32 * usec_out);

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

c_typedef void * k5_json_value;

c_typedef unsigned int k5_json_tid;

c_proto k5_json_tid k5_json_get_tid(k5_json_value val);

c_proto void k5_json_release(k5_json_value val);

c_fwd struct k5_json_object_st;

c_typedef struct k5_json_object_st * k5_json_object;

c_proto int k5_json_object_create(k5_json_object * val_out);

c_proto size_t k5_json_object_count(k5_json_object obj);

c_proto int k5_json_encode(k5_json_value val, char * * json_out);

c_proto int k5_json_decode(const char * str, k5_json_value * val_out);

c_fwd struct krb5_preauth_req_context_st;

c_typedef struct krb5_preauth_req_context_st * krb5_preauth_req_context;

c_struct krb5_responder_context_st {
  k5_response_items * items;
};

c_struct gak_password {
  krb5_data storage;
  const krb5_data * password;
};

c_enum { NO_OFFSET = 0, UNAUTH_OFFSET, AUTH_OFFSET };

c_struct _krb5_init_creds_context {
  krb5_get_init_creds_opt * opt;
  krb5_get_init_creds_opt opt_storage;
  krb5_boolean identify_realm;
  const krb5_data * subject_cert;
  krb5_principal keytab_princ;
  char * in_tkt_service;
  krb5_prompter_fct prompter;
  void * prompter_data;
  get_as_key_fn gak_fct;
  void * gak_data;
  krb5_timestamp request_time;
  krb5_deltat start_time;
  krb5_deltat tkt_life;
  krb5_deltat renew_life;
  krb5_boolean complete;
  unsigned int loopcount;
  struct gak_password gakpw;
  krb5_error * err_reply;
  krb5_pa_data * * err_padata;
  krb5_creds cred;
  krb5_kdc_req * request;
  krb5_kdc_rep * reply;
  krb5_data * outer_request_body;
  krb5_data * inner_request_body;
  krb5_data * encoded_previous_request;
  struct krb5int_fast_request_state * fast_state;
  krb5_pa_data * * optimistic_padata;
  krb5_pa_data * * method_padata;
  krb5_pa_data * * more_padata;
  krb5_boolean default_salt;
  krb5_data salt;
  krb5_data s2kparams;
  krb5_keyblock as_key;
  krb5_enctype etype;
  krb5_boolean info_pa_permitted;
  krb5_boolean restarted;
  krb5_boolean encts_disabled;
  krb5_init_creds_context auto_armor_ctx;
  krb5_get_init_creds_opt * auto_armor_opt;
  krb5_ccache auto_armor_ccache;
  struct krb5_responder_context_st rctx;
  krb5_preauthtype current_preauth_type;
  krb5_preauthtype selected_preauth_type;
  krb5_preauthtype allowed_preauth_type;
  k5_json_object cc_config_in;
  k5_json_object cc_config_out;
  krb5_timestamp pa_offset;
  krb5_int32 pa_offset_usec;
  unsigned int pa_offset_state;
  krb5_preauth_req_context preauth_reqctx;
};

c_proto krb5_error_code krb5_get_as_key_password(krb5_context context, krb5_principal client, krb5_enctype etype, krb5_prompter_fct prompter, void * prompter_data, krb5_data * salt, krb5_data * params, krb5_keyblock * as_key, void * gak_data, k5_response_items * ritems);

c_proto static krb5_error_code make_preauth_list(krb5_context arg0, krb5_preauthtype * arg1, int arg2, krb5_pa_data * * * arg3);

c_proto static krb5_error_code sort_krb5_padata_sequence(krb5_context context, krb5_data * realm, krb5_pa_data * * padata);

c_fn static krb5_error_code decrypt_as_reply(krb5_context context, krb5_init_creds_context ctx, const krb5_keyblock * strengthen_key, krb5_keyblock * key_out) {
  krb5_error_code ret;
  krb5_keyblock key;
  krb5_responder_fn responder;
  void * responder_data;
  memset(key_out, 0, (sizeof((*key_out))));
  memset(&key, 0, (sizeof((key))));
  if (ctx->as_key.length) {
    do {
      if (context->trace_callback != ((void *)0))
        krb5int_trace(context, "AS key determined by preauth: {keyblock}", &ctx->as_key);
    } while (0);
    ret = krb5int_fast_reply_key(context, strengthen_key, &ctx->as_key, &key);
    if (ret)
      return ret;
    ret = krb5_kdc_rep_decrypt_proc(context, &key, ((void *)0), ctx->reply);
    if (!ret) {
      *key_out = key;
      return 0;
    }
    krb5_free_keyblock_contents(context, &key);
    do {
      if (context->trace_callback != ((void *)0))
        krb5int_trace(context, "Decrypt with preauth AS key failed: {kerr}", ret);
    } while (0);
  } else {
    k5_gic_opt_get_responder(ctx->opt, &responder, &responder_data);
    if (responder != ((void *)0)) {
      ret = ctx->gak_fct(context, ctx->request->client, ctx->etype, ((void *)0), ((void *)0), ((void *)0), ((void *)0), ((void *)0), ctx->gak_data, ctx->rctx.items);
      if (ret)
        return ret;
      if (!k5_response_items_empty(ctx->rctx.items)) {
        ret = (*responder)(context, responder_data, &ctx->rctx);
        if (ret)
          return ret;
      }
    }
  }
  do {
    if (context->trace_callback != ((void *)0))
      krb5int_trace(context, "Getting AS key, salt \"{data}\", params \"{data}\"", &ctx->salt, &ctx->s2kparams);
  } while (0);
  ret = ctx->gak_fct(context, ctx->request->client, ctx->reply->enc_part.enctype, ctx->prompter, ctx->prompter_data, &ctx->salt, &ctx->s2kparams, &ctx->as_key, ctx->gak_data, ctx->rctx.items);
  if (ret)
    return ret;
  do {
    if (context->trace_callback != ((void *)0))
      krb5int_trace(context, "AS key obtained from gak_fct: {keyblock}", &ctx->as_key);
  } while (0);
  ret = krb5int_fast_reply_key(context, strengthen_key, &ctx->as_key, &key);
  if (ret)
    return ret;
  ret = krb5_kdc_rep_decrypt_proc(context, &key, ((void *)0), ctx->reply);
  if (ret) {
    krb5_free_keyblock_contents(context, &key);
    return ret;
  }
  *key_out = key;
  return 0;
}

c_fn static krb5_error_code verify_anonymous(krb5_context context, krb5_kdc_req * request, krb5_kdc_rep * reply, krb5_keyblock * as_key) {
  krb5_error_code ret = 0;
  krb5_pa_data * pa;
  krb5_data scratch;
  krb5_keyblock * kdc_key = ((void *)0);
  krb5_keyblock * expected = ((void *)0);
  krb5_enc_data * enc = ((void *)0);
  krb5_keyblock * session = reply->enc_part2->session;
  if (!krb5_principal_compare_any_realm(context, request->client, krb5_anonymous_principal()))
    return 0;
  pa = krb5int_find_pa_data(context, reply->padata, 147);
  if (pa == ((void *)0))
    goto verification_error;
  scratch.length = pa->length;
  scratch.data = (char *)pa->contents;
  ret = decode_krb5_enc_data(&scratch, &enc);
  if (ret)
    goto cleanup;
  scratch.data = k5alloc(enc->ciphertext.length, &ret);
  if (ret)
    goto cleanup;
  scratch.length = enc->ciphertext.length;
  ret = krb5_c_decrypt(context, as_key, 44, ((void *)0), enc, &scratch);
  if (ret) {
    free(scratch.data);
    goto cleanup;
  }
  ret = decode_krb5_encryption_key(&scratch, &kdc_key);
  explicit_bzero(scratch.data, scratch.length);
  free(scratch.data);
  if (ret)
    goto cleanup;
  ret = krb5_c_fx_cf2_simple(context, kdc_key, "PKINIT", as_key, "KEYEXCHANGE", &expected);
  if (ret)
    goto cleanup;
  if ((expected->enctype != session->enctype) || (expected->length != session->length) || (memcmp(expected->contents, session->contents, expected->length) != 0))
    goto verification_error;
  cleanup:
  if (kdc_key)
    krb5_free_keyblock(context, kdc_key);
  if (expected)
    krb5_free_keyblock(context, expected);
  if (enc)
    krb5_free_enc_data(context, enc);
  return ret;
  verification_error:
  ret = (-1765328237L);
  krb5_set_error_message(context, ret, dcgettext("mit-krb5", "Reply has wrong form of session key for anonymous request", 5));
  goto cleanup;
}

c_fn static krb5_error_code verify_as_reply(krb5_context context, krb5_timestamp time_now, krb5_kdc_req * request, krb5_kdc_rep * as_reply) {
  krb5_error_code retval;
  int canon_req;
  int canon_ok;
  krb5_timestamp time_offset;
  if (!as_reply->enc_part2->times.starttime)
    as_reply->enc_part2->times.starttime = as_reply->enc_part2->times.authtime;
  canon_req = ((request->kdc_options & 65536) != 0) || request->client->type == 10 || (request->kdc_options & 32768);
  if (canon_req) {
    canon_ok = ((request->server)->length == 2 && data_eq_string((request->server)->data[0], "krbtgt")) && ((as_reply->enc_part2->server)->length == 2 && data_eq_string((as_reply->enc_part2->server)->data[0], "krbtgt"));
  } else
    canon_ok = 0;
  if ((!canon_ok && !krb5_principal_compare(context, as_reply->enc_part2->server, request->server)) || (!canon_req && !krb5_principal_compare(context, as_reply->client, request->client)) || !krb5_principal_compare(context, as_reply->enc_part2->server, as_reply->ticket->server) || (request->nonce != as_reply->enc_part2->nonce) || ((request->kdc_options & 33554432) && (request->from != 0) && (request->from != as_reply->enc_part2->times.starttime)) || ((request->till != 0) && ts_after(as_reply->enc_part2->times.endtime, request->till)) || ((request->kdc_options & 8388608) && (request->rtime != 0) && ts_after(as_reply->enc_part2->times.renew_till, request->rtime)) || ((request->kdc_options & 16) && !(request->kdc_options & 8388608) && (as_reply->enc_part2->flags & 8388608) && (request->till != 0) && ts_after(as_reply->enc_part2->times.renew_till, request->till))) {
    return (-1765328237L);
  }
  if (context->library_options & 1) {
    time_offset = ts_delta(as_reply->enc_part2->times.authtime, time_now);
    retval = krb5_set_time_offsets(context, time_offset, 0);
    if (retval)
      return retval;
  } else {
    if ((request->from == 0) && !ts_within(as_reply->enc_part2->times.starttime, time_now, context->clockskew))
      return ((-1765328236L));
  }
  return 0;
}

c_fn static krb5_error_code stash_as_reply(krb5_context context, krb5_kdc_rep * as_reply, krb5_creds * creds, krb5_ccache ccache) {
  krb5_error_code retval;
  krb5_data * packet;
  krb5_principal client;
  krb5_principal server;
  client = ((void *)0);
  server = ((void *)0);
  if (!creds->client)
    if ((retval = krb5_copy_principal(context, as_reply->client, &client)))
      goto cleanup;
  if (!creds->server)
    if ((retval = krb5_copy_principal(context, as_reply->enc_part2->server, &server)))
      goto cleanup;
  if ((retval = krb5_copy_keyblock_contents(context, as_reply->enc_part2->session, &creds->keyblock)))
    goto cleanup;
  creds->times = as_reply->enc_part2->times;
  creds->is_skey = 0;
  creds->ticket_flags = as_reply->enc_part2->flags;
  if ((retval = krb5_copy_addresses(context, as_reply->enc_part2->caddrs, &creds->addresses)))
    goto cleanup;
  creds->second_ticket.length = 0;
  creds->second_ticket.data = 0;
  if ((retval = encode_krb5_ticket(as_reply->ticket, &packet)))
    goto cleanup;
  creds->ticket = *packet;
  free(packet);
  if (ccache)
    if ((retval = krb5_cc_store_cred(context, ccache, creds)))
      goto cleanup;
  if (!creds->client)
    creds->client = client;
  if (!creds->server)
    creds->server = server;
  cleanup:
  if (retval) {
    if (client)
      krb5_free_principal(context, client);
    if (server)
      krb5_free_principal(context, server);
    if (creds->keyblock.contents) {
      memset(creds->keyblock.contents, 0, creds->keyblock.length);
      free(creds->keyblock.contents);
      creds->keyblock.contents = 0;
      creds->keyblock.length = 0;
    }
    if (creds->ticket.data) {
      free(creds->ticket.data);
      creds->ticket.data = 0;
    }
    if (creds->addresses) {
      krb5_free_addresses(context, creds->addresses);
      creds->addresses = 0;
    }
  }
  return (retval);
}

c_fn static krb5_error_code make_preauth_list(krb5_context context, krb5_preauthtype * ptypes, int nptypes, krb5_pa_data * * * ret_list) {
  krb5_preauthtype * ptypep;
  krb5_pa_data * * preauthp;
  int i;
  if (nptypes < 0) {
    for (nptypes = 0, ptypep = ptypes; *ptypep; ptypep++, nptypes++)
      ;
  }
  if ((preauthp = (krb5_pa_data * *)malloc((nptypes + 1) * (sizeof(krb5_pa_data *)))) == ((void *)0))
    return (12);
  for (i = 0; i < nptypes; i++) {
    if ((preauthp[i] = (krb5_pa_data *)malloc((sizeof(krb5_pa_data)))) == ((void *)0)) {
      for (; i >= 0; i.-)
        free(preauthp[i]);
      free(preauthp);
      return (12);
    }
    preauthp[i]->magic = (-1760647406L);
    preauthp[i]->pa_type = ptypes[i];
    preauthp[i]->length = 0;
    preauthp[i]->contents = 0;
  }
  preauthp[nptypes] = ((void *)0);
  *ret_list = preauthp;
  return 0;
}

c_fn static krb5_error_code sort_krb5_padata_sequence(krb5_context context, krb5_data * realm, krb5_pa_data * * padata) {
  int i;
  int j;
  int base;
  krb5_error_code ret;
  const char * p;
  long l;
  char * q;
  char * preauth_types = ((void *)0);
  krb5_pa_data * tmp;
  int need_free_string = 1;
  if ((padata == ((void *)0)) || (padata[0] == ((void *)0))) {
    return 0;
  }
  ret = krb5int_libdefault_string(context, realm, "preferred_preauth_types", &preauth_types);
  if ((ret != 0) || (preauth_types == ((void *)0))) {
    preauth_types = "17, 16, 15, 14";
    need_free_string = 0;
  }
  base = 0;
  for (p = preauth_types; *p != '\x00'; ) {
    p += strspn(p, ", ");
    if (*p != '\x00') {
      l = strtol(p, &q, 10);
      if ((q != ((void *)0)) && (q > p)) {
        for (i = base; padata[i] != ((void *)0); i++) {
          if (padata[i]->pa_type == l) {
            tmp = padata[i];
            for (j = i; j > base; j.-)
              padata[j] = padata[j - 1];
            padata[base] = tmp;
            base++;
            break;
          }
        }
        p = q;
      } else {
        break;
      }
    }
  }
  if (need_free_string)
    free(preauth_types);
  return 0;
}

c_fn static krb5_error_code build_in_tkt_name(krb5_context context, const char * in_tkt_service, krb5_const_principal client, krb5_principal * server_out) {
  krb5_error_code ret;
  krb5_principal server = ((void *)0);
  *server_out = ((void *)0);
  if (in_tkt_service) {
    ret = krb5_parse_name_flags(context, in_tkt_service, 8, &server);
    if (ret)
      return ret;
    krb5_free_data_contents(context, &server->realm);
    ret = krb5int_copy_data_contents(context, &client->realm, &server->realm);
    if (ret) {
      krb5_free_principal(context, server);
      return ret;
    }
  } else {
    ret = krb5_build_principal_ext(context, &server, client->realm.length, client->realm.data, 6, "krbtgt", client->realm.length, client->realm.data, 0);
    if (ret)
      return ret;
  }
  *server_out = server;
  return 0;
}

c_fn void krb5_init_creds_free(krb5_context context, krb5_init_creds_context ctx) {
  if (ctx == ((void *)0))
    return;
  k5_response_items_free(ctx->rctx.items);
  free(ctx->in_tkt_service);
  zapfree(ctx->gakpw.storage.data, ctx->gakpw.storage.length);
  k5_preauth_request_context_fini(context, ctx);
  krb5_free_error(context, ctx->err_reply);
  krb5_free_pa_data(context, ctx->err_padata);
  krb5_free_cred_contents(context, &ctx->cred);
  krb5_free_kdc_req(context, ctx->request);
  krb5_free_kdc_rep(context, ctx->reply);
  krb5_free_data(context, ctx->outer_request_body);
  krb5_free_data(context, ctx->inner_request_body);
  krb5_free_data(context, ctx->encoded_previous_request);
  krb5int_fast_free_state(context, ctx->fast_state);
  krb5_free_pa_data(context, ctx->optimistic_padata);
  krb5_free_pa_data(context, ctx->method_padata);
  krb5_free_pa_data(context, ctx->more_padata);
  krb5_free_data_contents(context, &ctx->salt);
  krb5_free_data_contents(context, &ctx->s2kparams);
  krb5_free_keyblock_contents(context, &ctx->as_key);
  krb5_init_creds_free(context, ctx->auto_armor_ctx);
  krb5_get_init_creds_opt_free(context, ctx->auto_armor_opt);
  if (ctx->auto_armor_ccache != ((void *)0))
    krb5_cc_destroy(context, ctx->auto_armor_ccache);
  k5_json_release(ctx->cc_config_in);
  k5_json_release(ctx->cc_config_out);
  free(ctx);
}

c_fn krb5_error_code k5_init_creds_get(krb5_context context, krb5_init_creds_context ctx, krb5_boolean use_primary, struct kdclist * kdcs) {
  krb5_error_code code;
  krb5_data request;
  krb5_data reply;
  krb5_data realm;
  unsigned int flags = 0;
  int no_udp = 0;
  request.length = 0;
  request.data = ((void *)0);
  reply.length = 0;
  reply.data = ((void *)0);
  realm.length = 0;
  realm.data = ((void *)0);
  for (; ; ) {
    code = krb5_init_creds_step(context, ctx, &reply, &request, &realm, &flags);
    if (code == (-1765328332L) && !no_udp) {
      do {
        if (context->trace_callback != ((void *)0))
          krb5int_trace(context, "Request or response is too big for UDP; retrying with TCP");
      } while (0);
      no_udp = 1;
    } else
      if (code != 0 || !(flags & 1))
        break;
    krb5_free_data_contents(context, &reply);
    code = k5_sendto_kdc(context, &request, &realm, use_primary, no_udp, &reply, kdcs);
    if (code != 0)
      break;
    krb5_free_data_contents(context, &request);
    krb5_free_data_contents(context, &realm);
  }
  krb5_free_data_contents(context, &request);
  krb5_free_data_contents(context, &reply);
  krb5_free_data_contents(context, &realm);
  return code;
}

c_fn krb5_error_code krb5_init_creds_get(krb5_context context, krb5_init_creds_context ctx) {
  return k5_init_creds_get(context, ctx, 0, ((void *)0));
}

c_fn krb5_error_code krb5_init_creds_get_creds(krb5_context context, krb5_init_creds_context ctx, krb5_creds * creds) {
  if (!ctx->complete)
    return (-1765328241L);
  return k5_copy_creds_contents(context, &ctx->cred, creds);
}

c_fn krb5_error_code krb5_init_creds_get_times(krb5_context context, krb5_init_creds_context ctx, krb5_ticket_times * times) {
  if (!ctx->complete)
    return (-1765328241L);
  *times = ctx->cred.times;
  return 0;
}

c_fn krb5_error_code krb5_init_creds_get_error(krb5_context context, krb5_init_creds_context ctx, krb5_error * * error) {
  krb5_error_code code;
  krb5_error * ret = ((void *)0);
  *error = ((void *)0);
  if (ctx->err_reply == ((void *)0))
    return 0;
  ret = k5alloc((sizeof((*ret))), &code);
  if (code != 0)
    goto cleanup;
  ret->magic = (-1760647402L);
  ret->ctime = ctx->err_reply->ctime;
  ret->cusec = ctx->err_reply->cusec;
  ret->susec = ctx->err_reply->susec;
  ret->stime = ctx->err_reply->stime;
  ret->error = ctx->err_reply->error;
  if (ctx->err_reply->client != ((void *)0)) {
    code = krb5_copy_principal(context, ctx->err_reply->client, &ret->client);
    if (code != 0)
      goto cleanup;
  }
  code = krb5_copy_principal(context, ctx->err_reply->server, &ret->server);
  if (code != 0)
    goto cleanup;
  code = krb5int_copy_data_contents(context, &ctx->err_reply->text, &ret->text);
  if (code != 0)
    goto cleanup;
  code = krb5int_copy_data_contents(context, &ctx->err_reply->e_data, &ret->e_data);
  if (code != 0)
    goto cleanup;
  *error = ret;
  cleanup:
  if (code != 0)
    krb5_free_error(context, ret);
  return code;
}

c_fn krb5_error_code k5_init_creds_current_time(krb5_context context, krb5_init_creds_context ctx, krb5_boolean allow_unauth, krb5_timestamp * time_out, krb5_int32 * usec_out) {
  if (ctx->pa_offset_state != NO_OFFSET && (allow_unauth || ctx->pa_offset_state == AUTH_OFFSET) && (context->library_options & 1)) {
    return k5_time_with_offset(ctx->pa_offset, ctx->pa_offset_usec, time_out, usec_out);
  } else {
    return krb5_us_timeofday(context, time_out, usec_out);
  }
}

c_fn static krb5_error_code set_request_times(krb5_context context, krb5_init_creds_context ctx) {
  krb5_error_code code;
  krb5_timestamp from;
  krb5_timestamp now;
  krb5_int32 now_ms;
  code = k5_init_creds_current_time(context, ctx, 1, &now, &now_ms);
  if (code != 0)
    return code;
  from = ts_incr(now, ctx->start_time);
  if (ctx->start_time != 0)
    ctx->request->from = from;
  ctx->request->till = ts_incr(from, ctx->tkt_life);
  if (ctx->renew_life > 0) {
    ctx->request->rtime = ts_incr(from, ctx->renew_life);
    if (ts_after(ctx->request->till, ctx->request->rtime))
      ctx->request->rtime = ctx->request->till;
    ctx->request->kdc_options &= ~16;
  } else {
    ctx->request->rtime = 0;
  }
  return 0;
}

c_fn static void read_allowed_preauth_type(krb5_context context, krb5_init_creds_context ctx) {
  krb5_error_code ret;
  krb5_data config;
  char * tmp;
  char * p;
  krb5_ccache in_ccache = k5_gic_opt_get_in_ccache(ctx->opt);
  ctx->allowed_preauth_type = 0;
  if (in_ccache == ((void *)0))
    return;
  memset(&config, 0, (sizeof((config))));
  if (krb5_cc_get_config(context, in_ccache, ctx->request->server, "pa_type", &config) != 0)
    return;
  tmp = k5memdup0(config.data, config.length, &ret);
  krb5_free_data_contents(context, &config);
  if (tmp == ((void *)0))
    return;
  ctx->allowed_preauth_type = strtol(tmp, &p, 10);
  if (p == ((void *)0) || *p != '\x00')
    ctx->allowed_preauth_type = 0;
  free(tmp);
}

c_fn static krb5_boolean encts_disabled(profile_t profile, const krb5_data * realm) {
  krb5_error_code ret;
  char * realmstr;
  int bval;
  realmstr = k5memdup0(realm->data, realm->length, &ret);
  if (realmstr == ((void *)0))
    return 0;
  ret = profile_get_boolean(profile, "realms", realmstr, "disable_encrypted_timestamp", 0, &bval);
  free(realmstr);
  return (ret == 0) ? bval : 0;
}

c_fn static krb5_boolean auto_fast_armor_enabled(profile_t profile, const krb5_data * realm) {
  krb5_error_code ret;
  char * realmstr;
  int bval;
  realmstr = k5memdup0(realm->data, realm->length, &ret);
  if (realmstr == ((void *)0))
    return 0;
  ret = profile_get_boolean(profile, "realms", realmstr, "auto_fast_armor", 0, &bval);
  free(realmstr);
  return (ret == 0) ? bval : 0;
}

c_fn static krb5_boolean want_auto_armor(krb5_context context, krb5_init_creds_context ctx) {
  if (k5_gic_opt_get_fast_ccache_name(ctx->opt) != ((void *)0))
    return 0;
  if (krb5_principal_compare_any_realm(context, ctx->request->client, krb5_anonymous_principal()))
    return 0;
  return auto_fast_armor_enabled(context->profile, &ctx->request->client->realm);
}

c_fn static krb5_error_code begin_auto_armor(krb5_context context, krb5_init_creds_context ctx) {
  krb5_error_code ret;
  krb5_principal anon_princ = ((void *)0);
  const krb5_data * realm = &ctx->request->client->realm;
  do {
    if (context->trace_callback != ((void *)0))
      krb5int_trace(context, "Acquiring anonymous PKINIT armor ticket for FAST");
  } while (0);
  ret = krb5_cc_new_unique(context, "MEMORY", ((void *)0), &ctx->auto_armor_ccache);
  if (ret)
    goto cleanup;
  ret = krb5_build_principal_ext(context, &anon_princ, realm->length, realm->data, strlen("WELLKNOWN"), "WELLKNOWN", strlen("ANONYMOUS"), "ANONYMOUS", 0);
  if (ret)
    goto cleanup;
  anon_princ->type = 11;
  ret = krb5_get_init_creds_opt_alloc(context, &ctx->auto_armor_opt);
  if (ret)
    goto cleanup;
  krb5_get_init_creds_opt_set_anonymous(ctx->auto_armor_opt, 1);
  krb5_get_init_creds_opt_set_tkt_life(ctx->auto_armor_opt, 60 * 60);
  ret = krb5_get_init_creds_opt_set_out_ccache(context, ctx->auto_armor_opt, ctx->auto_armor_ccache);
  if (ret)
    goto cleanup;
  ret = krb5_init_creds_init(context, anon_princ, ((void *)0), ((void *)0), ctx->start_time, ctx->auto_armor_opt, &ctx->auto_armor_ctx);
  if (ret)
    goto cleanup;
  cleanup:
  krb5_free_principal(context, anon_princ);
  return ret;
}

c_fn static krb5_error_code restart_init_creds_loop(krb5_context context, krb5_init_creds_context ctx, krb5_boolean fast_upgrade) {
  krb5_error_code code = 0;
  krb5_free_pa_data(context, ctx->optimistic_padata);
  krb5_free_pa_data(context, ctx->method_padata);
  krb5_free_pa_data(context, ctx->more_padata);
  krb5_free_pa_data(context, ctx->err_padata);
  krb5_free_error(context, ctx->err_reply);
  ctx->optimistic_padata = ctx->method_padata = ctx->more_padata = ((void *)0);
  ctx->err_padata = ((void *)0);
  ctx->err_reply = ((void *)0);
  ctx->selected_preauth_type = 0;
  krb5int_fast_free_state(context, ctx->fast_state);
  ctx->fast_state = ((void *)0);
  code = krb5int_fast_make_state(context, &ctx->fast_state);
  if (code != 0)
    goto cleanup;
  if (fast_upgrade)
    ctx->fast_state->fast_state_flags |= (1L << 0);
  k5_preauth_request_context_fini(context, ctx);
  k5_preauth_request_context_init(context, ctx);
  krb5_free_data(context, ctx->outer_request_body);
  ctx->outer_request_body = ((void *)0);
  if (ctx->opt->flags & 64) {
    code = make_preauth_list(context, ctx->opt->preauth_list, ctx->opt->preauth_list_length, &ctx->optimistic_padata);
    if (code)
      goto cleanup;
  }
  if (encts_disabled(context->profile, &ctx->request->client->realm))
    ctx->encts_disabled = 1;
  krb5_free_principal(context, ctx->request->server);
  ctx->request->server = ((void *)0);
  code = build_in_tkt_name(context, ctx->in_tkt_service, ctx->request->client, &ctx->request->server);
  if (code != 0)
    goto cleanup;
  code = krb5int_fast_as_armor(context, ctx->fast_state, ctx->opt, ctx->auto_armor_ccache, ctx->request);
  if (code != 0)
    goto cleanup;
  k5_preauth_prepare_request(context, ctx->opt, ctx->request);
  code = krb5int_fast_prep_req_body(context, ctx->fast_state, ctx->request, &ctx->outer_request_body);
  if (code != 0)
    goto cleanup;
  read_allowed_preauth_type(context, ctx);
  cleanup:
  return code;
}

c_fn krb5_error_code krb5_init_creds_init(krb5_context context, krb5_principal client, krb5_prompter_fct prompter, void * data, krb5_deltat start_time, krb5_get_init_creds_opt * opt, krb5_init_creds_context * pctx) {
  krb5_error_code code;
  krb5_init_creds_context ctx;
  int tmp;
  char * str = ((void *)0);
  do {
    if (context->trace_callback != ((void *)0))
      krb5int_trace(context, "Getting initial credentials for {princ}", client);
  } while (0);
  ctx = k5alloc((sizeof((*ctx))), &code);
  if (code != 0)
    goto cleanup;
  ctx->request = k5alloc((sizeof(krb5_kdc_req)), &code);
  if (code != 0)
    goto cleanup;
  ctx->info_pa_permitted = 1;
  code = krb5_copy_principal(context, client, &ctx->request->client);
  if (code != 0)
    goto cleanup;
  ctx->prompter = prompter;
  ctx->prompter_data = data;
  ctx->gak_fct = krb5_get_as_key_password;
  ctx->gak_data = &ctx->gakpw;
  ctx->start_time = start_time;
  if (opt == ((void *)0)) {
    ctx->opt = &ctx->opt_storage;
    krb5_get_init_creds_opt_init(ctx->opt);
  } else {
    ctx->opt = opt;
  }
  code = k5_response_items_new(&ctx->rctx.items);
  if (code != 0)
    goto cleanup;
  ctx->request->kdc_options = context->kdc_default_options;
  if (ctx->opt->flags & 4)
    tmp = ctx->opt->forwardable;
  else
    if (krb5int_libdefault_boolean(context, &ctx->request->client->realm, "forwardable", &tmp) == 0)
      ;
    else
      tmp = 0;
  if (tmp)
    ctx->request->kdc_options |= 1073741824;
  if (ctx->opt->flags & 8)
    tmp = ctx->opt->proxiable;
  else
    if (krb5int_libdefault_boolean(context, &ctx->request->client->realm, "proxiable", &tmp) == 0)
      ;
    else
      tmp = 0;
  if (tmp)
    ctx->request->kdc_options |= 268435456;
  if (ctx->opt->flags & 512)
    tmp = 1;
  else
    if (krb5int_libdefault_boolean(context, &ctx->request->client->realm, "canonicalize", &tmp) == 0)
      ;
    else
      tmp = 0;
  if (tmp)
    ctx->request->kdc_options |= 65536;
  if (ctx->start_time > 0)
    ctx->request->kdc_options |= 67108864 | 33554432;
  if (ctx->opt->flags & 1)
    ctx->tkt_life = ctx->opt->tkt_life;
  else
    if (krb5int_libdefault_string(context, &ctx->request->client->realm, "ticket_lifetime", &str) == 0) {
      code = krb5_string_to_deltat(str, &ctx->tkt_life);
      if (code != 0)
        goto cleanup;
      free(str);
      str = ((void *)0);
    } else
      ctx->tkt_life = 24 * 60 * 60;
  if (ctx->opt->flags & 2)
    ctx->renew_life = ctx->opt->renew_life;
  else
    if (krb5int_libdefault_string(context, &ctx->request->client->realm, "renew_lifetime", &str) == 0) {
      code = krb5_string_to_deltat(str, &ctx->renew_life);
      if (code != 0)
        goto cleanup;
      free(str);
      str = ((void *)0);
    } else
      ctx->renew_life = 0;
  if (ctx->renew_life > 0)
    ctx->request->kdc_options |= 8388608;
  if (ctx->opt->flags & 16) {
    ctx->request->ktype = k5memdup(ctx->opt->etype_list, ctx->opt->etype_list_length * (sizeof(krb5_enctype)), &code);
    if (code != 0)
      goto cleanup;
    ctx->request->nktypes = ctx->opt->etype_list_length;
  } else
    if (krb5_get_default_in_tkt_ktypes(context, &ctx->request->ktype) == 0) {
      ctx->request->nktypes = k5_count_etypes(ctx->request->ktype);
    } else {
      code = (-1765328147L);
      goto cleanup;
    }
  if (ctx->request->nktypes > 0)
    ctx->etype = ctx->request->ktype[0];
  if (ctx->opt->flags & 32) {
    code = krb5_copy_addresses(context, ctx->opt->address_list, &ctx->request->addresses);
    if (code != 0)
      goto cleanup;
  } else
    if (krb5int_libdefault_boolean(context, &ctx->request->client->realm, "noaddresses", &tmp) != 0 || tmp) {
      ctx->request->addresses = ((void *)0);
    } else {
      code = krb5_os_localaddr(context, &ctx->request->addresses);
      if (code != 0)
        goto cleanup;
    }
  if (ctx->opt->flags & 128) {
    code = krb5int_copy_data_contents(context, ctx->opt->salt, &ctx->salt);
    if (code != 0)
      goto cleanup;
    ctx->default_salt = 0;
  } else {
    ctx->salt = empty_data();
    ctx->default_salt = 1;
  }
  if (ctx->opt->flags & 1024) {
    ctx->request->kdc_options |= 32768;
    if (client->length == 1 && client->data[0].length == 0) {
      krb5_principal new_client;
      code = krb5_build_principal_ext(context, &new_client, client->realm.length, client->realm.data, strlen("WELLKNOWN"), "WELLKNOWN", strlen("ANONYMOUS"), "ANONYMOUS", 0);
      if (code)
        goto cleanup;
      krb5_free_principal(context, ctx->request->client);
      ctx->request->client = new_client;
      ctx->request->client->type = 11;
    }
  }
  if (krb5_principal_compare_any_realm(context, ctx->request->client, krb5_anonymous_principal())) {
    ctx->request->kdc_options |= 32768;
    ctx->request->client->type = 11;
  }
  if (want_auto_armor(context, ctx)) {
    code = begin_auto_armor(context, ctx);
    if (code)
      goto cleanup;
  }
  *pctx = ctx;
  ctx = ((void *)0);
  cleanup:
  krb5_init_creds_free(context, ctx);
  free(str);
  return code;
}

c_fn krb5_error_code krb5_init_creds_set_service(krb5_context context, krb5_init_creds_context ctx, const char * service) {
  char * s;
  do {
    if (context->trace_callback != ((void *)0))
      krb5int_trace(context, "Setting initial creds service to {str}", service);
  } while (0);
  s = strdup(service);
  if (s == ((void *)0))
    return 12;
  free(ctx->in_tkt_service);
  ctx->in_tkt_service = s;
  return restart_init_creds_loop(context, ctx, 0);
}

c_fn static krb5_error_code init_creds_validate_reply(krb5_context context, krb5_init_creds_context ctx, krb5_data * reply) {
  krb5_error_code code;
  krb5_error * error = ((void *)0);
  krb5_kdc_rep * as_reply = ((void *)0);
  krb5_free_error(context, ctx->err_reply);
  ctx->err_reply = ((void *)0);
  krb5_free_kdc_rep(context, ctx->reply);
  ctx->reply = ((void *)0);
  if (((reply != ((void *)0)) && (reply)->length && ((((reply)->data[0] & ~32) == ((30) | 64))))) {
    code = decode_krb5_error(reply, &error);
    if (code != 0)
      return code;
    ((void)(sizeof((__assert_single_arg(error != ((void *)0))))), __c_stmt_expr({ if (error != ((void *)0)) { } else __assert_fail("error != NULL", "get_in_tkt.c", 1186, __PRETTY_FUNCTION__); }));
    do {
      if (context->trace_callback != ((void *)0))
        krb5int_trace(context, "Received error from KDC: {kerr}", error->error + (-1765328384L));
    } while (0);
    if (error->error == 52) {
      krb5_free_error(context, error);
      return (-1765328332L);
    } else {
      ctx->err_reply = error;
      return 0;
    }
  }
  if (reply->length != 0 && !((reply != ((void *)0)) && (reply)->length && ((((reply)->data[0] & ~32) == ((11) | 64))))) {
    unsigned int t_switch;
    if (reply->length < 2)
      return (-1765328344L);
    t_switch = reply->data[1];
    t_switch &= ~1;
    if (t_switch == (5 << 1) && reply->data[0] == 4) {
      code = (-1765328165L);
    } else {
      code = (-1765328344L);
    }
    return code;
  }
  code = decode_krb5_as_rep(reply, &as_reply);
  if (code != 0)
    return code;
  if (as_reply->msg_type != ((krb5_msgtype)11)) {
    krb5_free_kdc_rep(context, as_reply);
    return (-1765328344L);
  }
  ctx->reply = as_reply;
  return 0;
}

c_fn static krb5_error_code save_selected_preauth_type(krb5_context context, krb5_ccache ccache, krb5_init_creds_context ctx) {
  krb5_data config_data;
  char * tmp;
  krb5_error_code code;
  if (ctx->selected_preauth_type == 0)
    return 0;
  if (asprintf(&tmp, "%ld", (long)ctx->selected_preauth_type) < 0)
    return 12;
  config_data = string2data(tmp);
  code = krb5_cc_set_config(context, ccache, ctx->cred.server, "pa_type", &config_data);
  free(tmp);
  return code;
}

c_fn static krb5_error_code clear_cc_config_out_data(krb5_context context, krb5_init_creds_context ctx) {
  k5_json_release(ctx->cc_config_out);
  ctx->cc_config_out = ((void *)0);
  return k5_json_object_create(&ctx->cc_config_out);
}

c_fn static krb5_error_code read_cc_config_in_data(krb5_context context, krb5_init_creds_context ctx) {
  k5_json_value val;
  krb5_data config;
  char * encoded;
  krb5_error_code code;
  krb5_ccache in_ccache = k5_gic_opt_get_in_ccache(ctx->opt);
  k5_json_release(ctx->cc_config_in);
  ctx->cc_config_in = ((void *)0);
  if (in_ccache == ((void *)0))
    return 0;
  memset(&config, 0, (sizeof((config))));
  code = krb5_cc_get_config(context, in_ccache, ctx->request->server, "pa_config_data", &config);
  if (code)
    return code;
  encoded = k5memdup0(config.data, config.length, &code);
  krb5_free_data_contents(context, &config);
  if (encoded == ((void *)0))
    return 12;
  code = k5_json_decode(encoded, &val);
  free(encoded);
  if (code)
    return code;
  if (k5_json_get_tid(val) != 130) {
    k5_json_release(val);
    return 22;
  }
  ctx->cc_config_in = val;
  return 0;
}

c_fn static krb5_error_code save_cc_config_out_data(krb5_context context, krb5_ccache ccache, krb5_init_creds_context ctx) {
  krb5_data config;
  char * encoded;
  krb5_error_code code;
  if (ctx->cc_config_out == ((void *)0) || k5_json_object_count(ctx->cc_config_out) == 0)
    return 0;
  code = k5_json_encode(ctx->cc_config_out, &encoded);
  if (code)
    return code;
  config = string2data(encoded);
  code = krb5_cc_set_config(context, ccache, ctx->cred.server, "pa_config_data", &config);
  free(encoded);
  return code;
}

c_fn static krb5_error_code maybe_add_pac_request(krb5_context context, krb5_init_creds_context ctx) {
  krb5_error_code code;
  krb5_pa_pac_req pac_req;
  krb5_data * encoded;
  int val;
  val = k5_gic_opt_pac_request(ctx->opt);
  if (val == -1)
    return 0;
  pac_req.include_pac = val;
  code = encode_krb5_pa_pac_req(&pac_req, &encoded);
  if (code)
    return code;
  code = k5_add_pa_data_from_data(&ctx->request->padata, 128, encoded);
  krb5_free_data(context, encoded);
  return code;
}

c_fn static krb5_error_code init_creds_step_request(krb5_context context, krb5_init_creds_context ctx, krb5_data * out) {
  krb5_error_code code;
  krb5_preauthtype pa_type;
  krb5_data copy;
  struct errinfo save = { 0, ((void *)0) };
  uint32_t rcode = (ctx->err_reply == ((void *)0)) ? 0 : ctx->err_reply->error;
  if (ctx->loopcount >= 16) {
    code = (-1765328161L);
    goto cleanup;
  }
  code = k5_generate_nonce(context, &ctx->request->nonce);
  if (code != 0)
    goto cleanup;
  code = set_request_times(context, ctx);
  if (code != 0)
    goto cleanup;
  krb5_free_data(context, ctx->inner_request_body);
  ctx->inner_request_body = ((void *)0);
  code = encode_krb5_kdc_req_body(ctx->request, &ctx->inner_request_body);
  if (code)
    goto cleanup;
  read_cc_config_in_data(context, ctx);
  clear_cc_config_out_data(context, ctx);
  ctx->request->padata = ((void *)0);
  if (ctx->optimistic_padata != ((void *)0)) {
    do {
      if (context->trace_callback != ((void *)0))
        krb5int_trace(context, "Attempting optimistic preauth");
    } while (0);
    code = k5_preauth(context, ctx, ctx->optimistic_padata, 1, &ctx->request->padata, &ctx->selected_preauth_type);
    krb5_free_pa_data(context, ctx->optimistic_padata);
    ctx->optimistic_padata = ((void *)0);
    if (code) {
      krb5_clear_error_message(context);
      code = 0;
    }
  } else
    if (ctx->more_padata != ((void *)0)) {
      do {
        if (context->trace_callback != ((void *)0))
          krb5int_trace(context, "Continuing preauth mech {patype}", ctx->selected_preauth_type);
      } while (0);
      code = k5_preauth(context, ctx, ctx->more_padata, 1, &ctx->request->padata, &pa_type);
    } else
      if (rcode == 24) {
        code = (-1765328360L);
      } else
        if (rcode && rcode != 25) {
          do {
            if (context->trace_callback != ((void *)0))
              krb5int_trace(context, "Recovering from KDC error {int} using preauth mech {patype}", ctx->err_reply->error, (int)ctx->selected_preauth_type);
          } while (0);
          code = k5_preauth_tryagain(context, ctx, ctx->selected_preauth_type, ctx->err_reply, ctx->err_padata, &ctx->request->padata);
          if (code) {
            krb5_clear_error_message(context);
            code = ctx->err_reply->error + (-1765328384L);
          }
        }
  if (code == (-1765328252L))
    goto cleanup;
  if (code) {
    k5_save_ctx_error(context, code, &save);
    ctx->selected_preauth_type = 0;
  }
  if (ctx->request->padata == ((void *)0) && ctx->method_padata != ((void *)0)) {
    do {
      if (context->trace_callback != ((void *)0))
        krb5int_trace(context, "Preauthenticating using KDC method data");
    } while (0);
    code = k5_preauth(context, ctx, ctx->method_padata, 1, &ctx->request->padata, &ctx->selected_preauth_type);
    if (code) {
      if (save.code != 0)
        code = k5_restore_ctx_error(context, &save);
      goto cleanup;
    }
  }
  if (ctx->request->padata == ((void *)0))
    do {
      if (context->trace_callback != ((void *)0))
        krb5int_trace(context, "Sending unauthenticated request");
    } while (0);
  ctx->request_time = time(((void *)0));
  if (ctx->encoded_previous_request != ((void *)0)) {
    krb5_free_data(context, ctx->encoded_previous_request);
    ctx->encoded_previous_request = ((void *)0);
  }
  if (ctx->info_pa_permitted) {
    code = k5_add_empty_pa_data(&ctx->request->padata, 150);
    if (code)
      goto cleanup;
    code = k5_add_empty_pa_data(&ctx->request->padata, 149);
  }
  if (code)
    goto cleanup;
  if (ctx->subject_cert != ((void *)0)) {
    code = krb5int_copy_data_contents(context, ctx->subject_cert, &copy);
    if (code)
      goto cleanup;
    code = k5_add_pa_data_from_data(&ctx->request->padata, 130, &copy);
    krb5_free_data_contents(context, &copy);
    if (code)
      goto cleanup;
  }
  code = maybe_add_pac_request(context, ctx);
  if (code)
    goto cleanup;
  code = krb5int_fast_prep_req(context, ctx->fast_state, ctx->request, ctx->outer_request_body, encode_krb5_as_req, &ctx->encoded_previous_request);
  if (code != 0)
    goto cleanup;
  code = krb5int_copy_data_contents(context, ctx->encoded_previous_request, out);
  if (code != 0)
    goto cleanup;
  cleanup:
  krb5_free_pa_data(context, ctx->request->padata);
  ctx->request->padata = ((void *)0);
  k5_clear_error(&save);
  return code;
}

c_fn static krb5_error_code check_reply_enctype(krb5_init_creds_context ctx) {
  int i;
  for (i = 0; i < ctx->request->nktypes; i++) {
    if (ctx->request->ktype[i] == ctx->reply->enc_part.enctype)
      return 0;
  }
  return (-1765328147L);
}

c_fn static void note_req_timestamp(krb5_context context, krb5_init_creds_context ctx, krb5_timestamp kdc_time, krb5_int32 kdc_usec) {
  krb5_timestamp now;
  krb5_int32 usec;
  if (k5_time_with_offset(0, 0, &now, &usec) != 0)
    return;
  ctx->pa_offset = ts_delta(kdc_time, now);
  ctx->pa_offset_usec = kdc_usec - usec;
  ctx->pa_offset_state = (ctx->fast_state->armor_key != ((void *)0)) ? AUTH_OFFSET : UNAUTH_OFFSET;
}

c_fn static krb5_boolean is_referral(krb5_context context, krb5_error * err, krb5_principal client) {
  if (err->error != 68 && err->error != 6)
    return 0;
  if (err->client == ((void *)0))
    return 0;
  return !krb5_realm_compare(context, err->client, client);
}

c_fn static krb5_error_code accept_method_data(krb5_context context, krb5_init_creds_context ctx) {
  krb5_free_pa_data(context, ctx->method_padata);
  ctx->method_padata = ctx->err_padata;
  ctx->err_padata = ((void *)0);
  return sort_krb5_padata_sequence(context, &ctx->request->client->realm, ctx->method_padata);
}

c_fn static void get_expiry_times(krb5_enc_kdc_rep_part * enc_part2, krb5_timestamp * pw_exp, krb5_timestamp * acct_exp, krb5_boolean * is_last_req) {
  krb5_last_req_entry * * last_req;
  krb5_int32 lr_type;
  *pw_exp = 0;
  *acct_exp = 0;
  *is_last_req = 0;
  if (enc_part2->last_req) {
    for (last_req = enc_part2->last_req; *last_req; last_req++) {
      lr_type = (*last_req)->lr_type;
      if (lr_type == 6 || lr_type == (-6)) {
        *is_last_req = 1;
        *pw_exp = (*last_req)->value;
      } else
        if (lr_type == 7 || lr_type == (-7)) {
          *is_last_req = 1;
          *acct_exp = (*last_req)->value;
        }
    }
  }
  if (*is_last_req == 0)
    *pw_exp = enc_part2->key_exp;
}

c_fn static void warn_pw_expiry(krb5_context context, krb5_get_init_creds_opt * options, krb5_prompter_fct prompter, void * data, const char * in_tkt_service, krb5_kdc_rep * as_reply) {
  krb5_error_code ret;
  krb5_expire_callback_func expire_cb;
  void * expire_data;
  krb5_timestamp pw_exp;
  krb5_timestamp acct_exp;
  krb5_timestamp now;
  krb5_boolean is_last_req;
  uint32_t interval;
  char ts[256];
  char banner[1024];
  if (as_reply == ((void *)0) || as_reply->enc_part2 == ((void *)0))
    return;
  get_expiry_times(as_reply->enc_part2, &pw_exp, &acct_exp, &is_last_req);
  k5_gic_opt_get_expire_cb(options, &expire_cb, &expire_data);
  if (expire_cb != ((void *)0)) {
    (*expire_cb)(context, expire_data, pw_exp, acct_exp, is_last_req);
    return;
  }
  if (pw_exp == 0)
    return;
  if (in_tkt_service && strcmp(in_tkt_service, "kadmin/changepw") == 0)
    return;
  ret = krb5_timeofday(context, &now);
  if (ret != 0)
    return;
  interval = ts_interval(now, pw_exp);
  if (!is_last_req && (!interval || interval > 7 * 24 * 60 * 60))
    return;
  if (!prompter)
    return;
  ret = krb5_timestamp_to_string(pw_exp, ts, (sizeof((ts))));
  if (ret != 0)
    return;
  if (interval < 3600) {
    snprintf(banner, (sizeof((banner))), dcgettext("mit-krb5", "Warning: Your password will expire in less than one hour on %s", 5), ts);
  } else
    if (interval < 86400 * 2) {
      snprintf(banner, (sizeof((banner))), dcgettext("mit-krb5", "Warning: Your password will expire in %d hour%s on %s", 5), interval / 3600, interval < 7200 ? "" : "s", ts);
    } else {
      snprintf(banner, (sizeof((banner))), dcgettext("mit-krb5", "Warning: Your password will expire in %d days on %s", 5), interval / 86400, ts);
    }
  (*prompter)(context, data, 0, banner, 0, 0);
}

c_fn static void warn_deprecated(krb5_context context, krb5_init_creds_context ctx, krb5_enctype as_key_enctype) {
  krb5_enctype etype;
  char encbuf[128];
  char banner[256];
  if (ctx->prompter == ((void *)0))
    return;
  if (krb5int_c_deprecated_enctype(as_key_enctype))
    etype = as_key_enctype;
  else
    if (krb5int_c_deprecated_enctype(ctx->cred.keyblock.enctype))
      etype = ctx->cred.keyblock.enctype;
    else
      return;
  if (krb5_enctype_to_name(etype, 0, encbuf, (sizeof((encbuf)))) != 0)
    return;
  snprintf(banner, (sizeof((banner))), dcgettext("mit-krb5", "Warning: encryption type %s used for authentication is deprecated and will be disabled", 5), encbuf);
  (*ctx->prompter)(context, ctx->prompter_data, ((void *)0), banner, 0, ((void *)0));
}

c_fn static krb5_error_code write_out_ccache(krb5_context context, krb5_init_creds_context ctx, krb5_boolean fast_avail) {
  krb5_error_code ret;
  krb5_ccache out_ccache = k5_gic_opt_get_out_ccache(ctx->opt);
  krb5_ccache mcc = ((void *)0);
  krb5_data yes = string2data("yes");
  if (out_ccache == ((void *)0))
    return 0;
  ret = krb5_cc_new_unique(context, "MEMORY", ((void *)0), &mcc);
  if (ret)
    goto cleanup;
  ret = krb5_cc_initialize(context, mcc, ctx->cred.client);
  if (ret)
    goto cleanup;
  if (fast_avail) {
    ret = krb5_cc_set_config(context, mcc, ctx->cred.server, "fast_avail", &yes);
    if (ret)
      goto cleanup;
  }
  ret = save_selected_preauth_type(context, mcc, ctx);
  if (ret)
    goto cleanup;
  ret = save_cc_config_out_data(context, mcc, ctx);
  if (ret)
    goto cleanup;
  ret = k5_cc_store_primary_cred(context, mcc, &ctx->cred);
  if (ret)
    goto cleanup;
  ret = krb5_cc_move(context, mcc, out_ccache);
  if (ret)
    goto cleanup;
  mcc = ((void *)0);
  cleanup:
  if (mcc != ((void *)0))
    krb5_cc_destroy(context, mcc);
  return ret;
}

c_fn static krb5_error_code init_creds_step_reply(krb5_context context, krb5_init_creds_context ctx, krb5_data * in) {
  krb5_error_code code;
  krb5_pa_data * * kdc_padata = ((void *)0);
  krb5_preauthtype kdc_pa_type;
  krb5_boolean retry = 0;
  int canon_flag = 0;
  uint32_t reply_code;
  krb5_keyblock * strengthen_key = ((void *)0);
  krb5_keyblock encrypting_key;
  krb5_boolean fast_avail;
  encrypting_key.length = 0;
  encrypting_key.contents = ((void *)0);
  code = init_creds_validate_reply(context, ctx, in);
  if (code != 0)
    goto cleanup;
  canon_flag = ((ctx->request->kdc_options & 65536) != 0) || ctx->request->client->type == 10;
  if (ctx->err_reply != ((void *)0)) {
    krb5_free_pa_data(context, ctx->more_padata);
    krb5_free_pa_data(context, ctx->err_padata);
    ctx->more_padata = ctx->err_padata = ((void *)0);
    code = krb5int_fast_process_error(context, ctx->fast_state, &ctx->err_reply, &ctx->err_padata, &retry);
    if (code != 0)
      goto cleanup;
    reply_code = ctx->err_reply->error;
    if (!ctx->restarted && k5_upgrade_to_fast_p(context, ctx->fast_state, ctx->err_padata)) {
      do {
        if (context->trace_callback != ((void *)0))
          krb5int_trace(context, "Upgrading to FAST due to presence of PA_FX_FAST in reply");
      } while (0);
      ctx->restarted = 1;
      code = restart_init_creds_loop(context, ctx, 1);
    } else
      if (!ctx->restarted && reply_code == 24 && ctx->selected_preauth_type == 0) {
        ctx->info_pa_permitted = 0;
        ctx->restarted = 1;
        code = restart_init_creds_loop(context, ctx, 0);
      } else
        if (reply_code == 90) {
          ctx->restarted = 0;
          code = restart_init_creds_loop(context, ctx, 0);
        } else
          if (ctx->identify_realm && (reply_code == 25 || reply_code == 23)) {
            ctx->complete = 1;
            goto cleanup;
          } else
            if (reply_code == 25 && retry) {
              note_req_timestamp(context, ctx, ctx->err_reply->stime, ctx->err_reply->susec);
              code = accept_method_data(context, ctx);
            } else
              if (reply_code == 24 && retry) {
                note_req_timestamp(context, ctx, ctx->err_reply->stime, ctx->err_reply->susec);
                code = k5_preauth_note_failed(ctx, ctx->selected_preauth_type);
                if (code)
                  goto cleanup;
                ctx->selected_preauth_type = 0;
                if (ctx->err_padata != ((void *)0))
                  code = accept_method_data(context, ctx);
              } else
                if (reply_code == 91 && retry) {
                  ctx->more_padata = ctx->err_padata;
                  ctx->err_padata = ((void *)0);
                } else
                  if (canon_flag && is_referral(context, ctx->err_reply, ctx->request->client)) {
                    do {
                      if (context->trace_callback != ((void *)0))
                        krb5int_trace(context, "Following referral to realm {data}", &ctx->err_reply->client->realm);
                    } while (0);
                    krb5_free_data_contents(context, &ctx->request->client->realm);
                    code = krb5int_copy_data_contents(context, &ctx->err_reply->client->realm, &ctx->request->client->realm);
                    if (code != 0)
                      goto cleanup;
                    ctx->restarted = 0;
                    ctx->info_pa_permitted = 1;
                    code = restart_init_creds_loop(context, ctx, 0);
                  } else {
                    if (retry && ctx->selected_preauth_type != 0) {
                      code = 0;
                    } else {
                      code = (krb5_error_code)reply_code + (-1765328384L);
                    }
                  }
    goto cleanup;
  }
  ((void)(sizeof((__assert_single_arg(ctx->reply != ((void *)0))))), __c_stmt_expr({ if (ctx->reply != ((void *)0)) { } else __assert_fail("ctx->reply != NULL", "get_in_tkt.c", 1864, __PRETTY_FUNCTION__); }));
  code = check_reply_enctype(ctx);
  if (code != 0)
    goto cleanup;
  code = krb5int_fast_process_response(context, ctx->fast_state, ctx->reply, &strengthen_key);
  if (code != 0)
    goto cleanup;
  if (ctx->identify_realm) {
    ctx->complete = 1;
    goto cleanup;
  }
  code = sort_krb5_padata_sequence(context, &ctx->request->client->realm, ctx->reply->padata);
  if (code != 0)
    goto cleanup;
  ctx->etype = ctx->reply->enc_part.enctype;
  ctx->allowed_preauth_type = 0;
  code = k5_preauth(context, ctx, ctx->reply->padata, 0, &kdc_padata, &kdc_pa_type);
  if (code != 0)
    goto cleanup;
  if (ctx->default_salt) {
    code = krb5_principal2salt(context, ctx->reply->client, &ctx->salt);
    do {
      if (context->trace_callback != ((void *)0))
        krb5int_trace(context, "Salt derived from principal: {data}", &ctx->salt);
    } while (0);
    if (code != 0)
      goto cleanup;
  }
  code = decrypt_as_reply(context, ctx, strengthen_key, &encrypting_key);
  if (code)
    goto cleanup;
  do {
    if (context->trace_callback != ((void *)0))
      krb5int_trace(context, "Decrypted AS reply; session key is: {keyblock}", ctx->reply->enc_part2->session);
  } while (0);
  code = krb5int_fast_verify_nego(context, ctx->fast_state, ctx->reply, ctx->encoded_previous_request, &encrypting_key, &fast_avail);
  if (code)
    goto cleanup;
  code = verify_as_reply(context, ctx->request_time, ctx->request, ctx->reply);
  if (code != 0)
    goto cleanup;
  code = verify_anonymous(context, ctx->request, ctx->reply, &ctx->as_key);
  if (code)
    goto cleanup;
  code = stash_as_reply(context, ctx->reply, &ctx->cred, ((void *)0));
  if (code != 0)
    goto cleanup;
  code = write_out_ccache(context, ctx, fast_avail);
  if (code)
    krb5_prepend_error_message(context, code, dcgettext("mit-krb5", "Failed to store credentials", 5));
  k5_preauth_request_context_fini(context, ctx);
  ctx->complete = 1;
  warn_pw_expiry(context, ctx->opt, ctx->prompter, ctx->prompter_data, ctx->in_tkt_service, ctx->reply);
  warn_deprecated(context, ctx, encrypting_key.enctype);
  cleanup:
  krb5_free_pa_data(context, kdc_padata);
  krb5_free_keyblock(context, strengthen_key);
  krb5_free_keyblock_contents(context, &encrypting_key);
  return code;
}

c_fn krb5_error_code krb5_init_creds_step(krb5_context context, krb5_init_creds_context ctx, krb5_data * in, krb5_data * out, krb5_data * realm, unsigned int * flags) {
  krb5_error_code code;
  krb5_error_code code2;
  *flags = 0;
  out->data = ((void *)0);
  out->length = 0;
  realm->data = ((void *)0);
  realm->length = 0;
  if (ctx->complete)
    return 22;
  code = k5_preauth_check_context(context, ctx);
  if (code)
    return code;
  if (ctx->auto_armor_ctx != ((void *)0)) {
    code = krb5_init_creds_step(context, ctx->auto_armor_ctx, in, out, realm, flags);
    if (code || (*flags & 1))
      return code;
    krb5_init_creds_free(context, ctx->auto_armor_ctx);
    ctx->auto_armor_ctx = ((void *)0);
    code = restart_init_creds_loop(context, ctx, 1);
    if (code)
      return code;
  } else
    if (in->length != 0) {
      code = init_creds_step_reply(context, ctx, in);
      if (code == (-1765328332L)) {
        code2 = krb5int_copy_data_contents(context, ctx->encoded_previous_request, out);
        if (code2 != 0) {
          code = code2;
          goto cleanup;
        }
        goto copy_realm;
      }
      if (code != 0 || ctx->complete)
        goto cleanup;
    } else {
      code = restart_init_creds_loop(context, ctx, 0);
      if (code)
        goto cleanup;
    }
  code = init_creds_step_request(context, ctx, out);
  if (code != 0)
    goto cleanup;
  ctx->loopcount++;
  copy_realm:
  ((void)(sizeof((__assert_single_arg(ctx->request->server != ((void *)0))))), __c_stmt_expr({ if (ctx->request->server != ((void *)0)) { } else __assert_fail("ctx->request->server != NULL", "get_in_tkt.c", 2032, __PRETTY_FUNCTION__); }));
  code2 = krb5int_copy_data_contents(context, &ctx->request->server->realm, realm);
  if (code2 != 0) {
    code = code2;
    goto cleanup;
  }
  cleanup:
  if (code == (-1765328378L)) {
    char * client_name;
    code2 = krb5_unparse_name(context, ctx->request->client, &client_name);
    if (code2 == 0) {
      krb5_set_error_message(context, code, dcgettext("mit-krb5", "Client '%s' not found in Kerberos database", 5), client_name);
      krb5_free_unparsed_name(context, client_name);
    }
  }
  *flags = ctx->complete ? 0 : 1;
  return code;
}

c_fn static krb5_error_code try_init_creds(krb5_context context, krb5_creds * creds, krb5_principal client, krb5_prompter_fct prompter, void * prompter_data, krb5_deltat start_time, const char * in_tkt_service, krb5_get_init_creds_opt * options, get_as_key_fn gak_fct, void * gak_data, krb5_boolean use_primary, struct kdclist * kdcs, krb5_kdc_rep * * as_reply) {
  krb5_error_code code;
  krb5_init_creds_context ctx = ((void *)0);
  code = krb5_init_creds_init(context, client, prompter, prompter_data, start_time, options, &ctx);
  if (code != 0)
    goto cleanup;
  ctx->gak_fct = gak_fct;
  ctx->gak_data = gak_data;
  if (in_tkt_service) {
    code = krb5_init_creds_set_service(context, ctx, in_tkt_service);
    if (code != 0)
      goto cleanup;
  }
  code = k5_init_creds_get(context, ctx, use_primary, kdcs);
  if (code != 0)
    goto cleanup;
  code = krb5_init_creds_get_creds(context, ctx, creds);
  if (code != 0)
    goto cleanup;
  if (as_reply != ((void *)0)) {
    *as_reply = ctx->reply;
    ctx->reply = ((void *)0);
  }
  cleanup:
  krb5_init_creds_free(context, ctx);
  return code;
}

c_fn krb5_error_code k5_get_init_creds(krb5_context context, krb5_creds * creds, krb5_principal client, krb5_prompter_fct prompter, void * prompter_data, krb5_deltat start_time, const char * in_tkt_service, krb5_get_init_creds_opt * options, get_as_key_fn gak_fct, void * gak_data, krb5_kdc_rep * * as_reply) {
  krb5_error_code ret;
  struct kdclist * kdcs = ((void *)0);
  struct errinfo errsave = { 0, ((void *)0) };
  ret = k5_kdclist_create(&kdcs);
  if (ret)
    goto cleanup;
  ret = try_init_creds(context, creds, client, prompter, prompter_data, start_time, in_tkt_service, options, gak_fct, gak_data, 0, kdcs, as_reply);
  if (!ret)
    goto cleanup;
  if (ret == (-1765328228L) || ret == (-1765328164L) || ret == (-1765328252L) || ret == (-1765328254L))
    goto cleanup;
  if (k5_kdclist_any_replicas(context, kdcs)) {
    k5_save_ctx_error(context, ret, &errsave);
    do {
      if (context->trace_callback != ((void *)0))
        krb5int_trace(context, "Retrying AS request with primary KDC");
    } while (0);
    ret = try_init_creds(context, creds, client, prompter, prompter_data, start_time, in_tkt_service, options, gak_fct, gak_data, 1, ((void *)0), as_reply);
    if (ret == (-1765328228L) || ret == (-1765328164L) || ret == (-1765328230L)) {
      ret = k5_restore_ctx_error(context, &errsave);
    }
  }
  cleanup:
  k5_kdclist_free(kdcs);
  k5_clear_error(&errsave);
  return ret;
}

c_fn krb5_error_code k5_identify_realm(krb5_context context, krb5_principal client, const krb5_data * subject_cert, krb5_principal * client_out) {
  krb5_error_code ret;
  krb5_get_init_creds_opt * opts = ((void *)0);
  krb5_init_creds_context ctx = ((void *)0);
  *client_out = ((void *)0);
  ret = krb5_get_init_creds_opt_alloc(context, &opts);
  if (ret)
    goto cleanup;
  krb5_get_init_creds_opt_set_tkt_life(opts, 15);
  krb5_get_init_creds_opt_set_renew_life(opts, 0);
  krb5_get_init_creds_opt_set_forwardable(opts, 0);
  krb5_get_init_creds_opt_set_proxiable(opts, 0);
  krb5_get_init_creds_opt_set_canonicalize(opts, 1);
  ret = krb5_init_creds_init(context, client, ((void *)0), ((void *)0), 0, opts, &ctx);
  if (ret)
    goto cleanup;
  ctx->identify_realm = 1;
  ctx->subject_cert = subject_cert;
  ret = k5_init_creds_get(context, ctx, 0, ((void *)0));
  if (ret)
    goto cleanup;
  do {
    if (context->trace_callback != ((void *)0))
      krb5int_trace(context, "Identified realm of client principal as {data}", &ctx->request->client->realm);
  } while (0);
  ret = krb5_copy_principal(context, ctx->request->client, client_out);
  cleanup:
  krb5_get_init_creds_opt_free(context, opts);
  krb5_init_creds_free(context, ctx);
  return ret;
}

c_fn krb5_error_code k5_populate_gic_opt(krb5_context context, krb5_get_init_creds_opt * * out, krb5_flags options, krb5_address *const * addrs, krb5_enctype * ktypes, krb5_preauthtype * pre_auth_types, krb5_creds * creds) {
  int i;
  krb5_timestamp starttime;
  krb5_deltat lifetime;
  krb5_get_init_creds_opt * opt;
  krb5_error_code retval;
  *out = ((void *)0);
  retval = krb5_get_init_creds_opt_alloc(context, &opt);
  if (retval)
    return (retval);
  if (addrs)
    krb5_get_init_creds_opt_set_address_list(opt, (krb5_address * *)addrs);
  if (ktypes) {
    i = k5_count_etypes(ktypes);
    if (i)
      krb5_get_init_creds_opt_set_etype_list(opt, ktypes, i);
  }
  if (pre_auth_types) {
    for (i = 0; pre_auth_types[i]; i++)
      ;
    if (i)
      krb5_get_init_creds_opt_set_preauth_list(opt, pre_auth_types, i);
  }
  if (options & 1073741824)
    krb5_get_init_creds_opt_set_forwardable(opt, 1);
  else
    krb5_get_init_creds_opt_set_forwardable(opt, 0);
  if (options & 268435456)
    krb5_get_init_creds_opt_set_proxiable(opt, 1);
  else
    krb5_get_init_creds_opt_set_proxiable(opt, 0);
  if (creds && creds->times.endtime) {
    retval = krb5_timeofday(context, &starttime);
    if (retval)
      goto cleanup;
    if (creds->times.starttime)
      starttime = creds->times.starttime;
    lifetime = ts_delta(creds->times.endtime, starttime);
    krb5_get_init_creds_opt_set_tkt_life(opt, lifetime);
  }
  *out = opt;
  return 0;
  cleanup:
  krb5_get_init_creds_opt_free(context, opt);
  return retval;
}

c_tu_end sourceTU

end Krb5.LibKrb5Krb.GetInTkt
