import C99.DSL

set_option maxRecDepth 2000000
set_option maxHeartbeats 0

namespace Krb5.LibKrb5Krb.PreauthSam2

open C99

c_tu_begin sourceTU "src/lib/krb5/krb/preauth_sam2.c"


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

c_proto krb5_error_code krb5_c_encrypt(krb5_context context, const krb5_keyblock * key, krb5_keyusage usage, const krb5_data * cipher_state, const krb5_data * input, krb5_enc_data * output);

c_proto krb5_error_code krb5_c_encrypt_length(krb5_context context, krb5_enctype enctype, size_t inputlen, size_t * length);

c_proto krb5_error_code krb5_c_string_to_key(krb5_context context, krb5_enctype enctype, const krb5_data * string, const krb5_data * salt, krb5_keyblock * key);

c_proto krb5_error_code krb5_c_verify_checksum(krb5_context context, const krb5_keyblock * key, krb5_keyusage usage, const krb5_data * data, const krb5_checksum * cksum, krb5_boolean * valid);

c_proto krb5_boolean krb5_c_valid_enctype(krb5_enctype ktype);

c_proto krb5_boolean krb5_c_is_keyed_cksum(krb5_cksumtype ctype);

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

c_proto krb5_error_code krb5_principal2salt(krb5_context context, krb5_const_principal pr, krb5_data * ret);

c_proto void krb5_free_keyblock_contents(krb5_context context, krb5_keyblock * key);

c_proto void krb5_free_data(krb5_context context, krb5_data * val);

c_proto void krb5_free_data_contents(krb5_context context, krb5_data * val);

c_struct _krb5_prompt {
  char * prompt;
  int hidden;
  krb5_data * reply;
};

c_typedef struct _krb5_prompt krb5_prompt;

c_typedef krb5_error_code (*krb5_prompter_fct)(krb5_context, void *, const char *, const char *, int, krb5_prompt *);

c_fwd struct krb5_responder_context_st;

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

c_fwd struct _krb5_init_creds_context;

c_typedef struct _krb5_init_creds_context * krb5_init_creds_context;

c_typedef krb5_int32 krb5_prompt_type;

c_struct _krb5_trace_info {
  const char * message;
};

c_typedef struct _krb5_trace_info krb5_trace_info;

c_typedef void (*krb5_trace_callback)(krb5_context, const krb5_trace_info *, void *);

c_typedef krb5_error_code (*krb5_pre_send_fn)(krb5_context, void *, const krb5_data *, const krb5_data *, krb5_data * *, krb5_data * *);

c_typedef krb5_error_code (*krb5_post_recv_fn)(krb5_context, void *, krb5_error_code, const krb5_data *, const krb5_data *, const krb5_data *, krb5_data * *);

c_fwd struct krb5_plugin_vtable_st;

c_typedef struct krb5_plugin_vtable_st * krb5_plugin_vtable;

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

c_struct _krb5_sam_challenge_2 {
  krb5_data sam_challenge_2_body;
  krb5_checksum * * sam_cksum;
};

c_typedef struct _krb5_sam_challenge_2 krb5_sam_challenge_2;

c_struct _krb5_sam_challenge_2_body {
  krb5_magic magic;
  krb5_int32 sam_type;
  krb5_flags sam_flags;
  krb5_data sam_type_name;
  krb5_data sam_track_id;
  krb5_data sam_challenge_label;
  krb5_data sam_challenge;
  krb5_data sam_response_prompt;
  krb5_data sam_pk_for_sad;
  krb5_int32 sam_nonce;
  krb5_enctype sam_etype;
};

c_typedef struct _krb5_sam_challenge_2_body krb5_sam_challenge_2_body;

c_struct _krb5_sam_response_2 {
  krb5_magic magic;
  krb5_int32 sam_type;
  krb5_flags sam_flags;
  krb5_data sam_track_id;
  krb5_enc_data sam_enc_nonce_or_sad;
  krb5_int32 sam_nonce;
};

c_typedef struct _krb5_sam_response_2 krb5_sam_response_2;

c_struct _krb5_enc_sam_response_enc_2 {
  krb5_magic magic;
  krb5_int32 sam_nonce;
  krb5_data sam_sad;
};

c_typedef struct _krb5_enc_sam_response_enc_2 krb5_enc_sam_response_enc_2;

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

c_proto void krb5_free_sam_challenge_2(krb5_context arg0, krb5_sam_challenge_2 * arg1);

c_proto void krb5_free_sam_challenge_2_body(krb5_context arg0, krb5_sam_challenge_2_body * arg1);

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

c_proto krb5_error_code encode_krb5_enc_sam_response_enc_2(const krb5_enc_sam_response_enc_2 * arg0, krb5_data * * arg1);

c_proto krb5_error_code encode_krb5_sam_response_2(const krb5_sam_response_2 * arg0, krb5_data * * arg1);

c_proto krb5_error_code decode_krb5_sam_challenge_2(const krb5_data * arg0, krb5_sam_challenge_2 * * arg1);

c_proto krb5_error_code decode_krb5_sam_challenge_2_body(const krb5_data * arg0, krb5_sam_challenge_2_body * * arg1);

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

c_fwd struct krb5_clpreauth_rock_st;

c_typedef struct krb5_clpreauth_rock_st * krb5_clpreauth_rock;

c_fwd struct krb5_clpreauth_moddata_st;

c_typedef struct krb5_clpreauth_moddata_st * krb5_clpreauth_moddata;

c_fwd struct krb5_clpreauth_modreq_st;

c_typedef struct krb5_clpreauth_modreq_st * krb5_clpreauth_modreq;

c_struct krb5_clpreauth_callbacks_st {
  int vers;
  krb5_enctype (*get_etype)(krb5_context, krb5_clpreauth_rock);
  krb5_keyblock * (*fast_armor)(krb5_context, krb5_clpreauth_rock);
  krb5_error_code (*get_as_key)(krb5_context, krb5_clpreauth_rock, krb5_keyblock * *);
  krb5_error_code (*set_as_key)(krb5_context, krb5_clpreauth_rock, const krb5_keyblock *);
  krb5_error_code (*get_preauth_time)(krb5_context, krb5_clpreauth_rock, krb5_boolean, krb5_timestamp *, krb5_int32 *);
  krb5_error_code (*ask_responder_question)(krb5_context, krb5_clpreauth_rock, const char *, const char *);
  const char * (*get_responder_answer)(krb5_context, krb5_clpreauth_rock, const char *);
  void (*need_as_key)(krb5_context, krb5_clpreauth_rock);
  const char * (*get_cc_config)(krb5_context, krb5_clpreauth_rock, const char *);
  krb5_error_code (*set_cc_config)(krb5_context, krb5_clpreauth_rock, const char *, const char *);
  void (*disable_fallback)(krb5_context, krb5_clpreauth_rock);
};

c_typedef struct krb5_clpreauth_callbacks_st * krb5_clpreauth_callbacks;

c_typedef krb5_error_code (*krb5_clpreauth_init_fn)(krb5_context, krb5_clpreauth_moddata *);

c_typedef void (*krb5_clpreauth_fini_fn)(krb5_context, krb5_clpreauth_moddata);

c_typedef int (*krb5_clpreauth_get_flags_fn)(krb5_context, krb5_preauthtype);

c_typedef void (*krb5_clpreauth_request_init_fn)(krb5_context, krb5_clpreauth_moddata, krb5_clpreauth_modreq *);

c_typedef void (*krb5_clpreauth_request_fini_fn)(krb5_context, krb5_clpreauth_moddata, krb5_clpreauth_modreq);

c_typedef krb5_error_code (*krb5_clpreauth_prep_questions_fn)(krb5_context, krb5_clpreauth_moddata, krb5_clpreauth_modreq, krb5_get_init_creds_opt *, krb5_clpreauth_callbacks, krb5_clpreauth_rock, krb5_kdc_req *, krb5_data *, krb5_data *, krb5_pa_data *);

c_typedef krb5_error_code (*krb5_clpreauth_process_fn)(krb5_context, krb5_clpreauth_moddata, krb5_clpreauth_modreq, krb5_get_init_creds_opt *, krb5_clpreauth_callbacks, krb5_clpreauth_rock, krb5_kdc_req *, krb5_data *, krb5_data *, krb5_pa_data *, krb5_prompter_fct, void *, krb5_pa_data * * *);

c_typedef krb5_error_code (*krb5_clpreauth_tryagain_fn)(krb5_context, krb5_clpreauth_moddata, krb5_clpreauth_modreq, krb5_get_init_creds_opt *, krb5_clpreauth_callbacks, krb5_clpreauth_rock, krb5_kdc_req *, krb5_data *, krb5_data *, krb5_preauthtype, krb5_error *, krb5_pa_data * *, krb5_prompter_fct, void *, krb5_pa_data * * *);

c_typedef krb5_error_code (*krb5_clpreauth_supply_gic_opts_fn)(krb5_context, krb5_clpreauth_moddata, krb5_get_init_creds_opt *, const char *, const char *);

c_struct krb5_clpreauth_vtable_st {
  const char * name;
  krb5_preauthtype * pa_type_list;
  krb5_enctype * enctype_list;
  krb5_clpreauth_init_fn init;
  krb5_clpreauth_fini_fn fini;
  krb5_clpreauth_get_flags_fn flags;
  krb5_clpreauth_request_init_fn request_init;
  krb5_clpreauth_request_fini_fn request_fini;
  krb5_clpreauth_process_fn process;
  krb5_clpreauth_tryagain_fn tryagain;
  krb5_clpreauth_supply_gic_opts_fn gic_opts;
  krb5_clpreauth_prep_questions_fn prep_questions;
};

c_typedef struct krb5_clpreauth_vtable_st * krb5_clpreauth_vtable;

c_fwd struct krb5int_fast_request_state;

c_fwd struct k5_response_items_st;

c_typedef struct k5_response_items_st k5_response_items;

c_typedef krb5_error_code (*get_as_key_fn)(krb5_context, krb5_principal, krb5_enctype, krb5_prompter_fct, void *, krb5_data *, krb5_data *, krb5_keyblock *, void *, k5_response_items *);

c_proto krb5_error_code clpreauth_sam2_initvt(krb5_context context, int maj_ver, int min_ver, krb5_plugin_vtable vtable);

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

c_proto void k5_set_prompt_types(krb5_context arg0, krb5_prompt_type * arg1);

c_fwd struct k5_json_object_st;

c_typedef struct k5_json_object_st * k5_json_object;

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

c_fn static char * sam_challenge_banner(krb5_int32 sam_type) {
  char * label;
  switch (sam_type) {
  case 1:
    label = dcgettext("mit-krb5", "Challenge for Enigma Logic mechanism", 5);
  break;
  case 2:
  case 8:
    label = dcgettext("mit-krb5", "Challenge for Digital Pathways mechanism", 5);
  break;
  case 6:
  case 7:
    label = dcgettext("mit-krb5", "Challenge for Activcard mechanism", 5);
  break;
  case 3:
    label = dcgettext("mit-krb5", "Challenge for Enhanced S/Key mechanism", 5);
  break;
  case 4:
    label = dcgettext("mit-krb5", "Challenge for Traditional S/Key mechanism", 5);
  break;
  case 5:
    label = dcgettext("mit-krb5", "Challenge for Security Dynamics mechanism", 5);
  break;
  case (128 + 1):
    label = dcgettext("mit-krb5", "Challenge for Security Dynamics mechanism", 5);
  break;
  default:
    label = dcgettext("mit-krb5", "Challenge from authentication server", 5);
  break;
  }
  return (label);
}

c_fn static krb5_error_code sam2_process(krb5_context context, krb5_clpreauth_moddata moddata, krb5_clpreauth_modreq modreq, krb5_get_init_creds_opt * opt, krb5_clpreauth_callbacks cb, krb5_clpreauth_rock rock, krb5_kdc_req * request, krb5_data * encoded_request_body, krb5_data * encoded_previous_request, krb5_pa_data * padata, krb5_prompter_fct prompter, void * prompter_data, krb5_pa_data * * * out_padata) {
  krb5_init_creds_context ctx = (krb5_init_creds_context)rock;
  krb5_error_code retval;
  krb5_sam_challenge_2 * sc2 = ((void *)0);
  krb5_sam_challenge_2_body * sc2b = ((void *)0);
  krb5_data tmp_data;
  krb5_data response_data;
  char name[100];
  char banner[100];
  char prompt[100];
  char response[100];
  krb5_prompt kprompt;
  krb5_prompt_type prompt_type;
  krb5_data defsalt;
  krb5_data * salt;
  krb5_checksum * * cksum;
  krb5_data * scratch = ((void *)0);
  krb5_boolean valid_cksum = 0;
  krb5_enc_sam_response_enc_2 enc_sam_response_enc_2;
  krb5_sam_response_2 sr2;
  size_t ciph_len;
  krb5_pa_data * * sam_padata;
  if (prompter == ((void *)0))
    return (-1765328254L);
  tmp_data.length = padata->length;
  tmp_data.data = (char *)padata->contents;
  if ((retval = decode_krb5_sam_challenge_2(&tmp_data, &sc2)))
    return (retval);
  retval = decode_krb5_sam_challenge_2_body(&sc2->sam_challenge_2_body, &sc2b);
  if (retval) {
    krb5_free_sam_challenge_2(context, sc2);
    return (retval);
  }
  if (!sc2->sam_cksum || !*sc2->sam_cksum) {
    krb5_free_sam_challenge_2(context, sc2);
    krb5_free_sam_challenge_2_body(context, sc2b);
    return ((-1765328157L));
  }
  if (sc2b->sam_flags & 536870912) {
    krb5_free_sam_challenge_2(context, sc2);
    krb5_free_sam_challenge_2_body(context, sc2b);
    return ((-1765328159L));
  }
  if (!krb5_c_valid_enctype(sc2b->sam_etype)) {
    krb5_free_sam_challenge_2(context, sc2);
    krb5_free_sam_challenge_2_body(context, sc2b);
    return ((-1765328158L));
  }
  if (!(sc2b->sam_flags & 2147483648U)) {
    salt = ctx->default_salt ? ((void *)0) : &ctx->salt;
    retval = ctx->gak_fct(context, request->client, sc2b->sam_etype, prompter, prompter_data, salt, &ctx->s2kparams, &ctx->as_key, ctx->gak_data, ctx->rctx.items);
    if (retval) {
      krb5_free_sam_challenge_2(context, sc2);
      krb5_free_sam_challenge_2_body(context, sc2b);
      return (retval);
    }
  }
  snprintf(name, (sizeof((name))), "%.*s", (int)((sc2b->sam_type_name.length) ? ((((sc2b->sam_type_name.length) <= ((sizeof((name))) - 1)) ? (sc2b->sam_type_name.length) : strlen(dcgettext("mit-krb5", "SAM Authentication", 5)))) : strlen(dcgettext("mit-krb5", "SAM Authentication", 5))), (sc2b->sam_type_name.length) ? ((((sc2b->sam_type_name.length) <= ((sizeof((name))) - 1)) ? (sc2b->sam_type_name.data) : (dcgettext("mit-krb5", "SAM Authentication", 5)))) : (dcgettext("mit-krb5", "SAM Authentication", 5)));
  snprintf(banner, (sizeof((banner))), "%.*s", (int)((sc2b->sam_challenge_label.length) ? ((((sc2b->sam_challenge_label.length) <= ((sizeof((banner))) - 1)) ? (sc2b->sam_challenge_label.length) : strlen(sam_challenge_banner(sc2b->sam_type)))) : strlen(sam_challenge_banner(sc2b->sam_type))), (sc2b->sam_challenge_label.length) ? ((((sc2b->sam_challenge_label.length) <= ((sizeof((banner))) - 1)) ? (sc2b->sam_challenge_label.data) : (sam_challenge_banner(sc2b->sam_type)))) : (sam_challenge_banner(sc2b->sam_type)));
  snprintf(prompt, (sizeof((prompt))), "%s%.*s%s%.*s", sc2b->sam_challenge.length ? "Challenge is [" : "", (int)((sc2b->sam_challenge.length) ? ((((sc2b->sam_challenge.length) <= (20)) ? (sc2b->sam_challenge.length) : strlen(""))) : strlen("")), (sc2b->sam_challenge.length) ? ((((sc2b->sam_challenge.length) <= (20)) ? (sc2b->sam_challenge.data) : (""))) : (""), sc2b->sam_challenge.length ? "], " : "", (int)((sc2b->sam_response_prompt.length) ? ((((sc2b->sam_response_prompt.length) <= (55)) ? (sc2b->sam_response_prompt.length) : strlen("passcode"))) : strlen("passcode")), (sc2b->sam_response_prompt.length) ? ((((sc2b->sam_response_prompt.length) <= (55)) ? (sc2b->sam_response_prompt.data) : ("passcode"))) : ("passcode"));
  response_data.data = response;
  response_data.length = (sizeof((response)));
  kprompt.prompt = prompt;
  kprompt.hidden = 1;
  kprompt.reply = &response_data;
  prompt_type = 4;
  k5_set_prompt_types(context, &prompt_type);
  if ((retval = ((*prompter)(context, prompter_data, name, banner, 1, &kprompt)))) {
    krb5_free_sam_challenge_2(context, sc2);
    krb5_free_sam_challenge_2_body(context, sc2b);
    k5_set_prompt_types(context, ((void *)0));
    return (retval);
  }
  k5_set_prompt_types(context, ((void *)0));
  if (ctx->default_salt) {
    if ((retval = krb5_principal2salt(context, request->client, &defsalt))) {
      krb5_free_sam_challenge_2(context, sc2);
      krb5_free_sam_challenge_2_body(context, sc2b);
      return (retval);
    }
    salt = &defsalt;
  } else {
    salt = &ctx->salt;
    defsalt.length = 0;
  }
  if (!(sc2b->sam_flags & 2147483648U)) {
    if (defsalt.length)
      free(defsalt.data);
    if (!(sc2b->sam_flags & 1073741824)) {
      krb5_free_sam_challenge_2(context, sc2);
      krb5_free_sam_challenge_2_body(context, sc2b);
      return ((-1765328159L));
    }
  } else {
    if (ctx->as_key.length) {
      krb5_free_keyblock_contents(context, &ctx->as_key);
      ctx->as_key.length = 0;
    }
    retval = krb5_c_string_to_key(context, sc2b->sam_etype, &response_data, salt, &ctx->as_key);
    if (defsalt.length)
      free(defsalt.data);
    if (retval) {
      krb5_free_sam_challenge_2(context, sc2);
      krb5_free_sam_challenge_2_body(context, sc2b);
      return (retval);
    }
  }
  cksum = sc2->sam_cksum;
  for (; *cksum; cksum++) {
    if (!krb5_c_is_keyed_cksum((*cksum)->checksum_type))
      continue;
    retval = krb5_c_verify_checksum(context, &ctx->as_key, 25, &sc2->sam_challenge_2_body, *cksum, &valid_cksum);
    if (retval) {
      krb5_free_data(context, scratch);
      krb5_free_sam_challenge_2(context, sc2);
      krb5_free_sam_challenge_2_body(context, sc2b);
      return (retval);
    }
    if (valid_cksum)
      break;
  }
  if (!valid_cksum) {
    krb5_free_sam_challenge_2(context, sc2);
    krb5_free_sam_challenge_2_body(context, sc2b);
    return ((-1765328353L));
  }
  enc_sam_response_enc_2.magic = (-1760647374L);
  enc_sam_response_enc_2.sam_nonce = sc2b->sam_nonce;
  if (sc2b->sam_flags & 1073741824) {
    enc_sam_response_enc_2.sam_sad = response_data;
  } else {
    enc_sam_response_enc_2.sam_sad.data = ((void *)0);
    enc_sam_response_enc_2.sam_sad.length = 0;
  }
  retval = encode_krb5_enc_sam_response_enc_2(&enc_sam_response_enc_2, &scratch);
  if (retval) {
    krb5_free_sam_challenge_2(context, sc2);
    krb5_free_sam_challenge_2_body(context, sc2b);
    return (retval);
  }
  memset(&sr2, 0, (sizeof((sr2))));
  sr2.sam_type = sc2b->sam_type;
  sr2.sam_flags = sc2b->sam_flags;
  sr2.sam_track_id = sc2b->sam_track_id;
  sr2.sam_nonce = sc2b->sam_nonce;
  retval = krb5_c_encrypt_length(context, ctx->as_key.enctype, scratch->length, &ciph_len);
  if (retval) {
    krb5_free_sam_challenge_2(context, sc2);
    krb5_free_sam_challenge_2_body(context, sc2b);
    krb5_free_data(context, scratch);
    return (retval);
  }
  sr2.sam_enc_nonce_or_sad.ciphertext.length = ciph_len;
  sr2.sam_enc_nonce_or_sad.ciphertext.data = (char *)malloc(sr2.sam_enc_nonce_or_sad.ciphertext.length);
  if (!sr2.sam_enc_nonce_or_sad.ciphertext.data) {
    krb5_free_sam_challenge_2(context, sc2);
    krb5_free_sam_challenge_2_body(context, sc2b);
    krb5_free_data(context, scratch);
    return (12);
  }
  retval = krb5_c_encrypt(context, &ctx->as_key, 27, ((void *)0), scratch, &sr2.sam_enc_nonce_or_sad);
  if (retval) {
    krb5_free_sam_challenge_2(context, sc2);
    krb5_free_sam_challenge_2_body(context, sc2b);
    krb5_free_data(context, scratch);
    krb5_free_data_contents(context, &sr2.sam_enc_nonce_or_sad.ciphertext);
    return (retval);
  }
  krb5_free_data(context, scratch);
  scratch = ((void *)0);
  retval = encode_krb5_sam_response_2(&sr2, &scratch);
  krb5_free_sam_challenge_2(context, sc2);
  krb5_free_sam_challenge_2_body(context, sc2b);
  krb5_free_data_contents(context, &sr2.sam_enc_nonce_or_sad.ciphertext);
  if (retval) {
    return (retval);
  }
  sam_padata = malloc(2 * (sizeof((*sam_padata))));
  if (sam_padata == ((void *)0)) {
    krb5_free_data(context, scratch);
    return (12);
  }
  sam_padata[0] = malloc((sizeof(krb5_pa_data)));
  if (sam_padata[0] == ((void *)0)) {
    krb5_free_data(context, scratch);
    free(sam_padata);
    return (12);
  }
  sam_padata[0]->magic = (-1760647406L);
  sam_padata[0]->pa_type = 31;
  sam_padata[0]->length = scratch->length;
  sam_padata[0]->contents = (krb5_octet *)scratch->data;
  free(scratch);
  sam_padata[1] = ((void *)0);
  *out_padata = sam_padata;
  cb->disable_fallback(context, rock);
  return (0);
}

c_global static krb5_preauthtype sam2_pa_types[2] = { 30, 0 };

c_fn krb5_error_code clpreauth_sam2_initvt(krb5_context context, int maj_ver, int min_ver, krb5_plugin_vtable vtable) {
  krb5_clpreauth_vtable vt;
  if (maj_ver != 1)
    return (-1750600192L);
  vt = (krb5_clpreauth_vtable)vtable;
  vt->name = "sam2";
  vt->pa_type_list = sam2_pa_types;
  vt->process = sam2_process;
  return 0;
}

c_tu_end sourceTU

end Krb5.LibKrb5Krb.PreauthSam2
