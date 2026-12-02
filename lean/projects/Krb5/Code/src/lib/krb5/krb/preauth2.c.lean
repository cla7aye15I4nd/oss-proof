import C99.DSL

set_option maxRecDepth 2000000
set_option maxHeartbeats 0

namespace Krb5.LibKrb5Krb.Preauth2

open C99

c_tu_begin sourceTU "src/lib/krb5/krb/preauth2.c"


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

c_pp "extern void * memchr(const void *, int, size_t) __attribute__((nothrow, pure, nonnull(1)));"
c_proto extern void * memchr(const void * __s, int __c, size_t __n);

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

c_typedef unsigned int krb5_msgtype;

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

c_struct _krb5_enc_data {
  krb5_magic magic;
  krb5_enctype enctype;
  krb5_kvno kvno;
  krb5_data ciphertext;
};

c_typedef struct _krb5_enc_data krb5_enc_data;

c_proto krb5_boolean krb5_c_valid_enctype(krb5_enctype ktype);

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

c_proto krb5_error_code krb5_copy_keyblock_contents(krb5_context context, const krb5_keyblock * from, krb5_keyblock * to);

c_proto void krb5_free_keyblock_contents(krb5_context context, krb5_keyblock * key);

c_proto void krb5_free_data_contents(krb5_context context, krb5_data * val);

c_struct _krb5_prompt {
  char * prompt;
  int hidden;
  krb5_data * reply;
};

c_typedef struct _krb5_prompt krb5_prompt;

c_typedef krb5_error_code (*krb5_prompter_fct)(krb5_context, void *, const char *, const char *, int, krb5_prompt *);

c_fwd struct krb5_responder_context_st;

c_typedef struct krb5_responder_context_st * krb5_responder_context;

c_proto const char *const * krb5_responder_list_questions(krb5_context ctx, krb5_responder_context rctx);

c_proto const char * krb5_responder_get_challenge(krb5_context ctx, krb5_responder_context rctx, const char * question);

c_proto krb5_error_code krb5_responder_set_answer(krb5_context ctx, krb5_responder_context rctx, const char * question, const char * answer);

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

c_fwd struct _krb5_init_creds_context;

c_typedef struct _krb5_init_creds_context * krb5_init_creds_context;

c_typedef krb5_int32 krb5_prompt_type;

c_proto void krb5_set_error_message(krb5_context ctx, krb5_error_code code, const char * fmt, ...);

c_proto void krb5_prepend_error_message(krb5_context ctx, krb5_error_code code, const char * fmt, ...);

c_proto void krb5_wrap_error_message(krb5_context ctx, krb5_error_code old_code, krb5_error_code code, const char * fmt, ...);

c_struct _krb5_trace_info {
  const char * message;
};

c_typedef struct _krb5_trace_info krb5_trace_info;

c_typedef void (*krb5_trace_callback)(krb5_context, const krb5_trace_info *, void *);

c_typedef krb5_error_code (*krb5_pre_send_fn)(krb5_context, void *, const krb5_data *, const krb5_data *, krb5_data * *, krb5_data * *);

c_typedef krb5_error_code (*krb5_post_recv_fn)(krb5_context, void *, krb5_error_code, const krb5_data *, const krb5_data *, const krb5_data *, krb5_data * *);

c_fwd struct krb5_plugin_vtable_st;

c_typedef struct krb5_plugin_vtable_st * krb5_plugin_vtable;

c_typedef krb5_error_code (*krb5_plugin_initvt_fn)(krb5_context, int, int, krb5_plugin_vtable);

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

c_struct _krb5_etype_info_entry {
  krb5_magic magic;
  krb5_enctype etype;
  unsigned int length;
  krb5_octet * salt;
  krb5_data s2kparams;
};

c_typedef struct _krb5_etype_info_entry krb5_etype_info_entry;

c_typedef krb5_etype_info_entry * * krb5_etype_info;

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

c_proto void krb5_free_etype_info(krb5_context arg0, krb5_etype_info arg1);

c_proto krb5_pa_data * krb5int_find_pa_data(krb5_context arg0, krb5_pa_data *const * arg1, krb5_preauthtype arg2);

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

c_proto krb5_error_code k5_plugin_load_all(krb5_context context, int interface_id, krb5_plugin_initvt_fn * * modules);

c_proto void k5_plugin_free_modules(krb5_context context, krb5_plugin_initvt_fn * modules);

c_proto krb5_error_code k5_plugin_register(krb5_context context, int interface_id, const char * modname, krb5_plugin_initvt_fn module);

c_proto krb5_error_code k5_plugin_register_dyn(krb5_context context, int interface_id, const char * modname, const char * modsubdir);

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

c_proto krb5_error_code decode_krb5_etype_info(const krb5_data * output, krb5_etype_info_entry * * * rep);

c_proto krb5_error_code decode_krb5_etype_info2(const krb5_data * output, krb5_etype_info_entry * * * rep);

c_proto void krb5_free_pa_data(krb5_context arg0, krb5_pa_data * * arg1);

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

c_typedef void * k5_json_value;

c_typedef unsigned int k5_json_tid;

c_proto k5_json_tid k5_json_get_tid(k5_json_value val);

c_proto void k5_json_release(k5_json_value val);

c_fwd struct k5_json_object_st;

c_typedef struct k5_json_object_st * k5_json_object;

c_proto int k5_json_object_set(k5_json_object obj, const char * key, k5_json_value val);

c_proto k5_json_value k5_json_object_get(k5_json_object obj, const char * key);

c_fwd struct k5_json_string_st;

c_typedef struct k5_json_string_st * k5_json_string;

c_proto int k5_json_string_create(const char * cstring, k5_json_string * val_out);

c_proto const char * k5_json_string_utf8(k5_json_string string);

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

c_fwd struct krb5int_fast_request_state;

c_fwd struct k5_response_items_st;

c_typedef struct k5_response_items_st k5_response_items;

c_typedef krb5_error_code (*get_as_key_fn)(krb5_context, krb5_principal, krb5_enctype, krb5_prompter_fct, void *, krb5_data *, krb5_data *, krb5_keyblock *, void *, k5_response_items *);

c_proto krb5_error_code krb5_preauth_supply_preauth_data(krb5_context context, krb5_get_init_creds_opt * opt, const char * attr, const char * value);

c_proto krb5_error_code clpreauth_encrypted_challenge_initvt(krb5_context context, int maj_ver, int min_ver, krb5_plugin_vtable vtable);

c_proto krb5_error_code clpreauth_encrypted_timestamp_initvt(krb5_context context, int maj_ver, int min_ver, krb5_plugin_vtable vtable);

c_proto krb5_error_code clpreauth_sam2_initvt(krb5_context context, int maj_ver, int min_ver, krb5_plugin_vtable vtable);

c_proto krb5_error_code clpreauth_otp_initvt(krb5_context context, int maj_ver, int min_ver, krb5_plugin_vtable vtable);

c_proto krb5_error_code k5_init_creds_current_time(krb5_context context, krb5_init_creds_context ctx, krb5_boolean allow_unauth, krb5_timestamp * time_out, krb5_int32 * usec_out);

c_proto krb5_error_code k5_preauth(krb5_context context, krb5_init_creds_context ctx, krb5_pa_data * * in_padata, krb5_boolean must_preauth, krb5_pa_data * * * padata_out, krb5_preauthtype * pa_type_out);

c_proto krb5_error_code k5_preauth_tryagain(krb5_context context, krb5_init_creds_context ctx, krb5_preauthtype pa_type, krb5_error * err, krb5_pa_data * * err_padata, krb5_pa_data * * * padata_out);

c_proto void k5_init_preauth_context(krb5_context context);

c_proto void k5_free_preauth_context(krb5_context context);

c_proto krb5_error_code k5_preauth_note_failed(krb5_init_creds_context ctx, krb5_preauthtype pa_type);

c_proto void k5_preauth_prepare_request(krb5_context context, krb5_get_init_creds_opt * opt, krb5_kdc_req * request);

c_proto void k5_preauth_request_context_init(krb5_context context, krb5_init_creds_context ctx);

c_proto void k5_preauth_request_context_fini(krb5_context context, krb5_init_creds_context ctx);

c_proto krb5_error_code k5_preauth_check_context(krb5_context context, krb5_init_creds_context ctx);

c_proto void k5_response_items_reset(k5_response_items * ri);

c_proto krb5_boolean k5_response_items_empty(const k5_response_items * ri);

c_proto const char *const * k5_response_items_list_questions(const k5_response_items * ri);

c_proto krb5_error_code k5_response_items_ask_question(k5_response_items * ri, const char * question, const char * challenge);

c_proto const char * k5_response_items_get_challenge(const k5_response_items * ri, const char * question);

c_proto krb5_error_code k5_response_items_set_answer(k5_response_items * ri, const char * question, const char * answer);

c_proto const char * k5_response_items_get_answer(const k5_response_items * ri, const char * question);

c_proto void k5_save_ctx_error(krb5_context ctx, krb5_error_code code, struct errinfo * out);

c_proto krb5_error_code k5_restore_ctx_error(krb5_context ctx, struct errinfo * in);

c_proto void k5_gic_opt_get_responder(krb5_get_init_creds_opt * opt, krb5_responder_fn * responder_out, void * * data_out);

c_proto krb5_error_code k5_get_etype_info(krb5_context context, krb5_init_creds_context ctx, krb5_pa_data * * padata);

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

c_struct krb5int_fast_request_state {
  krb5_kdc_req fast_outer_request;
  krb5_keyblock * armor_key;
  krb5_fast_armor * armor;
  krb5_ui_4 fast_state_flags;
  krb5_ui_4 fast_options;
  krb5_int32 nonce;
};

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

c_struct c2lean_anon_1 {
  struct krb5_clpreauth_vtable_st vt;
  krb5_clpreauth_moddata data;
};

c_typedef struct c2lean_anon_1 * clpreauth_handle;

c_struct krb5_preauth_context_st {
  clpreauth_handle * handles;
};

c_struct krb5_preauth_req_context_st {
  krb5_context orig_context;
  krb5_preauthtype * failed;
  krb5_clpreauth_modreq * modreqs;
};

c_fn static void free_handles(krb5_context context, clpreauth_handle * handles) {
  clpreauth_handle * hp;
  clpreauth_handle h;
  if (handles == ((void *)0))
    return;
  for (hp = handles; *hp != ((void *)0); hp++) {
    h = *hp;
    if (h->vt.fini != ((void *)0))
      h->vt.fini(context, h->data);
    free(h);
  }
  free(handles);
}

c_fn static int search_module_list(clpreauth_handle * handles, krb5_preauthtype pa_type) {
  clpreauth_handle h;
  int i;
  int j;
  for (i = 0; handles[i] != ((void *)0); i++) {
    h = handles[i];
    for (j = 0; h->vt.pa_type_list[j] != 0; j++) {
      if (h->vt.pa_type_list[j] == pa_type)
        return i;
    }
  }
  return -1;
}

c_fn static clpreauth_handle find_module(krb5_context context, krb5_init_creds_context ctx, krb5_preauthtype pa_type, krb5_clpreauth_modreq * modreq_out) {
  krb5_preauth_context pctx = context->preauth_context;
  krb5_preauth_req_context reqctx = ctx->preauth_reqctx;
  int i;
  *modreq_out = ((void *)0);
  if (pctx == ((void *)0) || reqctx == ((void *)0))
    return ((void *)0);
  i = search_module_list(pctx->handles, pa_type);
  if (i == -1)
    return ((void *)0);
  *modreq_out = reqctx->modreqs[i];
  return pctx->handles[i];
}

c_fn void k5_init_preauth_context(krb5_context context) {
  krb5_plugin_initvt_fn * modules = ((void *)0);
  krb5_plugin_initvt_fn * mod;
  clpreauth_handle * list = ((void *)0);
  clpreauth_handle h;
  int i;
  size_t count;
  krb5_preauthtype * tp;
  if (context->preauth_context != ((void *)0))
    return;
  k5_plugin_register_dyn(context, 2, "pkinit", "preauth");
  k5_plugin_register_dyn(context, 2, "spake", "preauth");
  k5_plugin_register(context, 2, "encrypted_challenge", clpreauth_encrypted_challenge_initvt);
  k5_plugin_register(context, 2, "encrypted_timestamp", clpreauth_encrypted_timestamp_initvt);
  k5_plugin_register(context, 2, "sam2", clpreauth_sam2_initvt);
  k5_plugin_register(context, 2, "otp", clpreauth_otp_initvt);
  if (k5_plugin_load_all(context, 2, &modules))
    return;
  for (count = 0; modules[count] != ((void *)0); count++)
    ;
  list = calloc(count + 1, (sizeof((*list))));
  if (list == ((void *)0))
    goto cleanup;
  count = 0;
  for (mod = modules; *mod != ((void *)0); mod++) {
    h = calloc(1, (sizeof((*h))));
    if (h == ((void *)0))
      goto cleanup;
    if ((*mod)(context, 1, 1, (krb5_plugin_vtable)&h->vt) != 0) {
      free(h);
      continue;
    }
    for (tp = h->vt.pa_type_list; *tp != 0; tp++) {
      i = search_module_list(list, *tp);
      if (i != -1) {
        do {
          if (context->trace_callback != ((void *)0))
            krb5int_trace(context, "Preauth module {str} conflicts with module {str} for pa type {patype}", h->vt.name, list[i]->vt.name, *tp);
        } while (0);
        break;
      }
    }
    if (*tp != 0)
      continue;
    h->data = ((void *)0);
    if (h->vt.init != ((void *)0) && h->vt.init(context, &h->data) != 0) {
      free(h);
      continue;
    }
    list[count++] = h;
    list[count] = ((void *)0);
  }
  list[count] = ((void *)0);
  context->preauth_context = malloc((sizeof((*context->preauth_context))));
  if (context->preauth_context == ((void *)0))
    goto cleanup;
  context->preauth_context->handles = list;
  list = ((void *)0);
  cleanup:
  k5_plugin_free_modules(context, modules);
  free_handles(context, list);
}

c_fn krb5_error_code k5_preauth_note_failed(krb5_init_creds_context ctx, krb5_preauthtype pa_type) {
  krb5_preauth_req_context reqctx = ctx->preauth_reqctx;
  krb5_preauthtype * newptr;
  size_t i;
  for (i = 0; reqctx->failed != ((void *)0) && reqctx->failed[i] != 0; i++)
    ;
  newptr = realloc(reqctx->failed, (i + 2) * (sizeof((*newptr))));
  if (newptr == ((void *)0))
    return 12;
  reqctx->failed = newptr;
  reqctx->failed[i] = pa_type;
  reqctx->failed[i + 1] = 0;
  return 0;
}

c_fn void k5_free_preauth_context(krb5_context context) {
  krb5_preauth_context pctx = context->preauth_context;
  if (pctx == ((void *)0))
    return;
  free_handles(context, pctx->handles);
  free(pctx);
  context->preauth_context = ((void *)0);
}

c_fn void k5_preauth_request_context_init(krb5_context context, krb5_init_creds_context ctx) {
  krb5_preauth_context pctx = context->preauth_context;
  clpreauth_handle h;
  krb5_preauth_req_context reqctx;
  size_t count;
  size_t i;
  if (pctx == ((void *)0)) {
    k5_init_preauth_context(context);
    pctx = context->preauth_context;
    if (pctx == ((void *)0))
      return;
  }
  reqctx = calloc(1, (sizeof((*reqctx))));
  if (reqctx == ((void *)0))
    return;
  reqctx->orig_context = context;
  for (count = 0; pctx->handles[count] != ((void *)0); count++)
    ;
  reqctx->modreqs = calloc(count, (sizeof((*reqctx->modreqs))));
  if (reqctx->modreqs == ((void *)0)) {
    free(reqctx);
    return;
  }
  for (i = 0; i < count; i++) {
    h = pctx->handles[i];
    if (h->vt.request_init != ((void *)0))
      h->vt.request_init(context, h->data, &reqctx->modreqs[i]);
  }
  ctx->preauth_reqctx = reqctx;
}

c_fn void k5_preauth_request_context_fini(krb5_context context, krb5_init_creds_context ctx) {
  krb5_preauth_context pctx = context->preauth_context;
  krb5_preauth_req_context reqctx = ctx->preauth_reqctx;
  size_t i;
  clpreauth_handle h;
  if (reqctx == ((void *)0))
    return;
  if (reqctx->orig_context == context && pctx != ((void *)0)) {
    for (i = 0; pctx->handles[i] != ((void *)0); i++) {
      h = pctx->handles[i];
      if (reqctx->modreqs[i] != ((void *)0) && h->vt.request_fini != ((void *)0))
        h->vt.request_fini(context, h->data, reqctx->modreqs[i]);
    }
  } else {
    do {
      if (context->trace_callback != ((void *)0))
        krb5int_trace(context, "Wrong context passed to krb5_init_creds_free(); leaking modreq objects");
    } while (0);
  }
  free(reqctx->modreqs);
  free(reqctx->failed);
  free(reqctx);
  ctx->preauth_reqctx = ((void *)0);
}

c_fn krb5_error_code k5_preauth_check_context(krb5_context context, krb5_init_creds_context ctx) {
  krb5_preauth_req_context reqctx = ctx->preauth_reqctx;
  if (reqctx != ((void *)0) && reqctx->orig_context != context) {
    krb5_set_error_message(context, 22, dcgettext("mit-krb5", "krb5_init_creds calls must use same library context", 5));
    return 22;
  }
  return 0;
}

c_fn static int clpreauth_is_real(krb5_context context, clpreauth_handle h, krb5_preauthtype pa_type) {
  if (h->vt.flags == ((void *)0))
    return 1;
  return (h->vt.flags(context, pa_type) & 1) != 0;
}

c_fn static krb5_error_code clpreauth_prep_questions(krb5_context context, clpreauth_handle h, krb5_clpreauth_modreq modreq, krb5_get_init_creds_opt * opt, krb5_clpreauth_callbacks cb, krb5_clpreauth_rock rock, krb5_kdc_req * req, krb5_data * req_body, krb5_data * prev_req, krb5_pa_data * pa_data) {
  if (h->vt.prep_questions == ((void *)0))
    return 0;
  return h->vt.prep_questions(context, h->data, modreq, opt, cb, rock, req, req_body, prev_req, pa_data);
}

c_fn static krb5_error_code clpreauth_process(krb5_context context, clpreauth_handle h, krb5_clpreauth_modreq modreq, krb5_get_init_creds_opt * opt, krb5_clpreauth_callbacks cb, krb5_clpreauth_rock rock, krb5_kdc_req * req, krb5_data * req_body, krb5_data * prev_req, krb5_pa_data * pa_data, krb5_prompter_fct prompter, void * prompter_data, krb5_pa_data * * * pa_data_out) {
  return h->vt.process(context, h->data, modreq, opt, cb, rock, req, req_body, prev_req, pa_data, prompter, prompter_data, pa_data_out);
}

c_fn static krb5_error_code clpreauth_tryagain(krb5_context context, clpreauth_handle h, krb5_clpreauth_modreq modreq, krb5_get_init_creds_opt * opt, krb5_clpreauth_callbacks cb, krb5_clpreauth_rock rock, krb5_kdc_req * req, krb5_data * req_body, krb5_data * prev_req, krb5_preauthtype pa_type, krb5_error * error, krb5_pa_data * * error_padata, krb5_prompter_fct prompter, void * prompter_data, krb5_pa_data * * * pa_data_out) {
  if (h->vt.tryagain == ((void *)0))
    return 0;
  return h->vt.tryagain(context, h->data, modreq, opt, cb, rock, req, req_body, prev_req, pa_type, error, error_padata, prompter, prompter_data, pa_data_out);
}

c_fn static krb5_error_code clpreauth_gic_opts(krb5_context context, clpreauth_handle h, krb5_get_init_creds_opt * opt, const char * attr, const char * value) {
  if (h->vt.gic_opts == ((void *)0))
    return 0;
  return h->vt.gic_opts(context, h->data, opt, attr, value);
}

c_fn static void grow_ktypes(krb5_enctype * * out_ktypes, int * out_nktypes, krb5_enctype ktype) {
  int i;
  krb5_enctype * ktypes;
  for (i = 0; i < *out_nktypes; i++) {
    if ((*out_ktypes)[i] == ktype)
      return;
  }
  ktypes = realloc(*out_ktypes, (*out_nktypes + 2) * (sizeof((ktype))));
  if (ktypes != ((void *)0)) {
    *out_ktypes = ktypes;
    ktypes[(*out_nktypes)++] = ktype;
    ktypes[*out_nktypes] = 0;
  }
}

c_fn static int grow_pa_list(krb5_pa_data * * * out_pa_list, int * out_pa_list_size, krb5_pa_data * * addition, int num_addition) {
  krb5_pa_data * * pa_list;
  int i;
  pa_list = realloc(*out_pa_list, (*out_pa_list_size + num_addition + 1) * (sizeof((*pa_list))));
  if (pa_list == ((void *)0))
    return 12;
  *out_pa_list = pa_list;
  for (i = 0; i < num_addition; i++)
    pa_list[(*out_pa_list_size)++] = addition[i];
  pa_list[*out_pa_list_size] = ((void *)0);
  return 0;
}

c_fn static krb5_enctype get_etype(krb5_context context, krb5_clpreauth_rock rock) {
  krb5_init_creds_context ctx = (krb5_init_creds_context)rock;
  if (ctx->reply != ((void *)0))
    return ctx->reply->enc_part.enctype;
  return ctx->etype;
}

c_fn static krb5_keyblock * fast_armor(krb5_context context, krb5_clpreauth_rock rock) {
  return ((krb5_init_creds_context)rock)->fast_state->armor_key;
}

c_fn static krb5_error_code get_as_key(krb5_context context, krb5_clpreauth_rock rock, krb5_keyblock * * keyblock) {
  krb5_init_creds_context ctx = (krb5_init_creds_context)rock;
  krb5_error_code ret;
  krb5_data * salt;
  if (ctx->as_key.length == 0) {
    salt = ctx->default_salt ? ((void *)0) : &ctx->salt;
    ret = ctx->gak_fct(context, ctx->request->client, ctx->etype, ctx->prompter, ctx->prompter_data, salt, &ctx->s2kparams, &ctx->as_key, ctx->gak_data, ctx->rctx.items);
    if (ret)
      return ret;
  }
  *keyblock = &ctx->as_key;
  return 0;
}

c_fn static krb5_error_code set_as_key(krb5_context context, krb5_clpreauth_rock rock, const krb5_keyblock * keyblock) {
  krb5_init_creds_context ctx = (krb5_init_creds_context)rock;
  krb5_free_keyblock_contents(context, &ctx->as_key);
  return krb5_copy_keyblock_contents(context, keyblock, &ctx->as_key);
}

c_fn static krb5_error_code get_preauth_time(krb5_context context, krb5_clpreauth_rock rock, krb5_boolean allow_unauth_time, krb5_timestamp * time_out, krb5_int32 * usec_out) {
  return k5_init_creds_current_time(context, (krb5_init_creds_context)rock, allow_unauth_time, time_out, usec_out);
}

c_fn static krb5_error_code responder_ask_question(krb5_context context, krb5_clpreauth_rock rock, const char * question, const char * challenge) {
  krb5_init_creds_context ctx = (krb5_init_creds_context)rock;
  if (strcmp("password", question) == 0)
    return 22;
  return k5_response_items_ask_question(ctx->rctx.items, question, challenge);
}

c_fn static const char * responder_get_answer(krb5_context context, krb5_clpreauth_rock rock, const char * question) {
  krb5_init_creds_context ctx = (krb5_init_creds_context)rock;
  if (strcmp("password", question) == 0)
    return ((void *)0);
  return k5_response_items_get_answer(ctx->rctx.items, question);
}

c_fn static void need_as_key(krb5_context context, krb5_clpreauth_rock rock) {
  krb5_init_creds_context ctx = (krb5_init_creds_context)rock;
  ctx->gak_fct(context, ctx->request->client, ctx->etype, ((void *)0), ((void *)0), ((void *)0), ((void *)0), ((void *)0), ctx->gak_data, ctx->rctx.items);
}

c_fn static const char * get_cc_config(krb5_context context, krb5_clpreauth_rock rock, const char * key) {
  krb5_init_creds_context ctx = (krb5_init_creds_context)rock;
  k5_json_value value;
  if (ctx->cc_config_in == ((void *)0))
    return ((void *)0);
  value = k5_json_object_get(ctx->cc_config_in, key);
  if (value == ((void *)0))
    return ((void *)0);
  if (k5_json_get_tid(value) != 131)
    return ((void *)0);
  return k5_json_string_utf8(value);
}

c_fn static krb5_error_code set_cc_config(krb5_context context, krb5_clpreauth_rock rock, const char * key, const char * data) {
  krb5_init_creds_context ctx = (krb5_init_creds_context)rock;
  krb5_error_code ret;
  k5_json_string str;
  if (ctx->cc_config_out == ((void *)0))
    return 2;
  ret = k5_json_string_create(data, &str);
  if (ret)
    return ret;
  ret = k5_json_object_set(ctx->cc_config_out, key, str);
  k5_json_release(str);
  return ret;
}

c_fn static void disable_fallback(krb5_context context, krb5_clpreauth_rock rock) {
  krb5_init_creds_context ctx = (krb5_init_creds_context)rock;
  ctx->allowed_preauth_type = ctx->current_preauth_type;
}

c_global static struct krb5_clpreauth_callbacks_st callbacks = {
  3, get_etype, fast_armor, get_as_key, set_as_key, get_preauth_time, responder_ask_question, responder_get_answer,
  need_as_key, get_cc_config, set_cc_config, disable_fallback
};

c_fn void k5_preauth_prepare_request(krb5_context context, krb5_get_init_creds_opt * opt, krb5_kdc_req * req) {
  krb5_preauth_context pctx = context->preauth_context;
  clpreauth_handle * hp;
  clpreauth_handle h;
  krb5_enctype * ep;
  if (pctx == ((void *)0))
    return;
  if (opt != ((void *)0) && (opt->flags & 16))
    return;
  for (hp = pctx->handles; *hp != ((void *)0); hp++) {
    h = *hp;
    if (h->vt.enctype_list == ((void *)0))
      continue;
    for (ep = h->vt.enctype_list; *ep != 0; ep++)
      grow_ktypes(&req->ktype, &req->nktypes, *ep);
  }
}

c_fn const char *const * krb5_responder_list_questions(krb5_context ctx, krb5_responder_context rctx) {
  return k5_response_items_list_questions(rctx->items);
}

c_fn const char * krb5_responder_get_challenge(krb5_context ctx, krb5_responder_context rctx, const char * question) {
  if (rctx == ((void *)0))
    return ((void *)0);
  return k5_response_items_get_challenge(rctx->items, question);
}

c_fn krb5_error_code krb5_responder_set_answer(krb5_context ctx, krb5_responder_context rctx, const char * question, const char * answer) {
  if (rctx == ((void *)0))
    return 22;
  return k5_response_items_set_answer(rctx->items, question, answer);
}

c_fn static inline krb5_boolean pa_type_allowed(krb5_init_creds_context ctx, krb5_preauthtype pa_type) {
  return ctx->allowed_preauth_type == 0 || pa_type == ctx->allowed_preauth_type;
}

c_fn static krb5_boolean previously_failed(krb5_init_creds_context ctx, krb5_preauthtype pa_type) {
  krb5_preauth_req_context reqctx = ctx->preauth_reqctx;
  size_t i;
  for (i = 0; reqctx->failed != ((void *)0) && reqctx->failed[i] != 0; i++) {
    if (reqctx->failed[i] == pa_type)
      return 1;
  }
  return 0;
}

c_fn static krb5_error_code process_pa_data(krb5_context context, krb5_init_creds_context ctx, krb5_pa_data * * in_pa_list, krb5_boolean must_preauth, krb5_pa_data * * * out_pa_list, int * out_pa_list_size, krb5_preauthtype * out_type) {
  struct errinfo save = { 0, ((void *)0) };
  krb5_pa_data * pa;
  krb5_pa_data * * pa_ptr;
  krb5_pa_data * * mod_pa;
  krb5_error_code ret = 0;
  krb5_clpreauth_modreq modreq;
  clpreauth_handle h;
  int real;
  int i;
  for (real = 0; real <= 1; real++) {
    for (pa_ptr = in_pa_list; *pa_ptr != ((void *)0); pa_ptr++) {
      pa = *pa_ptr;
      if (real && !pa_type_allowed(ctx, pa->pa_type))
        continue;
      h = find_module(context, ctx, pa->pa_type, &modreq);
      if (h == ((void *)0))
        continue;
      if (clpreauth_is_real(context, h, pa->pa_type) != real)
        continue;
      if (real && previously_failed(ctx, pa->pa_type))
        continue;
      mod_pa = ((void *)0);
      ctx->current_preauth_type = pa->pa_type;
      ret = clpreauth_process(context, h, modreq, ctx->opt, &callbacks, (krb5_clpreauth_rock)ctx, ctx->request, ctx->inner_request_body, ctx->encoded_previous_request, pa, ctx->prompter, ctx->prompter_data, &mod_pa);
      do {
        if (context->trace_callback != ((void *)0))
          krb5int_trace(context, "Preauth module {str} ({int}) ({str}) returned: {kerr}", h->vt.name, (int)pa->pa_type, real ? "real" : "info", ret);
      } while (0);
      if (mod_pa != ((void *)0)) {
        for (i = 0; mod_pa[i] != ((void *)0); i++)
          ;
        ret = grow_pa_list(out_pa_list, out_pa_list_size, mod_pa, i);
        if (ret) {
          krb5_free_pa_data(context, mod_pa);
          goto cleanup;
        }
        free(mod_pa);
      }
      if (ret == (-1765328252L))
        goto cleanup;
      if (ret == 0 && real) {
        *out_type = pa->pa_type;
        goto cleanup;
      } else
        if (real && save.code == 0) {
          k5_save_ctx_error(context, ret, &save);
        }
      if (real && ret) {
        ret = k5_preauth_note_failed(ctx, pa->pa_type);
        if (ret)
          goto cleanup;
      }
    }
  }
  if (must_preauth) {
    if (save.code != 0) {
      ret = k5_restore_ctx_error(context, &save);
      krb5_wrap_error_message(context, ret, (-1765328174L), dcgettext("mit-krb5", "Pre-authentication failed", 5));
    }
    ret = (-1765328174L);
  }
  cleanup:
  k5_clear_error(&save);
  return ret;
}

c_fn static inline krb5_data padata2data(krb5_pa_data p) {
  krb5_data d;
  d.magic = (-1760647422L);
  d.length = p.length;
  d.data = (char *)p.contents;
  return d;
}

c_fn static krb5_error_code get_salt(krb5_context context, krb5_init_creds_context ctx, krb5_pa_data * * padata) {
  krb5_error_code ret;
  krb5_pa_data * pa;
  krb5_data d;
  const char * p;
  pa = krb5int_find_pa_data(context, padata, 3);
  if (pa == ((void *)0))
    pa = krb5int_find_pa_data(context, padata, 10);
  if (pa == ((void *)0))
    return 0;
  krb5_free_data_contents(context, &ctx->salt);
  d = padata2data(*pa);
  ret = krb5int_copy_data_contents(context, &d, &ctx->salt);
  if (ret)
    return ret;
  if (pa->pa_type == 10) {
    p = memchr(ctx->salt.data, '@', ctx->salt.length);
    if (p != ((void *)0))
      ctx->salt.length = p - ctx->salt.data;
    if (ctx->salt.length > 0 && ctx->salt.data[ctx->salt.length - 1] == '\x00')
      ctx->salt.length.-;
    krb5_free_data_contents(context, &ctx->s2kparams);
    ret = alloc_data(&ctx->s2kparams, 1);
    if (ret)
      return ret;
    ctx->s2kparams.data[0] = '\x01';
  }
  ctx->default_salt = 0;
  do {
    if (context->trace_callback != ((void *)0))
      krb5int_trace(context, "Received salt \"{data}\" via padata type {patype}", &ctx->salt, pa->pa_type);
  } while (0);
  return 0;
}

c_fn krb5_error_code k5_get_etype_info(krb5_context context, krb5_init_creds_context ctx, krb5_pa_data * * padata) {
  krb5_error_code ret = 0;
  krb5_pa_data * pa;
  krb5_data d;
  krb5_etype_info etype_info = ((void *)0);
  krb5_etype_info e;
  krb5_etype_info_entry * entry;
  krb5_boolean valid_found;
  int i;
  pa = krb5int_find_pa_data(context, padata, 19);
  if (pa != ((void *)0)) {
    d = padata2data(*pa);
    (void)decode_krb5_etype_info2(&d, &etype_info);
  } else {
    pa = krb5int_find_pa_data(context, padata, 11);
    if (pa != ((void *)0)) {
      d = padata2data(*pa);
      (void)decode_krb5_etype_info(&d, &etype_info);
    }
  }
  if (etype_info == ((void *)0))
    return get_salt(context, ctx, padata);
  entry = ((void *)0);
  valid_found = 0;
  for (i = 0; i < ctx->request->nktypes && entry == ((void *)0); i++) {
    for (e = etype_info; *e != ((void *)0) && entry == ((void *)0); e++) {
      if ((*e)->etype == ctx->request->ktype[i])
        entry = *e;
      if (krb5_c_valid_enctype((*e)->etype))
        valid_found = 1;
    }
  }
  if (entry == ((void *)0)) {
    ret = (valid_found) ? (-1765328147L) : (-1765328234L);
    goto cleanup;
  }
  ctx->etype = entry->etype;
  krb5_free_data_contents(context, &ctx->salt);
  if (entry->length != (2147483647 * 2U + 1U)) {
    ctx->salt = make_data(entry->salt, entry->length);
    entry->salt = ((void *)0);
    ctx->default_salt = 0;
  } else {
    ctx->salt = empty_data();
    ctx->default_salt = 1;
  }
  krb5_free_data_contents(context, &ctx->s2kparams);
  ctx->s2kparams = entry->s2kparams;
  entry->s2kparams = empty_data();
  do {
    if (context->trace_callback != ((void *)0))
      krb5int_trace(context, "Selected etype info: etype {etype}, salt \"{data}\", params \"{data}\"", ctx->etype, &ctx->salt, &ctx->s2kparams);
  } while (0);
  cleanup:
  krb5_free_etype_info(context, etype_info);
  return ret;
}

c_fn static krb5_error_code copy_cookie(krb5_context context, krb5_pa_data * * in_padata, krb5_pa_data * * * out_pa_list, int * out_pa_list_size) {
  krb5_error_code ret;
  krb5_pa_data * cookie;
  krb5_pa_data * pa = ((void *)0);
  cookie = krb5int_find_pa_data(context, in_padata, 133);
  if (cookie == ((void *)0))
    return 0;
  do {
    if (context->trace_callback != ((void *)0))
      krb5int_trace(context, "Received cookie: {lenstr}", (size_t)cookie->length, cookie->contents);
  } while (0);
  pa = k5alloc((sizeof((*pa))), &ret);
  if (pa == ((void *)0))
    return ret;
  *pa = *cookie;
  pa->contents = k5memdup(cookie->contents, cookie->length, &ret);
  if (pa->contents == ((void *)0))
    goto error;
  ret = grow_pa_list(out_pa_list, out_pa_list_size, &pa, 1);
  if (ret)
    goto error;
  return 0;
  error:
  free(pa->contents);
  free(pa);
  return 12;
}

c_fn krb5_error_code k5_preauth_tryagain(krb5_context context, krb5_init_creds_context ctx, krb5_preauthtype pa_type, krb5_error * err, krb5_pa_data * * err_padata, krb5_pa_data * * * padata_out) {
  krb5_error_code ret;
  krb5_pa_data * * mod_pa;
  krb5_clpreauth_modreq modreq;
  clpreauth_handle h;
  int count;
  *padata_out = ((void *)0);
  do {
    if (context->trace_callback != ((void *)0))
      krb5int_trace(context, "Preauth tryagain input types ({int}): {patypes}", pa_type, err_padata);
  } while (0);
  h = find_module(context, ctx, pa_type, &modreq);
  if (h == ((void *)0))
    return (-1765328324L);
  mod_pa = ((void *)0);
  ctx->current_preauth_type = pa_type;
  ret = clpreauth_tryagain(context, h, modreq, ctx->opt, &callbacks, (krb5_clpreauth_rock)ctx, ctx->request, ctx->inner_request_body, ctx->encoded_previous_request, pa_type, err, err_padata, ctx->prompter, ctx->prompter_data, &mod_pa);
  do {
    if (context->trace_callback != ((void *)0))
      krb5int_trace(context, "Preauth module {str} ({int}) tryagain returned: {kerr}", h->vt.name, (int)pa_type, ret);
  } while (0);
  if (!ret && mod_pa == ((void *)0))
    ret = (-1765328324L);
  if (ret) {
    k5_preauth_note_failed(ctx, pa_type);
    return ret;
  }
  for (count = 0; mod_pa[count] != ((void *)0); count++)
    ;
  ret = copy_cookie(context, err_padata, &mod_pa, &count);
  if (ret) {
    krb5_free_pa_data(context, mod_pa);
    return ret;
  }
  do {
    if (context->trace_callback != ((void *)0))
      krb5int_trace(context, "Followup preauth for next request: {patypes}", mod_pa);
  } while (0);
  *padata_out = mod_pa;
  return 0;
}

c_fn static krb5_error_code fill_response_items(krb5_context context, krb5_init_creds_context ctx, krb5_pa_data * * in_padata) {
  krb5_error_code ret;
  krb5_pa_data * pa;
  krb5_clpreauth_modreq modreq;
  clpreauth_handle h;
  int i;
  k5_response_items_reset(ctx->rctx.items);
  for (i = 0; in_padata[i] != ((void *)0); i++) {
    pa = in_padata[i];
    if (!pa_type_allowed(ctx, pa->pa_type) || previously_failed(ctx, pa->pa_type))
      continue;
    h = find_module(context, ctx, pa->pa_type, &modreq);
    if (h == ((void *)0))
      continue;
    ctx->current_preauth_type = pa->pa_type;
    ret = clpreauth_prep_questions(context, h, modreq, ctx->opt, &callbacks, (krb5_clpreauth_rock)ctx, ctx->request, ctx->inner_request_body, ctx->encoded_previous_request, pa);
    if (ret)
      return ret;
  }
  return 0;
}

c_fn krb5_error_code k5_preauth(krb5_context context, krb5_init_creds_context ctx, krb5_pa_data * * in_padata, krb5_boolean must_preauth, krb5_pa_data * * * padata_out, krb5_preauthtype * pa_type_out) {
  int out_pa_list_size = 0;
  krb5_pa_data * * out_pa_list = ((void *)0);
  krb5_error_code ret;
  krb5_responder_fn responder;
  void * responder_data;
  *padata_out = ((void *)0);
  *pa_type_out = 0;
  if (in_padata == ((void *)0) || ctx->identify_realm)
    return 0;
  do {
    if (context->trace_callback != ((void *)0))
      krb5int_trace(context, "Processing preauth types: {patypes}", in_padata);
  } while (0);
  ret = k5_get_etype_info(context, ctx, in_padata);
  if (ret)
    return ret;
  ret = copy_cookie(context, in_padata, &out_pa_list, &out_pa_list_size);
  if (ret)
    goto error;
  k5_init_preauth_context(context);
  if (context->preauth_context == ((void *)0)) {
    *padata_out = out_pa_list;
    out_pa_list = ((void *)0);
    goto error;
  }
  ret = fill_response_items(context, ctx, in_padata);
  if (ret)
    goto error;
  k5_gic_opt_get_responder(ctx->opt, &responder, &responder_data);
  if (responder != ((void *)0) && !k5_response_items_empty(ctx->rctx.items)) {
    ret = (*responder)(context, responder_data, &ctx->rctx);
    if (ret)
      goto error;
  }
  ret = process_pa_data(context, ctx, in_padata, must_preauth, &out_pa_list, &out_pa_list_size, pa_type_out);
  if (ret)
    goto error;
  do {
    if (context->trace_callback != ((void *)0))
      krb5int_trace(context, "Produced preauth for next request: {patypes}", out_pa_list);
  } while (0);
  *padata_out = out_pa_list;
  return 0;
  error:
  krb5_free_pa_data(context, out_pa_list);
  return ret;
}

c_fn krb5_error_code krb5_preauth_supply_preauth_data(krb5_context context, krb5_get_init_creds_opt * opt, const char * attr, const char * value) {
  krb5_preauth_context pctx = context->preauth_context;
  clpreauth_handle * hp;
  clpreauth_handle h;
  krb5_error_code ret;
  if (pctx == ((void *)0)) {
    k5_init_preauth_context(context);
    pctx = context->preauth_context;
    if (pctx == ((void *)0)) {
      krb5_set_error_message(context, 22, dcgettext("mit-krb5", "Unable to initialize preauth context", 5));
      return 22;
    }
  }
  for (hp = pctx->handles; *hp != ((void *)0); hp++) {
    h = *hp;
    ret = clpreauth_gic_opts(context, h, opt, attr, value);
    if (ret) {
      krb5_prepend_error_message(context, ret, dcgettext("mit-krb5", "Preauth module %s", 5), h->vt.name);
      return ret;
    }
  }
  return 0;
}

c_tu_end sourceTU

end Krb5.LibKrb5Krb.Preauth2
