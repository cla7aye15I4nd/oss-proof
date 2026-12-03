import C99.DSL

set_option maxRecDepth 2000000
set_option maxHeartbeats 0

namespace Krb5.LibKrb5Krb.PreauthOtp

open C99

c_tu_begin sourceTU "src/lib/krb5/krb/preauth_otp.c"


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

c_pp "extern unsigned long strtoul(const char *restrict, char **restrict, int) __attribute__((nothrow, nonnull(1)));"
c_proto extern unsigned long strtoul(const char * __nptr, char * * __endptr, int __base);

c_pp "extern unsigned long strtoul(const char *restrict, char **restrict, int) __asm__(\"__isoc23_strtoul\") __attribute__((nonnull(1), nothrow, nonnull(1)));"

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

c_pp "extern int asprintf(char **restrict, const char *restrict, ...) __attribute__((nothrow));"
c_proto extern int asprintf(char * * __ptr, const char * __fmt, ...);

c_struct iovec {
  void * iov_base;
  size_t iov_len;
};

c_pp "extern int * __errno_location(void) __attribute__((nothrow, const));"
c_proto extern int * __errno_location(void);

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

c_typedef struct krb5_responder_context_st * krb5_responder_context;

c_proto const char * krb5_responder_get_challenge(krb5_context ctx, krb5_responder_context rctx, const char * question);

c_proto krb5_error_code krb5_responder_set_answer(krb5_context ctx, krb5_responder_context rctx, const char * question, const char * answer);

c_struct _krb5_responder_otp_tokeninfo {
  krb5_flags flags;
  krb5_int32 format;
  krb5_int32 length;
  char * vendor;
  char * challenge;
  char * token_id;
  char * alg_id;
};

c_typedef struct _krb5_responder_otp_tokeninfo krb5_responder_otp_tokeninfo;

c_struct _krb5_responder_otp_challenge {
  char * service;
  krb5_responder_otp_tokeninfo * * tokeninfo;
};

c_typedef struct _krb5_responder_otp_challenge krb5_responder_otp_challenge;

c_proto krb5_error_code krb5_responder_otp_get_challenge(krb5_context ctx, krb5_responder_context rctx, krb5_responder_otp_challenge * * chl);

c_proto krb5_error_code krb5_responder_otp_set_answer(krb5_context ctx, krb5_responder_context rctx, size_t ti, const char * value, const char * pin);

c_proto void krb5_responder_otp_challenge_free(krb5_context ctx, krb5_responder_context rctx, krb5_responder_otp_challenge * chl);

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

c_proto void k5_buf_init_dynamic(struct k5buf * buf);

c_proto void k5_buf_add(struct k5buf * buf, const char * data);

c_proto void k5_buf_add_len(struct k5buf * buf, const void * data, size_t len);

c_proto void k5_buf_add_fmt(struct k5buf * buf, const char * fmt, ...);

c_proto char * k5_buf_cstring(struct k5buf * buf);

c_proto void * k5_buf_get_space(struct k5buf * buf, size_t len);

c_proto void k5_buf_free(struct k5buf * buf);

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

c_proto krb5_error_code krb5_encrypt_helper(krb5_context context, const krb5_keyblock * key, krb5_keyusage keyusage, const krb5_data * plain, krb5_enc_data * cipher);

c_struct _krb5_otp_tokeninfo {
  krb5_flags flags;
  krb5_data vendor;
  krb5_data challenge;
  krb5_int32 length;
  krb5_int32 format;
  krb5_data token_id;
  krb5_data alg_id;
  krb5_algorithm_identifier * * supported_hash_alg;
  krb5_int32 iteration_count;
};

c_typedef struct _krb5_otp_tokeninfo krb5_otp_tokeninfo;

c_struct _krb5_pa_otp_challenge {
  krb5_data nonce;
  krb5_data service;
  krb5_otp_tokeninfo * * tokeninfo;
  krb5_data salt;
  krb5_data s2kparams;
};

c_typedef struct _krb5_pa_otp_challenge krb5_pa_otp_challenge;

c_struct _krb5_pa_otp_req {
  krb5_int32 flags;
  krb5_data nonce;
  krb5_enc_data enc_data;
  krb5_algorithm_identifier * hash_alg;
  krb5_int32 iteration_count;
  krb5_data otp_value;
  krb5_data pin;
  krb5_data challenge;
  krb5_timestamp time;
  krb5_data counter;
  krb5_int32 format;
  krb5_data token_id;
  krb5_data alg_id;
  krb5_data vendor;
};

c_typedef struct _krb5_pa_otp_req krb5_pa_otp_req;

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

c_proto krb5_error_code krb5int_copy_data_contents(krb5_context arg0, const krb5_data * arg1, krb5_data * arg2);

c_proto void k5_free_otp_tokeninfo(krb5_context context, krb5_otp_tokeninfo * val);

c_proto void k5_free_pa_otp_challenge(krb5_context context, krb5_pa_otp_challenge * val);

c_proto void k5_free_pa_otp_req(krb5_context context, krb5_pa_otp_req * val);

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

c_proto krb5_error_code encode_krb5_pa_otp_req(const krb5_pa_otp_req * arg0, krb5_data * * arg1);

c_proto krb5_error_code encode_krb5_pa_otp_enc_req(const krb5_data * arg0, krb5_data * * arg1);

c_proto krb5_error_code decode_krb5_pa_otp_challenge(const krb5_data * arg0, krb5_pa_otp_challenge * * arg1);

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

c_fwd struct k5_json_array_st;

c_typedef struct k5_json_array_st * k5_json_array;

c_proto int k5_json_array_create(k5_json_array * val_out);

c_proto size_t k5_json_array_length(k5_json_array array);

c_proto int k5_json_array_add(k5_json_array array, k5_json_value val);

c_proto k5_json_value k5_json_array_get(k5_json_array array, size_t idx);

c_fwd struct k5_json_object_st;

c_typedef struct k5_json_object_st * k5_json_object;

c_proto int k5_json_object_create(k5_json_object * val_out);

c_proto int k5_json_object_set(k5_json_object obj, const char * key, k5_json_value val);

c_proto k5_json_value k5_json_object_get(k5_json_object obj, const char * key);

c_fwd struct k5_json_string_st;

c_typedef struct k5_json_string_st * k5_json_string;

c_proto int k5_json_string_create(const char * cstring, k5_json_string * val_out);

c_proto int k5_json_string_create_len(const void * data, size_t len, k5_json_string * val_out);

c_proto const char * k5_json_string_utf8(k5_json_string string);

c_fwd struct k5_json_number_st;

c_typedef struct k5_json_number_st * k5_json_number;

c_proto int k5_json_number_create(long long number, k5_json_number * val_out);

c_proto long long k5_json_number_value(k5_json_number number);

c_proto int k5_json_encode(k5_json_value val, char * * json_out);

c_proto int k5_json_decode(const char * str, k5_json_value * val_out);

c_proto krb5_error_code clpreauth_otp_initvt(krb5_context context, int maj_ver, int min_ver, krb5_plugin_vtable vtable);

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

c_pp "extern int isalnum(int) __attribute__((nothrow));"
c_proto extern int isalnum(int arg0);

c_pp "extern int isdigit(int) __attribute__((nothrow));"
c_proto extern int isdigit(int arg0);

c_pp "extern int isxdigit(int) __attribute__((nothrow));"
c_proto extern int isxdigit(int arg0);

c_global static krb5_preauthtype otp_client_supported_pa_types[2] = { 141, 0 };

c_fn static void free_tokeninfo(krb5_responder_otp_tokeninfo * ti) {
  if (ti == ((void *)0))
    return;
  free(ti->alg_id);
  free(ti->challenge);
  free(ti->token_id);
  free(ti->vendor);
  free(ti);
}

c_fn static krb5_error_code codec_value_to_string(k5_json_object obj, const char * key, char * * string) {
  k5_json_value val;
  char * str;
  val = k5_json_object_get(obj, key);
  if (val == ((void *)0))
    return 2;
  if (k5_json_get_tid(val) != 131)
    return 22;
  str = strdup(k5_json_string_utf8(val));
  if (str == ((void *)0))
    return 12;
  *string = str;
  return 0;
}

c_fn static krb5_error_code codec_value_to_data(k5_json_object obj, const char * key, krb5_data * data) {
  krb5_error_code retval;
  char * tmp;
  retval = codec_value_to_string(obj, key, &tmp);
  if (retval != 0)
    return retval;
  *data = string2data(tmp);
  return 0;
}

c_fn static krb5_error_code codec_data_to_value(krb5_data * data, k5_json_object obj, const char * key) {
  krb5_error_code retval;
  k5_json_string str;
  if (data->data == ((void *)0))
    return 0;
  retval = k5_json_string_create_len(data->data, data->length, &str);
  if (retval)
    return retval;
  retval = k5_json_object_set(obj, key, str);
  k5_json_release(str);
  return retval;
}

c_fn static krb5_error_code codec_value_to_int32(k5_json_object obj, const char * key, krb5_int32 * int32) {
  k5_json_value val;
  val = k5_json_object_get(obj, key);
  if (val == ((void *)0))
    return 2;
  if (k5_json_get_tid(val) != 0)
    return 22;
  *int32 = k5_json_number_value(val);
  return 0;
}

c_fn static krb5_error_code codec_int32_to_value(krb5_int32 int32, k5_json_object obj, const char * key) {
  krb5_error_code retval;
  k5_json_number num;
  if (int32 == -1)
    return 0;
  retval = k5_json_number_create(int32, &num);
  if (retval)
    return retval;
  retval = k5_json_object_set(obj, key, num);
  k5_json_release(num);
  return retval;
}

c_fn static krb5_error_code codec_encode_tokeninfo(krb5_otp_tokeninfo * ti, k5_json_object * out) {
  krb5_error_code retval;
  k5_json_object obj;
  krb5_flags flags;
  retval = k5_json_object_create(&obj);
  if (retval != 0)
    goto error;
  flags = 1;
  if (ti->flags & 268435456) {
    flags |= 2;
    if (ti->flags & 33554432)
      flags |= 4;
  }
  if (ti->flags & 1073741824)
    flags |= 4;
  retval = codec_int32_to_value(flags, obj, "flags");
  if (retval != 0)
    goto error;
  retval = codec_data_to_value(&ti->vendor, obj, "vendor");
  if (retval != 0)
    goto error;
  retval = codec_data_to_value(&ti->challenge, obj, "challenge");
  if (retval != 0)
    goto error;
  retval = codec_int32_to_value(ti->length, obj, "length");
  if (retval != 0)
    goto error;
  if (ti->format != 4 && ti->format != 3) {
    retval = codec_int32_to_value(ti->format, obj, "format");
    if (retval != 0)
      goto error;
  }
  retval = codec_data_to_value(&ti->token_id, obj, "tokenID");
  if (retval != 0)
    goto error;
  retval = codec_data_to_value(&ti->alg_id, obj, "algID");
  if (retval != 0)
    goto error;
  *out = obj;
  return 0;
  error:
  k5_json_release(obj);
  return retval;
}

c_fn static krb5_error_code codec_encode_challenge(krb5_context ctx, krb5_pa_otp_challenge * chl, char * * json) {
  k5_json_object obj = ((void *)0);
  k5_json_object tmp = ((void *)0);
  k5_json_string str = ((void *)0);
  k5_json_array arr = ((void *)0);
  krb5_error_code retval;
  size_t i;
  retval = k5_json_object_create(&obj);
  if (retval != 0)
    goto cleanup;
  if (chl->service.data) {
    retval = k5_json_string_create_len(chl->service.data, chl->service.length, &str);
    if (retval != 0)
      goto cleanup;
    retval = k5_json_object_set(obj, "service", str);
    k5_json_release(str);
    if (retval != 0)
      goto cleanup;
  }
  retval = k5_json_array_create(&arr);
  if (retval != 0)
    goto cleanup;
  for (i = 0; chl->tokeninfo[i] != ((void *)0); i++) {
    retval = codec_encode_tokeninfo(chl->tokeninfo[i], &tmp);
    if (retval != 0)
      goto cleanup;
    retval = k5_json_array_add(arr, tmp);
    k5_json_release(tmp);
    if (retval != 0)
      goto cleanup;
  }
  retval = k5_json_object_set(obj, "tokenInfo", arr);
  if (retval != 0)
    goto cleanup;
  retval = k5_json_encode(obj, json);
  if (retval)
    goto cleanup;
  cleanup:
  k5_json_release(arr);
  k5_json_release(obj);
  return retval;
}

c_fn static krb5_responder_otp_tokeninfo * codec_decode_tokeninfo(k5_json_object obj) {
  krb5_responder_otp_tokeninfo * ti = ((void *)0);
  krb5_error_code retval;
  ti = calloc(1, (sizeof(krb5_responder_otp_tokeninfo)));
  if (ti == ((void *)0))
    goto error;
  retval = codec_value_to_int32(obj, "flags", &ti->flags);
  if (retval != 0)
    goto error;
  retval = codec_value_to_string(obj, "vendor", &ti->vendor);
  if (retval != 0 && retval != 2)
    goto error;
  retval = codec_value_to_string(obj, "challenge", &ti->challenge);
  if (retval != 0 && retval != 2)
    goto error;
  retval = codec_value_to_int32(obj, "length", &ti->length);
  if (retval == 2)
    ti->length = -1;
  else
    if (retval != 0)
      goto error;
  retval = codec_value_to_int32(obj, "format", &ti->format);
  if (retval == 2)
    ti->format = -1;
  else
    if (retval != 0)
      goto error;
  retval = codec_value_to_string(obj, "tokenID", &ti->token_id);
  if (retval != 0 && retval != 2)
    goto error;
  retval = codec_value_to_string(obj, "algID", &ti->alg_id);
  if (retval != 0 && retval != 2)
    goto error;
  return ti;
  error:
  free_tokeninfo(ti);
  return ((void *)0);
}

c_fn static krb5_responder_otp_challenge * codec_decode_challenge(krb5_context ctx, const char * json) {
  krb5_responder_otp_challenge * chl = ((void *)0);
  k5_json_value obj = ((void *)0);
  k5_json_value arr = ((void *)0);
  k5_json_value tmp = ((void *)0);
  krb5_error_code retval;
  size_t i;
  retval = k5_json_decode(json, &obj);
  if (retval != 0)
    goto error;
  if (k5_json_get_tid(obj) != 130)
    goto error;
  arr = k5_json_object_get(obj, "tokenInfo");
  if (arr == ((void *)0))
    goto error;
  if (k5_json_get_tid(arr) != 129)
    goto error;
  chl = calloc(1, (sizeof(krb5_responder_otp_challenge)));
  if (chl == ((void *)0))
    goto error;
  chl->tokeninfo = calloc(k5_json_array_length(arr) + 1, (sizeof(krb5_responder_otp_tokeninfo *)));
  if (chl->tokeninfo == ((void *)0))
    goto error;
  retval = codec_value_to_string(obj, "service", &chl->service);
  if (retval != 0 && retval != 2)
    goto error;
  for (i = 0; i < k5_json_array_length(arr); i++) {
    tmp = k5_json_array_get(arr, i);
    if (k5_json_get_tid(tmp) != 130)
      goto error;
    chl->tokeninfo[i] = codec_decode_tokeninfo(tmp);
    if (chl->tokeninfo[i] == ((void *)0))
      goto error;
  }
  k5_json_release(obj);
  return chl;
  error:
  if (chl != ((void *)0)) {
    for (i = 0; chl->tokeninfo != ((void *)0) && chl->tokeninfo[i] != ((void *)0); i++)
      free_tokeninfo(chl->tokeninfo[i]);
    free(chl->service);
    free(chl->tokeninfo);
    free(chl);
  }
  k5_json_release(obj);
  return ((void *)0);
}

c_fn static krb5_error_code codec_decode_answer(krb5_context context, const char * answer, krb5_otp_tokeninfo * * tis, krb5_otp_tokeninfo * * ti, krb5_data * value, krb5_data * pin) {
  krb5_error_code retval;
  k5_json_value val = ((void *)0);
  krb5_int32 indx;
  krb5_data tmp = empty_data();
  size_t i;
  if (answer == ((void *)0))
    return 74;
  retval = k5_json_decode(answer, &val);
  if (retval != 0)
    goto cleanup;
  if (k5_json_get_tid(val) != 130) {
    retval = 22;
    goto cleanup;
  }
  retval = codec_value_to_int32(val, "tokeninfo", &indx);
  if (retval != 0)
    goto cleanup;
  for (i = 0; tis[i] != ((void *)0); i++) {
    if (i == (size_t)indx) {
      retval = codec_value_to_data(val, "value", &tmp);
      if (retval != 0 && retval != 2)
        goto cleanup;
      retval = codec_value_to_data(val, "pin", pin);
      if (retval != 0 && retval != 2) {
        krb5_free_data_contents(context, &tmp);
        goto cleanup;
      }
      *value = tmp;
      *ti = tis[i];
      retval = 0;
      goto cleanup;
    }
  }
  retval = 22;
  cleanup:
  k5_json_release(val);
  return retval;
}

c_fn static krb5_error_code encrypt_nonce(krb5_context ctx, krb5_keyblock * key, const krb5_pa_otp_challenge * chl, krb5_pa_otp_req * req) {
  krb5_error_code retval;
  krb5_enc_data encdata;
  krb5_data * er;
  retval = encode_krb5_pa_otp_enc_req(&chl->nonce, &er);
  if (retval != 0)
    return retval;
  retval = krb5_encrypt_helper(ctx, key, 45, er, &encdata);
  krb5_free_data(ctx, er);
  if (retval != 0)
    return retval;
  req->enc_data = encdata;
  return 0;
}

c_typedef int (*c2lean_fp_1)(int);

c_fn static int otpvalue_matches_tokeninfo(const char * otpvalue, krb5_otp_tokeninfo * ti) {
  c2lean_fp_1 table[3] = { isdigit, isxdigit, isalnum };
  if (otpvalue == ((void *)0) || ti == ((void *)0))
    return 0;
  if (ti->length >= 0 && strlen(otpvalue) != (size_t)ti->length)
    return 0;
  if (ti->format >= 0 && ti->format < 3) {
    while (*otpvalue) {
      if (!(*table[ti->format])((unsigned char)*otpvalue++))
        return 0;
    }
  }
  return 1;
}

c_fn static krb5_error_code doprompt(krb5_context context, krb5_prompter_fct prompter, void * prompter_data, const char * banner, const char * prompttxt, char * out, size_t len) {
  krb5_prompt prompt;
  krb5_data prompt_reply;
  krb5_error_code retval;
  krb5_prompt_type prompt_type = 4;
  if (prompter == ((void *)0))
    return 5;
  if (prompttxt == ((void *)0) || out == ((void *)0))
    return 22;
  memset(out, 0, len);
  prompt_reply = make_data(out, len);
  prompt.reply = &prompt_reply;
  prompt.prompt = (char *)prompttxt;
  prompt.hidden = 1;
  k5_set_prompt_types(context, &prompt_type);
  retval = (*prompter)(context, prompter_data, ((void *)0), banner, 1, &prompt);
  k5_set_prompt_types(context, ((void *)0));
  if (retval != 0)
    return retval;
  return 0;
}

c_fn static krb5_error_code prompt_for_tokeninfo(krb5_context context, krb5_prompter_fct prompter, void * prompter_data, krb5_otp_tokeninfo * * tis, krb5_otp_tokeninfo * * out_ti) {
  char response[1024];
  char * prompt;
  krb5_otp_tokeninfo * ti = ((void *)0);
  krb5_error_code retval = 0;
  struct k5buf buf;
  size_t i = 0;
  size_t j = 0;
  k5_buf_init_dynamic(&buf);
  k5_buf_add(&buf, dcgettext("mit-krb5", "Please choose from the following:\x0a", 5));
  for (i = 0; tis[i] != ((void *)0); i++) {
    k5_buf_add_fmt(&buf, "\x09%ld. %s ", (long)(i + 1), dcgettext("mit-krb5", "Vendor:", 5));
    k5_buf_add_len(&buf, tis[i]->vendor.data, tis[i]->vendor.length);
    k5_buf_add(&buf, "\x0a");
  }
  prompt = k5_buf_cstring(&buf);
  if (prompt == ((void *)0))
    return 12;
  do {
    retval = doprompt(context, prompter, prompter_data, prompt, dcgettext("mit-krb5", "Enter #", 5), response, (sizeof((response))));
    if (retval != 0)
      goto cleanup;
    (*__errno_location()) = 0;
    j = strtoul(response, ((void *)0), 0);
    if ((*__errno_location()) != 0) {
      retval = (*__errno_location());
      goto cleanup;
    }
    if (j < 1 || j > i)
      continue;
    ti = tis[.-j];
  } while (ti == ((void *)0));
  *out_ti = ti;
  cleanup:
  k5_buf_free(&buf);
  return retval;
}

c_fn static krb5_error_code make_challenge(const krb5_otp_tokeninfo * ti, char * * challenge) {
  if (challenge == ((void *)0))
    return 22;
  *challenge = ((void *)0);
  if (ti == ((void *)0) || ti->challenge.data == ((void *)0))
    return 0;
  if (asprintf(challenge, "%s %.*s\x0a", dcgettext("mit-krb5", "OTP Challenge:", 5), ti->challenge.length, ti->challenge.data) < 0)
    return 12;
  return 0;
}

c_fn static inline krb5_error_code collect_pin(krb5_context context, krb5_prompter_fct prompter, void * prompter_data, const krb5_otp_tokeninfo * ti, krb5_data * out_pin) {
  krb5_error_code retval;
  char otppin[1024];
  krb5_flags collect;
  krb5_data pin;
  collect = ti->flags & (268435456 | 33554432);
  if (collect == 0) {
    *out_pin = empty_data();
    return 0;
  }
  retval = doprompt(context, prompter, prompter_data, ((void *)0), dcgettext("mit-krb5", "OTP Token PIN", 5), otppin, (sizeof((otppin))));
  if (retval != 0)
    return retval;
  pin = make_data(strdup(otppin), strlen(otppin));
  if (pin.data == ((void *)0))
    return 12;
  *out_pin = pin;
  return 0;
}

c_fn static krb5_error_code make_request(krb5_context ctx, krb5_otp_tokeninfo * ti, const krb5_data * value, const krb5_data * pin, krb5_pa_otp_req * * out_req) {
  krb5_pa_otp_req * req = ((void *)0);
  krb5_error_code retval = 0;
  if (ti == ((void *)0))
    return 0;
  if (ti->format == 4)
    return 95;
  req = calloc(1, (sizeof(krb5_pa_otp_req)));
  if (req == ((void *)0))
    return 12;
  req->flags = ti->flags & 1073741824;
  retval = krb5int_copy_data_contents(ctx, &ti->vendor, &req->vendor);
  if (retval != 0)
    goto error;
  req->format = ti->format;
  retval = krb5int_copy_data_contents(ctx, &ti->token_id, &req->token_id);
  if (retval != 0)
    goto error;
  retval = krb5int_copy_data_contents(ctx, &ti->alg_id, &req->alg_id);
  if (retval != 0)
    goto error;
  retval = krb5int_copy_data_contents(ctx, value, &req->otp_value);
  if (retval != 0)
    goto error;
  if (ti->flags & 268435456) {
    if (ti->flags & 33554432) {
      if (pin == ((void *)0) || pin->data == ((void *)0)) {
        retval = 22;
        goto error;
      }
      retval = krb5int_copy_data_contents(ctx, pin, &req->pin);
      if (retval != 0)
        goto error;
    } else
      if (pin != ((void *)0) && pin->data != ((void *)0)) {
        krb5_free_data_contents(ctx, &req->otp_value);
        retval = asprintf(&req->otp_value.data, "%.*s%.*s", pin->length, pin->data, value->length, value->data);
        if (retval < 0) {
          retval = 12;
          req->otp_value = empty_data();
          goto error;
        }
        req->otp_value.length = req->pin.length + req->otp_value.length;
      }
  }
  *out_req = req;
  return 0;
  error:
  k5_free_pa_otp_req(ctx, req);
  return retval;
}

c_fn static inline krb5_error_code filter_tokeninfos(krb5_context context, const char * otpvalue, krb5_otp_tokeninfo * * tis, krb5_otp_tokeninfo * * * out_filtered, krb5_otp_tokeninfo * * out_ti) {
  krb5_otp_tokeninfo * * filtered;
  size_t i = 0;
  size_t j = 0;
  while (tis[i] != ((void *)0))
    i++;
  filtered = calloc(i + 1, (sizeof(const krb5_otp_tokeninfo *)));
  if (filtered == ((void *)0))
    return 12;
  for (i = 0, j = 0; tis[i] != ((void *)0); i++) {
    if (otpvalue_matches_tokeninfo(otpvalue, tis[i]))
      filtered[j++] = tis[i];
  }
  if (filtered[0] == ((void *)0)) {
    free(filtered);
    krb5_set_error_message(context, (-1765328174L), dcgettext("mit-krb5", "OTP value doesn't match any token formats", 5));
    return (-1765328174L);
  }
  if (filtered[1] == ((void *)0)) {
    *out_ti = filtered[0];
    *out_filtered = ((void *)0);
    free(filtered);
    return 0;
  }
  *out_ti = ((void *)0);
  *out_filtered = filtered;
  return 0;
}

c_fn static krb5_error_code prompt_for_token(krb5_context context, krb5_prompter_fct prompter, void * prompter_data, krb5_otp_tokeninfo * * tis, krb5_otp_tokeninfo * * out_ti, krb5_data * out_value, krb5_data * out_pin) {
  krb5_otp_tokeninfo * * filtered = ((void *)0);
  krb5_otp_tokeninfo * ti = ((void *)0);
  krb5_error_code retval;
  size_t i;
  size_t challengers = 0;
  char * challenge = ((void *)0);
  char otpvalue[1024];
  krb5_data value;
  krb5_data pin;
  memset(otpvalue, 0, (sizeof((otpvalue))));
  if (tis == ((void *)0) || tis[0] == ((void *)0) || out_ti == ((void *)0))
    return 22;
  for (i = 0; tis[i] != ((void *)0); i++) {
    if (tis[i]->challenge.data != ((void *)0))
      challengers++;
  }
  if (i == 1)
    ti = tis[0];
  if (challengers > 0) {
    if (ti == ((void *)0)) {
      retval = prompt_for_tokeninfo(context, prompter, prompter_data, tis, &ti);
      if (retval != 0)
        return retval;
    }
    retval = make_challenge(ti, &challenge);
    if (retval != 0)
      return retval;
  }
  retval = doprompt(context, prompter, prompter_data, challenge, dcgettext("mit-krb5", "Enter OTP Token Value", 5), otpvalue, (sizeof((otpvalue))));
  free(challenge);
  if (retval != 0)
    return retval;
  if (ti == ((void *)0)) {
    retval = filter_tokeninfos(context, otpvalue, tis, &filtered, &ti);
    if (retval != 0)
      return retval;
    if (filtered != ((void *)0)) {
      retval = prompt_for_tokeninfo(context, prompter, prompter_data, filtered, &ti);
      free(filtered);
      if (retval != 0)
        return retval;
    }
  }
  ((void)(sizeof((__assert_single_arg(ti != ((void *)0))))), __c_stmt_expr({ if (ti != ((void *)0)) { } else __assert_fail("ti != NULL", "preauth_otp.c", 800, __PRETTY_FUNCTION__); }));
  value = make_data(strdup(otpvalue), strlen(otpvalue));
  if (value.data == ((void *)0))
    return 12;
  retval = collect_pin(context, prompter, prompter_data, ti, &pin);
  if (retval != 0) {
    krb5_free_data_contents(context, &value);
    return retval;
  }
  *out_value = value;
  *out_pin = pin;
  *out_ti = ti;
  return 0;
}

c_fn static krb5_error_code set_pa_data(const krb5_pa_otp_req * req, krb5_pa_data * * * pa_data_out) {
  krb5_pa_data * * out = ((void *)0);
  krb5_data * tmp;
  out = calloc(2, (sizeof(krb5_pa_data *)));
  if (out == ((void *)0))
    goto error;
  out[0] = calloc(1, (sizeof(krb5_pa_data)));
  out[1] = ((void *)0);
  if (out[0] == ((void *)0))
    goto error;
  memset(out[0], 0, (sizeof(krb5_pa_data)));
  out[0]->pa_type = 142;
  if (encode_krb5_pa_otp_req(req, &tmp) != 0)
    goto error;
  out[0]->contents = (krb5_octet *)tmp->data;
  out[0]->length = tmp->length;
  free(tmp);
  *pa_data_out = out;
  return 0;
  error:
  if (out != ((void *)0)) {
    free(out[0]);
    free(out);
  }
  return 12;
}

c_fn static krb5_boolean is_printable_string(const krb5_data * data) {
  unsigned int i;
  if (data == ((void *)0))
    return 0;
  for (i = 0; i < data->length; i++) {
    if (!((*__ctype_b_loc())[(int)(((unsigned char)data->data[i]))] & (unsigned short)_ISprint))
      return 0;
  }
  return 1;
}

c_fn static krb5_boolean is_tokeninfo_supported(krb5_otp_tokeninfo * ti) {
  krb5_flags supported_flags = 268435456 | 134217728 | 33554432;
  if (ti->flags & ~supported_flags)
    return 0;
  if (ti->supported_hash_alg != ((void *)0) || ti->iteration_count >= 0)
    return 0;
  if (!is_printable_string(&ti->vendor))
    return 0;
  if (!is_printable_string(&ti->challenge))
    return 0;
  if (ti->format == 4)
    return 0;
  return 1;
}

c_fn static krb5_error_code filter_supported_tokeninfos(krb5_context context, krb5_otp_tokeninfo * * tis) {
  size_t i;
  size_t j;
  for (i = 0, j = 0; tis[i] != ((void *)0); i++) {
    if (!is_tokeninfo_supported(tis[i]))
      k5_free_otp_tokeninfo(context, tis[i]);
    else
      tis[j++] = tis[i];
  }
  tis[j] = ((void *)0);
  if (tis[0] != ((void *)0))
    return 0;
  krb5_set_error_message(context, (-1765328174L), dcgettext("mit-krb5", "No supported tokens", 5));
  return (-1765328174L);
}

c_fn static krb5_error_code filter_config_tokeninfos(krb5_context context, krb5_clpreauth_callbacks cb, krb5_clpreauth_rock rock, krb5_otp_tokeninfo * * tis) {
  krb5_otp_tokeninfo * match = ((void *)0);
  size_t i;
  size_t j;
  const char * vendor;
  const char * alg_id;
  const char * token_id;
  vendor = cb->get_cc_config(context, rock, "vendor");
  alg_id = cb->get_cc_config(context, rock, "algID");
  token_id = cb->get_cc_config(context, rock, "tokenID");
  for (i = 0; tis[i] != ((void *)0); i++) {
    if (vendor != ((void *)0) && tis[i]->vendor.length > 0 && !data_eq_string(tis[i]->vendor, vendor))
      continue;
    if (alg_id != ((void *)0) && tis[i]->alg_id.length > 0 && !data_eq_string(tis[i]->alg_id, alg_id))
      continue;
    if (token_id != ((void *)0) && tis[i]->token_id.length > 0 && !data_eq_string(tis[i]->token_id, token_id))
      continue;
    if (match != ((void *)0))
      return 0;
    match = tis[i];
  }
  if (match == ((void *)0))
    return 0;
  for (i = 0, j = 0; tis[i] != ((void *)0); i++) {
    if (tis[i] != match)
      k5_free_otp_tokeninfo(context, tis[i]);
    else
      tis[j++] = tis[i];
  }
  tis[j] = ((void *)0);
  return 0;
}

c_fn static void otp_client_request_init(krb5_context context, krb5_clpreauth_moddata moddata, krb5_clpreauth_modreq * modreq_out) {
  *modreq_out = calloc(1, (sizeof(krb5_pa_otp_challenge *)));
}

c_fn static krb5_error_code otp_client_prep_questions(krb5_context context, krb5_clpreauth_moddata moddata, krb5_clpreauth_modreq modreq, krb5_get_init_creds_opt * opt, krb5_clpreauth_callbacks cb, krb5_clpreauth_rock rock, krb5_kdc_req * request, krb5_data * encoded_request_body, krb5_data * encoded_previous_request, krb5_pa_data * pa_data) {
  krb5_pa_otp_challenge * chl;
  krb5_pa_otp_challenge * * chp = (krb5_pa_otp_challenge * *)modreq;
  krb5_error_code retval;
  krb5_data tmp;
  char * json;
  if (modreq == ((void *)0))
    return 12;
  k5_free_pa_otp_challenge(context, *chp);
  *chp = ((void *)0);
  tmp = make_data(pa_data->contents, pa_data->length);
  retval = decode_krb5_pa_otp_challenge(&tmp, chp);
  if (retval != 0)
    return retval;
  chl = *chp;
  retval = filter_supported_tokeninfos(context, chl->tokeninfo);
  if (retval != 0)
    return retval;
  retval = filter_config_tokeninfos(context, cb, rock, chl->tokeninfo);
  if (retval != 0)
    return retval;
  retval = codec_encode_challenge(context, chl, &json);
  if (retval != 0)
    return retval;
  retval = cb->ask_responder_question(context, rock, "otp", json);
  free(json);
  return retval;
}

c_fn static void save_config_tokeninfo(krb5_context context, krb5_clpreauth_callbacks cb, krb5_clpreauth_rock rock, krb5_otp_tokeninfo * ti) {
  char * tmp;
  if (ti->vendor.length > 0 && asprintf(&tmp, "%.*s", ti->vendor.length, ti->vendor.data) >= 0) {
    cb->set_cc_config(context, rock, "vendor", tmp);
    free(tmp);
  }
  if (ti->alg_id.length > 0 && asprintf(&tmp, "%.*s", ti->alg_id.length, ti->alg_id.data) >= 0) {
    cb->set_cc_config(context, rock, "algID", tmp);
    free(tmp);
  }
  if (ti->token_id.length > 0 && asprintf(&tmp, "%.*s", ti->token_id.length, ti->token_id.data) >= 0) {
    cb->set_cc_config(context, rock, "tokenID", tmp);
    free(tmp);
  }
}

c_fn static krb5_error_code otp_client_process(krb5_context context, krb5_clpreauth_moddata moddata, krb5_clpreauth_modreq modreq, krb5_get_init_creds_opt * opt, krb5_clpreauth_callbacks cb, krb5_clpreauth_rock rock, krb5_kdc_req * request, krb5_data * encoded_request_body, krb5_data * encoded_previous_request, krb5_pa_data * pa_data, krb5_prompter_fct prompter, void * prompter_data, krb5_pa_data * * * pa_data_out) {
  krb5_pa_otp_challenge * chl = ((void *)0);
  krb5_otp_tokeninfo * ti = ((void *)0);
  krb5_keyblock * as_key = ((void *)0);
  krb5_pa_otp_req * req = ((void *)0);
  krb5_error_code retval = 0;
  krb5_data value;
  krb5_data pin;
  const char * answer;
  if (modreq == ((void *)0))
    return 12;
  chl = *(krb5_pa_otp_challenge * *)modreq;
  *pa_data_out = ((void *)0);
  as_key = cb->fast_armor(context, rock);
  if (as_key == ((void *)0))
    return 2;
  pin = empty_data();
  value = empty_data();
  answer = cb->get_responder_answer(context, rock, "otp");
  retval = codec_decode_answer(context, answer, chl->tokeninfo, &ti, &value, &pin);
  if (retval != 0) {
    retval = prompt_for_token(context, prompter, prompter_data, chl->tokeninfo, &ti, &value, &pin);
    if (retval != 0)
      goto error;
  }
  retval = make_request(context, ti, &value, &pin, &req);
  if (retval != 0)
    goto error;
  save_config_tokeninfo(context, cb, rock, ti);
  retval = encrypt_nonce(context, as_key, chl, req);
  if (retval != 0)
    goto error;
  retval = cb->set_as_key(context, rock, as_key);
  if (retval != 0)
    goto error;
  retval = set_pa_data(req, pa_data_out);
  if (retval != 0)
    goto error;
  cb->disable_fallback(context, rock);
  error:
  krb5_free_data_contents(context, &value);
  krb5_free_data_contents(context, &pin);
  k5_free_pa_otp_req(context, req);
  return retval;
}

c_fn static void otp_client_request_fini(krb5_context context, krb5_clpreauth_moddata moddata, krb5_clpreauth_modreq modreq) {
  if (modreq == ((void *)0))
    return;
  k5_free_pa_otp_challenge(context, *(krb5_pa_otp_challenge * *)modreq);
  free(modreq);
}

c_fn krb5_error_code clpreauth_otp_initvt(krb5_context context, int maj_ver, int min_ver, krb5_plugin_vtable vtable) {
  krb5_clpreauth_vtable vt;
  if (maj_ver != 1)
    return (-1750600192L);
  vt = (krb5_clpreauth_vtable)vtable;
  vt->name = "otp";
  vt->pa_type_list = otp_client_supported_pa_types;
  vt->request_init = otp_client_request_init;
  vt->prep_questions = otp_client_prep_questions;
  vt->process = otp_client_process;
  vt->request_fini = otp_client_request_fini;
  vt->gic_opts = ((void *)0);
  return 0;
}

c_fn krb5_error_code krb5_responder_otp_get_challenge(krb5_context ctx, krb5_responder_context rctx, krb5_responder_otp_challenge * * chl) {
  const char * answer;
  krb5_responder_otp_challenge * challenge;
  answer = krb5_responder_get_challenge(ctx, rctx, "otp");
  if (answer == ((void *)0)) {
    *chl = ((void *)0);
    return 0;
  }
  challenge = codec_decode_challenge(ctx, answer);
  if (challenge == ((void *)0))
    return 12;
  *chl = challenge;
  return 0;
}

c_fn krb5_error_code krb5_responder_otp_set_answer(krb5_context ctx, krb5_responder_context rctx, size_t ti, const char * value, const char * pin) {
  krb5_error_code retval;
  k5_json_object obj = ((void *)0);
  k5_json_number num;
  k5_json_string str;
  char * tmp;
  retval = k5_json_object_create(&obj);
  if (retval != 0)
    goto error;
  retval = k5_json_number_create(ti, &num);
  if (retval != 0)
    goto error;
  retval = k5_json_object_set(obj, "tokeninfo", num);
  k5_json_release(num);
  if (retval != 0)
    goto error;
  if (value != ((void *)0)) {
    retval = k5_json_string_create(value, &str);
    if (retval != 0)
      goto error;
    retval = k5_json_object_set(obj, "value", str);
    k5_json_release(str);
    if (retval != 0)
      goto error;
  }
  if (pin != ((void *)0)) {
    retval = k5_json_string_create(pin, &str);
    if (retval != 0)
      goto error;
    retval = k5_json_object_set(obj, "pin", str);
    k5_json_release(str);
    if (retval != 0)
      goto error;
  }
  retval = k5_json_encode(obj, &tmp);
  if (retval != 0)
    goto error;
  k5_json_release(obj);
  retval = krb5_responder_set_answer(ctx, rctx, "otp", tmp);
  free(tmp);
  return retval;
  error:
  k5_json_release(obj);
  return retval;
}

c_fn void krb5_responder_otp_challenge_free(krb5_context ctx, krb5_responder_context rctx, krb5_responder_otp_challenge * chl) {
  size_t i;
  if (chl == ((void *)0))
    return;
  for (i = 0; chl->tokeninfo[i]; i++)
    free_tokeninfo(chl->tokeninfo[i]);
  free(chl->service);
  free(chl->tokeninfo);
  free(chl);
}

c_tu_end sourceTU

end Krb5.LibKrb5Krb.PreauthOtp
