import C99.DSL

set_option maxRecDepth 2000000
set_option maxHeartbeats 0

namespace Krb5.LibKrb5Krb.GetCreds

open C99

c_tu_begin sourceTU "src/lib/krb5/krb/get_creds.c"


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

c_proto krb5_boolean krb5_is_referral_realm(const krb5_data * r);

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

c_fwd struct _krb5_ccache;

c_typedef struct _krb5_ccache * krb5_ccache;

c_proto krb5_error_code krb5_cc_close(krb5_context context, krb5_ccache cache);

c_proto krb5_error_code krb5_cc_store_cred(krb5_context context, krb5_ccache cache, krb5_creds * creds);

c_proto krb5_error_code krb5_cc_retrieve_cred(krb5_context context, krb5_ccache cache, krb5_flags flags, krb5_creds * mcreds, krb5_creds * creds);

c_proto krb5_error_code krb5_get_credentials(krb5_context context, krb5_flags options, krb5_ccache ccache, krb5_creds * in_creds, krb5_creds * * out_creds);

c_proto krb5_boolean krb5_principal_compare_any_realm(krb5_context context, krb5_const_principal princ1, krb5_const_principal princ2);

c_proto krb5_error_code krb5_copy_creds(krb5_context context, const krb5_creds * incred, krb5_creds * * outcred);

c_proto krb5_error_code krb5_copy_principal(krb5_context context, krb5_const_principal inprinc, krb5_principal * outprinc);

c_proto krb5_error_code krb5_copy_authdata(krb5_context context, krb5_authdata *const * in_authdat, krb5_authdata * * * out);

c_proto krb5_error_code krb5_cc_dup(krb5_context context, krb5_ccache in, krb5_ccache * out);

c_proto krb5_error_code krb5_cc_get_config(krb5_context context, krb5_ccache id, krb5_const_principal principal, const char * key, krb5_data * data);

c_proto void krb5_free_principal(krb5_context context, krb5_principal val);

c_proto void krb5_free_authdata(krb5_context context, krb5_authdata * * val);

c_proto void krb5_free_creds(krb5_context context, krb5_creds * val);

c_proto void krb5_free_keyblock(krb5_context context, krb5_keyblock * val);

c_proto void krb5_free_data_contents(krb5_context context, krb5_data * val);

c_proto krb5_error_code krb5_timeofday(krb5_context context, krb5_timestamp * timeret);

c_proto krb5_error_code krb5_get_fallback_host_realm(krb5_context context, krb5_data * hdata, char * * * realmsp);

c_proto krb5_error_code krb5_free_host_realm(krb5_context context, char *const * realmlist);

c_fwd struct _krb5_tkt_creds_context;

c_typedef struct _krb5_tkt_creds_context * krb5_tkt_creds_context;

c_proto krb5_error_code krb5_tkt_creds_init(krb5_context context, krb5_ccache ccache, krb5_creds * creds, krb5_flags options, krb5_tkt_creds_context * ctx);

c_proto krb5_error_code krb5_tkt_creds_get(krb5_context context, krb5_tkt_creds_context ctx);

c_proto krb5_error_code krb5_tkt_creds_get_creds(krb5_context context, krb5_tkt_creds_context ctx, krb5_creds * creds);

c_proto void krb5_tkt_creds_free(krb5_context context, krb5_tkt_creds_context ctx);

c_proto krb5_error_code krb5_tkt_creds_step(krb5_context context, krb5_tkt_creds_context ctx, krb5_data * in, krb5_data * out, krb5_data * realm, unsigned int * flags);

c_proto krb5_error_code krb5_tkt_creds_get_times(krb5_context context, krb5_tkt_creds_context ctx, krb5_ticket_times * times);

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

c_proto krb5_error_code krb5int_copy_data_contents(krb5_context arg0, const krb5_data * arg1, krb5_data * arg2);

c_fwd struct plugin_file_handle;

c_struct plugin_dir_handle {
  struct plugin_file_handle * * files;
};

c_proto void krb5int_free_data_list(krb5_context context, krb5_data * data);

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

c_proto krb5_error_code krb5_get_tgs_ktypes(krb5_context arg0, krb5_const_principal arg1, krb5_enctype * * arg2);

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

c_proto krb5_error_code krb5int_tgtname(krb5_context context, const krb5_data * arg1, const krb5_data * arg2, krb5_principal * arg3);

c_proto krb5_error_code k5_get_cached_cred(krb5_context context, krb5_flags options, krb5_ccache ccache, krb5_creds * in_creds, krb5_creds * * creds_out);

c_typedef krb5_error_code (*k5_pacb_fn)(krb5_context, krb5_keyblock *, krb5_kdc_req *, void *);

c_proto krb5_error_code k5_make_tgs_req(krb5_context context, struct krb5int_fast_request_state * arg1, krb5_creds * tkt, krb5_flags kdcoptions, krb5_address *const * address, krb5_pa_data * * in_padata, krb5_creds * in_cred, k5_pacb_fn pacb_fn, void * pacb_data, krb5_data * req_asn1_out, krb5_timestamp * timestamp_out, krb5_int32 * nonce_out, krb5_keyblock * * subkey_out);

c_proto krb5_error_code krb5int_process_tgs_reply(krb5_context context, struct krb5int_fast_request_state * arg1, krb5_data * response_data, krb5_creds * tkt, krb5_flags kdcoptions, krb5_address *const * address, krb5_pa_data * * in_padata, krb5_creds * in_cred, krb5_timestamp timestamp, krb5_int32 nonce, krb5_keyblock * subkey, krb5_pa_data * * * out_padata, krb5_pa_data * * * out_enc_padata, krb5_creds * * out_cred);

c_proto krb5_error_code k5_copy_creds_contents(krb5_context arg0, const krb5_creds * arg1, krb5_creds * arg2);

c_proto krb5_error_code k5_client_realm_path(krb5_context context, const krb5_data * client, const krb5_data * server, krb5_data * * rpath_out);

c_proto krb5_error_code k5_get_proxy_cred_from_kdc(krb5_context context, krb5_flags options, krb5_ccache ccache, krb5_creds * in_creds, krb5_creds * * out_creds);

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

c_proto krb5_error_code k5_canonprinc(krb5_context context, struct canonprinc * iter, krb5_const_principal * princ_out);

c_fn static inline void free_canonprinc(struct canonprinc * iter) {
  free(iter->canonhost);
  free(iter->realm);
}

c_proto krb5_error_code k5_sendto_kdc(krb5_context context, const krb5_data * message, const krb5_data * realm, krb5_boolean use_primary, krb5_boolean no_udp, krb5_data * reply_out, struct kdclist * hist);

c_struct krb5int_fast_request_state {
  krb5_kdc_req fast_outer_request;
  krb5_keyblock * armor_key;
  krb5_fast_armor * armor;
  krb5_ui_4 fast_state_flags;
  krb5_ui_4 fast_options;
  krb5_int32 nonce;
};

c_proto krb5_error_code krb5int_fast_make_state(krb5_context context, struct krb5int_fast_request_state * * state);

c_proto void krb5int_fast_free_state(krb5_context context, struct krb5int_fast_request_state * state);

c_fn static krb5_error_code construct_matching_creds(krb5_context context, krb5_flags options, krb5_creds * in_creds, krb5_creds * mcreds, krb5_flags * fields) {
  krb5_error_code ret;
  if (!in_creds || !in_creds->server || !in_creds->client)
    return 22;
  memset(mcreds, 0, (sizeof(krb5_creds)));
  mcreds->magic = (-1760647408L);
  ret = krb5_timeofday(context, &mcreds->times.endtime);
  if (ret)
    return ret;
  mcreds->keyblock = in_creds->keyblock;
  mcreds->authdata = in_creds->authdata;
  mcreds->server = in_creds->server;
  mcreds->client = in_creds->client;
  *fields = 1 | 32 | 512;
  if (mcreds->keyblock.enctype) {
    krb5_enctype * ktypes;
    size_t i;
    *fields |= 256;
    ret = krb5_get_tgs_ktypes(context, mcreds->server, &ktypes);
    for (i = 0; ktypes[i]; i++)
      if (ktypes[i] == mcreds->keyblock.enctype)
        break;
    if (ktypes[i] == 0)
      ret = (-1765328184L);
    free(ktypes);
    if (ret)
      return ret;
  }
  if (options & (1 | 64)) {
    *fields |= 128;
    if (options & 1) {
      *fields |= 2;
      mcreds->is_skey = 1;
    }
    mcreds->second_ticket = in_creds->second_ticket;
    if (!in_creds->second_ticket.length)
      return (-1765328182L);
  }
  if (options & 64)
    mcreds->client = ((void *)0);
  return 0;
}

c_fn static krb5_error_code cache_get(krb5_context context, krb5_ccache ccache, krb5_flags flags, krb5_creds * in_creds, krb5_creds * * out_creds) {
  krb5_error_code code;
  krb5_creds * creds;
  *out_creds = ((void *)0);
  creds = malloc((sizeof((*creds))));
  if (creds == ((void *)0))
    return 12;
  code = krb5_cc_retrieve_cred(context, ccache, flags, in_creds, creds);
  if (code != 0) {
    free(creds);
    return code;
  }
  *out_creds = creds;
  return 0;
}

c_fn krb5_error_code k5_get_cached_cred(krb5_context context, krb5_flags options, krb5_ccache ccache, krb5_creds * in_creds, krb5_creds * * creds_out) {
  krb5_error_code code;
  krb5_creds mcreds;
  krb5_flags fields;
  *creds_out = ((void *)0);
  code = construct_matching_creds(context, options, in_creds, &mcreds, &fields);
  if (code)
    return code;
  return cache_get(context, ccache, fields, &mcreds, creds_out);
}

c_enum state {
  STATE_BEGIN,
  STATE_GET_TGT,
  STATE_GET_TGT_OFFPATH,
  STATE_REFERRALS,
  STATE_NON_REFERRAL,
  STATE_COMPLETE
};

c_struct _krb5_tkt_creds_context {
  enum state state;
  enum state getting_tgt_for;
  krb5_creds * in_creds;
  krb5_principal client;
  krb5_principal server;
  krb5_principal req_server;
  krb5_ccache ccache;
  krb5_data start_realm;
  krb5_flags req_options;
  krb5_flags req_kdcopt;
  krb5_authdata * * authdata;
  struct canonprinc iter;
  krb5_boolean referral_req;
  krb5_creds * cur_tgt;
  krb5_data * realms_seen;
  krb5_principal tgt_princ;
  krb5_creds tgt_in_creds;
  krb5_creds * tgs_in_creds;
  krb5_timestamp timestamp;
  krb5_int32 nonce;
  int kdcopt;
  krb5_keyblock * subkey;
  krb5_data previous_request;
  struct krb5int_fast_request_state * fast_state;
  krb5_data * realm_path;
  const krb5_data * last_realm;
  const krb5_data * cur_realm;
  const krb5_data * next_realm;
  unsigned int offpath_count;
  unsigned int referral_count;
  krb5_creds * reply_creds;
  krb5_error_code reply_code;
  krb5_data * caller_out;
  krb5_data * caller_realm;
  unsigned int * caller_flags;
};

c_proto static krb5_error_code begin_get_tgt(krb5_context context, krb5_tkt_creds_context ctx);

c_fn static krb5_error_code set_caller_request(krb5_context context, krb5_tkt_creds_context ctx) {
  krb5_error_code code;
  const krb5_data * req = &ctx->previous_request;
  const krb5_data * realm = &ctx->cur_tgt->server->data[1];
  krb5_data out_copy = empty_data();
  krb5_data realm_copy = empty_data();
  code = krb5int_copy_data_contents(context, req, &out_copy);
  if (code != 0)
    goto cleanup;
  code = krb5int_copy_data_contents(context, realm, &realm_copy);
  if (code != 0)
    goto cleanup;
  *ctx->caller_out = out_copy;
  *ctx->caller_realm = realm_copy;
  *ctx->caller_flags = 1;
  return 0;
  cleanup:
  krb5_free_data_contents(context, &out_copy);
  krb5_free_data_contents(context, &realm_copy);
  return code;
}

c_fn static krb5_error_code make_request(krb5_context context, krb5_tkt_creds_context ctx, int extra_options) {
  krb5_error_code code;
  krb5_data request = empty_data();
  ctx->kdcopt = extra_options | (ctx->cur_tgt->ticket_flags & 1417674752);
  if (!krb5_c_valid_enctype(ctx->cur_tgt->keyblock.enctype))
    return (-1765328234L);
  krb5int_fast_free_state(context, ctx->fast_state);
  ctx->fast_state = ((void *)0);
  code = krb5int_fast_make_state(context, &ctx->fast_state);
  if (code)
    return code;
  krb5_free_keyblock(context, ctx->subkey);
  ctx->subkey = ((void *)0);
  code = k5_make_tgs_req(context, ctx->fast_state, ctx->cur_tgt, ctx->kdcopt, ctx->cur_tgt->addresses, ((void *)0), ctx->tgs_in_creds, ((void *)0), ((void *)0), &request, &ctx->timestamp, &ctx->nonce, &ctx->subkey);
  if (code != 0)
    return code;
  krb5_free_data_contents(context, &ctx->previous_request);
  ctx->previous_request = request;
  return set_caller_request(context, ctx);
}

c_fn static krb5_error_code make_request_for_tgt(krb5_context context, krb5_tkt_creds_context ctx, const krb5_data * realm) {
  krb5_error_code code;
  krb5_free_principal(context, ctx->tgt_princ);
  ctx->tgt_princ = ((void *)0);
  code = krb5int_tgtname(context, realm, &ctx->cur_tgt->server->data[1], &ctx->tgt_princ);
  if (code != 0)
    return code;
  do {
    if (context->trace_callback != ((void *)0))
      krb5int_trace(context, "Requesting TGT {princ} using TGT {princ}", ctx->tgt_princ, ctx->cur_tgt->server);
  } while (0);
  memset(&ctx->tgt_in_creds, 0, (sizeof((ctx->tgt_in_creds))));
  ctx->tgt_in_creds.client = ctx->client;
  ctx->tgt_in_creds.server = ctx->tgt_princ;
  ctx->tgs_in_creds = &ctx->tgt_in_creds;
  code = make_request(context, ctx, 0);
  return code;
}

c_fn static krb5_error_code make_request_for_service(krb5_context context, krb5_tkt_creds_context ctx, krb5_boolean referral) {
  krb5_error_code code;
  int extra_options;
  do {
    if (context->trace_callback != ((void *)0))
      krb5int_trace(context, "Requesting tickets for {princ}, referrals {str}", ctx->server, (referral) ? "on" : "off");
  } while (0);
  extra_options = ctx->req_kdcopt;
  if (ctx->in_creds->second_ticket.length != 0)
    extra_options |= 8;
  if (referral)
    extra_options |= 65536;
  if (referral)
    context->use_conf_ktypes = 1;
  ctx->tgs_in_creds = ctx->in_creds;
  code = make_request(context, ctx, extra_options);
  if (referral)
    context->use_conf_ktypes = 0;
  return code;
}

c_fn static krb5_error_code get_creds_from_tgs_reply(krb5_context context, krb5_tkt_creds_context ctx, krb5_data * reply) {
  krb5_error_code code;
  krb5_free_creds(context, ctx->reply_creds);
  ctx->reply_creds = ((void *)0);
  code = krb5int_process_tgs_reply(context, ctx->fast_state, reply, ctx->cur_tgt, ctx->kdcopt, ctx->cur_tgt->addresses, ((void *)0), ctx->tgs_in_creds, ctx->timestamp, ctx->nonce, ctx->subkey, ((void *)0), ((void *)0), &ctx->reply_creds);
  if (code == (-1765328332L)) {
    code = set_caller_request(context, ctx);
    if (code != 0)
      return code;
    return (-1765328332L);
  }
  do {
    if (context->trace_callback != ((void *)0))
      krb5int_trace(context, "TGS request result: {kerr}", code);
  } while (0);
  ctx->reply_code = code;
  return 0;
}

c_fn static krb5_error_code remember_realm(krb5_context context, krb5_tkt_creds_context ctx, const krb5_data * realm) {
  size_t len = 0;
  krb5_data * new_list;
  if (ctx->realms_seen != ((void *)0)) {
    for (len = 0; ctx->realms_seen[len].data != ((void *)0); len++)
      ;
  }
  new_list = realloc(ctx->realms_seen, (len + 2) * (sizeof(krb5_data)));
  if (new_list == ((void *)0))
    return 12;
  ctx->realms_seen = new_list;
  new_list[len] = empty_data();
  new_list[len + 1] = empty_data();
  return krb5int_copy_data_contents(context, realm, &new_list[len]);
}

c_fn static krb5_boolean seen_realm_before(krb5_context context, krb5_tkt_creds_context ctx, const krb5_data * realm) {
  size_t i;
  if (ctx->realms_seen != ((void *)0)) {
    for (i = 0; ctx->realms_seen[i].data != ((void *)0); i++) {
      if (data_eq(ctx->realms_seen[i], *realm))
        return 1;
    }
  }
  return 0;
}

c_fn static krb5_error_code complete(krb5_context context, krb5_tkt_creds_context ctx) {
  do {
    if (context->trace_callback != ((void *)0))
      krb5int_trace(context, "Received creds for desired service {princ}", ctx->reply_creds->server);
  } while (0);
  krb5_free_principal(context, ctx->reply_creds->server);
  ctx->reply_creds->server = ctx->req_server;
  ctx->req_server = ((void *)0);
  ctx->reply_creds->authdata = ctx->authdata;
  ctx->authdata = ((void *)0);
  if (!(ctx->req_options & 8)) {
    (void)krb5_cc_store_cred(context, ctx->ccache, ctx->reply_creds);
  }
  ctx->state = STATE_COMPLETE;
  return 0;
}

c_fn static krb5_error_code step_non_referral(krb5_context context, krb5_tkt_creds_context ctx) {
  if (ctx->reply_code)
    return ctx->reply_code;
  return complete(context, ctx);
}

c_fn static krb5_error_code begin_non_referral(krb5_context context, krb5_tkt_creds_context ctx) {
  ctx->state = STATE_NON_REFERRAL;
  return make_request_for_service(context, ctx, 0);
}

c_fn static krb5_error_code try_fallback(krb5_context context, krb5_tkt_creds_context ctx) {
  krb5_error_code code;
  char * * hrealms;
  if (ctx->referral_count > 1)
    return ctx->reply_code;
  if (!ctx->referral_req)
    return begin_non_referral(context, ctx);
  if (ctx->server->length < 2) {
    return (-1765328167L);
  }
  code = krb5_get_fallback_host_realm(context, &ctx->server->data[1], &hrealms);
  if (code != 0)
    return code;
  if (data_eq_string(ctx->server->realm, hrealms[0])) {
    krb5_free_host_realm(context, hrealms);
    return begin_non_referral(context, ctx);
  }
  krb5_free_data_contents(context, &ctx->server->realm);
  ctx->server->realm = string2data(hrealms[0]);
  free(hrealms);
  do {
    if (context->trace_callback != ((void *)0))
      krb5int_trace(context, "Local realm referral failed; trying fallback realm {data}", &ctx->server->realm);
  } while (0);
  ctx->getting_tgt_for = STATE_NON_REFERRAL;
  return begin_get_tgt(context, ctx);
}

c_fn static krb5_boolean wrong_enctype(krb5_context context, krb5_enctype enctype) {
  size_t i;
  if (context->tgs_etypes == ((void *)0))
    return 0;
  for (i = 0; context->tgs_etypes[i] != 0; i++) {
    if (enctype == context->tgs_etypes[i])
      return 0;
  }
  return 1;
}

c_fn static krb5_error_code step_referrals(krb5_context context, krb5_tkt_creds_context ctx) {
  krb5_error_code code;
  const krb5_data * referral_realm;
  if (ctx->reply_code != 0)
    return try_fallback(context, ctx);
  if (krb5_principal_compare_any_realm(context, ctx->reply_creds->server, ctx->server)) {
    if (wrong_enctype(context, ctx->reply_creds->keyblock.enctype)) {
      do {
        if (context->trace_callback != ((void *)0))
          krb5int_trace(context, "Retrying TGS request with desired service ticket enctypes");
      } while (0);
      return begin_non_referral(context, ctx);
    }
    return complete(context, ctx);
  }
  if (!((ctx->reply_creds->server)->length == 2 && data_eq_string((ctx->reply_creds->server)->data[0], "krbtgt"))) {
    do {
      if (context->trace_callback != ((void *)0))
        krb5int_trace(context, "Received non-TGT referral response ({princ}); trying again without referrals", ctx->reply_creds->server);
    } while (0);
    return begin_non_referral(context, ctx);
  }
  referral_realm = &ctx->reply_creds->server->data[1];
  if (data_eq(*referral_realm, ctx->cur_tgt->server->data[1])) {
    do {
      if (context->trace_callback != ((void *)0))
        krb5int_trace(context, "Received TGT referral back to same realm ({data}); trying again without referrals", referral_realm);
    } while (0);
    return begin_non_referral(context, ctx);
  }
  if (ctx->referral_count == 1) {
    krb5_free_authdata(context, ctx->in_creds->authdata);
    ctx->in_creds->authdata = ((void *)0);
  }
  if (ctx->referral_count++ >= 10)
    return (-1765328228L);
  if (seen_realm_before(context, ctx, referral_realm))
    return (-1765328228L);
  code = remember_realm(context, ctx, referral_realm);
  if (code != 0)
    return code;
  krb5_free_creds(context, ctx->cur_tgt);
  ctx->cur_tgt = ctx->reply_creds;
  ctx->reply_creds = ((void *)0);
  do {
    if (context->trace_callback != ((void *)0))
      krb5int_trace(context, "Following referral TGT {princ}", ctx->cur_tgt->server);
  } while (0);
  krb5_free_data_contents(context, &ctx->server->realm);
  code = krb5int_copy_data_contents(context, referral_realm, &ctx->server->realm);
  if (code != 0)
    return code;
  return make_request_for_service(context, ctx, 1);
}

c_fn static krb5_error_code begin_referrals(krb5_context context, krb5_tkt_creds_context ctx) {
  ctx->state = STATE_REFERRALS;
  ctx->referral_count = 1;
  krb5int_free_data_list(context, ctx->realms_seen);
  ctx->realms_seen = ((void *)0);
  return make_request_for_service(context, ctx, 1);
}

c_fn static krb5_error_code end_get_tgt(krb5_context context, krb5_tkt_creds_context ctx) {
  if (ctx->getting_tgt_for == STATE_REFERRALS)
    return begin_referrals(context, ctx);
  else
    return begin_non_referral(context, ctx);
}

c_fn static krb5_error_code step_get_tgt_offpath(krb5_context context, krb5_tkt_creds_context ctx) {
  krb5_error_code code;
  const krb5_data * tgt_realm;
  if (ctx->reply_code != 0)
    return ctx->reply_code;
  if (!((ctx->reply_creds->server)->length == 2 && data_eq_string((ctx->reply_creds->server)->data[0], "krbtgt")))
    return (-1765328237L);
  krb5_free_creds(context, ctx->cur_tgt);
  ctx->cur_tgt = ctx->reply_creds;
  ctx->reply_creds = ((void *)0);
  tgt_realm = &ctx->cur_tgt->server->data[1];
  if (seen_realm_before(context, ctx, tgt_realm))
    return (-1765328228L);
  code = remember_realm(context, ctx, tgt_realm);
  if (code != 0)
    return code;
  if (data_eq(*tgt_realm, ctx->server->realm)) {
    do {
      if (context->trace_callback != ((void *)0))
        krb5int_trace(context, "Received TGT for service realm: {princ}", ctx->cur_tgt->server);
    } while (0);
    return end_get_tgt(context, ctx);
  } else
    if (ctx->offpath_count++ >= 10) {
      return (-1765328237L);
    }
  return make_request_for_tgt(context, ctx, &ctx->server->realm);
}

c_fn static krb5_error_code begin_get_tgt_offpath(krb5_context context, krb5_tkt_creds_context ctx) {
  ctx->state = STATE_GET_TGT_OFFPATH;
  ctx->offpath_count = 1;
  return make_request_for_tgt(context, ctx, &ctx->server->realm);
}

c_fn static krb5_error_code get_cached_tgt(krb5_context context, krb5_tkt_creds_context ctx, const krb5_data * realm, krb5_creds * * tgt_out) {
  krb5_creds mcreds;
  krb5_error_code code;
  krb5_principal tgtname = ((void *)0);
  krb5_flags flags = 512 | 64 | 1;
  krb5_timestamp now;
  *tgt_out = ((void *)0);
  code = krb5_timeofday(context, &now);
  if (code != 0)
    return code;
  code = krb5int_tgtname(context, realm, realm, &tgtname);
  if (code != 0)
    return code;
  memset(&mcreds, 0, (sizeof((mcreds))));
  mcreds.client = ctx->client;
  mcreds.server = tgtname;
  mcreds.times.endtime = now;
  context->use_conf_ktypes = 1;
  code = cache_get(context, ctx->ccache, flags, &mcreds, tgt_out);
  context->use_conf_ktypes = 0;
  krb5_free_principal(context, tgtname);
  return (code == (-1765328243L) || code != (-1765328184L)) ? 0 : code;
}

c_fn static krb5_error_code get_cached_local_tgt(krb5_context context, krb5_tkt_creds_context ctx, krb5_creds * * tgt_out) {
  krb5_creds mcreds;
  krb5_error_code code;
  krb5_principal tgtname = ((void *)0);
  krb5_flags flags = 512;
  krb5_timestamp now;
  krb5_creds * tgt;
  *tgt_out = ((void *)0);
  code = krb5_timeofday(context, &now);
  if (code != 0)
    return code;
  code = krb5int_tgtname(context, &ctx->start_realm, &ctx->start_realm, &tgtname);
  if (code != 0)
    return code;
  memset(&mcreds, 0, (sizeof((mcreds))));
  mcreds.client = ctx->client;
  mcreds.server = tgtname;
  context->use_conf_ktypes = 1;
  code = cache_get(context, ctx->ccache, flags, &mcreds, &tgt);
  context->use_conf_ktypes = 0;
  krb5_free_principal(context, tgtname);
  if (code)
    return code;
  if (ts_after(now, tgt->times.endtime)) {
    krb5_free_creds(context, tgt);
    return (-1765328352L);
  }
  *tgt_out = tgt;
  return 0;
}

c_fn static krb5_error_code init_realm_path(krb5_context context, krb5_tkt_creds_context ctx) {
  krb5_error_code code;
  krb5_data * realm_path;
  size_t nrealms;
  code = k5_client_realm_path(context, &ctx->start_realm, &ctx->server->realm, &realm_path);
  if (code != 0)
    return code;
  for (nrealms = 0; realm_path[nrealms].data != ((void *)0); nrealms++)
    ;
  ((void)(sizeof((__assert_single_arg(nrealms > 1)))), __c_stmt_expr({ if (nrealms > 1) { } else __assert_fail("nrealms > 1", "get_creds.c", 858, __PRETTY_FUNCTION__); }));
  krb5int_free_data_list(context, ctx->realm_path);
  ctx->realm_path = realm_path;
  ctx->last_realm = realm_path + nrealms - 1;
  ctx->cur_realm = realm_path;
  ctx->next_realm = ctx->last_realm;
  return 0;
}

c_fn static const krb5_data * find_realm_in_path(krb5_context context, krb5_tkt_creds_context ctx, const krb5_data * realm) {
  const krb5_data * r;
  for (r = ctx->cur_realm + 1; r->data != ((void *)0); r++) {
    if (data_eq(*r, *realm))
      return r;
  }
  return ((void *)0);
}

c_fn static krb5_error_code get_tgt_request(krb5_context context, krb5_tkt_creds_context ctx) {
  krb5_error_code code;
  krb5_creds * cached_tgt;
  while (1) {
    code = get_cached_tgt(context, ctx, ctx->next_realm, &cached_tgt);
    if (code != 0)
      return code;
    if (cached_tgt != ((void *)0)) {
      do {
        if (context->trace_callback != ((void *)0))
          krb5int_trace(context, "Found cached TGT for intermediate realm: {creds}", cached_tgt);
      } while (0);
      krb5_free_creds(context, ctx->cur_tgt);
      ctx->cur_tgt = cached_tgt;
      if (ctx->next_realm == ctx->last_realm)
        return end_get_tgt(context, ctx);
      ctx->cur_realm = ctx->next_realm;
      ctx->next_realm = ctx->last_realm;
      continue;
    }
    return make_request_for_tgt(context, ctx, ctx->next_realm);
  }
}

c_fn static krb5_error_code step_get_tgt(krb5_context context, krb5_tkt_creds_context ctx) {
  krb5_error_code code;
  const krb5_data * tgt_realm;
  const krb5_data * path_realm;
  if (ctx->reply_code != 0) {
    ctx->next_realm.-;
    if (ctx->next_realm == ctx->cur_realm) {
      return ctx->reply_code;
    }
    do {
      if (context->trace_callback != ((void *)0))
        krb5int_trace(context, "Trying next closer realm in path: {data}", ctx->next_realm);
    } while (0);
  } else {
    if (!((ctx->reply_creds->server)->length == 2 && data_eq_string((ctx->reply_creds->server)->data[0], "krbtgt")))
      return (-1765328237L);
    krb5_free_creds(context, ctx->cur_tgt);
    ctx->cur_tgt = ctx->reply_creds;
    ctx->reply_creds = ((void *)0);
    tgt_realm = &ctx->cur_tgt->server->data[1];
    code = remember_realm(context, ctx, tgt_realm);
    if (code != 0)
      return code;
    path_realm = find_realm_in_path(context, ctx, tgt_realm);
    if (path_realm != ((void *)0)) {
      if (path_realm == ctx->next_realm)
        (void)krb5_cc_store_cred(context, ctx->ccache, ctx->cur_tgt);
      if (path_realm == ctx->last_realm) {
        do {
          if (context->trace_callback != ((void *)0))
            krb5int_trace(context, "Received TGT for service realm: {princ}", ctx->cur_tgt->server);
        } while (0);
        return end_get_tgt(context, ctx);
      } else
        if (path_realm != ((void *)0)) {
          do {
            if (context->trace_callback != ((void *)0))
              krb5int_trace(context, "Received TGT for {data}; advancing current realm", tgt_realm);
          } while (0);
          ctx->cur_realm = path_realm;
          ctx->next_realm = ctx->last_realm;
        }
    } else
      if (data_eq(*tgt_realm, ctx->start_realm)) {
        return (-1765328237L);
      } else {
        do {
          if (context->trace_callback != ((void *)0))
            krb5int_trace(context, "Received TGT for offpath realm {data}", tgt_realm);
        } while (0);
        return begin_get_tgt_offpath(context, ctx);
      }
  }
  return get_tgt_request(context, ctx);
}

c_fn static krb5_error_code begin_get_tgt(krb5_context context, krb5_tkt_creds_context ctx) {
  krb5_error_code code;
  krb5_creds * cached_tgt;
  krb5_boolean is_local_service;
  ctx->state = STATE_GET_TGT;
  is_local_service = data_eq(ctx->start_realm, ctx->server->realm);
  if (!is_local_service) {
    code = get_cached_tgt(context, ctx, &ctx->server->realm, &cached_tgt);
    if (code != 0)
      return code;
    if (cached_tgt != ((void *)0)) {
      do {
        if (context->trace_callback != ((void *)0))
          krb5int_trace(context, "Found cached TGT for service realm: {creds}", cached_tgt);
      } while (0);
      krb5_free_creds(context, ctx->cur_tgt);
      ctx->cur_tgt = cached_tgt;
      return end_get_tgt(context, ctx);
    }
  }
  krb5_free_creds(context, ctx->cur_tgt);
  ctx->cur_tgt = ((void *)0);
  code = get_cached_local_tgt(context, ctx, &ctx->cur_tgt);
  if (code != 0)
    return code;
  do {
    if (context->trace_callback != ((void *)0))
      krb5int_trace(context, "Starting with TGT for client realm: {creds}", ctx->cur_tgt);
  } while (0);
  if (is_local_service)
    return end_get_tgt(context, ctx);
  code = init_realm_path(context, ctx);
  if (code != 0)
    return code;
  krb5int_free_data_list(context, ctx->realms_seen);
  ctx->realms_seen = ((void *)0);
  return get_tgt_request(context, ctx);
}

c_fn static krb5_error_code check_cache(krb5_context context, krb5_tkt_creds_context ctx) {
  krb5_error_code code;
  krb5_creds req_in_creds;
  req_in_creds = *ctx->in_creds;
  req_in_creds.server = ctx->req_server;
  code = k5_get_cached_cred(context, ctx->req_options, ctx->ccache, &req_in_creds, &ctx->reply_creds);
  if (code == 0) {
    ctx->state = STATE_COMPLETE;
    return 0;
  }
  if (code != (-1765328243L) && code != (-1765328184L))
    return code;
  if (ctx->req_options & 2)
    return code;
  return 0;
}

c_fn static krb5_error_code begin(krb5_context context, krb5_tkt_creds_context ctx) {
  krb5_error_code code;
  ctx->referral_req = krb5_is_referral_realm(&ctx->server->realm);
  if (ctx->referral_req) {
    krb5_free_data_contents(context, &ctx->server->realm);
    code = krb5int_copy_data_contents(context, &ctx->start_realm, &ctx->server->realm);
    do {
      if (context->trace_callback != ((void *)0))
        krb5int_trace(context, "Server has referral realm; starting with {princ}", ctx->server);
    } while (0);
    if (code != 0)
      return code;
  }
  ctx->getting_tgt_for = STATE_REFERRALS;
  return begin_get_tgt(context, ctx);
}

c_fn krb5_error_code krb5_tkt_creds_init(krb5_context context, krb5_ccache ccache, krb5_creds * in_creds, krb5_flags options, krb5_tkt_creds_context * pctx) {
  krb5_error_code code;
  krb5_tkt_creds_context ctx = ((void *)0);
  krb5_const_principal canonprinc;
  do {
    if (context->trace_callback != ((void *)0))
      krb5int_trace(context, "Getting credentials {creds} using ccache {ccache}", in_creds, ccache);
  } while (0);
  ctx = k5alloc((sizeof((*ctx))), &code);
  if (ctx == ((void *)0))
    goto cleanup;
  ctx->req_options = options;
  ctx->req_kdcopt = 0;
  if (options & 4)
    ctx->req_kdcopt |= 65536;
  if (options & 16)
    ctx->req_kdcopt |= 1073741824;
  if (options & 32)
    ctx->req_kdcopt |= 32;
  ctx->state = STATE_BEGIN;
  code = krb5_copy_creds(context, in_creds, &ctx->in_creds);
  if (code != 0)
    goto cleanup;
  ctx->req_server = ctx->in_creds->server;
  ctx->in_creds->server = ((void *)0);
  ctx->iter.princ = ctx->req_server;
  code = k5_canonprinc(context, &ctx->iter, &canonprinc);
  if (code == 0 && canonprinc == ((void *)0))
    code = (-1765328377L);
  if (code != 0)
    goto cleanup;
  code = krb5_copy_principal(context, canonprinc, &ctx->in_creds->server);
  if (code != 0)
    goto cleanup;
  ctx->client = ctx->in_creds->client;
  ctx->server = ctx->in_creds->server;
  code = krb5_cc_dup(context, ccache, &ctx->ccache);
  if (code != 0)
    goto cleanup;
  code = krb5_cc_get_config(context, ccache, ((void *)0), "start_realm", &ctx->start_realm);
  if (code != 0) {
    code = krb5int_copy_data_contents(context, &ctx->client->realm, &ctx->start_realm);
    if (code != 0)
      goto cleanup;
  }
  code = krb5_copy_authdata(context, in_creds->authdata, &ctx->authdata);
  if (code != 0)
    goto cleanup;
  *pctx = ctx;
  ctx = ((void *)0);
  cleanup:
  krb5_tkt_creds_free(context, ctx);
  return code;
}

c_fn krb5_error_code krb5_tkt_creds_get_creds(krb5_context context, krb5_tkt_creds_context ctx, krb5_creds * creds) {
  if (ctx->state != STATE_COMPLETE)
    return (-1765328241L);
  return k5_copy_creds_contents(context, ctx->reply_creds, creds);
}

c_fn krb5_error_code krb5_tkt_creds_get_times(krb5_context context, krb5_tkt_creds_context ctx, krb5_ticket_times * times) {
  if (ctx->state != STATE_COMPLETE)
    return (-1765328241L);
  *times = ctx->reply_creds->times;
  return 0;
}

c_fn void krb5_tkt_creds_free(krb5_context context, krb5_tkt_creds_context ctx) {
  if (ctx == ((void *)0))
    return;
  krb5int_fast_free_state(context, ctx->fast_state);
  krb5_free_creds(context, ctx->in_creds);
  free_canonprinc(&ctx->iter);
  krb5_cc_close(context, ctx->ccache);
  krb5_free_data_contents(context, &ctx->start_realm);
  krb5_free_principal(context, ctx->req_server);
  krb5_free_authdata(context, ctx->authdata);
  krb5_free_creds(context, ctx->cur_tgt);
  krb5int_free_data_list(context, ctx->realms_seen);
  krb5_free_principal(context, ctx->tgt_princ);
  krb5_free_keyblock(context, ctx->subkey);
  krb5_free_data_contents(context, &ctx->previous_request);
  krb5int_free_data_list(context, ctx->realm_path);
  krb5_free_creds(context, ctx->reply_creds);
  free(ctx);
}

c_fn krb5_error_code krb5_tkt_creds_get(krb5_context context, krb5_tkt_creds_context ctx) {
  krb5_error_code code;
  krb5_data request = empty_data();
  krb5_data reply = empty_data();
  krb5_data realm = empty_data();
  unsigned int flags = 0;
  int no_udp = 0;
  for (; ; ) {
    code = krb5_tkt_creds_step(context, ctx, &reply, &request, &realm, &flags);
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
    code = k5_sendto_kdc(context, &request, &realm, 0, no_udp, &reply, ((void *)0));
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

c_fn krb5_error_code krb5_tkt_creds_step(krb5_context context, krb5_tkt_creds_context ctx, krb5_data * in, krb5_data * out, krb5_data * realm, unsigned int * flags) {
  krb5_error_code code;
  krb5_boolean no_input = (in == ((void *)0) || in->length == 0);
  krb5_const_principal canonprinc;
  *out = empty_data();
  *realm = empty_data();
  *flags = 0;
  if (no_input != (ctx->state == STATE_BEGIN) || ctx->state == STATE_COMPLETE)
    return 22;
  if (ctx->state == STATE_BEGIN) {
    code = check_cache(context, ctx);
    if (code != 0 || ctx->state == STATE_COMPLETE)
      return code;
  }
  ctx->caller_out = out;
  ctx->caller_realm = realm;
  ctx->caller_flags = flags;
  if (!no_input) {
    code = get_creds_from_tgs_reply(context, ctx, in);
    if (code != 0)
      return code;
  }
  if (ctx->state == STATE_BEGIN)
    code = begin(context, ctx);
  else
    if (ctx->state == STATE_GET_TGT)
      code = step_get_tgt(context, ctx);
    else
      if (ctx->state == STATE_GET_TGT_OFFPATH)
        code = step_get_tgt_offpath(context, ctx);
      else
        if (ctx->state == STATE_REFERRALS)
          code = step_referrals(context, ctx);
        else
          if (ctx->state == STATE_NON_REFERRAL)
            code = step_non_referral(context, ctx);
          else
            code = 22;
  if (code != (-1765328377L))
    return code;
  code = k5_canonprinc(context, &ctx->iter, &canonprinc);
  if (code)
    return code;
  if (canonprinc == ((void *)0))
    return (-1765328377L);
  krb5_free_principal(context, ctx->in_creds->server);
  code = krb5_copy_principal(context, canonprinc, &ctx->in_creds->server);
  ctx->server = ctx->in_creds->server;
  return begin(context, ctx);
}

c_fn krb5_error_code krb5_get_credentials(krb5_context context, krb5_flags options, krb5_ccache ccache, krb5_creds * in_creds, krb5_creds * * out_creds) {
  krb5_error_code code;
  krb5_creds * ncreds = ((void *)0);
  krb5_tkt_creds_context ctx = ((void *)0);
  *out_creds = ((void *)0);
  if (options & 64) {
    return k5_get_proxy_cred_from_kdc(context, options, ccache, in_creds, out_creds);
  }
  ncreds = k5alloc((sizeof((*ncreds))), &code);
  if (ncreds == ((void *)0))
    goto cleanup;
  code = krb5_tkt_creds_init(context, ccache, in_creds, options, &ctx);
  if (code != 0)
    goto cleanup;
  code = krb5_tkt_creds_get(context, ctx);
  if (code != 0)
    goto cleanup;
  code = krb5_tkt_creds_get_creds(context, ctx, ncreds);
  if (code != 0)
    goto cleanup;
  *out_creds = ncreds;
  ncreds = ((void *)0);
  cleanup:
  krb5_free_creds(context, ncreds);
  krb5_tkt_creds_free(context, ctx);
  return code;
}

c_tu_end sourceTU

end Krb5.LibKrb5Krb.GetCreds
