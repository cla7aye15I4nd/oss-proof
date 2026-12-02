import C99.DSL

set_option maxRecDepth 2000000
set_option maxHeartbeats 0

namespace Krb5.LibKrb5Krb.Chpw

open C99

c_tu_begin sourceTU "src/lib/krb5/krb/chpw.c"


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

c_pp "extern char * dcngettext(const char *, const char *, const char *, unsigned long, int) __attribute__((nothrow));"
c_proto extern char * dcngettext(const char * __domainname, const char * __msgid1, const char * __msgid2, unsigned long __n, int __category);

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

c_struct krb5_replay_data {
  krb5_timestamp timestamp;
  krb5_int32 usec;
  krb5_ui_4 seq;
};

c_typedef struct krb5_replay_data krb5_replay_data;

c_typedef krb5_error_code (*krb5_mk_req_checksum_func)(krb5_context, krb5_auth_context, void *, krb5_data * *);

c_fwd struct krb5_rc_st;

c_typedef struct krb5_rc_st * krb5_rcache;

c_proto krb5_error_code krb5_rd_rep(krb5_context context, krb5_auth_context auth_context, const krb5_data * inbuf, krb5_ap_rep_enc_part * * repl);

c_proto krb5_error_code krb5_rd_error(krb5_context context, const krb5_data * enc_errbuf, krb5_error * * dec_error);

c_proto krb5_error_code krb5_rd_priv(krb5_context context, krb5_auth_context auth_context, const krb5_data * inbuf, krb5_data * userdata_out, krb5_replay_data * rdata_out);

c_proto krb5_error_code krb5_copy_data(krb5_context context, const krb5_data * indata, krb5_data * * outdata);

c_proto void krb5_free_error(krb5_context context, krb5_error * val);

c_proto void krb5_free_ap_rep_enc_part(krb5_context context, krb5_ap_rep_enc_part * val);

c_proto void krb5_free_data(krb5_context context, krb5_data * val);

c_proto void krb5_free_data_contents(krb5_context context, krb5_data * val);

c_proto krb5_error_code krb5_chpw_message(krb5_context context, const krb5_data * server_string, char * * message_out);

c_proto krb5_error_code krb5_mk_priv(krb5_context context, krb5_auth_context auth_context, const krb5_data * userdata, krb5_data * der_out, krb5_replay_data * rdata_out);

c_proto krb5_error_code krb5_auth_con_setflags(krb5_context context, krb5_auth_context auth_context, krb5_int32 flags);

c_proto krb5_error_code krb5_auth_con_getsendsubkey_k(krb5_context ctx, krb5_auth_context ac, krb5_key * key);

c_proto krb5_error_code krb5_auth_con_setrecvsubkey_k(krb5_context ctx, krb5_auth_context ac, krb5_key key);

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

c_proto void k5_buf_init_dynamic(struct k5buf * buf);

c_proto void k5_buf_add(struct k5buf * buf, const char * data);

c_proto void k5_buf_add_len(struct k5buf * buf, const void * data, size_t len);

c_proto void k5_buf_add_fmt(struct k5buf * buf, const char * fmt, ...);

c_proto char * k5_buf_cstring(struct k5buf * buf);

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

c_proto krb5_error_code krb5int_copy_data_contents(krb5_context arg0, const krb5_data * arg1, krb5_data * arg2);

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

c_struct krb5_setpw_req {
  krb5_principal target;
  krb5_data password;
};

c_proto krb5_error_code encode_krb5_setpw_req(const struct krb5_setpw_req * rep, krb5_data * * code);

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

c_proto krb5_boolean k5_utf8_validate(const krb5_data * data);

c_proto krb5_error_code krb5int_mk_chpw_req(krb5_context context, krb5_auth_context auth_context, krb5_data * ap_req, const char * passwd, krb5_data * packet);

c_proto krb5_error_code krb5int_rd_chpw_rep(krb5_context context, krb5_auth_context auth_context, krb5_data * packet, int * result_code, krb5_data * result_data);

c_proto krb5_error_code krb5_chpw_result_code_string(krb5_context context, int result_code, char * * result_codestr);

c_proto krb5_error_code krb5int_mk_setpw_req(krb5_context context, krb5_auth_context auth_context, krb5_data * ap_req, krb5_principal targetprinc, const char * passwd, krb5_data * packet);

c_fwd struct k5_memrcache_st;

c_typedef struct k5_memrcache_st * k5_memrcache;

c_struct _krb5_auth_context {
  krb5_magic magic;
  krb5_address * remote_addr;
  krb5_address * remote_port;
  krb5_address * local_addr;
  krb5_address * local_port;
  krb5_key key;
  krb5_key send_subkey;
  krb5_key recv_subkey;
  krb5_int32 auth_context_flags;
  krb5_ui_4 remote_seq_number;
  krb5_ui_4 local_seq_number;
  krb5_authenticator * authentp;
  krb5_cksumtype req_cksumtype;
  krb5_cksumtype safe_cksumtype;
  krb5_data cstate;
  krb5_rcache rcache;
  k5_memrcache memrcache;
  krb5_enctype * permitted_etypes;
  krb5_mk_req_checksum_func checksum_func;
  void * checksum_func_data;
  krb5_enctype negotiated_etype;
  krb5_authdata_context ad_context;
};

c_fn krb5_error_code krb5int_mk_chpw_req(krb5_context context, krb5_auth_context auth_context, krb5_data * ap_req, const char * passwd, krb5_data * packet) {
  krb5_error_code ret = 0;
  krb5_data clearpw;
  krb5_data cipherpw;
  krb5_replay_data replay;
  char * ptr;
  cipherpw.data = ((void *)0);
  if ((ret = krb5_auth_con_setflags(context, auth_context, 4)))
    goto cleanup;
  clearpw = string2data((char *)passwd);
  if ((ret = krb5_mk_priv(context, auth_context, &clearpw, &cipherpw, &replay)))
    goto cleanup;
  packet->length = 6 + ap_req->length + cipherpw.length;
  packet->data = (char *)malloc(packet->length);
  if (packet->data == ((void *)0)) {
    ret = 12;
    goto cleanup;
  }
  ptr = packet->data;
  store_16_be(packet->length, ptr);
  ptr += 2;
  *ptr++ = 0;
  *ptr++ = 1;
  store_16_be(ap_req->length, ptr);
  ptr += 2;
  memcpy(ptr, ap_req->data, ap_req->length);
  ptr += ap_req->length;
  memcpy(ptr, cipherpw.data, cipherpw.length);
  cleanup:
  if (cipherpw.data != ((void *)0))
    free(cipherpw.data);
  return (ret);
}

c_fn static krb5_error_code get_error_edata(krb5_context context, const krb5_data * error_packet, krb5_data * * edata_out) {
  krb5_error_code ret;
  krb5_error * krberror = ((void *)0);
  *edata_out = ((void *)0);
  ret = krb5_rd_error(context, error_packet, &krberror);
  if (ret)
    return ret;
  if (krberror->e_data.data == ((void *)0)) {
    ret = (-1765328384L) + (krb5_error_code)krberror->error;
    goto cleanup;
  }
  ret = krb5_copy_data(context, &krberror->e_data, edata_out);
  cleanup:
  krb5_free_error(context, krberror);
  return ret;
}

c_fn static krb5_error_code get_clear_result(krb5_context context, krb5_auth_context auth_context, const krb5_data * packet, krb5_data * * clear_out, krb5_boolean * is_error_out) {
  krb5_error_code ret;
  char * ptr;
  char * end = packet->data + packet->length;
  unsigned int plen;
  unsigned int vno;
  unsigned int aplen;
  krb5_data ap_rep;
  krb5_data cipher;
  krb5_data error;
  krb5_ap_rep_enc_part * ap_rep_enc;
  krb5_replay_data replay;
  krb5_key send_subkey = ((void *)0);
  krb5_data clear = empty_data();
  *clear_out = ((void *)0);
  *is_error_out = 0;
  if (((packet != ((void *)0)) && (packet)->length && ((((packet)->data[0] & ~32) == ((30) | 64))))) {
    *is_error_out = 1;
    return get_error_edata(context, packet, clear_out);
  }
  if (packet->length < 6)
    return (-1765328343L);
  ptr = packet->data;
  plen = (*ptr++ & 255);
  plen = (plen << 8) | (*ptr++ & 255);
  if (plen != packet->length)
    return (-1765328343L);
  vno = (*ptr++ & 255);
  vno = (vno << 8) | (*ptr++ & 255);
  if (vno != 1 && vno != 65408)
    return (-1765328381L);
  aplen = (*ptr++ & 255);
  aplen = (aplen << 8) | (*ptr++ & 255);
  if (aplen > end - ptr)
    return (-1765328343L);
  if (aplen == 0) {
    *is_error_out = 1;
    error = make_data(ptr, end - ptr);
    return get_error_edata(context, &error, clear_out);
  }
  ret = krb5_auth_con_getsendsubkey_k(context, auth_context, &send_subkey);
  if (ret)
    return ret;
  ap_rep = make_data(ptr, aplen);
  ptr += ap_rep.length;
  ret = krb5_rd_rep(context, auth_context, &ap_rep, &ap_rep_enc);
  if (ret)
    goto cleanup;
  krb5_free_ap_rep_enc_part(context, ap_rep_enc);
  ret = krb5_auth_con_setrecvsubkey_k(context, auth_context, send_subkey);
  if (ret)
    goto cleanup;
  cipher = make_data(ptr, end - ptr);
  ret = krb5_rd_priv(context, auth_context, &cipher, &clear, &replay);
  if (ret)
    goto cleanup;
  ret = krb5_copy_data(context, &clear, clear_out);
  if (ret)
    goto cleanup;
  *is_error_out = 0;
  cleanup:
  krb5_k_free_key(context, send_subkey);
  krb5_free_data_contents(context, &clear);
  return ret;
}

c_fn krb5_error_code krb5int_rd_chpw_rep(krb5_context context, krb5_auth_context auth_context, krb5_data * packet, int * result_code_out, krb5_data * result_data_out) {
  krb5_error_code ret;
  krb5_data result_data;
  krb5_data * clear = ((void *)0);
  krb5_boolean is_error;
  char * ptr;
  int result_code;
  *result_code_out = 0;
  *result_data_out = empty_data();
  ret = get_clear_result(context, auth_context, packet, &clear, &is_error);
  if (ret)
    return ret;
  if (clear->length < 2) {
    ret = (-1765328343L);
    goto cleanup;
  }
  ptr = clear->data;
  result_code = (*ptr++ & 255);
  result_code = (result_code << 8) | (*ptr++ & 255);
  if (result_code < 0 || result_code > 7) {
    ret = (-1765328343L);
    goto cleanup;
  }
  if (is_error && result_code == 0) {
    ret = (-1765328343L);
    goto cleanup;
  }
  result_data = make_data(ptr, clear->data + clear->length - ptr);
  ret = krb5int_copy_data_contents(context, &result_data, result_data_out);
  if (ret)
    goto cleanup;
  *result_code_out = result_code;
  cleanup:
  krb5_free_data(context, clear);
  return ret;
}

c_fn krb5_error_code krb5_chpw_result_code_string(krb5_context context, int result_code, char * * code_string) {
  switch (result_code) {
  case 1:
    *code_string = dcgettext("mit-krb5", "Malformed request error", 5);
  break;
  case 2:
    *code_string = dcgettext("mit-krb5", "Server error", 5);
  break;
  case 3:
    *code_string = dcgettext("mit-krb5", "Authentication error", 5);
  break;
  case 4:
    *code_string = dcgettext("mit-krb5", "Password change rejected", 5);
  break;
  case 5:
    *code_string = dcgettext("mit-krb5", "Access denied", 5);
  break;
  case 6:
    *code_string = dcgettext("mit-krb5", "Wrong protocol version", 5);
  break;
  case 7:
    *code_string = dcgettext("mit-krb5", "Initial password required", 5);
  break;
  case 0:
    *code_string = dcgettext("mit-krb5", "Success", 5);
  break;
  default:
    *code_string = dcgettext("mit-krb5", "Password change failed", 5);
  break;
  }
  return 0;
}

c_fn krb5_error_code krb5int_mk_setpw_req(krb5_context context, krb5_auth_context auth_context, krb5_data * ap_req, krb5_principal targprinc, const char * passwd, krb5_data * packet) {
  krb5_error_code ret;
  krb5_data cipherpw;
  krb5_data * encoded_setpw;
  struct krb5_setpw_req req;
  char * ptr;
  cipherpw.data = ((void *)0);
  cipherpw.length = 0;
  if ((ret = krb5_auth_con_setflags(context, auth_context, 4)))
    return (ret);
  req.target = targprinc;
  req.password = string2data((char *)passwd);
  ret = encode_krb5_setpw_req(&req, &encoded_setpw);
  if (ret) {
    return ret;
  }
  if ((ret = krb5_mk_priv(context, auth_context, encoded_setpw, &cipherpw, ((void *)0))) != 0) {
    krb5_free_data(context, encoded_setpw);
    return (ret);
  }
  krb5_free_data(context, encoded_setpw);
  packet->length = 6 + ap_req->length + cipherpw.length;
  packet->data = (char *)malloc(packet->length);
  if (packet->data == ((void *)0)) {
    ret = 12;
    goto cleanup;
  }
  ptr = packet->data;
  store_16_be(packet->length, ptr);
  ptr += 2;
  *ptr++ = (char)255;
  *ptr++ = (char)128;
  store_16_be(ap_req->length, ptr);
  ptr += 2;
  memcpy(ptr, ap_req->data, ap_req->length);
  ptr += ap_req->length;
  memcpy(ptr, cipherpw.data, cipherpw.length);
  ret = 0;
  cleanup:
  if (cipherpw.data)
    krb5_free_data_contents(context, &cipherpw);
  if ((ret != 0) && packet->data) {
    free(packet->data);
    packet->data = ((void *)0);
  }
  return ret;
}

c_struct ad_policy_info {
  uint16_t zero_bytes;
  uint32_t min_length_password;
  uint32_t password_history;
  uint32_t password_properties;
  uint64_t expire;
  uint64_t min_passwordage;
};

c_fn static void add_spaces(struct k5buf * buf) {
  if (buf->len > 0)
    k5_buf_add(buf, "  ");
}

c_fn static krb5_error_code decode_ad_policy_info(const krb5_data * data, char * * msg_out) {
  struct ad_policy_info policy;
  uint64_t password_days;
  const char * p;
  struct k5buf buf;
  char * msg;
  *msg_out = ((void *)0);
  if (data->length != 30)
    return 0;
  p = data->data;
  policy.zero_bytes = load_16_be(p);
  p += 2;
  if (policy.zero_bytes != 0)
    return 0;
  policy.min_length_password = load_32_be(p);
  p += 4;
  policy.password_history = load_32_be(p);
  p += 4;
  policy.password_properties = load_32_be(p);
  p += 4;
  policy.expire = load_64_be(p);
  p += 8;
  policy.min_passwordage = load_64_be(p);
  p += 8;
  ((void)(sizeof((__assert_single_arg(p == data->data + 30)))), __c_stmt_expr({ if (p == data->data + 30) { } else __assert_fail("p == data->data + AD_POLICY_INFO_LENGTH", "chpw.c", 423, __PRETTY_FUNCTION__); }));
  k5_buf_init_dynamic(&buf);
  if (policy.password_properties & 1) {
    k5_buf_add(&buf, dcgettext("mit-krb5", "The password must include numbers or symbols.  Don't include any part of your name in the password.", 5));
  }
  if (policy.min_length_password > 0) {
    add_spaces(&buf);
    k5_buf_add_fmt(&buf, dcngettext(((void *)0), "The password must contain at least %d character.", "The password must contain at least %d characters.", policy.min_length_password, 5), policy.min_length_password);
  }
  if (policy.password_history) {
    add_spaces(&buf);
    k5_buf_add_fmt(&buf, dcngettext(((void *)0), "The password must be different from the previous password.", "The password must be different from the previous %d passwords.", policy.password_history, 5), policy.password_history);
  }
  if (policy.min_passwordage) {
    password_days = policy.min_passwordage / (86400ULL * 10000000ULL);
    if (password_days == 0)
      password_days = 1;
    add_spaces(&buf);
    k5_buf_add_fmt(&buf, dcngettext(((void *)0), "The password can only be changed once a day.", "The password can only be changed every %d days.", (int)password_days, 5), (int)password_days);
  }
  msg = k5_buf_cstring(&buf);
  if (msg == ((void *)0))
    return 12;
  if (*msg != '\x00')
    *msg_out = msg;
  else
    free(msg);
  return 0;
}

c_fn krb5_error_code krb5_chpw_message(krb5_context context, const krb5_data * server_string, char * * message_out) {
  krb5_error_code ret;
  char * msg;
  *message_out = ((void *)0);
  ret = decode_ad_policy_info(server_string, &msg);
  if (ret == 0 && msg != ((void *)0)) {
    *message_out = msg;
    return 0;
  }
  if (server_string->length > 0 && memchr(server_string->data, 0, server_string->length) == ((void *)0) && k5_utf8_validate(server_string)) {
    *message_out = k5memdup0(server_string->data, server_string->length, &ret);
    return (*message_out == ((void *)0)) ? 12 : 0;
  }
  msg = strdup(dcgettext("mit-krb5", "Try a more complex password, or contact your administrator.", 5));
  if (msg == ((void *)0))
    return 12;
  *message_out = msg;
  return 0;
}

c_tu_end sourceTU

end Krb5.LibKrb5Krb.Chpw
