import C99.DSL

set_option maxRecDepth 2000000
set_option maxHeartbeats 0

namespace Krb5.LibKrb5Asn1.Asn1KEncode

open C99

c_tu_begin sourceTU "src/lib/krb5/asn.1/asn1_k_encode.c"


c_typedef unsigned char __uint8_t;

c_typedef unsigned short __uint16_t;

c_typedef int __int32_t;

c_typedef unsigned int __uint32_t;

c_typedef unsigned long __uint64_t;

c_typedef long __intmax_t;

c_typedef unsigned long __uintmax_t;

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

c_typedef __intmax_t intmax_t;

c_typedef __uintmax_t uintmax_t;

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

c_struct _krb5_ap_req {
  krb5_magic magic;
  krb5_flags ap_options;
  krb5_ticket * ticket;
  krb5_enc_data authenticator;
};

c_typedef struct _krb5_ap_req krb5_ap_req;

c_struct _krb5_ap_rep {
  krb5_magic magic;
  krb5_enc_data enc_part;
};

c_typedef struct _krb5_ap_rep krb5_ap_rep;

c_struct _krb5_ap_rep_enc_part {
  krb5_magic magic;
  krb5_timestamp ctime;
  krb5_int32 cusec;
  krb5_keyblock * subkey;
  krb5_ui_4 seq_number;
};

c_typedef struct _krb5_ap_rep_enc_part krb5_ap_rep_enc_part;

c_struct _krb5_cred_info {
  krb5_magic magic;
  krb5_keyblock * session;
  krb5_principal client;
  krb5_principal server;
  krb5_flags flags;
  krb5_ticket_times times;
  krb5_address * * caddrs;
};

c_typedef struct _krb5_cred_info krb5_cred_info;

c_struct _krb5_cred_enc_part {
  krb5_magic magic;
  krb5_int32 nonce;
  krb5_timestamp timestamp;
  krb5_int32 usec;
  krb5_address * s_address;
  krb5_address * r_address;
  krb5_cred_info * * ticket_info;
};

c_typedef struct _krb5_cred_enc_part krb5_cred_enc_part;

c_struct _krb5_cred {
  krb5_magic magic;
  krb5_ticket * * tickets;
  krb5_enc_data enc_part;
  krb5_cred_enc_part * enc_part2;
};

c_typedef struct _krb5_cred krb5_cred;

c_struct _krb5_pa_pac_req {
  krb5_boolean include_pac;
};

c_typedef struct _krb5_pa_pac_req krb5_pa_pac_req;

c_proto void krb5_free_principal(krb5_context context, krb5_principal val);

c_proto void krb5_free_addresses(krb5_context context, krb5_address * * val);

c_proto void krb5_free_data(krb5_context context, krb5_data * val);

c_proto krb5_error_code krb5_decode_ticket(const krb5_data * code, krb5_ticket * * rep);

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

c_struct _krb5_etype_info_entry {
  krb5_magic magic;
  krb5_enctype etype;
  unsigned int length;
  krb5_octet * salt;
  krb5_data s2kparams;
};

c_typedef struct _krb5_etype_info_entry krb5_etype_info_entry;

c_struct _krb5_etype_list {
  int length;
  krb5_enctype * etypes;
};

c_typedef struct _krb5_etype_list krb5_etype_list;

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

c_struct _krb5_sp80056a_other_info {
  krb5_algorithm_identifier algorithm_identifier;
  krb5_principal party_u_info;
  krb5_principal party_v_info;
  krb5_data supp_pub_info;
};

c_typedef struct _krb5_sp80056a_other_info krb5_sp80056a_other_info;

c_struct _krb5_pkinit_supp_pub_info {
  krb5_enctype enctype;
  krb5_data as_req;
  krb5_data pk_as_rep;
};

c_typedef struct _krb5_pkinit_supp_pub_info krb5_pkinit_supp_pub_info;

c_proto krb5_error_code encode_krb5_pa_pk_as_req(const krb5_pa_pk_as_req * rep, krb5_data * * code);

c_proto krb5_error_code encode_krb5_pa_pk_as_rep(const krb5_pa_pk_as_rep * rep, krb5_data * * code);

c_proto krb5_error_code encode_krb5_auth_pack(const krb5_auth_pack * rep, krb5_data * * code);

c_proto krb5_error_code encode_krb5_kdc_dh_key_info(const krb5_kdc_dh_key_info * rep, krb5_data * * code);

c_proto krb5_error_code encode_krb5_reply_key_pack(const krb5_reply_key_pack * arg0, krb5_data * * code);

c_proto krb5_error_code encode_krb5_td_trusted_certifiers(krb5_external_principal_identifier *const * arg0, krb5_data * * code);

c_proto krb5_error_code encode_krb5_td_dh_parameters(krb5_algorithm_identifier *const * arg0, krb5_data * * code);

c_proto krb5_error_code encode_krb5_sp80056a_other_info(const krb5_sp80056a_other_info * arg0, krb5_data * * arg1);

c_proto krb5_error_code encode_krb5_pkinit_supp_pub_info(const krb5_pkinit_supp_pub_info * arg0, krb5_data * * arg1);

c_proto krb5_error_code decode_krb5_pa_pk_as_req(const krb5_data * arg0, krb5_pa_pk_as_req * * arg1);

c_proto krb5_error_code decode_krb5_pa_pk_as_rep(const krb5_data * arg0, krb5_pa_pk_as_rep * * arg1);

c_proto krb5_error_code decode_krb5_auth_pack(const krb5_data * arg0, krb5_auth_pack * * arg1);

c_proto krb5_error_code decode_krb5_kdc_dh_key_info(const krb5_data * arg0, krb5_kdc_dh_key_info * * arg1);

c_proto krb5_error_code decode_krb5_principal_name(const krb5_data * arg0, krb5_principal_data * * arg1);

c_proto krb5_error_code decode_krb5_reply_key_pack(const krb5_data * arg0, krb5_reply_key_pack * * arg1);

c_proto krb5_error_code decode_krb5_td_trusted_certifiers(const krb5_data * arg0, krb5_external_principal_identifier * * * arg1);

c_proto krb5_error_code decode_krb5_td_dh_parameters(const krb5_data * arg0, krb5_algorithm_identifier * * * arg1);

c_proto krb5_error_code encode_krb5_enc_data(const krb5_enc_data * arg0, krb5_data * * arg1);

c_proto krb5_error_code encode_krb5_encryption_key(const krb5_keyblock * rep, krb5_data * * code);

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

c_struct _krb5_kkdcp_message {
  krb5_data kerb_message;
  krb5_data target_domain;
  krb5_int32 dclocator_hint;
};

c_typedef struct _krb5_kkdcp_message krb5_kkdcp_message;

c_struct _krb5_secure_cookie {
  time_t time;
  krb5_pa_data * * data;
};

c_typedef struct _krb5_secure_cookie krb5_secure_cookie;

c_struct _krb5_pa_pac_options {
  krb5_flags options;
};

c_typedef struct _krb5_pa_pac_options krb5_pa_pac_options;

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

c_struct _krb5_pa_enc_ts {
  krb5_timestamp patimestamp;
  krb5_int32 pausec;
};

c_typedef struct _krb5_pa_enc_ts krb5_pa_enc_ts;

c_struct _krb5_pa_for_user {
  krb5_principal user;
  krb5_checksum cksum;
  krb5_data auth_package;
};

c_typedef struct _krb5_pa_for_user krb5_pa_for_user;

c_struct _krb5_s4u_userid {
  krb5_int32 nonce;
  krb5_principal user;
  krb5_data subject_cert;
  krb5_flags options;
};

c_typedef struct _krb5_s4u_userid krb5_s4u_userid;

c_struct _krb5_pa_s4u_x509_user {
  krb5_s4u_userid user_id;
  krb5_checksum cksum;
};

c_typedef struct _krb5_pa_s4u_x509_user krb5_pa_s4u_x509_user;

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

c_struct _krb5_ad_kdcissued {
  krb5_checksum ad_checksum;
  krb5_principal i_principal;
  krb5_authdata * * elements;
};

c_typedef struct _krb5_ad_kdcissued krb5_ad_kdcissued;

c_struct _krb5_iakerb_header {
  krb5_data target_realm;
  krb5_data * cookie;
};

c_typedef struct _krb5_iakerb_header krb5_iakerb_header;

c_struct _krb5_iakerb_finished {
  krb5_checksum checksum;
};

c_typedef struct _krb5_iakerb_finished krb5_iakerb_finished;

c_struct _krb5_verifier_mac {
  krb5_principal princ;
  krb5_kvno kvno;
  krb5_enctype enctype;
  krb5_checksum checksum;
};

c_typedef struct _krb5_verifier_mac krb5_verifier_mac;

c_struct _krb5_cammac {
  krb5_authdata * * elements;
  krb5_verifier_mac * kdc_verifier;
  krb5_verifier_mac * svc_verifier;
  krb5_verifier_mac * * other_verifiers;
};

c_typedef struct _krb5_cammac krb5_cammac;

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

c_struct _krb5_safe {
  krb5_magic magic;
  krb5_data user_data;
  krb5_timestamp timestamp;
  krb5_int32 usec;
  krb5_ui_4 seq_number;
  krb5_address * s_address;
  krb5_address * r_address;
  krb5_checksum * checksum;
};

c_typedef struct _krb5_safe krb5_safe;

c_struct _krb5_priv {
  krb5_magic magic;
  krb5_enc_data enc_part;
};

c_typedef struct _krb5_priv krb5_priv;

c_struct _krb5_priv_enc_part {
  krb5_magic magic;
  krb5_data user_data;
  krb5_timestamp timestamp;
  krb5_int32 usec;
  krb5_ui_4 seq_number;
  krb5_address * s_address;
  krb5_address * r_address;
};

c_typedef struct _krb5_priv_enc_part krb5_priv_enc_part;

c_proto void krb5_free_safe(krb5_context arg0, krb5_safe * arg1);

c_proto krb5_error_code encode_krb5_authenticator(const krb5_authenticator * rep, krb5_data * * code);

c_proto krb5_error_code encode_krb5_ticket(const krb5_ticket * rep, krb5_data * * code);

c_proto krb5_error_code encode_krb5_enc_tkt_part(const krb5_enc_tkt_part * rep, krb5_data * * code);

c_proto krb5_error_code encode_krb5_enc_kdc_rep_part(const krb5_enc_kdc_rep_part * rep, krb5_data * * code);

c_proto krb5_error_code encode_krb5_as_rep(const krb5_kdc_rep * rep, krb5_data * * code);

c_proto krb5_error_code encode_krb5_tgs_rep(const krb5_kdc_rep * rep, krb5_data * * code);

c_proto krb5_error_code encode_krb5_ap_req(const krb5_ap_req * rep, krb5_data * * code);

c_proto krb5_error_code encode_krb5_ap_rep(const krb5_ap_rep * rep, krb5_data * * code);

c_proto krb5_error_code encode_krb5_ap_rep_enc_part(const krb5_ap_rep_enc_part * rep, krb5_data * * code);

c_proto krb5_error_code encode_krb5_as_req(const krb5_kdc_req * rep, krb5_data * * code);

c_proto krb5_error_code encode_krb5_tgs_req(const krb5_kdc_req * rep, krb5_data * * code);

c_proto krb5_error_code encode_krb5_kdc_req_body(const krb5_kdc_req * rep, krb5_data * * code);

c_proto krb5_error_code encode_krb5_safe(const krb5_safe * rep, krb5_data * * code);

c_struct krb5_safe_with_body {
  krb5_safe * safe;
  krb5_data * body;
};

c_proto krb5_error_code encode_krb5_safe_with_body(const struct krb5_safe_with_body * rep, krb5_data * * code);

c_proto krb5_error_code encode_krb5_priv(const krb5_priv * rep, krb5_data * * code);

c_proto krb5_error_code encode_krb5_enc_priv_part(const krb5_priv_enc_part * rep, krb5_data * * code);

c_proto krb5_error_code encode_krb5_cred(const krb5_cred * rep, krb5_data * * code);

c_proto krb5_error_code encode_krb5_checksum(const krb5_checksum * arg0, krb5_data * * arg1);

c_proto krb5_error_code encode_krb5_enc_cred_part(const krb5_cred_enc_part * rep, krb5_data * * code);

c_proto krb5_error_code encode_krb5_error(const krb5_error * rep, krb5_data * * code);

c_proto krb5_error_code encode_krb5_authdata(krb5_authdata *const * rep, krb5_data * * code);

c_proto krb5_error_code encode_krb5_padata_sequence(krb5_pa_data *const * rep, krb5_data * * code);

c_proto krb5_error_code encode_krb5_typed_data(krb5_pa_data *const * rep, krb5_data * * code);

c_proto krb5_error_code encode_krb5_etype_info(krb5_etype_info_entry *const * arg0, krb5_data * * code);

c_proto krb5_error_code encode_krb5_etype_info2(krb5_etype_info_entry *const * arg0, krb5_data * * code);

c_proto krb5_error_code encode_krb5_pa_enc_ts(const krb5_pa_enc_ts * arg0, krb5_data * * arg1);

c_proto krb5_error_code encode_krb5_sam_challenge_2(const krb5_sam_challenge_2 * arg0, krb5_data * * arg1);

c_proto krb5_error_code encode_krb5_sam_challenge_2_body(const krb5_sam_challenge_2_body * arg0, krb5_data * * arg1);

c_proto krb5_error_code encode_krb5_enc_sam_response_enc_2(const krb5_enc_sam_response_enc_2 * arg0, krb5_data * * arg1);

c_proto krb5_error_code encode_krb5_sam_response_2(const krb5_sam_response_2 * arg0, krb5_data * * arg1);

c_struct krb5_setpw_req {
  krb5_principal target;
  krb5_data password;
};

c_proto krb5_error_code encode_krb5_setpw_req(const struct krb5_setpw_req * rep, krb5_data * * code);

c_proto krb5_error_code encode_krb5_pa_for_user(const krb5_pa_for_user * arg0, krb5_data * * arg1);

c_proto krb5_error_code encode_krb5_s4u_userid(const krb5_s4u_userid * arg0, krb5_data * * arg1);

c_proto krb5_error_code encode_krb5_pa_s4u_x509_user(const krb5_pa_s4u_x509_user * arg0, krb5_data * * arg1);

c_proto krb5_error_code encode_krb5_pa_pac_req(const krb5_pa_pac_req * arg0, krb5_data * * arg1);

c_proto krb5_error_code encode_krb5_etype_list(const krb5_etype_list * arg0, krb5_data * * arg1);

c_proto krb5_error_code encode_krb5_pa_fx_fast_request(const krb5_fast_armored_req * arg0, krb5_data * * arg1);

c_proto krb5_error_code encode_krb5_fast_req(const krb5_fast_req * arg0, krb5_data * * arg1);

c_proto krb5_error_code encode_krb5_pa_fx_fast_reply(const krb5_enc_data * arg0, krb5_data * * arg1);

c_proto krb5_error_code encode_krb5_iakerb_header(const krb5_iakerb_header * arg0, krb5_data * * arg1);

c_proto krb5_error_code encode_krb5_iakerb_finished(const krb5_iakerb_finished * arg0, krb5_data * * arg1);

c_proto krb5_error_code encode_krb5_fast_response(const krb5_fast_response * arg0, krb5_data * * arg1);

c_proto krb5_error_code encode_krb5_ad_kdcissued(const krb5_ad_kdcissued * arg0, krb5_data * * arg1);

c_proto krb5_error_code encode_krb5_otp_tokeninfo(const krb5_otp_tokeninfo * arg0, krb5_data * * arg1);

c_proto krb5_error_code encode_krb5_pa_otp_challenge(const krb5_pa_otp_challenge * arg0, krb5_data * * arg1);

c_proto krb5_error_code encode_krb5_pa_otp_req(const krb5_pa_otp_req * arg0, krb5_data * * arg1);

c_proto krb5_error_code encode_krb5_pa_otp_enc_req(const krb5_data * arg0, krb5_data * * arg1);

c_proto krb5_error_code encode_krb5_kkdcp_message(const krb5_kkdcp_message * arg0, krb5_data * * arg1);

c_proto krb5_error_code encode_krb5_cammac(const krb5_cammac * arg0, krb5_data * * arg1);

c_proto krb5_error_code encode_utf8_strings(krb5_data *const * ut8fstrings, krb5_data * * arg1);

c_proto krb5_error_code encode_krb5_secure_cookie(const krb5_secure_cookie * arg0, krb5_data * * arg1);

c_proto krb5_error_code encode_krb5_pa_pac_options(const krb5_pa_pac_options * arg0, krb5_data * * arg1);

c_proto krb5_error_code decode_krb5_sam_challenge_2(const krb5_data * arg0, krb5_sam_challenge_2 * * arg1);

c_proto krb5_error_code decode_krb5_sam_challenge_2_body(const krb5_data * arg0, krb5_sam_challenge_2_body * * arg1);

c_proto krb5_error_code decode_krb5_enc_sam_response_enc_2(const krb5_data * arg0, krb5_enc_sam_response_enc_2 * * arg1);

c_proto krb5_error_code decode_krb5_sam_response_2(const krb5_data * arg0, krb5_sam_response_2 * * arg1);

c_proto krb5_error_code decode_krb5_authenticator(const krb5_data * code, krb5_authenticator * * rep);

c_proto krb5_error_code decode_krb5_ticket(const krb5_data * code, krb5_ticket * * rep);

c_proto krb5_error_code decode_krb5_encryption_key(const krb5_data * output, krb5_keyblock * * rep);

c_proto krb5_error_code decode_krb5_enc_tkt_part(const krb5_data * output, krb5_enc_tkt_part * * rep);

c_proto krb5_error_code decode_krb5_enc_kdc_rep_part(const krb5_data * output, krb5_enc_kdc_rep_part * * rep);

c_proto krb5_error_code decode_krb5_as_rep(const krb5_data * output, krb5_kdc_rep * * rep);

c_proto krb5_error_code decode_krb5_tgs_rep(const krb5_data * output, krb5_kdc_rep * * rep);

c_proto krb5_error_code decode_krb5_ap_req(const krb5_data * output, krb5_ap_req * * rep);

c_proto krb5_error_code decode_krb5_ap_rep(const krb5_data * output, krb5_ap_rep * * rep);

c_proto krb5_error_code decode_krb5_ap_rep_enc_part(const krb5_data * output, krb5_ap_rep_enc_part * * rep);

c_proto krb5_error_code decode_krb5_as_req(const krb5_data * output, krb5_kdc_req * * rep);

c_proto krb5_error_code decode_krb5_tgs_req(const krb5_data * output, krb5_kdc_req * * rep);

c_proto krb5_error_code decode_krb5_kdc_req_body(const krb5_data * output, krb5_kdc_req * * rep);

c_proto krb5_error_code decode_krb5_safe(const krb5_data * output, krb5_safe * * rep);

c_proto krb5_error_code decode_krb5_safe_with_body(const krb5_data * output, krb5_safe * * rep, krb5_data * * body);

c_proto krb5_error_code decode_krb5_priv(const krb5_data * output, krb5_priv * * rep);

c_proto krb5_error_code decode_krb5_enc_priv_part(const krb5_data * output, krb5_priv_enc_part * * rep);

c_proto krb5_error_code decode_krb5_checksum(const krb5_data * arg0, krb5_checksum * * arg1);

c_proto krb5_error_code decode_krb5_cred(const krb5_data * output, krb5_cred * * rep);

c_proto krb5_error_code decode_krb5_enc_cred_part(const krb5_data * output, krb5_cred_enc_part * * rep);

c_proto krb5_error_code decode_krb5_error(const krb5_data * output, krb5_error * * rep);

c_proto krb5_error_code decode_krb5_authdata(const krb5_data * output, krb5_authdata * * * rep);

c_proto krb5_error_code decode_krb5_padata_sequence(const krb5_data * output, krb5_pa_data * * * rep);

c_proto krb5_error_code decode_krb5_typed_data(const krb5_data * arg0, krb5_pa_data * * * arg1);

c_proto krb5_error_code decode_krb5_etype_info(const krb5_data * output, krb5_etype_info_entry * * * rep);

c_proto krb5_error_code decode_krb5_etype_info2(const krb5_data * output, krb5_etype_info_entry * * * rep);

c_proto krb5_error_code decode_krb5_enc_data(const krb5_data * output, krb5_enc_data * * rep);

c_proto krb5_error_code decode_krb5_pa_enc_ts(const krb5_data * output, krb5_pa_enc_ts * * rep);

c_proto krb5_error_code decode_krb5_setpw_req(const krb5_data * arg0, krb5_data * * arg1, krb5_principal * arg2);

c_proto krb5_error_code decode_krb5_pa_for_user(const krb5_data * arg0, krb5_pa_for_user * * arg1);

c_proto krb5_error_code decode_krb5_pa_s4u_x509_user(const krb5_data * arg0, krb5_pa_s4u_x509_user * * arg1);

c_proto krb5_error_code decode_krb5_pa_pac_req(const krb5_data * arg0, krb5_pa_pac_req * * arg1);

c_proto krb5_error_code decode_krb5_etype_list(const krb5_data * arg0, krb5_etype_list * * arg1);

c_proto krb5_error_code decode_krb5_pa_fx_fast_request(const krb5_data * arg0, krb5_fast_armored_req * * arg1);

c_proto krb5_error_code decode_krb5_fast_req(const krb5_data * arg0, krb5_fast_req * * arg1);

c_proto krb5_error_code decode_krb5_pa_fx_fast_reply(const krb5_data * arg0, krb5_enc_data * * arg1);

c_proto krb5_error_code decode_krb5_fast_response(const krb5_data * arg0, krb5_fast_response * * arg1);

c_proto krb5_error_code decode_krb5_ad_kdcissued(const krb5_data * arg0, krb5_ad_kdcissued * * arg1);

c_proto krb5_error_code decode_krb5_iakerb_header(const krb5_data * arg0, krb5_iakerb_header * * arg1);

c_proto krb5_error_code decode_krb5_iakerb_finished(const krb5_data * arg0, krb5_iakerb_finished * * arg1);

c_proto krb5_error_code decode_krb5_otp_tokeninfo(const krb5_data * arg0, krb5_otp_tokeninfo * * arg1);

c_proto krb5_error_code decode_krb5_pa_otp_challenge(const krb5_data * arg0, krb5_pa_otp_challenge * * arg1);

c_proto krb5_error_code decode_krb5_pa_otp_req(const krb5_data * arg0, krb5_pa_otp_req * * arg1);

c_proto krb5_error_code decode_krb5_pa_otp_enc_req(const krb5_data * arg0, krb5_data * * arg1);

c_proto krb5_error_code decode_krb5_kkdcp_message(const krb5_data * arg0, krb5_kkdcp_message * * arg1);

c_proto krb5_error_code decode_krb5_cammac(const krb5_data * arg0, krb5_cammac * * arg1);

c_proto krb5_error_code decode_utf8_strings(const krb5_data * arg0, krb5_data * * * arg1);

c_proto krb5_error_code decode_krb5_secure_cookie(const krb5_data * arg0, krb5_secure_cookie * * arg1);

c_proto krb5_error_code decode_krb5_pa_pac_options(const krb5_data * arg0, krb5_pa_pac_options * * arg1);

c_proto void krb5_free_tickets(krb5_context arg0, krb5_ticket * * arg1);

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

c_proto krb5_error_code krb5int_get_authdata_containee_types(krb5_context context, const krb5_authdata * container, unsigned int * nad_types, krb5_authdatatype * * ad_types);

c_typedef enum { PRIMITIVE = 0, CONSTRUCTED = 32 } asn1_construction;

c_typedef enum { UNIVERSAL = 0, APPLICATION = 64, CONTEXT_SPECIFIC = 128, PRIVATE = 192 } asn1_class;

c_typedef int asn1_tagnum;

c_fwd struct asn1buf_st;

c_typedef struct asn1buf_st asn1buf;

c_typedef struct {
  asn1_class asn1class;
  asn1_construction construction;
  asn1_tagnum tagnum;
  size_t tag_len;
} taginfo;

c_proto void k5_asn1_encode_int(asn1buf * buf, intmax_t val);

c_proto void k5_asn1_encode_uint(asn1buf * buf, uintmax_t val);

c_proto krb5_error_code k5_asn1_encode_bytestring(asn1buf * buf, uint8_t *const * val, size_t len);

c_proto krb5_error_code k5_asn1_encode_bitstring(asn1buf * buf, uint8_t *const * val, size_t len);

c_proto krb5_error_code k5_asn1_encode_generaltime(asn1buf * buf, time_t val);

c_proto krb5_error_code k5_asn1_decode_int(const uint8_t * asn1, size_t len, intmax_t * val);

c_proto krb5_error_code k5_asn1_decode_generaltime(const uint8_t * asn1, size_t len, time_t * time_out);

c_proto krb5_error_code k5_asn1_decode_bytestring(const uint8_t * asn1, size_t len, uint8_t * * str_out, size_t * len_out);

c_proto krb5_error_code k5_asn1_decode_bitstring(const uint8_t * asn1, size_t len, uint8_t * * bits_out, size_t * len_out);

c_enum atype_type {
  atype_min = 1,
  atype_fn,
  atype_ptr,
  atype_offset,
  atype_optional,
  atype_counted,
  atype_sequence,
  atype_nullterm_sequence_of,
  atype_nonempty_nullterm_sequence_of,
  atype_tagged_thing,
  atype_bool,
  atype_int,
  atype_uint,
  atype_int_immediate,
  atype_max
};

c_struct atype_info {
  enum atype_type type;
  size_t size;
  const void * tinfo;
};

c_struct fn_info {
  krb5_error_code (*enc)(asn1buf *, const void *, taginfo *);
  krb5_error_code (*dec)(const taginfo *, const uint8_t *, size_t, void *);
  int (*check_tag)(const taginfo *);
  void (*free_func)(void *);
};

c_struct ptr_info {
  void * (*loadptr)(const void *);
  void (*storeptr)(void *, void *);
  const struct atype_info * basetype;
};

c_struct offset_info {
  unsigned int dataoff : 9;
  const struct atype_info * basetype;
};

c_struct optional_info {
  int (*is_present)(const void *);
  void (*init)(void *);
  const struct atype_info * basetype;
};

c_fwd struct cntype_info;

c_struct counted_info {
  unsigned int dataoff : 9;
  unsigned int lenoff : 9;
  unsigned int lensigned : 1;
  unsigned int lensize : 5;
  const struct cntype_info * basetype;
};

c_struct tagged_info {
  unsigned int tagval : 16;
  unsigned int tagtype : 8;
  unsigned int construction : 6;
  unsigned int implicit : 1;
  const struct atype_info * basetype;
};

c_struct immediate_info {
  intmax_t val;
  krb5_error_code err;
};

c_enum cntype_type {
  cntype_min = 1,
  cntype_string,
  cntype_der,
  cntype_seqof,
  cntype_choice,
  cntype_max
};

c_struct cntype_info {
  enum cntype_type type;
  const void * tinfo;
};

c_struct string_info {
  krb5_error_code (*enc)(asn1buf *, uint8_t *const *, size_t);
  krb5_error_code (*dec)(const uint8_t *, size_t, uint8_t * *, size_t *);
  unsigned int tagval : 5;
};

c_struct choice_info {
  const struct atype_info * * options;
  size_t n_options;
};

c_struct seq_info {
  const struct atype_info * * fields;
  size_t n_fields;
};

c_proto krb5_error_code k5_asn1_encode_atype(asn1buf * buf, const void * val, const struct atype_info * a, taginfo * tag_out);

c_proto krb5_error_code k5_asn1_decode_atype(const taginfo * t, const uint8_t * asn1, size_t len, const struct atype_info * a, void * val);

c_proto extern krb5_error_code k5_asn1_full_encode(const void * rep, const struct atype_info * a, krb5_data * * code_out);

c_proto krb5_error_code k5_asn1_full_decode(const krb5_data * code, const struct atype_info * a, void * * rep_out);

c_struct krb5_spake_factor_st {
  int32_t type;
  krb5_data * data;
};

c_typedef struct krb5_spake_factor_st krb5_spake_factor;

c_struct krb5_spake_support_st {
  int32_t ngroups;
  int32_t * groups;
};

c_typedef struct krb5_spake_support_st krb5_spake_support;

c_struct krb5_spake_challenge_st {
  int32_t group;
  krb5_data pubkey;
  krb5_spake_factor * * factors;
};

c_typedef struct krb5_spake_challenge_st krb5_spake_challenge;

c_struct krb5_spake_response_st {
  krb5_data pubkey;
  krb5_enc_data factor;
};

c_typedef struct krb5_spake_response_st krb5_spake_response;

c_enum krb5_spake_msgtype {
  SPAKE_MSGTYPE_UNKNOWN = -1,
  SPAKE_MSGTYPE_SUPPORT = 0,
  SPAKE_MSGTYPE_CHALLENGE = 1,
  SPAKE_MSGTYPE_RESPONSE = 2,
  SPAKE_MSGTYPE_ENCDATA = 3
};

c_fwd union krb5_spake_message_choices;

c_union krb5_spake_message_choices {
  krb5_spake_support support;
  krb5_spake_challenge challenge;
  krb5_spake_response response;
  krb5_enc_data encdata;
};

c_struct krb5_pa_spake_st {
  enum krb5_spake_msgtype choice;
  union krb5_spake_message_choices u;
};

c_typedef struct krb5_pa_spake_st krb5_pa_spake;

c_proto krb5_error_code encode_krb5_spake_factor(const krb5_spake_factor * val, krb5_data * * code_out);

c_proto krb5_error_code decode_krb5_spake_factor(const krb5_data * code, krb5_spake_factor * * val_out);

c_proto krb5_error_code encode_krb5_pa_spake(const krb5_pa_spake * val, krb5_data * * code_out);

c_proto krb5_error_code decode_krb5_pa_spake(const krb5_data * code, krb5_pa_spake * * val_out);

c_typedef int aux_type_krb5_version;

c_global static const struct immediate_info aux_info_krb5_version = { 5, (-1765328381L) };

c_global const struct atype_info k5_atype_krb5_version = { atype_int_immediate, 0, &aux_info_krb5_version };

c_fn static int int32_not_minus1(const void * p) {
  return *(int32_t *)p != -1;
}

c_fn static void init_int32_minus1(void * p) {
  *(int32_t *)p = -1;
}

c_typedef krb5_boolean aux_type_boolean;

c_global const struct atype_info k5_atype_boolean = { atype_bool, (sizeof(krb5_boolean)), ((void *)0) };

c_typedef int32_t aux_type_int32;

c_global const struct atype_info k5_atype_int32 = { atype_int, (sizeof(int32_t)), ((void *)0) };

c_typedef aux_type_int32 * aux_type_int32_ptr;

c_fn static void * aux_loadptr_int32_ptr(const void * p) {
  return *(aux_type_int32_ptr *)p;
}

c_fn static void aux_storeptr_int32_ptr(void * ptr, void * val) {
  *(aux_type_int32_ptr *)val = ptr;
}

c_global static const struct ptr_info aux_info_int32_ptr = { aux_loadptr_int32_ptr, aux_storeptr_int32_ptr, &k5_atype_int32 };

c_global const struct atype_info k5_atype_int32_ptr = { atype_ptr, (sizeof(aux_type_int32_ptr)), &aux_info_int32_ptr };

c_typedef aux_type_int32_ptr aux_ptrtype_cseqof_int32;

c_typedef int32_t aux_counttype_cseqof_int32;

c_global const struct cntype_info k5_cntype_cseqof_int32 = { cntype_seqof, &k5_atype_int32_ptr };

c_fn static int aux_present_opt_int32(const void * p) {
  return *(aux_type_int32 *)p != 0;
}

c_typedef aux_type_int32 aux_type_opt_int32;

c_global static const struct optional_info aux_info_opt_int32 = { aux_present_opt_int32, ((void *)0), &k5_atype_int32 };

c_global const struct atype_info k5_atype_opt_int32 = { atype_optional, (sizeof(aux_type_opt_int32)), &aux_info_opt_int32 };

c_typedef aux_type_int32 aux_type_opt_int32_minus1;

c_global static const struct optional_info aux_info_opt_int32_minus1 = { int32_not_minus1, init_int32_minus1, &k5_atype_int32 };

c_global const struct atype_info k5_atype_opt_int32_minus1 = { atype_optional, (sizeof(aux_type_opt_int32_minus1)), &aux_info_opt_int32_minus1 };

c_typedef unsigned int aux_type_uint;

c_global const struct atype_info k5_atype_uint = { atype_uint, (sizeof(unsigned int)), ((void *)0) };

c_typedef krb5_octet aux_type_octet;

c_global const struct atype_info k5_atype_octet = { atype_uint, (sizeof(krb5_octet)), ((void *)0) };

c_typedef uint32_t aux_type_uint32;

c_global const struct atype_info k5_atype_uint32 = { atype_uint, (sizeof(uint32_t)), ((void *)0) };

c_fn static int aux_present_opt_uint(const void * p) {
  return *(aux_type_uint *)p != 0;
}

c_typedef aux_type_uint aux_type_opt_uint;

c_global static const struct optional_info aux_info_opt_uint = { aux_present_opt_uint, ((void *)0), &k5_atype_uint };

c_global const struct atype_info k5_atype_opt_uint = { atype_optional, (sizeof(aux_type_opt_uint)), &aux_info_opt_uint };

c_fn static int nonempty_data(const void * p) {
  const krb5_data * val = p;
  return (val->data != ((void *)0) && val->length != 0);
}

c_typedef char * aux_ptrtype_der;

c_typedef unsigned int aux_counttype_der;

c_global const struct cntype_info k5_cntype_der = { cntype_der, ((void *)0) };

c_typedef krb5_data aux_type_der_data;

c_global const struct counted_info aux_info_der_data = { (__builtin_offsetof(krb5_data, data) + 0 * ((sizeof((0 ? (aux_ptrtype_der *)0 : &(((krb5_data *)0)->data)))))), (__builtin_offsetof(krb5_data, length) + 0 * ((sizeof((0 ? (aux_counttype_der *)0 : &(((krb5_data *)0)->length)))))), 0, (sizeof((((krb5_data *)0)->length))), &k5_cntype_der };

c_global const struct atype_info k5_atype_der_data = { atype_counted, (sizeof(krb5_data)), &aux_info_der_data };

c_typedef aux_type_der_data aux_type_opt_der_data;

c_global static const struct optional_info aux_info_opt_der_data = { nonempty_data, ((void *)0), &k5_atype_der_data };

c_global const struct atype_info k5_atype_opt_der_data = { atype_optional, (sizeof(aux_type_opt_der_data)), &aux_info_opt_der_data };

c_typedef uint8_t * aux_ptrtype_octetstring;

c_typedef unsigned int aux_counttype_octetstring;

c_global static const struct string_info aux_info_octetstring = { k5_asn1_encode_bytestring, k5_asn1_decode_bytestring, 4 };

c_global const struct cntype_info k5_cntype_octetstring = { cntype_string, &aux_info_octetstring };

c_typedef char * aux_ptrtype_s_octetstring;

c_typedef unsigned int aux_counttype_s_octetstring;

c_global static const struct string_info aux_info_s_octetstring = { k5_asn1_encode_bytestring, k5_asn1_decode_bytestring, 4 };

c_global const struct cntype_info k5_cntype_s_octetstring = { cntype_string, &aux_info_s_octetstring };

c_typedef krb5_data aux_type_ostring_data;

c_global const struct counted_info aux_info_ostring_data = { (__builtin_offsetof(krb5_data, data) + 0 * ((sizeof((0 ? (aux_ptrtype_s_octetstring *)0 : &(((krb5_data *)0)->data)))))), (__builtin_offsetof(krb5_data, length) + 0 * ((sizeof((0 ? (aux_counttype_s_octetstring *)0 : &(((krb5_data *)0)->length)))))), 0, (sizeof((((krb5_data *)0)->length))), &k5_cntype_s_octetstring };

c_global const struct atype_info k5_atype_ostring_data = { atype_counted, (sizeof(krb5_data)), &aux_info_ostring_data };

c_typedef aux_type_ostring_data * aux_type_ostring_data_ptr;

c_fn static void * aux_loadptr_ostring_data_ptr(const void * p) {
  return *(aux_type_ostring_data_ptr *)p;
}

c_fn static void aux_storeptr_ostring_data_ptr(void * ptr, void * val) {
  *(aux_type_ostring_data_ptr *)val = ptr;
}

c_global static const struct ptr_info aux_info_ostring_data_ptr = { aux_loadptr_ostring_data_ptr, aux_storeptr_ostring_data_ptr, &k5_atype_ostring_data };

c_global const struct atype_info k5_atype_ostring_data_ptr = { atype_ptr, (sizeof(aux_type_ostring_data_ptr)), &aux_info_ostring_data_ptr };

c_typedef aux_type_ostring_data aux_type_opt_ostring_data;

c_global static const struct optional_info aux_info_opt_ostring_data = { nonempty_data, ((void *)0), &k5_atype_ostring_data };

c_global const struct atype_info k5_atype_opt_ostring_data = { atype_optional, (sizeof(aux_type_opt_ostring_data)), &aux_info_opt_ostring_data };

c_fn static int aux_present_opt_ostring_data_ptr(const void * p) {
  return *(aux_type_ostring_data_ptr *)p != 0;
}

c_typedef aux_type_ostring_data_ptr aux_type_opt_ostring_data_ptr;

c_global static const struct optional_info aux_info_opt_ostring_data_ptr = { aux_present_opt_ostring_data_ptr, ((void *)0), &k5_atype_ostring_data_ptr };

c_global const struct atype_info k5_atype_opt_ostring_data_ptr = { atype_optional, (sizeof(aux_type_opt_ostring_data_ptr)), &aux_info_opt_ostring_data_ptr };

c_typedef char * aux_ptrtype_generalstring;

c_typedef unsigned int aux_counttype_generalstring;

c_global static const struct string_info aux_info_generalstring = { k5_asn1_encode_bytestring, k5_asn1_decode_bytestring, 27 };

c_global const struct cntype_info k5_cntype_generalstring = { cntype_string, &aux_info_generalstring };

c_typedef uint8_t * aux_ptrtype_u_generalstring;

c_typedef unsigned int aux_counttype_u_generalstring;

c_global static const struct string_info aux_info_u_generalstring = { k5_asn1_encode_bytestring, k5_asn1_decode_bytestring, 27 };

c_global const struct cntype_info k5_cntype_u_generalstring = { cntype_string, &aux_info_u_generalstring };

c_typedef krb5_data aux_type_gstring_data;

c_global const struct counted_info aux_info_gstring_data = { (__builtin_offsetof(krb5_data, data) + 0 * ((sizeof((0 ? (aux_ptrtype_generalstring *)0 : &(((krb5_data *)0)->data)))))), (__builtin_offsetof(krb5_data, length) + 0 * ((sizeof((0 ? (aux_counttype_generalstring *)0 : &(((krb5_data *)0)->length)))))), 0, (sizeof((((krb5_data *)0)->length))), &k5_cntype_generalstring };

c_global const struct atype_info k5_atype_gstring_data = { atype_counted, (sizeof(krb5_data)), &aux_info_gstring_data };

c_typedef aux_type_gstring_data aux_type_opt_gstring_data;

c_global static const struct optional_info aux_info_opt_gstring_data = { nonempty_data, ((void *)0), &k5_atype_gstring_data };

c_global const struct atype_info k5_atype_opt_gstring_data = { atype_optional, (sizeof(aux_type_opt_gstring_data)), &aux_info_opt_gstring_data };

c_typedef aux_type_gstring_data * aux_type_gstring_data_ptr;

c_fn static void * aux_loadptr_gstring_data_ptr(const void * p) {
  return *(aux_type_gstring_data_ptr *)p;
}

c_fn static void aux_storeptr_gstring_data_ptr(void * ptr, void * val) {
  *(aux_type_gstring_data_ptr *)val = ptr;
}

c_global static const struct ptr_info aux_info_gstring_data_ptr = { aux_loadptr_gstring_data_ptr, aux_storeptr_gstring_data_ptr, &k5_atype_gstring_data };

c_global const struct atype_info k5_atype_gstring_data_ptr = { atype_ptr, (sizeof(aux_type_gstring_data_ptr)), &aux_info_gstring_data_ptr };

c_typedef aux_type_gstring_data_ptr aux_ptrtype_cseqof_gstring_data;

c_typedef int32_t aux_counttype_cseqof_gstring_data;

c_global const struct cntype_info k5_cntype_cseqof_gstring_data = { cntype_seqof, &k5_atype_gstring_data_ptr };

c_typedef char * aux_ptrtype_utf8string;

c_typedef unsigned int aux_counttype_utf8string;

c_global static const struct string_info aux_info_utf8string = { k5_asn1_encode_bytestring, k5_asn1_decode_bytestring, 12 };

c_global const struct cntype_info k5_cntype_utf8string = { cntype_string, &aux_info_utf8string };

c_typedef krb5_data aux_type_utf8_data;

c_global const struct counted_info aux_info_utf8_data = { (__builtin_offsetof(krb5_data, data) + 0 * ((sizeof((0 ? (aux_ptrtype_utf8string *)0 : &(((krb5_data *)0)->data)))))), (__builtin_offsetof(krb5_data, length) + 0 * ((sizeof((0 ? (aux_counttype_utf8string *)0 : &(((krb5_data *)0)->length)))))), 0, (sizeof((((krb5_data *)0)->length))), &k5_cntype_utf8string };

c_global const struct atype_info k5_atype_utf8_data = { atype_counted, (sizeof(krb5_data)), &aux_info_utf8_data };

c_typedef aux_type_utf8_data aux_type_opt_utf8_data;

c_global static const struct optional_info aux_info_opt_utf8_data = { nonempty_data, ((void *)0), &k5_atype_utf8_data };

c_global const struct atype_info k5_atype_opt_utf8_data = { atype_optional, (sizeof(aux_type_opt_utf8_data)), &aux_info_opt_utf8_data };

c_typedef aux_type_utf8_data * aux_type_utf8_data_ptr;

c_fn static void * aux_loadptr_utf8_data_ptr(const void * p) {
  return *(aux_type_utf8_data_ptr *)p;
}

c_fn static void aux_storeptr_utf8_data_ptr(void * ptr, void * val) {
  *(aux_type_utf8_data_ptr *)val = ptr;
}

c_global static const struct ptr_info aux_info_utf8_data_ptr = { aux_loadptr_utf8_data_ptr, aux_storeptr_utf8_data_ptr, &k5_atype_utf8_data };

c_global const struct atype_info k5_atype_utf8_data_ptr = { atype_ptr, (sizeof(aux_type_utf8_data_ptr)), &aux_info_utf8_data_ptr };

c_typedef aux_type_utf8_data_ptr aux_type_seqof_utf8_data;

c_global const struct atype_info k5_atype_seqof_utf8_data = { atype_nullterm_sequence_of, (sizeof(aux_type_seqof_utf8_data)), &k5_atype_utf8_data_ptr };

c_typedef char * aux_ptrtype_object_identifier;

c_typedef unsigned int aux_counttype_object_identifier;

c_global static const struct string_info aux_info_object_identifier = { k5_asn1_encode_bytestring, k5_asn1_decode_bytestring, 6 };

c_global const struct cntype_info k5_cntype_object_identifier = { cntype_string, &aux_info_object_identifier };

c_typedef krb5_data aux_type_oid_data;

c_global const struct counted_info aux_info_oid_data = { (__builtin_offsetof(krb5_data, data) + 0 * ((sizeof((0 ? (aux_ptrtype_object_identifier *)0 : &(((krb5_data *)0)->data)))))), (__builtin_offsetof(krb5_data, length) + 0 * ((sizeof((0 ? (aux_counttype_object_identifier *)0 : &(((krb5_data *)0)->length)))))), 0, (sizeof((((krb5_data *)0)->length))), &k5_cntype_object_identifier };

c_global const struct atype_info k5_atype_oid_data = { atype_counted, (sizeof(krb5_data)), &aux_info_oid_data };

c_typedef aux_type_oid_data * aux_type_oid_data_ptr;

c_fn static void * aux_loadptr_oid_data_ptr(const void * p) {
  return *(aux_type_oid_data_ptr *)p;
}

c_fn static void aux_storeptr_oid_data_ptr(void * ptr, void * val) {
  *(aux_type_oid_data_ptr *)val = ptr;
}

c_global static const struct ptr_info aux_info_oid_data_ptr = { aux_loadptr_oid_data_ptr, aux_storeptr_oid_data_ptr, &k5_atype_oid_data };

c_global const struct atype_info k5_atype_oid_data_ptr = { atype_ptr, (sizeof(aux_type_oid_data_ptr)), &aux_info_oid_data_ptr };

c_typedef krb5_principal_data aux_type_realm_of_principal_data;

c_global static const struct offset_info aux_info_realm_of_principal_data = { (__builtin_offsetof(krb5_principal_data, realm) + 0 * ((sizeof((0 ? (aux_type_gstring_data *)0 : &(((krb5_principal_data *)0)->realm)))))), &k5_atype_gstring_data };

c_global const struct atype_info k5_atype_realm_of_principal_data = { atype_offset, (sizeof(aux_type_realm_of_principal_data)), &aux_info_realm_of_principal_data };

c_typedef aux_type_realm_of_principal_data * aux_type_realm_of_principal;

c_fn static void * aux_loadptr_realm_of_principal(const void * p) {
  return *(aux_type_realm_of_principal *)p;
}

c_fn static void aux_storeptr_realm_of_principal(void * ptr, void * val) {
  *(aux_type_realm_of_principal *)val = ptr;
}

c_global static const struct ptr_info aux_info_realm_of_principal = { aux_loadptr_realm_of_principal, aux_storeptr_realm_of_principal, &k5_atype_realm_of_principal_data };

c_global const struct atype_info k5_atype_realm_of_principal = { atype_ptr, (sizeof(aux_type_realm_of_principal)), &aux_info_realm_of_principal };

c_fn static int aux_present_opt_realm_of_principal(const void * p) {
  return *(aux_type_realm_of_principal *)p != 0;
}

c_typedef aux_type_realm_of_principal aux_type_opt_realm_of_principal;

c_global static const struct optional_info aux_info_opt_realm_of_principal = { aux_present_opt_realm_of_principal, ((void *)0), &k5_atype_realm_of_principal };

c_global const struct atype_info k5_atype_opt_realm_of_principal = { atype_optional, (sizeof(aux_type_opt_realm_of_principal)), &aux_info_opt_realm_of_principal };

c_typedef krb5_principal_data aux_type_princname_0_untagged;

c_global static const struct offset_info aux_info_princname_0_untagged = { (__builtin_offsetof(krb5_principal_data, type) + 0 * ((sizeof((0 ? (aux_type_int32 *)0 : &(((krb5_principal_data *)0)->type)))))), &k5_atype_int32 };

c_global const struct atype_info k5_atype_princname_0_untagged = { atype_offset, (sizeof(aux_type_princname_0_untagged)), &aux_info_princname_0_untagged };

c_typedef aux_type_princname_0_untagged aux_type_princname_0;

c_global static const struct tagged_info aux_info_princname_0 = { 0, CONTEXT_SPECIFIC, CONSTRUCTED, 0, &k5_atype_princname_0_untagged };

c_global const struct atype_info k5_atype_princname_0 = { atype_tagged_thing, (sizeof(aux_type_princname_0)), &aux_info_princname_0 };

c_typedef krb5_principal_data aux_type_princname_1_untagged;

c_global const struct counted_info aux_info_princname_1_untagged = { (__builtin_offsetof(krb5_principal_data, data) + 0 * ((sizeof((0 ? (aux_ptrtype_cseqof_gstring_data *)0 : &(((krb5_principal_data *)0)->data)))))), (__builtin_offsetof(krb5_principal_data, length) + 0 * ((sizeof((0 ? (aux_counttype_cseqof_gstring_data *)0 : &(((krb5_principal_data *)0)->length)))))), 0, (sizeof((((krb5_principal_data *)0)->length))), &k5_cntype_cseqof_gstring_data };

c_global const struct atype_info k5_atype_princname_1_untagged = { atype_counted, (sizeof(krb5_principal_data)), &aux_info_princname_1_untagged };

c_typedef aux_type_princname_1_untagged aux_type_princname_1;

c_global static const struct tagged_info aux_info_princname_1 = { 1, CONTEXT_SPECIFIC, CONSTRUCTED, 0, &k5_atype_princname_1_untagged };

c_global const struct atype_info k5_atype_princname_1 = { atype_tagged_thing, (sizeof(aux_type_princname_1)), &aux_info_princname_1 };

c_global static const struct atype_info * princname_fields[2] = { &k5_atype_princname_0, &k5_atype_princname_1 };

c_typedef krb5_principal_data aux_type_principal_data;

c_global static const struct seq_info aux_seqinfo_principal_data = { princname_fields, (sizeof((princname_fields))) / (sizeof((princname_fields[0]))) };

c_global const struct atype_info k5_atype_principal_data = { atype_sequence, (sizeof(krb5_principal_data)), &aux_seqinfo_principal_data };

c_typedef aux_type_principal_data * aux_type_principal;

c_fn static void * aux_loadptr_principal(const void * p) {
  return *(aux_type_principal *)p;
}

c_fn static void aux_storeptr_principal(void * ptr, void * val) {
  *(aux_type_principal *)val = ptr;
}

c_global static const struct ptr_info aux_info_principal = { aux_loadptr_principal, aux_storeptr_principal, &k5_atype_principal_data };

c_global const struct atype_info k5_atype_principal = { atype_ptr, (sizeof(aux_type_principal)), &aux_info_principal };

c_fn static int aux_present_opt_principal(const void * p) {
  return *(aux_type_principal *)p != 0;
}

c_typedef aux_type_principal aux_type_opt_principal;

c_global static const struct optional_info aux_info_opt_principal = { aux_present_opt_principal, ((void *)0), &k5_atype_principal };

c_global const struct atype_info k5_atype_opt_principal = { atype_optional, (sizeof(aux_type_opt_principal)), &aux_info_opt_principal };

c_fn static krb5_error_code encode_seqno(asn1buf * buf, const void * p, taginfo * rettag) {
  uint32_t val = *(uint32_t *)p;
  rettag->asn1class = UNIVERSAL;
  rettag->construction = PRIMITIVE;
  rettag->tagnum = 2;
  k5_asn1_encode_uint(buf, val);
  return 0;
}

c_fn static krb5_error_code decode_seqno(const taginfo * t, const uint8_t * asn1, size_t len, void * p) {
  krb5_error_code ret;
  intmax_t val;
  ret = k5_asn1_decode_int(asn1, len, &val);
  if (ret)
    return ret;
  if (val < (-2147483647 - 1) || val > 4294967295U)
    return (1859794436L);
  *(uint32_t *)p = val;
  return 0;
}

c_fn static int check_seqno(const taginfo * t) {
  return (t->asn1class == UNIVERSAL && t->construction == PRIMITIVE && t->tagnum == 2);
}

c_typedef uint32_t aux_type_seqno;

c_global static const struct fn_info aux_info_seqno = { encode_seqno, decode_seqno, check_seqno, ((void *)0) };

c_global const struct atype_info k5_atype_seqno = { atype_fn, (sizeof(uint32_t)), &aux_info_seqno };

c_fn static int aux_present_opt_seqno(const void * p) {
  return *(aux_type_seqno *)p != 0;
}

c_typedef aux_type_seqno aux_type_opt_seqno;

c_global static const struct optional_info aux_info_opt_seqno = { aux_present_opt_seqno, ((void *)0), &k5_atype_seqno };

c_global const struct atype_info k5_atype_opt_seqno = { atype_optional, (sizeof(aux_type_opt_seqno)), &aux_info_opt_seqno };

c_fn static krb5_error_code encode_kerberos_time(asn1buf * buf, const void * p, taginfo * rettag) {
  time_t val = ts2tt(*(krb5_timestamp *)p);
  rettag->asn1class = UNIVERSAL;
  rettag->construction = PRIMITIVE;
  rettag->tagnum = 24;
  return k5_asn1_encode_generaltime(buf, val);
}

c_fn static krb5_error_code decode_kerberos_time(const taginfo * t, const uint8_t * asn1, size_t len, void * p) {
  krb5_error_code ret;
  time_t val;
  ret = k5_asn1_decode_generaltime(asn1, len, &val);
  if (ret)
    return ret;
  *(krb5_timestamp *)p = val;
  return 0;
}

c_fn static int check_kerberos_time(const taginfo * t) {
  return (t->asn1class == UNIVERSAL && t->construction == PRIMITIVE && t->tagnum == 24);
}

c_typedef krb5_timestamp aux_type_kerberos_time;

c_global static const struct fn_info aux_info_kerberos_time = { encode_kerberos_time, decode_kerberos_time, check_kerberos_time, ((void *)0) };

c_global const struct atype_info k5_atype_kerberos_time = { atype_fn, (sizeof(krb5_timestamp)), &aux_info_kerberos_time };

c_fn static int aux_present_opt_kerberos_time(const void * p) {
  return *(aux_type_kerberos_time *)p != 0;
}

c_typedef aux_type_kerberos_time aux_type_opt_kerberos_time;

c_global static const struct optional_info aux_info_opt_kerberos_time = { aux_present_opt_kerberos_time, ((void *)0), &k5_atype_kerberos_time };

c_global const struct atype_info k5_atype_opt_kerberos_time = { atype_optional, (sizeof(aux_type_opt_kerberos_time)), &aux_info_opt_kerberos_time };

c_typedef krb5_address aux_type_address_0_untagged;

c_global static const struct offset_info aux_info_address_0_untagged = { (__builtin_offsetof(krb5_address, addrtype) + 0 * ((sizeof((0 ? (aux_type_int32 *)0 : &(((krb5_address *)0)->addrtype)))))), &k5_atype_int32 };

c_global const struct atype_info k5_atype_address_0_untagged = { atype_offset, (sizeof(aux_type_address_0_untagged)), &aux_info_address_0_untagged };

c_typedef aux_type_address_0_untagged aux_type_address_0;

c_global static const struct tagged_info aux_info_address_0 = { 0, CONTEXT_SPECIFIC, CONSTRUCTED, 0, &k5_atype_address_0_untagged };

c_global const struct atype_info k5_atype_address_0 = { atype_tagged_thing, (sizeof(aux_type_address_0)), &aux_info_address_0 };

c_typedef krb5_address aux_type_address_1_untagged;

c_global const struct counted_info aux_info_address_1_untagged = { (__builtin_offsetof(krb5_address, contents) + 0 * ((sizeof((0 ? (aux_ptrtype_octetstring *)0 : &(((krb5_address *)0)->contents)))))), (__builtin_offsetof(krb5_address, length) + 0 * ((sizeof((0 ? (aux_counttype_octetstring *)0 : &(((krb5_address *)0)->length)))))), 0, (sizeof((((krb5_address *)0)->length))), &k5_cntype_octetstring };

c_global const struct atype_info k5_atype_address_1_untagged = { atype_counted, (sizeof(krb5_address)), &aux_info_address_1_untagged };

c_typedef aux_type_address_1_untagged aux_type_address_1;

c_global static const struct tagged_info aux_info_address_1 = { 1, CONTEXT_SPECIFIC, CONSTRUCTED, 0, &k5_atype_address_1_untagged };

c_global const struct atype_info k5_atype_address_1 = { atype_tagged_thing, (sizeof(aux_type_address_1)), &aux_info_address_1 };

c_global static const struct atype_info * address_fields[2] = { &k5_atype_address_0, &k5_atype_address_1 };

c_typedef krb5_address aux_type_address;

c_global static const struct seq_info aux_seqinfo_address = { address_fields, (sizeof((address_fields))) / (sizeof((address_fields[0]))) };

c_global const struct atype_info k5_atype_address = { atype_sequence, (sizeof(krb5_address)), &aux_seqinfo_address };

c_typedef aux_type_address * aux_type_address_ptr;

c_fn static void * aux_loadptr_address_ptr(const void * p) {
  return *(aux_type_address_ptr *)p;
}

c_fn static void aux_storeptr_address_ptr(void * ptr, void * val) {
  *(aux_type_address_ptr *)val = ptr;
}

c_global static const struct ptr_info aux_info_address_ptr = { aux_loadptr_address_ptr, aux_storeptr_address_ptr, &k5_atype_address };

c_global const struct atype_info k5_atype_address_ptr = { atype_ptr, (sizeof(aux_type_address_ptr)), &aux_info_address_ptr };

c_fn static int aux_present_opt_address_ptr(const void * p) {
  return *(aux_type_address_ptr *)p != 0;
}

c_typedef aux_type_address_ptr aux_type_opt_address_ptr;

c_global static const struct optional_info aux_info_opt_address_ptr = { aux_present_opt_address_ptr, ((void *)0), &k5_atype_address_ptr };

c_global const struct atype_info k5_atype_opt_address_ptr = { atype_optional, (sizeof(aux_type_opt_address_ptr)), &aux_info_opt_address_ptr };

c_typedef aux_type_address_ptr aux_type_seqof_host_addresses;

c_global const struct atype_info k5_atype_seqof_host_addresses = { atype_nullterm_sequence_of, (sizeof(aux_type_seqof_host_addresses)), &k5_atype_address_ptr };

c_typedef aux_type_seqof_host_addresses * aux_type_ptr_seqof_host_addresses;

c_fn static void * aux_loadptr_ptr_seqof_host_addresses(const void * p) {
  return *(aux_type_ptr_seqof_host_addresses *)p;
}

c_fn static void aux_storeptr_ptr_seqof_host_addresses(void * ptr, void * val) {
  *(aux_type_ptr_seqof_host_addresses *)val = ptr;
}

c_global static const struct ptr_info aux_info_ptr_seqof_host_addresses = { aux_loadptr_ptr_seqof_host_addresses, aux_storeptr_ptr_seqof_host_addresses, &k5_atype_seqof_host_addresses };

c_global const struct atype_info k5_atype_ptr_seqof_host_addresses = { atype_ptr, (sizeof(aux_type_ptr_seqof_host_addresses)), &aux_info_ptr_seqof_host_addresses };

c_fn static int aux_present_opt_ptr_seqof_host_addresses(const void * p) {
  const aux_type_ptr_seqof_host_addresses * val = p;
  return (*val != ((void *)0) && **val != ((void *)0));
}

c_typedef aux_type_ptr_seqof_host_addresses aux_type_opt_ptr_seqof_host_addresses;

c_global static const struct optional_info aux_info_opt_ptr_seqof_host_addresses = { aux_present_opt_ptr_seqof_host_addresses, ((void *)0), &k5_atype_ptr_seqof_host_addresses };

c_global const struct atype_info k5_atype_opt_ptr_seqof_host_addresses = { atype_optional, (sizeof(aux_type_opt_ptr_seqof_host_addresses)), &aux_info_opt_ptr_seqof_host_addresses };

c_typedef krb5_kvno aux_type_kvno;

c_global const struct atype_info k5_atype_kvno = { atype_int, (sizeof(krb5_kvno)), ((void *)0) };

c_fn static int aux_present_opt_kvno(const void * p) {
  return *(aux_type_kvno *)p != 0;
}

c_typedef aux_type_kvno aux_type_opt_kvno;

c_global static const struct optional_info aux_info_opt_kvno = { aux_present_opt_kvno, ((void *)0), &k5_atype_kvno };

c_global const struct atype_info k5_atype_opt_kvno = { atype_optional, (sizeof(aux_type_opt_kvno)), &aux_info_opt_kvno };

c_typedef krb5_enc_data aux_type_enc_data_0_untagged;

c_global static const struct offset_info aux_info_enc_data_0_untagged = { (__builtin_offsetof(krb5_enc_data, enctype) + 0 * ((sizeof((0 ? (aux_type_int32 *)0 : &(((krb5_enc_data *)0)->enctype)))))), &k5_atype_int32 };

c_global const struct atype_info k5_atype_enc_data_0_untagged = { atype_offset, (sizeof(aux_type_enc_data_0_untagged)), &aux_info_enc_data_0_untagged };

c_typedef aux_type_enc_data_0_untagged aux_type_enc_data_0;

c_global static const struct tagged_info aux_info_enc_data_0 = { 0, CONTEXT_SPECIFIC, CONSTRUCTED, 0, &k5_atype_enc_data_0_untagged };

c_global const struct atype_info k5_atype_enc_data_0 = { atype_tagged_thing, (sizeof(aux_type_enc_data_0)), &aux_info_enc_data_0 };

c_typedef krb5_enc_data aux_type_enc_data_1_untagged;

c_global static const struct offset_info aux_info_enc_data_1_untagged = { (__builtin_offsetof(krb5_enc_data, kvno) + 0 * ((sizeof((0 ? (aux_type_opt_kvno *)0 : &(((krb5_enc_data *)0)->kvno)))))), &k5_atype_opt_kvno };

c_global const struct atype_info k5_atype_enc_data_1_untagged = { atype_offset, (sizeof(aux_type_enc_data_1_untagged)), &aux_info_enc_data_1_untagged };

c_typedef aux_type_enc_data_1_untagged aux_type_enc_data_1;

c_global static const struct tagged_info aux_info_enc_data_1 = { 1, CONTEXT_SPECIFIC, CONSTRUCTED, 0, &k5_atype_enc_data_1_untagged };

c_global const struct atype_info k5_atype_enc_data_1 = { atype_tagged_thing, (sizeof(aux_type_enc_data_1)), &aux_info_enc_data_1 };

c_typedef krb5_enc_data aux_type_enc_data_2_untagged;

c_global static const struct offset_info aux_info_enc_data_2_untagged = { (__builtin_offsetof(krb5_enc_data, ciphertext) + 0 * ((sizeof((0 ? (aux_type_ostring_data *)0 : &(((krb5_enc_data *)0)->ciphertext)))))), &k5_atype_ostring_data };

c_global const struct atype_info k5_atype_enc_data_2_untagged = { atype_offset, (sizeof(aux_type_enc_data_2_untagged)), &aux_info_enc_data_2_untagged };

c_typedef aux_type_enc_data_2_untagged aux_type_enc_data_2;

c_global static const struct tagged_info aux_info_enc_data_2 = { 2, CONTEXT_SPECIFIC, CONSTRUCTED, 0, &k5_atype_enc_data_2_untagged };

c_global const struct atype_info k5_atype_enc_data_2 = { atype_tagged_thing, (sizeof(aux_type_enc_data_2)), &aux_info_enc_data_2 };

c_global static const struct atype_info * encrypted_data_fields[3] = { &k5_atype_enc_data_0, &k5_atype_enc_data_1, &k5_atype_enc_data_2 };

c_typedef krb5_enc_data aux_type_encrypted_data;

c_global static const struct seq_info aux_seqinfo_encrypted_data = { encrypted_data_fields, (sizeof((encrypted_data_fields))) / (sizeof((encrypted_data_fields[0]))) };

c_global const struct atype_info k5_atype_encrypted_data = { atype_sequence, (sizeof(krb5_enc_data)), &aux_seqinfo_encrypted_data };

c_fn static int nonempty_enc_data(const void * p) {
  const krb5_enc_data * val = p;
  return (val->ciphertext.data != ((void *)0));
}

c_typedef aux_type_encrypted_data aux_type_opt_encrypted_data;

c_global static const struct optional_info aux_info_opt_encrypted_data = { nonempty_enc_data, ((void *)0), &k5_atype_encrypted_data };

c_global const struct atype_info k5_atype_opt_encrypted_data = { atype_optional, (sizeof(aux_type_opt_encrypted_data)), &aux_info_opt_encrypted_data };

c_fn static krb5_error_code encode_krb5_flags(asn1buf * buf, const void * p, taginfo * rettag) {
  uint8_t cbuf[4];
  uint8_t * cptr = cbuf;
  store_32_be((uint32_t)*(const krb5_flags *)p, cbuf);
  rettag->asn1class = UNIVERSAL;
  rettag->construction = PRIMITIVE;
  rettag->tagnum = 3;
  return k5_asn1_encode_bitstring(buf, &cptr, 4);
}

c_fn static krb5_error_code decode_krb5_flags(const taginfo * t, const uint8_t * asn1, size_t len, void * val) {
  krb5_error_code ret;
  size_t i;
  size_t blen;
  krb5_flags f = 0;
  uint8_t * bits;
  ret = k5_asn1_decode_bitstring(asn1, len, &bits, &blen);
  if (ret)
    return ret;
  for (i = 0; i < blen && i < 4; i++)
    f |= (uint32_t)bits[i] << (8 * (3 - i));
  *(krb5_flags *)val = f;
  free(bits);
  return 0;
}

c_fn static int check_krb5_flags(const taginfo * t) {
  return (t->asn1class == UNIVERSAL && t->construction == PRIMITIVE && t->tagnum == 3);
}

c_typedef krb5_flags aux_type_krb5_flags;

c_global static const struct fn_info aux_info_krb5_flags = { encode_krb5_flags, decode_krb5_flags, check_krb5_flags, ((void *)0) };

c_global const struct atype_info k5_atype_krb5_flags = { atype_fn, (sizeof(krb5_flags)), &aux_info_krb5_flags };

c_fn static int aux_present_opt_krb5_flags(const void * p) {
  return *(aux_type_krb5_flags *)p != 0;
}

c_typedef aux_type_krb5_flags aux_type_opt_krb5_flags;

c_global static const struct optional_info aux_info_opt_krb5_flags = { aux_present_opt_krb5_flags, ((void *)0), &k5_atype_krb5_flags };

c_global const struct atype_info k5_atype_opt_krb5_flags = { atype_optional, (sizeof(aux_type_opt_krb5_flags)), &aux_info_opt_krb5_flags };

c_typedef krb5_authdata aux_type_authdata_0_untagged;

c_global static const struct offset_info aux_info_authdata_0_untagged = { (__builtin_offsetof(krb5_authdata, ad_type) + 0 * ((sizeof((0 ? (aux_type_int32 *)0 : &(((krb5_authdata *)0)->ad_type)))))), &k5_atype_int32 };

c_global const struct atype_info k5_atype_authdata_0_untagged = { atype_offset, (sizeof(aux_type_authdata_0_untagged)), &aux_info_authdata_0_untagged };

c_typedef aux_type_authdata_0_untagged aux_type_authdata_0;

c_global static const struct tagged_info aux_info_authdata_0 = { 0, CONTEXT_SPECIFIC, CONSTRUCTED, 0, &k5_atype_authdata_0_untagged };

c_global const struct atype_info k5_atype_authdata_0 = { atype_tagged_thing, (sizeof(aux_type_authdata_0)), &aux_info_authdata_0 };

c_typedef krb5_authdata aux_type_authdata_1_untagged;

c_global const struct counted_info aux_info_authdata_1_untagged = { (__builtin_offsetof(krb5_authdata, contents) + 0 * ((sizeof((0 ? (aux_ptrtype_octetstring *)0 : &(((krb5_authdata *)0)->contents)))))), (__builtin_offsetof(krb5_authdata, length) + 0 * ((sizeof((0 ? (aux_counttype_octetstring *)0 : &(((krb5_authdata *)0)->length)))))), 0, (sizeof((((krb5_authdata *)0)->length))), &k5_cntype_octetstring };

c_global const struct atype_info k5_atype_authdata_1_untagged = { atype_counted, (sizeof(krb5_authdata)), &aux_info_authdata_1_untagged };

c_typedef aux_type_authdata_1_untagged aux_type_authdata_1;

c_global static const struct tagged_info aux_info_authdata_1 = { 1, CONTEXT_SPECIFIC, CONSTRUCTED, 0, &k5_atype_authdata_1_untagged };

c_global const struct atype_info k5_atype_authdata_1 = { atype_tagged_thing, (sizeof(aux_type_authdata_1)), &aux_info_authdata_1 };

c_global static const struct atype_info * authdata_elt_fields[2] = { &k5_atype_authdata_0, &k5_atype_authdata_1 };

c_typedef krb5_authdata aux_type_authdata_elt;

c_global static const struct seq_info aux_seqinfo_authdata_elt = { authdata_elt_fields, (sizeof((authdata_elt_fields))) / (sizeof((authdata_elt_fields[0]))) };

c_global const struct atype_info k5_atype_authdata_elt = { atype_sequence, (sizeof(krb5_authdata)), &aux_seqinfo_authdata_elt };

c_typedef aux_type_authdata_elt * aux_type_authdata_elt_ptr;

c_fn static void * aux_loadptr_authdata_elt_ptr(const void * p) {
  return *(aux_type_authdata_elt_ptr *)p;
}

c_fn static void aux_storeptr_authdata_elt_ptr(void * ptr, void * val) {
  *(aux_type_authdata_elt_ptr *)val = ptr;
}

c_global static const struct ptr_info aux_info_authdata_elt_ptr = { aux_loadptr_authdata_elt_ptr, aux_storeptr_authdata_elt_ptr, &k5_atype_authdata_elt };

c_global const struct atype_info k5_atype_authdata_elt_ptr = { atype_ptr, (sizeof(aux_type_authdata_elt_ptr)), &aux_info_authdata_elt_ptr };

c_typedef aux_type_authdata_elt_ptr aux_type_auth_data;

c_global const struct atype_info k5_atype_auth_data = { atype_nonempty_nullterm_sequence_of, (sizeof(aux_type_auth_data)), &k5_atype_authdata_elt_ptr };

c_typedef aux_type_auth_data * aux_type_auth_data_ptr;

c_fn static void * aux_loadptr_auth_data_ptr(const void * p) {
  return *(aux_type_auth_data_ptr *)p;
}

c_fn static void aux_storeptr_auth_data_ptr(void * ptr, void * val) {
  *(aux_type_auth_data_ptr *)val = ptr;
}

c_global static const struct ptr_info aux_info_auth_data_ptr = { aux_loadptr_auth_data_ptr, aux_storeptr_auth_data_ptr, &k5_atype_auth_data };

c_global const struct atype_info k5_atype_auth_data_ptr = { atype_ptr, (sizeof(aux_type_auth_data_ptr)), &aux_info_auth_data_ptr };

c_fn static int aux_present_opt_auth_data_ptr(const void * p) {
  const aux_type_auth_data_ptr * val = p;
  return (*val != ((void *)0) && **val != ((void *)0));
}

c_typedef aux_type_auth_data_ptr aux_type_opt_auth_data_ptr;

c_global static const struct optional_info aux_info_opt_auth_data_ptr = { aux_present_opt_auth_data_ptr, ((void *)0), &k5_atype_auth_data_ptr };

c_global const struct atype_info k5_atype_opt_auth_data_ptr = { atype_optional, (sizeof(aux_type_opt_auth_data_ptr)), &aux_info_opt_auth_data_ptr };

c_typedef aux_type_int32 aux_type_authdata_elt_type_0;

c_global static const struct tagged_info aux_info_authdata_elt_type_0 = { 0, CONTEXT_SPECIFIC, CONSTRUCTED, 0, &k5_atype_int32 };

c_global const struct atype_info k5_atype_authdata_elt_type_0 = { atype_tagged_thing, (sizeof(aux_type_authdata_elt_type_0)), &aux_info_authdata_elt_type_0 };

c_global static const struct atype_info * authdata_elt_type_fields[1] = { &k5_atype_authdata_elt_type_0 };

c_typedef krb5_authdatatype aux_type_authdata_elt_type;

c_global static const struct seq_info aux_seqinfo_authdata_elt_type = { authdata_elt_type_fields, (sizeof((authdata_elt_type_fields))) / (sizeof((authdata_elt_type_fields[0]))) };

c_global const struct atype_info k5_atype_authdata_elt_type = { atype_sequence, (sizeof(krb5_authdatatype)), &aux_seqinfo_authdata_elt_type };

c_typedef aux_type_authdata_elt_type * aux_type_ptr_authdata_elt_type;

c_fn static void * aux_loadptr_ptr_authdata_elt_type(const void * p) {
  return *(aux_type_ptr_authdata_elt_type *)p;
}

c_fn static void aux_storeptr_ptr_authdata_elt_type(void * ptr, void * val) {
  *(aux_type_ptr_authdata_elt_type *)val = ptr;
}

c_global static const struct ptr_info aux_info_ptr_authdata_elt_type = { aux_loadptr_ptr_authdata_elt_type, aux_storeptr_ptr_authdata_elt_type, &k5_atype_authdata_elt_type };

c_global const struct atype_info k5_atype_ptr_authdata_elt_type = { atype_ptr, (sizeof(aux_type_ptr_authdata_elt_type)), &aux_info_ptr_authdata_elt_type };

c_typedef aux_type_ptr_authdata_elt_type aux_ptrtype_cseqof_authdata_elt_type;

c_typedef unsigned int aux_counttype_cseqof_authdata_elt_type;

c_global const struct cntype_info k5_cntype_cseqof_authdata_elt_type = { cntype_seqof, &k5_atype_ptr_authdata_elt_type };

c_struct authdata_types {
  krb5_authdatatype * types;
  unsigned int ntypes;
};

c_typedef struct authdata_types aux_type_authdata_types;

c_global const struct counted_info aux_info_authdata_types = { (__builtin_offsetof(struct authdata_types, types) + 0 * ((sizeof((0 ? (aux_ptrtype_cseqof_authdata_elt_type *)0 : &(((struct authdata_types *)0)->types)))))), (__builtin_offsetof(struct authdata_types, ntypes) + 0 * ((sizeof((0 ? (aux_counttype_cseqof_authdata_elt_type *)0 : &(((struct authdata_types *)0)->ntypes)))))), 0, (sizeof((((struct authdata_types *)0)->ntypes))), &k5_cntype_cseqof_authdata_elt_type };

c_global const struct atype_info k5_atype_authdata_types = { atype_counted, (sizeof(struct authdata_types)), &aux_info_authdata_types };

c_typedef krb5_keyblock aux_type_keyblock_0_untagged;

c_global static const struct offset_info aux_info_keyblock_0_untagged = { (__builtin_offsetof(krb5_keyblock, enctype) + 0 * ((sizeof((0 ? (aux_type_int32 *)0 : &(((krb5_keyblock *)0)->enctype)))))), &k5_atype_int32 };

c_global const struct atype_info k5_atype_keyblock_0_untagged = { atype_offset, (sizeof(aux_type_keyblock_0_untagged)), &aux_info_keyblock_0_untagged };

c_typedef aux_type_keyblock_0_untagged aux_type_keyblock_0;

c_global static const struct tagged_info aux_info_keyblock_0 = { 0, CONTEXT_SPECIFIC, CONSTRUCTED, 0, &k5_atype_keyblock_0_untagged };

c_global const struct atype_info k5_atype_keyblock_0 = { atype_tagged_thing, (sizeof(aux_type_keyblock_0)), &aux_info_keyblock_0 };

c_typedef krb5_keyblock aux_type_keyblock_1_untagged;

c_global const struct counted_info aux_info_keyblock_1_untagged = { (__builtin_offsetof(krb5_keyblock, contents) + 0 * ((sizeof((0 ? (aux_ptrtype_octetstring *)0 : &(((krb5_keyblock *)0)->contents)))))), (__builtin_offsetof(krb5_keyblock, length) + 0 * ((sizeof((0 ? (aux_counttype_octetstring *)0 : &(((krb5_keyblock *)0)->length)))))), 0, (sizeof((((krb5_keyblock *)0)->length))), &k5_cntype_octetstring };

c_global const struct atype_info k5_atype_keyblock_1_untagged = { atype_counted, (sizeof(krb5_keyblock)), &aux_info_keyblock_1_untagged };

c_typedef aux_type_keyblock_1_untagged aux_type_keyblock_1;

c_global static const struct tagged_info aux_info_keyblock_1 = { 1, CONTEXT_SPECIFIC, CONSTRUCTED, 0, &k5_atype_keyblock_1_untagged };

c_global const struct atype_info k5_atype_keyblock_1 = { atype_tagged_thing, (sizeof(aux_type_keyblock_1)), &aux_info_keyblock_1 };

c_global static const struct atype_info * encryption_key_fields[2] = { &k5_atype_keyblock_0, &k5_atype_keyblock_1 };

c_typedef krb5_keyblock aux_type_encryption_key;

c_global static const struct seq_info aux_seqinfo_encryption_key = { encryption_key_fields, (sizeof((encryption_key_fields))) / (sizeof((encryption_key_fields[0]))) };

c_global const struct atype_info k5_atype_encryption_key = { atype_sequence, (sizeof(krb5_keyblock)), &aux_seqinfo_encryption_key };

c_typedef aux_type_encryption_key * aux_type_ptr_encryption_key;

c_fn static void * aux_loadptr_ptr_encryption_key(const void * p) {
  return *(aux_type_ptr_encryption_key *)p;
}

c_fn static void aux_storeptr_ptr_encryption_key(void * ptr, void * val) {
  *(aux_type_ptr_encryption_key *)val = ptr;
}

c_global static const struct ptr_info aux_info_ptr_encryption_key = { aux_loadptr_ptr_encryption_key, aux_storeptr_ptr_encryption_key, &k5_atype_encryption_key };

c_global const struct atype_info k5_atype_ptr_encryption_key = { atype_ptr, (sizeof(aux_type_ptr_encryption_key)), &aux_info_ptr_encryption_key };

c_fn static int aux_present_opt_ptr_encryption_key(const void * p) {
  return *(aux_type_ptr_encryption_key *)p != 0;
}

c_typedef aux_type_ptr_encryption_key aux_type_opt_ptr_encryption_key;

c_global static const struct optional_info aux_info_opt_ptr_encryption_key = { aux_present_opt_ptr_encryption_key, ((void *)0), &k5_atype_ptr_encryption_key };

c_global const struct atype_info k5_atype_opt_ptr_encryption_key = { atype_optional, (sizeof(aux_type_opt_ptr_encryption_key)), &aux_info_opt_ptr_encryption_key };

c_typedef krb5_checksum aux_type_checksum_0_untagged;

c_global static const struct offset_info aux_info_checksum_0_untagged = { (__builtin_offsetof(krb5_checksum, checksum_type) + 0 * ((sizeof((0 ? (aux_type_int32 *)0 : &(((krb5_checksum *)0)->checksum_type)))))), &k5_atype_int32 };

c_global const struct atype_info k5_atype_checksum_0_untagged = { atype_offset, (sizeof(aux_type_checksum_0_untagged)), &aux_info_checksum_0_untagged };

c_typedef aux_type_checksum_0_untagged aux_type_checksum_0;

c_global static const struct tagged_info aux_info_checksum_0 = { 0, CONTEXT_SPECIFIC, CONSTRUCTED, 0, &k5_atype_checksum_0_untagged };

c_global const struct atype_info k5_atype_checksum_0 = { atype_tagged_thing, (sizeof(aux_type_checksum_0)), &aux_info_checksum_0 };

c_typedef krb5_checksum aux_type_checksum_1_untagged;

c_global const struct counted_info aux_info_checksum_1_untagged = { (__builtin_offsetof(krb5_checksum, contents) + 0 * ((sizeof((0 ? (aux_ptrtype_octetstring *)0 : &(((krb5_checksum *)0)->contents)))))), (__builtin_offsetof(krb5_checksum, length) + 0 * ((sizeof((0 ? (aux_counttype_octetstring *)0 : &(((krb5_checksum *)0)->length)))))), 0, (sizeof((((krb5_checksum *)0)->length))), &k5_cntype_octetstring };

c_global const struct atype_info k5_atype_checksum_1_untagged = { atype_counted, (sizeof(krb5_checksum)), &aux_info_checksum_1_untagged };

c_typedef aux_type_checksum_1_untagged aux_type_checksum_1;

c_global static const struct tagged_info aux_info_checksum_1 = { 1, CONTEXT_SPECIFIC, CONSTRUCTED, 0, &k5_atype_checksum_1_untagged };

c_global const struct atype_info k5_atype_checksum_1 = { atype_tagged_thing, (sizeof(aux_type_checksum_1)), &aux_info_checksum_1 };

c_global static const struct atype_info * checksum_fields[2] = { &k5_atype_checksum_0, &k5_atype_checksum_1 };

c_typedef krb5_checksum aux_type_checksum;

c_global static const struct seq_info aux_seqinfo_checksum = { checksum_fields, (sizeof((checksum_fields))) / (sizeof((checksum_fields[0]))) };

c_global const struct atype_info k5_atype_checksum = { atype_sequence, (sizeof(krb5_checksum)), &aux_seqinfo_checksum };

c_typedef aux_type_checksum * aux_type_checksum_ptr;

c_fn static void * aux_loadptr_checksum_ptr(const void * p) {
  return *(aux_type_checksum_ptr *)p;
}

c_fn static void aux_storeptr_checksum_ptr(void * ptr, void * val) {
  *(aux_type_checksum_ptr *)val = ptr;
}

c_global static const struct ptr_info aux_info_checksum_ptr = { aux_loadptr_checksum_ptr, aux_storeptr_checksum_ptr, &k5_atype_checksum };

c_global const struct atype_info k5_atype_checksum_ptr = { atype_ptr, (sizeof(aux_type_checksum_ptr)), &aux_info_checksum_ptr };

c_typedef aux_type_checksum_ptr aux_type_seqof_checksum;

c_global const struct atype_info k5_atype_seqof_checksum = { atype_nullterm_sequence_of, (sizeof(aux_type_seqof_checksum)), &k5_atype_checksum_ptr };

c_typedef aux_type_seqof_checksum * aux_type_ptr_seqof_checksum;

c_fn static void * aux_loadptr_ptr_seqof_checksum(const void * p) {
  return *(aux_type_ptr_seqof_checksum *)p;
}

c_fn static void aux_storeptr_ptr_seqof_checksum(void * ptr, void * val) {
  *(aux_type_ptr_seqof_checksum *)val = ptr;
}

c_global static const struct ptr_info aux_info_ptr_seqof_checksum = { aux_loadptr_ptr_seqof_checksum, aux_storeptr_ptr_seqof_checksum, &k5_atype_seqof_checksum };

c_global const struct atype_info k5_atype_ptr_seqof_checksum = { atype_ptr, (sizeof(aux_type_ptr_seqof_checksum)), &aux_info_ptr_seqof_checksum };

c_fn static int aux_present_opt_checksum_ptr(const void * p) {
  return *(aux_type_checksum_ptr *)p != 0;
}

c_typedef aux_type_checksum_ptr aux_type_opt_checksum_ptr;

c_global static const struct optional_info aux_info_opt_checksum_ptr = { aux_present_opt_checksum_ptr, ((void *)0), &k5_atype_checksum_ptr };

c_global const struct atype_info k5_atype_opt_checksum_ptr = { atype_optional, (sizeof(aux_type_opt_checksum_ptr)), &aux_info_opt_checksum_ptr };

c_fn static krb5_error_code encode_lr_type(asn1buf * buf, const void * p, taginfo * rettag) {
  int32_t val = *(int32_t *)p;
  rettag->asn1class = UNIVERSAL;
  rettag->construction = PRIMITIVE;
  rettag->tagnum = 2;
  k5_asn1_encode_int(buf, val);
  return 0;
}

c_fn static krb5_error_code decode_lr_type(const taginfo * t, const uint8_t * asn1, size_t len, void * p) {
  krb5_error_code ret;
  intmax_t val;
  ret = k5_asn1_decode_int(asn1, len, &val);
  if (ret)
    return ret;
  if (val > (2147483647) || val < (-2147483647 - 1))
    return (1859794436L);
  *(int32_t *)p = val;
  return 0;
}

c_fn static int check_lr_type(const taginfo * t) {
  return (t->asn1class == UNIVERSAL && t->construction == PRIMITIVE && t->tagnum == 2);
}

c_typedef int32_t aux_type_last_req_type;

c_global static const struct fn_info aux_info_last_req_type = { encode_lr_type, decode_lr_type, check_lr_type, ((void *)0) };

c_global const struct atype_info k5_atype_last_req_type = { atype_fn, (sizeof(int32_t)), &aux_info_last_req_type };

c_typedef krb5_last_req_entry aux_type_last_req_0_untagged;

c_global static const struct offset_info aux_info_last_req_0_untagged = { (__builtin_offsetof(krb5_last_req_entry, lr_type) + 0 * ((sizeof((0 ? (aux_type_last_req_type *)0 : &(((krb5_last_req_entry *)0)->lr_type)))))), &k5_atype_last_req_type };

c_global const struct atype_info k5_atype_last_req_0_untagged = { atype_offset, (sizeof(aux_type_last_req_0_untagged)), &aux_info_last_req_0_untagged };

c_typedef aux_type_last_req_0_untagged aux_type_last_req_0;

c_global static const struct tagged_info aux_info_last_req_0 = { 0, CONTEXT_SPECIFIC, CONSTRUCTED, 0, &k5_atype_last_req_0_untagged };

c_global const struct atype_info k5_atype_last_req_0 = { atype_tagged_thing, (sizeof(aux_type_last_req_0)), &aux_info_last_req_0 };

c_typedef krb5_last_req_entry aux_type_last_req_1_untagged;

c_global static const struct offset_info aux_info_last_req_1_untagged = { (__builtin_offsetof(krb5_last_req_entry, value) + 0 * ((sizeof((0 ? (aux_type_kerberos_time *)0 : &(((krb5_last_req_entry *)0)->value)))))), &k5_atype_kerberos_time };

c_global const struct atype_info k5_atype_last_req_1_untagged = { atype_offset, (sizeof(aux_type_last_req_1_untagged)), &aux_info_last_req_1_untagged };

c_typedef aux_type_last_req_1_untagged aux_type_last_req_1;

c_global static const struct tagged_info aux_info_last_req_1 = { 1, CONTEXT_SPECIFIC, CONSTRUCTED, 0, &k5_atype_last_req_1_untagged };

c_global const struct atype_info k5_atype_last_req_1 = { atype_tagged_thing, (sizeof(aux_type_last_req_1)), &aux_info_last_req_1 };

c_global static const struct atype_info * lr_fields[2] = { &k5_atype_last_req_0, &k5_atype_last_req_1 };

c_typedef krb5_last_req_entry aux_type_last_req_ent;

c_global static const struct seq_info aux_seqinfo_last_req_ent = { lr_fields, (sizeof((lr_fields))) / (sizeof((lr_fields[0]))) };

c_global const struct atype_info k5_atype_last_req_ent = { atype_sequence, (sizeof(krb5_last_req_entry)), &aux_seqinfo_last_req_ent };

c_typedef aux_type_last_req_ent * aux_type_last_req_ent_ptr;

c_fn static void * aux_loadptr_last_req_ent_ptr(const void * p) {
  return *(aux_type_last_req_ent_ptr *)p;
}

c_fn static void aux_storeptr_last_req_ent_ptr(void * ptr, void * val) {
  *(aux_type_last_req_ent_ptr *)val = ptr;
}

c_global static const struct ptr_info aux_info_last_req_ent_ptr = { aux_loadptr_last_req_ent_ptr, aux_storeptr_last_req_ent_ptr, &k5_atype_last_req_ent };

c_global const struct atype_info k5_atype_last_req_ent_ptr = { atype_ptr, (sizeof(aux_type_last_req_ent_ptr)), &aux_info_last_req_ent_ptr };

c_typedef aux_type_last_req_ent_ptr aux_type_last_req;

c_global const struct atype_info k5_atype_last_req = { atype_nonempty_nullterm_sequence_of, (sizeof(aux_type_last_req)), &k5_atype_last_req_ent_ptr };

c_typedef aux_type_last_req * aux_type_last_req_ptr;

c_fn static void * aux_loadptr_last_req_ptr(const void * p) {
  return *(aux_type_last_req_ptr *)p;
}

c_fn static void aux_storeptr_last_req_ptr(void * ptr, void * val) {
  *(aux_type_last_req_ptr *)val = ptr;
}

c_global static const struct ptr_info aux_info_last_req_ptr = { aux_loadptr_last_req_ptr, aux_storeptr_last_req_ptr, &k5_atype_last_req };

c_global const struct atype_info k5_atype_last_req_ptr = { atype_ptr, (sizeof(aux_type_last_req_ptr)), &aux_info_last_req_ptr };

c_typedef aux_type_krb5_version aux_type_ticket_0;

c_global static const struct tagged_info aux_info_ticket_0 = { 0, CONTEXT_SPECIFIC, CONSTRUCTED, 0, &k5_atype_krb5_version };

c_global const struct atype_info k5_atype_ticket_0 = { atype_tagged_thing, (sizeof(aux_type_ticket_0)), &aux_info_ticket_0 };

c_typedef krb5_ticket aux_type_ticket_1_untagged;

c_global static const struct offset_info aux_info_ticket_1_untagged = { (__builtin_offsetof(krb5_ticket, server) + 0 * ((sizeof((0 ? (aux_type_realm_of_principal *)0 : &(((krb5_ticket *)0)->server)))))), &k5_atype_realm_of_principal };

c_global const struct atype_info k5_atype_ticket_1_untagged = { atype_offset, (sizeof(aux_type_ticket_1_untagged)), &aux_info_ticket_1_untagged };

c_typedef aux_type_ticket_1_untagged aux_type_ticket_1;

c_global static const struct tagged_info aux_info_ticket_1 = { 1, CONTEXT_SPECIFIC, CONSTRUCTED, 0, &k5_atype_ticket_1_untagged };

c_global const struct atype_info k5_atype_ticket_1 = { atype_tagged_thing, (sizeof(aux_type_ticket_1)), &aux_info_ticket_1 };

c_typedef krb5_ticket aux_type_ticket_2_untagged;

c_global static const struct offset_info aux_info_ticket_2_untagged = { (__builtin_offsetof(krb5_ticket, server) + 0 * ((sizeof((0 ? (aux_type_principal *)0 : &(((krb5_ticket *)0)->server)))))), &k5_atype_principal };

c_global const struct atype_info k5_atype_ticket_2_untagged = { atype_offset, (sizeof(aux_type_ticket_2_untagged)), &aux_info_ticket_2_untagged };

c_typedef aux_type_ticket_2_untagged aux_type_ticket_2;

c_global static const struct tagged_info aux_info_ticket_2 = { 2, CONTEXT_SPECIFIC, CONSTRUCTED, 0, &k5_atype_ticket_2_untagged };

c_global const struct atype_info k5_atype_ticket_2 = { atype_tagged_thing, (sizeof(aux_type_ticket_2)), &aux_info_ticket_2 };

c_typedef krb5_ticket aux_type_ticket_3_untagged;

c_global static const struct offset_info aux_info_ticket_3_untagged = { (__builtin_offsetof(krb5_ticket, enc_part) + 0 * ((sizeof((0 ? (aux_type_encrypted_data *)0 : &(((krb5_ticket *)0)->enc_part)))))), &k5_atype_encrypted_data };

c_global const struct atype_info k5_atype_ticket_3_untagged = { atype_offset, (sizeof(aux_type_ticket_3_untagged)), &aux_info_ticket_3_untagged };

c_typedef aux_type_ticket_3_untagged aux_type_ticket_3;

c_global static const struct tagged_info aux_info_ticket_3 = { 3, CONTEXT_SPECIFIC, CONSTRUCTED, 0, &k5_atype_ticket_3_untagged };

c_global const struct atype_info k5_atype_ticket_3 = { atype_tagged_thing, (sizeof(aux_type_ticket_3)), &aux_info_ticket_3 };

c_global static const struct atype_info * ticket_fields[4] = { &k5_atype_ticket_0, &k5_atype_ticket_1, &k5_atype_ticket_2, &k5_atype_ticket_3 };

c_typedef krb5_ticket aux_type_untagged_ticket;

c_global static const struct seq_info aux_seqinfo_untagged_ticket = { ticket_fields, (sizeof((ticket_fields))) / (sizeof((ticket_fields[0]))) };

c_global const struct atype_info k5_atype_untagged_ticket = { atype_sequence, (sizeof(krb5_ticket)), &aux_seqinfo_untagged_ticket };

c_typedef aux_type_untagged_ticket aux_type_ticket;

c_global static const struct tagged_info aux_info_ticket = { 1, APPLICATION, CONSTRUCTED, 0, &k5_atype_untagged_ticket };

c_global const struct atype_info k5_atype_ticket = { atype_tagged_thing, (sizeof(aux_type_ticket)), &aux_info_ticket };

c_typedef krb5_pa_data aux_type_pa_data_1_untagged;

c_global static const struct offset_info aux_info_pa_data_1_untagged = { (__builtin_offsetof(krb5_pa_data, pa_type) + 0 * ((sizeof((0 ? (aux_type_int32 *)0 : &(((krb5_pa_data *)0)->pa_type)))))), &k5_atype_int32 };

c_global const struct atype_info k5_atype_pa_data_1_untagged = { atype_offset, (sizeof(aux_type_pa_data_1_untagged)), &aux_info_pa_data_1_untagged };

c_typedef aux_type_pa_data_1_untagged aux_type_pa_data_1;

c_global static const struct tagged_info aux_info_pa_data_1 = { 1, CONTEXT_SPECIFIC, CONSTRUCTED, 0, &k5_atype_pa_data_1_untagged };

c_global const struct atype_info k5_atype_pa_data_1 = { atype_tagged_thing, (sizeof(aux_type_pa_data_1)), &aux_info_pa_data_1 };

c_typedef krb5_pa_data aux_type_pa_data_2_untagged;

c_global const struct counted_info aux_info_pa_data_2_untagged = { (__builtin_offsetof(krb5_pa_data, contents) + 0 * ((sizeof((0 ? (aux_ptrtype_octetstring *)0 : &(((krb5_pa_data *)0)->contents)))))), (__builtin_offsetof(krb5_pa_data, length) + 0 * ((sizeof((0 ? (aux_counttype_octetstring *)0 : &(((krb5_pa_data *)0)->length)))))), 0, (sizeof((((krb5_pa_data *)0)->length))), &k5_cntype_octetstring };

c_global const struct atype_info k5_atype_pa_data_2_untagged = { atype_counted, (sizeof(krb5_pa_data)), &aux_info_pa_data_2_untagged };

c_typedef aux_type_pa_data_2_untagged aux_type_pa_data_2;

c_global static const struct tagged_info aux_info_pa_data_2 = { 2, CONTEXT_SPECIFIC, CONSTRUCTED, 0, &k5_atype_pa_data_2_untagged };

c_global const struct atype_info k5_atype_pa_data_2 = { atype_tagged_thing, (sizeof(aux_type_pa_data_2)), &aux_info_pa_data_2 };

c_global static const struct atype_info * pa_data_fields[2] = { &k5_atype_pa_data_1, &k5_atype_pa_data_2 };

c_typedef krb5_pa_data aux_type_pa_data;

c_global static const struct seq_info aux_seqinfo_pa_data = { pa_data_fields, (sizeof((pa_data_fields))) / (sizeof((pa_data_fields[0]))) };

c_global const struct atype_info k5_atype_pa_data = { atype_sequence, (sizeof(krb5_pa_data)), &aux_seqinfo_pa_data };

c_typedef aux_type_pa_data * aux_type_pa_data_ptr;

c_fn static void * aux_loadptr_pa_data_ptr(const void * p) {
  return *(aux_type_pa_data_ptr *)p;
}

c_fn static void aux_storeptr_pa_data_ptr(void * ptr, void * val) {
  *(aux_type_pa_data_ptr *)val = ptr;
}

c_global static const struct ptr_info aux_info_pa_data_ptr = { aux_loadptr_pa_data_ptr, aux_storeptr_pa_data_ptr, &k5_atype_pa_data };

c_global const struct atype_info k5_atype_pa_data_ptr = { atype_ptr, (sizeof(aux_type_pa_data_ptr)), &aux_info_pa_data_ptr };

c_typedef aux_type_pa_data_ptr aux_type_seqof_pa_data;

c_global const struct atype_info k5_atype_seqof_pa_data = { atype_nullterm_sequence_of, (sizeof(aux_type_seqof_pa_data)), &k5_atype_pa_data_ptr };

c_typedef aux_type_seqof_pa_data * aux_type_ptr_seqof_pa_data;

c_fn static void * aux_loadptr_ptr_seqof_pa_data(const void * p) {
  return *(aux_type_ptr_seqof_pa_data *)p;
}

c_fn static void aux_storeptr_ptr_seqof_pa_data(void * ptr, void * val) {
  *(aux_type_ptr_seqof_pa_data *)val = ptr;
}

c_global static const struct ptr_info aux_info_ptr_seqof_pa_data = { aux_loadptr_ptr_seqof_pa_data, aux_storeptr_ptr_seqof_pa_data, &k5_atype_seqof_pa_data };

c_global const struct atype_info k5_atype_ptr_seqof_pa_data = { atype_ptr, (sizeof(aux_type_ptr_seqof_pa_data)), &aux_info_ptr_seqof_pa_data };

c_fn static int aux_present_opt_ptr_seqof_pa_data(const void * p) {
  const aux_type_ptr_seqof_pa_data * val = p;
  return (*val != ((void *)0) && **val != ((void *)0));
}

c_typedef aux_type_ptr_seqof_pa_data aux_type_opt_ptr_seqof_pa_data;

c_global static const struct optional_info aux_info_opt_ptr_seqof_pa_data = { aux_present_opt_ptr_seqof_pa_data, ((void *)0), &k5_atype_ptr_seqof_pa_data };

c_global const struct atype_info k5_atype_opt_ptr_seqof_pa_data = { atype_optional, (sizeof(aux_type_opt_ptr_seqof_pa_data)), &aux_info_opt_ptr_seqof_pa_data };

c_typedef aux_type_ticket * aux_type_ticket_ptr;

c_fn static void * aux_loadptr_ticket_ptr(const void * p) {
  return *(aux_type_ticket_ptr *)p;
}

c_fn static void aux_storeptr_ticket_ptr(void * ptr, void * val) {
  *(aux_type_ticket_ptr *)val = ptr;
}

c_global static const struct ptr_info aux_info_ticket_ptr = { aux_loadptr_ticket_ptr, aux_storeptr_ticket_ptr, &k5_atype_ticket };

c_global const struct atype_info k5_atype_ticket_ptr = { atype_ptr, (sizeof(aux_type_ticket_ptr)), &aux_info_ticket_ptr };

c_typedef aux_type_ticket_ptr aux_type_seqof_ticket;

c_global const struct atype_info k5_atype_seqof_ticket = { atype_nonempty_nullterm_sequence_of, (sizeof(aux_type_seqof_ticket)), &k5_atype_ticket_ptr };

c_typedef aux_type_seqof_ticket * aux_type_ptr_seqof_ticket;

c_fn static void * aux_loadptr_ptr_seqof_ticket(const void * p) {
  return *(aux_type_ptr_seqof_ticket *)p;
}

c_fn static void aux_storeptr_ptr_seqof_ticket(void * ptr, void * val) {
  *(aux_type_ptr_seqof_ticket *)val = ptr;
}

c_global static const struct ptr_info aux_info_ptr_seqof_ticket = { aux_loadptr_ptr_seqof_ticket, aux_storeptr_ptr_seqof_ticket, &k5_atype_seqof_ticket };

c_global const struct atype_info k5_atype_ptr_seqof_ticket = { atype_ptr, (sizeof(aux_type_ptr_seqof_ticket)), &aux_info_ptr_seqof_ticket };

c_fn static int aux_present_opt_ptr_seqof_ticket(const void * p) {
  const aux_type_ptr_seqof_ticket * val = p;
  return (*val != ((void *)0) && **val != ((void *)0));
}

c_typedef aux_type_ptr_seqof_ticket aux_type_opt_ptr_seqof_ticket;

c_global static const struct optional_info aux_info_opt_ptr_seqof_ticket = { aux_present_opt_ptr_seqof_ticket, ((void *)0), &k5_atype_ptr_seqof_ticket };

c_global const struct atype_info k5_atype_opt_ptr_seqof_ticket = { atype_optional, (sizeof(aux_type_opt_ptr_seqof_ticket)), &aux_info_opt_ptr_seqof_ticket };

c_fn static int is_enc_kdc_rep_start_set(const void * p) {
  const krb5_enc_kdc_rep_part * val = p;
  return (val->times.starttime != 0);
}

c_fn static void init_enc_kdc_rep_start(void * p) {
  krb5_enc_kdc_rep_part * val = p;
  val->times.starttime = val->times.authtime;
}

c_fn static int is_renewable_flag_set(const void * p) {
  const krb5_enc_kdc_rep_part * val = p;
  return (val->flags & 8388608);
}

c_typedef krb5_enc_kdc_rep_part aux_type_enc_kdc_rep_0_untagged;

c_global static const struct offset_info aux_info_enc_kdc_rep_0_untagged = { (__builtin_offsetof(krb5_enc_kdc_rep_part, session) + 0 * ((sizeof((0 ? (aux_type_ptr_encryption_key *)0 : &(((krb5_enc_kdc_rep_part *)0)->session)))))), &k5_atype_ptr_encryption_key };

c_global const struct atype_info k5_atype_enc_kdc_rep_0_untagged = { atype_offset, (sizeof(aux_type_enc_kdc_rep_0_untagged)), &aux_info_enc_kdc_rep_0_untagged };

c_typedef aux_type_enc_kdc_rep_0_untagged aux_type_enc_kdc_rep_0;

c_global static const struct tagged_info aux_info_enc_kdc_rep_0 = { 0, CONTEXT_SPECIFIC, CONSTRUCTED, 0, &k5_atype_enc_kdc_rep_0_untagged };

c_global const struct atype_info k5_atype_enc_kdc_rep_0 = { atype_tagged_thing, (sizeof(aux_type_enc_kdc_rep_0)), &aux_info_enc_kdc_rep_0 };

c_typedef krb5_enc_kdc_rep_part aux_type_enc_kdc_rep_1_untagged;

c_global static const struct offset_info aux_info_enc_kdc_rep_1_untagged = { (__builtin_offsetof(krb5_enc_kdc_rep_part, last_req) + 0 * ((sizeof((0 ? (aux_type_last_req_ptr *)0 : &(((krb5_enc_kdc_rep_part *)0)->last_req)))))), &k5_atype_last_req_ptr };

c_global const struct atype_info k5_atype_enc_kdc_rep_1_untagged = { atype_offset, (sizeof(aux_type_enc_kdc_rep_1_untagged)), &aux_info_enc_kdc_rep_1_untagged };

c_typedef aux_type_enc_kdc_rep_1_untagged aux_type_enc_kdc_rep_1;

c_global static const struct tagged_info aux_info_enc_kdc_rep_1 = { 1, CONTEXT_SPECIFIC, CONSTRUCTED, 0, &k5_atype_enc_kdc_rep_1_untagged };

c_global const struct atype_info k5_atype_enc_kdc_rep_1 = { atype_tagged_thing, (sizeof(aux_type_enc_kdc_rep_1)), &aux_info_enc_kdc_rep_1 };

c_typedef krb5_enc_kdc_rep_part aux_type_enc_kdc_rep_2_untagged;

c_global static const struct offset_info aux_info_enc_kdc_rep_2_untagged = { (__builtin_offsetof(krb5_enc_kdc_rep_part, nonce) + 0 * ((sizeof((0 ? (aux_type_int32 *)0 : &(((krb5_enc_kdc_rep_part *)0)->nonce)))))), &k5_atype_int32 };

c_global const struct atype_info k5_atype_enc_kdc_rep_2_untagged = { atype_offset, (sizeof(aux_type_enc_kdc_rep_2_untagged)), &aux_info_enc_kdc_rep_2_untagged };

c_typedef aux_type_enc_kdc_rep_2_untagged aux_type_enc_kdc_rep_2;

c_global static const struct tagged_info aux_info_enc_kdc_rep_2 = { 2, CONTEXT_SPECIFIC, CONSTRUCTED, 0, &k5_atype_enc_kdc_rep_2_untagged };

c_global const struct atype_info k5_atype_enc_kdc_rep_2 = { atype_tagged_thing, (sizeof(aux_type_enc_kdc_rep_2)), &aux_info_enc_kdc_rep_2 };

c_typedef krb5_enc_kdc_rep_part aux_type_enc_kdc_rep_3_untagged;

c_global static const struct offset_info aux_info_enc_kdc_rep_3_untagged = { (__builtin_offsetof(krb5_enc_kdc_rep_part, key_exp) + 0 * ((sizeof((0 ? (aux_type_opt_kerberos_time *)0 : &(((krb5_enc_kdc_rep_part *)0)->key_exp)))))), &k5_atype_opt_kerberos_time };

c_global const struct atype_info k5_atype_enc_kdc_rep_3_untagged = { atype_offset, (sizeof(aux_type_enc_kdc_rep_3_untagged)), &aux_info_enc_kdc_rep_3_untagged };

c_typedef aux_type_enc_kdc_rep_3_untagged aux_type_enc_kdc_rep_3;

c_global static const struct tagged_info aux_info_enc_kdc_rep_3 = { 3, CONTEXT_SPECIFIC, CONSTRUCTED, 0, &k5_atype_enc_kdc_rep_3_untagged };

c_global const struct atype_info k5_atype_enc_kdc_rep_3 = { atype_tagged_thing, (sizeof(aux_type_enc_kdc_rep_3)), &aux_info_enc_kdc_rep_3 };

c_typedef krb5_enc_kdc_rep_part aux_type_enc_kdc_rep_4_untagged;

c_global static const struct offset_info aux_info_enc_kdc_rep_4_untagged = { (__builtin_offsetof(krb5_enc_kdc_rep_part, flags) + 0 * ((sizeof((0 ? (aux_type_krb5_flags *)0 : &(((krb5_enc_kdc_rep_part *)0)->flags)))))), &k5_atype_krb5_flags };

c_global const struct atype_info k5_atype_enc_kdc_rep_4_untagged = { atype_offset, (sizeof(aux_type_enc_kdc_rep_4_untagged)), &aux_info_enc_kdc_rep_4_untagged };

c_typedef aux_type_enc_kdc_rep_4_untagged aux_type_enc_kdc_rep_4;

c_global static const struct tagged_info aux_info_enc_kdc_rep_4 = { 4, CONTEXT_SPECIFIC, CONSTRUCTED, 0, &k5_atype_enc_kdc_rep_4_untagged };

c_global const struct atype_info k5_atype_enc_kdc_rep_4 = { atype_tagged_thing, (sizeof(aux_type_enc_kdc_rep_4)), &aux_info_enc_kdc_rep_4 };

c_typedef krb5_enc_kdc_rep_part aux_type_enc_kdc_rep_5_untagged;

c_global static const struct offset_info aux_info_enc_kdc_rep_5_untagged = { (__builtin_offsetof(krb5_enc_kdc_rep_part, times.authtime) + 0 * ((sizeof((0 ? (aux_type_kerberos_time *)0 : &(((krb5_enc_kdc_rep_part *)0)->times.authtime)))))), &k5_atype_kerberos_time };

c_global const struct atype_info k5_atype_enc_kdc_rep_5_untagged = { atype_offset, (sizeof(aux_type_enc_kdc_rep_5_untagged)), &aux_info_enc_kdc_rep_5_untagged };

c_typedef aux_type_enc_kdc_rep_5_untagged aux_type_enc_kdc_rep_5;

c_global static const struct tagged_info aux_info_enc_kdc_rep_5 = { 5, CONTEXT_SPECIFIC, CONSTRUCTED, 0, &k5_atype_enc_kdc_rep_5_untagged };

c_global const struct atype_info k5_atype_enc_kdc_rep_5 = { atype_tagged_thing, (sizeof(aux_type_enc_kdc_rep_5)), &aux_info_enc_kdc_rep_5 };

c_typedef krb5_enc_kdc_rep_part aux_type_enc_kdc_rep_6_def_untagged;

c_global static const struct offset_info aux_info_enc_kdc_rep_6_def_untagged = { (__builtin_offsetof(krb5_enc_kdc_rep_part, times.starttime) + 0 * ((sizeof((0 ? (aux_type_kerberos_time *)0 : &(((krb5_enc_kdc_rep_part *)0)->times.starttime)))))), &k5_atype_kerberos_time };

c_global const struct atype_info k5_atype_enc_kdc_rep_6_def_untagged = { atype_offset, (sizeof(aux_type_enc_kdc_rep_6_def_untagged)), &aux_info_enc_kdc_rep_6_def_untagged };

c_typedef aux_type_enc_kdc_rep_6_def_untagged aux_type_enc_kdc_rep_6_def;

c_global static const struct tagged_info aux_info_enc_kdc_rep_6_def = { 6, CONTEXT_SPECIFIC, CONSTRUCTED, 0, &k5_atype_enc_kdc_rep_6_def_untagged };

c_global const struct atype_info k5_atype_enc_kdc_rep_6_def = { atype_tagged_thing, (sizeof(aux_type_enc_kdc_rep_6_def)), &aux_info_enc_kdc_rep_6_def };

c_typedef aux_type_enc_kdc_rep_6_def aux_type_enc_kdc_rep_6;

c_global static const struct optional_info aux_info_enc_kdc_rep_6 = { is_enc_kdc_rep_start_set, init_enc_kdc_rep_start, &k5_atype_enc_kdc_rep_6_def };

c_global const struct atype_info k5_atype_enc_kdc_rep_6 = { atype_optional, (sizeof(aux_type_enc_kdc_rep_6)), &aux_info_enc_kdc_rep_6 };

c_typedef krb5_enc_kdc_rep_part aux_type_enc_kdc_rep_7_untagged;

c_global static const struct offset_info aux_info_enc_kdc_rep_7_untagged = { (__builtin_offsetof(krb5_enc_kdc_rep_part, times.endtime) + 0 * ((sizeof((0 ? (aux_type_kerberos_time *)0 : &(((krb5_enc_kdc_rep_part *)0)->times.endtime)))))), &k5_atype_kerberos_time };

c_global const struct atype_info k5_atype_enc_kdc_rep_7_untagged = { atype_offset, (sizeof(aux_type_enc_kdc_rep_7_untagged)), &aux_info_enc_kdc_rep_7_untagged };

c_typedef aux_type_enc_kdc_rep_7_untagged aux_type_enc_kdc_rep_7;

c_global static const struct tagged_info aux_info_enc_kdc_rep_7 = { 7, CONTEXT_SPECIFIC, CONSTRUCTED, 0, &k5_atype_enc_kdc_rep_7_untagged };

c_global const struct atype_info k5_atype_enc_kdc_rep_7 = { atype_tagged_thing, (sizeof(aux_type_enc_kdc_rep_7)), &aux_info_enc_kdc_rep_7 };

c_typedef krb5_enc_kdc_rep_part aux_type_enc_kdc_rep_8_def_untagged;

c_global static const struct offset_info aux_info_enc_kdc_rep_8_def_untagged = { (__builtin_offsetof(krb5_enc_kdc_rep_part, times.renew_till) + 0 * ((sizeof((0 ? (aux_type_kerberos_time *)0 : &(((krb5_enc_kdc_rep_part *)0)->times.renew_till)))))), &k5_atype_kerberos_time };

c_global const struct atype_info k5_atype_enc_kdc_rep_8_def_untagged = { atype_offset, (sizeof(aux_type_enc_kdc_rep_8_def_untagged)), &aux_info_enc_kdc_rep_8_def_untagged };

c_typedef aux_type_enc_kdc_rep_8_def_untagged aux_type_enc_kdc_rep_8_def;

c_global static const struct tagged_info aux_info_enc_kdc_rep_8_def = { 8, CONTEXT_SPECIFIC, CONSTRUCTED, 0, &k5_atype_enc_kdc_rep_8_def_untagged };

c_global const struct atype_info k5_atype_enc_kdc_rep_8_def = { atype_tagged_thing, (sizeof(aux_type_enc_kdc_rep_8_def)), &aux_info_enc_kdc_rep_8_def };

c_typedef aux_type_enc_kdc_rep_8_def aux_type_enc_kdc_rep_8;

c_global static const struct optional_info aux_info_enc_kdc_rep_8 = { is_renewable_flag_set, ((void *)0), &k5_atype_enc_kdc_rep_8_def };

c_global const struct atype_info k5_atype_enc_kdc_rep_8 = { atype_optional, (sizeof(aux_type_enc_kdc_rep_8)), &aux_info_enc_kdc_rep_8 };

c_typedef krb5_enc_kdc_rep_part aux_type_enc_kdc_rep_9_untagged;

c_global static const struct offset_info aux_info_enc_kdc_rep_9_untagged = { (__builtin_offsetof(krb5_enc_kdc_rep_part, server) + 0 * ((sizeof((0 ? (aux_type_realm_of_principal *)0 : &(((krb5_enc_kdc_rep_part *)0)->server)))))), &k5_atype_realm_of_principal };

c_global const struct atype_info k5_atype_enc_kdc_rep_9_untagged = { atype_offset, (sizeof(aux_type_enc_kdc_rep_9_untagged)), &aux_info_enc_kdc_rep_9_untagged };

c_typedef aux_type_enc_kdc_rep_9_untagged aux_type_enc_kdc_rep_9;

c_global static const struct tagged_info aux_info_enc_kdc_rep_9 = { 9, CONTEXT_SPECIFIC, CONSTRUCTED, 0, &k5_atype_enc_kdc_rep_9_untagged };

c_global const struct atype_info k5_atype_enc_kdc_rep_9 = { atype_tagged_thing, (sizeof(aux_type_enc_kdc_rep_9)), &aux_info_enc_kdc_rep_9 };

c_typedef krb5_enc_kdc_rep_part aux_type_enc_kdc_rep_10_untagged;

c_global static const struct offset_info aux_info_enc_kdc_rep_10_untagged = { (__builtin_offsetof(krb5_enc_kdc_rep_part, server) + 0 * ((sizeof((0 ? (aux_type_principal *)0 : &(((krb5_enc_kdc_rep_part *)0)->server)))))), &k5_atype_principal };

c_global const struct atype_info k5_atype_enc_kdc_rep_10_untagged = { atype_offset, (sizeof(aux_type_enc_kdc_rep_10_untagged)), &aux_info_enc_kdc_rep_10_untagged };

c_typedef aux_type_enc_kdc_rep_10_untagged aux_type_enc_kdc_rep_10;

c_global static const struct tagged_info aux_info_enc_kdc_rep_10 = { 10, CONTEXT_SPECIFIC, CONSTRUCTED, 0, &k5_atype_enc_kdc_rep_10_untagged };

c_global const struct atype_info k5_atype_enc_kdc_rep_10 = { atype_tagged_thing, (sizeof(aux_type_enc_kdc_rep_10)), &aux_info_enc_kdc_rep_10 };

c_typedef krb5_enc_kdc_rep_part aux_type_enc_kdc_rep_11_untagged;

c_global static const struct offset_info aux_info_enc_kdc_rep_11_untagged = { (__builtin_offsetof(krb5_enc_kdc_rep_part, caddrs) + 0 * ((sizeof((0 ? (aux_type_opt_ptr_seqof_host_addresses *)0 : &(((krb5_enc_kdc_rep_part *)0)->caddrs)))))), &k5_atype_opt_ptr_seqof_host_addresses };

c_global const struct atype_info k5_atype_enc_kdc_rep_11_untagged = { atype_offset, (sizeof(aux_type_enc_kdc_rep_11_untagged)), &aux_info_enc_kdc_rep_11_untagged };

c_typedef aux_type_enc_kdc_rep_11_untagged aux_type_enc_kdc_rep_11;

c_global static const struct tagged_info aux_info_enc_kdc_rep_11 = { 11, CONTEXT_SPECIFIC, CONSTRUCTED, 0, &k5_atype_enc_kdc_rep_11_untagged };

c_global const struct atype_info k5_atype_enc_kdc_rep_11 = { atype_tagged_thing, (sizeof(aux_type_enc_kdc_rep_11)), &aux_info_enc_kdc_rep_11 };

c_typedef krb5_enc_kdc_rep_part aux_type_enc_kdc_rep_12_untagged;

c_global static const struct offset_info aux_info_enc_kdc_rep_12_untagged = { (__builtin_offsetof(krb5_enc_kdc_rep_part, enc_padata) + 0 * ((sizeof((0 ? (aux_type_opt_ptr_seqof_pa_data *)0 : &(((krb5_enc_kdc_rep_part *)0)->enc_padata)))))), &k5_atype_opt_ptr_seqof_pa_data };

c_global const struct atype_info k5_atype_enc_kdc_rep_12_untagged = { atype_offset, (sizeof(aux_type_enc_kdc_rep_12_untagged)), &aux_info_enc_kdc_rep_12_untagged };

c_typedef aux_type_enc_kdc_rep_12_untagged aux_type_enc_kdc_rep_12;

c_global static const struct tagged_info aux_info_enc_kdc_rep_12 = { 12, CONTEXT_SPECIFIC, CONSTRUCTED, 0, &k5_atype_enc_kdc_rep_12_untagged };

c_global const struct atype_info k5_atype_enc_kdc_rep_12 = { atype_tagged_thing, (sizeof(aux_type_enc_kdc_rep_12)), &aux_info_enc_kdc_rep_12 };

c_global static const struct atype_info * enc_kdc_rep_part_fields[13] = {
  &k5_atype_enc_kdc_rep_0, &k5_atype_enc_kdc_rep_1, &k5_atype_enc_kdc_rep_2, &k5_atype_enc_kdc_rep_3, &k5_atype_enc_kdc_rep_4, &k5_atype_enc_kdc_rep_5, &k5_atype_enc_kdc_rep_6, &k5_atype_enc_kdc_rep_7,
  &k5_atype_enc_kdc_rep_8, &k5_atype_enc_kdc_rep_9, &k5_atype_enc_kdc_rep_10, &k5_atype_enc_kdc_rep_11, &k5_atype_enc_kdc_rep_12
};

c_typedef krb5_enc_kdc_rep_part aux_type_enc_kdc_rep_part;

c_global static const struct seq_info aux_seqinfo_enc_kdc_rep_part = { enc_kdc_rep_part_fields, (sizeof((enc_kdc_rep_part_fields))) / (sizeof((enc_kdc_rep_part_fields[0]))) };

c_global const struct atype_info k5_atype_enc_kdc_rep_part = { atype_sequence, (sizeof(krb5_enc_kdc_rep_part)), &aux_seqinfo_enc_kdc_rep_part };

c_struct kdc_req_hack {
  krb5_kdc_req v;
  krb5_data server_realm;
};

c_typedef struct kdc_req_hack kdc_req_hack;

c_typedef kdc_req_hack aux_type_req_body_0_untagged;

c_global static const struct offset_info aux_info_req_body_0_untagged = { (__builtin_offsetof(kdc_req_hack, v.kdc_options) + 0 * ((sizeof((0 ? (aux_type_krb5_flags *)0 : &(((kdc_req_hack *)0)->v.kdc_options)))))), &k5_atype_krb5_flags };

c_global const struct atype_info k5_atype_req_body_0_untagged = { atype_offset, (sizeof(aux_type_req_body_0_untagged)), &aux_info_req_body_0_untagged };

c_typedef aux_type_req_body_0_untagged aux_type_req_body_0;

c_global static const struct tagged_info aux_info_req_body_0 = { 0, CONTEXT_SPECIFIC, CONSTRUCTED, 0, &k5_atype_req_body_0_untagged };

c_global const struct atype_info k5_atype_req_body_0 = { atype_tagged_thing, (sizeof(aux_type_req_body_0)), &aux_info_req_body_0 };

c_typedef kdc_req_hack aux_type_req_body_1_untagged;

c_global static const struct offset_info aux_info_req_body_1_untagged = { (__builtin_offsetof(kdc_req_hack, v.client) + 0 * ((sizeof((0 ? (aux_type_opt_principal *)0 : &(((kdc_req_hack *)0)->v.client)))))), &k5_atype_opt_principal };

c_global const struct atype_info k5_atype_req_body_1_untagged = { atype_offset, (sizeof(aux_type_req_body_1_untagged)), &aux_info_req_body_1_untagged };

c_typedef aux_type_req_body_1_untagged aux_type_req_body_1;

c_global static const struct tagged_info aux_info_req_body_1 = { 1, CONTEXT_SPECIFIC, CONSTRUCTED, 0, &k5_atype_req_body_1_untagged };

c_global const struct atype_info k5_atype_req_body_1 = { atype_tagged_thing, (sizeof(aux_type_req_body_1)), &aux_info_req_body_1 };

c_typedef kdc_req_hack aux_type_req_body_2_untagged;

c_global static const struct offset_info aux_info_req_body_2_untagged = { (__builtin_offsetof(kdc_req_hack, server_realm) + 0 * ((sizeof((0 ? (aux_type_gstring_data *)0 : &(((kdc_req_hack *)0)->server_realm)))))), &k5_atype_gstring_data };

c_global const struct atype_info k5_atype_req_body_2_untagged = { atype_offset, (sizeof(aux_type_req_body_2_untagged)), &aux_info_req_body_2_untagged };

c_typedef aux_type_req_body_2_untagged aux_type_req_body_2;

c_global static const struct tagged_info aux_info_req_body_2 = { 2, CONTEXT_SPECIFIC, CONSTRUCTED, 0, &k5_atype_req_body_2_untagged };

c_global const struct atype_info k5_atype_req_body_2 = { atype_tagged_thing, (sizeof(aux_type_req_body_2)), &aux_info_req_body_2 };

c_typedef kdc_req_hack aux_type_req_body_3_untagged;

c_global static const struct offset_info aux_info_req_body_3_untagged = { (__builtin_offsetof(kdc_req_hack, v.server) + 0 * ((sizeof((0 ? (aux_type_opt_principal *)0 : &(((kdc_req_hack *)0)->v.server)))))), &k5_atype_opt_principal };

c_global const struct atype_info k5_atype_req_body_3_untagged = { atype_offset, (sizeof(aux_type_req_body_3_untagged)), &aux_info_req_body_3_untagged };

c_typedef aux_type_req_body_3_untagged aux_type_req_body_3;

c_global static const struct tagged_info aux_info_req_body_3 = { 3, CONTEXT_SPECIFIC, CONSTRUCTED, 0, &k5_atype_req_body_3_untagged };

c_global const struct atype_info k5_atype_req_body_3 = { atype_tagged_thing, (sizeof(aux_type_req_body_3)), &aux_info_req_body_3 };

c_typedef kdc_req_hack aux_type_req_body_4_untagged;

c_global static const struct offset_info aux_info_req_body_4_untagged = { (__builtin_offsetof(kdc_req_hack, v.from) + 0 * ((sizeof((0 ? (aux_type_opt_kerberos_time *)0 : &(((kdc_req_hack *)0)->v.from)))))), &k5_atype_opt_kerberos_time };

c_global const struct atype_info k5_atype_req_body_4_untagged = { atype_offset, (sizeof(aux_type_req_body_4_untagged)), &aux_info_req_body_4_untagged };

c_typedef aux_type_req_body_4_untagged aux_type_req_body_4;

c_global static const struct tagged_info aux_info_req_body_4 = { 4, CONTEXT_SPECIFIC, CONSTRUCTED, 0, &k5_atype_req_body_4_untagged };

c_global const struct atype_info k5_atype_req_body_4 = { atype_tagged_thing, (sizeof(aux_type_req_body_4)), &aux_info_req_body_4 };

c_typedef kdc_req_hack aux_type_req_body_5_untagged;

c_global static const struct offset_info aux_info_req_body_5_untagged = { (__builtin_offsetof(kdc_req_hack, v.till) + 0 * ((sizeof((0 ? (aux_type_kerberos_time *)0 : &(((kdc_req_hack *)0)->v.till)))))), &k5_atype_kerberos_time };

c_global const struct atype_info k5_atype_req_body_5_untagged = { atype_offset, (sizeof(aux_type_req_body_5_untagged)), &aux_info_req_body_5_untagged };

c_typedef aux_type_req_body_5_untagged aux_type_req_body_5;

c_global static const struct tagged_info aux_info_req_body_5 = { 5, CONTEXT_SPECIFIC, CONSTRUCTED, 0, &k5_atype_req_body_5_untagged };

c_global const struct atype_info k5_atype_req_body_5 = { atype_tagged_thing, (sizeof(aux_type_req_body_5)), &aux_info_req_body_5 };

c_typedef kdc_req_hack aux_type_req_body_6_untagged;

c_global static const struct offset_info aux_info_req_body_6_untagged = { (__builtin_offsetof(kdc_req_hack, v.rtime) + 0 * ((sizeof((0 ? (aux_type_opt_kerberos_time *)0 : &(((kdc_req_hack *)0)->v.rtime)))))), &k5_atype_opt_kerberos_time };

c_global const struct atype_info k5_atype_req_body_6_untagged = { atype_offset, (sizeof(aux_type_req_body_6_untagged)), &aux_info_req_body_6_untagged };

c_typedef aux_type_req_body_6_untagged aux_type_req_body_6;

c_global static const struct tagged_info aux_info_req_body_6 = { 6, CONTEXT_SPECIFIC, CONSTRUCTED, 0, &k5_atype_req_body_6_untagged };

c_global const struct atype_info k5_atype_req_body_6 = { atype_tagged_thing, (sizeof(aux_type_req_body_6)), &aux_info_req_body_6 };

c_typedef kdc_req_hack aux_type_req_body_7_untagged;

c_global static const struct offset_info aux_info_req_body_7_untagged = { (__builtin_offsetof(kdc_req_hack, v.nonce) + 0 * ((sizeof((0 ? (aux_type_int32 *)0 : &(((kdc_req_hack *)0)->v.nonce)))))), &k5_atype_int32 };

c_global const struct atype_info k5_atype_req_body_7_untagged = { atype_offset, (sizeof(aux_type_req_body_7_untagged)), &aux_info_req_body_7_untagged };

c_typedef aux_type_req_body_7_untagged aux_type_req_body_7;

c_global static const struct tagged_info aux_info_req_body_7 = { 7, CONTEXT_SPECIFIC, CONSTRUCTED, 0, &k5_atype_req_body_7_untagged };

c_global const struct atype_info k5_atype_req_body_7 = { atype_tagged_thing, (sizeof(aux_type_req_body_7)), &aux_info_req_body_7 };

c_typedef kdc_req_hack aux_type_req_body_8_untagged;

c_global const struct counted_info aux_info_req_body_8_untagged = { (__builtin_offsetof(kdc_req_hack, v.ktype) + 0 * ((sizeof((0 ? (aux_ptrtype_cseqof_int32 *)0 : &(((kdc_req_hack *)0)->v.ktype)))))), (__builtin_offsetof(kdc_req_hack, v.nktypes) + 0 * ((sizeof((0 ? (aux_counttype_cseqof_int32 *)0 : &(((kdc_req_hack *)0)->v.nktypes)))))), 0, (sizeof((((kdc_req_hack *)0)->v.nktypes))), &k5_cntype_cseqof_int32 };

c_global const struct atype_info k5_atype_req_body_8_untagged = { atype_counted, (sizeof(kdc_req_hack)), &aux_info_req_body_8_untagged };

c_typedef aux_type_req_body_8_untagged aux_type_req_body_8;

c_global static const struct tagged_info aux_info_req_body_8 = { 8, CONTEXT_SPECIFIC, CONSTRUCTED, 0, &k5_atype_req_body_8_untagged };

c_global const struct atype_info k5_atype_req_body_8 = { atype_tagged_thing, (sizeof(aux_type_req_body_8)), &aux_info_req_body_8 };

c_typedef kdc_req_hack aux_type_req_body_9_untagged;

c_global static const struct offset_info aux_info_req_body_9_untagged = { (__builtin_offsetof(kdc_req_hack, v.addresses) + 0 * ((sizeof((0 ? (aux_type_opt_ptr_seqof_host_addresses *)0 : &(((kdc_req_hack *)0)->v.addresses)))))), &k5_atype_opt_ptr_seqof_host_addresses };

c_global const struct atype_info k5_atype_req_body_9_untagged = { atype_offset, (sizeof(aux_type_req_body_9_untagged)), &aux_info_req_body_9_untagged };

c_typedef aux_type_req_body_9_untagged aux_type_req_body_9;

c_global static const struct tagged_info aux_info_req_body_9 = { 9, CONTEXT_SPECIFIC, CONSTRUCTED, 0, &k5_atype_req_body_9_untagged };

c_global const struct atype_info k5_atype_req_body_9 = { atype_tagged_thing, (sizeof(aux_type_req_body_9)), &aux_info_req_body_9 };

c_typedef kdc_req_hack aux_type_req_body_10_untagged;

c_global static const struct offset_info aux_info_req_body_10_untagged = { (__builtin_offsetof(kdc_req_hack, v.authorization_data) + 0 * ((sizeof((0 ? (aux_type_opt_encrypted_data *)0 : &(((kdc_req_hack *)0)->v.authorization_data)))))), &k5_atype_opt_encrypted_data };

c_global const struct atype_info k5_atype_req_body_10_untagged = { atype_offset, (sizeof(aux_type_req_body_10_untagged)), &aux_info_req_body_10_untagged };

c_typedef aux_type_req_body_10_untagged aux_type_req_body_10;

c_global static const struct tagged_info aux_info_req_body_10 = { 10, CONTEXT_SPECIFIC, CONSTRUCTED, 0, &k5_atype_req_body_10_untagged };

c_global const struct atype_info k5_atype_req_body_10 = { atype_tagged_thing, (sizeof(aux_type_req_body_10)), &aux_info_req_body_10 };

c_typedef kdc_req_hack aux_type_req_body_11_untagged;

c_global static const struct offset_info aux_info_req_body_11_untagged = { (__builtin_offsetof(kdc_req_hack, v.second_ticket) + 0 * ((sizeof((0 ? (aux_type_opt_ptr_seqof_ticket *)0 : &(((kdc_req_hack *)0)->v.second_ticket)))))), &k5_atype_opt_ptr_seqof_ticket };

c_global const struct atype_info k5_atype_req_body_11_untagged = { atype_offset, (sizeof(aux_type_req_body_11_untagged)), &aux_info_req_body_11_untagged };

c_typedef aux_type_req_body_11_untagged aux_type_req_body_11;

c_global static const struct tagged_info aux_info_req_body_11 = { 11, CONTEXT_SPECIFIC, CONSTRUCTED, 0, &k5_atype_req_body_11_untagged };

c_global const struct atype_info k5_atype_req_body_11 = { atype_tagged_thing, (sizeof(aux_type_req_body_11)), &aux_info_req_body_11 };

c_global static const struct atype_info * kdc_req_hack_fields[12] = {
  &k5_atype_req_body_0, &k5_atype_req_body_1, &k5_atype_req_body_2, &k5_atype_req_body_3, &k5_atype_req_body_4, &k5_atype_req_body_5, &k5_atype_req_body_6, &k5_atype_req_body_7,
  &k5_atype_req_body_8, &k5_atype_req_body_9, &k5_atype_req_body_10, &k5_atype_req_body_11
};

c_typedef kdc_req_hack aux_type_kdc_req_body_hack;

c_global static const struct seq_info aux_seqinfo_kdc_req_body_hack = { kdc_req_hack_fields, (sizeof((kdc_req_hack_fields))) / (sizeof((kdc_req_hack_fields[0]))) };

c_global const struct atype_info k5_atype_kdc_req_body_hack = { atype_sequence, (sizeof(kdc_req_hack)), &aux_seqinfo_kdc_req_body_hack };

c_fn static krb5_error_code encode_kdc_req_body(asn1buf * buf, const void * p, taginfo * tag_out) {
  const krb5_kdc_req * val = p;
  kdc_req_hack h;
  h.v = *val;
  if (val->kdc_options & 8) {
    if (val->second_ticket != ((void *)0) && val->second_ticket[0] != ((void *)0))
      h.server_realm = val->second_ticket[0]->server->realm;
    else
      return (1859794433L);
  } else
    if (val->server != ((void *)0))
      h.server_realm = val->server->realm;
    else
      return (1859794433L);
  return k5_asn1_encode_atype(buf, &h, &k5_atype_kdc_req_body_hack, tag_out);
}

c_fn static void free_kdc_req_body(void * val) {
  krb5_kdc_req * req = val;
  krb5_free_principal(((void *)0), req->client);
  krb5_free_principal(((void *)0), req->server);
  free(req->ktype);
  krb5_free_addresses(((void *)0), req->addresses);
  free(req->authorization_data.ciphertext.data);
  krb5_free_tickets(((void *)0), req->second_ticket);
}

c_fn static krb5_error_code decode_kdc_req_body(const taginfo * t, const uint8_t * asn1, size_t len, void * val) {
  krb5_error_code ret;
  kdc_req_hack h;
  krb5_kdc_req * b = val;
  memset(&h, 0, (sizeof((h))));
  ret = k5_asn1_decode_atype(t, asn1, len, &k5_atype_kdc_req_body_hack, &h);
  if (ret)
    return ret;
  b->kdc_options = h.v.kdc_options;
  b->client = h.v.client;
  b->server = h.v.server;
  b->from = h.v.from;
  b->till = h.v.till;
  b->rtime = h.v.rtime;
  b->nonce = h.v.nonce;
  b->ktype = h.v.ktype;
  b->nktypes = h.v.nktypes;
  b->addresses = h.v.addresses;
  b->authorization_data = h.v.authorization_data;
  b->second_ticket = h.v.second_ticket;
  if (b->client != ((void *)0) && b->server != ((void *)0)) {
    ret = krb5int_copy_data_contents(((void *)0), &h.server_realm, &b->client->realm);
    if (ret) {
      free_kdc_req_body(b);
      free(h.server_realm.data);
      return ret;
    }
    b->server->realm = h.server_realm;
  } else
    if (b->client != ((void *)0))
      b->client->realm = h.server_realm;
    else
      if (b->server != ((void *)0))
        b->server->realm = h.server_realm;
      else
        free(h.server_realm.data);
  return 0;
}

c_fn static int check_kdc_req_body(const taginfo * t) {
  return (t->asn1class == UNIVERSAL && t->construction == CONSTRUCTED && t->tagnum == 16);
}

c_typedef krb5_kdc_req aux_type_kdc_req_body;

c_global static const struct fn_info aux_info_kdc_req_body = { encode_kdc_req_body, decode_kdc_req_body, check_kdc_req_body, free_kdc_req_body };

c_global const struct atype_info k5_atype_kdc_req_body = { atype_fn, (sizeof(krb5_kdc_req)), &aux_info_kdc_req_body };

c_typedef krb5_transited aux_type_transited_0_untagged;

c_global static const struct offset_info aux_info_transited_0_untagged = { (__builtin_offsetof(krb5_transited, tr_type) + 0 * ((sizeof((0 ? (aux_type_octet *)0 : &(((krb5_transited *)0)->tr_type)))))), &k5_atype_octet };

c_global const struct atype_info k5_atype_transited_0_untagged = { atype_offset, (sizeof(aux_type_transited_0_untagged)), &aux_info_transited_0_untagged };

c_typedef aux_type_transited_0_untagged aux_type_transited_0;

c_global static const struct tagged_info aux_info_transited_0 = { 0, CONTEXT_SPECIFIC, CONSTRUCTED, 0, &k5_atype_transited_0_untagged };

c_global const struct atype_info k5_atype_transited_0 = { atype_tagged_thing, (sizeof(aux_type_transited_0)), &aux_info_transited_0 };

c_typedef krb5_transited aux_type_transited_1_untagged;

c_global static const struct offset_info aux_info_transited_1_untagged = { (__builtin_offsetof(krb5_transited, tr_contents) + 0 * ((sizeof((0 ? (aux_type_ostring_data *)0 : &(((krb5_transited *)0)->tr_contents)))))), &k5_atype_ostring_data };

c_global const struct atype_info k5_atype_transited_1_untagged = { atype_offset, (sizeof(aux_type_transited_1_untagged)), &aux_info_transited_1_untagged };

c_typedef aux_type_transited_1_untagged aux_type_transited_1;

c_global static const struct tagged_info aux_info_transited_1 = { 1, CONTEXT_SPECIFIC, CONSTRUCTED, 0, &k5_atype_transited_1_untagged };

c_global const struct atype_info k5_atype_transited_1 = { atype_tagged_thing, (sizeof(aux_type_transited_1)), &aux_info_transited_1 };

c_global static const struct atype_info * transited_fields[2] = { &k5_atype_transited_0, &k5_atype_transited_1 };

c_typedef krb5_transited aux_type_transited;

c_global static const struct seq_info aux_seqinfo_transited = { transited_fields, (sizeof((transited_fields))) / (sizeof((transited_fields[0]))) };

c_global const struct atype_info k5_atype_transited = { atype_sequence, (sizeof(krb5_transited)), &aux_seqinfo_transited };

c_fn static int is_safe_timestamp_set(const void * p) {
  const krb5_safe * val = p;
  return (val->timestamp != 0);
}

c_typedef krb5_safe aux_type_safe_body_0_untagged;

c_global static const struct offset_info aux_info_safe_body_0_untagged = { (__builtin_offsetof(krb5_safe, user_data) + 0 * ((sizeof((0 ? (aux_type_ostring_data *)0 : &(((krb5_safe *)0)->user_data)))))), &k5_atype_ostring_data };

c_global const struct atype_info k5_atype_safe_body_0_untagged = { atype_offset, (sizeof(aux_type_safe_body_0_untagged)), &aux_info_safe_body_0_untagged };

c_typedef aux_type_safe_body_0_untagged aux_type_safe_body_0;

c_global static const struct tagged_info aux_info_safe_body_0 = { 0, CONTEXT_SPECIFIC, CONSTRUCTED, 0, &k5_atype_safe_body_0_untagged };

c_global const struct atype_info k5_atype_safe_body_0 = { atype_tagged_thing, (sizeof(aux_type_safe_body_0)), &aux_info_safe_body_0 };

c_typedef krb5_safe aux_type_safe_body_1_untagged;

c_global static const struct offset_info aux_info_safe_body_1_untagged = { (__builtin_offsetof(krb5_safe, timestamp) + 0 * ((sizeof((0 ? (aux_type_opt_kerberos_time *)0 : &(((krb5_safe *)0)->timestamp)))))), &k5_atype_opt_kerberos_time };

c_global const struct atype_info k5_atype_safe_body_1_untagged = { atype_offset, (sizeof(aux_type_safe_body_1_untagged)), &aux_info_safe_body_1_untagged };

c_typedef aux_type_safe_body_1_untagged aux_type_safe_body_1;

c_global static const struct tagged_info aux_info_safe_body_1 = { 1, CONTEXT_SPECIFIC, CONSTRUCTED, 0, &k5_atype_safe_body_1_untagged };

c_global const struct atype_info k5_atype_safe_body_1 = { atype_tagged_thing, (sizeof(aux_type_safe_body_1)), &aux_info_safe_body_1 };

c_typedef krb5_safe aux_type_safe_body_2_def_untagged;

c_global static const struct offset_info aux_info_safe_body_2_def_untagged = { (__builtin_offsetof(krb5_safe, usec) + 0 * ((sizeof((0 ? (aux_type_int32 *)0 : &(((krb5_safe *)0)->usec)))))), &k5_atype_int32 };

c_global const struct atype_info k5_atype_safe_body_2_def_untagged = { atype_offset, (sizeof(aux_type_safe_body_2_def_untagged)), &aux_info_safe_body_2_def_untagged };

c_typedef aux_type_safe_body_2_def_untagged aux_type_safe_body_2_def;

c_global static const struct tagged_info aux_info_safe_body_2_def = { 2, CONTEXT_SPECIFIC, CONSTRUCTED, 0, &k5_atype_safe_body_2_def_untagged };

c_global const struct atype_info k5_atype_safe_body_2_def = { atype_tagged_thing, (sizeof(aux_type_safe_body_2_def)), &aux_info_safe_body_2_def };

c_typedef aux_type_safe_body_2_def aux_type_safe_body_2;

c_global static const struct optional_info aux_info_safe_body_2 = { is_safe_timestamp_set, ((void *)0), &k5_atype_safe_body_2_def };

c_global const struct atype_info k5_atype_safe_body_2 = { atype_optional, (sizeof(aux_type_safe_body_2)), &aux_info_safe_body_2 };

c_typedef krb5_safe aux_type_safe_body_3_untagged;

c_global static const struct offset_info aux_info_safe_body_3_untagged = { (__builtin_offsetof(krb5_safe, seq_number) + 0 * ((sizeof((0 ? (aux_type_opt_seqno *)0 : &(((krb5_safe *)0)->seq_number)))))), &k5_atype_opt_seqno };

c_global const struct atype_info k5_atype_safe_body_3_untagged = { atype_offset, (sizeof(aux_type_safe_body_3_untagged)), &aux_info_safe_body_3_untagged };

c_typedef aux_type_safe_body_3_untagged aux_type_safe_body_3;

c_global static const struct tagged_info aux_info_safe_body_3 = { 3, CONTEXT_SPECIFIC, CONSTRUCTED, 0, &k5_atype_safe_body_3_untagged };

c_global const struct atype_info k5_atype_safe_body_3 = { atype_tagged_thing, (sizeof(aux_type_safe_body_3)), &aux_info_safe_body_3 };

c_typedef krb5_safe aux_type_safe_body_4_untagged;

c_global static const struct offset_info aux_info_safe_body_4_untagged = { (__builtin_offsetof(krb5_safe, s_address) + 0 * ((sizeof((0 ? (aux_type_address_ptr *)0 : &(((krb5_safe *)0)->s_address)))))), &k5_atype_address_ptr };

c_global const struct atype_info k5_atype_safe_body_4_untagged = { atype_offset, (sizeof(aux_type_safe_body_4_untagged)), &aux_info_safe_body_4_untagged };

c_typedef aux_type_safe_body_4_untagged aux_type_safe_body_4;

c_global static const struct tagged_info aux_info_safe_body_4 = { 4, CONTEXT_SPECIFIC, CONSTRUCTED, 0, &k5_atype_safe_body_4_untagged };

c_global const struct atype_info k5_atype_safe_body_4 = { atype_tagged_thing, (sizeof(aux_type_safe_body_4)), &aux_info_safe_body_4 };

c_typedef krb5_safe aux_type_safe_body_5_untagged;

c_global static const struct offset_info aux_info_safe_body_5_untagged = { (__builtin_offsetof(krb5_safe, r_address) + 0 * ((sizeof((0 ? (aux_type_opt_address_ptr *)0 : &(((krb5_safe *)0)->r_address)))))), &k5_atype_opt_address_ptr };

c_global const struct atype_info k5_atype_safe_body_5_untagged = { atype_offset, (sizeof(aux_type_safe_body_5_untagged)), &aux_info_safe_body_5_untagged };

c_typedef aux_type_safe_body_5_untagged aux_type_safe_body_5;

c_global static const struct tagged_info aux_info_safe_body_5 = { 5, CONTEXT_SPECIFIC, CONSTRUCTED, 0, &k5_atype_safe_body_5_untagged };

c_global const struct atype_info k5_atype_safe_body_5 = { atype_tagged_thing, (sizeof(aux_type_safe_body_5)), &aux_info_safe_body_5 };

c_global static const struct atype_info * safe_body_fields[6] = { &k5_atype_safe_body_0, &k5_atype_safe_body_1, &k5_atype_safe_body_2, &k5_atype_safe_body_3, &k5_atype_safe_body_4, &k5_atype_safe_body_5 };

c_typedef krb5_safe aux_type_safe_body;

c_global static const struct seq_info aux_seqinfo_safe_body = { safe_body_fields, (sizeof((safe_body_fields))) / (sizeof((safe_body_fields[0]))) };

c_global const struct atype_info k5_atype_safe_body = { atype_sequence, (sizeof(krb5_safe)), &aux_seqinfo_safe_body };

c_typedef krb5_cred_info aux_type_cred_info_0_untagged;

c_global static const struct offset_info aux_info_cred_info_0_untagged = { (__builtin_offsetof(krb5_cred_info, session) + 0 * ((sizeof((0 ? (aux_type_ptr_encryption_key *)0 : &(((krb5_cred_info *)0)->session)))))), &k5_atype_ptr_encryption_key };

c_global const struct atype_info k5_atype_cred_info_0_untagged = { atype_offset, (sizeof(aux_type_cred_info_0_untagged)), &aux_info_cred_info_0_untagged };

c_typedef aux_type_cred_info_0_untagged aux_type_cred_info_0;

c_global static const struct tagged_info aux_info_cred_info_0 = { 0, CONTEXT_SPECIFIC, CONSTRUCTED, 0, &k5_atype_cred_info_0_untagged };

c_global const struct atype_info k5_atype_cred_info_0 = { atype_tagged_thing, (sizeof(aux_type_cred_info_0)), &aux_info_cred_info_0 };

c_typedef krb5_cred_info aux_type_cred_info_1_untagged;

c_global static const struct offset_info aux_info_cred_info_1_untagged = { (__builtin_offsetof(krb5_cred_info, client) + 0 * ((sizeof((0 ? (aux_type_opt_realm_of_principal *)0 : &(((krb5_cred_info *)0)->client)))))), &k5_atype_opt_realm_of_principal };

c_global const struct atype_info k5_atype_cred_info_1_untagged = { atype_offset, (sizeof(aux_type_cred_info_1_untagged)), &aux_info_cred_info_1_untagged };

c_typedef aux_type_cred_info_1_untagged aux_type_cred_info_1;

c_global static const struct tagged_info aux_info_cred_info_1 = { 1, CONTEXT_SPECIFIC, CONSTRUCTED, 0, &k5_atype_cred_info_1_untagged };

c_global const struct atype_info k5_atype_cred_info_1 = { atype_tagged_thing, (sizeof(aux_type_cred_info_1)), &aux_info_cred_info_1 };

c_typedef krb5_cred_info aux_type_cred_info_2_untagged;

c_global static const struct offset_info aux_info_cred_info_2_untagged = { (__builtin_offsetof(krb5_cred_info, client) + 0 * ((sizeof((0 ? (aux_type_opt_principal *)0 : &(((krb5_cred_info *)0)->client)))))), &k5_atype_opt_principal };

c_global const struct atype_info k5_atype_cred_info_2_untagged = { atype_offset, (sizeof(aux_type_cred_info_2_untagged)), &aux_info_cred_info_2_untagged };

c_typedef aux_type_cred_info_2_untagged aux_type_cred_info_2;

c_global static const struct tagged_info aux_info_cred_info_2 = { 2, CONTEXT_SPECIFIC, CONSTRUCTED, 0, &k5_atype_cred_info_2_untagged };

c_global const struct atype_info k5_atype_cred_info_2 = { atype_tagged_thing, (sizeof(aux_type_cred_info_2)), &aux_info_cred_info_2 };

c_typedef krb5_cred_info aux_type_cred_info_3_untagged;

c_global static const struct offset_info aux_info_cred_info_3_untagged = { (__builtin_offsetof(krb5_cred_info, flags) + 0 * ((sizeof((0 ? (aux_type_opt_krb5_flags *)0 : &(((krb5_cred_info *)0)->flags)))))), &k5_atype_opt_krb5_flags };

c_global const struct atype_info k5_atype_cred_info_3_untagged = { atype_offset, (sizeof(aux_type_cred_info_3_untagged)), &aux_info_cred_info_3_untagged };

c_typedef aux_type_cred_info_3_untagged aux_type_cred_info_3;

c_global static const struct tagged_info aux_info_cred_info_3 = { 3, CONTEXT_SPECIFIC, CONSTRUCTED, 0, &k5_atype_cred_info_3_untagged };

c_global const struct atype_info k5_atype_cred_info_3 = { atype_tagged_thing, (sizeof(aux_type_cred_info_3)), &aux_info_cred_info_3 };

c_typedef krb5_cred_info aux_type_cred_info_4_untagged;

c_global static const struct offset_info aux_info_cred_info_4_untagged = { (__builtin_offsetof(krb5_cred_info, times.authtime) + 0 * ((sizeof((0 ? (aux_type_opt_kerberos_time *)0 : &(((krb5_cred_info *)0)->times.authtime)))))), &k5_atype_opt_kerberos_time };

c_global const struct atype_info k5_atype_cred_info_4_untagged = { atype_offset, (sizeof(aux_type_cred_info_4_untagged)), &aux_info_cred_info_4_untagged };

c_typedef aux_type_cred_info_4_untagged aux_type_cred_info_4;

c_global static const struct tagged_info aux_info_cred_info_4 = { 4, CONTEXT_SPECIFIC, CONSTRUCTED, 0, &k5_atype_cred_info_4_untagged };

c_global const struct atype_info k5_atype_cred_info_4 = { atype_tagged_thing, (sizeof(aux_type_cred_info_4)), &aux_info_cred_info_4 };

c_typedef krb5_cred_info aux_type_cred_info_5_untagged;

c_global static const struct offset_info aux_info_cred_info_5_untagged = { (__builtin_offsetof(krb5_cred_info, times.starttime) + 0 * ((sizeof((0 ? (aux_type_opt_kerberos_time *)0 : &(((krb5_cred_info *)0)->times.starttime)))))), &k5_atype_opt_kerberos_time };

c_global const struct atype_info k5_atype_cred_info_5_untagged = { atype_offset, (sizeof(aux_type_cred_info_5_untagged)), &aux_info_cred_info_5_untagged };

c_typedef aux_type_cred_info_5_untagged aux_type_cred_info_5;

c_global static const struct tagged_info aux_info_cred_info_5 = { 5, CONTEXT_SPECIFIC, CONSTRUCTED, 0, &k5_atype_cred_info_5_untagged };

c_global const struct atype_info k5_atype_cred_info_5 = { atype_tagged_thing, (sizeof(aux_type_cred_info_5)), &aux_info_cred_info_5 };

c_typedef krb5_cred_info aux_type_cred_info_6_untagged;

c_global static const struct offset_info aux_info_cred_info_6_untagged = { (__builtin_offsetof(krb5_cred_info, times.endtime) + 0 * ((sizeof((0 ? (aux_type_opt_kerberos_time *)0 : &(((krb5_cred_info *)0)->times.endtime)))))), &k5_atype_opt_kerberos_time };

c_global const struct atype_info k5_atype_cred_info_6_untagged = { atype_offset, (sizeof(aux_type_cred_info_6_untagged)), &aux_info_cred_info_6_untagged };

c_typedef aux_type_cred_info_6_untagged aux_type_cred_info_6;

c_global static const struct tagged_info aux_info_cred_info_6 = { 6, CONTEXT_SPECIFIC, CONSTRUCTED, 0, &k5_atype_cred_info_6_untagged };

c_global const struct atype_info k5_atype_cred_info_6 = { atype_tagged_thing, (sizeof(aux_type_cred_info_6)), &aux_info_cred_info_6 };

c_typedef krb5_cred_info aux_type_cred_info_7_untagged;

c_global static const struct offset_info aux_info_cred_info_7_untagged = { (__builtin_offsetof(krb5_cred_info, times.renew_till) + 0 * ((sizeof((0 ? (aux_type_opt_kerberos_time *)0 : &(((krb5_cred_info *)0)->times.renew_till)))))), &k5_atype_opt_kerberos_time };

c_global const struct atype_info k5_atype_cred_info_7_untagged = { atype_offset, (sizeof(aux_type_cred_info_7_untagged)), &aux_info_cred_info_7_untagged };

c_typedef aux_type_cred_info_7_untagged aux_type_cred_info_7;

c_global static const struct tagged_info aux_info_cred_info_7 = { 7, CONTEXT_SPECIFIC, CONSTRUCTED, 0, &k5_atype_cred_info_7_untagged };

c_global const struct atype_info k5_atype_cred_info_7 = { atype_tagged_thing, (sizeof(aux_type_cred_info_7)), &aux_info_cred_info_7 };

c_typedef krb5_cred_info aux_type_cred_info_8_untagged;

c_global static const struct offset_info aux_info_cred_info_8_untagged = { (__builtin_offsetof(krb5_cred_info, server) + 0 * ((sizeof((0 ? (aux_type_opt_realm_of_principal *)0 : &(((krb5_cred_info *)0)->server)))))), &k5_atype_opt_realm_of_principal };

c_global const struct atype_info k5_atype_cred_info_8_untagged = { atype_offset, (sizeof(aux_type_cred_info_8_untagged)), &aux_info_cred_info_8_untagged };

c_typedef aux_type_cred_info_8_untagged aux_type_cred_info_8;

c_global static const struct tagged_info aux_info_cred_info_8 = { 8, CONTEXT_SPECIFIC, CONSTRUCTED, 0, &k5_atype_cred_info_8_untagged };

c_global const struct atype_info k5_atype_cred_info_8 = { atype_tagged_thing, (sizeof(aux_type_cred_info_8)), &aux_info_cred_info_8 };

c_typedef krb5_cred_info aux_type_cred_info_9_untagged;

c_global static const struct offset_info aux_info_cred_info_9_untagged = { (__builtin_offsetof(krb5_cred_info, server) + 0 * ((sizeof((0 ? (aux_type_opt_principal *)0 : &(((krb5_cred_info *)0)->server)))))), &k5_atype_opt_principal };

c_global const struct atype_info k5_atype_cred_info_9_untagged = { atype_offset, (sizeof(aux_type_cred_info_9_untagged)), &aux_info_cred_info_9_untagged };

c_typedef aux_type_cred_info_9_untagged aux_type_cred_info_9;

c_global static const struct tagged_info aux_info_cred_info_9 = { 9, CONTEXT_SPECIFIC, CONSTRUCTED, 0, &k5_atype_cred_info_9_untagged };

c_global const struct atype_info k5_atype_cred_info_9 = { atype_tagged_thing, (sizeof(aux_type_cred_info_9)), &aux_info_cred_info_9 };

c_typedef krb5_cred_info aux_type_cred_info_10_untagged;

c_global static const struct offset_info aux_info_cred_info_10_untagged = { (__builtin_offsetof(krb5_cred_info, caddrs) + 0 * ((sizeof((0 ? (aux_type_opt_ptr_seqof_host_addresses *)0 : &(((krb5_cred_info *)0)->caddrs)))))), &k5_atype_opt_ptr_seqof_host_addresses };

c_global const struct atype_info k5_atype_cred_info_10_untagged = { atype_offset, (sizeof(aux_type_cred_info_10_untagged)), &aux_info_cred_info_10_untagged };

c_typedef aux_type_cred_info_10_untagged aux_type_cred_info_10;

c_global static const struct tagged_info aux_info_cred_info_10 = { 10, CONTEXT_SPECIFIC, CONSTRUCTED, 0, &k5_atype_cred_info_10_untagged };

c_global const struct atype_info k5_atype_cred_info_10 = { atype_tagged_thing, (sizeof(aux_type_cred_info_10)), &aux_info_cred_info_10 };

c_global static const struct atype_info * krb_cred_info_fields[11] = {
  &k5_atype_cred_info_0, &k5_atype_cred_info_1, &k5_atype_cred_info_2, &k5_atype_cred_info_3, &k5_atype_cred_info_4, &k5_atype_cred_info_5, &k5_atype_cred_info_6, &k5_atype_cred_info_7,
  &k5_atype_cred_info_8, &k5_atype_cred_info_9, &k5_atype_cred_info_10
};

c_typedef krb5_cred_info aux_type_cred_info;

c_global static const struct seq_info aux_seqinfo_cred_info = { krb_cred_info_fields, (sizeof((krb_cred_info_fields))) / (sizeof((krb_cred_info_fields[0]))) };

c_global const struct atype_info k5_atype_cred_info = { atype_sequence, (sizeof(krb5_cred_info)), &aux_seqinfo_cred_info };

c_typedef aux_type_cred_info * aux_type_cred_info_ptr;

c_fn static void * aux_loadptr_cred_info_ptr(const void * p) {
  return *(aux_type_cred_info_ptr *)p;
}

c_fn static void aux_storeptr_cred_info_ptr(void * ptr, void * val) {
  *(aux_type_cred_info_ptr *)val = ptr;
}

c_global static const struct ptr_info aux_info_cred_info_ptr = { aux_loadptr_cred_info_ptr, aux_storeptr_cred_info_ptr, &k5_atype_cred_info };

c_global const struct atype_info k5_atype_cred_info_ptr = { atype_ptr, (sizeof(aux_type_cred_info_ptr)), &aux_info_cred_info_ptr };

c_typedef aux_type_cred_info_ptr aux_type_seqof_cred_info;

c_global const struct atype_info k5_atype_seqof_cred_info = { atype_nullterm_sequence_of, (sizeof(aux_type_seqof_cred_info)), &k5_atype_cred_info_ptr };

c_typedef aux_type_seqof_cred_info * aux_type_ptrseqof_cred_info;

c_fn static void * aux_loadptr_ptrseqof_cred_info(const void * p) {
  return *(aux_type_ptrseqof_cred_info *)p;
}

c_fn static void aux_storeptr_ptrseqof_cred_info(void * ptr, void * val) {
  *(aux_type_ptrseqof_cred_info *)val = ptr;
}

c_global static const struct ptr_info aux_info_ptrseqof_cred_info = { aux_loadptr_ptrseqof_cred_info, aux_storeptr_ptrseqof_cred_info, &k5_atype_seqof_cred_info };

c_global const struct atype_info k5_atype_ptrseqof_cred_info = { atype_ptr, (sizeof(aux_type_ptrseqof_cred_info)), &aux_info_ptrseqof_cred_info };

c_fn static int is_salt_present(const void * p) {
  const krb5_etype_info_entry * val = p;
  return (val->length != (2147483647 * 2U + 1U));
}

c_fn static void init_no_salt(void * p) {
  krb5_etype_info_entry * val = p;
  val->length = (2147483647 * 2U + 1U);
}

c_typedef krb5_etype_info_entry aux_type_etype_info_0_untagged;

c_global static const struct offset_info aux_info_etype_info_0_untagged = { (__builtin_offsetof(krb5_etype_info_entry, etype) + 0 * ((sizeof((0 ? (aux_type_int32 *)0 : &(((krb5_etype_info_entry *)0)->etype)))))), &k5_atype_int32 };

c_global const struct atype_info k5_atype_etype_info_0_untagged = { atype_offset, (sizeof(aux_type_etype_info_0_untagged)), &aux_info_etype_info_0_untagged };

c_typedef aux_type_etype_info_0_untagged aux_type_etype_info_0;

c_global static const struct tagged_info aux_info_etype_info_0 = { 0, CONTEXT_SPECIFIC, CONSTRUCTED, 0, &k5_atype_etype_info_0_untagged };

c_global const struct atype_info k5_atype_etype_info_0 = { atype_tagged_thing, (sizeof(aux_type_etype_info_0)), &aux_info_etype_info_0 };

c_typedef krb5_etype_info_entry aux_type_etype_info_1_def_untagged;

c_global const struct counted_info aux_info_etype_info_1_def_untagged = { (__builtin_offsetof(krb5_etype_info_entry, salt) + 0 * ((sizeof((0 ? (aux_ptrtype_octetstring *)0 : &(((krb5_etype_info_entry *)0)->salt)))))), (__builtin_offsetof(krb5_etype_info_entry, length) + 0 * ((sizeof((0 ? (aux_counttype_octetstring *)0 : &(((krb5_etype_info_entry *)0)->length)))))), 0, (sizeof((((krb5_etype_info_entry *)0)->length))), &k5_cntype_octetstring };

c_global const struct atype_info k5_atype_etype_info_1_def_untagged = { atype_counted, (sizeof(krb5_etype_info_entry)), &aux_info_etype_info_1_def_untagged };

c_typedef aux_type_etype_info_1_def_untagged aux_type_etype_info_1_def;

c_global static const struct tagged_info aux_info_etype_info_1_def = { 1, CONTEXT_SPECIFIC, CONSTRUCTED, 0, &k5_atype_etype_info_1_def_untagged };

c_global const struct atype_info k5_atype_etype_info_1_def = { atype_tagged_thing, (sizeof(aux_type_etype_info_1_def)), &aux_info_etype_info_1_def };

c_typedef aux_type_etype_info_1_def aux_type_etype_info_1;

c_global static const struct optional_info aux_info_etype_info_1 = { is_salt_present, init_no_salt, &k5_atype_etype_info_1_def };

c_global const struct atype_info k5_atype_etype_info_1 = { atype_optional, (sizeof(aux_type_etype_info_1)), &aux_info_etype_info_1 };

c_global static const struct atype_info * etype_info_entry_fields[2] = { &k5_atype_etype_info_0, &k5_atype_etype_info_1 };

c_typedef krb5_etype_info_entry aux_type_etype_info_entry;

c_global static const struct seq_info aux_seqinfo_etype_info_entry = { etype_info_entry_fields, (sizeof((etype_info_entry_fields))) / (sizeof((etype_info_entry_fields[0]))) };

c_global const struct atype_info k5_atype_etype_info_entry = { atype_sequence, (sizeof(krb5_etype_info_entry)), &aux_seqinfo_etype_info_entry };

c_typedef krb5_etype_info_entry aux_type_etype_info2_1_def_untagged;

c_global const struct counted_info aux_info_etype_info2_1_def_untagged = { (__builtin_offsetof(krb5_etype_info_entry, salt) + 0 * ((sizeof((0 ? (aux_ptrtype_u_generalstring *)0 : &(((krb5_etype_info_entry *)0)->salt)))))), (__builtin_offsetof(krb5_etype_info_entry, length) + 0 * ((sizeof((0 ? (aux_counttype_u_generalstring *)0 : &(((krb5_etype_info_entry *)0)->length)))))), 0, (sizeof((((krb5_etype_info_entry *)0)->length))), &k5_cntype_u_generalstring };

c_global const struct atype_info k5_atype_etype_info2_1_def_untagged = { atype_counted, (sizeof(krb5_etype_info_entry)), &aux_info_etype_info2_1_def_untagged };

c_typedef aux_type_etype_info2_1_def_untagged aux_type_etype_info2_1_def;

c_global static const struct tagged_info aux_info_etype_info2_1_def = { 1, CONTEXT_SPECIFIC, CONSTRUCTED, 0, &k5_atype_etype_info2_1_def_untagged };

c_global const struct atype_info k5_atype_etype_info2_1_def = { atype_tagged_thing, (sizeof(aux_type_etype_info2_1_def)), &aux_info_etype_info2_1_def };

c_typedef aux_type_etype_info2_1_def aux_type_etype_info2_1;

c_global static const struct optional_info aux_info_etype_info2_1 = { is_salt_present, init_no_salt, &k5_atype_etype_info2_1_def };

c_global const struct atype_info k5_atype_etype_info2_1 = { atype_optional, (sizeof(aux_type_etype_info2_1)), &aux_info_etype_info2_1 };

c_typedef krb5_etype_info_entry aux_type_etype_info2_2_untagged;

c_global static const struct offset_info aux_info_etype_info2_2_untagged = { (__builtin_offsetof(krb5_etype_info_entry, s2kparams) + 0 * ((sizeof((0 ? (aux_type_opt_ostring_data *)0 : &(((krb5_etype_info_entry *)0)->s2kparams)))))), &k5_atype_opt_ostring_data };

c_global const struct atype_info k5_atype_etype_info2_2_untagged = { atype_offset, (sizeof(aux_type_etype_info2_2_untagged)), &aux_info_etype_info2_2_untagged };

c_typedef aux_type_etype_info2_2_untagged aux_type_etype_info2_2;

c_global static const struct tagged_info aux_info_etype_info2_2 = { 2, CONTEXT_SPECIFIC, CONSTRUCTED, 0, &k5_atype_etype_info2_2_untagged };

c_global const struct atype_info k5_atype_etype_info2_2 = { atype_tagged_thing, (sizeof(aux_type_etype_info2_2)), &aux_info_etype_info2_2 };

c_global static const struct atype_info * etype_info2_entry_fields[3] = { &k5_atype_etype_info_0, &k5_atype_etype_info2_1, &k5_atype_etype_info2_2 };

c_typedef krb5_etype_info_entry aux_type_etype_info2_entry;

c_global static const struct seq_info aux_seqinfo_etype_info2_entry = { etype_info2_entry_fields, (sizeof((etype_info2_entry_fields))) / (sizeof((etype_info2_entry_fields[0]))) };

c_global const struct atype_info k5_atype_etype_info2_entry = { atype_sequence, (sizeof(krb5_etype_info_entry)), &aux_seqinfo_etype_info2_entry };

c_typedef aux_type_etype_info_entry * aux_type_etype_info_entry_ptr;

c_fn static void * aux_loadptr_etype_info_entry_ptr(const void * p) {
  return *(aux_type_etype_info_entry_ptr *)p;
}

c_fn static void aux_storeptr_etype_info_entry_ptr(void * ptr, void * val) {
  *(aux_type_etype_info_entry_ptr *)val = ptr;
}

c_global static const struct ptr_info aux_info_etype_info_entry_ptr = { aux_loadptr_etype_info_entry_ptr, aux_storeptr_etype_info_entry_ptr, &k5_atype_etype_info_entry };

c_global const struct atype_info k5_atype_etype_info_entry_ptr = { atype_ptr, (sizeof(aux_type_etype_info_entry_ptr)), &aux_info_etype_info_entry_ptr };

c_typedef aux_type_etype_info_entry_ptr aux_type_etype_info;

c_global const struct atype_info k5_atype_etype_info = { atype_nullterm_sequence_of, (sizeof(aux_type_etype_info)), &k5_atype_etype_info_entry_ptr };

c_typedef aux_type_etype_info2_entry * aux_type_etype_info2_entry_ptr;

c_fn static void * aux_loadptr_etype_info2_entry_ptr(const void * p) {
  return *(aux_type_etype_info2_entry_ptr *)p;
}

c_fn static void aux_storeptr_etype_info2_entry_ptr(void * ptr, void * val) {
  *(aux_type_etype_info2_entry_ptr *)val = ptr;
}

c_global static const struct ptr_info aux_info_etype_info2_entry_ptr = { aux_loadptr_etype_info2_entry_ptr, aux_storeptr_etype_info2_entry_ptr, &k5_atype_etype_info2_entry };

c_global const struct atype_info k5_atype_etype_info2_entry_ptr = { atype_ptr, (sizeof(aux_type_etype_info2_entry_ptr)), &aux_info_etype_info2_entry_ptr };

c_typedef aux_type_etype_info2_entry_ptr aux_type_etype_info2;

c_global const struct atype_info k5_atype_etype_info2 = { atype_nullterm_sequence_of, (sizeof(aux_type_etype_info2)), &k5_atype_etype_info2_entry_ptr };

c_typedef krb5_sam_challenge_2 aux_type_sch_0_untagged;

c_global static const struct offset_info aux_info_sch_0_untagged = { (__builtin_offsetof(krb5_sam_challenge_2, sam_challenge_2_body) + 0 * ((sizeof((0 ? (aux_type_der_data *)0 : &(((krb5_sam_challenge_2 *)0)->sam_challenge_2_body)))))), &k5_atype_der_data };

c_global const struct atype_info k5_atype_sch_0_untagged = { atype_offset, (sizeof(aux_type_sch_0_untagged)), &aux_info_sch_0_untagged };

c_typedef aux_type_sch_0_untagged aux_type_sch_0;

c_global static const struct tagged_info aux_info_sch_0 = { 0, CONTEXT_SPECIFIC, CONSTRUCTED, 0, &k5_atype_sch_0_untagged };

c_global const struct atype_info k5_atype_sch_0 = { atype_tagged_thing, (sizeof(aux_type_sch_0)), &aux_info_sch_0 };

c_typedef krb5_sam_challenge_2 aux_type_sch_1_untagged;

c_global static const struct offset_info aux_info_sch_1_untagged = { (__builtin_offsetof(krb5_sam_challenge_2, sam_cksum) + 0 * ((sizeof((0 ? (aux_type_ptr_seqof_checksum *)0 : &(((krb5_sam_challenge_2 *)0)->sam_cksum)))))), &k5_atype_ptr_seqof_checksum };

c_global const struct atype_info k5_atype_sch_1_untagged = { atype_offset, (sizeof(aux_type_sch_1_untagged)), &aux_info_sch_1_untagged };

c_typedef aux_type_sch_1_untagged aux_type_sch_1;

c_global static const struct tagged_info aux_info_sch_1 = { 1, CONTEXT_SPECIFIC, CONSTRUCTED, 0, &k5_atype_sch_1_untagged };

c_global const struct atype_info k5_atype_sch_1 = { atype_tagged_thing, (sizeof(aux_type_sch_1)), &aux_info_sch_1 };

c_global static const struct atype_info * sam_challenge_2_fields[2] = { &k5_atype_sch_0, &k5_atype_sch_1 };

c_typedef krb5_sam_challenge_2 aux_type_sam_challenge_2;

c_global static const struct seq_info aux_seqinfo_sam_challenge_2 = { sam_challenge_2_fields, (sizeof((sam_challenge_2_fields))) / (sizeof((sam_challenge_2_fields[0]))) };

c_global const struct atype_info k5_atype_sam_challenge_2 = { atype_sequence, (sizeof(krb5_sam_challenge_2)), &aux_seqinfo_sam_challenge_2 };

c_typedef krb5_sam_challenge_2_body aux_type_schb_0_untagged;

c_global static const struct offset_info aux_info_schb_0_untagged = { (__builtin_offsetof(krb5_sam_challenge_2_body, sam_type) + 0 * ((sizeof((0 ? (aux_type_int32 *)0 : &(((krb5_sam_challenge_2_body *)0)->sam_type)))))), &k5_atype_int32 };

c_global const struct atype_info k5_atype_schb_0_untagged = { atype_offset, (sizeof(aux_type_schb_0_untagged)), &aux_info_schb_0_untagged };

c_typedef aux_type_schb_0_untagged aux_type_schb_0;

c_global static const struct tagged_info aux_info_schb_0 = { 0, CONTEXT_SPECIFIC, CONSTRUCTED, 0, &k5_atype_schb_0_untagged };

c_global const struct atype_info k5_atype_schb_0 = { atype_tagged_thing, (sizeof(aux_type_schb_0)), &aux_info_schb_0 };

c_typedef krb5_sam_challenge_2_body aux_type_schb_1_untagged;

c_global static const struct offset_info aux_info_schb_1_untagged = { (__builtin_offsetof(krb5_sam_challenge_2_body, sam_flags) + 0 * ((sizeof((0 ? (aux_type_krb5_flags *)0 : &(((krb5_sam_challenge_2_body *)0)->sam_flags)))))), &k5_atype_krb5_flags };

c_global const struct atype_info k5_atype_schb_1_untagged = { atype_offset, (sizeof(aux_type_schb_1_untagged)), &aux_info_schb_1_untagged };

c_typedef aux_type_schb_1_untagged aux_type_schb_1;

c_global static const struct tagged_info aux_info_schb_1 = { 1, CONTEXT_SPECIFIC, CONSTRUCTED, 0, &k5_atype_schb_1_untagged };

c_global const struct atype_info k5_atype_schb_1 = { atype_tagged_thing, (sizeof(aux_type_schb_1)), &aux_info_schb_1 };

c_typedef krb5_sam_challenge_2_body aux_type_schb_2_untagged;

c_global static const struct offset_info aux_info_schb_2_untagged = { (__builtin_offsetof(krb5_sam_challenge_2_body, sam_type_name) + 0 * ((sizeof((0 ? (aux_type_opt_ostring_data *)0 : &(((krb5_sam_challenge_2_body *)0)->sam_type_name)))))), &k5_atype_opt_ostring_data };

c_global const struct atype_info k5_atype_schb_2_untagged = { atype_offset, (sizeof(aux_type_schb_2_untagged)), &aux_info_schb_2_untagged };

c_typedef aux_type_schb_2_untagged aux_type_schb_2;

c_global static const struct tagged_info aux_info_schb_2 = { 2, CONTEXT_SPECIFIC, CONSTRUCTED, 0, &k5_atype_schb_2_untagged };

c_global const struct atype_info k5_atype_schb_2 = { atype_tagged_thing, (sizeof(aux_type_schb_2)), &aux_info_schb_2 };

c_typedef krb5_sam_challenge_2_body aux_type_schb_3_untagged;

c_global static const struct offset_info aux_info_schb_3_untagged = { (__builtin_offsetof(krb5_sam_challenge_2_body, sam_track_id) + 0 * ((sizeof((0 ? (aux_type_opt_ostring_data *)0 : &(((krb5_sam_challenge_2_body *)0)->sam_track_id)))))), &k5_atype_opt_ostring_data };

c_global const struct atype_info k5_atype_schb_3_untagged = { atype_offset, (sizeof(aux_type_schb_3_untagged)), &aux_info_schb_3_untagged };

c_typedef aux_type_schb_3_untagged aux_type_schb_3;

c_global static const struct tagged_info aux_info_schb_3 = { 3, CONTEXT_SPECIFIC, CONSTRUCTED, 0, &k5_atype_schb_3_untagged };

c_global const struct atype_info k5_atype_schb_3 = { atype_tagged_thing, (sizeof(aux_type_schb_3)), &aux_info_schb_3 };

c_typedef krb5_sam_challenge_2_body aux_type_schb_4_untagged;

c_global static const struct offset_info aux_info_schb_4_untagged = { (__builtin_offsetof(krb5_sam_challenge_2_body, sam_challenge_label) + 0 * ((sizeof((0 ? (aux_type_opt_ostring_data *)0 : &(((krb5_sam_challenge_2_body *)0)->sam_challenge_label)))))), &k5_atype_opt_ostring_data };

c_global const struct atype_info k5_atype_schb_4_untagged = { atype_offset, (sizeof(aux_type_schb_4_untagged)), &aux_info_schb_4_untagged };

c_typedef aux_type_schb_4_untagged aux_type_schb_4;

c_global static const struct tagged_info aux_info_schb_4 = { 4, CONTEXT_SPECIFIC, CONSTRUCTED, 0, &k5_atype_schb_4_untagged };

c_global const struct atype_info k5_atype_schb_4 = { atype_tagged_thing, (sizeof(aux_type_schb_4)), &aux_info_schb_4 };

c_typedef krb5_sam_challenge_2_body aux_type_schb_5_untagged;

c_global static const struct offset_info aux_info_schb_5_untagged = { (__builtin_offsetof(krb5_sam_challenge_2_body, sam_challenge) + 0 * ((sizeof((0 ? (aux_type_opt_ostring_data *)0 : &(((krb5_sam_challenge_2_body *)0)->sam_challenge)))))), &k5_atype_opt_ostring_data };

c_global const struct atype_info k5_atype_schb_5_untagged = { atype_offset, (sizeof(aux_type_schb_5_untagged)), &aux_info_schb_5_untagged };

c_typedef aux_type_schb_5_untagged aux_type_schb_5;

c_global static const struct tagged_info aux_info_schb_5 = { 5, CONTEXT_SPECIFIC, CONSTRUCTED, 0, &k5_atype_schb_5_untagged };

c_global const struct atype_info k5_atype_schb_5 = { atype_tagged_thing, (sizeof(aux_type_schb_5)), &aux_info_schb_5 };

c_typedef krb5_sam_challenge_2_body aux_type_schb_6_untagged;

c_global static const struct offset_info aux_info_schb_6_untagged = { (__builtin_offsetof(krb5_sam_challenge_2_body, sam_response_prompt) + 0 * ((sizeof((0 ? (aux_type_opt_ostring_data *)0 : &(((krb5_sam_challenge_2_body *)0)->sam_response_prompt)))))), &k5_atype_opt_ostring_data };

c_global const struct atype_info k5_atype_schb_6_untagged = { atype_offset, (sizeof(aux_type_schb_6_untagged)), &aux_info_schb_6_untagged };

c_typedef aux_type_schb_6_untagged aux_type_schb_6;

c_global static const struct tagged_info aux_info_schb_6 = { 6, CONTEXT_SPECIFIC, CONSTRUCTED, 0, &k5_atype_schb_6_untagged };

c_global const struct atype_info k5_atype_schb_6 = { atype_tagged_thing, (sizeof(aux_type_schb_6)), &aux_info_schb_6 };

c_typedef krb5_sam_challenge_2_body aux_type_schb_7_untagged;

c_global static const struct offset_info aux_info_schb_7_untagged = { (__builtin_offsetof(krb5_sam_challenge_2_body, sam_pk_for_sad) + 0 * ((sizeof((0 ? (aux_type_opt_ostring_data *)0 : &(((krb5_sam_challenge_2_body *)0)->sam_pk_for_sad)))))), &k5_atype_opt_ostring_data };

c_global const struct atype_info k5_atype_schb_7_untagged = { atype_offset, (sizeof(aux_type_schb_7_untagged)), &aux_info_schb_7_untagged };

c_typedef aux_type_schb_7_untagged aux_type_schb_7;

c_global static const struct tagged_info aux_info_schb_7 = { 7, CONTEXT_SPECIFIC, CONSTRUCTED, 0, &k5_atype_schb_7_untagged };

c_global const struct atype_info k5_atype_schb_7 = { atype_tagged_thing, (sizeof(aux_type_schb_7)), &aux_info_schb_7 };

c_typedef krb5_sam_challenge_2_body aux_type_schb_8_untagged;

c_global static const struct offset_info aux_info_schb_8_untagged = { (__builtin_offsetof(krb5_sam_challenge_2_body, sam_nonce) + 0 * ((sizeof((0 ? (aux_type_int32 *)0 : &(((krb5_sam_challenge_2_body *)0)->sam_nonce)))))), &k5_atype_int32 };

c_global const struct atype_info k5_atype_schb_8_untagged = { atype_offset, (sizeof(aux_type_schb_8_untagged)), &aux_info_schb_8_untagged };

c_typedef aux_type_schb_8_untagged aux_type_schb_8;

c_global static const struct tagged_info aux_info_schb_8 = { 8, CONTEXT_SPECIFIC, CONSTRUCTED, 0, &k5_atype_schb_8_untagged };

c_global const struct atype_info k5_atype_schb_8 = { atype_tagged_thing, (sizeof(aux_type_schb_8)), &aux_info_schb_8 };

c_typedef krb5_sam_challenge_2_body aux_type_schb_9_untagged;

c_global static const struct offset_info aux_info_schb_9_untagged = { (__builtin_offsetof(krb5_sam_challenge_2_body, sam_etype) + 0 * ((sizeof((0 ? (aux_type_int32 *)0 : &(((krb5_sam_challenge_2_body *)0)->sam_etype)))))), &k5_atype_int32 };

c_global const struct atype_info k5_atype_schb_9_untagged = { atype_offset, (sizeof(aux_type_schb_9_untagged)), &aux_info_schb_9_untagged };

c_typedef aux_type_schb_9_untagged aux_type_schb_9;

c_global static const struct tagged_info aux_info_schb_9 = { 9, CONTEXT_SPECIFIC, CONSTRUCTED, 0, &k5_atype_schb_9_untagged };

c_global const struct atype_info k5_atype_schb_9 = { atype_tagged_thing, (sizeof(aux_type_schb_9)), &aux_info_schb_9 };

c_global static const struct atype_info * sam_challenge_2_body_fields[10] = {
  &k5_atype_schb_0, &k5_atype_schb_1, &k5_atype_schb_2, &k5_atype_schb_3, &k5_atype_schb_4, &k5_atype_schb_5, &k5_atype_schb_6, &k5_atype_schb_7,
  &k5_atype_schb_8, &k5_atype_schb_9
};

c_typedef krb5_sam_challenge_2_body aux_type_sam_challenge_2_body;

c_global static const struct seq_info aux_seqinfo_sam_challenge_2_body = { sam_challenge_2_body_fields, (sizeof((sam_challenge_2_body_fields))) / (sizeof((sam_challenge_2_body_fields[0]))) };

c_global const struct atype_info k5_atype_sam_challenge_2_body = { atype_sequence, (sizeof(krb5_sam_challenge_2_body)), &aux_seqinfo_sam_challenge_2_body };

c_typedef krb5_enc_sam_response_enc_2 aux_type_esre_0_untagged;

c_global static const struct offset_info aux_info_esre_0_untagged = { (__builtin_offsetof(krb5_enc_sam_response_enc_2, sam_nonce) + 0 * ((sizeof((0 ? (aux_type_int32 *)0 : &(((krb5_enc_sam_response_enc_2 *)0)->sam_nonce)))))), &k5_atype_int32 };

c_global const struct atype_info k5_atype_esre_0_untagged = { atype_offset, (sizeof(aux_type_esre_0_untagged)), &aux_info_esre_0_untagged };

c_typedef aux_type_esre_0_untagged aux_type_esre_0;

c_global static const struct tagged_info aux_info_esre_0 = { 0, CONTEXT_SPECIFIC, CONSTRUCTED, 0, &k5_atype_esre_0_untagged };

c_global const struct atype_info k5_atype_esre_0 = { atype_tagged_thing, (sizeof(aux_type_esre_0)), &aux_info_esre_0 };

c_typedef krb5_enc_sam_response_enc_2 aux_type_esre_1_untagged;

c_global static const struct offset_info aux_info_esre_1_untagged = { (__builtin_offsetof(krb5_enc_sam_response_enc_2, sam_sad) + 0 * ((sizeof((0 ? (aux_type_opt_ostring_data *)0 : &(((krb5_enc_sam_response_enc_2 *)0)->sam_sad)))))), &k5_atype_opt_ostring_data };

c_global const struct atype_info k5_atype_esre_1_untagged = { atype_offset, (sizeof(aux_type_esre_1_untagged)), &aux_info_esre_1_untagged };

c_typedef aux_type_esre_1_untagged aux_type_esre_1;

c_global static const struct tagged_info aux_info_esre_1 = { 1, CONTEXT_SPECIFIC, CONSTRUCTED, 0, &k5_atype_esre_1_untagged };

c_global const struct atype_info k5_atype_esre_1 = { atype_tagged_thing, (sizeof(aux_type_esre_1)), &aux_info_esre_1 };

c_global static const struct atype_info * enc_sam_response_enc_2_fields[2] = { &k5_atype_esre_0, &k5_atype_esre_1 };

c_typedef krb5_enc_sam_response_enc_2 aux_type_enc_sam_response_enc_2;

c_global static const struct seq_info aux_seqinfo_enc_sam_response_enc_2 = { enc_sam_response_enc_2_fields, (sizeof((enc_sam_response_enc_2_fields))) / (sizeof((enc_sam_response_enc_2_fields[0]))) };

c_global const struct atype_info k5_atype_enc_sam_response_enc_2 = { atype_sequence, (sizeof(krb5_enc_sam_response_enc_2)), &aux_seqinfo_enc_sam_response_enc_2 };

c_typedef krb5_sam_response_2 aux_type_sam_resp_0_untagged;

c_global static const struct offset_info aux_info_sam_resp_0_untagged = { (__builtin_offsetof(krb5_sam_response_2, sam_type) + 0 * ((sizeof((0 ? (aux_type_int32 *)0 : &(((krb5_sam_response_2 *)0)->sam_type)))))), &k5_atype_int32 };

c_global const struct atype_info k5_atype_sam_resp_0_untagged = { atype_offset, (sizeof(aux_type_sam_resp_0_untagged)), &aux_info_sam_resp_0_untagged };

c_typedef aux_type_sam_resp_0_untagged aux_type_sam_resp_0;

c_global static const struct tagged_info aux_info_sam_resp_0 = { 0, CONTEXT_SPECIFIC, CONSTRUCTED, 0, &k5_atype_sam_resp_0_untagged };

c_global const struct atype_info k5_atype_sam_resp_0 = { atype_tagged_thing, (sizeof(aux_type_sam_resp_0)), &aux_info_sam_resp_0 };

c_typedef krb5_sam_response_2 aux_type_sam_resp_1_untagged;

c_global static const struct offset_info aux_info_sam_resp_1_untagged = { (__builtin_offsetof(krb5_sam_response_2, sam_flags) + 0 * ((sizeof((0 ? (aux_type_krb5_flags *)0 : &(((krb5_sam_response_2 *)0)->sam_flags)))))), &k5_atype_krb5_flags };

c_global const struct atype_info k5_atype_sam_resp_1_untagged = { atype_offset, (sizeof(aux_type_sam_resp_1_untagged)), &aux_info_sam_resp_1_untagged };

c_typedef aux_type_sam_resp_1_untagged aux_type_sam_resp_1;

c_global static const struct tagged_info aux_info_sam_resp_1 = { 1, CONTEXT_SPECIFIC, CONSTRUCTED, 0, &k5_atype_sam_resp_1_untagged };

c_global const struct atype_info k5_atype_sam_resp_1 = { atype_tagged_thing, (sizeof(aux_type_sam_resp_1)), &aux_info_sam_resp_1 };

c_typedef krb5_sam_response_2 aux_type_sam_resp_2_untagged;

c_global static const struct offset_info aux_info_sam_resp_2_untagged = { (__builtin_offsetof(krb5_sam_response_2, sam_track_id) + 0 * ((sizeof((0 ? (aux_type_opt_ostring_data *)0 : &(((krb5_sam_response_2 *)0)->sam_track_id)))))), &k5_atype_opt_ostring_data };

c_global const struct atype_info k5_atype_sam_resp_2_untagged = { atype_offset, (sizeof(aux_type_sam_resp_2_untagged)), &aux_info_sam_resp_2_untagged };

c_typedef aux_type_sam_resp_2_untagged aux_type_sam_resp_2;

c_global static const struct tagged_info aux_info_sam_resp_2 = { 2, CONTEXT_SPECIFIC, CONSTRUCTED, 0, &k5_atype_sam_resp_2_untagged };

c_global const struct atype_info k5_atype_sam_resp_2 = { atype_tagged_thing, (sizeof(aux_type_sam_resp_2)), &aux_info_sam_resp_2 };

c_typedef krb5_sam_response_2 aux_type_sam_resp_3_untagged;

c_global static const struct offset_info aux_info_sam_resp_3_untagged = { (__builtin_offsetof(krb5_sam_response_2, sam_enc_nonce_or_sad) + 0 * ((sizeof((0 ? (aux_type_encrypted_data *)0 : &(((krb5_sam_response_2 *)0)->sam_enc_nonce_or_sad)))))), &k5_atype_encrypted_data };

c_global const struct atype_info k5_atype_sam_resp_3_untagged = { atype_offset, (sizeof(aux_type_sam_resp_3_untagged)), &aux_info_sam_resp_3_untagged };

c_typedef aux_type_sam_resp_3_untagged aux_type_sam_resp_3;

c_global static const struct tagged_info aux_info_sam_resp_3 = { 3, CONTEXT_SPECIFIC, CONSTRUCTED, 0, &k5_atype_sam_resp_3_untagged };

c_global const struct atype_info k5_atype_sam_resp_3 = { atype_tagged_thing, (sizeof(aux_type_sam_resp_3)), &aux_info_sam_resp_3 };

c_typedef krb5_sam_response_2 aux_type_sam_resp_4_untagged;

c_global static const struct offset_info aux_info_sam_resp_4_untagged = { (__builtin_offsetof(krb5_sam_response_2, sam_nonce) + 0 * ((sizeof((0 ? (aux_type_int32 *)0 : &(((krb5_sam_response_2 *)0)->sam_nonce)))))), &k5_atype_int32 };

c_global const struct atype_info k5_atype_sam_resp_4_untagged = { atype_offset, (sizeof(aux_type_sam_resp_4_untagged)), &aux_info_sam_resp_4_untagged };

c_typedef aux_type_sam_resp_4_untagged aux_type_sam_resp_4;

c_global static const struct tagged_info aux_info_sam_resp_4 = { 4, CONTEXT_SPECIFIC, CONSTRUCTED, 0, &k5_atype_sam_resp_4_untagged };

c_global const struct atype_info k5_atype_sam_resp_4 = { atype_tagged_thing, (sizeof(aux_type_sam_resp_4)), &aux_info_sam_resp_4 };

c_global static const struct atype_info * sam_response_2_fields[5] = { &k5_atype_sam_resp_0, &k5_atype_sam_resp_1, &k5_atype_sam_resp_2, &k5_atype_sam_resp_3, &k5_atype_sam_resp_4 };

c_typedef krb5_sam_response_2 aux_type_sam_response_2;

c_global static const struct seq_info aux_seqinfo_sam_response_2 = { sam_response_2_fields, (sizeof((sam_response_2_fields))) / (sizeof((sam_response_2_fields[0]))) };

c_global const struct atype_info k5_atype_sam_response_2 = { atype_sequence, (sizeof(krb5_sam_response_2)), &aux_seqinfo_sam_response_2 };

c_typedef aux_type_krb5_version aux_type_authenticator_0;

c_global static const struct tagged_info aux_info_authenticator_0 = { 0, CONTEXT_SPECIFIC, CONSTRUCTED, 0, &k5_atype_krb5_version };

c_global const struct atype_info k5_atype_authenticator_0 = { atype_tagged_thing, (sizeof(aux_type_authenticator_0)), &aux_info_authenticator_0 };

c_typedef krb5_authenticator aux_type_authenticator_1_untagged;

c_global static const struct offset_info aux_info_authenticator_1_untagged = { (__builtin_offsetof(krb5_authenticator, client) + 0 * ((sizeof((0 ? (aux_type_realm_of_principal *)0 : &(((krb5_authenticator *)0)->client)))))), &k5_atype_realm_of_principal };

c_global const struct atype_info k5_atype_authenticator_1_untagged = { atype_offset, (sizeof(aux_type_authenticator_1_untagged)), &aux_info_authenticator_1_untagged };

c_typedef aux_type_authenticator_1_untagged aux_type_authenticator_1;

c_global static const struct tagged_info aux_info_authenticator_1 = { 1, CONTEXT_SPECIFIC, CONSTRUCTED, 0, &k5_atype_authenticator_1_untagged };

c_global const struct atype_info k5_atype_authenticator_1 = { atype_tagged_thing, (sizeof(aux_type_authenticator_1)), &aux_info_authenticator_1 };

c_typedef krb5_authenticator aux_type_authenticator_2_untagged;

c_global static const struct offset_info aux_info_authenticator_2_untagged = { (__builtin_offsetof(krb5_authenticator, client) + 0 * ((sizeof((0 ? (aux_type_principal *)0 : &(((krb5_authenticator *)0)->client)))))), &k5_atype_principal };

c_global const struct atype_info k5_atype_authenticator_2_untagged = { atype_offset, (sizeof(aux_type_authenticator_2_untagged)), &aux_info_authenticator_2_untagged };

c_typedef aux_type_authenticator_2_untagged aux_type_authenticator_2;

c_global static const struct tagged_info aux_info_authenticator_2 = { 2, CONTEXT_SPECIFIC, CONSTRUCTED, 0, &k5_atype_authenticator_2_untagged };

c_global const struct atype_info k5_atype_authenticator_2 = { atype_tagged_thing, (sizeof(aux_type_authenticator_2)), &aux_info_authenticator_2 };

c_typedef krb5_authenticator aux_type_authenticator_3_untagged;

c_global static const struct offset_info aux_info_authenticator_3_untagged = { (__builtin_offsetof(krb5_authenticator, checksum) + 0 * ((sizeof((0 ? (aux_type_opt_checksum_ptr *)0 : &(((krb5_authenticator *)0)->checksum)))))), &k5_atype_opt_checksum_ptr };

c_global const struct atype_info k5_atype_authenticator_3_untagged = { atype_offset, (sizeof(aux_type_authenticator_3_untagged)), &aux_info_authenticator_3_untagged };

c_typedef aux_type_authenticator_3_untagged aux_type_authenticator_3;

c_global static const struct tagged_info aux_info_authenticator_3 = { 3, CONTEXT_SPECIFIC, CONSTRUCTED, 0, &k5_atype_authenticator_3_untagged };

c_global const struct atype_info k5_atype_authenticator_3 = { atype_tagged_thing, (sizeof(aux_type_authenticator_3)), &aux_info_authenticator_3 };

c_typedef krb5_authenticator aux_type_authenticator_4_untagged;

c_global static const struct offset_info aux_info_authenticator_4_untagged = { (__builtin_offsetof(krb5_authenticator, cusec) + 0 * ((sizeof((0 ? (aux_type_int32 *)0 : &(((krb5_authenticator *)0)->cusec)))))), &k5_atype_int32 };

c_global const struct atype_info k5_atype_authenticator_4_untagged = { atype_offset, (sizeof(aux_type_authenticator_4_untagged)), &aux_info_authenticator_4_untagged };

c_typedef aux_type_authenticator_4_untagged aux_type_authenticator_4;

c_global static const struct tagged_info aux_info_authenticator_4 = { 4, CONTEXT_SPECIFIC, CONSTRUCTED, 0, &k5_atype_authenticator_4_untagged };

c_global const struct atype_info k5_atype_authenticator_4 = { atype_tagged_thing, (sizeof(aux_type_authenticator_4)), &aux_info_authenticator_4 };

c_typedef krb5_authenticator aux_type_authenticator_5_untagged;

c_global static const struct offset_info aux_info_authenticator_5_untagged = { (__builtin_offsetof(krb5_authenticator, ctime) + 0 * ((sizeof((0 ? (aux_type_kerberos_time *)0 : &(((krb5_authenticator *)0)->ctime)))))), &k5_atype_kerberos_time };

c_global const struct atype_info k5_atype_authenticator_5_untagged = { atype_offset, (sizeof(aux_type_authenticator_5_untagged)), &aux_info_authenticator_5_untagged };

c_typedef aux_type_authenticator_5_untagged aux_type_authenticator_5;

c_global static const struct tagged_info aux_info_authenticator_5 = { 5, CONTEXT_SPECIFIC, CONSTRUCTED, 0, &k5_atype_authenticator_5_untagged };

c_global const struct atype_info k5_atype_authenticator_5 = { atype_tagged_thing, (sizeof(aux_type_authenticator_5)), &aux_info_authenticator_5 };

c_typedef krb5_authenticator aux_type_authenticator_6_untagged;

c_global static const struct offset_info aux_info_authenticator_6_untagged = { (__builtin_offsetof(krb5_authenticator, subkey) + 0 * ((sizeof((0 ? (aux_type_opt_ptr_encryption_key *)0 : &(((krb5_authenticator *)0)->subkey)))))), &k5_atype_opt_ptr_encryption_key };

c_global const struct atype_info k5_atype_authenticator_6_untagged = { atype_offset, (sizeof(aux_type_authenticator_6_untagged)), &aux_info_authenticator_6_untagged };

c_typedef aux_type_authenticator_6_untagged aux_type_authenticator_6;

c_global static const struct tagged_info aux_info_authenticator_6 = { 6, CONTEXT_SPECIFIC, CONSTRUCTED, 0, &k5_atype_authenticator_6_untagged };

c_global const struct atype_info k5_atype_authenticator_6 = { atype_tagged_thing, (sizeof(aux_type_authenticator_6)), &aux_info_authenticator_6 };

c_typedef krb5_authenticator aux_type_authenticator_7_untagged;

c_global static const struct offset_info aux_info_authenticator_7_untagged = { (__builtin_offsetof(krb5_authenticator, seq_number) + 0 * ((sizeof((0 ? (aux_type_opt_seqno *)0 : &(((krb5_authenticator *)0)->seq_number)))))), &k5_atype_opt_seqno };

c_global const struct atype_info k5_atype_authenticator_7_untagged = { atype_offset, (sizeof(aux_type_authenticator_7_untagged)), &aux_info_authenticator_7_untagged };

c_typedef aux_type_authenticator_7_untagged aux_type_authenticator_7;

c_global static const struct tagged_info aux_info_authenticator_7 = { 7, CONTEXT_SPECIFIC, CONSTRUCTED, 0, &k5_atype_authenticator_7_untagged };

c_global const struct atype_info k5_atype_authenticator_7 = { atype_tagged_thing, (sizeof(aux_type_authenticator_7)), &aux_info_authenticator_7 };

c_typedef krb5_authenticator aux_type_authenticator_8_untagged;

c_global static const struct offset_info aux_info_authenticator_8_untagged = { (__builtin_offsetof(krb5_authenticator, authorization_data) + 0 * ((sizeof((0 ? (aux_type_opt_auth_data_ptr *)0 : &(((krb5_authenticator *)0)->authorization_data)))))), &k5_atype_opt_auth_data_ptr };

c_global const struct atype_info k5_atype_authenticator_8_untagged = { atype_offset, (sizeof(aux_type_authenticator_8_untagged)), &aux_info_authenticator_8_untagged };

c_typedef aux_type_authenticator_8_untagged aux_type_authenticator_8;

c_global static const struct tagged_info aux_info_authenticator_8 = { 8, CONTEXT_SPECIFIC, CONSTRUCTED, 0, &k5_atype_authenticator_8_untagged };

c_global const struct atype_info k5_atype_authenticator_8 = { atype_tagged_thing, (sizeof(aux_type_authenticator_8)), &aux_info_authenticator_8 };

c_global static const struct atype_info * authenticator_fields[9] = {
  &k5_atype_authenticator_0, &k5_atype_authenticator_1, &k5_atype_authenticator_2, &k5_atype_authenticator_3, &k5_atype_authenticator_4, &k5_atype_authenticator_5, &k5_atype_authenticator_6, &k5_atype_authenticator_7,
  &k5_atype_authenticator_8
};

c_typedef krb5_authenticator aux_type_untagged_authenticator;

c_global static const struct seq_info aux_seqinfo_untagged_authenticator = { authenticator_fields, (sizeof((authenticator_fields))) / (sizeof((authenticator_fields[0]))) };

c_global const struct atype_info k5_atype_untagged_authenticator = { atype_sequence, (sizeof(krb5_authenticator)), &aux_seqinfo_untagged_authenticator };

c_typedef aux_type_untagged_authenticator aux_type_authenticator;

c_global static const struct tagged_info aux_info_authenticator = { 2, APPLICATION, CONSTRUCTED, 0, &k5_atype_untagged_authenticator };

c_global const struct atype_info k5_atype_authenticator = { atype_tagged_thing, (sizeof(aux_type_authenticator)), &aux_info_authenticator };

c_typedef krb5_enc_tkt_part aux_type_enc_tkt_0_untagged;

c_global static const struct offset_info aux_info_enc_tkt_0_untagged = { (__builtin_offsetof(krb5_enc_tkt_part, flags) + 0 * ((sizeof((0 ? (aux_type_krb5_flags *)0 : &(((krb5_enc_tkt_part *)0)->flags)))))), &k5_atype_krb5_flags };

c_global const struct atype_info k5_atype_enc_tkt_0_untagged = { atype_offset, (sizeof(aux_type_enc_tkt_0_untagged)), &aux_info_enc_tkt_0_untagged };

c_typedef aux_type_enc_tkt_0_untagged aux_type_enc_tkt_0;

c_global static const struct tagged_info aux_info_enc_tkt_0 = { 0, CONTEXT_SPECIFIC, CONSTRUCTED, 0, &k5_atype_enc_tkt_0_untagged };

c_global const struct atype_info k5_atype_enc_tkt_0 = { atype_tagged_thing, (sizeof(aux_type_enc_tkt_0)), &aux_info_enc_tkt_0 };

c_typedef krb5_enc_tkt_part aux_type_enc_tkt_1_untagged;

c_global static const struct offset_info aux_info_enc_tkt_1_untagged = { (__builtin_offsetof(krb5_enc_tkt_part, session) + 0 * ((sizeof((0 ? (aux_type_ptr_encryption_key *)0 : &(((krb5_enc_tkt_part *)0)->session)))))), &k5_atype_ptr_encryption_key };

c_global const struct atype_info k5_atype_enc_tkt_1_untagged = { atype_offset, (sizeof(aux_type_enc_tkt_1_untagged)), &aux_info_enc_tkt_1_untagged };

c_typedef aux_type_enc_tkt_1_untagged aux_type_enc_tkt_1;

c_global static const struct tagged_info aux_info_enc_tkt_1 = { 1, CONTEXT_SPECIFIC, CONSTRUCTED, 0, &k5_atype_enc_tkt_1_untagged };

c_global const struct atype_info k5_atype_enc_tkt_1 = { atype_tagged_thing, (sizeof(aux_type_enc_tkt_1)), &aux_info_enc_tkt_1 };

c_typedef krb5_enc_tkt_part aux_type_enc_tkt_2_untagged;

c_global static const struct offset_info aux_info_enc_tkt_2_untagged = { (__builtin_offsetof(krb5_enc_tkt_part, client) + 0 * ((sizeof((0 ? (aux_type_realm_of_principal *)0 : &(((krb5_enc_tkt_part *)0)->client)))))), &k5_atype_realm_of_principal };

c_global const struct atype_info k5_atype_enc_tkt_2_untagged = { atype_offset, (sizeof(aux_type_enc_tkt_2_untagged)), &aux_info_enc_tkt_2_untagged };

c_typedef aux_type_enc_tkt_2_untagged aux_type_enc_tkt_2;

c_global static const struct tagged_info aux_info_enc_tkt_2 = { 2, CONTEXT_SPECIFIC, CONSTRUCTED, 0, &k5_atype_enc_tkt_2_untagged };

c_global const struct atype_info k5_atype_enc_tkt_2 = { atype_tagged_thing, (sizeof(aux_type_enc_tkt_2)), &aux_info_enc_tkt_2 };

c_typedef krb5_enc_tkt_part aux_type_enc_tkt_3_untagged;

c_global static const struct offset_info aux_info_enc_tkt_3_untagged = { (__builtin_offsetof(krb5_enc_tkt_part, client) + 0 * ((sizeof((0 ? (aux_type_principal *)0 : &(((krb5_enc_tkt_part *)0)->client)))))), &k5_atype_principal };

c_global const struct atype_info k5_atype_enc_tkt_3_untagged = { atype_offset, (sizeof(aux_type_enc_tkt_3_untagged)), &aux_info_enc_tkt_3_untagged };

c_typedef aux_type_enc_tkt_3_untagged aux_type_enc_tkt_3;

c_global static const struct tagged_info aux_info_enc_tkt_3 = { 3, CONTEXT_SPECIFIC, CONSTRUCTED, 0, &k5_atype_enc_tkt_3_untagged };

c_global const struct atype_info k5_atype_enc_tkt_3 = { atype_tagged_thing, (sizeof(aux_type_enc_tkt_3)), &aux_info_enc_tkt_3 };

c_typedef krb5_enc_tkt_part aux_type_enc_tkt_4_untagged;

c_global static const struct offset_info aux_info_enc_tkt_4_untagged = { (__builtin_offsetof(krb5_enc_tkt_part, transited) + 0 * ((sizeof((0 ? (aux_type_transited *)0 : &(((krb5_enc_tkt_part *)0)->transited)))))), &k5_atype_transited };

c_global const struct atype_info k5_atype_enc_tkt_4_untagged = { atype_offset, (sizeof(aux_type_enc_tkt_4_untagged)), &aux_info_enc_tkt_4_untagged };

c_typedef aux_type_enc_tkt_4_untagged aux_type_enc_tkt_4;

c_global static const struct tagged_info aux_info_enc_tkt_4 = { 4, CONTEXT_SPECIFIC, CONSTRUCTED, 0, &k5_atype_enc_tkt_4_untagged };

c_global const struct atype_info k5_atype_enc_tkt_4 = { atype_tagged_thing, (sizeof(aux_type_enc_tkt_4)), &aux_info_enc_tkt_4 };

c_typedef krb5_enc_tkt_part aux_type_enc_tkt_5_untagged;

c_global static const struct offset_info aux_info_enc_tkt_5_untagged = { (__builtin_offsetof(krb5_enc_tkt_part, times.authtime) + 0 * ((sizeof((0 ? (aux_type_kerberos_time *)0 : &(((krb5_enc_tkt_part *)0)->times.authtime)))))), &k5_atype_kerberos_time };

c_global const struct atype_info k5_atype_enc_tkt_5_untagged = { atype_offset, (sizeof(aux_type_enc_tkt_5_untagged)), &aux_info_enc_tkt_5_untagged };

c_typedef aux_type_enc_tkt_5_untagged aux_type_enc_tkt_5;

c_global static const struct tagged_info aux_info_enc_tkt_5 = { 5, CONTEXT_SPECIFIC, CONSTRUCTED, 0, &k5_atype_enc_tkt_5_untagged };

c_global const struct atype_info k5_atype_enc_tkt_5 = { atype_tagged_thing, (sizeof(aux_type_enc_tkt_5)), &aux_info_enc_tkt_5 };

c_typedef krb5_enc_tkt_part aux_type_enc_tkt_6_untagged;

c_global static const struct offset_info aux_info_enc_tkt_6_untagged = { (__builtin_offsetof(krb5_enc_tkt_part, times.starttime) + 0 * ((sizeof((0 ? (aux_type_opt_kerberos_time *)0 : &(((krb5_enc_tkt_part *)0)->times.starttime)))))), &k5_atype_opt_kerberos_time };

c_global const struct atype_info k5_atype_enc_tkt_6_untagged = { atype_offset, (sizeof(aux_type_enc_tkt_6_untagged)), &aux_info_enc_tkt_6_untagged };

c_typedef aux_type_enc_tkt_6_untagged aux_type_enc_tkt_6;

c_global static const struct tagged_info aux_info_enc_tkt_6 = { 6, CONTEXT_SPECIFIC, CONSTRUCTED, 0, &k5_atype_enc_tkt_6_untagged };

c_global const struct atype_info k5_atype_enc_tkt_6 = { atype_tagged_thing, (sizeof(aux_type_enc_tkt_6)), &aux_info_enc_tkt_6 };

c_typedef krb5_enc_tkt_part aux_type_enc_tkt_7_untagged;

c_global static const struct offset_info aux_info_enc_tkt_7_untagged = { (__builtin_offsetof(krb5_enc_tkt_part, times.endtime) + 0 * ((sizeof((0 ? (aux_type_kerberos_time *)0 : &(((krb5_enc_tkt_part *)0)->times.endtime)))))), &k5_atype_kerberos_time };

c_global const struct atype_info k5_atype_enc_tkt_7_untagged = { atype_offset, (sizeof(aux_type_enc_tkt_7_untagged)), &aux_info_enc_tkt_7_untagged };

c_typedef aux_type_enc_tkt_7_untagged aux_type_enc_tkt_7;

c_global static const struct tagged_info aux_info_enc_tkt_7 = { 7, CONTEXT_SPECIFIC, CONSTRUCTED, 0, &k5_atype_enc_tkt_7_untagged };

c_global const struct atype_info k5_atype_enc_tkt_7 = { atype_tagged_thing, (sizeof(aux_type_enc_tkt_7)), &aux_info_enc_tkt_7 };

c_typedef krb5_enc_tkt_part aux_type_enc_tkt_8_untagged;

c_global static const struct offset_info aux_info_enc_tkt_8_untagged = { (__builtin_offsetof(krb5_enc_tkt_part, times.renew_till) + 0 * ((sizeof((0 ? (aux_type_opt_kerberos_time *)0 : &(((krb5_enc_tkt_part *)0)->times.renew_till)))))), &k5_atype_opt_kerberos_time };

c_global const struct atype_info k5_atype_enc_tkt_8_untagged = { atype_offset, (sizeof(aux_type_enc_tkt_8_untagged)), &aux_info_enc_tkt_8_untagged };

c_typedef aux_type_enc_tkt_8_untagged aux_type_enc_tkt_8;

c_global static const struct tagged_info aux_info_enc_tkt_8 = { 8, CONTEXT_SPECIFIC, CONSTRUCTED, 0, &k5_atype_enc_tkt_8_untagged };

c_global const struct atype_info k5_atype_enc_tkt_8 = { atype_tagged_thing, (sizeof(aux_type_enc_tkt_8)), &aux_info_enc_tkt_8 };

c_typedef krb5_enc_tkt_part aux_type_enc_tkt_9_untagged;

c_global static const struct offset_info aux_info_enc_tkt_9_untagged = { (__builtin_offsetof(krb5_enc_tkt_part, caddrs) + 0 * ((sizeof((0 ? (aux_type_opt_ptr_seqof_host_addresses *)0 : &(((krb5_enc_tkt_part *)0)->caddrs)))))), &k5_atype_opt_ptr_seqof_host_addresses };

c_global const struct atype_info k5_atype_enc_tkt_9_untagged = { atype_offset, (sizeof(aux_type_enc_tkt_9_untagged)), &aux_info_enc_tkt_9_untagged };

c_typedef aux_type_enc_tkt_9_untagged aux_type_enc_tkt_9;

c_global static const struct tagged_info aux_info_enc_tkt_9 = { 9, CONTEXT_SPECIFIC, CONSTRUCTED, 0, &k5_atype_enc_tkt_9_untagged };

c_global const struct atype_info k5_atype_enc_tkt_9 = { atype_tagged_thing, (sizeof(aux_type_enc_tkt_9)), &aux_info_enc_tkt_9 };

c_typedef krb5_enc_tkt_part aux_type_enc_tkt_10_untagged;

c_global static const struct offset_info aux_info_enc_tkt_10_untagged = { (__builtin_offsetof(krb5_enc_tkt_part, authorization_data) + 0 * ((sizeof((0 ? (aux_type_opt_auth_data_ptr *)0 : &(((krb5_enc_tkt_part *)0)->authorization_data)))))), &k5_atype_opt_auth_data_ptr };

c_global const struct atype_info k5_atype_enc_tkt_10_untagged = { atype_offset, (sizeof(aux_type_enc_tkt_10_untagged)), &aux_info_enc_tkt_10_untagged };

c_typedef aux_type_enc_tkt_10_untagged aux_type_enc_tkt_10;

c_global static const struct tagged_info aux_info_enc_tkt_10 = { 10, CONTEXT_SPECIFIC, CONSTRUCTED, 0, &k5_atype_enc_tkt_10_untagged };

c_global const struct atype_info k5_atype_enc_tkt_10 = { atype_tagged_thing, (sizeof(aux_type_enc_tkt_10)), &aux_info_enc_tkt_10 };

c_global static const struct atype_info * enc_tkt_part_fields[11] = {
  &k5_atype_enc_tkt_0, &k5_atype_enc_tkt_1, &k5_atype_enc_tkt_2, &k5_atype_enc_tkt_3, &k5_atype_enc_tkt_4, &k5_atype_enc_tkt_5, &k5_atype_enc_tkt_6, &k5_atype_enc_tkt_7,
  &k5_atype_enc_tkt_8, &k5_atype_enc_tkt_9, &k5_atype_enc_tkt_10
};

c_typedef krb5_enc_tkt_part aux_type_untagged_enc_tkt_part;

c_global static const struct seq_info aux_seqinfo_untagged_enc_tkt_part = { enc_tkt_part_fields, (sizeof((enc_tkt_part_fields))) / (sizeof((enc_tkt_part_fields[0]))) };

c_global const struct atype_info k5_atype_untagged_enc_tkt_part = { atype_sequence, (sizeof(krb5_enc_tkt_part)), &aux_seqinfo_untagged_enc_tkt_part };

c_typedef aux_type_untagged_enc_tkt_part aux_type_enc_tkt_part;

c_global static const struct tagged_info aux_info_enc_tkt_part = { 3, APPLICATION, CONSTRUCTED, 0, &k5_atype_untagged_enc_tkt_part };

c_global const struct atype_info k5_atype_enc_tkt_part = { atype_tagged_thing, (sizeof(aux_type_enc_tkt_part)), &aux_info_enc_tkt_part };

c_typedef aux_type_enc_kdc_rep_part aux_type_enc_as_rep_part;

c_global static const struct tagged_info aux_info_enc_as_rep_part = { 25, APPLICATION, CONSTRUCTED, 0, &k5_atype_enc_kdc_rep_part };

c_global const struct atype_info k5_atype_enc_as_rep_part = { atype_tagged_thing, (sizeof(aux_type_enc_as_rep_part)), &aux_info_enc_as_rep_part };

c_typedef aux_type_enc_kdc_rep_part aux_type_enc_tgs_rep_part;

c_global static const struct tagged_info aux_info_enc_tgs_rep_part = { 26, APPLICATION, CONSTRUCTED, 0, &k5_atype_enc_kdc_rep_part };

c_global const struct atype_info k5_atype_enc_tgs_rep_part = { atype_tagged_thing, (sizeof(aux_type_enc_tgs_rep_part)), &aux_info_enc_tgs_rep_part };

c_typedef aux_type_krb5_version aux_type_kdc_rep_0;

c_global static const struct tagged_info aux_info_kdc_rep_0 = { 0, CONTEXT_SPECIFIC, CONSTRUCTED, 0, &k5_atype_krb5_version };

c_global const struct atype_info k5_atype_kdc_rep_0 = { atype_tagged_thing, (sizeof(aux_type_kdc_rep_0)), &aux_info_kdc_rep_0 };

c_typedef krb5_kdc_rep aux_type_kdc_rep_1_untagged;

c_global static const struct offset_info aux_info_kdc_rep_1_untagged = { (__builtin_offsetof(krb5_kdc_rep, msg_type) + 0 * ((sizeof((0 ? (aux_type_uint *)0 : &(((krb5_kdc_rep *)0)->msg_type)))))), &k5_atype_uint };

c_global const struct atype_info k5_atype_kdc_rep_1_untagged = { atype_offset, (sizeof(aux_type_kdc_rep_1_untagged)), &aux_info_kdc_rep_1_untagged };

c_typedef aux_type_kdc_rep_1_untagged aux_type_kdc_rep_1;

c_global static const struct tagged_info aux_info_kdc_rep_1 = { 1, CONTEXT_SPECIFIC, CONSTRUCTED, 0, &k5_atype_kdc_rep_1_untagged };

c_global const struct atype_info k5_atype_kdc_rep_1 = { atype_tagged_thing, (sizeof(aux_type_kdc_rep_1)), &aux_info_kdc_rep_1 };

c_typedef krb5_kdc_rep aux_type_kdc_rep_2_untagged;

c_global static const struct offset_info aux_info_kdc_rep_2_untagged = { (__builtin_offsetof(krb5_kdc_rep, padata) + 0 * ((sizeof((0 ? (aux_type_opt_ptr_seqof_pa_data *)0 : &(((krb5_kdc_rep *)0)->padata)))))), &k5_atype_opt_ptr_seqof_pa_data };

c_global const struct atype_info k5_atype_kdc_rep_2_untagged = { atype_offset, (sizeof(aux_type_kdc_rep_2_untagged)), &aux_info_kdc_rep_2_untagged };

c_typedef aux_type_kdc_rep_2_untagged aux_type_kdc_rep_2;

c_global static const struct tagged_info aux_info_kdc_rep_2 = { 2, CONTEXT_SPECIFIC, CONSTRUCTED, 0, &k5_atype_kdc_rep_2_untagged };

c_global const struct atype_info k5_atype_kdc_rep_2 = { atype_tagged_thing, (sizeof(aux_type_kdc_rep_2)), &aux_info_kdc_rep_2 };

c_typedef krb5_kdc_rep aux_type_kdc_rep_3_untagged;

c_global static const struct offset_info aux_info_kdc_rep_3_untagged = { (__builtin_offsetof(krb5_kdc_rep, client) + 0 * ((sizeof((0 ? (aux_type_realm_of_principal *)0 : &(((krb5_kdc_rep *)0)->client)))))), &k5_atype_realm_of_principal };

c_global const struct atype_info k5_atype_kdc_rep_3_untagged = { atype_offset, (sizeof(aux_type_kdc_rep_3_untagged)), &aux_info_kdc_rep_3_untagged };

c_typedef aux_type_kdc_rep_3_untagged aux_type_kdc_rep_3;

c_global static const struct tagged_info aux_info_kdc_rep_3 = { 3, CONTEXT_SPECIFIC, CONSTRUCTED, 0, &k5_atype_kdc_rep_3_untagged };

c_global const struct atype_info k5_atype_kdc_rep_3 = { atype_tagged_thing, (sizeof(aux_type_kdc_rep_3)), &aux_info_kdc_rep_3 };

c_typedef krb5_kdc_rep aux_type_kdc_rep_4_untagged;

c_global static const struct offset_info aux_info_kdc_rep_4_untagged = { (__builtin_offsetof(krb5_kdc_rep, client) + 0 * ((sizeof((0 ? (aux_type_principal *)0 : &(((krb5_kdc_rep *)0)->client)))))), &k5_atype_principal };

c_global const struct atype_info k5_atype_kdc_rep_4_untagged = { atype_offset, (sizeof(aux_type_kdc_rep_4_untagged)), &aux_info_kdc_rep_4_untagged };

c_typedef aux_type_kdc_rep_4_untagged aux_type_kdc_rep_4;

c_global static const struct tagged_info aux_info_kdc_rep_4 = { 4, CONTEXT_SPECIFIC, CONSTRUCTED, 0, &k5_atype_kdc_rep_4_untagged };

c_global const struct atype_info k5_atype_kdc_rep_4 = { atype_tagged_thing, (sizeof(aux_type_kdc_rep_4)), &aux_info_kdc_rep_4 };

c_typedef krb5_kdc_rep aux_type_kdc_rep_5_untagged;

c_global static const struct offset_info aux_info_kdc_rep_5_untagged = { (__builtin_offsetof(krb5_kdc_rep, ticket) + 0 * ((sizeof((0 ? (aux_type_ticket_ptr *)0 : &(((krb5_kdc_rep *)0)->ticket)))))), &k5_atype_ticket_ptr };

c_global const struct atype_info k5_atype_kdc_rep_5_untagged = { atype_offset, (sizeof(aux_type_kdc_rep_5_untagged)), &aux_info_kdc_rep_5_untagged };

c_typedef aux_type_kdc_rep_5_untagged aux_type_kdc_rep_5;

c_global static const struct tagged_info aux_info_kdc_rep_5 = { 5, CONTEXT_SPECIFIC, CONSTRUCTED, 0, &k5_atype_kdc_rep_5_untagged };

c_global const struct atype_info k5_atype_kdc_rep_5 = { atype_tagged_thing, (sizeof(aux_type_kdc_rep_5)), &aux_info_kdc_rep_5 };

c_typedef krb5_kdc_rep aux_type_kdc_rep_6_untagged;

c_global static const struct offset_info aux_info_kdc_rep_6_untagged = { (__builtin_offsetof(krb5_kdc_rep, enc_part) + 0 * ((sizeof((0 ? (aux_type_encrypted_data *)0 : &(((krb5_kdc_rep *)0)->enc_part)))))), &k5_atype_encrypted_data };

c_global const struct atype_info k5_atype_kdc_rep_6_untagged = { atype_offset, (sizeof(aux_type_kdc_rep_6_untagged)), &aux_info_kdc_rep_6_untagged };

c_typedef aux_type_kdc_rep_6_untagged aux_type_kdc_rep_6;

c_global static const struct tagged_info aux_info_kdc_rep_6 = { 6, CONTEXT_SPECIFIC, CONSTRUCTED, 0, &k5_atype_kdc_rep_6_untagged };

c_global const struct atype_info k5_atype_kdc_rep_6 = { atype_tagged_thing, (sizeof(aux_type_kdc_rep_6)), &aux_info_kdc_rep_6 };

c_global static const struct atype_info * kdc_rep_fields[7] = { &k5_atype_kdc_rep_0, &k5_atype_kdc_rep_1, &k5_atype_kdc_rep_2, &k5_atype_kdc_rep_3, &k5_atype_kdc_rep_4, &k5_atype_kdc_rep_5, &k5_atype_kdc_rep_6 };

c_typedef krb5_kdc_rep aux_type_kdc_rep;

c_global static const struct seq_info aux_seqinfo_kdc_rep = { kdc_rep_fields, (sizeof((kdc_rep_fields))) / (sizeof((kdc_rep_fields[0]))) };

c_global const struct atype_info k5_atype_kdc_rep = { atype_sequence, (sizeof(krb5_kdc_rep)), &aux_seqinfo_kdc_rep };

c_typedef aux_type_kdc_rep aux_type_as_rep;

c_global static const struct tagged_info aux_info_as_rep = { 11, APPLICATION, CONSTRUCTED, 0, &k5_atype_kdc_rep };

c_global const struct atype_info k5_atype_as_rep = { atype_tagged_thing, (sizeof(aux_type_as_rep)), &aux_info_as_rep };

c_typedef aux_type_kdc_rep aux_type_tgs_rep;

c_global static const struct tagged_info aux_info_tgs_rep = { 13, APPLICATION, CONSTRUCTED, 0, &k5_atype_kdc_rep };

c_global const struct atype_info k5_atype_tgs_rep = { atype_tagged_thing, (sizeof(aux_type_tgs_rep)), &aux_info_tgs_rep };

c_typedef int aux_type_ap_req_msg_type;

c_global static const struct immediate_info aux_info_ap_req_msg_type = { 14, 0 };

c_global const struct atype_info k5_atype_ap_req_msg_type = { atype_int_immediate, 0, &aux_info_ap_req_msg_type };

c_typedef aux_type_krb5_version aux_type_ap_req_0;

c_global static const struct tagged_info aux_info_ap_req_0 = { 0, CONTEXT_SPECIFIC, CONSTRUCTED, 0, &k5_atype_krb5_version };

c_global const struct atype_info k5_atype_ap_req_0 = { atype_tagged_thing, (sizeof(aux_type_ap_req_0)), &aux_info_ap_req_0 };

c_typedef aux_type_ap_req_msg_type aux_type_ap_req_1;

c_global static const struct tagged_info aux_info_ap_req_1 = { 1, CONTEXT_SPECIFIC, CONSTRUCTED, 0, &k5_atype_ap_req_msg_type };

c_global const struct atype_info k5_atype_ap_req_1 = { atype_tagged_thing, (sizeof(aux_type_ap_req_1)), &aux_info_ap_req_1 };

c_typedef krb5_ap_req aux_type_ap_req_2_untagged;

c_global static const struct offset_info aux_info_ap_req_2_untagged = { (__builtin_offsetof(krb5_ap_req, ap_options) + 0 * ((sizeof((0 ? (aux_type_krb5_flags *)0 : &(((krb5_ap_req *)0)->ap_options)))))), &k5_atype_krb5_flags };

c_global const struct atype_info k5_atype_ap_req_2_untagged = { atype_offset, (sizeof(aux_type_ap_req_2_untagged)), &aux_info_ap_req_2_untagged };

c_typedef aux_type_ap_req_2_untagged aux_type_ap_req_2;

c_global static const struct tagged_info aux_info_ap_req_2 = { 2, CONTEXT_SPECIFIC, CONSTRUCTED, 0, &k5_atype_ap_req_2_untagged };

c_global const struct atype_info k5_atype_ap_req_2 = { atype_tagged_thing, (sizeof(aux_type_ap_req_2)), &aux_info_ap_req_2 };

c_typedef krb5_ap_req aux_type_ap_req_3_untagged;

c_global static const struct offset_info aux_info_ap_req_3_untagged = { (__builtin_offsetof(krb5_ap_req, ticket) + 0 * ((sizeof((0 ? (aux_type_ticket_ptr *)0 : &(((krb5_ap_req *)0)->ticket)))))), &k5_atype_ticket_ptr };

c_global const struct atype_info k5_atype_ap_req_3_untagged = { atype_offset, (sizeof(aux_type_ap_req_3_untagged)), &aux_info_ap_req_3_untagged };

c_typedef aux_type_ap_req_3_untagged aux_type_ap_req_3;

c_global static const struct tagged_info aux_info_ap_req_3 = { 3, CONTEXT_SPECIFIC, CONSTRUCTED, 0, &k5_atype_ap_req_3_untagged };

c_global const struct atype_info k5_atype_ap_req_3 = { atype_tagged_thing, (sizeof(aux_type_ap_req_3)), &aux_info_ap_req_3 };

c_typedef krb5_ap_req aux_type_ap_req_4_untagged;

c_global static const struct offset_info aux_info_ap_req_4_untagged = { (__builtin_offsetof(krb5_ap_req, authenticator) + 0 * ((sizeof((0 ? (aux_type_encrypted_data *)0 : &(((krb5_ap_req *)0)->authenticator)))))), &k5_atype_encrypted_data };

c_global const struct atype_info k5_atype_ap_req_4_untagged = { atype_offset, (sizeof(aux_type_ap_req_4_untagged)), &aux_info_ap_req_4_untagged };

c_typedef aux_type_ap_req_4_untagged aux_type_ap_req_4;

c_global static const struct tagged_info aux_info_ap_req_4 = { 4, CONTEXT_SPECIFIC, CONSTRUCTED, 0, &k5_atype_ap_req_4_untagged };

c_global const struct atype_info k5_atype_ap_req_4 = { atype_tagged_thing, (sizeof(aux_type_ap_req_4)), &aux_info_ap_req_4 };

c_global static const struct atype_info * ap_req_fields[5] = { &k5_atype_ap_req_0, &k5_atype_ap_req_1, &k5_atype_ap_req_2, &k5_atype_ap_req_3, &k5_atype_ap_req_4 };

c_typedef krb5_ap_req aux_type_untagged_ap_req;

c_global static const struct seq_info aux_seqinfo_untagged_ap_req = { ap_req_fields, (sizeof((ap_req_fields))) / (sizeof((ap_req_fields[0]))) };

c_global const struct atype_info k5_atype_untagged_ap_req = { atype_sequence, (sizeof(krb5_ap_req)), &aux_seqinfo_untagged_ap_req };

c_typedef aux_type_untagged_ap_req aux_type_ap_req;

c_global static const struct tagged_info aux_info_ap_req = { 14, APPLICATION, CONSTRUCTED, 0, &k5_atype_untagged_ap_req };

c_global const struct atype_info k5_atype_ap_req = { atype_tagged_thing, (sizeof(aux_type_ap_req)), &aux_info_ap_req };

c_typedef int aux_type_ap_rep_msg_type;

c_global static const struct immediate_info aux_info_ap_rep_msg_type = { 15, 0 };

c_global const struct atype_info k5_atype_ap_rep_msg_type = { atype_int_immediate, 0, &aux_info_ap_rep_msg_type };

c_typedef aux_type_krb5_version aux_type_ap_rep_0;

c_global static const struct tagged_info aux_info_ap_rep_0 = { 0, CONTEXT_SPECIFIC, CONSTRUCTED, 0, &k5_atype_krb5_version };

c_global const struct atype_info k5_atype_ap_rep_0 = { atype_tagged_thing, (sizeof(aux_type_ap_rep_0)), &aux_info_ap_rep_0 };

c_typedef aux_type_ap_rep_msg_type aux_type_ap_rep_1;

c_global static const struct tagged_info aux_info_ap_rep_1 = { 1, CONTEXT_SPECIFIC, CONSTRUCTED, 0, &k5_atype_ap_rep_msg_type };

c_global const struct atype_info k5_atype_ap_rep_1 = { atype_tagged_thing, (sizeof(aux_type_ap_rep_1)), &aux_info_ap_rep_1 };

c_typedef krb5_ap_rep aux_type_ap_rep_2_untagged;

c_global static const struct offset_info aux_info_ap_rep_2_untagged = { (__builtin_offsetof(krb5_ap_rep, enc_part) + 0 * ((sizeof((0 ? (aux_type_encrypted_data *)0 : &(((krb5_ap_rep *)0)->enc_part)))))), &k5_atype_encrypted_data };

c_global const struct atype_info k5_atype_ap_rep_2_untagged = { atype_offset, (sizeof(aux_type_ap_rep_2_untagged)), &aux_info_ap_rep_2_untagged };

c_typedef aux_type_ap_rep_2_untagged aux_type_ap_rep_2;

c_global static const struct tagged_info aux_info_ap_rep_2 = { 2, CONTEXT_SPECIFIC, CONSTRUCTED, 0, &k5_atype_ap_rep_2_untagged };

c_global const struct atype_info k5_atype_ap_rep_2 = { atype_tagged_thing, (sizeof(aux_type_ap_rep_2)), &aux_info_ap_rep_2 };

c_global static const struct atype_info * ap_rep_fields[3] = { &k5_atype_ap_rep_0, &k5_atype_ap_rep_1, &k5_atype_ap_rep_2 };

c_typedef krb5_ap_rep aux_type_untagged_ap_rep;

c_global static const struct seq_info aux_seqinfo_untagged_ap_rep = { ap_rep_fields, (sizeof((ap_rep_fields))) / (sizeof((ap_rep_fields[0]))) };

c_global const struct atype_info k5_atype_untagged_ap_rep = { atype_sequence, (sizeof(krb5_ap_rep)), &aux_seqinfo_untagged_ap_rep };

c_typedef aux_type_untagged_ap_rep aux_type_ap_rep;

c_global static const struct tagged_info aux_info_ap_rep = { 15, APPLICATION, CONSTRUCTED, 0, &k5_atype_untagged_ap_rep };

c_global const struct atype_info k5_atype_ap_rep = { atype_tagged_thing, (sizeof(aux_type_ap_rep)), &aux_info_ap_rep };

c_typedef krb5_ap_rep_enc_part aux_type_ap_rep_enc_part_0_untagged;

c_global static const struct offset_info aux_info_ap_rep_enc_part_0_untagged = { (__builtin_offsetof(krb5_ap_rep_enc_part, ctime) + 0 * ((sizeof((0 ? (aux_type_kerberos_time *)0 : &(((krb5_ap_rep_enc_part *)0)->ctime)))))), &k5_atype_kerberos_time };

c_global const struct atype_info k5_atype_ap_rep_enc_part_0_untagged = { atype_offset, (sizeof(aux_type_ap_rep_enc_part_0_untagged)), &aux_info_ap_rep_enc_part_0_untagged };

c_typedef aux_type_ap_rep_enc_part_0_untagged aux_type_ap_rep_enc_part_0;

c_global static const struct tagged_info aux_info_ap_rep_enc_part_0 = { 0, CONTEXT_SPECIFIC, CONSTRUCTED, 0, &k5_atype_ap_rep_enc_part_0_untagged };

c_global const struct atype_info k5_atype_ap_rep_enc_part_0 = { atype_tagged_thing, (sizeof(aux_type_ap_rep_enc_part_0)), &aux_info_ap_rep_enc_part_0 };

c_typedef krb5_ap_rep_enc_part aux_type_ap_rep_enc_part_1_untagged;

c_global static const struct offset_info aux_info_ap_rep_enc_part_1_untagged = { (__builtin_offsetof(krb5_ap_rep_enc_part, cusec) + 0 * ((sizeof((0 ? (aux_type_int32 *)0 : &(((krb5_ap_rep_enc_part *)0)->cusec)))))), &k5_atype_int32 };

c_global const struct atype_info k5_atype_ap_rep_enc_part_1_untagged = { atype_offset, (sizeof(aux_type_ap_rep_enc_part_1_untagged)), &aux_info_ap_rep_enc_part_1_untagged };

c_typedef aux_type_ap_rep_enc_part_1_untagged aux_type_ap_rep_enc_part_1;

c_global static const struct tagged_info aux_info_ap_rep_enc_part_1 = { 1, CONTEXT_SPECIFIC, CONSTRUCTED, 0, &k5_atype_ap_rep_enc_part_1_untagged };

c_global const struct atype_info k5_atype_ap_rep_enc_part_1 = { atype_tagged_thing, (sizeof(aux_type_ap_rep_enc_part_1)), &aux_info_ap_rep_enc_part_1 };

c_typedef krb5_ap_rep_enc_part aux_type_ap_rep_enc_part_2_untagged;

c_global static const struct offset_info aux_info_ap_rep_enc_part_2_untagged = { (__builtin_offsetof(krb5_ap_rep_enc_part, subkey) + 0 * ((sizeof((0 ? (aux_type_opt_ptr_encryption_key *)0 : &(((krb5_ap_rep_enc_part *)0)->subkey)))))), &k5_atype_opt_ptr_encryption_key };

c_global const struct atype_info k5_atype_ap_rep_enc_part_2_untagged = { atype_offset, (sizeof(aux_type_ap_rep_enc_part_2_untagged)), &aux_info_ap_rep_enc_part_2_untagged };

c_typedef aux_type_ap_rep_enc_part_2_untagged aux_type_ap_rep_enc_part_2;

c_global static const struct tagged_info aux_info_ap_rep_enc_part_2 = { 2, CONTEXT_SPECIFIC, CONSTRUCTED, 0, &k5_atype_ap_rep_enc_part_2_untagged };

c_global const struct atype_info k5_atype_ap_rep_enc_part_2 = { atype_tagged_thing, (sizeof(aux_type_ap_rep_enc_part_2)), &aux_info_ap_rep_enc_part_2 };

c_typedef krb5_ap_rep_enc_part aux_type_ap_rep_enc_part_3_untagged;

c_global static const struct offset_info aux_info_ap_rep_enc_part_3_untagged = { (__builtin_offsetof(krb5_ap_rep_enc_part, seq_number) + 0 * ((sizeof((0 ? (aux_type_opt_seqno *)0 : &(((krb5_ap_rep_enc_part *)0)->seq_number)))))), &k5_atype_opt_seqno };

c_global const struct atype_info k5_atype_ap_rep_enc_part_3_untagged = { atype_offset, (sizeof(aux_type_ap_rep_enc_part_3_untagged)), &aux_info_ap_rep_enc_part_3_untagged };

c_typedef aux_type_ap_rep_enc_part_3_untagged aux_type_ap_rep_enc_part_3;

c_global static const struct tagged_info aux_info_ap_rep_enc_part_3 = { 3, CONTEXT_SPECIFIC, CONSTRUCTED, 0, &k5_atype_ap_rep_enc_part_3_untagged };

c_global const struct atype_info k5_atype_ap_rep_enc_part_3 = { atype_tagged_thing, (sizeof(aux_type_ap_rep_enc_part_3)), &aux_info_ap_rep_enc_part_3 };

c_global static const struct atype_info * ap_rep_enc_part_fields[4] = { &k5_atype_ap_rep_enc_part_0, &k5_atype_ap_rep_enc_part_1, &k5_atype_ap_rep_enc_part_2, &k5_atype_ap_rep_enc_part_3 };

c_typedef krb5_ap_rep_enc_part aux_type_untagged_ap_rep_enc_part;

c_global static const struct seq_info aux_seqinfo_untagged_ap_rep_enc_part = { ap_rep_enc_part_fields, (sizeof((ap_rep_enc_part_fields))) / (sizeof((ap_rep_enc_part_fields[0]))) };

c_global const struct atype_info k5_atype_untagged_ap_rep_enc_part = { atype_sequence, (sizeof(krb5_ap_rep_enc_part)), &aux_seqinfo_untagged_ap_rep_enc_part };

c_typedef aux_type_untagged_ap_rep_enc_part aux_type_ap_rep_enc_part;

c_global static const struct tagged_info aux_info_ap_rep_enc_part = { 27, APPLICATION, CONSTRUCTED, 0, &k5_atype_untagged_ap_rep_enc_part };

c_global const struct atype_info k5_atype_ap_rep_enc_part = { atype_tagged_thing, (sizeof(aux_type_ap_rep_enc_part)), &aux_info_ap_rep_enc_part };

c_typedef aux_type_krb5_version aux_type_kdc_req_1;

c_global static const struct tagged_info aux_info_kdc_req_1 = { 1, CONTEXT_SPECIFIC, CONSTRUCTED, 0, &k5_atype_krb5_version };

c_global const struct atype_info k5_atype_kdc_req_1 = { atype_tagged_thing, (sizeof(aux_type_kdc_req_1)), &aux_info_kdc_req_1 };

c_typedef krb5_kdc_req aux_type_kdc_req_2_untagged;

c_global static const struct offset_info aux_info_kdc_req_2_untagged = { (__builtin_offsetof(krb5_kdc_req, msg_type) + 0 * ((sizeof((0 ? (aux_type_uint *)0 : &(((krb5_kdc_req *)0)->msg_type)))))), &k5_atype_uint };

c_global const struct atype_info k5_atype_kdc_req_2_untagged = { atype_offset, (sizeof(aux_type_kdc_req_2_untagged)), &aux_info_kdc_req_2_untagged };

c_typedef aux_type_kdc_req_2_untagged aux_type_kdc_req_2;

c_global static const struct tagged_info aux_info_kdc_req_2 = { 2, CONTEXT_SPECIFIC, CONSTRUCTED, 0, &k5_atype_kdc_req_2_untagged };

c_global const struct atype_info k5_atype_kdc_req_2 = { atype_tagged_thing, (sizeof(aux_type_kdc_req_2)), &aux_info_kdc_req_2 };

c_typedef krb5_kdc_req aux_type_kdc_req_3_untagged;

c_global static const struct offset_info aux_info_kdc_req_3_untagged = { (__builtin_offsetof(krb5_kdc_req, padata) + 0 * ((sizeof((0 ? (aux_type_opt_ptr_seqof_pa_data *)0 : &(((krb5_kdc_req *)0)->padata)))))), &k5_atype_opt_ptr_seqof_pa_data };

c_global const struct atype_info k5_atype_kdc_req_3_untagged = { atype_offset, (sizeof(aux_type_kdc_req_3_untagged)), &aux_info_kdc_req_3_untagged };

c_typedef aux_type_kdc_req_3_untagged aux_type_kdc_req_3;

c_global static const struct tagged_info aux_info_kdc_req_3 = { 3, CONTEXT_SPECIFIC, CONSTRUCTED, 0, &k5_atype_kdc_req_3_untagged };

c_global const struct atype_info k5_atype_kdc_req_3 = { atype_tagged_thing, (sizeof(aux_type_kdc_req_3)), &aux_info_kdc_req_3 };

c_typedef aux_type_kdc_req_body aux_type_kdc_req_4;

c_global static const struct tagged_info aux_info_kdc_req_4 = { 4, CONTEXT_SPECIFIC, CONSTRUCTED, 0, &k5_atype_kdc_req_body };

c_global const struct atype_info k5_atype_kdc_req_4 = { atype_tagged_thing, (sizeof(aux_type_kdc_req_4)), &aux_info_kdc_req_4 };

c_global static const struct atype_info * kdc_req_fields[4] = { &k5_atype_kdc_req_1, &k5_atype_kdc_req_2, &k5_atype_kdc_req_3, &k5_atype_kdc_req_4 };

c_typedef krb5_kdc_req aux_type_kdc_req;

c_global static const struct seq_info aux_seqinfo_kdc_req = { kdc_req_fields, (sizeof((kdc_req_fields))) / (sizeof((kdc_req_fields[0]))) };

c_global const struct atype_info k5_atype_kdc_req = { atype_sequence, (sizeof(krb5_kdc_req)), &aux_seqinfo_kdc_req };

c_typedef aux_type_kdc_req aux_type_as_req;

c_global static const struct tagged_info aux_info_as_req = { 10, APPLICATION, CONSTRUCTED, 0, &k5_atype_kdc_req };

c_global const struct atype_info k5_atype_as_req = { atype_tagged_thing, (sizeof(aux_type_as_req)), &aux_info_as_req };

c_typedef aux_type_kdc_req aux_type_tgs_req;

c_global static const struct tagged_info aux_info_tgs_req = { 12, APPLICATION, CONSTRUCTED, 0, &k5_atype_kdc_req };

c_global const struct atype_info k5_atype_tgs_req = { atype_tagged_thing, (sizeof(aux_type_tgs_req)), &aux_info_tgs_req };

c_typedef int aux_type_as_req_msg_type;

c_global static const struct immediate_info aux_info_as_req_msg_type = { ((krb5_msgtype)10), 0 };

c_global const struct atype_info k5_atype_as_req_msg_type = { atype_int_immediate, 0, &aux_info_as_req_msg_type };

c_typedef aux_type_as_req_msg_type aux_type_as_req_2;

c_global static const struct tagged_info aux_info_as_req_2 = { 2, CONTEXT_SPECIFIC, CONSTRUCTED, 0, &k5_atype_as_req_msg_type };

c_global const struct atype_info k5_atype_as_req_2 = { atype_tagged_thing, (sizeof(aux_type_as_req_2)), &aux_info_as_req_2 };

c_typedef int aux_type_tgs_req_msg_type;

c_global static const struct immediate_info aux_info_tgs_req_msg_type = { ((krb5_msgtype)12), 0 };

c_global const struct atype_info k5_atype_tgs_req_msg_type = { atype_int_immediate, 0, &aux_info_tgs_req_msg_type };

c_typedef aux_type_tgs_req_msg_type aux_type_tgs_req_2;

c_global static const struct tagged_info aux_info_tgs_req_2 = { 2, CONTEXT_SPECIFIC, CONSTRUCTED, 0, &k5_atype_tgs_req_msg_type };

c_global const struct atype_info k5_atype_tgs_req_2 = { atype_tagged_thing, (sizeof(aux_type_tgs_req_2)), &aux_info_tgs_req_2 };

c_global static const struct atype_info * as_req_fields[4] = { &k5_atype_kdc_req_1, &k5_atype_as_req_2, &k5_atype_kdc_req_3, &k5_atype_kdc_req_4 };

c_global static const struct atype_info * tgs_req_fields[4] = { &k5_atype_kdc_req_1, &k5_atype_tgs_req_2, &k5_atype_kdc_req_3, &k5_atype_kdc_req_4 };

c_typedef krb5_kdc_req aux_type_untagged_as_req;

c_global static const struct seq_info aux_seqinfo_untagged_as_req = { as_req_fields, (sizeof((as_req_fields))) / (sizeof((as_req_fields[0]))) };

c_global const struct atype_info k5_atype_untagged_as_req = { atype_sequence, (sizeof(krb5_kdc_req)), &aux_seqinfo_untagged_as_req };

c_typedef aux_type_untagged_as_req aux_type_as_req_encode;

c_global static const struct tagged_info aux_info_as_req_encode = { 10, APPLICATION, CONSTRUCTED, 0, &k5_atype_untagged_as_req };

c_global const struct atype_info k5_atype_as_req_encode = { atype_tagged_thing, (sizeof(aux_type_as_req_encode)), &aux_info_as_req_encode };

c_typedef krb5_kdc_req aux_type_untagged_tgs_req;

c_global static const struct seq_info aux_seqinfo_untagged_tgs_req = { tgs_req_fields, (sizeof((tgs_req_fields))) / (sizeof((tgs_req_fields[0]))) };

c_global const struct atype_info k5_atype_untagged_tgs_req = { atype_sequence, (sizeof(krb5_kdc_req)), &aux_seqinfo_untagged_tgs_req };

c_typedef aux_type_untagged_tgs_req aux_type_tgs_req_encode;

c_global static const struct tagged_info aux_info_tgs_req_encode = { 12, APPLICATION, CONSTRUCTED, 0, &k5_atype_untagged_tgs_req };

c_global const struct atype_info k5_atype_tgs_req_encode = { atype_tagged_thing, (sizeof(aux_type_tgs_req_encode)), &aux_info_tgs_req_encode };

c_typedef int aux_type_safe_msg_type;

c_global static const struct immediate_info aux_info_safe_msg_type = { 20, 0 };

c_global const struct atype_info k5_atype_safe_msg_type = { atype_int_immediate, 0, &aux_info_safe_msg_type };

c_typedef aux_type_krb5_version aux_type_safe_0;

c_global static const struct tagged_info aux_info_safe_0 = { 0, CONTEXT_SPECIFIC, CONSTRUCTED, 0, &k5_atype_krb5_version };

c_global const struct atype_info k5_atype_safe_0 = { atype_tagged_thing, (sizeof(aux_type_safe_0)), &aux_info_safe_0 };

c_typedef aux_type_safe_msg_type aux_type_safe_1;

c_global static const struct tagged_info aux_info_safe_1 = { 1, CONTEXT_SPECIFIC, CONSTRUCTED, 0, &k5_atype_safe_msg_type };

c_global const struct atype_info k5_atype_safe_1 = { atype_tagged_thing, (sizeof(aux_type_safe_1)), &aux_info_safe_1 };

c_typedef aux_type_safe_body aux_type_safe_2;

c_global static const struct tagged_info aux_info_safe_2 = { 2, CONTEXT_SPECIFIC, CONSTRUCTED, 0, &k5_atype_safe_body };

c_global const struct atype_info k5_atype_safe_2 = { atype_tagged_thing, (sizeof(aux_type_safe_2)), &aux_info_safe_2 };

c_typedef krb5_safe aux_type_safe_3_untagged;

c_global static const struct offset_info aux_info_safe_3_untagged = { (__builtin_offsetof(krb5_safe, checksum) + 0 * ((sizeof((0 ? (aux_type_checksum_ptr *)0 : &(((krb5_safe *)0)->checksum)))))), &k5_atype_checksum_ptr };

c_global const struct atype_info k5_atype_safe_3_untagged = { atype_offset, (sizeof(aux_type_safe_3_untagged)), &aux_info_safe_3_untagged };

c_typedef aux_type_safe_3_untagged aux_type_safe_3;

c_global static const struct tagged_info aux_info_safe_3 = { 3, CONTEXT_SPECIFIC, CONSTRUCTED, 0, &k5_atype_safe_3_untagged };

c_global const struct atype_info k5_atype_safe_3 = { atype_tagged_thing, (sizeof(aux_type_safe_3)), &aux_info_safe_3 };

c_global static const struct atype_info * safe_fields[4] = { &k5_atype_safe_0, &k5_atype_safe_1, &k5_atype_safe_2, &k5_atype_safe_3 };

c_typedef krb5_safe aux_type_untagged_safe;

c_global static const struct seq_info aux_seqinfo_untagged_safe = { safe_fields, (sizeof((safe_fields))) / (sizeof((safe_fields[0]))) };

c_global const struct atype_info k5_atype_untagged_safe = { atype_sequence, (sizeof(krb5_safe)), &aux_seqinfo_untagged_safe };

c_typedef aux_type_untagged_safe aux_type_safe;

c_global static const struct tagged_info aux_info_safe = { 20, APPLICATION, CONSTRUCTED, 0, &k5_atype_untagged_safe };

c_global const struct atype_info k5_atype_safe = { atype_tagged_thing, (sizeof(aux_type_safe)), &aux_info_safe };

c_typedef aux_type_der_data * aux_type_saved_safe_body_ptr;

c_fn static void * aux_loadptr_saved_safe_body_ptr(const void * p) {
  return *(aux_type_saved_safe_body_ptr *)p;
}

c_fn static void aux_storeptr_saved_safe_body_ptr(void * ptr, void * val) {
  *(aux_type_saved_safe_body_ptr *)val = ptr;
}

c_global static const struct ptr_info aux_info_saved_safe_body_ptr = { aux_loadptr_saved_safe_body_ptr, aux_storeptr_saved_safe_body_ptr, &k5_atype_der_data };

c_global const struct atype_info k5_atype_saved_safe_body_ptr = { atype_ptr, (sizeof(aux_type_saved_safe_body_ptr)), &aux_info_saved_safe_body_ptr };

c_typedef krb5_safe aux_type_safe_checksum_only;

c_global static const struct offset_info aux_info_safe_checksum_only = { (__builtin_offsetof(krb5_safe, checksum) + 0 * ((sizeof((0 ? (aux_type_checksum_ptr *)0 : &(((krb5_safe *)0)->checksum)))))), &k5_atype_checksum_ptr };

c_global const struct atype_info k5_atype_safe_checksum_only = { atype_offset, (sizeof(aux_type_safe_checksum_only)), &aux_info_safe_checksum_only };

c_typedef aux_type_safe_checksum_only * aux_type_safe_checksum_only_ptr;

c_fn static void * aux_loadptr_safe_checksum_only_ptr(const void * p) {
  return *(aux_type_safe_checksum_only_ptr *)p;
}

c_fn static void aux_storeptr_safe_checksum_only_ptr(void * ptr, void * val) {
  *(aux_type_safe_checksum_only_ptr *)val = ptr;
}

c_global static const struct ptr_info aux_info_safe_checksum_only_ptr = { aux_loadptr_safe_checksum_only_ptr, aux_storeptr_safe_checksum_only_ptr, &k5_atype_safe_checksum_only };

c_global const struct atype_info k5_atype_safe_checksum_only_ptr = { atype_ptr, (sizeof(aux_type_safe_checksum_only_ptr)), &aux_info_safe_checksum_only_ptr };

c_typedef struct krb5_safe_with_body aux_type_safe_with_body_2_untagged;

c_global static const struct offset_info aux_info_safe_with_body_2_untagged = { (__builtin_offsetof(struct krb5_safe_with_body, body) + 0 * ((sizeof((0 ? (aux_type_saved_safe_body_ptr *)0 : &(((struct krb5_safe_with_body *)0)->body)))))), &k5_atype_saved_safe_body_ptr };

c_global const struct atype_info k5_atype_safe_with_body_2_untagged = { atype_offset, (sizeof(aux_type_safe_with_body_2_untagged)), &aux_info_safe_with_body_2_untagged };

c_typedef aux_type_safe_with_body_2_untagged aux_type_safe_with_body_2;

c_global static const struct tagged_info aux_info_safe_with_body_2 = { 2, CONTEXT_SPECIFIC, CONSTRUCTED, 0, &k5_atype_safe_with_body_2_untagged };

c_global const struct atype_info k5_atype_safe_with_body_2 = { atype_tagged_thing, (sizeof(aux_type_safe_with_body_2)), &aux_info_safe_with_body_2 };

c_typedef struct krb5_safe_with_body aux_type_safe_with_body_3_untagged;

c_global static const struct offset_info aux_info_safe_with_body_3_untagged = { (__builtin_offsetof(struct krb5_safe_with_body, safe) + 0 * ((sizeof((0 ? (aux_type_safe_checksum_only_ptr *)0 : &(((struct krb5_safe_with_body *)0)->safe)))))), &k5_atype_safe_checksum_only_ptr };

c_global const struct atype_info k5_atype_safe_with_body_3_untagged = { atype_offset, (sizeof(aux_type_safe_with_body_3_untagged)), &aux_info_safe_with_body_3_untagged };

c_typedef aux_type_safe_with_body_3_untagged aux_type_safe_with_body_3;

c_global static const struct tagged_info aux_info_safe_with_body_3 = { 3, CONTEXT_SPECIFIC, CONSTRUCTED, 0, &k5_atype_safe_with_body_3_untagged };

c_global const struct atype_info k5_atype_safe_with_body_3 = { atype_tagged_thing, (sizeof(aux_type_safe_with_body_3)), &aux_info_safe_with_body_3 };

c_global static const struct atype_info * safe_with_body_fields[4] = { &k5_atype_safe_0, &k5_atype_safe_1, &k5_atype_safe_with_body_2, &k5_atype_safe_with_body_3 };

c_typedef struct krb5_safe_with_body aux_type_untagged_safe_with_body;

c_global static const struct seq_info aux_seqinfo_untagged_safe_with_body = { safe_with_body_fields, (sizeof((safe_with_body_fields))) / (sizeof((safe_with_body_fields[0]))) };

c_global const struct atype_info k5_atype_untagged_safe_with_body = { atype_sequence, (sizeof(struct krb5_safe_with_body)), &aux_seqinfo_untagged_safe_with_body };

c_typedef aux_type_untagged_safe_with_body aux_type_safe_with_body;

c_global static const struct tagged_info aux_info_safe_with_body = { 20, APPLICATION, CONSTRUCTED, 0, &k5_atype_untagged_safe_with_body };

c_global const struct atype_info k5_atype_safe_with_body = { atype_tagged_thing, (sizeof(aux_type_safe_with_body)), &aux_info_safe_with_body };

c_typedef int aux_type_priv_msg_type;

c_global static const struct immediate_info aux_info_priv_msg_type = { 21, 0 };

c_global const struct atype_info k5_atype_priv_msg_type = { atype_int_immediate, 0, &aux_info_priv_msg_type };

c_typedef aux_type_krb5_version aux_type_priv_0;

c_global static const struct tagged_info aux_info_priv_0 = { 0, CONTEXT_SPECIFIC, CONSTRUCTED, 0, &k5_atype_krb5_version };

c_global const struct atype_info k5_atype_priv_0 = { atype_tagged_thing, (sizeof(aux_type_priv_0)), &aux_info_priv_0 };

c_typedef aux_type_priv_msg_type aux_type_priv_1;

c_global static const struct tagged_info aux_info_priv_1 = { 1, CONTEXT_SPECIFIC, CONSTRUCTED, 0, &k5_atype_priv_msg_type };

c_global const struct atype_info k5_atype_priv_1 = { atype_tagged_thing, (sizeof(aux_type_priv_1)), &aux_info_priv_1 };

c_typedef krb5_priv aux_type_priv_3_untagged;

c_global static const struct offset_info aux_info_priv_3_untagged = { (__builtin_offsetof(krb5_priv, enc_part) + 0 * ((sizeof((0 ? (aux_type_encrypted_data *)0 : &(((krb5_priv *)0)->enc_part)))))), &k5_atype_encrypted_data };

c_global const struct atype_info k5_atype_priv_3_untagged = { atype_offset, (sizeof(aux_type_priv_3_untagged)), &aux_info_priv_3_untagged };

c_typedef aux_type_priv_3_untagged aux_type_priv_3;

c_global static const struct tagged_info aux_info_priv_3 = { 3, CONTEXT_SPECIFIC, CONSTRUCTED, 0, &k5_atype_priv_3_untagged };

c_global const struct atype_info k5_atype_priv_3 = { atype_tagged_thing, (sizeof(aux_type_priv_3)), &aux_info_priv_3 };

c_global static const struct atype_info * priv_fields[3] = { &k5_atype_priv_0, &k5_atype_priv_1, &k5_atype_priv_3 };

c_typedef krb5_priv aux_type_untagged_priv;

c_global static const struct seq_info aux_seqinfo_untagged_priv = { priv_fields, (sizeof((priv_fields))) / (sizeof((priv_fields[0]))) };

c_global const struct atype_info k5_atype_untagged_priv = { atype_sequence, (sizeof(krb5_priv)), &aux_seqinfo_untagged_priv };

c_typedef aux_type_untagged_priv aux_type_priv;

c_global static const struct tagged_info aux_info_priv = { 21, APPLICATION, CONSTRUCTED, 0, &k5_atype_untagged_priv };

c_global const struct atype_info k5_atype_priv = { atype_tagged_thing, (sizeof(aux_type_priv)), &aux_info_priv };

c_fn static int is_priv_timestamp_set(const void * p) {
  const krb5_priv_enc_part * val = p;
  return (val->timestamp != 0);
}

c_typedef krb5_priv_enc_part aux_type_priv_enc_part_0_untagged;

c_global static const struct offset_info aux_info_priv_enc_part_0_untagged = { (__builtin_offsetof(krb5_priv_enc_part, user_data) + 0 * ((sizeof((0 ? (aux_type_ostring_data *)0 : &(((krb5_priv_enc_part *)0)->user_data)))))), &k5_atype_ostring_data };

c_global const struct atype_info k5_atype_priv_enc_part_0_untagged = { atype_offset, (sizeof(aux_type_priv_enc_part_0_untagged)), &aux_info_priv_enc_part_0_untagged };

c_typedef aux_type_priv_enc_part_0_untagged aux_type_priv_enc_part_0;

c_global static const struct tagged_info aux_info_priv_enc_part_0 = { 0, CONTEXT_SPECIFIC, CONSTRUCTED, 0, &k5_atype_priv_enc_part_0_untagged };

c_global const struct atype_info k5_atype_priv_enc_part_0 = { atype_tagged_thing, (sizeof(aux_type_priv_enc_part_0)), &aux_info_priv_enc_part_0 };

c_typedef krb5_priv_enc_part aux_type_priv_enc_part_1_untagged;

c_global static const struct offset_info aux_info_priv_enc_part_1_untagged = { (__builtin_offsetof(krb5_priv_enc_part, timestamp) + 0 * ((sizeof((0 ? (aux_type_opt_kerberos_time *)0 : &(((krb5_priv_enc_part *)0)->timestamp)))))), &k5_atype_opt_kerberos_time };

c_global const struct atype_info k5_atype_priv_enc_part_1_untagged = { atype_offset, (sizeof(aux_type_priv_enc_part_1_untagged)), &aux_info_priv_enc_part_1_untagged };

c_typedef aux_type_priv_enc_part_1_untagged aux_type_priv_enc_part_1;

c_global static const struct tagged_info aux_info_priv_enc_part_1 = { 1, CONTEXT_SPECIFIC, CONSTRUCTED, 0, &k5_atype_priv_enc_part_1_untagged };

c_global const struct atype_info k5_atype_priv_enc_part_1 = { atype_tagged_thing, (sizeof(aux_type_priv_enc_part_1)), &aux_info_priv_enc_part_1 };

c_typedef krb5_priv_enc_part aux_type_priv_enc_part_2_def_untagged;

c_global static const struct offset_info aux_info_priv_enc_part_2_def_untagged = { (__builtin_offsetof(krb5_priv_enc_part, usec) + 0 * ((sizeof((0 ? (aux_type_int32 *)0 : &(((krb5_priv_enc_part *)0)->usec)))))), &k5_atype_int32 };

c_global const struct atype_info k5_atype_priv_enc_part_2_def_untagged = { atype_offset, (sizeof(aux_type_priv_enc_part_2_def_untagged)), &aux_info_priv_enc_part_2_def_untagged };

c_typedef aux_type_priv_enc_part_2_def_untagged aux_type_priv_enc_part_2_def;

c_global static const struct tagged_info aux_info_priv_enc_part_2_def = { 2, CONTEXT_SPECIFIC, CONSTRUCTED, 0, &k5_atype_priv_enc_part_2_def_untagged };

c_global const struct atype_info k5_atype_priv_enc_part_2_def = { atype_tagged_thing, (sizeof(aux_type_priv_enc_part_2_def)), &aux_info_priv_enc_part_2_def };

c_typedef aux_type_priv_enc_part_2_def aux_type_priv_enc_part_2;

c_global static const struct optional_info aux_info_priv_enc_part_2 = { is_priv_timestamp_set, ((void *)0), &k5_atype_priv_enc_part_2_def };

c_global const struct atype_info k5_atype_priv_enc_part_2 = { atype_optional, (sizeof(aux_type_priv_enc_part_2)), &aux_info_priv_enc_part_2 };

c_typedef krb5_priv_enc_part aux_type_priv_enc_part_3_untagged;

c_global static const struct offset_info aux_info_priv_enc_part_3_untagged = { (__builtin_offsetof(krb5_priv_enc_part, seq_number) + 0 * ((sizeof((0 ? (aux_type_opt_seqno *)0 : &(((krb5_priv_enc_part *)0)->seq_number)))))), &k5_atype_opt_seqno };

c_global const struct atype_info k5_atype_priv_enc_part_3_untagged = { atype_offset, (sizeof(aux_type_priv_enc_part_3_untagged)), &aux_info_priv_enc_part_3_untagged };

c_typedef aux_type_priv_enc_part_3_untagged aux_type_priv_enc_part_3;

c_global static const struct tagged_info aux_info_priv_enc_part_3 = { 3, CONTEXT_SPECIFIC, CONSTRUCTED, 0, &k5_atype_priv_enc_part_3_untagged };

c_global const struct atype_info k5_atype_priv_enc_part_3 = { atype_tagged_thing, (sizeof(aux_type_priv_enc_part_3)), &aux_info_priv_enc_part_3 };

c_typedef krb5_priv_enc_part aux_type_priv_enc_part_4_untagged;

c_global static const struct offset_info aux_info_priv_enc_part_4_untagged = { (__builtin_offsetof(krb5_priv_enc_part, s_address) + 0 * ((sizeof((0 ? (aux_type_address_ptr *)0 : &(((krb5_priv_enc_part *)0)->s_address)))))), &k5_atype_address_ptr };

c_global const struct atype_info k5_atype_priv_enc_part_4_untagged = { atype_offset, (sizeof(aux_type_priv_enc_part_4_untagged)), &aux_info_priv_enc_part_4_untagged };

c_typedef aux_type_priv_enc_part_4_untagged aux_type_priv_enc_part_4;

c_global static const struct tagged_info aux_info_priv_enc_part_4 = { 4, CONTEXT_SPECIFIC, CONSTRUCTED, 0, &k5_atype_priv_enc_part_4_untagged };

c_global const struct atype_info k5_atype_priv_enc_part_4 = { atype_tagged_thing, (sizeof(aux_type_priv_enc_part_4)), &aux_info_priv_enc_part_4 };

c_typedef krb5_priv_enc_part aux_type_priv_enc_part_5_untagged;

c_global static const struct offset_info aux_info_priv_enc_part_5_untagged = { (__builtin_offsetof(krb5_priv_enc_part, r_address) + 0 * ((sizeof((0 ? (aux_type_opt_address_ptr *)0 : &(((krb5_priv_enc_part *)0)->r_address)))))), &k5_atype_opt_address_ptr };

c_global const struct atype_info k5_atype_priv_enc_part_5_untagged = { atype_offset, (sizeof(aux_type_priv_enc_part_5_untagged)), &aux_info_priv_enc_part_5_untagged };

c_typedef aux_type_priv_enc_part_5_untagged aux_type_priv_enc_part_5;

c_global static const struct tagged_info aux_info_priv_enc_part_5 = { 5, CONTEXT_SPECIFIC, CONSTRUCTED, 0, &k5_atype_priv_enc_part_5_untagged };

c_global const struct atype_info k5_atype_priv_enc_part_5 = { atype_tagged_thing, (sizeof(aux_type_priv_enc_part_5)), &aux_info_priv_enc_part_5 };

c_global static const struct atype_info * priv_enc_part_fields[6] = { &k5_atype_priv_enc_part_0, &k5_atype_priv_enc_part_1, &k5_atype_priv_enc_part_2, &k5_atype_priv_enc_part_3, &k5_atype_priv_enc_part_4, &k5_atype_priv_enc_part_5 };

c_typedef krb5_priv_enc_part aux_type_untagged_priv_enc_part;

c_global static const struct seq_info aux_seqinfo_untagged_priv_enc_part = { priv_enc_part_fields, (sizeof((priv_enc_part_fields))) / (sizeof((priv_enc_part_fields[0]))) };

c_global const struct atype_info k5_atype_untagged_priv_enc_part = { atype_sequence, (sizeof(krb5_priv_enc_part)), &aux_seqinfo_untagged_priv_enc_part };

c_typedef aux_type_untagged_priv_enc_part aux_type_priv_enc_part;

c_global static const struct tagged_info aux_info_priv_enc_part = { 28, APPLICATION, CONSTRUCTED, 0, &k5_atype_untagged_priv_enc_part };

c_global const struct atype_info k5_atype_priv_enc_part = { atype_tagged_thing, (sizeof(aux_type_priv_enc_part)), &aux_info_priv_enc_part };

c_typedef int aux_type_cred_msg_type;

c_global static const struct immediate_info aux_info_cred_msg_type = { 22, 0 };

c_global const struct atype_info k5_atype_cred_msg_type = { atype_int_immediate, 0, &aux_info_cred_msg_type };

c_typedef aux_type_krb5_version aux_type_cred_0;

c_global static const struct tagged_info aux_info_cred_0 = { 0, CONTEXT_SPECIFIC, CONSTRUCTED, 0, &k5_atype_krb5_version };

c_global const struct atype_info k5_atype_cred_0 = { atype_tagged_thing, (sizeof(aux_type_cred_0)), &aux_info_cred_0 };

c_typedef aux_type_cred_msg_type aux_type_cred_1;

c_global static const struct tagged_info aux_info_cred_1 = { 1, CONTEXT_SPECIFIC, CONSTRUCTED, 0, &k5_atype_cred_msg_type };

c_global const struct atype_info k5_atype_cred_1 = { atype_tagged_thing, (sizeof(aux_type_cred_1)), &aux_info_cred_1 };

c_typedef krb5_cred aux_type_cred_2_untagged;

c_global static const struct offset_info aux_info_cred_2_untagged = { (__builtin_offsetof(krb5_cred, tickets) + 0 * ((sizeof((0 ? (aux_type_ptr_seqof_ticket *)0 : &(((krb5_cred *)0)->tickets)))))), &k5_atype_ptr_seqof_ticket };

c_global const struct atype_info k5_atype_cred_2_untagged = { atype_offset, (sizeof(aux_type_cred_2_untagged)), &aux_info_cred_2_untagged };

c_typedef aux_type_cred_2_untagged aux_type_cred_2;

c_global static const struct tagged_info aux_info_cred_2 = { 2, CONTEXT_SPECIFIC, CONSTRUCTED, 0, &k5_atype_cred_2_untagged };

c_global const struct atype_info k5_atype_cred_2 = { atype_tagged_thing, (sizeof(aux_type_cred_2)), &aux_info_cred_2 };

c_typedef krb5_cred aux_type_cred_3_untagged;

c_global static const struct offset_info aux_info_cred_3_untagged = { (__builtin_offsetof(krb5_cred, enc_part) + 0 * ((sizeof((0 ? (aux_type_encrypted_data *)0 : &(((krb5_cred *)0)->enc_part)))))), &k5_atype_encrypted_data };

c_global const struct atype_info k5_atype_cred_3_untagged = { atype_offset, (sizeof(aux_type_cred_3_untagged)), &aux_info_cred_3_untagged };

c_typedef aux_type_cred_3_untagged aux_type_cred_3;

c_global static const struct tagged_info aux_info_cred_3 = { 3, CONTEXT_SPECIFIC, CONSTRUCTED, 0, &k5_atype_cred_3_untagged };

c_global const struct atype_info k5_atype_cred_3 = { atype_tagged_thing, (sizeof(aux_type_cred_3)), &aux_info_cred_3 };

c_global static const struct atype_info * cred_fields[4] = { &k5_atype_cred_0, &k5_atype_cred_1, &k5_atype_cred_2, &k5_atype_cred_3 };

c_typedef krb5_cred aux_type_untagged_cred;

c_global static const struct seq_info aux_seqinfo_untagged_cred = { cred_fields, (sizeof((cred_fields))) / (sizeof((cred_fields[0]))) };

c_global const struct atype_info k5_atype_untagged_cred = { atype_sequence, (sizeof(krb5_cred)), &aux_seqinfo_untagged_cred };

c_typedef aux_type_untagged_cred aux_type_krb5_cred;

c_global static const struct tagged_info aux_info_krb5_cred = { 22, APPLICATION, CONSTRUCTED, 0, &k5_atype_untagged_cred };

c_global const struct atype_info k5_atype_krb5_cred = { atype_tagged_thing, (sizeof(aux_type_krb5_cred)), &aux_info_krb5_cred };

c_fn static int is_cred_timestamp_set(const void * p) {
  const krb5_cred_enc_part * val = p;
  return (val->timestamp != 0);
}

c_typedef krb5_cred_enc_part aux_type_enc_cred_part_0_untagged;

c_global static const struct offset_info aux_info_enc_cred_part_0_untagged = { (__builtin_offsetof(krb5_cred_enc_part, ticket_info) + 0 * ((sizeof((0 ? (aux_type_ptrseqof_cred_info *)0 : &(((krb5_cred_enc_part *)0)->ticket_info)))))), &k5_atype_ptrseqof_cred_info };

c_global const struct atype_info k5_atype_enc_cred_part_0_untagged = { atype_offset, (sizeof(aux_type_enc_cred_part_0_untagged)), &aux_info_enc_cred_part_0_untagged };

c_typedef aux_type_enc_cred_part_0_untagged aux_type_enc_cred_part_0;

c_global static const struct tagged_info aux_info_enc_cred_part_0 = { 0, CONTEXT_SPECIFIC, CONSTRUCTED, 0, &k5_atype_enc_cred_part_0_untagged };

c_global const struct atype_info k5_atype_enc_cred_part_0 = { atype_tagged_thing, (sizeof(aux_type_enc_cred_part_0)), &aux_info_enc_cred_part_0 };

c_typedef krb5_cred_enc_part aux_type_enc_cred_part_1_untagged;

c_global static const struct offset_info aux_info_enc_cred_part_1_untagged = { (__builtin_offsetof(krb5_cred_enc_part, nonce) + 0 * ((sizeof((0 ? (aux_type_opt_int32 *)0 : &(((krb5_cred_enc_part *)0)->nonce)))))), &k5_atype_opt_int32 };

c_global const struct atype_info k5_atype_enc_cred_part_1_untagged = { atype_offset, (sizeof(aux_type_enc_cred_part_1_untagged)), &aux_info_enc_cred_part_1_untagged };

c_typedef aux_type_enc_cred_part_1_untagged aux_type_enc_cred_part_1;

c_global static const struct tagged_info aux_info_enc_cred_part_1 = { 1, CONTEXT_SPECIFIC, CONSTRUCTED, 0, &k5_atype_enc_cred_part_1_untagged };

c_global const struct atype_info k5_atype_enc_cred_part_1 = { atype_tagged_thing, (sizeof(aux_type_enc_cred_part_1)), &aux_info_enc_cred_part_1 };

c_typedef krb5_cred_enc_part aux_type_enc_cred_part_2_untagged;

c_global static const struct offset_info aux_info_enc_cred_part_2_untagged = { (__builtin_offsetof(krb5_cred_enc_part, timestamp) + 0 * ((sizeof((0 ? (aux_type_opt_kerberos_time *)0 : &(((krb5_cred_enc_part *)0)->timestamp)))))), &k5_atype_opt_kerberos_time };

c_global const struct atype_info k5_atype_enc_cred_part_2_untagged = { atype_offset, (sizeof(aux_type_enc_cred_part_2_untagged)), &aux_info_enc_cred_part_2_untagged };

c_typedef aux_type_enc_cred_part_2_untagged aux_type_enc_cred_part_2;

c_global static const struct tagged_info aux_info_enc_cred_part_2 = { 2, CONTEXT_SPECIFIC, CONSTRUCTED, 0, &k5_atype_enc_cred_part_2_untagged };

c_global const struct atype_info k5_atype_enc_cred_part_2 = { atype_tagged_thing, (sizeof(aux_type_enc_cred_part_2)), &aux_info_enc_cred_part_2 };

c_typedef krb5_cred_enc_part aux_type_enc_cred_part_3_def_untagged;

c_global static const struct offset_info aux_info_enc_cred_part_3_def_untagged = { (__builtin_offsetof(krb5_cred_enc_part, usec) + 0 * ((sizeof((0 ? (aux_type_int32 *)0 : &(((krb5_cred_enc_part *)0)->usec)))))), &k5_atype_int32 };

c_global const struct atype_info k5_atype_enc_cred_part_3_def_untagged = { atype_offset, (sizeof(aux_type_enc_cred_part_3_def_untagged)), &aux_info_enc_cred_part_3_def_untagged };

c_typedef aux_type_enc_cred_part_3_def_untagged aux_type_enc_cred_part_3_def;

c_global static const struct tagged_info aux_info_enc_cred_part_3_def = { 3, CONTEXT_SPECIFIC, CONSTRUCTED, 0, &k5_atype_enc_cred_part_3_def_untagged };

c_global const struct atype_info k5_atype_enc_cred_part_3_def = { atype_tagged_thing, (sizeof(aux_type_enc_cred_part_3_def)), &aux_info_enc_cred_part_3_def };

c_typedef aux_type_enc_cred_part_3_def aux_type_enc_cred_part_3;

c_global static const struct optional_info aux_info_enc_cred_part_3 = { is_cred_timestamp_set, ((void *)0), &k5_atype_enc_cred_part_3_def };

c_global const struct atype_info k5_atype_enc_cred_part_3 = { atype_optional, (sizeof(aux_type_enc_cred_part_3)), &aux_info_enc_cred_part_3 };

c_typedef krb5_cred_enc_part aux_type_enc_cred_part_4_untagged;

c_global static const struct offset_info aux_info_enc_cred_part_4_untagged = { (__builtin_offsetof(krb5_cred_enc_part, s_address) + 0 * ((sizeof((0 ? (aux_type_opt_address_ptr *)0 : &(((krb5_cred_enc_part *)0)->s_address)))))), &k5_atype_opt_address_ptr };

c_global const struct atype_info k5_atype_enc_cred_part_4_untagged = { atype_offset, (sizeof(aux_type_enc_cred_part_4_untagged)), &aux_info_enc_cred_part_4_untagged };

c_typedef aux_type_enc_cred_part_4_untagged aux_type_enc_cred_part_4;

c_global static const struct tagged_info aux_info_enc_cred_part_4 = { 4, CONTEXT_SPECIFIC, CONSTRUCTED, 0, &k5_atype_enc_cred_part_4_untagged };

c_global const struct atype_info k5_atype_enc_cred_part_4 = { atype_tagged_thing, (sizeof(aux_type_enc_cred_part_4)), &aux_info_enc_cred_part_4 };

c_typedef krb5_cred_enc_part aux_type_enc_cred_part_5_untagged;

c_global static const struct offset_info aux_info_enc_cred_part_5_untagged = { (__builtin_offsetof(krb5_cred_enc_part, r_address) + 0 * ((sizeof((0 ? (aux_type_opt_address_ptr *)0 : &(((krb5_cred_enc_part *)0)->r_address)))))), &k5_atype_opt_address_ptr };

c_global const struct atype_info k5_atype_enc_cred_part_5_untagged = { atype_offset, (sizeof(aux_type_enc_cred_part_5_untagged)), &aux_info_enc_cred_part_5_untagged };

c_typedef aux_type_enc_cred_part_5_untagged aux_type_enc_cred_part_5;

c_global static const struct tagged_info aux_info_enc_cred_part_5 = { 5, CONTEXT_SPECIFIC, CONSTRUCTED, 0, &k5_atype_enc_cred_part_5_untagged };

c_global const struct atype_info k5_atype_enc_cred_part_5 = { atype_tagged_thing, (sizeof(aux_type_enc_cred_part_5)), &aux_info_enc_cred_part_5 };

c_global static const struct atype_info * enc_cred_part_fields[6] = { &k5_atype_enc_cred_part_0, &k5_atype_enc_cred_part_1, &k5_atype_enc_cred_part_2, &k5_atype_enc_cred_part_3, &k5_atype_enc_cred_part_4, &k5_atype_enc_cred_part_5 };

c_typedef krb5_cred_enc_part aux_type_untagged_enc_cred_part;

c_global static const struct seq_info aux_seqinfo_untagged_enc_cred_part = { enc_cred_part_fields, (sizeof((enc_cred_part_fields))) / (sizeof((enc_cred_part_fields[0]))) };

c_global const struct atype_info k5_atype_untagged_enc_cred_part = { atype_sequence, (sizeof(krb5_cred_enc_part)), &aux_seqinfo_untagged_enc_cred_part };

c_typedef aux_type_untagged_enc_cred_part aux_type_enc_cred_part;

c_global static const struct tagged_info aux_info_enc_cred_part = { 29, APPLICATION, CONSTRUCTED, 0, &k5_atype_untagged_enc_cred_part };

c_global const struct atype_info k5_atype_enc_cred_part = { atype_tagged_thing, (sizeof(aux_type_enc_cred_part)), &aux_info_enc_cred_part };

c_typedef int aux_type_error_msg_type;

c_global static const struct immediate_info aux_info_error_msg_type = { 30, 0 };

c_global const struct atype_info k5_atype_error_msg_type = { atype_int_immediate, 0, &aux_info_error_msg_type };

c_typedef aux_type_krb5_version aux_type_error_0;

c_global static const struct tagged_info aux_info_error_0 = { 0, CONTEXT_SPECIFIC, CONSTRUCTED, 0, &k5_atype_krb5_version };

c_global const struct atype_info k5_atype_error_0 = { atype_tagged_thing, (sizeof(aux_type_error_0)), &aux_info_error_0 };

c_typedef aux_type_error_msg_type aux_type_error_1;

c_global static const struct tagged_info aux_info_error_1 = { 1, CONTEXT_SPECIFIC, CONSTRUCTED, 0, &k5_atype_error_msg_type };

c_global const struct atype_info k5_atype_error_1 = { atype_tagged_thing, (sizeof(aux_type_error_1)), &aux_info_error_1 };

c_typedef krb5_error aux_type_error_2_untagged;

c_global static const struct offset_info aux_info_error_2_untagged = { (__builtin_offsetof(krb5_error, ctime) + 0 * ((sizeof((0 ? (aux_type_opt_kerberos_time *)0 : &(((krb5_error *)0)->ctime)))))), &k5_atype_opt_kerberos_time };

c_global const struct atype_info k5_atype_error_2_untagged = { atype_offset, (sizeof(aux_type_error_2_untagged)), &aux_info_error_2_untagged };

c_typedef aux_type_error_2_untagged aux_type_error_2;

c_global static const struct tagged_info aux_info_error_2 = { 2, CONTEXT_SPECIFIC, CONSTRUCTED, 0, &k5_atype_error_2_untagged };

c_global const struct atype_info k5_atype_error_2 = { atype_tagged_thing, (sizeof(aux_type_error_2)), &aux_info_error_2 };

c_typedef krb5_error aux_type_error_3_untagged;

c_global static const struct offset_info aux_info_error_3_untagged = { (__builtin_offsetof(krb5_error, cusec) + 0 * ((sizeof((0 ? (aux_type_opt_int32 *)0 : &(((krb5_error *)0)->cusec)))))), &k5_atype_opt_int32 };

c_global const struct atype_info k5_atype_error_3_untagged = { atype_offset, (sizeof(aux_type_error_3_untagged)), &aux_info_error_3_untagged };

c_typedef aux_type_error_3_untagged aux_type_error_3;

c_global static const struct tagged_info aux_info_error_3 = { 3, CONTEXT_SPECIFIC, CONSTRUCTED, 0, &k5_atype_error_3_untagged };

c_global const struct atype_info k5_atype_error_3 = { atype_tagged_thing, (sizeof(aux_type_error_3)), &aux_info_error_3 };

c_typedef krb5_error aux_type_error_4_untagged;

c_global static const struct offset_info aux_info_error_4_untagged = { (__builtin_offsetof(krb5_error, stime) + 0 * ((sizeof((0 ? (aux_type_kerberos_time *)0 : &(((krb5_error *)0)->stime)))))), &k5_atype_kerberos_time };

c_global const struct atype_info k5_atype_error_4_untagged = { atype_offset, (sizeof(aux_type_error_4_untagged)), &aux_info_error_4_untagged };

c_typedef aux_type_error_4_untagged aux_type_error_4;

c_global static const struct tagged_info aux_info_error_4 = { 4, CONTEXT_SPECIFIC, CONSTRUCTED, 0, &k5_atype_error_4_untagged };

c_global const struct atype_info k5_atype_error_4 = { atype_tagged_thing, (sizeof(aux_type_error_4)), &aux_info_error_4 };

c_typedef krb5_error aux_type_error_5_untagged;

c_global static const struct offset_info aux_info_error_5_untagged = { (__builtin_offsetof(krb5_error, susec) + 0 * ((sizeof((0 ? (aux_type_int32 *)0 : &(((krb5_error *)0)->susec)))))), &k5_atype_int32 };

c_global const struct atype_info k5_atype_error_5_untagged = { atype_offset, (sizeof(aux_type_error_5_untagged)), &aux_info_error_5_untagged };

c_typedef aux_type_error_5_untagged aux_type_error_5;

c_global static const struct tagged_info aux_info_error_5 = { 5, CONTEXT_SPECIFIC, CONSTRUCTED, 0, &k5_atype_error_5_untagged };

c_global const struct atype_info k5_atype_error_5 = { atype_tagged_thing, (sizeof(aux_type_error_5)), &aux_info_error_5 };

c_typedef krb5_error aux_type_error_6_untagged;

c_global static const struct offset_info aux_info_error_6_untagged = { (__builtin_offsetof(krb5_error, error) + 0 * ((sizeof((0 ? (aux_type_uint32 *)0 : &(((krb5_error *)0)->error)))))), &k5_atype_uint32 };

c_global const struct atype_info k5_atype_error_6_untagged = { atype_offset, (sizeof(aux_type_error_6_untagged)), &aux_info_error_6_untagged };

c_typedef aux_type_error_6_untagged aux_type_error_6;

c_global static const struct tagged_info aux_info_error_6 = { 6, CONTEXT_SPECIFIC, CONSTRUCTED, 0, &k5_atype_error_6_untagged };

c_global const struct atype_info k5_atype_error_6 = { atype_tagged_thing, (sizeof(aux_type_error_6)), &aux_info_error_6 };

c_typedef krb5_error aux_type_error_7_untagged;

c_global static const struct offset_info aux_info_error_7_untagged = { (__builtin_offsetof(krb5_error, client) + 0 * ((sizeof((0 ? (aux_type_opt_realm_of_principal *)0 : &(((krb5_error *)0)->client)))))), &k5_atype_opt_realm_of_principal };

c_global const struct atype_info k5_atype_error_7_untagged = { atype_offset, (sizeof(aux_type_error_7_untagged)), &aux_info_error_7_untagged };

c_typedef aux_type_error_7_untagged aux_type_error_7;

c_global static const struct tagged_info aux_info_error_7 = { 7, CONTEXT_SPECIFIC, CONSTRUCTED, 0, &k5_atype_error_7_untagged };

c_global const struct atype_info k5_atype_error_7 = { atype_tagged_thing, (sizeof(aux_type_error_7)), &aux_info_error_7 };

c_typedef krb5_error aux_type_error_8_untagged;

c_global static const struct offset_info aux_info_error_8_untagged = { (__builtin_offsetof(krb5_error, client) + 0 * ((sizeof((0 ? (aux_type_opt_principal *)0 : &(((krb5_error *)0)->client)))))), &k5_atype_opt_principal };

c_global const struct atype_info k5_atype_error_8_untagged = { atype_offset, (sizeof(aux_type_error_8_untagged)), &aux_info_error_8_untagged };

c_typedef aux_type_error_8_untagged aux_type_error_8;

c_global static const struct tagged_info aux_info_error_8 = { 8, CONTEXT_SPECIFIC, CONSTRUCTED, 0, &k5_atype_error_8_untagged };

c_global const struct atype_info k5_atype_error_8 = { atype_tagged_thing, (sizeof(aux_type_error_8)), &aux_info_error_8 };

c_typedef krb5_error aux_type_error_9_untagged;

c_global static const struct offset_info aux_info_error_9_untagged = { (__builtin_offsetof(krb5_error, server) + 0 * ((sizeof((0 ? (aux_type_realm_of_principal *)0 : &(((krb5_error *)0)->server)))))), &k5_atype_realm_of_principal };

c_global const struct atype_info k5_atype_error_9_untagged = { atype_offset, (sizeof(aux_type_error_9_untagged)), &aux_info_error_9_untagged };

c_typedef aux_type_error_9_untagged aux_type_error_9;

c_global static const struct tagged_info aux_info_error_9 = { 9, CONTEXT_SPECIFIC, CONSTRUCTED, 0, &k5_atype_error_9_untagged };

c_global const struct atype_info k5_atype_error_9 = { atype_tagged_thing, (sizeof(aux_type_error_9)), &aux_info_error_9 };

c_typedef krb5_error aux_type_error_10_untagged;

c_global static const struct offset_info aux_info_error_10_untagged = { (__builtin_offsetof(krb5_error, server) + 0 * ((sizeof((0 ? (aux_type_principal *)0 : &(((krb5_error *)0)->server)))))), &k5_atype_principal };

c_global const struct atype_info k5_atype_error_10_untagged = { atype_offset, (sizeof(aux_type_error_10_untagged)), &aux_info_error_10_untagged };

c_typedef aux_type_error_10_untagged aux_type_error_10;

c_global static const struct tagged_info aux_info_error_10 = { 10, CONTEXT_SPECIFIC, CONSTRUCTED, 0, &k5_atype_error_10_untagged };

c_global const struct atype_info k5_atype_error_10 = { atype_tagged_thing, (sizeof(aux_type_error_10)), &aux_info_error_10 };

c_typedef krb5_error aux_type_error_11_untagged;

c_global static const struct offset_info aux_info_error_11_untagged = { (__builtin_offsetof(krb5_error, text) + 0 * ((sizeof((0 ? (aux_type_opt_gstring_data *)0 : &(((krb5_error *)0)->text)))))), &k5_atype_opt_gstring_data };

c_global const struct atype_info k5_atype_error_11_untagged = { atype_offset, (sizeof(aux_type_error_11_untagged)), &aux_info_error_11_untagged };

c_typedef aux_type_error_11_untagged aux_type_error_11;

c_global static const struct tagged_info aux_info_error_11 = { 11, CONTEXT_SPECIFIC, CONSTRUCTED, 0, &k5_atype_error_11_untagged };

c_global const struct atype_info k5_atype_error_11 = { atype_tagged_thing, (sizeof(aux_type_error_11)), &aux_info_error_11 };

c_typedef krb5_error aux_type_error_12_untagged;

c_global static const struct offset_info aux_info_error_12_untagged = { (__builtin_offsetof(krb5_error, e_data) + 0 * ((sizeof((0 ? (aux_type_opt_ostring_data *)0 : &(((krb5_error *)0)->e_data)))))), &k5_atype_opt_ostring_data };

c_global const struct atype_info k5_atype_error_12_untagged = { atype_offset, (sizeof(aux_type_error_12_untagged)), &aux_info_error_12_untagged };

c_typedef aux_type_error_12_untagged aux_type_error_12;

c_global static const struct tagged_info aux_info_error_12 = { 12, CONTEXT_SPECIFIC, CONSTRUCTED, 0, &k5_atype_error_12_untagged };

c_global const struct atype_info k5_atype_error_12 = { atype_tagged_thing, (sizeof(aux_type_error_12)), &aux_info_error_12 };

c_global static const struct atype_info * error_fields[13] = {
  &k5_atype_error_0, &k5_atype_error_1, &k5_atype_error_2, &k5_atype_error_3, &k5_atype_error_4, &k5_atype_error_5, &k5_atype_error_6, &k5_atype_error_7,
  &k5_atype_error_8, &k5_atype_error_9, &k5_atype_error_10, &k5_atype_error_11, &k5_atype_error_12
};

c_typedef krb5_error aux_type_untagged_krb5_error;

c_global static const struct seq_info aux_seqinfo_untagged_krb5_error = { error_fields, (sizeof((error_fields))) / (sizeof((error_fields[0]))) };

c_global const struct atype_info k5_atype_untagged_krb5_error = { atype_sequence, (sizeof(krb5_error)), &aux_seqinfo_untagged_krb5_error };

c_typedef aux_type_untagged_krb5_error aux_type_krb5_error;

c_global static const struct tagged_info aux_info_krb5_error = { 30, APPLICATION, CONSTRUCTED, 0, &k5_atype_untagged_krb5_error };

c_global const struct atype_info k5_atype_krb5_error = { atype_tagged_thing, (sizeof(aux_type_krb5_error)), &aux_info_krb5_error };

c_typedef krb5_pa_enc_ts aux_type_pa_enc_ts_0_untagged;

c_global static const struct offset_info aux_info_pa_enc_ts_0_untagged = { (__builtin_offsetof(krb5_pa_enc_ts, patimestamp) + 0 * ((sizeof((0 ? (aux_type_kerberos_time *)0 : &(((krb5_pa_enc_ts *)0)->patimestamp)))))), &k5_atype_kerberos_time };

c_global const struct atype_info k5_atype_pa_enc_ts_0_untagged = { atype_offset, (sizeof(aux_type_pa_enc_ts_0_untagged)), &aux_info_pa_enc_ts_0_untagged };

c_typedef aux_type_pa_enc_ts_0_untagged aux_type_pa_enc_ts_0;

c_global static const struct tagged_info aux_info_pa_enc_ts_0 = { 0, CONTEXT_SPECIFIC, CONSTRUCTED, 0, &k5_atype_pa_enc_ts_0_untagged };

c_global const struct atype_info k5_atype_pa_enc_ts_0 = { atype_tagged_thing, (sizeof(aux_type_pa_enc_ts_0)), &aux_info_pa_enc_ts_0 };

c_typedef krb5_pa_enc_ts aux_type_pa_enc_ts_1_untagged;

c_global static const struct offset_info aux_info_pa_enc_ts_1_untagged = { (__builtin_offsetof(krb5_pa_enc_ts, pausec) + 0 * ((sizeof((0 ? (aux_type_opt_int32 *)0 : &(((krb5_pa_enc_ts *)0)->pausec)))))), &k5_atype_opt_int32 };

c_global const struct atype_info k5_atype_pa_enc_ts_1_untagged = { atype_offset, (sizeof(aux_type_pa_enc_ts_1_untagged)), &aux_info_pa_enc_ts_1_untagged };

c_typedef aux_type_pa_enc_ts_1_untagged aux_type_pa_enc_ts_1;

c_global static const struct tagged_info aux_info_pa_enc_ts_1 = { 1, CONTEXT_SPECIFIC, CONSTRUCTED, 0, &k5_atype_pa_enc_ts_1_untagged };

c_global const struct atype_info k5_atype_pa_enc_ts_1 = { atype_tagged_thing, (sizeof(aux_type_pa_enc_ts_1)), &aux_info_pa_enc_ts_1 };

c_global static const struct atype_info * pa_enc_ts_fields[2] = { &k5_atype_pa_enc_ts_0, &k5_atype_pa_enc_ts_1 };

c_typedef krb5_pa_enc_ts aux_type_pa_enc_ts;

c_global static const struct seq_info aux_seqinfo_pa_enc_ts = { pa_enc_ts_fields, (sizeof((pa_enc_ts_fields))) / (sizeof((pa_enc_ts_fields[0]))) };

c_global const struct atype_info k5_atype_pa_enc_ts = { atype_sequence, (sizeof(krb5_pa_enc_ts)), &aux_seqinfo_pa_enc_ts };

c_typedef struct krb5_setpw_req aux_type_setpw_0_untagged;

c_global static const struct offset_info aux_info_setpw_0_untagged = { (__builtin_offsetof(struct krb5_setpw_req, password) + 0 * ((sizeof((0 ? (aux_type_ostring_data *)0 : &(((struct krb5_setpw_req *)0)->password)))))), &k5_atype_ostring_data };

c_global const struct atype_info k5_atype_setpw_0_untagged = { atype_offset, (sizeof(aux_type_setpw_0_untagged)), &aux_info_setpw_0_untagged };

c_typedef aux_type_setpw_0_untagged aux_type_setpw_0;

c_global static const struct tagged_info aux_info_setpw_0 = { 0, CONTEXT_SPECIFIC, CONSTRUCTED, 0, &k5_atype_setpw_0_untagged };

c_global const struct atype_info k5_atype_setpw_0 = { atype_tagged_thing, (sizeof(aux_type_setpw_0)), &aux_info_setpw_0 };

c_typedef struct krb5_setpw_req aux_type_setpw_1_untagged;

c_global static const struct offset_info aux_info_setpw_1_untagged = { (__builtin_offsetof(struct krb5_setpw_req, target) + 0 * ((sizeof((0 ? (aux_type_principal *)0 : &(((struct krb5_setpw_req *)0)->target)))))), &k5_atype_principal };

c_global const struct atype_info k5_atype_setpw_1_untagged = { atype_offset, (sizeof(aux_type_setpw_1_untagged)), &aux_info_setpw_1_untagged };

c_typedef aux_type_setpw_1_untagged aux_type_setpw_1;

c_global static const struct tagged_info aux_info_setpw_1 = { 1, CONTEXT_SPECIFIC, CONSTRUCTED, 0, &k5_atype_setpw_1_untagged };

c_global const struct atype_info k5_atype_setpw_1 = { atype_tagged_thing, (sizeof(aux_type_setpw_1)), &aux_info_setpw_1 };

c_typedef struct krb5_setpw_req aux_type_setpw_2_untagged;

c_global static const struct offset_info aux_info_setpw_2_untagged = { (__builtin_offsetof(struct krb5_setpw_req, target) + 0 * ((sizeof((0 ? (aux_type_realm_of_principal *)0 : &(((struct krb5_setpw_req *)0)->target)))))), &k5_atype_realm_of_principal };

c_global const struct atype_info k5_atype_setpw_2_untagged = { atype_offset, (sizeof(aux_type_setpw_2_untagged)), &aux_info_setpw_2_untagged };

c_typedef aux_type_setpw_2_untagged aux_type_setpw_2;

c_global static const struct tagged_info aux_info_setpw_2 = { 2, CONTEXT_SPECIFIC, CONSTRUCTED, 0, &k5_atype_setpw_2_untagged };

c_global const struct atype_info k5_atype_setpw_2 = { atype_tagged_thing, (sizeof(aux_type_setpw_2)), &aux_info_setpw_2 };

c_global static const struct atype_info * setpw_req_fields[3] = { &k5_atype_setpw_0, &k5_atype_setpw_1, &k5_atype_setpw_2 };

c_typedef struct krb5_setpw_req aux_type_setpw_req;

c_global static const struct seq_info aux_seqinfo_setpw_req = { setpw_req_fields, (sizeof((setpw_req_fields))) / (sizeof((setpw_req_fields[0]))) };

c_global const struct atype_info k5_atype_setpw_req = { atype_sequence, (sizeof(struct krb5_setpw_req)), &aux_seqinfo_setpw_req };

c_typedef krb5_pa_for_user aux_type_pa_for_user_0_untagged;

c_global static const struct offset_info aux_info_pa_for_user_0_untagged = { (__builtin_offsetof(krb5_pa_for_user, user) + 0 * ((sizeof((0 ? (aux_type_principal *)0 : &(((krb5_pa_for_user *)0)->user)))))), &k5_atype_principal };

c_global const struct atype_info k5_atype_pa_for_user_0_untagged = { atype_offset, (sizeof(aux_type_pa_for_user_0_untagged)), &aux_info_pa_for_user_0_untagged };

c_typedef aux_type_pa_for_user_0_untagged aux_type_pa_for_user_0;

c_global static const struct tagged_info aux_info_pa_for_user_0 = { 0, CONTEXT_SPECIFIC, CONSTRUCTED, 0, &k5_atype_pa_for_user_0_untagged };

c_global const struct atype_info k5_atype_pa_for_user_0 = { atype_tagged_thing, (sizeof(aux_type_pa_for_user_0)), &aux_info_pa_for_user_0 };

c_typedef krb5_pa_for_user aux_type_pa_for_user_1_untagged;

c_global static const struct offset_info aux_info_pa_for_user_1_untagged = { (__builtin_offsetof(krb5_pa_for_user, user) + 0 * ((sizeof((0 ? (aux_type_realm_of_principal *)0 : &(((krb5_pa_for_user *)0)->user)))))), &k5_atype_realm_of_principal };

c_global const struct atype_info k5_atype_pa_for_user_1_untagged = { atype_offset, (sizeof(aux_type_pa_for_user_1_untagged)), &aux_info_pa_for_user_1_untagged };

c_typedef aux_type_pa_for_user_1_untagged aux_type_pa_for_user_1;

c_global static const struct tagged_info aux_info_pa_for_user_1 = { 1, CONTEXT_SPECIFIC, CONSTRUCTED, 0, &k5_atype_pa_for_user_1_untagged };

c_global const struct atype_info k5_atype_pa_for_user_1 = { atype_tagged_thing, (sizeof(aux_type_pa_for_user_1)), &aux_info_pa_for_user_1 };

c_typedef krb5_pa_for_user aux_type_pa_for_user_2_untagged;

c_global static const struct offset_info aux_info_pa_for_user_2_untagged = { (__builtin_offsetof(krb5_pa_for_user, cksum) + 0 * ((sizeof((0 ? (aux_type_checksum *)0 : &(((krb5_pa_for_user *)0)->cksum)))))), &k5_atype_checksum };

c_global const struct atype_info k5_atype_pa_for_user_2_untagged = { atype_offset, (sizeof(aux_type_pa_for_user_2_untagged)), &aux_info_pa_for_user_2_untagged };

c_typedef aux_type_pa_for_user_2_untagged aux_type_pa_for_user_2;

c_global static const struct tagged_info aux_info_pa_for_user_2 = { 2, CONTEXT_SPECIFIC, CONSTRUCTED, 0, &k5_atype_pa_for_user_2_untagged };

c_global const struct atype_info k5_atype_pa_for_user_2 = { atype_tagged_thing, (sizeof(aux_type_pa_for_user_2)), &aux_info_pa_for_user_2 };

c_typedef krb5_pa_for_user aux_type_pa_for_user_3_untagged;

c_global static const struct offset_info aux_info_pa_for_user_3_untagged = { (__builtin_offsetof(krb5_pa_for_user, auth_package) + 0 * ((sizeof((0 ? (aux_type_gstring_data *)0 : &(((krb5_pa_for_user *)0)->auth_package)))))), &k5_atype_gstring_data };

c_global const struct atype_info k5_atype_pa_for_user_3_untagged = { atype_offset, (sizeof(aux_type_pa_for_user_3_untagged)), &aux_info_pa_for_user_3_untagged };

c_typedef aux_type_pa_for_user_3_untagged aux_type_pa_for_user_3;

c_global static const struct tagged_info aux_info_pa_for_user_3 = { 3, CONTEXT_SPECIFIC, CONSTRUCTED, 0, &k5_atype_pa_for_user_3_untagged };

c_global const struct atype_info k5_atype_pa_for_user_3 = { atype_tagged_thing, (sizeof(aux_type_pa_for_user_3)), &aux_info_pa_for_user_3 };

c_global static const struct atype_info * pa_for_user_fields[4] = { &k5_atype_pa_for_user_0, &k5_atype_pa_for_user_1, &k5_atype_pa_for_user_2, &k5_atype_pa_for_user_3 };

c_typedef krb5_pa_for_user aux_type_pa_for_user;

c_global static const struct seq_info aux_seqinfo_pa_for_user = { pa_for_user_fields, (sizeof((pa_for_user_fields))) / (sizeof((pa_for_user_fields[0]))) };

c_global const struct atype_info k5_atype_pa_for_user = { atype_sequence, (sizeof(krb5_pa_for_user)), &aux_seqinfo_pa_for_user };

c_fn static int is_s4u_principal_present(const void * p) {
  krb5_const_principal val = *(krb5_const_principal *)p;
  return (val->length != 0);
}

c_typedef aux_type_principal aux_type_opt_s4u_principal;

c_global static const struct optional_info aux_info_opt_s4u_principal = { is_s4u_principal_present, ((void *)0), &k5_atype_principal };

c_global const struct atype_info k5_atype_opt_s4u_principal = { atype_optional, (sizeof(aux_type_opt_s4u_principal)), &aux_info_opt_s4u_principal };

c_typedef krb5_s4u_userid aux_type_s4u_userid_0_untagged;

c_global static const struct offset_info aux_info_s4u_userid_0_untagged = { (__builtin_offsetof(krb5_s4u_userid, nonce) + 0 * ((sizeof((0 ? (aux_type_int32 *)0 : &(((krb5_s4u_userid *)0)->nonce)))))), &k5_atype_int32 };

c_global const struct atype_info k5_atype_s4u_userid_0_untagged = { atype_offset, (sizeof(aux_type_s4u_userid_0_untagged)), &aux_info_s4u_userid_0_untagged };

c_typedef aux_type_s4u_userid_0_untagged aux_type_s4u_userid_0;

c_global static const struct tagged_info aux_info_s4u_userid_0 = { 0, CONTEXT_SPECIFIC, CONSTRUCTED, 0, &k5_atype_s4u_userid_0_untagged };

c_global const struct atype_info k5_atype_s4u_userid_0 = { atype_tagged_thing, (sizeof(aux_type_s4u_userid_0)), &aux_info_s4u_userid_0 };

c_typedef krb5_s4u_userid aux_type_s4u_userid_1_untagged;

c_global static const struct offset_info aux_info_s4u_userid_1_untagged = { (__builtin_offsetof(krb5_s4u_userid, user) + 0 * ((sizeof((0 ? (aux_type_opt_s4u_principal *)0 : &(((krb5_s4u_userid *)0)->user)))))), &k5_atype_opt_s4u_principal };

c_global const struct atype_info k5_atype_s4u_userid_1_untagged = { atype_offset, (sizeof(aux_type_s4u_userid_1_untagged)), &aux_info_s4u_userid_1_untagged };

c_typedef aux_type_s4u_userid_1_untagged aux_type_s4u_userid_1;

c_global static const struct tagged_info aux_info_s4u_userid_1 = { 1, CONTEXT_SPECIFIC, CONSTRUCTED, 0, &k5_atype_s4u_userid_1_untagged };

c_global const struct atype_info k5_atype_s4u_userid_1 = { atype_tagged_thing, (sizeof(aux_type_s4u_userid_1)), &aux_info_s4u_userid_1 };

c_typedef krb5_s4u_userid aux_type_s4u_userid_2_untagged;

c_global static const struct offset_info aux_info_s4u_userid_2_untagged = { (__builtin_offsetof(krb5_s4u_userid, user) + 0 * ((sizeof((0 ? (aux_type_realm_of_principal *)0 : &(((krb5_s4u_userid *)0)->user)))))), &k5_atype_realm_of_principal };

c_global const struct atype_info k5_atype_s4u_userid_2_untagged = { atype_offset, (sizeof(aux_type_s4u_userid_2_untagged)), &aux_info_s4u_userid_2_untagged };

c_typedef aux_type_s4u_userid_2_untagged aux_type_s4u_userid_2;

c_global static const struct tagged_info aux_info_s4u_userid_2 = { 2, CONTEXT_SPECIFIC, CONSTRUCTED, 0, &k5_atype_s4u_userid_2_untagged };

c_global const struct atype_info k5_atype_s4u_userid_2 = { atype_tagged_thing, (sizeof(aux_type_s4u_userid_2)), &aux_info_s4u_userid_2 };

c_typedef krb5_s4u_userid aux_type_s4u_userid_3_untagged;

c_global static const struct offset_info aux_info_s4u_userid_3_untagged = { (__builtin_offsetof(krb5_s4u_userid, subject_cert) + 0 * ((sizeof((0 ? (aux_type_opt_ostring_data *)0 : &(((krb5_s4u_userid *)0)->subject_cert)))))), &k5_atype_opt_ostring_data };

c_global const struct atype_info k5_atype_s4u_userid_3_untagged = { atype_offset, (sizeof(aux_type_s4u_userid_3_untagged)), &aux_info_s4u_userid_3_untagged };

c_typedef aux_type_s4u_userid_3_untagged aux_type_s4u_userid_3;

c_global static const struct tagged_info aux_info_s4u_userid_3 = { 3, CONTEXT_SPECIFIC, CONSTRUCTED, 0, &k5_atype_s4u_userid_3_untagged };

c_global const struct atype_info k5_atype_s4u_userid_3 = { atype_tagged_thing, (sizeof(aux_type_s4u_userid_3)), &aux_info_s4u_userid_3 };

c_typedef krb5_s4u_userid aux_type_s4u_userid_4_untagged;

c_global static const struct offset_info aux_info_s4u_userid_4_untagged = { (__builtin_offsetof(krb5_s4u_userid, options) + 0 * ((sizeof((0 ? (aux_type_opt_krb5_flags *)0 : &(((krb5_s4u_userid *)0)->options)))))), &k5_atype_opt_krb5_flags };

c_global const struct atype_info k5_atype_s4u_userid_4_untagged = { atype_offset, (sizeof(aux_type_s4u_userid_4_untagged)), &aux_info_s4u_userid_4_untagged };

c_typedef aux_type_s4u_userid_4_untagged aux_type_s4u_userid_4;

c_global static const struct tagged_info aux_info_s4u_userid_4 = { 4, CONTEXT_SPECIFIC, CONSTRUCTED, 0, &k5_atype_s4u_userid_4_untagged };

c_global const struct atype_info k5_atype_s4u_userid_4 = { atype_tagged_thing, (sizeof(aux_type_s4u_userid_4)), &aux_info_s4u_userid_4 };

c_global static const struct atype_info * s4u_userid_fields[5] = { &k5_atype_s4u_userid_0, &k5_atype_s4u_userid_1, &k5_atype_s4u_userid_2, &k5_atype_s4u_userid_3, &k5_atype_s4u_userid_4 };

c_typedef krb5_s4u_userid aux_type_s4u_userid;

c_global static const struct seq_info aux_seqinfo_s4u_userid = { s4u_userid_fields, (sizeof((s4u_userid_fields))) / (sizeof((s4u_userid_fields[0]))) };

c_global const struct atype_info k5_atype_s4u_userid = { atype_sequence, (sizeof(krb5_s4u_userid)), &aux_seqinfo_s4u_userid };

c_typedef krb5_pa_s4u_x509_user aux_type_pa_s4u_x509_user_0_untagged;

c_global static const struct offset_info aux_info_pa_s4u_x509_user_0_untagged = { (__builtin_offsetof(krb5_pa_s4u_x509_user, user_id) + 0 * ((sizeof((0 ? (aux_type_s4u_userid *)0 : &(((krb5_pa_s4u_x509_user *)0)->user_id)))))), &k5_atype_s4u_userid };

c_global const struct atype_info k5_atype_pa_s4u_x509_user_0_untagged = { atype_offset, (sizeof(aux_type_pa_s4u_x509_user_0_untagged)), &aux_info_pa_s4u_x509_user_0_untagged };

c_typedef aux_type_pa_s4u_x509_user_0_untagged aux_type_pa_s4u_x509_user_0;

c_global static const struct tagged_info aux_info_pa_s4u_x509_user_0 = { 0, CONTEXT_SPECIFIC, CONSTRUCTED, 0, &k5_atype_pa_s4u_x509_user_0_untagged };

c_global const struct atype_info k5_atype_pa_s4u_x509_user_0 = { atype_tagged_thing, (sizeof(aux_type_pa_s4u_x509_user_0)), &aux_info_pa_s4u_x509_user_0 };

c_typedef krb5_pa_s4u_x509_user aux_type_pa_s4u_x509_user_1_untagged;

c_global static const struct offset_info aux_info_pa_s4u_x509_user_1_untagged = { (__builtin_offsetof(krb5_pa_s4u_x509_user, cksum) + 0 * ((sizeof((0 ? (aux_type_checksum *)0 : &(((krb5_pa_s4u_x509_user *)0)->cksum)))))), &k5_atype_checksum };

c_global const struct atype_info k5_atype_pa_s4u_x509_user_1_untagged = { atype_offset, (sizeof(aux_type_pa_s4u_x509_user_1_untagged)), &aux_info_pa_s4u_x509_user_1_untagged };

c_typedef aux_type_pa_s4u_x509_user_1_untagged aux_type_pa_s4u_x509_user_1;

c_global static const struct tagged_info aux_info_pa_s4u_x509_user_1 = { 1, CONTEXT_SPECIFIC, CONSTRUCTED, 0, &k5_atype_pa_s4u_x509_user_1_untagged };

c_global const struct atype_info k5_atype_pa_s4u_x509_user_1 = { atype_tagged_thing, (sizeof(aux_type_pa_s4u_x509_user_1)), &aux_info_pa_s4u_x509_user_1 };

c_global static const struct atype_info * pa_s4u_x509_user_fields[2] = { &k5_atype_pa_s4u_x509_user_0, &k5_atype_pa_s4u_x509_user_1 };

c_typedef krb5_pa_s4u_x509_user aux_type_pa_s4u_x509_user;

c_global static const struct seq_info aux_seqinfo_pa_s4u_x509_user = { pa_s4u_x509_user_fields, (sizeof((pa_s4u_x509_user_fields))) / (sizeof((pa_s4u_x509_user_fields[0]))) };

c_global const struct atype_info k5_atype_pa_s4u_x509_user = { atype_sequence, (sizeof(krb5_pa_s4u_x509_user)), &aux_seqinfo_pa_s4u_x509_user };

c_typedef krb5_pa_pac_req aux_type_pa_pac_req_0_untagged;

c_global static const struct offset_info aux_info_pa_pac_req_0_untagged = { (__builtin_offsetof(krb5_pa_pac_req, include_pac) + 0 * ((sizeof((0 ? (aux_type_boolean *)0 : &(((krb5_pa_pac_req *)0)->include_pac)))))), &k5_atype_boolean };

c_global const struct atype_info k5_atype_pa_pac_req_0_untagged = { atype_offset, (sizeof(aux_type_pa_pac_req_0_untagged)), &aux_info_pa_pac_req_0_untagged };

c_typedef aux_type_pa_pac_req_0_untagged aux_type_pa_pac_req_0;

c_global static const struct tagged_info aux_info_pa_pac_req_0 = { 0, CONTEXT_SPECIFIC, CONSTRUCTED, 0, &k5_atype_pa_pac_req_0_untagged };

c_global const struct atype_info k5_atype_pa_pac_req_0 = { atype_tagged_thing, (sizeof(aux_type_pa_pac_req_0)), &aux_info_pa_pac_req_0 };

c_global static const struct atype_info * pa_pac_req_fields[1] = { &k5_atype_pa_pac_req_0 };

c_typedef krb5_pa_pac_req aux_type_pa_pac_req;

c_global static const struct seq_info aux_seqinfo_pa_pac_req = { pa_pac_req_fields, (sizeof((pa_pac_req_fields))) / (sizeof((pa_pac_req_fields[0]))) };

c_global const struct atype_info k5_atype_pa_pac_req = { atype_sequence, (sizeof(krb5_pa_pac_req)), &aux_seqinfo_pa_pac_req };

c_typedef krb5_etype_list aux_type_etype_list;

c_global const struct counted_info aux_info_etype_list = { (__builtin_offsetof(krb5_etype_list, etypes) + 0 * ((sizeof((0 ? (aux_ptrtype_cseqof_int32 *)0 : &(((krb5_etype_list *)0)->etypes)))))), (__builtin_offsetof(krb5_etype_list, length) + 0 * ((sizeof((0 ? (aux_counttype_cseqof_int32 *)0 : &(((krb5_etype_list *)0)->length)))))), 0, (sizeof((((krb5_etype_list *)0)->length))), &k5_cntype_cseqof_int32 };

c_global const struct atype_info k5_atype_etype_list = { atype_counted, (sizeof(krb5_etype_list)), &aux_info_etype_list };

c_typedef krb5_fast_armor aux_type_fast_armor_0_untagged;

c_global static const struct offset_info aux_info_fast_armor_0_untagged = { (__builtin_offsetof(krb5_fast_armor, armor_type) + 0 * ((sizeof((0 ? (aux_type_int32 *)0 : &(((krb5_fast_armor *)0)->armor_type)))))), &k5_atype_int32 };

c_global const struct atype_info k5_atype_fast_armor_0_untagged = { atype_offset, (sizeof(aux_type_fast_armor_0_untagged)), &aux_info_fast_armor_0_untagged };

c_typedef aux_type_fast_armor_0_untagged aux_type_fast_armor_0;

c_global static const struct tagged_info aux_info_fast_armor_0 = { 0, CONTEXT_SPECIFIC, CONSTRUCTED, 0, &k5_atype_fast_armor_0_untagged };

c_global const struct atype_info k5_atype_fast_armor_0 = { atype_tagged_thing, (sizeof(aux_type_fast_armor_0)), &aux_info_fast_armor_0 };

c_typedef krb5_fast_armor aux_type_fast_armor_1_untagged;

c_global static const struct offset_info aux_info_fast_armor_1_untagged = { (__builtin_offsetof(krb5_fast_armor, armor_value) + 0 * ((sizeof((0 ? (aux_type_ostring_data *)0 : &(((krb5_fast_armor *)0)->armor_value)))))), &k5_atype_ostring_data };

c_global const struct atype_info k5_atype_fast_armor_1_untagged = { atype_offset, (sizeof(aux_type_fast_armor_1_untagged)), &aux_info_fast_armor_1_untagged };

c_typedef aux_type_fast_armor_1_untagged aux_type_fast_armor_1;

c_global static const struct tagged_info aux_info_fast_armor_1 = { 1, CONTEXT_SPECIFIC, CONSTRUCTED, 0, &k5_atype_fast_armor_1_untagged };

c_global const struct atype_info k5_atype_fast_armor_1 = { atype_tagged_thing, (sizeof(aux_type_fast_armor_1)), &aux_info_fast_armor_1 };

c_global static const struct atype_info * fast_armor_fields[2] = { &k5_atype_fast_armor_0, &k5_atype_fast_armor_1 };

c_typedef krb5_fast_armor aux_type_fast_armor;

c_global static const struct seq_info aux_seqinfo_fast_armor = { fast_armor_fields, (sizeof((fast_armor_fields))) / (sizeof((fast_armor_fields[0]))) };

c_global const struct atype_info k5_atype_fast_armor = { atype_sequence, (sizeof(krb5_fast_armor)), &aux_seqinfo_fast_armor };

c_typedef aux_type_fast_armor * aux_type_ptr_fast_armor;

c_fn static void * aux_loadptr_ptr_fast_armor(const void * p) {
  return *(aux_type_ptr_fast_armor *)p;
}

c_fn static void aux_storeptr_ptr_fast_armor(void * ptr, void * val) {
  *(aux_type_ptr_fast_armor *)val = ptr;
}

c_global static const struct ptr_info aux_info_ptr_fast_armor = { aux_loadptr_ptr_fast_armor, aux_storeptr_ptr_fast_armor, &k5_atype_fast_armor };

c_global const struct atype_info k5_atype_ptr_fast_armor = { atype_ptr, (sizeof(aux_type_ptr_fast_armor)), &aux_info_ptr_fast_armor };

c_fn static int aux_present_opt_ptr_fast_armor(const void * p) {
  return *(aux_type_ptr_fast_armor *)p != 0;
}

c_typedef aux_type_ptr_fast_armor aux_type_opt_ptr_fast_armor;

c_global static const struct optional_info aux_info_opt_ptr_fast_armor = { aux_present_opt_ptr_fast_armor, ((void *)0), &k5_atype_ptr_fast_armor };

c_global const struct atype_info k5_atype_opt_ptr_fast_armor = { atype_optional, (sizeof(aux_type_opt_ptr_fast_armor)), &aux_info_opt_ptr_fast_armor };

c_typedef krb5_fast_armored_req aux_type_fast_armored_req_0_untagged;

c_global static const struct offset_info aux_info_fast_armored_req_0_untagged = { (__builtin_offsetof(krb5_fast_armored_req, armor) + 0 * ((sizeof((0 ? (aux_type_opt_ptr_fast_armor *)0 : &(((krb5_fast_armored_req *)0)->armor)))))), &k5_atype_opt_ptr_fast_armor };

c_global const struct atype_info k5_atype_fast_armored_req_0_untagged = { atype_offset, (sizeof(aux_type_fast_armored_req_0_untagged)), &aux_info_fast_armored_req_0_untagged };

c_typedef aux_type_fast_armored_req_0_untagged aux_type_fast_armored_req_0;

c_global static const struct tagged_info aux_info_fast_armored_req_0 = { 0, CONTEXT_SPECIFIC, CONSTRUCTED, 0, &k5_atype_fast_armored_req_0_untagged };

c_global const struct atype_info k5_atype_fast_armored_req_0 = { atype_tagged_thing, (sizeof(aux_type_fast_armored_req_0)), &aux_info_fast_armored_req_0 };

c_typedef krb5_fast_armored_req aux_type_fast_armored_req_1_untagged;

c_global static const struct offset_info aux_info_fast_armored_req_1_untagged = { (__builtin_offsetof(krb5_fast_armored_req, req_checksum) + 0 * ((sizeof((0 ? (aux_type_checksum *)0 : &(((krb5_fast_armored_req *)0)->req_checksum)))))), &k5_atype_checksum };

c_global const struct atype_info k5_atype_fast_armored_req_1_untagged = { atype_offset, (sizeof(aux_type_fast_armored_req_1_untagged)), &aux_info_fast_armored_req_1_untagged };

c_typedef aux_type_fast_armored_req_1_untagged aux_type_fast_armored_req_1;

c_global static const struct tagged_info aux_info_fast_armored_req_1 = { 1, CONTEXT_SPECIFIC, CONSTRUCTED, 0, &k5_atype_fast_armored_req_1_untagged };

c_global const struct atype_info k5_atype_fast_armored_req_1 = { atype_tagged_thing, (sizeof(aux_type_fast_armored_req_1)), &aux_info_fast_armored_req_1 };

c_typedef krb5_fast_armored_req aux_type_fast_armored_req_2_untagged;

c_global static const struct offset_info aux_info_fast_armored_req_2_untagged = { (__builtin_offsetof(krb5_fast_armored_req, enc_part) + 0 * ((sizeof((0 ? (aux_type_encrypted_data *)0 : &(((krb5_fast_armored_req *)0)->enc_part)))))), &k5_atype_encrypted_data };

c_global const struct atype_info k5_atype_fast_armored_req_2_untagged = { atype_offset, (sizeof(aux_type_fast_armored_req_2_untagged)), &aux_info_fast_armored_req_2_untagged };

c_typedef aux_type_fast_armored_req_2_untagged aux_type_fast_armored_req_2;

c_global static const struct tagged_info aux_info_fast_armored_req_2 = { 2, CONTEXT_SPECIFIC, CONSTRUCTED, 0, &k5_atype_fast_armored_req_2_untagged };

c_global const struct atype_info k5_atype_fast_armored_req_2 = { atype_tagged_thing, (sizeof(aux_type_fast_armored_req_2)), &aux_info_fast_armored_req_2 };

c_global static const struct atype_info * fast_armored_req_fields[3] = { &k5_atype_fast_armored_req_0, &k5_atype_fast_armored_req_1, &k5_atype_fast_armored_req_2 };

c_typedef krb5_fast_armored_req aux_type_fast_armored_req;

c_global static const struct seq_info aux_seqinfo_fast_armored_req = { fast_armored_req_fields, (sizeof((fast_armored_req_fields))) / (sizeof((fast_armored_req_fields[0]))) };

c_global const struct atype_info k5_atype_fast_armored_req = { atype_sequence, (sizeof(krb5_fast_armored_req)), &aux_seqinfo_fast_armored_req };

c_typedef aux_type_fast_armored_req aux_type_pa_fx_fast_request;

c_global static const struct tagged_info aux_info_pa_fx_fast_request = { 0, CONTEXT_SPECIFIC, CONSTRUCTED, 0, &k5_atype_fast_armored_req };

c_global const struct atype_info k5_atype_pa_fx_fast_request = { atype_tagged_thing, (sizeof(aux_type_pa_fx_fast_request)), &aux_info_pa_fx_fast_request };

c_typedef krb5_kdc_req aux_type_fast_req_padata;

c_global static const struct offset_info aux_info_fast_req_padata = { (__builtin_offsetof(krb5_kdc_req, padata) + 0 * ((sizeof((0 ? (aux_type_ptr_seqof_pa_data *)0 : &(((krb5_kdc_req *)0)->padata)))))), &k5_atype_ptr_seqof_pa_data };

c_global const struct atype_info k5_atype_fast_req_padata = { atype_offset, (sizeof(aux_type_fast_req_padata)), &aux_info_fast_req_padata };

c_typedef aux_type_fast_req_padata * aux_type_ptr_fast_req_padata;

c_fn static void * aux_loadptr_ptr_fast_req_padata(const void * p) {
  return *(aux_type_ptr_fast_req_padata *)p;
}

c_fn static void aux_storeptr_ptr_fast_req_padata(void * ptr, void * val) {
  *(aux_type_ptr_fast_req_padata *)val = ptr;
}

c_global static const struct ptr_info aux_info_ptr_fast_req_padata = { aux_loadptr_ptr_fast_req_padata, aux_storeptr_ptr_fast_req_padata, &k5_atype_fast_req_padata };

c_global const struct atype_info k5_atype_ptr_fast_req_padata = { atype_ptr, (sizeof(aux_type_ptr_fast_req_padata)), &aux_info_ptr_fast_req_padata };

c_typedef aux_type_kdc_req_body * aux_type_ptr_kdc_req_body;

c_fn static void * aux_loadptr_ptr_kdc_req_body(const void * p) {
  return *(aux_type_ptr_kdc_req_body *)p;
}

c_fn static void aux_storeptr_ptr_kdc_req_body(void * ptr, void * val) {
  *(aux_type_ptr_kdc_req_body *)val = ptr;
}

c_global static const struct ptr_info aux_info_ptr_kdc_req_body = { aux_loadptr_ptr_kdc_req_body, aux_storeptr_ptr_kdc_req_body, &k5_atype_kdc_req_body };

c_global const struct atype_info k5_atype_ptr_kdc_req_body = { atype_ptr, (sizeof(aux_type_ptr_kdc_req_body)), &aux_info_ptr_kdc_req_body };

c_typedef krb5_fast_req aux_type_fast_req_0_untagged;

c_global static const struct offset_info aux_info_fast_req_0_untagged = { (__builtin_offsetof(krb5_fast_req, fast_options) + 0 * ((sizeof((0 ? (aux_type_krb5_flags *)0 : &(((krb5_fast_req *)0)->fast_options)))))), &k5_atype_krb5_flags };

c_global const struct atype_info k5_atype_fast_req_0_untagged = { atype_offset, (sizeof(aux_type_fast_req_0_untagged)), &aux_info_fast_req_0_untagged };

c_typedef aux_type_fast_req_0_untagged aux_type_fast_req_0;

c_global static const struct tagged_info aux_info_fast_req_0 = { 0, CONTEXT_SPECIFIC, CONSTRUCTED, 0, &k5_atype_fast_req_0_untagged };

c_global const struct atype_info k5_atype_fast_req_0 = { atype_tagged_thing, (sizeof(aux_type_fast_req_0)), &aux_info_fast_req_0 };

c_typedef krb5_fast_req aux_type_fast_req_1_untagged;

c_global static const struct offset_info aux_info_fast_req_1_untagged = { (__builtin_offsetof(krb5_fast_req, req_body) + 0 * ((sizeof((0 ? (aux_type_ptr_fast_req_padata *)0 : &(((krb5_fast_req *)0)->req_body)))))), &k5_atype_ptr_fast_req_padata };

c_global const struct atype_info k5_atype_fast_req_1_untagged = { atype_offset, (sizeof(aux_type_fast_req_1_untagged)), &aux_info_fast_req_1_untagged };

c_typedef aux_type_fast_req_1_untagged aux_type_fast_req_1;

c_global static const struct tagged_info aux_info_fast_req_1 = { 1, CONTEXT_SPECIFIC, CONSTRUCTED, 0, &k5_atype_fast_req_1_untagged };

c_global const struct atype_info k5_atype_fast_req_1 = { atype_tagged_thing, (sizeof(aux_type_fast_req_1)), &aux_info_fast_req_1 };

c_typedef krb5_fast_req aux_type_fast_req_2_untagged;

c_global static const struct offset_info aux_info_fast_req_2_untagged = { (__builtin_offsetof(krb5_fast_req, req_body) + 0 * ((sizeof((0 ? (aux_type_ptr_kdc_req_body *)0 : &(((krb5_fast_req *)0)->req_body)))))), &k5_atype_ptr_kdc_req_body };

c_global const struct atype_info k5_atype_fast_req_2_untagged = { atype_offset, (sizeof(aux_type_fast_req_2_untagged)), &aux_info_fast_req_2_untagged };

c_typedef aux_type_fast_req_2_untagged aux_type_fast_req_2;

c_global static const struct tagged_info aux_info_fast_req_2 = { 2, CONTEXT_SPECIFIC, CONSTRUCTED, 0, &k5_atype_fast_req_2_untagged };

c_global const struct atype_info k5_atype_fast_req_2 = { atype_tagged_thing, (sizeof(aux_type_fast_req_2)), &aux_info_fast_req_2 };

c_global static const struct atype_info * fast_req_fields[3] = { &k5_atype_fast_req_0, &k5_atype_fast_req_1, &k5_atype_fast_req_2 };

c_typedef krb5_fast_req aux_type_fast_req;

c_global static const struct seq_info aux_seqinfo_fast_req = { fast_req_fields, (sizeof((fast_req_fields))) / (sizeof((fast_req_fields[0]))) };

c_global const struct atype_info k5_atype_fast_req = { atype_sequence, (sizeof(krb5_fast_req)), &aux_seqinfo_fast_req };

c_typedef krb5_fast_finished aux_type_fast_finished_0_untagged;

c_global static const struct offset_info aux_info_fast_finished_0_untagged = { (__builtin_offsetof(krb5_fast_finished, timestamp) + 0 * ((sizeof((0 ? (aux_type_kerberos_time *)0 : &(((krb5_fast_finished *)0)->timestamp)))))), &k5_atype_kerberos_time };

c_global const struct atype_info k5_atype_fast_finished_0_untagged = { atype_offset, (sizeof(aux_type_fast_finished_0_untagged)), &aux_info_fast_finished_0_untagged };

c_typedef aux_type_fast_finished_0_untagged aux_type_fast_finished_0;

c_global static const struct tagged_info aux_info_fast_finished_0 = { 0, CONTEXT_SPECIFIC, CONSTRUCTED, 0, &k5_atype_fast_finished_0_untagged };

c_global const struct atype_info k5_atype_fast_finished_0 = { atype_tagged_thing, (sizeof(aux_type_fast_finished_0)), &aux_info_fast_finished_0 };

c_typedef krb5_fast_finished aux_type_fast_finished_1_untagged;

c_global static const struct offset_info aux_info_fast_finished_1_untagged = { (__builtin_offsetof(krb5_fast_finished, usec) + 0 * ((sizeof((0 ? (aux_type_int32 *)0 : &(((krb5_fast_finished *)0)->usec)))))), &k5_atype_int32 };

c_global const struct atype_info k5_atype_fast_finished_1_untagged = { atype_offset, (sizeof(aux_type_fast_finished_1_untagged)), &aux_info_fast_finished_1_untagged };

c_typedef aux_type_fast_finished_1_untagged aux_type_fast_finished_1;

c_global static const struct tagged_info aux_info_fast_finished_1 = { 1, CONTEXT_SPECIFIC, CONSTRUCTED, 0, &k5_atype_fast_finished_1_untagged };

c_global const struct atype_info k5_atype_fast_finished_1 = { atype_tagged_thing, (sizeof(aux_type_fast_finished_1)), &aux_info_fast_finished_1 };

c_typedef krb5_fast_finished aux_type_fast_finished_2_untagged;

c_global static const struct offset_info aux_info_fast_finished_2_untagged = { (__builtin_offsetof(krb5_fast_finished, client) + 0 * ((sizeof((0 ? (aux_type_realm_of_principal *)0 : &(((krb5_fast_finished *)0)->client)))))), &k5_atype_realm_of_principal };

c_global const struct atype_info k5_atype_fast_finished_2_untagged = { atype_offset, (sizeof(aux_type_fast_finished_2_untagged)), &aux_info_fast_finished_2_untagged };

c_typedef aux_type_fast_finished_2_untagged aux_type_fast_finished_2;

c_global static const struct tagged_info aux_info_fast_finished_2 = { 2, CONTEXT_SPECIFIC, CONSTRUCTED, 0, &k5_atype_fast_finished_2_untagged };

c_global const struct atype_info k5_atype_fast_finished_2 = { atype_tagged_thing, (sizeof(aux_type_fast_finished_2)), &aux_info_fast_finished_2 };

c_typedef krb5_fast_finished aux_type_fast_finished_3_untagged;

c_global static const struct offset_info aux_info_fast_finished_3_untagged = { (__builtin_offsetof(krb5_fast_finished, client) + 0 * ((sizeof((0 ? (aux_type_principal *)0 : &(((krb5_fast_finished *)0)->client)))))), &k5_atype_principal };

c_global const struct atype_info k5_atype_fast_finished_3_untagged = { atype_offset, (sizeof(aux_type_fast_finished_3_untagged)), &aux_info_fast_finished_3_untagged };

c_typedef aux_type_fast_finished_3_untagged aux_type_fast_finished_3;

c_global static const struct tagged_info aux_info_fast_finished_3 = { 3, CONTEXT_SPECIFIC, CONSTRUCTED, 0, &k5_atype_fast_finished_3_untagged };

c_global const struct atype_info k5_atype_fast_finished_3 = { atype_tagged_thing, (sizeof(aux_type_fast_finished_3)), &aux_info_fast_finished_3 };

c_typedef krb5_fast_finished aux_type_fast_finished_4_untagged;

c_global static const struct offset_info aux_info_fast_finished_4_untagged = { (__builtin_offsetof(krb5_fast_finished, ticket_checksum) + 0 * ((sizeof((0 ? (aux_type_checksum *)0 : &(((krb5_fast_finished *)0)->ticket_checksum)))))), &k5_atype_checksum };

c_global const struct atype_info k5_atype_fast_finished_4_untagged = { atype_offset, (sizeof(aux_type_fast_finished_4_untagged)), &aux_info_fast_finished_4_untagged };

c_typedef aux_type_fast_finished_4_untagged aux_type_fast_finished_4;

c_global static const struct tagged_info aux_info_fast_finished_4 = { 4, CONTEXT_SPECIFIC, CONSTRUCTED, 0, &k5_atype_fast_finished_4_untagged };

c_global const struct atype_info k5_atype_fast_finished_4 = { atype_tagged_thing, (sizeof(aux_type_fast_finished_4)), &aux_info_fast_finished_4 };

c_global static const struct atype_info * fast_finished_fields[5] = { &k5_atype_fast_finished_0, &k5_atype_fast_finished_1, &k5_atype_fast_finished_2, &k5_atype_fast_finished_3, &k5_atype_fast_finished_4 };

c_typedef krb5_fast_finished aux_type_fast_finished;

c_global static const struct seq_info aux_seqinfo_fast_finished = { fast_finished_fields, (sizeof((fast_finished_fields))) / (sizeof((fast_finished_fields[0]))) };

c_global const struct atype_info k5_atype_fast_finished = { atype_sequence, (sizeof(krb5_fast_finished)), &aux_seqinfo_fast_finished };

c_typedef aux_type_fast_finished * aux_type_ptr_fast_finished;

c_fn static void * aux_loadptr_ptr_fast_finished(const void * p) {
  return *(aux_type_ptr_fast_finished *)p;
}

c_fn static void aux_storeptr_ptr_fast_finished(void * ptr, void * val) {
  *(aux_type_ptr_fast_finished *)val = ptr;
}

c_global static const struct ptr_info aux_info_ptr_fast_finished = { aux_loadptr_ptr_fast_finished, aux_storeptr_ptr_fast_finished, &k5_atype_fast_finished };

c_global const struct atype_info k5_atype_ptr_fast_finished = { atype_ptr, (sizeof(aux_type_ptr_fast_finished)), &aux_info_ptr_fast_finished };

c_fn static int aux_present_opt_ptr_fast_finished(const void * p) {
  return *(aux_type_ptr_fast_finished *)p != 0;
}

c_typedef aux_type_ptr_fast_finished aux_type_opt_ptr_fast_finished;

c_global static const struct optional_info aux_info_opt_ptr_fast_finished = { aux_present_opt_ptr_fast_finished, ((void *)0), &k5_atype_ptr_fast_finished };

c_global const struct atype_info k5_atype_opt_ptr_fast_finished = { atype_optional, (sizeof(aux_type_opt_ptr_fast_finished)), &aux_info_opt_ptr_fast_finished };

c_typedef krb5_fast_response aux_type_fast_response_0_untagged;

c_global static const struct offset_info aux_info_fast_response_0_untagged = { (__builtin_offsetof(krb5_fast_response, padata) + 0 * ((sizeof((0 ? (aux_type_ptr_seqof_pa_data *)0 : &(((krb5_fast_response *)0)->padata)))))), &k5_atype_ptr_seqof_pa_data };

c_global const struct atype_info k5_atype_fast_response_0_untagged = { atype_offset, (sizeof(aux_type_fast_response_0_untagged)), &aux_info_fast_response_0_untagged };

c_typedef aux_type_fast_response_0_untagged aux_type_fast_response_0;

c_global static const struct tagged_info aux_info_fast_response_0 = { 0, CONTEXT_SPECIFIC, CONSTRUCTED, 0, &k5_atype_fast_response_0_untagged };

c_global const struct atype_info k5_atype_fast_response_0 = { atype_tagged_thing, (sizeof(aux_type_fast_response_0)), &aux_info_fast_response_0 };

c_typedef krb5_fast_response aux_type_fast_response_1_untagged;

c_global static const struct offset_info aux_info_fast_response_1_untagged = { (__builtin_offsetof(krb5_fast_response, strengthen_key) + 0 * ((sizeof((0 ? (aux_type_opt_ptr_encryption_key *)0 : &(((krb5_fast_response *)0)->strengthen_key)))))), &k5_atype_opt_ptr_encryption_key };

c_global const struct atype_info k5_atype_fast_response_1_untagged = { atype_offset, (sizeof(aux_type_fast_response_1_untagged)), &aux_info_fast_response_1_untagged };

c_typedef aux_type_fast_response_1_untagged aux_type_fast_response_1;

c_global static const struct tagged_info aux_info_fast_response_1 = { 1, CONTEXT_SPECIFIC, CONSTRUCTED, 0, &k5_atype_fast_response_1_untagged };

c_global const struct atype_info k5_atype_fast_response_1 = { atype_tagged_thing, (sizeof(aux_type_fast_response_1)), &aux_info_fast_response_1 };

c_typedef krb5_fast_response aux_type_fast_response_2_untagged;

c_global static const struct offset_info aux_info_fast_response_2_untagged = { (__builtin_offsetof(krb5_fast_response, finished) + 0 * ((sizeof((0 ? (aux_type_opt_ptr_fast_finished *)0 : &(((krb5_fast_response *)0)->finished)))))), &k5_atype_opt_ptr_fast_finished };

c_global const struct atype_info k5_atype_fast_response_2_untagged = { atype_offset, (sizeof(aux_type_fast_response_2_untagged)), &aux_info_fast_response_2_untagged };

c_typedef aux_type_fast_response_2_untagged aux_type_fast_response_2;

c_global static const struct tagged_info aux_info_fast_response_2 = { 2, CONTEXT_SPECIFIC, CONSTRUCTED, 0, &k5_atype_fast_response_2_untagged };

c_global const struct atype_info k5_atype_fast_response_2 = { atype_tagged_thing, (sizeof(aux_type_fast_response_2)), &aux_info_fast_response_2 };

c_typedef krb5_fast_response aux_type_fast_response_3_untagged;

c_global static const struct offset_info aux_info_fast_response_3_untagged = { (__builtin_offsetof(krb5_fast_response, nonce) + 0 * ((sizeof((0 ? (aux_type_int32 *)0 : &(((krb5_fast_response *)0)->nonce)))))), &k5_atype_int32 };

c_global const struct atype_info k5_atype_fast_response_3_untagged = { atype_offset, (sizeof(aux_type_fast_response_3_untagged)), &aux_info_fast_response_3_untagged };

c_typedef aux_type_fast_response_3_untagged aux_type_fast_response_3;

c_global static const struct tagged_info aux_info_fast_response_3 = { 3, CONTEXT_SPECIFIC, CONSTRUCTED, 0, &k5_atype_fast_response_3_untagged };

c_global const struct atype_info k5_atype_fast_response_3 = { atype_tagged_thing, (sizeof(aux_type_fast_response_3)), &aux_info_fast_response_3 };

c_global static const struct atype_info * fast_response_fields[4] = { &k5_atype_fast_response_0, &k5_atype_fast_response_1, &k5_atype_fast_response_2, &k5_atype_fast_response_3 };

c_typedef krb5_fast_response aux_type_fast_response;

c_global static const struct seq_info aux_seqinfo_fast_response = { fast_response_fields, (sizeof((fast_response_fields))) / (sizeof((fast_response_fields[0]))) };

c_global const struct atype_info k5_atype_fast_response = { atype_sequence, (sizeof(krb5_fast_response)), &aux_seqinfo_fast_response };

c_typedef aux_type_encrypted_data aux_type_fast_rep_0;

c_global static const struct tagged_info aux_info_fast_rep_0 = { 0, CONTEXT_SPECIFIC, CONSTRUCTED, 0, &k5_atype_encrypted_data };

c_global const struct atype_info k5_atype_fast_rep_0 = { atype_tagged_thing, (sizeof(aux_type_fast_rep_0)), &aux_info_fast_rep_0 };

c_global static const struct atype_info * fast_rep_fields[1] = { &k5_atype_fast_rep_0 };

c_typedef krb5_enc_data aux_type_fast_rep;

c_global static const struct seq_info aux_seqinfo_fast_rep = { fast_rep_fields, (sizeof((fast_rep_fields))) / (sizeof((fast_rep_fields[0]))) };

c_global const struct atype_info k5_atype_fast_rep = { atype_sequence, (sizeof(krb5_enc_data)), &aux_seqinfo_fast_rep };

c_typedef aux_type_fast_rep aux_type_pa_fx_fast_reply;

c_global static const struct tagged_info aux_info_pa_fx_fast_reply = { 0, CONTEXT_SPECIFIC, CONSTRUCTED, 0, &k5_atype_fast_rep };

c_global const struct atype_info k5_atype_pa_fx_fast_reply = { atype_tagged_thing, (sizeof(aux_type_pa_fx_fast_reply)), &aux_info_pa_fx_fast_reply };

c_typedef krb5_ad_kdcissued aux_type_ad_kdcissued_0_untagged;

c_global static const struct offset_info aux_info_ad_kdcissued_0_untagged = { (__builtin_offsetof(krb5_ad_kdcissued, ad_checksum) + 0 * ((sizeof((0 ? (aux_type_checksum *)0 : &(((krb5_ad_kdcissued *)0)->ad_checksum)))))), &k5_atype_checksum };

c_global const struct atype_info k5_atype_ad_kdcissued_0_untagged = { atype_offset, (sizeof(aux_type_ad_kdcissued_0_untagged)), &aux_info_ad_kdcissued_0_untagged };

c_typedef aux_type_ad_kdcissued_0_untagged aux_type_ad_kdcissued_0;

c_global static const struct tagged_info aux_info_ad_kdcissued_0 = { 0, CONTEXT_SPECIFIC, CONSTRUCTED, 0, &k5_atype_ad_kdcissued_0_untagged };

c_global const struct atype_info k5_atype_ad_kdcissued_0 = { atype_tagged_thing, (sizeof(aux_type_ad_kdcissued_0)), &aux_info_ad_kdcissued_0 };

c_typedef krb5_ad_kdcissued aux_type_ad_kdcissued_1_untagged;

c_global static const struct offset_info aux_info_ad_kdcissued_1_untagged = { (__builtin_offsetof(krb5_ad_kdcissued, i_principal) + 0 * ((sizeof((0 ? (aux_type_opt_realm_of_principal *)0 : &(((krb5_ad_kdcissued *)0)->i_principal)))))), &k5_atype_opt_realm_of_principal };

c_global const struct atype_info k5_atype_ad_kdcissued_1_untagged = { atype_offset, (sizeof(aux_type_ad_kdcissued_1_untagged)), &aux_info_ad_kdcissued_1_untagged };

c_typedef aux_type_ad_kdcissued_1_untagged aux_type_ad_kdcissued_1;

c_global static const struct tagged_info aux_info_ad_kdcissued_1 = { 1, CONTEXT_SPECIFIC, CONSTRUCTED, 0, &k5_atype_ad_kdcissued_1_untagged };

c_global const struct atype_info k5_atype_ad_kdcissued_1 = { atype_tagged_thing, (sizeof(aux_type_ad_kdcissued_1)), &aux_info_ad_kdcissued_1 };

c_typedef krb5_ad_kdcissued aux_type_ad_kdcissued_2_untagged;

c_global static const struct offset_info aux_info_ad_kdcissued_2_untagged = { (__builtin_offsetof(krb5_ad_kdcissued, i_principal) + 0 * ((sizeof((0 ? (aux_type_opt_principal *)0 : &(((krb5_ad_kdcissued *)0)->i_principal)))))), &k5_atype_opt_principal };

c_global const struct atype_info k5_atype_ad_kdcissued_2_untagged = { atype_offset, (sizeof(aux_type_ad_kdcissued_2_untagged)), &aux_info_ad_kdcissued_2_untagged };

c_typedef aux_type_ad_kdcissued_2_untagged aux_type_ad_kdcissued_2;

c_global static const struct tagged_info aux_info_ad_kdcissued_2 = { 2, CONTEXT_SPECIFIC, CONSTRUCTED, 0, &k5_atype_ad_kdcissued_2_untagged };

c_global const struct atype_info k5_atype_ad_kdcissued_2 = { atype_tagged_thing, (sizeof(aux_type_ad_kdcissued_2)), &aux_info_ad_kdcissued_2 };

c_typedef krb5_ad_kdcissued aux_type_ad_kdcissued_3_untagged;

c_global static const struct offset_info aux_info_ad_kdcissued_3_untagged = { (__builtin_offsetof(krb5_ad_kdcissued, elements) + 0 * ((sizeof((0 ? (aux_type_auth_data_ptr *)0 : &(((krb5_ad_kdcissued *)0)->elements)))))), &k5_atype_auth_data_ptr };

c_global const struct atype_info k5_atype_ad_kdcissued_3_untagged = { atype_offset, (sizeof(aux_type_ad_kdcissued_3_untagged)), &aux_info_ad_kdcissued_3_untagged };

c_typedef aux_type_ad_kdcissued_3_untagged aux_type_ad_kdcissued_3;

c_global static const struct tagged_info aux_info_ad_kdcissued_3 = { 3, CONTEXT_SPECIFIC, CONSTRUCTED, 0, &k5_atype_ad_kdcissued_3_untagged };

c_global const struct atype_info k5_atype_ad_kdcissued_3 = { atype_tagged_thing, (sizeof(aux_type_ad_kdcissued_3)), &aux_info_ad_kdcissued_3 };

c_global static const struct atype_info * ad_kdcissued_fields[4] = { &k5_atype_ad_kdcissued_0, &k5_atype_ad_kdcissued_1, &k5_atype_ad_kdcissued_2, &k5_atype_ad_kdcissued_3 };

c_typedef krb5_ad_kdcissued aux_type_ad_kdc_issued;

c_global static const struct seq_info aux_seqinfo_ad_kdc_issued = { ad_kdcissued_fields, (sizeof((ad_kdcissued_fields))) / (sizeof((ad_kdcissued_fields[0]))) };

c_global const struct atype_info k5_atype_ad_kdc_issued = { atype_sequence, (sizeof(krb5_ad_kdcissued)), &aux_seqinfo_ad_kdc_issued };

c_typedef aux_type_principal_data aux_type_princ_plus_realm_0;

c_global static const struct tagged_info aux_info_princ_plus_realm_0 = { 0, CONTEXT_SPECIFIC, CONSTRUCTED, 0, &k5_atype_principal_data };

c_global const struct atype_info k5_atype_princ_plus_realm_0 = { atype_tagged_thing, (sizeof(aux_type_princ_plus_realm_0)), &aux_info_princ_plus_realm_0 };

c_typedef aux_type_realm_of_principal_data aux_type_princ_plus_realm_1;

c_global static const struct tagged_info aux_info_princ_plus_realm_1 = { 1, CONTEXT_SPECIFIC, CONSTRUCTED, 0, &k5_atype_realm_of_principal_data };

c_global const struct atype_info k5_atype_princ_plus_realm_1 = { atype_tagged_thing, (sizeof(aux_type_princ_plus_realm_1)), &aux_info_princ_plus_realm_1 };

c_global static const struct atype_info * princ_plus_realm_fields[2] = { &k5_atype_princ_plus_realm_0, &k5_atype_princ_plus_realm_1 };

c_typedef krb5_principal_data aux_type_princ_plus_realm_data;

c_global static const struct seq_info aux_seqinfo_princ_plus_realm_data = { princ_plus_realm_fields, (sizeof((princ_plus_realm_fields))) / (sizeof((princ_plus_realm_fields[0]))) };

c_global const struct atype_info k5_atype_princ_plus_realm_data = { atype_sequence, (sizeof(krb5_principal_data)), &aux_seqinfo_princ_plus_realm_data };

c_typedef aux_type_princ_plus_realm_data * aux_type_princ_plus_realm;

c_fn static void * aux_loadptr_princ_plus_realm(const void * p) {
  return *(aux_type_princ_plus_realm *)p;
}

c_fn static void aux_storeptr_princ_plus_realm(void * ptr, void * val) {
  *(aux_type_princ_plus_realm *)val = ptr;
}

c_global static const struct ptr_info aux_info_princ_plus_realm = { aux_loadptr_princ_plus_realm, aux_storeptr_princ_plus_realm, &k5_atype_princ_plus_realm_data };

c_global const struct atype_info k5_atype_princ_plus_realm = { atype_ptr, (sizeof(aux_type_princ_plus_realm)), &aux_info_princ_plus_realm };

c_typedef aux_type_princ_plus_realm aux_type_seqof_princ_plus_realm;

c_global const struct atype_info k5_atype_seqof_princ_plus_realm = { atype_nullterm_sequence_of, (sizeof(aux_type_seqof_princ_plus_realm)), &k5_atype_princ_plus_realm };

c_typedef aux_type_seqof_princ_plus_realm * aux_type_ptr_seqof_princ_plus_realm;

c_fn static void * aux_loadptr_ptr_seqof_princ_plus_realm(const void * p) {
  return *(aux_type_ptr_seqof_princ_plus_realm *)p;
}

c_fn static void aux_storeptr_ptr_seqof_princ_plus_realm(void * ptr, void * val) {
  *(aux_type_ptr_seqof_princ_plus_realm *)val = ptr;
}

c_global static const struct ptr_info aux_info_ptr_seqof_princ_plus_realm = { aux_loadptr_ptr_seqof_princ_plus_realm, aux_storeptr_ptr_seqof_princ_plus_realm, &k5_atype_seqof_princ_plus_realm };

c_global const struct atype_info k5_atype_ptr_seqof_princ_plus_realm = { atype_ptr, (sizeof(aux_type_ptr_seqof_princ_plus_realm)), &aux_info_ptr_seqof_princ_plus_realm };

c_fn static int aux_present_opt_ptr_seqof_princ_plus_realm(const void * p) {
  const aux_type_ptr_seqof_princ_plus_realm * val = p;
  return (*val != ((void *)0) && **val != ((void *)0));
}

c_typedef aux_type_ptr_seqof_princ_plus_realm aux_type_opt_ptr_seqof_princ_plus_realm;

c_global static const struct optional_info aux_info_opt_ptr_seqof_princ_plus_realm = { aux_present_opt_ptr_seqof_princ_plus_realm, ((void *)0), &k5_atype_ptr_seqof_princ_plus_realm };

c_global const struct atype_info k5_atype_opt_ptr_seqof_princ_plus_realm = { atype_optional, (sizeof(aux_type_opt_ptr_seqof_princ_plus_realm)), &aux_info_opt_ptr_seqof_princ_plus_realm };

c_typedef krb5_iakerb_header aux_type_iakerb_header_1_untagged;

c_global static const struct offset_info aux_info_iakerb_header_1_untagged = { (__builtin_offsetof(krb5_iakerb_header, target_realm) + 0 * ((sizeof((0 ? (aux_type_utf8_data *)0 : &(((krb5_iakerb_header *)0)->target_realm)))))), &k5_atype_utf8_data };

c_global const struct atype_info k5_atype_iakerb_header_1_untagged = { atype_offset, (sizeof(aux_type_iakerb_header_1_untagged)), &aux_info_iakerb_header_1_untagged };

c_typedef aux_type_iakerb_header_1_untagged aux_type_iakerb_header_1;

c_global static const struct tagged_info aux_info_iakerb_header_1 = { 1, CONTEXT_SPECIFIC, CONSTRUCTED, 0, &k5_atype_iakerb_header_1_untagged };

c_global const struct atype_info k5_atype_iakerb_header_1 = { atype_tagged_thing, (sizeof(aux_type_iakerb_header_1)), &aux_info_iakerb_header_1 };

c_typedef krb5_iakerb_header aux_type_iakerb_header_2_untagged;

c_global static const struct offset_info aux_info_iakerb_header_2_untagged = { (__builtin_offsetof(krb5_iakerb_header, cookie) + 0 * ((sizeof((0 ? (aux_type_opt_ostring_data_ptr *)0 : &(((krb5_iakerb_header *)0)->cookie)))))), &k5_atype_opt_ostring_data_ptr };

c_global const struct atype_info k5_atype_iakerb_header_2_untagged = { atype_offset, (sizeof(aux_type_iakerb_header_2_untagged)), &aux_info_iakerb_header_2_untagged };

c_typedef aux_type_iakerb_header_2_untagged aux_type_iakerb_header_2;

c_global static const struct tagged_info aux_info_iakerb_header_2 = { 2, CONTEXT_SPECIFIC, CONSTRUCTED, 0, &k5_atype_iakerb_header_2_untagged };

c_global const struct atype_info k5_atype_iakerb_header_2 = { atype_tagged_thing, (sizeof(aux_type_iakerb_header_2)), &aux_info_iakerb_header_2 };

c_global static const struct atype_info * iakerb_header_fields[2] = { &k5_atype_iakerb_header_1, &k5_atype_iakerb_header_2 };

c_typedef krb5_iakerb_header aux_type_iakerb_header;

c_global static const struct seq_info aux_seqinfo_iakerb_header = { iakerb_header_fields, (sizeof((iakerb_header_fields))) / (sizeof((iakerb_header_fields[0]))) };

c_global const struct atype_info k5_atype_iakerb_header = { atype_sequence, (sizeof(krb5_iakerb_header)), &aux_seqinfo_iakerb_header };

c_typedef krb5_iakerb_finished aux_type_iakerb_finished_0_untagged;

c_global static const struct offset_info aux_info_iakerb_finished_0_untagged = { (__builtin_offsetof(krb5_iakerb_finished, checksum) + 0 * ((sizeof((0 ? (aux_type_checksum *)0 : &(((krb5_iakerb_finished *)0)->checksum)))))), &k5_atype_checksum };

c_global const struct atype_info k5_atype_iakerb_finished_0_untagged = { atype_offset, (sizeof(aux_type_iakerb_finished_0_untagged)), &aux_info_iakerb_finished_0_untagged };

c_typedef aux_type_iakerb_finished_0_untagged aux_type_iakerb_finished_0;

c_global static const struct tagged_info aux_info_iakerb_finished_0 = { 1, CONTEXT_SPECIFIC, CONSTRUCTED, 0, &k5_atype_iakerb_finished_0_untagged };

c_global const struct atype_info k5_atype_iakerb_finished_0 = { atype_tagged_thing, (sizeof(aux_type_iakerb_finished_0)), &aux_info_iakerb_finished_0 };

c_global static const struct atype_info * iakerb_finished_fields[1] = { &k5_atype_iakerb_finished_0 };

c_typedef krb5_iakerb_finished aux_type_iakerb_finished;

c_global static const struct seq_info aux_seqinfo_iakerb_finished = { iakerb_finished_fields, (sizeof((iakerb_finished_fields))) / (sizeof((iakerb_finished_fields[0]))) };

c_global const struct atype_info k5_atype_iakerb_finished = { atype_sequence, (sizeof(krb5_iakerb_finished)), &aux_seqinfo_iakerb_finished };

c_fn krb5_error_code encode_krb5_authenticator(const aux_type_authenticator * rep, krb5_data * * code_out) {
  return k5_asn1_full_encode(rep, &k5_atype_authenticator, code_out);
}

c_global extern int dummy;

c_fn krb5_error_code decode_krb5_authenticator(const krb5_data * code, aux_type_authenticator * * rep_out) {
  krb5_error_code ret;
  void * rep;
  *rep_out = ((void *)0);
  ret = k5_asn1_full_decode(code, &k5_atype_authenticator, &rep);
  if (ret)
    return ret;
  *rep_out = rep;
  return 0;
}

c_global extern int dummy;

c_fn krb5_error_code encode_krb5_ticket(const aux_type_ticket * rep, krb5_data * * code_out) {
  return k5_asn1_full_encode(rep, &k5_atype_ticket, code_out);
}

c_global extern int dummy;

c_fn krb5_error_code decode_krb5_ticket(const krb5_data * code, aux_type_ticket * * rep_out) {
  krb5_error_code ret;
  void * rep;
  *rep_out = ((void *)0);
  ret = k5_asn1_full_decode(code, &k5_atype_ticket, &rep);
  if (ret)
    return ret;
  *rep_out = rep;
  return 0;
}

c_global extern int dummy;

c_fn krb5_error_code encode_krb5_encryption_key(const aux_type_encryption_key * rep, krb5_data * * code_out) {
  return k5_asn1_full_encode(rep, &k5_atype_encryption_key, code_out);
}

c_global extern int dummy;

c_fn krb5_error_code decode_krb5_encryption_key(const krb5_data * code, aux_type_encryption_key * * rep_out) {
  krb5_error_code ret;
  void * rep;
  *rep_out = ((void *)0);
  ret = k5_asn1_full_decode(code, &k5_atype_encryption_key, &rep);
  if (ret)
    return ret;
  *rep_out = rep;
  return 0;
}

c_global extern int dummy;

c_fn krb5_error_code encode_krb5_enc_tkt_part(const aux_type_enc_tkt_part * rep, krb5_data * * code_out) {
  return k5_asn1_full_encode(rep, &k5_atype_enc_tkt_part, code_out);
}

c_global extern int dummy;

c_fn krb5_error_code decode_krb5_enc_tkt_part(const krb5_data * code, aux_type_enc_tkt_part * * rep_out) {
  krb5_error_code ret;
  void * rep;
  *rep_out = ((void *)0);
  ret = k5_asn1_full_decode(code, &k5_atype_enc_tkt_part, &rep);
  if (ret)
    return ret;
  *rep_out = rep;
  return 0;
}

c_global extern int dummy;

c_fn krb5_error_code krb5_decode_ticket(const krb5_data * code, krb5_ticket * * repptr) {
  return decode_krb5_ticket(code, repptr);
}

c_fn krb5_error_code encode_krb5_enc_kdc_rep_part(const aux_type_enc_tgs_rep_part * rep, krb5_data * * code_out) {
  return k5_asn1_full_encode(rep, &k5_atype_enc_tgs_rep_part, code_out);
}

c_global extern int dummy;

c_fn krb5_error_code decode_krb5_enc_kdc_rep_part(const krb5_data * code, krb5_enc_kdc_rep_part * * rep_out) {
  krb5_error_code ret;
  krb5_enc_kdc_rep_part * rep;
  void * rep_ptr;
  krb5_msgtype msg_type = ((krb5_msgtype)13);
  *rep_out = ((void *)0);
  ret = k5_asn1_full_decode(code, &k5_atype_enc_tgs_rep_part, &rep_ptr);
  if (ret == (1859794438L)) {
    msg_type = ((krb5_msgtype)11);
    ret = k5_asn1_full_decode(code, &k5_atype_enc_as_rep_part, &rep_ptr);
  }
  if (ret)
    return ret;
  rep = rep_ptr;
  rep->msg_type = msg_type;
  *rep_out = rep;
  return 0;
}

c_fn krb5_error_code encode_krb5_as_rep(const aux_type_as_rep * rep, krb5_data * * code_out) {
  return k5_asn1_full_encode(rep, &k5_atype_as_rep, code_out);
}

c_global extern int dummy;

c_fn krb5_error_code decode_krb5_as_rep(const krb5_data * code, aux_type_as_rep * * rep_out) {
  krb5_error_code ret;
  void * rep;
  *rep_out = ((void *)0);
  ret = k5_asn1_full_decode(code, &k5_atype_as_rep, &rep);
  if (ret)
    return ret;
  *rep_out = rep;
  return 0;
}

c_global extern int dummy;

c_fn krb5_error_code encode_krb5_tgs_rep(const aux_type_tgs_rep * rep, krb5_data * * code_out) {
  return k5_asn1_full_encode(rep, &k5_atype_tgs_rep, code_out);
}

c_global extern int dummy;

c_fn krb5_error_code decode_krb5_tgs_rep(const krb5_data * code, aux_type_tgs_rep * * rep_out) {
  krb5_error_code ret;
  void * rep;
  *rep_out = ((void *)0);
  ret = k5_asn1_full_decode(code, &k5_atype_tgs_rep, &rep);
  if (ret)
    return ret;
  *rep_out = rep;
  return 0;
}

c_global extern int dummy;

c_fn krb5_error_code encode_krb5_ap_req(const aux_type_ap_req * rep, krb5_data * * code_out) {
  return k5_asn1_full_encode(rep, &k5_atype_ap_req, code_out);
}

c_global extern int dummy;

c_fn krb5_error_code decode_krb5_ap_req(const krb5_data * code, aux_type_ap_req * * rep_out) {
  krb5_error_code ret;
  void * rep;
  *rep_out = ((void *)0);
  ret = k5_asn1_full_decode(code, &k5_atype_ap_req, &rep);
  if (ret)
    return ret;
  *rep_out = rep;
  return 0;
}

c_global extern int dummy;

c_fn krb5_error_code encode_krb5_ap_rep(const aux_type_ap_rep * rep, krb5_data * * code_out) {
  return k5_asn1_full_encode(rep, &k5_atype_ap_rep, code_out);
}

c_global extern int dummy;

c_fn krb5_error_code decode_krb5_ap_rep(const krb5_data * code, aux_type_ap_rep * * rep_out) {
  krb5_error_code ret;
  void * rep;
  *rep_out = ((void *)0);
  ret = k5_asn1_full_decode(code, &k5_atype_ap_rep, &rep);
  if (ret)
    return ret;
  *rep_out = rep;
  return 0;
}

c_global extern int dummy;

c_fn krb5_error_code encode_krb5_ap_rep_enc_part(const aux_type_ap_rep_enc_part * rep, krb5_data * * code_out) {
  return k5_asn1_full_encode(rep, &k5_atype_ap_rep_enc_part, code_out);
}

c_global extern int dummy;

c_fn krb5_error_code decode_krb5_ap_rep_enc_part(const krb5_data * code, aux_type_ap_rep_enc_part * * rep_out) {
  krb5_error_code ret;
  void * rep;
  *rep_out = ((void *)0);
  ret = k5_asn1_full_decode(code, &k5_atype_ap_rep_enc_part, &rep);
  if (ret)
    return ret;
  *rep_out = rep;
  return 0;
}

c_global extern int dummy;

c_fn krb5_error_code encode_krb5_as_req(const aux_type_as_req_encode * rep, krb5_data * * code_out) {
  return k5_asn1_full_encode(rep, &k5_atype_as_req_encode, code_out);
}

c_global extern int dummy;

c_fn krb5_error_code decode_krb5_as_req(const krb5_data * code, aux_type_as_req * * rep_out) {
  krb5_error_code ret;
  void * rep;
  *rep_out = ((void *)0);
  ret = k5_asn1_full_decode(code, &k5_atype_as_req, &rep);
  if (ret)
    return ret;
  *rep_out = rep;
  return 0;
}

c_global extern int dummy;

c_fn krb5_error_code encode_krb5_tgs_req(const aux_type_tgs_req_encode * rep, krb5_data * * code_out) {
  return k5_asn1_full_encode(rep, &k5_atype_tgs_req_encode, code_out);
}

c_global extern int dummy;

c_fn krb5_error_code decode_krb5_tgs_req(const krb5_data * code, aux_type_tgs_req * * rep_out) {
  krb5_error_code ret;
  void * rep;
  *rep_out = ((void *)0);
  ret = k5_asn1_full_decode(code, &k5_atype_tgs_req, &rep);
  if (ret)
    return ret;
  *rep_out = rep;
  return 0;
}

c_global extern int dummy;

c_fn krb5_error_code encode_krb5_kdc_req_body(const aux_type_kdc_req_body * rep, krb5_data * * code_out) {
  return k5_asn1_full_encode(rep, &k5_atype_kdc_req_body, code_out);
}

c_global extern int dummy;

c_fn krb5_error_code decode_krb5_kdc_req_body(const krb5_data * code, aux_type_kdc_req_body * * rep_out) {
  krb5_error_code ret;
  void * rep;
  *rep_out = ((void *)0);
  ret = k5_asn1_full_decode(code, &k5_atype_kdc_req_body, &rep);
  if (ret)
    return ret;
  *rep_out = rep;
  return 0;
}

c_global extern int dummy;

c_fn krb5_error_code encode_krb5_safe(const aux_type_safe * rep, krb5_data * * code_out) {
  return k5_asn1_full_encode(rep, &k5_atype_safe, code_out);
}

c_global extern int dummy;

c_fn krb5_error_code decode_krb5_safe(const krb5_data * code, aux_type_safe * * rep_out) {
  krb5_error_code ret;
  void * rep;
  *rep_out = ((void *)0);
  ret = k5_asn1_full_decode(code, &k5_atype_safe, &rep);
  if (ret)
    return ret;
  *rep_out = rep;
  return 0;
}

c_global extern int dummy;

c_fn krb5_error_code encode_krb5_safe_with_body(const aux_type_safe_with_body * rep, krb5_data * * code_out) {
  return k5_asn1_full_encode(rep, &k5_atype_safe_with_body, code_out);
}

c_global extern int dummy;

c_fn krb5_error_code decode_krb5_safe_with_body(const krb5_data * code, krb5_safe * * rep_out, krb5_data * * body_out) {
  krb5_error_code ret;
  void * swb_ptr;
  void * safe_ptr;
  struct krb5_safe_with_body * swb;
  krb5_safe * safe;
  ret = k5_asn1_full_decode(code, &k5_atype_safe_with_body, &swb_ptr);
  if (ret)
    return ret;
  swb = swb_ptr;
  ret = k5_asn1_full_decode(swb->body, &k5_atype_safe_body, &safe_ptr);
  if (ret) {
    krb5_free_safe(((void *)0), swb->safe);
    krb5_free_data(((void *)0), swb->body);
    free(swb);
    return ret;
  }
  safe = safe_ptr;
  safe->checksum = swb->safe->checksum;
  free(swb->safe);
  *rep_out = safe;
  *body_out = swb->body;
  free(swb);
  return 0;
}

c_fn krb5_error_code encode_krb5_priv(const aux_type_priv * rep, krb5_data * * code_out) {
  return k5_asn1_full_encode(rep, &k5_atype_priv, code_out);
}

c_global extern int dummy;

c_fn krb5_error_code decode_krb5_priv(const krb5_data * code, aux_type_priv * * rep_out) {
  krb5_error_code ret;
  void * rep;
  *rep_out = ((void *)0);
  ret = k5_asn1_full_decode(code, &k5_atype_priv, &rep);
  if (ret)
    return ret;
  *rep_out = rep;
  return 0;
}

c_global extern int dummy;

c_fn krb5_error_code encode_krb5_enc_priv_part(const aux_type_priv_enc_part * rep, krb5_data * * code_out) {
  return k5_asn1_full_encode(rep, &k5_atype_priv_enc_part, code_out);
}

c_global extern int dummy;

c_fn krb5_error_code decode_krb5_enc_priv_part(const krb5_data * code, aux_type_priv_enc_part * * rep_out) {
  krb5_error_code ret;
  void * rep;
  *rep_out = ((void *)0);
  ret = k5_asn1_full_decode(code, &k5_atype_priv_enc_part, &rep);
  if (ret)
    return ret;
  *rep_out = rep;
  return 0;
}

c_global extern int dummy;

c_fn krb5_error_code encode_krb5_checksum(const aux_type_checksum * rep, krb5_data * * code_out) {
  return k5_asn1_full_encode(rep, &k5_atype_checksum, code_out);
}

c_global extern int dummy;

c_fn krb5_error_code decode_krb5_checksum(const krb5_data * code, aux_type_checksum * * rep_out) {
  krb5_error_code ret;
  void * rep;
  *rep_out = ((void *)0);
  ret = k5_asn1_full_decode(code, &k5_atype_checksum, &rep);
  if (ret)
    return ret;
  *rep_out = rep;
  return 0;
}

c_global extern int dummy;

c_fn krb5_error_code encode_krb5_cred(const aux_type_krb5_cred * rep, krb5_data * * code_out) {
  return k5_asn1_full_encode(rep, &k5_atype_krb5_cred, code_out);
}

c_global extern int dummy;

c_fn krb5_error_code decode_krb5_cred(const krb5_data * code, aux_type_krb5_cred * * rep_out) {
  krb5_error_code ret;
  void * rep;
  *rep_out = ((void *)0);
  ret = k5_asn1_full_decode(code, &k5_atype_krb5_cred, &rep);
  if (ret)
    return ret;
  *rep_out = rep;
  return 0;
}

c_global extern int dummy;

c_fn krb5_error_code encode_krb5_enc_cred_part(const aux_type_enc_cred_part * rep, krb5_data * * code_out) {
  return k5_asn1_full_encode(rep, &k5_atype_enc_cred_part, code_out);
}

c_global extern int dummy;

c_fn krb5_error_code decode_krb5_enc_cred_part(const krb5_data * code, aux_type_enc_cred_part * * rep_out) {
  krb5_error_code ret;
  void * rep;
  *rep_out = ((void *)0);
  ret = k5_asn1_full_decode(code, &k5_atype_enc_cred_part, &rep);
  if (ret)
    return ret;
  *rep_out = rep;
  return 0;
}

c_global extern int dummy;

c_fn krb5_error_code encode_krb5_error(const aux_type_krb5_error * rep, krb5_data * * code_out) {
  return k5_asn1_full_encode(rep, &k5_atype_krb5_error, code_out);
}

c_global extern int dummy;

c_fn krb5_error_code decode_krb5_error(const krb5_data * code, aux_type_krb5_error * * rep_out) {
  krb5_error_code ret;
  void * rep;
  *rep_out = ((void *)0);
  ret = k5_asn1_full_decode(code, &k5_atype_krb5_error, &rep);
  if (ret)
    return ret;
  *rep_out = rep;
  return 0;
}

c_global extern int dummy;

c_fn krb5_error_code encode_krb5_authdata(const aux_type_auth_data * rep, krb5_data * * code_out) {
  return k5_asn1_full_encode(rep, &k5_atype_auth_data, code_out);
}

c_global extern int dummy;

c_fn krb5_error_code decode_krb5_authdata(const krb5_data * code, aux_type_auth_data * * rep_out) {
  krb5_error_code ret;
  void * rep;
  *rep_out = ((void *)0);
  ret = k5_asn1_full_decode(code, &k5_atype_auth_data, &rep);
  if (ret)
    return ret;
  *rep_out = rep;
  return 0;
}

c_global extern int dummy;

c_fn krb5_error_code encode_krb5_etype_info(const aux_type_etype_info * rep, krb5_data * * code_out) {
  return k5_asn1_full_encode(rep, &k5_atype_etype_info, code_out);
}

c_global extern int dummy;

c_fn krb5_error_code decode_krb5_etype_info(const krb5_data * code, aux_type_etype_info * * rep_out) {
  krb5_error_code ret;
  void * rep;
  *rep_out = ((void *)0);
  ret = k5_asn1_full_decode(code, &k5_atype_etype_info, &rep);
  if (ret)
    return ret;
  *rep_out = rep;
  return 0;
}

c_global extern int dummy;

c_fn krb5_error_code encode_krb5_etype_info2(const aux_type_etype_info2 * rep, krb5_data * * code_out) {
  return k5_asn1_full_encode(rep, &k5_atype_etype_info2, code_out);
}

c_global extern int dummy;

c_fn krb5_error_code decode_krb5_etype_info2(const krb5_data * code, aux_type_etype_info2 * * rep_out) {
  krb5_error_code ret;
  void * rep;
  *rep_out = ((void *)0);
  ret = k5_asn1_full_decode(code, &k5_atype_etype_info2, &rep);
  if (ret)
    return ret;
  *rep_out = rep;
  return 0;
}

c_global extern int dummy;

c_fn krb5_error_code encode_krb5_enc_data(const aux_type_encrypted_data * rep, krb5_data * * code_out) {
  return k5_asn1_full_encode(rep, &k5_atype_encrypted_data, code_out);
}

c_global extern int dummy;

c_fn krb5_error_code decode_krb5_enc_data(const krb5_data * code, aux_type_encrypted_data * * rep_out) {
  krb5_error_code ret;
  void * rep;
  *rep_out = ((void *)0);
  ret = k5_asn1_full_decode(code, &k5_atype_encrypted_data, &rep);
  if (ret)
    return ret;
  *rep_out = rep;
  return 0;
}

c_global extern int dummy;

c_fn krb5_error_code encode_krb5_pa_enc_ts(const aux_type_pa_enc_ts * rep, krb5_data * * code_out) {
  return k5_asn1_full_encode(rep, &k5_atype_pa_enc_ts, code_out);
}

c_global extern int dummy;

c_fn krb5_error_code decode_krb5_pa_enc_ts(const krb5_data * code, aux_type_pa_enc_ts * * rep_out) {
  krb5_error_code ret;
  void * rep;
  *rep_out = ((void *)0);
  ret = k5_asn1_full_decode(code, &k5_atype_pa_enc_ts, &rep);
  if (ret)
    return ret;
  *rep_out = rep;
  return 0;
}

c_global extern int dummy;

c_fn krb5_error_code encode_krb5_padata_sequence(const aux_type_seqof_pa_data * rep, krb5_data * * code_out) {
  return k5_asn1_full_encode(rep, &k5_atype_seqof_pa_data, code_out);
}

c_global extern int dummy;

c_fn krb5_error_code decode_krb5_padata_sequence(const krb5_data * code, aux_type_seqof_pa_data * * rep_out) {
  krb5_error_code ret;
  void * rep;
  *rep_out = ((void *)0);
  ret = k5_asn1_full_decode(code, &k5_atype_seqof_pa_data, &rep);
  if (ret)
    return ret;
  *rep_out = rep;
  return 0;
}

c_global extern int dummy;

c_fn krb5_error_code encode_krb5_sam_challenge_2(const aux_type_sam_challenge_2 * rep, krb5_data * * code_out) {
  return k5_asn1_full_encode(rep, &k5_atype_sam_challenge_2, code_out);
}

c_global extern int dummy;

c_fn krb5_error_code decode_krb5_sam_challenge_2(const krb5_data * code, aux_type_sam_challenge_2 * * rep_out) {
  krb5_error_code ret;
  void * rep;
  *rep_out = ((void *)0);
  ret = k5_asn1_full_decode(code, &k5_atype_sam_challenge_2, &rep);
  if (ret)
    return ret;
  *rep_out = rep;
  return 0;
}

c_global extern int dummy;

c_fn krb5_error_code encode_krb5_sam_challenge_2_body(const aux_type_sam_challenge_2_body * rep, krb5_data * * code_out) {
  return k5_asn1_full_encode(rep, &k5_atype_sam_challenge_2_body, code_out);
}

c_global extern int dummy;

c_fn krb5_error_code decode_krb5_sam_challenge_2_body(const krb5_data * code, aux_type_sam_challenge_2_body * * rep_out) {
  krb5_error_code ret;
  void * rep;
  *rep_out = ((void *)0);
  ret = k5_asn1_full_decode(code, &k5_atype_sam_challenge_2_body, &rep);
  if (ret)
    return ret;
  *rep_out = rep;
  return 0;
}

c_global extern int dummy;

c_fn krb5_error_code encode_krb5_enc_sam_response_enc_2(const aux_type_enc_sam_response_enc_2 * rep, krb5_data * * code_out) {
  return k5_asn1_full_encode(rep, &k5_atype_enc_sam_response_enc_2, code_out);
}

c_global extern int dummy;

c_fn krb5_error_code decode_krb5_enc_sam_response_enc_2(const krb5_data * code, aux_type_enc_sam_response_enc_2 * * rep_out) {
  krb5_error_code ret;
  void * rep;
  *rep_out = ((void *)0);
  ret = k5_asn1_full_decode(code, &k5_atype_enc_sam_response_enc_2, &rep);
  if (ret)
    return ret;
  *rep_out = rep;
  return 0;
}

c_global extern int dummy;

c_fn krb5_error_code encode_krb5_sam_response_2(const aux_type_sam_response_2 * rep, krb5_data * * code_out) {
  return k5_asn1_full_encode(rep, &k5_atype_sam_response_2, code_out);
}

c_global extern int dummy;

c_fn krb5_error_code decode_krb5_sam_response_2(const krb5_data * code, aux_type_sam_response_2 * * rep_out) {
  krb5_error_code ret;
  void * rep;
  *rep_out = ((void *)0);
  ret = k5_asn1_full_decode(code, &k5_atype_sam_response_2, &rep);
  if (ret)
    return ret;
  *rep_out = rep;
  return 0;
}

c_global extern int dummy;

c_fn krb5_error_code encode_krb5_setpw_req(const aux_type_setpw_req * rep, krb5_data * * code_out) {
  return k5_asn1_full_encode(rep, &k5_atype_setpw_req, code_out);
}

c_global extern int dummy;

c_fn krb5_error_code decode_krb5_setpw_req(const krb5_data * code, krb5_data * * password_out, krb5_principal * target_out) {
  krb5_error_code ret;
  void * req_ptr;
  struct krb5_setpw_req * req;
  krb5_data * data;
  *password_out = ((void *)0);
  *target_out = ((void *)0);
  data = malloc((sizeof((*data))));
  if (data == ((void *)0))
    return 12;
  ret = k5_asn1_full_decode(code, &k5_atype_setpw_req, &req_ptr);
  if (ret) {
    free(data);
    return ret;
  }
  req = req_ptr;
  *data = req->password;
  *password_out = data;
  *target_out = req->target;
  return 0;
}

c_fn krb5_error_code encode_krb5_pa_for_user(const aux_type_pa_for_user * rep, krb5_data * * code_out) {
  return k5_asn1_full_encode(rep, &k5_atype_pa_for_user, code_out);
}

c_global extern int dummy;

c_fn krb5_error_code decode_krb5_pa_for_user(const krb5_data * code, aux_type_pa_for_user * * rep_out) {
  krb5_error_code ret;
  void * rep;
  *rep_out = ((void *)0);
  ret = k5_asn1_full_decode(code, &k5_atype_pa_for_user, &rep);
  if (ret)
    return ret;
  *rep_out = rep;
  return 0;
}

c_global extern int dummy;

c_fn krb5_error_code encode_krb5_s4u_userid(const aux_type_s4u_userid * rep, krb5_data * * code_out) {
  return k5_asn1_full_encode(rep, &k5_atype_s4u_userid, code_out);
}

c_global extern int dummy;

c_fn krb5_error_code encode_krb5_pa_s4u_x509_user(const aux_type_pa_s4u_x509_user * rep, krb5_data * * code_out) {
  return k5_asn1_full_encode(rep, &k5_atype_pa_s4u_x509_user, code_out);
}

c_global extern int dummy;

c_fn krb5_error_code decode_krb5_pa_s4u_x509_user(const krb5_data * code, aux_type_pa_s4u_x509_user * * rep_out) {
  krb5_error_code ret;
  void * rep;
  *rep_out = ((void *)0);
  ret = k5_asn1_full_decode(code, &k5_atype_pa_s4u_x509_user, &rep);
  if (ret)
    return ret;
  *rep_out = rep;
  return 0;
}

c_global extern int dummy;

c_fn krb5_error_code encode_krb5_pa_pac_req(const aux_type_pa_pac_req * rep, krb5_data * * code_out) {
  return k5_asn1_full_encode(rep, &k5_atype_pa_pac_req, code_out);
}

c_global extern int dummy;

c_fn krb5_error_code decode_krb5_pa_pac_req(const krb5_data * code, aux_type_pa_pac_req * * rep_out) {
  krb5_error_code ret;
  void * rep;
  *rep_out = ((void *)0);
  ret = k5_asn1_full_decode(code, &k5_atype_pa_pac_req, &rep);
  if (ret)
    return ret;
  *rep_out = rep;
  return 0;
}

c_global extern int dummy;

c_fn krb5_error_code encode_krb5_etype_list(const aux_type_etype_list * rep, krb5_data * * code_out) {
  return k5_asn1_full_encode(rep, &k5_atype_etype_list, code_out);
}

c_global extern int dummy;

c_fn krb5_error_code decode_krb5_etype_list(const krb5_data * code, aux_type_etype_list * * rep_out) {
  krb5_error_code ret;
  void * rep;
  *rep_out = ((void *)0);
  ret = k5_asn1_full_decode(code, &k5_atype_etype_list, &rep);
  if (ret)
    return ret;
  *rep_out = rep;
  return 0;
}

c_global extern int dummy;

c_fn krb5_error_code encode_krb5_pa_fx_fast_request(const aux_type_pa_fx_fast_request * rep, krb5_data * * code_out) {
  return k5_asn1_full_encode(rep, &k5_atype_pa_fx_fast_request, code_out);
}

c_global extern int dummy;

c_fn krb5_error_code decode_krb5_pa_fx_fast_request(const krb5_data * code, aux_type_pa_fx_fast_request * * rep_out) {
  krb5_error_code ret;
  void * rep;
  *rep_out = ((void *)0);
  ret = k5_asn1_full_decode(code, &k5_atype_pa_fx_fast_request, &rep);
  if (ret)
    return ret;
  *rep_out = rep;
  return 0;
}

c_global extern int dummy;

c_fn krb5_error_code encode_krb5_fast_req(const aux_type_fast_req * rep, krb5_data * * code_out) {
  return k5_asn1_full_encode(rep, &k5_atype_fast_req, code_out);
}

c_global extern int dummy;

c_fn krb5_error_code decode_krb5_fast_req(const krb5_data * code, aux_type_fast_req * * rep_out) {
  krb5_error_code ret;
  void * rep;
  *rep_out = ((void *)0);
  ret = k5_asn1_full_decode(code, &k5_atype_fast_req, &rep);
  if (ret)
    return ret;
  *rep_out = rep;
  return 0;
}

c_global extern int dummy;

c_fn krb5_error_code encode_krb5_pa_fx_fast_reply(const aux_type_pa_fx_fast_reply * rep, krb5_data * * code_out) {
  return k5_asn1_full_encode(rep, &k5_atype_pa_fx_fast_reply, code_out);
}

c_global extern int dummy;

c_fn krb5_error_code decode_krb5_pa_fx_fast_reply(const krb5_data * code, aux_type_pa_fx_fast_reply * * rep_out) {
  krb5_error_code ret;
  void * rep;
  *rep_out = ((void *)0);
  ret = k5_asn1_full_decode(code, &k5_atype_pa_fx_fast_reply, &rep);
  if (ret)
    return ret;
  *rep_out = rep;
  return 0;
}

c_global extern int dummy;

c_fn krb5_error_code encode_krb5_fast_response(const aux_type_fast_response * rep, krb5_data * * code_out) {
  return k5_asn1_full_encode(rep, &k5_atype_fast_response, code_out);
}

c_global extern int dummy;

c_fn krb5_error_code decode_krb5_fast_response(const krb5_data * code, aux_type_fast_response * * rep_out) {
  krb5_error_code ret;
  void * rep;
  *rep_out = ((void *)0);
  ret = k5_asn1_full_decode(code, &k5_atype_fast_response, &rep);
  if (ret)
    return ret;
  *rep_out = rep;
  return 0;
}

c_global extern int dummy;

c_fn krb5_error_code encode_krb5_ad_kdcissued(const aux_type_ad_kdc_issued * rep, krb5_data * * code_out) {
  return k5_asn1_full_encode(rep, &k5_atype_ad_kdc_issued, code_out);
}

c_global extern int dummy;

c_fn krb5_error_code decode_krb5_ad_kdcissued(const krb5_data * code, aux_type_ad_kdc_issued * * rep_out) {
  krb5_error_code ret;
  void * rep;
  *rep_out = ((void *)0);
  ret = k5_asn1_full_decode(code, &k5_atype_ad_kdc_issued, &rep);
  if (ret)
    return ret;
  *rep_out = rep;
  return 0;
}

c_global extern int dummy;

c_fn krb5_error_code encode_krb5_iakerb_header(const aux_type_iakerb_header * rep, krb5_data * * code_out) {
  return k5_asn1_full_encode(rep, &k5_atype_iakerb_header, code_out);
}

c_global extern int dummy;

c_fn krb5_error_code decode_krb5_iakerb_header(const krb5_data * code, aux_type_iakerb_header * * rep_out) {
  krb5_error_code ret;
  void * rep;
  *rep_out = ((void *)0);
  ret = k5_asn1_full_decode(code, &k5_atype_iakerb_header, &rep);
  if (ret)
    return ret;
  *rep_out = rep;
  return 0;
}

c_global extern int dummy;

c_fn krb5_error_code encode_krb5_iakerb_finished(const aux_type_iakerb_finished * rep, krb5_data * * code_out) {
  return k5_asn1_full_encode(rep, &k5_atype_iakerb_finished, code_out);
}

c_global extern int dummy;

c_fn krb5_error_code decode_krb5_iakerb_finished(const krb5_data * code, aux_type_iakerb_finished * * rep_out) {
  krb5_error_code ret;
  void * rep;
  *rep_out = ((void *)0);
  ret = k5_asn1_full_decode(code, &k5_atype_iakerb_finished, &rep);
  if (ret)
    return ret;
  *rep_out = rep;
  return 0;
}

c_global extern int dummy;

c_fn krb5_error_code krb5int_get_authdata_containee_types(krb5_context context, const krb5_authdata * authdata, unsigned int * num_out, krb5_authdatatype * * types_out) {
  krb5_error_code ret;
  struct authdata_types * atypes;
  void * atypes_ptr;
  krb5_data d = make_data(authdata->contents, authdata->length);
  ret = k5_asn1_full_decode(&d, &k5_atype_authdata_types, &atypes_ptr);
  if (ret)
    return ret;
  atypes = atypes_ptr;
  *num_out = atypes->ntypes;
  *types_out = atypes->types;
  free(atypes);
  return 0;
}

c_typedef krb5_algorithm_identifier aux_type_algid_0;

c_global static const struct offset_info aux_info_algid_0 = { (__builtin_offsetof(krb5_algorithm_identifier, algorithm) + 0 * ((sizeof((0 ? (aux_type_oid_data *)0 : &(((krb5_algorithm_identifier *)0)->algorithm)))))), &k5_atype_oid_data };

c_global const struct atype_info k5_atype_algid_0 = { atype_offset, (sizeof(aux_type_algid_0)), &aux_info_algid_0 };

c_typedef krb5_algorithm_identifier aux_type_algid_1;

c_global static const struct offset_info aux_info_algid_1 = { (__builtin_offsetof(krb5_algorithm_identifier, parameters) + 0 * ((sizeof((0 ? (aux_type_opt_der_data *)0 : &(((krb5_algorithm_identifier *)0)->parameters)))))), &k5_atype_opt_der_data };

c_global const struct atype_info k5_atype_algid_1 = { atype_offset, (sizeof(aux_type_algid_1)), &aux_info_algid_1 };

c_global static const struct atype_info * algorithm_identifier_fields[2] = { &k5_atype_algid_0, &k5_atype_algid_1 };

c_typedef krb5_algorithm_identifier aux_type_algorithm_identifier;

c_global static const struct seq_info aux_seqinfo_algorithm_identifier = { algorithm_identifier_fields, (sizeof((algorithm_identifier_fields))) / (sizeof((algorithm_identifier_fields[0]))) };

c_global const struct atype_info k5_atype_algorithm_identifier = { atype_sequence, (sizeof(krb5_algorithm_identifier)), &aux_seqinfo_algorithm_identifier };

c_typedef aux_type_algorithm_identifier * aux_type_ptr_algorithm_identifier;

c_fn static void * aux_loadptr_ptr_algorithm_identifier(const void * p) {
  return *(aux_type_ptr_algorithm_identifier *)p;
}

c_fn static void aux_storeptr_ptr_algorithm_identifier(void * ptr, void * val) {
  *(aux_type_ptr_algorithm_identifier *)val = ptr;
}

c_global static const struct ptr_info aux_info_ptr_algorithm_identifier = { aux_loadptr_ptr_algorithm_identifier, aux_storeptr_ptr_algorithm_identifier, &k5_atype_algorithm_identifier };

c_global const struct atype_info k5_atype_ptr_algorithm_identifier = { atype_ptr, (sizeof(aux_type_ptr_algorithm_identifier)), &aux_info_ptr_algorithm_identifier };

c_fn static int aux_present_opt_ptr_algorithm_identifier(const void * p) {
  return *(aux_type_ptr_algorithm_identifier *)p != 0;
}

c_typedef aux_type_ptr_algorithm_identifier aux_type_opt_ptr_algorithm_identifier;

c_global static const struct optional_info aux_info_opt_ptr_algorithm_identifier = { aux_present_opt_ptr_algorithm_identifier, ((void *)0), &k5_atype_ptr_algorithm_identifier };

c_global const struct atype_info k5_atype_opt_ptr_algorithm_identifier = { atype_optional, (sizeof(aux_type_opt_ptr_algorithm_identifier)), &aux_info_opt_ptr_algorithm_identifier };

c_typedef aux_type_ptr_algorithm_identifier aux_type_seqof_algorithm_identifier;

c_global const struct atype_info k5_atype_seqof_algorithm_identifier = { atype_nullterm_sequence_of, (sizeof(aux_type_seqof_algorithm_identifier)), &k5_atype_ptr_algorithm_identifier };

c_typedef aux_type_seqof_algorithm_identifier * aux_type_ptr_seqof_algorithm_identifier;

c_fn static void * aux_loadptr_ptr_seqof_algorithm_identifier(const void * p) {
  return *(aux_type_ptr_seqof_algorithm_identifier *)p;
}

c_fn static void aux_storeptr_ptr_seqof_algorithm_identifier(void * ptr, void * val) {
  *(aux_type_ptr_seqof_algorithm_identifier *)val = ptr;
}

c_global static const struct ptr_info aux_info_ptr_seqof_algorithm_identifier = { aux_loadptr_ptr_seqof_algorithm_identifier, aux_storeptr_ptr_seqof_algorithm_identifier, &k5_atype_seqof_algorithm_identifier };

c_global const struct atype_info k5_atype_ptr_seqof_algorithm_identifier = { atype_ptr, (sizeof(aux_type_ptr_seqof_algorithm_identifier)), &aux_info_ptr_seqof_algorithm_identifier };

c_fn static int aux_present_opt_ptr_seqof_algorithm_identifier(const void * p) {
  const aux_type_ptr_seqof_algorithm_identifier * val = p;
  return (*val != ((void *)0) && **val != ((void *)0));
}

c_typedef aux_type_ptr_seqof_algorithm_identifier aux_type_opt_ptr_seqof_algorithm_identifier;

c_global static const struct optional_info aux_info_opt_ptr_seqof_algorithm_identifier = { aux_present_opt_ptr_seqof_algorithm_identifier, ((void *)0), &k5_atype_ptr_seqof_algorithm_identifier };

c_global const struct atype_info k5_atype_opt_ptr_seqof_algorithm_identifier = { atype_optional, (sizeof(aux_type_opt_ptr_seqof_algorithm_identifier)), &aux_info_opt_ptr_seqof_algorithm_identifier };

c_typedef aux_type_oid_data aux_type_kdf_alg_id_0;

c_global static const struct tagged_info aux_info_kdf_alg_id_0 = { 0, CONTEXT_SPECIFIC, CONSTRUCTED, 0, &k5_atype_oid_data };

c_global const struct atype_info k5_atype_kdf_alg_id_0 = { atype_tagged_thing, (sizeof(aux_type_kdf_alg_id_0)), &aux_info_kdf_alg_id_0 };

c_global static const struct atype_info * kdf_alg_id_fields[1] = { &k5_atype_kdf_alg_id_0 };

c_typedef krb5_data aux_type_kdf_alg_id;

c_global static const struct seq_info aux_seqinfo_kdf_alg_id = { kdf_alg_id_fields, (sizeof((kdf_alg_id_fields))) / (sizeof((kdf_alg_id_fields[0]))) };

c_global const struct atype_info k5_atype_kdf_alg_id = { atype_sequence, (sizeof(krb5_data)), &aux_seqinfo_kdf_alg_id };

c_typedef aux_type_kdf_alg_id * aux_type_ptr_kdf_alg_id;

c_fn static void * aux_loadptr_ptr_kdf_alg_id(const void * p) {
  return *(aux_type_ptr_kdf_alg_id *)p;
}

c_fn static void aux_storeptr_ptr_kdf_alg_id(void * ptr, void * val) {
  *(aux_type_ptr_kdf_alg_id *)val = ptr;
}

c_global static const struct ptr_info aux_info_ptr_kdf_alg_id = { aux_loadptr_ptr_kdf_alg_id, aux_storeptr_ptr_kdf_alg_id, &k5_atype_kdf_alg_id };

c_global const struct atype_info k5_atype_ptr_kdf_alg_id = { atype_ptr, (sizeof(aux_type_ptr_kdf_alg_id)), &aux_info_ptr_kdf_alg_id };

c_typedef aux_type_ptr_kdf_alg_id aux_type_supported_kdfs;

c_global const struct atype_info k5_atype_supported_kdfs = { atype_nonempty_nullterm_sequence_of, (sizeof(aux_type_supported_kdfs)), &k5_atype_ptr_kdf_alg_id };

c_typedef aux_type_supported_kdfs * aux_type_ptr_supported_kdfs;

c_fn static void * aux_loadptr_ptr_supported_kdfs(const void * p) {
  return *(aux_type_ptr_supported_kdfs *)p;
}

c_fn static void aux_storeptr_ptr_supported_kdfs(void * ptr, void * val) {
  *(aux_type_ptr_supported_kdfs *)val = ptr;
}

c_global static const struct ptr_info aux_info_ptr_supported_kdfs = { aux_loadptr_ptr_supported_kdfs, aux_storeptr_ptr_supported_kdfs, &k5_atype_supported_kdfs };

c_global const struct atype_info k5_atype_ptr_supported_kdfs = { atype_ptr, (sizeof(aux_type_ptr_supported_kdfs)), &aux_info_ptr_supported_kdfs };

c_fn static int aux_present_opt_ptr_kdf_alg_id(const void * p) {
  return *(aux_type_ptr_kdf_alg_id *)p != 0;
}

c_typedef aux_type_ptr_kdf_alg_id aux_type_opt_ptr_kdf_alg_id;

c_global static const struct optional_info aux_info_opt_ptr_kdf_alg_id = { aux_present_opt_ptr_kdf_alg_id, ((void *)0), &k5_atype_ptr_kdf_alg_id };

c_global const struct atype_info k5_atype_opt_ptr_kdf_alg_id = { atype_optional, (sizeof(aux_type_opt_ptr_kdf_alg_id)), &aux_info_opt_ptr_kdf_alg_id };

c_fn static int aux_present_opt_ptr_supported_kdfs(const void * p) {
  return *(aux_type_ptr_supported_kdfs *)p != 0;
}

c_typedef aux_type_ptr_supported_kdfs aux_type_opt_ptr_supported_kdfs;

c_global static const struct optional_info aux_info_opt_ptr_supported_kdfs = { aux_present_opt_ptr_supported_kdfs, ((void *)0), &k5_atype_ptr_supported_kdfs };

c_global const struct atype_info k5_atype_opt_ptr_supported_kdfs = { atype_optional, (sizeof(aux_type_opt_ptr_supported_kdfs)), &aux_info_opt_ptr_supported_kdfs };

c_typedef aux_type_realm_of_principal_data aux_type_pkinit_princ_0;

c_global static const struct tagged_info aux_info_pkinit_princ_0 = { 0, CONTEXT_SPECIFIC, CONSTRUCTED, 0, &k5_atype_realm_of_principal_data };

c_global const struct atype_info k5_atype_pkinit_princ_0 = { atype_tagged_thing, (sizeof(aux_type_pkinit_princ_0)), &aux_info_pkinit_princ_0 };

c_typedef aux_type_principal_data aux_type_pkinit_princ_1;

c_global static const struct tagged_info aux_info_pkinit_princ_1 = { 1, CONTEXT_SPECIFIC, CONSTRUCTED, 0, &k5_atype_principal_data };

c_global const struct atype_info k5_atype_pkinit_princ_1 = { atype_tagged_thing, (sizeof(aux_type_pkinit_princ_1)), &aux_info_pkinit_princ_1 };

c_global static const struct atype_info * pkinit_krb5_principal_name_fields[2] = { &k5_atype_pkinit_princ_0, &k5_atype_pkinit_princ_1 };

c_typedef krb5_principal_data aux_type_pkinit_krb5_principal_name_data;

c_global static const struct seq_info aux_seqinfo_pkinit_krb5_principal_name_data = { pkinit_krb5_principal_name_fields, (sizeof((pkinit_krb5_principal_name_fields))) / (sizeof((pkinit_krb5_principal_name_fields[0]))) };

c_global const struct atype_info k5_atype_pkinit_krb5_principal_name_data = { atype_sequence, (sizeof(krb5_principal_data)), &aux_seqinfo_pkinit_krb5_principal_name_data };

c_typedef aux_type_pkinit_krb5_principal_name_data * aux_type_pkinit_krb5_principal_name;

c_fn static void * aux_loadptr_pkinit_krb5_principal_name(const void * p) {
  return *(aux_type_pkinit_krb5_principal_name *)p;
}

c_fn static void aux_storeptr_pkinit_krb5_principal_name(void * ptr, void * val) {
  *(aux_type_pkinit_krb5_principal_name *)val = ptr;
}

c_global static const struct ptr_info aux_info_pkinit_krb5_principal_name = { aux_loadptr_pkinit_krb5_principal_name, aux_storeptr_pkinit_krb5_principal_name, &k5_atype_pkinit_krb5_principal_name_data };

c_global const struct atype_info k5_atype_pkinit_krb5_principal_name = { atype_ptr, (sizeof(aux_type_pkinit_krb5_principal_name)), &aux_info_pkinit_krb5_principal_name };

c_typedef aux_type_pkinit_krb5_principal_name aux_type_pkinit_krb5_principal_name_wrapped;

c_global static const struct tagged_info aux_info_pkinit_krb5_principal_name_wrapped = { 4, UNIVERSAL, PRIMITIVE, 0, &k5_atype_pkinit_krb5_principal_name };

c_global const struct atype_info k5_atype_pkinit_krb5_principal_name_wrapped = { atype_tagged_thing, (sizeof(aux_type_pkinit_krb5_principal_name_wrapped)), &aux_info_pkinit_krb5_principal_name_wrapped };

c_typedef krb5_sp80056a_other_info aux_type_oinfo_notag;

c_global static const struct offset_info aux_info_oinfo_notag = { (__builtin_offsetof(krb5_sp80056a_other_info, algorithm_identifier) + 0 * ((sizeof((0 ? (aux_type_algorithm_identifier *)0 : &(((krb5_sp80056a_other_info *)0)->algorithm_identifier)))))), &k5_atype_algorithm_identifier };

c_global const struct atype_info k5_atype_oinfo_notag = { atype_offset, (sizeof(aux_type_oinfo_notag)), &aux_info_oinfo_notag };

c_typedef krb5_sp80056a_other_info aux_type_oinfo_0_untagged;

c_global static const struct offset_info aux_info_oinfo_0_untagged = { (__builtin_offsetof(krb5_sp80056a_other_info, party_u_info) + 0 * ((sizeof((0 ? (aux_type_pkinit_krb5_principal_name_wrapped *)0 : &(((krb5_sp80056a_other_info *)0)->party_u_info)))))), &k5_atype_pkinit_krb5_principal_name_wrapped };

c_global const struct atype_info k5_atype_oinfo_0_untagged = { atype_offset, (sizeof(aux_type_oinfo_0_untagged)), &aux_info_oinfo_0_untagged };

c_typedef aux_type_oinfo_0_untagged aux_type_oinfo_0;

c_global static const struct tagged_info aux_info_oinfo_0 = { 0, CONTEXT_SPECIFIC, CONSTRUCTED, 0, &k5_atype_oinfo_0_untagged };

c_global const struct atype_info k5_atype_oinfo_0 = { atype_tagged_thing, (sizeof(aux_type_oinfo_0)), &aux_info_oinfo_0 };

c_typedef krb5_sp80056a_other_info aux_type_oinfo_1_untagged;

c_global static const struct offset_info aux_info_oinfo_1_untagged = { (__builtin_offsetof(krb5_sp80056a_other_info, party_v_info) + 0 * ((sizeof((0 ? (aux_type_pkinit_krb5_principal_name_wrapped *)0 : &(((krb5_sp80056a_other_info *)0)->party_v_info)))))), &k5_atype_pkinit_krb5_principal_name_wrapped };

c_global const struct atype_info k5_atype_oinfo_1_untagged = { atype_offset, (sizeof(aux_type_oinfo_1_untagged)), &aux_info_oinfo_1_untagged };

c_typedef aux_type_oinfo_1_untagged aux_type_oinfo_1;

c_global static const struct tagged_info aux_info_oinfo_1 = { 1, CONTEXT_SPECIFIC, CONSTRUCTED, 0, &k5_atype_oinfo_1_untagged };

c_global const struct atype_info k5_atype_oinfo_1 = { atype_tagged_thing, (sizeof(aux_type_oinfo_1)), &aux_info_oinfo_1 };

c_typedef krb5_sp80056a_other_info aux_type_oinfo_2_untagged;

c_global static const struct offset_info aux_info_oinfo_2_untagged = { (__builtin_offsetof(krb5_sp80056a_other_info, supp_pub_info) + 0 * ((sizeof((0 ? (aux_type_ostring_data *)0 : &(((krb5_sp80056a_other_info *)0)->supp_pub_info)))))), &k5_atype_ostring_data };

c_global const struct atype_info k5_atype_oinfo_2_untagged = { atype_offset, (sizeof(aux_type_oinfo_2_untagged)), &aux_info_oinfo_2_untagged };

c_typedef aux_type_oinfo_2_untagged aux_type_oinfo_2;

c_global static const struct tagged_info aux_info_oinfo_2 = { 2, CONTEXT_SPECIFIC, CONSTRUCTED, 0, &k5_atype_oinfo_2_untagged };

c_global const struct atype_info k5_atype_oinfo_2 = { atype_tagged_thing, (sizeof(aux_type_oinfo_2)), &aux_info_oinfo_2 };

c_global static const struct atype_info * sp80056a_other_info_fields[4] = { &k5_atype_oinfo_notag, &k5_atype_oinfo_0, &k5_atype_oinfo_1, &k5_atype_oinfo_2 };

c_typedef krb5_sp80056a_other_info aux_type_sp80056a_other_info;

c_global static const struct seq_info aux_seqinfo_sp80056a_other_info = { sp80056a_other_info_fields, (sizeof((sp80056a_other_info_fields))) / (sizeof((sp80056a_other_info_fields[0]))) };

c_global const struct atype_info k5_atype_sp80056a_other_info = { atype_sequence, (sizeof(krb5_sp80056a_other_info)), &aux_seqinfo_sp80056a_other_info };

c_typedef krb5_pkinit_supp_pub_info aux_type_supp_pub_0_untagged;

c_global static const struct offset_info aux_info_supp_pub_0_untagged = { (__builtin_offsetof(krb5_pkinit_supp_pub_info, enctype) + 0 * ((sizeof((0 ? (aux_type_int32 *)0 : &(((krb5_pkinit_supp_pub_info *)0)->enctype)))))), &k5_atype_int32 };

c_global const struct atype_info k5_atype_supp_pub_0_untagged = { atype_offset, (sizeof(aux_type_supp_pub_0_untagged)), &aux_info_supp_pub_0_untagged };

c_typedef aux_type_supp_pub_0_untagged aux_type_supp_pub_0;

c_global static const struct tagged_info aux_info_supp_pub_0 = { 0, CONTEXT_SPECIFIC, CONSTRUCTED, 0, &k5_atype_supp_pub_0_untagged };

c_global const struct atype_info k5_atype_supp_pub_0 = { atype_tagged_thing, (sizeof(aux_type_supp_pub_0)), &aux_info_supp_pub_0 };

c_typedef krb5_pkinit_supp_pub_info aux_type_supp_pub_1_untagged;

c_global static const struct offset_info aux_info_supp_pub_1_untagged = { (__builtin_offsetof(krb5_pkinit_supp_pub_info, as_req) + 0 * ((sizeof((0 ? (aux_type_ostring_data *)0 : &(((krb5_pkinit_supp_pub_info *)0)->as_req)))))), &k5_atype_ostring_data };

c_global const struct atype_info k5_atype_supp_pub_1_untagged = { atype_offset, (sizeof(aux_type_supp_pub_1_untagged)), &aux_info_supp_pub_1_untagged };

c_typedef aux_type_supp_pub_1_untagged aux_type_supp_pub_1;

c_global static const struct tagged_info aux_info_supp_pub_1 = { 1, CONTEXT_SPECIFIC, CONSTRUCTED, 0, &k5_atype_supp_pub_1_untagged };

c_global const struct atype_info k5_atype_supp_pub_1 = { atype_tagged_thing, (sizeof(aux_type_supp_pub_1)), &aux_info_supp_pub_1 };

c_typedef krb5_pkinit_supp_pub_info aux_type_supp_pub_2_untagged;

c_global static const struct offset_info aux_info_supp_pub_2_untagged = { (__builtin_offsetof(krb5_pkinit_supp_pub_info, pk_as_rep) + 0 * ((sizeof((0 ? (aux_type_ostring_data *)0 : &(((krb5_pkinit_supp_pub_info *)0)->pk_as_rep)))))), &k5_atype_ostring_data };

c_global const struct atype_info k5_atype_supp_pub_2_untagged = { atype_offset, (sizeof(aux_type_supp_pub_2_untagged)), &aux_info_supp_pub_2_untagged };

c_typedef aux_type_supp_pub_2_untagged aux_type_supp_pub_2;

c_global static const struct tagged_info aux_info_supp_pub_2 = { 2, CONTEXT_SPECIFIC, CONSTRUCTED, 0, &k5_atype_supp_pub_2_untagged };

c_global const struct atype_info k5_atype_supp_pub_2 = { atype_tagged_thing, (sizeof(aux_type_supp_pub_2)), &aux_info_supp_pub_2 };

c_global static const struct atype_info * pkinit_supp_pub_info_fields[3] = { &k5_atype_supp_pub_0, &k5_atype_supp_pub_1, &k5_atype_supp_pub_2 };

c_typedef krb5_pkinit_supp_pub_info aux_type_pkinit_supp_pub_info;

c_global static const struct seq_info aux_seqinfo_pkinit_supp_pub_info = { pkinit_supp_pub_info_fields, (sizeof((pkinit_supp_pub_info_fields))) / (sizeof((pkinit_supp_pub_info_fields[0]))) };

c_global const struct atype_info k5_atype_pkinit_supp_pub_info = { atype_sequence, (sizeof(krb5_pkinit_supp_pub_info)), &aux_seqinfo_pkinit_supp_pub_info };

c_fn krb5_error_code encode_krb5_pkinit_supp_pub_info(const aux_type_pkinit_supp_pub_info * rep, krb5_data * * code_out) {
  return k5_asn1_full_encode(rep, &k5_atype_pkinit_supp_pub_info, code_out);
}

c_global extern int dummy;

c_fn krb5_error_code encode_krb5_sp80056a_other_info(const aux_type_sp80056a_other_info * rep, krb5_data * * code_out) {
  return k5_asn1_full_encode(rep, &k5_atype_sp80056a_other_info, code_out);
}

c_global extern int dummy;

c_typedef krb5_pachecksum2 aux_type_pachecksum2_0_untagged;

c_global static const struct offset_info aux_info_pachecksum2_0_untagged = { (__builtin_offsetof(krb5_pachecksum2, checksum) + 0 * ((sizeof((0 ? (aux_type_ostring_data *)0 : &(((krb5_pachecksum2 *)0)->checksum)))))), &k5_atype_ostring_data };

c_global const struct atype_info k5_atype_pachecksum2_0_untagged = { atype_offset, (sizeof(aux_type_pachecksum2_0_untagged)), &aux_info_pachecksum2_0_untagged };

c_typedef aux_type_pachecksum2_0_untagged aux_type_pachecksum2_0;

c_global static const struct tagged_info aux_info_pachecksum2_0 = { 0, CONTEXT_SPECIFIC, CONSTRUCTED, 0, &k5_atype_pachecksum2_0_untagged };

c_global const struct atype_info k5_atype_pachecksum2_0 = { atype_tagged_thing, (sizeof(aux_type_pachecksum2_0)), &aux_info_pachecksum2_0 };

c_typedef krb5_pachecksum2 aux_type_pachecksum2_1_untagged;

c_global static const struct offset_info aux_info_pachecksum2_1_untagged = { (__builtin_offsetof(krb5_pachecksum2, algorithmIdentifier) + 0 * ((sizeof((0 ? (aux_type_algorithm_identifier *)0 : &(((krb5_pachecksum2 *)0)->algorithmIdentifier)))))), &k5_atype_algorithm_identifier };

c_global const struct atype_info k5_atype_pachecksum2_1_untagged = { atype_offset, (sizeof(aux_type_pachecksum2_1_untagged)), &aux_info_pachecksum2_1_untagged };

c_typedef aux_type_pachecksum2_1_untagged aux_type_pachecksum2_1;

c_global static const struct tagged_info aux_info_pachecksum2_1 = { 1, CONTEXT_SPECIFIC, CONSTRUCTED, 0, &k5_atype_pachecksum2_1_untagged };

c_global const struct atype_info k5_atype_pachecksum2_1 = { atype_tagged_thing, (sizeof(aux_type_pachecksum2_1)), &aux_info_pachecksum2_1 };

c_global static const struct atype_info * pachecksum2_fields[2] = { &k5_atype_pachecksum2_0, &k5_atype_pachecksum2_1 };

c_typedef krb5_pachecksum2 aux_type_pachecksum2;

c_global static const struct seq_info aux_seqinfo_pachecksum2 = { pachecksum2_fields, (sizeof((pachecksum2_fields))) / (sizeof((pachecksum2_fields[0]))) };

c_global const struct atype_info k5_atype_pachecksum2 = { atype_sequence, (sizeof(krb5_pachecksum2)), &aux_seqinfo_pachecksum2 };

c_typedef aux_type_pachecksum2 * aux_type_pachecksum2_ptr;

c_fn static void * aux_loadptr_pachecksum2_ptr(const void * p) {
  return *(aux_type_pachecksum2_ptr *)p;
}

c_fn static void aux_storeptr_pachecksum2_ptr(void * ptr, void * val) {
  *(aux_type_pachecksum2_ptr *)val = ptr;
}

c_global static const struct ptr_info aux_info_pachecksum2_ptr = { aux_loadptr_pachecksum2_ptr, aux_storeptr_pachecksum2_ptr, &k5_atype_pachecksum2 };

c_global const struct atype_info k5_atype_pachecksum2_ptr = { atype_ptr, (sizeof(aux_type_pachecksum2_ptr)), &aux_info_pachecksum2_ptr };

c_fn static int aux_present_opt_pachecksum2_ptr(const void * p) {
  return *(aux_type_pachecksum2_ptr *)p != 0;
}

c_typedef aux_type_pachecksum2_ptr aux_type_opt_pachecksum2_ptr;

c_global static const struct optional_info aux_info_opt_pachecksum2_ptr = { aux_present_opt_pachecksum2_ptr, ((void *)0), &k5_atype_pachecksum2_ptr };

c_global const struct atype_info k5_atype_opt_pachecksum2_ptr = { atype_optional, (sizeof(aux_type_opt_pachecksum2_ptr)), &aux_info_opt_pachecksum2_ptr };

c_typedef krb5_pk_authenticator aux_type_pk_authenticator_0_untagged;

c_global static const struct offset_info aux_info_pk_authenticator_0_untagged = { (__builtin_offsetof(krb5_pk_authenticator, cusec) + 0 * ((sizeof((0 ? (aux_type_int32 *)0 : &(((krb5_pk_authenticator *)0)->cusec)))))), &k5_atype_int32 };

c_global const struct atype_info k5_atype_pk_authenticator_0_untagged = { atype_offset, (sizeof(aux_type_pk_authenticator_0_untagged)), &aux_info_pk_authenticator_0_untagged };

c_typedef aux_type_pk_authenticator_0_untagged aux_type_pk_authenticator_0;

c_global static const struct tagged_info aux_info_pk_authenticator_0 = { 0, CONTEXT_SPECIFIC, CONSTRUCTED, 0, &k5_atype_pk_authenticator_0_untagged };

c_global const struct atype_info k5_atype_pk_authenticator_0 = { atype_tagged_thing, (sizeof(aux_type_pk_authenticator_0)), &aux_info_pk_authenticator_0 };

c_typedef krb5_pk_authenticator aux_type_pk_authenticator_1_untagged;

c_global static const struct offset_info aux_info_pk_authenticator_1_untagged = { (__builtin_offsetof(krb5_pk_authenticator, ctime) + 0 * ((sizeof((0 ? (aux_type_kerberos_time *)0 : &(((krb5_pk_authenticator *)0)->ctime)))))), &k5_atype_kerberos_time };

c_global const struct atype_info k5_atype_pk_authenticator_1_untagged = { atype_offset, (sizeof(aux_type_pk_authenticator_1_untagged)), &aux_info_pk_authenticator_1_untagged };

c_typedef aux_type_pk_authenticator_1_untagged aux_type_pk_authenticator_1;

c_global static const struct tagged_info aux_info_pk_authenticator_1 = { 1, CONTEXT_SPECIFIC, CONSTRUCTED, 0, &k5_atype_pk_authenticator_1_untagged };

c_global const struct atype_info k5_atype_pk_authenticator_1 = { atype_tagged_thing, (sizeof(aux_type_pk_authenticator_1)), &aux_info_pk_authenticator_1 };

c_typedef krb5_pk_authenticator aux_type_pk_authenticator_2_untagged;

c_global static const struct offset_info aux_info_pk_authenticator_2_untagged = { (__builtin_offsetof(krb5_pk_authenticator, nonce) + 0 * ((sizeof((0 ? (aux_type_int32 *)0 : &(((krb5_pk_authenticator *)0)->nonce)))))), &k5_atype_int32 };

c_global const struct atype_info k5_atype_pk_authenticator_2_untagged = { atype_offset, (sizeof(aux_type_pk_authenticator_2_untagged)), &aux_info_pk_authenticator_2_untagged };

c_typedef aux_type_pk_authenticator_2_untagged aux_type_pk_authenticator_2;

c_global static const struct tagged_info aux_info_pk_authenticator_2 = { 2, CONTEXT_SPECIFIC, CONSTRUCTED, 0, &k5_atype_pk_authenticator_2_untagged };

c_global const struct atype_info k5_atype_pk_authenticator_2 = { atype_tagged_thing, (sizeof(aux_type_pk_authenticator_2)), &aux_info_pk_authenticator_2 };

c_typedef krb5_pk_authenticator aux_type_pk_authenticator_3_untagged;

c_global static const struct offset_info aux_info_pk_authenticator_3_untagged = { (__builtin_offsetof(krb5_pk_authenticator, paChecksum) + 0 * ((sizeof((0 ? (aux_type_ostring_data *)0 : &(((krb5_pk_authenticator *)0)->paChecksum)))))), &k5_atype_ostring_data };

c_global const struct atype_info k5_atype_pk_authenticator_3_untagged = { atype_offset, (sizeof(aux_type_pk_authenticator_3_untagged)), &aux_info_pk_authenticator_3_untagged };

c_typedef aux_type_pk_authenticator_3_untagged aux_type_pk_authenticator_3;

c_global static const struct tagged_info aux_info_pk_authenticator_3 = { 3, CONTEXT_SPECIFIC, CONSTRUCTED, 0, &k5_atype_pk_authenticator_3_untagged };

c_global const struct atype_info k5_atype_pk_authenticator_3 = { atype_tagged_thing, (sizeof(aux_type_pk_authenticator_3)), &aux_info_pk_authenticator_3 };

c_typedef krb5_pk_authenticator aux_type_pk_authenticator_4_untagged;

c_global static const struct offset_info aux_info_pk_authenticator_4_untagged = { (__builtin_offsetof(krb5_pk_authenticator, freshnessToken) + 0 * ((sizeof((0 ? (aux_type_opt_ostring_data_ptr *)0 : &(((krb5_pk_authenticator *)0)->freshnessToken)))))), &k5_atype_opt_ostring_data_ptr };

c_global const struct atype_info k5_atype_pk_authenticator_4_untagged = { atype_offset, (sizeof(aux_type_pk_authenticator_4_untagged)), &aux_info_pk_authenticator_4_untagged };

c_typedef aux_type_pk_authenticator_4_untagged aux_type_pk_authenticator_4;

c_global static const struct tagged_info aux_info_pk_authenticator_4 = { 4, CONTEXT_SPECIFIC, CONSTRUCTED, 0, &k5_atype_pk_authenticator_4_untagged };

c_global const struct atype_info k5_atype_pk_authenticator_4 = { atype_tagged_thing, (sizeof(aux_type_pk_authenticator_4)), &aux_info_pk_authenticator_4 };

c_typedef krb5_pk_authenticator aux_type_pk_authenticator_5_untagged;

c_global static const struct offset_info aux_info_pk_authenticator_5_untagged = { (__builtin_offsetof(krb5_pk_authenticator, paChecksum2) + 0 * ((sizeof((0 ? (aux_type_opt_pachecksum2_ptr *)0 : &(((krb5_pk_authenticator *)0)->paChecksum2)))))), &k5_atype_opt_pachecksum2_ptr };

c_global const struct atype_info k5_atype_pk_authenticator_5_untagged = { atype_offset, (sizeof(aux_type_pk_authenticator_5_untagged)), &aux_info_pk_authenticator_5_untagged };

c_typedef aux_type_pk_authenticator_5_untagged aux_type_pk_authenticator_5;

c_global static const struct tagged_info aux_info_pk_authenticator_5 = { 5, CONTEXT_SPECIFIC, CONSTRUCTED, 0, &k5_atype_pk_authenticator_5_untagged };

c_global const struct atype_info k5_atype_pk_authenticator_5 = { atype_tagged_thing, (sizeof(aux_type_pk_authenticator_5)), &aux_info_pk_authenticator_5 };

c_global static const struct atype_info * pk_authenticator_fields[6] = { &k5_atype_pk_authenticator_0, &k5_atype_pk_authenticator_1, &k5_atype_pk_authenticator_2, &k5_atype_pk_authenticator_3, &k5_atype_pk_authenticator_4, &k5_atype_pk_authenticator_5 };

c_typedef krb5_pk_authenticator aux_type_pk_authenticator;

c_global static const struct seq_info aux_seqinfo_pk_authenticator = { pk_authenticator_fields, (sizeof((pk_authenticator_fields))) / (sizeof((pk_authenticator_fields[0]))) };

c_global const struct atype_info k5_atype_pk_authenticator = { atype_sequence, (sizeof(krb5_pk_authenticator)), &aux_seqinfo_pk_authenticator };

c_typedef char * aux_ptrtype_s_bitstring;

c_typedef unsigned int aux_counttype_s_bitstring;

c_global static const struct string_info aux_info_s_bitstring = { k5_asn1_encode_bitstring, k5_asn1_decode_bitstring, 3 };

c_global const struct cntype_info k5_cntype_s_bitstring = { cntype_string, &aux_info_s_bitstring };

c_typedef krb5_data aux_type_bitstring_data;

c_global const struct counted_info aux_info_bitstring_data = { (__builtin_offsetof(krb5_data, data) + 0 * ((sizeof((0 ? (aux_ptrtype_s_bitstring *)0 : &(((krb5_data *)0)->data)))))), (__builtin_offsetof(krb5_data, length) + 0 * ((sizeof((0 ? (aux_counttype_s_bitstring *)0 : &(((krb5_data *)0)->length)))))), 0, (sizeof((((krb5_data *)0)->length))), &k5_cntype_s_bitstring };

c_global const struct atype_info k5_atype_bitstring_data = { atype_counted, (sizeof(krb5_data)), &aux_info_bitstring_data };

c_typedef krb5_auth_pack aux_type_auth_pack_0_untagged;

c_global static const struct offset_info aux_info_auth_pack_0_untagged = { (__builtin_offsetof(krb5_auth_pack, pkAuthenticator) + 0 * ((sizeof((0 ? (aux_type_pk_authenticator *)0 : &(((krb5_auth_pack *)0)->pkAuthenticator)))))), &k5_atype_pk_authenticator };

c_global const struct atype_info k5_atype_auth_pack_0_untagged = { atype_offset, (sizeof(aux_type_auth_pack_0_untagged)), &aux_info_auth_pack_0_untagged };

c_typedef aux_type_auth_pack_0_untagged aux_type_auth_pack_0;

c_global static const struct tagged_info aux_info_auth_pack_0 = { 0, CONTEXT_SPECIFIC, CONSTRUCTED, 0, &k5_atype_auth_pack_0_untagged };

c_global const struct atype_info k5_atype_auth_pack_0 = { atype_tagged_thing, (sizeof(aux_type_auth_pack_0)), &aux_info_auth_pack_0 };

c_typedef krb5_auth_pack aux_type_auth_pack_1_untagged;

c_global static const struct offset_info aux_info_auth_pack_1_untagged = { (__builtin_offsetof(krb5_auth_pack, clientPublicValue) + 0 * ((sizeof((0 ? (aux_type_opt_der_data *)0 : &(((krb5_auth_pack *)0)->clientPublicValue)))))), &k5_atype_opt_der_data };

c_global const struct atype_info k5_atype_auth_pack_1_untagged = { atype_offset, (sizeof(aux_type_auth_pack_1_untagged)), &aux_info_auth_pack_1_untagged };

c_typedef aux_type_auth_pack_1_untagged aux_type_auth_pack_1;

c_global static const struct tagged_info aux_info_auth_pack_1 = { 1, CONTEXT_SPECIFIC, CONSTRUCTED, 0, &k5_atype_auth_pack_1_untagged };

c_global const struct atype_info k5_atype_auth_pack_1 = { atype_tagged_thing, (sizeof(aux_type_auth_pack_1)), &aux_info_auth_pack_1 };

c_typedef krb5_auth_pack aux_type_auth_pack_2_untagged;

c_global static const struct offset_info aux_info_auth_pack_2_untagged = { (__builtin_offsetof(krb5_auth_pack, supportedCMSTypes) + 0 * ((sizeof((0 ? (aux_type_opt_ptr_seqof_algorithm_identifier *)0 : &(((krb5_auth_pack *)0)->supportedCMSTypes)))))), &k5_atype_opt_ptr_seqof_algorithm_identifier };

c_global const struct atype_info k5_atype_auth_pack_2_untagged = { atype_offset, (sizeof(aux_type_auth_pack_2_untagged)), &aux_info_auth_pack_2_untagged };

c_typedef aux_type_auth_pack_2_untagged aux_type_auth_pack_2;

c_global static const struct tagged_info aux_info_auth_pack_2 = { 2, CONTEXT_SPECIFIC, CONSTRUCTED, 0, &k5_atype_auth_pack_2_untagged };

c_global const struct atype_info k5_atype_auth_pack_2 = { atype_tagged_thing, (sizeof(aux_type_auth_pack_2)), &aux_info_auth_pack_2 };

c_typedef krb5_auth_pack aux_type_auth_pack_3_untagged;

c_global static const struct offset_info aux_info_auth_pack_3_untagged = { (__builtin_offsetof(krb5_auth_pack, clientDHNonce) + 0 * ((sizeof((0 ? (aux_type_opt_ostring_data *)0 : &(((krb5_auth_pack *)0)->clientDHNonce)))))), &k5_atype_opt_ostring_data };

c_global const struct atype_info k5_atype_auth_pack_3_untagged = { atype_offset, (sizeof(aux_type_auth_pack_3_untagged)), &aux_info_auth_pack_3_untagged };

c_typedef aux_type_auth_pack_3_untagged aux_type_auth_pack_3;

c_global static const struct tagged_info aux_info_auth_pack_3 = { 3, CONTEXT_SPECIFIC, CONSTRUCTED, 0, &k5_atype_auth_pack_3_untagged };

c_global const struct atype_info k5_atype_auth_pack_3 = { atype_tagged_thing, (sizeof(aux_type_auth_pack_3)), &aux_info_auth_pack_3 };

c_typedef krb5_auth_pack aux_type_auth_pack_4_untagged;

c_global static const struct offset_info aux_info_auth_pack_4_untagged = { (__builtin_offsetof(krb5_auth_pack, supportedKDFs) + 0 * ((sizeof((0 ? (aux_type_opt_ptr_supported_kdfs *)0 : &(((krb5_auth_pack *)0)->supportedKDFs)))))), &k5_atype_opt_ptr_supported_kdfs };

c_global const struct atype_info k5_atype_auth_pack_4_untagged = { atype_offset, (sizeof(aux_type_auth_pack_4_untagged)), &aux_info_auth_pack_4_untagged };

c_typedef aux_type_auth_pack_4_untagged aux_type_auth_pack_4;

c_global static const struct tagged_info aux_info_auth_pack_4 = { 4, CONTEXT_SPECIFIC, CONSTRUCTED, 0, &k5_atype_auth_pack_4_untagged };

c_global const struct atype_info k5_atype_auth_pack_4 = { atype_tagged_thing, (sizeof(aux_type_auth_pack_4)), &aux_info_auth_pack_4 };

c_global static const struct atype_info * auth_pack_fields[5] = { &k5_atype_auth_pack_0, &k5_atype_auth_pack_1, &k5_atype_auth_pack_2, &k5_atype_auth_pack_3, &k5_atype_auth_pack_4 };

c_typedef krb5_auth_pack aux_type_auth_pack;

c_global static const struct seq_info aux_seqinfo_auth_pack = { auth_pack_fields, (sizeof((auth_pack_fields))) / (sizeof((auth_pack_fields[0]))) };

c_global const struct atype_info k5_atype_auth_pack = { atype_sequence, (sizeof(krb5_auth_pack)), &aux_seqinfo_auth_pack };

c_typedef krb5_external_principal_identifier aux_type_extprinc_0_untagged;

c_global static const struct offset_info aux_info_extprinc_0_untagged = { (__builtin_offsetof(krb5_external_principal_identifier, subjectName) + 0 * ((sizeof((0 ? (aux_type_opt_ostring_data *)0 : &(((krb5_external_principal_identifier *)0)->subjectName)))))), &k5_atype_opt_ostring_data };

c_global const struct atype_info k5_atype_extprinc_0_untagged = { atype_offset, (sizeof(aux_type_extprinc_0_untagged)), &aux_info_extprinc_0_untagged };

c_typedef aux_type_extprinc_0_untagged aux_type_extprinc_0;

c_global static const struct tagged_info aux_info_extprinc_0 = { 0, CONTEXT_SPECIFIC, CONSTRUCTED, 1, &k5_atype_extprinc_0_untagged };

c_global const struct atype_info k5_atype_extprinc_0 = { atype_tagged_thing, (sizeof(aux_type_extprinc_0)), &aux_info_extprinc_0 };

c_typedef krb5_external_principal_identifier aux_type_extprinc_1_untagged;

c_global static const struct offset_info aux_info_extprinc_1_untagged = { (__builtin_offsetof(krb5_external_principal_identifier, issuerAndSerialNumber) + 0 * ((sizeof((0 ? (aux_type_opt_ostring_data *)0 : &(((krb5_external_principal_identifier *)0)->issuerAndSerialNumber)))))), &k5_atype_opt_ostring_data };

c_global const struct atype_info k5_atype_extprinc_1_untagged = { atype_offset, (sizeof(aux_type_extprinc_1_untagged)), &aux_info_extprinc_1_untagged };

c_typedef aux_type_extprinc_1_untagged aux_type_extprinc_1;

c_global static const struct tagged_info aux_info_extprinc_1 = { 1, CONTEXT_SPECIFIC, CONSTRUCTED, 1, &k5_atype_extprinc_1_untagged };

c_global const struct atype_info k5_atype_extprinc_1 = { atype_tagged_thing, (sizeof(aux_type_extprinc_1)), &aux_info_extprinc_1 };

c_typedef krb5_external_principal_identifier aux_type_extprinc_2_untagged;

c_global static const struct offset_info aux_info_extprinc_2_untagged = { (__builtin_offsetof(krb5_external_principal_identifier, subjectKeyIdentifier) + 0 * ((sizeof((0 ? (aux_type_opt_ostring_data *)0 : &(((krb5_external_principal_identifier *)0)->subjectKeyIdentifier)))))), &k5_atype_opt_ostring_data };

c_global const struct atype_info k5_atype_extprinc_2_untagged = { atype_offset, (sizeof(aux_type_extprinc_2_untagged)), &aux_info_extprinc_2_untagged };

c_typedef aux_type_extprinc_2_untagged aux_type_extprinc_2;

c_global static const struct tagged_info aux_info_extprinc_2 = { 2, CONTEXT_SPECIFIC, CONSTRUCTED, 1, &k5_atype_extprinc_2_untagged };

c_global const struct atype_info k5_atype_extprinc_2 = { atype_tagged_thing, (sizeof(aux_type_extprinc_2)), &aux_info_extprinc_2 };

c_global static const struct atype_info * external_principal_identifier_fields[3] = { &k5_atype_extprinc_0, &k5_atype_extprinc_1, &k5_atype_extprinc_2 };

c_typedef krb5_external_principal_identifier aux_type_external_principal_identifier;

c_global static const struct seq_info aux_seqinfo_external_principal_identifier = { external_principal_identifier_fields, (sizeof((external_principal_identifier_fields))) / (sizeof((external_principal_identifier_fields[0]))) };

c_global const struct atype_info k5_atype_external_principal_identifier = { atype_sequence, (sizeof(krb5_external_principal_identifier)), &aux_seqinfo_external_principal_identifier };

c_typedef aux_type_external_principal_identifier * aux_type_external_principal_identifier_ptr;

c_fn static void * aux_loadptr_external_principal_identifier_ptr(const void * p) {
  return *(aux_type_external_principal_identifier_ptr *)p;
}

c_fn static void aux_storeptr_external_principal_identifier_ptr(void * ptr, void * val) {
  *(aux_type_external_principal_identifier_ptr *)val = ptr;
}

c_global static const struct ptr_info aux_info_external_principal_identifier_ptr = { aux_loadptr_external_principal_identifier_ptr, aux_storeptr_external_principal_identifier_ptr, &k5_atype_external_principal_identifier };

c_global const struct atype_info k5_atype_external_principal_identifier_ptr = { atype_ptr, (sizeof(aux_type_external_principal_identifier_ptr)), &aux_info_external_principal_identifier_ptr };

c_typedef aux_type_external_principal_identifier_ptr aux_type_seqof_external_principal_identifier;

c_global const struct atype_info k5_atype_seqof_external_principal_identifier = { atype_nullterm_sequence_of, (sizeof(aux_type_seqof_external_principal_identifier)), &k5_atype_external_principal_identifier_ptr };

c_typedef aux_type_seqof_external_principal_identifier * aux_type_ptr_seqof_external_principal_identifier;

c_fn static void * aux_loadptr_ptr_seqof_external_principal_identifier(const void * p) {
  return *(aux_type_ptr_seqof_external_principal_identifier *)p;
}

c_fn static void aux_storeptr_ptr_seqof_external_principal_identifier(void * ptr, void * val) {
  *(aux_type_ptr_seqof_external_principal_identifier *)val = ptr;
}

c_global static const struct ptr_info aux_info_ptr_seqof_external_principal_identifier = { aux_loadptr_ptr_seqof_external_principal_identifier, aux_storeptr_ptr_seqof_external_principal_identifier, &k5_atype_seqof_external_principal_identifier };

c_global const struct atype_info k5_atype_ptr_seqof_external_principal_identifier = { atype_ptr, (sizeof(aux_type_ptr_seqof_external_principal_identifier)), &aux_info_ptr_seqof_external_principal_identifier };

c_fn static int aux_present_opt_ptr_seqof_external_principal_identifier(const void * p) {
  return *(aux_type_ptr_seqof_external_principal_identifier *)p != 0;
}

c_typedef aux_type_ptr_seqof_external_principal_identifier aux_type_opt_ptr_seqof_external_principal_identifier;

c_global static const struct optional_info aux_info_opt_ptr_seqof_external_principal_identifier = { aux_present_opt_ptr_seqof_external_principal_identifier, ((void *)0), &k5_atype_ptr_seqof_external_principal_identifier };

c_global const struct atype_info k5_atype_opt_ptr_seqof_external_principal_identifier = { atype_optional, (sizeof(aux_type_opt_ptr_seqof_external_principal_identifier)), &aux_info_opt_ptr_seqof_external_principal_identifier };

c_typedef krb5_pa_pk_as_req aux_type_pa_pk_as_req_0_untagged;

c_global static const struct offset_info aux_info_pa_pk_as_req_0_untagged = { (__builtin_offsetof(krb5_pa_pk_as_req, signedAuthPack) + 0 * ((sizeof((0 ? (aux_type_ostring_data *)0 : &(((krb5_pa_pk_as_req *)0)->signedAuthPack)))))), &k5_atype_ostring_data };

c_global const struct atype_info k5_atype_pa_pk_as_req_0_untagged = { atype_offset, (sizeof(aux_type_pa_pk_as_req_0_untagged)), &aux_info_pa_pk_as_req_0_untagged };

c_typedef aux_type_pa_pk_as_req_0_untagged aux_type_pa_pk_as_req_0;

c_global static const struct tagged_info aux_info_pa_pk_as_req_0 = { 0, CONTEXT_SPECIFIC, CONSTRUCTED, 1, &k5_atype_pa_pk_as_req_0_untagged };

c_global const struct atype_info k5_atype_pa_pk_as_req_0 = { atype_tagged_thing, (sizeof(aux_type_pa_pk_as_req_0)), &aux_info_pa_pk_as_req_0 };

c_typedef krb5_pa_pk_as_req aux_type_pa_pk_as_req_1_untagged;

c_global static const struct offset_info aux_info_pa_pk_as_req_1_untagged = { (__builtin_offsetof(krb5_pa_pk_as_req, trustedCertifiers) + 0 * ((sizeof((0 ? (aux_type_opt_ptr_seqof_external_principal_identifier *)0 : &(((krb5_pa_pk_as_req *)0)->trustedCertifiers)))))), &k5_atype_opt_ptr_seqof_external_principal_identifier };

c_global const struct atype_info k5_atype_pa_pk_as_req_1_untagged = { atype_offset, (sizeof(aux_type_pa_pk_as_req_1_untagged)), &aux_info_pa_pk_as_req_1_untagged };

c_typedef aux_type_pa_pk_as_req_1_untagged aux_type_pa_pk_as_req_1;

c_global static const struct tagged_info aux_info_pa_pk_as_req_1 = { 1, CONTEXT_SPECIFIC, CONSTRUCTED, 0, &k5_atype_pa_pk_as_req_1_untagged };

c_global const struct atype_info k5_atype_pa_pk_as_req_1 = { atype_tagged_thing, (sizeof(aux_type_pa_pk_as_req_1)), &aux_info_pa_pk_as_req_1 };

c_typedef krb5_pa_pk_as_req aux_type_pa_pk_as_req_2_untagged;

c_global static const struct offset_info aux_info_pa_pk_as_req_2_untagged = { (__builtin_offsetof(krb5_pa_pk_as_req, kdcPkId) + 0 * ((sizeof((0 ? (aux_type_opt_ostring_data *)0 : &(((krb5_pa_pk_as_req *)0)->kdcPkId)))))), &k5_atype_opt_ostring_data };

c_global const struct atype_info k5_atype_pa_pk_as_req_2_untagged = { atype_offset, (sizeof(aux_type_pa_pk_as_req_2_untagged)), &aux_info_pa_pk_as_req_2_untagged };

c_typedef aux_type_pa_pk_as_req_2_untagged aux_type_pa_pk_as_req_2;

c_global static const struct tagged_info aux_info_pa_pk_as_req_2 = { 2, CONTEXT_SPECIFIC, CONSTRUCTED, 1, &k5_atype_pa_pk_as_req_2_untagged };

c_global const struct atype_info k5_atype_pa_pk_as_req_2 = { atype_tagged_thing, (sizeof(aux_type_pa_pk_as_req_2)), &aux_info_pa_pk_as_req_2 };

c_global static const struct atype_info * pa_pk_as_req_fields[3] = { &k5_atype_pa_pk_as_req_0, &k5_atype_pa_pk_as_req_1, &k5_atype_pa_pk_as_req_2 };

c_typedef krb5_pa_pk_as_req aux_type_pa_pk_as_req;

c_global static const struct seq_info aux_seqinfo_pa_pk_as_req = { pa_pk_as_req_fields, (sizeof((pa_pk_as_req_fields))) / (sizeof((pa_pk_as_req_fields[0]))) };

c_global const struct atype_info k5_atype_pa_pk_as_req = { atype_sequence, (sizeof(krb5_pa_pk_as_req)), &aux_seqinfo_pa_pk_as_req };

c_typedef krb5_dh_rep_info aux_type_dh_rep_info_0_untagged;

c_global static const struct offset_info aux_info_dh_rep_info_0_untagged = { (__builtin_offsetof(krb5_dh_rep_info, dhSignedData) + 0 * ((sizeof((0 ? (aux_type_ostring_data *)0 : &(((krb5_dh_rep_info *)0)->dhSignedData)))))), &k5_atype_ostring_data };

c_global const struct atype_info k5_atype_dh_rep_info_0_untagged = { atype_offset, (sizeof(aux_type_dh_rep_info_0_untagged)), &aux_info_dh_rep_info_0_untagged };

c_typedef aux_type_dh_rep_info_0_untagged aux_type_dh_rep_info_0;

c_global static const struct tagged_info aux_info_dh_rep_info_0 = { 0, CONTEXT_SPECIFIC, CONSTRUCTED, 1, &k5_atype_dh_rep_info_0_untagged };

c_global const struct atype_info k5_atype_dh_rep_info_0 = { atype_tagged_thing, (sizeof(aux_type_dh_rep_info_0)), &aux_info_dh_rep_info_0 };

c_typedef krb5_dh_rep_info aux_type_dh_rep_info_1_untagged;

c_global static const struct offset_info aux_info_dh_rep_info_1_untagged = { (__builtin_offsetof(krb5_dh_rep_info, serverDHNonce) + 0 * ((sizeof((0 ? (aux_type_opt_ostring_data *)0 : &(((krb5_dh_rep_info *)0)->serverDHNonce)))))), &k5_atype_opt_ostring_data };

c_global const struct atype_info k5_atype_dh_rep_info_1_untagged = { atype_offset, (sizeof(aux_type_dh_rep_info_1_untagged)), &aux_info_dh_rep_info_1_untagged };

c_typedef aux_type_dh_rep_info_1_untagged aux_type_dh_rep_info_1;

c_global static const struct tagged_info aux_info_dh_rep_info_1 = { 1, CONTEXT_SPECIFIC, CONSTRUCTED, 0, &k5_atype_dh_rep_info_1_untagged };

c_global const struct atype_info k5_atype_dh_rep_info_1 = { atype_tagged_thing, (sizeof(aux_type_dh_rep_info_1)), &aux_info_dh_rep_info_1 };

c_typedef krb5_dh_rep_info aux_type_dh_rep_info_2_untagged;

c_global static const struct offset_info aux_info_dh_rep_info_2_untagged = { (__builtin_offsetof(krb5_dh_rep_info, kdfID) + 0 * ((sizeof((0 ? (aux_type_opt_ptr_kdf_alg_id *)0 : &(((krb5_dh_rep_info *)0)->kdfID)))))), &k5_atype_opt_ptr_kdf_alg_id };

c_global const struct atype_info k5_atype_dh_rep_info_2_untagged = { atype_offset, (sizeof(aux_type_dh_rep_info_2_untagged)), &aux_info_dh_rep_info_2_untagged };

c_typedef aux_type_dh_rep_info_2_untagged aux_type_dh_rep_info_2;

c_global static const struct tagged_info aux_info_dh_rep_info_2 = { 2, CONTEXT_SPECIFIC, CONSTRUCTED, 0, &k5_atype_dh_rep_info_2_untagged };

c_global const struct atype_info k5_atype_dh_rep_info_2 = { atype_tagged_thing, (sizeof(aux_type_dh_rep_info_2)), &aux_info_dh_rep_info_2 };

c_global static const struct atype_info * dh_rep_info_fields[3] = { &k5_atype_dh_rep_info_0, &k5_atype_dh_rep_info_1, &k5_atype_dh_rep_info_2 };

c_typedef krb5_dh_rep_info aux_type_dh_rep_info;

c_global static const struct seq_info aux_seqinfo_dh_rep_info = { dh_rep_info_fields, (sizeof((dh_rep_info_fields))) / (sizeof((dh_rep_info_fields[0]))) };

c_global const struct atype_info k5_atype_dh_rep_info = { atype_sequence, (sizeof(krb5_dh_rep_info)), &aux_seqinfo_dh_rep_info };

c_typedef krb5_kdc_dh_key_info aux_type_dh_key_0_untagged;

c_global static const struct offset_info aux_info_dh_key_0_untagged = { (__builtin_offsetof(krb5_kdc_dh_key_info, subjectPublicKey) + 0 * ((sizeof((0 ? (aux_type_bitstring_data *)0 : &(((krb5_kdc_dh_key_info *)0)->subjectPublicKey)))))), &k5_atype_bitstring_data };

c_global const struct atype_info k5_atype_dh_key_0_untagged = { atype_offset, (sizeof(aux_type_dh_key_0_untagged)), &aux_info_dh_key_0_untagged };

c_typedef aux_type_dh_key_0_untagged aux_type_dh_key_0;

c_global static const struct tagged_info aux_info_dh_key_0 = { 0, CONTEXT_SPECIFIC, CONSTRUCTED, 0, &k5_atype_dh_key_0_untagged };

c_global const struct atype_info k5_atype_dh_key_0 = { atype_tagged_thing, (sizeof(aux_type_dh_key_0)), &aux_info_dh_key_0 };

c_typedef krb5_kdc_dh_key_info aux_type_dh_key_1_untagged;

c_global static const struct offset_info aux_info_dh_key_1_untagged = { (__builtin_offsetof(krb5_kdc_dh_key_info, nonce) + 0 * ((sizeof((0 ? (aux_type_int32 *)0 : &(((krb5_kdc_dh_key_info *)0)->nonce)))))), &k5_atype_int32 };

c_global const struct atype_info k5_atype_dh_key_1_untagged = { atype_offset, (sizeof(aux_type_dh_key_1_untagged)), &aux_info_dh_key_1_untagged };

c_typedef aux_type_dh_key_1_untagged aux_type_dh_key_1;

c_global static const struct tagged_info aux_info_dh_key_1 = { 1, CONTEXT_SPECIFIC, CONSTRUCTED, 0, &k5_atype_dh_key_1_untagged };

c_global const struct atype_info k5_atype_dh_key_1 = { atype_tagged_thing, (sizeof(aux_type_dh_key_1)), &aux_info_dh_key_1 };

c_typedef krb5_kdc_dh_key_info aux_type_dh_key_2_untagged;

c_global static const struct offset_info aux_info_dh_key_2_untagged = { (__builtin_offsetof(krb5_kdc_dh_key_info, dhKeyExpiration) + 0 * ((sizeof((0 ? (aux_type_opt_kerberos_time *)0 : &(((krb5_kdc_dh_key_info *)0)->dhKeyExpiration)))))), &k5_atype_opt_kerberos_time };

c_global const struct atype_info k5_atype_dh_key_2_untagged = { atype_offset, (sizeof(aux_type_dh_key_2_untagged)), &aux_info_dh_key_2_untagged };

c_typedef aux_type_dh_key_2_untagged aux_type_dh_key_2;

c_global static const struct tagged_info aux_info_dh_key_2 = { 2, CONTEXT_SPECIFIC, CONSTRUCTED, 0, &k5_atype_dh_key_2_untagged };

c_global const struct atype_info k5_atype_dh_key_2 = { atype_tagged_thing, (sizeof(aux_type_dh_key_2)), &aux_info_dh_key_2 };

c_global static const struct atype_info * kdc_dh_key_info_fields[3] = { &k5_atype_dh_key_0, &k5_atype_dh_key_1, &k5_atype_dh_key_2 };

c_typedef krb5_kdc_dh_key_info aux_type_kdc_dh_key_info;

c_global static const struct seq_info aux_seqinfo_kdc_dh_key_info = { kdc_dh_key_info_fields, (sizeof((kdc_dh_key_info_fields))) / (sizeof((kdc_dh_key_info_fields[0]))) };

c_global const struct atype_info k5_atype_kdc_dh_key_info = { atype_sequence, (sizeof(krb5_kdc_dh_key_info)), &aux_seqinfo_kdc_dh_key_info };

c_typedef krb5_reply_key_pack aux_type_reply_key_pack_0_untagged;

c_global static const struct offset_info aux_info_reply_key_pack_0_untagged = { (__builtin_offsetof(krb5_reply_key_pack, replyKey) + 0 * ((sizeof((0 ? (aux_type_encryption_key *)0 : &(((krb5_reply_key_pack *)0)->replyKey)))))), &k5_atype_encryption_key };

c_global const struct atype_info k5_atype_reply_key_pack_0_untagged = { atype_offset, (sizeof(aux_type_reply_key_pack_0_untagged)), &aux_info_reply_key_pack_0_untagged };

c_typedef aux_type_reply_key_pack_0_untagged aux_type_reply_key_pack_0;

c_global static const struct tagged_info aux_info_reply_key_pack_0 = { 0, CONTEXT_SPECIFIC, CONSTRUCTED, 0, &k5_atype_reply_key_pack_0_untagged };

c_global const struct atype_info k5_atype_reply_key_pack_0 = { atype_tagged_thing, (sizeof(aux_type_reply_key_pack_0)), &aux_info_reply_key_pack_0 };

c_typedef krb5_reply_key_pack aux_type_reply_key_pack_1_untagged;

c_global static const struct offset_info aux_info_reply_key_pack_1_untagged = { (__builtin_offsetof(krb5_reply_key_pack, asChecksum) + 0 * ((sizeof((0 ? (aux_type_checksum *)0 : &(((krb5_reply_key_pack *)0)->asChecksum)))))), &k5_atype_checksum };

c_global const struct atype_info k5_atype_reply_key_pack_1_untagged = { atype_offset, (sizeof(aux_type_reply_key_pack_1_untagged)), &aux_info_reply_key_pack_1_untagged };

c_typedef aux_type_reply_key_pack_1_untagged aux_type_reply_key_pack_1;

c_global static const struct tagged_info aux_info_reply_key_pack_1 = { 1, CONTEXT_SPECIFIC, CONSTRUCTED, 0, &k5_atype_reply_key_pack_1_untagged };

c_global const struct atype_info k5_atype_reply_key_pack_1 = { atype_tagged_thing, (sizeof(aux_type_reply_key_pack_1)), &aux_info_reply_key_pack_1 };

c_global static const struct atype_info * reply_key_pack_fields[2] = { &k5_atype_reply_key_pack_0, &k5_atype_reply_key_pack_1 };

c_typedef krb5_reply_key_pack aux_type_reply_key_pack;

c_global static const struct seq_info aux_seqinfo_reply_key_pack = { reply_key_pack_fields, (sizeof((reply_key_pack_fields))) / (sizeof((reply_key_pack_fields[0]))) };

c_global const struct atype_info k5_atype_reply_key_pack = { atype_sequence, (sizeof(krb5_reply_key_pack)), &aux_seqinfo_reply_key_pack };

c_typedef aux_type_dh_rep_info aux_type_pa_pk_as_rep_0;

c_global static const struct tagged_info aux_info_pa_pk_as_rep_0 = { 0, CONTEXT_SPECIFIC, CONSTRUCTED, 0, &k5_atype_dh_rep_info };

c_global const struct atype_info k5_atype_pa_pk_as_rep_0 = { atype_tagged_thing, (sizeof(aux_type_pa_pk_as_rep_0)), &aux_info_pa_pk_as_rep_0 };

c_typedef aux_type_ostring_data aux_type_pa_pk_as_rep_1;

c_global static const struct tagged_info aux_info_pa_pk_as_rep_1 = { 1, CONTEXT_SPECIFIC, CONSTRUCTED, 1, &k5_atype_ostring_data };

c_global const struct atype_info k5_atype_pa_pk_as_rep_1 = { atype_tagged_thing, (sizeof(aux_type_pa_pk_as_rep_1)), &aux_info_pa_pk_as_rep_1 };

c_global static const struct atype_info * pa_pk_as_rep_alternatives[2] = { &k5_atype_pa_pk_as_rep_0, &k5_atype_pa_pk_as_rep_1 };

c_typedef union krb5_pa_pk_as_rep_choices aux_ptrtype_pa_pk_as_rep_choice;

c_typedef enum krb5_pa_pk_as_rep_selection aux_counttype_pa_pk_as_rep_choice;

c_global static const struct choice_info aux_info_pa_pk_as_rep_choice = { pa_pk_as_rep_alternatives, (sizeof((pa_pk_as_rep_alternatives))) / (sizeof((pa_pk_as_rep_alternatives[0]))) };

c_global const struct cntype_info k5_cntype_pa_pk_as_rep_choice = { cntype_choice, &aux_info_pa_pk_as_rep_choice };

c_typedef krb5_pa_pk_as_rep aux_type_pa_pk_as_rep;

c_global const struct counted_info aux_info_pa_pk_as_rep = { (__builtin_offsetof(krb5_pa_pk_as_rep, u) + 0 * ((sizeof((0 ? (aux_ptrtype_pa_pk_as_rep_choice *)0 : &(((krb5_pa_pk_as_rep *)0)->u)))))), (__builtin_offsetof(krb5_pa_pk_as_rep, choice) + 0 * ((sizeof((0 ? (aux_counttype_pa_pk_as_rep_choice *)0 : &(((krb5_pa_pk_as_rep *)0)->choice)))))), 1, (sizeof((((krb5_pa_pk_as_rep *)0)->choice))), &k5_cntype_pa_pk_as_rep_choice };

c_global const struct atype_info k5_atype_pa_pk_as_rep = { atype_counted, (sizeof(krb5_pa_pk_as_rep)), &aux_info_pa_pk_as_rep };

c_fn krb5_error_code encode_krb5_pa_pk_as_req(const aux_type_pa_pk_as_req * rep, krb5_data * * code_out) {
  return k5_asn1_full_encode(rep, &k5_atype_pa_pk_as_req, code_out);
}

c_global extern int dummy;

c_fn krb5_error_code decode_krb5_pa_pk_as_req(const krb5_data * code, aux_type_pa_pk_as_req * * rep_out) {
  krb5_error_code ret;
  void * rep;
  *rep_out = ((void *)0);
  ret = k5_asn1_full_decode(code, &k5_atype_pa_pk_as_req, &rep);
  if (ret)
    return ret;
  *rep_out = rep;
  return 0;
}

c_global extern int dummy;

c_fn krb5_error_code encode_krb5_pa_pk_as_rep(const aux_type_pa_pk_as_rep * rep, krb5_data * * code_out) {
  return k5_asn1_full_encode(rep, &k5_atype_pa_pk_as_rep, code_out);
}

c_global extern int dummy;

c_fn krb5_error_code decode_krb5_pa_pk_as_rep(const krb5_data * code, aux_type_pa_pk_as_rep * * rep_out) {
  krb5_error_code ret;
  void * rep;
  *rep_out = ((void *)0);
  ret = k5_asn1_full_decode(code, &k5_atype_pa_pk_as_rep, &rep);
  if (ret)
    return ret;
  *rep_out = rep;
  return 0;
}

c_global extern int dummy;

c_fn krb5_error_code encode_krb5_auth_pack(const aux_type_auth_pack * rep, krb5_data * * code_out) {
  return k5_asn1_full_encode(rep, &k5_atype_auth_pack, code_out);
}

c_global extern int dummy;

c_fn krb5_error_code decode_krb5_auth_pack(const krb5_data * code, aux_type_auth_pack * * rep_out) {
  krb5_error_code ret;
  void * rep;
  *rep_out = ((void *)0);
  ret = k5_asn1_full_decode(code, &k5_atype_auth_pack, &rep);
  if (ret)
    return ret;
  *rep_out = rep;
  return 0;
}

c_global extern int dummy;

c_fn krb5_error_code encode_krb5_kdc_dh_key_info(const aux_type_kdc_dh_key_info * rep, krb5_data * * code_out) {
  return k5_asn1_full_encode(rep, &k5_atype_kdc_dh_key_info, code_out);
}

c_global extern int dummy;

c_fn krb5_error_code decode_krb5_kdc_dh_key_info(const krb5_data * code, aux_type_kdc_dh_key_info * * rep_out) {
  krb5_error_code ret;
  void * rep;
  *rep_out = ((void *)0);
  ret = k5_asn1_full_decode(code, &k5_atype_kdc_dh_key_info, &rep);
  if (ret)
    return ret;
  *rep_out = rep;
  return 0;
}

c_global extern int dummy;

c_fn krb5_error_code encode_krb5_reply_key_pack(const aux_type_reply_key_pack * rep, krb5_data * * code_out) {
  return k5_asn1_full_encode(rep, &k5_atype_reply_key_pack, code_out);
}

c_global extern int dummy;

c_fn krb5_error_code decode_krb5_reply_key_pack(const krb5_data * code, aux_type_reply_key_pack * * rep_out) {
  krb5_error_code ret;
  void * rep;
  *rep_out = ((void *)0);
  ret = k5_asn1_full_decode(code, &k5_atype_reply_key_pack, &rep);
  if (ret)
    return ret;
  *rep_out = rep;
  return 0;
}

c_global extern int dummy;

c_fn krb5_error_code encode_krb5_td_trusted_certifiers(const aux_type_seqof_external_principal_identifier * rep, krb5_data * * code_out) {
  return k5_asn1_full_encode(rep, &k5_atype_seqof_external_principal_identifier, code_out);
}

c_global extern int dummy;

c_fn krb5_error_code decode_krb5_td_trusted_certifiers(const krb5_data * code, aux_type_seqof_external_principal_identifier * * rep_out) {
  krb5_error_code ret;
  void * rep;
  *rep_out = ((void *)0);
  ret = k5_asn1_full_decode(code, &k5_atype_seqof_external_principal_identifier, &rep);
  if (ret)
    return ret;
  *rep_out = rep;
  return 0;
}

c_global extern int dummy;

c_fn krb5_error_code encode_krb5_td_dh_parameters(const aux_type_seqof_algorithm_identifier * rep, krb5_data * * code_out) {
  return k5_asn1_full_encode(rep, &k5_atype_seqof_algorithm_identifier, code_out);
}

c_global extern int dummy;

c_fn krb5_error_code decode_krb5_td_dh_parameters(const krb5_data * code, aux_type_seqof_algorithm_identifier * * rep_out) {
  krb5_error_code ret;
  void * rep;
  *rep_out = ((void *)0);
  ret = k5_asn1_full_decode(code, &k5_atype_seqof_algorithm_identifier, &rep);
  if (ret)
    return ret;
  *rep_out = rep;
  return 0;
}

c_global extern int dummy;

c_fn krb5_error_code decode_krb5_principal_name(const krb5_data * code, aux_type_pkinit_krb5_principal_name_data * * rep_out) {
  krb5_error_code ret;
  void * rep;
  *rep_out = ((void *)0);
  ret = k5_asn1_full_decode(code, &k5_atype_pkinit_krb5_principal_name_data, &rep);
  if (ret)
    return ret;
  *rep_out = rep;
  return 0;
}

c_global extern int dummy;

c_typedef krb5_pa_data aux_type_typed_data_0_untagged;

c_global static const struct offset_info aux_info_typed_data_0_untagged = { (__builtin_offsetof(krb5_pa_data, pa_type) + 0 * ((sizeof((0 ? (aux_type_int32 *)0 : &(((krb5_pa_data *)0)->pa_type)))))), &k5_atype_int32 };

c_global const struct atype_info k5_atype_typed_data_0_untagged = { atype_offset, (sizeof(aux_type_typed_data_0_untagged)), &aux_info_typed_data_0_untagged };

c_typedef aux_type_typed_data_0_untagged aux_type_typed_data_0;

c_global static const struct tagged_info aux_info_typed_data_0 = { 0, CONTEXT_SPECIFIC, CONSTRUCTED, 0, &k5_atype_typed_data_0_untagged };

c_global const struct atype_info k5_atype_typed_data_0 = { atype_tagged_thing, (sizeof(aux_type_typed_data_0)), &aux_info_typed_data_0 };

c_typedef krb5_pa_data aux_type_typed_data_1_untagged;

c_global const struct counted_info aux_info_typed_data_1_untagged = { (__builtin_offsetof(krb5_pa_data, contents) + 0 * ((sizeof((0 ? (aux_ptrtype_octetstring *)0 : &(((krb5_pa_data *)0)->contents)))))), (__builtin_offsetof(krb5_pa_data, length) + 0 * ((sizeof((0 ? (aux_counttype_octetstring *)0 : &(((krb5_pa_data *)0)->length)))))), 0, (sizeof((((krb5_pa_data *)0)->length))), &k5_cntype_octetstring };

c_global const struct atype_info k5_atype_typed_data_1_untagged = { atype_counted, (sizeof(krb5_pa_data)), &aux_info_typed_data_1_untagged };

c_typedef aux_type_typed_data_1_untagged aux_type_typed_data_1;

c_global static const struct tagged_info aux_info_typed_data_1 = { 1, CONTEXT_SPECIFIC, CONSTRUCTED, 0, &k5_atype_typed_data_1_untagged };

c_global const struct atype_info k5_atype_typed_data_1 = { atype_tagged_thing, (sizeof(aux_type_typed_data_1)), &aux_info_typed_data_1 };

c_global static const struct atype_info * typed_data_fields[2] = { &k5_atype_typed_data_0, &k5_atype_typed_data_1 };

c_typedef krb5_pa_data aux_type_typed_data;

c_global static const struct seq_info aux_seqinfo_typed_data = { typed_data_fields, (sizeof((typed_data_fields))) / (sizeof((typed_data_fields[0]))) };

c_global const struct atype_info k5_atype_typed_data = { atype_sequence, (sizeof(krb5_pa_data)), &aux_seqinfo_typed_data };

c_typedef aux_type_typed_data * aux_type_typed_data_ptr;

c_fn static void * aux_loadptr_typed_data_ptr(const void * p) {
  return *(aux_type_typed_data_ptr *)p;
}

c_fn static void aux_storeptr_typed_data_ptr(void * ptr, void * val) {
  *(aux_type_typed_data_ptr *)val = ptr;
}

c_global static const struct ptr_info aux_info_typed_data_ptr = { aux_loadptr_typed_data_ptr, aux_storeptr_typed_data_ptr, &k5_atype_typed_data };

c_global const struct atype_info k5_atype_typed_data_ptr = { atype_ptr, (sizeof(aux_type_typed_data_ptr)), &aux_info_typed_data_ptr };

c_typedef aux_type_typed_data_ptr aux_type_seqof_typed_data;

c_global const struct atype_info k5_atype_seqof_typed_data = { atype_nullterm_sequence_of, (sizeof(aux_type_seqof_typed_data)), &k5_atype_typed_data_ptr };

c_fn krb5_error_code encode_krb5_typed_data(const aux_type_seqof_typed_data * rep, krb5_data * * code_out) {
  return k5_asn1_full_encode(rep, &k5_atype_seqof_typed_data, code_out);
}

c_global extern int dummy;

c_fn krb5_error_code decode_krb5_typed_data(const krb5_data * code, aux_type_seqof_typed_data * * rep_out) {
  krb5_error_code ret;
  void * rep;
  *rep_out = ((void *)0);
  ret = k5_asn1_full_decode(code, &k5_atype_seqof_typed_data, &rep);
  if (ret)
    return ret;
  *rep_out = rep;
  return 0;
}

c_global extern int dummy;

c_typedef krb5_otp_tokeninfo aux_type_tokinfo_0_untagged;

c_global static const struct offset_info aux_info_tokinfo_0_untagged = { (__builtin_offsetof(krb5_otp_tokeninfo, flags) + 0 * ((sizeof((0 ? (aux_type_krb5_flags *)0 : &(((krb5_otp_tokeninfo *)0)->flags)))))), &k5_atype_krb5_flags };

c_global const struct atype_info k5_atype_tokinfo_0_untagged = { atype_offset, (sizeof(aux_type_tokinfo_0_untagged)), &aux_info_tokinfo_0_untagged };

c_typedef aux_type_tokinfo_0_untagged aux_type_tokinfo_0;

c_global static const struct tagged_info aux_info_tokinfo_0 = { 0, CONTEXT_SPECIFIC, CONSTRUCTED, 1, &k5_atype_tokinfo_0_untagged };

c_global const struct atype_info k5_atype_tokinfo_0 = { atype_tagged_thing, (sizeof(aux_type_tokinfo_0)), &aux_info_tokinfo_0 };

c_typedef krb5_otp_tokeninfo aux_type_tokinfo_1_untagged;

c_global static const struct offset_info aux_info_tokinfo_1_untagged = { (__builtin_offsetof(krb5_otp_tokeninfo, vendor) + 0 * ((sizeof((0 ? (aux_type_opt_utf8_data *)0 : &(((krb5_otp_tokeninfo *)0)->vendor)))))), &k5_atype_opt_utf8_data };

c_global const struct atype_info k5_atype_tokinfo_1_untagged = { atype_offset, (sizeof(aux_type_tokinfo_1_untagged)), &aux_info_tokinfo_1_untagged };

c_typedef aux_type_tokinfo_1_untagged aux_type_tokinfo_1;

c_global static const struct tagged_info aux_info_tokinfo_1 = { 1, CONTEXT_SPECIFIC, CONSTRUCTED, 1, &k5_atype_tokinfo_1_untagged };

c_global const struct atype_info k5_atype_tokinfo_1 = { atype_tagged_thing, (sizeof(aux_type_tokinfo_1)), &aux_info_tokinfo_1 };

c_typedef krb5_otp_tokeninfo aux_type_tokinfo_2_untagged;

c_global static const struct offset_info aux_info_tokinfo_2_untagged = { (__builtin_offsetof(krb5_otp_tokeninfo, challenge) + 0 * ((sizeof((0 ? (aux_type_opt_ostring_data *)0 : &(((krb5_otp_tokeninfo *)0)->challenge)))))), &k5_atype_opt_ostring_data };

c_global const struct atype_info k5_atype_tokinfo_2_untagged = { atype_offset, (sizeof(aux_type_tokinfo_2_untagged)), &aux_info_tokinfo_2_untagged };

c_typedef aux_type_tokinfo_2_untagged aux_type_tokinfo_2;

c_global static const struct tagged_info aux_info_tokinfo_2 = { 2, CONTEXT_SPECIFIC, CONSTRUCTED, 1, &k5_atype_tokinfo_2_untagged };

c_global const struct atype_info k5_atype_tokinfo_2 = { atype_tagged_thing, (sizeof(aux_type_tokinfo_2)), &aux_info_tokinfo_2 };

c_typedef krb5_otp_tokeninfo aux_type_tokinfo_3_untagged;

c_global static const struct offset_info aux_info_tokinfo_3_untagged = { (__builtin_offsetof(krb5_otp_tokeninfo, length) + 0 * ((sizeof((0 ? (aux_type_opt_int32_minus1 *)0 : &(((krb5_otp_tokeninfo *)0)->length)))))), &k5_atype_opt_int32_minus1 };

c_global const struct atype_info k5_atype_tokinfo_3_untagged = { atype_offset, (sizeof(aux_type_tokinfo_3_untagged)), &aux_info_tokinfo_3_untagged };

c_typedef aux_type_tokinfo_3_untagged aux_type_tokinfo_3;

c_global static const struct tagged_info aux_info_tokinfo_3 = { 3, CONTEXT_SPECIFIC, CONSTRUCTED, 1, &k5_atype_tokinfo_3_untagged };

c_global const struct atype_info k5_atype_tokinfo_3 = { atype_tagged_thing, (sizeof(aux_type_tokinfo_3)), &aux_info_tokinfo_3 };

c_typedef krb5_otp_tokeninfo aux_type_tokinfo_4_untagged;

c_global static const struct offset_info aux_info_tokinfo_4_untagged = { (__builtin_offsetof(krb5_otp_tokeninfo, format) + 0 * ((sizeof((0 ? (aux_type_opt_int32_minus1 *)0 : &(((krb5_otp_tokeninfo *)0)->format)))))), &k5_atype_opt_int32_minus1 };

c_global const struct atype_info k5_atype_tokinfo_4_untagged = { atype_offset, (sizeof(aux_type_tokinfo_4_untagged)), &aux_info_tokinfo_4_untagged };

c_typedef aux_type_tokinfo_4_untagged aux_type_tokinfo_4;

c_global static const struct tagged_info aux_info_tokinfo_4 = { 4, CONTEXT_SPECIFIC, CONSTRUCTED, 1, &k5_atype_tokinfo_4_untagged };

c_global const struct atype_info k5_atype_tokinfo_4 = { atype_tagged_thing, (sizeof(aux_type_tokinfo_4)), &aux_info_tokinfo_4 };

c_typedef krb5_otp_tokeninfo aux_type_tokinfo_5_untagged;

c_global static const struct offset_info aux_info_tokinfo_5_untagged = { (__builtin_offsetof(krb5_otp_tokeninfo, token_id) + 0 * ((sizeof((0 ? (aux_type_opt_ostring_data *)0 : &(((krb5_otp_tokeninfo *)0)->token_id)))))), &k5_atype_opt_ostring_data };

c_global const struct atype_info k5_atype_tokinfo_5_untagged = { atype_offset, (sizeof(aux_type_tokinfo_5_untagged)), &aux_info_tokinfo_5_untagged };

c_typedef aux_type_tokinfo_5_untagged aux_type_tokinfo_5;

c_global static const struct tagged_info aux_info_tokinfo_5 = { 5, CONTEXT_SPECIFIC, CONSTRUCTED, 1, &k5_atype_tokinfo_5_untagged };

c_global const struct atype_info k5_atype_tokinfo_5 = { atype_tagged_thing, (sizeof(aux_type_tokinfo_5)), &aux_info_tokinfo_5 };

c_typedef krb5_otp_tokeninfo aux_type_tokinfo_6_untagged;

c_global static const struct offset_info aux_info_tokinfo_6_untagged = { (__builtin_offsetof(krb5_otp_tokeninfo, alg_id) + 0 * ((sizeof((0 ? (aux_type_opt_utf8_data *)0 : &(((krb5_otp_tokeninfo *)0)->alg_id)))))), &k5_atype_opt_utf8_data };

c_global const struct atype_info k5_atype_tokinfo_6_untagged = { atype_offset, (sizeof(aux_type_tokinfo_6_untagged)), &aux_info_tokinfo_6_untagged };

c_typedef aux_type_tokinfo_6_untagged aux_type_tokinfo_6;

c_global static const struct tagged_info aux_info_tokinfo_6 = { 6, CONTEXT_SPECIFIC, CONSTRUCTED, 1, &k5_atype_tokinfo_6_untagged };

c_global const struct atype_info k5_atype_tokinfo_6 = { atype_tagged_thing, (sizeof(aux_type_tokinfo_6)), &aux_info_tokinfo_6 };

c_typedef krb5_otp_tokeninfo aux_type_tokinfo_7_untagged;

c_global static const struct offset_info aux_info_tokinfo_7_untagged = { (__builtin_offsetof(krb5_otp_tokeninfo, supported_hash_alg) + 0 * ((sizeof((0 ? (aux_type_opt_ptr_seqof_algorithm_identifier *)0 : &(((krb5_otp_tokeninfo *)0)->supported_hash_alg)))))), &k5_atype_opt_ptr_seqof_algorithm_identifier };

c_global const struct atype_info k5_atype_tokinfo_7_untagged = { atype_offset, (sizeof(aux_type_tokinfo_7_untagged)), &aux_info_tokinfo_7_untagged };

c_typedef aux_type_tokinfo_7_untagged aux_type_tokinfo_7;

c_global static const struct tagged_info aux_info_tokinfo_7 = { 7, CONTEXT_SPECIFIC, CONSTRUCTED, 1, &k5_atype_tokinfo_7_untagged };

c_global const struct atype_info k5_atype_tokinfo_7 = { atype_tagged_thing, (sizeof(aux_type_tokinfo_7)), &aux_info_tokinfo_7 };

c_typedef krb5_otp_tokeninfo aux_type_tokinfo_8_untagged;

c_global static const struct offset_info aux_info_tokinfo_8_untagged = { (__builtin_offsetof(krb5_otp_tokeninfo, iteration_count) + 0 * ((sizeof((0 ? (aux_type_opt_int32_minus1 *)0 : &(((krb5_otp_tokeninfo *)0)->iteration_count)))))), &k5_atype_opt_int32_minus1 };

c_global const struct atype_info k5_atype_tokinfo_8_untagged = { atype_offset, (sizeof(aux_type_tokinfo_8_untagged)), &aux_info_tokinfo_8_untagged };

c_typedef aux_type_tokinfo_8_untagged aux_type_tokinfo_8;

c_global static const struct tagged_info aux_info_tokinfo_8 = { 8, CONTEXT_SPECIFIC, CONSTRUCTED, 1, &k5_atype_tokinfo_8_untagged };

c_global const struct atype_info k5_atype_tokinfo_8 = { atype_tagged_thing, (sizeof(aux_type_tokinfo_8)), &aux_info_tokinfo_8 };

c_global static const struct atype_info * otp_tokeninfo_fields[9] = {
  &k5_atype_tokinfo_0, &k5_atype_tokinfo_1, &k5_atype_tokinfo_2, &k5_atype_tokinfo_3, &k5_atype_tokinfo_4, &k5_atype_tokinfo_5, &k5_atype_tokinfo_6, &k5_atype_tokinfo_7,
  &k5_atype_tokinfo_8
};

c_typedef krb5_otp_tokeninfo aux_type_otp_tokeninfo;

c_global static const struct seq_info aux_seqinfo_otp_tokeninfo = { otp_tokeninfo_fields, (sizeof((otp_tokeninfo_fields))) / (sizeof((otp_tokeninfo_fields[0]))) };

c_global const struct atype_info k5_atype_otp_tokeninfo = { atype_sequence, (sizeof(krb5_otp_tokeninfo)), &aux_seqinfo_otp_tokeninfo };

c_fn krb5_error_code encode_krb5_otp_tokeninfo(const aux_type_otp_tokeninfo * rep, krb5_data * * code_out) {
  return k5_asn1_full_encode(rep, &k5_atype_otp_tokeninfo, code_out);
}

c_global extern int dummy;

c_fn krb5_error_code decode_krb5_otp_tokeninfo(const krb5_data * code, aux_type_otp_tokeninfo * * rep_out) {
  krb5_error_code ret;
  void * rep;
  *rep_out = ((void *)0);
  ret = k5_asn1_full_decode(code, &k5_atype_otp_tokeninfo, &rep);
  if (ret)
    return ret;
  *rep_out = rep;
  return 0;
}

c_global extern int dummy;

c_typedef aux_type_otp_tokeninfo * aux_type_otp_tokeninfo_ptr;

c_fn static void * aux_loadptr_otp_tokeninfo_ptr(const void * p) {
  return *(aux_type_otp_tokeninfo_ptr *)p;
}

c_fn static void aux_storeptr_otp_tokeninfo_ptr(void * ptr, void * val) {
  *(aux_type_otp_tokeninfo_ptr *)val = ptr;
}

c_global static const struct ptr_info aux_info_otp_tokeninfo_ptr = { aux_loadptr_otp_tokeninfo_ptr, aux_storeptr_otp_tokeninfo_ptr, &k5_atype_otp_tokeninfo };

c_global const struct atype_info k5_atype_otp_tokeninfo_ptr = { atype_ptr, (sizeof(aux_type_otp_tokeninfo_ptr)), &aux_info_otp_tokeninfo_ptr };

c_typedef aux_type_otp_tokeninfo_ptr aux_type_seqof_otp_tokeninfo;

c_global const struct atype_info k5_atype_seqof_otp_tokeninfo = { atype_nonempty_nullterm_sequence_of, (sizeof(aux_type_seqof_otp_tokeninfo)), &k5_atype_otp_tokeninfo_ptr };

c_typedef aux_type_seqof_otp_tokeninfo * aux_type_ptr_seqof_otp_tokeninfo;

c_fn static void * aux_loadptr_ptr_seqof_otp_tokeninfo(const void * p) {
  return *(aux_type_ptr_seqof_otp_tokeninfo *)p;
}

c_fn static void aux_storeptr_ptr_seqof_otp_tokeninfo(void * ptr, void * val) {
  *(aux_type_ptr_seqof_otp_tokeninfo *)val = ptr;
}

c_global static const struct ptr_info aux_info_ptr_seqof_otp_tokeninfo = { aux_loadptr_ptr_seqof_otp_tokeninfo, aux_storeptr_ptr_seqof_otp_tokeninfo, &k5_atype_seqof_otp_tokeninfo };

c_global const struct atype_info k5_atype_ptr_seqof_otp_tokeninfo = { atype_ptr, (sizeof(aux_type_ptr_seqof_otp_tokeninfo)), &aux_info_ptr_seqof_otp_tokeninfo };

c_typedef krb5_pa_otp_challenge aux_type_otp_ch_0_untagged;

c_global static const struct offset_info aux_info_otp_ch_0_untagged = { (__builtin_offsetof(krb5_pa_otp_challenge, nonce) + 0 * ((sizeof((0 ? (aux_type_ostring_data *)0 : &(((krb5_pa_otp_challenge *)0)->nonce)))))), &k5_atype_ostring_data };

c_global const struct atype_info k5_atype_otp_ch_0_untagged = { atype_offset, (sizeof(aux_type_otp_ch_0_untagged)), &aux_info_otp_ch_0_untagged };

c_typedef aux_type_otp_ch_0_untagged aux_type_otp_ch_0;

c_global static const struct tagged_info aux_info_otp_ch_0 = { 0, CONTEXT_SPECIFIC, CONSTRUCTED, 1, &k5_atype_otp_ch_0_untagged };

c_global const struct atype_info k5_atype_otp_ch_0 = { atype_tagged_thing, (sizeof(aux_type_otp_ch_0)), &aux_info_otp_ch_0 };

c_typedef krb5_pa_otp_challenge aux_type_otp_ch_1_untagged;

c_global static const struct offset_info aux_info_otp_ch_1_untagged = { (__builtin_offsetof(krb5_pa_otp_challenge, service) + 0 * ((sizeof((0 ? (aux_type_opt_utf8_data *)0 : &(((krb5_pa_otp_challenge *)0)->service)))))), &k5_atype_opt_utf8_data };

c_global const struct atype_info k5_atype_otp_ch_1_untagged = { atype_offset, (sizeof(aux_type_otp_ch_1_untagged)), &aux_info_otp_ch_1_untagged };

c_typedef aux_type_otp_ch_1_untagged aux_type_otp_ch_1;

c_global static const struct tagged_info aux_info_otp_ch_1 = { 1, CONTEXT_SPECIFIC, CONSTRUCTED, 1, &k5_atype_otp_ch_1_untagged };

c_global const struct atype_info k5_atype_otp_ch_1 = { atype_tagged_thing, (sizeof(aux_type_otp_ch_1)), &aux_info_otp_ch_1 };

c_typedef krb5_pa_otp_challenge aux_type_otp_ch_2_untagged;

c_global static const struct offset_info aux_info_otp_ch_2_untagged = { (__builtin_offsetof(krb5_pa_otp_challenge, tokeninfo) + 0 * ((sizeof((0 ? (aux_type_ptr_seqof_otp_tokeninfo *)0 : &(((krb5_pa_otp_challenge *)0)->tokeninfo)))))), &k5_atype_ptr_seqof_otp_tokeninfo };

c_global const struct atype_info k5_atype_otp_ch_2_untagged = { atype_offset, (sizeof(aux_type_otp_ch_2_untagged)), &aux_info_otp_ch_2_untagged };

c_typedef aux_type_otp_ch_2_untagged aux_type_otp_ch_2;

c_global static const struct tagged_info aux_info_otp_ch_2 = { 2, CONTEXT_SPECIFIC, CONSTRUCTED, 1, &k5_atype_otp_ch_2_untagged };

c_global const struct atype_info k5_atype_otp_ch_2 = { atype_tagged_thing, (sizeof(aux_type_otp_ch_2)), &aux_info_otp_ch_2 };

c_typedef krb5_pa_otp_challenge aux_type_otp_ch_3_untagged;

c_global static const struct offset_info aux_info_otp_ch_3_untagged = { (__builtin_offsetof(krb5_pa_otp_challenge, salt) + 0 * ((sizeof((0 ? (aux_type_opt_gstring_data *)0 : &(((krb5_pa_otp_challenge *)0)->salt)))))), &k5_atype_opt_gstring_data };

c_global const struct atype_info k5_atype_otp_ch_3_untagged = { atype_offset, (sizeof(aux_type_otp_ch_3_untagged)), &aux_info_otp_ch_3_untagged };

c_typedef aux_type_otp_ch_3_untagged aux_type_otp_ch_3;

c_global static const struct tagged_info aux_info_otp_ch_3 = { 3, CONTEXT_SPECIFIC, CONSTRUCTED, 1, &k5_atype_otp_ch_3_untagged };

c_global const struct atype_info k5_atype_otp_ch_3 = { atype_tagged_thing, (sizeof(aux_type_otp_ch_3)), &aux_info_otp_ch_3 };

c_typedef krb5_pa_otp_challenge aux_type_otp_ch_4_untagged;

c_global static const struct offset_info aux_info_otp_ch_4_untagged = { (__builtin_offsetof(krb5_pa_otp_challenge, s2kparams) + 0 * ((sizeof((0 ? (aux_type_opt_ostring_data *)0 : &(((krb5_pa_otp_challenge *)0)->s2kparams)))))), &k5_atype_opt_ostring_data };

c_global const struct atype_info k5_atype_otp_ch_4_untagged = { atype_offset, (sizeof(aux_type_otp_ch_4_untagged)), &aux_info_otp_ch_4_untagged };

c_typedef aux_type_otp_ch_4_untagged aux_type_otp_ch_4;

c_global static const struct tagged_info aux_info_otp_ch_4 = { 4, CONTEXT_SPECIFIC, CONSTRUCTED, 1, &k5_atype_otp_ch_4_untagged };

c_global const struct atype_info k5_atype_otp_ch_4 = { atype_tagged_thing, (sizeof(aux_type_otp_ch_4)), &aux_info_otp_ch_4 };

c_global static const struct atype_info * pa_otp_challenge_fields[5] = { &k5_atype_otp_ch_0, &k5_atype_otp_ch_1, &k5_atype_otp_ch_2, &k5_atype_otp_ch_3, &k5_atype_otp_ch_4 };

c_typedef krb5_pa_otp_challenge aux_type_pa_otp_challenge;

c_global static const struct seq_info aux_seqinfo_pa_otp_challenge = { pa_otp_challenge_fields, (sizeof((pa_otp_challenge_fields))) / (sizeof((pa_otp_challenge_fields[0]))) };

c_global const struct atype_info k5_atype_pa_otp_challenge = { atype_sequence, (sizeof(krb5_pa_otp_challenge)), &aux_seqinfo_pa_otp_challenge };

c_fn krb5_error_code encode_krb5_pa_otp_challenge(const aux_type_pa_otp_challenge * rep, krb5_data * * code_out) {
  return k5_asn1_full_encode(rep, &k5_atype_pa_otp_challenge, code_out);
}

c_global extern int dummy;

c_fn krb5_error_code decode_krb5_pa_otp_challenge(const krb5_data * code, aux_type_pa_otp_challenge * * rep_out) {
  krb5_error_code ret;
  void * rep;
  *rep_out = ((void *)0);
  ret = k5_asn1_full_decode(code, &k5_atype_pa_otp_challenge, &rep);
  if (ret)
    return ret;
  *rep_out = rep;
  return 0;
}

c_global extern int dummy;

c_typedef krb5_pa_otp_req aux_type_otp_req_0_untagged;

c_global static const struct offset_info aux_info_otp_req_0_untagged = { (__builtin_offsetof(krb5_pa_otp_req, flags) + 0 * ((sizeof((0 ? (aux_type_krb5_flags *)0 : &(((krb5_pa_otp_req *)0)->flags)))))), &k5_atype_krb5_flags };

c_global const struct atype_info k5_atype_otp_req_0_untagged = { atype_offset, (sizeof(aux_type_otp_req_0_untagged)), &aux_info_otp_req_0_untagged };

c_typedef aux_type_otp_req_0_untagged aux_type_otp_req_0;

c_global static const struct tagged_info aux_info_otp_req_0 = { 0, CONTEXT_SPECIFIC, CONSTRUCTED, 1, &k5_atype_otp_req_0_untagged };

c_global const struct atype_info k5_atype_otp_req_0 = { atype_tagged_thing, (sizeof(aux_type_otp_req_0)), &aux_info_otp_req_0 };

c_typedef krb5_pa_otp_req aux_type_otp_req_1_untagged;

c_global static const struct offset_info aux_info_otp_req_1_untagged = { (__builtin_offsetof(krb5_pa_otp_req, nonce) + 0 * ((sizeof((0 ? (aux_type_opt_ostring_data *)0 : &(((krb5_pa_otp_req *)0)->nonce)))))), &k5_atype_opt_ostring_data };

c_global const struct atype_info k5_atype_otp_req_1_untagged = { atype_offset, (sizeof(aux_type_otp_req_1_untagged)), &aux_info_otp_req_1_untagged };

c_typedef aux_type_otp_req_1_untagged aux_type_otp_req_1;

c_global static const struct tagged_info aux_info_otp_req_1 = { 1, CONTEXT_SPECIFIC, CONSTRUCTED, 1, &k5_atype_otp_req_1_untagged };

c_global const struct atype_info k5_atype_otp_req_1 = { atype_tagged_thing, (sizeof(aux_type_otp_req_1)), &aux_info_otp_req_1 };

c_typedef krb5_pa_otp_req aux_type_otp_req_2_untagged;

c_global static const struct offset_info aux_info_otp_req_2_untagged = { (__builtin_offsetof(krb5_pa_otp_req, enc_data) + 0 * ((sizeof((0 ? (aux_type_encrypted_data *)0 : &(((krb5_pa_otp_req *)0)->enc_data)))))), &k5_atype_encrypted_data };

c_global const struct atype_info k5_atype_otp_req_2_untagged = { atype_offset, (sizeof(aux_type_otp_req_2_untagged)), &aux_info_otp_req_2_untagged };

c_typedef aux_type_otp_req_2_untagged aux_type_otp_req_2;

c_global static const struct tagged_info aux_info_otp_req_2 = { 2, CONTEXT_SPECIFIC, CONSTRUCTED, 1, &k5_atype_otp_req_2_untagged };

c_global const struct atype_info k5_atype_otp_req_2 = { atype_tagged_thing, (sizeof(aux_type_otp_req_2)), &aux_info_otp_req_2 };

c_typedef krb5_pa_otp_req aux_type_otp_req_3_untagged;

c_global static const struct offset_info aux_info_otp_req_3_untagged = { (__builtin_offsetof(krb5_pa_otp_req, hash_alg) + 0 * ((sizeof((0 ? (aux_type_opt_ptr_algorithm_identifier *)0 : &(((krb5_pa_otp_req *)0)->hash_alg)))))), &k5_atype_opt_ptr_algorithm_identifier };

c_global const struct atype_info k5_atype_otp_req_3_untagged = { atype_offset, (sizeof(aux_type_otp_req_3_untagged)), &aux_info_otp_req_3_untagged };

c_typedef aux_type_otp_req_3_untagged aux_type_otp_req_3;

c_global static const struct tagged_info aux_info_otp_req_3 = { 3, CONTEXT_SPECIFIC, CONSTRUCTED, 1, &k5_atype_otp_req_3_untagged };

c_global const struct atype_info k5_atype_otp_req_3 = { atype_tagged_thing, (sizeof(aux_type_otp_req_3)), &aux_info_otp_req_3 };

c_typedef krb5_pa_otp_req aux_type_otp_req_4_untagged;

c_global static const struct offset_info aux_info_otp_req_4_untagged = { (__builtin_offsetof(krb5_pa_otp_req, iteration_count) + 0 * ((sizeof((0 ? (aux_type_opt_int32_minus1 *)0 : &(((krb5_pa_otp_req *)0)->iteration_count)))))), &k5_atype_opt_int32_minus1 };

c_global const struct atype_info k5_atype_otp_req_4_untagged = { atype_offset, (sizeof(aux_type_otp_req_4_untagged)), &aux_info_otp_req_4_untagged };

c_typedef aux_type_otp_req_4_untagged aux_type_otp_req_4;

c_global static const struct tagged_info aux_info_otp_req_4 = { 4, CONTEXT_SPECIFIC, CONSTRUCTED, 1, &k5_atype_otp_req_4_untagged };

c_global const struct atype_info k5_atype_otp_req_4 = { atype_tagged_thing, (sizeof(aux_type_otp_req_4)), &aux_info_otp_req_4 };

c_typedef krb5_pa_otp_req aux_type_otp_req_5_untagged;

c_global static const struct offset_info aux_info_otp_req_5_untagged = { (__builtin_offsetof(krb5_pa_otp_req, otp_value) + 0 * ((sizeof((0 ? (aux_type_opt_ostring_data *)0 : &(((krb5_pa_otp_req *)0)->otp_value)))))), &k5_atype_opt_ostring_data };

c_global const struct atype_info k5_atype_otp_req_5_untagged = { atype_offset, (sizeof(aux_type_otp_req_5_untagged)), &aux_info_otp_req_5_untagged };

c_typedef aux_type_otp_req_5_untagged aux_type_otp_req_5;

c_global static const struct tagged_info aux_info_otp_req_5 = { 5, CONTEXT_SPECIFIC, CONSTRUCTED, 1, &k5_atype_otp_req_5_untagged };

c_global const struct atype_info k5_atype_otp_req_5 = { atype_tagged_thing, (sizeof(aux_type_otp_req_5)), &aux_info_otp_req_5 };

c_typedef krb5_pa_otp_req aux_type_otp_req_6_untagged;

c_global static const struct offset_info aux_info_otp_req_6_untagged = { (__builtin_offsetof(krb5_pa_otp_req, pin) + 0 * ((sizeof((0 ? (aux_type_opt_utf8_data *)0 : &(((krb5_pa_otp_req *)0)->pin)))))), &k5_atype_opt_utf8_data };

c_global const struct atype_info k5_atype_otp_req_6_untagged = { atype_offset, (sizeof(aux_type_otp_req_6_untagged)), &aux_info_otp_req_6_untagged };

c_typedef aux_type_otp_req_6_untagged aux_type_otp_req_6;

c_global static const struct tagged_info aux_info_otp_req_6 = { 6, CONTEXT_SPECIFIC, CONSTRUCTED, 1, &k5_atype_otp_req_6_untagged };

c_global const struct atype_info k5_atype_otp_req_6 = { atype_tagged_thing, (sizeof(aux_type_otp_req_6)), &aux_info_otp_req_6 };

c_typedef krb5_pa_otp_req aux_type_otp_req_7_untagged;

c_global static const struct offset_info aux_info_otp_req_7_untagged = { (__builtin_offsetof(krb5_pa_otp_req, challenge) + 0 * ((sizeof((0 ? (aux_type_opt_ostring_data *)0 : &(((krb5_pa_otp_req *)0)->challenge)))))), &k5_atype_opt_ostring_data };

c_global const struct atype_info k5_atype_otp_req_7_untagged = { atype_offset, (sizeof(aux_type_otp_req_7_untagged)), &aux_info_otp_req_7_untagged };

c_typedef aux_type_otp_req_7_untagged aux_type_otp_req_7;

c_global static const struct tagged_info aux_info_otp_req_7 = { 7, CONTEXT_SPECIFIC, CONSTRUCTED, 1, &k5_atype_otp_req_7_untagged };

c_global const struct atype_info k5_atype_otp_req_7 = { atype_tagged_thing, (sizeof(aux_type_otp_req_7)), &aux_info_otp_req_7 };

c_typedef krb5_pa_otp_req aux_type_otp_req_8_untagged;

c_global static const struct offset_info aux_info_otp_req_8_untagged = { (__builtin_offsetof(krb5_pa_otp_req, time) + 0 * ((sizeof((0 ? (aux_type_opt_kerberos_time *)0 : &(((krb5_pa_otp_req *)0)->time)))))), &k5_atype_opt_kerberos_time };

c_global const struct atype_info k5_atype_otp_req_8_untagged = { atype_offset, (sizeof(aux_type_otp_req_8_untagged)), &aux_info_otp_req_8_untagged };

c_typedef aux_type_otp_req_8_untagged aux_type_otp_req_8;

c_global static const struct tagged_info aux_info_otp_req_8 = { 8, CONTEXT_SPECIFIC, CONSTRUCTED, 1, &k5_atype_otp_req_8_untagged };

c_global const struct atype_info k5_atype_otp_req_8 = { atype_tagged_thing, (sizeof(aux_type_otp_req_8)), &aux_info_otp_req_8 };

c_typedef krb5_pa_otp_req aux_type_otp_req_9_untagged;

c_global static const struct offset_info aux_info_otp_req_9_untagged = { (__builtin_offsetof(krb5_pa_otp_req, counter) + 0 * ((sizeof((0 ? (aux_type_opt_ostring_data *)0 : &(((krb5_pa_otp_req *)0)->counter)))))), &k5_atype_opt_ostring_data };

c_global const struct atype_info k5_atype_otp_req_9_untagged = { atype_offset, (sizeof(aux_type_otp_req_9_untagged)), &aux_info_otp_req_9_untagged };

c_typedef aux_type_otp_req_9_untagged aux_type_otp_req_9;

c_global static const struct tagged_info aux_info_otp_req_9 = { 9, CONTEXT_SPECIFIC, CONSTRUCTED, 1, &k5_atype_otp_req_9_untagged };

c_global const struct atype_info k5_atype_otp_req_9 = { atype_tagged_thing, (sizeof(aux_type_otp_req_9)), &aux_info_otp_req_9 };

c_typedef krb5_pa_otp_req aux_type_otp_req_10_untagged;

c_global static const struct offset_info aux_info_otp_req_10_untagged = { (__builtin_offsetof(krb5_pa_otp_req, format) + 0 * ((sizeof((0 ? (aux_type_opt_int32_minus1 *)0 : &(((krb5_pa_otp_req *)0)->format)))))), &k5_atype_opt_int32_minus1 };

c_global const struct atype_info k5_atype_otp_req_10_untagged = { atype_offset, (sizeof(aux_type_otp_req_10_untagged)), &aux_info_otp_req_10_untagged };

c_typedef aux_type_otp_req_10_untagged aux_type_otp_req_10;

c_global static const struct tagged_info aux_info_otp_req_10 = { 10, CONTEXT_SPECIFIC, CONSTRUCTED, 1, &k5_atype_otp_req_10_untagged };

c_global const struct atype_info k5_atype_otp_req_10 = { atype_tagged_thing, (sizeof(aux_type_otp_req_10)), &aux_info_otp_req_10 };

c_typedef krb5_pa_otp_req aux_type_otp_req_11_untagged;

c_global static const struct offset_info aux_info_otp_req_11_untagged = { (__builtin_offsetof(krb5_pa_otp_req, token_id) + 0 * ((sizeof((0 ? (aux_type_opt_ostring_data *)0 : &(((krb5_pa_otp_req *)0)->token_id)))))), &k5_atype_opt_ostring_data };

c_global const struct atype_info k5_atype_otp_req_11_untagged = { atype_offset, (sizeof(aux_type_otp_req_11_untagged)), &aux_info_otp_req_11_untagged };

c_typedef aux_type_otp_req_11_untagged aux_type_otp_req_11;

c_global static const struct tagged_info aux_info_otp_req_11 = { 11, CONTEXT_SPECIFIC, CONSTRUCTED, 1, &k5_atype_otp_req_11_untagged };

c_global const struct atype_info k5_atype_otp_req_11 = { atype_tagged_thing, (sizeof(aux_type_otp_req_11)), &aux_info_otp_req_11 };

c_typedef krb5_pa_otp_req aux_type_otp_req_12_untagged;

c_global static const struct offset_info aux_info_otp_req_12_untagged = { (__builtin_offsetof(krb5_pa_otp_req, alg_id) + 0 * ((sizeof((0 ? (aux_type_opt_utf8_data *)0 : &(((krb5_pa_otp_req *)0)->alg_id)))))), &k5_atype_opt_utf8_data };

c_global const struct atype_info k5_atype_otp_req_12_untagged = { atype_offset, (sizeof(aux_type_otp_req_12_untagged)), &aux_info_otp_req_12_untagged };

c_typedef aux_type_otp_req_12_untagged aux_type_otp_req_12;

c_global static const struct tagged_info aux_info_otp_req_12 = { 12, CONTEXT_SPECIFIC, CONSTRUCTED, 1, &k5_atype_otp_req_12_untagged };

c_global const struct atype_info k5_atype_otp_req_12 = { atype_tagged_thing, (sizeof(aux_type_otp_req_12)), &aux_info_otp_req_12 };

c_typedef krb5_pa_otp_req aux_type_otp_req_13_untagged;

c_global static const struct offset_info aux_info_otp_req_13_untagged = { (__builtin_offsetof(krb5_pa_otp_req, vendor) + 0 * ((sizeof((0 ? (aux_type_opt_utf8_data *)0 : &(((krb5_pa_otp_req *)0)->vendor)))))), &k5_atype_opt_utf8_data };

c_global const struct atype_info k5_atype_otp_req_13_untagged = { atype_offset, (sizeof(aux_type_otp_req_13_untagged)), &aux_info_otp_req_13_untagged };

c_typedef aux_type_otp_req_13_untagged aux_type_otp_req_13;

c_global static const struct tagged_info aux_info_otp_req_13 = { 13, CONTEXT_SPECIFIC, CONSTRUCTED, 1, &k5_atype_otp_req_13_untagged };

c_global const struct atype_info k5_atype_otp_req_13 = { atype_tagged_thing, (sizeof(aux_type_otp_req_13)), &aux_info_otp_req_13 };

c_global static const struct atype_info * pa_otp_req_fields[14] = {
  &k5_atype_otp_req_0, &k5_atype_otp_req_1, &k5_atype_otp_req_2, &k5_atype_otp_req_3, &k5_atype_otp_req_4, &k5_atype_otp_req_5, &k5_atype_otp_req_6, &k5_atype_otp_req_7,
  &k5_atype_otp_req_8, &k5_atype_otp_req_9, &k5_atype_otp_req_10, &k5_atype_otp_req_11, &k5_atype_otp_req_12, &k5_atype_otp_req_13
};

c_typedef krb5_pa_otp_req aux_type_pa_otp_req;

c_global static const struct seq_info aux_seqinfo_pa_otp_req = { pa_otp_req_fields, (sizeof((pa_otp_req_fields))) / (sizeof((pa_otp_req_fields[0]))) };

c_global const struct atype_info k5_atype_pa_otp_req = { atype_sequence, (sizeof(krb5_pa_otp_req)), &aux_seqinfo_pa_otp_req };

c_fn krb5_error_code encode_krb5_pa_otp_req(const aux_type_pa_otp_req * rep, krb5_data * * code_out) {
  return k5_asn1_full_encode(rep, &k5_atype_pa_otp_req, code_out);
}

c_global extern int dummy;

c_fn krb5_error_code decode_krb5_pa_otp_req(const krb5_data * code, aux_type_pa_otp_req * * rep_out) {
  krb5_error_code ret;
  void * rep;
  *rep_out = ((void *)0);
  ret = k5_asn1_full_decode(code, &k5_atype_pa_otp_req, &rep);
  if (ret)
    return ret;
  *rep_out = rep;
  return 0;
}

c_global extern int dummy;

c_typedef aux_type_ostring_data aux_type_pa_otp_enc_req_0;

c_global static const struct tagged_info aux_info_pa_otp_enc_req_0 = { 0, CONTEXT_SPECIFIC, CONSTRUCTED, 1, &k5_atype_ostring_data };

c_global const struct atype_info k5_atype_pa_otp_enc_req_0 = { atype_tagged_thing, (sizeof(aux_type_pa_otp_enc_req_0)), &aux_info_pa_otp_enc_req_0 };

c_global static const struct atype_info * pa_otp_enc_req_fields[1] = { &k5_atype_pa_otp_enc_req_0 };

c_typedef krb5_data aux_type_pa_otp_enc_req;

c_global static const struct seq_info aux_seqinfo_pa_otp_enc_req = { pa_otp_enc_req_fields, (sizeof((pa_otp_enc_req_fields))) / (sizeof((pa_otp_enc_req_fields[0]))) };

c_global const struct atype_info k5_atype_pa_otp_enc_req = { atype_sequence, (sizeof(krb5_data)), &aux_seqinfo_pa_otp_enc_req };

c_fn krb5_error_code encode_krb5_pa_otp_enc_req(const aux_type_pa_otp_enc_req * rep, krb5_data * * code_out) {
  return k5_asn1_full_encode(rep, &k5_atype_pa_otp_enc_req, code_out);
}

c_global extern int dummy;

c_fn krb5_error_code decode_krb5_pa_otp_enc_req(const krb5_data * code, aux_type_pa_otp_enc_req * * rep_out) {
  krb5_error_code ret;
  void * rep;
  *rep_out = ((void *)0);
  ret = k5_asn1_full_decode(code, &k5_atype_pa_otp_enc_req, &rep);
  if (ret)
    return ret;
  *rep_out = rep;
  return 0;
}

c_global extern int dummy;

c_typedef krb5_kkdcp_message aux_type_kkdcp_message_0_untagged;

c_global static const struct offset_info aux_info_kkdcp_message_0_untagged = { (__builtin_offsetof(krb5_kkdcp_message, kerb_message) + 0 * ((sizeof((0 ? (aux_type_ostring_data *)0 : &(((krb5_kkdcp_message *)0)->kerb_message)))))), &k5_atype_ostring_data };

c_global const struct atype_info k5_atype_kkdcp_message_0_untagged = { atype_offset, (sizeof(aux_type_kkdcp_message_0_untagged)), &aux_info_kkdcp_message_0_untagged };

c_typedef aux_type_kkdcp_message_0_untagged aux_type_kkdcp_message_0;

c_global static const struct tagged_info aux_info_kkdcp_message_0 = { 0, CONTEXT_SPECIFIC, CONSTRUCTED, 0, &k5_atype_kkdcp_message_0_untagged };

c_global const struct atype_info k5_atype_kkdcp_message_0 = { atype_tagged_thing, (sizeof(aux_type_kkdcp_message_0)), &aux_info_kkdcp_message_0 };

c_typedef krb5_kkdcp_message aux_type_kkdcp_message_1_untagged;

c_global static const struct offset_info aux_info_kkdcp_message_1_untagged = { (__builtin_offsetof(krb5_kkdcp_message, target_domain) + 0 * ((sizeof((0 ? (aux_type_opt_gstring_data *)0 : &(((krb5_kkdcp_message *)0)->target_domain)))))), &k5_atype_opt_gstring_data };

c_global const struct atype_info k5_atype_kkdcp_message_1_untagged = { atype_offset, (sizeof(aux_type_kkdcp_message_1_untagged)), &aux_info_kkdcp_message_1_untagged };

c_typedef aux_type_kkdcp_message_1_untagged aux_type_kkdcp_message_1;

c_global static const struct tagged_info aux_info_kkdcp_message_1 = { 1, CONTEXT_SPECIFIC, CONSTRUCTED, 0, &k5_atype_kkdcp_message_1_untagged };

c_global const struct atype_info k5_atype_kkdcp_message_1 = { atype_tagged_thing, (sizeof(aux_type_kkdcp_message_1)), &aux_info_kkdcp_message_1 };

c_typedef krb5_kkdcp_message aux_type_kkdcp_message_2_untagged;

c_global static const struct offset_info aux_info_kkdcp_message_2_untagged = { (__builtin_offsetof(krb5_kkdcp_message, dclocator_hint) + 0 * ((sizeof((0 ? (aux_type_opt_int32 *)0 : &(((krb5_kkdcp_message *)0)->dclocator_hint)))))), &k5_atype_opt_int32 };

c_global const struct atype_info k5_atype_kkdcp_message_2_untagged = { atype_offset, (sizeof(aux_type_kkdcp_message_2_untagged)), &aux_info_kkdcp_message_2_untagged };

c_typedef aux_type_kkdcp_message_2_untagged aux_type_kkdcp_message_2;

c_global static const struct tagged_info aux_info_kkdcp_message_2 = { 2, CONTEXT_SPECIFIC, CONSTRUCTED, 0, &k5_atype_kkdcp_message_2_untagged };

c_global const struct atype_info k5_atype_kkdcp_message_2 = { atype_tagged_thing, (sizeof(aux_type_kkdcp_message_2)), &aux_info_kkdcp_message_2 };

c_global static const struct atype_info * kkdcp_message_fields[3] = { &k5_atype_kkdcp_message_0, &k5_atype_kkdcp_message_1, &k5_atype_kkdcp_message_2 };

c_typedef krb5_kkdcp_message aux_type_kkdcp_message;

c_global static const struct seq_info aux_seqinfo_kkdcp_message = { kkdcp_message_fields, (sizeof((kkdcp_message_fields))) / (sizeof((kkdcp_message_fields[0]))) };

c_global const struct atype_info k5_atype_kkdcp_message = { atype_sequence, (sizeof(krb5_kkdcp_message)), &aux_seqinfo_kkdcp_message };

c_fn krb5_error_code encode_krb5_kkdcp_message(const aux_type_kkdcp_message * rep, krb5_data * * code_out) {
  return k5_asn1_full_encode(rep, &k5_atype_kkdcp_message, code_out);
}

c_global extern int dummy;

c_fn krb5_error_code decode_krb5_kkdcp_message(const krb5_data * code, aux_type_kkdcp_message * * rep_out) {
  krb5_error_code ret;
  void * rep;
  *rep_out = ((void *)0);
  ret = k5_asn1_full_decode(code, &k5_atype_kkdcp_message, &rep);
  if (ret)
    return ret;
  *rep_out = rep;
  return 0;
}

c_global extern int dummy;

c_typedef krb5_verifier_mac aux_type_vmac_0_untagged;

c_global static const struct offset_info aux_info_vmac_0_untagged = { (__builtin_offsetof(krb5_verifier_mac, princ) + 0 * ((sizeof((0 ? (aux_type_opt_principal *)0 : &(((krb5_verifier_mac *)0)->princ)))))), &k5_atype_opt_principal };

c_global const struct atype_info k5_atype_vmac_0_untagged = { atype_offset, (sizeof(aux_type_vmac_0_untagged)), &aux_info_vmac_0_untagged };

c_typedef aux_type_vmac_0_untagged aux_type_vmac_0;

c_global static const struct tagged_info aux_info_vmac_0 = { 0, CONTEXT_SPECIFIC, CONSTRUCTED, 0, &k5_atype_vmac_0_untagged };

c_global const struct atype_info k5_atype_vmac_0 = { atype_tagged_thing, (sizeof(aux_type_vmac_0)), &aux_info_vmac_0 };

c_typedef krb5_verifier_mac aux_type_vmac_1_untagged;

c_global static const struct offset_info aux_info_vmac_1_untagged = { (__builtin_offsetof(krb5_verifier_mac, kvno) + 0 * ((sizeof((0 ? (aux_type_opt_kvno *)0 : &(((krb5_verifier_mac *)0)->kvno)))))), &k5_atype_opt_kvno };

c_global const struct atype_info k5_atype_vmac_1_untagged = { atype_offset, (sizeof(aux_type_vmac_1_untagged)), &aux_info_vmac_1_untagged };

c_typedef aux_type_vmac_1_untagged aux_type_vmac_1;

c_global static const struct tagged_info aux_info_vmac_1 = { 1, CONTEXT_SPECIFIC, CONSTRUCTED, 0, &k5_atype_vmac_1_untagged };

c_global const struct atype_info k5_atype_vmac_1 = { atype_tagged_thing, (sizeof(aux_type_vmac_1)), &aux_info_vmac_1 };

c_typedef krb5_verifier_mac aux_type_vmac_2_untagged;

c_global static const struct offset_info aux_info_vmac_2_untagged = { (__builtin_offsetof(krb5_verifier_mac, enctype) + 0 * ((sizeof((0 ? (aux_type_opt_int32 *)0 : &(((krb5_verifier_mac *)0)->enctype)))))), &k5_atype_opt_int32 };

c_global const struct atype_info k5_atype_vmac_2_untagged = { atype_offset, (sizeof(aux_type_vmac_2_untagged)), &aux_info_vmac_2_untagged };

c_typedef aux_type_vmac_2_untagged aux_type_vmac_2;

c_global static const struct tagged_info aux_info_vmac_2 = { 2, CONTEXT_SPECIFIC, CONSTRUCTED, 0, &k5_atype_vmac_2_untagged };

c_global const struct atype_info k5_atype_vmac_2 = { atype_tagged_thing, (sizeof(aux_type_vmac_2)), &aux_info_vmac_2 };

c_typedef krb5_verifier_mac aux_type_vmac_3_untagged;

c_global static const struct offset_info aux_info_vmac_3_untagged = { (__builtin_offsetof(krb5_verifier_mac, checksum) + 0 * ((sizeof((0 ? (aux_type_checksum *)0 : &(((krb5_verifier_mac *)0)->checksum)))))), &k5_atype_checksum };

c_global const struct atype_info k5_atype_vmac_3_untagged = { atype_offset, (sizeof(aux_type_vmac_3_untagged)), &aux_info_vmac_3_untagged };

c_typedef aux_type_vmac_3_untagged aux_type_vmac_3;

c_global static const struct tagged_info aux_info_vmac_3 = { 3, CONTEXT_SPECIFIC, CONSTRUCTED, 0, &k5_atype_vmac_3_untagged };

c_global const struct atype_info k5_atype_vmac_3 = { atype_tagged_thing, (sizeof(aux_type_vmac_3)), &aux_info_vmac_3 };

c_global static const struct atype_info * vmac_fields[4] = { &k5_atype_vmac_0, &k5_atype_vmac_1, &k5_atype_vmac_2, &k5_atype_vmac_3 };

c_typedef krb5_verifier_mac aux_type_vmac;

c_global static const struct seq_info aux_seqinfo_vmac = { vmac_fields, (sizeof((vmac_fields))) / (sizeof((vmac_fields[0]))) };

c_global const struct atype_info k5_atype_vmac = { atype_sequence, (sizeof(krb5_verifier_mac)), &aux_seqinfo_vmac };

c_typedef aux_type_vmac * aux_type_vmac_ptr;

c_fn static void * aux_loadptr_vmac_ptr(const void * p) {
  return *(aux_type_vmac_ptr *)p;
}

c_fn static void aux_storeptr_vmac_ptr(void * ptr, void * val) {
  *(aux_type_vmac_ptr *)val = ptr;
}

c_global static const struct ptr_info aux_info_vmac_ptr = { aux_loadptr_vmac_ptr, aux_storeptr_vmac_ptr, &k5_atype_vmac };

c_global const struct atype_info k5_atype_vmac_ptr = { atype_ptr, (sizeof(aux_type_vmac_ptr)), &aux_info_vmac_ptr };

c_fn static int aux_present_opt_vmac_ptr(const void * p) {
  return *(aux_type_vmac_ptr *)p != 0;
}

c_typedef aux_type_vmac_ptr aux_type_opt_vmac_ptr;

c_global static const struct optional_info aux_info_opt_vmac_ptr = { aux_present_opt_vmac_ptr, ((void *)0), &k5_atype_vmac_ptr };

c_global const struct atype_info k5_atype_opt_vmac_ptr = { atype_optional, (sizeof(aux_type_opt_vmac_ptr)), &aux_info_opt_vmac_ptr };

c_typedef aux_type_vmac_ptr aux_type_vmacs;

c_global const struct atype_info k5_atype_vmacs = { atype_nonempty_nullterm_sequence_of, (sizeof(aux_type_vmacs)), &k5_atype_vmac_ptr };

c_typedef aux_type_vmacs * aux_type_vmacs_ptr;

c_fn static void * aux_loadptr_vmacs_ptr(const void * p) {
  return *(aux_type_vmacs_ptr *)p;
}

c_fn static void aux_storeptr_vmacs_ptr(void * ptr, void * val) {
  *(aux_type_vmacs_ptr *)val = ptr;
}

c_global static const struct ptr_info aux_info_vmacs_ptr = { aux_loadptr_vmacs_ptr, aux_storeptr_vmacs_ptr, &k5_atype_vmacs };

c_global const struct atype_info k5_atype_vmacs_ptr = { atype_ptr, (sizeof(aux_type_vmacs_ptr)), &aux_info_vmacs_ptr };

c_fn static int aux_present_opt_vmacs_ptr(const void * p) {
  const aux_type_vmacs_ptr * val = p;
  return (*val != ((void *)0) && **val != ((void *)0));
}

c_typedef aux_type_vmacs_ptr aux_type_opt_vmacs_ptr;

c_global static const struct optional_info aux_info_opt_vmacs_ptr = { aux_present_opt_vmacs_ptr, ((void *)0), &k5_atype_vmacs_ptr };

c_global const struct atype_info k5_atype_opt_vmacs_ptr = { atype_optional, (sizeof(aux_type_opt_vmacs_ptr)), &aux_info_opt_vmacs_ptr };

c_typedef krb5_cammac aux_type_cammac_0_untagged;

c_global static const struct offset_info aux_info_cammac_0_untagged = { (__builtin_offsetof(krb5_cammac, elements) + 0 * ((sizeof((0 ? (aux_type_auth_data_ptr *)0 : &(((krb5_cammac *)0)->elements)))))), &k5_atype_auth_data_ptr };

c_global const struct atype_info k5_atype_cammac_0_untagged = { atype_offset, (sizeof(aux_type_cammac_0_untagged)), &aux_info_cammac_0_untagged };

c_typedef aux_type_cammac_0_untagged aux_type_cammac_0;

c_global static const struct tagged_info aux_info_cammac_0 = { 0, CONTEXT_SPECIFIC, CONSTRUCTED, 0, &k5_atype_cammac_0_untagged };

c_global const struct atype_info k5_atype_cammac_0 = { atype_tagged_thing, (sizeof(aux_type_cammac_0)), &aux_info_cammac_0 };

c_typedef krb5_cammac aux_type_cammac_1_untagged;

c_global static const struct offset_info aux_info_cammac_1_untagged = { (__builtin_offsetof(krb5_cammac, kdc_verifier) + 0 * ((sizeof((0 ? (aux_type_opt_vmac_ptr *)0 : &(((krb5_cammac *)0)->kdc_verifier)))))), &k5_atype_opt_vmac_ptr };

c_global const struct atype_info k5_atype_cammac_1_untagged = { atype_offset, (sizeof(aux_type_cammac_1_untagged)), &aux_info_cammac_1_untagged };

c_typedef aux_type_cammac_1_untagged aux_type_cammac_1;

c_global static const struct tagged_info aux_info_cammac_1 = { 1, CONTEXT_SPECIFIC, CONSTRUCTED, 0, &k5_atype_cammac_1_untagged };

c_global const struct atype_info k5_atype_cammac_1 = { atype_tagged_thing, (sizeof(aux_type_cammac_1)), &aux_info_cammac_1 };

c_typedef krb5_cammac aux_type_cammac_2_untagged;

c_global static const struct offset_info aux_info_cammac_2_untagged = { (__builtin_offsetof(krb5_cammac, svc_verifier) + 0 * ((sizeof((0 ? (aux_type_opt_vmac_ptr *)0 : &(((krb5_cammac *)0)->svc_verifier)))))), &k5_atype_opt_vmac_ptr };

c_global const struct atype_info k5_atype_cammac_2_untagged = { atype_offset, (sizeof(aux_type_cammac_2_untagged)), &aux_info_cammac_2_untagged };

c_typedef aux_type_cammac_2_untagged aux_type_cammac_2;

c_global static const struct tagged_info aux_info_cammac_2 = { 2, CONTEXT_SPECIFIC, CONSTRUCTED, 0, &k5_atype_cammac_2_untagged };

c_global const struct atype_info k5_atype_cammac_2 = { atype_tagged_thing, (sizeof(aux_type_cammac_2)), &aux_info_cammac_2 };

c_typedef krb5_cammac aux_type_cammac_3_untagged;

c_global static const struct offset_info aux_info_cammac_3_untagged = { (__builtin_offsetof(krb5_cammac, other_verifiers) + 0 * ((sizeof((0 ? (aux_type_opt_vmacs_ptr *)0 : &(((krb5_cammac *)0)->other_verifiers)))))), &k5_atype_opt_vmacs_ptr };

c_global const struct atype_info k5_atype_cammac_3_untagged = { atype_offset, (sizeof(aux_type_cammac_3_untagged)), &aux_info_cammac_3_untagged };

c_typedef aux_type_cammac_3_untagged aux_type_cammac_3;

c_global static const struct tagged_info aux_info_cammac_3 = { 3, CONTEXT_SPECIFIC, CONSTRUCTED, 0, &k5_atype_cammac_3_untagged };

c_global const struct atype_info k5_atype_cammac_3 = { atype_tagged_thing, (sizeof(aux_type_cammac_3)), &aux_info_cammac_3 };

c_global static const struct atype_info * cammac_fields[4] = { &k5_atype_cammac_0, &k5_atype_cammac_1, &k5_atype_cammac_2, &k5_atype_cammac_3 };

c_typedef krb5_cammac aux_type_cammac;

c_global static const struct seq_info aux_seqinfo_cammac = { cammac_fields, (sizeof((cammac_fields))) / (sizeof((cammac_fields[0]))) };

c_global const struct atype_info k5_atype_cammac = { atype_sequence, (sizeof(krb5_cammac)), &aux_seqinfo_cammac };

c_fn krb5_error_code encode_krb5_cammac(const aux_type_cammac * rep, krb5_data * * code_out) {
  return k5_asn1_full_encode(rep, &k5_atype_cammac, code_out);
}

c_global extern int dummy;

c_fn krb5_error_code decode_krb5_cammac(const krb5_data * code, aux_type_cammac * * rep_out) {
  krb5_error_code ret;
  void * rep;
  *rep_out = ((void *)0);
  ret = k5_asn1_full_decode(code, &k5_atype_cammac, &rep);
  if (ret)
    return ret;
  *rep_out = rep;
  return 0;
}

c_global extern int dummy;

c_fn krb5_error_code encode_utf8_strings(const aux_type_seqof_utf8_data * rep, krb5_data * * code_out) {
  return k5_asn1_full_encode(rep, &k5_atype_seqof_utf8_data, code_out);
}

c_global extern int dummy;

c_fn krb5_error_code decode_utf8_strings(const krb5_data * code, aux_type_seqof_utf8_data * * rep_out) {
  krb5_error_code ret;
  void * rep;
  *rep_out = ((void *)0);
  ret = k5_asn1_full_decode(code, &k5_atype_seqof_utf8_data, &rep);
  if (ret)
    return ret;
  *rep_out = rep;
  return 0;
}

c_global extern int dummy;

c_typedef time_t aux_type_inttime;

c_global const struct atype_info k5_atype_inttime = { atype_int, (sizeof(time_t)), ((void *)0) };

c_typedef krb5_secure_cookie aux_type_secure_cookie_0;

c_global static const struct offset_info aux_info_secure_cookie_0 = { (__builtin_offsetof(krb5_secure_cookie, time) + 0 * ((sizeof((0 ? (aux_type_inttime *)0 : &(((krb5_secure_cookie *)0)->time)))))), &k5_atype_inttime };

c_global const struct atype_info k5_atype_secure_cookie_0 = { atype_offset, (sizeof(aux_type_secure_cookie_0)), &aux_info_secure_cookie_0 };

c_typedef krb5_secure_cookie aux_type_secure_cookie_1;

c_global static const struct offset_info aux_info_secure_cookie_1 = { (__builtin_offsetof(krb5_secure_cookie, data) + 0 * ((sizeof((0 ? (aux_type_ptr_seqof_pa_data *)0 : &(((krb5_secure_cookie *)0)->data)))))), &k5_atype_ptr_seqof_pa_data };

c_global const struct atype_info k5_atype_secure_cookie_1 = { atype_offset, (sizeof(aux_type_secure_cookie_1)), &aux_info_secure_cookie_1 };

c_global static const struct atype_info * secure_cookie_fields[2] = { &k5_atype_secure_cookie_0, &k5_atype_secure_cookie_1 };

c_typedef krb5_secure_cookie aux_type_secure_cookie;

c_global static const struct seq_info aux_seqinfo_secure_cookie = { secure_cookie_fields, (sizeof((secure_cookie_fields))) / (sizeof((secure_cookie_fields[0]))) };

c_global const struct atype_info k5_atype_secure_cookie = { atype_sequence, (sizeof(krb5_secure_cookie)), &aux_seqinfo_secure_cookie };

c_fn krb5_error_code encode_krb5_secure_cookie(const aux_type_secure_cookie * rep, krb5_data * * code_out) {
  return k5_asn1_full_encode(rep, &k5_atype_secure_cookie, code_out);
}

c_global extern int dummy;

c_fn krb5_error_code decode_krb5_secure_cookie(const krb5_data * code, aux_type_secure_cookie * * rep_out) {
  krb5_error_code ret;
  void * rep;
  *rep_out = ((void *)0);
  ret = k5_asn1_full_decode(code, &k5_atype_secure_cookie, &rep);
  if (ret)
    return ret;
  *rep_out = rep;
  return 0;
}

c_global extern int dummy;

c_typedef krb5_pa_pac_options aux_type_pa_pac_options_0_untagged;

c_global static const struct offset_info aux_info_pa_pac_options_0_untagged = { (__builtin_offsetof(krb5_pa_pac_options, options) + 0 * ((sizeof((0 ? (aux_type_krb5_flags *)0 : &(((krb5_pa_pac_options *)0)->options)))))), &k5_atype_krb5_flags };

c_global const struct atype_info k5_atype_pa_pac_options_0_untagged = { atype_offset, (sizeof(aux_type_pa_pac_options_0_untagged)), &aux_info_pa_pac_options_0_untagged };

c_typedef aux_type_pa_pac_options_0_untagged aux_type_pa_pac_options_0;

c_global static const struct tagged_info aux_info_pa_pac_options_0 = { 0, CONTEXT_SPECIFIC, CONSTRUCTED, 0, &k5_atype_pa_pac_options_0_untagged };

c_global const struct atype_info k5_atype_pa_pac_options_0 = { atype_tagged_thing, (sizeof(aux_type_pa_pac_options_0)), &aux_info_pa_pac_options_0 };

c_global static const struct atype_info * pa_pac_options_fields[1] = { &k5_atype_pa_pac_options_0 };

c_typedef krb5_pa_pac_options aux_type_pa_pac_options;

c_global static const struct seq_info aux_seqinfo_pa_pac_options = { pa_pac_options_fields, (sizeof((pa_pac_options_fields))) / (sizeof((pa_pac_options_fields[0]))) };

c_global const struct atype_info k5_atype_pa_pac_options = { atype_sequence, (sizeof(krb5_pa_pac_options)), &aux_seqinfo_pa_pac_options };

c_fn krb5_error_code encode_krb5_pa_pac_options(const aux_type_pa_pac_options * rep, krb5_data * * code_out) {
  return k5_asn1_full_encode(rep, &k5_atype_pa_pac_options, code_out);
}

c_global extern int dummy;

c_fn krb5_error_code decode_krb5_pa_pac_options(const krb5_data * code, aux_type_pa_pac_options * * rep_out) {
  krb5_error_code ret;
  void * rep;
  *rep_out = ((void *)0);
  ret = k5_asn1_full_decode(code, &k5_atype_pa_pac_options, &rep);
  if (ret)
    return ret;
  *rep_out = rep;
  return 0;
}

c_global extern int dummy;

c_typedef krb5_spake_factor aux_type_spake_factor_0_untagged;

c_global static const struct offset_info aux_info_spake_factor_0_untagged = { (__builtin_offsetof(krb5_spake_factor, type) + 0 * ((sizeof((0 ? (aux_type_int32 *)0 : &(((krb5_spake_factor *)0)->type)))))), &k5_atype_int32 };

c_global const struct atype_info k5_atype_spake_factor_0_untagged = { atype_offset, (sizeof(aux_type_spake_factor_0_untagged)), &aux_info_spake_factor_0_untagged };

c_typedef aux_type_spake_factor_0_untagged aux_type_spake_factor_0;

c_global static const struct tagged_info aux_info_spake_factor_0 = { 0, CONTEXT_SPECIFIC, CONSTRUCTED, 0, &k5_atype_spake_factor_0_untagged };

c_global const struct atype_info k5_atype_spake_factor_0 = { atype_tagged_thing, (sizeof(aux_type_spake_factor_0)), &aux_info_spake_factor_0 };

c_typedef krb5_spake_factor aux_type_spake_factor_1_untagged;

c_global static const struct offset_info aux_info_spake_factor_1_untagged = { (__builtin_offsetof(krb5_spake_factor, data) + 0 * ((sizeof((0 ? (aux_type_opt_ostring_data_ptr *)0 : &(((krb5_spake_factor *)0)->data)))))), &k5_atype_opt_ostring_data_ptr };

c_global const struct atype_info k5_atype_spake_factor_1_untagged = { atype_offset, (sizeof(aux_type_spake_factor_1_untagged)), &aux_info_spake_factor_1_untagged };

c_typedef aux_type_spake_factor_1_untagged aux_type_spake_factor_1;

c_global static const struct tagged_info aux_info_spake_factor_1 = { 1, CONTEXT_SPECIFIC, CONSTRUCTED, 0, &k5_atype_spake_factor_1_untagged };

c_global const struct atype_info k5_atype_spake_factor_1 = { atype_tagged_thing, (sizeof(aux_type_spake_factor_1)), &aux_info_spake_factor_1 };

c_global static const struct atype_info * spake_factor_fields[2] = { &k5_atype_spake_factor_0, &k5_atype_spake_factor_1 };

c_typedef krb5_spake_factor aux_type_spake_factor;

c_global static const struct seq_info aux_seqinfo_spake_factor = { spake_factor_fields, (sizeof((spake_factor_fields))) / (sizeof((spake_factor_fields[0]))) };

c_global const struct atype_info k5_atype_spake_factor = { atype_sequence, (sizeof(krb5_spake_factor)), &aux_seqinfo_spake_factor };

c_typedef aux_type_spake_factor * aux_type_spake_factor_ptr;

c_fn static void * aux_loadptr_spake_factor_ptr(const void * p) {
  return *(aux_type_spake_factor_ptr *)p;
}

c_fn static void aux_storeptr_spake_factor_ptr(void * ptr, void * val) {
  *(aux_type_spake_factor_ptr *)val = ptr;
}

c_global static const struct ptr_info aux_info_spake_factor_ptr = { aux_loadptr_spake_factor_ptr, aux_storeptr_spake_factor_ptr, &k5_atype_spake_factor };

c_global const struct atype_info k5_atype_spake_factor_ptr = { atype_ptr, (sizeof(aux_type_spake_factor_ptr)), &aux_info_spake_factor_ptr };

c_typedef aux_type_spake_factor_ptr aux_type_seqof_spake_factor;

c_global const struct atype_info k5_atype_seqof_spake_factor = { atype_nullterm_sequence_of, (sizeof(aux_type_seqof_spake_factor)), &k5_atype_spake_factor_ptr };

c_typedef aux_type_seqof_spake_factor * aux_type_ptr_seqof_spake_factor;

c_fn static void * aux_loadptr_ptr_seqof_spake_factor(const void * p) {
  return *(aux_type_ptr_seqof_spake_factor *)p;
}

c_fn static void aux_storeptr_ptr_seqof_spake_factor(void * ptr, void * val) {
  *(aux_type_ptr_seqof_spake_factor *)val = ptr;
}

c_global static const struct ptr_info aux_info_ptr_seqof_spake_factor = { aux_loadptr_ptr_seqof_spake_factor, aux_storeptr_ptr_seqof_spake_factor, &k5_atype_seqof_spake_factor };

c_global const struct atype_info k5_atype_ptr_seqof_spake_factor = { atype_ptr, (sizeof(aux_type_ptr_seqof_spake_factor)), &aux_info_ptr_seqof_spake_factor };

c_fn krb5_error_code encode_krb5_spake_factor(const aux_type_spake_factor * rep, krb5_data * * code_out) {
  return k5_asn1_full_encode(rep, &k5_atype_spake_factor, code_out);
}

c_global extern int dummy;

c_fn krb5_error_code decode_krb5_spake_factor(const krb5_data * code, aux_type_spake_factor * * rep_out) {
  krb5_error_code ret;
  void * rep;
  *rep_out = ((void *)0);
  ret = k5_asn1_full_decode(code, &k5_atype_spake_factor, &rep);
  if (ret)
    return ret;
  *rep_out = rep;
  return 0;
}

c_global extern int dummy;

c_typedef krb5_spake_support aux_type_spake_support_0_untagged;

c_global const struct counted_info aux_info_spake_support_0_untagged = { (__builtin_offsetof(krb5_spake_support, groups) + 0 * ((sizeof((0 ? (aux_ptrtype_cseqof_int32 *)0 : &(((krb5_spake_support *)0)->groups)))))), (__builtin_offsetof(krb5_spake_support, ngroups) + 0 * ((sizeof((0 ? (aux_counttype_cseqof_int32 *)0 : &(((krb5_spake_support *)0)->ngroups)))))), 0, (sizeof((((krb5_spake_support *)0)->ngroups))), &k5_cntype_cseqof_int32 };

c_global const struct atype_info k5_atype_spake_support_0_untagged = { atype_counted, (sizeof(krb5_spake_support)), &aux_info_spake_support_0_untagged };

c_typedef aux_type_spake_support_0_untagged aux_type_spake_support_0;

c_global static const struct tagged_info aux_info_spake_support_0 = { 0, CONTEXT_SPECIFIC, CONSTRUCTED, 0, &k5_atype_spake_support_0_untagged };

c_global const struct atype_info k5_atype_spake_support_0 = { atype_tagged_thing, (sizeof(aux_type_spake_support_0)), &aux_info_spake_support_0 };

c_global static const struct atype_info * spake_support_fields[1] = { &k5_atype_spake_support_0 };

c_typedef krb5_spake_support aux_type_spake_support;

c_global static const struct seq_info aux_seqinfo_spake_support = { spake_support_fields, (sizeof((spake_support_fields))) / (sizeof((spake_support_fields[0]))) };

c_global const struct atype_info k5_atype_spake_support = { atype_sequence, (sizeof(krb5_spake_support)), &aux_seqinfo_spake_support };

c_typedef krb5_spake_challenge aux_type_spake_challenge_0_untagged;

c_global static const struct offset_info aux_info_spake_challenge_0_untagged = { (__builtin_offsetof(krb5_spake_challenge, group) + 0 * ((sizeof((0 ? (aux_type_int32 *)0 : &(((krb5_spake_challenge *)0)->group)))))), &k5_atype_int32 };

c_global const struct atype_info k5_atype_spake_challenge_0_untagged = { atype_offset, (sizeof(aux_type_spake_challenge_0_untagged)), &aux_info_spake_challenge_0_untagged };

c_typedef aux_type_spake_challenge_0_untagged aux_type_spake_challenge_0;

c_global static const struct tagged_info aux_info_spake_challenge_0 = { 0, CONTEXT_SPECIFIC, CONSTRUCTED, 0, &k5_atype_spake_challenge_0_untagged };

c_global const struct atype_info k5_atype_spake_challenge_0 = { atype_tagged_thing, (sizeof(aux_type_spake_challenge_0)), &aux_info_spake_challenge_0 };

c_typedef krb5_spake_challenge aux_type_spake_challenge_1_untagged;

c_global static const struct offset_info aux_info_spake_challenge_1_untagged = { (__builtin_offsetof(krb5_spake_challenge, pubkey) + 0 * ((sizeof((0 ? (aux_type_ostring_data *)0 : &(((krb5_spake_challenge *)0)->pubkey)))))), &k5_atype_ostring_data };

c_global const struct atype_info k5_atype_spake_challenge_1_untagged = { atype_offset, (sizeof(aux_type_spake_challenge_1_untagged)), &aux_info_spake_challenge_1_untagged };

c_typedef aux_type_spake_challenge_1_untagged aux_type_spake_challenge_1;

c_global static const struct tagged_info aux_info_spake_challenge_1 = { 1, CONTEXT_SPECIFIC, CONSTRUCTED, 0, &k5_atype_spake_challenge_1_untagged };

c_global const struct atype_info k5_atype_spake_challenge_1 = { atype_tagged_thing, (sizeof(aux_type_spake_challenge_1)), &aux_info_spake_challenge_1 };

c_typedef krb5_spake_challenge aux_type_spake_challenge_2_untagged;

c_global static const struct offset_info aux_info_spake_challenge_2_untagged = { (__builtin_offsetof(krb5_spake_challenge, factors) + 0 * ((sizeof((0 ? (aux_type_ptr_seqof_spake_factor *)0 : &(((krb5_spake_challenge *)0)->factors)))))), &k5_atype_ptr_seqof_spake_factor };

c_global const struct atype_info k5_atype_spake_challenge_2_untagged = { atype_offset, (sizeof(aux_type_spake_challenge_2_untagged)), &aux_info_spake_challenge_2_untagged };

c_typedef aux_type_spake_challenge_2_untagged aux_type_spake_challenge_2;

c_global static const struct tagged_info aux_info_spake_challenge_2 = { 2, CONTEXT_SPECIFIC, CONSTRUCTED, 0, &k5_atype_spake_challenge_2_untagged };

c_global const struct atype_info k5_atype_spake_challenge_2 = { atype_tagged_thing, (sizeof(aux_type_spake_challenge_2)), &aux_info_spake_challenge_2 };

c_global static const struct atype_info * spake_challenge_fields[3] = { &k5_atype_spake_challenge_0, &k5_atype_spake_challenge_1, &k5_atype_spake_challenge_2 };

c_typedef krb5_spake_challenge aux_type_spake_challenge;

c_global static const struct seq_info aux_seqinfo_spake_challenge = { spake_challenge_fields, (sizeof((spake_challenge_fields))) / (sizeof((spake_challenge_fields[0]))) };

c_global const struct atype_info k5_atype_spake_challenge = { atype_sequence, (sizeof(krb5_spake_challenge)), &aux_seqinfo_spake_challenge };

c_typedef krb5_spake_response aux_type_spake_response_0_untagged;

c_global static const struct offset_info aux_info_spake_response_0_untagged = { (__builtin_offsetof(krb5_spake_response, pubkey) + 0 * ((sizeof((0 ? (aux_type_ostring_data *)0 : &(((krb5_spake_response *)0)->pubkey)))))), &k5_atype_ostring_data };

c_global const struct atype_info k5_atype_spake_response_0_untagged = { atype_offset, (sizeof(aux_type_spake_response_0_untagged)), &aux_info_spake_response_0_untagged };

c_typedef aux_type_spake_response_0_untagged aux_type_spake_response_0;

c_global static const struct tagged_info aux_info_spake_response_0 = { 0, CONTEXT_SPECIFIC, CONSTRUCTED, 0, &k5_atype_spake_response_0_untagged };

c_global const struct atype_info k5_atype_spake_response_0 = { atype_tagged_thing, (sizeof(aux_type_spake_response_0)), &aux_info_spake_response_0 };

c_typedef krb5_spake_response aux_type_spake_response_1_untagged;

c_global static const struct offset_info aux_info_spake_response_1_untagged = { (__builtin_offsetof(krb5_spake_response, factor) + 0 * ((sizeof((0 ? (aux_type_encrypted_data *)0 : &(((krb5_spake_response *)0)->factor)))))), &k5_atype_encrypted_data };

c_global const struct atype_info k5_atype_spake_response_1_untagged = { atype_offset, (sizeof(aux_type_spake_response_1_untagged)), &aux_info_spake_response_1_untagged };

c_typedef aux_type_spake_response_1_untagged aux_type_spake_response_1;

c_global static const struct tagged_info aux_info_spake_response_1 = { 1, CONTEXT_SPECIFIC, CONSTRUCTED, 0, &k5_atype_spake_response_1_untagged };

c_global const struct atype_info k5_atype_spake_response_1 = { atype_tagged_thing, (sizeof(aux_type_spake_response_1)), &aux_info_spake_response_1 };

c_global static const struct atype_info * spake_response_fields[2] = { &k5_atype_spake_response_0, &k5_atype_spake_response_1 };

c_typedef krb5_spake_response aux_type_spake_response;

c_global static const struct seq_info aux_seqinfo_spake_response = { spake_response_fields, (sizeof((spake_response_fields))) / (sizeof((spake_response_fields[0]))) };

c_global const struct atype_info k5_atype_spake_response = { atype_sequence, (sizeof(krb5_spake_response)), &aux_seqinfo_spake_response };

c_typedef aux_type_spake_support aux_type_pa_spake_0;

c_global static const struct tagged_info aux_info_pa_spake_0 = { 0, CONTEXT_SPECIFIC, CONSTRUCTED, 0, &k5_atype_spake_support };

c_global const struct atype_info k5_atype_pa_spake_0 = { atype_tagged_thing, (sizeof(aux_type_pa_spake_0)), &aux_info_pa_spake_0 };

c_typedef aux_type_spake_challenge aux_type_pa_spake_1;

c_global static const struct tagged_info aux_info_pa_spake_1 = { 1, CONTEXT_SPECIFIC, CONSTRUCTED, 0, &k5_atype_spake_challenge };

c_global const struct atype_info k5_atype_pa_spake_1 = { atype_tagged_thing, (sizeof(aux_type_pa_spake_1)), &aux_info_pa_spake_1 };

c_typedef aux_type_spake_response aux_type_pa_spake_2;

c_global static const struct tagged_info aux_info_pa_spake_2 = { 2, CONTEXT_SPECIFIC, CONSTRUCTED, 0, &k5_atype_spake_response };

c_global const struct atype_info k5_atype_pa_spake_2 = { atype_tagged_thing, (sizeof(aux_type_pa_spake_2)), &aux_info_pa_spake_2 };

c_typedef aux_type_encrypted_data aux_type_pa_spake_3;

c_global static const struct tagged_info aux_info_pa_spake_3 = { 3, CONTEXT_SPECIFIC, CONSTRUCTED, 0, &k5_atype_encrypted_data };

c_global const struct atype_info k5_atype_pa_spake_3 = { atype_tagged_thing, (sizeof(aux_type_pa_spake_3)), &aux_info_pa_spake_3 };

c_global static const struct atype_info * pa_spake_alternatives[4] = { &k5_atype_pa_spake_0, &k5_atype_pa_spake_1, &k5_atype_pa_spake_2, &k5_atype_pa_spake_3 };

c_typedef union krb5_spake_message_choices aux_ptrtype_pa_spake_choice;

c_typedef enum krb5_spake_msgtype aux_counttype_pa_spake_choice;

c_global static const struct choice_info aux_info_pa_spake_choice = { pa_spake_alternatives, (sizeof((pa_spake_alternatives))) / (sizeof((pa_spake_alternatives[0]))) };

c_global const struct cntype_info k5_cntype_pa_spake_choice = { cntype_choice, &aux_info_pa_spake_choice };

c_typedef krb5_pa_spake aux_type_pa_spake;

c_global const struct counted_info aux_info_pa_spake = { (__builtin_offsetof(krb5_pa_spake, u) + 0 * ((sizeof((0 ? (aux_ptrtype_pa_spake_choice *)0 : &(((krb5_pa_spake *)0)->u)))))), (__builtin_offsetof(krb5_pa_spake, choice) + 0 * ((sizeof((0 ? (aux_counttype_pa_spake_choice *)0 : &(((krb5_pa_spake *)0)->choice)))))), 1, (sizeof((((krb5_pa_spake *)0)->choice))), &k5_cntype_pa_spake_choice };

c_global const struct atype_info k5_atype_pa_spake = { atype_counted, (sizeof(krb5_pa_spake)), &aux_info_pa_spake };

c_fn krb5_error_code encode_krb5_pa_spake(const aux_type_pa_spake * rep, krb5_data * * code_out) {
  return k5_asn1_full_encode(rep, &k5_atype_pa_spake, code_out);
}

c_global extern int dummy;

c_fn krb5_error_code decode_krb5_pa_spake(const krb5_data * code, aux_type_pa_spake * * rep_out) {
  krb5_error_code ret;
  void * rep;
  *rep_out = ((void *)0);
  ret = k5_asn1_full_decode(code, &k5_atype_pa_spake, &rep);
  if (ret)
    return ret;
  *rep_out = rep;
  return 0;
}

c_global extern int dummy;

c_tu_end sourceTU

end Krb5.LibKrb5Asn1.Asn1KEncode
