import C99.DSL

set_option maxRecDepth 2000000
set_option maxHeartbeats 0

namespace Krb5.LibKrb5Krb.Kfree

open C99

c_tu_begin sourceTU "src/lib/krb5/krb/kfree.c"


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

c_struct _krb5_octet_data {
  krb5_magic magic;
  unsigned int length;
  krb5_octet * data;
};

c_typedef struct _krb5_octet_data krb5_octet_data;

c_struct krb5_principal_data {
  krb5_magic magic;
  krb5_data realm;
  krb5_data * data;
  krb5_int32 length;
  krb5_int32 type;
};

c_typedef struct krb5_principal_data krb5_principal_data;

c_typedef krb5_principal_data * krb5_principal;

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

c_struct _krb5_tkt_authent {
  krb5_magic magic;
  krb5_ticket * ticket;
  krb5_authenticator * authenticator;
  krb5_flags ap_options;
};

c_typedef struct _krb5_tkt_authent krb5_tkt_authent;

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

c_proto void krb5_free_tgt_creds(krb5_context context, krb5_creds * * tgts);

c_proto void krb5_free_principal(krb5_context context, krb5_principal val);

c_proto void krb5_free_authenticator(krb5_context context, krb5_authenticator * val);

c_proto void krb5_free_addresses(krb5_context context, krb5_address * * val);

c_proto void krb5_free_authdata(krb5_context context, krb5_authdata * * val);

c_proto void krb5_free_ticket(krb5_context context, krb5_ticket * val);

c_proto void krb5_free_error(krb5_context context, krb5_error * val);

c_proto void krb5_free_creds(krb5_context context, krb5_creds * val);

c_proto void krb5_free_cred_contents(krb5_context context, krb5_creds * val);

c_proto void krb5_free_checksum(krb5_context context, krb5_checksum * val);

c_proto void krb5_free_checksum_contents(krb5_context context, krb5_checksum * val);

c_proto void krb5_free_keyblock(krb5_context context, krb5_keyblock * val);

c_proto void krb5_free_keyblock_contents(krb5_context context, krb5_keyblock * key);

c_proto void krb5_free_ap_rep_enc_part(krb5_context context, krb5_ap_rep_enc_part * val);

c_proto void krb5_free_data(krb5_context context, krb5_data * val);

c_proto void krb5_free_octet_data(krb5_context context, krb5_octet_data * val);

c_proto void krb5_free_data_contents(krb5_context context, krb5_data * val);

c_proto void krb5_free_unparsed_name(krb5_context context, char * val);

c_proto void krb5_free_string(krb5_context context, char * val);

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

c_typedef krb5_etype_info_entry * * krb5_etype_info;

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

c_proto void krb5int_c_free_keyblock(krb5_context arg0, krb5_keyblock * key);

c_proto void krb5int_c_free_keyblock_contents(krb5_context arg0, krb5_keyblock * arg1);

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

c_proto void krb5_free_etype_info(krb5_context arg0, krb5_etype_info arg1);

c_proto void krb5_free_sam_challenge_2(krb5_context arg0, krb5_sam_challenge_2 * arg1);

c_proto void krb5_free_sam_challenge_2_body(krb5_context arg0, krb5_sam_challenge_2_body * arg1);

c_proto void krb5_free_sam_response_2(krb5_context arg0, krb5_sam_response_2 * arg1);

c_proto void krb5_free_enc_sam_response_enc_2(krb5_context arg0, krb5_enc_sam_response_enc_2 * arg1);

c_proto void krb5_free_sam_challenge_2_contents(krb5_context arg0, krb5_sam_challenge_2 * arg1);

c_proto void krb5_free_sam_challenge_2_body_contents(krb5_context arg0, krb5_sam_challenge_2_body * arg1);

c_proto void krb5_free_sam_response_2_contents(krb5_context arg0, krb5_sam_response_2 * arg1);

c_proto void krb5_free_enc_sam_response_enc_2_contents(krb5_context arg0, krb5_enc_sam_response_enc_2 * arg1);

c_proto void krb5_free_pa_enc_ts(krb5_context arg0, krb5_pa_enc_ts * arg1);

c_proto void krb5_free_pa_for_user(krb5_context arg0, krb5_pa_for_user * arg1);

c_proto void krb5_free_s4u_userid_contents(krb5_context arg0, krb5_s4u_userid * arg1);

c_proto void krb5_free_pa_s4u_x509_user(krb5_context arg0, krb5_pa_s4u_x509_user * arg1);

c_proto void krb5_free_pa_pac_req(krb5_context arg0, krb5_pa_pac_req * arg1);

c_proto void krb5_free_fast_armor(krb5_context arg0, krb5_fast_armor * arg1);

c_proto void krb5_free_fast_armored_req(krb5_context arg0, krb5_fast_armored_req * arg1);

c_proto void krb5_free_fast_req(krb5_context arg0, krb5_fast_req * arg1);

c_proto void krb5_free_fast_finished(krb5_context arg0, krb5_fast_finished * arg1);

c_proto void krb5_free_fast_response(krb5_context arg0, krb5_fast_response * arg1);

c_proto void krb5_free_ad_kdcissued(krb5_context arg0, krb5_ad_kdcissued * arg1);

c_proto void krb5_free_iakerb_header(krb5_context arg0, krb5_iakerb_header * arg1);

c_proto void krb5_free_iakerb_finished(krb5_context arg0, krb5_iakerb_finished * arg1);

c_proto void k5_free_algorithm_identifier(krb5_context context, krb5_algorithm_identifier * val);

c_proto void k5_free_otp_tokeninfo(krb5_context context, krb5_otp_tokeninfo * val);

c_proto void k5_free_pa_otp_challenge(krb5_context context, krb5_pa_otp_challenge * val);

c_proto void k5_free_pa_otp_req(krb5_context context, krb5_pa_otp_req * val);

c_proto void k5_free_kkdcp_message(krb5_context context, krb5_kkdcp_message * val);

c_proto void k5_free_cammac(krb5_context context, krb5_cammac * val);

c_proto void k5_free_secure_cookie(krb5_context context, krb5_secure_cookie * val);

c_fwd struct plugin_file_handle;

c_struct plugin_dir_handle {
  struct plugin_file_handle * * files;
};

c_proto void k5_free_data_ptr_list(krb5_data * * list);

c_proto void k5_zapfree_pa_data(krb5_pa_data * * val);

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

c_proto void krb5_free_priv(krb5_context arg0, krb5_priv * arg1);

c_proto void krb5_free_priv_enc_part(krb5_context arg0, krb5_priv_enc_part * arg1);

c_proto void krb5_free_authenticator_contents(krb5_context arg0, krb5_authenticator * arg1);

c_proto void krb5_free_address(krb5_context arg0, krb5_address * arg1);

c_proto void krb5_free_enc_tkt_part(krb5_context arg0, krb5_enc_tkt_part * arg1);

c_proto void krb5_free_tickets(krb5_context arg0, krb5_ticket * * arg1);

c_proto void krb5_free_kdc_req(krb5_context arg0, krb5_kdc_req * arg1);

c_proto void krb5_free_kdc_rep(krb5_context arg0, krb5_kdc_rep * arg1);

c_proto void krb5_free_last_req(krb5_context arg0, krb5_last_req_entry * * arg1);

c_proto void krb5_free_enc_kdc_rep_part(krb5_context arg0, krb5_enc_kdc_rep_part * arg1);

c_proto void krb5_free_ap_req(krb5_context arg0, krb5_ap_req * arg1);

c_proto void krb5_free_ap_rep(krb5_context arg0, krb5_ap_rep * arg1);

c_proto void krb5_free_cred(krb5_context arg0, krb5_cred * arg1);

c_proto void krb5_free_cred_enc_part(krb5_context arg0, krb5_cred_enc_part * arg1);

c_proto void krb5_free_pa_data(krb5_context arg0, krb5_pa_data * * arg1);

c_proto void krb5_free_tkt_authent(krb5_context arg0, krb5_tkt_authent * arg1);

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

c_proto void k5_free_spake_factor(krb5_context context, krb5_spake_factor * val);

c_proto void k5_free_pa_spake(krb5_context context, krb5_pa_spake * val);

c_fn void krb5_free_address(krb5_context context, krb5_address * val) {
  if (val == ((void *)0))
    return;
  free(val->contents);
  free(val);
}

c_fn void krb5_free_addresses(krb5_context context, krb5_address * * val) {
  krb5_address * * temp;
  if (val == ((void *)0))
    return;
  for (temp = val; *temp; temp++) {
    free((*temp)->contents);
    free(*temp);
  }
  free(val);
}

c_fn void krb5_free_ap_rep(krb5_context context, krb5_ap_rep * val) {
  if (val == ((void *)0))
    return;
  free(val->enc_part.ciphertext.data);
  free(val);
}

c_fn void krb5_free_ap_req(krb5_context context, krb5_ap_req * val) {
  if (val == ((void *)0))
    return;
  krb5_free_ticket(context, val->ticket);
  free(val->authenticator.ciphertext.data);
  free(val);
}

c_fn void krb5_free_ap_rep_enc_part(krb5_context context, krb5_ap_rep_enc_part * val) {
  if (val == ((void *)0))
    return;
  krb5_free_keyblock(context, val->subkey);
  free(val);
}

c_fn void krb5_free_authenticator_contents(krb5_context context, krb5_authenticator * val) {
  if (val == ((void *)0))
    return;
  krb5_free_checksum(context, val->checksum);
  val->checksum = 0;
  krb5_free_principal(context, val->client);
  val->client = 0;
  krb5_free_keyblock(context, val->subkey);
  val->subkey = 0;
  krb5_free_authdata(context, val->authorization_data);
  val->authorization_data = 0;
}

c_fn void krb5_free_authenticator(krb5_context context, krb5_authenticator * val) {
  if (val == ((void *)0))
    return;
  krb5_free_authenticator_contents(context, val);
  free(val);
}

c_fn void krb5_free_checksum(krb5_context context, krb5_checksum * val) {
  if (val == ((void *)0))
    return;
  krb5_free_checksum_contents(context, val);
  free(val);
}

c_fn void krb5_free_checksum_contents(krb5_context context, krb5_checksum * val) {
  if (val == ((void *)0))
    return;
  free(val->contents);
  val->contents = ((void *)0);
  val->length = 0;
}

c_fn void krb5_free_cred(krb5_context context, krb5_cred * val) {
  if (val == ((void *)0))
    return;
  krb5_free_tickets(context, val->tickets);
  free(val->enc_part.ciphertext.data);
  free(val);
}

c_fn void krb5_free_cred_contents(krb5_context context, krb5_creds * val) {
  if (val == ((void *)0))
    return;
  krb5_free_principal(context, val->client);
  val->client = 0;
  krb5_free_principal(context, val->server);
  val->server = 0;
  krb5_free_keyblock_contents(context, &val->keyblock);
  free(val->ticket.data);
  val->ticket.data = 0;
  free(val->second_ticket.data);
  val->second_ticket.data = 0;
  krb5_free_addresses(context, val->addresses);
  val->addresses = 0;
  krb5_free_authdata(context, val->authdata);
  val->authdata = 0;
}

c_fn void krb5_free_cred_enc_part(krb5_context context, krb5_cred_enc_part * val) {
  krb5_cred_info * * temp;
  if (val == ((void *)0))
    return;
  krb5_free_address(context, val->r_address);
  val->r_address = 0;
  krb5_free_address(context, val->s_address);
  val->s_address = 0;
  if (val->ticket_info) {
    for (temp = val->ticket_info; *temp; temp++) {
      krb5_free_keyblock(context, (*temp)->session);
      krb5_free_principal(context, (*temp)->client);
      krb5_free_principal(context, (*temp)->server);
      krb5_free_addresses(context, (*temp)->caddrs);
      free(*temp);
    }
    free(val->ticket_info);
    val->ticket_info = 0;
  }
}

c_fn void krb5_free_creds(krb5_context context, krb5_creds * val) {
  if (val == ((void *)0))
    return;
  krb5_free_cred_contents(context, val);
  free(val);
}

c_fn void krb5_free_data(krb5_context context, krb5_data * val) {
  if (val == ((void *)0))
    return;
  free(val->data);
  free(val);
}

c_fn void krb5_free_octet_data(krb5_context context, krb5_octet_data * val) {
  if (val == ((void *)0))
    return;
  free(val->data);
  free(val);
}

c_fn void krb5_free_data_contents(krb5_context context, krb5_data * val) {
  if (val == ((void *)0))
    return;
  free(val->data);
  val->data = ((void *)0);
  val->length = 0;
}

c_fn void krb5_free_enc_data(krb5_context context, krb5_enc_data * val) {
  if (val == ((void *)0))
    return;
  krb5_free_data_contents(context, &val->ciphertext);
  free(val);
}

c_fn void krb5_free_etype_info(krb5_context context, krb5_etype_info info) {
  size_t i;
  if (info == ((void *)0))
    return;
  for (i = 0; info[i] != ((void *)0); i++) {
    free(info[i]->salt);
    krb5_free_data_contents(context, &info[i]->s2kparams);
    free(info[i]);
  }
  free(info);
}

c_fn void krb5_free_enc_kdc_rep_part(krb5_context context, krb5_enc_kdc_rep_part * val) {
  if (val == ((void *)0))
    return;
  krb5_free_keyblock(context, val->session);
  krb5_free_last_req(context, val->last_req);
  krb5_free_principal(context, val->server);
  krb5_free_addresses(context, val->caddrs);
  krb5_free_pa_data(context, val->enc_padata);
  free(val);
}

c_fn void krb5_free_enc_tkt_part(krb5_context context, krb5_enc_tkt_part * val) {
  if (val == ((void *)0))
    return;
  krb5_free_keyblock(context, val->session);
  krb5_free_principal(context, val->client);
  free(val->transited.tr_contents.data);
  krb5_free_addresses(context, val->caddrs);
  krb5_free_authdata(context, val->authorization_data);
  free(val);
}

c_fn void krb5_free_error(krb5_context context, krb5_error * val) {
  if (val == ((void *)0))
    return;
  krb5_free_principal(context, val->client);
  krb5_free_principal(context, val->server);
  free(val->text.data);
  free(val->e_data.data);
  free(val);
}

c_fn void krb5_free_kdc_rep(krb5_context context, krb5_kdc_rep * val) {
  if (val == ((void *)0))
    return;
  krb5_free_pa_data(context, val->padata);
  krb5_free_principal(context, val->client);
  krb5_free_ticket(context, val->ticket);
  free(val->enc_part.ciphertext.data);
  krb5_free_enc_kdc_rep_part(context, val->enc_part2);
  free(val);
}

c_fn void krb5_free_kdc_req(krb5_context context, krb5_kdc_req * val) {
  if (val == ((void *)0))
    return;
  krb5_free_pa_data(context, val->padata);
  krb5_free_principal(context, val->client);
  krb5_free_principal(context, val->server);
  free(val->ktype);
  krb5_free_addresses(context, val->addresses);
  free(val->authorization_data.ciphertext.data);
  krb5_free_authdata(context, val->unenc_authdata);
  krb5_free_tickets(context, val->second_ticket);
  free(val);
}

c_fn void krb5_free_keyblock_contents(krb5_context context, krb5_keyblock * key) {
  krb5int_c_free_keyblock_contents(context, key);
}

c_fn void krb5_free_keyblock(krb5_context context, krb5_keyblock * val) {
  krb5int_c_free_keyblock(context, val);
}

c_fn void krb5_free_last_req(krb5_context context, krb5_last_req_entry * * val) {
  krb5_last_req_entry * * temp;
  if (val == ((void *)0))
    return;
  for (temp = val; *temp; temp++)
    free(*temp);
  free(val);
}

c_fn void k5_zapfree_pa_data(krb5_pa_data * * val) {
  krb5_pa_data * * pa;
  if (val == ((void *)0))
    return;
  for (pa = val; *pa != ((void *)0); pa++) {
    zapfree((*pa)->contents, (*pa)->length);
    zapfree(*pa, (sizeof((**pa))));
  }
  free(val);
}

c_fn void krb5_free_pa_data(krb5_context context, krb5_pa_data * * val) {
  krb5_pa_data * * temp;
  if (val == ((void *)0))
    return;
  for (temp = val; *temp; temp++) {
    free((*temp)->contents);
    free(*temp);
  }
  free(val);
}

c_fn void krb5_free_principal(krb5_context context, krb5_principal val) {
  krb5_int32 i;
  if (!val)
    return;
  if (val->data) {
    i = val->length;
    while (.-i >= 0)
      free(val->data[i].data);
    free(val->data);
  }
  free(val->realm.data);
  free(val);
}

c_fn void krb5_free_priv(krb5_context context, krb5_priv * val) {
  if (val == ((void *)0))
    return;
  free(val->enc_part.ciphertext.data);
  free(val);
}

c_fn void krb5_free_priv_enc_part(krb5_context context, krb5_priv_enc_part * val) {
  if (val == ((void *)0))
    return;
  free(val->user_data.data);
  krb5_free_address(context, val->r_address);
  krb5_free_address(context, val->s_address);
  free(val);
}

c_fn void krb5_free_safe(krb5_context context, krb5_safe * val) {
  if (val == ((void *)0))
    return;
  free(val->user_data.data);
  krb5_free_address(context, val->r_address);
  krb5_free_address(context, val->s_address);
  krb5_free_checksum(context, val->checksum);
  free(val);
}

c_fn void krb5_free_ticket(krb5_context context, krb5_ticket * val) {
  if (val == ((void *)0))
    return;
  krb5_free_principal(context, val->server);
  free(val->enc_part.ciphertext.data);
  krb5_free_enc_tkt_part(context, val->enc_part2);
  free(val);
}

c_fn void krb5_free_tickets(krb5_context context, krb5_ticket * * val) {
  krb5_ticket * * temp;
  if (val == ((void *)0))
    return;
  for (temp = val; *temp; temp++)
    krb5_free_ticket(context, *temp);
  free(val);
}

c_fn void krb5_free_tgt_creds(krb5_context context, krb5_creds * * tgts) {
  krb5_creds * * tgtpp;
  if (tgts == ((void *)0))
    return;
  for (tgtpp = tgts; *tgtpp; tgtpp++)
    krb5_free_creds(context, *tgtpp);
  free(tgts);
}

c_fn void krb5_free_tkt_authent(krb5_context context, krb5_tkt_authent * val) {
  if (val == ((void *)0))
    return;
  krb5_free_ticket(context, val->ticket);
  krb5_free_authenticator(context, val->authenticator);
  free(val);
}

c_fn void krb5_free_unparsed_name(krb5_context context, char * val) {
  if (val != ((void *)0))
    free(val);
}

c_fn void krb5_free_string(krb5_context context, char * val) {
  free(val);
}

c_fn void krb5_free_sam_challenge_2(krb5_context ctx, krb5_sam_challenge_2 * sc2) {
  if (!sc2)
    return;
  krb5_free_sam_challenge_2_contents(ctx, sc2);
  free(sc2);
}

c_fn void krb5_free_sam_challenge_2_contents(krb5_context ctx, krb5_sam_challenge_2 * sc2) {
  krb5_checksum * * cksump;
  if (!sc2)
    return;
  if (sc2->sam_challenge_2_body.data)
    krb5_free_data_contents(ctx, &sc2->sam_challenge_2_body);
  if (sc2->sam_cksum) {
    cksump = sc2->sam_cksum;
    while (*cksump) {
      krb5_free_checksum(ctx, *cksump);
      cksump++;
    }
    free(sc2->sam_cksum);
    sc2->sam_cksum = 0;
  }
}

c_fn void krb5_free_sam_challenge_2_body(krb5_context ctx, krb5_sam_challenge_2_body * sc2) {
  if (!sc2)
    return;
  krb5_free_sam_challenge_2_body_contents(ctx, sc2);
  free(sc2);
}

c_fn void krb5_free_sam_challenge_2_body_contents(krb5_context ctx, krb5_sam_challenge_2_body * sc2) {
  if (!sc2)
    return;
  if (sc2->sam_type_name.data)
    krb5_free_data_contents(ctx, &sc2->sam_type_name);
  if (sc2->sam_track_id.data)
    krb5_free_data_contents(ctx, &sc2->sam_track_id);
  if (sc2->sam_challenge_label.data)
    krb5_free_data_contents(ctx, &sc2->sam_challenge_label);
  if (sc2->sam_challenge.data)
    krb5_free_data_contents(ctx, &sc2->sam_challenge);
  if (sc2->sam_response_prompt.data)
    krb5_free_data_contents(ctx, &sc2->sam_response_prompt);
  if (sc2->sam_pk_for_sad.data)
    krb5_free_data_contents(ctx, &sc2->sam_pk_for_sad);
}

c_fn void krb5_free_sam_response_2(krb5_context ctx, krb5_sam_response_2 * sr2) {
  if (!sr2)
    return;
  krb5_free_sam_response_2_contents(ctx, sr2);
  free(sr2);
}

c_fn void krb5_free_sam_response_2_contents(krb5_context ctx, krb5_sam_response_2 * sr2) {
  if (!sr2)
    return;
  if (sr2->sam_track_id.data)
    krb5_free_data_contents(ctx, &sr2->sam_track_id);
  if (sr2->sam_enc_nonce_or_sad.ciphertext.data)
    krb5_free_data_contents(ctx, &sr2->sam_enc_nonce_or_sad.ciphertext);
}

c_fn void krb5_free_enc_sam_response_enc_2(krb5_context ctx, krb5_enc_sam_response_enc_2 * esre2) {
  if (!esre2)
    return;
  krb5_free_enc_sam_response_enc_2_contents(ctx, esre2);
  free(esre2);
}

c_fn void krb5_free_enc_sam_response_enc_2_contents(krb5_context ctx, krb5_enc_sam_response_enc_2 * esre2) {
  if (!esre2)
    return;
  if (esre2->sam_sad.data)
    krb5_free_data_contents(ctx, &esre2->sam_sad);
}

c_fn void krb5_free_pa_enc_ts(krb5_context ctx, krb5_pa_enc_ts * pa_enc_ts) {
  if (!pa_enc_ts)
    return;
  free(pa_enc_ts);
}

c_fn void krb5_free_pa_for_user(krb5_context context, krb5_pa_for_user * req) {
  if (req == ((void *)0))
    return;
  krb5_free_principal(context, req->user);
  req->user = ((void *)0);
  krb5_free_checksum_contents(context, &req->cksum);
  krb5_free_data_contents(context, &req->auth_package);
  free(req);
}

c_fn void krb5_free_s4u_userid_contents(krb5_context context, krb5_s4u_userid * user_id) {
  if (user_id == ((void *)0))
    return;
  user_id->nonce = 0;
  krb5_free_principal(context, user_id->user);
  user_id->user = ((void *)0);
  krb5_free_data_contents(context, &user_id->subject_cert);
  user_id->subject_cert.length = 0;
  user_id->subject_cert.data = ((void *)0);
  user_id->options = 0;
}

c_fn void krb5_free_pa_s4u_x509_user(krb5_context context, krb5_pa_s4u_x509_user * req) {
  if (req == ((void *)0))
    return;
  krb5_free_s4u_userid_contents(context, &req->user_id);
  krb5_free_checksum_contents(context, &req->cksum);
  free(req);
}

c_fn void krb5_free_pa_pac_req(krb5_context context, krb5_pa_pac_req * req) {
  free(req);
}

c_fn void krb5_free_fast_req(krb5_context context, krb5_fast_req * val) {
  if (val == ((void *)0))
    return;
  krb5_free_kdc_req(context, val->req_body);
  free(val);
}

c_fn void krb5_free_fast_armor(krb5_context context, krb5_fast_armor * val) {
  if (val == ((void *)0))
    return;
  krb5_free_data_contents(context, &val->armor_value);
  free(val);
}

c_fn void krb5_free_fast_response(krb5_context context, krb5_fast_response * val) {
  if (!val)
    return;
  krb5_free_pa_data(context, val->padata);
  krb5_free_fast_finished(context, val->finished);
  krb5_free_keyblock(context, val->strengthen_key);
  free(val);
}

c_fn void krb5_free_fast_finished(krb5_context context, krb5_fast_finished * val) {
  if (!val)
    return;
  krb5_free_principal(context, val->client);
  krb5_free_checksum_contents(context, &val->ticket_checksum);
  free(val);
}

c_fn void krb5_free_fast_armored_req(krb5_context context, krb5_fast_armored_req * val) {
  if (val == ((void *)0))
    return;
  if (val->armor)
    krb5_free_fast_armor(context, val->armor);
  krb5_free_data_contents(context, &val->enc_part.ciphertext);
  if (val->req_checksum.contents)
    krb5_free_checksum_contents(context, &val->req_checksum);
  free(val);
}

c_fn void k5_free_data_ptr_list(krb5_data * * list) {
  size_t i;
  for (i = 0; list != ((void *)0) && list[i] != ((void *)0); i++)
    krb5_free_data(((void *)0), list[i]);
  free(list);
}

c_fn void krb5int_free_data_list(krb5_context context, krb5_data * data) {
  size_t i;
  if (data == ((void *)0))
    return;
  for (i = 0; data[i].data != ((void *)0); i++)
    free(data[i].data);
  free(data);
}

c_fn void krb5_free_ad_kdcissued(krb5_context context, krb5_ad_kdcissued * val) {
  if (val == ((void *)0))
    return;
  krb5_free_checksum_contents(context, &val->ad_checksum);
  krb5_free_principal(context, val->i_principal);
  krb5_free_authdata(context, val->elements);
  free(val);
}

c_fn void krb5_free_iakerb_header(krb5_context context, krb5_iakerb_header * val) {
  if (val == ((void *)0))
    return;
  krb5_free_data_contents(context, &val->target_realm);
  krb5_free_data(context, val->cookie);
  free(val);
}

c_fn void krb5_free_iakerb_finished(krb5_context context, krb5_iakerb_finished * val) {
  if (val == ((void *)0))
    return;
  krb5_free_checksum_contents(context, &val->checksum);
  free(val);
}

c_fn void k5_free_algorithm_identifier(krb5_context context, krb5_algorithm_identifier * val) {
  if (val == ((void *)0))
    return;
  free(val->algorithm.data);
  free(val->parameters.data);
  free(val);
}

c_fn void k5_free_otp_tokeninfo(krb5_context context, krb5_otp_tokeninfo * val) {
  krb5_algorithm_identifier * * alg;
  if (val == ((void *)0))
    return;
  free(val->vendor.data);
  free(val->challenge.data);
  free(val->token_id.data);
  free(val->alg_id.data);
  for (alg = val->supported_hash_alg; alg != ((void *)0) && *alg != ((void *)0); alg++)
    k5_free_algorithm_identifier(context, *alg);
  free(val->supported_hash_alg);
  free(val);
}

c_fn void k5_free_pa_otp_challenge(krb5_context context, krb5_pa_otp_challenge * val) {
  krb5_otp_tokeninfo * * ti;
  if (val == ((void *)0))
    return;
  free(val->nonce.data);
  free(val->service.data);
  for (ti = val->tokeninfo; *ti != ((void *)0); ti++)
    k5_free_otp_tokeninfo(context, *ti);
  free(val->tokeninfo);
  free(val->salt.data);
  free(val->s2kparams.data);
  free(val);
}

c_fn void k5_free_pa_otp_req(krb5_context context, krb5_pa_otp_req * val) {
  if (val == ((void *)0))
    return;
  val->flags = 0;
  free(val->nonce.data);
  free(val->enc_data.ciphertext.data);
  if (val->hash_alg != ((void *)0))
    k5_free_algorithm_identifier(context, val->hash_alg);
  free(val->otp_value.data);
  free(val->pin.data);
  free(val->challenge.data);
  free(val->counter.data);
  free(val->token_id.data);
  free(val->alg_id.data);
  free(val->vendor.data);
  free(val);
}

c_fn void k5_free_kkdcp_message(krb5_context context, krb5_kkdcp_message * val) {
  if (val == ((void *)0))
    return;
  free(val->target_domain.data);
  free(val->kerb_message.data);
  free(val);
}

c_fn static void free_vmac(krb5_context context, krb5_verifier_mac * val) {
  if (val == ((void *)0))
    return;
  krb5_free_principal(context, val->princ);
  krb5_free_checksum_contents(context, &val->checksum);
  free(val);
}

c_fn void k5_free_cammac(krb5_context context, krb5_cammac * val) {
  krb5_verifier_mac * * vp;
  if (val == ((void *)0))
    return;
  krb5_free_authdata(context, val->elements);
  free_vmac(context, val->kdc_verifier);
  free_vmac(context, val->svc_verifier);
  for (vp = val->other_verifiers; vp != ((void *)0) && *vp != ((void *)0); vp++)
    free_vmac(context, *vp);
  free(val->other_verifiers);
  free(val);
}

c_fn void k5_free_secure_cookie(krb5_context context, krb5_secure_cookie * val) {
  if (val == ((void *)0))
    return;
  k5_zapfree_pa_data(val->data);
  free(val);
}

c_fn void k5_free_spake_factor(krb5_context context, krb5_spake_factor * val) {
  if (val == ((void *)0))
    return;
  if (val->data != ((void *)0))
    zapfree(val->data->data, val->data->length);
  free(val->data);
  free(val);
}

c_fn void k5_free_pa_spake(krb5_context context, krb5_pa_spake * val) {
  krb5_spake_factor * * f;
  if (val == ((void *)0))
    return;
  switch (val->choice) {
  case SPAKE_MSGTYPE_SUPPORT:
    free(val->u.support.groups);
  break;
  case SPAKE_MSGTYPE_CHALLENGE:
    krb5_free_data_contents(context, &val->u.challenge.pubkey);
  for (f = val->u.challenge.factors; f != ((void *)0) && *f != ((void *)0); f++)
    k5_free_spake_factor(context, *f);
  free(val->u.challenge.factors);
  break;
  case SPAKE_MSGTYPE_RESPONSE:
    krb5_free_data_contents(context, &val->u.response.pubkey);
  krb5_free_data_contents(context, &val->u.response.factor.ciphertext);
  break;
  case SPAKE_MSGTYPE_ENCDATA:
    krb5_free_data_contents(context, &val->u.encdata.ciphertext);
  break;
  default:
    break;
  }
  free(val);
}

c_tu_end sourceTU

end Krb5.LibKrb5Krb.Kfree
