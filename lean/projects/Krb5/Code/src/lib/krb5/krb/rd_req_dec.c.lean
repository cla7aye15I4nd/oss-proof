import C99.DSL

set_option maxRecDepth 2000000
set_option maxHeartbeats 0

namespace Krb5.LibKrb5Krb.RdReqDec

open C99

c_tu_begin sourceTU "src/lib/krb5/krb/rd_req_dec.c"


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

c_typedef unsigned int krb5_kvno;

c_typedef krb5_int32 krb5_addrtype;

c_typedef krb5_int32 krb5_enctype;

c_typedef krb5_int32 krb5_cksumtype;

c_typedef krb5_int32 krb5_authdatatype;

c_typedef krb5_int32 krb5_keyusage;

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

c_proto krb5_error_code krb5_c_decrypt(krb5_context context, const krb5_keyblock * key, krb5_keyusage usage, const krb5_data * cipher_state, const krb5_enc_data * input, krb5_data * output);

c_proto krb5_error_code krb5_c_enctype_compare(krb5_context context, krb5_enctype e1, krb5_enctype e2, krb5_boolean * similar);

c_proto krb5_error_code krb5_k_create_key(krb5_context context, const krb5_keyblock * key_data, krb5_key * out);

c_proto void krb5_k_free_key(krb5_context context, krb5_key key);

c_proto krb5_enctype krb5_k_key_enctype(krb5_context context, krb5_key key);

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

c_struct _krb5_ap_req {
  krb5_magic magic;
  krb5_flags ap_options;
  krb5_ticket * ticket;
  krb5_enc_data authenticator;
};

c_typedef struct _krb5_ap_req krb5_ap_req;

c_typedef krb5_error_code (*krb5_mk_req_checksum_func)(krb5_context, krb5_auth_context, void *, krb5_data * *);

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

c_proto krb5_error_code krb5_kt_get_entry(krb5_context context, krb5_keytab keytab, krb5_const_principal principal, krb5_kvno vno, krb5_enctype enctype, krb5_keytab_entry * entry);

c_proto krb5_error_code krb5_kt_start_seq_get(krb5_context context, krb5_keytab keytab, krb5_kt_cursor * cursor);

c_proto krb5_error_code krb5_kt_next_entry(krb5_context context, krb5_keytab keytab, krb5_keytab_entry * entry, krb5_kt_cursor * cursor);

c_proto krb5_error_code krb5_kt_end_seq_get(krb5_context context, krb5_keytab keytab, krb5_kt_cursor * cursor);

c_proto krb5_error_code krb5_get_permitted_enctypes(krb5_context context, krb5_enctype * * ktypes);

c_proto krb5_error_code krb5_unparse_name(krb5_context context, krb5_const_principal principal, char * * name);

c_proto krb5_boolean krb5_address_search(krb5_context context, const krb5_address * addr, krb5_address *const * addrlist);

c_proto krb5_boolean krb5_principal_compare(krb5_context context, krb5_const_principal princ1, krb5_const_principal princ2);

c_proto krb5_error_code krb5_copy_keyblock_contents(krb5_context context, const krb5_keyblock * from, krb5_keyblock * to);

c_proto krb5_error_code krb5_copy_principal(krb5_context context, krb5_const_principal inprinc, krb5_principal * outprinc);

c_proto krb5_error_code krb5_copy_ticket(krb5_context context, const krb5_ticket * from, krb5_ticket * * pto);

c_proto krb5_error_code krb5_free_keytab_entry_contents(krb5_context context, krb5_keytab_entry * entry);

c_proto void krb5_free_principal(krb5_context context, krb5_principal val);

c_proto void krb5_free_authdata(krb5_context context, krb5_authdata * * val);

c_proto void krb5_free_keyblock_contents(krb5_context context, krb5_keyblock * key);

c_proto void krb5_free_unparsed_name(krb5_context context, char * val);

c_proto krb5_error_code krb5_check_clockskew(krb5_context context, krb5_timestamp date);

c_proto krb5_boolean krb5_sname_match(krb5_context context, krb5_const_principal matching, krb5_const_principal princ);

c_proto krb5_error_code krb5_enctype_to_name(krb5_enctype enctype, krb5_boolean shortest, char * buffer, size_t buflen);

c_typedef krb5_int32 krb5_prompt_type;

c_proto void krb5_set_error_message(krb5_context ctx, krb5_error_code code, const char * fmt, ...);

c_proto krb5_error_code krb5_decode_authdata_container(krb5_context context, krb5_authdatatype type, const krb5_authdata * container, krb5_authdata * * * authdata);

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

c_struct _krb5_etype_list {
  int length;
  krb5_enctype * etypes;
};

c_typedef struct _krb5_etype_list krb5_etype_list;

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

c_proto krb5_error_code krb5_authdata_context_init(krb5_context kcontext, krb5_authdata_context * pcontext);

c_proto void krb5_authdata_context_free(krb5_context kcontext, krb5_authdata_context context);

c_proto void krb5_free_authenticator(krb5_context context, krb5_authenticator * val);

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

c_proto krb5_error_code decode_krb5_authenticator(const krb5_data * code, krb5_authenticator * * rep);

c_proto krb5_error_code decode_krb5_etype_list(const krb5_data * arg0, krb5_etype_list * * arg1);

c_proto krb5_error_code k5_rc_default(krb5_context context, krb5_rcache * rc_out);

c_proto krb5_error_code k5_rc_store(krb5_context context, krb5_rcache rc, const krb5_enc_data * authenticator);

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

c_proto krb5_error_code krb5_decrypt_tkt_part(krb5_context arg0, const krb5_keyblock * arg1, krb5_ticket * arg2);

c_proto krb5_error_code krb5_check_transited_list(krb5_context arg0, const krb5_data * trans, const krb5_data * realm1, const krb5_data * realm2);

c_proto krb5_error_code krb5_rd_req_decoded(krb5_context arg0, krb5_auth_context * arg1, const krb5_ap_req * arg2, krb5_const_principal arg3, krb5_keytab arg4, krb5_flags * arg5, krb5_ticket * * arg6);

c_proto krb5_error_code krb5_rd_req_decoded_anyflag(krb5_context arg0, krb5_auth_context * arg1, const krb5_ap_req * arg2, krb5_const_principal arg3, krb5_keytab arg4, krb5_flags * arg5, krb5_ticket * * arg6);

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

c_proto void k5_change_error_message_code(krb5_context ctx, krb5_error_code oldcode, krb5_error_code newcode);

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

c_proto krb5_error_code krb5int_authdata_verify(krb5_context context, krb5_authdata_context arg1, krb5_flags usage, const krb5_auth_context * auth_context, const krb5_keyblock * key, const krb5_ap_req * ap_req);

c_proto krb5_error_code krb5int_validate_times(krb5_context arg0, krb5_ticket_times * arg1);

c_proto size_t k5_count_etypes(const krb5_enctype * list);

c_proto krb5_boolean k5_sname_wildcard_host(krb5_context context, krb5_const_principal mprinc);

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

c_proto static krb5_error_code decrypt_authenticator(krb5_context arg0, const krb5_ap_req * arg1, krb5_authenticator * * arg2, int arg3);

c_proto static krb5_error_code decode_etype_list(krb5_context context, const krb5_authenticator * authp, krb5_enctype * * desired_etypes, int * desired_etypes_len);

c_proto static krb5_error_code negotiate_etype(krb5_context context, const krb5_enctype * desired_etypes, int desired_etypes_len, int mandatory_etypes_index, const krb5_enctype * permitted_etypes, int permitted_etypes_len, krb5_enctype * negotiated_etype);

c_fn static krb5_error_code unparse_princs(krb5_context context, krb5_const_principal server, krb5_const_principal tkt_server, char * * sname_out, char * * tsname_out) {
  krb5_error_code ret;
  char * sname = ((void *)0);
  char * tsname;
  *sname_out = *tsname_out = ((void *)0);
  if (server != ((void *)0)) {
    ret = krb5_unparse_name(context, server, &sname);
    if (ret)
      return ret;
  }
  ret = krb5_unparse_name(context, tkt_server, &tsname);
  if (ret) {
    krb5_free_unparsed_name(context, sname);
    return ret;
  }
  *sname_out = sname;
  *tsname_out = tsname;
  return 0;
}

c_fn static krb5_error_code keytab_fetch_error(krb5_context context, krb5_error_code code, krb5_const_principal princ, krb5_const_principal tkt_server, krb5_kvno tkt_kvno, krb5_boolean explicit_server) {
  krb5_error_code ret;
  char * sname = ((void *)0);
  char * tsname = ((void *)0);
  if (code == 2 || code == 1 || code == 13) {
    k5_change_error_message_code(context, code, (-1765328339L));
    return (-1765328339L);
  }
  if (code == (-1765328203L)) {
    ret = explicit_server ? (-1765328339L) : (-1765328349L);
    k5_change_error_message_code(context, code, ret);
    return ret;
  }
  if (code != (-1765328154L))
    return code;
  ((void)(sizeof((__assert_single_arg(princ != ((void *)0))))), __c_stmt_expr({ if (princ != ((void *)0)) { } else __assert_fail("princ != NULL", "rd_req_dec.c", 140, __PRETTY_FUNCTION__); }));
  ret = unparse_princs(context, princ, tkt_server, &sname, &tsname);
  if (ret)
    return ret;
  if (krb5_principal_compare(context, princ, tkt_server)) {
    ret = (-1765328340L);
    krb5_set_error_message(context, ret, dcgettext("mit-krb5", "Cannot find key for %s kvno %d in keytab", 5), sname, (int)tkt_kvno);
  } else {
    ret = (-1765328349L);
    krb5_set_error_message(context, ret, dcgettext("mit-krb5", "Cannot find key for %s kvno %d in keytab (request ticket server %s)", 5), sname, (int)tkt_kvno, tsname);
  }
  krb5_free_unparsed_name(context, sname);
  krb5_free_unparsed_name(context, tsname);
  return ret;
}

c_fn static krb5_error_code integrity_error(krb5_context context, krb5_const_principal server, krb5_const_principal tkt_server) {
  krb5_error_code ret;
  char * sname = ((void *)0);
  char * tsname = ((void *)0);
  ((void)(sizeof((__assert_single_arg(server != ((void *)0))))), __c_stmt_expr({ if (server != ((void *)0)) { } else __assert_fail("server != NULL", "rd_req_dec.c", 168, __PRETTY_FUNCTION__); }));
  ret = unparse_princs(context, server, tkt_server, &sname, &tsname);
  if (ret)
    return ret;
  ret = krb5_principal_compare(context, server, tkt_server) ? (-1765328353L) : (-1765328349L);
  krb5_set_error_message(context, ret, dcgettext("mit-krb5", "Cannot decrypt ticket for %s using keytab key for %s", 5), tsname, sname);
  krb5_free_unparsed_name(context, sname);
  krb5_free_unparsed_name(context, tsname);
  return ret;
}

c_fn static krb5_error_code nomatch_error(krb5_context context, krb5_const_principal server, krb5_const_principal tkt_server) {
  krb5_error_code ret;
  char * sname = ((void *)0);
  char * tsname = ((void *)0);
  ((void)(sizeof((__assert_single_arg(server != ((void *)0))))), __c_stmt_expr({ if (server != ((void *)0)) { } else __assert_fail("server != NULL", "rd_req_dec.c", 192, __PRETTY_FUNCTION__); }));
  ret = unparse_princs(context, server, tkt_server, &sname, &tsname);
  if (ret)
    return ret;
  krb5_set_error_message(context, (-1765328349L), dcgettext("mit-krb5", "Server principal %s does not match request ticket server %s", 5), sname, tsname);
  krb5_free_unparsed_name(context, sname);
  krb5_free_unparsed_name(context, tsname);
  return (-1765328349L);
}

c_fn static krb5_error_code iteration_error(krb5_context context, krb5_const_principal server, krb5_const_principal tkt_server, krb5_kvno tkt_kvno, krb5_enctype tkt_etype, krb5_boolean tkt_server_mismatch, krb5_boolean found_server_match, krb5_boolean found_tkt_server, krb5_boolean found_kvno, krb5_boolean found_higher_kvno, krb5_boolean found_enctype) {
  krb5_error_code ret;
  char * sname = ((void *)0);
  char * tsname = ((void *)0);
  char encname[128];
  ret = unparse_princs(context, server, tkt_server, &sname, &tsname);
  if (ret)
    return ret;
  if (krb5_enctype_to_name(tkt_etype, 1, encname, (sizeof((encname)))) != 0)
    (void)snprintf(encname, (sizeof((encname))), "%d", (int)tkt_etype);
  if (!found_server_match) {
    ret = (-1765328339L);
    if (sname == ((void *)0)) {
      krb5_set_error_message(context, ret, dcgettext("mit-krb5", "No keys in keytab", 5));
    } else {
      krb5_set_error_message(context, ret, dcgettext("mit-krb5", "Server principal %s does not match any keys in keytab", 5), sname);
    }
  } else
    if (tkt_server_mismatch) {
      ((void)(sizeof((__assert_single_arg(sname != ((void *)0))))), __c_stmt_expr({ if (sname != ((void *)0)) { } else __assert_fail("sname != NULL", "rd_req_dec.c", 234, __PRETTY_FUNCTION__); }));
      ret = (-1765328349L);
      krb5_set_error_message(context, ret, dcgettext("mit-krb5", "Request ticket server %s found in keytab but does not match server principal %s", 5), tsname, sname);
    } else
      if (!found_tkt_server) {
        ret = (-1765328349L);
        krb5_set_error_message(context, ret, dcgettext("mit-krb5", "Request ticket server %s not found in keytab (ticket kvno %d)", 5), tsname, (int)tkt_kvno);
      } else
        if (!found_kvno) {
          ret = (-1765328340L);
          if (found_higher_kvno) {
            krb5_set_error_message(context, ret, dcgettext("mit-krb5", "Request ticket server %s kvno %d not found in keytab; ticket is likely out of date", 5), tsname, (int)tkt_kvno);
          } else {
            krb5_set_error_message(context, ret, dcgettext("mit-krb5", "Request ticket server %s kvno %d not found in keytab; keytab is likely out of date", 5), tsname, (int)tkt_kvno);
          }
        } else
          if (!found_enctype) {
            ret = (-1765328340L);
            krb5_set_error_message(context, ret, dcgettext("mit-krb5", "Request ticket server %s kvno %d found in keytab but not with enctype %s", 5), tsname, (int)tkt_kvno, encname);
          } else {
            ret = (-1765328353L);
            krb5_set_error_message(context, ret, dcgettext("mit-krb5", "Request ticket server %s kvno %d enctype %s found in keytab but cannot decrypt ticket", 5), tsname, (int)tkt_kvno, encname);
          }
  krb5_free_unparsed_name(context, sname);
  krb5_free_unparsed_name(context, tsname);
  return ret;
}

c_fn static inline krb5_boolean is_matching(krb5_context context, krb5_const_principal princ) {
  if (princ == ((void *)0))
    return 1;
  return (princ->type == 3 && princ->length == 2 && (princ->realm.length == 0 || princ->data[1].length == 0 || context->ignore_acceptor_hostname));
}

c_fn static krb5_error_code try_one_entry(krb5_context context, const krb5_ap_req * req, krb5_keytab_entry * ent, krb5_keyblock * keyblock_out) {
  krb5_error_code ret;
  krb5_principal tmp = ((void *)0);
  ret = krb5_decrypt_tkt_part(context, &ent->key, req->ticket);
  if (ret)
    return ret;
  ret = krb5_copy_principal(context, ent->principal, &tmp);
  if (ret)
    return ret;
  if (keyblock_out != ((void *)0)) {
    ret = krb5_copy_keyblock_contents(context, &ent->key, keyblock_out);
    if (ret) {
      krb5_free_principal(context, tmp);
      return ret;
    }
  }
  krb5_free_principal(context, req->ticket->server);
  req->ticket->server = tmp;
  return 0;
}

c_fn static krb5_error_code try_one_princ(krb5_context context, const krb5_ap_req * req, krb5_const_principal princ, krb5_keytab keytab, krb5_boolean explicit_server, krb5_keyblock * keyblock_out) {
  krb5_error_code ret;
  krb5_keytab_entry ent;
  krb5_kvno tkt_kvno = req->ticket->enc_part.kvno;
  krb5_enctype tkt_etype = req->ticket->enc_part.enctype;
  krb5_principal tkt_server = req->ticket->server;
  ret = krb5_kt_get_entry(context, keytab, princ, tkt_kvno, tkt_etype, &ent);
  if (ret) {
    return keytab_fetch_error(context, ret, princ, tkt_server, tkt_kvno, explicit_server);
  }
  ret = try_one_entry(context, req, &ent, keyblock_out);
  if (ret == 0)
    do {
      if (context->trace_callback != ((void *)0))
        krb5int_trace(context, "Decrypted AP-REQ with specified server principal {princ}: {keyblock}", ent.principal, &ent.key);
    } while (0);
  (void)krb5_free_keytab_entry_contents(context, &ent);
  if (ret == (-1765328353L))
    return integrity_error(context, princ, req->ticket->server);
  return ret;
}

c_fn static krb5_error_code decrypt_try_server(krb5_context context, const krb5_ap_req * req, krb5_const_principal server, krb5_keytab keytab, krb5_keyblock * keyblock_out) {
  krb5_error_code ret;
  krb5_keytab_entry ent;
  krb5_kt_cursor cursor;
  krb5_principal tkt_server = req->ticket->server;
  krb5_kvno tkt_kvno = req->ticket->enc_part.kvno;
  krb5_enctype tkt_etype = req->ticket->enc_part.enctype;
  krb5_boolean similar_enctype;
  krb5_boolean tkt_server_mismatch = 0;
  krb5_boolean found_server_match = 0;
  krb5_boolean found_tkt_server = 0;
  krb5_boolean found_enctype = 0;
  krb5_boolean found_kvno = 0;
  krb5_boolean found_higher_kvno = 0;
  if (!is_matching(context, server)) {
    return try_one_princ(context, req, server, keytab, 1, keyblock_out);
  }
  if (keytab->ops->start_seq_get == ((void *)0)) {
    if (!krb5_sname_match(context, server, tkt_server))
      return nomatch_error(context, server, tkt_server);
    return try_one_princ(context, req, tkt_server, keytab, 0, keyblock_out);
  }
  ret = krb5_kt_start_seq_get(context, keytab, &cursor);
  if (ret) {
    k5_change_error_message_code(context, ret, (-1765328339L));
    return (-1765328339L);
  }
  while ((ret = krb5_kt_next_entry(context, keytab, &ent, &cursor)) == 0) {
    if (!krb5_sname_match(context, server, ent.principal)) {
      if (krb5_principal_compare(context, ent.principal, tkt_server))
        tkt_server_mismatch = 1;
      (void)krb5_free_keytab_entry_contents(context, &ent);
      continue;
    }
    found_server_match = 1;
    if (krb5_c_enctype_compare(context, ent.key.enctype, tkt_etype, &similar_enctype) != 0)
      similar_enctype = 0;
    if (krb5_principal_compare(context, ent.principal, tkt_server)) {
      found_tkt_server = 1;
      if (ent.vno == tkt_kvno) {
        found_kvno = 1;
        if (similar_enctype)
          found_enctype = 1;
      } else
        if (ent.vno > tkt_kvno) {
          found_higher_kvno = 1;
        }
    }
    if (similar_enctype) {
      ent.key.enctype = tkt_etype;
      if (try_one_entry(context, req, &ent, keyblock_out) == 0) {
        do {
          if (context->trace_callback != ((void *)0))
            krb5int_trace(context, "Decrypted AP-REQ with server principal {princ}: {keyblock}", ent.principal, &ent.key);
        } while (0);
        (void)krb5_free_keytab_entry_contents(context, &ent);
        break;
      }
    }
    (void)krb5_free_keytab_entry_contents(context, &ent);
  }
  (void)krb5_kt_end_seq_get(context, keytab, &cursor);
  if (ret != (-1765328202L))
    return ret;
  return iteration_error(context, server, tkt_server, tkt_kvno, tkt_etype, tkt_server_mismatch, found_server_match, found_tkt_server, found_kvno, found_higher_kvno, found_enctype);
}

c_fn static krb5_error_code decrypt_ticket(krb5_context context, const krb5_ap_req * req, krb5_const_principal server, krb5_keytab keytab, krb5_keyblock * keyblock_out) {
  krb5_error_code ret;
  krb5_error_code dret = 0;
  struct canonprinc iter = { server, 1, 0, 0, 0, 0, { 0 }, { 0 } };
  krb5_const_principal canonprinc;
  if (k5_sname_wildcard_host(context, server))
    return decrypt_try_server(context, req, server, keytab, keyblock_out);
  while ((ret = k5_canonprinc(context, &iter, &canonprinc)) == 0 && canonprinc != ((void *)0)) {
    dret = decrypt_try_server(context, req, canonprinc, keytab, keyblock_out);
    if (dret != (-1765328339L))
      break;
  }
  free_canonprinc(&iter);
  return (ret != 0) ? ret : dret;
}

c_fn static krb5_error_code rd_req_decoded_opt(krb5_context context, krb5_auth_context * auth_context, const krb5_ap_req * req, krb5_const_principal server, krb5_keytab keytab, krb5_flags * ap_req_options, krb5_ticket * * ticket, int check_valid_flag) {
  krb5_error_code retval = 0;
  krb5_enctype * desired_etypes = ((void *)0);
  int desired_etypes_len = 0;
  int rfc4537_etypes_len = 0;
  krb5_enctype * permitted_etypes = ((void *)0);
  int permitted_etypes_len = 0;
  krb5_keyblock decrypt_key;
  decrypt_key.enctype = 0;
  decrypt_key.contents = ((void *)0);
  req->ticket->enc_part2 = ((void *)0);
  if ((*auth_context)->key) {
    if ((retval = krb5_decrypt_tkt_part(context, &(*auth_context)->key->keyblock, req->ticket)))
      goto cleanup;
    if (check_valid_flag) {
      decrypt_key = (*auth_context)->key->keyblock;
      (*auth_context)->key->keyblock.contents = ((void *)0);
    }
    krb5_k_free_key(context, (*auth_context)->key);
    (*auth_context)->key = ((void *)0);
    if (server == ((void *)0))
      server = req->ticket->server;
  } else {
    retval = decrypt_ticket(context, req, server, keytab, check_valid_flag ? &decrypt_key : ((void *)0));
    if (retval) {
      do {
        if (context->trace_callback != ((void *)0))
          krb5int_trace(context, "Failed to decrypt AP-REQ ticket: {kerr}", retval);
      } while (0);
      goto cleanup;
    }
    server = req->ticket->server;
  }
  do {
    if (context->trace_callback != ((void *)0))
      krb5int_trace(context, "AP-REQ ticket: {princ} -> {princ}, session key {keyblock}", req->ticket->enc_part2->client, req->ticket->server, req->ticket->enc_part2->session);
  } while (0);
  if ((retval = decrypt_authenticator(context, req, &((*auth_context)->authentp), check_valid_flag)))
    goto cleanup;
  if (!krb5_principal_compare(context, (*auth_context)->authentp->client, req->ticket->enc_part2->client)) {
    retval = (-1765328348L);
    goto cleanup;
  }
  if ((*auth_context)->remote_addr && !krb5_address_search(context, (*auth_context)->remote_addr, req->ticket->enc_part2->caddrs)) {
    retval = (-1765328346L);
    goto cleanup;
  }
  if (((*auth_context)->rcache == ((void *)0)) && ((*auth_context)->auth_context_flags & 1)) {
    retval = k5_rc_default(context, &(*auth_context)->rcache);
    if (retval)
      goto cleanup;
  }
  {
    krb5_data * realm;
    krb5_transited * trans;
    krb5_flags flags;
    realm = &req->ticket->enc_part2->client->realm;
    trans = &(req->ticket->enc_part2->transited);
    flags = req->ticket->enc_part2->flags;
    if (!(flags & 524288) && trans->tr_contents.length > 0 && trans->tr_contents.data[0]) {
      retval = krb5_check_transited_list(context, &(trans->tr_contents), realm, &server->realm);
    }
  }
  if (retval)
    goto cleanup;
  if ((*auth_context)->rcache != ((void *)0)) {
    retval = k5_rc_store(context, (*auth_context)->rcache, &req->authenticator);
    if (retval)
      goto cleanup;
  }
  retval = krb5int_validate_times(context, &req->ticket->enc_part2->times);
  if (retval != 0)
    goto cleanup;
  if ((retval = krb5_check_clockskew(context, (*auth_context)->authentp->ctime)))
    goto cleanup;
  if (check_valid_flag) {
    if (req->ticket->enc_part2->flags & 16777216) {
      retval = (-1765328239L);
      goto cleanup;
    }
    if ((*auth_context)->ad_context != ((void *)0)) {
      krb5_authdata_context_free(context, (*auth_context)->ad_context);
      (*auth_context)->ad_context = ((void *)0);
    }
    if ((retval = krb5_authdata_context_init(context, &(*auth_context)->ad_context)))
      goto cleanup;
    if ((retval = krb5int_authdata_verify(context, (*auth_context)->ad_context, 47, auth_context, &decrypt_key, req)))
      goto cleanup;
  }
  retval = decode_etype_list(context, (*auth_context)->authentp, &desired_etypes, &rfc4537_etypes_len);
  if (retval != 0)
    goto cleanup;
  if (desired_etypes == ((void *)0))
    desired_etypes = (krb5_enctype *)calloc(4, (sizeof(krb5_enctype)));
  else
    desired_etypes = (krb5_enctype *)realloc(desired_etypes, (rfc4537_etypes_len + 4) * (sizeof(krb5_enctype)));
  if (desired_etypes == ((void *)0)) {
    retval = 12;
    goto cleanup;
  }
  desired_etypes_len = rfc4537_etypes_len;
  if ((*auth_context)->authentp->subkey != ((void *)0)) {
    desired_etypes[desired_etypes_len++] = (*auth_context)->authentp->subkey->enctype;
  }
  desired_etypes[desired_etypes_len++] = req->ticket->enc_part2->session->enctype;
  desired_etypes[desired_etypes_len] = 0;
  if (((*auth_context)->auth_context_flags & 16) == 0) {
    if ((*auth_context)->permitted_etypes != ((void *)0)) {
      permitted_etypes = (*auth_context)->permitted_etypes;
    } else {
      retval = krb5_get_permitted_enctypes(context, &permitted_etypes);
      if (retval != 0)
        goto cleanup;
    }
    permitted_etypes_len = k5_count_etypes(permitted_etypes);
  } else {
    permitted_etypes = ((void *)0);
    permitted_etypes_len = 0;
  }
  retval = negotiate_etype(context, desired_etypes, desired_etypes_len, rfc4537_etypes_len, permitted_etypes, permitted_etypes_len, &(*auth_context)->negotiated_etype);
  if (retval != 0)
    goto cleanup;
  do {
    if (context->trace_callback != ((void *)0))
      krb5int_trace(context, "Negotiated enctype based on authenticator: {etype}", (*auth_context)->negotiated_etype);
  } while (0);
  ((void)(sizeof((__assert_single_arg((*auth_context)->negotiated_etype != 0)))), __c_stmt_expr({ if ((*auth_context)->negotiated_etype != 0) { } else __assert_fail("(*auth_context)->negotiated_etype != ENCTYPE_NULL", "rd_req_dec.c", 731, __PRETTY_FUNCTION__); }));
  (*auth_context)->remote_seq_number = (*auth_context)->authentp->seq_number;
  if ((*auth_context)->recv_subkey != ((void *)0)) {
    krb5_k_free_key(context, (*auth_context)->recv_subkey);
    (*auth_context)->recv_subkey = ((void *)0);
  }
  if ((*auth_context)->send_subkey != ((void *)0)) {
    krb5_k_free_key(context, (*auth_context)->send_subkey);
    (*auth_context)->send_subkey = ((void *)0);
  }
  if ((*auth_context)->authentp->subkey) {
    do {
      if (context->trace_callback != ((void *)0))
        krb5int_trace(context, "Authenticator contains subkey: {keyblock}", (*auth_context)->authentp->subkey);
    } while (0);
    if ((retval = krb5_k_create_key(context, (*auth_context)->authentp->subkey, &((*auth_context)->recv_subkey))))
      goto cleanup;
    retval = krb5_k_create_key(context, (*auth_context)->authentp->subkey, &((*auth_context)->send_subkey));
    if (retval) {
      krb5_k_free_key(context, (*auth_context)->recv_subkey);
      (*auth_context)->recv_subkey = ((void *)0);
      goto cleanup;
    }
  }
  if ((retval = krb5_k_create_key(context, req->ticket->enc_part2->session, &((*auth_context)->key))))
    goto cleanup;
  if ((!(req->ap_options & 536870912)) && (*auth_context)->remote_seq_number) {
    (*auth_context)->local_seq_number ^= (*auth_context)->remote_seq_number;
  }
  if (ticket)
    if ((retval = krb5_copy_ticket(context, req->ticket, ticket)))
      goto cleanup;
  if (ap_req_options) {
    *ap_req_options = req->ap_options & 4294967280U;
    if (rfc4537_etypes_len != 0)
      *ap_req_options |= 2;
    if ((*auth_context)->negotiated_etype != krb5_k_key_enctype(context, (*auth_context)->key))
      *ap_req_options |= 1;
  }
  retval = 0;
  cleanup:
  if (desired_etypes != ((void *)0))
    free(desired_etypes);
  if (permitted_etypes != ((void *)0) && permitted_etypes != (*auth_context)->permitted_etypes)
    free(permitted_etypes);
  if (check_valid_flag)
    krb5_free_keyblock_contents(context, &decrypt_key);
  return retval;
}

c_fn krb5_error_code krb5_rd_req_decoded(krb5_context context, krb5_auth_context * auth_context, const krb5_ap_req * req, krb5_const_principal server, krb5_keytab keytab, krb5_flags * ap_req_options, krb5_ticket * * ticket) {
  krb5_error_code retval;
  retval = rd_req_decoded_opt(context, auth_context, req, server, keytab, ap_req_options, ticket, 1);
  return retval;
}

c_fn krb5_error_code krb5_rd_req_decoded_anyflag(krb5_context context, krb5_auth_context * auth_context, const krb5_ap_req * req, krb5_const_principal server, krb5_keytab keytab, krb5_flags * ap_req_options, krb5_ticket * * ticket) {
  krb5_error_code retval;
  retval = rd_req_decoded_opt(context, auth_context, req, server, keytab, ap_req_options, ticket, 0);
  return retval;
}

c_fn static krb5_error_code decrypt_authenticator(krb5_context context, const krb5_ap_req * request, krb5_authenticator * * authpp, int is_ap_req) {
  krb5_authenticator * local_auth;
  krb5_error_code retval;
  krb5_data scratch;
  krb5_keyblock * sesskey;
  sesskey = request->ticket->enc_part2->session;
  scratch.length = request->authenticator.ciphertext.length;
  if (!(scratch.data = malloc(scratch.length)))
    return (12);
  if ((retval = krb5_c_decrypt(context, sesskey, is_ap_req ? 11 : 7, 0, &request->authenticator, &scratch))) {
    free(scratch.data);
    return (retval);
  }
  if (!(retval = decode_krb5_authenticator(&scratch, &local_auth))) {
    krb5_free_authenticator(context, *authpp);
    *authpp = local_auth;
  }
  {
    memset(scratch.data, 0, scratch.length);
    free(scratch.data);
  }
  ;
  return retval;
}

c_fn static krb5_error_code negotiate_etype(krb5_context context, const krb5_enctype * desired_etypes, int desired_etypes_len, int mandatory_etypes_index, const krb5_enctype * permitted_etypes, int permitted_etypes_len, krb5_enctype * negotiated_etype) {
  int i;
  int j;
  *negotiated_etype = 0;
  for (i = mandatory_etypes_index; i < desired_etypes_len; i++) {
    krb5_boolean permitted = 0;
    for (j = 0; j < permitted_etypes_len; j++) {
      if (desired_etypes[i] == permitted_etypes[j]) {
        permitted = 1;
        break;
      }
    }
    if (permitted == 0) {
      char enctype_name[30];
      if (krb5_enctype_to_name(desired_etypes[i], 0, enctype_name, (sizeof((enctype_name)))) == 0)
        krb5_set_error_message(context, (-1765328148L), dcgettext("mit-krb5", "Encryption type %s not permitted", 5), enctype_name);
      return (-1765328148L);
    }
  }
  for (j = 0; j < permitted_etypes_len; j++) {
    for (i = 0; i < desired_etypes_len; i++) {
      if (desired_etypes[i] == permitted_etypes[j]) {
        *negotiated_etype = permitted_etypes[j];
        return 0;
      }
    }
  }
  return (-1765328148L);
}

c_fn static krb5_error_code decode_etype_list(krb5_context context, const krb5_authenticator * authp, krb5_enctype * * desired_etypes, int * desired_etypes_len) {
  krb5_error_code code;
  krb5_authdata * * ad_if_relevant = ((void *)0);
  krb5_authdata * etype_adata = ((void *)0);
  krb5_etype_list * etype_list = ((void *)0);
  int i;
  int j;
  krb5_data data;
  *desired_etypes = ((void *)0);
  if (authp->authorization_data == ((void *)0))
    return 0;
  for (i = 0; authp->authorization_data[i] != ((void *)0); i++) {
    switch (authp->authorization_data[i]->ad_type) {
    case 1:
      code = krb5_decode_authdata_container(context, 1, authp->authorization_data[i], &ad_if_relevant);
    if (code != 0)
      continue;
    for (j = 0; ad_if_relevant[j] != ((void *)0); j++) {
      if (ad_if_relevant[j]->ad_type == 129) {
        etype_adata = ad_if_relevant[j];
        break;
      }
    }
    if (etype_adata == ((void *)0)) {
      krb5_free_authdata(context, ad_if_relevant);
      ad_if_relevant = ((void *)0);
    }
    break;
    case 129:
      etype_adata = authp->authorization_data[i];
    break;
    default:
      break;
    }
    if (etype_adata != ((void *)0))
      break;
  }
  if (etype_adata == ((void *)0))
    return 0;
  data.data = (char *)etype_adata->contents;
  data.length = etype_adata->length;
  code = decode_krb5_etype_list(&data, &etype_list);
  if (code == 0) {
    *desired_etypes = etype_list->etypes;
    *desired_etypes_len = etype_list->length;
    free(etype_list);
  }
  if (ad_if_relevant != ((void *)0))
    krb5_free_authdata(context, ad_if_relevant);
  return code;
}

c_tu_end sourceTU

end Krb5.LibKrb5Krb.RdReqDec
