import C99.DSL

set_option maxRecDepth 2000000
set_option maxHeartbeats 0

namespace OpenSSL.CryptoBio.BioCb

open C99

c_tu_begin sourceTU "crypto/bio/bio_cb.c"


c_typedef unsigned long size_t;

c_typedef unsigned char __uint8_t;

c_typedef unsigned short __uint16_t;

c_typedef unsigned int __uint32_t;

c_typedef unsigned long __uint64_t;

c_typedef long __off_t;

c_typedef long __off64_t;

c_fwd struct _IO_FILE;

c_typedef struct _IO_FILE FILE;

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

c_pp "extern int snprintf(char *restrict, size_t, const char *restrict, ...) __attribute__((nothrow));"
c_proto extern int snprintf(char * __s, size_t __maxlen, const char * __format, ...);

c_pp "extern int fputs(const char *restrict, FILE *restrict) __attribute__((nonnull(2)));"
c_proto extern int fputs(const char * __s, FILE * __stream);

c_pp "extern unsigned long strlen(const char *) __attribute__((nothrow, pure, nonnull(1)));"
c_proto extern unsigned long strlen(const char * __s);

c_typedef __uint8_t uint8_t;

c_typedef __uint16_t uint16_t;

c_typedef __uint32_t uint32_t;

c_typedef __uint64_t uint64_t;

c_fwd struct bio_st;

c_typedef struct bio_st BIO;

c_fwd struct crypto_ex_data_st;

c_typedef struct crypto_ex_data_st CRYPTO_EX_DATA;

c_fwd struct ossl_lib_ctx_st;

c_typedef struct ossl_lib_ctx_st OSSL_LIB_CTX;

c_fwd struct stack_st_void;

c_struct crypto_ex_data_st {
  OSSL_LIB_CTX * ctx;
  struct stack_st_void * sk;
};

c_fwd struct stack_st_void;

c_typedef unsigned short sa_family_t;

c_pp "struct __attribute__((may_alias)) sockaddr;"
c_struct sockaddr {
  sa_family_t sa_family;
  char sa_data[14];
};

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

c_union bio_addr_st {
  struct sockaddr sa;
  struct sockaddr_in6 s_in6;
  struct sockaddr_in s_in;
  struct sockaddr_un s_un;
};

c_typedef union bio_addr_st BIO_ADDR;

c_typedef long (*BIO_callback_fn)(BIO *, int, const char *, int, long, long);

c_typedef long (*BIO_callback_fn_ex)(BIO *, int, const char *, size_t, int, long, int, size_t *);

c_proto long BIO_debug_callback_ex(BIO * bio, int oper, const char * argp, size_t len, int argi, long argl, int ret, size_t * processed);

c_fwd struct bio_method_st;

c_typedef struct bio_method_st BIO_METHOD;

c_typedef_fn int BIO_info_cb(BIO *, int, int);

c_struct bio_msg_st {
  void * data;
  size_t data_len;
  BIO_ADDR * peer;
  BIO_ADDR * local;
  uint64_t flags;
};

c_typedef struct bio_msg_st BIO_MSG;

c_struct bio_mmsg_cb_args_st {
  BIO_MSG * msg;
  size_t stride;
  size_t num_msg;
  uint64_t flags;
  size_t * msgs_processed;
};

c_typedef struct bio_mmsg_cb_args_st BIO_MMSG_CB_ARGS;

c_proto int BIO_write(BIO * b, const void * data, int dlen);

c_struct bio_method_st {
  int type;
  char * name;
  int (*bwrite)(BIO *, const char *, size_t, size_t *);
  int (*bwrite_old)(BIO *, const char *, int);
  int (*bread)(BIO *, char *, size_t, size_t *);
  int (*bread_old)(BIO *, char *, int);
  int (*bputs)(BIO *, const char *);
  int (*bgets)(BIO *, char *, int);
  long (*ctrl)(BIO *, int, long, void *);
  int (*create)(BIO *);
  int (*destroy)(BIO *);
  long (*callback_ctrl)(BIO *, int, BIO_info_cb *);
  int (*bsendmmsg)(BIO *, BIO_MSG *, size_t, size_t, uint64_t, size_t *);
  int (*brecvmmsg)(BIO *, BIO_MSG *, size_t, size_t, uint64_t, size_t *);
};

c_typedef struct {
  _Atomic(int) val;
} CRYPTO_REF_COUNT;

c_struct bio_st {
  OSSL_LIB_CTX * libctx;
  const BIO_METHOD * method;
  BIO_callback_fn callback;
  BIO_callback_fn_ex callback_ex;
  char * cb_arg;
  int init;
  int shutdown;
  int flags;
  int retry_reason;
  int num;
  void * ptr;
  struct bio_st * next_bio;
  struct bio_st * prev_bio;
  CRYPTO_REF_COUNT references;
  uint64_t num_read;
  uint64_t num_write;
  CRYPTO_EX_DATA ex_data;
};

c_fn long BIO_debug_callback_ex(BIO * bio, int cmd, const char * argp, size_t len, int argi, long argl, int ret, size_t * processed) {
  BIO * b;
  char buf[256];
  char * p;
  int left;
  size_t l = 0;
  BIO_MMSG_CB_ARGS * args;
  long ret_ = ret;
  if (processed != ((void *)0))
    l = *processed;
  left = snprintf(buf, (sizeof((buf))), "BIO[%p]: ", (void *)bio);
  if (left < 0 || (size_t)left >= (sizeof((buf))))
    left = 0;
  p = buf + left;
  left = (sizeof((buf))) - left;
  switch (cmd) {
  case 1:
    snprintf(p, left, "Free - %s\x0a", bio->method->name);
  break;
  case 2:
    if (bio->method->type & 256)
      snprintf(p, left, "read(%d,%zu) - %s fd=%d\x0a", bio->num, len, bio->method->name, bio->num);
    else
      snprintf(p, left, "read(%d,%zu) - %s\x0a", bio->num, len, bio->method->name);
  break;
  case 3:
    if (bio->method->type & 256)
      snprintf(p, left, "write(%d,%zu) - %s fd=%d\x0a", bio->num, len, bio->method->name, bio->num);
    else
      snprintf(p, left, "write(%d,%zu) - %s\x0a", bio->num, len, bio->method->name);
  break;
  case 4:
    snprintf(p, left, "puts() - %s\x0a", bio->method->name);
  break;
  case 5:
    snprintf(p, left, "gets(%zu) - %s\x0a", len, bio->method->name);
  break;
  case 6:
    snprintf(p, left, "ctrl(%d) - %s\x0a", argi, bio->method->name);
  break;
  case 7:
    args = (BIO_MMSG_CB_ARGS *)argp;
  snprintf(p, left, "recvmmsg(%zu) - %s", args->num_msg, bio->method->name);
  break;
  case 8:
    args = (BIO_MMSG_CB_ARGS *)argp;
  snprintf(p, left, "sendmmsg(%zu) - %s", args->num_msg, bio->method->name);
  break;
  case 128 | 2:
    snprintf(p, left, "read return %d processed: %zu\x0a", ret, l);
  break;
  case 128 | 3:
    snprintf(p, left, "write return %d processed: %zu\x0a", ret, l);
  break;
  case 128 | 5:
    snprintf(p, left, "gets return %d processed: %zu\x0a", ret, l);
  break;
  case 128 | 4:
    snprintf(p, left, "puts return %d processed: %zu\x0a", ret, l);
  break;
  case 128 | 6:
    snprintf(p, left, "ctrl return %d\x0a", ret);
  break;
  case 128 | 7:
    snprintf(p, left, "recvmmsg processed: %zu\x0a", len);
  ret_ = (long)len;
  break;
  case 128 | 8:
    snprintf(p, left, "sendmmsg processed: %zu\x0a", len);
  ret_ = (long)len;
  break;
  default:
    snprintf(p, left, "bio callback - unknown type (%d)\x0a", cmd);
  break;
  }
  b = (BIO *)bio->cb_arg;
  if (b != ((void *)0))
    BIO_write(b, buf, (int)strlen(buf));
  else
    fputs(buf, stderr);
  return ret_;
}

c_fn long BIO_debug_callback(BIO * bio, int cmd, const char * argp, int argi, long argl, long ret) {
  size_t processed = 0;
  if (ret > 0)
    processed = (size_t)ret;
  BIO_debug_callback_ex(bio, cmd, argp, (size_t)argi, argi, argl, ret > 0 ? 1 : (int)ret, &processed);
  return ret;
}

c_tu_end sourceTU

end OpenSSL.CryptoBio.BioCb
