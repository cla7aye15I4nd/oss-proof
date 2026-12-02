import C99.DSL

set_option maxRecDepth 2000000
set_option maxHeartbeats 0

namespace OpenSSL.CryptoBio.BssFile

open C99

c_tu_begin sourceTU "crypto/bio/bss_file.c"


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

c_pp "extern int fclose(FILE *) __attribute__((nonnull(1)));"
c_proto extern int fclose(FILE * __stream);

c_proto extern int fflush(FILE * __stream);

c_pp "extern char * fgets(char *restrict, int, FILE *restrict) __attribute__((nonnull(3)));"
c_proto extern char * fgets(char * __s, int __n, FILE * __stream);

c_pp "extern unsigned long fread(void *restrict, size_t, size_t, FILE *restrict) __attribute__((nonnull(4)));"
c_proto extern unsigned long fread(void * __ptr, size_t __size, size_t __n, FILE * __stream);

c_pp "extern unsigned long fwrite(const void *restrict, size_t, size_t, FILE *restrict) __attribute__((nonnull(4)));"
c_proto extern unsigned long fwrite(const void * __ptr, size_t __size, size_t __n, FILE * __s);

c_pp "extern int fseek(FILE *, long, int) __attribute__((nonnull(1)));"
c_proto extern int fseek(FILE * __stream, long __off, int __whence);

c_pp "extern long ftell(FILE *) __attribute__((nonnull(1)));"
c_proto extern long ftell(FILE * __stream);

c_pp "extern int feof(FILE *) __attribute__((nothrow, nonnull(1)));"
c_proto extern int feof(FILE * __stream);

c_pp "extern int ferror(FILE *) __attribute__((nothrow, nonnull(1)));"
c_proto extern int ferror(FILE * __stream);

c_pp "extern int * __errno_location(void) __attribute__((nothrow, const));"
c_proto extern int * __errno_location(void);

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

c_proto size_t OPENSSL_strlcpy(char * dst, const char * src, size_t siz);

c_fwd struct stack_st_void;

c_struct crypto_ex_data_st {
  OSSL_LIB_CTX * ctx;
  struct stack_st_void * sk;
};

c_fwd struct stack_st_void;

c_pp "extern char * strchr(const char *, int) __attribute__((nothrow, pure, nonnull(1)));"
c_proto extern char * strchr(const char * __s, int __c);

c_pp "extern unsigned long strlen(const char *) __attribute__((nothrow, pure, nonnull(1)));"
c_proto extern unsigned long strlen(const char * __s);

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

c_proto void BIO_set_flags(BIO * b, int flags);

c_proto void BIO_clear_flags(BIO * b, int flags);

c_typedef long (*BIO_callback_fn)(BIO *, int, const char *, int, long, long);

c_typedef long (*BIO_callback_fn_ex)(BIO *, int, const char *, size_t, int, long, int, size_t *);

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

c_proto const BIO_METHOD * BIO_s_file(void);

c_proto BIO * BIO_new(const BIO_METHOD * type);

c_proto long BIO_ctrl(BIO * bp, int cmd, long larg, void * parg);

c_proto void ERR_new(void);

c_proto void ERR_set_debug(const char * file, int line, const char * func);

c_proto void ERR_set_error(int lib, int reason, const char * fmt, ...);

c_proto FILE * openssl_fopen(const char * filename, const char * mode);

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

c_proto int bwrite_conv(BIO * bio, const char * data, size_t datal, size_t * written);

c_proto int bread_conv(BIO * bio, char * data, size_t datal, size_t * read);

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

c_proto static int file_write(BIO * h, const char * buf, int num);

c_proto static int file_read(BIO * h, char * buf, int size);

c_proto static int file_puts(BIO * h, const char * str);

c_proto static int file_gets(BIO * h, char * str, int size);

c_proto static long file_ctrl(BIO * h, int cmd, long arg1, void * arg2);

c_proto static int file_new(BIO * h);

c_proto static int file_free(BIO * data);

c_global static const BIO_METHOD methods_filep = {
  (2 | 1024), "FILE pointer", bwrite_conv, file_write, bread_conv, file_read, file_puts, file_gets,
  file_ctrl, file_new, file_free, ((void *)0)
};

c_fn BIO * BIO_new_file(const char * filename, const char * mode) {
  BIO * ret;
  FILE * file;
  int fp_flags = 1;
  if (strchr(mode, 'b') == ((void *)0))
    fp_flags |= 16;
  if (filename == ((void *)0)) {
    (ERR_new(), ERR_set_debug("crypto/bio/bss_file.c", 67, __func__), ERR_set_error)((15), ((258 | ((1 << 18L) | (2 << 18L)))), ((void *)0));
    return ((void *)0);
  }
  file = openssl_fopen(filename, mode);
  if (file == ((void *)0)) {
    (ERR_new(), ERR_set_debug("crypto/bio/bss_file.c", 73, __func__), ERR_set_error)(2, (*__errno_location()), "calling fopen(%s, %s)", filename, mode);
    if ((*__errno_location()) == 2 || (*__errno_location()) == 6)
      (ERR_new(), ERR_set_debug("crypto/bio/bss_file.c", 81, __func__), ERR_set_error)((32), (128), ((void *)0));
    else
      (ERR_new(), ERR_set_debug("crypto/bio/bss_file.c", 83, __func__), ERR_set_error)((32), ((2 | (2 << 18L))), ((void *)0));
    return ((void *)0);
  }
  if ((ret = BIO_new(BIO_s_file())) == ((void *)0)) {
    fclose(file);
    return ((void *)0);
  }
  BIO_clear_flags(ret, 0);
  BIO_ctrl(ret, 106, fp_flags, (char *)(file));
  return ret;
}

c_fn BIO * BIO_new_fp(FILE * stream, int close_flag) {
  BIO * ret;
  if ((ret = BIO_new(BIO_s_file())) == ((void *)0))
    return ((void *)0);
  BIO_set_flags(ret, 0);
  BIO_ctrl(ret, 106, close_flag, (char *)(stream));
  return ret;
}

c_fn const BIO_METHOD * BIO_s_file(void) {
  return &methods_filep;
}

c_fn static int file_new(BIO * bi) {
  bi->init = 0;
  bi->num = 0;
  bi->ptr = ((void *)0);
  bi->flags = 0;
  return 1;
}

c_fn static int file_free(BIO * a) {
  if (a == ((void *)0))
    return 0;
  if (a->shutdown) {
    if ((a->init) && (a->ptr != ((void *)0))) {
      if (a->flags & 0)
        fclose(a->ptr);
      else
        fclose(a->ptr);
      a->ptr = ((void *)0);
      a->flags = 0;
    }
    a->init = 0;
  }
  return 1;
}

c_fn static int file_read(BIO * b, char * out, int outl) {
  int ret = 0;
  if (b->init != 0 && out != ((void *)0) && outl > 0) {
    if (b->flags & 0)
      ret = (int)fread(out, 1, outl, b->ptr);
    else
      ret = (int)fread(out, 1, outl, (FILE *)b->ptr);
    if (ret == 0 && (b->flags & 0 ? ferror((FILE *)b->ptr) : ferror((FILE *)b->ptr))) {
      (ERR_new(), ERR_set_debug("crypto/bio/bss_file.c", 155, __func__), ERR_set_error)(2, (*__errno_location()), "calling fread()");
      (ERR_new(), ERR_set_debug("crypto/bio/bss_file.c", 157, __func__), ERR_set_error)((32), ((2 | (2 << 18L))), ((void *)0));
      ret = -1;
    }
  }
  return ret;
}

c_fn static int file_write(BIO * b, const char * in, int inl) {
  size_t ret = 0;
  if (inl < 2147483647 && inl >= 0 && b->init && (in != ((void *)0))) {
    if (b->flags & 0)
      ret = (int)fwrite(in, 1, (size_t)inl, b->ptr);
    else
      ret = fwrite(in, 1, (size_t)inl, (FILE *)b->ptr);
  }
  return (int)ret;
}

c_fn static long file_ctrl(BIO * b, int cmd, long num, void * ptr) {
  long ret = 1;
  FILE * fp = (FILE *)b->ptr;
  FILE * * fpp;
  char p[4];
  int st;
  switch (cmd) {
  case 128:
  case 1:
    if (b->flags & 0)
      ret = (long)fseek(b->ptr, num, 0);
    else
      ret = (long)fseek(fp, num, 0);
  break;
  case 2:
    if (b->flags & 0)
      ret = !!(long)feof(fp);
    else
      ret = !!(long)feof(fp);
  break;
  case 133:
  case 3:
    if (b->flags & 0)
      ret = ftell(b->ptr);
    else {
      ret = ftell(fp);
    }
  break;
  case 106:
    file_free(b);
  b->shutdown = (int)num & 1;
  b->ptr = ptr;
  b->init = 1;
  {
  }
  break;
  case 108:
    file_free(b);
  b->shutdown = (int)num & 1;
  if (num & 8) {
    if (num & 2)
      OPENSSL_strlcpy(p, "a+", (sizeof((p))));
    else
      OPENSSL_strlcpy(p, "a", (sizeof((p))));
  } else
    if ((num & 2) && (num & 4))
      OPENSSL_strlcpy(p, "r+", (sizeof((p))));
    else
      if (num & 4)
        OPENSSL_strlcpy(p, "w", (sizeof((p))));
      else
        if (num & 2)
          OPENSSL_strlcpy(p, "r", (sizeof((p))));
        else {
          (ERR_new(), ERR_set_debug("crypto/bio/bss_file.c", 308, __func__), ERR_set_error)((32), (101), ((void *)0));
          ret = 0;
          break;
        }
  if (ptr == ((void *)0)) {
    (ERR_new(), ERR_set_debug("crypto/bio/bss_file.c", 322, __func__), ERR_set_error)((15), ((258 | ((1 << 18L) | (2 << 18L)))), ((void *)0));
    ret = 0;
    break;
  }
  fp = openssl_fopen(ptr, p);
  if (fp == ((void *)0)) {
    (ERR_new(), ERR_set_debug("crypto/bio/bss_file.c", 328, __func__), ERR_set_error)(2, (*__errno_location()), "calling fopen(%s, %s)", (const char *)ptr, p);
    (ERR_new(), ERR_set_debug("crypto/bio/bss_file.c", 331, __func__), ERR_set_error)((32), ((2 | (2 << 18L))), ((void *)0));
    ret = 0;
    break;
  }
  b->ptr = fp;
  b->init = 1;
  BIO_clear_flags(b, 0);
  break;
  case 107:
    if (ptr != ((void *)0)) {
      fpp = (FILE * *)ptr;
      if (0 == 0 || b->flags & 0) {
        *fpp = (FILE *)b->ptr;
      } else {
        *fpp = ((void *)0);
        ret = 0;
      }
    }
  break;
  case 8:
    ret = (long)b->shutdown;
  break;
  case 9:
    b->shutdown = (int)num;
  break;
  case 11:
    st = b->flags & 0 ? fflush(b->ptr) : fflush((FILE *)b->ptr);
  if (st == (-1)) {
    (ERR_new(), ERR_set_debug("crypto/bio/bss_file.c", 364, __func__), ERR_set_error)(2, (*__errno_location()), "calling fflush()");
    (ERR_new(), ERR_set_debug("crypto/bio/bss_file.c", 366, __func__), ERR_set_error)((32), ((2 | (2 << 18L))), ((void *)0));
    ret = 0;
  }
  break;
  case 12:
    ret = 1;
  break;
  case 13:
  case 10:
  case 6:
  case 7:
  default:
    ret = 0;
  break;
  }
  return ret;
}

c_fn static int file_gets(BIO * bp, char * buf, int size) {
  int ret = 0;
  buf[0] = '\x00';
  if (bp->flags & 0) {
    if (!fgets(buf, size, bp->ptr))
      goto err;
  } else {
    if (!fgets(buf, size, (FILE *)bp->ptr))
      goto err;
  }
  if (buf[0] != '\x00')
    ret = (int)strlen(buf);
  err:
  return ret;
}

c_fn static int file_puts(BIO * bp, const char * str) {
  int ret;
  size_t n = strlen(str);
  if (n > 2147483647)
    return -1;
  ret = file_write(bp, str, (int)n);
  return ret;
}

c_tu_end sourceTU

end OpenSSL.CryptoBio.BssFile
