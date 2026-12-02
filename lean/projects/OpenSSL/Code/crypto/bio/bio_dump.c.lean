import C99.DSL

set_option maxRecDepth 2000000
set_option maxHeartbeats 0

namespace OpenSSL.CryptoBio.BioDump

open C99

c_tu_begin sourceTU "crypto/bio/bio_dump.c"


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

c_pp "extern int snprintf(char *restrict, size_t, const char *restrict, ...) __attribute__((nothrow));"
c_proto extern int snprintf(char * __s, size_t __maxlen, const char * __format, ...);

c_pp "extern unsigned long fwrite(const void *restrict, size_t, size_t, FILE *restrict) __attribute__((nonnull(4)));"
c_proto extern unsigned long fwrite(const void * __ptr, size_t __size, size_t __n, FILE * __s);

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

c_pp "extern char * strcpy(char *restrict, const char *restrict) __attribute__((nothrow, nonnull(1, 2)));"
c_proto extern char * strcpy(char * __dest, const char * __src);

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

c_proto int BIO_write(BIO * b, const void * data, int dlen);

c_proto int BIO_dump_cb(int (*cb)(const void *, size_t, void *), void * u, const void * s, int len);

c_proto int BIO_dump_indent_cb(int (*cb)(const void *, size_t, void *), void * u, const void * s, int len, int indent);

c_proto int BIO_printf(BIO * bio, const char * format, ...);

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

c_fn int BIO_dump_cb(int (*cb)(const void *, size_t, void *), void * u, const void * s, int len) {
  return BIO_dump_indent_cb(cb, u, s, len, 0);
}

c_fn int BIO_dump_indent_cb(int (*cb)(const void *, size_t, void *), void * u, const void * v, int len, int indent) {
  const unsigned char * s = v;
  int res;
  int ret = 0;
  char buf[289];
  int i;
  int j;
  int rows;
  int n;
  unsigned char ch;
  int dump_width;
  if (indent < 0)
    indent = 0;
  else
    if (indent > 64)
      indent = 64;
  dump_width = (16 - ((indent - (indent > 6 ? 6 : indent) + 3) / 4));
  rows = len / dump_width;
  if ((rows * dump_width) < len)
    rows++;
  for (i = 0; i < rows; i++) {
    n = snprintf(buf, (sizeof((buf))), "%*s%04x - ", indent, "", i * dump_width);
    if (n < 0 || (size_t)n >= (sizeof((buf))))
      return -1;
    for (j = 0; j < dump_width; j++) {
      if (((sizeof((buf))) - (n) > (3))) {
        if (((i * dump_width) + j) >= len) {
          strcpy(buf + n, "   ");
        } else {
          ch = *(s + i * dump_width + j) & 255;
          snprintf(buf + n, 4, "%02x%c", ch, j == 7 ? '-' : ' ');
        }
        n += 3;
      }
    }
    if (((sizeof((buf))) - (n) > (2))) {
      strcpy(buf + n, "  ");
      n += 2;
    }
    for (j = 0; j < dump_width; j++) {
      if (((i * dump_width) + j) >= len)
        break;
      if (((sizeof((buf))) - (n) > (1))) {
        ch = *(s + i * dump_width + j) & 255;
        buf[n++] = ((ch >= ' ') && (ch <= '~')) ? ch : '.';
        buf[n] = '\x00';
      }
    }
    if (((sizeof((buf))) - (n) > (1))) {
      buf[n++] = '\x0a';
      buf[n] = '\x00';
    }
    res = cb((void *)buf, n, u);
    if (res < 0)
      return res;
    ret += res;
  }
  return ret;
}

c_fn static int write_fp(const void * data, size_t len, void * fp) {
  return (int)fwrite(data, len, 1, fp);
}

c_fn int BIO_dump_fp(FILE * fp, const void * s, int len) {
  return BIO_dump_cb(write_fp, fp, s, len);
}

c_fn int BIO_dump_indent_fp(FILE * fp, const void * s, int len, int indent) {
  return BIO_dump_indent_cb(write_fp, fp, s, len, indent);
}

c_fn static int write_bio(const void * data, size_t len, void * bp) {
  if (len > 2147483647)
    return -1;
  return BIO_write((BIO *)bp, (const char *)data, (int)len);
}

c_fn int BIO_dump(BIO * bp, const void * s, int len) {
  return BIO_dump_cb(write_bio, bp, s, len);
}

c_fn int BIO_dump_indent(BIO * bp, const void * s, int len, int indent) {
  return BIO_dump_indent_cb(write_bio, bp, s, len, indent);
}

c_fn int BIO_hex_string(BIO * out, int indent, int width, const void * data, int datalen) {
  const unsigned char * d = data;
  int i;
  int j = 0;
  if (datalen < 1)
    return 1;
  for (i = 0; i < datalen - 1; i++) {
    if (i && !j)
      BIO_printf(out, "%*s", indent, "");
    BIO_printf(out, "%02X:", d[i]);
    if (++j >= width) {
      j = 0;
      BIO_printf(out, "\x0a");
    }
  }
  if (i && !j)
    BIO_printf(out, "%*s", indent, "");
  BIO_printf(out, "%02X", d[datalen - 1]);
  return 1;
}

c_tu_end sourceTU

end OpenSSL.CryptoBio.BioDump
