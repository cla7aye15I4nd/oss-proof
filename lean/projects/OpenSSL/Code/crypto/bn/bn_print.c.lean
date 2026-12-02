import C99.DSL

set_option maxRecDepth 2000000
set_option maxHeartbeats 0

namespace OpenSSL.CryptoBn.BnPrint

open C99

c_tu_begin sourceTU "crypto/bn/bn_print.c"


c_typedef unsigned long size_t;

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

c_fwd struct bio_st;

c_typedef struct bio_st BIO;

c_fwd struct bignum_st;

c_typedef struct bignum_st BIGNUM;

c_fwd struct bio_method_st;

c_typedef struct bio_method_st BIO_METHOD;

c_proto const BIO_METHOD * BIO_s_file(void);

c_proto BIO * BIO_new(const BIO_METHOD * type);

c_proto int BIO_free(BIO * a);

c_proto int BIO_write(BIO * b, const void * data, int dlen);

c_proto long BIO_ctrl(BIO * bp, int cmd, long larg, void * parg);

c_typedef unsigned long BN_ULONG;

c_proto int BN_is_zero(const BIGNUM * a);

c_proto int BN_print(BIO * bio, const BIGNUM * a);

c_struct bignum_st {
  BN_ULONG * d;
  int top;
  int dmax;
  int neg;
  int flags;
};

c_global static const char Hex[17] = "0123456789ABCDEF";

c_fn int BN_print_fp(FILE * fp, const BIGNUM * a) {
  BIO * b;
  int ret;
  if ((b = BIO_new(BIO_s_file())) == ((void *)0))
    return 0;
  BIO_ctrl(b, 106, 0, (char *)(fp));
  ret = BN_print(b, a);
  BIO_free(b);
  return ret;
}

c_fn int BN_print(BIO * bp, const BIGNUM * a) {
  int i;
  int j;
  int v;
  int z = 0;
  int ret = 0;
  if ((a->neg) && BIO_write(bp, "-", 1) != 1)
    goto end;
  if (BN_is_zero(a) && BIO_write(bp, "0", 1) != 1)
    goto end;
  for (i = a->top - 1; i >= 0; i.-) {
    for (j = (8 * 8) - 4; j >= 0; j -= 4) {
      v = (int)((a->d[i] >> j) & 15);
      if (z || v != 0) {
        if (BIO_write(bp, &Hex[v], 1) != 1)
          goto end;
        z = 1;
      }
    }
  }
  ret = 1;
  end:
  return ret;
}

c_fn char * BN_options(void) {
  static int init = 0;
  static char data[16];
  if (!init) {
    init++;
    snprintf(data, (sizeof((data))), "bn(%zu,%zu)", (sizeof(BN_ULONG)) * 8, (sizeof(BN_ULONG)) * 8);
  }
  return data;
}

c_tu_end sourceTU

end OpenSSL.CryptoBn.BnPrint
