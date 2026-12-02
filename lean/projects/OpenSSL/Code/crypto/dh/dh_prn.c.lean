import C99.DSL

set_option maxRecDepth 2000000
set_option maxHeartbeats 0

namespace OpenSSL.CryptoDh.DhPrn

open C99

c_tu_begin sourceTU "crypto/dh/dh_prn.c"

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

c_fwd struct bio_st;

c_typedef struct bio_st BIO;

c_fwd struct dh_st;

c_typedef struct dh_st DH;

c_fwd struct bio_method_st;

c_typedef struct bio_method_st BIO_METHOD;

c_proto const BIO_METHOD * BIO_s_file(void);

c_proto BIO * BIO_new(const BIO_METHOD * type);

c_proto int BIO_free(BIO * a);

c_proto long BIO_ctrl(BIO * bp, int cmd, long larg, void * parg);

c_proto void ERR_new(void);

c_proto void ERR_set_debug(const char * file, int line, const char * func);

c_proto void ERR_set_error(int lib, int reason, const char * fmt, ...);

c_proto extern int DHparams_print(BIO * bp, const DH * x);

c_fn int DHparams_print_fp(FILE * fp, const DH * x) {
  BIO * b;
  int ret;
  if ((b = BIO_new(BIO_s_file())) == ((void *)0)) {
    (ERR_new(), ERR_set_debug("crypto/dh/dh_prn.c", 28, __func__), ERR_set_error)((5), ((7 | (2 << 18L))), ((void *)0));
    return 0;
  }
  BIO_ctrl(b, 106, 0, (char *)(fp));
  ret = DHparams_print(b, x);
  BIO_free(b);
  return ret;
}

c_tu_end sourceTU

end OpenSSL.CryptoDh.DhPrn
