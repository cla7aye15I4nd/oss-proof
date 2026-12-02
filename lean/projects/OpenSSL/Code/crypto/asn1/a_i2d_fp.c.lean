import C99.DSL

set_option maxRecDepth 2000000
set_option maxHeartbeats 0

namespace OpenSSL.CryptoAsn1.AI2dFp

open C99

c_tu_begin sourceTU "crypto/asn1/a_i2d_fp.c"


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

c_fwd struct ASN1_ITEM_st;

c_typedef struct ASN1_ITEM_st ASN1_ITEM;

c_fwd struct bio_st;

c_typedef struct bio_st BIO;

c_pp "void * CRYPTO_malloc(size_t, const char *, int) __attribute__((malloc));"
c_proto void * CRYPTO_malloc(size_t num, const char * file, int line);

c_proto void CRYPTO_free(void * ptr, const char * file, int line);

c_fwd struct bio_method_st;

c_typedef struct bio_method_st BIO_METHOD;

c_proto const BIO_METHOD * BIO_s_file(void);

c_proto BIO * BIO_new(const BIO_METHOD * type);

c_proto int BIO_free(BIO * a);

c_proto int BIO_write(BIO * b, const void * data, int dlen);

c_proto long BIO_ctrl(BIO * bp, int cmd, long larg, void * parg);

c_proto const BIO_METHOD * BIO_s_mem(void);

c_fwd struct ASN1_VALUE_st;

c_typedef struct ASN1_VALUE_st ASN1_VALUE;

c_typedef_fn int i2d_of_void(const void *, unsigned char * *);

c_proto int ASN1_i2d_bio(i2d_of_void * i2d, BIO * out, const void * x);

c_proto int ASN1_item_i2d_bio(const ASN1_ITEM * it, BIO * out, const void * x);

c_proto int ASN1_item_i2d(const ASN1_VALUE * val, unsigned char * * out, const ASN1_ITEM * it);

c_proto void ERR_new(void);

c_proto void ERR_set_debug(const char * file, int line, const char * func);

c_proto void ERR_set_error(int lib, int reason, const char * fmt, ...);

c_fn int ASN1_i2d_fp(i2d_of_void * i2d, FILE * out, const void * x) {
  BIO * b;
  int ret;
  if ((b = BIO_new(BIO_s_file())) == ((void *)0)) {
    (ERR_new(), ERR_set_debug("crypto/asn1/a_i2d_fp.c", 24, __func__), ERR_set_error)((13), ((7 | (2 << 18L))), ((void *)0));
    return 0;
  }
  BIO_ctrl(b, 106, 0, (char *)(out));
  ret = ASN1_i2d_bio(i2d, b, x);
  BIO_free(b);
  return ret;
}

c_fn int ASN1_i2d_bio(i2d_of_void * i2d, BIO * out, const void * x) {
  char * b;
  unsigned char * p;
  int i;
  int j = 0;
  int n;
  int ret = 1;
  n = i2d(x, ((void *)0));
  if (n <= 0)
    return 0;
  b = CRYPTO_malloc(n, "crypto/asn1/a_i2d_fp.c", 44);
  if (b == ((void *)0))
    return 0;
  p = (unsigned char *)b;
  i2d(x, &p);
  for (; ; ) {
    i = BIO_write(out, &(b[j]), n);
    if (i == n)
      break;
    if (i <= 0) {
      ret = 0;
      break;
    }
    j += i;
    n -= i;
  }
  CRYPTO_free(b, "crypto/asn1/a_i2d_fp.c", 62);
  return ret;
}

c_fn int ASN1_item_i2d_fp(const ASN1_ITEM * it, FILE * out, const void * x) {
  BIO * b;
  int ret;
  if ((b = BIO_new(BIO_s_file())) == ((void *)0)) {
    (ERR_new(), ERR_set_debug("crypto/asn1/a_i2d_fp.c", 75, __func__), ERR_set_error)((13), ((7 | (2 << 18L))), ((void *)0));
    return 0;
  }
  BIO_ctrl(b, 106, 0, (char *)(out));
  ret = ASN1_item_i2d_bio(it, b, x);
  BIO_free(b);
  return ret;
}

c_fn int ASN1_item_i2d_bio(const ASN1_ITEM * it, BIO * out, const void * x) {
  unsigned char * b = ((void *)0);
  int i;
  int j = 0;
  int n;
  int ret = 1;
  n = ASN1_item_i2d(x, &b, it);
  if (n < 0 || b == ((void *)0)) {
    (ERR_new(), ERR_set_debug("crypto/asn1/a_i2d_fp.c", 92, __func__), ERR_set_error)((13), ((13 | (2 << 18L))), ((void *)0));
    return 0;
  }
  for (; ; ) {
    i = BIO_write(out, &(b[j]), n);
    if (i == n)
      break;
    if (i <= 0) {
      ret = 0;
      break;
    }
    j += i;
    n -= i;
  }
  CRYPTO_free(b, "crypto/asn1/a_i2d_fp.c", 107);
  return ret;
}

c_fn BIO * ASN1_item_i2d_mem_bio(const ASN1_ITEM * it, const ASN1_VALUE * val) {
  BIO * res;
  if (it == ((void *)0) || val == ((void *)0)) {
    (ERR_new(), ERR_set_debug("crypto/asn1/a_i2d_fp.c", 116, __func__), ERR_set_error)((13), ((258 | ((1 << 18L) | (2 << 18L)))), ((void *)0));
    return ((void *)0);
  }
  if ((res = BIO_new(BIO_s_mem())) == ((void *)0))
    return ((void *)0);
  if (ASN1_item_i2d_bio(it, res, val) <= 0) {
    BIO_free(res);
    res = ((void *)0);
  }
  return res;
}

c_tu_end sourceTU

end OpenSSL.CryptoAsn1.AI2dFp
