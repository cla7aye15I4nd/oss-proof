import C99.DSL

set_option maxRecDepth 2000000
set_option maxHeartbeats 0

namespace OpenSSL.CryptoPem.PemXaux

open C99

c_tu_begin sourceTU "crypto/pem/pem_xaux.c"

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

c_fwd struct evp_cipher_st;

c_typedef struct evp_cipher_st EVP_CIPHER;

c_fwd struct x509_st;

c_typedef struct x509_st X509;

c_typedef_fn int pem_password_cb(char *, int, int, void *);

c_proto void CRYPTO_free(void * ptr, const char * file, int line);

c_fwd struct bio_method_st;

c_typedef struct bio_method_st BIO_METHOD;

c_proto const BIO_METHOD * BIO_s_file(void);

c_proto BIO * BIO_new(const BIO_METHOD * type);

c_proto int BIO_free(BIO * a);

c_proto long BIO_ctrl(BIO * bp, int cmd, long larg, void * parg);

c_typedef_fn int i2d_of_void(const void *, unsigned char * *);

c_proto void ERR_new(void);

c_proto void ERR_set_debug(const char * file, int line, const char * func);

c_proto void ERR_set_error(int lib, int reason, const char * fmt, ...);

c_proto extern X509 * d2i_X509_AUX(X509 * * a, const unsigned char * * in, long len);

c_proto extern int i2d_X509_AUX(const X509 * a, unsigned char * * out);

c_proto int PEM_bytes_read_bio(unsigned char * * pdata, long * plen, char * * pnm, const char * name, BIO * bp, pem_password_cb * cb, void * u);

c_proto int PEM_ASN1_write_bio(i2d_of_void * i2d, const char * name, BIO * bp, const void * x, const EVP_CIPHER * enc, const unsigned char * kstr, int klen, pem_password_cb * cb, void * u);

c_proto int PEM_ASN1_write(i2d_of_void * i2d, const char * name, FILE * fp, const void * x, const EVP_CIPHER * enc, const unsigned char * kstr, int klen, pem_password_cb * callback, void * u);

c_fn X509 * PEM_read_bio_X509_AUX(BIO * bp, X509 * * x, pem_password_cb * cb, void * u) {
  const unsigned char * p = ((void *)0);
  unsigned char * data = ((void *)0);
  long len;
  X509 * ret = ((void *)0);
  if (!PEM_bytes_read_bio(&data, &len, ((void *)0), "TRUSTED CERTIFICATE", bp, cb, u))
    return ((void *)0);
  p = data;
  ret = d2i_X509_AUX(x, &p, len);
  if (ret == ((void *)0))
    (ERR_new(), ERR_set_debug("crypto/pem/pem_xaux.c", 18, __func__), ERR_set_error)((9), ((13 | (2 << 18L))), ((void *)0));
  CRYPTO_free(data, "crypto/pem/pem_xaux.c", 18);
  return ret;
}

c_fn X509 * PEM_read_X509_AUX(FILE * fp, X509 * * x, pem_password_cb * cb, void * u) {
  BIO * b;
  const unsigned char * p = ((void *)0);
  unsigned char * data = ((void *)0);
  long len;
  X509 * ret = ((void *)0);
  if ((b = BIO_new(BIO_s_file())) == ((void *)0)) {
    (ERR_new(), ERR_set_debug("crypto/pem/pem_xaux.c", 18, __func__), ERR_set_error)((9), ((7 | (2 << 18L))), ((void *)0));
    return ((void *)0);
  }
  BIO_ctrl(b, 106, 0, (char *)(fp));
  if (PEM_bytes_read_bio(&data, &len, ((void *)0), "TRUSTED CERTIFICATE", b, cb, u)) {
    p = data;
    ret = d2i_X509_AUX(x, &p, len);
    if (ret == ((void *)0))
      (ERR_new(), ERR_set_debug("crypto/pem/pem_xaux.c", 18, __func__), ERR_set_error)((9), ((13 | (2 << 18L))), ((void *)0));
  }
  BIO_free(b);
  CRYPTO_free(data, "crypto/pem/pem_xaux.c", 18);
  return ret;
}

c_fn int PEM_write_bio_X509_AUX(BIO * out, const X509 * x) {
  return PEM_ASN1_write_bio((i2d_of_void *)i2d_X509_AUX, "TRUSTED CERTIFICATE", out, x, ((void *)0), ((void *)0), 0, ((void *)0), ((void *)0));
}

c_fn int PEM_write_X509_AUX(FILE * out, const X509 * x) {
  return PEM_ASN1_write((i2d_of_void *)i2d_X509_AUX, "TRUSTED CERTIFICATE", out, x, ((void *)0), ((void *)0), 0, ((void *)0), ((void *)0));
}

c_tu_end sourceTU

end OpenSSL.CryptoPem.PemXaux
