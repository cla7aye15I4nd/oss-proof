import C99.DSL

set_option maxRecDepth 2000000
set_option maxHeartbeats 0

namespace OpenSSL.CryptoPem.PemPk8

open C99

c_tu_begin sourceTU "crypto/pem/pem_pk8.c"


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

c_pp "extern unsigned long strlen(const char *) __attribute__((nothrow, pure, nonnull(1)));"
c_proto extern unsigned long strlen(const char * __s);

c_fwd struct bio_st;

c_typedef struct bio_st BIO;

c_fwd struct evp_cipher_st;

c_typedef struct evp_cipher_st EVP_CIPHER;

c_fwd struct evp_pkey_st;

c_typedef struct evp_pkey_st EVP_PKEY;

c_fwd struct pkcs8_priv_key_info_st;

c_typedef struct pkcs8_priv_key_info_st PKCS8_PRIV_KEY_INFO;

c_typedef_fn int pem_password_cb(char *, int, int, void *);

c_fwd struct ossl_encoder_ctx_st;

c_typedef struct ossl_encoder_ctx_st OSSL_ENCODER_CTX;

c_proto void CRYPTO_free(void * ptr, const char * file, int line);

c_proto void OPENSSL_cleanse(void * ptr, size_t len);

c_fwd struct bio_method_st;

c_typedef struct bio_method_st BIO_METHOD;

c_proto const BIO_METHOD * BIO_s_file(void);

c_proto BIO * BIO_new_fp(FILE * stream, int close_flag);

c_proto BIO * BIO_new(const BIO_METHOD * type);

c_proto int BIO_free(BIO * a);

c_proto long BIO_ctrl(BIO * bp, int cmd, long larg, void * parg);

c_typedef_fn int i2d_of_void(const void *, unsigned char * *);

c_proto void ERR_new(void);

c_proto void ERR_set_debug(const char * file, int line, const char * func);

c_proto void ERR_set_error(int lib, int reason, const char * fmt, ...);

c_proto const char * EVP_CIPHER_get0_name(const EVP_CIPHER * cipher);

c_proto void EVP_PKEY_free(EVP_PKEY * pkey);

c_fwd struct X509_sig_st;

c_typedef struct X509_sig_st X509_SIG;

c_proto X509_SIG * d2i_PKCS8_bio(BIO * bp, X509_SIG * * p8);

c_proto int i2d_PKCS8_bio(BIO * bp, const X509_SIG * p8);

c_proto int i2d_PKCS8_PRIV_KEY_INFO_bio(BIO * bp, const PKCS8_PRIV_KEY_INFO * p8inf);

c_proto extern void X509_SIG_free(X509_SIG * a);

c_proto extern X509_SIG * d2i_X509_SIG(X509_SIG * * a, const unsigned char * * in, long len);

c_proto extern int i2d_X509_SIG(const X509_SIG * a, unsigned char * * out);

c_proto extern void PKCS8_PRIV_KEY_INFO_free(PKCS8_PRIV_KEY_INFO * a);

c_proto extern PKCS8_PRIV_KEY_INFO * d2i_PKCS8_PRIV_KEY_INFO(PKCS8_PRIV_KEY_INFO * * a, const unsigned char * * in, long len);

c_proto extern int i2d_PKCS8_PRIV_KEY_INFO(const PKCS8_PRIV_KEY_INFO * a, unsigned char * * out);

c_proto EVP_PKEY * EVP_PKCS82PKEY(const PKCS8_PRIV_KEY_INFO * p8);

c_proto PKCS8_PRIV_KEY_INFO * EVP_PKEY2PKCS8(const EVP_PKEY * pkey);

c_proto PKCS8_PRIV_KEY_INFO * PKCS8_decrypt(const X509_SIG * p8, const char * pass, int passlen);

c_proto X509_SIG * PKCS8_encrypt(int pbe_nid, const EVP_CIPHER * cipher, const char * pass, int passlen, unsigned char * salt, int saltlen, int iter, PKCS8_PRIV_KEY_INFO * p8);

c_proto int PEM_bytes_read_bio(unsigned char * * pdata, long * plen, char * * pnm, const char * name, BIO * bp, pem_password_cb * cb, void * u);

c_proto int PEM_ASN1_write_bio(i2d_of_void * i2d, const char * name, BIO * bp, const void * x, const EVP_CIPHER * enc, const unsigned char * kstr, int klen, pem_password_cb * cb, void * u);

c_proto int PEM_ASN1_write(i2d_of_void * i2d, const char * name, FILE * fp, const void * x, const EVP_CIPHER * enc, const unsigned char * kstr, int klen, pem_password_cb * callback, void * u);

c_proto int PEM_def_callback(char * buf, int num, int rwflag, void * userdata);

c_proto extern int PEM_write_bio_PKCS8(BIO * out, const X509_SIG * x);

c_proto extern int PEM_write_bio_PKCS8_PRIV_KEY_INFO(BIO * out, const PKCS8_PRIV_KEY_INFO * x);

c_proto EVP_PKEY * d2i_PKCS8PrivateKey_bio(BIO * bp, EVP_PKEY * * x, pem_password_cb * cb, void * u);

c_proto void OSSL_ENCODER_CTX_free(OSSL_ENCODER_CTX * ctx);

c_proto int OSSL_ENCODER_CTX_set_passphrase(OSSL_ENCODER_CTX * ctx, const unsigned char * kstr, size_t klen);

c_proto int OSSL_ENCODER_CTX_set_pem_password_cb(OSSL_ENCODER_CTX * ctx, pem_password_cb * cb, void * cbarg);

c_proto int OSSL_ENCODER_CTX_set_cipher(OSSL_ENCODER_CTX * ctx, const char * cipher_name, const char * propquery);

c_proto int OSSL_ENCODER_CTX_get_num_encoders(OSSL_ENCODER_CTX * ctx);

c_proto int OSSL_ENCODER_to_bio(OSSL_ENCODER_CTX * ctx, BIO * out);

c_proto OSSL_ENCODER_CTX * OSSL_ENCODER_CTX_new_for_pkey(const EVP_PKEY * pkey, int selection, const char * output_type, const char * output_struct, const char * propquery);

c_proto static int do_pk8pkey(BIO * bp, const EVP_PKEY * x, int isder, int nid, const EVP_CIPHER * enc, const char * kstr, int klen, pem_password_cb * cb, void * u, const char * propq);

c_proto static int do_pk8pkey_fp(FILE * bp, const EVP_PKEY * x, int isder, int nid, const EVP_CIPHER * enc, const char * kstr, int klen, pem_password_cb * cb, void * u, const char * propq);

c_fn int PEM_write_bio_PKCS8PrivateKey_nid(BIO * bp, const EVP_PKEY * x, int nid, const char * kstr, int klen, pem_password_cb * cb, void * u) {
  return do_pk8pkey(bp, x, 0, nid, ((void *)0), kstr, klen, cb, u, ((void *)0));
}

c_fn int PEM_write_bio_PKCS8PrivateKey(BIO * bp, const EVP_PKEY * x, const EVP_CIPHER * enc, const char * kstr, int klen, pem_password_cb * cb, void * u) {
  return do_pk8pkey(bp, x, 0, -1, enc, kstr, klen, cb, u, ((void *)0));
}

c_fn int i2d_PKCS8PrivateKey_bio(BIO * bp, const EVP_PKEY * x, const EVP_CIPHER * enc, const char * kstr, int klen, pem_password_cb * cb, void * u) {
  return do_pk8pkey(bp, x, 1, -1, enc, kstr, klen, cb, u, ((void *)0));
}

c_fn int i2d_PKCS8PrivateKey_nid_bio(BIO * bp, const EVP_PKEY * x, int nid, const char * kstr, int klen, pem_password_cb * cb, void * u) {
  return do_pk8pkey(bp, x, 1, nid, ((void *)0), kstr, klen, cb, u, ((void *)0));
}

c_fn static int do_pk8pkey(BIO * bp, const EVP_PKEY * x, int isder, int nid, const EVP_CIPHER * enc, const char * kstr, int klen, pem_password_cb * cb, void * u, const char * propq) {
  int ret = 0;
  const char * outtype = isder ? "DER" : "PEM";
  OSSL_ENCODER_CTX * ctx = OSSL_ENCODER_CTX_new_for_pkey(x, ((1 | 2) | (4 | 128)), outtype, "PrivateKeyInfo", propq);
  if (ctx == ((void *)0))
    return 0;
  if (kstr == ((void *)0) && cb == ((void *)0)) {
    if (u != ((void *)0)) {
      kstr = u;
      klen = (int)strlen(u);
    } else {
      cb = PEM_def_callback;
    }
  }
  if (nid == -1 && OSSL_ENCODER_CTX_get_num_encoders(ctx) != 0) {
    ret = 1;
    if (enc != ((void *)0)) {
      ret = 0;
      if (OSSL_ENCODER_CTX_set_cipher(ctx, EVP_CIPHER_get0_name(enc), ((void *)0))) {
        const unsigned char * ukstr = (const unsigned char *)kstr;
        ret = 1;
        if (kstr != ((void *)0) && !OSSL_ENCODER_CTX_set_passphrase(ctx, ukstr, klen))
          ret = 0;
        else
          if (cb != ((void *)0) && !OSSL_ENCODER_CTX_set_pem_password_cb(ctx, cb, u))
            ret = 0;
      }
    }
    ret = ret && OSSL_ENCODER_to_bio(ctx, bp);
  } else {
    X509_SIG * p8;
    PKCS8_PRIV_KEY_INFO * p8inf;
    char buf[1024];
    ret = 0;
    if ((p8inf = EVP_PKEY2PKCS8(x)) == ((void *)0)) {
      (ERR_new(), ERR_set_debug("crypto/pem/pem_pk8.c", 132, __func__), ERR_set_error)((9), (115), ((void *)0));
      goto legacy_end;
    }
    if (enc || (nid != -1)) {
      if (kstr == ((void *)0)) {
        klen = cb(buf, 1024, 1, u);
        if (klen < 0) {
          (ERR_new(), ERR_set_debug("crypto/pem/pem_pk8.c", 139, __func__), ERR_set_error)((9), (111), ((void *)0));
          goto legacy_end;
        }
        kstr = buf;
      }
      p8 = PKCS8_encrypt(nid, enc, kstr, klen, ((void *)0), 0, 0, p8inf);
      if (kstr == buf)
        OPENSSL_cleanse(buf, klen);
      if (p8 == ((void *)0))
        goto legacy_end;
      if (isder)
        ret = i2d_PKCS8_bio(bp, p8);
      else
        ret = PEM_write_bio_PKCS8(bp, p8);
      X509_SIG_free(p8);
    } else {
      if (isder)
        ret = i2d_PKCS8_PRIV_KEY_INFO_bio(bp, p8inf);
      else
        ret = PEM_write_bio_PKCS8_PRIV_KEY_INFO(bp, p8inf);
    }
    legacy_end:
    PKCS8_PRIV_KEY_INFO_free(p8inf);
  }
  OSSL_ENCODER_CTX_free(ctx);
  return ret;
}

c_fn EVP_PKEY * d2i_PKCS8PrivateKey_bio(BIO * bp, EVP_PKEY * * x, pem_password_cb * cb, void * u) {
  PKCS8_PRIV_KEY_INFO * p8inf = ((void *)0);
  X509_SIG * p8 = ((void *)0);
  int klen;
  EVP_PKEY * ret;
  char psbuf[1025];
  p8 = d2i_PKCS8_bio(bp, ((void *)0));
  if (p8 == ((void *)0))
    return ((void *)0);
  if (cb != ((void *)0))
    klen = cb(psbuf, 1024, 0, u);
  else
    klen = PEM_def_callback(psbuf, 1024, 0, u);
  if (klen < 0 || klen > 1024) {
    (ERR_new(), ERR_set_debug("crypto/pem/pem_pk8.c", 185, __func__), ERR_set_error)((9), (104), ((void *)0));
    X509_SIG_free(p8);
    return ((void *)0);
  }
  p8inf = PKCS8_decrypt(p8, psbuf, klen);
  X509_SIG_free(p8);
  OPENSSL_cleanse(psbuf, klen);
  if (p8inf == ((void *)0))
    return ((void *)0);
  ret = EVP_PKCS82PKEY(p8inf);
  PKCS8_PRIV_KEY_INFO_free(p8inf);
  if (!ret)
    return ((void *)0);
  if (x != ((void *)0)) {
    EVP_PKEY_free(*x);
    *x = ret;
  }
  return ret;
}

c_fn int i2d_PKCS8PrivateKey_fp(FILE * fp, const EVP_PKEY * x, const EVP_CIPHER * enc, const char * kstr, int klen, pem_password_cb * cb, void * u) {
  return do_pk8pkey_fp(fp, x, 1, -1, enc, kstr, klen, cb, u, ((void *)0));
}

c_fn int i2d_PKCS8PrivateKey_nid_fp(FILE * fp, const EVP_PKEY * x, int nid, const char * kstr, int klen, pem_password_cb * cb, void * u) {
  return do_pk8pkey_fp(fp, x, 1, nid, ((void *)0), kstr, klen, cb, u, ((void *)0));
}

c_fn int PEM_write_PKCS8PrivateKey_nid(FILE * fp, const EVP_PKEY * x, int nid, const char * kstr, int klen, pem_password_cb * cb, void * u) {
  return do_pk8pkey_fp(fp, x, 0, nid, ((void *)0), kstr, klen, cb, u, ((void *)0));
}

c_fn int PEM_write_PKCS8PrivateKey(FILE * fp, const EVP_PKEY * x, const EVP_CIPHER * enc, const char * kstr, int klen, pem_password_cb * cb, void * u) {
  return do_pk8pkey_fp(fp, x, 0, -1, enc, kstr, klen, cb, u, ((void *)0));
}

c_fn static int do_pk8pkey_fp(FILE * fp, const EVP_PKEY * x, int isder, int nid, const EVP_CIPHER * enc, const char * kstr, int klen, pem_password_cb * cb, void * u, const char * propq) {
  BIO * bp;
  int ret;
  if ((bp = BIO_new_fp(fp, 0)) == ((void *)0)) {
    (ERR_new(), ERR_set_debug("crypto/pem/pem_pk8.c", 243, __func__), ERR_set_error)((9), ((7 | (2 << 18L))), ((void *)0));
    return 0;
  }
  ret = do_pk8pkey(bp, x, isder, nid, enc, kstr, klen, cb, u, propq);
  BIO_free(bp);
  return ret;
}

c_fn EVP_PKEY * d2i_PKCS8PrivateKey_fp(FILE * fp, EVP_PKEY * * x, pem_password_cb * cb, void * u) {
  BIO * bp;
  EVP_PKEY * ret;
  if ((bp = BIO_new_fp(fp, 0)) == ((void *)0)) {
    (ERR_new(), ERR_set_debug("crypto/pem/pem_pk8.c", 258, __func__), ERR_set_error)((9), ((7 | (2 << 18L))), ((void *)0));
    return ((void *)0);
  }
  ret = d2i_PKCS8PrivateKey_bio(bp, x, cb, u);
  BIO_free(bp);
  return ret;
}

c_fn X509_SIG * PEM_read_bio_PKCS8(BIO * bp, X509_SIG * * x, pem_password_cb * cb, void * u) {
  const unsigned char * p = ((void *)0);
  unsigned char * data = ((void *)0);
  long len;
  X509_SIG * ret = ((void *)0);
  if (!PEM_bytes_read_bio(&data, &len, ((void *)0), "ENCRYPTED PRIVATE KEY", bp, cb, u))
    return ((void *)0);
  p = data;
  ret = d2i_X509_SIG(x, &p, len);
  if (ret == ((void *)0))
    (ERR_new(), ERR_set_debug("crypto/pem/pem_pk8.c", 268, __func__), ERR_set_error)((9), ((13 | (2 << 18L))), ((void *)0));
  CRYPTO_free(data, "crypto/pem/pem_pk8.c", 268);
  return ret;
}

c_fn X509_SIG * PEM_read_PKCS8(FILE * fp, X509_SIG * * x, pem_password_cb * cb, void * u) {
  BIO * b;
  const unsigned char * p = ((void *)0);
  unsigned char * data = ((void *)0);
  long len;
  X509_SIG * ret = ((void *)0);
  if ((b = BIO_new(BIO_s_file())) == ((void *)0)) {
    (ERR_new(), ERR_set_debug("crypto/pem/pem_pk8.c", 268, __func__), ERR_set_error)((9), ((7 | (2 << 18L))), ((void *)0));
    return ((void *)0);
  }
  BIO_ctrl(b, 106, 0, (char *)(fp));
  if (PEM_bytes_read_bio(&data, &len, ((void *)0), "ENCRYPTED PRIVATE KEY", b, cb, u)) {
    p = data;
    ret = d2i_X509_SIG(x, &p, len);
    if (ret == ((void *)0))
      (ERR_new(), ERR_set_debug("crypto/pem/pem_pk8.c", 268, __func__), ERR_set_error)((9), ((13 | (2 << 18L))), ((void *)0));
  }
  BIO_free(b);
  CRYPTO_free(data, "crypto/pem/pem_pk8.c", 268);
  return ret;
}

c_fn int PEM_write_bio_PKCS8(BIO * out, const X509_SIG * x) {
  return PEM_ASN1_write_bio((i2d_of_void *)i2d_X509_SIG, "ENCRYPTED PRIVATE KEY", out, x, ((void *)0), ((void *)0), 0, ((void *)0), ((void *)0));
}

c_fn int PEM_write_PKCS8(FILE * out, const X509_SIG * x) {
  return PEM_ASN1_write((i2d_of_void *)i2d_X509_SIG, "ENCRYPTED PRIVATE KEY", out, x, ((void *)0), ((void *)0), 0, ((void *)0), ((void *)0));
}

c_fn PKCS8_PRIV_KEY_INFO * PEM_read_bio_PKCS8_PRIV_KEY_INFO(BIO * bp, PKCS8_PRIV_KEY_INFO * * x, pem_password_cb * cb, void * u) {
  const unsigned char * p = ((void *)0);
  unsigned char * data = ((void *)0);
  long len;
  PKCS8_PRIV_KEY_INFO * ret = ((void *)0);
  if (!PEM_bytes_read_bio(&data, &len, ((void *)0), "PRIVATE KEY", bp, cb, u))
    return ((void *)0);
  p = data;
  ret = d2i_PKCS8_PRIV_KEY_INFO(x, &p, len);
  if (ret == ((void *)0))
    (ERR_new(), ERR_set_debug("crypto/pem/pem_pk8.c", 271, __func__), ERR_set_error)((9), ((13 | (2 << 18L))), ((void *)0));
  CRYPTO_free(data, "crypto/pem/pem_pk8.c", 271);
  return ret;
}

c_fn PKCS8_PRIV_KEY_INFO * PEM_read_PKCS8_PRIV_KEY_INFO(FILE * fp, PKCS8_PRIV_KEY_INFO * * x, pem_password_cb * cb, void * u) {
  BIO * b;
  const unsigned char * p = ((void *)0);
  unsigned char * data = ((void *)0);
  long len;
  PKCS8_PRIV_KEY_INFO * ret = ((void *)0);
  if ((b = BIO_new(BIO_s_file())) == ((void *)0)) {
    (ERR_new(), ERR_set_debug("crypto/pem/pem_pk8.c", 271, __func__), ERR_set_error)((9), ((7 | (2 << 18L))), ((void *)0));
    return ((void *)0);
  }
  BIO_ctrl(b, 106, 0, (char *)(fp));
  if (PEM_bytes_read_bio(&data, &len, ((void *)0), "PRIVATE KEY", b, cb, u)) {
    p = data;
    ret = d2i_PKCS8_PRIV_KEY_INFO(x, &p, len);
    if (ret == ((void *)0))
      (ERR_new(), ERR_set_debug("crypto/pem/pem_pk8.c", 271, __func__), ERR_set_error)((9), ((13 | (2 << 18L))), ((void *)0));
  }
  BIO_free(b);
  CRYPTO_free(data, "crypto/pem/pem_pk8.c", 271);
  return ret;
}

c_fn int PEM_write_bio_PKCS8_PRIV_KEY_INFO(BIO * out, const PKCS8_PRIV_KEY_INFO * x) {
  return PEM_ASN1_write_bio((i2d_of_void *)i2d_PKCS8_PRIV_KEY_INFO, "PRIVATE KEY", out, x, ((void *)0), ((void *)0), 0, ((void *)0), ((void *)0));
}

c_fn int PEM_write_PKCS8_PRIV_KEY_INFO(FILE * out, const PKCS8_PRIV_KEY_INFO * x) {
  return PEM_ASN1_write((i2d_of_void *)i2d_PKCS8_PRIV_KEY_INFO, "PRIVATE KEY", out, x, ((void *)0), ((void *)0), 0, ((void *)0), ((void *)0));
}

c_tu_end sourceTU

end OpenSSL.CryptoPem.PemPk8
