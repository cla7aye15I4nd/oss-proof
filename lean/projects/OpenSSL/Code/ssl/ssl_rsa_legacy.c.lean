import C99.DSL

set_option maxRecDepth 2000000
set_option maxHeartbeats 0

namespace OpenSSL.Ssl.SslRsaLegacy

open C99

c_tu_begin sourceTU "ssl/ssl_rsa_legacy.c"

c_fwd struct bio_st;

c_typedef struct bio_st BIO;

c_fwd struct evp_pkey_st;

c_typedef struct evp_pkey_st EVP_PKEY;

c_fwd struct rsa_st;

c_typedef struct rsa_st RSA;

c_fwd struct ssl_st;

c_typedef struct ssl_st SSL;

c_fwd struct ssl_ctx_st;

c_typedef struct ssl_ctx_st SSL_CTX;

c_typedef_fn int pem_password_cb(char *, int, int, void *);

c_fwd struct bio_method_st;

c_typedef struct bio_method_st BIO_METHOD;

c_proto const BIO_METHOD * BIO_s_file(void);

c_proto BIO * BIO_new(const BIO_METHOD * type);

c_proto int BIO_free(BIO * a);

c_proto long BIO_ctrl(BIO * bp, int cmd, long larg, void * parg);

c_proto void ERR_new(void);

c_proto void ERR_set_debug(const char * file, int line, const char * func);

c_proto void ERR_set_error(int lib, int reason, const char * fmt, ...);

c_proto extern void RSA_free(RSA * r);

c_proto extern int RSA_up_ref(RSA * r);

c_proto extern RSA * d2i_RSAPrivateKey(RSA * * a, const unsigned char * * in, long len);

c_proto extern int EVP_PKEY_assign(EVP_PKEY * pkey, int type, void * key);

c_proto EVP_PKEY * EVP_PKEY_new(void);

c_proto void EVP_PKEY_free(EVP_PKEY * pkey);

c_proto extern RSA * d2i_RSAPrivateKey_bio(BIO * bp, RSA * * rsa);

c_proto extern RSA * PEM_read_bio_RSAPrivateKey(BIO * out, RSA * * x, pem_password_cb * cb, void * u);

c_proto extern int SSL_use_RSAPrivateKey(SSL * ssl, RSA * rsa);

c_proto int SSL_use_PrivateKey(SSL * ssl, EVP_PKEY * pkey);

c_proto extern int SSL_CTX_use_RSAPrivateKey(SSL_CTX * ctx, RSA * rsa);

c_proto int SSL_CTX_use_PrivateKey(SSL_CTX * ctx, EVP_PKEY * pkey);

c_proto pem_password_cb * SSL_CTX_get_default_passwd_cb(SSL_CTX * ctx);

c_proto void * SSL_CTX_get_default_passwd_cb_userdata(SSL_CTX * ctx);

c_proto pem_password_cb * SSL_get_default_passwd_cb(SSL * s);

c_proto void * SSL_get_default_passwd_cb_userdata(SSL * s);

c_fn int SSL_use_RSAPrivateKey(SSL * ssl, RSA * rsa) {
  EVP_PKEY * pkey;
  int ret;
  if (rsa == ((void *)0)) {
    (ERR_new(), ERR_set_debug("ssl/ssl_rsa_legacy.c", 23, __func__), ERR_set_error)((20), ((258 | ((1 << 18L) | (2 << 18L)))), ((void *)0));
    return 0;
  }
  if ((pkey = EVP_PKEY_new()) == ((void *)0)) {
    (ERR_new(), ERR_set_debug("ssl/ssl_rsa_legacy.c", 27, __func__), ERR_set_error)((20), ((6 | (2 << 18L))), ((void *)0));
    return 0;
  }
  if (!RSA_up_ref(rsa)) {
    EVP_PKEY_free(pkey);
    return 0;
  }
  if (EVP_PKEY_assign((pkey), 6, (rsa)) <= 0) {
    RSA_free(rsa);
    EVP_PKEY_free(pkey);
    return 0;
  }
  ret = SSL_use_PrivateKey(ssl, pkey);
  EVP_PKEY_free(pkey);
  return ret;
}

c_fn int SSL_use_RSAPrivateKey_file(SSL * ssl, const char * file, int type) {
  int j;
  int ret = 0;
  BIO * in = ((void *)0);
  RSA * rsa = ((void *)0);
  if (file == ((void *)0)) {
    (ERR_new(), ERR_set_debug("ssl/ssl_rsa_legacy.c", 54, __func__), ERR_set_error)((20), ((258 | ((1 << 18L) | (2 << 18L)))), ((void *)0));
    goto end;
  }
  in = BIO_new(BIO_s_file());
  if (in == ((void *)0)) {
    (ERR_new(), ERR_set_debug("ssl/ssl_rsa_legacy.c", 60, __func__), ERR_set_error)((20), ((7 | (2 << 18L))), ((void *)0));
    goto end;
  }
  if ((int)BIO_ctrl(in, 108, 1 | 2, (char *)(file)) <= 0) {
    (ERR_new(), ERR_set_debug("ssl/ssl_rsa_legacy.c", 65, __func__), ERR_set_error)((20), ((2 | (2 << 18L))), ((void *)0));
    goto end;
  }
  if (type == 2) {
    j = (13 | (2 << 18L));
    rsa = d2i_RSAPrivateKey_bio(in, ((void *)0));
  } else
    if (type == 1) {
      j = (9 | (2 << 18L));
      rsa = PEM_read_bio_RSAPrivateKey(in, ((void *)0), SSL_get_default_passwd_cb(ssl), SSL_get_default_passwd_cb_userdata(ssl));
    } else {
      (ERR_new(), ERR_set_debug("ssl/ssl_rsa_legacy.c", 77, __func__), ERR_set_error)((20), (124), ((void *)0));
      goto end;
    }
  if (rsa == ((void *)0)) {
    (ERR_new(), ERR_set_debug("ssl/ssl_rsa_legacy.c", 81, __func__), ERR_set_error)((20), (j), ((void *)0));
    goto end;
  }
  ret = SSL_use_RSAPrivateKey(ssl, rsa);
  RSA_free(rsa);
  end:
  BIO_free(in);
  return ret;
}

c_fn int SSL_use_RSAPrivateKey_ASN1(SSL * ssl, const unsigned char * d, long len) {
  int ret;
  const unsigned char * p;
  RSA * rsa;
  p = d;
  if ((rsa = d2i_RSAPrivateKey(((void *)0), &p, (long)len)) == ((void *)0)) {
    (ERR_new(), ERR_set_debug("ssl/ssl_rsa_legacy.c", 99, __func__), ERR_set_error)((20), ((13 | (2 << 18L))), ((void *)0));
    return 0;
  }
  ret = SSL_use_RSAPrivateKey(ssl, rsa);
  RSA_free(rsa);
  return ret;
}

c_fn int SSL_CTX_use_RSAPrivateKey(SSL_CTX * ctx, RSA * rsa) {
  int ret;
  EVP_PKEY * pkey;
  if (rsa == ((void *)0)) {
    (ERR_new(), ERR_set_debug("ssl/ssl_rsa_legacy.c", 114, __func__), ERR_set_error)((20), ((258 | ((1 << 18L) | (2 << 18L)))), ((void *)0));
    return 0;
  }
  if ((pkey = EVP_PKEY_new()) == ((void *)0)) {
    (ERR_new(), ERR_set_debug("ssl/ssl_rsa_legacy.c", 118, __func__), ERR_set_error)((20), ((6 | (2 << 18L))), ((void *)0));
    return 0;
  }
  if (!RSA_up_ref(rsa)) {
    EVP_PKEY_free(pkey);
    return 0;
  }
  if (EVP_PKEY_assign((pkey), 6, (rsa)) <= 0) {
    RSA_free(rsa);
    EVP_PKEY_free(pkey);
    return 0;
  }
  ret = SSL_CTX_use_PrivateKey(ctx, pkey);
  EVP_PKEY_free(pkey);
  return ret;
}

c_fn int SSL_CTX_use_RSAPrivateKey_file(SSL_CTX * ctx, const char * file, int type) {
  int j;
  int ret = 0;
  BIO * in = ((void *)0);
  RSA * rsa = ((void *)0);
  if (file == ((void *)0)) {
    (ERR_new(), ERR_set_debug("ssl/ssl_rsa_legacy.c", 145, __func__), ERR_set_error)((20), ((258 | ((1 << 18L) | (2 << 18L)))), ((void *)0));
    goto end;
  }
  in = BIO_new(BIO_s_file());
  if (in == ((void *)0)) {
    (ERR_new(), ERR_set_debug("ssl/ssl_rsa_legacy.c", 151, __func__), ERR_set_error)((20), ((7 | (2 << 18L))), ((void *)0));
    goto end;
  }
  if ((int)BIO_ctrl(in, 108, 1 | 2, (char *)(file)) <= 0) {
    (ERR_new(), ERR_set_debug("ssl/ssl_rsa_legacy.c", 156, __func__), ERR_set_error)((20), ((2 | (2 << 18L))), ((void *)0));
    goto end;
  }
  if (type == 2) {
    j = (13 | (2 << 18L));
    rsa = d2i_RSAPrivateKey_bio(in, ((void *)0));
  } else
    if (type == 1) {
      j = (9 | (2 << 18L));
      rsa = PEM_read_bio_RSAPrivateKey(in, ((void *)0), SSL_CTX_get_default_passwd_cb(ctx), SSL_CTX_get_default_passwd_cb_userdata(ctx));
    } else {
      (ERR_new(), ERR_set_debug("ssl/ssl_rsa_legacy.c", 168, __func__), ERR_set_error)((20), (124), ((void *)0));
      goto end;
    }
  if (rsa == ((void *)0)) {
    (ERR_new(), ERR_set_debug("ssl/ssl_rsa_legacy.c", 172, __func__), ERR_set_error)((20), (j), ((void *)0));
    goto end;
  }
  ret = SSL_CTX_use_RSAPrivateKey(ctx, rsa);
  RSA_free(rsa);
  end:
  BIO_free(in);
  return ret;
}

c_fn int SSL_CTX_use_RSAPrivateKey_ASN1(SSL_CTX * ctx, const unsigned char * d, long len) {
  int ret;
  const unsigned char * p;
  RSA * rsa;
  p = d;
  if ((rsa = d2i_RSAPrivateKey(((void *)0), &p, (long)len)) == ((void *)0)) {
    (ERR_new(), ERR_set_debug("ssl/ssl_rsa_legacy.c", 191, __func__), ERR_set_error)((20), ((13 | (2 << 18L))), ((void *)0));
    return 0;
  }
  ret = SSL_CTX_use_RSAPrivateKey(ctx, rsa);
  RSA_free(rsa);
  return ret;
}

c_tu_end sourceTU

end OpenSSL.Ssl.SslRsaLegacy
