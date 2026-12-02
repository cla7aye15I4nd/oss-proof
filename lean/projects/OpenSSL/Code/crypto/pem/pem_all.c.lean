import C99.DSL

set_option maxRecDepth 2000000
set_option maxHeartbeats 0

namespace OpenSSL.CryptoPem.PemAll

open C99

c_tu_begin sourceTU "crypto/pem/pem_all.c"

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

c_pp "extern int strcmp(const char *, const char *) __attribute__((nothrow, pure, nonnull(1, 2)));"
c_proto extern int strcmp(const char * __s1, const char * __s2);

c_fwd struct asn1_string_st;

c_typedef struct asn1_string_st ASN1_INTEGER;

c_typedef struct asn1_string_st ASN1_ENUMERATED;

c_typedef struct asn1_string_st ASN1_BIT_STRING;

c_typedef struct asn1_string_st ASN1_OCTET_STRING;

c_typedef struct asn1_string_st ASN1_PRINTABLESTRING;

c_typedef struct asn1_string_st ASN1_T61STRING;

c_typedef struct asn1_string_st ASN1_IA5STRING;

c_typedef struct asn1_string_st ASN1_GENERALSTRING;

c_typedef struct asn1_string_st ASN1_UNIVERSALSTRING;

c_typedef struct asn1_string_st ASN1_BMPSTRING;

c_typedef struct asn1_string_st ASN1_UTCTIME;

c_typedef struct asn1_string_st ASN1_GENERALIZEDTIME;

c_typedef struct asn1_string_st ASN1_VISIBLESTRING;

c_typedef struct asn1_string_st ASN1_UTF8STRING;

c_typedef struct asn1_string_st ASN1_STRING;

c_typedef int ASN1_BOOLEAN;

c_fwd struct asn1_type_st;

c_typedef struct asn1_type_st ASN1_TYPE;

c_fwd struct asn1_object_st;

c_typedef struct asn1_object_st ASN1_OBJECT;

c_fwd struct bio_st;

c_typedef struct bio_st BIO;

c_fwd struct evp_cipher_st;

c_typedef struct evp_cipher_st EVP_CIPHER;

c_fwd struct evp_pkey_st;

c_typedef struct evp_pkey_st EVP_PKEY;

c_fwd struct dh_st;

c_typedef struct dh_st DH;

c_fwd struct dsa_st;

c_typedef struct dsa_st DSA;

c_fwd struct rsa_st;

c_typedef struct rsa_st RSA;

c_fwd struct ec_key_st;

c_typedef struct ec_key_st EC_KEY;

c_fwd struct X509_algor_st;

c_typedef struct X509_algor_st X509_ALGOR;

c_fwd struct X509_crl_st;

c_typedef struct X509_crl_st X509_CRL;

c_fwd struct X509_pubkey_st;

c_typedef struct X509_pubkey_st X509_PUBKEY;

c_fwd struct ossl_lib_ctx_st;

c_typedef struct ossl_lib_ctx_st OSSL_LIB_CTX;

c_typedef_fn int pem_password_cb(char *, int, int, void *);

c_fwd struct ossl_encoder_ctx_st;

c_typedef struct ossl_encoder_ctx_st OSSL_ENCODER_CTX;

c_proto void CRYPTO_free(void * ptr, const char * file, int line);

c_fwd struct bio_method_st;

c_typedef struct bio_method_st BIO_METHOD;

c_proto const BIO_METHOD * BIO_s_file(void);

c_proto BIO * BIO_new(const BIO_METHOD * type);

c_proto int BIO_free(BIO * a);

c_proto long BIO_ctrl(BIO * bp, int cmd, long larg, void * parg);

c_fwd struct stack_st_X509_ALGOR;

c_fwd struct ASN1_VALUE_st;

c_typedef struct ASN1_VALUE_st ASN1_VALUE;

c_typedef_fn int i2d_of_void(const void *, unsigned char * *);

c_struct asn1_type_st {
  int type;
  union {
    char * ptr;
    ASN1_BOOLEAN boolean;
    ASN1_STRING * asn1_string;
    ASN1_OBJECT * object;
    ASN1_INTEGER * integer;
    ASN1_ENUMERATED * enumerated;
    ASN1_BIT_STRING * bit_string;
    ASN1_OCTET_STRING * octet_string;
    ASN1_PRINTABLESTRING * printablestring;
    ASN1_T61STRING * t61string;
    ASN1_IA5STRING * ia5string;
    ASN1_GENERALSTRING * generalstring;
    ASN1_BMPSTRING * bmpstring;
    ASN1_UNIVERSALSTRING * universalstring;
    ASN1_UTCTIME * utctime;
    ASN1_GENERALIZEDTIME * generalizedtime;
    ASN1_VISIBLESTRING * visiblestring;
    ASN1_UTF8STRING * utf8string;
    ASN1_STRING * set;
    ASN1_STRING * sequence;
    ASN1_VALUE * asn1_value;
  } value;
};

c_proto void ERR_new(void);

c_proto void ERR_set_debug(const char * file, int line, const char * func);

c_proto void ERR_set_error(int lib, int reason, const char * fmt, ...);

c_proto extern struct rsa_st * EVP_PKEY_get1_RSA(EVP_PKEY * pkey);

c_proto extern struct dsa_st * EVP_PKEY_get1_DSA(EVP_PKEY * pkey);

c_proto extern struct ec_key_st * EVP_PKEY_get1_EC_KEY(EVP_PKEY * pkey);

c_proto void EVP_PKEY_free(EVP_PKEY * pkey);

c_fwd struct ec_group_st;

c_typedef struct ec_group_st EC_GROUP;

c_proto EC_GROUP * d2i_ECPKParameters(EC_GROUP * * arg0, const unsigned char * * in, long len);

c_proto int i2d_ECPKParameters(const EC_GROUP * arg0, unsigned char * * out);

c_proto extern void EC_KEY_free(EC_KEY * key);

c_proto extern int i2d_ECPrivateKey(const EC_KEY * key, unsigned char * * out);

c_proto extern void RSA_free(RSA * r);

c_proto extern RSA * d2i_RSAPublicKey(RSA * * a, const unsigned char * * in, long len);

c_proto extern int i2d_RSAPublicKey(const RSA * a, unsigned char * * out);

c_proto extern int i2d_RSAPrivateKey(const RSA * a, unsigned char * * out);

c_proto extern DH * d2i_DHparams(DH * * a, const unsigned char * * in, long len);

c_proto extern int i2d_DHparams(const DH * a, unsigned char * * out);

c_proto extern DH * d2i_DHxparams(DH * * a, const unsigned char * * in, long len);

c_proto extern int i2d_DHxparams(const DH * a, unsigned char * * out);

c_proto extern void DSA_free(DSA * r);

c_proto extern int i2d_DSAPrivateKey(const DSA * a, unsigned char * * out);

c_proto extern DSA * d2i_DSAparams(DSA * * a, const unsigned char * * in, long len);

c_proto extern int i2d_DSAparams(const DSA * a, unsigned char * * out);

c_fwd struct stack_st_X509;

c_fwd struct stack_st_X509_CRL;

c_struct X509_algor_st {
  ASN1_OBJECT * algorithm;
  ASN1_TYPE * parameter;
};

c_fwd struct X509_req_st;

c_typedef struct X509_req_st X509_REQ;

c_struct Netscape_certificate_sequence {
  ASN1_OBJECT * type;
  struct stack_st_X509 * certs;
};

c_typedef struct Netscape_certificate_sequence NETSCAPE_CERT_SEQUENCE;

c_struct PKCS7_CTX_st {
  OSSL_LIB_CTX * libctx;
  char * propq;
};

c_typedef struct PKCS7_CTX_st PKCS7_CTX;

c_fwd struct stack_st_PKCS7_SIGNER_INFO;

c_fwd struct stack_st_PKCS7_RECIP_INFO;

c_fwd struct pkcs7_st;

c_struct pkcs7_signed_st {
  ASN1_INTEGER * version;
  struct stack_st_X509_ALGOR * md_algs;
  struct stack_st_X509 * cert;
  struct stack_st_X509_CRL * crl;
  struct stack_st_PKCS7_SIGNER_INFO * signer_info;
  struct pkcs7_st * contents;
};

c_typedef struct pkcs7_signed_st PKCS7_SIGNED;

c_struct pkcs7_enc_content_st {
  ASN1_OBJECT * content_type;
  X509_ALGOR * algorithm;
  ASN1_OCTET_STRING * enc_data;
  const EVP_CIPHER * cipher;
  const PKCS7_CTX * ctx;
};

c_typedef struct pkcs7_enc_content_st PKCS7_ENC_CONTENT;

c_struct pkcs7_enveloped_st {
  ASN1_INTEGER * version;
  struct stack_st_PKCS7_RECIP_INFO * recipientinfo;
  PKCS7_ENC_CONTENT * enc_data;
};

c_typedef struct pkcs7_enveloped_st PKCS7_ENVELOPE;

c_struct pkcs7_signedandenveloped_st {
  ASN1_INTEGER * version;
  struct stack_st_X509_ALGOR * md_algs;
  struct stack_st_X509 * cert;
  struct stack_st_X509_CRL * crl;
  struct stack_st_PKCS7_SIGNER_INFO * signer_info;
  PKCS7_ENC_CONTENT * enc_data;
  struct stack_st_PKCS7_RECIP_INFO * recipientinfo;
};

c_typedef struct pkcs7_signedandenveloped_st PKCS7_SIGN_ENVELOPE;

c_struct pkcs7_digest_st {
  ASN1_INTEGER * version;
  X509_ALGOR * md;
  struct pkcs7_st * contents;
  ASN1_OCTET_STRING * digest;
};

c_typedef struct pkcs7_digest_st PKCS7_DIGEST;

c_struct pkcs7_encrypted_st {
  ASN1_INTEGER * version;
  PKCS7_ENC_CONTENT * enc_data;
};

c_typedef struct pkcs7_encrypted_st PKCS7_ENCRYPT;

c_struct pkcs7_st {
  unsigned char * asn1;
  long length;
  int state;
  int detached;
  ASN1_OBJECT * type;
  union {
    char * ptr;
    ASN1_OCTET_STRING * data;
    PKCS7_SIGNED * sign;
    PKCS7_ENVELOPE * enveloped;
    PKCS7_SIGN_ENVELOPE * signed_and_enveloped;
    PKCS7_DIGEST * digest;
    PKCS7_ENCRYPT * encrypted;
    ASN1_TYPE * other;
  } d;
  PKCS7_CTX ctx;
};

c_typedef struct pkcs7_st PKCS7;

c_proto extern PKCS7 * d2i_PKCS7(PKCS7 * * a, const unsigned char * * in, long len);

c_proto extern int i2d_PKCS7(const PKCS7 * a, unsigned char * * out);

c_proto extern X509_PUBKEY * d2i_X509_PUBKEY(X509_PUBKEY * * a, const unsigned char * * in, long len);

c_proto extern int i2d_X509_PUBKEY(const X509_PUBKEY * a, unsigned char * * out);

c_proto extern int i2d_PUBKEY(const EVP_PKEY * a, unsigned char * * out);

c_proto extern RSA * d2i_RSA_PUBKEY(RSA * * a, const unsigned char * * in, long len);

c_proto extern int i2d_RSA_PUBKEY(const RSA * a, unsigned char * * out);

c_proto extern DSA * d2i_DSA_PUBKEY(DSA * * a, const unsigned char * * in, long len);

c_proto extern int i2d_DSA_PUBKEY(const DSA * a, unsigned char * * out);

c_proto extern EC_KEY * d2i_EC_PUBKEY(EC_KEY * * a, const unsigned char * * in, long len);

c_proto extern int i2d_EC_PUBKEY(const EC_KEY * a, unsigned char * * out);

c_proto extern X509_REQ * d2i_X509_REQ(X509_REQ * * a, const unsigned char * * in, long len);

c_proto extern int i2d_X509_REQ(const X509_REQ * a, unsigned char * * out);

c_proto extern X509_CRL * d2i_X509_CRL(X509_CRL * * a, const unsigned char * * in, long len);

c_proto extern int i2d_X509_CRL(const X509_CRL * a, unsigned char * * out);

c_proto extern NETSCAPE_CERT_SEQUENCE * d2i_NETSCAPE_CERT_SEQUENCE(NETSCAPE_CERT_SEQUENCE * * a, const unsigned char * * in, long len);

c_proto extern int i2d_NETSCAPE_CERT_SEQUENCE(const NETSCAPE_CERT_SEQUENCE * a, unsigned char * * out);

c_proto int PEM_bytes_read_bio(unsigned char * * pdata, long * plen, char * * pnm, const char * name, BIO * bp, pem_password_cb * cb, void * u);

c_proto int PEM_ASN1_write_bio(i2d_of_void * i2d, const char * name, BIO * bp, const void * x, const EVP_CIPHER * enc, const unsigned char * kstr, int klen, pem_password_cb * cb, void * u);

c_proto int PEM_ASN1_write(i2d_of_void * i2d, const char * name, FILE * fp, const void * x, const EVP_CIPHER * enc, const unsigned char * kstr, int klen, pem_password_cb * callback, void * u);

c_proto extern DH * PEM_read_bio_DHparams(BIO * out, DH * * x, pem_password_cb * cb, void * u);

c_proto extern EVP_PKEY * PEM_read_bio_PrivateKey(BIO * out, EVP_PKEY * * x, pem_password_cb * cb, void * u);

c_proto extern EVP_PKEY * PEM_read_PrivateKey(FILE * out, EVP_PKEY * * x, pem_password_cb * cb, void * u);

c_proto void OSSL_ENCODER_CTX_free(OSSL_ENCODER_CTX * ctx);

c_proto int OSSL_ENCODER_CTX_get_num_encoders(OSSL_ENCODER_CTX * ctx);

c_proto int OSSL_ENCODER_to_bio(OSSL_ENCODER_CTX * ctx, BIO * out);

c_proto int OSSL_ENCODER_to_fp(OSSL_ENCODER_CTX * ctx, FILE * fp);

c_proto OSSL_ENCODER_CTX * OSSL_ENCODER_CTX_new_for_pkey(const EVP_PKEY * pkey, int selection, const char * output_type, const char * output_struct, const char * propquery);

c_proto static RSA * pkey_get_rsa(EVP_PKEY * key, RSA * * rsa);

c_proto static DSA * pkey_get_dsa(EVP_PKEY * key, DSA * * dsa);

c_proto static EC_KEY * pkey_get_eckey(EVP_PKEY * key, EC_KEY * * eckey);

c_fn X509_REQ * PEM_read_bio_X509_REQ(BIO * bp, X509_REQ * * x, pem_password_cb * cb, void * u) {
  const unsigned char * p = ((void *)0);
  unsigned char * data = ((void *)0);
  long len;
  X509_REQ * ret = ((void *)0);
  if (!PEM_bytes_read_bio(&data, &len, ((void *)0), "CERTIFICATE REQUEST", bp, cb, u))
    return ((void *)0);
  p = data;
  ret = d2i_X509_REQ(x, &p, len);
  if (ret == ((void *)0))
    (ERR_new(), ERR_set_debug("crypto/pem/pem_all.c", 37, __func__), ERR_set_error)((9), ((13 | (2 << 18L))), ((void *)0));
  CRYPTO_free(data, "crypto/pem/pem_all.c", 37);
  return ret;
}

c_fn X509_REQ * PEM_read_X509_REQ(FILE * fp, X509_REQ * * x, pem_password_cb * cb, void * u) {
  BIO * b;
  const unsigned char * p = ((void *)0);
  unsigned char * data = ((void *)0);
  long len;
  X509_REQ * ret = ((void *)0);
  if ((b = BIO_new(BIO_s_file())) == ((void *)0)) {
    (ERR_new(), ERR_set_debug("crypto/pem/pem_all.c", 37, __func__), ERR_set_error)((9), ((7 | (2 << 18L))), ((void *)0));
    return ((void *)0);
  }
  BIO_ctrl(b, 106, 0, (char *)(fp));
  if (PEM_bytes_read_bio(&data, &len, ((void *)0), "CERTIFICATE REQUEST", b, cb, u)) {
    p = data;
    ret = d2i_X509_REQ(x, &p, len);
    if (ret == ((void *)0))
      (ERR_new(), ERR_set_debug("crypto/pem/pem_all.c", 37, __func__), ERR_set_error)((9), ((13 | (2 << 18L))), ((void *)0));
  }
  BIO_free(b);
  CRYPTO_free(data, "crypto/pem/pem_all.c", 37);
  return ret;
}

c_fn int PEM_write_bio_X509_REQ(BIO * out, const X509_REQ * x) {
  return PEM_ASN1_write_bio((i2d_of_void *)i2d_X509_REQ, "CERTIFICATE REQUEST", out, x, ((void *)0), ((void *)0), 0, ((void *)0), ((void *)0));
}

c_fn int PEM_write_X509_REQ(FILE * out, const X509_REQ * x) {
  return PEM_ASN1_write((i2d_of_void *)i2d_X509_REQ, "CERTIFICATE REQUEST", out, x, ((void *)0), ((void *)0), 0, ((void *)0), ((void *)0));
}

c_fn int PEM_write_bio_X509_REQ_NEW(BIO * out, const X509_REQ * x) {
  return PEM_ASN1_write_bio((i2d_of_void *)i2d_X509_REQ, "NEW CERTIFICATE REQUEST", out, x, ((void *)0), ((void *)0), 0, ((void *)0), ((void *)0));
}

c_fn int PEM_write_X509_REQ_NEW(FILE * out, const X509_REQ * x) {
  return PEM_ASN1_write((i2d_of_void *)i2d_X509_REQ, "NEW CERTIFICATE REQUEST", out, x, ((void *)0), ((void *)0), 0, ((void *)0), ((void *)0));
}

c_fn X509_CRL * PEM_read_bio_X509_CRL(BIO * bp, X509_CRL * * x, pem_password_cb * cb, void * u) {
  const unsigned char * p = ((void *)0);
  unsigned char * data = ((void *)0);
  long len;
  X509_CRL * ret = ((void *)0);
  if (!PEM_bytes_read_bio(&data, &len, ((void *)0), "X509 CRL", bp, cb, u))
    return ((void *)0);
  p = data;
  ret = d2i_X509_CRL(x, &p, len);
  if (ret == ((void *)0))
    (ERR_new(), ERR_set_debug("crypto/pem/pem_all.c", 40, __func__), ERR_set_error)((9), ((13 | (2 << 18L))), ((void *)0));
  CRYPTO_free(data, "crypto/pem/pem_all.c", 40);
  return ret;
}

c_fn X509_CRL * PEM_read_X509_CRL(FILE * fp, X509_CRL * * x, pem_password_cb * cb, void * u) {
  BIO * b;
  const unsigned char * p = ((void *)0);
  unsigned char * data = ((void *)0);
  long len;
  X509_CRL * ret = ((void *)0);
  if ((b = BIO_new(BIO_s_file())) == ((void *)0)) {
    (ERR_new(), ERR_set_debug("crypto/pem/pem_all.c", 40, __func__), ERR_set_error)((9), ((7 | (2 << 18L))), ((void *)0));
    return ((void *)0);
  }
  BIO_ctrl(b, 106, 0, (char *)(fp));
  if (PEM_bytes_read_bio(&data, &len, ((void *)0), "X509 CRL", b, cb, u)) {
    p = data;
    ret = d2i_X509_CRL(x, &p, len);
    if (ret == ((void *)0))
      (ERR_new(), ERR_set_debug("crypto/pem/pem_all.c", 40, __func__), ERR_set_error)((9), ((13 | (2 << 18L))), ((void *)0));
  }
  BIO_free(b);
  CRYPTO_free(data, "crypto/pem/pem_all.c", 40);
  return ret;
}

c_fn int PEM_write_bio_X509_CRL(BIO * out, const X509_CRL * x) {
  return PEM_ASN1_write_bio((i2d_of_void *)i2d_X509_CRL, "X509 CRL", out, x, ((void *)0), ((void *)0), 0, ((void *)0), ((void *)0));
}

c_fn int PEM_write_X509_CRL(FILE * out, const X509_CRL * x) {
  return PEM_ASN1_write((i2d_of_void *)i2d_X509_CRL, "X509 CRL", out, x, ((void *)0), ((void *)0), 0, ((void *)0), ((void *)0));
}

c_fn X509_PUBKEY * PEM_read_bio_X509_PUBKEY(BIO * bp, X509_PUBKEY * * x, pem_password_cb * cb, void * u) {
  const unsigned char * p = ((void *)0);
  unsigned char * data = ((void *)0);
  long len;
  X509_PUBKEY * ret = ((void *)0);
  if (!PEM_bytes_read_bio(&data, &len, ((void *)0), "PUBLIC KEY", bp, cb, u))
    return ((void *)0);
  p = data;
  ret = d2i_X509_PUBKEY(x, &p, len);
  if (ret == ((void *)0))
    (ERR_new(), ERR_set_debug("crypto/pem/pem_all.c", 41, __func__), ERR_set_error)((9), ((13 | (2 << 18L))), ((void *)0));
  CRYPTO_free(data, "crypto/pem/pem_all.c", 41);
  return ret;
}

c_fn X509_PUBKEY * PEM_read_X509_PUBKEY(FILE * fp, X509_PUBKEY * * x, pem_password_cb * cb, void * u) {
  BIO * b;
  const unsigned char * p = ((void *)0);
  unsigned char * data = ((void *)0);
  long len;
  X509_PUBKEY * ret = ((void *)0);
  if ((b = BIO_new(BIO_s_file())) == ((void *)0)) {
    (ERR_new(), ERR_set_debug("crypto/pem/pem_all.c", 41, __func__), ERR_set_error)((9), ((7 | (2 << 18L))), ((void *)0));
    return ((void *)0);
  }
  BIO_ctrl(b, 106, 0, (char *)(fp));
  if (PEM_bytes_read_bio(&data, &len, ((void *)0), "PUBLIC KEY", b, cb, u)) {
    p = data;
    ret = d2i_X509_PUBKEY(x, &p, len);
    if (ret == ((void *)0))
      (ERR_new(), ERR_set_debug("crypto/pem/pem_all.c", 41, __func__), ERR_set_error)((9), ((13 | (2 << 18L))), ((void *)0));
  }
  BIO_free(b);
  CRYPTO_free(data, "crypto/pem/pem_all.c", 41);
  return ret;
}

c_fn int PEM_write_bio_X509_PUBKEY(BIO * out, const X509_PUBKEY * x) {
  return PEM_ASN1_write_bio((i2d_of_void *)i2d_X509_PUBKEY, "PUBLIC KEY", out, x, ((void *)0), ((void *)0), 0, ((void *)0), ((void *)0));
}

c_fn int PEM_write_X509_PUBKEY(FILE * out, const X509_PUBKEY * x) {
  return PEM_ASN1_write((i2d_of_void *)i2d_X509_PUBKEY, "PUBLIC KEY", out, x, ((void *)0), ((void *)0), 0, ((void *)0), ((void *)0));
}

c_fn PKCS7 * PEM_read_bio_PKCS7(BIO * bp, PKCS7 * * x, pem_password_cb * cb, void * u) {
  const unsigned char * p = ((void *)0);
  unsigned char * data = ((void *)0);
  long len;
  PKCS7 * ret = ((void *)0);
  if (!PEM_bytes_read_bio(&data, &len, ((void *)0), "PKCS7", bp, cb, u))
    return ((void *)0);
  p = data;
  ret = d2i_PKCS7(x, &p, len);
  if (ret == ((void *)0))
    (ERR_new(), ERR_set_debug("crypto/pem/pem_all.c", 42, __func__), ERR_set_error)((9), ((13 | (2 << 18L))), ((void *)0));
  CRYPTO_free(data, "crypto/pem/pem_all.c", 42);
  return ret;
}

c_fn PKCS7 * PEM_read_PKCS7(FILE * fp, PKCS7 * * x, pem_password_cb * cb, void * u) {
  BIO * b;
  const unsigned char * p = ((void *)0);
  unsigned char * data = ((void *)0);
  long len;
  PKCS7 * ret = ((void *)0);
  if ((b = BIO_new(BIO_s_file())) == ((void *)0)) {
    (ERR_new(), ERR_set_debug("crypto/pem/pem_all.c", 42, __func__), ERR_set_error)((9), ((7 | (2 << 18L))), ((void *)0));
    return ((void *)0);
  }
  BIO_ctrl(b, 106, 0, (char *)(fp));
  if (PEM_bytes_read_bio(&data, &len, ((void *)0), "PKCS7", b, cb, u)) {
    p = data;
    ret = d2i_PKCS7(x, &p, len);
    if (ret == ((void *)0))
      (ERR_new(), ERR_set_debug("crypto/pem/pem_all.c", 42, __func__), ERR_set_error)((9), ((13 | (2 << 18L))), ((void *)0));
  }
  BIO_free(b);
  CRYPTO_free(data, "crypto/pem/pem_all.c", 42);
  return ret;
}

c_fn int PEM_write_bio_PKCS7(BIO * out, const PKCS7 * x) {
  return PEM_ASN1_write_bio((i2d_of_void *)i2d_PKCS7, "PKCS7", out, x, ((void *)0), ((void *)0), 0, ((void *)0), ((void *)0));
}

c_fn int PEM_write_PKCS7(FILE * out, const PKCS7 * x) {
  return PEM_ASN1_write((i2d_of_void *)i2d_PKCS7, "PKCS7", out, x, ((void *)0), ((void *)0), 0, ((void *)0), ((void *)0));
}

c_fn NETSCAPE_CERT_SEQUENCE * PEM_read_bio_NETSCAPE_CERT_SEQUENCE(BIO * bp, NETSCAPE_CERT_SEQUENCE * * x, pem_password_cb * cb, void * u) {
  const unsigned char * p = ((void *)0);
  unsigned char * data = ((void *)0);
  long len;
  NETSCAPE_CERT_SEQUENCE * ret = ((void *)0);
  if (!PEM_bytes_read_bio(&data, &len, ((void *)0), "CERTIFICATE", bp, cb, u))
    return ((void *)0);
  p = data;
  ret = d2i_NETSCAPE_CERT_SEQUENCE(x, &p, len);
  if (ret == ((void *)0))
    (ERR_new(), ERR_set_debug("crypto/pem/pem_all.c", 45, __func__), ERR_set_error)((9), ((13 | (2 << 18L))), ((void *)0));
  CRYPTO_free(data, "crypto/pem/pem_all.c", 45);
  return ret;
}

c_fn NETSCAPE_CERT_SEQUENCE * PEM_read_NETSCAPE_CERT_SEQUENCE(FILE * fp, NETSCAPE_CERT_SEQUENCE * * x, pem_password_cb * cb, void * u) {
  BIO * b;
  const unsigned char * p = ((void *)0);
  unsigned char * data = ((void *)0);
  long len;
  NETSCAPE_CERT_SEQUENCE * ret = ((void *)0);
  if ((b = BIO_new(BIO_s_file())) == ((void *)0)) {
    (ERR_new(), ERR_set_debug("crypto/pem/pem_all.c", 45, __func__), ERR_set_error)((9), ((7 | (2 << 18L))), ((void *)0));
    return ((void *)0);
  }
  BIO_ctrl(b, 106, 0, (char *)(fp));
  if (PEM_bytes_read_bio(&data, &len, ((void *)0), "CERTIFICATE", b, cb, u)) {
    p = data;
    ret = d2i_NETSCAPE_CERT_SEQUENCE(x, &p, len);
    if (ret == ((void *)0))
      (ERR_new(), ERR_set_debug("crypto/pem/pem_all.c", 45, __func__), ERR_set_error)((9), ((13 | (2 << 18L))), ((void *)0));
  }
  BIO_free(b);
  CRYPTO_free(data, "crypto/pem/pem_all.c", 45);
  return ret;
}

c_fn int PEM_write_bio_NETSCAPE_CERT_SEQUENCE(BIO * out, const NETSCAPE_CERT_SEQUENCE * x) {
  return PEM_ASN1_write_bio((i2d_of_void *)i2d_NETSCAPE_CERT_SEQUENCE, "CERTIFICATE", out, x, ((void *)0), ((void *)0), 0, ((void *)0), ((void *)0));
}

c_fn int PEM_write_NETSCAPE_CERT_SEQUENCE(FILE * out, const NETSCAPE_CERT_SEQUENCE * x) {
  return PEM_ASN1_write((i2d_of_void *)i2d_NETSCAPE_CERT_SEQUENCE, "CERTIFICATE", out, x, ((void *)0), ((void *)0), 0, ((void *)0), ((void *)0));
}

c_fn static RSA * pkey_get_rsa(EVP_PKEY * key, RSA * * rsa) {
  RSA * rtmp;
  if (!key)
    return ((void *)0);
  rtmp = EVP_PKEY_get1_RSA(key);
  EVP_PKEY_free(key);
  if (!rtmp)
    return ((void *)0);
  if (rsa) {
    RSA_free(*rsa);
    *rsa = rtmp;
  }
  return rtmp;
}

c_fn RSA * PEM_read_bio_RSAPrivateKey(BIO * bp, RSA * * rsa, pem_password_cb * cb, void * u) {
  EVP_PKEY * pktmp;
  pktmp = PEM_read_bio_PrivateKey(bp, ((void *)0), cb, u);
  return pkey_get_rsa(pktmp, rsa);
}

c_fn RSA * PEM_read_RSAPrivateKey(FILE * fp, RSA * * rsa, pem_password_cb * cb, void * u) {
  EVP_PKEY * pktmp;
  pktmp = PEM_read_PrivateKey(fp, ((void *)0), cb, u);
  return pkey_get_rsa(pktmp, rsa);
}

c_fn int PEM_write_bio_RSAPrivateKey(BIO * out, const RSA * x, const EVP_CIPHER * enc, const unsigned char * kstr, int klen, pem_password_cb * cb, void * u) {
  return PEM_ASN1_write_bio((i2d_of_void *)i2d_RSAPrivateKey, "RSA PRIVATE KEY", out, x, enc, kstr, klen, cb, u);
}

c_fn int PEM_write_RSAPrivateKey(FILE * out, const RSA * x, const EVP_CIPHER * enc, const unsigned char * kstr, int klen, pem_password_cb * cb, void * u) {
  return PEM_ASN1_write((i2d_of_void *)i2d_RSAPrivateKey, "RSA PRIVATE KEY", out, x, enc, kstr, klen, cb, u);
}

c_fn RSA * PEM_read_bio_RSAPublicKey(BIO * bp, RSA * * x, pem_password_cb * cb, void * u) {
  const unsigned char * p = ((void *)0);
  unsigned char * data = ((void *)0);
  long len;
  RSA * ret = ((void *)0);
  if (!PEM_bytes_read_bio(&data, &len, ((void *)0), "RSA PUBLIC KEY", bp, cb, u))
    return ((void *)0);
  p = data;
  ret = d2i_RSAPublicKey(x, &p, len);
  if (ret == ((void *)0))
    (ERR_new(), ERR_set_debug("crypto/pem/pem_all.c", 89, __func__), ERR_set_error)((9), ((13 | (2 << 18L))), ((void *)0));
  CRYPTO_free(data, "crypto/pem/pem_all.c", 89);
  return ret;
}

c_fn RSA * PEM_read_RSAPublicKey(FILE * fp, RSA * * x, pem_password_cb * cb, void * u) {
  BIO * b;
  const unsigned char * p = ((void *)0);
  unsigned char * data = ((void *)0);
  long len;
  RSA * ret = ((void *)0);
  if ((b = BIO_new(BIO_s_file())) == ((void *)0)) {
    (ERR_new(), ERR_set_debug("crypto/pem/pem_all.c", 89, __func__), ERR_set_error)((9), ((7 | (2 << 18L))), ((void *)0));
    return ((void *)0);
  }
  BIO_ctrl(b, 106, 0, (char *)(fp));
  if (PEM_bytes_read_bio(&data, &len, ((void *)0), "RSA PUBLIC KEY", b, cb, u)) {
    p = data;
    ret = d2i_RSAPublicKey(x, &p, len);
    if (ret == ((void *)0))
      (ERR_new(), ERR_set_debug("crypto/pem/pem_all.c", 89, __func__), ERR_set_error)((9), ((13 | (2 << 18L))), ((void *)0));
  }
  BIO_free(b);
  CRYPTO_free(data, "crypto/pem/pem_all.c", 89);
  return ret;
}

c_fn int PEM_write_bio_RSAPublicKey(BIO * out, const RSA * x) {
  return PEM_ASN1_write_bio((i2d_of_void *)i2d_RSAPublicKey, "RSA PUBLIC KEY", out, x, ((void *)0), ((void *)0), 0, ((void *)0), ((void *)0));
}

c_fn int PEM_write_RSAPublicKey(FILE * out, const RSA * x) {
  return PEM_ASN1_write((i2d_of_void *)i2d_RSAPublicKey, "RSA PUBLIC KEY", out, x, ((void *)0), ((void *)0), 0, ((void *)0), ((void *)0));
}

c_fn RSA * PEM_read_bio_RSA_PUBKEY(BIO * bp, RSA * * x, pem_password_cb * cb, void * u) {
  const unsigned char * p = ((void *)0);
  unsigned char * data = ((void *)0);
  long len;
  RSA * ret = ((void *)0);
  if (!PEM_bytes_read_bio(&data, &len, ((void *)0), "PUBLIC KEY", bp, cb, u))
    return ((void *)0);
  p = data;
  ret = d2i_RSA_PUBKEY(x, &p, len);
  if (ret == ((void *)0))
    (ERR_new(), ERR_set_debug("crypto/pem/pem_all.c", 90, __func__), ERR_set_error)((9), ((13 | (2 << 18L))), ((void *)0));
  CRYPTO_free(data, "crypto/pem/pem_all.c", 90);
  return ret;
}

c_fn RSA * PEM_read_RSA_PUBKEY(FILE * fp, RSA * * x, pem_password_cb * cb, void * u) {
  BIO * b;
  const unsigned char * p = ((void *)0);
  unsigned char * data = ((void *)0);
  long len;
  RSA * ret = ((void *)0);
  if ((b = BIO_new(BIO_s_file())) == ((void *)0)) {
    (ERR_new(), ERR_set_debug("crypto/pem/pem_all.c", 90, __func__), ERR_set_error)((9), ((7 | (2 << 18L))), ((void *)0));
    return ((void *)0);
  }
  BIO_ctrl(b, 106, 0, (char *)(fp));
  if (PEM_bytes_read_bio(&data, &len, ((void *)0), "PUBLIC KEY", b, cb, u)) {
    p = data;
    ret = d2i_RSA_PUBKEY(x, &p, len);
    if (ret == ((void *)0))
      (ERR_new(), ERR_set_debug("crypto/pem/pem_all.c", 90, __func__), ERR_set_error)((9), ((13 | (2 << 18L))), ((void *)0));
  }
  BIO_free(b);
  CRYPTO_free(data, "crypto/pem/pem_all.c", 90);
  return ret;
}

c_fn int PEM_write_bio_RSA_PUBKEY(BIO * out, const RSA * x) {
  return PEM_ASN1_write_bio((i2d_of_void *)i2d_RSA_PUBKEY, "PUBLIC KEY", out, x, ((void *)0), ((void *)0), 0, ((void *)0), ((void *)0));
}

c_fn int PEM_write_RSA_PUBKEY(FILE * out, const RSA * x) {
  return PEM_ASN1_write((i2d_of_void *)i2d_RSA_PUBKEY, "PUBLIC KEY", out, x, ((void *)0), ((void *)0), 0, ((void *)0), ((void *)0));
}

c_fn static DSA * pkey_get_dsa(EVP_PKEY * key, DSA * * dsa) {
  DSA * dtmp;
  if (!key)
    return ((void *)0);
  dtmp = EVP_PKEY_get1_DSA(key);
  EVP_PKEY_free(key);
  if (!dtmp)
    return ((void *)0);
  if (dsa) {
    DSA_free(*dsa);
    *dsa = dtmp;
  }
  return dtmp;
}

c_fn DSA * PEM_read_bio_DSAPrivateKey(BIO * bp, DSA * * dsa, pem_password_cb * cb, void * u) {
  EVP_PKEY * pktmp;
  pktmp = PEM_read_bio_PrivateKey(bp, ((void *)0), cb, u);
  return pkey_get_dsa(pktmp, dsa);
}

c_fn int PEM_write_bio_DSAPrivateKey(BIO * out, const DSA * x, const EVP_CIPHER * enc, const unsigned char * kstr, int klen, pem_password_cb * cb, void * u) {
  return PEM_ASN1_write_bio((i2d_of_void *)i2d_DSAPrivateKey, "DSA PRIVATE KEY", out, x, enc, kstr, klen, cb, u);
}

c_fn int PEM_write_DSAPrivateKey(FILE * out, const DSA * x, const EVP_CIPHER * enc, const unsigned char * kstr, int klen, pem_password_cb * cb, void * u) {
  return PEM_ASN1_write((i2d_of_void *)i2d_DSAPrivateKey, "DSA PRIVATE KEY", out, x, enc, kstr, klen, cb, u);
}

c_fn DSA * PEM_read_bio_DSA_PUBKEY(BIO * bp, DSA * * x, pem_password_cb * cb, void * u) {
  const unsigned char * p = ((void *)0);
  unsigned char * data = ((void *)0);
  long len;
  DSA * ret = ((void *)0);
  if (!PEM_bytes_read_bio(&data, &len, ((void *)0), "PUBLIC KEY", bp, cb, u))
    return ((void *)0);
  p = data;
  ret = d2i_DSA_PUBKEY(x, &p, len);
  if (ret == ((void *)0))
    (ERR_new(), ERR_set_debug("crypto/pem/pem_all.c", 118, __func__), ERR_set_error)((9), ((13 | (2 << 18L))), ((void *)0));
  CRYPTO_free(data, "crypto/pem/pem_all.c", 118);
  return ret;
}

c_fn DSA * PEM_read_DSA_PUBKEY(FILE * fp, DSA * * x, pem_password_cb * cb, void * u) {
  BIO * b;
  const unsigned char * p = ((void *)0);
  unsigned char * data = ((void *)0);
  long len;
  DSA * ret = ((void *)0);
  if ((b = BIO_new(BIO_s_file())) == ((void *)0)) {
    (ERR_new(), ERR_set_debug("crypto/pem/pem_all.c", 118, __func__), ERR_set_error)((9), ((7 | (2 << 18L))), ((void *)0));
    return ((void *)0);
  }
  BIO_ctrl(b, 106, 0, (char *)(fp));
  if (PEM_bytes_read_bio(&data, &len, ((void *)0), "PUBLIC KEY", b, cb, u)) {
    p = data;
    ret = d2i_DSA_PUBKEY(x, &p, len);
    if (ret == ((void *)0))
      (ERR_new(), ERR_set_debug("crypto/pem/pem_all.c", 118, __func__), ERR_set_error)((9), ((13 | (2 << 18L))), ((void *)0));
  }
  BIO_free(b);
  CRYPTO_free(data, "crypto/pem/pem_all.c", 118);
  return ret;
}

c_fn int PEM_write_bio_DSA_PUBKEY(BIO * out, const DSA * x) {
  return PEM_ASN1_write_bio((i2d_of_void *)i2d_DSA_PUBKEY, "PUBLIC KEY", out, x, ((void *)0), ((void *)0), 0, ((void *)0), ((void *)0));
}

c_fn int PEM_write_DSA_PUBKEY(FILE * out, const DSA * x) {
  return PEM_ASN1_write((i2d_of_void *)i2d_DSA_PUBKEY, "PUBLIC KEY", out, x, ((void *)0), ((void *)0), 0, ((void *)0), ((void *)0));
}

c_fn DSA * PEM_read_DSAPrivateKey(FILE * fp, DSA * * dsa, pem_password_cb * cb, void * u) {
  EVP_PKEY * pktmp;
  pktmp = PEM_read_PrivateKey(fp, ((void *)0), cb, u);
  return pkey_get_dsa(pktmp, dsa);
}

c_fn DSA * PEM_read_bio_DSAparams(BIO * bp, DSA * * x, pem_password_cb * cb, void * u) {
  const unsigned char * p = ((void *)0);
  unsigned char * data = ((void *)0);
  long len;
  DSA * ret = ((void *)0);
  if (!PEM_bytes_read_bio(&data, &len, ((void *)0), "DSA PARAMETERS", bp, cb, u))
    return ((void *)0);
  p = data;
  ret = d2i_DSAparams(x, &p, len);
  if (ret == ((void *)0))
    (ERR_new(), ERR_set_debug("crypto/pem/pem_all.c", 129, __func__), ERR_set_error)((9), ((13 | (2 << 18L))), ((void *)0));
  CRYPTO_free(data, "crypto/pem/pem_all.c", 129);
  return ret;
}

c_fn DSA * PEM_read_DSAparams(FILE * fp, DSA * * x, pem_password_cb * cb, void * u) {
  BIO * b;
  const unsigned char * p = ((void *)0);
  unsigned char * data = ((void *)0);
  long len;
  DSA * ret = ((void *)0);
  if ((b = BIO_new(BIO_s_file())) == ((void *)0)) {
    (ERR_new(), ERR_set_debug("crypto/pem/pem_all.c", 129, __func__), ERR_set_error)((9), ((7 | (2 << 18L))), ((void *)0));
    return ((void *)0);
  }
  BIO_ctrl(b, 106, 0, (char *)(fp));
  if (PEM_bytes_read_bio(&data, &len, ((void *)0), "DSA PARAMETERS", b, cb, u)) {
    p = data;
    ret = d2i_DSAparams(x, &p, len);
    if (ret == ((void *)0))
      (ERR_new(), ERR_set_debug("crypto/pem/pem_all.c", 129, __func__), ERR_set_error)((9), ((13 | (2 << 18L))), ((void *)0));
  }
  BIO_free(b);
  CRYPTO_free(data, "crypto/pem/pem_all.c", 129);
  return ret;
}

c_fn int PEM_write_bio_DSAparams(BIO * out, const DSA * x) {
  return PEM_ASN1_write_bio((i2d_of_void *)i2d_DSAparams, "DSA PARAMETERS", out, x, ((void *)0), ((void *)0), 0, ((void *)0), ((void *)0));
}

c_fn int PEM_write_DSAparams(FILE * out, const DSA * x) {
  return PEM_ASN1_write((i2d_of_void *)i2d_DSAparams, "DSA PARAMETERS", out, x, ((void *)0), ((void *)0), 0, ((void *)0), ((void *)0));
}

c_fn static EC_KEY * pkey_get_eckey(EVP_PKEY * key, EC_KEY * * eckey) {
  EC_KEY * dtmp;
  if (!key)
    return ((void *)0);
  dtmp = EVP_PKEY_get1_EC_KEY(key);
  EVP_PKEY_free(key);
  if (!dtmp)
    return ((void *)0);
  if (eckey) {
    EC_KEY_free(*eckey);
    *eckey = dtmp;
  }
  return dtmp;
}

c_fn EC_KEY * PEM_read_bio_ECPrivateKey(BIO * bp, EC_KEY * * key, pem_password_cb * cb, void * u) {
  EVP_PKEY * pktmp;
  pktmp = PEM_read_bio_PrivateKey(bp, ((void *)0), cb, u);
  return pkey_get_eckey(pktmp, key);
}

c_fn EC_GROUP * PEM_read_bio_ECPKParameters(BIO * bp, EC_GROUP * * x, pem_password_cb * cb, void * u) {
  const unsigned char * p = ((void *)0);
  unsigned char * data = ((void *)0);
  long len;
  EC_GROUP * ret = ((void *)0);
  if (!PEM_bytes_read_bio(&data, &len, ((void *)0), "EC PARAMETERS", bp, cb, u))
    return ((void *)0);
  p = data;
  ret = d2i_ECPKParameters(x, &p, len);
  if (ret == ((void *)0))
    (ERR_new(), ERR_set_debug("crypto/pem/pem_all.c", 159, __func__), ERR_set_error)((9), ((13 | (2 << 18L))), ((void *)0));
  CRYPTO_free(data, "crypto/pem/pem_all.c", 159);
  return ret;
}

c_fn EC_GROUP * PEM_read_ECPKParameters(FILE * fp, EC_GROUP * * x, pem_password_cb * cb, void * u) {
  BIO * b;
  const unsigned char * p = ((void *)0);
  unsigned char * data = ((void *)0);
  long len;
  EC_GROUP * ret = ((void *)0);
  if ((b = BIO_new(BIO_s_file())) == ((void *)0)) {
    (ERR_new(), ERR_set_debug("crypto/pem/pem_all.c", 159, __func__), ERR_set_error)((9), ((7 | (2 << 18L))), ((void *)0));
    return ((void *)0);
  }
  BIO_ctrl(b, 106, 0, (char *)(fp));
  if (PEM_bytes_read_bio(&data, &len, ((void *)0), "EC PARAMETERS", b, cb, u)) {
    p = data;
    ret = d2i_ECPKParameters(x, &p, len);
    if (ret == ((void *)0))
      (ERR_new(), ERR_set_debug("crypto/pem/pem_all.c", 159, __func__), ERR_set_error)((9), ((13 | (2 << 18L))), ((void *)0));
  }
  BIO_free(b);
  CRYPTO_free(data, "crypto/pem/pem_all.c", 159);
  return ret;
}

c_fn int PEM_write_bio_ECPKParameters(BIO * out, const EC_GROUP * x) {
  return PEM_ASN1_write_bio((i2d_of_void *)i2d_ECPKParameters, "EC PARAMETERS", out, x, ((void *)0), ((void *)0), 0, ((void *)0), ((void *)0));
}

c_fn int PEM_write_ECPKParameters(FILE * out, const EC_GROUP * x) {
  return PEM_ASN1_write((i2d_of_void *)i2d_ECPKParameters, "EC PARAMETERS", out, x, ((void *)0), ((void *)0), 0, ((void *)0), ((void *)0));
}

c_fn int PEM_write_bio_ECPrivateKey(BIO * out, const EC_KEY * x, const EVP_CIPHER * enc, const unsigned char * kstr, int klen, pem_password_cb * cb, void * u) {
  return PEM_ASN1_write_bio((i2d_of_void *)i2d_ECPrivateKey, "EC PRIVATE KEY", out, x, enc, kstr, klen, cb, u);
}

c_fn int PEM_write_ECPrivateKey(FILE * out, const EC_KEY * x, const EVP_CIPHER * enc, const unsigned char * kstr, int klen, pem_password_cb * cb, void * u) {
  return PEM_ASN1_write((i2d_of_void *)i2d_ECPrivateKey, "EC PRIVATE KEY", out, x, enc, kstr, klen, cb, u);
}

c_fn EC_KEY * PEM_read_bio_EC_PUBKEY(BIO * bp, EC_KEY * * x, pem_password_cb * cb, void * u) {
  const unsigned char * p = ((void *)0);
  unsigned char * data = ((void *)0);
  long len;
  EC_KEY * ret = ((void *)0);
  if (!PEM_bytes_read_bio(&data, &len, ((void *)0), "PUBLIC KEY", bp, cb, u))
    return ((void *)0);
  p = data;
  ret = d2i_EC_PUBKEY(x, &p, len);
  if (ret == ((void *)0))
    (ERR_new(), ERR_set_debug("crypto/pem/pem_all.c", 163, __func__), ERR_set_error)((9), ((13 | (2 << 18L))), ((void *)0));
  CRYPTO_free(data, "crypto/pem/pem_all.c", 163);
  return ret;
}

c_fn EC_KEY * PEM_read_EC_PUBKEY(FILE * fp, EC_KEY * * x, pem_password_cb * cb, void * u) {
  BIO * b;
  const unsigned char * p = ((void *)0);
  unsigned char * data = ((void *)0);
  long len;
  EC_KEY * ret = ((void *)0);
  if ((b = BIO_new(BIO_s_file())) == ((void *)0)) {
    (ERR_new(), ERR_set_debug("crypto/pem/pem_all.c", 163, __func__), ERR_set_error)((9), ((7 | (2 << 18L))), ((void *)0));
    return ((void *)0);
  }
  BIO_ctrl(b, 106, 0, (char *)(fp));
  if (PEM_bytes_read_bio(&data, &len, ((void *)0), "PUBLIC KEY", b, cb, u)) {
    p = data;
    ret = d2i_EC_PUBKEY(x, &p, len);
    if (ret == ((void *)0))
      (ERR_new(), ERR_set_debug("crypto/pem/pem_all.c", 163, __func__), ERR_set_error)((9), ((13 | (2 << 18L))), ((void *)0));
  }
  BIO_free(b);
  CRYPTO_free(data, "crypto/pem/pem_all.c", 163);
  return ret;
}

c_fn int PEM_write_bio_EC_PUBKEY(BIO * out, const EC_KEY * x) {
  return PEM_ASN1_write_bio((i2d_of_void *)i2d_EC_PUBKEY, "PUBLIC KEY", out, x, ((void *)0), ((void *)0), 0, ((void *)0), ((void *)0));
}

c_fn int PEM_write_EC_PUBKEY(FILE * out, const EC_KEY * x) {
  return PEM_ASN1_write((i2d_of_void *)i2d_EC_PUBKEY, "PUBLIC KEY", out, x, ((void *)0), ((void *)0), 0, ((void *)0), ((void *)0));
}

c_fn EC_KEY * PEM_read_ECPrivateKey(FILE * fp, EC_KEY * * eckey, pem_password_cb * cb, void * u) {
  EVP_PKEY * pktmp;
  pktmp = PEM_read_PrivateKey(fp, ((void *)0), cb, u);
  return pkey_get_eckey(pktmp, eckey);
}

c_fn int PEM_write_bio_DHparams(BIO * out, const DH * x) {
  return PEM_ASN1_write_bio((i2d_of_void *)i2d_DHparams, "DH PARAMETERS", out, x, ((void *)0), ((void *)0), 0, ((void *)0), ((void *)0));
}

c_fn int PEM_write_DHparams(FILE * out, const DH * x) {
  return PEM_ASN1_write((i2d_of_void *)i2d_DHparams, "DH PARAMETERS", out, x, ((void *)0), ((void *)0), 0, ((void *)0), ((void *)0));
}

c_fn int PEM_write_bio_DHxparams(BIO * out, const DH * x) {
  return PEM_ASN1_write_bio((i2d_of_void *)i2d_DHxparams, "X9.42 DH PARAMETERS", out, x, ((void *)0), ((void *)0), 0, ((void *)0), ((void *)0));
}

c_fn int PEM_write_DHxparams(FILE * out, const DH * x) {
  return PEM_ASN1_write((i2d_of_void *)i2d_DHxparams, "X9.42 DH PARAMETERS", out, x, ((void *)0), ((void *)0), 0, ((void *)0), ((void *)0));
}

c_fn DH * PEM_read_bio_DHparams(BIO * bp, DH * * x, pem_password_cb * cb, void * u) {
  char * nm = ((void *)0);
  const unsigned char * p = ((void *)0);
  unsigned char * data = ((void *)0);
  long len;
  DH * ret = ((void *)0);
  if (!PEM_bytes_read_bio(&data, &len, &nm, "DH PARAMETERS", bp, cb, u))
    return ((void *)0);
  p = data;
  if (strcmp(nm, "X9.42 DH PARAMETERS") == 0)
    ret = d2i_DHxparams(x, &p, len);
  else
    ret = d2i_DHparams(x, &p, len);
  if (ret == ((void *)0))
    (ERR_new(), ERR_set_debug("crypto/pem/pem_all.c", 201, __func__), ERR_set_error)((9), ((13 | (2 << 18L))), ((void *)0));
  CRYPTO_free(nm, "crypto/pem/pem_all.c", 202);
  CRYPTO_free(data, "crypto/pem/pem_all.c", 203);
  return ret;
}

c_fn DH * PEM_read_DHparams(FILE * fp, DH * * x, pem_password_cb * cb, void * u) {
  BIO * b;
  DH * ret;
  if ((b = BIO_new(BIO_s_file())) == ((void *)0)) {
    (ERR_new(), ERR_set_debug("crypto/pem/pem_all.c", 214, __func__), ERR_set_error)((9), ((7 | (2 << 18L))), ((void *)0));
    return 0;
  }
  BIO_ctrl(b, 106, 0, (char *)(fp));
  ret = PEM_read_bio_DHparams(b, x, cb, u);
  BIO_free(b);
  return ret;
}

c_fn int PEM_write_bio_PUBKEY(BIO * out, const EVP_PKEY * x) {
  int ret = 0;
  OSSL_ENCODER_CTX * ctx = OSSL_ENCODER_CTX_new_for_pkey(x, (((4 | 128)) | 2), "PEM", "SubjectPublicKeyInfo", (((void *)0)));
  if (OSSL_ENCODER_CTX_get_num_encoders(ctx) == 0) {
    OSSL_ENCODER_CTX_free(ctx);
    goto legacy;
  }
  ;
  ret = OSSL_ENCODER_to_bio(ctx, out);
  OSSL_ENCODER_CTX_free(ctx);
  return ret;
  legacy:
  return PEM_ASN1_write_bio((i2d_of_void *)i2d_PUBKEY, "PUBLIC KEY", out, x, ((void *)0), ((void *)0), 0, ((void *)0), ((void *)0));
}

c_fn int PEM_write_bio_PUBKEY_ex(BIO * out, const EVP_PKEY * x, OSSL_LIB_CTX * libctx, const char * propq) {
  int ret = 0;
  OSSL_ENCODER_CTX * ctx = OSSL_ENCODER_CTX_new_for_pkey(x, (((4 | 128)) | 2), "PEM", "SubjectPublicKeyInfo", (propq));
  if (OSSL_ENCODER_CTX_get_num_encoders(ctx) == 0) {
    OSSL_ENCODER_CTX_free(ctx);
    goto legacy;
  }
  ;
  ret = OSSL_ENCODER_to_bio(ctx, out);
  OSSL_ENCODER_CTX_free(ctx);
  return ret;
  legacy:
  return PEM_ASN1_write_bio((i2d_of_void *)i2d_PUBKEY, "PUBLIC KEY", out, x, ((void *)0), ((void *)0), 0, ((void *)0), ((void *)0));
}

c_fn int PEM_write_PUBKEY(FILE * out, const EVP_PKEY * x) {
  int ret = 0;
  OSSL_ENCODER_CTX * ctx = OSSL_ENCODER_CTX_new_for_pkey(x, (((4 | 128)) | 2), "PEM", "SubjectPublicKeyInfo", (((void *)0)));
  if (OSSL_ENCODER_CTX_get_num_encoders(ctx) == 0) {
    OSSL_ENCODER_CTX_free(ctx);
    goto legacy;
  }
  ;
  ret = OSSL_ENCODER_to_fp(ctx, out);
  OSSL_ENCODER_CTX_free(ctx);
  return ret;
  legacy:
  return PEM_ASN1_write((i2d_of_void *)i2d_PUBKEY, "PUBLIC KEY", out, x, ((void *)0), ((void *)0), 0, ((void *)0), ((void *)0));
}

c_fn int PEM_write_PUBKEY_ex(FILE * out, const EVP_PKEY * x, OSSL_LIB_CTX * libctx, const char * propq) {
  int ret = 0;
  OSSL_ENCODER_CTX * ctx = OSSL_ENCODER_CTX_new_for_pkey(x, (((4 | 128)) | 2), "PEM", "SubjectPublicKeyInfo", (propq));
  if (OSSL_ENCODER_CTX_get_num_encoders(ctx) == 0) {
    OSSL_ENCODER_CTX_free(ctx);
    goto legacy;
  }
  ;
  ret = OSSL_ENCODER_to_fp(ctx, out);
  OSSL_ENCODER_CTX_free(ctx);
  return ret;
  legacy:
  return PEM_ASN1_write((i2d_of_void *)i2d_PUBKEY, "PUBLIC KEY", out, x, ((void *)0), ((void *)0), 0, ((void *)0), ((void *)0));
}

c_tu_end sourceTU

end OpenSSL.CryptoPem.PemAll
