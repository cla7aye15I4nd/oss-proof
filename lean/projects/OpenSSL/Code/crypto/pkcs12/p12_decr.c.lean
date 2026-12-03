import C99.DSL

set_option maxRecDepth 2000000
set_option maxHeartbeats 0

namespace OpenSSL.CryptoPkcs12.P12Decr

open C99

c_tu_begin sourceTU "crypto/pkcs12/p12_decr.c"


c_typedef unsigned long size_t;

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

c_fwd struct ASN1_ITEM_st;

c_typedef struct ASN1_ITEM_st ASN1_ITEM;

c_fwd struct bio_st;

c_typedef struct bio_st BIO;

c_fwd struct evp_cipher_st;

c_typedef struct evp_cipher_st EVP_CIPHER;

c_fwd struct evp_cipher_ctx_st;

c_typedef struct evp_cipher_ctx_st EVP_CIPHER_CTX;

c_fwd struct X509_algor_st;

c_typedef struct X509_algor_st X509_ALGOR;

c_fwd struct ossl_lib_ctx_st;

c_typedef struct ossl_lib_ctx_st OSSL_LIB_CTX;

c_pp "void * CRYPTO_zalloc(size_t, const char *, int) __attribute__((malloc));"
c_proto void * CRYPTO_zalloc(size_t num, const char * file, int line);

c_proto void CRYPTO_free(void * ptr, const char * file, int line);

c_proto void OPENSSL_cleanse(void * ptr, size_t len);

c_proto int BIO_dump(BIO * b, const void * bytes, int len);

c_proto int BIO_printf(BIO * bio, const char * format, ...);

c_fwd struct ASN1_VALUE_st;

c_typedef struct ASN1_VALUE_st ASN1_VALUE;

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

c_proto extern ASN1_OCTET_STRING * ASN1_OCTET_STRING_new(void);

c_proto extern void ASN1_OCTET_STRING_free(ASN1_OCTET_STRING * a);

c_proto ASN1_VALUE * ASN1_item_d2i(ASN1_VALUE * * val, const unsigned char * * in, long len, const ASN1_ITEM * it);

c_proto int ASN1_item_i2d(const ASN1_VALUE * val, unsigned char * * out, const ASN1_ITEM * it);

c_proto void ERR_new(void);

c_proto void ERR_set_debug(const char * file, int line, const char * func);

c_proto void ERR_set_error(int lib, int reason, const char * fmt, ...);

c_proto unsigned long EVP_CIPHER_get_flags(const EVP_CIPHER * cipher);

c_proto const EVP_CIPHER * EVP_CIPHER_CTX_get0_cipher(const EVP_CIPHER_CTX * ctx);

c_proto int EVP_CIPHER_CTX_is_encrypting(const EVP_CIPHER_CTX * ctx);

c_proto int EVP_CIPHER_CTX_get_block_size(const EVP_CIPHER_CTX * ctx);

c_proto int EVP_CipherUpdate(EVP_CIPHER_CTX * ctx, unsigned char * out, int * outl, const unsigned char * in, int inl);

c_proto int EVP_CipherFinal_ex(EVP_CIPHER_CTX * ctx, unsigned char * outm, int * outl);

c_proto EVP_CIPHER_CTX * EVP_CIPHER_CTX_new(void);

c_proto void EVP_CIPHER_CTX_free(EVP_CIPHER_CTX * c);

c_proto int EVP_CIPHER_CTX_ctrl(EVP_CIPHER_CTX * ctx, int type, int arg, void * ptr);

c_proto int EVP_PBE_CipherInit_ex(ASN1_OBJECT * pbe_obj, const char * pass, int passlen, ASN1_TYPE * param, EVP_CIPHER_CTX * ctx, int en_de, OSSL_LIB_CTX * libctx, const char * propq);

c_struct X509_algor_st {
  ASN1_OBJECT * algorithm;
  ASN1_TYPE * parameter;
};

c_proto unsigned char * PKCS12_pbe_crypt_ex(const X509_ALGOR * algor, const char * pass, int passlen, const unsigned char * in, int inlen, unsigned char * * data, int * datalen, int en_de, OSSL_LIB_CTX * libctx, const char * propq);

c_proto void * PKCS12_item_decrypt_d2i_ex(const X509_ALGOR * algor, const ASN1_ITEM * it, const char * pass, int passlen, const ASN1_OCTET_STRING * oct, int zbuf, OSSL_LIB_CTX * libctx, const char * propq);

c_proto ASN1_OCTET_STRING * PKCS12_item_i2d_encrypt_ex(X509_ALGOR * algor, const ASN1_ITEM * it, const char * pass, int passlen, void * obj, int zbuf, OSSL_LIB_CTX * ctx, const char * propq);

c_struct asn1_string_st {
  int length;
  int type;
  unsigned char * data;
  long flags;
};

c_struct asn1_object_st {
  const char * sn;
  const char * ln;
  int nid;
  int length;
  const unsigned char * data;
  int flags;
};

c_fn unsigned char * PKCS12_pbe_crypt_ex(const X509_ALGOR * algor, const char * pass, int passlen, const unsigned char * in, int inlen, unsigned char * * data, int * datalen, int en_de, OSSL_LIB_CTX * libctx, const char * propq) {
  unsigned char * out = ((void *)0);
  int outlen;
  int i;
  EVP_CIPHER_CTX * ctx = EVP_CIPHER_CTX_new();
  int max_out_len;
  int mac_len = 0;
  int block_size;
  if (algor == ((void *)0) || inlen < 0 || (in == ((void *)0) && inlen > 0)) {
    (ERR_new(), ERR_set_debug("crypto/pkcs12/p12_decr.c", 35, __func__), ERR_set_error)((35), ((262 | (2 << 18L))), ((void *)0));
    goto err;
  }
  if (ctx == ((void *)0)) {
    (ERR_new(), ERR_set_debug("crypto/pkcs12/p12_decr.c", 40, __func__), ERR_set_error)((35), ((6 | (2 << 18L))), ((void *)0));
    goto err;
  }
  if (!EVP_PBE_CipherInit_ex(algor->algorithm, pass, passlen, algor->parameter, ctx, en_de, libctx, propq))
    goto err;
  block_size = EVP_CIPHER_CTX_get_block_size(ctx);
  if (block_size <= 0) {
    (ERR_new(), ERR_set_debug("crypto/pkcs12/p12_decr.c", 58, __func__), ERR_set_error)((35), ((258 | ((1 << 18L) | (2 << 18L)))), ((void *)0));
    goto err;
  }
  if (inlen > 2147483647 - block_size) {
    (ERR_new(), ERR_set_debug("crypto/pkcs12/p12_decr.c", 63, __func__), ERR_set_error)((35), ((262 | (2 << 18L))), ((void *)0));
    goto err;
  }
  max_out_len = inlen + block_size;
  if ((EVP_CIPHER_get_flags(EVP_CIPHER_CTX_get0_cipher(ctx)) & 33554432) != 0) {
    if (EVP_CIPHER_CTX_ctrl(ctx, 22, 0, &mac_len) <= 0) {
      (ERR_new(), ERR_set_debug("crypto/pkcs12/p12_decr.c", 73, __func__), ERR_set_error)((35), ((259 | ((1 << 18L) | (2 << 18L)))), ((void *)0));
      goto err;
    }
    if (EVP_CIPHER_CTX_is_encrypting(ctx)) {
      if (mac_len < 0 || max_out_len > 2147483647 - mac_len) {
        (ERR_new(), ERR_set_debug("crypto/pkcs12/p12_decr.c", 79, __func__), ERR_set_error)((35), ((262 | (2 << 18L))), ((void *)0));
        goto err;
      }
      max_out_len += mac_len;
    } else {
      if (inlen < mac_len) {
        (ERR_new(), ERR_set_debug("crypto/pkcs12/p12_decr.c", 85, __func__), ERR_set_error)((35), (119), ((void *)0));
        goto err;
      }
      inlen -= mac_len;
      if (EVP_CIPHER_CTX_ctrl(ctx, 17, (int)mac_len, (unsigned char *)in + inlen) <= 0) {
        (ERR_new(), ERR_set_debug("crypto/pkcs12/p12_decr.c", 92, __func__), ERR_set_error)((35), ((259 | ((1 << 18L) | (2 << 18L)))), ((void *)0));
        goto err;
      }
    }
  }
  if ((out = CRYPTO_zalloc(max_out_len, "crypto/pkcs12/p12_decr.c", 98)) == ((void *)0))
    goto err;
  if (!EVP_CipherUpdate(ctx, out, &i, in, inlen)) {
    CRYPTO_free(out, "crypto/pkcs12/p12_decr.c", 102);
    out = ((void *)0);
    (ERR_new(), ERR_set_debug("crypto/pkcs12/p12_decr.c", 104, __func__), ERR_set_error)((35), ((6 | (2 << 18L))), ((void *)0));
    goto err;
  }
  outlen = i;
  if (!EVP_CipherFinal_ex(ctx, out + i, &i)) {
    CRYPTO_free(out, "crypto/pkcs12/p12_decr.c", 110);
    out = ((void *)0);
    (ERR_new(), ERR_set_debug("crypto/pkcs12/p12_decr.c", 112, __func__), ERR_set_error)(35, 116, passlen == 0 ? "empty password" : "maybe wrong password");
    goto err;
  }
  outlen += i;
  if ((EVP_CIPHER_get_flags(EVP_CIPHER_CTX_get0_cipher(ctx)) & 33554432) != 0) {
    if (EVP_CIPHER_CTX_is_encrypting(ctx)) {
      if (EVP_CIPHER_CTX_ctrl(ctx, 16, (int)mac_len, out + outlen) <= 0) {
        CRYPTO_free(out, "crypto/pkcs12/p12_decr.c", 125);
        out = ((void *)0);
        (ERR_new(), ERR_set_debug("crypto/pkcs12/p12_decr.c", 127, __func__), ERR_set_error)((35), ((259 | ((1 << 18L) | (2 << 18L)))), ((void *)0));
        goto err;
      }
      outlen += mac_len;
    }
  }
  if (datalen)
    *datalen = outlen;
  if (data)
    *data = out;
  err:
  EVP_CIPHER_CTX_free(ctx);
  return out;
}

c_fn unsigned char * PKCS12_pbe_crypt(const X509_ALGOR * algor, const char * pass, int passlen, const unsigned char * in, int inlen, unsigned char * * data, int * datalen, int en_de) {
  return PKCS12_pbe_crypt_ex(algor, pass, passlen, in, inlen, data, datalen, en_de, ((void *)0), ((void *)0));
}

c_fn void * PKCS12_item_decrypt_d2i_ex(const X509_ALGOR * algor, const ASN1_ITEM * it, const char * pass, int passlen, const ASN1_OCTET_STRING * oct, int zbuf, OSSL_LIB_CTX * libctx, const char * propq) {
  unsigned char * out = ((void *)0);
  const unsigned char * p;
  void * ret;
  int outlen = 0;
  if (oct == ((void *)0)) {
    (ERR_new(), ERR_set_debug("crypto/pkcs12/p12_decr.c", 168, __func__), ERR_set_error)((35), ((258 | ((1 << 18L) | (2 << 18L)))), ((void *)0));
    return ((void *)0);
  }
  if (!PKCS12_pbe_crypt_ex(algor, pass, passlen, oct->data, oct->length, &out, &outlen, 0, libctx, propq))
    return ((void *)0);
  p = out;
  do {
    BIO * trc_out = ((void *)0);
    if (0) {
      BIO_printf(trc_out, "\x0a");
      BIO_dump(trc_out, out, outlen);
      BIO_printf(trc_out, "\x0a");
    }
  } while (0);
  ret = ASN1_item_d2i(((void *)0), &p, outlen, it);
  if (zbuf)
    OPENSSL_cleanse(out, outlen);
  if (!ret)
    (ERR_new(), ERR_set_debug("crypto/pkcs12/p12_decr.c", 187, __func__), ERR_set_error)((35), (101), ((void *)0));
  CRYPTO_free(out, "crypto/pkcs12/p12_decr.c", 188);
  return ret;
}

c_fn void * PKCS12_item_decrypt_d2i(const X509_ALGOR * algor, const ASN1_ITEM * it, const char * pass, int passlen, const ASN1_OCTET_STRING * oct, int zbuf) {
  return PKCS12_item_decrypt_d2i_ex(algor, it, pass, passlen, oct, zbuf, ((void *)0), ((void *)0));
}

c_fn ASN1_OCTET_STRING * PKCS12_item_i2d_encrypt_ex(X509_ALGOR * algor, const ASN1_ITEM * it, const char * pass, int passlen, void * obj, int zbuf, OSSL_LIB_CTX * ctx, const char * propq) {
  ASN1_OCTET_STRING * oct = ((void *)0);
  unsigned char * in = ((void *)0);
  int inlen;
  if ((oct = ASN1_OCTET_STRING_new()) == ((void *)0)) {
    (ERR_new(), ERR_set_debug("crypto/pkcs12/p12_decr.c", 217, __func__), ERR_set_error)((35), ((13 | (2 << 18L))), ((void *)0));
    goto err;
  }
  inlen = ASN1_item_i2d(obj, &in, it);
  if (!in) {
    (ERR_new(), ERR_set_debug("crypto/pkcs12/p12_decr.c", 222, __func__), ERR_set_error)((35), (102), ((void *)0));
    goto err;
  }
  if (!PKCS12_pbe_crypt_ex(algor, pass, passlen, in, inlen, &oct->data, &oct->length, 1, ctx, propq)) {
    (ERR_new(), ERR_set_debug("crypto/pkcs12/p12_decr.c", 227, __func__), ERR_set_error)((35), (103), ((void *)0));
    CRYPTO_free(in, "crypto/pkcs12/p12_decr.c", 228);
    goto err;
  }
  if (zbuf)
    OPENSSL_cleanse(in, inlen);
  CRYPTO_free(in, "crypto/pkcs12/p12_decr.c", 233);
  return oct;
  err:
  ASN1_OCTET_STRING_free(oct);
  return ((void *)0);
}

c_fn ASN1_OCTET_STRING * PKCS12_item_i2d_encrypt(X509_ALGOR * algor, const ASN1_ITEM * it, const char * pass, int passlen, void * obj, int zbuf) {
  return PKCS12_item_i2d_encrypt_ex(algor, it, pass, passlen, obj, zbuf, ((void *)0), ((void *)0));
}

c_tu_end sourceTU

end OpenSSL.CryptoPkcs12.P12Decr
