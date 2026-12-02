import C99.DSL

set_option maxRecDepth 2000000
set_option maxHeartbeats 0

namespace OpenSSL.CryptoPkcs12.P12P8e

open C99

c_tu_begin sourceTU "crypto/pkcs12/p12_p8e.c"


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

c_fwd struct evp_cipher_st;

c_typedef struct evp_cipher_st EVP_CIPHER;

c_fwd struct evp_cipher_ctx_st;

c_typedef struct evp_cipher_ctx_st EVP_CIPHER_CTX;

c_fwd struct evp_md_st;

c_typedef struct evp_md_st EVP_MD;

c_fwd struct X509_algor_st;

c_typedef struct X509_algor_st X509_ALGOR;

c_fwd struct pkcs8_priv_key_info_st;

c_typedef struct pkcs8_priv_key_info_st PKCS8_PRIV_KEY_INFO;

c_fwd struct ossl_lib_ctx_st;

c_typedef struct ossl_lib_ctx_st OSSL_LIB_CTX;

c_pp "void * CRYPTO_zalloc(size_t, const char *, int) __attribute__((malloc));"
c_proto void * CRYPTO_zalloc(size_t num, const char * file, int line);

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

c_proto extern void ASN1_OCTET_STRING_free(ASN1_OCTET_STRING * a);

c_proto void ERR_new(void);

c_proto void ERR_set_debug(const char * file, int line, const char * func);

c_proto void ERR_set_error(int lib, int reason, const char * fmt, ...);

c_proto int ERR_set_mark(void);

c_proto int ERR_pop_to_mark(void);

c_proto int ERR_clear_last_mark(void);

c_typedef_fn int EVP_PBE_KEYGEN(EVP_CIPHER_CTX *, const char *, int, ASN1_TYPE *, const EVP_CIPHER *, const EVP_MD *, int);

c_proto int EVP_PBE_find(int type, int pbe_nid, int * pcnid, int * pmnid, EVP_PBE_KEYGEN * * pkeygen);

c_struct X509_algor_st {
  ASN1_OBJECT * algorithm;
  ASN1_TYPE * parameter;
};

c_fwd struct X509_sig_st;

c_typedef struct X509_sig_st X509_SIG;

c_fwd struct stack_st_X509_ATTRIBUTE;

c_proto extern void X509_ALGOR_free(X509_ALGOR * a);

c_proto X509_ALGOR * PKCS5_pbe_set_ex(int alg, int iter, const unsigned char * salt, int saltlen, OSSL_LIB_CTX * libctx);

c_proto X509_ALGOR * PKCS5_pbe2_set_iv_ex(const EVP_CIPHER * cipher, int iter, unsigned char * salt, int saltlen, unsigned char * aiv, int prf_nid, OSSL_LIB_CTX * libctx);

c_proto extern const ASN1_ITEM * PKCS8_PRIV_KEY_INFO_it(void);

c_proto X509_SIG * PKCS8_encrypt_ex(int pbe_nid, const EVP_CIPHER * cipher, const char * pass, int passlen, unsigned char * salt, int saltlen, int iter, PKCS8_PRIV_KEY_INFO * p8, OSSL_LIB_CTX * ctx, const char * propq);

c_proto X509_SIG * PKCS8_set0_pbe_ex(const char * pass, int passlen, PKCS8_PRIV_KEY_INFO * p8inf, X509_ALGOR * pbe, OSSL_LIB_CTX * ctx, const char * propq);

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

c_struct pkcs8_priv_key_info_st {
  ASN1_INTEGER * version;
  X509_ALGOR * pkeyalg;
  ASN1_OCTET_STRING * pkey;
  struct stack_st_X509_ATTRIBUTE * attributes;
  ASN1_OCTET_STRING * kpub;
};

c_struct X509_sig_st {
  X509_ALGOR * algor;
  ASN1_OCTET_STRING * digest;
};

c_fn X509_SIG * PKCS8_encrypt_ex(int pbe_nid, const EVP_CIPHER * cipher, const char * pass, int passlen, unsigned char * salt, int saltlen, int iter, PKCS8_PRIV_KEY_INFO * p8inf, OSSL_LIB_CTX * libctx, const char * propq) {
  X509_SIG * p8 = ((void *)0);
  X509_ALGOR * pbe;
  if (pbe_nid == -1) {
    if (cipher == ((void *)0)) {
      (ERR_new(), ERR_set_debug("crypto/pkcs12/p12_p8e.c", 27, __func__), ERR_set_error)((35), ((258 | ((1 << 18L) | (2 << 18L)))), ((void *)0));
      return ((void *)0);
    }
    pbe = PKCS5_pbe2_set_iv_ex(cipher, iter, salt, saltlen, ((void *)0), -1, libctx);
  } else {
    ERR_set_mark();
    if (EVP_PBE_find(1, pbe_nid, ((void *)0), ((void *)0), 0)) {
      ERR_clear_last_mark();
      if (cipher == ((void *)0)) {
        (ERR_new(), ERR_set_debug("crypto/pkcs12/p12_p8e.c", 37, __func__), ERR_set_error)((35), ((258 | ((1 << 18L) | (2 << 18L)))), ((void *)0));
        return ((void *)0);
      }
      pbe = PKCS5_pbe2_set_iv_ex(cipher, iter, salt, saltlen, ((void *)0), pbe_nid, libctx);
    } else {
      ERR_pop_to_mark();
      pbe = PKCS5_pbe_set_ex(pbe_nid, iter, salt, saltlen, libctx);
    }
  }
  if (pbe == ((void *)0)) {
    (ERR_new(), ERR_set_debug("crypto/pkcs12/p12_p8e.c", 48, __func__), ERR_set_error)((35), ((13 | (2 << 18L))), ((void *)0));
    return ((void *)0);
  }
  p8 = PKCS8_set0_pbe_ex(pass, passlen, p8inf, pbe, libctx, propq);
  if (p8 == ((void *)0)) {
    X509_ALGOR_free(pbe);
    return ((void *)0);
  }
  return p8;
}

c_fn X509_SIG * PKCS8_encrypt(int pbe_nid, const EVP_CIPHER * cipher, const char * pass, int passlen, unsigned char * salt, int saltlen, int iter, PKCS8_PRIV_KEY_INFO * p8inf) {
  return PKCS8_encrypt_ex(pbe_nid, cipher, pass, passlen, salt, saltlen, iter, p8inf, ((void *)0), ((void *)0));
}

c_fn X509_SIG * PKCS8_set0_pbe_ex(const char * pass, int passlen, PKCS8_PRIV_KEY_INFO * p8inf, X509_ALGOR * pbe, OSSL_LIB_CTX * ctx, const char * propq) {
  X509_SIG * p8;
  ASN1_OCTET_STRING * enckey;
  enckey = PKCS12_item_i2d_encrypt_ex(pbe, (PKCS8_PRIV_KEY_INFO_it()), pass, passlen, p8inf, 1, ctx, propq);
  if (!enckey) {
    (ERR_new(), ERR_set_debug("crypto/pkcs12/p12_p8e.c", 79, __func__), ERR_set_error)((35), (103), ((void *)0));
    return ((void *)0);
  }
  p8 = CRYPTO_zalloc((sizeof((*p8))), "crypto/pkcs12/p12_p8e.c", 83);
  if (p8 == ((void *)0)) {
    ASN1_OCTET_STRING_free(enckey);
    return ((void *)0);
  }
  p8->algor = pbe;
  p8->digest = enckey;
  return p8;
}

c_fn X509_SIG * PKCS8_set0_pbe(const char * pass, int passlen, PKCS8_PRIV_KEY_INFO * p8inf, X509_ALGOR * pbe) {
  return PKCS8_set0_pbe_ex(pass, passlen, p8inf, pbe, ((void *)0), ((void *)0));
}

c_tu_end sourceTU

end OpenSSL.CryptoPkcs12.P12P8e
