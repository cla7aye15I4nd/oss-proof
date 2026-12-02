import C99.DSL

set_option maxRecDepth 2000000
set_option maxHeartbeats 0

namespace OpenSSL.CryptoPkcs12.P12Init

open C99

c_tu_begin sourceTU "crypto/pkcs12/p12_init.c"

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

c_fwd struct evp_cipher_st;

c_typedef struct evp_cipher_st EVP_CIPHER;

c_fwd struct X509_algor_st;

c_typedef struct X509_algor_st X509_ALGOR;

c_fwd struct ossl_lib_ctx_st;

c_typedef struct ossl_lib_ctx_st OSSL_LIB_CTX;

c_fwd struct stack_st_X509_ALGOR;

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

c_proto int ASN1_INTEGER_set(ASN1_INTEGER * a, long v);

c_proto long ASN1_INTEGER_get(const ASN1_INTEGER * a);

c_proto void ERR_new(void);

c_proto void ERR_set_debug(const char * file, int line, const char * func);

c_proto void ERR_set_error(int lib, int reason, const char * fmt, ...);

c_proto ASN1_OBJECT * OBJ_nid2obj(int n);

c_fwd struct stack_st_X509;

c_fwd struct stack_st_X509_CRL;

c_struct X509_algor_st {
  ASN1_OBJECT * algorithm;
  ASN1_TYPE * parameter;
};

c_fwd struct X509_sig_st;

c_typedef struct X509_sig_st X509_SIG;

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

c_fwd struct PKCS12_MAC_DATA_st;

c_typedef struct PKCS12_MAC_DATA_st PKCS12_MAC_DATA;

c_fwd struct PKCS12_st;

c_typedef struct PKCS12_st PKCS12;

c_proto PKCS12 * PKCS12_init_ex(int mode, OSSL_LIB_CTX * ctx, const char * propq);

c_proto extern PKCS12 * PKCS12_new(void);

c_proto extern void PKCS12_free(PKCS12 * a);

c_proto void ossl_pkcs7_set0_libctx(PKCS7 * p7, OSSL_LIB_CTX * ctx);

c_proto int ossl_pkcs7_set1_propq(PKCS7 * p7, const char * propq);

c_struct PKCS12_MAC_DATA_st {
  X509_SIG * dinfo;
  ASN1_OCTET_STRING * salt;
  ASN1_INTEGER * iter;
};

c_struct PKCS12_st {
  ASN1_INTEGER * version;
  PKCS12_MAC_DATA * mac;
  PKCS7 * authsafes;
};

c_fn PKCS12 * PKCS12_init_ex(int mode, OSSL_LIB_CTX * ctx, const char * propq) {
  PKCS12 * pkcs12;
  if ((pkcs12 = PKCS12_new()) == ((void *)0)) {
    (ERR_new(), ERR_set_debug("crypto/pkcs12/p12_init.c", 25, __func__), ERR_set_error)((35), ((13 | (2 << 18L))), ((void *)0));
    return ((void *)0);
  }
  if (!ASN1_INTEGER_set(pkcs12->version, 3))
    goto err;
  pkcs12->authsafes->type = OBJ_nid2obj(mode);
  ossl_pkcs7_set0_libctx(pkcs12->authsafes, ctx);
  if (!ossl_pkcs7_set1_propq(pkcs12->authsafes, propq)) {
    (ERR_new(), ERR_set_debug("crypto/pkcs12/p12_init.c", 34, __func__), ERR_set_error)((35), ((33 | (2 << 18L))), ((void *)0));
    goto err;
  }
  switch (mode) {
  case 21:
    if ((pkcs12->authsafes->d.data = ASN1_OCTET_STRING_new()) == ((void *)0)) {
      (ERR_new(), ERR_set_debug("crypto/pkcs12/p12_init.c", 41, __func__), ERR_set_error)((35), ((13 | (2 << 18L))), ((void *)0));
      goto err;
    }
  break;
  default:
    (ERR_new(), ERR_set_debug("crypto/pkcs12/p12_init.c", 46, __func__), ERR_set_error)((35), (119), ((void *)0));
  goto err;
  }
  return pkcs12;
  err:
  PKCS12_free(pkcs12);
  return ((void *)0);
}

c_fn int PKCS12_check_version(const PKCS12 * p12) {
  if (p12 == ((void *)0))
    return 0;
  return ASN1_INTEGER_get(p12->version) == 3;
}

c_fn PKCS12 * PKCS12_init(int mode) {
  return PKCS12_init_ex(mode, ((void *)0), ((void *)0));
}

c_fn const PKCS7_CTX * ossl_pkcs12_get0_pkcs7ctx(const PKCS12 * p12) {
  if (p12 == ((void *)0) || p12->authsafes == ((void *)0))
    return ((void *)0);
  return &p12->authsafes->ctx;
}

c_tu_end sourceTU

end OpenSSL.CryptoPkcs12.P12Init
