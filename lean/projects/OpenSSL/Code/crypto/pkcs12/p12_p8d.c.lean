import C99.DSL

set_option maxRecDepth 2000000
set_option maxHeartbeats 0

namespace OpenSSL.CryptoPkcs12.P12P8d

open C99

c_tu_begin sourceTU "crypto/pkcs12/p12_p8d.c"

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

c_fwd struct X509_algor_st;

c_typedef struct X509_algor_st X509_ALGOR;

c_fwd struct pkcs8_priv_key_info_st;

c_typedef struct pkcs8_priv_key_info_st PKCS8_PRIV_KEY_INFO;

c_fwd struct ossl_lib_ctx_st;

c_typedef struct ossl_lib_ctx_st OSSL_LIB_CTX;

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

c_struct X509_algor_st {
  ASN1_OBJECT * algorithm;
  ASN1_TYPE * parameter;
};

c_fwd struct X509_sig_st;

c_typedef struct X509_sig_st X509_SIG;

c_proto void X509_SIG_get0(const X509_SIG * sig, const X509_ALGOR * * palg, const ASN1_OCTET_STRING * * pdigest);

c_proto extern const ASN1_ITEM * PKCS8_PRIV_KEY_INFO_it(void);

c_proto PKCS8_PRIV_KEY_INFO * PKCS8_decrypt_ex(const X509_SIG * p8, const char * pass, int passlen, OSSL_LIB_CTX * ctx, const char * propq);

c_proto void * PKCS12_item_decrypt_d2i_ex(const X509_ALGOR * algor, const ASN1_ITEM * it, const char * pass, int passlen, const ASN1_OCTET_STRING * oct, int zbuf, OSSL_LIB_CTX * libctx, const char * propq);

c_fn PKCS8_PRIV_KEY_INFO * PKCS8_decrypt_ex(const X509_SIG * p8, const char * pass, int passlen, OSSL_LIB_CTX * ctx, const char * propq) {
  const X509_ALGOR * dalg;
  const ASN1_OCTET_STRING * doct;
  X509_SIG_get0(p8, &dalg, &doct);
  return PKCS12_item_decrypt_d2i_ex(dalg, (PKCS8_PRIV_KEY_INFO_it()), pass, passlen, doct, 1, ctx, propq);
}

c_fn PKCS8_PRIV_KEY_INFO * PKCS8_decrypt(const X509_SIG * p8, const char * pass, int passlen) {
  return PKCS8_decrypt_ex(p8, pass, passlen, ((void *)0), ((void *)0));
}

c_tu_end sourceTU

end OpenSSL.CryptoPkcs12.P12P8d
