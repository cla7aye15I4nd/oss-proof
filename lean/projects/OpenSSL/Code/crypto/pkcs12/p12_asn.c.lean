import C99.DSL

set_option maxRecDepth 2000000
set_option maxHeartbeats 0

namespace OpenSSL.CryptoPkcs12.P12Asn

open C99

c_tu_begin sourceTU "crypto/pkcs12/p12_asn.c"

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

c_fwd struct X509_algor_st;

c_typedef struct X509_algor_st X509_ALGOR;

c_fwd struct pkcs8_priv_key_info_st;

c_fwd struct ossl_lib_ctx_st;

c_typedef struct ossl_lib_ctx_st OSSL_LIB_CTX;

c_proto void CRYPTO_free(void * ptr, const char * file, int line);

c_fwd struct stack_st_X509_ALGOR;

c_fwd struct ASN1_TEMPLATE_st;

c_typedef struct ASN1_TEMPLATE_st ASN1_TEMPLATE;

c_fwd struct ASN1_VALUE_st;

c_typedef struct ASN1_VALUE_st ASN1_VALUE;

c_typedef_fn const ASN1_ITEM * ASN1_ITEM_EXP(void);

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

c_proto extern const ASN1_ITEM * ASN1_ANY_it(void);

c_proto extern const ASN1_ITEM * ASN1_OBJECT_it(void);

c_proto extern const ASN1_ITEM * ASN1_INTEGER_it(void);

c_proto extern const ASN1_ITEM * ASN1_OCTET_STRING_it(void);

c_proto extern const ASN1_ITEM * ASN1_IA5STRING_it(void);

c_proto ASN1_VALUE * ASN1_item_new(const ASN1_ITEM * it);

c_proto void ASN1_item_free(ASN1_VALUE * val, const ASN1_ITEM * it);

c_proto ASN1_VALUE * ASN1_item_d2i(ASN1_VALUE * * val, const unsigned char * * in, long len, const ASN1_ITEM * it);

c_proto int ASN1_item_i2d(const ASN1_VALUE * val, unsigned char * * out, const ASN1_ITEM * it);

c_struct ASN1_TEMPLATE_st {
  unsigned long flags;
  long tag;
  unsigned long offset;
  const char * field_name;
  ASN1_ITEM_EXP * item;
};

c_fwd struct ASN1_ADB_TABLE_st;

c_typedef struct ASN1_ADB_TABLE_st ASN1_ADB_TABLE;

c_fwd struct ASN1_ADB_st;

c_typedef struct ASN1_ADB_st ASN1_ADB;

c_struct ASN1_ADB_st {
  unsigned long flags;
  unsigned long offset;
  int (*adb_cb)(long *);
  const ASN1_ADB_TABLE * tbl;
  long tblcount;
  const ASN1_TEMPLATE * default_tt;
  const ASN1_TEMPLATE * null_tt;
};

c_struct ASN1_ADB_TABLE_st {
  long value;
  const ASN1_TEMPLATE tt;
};

c_struct ASN1_ITEM_st {
  char itype;
  long utype;
  const ASN1_TEMPLATE * templates;
  long tcount;
  const void * funcs;
  long size;
  const char * sname;
};

c_fwd struct stack_st_X509;

c_fwd struct stack_st_X509_CRL;

c_struct X509_algor_st {
  ASN1_OBJECT * algorithm;
  ASN1_TYPE * parameter;
};

c_fwd struct X509_sig_st;

c_typedef struct X509_sig_st X509_SIG;

c_fwd struct stack_st_X509_ATTRIBUTE;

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

c_proto extern const ASN1_ITEM * PKCS7_it(void);

c_proto extern const ASN1_ITEM * X509_SIG_it(void);

c_proto extern const ASN1_ITEM * X509_ATTRIBUTE_it(void);

c_proto extern const ASN1_ITEM * PKCS8_PRIV_KEY_INFO_it(void);

c_fwd struct PKCS12_MAC_DATA_st;

c_typedef struct PKCS12_MAC_DATA_st PKCS12_MAC_DATA;

c_fwd struct PKCS12_st;

c_typedef struct PKCS12_st PKCS12;

c_fwd struct PKCS12_SAFEBAG_st;

c_typedef struct PKCS12_SAFEBAG_st PKCS12_SAFEBAG;

c_fwd struct stack_st_PKCS12_SAFEBAG;

c_fwd struct pkcs12_bag_st;

c_typedef struct pkcs12_bag_st PKCS12_BAGS;

c_proto extern const ASN1_ITEM * PKCS12_it(void);

c_proto extern const ASN1_ITEM * PKCS12_MAC_DATA_it(void);

c_proto extern const ASN1_ITEM * PKCS12_SAFEBAG_it(void);

c_proto extern const ASN1_ITEM * PKCS12_BAGS_it(void);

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

c_struct PKCS12_SAFEBAG_st {
  ASN1_OBJECT * type;
  union {
    struct pkcs12_bag_st * bag;
    struct pkcs8_priv_key_info_st * keybag;
    X509_SIG * shkeybag;
    struct stack_st_PKCS12_SAFEBAG * safes;
    ASN1_TYPE * other;
  } value;
  struct stack_st_X509_ATTRIBUTE * attrib;
};

c_struct pkcs12_bag_st {
  ASN1_OBJECT * type;
  union {
    ASN1_OCTET_STRING * x509cert;
    ASN1_OCTET_STRING * x509crl;
    ASN1_OCTET_STRING * octet;
    ASN1_IA5STRING * sdsicert;
    ASN1_TYPE * other;
  } value;
};

c_global static const ASN1_TEMPLATE PKCS12_seq_tt[3] = { { (0), (0), __builtin_offsetof(PKCS12, version), "version", (ASN1_INTEGER_it) }, { (0), (0), __builtin_offsetof(PKCS12, authsafes), "authsafes", (PKCS7_it) }, { ((1)), (0), __builtin_offsetof(PKCS12, mac), "mac", (PKCS12_MAC_DATA_it) } };

c_fn const ASN1_ITEM * PKCS12_it(void) {
  static const ASN1_ITEM local_it = { 1, 16, PKCS12_seq_tt, (sizeof((PKCS12_seq_tt))) / (sizeof(ASN1_TEMPLATE)), ((void *)0), (sizeof(PKCS12)), "PKCS12" };
  return &local_it;
}

c_fn PKCS12 * d2i_PKCS12(PKCS12 * * a, const unsigned char * * in, long len) {
  return (PKCS12 *)ASN1_item_d2i((ASN1_VALUE * *)a, in, len, (PKCS12_it()));
}

c_fn int i2d_PKCS12(const PKCS12 * a, unsigned char * * out) {
  return ASN1_item_i2d((const ASN1_VALUE *)a, out, (PKCS12_it()));
}

c_fn PKCS12 * PKCS12_new(void) {
  return (PKCS12 *)ASN1_item_new((PKCS12_it()));
}

c_fn void PKCS12_free(PKCS12 * p12) {
  if (p12 != ((void *)0) && p12->authsafes != ((void *)0)) {
    CRYPTO_free(p12->authsafes->ctx.propq, "crypto/pkcs12/p12_asn.c", 35);
    p12->authsafes->ctx.propq = ((void *)0);
  }
  ASN1_item_free((ASN1_VALUE *)p12, (PKCS12_it()));
}

c_global static const ASN1_TEMPLATE PKCS12_MAC_DATA_seq_tt[3] = { { (0), (0), __builtin_offsetof(PKCS12_MAC_DATA, dinfo), "dinfo", (X509_SIG_it) }, { (0), (0), __builtin_offsetof(PKCS12_MAC_DATA, salt), "salt", (ASN1_OCTET_STRING_it) }, { ((1)), (0), __builtin_offsetof(PKCS12_MAC_DATA, iter), "iter", (ASN1_INTEGER_it) } };

c_fn const ASN1_ITEM * PKCS12_MAC_DATA_it(void) {
  static const ASN1_ITEM local_it = { 1, 16, PKCS12_MAC_DATA_seq_tt, (sizeof((PKCS12_MAC_DATA_seq_tt))) / (sizeof(ASN1_TEMPLATE)), ((void *)0), (sizeof(PKCS12_MAC_DATA)), "PKCS12_MAC_DATA" };
  return &local_it;
}

c_fn PKCS12_MAC_DATA * d2i_PKCS12_MAC_DATA(PKCS12_MAC_DATA * * a, const unsigned char * * in, long len) {
  return (PKCS12_MAC_DATA *)ASN1_item_d2i((ASN1_VALUE * *)a, in, len, (PKCS12_MAC_DATA_it()));
}

c_fn int i2d_PKCS12_MAC_DATA(const PKCS12_MAC_DATA * a, unsigned char * * out) {
  return ASN1_item_i2d((const ASN1_VALUE *)a, out, (PKCS12_MAC_DATA_it()));
}

c_fn PKCS12_MAC_DATA * PKCS12_MAC_DATA_new(void) {
  return (PKCS12_MAC_DATA *)ASN1_item_new((PKCS12_MAC_DATA_it()));
}

c_fn void PKCS12_MAC_DATA_free(PKCS12_MAC_DATA * a) {
  ASN1_item_free((ASN1_VALUE *)a, (PKCS12_MAC_DATA_it()));
}

c_global static const ASN1_TEMPLATE bag_default_tt = { (((2 << 3) | (2 << 6)) | (0)), (0), __builtin_offsetof(PKCS12_BAGS, value.other), "value.other", (ASN1_ANY_it) };

c_global static const ASN1_ADB_TABLE PKCS12_BAGS_adbtbl[3] = { { 158, { (((2 << 3) | (2 << 6)) | (0)), (0), __builtin_offsetof(PKCS12_BAGS, value.x509cert), "value.x509cert", (ASN1_OCTET_STRING_it) } }, { 160, { (((2 << 3) | (2 << 6)) | (0)), (0), __builtin_offsetof(PKCS12_BAGS, value.x509crl), "value.x509crl", (ASN1_OCTET_STRING_it) } }, { 159, { (((2 << 3) | (2 << 6)) | (0)), (0), __builtin_offsetof(PKCS12_BAGS, value.sdsicert), "value.sdsicert", (ASN1_IA5STRING_it) } } };

c_fn static const ASN1_ITEM * PKCS12_BAGS_adb(void) {
  static const ASN1_ADB internal_adb = { 0, __builtin_offsetof(PKCS12_BAGS, type), 0, PKCS12_BAGS_adbtbl, (sizeof((PKCS12_BAGS_adbtbl))) / (sizeof(ASN1_ADB_TABLE)), &bag_default_tt, ((void *)0) };
  return (const ASN1_ITEM *)&internal_adb;
}

c_proto void dummy_function(void);

c_global static const ASN1_TEMPLATE PKCS12_BAGS_seq_tt[2] = { { (0), (0), __builtin_offsetof(PKCS12_BAGS, type), "type", (ASN1_OBJECT_it) }, { (1 << 8), -1, 0, "PKCS12_BAGS", PKCS12_BAGS_adb } };

c_fn const ASN1_ITEM * PKCS12_BAGS_it(void) {
  static const ASN1_ITEM local_it = { 1, 16, PKCS12_BAGS_seq_tt, (sizeof((PKCS12_BAGS_seq_tt))) / (sizeof(ASN1_TEMPLATE)), ((void *)0), (sizeof(PKCS12_BAGS)), "PKCS12_BAGS" };
  return &local_it;
}

c_fn PKCS12_BAGS * d2i_PKCS12_BAGS(PKCS12_BAGS * * a, const unsigned char * * in, long len) {
  return (PKCS12_BAGS *)ASN1_item_d2i((ASN1_VALUE * *)a, in, len, (PKCS12_BAGS_it()));
}

c_fn int i2d_PKCS12_BAGS(const PKCS12_BAGS * a, unsigned char * * out) {
  return ASN1_item_i2d((const ASN1_VALUE *)a, out, (PKCS12_BAGS_it()));
}

c_fn PKCS12_BAGS * PKCS12_BAGS_new(void) {
  return (PKCS12_BAGS *)ASN1_item_new((PKCS12_BAGS_it()));
}

c_fn void PKCS12_BAGS_free(PKCS12_BAGS * a) {
  ASN1_item_free((ASN1_VALUE *)a, (PKCS12_BAGS_it()));
}

c_global static const ASN1_TEMPLATE safebag_default_tt = { (((2 << 3) | (2 << 6)) | (0)), (0), __builtin_offsetof(PKCS12_SAFEBAG, value.other), "value.other", (ASN1_ANY_it) };

c_global static const ASN1_ADB_TABLE PKCS12_SAFEBAG_adbtbl[6] = { { 150, { (((2 << 3) | (2 << 6)) | (0)), (0), __builtin_offsetof(PKCS12_SAFEBAG, value.keybag), "value.keybag", (PKCS8_PRIV_KEY_INFO_it) } }, { 151, { (((2 << 3) | (2 << 6)) | (0)), (0), __builtin_offsetof(PKCS12_SAFEBAG, value.shkeybag), "value.shkeybag", (X509_SIG_it) } }, { 155, { (((2 << 3) | (2 << 6)) | ((2 << 1))), (0), __builtin_offsetof(PKCS12_SAFEBAG, value.safes), "value.safes", (PKCS12_SAFEBAG_it) } }, { 152, { (((2 << 3) | (2 << 6)) | (0)), (0), __builtin_offsetof(PKCS12_SAFEBAG, value.bag), "value.bag", (PKCS12_BAGS_it) } }, { 153, { (((2 << 3) | (2 << 6)) | (0)), (0), __builtin_offsetof(PKCS12_SAFEBAG, value.bag), "value.bag", (PKCS12_BAGS_it) } }, { 154, { (((2 << 3) | (2 << 6)) | (0)), (0), __builtin_offsetof(PKCS12_SAFEBAG, value.bag), "value.bag", (PKCS12_BAGS_it) } } };

c_fn static const ASN1_ITEM * PKCS12_SAFEBAG_adb(void) {
  static const ASN1_ADB internal_adb = { 0, __builtin_offsetof(PKCS12_SAFEBAG, type), 0, PKCS12_SAFEBAG_adbtbl, (sizeof((PKCS12_SAFEBAG_adbtbl))) / (sizeof(ASN1_ADB_TABLE)), &safebag_default_tt, ((void *)0) };
  return (const ASN1_ITEM *)&internal_adb;
}

c_global static const ASN1_TEMPLATE PKCS12_SAFEBAG_seq_tt[3] = { { (0), (0), __builtin_offsetof(PKCS12_SAFEBAG, type), "type", (ASN1_OBJECT_it) }, { (1 << 8), -1, 0, "PKCS12_SAFEBAG", PKCS12_SAFEBAG_adb }, { ((1 << 1) | (1)), (0), __builtin_offsetof(PKCS12_SAFEBAG, attrib), "attrib", (X509_ATTRIBUTE_it) } };

c_fn const ASN1_ITEM * PKCS12_SAFEBAG_it(void) {
  static const ASN1_ITEM local_it = { 1, 16, PKCS12_SAFEBAG_seq_tt, (sizeof((PKCS12_SAFEBAG_seq_tt))) / (sizeof(ASN1_TEMPLATE)), ((void *)0), (sizeof(PKCS12_SAFEBAG)), "PKCS12_SAFEBAG" };
  return &local_it;
}

c_fn PKCS12_SAFEBAG * d2i_PKCS12_SAFEBAG(PKCS12_SAFEBAG * * a, const unsigned char * * in, long len) {
  return (PKCS12_SAFEBAG *)ASN1_item_d2i((ASN1_VALUE * *)a, in, len, (PKCS12_SAFEBAG_it()));
}

c_fn int i2d_PKCS12_SAFEBAG(const PKCS12_SAFEBAG * a, unsigned char * * out) {
  return ASN1_item_i2d((const ASN1_VALUE *)a, out, (PKCS12_SAFEBAG_it()));
}

c_fn PKCS12_SAFEBAG * PKCS12_SAFEBAG_new(void) {
  return (PKCS12_SAFEBAG *)ASN1_item_new((PKCS12_SAFEBAG_it()));
}

c_fn void PKCS12_SAFEBAG_free(PKCS12_SAFEBAG * a) {
  ASN1_item_free((ASN1_VALUE *)a, (PKCS12_SAFEBAG_it()));
}

c_global static const ASN1_TEMPLATE PKCS12_SAFEBAGS_item_tt = { ((2 << 1)), (0), 0, "PKCS12_SAFEBAGS", (PKCS12_SAFEBAG_it) };

c_fn const ASN1_ITEM * PKCS12_SAFEBAGS_it(void) {
  static const ASN1_ITEM local_it = { 0, -1, &PKCS12_SAFEBAGS_item_tt, 0, ((void *)0), 0, "PKCS12_SAFEBAGS" };
  return &local_it;
}

c_global static const ASN1_TEMPLATE PKCS12_AUTHSAFES_item_tt = { ((2 << 1)), (0), 0, "PKCS12_AUTHSAFES", (PKCS7_it) };

c_fn const ASN1_ITEM * PKCS12_AUTHSAFES_it(void) {
  static const ASN1_ITEM local_it = { 0, -1, &PKCS12_AUTHSAFES_item_tt, 0, ((void *)0), 0, "PKCS12_AUTHSAFES" };
  return &local_it;
}

c_tu_end sourceTU

end OpenSSL.CryptoPkcs12.P12Asn
