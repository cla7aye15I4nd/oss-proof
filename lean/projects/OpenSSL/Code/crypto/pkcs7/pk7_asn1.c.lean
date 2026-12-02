import C99.DSL

set_option maxRecDepth 2000000
set_option maxHeartbeats 0

namespace OpenSSL.CryptoPkcs7.Pk7Asn1

open C99

c_tu_begin sourceTU "crypto/pkcs7/pk7_asn1.c"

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

c_fwd struct asn1_pctx_st;

c_typedef struct asn1_pctx_st ASN1_PCTX;

c_fwd struct bio_st;

c_typedef struct bio_st BIO;

c_fwd struct evp_cipher_st;

c_typedef struct evp_cipher_st EVP_CIPHER;

c_fwd struct evp_pkey_st;

c_typedef struct evp_pkey_st EVP_PKEY;

c_fwd struct x509_st;

c_typedef struct x509_st X509;

c_fwd struct X509_algor_st;

c_typedef struct X509_algor_st X509_ALGOR;

c_fwd struct X509_name_st;

c_typedef struct X509_name_st X509_NAME;

c_fwd struct ossl_lib_ctx_st;

c_typedef struct ossl_lib_ctx_st OSSL_LIB_CTX;

c_proto char * CRYPTO_strdup(const char * str, const char * file, int line);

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

c_proto extern const ASN1_ITEM * ASN1_OCTET_STRING_NDEF_it(void);

c_proto void * ASN1_item_dup(const ASN1_ITEM * it, const void * x);

c_proto ASN1_VALUE * ASN1_item_new(const ASN1_ITEM * it);

c_proto ASN1_VALUE * ASN1_item_new_ex(const ASN1_ITEM * it, OSSL_LIB_CTX * libctx, const char * propq);

c_proto void ASN1_item_free(ASN1_VALUE * val, const ASN1_ITEM * it);

c_proto ASN1_VALUE * ASN1_item_d2i_ex(ASN1_VALUE * * val, const unsigned char * * in, long len, const ASN1_ITEM * it, OSSL_LIB_CTX * libctx, const char * propq);

c_proto ASN1_VALUE * ASN1_item_d2i(ASN1_VALUE * * val, const unsigned char * * in, long len, const ASN1_ITEM * it);

c_proto int ASN1_item_i2d(const ASN1_VALUE * val, unsigned char * * out, const ASN1_ITEM * it);

c_proto int ASN1_item_ndef_i2d(const ASN1_VALUE * val, unsigned char * * out, const ASN1_ITEM * it);

c_proto int ASN1_item_print(BIO * out, const ASN1_VALUE * ifld, int indent, const ASN1_ITEM * it, const ASN1_PCTX * pctx);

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

c_typedef_fn int ASN1_aux_cb(int, ASN1_VALUE * *, const ASN1_ITEM *, void *);

c_typedef_fn int ASN1_aux_const_cb(int, const ASN1_VALUE * *, const ASN1_ITEM *, void *);

c_struct ASN1_AUX_st {
  void * app_data;
  int flags;
  int ref_offset;
  int ref_lock;
  ASN1_aux_cb * asn1_cb;
  int enc_offset;
  ASN1_aux_const_cb * asn1_const_cb;
};

c_typedef struct ASN1_AUX_st ASN1_AUX;

c_struct ASN1_STREAM_ARG_st {
  BIO * out;
  BIO * ndef_bio;
  unsigned char * * boundary;
};

c_typedef struct ASN1_STREAM_ARG_st ASN1_STREAM_ARG;

c_struct PKCS7_CTX_st {
  OSSL_LIB_CTX * libctx;
  char * propq;
};

c_typedef struct PKCS7_CTX_st PKCS7_CTX;

c_struct pkcs7_issuer_and_serial_st {
  X509_NAME * issuer;
  ASN1_INTEGER * serial;
};

c_typedef struct pkcs7_issuer_and_serial_st PKCS7_ISSUER_AND_SERIAL;

c_fwd struct stack_st_X509_ATTRIBUTE;

c_struct pkcs7_signer_info_st {
  ASN1_INTEGER * version;
  PKCS7_ISSUER_AND_SERIAL * issuer_and_serial;
  X509_ALGOR * digest_alg;
  struct stack_st_X509_ATTRIBUTE * auth_attr;
  X509_ALGOR * digest_enc_alg;
  ASN1_OCTET_STRING * enc_digest;
  struct stack_st_X509_ATTRIBUTE * unauth_attr;
  EVP_PKEY * pkey;
  const PKCS7_CTX * ctx;
};

c_typedef struct pkcs7_signer_info_st PKCS7_SIGNER_INFO;

c_fwd struct stack_st_PKCS7_SIGNER_INFO;

c_struct pkcs7_recip_info_st {
  ASN1_INTEGER * version;
  PKCS7_ISSUER_AND_SERIAL * issuer_and_serial;
  X509_ALGOR * key_enc_algor;
  ASN1_OCTET_STRING * enc_key;
  X509 * cert;
  const PKCS7_CTX * ctx;
};

c_typedef struct pkcs7_recip_info_st PKCS7_RECIP_INFO;

c_fwd struct stack_st_PKCS7_RECIP_INFO;

c_fwd struct pkcs7_st;

c_fwd struct stack_st_X509;

c_fwd struct stack_st_X509_CRL;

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

c_proto extern const ASN1_ITEM * PKCS7_ISSUER_AND_SERIAL_it(void);

c_proto extern const ASN1_ITEM * PKCS7_SIGNER_INFO_it(void);

c_proto extern const ASN1_ITEM * PKCS7_RECIP_INFO_it(void);

c_proto extern const ASN1_ITEM * PKCS7_SIGNED_it(void);

c_proto extern const ASN1_ITEM * PKCS7_ENC_CONTENT_it(void);

c_proto extern const ASN1_ITEM * PKCS7_ENVELOPE_it(void);

c_proto extern const ASN1_ITEM * PKCS7_SIGN_ENVELOPE_it(void);

c_proto extern const ASN1_ITEM * PKCS7_DIGEST_it(void);

c_proto extern const ASN1_ITEM * PKCS7_ENCRYPT_it(void);

c_proto extern void PKCS7_free(PKCS7 * a);

c_proto extern const ASN1_ITEM * PKCS7_it(void);

c_proto BIO * PKCS7_dataInit(PKCS7 * p7, BIO * bio);

c_proto int PKCS7_dataFinal(PKCS7 * p7, BIO * bio);

c_proto void EVP_PKEY_free(EVP_PKEY * pkey);

c_fwd struct stack_st_X509;

c_fwd struct stack_st_X509_CRL;

c_struct X509_algor_st {
  ASN1_OBJECT * algorithm;
  ASN1_TYPE * parameter;
};

c_fwd struct stack_st_X509_ATTRIBUTE;

c_proto extern const ASN1_ITEM * X509_ALGOR_it(void);

c_proto extern const ASN1_ITEM * X509_ATTRIBUTE_it(void);

c_proto extern const ASN1_ITEM * X509_NAME_it(void);

c_proto extern void X509_free(X509 * a);

c_proto extern const ASN1_ITEM * X509_it(void);

c_proto extern const ASN1_ITEM * X509_CRL_it(void);

c_proto void ossl_pkcs7_SignerInfos_set_ctx(PKCS7 * p7);

c_proto ASN1_OCTET_STRING * ossl_pkcs7_get0_stream_content(PKCS7 * p7);

c_proto int ossl_pkcs7_stream(PKCS7 * p7);

c_global static const ASN1_TEMPLATE p7default_tt = { (((2 << 3) | (2 << 6)) | ((1))), (0), __builtin_offsetof(PKCS7, d.other), "d.other", (ASN1_ANY_it) };

c_global static const ASN1_ADB_TABLE PKCS7_adbtbl[6] = { { 21, { (((2 << 3) | (2 << 6)) | ((1) | (1 << 11))), (0), __builtin_offsetof(PKCS7, d.data), "d.data", (ASN1_OCTET_STRING_NDEF_it) } }, { 22, { (((2 << 3) | (2 << 6)) | ((1) | (1 << 11))), (0), __builtin_offsetof(PKCS7, d.sign), "d.sign", (PKCS7_SIGNED_it) } }, { 23, { (((2 << 3) | (2 << 6)) | ((1) | (1 << 11))), (0), __builtin_offsetof(PKCS7, d.enveloped), "d.enveloped", (PKCS7_ENVELOPE_it) } }, { 24, { (((2 << 3) | (2 << 6)) | ((1) | (1 << 11))), (0), __builtin_offsetof(PKCS7, d.signed_and_enveloped), "d.signed_and_enveloped", (PKCS7_SIGN_ENVELOPE_it) } }, { 25, { (((2 << 3) | (2 << 6)) | ((1) | (1 << 11))), (0), __builtin_offsetof(PKCS7, d.digest), "d.digest", (PKCS7_DIGEST_it) } }, { 26, { (((2 << 3) | (2 << 6)) | ((1) | (1 << 11))), (0), __builtin_offsetof(PKCS7, d.encrypted), "d.encrypted", (PKCS7_ENCRYPT_it) } } };

c_fn static const ASN1_ITEM * PKCS7_adb(void) {
  static const ASN1_ADB internal_adb = { 0, __builtin_offsetof(PKCS7, type), 0, PKCS7_adbtbl, (sizeof((PKCS7_adbtbl))) / (sizeof(ASN1_ADB_TABLE)), &p7default_tt, ((void *)0) };
  return (const ASN1_ITEM *)&internal_adb;
}

c_proto void dummy_function(void);

c_fn static int pk7_cb(int operation, ASN1_VALUE * * pval, const ASN1_ITEM * it, void * exarg) {
  ASN1_STREAM_ARG * sarg = exarg;
  PKCS7 * * pp7 = (PKCS7 * *)pval;
  switch (operation) {
  case 10:
    if (ossl_pkcs7_stream(*pp7) <= 0)
      return 0;
  case 12:
    sarg->ndef_bio = PKCS7_dataInit(*pp7, sarg->out);
  if (!sarg->ndef_bio)
    return 0;
  break;
  case 11:
  case 13:
    if (PKCS7_dataFinal(*pp7, sarg->ndef_bio) <= 0)
      return 0;
  break;
  case 18:
    {
      ASN1_STRING * * content = exarg;
      *content = ossl_pkcs7_get0_stream_content(*pp7);
    }
  break;
  }
  return 1;
}

c_global static const ASN1_AUX PKCS7_aux = { ((void *)0), 0, 0, 0, pk7_cb, 0, ((void *)0) };

c_global static const ASN1_TEMPLATE PKCS7_seq_tt[2] = { { (0), (0), __builtin_offsetof(PKCS7, type), "type", (ASN1_OBJECT_it) }, { (1 << 8), -1, 0, "PKCS7", PKCS7_adb } };

c_fn const ASN1_ITEM * PKCS7_it(void) {
  static const ASN1_ITEM local_it = { 6, 16, PKCS7_seq_tt, (sizeof((PKCS7_seq_tt))) / (sizeof(ASN1_TEMPLATE)), &PKCS7_aux, (sizeof(PKCS7)), "PKCS7" };
  return &local_it;
}

c_fn PKCS7 * d2i_PKCS7(PKCS7 * * a, const unsigned char * * in, long len) {
  PKCS7 * ret;
  OSSL_LIB_CTX * libctx = ((void *)0);
  const char * propq = ((void *)0);
  if (a != ((void *)0) && *a != ((void *)0)) {
    libctx = (*a)->ctx.libctx;
    propq = (*a)->ctx.propq;
  }
  ret = (PKCS7 *)ASN1_item_d2i_ex((ASN1_VALUE * *)a, in, len, (PKCS7_it()), libctx, propq);
  if (ret != ((void *)0))
    ossl_pkcs7_SignerInfos_set_ctx(ret);
  return ret;
}

c_fn int i2d_PKCS7(const PKCS7 * a, unsigned char * * out) {
  return ASN1_item_i2d((const ASN1_VALUE *)a, out, (PKCS7_it()));
}

c_fn PKCS7 * PKCS7_new(void) {
  return (PKCS7 *)ASN1_item_new((PKCS7_it()));
}

c_fn PKCS7 * PKCS7_new_ex(OSSL_LIB_CTX * libctx, const char * propq) {
  PKCS7 * pkcs7 = (PKCS7 *)ASN1_item_new_ex((PKCS7_it()), libctx, propq);
  if (pkcs7 != ((void *)0)) {
    pkcs7->ctx.libctx = libctx;
    pkcs7->ctx.propq = ((void *)0);
    if (propq != ((void *)0)) {
      pkcs7->ctx.propq = CRYPTO_strdup(propq, "crypto/pkcs7/pk7_asn1.c", 108);
      if (pkcs7->ctx.propq == ((void *)0)) {
        PKCS7_free(pkcs7);
        pkcs7 = ((void *)0);
      }
    }
  }
  return pkcs7;
}

c_fn void PKCS7_free(PKCS7 * p7) {
  if (p7 != ((void *)0)) {
    CRYPTO_free(p7->ctx.propq, "crypto/pkcs7/pk7_asn1.c", 121);
    ASN1_item_free((ASN1_VALUE *)p7, (PKCS7_it()));
  }
}

c_fn int i2d_PKCS7_NDEF(const PKCS7 * a, unsigned char * * out) {
  return ASN1_item_ndef_i2d((const ASN1_VALUE *)a, out, (PKCS7_it()));
}

c_fn PKCS7 * PKCS7_dup(const PKCS7 * x) {
  return ASN1_item_dup((PKCS7_it()), x);
}

c_global static const ASN1_TEMPLATE PKCS7_SIGNED_seq_tt[6] = { { (0), (0), __builtin_offsetof(PKCS7_SIGNED, version), "version", (ASN1_INTEGER_it) }, { ((1 << 1)), (0), __builtin_offsetof(PKCS7_SIGNED, md_algs), "md_algs", (X509_ALGOR_it) }, { (0), (0), __builtin_offsetof(PKCS7_SIGNED, contents), "contents", (PKCS7_it) }, { (((1 << 3) | (2 << 6)) | ((2 << 1) | (1))), (0), __builtin_offsetof(PKCS7_SIGNED, cert), "cert", (X509_it) }, { (((1 << 3) | (2 << 6)) | ((1 << 1) | (1))), (1), __builtin_offsetof(PKCS7_SIGNED, crl), "crl", (X509_CRL_it) }, { ((1 << 1)), (0), __builtin_offsetof(PKCS7_SIGNED, signer_info), "signer_info", (PKCS7_SIGNER_INFO_it) } };

c_fn const ASN1_ITEM * PKCS7_SIGNED_it(void) {
  static const ASN1_ITEM local_it = { 6, 16, PKCS7_SIGNED_seq_tt, (sizeof((PKCS7_SIGNED_seq_tt))) / (sizeof(ASN1_TEMPLATE)), ((void *)0), (sizeof(PKCS7_SIGNED)), "PKCS7_SIGNED" };
  return &local_it;
}

c_fn PKCS7_SIGNED * d2i_PKCS7_SIGNED(PKCS7_SIGNED * * a, const unsigned char * * in, long len) {
  return (PKCS7_SIGNED *)ASN1_item_d2i((ASN1_VALUE * *)a, in, len, (PKCS7_SIGNED_it()));
}

c_fn int i2d_PKCS7_SIGNED(const PKCS7_SIGNED * a, unsigned char * * out) {
  return ASN1_item_i2d((const ASN1_VALUE *)a, out, (PKCS7_SIGNED_it()));
}

c_fn PKCS7_SIGNED * PKCS7_SIGNED_new(void) {
  return (PKCS7_SIGNED *)ASN1_item_new((PKCS7_SIGNED_it()));
}

c_fn void PKCS7_SIGNED_free(PKCS7_SIGNED * a) {
  ASN1_item_free((ASN1_VALUE *)a, (PKCS7_SIGNED_it()));
}

c_fn static int si_cb(int operation, ASN1_VALUE * * pval, const ASN1_ITEM * it, void * exarg) {
  if (operation == 3) {
    PKCS7_SIGNER_INFO * si = (PKCS7_SIGNER_INFO *)*pval;
    EVP_PKEY_free(si->pkey);
  }
  return 1;
}

c_global static const ASN1_AUX PKCS7_SIGNER_INFO_aux = { ((void *)0), 0, 0, 0, si_cb, 0, ((void *)0) };

c_global static const ASN1_TEMPLATE PKCS7_SIGNER_INFO_seq_tt[7] = { { (0), (0), __builtin_offsetof(PKCS7_SIGNER_INFO, version), "version", (ASN1_INTEGER_it) }, { (0), (0), __builtin_offsetof(PKCS7_SIGNER_INFO, issuer_and_serial), "issuer_and_serial", (PKCS7_ISSUER_AND_SERIAL_it) }, { (0), (0), __builtin_offsetof(PKCS7_SIGNER_INFO, digest_alg), "digest_alg", (X509_ALGOR_it) }, { (((1 << 3) | (2 << 6)) | ((2 << 1) | (1))), (0), __builtin_offsetof(PKCS7_SIGNER_INFO, auth_attr), "auth_attr", (X509_ATTRIBUTE_it) }, { (0), (0), __builtin_offsetof(PKCS7_SIGNER_INFO, digest_enc_alg), "digest_enc_alg", (X509_ALGOR_it) }, { (0), (0), __builtin_offsetof(PKCS7_SIGNER_INFO, enc_digest), "enc_digest", (ASN1_OCTET_STRING_it) }, { (((1 << 3) | (2 << 6)) | ((1 << 1) | (1))), (1), __builtin_offsetof(PKCS7_SIGNER_INFO, unauth_attr), "unauth_attr", (X509_ATTRIBUTE_it) } };

c_fn const ASN1_ITEM * PKCS7_SIGNER_INFO_it(void) {
  static const ASN1_ITEM local_it = { 1, 16, PKCS7_SIGNER_INFO_seq_tt, (sizeof((PKCS7_SIGNER_INFO_seq_tt))) / (sizeof(ASN1_TEMPLATE)), &PKCS7_SIGNER_INFO_aux, (sizeof(PKCS7_SIGNER_INFO)), "PKCS7_SIGNER_INFO" };
  return &local_it;
}

c_fn PKCS7_SIGNER_INFO * d2i_PKCS7_SIGNER_INFO(PKCS7_SIGNER_INFO * * a, const unsigned char * * in, long len) {
  return (PKCS7_SIGNER_INFO *)ASN1_item_d2i((ASN1_VALUE * *)a, in, len, (PKCS7_SIGNER_INFO_it()));
}

c_fn int i2d_PKCS7_SIGNER_INFO(const PKCS7_SIGNER_INFO * a, unsigned char * * out) {
  return ASN1_item_i2d((const ASN1_VALUE *)a, out, (PKCS7_SIGNER_INFO_it()));
}

c_fn PKCS7_SIGNER_INFO * PKCS7_SIGNER_INFO_new(void) {
  return (PKCS7_SIGNER_INFO *)ASN1_item_new((PKCS7_SIGNER_INFO_it()));
}

c_fn void PKCS7_SIGNER_INFO_free(PKCS7_SIGNER_INFO * a) {
  ASN1_item_free((ASN1_VALUE *)a, (PKCS7_SIGNER_INFO_it()));
}

c_global static const ASN1_TEMPLATE PKCS7_ISSUER_AND_SERIAL_seq_tt[2] = { { (0), (0), __builtin_offsetof(PKCS7_ISSUER_AND_SERIAL, issuer), "issuer", (X509_NAME_it) }, { (0), (0), __builtin_offsetof(PKCS7_ISSUER_AND_SERIAL, serial), "serial", (ASN1_INTEGER_it) } };

c_fn const ASN1_ITEM * PKCS7_ISSUER_AND_SERIAL_it(void) {
  static const ASN1_ITEM local_it = { 1, 16, PKCS7_ISSUER_AND_SERIAL_seq_tt, (sizeof((PKCS7_ISSUER_AND_SERIAL_seq_tt))) / (sizeof(ASN1_TEMPLATE)), ((void *)0), (sizeof(PKCS7_ISSUER_AND_SERIAL)), "PKCS7_ISSUER_AND_SERIAL" };
  return &local_it;
}

c_fn PKCS7_ISSUER_AND_SERIAL * d2i_PKCS7_ISSUER_AND_SERIAL(PKCS7_ISSUER_AND_SERIAL * * a, const unsigned char * * in, long len) {
  return (PKCS7_ISSUER_AND_SERIAL *)ASN1_item_d2i((ASN1_VALUE * *)a, in, len, (PKCS7_ISSUER_AND_SERIAL_it()));
}

c_fn int i2d_PKCS7_ISSUER_AND_SERIAL(const PKCS7_ISSUER_AND_SERIAL * a, unsigned char * * out) {
  return ASN1_item_i2d((const ASN1_VALUE *)a, out, (PKCS7_ISSUER_AND_SERIAL_it()));
}

c_fn PKCS7_ISSUER_AND_SERIAL * PKCS7_ISSUER_AND_SERIAL_new(void) {
  return (PKCS7_ISSUER_AND_SERIAL *)ASN1_item_new((PKCS7_ISSUER_AND_SERIAL_it()));
}

c_fn void PKCS7_ISSUER_AND_SERIAL_free(PKCS7_ISSUER_AND_SERIAL * a) {
  ASN1_item_free((ASN1_VALUE *)a, (PKCS7_ISSUER_AND_SERIAL_it()));
}

c_global static const ASN1_TEMPLATE PKCS7_ENVELOPE_seq_tt[3] = { { (0), (0), __builtin_offsetof(PKCS7_ENVELOPE, version), "version", (ASN1_INTEGER_it) }, { ((1 << 1)), (0), __builtin_offsetof(PKCS7_ENVELOPE, recipientinfo), "recipientinfo", (PKCS7_RECIP_INFO_it) }, { (0), (0), __builtin_offsetof(PKCS7_ENVELOPE, enc_data), "enc_data", (PKCS7_ENC_CONTENT_it) } };

c_fn const ASN1_ITEM * PKCS7_ENVELOPE_it(void) {
  static const ASN1_ITEM local_it = { 6, 16, PKCS7_ENVELOPE_seq_tt, (sizeof((PKCS7_ENVELOPE_seq_tt))) / (sizeof(ASN1_TEMPLATE)), ((void *)0), (sizeof(PKCS7_ENVELOPE)), "PKCS7_ENVELOPE" };
  return &local_it;
}

c_fn PKCS7_ENVELOPE * d2i_PKCS7_ENVELOPE(PKCS7_ENVELOPE * * a, const unsigned char * * in, long len) {
  return (PKCS7_ENVELOPE *)ASN1_item_d2i((ASN1_VALUE * *)a, in, len, (PKCS7_ENVELOPE_it()));
}

c_fn int i2d_PKCS7_ENVELOPE(const PKCS7_ENVELOPE * a, unsigned char * * out) {
  return ASN1_item_i2d((const ASN1_VALUE *)a, out, (PKCS7_ENVELOPE_it()));
}

c_fn PKCS7_ENVELOPE * PKCS7_ENVELOPE_new(void) {
  return (PKCS7_ENVELOPE *)ASN1_item_new((PKCS7_ENVELOPE_it()));
}

c_fn void PKCS7_ENVELOPE_free(PKCS7_ENVELOPE * a) {
  ASN1_item_free((ASN1_VALUE *)a, (PKCS7_ENVELOPE_it()));
}

c_fn static int ri_cb(int operation, ASN1_VALUE * * pval, const ASN1_ITEM * it, void * exarg) {
  if (operation == 3) {
    PKCS7_RECIP_INFO * ri = (PKCS7_RECIP_INFO *)*pval;
    X509_free(ri->cert);
  }
  return 1;
}

c_global static const ASN1_AUX PKCS7_RECIP_INFO_aux = { ((void *)0), 0, 0, 0, ri_cb, 0, ((void *)0) };

c_global static const ASN1_TEMPLATE PKCS7_RECIP_INFO_seq_tt[4] = { { (0), (0), __builtin_offsetof(PKCS7_RECIP_INFO, version), "version", (ASN1_INTEGER_it) }, { (0), (0), __builtin_offsetof(PKCS7_RECIP_INFO, issuer_and_serial), "issuer_and_serial", (PKCS7_ISSUER_AND_SERIAL_it) }, { (0), (0), __builtin_offsetof(PKCS7_RECIP_INFO, key_enc_algor), "key_enc_algor", (X509_ALGOR_it) }, { (0), (0), __builtin_offsetof(PKCS7_RECIP_INFO, enc_key), "enc_key", (ASN1_OCTET_STRING_it) } };

c_fn const ASN1_ITEM * PKCS7_RECIP_INFO_it(void) {
  static const ASN1_ITEM local_it = { 1, 16, PKCS7_RECIP_INFO_seq_tt, (sizeof((PKCS7_RECIP_INFO_seq_tt))) / (sizeof(ASN1_TEMPLATE)), &PKCS7_RECIP_INFO_aux, (sizeof(PKCS7_RECIP_INFO)), "PKCS7_RECIP_INFO" };
  return &local_it;
}

c_fn PKCS7_RECIP_INFO * d2i_PKCS7_RECIP_INFO(PKCS7_RECIP_INFO * * a, const unsigned char * * in, long len) {
  return (PKCS7_RECIP_INFO *)ASN1_item_d2i((ASN1_VALUE * *)a, in, len, (PKCS7_RECIP_INFO_it()));
}

c_fn int i2d_PKCS7_RECIP_INFO(const PKCS7_RECIP_INFO * a, unsigned char * * out) {
  return ASN1_item_i2d((const ASN1_VALUE *)a, out, (PKCS7_RECIP_INFO_it()));
}

c_fn PKCS7_RECIP_INFO * PKCS7_RECIP_INFO_new(void) {
  return (PKCS7_RECIP_INFO *)ASN1_item_new((PKCS7_RECIP_INFO_it()));
}

c_fn void PKCS7_RECIP_INFO_free(PKCS7_RECIP_INFO * a) {
  ASN1_item_free((ASN1_VALUE *)a, (PKCS7_RECIP_INFO_it()));
}

c_global static const ASN1_TEMPLATE PKCS7_ENC_CONTENT_seq_tt[3] = { { (0), (0), __builtin_offsetof(PKCS7_ENC_CONTENT, content_type), "content_type", (ASN1_OBJECT_it) }, { (0), (0), __builtin_offsetof(PKCS7_ENC_CONTENT, algorithm), "algorithm", (X509_ALGOR_it) }, { (((1 << 3) | (2 << 6)) | ((1))), (0), __builtin_offsetof(PKCS7_ENC_CONTENT, enc_data), "enc_data", (ASN1_OCTET_STRING_NDEF_it) } };

c_fn const ASN1_ITEM * PKCS7_ENC_CONTENT_it(void) {
  static const ASN1_ITEM local_it = { 6, 16, PKCS7_ENC_CONTENT_seq_tt, (sizeof((PKCS7_ENC_CONTENT_seq_tt))) / (sizeof(ASN1_TEMPLATE)), ((void *)0), (sizeof(PKCS7_ENC_CONTENT)), "PKCS7_ENC_CONTENT" };
  return &local_it;
}

c_fn PKCS7_ENC_CONTENT * d2i_PKCS7_ENC_CONTENT(PKCS7_ENC_CONTENT * * a, const unsigned char * * in, long len) {
  return (PKCS7_ENC_CONTENT *)ASN1_item_d2i((ASN1_VALUE * *)a, in, len, (PKCS7_ENC_CONTENT_it()));
}

c_fn int i2d_PKCS7_ENC_CONTENT(const PKCS7_ENC_CONTENT * a, unsigned char * * out) {
  return ASN1_item_i2d((const ASN1_VALUE *)a, out, (PKCS7_ENC_CONTENT_it()));
}

c_fn PKCS7_ENC_CONTENT * PKCS7_ENC_CONTENT_new(void) {
  return (PKCS7_ENC_CONTENT *)ASN1_item_new((PKCS7_ENC_CONTENT_it()));
}

c_fn void PKCS7_ENC_CONTENT_free(PKCS7_ENC_CONTENT * a) {
  ASN1_item_free((ASN1_VALUE *)a, (PKCS7_ENC_CONTENT_it()));
}

c_global static const ASN1_TEMPLATE PKCS7_SIGN_ENVELOPE_seq_tt[7] = { { (0), (0), __builtin_offsetof(PKCS7_SIGN_ENVELOPE, version), "version", (ASN1_INTEGER_it) }, { ((1 << 1)), (0), __builtin_offsetof(PKCS7_SIGN_ENVELOPE, recipientinfo), "recipientinfo", (PKCS7_RECIP_INFO_it) }, { ((1 << 1)), (0), __builtin_offsetof(PKCS7_SIGN_ENVELOPE, md_algs), "md_algs", (X509_ALGOR_it) }, { (0), (0), __builtin_offsetof(PKCS7_SIGN_ENVELOPE, enc_data), "enc_data", (PKCS7_ENC_CONTENT_it) }, { (((1 << 3) | (2 << 6)) | ((1 << 1) | (1))), (0), __builtin_offsetof(PKCS7_SIGN_ENVELOPE, cert), "cert", (X509_it) }, { (((1 << 3) | (2 << 6)) | ((1 << 1) | (1))), (1), __builtin_offsetof(PKCS7_SIGN_ENVELOPE, crl), "crl", (X509_CRL_it) }, { ((1 << 1)), (0), __builtin_offsetof(PKCS7_SIGN_ENVELOPE, signer_info), "signer_info", (PKCS7_SIGNER_INFO_it) } };

c_fn const ASN1_ITEM * PKCS7_SIGN_ENVELOPE_it(void) {
  static const ASN1_ITEM local_it = { 6, 16, PKCS7_SIGN_ENVELOPE_seq_tt, (sizeof((PKCS7_SIGN_ENVELOPE_seq_tt))) / (sizeof(ASN1_TEMPLATE)), ((void *)0), (sizeof(PKCS7_SIGN_ENVELOPE)), "PKCS7_SIGN_ENVELOPE" };
  return &local_it;
}

c_fn PKCS7_SIGN_ENVELOPE * d2i_PKCS7_SIGN_ENVELOPE(PKCS7_SIGN_ENVELOPE * * a, const unsigned char * * in, long len) {
  return (PKCS7_SIGN_ENVELOPE *)ASN1_item_d2i((ASN1_VALUE * *)a, in, len, (PKCS7_SIGN_ENVELOPE_it()));
}

c_fn int i2d_PKCS7_SIGN_ENVELOPE(const PKCS7_SIGN_ENVELOPE * a, unsigned char * * out) {
  return ASN1_item_i2d((const ASN1_VALUE *)a, out, (PKCS7_SIGN_ENVELOPE_it()));
}

c_fn PKCS7_SIGN_ENVELOPE * PKCS7_SIGN_ENVELOPE_new(void) {
  return (PKCS7_SIGN_ENVELOPE *)ASN1_item_new((PKCS7_SIGN_ENVELOPE_it()));
}

c_fn void PKCS7_SIGN_ENVELOPE_free(PKCS7_SIGN_ENVELOPE * a) {
  ASN1_item_free((ASN1_VALUE *)a, (PKCS7_SIGN_ENVELOPE_it()));
}

c_global static const ASN1_TEMPLATE PKCS7_ENCRYPT_seq_tt[2] = { { (0), (0), __builtin_offsetof(PKCS7_ENCRYPT, version), "version", (ASN1_INTEGER_it) }, { (0), (0), __builtin_offsetof(PKCS7_ENCRYPT, enc_data), "enc_data", (PKCS7_ENC_CONTENT_it) } };

c_fn const ASN1_ITEM * PKCS7_ENCRYPT_it(void) {
  static const ASN1_ITEM local_it = { 6, 16, PKCS7_ENCRYPT_seq_tt, (sizeof((PKCS7_ENCRYPT_seq_tt))) / (sizeof(ASN1_TEMPLATE)), ((void *)0), (sizeof(PKCS7_ENCRYPT)), "PKCS7_ENCRYPT" };
  return &local_it;
}

c_fn PKCS7_ENCRYPT * d2i_PKCS7_ENCRYPT(PKCS7_ENCRYPT * * a, const unsigned char * * in, long len) {
  return (PKCS7_ENCRYPT *)ASN1_item_d2i((ASN1_VALUE * *)a, in, len, (PKCS7_ENCRYPT_it()));
}

c_fn int i2d_PKCS7_ENCRYPT(const PKCS7_ENCRYPT * a, unsigned char * * out) {
  return ASN1_item_i2d((const ASN1_VALUE *)a, out, (PKCS7_ENCRYPT_it()));
}

c_fn PKCS7_ENCRYPT * PKCS7_ENCRYPT_new(void) {
  return (PKCS7_ENCRYPT *)ASN1_item_new((PKCS7_ENCRYPT_it()));
}

c_fn void PKCS7_ENCRYPT_free(PKCS7_ENCRYPT * a) {
  ASN1_item_free((ASN1_VALUE *)a, (PKCS7_ENCRYPT_it()));
}

c_global static const ASN1_TEMPLATE PKCS7_DIGEST_seq_tt[4] = { { (0), (0), __builtin_offsetof(PKCS7_DIGEST, version), "version", (ASN1_INTEGER_it) }, { (0), (0), __builtin_offsetof(PKCS7_DIGEST, md), "md", (X509_ALGOR_it) }, { (0), (0), __builtin_offsetof(PKCS7_DIGEST, contents), "contents", (PKCS7_it) }, { (0), (0), __builtin_offsetof(PKCS7_DIGEST, digest), "digest", (ASN1_OCTET_STRING_it) } };

c_fn const ASN1_ITEM * PKCS7_DIGEST_it(void) {
  static const ASN1_ITEM local_it = { 6, 16, PKCS7_DIGEST_seq_tt, (sizeof((PKCS7_DIGEST_seq_tt))) / (sizeof(ASN1_TEMPLATE)), ((void *)0), (sizeof(PKCS7_DIGEST)), "PKCS7_DIGEST" };
  return &local_it;
}

c_fn PKCS7_DIGEST * d2i_PKCS7_DIGEST(PKCS7_DIGEST * * a, const unsigned char * * in, long len) {
  return (PKCS7_DIGEST *)ASN1_item_d2i((ASN1_VALUE * *)a, in, len, (PKCS7_DIGEST_it()));
}

c_fn int i2d_PKCS7_DIGEST(const PKCS7_DIGEST * a, unsigned char * * out) {
  return ASN1_item_i2d((const ASN1_VALUE *)a, out, (PKCS7_DIGEST_it()));
}

c_fn PKCS7_DIGEST * PKCS7_DIGEST_new(void) {
  return (PKCS7_DIGEST *)ASN1_item_new((PKCS7_DIGEST_it()));
}

c_fn void PKCS7_DIGEST_free(PKCS7_DIGEST * a) {
  ASN1_item_free((ASN1_VALUE *)a, (PKCS7_DIGEST_it()));
}

c_global static const ASN1_TEMPLATE PKCS7_ATTR_SIGN_item_tt = { ((3 << 1)), (0), 0, "PKCS7_ATTRIBUTES", (X509_ATTRIBUTE_it) };

c_fn const ASN1_ITEM * PKCS7_ATTR_SIGN_it(void) {
  static const ASN1_ITEM local_it = { 0, -1, &PKCS7_ATTR_SIGN_item_tt, 0, ((void *)0), 0, "PKCS7_ATTR_SIGN" };
  return &local_it;
}

c_global static const ASN1_TEMPLATE PKCS7_ATTR_VERIFY_item_tt = { ((2 << 1) | (1 << 3) | (0 << 6)), (17), 0, "PKCS7_ATTRIBUTES", (X509_ATTRIBUTE_it) };

c_fn const ASN1_ITEM * PKCS7_ATTR_VERIFY_it(void) {
  static const ASN1_ITEM local_it = { 0, -1, &PKCS7_ATTR_VERIFY_item_tt, 0, ((void *)0), 0, "PKCS7_ATTR_VERIFY" };
  return &local_it;
}

c_fn int PKCS7_print_ctx(BIO * out, const PKCS7 * x, int indent, const ASN1_PCTX * pctx) {
  return ASN1_item_print(out, (const ASN1_VALUE *)x, indent, (PKCS7_it()), pctx);
}

c_tu_end sourceTU

end OpenSSL.CryptoPkcs7.Pk7Asn1
