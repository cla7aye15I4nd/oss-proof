import C99.DSL

set_option maxRecDepth 2000000
set_option maxHeartbeats 0

namespace OpenSSL.CryptoX509.V3Enum

open C99

c_tu_begin sourceTU "crypto/x509/v3_enum.c"

c_fwd struct asn1_string_st;

c_typedef struct asn1_string_st ASN1_ENUMERATED;

c_fwd struct ASN1_ITEM_st;

c_typedef struct ASN1_ITEM_st ASN1_ITEM;

c_fwd struct bio_st;

c_typedef struct bio_st BIO;

c_fwd struct evp_pkey_st;

c_typedef struct evp_pkey_st EVP_PKEY;

c_fwd struct x509_st;

c_typedef struct x509_st X509;

c_fwd struct X509_crl_st;

c_typedef struct X509_crl_st X509_CRL;

c_proto char * CRYPTO_strdup(const char * str, const char * file, int line);

c_typedef_fn const ASN1_ITEM * ASN1_ITEM_EXP(void);

c_struct BIT_STRING_BITNAME_st {
  int bitnum;
  const char * lname;
  const char * sname;
};

c_typedef struct BIT_STRING_BITNAME_st BIT_STRING_BITNAME;

c_proto extern const ASN1_ITEM * ASN1_ENUMERATED_it(void);

c_proto long ASN1_ENUMERATED_get(const ASN1_ENUMERATED * a);

c_fwd struct X509_req_st;

c_typedef struct X509_req_st X509_REQ;

c_fwd struct stack_st_CONF_VALUE;

c_typedef void * (*X509V3_EXT_NEW)(void);

c_typedef void (*X509V3_EXT_FREE)(void *);

c_typedef void * (*X509V3_EXT_D2I)(void *, const unsigned char * *, long);

c_typedef int (*X509V3_EXT_I2D)(const void *, unsigned char * *);

c_fwd struct v3_ext_method;

c_typedef struct stack_st_CONF_VALUE * (*X509V3_EXT_I2V)(const struct v3_ext_method *, void *, struct stack_st_CONF_VALUE *);

c_fwd struct v3_ext_ctx;

c_typedef void * (*X509V3_EXT_V2I)(const struct v3_ext_method *, struct v3_ext_ctx *, struct stack_st_CONF_VALUE *);

c_typedef char * (*X509V3_EXT_I2S)(const struct v3_ext_method *, void *);

c_typedef void * (*X509V3_EXT_S2I)(const struct v3_ext_method *, struct v3_ext_ctx *, const char *);

c_typedef int (*X509V3_EXT_I2R)(const struct v3_ext_method *, void *, BIO *, int);

c_typedef void * (*X509V3_EXT_R2I)(const struct v3_ext_method *, struct v3_ext_ctx *, const char *);

c_struct v3_ext_method {
  int ext_nid;
  int ext_flags;
  ASN1_ITEM_EXP * it;
  X509V3_EXT_NEW ext_new;
  X509V3_EXT_FREE ext_free;
  X509V3_EXT_D2I d2i;
  X509V3_EXT_I2D i2d;
  X509V3_EXT_I2S i2s;
  X509V3_EXT_S2I s2i;
  X509V3_EXT_I2V i2v;
  X509V3_EXT_V2I v2i;
  X509V3_EXT_I2R i2r;
  X509V3_EXT_R2I r2i;
  void * usr_data;
};

c_struct X509V3_CONF_METHOD_st {
  char * (*get_string)(void *, const char *, const char *);
  struct stack_st_CONF_VALUE * (*get_section)(void *, const char *);
  void (*free_string)(void *, char *);
  void (*free_section)(void *, struct stack_st_CONF_VALUE *);
};

c_typedef struct X509V3_CONF_METHOD_st X509V3_CONF_METHOD;

c_struct v3_ext_ctx {
  int flags;
  X509 * issuer_cert;
  X509 * subject_cert;
  X509_REQ * subject_req;
  X509_CRL * crl;
  X509V3_CONF_METHOD * db_meth;
  void * db;
  EVP_PKEY * issuer_pkey;
};

c_typedef struct v3_ext_method X509V3_EXT_METHOD;

c_typedef BIT_STRING_BITNAME ENUMERATED_NAMES;

c_proto char * i2s_ASN1_ENUMERATED(X509V3_EXT_METHOD * meth, const ASN1_ENUMERATED * aint);

c_proto char * i2s_ASN1_ENUMERATED_TABLE(X509V3_EXT_METHOD * meth, const ASN1_ENUMERATED * aint);

c_global static ENUMERATED_NAMES crl_reasons[11] = {
  { 0, "Unspecified", "unspecified" }, { 1, "Key Compromise", "keyCompromise" }, { 2, "CA Compromise", "CACompromise" }, { 3, "Affiliation Changed", "affiliationChanged" }, { 4, "Superseded", "superseded" }, { 5, "Cessation Of Operation", "cessationOfOperation" }, { 6, "Certificate Hold", "certificateHold" }, { 8, "Remove From CRL", "removeFromCRL" },
  { 9, "Privilege Withdrawn", "privilegeWithdrawn" }, { 10, "AA Compromise", "AACompromise" }, { -1, ((void *)0), ((void *)0) }
};

c_global const X509V3_EXT_METHOD ossl_v3_crl_reason = {
  141, 0, (ASN1_ENUMERATED_it), 0, 0, 0, 0, (X509V3_EXT_I2S)i2s_ASN1_ENUMERATED_TABLE,
  0, 0, 0, 0, 0, crl_reasons
};

c_fn char * i2s_ASN1_ENUMERATED_TABLE(X509V3_EXT_METHOD * method, const ASN1_ENUMERATED * e) {
  ENUMERATED_NAMES * enam;
  long strval;
  strval = ASN1_ENUMERATED_get(e);
  for (enam = method->usr_data; enam->lname; enam++) {
    if (strval == enam->bitnum)
      return CRYPTO_strdup(enam->lname, "crypto/x509/v3_enum.c", 50);
  }
  return i2s_ASN1_ENUMERATED(method, e);
}

c_tu_end sourceTU

end OpenSSL.CryptoX509.V3Enum
