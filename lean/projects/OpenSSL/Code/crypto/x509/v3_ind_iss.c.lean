import C99.DSL

set_option maxRecDepth 2000000
set_option maxHeartbeats 0

namespace OpenSSL.CryptoX509.V3IndIss

open C99

c_tu_begin sourceTU "crypto/x509/v3_ind_iss.c"

c_typedef int ASN1_NULL;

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

c_fwd struct v3_ext_ctx;

c_typedef struct v3_ext_ctx X509V3_CTX;

c_proto char * CRYPTO_strdup(const char * str, const char * file, int line);

c_fwd struct ASN1_TEMPLATE_st;

c_typedef struct ASN1_TEMPLATE_st ASN1_TEMPLATE;

c_typedef_fn const ASN1_ITEM * ASN1_ITEM_EXP(void);

c_proto extern ASN1_NULL * ASN1_NULL_new(void);

c_proto extern const ASN1_ITEM * ASN1_NULL_it(void);

c_struct ASN1_TEMPLATE_st {
  unsigned long flags;
  long tag;
  unsigned long offset;
  const char * field_name;
  ASN1_ITEM_EXP * item;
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

c_fwd struct X509_req_st;

c_typedef struct X509_req_st X509_REQ;

c_fwd struct stack_st_CONF_VALUE;

c_typedef void * (*X509V3_EXT_NEW)(void);

c_typedef void (*X509V3_EXT_FREE)(void *);

c_typedef void * (*X509V3_EXT_D2I)(void *, const unsigned char * *, long);

c_typedef int (*X509V3_EXT_I2D)(const void *, unsigned char * *);

c_fwd struct v3_ext_method;

c_typedef struct stack_st_CONF_VALUE * (*X509V3_EXT_I2V)(const struct v3_ext_method *, void *, struct stack_st_CONF_VALUE *);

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

c_fn static int i2r_INDIRECT_ISSUER(X509V3_EXT_METHOD * method, void * su, BIO * out, int indent) {
  return 1;
}

c_fn static void * r2i_INDIRECT_ISSUER(X509V3_EXT_METHOD * method, X509V3_CTX * ctx, const char * value) {
  return ASN1_NULL_new();
}

c_fn static char * i2s_INDIRECT_ISSUER(const X509V3_EXT_METHOD * method, void * val) {
  return CRYPTO_strdup("NULL", "crypto/x509/v3_ind_iss.c", 32);
}

c_fn static void * s2i_INDIRECT_ISSUER(const X509V3_EXT_METHOD * method, X509V3_CTX * ctx, const char * str) {
  return ASN1_NULL_new();
}

c_global const X509V3_EXT_METHOD ossl_v3_indirect_issuer = {
  1305, 0, (ASN1_NULL_it), 0, 0, 0, 0, (X509V3_EXT_I2S)i2s_INDIRECT_ISSUER,
  (X509V3_EXT_S2I)s2i_INDIRECT_ISSUER, 0, 0, (X509V3_EXT_I2R)i2r_INDIRECT_ISSUER, (X509V3_EXT_R2I)r2i_INDIRECT_ISSUER, ((void *)0)
};

c_tu_end sourceTU

end OpenSSL.CryptoX509.V3IndIss
