import C99.DSL

set_option maxRecDepth 2000000
set_option maxHeartbeats 0

namespace OpenSSL.CryptoX509.V3Pku

open C99

c_tu_begin sourceTU "crypto/x509/v3_pku.c"

c_fwd struct asn1_string_st;

c_typedef struct asn1_string_st ASN1_GENERALIZEDTIME;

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

c_proto int BIO_write(BIO * b, const void * data, int dlen);

c_proto int BIO_printf(BIO * bio, const char * format, ...);

c_fwd struct ASN1_TEMPLATE_st;

c_typedef struct ASN1_TEMPLATE_st ASN1_TEMPLATE;

c_fwd struct ASN1_VALUE_st;

c_typedef struct ASN1_VALUE_st ASN1_VALUE;

c_typedef_fn const ASN1_ITEM * ASN1_ITEM_EXP(void);

c_proto extern const ASN1_ITEM * ASN1_GENERALIZEDTIME_it(void);

c_proto int ASN1_GENERALIZEDTIME_print(BIO * fp, const ASN1_GENERALIZEDTIME * a);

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

c_struct PKEY_USAGE_PERIOD_st {
  ASN1_GENERALIZEDTIME * notBefore;
  ASN1_GENERALIZEDTIME * notAfter;
};

c_typedef struct PKEY_USAGE_PERIOD_st PKEY_USAGE_PERIOD;

c_proto extern const ASN1_ITEM * PKEY_USAGE_PERIOD_it(void);

c_proto static int i2r_PKEY_USAGE_PERIOD(X509V3_EXT_METHOD * method, PKEY_USAGE_PERIOD * usage, BIO * out, int indent);

c_global const X509V3_EXT_METHOD ossl_v3_pkey_usage_period = {
  84, 0, (PKEY_USAGE_PERIOD_it), 0, 0, 0, 0, 0,
  0, 0, 0, (X509V3_EXT_I2R)i2r_PKEY_USAGE_PERIOD, ((void *)0), ((void *)0)
};

c_global static const ASN1_TEMPLATE PKEY_USAGE_PERIOD_seq_tt[2] = { { (((1 << 3) | (2 << 6)) | ((1))), (0), __builtin_offsetof(PKEY_USAGE_PERIOD, notBefore), "notBefore", (ASN1_GENERALIZEDTIME_it) }, { (((1 << 3) | (2 << 6)) | ((1))), (1), __builtin_offsetof(PKEY_USAGE_PERIOD, notAfter), "notAfter", (ASN1_GENERALIZEDTIME_it) } };

c_fn const ASN1_ITEM * PKEY_USAGE_PERIOD_it(void) {
  static const ASN1_ITEM local_it = { 1, 16, PKEY_USAGE_PERIOD_seq_tt, (sizeof((PKEY_USAGE_PERIOD_seq_tt))) / (sizeof(ASN1_TEMPLATE)), ((void *)0), (sizeof(PKEY_USAGE_PERIOD)), "PKEY_USAGE_PERIOD" };
  return &local_it;
}

c_fn PKEY_USAGE_PERIOD * d2i_PKEY_USAGE_PERIOD(PKEY_USAGE_PERIOD * * a, const unsigned char * * in, long len) {
  return (PKEY_USAGE_PERIOD *)ASN1_item_d2i((ASN1_VALUE * *)a, in, len, (PKEY_USAGE_PERIOD_it()));
}

c_fn int i2d_PKEY_USAGE_PERIOD(const PKEY_USAGE_PERIOD * a, unsigned char * * out) {
  return ASN1_item_i2d((const ASN1_VALUE *)a, out, (PKEY_USAGE_PERIOD_it()));
}

c_fn PKEY_USAGE_PERIOD * PKEY_USAGE_PERIOD_new(void) {
  return (PKEY_USAGE_PERIOD *)ASN1_item_new((PKEY_USAGE_PERIOD_it()));
}

c_fn void PKEY_USAGE_PERIOD_free(PKEY_USAGE_PERIOD * a) {
  ASN1_item_free((ASN1_VALUE *)a, (PKEY_USAGE_PERIOD_it()));
}

c_fn static int i2r_PKEY_USAGE_PERIOD(X509V3_EXT_METHOD * method, PKEY_USAGE_PERIOD * usage, BIO * out, int indent) {
  BIO_printf(out, "%*s", indent, "");
  if (usage->notBefore) {
    BIO_write(out, "Not Before: ", 12);
    ASN1_GENERALIZEDTIME_print(out, usage->notBefore);
    if (usage->notAfter)
      BIO_write(out, ", ", 2);
  }
  if (usage->notAfter) {
    BIO_write(out, "Not After: ", 11);
    ASN1_GENERALIZEDTIME_print(out, usage->notAfter);
  }
  return 1;
}

c_tu_end sourceTU

end OpenSSL.CryptoX509.V3Pku
