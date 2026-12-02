import C99.DSL

set_option maxRecDepth 2000000
set_option maxHeartbeats 0

namespace OpenSSL.CryptoX509.V3Ia5

open C99

c_tu_begin sourceTU "crypto/x509/v3_ia5.c"


c_typedef unsigned long size_t;

c_pp "extern void * memcpy(void *restrict, const void *restrict, size_t) __attribute__((nothrow, nonnull(1, 2)));"
c_proto extern void * memcpy(void * __dest, const void * __src, size_t __n);

c_fwd struct asn1_string_st;

c_typedef struct asn1_string_st ASN1_IA5STRING;

c_typedef struct asn1_string_st ASN1_STRING;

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

c_pp "void * CRYPTO_malloc(size_t, const char *, int) __attribute__((malloc));"
c_proto void * CRYPTO_malloc(size_t num, const char * file, int line);

c_typedef_fn const ASN1_ITEM * ASN1_ITEM_EXP(void);

c_proto extern ASN1_IA5STRING * ASN1_IA5STRING_new(void);

c_proto extern void ASN1_IA5STRING_free(ASN1_IA5STRING * a);

c_proto extern const ASN1_ITEM * ASN1_IA5STRING_it(void);

c_proto void ERR_new(void);

c_proto void ERR_set_debug(const char * file, int line, const char * func);

c_proto void ERR_set_error(int lib, int reason, const char * fmt, ...);

c_fwd struct stack_st_CONF_VALUE;

c_fwd struct X509_req_st;

c_typedef struct X509_req_st X509_REQ;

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

c_proto char * i2s_ASN1_IA5STRING(X509V3_EXT_METHOD * method, ASN1_IA5STRING * ia5);

c_proto ASN1_IA5STRING * s2i_ASN1_IA5STRING(X509V3_EXT_METHOD * method, X509V3_CTX * ctx, const char * str);

c_struct asn1_string_st {
  int length;
  int type;
  unsigned char * data;
  long flags;
};

c_proto int ossl_asn1_string_set1_string(ASN1_STRING * str, const char * c_string);

c_global const X509V3_EXT_METHOD ossl_v3_ns_ia5_list[8] = { {
    72, 0, (ASN1_IA5STRING_it), 0, 0, 0, 0, (X509V3_EXT_I2S)i2s_ASN1_IA5STRING,
    (X509V3_EXT_S2I)s2i_ASN1_IA5STRING, 0, 0, 0, 0, ((void *)0)
  }, {
    73, 0, (ASN1_IA5STRING_it), 0, 0, 0, 0, (X509V3_EXT_I2S)i2s_ASN1_IA5STRING,
    (X509V3_EXT_S2I)s2i_ASN1_IA5STRING, 0, 0, 0, 0, ((void *)0)
  }, {
    74, 0, (ASN1_IA5STRING_it), 0, 0, 0, 0, (X509V3_EXT_I2S)i2s_ASN1_IA5STRING,
    (X509V3_EXT_S2I)s2i_ASN1_IA5STRING, 0, 0, 0, 0, ((void *)0)
  }, {
    75, 0, (ASN1_IA5STRING_it), 0, 0, 0, 0, (X509V3_EXT_I2S)i2s_ASN1_IA5STRING,
    (X509V3_EXT_S2I)s2i_ASN1_IA5STRING, 0, 0, 0, 0, ((void *)0)
  }, {
    76, 0, (ASN1_IA5STRING_it), 0, 0, 0, 0, (X509V3_EXT_I2S)i2s_ASN1_IA5STRING,
    (X509V3_EXT_S2I)s2i_ASN1_IA5STRING, 0, 0, 0, 0, ((void *)0)
  }, {
    77, 0, (ASN1_IA5STRING_it), 0, 0, 0, 0, (X509V3_EXT_I2S)i2s_ASN1_IA5STRING,
    (X509V3_EXT_S2I)s2i_ASN1_IA5STRING, 0, 0, 0, 0, ((void *)0)
  }, {
    78, 0, (ASN1_IA5STRING_it), 0, 0, 0, 0, (X509V3_EXT_I2S)i2s_ASN1_IA5STRING,
    (X509V3_EXT_S2I)s2i_ASN1_IA5STRING, 0, 0, 0, 0, ((void *)0)
  }, {
    -1, 0, 0, 0, 0, 0, 0, 0,
    0, 0, 0, 0, 0, 0
  } };

c_fn char * i2s_ASN1_IA5STRING(X509V3_EXT_METHOD * method, ASN1_IA5STRING * ia5) {
  char * tmp;
  if (ia5 == ((void *)0) || ia5->length <= 0)
    return ((void *)0);
  if ((tmp = CRYPTO_malloc(ia5->length + 1, "crypto/x509/v3_ia5.c", 36)) == ((void *)0))
    return ((void *)0);
  memcpy(tmp, ia5->data, ia5->length);
  tmp[ia5->length] = 0;
  return tmp;
}

c_fn ASN1_IA5STRING * s2i_ASN1_IA5STRING(X509V3_EXT_METHOD * method, X509V3_CTX * ctx, const char * str) {
  ASN1_IA5STRING * ia5;
  if (str == ((void *)0)) {
    (ERR_new(), ERR_set_debug("crypto/x509/v3_ia5.c", 48, __func__), ERR_set_error)((34), (107), ((void *)0));
    return ((void *)0);
  }
  if ((ia5 = ASN1_IA5STRING_new()) == ((void *)0)) {
    (ERR_new(), ERR_set_debug("crypto/x509/v3_ia5.c", 52, __func__), ERR_set_error)((34), ((13 | (2 << 18L))), ((void *)0));
    return ((void *)0);
  }
  if (!ossl_asn1_string_set1_string((ASN1_STRING *)ia5, str)) {
    ASN1_IA5STRING_free(ia5);
    return ((void *)0);
  }
  return ia5;
}

c_tu_end sourceTU

end OpenSSL.CryptoX509.V3Ia5
