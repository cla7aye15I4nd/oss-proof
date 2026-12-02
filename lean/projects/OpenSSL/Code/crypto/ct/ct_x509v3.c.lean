import C99.DSL

set_option maxRecDepth 2000000
set_option maxHeartbeats 0

namespace OpenSSL.CryptoCt.CtX509v3

open C99

c_tu_begin sourceTU "crypto/ct/ct_x509v3.c"


c_typedef unsigned long size_t;

c_typedef unsigned long __uint64_t;

c_typedef __uint64_t uint64_t;

c_fwd struct stack_st;

c_typedef struct stack_st OPENSSL_STACK;

c_proto int OPENSSL_sk_num(const OPENSSL_STACK * arg0);

c_proto void * OPENSSL_sk_value(const OPENSSL_STACK * arg0, int arg1);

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

c_fwd struct sct_st;

c_typedef struct sct_st SCT;

c_fwd struct ctlog_store_st;

c_typedef struct ctlog_store_st CTLOG_STORE;

c_proto char * CRYPTO_strdup(const char * str, const char * file, int line);

c_typedef_fn const ASN1_ITEM * ASN1_ITEM_EXP(void);

c_proto extern ASN1_NULL * ASN1_NULL_new(void);

c_proto extern const ASN1_ITEM * ASN1_NULL_it(void);

c_fwd struct X509_req_st;

c_typedef struct X509_req_st X509_REQ;

c_fwd struct stack_st_CONF_VALUE;

c_fwd struct stack_st_SCT;

c_pp "__attribute__((unused))"
c_fn static inline const OPENSSL_STACK * ossl_check_const_SCT_sk_type(const struct stack_st_SCT * sk) {
  return (const OPENSSL_STACK *)sk;
}

c_typedef enum { CT_LOG_ENTRY_TYPE_NOT_SET = -1, CT_LOG_ENTRY_TYPE_X509 = 0, CT_LOG_ENTRY_TYPE_PRECERT = 1 } ct_log_entry_type_t;

c_typedef enum { SCT_VERSION_NOT_SET = -1, SCT_VERSION_V1 = 0 } sct_version_t;

c_typedef enum { SCT_SOURCE_UNKNOWN, SCT_SOURCE_TLS_EXTENSION, SCT_SOURCE_X509V3_EXTENSION, SCT_SOURCE_OCSP_STAPLED_RESPONSE } sct_source_t;

c_typedef enum { SCT_VALIDATION_STATUS_NOT_SET, SCT_VALIDATION_STATUS_UNKNOWN_LOG, SCT_VALIDATION_STATUS_VALID, SCT_VALIDATION_STATUS_INVALID, SCT_VALIDATION_STATUS_UNVERIFIED, SCT_VALIDATION_STATUS_UNKNOWN_VERSION } sct_validation_status_t;

c_proto void SCT_LIST_free(struct stack_st_SCT * a);

c_proto int SCT_set_source(SCT * sct, sct_source_t source);

c_proto void SCT_LIST_print(const struct stack_st_SCT * sct_list, BIO * out, int indent, const char * separator, const CTLOG_STORE * logs);

c_proto int i2d_SCT_LIST(const struct stack_st_SCT * a, unsigned char * * pp);

c_proto struct stack_st_SCT * d2i_SCT_LIST(struct stack_st_SCT * * a, const unsigned char * * pp, long len);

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

c_struct sct_st {
  sct_version_t version;
  unsigned char * sct;
  size_t sct_len;
  unsigned char * log_id;
  size_t log_id_len;
  uint64_t timestamp;
  unsigned char * ext;
  size_t ext_len;
  unsigned char hash_alg;
  unsigned char sig_alg;
  unsigned char * sig;
  size_t sig_len;
  ct_log_entry_type_t entry_type;
  sct_source_t source;
  sct_validation_status_t validation_status;
};

c_fn static char * i2s_poison(const X509V3_EXT_METHOD * method, void * val) {
  return CRYPTO_strdup("NULL", "crypto/ct/ct_x509v3.c", 18);
}

c_fn static void * s2i_poison(const X509V3_EXT_METHOD * method, X509V3_CTX * ctx, const char * str) {
  return ASN1_NULL_new();
}

c_fn static int i2r_SCT_LIST(X509V3_EXT_METHOD * method, struct stack_st_SCT * sct_list, BIO * out, int indent) {
  SCT_LIST_print(sct_list, out, indent, "\x0a", ((void *)0));
  return 1;
}

c_fn static int set_sct_list_source(struct stack_st_SCT * s, sct_source_t source) {
  if (s != ((void *)0)) {
    int i;
    for (i = 0; i < OPENSSL_sk_num(ossl_check_const_SCT_sk_type(s)); i++) {
      int res = SCT_set_source(((SCT *)OPENSSL_sk_value(ossl_check_const_SCT_sk_type(s), (i))), source);
      if (res != 1) {
        return 0;
      }
    }
  }
  return 1;
}

c_fn static struct stack_st_SCT * x509_ext_d2i_SCT_LIST(struct stack_st_SCT * * a, const unsigned char * * pp, long len) {
  struct stack_st_SCT * s = d2i_SCT_LIST(a, pp, len);
  if (set_sct_list_source(s, SCT_SOURCE_X509V3_EXTENSION) != 1) {
    SCT_LIST_free(s);
    *a = ((void *)0);
    return ((void *)0);
  }
  return s;
}

c_fn static struct stack_st_SCT * ocsp_ext_d2i_SCT_LIST(struct stack_st_SCT * * a, const unsigned char * * pp, long len) {
  struct stack_st_SCT * s = d2i_SCT_LIST(a, pp, len);
  if (set_sct_list_source(s, SCT_SOURCE_OCSP_STAPLED_RESPONSE) != 1) {
    SCT_LIST_free(s);
    *a = ((void *)0);
    return ((void *)0);
  }
  return s;
}

c_global const X509V3_EXT_METHOD ossl_v3_ct_scts[3] = { {
    951, 0, ((void *)0), ((void *)0), (X509V3_EXT_FREE)SCT_LIST_free, (X509V3_EXT_D2I)x509_ext_d2i_SCT_LIST, (X509V3_EXT_I2D)i2d_SCT_LIST, ((void *)0),
    ((void *)0), ((void *)0), ((void *)0), (X509V3_EXT_I2R)i2r_SCT_LIST, ((void *)0), ((void *)0)
  }, {
    952, 0, (ASN1_NULL_it), ((void *)0), ((void *)0), ((void *)0), ((void *)0), i2s_poison,
    s2i_poison, ((void *)0), ((void *)0), ((void *)0), ((void *)0), ((void *)0)
  }, {
    954, 0, ((void *)0), 0, (X509V3_EXT_FREE)SCT_LIST_free, (X509V3_EXT_D2I)ocsp_ext_d2i_SCT_LIST, (X509V3_EXT_I2D)i2d_SCT_LIST, ((void *)0),
    ((void *)0), ((void *)0), ((void *)0), (X509V3_EXT_I2R)i2r_SCT_LIST, ((void *)0), ((void *)0)
  } };

c_tu_end sourceTU

end OpenSSL.CryptoCt.CtX509v3
