import C99.DSL

set_option maxRecDepth 2000000
set_option maxHeartbeats 0

namespace OpenSSL.CryptoX509.V3Ist

open C99

c_tu_begin sourceTU "crypto/x509/v3_ist.c"

c_pp "extern int strcmp(const char *, const char *) __attribute__((nothrow, pure, nonnull(1, 2)));"
c_proto extern int strcmp(const char * __s1, const char * __s2);

c_fwd struct stack_st;

c_typedef struct stack_st OPENSSL_STACK;

c_proto int OPENSSL_sk_num(const OPENSSL_STACK * arg0);

c_proto void * OPENSSL_sk_value(const OPENSSL_STACK * arg0, int arg1);

c_fwd struct asn1_string_st;

c_typedef struct asn1_string_st ASN1_UTF8STRING;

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

c_proto int BIO_write(BIO * b, const void * data, int dlen);

c_proto int BIO_printf(BIO * bio, const char * format, ...);

c_fwd struct ASN1_TEMPLATE_st;

c_typedef struct ASN1_TEMPLATE_st ASN1_TEMPLATE;

c_fwd struct ASN1_VALUE_st;

c_typedef struct ASN1_VALUE_st ASN1_VALUE;

c_typedef_fn const ASN1_ITEM * ASN1_ITEM_EXP(void);

c_proto extern const ASN1_ITEM * ASN1_UTF8STRING_it(void);

c_proto ASN1_VALUE * ASN1_item_new(const ASN1_ITEM * it);

c_proto void ASN1_item_free(ASN1_VALUE * val, const ASN1_ITEM * it);

c_proto ASN1_VALUE * ASN1_item_d2i(ASN1_VALUE * * val, const unsigned char * * in, long len, const ASN1_ITEM * it);

c_proto int ASN1_item_i2d(const ASN1_VALUE * val, unsigned char * * out, const ASN1_ITEM * it);

c_proto void ERR_new(void);

c_proto void ERR_set_debug(const char * file, int line, const char * func);

c_proto void ERR_set_error(int lib, int reason, const char * fmt, ...);

c_typedef struct {
  char * section;
  char * name;
  char * value;
} CONF_VALUE;

c_fwd struct stack_st_CONF_VALUE;

c_pp "__attribute__((unused))"
c_fn static inline const OPENSSL_STACK * ossl_check_const_CONF_VALUE_sk_type(const struct stack_st_CONF_VALUE * sk) {
  return (const OPENSSL_STACK *)sk;
}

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

c_struct ISSUER_SIGN_TOOL_st {
  ASN1_UTF8STRING * signTool;
  ASN1_UTF8STRING * cATool;
  ASN1_UTF8STRING * signToolCert;
  ASN1_UTF8STRING * cAToolCert;
};

c_typedef struct ISSUER_SIGN_TOOL_st ISSUER_SIGN_TOOL;

c_proto extern ISSUER_SIGN_TOOL * ISSUER_SIGN_TOOL_new(void);

c_proto extern void ISSUER_SIGN_TOOL_free(ISSUER_SIGN_TOOL * a);

c_proto extern const ASN1_ITEM * ISSUER_SIGN_TOOL_it(void);

c_struct asn1_string_st {
  int length;
  int type;
  unsigned char * data;
  long flags;
};

c_proto int ossl_asn1_string_set1_string(ASN1_STRING * str, const char * c_string);

c_global static const ASN1_TEMPLATE ISSUER_SIGN_TOOL_seq_tt[4] = { { (0), (0), __builtin_offsetof(ISSUER_SIGN_TOOL, signTool), "signTool", (ASN1_UTF8STRING_it) }, { (0), (0), __builtin_offsetof(ISSUER_SIGN_TOOL, cATool), "cATool", (ASN1_UTF8STRING_it) }, { (0), (0), __builtin_offsetof(ISSUER_SIGN_TOOL, signToolCert), "signToolCert", (ASN1_UTF8STRING_it) }, { (0), (0), __builtin_offsetof(ISSUER_SIGN_TOOL, cAToolCert), "cAToolCert", (ASN1_UTF8STRING_it) } };

c_fn const ASN1_ITEM * ISSUER_SIGN_TOOL_it(void) {
  static const ASN1_ITEM local_it = { 1, 16, ISSUER_SIGN_TOOL_seq_tt, (sizeof((ISSUER_SIGN_TOOL_seq_tt))) / (sizeof(ASN1_TEMPLATE)), ((void *)0), (sizeof(ISSUER_SIGN_TOOL)), "ISSUER_SIGN_TOOL" };
  return &local_it;
}

c_fn ISSUER_SIGN_TOOL * d2i_ISSUER_SIGN_TOOL(ISSUER_SIGN_TOOL * * a, const unsigned char * * in, long len) {
  return (ISSUER_SIGN_TOOL *)ASN1_item_d2i((ASN1_VALUE * *)a, in, len, (ISSUER_SIGN_TOOL_it()));
}

c_fn int i2d_ISSUER_SIGN_TOOL(const ISSUER_SIGN_TOOL * a, unsigned char * * out) {
  return ASN1_item_i2d((const ASN1_VALUE *)a, out, (ISSUER_SIGN_TOOL_it()));
}

c_fn ISSUER_SIGN_TOOL * ISSUER_SIGN_TOOL_new(void) {
  return (ISSUER_SIGN_TOOL *)ASN1_item_new((ISSUER_SIGN_TOOL_it()));
}

c_fn void ISSUER_SIGN_TOOL_free(ISSUER_SIGN_TOOL * a) {
  ASN1_item_free((ASN1_VALUE *)a, (ISSUER_SIGN_TOOL_it()));
}

c_fn static ISSUER_SIGN_TOOL * v2i_issuer_sign_tool(X509V3_EXT_METHOD * method, X509V3_CTX * ctx, struct stack_st_CONF_VALUE * nval) {
  ISSUER_SIGN_TOOL * ist = ISSUER_SIGN_TOOL_new();
  int i;
  if (ist == ((void *)0)) {
    (ERR_new(), ERR_set_debug("crypto/x509/v3_ist.c", 43, __func__), ERR_set_error)((34), ((13 | (2 << 18L))), ((void *)0));
    return ((void *)0);
  }
  for (i = 0; i < OPENSSL_sk_num(ossl_check_const_CONF_VALUE_sk_type(nval)); ++i) {
    CONF_VALUE * cnf = ((CONF_VALUE *)OPENSSL_sk_value(ossl_check_const_CONF_VALUE_sk_type(nval), (i)));
    if (cnf == ((void *)0)) {
      continue;
    }
    if (strcmp(cnf->name, "signTool") == 0) {
      if (ist->signTool == ((void *)0) || cnf->value == ((void *)0) || !ossl_asn1_string_set1_string(ist->signTool, cnf->value)) {
        (ERR_new(), ERR_set_debug("crypto/x509/v3_ist.c", 56, __func__), ERR_set_error)((34), ((13 | (2 << 18L))), ((void *)0));
        goto err;
      }
    } else
      if (strcmp(cnf->name, "cATool") == 0) {
        if (ist->cATool == ((void *)0) || cnf->value == ((void *)0) || !ossl_asn1_string_set1_string(ist->cATool, cnf->value)) {
          (ERR_new(), ERR_set_debug("crypto/x509/v3_ist.c", 63, __func__), ERR_set_error)((34), ((13 | (2 << 18L))), ((void *)0));
          goto err;
        }
      } else
        if (strcmp(cnf->name, "signToolCert") == 0) {
          if (ist->signToolCert == ((void *)0) || cnf->value == ((void *)0) || !ossl_asn1_string_set1_string(ist->signToolCert, cnf->value)) {
            (ERR_new(), ERR_set_debug("crypto/x509/v3_ist.c", 70, __func__), ERR_set_error)((34), ((13 | (2 << 18L))), ((void *)0));
            goto err;
          }
        } else
          if (strcmp(cnf->name, "cAToolCert") == 0) {
            if (ist->cAToolCert == ((void *)0) || cnf->value == ((void *)0) || !ossl_asn1_string_set1_string(ist->cAToolCert, cnf->value)) {
              (ERR_new(), ERR_set_debug("crypto/x509/v3_ist.c", 77, __func__), ERR_set_error)((34), ((13 | (2 << 18L))), ((void *)0));
              goto err;
            }
          } else {
            (ERR_new(), ERR_set_debug("crypto/x509/v3_ist.c", 81, __func__), ERR_set_error)((34), ((262 | (2 << 18L))), ((void *)0));
            goto err;
          }
  }
  return ist;
  err:
  ISSUER_SIGN_TOOL_free(ist);
  return ((void *)0);
}

c_fn static int i2r_issuer_sign_tool(X509V3_EXT_METHOD * method, ISSUER_SIGN_TOOL * ist, BIO * out, int indent) {
  int new_line = 0;
  if (ist == ((void *)0)) {
    (ERR_new(), ERR_set_debug("crypto/x509/v3_ist.c", 99, __func__), ERR_set_error)((34), ((262 | (2 << 18L))), ((void *)0));
    return 0;
  }
  if (ist->signTool != ((void *)0)) {
    BIO_printf(out, "%*ssignTool    : ", indent, "");
    BIO_write(out, ist->signTool->data, ist->signTool->length);
    new_line = 1;
  }
  if (ist->cATool != ((void *)0)) {
    if (new_line == 1) {
      BIO_write(out, "\x0a", 1);
    }
    BIO_printf(out, "%*scATool      : ", indent, "");
    BIO_write(out, ist->cATool->data, ist->cATool->length);
    new_line = 1;
  }
  if (ist->signToolCert != ((void *)0)) {
    if (new_line == 1) {
      BIO_write(out, "\x0a", 1);
    }
    BIO_printf(out, "%*ssignToolCert: ", indent, "");
    BIO_write(out, ist->signToolCert->data, ist->signToolCert->length);
    new_line = 1;
  }
  if (ist->cAToolCert != ((void *)0)) {
    if (new_line == 1) {
      BIO_write(out, "\x0a", 1);
    }
    BIO_printf(out, "%*scAToolCert  : ", indent, "");
    BIO_write(out, ist->cAToolCert->data, ist->cAToolCert->length);
    new_line = 1;
  }
  return 1;
}

c_global const X509V3_EXT_METHOD ossl_v3_issuer_sign_tool = {
  1008, 4, (ISSUER_SIGN_TOOL_it), 0, 0, 0, 0, 0,
  0, 0, (X509V3_EXT_V2I)v2i_issuer_sign_tool, (X509V3_EXT_I2R)i2r_issuer_sign_tool, 0, ((void *)0)
};

c_tu_end sourceTU

end OpenSSL.CryptoX509.V3Ist
