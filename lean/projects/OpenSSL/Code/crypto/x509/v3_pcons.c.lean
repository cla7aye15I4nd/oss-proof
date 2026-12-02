import C99.DSL

set_option maxRecDepth 2000000
set_option maxHeartbeats 0

namespace OpenSSL.CryptoX509.V3Pcons

open C99

c_tu_begin sourceTU "crypto/x509/v3_pcons.c"

c_pp "extern int strcmp(const char *, const char *) __attribute__((nothrow, pure, nonnull(1, 2)));"
c_proto extern int strcmp(const char * __s1, const char * __s2);

c_fwd struct stack_st;

c_typedef struct stack_st OPENSSL_STACK;

c_proto int OPENSSL_sk_num(const OPENSSL_STACK * arg0);

c_proto void * OPENSSL_sk_value(const OPENSSL_STACK * arg0, int arg1);

c_fwd struct asn1_string_st;

c_typedef struct asn1_string_st ASN1_INTEGER;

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

c_fwd struct ASN1_TEMPLATE_st;

c_typedef struct ASN1_TEMPLATE_st ASN1_TEMPLATE;

c_fwd struct ASN1_VALUE_st;

c_typedef struct ASN1_VALUE_st ASN1_VALUE;

c_typedef_fn const ASN1_ITEM * ASN1_ITEM_EXP(void);

c_proto extern const ASN1_ITEM * ASN1_INTEGER_it(void);

c_proto ASN1_VALUE * ASN1_item_new(const ASN1_ITEM * it);

c_proto void ASN1_item_free(ASN1_VALUE * val, const ASN1_ITEM * it);

c_proto void ERR_new(void);

c_proto void ERR_set_debug(const char * file, int line, const char * func);

c_proto void ERR_set_error(int lib, int reason, const char * fmt, ...);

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

c_struct POLICY_CONSTRAINTS_st {
  ASN1_INTEGER * requireExplicitPolicy;
  ASN1_INTEGER * inhibitPolicyMapping;
};

c_typedef struct POLICY_CONSTRAINTS_st POLICY_CONSTRAINTS;

c_proto extern POLICY_CONSTRAINTS * POLICY_CONSTRAINTS_new(void);

c_proto extern void POLICY_CONSTRAINTS_free(POLICY_CONSTRAINTS * a);

c_proto extern const ASN1_ITEM * POLICY_CONSTRAINTS_it(void);

c_proto int X509V3_get_value_int(const CONF_VALUE * value, ASN1_INTEGER * * aint);

c_proto int X509V3_add_value_int(const char * name, const ASN1_INTEGER * aint, struct stack_st_CONF_VALUE * * extlist);

c_proto static struct stack_st_CONF_VALUE * i2v_POLICY_CONSTRAINTS(const X509V3_EXT_METHOD * method, void * bcons, struct stack_st_CONF_VALUE * extlist);

c_proto static void * v2i_POLICY_CONSTRAINTS(const X509V3_EXT_METHOD * method, X509V3_CTX * ctx, struct stack_st_CONF_VALUE * values);

c_global const X509V3_EXT_METHOD ossl_v3_policy_constraints = {
  401, 0, (POLICY_CONSTRAINTS_it), 0, 0, 0, 0, 0,
  0, i2v_POLICY_CONSTRAINTS, v2i_POLICY_CONSTRAINTS, ((void *)0), ((void *)0), ((void *)0)
};

c_global static const ASN1_TEMPLATE POLICY_CONSTRAINTS_seq_tt[2] = { { (((1 << 3) | (2 << 6)) | ((1))), (0), __builtin_offsetof(POLICY_CONSTRAINTS, requireExplicitPolicy), "requireExplicitPolicy", (ASN1_INTEGER_it) }, { (((1 << 3) | (2 << 6)) | ((1))), (1), __builtin_offsetof(POLICY_CONSTRAINTS, inhibitPolicyMapping), "inhibitPolicyMapping", (ASN1_INTEGER_it) } };

c_fn const ASN1_ITEM * POLICY_CONSTRAINTS_it(void) {
  static const ASN1_ITEM local_it = { 1, 16, POLICY_CONSTRAINTS_seq_tt, (sizeof((POLICY_CONSTRAINTS_seq_tt))) / (sizeof(ASN1_TEMPLATE)), ((void *)0), (sizeof(POLICY_CONSTRAINTS)), "POLICY_CONSTRAINTS" };
  return &local_it;
}

c_fn POLICY_CONSTRAINTS * POLICY_CONSTRAINTS_new(void) {
  return (POLICY_CONSTRAINTS *)ASN1_item_new((POLICY_CONSTRAINTS_it()));
}

c_fn void POLICY_CONSTRAINTS_free(POLICY_CONSTRAINTS * a) {
  ASN1_item_free((ASN1_VALUE *)a, (POLICY_CONSTRAINTS_it()));
}

c_fn static struct stack_st_CONF_VALUE * i2v_POLICY_CONSTRAINTS(const X509V3_EXT_METHOD * method, void * a, struct stack_st_CONF_VALUE * extlist) {
  POLICY_CONSTRAINTS * pcons = a;
  X509V3_add_value_int("Require Explicit Policy", pcons->requireExplicitPolicy, &extlist);
  X509V3_add_value_int("Inhibit Policy Mapping", pcons->inhibitPolicyMapping, &extlist);
  return extlist;
}

c_fn static void * v2i_POLICY_CONSTRAINTS(const X509V3_EXT_METHOD * method, X509V3_CTX * ctx, struct stack_st_CONF_VALUE * values) {
  POLICY_CONSTRAINTS * pcons = ((void *)0);
  CONF_VALUE * val;
  int i;
  if ((pcons = POLICY_CONSTRAINTS_new()) == ((void *)0)) {
    (ERR_new(), ERR_set_debug("crypto/x509/v3_pcons.c", 64, __func__), ERR_set_error)((34), ((13 | (2 << 18L))), ((void *)0));
    return ((void *)0);
  }
  for (i = 0; i < OPENSSL_sk_num(ossl_check_const_CONF_VALUE_sk_type(values)); i++) {
    val = ((CONF_VALUE *)OPENSSL_sk_value(ossl_check_const_CONF_VALUE_sk_type(values), (i)));
    if (strcmp(val->name, "requireExplicitPolicy") == 0) {
      if (pcons->requireExplicitPolicy != ((void *)0)) {
        (ERR_new(), ERR_set_debug("crypto/x509/v3_pcons.c", 71, __func__), ERR_set_error)(34, 174, "field=%s", val->name);
        goto err;
      }
      if (!X509V3_get_value_int(val, &pcons->requireExplicitPolicy))
        goto err;
    } else
      if (strcmp(val->name, "inhibitPolicyMapping") == 0) {
        if (pcons->inhibitPolicyMapping != ((void *)0)) {
          (ERR_new(), ERR_set_debug("crypto/x509/v3_pcons.c", 79, __func__), ERR_set_error)(34, 174, "field=%s", val->name);
          goto err;
        }
        if (!X509V3_get_value_int(val, &pcons->inhibitPolicyMapping))
          goto err;
      } else {
        (ERR_new(), ERR_set_debug("crypto/x509/v3_pcons.c", 86, __func__), ERR_set_error)(34, 106, "%s", val->name);
        goto err;
      }
  }
  if (pcons->inhibitPolicyMapping == ((void *)0) && pcons->requireExplicitPolicy == ((void *)0)) {
    (ERR_new(), ERR_set_debug("crypto/x509/v3_pcons.c", 93, __func__), ERR_set_error)((34), (151), ((void *)0));
    goto err;
  }
  return pcons;
  err:
  POLICY_CONSTRAINTS_free(pcons);
  return ((void *)0);
}

c_tu_end sourceTU

end OpenSSL.CryptoX509.V3Pcons
