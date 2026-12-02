import C99.DSL

set_option maxRecDepth 2000000
set_option maxHeartbeats 0

namespace OpenSSL.CryptoX509.V3Pmaps

open C99

c_tu_begin sourceTU "crypto/x509/v3_pmaps.c"

c_fwd struct stack_st;

c_typedef struct stack_st OPENSSL_STACK;

c_typedef int (*OPENSSL_sk_compfunc)(const void *, const void *);

c_typedef void (*OPENSSL_sk_freefunc)(void *);

c_typedef void (*OPENSSL_sk_freefunc_thunk)(OPENSSL_sk_freefunc, void *);

c_typedef void * (*OPENSSL_sk_copyfunc)(const void *);

c_typedef void * (*OPENSSL_sk_copyfunc_thunk)(OPENSSL_sk_copyfunc, const void *);

c_proto int OPENSSL_sk_num(const OPENSSL_STACK * arg0);

c_proto void * OPENSSL_sk_value(const OPENSSL_STACK * arg0, int arg1);

c_proto OPENSSL_STACK * OPENSSL_sk_new_reserve(OPENSSL_sk_compfunc c, int n);

c_proto OPENSSL_STACK * OPENSSL_sk_set_thunks(OPENSSL_STACK * st, OPENSSL_sk_freefunc_thunk f_thunk);

c_typedef int (*c2lean_fp_1)(const void *, const void *);

c_proto OPENSSL_STACK * OPENSSL_sk_set_cmp_thunks(OPENSSL_STACK * st, int (*c_thunk)(c2lean_fp_1, const void *, const void *));

c_proto OPENSSL_STACK * OPENSSL_sk_set_copy_thunks(OPENSSL_STACK * st, OPENSSL_sk_copyfunc_thunk cp_thunk);

c_proto void OPENSSL_sk_pop_free(OPENSSL_STACK * st, OPENSSL_sk_freefunc func);

c_proto int OPENSSL_sk_push(OPENSSL_STACK * st, const void * data);

c_fwd struct asn1_object_st;

c_typedef struct asn1_object_st ASN1_OBJECT;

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

c_proto void ASN1_OBJECT_free(ASN1_OBJECT * a);

c_proto extern const ASN1_ITEM * ASN1_OBJECT_it(void);

c_proto int i2t_ASN1_OBJECT(char * buf, int buf_len, const ASN1_OBJECT * a);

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

c_proto ASN1_OBJECT * OBJ_txt2obj(const char * s, int no_name);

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

c_struct POLICY_MAPPING_st {
  ASN1_OBJECT * issuerDomainPolicy;
  ASN1_OBJECT * subjectDomainPolicy;
};

c_typedef struct POLICY_MAPPING_st POLICY_MAPPING;

c_fwd struct stack_st_POLICY_MAPPING;

c_typedef int (*sk_POLICY_MAPPING_compfunc)(const POLICY_MAPPING *const *, const POLICY_MAPPING *const *);

c_typedef void (*sk_POLICY_MAPPING_freefunc)(POLICY_MAPPING *);

c_typedef POLICY_MAPPING * (*sk_POLICY_MAPPING_copyfunc)(const POLICY_MAPPING *);

c_fn static inline void sk_POLICY_MAPPING_freefunc_thunk(OPENSSL_sk_freefunc freefunc_arg, void * ptr) {
  sk_POLICY_MAPPING_freefunc freefunc = (sk_POLICY_MAPPING_freefunc)freefunc_arg;
  freefunc((POLICY_MAPPING *)ptr);
}

c_fn static inline void * sk_POLICY_MAPPING_copyfunc_thunk(OPENSSL_sk_copyfunc copyfunc_arg, const void * ptr) {
  sk_POLICY_MAPPING_copyfunc copyfunc = (sk_POLICY_MAPPING_copyfunc)copyfunc_arg;
  return (void *)copyfunc((const POLICY_MAPPING *)ptr);
}

c_fn static inline int sk_POLICY_MAPPING_cmpfunc_thunk(int (*cmp)(const void *, const void *), const void * a, const void * b) {
  int (*realcmp)(const POLICY_MAPPING *const *, const POLICY_MAPPING *const *) = (int (*)(const POLICY_MAPPING *const *, const POLICY_MAPPING *const *))(cmp);
  const POLICY_MAPPING *const * at = (const POLICY_MAPPING *const *)a;
  const POLICY_MAPPING *const * bt = (const POLICY_MAPPING *const *)b;
  return realcmp(at, bt);
}

c_pp "__attribute__((unused))"
c_fn static inline POLICY_MAPPING * ossl_check_POLICY_MAPPING_type(POLICY_MAPPING * ptr) {
  return ptr;
}

c_pp "__attribute__((unused))"
c_fn static inline const OPENSSL_STACK * ossl_check_const_POLICY_MAPPING_sk_type(const struct stack_st_POLICY_MAPPING * sk) {
  return (const OPENSSL_STACK *)sk;
}

c_pp "__attribute__((unused))"
c_fn static inline OPENSSL_STACK * ossl_check_POLICY_MAPPING_sk_type(struct stack_st_POLICY_MAPPING * sk) {
  return (OPENSSL_STACK *)sk;
}

c_pp "__attribute__((unused))"
c_fn static inline OPENSSL_sk_compfunc ossl_check_POLICY_MAPPING_compfunc_type(sk_POLICY_MAPPING_compfunc cmp) {
  return (OPENSSL_sk_compfunc)cmp;
}

c_pp "__attribute__((unused))"
c_fn static inline OPENSSL_sk_freefunc ossl_check_POLICY_MAPPING_freefunc_type(sk_POLICY_MAPPING_freefunc fr) {
  return (OPENSSL_sk_freefunc)fr;
}

c_typedef struct stack_st_POLICY_MAPPING POLICY_MAPPINGS;

c_proto extern const ASN1_ITEM * POLICY_MAPPING_it(void);

c_proto extern POLICY_MAPPING * POLICY_MAPPING_new(void);

c_proto extern void POLICY_MAPPING_free(POLICY_MAPPING * a);

c_proto extern const ASN1_ITEM * POLICY_MAPPINGS_it(void);

c_proto int X509V3_add_value(const char * name, const char * value, struct stack_st_CONF_VALUE * * extlist);

c_proto static void * v2i_POLICY_MAPPINGS(const X509V3_EXT_METHOD * method, X509V3_CTX * ctx, struct stack_st_CONF_VALUE * nval);

c_proto static struct stack_st_CONF_VALUE * i2v_POLICY_MAPPINGS(const X509V3_EXT_METHOD * method, void * pmps, struct stack_st_CONF_VALUE * extlist);

c_global const X509V3_EXT_METHOD ossl_v3_policy_mappings = {
  747, 0, (POLICY_MAPPINGS_it), 0, 0, 0, 0, 0,
  0, i2v_POLICY_MAPPINGS, v2i_POLICY_MAPPINGS, 0, 0, ((void *)0)
};

c_global static const ASN1_TEMPLATE POLICY_MAPPING_seq_tt[2] = { { (0), (0), __builtin_offsetof(POLICY_MAPPING, issuerDomainPolicy), "issuerDomainPolicy", (ASN1_OBJECT_it) }, { (0), (0), __builtin_offsetof(POLICY_MAPPING, subjectDomainPolicy), "subjectDomainPolicy", (ASN1_OBJECT_it) } };

c_fn const ASN1_ITEM * POLICY_MAPPING_it(void) {
  static const ASN1_ITEM local_it = { 1, 16, POLICY_MAPPING_seq_tt, (sizeof((POLICY_MAPPING_seq_tt))) / (sizeof(ASN1_TEMPLATE)), ((void *)0), (sizeof(POLICY_MAPPING)), "POLICY_MAPPING" };
  return &local_it;
}

c_global static const ASN1_TEMPLATE POLICY_MAPPINGS_item_tt = { ((2 << 1)), (0), 0, "POLICY_MAPPINGS", (POLICY_MAPPING_it) };

c_fn const ASN1_ITEM * POLICY_MAPPINGS_it(void) {
  static const ASN1_ITEM local_it = { 0, -1, &POLICY_MAPPINGS_item_tt, 0, ((void *)0), 0, "POLICY_MAPPINGS" };
  return &local_it;
}

c_fn POLICY_MAPPING * POLICY_MAPPING_new(void) {
  return (POLICY_MAPPING *)ASN1_item_new((POLICY_MAPPING_it()));
}

c_fn void POLICY_MAPPING_free(POLICY_MAPPING * a) {
  ASN1_item_free((ASN1_VALUE *)a, (POLICY_MAPPING_it()));
}

c_fn static struct stack_st_CONF_VALUE * i2v_POLICY_MAPPINGS(const X509V3_EXT_METHOD * method, void * a, struct stack_st_CONF_VALUE * ext_list) {
  POLICY_MAPPINGS * pmaps = a;
  POLICY_MAPPING * pmap;
  int i;
  char obj_tmp1[80];
  char obj_tmp2[80];
  for (i = 0; i < OPENSSL_sk_num(ossl_check_const_POLICY_MAPPING_sk_type(pmaps)); i++) {
    pmap = ((POLICY_MAPPING *)OPENSSL_sk_value(ossl_check_const_POLICY_MAPPING_sk_type(pmaps), (i)));
    i2t_ASN1_OBJECT(obj_tmp1, 80, pmap->issuerDomainPolicy);
    i2t_ASN1_OBJECT(obj_tmp2, 80, pmap->subjectDomainPolicy);
    X509V3_add_value(obj_tmp1, obj_tmp2, &ext_list);
  }
  return ext_list;
}

c_fn static void * v2i_POLICY_MAPPINGS(const X509V3_EXT_METHOD * method, X509V3_CTX * ctx, struct stack_st_CONF_VALUE * nval) {
  POLICY_MAPPING * pmap = ((void *)0);
  ASN1_OBJECT * obj1 = ((void *)0);
  ASN1_OBJECT * obj2 = ((void *)0);
  CONF_VALUE * val;
  POLICY_MAPPINGS * pmaps;
  const int num = OPENSSL_sk_num(ossl_check_const_CONF_VALUE_sk_type(nval));
  int i;
  if ((pmaps = ((struct stack_st_POLICY_MAPPING *)OPENSSL_sk_set_thunks(OPENSSL_sk_set_copy_thunks(OPENSSL_sk_set_cmp_thunks(OPENSSL_sk_new_reserve(ossl_check_POLICY_MAPPING_compfunc_type(((void *)0)), (num)), sk_POLICY_MAPPING_cmpfunc_thunk), sk_POLICY_MAPPING_copyfunc_thunk), sk_POLICY_MAPPING_freefunc_thunk))) == ((void *)0)) {
    (ERR_new(), ERR_set_debug("crypto/x509/v3_pmaps.c", 75, __func__), ERR_set_error)((34), ((15 | (2 << 18L))), ((void *)0));
    return ((void *)0);
  }
  for (i = 0; i < num; i++) {
    val = ((CONF_VALUE *)OPENSSL_sk_value(ossl_check_const_CONF_VALUE_sk_type(nval), (i)));
    if (!val->value || !val->name) {
      (ERR_new(), ERR_set_debug("crypto/x509/v3_pmaps.c", 82, __func__), ERR_set_error)(34, 110, "%s", val->name);
      goto err;
    }
    obj1 = OBJ_txt2obj(val->name, 0);
    obj2 = OBJ_txt2obj(val->value, 0);
    if (!obj1 || !obj2) {
      (ERR_new(), ERR_set_debug("crypto/x509/v3_pmaps.c", 89, __func__), ERR_set_error)(34, 110, "%s", val->name);
      goto err;
    }
    pmap = POLICY_MAPPING_new();
    if (pmap == ((void *)0)) {
      (ERR_new(), ERR_set_debug("crypto/x509/v3_pmaps.c", 95, __func__), ERR_set_error)((34), ((13 | (2 << 18L))), ((void *)0));
      goto err;
    }
    pmap->issuerDomainPolicy = obj1;
    pmap->subjectDomainPolicy = obj2;
    obj1 = obj2 = ((void *)0);
    OPENSSL_sk_push(ossl_check_POLICY_MAPPING_sk_type(pmaps), ossl_check_POLICY_MAPPING_type(pmap));
  }
  return pmaps;
  err:
  ASN1_OBJECT_free(obj1);
  ASN1_OBJECT_free(obj2);
  OPENSSL_sk_pop_free(ossl_check_POLICY_MAPPING_sk_type(pmaps), ossl_check_POLICY_MAPPING_freefunc_type(POLICY_MAPPING_free));
  return ((void *)0);
}

c_tu_end sourceTU

end OpenSSL.CryptoX509.V3Pmaps
