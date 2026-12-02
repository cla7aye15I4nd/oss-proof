import C99.DSL

set_option maxRecDepth 2000000
set_option maxHeartbeats 0

namespace OpenSSL.CryptoEvp.EvpCnf

open C99

c_tu_begin sourceTU "crypto/evp/evp_cnf.c"

c_fwd struct stack_st;

c_typedef struct stack_st OPENSSL_STACK;

c_proto int OPENSSL_sk_num(const OPENSSL_STACK * arg0);

c_proto void * OPENSSL_sk_value(const OPENSSL_STACK * arg0, int arg1);

c_fwd struct bio_st;

c_typedef struct bio_st BIO;

c_fwd struct conf_st;

c_typedef struct conf_st CONF;

c_fwd struct ossl_lib_ctx_st;

c_typedef struct ossl_lib_ctx_st OSSL_LIB_CTX;

c_pp "extern int strcmp(const char *, const char *) __attribute__((nothrow, pure, nonnull(1, 2)));"
c_proto extern int strcmp(const char * __s1, const char * __s2);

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

c_fwd union lh_CONF_VALUE_dummy;

c_union lh_CONF_VALUE_dummy {
  void * d1;
  unsigned long d2;
  int d3;
};

c_struct lhash_st_CONF_VALUE {
  union lh_CONF_VALUE_dummy dummy;
};

c_fwd struct conf_method_st;

c_typedef struct conf_method_st CONF_METHOD;

c_struct conf_method_st {
  const char * name;
  CONF * (*create)(CONF_METHOD *);
  int (*init)(CONF *);
  int (*destroy)(CONF *);
  int (*destroy_data)(CONF *);
  int (*load_bio)(CONF *, BIO *, long *);
  int (*dump)(const CONF *, BIO *);
  int (*is_number)(const CONF *, char);
  int (*to_int)(const CONF *, char);
  int (*load)(CONF *, const char *, long *);
};

c_struct conf_st {
  CONF_METHOD * meth;
  void * meth_data;
  struct lhash_st_CONF_VALUE * data;
  int flag_dollarid;
  int flag_abspath;
  char * includedir;
  OSSL_LIB_CTX * libctx;
};

c_fwd struct conf_imodule_st;

c_typedef struct conf_imodule_st CONF_IMODULE;

c_typedef_fn int conf_init_func(CONF_IMODULE *, const CONF *);

c_typedef_fn void conf_finish_func(CONF_IMODULE *);

c_proto OSSL_LIB_CTX * NCONF_get0_libctx(const CONF * conf);

c_proto struct stack_st_CONF_VALUE * NCONF_get_section(const CONF * conf, const char * section);

c_proto int CONF_module_add(const char * name, conf_init_func * ifunc, conf_finish_func * ffunc);

c_proto const char * CONF_imodule_get_value(const CONF_IMODULE * md);

c_proto int X509V3_get_value_bool(const CONF_VALUE * value, int * asn1_bool);

c_proto int evp_default_properties_enable_fips_int(OSSL_LIB_CTX * libctx, int enable, int loadconfig);

c_proto int evp_set_default_properties_int(OSSL_LIB_CTX * libctx, const char * propq, int loadconfig, int mirrored);

c_fn static int alg_module_init(CONF_IMODULE * md, const CONF * cnf) {
  int i;
  const char * oid_section;
  struct stack_st_CONF_VALUE * sktmp;
  CONF_VALUE * oval;
  ((void)0);
  oid_section = CONF_imodule_get_value(md);
  if ((sktmp = NCONF_get_section(cnf, oid_section)) == ((void *)0)) {
    (ERR_new(), ERR_set_debug("crypto/evp/evp_cnf.c", 33, __func__), ERR_set_error)((6), (165), ((void *)0));
    return 0;
  }
  for (i = 0; i < OPENSSL_sk_num(ossl_check_const_CONF_VALUE_sk_type(sktmp)); i++) {
    oval = ((CONF_VALUE *)OPENSSL_sk_value(ossl_check_const_CONF_VALUE_sk_type(sktmp), (i)));
    if (strcmp(oval->name, "fips_mode") == 0) {
      int m;
      if (!X509V3_get_value_bool(oval, &m))
        return 0;
      if (!evp_default_properties_enable_fips_int(NCONF_get0_libctx((CONF *)cnf), m > 0, 0)) {
        (ERR_new(), ERR_set_debug("crypto/evp/evp_cnf.c", 51, __func__), ERR_set_error)((6), (209), ((void *)0));
        return 0;
      }
    } else
      if (strcmp(oval->name, "default_properties") == 0) {
        if (!evp_set_default_properties_int(NCONF_get0_libctx((CONF *)cnf), oval->value, 0, 0)) {
          (ERR_new(), ERR_set_debug("crypto/evp/evp_cnf.c", 57, __func__), ERR_set_error)((6), (209), ((void *)0));
          return 0;
        }
      } else {
        (ERR_new(), ERR_set_debug("crypto/evp/evp_cnf.c", 61, __func__), ERR_set_error)(6, 169, "name=%s, value=%s", oval->name, oval->value);
        return 0;
      }
  }
  return 1;
}

c_fn void EVP_add_alg_module(void) {
  ((void)0);
  CONF_module_add("alg_section", alg_module_init, 0);
}

c_tu_end sourceTU

end OpenSSL.CryptoEvp.EvpCnf
