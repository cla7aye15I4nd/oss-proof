import C99.DSL

set_option maxRecDepth 2000000
set_option maxHeartbeats 0

namespace OpenSSL.CryptoAsn1.AsnMoid

open C99

c_tu_begin sourceTU "crypto/asn1/asn_moid.c"


c_typedef unsigned long size_t;

c_proto int ossl_ctype_check(int c, unsigned int mask);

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

c_pp "void * CRYPTO_malloc(size_t, const char *, int) __attribute__((malloc));"
c_proto void * CRYPTO_malloc(size_t num, const char * file, int line);

c_proto void CRYPTO_free(void * ptr, const char * file, int line);

c_pp "extern void * memcpy(void *restrict, const void *restrict, size_t) __attribute__((nothrow, nonnull(1, 2)));"
c_proto extern void * memcpy(void * __dest, const void * __src, size_t __n);

c_pp "extern char * strrchr(const char *, int) __attribute__((nothrow, pure, nonnull(1)));"
c_proto extern char * strrchr(const char * __s, int __c);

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

c_proto struct stack_st_CONF_VALUE * NCONF_get_section(const CONF * conf, const char * section);

c_proto int CONF_module_add(const char * name, conf_init_func * ifunc, conf_finish_func * ffunc);

c_proto const char * CONF_imodule_get_value(const CONF_IMODULE * md);

c_proto int OBJ_create(const char * oid, const char * sn, const char * ln);

c_proto static int do_create(const char * value, const char * name);

c_fn static int oid_module_init(CONF_IMODULE * md, const CONF * cnf) {
  int i;
  const char * oid_section;
  struct stack_st_CONF_VALUE * sktmp;
  CONF_VALUE * oval;
  oid_section = CONF_imodule_get_value(md);
  if ((sktmp = NCONF_get_section(cnf, oid_section)) == ((void *)0)) {
    (ERR_new(), ERR_set_debug("crypto/asn1/asn_moid.c", 32, __func__), ERR_set_error)((13), (172), ((void *)0));
    return 0;
  }
  for (i = 0; i < OPENSSL_sk_num(ossl_check_const_CONF_VALUE_sk_type(sktmp)); i++) {
    oval = ((CONF_VALUE *)OPENSSL_sk_value(ossl_check_const_CONF_VALUE_sk_type(sktmp), (i)));
    if (!do_create(oval->value, oval->name)) {
      (ERR_new(), ERR_set_debug("crypto/asn1/asn_moid.c", 38, __func__), ERR_set_error)((13), (171), ((void *)0));
      return 0;
    }
  }
  return 1;
}

c_fn static void oid_module_finish(CONF_IMODULE * md) {
}

c_fn void ASN1_add_oid_module(void) {
  CONF_module_add("oid_section", oid_module_init, oid_module_finish);
}

c_fn static int do_create(const char * value, const char * name) {
  int nid;
  const char * ln;
  const char * ostr;
  const char * p;
  char * lntmp = ((void *)0);
  p = strrchr(value, ',');
  if (p == ((void *)0)) {
    ln = name;
    ostr = value;
  } else
    if (p == value) {
      ln = name;
      ostr = p + 1;
    } else {
      ln = value;
      ostr = p + 1;
      if (*ostr == '\x00')
        return 0;
      while ((ossl_ctype_check((*ostr), 8)))
        ostr++;
      while ((ossl_ctype_check((*ln), 8)))
        ln++;
      p.-;
      while ((ossl_ctype_check((*p), 8))) {
        if (p == ln)
          return 0;
        p.-;
      }
      p++;
      if ((lntmp = CRYPTO_malloc((p - ln) + 1, "crypto/asn1/asn_moid.c", 90)) == ((void *)0))
        return 0;
      memcpy(lntmp, ln, p - ln);
      lntmp[p - ln] = '\x00';
      ln = lntmp;
    }
  nid = OBJ_create(ostr, name, ln);
  CRYPTO_free(lntmp, "crypto/asn1/asn_moid.c", 99);
  return nid != 0;
}

c_tu_end sourceTU

end OpenSSL.CryptoAsn1.AsnMoid
