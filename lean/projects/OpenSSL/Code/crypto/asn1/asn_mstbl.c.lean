import C99.DSL

set_option maxRecDepth 2000000
set_option maxHeartbeats 0

namespace OpenSSL.CryptoAsn1.AsnMstbl

open C99

c_tu_begin sourceTU "crypto/asn1/asn_mstbl.c"

c_pp "extern unsigned long strtoul(const char *restrict, char **restrict, int) __attribute__((nothrow, nonnull(1)));"
c_proto extern unsigned long strtoul(const char * __nptr, char * * __endptr, int __base);

c_fwd struct stack_st;

c_typedef struct stack_st OPENSSL_STACK;

c_typedef void (*OPENSSL_sk_freefunc)(void *);

c_proto int OPENSSL_sk_num(const OPENSSL_STACK * arg0);

c_proto void * OPENSSL_sk_value(const OPENSSL_STACK * arg0, int arg1);

c_proto void OPENSSL_sk_pop_free(OPENSSL_STACK * st, OPENSSL_sk_freefunc func);

c_fwd struct bio_st;

c_typedef struct bio_st BIO;

c_fwd struct conf_st;

c_typedef struct conf_st CONF;

c_fwd struct ossl_lib_ctx_st;

c_typedef struct ossl_lib_ctx_st OSSL_LIB_CTX;

c_pp "extern int strcmp(const char *, const char *) __attribute__((nothrow, pure, nonnull(1, 2)));"
c_proto extern int strcmp(const char * __s1, const char * __s2);

c_proto int ASN1_STRING_TABLE_add(int arg0, long arg1, long arg2, unsigned long arg3, unsigned long arg4);

c_proto void ASN1_STRING_TABLE_cleanup(void);

c_proto int ASN1_str2mask(const char * str, unsigned long * pmask);

c_proto void ERR_new(void);

c_proto void ERR_set_debug(const char * file, int line, const char * func);

c_proto void ERR_set_error(int lib, int reason, const char * fmt, ...);

c_typedef struct {
  char * section;
  char * name;
  char * value;
} CONF_VALUE;

c_fwd struct stack_st_CONF_VALUE;

c_typedef void (*sk_CONF_VALUE_freefunc)(CONF_VALUE *);

c_pp "__attribute__((unused))"
c_fn static inline const OPENSSL_STACK * ossl_check_const_CONF_VALUE_sk_type(const struct stack_st_CONF_VALUE * sk) {
  return (const OPENSSL_STACK *)sk;
}

c_pp "__attribute__((unused))"
c_fn static inline OPENSSL_STACK * ossl_check_CONF_VALUE_sk_type(struct stack_st_CONF_VALUE * sk) {
  return (OPENSSL_STACK *)sk;
}

c_pp "__attribute__((unused))"
c_fn static inline OPENSSL_sk_freefunc ossl_check_CONF_VALUE_freefunc_type(sk_CONF_VALUE_freefunc fr) {
  return (OPENSSL_sk_freefunc)fr;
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

c_proto int OBJ_ln2nid(const char * s);

c_proto int OBJ_sn2nid(const char * s);

c_proto void X509V3_conf_free(CONF_VALUE * val);

c_proto struct stack_st_CONF_VALUE * X509V3_parse_list(const char * line);

c_proto static int do_tcreate(const char * value, const char * name);

c_fn static int stbl_module_init(CONF_IMODULE * md, const CONF * cnf) {
  int i;
  const char * stbl_section;
  struct stack_st_CONF_VALUE * sktmp;
  CONF_VALUE * mval;
  stbl_section = CONF_imodule_get_value(md);
  if ((sktmp = NCONF_get_section(cnf, stbl_section)) == ((void *)0)) {
    (ERR_new(), ERR_set_debug("crypto/asn1/asn_mstbl.c", 29, __func__), ERR_set_error)((13), (172), ((void *)0));
    return 0;
  }
  for (i = 0; i < OPENSSL_sk_num(ossl_check_const_CONF_VALUE_sk_type(sktmp)); i++) {
    mval = ((CONF_VALUE *)OPENSSL_sk_value(ossl_check_const_CONF_VALUE_sk_type(sktmp), (i)));
    if (!do_tcreate(mval->value, mval->name)) {
      (ERR_new(), ERR_set_debug("crypto/asn1/asn_mstbl.c", 35, __func__), ERR_set_error)((13), (219), ((void *)0));
      return 0;
    }
  }
  return 1;
}

c_fn static void stbl_module_finish(CONF_IMODULE * md) {
  ASN1_STRING_TABLE_cleanup();
}

c_fn void ASN1_add_stable_module(void) {
  CONF_module_add("stbl_section", stbl_module_init, stbl_module_finish);
}

c_fn static int do_tcreate(const char * value, const char * name) {
  char * eptr;
  int nid;
  int i;
  int rv = 0;
  long tbl_min = -1;
  long tbl_max = -1;
  unsigned long tbl_mask = 0;
  unsigned long tbl_flags = 0;
  struct stack_st_CONF_VALUE * lst = ((void *)0);
  CONF_VALUE * cnf = ((void *)0);
  nid = OBJ_sn2nid(name);
  if (nid == 0)
    nid = OBJ_ln2nid(name);
  if (nid == 0)
    goto err;
  lst = X509V3_parse_list(value);
  if (!lst)
    goto err;
  for (i = 0; i < OPENSSL_sk_num(ossl_check_const_CONF_VALUE_sk_type(lst)); i++) {
    cnf = ((CONF_VALUE *)OPENSSL_sk_value(ossl_check_const_CONF_VALUE_sk_type(lst), (i)));
    if (cnf->value == ((void *)0))
      goto err;
    if (strcmp(cnf->name, "min") == 0) {
      tbl_min = strtoul(cnf->value, &eptr, 0);
      if (*eptr)
        goto err;
    } else
      if (strcmp(cnf->name, "max") == 0) {
        tbl_max = strtoul(cnf->value, &eptr, 0);
        if (*eptr)
          goto err;
      } else
        if (strcmp(cnf->name, "mask") == 0) {
          if (!ASN1_str2mask(cnf->value, &tbl_mask) || !tbl_mask)
            goto err;
        } else
          if (strcmp(cnf->name, "flags") == 0) {
            if (strcmp(cnf->value, "nomask") == 0)
              tbl_flags = 2;
            else
              if (strcmp(cnf->value, "none") == 0)
                tbl_flags = 1;
              else
                goto err;
          } else
            goto err;
  }
  rv = 1;
  err:
  if (rv == 0) {
    if (cnf)
      (ERR_new(), ERR_set_debug("crypto/asn1/asn_mstbl.c", 102, __func__), ERR_set_error)(13, 218, "field=%s, value=%s", cnf->name, cnf->value != ((void *)0) ? cnf->value : value);
    else
      (ERR_new(), ERR_set_debug("crypto/asn1/asn_mstbl.c", 107, __func__), ERR_set_error)(13, 218, "name=%s, value=%s", name, value);
  } else {
    rv = ASN1_STRING_TABLE_add(nid, tbl_min, tbl_max, tbl_mask, tbl_flags);
    if (!rv)
      (ERR_new(), ERR_set_debug("crypto/asn1/asn_mstbl.c", 113, __func__), ERR_set_error)((13), ((13 | (2 << 18L))), ((void *)0));
  }
  OPENSSL_sk_pop_free(ossl_check_CONF_VALUE_sk_type(lst), ossl_check_CONF_VALUE_freefunc_type(X509V3_conf_free));
  return rv;
}

c_tu_end sourceTU

end OpenSSL.CryptoAsn1.AsnMstbl
