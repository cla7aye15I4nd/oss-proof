import C99.DSL

set_option maxRecDepth 2000000
set_option maxHeartbeats 0

namespace OpenSSL.ProvidersImplementationsKeymgmt.DsaKmgmt

open C99

c_tu_begin sourceTU "providers/implementations/keymgmt/dsa_kmgmt.c"


c_typedef unsigned long size_t;

c_fwd struct bignum_st;

c_typedef struct bignum_st BIGNUM;

c_fwd struct bn_gencb_st;

c_typedef struct bn_gencb_st BN_GENCB;

c_fwd struct dsa_st;

c_typedef struct dsa_st DSA;

c_fwd struct ossl_lib_ctx_st;

c_typedef struct ossl_lib_ctx_st OSSL_LIB_CTX;

c_fwd struct ossl_dispatch_st;

c_typedef struct ossl_dispatch_st OSSL_DISPATCH;

c_fwd struct ossl_param_st;

c_typedef struct ossl_param_st OSSL_PARAM;

c_fwd struct ossl_param_bld_st;

c_typedef struct ossl_param_bld_st OSSL_PARAM_BLD;

c_fwd struct ossl_core_handle_st;

c_typedef struct ossl_core_handle_st OSSL_CORE_HANDLE;

c_struct ossl_dispatch_st {
  int function_id;
  void (*function)(void);
};

c_struct ossl_param_st {
  const char * key;
  unsigned int data_type;
  void * data;
  size_t data_size;
  size_t return_size;
};

c_typedef_fn int OSSL_CALLBACK(const OSSL_PARAM *, void *);

c_proto int OPENSSL_strcasecmp(const char * s1, const char * s2);

c_pp "void * CRYPTO_zalloc(size_t, const char *, int) __attribute__((malloc));"
c_proto void * CRYPTO_zalloc(size_t num, const char * file, int line);

c_proto void * CRYPTO_memdup(const void * str, size_t siz, const char * file, int line);

c_proto char * CRYPTO_strdup(const char * str, const char * file, int line);

c_proto void CRYPTO_free(void * ptr, const char * file, int line);

c_proto void CRYPTO_clear_free(void * ptr, size_t num, const char * file, int line);

c_proto BN_GENCB * BN_GENCB_new(void);

c_proto void BN_GENCB_free(BN_GENCB * cb);

c_proto void BN_GENCB_set(BN_GENCB * gencb, int (*callback)(int, int, BN_GENCB *), void * cb_arg);

c_proto void * BN_GENCB_get_arg(BN_GENCB * cb);

c_proto int BN_cmp(const BIGNUM * a, const BIGNUM * b);

c_proto int OSSL_PARAM_is_internal_name(const void * ptr);

c_proto const OSSL_PARAM * OSSL_PARAM_locate_const(const OSSL_PARAM * p, const char * key);

c_proto OSSL_PARAM OSSL_PARAM_construct_int(const char * key, int * buf);

c_proto int OSSL_PARAM_get_int(const OSSL_PARAM * p, int * val);

c_proto int OSSL_PARAM_get_size_t(const OSSL_PARAM * p, size_t * val);

c_proto int OSSL_PARAM_set_int(OSSL_PARAM * p, int val);

c_proto int OSSL_PARAM_set_utf8_string(OSSL_PARAM * p, const char * val);

c_proto int OSSL_PARAM_get_octet_ptr(const OSSL_PARAM * p, const void * * val, size_t * used_len);

c_proto void OSSL_PARAM_clear_free(OSSL_PARAM * p);

c_typedef_fn int OSSL_FUNC_core_get_params_fn(const OSSL_CORE_HANDLE *, OSSL_PARAM *);

c_typedef_fn void * OSSL_FUNC_keymgmt_new_fn(void *);

c_typedef_fn void * OSSL_FUNC_keymgmt_new_ex_fn(void *, const OSSL_PARAM *);

c_typedef_fn void * OSSL_FUNC_keymgmt_gen_init_fn(void *, int, const OSSL_PARAM *);

c_typedef_fn int OSSL_FUNC_keymgmt_gen_set_template_fn(void *, void *);

c_typedef_fn int OSSL_FUNC_keymgmt_gen_set_params_fn(void *, const OSSL_PARAM *);

c_typedef_fn const OSSL_PARAM * OSSL_FUNC_keymgmt_gen_settable_params_fn(void *, void *);

c_typedef_fn int OSSL_FUNC_keymgmt_gen_get_params_fn(void *, OSSL_PARAM *);

c_typedef_fn const OSSL_PARAM * OSSL_FUNC_keymgmt_gen_gettable_params_fn(void *, void *);

c_typedef_fn void * OSSL_FUNC_keymgmt_gen_fn(void *, OSSL_CALLBACK *, void *);

c_typedef_fn void OSSL_FUNC_keymgmt_gen_cleanup_fn(void *);

c_typedef_fn void * OSSL_FUNC_keymgmt_load_fn(const void *, size_t);

c_typedef_fn void OSSL_FUNC_keymgmt_free_fn(void *);

c_typedef_fn int OSSL_FUNC_keymgmt_get_params_fn(void *, OSSL_PARAM *);

c_typedef_fn const OSSL_PARAM * OSSL_FUNC_keymgmt_gettable_params_fn(void *);

c_typedef_fn int OSSL_FUNC_keymgmt_has_fn(const void *, int);

c_typedef_fn int OSSL_FUNC_keymgmt_validate_fn(const void *, int, int);

c_typedef_fn int OSSL_FUNC_keymgmt_match_fn(const void *, const void *, int);

c_typedef_fn int OSSL_FUNC_keymgmt_import_fn(void *, int, const OSSL_PARAM *);

c_typedef_fn const OSSL_PARAM * OSSL_FUNC_keymgmt_import_types_fn(int);

c_typedef_fn int OSSL_FUNC_keymgmt_export_fn(void *, int, OSSL_CALLBACK *, void *);

c_typedef_fn const OSSL_PARAM * OSSL_FUNC_keymgmt_export_types_fn(int);

c_typedef_fn void * OSSL_FUNC_keymgmt_dup_fn(const void *, int);

c_global extern const char *const OSSL_GEN_PARAM_iteration;

c_global extern const char *const OSSL_GEN_PARAM_potential;

c_global extern const char *const OSSL_PKEY_PARAM_bits;

c_global extern const char *const OSSL_PKEY_PARAM_default_digest;

c_global extern const char *const OSSL_PKEY_PARAM_ffc_cofactor;

c_global extern const char *const OSSL_PKEY_PARAM_ffc_digest;

c_global extern const char *const OSSL_PKEY_PARAM_ffc_digest_props;

c_global extern const char *const OSSL_PKEY_PARAM_ffc_g;

c_global extern const char *const OSSL_PKEY_PARAM_ffc_gindex;

c_global extern const char *const OSSL_PKEY_PARAM_ffc_h;

c_global extern const char *const OSSL_PKEY_PARAM_ffc_p;

c_global extern const char *const OSSL_PKEY_PARAM_ffc_pbits;

c_global extern const char *const OSSL_PKEY_PARAM_ffc_pcounter;

c_global extern const char *const OSSL_PKEY_PARAM_ffc_q;

c_global extern const char *const OSSL_PKEY_PARAM_ffc_qbits;

c_global extern const char *const OSSL_PKEY_PARAM_ffc_seed;

c_global extern const char *const OSSL_PKEY_PARAM_ffc_type;

c_global extern const char *const OSSL_PKEY_PARAM_max_size;

c_global extern const char *const OSSL_PKEY_PARAM_priv_key;

c_global extern const char *const OSSL_PKEY_PARAM_pub_key;

c_global extern const char *const OSSL_PKEY_PARAM_security_bits;

c_global extern const char *const OSSL_PKEY_PARAM_security_category;

c_fwd struct bio_method_st;

c_typedef struct bio_method_st BIO_METHOD;

c_proto void ERR_new(void);

c_proto void ERR_set_debug(const char * file, int line, const char * func);

c_proto void ERR_set_error(int lib, int reason, const char * fmt, ...);

c_proto int ossl_prov_is_running(void);

c_struct prov_ctx_st {
  const OSSL_CORE_HANDLE * handle;
  OSSL_LIB_CTX * libctx;
  BIO_METHOD * corebiometh;
  OSSL_FUNC_core_get_params_fn * core_get_params;
};

c_typedef struct prov_ctx_st PROV_CTX;

c_proto OSSL_LIB_CTX * ossl_prov_ctx_get0_libctx(PROV_CTX * ctx);

c_proto extern void DSA_free(DSA * r);

c_proto extern int DSA_up_ref(DSA * r);

c_proto extern int DSA_size(const DSA * arg0);

c_proto extern int DSA_bits(const DSA * d);

c_proto extern int DSA_security_bits(const DSA * d);

c_proto extern int DSA_generate_key(DSA * a);

c_proto extern void DSA_get0_key(const DSA * d, const BIGNUM * * pub_key, const BIGNUM * * priv_key);

c_proto extern const BIGNUM * DSA_get0_p(const DSA * d);

c_proto extern const BIGNUM * DSA_get0_g(const DSA * d);

c_proto extern const BIGNUM * DSA_get0_pub_key(const DSA * d);

c_proto extern const BIGNUM * DSA_get0_priv_key(const DSA * d);

c_pp "extern void * memset(void *, int, size_t) __attribute__((nothrow, nonnull(1)));"
c_proto extern void * memset(void * __s, int __c, size_t __n);

c_pp "extern int strcmp(const char *, const char *) __attribute__((nothrow, pure, nonnull(1, 2)));"
c_proto extern int strcmp(const char * __s1, const char * __s2);

c_proto OSSL_PARAM_BLD * OSSL_PARAM_BLD_new(void);

c_proto OSSL_PARAM * OSSL_PARAM_BLD_to_param(OSSL_PARAM_BLD * bld);

c_proto void OSSL_PARAM_BLD_free(OSSL_PARAM_BLD * bld);

c_struct ffc_params_st {
  BIGNUM * p;
  BIGNUM * q;
  BIGNUM * g;
  BIGNUM * j;
  unsigned char * seed;
  size_t seedlen;
  int pcounter;
  int nid;
  int gindex;
  int h;
  unsigned int flags;
  const char * mdname;
  const char * mdprops;
  int keylength;
};

c_typedef struct ffc_params_st FFC_PARAMS;

c_typedef struct {
  OSSL_PARAM * p;
  OSSL_PARAM * q;
  OSSL_PARAM * g;
  OSSL_PARAM * cofactor;
  OSSL_PARAM * g_index;
  OSSL_PARAM * p_counter;
  OSSL_PARAM * h;
  OSSL_PARAM * seed;
  OSSL_PARAM * group_name;
  OSSL_PARAM * validate_pq;
  OSSL_PARAM * validate_g;
  OSSL_PARAM * validate_legacy;
  OSSL_PARAM * digest;
  OSSL_PARAM * propq;
} FFC_OSSL_PARAMS;

c_proto int ossl_ffc_params_set_seed(FFC_PARAMS * params, const unsigned char * seed, size_t seedlen);

c_proto void ossl_ffc_params_set_gindex(FFC_PARAMS * params, int index);

c_proto void ossl_ffc_params_set_pcounter(FFC_PARAMS * params, int index);

c_proto void ossl_ffc_params_set_h(FFC_PARAMS * params, int index);

c_proto void ossl_ffc_params_enable_flags(FFC_PARAMS * params, unsigned int flags, int enable);

c_proto void ossl_ffc_set_digest(FFC_PARAMS * params, const char * alg, const char * props);

c_proto int ossl_ffc_params_copy(FFC_PARAMS * dst, const FFC_PARAMS * src);

c_proto int ossl_ffc_params_cmp(const FFC_PARAMS * a, const FFC_PARAMS * b, int ignore_q);

c_proto int ossl_ffc_params_todata(const FFC_PARAMS * ffc, OSSL_PARAM_BLD * tmpl, const FFC_OSSL_PARAMS * pp);

c_proto DSA * ossl_dsa_new(OSSL_LIB_CTX * libctx);

c_proto OSSL_LIB_CTX * ossl_dsa_get0_libctx(const DSA * d);

c_proto int ossl_dsa_generate_ffc_parameters(DSA * dsa, int type, int pbits, int qbits, BN_GENCB * cb);

c_proto FFC_PARAMS * ossl_dsa_get0_params(DSA * dsa);

c_proto int ossl_dsa_ffc_params_fromdata(DSA * dsa, const OSSL_PARAM * params);

c_proto int ossl_dsa_key_fromdata(DSA * dsa, const OSSL_PARAM * params, int include_private);

c_proto int ossl_dsa_check_params(const DSA * dsa, int checktype, int * ret);

c_proto int ossl_dsa_check_pub_key(const DSA * dsa, const BIGNUM * pub_key, int * ret);

c_proto int ossl_dsa_check_priv_key(const DSA * dsa, const BIGNUM * priv_key, int * ret);

c_proto int ossl_dsa_check_pairwise(const DSA * dsa);

c_proto DSA * ossl_dsa_dup(const DSA * dsa, int selection);

c_proto OSSL_LIB_CTX * ossl_lib_ctx_get_concrete(OSSL_LIB_CTX * ctx);

c_proto int ossl_param_build_set_bn(OSSL_PARAM_BLD * bld, OSSL_PARAM * p, const char * key, const BIGNUM * bn);

c_proto static void * dsa_newdata(void * arg0);

c_proto static void * dsa_newdata_ex(void * arg0, const OSSL_PARAM * arg1);

c_proto static void dsa_freedata(void * arg0);

c_proto static void * dsa_gen_init(void * arg0, int arg1, const OSSL_PARAM * arg2);

c_proto static int dsa_gen_set_template(void * arg0, void * arg1);

c_proto static int dsa_gen_set_params(void * arg0, const OSSL_PARAM * arg1);

c_proto static const OSSL_PARAM * dsa_gen_settable_params(void * arg0, void * arg1);

c_proto static int dsa_gen_get_params(void * arg0, OSSL_PARAM * arg1);

c_proto static const OSSL_PARAM * dsa_gen_gettable_params(void * arg0, void * arg1);

c_proto static void * dsa_gen(void * arg0, OSSL_CALLBACK * arg1, void * arg2);

c_proto static void dsa_gen_cleanup(void * arg0);

c_proto static void * dsa_load(const void * arg0, size_t arg1);

c_proto static int dsa_get_params(void * arg0, OSSL_PARAM * arg1);

c_proto static const OSSL_PARAM * dsa_gettable_params(void * arg0);

c_proto static int dsa_has(const void * arg0, int arg1);

c_proto static int dsa_match(const void * arg0, const void * arg1, int arg2);

c_proto static int dsa_validate(const void * arg0, int arg1, int arg2);

c_proto static int dsa_import(void * arg0, int arg1, const OSSL_PARAM * arg2);

c_proto static const OSSL_PARAM * dsa_import_types(int arg0);

c_proto static int dsa_export(void * arg0, int arg1, OSSL_CALLBACK * arg2, void * arg3);

c_proto static const OSSL_PARAM * dsa_export_types(int arg0);

c_proto static void * dsa_dup(const void * arg0, int arg1);

c_struct dsa_gen_ctx {
  OSSL_LIB_CTX * libctx;
  FFC_PARAMS * ffc_params;
  int selection;
  size_t pbits;
  size_t qbits;
  unsigned char * seed;
  size_t seedlen;
  int gindex;
  int gen_type;
  int pcounter;
  int hindex;
  char * mdname;
  char * mdprops;
  OSSL_CALLBACK * cb;
  void * cbarg;
};

c_struct dh_name2id_st {
  const char * name;
  int id;
};

c_typedef struct dh_name2id_st DSA_GENTYPE_NAME2ID;

c_global static const DSA_GENTYPE_NAME2ID dsatype2id[3] = { { "default", 2 }, { "fips186_4", 0 }, { "fips186_2", 1 } };

c_fn static int dsa_gen_type_name2id(const char * name) {
  size_t i;
  for (i = 0; i < ((sizeof((dsatype2id))) / (sizeof(((dsatype2id)[0])))); ++i) {
    if (OPENSSL_strcasecmp(dsatype2id[i].name, name) == 0)
      return dsatype2id[i].id;
  }
  return -1;
}

c_fn static int dsa_key_todata(DSA * dsa, OSSL_PARAM_BLD * bld, OSSL_PARAM * pubkey, OSSL_PARAM * privkey, int include_private) {
  const BIGNUM * priv = ((void *)0);
  const BIGNUM * pub = ((void *)0);
  if (dsa == ((void *)0))
    return 0;
  DSA_get0_key(dsa, &pub, &priv);
  if (include_private && priv != ((void *)0) && !ossl_param_build_set_bn(bld, privkey, OSSL_PKEY_PARAM_priv_key, priv))
    return 0;
  if (pub != ((void *)0) && !ossl_param_build_set_bn(bld, pubkey, OSSL_PKEY_PARAM_pub_key, pub))
    return 0;
  return 1;
}

c_fn static void * dsa_newdata_ex(void * provctx, const OSSL_PARAM * params) {
  DSA * dsa = ((void *)0);
  OSSL_LIB_CTX * libctx = ossl_prov_ctx_get0_libctx((provctx));
  if (!ossl_prov_is_running())
    return ((void *)0);
  const OSSL_PARAM * p = ((void *)0);
  if (params != ((void *)0))
    p = OSSL_PARAM_locate_const(params, "legacy-object");
  if (p != ((void *)0) && OSSL_PARAM_get_octet_ptr(p, (const void * *)&dsa, ((void *)0)) && dsa != ((void *)0)) {
    if (ossl_lib_ctx_get_concrete(ossl_dsa_get0_libctx(dsa)) != ossl_lib_ctx_get_concrete(libctx))
      dsa = ((void *)0);
    else
      if (!DSA_up_ref(dsa))
        return ((void *)0);
  }
  if (dsa == ((void *)0))
    dsa = ossl_dsa_new(libctx);
  return dsa;
}

c_fn static void * dsa_newdata(void * provctx) {
  return dsa_newdata_ex(provctx, ((void *)0));
}

c_fn static void dsa_freedata(void * keydata) {
  DSA_free(keydata);
}

c_fn static int dsa_has(const void * keydata, int selection) {
  const DSA * dsa = keydata;
  int ok = 1;
  if (!ossl_prov_is_running() || dsa == ((void *)0))
    return 0;
  if ((selection & ((1 | 2) | 4)) == 0)
    return 1;
  if ((selection & 2) != 0)
    ok = ok && (DSA_get0_pub_key(dsa) != ((void *)0));
  if ((selection & 1) != 0)
    ok = ok && (DSA_get0_priv_key(dsa) != ((void *)0));
  if ((selection & 4) != 0)
    ok = ok && (DSA_get0_p(dsa) != ((void *)0) && DSA_get0_g(dsa) != ((void *)0));
  return ok;
}

c_fn static int dsa_match(const void * keydata1, const void * keydata2, int selection) {
  const DSA * dsa1 = keydata1;
  const DSA * dsa2 = keydata2;
  int ok = 1;
  if (!ossl_prov_is_running())
    return 0;
  if ((selection & (1 | 2)) != 0) {
    int key_checked = 0;
    if ((selection & 2) != 0) {
      const BIGNUM * pa = DSA_get0_pub_key(dsa1);
      const BIGNUM * pb = DSA_get0_pub_key(dsa2);
      if (pa != ((void *)0) && pb != ((void *)0)) {
        ok = ok && BN_cmp(pa, pb) == 0;
        key_checked = 1;
      }
    }
    if (!key_checked && (selection & 1) != 0) {
      const BIGNUM * pa = DSA_get0_priv_key(dsa1);
      const BIGNUM * pb = DSA_get0_priv_key(dsa2);
      if (pa != ((void *)0) && pb != ((void *)0)) {
        ok = ok && BN_cmp(pa, pb) == 0;
        key_checked = 1;
      }
    }
    ok = ok && key_checked;
  }
  if ((selection & 4) != 0) {
    FFC_PARAMS * dsaparams1 = ossl_dsa_get0_params((DSA *)dsa1);
    FFC_PARAMS * dsaparams2 = ossl_dsa_get0_params((DSA *)dsa2);
    ok = ok && ossl_ffc_params_cmp(dsaparams1, dsaparams2, 1);
  }
  return ok;
}

c_fn static int dsa_import(void * keydata, int selection, const OSSL_PARAM * params) {
  DSA * dsa = keydata;
  int ok = 1;
  if (!ossl_prov_is_running() || dsa == ((void *)0))
    return 0;
  if ((selection & ((1 | 2) | 4)) == 0)
    return 0;
  ok = ok && ossl_dsa_ffc_params_fromdata(dsa, params);
  if ((selection & (1 | 2)) != 0) {
    int include_private = selection & 1 ? 1 : 0;
    ok = ok && ossl_dsa_key_fromdata(dsa, params, include_private);
  }
  return ok;
}

c_fn static int dsa_export(void * keydata, int selection, OSSL_CALLBACK * param_cb, void * cbarg) {
  DSA * dsa = keydata;
  OSSL_PARAM_BLD * tmpl;
  OSSL_PARAM * params = ((void *)0);
  int ok = 1;
  if (!ossl_prov_is_running() || dsa == ((void *)0))
    return 0;
  if ((selection & ((1 | 2) | 4)) == 0)
    return 0;
  tmpl = OSSL_PARAM_BLD_new();
  if (tmpl == ((void *)0))
    return 0;
  if ((selection & (4 | 128)) != 0)
    ok = ok && ossl_ffc_params_todata(ossl_dsa_get0_params(dsa), tmpl, ((void *)0));
  if ((selection & (1 | 2)) != 0) {
    int include_private = selection & 1 ? 1 : 0;
    ok = ok && dsa_key_todata(dsa, tmpl, ((void *)0), ((void *)0), include_private);
  }
  if (!ok || (params = OSSL_PARAM_BLD_to_param(tmpl)) == ((void *)0)) {
    ok = 0;
    goto err;
  }
  ok = param_cb(params, cbarg);
  OSSL_PARAM_clear_free(params);
  err:
  OSSL_PARAM_BLD_free(tmpl);
  return ok;
}

c_global static const OSSL_PARAM dsa_all_types[11] = {
  { (("p")), (2), ((((void *)0))), ((0)), ((size_t)-1) }, { (("q")), (2), ((((void *)0))), ((0)), ((size_t)-1) }, { (("g")), (2), ((((void *)0))), ((0)), ((size_t)-1) }, { (("j")), (2), ((((void *)0))), ((0)), ((size_t)-1) }, { (("gindex")), (1), ((((void *)0))), ((sizeof(int))), ((size_t)-1) }, { (("pcounter")), (1), ((((void *)0))), ((sizeof(int))), ((size_t)-1) }, { (("hindex")), (1), ((((void *)0))), ((sizeof(int))), ((size_t)-1) }, { (("seed")), (5), ((((void *)0))), (0), ((size_t)-1) },
  { (("pub")), (2), ((((void *)0))), ((0)), ((size_t)-1) }, { (("priv")), (2), ((((void *)0))), ((0)), ((size_t)-1) }, { ((void *)0), 0, ((void *)0), 0, 0 }
};

c_global static const OSSL_PARAM dsa_parameter_types[9] = {
  { (("p")), (2), ((((void *)0))), ((0)), ((size_t)-1) }, { (("q")), (2), ((((void *)0))), ((0)), ((size_t)-1) }, { (("g")), (2), ((((void *)0))), ((0)), ((size_t)-1) }, { (("j")), (2), ((((void *)0))), ((0)), ((size_t)-1) }, { (("gindex")), (1), ((((void *)0))), ((sizeof(int))), ((size_t)-1) }, { (("pcounter")), (1), ((((void *)0))), ((sizeof(int))), ((size_t)-1) }, { (("hindex")), (1), ((((void *)0))), ((sizeof(int))), ((size_t)-1) }, { (("seed")), (5), ((((void *)0))), (0), ((size_t)-1) },
  { ((void *)0), 0, ((void *)0), 0, 0 }
};

c_global static const OSSL_PARAM dsa_key_types[3] = { { (("pub")), (2), ((((void *)0))), ((0)), ((size_t)-1) }, { (("priv")), (2), ((((void *)0))), ((0)), ((size_t)-1) }, { ((void *)0), 0, ((void *)0), 0, 0 } };

c_global static const OSSL_PARAM * dsa_types[4] = { ((void *)0), dsa_parameter_types, dsa_key_types, dsa_all_types };

c_fn static const OSSL_PARAM * dsa_imexport_types(int selection) {
  int type_select = 0;
  if ((selection & (4 | 128)) != 0)
    type_select += 1;
  if ((selection & (1 | 2)) != 0)
    type_select += 2;
  return dsa_types[type_select];
}

c_fn static const OSSL_PARAM * dsa_import_types(int selection) {
  return dsa_imexport_types(selection);
}

c_fn static const OSSL_PARAM * dsa_export_types(int selection) {
  return dsa_imexport_types(selection);
}

c_struct dsa_params_st {
  FFC_OSSL_PARAMS ffp;
  OSSL_PARAM * bits;
  OSSL_PARAM * secbits;
  OSSL_PARAM * maxsize;
  OSSL_PARAM * seccat;
  OSSL_PARAM * digest;
  OSSL_PARAM * privkey;
  OSSL_PARAM * pubkey;
};

c_pp "__attribute__((unused))"
c_global static const OSSL_PARAM dsa_get_params_list[16] = {
  { (("bits")), (1), ((((void *)0))), ((sizeof(int))), ((size_t)-1) }, { (("security-bits")), (1), ((((void *)0))), ((sizeof(int))), ((size_t)-1) }, { (("max-size")), (1), ((((void *)0))), ((sizeof(int))), ((size_t)-1) }, { (("security-category")), (1), ((((void *)0))), ((sizeof(int))), ((size_t)-1) }, { (("default-digest")), (4), ((((void *)0))), (0), ((size_t)-1) }, { (("p")), (2), ((((void *)0))), ((0)), ((size_t)-1) }, { (("q")), (2), ((((void *)0))), ((0)), ((size_t)-1) }, { (("g")), (2), ((((void *)0))), ((0)), ((size_t)-1) },
  { (("j")), (2), ((((void *)0))), ((0)), ((size_t)-1) }, { (("gindex")), (1), ((((void *)0))), ((sizeof(int))), ((size_t)-1) }, { (("pcounter")), (1), ((((void *)0))), ((sizeof(int))), ((size_t)-1) }, { (("hindex")), (1), ((((void *)0))), ((sizeof(int))), ((size_t)-1) }, { (("seed")), (5), ((((void *)0))), (0), ((size_t)-1) }, { (("pub")), (2), ((((void *)0))), ((0)), ((size_t)-1) }, { (("priv")), (2), ((((void *)0))), ((0)), ((size_t)-1) }, { ((void *)0), 0, ((void *)0), 0, 0 }
};

c_pp "__attribute__((unused))"
c_fn static int dsa_get_params_decoder(const OSSL_PARAM * p, struct dsa_params_st * r) {
  const char * s;
  memset(r, 0, (sizeof((*r))));
  if (p != ((void *)0))
    for (; (s = p->key) != ((void *)0); p++) {
      if (OSSL_PARAM_is_internal_name(s))
        switch (s == OSSL_PKEY_PARAM_bits ? 681 : s == OSSL_PKEY_PARAM_default_digest ? 2013 : s == OSSL_PKEY_PARAM_ffc_cofactor ? 4128 : s == OSSL_PKEY_PARAM_ffc_g ? 540 : s == OSSL_PKEY_PARAM_ffc_gindex ? 3893 : s == OSSL_PKEY_PARAM_ffc_h ? 3900 : s == OSSL_PKEY_PARAM_ffc_p ? 3987 : s == OSSL_PKEY_PARAM_ffc_pcounter ? 3636 : s == OSSL_PKEY_PARAM_ffc_q ? 1032 : s == OSSL_PKEY_PARAM_ffc_seed ? 953 : s == OSSL_PKEY_PARAM_max_size ? 3645 : s == OSSL_PKEY_PARAM_priv_key ? 4042 : s == OSSL_PKEY_PARAM_pub_key ? 4055 : s == OSSL_PKEY_PARAM_security_bits ? 2439 : s == OSSL_PKEY_PARAM_security_category ? 1110 : -1) {
        default:
          break;
        case 681:
          goto ossl_pkey_param_bits;
        case 2013:
          goto ossl_pkey_param_default_digest;
        case 4128:
          goto ossl_pkey_param_ffc_cofactor;
        case 540:
          goto ossl_pkey_param_ffc_g;
        case 3893:
          goto ossl_pkey_param_ffc_gindex;
        case 3900:
          goto ossl_pkey_param_ffc_h;
        case 3987:
          goto ossl_pkey_param_ffc_p;
        case 3636:
          goto ossl_pkey_param_ffc_pcounter;
        case 1032:
          goto ossl_pkey_param_ffc_q;
        case 953:
          goto ossl_pkey_param_ffc_seed;
        case 3645:
          goto ossl_pkey_param_max_size;
        case 4042:
          goto ossl_pkey_param_priv_key;
        case 4055:
          goto ossl_pkey_param_pub_key;
        case 2439:
          goto ossl_pkey_param_security_bits;
        case 1110:
          goto ossl_pkey_param_security_category;
        }
      switch (s[0]) {
      default:
        break;
      case 'b':
        if (__builtin_expect(!!(strcmp("its", s + 1) == 0), 1)) {
          ossl_pkey_param_bits:
          if (__builtin_expect(!!(r->bits != ((void *)0)), 0)) {
            (ERR_new(), ERR_set_debug("./providers/implementations/keymgmt/dsa_kmgmt.inc", 129, __func__), ERR_set_error)(57, 252, "param %s is repeated", s);
            return 0;
          }
          r->bits = (OSSL_PARAM *)p;
        }
      break;
      case 'd':
        if (__builtin_expect(!!(strcmp("efault-digest", s + 1) == 0), 1)) {
          ossl_pkey_param_default_digest:
          if (__builtin_expect(!!(r->digest != ((void *)0)), 0)) {
            (ERR_new(), ERR_set_debug("./providers/implementations/keymgmt/dsa_kmgmt.inc", 141, __func__), ERR_set_error)(57, 252, "param %s is repeated", s);
            return 0;
          }
          r->digest = (OSSL_PARAM *)p;
        }
      break;
      case 'g':
        switch (s[1]) {
        default:
          break;
        case 'i':
          if (__builtin_expect(!!(strcmp("ndex", s + 2) == 0), 1)) {
            ossl_pkey_param_ffc_gindex:
            if (__builtin_expect(!!(r->ffp.g_index != ((void *)0)), 0)) {
              (ERR_new(), ERR_set_debug("./providers/implementations/keymgmt/dsa_kmgmt.inc", 157, __func__), ERR_set_error)(57, 252, "param %s is repeated", s);
              return 0;
            }
            r->ffp.g_index = (OSSL_PARAM *)p;
          }
        break;
        case '\x00':
          ossl_pkey_param_ffc_g:
          if (__builtin_expect(!!(r->ffp.g != ((void *)0)), 0)) {
            (ERR_new(), ERR_set_debug("./providers/implementations/keymgmt/dsa_kmgmt.inc", 168, __func__), ERR_set_error)(57, 252, "param %s is repeated", s);
            return 0;
          }
        r->ffp.g = (OSSL_PARAM *)p;
        }
      break;
      case 'h':
        if (__builtin_expect(!!(strcmp("index", s + 1) == 0), 1)) {
          ossl_pkey_param_ffc_h:
          if (__builtin_expect(!!(r->ffp.h != ((void *)0)), 0)) {
            (ERR_new(), ERR_set_debug("./providers/implementations/keymgmt/dsa_kmgmt.inc", 180, __func__), ERR_set_error)(57, 252, "param %s is repeated", s);
            return 0;
          }
          r->ffp.h = (OSSL_PARAM *)p;
        }
      break;
      case 'j':
        switch (s[1]) {
        default:
          break;
        case '\x00':
          ossl_pkey_param_ffc_cofactor:
          if (__builtin_expect(!!(r->ffp.cofactor != ((void *)0)), 0)) {
            (ERR_new(), ERR_set_debug("./providers/implementations/keymgmt/dsa_kmgmt.inc", 195, __func__), ERR_set_error)(57, 252, "param %s is repeated", s);
            return 0;
          }
        r->ffp.cofactor = (OSSL_PARAM *)p;
        }
      break;
      case 'm':
        if (__builtin_expect(!!(strcmp("ax-size", s + 1) == 0), 1)) {
          ossl_pkey_param_max_size:
          if (__builtin_expect(!!(r->maxsize != ((void *)0)), 0)) {
            (ERR_new(), ERR_set_debug("./providers/implementations/keymgmt/dsa_kmgmt.inc", 207, __func__), ERR_set_error)(57, 252, "param %s is repeated", s);
            return 0;
          }
          r->maxsize = (OSSL_PARAM *)p;
        }
      break;
      case 'p':
        switch (s[1]) {
        default:
          break;
        case 'c':
          if (__builtin_expect(!!(strcmp("ounter", s + 2) == 0), 1)) {
            ossl_pkey_param_ffc_pcounter:
            if (__builtin_expect(!!(r->ffp.p_counter != ((void *)0)), 0)) {
              (ERR_new(), ERR_set_debug("./providers/implementations/keymgmt/dsa_kmgmt.inc", 223, __func__), ERR_set_error)(57, 252, "param %s is repeated", s);
              return 0;
            }
            r->ffp.p_counter = (OSSL_PARAM *)p;
          }
        break;
        case 'r':
          if (__builtin_expect(!!(strcmp("iv", s + 2) == 0), 1)) {
            ossl_pkey_param_priv_key:
            if (__builtin_expect(!!(r->privkey != ((void *)0)), 0)) {
              (ERR_new(), ERR_set_debug("./providers/implementations/keymgmt/dsa_kmgmt.inc", 235, __func__), ERR_set_error)(57, 252, "param %s is repeated", s);
              return 0;
            }
            r->privkey = (OSSL_PARAM *)p;
          }
        break;
        case 'u':
          if (__builtin_expect(!!(strcmp("b", s + 2) == 0), 1)) {
            ossl_pkey_param_pub_key:
            if (__builtin_expect(!!(r->pubkey != ((void *)0)), 0)) {
              (ERR_new(), ERR_set_debug("./providers/implementations/keymgmt/dsa_kmgmt.inc", 247, __func__), ERR_set_error)(57, 252, "param %s is repeated", s);
              return 0;
            }
            r->pubkey = (OSSL_PARAM *)p;
          }
        break;
        case '\x00':
          ossl_pkey_param_ffc_p:
          if (__builtin_expect(!!(r->ffp.p != ((void *)0)), 0)) {
            (ERR_new(), ERR_set_debug("./providers/implementations/keymgmt/dsa_kmgmt.inc", 258, __func__), ERR_set_error)(57, 252, "param %s is repeated", s);
            return 0;
          }
        r->ffp.p = (OSSL_PARAM *)p;
        }
      break;
      case 'q':
        switch (s[1]) {
        default:
          break;
        case '\x00':
          ossl_pkey_param_ffc_q:
          if (__builtin_expect(!!(r->ffp.q != ((void *)0)), 0)) {
            (ERR_new(), ERR_set_debug("./providers/implementations/keymgmt/dsa_kmgmt.inc", 273, __func__), ERR_set_error)(57, 252, "param %s is repeated", s);
            return 0;
          }
        r->ffp.q = (OSSL_PARAM *)p;
        }
      break;
      case 's':
        switch (s[1]) {
        default:
          break;
        case 'e':
          switch (s[2]) {
          default:
            break;
          case 'c':
            switch (s[3]) {
            default:
              break;
            case 'u':
              switch (s[4]) {
              default:
                break;
              case 'r':
                switch (s[5]) {
                default:
                  break;
                case 'i':
                  switch (s[6]) {
                  default:
                    break;
                  case 't':
                    switch (s[7]) {
                    default:
                      break;
                    case 'y':
                      switch (s[8]) {
                      default:
                        break;
                      case '-':
                        switch (s[9]) {
                        default:
                          break;
                        case 'b':
                          if (__builtin_expect(!!(strcmp("its", s + 10) == 0), 1)) {
                            ossl_pkey_param_security_bits:
                            if (__builtin_expect(!!(r->secbits != ((void *)0)), 0)) {
                              (ERR_new(), ERR_set_debug("./providers/implementations/keymgmt/dsa_kmgmt.inc", 321, __func__), ERR_set_error)(57, 252, "param %s is repeated", s);
                              return 0;
                            }
                            r->secbits = (OSSL_PARAM *)p;
                          }
                        break;
                        case 'c':
                          if (__builtin_expect(!!(strcmp("ategory", s + 10) == 0), 1)) {
                            ossl_pkey_param_security_category:
                            if (__builtin_expect(!!(r->seccat != ((void *)0)), 0)) {
                              (ERR_new(), ERR_set_debug("./providers/implementations/keymgmt/dsa_kmgmt.inc", 333, __func__), ERR_set_error)(57, 252, "param %s is repeated", s);
                              return 0;
                            }
                            r->seccat = (OSSL_PARAM *)p;
                          }
                        }
                      }
                    }
                  }
                }
              }
            }
          break;
          case 'e':
            if (__builtin_expect(!!(strcmp("d", s + 3) == 0), 1)) {
              ossl_pkey_param_ffc_seed:
              if (__builtin_expect(!!(r->ffp.seed != ((void *)0)), 0)) {
                (ERR_new(), ERR_set_debug("./providers/implementations/keymgmt/dsa_kmgmt.inc", 352, __func__), ERR_set_error)(57, 252, "param %s is repeated", s);
                return 0;
              }
              r->ffp.seed = (OSSL_PARAM *)p;
            }
          }
        }
      }
    }
  return 1;
}

c_pp "__attribute__((unused))"
c_global static const OSSL_PARAM dsa_gen_set_params_list[10] = {
  { (("type")), (4), ((((void *)0))), (0), ((size_t)-1) }, { (("pbits")), (2), ((((void *)0))), ((sizeof(size_t))), ((size_t)-1) }, { (("qbits")), (2), ((((void *)0))), ((sizeof(size_t))), ((size_t)-1) }, { (("digest")), (4), ((((void *)0))), (0), ((size_t)-1) }, { (("properties")), (4), ((((void *)0))), (0), ((size_t)-1) }, { (("gindex")), (1), ((((void *)0))), ((sizeof(int))), ((size_t)-1) }, { (("seed")), (5), ((((void *)0))), (0), ((size_t)-1) }, { (("pcounter")), (1), ((((void *)0))), ((sizeof(int))), ((size_t)-1) },
  { (("hindex")), (1), ((((void *)0))), ((sizeof(int))), ((size_t)-1) }, { ((void *)0), 0, ((void *)0), 0, 0 }
};

c_struct dsa_gen_set_params_st {
  OSSL_PARAM * digest;
  OSSL_PARAM * g_index;
  OSSL_PARAM * h;
  OSSL_PARAM * p_counter;
  OSSL_PARAM * pbits;
  OSSL_PARAM * propq;
  OSSL_PARAM * qbits;
  OSSL_PARAM * seed;
  OSSL_PARAM * type;
};

c_pp "__attribute__((unused))"
c_fn static int dsa_gen_set_params_decoder(const OSSL_PARAM * p, struct dsa_gen_set_params_st * r) {
  const char * s;
  memset(r, 0, (sizeof((*r))));
  if (p != ((void *)0))
    for (; (s = p->key) != ((void *)0); p++) {
      if (OSSL_PARAM_is_internal_name(s))
        switch (s == OSSL_PKEY_PARAM_ffc_digest ? 1366 : s == OSSL_PKEY_PARAM_ffc_digest_props ? 1599 : s == OSSL_PKEY_PARAM_ffc_gindex ? 3893 : s == OSSL_PKEY_PARAM_ffc_h ? 3900 : s == OSSL_PKEY_PARAM_ffc_pbits ? 3971 : s == OSSL_PKEY_PARAM_ffc_pcounter ? 3636 : s == OSSL_PKEY_PARAM_ffc_qbits ? 3977 : s == OSSL_PKEY_PARAM_ffc_seed ? 953 : s == OSSL_PKEY_PARAM_ffc_type ? 188 : -1) {
        default:
          break;
        case 1366:
          goto ossl_pkey_param_ffc_digest;
        case 1599:
          goto ossl_pkey_param_ffc_digest_props;
        case 3893:
          goto ossl_pkey_param_ffc_gindex;
        case 3900:
          goto ossl_pkey_param_ffc_h;
        case 3971:
          goto ossl_pkey_param_ffc_pbits;
        case 3636:
          goto ossl_pkey_param_ffc_pcounter;
        case 3977:
          goto ossl_pkey_param_ffc_qbits;
        case 953:
          goto ossl_pkey_param_ffc_seed;
        case 188:
          goto ossl_pkey_param_ffc_type;
        }
      switch (s[0]) {
      default:
        break;
      case 'd':
        if (__builtin_expect(!!(strcmp("igest", s + 1) == 0), 1)) {
          ossl_pkey_param_ffc_digest:
          if (__builtin_expect(!!(r->digest != ((void *)0)), 0)) {
            (ERR_new(), ERR_set_debug("./providers/implementations/keymgmt/dsa_kmgmt.inc", 459, __func__), ERR_set_error)(57, 252, "param %s is repeated", s);
            return 0;
          }
          r->digest = (OSSL_PARAM *)p;
        }
      break;
      case 'g':
        if (__builtin_expect(!!(strcmp("index", s + 1) == 0), 1)) {
          ossl_pkey_param_ffc_gindex:
          if (__builtin_expect(!!(r->g_index != ((void *)0)), 0)) {
            (ERR_new(), ERR_set_debug("./providers/implementations/keymgmt/dsa_kmgmt.inc", 471, __func__), ERR_set_error)(57, 252, "param %s is repeated", s);
            return 0;
          }
          r->g_index = (OSSL_PARAM *)p;
        }
      break;
      case 'h':
        if (__builtin_expect(!!(strcmp("index", s + 1) == 0), 1)) {
          ossl_pkey_param_ffc_h:
          if (__builtin_expect(!!(r->h != ((void *)0)), 0)) {
            (ERR_new(), ERR_set_debug("./providers/implementations/keymgmt/dsa_kmgmt.inc", 483, __func__), ERR_set_error)(57, 252, "param %s is repeated", s);
            return 0;
          }
          r->h = (OSSL_PARAM *)p;
        }
      break;
      case 'p':
        switch (s[1]) {
        default:
          break;
        case 'b':
          if (__builtin_expect(!!(strcmp("its", s + 2) == 0), 1)) {
            ossl_pkey_param_ffc_pbits:
            if (__builtin_expect(!!(r->pbits != ((void *)0)), 0)) {
              (ERR_new(), ERR_set_debug("./providers/implementations/keymgmt/dsa_kmgmt.inc", 499, __func__), ERR_set_error)(57, 252, "param %s is repeated", s);
              return 0;
            }
            r->pbits = (OSSL_PARAM *)p;
          }
        break;
        case 'c':
          if (__builtin_expect(!!(strcmp("ounter", s + 2) == 0), 1)) {
            ossl_pkey_param_ffc_pcounter:
            if (__builtin_expect(!!(r->p_counter != ((void *)0)), 0)) {
              (ERR_new(), ERR_set_debug("./providers/implementations/keymgmt/dsa_kmgmt.inc", 511, __func__), ERR_set_error)(57, 252, "param %s is repeated", s);
              return 0;
            }
            r->p_counter = (OSSL_PARAM *)p;
          }
        break;
        case 'r':
          if (__builtin_expect(!!(strcmp("operties", s + 2) == 0), 1)) {
            ossl_pkey_param_ffc_digest_props:
            if (__builtin_expect(!!(r->propq != ((void *)0)), 0)) {
              (ERR_new(), ERR_set_debug("./providers/implementations/keymgmt/dsa_kmgmt.inc", 523, __func__), ERR_set_error)(57, 252, "param %s is repeated", s);
              return 0;
            }
            r->propq = (OSSL_PARAM *)p;
          }
        }
      break;
      case 'q':
        if (__builtin_expect(!!(strcmp("bits", s + 1) == 0), 1)) {
          ossl_pkey_param_ffc_qbits:
          if (__builtin_expect(!!(r->qbits != ((void *)0)), 0)) {
            (ERR_new(), ERR_set_debug("./providers/implementations/keymgmt/dsa_kmgmt.inc", 536, __func__), ERR_set_error)(57, 252, "param %s is repeated", s);
            return 0;
          }
          r->qbits = (OSSL_PARAM *)p;
        }
      break;
      case 's':
        switch (s[1]) {
        default:
          break;
        case 'e':
          if (__builtin_expect(!!(strcmp("ed", s + 2) == 0), 1)) {
            ossl_pkey_param_ffc_seed:
            if (__builtin_expect(!!(r->seed != ((void *)0)), 0)) {
              (ERR_new(), ERR_set_debug("./providers/implementations/keymgmt/dsa_kmgmt.inc", 552, __func__), ERR_set_error)(57, 252, "param %s is repeated", s);
              return 0;
            }
            r->seed = (OSSL_PARAM *)p;
          }
        break;
        case 'i':
          break;
        }
      break;
      case 't':
        if (__builtin_expect(!!(strcmp("ype", s + 1) == 0), 1)) {
          ossl_pkey_param_ffc_type:
          if (__builtin_expect(!!(r->type != ((void *)0)), 0)) {
            (ERR_new(), ERR_set_debug("./providers/implementations/keymgmt/dsa_kmgmt.inc", 580, __func__), ERR_set_error)(57, 252, "param %s is repeated", s);
            return 0;
          }
          r->type = (OSSL_PARAM *)p;
        }
      }
    }
  return 1;
}

c_pp "__attribute__((unused))"
c_global static const OSSL_PARAM dsa_gen_get_params_list[1] = { { ((void *)0), 0, ((void *)0), 0, 0 } };

c_struct dsa_gen_get_params_st {
  int dummy;
};

c_pp "__attribute__((unused))"
c_fn static int dsa_gen_get_params_decoder(const OSSL_PARAM * p, struct dsa_gen_get_params_st * r) {
  const char * s;
  memset(r, 0, (sizeof((*r))));
  if (p != ((void *)0))
    for (; (s = p->key) != ((void *)0); p++) {
      if (OSSL_PARAM_is_internal_name(s))
        switch (-1) {
        default:
          break;
        }
      ;
    }
  return 1;
}

c_fn static inline int dsa_get_params(void * key, OSSL_PARAM * params) {
  DSA * dsa = key;
  struct dsa_params_st p;
  if (key == ((void *)0) || !dsa_get_params_decoder(params, &p))
    return 0;
  if (p.bits != ((void *)0) && !OSSL_PARAM_set_int(p.bits, DSA_bits(dsa)))
    return 0;
  if (p.secbits != ((void *)0) && !OSSL_PARAM_set_int(p.secbits, DSA_security_bits(dsa)))
    return 0;
  if (p.maxsize != ((void *)0) && !OSSL_PARAM_set_int(p.maxsize, DSA_size(dsa)))
    return 0;
  if (p.digest != ((void *)0) && !OSSL_PARAM_set_utf8_string(p.digest, "SHA256"))
    return 0;
  if (p.seccat != ((void *)0) && !OSSL_PARAM_set_int(p.seccat, 0))
    return 0;
  return ossl_ffc_params_todata(ossl_dsa_get0_params(dsa), ((void *)0), &p.ffp) && dsa_key_todata(dsa, ((void *)0), p.pubkey, p.privkey, 1);
}

c_fn static const OSSL_PARAM * dsa_gettable_params(void * provctx) {
  return dsa_get_params_list;
}

c_fn static int dsa_validate_domparams(const DSA * dsa, int checktype) {
  int status = 0;
  return ossl_dsa_check_params(dsa, checktype, &status);
}

c_fn static int dsa_validate_public(const DSA * dsa) {
  int status = 0;
  const BIGNUM * pub_key = ((void *)0);
  DSA_get0_key(dsa, &pub_key, ((void *)0));
  if (pub_key == ((void *)0))
    return 0;
  return ossl_dsa_check_pub_key(dsa, pub_key, &status);
}

c_fn static int dsa_validate_private(const DSA * dsa) {
  int status = 0;
  const BIGNUM * priv_key = ((void *)0);
  DSA_get0_key(dsa, ((void *)0), &priv_key);
  if (priv_key == ((void *)0))
    return 0;
  return ossl_dsa_check_priv_key(dsa, priv_key, &status);
}

c_fn static int dsa_validate(const void * keydata, int selection, int checktype) {
  const DSA * dsa = keydata;
  int ok = 1;
  if (!ossl_prov_is_running())
    return 0;
  if ((selection & ((1 | 2) | 4)) == 0)
    return 1;
  if ((selection & 4) != 0)
    ok = ok && dsa_validate_domparams(dsa, checktype);
  if ((selection & 2) != 0)
    ok = ok && dsa_validate_public(dsa);
  if ((selection & 1) != 0)
    ok = ok && dsa_validate_private(dsa);
  if ((selection & (1 | 2)) == (1 | 2))
    ok = ok && ossl_dsa_check_pairwise(dsa);
  return ok;
}

c_fn static void * dsa_gen_init(void * provctx, int selection, const OSSL_PARAM * params) {
  OSSL_LIB_CTX * libctx = ossl_prov_ctx_get0_libctx((provctx));
  struct dsa_gen_ctx * gctx = ((void *)0);
  if (!ossl_prov_is_running() || (selection & ((1 | 2) | 4)) == 0)
    return ((void *)0);
  if ((gctx = CRYPTO_zalloc((sizeof((*gctx))), "providers/implementations/keymgmt/dsa_kmgmt.c", 458)) != ((void *)0)) {
    gctx->selection = selection;
    gctx->libctx = libctx;
    gctx->pbits = 2048;
    gctx->qbits = 224;
    gctx->gen_type = 2;
    gctx->gindex = -1;
    gctx->pcounter = -1;
    gctx->hindex = 0;
  }
  if (!dsa_gen_set_params(gctx, params)) {
    dsa_gen_cleanup(gctx);
    gctx = ((void *)0);
  }
  return gctx;
}

c_fn static int dsa_gen_set_template(void * genctx, void * templ) {
  struct dsa_gen_ctx * gctx = genctx;
  DSA * dsa = templ;
  if (!ossl_prov_is_running() || gctx == ((void *)0) || dsa == ((void *)0))
    return 0;
  gctx->ffc_params = ossl_dsa_get0_params(dsa);
  return 1;
}

c_fn static int dsa_set_gen_seed(struct dsa_gen_ctx * gctx, unsigned char * seed, size_t seedlen) {
  CRYPTO_clear_free(gctx->seed, gctx->seedlen, "providers/implementations/keymgmt/dsa_kmgmt.c", 494);
  gctx->seed = ((void *)0);
  gctx->seedlen = 0;
  if (seed != ((void *)0) && seedlen > 0) {
    gctx->seed = CRYPTO_memdup((seed), seedlen, "providers/implementations/keymgmt/dsa_kmgmt.c", 498);
    if (gctx->seed == ((void *)0))
      return 0;
    gctx->seedlen = seedlen;
  }
  return 1;
}

c_fn static int dsa_gen_set_params(void * genctx, const OSSL_PARAM * params) {
  struct dsa_gen_ctx * gctx = genctx;
  struct dsa_gen_set_params_st p;
  int gen_type = -1;
  if (gctx == ((void *)0) || !dsa_gen_set_params_decoder(params, &p))
    return 0;
  if (!1)
    return 0;
  if (p.type != ((void *)0)) {
    if (p.type->data_type != 4 || ((gen_type = dsa_gen_type_name2id(p.type->data)) == -1)) {
      (ERR_new(), ERR_set_debug("providers/implementations/keymgmt/dsa_kmgmt.c", 522, __func__), ERR_set_error)((57), ((262 | (2 << 18L))), ((void *)0));
      return 0;
    }
    if (gen_type != -1)
      gctx->gen_type = gen_type;
  }
  if (p.g_index != ((void *)0) && !OSSL_PARAM_get_int(p.g_index, &gctx->gindex))
    return 0;
  if (p.p_counter != ((void *)0) && !OSSL_PARAM_get_int(p.p_counter, &gctx->pcounter))
    return 0;
  if (p.h != ((void *)0) && !OSSL_PARAM_get_int(p.h, &gctx->hindex))
    return 0;
  if (p.seed != ((void *)0) && (p.seed->data_type != 5 || !dsa_set_gen_seed(gctx, p.seed->data, p.seed->data_size)))
    return 0;
  if (p.pbits != ((void *)0) && !OSSL_PARAM_get_size_t(p.pbits, &gctx->pbits))
    return 0;
  if (p.qbits != ((void *)0) && !OSSL_PARAM_get_size_t(p.qbits, &gctx->qbits))
    return 0;
  if (p.digest != ((void *)0)) {
    if (p.digest->data_type != 4)
      return 0;
    CRYPTO_free(gctx->mdname, "providers/implementations/keymgmt/dsa_kmgmt.c", 558);
    gctx->mdname = CRYPTO_strdup(p.digest->data, "providers/implementations/keymgmt/dsa_kmgmt.c", 559);
    if (gctx->mdname == ((void *)0))
      return 0;
  }
  if (p.propq != ((void *)0)) {
    if (p.propq->data_type != 4)
      return 0;
    CRYPTO_free(gctx->mdprops, "providers/implementations/keymgmt/dsa_kmgmt.c", 567);
    gctx->mdprops = CRYPTO_strdup(p.propq->data, "providers/implementations/keymgmt/dsa_kmgmt.c", 568);
    if (gctx->mdprops == ((void *)0))
      return 0;
  }
  return 1;
}

c_fn static const OSSL_PARAM * dsa_gen_settable_params(void * genctx, void * provctx) {
  return dsa_gen_set_params_list;
}

c_fn static int dsa_gen_get_params(void * genctx, OSSL_PARAM * params) {
  struct dsa_gen_ctx * gctx = genctx;
  struct dsa_gen_get_params_st p;
  if (gctx == ((void *)0) || !dsa_gen_get_params_decoder(params, &p))
    return 0;
  if (!1)
    return 0;
  return 1;
}

c_fn static const OSSL_PARAM * dsa_gen_gettable_params(void * ctx, void * provctx) {
  return dsa_gen_get_params_list;
}

c_fn static int dsa_gencb(int p, int n, BN_GENCB * cb) {
  struct dsa_gen_ctx * gctx = BN_GENCB_get_arg(cb);
  OSSL_PARAM params[3] = { { ((void *)0), 0, ((void *)0), 0, 0 }, { ((void *)0), 0, ((void *)0), 0, 0 }, { ((void *)0), 0, ((void *)0), 0, 0 } };
  params[0] = OSSL_PARAM_construct_int(OSSL_GEN_PARAM_potential, &p);
  params[1] = OSSL_PARAM_construct_int(OSSL_GEN_PARAM_iteration, &n);
  return gctx->cb(params, gctx->cbarg);
}

c_fn static void * dsa_gen(void * genctx, OSSL_CALLBACK * osslcb, void * cbarg) {
  struct dsa_gen_ctx * gctx = genctx;
  DSA * dsa = ((void *)0);
  BN_GENCB * gencb = ((void *)0);
  int ret = 0;
  FFC_PARAMS * ffc;
  if (!ossl_prov_is_running() || gctx == ((void *)0))
    return ((void *)0);
  dsa = ossl_dsa_new(gctx->libctx);
  if (dsa == ((void *)0))
    return ((void *)0);
  if (gctx->gen_type == 2)
    gctx->gen_type = (gctx->pbits >= 2048 ? 0 : 1);
  if (!__builtin_expect(!!(((gctx->gen_type >= 0) && (gctx->gen_type <= 2)) != 0), 1)) {
    (ERR_new(), ERR_set_debug("providers/implementations/keymgmt/dsa_kmgmt.c", 648, __func__), ERR_set_error)(57, (259 | ((1 << 18L) | (2 << 18L))), "gen_type set to unsupported value %d", gctx->gen_type);
    goto end;
  }
  gctx->cb = osslcb;
  gctx->cbarg = cbarg;
  gencb = BN_GENCB_new();
  if (gencb != ((void *)0))
    BN_GENCB_set(gencb, dsa_gencb, genctx);
  ffc = ossl_dsa_get0_params(dsa);
  if (gctx->ffc_params != ((void *)0) && !ossl_ffc_params_copy(ffc, gctx->ffc_params))
    goto end;
  if (gctx->seed != ((void *)0) && !ossl_ffc_params_set_seed(ffc, gctx->seed, gctx->seedlen))
    goto end;
  if (gctx->gindex != -1) {
    ossl_ffc_params_set_gindex(ffc, gctx->gindex);
    if (gctx->pcounter != -1)
      ossl_ffc_params_set_pcounter(ffc, gctx->pcounter);
  } else
    if (gctx->hindex != 0) {
      ossl_ffc_params_set_h(ffc, gctx->hindex);
    }
  if (gctx->mdname != ((void *)0))
    ossl_ffc_set_digest(ffc, gctx->mdname, gctx->mdprops);
  if ((gctx->selection & 4) != 0) {
    if (ossl_dsa_generate_ffc_parameters(dsa, gctx->gen_type, (int)gctx->pbits, (int)gctx->qbits, gencb) <= 0)
      goto end;
  }
  ossl_ffc_params_enable_flags(ffc, 4, gctx->gen_type == 1);
  if ((gctx->selection & (1 | 2)) != 0) {
    if (ffc->p == ((void *)0) || ffc->q == ((void *)0) || ffc->g == ((void *)0))
      goto end;
    if (DSA_generate_key(dsa) <= 0)
      goto end;
  }
  ret = 1;
  end:
  if (ret <= 0) {
    DSA_free(dsa);
    dsa = ((void *)0);
  }
  BN_GENCB_free(gencb);
  return dsa;
}

c_fn static void dsa_gen_cleanup(void * genctx) {
  struct dsa_gen_ctx * gctx = genctx;
  if (gctx == ((void *)0))
    return;
  CRYPTO_free(gctx->mdname, "providers/implementations/keymgmt/dsa_kmgmt.c", 713);
  CRYPTO_free(gctx->mdprops, "providers/implementations/keymgmt/dsa_kmgmt.c", 714);
  CRYPTO_clear_free(gctx->seed, gctx->seedlen, "providers/implementations/keymgmt/dsa_kmgmt.c", 715);
  CRYPTO_free(gctx, "providers/implementations/keymgmt/dsa_kmgmt.c", 716);
}

c_fn static void * dsa_load(const void * reference, size_t reference_sz) {
  DSA * dsa = ((void *)0);
  if (ossl_prov_is_running() && reference_sz == (sizeof((dsa)))) {
    dsa = *(DSA * *)reference;
    *(DSA * *)reference = ((void *)0);
    return dsa;
  }
  return ((void *)0);
}

c_fn static void * dsa_dup(const void * keydata_from, int selection) {
  if (ossl_prov_is_running())
    return ossl_dsa_dup(keydata_from, selection);
  return ((void *)0);
}

c_global const OSSL_DISPATCH ossl_dsa_keymgmt_functions[23] = {
  { 1, (void (*)(void))dsa_newdata }, { 17, (void (*)(void))dsa_newdata_ex }, { 2, (void (*)(void))dsa_gen_init }, { 3, (void (*)(void))dsa_gen_set_template }, { 4, (void (*)(void))dsa_gen_set_params }, { 5, (void (*)(void))dsa_gen_settable_params }, { 15, (void (*)(void))dsa_gen_get_params }, { 16, (void (*)(void))dsa_gen_gettable_params },
  { 6, (void (*)(void))dsa_gen }, { 7, (void (*)(void))dsa_gen_cleanup }, { 8, (void (*)(void))dsa_load }, { 10, (void (*)(void))dsa_freedata }, { 11, (void (*)(void))dsa_get_params }, { 12, (void (*)(void))dsa_gettable_params }, { 21, (void (*)(void))dsa_has }, { 23, (void (*)(void))dsa_match },
  { 22, (void (*)(void))dsa_validate }, { 40, (void (*)(void))dsa_import }, { 41, (void (*)(void))dsa_import_types }, { 42, (void (*)(void))dsa_export }, { 43, (void (*)(void))dsa_export_types }, { 44, (void (*)(void))dsa_dup }, { 0, ((void *)0) }
};

c_tu_end sourceTU

end OpenSSL.ProvidersImplementationsKeymgmt.DsaKmgmt
