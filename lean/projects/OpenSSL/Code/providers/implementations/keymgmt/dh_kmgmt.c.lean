import C99.DSL

set_option maxRecDepth 2000000
set_option maxHeartbeats 0

namespace OpenSSL.ProvidersImplementationsKeymgmt.DhKmgmt

open C99

c_tu_begin sourceTU "providers/implementations/keymgmt/dh_kmgmt.c"


c_typedef unsigned long size_t;

c_pp "extern void * memset(void *, int, size_t) __attribute__((nothrow, nonnull(1)));"
c_proto extern void * memset(void * __s, int __c, size_t __n);

c_pp "extern int strcmp(const char *, const char *) __attribute__((nothrow, pure, nonnull(1, 2)));"
c_proto extern int strcmp(const char * __s1, const char * __s2);

c_fwd struct bignum_st;

c_typedef struct bignum_st BIGNUM;

c_fwd struct bn_gencb_st;

c_typedef struct bn_gencb_st BN_GENCB;

c_fwd struct dh_st;

c_typedef struct dh_st DH;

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

c_proto int OSSL_PARAM_get_octet_ptr(const OSSL_PARAM * p, const void * * val, size_t * used_len);

c_proto void OSSL_PARAM_clear_free(OSSL_PARAM * p);

c_typedef_fn int OSSL_FUNC_core_get_params_fn(const OSSL_CORE_HANDLE *, OSSL_PARAM *);

c_typedef_fn void * OSSL_FUNC_keymgmt_new_fn(void *);

c_typedef_fn void * OSSL_FUNC_keymgmt_new_ex_fn(void *, const OSSL_PARAM *);

c_typedef_fn void * OSSL_FUNC_keymgmt_gen_init_fn(void *, int, const OSSL_PARAM *);

c_typedef_fn int OSSL_FUNC_keymgmt_gen_set_template_fn(void *, void *);

c_typedef_fn int OSSL_FUNC_keymgmt_gen_set_params_fn(void *, const OSSL_PARAM *);

c_typedef_fn const OSSL_PARAM * OSSL_FUNC_keymgmt_gen_settable_params_fn(void *, void *);

c_typedef_fn void * OSSL_FUNC_keymgmt_gen_fn(void *, OSSL_CALLBACK *, void *);

c_typedef_fn void OSSL_FUNC_keymgmt_gen_cleanup_fn(void *);

c_typedef_fn void * OSSL_FUNC_keymgmt_load_fn(const void *, size_t);

c_typedef_fn void OSSL_FUNC_keymgmt_free_fn(void *);

c_typedef_fn int OSSL_FUNC_keymgmt_get_params_fn(void *, OSSL_PARAM *);

c_typedef_fn const OSSL_PARAM * OSSL_FUNC_keymgmt_gettable_params_fn(void *);

c_typedef_fn int OSSL_FUNC_keymgmt_set_params_fn(void *, const OSSL_PARAM *);

c_typedef_fn const OSSL_PARAM * OSSL_FUNC_keymgmt_settable_params_fn(void *);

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

c_global extern const char *const OSSL_PKEY_PARAM_dh_generator;

c_global extern const char *const OSSL_PKEY_PARAM_dh_priv_len;

c_global extern const char *const OSSL_PKEY_PARAM_encoded_public_key;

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

c_global extern const char *const OSSL_PKEY_PARAM_group_name;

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

c_proto extern void DH_free(DH * dh);

c_proto extern int DH_up_ref(DH * dh);

c_proto extern int DH_bits(const DH * dh);

c_proto extern int DH_size(const DH * dh);

c_proto extern int DH_security_bits(const DH * dh);

c_proto extern int DH_generate_parameters_ex(DH * dh, int prime_len, int generator, BN_GENCB * cb);

c_proto extern int DH_check_params_ex(const DH * dh);

c_proto extern int DH_check_ex(const DH * dh);

c_proto extern int DH_check_pub_key_ex(const DH * dh, const BIGNUM * pub_key);

c_proto extern int DH_generate_key(DH * dh);

c_proto extern void DH_get0_key(const DH * dh, const BIGNUM * * pub_key, const BIGNUM * * priv_key);

c_proto extern const BIGNUM * DH_get0_p(const DH * dh);

c_proto extern const BIGNUM * DH_get0_g(const DH * dh);

c_proto extern const BIGNUM * DH_get0_priv_key(const DH * dh);

c_proto extern const BIGNUM * DH_get0_pub_key(const DH * dh);

c_proto extern void DH_clear_flags(DH * dh, int flags);

c_proto extern void DH_set_flags(DH * dh, int flags);

c_proto extern int DH_set_length(DH * dh, long length);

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

c_fwd struct dh_named_group_st;

c_typedef struct dh_named_group_st DH_NAMED_GROUP;

c_proto const DH_NAMED_GROUP * ossl_ffc_name_to_dh_named_group(const char * name);

c_proto int ossl_ffc_named_group_get_uid(const DH_NAMED_GROUP * group);

c_proto DH * ossl_dh_new_by_nid_ex(OSSL_LIB_CTX * libctx, int nid);

c_proto DH * ossl_dh_new_ex(OSSL_LIB_CTX * libctx);

c_proto OSSL_LIB_CTX * ossl_dh_get0_libctx(const DH * dh);

c_proto int ossl_dh_generate_ffc_parameters(DH * dh, int type, int pbits, int qbits, BN_GENCB * cb);

c_proto int ossl_dh_get_named_group_uid_from_size(int pbits);

c_proto int ossl_dh_gen_type_name2id(const char * name, int type);

c_proto int ossl_dh_is_named_safe_prime_group(const DH * dh);

c_proto FFC_PARAMS * ossl_dh_get0_params(DH * dh);

c_proto int ossl_dh_params_fromdata(DH * dh, const OSSL_PARAM * params);

c_proto int ossl_dh_key_fromdata(DH * dh, const OSSL_PARAM * params, int include_private);

c_proto int ossl_dh_params_todata(DH * dh, OSSL_PARAM_BLD * bld, OSSL_PARAM * privlen, const FFC_OSSL_PARAMS * pp);

c_proto int ossl_dh_key_todata(DH * dh, OSSL_PARAM_BLD * bld, OSSL_PARAM * pubkey, OSSL_PARAM * privkey, int include_private);

c_proto int ossl_dh_check_pub_key_partial(const DH * dh, const BIGNUM * pub_key, int * ret);

c_proto int ossl_dh_check_priv_key(const DH * dh, const BIGNUM * priv_key, int * ret);

c_proto int ossl_dh_check_pairwise(const DH * dh, int return_on_null_numbers);

c_proto int ossl_dh_buf2key(DH * key, const unsigned char * buf, size_t len);

c_proto size_t ossl_dh_key2buf(const DH * dh, unsigned char * * pbuf, size_t size, int alloc);

c_proto DH * ossl_dh_dup(const DH * dh, int selection);

c_proto OSSL_LIB_CTX * ossl_lib_ctx_get_concrete(OSSL_LIB_CTX * ctx);

c_proto static void * dh_newdata(void * arg0);

c_proto static void * dh_newdata_ex(void * arg0, const OSSL_PARAM * arg1);

c_proto static void * dhx_newdata(void * arg0);

c_proto static void * dhx_newdata_ex(void * arg0, const OSSL_PARAM * arg1);

c_proto static void dh_freedata(void * arg0);

c_proto static void * dh_gen_init(void * arg0, int arg1, const OSSL_PARAM * arg2);

c_proto static void * dhx_gen_init(void * arg0, int arg1, const OSSL_PARAM * arg2);

c_proto static int dh_gen_set_template(void * arg0, void * arg1);

c_proto static int dh_gen_set_params(void * arg0, const OSSL_PARAM * arg1);

c_proto static const OSSL_PARAM * dh_gen_settable_params(void * arg0, void * arg1);

c_proto static void * dh_gen(void * arg0, OSSL_CALLBACK * arg1, void * arg2);

c_proto static void dh_gen_cleanup(void * arg0);

c_proto static void * dh_load(const void * arg0, size_t arg1);

c_proto static int dh_get_params(void * arg0, OSSL_PARAM * arg1);

c_proto static const OSSL_PARAM * dh_gettable_params(void * arg0);

c_proto static int dh_set_params(void * arg0, const OSSL_PARAM * arg1);

c_proto static const OSSL_PARAM * dh_settable_params(void * arg0);

c_proto static int dh_has(const void * arg0, int arg1);

c_proto static int dh_match(const void * arg0, const void * arg1, int arg2);

c_proto static int dh_validate(const void * arg0, int arg1, int arg2);

c_proto static int dh_import(void * arg0, int arg1, const OSSL_PARAM * arg2);

c_proto static const OSSL_PARAM * dh_import_types(int arg0);

c_proto static int dh_export(void * arg0, int arg1, OSSL_CALLBACK * arg2, void * arg3);

c_proto static const OSSL_PARAM * dh_export_types(int arg0);

c_proto static void * dh_dup(const void * arg0, int arg1);

c_struct dh_gen_ctx {
  OSSL_LIB_CTX * libctx;
  FFC_PARAMS * ffc_params;
  int selection;
  int group_nid;
  size_t pbits;
  size_t qbits;
  unsigned char * seed;
  size_t seedlen;
  int gindex;
  int gen_type;
  int generator;
  int pcounter;
  int hindex;
  int priv_len;
  char * mdname;
  char * mdprops;
  OSSL_CALLBACK * cb;
  void * cbarg;
  int dh_type;
};

c_fn static int dh_gen_type_name2id_w_default(const char * name, int type) {
  if (strcmp(name, "default") == 0) {
    if (type == 4096)
      return 1;
    return 0;
  }
  return ossl_dh_gen_type_name2id(name, type);
}

c_fn static int get_legacy_dh_object(OSSL_LIB_CTX * libctx, DH * * dh, const OSSL_PARAM * params) {
  const OSSL_PARAM * p;
  if (params == ((void *)0))
    return 1;
  p = OSSL_PARAM_locate_const(params, "legacy-object");
  if (p == ((void *)0))
    return 1;
  if (OSSL_PARAM_get_octet_ptr(p, (const void * *)dh, ((void *)0)) && *dh != ((void *)0)) {
    if (ossl_lib_ctx_get_concrete(ossl_dh_get0_libctx(*dh)) != ossl_lib_ctx_get_concrete(libctx)) {
      *dh = ((void *)0);
      return 1;
    }
    if (!DH_up_ref(*dh))
      return 0;
  }
  return 1;
}

c_fn static void * dh_newdata_ex(void * provctx, const OSSL_PARAM * params) {
  DH * dh = ((void *)0);
  if (!ossl_prov_is_running())
    return ((void *)0);
  if (!get_legacy_dh_object(ossl_prov_ctx_get0_libctx((provctx)), &dh, params))
    return ((void *)0);
  if (dh == ((void *)0)) {
    dh = ossl_dh_new_ex(ossl_prov_ctx_get0_libctx((provctx)));
    if (dh != ((void *)0)) {
      DH_clear_flags(dh, 61440);
      DH_set_flags(dh, 0);
    }
  }
  return dh;
}

c_fn static void * dh_newdata(void * provctx) {
  return dh_newdata_ex(provctx, ((void *)0));
}

c_fn static void * dhx_newdata_ex(void * provctx, const OSSL_PARAM * params) {
  DH * dh = ((void *)0);
  if (!ossl_prov_is_running())
    return ((void *)0);
  if (!get_legacy_dh_object(ossl_prov_ctx_get0_libctx((provctx)), &dh, params))
    return ((void *)0);
  if (dh == ((void *)0)) {
    dh = ossl_dh_new_ex(ossl_prov_ctx_get0_libctx((provctx)));
    if (dh != ((void *)0)) {
      DH_clear_flags(dh, 61440);
      DH_set_flags(dh, 4096);
    }
  }
  return dh;
}

c_fn static void * dhx_newdata(void * provctx) {
  return dhx_newdata_ex(provctx, ((void *)0));
}

c_fn static void dh_freedata(void * keydata) {
  DH_free(keydata);
}

c_fn static int dh_has(const void * keydata, int selection) {
  const DH * dh = keydata;
  int ok = 1;
  if (!ossl_prov_is_running() || dh == ((void *)0))
    return 0;
  if ((selection & ((1 | 2) | 4)) == 0)
    return 1;
  if ((selection & 2) != 0)
    ok = ok && (DH_get0_pub_key(dh) != ((void *)0));
  if ((selection & 1) != 0)
    ok = ok && (DH_get0_priv_key(dh) != ((void *)0));
  if ((selection & 4) != 0)
    ok = ok && (DH_get0_p(dh) != ((void *)0) && DH_get0_g(dh) != ((void *)0));
  return ok;
}

c_fn static int dh_match(const void * keydata1, const void * keydata2, int selection) {
  const DH * dh1 = keydata1;
  const DH * dh2 = keydata2;
  int ok = 1;
  if (!ossl_prov_is_running())
    return 0;
  if ((selection & (1 | 2)) != 0) {
    int key_checked = 0;
    if ((selection & 2) != 0) {
      const BIGNUM * pa = DH_get0_pub_key(dh1);
      const BIGNUM * pb = DH_get0_pub_key(dh2);
      if (pa != ((void *)0) && pb != ((void *)0)) {
        ok = ok && BN_cmp(pa, pb) == 0;
        key_checked = 1;
      }
    }
    if (!key_checked && (selection & 1) != 0) {
      const BIGNUM * pa = DH_get0_priv_key(dh1);
      const BIGNUM * pb = DH_get0_priv_key(dh2);
      if (pa != ((void *)0) && pb != ((void *)0)) {
        ok = ok && BN_cmp(pa, pb) == 0;
        key_checked = 1;
      }
    }
    ok = ok && key_checked;
  }
  if ((selection & 4) != 0) {
    FFC_PARAMS * dhparams1 = ossl_dh_get0_params((DH *)dh1);
    FFC_PARAMS * dhparams2 = ossl_dh_get0_params((DH *)dh2);
    ok = ok && ossl_ffc_params_cmp(dhparams1, dhparams2, 1);
  }
  return ok;
}

c_fn static int dh_import(void * keydata, int selection, const OSSL_PARAM * params) {
  DH * dh = keydata;
  int ok = 1;
  if (!ossl_prov_is_running() || dh == ((void *)0))
    return 0;
  if ((selection & ((1 | 2) | 4)) == 0)
    return 0;
  ok = ok && ossl_dh_params_fromdata(dh, params);
  if ((selection & (1 | 2)) != 0) {
    int include_private = selection & 1 ? 1 : 0;
    ok = ok && ossl_dh_key_fromdata(dh, params, include_private);
  }
  return ok;
}

c_fn static int dh_export(void * keydata, int selection, OSSL_CALLBACK * param_cb, void * cbarg) {
  DH * dh = keydata;
  OSSL_PARAM_BLD * tmpl = ((void *)0);
  OSSL_PARAM * params = ((void *)0);
  int ok = 1;
  if (!ossl_prov_is_running() || dh == ((void *)0))
    return 0;
  if ((selection & ((1 | 2) | 4)) == 0)
    return 0;
  tmpl = OSSL_PARAM_BLD_new();
  if (tmpl == ((void *)0))
    return 0;
  if ((selection & (4 | 128)) != 0)
    ok = ok && ossl_dh_params_todata(dh, tmpl, ((void *)0), ((void *)0));
  if ((selection & (1 | 2)) != 0) {
    int include_private = selection & 1 ? 1 : 0;
    ok = ok && ossl_dh_key_todata(dh, tmpl, ((void *)0), ((void *)0), include_private);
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

c_global static const OSSL_PARAM dh_all_types[13] = {
  { (("p")), (2), ((((void *)0))), ((0)), ((size_t)-1) }, { (("q")), (2), ((((void *)0))), ((0)), ((size_t)-1) }, { (("g")), (2), ((((void *)0))), ((0)), ((size_t)-1) }, { (("j")), (2), ((((void *)0))), ((0)), ((size_t)-1) }, { (("gindex")), (1), ((((void *)0))), ((sizeof(int))), ((size_t)-1) }, { (("pcounter")), (1), ((((void *)0))), ((sizeof(int))), ((size_t)-1) }, { (("hindex")), (1), ((((void *)0))), ((sizeof(int))), ((size_t)-1) }, { (("priv_len")), (1), ((((void *)0))), ((sizeof(int))), ((size_t)-1) },
  { (("seed")), (5), ((((void *)0))), (0), ((size_t)-1) }, { (("group")), (4), ((((void *)0))), (0), ((size_t)-1) }, { (("pub")), (2), ((((void *)0))), ((0)), ((size_t)-1) }, { (("priv")), (2), ((((void *)0))), ((0)), ((size_t)-1) }, { ((void *)0), 0, ((void *)0), 0, 0 }
};

c_global static const OSSL_PARAM dh_parameter_types[11] = {
  { (("p")), (2), ((((void *)0))), ((0)), ((size_t)-1) }, { (("q")), (2), ((((void *)0))), ((0)), ((size_t)-1) }, { (("g")), (2), ((((void *)0))), ((0)), ((size_t)-1) }, { (("j")), (2), ((((void *)0))), ((0)), ((size_t)-1) }, { (("gindex")), (1), ((((void *)0))), ((sizeof(int))), ((size_t)-1) }, { (("pcounter")), (1), ((((void *)0))), ((sizeof(int))), ((size_t)-1) }, { (("hindex")), (1), ((((void *)0))), ((sizeof(int))), ((size_t)-1) }, { (("priv_len")), (1), ((((void *)0))), ((sizeof(int))), ((size_t)-1) },
  { (("seed")), (5), ((((void *)0))), (0), ((size_t)-1) }, { (("group")), (4), ((((void *)0))), (0), ((size_t)-1) }, { ((void *)0), 0, ((void *)0), 0, 0 }
};

c_global static const OSSL_PARAM dh_key_types[3] = { { (("pub")), (2), ((((void *)0))), ((0)), ((size_t)-1) }, { (("priv")), (2), ((((void *)0))), ((0)), ((size_t)-1) }, { ((void *)0), 0, ((void *)0), 0, 0 } };

c_global static const OSSL_PARAM * dh_types[4] = { ((void *)0), dh_parameter_types, dh_key_types, dh_all_types };

c_fn static const OSSL_PARAM * dh_imexport_types(int selection) {
  int type_select = 0;
  if ((selection & (4 | 128)) != 0)
    type_select += 1;
  if ((selection & (1 | 2)) != 0)
    type_select += 2;
  return dh_types[type_select];
}

c_fn static const OSSL_PARAM * dh_import_types(int selection) {
  return dh_imexport_types(selection);
}

c_fn static const OSSL_PARAM * dh_export_types(int selection) {
  return dh_imexport_types(selection);
}

c_struct dh_params_st {
  FFC_OSSL_PARAMS ffp;
  OSSL_PARAM * bits;
  OSSL_PARAM * secbits;
  OSSL_PARAM * maxsize;
  OSSL_PARAM * seccat;
  OSSL_PARAM * privkey;
  OSSL_PARAM * privlen;
  OSSL_PARAM * pubkey;
  OSSL_PARAM * encpubkey;
};

c_struct dh_gen_set_params_st {
  OSSL_PARAM * type;
  OSSL_PARAM * group_name;
  OSSL_PARAM * privlen;
  OSSL_PARAM * pbits;
  OSSL_PARAM * qbits;
  OSSL_PARAM * digest;
  OSSL_PARAM * propq;
  OSSL_PARAM * g_index;
  OSSL_PARAM * seed;
  OSSL_PARAM * p_counter;
  OSSL_PARAM * h;
  OSSL_PARAM * generator;
};

c_pp "__attribute__((unused))"
c_global static const OSSL_PARAM dh_get_params_list[18] = {
  { (("bits")), (1), ((((void *)0))), ((sizeof(int))), ((size_t)-1) }, { (("security-bits")), (1), ((((void *)0))), ((sizeof(int))), ((size_t)-1) }, { (("max-size")), (1), ((((void *)0))), ((sizeof(int))), ((size_t)-1) }, { (("security-category")), (1), ((((void *)0))), ((sizeof(int))), ((size_t)-1) }, { (("encoded-pub-key")), (5), ((((void *)0))), (0), ((size_t)-1) }, { (("p")), (2), ((((void *)0))), ((0)), ((size_t)-1) }, { (("q")), (2), ((((void *)0))), ((0)), ((size_t)-1) }, { (("g")), (2), ((((void *)0))), ((0)), ((size_t)-1) },
  { (("j")), (2), ((((void *)0))), ((0)), ((size_t)-1) }, { (("gindex")), (1), ((((void *)0))), ((sizeof(int))), ((size_t)-1) }, { (("pcounter")), (1), ((((void *)0))), ((sizeof(int))), ((size_t)-1) }, { (("hindex")), (1), ((((void *)0))), ((sizeof(int))), ((size_t)-1) }, { (("priv_len")), (1), ((((void *)0))), ((sizeof(int))), ((size_t)-1) }, { (("seed")), (5), ((((void *)0))), (0), ((size_t)-1) }, { (("group")), (4), ((((void *)0))), (0), ((size_t)-1) }, { (("pub")), (2), ((((void *)0))), ((0)), ((size_t)-1) },
  { (("priv")), (2), ((((void *)0))), ((0)), ((size_t)-1) }, { ((void *)0), 0, ((void *)0), 0, 0 }
};

c_pp "__attribute__((unused))"
c_fn static int dh_get_params_decoder(const OSSL_PARAM * p, struct dh_params_st * r) {
  const char * s;
  memset(r, 0, (sizeof((*r))));
  if (p != ((void *)0))
    for (; (s = p->key) != ((void *)0); p++) {
      if (OSSL_PARAM_is_internal_name(s))
        switch (s == OSSL_PKEY_PARAM_bits ? 681 : s == OSSL_PKEY_PARAM_dh_priv_len ? 3618 : s == OSSL_PKEY_PARAM_encoded_public_key ? 1690 : s == OSSL_PKEY_PARAM_ffc_cofactor ? 4128 : s == OSSL_PKEY_PARAM_ffc_g ? 540 : s == OSSL_PKEY_PARAM_ffc_gindex ? 3893 : s == OSSL_PKEY_PARAM_ffc_h ? 3900 : s == OSSL_PKEY_PARAM_ffc_p ? 3987 : s == OSSL_PKEY_PARAM_ffc_pcounter ? 3636 : s == OSSL_PKEY_PARAM_ffc_q ? 1032 : s == OSSL_PKEY_PARAM_ffc_seed ? 953 : s == OSSL_PKEY_PARAM_group_name ? 3983 : s == OSSL_PKEY_PARAM_max_size ? 3645 : s == OSSL_PKEY_PARAM_priv_key ? 4042 : s == OSSL_PKEY_PARAM_pub_key ? 4055 : s == OSSL_PKEY_PARAM_security_bits ? 2439 : s == OSSL_PKEY_PARAM_security_category ? 1110 : -1) {
        default:
          break;
        case 681:
          goto ossl_pkey_param_bits;
        case 3618:
          goto ossl_pkey_param_dh_priv_len;
        case 1690:
          goto ossl_pkey_param_encoded_public_key;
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
        case 3983:
          goto ossl_pkey_param_group_name;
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
            (ERR_new(), ERR_set_debug("./providers/implementations/keymgmt/dh_kmgmt.inc", 139, __func__), ERR_set_error)(57, 252, "param %s is repeated", s);
            return 0;
          }
          r->bits = (OSSL_PARAM *)p;
        }
      break;
      case 'e':
        if (__builtin_expect(!!(strcmp("ncoded-pub-key", s + 1) == 0), 1)) {
          ossl_pkey_param_encoded_public_key:
          if (__builtin_expect(!!(r->encpubkey != ((void *)0)), 0)) {
            (ERR_new(), ERR_set_debug("./providers/implementations/keymgmt/dh_kmgmt.inc", 151, __func__), ERR_set_error)(57, 252, "param %s is repeated", s);
            return 0;
          }
          r->encpubkey = (OSSL_PARAM *)p;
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
              (ERR_new(), ERR_set_debug("./providers/implementations/keymgmt/dh_kmgmt.inc", 167, __func__), ERR_set_error)(57, 252, "param %s is repeated", s);
              return 0;
            }
            r->ffp.g_index = (OSSL_PARAM *)p;
          }
        break;
        case 'r':
          if (__builtin_expect(!!(strcmp("oup", s + 2) == 0), 1)) {
            ossl_pkey_param_group_name:
            if (__builtin_expect(!!(r->ffp.group_name != ((void *)0)), 0)) {
              (ERR_new(), ERR_set_debug("./providers/implementations/keymgmt/dh_kmgmt.inc", 179, __func__), ERR_set_error)(57, 252, "param %s is repeated", s);
              return 0;
            }
            r->ffp.group_name = (OSSL_PARAM *)p;
          }
        break;
        case '\x00':
          ossl_pkey_param_ffc_g:
          if (__builtin_expect(!!(r->ffp.g != ((void *)0)), 0)) {
            (ERR_new(), ERR_set_debug("./providers/implementations/keymgmt/dh_kmgmt.inc", 190, __func__), ERR_set_error)(57, 252, "param %s is repeated", s);
            return 0;
          }
        r->ffp.g = (OSSL_PARAM *)p;
        }
      break;
      case 'h':
        if (__builtin_expect(!!(strcmp("index", s + 1) == 0), 1)) {
          ossl_pkey_param_ffc_h:
          if (__builtin_expect(!!(r->ffp.h != ((void *)0)), 0)) {
            (ERR_new(), ERR_set_debug("./providers/implementations/keymgmt/dh_kmgmt.inc", 202, __func__), ERR_set_error)(57, 252, "param %s is repeated", s);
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
            (ERR_new(), ERR_set_debug("./providers/implementations/keymgmt/dh_kmgmt.inc", 217, __func__), ERR_set_error)(57, 252, "param %s is repeated", s);
            return 0;
          }
        r->ffp.cofactor = (OSSL_PARAM *)p;
        }
      break;
      case 'm':
        if (__builtin_expect(!!(strcmp("ax-size", s + 1) == 0), 1)) {
          ossl_pkey_param_max_size:
          if (__builtin_expect(!!(r->maxsize != ((void *)0)), 0)) {
            (ERR_new(), ERR_set_debug("./providers/implementations/keymgmt/dh_kmgmt.inc", 229, __func__), ERR_set_error)(57, 252, "param %s is repeated", s);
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
              (ERR_new(), ERR_set_debug("./providers/implementations/keymgmt/dh_kmgmt.inc", 245, __func__), ERR_set_error)(57, 252, "param %s is repeated", s);
              return 0;
            }
            r->ffp.p_counter = (OSSL_PARAM *)p;
          }
        break;
        case 'r':
          switch (s[2]) {
          default:
            break;
          case 'i':
            switch (s[3]) {
            default:
              break;
            case 'v':
              switch (s[4]) {
              default:
                break;
              case '_':
                if (__builtin_expect(!!(strcmp("len", s + 5) == 0), 1)) {
                  ossl_pkey_param_dh_priv_len:
                  if (__builtin_expect(!!(r->privlen != ((void *)0)), 0)) {
                    (ERR_new(), ERR_set_debug("./providers/implementations/keymgmt/dh_kmgmt.inc", 269, __func__), ERR_set_error)(57, 252, "param %s is repeated", s);
                    return 0;
                  }
                  r->privlen = (OSSL_PARAM *)p;
                }
              break;
              case '\x00':
                ossl_pkey_param_priv_key:
                if (__builtin_expect(!!(r->privkey != ((void *)0)), 0)) {
                  (ERR_new(), ERR_set_debug("./providers/implementations/keymgmt/dh_kmgmt.inc", 280, __func__), ERR_set_error)(57, 252, "param %s is repeated", s);
                  return 0;
                }
              r->privkey = (OSSL_PARAM *)p;
              }
            }
          }
        break;
        case 'u':
          if (__builtin_expect(!!(strcmp("b", s + 2) == 0), 1)) {
            ossl_pkey_param_pub_key:
            if (__builtin_expect(!!(r->pubkey != ((void *)0)), 0)) {
              (ERR_new(), ERR_set_debug("./providers/implementations/keymgmt/dh_kmgmt.inc", 294, __func__), ERR_set_error)(57, 252, "param %s is repeated", s);
              return 0;
            }
            r->pubkey = (OSSL_PARAM *)p;
          }
        break;
        case '\x00':
          ossl_pkey_param_ffc_p:
          if (__builtin_expect(!!(r->ffp.p != ((void *)0)), 0)) {
            (ERR_new(), ERR_set_debug("./providers/implementations/keymgmt/dh_kmgmt.inc", 305, __func__), ERR_set_error)(57, 252, "param %s is repeated", s);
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
            (ERR_new(), ERR_set_debug("./providers/implementations/keymgmt/dh_kmgmt.inc", 320, __func__), ERR_set_error)(57, 252, "param %s is repeated", s);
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
                              (ERR_new(), ERR_set_debug("./providers/implementations/keymgmt/dh_kmgmt.inc", 368, __func__), ERR_set_error)(57, 252, "param %s is repeated", s);
                              return 0;
                            }
                            r->secbits = (OSSL_PARAM *)p;
                          }
                        break;
                        case 'c':
                          if (__builtin_expect(!!(strcmp("ategory", s + 10) == 0), 1)) {
                            ossl_pkey_param_security_category:
                            if (__builtin_expect(!!(r->seccat != ((void *)0)), 0)) {
                              (ERR_new(), ERR_set_debug("./providers/implementations/keymgmt/dh_kmgmt.inc", 380, __func__), ERR_set_error)(57, 252, "param %s is repeated", s);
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
                (ERR_new(), ERR_set_debug("./providers/implementations/keymgmt/dh_kmgmt.inc", 399, __func__), ERR_set_error)(57, 252, "param %s is repeated", s);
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
c_global static const OSSL_PARAM dh_set_params_list[2] = { { (("encoded-pub-key")), (5), ((((void *)0))), (0), ((size_t)-1) }, { ((void *)0), 0, ((void *)0), 0, 0 } };

c_struct dh_set_params_st {
  OSSL_PARAM * encpubkey;
};

c_pp "__attribute__((unused))"
c_fn static int dh_set_params_decoder(const OSSL_PARAM * p, struct dh_set_params_st * r) {
  const char * s;
  memset(r, 0, (sizeof((*r))));
  if (p != ((void *)0))
    for (; (s = p->key) != ((void *)0); p++) {
      if (OSSL_PARAM_is_internal_name(s))
        switch (s == OSSL_PKEY_PARAM_encoded_public_key ? 1690 : -1) {
        default:
          break;
        case 1690:
          goto ossl_pkey_param_encoded_public_key;
        }
      if (__builtin_expect(!!(strcmp("encoded-pub-key", s + 0) == 0), 1)) {
        ossl_pkey_param_encoded_public_key:
        if (__builtin_expect(!!(r->encpubkey != ((void *)0)), 0)) {
          (ERR_new(), ERR_set_debug("./providers/implementations/keymgmt/dh_kmgmt.inc", 449, __func__), ERR_set_error)(57, 252, "param %s is repeated", s);
          return 0;
        }
        r->encpubkey = (OSSL_PARAM *)p;
      }
    }
  return 1;
}

c_pp "__attribute__((unused))"
c_global static const OSSL_PARAM dhx_gen_set_params_list[12] = {
  { (("type")), (4), ((((void *)0))), (0), ((size_t)-1) }, { (("group")), (4), ((((void *)0))), (0), ((size_t)-1) }, { (("priv_len")), (1), ((((void *)0))), ((sizeof(int))), ((size_t)-1) }, { (("pbits")), (2), ((((void *)0))), ((sizeof(size_t))), ((size_t)-1) }, { (("qbits")), (2), ((((void *)0))), ((sizeof(size_t))), ((size_t)-1) }, { (("digest")), (4), ((((void *)0))), (0), ((size_t)-1) }, { (("properties")), (4), ((((void *)0))), (0), ((size_t)-1) }, { (("gindex")), (1), ((((void *)0))), ((sizeof(int))), ((size_t)-1) },
  { (("seed")), (5), ((((void *)0))), (0), ((size_t)-1) }, { (("pcounter")), (1), ((((void *)0))), ((sizeof(int))), ((size_t)-1) }, { (("hindex")), (1), ((((void *)0))), ((sizeof(int))), ((size_t)-1) }, { ((void *)0), 0, ((void *)0), 0, 0 }
};

c_pp "__attribute__((unused))"
c_fn static int dhx_gen_set_params_decoder(const OSSL_PARAM * p, struct dh_gen_set_params_st * r) {
  const char * s;
  memset(r, 0, (sizeof((*r))));
  if (p != ((void *)0))
    for (; (s = p->key) != ((void *)0); p++) {
      if (OSSL_PARAM_is_internal_name(s))
        switch (s == OSSL_PKEY_PARAM_dh_generator ? 726 : s == OSSL_PKEY_PARAM_dh_priv_len ? 3618 : s == OSSL_PKEY_PARAM_ffc_digest ? 1366 : s == OSSL_PKEY_PARAM_ffc_digest_props ? 1599 : s == OSSL_PKEY_PARAM_ffc_gindex ? 3893 : s == OSSL_PKEY_PARAM_ffc_h ? 3900 : s == OSSL_PKEY_PARAM_ffc_pbits ? 3971 : s == OSSL_PKEY_PARAM_ffc_pcounter ? 3636 : s == OSSL_PKEY_PARAM_ffc_qbits ? 3977 : s == OSSL_PKEY_PARAM_ffc_seed ? 953 : s == OSSL_PKEY_PARAM_ffc_type ? 188 : s == OSSL_PKEY_PARAM_group_name ? 3983 : -1) {
        default:
          break;
        case 726:
          goto ossl_pkey_param_dh_generator;
        case 3618:
          goto ossl_pkey_param_dh_priv_len;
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
        case 3983:
          goto ossl_pkey_param_group_name;
        }
      switch (s[0]) {
      default:
        break;
      case 'd':
        if (__builtin_expect(!!(strcmp("igest", s + 1) == 0), 1)) {
          ossl_pkey_param_ffc_digest:
          if (__builtin_expect(!!(r->digest != ((void *)0)), 0)) {
            (ERR_new(), ERR_set_debug("./providers/implementations/keymgmt/dh_kmgmt.inc", 553, __func__), ERR_set_error)(57, 252, "param %s is repeated", s);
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
            if (__builtin_expect(!!(r->g_index != ((void *)0)), 0)) {
              (ERR_new(), ERR_set_debug("./providers/implementations/keymgmt/dh_kmgmt.inc", 569, __func__), ERR_set_error)(57, 252, "param %s is repeated", s);
              return 0;
            }
            r->g_index = (OSSL_PARAM *)p;
          }
        break;
        case 'r':
          if (__builtin_expect(!!(strcmp("oup", s + 2) == 0), 1)) {
            ossl_pkey_param_group_name:
            if (__builtin_expect(!!(r->group_name != ((void *)0)), 0)) {
              (ERR_new(), ERR_set_debug("./providers/implementations/keymgmt/dh_kmgmt.inc", 581, __func__), ERR_set_error)(57, 252, "param %s is repeated", s);
              return 0;
            }
            r->group_name = (OSSL_PARAM *)p;
          }
        }
      break;
      case 'h':
        if (__builtin_expect(!!(strcmp("index", s + 1) == 0), 1)) {
          ossl_pkey_param_ffc_h:
          if (__builtin_expect(!!(r->h != ((void *)0)), 0)) {
            (ERR_new(), ERR_set_debug("./providers/implementations/keymgmt/dh_kmgmt.inc", 594, __func__), ERR_set_error)(57, 252, "param %s is repeated", s);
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
              (ERR_new(), ERR_set_debug("./providers/implementations/keymgmt/dh_kmgmt.inc", 610, __func__), ERR_set_error)(57, 252, "param %s is repeated", s);
              return 0;
            }
            r->pbits = (OSSL_PARAM *)p;
          }
        break;
        case 'c':
          if (__builtin_expect(!!(strcmp("ounter", s + 2) == 0), 1)) {
            ossl_pkey_param_ffc_pcounter:
            if (__builtin_expect(!!(r->p_counter != ((void *)0)), 0)) {
              (ERR_new(), ERR_set_debug("./providers/implementations/keymgmt/dh_kmgmt.inc", 622, __func__), ERR_set_error)(57, 252, "param %s is repeated", s);
              return 0;
            }
            r->p_counter = (OSSL_PARAM *)p;
          }
        break;
        case 'r':
          switch (s[2]) {
          default:
            break;
          case 'i':
            if (__builtin_expect(!!(strcmp("v_len", s + 3) == 0), 1)) {
              ossl_pkey_param_dh_priv_len:
              if (__builtin_expect(!!(r->privlen != ((void *)0)), 0)) {
                (ERR_new(), ERR_set_debug("./providers/implementations/keymgmt/dh_kmgmt.inc", 638, __func__), ERR_set_error)(57, 252, "param %s is repeated", s);
                return 0;
              }
              r->privlen = (OSSL_PARAM *)p;
            }
          break;
          case 'o':
            if (__builtin_expect(!!(strcmp("perties", s + 3) == 0), 1)) {
              ossl_pkey_param_ffc_digest_props:
              if (__builtin_expect(!!(r->propq != ((void *)0)), 0)) {
                (ERR_new(), ERR_set_debug("./providers/implementations/keymgmt/dh_kmgmt.inc", 650, __func__), ERR_set_error)(57, 252, "param %s is repeated", s);
                return 0;
              }
              r->propq = (OSSL_PARAM *)p;
            }
          }
        }
      break;
      case 'q':
        if (__builtin_expect(!!(strcmp("bits", s + 1) == 0), 1)) {
          ossl_pkey_param_ffc_qbits:
          if (__builtin_expect(!!(r->qbits != ((void *)0)), 0)) {
            (ERR_new(), ERR_set_debug("./providers/implementations/keymgmt/dh_kmgmt.inc", 664, __func__), ERR_set_error)(57, 252, "param %s is repeated", s);
            return 0;
          }
          r->qbits = (OSSL_PARAM *)p;
        }
      break;
      case 's':
        switch (s[1]) {
        default:
          break;
        case 'a':
          if (__builtin_expect(!!(strcmp("feprime-generator", s + 2) == 0), 1)) {
            ossl_pkey_param_dh_generator:
            (ERR_new(), ERR_set_debug("./providers/implementations/keymgmt/dh_kmgmt.inc", 679, __func__), ERR_set_error)(57, (268 | (2 << 18L)), "param %s is unsupported", s);
            return 0;
          }
        break;
        case 'e':
          if (__builtin_expect(!!(strcmp("ed", s + 2) == 0), 1)) {
            ossl_pkey_param_ffc_seed:
            if (__builtin_expect(!!(r->seed != ((void *)0)), 0)) {
              (ERR_new(), ERR_set_debug("./providers/implementations/keymgmt/dh_kmgmt.inc", 689, __func__), ERR_set_error)(57, 252, "param %s is repeated", s);
              return 0;
            }
            r->seed = (OSSL_PARAM *)p;
          }
        }
      break;
      case 't':
        if (__builtin_expect(!!(strcmp("ype", s + 1) == 0), 1)) {
          ossl_pkey_param_ffc_type:
          if (__builtin_expect(!!(r->type != ((void *)0)), 0)) {
            (ERR_new(), ERR_set_debug("./providers/implementations/keymgmt/dh_kmgmt.inc", 702, __func__), ERR_set_error)(57, 252, "param %s is repeated", s);
            return 0;
          }
          r->type = (OSSL_PARAM *)p;
        }
      }
    }
  return 1;
}

c_pp "__attribute__((unused))"
c_global static const OSSL_PARAM dh_gen_set_params_list[6] = { { (("type")), (4), ((((void *)0))), (0), ((size_t)-1) }, { (("group")), (4), ((((void *)0))), (0), ((size_t)-1) }, { (("priv_len")), (1), ((((void *)0))), ((sizeof(int))), ((size_t)-1) }, { (("pbits")), (2), ((((void *)0))), ((sizeof(size_t))), ((size_t)-1) }, { (("safeprime-generator")), (1), ((((void *)0))), ((sizeof(int))), ((size_t)-1) }, { ((void *)0), 0, ((void *)0), 0, 0 } };

c_pp "__attribute__((unused))"
c_fn static int dh_gen_set_params_decoder(const OSSL_PARAM * p, struct dh_gen_set_params_st * r) {
  const char * s;
  memset(r, 0, (sizeof((*r))));
  if (p != ((void *)0))
    for (; (s = p->key) != ((void *)0); p++) {
      if (OSSL_PARAM_is_internal_name(s))
        switch (s == OSSL_PKEY_PARAM_dh_generator ? 726 : s == OSSL_PKEY_PARAM_dh_priv_len ? 3618 : s == OSSL_PKEY_PARAM_ffc_digest ? 1366 : s == OSSL_PKEY_PARAM_ffc_digest_props ? 1599 : s == OSSL_PKEY_PARAM_ffc_gindex ? 3893 : s == OSSL_PKEY_PARAM_ffc_h ? 3900 : s == OSSL_PKEY_PARAM_ffc_pbits ? 3971 : s == OSSL_PKEY_PARAM_ffc_pcounter ? 3636 : s == OSSL_PKEY_PARAM_ffc_qbits ? 3977 : s == OSSL_PKEY_PARAM_ffc_seed ? 953 : s == OSSL_PKEY_PARAM_ffc_type ? 188 : s == OSSL_PKEY_PARAM_group_name ? 3983 : -1) {
        default:
          break;
        case 726:
          goto ossl_pkey_param_dh_generator;
        case 3618:
          goto ossl_pkey_param_dh_priv_len;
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
        case 3983:
          goto ossl_pkey_param_group_name;
        }
      switch (s[0]) {
      default:
        break;
      case 'd':
        if (__builtin_expect(!!(strcmp("igest", s + 1) == 0), 1)) {
          ossl_pkey_param_ffc_digest:
          (ERR_new(), ERR_set_debug("./providers/implementations/keymgmt/dh_kmgmt.inc", 794, __func__), ERR_set_error)(57, (268 | (2 << 18L)), "param %s is unsupported", s);
          return 0;
        }
      break;
      case 'g':
        switch (s[1]) {
        default:
          break;
        case 'i':
          if (__builtin_expect(!!(strcmp("ndex", s + 2) == 0), 1)) {
            ossl_pkey_param_ffc_gindex:
            (ERR_new(), ERR_set_debug("./providers/implementations/keymgmt/dh_kmgmt.inc", 807, __func__), ERR_set_error)(57, (268 | (2 << 18L)), "param %s is unsupported", s);
            return 0;
          }
        break;
        case 'r':
          if (__builtin_expect(!!(strcmp("oup", s + 2) == 0), 1)) {
            ossl_pkey_param_group_name:
            if (__builtin_expect(!!(r->group_name != ((void *)0)), 0)) {
              (ERR_new(), ERR_set_debug("./providers/implementations/keymgmt/dh_kmgmt.inc", 817, __func__), ERR_set_error)(57, 252, "param %s is repeated", s);
              return 0;
            }
            r->group_name = (OSSL_PARAM *)p;
          }
        }
      break;
      case 'h':
        if (__builtin_expect(!!(strcmp("index", s + 1) == 0), 1)) {
          ossl_pkey_param_ffc_h:
          (ERR_new(), ERR_set_debug("./providers/implementations/keymgmt/dh_kmgmt.inc", 829, __func__), ERR_set_error)(57, (268 | (2 << 18L)), "param %s is unsupported", s);
          return 0;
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
              (ERR_new(), ERR_set_debug("./providers/implementations/keymgmt/dh_kmgmt.inc", 843, __func__), ERR_set_error)(57, 252, "param %s is repeated", s);
              return 0;
            }
            r->pbits = (OSSL_PARAM *)p;
          }
        break;
        case 'c':
          if (__builtin_expect(!!(strcmp("ounter", s + 2) == 0), 1)) {
            ossl_pkey_param_ffc_pcounter:
            (ERR_new(), ERR_set_debug("./providers/implementations/keymgmt/dh_kmgmt.inc", 854, __func__), ERR_set_error)(57, (268 | (2 << 18L)), "param %s is unsupported", s);
            return 0;
          }
        break;
        case 'r':
          switch (s[2]) {
          default:
            break;
          case 'i':
            if (__builtin_expect(!!(strcmp("v_len", s + 3) == 0), 1)) {
              ossl_pkey_param_dh_priv_len:
              if (__builtin_expect(!!(r->privlen != ((void *)0)), 0)) {
                (ERR_new(), ERR_set_debug("./providers/implementations/keymgmt/dh_kmgmt.inc", 868, __func__), ERR_set_error)(57, 252, "param %s is repeated", s);
                return 0;
              }
              r->privlen = (OSSL_PARAM *)p;
            }
          break;
          case 'o':
            if (__builtin_expect(!!(strcmp("perties", s + 3) == 0), 1)) {
              ossl_pkey_param_ffc_digest_props:
              (ERR_new(), ERR_set_debug("./providers/implementations/keymgmt/dh_kmgmt.inc", 879, __func__), ERR_set_error)(57, (268 | (2 << 18L)), "param %s is unsupported", s);
              return 0;
            }
          }
        }
      break;
      case 'q':
        if (__builtin_expect(!!(strcmp("bits", s + 1) == 0), 1)) {
          ossl_pkey_param_ffc_qbits:
          (ERR_new(), ERR_set_debug("./providers/implementations/keymgmt/dh_kmgmt.inc", 890, __func__), ERR_set_error)(57, (268 | (2 << 18L)), "param %s is unsupported", s);
          return 0;
        }
      break;
      case 's':
        switch (s[1]) {
        default:
          break;
        case 'a':
          if (__builtin_expect(!!(strcmp("feprime-generator", s + 2) == 0), 1)) {
            ossl_pkey_param_dh_generator:
            if (__builtin_expect(!!(r->generator != ((void *)0)), 0)) {
              (ERR_new(), ERR_set_debug("./providers/implementations/keymgmt/dh_kmgmt.inc", 904, __func__), ERR_set_error)(57, 252, "param %s is repeated", s);
              return 0;
            }
            r->generator = (OSSL_PARAM *)p;
          }
        break;
        case 'e':
          if (__builtin_expect(!!(strcmp("ed", s + 2) == 0), 1)) {
            ossl_pkey_param_ffc_seed:
            (ERR_new(), ERR_set_debug("./providers/implementations/keymgmt/dh_kmgmt.inc", 915, __func__), ERR_set_error)(57, (268 | (2 << 18L)), "param %s is unsupported", s);
            return 0;
          }
        }
      break;
      case 't':
        if (__builtin_expect(!!(strcmp("ype", s + 1) == 0), 1)) {
          ossl_pkey_param_ffc_type:
          if (__builtin_expect(!!(r->type != ((void *)0)), 0)) {
            (ERR_new(), ERR_set_debug("./providers/implementations/keymgmt/dh_kmgmt.inc", 926, __func__), ERR_set_error)(57, 252, "param %s is repeated", s);
            return 0;
          }
          r->type = (OSSL_PARAM *)p;
        }
      }
    }
  return 1;
}

c_fn static int dh_get_params(void * key, OSSL_PARAM * params) {
  DH * dh = key;
  struct dh_params_st p;
  if (key == ((void *)0) || !dh_get_params_decoder(params, &p))
    return 0;
  if (p.bits != ((void *)0) && !OSSL_PARAM_set_int(p.bits, DH_bits(dh)))
    return 0;
  if (p.secbits != ((void *)0) && !OSSL_PARAM_set_int(p.secbits, DH_security_bits(dh)))
    return 0;
  if (p.maxsize != ((void *)0) && !OSSL_PARAM_set_int(p.maxsize, DH_size(dh)))
    return 0;
  if (p.encpubkey != ((void *)0)) {
    if (p.encpubkey->data_type != 5)
      return 0;
    p.encpubkey->return_size = ossl_dh_key2buf(dh, (unsigned char * *)&p.encpubkey->data, p.encpubkey->data_size, 0);
    if (p.encpubkey->return_size == 0)
      return 0;
  }
  if (p.seccat != ((void *)0))
    if (!OSSL_PARAM_set_int(p.seccat, 0))
      return 0;
  return ossl_dh_params_todata(dh, ((void *)0), p.privlen, &p.ffp) && ossl_dh_key_todata(dh, ((void *)0), p.pubkey, p.privkey, 1);
}

c_fn static const OSSL_PARAM * dh_gettable_params(void * provctx) {
  return dh_get_params_list;
}

c_fn static const OSSL_PARAM * dh_settable_params(void * provctx) {
  return dh_set_params_list;
}

c_fn static int dh_set_params(void * key, const OSSL_PARAM * params) {
  DH * dh = key;
  struct dh_set_params_st p;
  if (key == ((void *)0) || !dh_set_params_decoder(params, &p))
    return 0;
  if (p.encpubkey != ((void *)0) && (p.encpubkey->data_type != 5 || !ossl_dh_buf2key(dh, p.encpubkey->data, p.encpubkey->data_size)))
    return 0;
  return 1;
}

c_fn static int dh_validate_public(const DH * dh, int checktype) {
  const BIGNUM * pub_key = ((void *)0);
  int res = 0;
  DH_get0_key(dh, &pub_key, ((void *)0));
  if (pub_key == ((void *)0))
    return 0;
  if (ossl_dh_is_named_safe_prime_group(dh))
    return ossl_dh_check_pub_key_partial(dh, pub_key, &res);
  return DH_check_pub_key_ex(dh, pub_key);
}

c_fn static int dh_validate_private(const DH * dh) {
  int status = 0;
  const BIGNUM * priv_key = ((void *)0);
  DH_get0_key(dh, ((void *)0), &priv_key);
  if (priv_key == ((void *)0))
    return 0;
  return ossl_dh_check_priv_key(dh, priv_key, &status);
}

c_fn static int dh_validate(const void * keydata, int selection, int checktype) {
  const DH * dh = keydata;
  int ok = 1;
  if (!ossl_prov_is_running())
    return 0;
  if ((selection & ((1 | 2) | 4)) == 0)
    return 1;
  if ((selection & 4) != 0) {
    if (checktype == 1)
      ok = ok && DH_check_params_ex(dh);
    else
      ok = ok && DH_check_ex(dh);
  }
  if ((selection & 2) != 0)
    ok = ok && dh_validate_public(dh, checktype);
  if ((selection & 1) != 0)
    ok = ok && dh_validate_private(dh);
  if ((selection & (1 | 2)) == (1 | 2))
    ok = ok && ossl_dh_check_pairwise(dh, 0);
  return ok;
}

c_fn static void * dh_gen_init_base(void * provctx, int selection, const OSSL_PARAM * params, int type) {
  OSSL_LIB_CTX * libctx = ossl_prov_ctx_get0_libctx((provctx));
  struct dh_gen_ctx * gctx = ((void *)0);
  if (!ossl_prov_is_running())
    return ((void *)0);
  if ((selection & ((1 | 2) | 4)) == 0)
    return ((void *)0);
  if ((gctx = CRYPTO_zalloc((sizeof((*gctx))), "providers/implementations/keymgmt/dh_kmgmt.c", 554)) != ((void *)0)) {
    gctx->selection = selection;
    gctx->libctx = libctx;
    gctx->pbits = 2048;
    gctx->qbits = 224;
    gctx->mdname = ((void *)0);
    gctx->gen_type = (type == 4096) ? 1 : 0;
    gctx->gindex = -1;
    gctx->hindex = 0;
    gctx->pcounter = -1;
    gctx->generator = 2;
    gctx->dh_type = type;
  }
  if (!dh_gen_set_params(gctx, params)) {
    CRYPTO_free(gctx, "providers/implementations/keymgmt/dh_kmgmt.c", 576);
    gctx = ((void *)0);
  }
  return gctx;
}

c_fn static void * dh_gen_init(void * provctx, int selection, const OSSL_PARAM * params) {
  return dh_gen_init_base(provctx, selection, params, 0);
}

c_fn static void * dhx_gen_init(void * provctx, int selection, const OSSL_PARAM * params) {
  return dh_gen_init_base(provctx, selection, params, 4096);
}

c_fn static int dh_gen_set_template(void * genctx, void * templ) {
  struct dh_gen_ctx * gctx = genctx;
  DH * dh = templ;
  if (!ossl_prov_is_running() || gctx == ((void *)0) || dh == ((void *)0))
    return 0;
  gctx->ffc_params = ossl_dh_get0_params(dh);
  return 1;
}

c_fn static int dh_set_gen_seed(struct dh_gen_ctx * gctx, unsigned char * seed, size_t seedlen) {
  CRYPTO_clear_free(gctx->seed, gctx->seedlen, "providers/implementations/keymgmt/dh_kmgmt.c", 608);
  gctx->seed = ((void *)0);
  gctx->seedlen = 0;
  if (seed != ((void *)0) && seedlen > 0) {
    gctx->seed = CRYPTO_memdup((seed), seedlen, "providers/implementations/keymgmt/dh_kmgmt.c", 612);
    if (gctx->seed == ((void *)0))
      return 0;
    gctx->seedlen = seedlen;
  }
  return 1;
}

c_fn static int dh_gen_common_set_params(struct dh_gen_ctx * gctx, const struct dh_gen_set_params_st * p) {
  int gen_type = -1;
  if (p->type != ((void *)0)) {
    if (p->type->data_type != 4 || ((gen_type = dh_gen_type_name2id_w_default(p->type->data, gctx->dh_type)) == -1)) {
      (ERR_new(), ERR_set_debug("providers/implementations/keymgmt/dh_kmgmt.c", 628, __func__), ERR_set_error)((57), ((262 | (2 << 18L))), ((void *)0));
      return 0;
    }
    if (gen_type != -1)
      gctx->gen_type = gen_type;
  }
  if (p->group_name != ((void *)0)) {
    const DH_NAMED_GROUP * group = ((void *)0);
    if (p->group_name->data_type != 4 || p->group_name->data == ((void *)0) || (group = ossl_ffc_name_to_dh_named_group(p->group_name->data)) == ((void *)0) || ((gctx->group_nid = ossl_ffc_named_group_get_uid(group)) == 0)) {
      (ERR_new(), ERR_set_debug("providers/implementations/keymgmt/dh_kmgmt.c", 642, __func__), ERR_set_error)((57), ((262 | (2 << 18L))), ((void *)0));
      return 0;
    }
  }
  if (p->pbits != ((void *)0) && !OSSL_PARAM_get_size_t(p->pbits, &gctx->pbits))
    return 0;
  if (p->privlen != ((void *)0) && !OSSL_PARAM_get_int(p->privlen, &gctx->priv_len))
    return 0;
  return 1;
}

c_fn static const OSSL_PARAM * dh_gen_settable_params(void * genctx, void * provctx) {
  return dh_gen_set_params_list;
}

c_fn static const OSSL_PARAM * dhx_gen_settable_params(void * genctx, void * provctx) {
  return dhx_gen_set_params_list;
}

c_fn static int dhx_gen_set_params(void * genctx, const OSSL_PARAM * params) {
  struct dh_gen_ctx * gctx = genctx;
  struct dh_gen_set_params_st p;
  if (gctx == ((void *)0) || !dhx_gen_set_params_decoder(params, &p))
    return 0;
  if (!dh_gen_common_set_params(gctx, &p))
    return 0;
  if (p.g_index != ((void *)0) && !OSSL_PARAM_get_int(p.g_index, &gctx->gindex))
    return 0;
  if (p.p_counter != ((void *)0) && !OSSL_PARAM_get_int(p.p_counter, &gctx->pcounter))
    return 0;
  if (p.h != ((void *)0) && !OSSL_PARAM_get_int(p.h, &gctx->hindex))
    return 0;
  if (p.seed != ((void *)0) && (p.seed->data_type != 5 || !dh_set_gen_seed(gctx, p.seed->data, p.seed->data_size)))
    return 0;
  if (p.qbits != ((void *)0) && !OSSL_PARAM_get_size_t(p.qbits, &gctx->qbits))
    return 0;
  if (p.digest != ((void *)0)) {
    if (p.digest->data_type != 4)
      return 0;
    CRYPTO_free(gctx->mdname, "providers/implementations/keymgmt/dh_kmgmt.c", 699);
    gctx->mdname = CRYPTO_strdup(p.digest->data, "providers/implementations/keymgmt/dh_kmgmt.c", 700);
    if (gctx->mdname == ((void *)0))
      return 0;
  }
  if (p.propq != ((void *)0)) {
    if (p.propq->data_type != 4)
      return 0;
    CRYPTO_free(gctx->mdprops, "providers/implementations/keymgmt/dh_kmgmt.c", 708);
    gctx->mdprops = CRYPTO_strdup(p.propq->data, "providers/implementations/keymgmt/dh_kmgmt.c", 709);
    if (gctx->mdprops == ((void *)0))
      return 0;
  }
  return 1;
}

c_fn static int dh_gen_set_params(void * genctx, const OSSL_PARAM * params) {
  struct dh_gen_ctx * gctx = genctx;
  struct dh_gen_set_params_st p;
  if (gctx == ((void *)0) || !dh_gen_set_params_decoder(params, &p))
    return 0;
  if (!dh_gen_common_set_params(gctx, &p))
    return 0;
  if (p.generator != ((void *)0) && !OSSL_PARAM_get_int(p.generator, &gctx->generator))
    return 0;
  return 1;
}

c_fn static int dh_gencb(int p, int n, BN_GENCB * cb) {
  struct dh_gen_ctx * gctx = BN_GENCB_get_arg(cb);
  OSSL_PARAM params[3] = { { ((void *)0), 0, ((void *)0), 0, 0 }, { ((void *)0), 0, ((void *)0), 0, 0 }, { ((void *)0), 0, ((void *)0), 0, 0 } };
  params[0] = OSSL_PARAM_construct_int(OSSL_GEN_PARAM_potential, &p);
  params[1] = OSSL_PARAM_construct_int(OSSL_GEN_PARAM_iteration, &n);
  return gctx->cb(params, gctx->cbarg);
}

c_fn static void * dh_gen(void * genctx, OSSL_CALLBACK * osslcb, void * cbarg) {
  int ret = 0;
  struct dh_gen_ctx * gctx = genctx;
  DH * dh = ((void *)0);
  BN_GENCB * gencb = ((void *)0);
  FFC_PARAMS * ffc;
  if (!ossl_prov_is_running() || gctx == ((void *)0))
    return ((void *)0);
  if (gctx->group_nid != 0)
    gctx->gen_type = 3;
  if (!__builtin_expect(!!(((gctx->gen_type >= 0) && (gctx->gen_type <= 3)) != 0), 1)) {
    (ERR_new(), ERR_set_debug("providers/implementations/keymgmt/dh_kmgmt.c", 772, __func__), ERR_set_error)(57, (259 | ((1 << 18L) | (2 << 18L))), "gen_type set to unsupported value %d", gctx->gen_type);
    return ((void *)0);
  }
  if (gctx->gen_type == 3 && gctx->ffc_params == ((void *)0)) {
    if (gctx->group_nid == 0)
      gctx->group_nid = ossl_dh_get_named_group_uid_from_size((int)gctx->pbits);
    if (gctx->group_nid == 0)
      return ((void *)0);
    dh = ossl_dh_new_by_nid_ex(gctx->libctx, gctx->group_nid);
    if (dh == ((void *)0))
      return ((void *)0);
    ffc = ossl_dh_get0_params(dh);
  } else {
    dh = ossl_dh_new_ex(gctx->libctx);
    if (dh == ((void *)0))
      return ((void *)0);
    ffc = ossl_dh_get0_params(dh);
    if (gctx->ffc_params != ((void *)0) && !ossl_ffc_params_copy(ffc, gctx->ffc_params))
      goto end;
    if (!ossl_ffc_params_set_seed(ffc, gctx->seed, gctx->seedlen))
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
    gctx->cb = osslcb;
    gctx->cbarg = cbarg;
    gencb = BN_GENCB_new();
    if (gencb != ((void *)0))
      BN_GENCB_set(gencb, dh_gencb, genctx);
    if ((gctx->selection & 4) != 0) {
      if (gctx->gen_type == 0)
        ret = DH_generate_parameters_ex(dh, (int)gctx->pbits, gctx->generator, gencb);
      else
        ret = ossl_dh_generate_ffc_parameters(dh, gctx->gen_type, (int)gctx->pbits, (int)gctx->qbits, gencb);
      if (ret <= 0)
        goto end;
    }
  }
  if ((gctx->selection & (1 | 2)) != 0) {
    if (ffc->p == ((void *)0) || ffc->g == ((void *)0))
      goto end;
    if (gctx->priv_len > 0)
      DH_set_length(dh, (long)gctx->priv_len);
    ossl_ffc_params_enable_flags(ffc, 4, gctx->gen_type == 1);
    if (DH_generate_key(dh) <= 0)
      goto end;
  }
  DH_clear_flags(dh, 61440);
  DH_set_flags(dh, gctx->dh_type);
  ret = 1;
  end:
  if (ret <= 0) {
    DH_free(dh);
    dh = ((void *)0);
  }
  BN_GENCB_free(gencb);
  return dh;
}

c_fn static void dh_gen_cleanup(void * genctx) {
  struct dh_gen_ctx * gctx = genctx;
  if (gctx == ((void *)0))
    return;
  CRYPTO_free(gctx->mdname, "providers/implementations/keymgmt/dh_kmgmt.c", 872);
  CRYPTO_free(gctx->mdprops, "providers/implementations/keymgmt/dh_kmgmt.c", 873);
  CRYPTO_clear_free(gctx->seed, gctx->seedlen, "providers/implementations/keymgmt/dh_kmgmt.c", 874);
  CRYPTO_free(gctx, "providers/implementations/keymgmt/dh_kmgmt.c", 875);
}

c_fn static void * dh_load(const void * reference, size_t reference_sz) {
  DH * dh = ((void *)0);
  if (ossl_prov_is_running() && reference_sz == (sizeof((dh)))) {
    dh = *(DH * *)reference;
    *(DH * *)reference = ((void *)0);
    return dh;
  }
  return ((void *)0);
}

c_fn static void * dh_dup(const void * keydata_from, int selection) {
  if (ossl_prov_is_running())
    return ossl_dh_dup(keydata_from, selection);
  return ((void *)0);
}

c_global const OSSL_DISPATCH ossl_dh_keymgmt_functions[23] = {
  { 1, (void (*)(void))dh_newdata }, { 17, (void (*)(void))dh_newdata_ex }, { 2, (void (*)(void))dh_gen_init }, { 3, (void (*)(void))dh_gen_set_template }, { 4, (void (*)(void))dh_gen_set_params }, { 5, (void (*)(void))dh_gen_settable_params }, { 6, (void (*)(void))dh_gen }, { 7, (void (*)(void))dh_gen_cleanup },
  { 8, (void (*)(void))dh_load }, { 10, (void (*)(void))dh_freedata }, { 11, (void (*)(void))dh_get_params }, { 12, (void (*)(void))dh_gettable_params }, { 13, (void (*)(void))dh_set_params }, { 14, (void (*)(void))dh_settable_params }, { 21, (void (*)(void))dh_has }, { 23, (void (*)(void))dh_match },
  { 22, (void (*)(void))dh_validate }, { 40, (void (*)(void))dh_import }, { 41, (void (*)(void))dh_import_types }, { 42, (void (*)(void))dh_export }, { 43, (void (*)(void))dh_export_types }, { 44, (void (*)(void))dh_dup }, { 0, ((void *)0) }
};

c_fn static const char * dhx_query_operation_name(int operation_id) {
  return "DH";
}

c_global const OSSL_DISPATCH ossl_dhx_keymgmt_functions[24] = {
  { 1, (void (*)(void))dhx_newdata }, { 17, (void (*)(void))dhx_newdata_ex }, { 2, (void (*)(void))dhx_gen_init }, { 3, (void (*)(void))dh_gen_set_template }, { 4, (void (*)(void))dhx_gen_set_params }, { 5, (void (*)(void))dhx_gen_settable_params }, { 6, (void (*)(void))dh_gen }, { 7, (void (*)(void))dh_gen_cleanup },
  { 8, (void (*)(void))dh_load }, { 10, (void (*)(void))dh_freedata }, { 11, (void (*)(void))dh_get_params }, { 12, (void (*)(void))dh_gettable_params }, { 13, (void (*)(void))dh_set_params }, { 14, (void (*)(void))dh_settable_params }, { 21, (void (*)(void))dh_has }, { 23, (void (*)(void))dh_match },
  { 22, (void (*)(void))dh_validate }, { 40, (void (*)(void))dh_import }, { 41, (void (*)(void))dh_import_types }, { 42, (void (*)(void))dh_export }, { 43, (void (*)(void))dh_export_types }, { 20, (void (*)(void))dhx_query_operation_name }, { 44, (void (*)(void))dh_dup }, { 0, ((void *)0) }
};

c_tu_end sourceTU

end OpenSSL.ProvidersImplementationsKeymgmt.DhKmgmt
