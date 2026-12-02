import C99.DSL

set_option maxRecDepth 2000000
set_option maxHeartbeats 0

namespace OpenSSL.ProvidersImplementationsKem.EcKem

open C99

c_tu_begin sourceTU "providers/implementations/kem/ec_kem.c"


c_typedef unsigned long size_t;

c_typedef unsigned char __uint8_t;

c_typedef unsigned short __uint16_t;

c_typedef __uint8_t uint8_t;

c_typedef __uint16_t uint16_t;

c_fwd struct bignum_st;

c_typedef struct bignum_st BIGNUM;

c_fwd struct bignum_ctx;

c_typedef struct bignum_ctx BN_CTX;

c_fwd struct evp_kdf_ctx_st;

c_typedef struct evp_kdf_ctx_st EVP_KDF_CTX;

c_fwd struct ec_key_st;

c_typedef struct ec_key_st EC_KEY;

c_fwd struct ossl_lib_ctx_st;

c_typedef struct ossl_lib_ctx_st OSSL_LIB_CTX;

c_fwd struct ossl_dispatch_st;

c_typedef struct ossl_dispatch_st OSSL_DISPATCH;

c_fwd struct ossl_param_st;

c_typedef struct ossl_param_st OSSL_PARAM;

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

c_pp "void * CRYPTO_zalloc(size_t, const char *, int) __attribute__((malloc));"
c_proto void * CRYPTO_zalloc(size_t num, const char * file, int line);

c_proto void CRYPTO_free(void * ptr, const char * file, int line);

c_proto void CRYPTO_clear_free(void * ptr, size_t num, const char * file, int line);

c_proto void OPENSSL_cleanse(void * ptr, size_t len);

c_pp "extern void * memcpy(void *restrict, const void *restrict, size_t) __attribute__((nothrow, nonnull(1, 2)));"
c_proto extern void * memcpy(void * __dest, const void * __src, size_t __n);

c_pp "extern void * memset(void *, int, size_t) __attribute__((nothrow, nonnull(1)));"
c_proto extern void * memset(void * __s, int __c, size_t __n);

c_pp "extern int strcmp(const char *, const char *) __attribute__((nothrow, pure, nonnull(1, 2)));"
c_proto extern int strcmp(const char * __s1, const char * __s2);

c_proto int BN_is_zero(const BIGNUM * a);

c_proto BN_CTX * BN_CTX_new_ex(OSSL_LIB_CTX * ctx);

c_proto void BN_CTX_free(BN_CTX * c);

c_proto BIGNUM * BN_new(void);

c_proto BIGNUM * BN_bin2bn(const unsigned char * s, int len, BIGNUM * ret);

c_proto int BN_div(BIGNUM * dv, BIGNUM * rem, const BIGNUM * m, const BIGNUM * d, BN_CTX * ctx);

c_proto int BN_cmp(const BIGNUM * a, const BIGNUM * b);

c_proto void BN_free(BIGNUM * a);

c_proto int OSSL_PARAM_is_internal_name(const void * ptr);

c_proto int OSSL_PARAM_get_octet_string(const OSSL_PARAM * p, void * * val, size_t max_len, size_t * used_len);

c_typedef_fn int OSSL_FUNC_core_get_params_fn(const OSSL_CORE_HANDLE *, OSSL_PARAM *);

c_typedef_fn void * OSSL_FUNC_kem_newctx_fn(void *);

c_typedef_fn int OSSL_FUNC_kem_encapsulate_init_fn(void *, void *, const OSSL_PARAM *);

c_typedef_fn int OSSL_FUNC_kem_auth_encapsulate_init_fn(void *, void *, void *, const OSSL_PARAM *);

c_typedef_fn int OSSL_FUNC_kem_encapsulate_fn(void *, unsigned char *, size_t *, unsigned char *, size_t *);

c_typedef_fn int OSSL_FUNC_kem_decapsulate_init_fn(void *, void *, const OSSL_PARAM *);

c_typedef_fn int OSSL_FUNC_kem_auth_decapsulate_init_fn(void *, void *, void *, const OSSL_PARAM *);

c_typedef_fn int OSSL_FUNC_kem_decapsulate_fn(void *, unsigned char *, size_t *, const unsigned char *, size_t);

c_typedef_fn void OSSL_FUNC_kem_freectx_fn(void *);

c_typedef_fn int OSSL_FUNC_kem_set_ctx_params_fn(void *, const OSSL_PARAM *);

c_typedef_fn const OSSL_PARAM * OSSL_FUNC_kem_settable_ctx_params_fn(void *, void *);

c_fwd struct bio_method_st;

c_typedef struct bio_method_st BIO_METHOD;

c_global extern const char *const OSSL_KEM_PARAM_ikme;

c_global extern const char *const OSSL_KEM_PARAM_operation;

c_typedef enum { POINT_CONVERSION_COMPRESSED = 2, POINT_CONVERSION_UNCOMPRESSED = 4, POINT_CONVERSION_HYBRID = 6 } point_conversion_form_t;

c_fwd struct ec_group_st;

c_typedef struct ec_group_st EC_GROUP;

c_fwd struct ec_point_st;

c_typedef struct ec_point_st EC_POINT;

c_proto const BIGNUM * EC_GROUP_get0_order(const EC_GROUP * group);

c_proto int EC_GROUP_get_curve_name(const EC_GROUP * group);

c_proto int EC_GROUP_get_degree(const EC_GROUP * group);

c_proto int EC_GROUP_cmp(const EC_GROUP * a, const EC_GROUP * b, BN_CTX * ctx);

c_proto const char * EC_curve_nid2nist(int nid);

c_proto size_t EC_POINT_point2oct(const EC_GROUP * group, const EC_POINT * p, point_conversion_form_t form, unsigned char * buf, size_t len, BN_CTX * ctx);

c_proto extern EC_KEY * EC_KEY_new_ex(OSSL_LIB_CTX * ctx, const char * propq);

c_proto extern void EC_KEY_free(EC_KEY * key);

c_proto extern int EC_KEY_up_ref(EC_KEY * key);

c_proto extern const EC_GROUP * EC_KEY_get0_group(const EC_KEY * key);

c_proto extern int EC_KEY_set_group(EC_KEY * key, const EC_GROUP * group);

c_proto extern const BIGNUM * EC_KEY_get0_private_key(const EC_KEY * key);

c_proto extern const EC_POINT * EC_KEY_get0_public_key(const EC_KEY * key);

c_proto extern int EC_KEY_oct2key(EC_KEY * key, const unsigned char * buf, size_t len, BN_CTX * ctx);

c_proto extern int ECDH_compute_key(void * out, size_t outlen, const EC_POINT * pub_key, const EC_KEY * ecdh, void * (*KDF)(const void *, size_t, void *, size_t *));

c_proto void ERR_new(void);

c_proto void ERR_set_debug(const char * file, int line, const char * func);

c_proto void ERR_set_error(int lib, int reason, const char * fmt, ...);

c_proto void EVP_KDF_CTX_free(EVP_KDF_CTX * ctx);

c_proto int RAND_priv_bytes_ex(OSSL_LIB_CTX * ctx, unsigned char * buf, size_t num, unsigned int strength);

c_struct prov_ctx_st {
  const OSSL_CORE_HANDLE * handle;
  OSSL_LIB_CTX * libctx;
  BIO_METHOD * corebiometh;
  OSSL_FUNC_core_get_params_fn * core_get_params;
};

c_typedef struct prov_ctx_st PROV_CTX;

c_proto OSSL_LIB_CTX * ossl_prov_ctx_get0_libctx(PROV_CTX * ctx);

c_proto int ossl_prov_is_running(void);

c_typedef struct {
  uint16_t kem_id;
  const char * keytype;
  const char * groupname;
  const char * mdname;
  size_t Nsecret;
  size_t Nenc;
  size_t Npk;
  size_t Nsk;
  uint8_t bitmask;
} OSSL_HPKE_KEM_INFO;

c_proto const OSSL_HPKE_KEM_INFO * ossl_HPKE_KEM_INFO_find_curve(const char * curve);

c_proto int ossl_hpke_labeled_extract(EVP_KDF_CTX * kctx, unsigned char * prk, size_t prklen, const unsigned char * salt, size_t saltlen, const char * protocol_label, const unsigned char * suiteid, size_t suiteidlen, const char * label, const unsigned char * ikm, size_t ikmlen);

c_proto int ossl_hpke_labeled_expand(EVP_KDF_CTX * kctx, unsigned char * okm, size_t okmlen, const unsigned char * prk, size_t prklen, const char * protocol_label, const unsigned char * suiteid, size_t suiteidlen, const char * label, const unsigned char * info, size_t infolen);

c_proto EVP_KDF_CTX * ossl_kdf_ctx_create(const char * kdfname, const char * mdname, OSSL_LIB_CTX * libctx, const char * propq);

c_proto int ossl_ec_key_public_check(const EC_KEY * eckey, BN_CTX * ctx);

c_proto OSSL_LIB_CTX * ossl_ec_key_get_libctx(const EC_KEY * eckey);

c_proto const char * ossl_ec_key_get0_propq(const EC_KEY * eckey);

c_proto int ossl_ec_generate_key_dhkem(EC_KEY * eckey, const unsigned char * ikm, size_t ikmlen);

c_proto int ossl_eckem_modename2id(const char * name);

c_pp "__attribute__((unused))"
c_global static const OSSL_PARAM eckem_set_ctx_params_list[3] = { { (("operation")), (4), ((((void *)0))), (0), ((size_t)-1) }, { (("ikme")), (5), ((((void *)0))), (0), ((size_t)-1) }, { ((void *)0), 0, ((void *)0), 0, 0 } };

c_struct eckem_set_ctx_params_st {
  OSSL_PARAM * ikme;
  OSSL_PARAM * op;
};

c_pp "__attribute__((unused))"
c_fn static int eckem_set_ctx_params_decoder(const OSSL_PARAM * p, struct eckem_set_ctx_params_st * r) {
  const char * s;
  memset(r, 0, (sizeof((*r))));
  if (p != ((void *)0))
    for (; (s = p->key) != ((void *)0); p++) {
      if (OSSL_PARAM_is_internal_name(s))
        switch (s == OSSL_KEM_PARAM_ikme ? 4037 : s == OSSL_KEM_PARAM_operation ? 3458 : -1) {
        default:
          break;
        case 4037:
          goto ossl_kem_param_ikme;
        case 3458:
          goto ossl_kem_param_operation;
        }
      switch (s[0]) {
      default:
        break;
      case 'i':
        if (__builtin_expect(!!(strcmp("kme", s + 1) == 0), 1)) {
          ossl_kem_param_ikme:
          if (__builtin_expect(!!(r->ikme != ((void *)0)), 0)) {
            (ERR_new(), ERR_set_debug("./providers/implementations/kem/ec_kem.inc", 64, __func__), ERR_set_error)(57, 252, "param %s is repeated", s);
            return 0;
          }
          r->ikme = (OSSL_PARAM *)p;
        }
      break;
      case 'o':
        if (__builtin_expect(!!(strcmp("peration", s + 1) == 0), 1)) {
          ossl_kem_param_operation:
          if (__builtin_expect(!!(r->op != ((void *)0)), 0)) {
            (ERR_new(), ERR_set_debug("./providers/implementations/kem/ec_kem.inc", 76, __func__), ERR_set_error)(57, 252, "param %s is repeated", s);
            return 0;
          }
          r->op = (OSSL_PARAM *)p;
        }
      }
    }
  return 1;
}

c_typedef struct {
  EC_KEY * recipient_key;
  EC_KEY * sender_authkey;
  OSSL_LIB_CTX * libctx;
  char * propq;
  unsigned int mode;
  unsigned int op;
  unsigned char * ikm;
  size_t ikmlen;
  const char * kdfname;
  const OSSL_HPKE_KEM_INFO * info;
} PROV_EC_CTX;

c_proto static void * eckem_newctx(void * arg0);

c_proto static int eckem_encapsulate_init(void * arg0, void * arg1, const OSSL_PARAM * arg2);

c_proto static int eckem_auth_encapsulate_init(void * arg0, void * arg1, void * arg2, const OSSL_PARAM * arg3);

c_proto static int eckem_encapsulate(void * arg0, unsigned char * arg1, size_t * arg2, unsigned char * arg3, size_t * arg4);

c_proto static int eckem_decapsulate_init(void * arg0, void * arg1, const OSSL_PARAM * arg2);

c_proto static int eckem_auth_decapsulate_init(void * arg0, void * arg1, void * arg2, const OSSL_PARAM * arg3);

c_proto static int eckem_decapsulate(void * arg0, unsigned char * arg1, size_t * arg2, const unsigned char * arg3, size_t arg4);

c_proto static void eckem_freectx(void * arg0);

c_proto static int eckem_set_ctx_params(void * arg0, const OSSL_PARAM * arg1);

c_proto static const OSSL_PARAM * eckem_settable_ctx_params(void * arg0, void * arg1);

c_global static const char LABEL_KEM[4] = "KEM";

c_fn static int eckey_check(const EC_KEY * ec, int requires_privatekey) {
  int rv = 0;
  BN_CTX * bnctx = ((void *)0);
  BIGNUM * rem = ((void *)0);
  const BIGNUM * priv = EC_KEY_get0_private_key(ec);
  const EC_POINT * pub = EC_KEY_get0_public_key(ec);
  if (pub == ((void *)0)) {
    (ERR_new(), ERR_set_debug("providers/implementations/kem/ec_kem.c", 78, __func__), ERR_set_error)((57), (220), ((void *)0));
    return 0;
  }
  if (priv == ((void *)0)) {
    return (requires_privatekey == 0);
  } else {
    const EC_GROUP * group = EC_KEY_get0_group(ec);
    const BIGNUM * order = EC_GROUP_get0_order(group);
    bnctx = BN_CTX_new_ex(ossl_ec_key_get_libctx(ec));
    rem = BN_new();
    if (order != ((void *)0) && rem != ((void *)0) && bnctx != ((void *)0)) {
      rv = BN_div(((void *)0), (rem), (priv), (order), (bnctx)) && !BN_is_zero(rem);
    }
  }
  BN_free(rem);
  BN_CTX_free(bnctx);
  return rv;
}

c_fn static const char * ec_curvename_get0(const EC_KEY * ec) {
  const EC_GROUP * group = EC_KEY_get0_group(ec);
  return EC_curve_nid2nist(EC_GROUP_get_curve_name(group));
}

c_fn static int recipient_key_set(PROV_EC_CTX * ctx, EC_KEY * ec) {
  EC_KEY_free(ctx->recipient_key);
  ctx->recipient_key = ((void *)0);
  if (ec != ((void *)0)) {
    const char * curve = ec_curvename_get0(ec);
    if (curve == ((void *)0))
      return -2;
    ctx->info = ossl_HPKE_KEM_INFO_find_curve(curve);
    if (ctx->info == ((void *)0))
      return -2;
    if (!EC_KEY_up_ref(ec))
      return 0;
    ctx->recipient_key = ec;
    ctx->kdfname = "HKDF";
  }
  return 1;
}

c_fn static int sender_authkey_set(PROV_EC_CTX * ctx, EC_KEY * ec) {
  EC_KEY_free(ctx->sender_authkey);
  ctx->sender_authkey = ((void *)0);
  if (ec != ((void *)0)) {
    if (!EC_KEY_up_ref(ec))
      return 0;
    ctx->sender_authkey = ec;
  }
  return 1;
}

c_fn static EC_KEY * eckey_frompub(EC_KEY * in, const unsigned char * pubbuf, size_t pubbuflen) {
  EC_KEY * key;
  key = EC_KEY_new_ex(ossl_ec_key_get_libctx(in), ossl_ec_key_get0_propq(in));
  if (key == ((void *)0))
    goto err;
  if (!EC_KEY_set_group(key, EC_KEY_get0_group(in)))
    goto err;
  if (!EC_KEY_oct2key(key, pubbuf, pubbuflen, ((void *)0)))
    goto err;
  return key;
  err:
  EC_KEY_free(key);
  return ((void *)0);
}

c_fn static int ecpubkey_todata(const EC_KEY * ec, unsigned char * out, size_t * outlen, size_t maxoutlen) {
  const EC_POINT * pub;
  const EC_GROUP * group;
  group = EC_KEY_get0_group(ec);
  pub = EC_KEY_get0_public_key(ec);
  *outlen = EC_POINT_point2oct(group, pub, POINT_CONVERSION_UNCOMPRESSED, out, maxoutlen, ((void *)0));
  return *outlen != 0;
}

c_fn static void * eckem_newctx(void * provctx) {
  PROV_EC_CTX * ctx = CRYPTO_zalloc((sizeof(PROV_EC_CTX)), "providers/implementations/kem/ec_kem.c", 197);
  if (ctx == ((void *)0))
    return ((void *)0);
  ctx->libctx = ossl_prov_ctx_get0_libctx((provctx));
  ctx->mode = 1;
  return ctx;
}

c_fn static void eckem_freectx(void * vectx) {
  PROV_EC_CTX * ctx = (PROV_EC_CTX *)vectx;
  CRYPTO_clear_free(ctx->ikm, ctx->ikmlen, "providers/implementations/kem/ec_kem.c", 211);
  recipient_key_set(ctx, ((void *)0));
  sender_authkey_set(ctx, ((void *)0));
  CRYPTO_free(ctx, "providers/implementations/kem/ec_kem.c", 214);
}

c_fn static int ossl_ec_match_params(const EC_KEY * key1, const EC_KEY * key2) {
  int ret;
  BN_CTX * ctx = ((void *)0);
  const EC_GROUP * group1 = EC_KEY_get0_group(key1);
  const EC_GROUP * group2 = EC_KEY_get0_group(key2);
  ctx = BN_CTX_new_ex(ossl_ec_key_get_libctx(key1));
  if (ctx == ((void *)0))
    return 0;
  ret = group1 != ((void *)0) && group2 != ((void *)0) && EC_GROUP_cmp(group1, group2, ctx) == 0;
  if (!ret)
    (ERR_new(), ERR_set_debug("providers/implementations/kem/ec_kem.c", 232, __func__), ERR_set_error)((57), (203), ((void *)0));
  BN_CTX_free(ctx);
  return ret;
}

c_fn static int eckem_init(void * vctx, int operation, void * vec, void * vauth, const OSSL_PARAM * params) {
  int rv;
  PROV_EC_CTX * ctx = (PROV_EC_CTX *)vctx;
  EC_KEY * ec = vec;
  EC_KEY * auth = vauth;
  if (!ossl_prov_is_running())
    return 0;
  if (!eckey_check(ec, operation == (1 << 13)))
    return 0;
  rv = recipient_key_set(ctx, ec);
  if (rv <= 0)
    return rv;
  if (auth != ((void *)0)) {
    if (!ossl_ec_match_params(ec, auth) || !eckey_check(auth, operation == (1 << 12)) || !sender_authkey_set(ctx, auth))
      return 0;
  }
  ctx->op = operation;
  return eckem_set_ctx_params(vctx, params);
}

c_fn static int eckem_encapsulate_init(void * vctx, void * vec, const OSSL_PARAM * params) {
  return eckem_init(vctx, (1 << 12), vec, ((void *)0), params);
}

c_fn static int eckem_decapsulate_init(void * vctx, void * vec, const OSSL_PARAM * params) {
  return eckem_init(vctx, (1 << 13), vec, ((void *)0), params);
}

c_fn static int eckem_auth_encapsulate_init(void * vctx, void * vecx, void * vauthpriv, const OSSL_PARAM * params) {
  return eckem_init(vctx, (1 << 12), vecx, vauthpriv, params);
}

c_fn static int eckem_auth_decapsulate_init(void * vctx, void * vecx, void * vauthpub, const OSSL_PARAM * params) {
  return eckem_init(vctx, (1 << 13), vecx, vauthpub, params);
}

c_fn static int eckem_set_ctx_params(void * vctx, const OSSL_PARAM * params) {
  PROV_EC_CTX * ctx = (PROV_EC_CTX *)vctx;
  struct eckem_set_ctx_params_st p;
  int mode;
  if (ctx == ((void *)0) || !eckem_set_ctx_params_decoder(params, &p))
    return 0;
  if (p.ikme != ((void *)0)) {
    void * tmp = ((void *)0);
    size_t tmplen = 0;
    if (p.ikme->data != ((void *)0) && p.ikme->data_size != 0) {
      if (!OSSL_PARAM_get_octet_string(p.ikme, &tmp, 0, &tmplen))
        return 0;
    }
    CRYPTO_clear_free(ctx->ikm, ctx->ikmlen, "providers/implementations/kem/ec_kem.c", 306);
    ctx->ikm = tmp;
    ctx->ikmlen = tmplen;
  }
  if (p.op != ((void *)0)) {
    if (p.op->data_type != 4)
      return 0;
    mode = ossl_eckem_modename2id(p.op->data);
    if (mode == 0)
      return 0;
    ctx->mode = mode;
  }
  return 1;
}

c_fn static const OSSL_PARAM * eckem_settable_ctx_params(void * vctx, void * provctx) {
  return eckem_set_ctx_params_list;
}

c_fn static int dhkem_extract_and_expand(EVP_KDF_CTX * kctx, unsigned char * okm, size_t okmlen, uint16_t kemid, const unsigned char * dhkm, size_t dhkmlen, const unsigned char * kemctx, size_t kemctxlen) {
  uint8_t suiteid[2];
  uint8_t prk[64];
  size_t prklen = okmlen;
  int ret;
  if (prklen > (sizeof((prk))))
    return 0;
  suiteid[0] = (kemid >> 8) & 255;
  suiteid[1] = kemid & 255;
  ret = ossl_hpke_labeled_extract(kctx, prk, prklen, ((void *)0), 0, LABEL_KEM, suiteid, (sizeof((suiteid))), "eae_prk", dhkm, dhkmlen) && ossl_hpke_labeled_expand(kctx, okm, okmlen, prk, prklen, LABEL_KEM, suiteid, (sizeof((suiteid))), "shared_secret", kemctx, kemctxlen);
  OPENSSL_cleanse(prk, prklen);
  return ret;
}

c_fn int ossl_ec_dhkem_derive_private(EC_KEY * ec, BIGNUM * priv, const unsigned char * ikm, size_t ikmlen) {
  int ret = 0;
  EVP_KDF_CTX * kdfctx = ((void *)0);
  uint8_t suiteid[2];
  unsigned char prk[64];
  unsigned char privbuf[66];
  const BIGNUM * order;
  unsigned char counter = 0;
  const char * curve = ec_curvename_get0(ec);
  const OSSL_HPKE_KEM_INFO * info;
  if (curve == ((void *)0))
    return -2;
  info = ossl_HPKE_KEM_INFO_find_curve(curve);
  if (info == ((void *)0))
    return -2;
  kdfctx = ossl_kdf_ctx_create("HKDF", info->mdname, ossl_ec_key_get_libctx(ec), ossl_ec_key_get0_propq(ec));
  if (kdfctx == ((void *)0))
    return 0;
  if (ikmlen < info->Nsk) {
    (ERR_new(), ERR_set_debug("providers/implementations/kem/ec_kem.c", 404, __func__), ERR_set_error)(57, 230, "ikm length is :%zu, should be at least %zu", ikmlen, info->Nsk);
    goto err;
  }
  suiteid[0] = info->kem_id / 256;
  suiteid[1] = info->kem_id % 256;
  if (!ossl_hpke_labeled_extract(kdfctx, prk, info->Nsecret, ((void *)0), 0, LABEL_KEM, suiteid, (sizeof((suiteid))), "dkp_prk", ikm, ikmlen))
    goto err;
  order = EC_GROUP_get0_order(EC_KEY_get0_group(ec));
  do {
    if (!ossl_hpke_labeled_expand(kdfctx, privbuf, info->Nsk, prk, info->Nsecret, LABEL_KEM, suiteid, (sizeof((suiteid))), "candidate", &counter, 1))
      goto err;
    privbuf[0] &= info->bitmask;
    if (BN_bin2bn(privbuf, (int)info->Nsk, priv) == ((void *)0))
      goto err;
    if (counter == 255) {
      (ERR_new(), ERR_set_debug("providers/implementations/kem/ec_kem.c", 430, __func__), ERR_set_error)((57), (121), ((void *)0));
      goto err;
    }
    counter++;
  } while (BN_is_zero(priv) || BN_cmp(priv, order) >= 0);
  ret = 1;
  err:
  OPENSSL_cleanse(prk, (sizeof((prk))));
  OPENSSL_cleanse(privbuf, (sizeof((privbuf))));
  EVP_KDF_CTX_free(kdfctx);
  return ret;
}

c_fn static EC_KEY * derivekey(PROV_EC_CTX * ctx, const unsigned char * ikm, size_t ikmlen) {
  int ret = 0;
  EC_KEY * key;
  unsigned char * seed = (unsigned char *)ikm;
  size_t seedlen = ikmlen;
  unsigned char tmpbuf[66];
  key = EC_KEY_new_ex(ctx->libctx, ctx->propq);
  if (key == ((void *)0))
    goto err;
  if (!EC_KEY_set_group(key, EC_KEY_get0_group(ctx->recipient_key)))
    goto err;
  if (seed == ((void *)0) || seedlen == 0) {
    seedlen = ctx->info->Nsk;
    if (seedlen > (sizeof((tmpbuf))))
      goto err;
    if (RAND_priv_bytes_ex(ctx->libctx, tmpbuf, seedlen, 0) <= 0)
      goto err;
    seed = tmpbuf;
  }
  ret = ossl_ec_generate_key_dhkem(key, seed, seedlen);
  err:
  if (seed != ikm)
    OPENSSL_cleanse(seed, seedlen);
  if (ret <= 0) {
    EC_KEY_free(key);
    key = ((void *)0);
  }
  return key;
}

c_fn static int check_publickey(const EC_KEY * pub) {
  int ret = 0;
  BN_CTX * bnctx = BN_CTX_new_ex(ossl_ec_key_get_libctx(pub));
  if (bnctx == ((void *)0))
    return 0;
  ret = ossl_ec_key_public_check(pub, bnctx);
  BN_CTX_free(bnctx);
  return ret;
}

c_fn static int generate_ecdhkm(const EC_KEY * sender, const EC_KEY * peer, unsigned char * out, size_t maxout, unsigned int secretsz) {
  const EC_GROUP * group = EC_KEY_get0_group(sender);
  size_t secretlen = (EC_GROUP_get_degree(group) + 7) / 8;
  if (secretlen != secretsz || secretlen > maxout) {
    (ERR_new(), ERR_set_debug("providers/implementations/kem/ec_kem.c", 523, __func__), ERR_set_error)(57, 142, "secretsz invalid");
    return 0;
  }
  if (!check_publickey(peer))
    return 0;
  return ECDH_compute_key(out, secretlen, EC_KEY_get0_public_key(peer), sender, ((void *)0)) > 0;
}

c_fn static int derive_secret(PROV_EC_CTX * ctx, unsigned char * secret, const EC_KEY * privkey1, const EC_KEY * peerkey1, const EC_KEY * privkey2, const EC_KEY * peerkey2, const unsigned char * sender_pub, const unsigned char * recipient_pub) {
  int ret = 0;
  EVP_KDF_CTX * kdfctx = ((void *)0);
  unsigned char sender_authpub[133];
  unsigned char dhkm[132];
  unsigned char kemctx[399];
  size_t sender_authpublen;
  size_t kemctxlen = 0;
  size_t dhkmlen = 0;
  const OSSL_HPKE_KEM_INFO * info = ctx->info;
  size_t encodedpublen = info->Npk;
  size_t encodedprivlen = info->Nsk;
  int auth = ctx->sender_authkey != ((void *)0);
  if (!generate_ecdhkm(privkey1, peerkey1, dhkm, (sizeof((dhkm))), (unsigned int)encodedprivlen))
    goto err;
  dhkmlen = encodedprivlen;
  kemctxlen = 2 * encodedpublen;
  if (auth) {
    if (!ecpubkey_todata(ctx->sender_authkey, sender_authpub, &sender_authpublen, (sizeof((sender_authpub)))))
      goto err;
    if (sender_authpublen != encodedpublen) {
      (ERR_new(), ERR_set_debug("providers/implementations/kem/ec_kem.c", 587, __func__), ERR_set_error)(57, 158, "Invalid sender auth public key");
      goto err;
    }
    if (!generate_ecdhkm(privkey2, peerkey2, dhkm + dhkmlen, (sizeof((dhkm))) - dhkmlen, (unsigned int)encodedprivlen))
      goto err;
    dhkmlen += encodedprivlen;
    kemctxlen += encodedpublen;
  }
  if (kemctxlen > (sizeof((kemctx))))
    goto err;
  memcpy(kemctx, sender_pub, info->Npk);
  memcpy(kemctx + info->Npk, recipient_pub, info->Npk);
  if (auth)
    memcpy(kemctx + 2 * encodedpublen, sender_authpub, encodedpublen);
  kdfctx = ossl_kdf_ctx_create(ctx->kdfname, info->mdname, ctx->libctx, ctx->propq);
  if (kdfctx == ((void *)0))
    goto err;
  if (!dhkem_extract_and_expand(kdfctx, secret, info->Nsecret, info->kem_id, dhkm, dhkmlen, kemctx, kemctxlen))
    goto err;
  ret = 1;
  err:
  OPENSSL_cleanse(dhkm, dhkmlen);
  EVP_KDF_CTX_free(kdfctx);
  return ret;
}

c_fn static int dhkem_encap(PROV_EC_CTX * ctx, unsigned char * enc, size_t * enclen, unsigned char * secret, size_t * secretlen) {
  int ret = 0;
  EC_KEY * sender_ephemkey = ((void *)0);
  unsigned char sender_pub[133];
  unsigned char recipient_pub[133];
  size_t sender_publen;
  size_t recipient_publen;
  const OSSL_HPKE_KEM_INFO * info = ctx->info;
  if (enc == ((void *)0)) {
    if (enclen == ((void *)0) && secretlen == ((void *)0))
      return 0;
    if (enclen != ((void *)0))
      *enclen = info->Nenc;
    if (secretlen != ((void *)0))
      *secretlen = info->Nsecret;
    return 1;
  }
  if (*secretlen < info->Nsecret) {
    (ERR_new(), ERR_set_debug("providers/implementations/kem/ec_kem.c", 661, __func__), ERR_set_error)(57, 142, "*secretlen too small");
    return 0;
  }
  if (*enclen < info->Nenc) {
    (ERR_new(), ERR_set_debug("providers/implementations/kem/ec_kem.c", 665, __func__), ERR_set_error)(57, 142, "*enclen too small");
    return 0;
  }
  sender_ephemkey = derivekey(ctx, ctx->ikm, ctx->ikmlen);
  if (sender_ephemkey == ((void *)0))
    goto err;
  if (!ecpubkey_todata(sender_ephemkey, sender_pub, &sender_publen, (sizeof((sender_pub)))) || !ecpubkey_todata(ctx->recipient_key, recipient_pub, &recipient_publen, (sizeof((recipient_pub)))))
    goto err;
  if (sender_publen != info->Npk || recipient_publen != sender_publen) {
    (ERR_new(), ERR_set_debug("providers/implementations/kem/ec_kem.c", 681, __func__), ERR_set_error)(57, 158, "Invalid public key");
    goto err;
  }
  if (!derive_secret(ctx, secret, sender_ephemkey, ctx->recipient_key, ctx->sender_authkey, ctx->recipient_key, sender_pub, recipient_pub))
    goto err;
  memcpy(enc, sender_pub, sender_publen);
  *enclen = sender_publen;
  *secretlen = info->Nsecret;
  ret = 1;
  err:
  EC_KEY_free(sender_ephemkey);
  return ret;
}

c_fn static int dhkem_decap(PROV_EC_CTX * ctx, unsigned char * secret, size_t * secretlen, const unsigned char * enc, size_t enclen) {
  int ret = 0;
  EC_KEY * sender_ephempubkey = ((void *)0);
  const OSSL_HPKE_KEM_INFO * info = ctx->info;
  unsigned char recipient_pub[133];
  size_t recipient_publen;
  size_t encodedpublen = info->Npk;
  if (secret == ((void *)0)) {
    *secretlen = info->Nsecret;
    return 1;
  }
  if (*secretlen < info->Nsecret) {
    (ERR_new(), ERR_set_debug("providers/implementations/kem/ec_kem.c", 734, __func__), ERR_set_error)(57, 142, "*secretlen too small");
    return 0;
  }
  if (enclen != encodedpublen) {
    (ERR_new(), ERR_set_debug("providers/implementations/kem/ec_kem.c", 738, __func__), ERR_set_error)(57, 158, "Invalid enc public key");
    return 0;
  }
  sender_ephempubkey = eckey_frompub(ctx->recipient_key, enc, enclen);
  if (sender_ephempubkey == ((void *)0))
    goto err;
  if (!ecpubkey_todata(ctx->recipient_key, recipient_pub, &recipient_publen, (sizeof((recipient_pub)))))
    goto err;
  if (recipient_publen != encodedpublen) {
    (ERR_new(), ERR_set_debug("providers/implementations/kem/ec_kem.c", 749, __func__), ERR_set_error)(57, 158, "Invalid recipient public key");
    goto err;
  }
  if (!derive_secret(ctx, secret, ctx->recipient_key, sender_ephempubkey, ctx->recipient_key, ctx->sender_authkey, enc, recipient_pub))
    goto err;
  *secretlen = info->Nsecret;
  ret = 1;
  err:
  EC_KEY_free(sender_ephempubkey);
  return ret;
}

c_fn static int eckem_encapsulate(void * vctx, unsigned char * out, size_t * outlen, unsigned char * secret, size_t * secretlen) {
  PROV_EC_CTX * ctx = (PROV_EC_CTX *)vctx;
  switch (ctx->mode) {
  case 1:
    return dhkem_encap(ctx, out, outlen, secret, secretlen);
  default:
    (ERR_new(), ERR_set_debug("providers/implementations/kem/ec_kem.c", 774, __func__), ERR_set_error)((57), (125), ((void *)0));
  return -2;
  }
}

c_fn static int eckem_decapsulate(void * vctx, unsigned char * out, size_t * outlen, const unsigned char * in, size_t inlen) {
  PROV_EC_CTX * ctx = (PROV_EC_CTX *)vctx;
  switch (ctx->mode) {
  case 1:
    return dhkem_decap(ctx, out, outlen, in, inlen);
  default:
    (ERR_new(), ERR_set_debug("providers/implementations/kem/ec_kem.c", 788, __func__), ERR_set_error)((57), (125), ((void *)0));
  return -2;
  }
}

c_global const OSSL_DISPATCH ossl_ec_asym_kem_functions[11] = {
  { 1, (void (*)(void))eckem_newctx }, { 2, (void (*)(void))eckem_encapsulate_init }, { 3, (void (*)(void))eckem_encapsulate }, { 4, (void (*)(void))eckem_decapsulate_init }, { 5, (void (*)(void))eckem_decapsulate }, { 6, (void (*)(void))eckem_freectx }, { 10, (void (*)(void))eckem_set_ctx_params }, { 11, (void (*)(void))eckem_settable_ctx_params },
  { 12, (void (*)(void))eckem_auth_encapsulate_init }, { 13, (void (*)(void))eckem_auth_decapsulate_init }, { 0, ((void *)0) }
};

c_tu_end sourceTU

end OpenSSL.ProvidersImplementationsKem.EcKem
