import C99.DSL

set_option maxRecDepth 2000000
set_option maxHeartbeats 0

namespace OpenSSL.ProvidersImplementationsKem.EcxKem

open C99

c_tu_begin sourceTU "providers/implementations/kem/ecx_kem.c"


c_typedef unsigned long size_t;

c_pp "extern void * memcpy(void *restrict, const void *restrict, size_t) __attribute__((nothrow, nonnull(1, 2)));"
c_proto extern void * memcpy(void * __dest, const void * __src, size_t __n);

c_pp "extern void * memset(void *, int, size_t) __attribute__((nothrow, nonnull(1)));"
c_proto extern void * memset(void * __s, int __c, size_t __n);

c_pp "extern int strcmp(const char *, const char *) __attribute__((nothrow, pure, nonnull(1, 2)));"
c_proto extern int strcmp(const char * __s1, const char * __s2);

c_typedef unsigned char __uint8_t;

c_typedef unsigned short __uint16_t;

c_typedef __uint8_t uint8_t;

c_typedef __uint16_t uint16_t;

c_fwd struct evp_kdf_ctx_st;

c_typedef struct evp_kdf_ctx_st EVP_KDF_CTX;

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

c_proto int OSSL_PARAM_is_internal_name(const void * ptr);

c_proto OSSL_PARAM OSSL_PARAM_construct_octet_string(const char * key, void * buf, size_t bsize);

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

c_fwd struct bio_method_st;

c_typedef struct bio_method_st BIO_METHOD;

c_global extern const char *const OSSL_KEM_PARAM_ikme;

c_global extern const char *const OSSL_KEM_PARAM_operation;

c_global extern const char *const OSSL_PKEY_PARAM_pub_key;

c_proto void EVP_KDF_CTX_free(EVP_KDF_CTX * ctx);

c_proto void ERR_new(void);

c_proto void ERR_set_debug(const char * file, int line, const char * func);

c_proto void ERR_set_error(int lib, int reason, const char * fmt, ...);

c_proto int RAND_priv_bytes_ex(OSSL_LIB_CTX * ctx, unsigned char * buf, size_t num, unsigned int strength);

c_struct prov_ctx_st {
  const OSSL_CORE_HANDLE * handle;
  OSSL_LIB_CTX * libctx;
  BIO_METHOD * corebiometh;
  OSSL_FUNC_core_get_params_fn * core_get_params;
};

c_typedef struct prov_ctx_st PROV_CTX;

c_proto OSSL_LIB_CTX * ossl_prov_ctx_get0_libctx(PROV_CTX * ctx);

c_fwd struct ecx_key_st;

c_typedef struct ecx_key_st ECX_KEY;

c_proto int ossl_prov_is_running(void);

c_proto int ossl_ecx_dhkem_derive_private(ECX_KEY * ecx, unsigned char * privout, const unsigned char * ikm, size_t ikmlen);

c_typedef struct {
  _Atomic(int) val;
} CRYPTO_REF_COUNT;

c_typedef enum { ECX_KEY_TYPE_X25519, ECX_KEY_TYPE_X448, ECX_KEY_TYPE_ED25519, ECX_KEY_TYPE_ED448 } ECX_KEY_TYPE;

c_struct ecx_key_st {
  OSSL_LIB_CTX * libctx;
  char * propq;
  unsigned int haspubkey : 1;
  unsigned char pubkey[57];
  unsigned char * privkey;
  size_t keylen;
  ECX_KEY_TYPE type;
  CRYPTO_REF_COUNT references;
};

c_proto ECX_KEY * ossl_ecx_key_new(OSSL_LIB_CTX * libctx, ECX_KEY_TYPE type, int haspubkey, const char * propq);

c_proto unsigned char * ossl_ecx_key_allocate_privkey(ECX_KEY * key);

c_proto void ossl_ecx_key_free(ECX_KEY * key);

c_proto int ossl_ecx_key_up_ref(ECX_KEY * key);

c_proto int ossl_ecx_compute_key(ECX_KEY * peer, ECX_KEY * priv, size_t keylen, unsigned char * secret, size_t * secretlen, size_t outlen);

c_proto int ossl_ecx_public_from_private(ECX_KEY * key);

c_proto int ossl_ecx_key_fromdata(ECX_KEY * ecx, const OSSL_PARAM * param_pub_key, const OSSL_PARAM * param_priv_key, int include_private);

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

c_proto int ossl_eckem_modename2id(const char * name);

c_pp "__attribute__((unused))"
c_global static const OSSL_PARAM ecxkem_set_ctx_params_list[3] = { { (("operation")), (4), ((((void *)0))), (0), ((size_t)-1) }, { (("ikme")), (5), ((((void *)0))), (0), ((size_t)-1) }, { ((void *)0), 0, ((void *)0), 0, 0 } };

c_struct ecxkem_set_ctx_params_st {
  OSSL_PARAM * ikme;
  OSSL_PARAM * op;
};

c_pp "__attribute__((unused))"
c_fn static int ecxkem_set_ctx_params_decoder(const OSSL_PARAM * p, struct ecxkem_set_ctx_params_st * r) {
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
            (ERR_new(), ERR_set_debug("./providers/implementations/kem/ecx_kem.inc", 64, __func__), ERR_set_error)(57, 252, "param %s is repeated", s);
            return 0;
          }
          r->ikme = (OSSL_PARAM *)p;
        }
      break;
      case 'o':
        if (__builtin_expect(!!(strcmp("peration", s + 1) == 0), 1)) {
          ossl_kem_param_operation:
          if (__builtin_expect(!!(r->op != ((void *)0)), 0)) {
            (ERR_new(), ERR_set_debug("./providers/implementations/kem/ecx_kem.inc", 76, __func__), ERR_set_error)(57, 252, "param %s is repeated", s);
            return 0;
          }
          r->op = (OSSL_PARAM *)p;
        }
      }
    }
  return 1;
}

c_global static const char LABEL_KEM[4] = "KEM";

c_typedef struct {
  ECX_KEY * recipient_key;
  ECX_KEY * sender_authkey;
  OSSL_LIB_CTX * libctx;
  char * propq;
  unsigned int mode;
  unsigned int op;
  unsigned char * ikm;
  size_t ikmlen;
  const char * kdfname;
  const OSSL_HPKE_KEM_INFO * info;
} PROV_ECX_CTX;

c_proto static void * ecxkem_newctx(void * arg0);

c_proto static int ecxkem_encapsulate_init(void * arg0, void * arg1, const OSSL_PARAM * arg2);

c_proto static int ecxkem_encapsulate(void * arg0, unsigned char * arg1, size_t * arg2, unsigned char * arg3, size_t * arg4);

c_proto static int ecxkem_decapsulate_init(void * arg0, void * arg1, const OSSL_PARAM * arg2);

c_proto static int ecxkem_decapsulate(void * arg0, unsigned char * arg1, size_t * arg2, const unsigned char * arg3, size_t arg4);

c_proto static void ecxkem_freectx(void * arg0);

c_proto static int ecxkem_set_ctx_params(void * arg0, const OSSL_PARAM * arg1);

c_proto static int ecxkem_auth_encapsulate_init(void * arg0, void * arg1, void * arg2, const OSSL_PARAM * arg3);

c_proto static int ecxkem_auth_decapsulate_init(void * arg0, void * arg1, void * arg2, const OSSL_PARAM * arg3);

c_fn static const OSSL_HPKE_KEM_INFO * get_kem_info(ECX_KEY * ecx) {
  const char * name = ((void *)0);
  if (ecx->type == ECX_KEY_TYPE_X25519)
    name = "X25519";
  else
    name = "X448";
  return ossl_HPKE_KEM_INFO_find_curve(name);
}

c_fn static int recipient_key_set(PROV_ECX_CTX * ctx, ECX_KEY * ecx) {
  ossl_ecx_key_free(ctx->recipient_key);
  ctx->recipient_key = ((void *)0);
  if (ecx != ((void *)0)) {
    ctx->info = get_kem_info(ecx);
    if (ctx->info == ((void *)0))
      return -2;
    ctx->kdfname = "HKDF";
    if (!ossl_ecx_key_up_ref(ecx))
      return 0;
    ctx->recipient_key = ecx;
  }
  return 1;
}

c_fn static int sender_authkey_set(PROV_ECX_CTX * ctx, ECX_KEY * ecx) {
  ossl_ecx_key_free(ctx->sender_authkey);
  ctx->sender_authkey = ((void *)0);
  if (ecx != ((void *)0)) {
    if (!ossl_ecx_key_up_ref(ecx))
      return 0;
    ctx->sender_authkey = ecx;
  }
  return 1;
}

c_fn static ECX_KEY * ecxkey_pubfromdata(PROV_ECX_CTX * ctx, const unsigned char * pubbuf, size_t pubbuflen) {
  ECX_KEY * ecx = ((void *)0);
  OSSL_PARAM pub;
  pub = OSSL_PARAM_construct_octet_string(OSSL_PKEY_PARAM_pub_key, (char *)pubbuf, pubbuflen);
  ecx = ossl_ecx_key_new(ctx->libctx, ctx->recipient_key->type, 1, ctx->propq);
  if (ecx == ((void *)0))
    return ((void *)0);
  if (ossl_ecx_key_fromdata(ecx, &pub, ((void *)0), 0) <= 0) {
    ossl_ecx_key_free(ecx);
    ecx = ((void *)0);
  }
  return ecx;
}

c_fn static unsigned char * ecx_pubkey(ECX_KEY * ecx) {
  if (ecx == ((void *)0) || !ecx->haspubkey) {
    (ERR_new(), ERR_set_debug("providers/implementations/kem/ecx_kem.c", 153, __func__), ERR_set_error)((57), (220), ((void *)0));
    return 0;
  }
  return ecx->pubkey;
}

c_fn static void * ecxkem_newctx(void * provctx) {
  PROV_ECX_CTX * ctx = CRYPTO_zalloc((sizeof(PROV_ECX_CTX)), "providers/implementations/kem/ecx_kem.c", 161);
  if (ctx == ((void *)0))
    return ((void *)0);
  ctx->libctx = ossl_prov_ctx_get0_libctx((provctx));
  ctx->mode = 1;
  return ctx;
}

c_fn static void ecxkem_freectx(void * vectx) {
  PROV_ECX_CTX * ctx = (PROV_ECX_CTX *)vectx;
  CRYPTO_clear_free(ctx->ikm, ctx->ikmlen, "providers/implementations/kem/ecx_kem.c", 175);
  recipient_key_set(ctx, ((void *)0));
  sender_authkey_set(ctx, ((void *)0));
  CRYPTO_free(ctx, "providers/implementations/kem/ecx_kem.c", 178);
}

c_fn static int ecx_match_params(const ECX_KEY * key1, const ECX_KEY * key2) {
  return (key1->type == key2->type && key1->keylen == key2->keylen);
}

c_fn static int ecx_key_check(const ECX_KEY * ecx, int requires_privatekey) {
  if (ecx->privkey == ((void *)0))
    return (requires_privatekey == 0);
  return 1;
}

c_fn static int ecxkem_init(void * vecxctx, int operation, void * vecx, void * vauth, const OSSL_PARAM * params) {
  int rv;
  PROV_ECX_CTX * ctx = (PROV_ECX_CTX *)vecxctx;
  ECX_KEY * ecx = vecx;
  ECX_KEY * auth = vauth;
  if (!ossl_prov_is_running())
    return 0;
  if (!ecx_key_check(ecx, operation == (1 << 13)))
    return 0;
  rv = recipient_key_set(ctx, ecx);
  if (rv <= 0)
    return rv;
  if (auth != ((void *)0)) {
    if (!ecx_match_params(auth, ctx->recipient_key) || !ecx_key_check(auth, operation == (1 << 12)) || !sender_authkey_set(ctx, auth))
      return 0;
  }
  ctx->op = operation;
  return ecxkem_set_ctx_params(vecxctx, params);
}

c_fn static int ecxkem_encapsulate_init(void * vecxctx, void * vecx, const OSSL_PARAM * params) {
  return ecxkem_init(vecxctx, (1 << 12), vecx, ((void *)0), params);
}

c_fn static int ecxkem_decapsulate_init(void * vecxctx, void * vecx, const OSSL_PARAM * params) {
  return ecxkem_init(vecxctx, (1 << 13), vecx, ((void *)0), params);
}

c_fn static int ecxkem_auth_encapsulate_init(void * vctx, void * vecx, void * vauthpriv, const OSSL_PARAM * params) {
  return ecxkem_init(vctx, (1 << 12), vecx, vauthpriv, params);
}

c_fn static int ecxkem_auth_decapsulate_init(void * vctx, void * vecx, void * vauthpub, const OSSL_PARAM * params) {
  return ecxkem_init(vctx, (1 << 13), vecx, vauthpub, params);
}

c_fn static int ecxkem_set_ctx_params(void * vctx, const OSSL_PARAM * params) {
  PROV_ECX_CTX * ctx = (PROV_ECX_CTX *)vctx;
  struct ecxkem_set_ctx_params_st p;
  int mode;
  if (ctx == ((void *)0) || !ecxkem_set_ctx_params_decoder(params, &p))
    return 0;
  if (p.ikme != ((void *)0)) {
    void * tmp = ((void *)0);
    size_t tmplen = 0;
    if (p.ikme->data != ((void *)0) && p.ikme->data_size != 0) {
      if (!OSSL_PARAM_get_octet_string(p.ikme, &tmp, 0, &tmplen))
        return 0;
    }
    CRYPTO_clear_free(ctx->ikm, ctx->ikmlen, "providers/implementations/kem/ecx_kem.c", 262);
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

c_fn static const OSSL_PARAM * ecxkem_settable_ctx_params(void * vctx, void * provctx) {
  return ecxkem_set_ctx_params_list;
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

c_fn int ossl_ecx_dhkem_derive_private(ECX_KEY * ecx, unsigned char * privout, const unsigned char * ikm, size_t ikmlen) {
  int ret = 0;
  EVP_KDF_CTX * kdfctx = ((void *)0);
  unsigned char prk[64];
  uint8_t suiteid[2];
  const OSSL_HPKE_KEM_INFO * info = get_kem_info(ecx);
  if (ikmlen < info->Nsk) {
    (ERR_new(), ERR_set_debug("providers/implementations/kem/ecx_kem.c", 342, __func__), ERR_set_error)(57, 230, "ikm length is :%zu, should be at least %zu", ikmlen, info->Nsk);
    goto err;
  }
  kdfctx = ossl_kdf_ctx_create("HKDF", info->mdname, ecx->libctx, ecx->propq);
  if (kdfctx == ((void *)0))
    return 0;
  suiteid[0] = info->kem_id / 256;
  suiteid[1] = info->kem_id % 256;
  if (!ossl_hpke_labeled_extract(kdfctx, prk, info->Nsecret, ((void *)0), 0, LABEL_KEM, suiteid, (sizeof((suiteid))), "dkp_prk", ikm, ikmlen))
    goto err;
  if (!ossl_hpke_labeled_expand(kdfctx, privout, info->Nsk, prk, info->Nsecret, LABEL_KEM, suiteid, (sizeof((suiteid))), "sk", ((void *)0), 0))
    goto err;
  ret = 1;
  err:
  OPENSSL_cleanse(prk, (sizeof((prk))));
  EVP_KDF_CTX_free(kdfctx);
  return ret;
}

c_fn static ECX_KEY * derivekey(PROV_ECX_CTX * ctx, const unsigned char * ikm, size_t ikmlen) {
  int ok = 0;
  ECX_KEY * key;
  unsigned char * privkey;
  unsigned char * seed = (unsigned char *)ikm;
  size_t seedlen = ikmlen;
  unsigned char tmpbuf[66];
  const OSSL_HPKE_KEM_INFO * info = ctx->info;
  key = ossl_ecx_key_new(ctx->libctx, ctx->recipient_key->type, 0, ctx->propq);
  if (key == ((void *)0))
    return ((void *)0);
  privkey = ossl_ecx_key_allocate_privkey(key);
  if (privkey == ((void *)0))
    goto err;
  if (seed == ((void *)0) || seedlen == 0) {
    if (info->Nsk > (sizeof((tmpbuf))))
      goto err;
    if (RAND_priv_bytes_ex(ctx->libctx, tmpbuf, info->Nsk, 0) <= 0)
      goto err;
    seed = tmpbuf;
    seedlen = info->Nsk;
  }
  if (!ossl_ecx_dhkem_derive_private(key, privkey, seed, seedlen))
    goto err;
  if (!ossl_ecx_public_from_private(key))
    goto err;
  key->haspubkey = 1;
  ok = 1;
  err:
  if (!ok) {
    ossl_ecx_key_free(key);
    key = ((void *)0);
  }
  if (seed != ikm)
    OPENSSL_cleanse(seed, seedlen);
  return key;
}

c_fn static int generate_ecxdhkm(const ECX_KEY * sender, const ECX_KEY * peer, unsigned char * out, size_t maxout, unsigned int secretsz) {
  size_t len = 0;
  return ossl_ecx_compute_key((ECX_KEY *)peer, (ECX_KEY *)sender, sender->keylen, out, &len, maxout);
}

c_fn static int derive_secret(PROV_ECX_CTX * ctx, unsigned char * secret, const ECX_KEY * privkey1, const ECX_KEY * peerkey1, const ECX_KEY * privkey2, const ECX_KEY * peerkey2, const unsigned char * sender_pub, const unsigned char * recipient_pub) {
  int ret = 0;
  EVP_KDF_CTX * kdfctx = ((void *)0);
  unsigned char * sender_authpub = ((void *)0);
  unsigned char dhkm[112];
  unsigned char kemctx[168];
  size_t kemctxlen = 0;
  size_t dhkmlen = 0;
  const OSSL_HPKE_KEM_INFO * info = ctx->info;
  int auth = ctx->sender_authkey != ((void *)0);
  size_t encodedkeylen = info->Npk;
  if (!generate_ecxdhkm(privkey1, peerkey1, dhkm, (sizeof((dhkm))), (unsigned int)encodedkeylen))
    goto err;
  dhkmlen = encodedkeylen;
  if (auth) {
    if (!generate_ecxdhkm(privkey2, peerkey2, dhkm + dhkmlen, (sizeof((dhkm))) - dhkmlen, (unsigned int)encodedkeylen))
      goto err;
    sender_authpub = ecx_pubkey(ctx->sender_authkey);
    if (sender_authpub == ((void *)0))
      goto err;
    dhkmlen += encodedkeylen;
  }
  kemctxlen = encodedkeylen + dhkmlen;
  if (kemctxlen > (sizeof((kemctx))))
    goto err;
  memcpy(kemctx, sender_pub, encodedkeylen);
  memcpy(kemctx + encodedkeylen, recipient_pub, encodedkeylen);
  if (auth)
    memcpy(kemctx + 2 * encodedkeylen, sender_authpub, encodedkeylen);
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

c_fn static int dhkem_encap(PROV_ECX_CTX * ctx, unsigned char * enc, size_t * enclen, unsigned char * secret, size_t * secretlen) {
  int ret = 0;
  ECX_KEY * sender_ephemkey = ((void *)0);
  unsigned char * sender_ephempub;
  unsigned char * recipient_pub;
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
    (ERR_new(), ERR_set_debug("providers/implementations/kem/ecx_kem.c", 559, __func__), ERR_set_error)(57, 142, "*secretlen too small");
    return 0;
  }
  if (*enclen < info->Nenc) {
    (ERR_new(), ERR_set_debug("providers/implementations/kem/ecx_kem.c", 563, __func__), ERR_set_error)(57, 142, "*enclen too small");
    return 0;
  }
  sender_ephemkey = derivekey(ctx, ctx->ikm, ctx->ikmlen);
  sender_ephempub = ecx_pubkey(sender_ephemkey);
  recipient_pub = ecx_pubkey(ctx->recipient_key);
  if (sender_ephempub == ((void *)0) || recipient_pub == ((void *)0))
    goto err;
  if (!derive_secret(ctx, secret, sender_ephemkey, ctx->recipient_key, ctx->sender_authkey, ctx->recipient_key, sender_ephempub, recipient_pub))
    goto err;
  memcpy(enc, sender_ephempub, info->Nenc);
  *enclen = info->Nenc;
  *secretlen = info->Nsecret;
  ret = 1;
  err:
  ossl_ecx_key_free(sender_ephemkey);
  return ret;
}

c_fn static int dhkem_decap(PROV_ECX_CTX * ctx, unsigned char * secret, size_t * secretlen, const unsigned char * enc, size_t enclen) {
  int ret = 0;
  ECX_KEY * recipient_privkey = ctx->recipient_key;
  ECX_KEY * sender_ephempubkey = ((void *)0);
  const OSSL_HPKE_KEM_INFO * info = ctx->info;
  unsigned char * recipient_pub;
  if (secret == ((void *)0)) {
    *secretlen = info->Nsecret;
    return 1;
  }
  if (*secretlen < info->Nsecret) {
    (ERR_new(), ERR_set_debug("providers/implementations/kem/ecx_kem.c", 622, __func__), ERR_set_error)(57, 142, "*secretlen too small");
    return 0;
  }
  if (enclen != info->Nenc) {
    (ERR_new(), ERR_set_debug("providers/implementations/kem/ecx_kem.c", 626, __func__), ERR_set_error)(57, 158, "Invalid enc public key");
    return 0;
  }
  sender_ephempubkey = ecxkey_pubfromdata(ctx, enc, enclen);
  if (sender_ephempubkey == ((void *)0))
    goto err;
  recipient_pub = ecx_pubkey(recipient_privkey);
  if (recipient_pub == ((void *)0))
    goto err;
  if (!derive_secret(ctx, secret, ctx->recipient_key, sender_ephempubkey, ctx->recipient_key, ctx->sender_authkey, enc, recipient_pub))
    goto err;
  *secretlen = info->Nsecret;
  ret = 1;
  err:
  ossl_ecx_key_free(sender_ephempubkey);
  return ret;
}

c_fn static int ecxkem_encapsulate(void * vctx, unsigned char * out, size_t * outlen, unsigned char * secret, size_t * secretlen) {
  PROV_ECX_CTX * ctx = (PROV_ECX_CTX *)vctx;
  switch (ctx->mode) {
  case 1:
    return dhkem_encap(ctx, out, outlen, secret, secretlen);
  default:
    (ERR_new(), ERR_set_debug("providers/implementations/kem/ecx_kem.c", 661, __func__), ERR_set_error)((57), (125), ((void *)0));
  return -2;
  }
}

c_fn static int ecxkem_decapsulate(void * vctx, unsigned char * out, size_t * outlen, const unsigned char * in, size_t inlen) {
  PROV_ECX_CTX * ctx = (PROV_ECX_CTX *)vctx;
  switch (ctx->mode) {
  case 1:
    return dhkem_decap(vctx, out, outlen, in, inlen);
  default:
    (ERR_new(), ERR_set_debug("providers/implementations/kem/ecx_kem.c", 675, __func__), ERR_set_error)((57), (125), ((void *)0));
  return -2;
  }
}

c_global const OSSL_DISPATCH ossl_ecx_asym_kem_functions[11] = {
  { 1, (void (*)(void))ecxkem_newctx }, { 2, (void (*)(void))ecxkem_encapsulate_init }, { 3, (void (*)(void))ecxkem_encapsulate }, { 4, (void (*)(void))ecxkem_decapsulate_init }, { 5, (void (*)(void))ecxkem_decapsulate }, { 6, (void (*)(void))ecxkem_freectx }, { 10, (void (*)(void))ecxkem_set_ctx_params }, { 11, (void (*)(void))ecxkem_settable_ctx_params },
  { 12, (void (*)(void))ecxkem_auth_encapsulate_init }, { 13, (void (*)(void))ecxkem_auth_decapsulate_init }, { 0, ((void *)0) }
};

c_tu_end sourceTU

end OpenSSL.ProvidersImplementationsKem.EcxKem
