import C99.DSL

set_option maxRecDepth 2000000
set_option maxHeartbeats 0

namespace OpenSSL.ProvidersImplementationsKem.RsaKem

open C99

c_tu_begin sourceTU "providers/implementations/kem/rsa_kem.c"


c_typedef unsigned long size_t;

c_fwd struct bignum_st;

c_typedef struct bignum_st BIGNUM;

c_fwd struct bignum_ctx;

c_typedef struct bignum_ctx BN_CTX;

c_fwd struct rsa_st;

c_typedef struct rsa_st RSA;

c_fwd struct ossl_lib_ctx_st;

c_typedef struct ossl_lib_ctx_st OSSL_LIB_CTX;

c_fwd struct ossl_dispatch_st;

c_typedef struct ossl_dispatch_st OSSL_DISPATCH;

c_fwd struct ossl_item_st;

c_typedef struct ossl_item_st OSSL_ITEM;

c_fwd struct ossl_param_st;

c_typedef struct ossl_param_st OSSL_PARAM;

c_fwd struct ossl_core_handle_st;

c_typedef struct ossl_core_handle_st OSSL_CORE_HANDLE;

c_struct ossl_dispatch_st {
  int function_id;
  void (*function)(void);
};

c_struct ossl_item_st {
  unsigned int id;
  void * ptr;
};

c_struct ossl_param_st {
  const char * key;
  unsigned int data_type;
  void * data;
  size_t data_size;
  size_t return_size;
};

c_proto int OPENSSL_strcasecmp(const char * s1, const char * s2);

c_pp "void * CRYPTO_zalloc(size_t, const char *, int) __attribute__((malloc));"
c_proto void * CRYPTO_zalloc(size_t num, const char * file, int line);

c_proto void CRYPTO_free(void * ptr, const char * file, int line);

c_proto void OPENSSL_cleanse(void * ptr, size_t len);

c_pp "extern void * memset(void *, int, size_t) __attribute__((nothrow, nonnull(1)));"
c_proto extern void * memset(void * __s, int __c, size_t __n);

c_pp "extern int strcmp(const char *, const char *) __attribute__((nothrow, pure, nonnull(1, 2)));"
c_proto extern int strcmp(const char * __s1, const char * __s2);

c_typedef unsigned long BN_ULONG;

c_proto const BIGNUM * BN_value_one(void);

c_proto BN_CTX * BN_CTX_secure_new_ex(OSSL_LIB_CTX * ctx);

c_proto void BN_CTX_free(BN_CTX * c);

c_proto void BN_CTX_start(BN_CTX * ctx);

c_proto BIGNUM * BN_CTX_get(BN_CTX * ctx);

c_proto void BN_CTX_end(BN_CTX * ctx);

c_proto int BN_priv_rand_range_ex(BIGNUM * r, const BIGNUM * range, unsigned int strength, BN_CTX * ctx);

c_proto BIGNUM * BN_new(void);

c_proto BIGNUM * BN_copy(BIGNUM * a, const BIGNUM * b);

c_proto BIGNUM * BN_bin2bn(const unsigned char * s, int len, BIGNUM * ret);

c_proto int BN_bn2binpad(const BIGNUM * a, unsigned char * to, int tolen);

c_proto int BN_add_word(BIGNUM * a, BN_ULONG w);

c_proto int BN_sub_word(BIGNUM * a, BN_ULONG w);

c_proto int BN_cmp(const BIGNUM * a, const BIGNUM * b);

c_proto void BN_free(BIGNUM * a);

c_proto int BN_ucmp(const BIGNUM * a, const BIGNUM * b);

c_proto int OSSL_PARAM_is_internal_name(const void * ptr);

c_typedef_fn int OSSL_FUNC_core_get_params_fn(const OSSL_CORE_HANDLE *, OSSL_PARAM *);

c_typedef_fn void * OSSL_FUNC_kem_newctx_fn(void *);

c_typedef_fn int OSSL_FUNC_kem_encapsulate_init_fn(void *, void *, const OSSL_PARAM *);

c_typedef_fn int OSSL_FUNC_kem_encapsulate_fn(void *, unsigned char *, size_t *, unsigned char *, size_t *);

c_typedef_fn int OSSL_FUNC_kem_decapsulate_init_fn(void *, void *, const OSSL_PARAM *);

c_typedef_fn int OSSL_FUNC_kem_decapsulate_fn(void *, unsigned char *, size_t *, const unsigned char *, size_t);

c_typedef_fn void OSSL_FUNC_kem_freectx_fn(void *);

c_typedef_fn void * OSSL_FUNC_kem_dupctx_fn(void *);

c_typedef_fn int OSSL_FUNC_kem_get_ctx_params_fn(void *, OSSL_PARAM *);

c_typedef_fn const OSSL_PARAM * OSSL_FUNC_kem_gettable_ctx_params_fn(void *, void *);

c_typedef_fn int OSSL_FUNC_kem_set_ctx_params_fn(void *, const OSSL_PARAM *);

c_typedef_fn const OSSL_PARAM * OSSL_FUNC_kem_settable_ctx_params_fn(void *, void *);

c_fwd struct bio_method_st;

c_typedef struct bio_method_st BIO_METHOD;

c_global extern const char *const OSSL_KEM_PARAM_operation;

c_proto extern int RSA_size(const RSA * rsa);

c_proto extern void RSA_get0_key(const RSA * r, const BIGNUM * * n, const BIGNUM * * e, const BIGNUM * * d);

c_proto extern const BIGNUM * RSA_get0_n(const RSA * d);

c_proto extern int RSA_public_encrypt(int flen, const unsigned char * from, unsigned char * to, RSA * rsa, int padding);

c_proto extern int RSA_private_decrypt(int flen, const unsigned char * from, unsigned char * to, RSA * rsa, int padding);

c_proto extern void RSA_free(RSA * r);

c_proto extern int RSA_up_ref(RSA * r);

c_proto void ERR_new(void);

c_proto void ERR_set_debug(const char * file, int line, const char * func);

c_proto void ERR_set_error(int lib, int reason, const char * fmt, ...);

c_proto OSSL_LIB_CTX * ossl_rsa_get0_libctx(RSA * r);

c_struct prov_ctx_st {
  const OSSL_CORE_HANDLE * handle;
  OSSL_LIB_CTX * libctx;
  BIO_METHOD * corebiometh;
  OSSL_FUNC_core_get_params_fn * core_get_params;
};

c_typedef struct prov_ctx_st PROV_CTX;

c_proto OSSL_LIB_CTX * ossl_prov_ctx_get0_libctx(PROV_CTX * ctx);

c_proto int ossl_prov_is_running(void);

c_proto int ossl_rsa_key_op_get_protect(const RSA * rsa, int operation, int * outprotect);

c_pp "__attribute__((unused))"
c_global static const OSSL_PARAM rsakem_get_ctx_params_list[1] = { { ((void *)0), 0, ((void *)0), 0, 0 } };

c_struct rsakem_get_ctx_params_st {
  int dummy;
};

c_pp "__attribute__((unused))"
c_fn static int rsakem_get_ctx_params_decoder(const OSSL_PARAM * p, struct rsakem_get_ctx_params_st * r) {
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

c_pp "__attribute__((unused))"
c_global static const OSSL_PARAM rsakem_set_ctx_params_list[2] = { { (("operation")), (4), ((((void *)0))), (0), ((size_t)-1) }, { ((void *)0), 0, ((void *)0), 0, 0 } };

c_struct rsakem_set_ctx_params_st {
  OSSL_PARAM * op;
};

c_pp "__attribute__((unused))"
c_fn static int rsakem_set_ctx_params_decoder(const OSSL_PARAM * p, struct rsakem_set_ctx_params_st * r) {
  const char * s;
  memset(r, 0, (sizeof((*r))));
  if (p != ((void *)0))
    for (; (s = p->key) != ((void *)0); p++) {
      if (OSSL_PARAM_is_internal_name(s))
        switch (s == OSSL_KEM_PARAM_operation ? 3458 : -1) {
        default:
          break;
        case 3458:
          goto ossl_kem_param_operation;
        }
      switch (s[0]) {
      default:
        break;
      case 'k':
        break;
      case 'o':
        if (__builtin_expect(!!(strcmp("peration", s + 1) == 0), 1)) {
          ossl_kem_param_operation:
          if (__builtin_expect(!!(r->op != ((void *)0)), 0)) {
            (ERR_new(), ERR_set_debug("./providers/implementations/kem/rsa_kem.inc", 147, __func__), ERR_set_error)(57, 252, "param %s is repeated", s);
            return 0;
          }
          r->op = (OSSL_PARAM *)p;
        }
      }
    }
  return 1;
}

c_proto static void * rsakem_newctx(void * arg0);

c_proto static int rsakem_encapsulate_init(void * arg0, void * arg1, const OSSL_PARAM * arg2);

c_proto static int rsakem_generate(void * arg0, unsigned char * arg1, size_t * arg2, unsigned char * arg3, size_t * arg4);

c_proto static int rsakem_decapsulate_init(void * arg0, void * arg1, const OSSL_PARAM * arg2);

c_proto static int rsakem_recover(void * arg0, unsigned char * arg1, size_t * arg2, const unsigned char * arg3, size_t arg4);

c_proto static void rsakem_freectx(void * arg0);

c_proto static void * rsakem_dupctx(void * arg0);

c_proto static int rsakem_get_ctx_params(void * arg0, OSSL_PARAM * arg1);

c_proto static const OSSL_PARAM * rsakem_gettable_ctx_params(void * arg0, void * arg1);

c_proto static int rsakem_set_ctx_params(void * arg0, const OSSL_PARAM * arg1);

c_proto static const OSSL_PARAM * rsakem_settable_ctx_params(void * arg0, void * arg1);

c_typedef struct {
  OSSL_LIB_CTX * libctx;
  RSA * rsa;
  int op;
} PROV_RSA_CTX;

c_global static const OSSL_ITEM rsakem_opname_id_map[1] = { { 0, "RSASVE" } };

c_fn static int name2id(const char * name, const OSSL_ITEM * map, size_t sz) {
  size_t i;
  if (name == ((void *)0))
    return -1;
  for (i = 0; i < sz; ++i) {
    if (OPENSSL_strcasecmp(map[i].ptr, name) == 0)
      return map[i].id;
  }
  return -1;
}

c_fn static int rsakem_opname2id(const char * name) {
  return name2id(name, rsakem_opname_id_map, ((sizeof((rsakem_opname_id_map))) / (sizeof(((rsakem_opname_id_map)[0])))));
}

c_fn static void * rsakem_newctx(void * provctx) {
  PROV_RSA_CTX * prsactx;
  if (!ossl_prov_is_running())
    return ((void *)0);
  prsactx = CRYPTO_zalloc((sizeof(PROV_RSA_CTX)), "providers/implementations/kem/rsa_kem.c", 100);
  if (prsactx == ((void *)0))
    return ((void *)0);
  prsactx->libctx = ossl_prov_ctx_get0_libctx((provctx));
  prsactx->op = 0;
  return prsactx;
}

c_fn static void rsakem_freectx(void * vprsactx) {
  PROV_RSA_CTX * prsactx = (PROV_RSA_CTX *)vprsactx;
  RSA_free(prsactx->rsa);
  CRYPTO_free(prsactx, "providers/implementations/kem/rsa_kem.c", 115);
}

c_fn static void * rsakem_dupctx(void * vprsactx) {
  PROV_RSA_CTX * srcctx = (PROV_RSA_CTX *)vprsactx;
  PROV_RSA_CTX * dstctx;
  if (!ossl_prov_is_running())
    return ((void *)0);
  dstctx = CRYPTO_zalloc((sizeof((*srcctx))), "providers/implementations/kem/rsa_kem.c", 126);
  if (dstctx == ((void *)0))
    return ((void *)0);
  *dstctx = *srcctx;
  if (dstctx->rsa != ((void *)0) && !RSA_up_ref(dstctx->rsa)) {
    CRYPTO_free(dstctx, "providers/implementations/kem/rsa_kem.c", 132);
    return ((void *)0);
  }
  return dstctx;
}

c_fn static int rsakem_init(void * vprsactx, void * vrsa, const OSSL_PARAM * params, int operation, const char * desc) {
  PROV_RSA_CTX * prsactx = (PROV_RSA_CTX *)vprsactx;
  const BIGNUM * e = ((void *)0);
  int protect = 0;
  if (!ossl_prov_is_running())
    return 0;
  if (prsactx == ((void *)0) || vrsa == ((void *)0))
    return 0;
  if (!ossl_rsa_key_op_get_protect(vrsa, operation, &protect))
    return 0;
  if (!RSA_up_ref(vrsa))
    return 0;
  RSA_free(prsactx->rsa);
  prsactx->rsa = vrsa;
  RSA_get0_key(prsactx->rsa, ((void *)0), &e, ((void *)0));
  if (e == ((void *)0) || BN_cmp(e, BN_value_one()) <= 0) {
    (ERR_new(), ERR_set_debug("providers/implementations/kem/rsa_kem.c", 167, __func__), ERR_set_error)((57), (158), ((void *)0));
    return 0;
  }
  if (!rsakem_set_ctx_params(prsactx, params))
    return 0;
  return 1;
}

c_fn static int rsakem_encapsulate_init(void * vprsactx, void * vrsa, const OSSL_PARAM * params) {
  return rsakem_init(vprsactx, vrsa, params, (1 << 12), "RSA Encapsulate Init");
}

c_fn static int rsakem_decapsulate_init(void * vprsactx, void * vrsa, const OSSL_PARAM * params) {
  return rsakem_init(vprsactx, vrsa, params, (1 << 13), "RSA Decapsulate Init");
}

c_fn static int rsakem_get_ctx_params(void * vprsactx, OSSL_PARAM * params) {
  PROV_RSA_CTX * ctx = (PROV_RSA_CTX *)vprsactx;
  struct rsakem_get_ctx_params_st p;
  if (ctx == ((void *)0) || !rsakem_get_ctx_params_decoder(params, &p))
    return 0;
  if (!1)
    return 0;
  return 1;
}

c_fn static const OSSL_PARAM * rsakem_gettable_ctx_params(void * vprsactx, void * provctx) {
  return rsakem_get_ctx_params_list;
}

c_fn static int rsakem_set_ctx_params(void * vprsactx, const OSSL_PARAM * params) {
  PROV_RSA_CTX * prsactx = (PROV_RSA_CTX *)vprsactx;
  struct rsakem_set_ctx_params_st p;
  int op;
  if (prsactx == ((void *)0) || !rsakem_set_ctx_params_decoder(params, &p))
    return 0;
  if (!1)
    return 0;
  if (p.op != ((void *)0)) {
    if (p.op->data_type != 4)
      return 0;
    op = rsakem_opname2id(p.op->data);
    if (op < 0)
      return 0;
    prsactx->op = op;
  }
  return 1;
}

c_fn static const OSSL_PARAM * rsakem_settable_ctx_params(void * vprsactx, void * provctx) {
  return rsakem_set_ctx_params_list;
}

c_fn static int rsasve_gen_rand_bytes(RSA * rsa_pub, unsigned char * out, int outlen) {
  int ret = 0;
  BN_CTX * bnctx;
  BIGNUM * z;
  BIGNUM * nminus3;
  bnctx = BN_CTX_secure_new_ex(ossl_rsa_get0_libctx(rsa_pub));
  if (bnctx == ((void *)0))
    return 0;
  BN_CTX_start(bnctx);
  nminus3 = BN_CTX_get(bnctx);
  z = BN_CTX_get(bnctx);
  ret = (z != ((void *)0) && (BN_copy(nminus3, RSA_get0_n(rsa_pub)) != ((void *)0)) && BN_sub_word(nminus3, 3) && BN_priv_rand_range_ex(z, nminus3, 0, bnctx) && BN_add_word(z, 2) && (BN_bn2binpad(z, out, outlen) == outlen));
  BN_CTX_end(bnctx);
  BN_CTX_free(bnctx);
  return ret;
}

c_fn static int rsasve_generate(PROV_RSA_CTX * prsactx, unsigned char * out, size_t * outlen, unsigned char * secret, size_t * secretlen) {
  int ret;
  size_t nlen;
  nlen = RSA_size(prsactx->rsa);
  if (out == ((void *)0)) {
    if (nlen == 0) {
      (ERR_new(), ERR_set_debug("providers/implementations/kem/rsa_kem.c", 299, __func__), ERR_set_error)((57), (158), ((void *)0));
      return 0;
    }
    if (outlen == ((void *)0) && secretlen == ((void *)0))
      return 0;
    if (outlen != ((void *)0))
      *outlen = nlen;
    if (secretlen != ((void *)0))
      *secretlen = nlen;
    return 1;
  }
  if (outlen != ((void *)0) && *outlen < nlen) {
    (ERR_new(), ERR_set_debug("providers/implementations/kem/rsa_kem.c", 317, __func__), ERR_set_error)((57), (217), ((void *)0));
    return 0;
  }
  if (secretlen != ((void *)0) && *secretlen < nlen) {
    (ERR_new(), ERR_set_debug("providers/implementations/kem/rsa_kem.c", 326, __func__), ERR_set_error)((57), (217), ((void *)0));
    return 0;
  }
  if (!rsasve_gen_rand_bytes(prsactx->rsa, secret, (int)nlen))
    return 0;
  ret = RSA_public_encrypt((int)nlen, secret, out, prsactx->rsa, 3);
  if (ret <= 0 || ret != (int)nlen) {
    OPENSSL_cleanse(secret, nlen);
    return 0;
  }
  if (outlen != ((void *)0))
    *outlen = nlen;
  if (secretlen != ((void *)0))
    *secretlen = nlen;
  return 1;
}

c_fn static int rsasve_recover(PROV_RSA_CTX * prsactx, unsigned char * out, size_t * outlen, const unsigned char * in, size_t inlen) {
  size_t nlen;
  int ret;
  nlen = RSA_size(prsactx->rsa);
  if (out == ((void *)0)) {
    if (nlen == 0) {
      (ERR_new(), ERR_set_debug("providers/implementations/kem/rsa_kem.c", 386, __func__), ERR_set_error)((57), (158), ((void *)0));
      return 0;
    }
    *outlen = nlen;
    return 1;
  }
  if (inlen != nlen) {
    (ERR_new(), ERR_set_debug("providers/implementations/kem/rsa_kem.c", 398, __func__), ERR_set_error)((57), (142), ((void *)0));
    return 0;
  }
  if (outlen != ((void *)0) && *outlen < nlen) {
    (ERR_new(), ERR_set_debug("providers/implementations/kem/rsa_kem.c", 408, __func__), ERR_set_error)((57), (217), ((void *)0));
    return 0;
  }
  {
    const BIGNUM * n = RSA_get0_n(prsactx->rsa);
    BIGNUM * c = BN_new();
    BIGNUM * nminus1 = BN_new();
    int reason = 0;
    if (n == ((void *)0) || c == ((void *)0) || nminus1 == ((void *)0) || BN_bin2bn(in, (int)inlen, c) == ((void *)0) || BN_copy(nminus1, n) == ((void *)0) || !BN_sub_word(nminus1, 1)) {
      BN_free(c);
      BN_free(nminus1);
      return 0;
    }
    if (BN_ucmp(c, BN_value_one()) <= 0)
      reason = 111;
    else
      if (BN_ucmp(c, nminus1) >= 0)
        reason = 132;
    BN_free(c);
    BN_free(nminus1);
    if (reason != 0) {
      (ERR_new(), ERR_set_debug("providers/implementations/kem/rsa_kem.c", 444, __func__), ERR_set_error)((4), (reason), ((void *)0));
      return 0;
    }
  }
  ret = RSA_private_decrypt((int)inlen, in, out, prsactx->rsa, 3);
  if (ret > 0 && outlen != ((void *)0))
    *outlen = ret;
  return ret > 0;
}

c_fn static int rsakem_generate(void * vprsactx, unsigned char * out, size_t * outlen, unsigned char * secret, size_t * secretlen) {
  PROV_RSA_CTX * prsactx = (PROV_RSA_CTX *)vprsactx;
  if (!ossl_prov_is_running())
    return 0;
  switch (prsactx->op) {
  case 0:
    return rsasve_generate(prsactx, out, outlen, secret, secretlen);
  default:
    return -2;
  }
}

c_fn static int rsakem_recover(void * vprsactx, unsigned char * out, size_t * outlen, const unsigned char * in, size_t inlen) {
  PROV_RSA_CTX * prsactx = (PROV_RSA_CTX *)vprsactx;
  if (!ossl_prov_is_running())
    return 0;
  switch (prsactx->op) {
  case 0:
    return rsasve_recover(prsactx, out, outlen, in, inlen);
  default:
    return -2;
  }
}

c_global const OSSL_DISPATCH ossl_rsa_asym_kem_functions[12] = {
  { 1, (void (*)(void))rsakem_newctx }, { 2, (void (*)(void))rsakem_encapsulate_init }, { 3, (void (*)(void))rsakem_generate }, { 4, (void (*)(void))rsakem_decapsulate_init }, { 5, (void (*)(void))rsakem_recover }, { 6, (void (*)(void))rsakem_freectx }, { 7, (void (*)(void))rsakem_dupctx }, { 8, (void (*)(void))rsakem_get_ctx_params },
  { 9, (void (*)(void))rsakem_gettable_ctx_params }, { 10, (void (*)(void))rsakem_set_ctx_params }, { 11, (void (*)(void))rsakem_settable_ctx_params }, { 0, ((void *)0) }
};

c_tu_end sourceTU

end OpenSSL.ProvidersImplementationsKem.RsaKem
