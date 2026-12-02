import C99.DSL

set_option maxRecDepth 2000000
set_option maxHeartbeats 0

namespace OpenSSL.ProvidersImplementationsDigests.Sha3Prov

open C99

c_tu_begin sourceTU "providers/implementations/digests/sha3_prov.c"


c_typedef unsigned long size_t;

c_pp "extern void * memcpy(void *restrict, const void *restrict, size_t) __attribute__((nothrow, nonnull(1, 2)));"
c_proto extern void * memcpy(void * __dest, const void * __src, size_t __n);

c_pp "extern void * memset(void *, int, size_t) __attribute__((nothrow, nonnull(1)));"
c_proto extern void * memset(void * __s, int __c, size_t __n);

c_pp "extern int memcmp(const void *, const void *, size_t) __attribute__((nothrow, pure, nonnull(1, 2)));"
c_proto extern int memcmp(const void * __s1, const void * __s2, size_t __n);

c_pp "extern int strcmp(const char *, const char *) __attribute__((nothrow, pure, nonnull(1, 2)));"
c_proto extern int strcmp(const char * __s1, const char * __s2);

c_typedef unsigned char __uint8_t;

c_typedef unsigned long __uint64_t;

c_typedef __uint8_t uint8_t;

c_typedef __uint64_t uint64_t;

c_fn static inline __uint64_t __uint64_identity(__uint64_t __x) {
  return __x;
}

c_pp "__attribute__((unused))"
c_fn static inline unsigned char * OPENSSL_store_u64_le(unsigned char * out, uint64_t val) {
  uint64_t t = __uint64_identity(val);
  memcpy(out, (unsigned char *)&t, 8);
  return out + 8;
}

c_pp "__attribute__((unused))"
c_fn static inline const unsigned char * OPENSSL_load_u64_le(uint64_t * val, const unsigned char * in) {
  uint64_t t;
  memcpy((unsigned char *)&t, in, 8);
  *val = __uint64_identity(t);
  return in + 8;
}

c_global extern const char *const OSSL_DIGEST_PARAM_size;

c_global extern const char *const OSSL_DIGEST_PARAM_xoflen;

c_fwd struct ossl_dispatch_st;

c_typedef struct ossl_dispatch_st OSSL_DISPATCH;

c_fwd struct ossl_param_st;

c_typedef struct ossl_param_st OSSL_PARAM;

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

c_pp "void * CRYPTO_malloc(size_t, const char *, int) __attribute__((malloc));"
c_proto void * CRYPTO_malloc(size_t num, const char * file, int line);

c_pp "void * CRYPTO_zalloc(size_t, const char *, int) __attribute__((malloc));"
c_proto void * CRYPTO_zalloc(size_t num, const char * file, int line);

c_proto void CRYPTO_clear_free(void * ptr, size_t num, const char * file, int line);

c_proto int OSSL_PARAM_is_internal_name(const void * ptr);

c_proto int OSSL_PARAM_get_size_t(const OSSL_PARAM * p, size_t * val);

c_proto int OSSL_PARAM_set_size_t(OSSL_PARAM * p, size_t val);

c_typedef_fn void * OSSL_FUNC_digest_newctx_fn(void *);

c_typedef_fn int OSSL_FUNC_digest_init_fn(void *, const OSSL_PARAM *);

c_typedef_fn int OSSL_FUNC_digest_update_fn(void *, const unsigned char *, size_t);

c_typedef_fn int OSSL_FUNC_digest_final_fn(void *, unsigned char *, size_t *, size_t);

c_typedef_fn int OSSL_FUNC_digest_squeeze_fn(void *, unsigned char *, size_t *, size_t);

c_typedef_fn void OSSL_FUNC_digest_freectx_fn(void *);

c_typedef_fn void * OSSL_FUNC_digest_dupctx_fn(void *);

c_typedef_fn void OSSL_FUNC_digest_copyctx_fn(void *, void *);

c_typedef_fn int OSSL_FUNC_digest_get_params_fn(OSSL_PARAM *);

c_typedef_fn int OSSL_FUNC_digest_set_ctx_params_fn(void *, const OSSL_PARAM *);

c_typedef_fn int OSSL_FUNC_digest_get_ctx_params_fn(void *, OSSL_PARAM *);

c_typedef_fn const OSSL_PARAM * OSSL_FUNC_digest_settable_ctx_params_fn(void *, void *);

c_typedef_fn const OSSL_PARAM * OSSL_FUNC_digest_gettable_ctx_params_fn(void *, void *);

c_proto void ERR_new(void);

c_proto void ERR_set_debug(const char * file, int line, const char * func);

c_proto void ERR_set_error(int lib, int reason, const char * fmt, ...);

c_fwd struct keccak_st;

c_typedef struct keccak_st KECCAK1600_CTX;

c_typedef_fn size_t sha3_absorb_fn(KECCAK1600_CTX *, const unsigned char *, size_t);

c_typedef_fn int sha3_final_fn(KECCAK1600_CTX *, unsigned char *, size_t);

c_typedef_fn int sha3_squeeze_fn(KECCAK1600_CTX *, unsigned char *, size_t);

c_struct prov_sha3_meth_st {
  sha3_absorb_fn * absorb;
  sha3_final_fn * final;
  sha3_squeeze_fn * squeeze;
};

c_typedef struct prov_sha3_meth_st PROV_SHA3_METHOD;

c_struct keccak_st {
  uint64_t A[5][5];
  unsigned char buf[168];
  size_t block_size;
  size_t md_size;
  size_t bufsz;
  unsigned char pad;
  PROV_SHA3_METHOD meth;
  int xof_state;
};

c_proto void ossl_sha3_reset(KECCAK1600_CTX * ctx);

c_proto int ossl_sha3_init(KECCAK1600_CTX * ctx, unsigned char pad, size_t bitlen);

c_proto int ossl_keccak_init(KECCAK1600_CTX * ctx, unsigned char pad, size_t typelen, size_t mdlen);

c_proto int ossl_sha3_absorb(KECCAK1600_CTX * ctx, const unsigned char * in, size_t len);

c_proto int ossl_sha3_final(KECCAK1600_CTX * ctx, unsigned char * out, size_t outlen);

c_proto int ossl_sha3_squeeze(KECCAK1600_CTX * ctx, unsigned char * out, size_t outlen);

c_proto size_t ossl_sha3_absorb_default(KECCAK1600_CTX * ctx, const unsigned char * inp, size_t len);

c_proto int ossl_sha3_final_default(KECCAK1600_CTX * ctx, unsigned char * out, size_t outlen);

c_proto int ossl_shake_squeeze_default(KECCAK1600_CTX * ctx, unsigned char * out, size_t outlen);

c_proto int ossl_prov_is_running(void);

c_proto const OSSL_PARAM * ossl_digest_default_gettable_params(void * provctx);

c_proto int ossl_digest_default_get_params(OSSL_PARAM * params, size_t blksz, size_t paramsz, unsigned long flags);

c_pp "__attribute__((unused))"
c_global static const OSSL_PARAM shake_get_ctx_params_list[3] = { { (("xoflen")), (2), ((((void *)0))), ((sizeof(size_t))), ((size_t)-1) }, { (("size")), (2), ((((void *)0))), ((sizeof(size_t))), ((size_t)-1) }, { ((void *)0), 0, ((void *)0), 0, 0 } };

c_struct shake_get_ctx_params_st {
  OSSL_PARAM * size;
  OSSL_PARAM * xoflen;
};

c_pp "__attribute__((unused))"
c_fn static int shake_get_ctx_params_decoder(const OSSL_PARAM * p, struct shake_get_ctx_params_st * r) {
  const char * s;
  memset(r, 0, (sizeof((*r))));
  if (p != ((void *)0))
    for (; (s = p->key) != ((void *)0); p++) {
      if (OSSL_PARAM_is_internal_name(s))
        switch (s == OSSL_DIGEST_PARAM_size ? 2294 : s == OSSL_DIGEST_PARAM_xoflen ? 3844 : -1) {
        default:
          break;
        case 2294:
          goto ossl_digest_param_size;
        case 3844:
          goto ossl_digest_param_xoflen;
        }
      switch (s[0]) {
      default:
        break;
      case 'f':
        break;
      case 's':
        if (__builtin_expect(!!(strcmp("ize", s + 1) == 0), 1)) {
          ossl_digest_param_size:
          if (__builtin_expect(!!(r->size != ((void *)0)), 0)) {
            (ERR_new(), ERR_set_debug("./providers/implementations/digests/sha3_prov.inc", 84, __func__), ERR_set_error)(57, 252, "param %s is repeated", s);
            return 0;
          }
          r->size = (OSSL_PARAM *)p;
        }
      break;
      case 'x':
        if (__builtin_expect(!!(strcmp("oflen", s + 1) == 0), 1)) {
          ossl_digest_param_xoflen:
          if (__builtin_expect(!!(r->xoflen != ((void *)0)), 0)) {
            (ERR_new(), ERR_set_debug("./providers/implementations/digests/sha3_prov.inc", 96, __func__), ERR_set_error)(57, 252, "param %s is repeated", s);
            return 0;
          }
          r->xoflen = (OSSL_PARAM *)p;
        }
      }
    }
  return 1;
}

c_pp "__attribute__((unused))"
c_global static const OSSL_PARAM shake_set_ctx_params_list[3] = { { (("xoflen")), (2), ((((void *)0))), ((sizeof(size_t))), ((size_t)-1) }, { (("size")), (2), ((((void *)0))), ((sizeof(size_t))), ((size_t)-1) }, { ((void *)0), 0, ((void *)0), 0, 0 } };

c_struct shake_set_ctx_params_st {
  OSSL_PARAM * xoflen;
};

c_pp "__attribute__((unused))"
c_fn static int shake_set_ctx_params_decoder(const OSSL_PARAM * p, struct shake_set_ctx_params_st * r) {
  const char * s;
  memset(r, 0, (sizeof((*r))));
  if (p != ((void *)0))
    for (; (s = p->key) != ((void *)0); p++) {
      if (OSSL_PARAM_is_internal_name(s))
        switch (s == OSSL_DIGEST_PARAM_size ? 2294 : s == OSSL_DIGEST_PARAM_xoflen ? 3844 : -1) {
        default:
          break;
        case 2294:
          goto ossl_digest_param_size;
        case 3844:
          goto ossl_digest_param_xoflen;
        }
      switch (s[0]) {
      default:
        break;
      case 's':
        if (__builtin_expect(!!(strcmp("ize", s + 1) == 0), 1)) {
          ossl_digest_param_size:
          if (__builtin_expect(!!(r->xoflen != ((void *)0)), 0)) {
            (ERR_new(), ERR_set_debug("./providers/implementations/digests/sha3_prov.inc", 152, __func__), ERR_set_error)(57, 252, "param %s is repeated", s);
            return 0;
          }
          r->xoflen = (OSSL_PARAM *)p;
        }
      break;
      case 'x':
        if (__builtin_expect(!!(strcmp("oflen", s + 1) == 0), 1)) {
          ossl_digest_param_xoflen:
          if (__builtin_expect(!!(r->xoflen != ((void *)0)), 0)) {
            (ERR_new(), ERR_set_debug("./providers/implementations/digests/sha3_prov.inc", 164, __func__), ERR_set_error)(57, 252, "param %s is repeated", s);
            return 0;
          }
          r->xoflen = (OSSL_PARAM *)p;
        }
      }
    }
  return 1;
}

c_proto static int keccak_init(void * arg0, const OSSL_PARAM * arg1);

c_proto static int keccak_init_params(void * arg0, const OSSL_PARAM * arg1);

c_proto static int keccak_update(void * arg0, const unsigned char * arg1, size_t arg2);

c_proto static int keccak_final(void * arg0, unsigned char * arg1, size_t * arg2, size_t arg3);

c_proto static void keccak_freectx(void * arg0);

c_proto static void keccak_copyctx(void * arg0, void * arg1);

c_proto static void * keccak_dupctx(void * arg0);

c_proto static int shake_squeeze(void * arg0, unsigned char * arg1, size_t * arg2, size_t arg3);

c_proto static int shake_get_ctx_params(void * arg0, OSSL_PARAM * arg1);

c_proto static const OSSL_PARAM * shake_gettable_ctx_params(void * arg0, void * arg1);

c_proto static int shake_set_ctx_params(void * arg0, const OSSL_PARAM * arg1);

c_proto static const OSSL_PARAM * shake_settable_ctx_params(void * arg0, void * arg1);

c_global static PROV_SHA3_METHOD sha3_generic_md = { ossl_sha3_absorb_default, ossl_sha3_final_default, ((void *)0) };

c_global static PROV_SHA3_METHOD shake_generic_md = { ossl_sha3_absorb_default, ossl_sha3_final_default, ossl_shake_squeeze_default };

c_fn static int keccak_init(void * vctx, const OSSL_PARAM * params) {
  if (__builtin_expect(!!(!ossl_prov_is_running()), 0))
    return 0;
  ossl_sha3_reset((KECCAK1600_CTX *)vctx);
  return 1;
}

c_fn static int keccak_init_params(void * vctx, const OSSL_PARAM * params) {
  return keccak_init(vctx, ((void *)0)) && shake_set_ctx_params(vctx, params);
}

c_fn static int keccak_update(void * vctx, const unsigned char * inp, size_t len) {
  return ossl_sha3_absorb((KECCAK1600_CTX *)vctx, inp, len);
}

c_fn static int keccak_final(void * vctx, unsigned char * out, size_t * outl, size_t outlen) {
  int ret = 1;
  KECCAK1600_CTX * ctx = vctx;
  if (__builtin_expect(!!(!ossl_prov_is_running()), 0))
    return 0;
  if (__builtin_expect(!!(ctx->md_size == (18446744073709551615UL)), 0)) {
    (ERR_new(), ERR_set_debug("providers/implementations/digests/sha3_prov.c", 128, __func__), ERR_set_error)((57), (166), ((void *)0));
    return 0;
  }
  ret = ossl_sha3_final(ctx, out, ctx->md_size);
  *outl = ctx->md_size;
  return ret;
}

c_fn static int shake_squeeze(void * vctx, unsigned char * out, size_t * outl, size_t outlen) {
  int ret = 1;
  KECCAK1600_CTX * ctx = vctx;
  if (!ossl_prov_is_running())
    return 0;
  if (ctx->meth.squeeze == ((void *)0))
    return 0;
  if (outlen > 0)
    ret = ossl_sha3_squeeze(ctx, out, outlen);
  if (outl != ((void *)0))
    *outl = outlen;
  return ret;
}

c_fn static void keccak_freectx(void * vctx) {
  KECCAK1600_CTX * ctx = (KECCAK1600_CTX *)vctx;
  CRYPTO_clear_free(ctx, (sizeof((*ctx))), "providers/implementations/digests/sha3_prov.c", 514);
}

c_fn static void keccak_copyctx(void * voutctx, void * vinctx) {
  KECCAK1600_CTX * outctx = (KECCAK1600_CTX *)voutctx;
  KECCAK1600_CTX * inctx = (KECCAK1600_CTX *)vinctx;
  *outctx = *inctx;
}

c_fn static void * keccak_dupctx(void * ctx) {
  KECCAK1600_CTX * in = (KECCAK1600_CTX *)ctx;
  KECCAK1600_CTX * ret = ossl_prov_is_running() ? CRYPTO_malloc((sizeof((*ret))), "providers/implementations/digests/sha3_prov.c", 528) : ((void *)0);
  if (ret != ((void *)0))
    *ret = *in;
  return ret;
}

c_global static const unsigned char keccakmagic[9] = "KECCAKv1";

c_fn static int KECCAK_Serialize(KECCAK1600_CTX * c, int impl_id, unsigned char * output, size_t * outlen) {
  unsigned char * p;
  int i;
  int j;
  if (output == ((void *)0)) {
    if (outlen == ((void *)0))
      return 0;
    *outlen = (((sizeof((keccakmagic))) - 1) + (sizeof(uint64_t)) + (sizeof(uint64_t)) + ((sizeof(uint64_t)) * 4) + ((sizeof(uint64_t)) * 5 * 5) + (1600 / 8 - 32));
    return 1;
  }
  if (outlen != ((void *)0) && *outlen < (((sizeof((keccakmagic))) - 1) + (sizeof(uint64_t)) + (sizeof(uint64_t)) + ((sizeof(uint64_t)) * 4) + ((sizeof(uint64_t)) * 5 * 5) + (1600 / 8 - 32)))
    return 0;
  p = output;
  memcpy(p, keccakmagic, ((sizeof((keccakmagic))) - 1));
  p += ((sizeof((keccakmagic))) - 1);
  p = OPENSSL_store_u64_le(p, impl_id);
  p = OPENSSL_store_u64_le(p, c->md_size);
  p = OPENSSL_store_u64_le(p, c->block_size);
  p = OPENSSL_store_u64_le(p, c->bufsz);
  p = OPENSSL_store_u64_le(p, c->pad);
  p = OPENSSL_store_u64_le(p, c->xof_state);
  for (i = 0; i < 5; i++) {
    for (j = 0; j < 5; j++)
      p = OPENSSL_store_u64_le(p, c->A[i][j]);
  }
  if (outlen != ((void *)0))
    *outlen = (((sizeof((keccakmagic))) - 1) + (sizeof(uint64_t)) + (sizeof(uint64_t)) + ((sizeof(uint64_t)) * 4) + ((sizeof(uint64_t)) * 5 * 5) + (1600 / 8 - 32));
  memcpy(p, c->buf, (sizeof((c->buf))));
  return 1;
}

c_fn static int KECCAK_Deserialize(KECCAK1600_CTX * c, int impl_id, const unsigned char * input, size_t len) {
  const unsigned char * p;
  uint64_t val;
  int i;
  int j;
  if (c == ((void *)0) || input == ((void *)0) || len != (((sizeof((keccakmagic))) - 1) + (sizeof(uint64_t)) + (sizeof(uint64_t)) + ((sizeof(uint64_t)) * 4) + ((sizeof(uint64_t)) * 5 * 5) + (1600 / 8 - 32)))
    return 0;
  if (memcmp(input, keccakmagic, ((sizeof((keccakmagic))) - 1)) != 0)
    return 0;
  p = input + ((sizeof((keccakmagic))) - 1);
  p = OPENSSL_load_u64_le(&val, p);
  if (val != (uint64_t)impl_id)
    return 0;
  p = OPENSSL_load_u64_le(&val, p);
  if (val != (uint64_t)c->md_size)
    return 0;
  p = OPENSSL_load_u64_le(&val, p);
  if (val != c->block_size)
    return 0;
  p = OPENSSL_load_u64_le(&val, p);
  if (val > c->block_size)
    return 0;
  c->bufsz = (size_t)val;
  p = OPENSSL_load_u64_le(&val, p);
  if (val != c->pad)
    return 0;
  p = OPENSSL_load_u64_le(&val, p);
  c->xof_state = (int)val;
  for (i = 0; i < 5; i++) {
    for (j = 0; j < 5; j++) {
      p = OPENSSL_load_u64_le(&val, p);
      c->A[i][j] = val;
    }
  }
  memcpy(c->buf, p, (sizeof((c->buf))));
  return 1;
}

c_fn static const OSSL_PARAM * shake_gettable_ctx_params(void * ctx, void * provctx) {
  return shake_get_ctx_params_list;
}

c_fn static int shake_get_ctx_params(void * vctx, OSSL_PARAM * params) {
  struct shake_get_ctx_params_st p;
  KECCAK1600_CTX * ctx = (KECCAK1600_CTX *)vctx;
  if (ctx == ((void *)0) || !shake_get_ctx_params_decoder(params, &p))
    return 0;
  if (p.xoflen != ((void *)0) && !OSSL_PARAM_set_size_t(p.xoflen, ctx->md_size)) {
    (ERR_new(), ERR_set_debug("providers/implementations/digests/sha3_prov.c", 682, __func__), ERR_set_error)((57), (103), ((void *)0));
    return 0;
  }
  if (p.size != ((void *)0) && !OSSL_PARAM_set_size_t(p.size, ctx->md_size)) {
    (ERR_new(), ERR_set_debug("providers/implementations/digests/sha3_prov.c", 687, __func__), ERR_set_error)((57), (103), ((void *)0));
    return 0;
  }
  return 1;
}

c_fn static const OSSL_PARAM * shake_settable_ctx_params(void * ctx, void * provctx) {
  return shake_set_ctx_params_list;
}

c_fn static int shake_set_ctx_params(void * vctx, const OSSL_PARAM * params) {
  struct shake_set_ctx_params_st p;
  KECCAK1600_CTX * ctx = (KECCAK1600_CTX *)vctx;
  if (__builtin_expect(!!(ctx == ((void *)0) || !shake_set_ctx_params_decoder(params, &p)), 0))
    return 0;
  if (__builtin_expect(!!(p.xoflen != ((void *)0) && !OSSL_PARAM_get_size_t(p.xoflen, &ctx->md_size)), 0)) {
    (ERR_new(), ERR_set_debug("providers/implementations/digests/sha3_prov.c", 709, __func__), ERR_set_error)((57), (103), ((void *)0));
    return 0;
  }
  return 1;
}

c_proto static void * sha3_224_newctx(void * arg0);

c_fn static void * sha3_224_newctx(void * provctx) {
  KECCAK1600_CTX * ctx;
  if (!ossl_prov_is_running())
    return ((void *)0);
  if ((ctx = CRYPTO_zalloc((sizeof((*ctx))), "providers/implementations/digests/sha3_prov.c", 751)) == ((void *)0))
    return ((void *)0);
  ossl_sha3_init(ctx, (uint8_t)6, 224);
  ctx->meth = sha3_generic_md;
  return ctx;
}

c_fn static int sha3_224_serialize(void * vctx, unsigned char * out, size_t * outlen) {
  return KECCAK_Serialize(vctx, 262144 + 224, out, outlen);
}

c_fn static int sha3_224_deserialize(void * vctx, const unsigned char * in, size_t inlen) {
  return KECCAK_Deserialize(vctx, 262144 + 224, in, inlen);
}

c_proto static int sha3_224_get_params(OSSL_PARAM * arg0);

c_fn static int sha3_224_get_params(OSSL_PARAM * params) {
  return ossl_digest_default_get_params(params, (1600 - 224 * 2) / 8, (224 / 8), 2);
}

c_global const OSSL_DISPATCH ossl_sha3_224_functions[12] = {
  { 1, (void (*)(void))sha3_224_newctx }, { 3, (void (*)(void))keccak_update }, { 4, (void (*)(void))keccak_final }, { 6, (void (*)(void))keccak_freectx }, { 7, (void (*)(void))keccak_dupctx }, { 15, (void (*)(void))keccak_copyctx }, { 16, (void (*)(void))sha3_224_serialize }, { 17, (void (*)(void))sha3_224_deserialize },
  { 8, (void (*)(void))sha3_224_get_params }, { 11, (void (*)(void))ossl_digest_default_gettable_params }, { 2, (void (*)(void))keccak_init }, { 0, ((void *)0) }
};

c_proto static void * sha3_256_newctx(void * arg0);

c_fn static void * sha3_256_newctx(void * provctx) {
  KECCAK1600_CTX * ctx;
  if (!ossl_prov_is_running())
    return ((void *)0);
  if ((ctx = CRYPTO_zalloc((sizeof((*ctx))), "providers/implementations/digests/sha3_prov.c", 753)) == ((void *)0))
    return ((void *)0);
  ossl_sha3_init(ctx, (uint8_t)6, 256);
  ctx->meth = sha3_generic_md;
  return ctx;
}

c_fn static int sha3_256_serialize(void * vctx, unsigned char * out, size_t * outlen) {
  return KECCAK_Serialize(vctx, 262144 + 256, out, outlen);
}

c_fn static int sha3_256_deserialize(void * vctx, const unsigned char * in, size_t inlen) {
  return KECCAK_Deserialize(vctx, 262144 + 256, in, inlen);
}

c_proto static int sha3_256_get_params(OSSL_PARAM * arg0);

c_fn static int sha3_256_get_params(OSSL_PARAM * params) {
  return ossl_digest_default_get_params(params, (1600 - 256 * 2) / 8, (256 / 8), 2);
}

c_global const OSSL_DISPATCH ossl_sha3_256_functions[12] = {
  { 1, (void (*)(void))sha3_256_newctx }, { 3, (void (*)(void))keccak_update }, { 4, (void (*)(void))keccak_final }, { 6, (void (*)(void))keccak_freectx }, { 7, (void (*)(void))keccak_dupctx }, { 15, (void (*)(void))keccak_copyctx }, { 16, (void (*)(void))sha3_256_serialize }, { 17, (void (*)(void))sha3_256_deserialize },
  { 8, (void (*)(void))sha3_256_get_params }, { 11, (void (*)(void))ossl_digest_default_gettable_params }, { 2, (void (*)(void))keccak_init }, { 0, ((void *)0) }
};

c_proto static void * sha3_384_newctx(void * arg0);

c_fn static void * sha3_384_newctx(void * provctx) {
  KECCAK1600_CTX * ctx;
  if (!ossl_prov_is_running())
    return ((void *)0);
  if ((ctx = CRYPTO_zalloc((sizeof((*ctx))), "providers/implementations/digests/sha3_prov.c", 755)) == ((void *)0))
    return ((void *)0);
  ossl_sha3_init(ctx, (uint8_t)6, 384);
  ctx->meth = sha3_generic_md;
  return ctx;
}

c_fn static int sha3_384_serialize(void * vctx, unsigned char * out, size_t * outlen) {
  return KECCAK_Serialize(vctx, 262144 + 384, out, outlen);
}

c_fn static int sha3_384_deserialize(void * vctx, const unsigned char * in, size_t inlen) {
  return KECCAK_Deserialize(vctx, 262144 + 384, in, inlen);
}

c_proto static int sha3_384_get_params(OSSL_PARAM * arg0);

c_fn static int sha3_384_get_params(OSSL_PARAM * params) {
  return ossl_digest_default_get_params(params, (1600 - 384 * 2) / 8, (384 / 8), 2);
}

c_global const OSSL_DISPATCH ossl_sha3_384_functions[12] = {
  { 1, (void (*)(void))sha3_384_newctx }, { 3, (void (*)(void))keccak_update }, { 4, (void (*)(void))keccak_final }, { 6, (void (*)(void))keccak_freectx }, { 7, (void (*)(void))keccak_dupctx }, { 15, (void (*)(void))keccak_copyctx }, { 16, (void (*)(void))sha3_384_serialize }, { 17, (void (*)(void))sha3_384_deserialize },
  { 8, (void (*)(void))sha3_384_get_params }, { 11, (void (*)(void))ossl_digest_default_gettable_params }, { 2, (void (*)(void))keccak_init }, { 0, ((void *)0) }
};

c_proto static void * sha3_512_newctx(void * arg0);

c_fn static void * sha3_512_newctx(void * provctx) {
  KECCAK1600_CTX * ctx;
  if (!ossl_prov_is_running())
    return ((void *)0);
  if ((ctx = CRYPTO_zalloc((sizeof((*ctx))), "providers/implementations/digests/sha3_prov.c", 757)) == ((void *)0))
    return ((void *)0);
  ossl_sha3_init(ctx, (uint8_t)6, 512);
  ctx->meth = sha3_generic_md;
  return ctx;
}

c_fn static int sha3_512_serialize(void * vctx, unsigned char * out, size_t * outlen) {
  return KECCAK_Serialize(vctx, 262144 + 512, out, outlen);
}

c_fn static int sha3_512_deserialize(void * vctx, const unsigned char * in, size_t inlen) {
  return KECCAK_Deserialize(vctx, 262144 + 512, in, inlen);
}

c_proto static int sha3_512_get_params(OSSL_PARAM * arg0);

c_fn static int sha3_512_get_params(OSSL_PARAM * params) {
  return ossl_digest_default_get_params(params, (1600 - 512 * 2) / 8, (512 / 8), 2);
}

c_global const OSSL_DISPATCH ossl_sha3_512_functions[12] = {
  { 1, (void (*)(void))sha3_512_newctx }, { 3, (void (*)(void))keccak_update }, { 4, (void (*)(void))keccak_final }, { 6, (void (*)(void))keccak_freectx }, { 7, (void (*)(void))keccak_dupctx }, { 15, (void (*)(void))keccak_copyctx }, { 16, (void (*)(void))sha3_512_serialize }, { 17, (void (*)(void))sha3_512_deserialize },
  { 8, (void (*)(void))sha3_512_get_params }, { 11, (void (*)(void))ossl_digest_default_gettable_params }, { 2, (void (*)(void))keccak_init }, { 0, ((void *)0) }
};

c_proto static void * keccak_224_newctx(void * arg0);

c_fn static void * keccak_224_newctx(void * provctx) {
  KECCAK1600_CTX * ctx;
  if (!ossl_prov_is_running())
    return ((void *)0);
  if ((ctx = CRYPTO_zalloc((sizeof((*ctx))), "providers/implementations/digests/sha3_prov.c", 759)) == ((void *)0))
    return ((void *)0);
  ossl_sha3_init(ctx, (uint8_t)1, 224);
  ctx->meth = sha3_generic_md;
  return ctx;
}

c_fn static int keccak_224_serialize(void * vctx, unsigned char * out, size_t * outlen) {
  return KECCAK_Serialize(vctx, 65536 + 224, out, outlen);
}

c_fn static int keccak_224_deserialize(void * vctx, const unsigned char * in, size_t inlen) {
  return KECCAK_Deserialize(vctx, 65536 + 224, in, inlen);
}

c_proto static int keccak_224_get_params(OSSL_PARAM * arg0);

c_fn static int keccak_224_get_params(OSSL_PARAM * params) {
  return ossl_digest_default_get_params(params, (1600 - 224 * 2) / 8, (224 / 8), 2);
}

c_global const OSSL_DISPATCH ossl_keccak_224_functions[12] = {
  { 1, (void (*)(void))keccak_224_newctx }, { 3, (void (*)(void))keccak_update }, { 4, (void (*)(void))keccak_final }, { 6, (void (*)(void))keccak_freectx }, { 7, (void (*)(void))keccak_dupctx }, { 15, (void (*)(void))keccak_copyctx }, { 16, (void (*)(void))keccak_224_serialize }, { 17, (void (*)(void))keccak_224_deserialize },
  { 8, (void (*)(void))keccak_224_get_params }, { 11, (void (*)(void))ossl_digest_default_gettable_params }, { 2, (void (*)(void))keccak_init }, { 0, ((void *)0) }
};

c_proto static void * keccak_256_newctx(void * arg0);

c_fn static void * keccak_256_newctx(void * provctx) {
  KECCAK1600_CTX * ctx;
  if (!ossl_prov_is_running())
    return ((void *)0);
  if ((ctx = CRYPTO_zalloc((sizeof((*ctx))), "providers/implementations/digests/sha3_prov.c", 761)) == ((void *)0))
    return ((void *)0);
  ossl_sha3_init(ctx, (uint8_t)1, 256);
  ctx->meth = sha3_generic_md;
  return ctx;
}

c_fn static int keccak_256_serialize(void * vctx, unsigned char * out, size_t * outlen) {
  return KECCAK_Serialize(vctx, 65536 + 256, out, outlen);
}

c_fn static int keccak_256_deserialize(void * vctx, const unsigned char * in, size_t inlen) {
  return KECCAK_Deserialize(vctx, 65536 + 256, in, inlen);
}

c_proto static int keccak_256_get_params(OSSL_PARAM * arg0);

c_fn static int keccak_256_get_params(OSSL_PARAM * params) {
  return ossl_digest_default_get_params(params, (1600 - 256 * 2) / 8, (256 / 8), 2);
}

c_global const OSSL_DISPATCH ossl_keccak_256_functions[12] = {
  { 1, (void (*)(void))keccak_256_newctx }, { 3, (void (*)(void))keccak_update }, { 4, (void (*)(void))keccak_final }, { 6, (void (*)(void))keccak_freectx }, { 7, (void (*)(void))keccak_dupctx }, { 15, (void (*)(void))keccak_copyctx }, { 16, (void (*)(void))keccak_256_serialize }, { 17, (void (*)(void))keccak_256_deserialize },
  { 8, (void (*)(void))keccak_256_get_params }, { 11, (void (*)(void))ossl_digest_default_gettable_params }, { 2, (void (*)(void))keccak_init }, { 0, ((void *)0) }
};

c_proto static void * keccak_384_newctx(void * arg0);

c_fn static void * keccak_384_newctx(void * provctx) {
  KECCAK1600_CTX * ctx;
  if (!ossl_prov_is_running())
    return ((void *)0);
  if ((ctx = CRYPTO_zalloc((sizeof((*ctx))), "providers/implementations/digests/sha3_prov.c", 763)) == ((void *)0))
    return ((void *)0);
  ossl_sha3_init(ctx, (uint8_t)1, 384);
  ctx->meth = sha3_generic_md;
  return ctx;
}

c_fn static int keccak_384_serialize(void * vctx, unsigned char * out, size_t * outlen) {
  return KECCAK_Serialize(vctx, 65536 + 384, out, outlen);
}

c_fn static int keccak_384_deserialize(void * vctx, const unsigned char * in, size_t inlen) {
  return KECCAK_Deserialize(vctx, 65536 + 384, in, inlen);
}

c_proto static int keccak_384_get_params(OSSL_PARAM * arg0);

c_fn static int keccak_384_get_params(OSSL_PARAM * params) {
  return ossl_digest_default_get_params(params, (1600 - 384 * 2) / 8, (384 / 8), 2);
}

c_global const OSSL_DISPATCH ossl_keccak_384_functions[12] = {
  { 1, (void (*)(void))keccak_384_newctx }, { 3, (void (*)(void))keccak_update }, { 4, (void (*)(void))keccak_final }, { 6, (void (*)(void))keccak_freectx }, { 7, (void (*)(void))keccak_dupctx }, { 15, (void (*)(void))keccak_copyctx }, { 16, (void (*)(void))keccak_384_serialize }, { 17, (void (*)(void))keccak_384_deserialize },
  { 8, (void (*)(void))keccak_384_get_params }, { 11, (void (*)(void))ossl_digest_default_gettable_params }, { 2, (void (*)(void))keccak_init }, { 0, ((void *)0) }
};

c_proto static void * keccak_512_newctx(void * arg0);

c_fn static void * keccak_512_newctx(void * provctx) {
  KECCAK1600_CTX * ctx;
  if (!ossl_prov_is_running())
    return ((void *)0);
  if ((ctx = CRYPTO_zalloc((sizeof((*ctx))), "providers/implementations/digests/sha3_prov.c", 765)) == ((void *)0))
    return ((void *)0);
  ossl_sha3_init(ctx, (uint8_t)1, 512);
  ctx->meth = sha3_generic_md;
  return ctx;
}

c_fn static int keccak_512_serialize(void * vctx, unsigned char * out, size_t * outlen) {
  return KECCAK_Serialize(vctx, 65536 + 512, out, outlen);
}

c_fn static int keccak_512_deserialize(void * vctx, const unsigned char * in, size_t inlen) {
  return KECCAK_Deserialize(vctx, 65536 + 512, in, inlen);
}

c_proto static int keccak_512_get_params(OSSL_PARAM * arg0);

c_fn static int keccak_512_get_params(OSSL_PARAM * params) {
  return ossl_digest_default_get_params(params, (1600 - 512 * 2) / 8, (512 / 8), 2);
}

c_global const OSSL_DISPATCH ossl_keccak_512_functions[12] = {
  { 1, (void (*)(void))keccak_512_newctx }, { 3, (void (*)(void))keccak_update }, { 4, (void (*)(void))keccak_final }, { 6, (void (*)(void))keccak_freectx }, { 7, (void (*)(void))keccak_dupctx }, { 15, (void (*)(void))keccak_copyctx }, { 16, (void (*)(void))keccak_512_serialize }, { 17, (void (*)(void))keccak_512_deserialize },
  { 8, (void (*)(void))keccak_512_get_params }, { 11, (void (*)(void))ossl_digest_default_gettable_params }, { 2, (void (*)(void))keccak_init }, { 0, ((void *)0) }
};

c_proto static void * shake_128_newctx(void * arg0);

c_fn static void * shake_128_newctx(void * provctx) {
  KECCAK1600_CTX * ctx;
  if (!ossl_prov_is_running())
    return ((void *)0);
  if ((ctx = CRYPTO_zalloc((sizeof((*ctx))), "providers/implementations/digests/sha3_prov.c", 767)) == ((void *)0))
    return ((void *)0);
  ossl_keccak_init(ctx, (uint8_t)31, 128, 0);
  if (0 == 0)
    ctx->md_size = (18446744073709551615UL);
  ctx->meth = shake_generic_md;
  return ctx;
}

c_fn static int shake_128_serialize(void * vctx, unsigned char * out, size_t * outlen) {
  return KECCAK_Serialize(vctx, 131072 + 128, out, outlen);
}

c_fn static int shake_128_deserialize(void * vctx, const unsigned char * in, size_t inlen) {
  return KECCAK_Deserialize(vctx, 131072 + 128, in, inlen);
}

c_proto static int shake_128_get_params(OSSL_PARAM * arg0);

c_fn static int shake_128_get_params(OSSL_PARAM * params) {
  return ossl_digest_default_get_params(params, (1600 - 128 * 2) / 8, 0, (1 | 2));
}

c_global const OSSL_DISPATCH ossl_shake_128_functions[17] = {
  { 1, (void (*)(void))shake_128_newctx }, { 3, (void (*)(void))keccak_update }, { 4, (void (*)(void))keccak_final }, { 6, (void (*)(void))keccak_freectx }, { 7, (void (*)(void))keccak_dupctx }, { 15, (void (*)(void))keccak_copyctx }, { 16, (void (*)(void))shake_128_serialize }, { 17, (void (*)(void))shake_128_deserialize },
  { 8, (void (*)(void))shake_128_get_params }, { 11, (void (*)(void))ossl_digest_default_gettable_params }, { 14, (void (*)(void))shake_squeeze }, { 2, (void (*)(void))keccak_init_params }, { 9, (void (*)(void))shake_set_ctx_params }, { 12, (void (*)(void))shake_settable_ctx_params }, { 10, (void (*)(void))shake_get_ctx_params }, { 13, (void (*)(void))shake_gettable_ctx_params },
  { 0, ((void *)0) }
};

c_proto static void * shake_256_newctx(void * arg0);

c_fn static void * shake_256_newctx(void * provctx) {
  KECCAK1600_CTX * ctx;
  if (!ossl_prov_is_running())
    return ((void *)0);
  if ((ctx = CRYPTO_zalloc((sizeof((*ctx))), "providers/implementations/digests/sha3_prov.c", 769)) == ((void *)0))
    return ((void *)0);
  ossl_keccak_init(ctx, (uint8_t)31, 256, 0);
  if (0 == 0)
    ctx->md_size = (18446744073709551615UL);
  ctx->meth = shake_generic_md;
  return ctx;
}

c_fn static int shake_256_serialize(void * vctx, unsigned char * out, size_t * outlen) {
  return KECCAK_Serialize(vctx, 131072 + 256, out, outlen);
}

c_fn static int shake_256_deserialize(void * vctx, const unsigned char * in, size_t inlen) {
  return KECCAK_Deserialize(vctx, 131072 + 256, in, inlen);
}

c_proto static int shake_256_get_params(OSSL_PARAM * arg0);

c_fn static int shake_256_get_params(OSSL_PARAM * params) {
  return ossl_digest_default_get_params(params, (1600 - 256 * 2) / 8, 0, (1 | 2));
}

c_global const OSSL_DISPATCH ossl_shake_256_functions[17] = {
  { 1, (void (*)(void))shake_256_newctx }, { 3, (void (*)(void))keccak_update }, { 4, (void (*)(void))keccak_final }, { 6, (void (*)(void))keccak_freectx }, { 7, (void (*)(void))keccak_dupctx }, { 15, (void (*)(void))keccak_copyctx }, { 16, (void (*)(void))shake_256_serialize }, { 17, (void (*)(void))shake_256_deserialize },
  { 8, (void (*)(void))shake_256_get_params }, { 11, (void (*)(void))ossl_digest_default_gettable_params }, { 14, (void (*)(void))shake_squeeze }, { 2, (void (*)(void))keccak_init_params }, { 9, (void (*)(void))shake_set_ctx_params }, { 12, (void (*)(void))shake_settable_ctx_params }, { 10, (void (*)(void))shake_get_ctx_params }, { 13, (void (*)(void))shake_gettable_ctx_params },
  { 0, ((void *)0) }
};

c_proto static void * cshake_keccak_128_newctx(void * arg0);

c_fn static void * cshake_keccak_128_newctx(void * provctx) {
  KECCAK1600_CTX * ctx;
  if (!ossl_prov_is_running())
    return ((void *)0);
  if ((ctx = CRYPTO_zalloc((sizeof((*ctx))), "providers/implementations/digests/sha3_prov.c", 771)) == ((void *)0))
    return ((void *)0);
  ossl_keccak_init(ctx, (uint8_t)4, 128, 2 * 128);
  ctx->meth = shake_generic_md;
  return ctx;
}

c_fn static int cshake_keccak_128_serialize(void * vctx, unsigned char * out, size_t * outlen) {
  return KECCAK_Serialize(vctx, 524288 + 128, out, outlen);
}

c_fn static int cshake_keccak_128_deserialize(void * vctx, const unsigned char * in, size_t inlen) {
  return KECCAK_Deserialize(vctx, 524288 + 128, in, inlen);
}

c_proto static int cshake_keccak_128_get_params(OSSL_PARAM * arg0);

c_fn static int cshake_keccak_128_get_params(OSSL_PARAM * params) {
  return ossl_digest_default_get_params(params, (1600 - 128 * 2) / 8, 2 * (128 / 8), 1);
}

c_global const OSSL_DISPATCH ossl_cshake_keccak_128_functions[17] = {
  { 1, (void (*)(void))cshake_keccak_128_newctx }, { 3, (void (*)(void))keccak_update }, { 4, (void (*)(void))keccak_final }, { 6, (void (*)(void))keccak_freectx }, { 7, (void (*)(void))keccak_dupctx }, { 15, (void (*)(void))keccak_copyctx }, { 16, (void (*)(void))cshake_keccak_128_serialize }, { 17, (void (*)(void))cshake_keccak_128_deserialize },
  { 8, (void (*)(void))cshake_keccak_128_get_params }, { 11, (void (*)(void))ossl_digest_default_gettable_params }, { 14, (void (*)(void))shake_squeeze }, { 2, (void (*)(void))keccak_init_params }, { 9, (void (*)(void))shake_set_ctx_params }, { 12, (void (*)(void))shake_settable_ctx_params }, { 10, (void (*)(void))shake_get_ctx_params }, { 13, (void (*)(void))shake_gettable_ctx_params },
  { 0, ((void *)0) }
};

c_proto static void * cshake_keccak_256_newctx(void * arg0);

c_fn static void * cshake_keccak_256_newctx(void * provctx) {
  KECCAK1600_CTX * ctx;
  if (!ossl_prov_is_running())
    return ((void *)0);
  if ((ctx = CRYPTO_zalloc((sizeof((*ctx))), "providers/implementations/digests/sha3_prov.c", 773)) == ((void *)0))
    return ((void *)0);
  ossl_keccak_init(ctx, (uint8_t)4, 256, 2 * 256);
  ctx->meth = shake_generic_md;
  return ctx;
}

c_fn static int cshake_keccak_256_serialize(void * vctx, unsigned char * out, size_t * outlen) {
  return KECCAK_Serialize(vctx, 524288 + 256, out, outlen);
}

c_fn static int cshake_keccak_256_deserialize(void * vctx, const unsigned char * in, size_t inlen) {
  return KECCAK_Deserialize(vctx, 524288 + 256, in, inlen);
}

c_proto static int cshake_keccak_256_get_params(OSSL_PARAM * arg0);

c_fn static int cshake_keccak_256_get_params(OSSL_PARAM * params) {
  return ossl_digest_default_get_params(params, (1600 - 256 * 2) / 8, 2 * (256 / 8), 1);
}

c_global const OSSL_DISPATCH ossl_cshake_keccak_256_functions[17] = {
  { 1, (void (*)(void))cshake_keccak_256_newctx }, { 3, (void (*)(void))keccak_update }, { 4, (void (*)(void))keccak_final }, { 6, (void (*)(void))keccak_freectx }, { 7, (void (*)(void))keccak_dupctx }, { 15, (void (*)(void))keccak_copyctx }, { 16, (void (*)(void))cshake_keccak_256_serialize }, { 17, (void (*)(void))cshake_keccak_256_deserialize },
  { 8, (void (*)(void))cshake_keccak_256_get_params }, { 11, (void (*)(void))ossl_digest_default_gettable_params }, { 14, (void (*)(void))shake_squeeze }, { 2, (void (*)(void))keccak_init_params }, { 9, (void (*)(void))shake_set_ctx_params }, { 12, (void (*)(void))shake_settable_ctx_params }, { 10, (void (*)(void))shake_get_ctx_params }, { 13, (void (*)(void))shake_gettable_ctx_params },
  { 0, ((void *)0) }
};

c_tu_end sourceTU

end OpenSSL.ProvidersImplementationsDigests.Sha3Prov
