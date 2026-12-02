import C99.DSL

set_option maxRecDepth 2000000
set_option maxHeartbeats 0

namespace OpenSSL.ProvidersImplementationsRands.SeedSrc

open C99

c_tu_begin sourceTU "providers/implementations/rands/seed_src.c"


c_typedef unsigned long size_t;

c_pp "extern void * memcpy(void *restrict, const void *restrict, size_t) __attribute__((nothrow, nonnull(1, 2)));"
c_proto extern void * memcpy(void * __dest, const void * __src, size_t __n);

c_pp "extern void * memset(void *, int, size_t) __attribute__((nothrow, nonnull(1)));"
c_proto extern void * memset(void * __s, int __c, size_t __n);

c_pp "extern int strcmp(const char *, const char *) __attribute__((nothrow, pure, nonnull(1, 2)));"
c_proto extern int strcmp(const char * __s1, const char * __s2);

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

c_pp "void * CRYPTO_zalloc(size_t, const char *, int) __attribute__((malloc));"
c_proto void * CRYPTO_zalloc(size_t num, const char * file, int line);

c_proto void CRYPTO_free(void * ptr, const char * file, int line);

c_proto void CRYPTO_secure_clear_free(void * ptr, size_t num, const char * file, int line);

c_proto int OSSL_PARAM_is_internal_name(const void * ptr);

c_proto int OSSL_PARAM_set_int(OSSL_PARAM * p, int val);

c_proto int OSSL_PARAM_set_uint(OSSL_PARAM * p, unsigned int val);

c_proto int OSSL_PARAM_set_size_t(OSSL_PARAM * p, size_t val);

c_typedef_fn void * OSSL_FUNC_rand_newctx_fn(void *, void *, const OSSL_DISPATCH *);

c_typedef_fn void OSSL_FUNC_rand_freectx_fn(void *);

c_typedef_fn int OSSL_FUNC_rand_instantiate_fn(void *, unsigned int, int, const unsigned char *, size_t, const OSSL_PARAM *);

c_typedef_fn int OSSL_FUNC_rand_uninstantiate_fn(void *);

c_typedef_fn int OSSL_FUNC_rand_generate_fn(void *, unsigned char *, size_t, unsigned int, int, const unsigned char *, size_t);

c_typedef_fn int OSSL_FUNC_rand_reseed_fn(void *, int, const unsigned char *, size_t, const unsigned char *, size_t);

c_typedef_fn int OSSL_FUNC_rand_enable_locking_fn(void *);

c_typedef_fn int OSSL_FUNC_rand_lock_fn(void *);

c_typedef_fn void OSSL_FUNC_rand_unlock_fn(void *);

c_typedef_fn const OSSL_PARAM * OSSL_FUNC_rand_gettable_ctx_params_fn(void *, void *);

c_typedef_fn int OSSL_FUNC_rand_get_ctx_params_fn(void *, OSSL_PARAM *);

c_typedef_fn int OSSL_FUNC_rand_verify_zeroization_fn(void *);

c_typedef_fn size_t OSSL_FUNC_rand_get_seed_fn(void *, unsigned char * *, int, size_t, size_t, int, const unsigned char *, size_t);

c_typedef_fn void OSSL_FUNC_rand_clear_seed_fn(void *, unsigned char *, size_t);

c_global extern const char *const OSSL_RAND_PARAM_max_request;

c_global extern const char *const OSSL_RAND_PARAM_state;

c_global extern const char *const OSSL_RAND_PARAM_strength;

c_proto void ERR_new(void);

c_proto void ERR_set_debug(const char * file, int line, const char * func);

c_proto void ERR_set_error(int lib, int reason, const char * fmt, ...);

c_struct rand_pool_st {
  unsigned char * buffer;
  size_t len;
  int attached;
  int secure;
  size_t min_len;
  size_t max_len;
  size_t alloc_len;
  size_t entropy;
  size_t entropy_requested;
};

c_typedef struct rand_pool_st RAND_POOL;

c_proto RAND_POOL * ossl_rand_pool_new(int entropy_requested, int secure, size_t min_len, size_t max_len);

c_proto void ossl_rand_pool_free(RAND_POOL * pool);

c_proto const unsigned char * ossl_rand_pool_buffer(RAND_POOL * pool);

c_proto unsigned char * ossl_rand_pool_detach(RAND_POOL * pool);

c_proto size_t ossl_rand_pool_length(RAND_POOL * pool);

c_proto int ossl_rand_pool_adin_mix_in(RAND_POOL * pool, const unsigned char * adin, size_t adin_len);

c_proto size_t ossl_pool_acquire_entropy(RAND_POOL * pool);

c_pp "__attribute__((unused))"
c_global static const OSSL_PARAM seed_src_get_ctx_params_list[4] = { { (("state")), (1), ((((void *)0))), ((sizeof(int))), ((size_t)-1) }, { (("strength")), (2), ((((void *)0))), ((sizeof(unsigned int))), ((size_t)-1) }, { (("max_request")), (2), ((((void *)0))), ((sizeof(size_t))), ((size_t)-1) }, { ((void *)0), 0, ((void *)0), 0, 0 } };

c_struct seed_src_get_ctx_params_st {
  OSSL_PARAM * maxreq;
  OSSL_PARAM * state;
  OSSL_PARAM * str;
};

c_pp "__attribute__((unused))"
c_fn static int seed_src_get_ctx_params_decoder(const OSSL_PARAM * p, struct seed_src_get_ctx_params_st * r) {
  const char * s;
  memset(r, 0, (sizeof((*r))));
  if (p != ((void *)0))
    for (; (s = p->key) != ((void *)0); p++) {
      if (OSSL_PARAM_is_internal_name(s))
        switch (s == OSSL_RAND_PARAM_max_request ? 3092 : s == OSSL_RAND_PARAM_state ? 4001 : s == OSSL_RAND_PARAM_strength ? 3672 : -1) {
        default:
          break;
        case 3092:
          goto ossl_rand_param_max_request;
        case 4001:
          goto ossl_rand_param_state;
        case 3672:
          goto ossl_rand_param_strength;
        }
      switch (s[0]) {
      default:
        break;
      case 'm':
        if (__builtin_expect(!!(strcmp("ax_request", s + 1) == 0), 1)) {
          ossl_rand_param_max_request:
          if (__builtin_expect(!!(r->maxreq != ((void *)0)), 0)) {
            (ERR_new(), ERR_set_debug("./providers/implementations/rands/seed_src.inc", 69, __func__), ERR_set_error)(57, 252, "param %s is repeated", s);
            return 0;
          }
          r->maxreq = (OSSL_PARAM *)p;
        }
      break;
      case 's':
        switch (s[1]) {
        default:
          break;
        case 't':
          switch (s[2]) {
          default:
            break;
          case 'a':
            if (__builtin_expect(!!(strcmp("te", s + 3) == 0), 1)) {
              ossl_rand_param_state:
              if (__builtin_expect(!!(r->state != ((void *)0)), 0)) {
                (ERR_new(), ERR_set_debug("./providers/implementations/rands/seed_src.inc", 89, __func__), ERR_set_error)(57, 252, "param %s is repeated", s);
                return 0;
              }
              r->state = (OSSL_PARAM *)p;
            }
          break;
          case 'r':
            if (__builtin_expect(!!(strcmp("ength", s + 3) == 0), 1)) {
              ossl_rand_param_strength:
              if (__builtin_expect(!!(r->str != ((void *)0)), 0)) {
                (ERR_new(), ERR_set_debug("./providers/implementations/rands/seed_src.inc", 101, __func__), ERR_set_error)(57, 252, "param %s is repeated", s);
                return 0;
              }
              r->str = (OSSL_PARAM *)p;
            }
          }
        }
      }
    }
  return 1;
}

c_proto static void * seed_src_new(void * arg0, void * arg1, const OSSL_DISPATCH * arg2);

c_proto static void seed_src_free(void * arg0);

c_proto static int seed_src_instantiate(void * arg0, unsigned int arg1, int arg2, const unsigned char * arg3, size_t arg4, const OSSL_PARAM * arg5);

c_proto static int seed_src_uninstantiate(void * arg0);

c_proto static int seed_src_generate(void * arg0, unsigned char * arg1, size_t arg2, unsigned int arg3, int arg4, const unsigned char * arg5, size_t arg6);

c_proto static int seed_src_reseed(void * arg0, int arg1, const unsigned char * arg2, size_t arg3, const unsigned char * arg4, size_t arg5);

c_proto static const OSSL_PARAM * seed_src_gettable_ctx_params(void * arg0, void * arg1);

c_proto static int seed_src_get_ctx_params(void * arg0, OSSL_PARAM * arg1);

c_proto static int seed_src_verify_zeroization(void * arg0);

c_proto static int seed_src_enable_locking(void * arg0);

c_proto static int seed_src_lock(void * arg0);

c_proto static void seed_src_unlock(void * arg0);

c_proto static size_t seed_get_seed(void * arg0, unsigned char * * arg1, int arg2, size_t arg3, size_t arg4, int arg5, const unsigned char * arg6, size_t arg7);

c_proto static void seed_clear_seed(void * arg0, unsigned char * arg1, size_t arg2);

c_typedef struct {
  void * provctx;
  int state;
} PROV_SEED_SRC;

c_fn static void * seed_src_new(void * provctx, void * parent, const OSSL_DISPATCH * parent_dispatch) {
  PROV_SEED_SRC * s;
  if (parent != ((void *)0)) {
    (ERR_new(), ERR_set_debug("providers/implementations/rands/seed_src.c", 53, __func__), ERR_set_error)((57), (229), ((void *)0));
    return ((void *)0);
  }
  s = CRYPTO_zalloc((sizeof((*s))), "providers/implementations/rands/seed_src.c", 57);
  if (s == ((void *)0))
    return ((void *)0);
  s->provctx = provctx;
  s->state = 0;
  return s;
}

c_fn static void seed_src_free(void * vseed) {
  CRYPTO_free(vseed, "providers/implementations/rands/seed_src.c", 68);
}

c_fn static int seed_src_instantiate(void * vseed, unsigned int strength, int prediction_resistance, const unsigned char * pstr, size_t pstr_len, const OSSL_PARAM * params) {
  PROV_SEED_SRC * s = (PROV_SEED_SRC *)vseed;
  s->state = 1;
  return 1;
}

c_fn static int seed_src_uninstantiate(void * vseed) {
  PROV_SEED_SRC * s = (PROV_SEED_SRC *)vseed;
  s->state = 0;
  return 1;
}

c_fn static int seed_src_generate(void * vseed, unsigned char * out, size_t outlen, unsigned int strength, int prediction_resistance, const unsigned char * adin, size_t adin_len) {
  PROV_SEED_SRC * s = (PROV_SEED_SRC *)vseed;
  size_t entropy_available;
  RAND_POOL * pool;
  if (s->state != 1) {
    (ERR_new(), ERR_set_debug("providers/implementations/rands/seed_src.c", 103, __func__), ERR_set_error)((57), (s->state == 2 ? 192 : 193), ((void *)0));
    return 0;
  }
  pool = ossl_rand_pool_new(strength, 1, outlen, outlen);
  if (pool == ((void *)0)) {
    (ERR_new(), ERR_set_debug("providers/implementations/rands/seed_src.c", 109, __func__), ERR_set_error)((57), ((36 | (2 << 18L))), ((void *)0));
    return 0;
  }
  entropy_available = ossl_pool_acquire_entropy(pool);
  if (entropy_available > 0) {
    if (!ossl_rand_pool_adin_mix_in(pool, adin, adin_len)) {
      ossl_rand_pool_free(pool);
      return 0;
    }
    memcpy(out, ossl_rand_pool_buffer(pool), ossl_rand_pool_length(pool));
  }
  ossl_rand_pool_free(pool);
  return entropy_available > 0;
}

c_fn static int seed_src_reseed(void * vseed, int prediction_resistance, const unsigned char * ent, size_t ent_len, const unsigned char * adin, size_t adin_len) {
  PROV_SEED_SRC * s = (PROV_SEED_SRC *)vseed;
  if (s->state != 1) {
    (ERR_new(), ERR_set_debug("providers/implementations/rands/seed_src.c", 140, __func__), ERR_set_error)((57), (s->state == 2 ? 192 : 193), ((void *)0));
    return 0;
  }
  return 1;
}

c_fn static int seed_src_get_ctx_params(void * vseed, OSSL_PARAM * params) {
  PROV_SEED_SRC * s = (PROV_SEED_SRC *)vseed;
  struct seed_src_get_ctx_params_st p;
  if (s == ((void *)0) || !seed_src_get_ctx_params_decoder(params, &p))
    return 0;
  if (p.state != ((void *)0) && !OSSL_PARAM_set_int(p.state, s->state))
    return 0;
  if (p.str != ((void *)0) && !OSSL_PARAM_set_uint(p.str, 1024))
    return 0;
  if (p.maxreq != ((void *)0) && !OSSL_PARAM_set_size_t(p.maxreq, 128))
    return 0;
  return 1;
}

c_fn static const OSSL_PARAM * seed_src_gettable_ctx_params(void * vseed, void * provctx) {
  return seed_src_get_ctx_params_list;
}

c_fn static int seed_src_verify_zeroization(void * vseed) {
  return 1;
}

c_fn static size_t seed_get_seed(void * vseed, unsigned char * * pout, int entropy, size_t min_len, size_t max_len, int prediction_resistance, const unsigned char * adin, size_t adin_len) {
  size_t ret = 0;
  size_t entropy_available = 0;
  RAND_POOL * pool;
  pool = ossl_rand_pool_new(entropy, 1, min_len, max_len);
  if (pool == ((void *)0)) {
    (ERR_new(), ERR_set_debug("providers/implementations/rands/seed_src.c", 187, __func__), ERR_set_error)((57), ((36 | (2 << 18L))), ((void *)0));
    return 0;
  }
  entropy_available = ossl_pool_acquire_entropy(pool);
  if (entropy_available > 0 && ossl_rand_pool_adin_mix_in(pool, adin, adin_len)) {
    ret = ossl_rand_pool_length(pool);
    *pout = ossl_rand_pool_detach(pool);
  } else {
    (ERR_new(), ERR_set_debug("providers/implementations/rands/seed_src.c", 199, __func__), ERR_set_error)((57), (186), ((void *)0));
  }
  ossl_rand_pool_free(pool);
  return ret;
}

c_fn static void seed_clear_seed(void * vdrbg, unsigned char * out, size_t outlen) {
  CRYPTO_secure_clear_free(out, outlen, "providers/implementations/rands/seed_src.c", 208);
}

c_fn static int seed_src_enable_locking(void * vseed) {
  return 1;
}

c_fn static int seed_src_lock(void * vctx) {
  return 1;
}

c_fn static void seed_src_unlock(void * vctx) {
}

c_global const OSSL_DISPATCH ossl_seed_src_functions[15] = {
  { 1, (void (*)(void))seed_src_new }, { 2, (void (*)(void))seed_src_free }, { 3, (void (*)(void))seed_src_instantiate }, { 4, (void (*)(void))seed_src_uninstantiate }, { 5, (void (*)(void))seed_src_generate }, { 6, (void (*)(void))seed_src_reseed }, { 8, (void (*)(void))seed_src_enable_locking }, { 9, (void (*)(void))seed_src_lock },
  { 10, (void (*)(void))seed_src_unlock }, { 12, (void (*)(void))seed_src_gettable_ctx_params }, { 15, (void (*)(void))seed_src_get_ctx_params }, { 17, (void (*)(void))seed_src_verify_zeroization }, { 18, (void (*)(void))seed_get_seed }, { 19, (void (*)(void))seed_clear_seed }, { 0, ((void *)0) }
};

c_tu_end sourceTU

end OpenSSL.ProvidersImplementationsRands.SeedSrc
