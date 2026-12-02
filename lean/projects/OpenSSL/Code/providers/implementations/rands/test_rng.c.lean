import C99.DSL

set_option maxRecDepth 2000000
set_option maxHeartbeats 0

namespace OpenSSL.ProvidersImplementationsRands.TestRng

open C99

c_tu_begin sourceTU "providers/implementations/rands/test_rng.c"


c_typedef unsigned long size_t;

c_pp "extern void * memcpy(void *restrict, const void *restrict, size_t) __attribute__((nothrow, nonnull(1, 2)));"
c_proto extern void * memcpy(void * __dest, const void * __src, size_t __n);

c_pp "extern void * memset(void *, int, size_t) __attribute__((nothrow, nonnull(1)));"
c_proto extern void * memset(void * __s, int __c, size_t __n);

c_pp "extern int strcmp(const char *, const char *) __attribute__((nothrow, pure, nonnull(1, 2)));"
c_proto extern int strcmp(const char * __s1, const char * __s2);

c_typedef unsigned int __uint32_t;

c_typedef __uint32_t uint32_t;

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

c_typedef void CRYPTO_RWLOCK;

c_proto CRYPTO_RWLOCK * CRYPTO_THREAD_lock_new(void);

c_proto int CRYPTO_THREAD_write_lock(CRYPTO_RWLOCK * lock);

c_proto int CRYPTO_THREAD_unlock(CRYPTO_RWLOCK * lock);

c_proto void CRYPTO_THREAD_lock_free(CRYPTO_RWLOCK * lock);

c_pp "void * CRYPTO_zalloc(size_t, const char *, int) __attribute__((malloc));"
c_proto void * CRYPTO_zalloc(size_t num, const char * file, int line);

c_proto void CRYPTO_free(void * ptr, const char * file, int line);

c_proto int OSSL_PARAM_is_internal_name(const void * ptr);

c_proto int OSSL_PARAM_get_uint(const OSSL_PARAM * p, unsigned int * val);

c_proto int OSSL_PARAM_get_size_t(const OSSL_PARAM * p, size_t * val);

c_proto int OSSL_PARAM_set_int(OSSL_PARAM * p, int val);

c_proto int OSSL_PARAM_set_uint(OSSL_PARAM * p, unsigned int val);

c_proto int OSSL_PARAM_set_size_t(OSSL_PARAM * p, size_t val);

c_proto int OSSL_PARAM_get_octet_string(const OSSL_PARAM * p, void * * val, size_t max_len, size_t * used_len);

c_typedef_fn void * OSSL_FUNC_rand_newctx_fn(void *, void *, const OSSL_DISPATCH *);

c_typedef_fn void OSSL_FUNC_rand_freectx_fn(void *);

c_typedef_fn int OSSL_FUNC_rand_instantiate_fn(void *, unsigned int, int, const unsigned char *, size_t, const OSSL_PARAM *);

c_typedef_fn int OSSL_FUNC_rand_uninstantiate_fn(void *);

c_typedef_fn int OSSL_FUNC_rand_generate_fn(void *, unsigned char *, size_t, unsigned int, int, const unsigned char *, size_t);

c_typedef_fn int OSSL_FUNC_rand_reseed_fn(void *, int, const unsigned char *, size_t, const unsigned char *, size_t);

c_typedef_fn size_t OSSL_FUNC_rand_nonce_fn(void *, unsigned char *, unsigned int, size_t, size_t);

c_typedef_fn int OSSL_FUNC_rand_enable_locking_fn(void *);

c_typedef_fn int OSSL_FUNC_rand_lock_fn(void *);

c_typedef_fn void OSSL_FUNC_rand_unlock_fn(void *);

c_typedef_fn const OSSL_PARAM * OSSL_FUNC_rand_gettable_ctx_params_fn(void *, void *);

c_typedef_fn const OSSL_PARAM * OSSL_FUNC_rand_settable_ctx_params_fn(void *, void *);

c_typedef_fn int OSSL_FUNC_rand_get_ctx_params_fn(void *, OSSL_PARAM *);

c_typedef_fn int OSSL_FUNC_rand_set_ctx_params_fn(void *, const OSSL_PARAM *);

c_typedef_fn int OSSL_FUNC_rand_verify_zeroization_fn(void *);

c_typedef_fn size_t OSSL_FUNC_rand_get_seed_fn(void *, unsigned char * *, int, size_t, size_t, int, const unsigned char *, size_t);

c_global extern const char *const OSSL_RAND_PARAM_generate;

c_global extern const char *const OSSL_RAND_PARAM_max_request;

c_global extern const char *const OSSL_RAND_PARAM_state;

c_global extern const char *const OSSL_RAND_PARAM_strength;

c_global extern const char *const OSSL_RAND_PARAM_test_entropy;

c_global extern const char *const OSSL_RAND_PARAM_test_nonce;

c_proto void ERR_new(void);

c_proto void ERR_set_debug(const char * file, int line, const char * func);

c_proto void ERR_set_error(int lib, int reason, const char * fmt, ...);

c_pp "__attribute__((unused))"
c_global static const OSSL_PARAM test_rng_get_ctx_params_list[5] = { { (("state")), (1), ((((void *)0))), ((sizeof(int))), ((size_t)-1) }, { (("strength")), (2), ((((void *)0))), ((sizeof(unsigned int))), ((size_t)-1) }, { (("max_request")), (2), ((((void *)0))), ((sizeof(size_t))), ((size_t)-1) }, { (("generate")), (2), ((((void *)0))), ((sizeof(unsigned int))), ((size_t)-1) }, { ((void *)0), 0, ((void *)0), 0, 0 } };

c_struct test_rng_get_ctx_params_st {
  OSSL_PARAM * gen;
  OSSL_PARAM * maxreq;
  OSSL_PARAM * state;
  OSSL_PARAM * str;
};

c_pp "__attribute__((unused))"
c_fn static int test_rng_get_ctx_params_decoder(const OSSL_PARAM * p, struct test_rng_get_ctx_params_st * r) {
  const char * s;
  memset(r, 0, (sizeof((*r))));
  if (p != ((void *)0))
    for (; (s = p->key) != ((void *)0); p++) {
      if (OSSL_PARAM_is_internal_name(s))
        switch (s == OSSL_RAND_PARAM_generate ? 3663 : s == OSSL_RAND_PARAM_max_request ? 3092 : s == OSSL_RAND_PARAM_state ? 4001 : s == OSSL_RAND_PARAM_strength ? 3672 : -1) {
        default:
          break;
        case 3663:
          goto ossl_rand_param_generate;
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
      case 'f':
        break;
      case 'g':
        if (__builtin_expect(!!(strcmp("enerate", s + 1) == 0), 1)) {
          ossl_rand_param_generate:
          if (__builtin_expect(!!(r->gen != ((void *)0)), 0)) {
            (ERR_new(), ERR_set_debug("./providers/implementations/rands/test_rng.inc", 101, __func__), ERR_set_error)(57, 252, "param %s is repeated", s);
            return 0;
          }
          r->gen = (OSSL_PARAM *)p;
        }
      break;
      case 'm':
        if (__builtin_expect(!!(strcmp("ax_request", s + 1) == 0), 1)) {
          ossl_rand_param_max_request:
          if (__builtin_expect(!!(r->maxreq != ((void *)0)), 0)) {
            (ERR_new(), ERR_set_debug("./providers/implementations/rands/test_rng.inc", 113, __func__), ERR_set_error)(57, 252, "param %s is repeated", s);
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
                (ERR_new(), ERR_set_debug("./providers/implementations/rands/test_rng.inc", 133, __func__), ERR_set_error)(57, 252, "param %s is repeated", s);
                return 0;
              }
              r->state = (OSSL_PARAM *)p;
            }
          break;
          case 'r':
            if (__builtin_expect(!!(strcmp("ength", s + 3) == 0), 1)) {
              ossl_rand_param_strength:
              if (__builtin_expect(!!(r->str != ((void *)0)), 0)) {
                (ERR_new(), ERR_set_debug("./providers/implementations/rands/test_rng.inc", 145, __func__), ERR_set_error)(57, 252, "param %s is repeated", s);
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

c_pp "__attribute__((unused))"
c_global static const OSSL_PARAM test_rng_set_ctx_params_list[6] = { { (("test_entropy")), (5), ((((void *)0))), (0), ((size_t)-1) }, { (("test_nonce")), (5), ((((void *)0))), (0), ((size_t)-1) }, { (("strength")), (2), ((((void *)0))), ((sizeof(unsigned int))), ((size_t)-1) }, { (("max_request")), (2), ((((void *)0))), ((sizeof(size_t))), ((size_t)-1) }, { (("generate")), (2), ((((void *)0))), ((sizeof(unsigned int))), ((size_t)-1) }, { ((void *)0), 0, ((void *)0), 0, 0 } };

c_struct test_rng_set_ctx_params_st {
  OSSL_PARAM * ent;
  OSSL_PARAM * gen;
  OSSL_PARAM * maxreq;
  OSSL_PARAM * nonce;
  OSSL_PARAM * str;
};

c_pp "__attribute__((unused))"
c_fn static int test_rng_set_ctx_params_decoder(const OSSL_PARAM * p, struct test_rng_set_ctx_params_st * r) {
  const char * s;
  memset(r, 0, (sizeof((*r))));
  if (p != ((void *)0))
    for (; (s = p->key) != ((void *)0); p++) {
      if (OSSL_PARAM_is_internal_name(s))
        switch (s == OSSL_RAND_PARAM_generate ? 3663 : s == OSSL_RAND_PARAM_max_request ? 3092 : s == OSSL_RAND_PARAM_strength ? 3672 : s == OSSL_RAND_PARAM_test_entropy ? 2754 : s == OSSL_RAND_PARAM_test_nonce ? 3314 : -1) {
        default:
          break;
        case 3663:
          goto ossl_rand_param_generate;
        case 3092:
          goto ossl_rand_param_max_request;
        case 3672:
          goto ossl_rand_param_strength;
        case 2754:
          goto ossl_rand_param_test_entropy;
        case 3314:
          goto ossl_rand_param_test_nonce;
        }
      switch (s[0]) {
      default:
        break;
      case 'g':
        if (__builtin_expect(!!(strcmp("enerate", s + 1) == 0), 1)) {
          ossl_rand_param_generate:
          if (__builtin_expect(!!(r->gen != ((void *)0)), 0)) {
            (ERR_new(), ERR_set_debug("./providers/implementations/rands/test_rng.inc", 219, __func__), ERR_set_error)(57, 252, "param %s is repeated", s);
            return 0;
          }
          r->gen = (OSSL_PARAM *)p;
        }
      break;
      case 'm':
        if (__builtin_expect(!!(strcmp("ax_request", s + 1) == 0), 1)) {
          ossl_rand_param_max_request:
          if (__builtin_expect(!!(r->maxreq != ((void *)0)), 0)) {
            (ERR_new(), ERR_set_debug("./providers/implementations/rands/test_rng.inc", 231, __func__), ERR_set_error)(57, 252, "param %s is repeated", s);
            return 0;
          }
          r->maxreq = (OSSL_PARAM *)p;
        }
      break;
      case 's':
        if (__builtin_expect(!!(strcmp("trength", s + 1) == 0), 1)) {
          ossl_rand_param_strength:
          if (__builtin_expect(!!(r->str != ((void *)0)), 0)) {
            (ERR_new(), ERR_set_debug("./providers/implementations/rands/test_rng.inc", 243, __func__), ERR_set_error)(57, 252, "param %s is repeated", s);
            return 0;
          }
          r->str = (OSSL_PARAM *)p;
        }
      break;
      case 't':
        switch (s[1]) {
        default:
          break;
        case 'e':
          switch (s[2]) {
          default:
            break;
          case 's':
            switch (s[3]) {
            default:
              break;
            case 't':
              switch (s[4]) {
              default:
                break;
              case '_':
                switch (s[5]) {
                default:
                  break;
                case 'e':
                  if (__builtin_expect(!!(strcmp("ntropy", s + 6) == 0), 1)) {
                    ossl_rand_param_test_entropy:
                    if (__builtin_expect(!!(r->ent != ((void *)0)), 0)) {
                      (ERR_new(), ERR_set_debug("./providers/implementations/rands/test_rng.inc", 275, __func__), ERR_set_error)(57, 252, "param %s is repeated", s);
                      return 0;
                    }
                    r->ent = (OSSL_PARAM *)p;
                  }
                break;
                case 'n':
                  if (__builtin_expect(!!(strcmp("once", s + 6) == 0), 1)) {
                    ossl_rand_param_test_nonce:
                    if (__builtin_expect(!!(r->nonce != ((void *)0)), 0)) {
                      (ERR_new(), ERR_set_debug("./providers/implementations/rands/test_rng.inc", 287, __func__), ERR_set_error)(57, 252, "param %s is repeated", s);
                      return 0;
                    }
                    r->nonce = (OSSL_PARAM *)p;
                  }
                }
              }
            }
          }
        }
      }
    }
  return 1;
}

c_proto static void * test_rng_new(void * arg0, void * arg1, const OSSL_DISPATCH * arg2);

c_proto static void test_rng_free(void * arg0);

c_proto static int test_rng_instantiate(void * arg0, unsigned int arg1, int arg2, const unsigned char * arg3, size_t arg4, const OSSL_PARAM * arg5);

c_proto static int test_rng_uninstantiate(void * arg0);

c_proto static int test_rng_generate(void * arg0, unsigned char * arg1, size_t arg2, unsigned int arg3, int arg4, const unsigned char * arg5, size_t arg6);

c_proto static int test_rng_reseed(void * arg0, int arg1, const unsigned char * arg2, size_t arg3, const unsigned char * arg4, size_t arg5);

c_proto static size_t test_rng_nonce(void * arg0, unsigned char * arg1, unsigned int arg2, size_t arg3, size_t arg4);

c_proto static const OSSL_PARAM * test_rng_settable_ctx_params(void * arg0, void * arg1);

c_proto static int test_rng_set_ctx_params(void * arg0, const OSSL_PARAM * arg1);

c_proto static const OSSL_PARAM * test_rng_gettable_ctx_params(void * arg0, void * arg1);

c_proto static int test_rng_get_ctx_params(void * arg0, OSSL_PARAM * arg1);

c_proto static int test_rng_verify_zeroization(void * arg0);

c_proto static int test_rng_enable_locking(void * arg0);

c_proto static int test_rng_lock(void * arg0);

c_proto static void test_rng_unlock(void * arg0);

c_proto static size_t test_rng_get_seed(void * arg0, unsigned char * * arg1, int arg2, size_t arg3, size_t arg4, int arg5, const unsigned char * arg6, size_t arg7);

c_typedef struct {
  void * provctx;
  unsigned int generate;
  int state;
  unsigned int strength;
  size_t max_request;
  unsigned char * entropy;
  unsigned char * nonce;
  size_t entropy_len;
  size_t entropy_pos;
  size_t nonce_len;
  CRYPTO_RWLOCK * lock;
  uint32_t seed;
} PROV_TEST_RNG;

c_fn static void * test_rng_new(void * provctx, void * parent, const OSSL_DISPATCH * parent_dispatch) {
  PROV_TEST_RNG * t;
  t = CRYPTO_zalloc((sizeof((*t))), "providers/implementations/rands/test_rng.c", 62);
  if (t == ((void *)0))
    return ((void *)0);
  t->max_request = 2147483647;
  t->provctx = provctx;
  t->state = 0;
  return t;
}

c_fn static void test_rng_free(void * vtest) {
  PROV_TEST_RNG * t = (PROV_TEST_RNG *)vtest;
  if (t == ((void *)0))
    return;
  CRYPTO_free(t->entropy, "providers/implementations/rands/test_rng.c", 78);
  CRYPTO_free(t->nonce, "providers/implementations/rands/test_rng.c", 79);
  CRYPTO_THREAD_lock_free(t->lock);
  CRYPTO_free(t, "providers/implementations/rands/test_rng.c", 81);
}

c_fn static int test_rng_instantiate(void * vtest, unsigned int strength, int prediction_resistance, const unsigned char * pstr, size_t pstr_len, const OSSL_PARAM * params) {
  PROV_TEST_RNG * t = (PROV_TEST_RNG *)vtest;
  if (!test_rng_set_ctx_params(t, params) || strength > t->strength)
    return 0;
  t->state = 1;
  t->entropy_pos = 0;
  t->seed = 221953166;
  return 1;
}

c_fn static int test_rng_uninstantiate(void * vtest) {
  PROV_TEST_RNG * t = (PROV_TEST_RNG *)vtest;
  t->entropy_pos = 0;
  t->state = 0;
  return 1;
}

c_fn static unsigned char gen_byte(PROV_TEST_RNG * t) {
  uint32_t n;
  n = t->seed;
  n ^= n << 13;
  n ^= n >> 17;
  n ^= n << 5;
  t->seed = n;
  return n & 255;
}

c_fn static int test_rng_generate(void * vtest, unsigned char * out, size_t outlen, unsigned int strength, int prediction_resistance, const unsigned char * adin, size_t adin_len) {
  PROV_TEST_RNG * t = (PROV_TEST_RNG *)vtest;
  size_t i;
  if (strength > t->strength)
    return 0;
  if (t->generate) {
    for (i = 0; i < outlen; i++)
      out[i] = gen_byte(t);
  } else {
    if (t->entropy_len - t->entropy_pos < outlen)
      return 0;
    memcpy(out, t->entropy + t->entropy_pos, outlen);
    t->entropy_pos += outlen;
  }
  return 1;
}

c_fn static int test_rng_reseed(void * vtest, int prediction_resistance, const unsigned char * ent, size_t ent_len, const unsigned char * adin, size_t adin_len) {
  return 1;
}

c_fn static size_t test_rng_nonce(void * vtest, unsigned char * out, unsigned int strength, size_t min_noncelen, size_t max_noncelen) {
  PROV_TEST_RNG * t = (PROV_TEST_RNG *)vtest;
  size_t i;
  if (strength > t->strength)
    return 0;
  if (t->generate) {
    if (out != ((void *)0))
      for (i = 0; i < min_noncelen; i++)
        out[i] = gen_byte(t);
    return min_noncelen;
  }
  if (t->nonce == ((void *)0))
    return 0;
  i = t->nonce_len > max_noncelen ? max_noncelen : t->nonce_len;
  if (out != ((void *)0))
    memcpy(out, t->nonce, i);
  return i;
}

c_fn static int test_rng_get_ctx_params(void * vtest, OSSL_PARAM * params) {
  PROV_TEST_RNG * t = (PROV_TEST_RNG *)vtest;
  struct test_rng_get_ctx_params_st p;
  if (t == ((void *)0) || !test_rng_get_ctx_params_decoder(params, &p))
    return 0;
  if (p.state != ((void *)0) && !OSSL_PARAM_set_int(p.state, t->state))
    return 0;
  if (p.str != ((void *)0) && !OSSL_PARAM_set_uint(p.str, t->strength))
    return 0;
  if (p.maxreq != ((void *)0) && !OSSL_PARAM_set_size_t(p.maxreq, t->max_request))
    return 0;
  if (p.gen != ((void *)0) && !OSSL_PARAM_set_uint(p.gen, t->generate))
    return 0;
  return 1;
}

c_fn static const OSSL_PARAM * test_rng_gettable_ctx_params(void * vtest, void * provctx) {
  return test_rng_get_ctx_params_list;
}

c_fn static int test_rng_set_ctx_params(void * vtest, const OSSL_PARAM * params) {
  PROV_TEST_RNG * t = (PROV_TEST_RNG *)vtest;
  struct test_rng_set_ctx_params_st p;
  void * ptr = ((void *)0);
  size_t size = 0;
  if (t == ((void *)0) || !test_rng_set_ctx_params_decoder(params, &p))
    return 0;
  if (p.str != ((void *)0) && !OSSL_PARAM_get_uint(p.str, &t->strength))
    return 0;
  if (p.ent != ((void *)0)) {
    if (!OSSL_PARAM_get_octet_string(p.ent, &ptr, 0, &size))
      return 0;
    CRYPTO_free(t->entropy, "providers/implementations/rands/test_rng.c", 237);
    t->entropy = ptr;
    t->entropy_len = size;
    t->entropy_pos = 0;
    ptr = ((void *)0);
  }
  if (p.nonce != ((void *)0)) {
    if (!OSSL_PARAM_get_octet_string(p.nonce, &ptr, 0, &size))
      return 0;
    CRYPTO_free(t->nonce, "providers/implementations/rands/test_rng.c", 247);
    t->nonce = ptr;
    t->nonce_len = size;
  }
  if (p.maxreq != ((void *)0) && !OSSL_PARAM_get_size_t(p.maxreq, &t->max_request))
    return 0;
  if (p.gen != ((void *)0) && !OSSL_PARAM_get_uint(p.gen, &t->generate))
    return 0;
  return 1;
}

c_fn static const OSSL_PARAM * test_rng_settable_ctx_params(void * vtest, void * provctx) {
  return test_rng_set_ctx_params_list;
}

c_fn static int test_rng_verify_zeroization(void * vtest) {
  return 1;
}

c_fn static size_t test_rng_get_seed(void * vtest, unsigned char * * pout, int entropy, size_t min_len, size_t max_len, int prediction_resistance, const unsigned char * adin, size_t adin_len) {
  PROV_TEST_RNG * t = (PROV_TEST_RNG *)vtest;
  *pout = t->entropy;
  return t->entropy_len > max_len ? max_len : t->entropy_len;
}

c_fn static int test_rng_enable_locking(void * vtest) {
  PROV_TEST_RNG * t = (PROV_TEST_RNG *)vtest;
  if (t != ((void *)0) && t->lock == ((void *)0)) {
    t->lock = CRYPTO_THREAD_lock_new();
    if (t->lock == ((void *)0)) {
      (ERR_new(), ERR_set_debug("providers/implementations/rands/test_rng.c", 290, __func__), ERR_set_error)((57), (180), ((void *)0));
      return 0;
    }
  }
  return 1;
}

c_fn static int test_rng_lock(void * vtest) {
  PROV_TEST_RNG * t = (PROV_TEST_RNG *)vtest;
  if (t == ((void *)0) || t->lock == ((void *)0))
    return 1;
  return CRYPTO_THREAD_write_lock(t->lock);
}

c_fn static void test_rng_unlock(void * vtest) {
  PROV_TEST_RNG * t = (PROV_TEST_RNG *)vtest;
  if (t != ((void *)0) && t->lock != ((void *)0))
    CRYPTO_THREAD_unlock(t->lock);
}

c_global const OSSL_DISPATCH ossl_test_rng_functions[17] = {
  { 1, (void (*)(void))test_rng_new }, { 2, (void (*)(void))test_rng_free }, { 3, (void (*)(void))test_rng_instantiate }, { 4, (void (*)(void))test_rng_uninstantiate }, { 5, (void (*)(void))test_rng_generate }, { 6, (void (*)(void))test_rng_reseed }, { 7, (void (*)(void))test_rng_nonce }, { 8, (void (*)(void))test_rng_enable_locking },
  { 9, (void (*)(void))test_rng_lock }, { 10, (void (*)(void))test_rng_unlock }, { 13, (void (*)(void))test_rng_settable_ctx_params }, { 16, (void (*)(void))test_rng_set_ctx_params }, { 12, (void (*)(void))test_rng_gettable_ctx_params }, { 15, (void (*)(void))test_rng_get_ctx_params }, { 17, (void (*)(void))test_rng_verify_zeroization }, { 18, (void (*)(void))test_rng_get_seed },
  { 0, ((void *)0) }
};

c_tu_end sourceTU

end OpenSSL.ProvidersImplementationsRands.TestRng
