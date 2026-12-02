import C99.DSL

set_option maxRecDepth 2000000
set_option maxHeartbeats 0

namespace OpenSSL.ProvidersImplementationsDigests.Digestcommon

open C99

c_tu_begin sourceTU "providers/implementations/digests/digestcommon.c"


c_typedef unsigned long size_t;

c_pp "extern void * memset(void *, int, size_t) __attribute__((nothrow, nonnull(1)));"
c_proto extern void * memset(void * __s, int __c, size_t __n);

c_pp "extern int strcmp(const char *, const char *) __attribute__((nothrow, pure, nonnull(1, 2)));"
c_proto extern int strcmp(const char * __s1, const char * __s2);

c_fwd struct ossl_param_st;

c_typedef struct ossl_param_st OSSL_PARAM;

c_struct ossl_param_st {
  const char * key;
  unsigned int data_type;
  void * data;
  size_t data_size;
  size_t return_size;
};

c_proto void ERR_new(void);

c_proto void ERR_set_debug(const char * file, int line, const char * func);

c_proto void ERR_set_error(int lib, int reason, const char * fmt, ...);

c_proto int OSSL_PARAM_is_internal_name(const void * ptr);

c_proto int OSSL_PARAM_set_int(OSSL_PARAM * p, int val);

c_proto int OSSL_PARAM_set_size_t(OSSL_PARAM * p, size_t val);

c_global extern const char *const OSSL_DIGEST_PARAM_algid_absent;

c_global extern const char *const OSSL_DIGEST_PARAM_block_size;

c_global extern const char *const OSSL_DIGEST_PARAM_size;

c_global extern const char *const OSSL_DIGEST_PARAM_xof;

c_pp "__attribute__((unused))"
c_global static const OSSL_PARAM digest_default_get_params_list[5] = { { (("blocksize")), (2), ((((void *)0))), ((sizeof(size_t))), ((size_t)-1) }, { (("size")), (2), ((((void *)0))), ((sizeof(size_t))), ((size_t)-1) }, { (("xof")), (1), ((((void *)0))), ((sizeof(int))), ((size_t)-1) }, { (("algid-absent")), (1), ((((void *)0))), ((sizeof(int))), ((size_t)-1) }, { ((void *)0), 0, ((void *)0), 0, 0 } };

c_struct digest_default_get_params_st {
  OSSL_PARAM * aldid;
  OSSL_PARAM * bsize;
  OSSL_PARAM * size;
  OSSL_PARAM * xof;
};

c_pp "__attribute__((unused))"
c_fn static int digest_default_get_params_decoder(const OSSL_PARAM * p, struct digest_default_get_params_st * r) {
  const char * s;
  memset(r, 0, (sizeof((*r))));
  if (p != ((void *)0))
    for (; (s = p->key) != ((void *)0); p++) {
      if (OSSL_PARAM_is_internal_name(s))
        switch (s == OSSL_DIGEST_PARAM_algid_absent ? 2611 : s == OSSL_DIGEST_PARAM_block_size ? 3368 : s == OSSL_DIGEST_PARAM_size ? 2294 : s == OSSL_DIGEST_PARAM_xof ? 4059 : -1) {
        default:
          break;
        case 2611:
          goto ossl_digest_param_algid_absent;
        case 3368:
          goto ossl_digest_param_block_size;
        case 2294:
          goto ossl_digest_param_size;
        case 4059:
          goto ossl_digest_param_xof;
        }
      switch (s[0]) {
      default:
        break;
      case 'a':
        if (__builtin_expect(!!(strcmp("lgid-absent", s + 1) == 0), 1)) {
          ossl_digest_param_algid_absent:
          if (__builtin_expect(!!(r->aldid != ((void *)0)), 0)) {
            (ERR_new(), ERR_set_debug("./providers/implementations/digests/digestcommon.inc", 74, __func__), ERR_set_error)(57, 252, "param %s is repeated", s);
            return 0;
          }
          r->aldid = (OSSL_PARAM *)p;
        }
      break;
      case 'b':
        if (__builtin_expect(!!(strcmp("locksize", s + 1) == 0), 1)) {
          ossl_digest_param_block_size:
          if (__builtin_expect(!!(r->bsize != ((void *)0)), 0)) {
            (ERR_new(), ERR_set_debug("./providers/implementations/digests/digestcommon.inc", 86, __func__), ERR_set_error)(57, 252, "param %s is repeated", s);
            return 0;
          }
          r->bsize = (OSSL_PARAM *)p;
        }
      break;
      case 's':
        if (__builtin_expect(!!(strcmp("ize", s + 1) == 0), 1)) {
          ossl_digest_param_size:
          if (__builtin_expect(!!(r->size != ((void *)0)), 0)) {
            (ERR_new(), ERR_set_debug("./providers/implementations/digests/digestcommon.inc", 98, __func__), ERR_set_error)(57, 252, "param %s is repeated", s);
            return 0;
          }
          r->size = (OSSL_PARAM *)p;
        }
      break;
      case 'x':
        if (__builtin_expect(!!(strcmp("of", s + 1) == 0), 1)) {
          ossl_digest_param_xof:
          if (__builtin_expect(!!(r->xof != ((void *)0)), 0)) {
            (ERR_new(), ERR_set_debug("./providers/implementations/digests/digestcommon.inc", 110, __func__), ERR_set_error)(57, 252, "param %s is repeated", s);
            return 0;
          }
          r->xof = (OSSL_PARAM *)p;
        }
      }
    }
  return 1;
}

c_pp "__attribute__((unused))"
c_global static const OSSL_PARAM digest_default_get_ctx_params_list[1] = { { ((void *)0), 0, ((void *)0), 0, 0 } };

c_struct digest_default_get_ctx_params_st {
  int dummy;
};

c_pp "__attribute__((unused))"
c_fn static int digest_default_get_ctx_params_decoder(const OSSL_PARAM * p, struct digest_default_get_ctx_params_st * r) {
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

c_fn int ossl_digest_default_get_params(OSSL_PARAM * params, size_t blksz, size_t paramsz, unsigned long flags) {
  struct digest_default_get_params_st p;
  if (!digest_default_get_params_decoder(params, &p))
    return 0;
  if (p.bsize != ((void *)0) && !OSSL_PARAM_set_size_t(p.bsize, blksz)) {
    (ERR_new(), ERR_set_debug("providers/implementations/digests/digestcommon.c", 27, __func__), ERR_set_error)((57), (104), ((void *)0));
    return 0;
  }
  if (p.size != ((void *)0) && !OSSL_PARAM_set_size_t(p.size, paramsz)) {
    (ERR_new(), ERR_set_debug("providers/implementations/digests/digestcommon.c", 31, __func__), ERR_set_error)((57), (104), ((void *)0));
    return 0;
  }
  if (p.xof != ((void *)0) && !OSSL_PARAM_set_int(p.xof, (flags & 1) != 0)) {
    (ERR_new(), ERR_set_debug("providers/implementations/digests/digestcommon.c", 36, __func__), ERR_set_error)((57), (104), ((void *)0));
    return 0;
  }
  if (p.aldid != ((void *)0) && !OSSL_PARAM_set_int(p.aldid, (flags & 2) != 0)) {
    (ERR_new(), ERR_set_debug("providers/implementations/digests/digestcommon.c", 41, __func__), ERR_set_error)((57), (104), ((void *)0));
    return 0;
  }
  return 1;
}

c_fn const OSSL_PARAM * ossl_digest_default_gettable_ctx_params(void * ctx, void * provctx) {
  return digest_default_get_ctx_params_list;
}

c_fn int ossl_digest_default_get_ctx_params(void * ctx, OSSL_PARAM * params) {
  struct digest_default_get_ctx_params_st p;
  return digest_default_get_ctx_params_decoder(params, &p);
}

c_fn const OSSL_PARAM * ossl_digest_default_gettable_params(void * provctx) {
  return digest_default_get_params_list;
}

c_tu_end sourceTU

end OpenSSL.ProvidersImplementationsDigests.Digestcommon
