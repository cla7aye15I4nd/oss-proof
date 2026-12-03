import C99.DSL

set_option maxRecDepth 2000000
set_option maxHeartbeats 0

namespace OpenSSL.CryptoCt.CtPolicy

open C99

c_tu_begin sourceTU "crypto/ct/ct_policy.c"


c_typedef unsigned long __uint64_t;

c_typedef long __time_t;

c_typedef __uint64_t uint64_t;

c_typedef __time_t time_t;

c_typedef unsigned long size_t;

c_fwd struct x509_st;

c_typedef struct x509_st X509;

c_fwd struct ctlog_store_st;

c_typedef struct ctlog_store_st CTLOG_STORE;

c_fwd struct ct_policy_eval_ctx_st;

c_typedef struct ct_policy_eval_ctx_st CT_POLICY_EVAL_CTX;

c_fwd struct ossl_lib_ctx_st;

c_typedef struct ossl_lib_ctx_st OSSL_LIB_CTX;

c_pp "void * CRYPTO_zalloc(size_t, const char *, int) __attribute__((malloc));"
c_proto void * CRYPTO_zalloc(size_t num, const char * file, int line);

c_proto char * CRYPTO_strdup(const char * str, const char * file, int line);

c_proto void CRYPTO_free(void * ptr, const char * file, int line);

c_proto extern void X509_free(X509 * a);

c_proto int X509_up_ref(X509 * x);

c_proto CT_POLICY_EVAL_CTX * CT_POLICY_EVAL_CTX_new_ex(OSSL_LIB_CTX * libctx, const char * propq);

c_typedef struct {
  uint64_t t;
} OSSL_TIME;

c_pp "__attribute__((unused))"
c_fn static inline uint64_t safe_add_time(uint64_t a, uint64_t b, int * err) {
  uint64_t r;
  if (!__builtin_add_overflow(a, b, &r))
    return r;
  *err |= 1;
  return a + b;
}

c_pp "__attribute__((unused))"
c_fn static inline OSSL_TIME ossl_ticks2time(uint64_t ticks) {
  OSSL_TIME r;
  r.t = ticks;
  return r;
}

c_pp "__attribute__((unused))"
c_fn static inline uint64_t ossl_time2ticks(OSSL_TIME t) {
  return t.t;
}

c_proto OSSL_TIME ossl_time_now(void);

c_pp "__attribute__((unused))"
c_fn static inline OSSL_TIME ossl_time_infinite(void) {
  return ossl_ticks2time(~(uint64_t)0);
}

c_pp "__attribute__((unused))"
c_fn static inline OSSL_TIME ossl_time_add(OSSL_TIME a, OSSL_TIME b) {
  OSSL_TIME r;
  int err = 0;
  r.t = safe_add_time(a.t, b.t, &err);
  return err ? ossl_time_infinite() : r;
}

c_struct ct_policy_eval_ctx_st {
  X509 * cert;
  X509 * issuer;
  CTLOG_STORE * log_store;
  uint64_t epoch_time_in_ms;
  OSSL_LIB_CTX * libctx;
  char * propq;
};

c_global static const time_t SCT_CLOCK_DRIFT_TOLERANCE = 300;

c_fn CT_POLICY_EVAL_CTX * CT_POLICY_EVAL_CTX_new_ex(OSSL_LIB_CTX * libctx, const char * propq) {
  CT_POLICY_EVAL_CTX * ctx = CRYPTO_zalloc((sizeof(CT_POLICY_EVAL_CTX)), "crypto/ct/ct_policy.c", 31);
  OSSL_TIME now;
  if (ctx == ((void *)0))
    return ((void *)0);
  ctx->libctx = libctx;
  if (propq != ((void *)0)) {
    ctx->propq = CRYPTO_strdup(propq, "crypto/ct/ct_policy.c", 39);
    if (ctx->propq == ((void *)0)) {
      CRYPTO_free(ctx, "crypto/ct/ct_policy.c", 41);
      return ((void *)0);
    }
  }
  now = ossl_time_add(ossl_time_now(), ossl_ticks2time((SCT_CLOCK_DRIFT_TOLERANCE) * ((uint64_t)1000000000)));
  ctx->epoch_time_in_ms = (ossl_time2ticks(now) / (((uint64_t)1000000000) / 1000));
  return ctx;
}

c_fn CT_POLICY_EVAL_CTX * CT_POLICY_EVAL_CTX_new(void) {
  return CT_POLICY_EVAL_CTX_new_ex(((void *)0), ((void *)0));
}

c_fn void CT_POLICY_EVAL_CTX_free(CT_POLICY_EVAL_CTX * ctx) {
  if (ctx == ((void *)0))
    return;
  X509_free(ctx->cert);
  X509_free(ctx->issuer);
  CRYPTO_free(ctx->propq, "crypto/ct/ct_policy.c", 64);
  CRYPTO_free(ctx, "crypto/ct/ct_policy.c", 65);
}

c_fn int CT_POLICY_EVAL_CTX_set1_cert(CT_POLICY_EVAL_CTX * ctx, X509 * cert) {
  if (ctx == ((void *)0) || cert == ((void *)0) || !X509_up_ref(cert))
    return 0;
  X509_free(ctx->cert);
  ctx->cert = cert;
  return 1;
}

c_fn int CT_POLICY_EVAL_CTX_set1_issuer(CT_POLICY_EVAL_CTX * ctx, X509 * issuer) {
  if (ctx == ((void *)0) || issuer == ((void *)0) || !X509_up_ref(issuer))
    return 0;
  X509_free(ctx->issuer);
  ctx->issuer = issuer;
  return 1;
}

c_fn void CT_POLICY_EVAL_CTX_set_shared_CTLOG_STORE(CT_POLICY_EVAL_CTX * ctx, CTLOG_STORE * log_store) {
  ctx->log_store = log_store;
}

c_fn void CT_POLICY_EVAL_CTX_set_time(CT_POLICY_EVAL_CTX * ctx, uint64_t time_in_ms) {
  ctx->epoch_time_in_ms = time_in_ms;
}

c_fn X509 * CT_POLICY_EVAL_CTX_get0_cert(const CT_POLICY_EVAL_CTX * ctx) {
  return ctx->cert;
}

c_fn X509 * CT_POLICY_EVAL_CTX_get0_issuer(const CT_POLICY_EVAL_CTX * ctx) {
  return ctx->issuer;
}

c_fn const CTLOG_STORE * CT_POLICY_EVAL_CTX_get0_log_store(const CT_POLICY_EVAL_CTX * ctx) {
  return ctx->log_store;
}

c_fn uint64_t CT_POLICY_EVAL_CTX_get_time(const CT_POLICY_EVAL_CTX * ctx) {
  return ctx->epoch_time_in_ms;
}

c_tu_end sourceTU

end OpenSSL.CryptoCt.CtPolicy
