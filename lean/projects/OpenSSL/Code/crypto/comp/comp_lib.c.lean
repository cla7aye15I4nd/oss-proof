import C99.DSL

set_option maxRecDepth 2000000
set_option maxHeartbeats 0

namespace OpenSSL.CryptoComp.CompLib

open C99

c_tu_begin sourceTU "crypto/comp/comp_lib.c"


c_typedef unsigned long size_t;

c_typedef long __ssize_t;

c_typedef __ssize_t ssize_t;

c_typedef ssize_t ossl_ssize_t;

c_fwd struct comp_ctx_st;

c_typedef struct comp_ctx_st COMP_CTX;

c_fwd struct comp_method_st;

c_typedef struct comp_method_st COMP_METHOD;

c_pp "void * CRYPTO_zalloc(size_t, const char *, int) __attribute__((malloc));"
c_proto void * CRYPTO_zalloc(size_t num, const char * file, int line);

c_proto void CRYPTO_free(void * ptr, const char * file, int line);

c_struct comp_method_st {
  int type;
  const char * name;
  int (*init)(COMP_CTX *);
  void (*finish)(COMP_CTX *);
  ossl_ssize_t (*compress)(COMP_CTX *, unsigned char *, size_t, unsigned char *, size_t);
  ossl_ssize_t (*expand)(COMP_CTX *, unsigned char *, size_t, unsigned char *, size_t);
};

c_struct comp_ctx_st {
  struct comp_method_st * meth;
  unsigned long compress_in;
  unsigned long compress_out;
  unsigned long expand_in;
  unsigned long expand_out;
  void * data;
};

c_fn COMP_CTX * COMP_CTX_new(COMP_METHOD * meth) {
  COMP_CTX * ret;
  if (meth == ((void *)0))
    return ((void *)0);
  if ((ret = CRYPTO_zalloc((sizeof((*ret))), "crypto/comp/comp_lib.c", 25)) == ((void *)0))
    return ((void *)0);
  ret->meth = meth;
  if ((ret->meth->init != ((void *)0)) && !ret->meth->init(ret)) {
    CRYPTO_free(ret, "crypto/comp/comp_lib.c", 29);
    ret = ((void *)0);
  }
  return ret;
}

c_fn const COMP_METHOD * COMP_CTX_get_method(const COMP_CTX * ctx) {
  return ctx->meth;
}

c_fn int COMP_get_type(const COMP_METHOD * meth) {
  if (meth == ((void *)0))
    return 0;
  return meth->type;
}

c_fn const char * COMP_get_name(const COMP_METHOD * meth) {
  if (meth == ((void *)0))
    return ((void *)0);
  return meth->name;
}

c_fn void COMP_CTX_free(COMP_CTX * ctx) {
  if (ctx == ((void *)0))
    return;
  if (ctx->meth->finish != ((void *)0))
    ctx->meth->finish(ctx);
  CRYPTO_free(ctx, "crypto/comp/comp_lib.c", 61);
}

c_fn int COMP_compress_block(COMP_CTX * ctx, unsigned char * out, int olen, unsigned char * in, int ilen) {
  int ret;
  if (ctx->meth->compress == ((void *)0)) {
    return -1;
  }
  ret = (int)ctx->meth->compress(ctx, out, olen, in, ilen);
  if (ret > 0) {
    ctx->compress_in += ilen;
    ctx->compress_out += ret;
  }
  return ret;
}

c_fn int COMP_expand_block(COMP_CTX * ctx, unsigned char * out, int olen, unsigned char * in, int ilen) {
  int ret;
  if (ctx->meth->expand == ((void *)0)) {
    return -1;
  }
  ret = (int)ctx->meth->expand(ctx, out, olen, in, ilen);
  if (ret > 0) {
    ctx->expand_in += ilen;
    ctx->expand_out += ret;
  }
  return ret;
}

c_fn int COMP_CTX_get_type(const COMP_CTX * comp) {
  return comp->meth ? comp->meth->type : 0;
}

c_tu_end sourceTU

end OpenSSL.CryptoComp.CompLib
