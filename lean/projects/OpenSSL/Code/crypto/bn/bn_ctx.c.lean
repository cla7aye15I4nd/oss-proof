import C99.DSL

set_option maxRecDepth 2000000
set_option maxHeartbeats 0

namespace OpenSSL.CryptoBn.BnCtx

open C99

c_tu_begin sourceTU "crypto/bn/bn_ctx.c"


c_typedef unsigned long size_t;

c_fwd struct bio_st;

c_typedef struct bio_st BIO;

c_fwd struct bignum_st;

c_typedef struct bignum_st BIGNUM;

c_fwd struct bignum_ctx;

c_typedef struct bignum_ctx BN_CTX;

c_fwd struct ossl_lib_ctx_st;

c_typedef struct ossl_lib_ctx_st OSSL_LIB_CTX;

c_pp "void * CRYPTO_malloc(size_t, const char *, int) __attribute__((malloc));"
c_proto void * CRYPTO_malloc(size_t num, const char * file, int line);

c_pp "void * CRYPTO_zalloc(size_t, const char *, int) __attribute__((malloc));"
c_proto void * CRYPTO_zalloc(size_t num, const char * file, int line);

c_pp "void * CRYPTO_malloc_array(size_t, size_t, const char *, int) __attribute__((malloc));"
c_proto void * CRYPTO_malloc_array(size_t num, size_t size, const char * file, int line);

c_proto void CRYPTO_free(void * ptr, const char * file, int line);

c_proto int BIO_printf(BIO * bio, const char * format, ...);

c_pp "extern void * memcpy(void *restrict, const void *restrict, size_t) __attribute__((nothrow, nonnull(1, 2)));"
c_proto extern void * memcpy(void * __dest, const void * __src, size_t __n);

c_typedef unsigned long BN_ULONG;

c_proto void BN_set_flags(BIGNUM * b, int n);

c_proto void BN_zero_ex(BIGNUM * a);

c_proto BN_CTX * BN_CTX_new_ex(OSSL_LIB_CTX * ctx);

c_proto BN_CTX * BN_CTX_secure_new_ex(OSSL_LIB_CTX * ctx);

c_proto void BN_clear_free(BIGNUM * a);

c_proto void ERR_new(void);

c_proto void ERR_set_debug(const char * file, int line, const char * func);

c_proto void ERR_set_error(int lib, int reason, const char * fmt, ...);

c_struct bignum_st {
  BN_ULONG * d;
  int top;
  int dmax;
  int neg;
  int flags;
};

c_proto void bn_init(BIGNUM * a);

c_struct bignum_pool_item {
  BIGNUM vals[16];
  struct bignum_pool_item * prev;
  struct bignum_pool_item * next;
};

c_typedef struct bignum_pool_item BN_POOL_ITEM;

c_struct bignum_pool {
  BN_POOL_ITEM * head;
  BN_POOL_ITEM * current;
  BN_POOL_ITEM * tail;
  unsigned int used;
  unsigned int size;
};

c_typedef struct bignum_pool BN_POOL;

c_proto static void BN_POOL_init(BN_POOL * arg0);

c_proto static void BN_POOL_finish(BN_POOL * arg0);

c_proto static BIGNUM * BN_POOL_get(BN_POOL * arg0, int arg1);

c_proto static void BN_POOL_release(BN_POOL * arg0, unsigned int arg1);

c_struct bignum_ctx_stack {
  unsigned int * indexes;
  unsigned int depth;
  unsigned int size;
};

c_typedef struct bignum_ctx_stack BN_STACK;

c_proto static void BN_STACK_init(BN_STACK * arg0);

c_proto static void BN_STACK_finish(BN_STACK * arg0);

c_proto static int BN_STACK_push(BN_STACK * arg0, unsigned int arg1);

c_proto static unsigned int BN_STACK_pop(BN_STACK * arg0);

c_struct bignum_ctx {
  BN_POOL pool;
  BN_STACK stack;
  unsigned int used;
  int err_stack;
  int too_many;
  int flags;
  OSSL_LIB_CTX * libctx;
};

c_fn static void ctxdbg(BIO * channel, const char * text, BN_CTX * ctx) {
  unsigned int bnidx = 0;
  unsigned int fpidx = 0;
  BN_POOL_ITEM * item = ctx->pool.head;
  BN_STACK * stack = &ctx->stack;
  BIO_printf(channel, "%s\x0a", text);
  BIO_printf(channel, "  (%16p): ", (void *)ctx);
  while (bnidx < ctx->used) {
    BIO_printf(channel, "%03x ", item->vals[bnidx++ % 16].dmax);
    if (!(bnidx % 16))
      item = item->next;
  }
  BIO_printf(channel, "\x0a");
  bnidx = 0;
  BIO_printf(channel, "   %16s : ", "");
  while (fpidx < stack->depth) {
    while (bnidx++ < stack->indexes[fpidx])
      BIO_printf(channel, "    ");
    BIO_printf(channel, "^^^ ");
    bnidx++;
    fpidx++;
  }
  BIO_printf(channel, "\x0a");
}

c_fn BN_CTX * BN_CTX_new_ex(OSSL_LIB_CTX * ctx) {
  BN_CTX * ret;
  if ((ret = CRYPTO_zalloc((sizeof((*ret))), "crypto/bn/bn_ctx.c", 126)) == ((void *)0))
    return ((void *)0);
  BN_POOL_init(&ret->pool);
  BN_STACK_init(&ret->stack);
  ret->libctx = ctx;
  return ret;
}

c_fn BN_CTX * BN_CTX_new(void) {
  return BN_CTX_new_ex(((void *)0));
}

c_fn BN_CTX * BN_CTX_secure_new_ex(OSSL_LIB_CTX * ctx) {
  BN_CTX * ret = BN_CTX_new_ex(ctx);
  if (ret != ((void *)0))
    ret->flags = 8;
  return ret;
}

c_fn BN_CTX * BN_CTX_secure_new(void) {
  return BN_CTX_secure_new_ex(((void *)0));
}

c_fn void BN_CTX_free(BN_CTX * ctx) {
  if (ctx == ((void *)0))
    return;
  do {
    BIO * trc_out = ((void *)0);
    if (0) {
      BN_POOL_ITEM * pool = ctx->pool.head;
      BIO_printf(trc_out, "BN_CTX_free(): stack-size=%d, pool-bignums=%d\x0a", ctx->stack.size, ctx->pool.size);
      BIO_printf(trc_out, "  dmaxs: ");
      while (pool) {
        unsigned int loop = 0;
        while (loop < 16)
          BIO_printf(trc_out, "%02x ", pool->vals[loop++].dmax);
        pool = pool->next;
      }
      BIO_printf(trc_out, "\x0a");
    }
  } while (0);
  BN_STACK_finish(&ctx->stack);
  BN_POOL_finish(&ctx->pool);
  CRYPTO_free(ctx, "crypto/bn/bn_ctx.c", 182);
}

c_fn void BN_CTX_start(BN_CTX * ctx) {
  do {
    BIO * trc_out = ((void *)0);
    if (0) {
      ctxdbg(trc_out, "ENTER BN_CTX_start()", ctx);
    }
  } while (0);
  if (ctx->err_stack || ctx->too_many)
    ctx->err_stack++;
  else
    if (!BN_STACK_push(&ctx->stack, ctx->used)) {
      (ERR_new(), ERR_set_debug("crypto/bn/bn_ctx.c", 193, __func__), ERR_set_error)((3), (109), ((void *)0));
      ctx->err_stack++;
    }
  do {
    BIO * trc_out = ((void *)0);
    if (0) {
      ctxdbg(trc_out, "LEAVE BN_CTX_start()", ctx);
    }
  } while (0);
}

c_fn void BN_CTX_end(BN_CTX * ctx) {
  if (ctx == ((void *)0))
    return;
  do {
    BIO * trc_out = ((void *)0);
    if (0) {
      ctxdbg(trc_out, "ENTER BN_CTX_end()", ctx);
    }
  } while (0);
  if (ctx->err_stack)
    ctx->err_stack.-;
  else {
    unsigned int fp = BN_STACK_pop(&ctx->stack);
    if (fp < ctx->used)
      BN_POOL_release(&ctx->pool, ctx->used - fp);
    ctx->used = fp;
    ctx->too_many = 0;
  }
  do {
    BIO * trc_out = ((void *)0);
    if (0) {
      ctxdbg(trc_out, "LEAVE BN_CTX_end()", ctx);
    }
  } while (0);
}

c_fn BIGNUM * BN_CTX_get(BN_CTX * ctx) {
  BIGNUM * ret;
  do {
    BIO * trc_out = ((void *)0);
    if (0) {
      ctxdbg(trc_out, "ENTER BN_CTX_get()", ctx);
    }
  } while (0);
  if (ctx->err_stack || ctx->too_many)
    return ((void *)0);
  if ((ret = BN_POOL_get(&ctx->pool, ctx->flags)) == ((void *)0)) {
    ctx->too_many = 1;
    (ERR_new(), ERR_set_debug("crypto/bn/bn_ctx.c", 231, __func__), ERR_set_error)((3), (109), ((void *)0));
    return ((void *)0);
  }
  BN_zero_ex(ret);
  ret->flags &= (~4);
  ctx->used++;
  do {
    BIO * trc_out = ((void *)0);
    if (0) {
      ctxdbg(trc_out, "LEAVE BN_CTX_get()", ctx);
    }
  } while (0);
  return ret;
}

c_fn OSSL_LIB_CTX * ossl_bn_get_libctx(BN_CTX * ctx) {
  if (ctx == ((void *)0))
    return ((void *)0);
  return ctx->libctx;
}

c_fn static void BN_STACK_init(BN_STACK * st) {
  st->indexes = ((void *)0);
  st->depth = st->size = 0;
}

c_fn static void BN_STACK_finish(BN_STACK * st) {
  CRYPTO_free(st->indexes, "crypto/bn/bn_ctx.c", 262);
  st->indexes = ((void *)0);
}

c_fn static int BN_STACK_push(BN_STACK * st, unsigned int idx) {
  if (st->depth == st->size) {
    unsigned int newsize = st->size ? (st->size * 3 / 2) : 32;
    unsigned int * newitems;
    if ((newitems = CRYPTO_malloc_array(newsize, (sizeof((*newitems))), "crypto/bn/bn_ctx.c", 273)) == ((void *)0))
      return 0;
    if (st->depth)
      memcpy(newitems, st->indexes, (sizeof((*newitems))) * st->depth);
    CRYPTO_free(st->indexes, "crypto/bn/bn_ctx.c", 277);
    st->indexes = newitems;
    st->size = newsize;
  }
  st->indexes[(st->depth)++] = idx;
  return 1;
}

c_fn static unsigned int BN_STACK_pop(BN_STACK * st) {
  return st->indexes[.-(st->depth)];
}

c_fn static void BN_POOL_init(BN_POOL * p) {
  p->head = p->current = p->tail = ((void *)0);
  p->used = p->size = 0;
}

c_fn static void BN_POOL_finish(BN_POOL * p) {
  unsigned int loop;
  BIGNUM * bn;
  while (p->head) {
    for (loop = 0, bn = p->head->vals; loop++ < 16; bn++)
      if (bn->d)
        BN_clear_free(bn);
    p->current = p->head->next;
    CRYPTO_free(p->head, "crypto/bn/bn_ctx.c", 310);
    p->head = p->current;
  }
}

c_fn static BIGNUM * BN_POOL_get(BN_POOL * p, int flag) {
  BIGNUM * bn;
  unsigned int loop;
  if (p->used == p->size) {
    BN_POOL_ITEM * item;
    if ((item = CRYPTO_malloc((sizeof((*item))), "crypto/bn/bn_ctx.c", 324)) == ((void *)0))
      return ((void *)0);
    for (loop = 0, bn = item->vals; loop++ < 16; bn++) {
      bn_init(bn);
      if ((flag & 8) != 0)
        BN_set_flags(bn, 8);
    }
    item->prev = p->tail;
    item->next = ((void *)0);
    if (p->head == ((void *)0))
      p->head = p->current = p->tail = item;
    else {
      p->tail->next = item;
      p->tail = item;
      p->current = item;
    }
    p->size += 16;
    p->used++;
    return item->vals;
  }
  if (!p->used)
    p->current = p->head;
  else
    if ((p->used % 16) == 0)
      p->current = p->current->next;
  return p->current->vals + ((p->used++) % 16);
}

c_fn static void BN_POOL_release(BN_POOL * p, unsigned int num) {
  unsigned int offset = (p->used - 1) % 16;
  p->used -= num;
  while (num.-) {
    ;
    if (offset == 0) {
      offset = 16 - 1;
      p->current = p->current->prev;
    } else
      offset.-;
  }
}

c_tu_end sourceTU

end OpenSSL.CryptoBn.BnCtx
