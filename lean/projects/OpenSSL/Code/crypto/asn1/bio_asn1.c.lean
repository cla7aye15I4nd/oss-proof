import C99.DSL

set_option maxRecDepth 2000000
set_option maxHeartbeats 0

namespace OpenSSL.CryptoAsn1.BioAsn1

open C99

c_tu_begin sourceTU "crypto/asn1/bio_asn1.c"


c_typedef unsigned long size_t;

c_pp "extern unsigned long strlen(const char *) __attribute__((nothrow, pure, nonnull(1)));"
c_proto extern unsigned long strlen(const char * __s);

c_typedef unsigned long __uint64_t;

c_typedef __uint64_t uint64_t;

c_fwd struct bio_st;

c_typedef struct bio_st BIO;

c_pp "void * CRYPTO_malloc(size_t, const char *, int) __attribute__((malloc));"
c_proto void * CRYPTO_malloc(size_t num, const char * file, int line);

c_pp "void * CRYPTO_zalloc(size_t, const char *, int) __attribute__((malloc));"
c_proto void * CRYPTO_zalloc(size_t num, const char * file, int line);

c_proto void CRYPTO_free(void * ptr, const char * file, int line);

c_fwd union bio_addr_st;

c_typedef union bio_addr_st BIO_ADDR;

c_proto void BIO_clear_flags(BIO * b, int flags);

c_fwd struct bio_method_st;

c_typedef struct bio_method_st BIO_METHOD;

c_typedef_fn int BIO_info_cb(BIO *, int, int);

c_typedef_fn int asn1_ps_func(BIO *, unsigned char * *, int *, void *);

c_struct bio_msg_st {
  void * data;
  size_t data_len;
  BIO_ADDR * peer;
  BIO_ADDR * local;
  uint64_t flags;
};

c_typedef struct bio_msg_st BIO_MSG;

c_proto void BIO_set_data(BIO * a, void * ptr);

c_proto void * BIO_get_data(BIO * a);

c_proto void BIO_set_init(BIO * a, int init);

c_proto int BIO_read(BIO * b, void * data, int dlen);

c_proto int BIO_gets(BIO * bp, char * buf, int size);

c_proto int BIO_write(BIO * b, const void * data, int dlen);

c_proto long BIO_ctrl(BIO * bp, int cmd, long larg, void * parg);

c_proto long BIO_callback_ctrl(BIO * b, int cmd, BIO_info_cb * fp);

c_proto BIO * BIO_next(BIO * b);

c_proto void BIO_copy_next_retry(BIO * b);

c_struct bio_method_st {
  int type;
  char * name;
  int (*bwrite)(BIO *, const char *, size_t, size_t *);
  int (*bwrite_old)(BIO *, const char *, int);
  int (*bread)(BIO *, char *, size_t, size_t *);
  int (*bread_old)(BIO *, char *, int);
  int (*bputs)(BIO *, const char *);
  int (*bgets)(BIO *, char *, int);
  long (*ctrl)(BIO *, int, long, void *);
  int (*create)(BIO *);
  int (*destroy)(BIO *);
  long (*callback_ctrl)(BIO *, int, BIO_info_cb *);
  int (*bsendmmsg)(BIO *, BIO_MSG *, size_t, size_t, uint64_t, size_t *);
  int (*brecvmmsg)(BIO *, BIO_MSG *, size_t, size_t, uint64_t, size_t *);
};

c_proto int bwrite_conv(BIO * bio, const char * data, size_t datal, size_t * written);

c_proto int bread_conv(BIO * bio, char * data, size_t datal, size_t * read);

c_proto void ASN1_put_object(unsigned char * * pp, int constructed, int length, int tag, int xclass);

c_proto int ASN1_object_size(int constructed, int length, int tag);

c_proto void ERR_new(void);

c_proto void ERR_set_debug(const char * file, int line, const char * func);

c_proto void ERR_set_error(int lib, int reason, const char * fmt, ...);

c_typedef enum { ASN1_STATE_START, ASN1_STATE_PRE_COPY, ASN1_STATE_HEADER, ASN1_STATE_HEADER_COPY, ASN1_STATE_DATA_COPY, ASN1_STATE_POST_COPY, ASN1_STATE_DONE } asn1_bio_state_t;

c_struct BIO_ASN1_EX_FUNCS_st {
  asn1_ps_func * ex_func;
  asn1_ps_func * ex_free_func;
};

c_typedef struct BIO_ASN1_EX_FUNCS_st BIO_ASN1_EX_FUNCS;

c_struct BIO_ASN1_BUF_CTX_t {
  asn1_bio_state_t state;
  unsigned char * buf;
  int bufsize;
  int bufpos;
  int buflen;
  int copylen;
  int asn1_class;
  int asn1_tag;
  asn1_ps_func * prefix;
  asn1_ps_func * prefix_free;
  asn1_ps_func * suffix;
  asn1_ps_func * suffix_free;
  unsigned char * ex_buf;
  int ex_len;
  int ex_pos;
  void * ex_arg;
};

c_typedef struct BIO_ASN1_BUF_CTX_t BIO_ASN1_BUF_CTX;

c_proto static int asn1_bio_write(BIO * h, const char * buf, int num);

c_proto static int asn1_bio_read(BIO * h, char * buf, int size);

c_proto static int asn1_bio_puts(BIO * h, const char * str);

c_proto static int asn1_bio_gets(BIO * h, char * str, int size);

c_proto static long asn1_bio_ctrl(BIO * h, int cmd, long arg1, void * arg2);

c_proto static int asn1_bio_new(BIO * h);

c_proto static int asn1_bio_free(BIO * data);

c_proto static long asn1_bio_callback_ctrl(BIO * h, int cmd, BIO_info_cb * fp);

c_proto static int asn1_bio_init(BIO_ASN1_BUF_CTX * ctx, int size);

c_proto static int asn1_bio_flush_ex(BIO * b, BIO_ASN1_BUF_CTX * ctx, asn1_ps_func * cleanup, asn1_bio_state_t next);

c_proto static int asn1_bio_setup_ex(BIO * b, BIO_ASN1_BUF_CTX * ctx, asn1_ps_func * setup, asn1_bio_state_t ex_state, asn1_bio_state_t other_state);

c_global static const BIO_METHOD methods_asn1 = {
  (22 | 512), "asn1", bwrite_conv, asn1_bio_write, bread_conv, asn1_bio_read, asn1_bio_puts, asn1_bio_gets,
  asn1_bio_ctrl, asn1_bio_new, asn1_bio_free, asn1_bio_callback_ctrl
};

c_fn const BIO_METHOD * BIO_f_asn1(void) {
  return &methods_asn1;
}

c_fn static int asn1_bio_new(BIO * b) {
  BIO_ASN1_BUF_CTX * ctx = CRYPTO_zalloc((sizeof((*ctx))), "crypto/asn1/bio_asn1.c", 101);
  if (ctx == ((void *)0))
    return 0;
  if (!asn1_bio_init(ctx, 20)) {
    CRYPTO_free(ctx, "crypto/asn1/bio_asn1.c", 106);
    return 0;
  }
  BIO_set_data(b, ctx);
  BIO_set_init(b, 1);
  return 1;
}

c_fn static int asn1_bio_init(BIO_ASN1_BUF_CTX * ctx, int size) {
  if (size <= 0) {
    (ERR_new(), ERR_set_debug("crypto/asn1/bio_asn1.c", 118, __func__), ERR_set_error)((13), ((262 | (2 << 18L))), ((void *)0));
    return 0;
  }
  if ((ctx->buf = CRYPTO_malloc(size, "crypto/asn1/bio_asn1.c", 121)) == ((void *)0))
    return 0;
  ctx->bufsize = size;
  ctx->asn1_class = 0;
  ctx->asn1_tag = 4;
  ctx->state = ASN1_STATE_START;
  return 1;
}

c_fn static int asn1_bio_free(BIO * b) {
  BIO_ASN1_BUF_CTX * ctx;
  if (b == ((void *)0))
    return 0;
  ctx = BIO_get_data(b);
  if (ctx == ((void *)0))
    return 0;
  if (ctx->prefix_free != ((void *)0))
    ctx->prefix_free(b, &ctx->ex_buf, &ctx->ex_len, &ctx->ex_arg);
  if (ctx->suffix_free != ((void *)0))
    ctx->suffix_free(b, &ctx->ex_buf, &ctx->ex_len, &ctx->ex_arg);
  CRYPTO_free(ctx->buf, "crypto/asn1/bio_asn1.c", 146);
  CRYPTO_free(ctx, "crypto/asn1/bio_asn1.c", 147);
  BIO_set_data(b, ((void *)0));
  BIO_set_init(b, 0);
  return 1;
}

c_fn static int asn1_bio_write(BIO * b, const char * in, int inl) {
  BIO_ASN1_BUF_CTX * ctx;
  int wrmax;
  int wrlen;
  int ret;
  unsigned char * p;
  BIO * next;
  ctx = BIO_get_data(b);
  next = BIO_next(b);
  if (in == ((void *)0) || inl < 0 || ctx == ((void *)0) || next == ((void *)0))
    return 0;
  wrlen = 0;
  ret = -1;
  for (; ; ) {
    switch (ctx->state) {
    case ASN1_STATE_START:
      if (!asn1_bio_setup_ex(b, ctx, ctx->prefix, ASN1_STATE_PRE_COPY, ASN1_STATE_HEADER))
        return -1;
    break;
    case ASN1_STATE_PRE_COPY:
      ret = asn1_bio_flush_ex(b, ctx, ctx->prefix_free, ASN1_STATE_HEADER);
    if (ret <= 0)
      goto done;
    break;
    case ASN1_STATE_HEADER:
      ctx->buflen = ASN1_object_size(0, inl, ctx->asn1_tag) - inl;
    if (!__builtin_expect(!!((ctx->buflen <= ctx->bufsize) != 0), 1))
      return -1;
    p = ctx->buf;
    ASN1_put_object(&p, 0, inl, ctx->asn1_tag, ctx->asn1_class);
    ctx->copylen = inl;
    ctx->state = ASN1_STATE_HEADER_COPY;
    break;
    case ASN1_STATE_HEADER_COPY:
      ret = BIO_write(next, ctx->buf + ctx->bufpos, ctx->buflen);
    if (ret <= 0)
      goto done;
    ctx->buflen -= ret;
    if (ctx->buflen)
      ctx->bufpos += ret;
    else {
      ctx->bufpos = 0;
      ctx->state = ASN1_STATE_DATA_COPY;
    }
    break;
    case ASN1_STATE_DATA_COPY:
      if (inl > ctx->copylen)
        wrmax = ctx->copylen;
      else
        wrmax = inl;
    ret = BIO_write(next, in, wrmax);
    if (ret <= 0)
      goto done;
    wrlen += ret;
    ctx->copylen -= ret;
    in += ret;
    inl -= ret;
    if (ctx->copylen == 0)
      ctx->state = ASN1_STATE_HEADER;
    if (inl == 0)
      goto done;
    break;
    case ASN1_STATE_POST_COPY:
    case ASN1_STATE_DONE:
      BIO_clear_flags(b, ((1 | 2 | 4) | 8));
    return 0;
    }
  }
  done:
  BIO_clear_flags(b, ((1 | 2 | 4) | 8));
  BIO_copy_next_retry(b);
  return (wrlen > 0) ? wrlen : ret;
}

c_fn static int asn1_bio_flush_ex(BIO * b, BIO_ASN1_BUF_CTX * ctx, asn1_ps_func * cleanup, asn1_bio_state_t next) {
  int ret;
  BIO * next_bio = BIO_next(b);
  if (ctx->ex_len <= 0)
    return 1;
  if (next_bio == ((void *)0))
    return 0;
  for (; ; ) {
    ret = BIO_write(next_bio, ctx->ex_buf + ctx->ex_pos, ctx->ex_len);
    BIO_clear_flags(b, ((1 | 2 | 4) | 8));
    BIO_copy_next_retry(b);
    if (ret <= 0)
      break;
    ctx->ex_len -= ret;
    if (ctx->ex_len > 0)
      ctx->ex_pos += ret;
    else {
      if (cleanup)
        cleanup(b, &ctx->ex_buf, &ctx->ex_len, &ctx->ex_arg);
      ctx->state = next;
      ctx->ex_pos = 0;
      break;
    }
  }
  return ret;
}

c_fn static int asn1_bio_setup_ex(BIO * b, BIO_ASN1_BUF_CTX * ctx, asn1_ps_func * setup, asn1_bio_state_t ex_state, asn1_bio_state_t other_state) {
  if (setup && !setup(b, &ctx->ex_buf, &ctx->ex_len, &ctx->ex_arg)) {
    BIO_clear_flags(b, ((1 | 2 | 4) | 8));
    return 0;
  }
  if (ctx->ex_len > 0)
    ctx->state = ex_state;
  else
    ctx->state = other_state;
  return 1;
}

c_fn static int asn1_bio_read(BIO * b, char * in, int inl) {
  int ret = 0;
  BIO * next = BIO_next(b);
  if (next == ((void *)0))
    return 0;
  ret = BIO_read(next, in, inl);
  BIO_clear_flags(b, ((1 | 2 | 4) | 8));
  BIO_copy_next_retry(b);
  return ret;
}

c_fn static int asn1_bio_puts(BIO * b, const char * str) {
  size_t len = strlen(str);
  if (len > 2147483647)
    return -1;
  return asn1_bio_write(b, str, (int)len);
}

c_fn static int asn1_bio_gets(BIO * b, char * str, int size) {
  int ret = 0;
  BIO * next = BIO_next(b);
  if (next == ((void *)0))
    return 0;
  ret = BIO_gets(next, str, size);
  BIO_clear_flags(b, ((1 | 2 | 4) | 8));
  BIO_copy_next_retry(b);
  return ret;
}

c_fn static long asn1_bio_callback_ctrl(BIO * b, int cmd, BIO_info_cb * fp) {
  BIO * next = BIO_next(b);
  if (next == ((void *)0))
    return 0;
  return BIO_callback_ctrl(next, cmd, fp);
}

c_fn static long asn1_bio_ctrl(BIO * b, int cmd, long arg1, void * arg2) {
  BIO_ASN1_BUF_CTX * ctx;
  BIO_ASN1_EX_FUNCS * ex_func;
  long ret = 1;
  BIO * next;
  ctx = BIO_get_data(b);
  if (ctx == ((void *)0))
    return 0;
  next = BIO_next(b);
  switch (cmd) {
  case 149:
    ex_func = arg2;
  ctx->prefix = ex_func->ex_func;
  ctx->prefix_free = ex_func->ex_free_func;
  break;
  case 150:
    ex_func = arg2;
  ex_func->ex_func = ctx->prefix;
  ex_func->ex_free_func = ctx->prefix_free;
  break;
  case 151:
    ex_func = arg2;
  ctx->suffix = ex_func->ex_func;
  ctx->suffix_free = ex_func->ex_free_func;
  break;
  case 152:
    ex_func = arg2;
  ex_func->ex_func = ctx->suffix;
  ex_func->ex_free_func = ctx->suffix_free;
  break;
  case 153:
    ctx->ex_arg = arg2;
  break;
  case 154:
    *(void * *)arg2 = ctx->ex_arg;
  break;
  case 101:
    if (next == ((void *)0))
      return 0;
  BIO_clear_flags(b, ((1 | 2 | 4) | 8));
  ret = BIO_ctrl(next, cmd, arg1, arg2);
  BIO_copy_next_retry(b);
  break;
  case 11:
    if (next == ((void *)0))
      return 0;
  if (ctx->state == ASN1_STATE_HEADER) {
    if (!asn1_bio_setup_ex(b, ctx, ctx->suffix, ASN1_STATE_POST_COPY, ASN1_STATE_DONE))
      return 0;
  }
  if (ctx->state == ASN1_STATE_POST_COPY) {
    ret = asn1_bio_flush_ex(b, ctx, ctx->suffix_free, ASN1_STATE_DONE);
    if (ret <= 0)
      return ret;
  }
  BIO_clear_flags(b, ((1 | 2 | 4) | 8));
  if (ctx->state == ASN1_STATE_DONE) {
    ret = BIO_ctrl(next, cmd, arg1, arg2);
    BIO_copy_next_retry(b);
    return ret;
  } else {
    return 0;
  }
  case 2:
    if (next == ((void *)0))
      return 1;
  return BIO_ctrl(next, cmd, arg1, arg2);
  default:
    if (next == ((void *)0))
      return 0;
  return BIO_ctrl(next, cmd, arg1, arg2);
  }
  return ret;
}

c_fn static int asn1_bio_set_ex(BIO * b, int cmd, asn1_ps_func * ex_func, asn1_ps_func * ex_free_func) {
  BIO_ASN1_EX_FUNCS extmp;
  extmp.ex_func = ex_func;
  extmp.ex_free_func = ex_free_func;
  return BIO_ctrl(b, cmd, 0, &extmp);
}

c_fn static int asn1_bio_get_ex(BIO * b, int cmd, asn1_ps_func * * ex_func, asn1_ps_func * * ex_free_func) {
  BIO_ASN1_EX_FUNCS extmp;
  int ret;
  ret = BIO_ctrl(b, cmd, 0, &extmp);
  if (ret > 0) {
    *ex_func = extmp.ex_func;
    *ex_free_func = extmp.ex_free_func;
  }
  return ret;
}

c_fn int BIO_asn1_set_prefix(BIO * b, asn1_ps_func * prefix, asn1_ps_func * prefix_free) {
  return asn1_bio_set_ex(b, 149, prefix, prefix_free);
}

c_fn int BIO_asn1_get_prefix(BIO * b, asn1_ps_func * * pprefix, asn1_ps_func * * pprefix_free) {
  return asn1_bio_get_ex(b, 150, pprefix, pprefix_free);
}

c_fn int BIO_asn1_set_suffix(BIO * b, asn1_ps_func * suffix, asn1_ps_func * suffix_free) {
  return asn1_bio_set_ex(b, 151, suffix, suffix_free);
}

c_fn int BIO_asn1_get_suffix(BIO * b, asn1_ps_func * * psuffix, asn1_ps_func * * psuffix_free) {
  return asn1_bio_get_ex(b, 152, psuffix, psuffix_free);
}

c_tu_end sourceTU

end OpenSSL.CryptoAsn1.BioAsn1
