import C99.DSL

set_option maxRecDepth 2000000
set_option maxHeartbeats 0

namespace OpenSSL.CryptoEvp.BioMd

open C99

c_tu_begin sourceTU "crypto/evp/bio_md.c"


c_typedef unsigned long size_t;

c_typedef unsigned long __uint64_t;

c_typedef __uint64_t uint64_t;

c_fwd struct bio_st;

c_typedef struct bio_st BIO;

c_fwd struct evp_md_st;

c_typedef struct evp_md_st EVP_MD;

c_fwd struct evp_md_ctx_st;

c_typedef struct evp_md_ctx_st EVP_MD_CTX;

c_fwd struct engine_st;

c_typedef struct engine_st ENGINE;

c_fwd union bio_addr_st;

c_typedef union bio_addr_st BIO_ADDR;

c_proto void BIO_clear_flags(BIO * b, int flags);

c_fwd struct bio_method_st;

c_typedef struct bio_method_st BIO_METHOD;

c_typedef_fn int BIO_info_cb(BIO *, int, int);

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

c_proto int BIO_get_init(BIO * a);

c_proto int BIO_read(BIO * b, void * data, int dlen);

c_proto int BIO_write(BIO * b, const void * data, int dlen);

c_proto long BIO_ctrl(BIO * bp, int cmd, long larg, void * parg);

c_proto long BIO_callback_ctrl(BIO * b, int cmd, BIO_info_cb * fp);

c_proto BIO * BIO_next(BIO * b);

c_proto void BIO_copy_next_retry(BIO * b);

c_proto const EVP_MD * EVP_MD_CTX_get0_md(const EVP_MD_CTX * ctx);

c_proto int EVP_MD_CTX_get_size_ex(const EVP_MD_CTX * ctx);

c_proto EVP_MD_CTX * EVP_MD_CTX_new(void);

c_proto void EVP_MD_CTX_free(EVP_MD_CTX * ctx);

c_proto int EVP_MD_CTX_copy_ex(EVP_MD_CTX * out, const EVP_MD_CTX * in);

c_proto int EVP_DigestInit_ex(EVP_MD_CTX * ctx, const EVP_MD * type, ENGINE * impl);

c_proto int EVP_DigestUpdate(EVP_MD_CTX * ctx, const void * d, size_t cnt);

c_proto int EVP_DigestFinal_ex(EVP_MD_CTX * ctx, unsigned char * md, unsigned int * s);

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

c_proto static int md_write(BIO * h, const char * buf, int num);

c_proto static int md_read(BIO * h, char * buf, int size);

c_proto static int md_gets(BIO * h, char * str, int size);

c_proto static long md_ctrl(BIO * h, int cmd, long arg1, void * arg2);

c_proto static int md_new(BIO * h);

c_proto static int md_free(BIO * data);

c_proto static long md_callback_ctrl(BIO * h, int cmd, BIO_info_cb * fp);

c_global static const BIO_METHOD methods_md = {
  (8 | 512), "message digest", bwrite_conv, md_write, bread_conv, md_read, ((void *)0), md_gets,
  md_ctrl, md_new, md_free, md_callback_ctrl
};

c_fn const BIO_METHOD * BIO_f_md(void) {
  return &methods_md;
}

c_fn static int md_new(BIO * bi) {
  EVP_MD_CTX * ctx;
  ctx = EVP_MD_CTX_new();
  if (ctx == ((void *)0))
    return 0;
  BIO_set_init(bi, 1);
  BIO_set_data(bi, ctx);
  return 1;
}

c_fn static int md_free(BIO * a) {
  if (a == ((void *)0))
    return 0;
  EVP_MD_CTX_free(BIO_get_data(a));
  BIO_set_data(a, ((void *)0));
  BIO_set_init(a, 0);
  return 1;
}

c_fn static int md_read(BIO * b, char * out, int outl) {
  int ret = 0;
  EVP_MD_CTX * ctx;
  BIO * next;
  if (out == ((void *)0))
    return 0;
  ctx = BIO_get_data(b);
  next = BIO_next(b);
  if ((ctx == ((void *)0)) || (next == ((void *)0)))
    return 0;
  ret = BIO_read(next, out, outl);
  if (BIO_get_init(b)) {
    if (ret > 0) {
      if (EVP_DigestUpdate(ctx, (unsigned char *)out, (unsigned int)ret) <= 0)
        return -1;
    }
  }
  BIO_clear_flags(b, ((1 | 2 | 4) | 8));
  BIO_copy_next_retry(b);
  return ret;
}

c_fn static int md_write(BIO * b, const char * in, int inl) {
  int ret = 0;
  EVP_MD_CTX * ctx;
  BIO * next;
  if ((in == ((void *)0)) || (inl <= 0))
    return 0;
  ctx = BIO_get_data(b);
  next = BIO_next(b);
  if ((ctx != ((void *)0)) && (next != ((void *)0)))
    ret = BIO_write(next, in, inl);
  if (BIO_get_init(b)) {
    if (ret > 0) {
      if (!EVP_DigestUpdate(ctx, (const unsigned char *)in, (unsigned int)ret)) {
        BIO_clear_flags(b, ((1 | 2 | 4) | 8));
        return 0;
      }
    }
  }
  if (next != ((void *)0)) {
    BIO_clear_flags(b, ((1 | 2 | 4) | 8));
    BIO_copy_next_retry(b);
  }
  return ret;
}

c_fn static long md_ctrl(BIO * b, int cmd, long num, void * ptr) {
  EVP_MD_CTX * ctx;
  EVP_MD_CTX * dctx;
  EVP_MD_CTX * * pctx;
  const EVP_MD * * ppmd;
  EVP_MD * md;
  long ret = 1;
  BIO * dbio;
  BIO * next;
  ctx = BIO_get_data(b);
  next = BIO_next(b);
  switch (cmd) {
  case 1:
    if (BIO_get_init(b))
      ret = EVP_DigestInit_ex(ctx, EVP_MD_CTX_get0_md(ctx), ((void *)0));
    else
      ret = 0;
  if (ret > 0)
    ret = BIO_ctrl(next, cmd, num, ptr);
  break;
  case 112:
    if (BIO_get_init(b)) {
      ppmd = ptr;
      *ppmd = EVP_MD_CTX_get0_md(ctx);
    } else
      ret = 0;
  break;
  case 120:
    pctx = ptr;
  *pctx = ctx;
  BIO_set_init(b, 1);
  break;
  case 148:
    if (BIO_get_init(b)) {
      if (ctx != ptr) {
        EVP_MD_CTX_free(ctx);
        BIO_set_data(b, ptr);
      }
    } else {
      ret = 0;
    }
  break;
  case 2:
    if (ctx == ((void *)0) || next == ((void *)0))
      ret = 1;
    else
      ret = BIO_ctrl(next, cmd, num, ptr);
  break;
  case 11:
  case 101:
    BIO_clear_flags(b, ((1 | 2 | 4) | 8));
  ret = BIO_ctrl(next, cmd, num, ptr);
  BIO_copy_next_retry(b);
  break;
  case 111:
    md = ptr;
  ret = EVP_DigestInit_ex(ctx, md, ((void *)0));
  if (ret > 0)
    BIO_set_init(b, 1);
  break;
  case 12:
    dbio = ptr;
  dctx = BIO_get_data(dbio);
  if (!EVP_MD_CTX_copy_ex(dctx, ctx))
    return 0;
  BIO_set_init(b, 1);
  break;
  default:
    ret = BIO_ctrl(next, cmd, num, ptr);
  break;
  }
  return ret;
}

c_fn static long md_callback_ctrl(BIO * b, int cmd, BIO_info_cb * fp) {
  BIO * next;
  next = BIO_next(b);
  if (next == ((void *)0))
    return 0;
  return BIO_callback_ctrl(next, cmd, fp);
}

c_fn static int md_gets(BIO * bp, char * buf, int size) {
  EVP_MD_CTX * ctx;
  unsigned int ret;
  ctx = BIO_get_data(bp);
  if (size < EVP_MD_CTX_get_size_ex(ctx))
    return 0;
  if (EVP_DigestFinal_ex(ctx, (unsigned char *)buf, &ret) <= 0)
    return -1;
  return (int)ret;
}

c_tu_end sourceTU

end OpenSSL.CryptoEvp.BioMd
