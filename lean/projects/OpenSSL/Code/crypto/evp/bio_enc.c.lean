import C99.DSL

set_option maxRecDepth 2000000
set_option maxHeartbeats 0

namespace OpenSSL.CryptoEvp.BioEnc

open C99

c_tu_begin sourceTU "crypto/evp/bio_enc.c"


c_typedef unsigned long size_t;

c_typedef unsigned long __uint64_t;

c_pp "extern void * memcpy(void *restrict, const void *restrict, size_t) __attribute__((nothrow, nonnull(1, 2)));"
c_proto extern void * memcpy(void * __dest, const void * __src, size_t __n);

c_typedef __uint64_t uint64_t;

c_fwd struct bio_st;

c_typedef struct bio_st BIO;

c_fwd struct evp_cipher_st;

c_typedef struct evp_cipher_st EVP_CIPHER;

c_fwd struct evp_cipher_ctx_st;

c_typedef struct evp_cipher_ctx_st EVP_CIPHER_CTX;

c_fwd struct engine_st;

c_typedef struct engine_st ENGINE;

c_pp "void * CRYPTO_zalloc(size_t, const char *, int) __attribute__((malloc));"
c_proto void * CRYPTO_zalloc(size_t num, const char * file, int line);

c_proto void CRYPTO_free(void * ptr, const char * file, int line);

c_proto void CRYPTO_clear_free(void * ptr, size_t num, const char * file, int line);

c_fwd union bio_addr_st;

c_typedef union bio_addr_st BIO_ADDR;

c_proto int BIO_test_flags(const BIO * b, int flags);

c_proto void BIO_clear_flags(BIO * b, int flags);

c_typedef long (*BIO_callback_fn)(BIO *, int, const char *, int, long, long);

c_proto extern BIO_callback_fn BIO_get_callback(const BIO * b);

c_typedef long (*BIO_callback_fn_ex)(BIO *, int, const char *, size_t, int, long, int, size_t *);

c_proto BIO_callback_fn_ex BIO_get_callback_ex(const BIO * b);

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

c_proto int BIO_method_type(const BIO * b);

c_proto void BIO_set_init(BIO * a, int init);

c_proto int BIO_read(BIO * b, void * data, int dlen);

c_proto int BIO_write(BIO * b, const void * data, int dlen);

c_proto long BIO_ctrl(BIO * bp, int cmd, long larg, void * parg);

c_proto long BIO_callback_ctrl(BIO * b, int cmd, BIO_info_cb * fp);

c_proto BIO * BIO_next(BIO * b);

c_proto void BIO_copy_next_retry(BIO * b);

c_proto int EVP_CIPHER_CTX_is_encrypting(const EVP_CIPHER_CTX * ctx);

c_proto int EVP_CIPHER_CTX_get_block_size(const EVP_CIPHER_CTX * ctx);

c_proto int EVP_CIPHER_CTX_copy(EVP_CIPHER_CTX * out, const EVP_CIPHER_CTX * in);

c_proto int EVP_CipherInit_ex(EVP_CIPHER_CTX * ctx, const EVP_CIPHER * cipher, ENGINE * impl, const unsigned char * key, const unsigned char * iv, int enc);

c_proto int EVP_CipherUpdate(EVP_CIPHER_CTX * ctx, unsigned char * out, int * outl, const unsigned char * in, int inl);

c_proto int EVP_CipherFinal_ex(EVP_CIPHER_CTX * ctx, unsigned char * outm, int * outl);

c_proto EVP_CIPHER_CTX * EVP_CIPHER_CTX_new(void);

c_proto void EVP_CIPHER_CTX_free(EVP_CIPHER_CTX * c);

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

c_proto static int enc_write(BIO * h, const char * buf, int num);

c_proto static int enc_read(BIO * h, char * buf, int size);

c_proto static long enc_ctrl(BIO * h, int cmd, long arg1, void * arg2);

c_proto static int enc_new(BIO * h);

c_proto static int enc_free(BIO * data);

c_proto static long enc_callback_ctrl(BIO * h, int cmd, BIO_info_cb * fps);

c_struct enc_struct {
  int buf_len;
  int buf_off;
  int cont;
  int finished;
  int ok;
  EVP_CIPHER_CTX * cipher;
  unsigned char * read_start;
  unsigned char * read_end;
  unsigned char buf[8480];
};

c_typedef struct enc_struct BIO_ENC_CTX;

c_global static const BIO_METHOD methods_enc = {
  (10 | 512), "cipher", bwrite_conv, enc_write, bread_conv, enc_read, ((void *)0), ((void *)0),
  enc_ctrl, enc_new, enc_free, enc_callback_ctrl
};

c_fn const BIO_METHOD * BIO_f_cipher(void) {
  return &methods_enc;
}

c_fn static int enc_new(BIO * bi) {
  BIO_ENC_CTX * ctx;
  if ((ctx = CRYPTO_zalloc((sizeof((*ctx))), "crypto/evp/bio_enc.c", 73)) == ((void *)0))
    return 0;
  ctx->cipher = EVP_CIPHER_CTX_new();
  if (ctx->cipher == ((void *)0)) {
    CRYPTO_free(ctx, "crypto/evp/bio_enc.c", 78);
    return 0;
  }
  ctx->cont = 1;
  ctx->ok = 1;
  ctx->read_end = ctx->read_start = &(ctx->buf[((256) + 32)]);
  BIO_set_data(bi, ctx);
  BIO_set_init(bi, 1);
  return 1;
}

c_fn static int enc_free(BIO * a) {
  BIO_ENC_CTX * b;
  if (a == ((void *)0))
    return 0;
  b = BIO_get_data(a);
  if (b == ((void *)0))
    return 0;
  EVP_CIPHER_CTX_free(b->cipher);
  CRYPTO_clear_free(b, (sizeof(BIO_ENC_CTX)), "crypto/evp/bio_enc.c", 102);
  BIO_set_data(a, ((void *)0));
  BIO_set_init(a, 0);
  return 1;
}

c_fn static int enc_read(BIO * b, char * out, int outl) {
  int ret = 0;
  int i;
  int blocksize;
  BIO_ENC_CTX * ctx;
  BIO * next;
  if (out == ((void *)0))
    return 0;
  ctx = BIO_get_data(b);
  next = BIO_next(b);
  if ((ctx == ((void *)0)) || (next == ((void *)0)))
    return 0;
  if (ctx->buf_len > 0) {
    i = ctx->buf_len - ctx->buf_off;
    if (i > outl)
      i = outl;
    memcpy(out, &(ctx->buf[ctx->buf_off]), i);
    ret = i;
    out += i;
    outl -= i;
    ctx->buf_off += i;
    if (ctx->buf_len == ctx->buf_off) {
      ctx->buf_len = 0;
      ctx->buf_off = 0;
    }
  }
  blocksize = EVP_CIPHER_CTX_get_block_size(ctx->cipher);
  if (blocksize == 0)
    return 0;
  if (blocksize == 1)
    blocksize = 0;
  while (outl > 0) {
    if (ctx->cont <= 0)
      break;
    if (ctx->read_start == ctx->read_end) {
      ctx->read_end = ctx->read_start = &(ctx->buf[((256) + 32)]);
      i = BIO_read(next, ctx->read_start, (1024 * 8));
      if (i > 0)
        ctx->read_end += i;
    } else {
      i = (int)(ctx->read_end - ctx->read_start);
    }
    if (i <= 0) {
      if (!BIO_test_flags(next, 8)) {
        ctx->cont = i;
        ctx->finished = 1;
        i = EVP_CipherFinal_ex(ctx->cipher, ctx->buf, &(ctx->buf_len));
        ctx->ok = i;
        ctx->buf_off = 0;
      } else {
        ret = (ret == 0) ? i : ret;
        break;
      }
    } else {
      if (outl > (256)) {
        int j = outl - blocksize;
        int buf_len;
        if (!EVP_CipherUpdate(ctx->cipher, (unsigned char *)out, &buf_len, ctx->read_start, i > j ? j : i)) {
          BIO_clear_flags(b, ((1 | 2 | 4) | 8));
          return 0;
        }
        ret += buf_len;
        out += buf_len;
        outl -= buf_len;
        if ((i -= j) <= 0) {
          ctx->read_start = ctx->read_end;
          continue;
        }
        ctx->read_start += j;
      }
      if (i > (256))
        i = (256);
      if (!EVP_CipherUpdate(ctx->cipher, ctx->buf, &ctx->buf_len, ctx->read_start, i)) {
        BIO_clear_flags(b, ((1 | 2 | 4) | 8));
        ctx->ok = 0;
        return 0;
      }
      ctx->read_start += i;
      ctx->cont = 1;
      if (ctx->buf_len == 0)
        continue;
    }
    if (ctx->buf_len <= outl)
      i = ctx->buf_len;
    else
      i = outl;
    if (i <= 0)
      break;
    memcpy(out, ctx->buf, i);
    ret += i;
    ctx->buf_off = i;
    outl -= i;
    out += i;
  }
  BIO_clear_flags(b, ((1 | 2 | 4) | 8));
  BIO_copy_next_retry(b);
  return ((ret == 0) ? ctx->cont : ret);
}

c_fn static int enc_write(BIO * b, const char * in, int inl) {
  int ret = 0;
  int n;
  int i;
  BIO_ENC_CTX * ctx;
  BIO * next;
  ctx = BIO_get_data(b);
  next = BIO_next(b);
  if ((ctx == ((void *)0)) || (next == ((void *)0)))
    return 0;
  ret = inl;
  BIO_clear_flags(b, ((1 | 2 | 4) | 8));
  n = ctx->buf_len - ctx->buf_off;
  while (n > 0) {
    i = BIO_write(next, &(ctx->buf[ctx->buf_off]), n);
    if (i <= 0) {
      BIO_copy_next_retry(b);
      return i;
    }
    ctx->buf_off += i;
    n -= i;
  }
  if ((in == ((void *)0)) || (inl <= 0))
    return 0;
  ctx->buf_off = 0;
  while (inl > 0) {
    n = (inl > (1024 * 8)) ? (1024 * 8) : inl;
    if (!EVP_CipherUpdate(ctx->cipher, ctx->buf, &ctx->buf_len, (const unsigned char *)in, n)) {
      BIO_clear_flags(b, ((1 | 2 | 4) | 8));
      ctx->ok = 0;
      return 0;
    }
    inl -= n;
    in += n;
    ctx->buf_off = 0;
    n = ctx->buf_len;
    while (n > 0) {
      i = BIO_write(next, &(ctx->buf[ctx->buf_off]), n);
      if (i <= 0) {
        BIO_copy_next_retry(b);
        return (ret == inl) ? i : ret - inl;
      }
      n -= i;
      ctx->buf_off += i;
    }
    ctx->buf_len = 0;
    ctx->buf_off = 0;
  }
  BIO_copy_next_retry(b);
  return ret;
}

c_fn static long enc_ctrl(BIO * b, int cmd, long num, void * ptr) {
  BIO * dbio;
  BIO_ENC_CTX * ctx;
  BIO_ENC_CTX * dctx;
  long ret = 1;
  int i;
  EVP_CIPHER_CTX * * c_ctx;
  BIO * next;
  int pend;
  ctx = BIO_get_data(b);
  next = BIO_next(b);
  if (ctx == ((void *)0))
    return cmd == 2;
  switch (cmd) {
  case 1:
    ctx->ok = 1;
  ctx->finished = 0;
  ctx->cont = 1;
  ctx->buf_len = 0;
  ctx->buf_off = 0;
  ctx->read_end = ctx->read_start = &(ctx->buf[((256) + 32)]);
  if (!EVP_CipherInit_ex(ctx->cipher, ((void *)0), ((void *)0), ((void *)0), ((void *)0), EVP_CIPHER_CTX_is_encrypting(ctx->cipher)))
    return 0;
  ret = BIO_ctrl(next, cmd, num, ptr);
  break;
  case 2:
    if (ctx->cont <= 0)
      ret = 1;
    else
      ret = (next == ((void *)0)) ? 1 : BIO_ctrl(next, cmd, num, ptr);
  break;
  case 13:
    ret = ctx->buf_len - ctx->buf_off;
  if (ret <= 0)
    ret = BIO_ctrl(next, cmd, num, ptr);
  break;
  case 10:
    ret = ctx->buf_len - ctx->buf_off;
  if (ret <= 0)
    ret = BIO_ctrl(next, cmd, num, ptr);
  break;
  case 11:
    again:
    while (ctx->buf_len != ctx->buf_off) {
      pend = ctx->buf_len - ctx->buf_off;
      i = enc_write(b, ((void *)0), 0);
      if (i < 0 || (ctx->buf_len - ctx->buf_off) == pend)
        return i;
    }
  if (!ctx->finished) {
    ctx->finished = 1;
    ctx->buf_off = 0;
    ret = EVP_CipherFinal_ex(ctx->cipher, (unsigned char *)ctx->buf, &(ctx->buf_len));
    ctx->ok = (int)ret;
    if (ret <= 0)
      break;
    goto again;
  }
  ret = BIO_ctrl(next, cmd, num, ptr);
  BIO_copy_next_retry(b);
  break;
  case 113:
    ret = (long)ctx->ok;
  break;
  case 101:
    BIO_clear_flags(b, ((1 | 2 | 4) | 8));
  ret = BIO_ctrl(next, cmd, num, ptr);
  BIO_copy_next_retry(b);
  break;
  case 129:
    c_ctx = (EVP_CIPHER_CTX * *)ptr;
  *c_ctx = ctx->cipher;
  BIO_set_init(b, 1);
  break;
  case 12:
    dbio = (BIO *)ptr;
  dctx = BIO_get_data(dbio);
  ret = EVP_CIPHER_CTX_copy(dctx->cipher, ctx->cipher);
  if (ret)
    BIO_set_init(dbio, 1);
  break;
  default:
    ret = BIO_ctrl(next, cmd, num, ptr);
  break;
  }
  return ret;
}

c_fn static long enc_callback_ctrl(BIO * b, int cmd, BIO_info_cb * fp) {
  BIO * next = BIO_next(b);
  if (next == ((void *)0))
    return 0;
  return BIO_callback_ctrl(next, cmd, fp);
}

c_fn int BIO_set_cipher(BIO * b, const EVP_CIPHER * c, const unsigned char * k, const unsigned char * i, int e) {
  BIO_ENC_CTX * ctx;
  BIO_callback_fn_ex callback_ex;
  long (*callback)(struct bio_st *, int, const char *, int, long, long) = ((void *)0);
  if (b == ((void *)0) || BIO_method_type(b) != (10 | 512))
    return 0;
  ctx = BIO_get_data(b);
  if (ctx == ((void *)0))
    return 0;
  if ((callback_ex = BIO_get_callback_ex(b)) != ((void *)0)) {
    if (callback_ex(b, 6, (const char *)c, 0, 4, e, 1, ((void *)0)) <= 0)
      return 0;
  } else {
    callback = BIO_get_callback(b);
    if ((callback != ((void *)0)) && (callback(b, 6, (const char *)c, 4, e, 0L) <= 0))
      return 0;
  }
  BIO_set_init(b, 1);
  if (!EVP_CipherInit_ex(ctx->cipher, c, ((void *)0), k, i, e))
    return 0;
  if (callback_ex != ((void *)0))
    return callback_ex(b, 6 | 128, (const char *)c, 0, 4, e, 1, ((void *)0));
  else
    if (callback != ((void *)0))
      return callback(b, 6, (const char *)c, 4, e, 1L);
  return 1;
}

c_tu_end sourceTU

end OpenSSL.CryptoEvp.BioEnc
