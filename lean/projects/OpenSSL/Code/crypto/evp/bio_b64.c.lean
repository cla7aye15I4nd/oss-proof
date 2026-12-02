import C99.DSL

set_option maxRecDepth 2000000
set_option maxHeartbeats 0

namespace OpenSSL.CryptoEvp.BioB64

open C99

c_tu_begin sourceTU "crypto/evp/bio_b64.c"


c_typedef unsigned long size_t;

c_typedef unsigned long __uint64_t;

c_pp "extern void * memcpy(void *restrict, const void *restrict, size_t) __attribute__((nothrow, nonnull(1, 2)));"
c_proto extern void * memcpy(void * __dest, const void * __src, size_t __n);

c_pp "extern unsigned long strlen(const char *) __attribute__((nothrow, pure, nonnull(1)));"
c_proto extern unsigned long strlen(const char * __s);

c_typedef __uint64_t uint64_t;

c_fwd struct bio_st;

c_typedef struct bio_st BIO;

c_fwd struct evp_Encode_Ctx_st;

c_typedef struct evp_Encode_Ctx_st EVP_ENCODE_CTX;

c_pp "void * CRYPTO_malloc(size_t, const char *, int) __attribute__((malloc));"
c_proto void * CRYPTO_malloc(size_t num, const char * file, int line);

c_pp "void * CRYPTO_zalloc(size_t, const char *, int) __attribute__((malloc));"
c_proto void * CRYPTO_zalloc(size_t num, const char * file, int line);

c_proto void CRYPTO_free(void * ptr, const char * file, int line);

c_fwd union bio_addr_st;

c_typedef union bio_addr_st BIO_ADDR;

c_proto int BIO_test_flags(const BIO * b, int flags);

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

c_proto int BIO_read(BIO * b, void * data, int dlen);

c_proto int BIO_write(BIO * b, const void * data, int dlen);

c_proto long BIO_ctrl(BIO * bp, int cmd, long larg, void * parg);

c_proto long BIO_callback_ctrl(BIO * b, int cmd, BIO_info_cb * fp);

c_proto BIO * BIO_next(BIO * b);

c_proto void BIO_copy_next_retry(BIO * b);

c_proto void ERR_new(void);

c_proto void ERR_set_debug(const char * file, int line, const char * func);

c_proto void ERR_set_error(int lib, int reason, const char * fmt, ...);

c_proto EVP_ENCODE_CTX * EVP_ENCODE_CTX_new(void);

c_proto void EVP_ENCODE_CTX_free(EVP_ENCODE_CTX * ctx);

c_proto int EVP_ENCODE_CTX_num(EVP_ENCODE_CTX * ctx);

c_proto void EVP_EncodeInit(EVP_ENCODE_CTX * ctx);

c_proto int EVP_EncodeUpdate(EVP_ENCODE_CTX * ctx, unsigned char * out, int * outl, const unsigned char * in, int inl);

c_proto void EVP_EncodeFinal(EVP_ENCODE_CTX * ctx, unsigned char * out, int * outl);

c_proto void EVP_DecodeInit(EVP_ENCODE_CTX * ctx);

c_proto int EVP_DecodeUpdate(EVP_ENCODE_CTX * ctx, unsigned char * out, int * outl, const unsigned char * in, int inl);

c_proto int EVP_DecodeFinal(EVP_ENCODE_CTX * ctx, unsigned char * out, int * outl);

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

c_proto void evp_encode_ctx_set_flags(EVP_ENCODE_CTX * ctx, unsigned int flags);

c_proto static int b64_write(BIO * h, const char * buf, int num);

c_proto static int b64_read(BIO * h, char * buf, int size);

c_proto static int b64_puts(BIO * h, const char * str);

c_proto static long b64_ctrl(BIO * h, int cmd, long arg1, void * arg2);

c_proto static int b64_new(BIO * h);

c_proto static int b64_free(BIO * data);

c_proto static long b64_callback_ctrl(BIO * h, int cmd, BIO_info_cb * fp);

c_struct b64_struct {
  int buf_len;
  int buf_off;
  int tmp_len;
  int tmp_nl;
  int encode;
  int start;
  int cont;
  EVP_ENCODE_CTX * base64;
  unsigned char buf[1502];
  unsigned char tmp[1024];
  unsigned char * encoded_buf;
  size_t encoded_buf_len;
  size_t encoded_len;
  size_t encoded_off;
};

c_typedef struct b64_struct BIO_B64_CTX;

c_global static const BIO_METHOD methods_b64 = {
  (11 | 512), "base64 encoding", bwrite_conv, b64_write, bread_conv, b64_read, b64_puts, ((void *)0),
  b64_ctrl, b64_new, b64_free, b64_callback_ctrl
};

c_fn const BIO_METHOD * BIO_f_base64(void) {
  return &methods_b64;
}

c_fn static int b64_new(BIO * bi) {
  BIO_B64_CTX * ctx;
  if ((ctx = CRYPTO_zalloc((sizeof((*ctx))), "crypto/evp/bio_b64.c", 75)) == ((void *)0))
    return 0;
  ctx->cont = 1;
  ctx->start = 1;
  ctx->encoded_buf = ((void *)0);
  ctx->encoded_buf_len = 0;
  ctx->base64 = EVP_ENCODE_CTX_new();
  if (ctx->base64 == ((void *)0)) {
    CRYPTO_free(ctx, "crypto/evp/bio_b64.c", 84);
    return 0;
  }
  BIO_set_data(bi, ctx);
  BIO_set_init(bi, 1);
  return 1;
}

c_fn static int b64_free(BIO * a) {
  BIO_B64_CTX * ctx;
  if (a == ((void *)0))
    return 0;
  ctx = BIO_get_data(a);
  if (ctx == ((void *)0))
    return 0;
  CRYPTO_free(ctx->encoded_buf, "crypto/evp/bio_b64.c", 105);
  ctx->encoded_buf = ((void *)0);
  ctx->encoded_buf_len = 0;
  EVP_ENCODE_CTX_free(ctx->base64);
  CRYPTO_free(ctx, "crypto/evp/bio_b64.c", 109);
  BIO_set_data(a, ((void *)0));
  BIO_set_init(a, 0);
  return 1;
}

c_fn static int b64_write_buffer(BIO * b, BIO * next, unsigned char * buf, size_t * buf_len, size_t * buf_off) {
  size_t n;
  int i;
  int dlen;
  if (!__builtin_expect(!!((*buf_len >= *buf_off) != 0), 1)) {
    (ERR_new(), ERR_set_debug("crypto/evp/bio_b64.c", 123, __func__), ERR_set_error)((32), ((259 | ((1 << 18L) | (2 << 18L)))), ((void *)0));
    return -1;
  }
  n = *buf_len - *buf_off;
  if (n > 0 && !__builtin_expect(!!((buf != ((void *)0)) != 0), 1)) {
    (ERR_new(), ERR_set_debug("crypto/evp/bio_b64.c", 129, __func__), ERR_set_error)((32), ((259 | ((1 << 18L) | (2 << 18L)))), ((void *)0));
    return -1;
  }
  while (n > 0) {
    if (n > 2147483647)
      dlen = 2147483647;
    else
      dlen = (int)n;
    i = BIO_write(next, &(buf[*buf_off]), dlen);
    if (i <= 0) {
      BIO_copy_next_retry(b);
      return i;
    }
    if (!__builtin_expect(!!(((size_t)i <= n) != 0), 1)) {
      (ERR_new(), ERR_set_debug("crypto/evp/bio_b64.c", 143, __func__), ERR_set_error)((32), ((259 | ((1 << 18L) | (2 << 18L)))), ((void *)0));
      return -1;
    }
    *buf_off += (size_t)i;
    n -= (size_t)i;
  }
  *buf_off = 0;
  *buf_len = 0;
  return 1;
}

c_fn static int b64_write_buffer_int(BIO * b, BIO * next, unsigned char * buf, int * buf_len, int * buf_off) {
  int ret;
  size_t len;
  size_t off;
  if (!__builtin_expect(!!((*buf_off >= 0) != 0), 1)) {
    (ERR_new(), ERR_set_debug("crypto/evp/bio_b64.c", 163, __func__), ERR_set_error)((32), ((259 | ((1 << 18L) | (2 << 18L)))), ((void *)0));
    return -1;
  }
  len = (size_t)*buf_len;
  off = (size_t)*buf_off;
  ret = b64_write_buffer(b, next, buf, &len, &off);
  *buf_len = (int)len;
  *buf_off = (int)off;
  return ret;
}

c_fn static int b64_write_pending(BIO_B64_CTX * ctx) {
  return ctx->encoded_len != ctx->encoded_off || ctx->buf_len != ctx->buf_off;
}

c_fn static int b64_read(BIO * b, char * out, int outl) {
  int ret = 0;
  int i;
  int ii;
  int j;
  int k;
  int x;
  int n;
  int num;
  int ret_code;
  BIO_B64_CTX * ctx;
  unsigned char * p;
  unsigned char * q;
  BIO * next;
  if (out == ((void *)0))
    return 0;
  ctx = (BIO_B64_CTX *)BIO_get_data(b);
  next = BIO_next(b);
  if (ctx == ((void *)0) || next == ((void *)0))
    return 0;
  BIO_clear_flags(b, ((1 | 2 | 4) | 8));
  if (ctx->encode != 2) {
    ctx->encode = 2;
    ctx->buf_len = 0;
    ctx->buf_off = 0;
    ctx->tmp_len = 0;
    ctx->encoded_len = 0;
    ctx->encoded_off = 0;
    EVP_DecodeInit(ctx->base64);
  }
  if (ctx->buf_len > 0) {
    if (!__builtin_expect(!!((ctx->buf_len >= ctx->buf_off) != 0), 1)) {
      (ERR_new(), ERR_set_debug("crypto/evp/bio_b64.c", 220, __func__), ERR_set_error)((32), ((259 | ((1 << 18L) | (2 << 18L)))), ((void *)0));
      return -1;
    }
    i = ctx->buf_len - ctx->buf_off;
    if (i > outl)
      i = outl;
    if (!__builtin_expect(!!((ctx->buf_off + i < (int)(sizeof((ctx->buf)))) != 0), 1)) {
      (ERR_new(), ERR_set_debug("crypto/evp/bio_b64.c", 227, __func__), ERR_set_error)((32), ((259 | ((1 << 18L) | (2 << 18L)))), ((void *)0));
      return -1;
    }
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
  ret_code = ctx->cont < 0 ? ctx->cont : 0;
  while (outl > 0) {
    int again = ctx->cont;
    if (again <= 0)
      break;
    i = BIO_read(next, &(ctx->tmp[ctx->tmp_len]), 1024 - ctx->tmp_len);
    if (i <= 0) {
      ret_code = i;
      if (!BIO_test_flags(next, 8)) {
        if (ctx->tmp_len == 0) {
          if (EVP_DecodeFinal(ctx->base64, ((void *)0), &num) < 0)
            ret_code = -1;
          EVP_DecodeInit(ctx->base64);
        }
        ctx->cont = ret_code;
      }
      if (ctx->tmp_len == 0)
        break;
      i = 0;
      again = 0;
    }
    i += ctx->tmp_len;
    ctx->tmp_len = i;
    if (ctx->start && (BIO_test_flags(b, ~(0)) & 256) != 0) {
      ctx->tmp_len = 0;
    } else
      if (ctx->start) {
        q = p = ctx->tmp;
        num = 0;
        for (j = 0; j < i; j++) {
          if (*(q++) != '\x0a')
            continue;
          if (ctx->tmp_nl) {
            p = q;
            ctx->tmp_nl = 0;
            continue;
          }
          k = EVP_DecodeUpdate(ctx->base64, ctx->buf, &num, p, (int)(q - p));
          EVP_DecodeInit(ctx->base64);
          if (k <= 0 && num == 0) {
            p = q;
            continue;
          }
          ctx->start = 0;
          if (p != ctx->tmp) {
            i -= (int)(p - ctx->tmp);
            for (x = 0; x < i; x++)
              ctx->tmp[x] = p[x];
          }
          break;
        }
        if (ctx->start) {
          if (p == ctx->tmp) {
            if (i == 1024) {
              ctx->tmp_nl = 1;
              ctx->tmp_len = 0;
            }
          } else
            if (p != q) {
              n = (int)(q - p);
              for (ii = 0; ii < n; ii++)
                ctx->tmp[ii] = p[ii];
              ctx->tmp_len = n;
            } else {
              ctx->tmp_len = 0;
            }
          if (again > 0)
            continue;
          else
            break;
        } else {
          ctx->tmp_len = 0;
        }
      } else
        if (i < 1024 && again > 0) {
          continue;
        }
    i = EVP_DecodeUpdate(ctx->base64, ctx->buf, &ctx->buf_len, ctx->tmp, i);
    ctx->tmp_len = 0;
    ctx->cont = i;
    ctx->buf_off = 0;
    if (i < 0) {
      ret_code = ctx->start ? 0 : i;
      ctx->buf_len = 0;
      break;
    }
    if (ctx->buf_len <= outl)
      i = ctx->buf_len;
    else
      i = outl;
    memcpy(out, ctx->buf, i);
    ret += i;
    ctx->buf_off = i;
    if (ctx->buf_off == ctx->buf_len) {
      ctx->buf_len = 0;
      ctx->buf_off = 0;
    }
    outl -= i;
    out += i;
  }
  BIO_copy_next_retry(b);
  return ret == 0 ? ret_code : ret;
}

c_fn static int b64_write(BIO * b, const char * in, int inl) {
  int ret = 0;
  int i;
  BIO_B64_CTX * ctx;
  BIO * next;
  size_t encoded_length;
  unsigned char * encoded;
  int n_bytes_enc;
  ctx = (BIO_B64_CTX *)BIO_get_data(b);
  next = BIO_next(b);
  if (ctx == ((void *)0) || next == ((void *)0))
    return 0;
  BIO_clear_flags(b, ((1 | 2 | 4) | 8));
  if (ctx->encode != 1) {
    ctx->encode = 1;
    ctx->buf_len = 0;
    ctx->buf_off = 0;
    ctx->tmp_len = 0;
    ctx->encoded_len = 0;
    ctx->encoded_off = 0;
    EVP_EncodeInit(ctx->base64);
    if (BIO_test_flags(b, ~(0)) & 256)
      evp_encode_ctx_set_flags(ctx->base64, 1);
  }
  if (!__builtin_expect(!!((ctx->buf_off < (int)(sizeof((ctx->buf)))) != 0), 1)) {
    (ERR_new(), ERR_set_debug("crypto/evp/bio_b64.c", 429, __func__), ERR_set_error)((32), ((259 | ((1 << 18L) | (2 << 18L)))), ((void *)0));
    return -1;
  }
  if (!__builtin_expect(!!((ctx->buf_len <= (int)(sizeof((ctx->buf)))) != 0), 1)) {
    (ERR_new(), ERR_set_debug("crypto/evp/bio_b64.c", 433, __func__), ERR_set_error)((32), ((259 | ((1 << 18L) | (2 << 18L)))), ((void *)0));
    return -1;
  }
  if (!__builtin_expect(!!((ctx->buf_len >= ctx->buf_off) != 0), 1)) {
    (ERR_new(), ERR_set_debug("crypto/evp/bio_b64.c", 437, __func__), ERR_set_error)((32), ((259 | ((1 << 18L) | (2 << 18L)))), ((void *)0));
    return -1;
  }
  if (!__builtin_expect(!!((ctx->encoded_len >= ctx->encoded_off) != 0), 1)) {
    (ERR_new(), ERR_set_debug("crypto/evp/bio_b64.c", 441, __func__), ERR_set_error)((32), ((259 | ((1 << 18L) | (2 << 18L)))), ((void *)0));
    return -1;
  }
  if (!__builtin_expect(!!((ctx->encoded_len <= ctx->encoded_buf_len) != 0), 1)) {
    (ERR_new(), ERR_set_debug("crypto/evp/bio_b64.c", 445, __func__), ERR_set_error)((32), ((259 | ((1 << 18L) | (2 << 18L)))), ((void *)0));
    return -1;
  }
  i = b64_write_buffer(b, next, ctx->encoded_buf, &ctx->encoded_len, &ctx->encoded_off);
  if (i <= 0)
    return i;
  i = b64_write_buffer_int(b, next, ctx->buf, &ctx->buf_len, &ctx->buf_off);
  if (i <= 0)
    return i;
  if (!__builtin_expect(!!((ctx->buf_off <= (int)(sizeof((ctx->buf)))) != 0), 1)) {
    (ERR_new(), ERR_set_debug("crypto/evp/bio_b64.c", 457, __func__), ERR_set_error)((32), ((259 | ((1 << 18L) | (2 << 18L)))), ((void *)0));
    return -1;
  }
  if (in == ((void *)0) || inl <= 0)
    return 0;
  encoded_length = (((((size_t)(inl)) + 2) / 3 * 4) + (((size_t)(inl)) / 48 + 1) * 2 + 80);
  if (encoded_length > (18446744073709551615UL) / 2) {
    (ERR_new(), ERR_set_debug("crypto/evp/bio_b64.c", 467, __func__), ERR_set_error)((32), (102), ((void *)0));
    return -1;
  }
  if (ctx->encoded_buf == ((void *)0) || encoded_length > ctx->encoded_buf_len) {
    CRYPTO_free(ctx->encoded_buf, "crypto/evp/bio_b64.c", 472);
    ctx->encoded_buf = ((void *)0);
    ctx->encoded_buf_len = 0;
    ctx->encoded_buf = CRYPTO_malloc(encoded_length, "crypto/evp/bio_b64.c", 475);
    if (ctx->encoded_buf == ((void *)0)) {
      (ERR_new(), ERR_set_debug("crypto/evp/bio_b64.c", 477, __func__), ERR_set_error)((32), ((256 | ((1 << 18L) | (2 << 18L)))), ((void *)0));
      return -1;
    }
    ctx->encoded_buf_len = encoded_length;
  }
  encoded = ctx->encoded_buf;
  if (encoded == ((void *)0)) {
    (ERR_new(), ERR_set_debug("crypto/evp/bio_b64.c", 486, __func__), ERR_set_error)((32), ((256 | ((1 << 18L) | (2 << 18L)))), ((void *)0));
    return -1;
  }
  n_bytes_enc = 0;
  if (!EVP_EncodeUpdate(ctx->base64, encoded, &n_bytes_enc, (unsigned char *)in, inl)) {
    return -1;
  }
  ret += inl;
  ctx->encoded_len = (size_t)n_bytes_enc;
  ctx->encoded_off = 0;
  (void)b64_write_buffer(b, next, ctx->encoded_buf, &ctx->encoded_len, &ctx->encoded_off);
  return ret;
}

c_fn static long b64_ctrl(BIO * b, int cmd, long num, void * ptr) {
  BIO_B64_CTX * ctx;
  long ret = 1;
  int i;
  BIO * next;
  ctx = (BIO_B64_CTX *)BIO_get_data(b);
  next = BIO_next(b);
  if (ctx == ((void *)0) || next == ((void *)0))
    return cmd == 2;
  switch (cmd) {
  case 1:
    ctx->cont = 1;
  ctx->start = 1;
  ctx->encode = 0;
  ctx->encoded_len = 0;
  ctx->encoded_off = 0;
  ret = BIO_ctrl(next, cmd, num, ptr);
  break;
  case 2:
    if (ctx->cont <= 0)
      ret = 1;
    else
      ret = BIO_ctrl(next, cmd, num, ptr);
  break;
  case 13:
    if (!__builtin_expect(!!((ctx->encoded_len >= ctx->encoded_off) != 0), 1)) {
      (ERR_new(), ERR_set_debug("crypto/evp/bio_b64.c", 543, __func__), ERR_set_error)((32), ((259 | ((1 << 18L) | (2 << 18L)))), ((void *)0));
      return -1;
    }
  if (!__builtin_expect(!!((ctx->buf_len >= ctx->buf_off) != 0), 1)) {
    (ERR_new(), ERR_set_debug("crypto/evp/bio_b64.c", 547, __func__), ERR_set_error)((32), ((259 | ((1 << 18L) | (2 << 18L)))), ((void *)0));
    return -1;
  }
  ret = (long)(ctx->encoded_len - ctx->encoded_off) + (ctx->buf_len - ctx->buf_off);
  if (ret == 0 && ctx->encode != 0 && EVP_ENCODE_CTX_num(ctx->base64) != 0)
    ret = 1;
  else
    if (ret <= 0)
      ret = BIO_ctrl(next, cmd, num, ptr);
  break;
  case 10:
    if (!__builtin_expect(!!((ctx->buf_len >= ctx->buf_off) != 0), 1)) {
      (ERR_new(), ERR_set_debug("crypto/evp/bio_b64.c", 560, __func__), ERR_set_error)((32), ((259 | ((1 << 18L) | (2 << 18L)))), ((void *)0));
      return -1;
    }
  ret = ctx->buf_len - ctx->buf_off;
  if (ret <= 0)
    ret = BIO_ctrl(next, cmd, num, ptr);
  break;
  case 11:
    if (ctx->encode == 1) {
      again:
      while (b64_write_pending(ctx)) {
        i = b64_write(b, ((void *)0), 0);
        if (i < 0 || (i == 0 && b64_write_pending(ctx)))
          return i;
      }
      if (EVP_ENCODE_CTX_num(ctx->base64) != 0) {
        ctx->buf_off = 0;
        EVP_EncodeFinal(ctx->base64, ctx->buf, &(ctx->buf_len));
        goto again;
      }
    }
  BIO_clear_flags(b, ((1 | 2 | 4) | 8));
  ret = BIO_ctrl(next, cmd, num, ptr);
  BIO_copy_next_retry(b);
  break;
  case 101:
    BIO_clear_flags(b, ((1 | 2 | 4) | 8));
  ret = BIO_ctrl(next, cmd, num, ptr);
  BIO_copy_next_retry(b);
  break;
  case 12:
    break;
  case 3:
  case 5:
  case 4:
  default:
    ret = BIO_ctrl(next, cmd, num, ptr);
  break;
  }
  return ret;
}

c_fn static long b64_callback_ctrl(BIO * b, int cmd, BIO_info_cb * fp) {
  BIO * next = BIO_next(b);
  if (next == ((void *)0))
    return 0;
  return BIO_callback_ctrl(next, cmd, fp);
}

c_fn static int b64_puts(BIO * b, const char * str) {
  size_t len = strlen(str);
  if (len > 2147483647)
    return -1;
  return b64_write(b, str, (int)len);
}

c_tu_end sourceTU

end OpenSSL.CryptoEvp.BioB64
