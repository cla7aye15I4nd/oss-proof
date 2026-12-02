import C99.DSL

set_option maxRecDepth 2000000
set_option maxHeartbeats 0

namespace OpenSSL.CryptoBio.BfLbuf

open C99

c_tu_begin sourceTU "crypto/bio/bf_lbuf.c"


c_typedef unsigned long size_t;

c_typedef unsigned char __uint8_t;

c_typedef unsigned short __uint16_t;

c_typedef unsigned int __uint32_t;

c_typedef unsigned long __uint64_t;

c_typedef __uint8_t uint8_t;

c_typedef __uint16_t uint16_t;

c_typedef __uint32_t uint32_t;

c_typedef __uint64_t uint64_t;

c_fwd struct bio_st;

c_typedef struct bio_st BIO;

c_fwd struct crypto_ex_data_st;

c_typedef struct crypto_ex_data_st CRYPTO_EX_DATA;

c_fwd struct ossl_lib_ctx_st;

c_typedef struct ossl_lib_ctx_st OSSL_LIB_CTX;

c_fwd struct stack_st_void;

c_struct crypto_ex_data_st {
  OSSL_LIB_CTX * ctx;
  struct stack_st_void * sk;
};

c_fwd struct stack_st_void;

c_pp "void * CRYPTO_malloc(size_t, const char *, int) __attribute__((malloc));"
c_proto void * CRYPTO_malloc(size_t num, const char * file, int line);

c_proto void CRYPTO_free(void * ptr, const char * file, int line);

c_pp "extern void * memcpy(void *restrict, const void *restrict, size_t) __attribute__((nothrow, nonnull(1, 2)));"
c_proto extern void * memcpy(void * __dest, const void * __src, size_t __n);

c_pp "extern void * memmove(void *, const void *, size_t) __attribute__((nothrow, nonnull(1, 2)));"
c_proto extern void * memmove(void * __dest, const void * __src, size_t __n);

c_pp "extern unsigned long strlen(const char *) __attribute__((nothrow, pure, nonnull(1)));"
c_proto extern unsigned long strlen(const char * __s);

c_typedef unsigned short sa_family_t;

c_pp "struct __attribute__((may_alias)) sockaddr;"
c_struct sockaddr {
  sa_family_t sa_family;
  char sa_data[14];
};

c_typedef uint32_t in_addr_t;

c_struct in_addr {
  in_addr_t s_addr;
};

c_typedef uint16_t in_port_t;

c_struct in6_addr {
  union {
    uint8_t __u6_addr8[16];
    uint16_t __u6_addr16[8];
    uint32_t __u6_addr32[4];
  } __in6_u;
};

c_pp "struct __attribute__((may_alias)) sockaddr_in;"
c_struct sockaddr_in {
  sa_family_t sin_family;
  in_port_t sin_port;
  struct in_addr sin_addr;
  unsigned char sin_zero[8];
};

c_pp "struct __attribute__((may_alias)) sockaddr_in6;"
c_struct sockaddr_in6 {
  sa_family_t sin6_family;
  in_port_t sin6_port;
  uint32_t sin6_flowinfo;
  struct in6_addr sin6_addr;
  uint32_t sin6_scope_id;
};

c_pp "struct __attribute__((may_alias)) sockaddr_un;"
c_struct sockaddr_un {
  sa_family_t sun_family;
  char sun_path[108];
};

c_union bio_addr_st {
  struct sockaddr sa;
  struct sockaddr_in6 s_in6;
  struct sockaddr_in s_in;
  struct sockaddr_un s_un;
};

c_typedef union bio_addr_st BIO_ADDR;

c_proto void BIO_clear_flags(BIO * b, int flags);

c_typedef long (*BIO_callback_fn)(BIO *, int, const char *, int, long, long);

c_typedef long (*BIO_callback_fn_ex)(BIO *, int, const char *, size_t, int, long, int, size_t *);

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

c_proto int BIO_read(BIO * b, void * data, int dlen);

c_proto int BIO_gets(BIO * bp, char * buf, int size);

c_proto int BIO_write(BIO * b, const void * data, int dlen);

c_proto long BIO_ctrl(BIO * bp, int cmd, long larg, void * parg);

c_proto long BIO_callback_ctrl(BIO * b, int cmd, BIO_info_cb * fp);

c_proto long BIO_int_ctrl(BIO * bp, int cmd, long larg, int iarg);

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

c_typedef struct {
  _Atomic(int) val;
} CRYPTO_REF_COUNT;

c_struct bio_st {
  OSSL_LIB_CTX * libctx;
  const BIO_METHOD * method;
  BIO_callback_fn callback;
  BIO_callback_fn_ex callback_ex;
  char * cb_arg;
  int init;
  int shutdown;
  int flags;
  int retry_reason;
  int num;
  void * ptr;
  struct bio_st * next_bio;
  struct bio_st * prev_bio;
  CRYPTO_REF_COUNT references;
  uint64_t num_read;
  uint64_t num_write;
  CRYPTO_EX_DATA ex_data;
};

c_proto static int linebuffer_write(BIO * h, const char * buf, int num);

c_proto static int linebuffer_read(BIO * h, char * buf, int size);

c_proto static int linebuffer_puts(BIO * h, const char * str);

c_proto static int linebuffer_gets(BIO * h, char * str, int size);

c_proto static long linebuffer_ctrl(BIO * h, int cmd, long arg1, void * arg2);

c_proto static int linebuffer_new(BIO * h);

c_proto static int linebuffer_free(BIO * data);

c_proto static long linebuffer_callback_ctrl(BIO * h, int cmd, BIO_info_cb * fp);

c_global static const BIO_METHOD methods_linebuffer = {
  (20 | 512), "linebuffer", bwrite_conv, linebuffer_write, bread_conv, linebuffer_read, linebuffer_puts, linebuffer_gets,
  linebuffer_ctrl, linebuffer_new, linebuffer_free, linebuffer_callback_ctrl
};

c_fn const BIO_METHOD * BIO_f_linebuffer(void) {
  return &methods_linebuffer;
}

c_struct bio_linebuffer_ctx_struct {
  char * obuf;
  int obuf_size;
  int obuf_len;
};

c_typedef struct bio_linebuffer_ctx_struct BIO_LINEBUFFER_CTX;

c_fn static int linebuffer_new(BIO * bi) {
  BIO_LINEBUFFER_CTX * ctx;
  if ((ctx = CRYPTO_malloc((sizeof((*ctx))), "crypto/bio/bf_lbuf.c", 60)) == ((void *)0))
    return 0;
  ctx->obuf = CRYPTO_malloc(1024 * 10, "crypto/bio/bf_lbuf.c", 62);
  if (ctx->obuf == ((void *)0)) {
    CRYPTO_free(ctx, "crypto/bio/bf_lbuf.c", 64);
    return 0;
  }
  ctx->obuf_size = 1024 * 10;
  ctx->obuf_len = 0;
  bi->init = 1;
  bi->ptr = (char *)ctx;
  bi->flags = 0;
  return 1;
}

c_fn static int linebuffer_free(BIO * a) {
  BIO_LINEBUFFER_CTX * b;
  if (a == ((void *)0))
    return 0;
  b = (BIO_LINEBUFFER_CTX *)a->ptr;
  CRYPTO_free(b->obuf, "crypto/bio/bf_lbuf.c", 83);
  CRYPTO_free(a->ptr, "crypto/bio/bf_lbuf.c", 84);
  a->ptr = ((void *)0);
  a->init = 0;
  a->flags = 0;
  return 1;
}

c_fn static int linebuffer_read(BIO * b, char * out, int outl) {
  int ret = 0;
  if (out == ((void *)0))
    return 0;
  if (b->next_bio == ((void *)0))
    return 0;
  ret = BIO_read(b->next_bio, out, outl);
  BIO_clear_flags(b, ((1 | 2 | 4) | 8));
  BIO_copy_next_retry(b);
  return ret;
}

c_fn static int linebuffer_write(BIO * b, const char * in, int inl) {
  int i;
  int num = 0;
  int foundnl;
  BIO_LINEBUFFER_CTX * ctx;
  if ((in == ((void *)0)) || (inl <= 0))
    return 0;
  ctx = (BIO_LINEBUFFER_CTX *)b->ptr;
  if ((ctx == ((void *)0)) || (b->next_bio == ((void *)0)))
    return 0;
  BIO_clear_flags(b, ((1 | 2 | 4) | 8));
  do {
    const char * p;
    char c;
    for (p = in, c = '\x00'; p < in + inl && (c = *p) != '\x0a'; p++)
      ;
    if (c == '\x0a') {
      p++;
      foundnl = 1;
    } else
      foundnl = 0;
    while ((foundnl || p - in > ctx->obuf_size - ctx->obuf_len) && ctx->obuf_len > 0) {
      int orig_olen = ctx->obuf_len;
      int llen = (int)(p - in);
      i = ctx->obuf_size - ctx->obuf_len;
      if (llen > 0) {
        if (i >= llen) {
          memcpy(&(ctx->obuf[ctx->obuf_len]), in, llen);
          ctx->obuf_len += llen;
          inl -= llen;
          num += llen;
          in = p;
        } else {
          memcpy(&(ctx->obuf[ctx->obuf_len]), in, i);
          ctx->obuf_len += i;
          inl -= i;
          in += i;
          num += i;
        }
      }
      i = BIO_write(b->next_bio, ctx->obuf, ctx->obuf_len);
      if (i <= 0) {
        ctx->obuf_len = orig_olen;
        BIO_copy_next_retry(b);
        if (i < 0)
          return ((num > 0) ? num : i);
        if (i == 0)
          return num;
      }
      if (i < ctx->obuf_len)
        memmove(ctx->obuf, ctx->obuf + i, ctx->obuf_len - i);
      ctx->obuf_len -= i;
    }
    if ((foundnl || p - in > ctx->obuf_size) && p - in > 0) {
      i = BIO_write(b->next_bio, in, (int)(p - in));
      if (i <= 0) {
        BIO_copy_next_retry(b);
        if (i < 0)
          return ((num > 0) ? num : i);
        if (i == 0)
          return num;
      }
      num += i;
      in += i;
      inl -= i;
    }
  } while (foundnl && inl > 0);
  while (inl > 0) {
    size_t avail = (size_t)ctx->obuf_size - (size_t)ctx->obuf_len;
    size_t to_copy;
    if (avail == 0) {
      i = BIO_write(b->next_bio, ctx->obuf, ctx->obuf_len);
      if (i <= 0) {
        BIO_copy_next_retry(b);
        return num > 0 ? num : i;
      }
      if (i < ctx->obuf_len)
        memmove(ctx->obuf, ctx->obuf + i, ctx->obuf_len - i);
      ctx->obuf_len -= i;
      continue;
    }
    to_copy = inl > (int)avail ? avail : (size_t)inl;
    memcpy(&(ctx->obuf[ctx->obuf_len]), in, to_copy);
    ctx->obuf_len += (int)to_copy;
    in += to_copy;
    inl -= (int)to_copy;
    num += (int)to_copy;
  }
  return num;
}

c_fn static long linebuffer_ctrl(BIO * b, int cmd, long num, void * ptr) {
  BIO * dbio;
  BIO_LINEBUFFER_CTX * ctx;
  long ret = 1;
  char * p;
  int r;
  int obs;
  ctx = (BIO_LINEBUFFER_CTX *)b->ptr;
  switch (cmd) {
  case 1:
    ctx->obuf_len = 0;
  if (b->next_bio == ((void *)0))
    return 0;
  ret = BIO_ctrl(b->next_bio, cmd, num, ptr);
  break;
  case 3:
    ret = (long)ctx->obuf_len;
  break;
  case 13:
    ret = (long)ctx->obuf_len;
  if (ret == 0) {
    if (b->next_bio == ((void *)0))
      return 0;
    ret = BIO_ctrl(b->next_bio, cmd, num, ptr);
  }
  break;
  case 117:
    if (num > 2147483647)
      return 0;
  obs = (int)num;
  p = ctx->obuf;
  if ((obs > 1024 * 10) && (obs != ctx->obuf_size)) {
    p = CRYPTO_malloc((size_t)obs, "crypto/bio/bf_lbuf.c", 256);
    if (p == ((void *)0))
      return 0;
  }
  if (ctx->obuf != p) {
    if (ctx->obuf_len > obs) {
      ctx->obuf_len = obs;
    }
    memcpy(p, ctx->obuf, ctx->obuf_len);
    CRYPTO_free(ctx->obuf, "crypto/bio/bf_lbuf.c", 265);
    ctx->obuf = p;
    ctx->obuf_size = obs;
  }
  break;
  case 101:
    if (b->next_bio == ((void *)0))
      return 0;
  BIO_clear_flags(b, ((1 | 2 | 4) | 8));
  ret = BIO_ctrl(b->next_bio, cmd, num, ptr);
  BIO_copy_next_retry(b);
  break;
  case 11:
    if (b->next_bio == ((void *)0))
      return 0;
  if (ctx->obuf_len <= 0) {
    ret = BIO_ctrl(b->next_bio, cmd, num, ptr);
    BIO_copy_next_retry(b);
    break;
  }
  for (; ; ) {
    BIO_clear_flags(b, ((1 | 2 | 4) | 8));
    if (ctx->obuf_len > 0) {
      r = BIO_write(b->next_bio, ctx->obuf, ctx->obuf_len);
      BIO_copy_next_retry(b);
      if (r <= 0)
        return (long)r;
      if (r < ctx->obuf_len)
        memmove(ctx->obuf, ctx->obuf + r, ctx->obuf_len - r);
      ctx->obuf_len -= r;
    } else {
      ctx->obuf_len = 0;
      break;
    }
  }
  ret = BIO_ctrl(b->next_bio, cmd, num, ptr);
  BIO_copy_next_retry(b);
  break;
  case 12:
    dbio = (BIO *)ptr;
  if (BIO_int_ctrl(dbio, 117, ctx->obuf_size, 1) <= 0)
    ret = 0;
  break;
  case 2:
    if (b->next_bio == ((void *)0))
      return 1;
  ret = BIO_ctrl(b->next_bio, cmd, num, ptr);
  break;
  default:
    if (b->next_bio == ((void *)0))
      return 0;
  ret = BIO_ctrl(b->next_bio, cmd, num, ptr);
  break;
  }
  return ret;
}

c_fn static long linebuffer_callback_ctrl(BIO * b, int cmd, BIO_info_cb * fp) {
  if (b->next_bio == ((void *)0))
    return 0;
  return BIO_callback_ctrl(b->next_bio, cmd, fp);
}

c_fn static int linebuffer_gets(BIO * b, char * buf, int size) {
  int ret = 0;
  if (b->next_bio == ((void *)0))
    return 0;
  ret = BIO_gets(b->next_bio, buf, size);
  BIO_clear_flags(b, ((1 | 2 | 4) | 8));
  BIO_copy_next_retry(b);
  return ret;
}

c_fn static int linebuffer_puts(BIO * b, const char * str) {
  size_t len = strlen(str);
  if (len > 2147483647)
    return -1;
  return linebuffer_write(b, str, (int)len);
}

c_tu_end sourceTU

end OpenSSL.CryptoBio.BfLbuf
