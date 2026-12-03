import C99.DSL

set_option maxRecDepth 2000000
set_option maxHeartbeats 0

namespace OpenSSL.CryptoBio.BfBuff

open C99

c_tu_begin sourceTU "crypto/bio/bf_buff.c"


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

c_pp "void * CRYPTO_zalloc(size_t, const char *, int) __attribute__((malloc));"
c_proto void * CRYPTO_zalloc(size_t num, const char * file, int line);

c_proto void CRYPTO_free(void * ptr, const char * file, int line);

c_pp "extern void * memcpy(void *restrict, const void *restrict, size_t) __attribute__((nothrow, nonnull(1, 2)));"
c_proto extern void * memcpy(void * __dest, const void * __src, size_t __n);

c_pp "extern void * memset(void *, int, size_t) __attribute__((nothrow, nonnull(1)));"
c_proto extern void * memset(void * __s, int __c, size_t __n);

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

c_proto int BIO_write(BIO * b, const void * data, int dlen);

c_proto int BIO_sendmmsg(BIO * b, BIO_MSG * msg, size_t stride, size_t num_msg, uint64_t flags, size_t * msgs_processed);

c_proto long BIO_ctrl(BIO * bp, int cmd, long larg, void * parg);

c_proto long BIO_callback_ctrl(BIO * b, int cmd, BIO_info_cb * fp);

c_proto long BIO_int_ctrl(BIO * bp, int cmd, long larg, int iarg);

c_proto BIO_ADDR * BIO_ADDR_new(void);

c_proto int BIO_ADDR_copy(BIO_ADDR * dst, const BIO_ADDR * src);

c_proto void BIO_ADDR_free(BIO_ADDR * arg0);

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

c_struct bio_f_buffer_ctx_struct {
  int ibuf_size;
  int obuf_size;
  char * ibuf;
  int ibuf_len;
  int ibuf_off;
  char * obuf;
  int obuf_len;
  int obuf_off;
  BIO_ADDR * peer;
};

c_typedef struct bio_f_buffer_ctx_struct BIO_F_BUFFER_CTX;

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

c_proto static int buffer_write(BIO * h, const char * buf, int num);

c_proto static int buffer_read(BIO * h, char * buf, int size);

c_proto static int buffer_puts(BIO * h, const char * str);

c_proto static int buffer_gets(BIO * h, char * str, int size);

c_proto static long buffer_ctrl(BIO * h, int cmd, long arg1, void * arg2);

c_proto static int buffer_new(BIO * h);

c_proto static int buffer_free(BIO * data);

c_proto static long buffer_callback_ctrl(BIO * h, int cmd, BIO_info_cb * fp);

c_proto static int buffer_sendmmsg(BIO * b, BIO_MSG * msg, size_t stride, size_t num_msg, uint64_t flags, size_t * msgs_processed);

c_proto static int buffer_send_next(BIO * b, BIO_F_BUFFER_CTX * ctx, const char * data, int len);

c_global static const BIO_METHOD methods_buffer = {
  (9 | 512), "buffer", bwrite_conv, buffer_write, bread_conv, buffer_read, buffer_puts, buffer_gets,
  buffer_ctrl, buffer_new, buffer_free, buffer_callback_ctrl, buffer_sendmmsg
};

c_fn const BIO_METHOD * BIO_f_buffer(void) {
  return &methods_buffer;
}

c_fn static int buffer_new(BIO * bi) {
  BIO_F_BUFFER_CTX * ctx = CRYPTO_zalloc((sizeof((*ctx))), "crypto/bio/bf_buff.c", 54);
  if (ctx == ((void *)0))
    return 0;
  ctx->ibuf_size = 4096;
  ctx->ibuf = CRYPTO_malloc(4096, "crypto/bio/bf_buff.c", 59);
  if (ctx->ibuf == ((void *)0)) {
    CRYPTO_free(ctx, "crypto/bio/bf_buff.c", 61);
    return 0;
  }
  ctx->obuf_size = 4096;
  ctx->obuf = CRYPTO_malloc(4096, "crypto/bio/bf_buff.c", 65);
  if (ctx->obuf == ((void *)0)) {
    CRYPTO_free(ctx->ibuf, "crypto/bio/bf_buff.c", 67);
    CRYPTO_free(ctx, "crypto/bio/bf_buff.c", 68);
    return 0;
  }
  bi->init = 1;
  bi->ptr = (char *)ctx;
  bi->flags = 0;
  return 1;
}

c_fn static int buffer_free(BIO * a) {
  BIO_F_BUFFER_CTX * b;
  if (a == ((void *)0))
    return 0;
  b = (BIO_F_BUFFER_CTX *)a->ptr;
  CRYPTO_free(b->ibuf, "crypto/bio/bf_buff.c", 85);
  CRYPTO_free(b->obuf, "crypto/bio/bf_buff.c", 86);
  BIO_ADDR_free(b->peer);
  CRYPTO_free(a->ptr, "crypto/bio/bf_buff.c", 90);
  a->ptr = ((void *)0);
  a->init = 0;
  a->flags = 0;
  return 1;
}

c_fn static int buffer_read(BIO * b, char * out, int outl) {
  int i;
  int num = 0;
  BIO_F_BUFFER_CTX * ctx;
  if (out == ((void *)0))
    return 0;
  ctx = (BIO_F_BUFFER_CTX *)b->ptr;
  if ((ctx == ((void *)0)) || (b->next_bio == ((void *)0)))
    return 0;
  num = 0;
  BIO_clear_flags(b, ((1 | 2 | 4) | 8));
  start:
  i = ctx->ibuf_len;
  if (i != 0) {
    if (i > outl)
      i = outl;
    memcpy(out, &(ctx->ibuf[ctx->ibuf_off]), i);
    ctx->ibuf_off += i;
    ctx->ibuf_len -= i;
    num += i;
    if (outl == i)
      return num;
    outl -= i;
    out += i;
  }
  if (outl > ctx->ibuf_size) {
    for (; ; ) {
      i = BIO_read(b->next_bio, out, outl);
      if (i <= 0) {
        BIO_copy_next_retry(b);
        if (i < 0)
          return ((num > 0) ? num : i);
        if (i == 0)
          return num;
      }
      num += i;
      if (outl == i)
        return num;
      out += i;
      outl -= i;
    }
  }
  i = BIO_read(b->next_bio, ctx->ibuf, ctx->ibuf_size);
  if (i <= 0) {
    BIO_copy_next_retry(b);
    if (i < 0)
      return ((num > 0) ? num : i);
    if (i == 0)
      return num;
  }
  ctx->ibuf_off = 0;
  ctx->ibuf_len = i;
  goto start;
}

c_fn static int buffer_write(BIO * b, const char * in, int inl) {
  int i;
  int num = 0;
  BIO_F_BUFFER_CTX * ctx;
  if ((in == ((void *)0)) || (inl <= 0))
    return 0;
  ctx = (BIO_F_BUFFER_CTX *)b->ptr;
  if ((ctx == ((void *)0)) || (b->next_bio == ((void *)0)))
    return 0;
  BIO_clear_flags(b, ((1 | 2 | 4) | 8));
  start:
  i = ctx->obuf_size - (ctx->obuf_len + ctx->obuf_off);
  if (i >= inl) {
    memcpy(&(ctx->obuf[ctx->obuf_off + ctx->obuf_len]), in, inl);
    ctx->obuf_len += inl;
    return (num + inl);
  }
  if (ctx->obuf_len != 0) {
    if (i > 0) {
      memcpy(&(ctx->obuf[ctx->obuf_off + ctx->obuf_len]), in, i);
      in += i;
      inl -= i;
      num += i;
      ctx->obuf_len += i;
    }
    for (; ; ) {
      i = buffer_send_next(b, ctx, &(ctx->obuf[ctx->obuf_off]), ctx->obuf_len);
      if (i <= 0) {
        BIO_copy_next_retry(b);
        if (i < 0)
          return ((num > 0) ? num : i);
        if (i == 0)
          return num;
      }
      ctx->obuf_off += i;
      ctx->obuf_len -= i;
      if (ctx->obuf_len == 0)
        break;
    }
  }
  ctx->obuf_off = 0;
  while (inl >= ctx->obuf_size) {
    i = buffer_send_next(b, ctx, in, inl);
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
    if (inl == 0)
      return num;
  }
  goto start;
}

c_fn static long buffer_ctrl(BIO * b, int cmd, long num, void * ptr) {
  BIO * dbio;
  BIO_F_BUFFER_CTX * ctx;
  long ret = 1;
  char * p1;
  char * p2;
  int r;
  int i;
  int * ip;
  int ibs;
  int obs;
  ctx = (BIO_F_BUFFER_CTX *)b->ptr;
  switch (cmd) {
  case 1:
    ctx->ibuf_off = 0;
  ctx->ibuf_len = 0;
  ctx->obuf_off = 0;
  ctx->obuf_len = 0;
  BIO_ADDR_free(ctx->peer);
  ctx->peer = ((void *)0);
  if (b->next_bio == ((void *)0))
    return 0;
  ret = BIO_ctrl(b->next_bio, cmd, num, ptr);
  break;
  case 2:
    if (ctx->ibuf_len > 0)
      return 0;
  if (b->next_bio == ((void *)0))
    return 1;
  ret = BIO_ctrl(b->next_bio, cmd, num, ptr);
  break;
  case 3:
    ret = (long)ctx->obuf_len;
  break;
  case 116:
    ret = 0;
  p1 = ctx->ibuf;
  for (i = 0; i < ctx->ibuf_len; i++) {
    if (p1[ctx->ibuf_off + i] == '\x0a')
      ret++;
  }
  break;
  case 13:
    ret = (long)ctx->obuf_len;
  if (ret == 0) {
    if (b->next_bio == ((void *)0))
      return 0;
    ret = BIO_ctrl(b->next_bio, cmd, num, ptr);
  }
  break;
  case 10:
    ret = (long)ctx->ibuf_len;
  if (ret == 0) {
    if (b->next_bio == ((void *)0))
      return 0;
    ret = BIO_ctrl(b->next_bio, cmd, num, ptr);
  }
  break;
  case 122:
    if (num < 0 || num > 2147483647 || (num > 0 && ptr == ((void *)0)))
      return 0;
  if (num > ctx->ibuf_size) {
    p1 = CRYPTO_malloc((size_t)num, "crypto/bio/bf_buff.c", 312);
    if (p1 == ((void *)0))
      return 0;
    CRYPTO_free(ctx->ibuf, "crypto/bio/bf_buff.c", 315);
    ctx->ibuf = p1;
    ctx->ibuf_size = (int)num;
  }
  ctx->ibuf_off = 0;
  ctx->ibuf_len = (int)num;
  if (num > 0)
    memcpy(ctx->ibuf, ptr, (size_t)num);
  ret = 1;
  break;
  case 117:
    if (num <= 0 || num > 2147483647)
      return 0;
  if (ptr != ((void *)0)) {
    ip = (int *)ptr;
    if (*ip == 0) {
      ibs = (int)num;
      obs = ctx->obuf_size;
    } else {
      ibs = ctx->ibuf_size;
      obs = (int)num;
    }
  } else {
    ibs = (int)num;
    obs = (int)num;
  }
  p1 = ctx->ibuf;
  p2 = ctx->obuf;
  if ((ibs > 4096) && (ibs != ctx->ibuf_size)) {
    p1 = CRYPTO_malloc((size_t)num, "crypto/bio/bf_buff.c", 345);
    if (p1 == ((void *)0))
      return 0;
  }
  if ((obs > 4096) && (obs != ctx->obuf_size)) {
    p2 = CRYPTO_malloc((size_t)num, "crypto/bio/bf_buff.c", 350);
    if (p2 == ((void *)0)) {
      if (p1 != ctx->ibuf)
        CRYPTO_free(p1, "crypto/bio/bf_buff.c", 353);
      return 0;
    }
  }
  if (ctx->ibuf != p1) {
    CRYPTO_free(ctx->ibuf, "crypto/bio/bf_buff.c", 358);
    ctx->ibuf = p1;
    ctx->ibuf_off = 0;
    ctx->ibuf_len = 0;
    ctx->ibuf_size = ibs;
  }
  if (ctx->obuf != p2) {
    CRYPTO_free(ctx->obuf, "crypto/bio/bf_buff.c", 365);
    ctx->obuf = p2;
    ctx->obuf_off = 0;
    ctx->obuf_len = 0;
    ctx->obuf_size = obs;
    BIO_ADDR_free(ctx->peer);
    ctx->peer = ((void *)0);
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
      r = buffer_send_next(b, ctx, &(ctx->obuf[ctx->obuf_off]), ctx->obuf_len);
      BIO_copy_next_retry(b);
      if (r <= 0)
        return (long)r;
      ctx->obuf_off += r;
      ctx->obuf_len -= r;
    } else {
      ctx->obuf_len = 0;
      ctx->obuf_off = 0;
      break;
    }
  }
  ret = BIO_ctrl(b->next_bio, cmd, num, ptr);
  BIO_copy_next_retry(b);
  BIO_ADDR_free(ctx->peer);
  ctx->peer = ((void *)0);
  break;
  case 12:
    dbio = (BIO *)ptr;
  if (BIO_int_ctrl(dbio, 117, ctx->ibuf_size, 0) <= 0 || BIO_int_ctrl(dbio, 117, ctx->obuf_size, 1) <= 0)
    ret = 0;
  break;
  case 29:
    if (num < 0 || (num > 0 && ptr == ((void *)0)))
      return 0;
  {
    char fake_buf[1];
    (void)buffer_read(b, fake_buf, 0);
  }
  if (num > ctx->ibuf_len)
    num = ctx->ibuf_len;
  if (num > 0)
    memcpy(ptr, &(ctx->ibuf[ctx->ibuf_off]), (size_t)num);
  ret = num;
  break;
  default:
    if (b->next_bio == ((void *)0))
      return 0;
  ret = BIO_ctrl(b->next_bio, cmd, num, ptr);
  break;
  }
  return ret;
}

c_fn static long buffer_callback_ctrl(BIO * b, int cmd, BIO_info_cb * fp) {
  if (b->next_bio == ((void *)0))
    return 0;
  return BIO_callback_ctrl(b->next_bio, cmd, fp);
}

c_fn static int buffer_gets(BIO * b, char * buf, int size) {
  BIO_F_BUFFER_CTX * ctx;
  int num = 0;
  int i;
  int flag;
  char * p;
  if (buf == ((void *)0) || size <= 0)
    return 0;
  ctx = (BIO_F_BUFFER_CTX *)b->ptr;
  size.-;
  BIO_clear_flags(b, ((1 | 2 | 4) | 8));
  for (; ; ) {
    if (ctx->ibuf_len > 0) {
      p = &(ctx->ibuf[ctx->ibuf_off]);
      flag = 0;
      for (i = 0; (i < ctx->ibuf_len) && (i < size); i++) {
        *(buf++) = p[i];
        if (p[i] == '\x0a') {
          flag = 1;
          i++;
          break;
        }
      }
      num += i;
      size -= i;
      ctx->ibuf_len -= i;
      ctx->ibuf_off += i;
      if (flag || size == 0) {
        *buf = '\x00';
        return num;
      }
    } else {
      i = BIO_read(b->next_bio, ctx->ibuf, ctx->ibuf_size);
      if (i <= 0) {
        BIO_copy_next_retry(b);
        *buf = '\x00';
        if (i < 0)
          return ((num > 0) ? num : i);
        if (i == 0)
          return num;
      }
      ctx->ibuf_len = i;
      ctx->ibuf_off = 0;
    }
  }
}

c_fn static int buffer_puts(BIO * b, const char * str) {
  size_t len = strlen(str);
  if (len > 2147483647)
    return -1;
  return buffer_write(b, str, (int)len);
}

c_fn static int buffer_send_next(BIO * b, BIO_F_BUFFER_CTX * ctx, const char * data, int len) {
  if (ctx->peer != ((void *)0)) {
    BIO_MSG msg;
    size_t processed = 0;
    memset(&msg, 0, (sizeof((msg))));
    msg.data = (void *)data;
    msg.data_len = (size_t)len;
    msg.peer = ctx->peer;
    if (!BIO_sendmmsg(b->next_bio, &msg, (sizeof((msg))), 1, 0, &processed) || processed != 1)
      return -1;
    return len;
  }
  return BIO_write(b->next_bio, data, len);
}

c_fn static int buffer_sendmmsg(BIO * b, BIO_MSG * msg, size_t stride, size_t num_msg, uint64_t flags, size_t * msgs_processed) {
  BIO_F_BUFFER_CTX * ctx;
  size_t i;
  *msgs_processed = 0;
  if (b == ((void *)0) || b->next_bio == ((void *)0))
    return 0;
  ctx = (BIO_F_BUFFER_CTX *)b->ptr;
  if (ctx == ((void *)0) || msg == ((void *)0) || num_msg == 0)
    return 0;
  if (ctx->peer == ((void *)0)) {
    if (msg->peer == ((void *)0))
      return 0;
    ctx->peer = BIO_ADDR_new();
    if (ctx->peer == ((void *)0))
      return 0;
    if (!BIO_ADDR_copy(ctx->peer, msg->peer)) {
      BIO_ADDR_free(ctx->peer);
      ctx->peer = ((void *)0);
      return 0;
    }
  }
  for (i = 0; i < num_msg; i++) {
    BIO_MSG * m = (BIO_MSG *)((char *)msg + i * stride);
    int ret;
    if (m->data_len > 2147483647)
      break;
    ret = buffer_write(b, m->data, (int)m->data_len);
    if (ret <= 0)
      break;
    ++(*msgs_processed);
  }
  return (*msgs_processed > 0) ? 1 : 0;
}

c_tu_end sourceTU

end OpenSSL.CryptoBio.BfBuff
