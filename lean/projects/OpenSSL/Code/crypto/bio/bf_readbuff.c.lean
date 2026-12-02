import C99.DSL

set_option maxRecDepth 2000000
set_option maxHeartbeats 0

namespace OpenSSL.CryptoBio.BfReadbuff

open C99

c_tu_begin sourceTU "crypto/bio/bf_readbuff.c"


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

c_pp "void * CRYPTO_zalloc(size_t, const char *, int) __attribute__((malloc));"
c_proto void * CRYPTO_zalloc(size_t num, const char * file, int line);

c_proto void CRYPTO_free(void * ptr, const char * file, int line);

c_proto void * CRYPTO_realloc(void * addr, size_t num, const char * file, int line);

c_pp "extern void * memcpy(void *restrict, const void *restrict, size_t) __attribute__((nothrow, nonnull(1, 2)));"
c_proto extern void * memcpy(void * __dest, const void * __src, size_t __n);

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

c_proto long BIO_ctrl(BIO * bp, int cmd, long larg, void * parg);

c_proto long BIO_callback_ctrl(BIO * b, int cmd, BIO_info_cb * fp);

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

c_proto static int readbuffer_write(BIO * h, const char * buf, int num);

c_proto static int readbuffer_read(BIO * h, char * buf, int size);

c_proto static int readbuffer_puts(BIO * h, const char * str);

c_proto static int readbuffer_gets(BIO * h, char * str, int size);

c_proto static long readbuffer_ctrl(BIO * h, int cmd, long arg1, void * arg2);

c_proto static int readbuffer_new(BIO * h);

c_proto static int readbuffer_free(BIO * data);

c_proto static long readbuffer_callback_ctrl(BIO * h, int cmd, BIO_info_cb * fp);

c_global static const BIO_METHOD methods_readbuffer = {
  (9 | 512), "readbuffer", bwrite_conv, readbuffer_write, bread_conv, readbuffer_read, readbuffer_puts, readbuffer_gets,
  readbuffer_ctrl, readbuffer_new, readbuffer_free, readbuffer_callback_ctrl
};

c_fn const BIO_METHOD * BIO_f_readbuffer(void) {
  return &methods_readbuffer;
}

c_fn static int readbuffer_new(BIO * bi) {
  BIO_F_BUFFER_CTX * ctx = CRYPTO_zalloc((sizeof((*ctx))), "crypto/bio/bf_readbuff.c", 55);
  if (ctx == ((void *)0))
    return 0;
  ctx->ibuf_size = 4096;
  ctx->ibuf = CRYPTO_zalloc(4096, "crypto/bio/bf_readbuff.c", 60);
  if (ctx->ibuf == ((void *)0)) {
    CRYPTO_free(ctx, "crypto/bio/bf_readbuff.c", 62);
    return 0;
  }
  bi->init = 1;
  bi->ptr = (char *)ctx;
  bi->flags = 0;
  return 1;
}

c_fn static int readbuffer_free(BIO * a) {
  BIO_F_BUFFER_CTX * b;
  if (a == ((void *)0))
    return 0;
  b = (BIO_F_BUFFER_CTX *)a->ptr;
  CRYPTO_free(b->ibuf, "crypto/bio/bf_readbuff.c", 79);
  CRYPTO_free(a->ptr, "crypto/bio/bf_readbuff.c", 80);
  a->ptr = ((void *)0);
  a->init = 0;
  a->flags = 0;
  return 1;
}

c_fn static int readbuffer_resize(BIO_F_BUFFER_CTX * ctx, int sz) {
  char * tmp;
  size_t newsize;
  newsize = (size_t)ctx->ibuf_off + (size_t)sz;
  if (newsize > (size_t)(2147483647 - (4096 - 1)))
    return 0;
  newsize += 4096 - 1;
  newsize = 4096 * (newsize / 4096);
  if (newsize > (size_t)ctx->ibuf_size) {
    tmp = CRYPTO_realloc(ctx->ibuf, newsize, "crypto/bio/bf_readbuff.c", 105);
    if (tmp == ((void *)0))
      return 0;
    ctx->ibuf = tmp;
    ctx->ibuf_size = (int)newsize;
  }
  return 1;
}

c_fn static int readbuffer_read(BIO * b, char * out, int outl) {
  int i;
  int num = 0;
  BIO_F_BUFFER_CTX * ctx;
  if (out == ((void *)0) || outl == 0)
    return 0;
  ctx = (BIO_F_BUFFER_CTX *)b->ptr;
  if ((ctx == ((void *)0)) || (b->next_bio == ((void *)0)))
    return 0;
  BIO_clear_flags(b, ((1 | 2 | 4) | 8));
  for (; ; ) {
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
    if (!readbuffer_resize(ctx, outl))
      return 0;
    i = BIO_read(b->next_bio, ctx->ibuf + ctx->ibuf_off, outl);
    if (i <= 0) {
      BIO_copy_next_retry(b);
      if (i < 0)
        return ((num > 0) ? num : i);
      else
        return num;
    }
    ctx->ibuf_len = i;
  }
}

c_fn static int readbuffer_write(BIO * b, const char * in, int inl) {
  return 0;
}

c_fn static int readbuffer_puts(BIO * b, const char * str) {
  return 0;
}

c_fn static long readbuffer_ctrl(BIO * b, int cmd, long num, void * ptr) {
  BIO_F_BUFFER_CTX * ctx;
  long ret = 1;
  long sz;
  ctx = (BIO_F_BUFFER_CTX *)b->ptr;
  switch (cmd) {
  case 2:
    if (ctx->ibuf_len > 0)
      return 0;
  if (b->next_bio == ((void *)0))
    return 1;
  ret = BIO_ctrl(b->next_bio, cmd, num, ptr);
  break;
  case 128:
  case 1:
    sz = ctx->ibuf_off + ctx->ibuf_len;
  if (num < 0 || num > sz)
    return 0;
  ctx->ibuf_off = num;
  ctx->ibuf_len = sz - num;
  break;
  case 133:
  case 3:
    ret = (long)ctx->ibuf_off;
  break;
  case 10:
    ret = (long)ctx->ibuf_len;
  if (ret == 0) {
    if (b->next_bio == ((void *)0))
      return 0;
    ret = BIO_ctrl(b->next_bio, cmd, num, ptr);
  }
  break;
  case 12:
  case 11:
    ret = 1;
  break;
  default:
    ret = 0;
  break;
  }
  return ret;
}

c_fn static long readbuffer_callback_ctrl(BIO * b, int cmd, BIO_info_cb * fp) {
  if (b->next_bio == ((void *)0))
    return 0;
  return BIO_callback_ctrl(b->next_bio, cmd, fp);
}

c_fn static int readbuffer_gets(BIO * b, char * buf, int size) {
  BIO_F_BUFFER_CTX * ctx;
  int num = 0;
  int num_chars;
  int found_newline;
  char * p;
  int i;
  int j;
  if (buf == ((void *)0) || size == 0)
    return 0;
  .-size;
  ctx = (BIO_F_BUFFER_CTX *)b->ptr;
  if (ctx == ((void *)0) || b->next_bio == ((void *)0))
    return 0;
  BIO_clear_flags(b, ((1 | 2 | 4) | 8));
  if (ctx->ibuf_len > 0) {
    p = ctx->ibuf + ctx->ibuf_off;
    found_newline = 0;
    for (num_chars = 0; (num_chars < ctx->ibuf_len) && (num_chars < size); num_chars++) {
      *buf++ = p[num_chars];
      if (p[num_chars] == '\x0a') {
        found_newline = 1;
        num_chars++;
        break;
      }
    }
    num += num_chars;
    size -= num_chars;
    ctx->ibuf_len -= num_chars;
    ctx->ibuf_off += num_chars;
    if (found_newline || size == 0) {
      *buf = '\x00';
      return num;
    }
  }
  if (!readbuffer_resize(ctx, 1 + size))
    return 0;
  p = ctx->ibuf + ctx->ibuf_off;
  for (i = 0; i < size; ++i) {
    j = BIO_read(b->next_bio, p, 1);
    if (j <= 0) {
      BIO_copy_next_retry(b);
      *buf = '\x00';
      return num > 0 ? num : j;
    }
    *buf++ = *p;
    num++;
    ctx->ibuf_off++;
    if (*p == '\x0a')
      break;
    ++p;
  }
  *buf = '\x00';
  return num;
}

c_tu_end sourceTU

end OpenSSL.CryptoBio.BfReadbuff
