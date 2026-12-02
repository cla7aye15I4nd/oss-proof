import C99.DSL

set_option maxRecDepth 2000000
set_option maxHeartbeats 0

namespace OpenSSL.CryptoBio.BfPrefix

open C99

c_tu_begin sourceTU "crypto/bio/bf_prefix.c"


c_typedef unsigned long size_t;

c_typedef unsigned char __uint8_t;

c_typedef unsigned short __uint16_t;

c_typedef unsigned int __uint32_t;

c_typedef unsigned long __uint64_t;

c_pp "extern unsigned long strlen(const char *) __attribute__((nothrow, pure, nonnull(1)));"
c_proto extern unsigned long strlen(const char * __s);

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

c_proto char * CRYPTO_strdup(const char * str, const char * file, int line);

c_proto void CRYPTO_free(void * ptr, const char * file, int line);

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

c_proto void BIO_set_data(BIO * a, void * ptr);

c_proto void * BIO_get_data(BIO * a);

c_proto void BIO_set_init(BIO * a, int init);

c_proto int BIO_read_ex(BIO * b, void * data, size_t dlen, size_t * readbytes);

c_proto int BIO_gets(BIO * bp, char * buf, int size);

c_proto int BIO_write(BIO * b, const void * data, int dlen);

c_proto int BIO_write_ex(BIO * b, const void * data, size_t dlen, size_t * written);

c_proto long BIO_ctrl(BIO * bp, int cmd, long larg, void * parg);

c_proto long BIO_callback_ctrl(BIO * b, int cmd, BIO_info_cb * fp);

c_proto BIO * BIO_next(BIO * b);

c_proto int BIO_printf(BIO * bio, const char * format, ...);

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

c_proto static int prefix_write(BIO * b, const char * out, size_t outl, size_t * numwritten);

c_proto static int prefix_read(BIO * b, char * buf, size_t size, size_t * numread);

c_proto static int prefix_puts(BIO * b, const char * str);

c_proto static int prefix_gets(BIO * b, char * str, int size);

c_proto static long prefix_ctrl(BIO * b, int cmd, long arg1, void * arg2);

c_proto static int prefix_create(BIO * b);

c_proto static int prefix_destroy(BIO * b);

c_proto static long prefix_callback_ctrl(BIO * b, int cmd, BIO_info_cb * fp);

c_global static const BIO_METHOD prefix_meth = {
  (9 | 512), "prefix", prefix_write, ((void *)0), prefix_read, ((void *)0), prefix_puts, prefix_gets,
  prefix_ctrl, prefix_create, prefix_destroy, prefix_callback_ctrl
};

c_fn const BIO_METHOD * BIO_f_prefix(void) {
  return &prefix_meth;
}

c_struct prefix_ctx_st {
  char * prefix;
  unsigned int indent;
  int linestart;
};

c_typedef struct prefix_ctx_st PREFIX_CTX;

c_fn static int prefix_create(BIO * b) {
  PREFIX_CTX * ctx = CRYPTO_zalloc((sizeof((*ctx))), "crypto/bio/bf_prefix.c", 54);
  if (ctx == ((void *)0))
    return 0;
  ctx->prefix = ((void *)0);
  ctx->indent = 0;
  ctx->linestart = 1;
  BIO_set_data(b, ctx);
  BIO_set_init(b, 1);
  return 1;
}

c_fn static int prefix_destroy(BIO * b) {
  PREFIX_CTX * ctx = BIO_get_data(b);
  CRYPTO_free(ctx->prefix, "crypto/bio/bf_prefix.c", 71);
  CRYPTO_free(ctx, "crypto/bio/bf_prefix.c", 72);
  return 1;
}

c_fn static int prefix_read(BIO * b, char * in, size_t size, size_t * numread) {
  return BIO_read_ex(BIO_next(b), in, size, numread);
}

c_fn static int prefix_write(BIO * b, const char * out, size_t outl, size_t * numwritten) {
  PREFIX_CTX * ctx = BIO_get_data(b);
  if (ctx == ((void *)0))
    return 0;
  if ((ctx->prefix == ((void *)0) || *ctx->prefix == '\x00') && ctx->indent == 0) {
    if (outl > 0)
      ctx->linestart = (out[outl - 1] == '\x0a');
    return BIO_write_ex(BIO_next(b), out, outl, numwritten);
  }
  *numwritten = 0;
  while (outl > 0) {
    size_t i;
    char c;
    if (ctx->linestart) {
      size_t dontcare;
      if (ctx->prefix != ((void *)0) && !BIO_write_ex(BIO_next(b), ctx->prefix, strlen(ctx->prefix), &dontcare))
        return 0;
      BIO_printf(BIO_next(b), "%*s", ctx->indent, "");
      ctx->linestart = 0;
    }
    for (i = 0, c = '\x00'; i < outl && (c = out[i]) != '\x0a'; i++)
      continue;
    if (c == '\x0a')
      i++;
    while (i > 0) {
      size_t num = 0;
      if (!BIO_write_ex(BIO_next(b), out, i, &num))
        return 0;
      out += num;
      outl -= num;
      *numwritten += num;
      i -= num;
    }
    if (c == '\x0a')
      ctx->linestart = 1;
  }
  return 1;
}

c_fn static long prefix_ctrl(BIO * b, int cmd, long num, void * ptr) {
  long ret = 0;
  PREFIX_CTX * ctx;
  if (b == ((void *)0) || (ctx = BIO_get_data(b)) == ((void *)0))
    return -1;
  switch (cmd) {
  case 79:
    CRYPTO_free(ctx->prefix, "crypto/bio/bf_prefix.c", 161);
  if (ptr == ((void *)0)) {
    ctx->prefix = ((void *)0);
    ret = 1;
  } else {
    ctx->prefix = CRYPTO_strdup((const char *)ptr, "crypto/bio/bf_prefix.c", 166);
    ret = ctx->prefix != ((void *)0);
  }
  break;
  case 80:
    if (num >= 0) {
      ctx->indent = (unsigned int)num;
      ret = 1;
    }
  break;
  case 81:
    ret = (long)ctx->indent;
  break;
  default:
    switch (cmd) {
    case 128:
    case 1:
      ctx->linestart = 1;
    break;
    }
  if (BIO_next(b) != ((void *)0))
    ret = BIO_ctrl(BIO_next(b), cmd, num, ptr);
  break;
  }
  return ret;
}

c_fn static long prefix_callback_ctrl(BIO * b, int cmd, BIO_info_cb * fp) {
  return BIO_callback_ctrl(BIO_next(b), cmd, fp);
}

c_fn static int prefix_gets(BIO * b, char * buf, int size) {
  return BIO_gets(BIO_next(b), buf, size);
}

c_fn static int prefix_puts(BIO * b, const char * str) {
  size_t len = strlen(str);
  if (len > 2147483647)
    return -1;
  return BIO_write(b, str, (int)len);
}

c_tu_end sourceTU

end OpenSSL.CryptoBio.BfPrefix
