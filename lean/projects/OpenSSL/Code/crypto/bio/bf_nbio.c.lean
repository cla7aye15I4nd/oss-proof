import C99.DSL

set_option maxRecDepth 2000000
set_option maxHeartbeats 0

namespace OpenSSL.CryptoBio.BfNbio

open C99

c_tu_begin sourceTU "crypto/bio/bf_nbio.c"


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

c_proto void BIO_set_flags(BIO * b, int flags);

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

c_proto int BIO_puts(BIO * bp, const char * buf);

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

c_proto int RAND_priv_bytes(unsigned char * buf, int num);

c_proto static int nbiof_write(BIO * h, const char * buf, int num);

c_proto static int nbiof_read(BIO * h, char * buf, int size);

c_proto static int nbiof_puts(BIO * h, const char * str);

c_proto static int nbiof_gets(BIO * h, char * str, int size);

c_proto static long nbiof_ctrl(BIO * h, int cmd, long arg1, void * arg2);

c_proto static int nbiof_new(BIO * h);

c_proto static int nbiof_free(BIO * data);

c_proto static long nbiof_callback_ctrl(BIO * h, int cmd, BIO_info_cb * fp);

c_struct nbio_test_st {
  int lrn;
  int lwn;
};

c_typedef struct nbio_test_st NBIO_TEST;

c_global static const BIO_METHOD methods_nbiof = {
  (16 | 512), "non-blocking IO test filter", bwrite_conv, nbiof_write, bread_conv, nbiof_read, nbiof_puts, nbiof_gets,
  nbiof_ctrl, nbiof_new, nbiof_free, nbiof_callback_ctrl
};

c_fn const BIO_METHOD * BIO_f_nbio_test(void) {
  return &methods_nbiof;
}

c_fn static int nbiof_new(BIO * bi) {
  NBIO_TEST * nt;
  if ((nt = CRYPTO_zalloc((sizeof((*nt))), "crypto/bio/bf_nbio.c", 58)) == ((void *)0))
    return 0;
  nt->lrn = -1;
  nt->lwn = -1;
  bi->ptr = (char *)nt;
  bi->init = 1;
  return 1;
}

c_fn static int nbiof_free(BIO * a) {
  if (a == ((void *)0))
    return 0;
  CRYPTO_free(a->ptr, "crypto/bio/bf_nbio.c", 71);
  a->ptr = ((void *)0);
  a->init = 0;
  a->flags = 0;
  return 1;
}

c_fn static int nbiof_read(BIO * b, char * out, int outl) {
  int ret = 0;
  int num;
  unsigned char n;
  if (out == ((void *)0))
    return 0;
  if (b->next_bio == ((void *)0))
    return 0;
  BIO_clear_flags(b, ((1 | 2 | 4) | 8));
  if (RAND_priv_bytes(&n, 1) <= 0)
    return -1;
  num = (n & 7);
  if (outl > num)
    outl = num;
  if (num == 0) {
    ret = -1;
    BIO_set_flags(b, (1 | 8));
  } else {
    ret = BIO_read(b->next_bio, out, outl);
    if (ret < 0)
      BIO_copy_next_retry(b);
  }
  return ret;
}

c_fn static int nbiof_write(BIO * b, const char * in, int inl) {
  NBIO_TEST * nt;
  int ret = 0;
  int num;
  unsigned char n;
  if ((in == ((void *)0)) || (inl <= 0))
    return 0;
  if (b->next_bio == ((void *)0))
    return 0;
  nt = (NBIO_TEST *)b->ptr;
  BIO_clear_flags(b, ((1 | 2 | 4) | 8));
  if (nt->lwn > 0) {
    num = nt->lwn;
    nt->lwn = 0;
  } else {
    if (RAND_priv_bytes(&n, 1) <= 0)
      return -1;
    num = (n & 7);
  }
  if (inl > num)
    inl = num;
  if (num == 0) {
    ret = -1;
    BIO_set_flags(b, (2 | 8));
  } else {
    ret = BIO_write(b->next_bio, in, inl);
    if (ret < 0) {
      BIO_copy_next_retry(b);
      nt->lwn = inl;
    }
  }
  return ret;
}

c_fn static long nbiof_ctrl(BIO * b, int cmd, long num, void * ptr) {
  long ret;
  if (b->next_bio == ((void *)0))
    return cmd == 2;
  switch (cmd) {
  case 11:
  case 101:
    BIO_clear_flags(b, ((1 | 2 | 4) | 8));
  ret = BIO_ctrl(b->next_bio, cmd, num, ptr);
  BIO_copy_next_retry(b);
  break;
  case 12:
    ret = 0L;
  break;
  default:
    ret = BIO_ctrl(b->next_bio, cmd, num, ptr);
  break;
  }
  return ret;
}

c_fn static long nbiof_callback_ctrl(BIO * b, int cmd, BIO_info_cb * fp) {
  if (b->next_bio == ((void *)0))
    return 0;
  return BIO_callback_ctrl(b->next_bio, cmd, fp);
}

c_fn static int nbiof_gets(BIO * bp, char * buf, int size) {
  int ret = 0;
  if (bp->next_bio == ((void *)0))
    return 0;
  ret = BIO_gets(bp->next_bio, buf, size);
  BIO_clear_flags(bp, ((1 | 2 | 4) | 8));
  BIO_copy_next_retry(bp);
  return ret;
}

c_fn static int nbiof_puts(BIO * bp, const char * str) {
  int ret = 0;
  if (bp->next_bio == ((void *)0))
    return 0;
  ret = BIO_puts(bp->next_bio, str);
  BIO_clear_flags(bp, ((1 | 2 | 4) | 8));
  BIO_copy_next_retry(bp);
  return ret;
}

c_tu_end sourceTU

end OpenSSL.CryptoBio.BfNbio
