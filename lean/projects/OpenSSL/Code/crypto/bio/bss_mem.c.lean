import C99.DSL

set_option maxRecDepth 2000000
set_option maxHeartbeats 0

namespace OpenSSL.CryptoBio.BssMem

open C99

c_tu_begin sourceTU "crypto/bio/bss_mem.c"


c_typedef unsigned long size_t;

c_typedef unsigned char __uint8_t;

c_typedef unsigned short __uint16_t;

c_typedef unsigned int __uint32_t;

c_typedef unsigned long __uint64_t;

c_typedef long __ssize_t;

c_typedef __ssize_t ssize_t;

c_typedef __uint8_t uint8_t;

c_typedef __uint16_t uint16_t;

c_typedef __uint32_t uint32_t;

c_typedef __uint64_t uint64_t;

c_typedef ssize_t ossl_ssize_t;

c_fwd struct bio_st;

c_typedef struct bio_st BIO;

c_fwd struct buf_mem_st;

c_typedef struct buf_mem_st BUF_MEM;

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

c_pp "extern void * memcpy(void *restrict, const void *restrict, size_t) __attribute__((nothrow, nonnull(1, 2)));"
c_proto extern void * memcpy(void * __dest, const void * __src, size_t __n);

c_pp "extern void * memmove(void *, const void *, size_t) __attribute__((nothrow, nonnull(1, 2)));"
c_proto extern void * memmove(void * __dest, const void * __src, size_t __n);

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

c_struct buf_mem_st {
  size_t length;
  char * data;
  size_t max;
  unsigned long flags;
};

c_proto BUF_MEM * BUF_MEM_new_ex(unsigned long flags);

c_proto void BUF_MEM_free(BUF_MEM * a);

c_proto size_t BUF_MEM_grow_clean(BUF_MEM * str, size_t len);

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

c_proto BIO * BIO_new(const BIO_METHOD * type);

c_proto const BIO_METHOD * BIO_s_mem(void);

c_proto void ERR_new(void);

c_proto void ERR_set_debug(const char * file, int line, const char * func);

c_proto void ERR_set_error(int lib, int reason, const char * fmt, ...);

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

c_proto static int mem_write(BIO * h, const char * buf, int num);

c_proto static int mem_read(BIO * h, char * buf, int size);

c_proto static int mem_puts(BIO * h, const char * str);

c_proto static int mem_gets(BIO * h, char * str, int size);

c_proto static long mem_ctrl(BIO * h, int cmd, long arg1, void * arg2);

c_proto static int mem_new(BIO * h);

c_proto static int secmem_new(BIO * h);

c_proto static int mem_free(BIO * data);

c_proto static int mem_buf_free(BIO * data);

c_proto static int mem_buf_sync(BIO * h);

c_global static const BIO_METHOD mem_method = {
  (1 | 1024), "memory buffer", bwrite_conv, mem_write, bread_conv, mem_read, mem_puts, mem_gets,
  mem_ctrl, mem_new, mem_free, ((void *)0)
};

c_global static const BIO_METHOD secmem_method = {
  (1 | 1024), "secure memory buffer", bwrite_conv, mem_write, bread_conv, mem_read, mem_puts, mem_gets,
  mem_ctrl, secmem_new, mem_free, ((void *)0)
};

c_struct bio_buf_mem_st {
  struct buf_mem_st * buf;
  struct buf_mem_st * readp;
};

c_typedef struct bio_buf_mem_st BIO_BUF_MEM;

c_fn const BIO_METHOD * BIO_s_mem(void) {
  return &mem_method;
}

c_fn const BIO_METHOD * BIO_s_secmem(void) {
  return &secmem_method;
}

c_fn BIO * BIO_new_mem_buf(const void * buf, int len) {
  BIO * ret;
  BUF_MEM * b;
  BIO_BUF_MEM * bb;
  size_t sz;
  if (buf == ((void *)0)) {
    (ERR_new(), ERR_set_debug("crypto/bio/bss_mem.c", 90, __func__), ERR_set_error)((32), ((258 | ((1 << 18L) | (2 << 18L)))), ((void *)0));
    return ((void *)0);
  }
  sz = (len < 0) ? strlen(buf) : (size_t)len;
  if ((ret = BIO_new(BIO_s_mem())) == ((void *)0))
    return ((void *)0);
  bb = (BIO_BUF_MEM *)ret->ptr;
  b = bb->buf;
  b->data = (void *)buf;
  b->length = sz;
  b->max = sz;
  *bb->readp = *bb->buf;
  ret->flags |= 512;
  ret->num = 0;
  return ret;
}

c_fn static int mem_init(BIO * bi, unsigned long flags) {
  BIO_BUF_MEM * bb = CRYPTO_zalloc((sizeof((*bb))), "crypto/bio/bss_mem.c", 111);
  if (bb == ((void *)0))
    return 0;
  if ((bb->buf = BUF_MEM_new_ex(flags)) == ((void *)0)) {
    CRYPTO_free(bb, "crypto/bio/bss_mem.c", 116);
    return 0;
  }
  if ((bb->readp = CRYPTO_zalloc((sizeof((*bb->readp))), "crypto/bio/bss_mem.c", 119)) == ((void *)0)) {
    BUF_MEM_free(bb->buf);
    CRYPTO_free(bb, "crypto/bio/bss_mem.c", 121);
    return 0;
  }
  *bb->readp = *bb->buf;
  bi->shutdown = 1;
  bi->init = 1;
  bi->num = -1;
  bi->flags |= 4096;
  bi->ptr = (char *)bb;
  return 1;
}

c_fn static int mem_new(BIO * bi) {
  return mem_init(bi, 0L);
}

c_fn static int secmem_new(BIO * bi) {
  return mem_init(bi, 1);
}

c_fn static int mem_free(BIO * a) {
  BIO_BUF_MEM * bb;
  if (a == ((void *)0))
    return 0;
  bb = (BIO_BUF_MEM *)a->ptr;
  if (!mem_buf_free(a))
    return 0;
  CRYPTO_free(bb->readp, "crypto/bio/bss_mem.c", 153);
  CRYPTO_free(bb, "crypto/bio/bss_mem.c", 154);
  return 1;
}

c_fn static int mem_buf_free(BIO * a) {
  if (a == ((void *)0))
    return 0;
  if (a->shutdown && a->init && a->ptr != ((void *)0)) {
    BIO_BUF_MEM * bb = (BIO_BUF_MEM *)a->ptr;
    BUF_MEM * b = bb->buf;
    if (a->flags & 512)
      b->data = ((void *)0);
    BUF_MEM_free(b);
  }
  return 1;
}

c_fn static int mem_buf_sync(BIO * b) {
  if (b != ((void *)0) && b->init != 0 && b->ptr != ((void *)0)) {
    BIO_BUF_MEM * bbm = (BIO_BUF_MEM *)b->ptr;
    if (bbm->readp->data != bbm->buf->data) {
      memmove(bbm->buf->data, bbm->readp->data, bbm->readp->length);
      bbm->buf->length = bbm->readp->length;
      bbm->readp->data = bbm->buf->data;
    }
  }
  return 0;
}

c_fn static int mem_read(BIO * b, char * out, int outl) {
  int ret = -1;
  BIO_BUF_MEM * bbm = (BIO_BUF_MEM *)b->ptr;
  BUF_MEM * bm = bbm->readp;
  if (b->flags & 512)
    bm = bbm->buf;
  BIO_clear_flags(b, ((1 | 2 | 4) | 8));
  ret = (outl >= 0 && (size_t)outl > bm->length) ? (int)bm->length : outl;
  if ((out != ((void *)0)) && (ret > 0)) {
    memcpy(out, bm->data, ret);
    bm->length -= ret;
    bm->max -= ret;
    bm->data += ret;
  } else
    if (bm->length == 0) {
      ret = b->num;
      if (ret != 0)
        BIO_set_flags(b, (1 | 8));
    }
  return ret;
}

c_fn static int mem_write(BIO * b, const char * in, int inl) {
  int ret = -1;
  size_t blen;
  BIO_BUF_MEM * bbm = (BIO_BUF_MEM *)b->ptr;
  if (b->flags & 512) {
    (ERR_new(), ERR_set_debug("crypto/bio/bss_mem.c", 222, __func__), ERR_set_error)((32), (126), ((void *)0));
    goto end;
  }
  BIO_clear_flags(b, ((1 | 2 | 4) | 8));
  if (inl <= 0)
    return 0;
  if (in == ((void *)0)) {
    (ERR_new(), ERR_set_debug("crypto/bio/bss_mem.c", 229, __func__), ERR_set_error)((32), ((258 | ((1 << 18L) | (2 << 18L)))), ((void *)0));
    goto end;
  }
  blen = bbm->readp->length;
  mem_buf_sync(b);
  if (BUF_MEM_grow_clean(bbm->buf, blen + inl) == 0)
    goto end;
  memcpy(bbm->buf->data + blen, in, inl);
  *bbm->readp = *bbm->buf;
  ret = inl;
  end:
  return ret;
}

c_fn static long mem_ctrl(BIO * b, int cmd, long num, void * ptr) {
  long ret = 1;
  char * * pptr;
  BIO_BUF_MEM * bbm = (BIO_BUF_MEM *)b->ptr;
  BUF_MEM * bm;
  BUF_MEM * bo;
  ossl_ssize_t off;
  ossl_ssize_t remain;
  if (b->flags & 512) {
    bm = bbm->buf;
    bo = bbm->readp;
  } else {
    bm = bbm->readp;
    bo = bbm->buf;
  }
  off = (bm->data == bo->data) ? 0 : bm->data - bo->data;
  remain = bm->length;
  switch (cmd) {
  case 1:
    bm = bbm->buf;
  if (bm->data != ((void *)0)) {
    if (!(b->flags & 512)) {
      if (!(b->flags & 1024)) {
        memset(bm->data, 0, bm->max);
        bm->length = 0;
      }
      *bbm->readp = *bbm->buf;
    } else {
      *bbm->buf = *bbm->readp;
    }
  }
  break;
  case 128:
    if (num < 0 || num > off + remain)
      return -1;
  bm->data = (num != 0) ? bo->data + num : bo->data;
  bm->length = bo->length - num;
  bm->max = bo->max - num;
  off = (ossl_ssize_t)num;
  case 133:
    ret = (long)off;
  if (off > 9223372036854775807L)
    ret = -1;
  break;
  case 2:
    if (b->num == 0 || (b->flags & 4096) != 0)
      ret = (long)(bm->length == 0);
    else
      ret = 0;
  break;
  case 130:
    b->num = (int)num;
  b->flags &= ~4096;
  break;
  case 3:
    ret = (long)bm->length;
  if (ptr != ((void *)0)) {
    pptr = (char * *)ptr;
    *pptr = (char *)(bm->data);
  }
  break;
  case 114:
    mem_buf_free(b);
  b->shutdown = (int)num;
  bbm->buf = ptr;
  *bbm->readp = *bbm->buf;
  break;
  case 115:
    if (ptr != ((void *)0)) {
      if (!(b->flags & 512))
        mem_buf_sync(b);
      bm = bbm->buf;
      pptr = (char * *)ptr;
      *pptr = (char *)bm;
    }
  break;
  case 8:
    ret = (long)b->shutdown;
  break;
  case 9:
    b->shutdown = (int)num;
  break;
  case 13:
    ret = 0L;
  break;
  case 10:
    ret = (long)bm->length;
  break;
  case 12:
  case 11:
    ret = 1;
  break;
  case 6:
  case 7:
  default:
    ret = 0;
  break;
  }
  return ret;
}

c_fn static int mem_gets(BIO * bp, char * buf, int size) {
  int i;
  int j;
  int ret = -1;
  char * p;
  BIO_BUF_MEM * bbm = (BIO_BUF_MEM *)bp->ptr;
  BUF_MEM * bm = bbm->readp;
  if (buf == ((void *)0) || size <= 0)
    return 0;
  if (bp->flags & 512)
    bm = bbm->buf;
  BIO_clear_flags(bp, ((1 | 2 | 4) | 8));
  j = bm->length < 2147483647 ? (int)bm->length : 2147483647;
  if ((size - 1) < j)
    j = size - 1;
  if (j <= 0) {
    *buf = '\x00';
    return 0;
  }
  p = bm->data;
  for (i = 0; i < j; i++) {
    if (p[i] == '\x0a') {
      i++;
      break;
    }
  }
  i = mem_read(bp, buf, i);
  if (i > 0)
    buf[i] = '\x00';
  ret = i;
  return ret;
}

c_fn static int mem_puts(BIO * bp, const char * str) {
  int ret;
  size_t n = strlen(str);
  if (n > 2147483647)
    return -1;
  ret = mem_write(bp, str, (int)n);
  return ret;
}

c_tu_end sourceTU

end OpenSSL.CryptoBio.BssMem
