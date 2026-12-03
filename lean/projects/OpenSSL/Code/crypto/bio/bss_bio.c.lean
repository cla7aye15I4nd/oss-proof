import C99.DSL

set_option maxRecDepth 2000000
set_option maxHeartbeats 0

namespace OpenSSL.CryptoBio.BssBio

open C99

c_tu_begin sourceTU "crypto/bio/bss_bio.c"


c_typedef unsigned char __uint8_t;

c_typedef unsigned short __uint16_t;

c_typedef unsigned int __uint32_t;

c_typedef unsigned long __uint64_t;

c_typedef long __ssize_t;

c_typedef __uint8_t uint8_t;

c_typedef __uint16_t uint16_t;

c_typedef __uint32_t uint32_t;

c_typedef __uint64_t uint64_t;

c_typedef __ssize_t ssize_t;

c_typedef unsigned long size_t;

c_typedef ssize_t ossl_ssize_t;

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

c_proto int BIO_free(BIO * a);

c_proto long BIO_ctrl(BIO * bp, int cmd, long larg, void * parg);

c_proto const BIO_METHOD * BIO_s_bio(void);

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

c_proto static int bio_new(BIO * bio);

c_proto static int bio_free(BIO * bio);

c_proto static int bio_read(BIO * bio, char * buf, int size);

c_proto static int bio_write(BIO * bio, const char * buf, int num);

c_proto static long bio_ctrl(BIO * bio, int cmd, long num, void * ptr);

c_proto static int bio_puts(BIO * bio, const char * str);

c_proto static int bio_make_pair(BIO * bio1, BIO * bio2);

c_proto static void bio_destroy_pair(BIO * bio);

c_global static const BIO_METHOD methods_biop = {
  (19 | 1024), "BIO pair", bwrite_conv, bio_write, bread_conv, bio_read, bio_puts, ((void *)0),
  bio_ctrl, bio_new, bio_free, ((void *)0)
};

c_fn const BIO_METHOD * BIO_s_bio(void) {
  return &methods_biop;
}

c_struct bio_bio_st {
  BIO * peer;
  int closed;
  size_t len;
  size_t offset;
  size_t size;
  char * buf;
  size_t request;
};

c_fn static int bio_new(BIO * bio) {
  struct bio_bio_st * b = CRYPTO_zalloc((sizeof((*b))), "crypto/bio/bss_bio.c", 78);
  if (b == ((void *)0))
    return 0;
  b->size = 17 * 1024;
  bio->ptr = b;
  return 1;
}

c_fn static int bio_free(BIO * bio) {
  struct bio_bio_st * b;
  if (bio == ((void *)0))
    return 0;
  b = bio->ptr;
  ((void)(0));
  if (b->peer)
    bio_destroy_pair(bio);
  CRYPTO_free(b->buf, "crypto/bio/bss_bio.c", 103);
  CRYPTO_free(b, "crypto/bio/bss_bio.c", 104);
  return 1;
}

c_fn static int bio_read(BIO * bio, char * buf, int size_) {
  size_t size = size_;
  size_t rest;
  struct bio_bio_st * b;
  struct bio_bio_st * peer_b;
  if (buf == ((void *)0) || size_ <= 0)
    return 0;
  BIO_clear_flags(bio, ((1 | 2 | 4) | 8));
  if (!bio->init)
    return 0;
  b = bio->ptr;
  ((void)(0));
  ((void)(0));
  peer_b = b->peer->ptr;
  ((void)(0));
  ((void)(0));
  peer_b->request = 0;
  if (peer_b->len == 0) {
    if (peer_b->closed)
      return 0;
    else {
      BIO_set_flags(bio, (1 | 8));
      if (size <= peer_b->size)
        peer_b->request = size;
      else
        peer_b->request = peer_b->size;
      return -1;
    }
  }
  if (peer_b->len < size)
    size = peer_b->len;
  rest = size;
  ((void)(0));
  do {
    size_t chunk;
    ((void)(0));
    if (peer_b->offset + rest <= peer_b->size)
      chunk = rest;
    else
      chunk = peer_b->size - peer_b->offset;
    ((void)(0));
    memcpy(buf, peer_b->buf + peer_b->offset, chunk);
    peer_b->len -= chunk;
    if (peer_b->len) {
      peer_b->offset += chunk;
      ((void)(0));
      if (peer_b->offset == peer_b->size)
        peer_b->offset = 0;
      buf += chunk;
    } else {
      ((void)(0));
      peer_b->offset = 0;
    }
    rest -= chunk;
  } while (rest);
  return (int)size;
}

c_fn static ossl_ssize_t bio_nread0(BIO * bio, char * * buf) {
  struct bio_bio_st * b;
  struct bio_bio_st * peer_b;
  size_t num;
  BIO_clear_flags(bio, ((1 | 2 | 4) | 8));
  if (!bio->init)
    return 0;
  b = bio->ptr;
  ((void)(0));
  ((void)(0));
  peer_b = b->peer->ptr;
  ((void)(0));
  ((void)(0));
  peer_b->request = 0;
  if (peer_b->len == 0) {
    char dummy;
    return bio_read(bio, &dummy, 1);
  }
  num = peer_b->len;
  if (num > peer_b->size - peer_b->offset)
    num = peer_b->size - peer_b->offset;
  ((void)(0));
  if (buf != ((void *)0))
    *buf = peer_b->buf + peer_b->offset;
  return (ossl_ssize_t)num;
}

c_fn static ossl_ssize_t bio_nread(BIO * bio, char * * buf, size_t num_) {
  struct bio_bio_st * b;
  struct bio_bio_st * peer_b;
  ossl_ssize_t num;
  ossl_ssize_t available;
  if (num_ > 9223372036854775807L)
    num = 9223372036854775807L;
  else
    num = (ossl_ssize_t)num_;
  available = bio_nread0(bio, buf);
  if (num > available)
    num = available;
  if (num <= 0)
    return num;
  b = bio->ptr;
  peer_b = b->peer->ptr;
  peer_b->len -= num;
  if (peer_b->len) {
    peer_b->offset += num;
    ((void)(0));
    if (peer_b->offset == peer_b->size)
      peer_b->offset = 0;
  } else
    peer_b->offset = 0;
  return num;
}

c_fn static int bio_write(BIO * bio, const char * buf, int num_) {
  size_t num = num_;
  size_t rest;
  struct bio_bio_st * b;
  BIO_clear_flags(bio, ((1 | 2 | 4) | 8));
  if (!bio->init || buf == ((void *)0) || num_ <= 0)
    return 0;
  b = bio->ptr;
  ((void)(0));
  ((void)(0));
  ((void)(0));
  b->request = 0;
  if (b->closed) {
    (ERR_new(), ERR_set_debug("crypto/bio/bss_bio.c", 286, __func__), ERR_set_error)((32), (124), ((void *)0));
    return -1;
  }
  ((void)(0));
  if (b->len == b->size) {
    BIO_set_flags(bio, (2 | 8));
    return -1;
  }
  if (num > b->size - b->len)
    num = b->size - b->len;
  rest = num;
  ((void)(0));
  do {
    size_t write_offset;
    size_t chunk;
    ((void)(0));
    write_offset = b->offset + b->len;
    if (write_offset >= b->size)
      write_offset -= b->size;
    if (write_offset + rest <= b->size)
      chunk = rest;
    else
      chunk = b->size - write_offset;
    memcpy(b->buf + write_offset, buf, chunk);
    b->len += chunk;
    ((void)(0));
    rest -= chunk;
    buf += chunk;
  } while (rest);
  return (int)num;
}

c_fn static ossl_ssize_t bio_nwrite0(BIO * bio, char * * buf) {
  struct bio_bio_st * b;
  size_t num;
  size_t write_offset;
  BIO_clear_flags(bio, ((1 | 2 | 4) | 8));
  if (!bio->init)
    return 0;
  b = bio->ptr;
  ((void)(0));
  ((void)(0));
  ((void)(0));
  b->request = 0;
  if (b->closed) {
    (ERR_new(), ERR_set_debug("crypto/bio/bss_bio.c", 361, __func__), ERR_set_error)((32), (124), ((void *)0));
    return -1;
  }
  ((void)(0));
  if (b->len == b->size) {
    BIO_set_flags(bio, (2 | 8));
    return -1;
  }
  num = b->size - b->len;
  write_offset = b->offset + b->len;
  if (write_offset >= b->size)
    write_offset -= b->size;
  if (num > b->size - write_offset)
    num = b->size - write_offset;
  if (buf != ((void *)0))
    *buf = b->buf + write_offset;
  ((void)(0));
  return num;
}

c_fn static ossl_ssize_t bio_nwrite(BIO * bio, char * * buf, size_t num_) {
  struct bio_bio_st * b;
  ossl_ssize_t num;
  ossl_ssize_t space;
  if (num_ > 9223372036854775807L)
    num = 9223372036854775807L;
  else
    num = (ossl_ssize_t)num_;
  space = bio_nwrite0(bio, buf);
  if (num > space)
    num = space;
  if (num <= 0)
    return num;
  b = bio->ptr;
  ((void)(0));
  b->len += num;
  ((void)(0));
  return num;
}

c_fn static long bio_ctrl(BIO * bio, int cmd, long num, void * ptr) {
  long ret;
  struct bio_bio_st * b = bio->ptr;
  ((void)(0));
  switch (cmd) {
  case 136:
    if (b->peer) {
      (ERR_new(), ERR_set_debug("crypto/bio/bss_bio.c", 426, __func__), ERR_set_error)((32), (123), ((void *)0));
      ret = 0;
    } else
      if (num == 0) {
        (ERR_new(), ERR_set_debug("crypto/bio/bss_bio.c", 429, __func__), ERR_set_error)((32), (125), ((void *)0));
        ret = 0;
      } else {
        size_t new_size = num;
        if (b->size != new_size) {
          CRYPTO_free(b->buf, "crypto/bio/bss_bio.c", 435);
          b->buf = ((void *)0);
          b->size = new_size;
        }
        ret = 1;
      }
  break;
  case 137:
    ret = (long)b->size;
  break;
  case 138:
    {
      BIO * other_bio = ptr;
      if (bio_make_pair(bio, other_bio))
        ret = 1;
      else
        ret = 0;
    }
  break;
  case 139:
    bio_destroy_pair(bio);
  ret = 1;
  break;
  case 140:
    if (b->peer == ((void *)0) || b->closed)
      ret = 0;
    else
      ret = (long)(b->size - b->len);
  break;
  case 141:
    ret = (long)b->request;
  break;
  case 147:
    b->request = 0;
  ret = 1;
  break;
  case 142:
    b->closed = 1;
  ret = 1;
  break;
  case 143:
    ret = (long)bio_nread0(bio, ptr);
  break;
  case 144:
    ret = (long)bio_nread(bio, ptr, (size_t)num);
  break;
  case 145:
    ret = (long)bio_nwrite0(bio, ptr);
  break;
  case 146:
    ret = (long)bio_nwrite(bio, ptr, (size_t)num);
  break;
  case 1:
    if (b->buf != ((void *)0)) {
      b->len = 0;
      b->offset = 0;
    }
  ret = 0;
  break;
  case 8:
    ret = bio->shutdown;
  break;
  case 9:
    bio->shutdown = (int)num;
  ret = 1;
  break;
  case 10:
    if (b->peer != ((void *)0)) {
      struct bio_bio_st * peer_b = b->peer->ptr;
      ret = (long)peer_b->len;
    } else
      ret = 0;
  break;
  case 13:
    if (b->buf != ((void *)0))
      ret = (long)b->len;
    else
      ret = 0;
  break;
  case 12:
    {
      BIO * other_bio = ptr;
      struct bio_bio_st * other_b;
      ((void)(0));
      other_b = other_bio->ptr;
      ((void)(0));
      ((void)(0));
      other_b->size = b->size;
    }
  ret = 1;
  break;
  case 11:
    ret = 1;
  break;
  case 2:
    if (b->peer != ((void *)0)) {
      struct bio_bio_st * peer_b = b->peer->ptr;
      if (peer_b->len == 0 && peer_b->closed)
        ret = 1;
      else
        ret = 0;
    } else {
      ret = 1;
    }
  break;
  default:
    ret = 0;
  }
  return ret;
}

c_fn static int bio_puts(BIO * bio, const char * str) {
  size_t len = strlen(str);
  if (len > 2147483647)
    return -1;
  return bio_write(bio, str, (int)len);
}

c_fn static int bio_make_pair(BIO * bio1, BIO * bio2) {
  struct bio_bio_st * b1;
  struct bio_bio_st * b2;
  if (bio1 == ((void *)0) || bio2 == ((void *)0) || bio1 == bio2 || bio1->method != &methods_biop || bio2->method != &methods_biop) {
    (ERR_new(), ERR_set_debug("crypto/bio/bss_bio.c", 612, __func__), ERR_set_error)((32), (125), ((void *)0));
    return 0;
  }
  b1 = bio1->ptr;
  b2 = bio2->ptr;
  if (b1 == ((void *)0) || b2 == ((void *)0)) {
    (ERR_new(), ERR_set_debug("crypto/bio/bss_bio.c", 619, __func__), ERR_set_error)((32), (120), ((void *)0));
    return 0;
  }
  if (b1->peer != ((void *)0) || b2->peer != ((void *)0)) {
    (ERR_new(), ERR_set_debug("crypto/bio/bss_bio.c", 624, __func__), ERR_set_error)((32), (123), ((void *)0));
    return 0;
  }
  if (b1->buf == ((void *)0)) {
    b1->buf = CRYPTO_malloc(b1->size, "crypto/bio/bss_bio.c", 629);
    if (b1->buf == ((void *)0))
      return 0;
    b1->len = 0;
    b1->offset = 0;
  }
  if (b2->buf == ((void *)0)) {
    b2->buf = CRYPTO_malloc(b2->size, "crypto/bio/bss_bio.c", 637);
    if (b2->buf == ((void *)0))
      return 0;
    b2->len = 0;
    b2->offset = 0;
  }
  b1->peer = bio2;
  b1->closed = 0;
  b1->request = 0;
  b2->peer = bio1;
  b2->closed = 0;
  b2->request = 0;
  bio1->init = 1;
  bio2->init = 1;
  return 1;
}

c_fn static void bio_destroy_pair(BIO * bio) {
  struct bio_bio_st * b = bio->ptr;
  if (b != ((void *)0)) {
    BIO * peer_bio = b->peer;
    if (peer_bio != ((void *)0)) {
      struct bio_bio_st * peer_b = peer_bio->ptr;
      ((void)(0));
      ((void)(0));
      peer_b->peer = ((void *)0);
      peer_bio->init = 0;
      ((void)(0));
      peer_b->len = 0;
      peer_b->offset = 0;
      b->peer = ((void *)0);
      bio->init = 0;
      ((void)(0));
      b->len = 0;
      b->offset = 0;
    }
  }
}

c_fn int BIO_new_bio_pair(BIO * * bio1_p, size_t writebuf1, BIO * * bio2_p, size_t writebuf2) {
  BIO * bio1 = ((void *)0);
  BIO * bio2 = ((void *)0);
  long r;
  int ret = 0;
  if (writebuf1 > 9223372036854775807L || writebuf2 > 9223372036854775807L)
    goto err;
  bio1 = BIO_new(BIO_s_bio());
  if (bio1 == ((void *)0))
    goto err;
  bio2 = BIO_new(BIO_s_bio());
  if (bio2 == ((void *)0))
    goto err;
  if (writebuf1) {
    r = (int)BIO_ctrl(bio1, 136, (long)writebuf1, ((void *)0));
    if (!r)
      goto err;
  }
  if (writebuf2) {
    r = (int)BIO_ctrl(bio2, 136, (long)writebuf2, ((void *)0));
    if (!r)
      goto err;
  }
  r = (int)BIO_ctrl(bio1, 138, 0, bio2);
  if (!r)
    goto err;
  ret = 1;
  err:
  if (ret == 0) {
    BIO_free(bio1);
    bio1 = ((void *)0);
    BIO_free(bio2);
    bio2 = ((void *)0);
  }
  *bio1_p = bio1;
  *bio2_p = bio2;
  return ret;
}

c_fn size_t BIO_ctrl_get_write_guarantee(BIO * bio) {
  return BIO_ctrl(bio, 140, 0, ((void *)0));
}

c_fn size_t BIO_ctrl_get_read_request(BIO * bio) {
  return BIO_ctrl(bio, 141, 0, ((void *)0));
}

c_fn int BIO_ctrl_reset_read_request(BIO * bio) {
  return (BIO_ctrl(bio, 147, 0, ((void *)0)) != 0);
}

c_fn int BIO_nread0(BIO * bio, char * * buf) {
  long ret;
  if (!bio->init) {
    (ERR_new(), ERR_set_debug("crypto/bio/bss_bio.c", 757, __func__), ERR_set_error)((32), (120), ((void *)0));
    return -2;
  }
  ret = BIO_ctrl(bio, 143, 0, buf);
  if (ret > 2147483647)
    return 2147483647;
  else
    return (int)ret;
}

c_fn int BIO_nread(BIO * bio, char * * buf, int num) {
  int ret;
  if (!bio->init) {
    (ERR_new(), ERR_set_debug("crypto/bio/bss_bio.c", 773, __func__), ERR_set_error)((32), (120), ((void *)0));
    return -2;
  }
  ret = (int)BIO_ctrl(bio, 144, num, buf);
  if (ret > 0)
    bio->num_read += ret;
  return ret;
}

c_fn int BIO_nwrite0(BIO * bio, char * * buf) {
  long ret;
  if (!bio->init) {
    (ERR_new(), ERR_set_debug("crypto/bio/bss_bio.c", 788, __func__), ERR_set_error)((32), (120), ((void *)0));
    return -2;
  }
  ret = BIO_ctrl(bio, 145, 0, buf);
  if (ret > 2147483647)
    return 2147483647;
  else
    return (int)ret;
}

c_fn int BIO_nwrite(BIO * bio, char * * buf, int num) {
  int ret;
  if (!bio->init) {
    (ERR_new(), ERR_set_debug("crypto/bio/bss_bio.c", 804, __func__), ERR_set_error)((32), (120), ((void *)0));
    return -2;
  }
  ret = BIO_ctrl(bio, 146, num, buf);
  if (ret > 0)
    bio->num_write += ret;
  return ret;
}

c_tu_end sourceTU

end OpenSSL.CryptoBio.BssBio
