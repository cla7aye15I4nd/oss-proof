import C99.DSL

set_option maxRecDepth 2000000
set_option maxHeartbeats 0

namespace OpenSSL.CryptoBio.BssSock

open C99

c_tu_begin sourceTU "crypto/bio/bss_sock.c"


c_typedef unsigned long size_t;

c_typedef unsigned char __uint8_t;

c_typedef unsigned short __uint16_t;

c_typedef unsigned int __uint32_t;

c_typedef unsigned long __uint64_t;

c_typedef long __ssize_t;

c_typedef __ssize_t ssize_t;

c_pp "extern int * __errno_location(void) __attribute__((nothrow, const));"
c_proto extern int * __errno_location(void);

c_typedef __uint8_t uint8_t;

c_typedef __uint16_t uint16_t;

c_typedef __uint32_t uint32_t;

c_typedef __uint64_t uint64_t;

c_typedef unsigned long uintptr_t;

c_fwd struct bio_st;

c_typedef struct bio_st BIO;

c_fwd struct ssl_st;

c_typedef struct ssl_st SSL;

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

c_proto extern ssize_t read(int __fd, void * __buf, size_t __nbytes);

c_proto extern ssize_t write(int __fd, const void * __buf, size_t __n);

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

c_proto extern ssize_t send(int __fd, const void * __buf, size_t __n, int __flags);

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

c_struct bio_poll_descriptor_st {
  uint32_t type;
  union {
    int fd;
    void * custom;
    uintptr_t custom_ui;
    SSL * ssl;
  } value;
};

c_typedef struct bio_poll_descriptor_st BIO_POLL_DESCRIPTOR;

c_proto BIO * BIO_new(const BIO_METHOD * type);

c_proto long BIO_int_ctrl(BIO * bp, int cmd, long larg, int iarg);

c_proto const BIO_METHOD * BIO_s_socket(void);

c_proto int BIO_sock_should_retry(int i);

c_proto int BIO_sock_non_fatal_error(int error);

c_proto int BIO_closesocket(int sock);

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

c_proto int BIO_ADDR_make(BIO_ADDR * ap, const struct sockaddr * sa);

c_proto const struct sockaddr * BIO_ADDR_sockaddr(const BIO_ADDR * ap);

c_struct bss_sock_st {
  BIO_ADDR tfo_peer;
  int tfo_first;
  int sflags;
};

c_proto static int sock_write(BIO * h, const char * buf, int num);

c_proto static int sock_read(BIO * h, char * buf, int size);

c_proto static int sock_puts(BIO * h, const char * str);

c_proto static long sock_ctrl(BIO * h, int cmd, long arg1, void * arg2);

c_proto static int sock_new(BIO * h);

c_proto static int sock_free(BIO * data);

c_global static const BIO_METHOD methods_sockp = {
  (5 | 1024 | 256), "socket", bwrite_conv, sock_write, bread_conv, sock_read, sock_puts, ((void *)0),
  sock_ctrl, sock_new, sock_free, ((void *)0)
};

c_fn const BIO_METHOD * BIO_s_socket(void) {
  return &methods_sockp;
}

c_fn BIO * BIO_new_socket(int fd, int close_flag) {
  BIO * ret;
  ret = BIO_new(BIO_s_socket());
  if (ret == ((void *)0))
    return ((void *)0);
  BIO_int_ctrl(ret, 104, close_flag, fd);
  return ret;
}

c_fn static int sock_new(BIO * bi) {
  bi->init = 0;
  bi->num = 0;
  bi->flags = 0;
  bi->ptr = CRYPTO_zalloc((sizeof(struct bss_sock_st)), "crypto/bio/bss_sock.c", 84);
  if (bi->ptr == ((void *)0))
    return 0;
  return 1;
}

c_fn static int sock_free(BIO * a) {
  if (a == ((void *)0))
    return 0;
  if (a->shutdown) {
    if (a->init) {
      BIO_closesocket(a->num);
    }
    a->init = 0;
    a->flags = 0;
  }
  CRYPTO_free(a->ptr, "crypto/bio/bss_sock.c", 101);
  a->ptr = ((void *)0);
  return 1;
}

c_fn static int sock_read(BIO * b, char * out, int outl) {
  int ret = 0;
  if (out != ((void *)0) && outl > 0) {
    (*__errno_location()) = 0;
    b->flags &= ~2048;
    ret = read((b->num), (out), (outl));
    BIO_clear_flags(b, ((1 | 2 | 4) | 8));
    if (ret <= 0) {
      if (ret == 0)
        b->flags |= 2048;
      else
        if (BIO_sock_should_retry(ret))
          BIO_set_flags(b, (1 | 8));
    }
  }
  return ret;
}

c_fn static int sock_write(BIO * b, const char * in, int inl) {
  int ret = 0;
  struct bss_sock_st * data = (struct bss_sock_st *)b->ptr;
  (*__errno_location()) = 0;
  ret = ((data->sflags) == 0) ? write((b->num), (in), (inl)) : send((b->num), (in), (inl), (data->sflags));
  BIO_clear_flags(b, ((1 | 2 | 4) | 8));
  if (ret <= 0) {
    if (BIO_sock_should_retry(ret))
      BIO_set_flags(b, (2 | 8));
  }
  return ret;
}

c_fn static long sock_ctrl(BIO * b, int cmd, long num, void * ptr) {
  long ret = 1;
  int * ip;
  struct bss_sock_st * data = (struct bss_sock_st *)b->ptr;
  switch (cmd) {
  case 104:
    if (b->shutdown) {
      if (b->init)
        BIO_closesocket(b->num);
      b->flags = 0;
    }
  b->num = *((int *)ptr);
  b->shutdown = (int)num;
  b->init = 1;
  data->tfo_first = 0;
  memset(&data->tfo_peer, 0, (sizeof((data->tfo_peer))));
  break;
  case 105:
    if (b->init) {
      ip = (int *)ptr;
      if (ip != ((void *)0))
        *ip = b->num;
      ret = b->num;
    } else
      ret = -1;
  break;
  case 8:
    ret = b->shutdown;
  break;
  case 9:
    b->shutdown = (int)num;
  break;
  case 12:
  case 11:
    ret = 1;
  break;
  case 91:
  case 92:
    {
      BIO_POLL_DESCRIPTOR * pd = ptr;
      if (!b->init) {
        ret = 0;
        break;
      }
      pd->type = 1;
      pd->value.fd = b->num;
    }
  break;
  case 2:
    ret = (b->flags & 2048) != 0;
  break;
  case 123:
    if (ptr != ((void *)0) && num == 2) {
      const char * * pptr = (const char * *)ptr;
      *pptr = (const char *)&data->tfo_peer;
    } else {
      ret = 0;
    }
  break;
  case 100:
    if (ptr != ((void *)0) && num == 2) {
      ret = BIO_ADDR_make(&data->tfo_peer, BIO_ADDR_sockaddr((const BIO_ADDR *)ptr));
      if (ret)
        data->tfo_first = 1;
    } else {
      ret = 0;
    }
  break;
  case 160:
    if (num > 2147483647 || num < (-2147483647 - 1)) {
      (ERR_new(), ERR_set_debug("crypto/bio/bss_sock.c", 268, __func__), ERR_set_error)((32), (125), ((void *)0));
      return 0;
    }
  data->sflags = (int)num;
  ret = 1;
  break;
  default:
    ret = 0;
  break;
  }
  return ret;
}

c_fn static int sock_puts(BIO * bp, const char * str) {
  int ret;
  size_t n = strlen(str);
  if (n > 2147483647)
    return -1;
  ret = sock_write(bp, str, (int)n);
  return ret;
}

c_fn int BIO_sock_should_retry(int i) {
  int err;
  if ((i == 0) || (i == -1)) {
    err = (*__errno_location());
    return BIO_sock_non_fatal_error(err);
  }
  return 0;
}

c_fn int BIO_sock_non_fatal_error(int err) {
  return err == 11 || err == 11 || err == 107 || err == 4 || err == 71 || err == 115 || err == 114;
}

c_tu_end sourceTU

end OpenSSL.CryptoBio.BssSock
