import C99.DSL

set_option maxRecDepth 2000000
set_option maxHeartbeats 0

namespace OpenSSL.CryptoBio.BssConn

open C99

c_tu_begin sourceTU "crypto/bio/bss_conn.c"


c_typedef unsigned long size_t;

c_typedef unsigned char __uint8_t;

c_typedef unsigned short __uint16_t;

c_typedef unsigned int __uint32_t;

c_typedef unsigned long __uint64_t;

c_typedef long __time_t;

c_typedef long __ssize_t;

c_typedef unsigned int __socklen_t;

c_typedef __ssize_t ssize_t;

c_pp "extern int * __errno_location(void) __attribute__((nothrow, const));"
c_proto extern int * __errno_location(void);

c_typedef __uint8_t uint8_t;

c_typedef __uint16_t uint16_t;

c_typedef __uint32_t uint32_t;

c_typedef __uint64_t uint64_t;

c_typedef unsigned long uintptr_t;

c_typedef __time_t time_t;

c_pp "extern time_t time(time_t *) __attribute__((nothrow));"
c_proto extern time_t time(time_t * __timer);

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

c_proto char * CRYPTO_strdup(const char * str, const char * file, int line);

c_proto void CRYPTO_free(void * ptr, const char * file, int line);

c_typedef __socklen_t socklen_t;

c_proto extern ssize_t read(int __fd, void * __buf, size_t __nbytes);

c_proto extern ssize_t write(int __fd, const void * __buf, size_t __n);

c_pp "extern void * memcpy(void *restrict, const void *restrict, size_t) __attribute__((nothrow, nonnull(1, 2)));"
c_proto extern void * memcpy(void * __dest, const void * __src, size_t __n);

c_pp "extern unsigned long strlen(const char *) __attribute__((nothrow, pure, nonnull(1)));"
c_proto extern unsigned long strlen(const char * __s);

c_enum __socket_type {
  SOCK_STREAM = 1,
  SOCK_DGRAM = 2,
  SOCK_RAW = 3,
  SOCK_RDM = 4,
  SOCK_SEQPACKET = 5,
  SOCK_DCCP = 6,
  SOCK_PACKET = 10,
  SOCK_CLOEXEC = 524288,
  SOCK_NONBLOCK = 2048
};

c_typedef unsigned short sa_family_t;

c_pp "struct __attribute__((may_alias)) sockaddr;"
c_struct sockaddr {
  sa_family_t sa_family;
  char sa_data[14];
};

c_pp "extern int shutdown(int, int) __attribute__((nothrow));"
c_proto extern int shutdown(int __fd, int __how);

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

c_struct addrinfo {
  int ai_flags;
  int ai_family;
  int ai_socktype;
  int ai_protocol;
  socklen_t ai_addrlen;
  struct sockaddr * ai_addr;
  char * ai_canonname;
  struct addrinfo * ai_next;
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

c_typedef struct addrinfo BIO_ADDRINFO;

c_proto void BIO_set_flags(BIO * b, int flags);

c_proto int BIO_test_flags(const BIO * b, int flags);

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

c_proto int BIO_free(BIO * a);

c_proto int BIO_read(BIO * b, void * data, int dlen);

c_proto int BIO_recvmmsg(BIO * b, BIO_MSG * msg, size_t stride, size_t num_msg, uint64_t flags, size_t * msgs_processed);

c_proto int BIO_write(BIO * b, const void * data, int dlen);

c_proto int BIO_sendmmsg(BIO * b, BIO_MSG * msg, size_t stride, size_t num_msg, uint64_t flags, size_t * msgs_processed);

c_proto long BIO_ctrl(BIO * bp, int cmd, long larg, void * parg);

c_proto long BIO_callback_ctrl(BIO * b, int cmd, BIO_info_cb * fp);

c_proto long BIO_int_ctrl(BIO * bp, int cmd, long larg, int iarg);

c_proto const BIO_METHOD * BIO_s_connect(void);

c_proto BIO * BIO_new_dgram(int fd, int close_flag);

c_proto int BIO_sock_should_retry(int i);

c_proto int BIO_socket_wait(int fd, int for_read, time_t max_time);

c_proto char * BIO_ADDR_hostname_string(const BIO_ADDR * ap, int numeric);

c_proto char * BIO_ADDR_service_string(const BIO_ADDR * ap, int numeric);

c_proto const BIO_ADDRINFO * BIO_ADDRINFO_next(const BIO_ADDRINFO * bai);

c_proto int BIO_ADDRINFO_family(const BIO_ADDRINFO * bai);

c_proto int BIO_ADDRINFO_socktype(const BIO_ADDRINFO * bai);

c_proto int BIO_ADDRINFO_protocol(const BIO_ADDRINFO * bai);

c_proto const BIO_ADDR * BIO_ADDRINFO_address(const BIO_ADDRINFO * bai);

c_proto void BIO_ADDRINFO_free(BIO_ADDRINFO * bai);

c_enum BIO_hostserv_priorities { BIO_PARSE_PRIO_HOST, BIO_PARSE_PRIO_SERV };

c_proto int BIO_parse_hostserv(const char * hostserv, char * * host, char * * service, enum BIO_hostserv_priorities hostserv_prio);

c_enum BIO_lookup_type { BIO_LOOKUP_CLIENT, BIO_LOOKUP_SERVER };

c_proto int BIO_lookup(const char * host, const char * service, enum BIO_lookup_type lookup_type, int family, int socktype, BIO_ADDRINFO * * res);

c_proto int BIO_sock_error(int sock);

c_proto int BIO_socket(int domain, int socktype, int protocol, int options);

c_proto int BIO_connect(int sock, const BIO_ADDR * addr, int options);

c_proto int BIO_closesocket(int sock);

c_proto void ERR_new(void);

c_proto void ERR_set_debug(const char * file, int line, const char * func);

c_proto void ERR_set_error(int lib, int reason, const char * fmt, ...);

c_proto int ERR_set_mark(void);

c_proto int ERR_pop_to_mark(void);

c_proto int ERR_clear_last_mark(void);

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

c_struct bio_connect_st {
  int state;
  int connect_family;
  int connect_sock_type;
  char * param_hostname;
  char * param_service;
  int connect_mode;
  int tfo_first;
  BIO_ADDRINFO * addr_first;
  const BIO_ADDRINFO * addr_iter;
  BIO_info_cb * info_callback;
  BIO * dgram_bio;
};

c_typedef struct bio_connect_st BIO_CONNECT;

c_proto socklen_t BIO_ADDR_sockaddr_size(const BIO_ADDR * ap);

c_proto static int conn_write(BIO * h, const char * buf, int num);

c_proto static int conn_read(BIO * h, char * buf, int size);

c_proto static int conn_puts(BIO * h, const char * str);

c_proto static int conn_gets(BIO * h, char * buf, int size);

c_proto static long conn_ctrl(BIO * h, int cmd, long arg1, void * arg2);

c_proto static int conn_new(BIO * h);

c_proto static int conn_free(BIO * data);

c_proto static long conn_callback_ctrl(BIO * h, int cmd, BIO_info_cb * arg2);

c_proto static int conn_sendmmsg(BIO * h, BIO_MSG * m, size_t s, size_t n, uint64_t f, size_t * mp);

c_proto static int conn_recvmmsg(BIO * h, BIO_MSG * m, size_t s, size_t n, uint64_t f, size_t * mp);

c_proto static int conn_state(BIO * b, BIO_CONNECT * c);

c_proto static void conn_close_socket(BIO * data);

c_proto static BIO_CONNECT * BIO_CONNECT_new(void);

c_proto static void BIO_CONNECT_free(BIO_CONNECT * a);

c_global static const BIO_METHOD methods_connectp = {
  (12 | 1024 | 256), "socket connect", bwrite_conv, conn_write, bread_conv, conn_read, conn_puts, conn_gets,
  conn_ctrl, conn_new, conn_free, conn_callback_ctrl, conn_sendmmsg, conn_recvmmsg
};

c_fn static int conn_create_dgram_bio(BIO * b, BIO_CONNECT * c) {
  if (c->connect_sock_type != SOCK_DGRAM)
    return 1;
  c->dgram_bio = BIO_new_dgram(b->num, 0);
  if (c->dgram_bio == ((void *)0))
    goto err;
  return 1;
  err:
  c->state = 7;
  return 0;
}

c_fn static int conn_state(BIO * b, BIO_CONNECT * c) {
  int ret = -1;
  int i;
  int opts;
  BIO_info_cb * cb = ((void *)0);
  if (c->info_callback != ((void *)0))
    cb = c->info_callback;
  for (; ; ) {
    switch (c->state) {
    case 1:
      if (c->param_hostname == ((void *)0) && c->param_service == ((void *)0)) {
        (ERR_new(), ERR_set_debug("crypto/bio/bss_conn.c", 84, __func__), ERR_set_error)(32, 144, "hostname=%s service=%s", c->param_hostname, c->param_service);
        goto exit_loop;
      }
    c->state = 2;
    break;
    case 2:
      {
        int family = 0;
        switch (c->connect_family) {
        case 6:
          if (1) {
            family = 10;
          } else {
            (ERR_new(), ERR_set_debug("crypto/bio/bss_conn.c", 105, __func__), ERR_set_error)((32), (145), ((void *)0));
            goto exit_loop;
          }
        break;
        case 4:
          family = 2;
        break;
        case 256:
          family = 0;
        break;
        default:
          (ERR_new(), ERR_set_debug("crypto/bio/bss_conn.c", 116, __func__), ERR_set_error)((32), (146), ((void *)0));
        goto exit_loop;
        }
        if (BIO_lookup(c->param_hostname, c->param_service, BIO_LOOKUP_CLIENT, family, c->connect_sock_type, &c->addr_first) == 0)
          goto exit_loop;
      }
    if (c->addr_first == ((void *)0)) {
      (ERR_new(), ERR_set_debug("crypto/bio/bss_conn.c", 127, __func__), ERR_set_error)((32), (142), ((void *)0));
      goto exit_loop;
    }
    c->addr_iter = c->addr_first;
    c->state = 3;
    break;
    case 3:
      ret = BIO_socket(BIO_ADDRINFO_family(c->addr_iter), BIO_ADDRINFO_socktype(c->addr_iter), BIO_ADDRINFO_protocol(c->addr_iter), 0);
    if (ret == (int)(-1)) {
      (ERR_new(), ERR_set_debug("crypto/bio/bss_conn.c", 139, __func__), ERR_set_error)(2, (*__errno_location()), "calling socket(%s, %s)", c->param_hostname, c->param_service);
      (ERR_new(), ERR_set_debug("crypto/bio/bss_conn.c", 142, __func__), ERR_set_error)((32), (118), ((void *)0));
      goto exit_loop;
    }
    b->num = ret;
    c->state = 4;
    break;
    case 4:
      BIO_clear_flags(b, ((1 | 2 | 4) | 8));
    ERR_set_mark();
    opts = c->connect_mode;
    if (BIO_ADDRINFO_socktype(c->addr_iter) == SOCK_STREAM)
      opts |= 4;
    ret = BIO_connect(b->num, BIO_ADDRINFO_address(c->addr_iter), opts);
    b->retry_reason = 0;
    if (ret == 0) {
      if (BIO_sock_should_retry(ret)) {
        BIO_set_flags(b, (4 | 8));
        c->state = 6;
        b->retry_reason = 2;
        ERR_pop_to_mark();
      } else
        if ((c->addr_iter = BIO_ADDRINFO_next(c->addr_iter)) != ((void *)0)) {
          BIO_closesocket(b->num);
          c->state = 3;
          ERR_pop_to_mark();
          break;
        } else {
          ERR_clear_last_mark();
          (ERR_new(), ERR_set_debug("crypto/bio/bss_conn.c", 176, __func__), ERR_set_error)(2, (*__errno_location()), "calling connect(%s, %s)", c->param_hostname, c->param_service);
          c->state = 7;
          break;
        }
      goto exit_loop;
    } else {
      ERR_clear_last_mark();
      if (!conn_create_dgram_bio(b, c))
        break;
      c->state = 5;
    }
    break;
    case 6:
      if (BIO_socket_wait(b->num, 0, time(((void *)0))) == 0)
        break;
    i = BIO_sock_error(b->num);
    if (i != 0) {
      BIO_clear_flags(b, ((1 | 2 | 4) | 8));
      if ((c->addr_iter = BIO_ADDRINFO_next(c->addr_iter)) != ((void *)0)) {
        BIO_closesocket(b->num);
        c->state = 3;
        break;
      }
      (ERR_new(), ERR_set_debug("crypto/bio/bss_conn.c", 206, __func__), ERR_set_error)(2, i, "calling connect(%s, %s)", c->param_hostname, c->param_service);
      (ERR_new(), ERR_set_debug("crypto/bio/bss_conn.c", 209, __func__), ERR_set_error)((32), (110), ((void *)0));
      ret = 0;
      goto exit_loop;
    } else {
      if (!conn_create_dgram_bio(b, c))
        break;
      c->state = 5;
    }
    break;
    case 7:
      (ERR_new(), ERR_set_debug("crypto/bio/bss_conn.c", 220, __func__), ERR_set_error)((32), (103), ((void *)0));
    ret = 0;
    goto exit_loop;
    case 5:
      ret = 1;
    goto exit_loop;
    default:
      goto exit_loop;
    }
    if (cb != ((void *)0)) {
      if ((ret = cb((BIO *)b, c->state, ret)) == 0)
        goto end;
    }
  }
  exit_loop:
  if (cb != ((void *)0))
    ret = cb((BIO *)b, c->state, ret);
  end:
  return ret;
}

c_fn static BIO_CONNECT * BIO_CONNECT_new(void) {
  BIO_CONNECT * ret;
  if ((ret = CRYPTO_zalloc((sizeof((*ret))), "crypto/bio/bss_conn.c", 250)) == ((void *)0))
    return ((void *)0);
  ret->state = 1;
  ret->connect_family = 256;
  ret->connect_sock_type = SOCK_STREAM;
  return ret;
}

c_fn static void BIO_CONNECT_free(BIO_CONNECT * a) {
  if (a == ((void *)0))
    return;
  CRYPTO_free(a->param_hostname, "crypto/bio/bss_conn.c", 262);
  CRYPTO_free(a->param_service, "crypto/bio/bss_conn.c", 263);
  BIO_ADDRINFO_free(a->addr_first);
  CRYPTO_free(a, "crypto/bio/bss_conn.c", 265);
}

c_fn const BIO_METHOD * BIO_s_connect(void) {
  return &methods_connectp;
}

c_fn static int conn_new(BIO * bi) {
  bi->init = 0;
  bi->num = (int)(-1);
  bi->flags = 0;
  if ((bi->ptr = (char *)BIO_CONNECT_new()) == ((void *)0))
    return 0;
  else
    return 1;
}

c_fn static void conn_close_socket(BIO * bio) {
  BIO_CONNECT * c;
  c = (BIO_CONNECT *)bio->ptr;
  if (bio->num != (int)(-1)) {
    if (c->state == 5)
      shutdown(bio->num, 2);
    BIO_closesocket(bio->num);
    bio->num = (int)(-1);
  }
}

c_fn static int conn_free(BIO * a) {
  BIO_CONNECT * data;
  if (a == ((void *)0))
    return 0;
  data = (BIO_CONNECT *)a->ptr;
  if (data != ((void *)0))
    BIO_free(data->dgram_bio);
  if (a->shutdown) {
    conn_close_socket(a);
    a->flags = 0;
    a->init = 0;
  }
  BIO_CONNECT_free(data);
  a->ptr = ((void *)0);
  return 1;
}

c_fn static int conn_read(BIO * b, char * out, int outl) {
  int ret = 0;
  BIO_CONNECT * data;
  data = (BIO_CONNECT *)b->ptr;
  if (data->state != 5) {
    ret = conn_state(b, data);
    if (ret <= 0)
      return ret;
  }
  if (data->dgram_bio != ((void *)0)) {
    BIO_clear_flags(b, ((1 | 2 | 4) | 8));
    ret = BIO_read(data->dgram_bio, out, outl);
    BIO_set_flags(b, BIO_test_flags(data->dgram_bio, ((1 | 2 | 4) | 8)));
    return ret;
  }
  if (out != ((void *)0) && outl > 0) {
    (*__errno_location()) = 0;
    b->flags &= ~2048;
    ret = read((b->num), (out), (outl));
    BIO_clear_flags(b, ((1 | 2 | 4) | 8));
    if (ret <= 0) {
      if (BIO_sock_should_retry(ret))
        BIO_set_flags(b, (1 | 8));
      else
        if (ret == 0)
          b->flags |= 2048;
    }
  }
  return ret;
}

c_fn static int conn_write(BIO * b, const char * in, int inl) {
  int ret;
  BIO_CONNECT * data;
  data = (BIO_CONNECT *)b->ptr;
  if (data->state != 5) {
    ret = conn_state(b, data);
    if (ret <= 0)
      return ret;
  }
  if (data->dgram_bio != ((void *)0)) {
    BIO_clear_flags(b, ((1 | 2 | 4) | 8));
    ret = BIO_write(data->dgram_bio, in, inl);
    BIO_set_flags(b, BIO_test_flags(data->dgram_bio, ((1 | 2 | 4) | 8)));
    return ret;
  }
  (*__errno_location()) = 0;
  ret = write((b->num), (in), (inl));
  BIO_clear_flags(b, ((1 | 2 | 4) | 8));
  if (ret <= 0) {
    if (BIO_sock_should_retry(ret))
      BIO_set_flags(b, (2 | 8));
  }
  return ret;
}

c_fn static long conn_ctrl(BIO * b, int cmd, long num, void * ptr) {
  BIO * dbio;
  int * ip;
  const char * * pptr = ((void *)0);
  long ret = 1;
  BIO_CONNECT * data;
  const BIO_ADDR * dg_addr;
  data = (BIO_CONNECT *)b->ptr;
  switch (cmd) {
  case 1:
    ret = 0;
  data->state = 1;
  conn_close_socket(b);
  BIO_ADDRINFO_free(data->addr_first);
  data->addr_first = ((void *)0);
  data->addr_iter = ((void *)0);
  b->flags = 0;
  break;
  case 101:
    if (data->state != 5)
      ret = (long)conn_state(b, data);
    else
      ret = 1;
  break;
  case 123:
    if (ptr != ((void *)0)) {
      pptr = (const char * *)ptr;
      if (num == 0) {
        *pptr = data->param_hostname;
      } else
        if (num == 1) {
          *pptr = data->param_service;
        } else
          if (num == 2) {
            *pptr = (const char *)BIO_ADDRINFO_address(data->addr_iter);
          } else
            if (num == 3) {
              switch (BIO_ADDRINFO_family(data->addr_iter)) {
              case 10:
                ret = 6;
              break;
              case 2:
                ret = 4;
              break;
              case 0:
                ret = data->connect_family;
              break;
              default:
                ret = -1;
              break;
              }
            } else
              if (num == 4) {
                ret = data->connect_mode;
              } else {
                ret = 0;
              }
    } else {
      ret = 0;
    }
  break;
  case 100:
    if (ptr != ((void *)0)) {
      b->init = 1;
      if (num == 0) {
        char * hold_hostname = data->param_hostname;
        char * hold_service = data->param_service;
        data->param_hostname = ((void *)0);
        ret = BIO_parse_hostserv(ptr, &data->param_hostname, &data->param_service, BIO_PARSE_PRIO_HOST);
        CRYPTO_free(hold_hostname, "crypto/bio/bss_conn.c", 487);
        if (hold_service != data->param_service)
          CRYPTO_free(hold_service, "crypto/bio/bss_conn.c", 489);
      } else
        if (num == 1) {
          char * new_service = CRYPTO_strdup(ptr, "crypto/bio/bss_conn.c", 491);
          if (new_service == ((void *)0)) {
            ret = 0;
          } else {
            CRYPTO_free(data->param_service, "crypto/bio/bss_conn.c", 496);
            data->param_service = new_service;
          }
        } else
          if (num == 2) {
            const BIO_ADDR * addr = (const BIO_ADDR *)ptr;
            char * host = BIO_ADDR_hostname_string(addr, 1);
            char * service = BIO_ADDR_service_string(addr, 1);
            ret = host != ((void *)0) && service != ((void *)0);
            if (ret) {
              CRYPTO_free(data->param_hostname, "crypto/bio/bss_conn.c", 506);
              data->param_hostname = host;
              CRYPTO_free(data->param_service, "crypto/bio/bss_conn.c", 508);
              data->param_service = service;
              BIO_ADDRINFO_free(data->addr_first);
              data->addr_first = ((void *)0);
              data->addr_iter = ((void *)0);
            } else {
              CRYPTO_free(host, "crypto/bio/bss_conn.c", 514);
              CRYPTO_free(service, "crypto/bio/bss_conn.c", 515);
            }
          } else
            if (num == 3) {
              data->connect_family = *(int *)ptr;
            } else {
              ret = 0;
            }
    }
  break;
  case 157:
    if ((num != SOCK_STREAM && num != SOCK_DGRAM) || data->state >= 2) {
      ret = 0;
      break;
    }
  data->connect_sock_type = (int)num;
  ret = 1;
  break;
  case 158:
    ret = data->connect_sock_type;
  break;
  case 159:
    if (data->dgram_bio != ((void *)0)) {
      *(BIO * *)ptr = data->dgram_bio;
      ret = 1;
    } else {
      ret = 0;
    }
  break;
  case 46:
  case 93:
    if (data->state != 5)
      conn_state(b, data);
  if (data->state >= 3 && data->addr_iter != ((void *)0) && (dg_addr = BIO_ADDRINFO_address(data->addr_iter)) != ((void *)0)) {
    ret = BIO_ADDR_sockaddr_size(dg_addr);
    if (num == 0 || num > ret)
      num = ret;
    memcpy(ptr, dg_addr, num);
    ret = num;
  } else {
    ret = 0;
  }
  break;
  case 91:
  case 92:
    {
      BIO_POLL_DESCRIPTOR * pd = ptr;
      if (data->state != 5)
        conn_state(b, data);
      if (data->state >= 3) {
        pd->type = 1;
        pd->value.fd = b->num;
      } else {
        ret = 0;
      }
    }
  break;
  case 102:
    if (num != 0)
      data->connect_mode |= 8;
    else
      data->connect_mode &= ~8;
  if (data->dgram_bio != ((void *)0))
    ret = BIO_ctrl(data->dgram_bio, 102, (num), ((void *)0));
  break;
  case 155:
    data->connect_mode = (int)num;
  if (num & 32)
    data->tfo_first = 1;
  else
    data->tfo_first = 0;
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
  case 10:
  case 13:
    ret = 0;
  break;
  case 11:
    break;
  case 12:
    {
      dbio = (BIO *)ptr;
      if (data->param_hostname)
        BIO_ctrl(dbio, 100, 0, (char *)(data->param_hostname));
      if (data->param_service)
        BIO_ctrl(dbio, 100, 1, (char *)(data->param_service));
      BIO_int_ctrl(dbio, 100, 3, data->connect_family);
      BIO_ctrl(dbio, 155, (data->connect_mode), ((void *)0));
      (void)(int)BIO_callback_ctrl(dbio, 14, data->info_callback);
    }
  break;
  case 14:
    ret = 0;
  break;
  case 15:
    {
      BIO_info_cb * * fptr;
      fptr = (BIO_info_cb * *)ptr;
      *fptr = data->info_callback;
    }
  break;
  case 2:
    ret = (b->flags & 2048) != 0;
  break;
  default:
    ret = 0;
  break;
  }
  return ret;
}

c_fn static long conn_callback_ctrl(BIO * b, int cmd, BIO_info_cb * fp) {
  long ret = 1;
  BIO_CONNECT * data;
  data = (BIO_CONNECT *)b->ptr;
  switch (cmd) {
  case 14:
    {
      data->info_callback = fp;
    }
  break;
  default:
    ret = 0;
  break;
  }
  return ret;
}

c_fn static int conn_puts(BIO * bp, const char * str) {
  int ret;
  size_t n = strlen(str);
  if (n > 2147483647)
    return -1;
  ret = conn_write(bp, str, (int)n);
  return ret;
}

c_fn static int conn_gets(BIO * bio, char * buf, int size) {
  BIO_CONNECT * data;
  char * ptr = buf;
  int ret = 0;
  if (buf == ((void *)0)) {
    (ERR_new(), ERR_set_debug("crypto/bio/bss_conn.c", 723, __func__), ERR_set_error)((32), ((258 | ((1 << 18L) | (2 << 18L)))), ((void *)0));
    return -1;
  }
  if (size <= 0) {
    (ERR_new(), ERR_set_debug("crypto/bio/bss_conn.c", 727, __func__), ERR_set_error)((32), (125), ((void *)0));
    return -1;
  }
  *buf = '\x00';
  if (bio == ((void *)0) || bio->ptr == ((void *)0)) {
    (ERR_new(), ERR_set_debug("crypto/bio/bss_conn.c", 733, __func__), ERR_set_error)((32), ((258 | ((1 << 18L) | (2 << 18L)))), ((void *)0));
    return -1;
  }
  data = (BIO_CONNECT *)bio->ptr;
  if (data->state != 5) {
    ret = conn_state(bio, data);
    if (ret <= 0)
      return ret;
  }
  if (data->dgram_bio != ((void *)0)) {
    (ERR_new(), ERR_set_debug("crypto/bio/bss_conn.c", 744, __func__), ERR_set_error)((32), ((257 | ((1 << 18L) | (2 << 18L)))), ((void *)0));
    return -1;
  }
  (*__errno_location()) = 0;
  bio->flags &= ~2048;
  while (size.- > 1) {
    ret = read((bio->num), (ptr), (1));
    BIO_clear_flags(bio, ((1 | 2 | 4) | 8));
    if (ret <= 0) {
      if (BIO_sock_should_retry(ret))
        BIO_set_flags(bio, (1 | 8));
      else
        if (ret == 0)
          bio->flags |= 2048;
      break;
    }
    if (*ptr++ == '\x0a')
      break;
  }
  *ptr = '\x00';
  return ret > 0 || (bio->flags & 2048) != 0 ? (int)(ptr - buf) : ret;
}

c_fn static int conn_sendmmsg(BIO * bio, BIO_MSG * msg, size_t stride, size_t num_msgs, uint64_t flags, size_t * msgs_processed) {
  int ret;
  BIO_CONNECT * data;
  if (bio == ((void *)0)) {
    *msgs_processed = 0;
    (ERR_new(), ERR_set_debug("crypto/bio/bss_conn.c", 780, __func__), ERR_set_error)((32), ((258 | ((1 << 18L) | (2 << 18L)))), ((void *)0));
    return 0;
  }
  data = (BIO_CONNECT *)bio->ptr;
  if (data->state != 5) {
    ret = conn_state(bio, data);
    if (ret <= 0) {
      *msgs_processed = 0;
      return 0;
    }
  }
  if (data->dgram_bio == ((void *)0)) {
    *msgs_processed = 0;
    (ERR_new(), ERR_set_debug("crypto/bio/bss_conn.c", 795, __func__), ERR_set_error)((32), ((257 | ((1 << 18L) | (2 << 18L)))), ((void *)0));
    return 0;
  }
  return BIO_sendmmsg(data->dgram_bio, msg, stride, num_msgs, flags, msgs_processed);
}

c_fn static int conn_recvmmsg(BIO * bio, BIO_MSG * msg, size_t stride, size_t num_msgs, uint64_t flags, size_t * msgs_processed) {
  int ret;
  BIO_CONNECT * data;
  if (bio == ((void *)0)) {
    *msgs_processed = 0;
    (ERR_new(), ERR_set_debug("crypto/bio/bss_conn.c", 811, __func__), ERR_set_error)((32), ((258 | ((1 << 18L) | (2 << 18L)))), ((void *)0));
    return 0;
  }
  data = (BIO_CONNECT *)bio->ptr;
  if (data->state != 5) {
    ret = conn_state(bio, data);
    if (ret <= 0) {
      *msgs_processed = 0;
      return 0;
    }
  }
  if (data->dgram_bio == ((void *)0)) {
    *msgs_processed = 0;
    (ERR_new(), ERR_set_debug("crypto/bio/bss_conn.c", 826, __func__), ERR_set_error)((32), ((257 | ((1 << 18L) | (2 << 18L)))), ((void *)0));
    return 0;
  }
  return BIO_recvmmsg(data->dgram_bio, msg, stride, num_msgs, flags, msgs_processed);
}

c_fn BIO * BIO_new_connect(const char * str) {
  BIO * ret;
  ret = BIO_new(BIO_s_connect());
  if (ret == ((void *)0))
    return ((void *)0);
  if (BIO_ctrl(ret, 100, 0, (char *)(str)))
    return ret;
  BIO_free(ret);
  return ((void *)0);
}

c_tu_end sourceTU

end OpenSSL.CryptoBio.BssConn
