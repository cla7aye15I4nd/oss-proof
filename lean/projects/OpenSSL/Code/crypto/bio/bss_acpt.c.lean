import C99.DSL

set_option maxRecDepth 2000000
set_option maxHeartbeats 0

namespace OpenSSL.CryptoBio.BssAcpt

open C99

c_tu_begin sourceTU "crypto/bio/bss_acpt.c"


c_typedef unsigned long size_t;

c_typedef unsigned char __uint8_t;

c_typedef unsigned short __uint16_t;

c_typedef unsigned int __uint32_t;

c_typedef unsigned long __uint64_t;

c_typedef unsigned int __socklen_t;

c_pp "extern int * __errno_location(void) __attribute__((nothrow, const));"
c_proto extern int * __errno_location(void);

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

c_typedef __socklen_t socklen_t;

c_proto extern int close(int __fd);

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

c_proto void BIO_clear_flags(BIO * b, int flags);

c_typedef long (*BIO_callback_fn)(BIO *, int, const char *, int, long, long);

c_proto extern BIO_callback_fn BIO_get_callback(const BIO * b);

c_proto extern void BIO_set_callback(BIO * b, BIO_callback_fn callback);

c_typedef long (*BIO_callback_fn_ex)(BIO *, int, const char *, size_t, int, long, int, size_t *);

c_proto BIO_callback_fn_ex BIO_get_callback_ex(const BIO * b);

c_proto void BIO_set_callback_ex(BIO * b, BIO_callback_fn_ex callback);

c_proto char * BIO_get_callback_arg(const BIO * b);

c_proto void BIO_set_callback_arg(BIO * b, char * arg);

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

c_proto int BIO_read(BIO * b, void * data, int dlen);

c_proto int BIO_write(BIO * b, const void * data, int dlen);

c_proto long BIO_ctrl(BIO * bp, int cmd, long larg, void * parg);

c_proto BIO * BIO_push(BIO * b, BIO * append);

c_proto void BIO_free_all(BIO * a);

c_proto BIO * BIO_dup_chain(BIO * in);

c_proto const BIO_METHOD * BIO_s_accept(void);

c_proto int BIO_sock_should_retry(int i);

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

c_union BIO_sock_info_u {
  BIO_ADDR * addr;
};

c_enum BIO_sock_info_type { BIO_SOCK_INFO_ADDRESS };

c_proto int BIO_sock_info(int sock, enum BIO_sock_info_type type, union BIO_sock_info_u * info);

c_proto int BIO_socket(int domain, int socktype, int protocol, int options);

c_proto int BIO_listen(int sock, const BIO_ADDR * addr, int options);

c_proto int BIO_accept_ex(int accept_sock, BIO_ADDR * addr, int options);

c_proto int BIO_closesocket(int sock);

c_proto BIO * BIO_new_socket(int sock, int close_flag);

c_proto void BIO_copy_next_retry(BIO * b);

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

c_struct bio_accept_st {
  int state;
  int accept_family;
  int bind_mode;
  int accepted_mode;
  char * param_addr;
  char * param_serv;
  int accept_sock;
  BIO_ADDRINFO * addr_first;
  const BIO_ADDRINFO * addr_iter;
  BIO_ADDR cache_accepting_addr;
  char * cache_accepting_name;
  char * cache_accepting_serv;
  BIO_ADDR cache_peer_addr;
  char * cache_peer_name;
  char * cache_peer_serv;
  BIO * bio_chain;
};

c_typedef struct bio_accept_st BIO_ACCEPT;

c_proto static int acpt_write(BIO * h, const char * buf, int num);

c_proto static int acpt_read(BIO * h, char * buf, int size);

c_proto static int acpt_puts(BIO * h, const char * str);

c_proto static long acpt_ctrl(BIO * h, int cmd, long arg1, void * arg2);

c_proto static int acpt_new(BIO * h);

c_proto static int acpt_free(BIO * data);

c_proto static int acpt_state(BIO * b, BIO_ACCEPT * c);

c_proto static void acpt_close_socket(BIO * data);

c_proto static BIO_ACCEPT * BIO_ACCEPT_new(void);

c_proto static void BIO_ACCEPT_free(BIO_ACCEPT * a);

c_global static const BIO_METHOD methods_acceptp = {
  (13 | 1024 | 256), "socket accept", bwrite_conv, acpt_write, bread_conv, acpt_read, acpt_puts, ((void *)0),
  acpt_ctrl, acpt_new, acpt_free, ((void *)0)
};

c_fn const BIO_METHOD * BIO_s_accept(void) {
  return &methods_acceptp;
}

c_fn static int acpt_new(BIO * bi) {
  BIO_ACCEPT * ba;
  bi->init = 0;
  bi->num = (int)(-1);
  bi->flags = 0;
  if ((ba = BIO_ACCEPT_new()) == ((void *)0))
    return 0;
  bi->ptr = (char *)ba;
  ba->state = 1;
  bi->shutdown = 1;
  return 1;
}

c_fn static BIO_ACCEPT * BIO_ACCEPT_new(void) {
  BIO_ACCEPT * ret;
  if ((ret = CRYPTO_zalloc((sizeof((*ret))), "crypto/bio/bss_acpt.c", 68)) == ((void *)0))
    return ((void *)0);
  ret->accept_family = 256;
  ret->accept_sock = (int)(-1);
  return ret;
}

c_fn static void BIO_ACCEPT_free(BIO_ACCEPT * a) {
  if (a == ((void *)0))
    return;
  CRYPTO_free(a->param_addr, "crypto/bio/bss_acpt.c", 79);
  CRYPTO_free(a->param_serv, "crypto/bio/bss_acpt.c", 80);
  BIO_ADDRINFO_free(a->addr_first);
  CRYPTO_free(a->cache_accepting_name, "crypto/bio/bss_acpt.c", 82);
  CRYPTO_free(a->cache_accepting_serv, "crypto/bio/bss_acpt.c", 83);
  CRYPTO_free(a->cache_peer_name, "crypto/bio/bss_acpt.c", 84);
  CRYPTO_free(a->cache_peer_serv, "crypto/bio/bss_acpt.c", 85);
  BIO_free_all(a->bio_chain);
  CRYPTO_free(a, "crypto/bio/bss_acpt.c", 87);
}

c_fn static void acpt_close_socket(BIO * bio) {
  BIO_ACCEPT * c;
  c = (BIO_ACCEPT *)bio->ptr;
  if (c->accept_sock != (int)(-1)) {
    shutdown(c->accept_sock, 2);
    close(c->accept_sock);
    c->accept_sock = (int)(-1);
    bio->num = (int)(-1);
  }
}

c_fn static int acpt_free(BIO * a) {
  BIO_ACCEPT * data;
  if (a == ((void *)0))
    return 0;
  data = (BIO_ACCEPT *)a->ptr;
  if (a->shutdown) {
    acpt_close_socket(a);
    a->flags = 0;
    a->init = 0;
  }
  BIO_ACCEPT_free(data);
  a->ptr = ((void *)0);
  return 1;
}

c_fn static int acpt_state(BIO * b, BIO_ACCEPT * c) {
  BIO * bio = ((void *)0);
  BIO * dbio;
  int s = -1;
  int ret = -1;
  for (; ; ) {
    switch (c->state) {
    case 1:
      if (c->param_addr == ((void *)0) && c->param_serv == ((void *)0)) {
        (ERR_new(), ERR_set_debug("crypto/bio/bss_acpt.c", 130, __func__), ERR_set_error)(32, 143, "hostname=%s, service=%s", c->param_addr, c->param_serv);
        goto exit_loop;
      }
    CRYPTO_free(c->cache_accepting_name, "crypto/bio/bss_acpt.c", 141);
    c->cache_accepting_name = ((void *)0);
    CRYPTO_free(c->cache_accepting_serv, "crypto/bio/bss_acpt.c", 143);
    c->cache_accepting_serv = ((void *)0);
    CRYPTO_free(c->cache_peer_name, "crypto/bio/bss_acpt.c", 145);
    c->cache_peer_name = ((void *)0);
    CRYPTO_free(c->cache_peer_serv, "crypto/bio/bss_acpt.c", 147);
    c->cache_peer_serv = ((void *)0);
    c->state = 2;
    break;
    case 2:
      {
        int family = 0;
        switch (c->accept_family) {
        case 6:
          if (1) {
            family = 10;
          } else {
            (ERR_new(), ERR_set_debug("crypto/bio/bss_acpt.c", 165, __func__), ERR_set_error)((32), (145), ((void *)0));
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
          (ERR_new(), ERR_set_debug("crypto/bio/bss_acpt.c", 176, __func__), ERR_set_error)((32), (146), ((void *)0));
        goto exit_loop;
        }
        if (BIO_lookup(c->param_addr, c->param_serv, BIO_LOOKUP_SERVER, family, SOCK_STREAM, &c->addr_first) == 0)
          goto exit_loop;
      }
    if (c->addr_first == ((void *)0)) {
      (ERR_new(), ERR_set_debug("crypto/bio/bss_acpt.c", 185, __func__), ERR_set_error)((32), (142), ((void *)0));
      goto exit_loop;
    }
    c->addr_iter = c->addr_first;
    c->state = 3;
    break;
    case 3:
      ERR_set_mark();
    s = BIO_socket(BIO_ADDRINFO_family(c->addr_iter), BIO_ADDRINFO_socktype(c->addr_iter), BIO_ADDRINFO_protocol(c->addr_iter), 0);
    if (s == (int)(-1)) {
      if ((c->addr_iter = BIO_ADDRINFO_next(c->addr_iter)) != ((void *)0)) {
        ERR_pop_to_mark();
        break;
      }
      ERR_clear_last_mark();
      (ERR_new(), ERR_set_debug("crypto/bio/bss_acpt.c", 206, __func__), ERR_set_error)(2, (*__errno_location()), "calling socket(%s, %s)", c->param_addr, c->param_serv);
      (ERR_new(), ERR_set_debug("crypto/bio/bss_acpt.c", 209, __func__), ERR_set_error)((32), (118), ((void *)0));
      goto exit_loop;
    }
    c->accept_sock = s;
    b->num = s;
    c->state = 4;
    s = -1;
    break;
    case 4:
      {
        if (!BIO_listen(c->accept_sock, BIO_ADDRINFO_address(c->addr_iter), c->bind_mode)) {
          BIO_closesocket(c->accept_sock);
          c->accept_sock = (int)(-1);
          b->num = (int)(-1);
          goto exit_loop;
        }
      }
    {
      union BIO_sock_info_u info;
      info.addr = &c->cache_accepting_addr;
      if (!BIO_sock_info(c->accept_sock, BIO_SOCK_INFO_ADDRESS, &info)) {
        BIO_closesocket(c->accept_sock);
        c->accept_sock = (int)(-1);
        b->num = (int)(-1);
        goto exit_loop;
      }
    }
    CRYPTO_free(c->cache_accepting_name, "crypto/bio/bss_acpt.c", 243);
    CRYPTO_free(c->cache_accepting_serv, "crypto/bio/bss_acpt.c", 244);
    c->cache_accepting_name = BIO_ADDR_hostname_string(&c->cache_accepting_addr, 1);
    c->cache_accepting_serv = BIO_ADDR_service_string(&c->cache_accepting_addr, 1);
    c->state = 5;
    s = -1;
    ret = 1;
    goto end;
    case 5:
      if (b->next_bio != ((void *)0)) {
        c->state = 6;
        break;
      }
    BIO_clear_flags(b, ((1 | 2 | 4) | 8));
    b->retry_reason = 0;
    CRYPTO_free(c->cache_peer_name, "crypto/bio/bss_acpt.c", 260);
    c->cache_peer_name = ((void *)0);
    CRYPTO_free(c->cache_peer_serv, "crypto/bio/bss_acpt.c", 262);
    c->cache_peer_serv = ((void *)0);
    s = BIO_accept_ex(c->accept_sock, &c->cache_peer_addr, c->accepted_mode);
    if (s < 0) {
      if (BIO_sock_should_retry(s)) {
        BIO_set_flags(b, (4 | 8));
        b->retry_reason = 3;
        goto end;
      }
    }
    if (s < 0) {
      ret = s;
      goto exit_loop;
    }
    bio = BIO_new_socket(s, 1);
    if (bio == ((void *)0))
      goto exit_loop;
    BIO_set_callback_ex(bio, BIO_get_callback_ex(b));
    BIO_set_callback(bio, BIO_get_callback(b));
    BIO_set_callback_arg(bio, BIO_get_callback_arg(b));
    if (c->bio_chain != ((void *)0)) {
      if ((dbio = BIO_dup_chain(c->bio_chain)) == ((void *)0))
        goto exit_loop;
      if (!BIO_push(dbio, bio))
        goto exit_loop;
      bio = dbio;
    }
    if (BIO_push(b, bio) == ((void *)0))
      goto exit_loop;
    c->cache_peer_name = BIO_ADDR_hostname_string(&c->cache_peer_addr, 1);
    c->cache_peer_serv = BIO_ADDR_service_string(&c->cache_peer_addr, 1);
    c->state = 6;
    bio = ((void *)0);
    ret = 1;
    goto end;
    case 6:
      if (b->next_bio == ((void *)0)) {
        c->state = 5;
        break;
      }
    ret = 1;
    goto end;
    default:
      ret = 0;
    goto end;
    }
  }
  exit_loop:
  if (bio != ((void *)0))
    BIO_free(bio);
  else
    if (s >= 0)
      BIO_closesocket(s);
  end:
  return ret;
}

c_fn static int acpt_read(BIO * b, char * out, int outl) {
  int ret = 0;
  BIO_ACCEPT * data;
  BIO_clear_flags(b, ((1 | 2 | 4) | 8));
  data = (BIO_ACCEPT *)b->ptr;
  while (b->next_bio == ((void *)0)) {
    ret = acpt_state(b, data);
    if (ret <= 0)
      return ret;
  }
  ret = BIO_read(b->next_bio, out, outl);
  BIO_copy_next_retry(b);
  return ret;
}

c_fn static int acpt_write(BIO * b, const char * in, int inl) {
  int ret;
  BIO_ACCEPT * data;
  BIO_clear_flags(b, ((1 | 2 | 4) | 8));
  data = (BIO_ACCEPT *)b->ptr;
  while (b->next_bio == ((void *)0)) {
    ret = acpt_state(b, data);
    if (ret <= 0)
      return ret;
  }
  ret = BIO_write(b->next_bio, in, inl);
  BIO_copy_next_retry(b);
  return ret;
}

c_fn static long acpt_ctrl(BIO * b, int cmd, long num, void * ptr) {
  int * ip;
  long ret = 1;
  BIO_ACCEPT * data;
  char * * pp;
  data = (BIO_ACCEPT *)b->ptr;
  switch (cmd) {
  case 1:
    ret = 0;
  data->state = 1;
  acpt_close_socket(b);
  BIO_ADDRINFO_free(data->addr_first);
  data->addr_first = ((void *)0);
  data->addr_iter = ((void *)0);
  b->flags = 0;
  break;
  case 101:
    ret = (long)acpt_state(b, data);
  break;
  case 118:
    if (ptr != ((void *)0)) {
      if (num == 0) {
        char * hold_addr = data->param_addr;
        char * hold_serv = data->param_serv;
        data->param_addr = ((void *)0);
        ret = BIO_parse_hostserv(ptr, &data->param_addr, &data->param_serv, BIO_PARSE_PRIO_SERV);
        CRYPTO_free(hold_addr, "crypto/bio/bss_acpt.c", 413);
        if (hold_serv != data->param_serv)
          CRYPTO_free(hold_serv, "crypto/bio/bss_acpt.c", 415);
        if (ret > 0)
          b->init = 1;
      } else
        if (num == 1) {
          char * new_serv = CRYPTO_strdup(ptr, "crypto/bio/bss_acpt.c", 419);
          if (new_serv == ((void *)0)) {
            ret = 0;
          } else {
            CRYPTO_free(data->param_serv, "crypto/bio/bss_acpt.c", 424);
            data->param_serv = new_serv;
            b->init = 1;
          }
        } else
          if (num == 2) {
            data->bind_mode |= 8;
          } else
            if (num == 3) {
              if (data->bio_chain != (BIO *)ptr) {
                BIO_free_all(data->bio_chain);
                data->bio_chain = (BIO *)ptr;
              }
            } else
              if (num == 4) {
                data->accept_family = *(int *)ptr;
              } else
                if (num == 5) {
                  data->bind_mode |= 32;
                }
    } else {
      if (num == 2) {
        data->bind_mode &= ~8;
      } else
        if (num == 5) {
          data->bind_mode &= ~32;
        }
    }
  break;
  case 102:
    if (num != 0)
      data->accepted_mode |= 8;
    else
      data->accepted_mode &= ~8;
  break;
  case 104:
    b->num = *((int *)ptr);
  data->accept_sock = b->num;
  data->state = 5;
  b->shutdown = (int)num;
  b->init = 1;
  break;
  case 105:
    if (b->init) {
      ip = (int *)ptr;
      if (ip != ((void *)0))
        *ip = data->accept_sock;
      ret = data->accept_sock;
    } else
      ret = -1;
  break;
  case 124:
    if (b->init) {
      if (num == 0 && ptr != ((void *)0)) {
        pp = (char * *)ptr;
        *pp = data->cache_accepting_name;
      } else
        if (num == 1 && ptr != ((void *)0)) {
          pp = (char * *)ptr;
          *pp = data->cache_accepting_serv;
        } else
          if (num == 2 && ptr != ((void *)0)) {
            pp = (char * *)ptr;
            *pp = data->cache_peer_name;
          } else
            if (num == 3 && ptr != ((void *)0)) {
              pp = (char * *)ptr;
              *pp = data->cache_peer_serv;
            } else
              if (num == 4) {
                switch (BIO_ADDRINFO_family(data->addr_iter)) {
                case 10:
                  ret = 6;
                break;
                case 2:
                  ret = 4;
                break;
                case 0:
                  ret = data->accept_family;
                break;
                default:
                  ret = -1;
                break;
                }
              } else
                ret = -1;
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
  case 131:
    data->bind_mode = (int)num;
  break;
  case 132:
    ret = (long)data->bind_mode;
  break;
  case 12:
    break;
  case 2:
    if (b->next_bio == ((void *)0))
      ret = 0;
    else
      ret = BIO_ctrl(b->next_bio, cmd, num, ptr);
  break;
  default:
    ret = 0;
  break;
  }
  return ret;
}

c_fn static int acpt_puts(BIO * bp, const char * str) {
  int ret;
  size_t n = strlen(str);
  if (n > 2147483647)
    return -1;
  ret = acpt_write(bp, str, (int)n);
  return ret;
}

c_fn BIO * BIO_new_accept(const char * str) {
  BIO * ret;
  ret = BIO_new(BIO_s_accept());
  if (ret == ((void *)0))
    return ((void *)0);
  if (BIO_ctrl(ret, 118, 0, (char *)(str)) > 0)
    return ret;
  BIO_free(ret);
  return ((void *)0);
}

c_tu_end sourceTU

end OpenSSL.CryptoBio.BssAcpt
