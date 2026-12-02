import C99.DSL

set_option maxRecDepth 2000000
set_option maxHeartbeats 0

namespace OpenSSL.SslRio.RioNotifier

open C99

c_tu_begin sourceTU "ssl/rio/rio_notifier.c"


c_typedef unsigned long size_t;

c_typedef long __ssize_t;

c_typedef __ssize_t ssize_t;

c_typedef ssize_t ossl_ssize_t;

c_proto extern ssize_t read(int __fd, void * __buf, size_t __nbytes);

c_proto extern ssize_t write(int __fd, const void * __buf, size_t __n);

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

c_pp "extern int socketpair(int, int, int, int *) __attribute__((nothrow));"
c_proto extern int socketpair(int __domain, int __type, int __protocol, int * __fds);

c_pp "extern int * __errno_location(void) __attribute__((nothrow, const));"
c_proto extern int * __errno_location(void);

c_proto int BIO_fd_non_fatal_error(int error);

c_proto int BIO_set_tcp_ndelay(int sock, int turn_on);

c_proto int BIO_closesocket(int sock);

c_proto void ERR_new(void);

c_proto void ERR_set_debug(const char * file, int line, const char * func);

c_proto void ERR_set_error(int lib, int reason, const char * fmt, ...);

c_struct rio_notifier_st {
  int rfd;
  int wfd;
};

c_typedef struct rio_notifier_st RIO_NOTIFIER;

c_fn static int set_cloexec(int fd) {
  return 1;
}

c_fn int ossl_rio_notifier_init(RIO_NOTIFIER * nfy) {
  int fds[2];
  int domain = 2;
  int type = SOCK_STREAM;
  type |= SOCK_CLOEXEC;
  type |= SOCK_NONBLOCK;
  domain = 1;
  if (socketpair(domain, type, 0, fds) < 0) {
    (ERR_new(), ERR_set_debug("ssl/rio/rio_notifier.c", 301, __func__), ERR_set_error)(2, (*__errno_location()), "calling socketpair()");
    return 0;
  }
  if (!set_cloexec(fds[0]) || !set_cloexec(fds[1])) {
    (ERR_new(), ERR_set_debug("ssl/rio/rio_notifier.c", 307, __func__), ERR_set_error)(2, (*__errno_location()), "calling set_cloexec()");
    goto err;
  }
  if (domain == 2 && !BIO_set_tcp_ndelay(fds[1], 1)) {
    (ERR_new(), ERR_set_debug("ssl/rio/rio_notifier.c", 321, __func__), ERR_set_error)(2, (*__errno_location()), "calling BIO_set_tcp_ndelay()");
    goto err;
  }
  nfy->rfd = fds[0];
  nfy->wfd = fds[1];
  return 1;
  err:
  BIO_closesocket(fds[1]);
  BIO_closesocket(fds[0]);
  return 0;
}

c_fn void ossl_rio_notifier_cleanup(RIO_NOTIFIER * nfy) {
  if (nfy->rfd < 0)
    return;
  BIO_closesocket(nfy->wfd);
  BIO_closesocket(nfy->rfd);
  nfy->rfd = nfy->wfd = -1;
}

c_fn int ossl_rio_notifier_signal(RIO_NOTIFIER * nfy) {
  static const unsigned char ch = 0;
  ossl_ssize_t wr;
  do
    wr = write((nfy->wfd), ((void *)&ch), ((sizeof((ch)))));
  while (wr < 0 && ((*__errno_location()) == 4));
  return 1;
}

c_fn int ossl_rio_notifier_unsignal(RIO_NOTIFIER * nfy) {
  unsigned char buf[16];
  ossl_ssize_t rd;
  do
    rd = read((nfy->rfd), ((void *)buf), ((sizeof((buf)))));
  while (rd == (sizeof((buf))) || (rd < 0 && ((*__errno_location()) == 4)));
  if (rd < 0 && !BIO_fd_non_fatal_error((*__errno_location())))
    return 0;
  return 1;
}

c_tu_end sourceTU

end OpenSSL.SslRio.RioNotifier
