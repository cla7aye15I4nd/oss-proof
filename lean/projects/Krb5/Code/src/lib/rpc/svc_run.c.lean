import C99.DSL

set_option maxRecDepth 2000000
set_option maxHeartbeats 0

namespace Krb5.LibRpc.SvcRun

open C99

c_tu_begin sourceTU "src/lib/rpc/svc_run.c"

c_typedef long __time_t;

c_typedef long __suseconds_t;

c_struct timeval {
  __time_t tv_sec;
  __suseconds_t tv_usec;
};

c_typedef long __fd_mask;

c_typedef struct {
  __fd_mask __fds_bits[16];
} fd_set;

c_proto extern int select(int __nfds, fd_set * __readfds, fd_set * __writefds, fd_set * __exceptfds, struct timeval * __timeout);

c_pp "extern void perror(const char *) __attribute__((cold));"
c_proto extern void perror(const char * __s);

c_global extern int gssrpc_svc_maxfd;

c_global extern fd_set gssrpc_svc_fdset;

c_global extern int gssrpc_svc_maxfd;

c_proto extern void gssrpc_svc_getreqset(fd_set * arg0);

c_proto extern void gssrpc_svc_run(void);

c_pp "extern int * __errno_location(void) __attribute__((nothrow, const));"
c_proto extern int * __errno_location(void);

c_global extern int gssrpc_svc_maxfd;

c_fn void gssrpc_svc_run(void) {
  fd_set readfds;
  for (; ; ) {
    readfds = gssrpc_svc_fdset;
    switch (select(gssrpc_svc_maxfd + 1, &readfds, (fd_set *)0, (fd_set *)0, (struct timeval *)0)) {
    case -1:
      if ((*__errno_location()) == 4) {
        continue;
      }
    perror("svc_run: - select failed");
    return;
    case 0:
      continue;
    default:
      gssrpc_svc_getreqset(&readfds);
    }
  }
}

c_tu_end sourceTU

end Krb5.LibRpc.SvcRun
