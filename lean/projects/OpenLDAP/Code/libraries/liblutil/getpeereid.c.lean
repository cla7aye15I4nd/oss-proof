import C99.DSL

set_option maxRecDepth 2000000
set_option maxHeartbeats 0

namespace OpenLDAP.Liblutil.Getpeereid

open C99

c_tu_begin sourceTU "libraries/liblutil/getpeereid.c"

c_typedef unsigned int __uid_t;

c_typedef unsigned int __gid_t;

c_typedef int __pid_t;

c_typedef unsigned int __socklen_t;

c_typedef __gid_t gid_t;

c_typedef __uid_t uid_t;

c_typedef __pid_t pid_t;

c_typedef __socklen_t socklen_t;

c_struct ucred {
  pid_t pid;
  uid_t uid;
  gid_t gid;
};

c_pp "extern int getsockopt(int, int, int, void *restrict, socklen_t *restrict) __attribute__((nothrow));"
c_proto extern int getsockopt(int __fd, int __level, int __optname, void * __optval, socklen_t * __optlen);

c_proto extern int lutil_getpeereid(int s, uid_t * arg1, gid_t * arg2);

c_fn int lutil_getpeereid(int s, uid_t * euid, gid_t * egid) {
  struct ucred peercred;
  socklen_t peercredlen = (sizeof(peercred));
  if ((getsockopt(s, 1, 17, (void *)&peercred, &peercredlen) == 0) && (peercredlen == (sizeof(peercred)))) {
    *euid = peercred.uid;
    *egid = peercred.gid;
    return 0;
  }
  return -1;
}

c_tu_end sourceTU

end OpenLDAP.Liblutil.Getpeereid
