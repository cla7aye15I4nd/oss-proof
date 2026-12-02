import C99.DSL

set_option maxRecDepth 2000000
set_option maxHeartbeats 0

namespace OpenLDAP.Liblutil.Lockf

open C99

c_tu_begin sourceTU "libraries/liblutil/lockf.c"

c_typedef long __off_t;

c_proto extern int lockf(int __fd, int __cmd, __off_t __len);

c_proto extern int lutil_lockf(int fd);

c_proto extern int lutil_unlockf(int fd);

c_fn int lutil_lockf(int fd) {
  return lockf(fd, 1, 0);
}

c_fn int lutil_unlockf(int fd) {
  return lockf(fd, 0, 0);
}

c_tu_end sourceTU

end OpenLDAP.Liblutil.Lockf
