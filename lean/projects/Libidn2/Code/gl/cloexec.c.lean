import C99.DSL

set_option maxRecDepth 2000000
set_option maxHeartbeats 0

namespace Libidn2.Gl.Cloexec

open C99

c_tu_begin sourceTU "gl/cloexec.c"

c_proto int set_cloexec_flag(int desc, _Bool value);

c_proto int dup_cloexec(int fd);

c_proto int rpl_fcntl(int fd, int action, ...);

c_fn int set_cloexec_flag(int desc, _Bool value) {
  int flags = rpl_fcntl(desc, 1, 0);
  if (0 <= flags) {
    int newflags = (value ? flags | 1 : flags & ~1);
    if (flags == newflags || rpl_fcntl(desc, 2, newflags) != -1)
      return 0;
  }
  return -1;
}

c_fn int dup_cloexec(int fd) {
  return rpl_fcntl(fd, 1030, 0);
}

c_tu_end sourceTU

end Libidn2.Gl.Cloexec
