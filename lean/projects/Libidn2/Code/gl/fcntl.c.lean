import C99.DSL

set_option maxRecDepth 2000000
set_option maxHeartbeats 0

namespace Libidn2.Gl.Fcntl

open C99

c_tu_begin sourceTU "gl/fcntl.c"

c_include "stdarg.h"

c_proto extern int fcntl(int __fd, int __cmd, ...);

c_proto int rpl_fcntl(int fd, int action, ...);

c_pp "extern int * __errno_location(void) __attribute__((nothrow, const));"
c_proto extern int * __errno_location(void);

c_fwd struct __va_list_tag;

c_proto extern int close(int __fd);

c_proto static int rpl_fcntl_DUPFD(int fd, int target);

c_proto static int rpl_fcntl_DUPFD_CLOEXEC(int fd, int target);

c_fn int rpl_fcntl(int fd, int action, ...) {
  va_list arg;
  __builtin_va_start(arg, action);
  int result = -1;
  switch (action) {
  case 0:
    {
      int target = va_arg(arg, int);
      result = rpl_fcntl_DUPFD(fd, target);
      break;
    }
  case 1030:
    {
      int target = va_arg(arg, int);
      result = rpl_fcntl_DUPFD_CLOEXEC(fd, target);
      break;
    }
  default:
    {
      switch (action) {
      case 1:
      case 3:
      case 1025:
      case 9:
      case 1032:
      case 1034:
      case 11:
        result = fcntl(fd, action);
      break;
      case 1033:
      case 0:
      case 1030:
      case 1026:
      case 2:
      case 4:
      case 1024:
      case 8:
      case 1031:
      case 10:
        {
          int x = va_arg(arg, int);
          result = fcntl(fd, action, x);
        }
      break;
      default:
        {
          void * p = va_arg(arg, void *);
          result = fcntl(fd, action, p);
        }
      break;
      }
      break;
    }
  }
  __builtin_va_end(arg);
  return result;
}

c_fn static int rpl_fcntl_DUPFD(int fd, int target) {
  int result;
  result = fcntl(fd, 0, target);
  return result;
}

c_fn static int rpl_fcntl_DUPFD_CLOEXEC(int fd, int target) {
  int result;
  static int have_dupfd_cloexec = 0 ? -1 : 0;
  if (0 <= have_dupfd_cloexec) {
    result = fcntl(fd, 1030, target);
    if (0 <= result || (*__errno_location()) != 22) {
      have_dupfd_cloexec = 1;
    } else {
      result = rpl_fcntl_DUPFD(fd, target);
      if (result >= 0)
        have_dupfd_cloexec = -1;
    }
  } else
    result = rpl_fcntl_DUPFD(fd, target);
  if (0 <= result && have_dupfd_cloexec == -1) {
    int flags = fcntl(result, 1);
    if (flags < 0 || fcntl(result, 2, flags | 1) == -1) {
      int saved_errno = (*__errno_location());
      close(result);
      (*__errno_location()) = saved_errno;
      result = -1;
    }
  }
  return result;
}

c_tu_end sourceTU

end Libidn2.Gl.Fcntl
