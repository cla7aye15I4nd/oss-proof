import C99.DSL

set_option maxRecDepth 2000000
set_option maxHeartbeats 0

namespace Libunistring.LibGlthread.Once

open C99

c_tu_begin sourceTU "lib/glthread/once.c"

c_typedef int pthread_once_t;

c_pp "extern int pthread_once(pthread_once_t *, void (*)(void)) __attribute__((nonnull(1, 2)));"
c_proto extern int pthread_once(pthread_once_t * __once_control, void (*__init_routine)(void));

c_proto extern int libunistring_glthread_once_multithreaded(pthread_once_t * once_control, void (*init_function)(void));

c_proto extern int libunistring_glthread_once_singlethreaded(pthread_once_t * once_control);

c_global static const pthread_once_t fresh_once = 0;

c_fn int libunistring_glthread_once_singlethreaded(pthread_once_t * once_control) {
  char * firstbyte = (char *)once_control;
  if (*firstbyte == *(const char *)&fresh_once) {
    *firstbyte = ~*(const char *)&fresh_once;
    return 1;
  } else
    return 0;
}

c_fn int libunistring_glthread_once_multithreaded(pthread_once_t * once_control, void (*init_function)(void)) {
  int err = pthread_once(once_control, init_function);
  if (err == 38) {
    if (libunistring_glthread_once_singlethreaded(once_control))
      init_function();
    return 0;
  }
  return err;
}

c_tu_end sourceTU

end Libunistring.LibGlthread.Once
