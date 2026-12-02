import C99.DSL

set_option maxRecDepth 2000000
set_option maxHeartbeats 0

namespace Libssh2.Global

open C99

c_tu_begin sourceTU "src/global.c"

c_proto int libssh2_init(int flags);

c_proto void libssh2_exit(void);

c_proto void ssh2_crypto_init(void);

c_proto void ssh2_init_if_needed(void);

c_global static int ssh2_s_initialized = 0;

c_global static int ssh2_s_init_flags = 0;

c_fn int libssh2_init(int flags) {
  if (ssh2_s_initialized == 2147483647)
    return (-41);
  if (ssh2_s_initialized == 0 && !(flags & 1))
    ssh2_crypto_init();
  ssh2_s_initialized++;
  ssh2_s_init_flags |= flags;
  return 0;
}

c_fn void libssh2_exit(void) {
  if (ssh2_s_initialized <= 0)
    return;
  ssh2_s_initialized.-;
  if (ssh2_s_initialized == 0 && !(ssh2_s_init_flags & 1))
    do {
    } while (0);
}

c_fn void ssh2_init_if_needed(void) {
  if (ssh2_s_initialized == 0)
    (void)libssh2_init(0);
}

c_tu_end sourceTU

end Libssh2.Global
