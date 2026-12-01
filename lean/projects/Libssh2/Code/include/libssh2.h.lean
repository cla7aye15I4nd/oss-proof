import C99.DSL

/-! The part of the libssh2 public ABI used by `src/version.c`.
BSD-3-Clause license in `patches/LIBSSH2-LICENSE`. -/

namespace Libssh2.Version

open C99

c_header_begin versionABI "include/libssh2.h"

c_typedef enum {
  libssh2_no_crypto = 0,
  libssh2_openssl,
  libssh2_gcrypt,
  libssh2_mbedtls,
  libssh2_wincng,
  libssh2_os400qc3
} libssh2_crypto_engine_t;

c_header_end versionABI

end Libssh2.Version
