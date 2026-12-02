import C99.DSL

set_option maxRecDepth 2000000
set_option maxHeartbeats 0

namespace OpenSSL.Crypto.Getenv

open C99

c_tu_begin sourceTU "crypto/getenv.c"

c_pp "extern char * secure_getenv(const char *) __attribute__((nothrow, nonnull(1)));"
c_proto extern char * secure_getenv(const char * __name);

c_fn char * ossl_safe_getenv(const char * name) {
  return secure_getenv(name);
}

c_tu_end sourceTU

end OpenSSL.Crypto.Getenv
