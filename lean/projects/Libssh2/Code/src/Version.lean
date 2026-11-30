-- upstream-unit: libssh2 src/version.c
import C99.DSL.Code
import C99.DSL

set_option maxRecDepth 2000000
set_option maxHeartbeats 0

namespace Libssh2.Code.src.Version

open C99

c_tu_begin sourceTU "version.c"

c_typedef enum { libssh2_no_crypto = 0, libssh2_openssl, libssh2_gcrypt, libssh2_mbedtls, libssh2_wincng, libssh2_os400qc3 } libssh2_crypto_engine_t;

#[unproved]
c_fn const char * libssh2_version(int req_version_num) {
  if (req_version_num <= 68353)
    return "1.11.2_DEV";
  return ((void *)0);
}

abbrev «libssh2_version» := sourceTU_fn_libssh2_version

#[unproved]
c_fn libssh2_crypto_engine_t libssh2_crypto_engine(void) {
  return libssh2_openssl;
}

abbrev «libssh2_crypto_engine» := sourceTU_fn_libssh2_crypto_engine

c_global static const char * ssh2_build_options = "crypto:OpenSSL MD5:off MD5-PEM:off RIPEMD160:off DSA:off RSA:on RSA-SHA1:off ECDSA:on ED25519:on ML-KEM:on AES-GCM:on AES-CTR:on AES-CBC:on BLOWFISH:off RC4:off CAST:off 3DES:off KEX-SHA1:off MAC-SHA1:off deprecated-APIs:on zlib:on agent:Unix debug-logging:off";

#[unproved]
c_fn const char * libssh2_build_options(void) {
  return ssh2_build_options;
}

abbrev «libssh2_build_options» := sourceTU_fn_libssh2_build_options

c_tu_end sourceTU

end Libssh2.Code.src.Version
