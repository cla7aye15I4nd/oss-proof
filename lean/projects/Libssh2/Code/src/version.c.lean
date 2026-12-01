import Libssh2.Code.include.«libssh2.h»
import Libssh2.Contract

/-! Version, crypto-engine, and build-option queries from libssh2 v1.11.2_DEV (`src/version.c`).
Copyright (C) Daniel Stenberg, BSD-3-Clause license in `patches/LIBSSH2-LICENSE`. -/

namespace Libssh2.Version

open C99 Machine

c_spec_lib C99.Spec
c_spec_pred version_result [m'] := Libssh2.Spec.VersionResult
c_spec_pred build_options_result [m'] := Libssh2.Spec.BuildOptionsResult

c_tu_begin versionTU "src/version.c"
c_include "libssh2.h"

c_fn const char *libssh2_version(int req_version_num)
  requires true;
  ensures version_result(req_version_num, ret);
{
  if (req_version_num <= 0x010b01) {
    return "1.11.2_DEV";
  }
  return ((void *)0);
}

c_fn libssh2_crypto_engine_t libssh2_crypto_engine(void)
  requires true;
  ensures ret == 1;
{
  return libssh2_openssl;
}

c_global static const char *ssh2_build_options =
  "crypto:OpenSSL MD5:off MD5-PEM:off RIPEMD160:off DSA:off RSA:on RSA-SHA1:off ECDSA:on ED25519:on ML-KEM:off AES-GCM:on AES-CTR:on AES-CBC:on BLOWFISH:off RC4:off CAST:off 3DES:off KEX-SHA1:off MAC-SHA1:off deprecated-APIs:on zlib:off agent:Unix debug-logging:off";

c_fn const char *libssh2_build_options(void)
  requires true;
  ensures build_options_result(ret);
{
  return ssh2_build_options;
}

c_tu_end versionTU

end Libssh2.Version
