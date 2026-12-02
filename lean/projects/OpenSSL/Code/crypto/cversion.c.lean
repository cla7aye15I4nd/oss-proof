import C99.DSL

set_option maxRecDepth 2000000
set_option maxHeartbeats 0

namespace OpenSSL.Crypto.Cversion

open C99

c_tu_begin sourceTU "crypto/cversion.c"

c_proto const char * OPENSSL_info(int type);

c_global static const char compiler_flags[36] = {
  'c', 'o', 'm', 'p', 'i', 'l', 'e', 'r',
  ':', ' ', 'i', 'n', 'f', 'o', 'r', 'm',
  'a', 't', 'i', 'o', 'n', ' ', 'n', 'o',
  't', ' ', 'a', 'v', 'a', 'i', 'l', 'a',
  'b', 'l', 'e', '\x00'
};

c_fn unsigned long OpenSSL_version_num(void) {
  return ((4 << 28) | (2 << 20) | (0 << 4) | 0L);
}

c_fn unsigned int OPENSSL_version_major(void) {
  return 4;
}

c_fn unsigned int OPENSSL_version_minor(void) {
  return 2;
}

c_fn unsigned int OPENSSL_version_patch(void) {
  return 0;
}

c_fn const char * OPENSSL_version_pre_release(void) {
  return "-dev";
}

c_fn const char * OPENSSL_version_build_metadata(void) {
  return "";
}

c_global extern char ossl_cpu_info_str[];

c_fn const char * OpenSSL_version(int t) {
  switch (t) {
  case 0:
    return "OpenSSL 4.2.0-dev ";
  case 6:
    return "4.2.0";
  case 7:
    return "4.2.0-dev";
  case 2:
    return "built on: Thu Jan  1 00:00:00 1970 UTC";
  case 1:
    return compiler_flags;
  case 3:
    return "platform: linux-x86_64-clang";
  case 4:
    return "OPENSSLDIR: \"/usr/local/ssl\"";
  case 8:
    return "MODULESDIR: \"/usr/local/lib64/ossl-modules\"";
  case 9:
    if (OPENSSL_info(1008) != ((void *)0))
      return ossl_cpu_info_str;
    else
      return "CPUINFO: N/A";
  case 10:
    return "OSSL_WINCTX: Undefined";
  case 5:
    return "ENGINESDIR: N/A";
  }
  return "not available";
}

c_tu_end sourceTU

end OpenSSL.Crypto.Cversion
