import C99.DSL

set_option maxRecDepth 2000000
set_option maxHeartbeats 0

namespace OpenSSL.Crypto.Info

open C99

c_tu_begin sourceTU "crypto/info.c"

c_include "stdarg.h"


c_fwd struct __va_list_tag;

c_typedef unsigned long size_t;

c_typedef int pthread_once_t;

c_pp "extern char * getenv(const char *) __attribute__((nothrow, nonnull(1)));"
c_proto extern char * getenv(const char * __name);

c_pp "extern int vsnprintf(char *restrict, size_t, const char *restrict, __builtin_va_list ) __attribute__((nothrow));"
c_proto extern int vsnprintf(char * __s, size_t __maxlen, const char * __format, va_list __arg);

c_proto size_t OPENSSL_strlcat(char * dst, const char * src, size_t siz);

c_typedef pthread_once_t CRYPTO_ONCE;

c_proto int CRYPTO_THREAD_run_once(CRYPTO_ONCE * once, void (*init)(void));

c_pp "extern unsigned long strlen(const char *) __attribute__((nothrow, pure, nonnull(1)));"
c_proto extern unsigned long strlen(const char * __s);

c_proto const char * ossl_get_openssldir(void);

c_proto const char * ossl_get_modulesdir(void);

c_proto const char * ossl_get_wininstallcontext(void);

c_global extern unsigned int OPENSSL_ia32cap_P[];

c_global extern char ossl_cpu_info_str[];

c_global static char * seed_sources = ((void *)0);

c_global char ossl_cpu_info_str[256] = "";

c_global static CRYPTO_ONCE init_info = 0;

c_pp "__attribute__((unused))"
c_fn static void cpu_info_append(const char * fmt, ...) {
  size_t off = strlen(ossl_cpu_info_str);
  va_list args;
  if (off >= (sizeof((ossl_cpu_info_str))))
    return;
  __builtin_va_start(args, fmt);
  (void)vsnprintf(ossl_cpu_info_str + off, (sizeof((ossl_cpu_info_str))) - off, fmt, args);
  __builtin_va_end(args);
}

c_proto static int init_info_strings(void);

c_global static int init_info_strings_ossl_ret_ = 0;

c_fn static void init_info_strings_ossl_(void) {
  init_info_strings_ossl_ret_ = init_info_strings();
}

c_fn static int init_info_strings(void) {
  const char * env;
  cpu_info_append("CPUINFO: OPENSSL_ia32cap=0x%.16llx:0x%.16llx:0x%.16llx:0x%.16llx:0x%.16llx", (unsigned long long)OPENSSL_ia32cap_P[0] | (unsigned long long)OPENSSL_ia32cap_P[1] << 32, (unsigned long long)OPENSSL_ia32cap_P[2] | (unsigned long long)OPENSSL_ia32cap_P[3] << 32, (unsigned long long)OPENSSL_ia32cap_P[4] | (unsigned long long)OPENSSL_ia32cap_P[5] << 32, (unsigned long long)OPENSSL_ia32cap_P[6] | (unsigned long long)OPENSSL_ia32cap_P[7] << 32, (unsigned long long)OPENSSL_ia32cap_P[8] | (unsigned long long)OPENSSL_ia32cap_P[9] << 32);
  if ((env = getenv("OPENSSL_ia32cap")) != ((void *)0))
    cpu_info_append(" env:%s", env);
  {
    static char seeds[512] = "";
    do {
      if (seeds[0] != '\x00')
        OPENSSL_strlcat(seeds, " ", (sizeof((seeds))));
      OPENSSL_strlcat(seeds, "os-specific", (sizeof((seeds))));
    } while (0);
    seed_sources = seeds;
  }
  return 1;
}

c_fn const char * OPENSSL_info(int t) {
  (void)(CRYPTO_THREAD_run_once(&init_info, init_info_strings_ossl_) ? init_info_strings_ossl_ret_ : 0);
  switch (t) {
  case 1001:
    return ossl_get_openssldir();
  case 1002:
    return ((void *)0);
  case 1003:
    return ossl_get_modulesdir();
  case 1004:
    return ".so";
  case 1005:
    return "/";
  case 1006:
    {
      static const char list_sep[2] = { ':', '\x00' };
      return list_sep;
    }
  case 1007:
    return seed_sources;
  case 1008:
    if (ossl_cpu_info_str[0] != '\x00')
      return ossl_cpu_info_str + strlen("CPUINFO: ");
  break;
  case 1009:
    return ossl_get_wininstallcontext();
  default:
    break;
  }
  return ((void *)0);
}

c_tu_end sourceTU

end OpenSSL.Crypto.Info
