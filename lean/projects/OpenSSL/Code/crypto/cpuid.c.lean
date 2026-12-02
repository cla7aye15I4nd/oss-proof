import C99.DSL

set_option maxRecDepth 2000000
set_option maxHeartbeats 0

namespace OpenSSL.Crypto.Cpuid

open C99

c_tu_begin sourceTU "crypto/cpuid.c"

c_typedef unsigned long __uint64_t;

c_typedef __uint64_t uint64_t;

c_pp "extern char * getenv(const char *) __attribute__((nothrow, nonnull(1)));"
c_proto extern char * getenv(const char * __name);

c_proto int ossl_ctype_check(int c, unsigned int mask);

c_proto int ossl_tolower(int c);

c_proto int ossl_isdigit(int c);

c_global extern unsigned int OPENSSL_ia32cap_P[];

c_global extern unsigned int OPENSSL_ia32cap_P[10];

c_typedef char variant_char;

c_fn static int todigit(variant_char c) {
  if (ossl_isdigit(c))
    return c - '0';
  else
    if ((ossl_ctype_check((c), 16)))
      return ossl_tolower(c) - 'a' + 10;
  return 16;
}

c_fn static uint64_t ossl_strtouint64(const variant_char * str) {
  uint64_t ret = 0;
  unsigned int digit;
  unsigned int base = 10;
  if (*str == '0') {
    base = 8, str++;
    if (ossl_tolower(*str) == 'x')
      base = 16, str++;
  }
  while ((digit = todigit(*str++)) < base)
    ret = ret * base + digit;
  return ret;
}

c_fn static variant_char * ossl_strchr(const variant_char * str, char srch) {
  variant_char c;
  while ((c = *str)) {
    if (c == srch)
      return (variant_char *)str;
    str++;
  }
  return ((void *)0);
}

c_typedef uint64_t IA32CAP;

c_proto IA32CAP OPENSSL_ia32_cpuid(unsigned int * arg0);

c_fn void OPENSSL_cpuid_setup(void) {
  static int trigger = 0;
  IA32CAP vec;
  const variant_char * env;
  int index = 2;
  if (trigger)
    return;
  trigger = 1;
  if ((env = getenv("OPENSSL_ia32cap")) != ((void *)0)) {
    int off = (env[0] == '~') ? 1 : 0;
    vec = ossl_strtouint64(env + off);
    if (off) {
      IA32CAP mask = vec;
      vec = OPENSSL_ia32_cpuid(OPENSSL_ia32cap_P) & ~mask;
      if (mask & (1 << 24)) {
        vec &= ~((IA32CAP)(1 << 1 | 1 << 11 | 1 << 25 | 1 << 28) << 32);
      }
    } else
      if (env[0] == ':') {
        vec = OPENSSL_ia32_cpuid(OPENSSL_ia32cap_P);
      }
    if ((env = ossl_strchr(env, ':')) != ((void *)0))
      env++;
    for (; index < 10; index += 2) {
      if ((env != ((void *)0)) && (env[0] != '\x00')) {
        if (env[0] != ':') {
          IA32CAP vecx;
          off = (env[0] == '~') ? 1 : 0;
          vecx = ossl_strtouint64(env + off);
          if (off) {
            OPENSSL_ia32cap_P[index] &= ~(unsigned int)vecx;
            OPENSSL_ia32cap_P[index + 1] &= ~(unsigned int)(vecx >> 32);
          } else {
            OPENSSL_ia32cap_P[index] = (unsigned int)vecx;
            OPENSSL_ia32cap_P[index + 1] = (unsigned int)(vecx >> 32);
          }
        }
        if ((env = ossl_strchr(env, ':')) != ((void *)0))
          env++;
      } else {
        OPENSSL_ia32cap_P[index] = 0;
        OPENSSL_ia32cap_P[index + 1] = 0;
      }
    }
    if (!(OPENSSL_ia32cap_P[6] & (1 << 19)))
      OPENSSL_ia32cap_P[9] = 0;
  } else {
    vec = OPENSSL_ia32_cpuid(OPENSSL_ia32cap_P);
  }
  OPENSSL_ia32cap_P[0] = (unsigned int)vec | (1 << 10);
  OPENSSL_ia32cap_P[1] = (unsigned int)(vec >> 32);
}

c_tu_end sourceTU

end OpenSSL.Crypto.Cpuid
