import C99.DSL

set_option maxRecDepth 2000000
set_option maxHeartbeats 0

namespace Libunistring.LibUniwidth.Width

open C99

c_tu_begin sourceTU "lib/uniwidth/width.c"


c_typedef unsigned long size_t;

c_typedef unsigned int __uint32_t;

c_typedef __uint32_t uint32_t;

c_typedef uint32_t ucs4_t;

c_pp "extern int uc_width(ucs4_t, const char *) __attribute__((pure));"
c_proto extern int uc_width(ucs4_t uc, const char * encoding);

c_pp "extern int memcmp(const void *, const void *, size_t) __attribute__((nothrow, pure, nonnull(1, 2)));"
c_proto extern int memcmp(const void * __s1, const void * __s2, size_t __n);

c_pp "extern int strcmp(const char *, const char *) __attribute__((nothrow, pure, nonnull(1, 2)));"
c_proto extern int strcmp(const char * __s1, const char * __s2);

c_pp "extern unsigned long strlen(const char *) __attribute__((nothrow, pure, nonnull(1)));"
c_proto extern unsigned long strlen(const char * __s);

c_pp "inline"
c_fn _Bool libunistring_memeq(const void * __s1, const void * __s2, size_t __n) {
  return !memcmp(__s1, __s2, __n);
}

c_pp "inline"
c_fn _Bool libunistring_streq(const char * __s1, const char * __s2) {
  return !strcmp(__s1, __s2);
}

c_pp "inline const char * libunistring__gl_strnul(const char *) __attribute__((pure, nonnull(1)));"
c_pp "inline"
c_proto const char * libunistring__gl_strnul(const char * string);

c_pp "inline"
c_fn const char * libunistring__gl_strnul(const char * string) {
  return string + strlen(string);
}

c_fn static inline int streq9(const char * s1, const char * s2) {
  return libunistring_streq(s1 + 9, s2 + 9);
}

c_fn static inline int streq8(const char * s1, const char * s2, char s28) {
  if (s1[8] == s28) {
    if (s28 == 0)
      return 1;
    else
      return streq9(s1, s2);
  } else
    return 0;
}

c_fn static inline int streq7(const char * s1, const char * s2, char s27, char s28) {
  if (s1[7] == s27) {
    if (s27 == 0)
      return 1;
    else
      return streq8(s1, s2, s28);
  } else
    return 0;
}

c_fn static inline int streq6(const char * s1, const char * s2, char s26, char s27, char s28) {
  if (s1[6] == s26) {
    if (s26 == 0)
      return 1;
    else
      return streq7(s1, s2, s27, s28);
  } else
    return 0;
}

c_fn static inline int streq5(const char * s1, const char * s2, char s25, char s26, char s27, char s28) {
  if (s1[5] == s25) {
    if (s25 == 0)
      return 1;
    else
      return streq6(s1, s2, s26, s27, s28);
  } else
    return 0;
}

c_fn static inline int streq4(const char * s1, const char * s2, char s24, char s25, char s26, char s27, char s28) {
  if (s1[4] == s24) {
    if (s24 == 0)
      return 1;
    else
      return streq5(s1, s2, s25, s26, s27, s28);
  } else
    return 0;
}

c_fn static inline int streq3(const char * s1, const char * s2, char s23, char s24, char s25, char s26, char s27, char s28) {
  if (s1[3] == s23) {
    if (s23 == 0)
      return 1;
    else
      return streq4(s1, s2, s24, s25, s26, s27, s28);
  } else
    return 0;
}

c_fn static inline int streq2(const char * s1, const char * s2, char s22, char s23, char s24, char s25, char s26, char s27, char s28) {
  if (s1[2] == s22) {
    if (s22 == 0)
      return 1;
    else
      return streq3(s1, s2, s23, s24, s25, s26, s27, s28);
  } else
    return 0;
}

c_fn static inline int streq1(const char * s1, const char * s2, char s21, char s22, char s23, char s24, char s25, char s26, char s27, char s28) {
  if (s1[1] == s21) {
    if (s21 == 0)
      return 1;
    else
      return streq2(s1, s2, s22, s23, s24, s25, s26, s27, s28);
  } else
    return 0;
}

c_fn static inline int streq0(const char * s1, const char * s2, char s20, char s21, char s22, char s23, char s24, char s25, char s26, char s27, char s28) {
  if (s1[0] == s20) {
    if (s20 == 0)
      return 1;
    else
      return streq1(s1, s2, s21, s22, s23, s24, s25, s26, s27, s28);
  } else
    return 0;
}

c_fn static int is_cjk_encoding(const char * encoding) {
  if (0 || streq0(encoding, "EUC-JP", 'E', 'U', 'C', '-', 'J', 'P', 0, 0, 0) || streq0(encoding, "GB2312", 'G', 'B', '2', '3', '1', '2', 0, 0, 0) || streq0(encoding, "GBK", 'G', 'B', 'K', 0, 0, 0, 0, 0, 0) || streq0(encoding, "EUC-TW", 'E', 'U', 'C', '-', 'T', 'W', 0, 0, 0) || streq0(encoding, "BIG5", 'B', 'I', 'G', '5', 0, 0, 0, 0, 0) || streq0(encoding, "EUC-KR", 'E', 'U', 'C', '-', 'K', 'R', 0, 0, 0) || streq0(encoding, "CP949", 'C', 'P', '9', '4', '9', 0, 0, 0, 0) || streq0(encoding, "JOHAB", 'J', 'O', 'H', 'A', 'B', 0, 0, 0, 0))
    return 1;
  return 0;
}

c_global static const unsigned char nonspacing_table_data[3200] = {
  255, 255, 255, 255, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 128,
  255, 255, 255, 255, 0, 32, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0,
  255, 255, 255, 255, 255, 255, 255, 255,
  255, 255, 255, 255, 255, 255, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0,
  248, 3, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 254, 255, 255, 255, 255, 191,
  182, 3, 0, 0, 0, 0, 0, 0,
  0, 0, 255, 23, 0, 0, 0, 0,
  0, 248, 255, 255, 0, 0, 1, 0,
  0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 192, 159, 159, 61, 0, 0,
  0, 0, 2, 0, 0, 0, 255, 255,
  255, 7, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 192, 255, 1, 0,
  0, 0, 0, 0, 0, 248, 15, 32,
  0, 0, 192, 251, 239, 62, 0, 0,
  0, 0, 0, 14, 0, 0, 0, 0,
  0, 0, 128, 255, 0, 0, 0, 0,
  0, 252, 255, 255, 251, 255, 255, 255,
  7, 0, 0, 0, 0, 0, 0, 20,
  254, 33, 254, 0, 12, 0, 0, 0,
  2, 0, 0, 0, 0, 0, 0, 16,
  30, 32, 0, 0, 12, 0, 0, 64,
  6, 0, 0, 0, 0, 0, 0, 16,
  134, 57, 2, 0, 0, 0, 35, 0,
  6, 0, 0, 0, 0, 0, 0, 16,
  190, 33, 0, 0, 12, 0, 0, 252,
  2, 0, 0, 0, 0, 0, 0, 144,
  30, 32, 120, 0, 12, 0, 0, 0,
  4, 0, 0, 0, 0, 0, 0, 0,
  1, 32, 0, 0, 0, 0, 0, 0,
  17, 0, 0, 0, 0, 0, 0, 208,
  193, 61, 96, 0, 12, 0, 0, 0,
  2, 0, 0, 0, 0, 0, 0, 16,
  0, 48, 0, 0, 12, 0, 0, 0,
  3, 0, 0, 0, 0, 0, 0, 24,
  30, 32, 0, 0, 12, 0, 0, 0,
  2, 0, 0, 0, 0, 0, 0, 0,
  0, 4, 92, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 242, 7,
  128, 127, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 242, 31,
  0, 127, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 3, 0, 0, 160, 2,
  0, 0, 0, 0, 0, 0, 254, 127,
  223, 224, 255, 254, 255, 255, 255, 31,
  64, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 224, 253, 102,
  0, 0, 0, 195, 1, 0, 30, 0,
  100, 32, 0, 32, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 255, 255, 255, 255,
  255, 255, 255, 255, 255, 255, 255, 255,
  255, 255, 255, 255, 255, 255, 255, 255,
  0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 224, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 28, 0, 0, 0, 12, 0,
  0, 0, 12, 0, 0, 0, 12, 0,
  0, 0, 0, 0, 0, 0, 176, 63,
  64, 254, 15, 32, 0, 0, 0, 0,
  0, 248, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0,
  96, 0, 0, 0, 0, 2, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 135, 1, 4, 14,
  0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 128, 9, 0, 0, 0, 0,
  0, 0, 64, 127, 229, 31, 248, 159,
  0, 0, 0, 0, 0, 0, 255, 255,
  255, 255, 255, 255, 255, 255, 1, 0,
  15, 0, 0, 0, 0, 0, 208, 3,
  0, 0, 0, 0, 0, 248, 15, 0,
  3, 0, 0, 0, 60, 59, 0, 0,
  0, 0, 0, 0, 64, 163, 3, 0,
  0, 0, 0, 0, 0, 240, 207, 0,
  0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 247, 255, 253, 33, 16, 3,
  0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0,
  255, 255, 255, 255, 255, 255, 255, 255,
  0, 248, 0, 0, 0, 127, 0, 0,
  0, 0, 0, 0, 223, 255, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 255, 255, 255, 255, 1, 0,
  0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 128, 3, 0,
  0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 128,
  0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 255, 255, 255, 255,
  0, 0, 0, 0, 0, 60, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 6, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 128, 247, 63,
  0, 0, 0, 192, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 3, 0,
  0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0,
  68, 8, 0, 0, 96, 16, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0,
  48, 0, 0, 0, 255, 255, 3, 128,
  0, 0, 0, 0, 192, 63, 0, 0,
  128, 255, 3, 0, 0, 0, 0, 0,
  7, 0, 0, 0, 0, 0, 200, 51,
  0, 0, 0, 0, 32, 0, 0, 0,
  0, 0, 0, 0, 0, 126, 102, 0,
  8, 16, 0, 0, 0, 0, 0, 16,
  0, 0, 0, 0, 0, 0, 157, 193,
  2, 0, 0, 0, 0, 48, 64, 0,
  0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 32, 33, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 255, 255,
  127, 248, 255, 255, 255, 255, 255, 15,
  0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 64, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0,
  255, 255, 0, 0, 255, 255, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 128,
  0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 14,
  0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 32,
  0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 1, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 192, 7,
  0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0,
  110, 240, 0, 0, 0, 0, 0, 135,
  0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 96, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 240, 0, 0, 0,
  0, 0, 0, 0, 0, 62, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 24, 0, 0,
  0, 248, 0, 0, 0, 0, 255, 255,
  0, 0, 0, 0, 0, 0, 0, 0,
  192, 255, 1, 0, 0, 0, 0, 0,
  60, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0,
  2, 0, 0, 0, 0, 0, 0, 255,
  127, 0, 0, 0, 0, 0, 25, 128,
  3, 0, 0, 0, 0, 0, 120, 6,
  4, 0, 0, 0, 0, 0, 0, 0,
  7, 0, 0, 0, 128, 239, 31, 0,
  0, 0, 0, 0, 0, 0, 8, 0,
  3, 0, 0, 0, 0, 0, 192, 127,
  0, 158, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 128, 211, 64,
  2, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 128, 248, 7, 0, 0,
  3, 0, 0, 0, 0, 0, 0, 24,
  1, 0, 0, 0, 192, 31, 31, 0,
  0, 0, 0, 0, 0, 0, 0, 248,
  1, 64, 5, 0, 6, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 255,
  92, 0, 0, 64, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 248, 133,
  13, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 60, 176,
  1, 0, 0, 48, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 248, 167,
  1, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 40, 191, 0,
  0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 160, 188, 15, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 128, 255, 6,
  0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 88,
  8, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 240, 12, 1, 0, 0, 0,
  126, 6, 0, 0, 0, 0, 248, 121,
  128, 0, 126, 14, 0, 0, 0, 0,
  0, 252, 127, 3, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 93, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 127, 63,
  0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 252, 255, 255, 252, 109, 0,
  0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 126, 180,
  191, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 163, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 1, 0,
  0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 24, 0,
  3, 0, 0, 0, 0, 0, 192, 7,
  5, 0, 0, 4, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 255, 255,
  129, 255, 63, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 192, 255, 227, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 31, 0,
  0, 0, 0, 0, 0, 0, 127, 0,
  0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0,
  0, 128, 0, 0, 0, 0, 0, 0,
  0, 128, 7, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 16, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 96, 15, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0,
  255, 255, 255, 255, 255, 63, 255, 255,
  127, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 128, 1, 0, 0,
  0, 0, 0, 0, 128, 3, 248, 255,
  231, 15, 0, 0, 0, 60, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0,
  28, 0, 0, 24, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0,
  255, 255, 255, 255, 255, 255, 127, 248,
  255, 255, 255, 255, 255, 31, 32, 0,
  16, 0, 0, 248, 254, 255, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0,
  127, 255, 255, 249, 219, 7, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0,
  0, 128, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 127, 0,
  0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 64, 0, 0,
  0, 0, 0, 0, 0, 240, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 240, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 192, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 72, 192, 32, 0,
  0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 127, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0,
  240, 7, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0
};

c_global static const signed char nonspacing_table_ind[248] = {
  0, 1, 2, 3, 4, 5, 6, 7,
  8, 9, -1, 10, 11, 12, 13, -1,
  14, -1, -1, -1, -1, -1, 15, -1,
  16, -1, -1, -1, -1, -1, -1, -1,
  -1, -1, -1, -1, -1, -1, -1, -1,
  -1, -1, -1, -1, -1, -1, -1, -1,
  -1, -1, -1, -1, -1, -1, -1, -1,
  -1, -1, -1, -1, -1, -1, -1, -1,
  -1, -1, -1, -1, -1, -1, -1, -1,
  -1, -1, -1, -1, -1, -1, -1, -1,
  -1, -1, -1, 17, 18, 19, -1, -1,
  -1, -1, -1, -1, -1, -1, -1, -1,
  -1, -1, -1, -1, -1, -1, -1, -1,
  -1, -1, -1, 20, -1, -1, -1, -1,
  -1, -1, -1, -1, -1, -1, -1, -1,
  -1, -1, -1, -1, -1, 21, -1, 22,
  23, 24, -1, -1, -1, 25, 26, 27,
  28, 29, 30, 31, 32, 33, 34, 35,
  -1, -1, -1, -1, -1, -1, -1, -1,
  -1, -1, 36, -1, -1, -1, -1, -1,
  -1, -1, -1, -1, -1, -1, -1, -1,
  -1, -1, -1, -1, -1, -1, -1, -1,
  37, -1, -1, -1, -1, 38, -1, 39,
  -1, -1, -1, -1, -1, -1, -1, -1,
  -1, -1, -1, -1, -1, -1, -1, -1,
  -1, -1, -1, -1, -1, -1, -1, -1,
  -1, -1, -1, -1, -1, -1, -1, -1,
  -1, -1, -1, -1, -1, -1, 40, -1,
  -1, -1, -1, -1, -1, -1, -1, 41,
  42, 43, -1, -1, -1, 44, -1, -1,
  45, 46, 47, 48, 49, -1, -1, -1
};

c_struct c2lean_anon_1 {
  int header[1];
  int level1[4];
  short level2[384];
  unsigned int level3[448];
};

c_global static const struct c2lean_anon_1 u_width2 = { { 4 }, { 5 * (sizeof(int)) / (sizeof(short)) + 0, 5 * (sizeof(int)) / (sizeof(short)) + 128, 5 * (sizeof(int)) / (sizeof(short)) + 256, 5 * (sizeof(int)) / (sizeof(short)) + 256 }, {
    -1, -1, -1, -1, -1, -1, -1, -1,
    5 + 384 * (sizeof(short)) / (sizeof(int)) + 0, -1, -1, -1, -1, -1, -1, -1,
    -1, 5 + 384 * (sizeof(short)) / (sizeof(int)) + 16, 5 + 384 * (sizeof(short)) / (sizeof(int)) + 32, 5 + 384 * (sizeof(short)) / (sizeof(int)) + 48, -1, 5 + 384 * (sizeof(short)) / (sizeof(int)) + 64, -1, 5 + 384 * (sizeof(short)) / (sizeof(int)) + 80,
    5 + 384 * (sizeof(short)) / (sizeof(int)) + 96, 5 + 384 * (sizeof(short)) / (sizeof(int)) + 112, 5 + 384 * (sizeof(short)) / (sizeof(int)) + 128, 5 + 384 * (sizeof(short)) / (sizeof(int)) + 128, 5 + 384 * (sizeof(short)) / (sizeof(int)) + 128, 5 + 384 * (sizeof(short)) / (sizeof(int)) + 128, 5 + 384 * (sizeof(short)) / (sizeof(int)) + 128, 5 + 384 * (sizeof(short)) / (sizeof(int)) + 128,
    5 + 384 * (sizeof(short)) / (sizeof(int)) + 128, 5 + 384 * (sizeof(short)) / (sizeof(int)) + 128, 5 + 384 * (sizeof(short)) / (sizeof(int)) + 128, 5 + 384 * (sizeof(short)) / (sizeof(int)) + 128, 5 + 384 * (sizeof(short)) / (sizeof(int)) + 128, 5 + 384 * (sizeof(short)) / (sizeof(int)) + 128, 5 + 384 * (sizeof(short)) / (sizeof(int)) + 144, 5 + 384 * (sizeof(short)) / (sizeof(int)) + 128,
    5 + 384 * (sizeof(short)) / (sizeof(int)) + 128, 5 + 384 * (sizeof(short)) / (sizeof(int)) + 128, 5 + 384 * (sizeof(short)) / (sizeof(int)) + 128, 5 + 384 * (sizeof(short)) / (sizeof(int)) + 128, 5 + 384 * (sizeof(short)) / (sizeof(int)) + 128, 5 + 384 * (sizeof(short)) / (sizeof(int)) + 128, 5 + 384 * (sizeof(short)) / (sizeof(int)) + 128, 5 + 384 * (sizeof(short)) / (sizeof(int)) + 128,
    5 + 384 * (sizeof(short)) / (sizeof(int)) + 128, 5 + 384 * (sizeof(short)) / (sizeof(int)) + 128, 5 + 384 * (sizeof(short)) / (sizeof(int)) + 128, 5 + 384 * (sizeof(short)) / (sizeof(int)) + 128, 5 + 384 * (sizeof(short)) / (sizeof(int)) + 128, 5 + 384 * (sizeof(short)) / (sizeof(int)) + 128, 5 + 384 * (sizeof(short)) / (sizeof(int)) + 128, 5 + 384 * (sizeof(short)) / (sizeof(int)) + 128,
    5 + 384 * (sizeof(short)) / (sizeof(int)) + 128, 5 + 384 * (sizeof(short)) / (sizeof(int)) + 128, 5 + 384 * (sizeof(short)) / (sizeof(int)) + 128, 5 + 384 * (sizeof(short)) / (sizeof(int)) + 128, 5 + 384 * (sizeof(short)) / (sizeof(int)) + 128, 5 + 384 * (sizeof(short)) / (sizeof(int)) + 128, 5 + 384 * (sizeof(short)) / (sizeof(int)) + 128, 5 + 384 * (sizeof(short)) / (sizeof(int)) + 128,
    5 + 384 * (sizeof(short)) / (sizeof(int)) + 128, 5 + 384 * (sizeof(short)) / (sizeof(int)) + 128, 5 + 384 * (sizeof(short)) / (sizeof(int)) + 128, 5 + 384 * (sizeof(short)) / (sizeof(int)) + 128, 5 + 384 * (sizeof(short)) / (sizeof(int)) + 128, 5 + 384 * (sizeof(short)) / (sizeof(int)) + 128, 5 + 384 * (sizeof(short)) / (sizeof(int)) + 128, 5 + 384 * (sizeof(short)) / (sizeof(int)) + 128,
    5 + 384 * (sizeof(short)) / (sizeof(int)) + 128, 5 + 384 * (sizeof(short)) / (sizeof(int)) + 128, 5 + 384 * (sizeof(short)) / (sizeof(int)) + 128, 5 + 384 * (sizeof(short)) / (sizeof(int)) + 128, 5 + 384 * (sizeof(short)) / (sizeof(int)) + 128, 5 + 384 * (sizeof(short)) / (sizeof(int)) + 128, 5 + 384 * (sizeof(short)) / (sizeof(int)) + 128, 5 + 384 * (sizeof(short)) / (sizeof(int)) + 128,
    5 + 384 * (sizeof(short)) / (sizeof(int)) + 128, 5 + 384 * (sizeof(short)) / (sizeof(int)) + 128, 5 + 384 * (sizeof(short)) / (sizeof(int)) + 160, -1, 5 + 384 * (sizeof(short)) / (sizeof(int)) + 176, -1, 5 + 384 * (sizeof(short)) / (sizeof(int)) + 128, 5 + 384 * (sizeof(short)) / (sizeof(int)) + 128,
    5 + 384 * (sizeof(short)) / (sizeof(int)) + 128, 5 + 384 * (sizeof(short)) / (sizeof(int)) + 128, 5 + 384 * (sizeof(short)) / (sizeof(int)) + 128, 5 + 384 * (sizeof(short)) / (sizeof(int)) + 128, 5 + 384 * (sizeof(short)) / (sizeof(int)) + 128, 5 + 384 * (sizeof(short)) / (sizeof(int)) + 128, 5 + 384 * (sizeof(short)) / (sizeof(int)) + 128, 5 + 384 * (sizeof(short)) / (sizeof(int)) + 128,
    5 + 384 * (sizeof(short)) / (sizeof(int)) + 128, 5 + 384 * (sizeof(short)) / (sizeof(int)) + 128, 5 + 384 * (sizeof(short)) / (sizeof(int)) + 128, 5 + 384 * (sizeof(short)) / (sizeof(int)) + 128, 5 + 384 * (sizeof(short)) / (sizeof(int)) + 128, 5 + 384 * (sizeof(short)) / (sizeof(int)) + 128, 5 + 384 * (sizeof(short)) / (sizeof(int)) + 128, 5 + 384 * (sizeof(short)) / (sizeof(int)) + 128,
    5 + 384 * (sizeof(short)) / (sizeof(int)) + 128, 5 + 384 * (sizeof(short)) / (sizeof(int)) + 128, 5 + 384 * (sizeof(short)) / (sizeof(int)) + 128, 5 + 384 * (sizeof(short)) / (sizeof(int)) + 192, -1, -1, -1, -1,
    -1, -1, -1, -1, -1, -1, -1, -1,
    -1, -1, -1, -1, 5 + 384 * (sizeof(short)) / (sizeof(int)) + 208, 5 + 384 * (sizeof(short)) / (sizeof(int)) + 224, -1, 5 + 384 * (sizeof(short)) / (sizeof(int)) + 240,
    -1, -1, -1, -1, -1, -1, -1, -1,
    -1, -1, -1, -1, -1, -1, -1, -1,
    -1, -1, -1, -1, -1, -1, -1, -1,
    -1, -1, -1, -1, -1, -1, -1, -1,
    -1, -1, -1, -1, -1, -1, -1, -1,
    -1, -1, -1, -1, -1, -1, -1, -1,
    -1, -1, -1, -1, -1, -1, -1, 5 + 384 * (sizeof(short)) / (sizeof(int)) + 256,
    5 + 384 * (sizeof(short)) / (sizeof(int)) + 128, 5 + 384 * (sizeof(short)) / (sizeof(int)) + 128, 5 + 384 * (sizeof(short)) / (sizeof(int)) + 128, 5 + 384 * (sizeof(short)) / (sizeof(int)) + 128, 5 + 384 * (sizeof(short)) / (sizeof(int)) + 128, 5 + 384 * (sizeof(short)) / (sizeof(int)) + 128, 5 + 384 * (sizeof(short)) / (sizeof(int)) + 128, 5 + 384 * (sizeof(short)) / (sizeof(int)) + 128,
    5 + 384 * (sizeof(short)) / (sizeof(int)) + 128, 5 + 384 * (sizeof(short)) / (sizeof(int)) + 128, 5 + 384 * (sizeof(short)) / (sizeof(int)) + 128, 5 + 384 * (sizeof(short)) / (sizeof(int)) + 272, 5 + 384 * (sizeof(short)) / (sizeof(int)) + 128, 5 + 384 * (sizeof(short)) / (sizeof(int)) + 128, 5 + 384 * (sizeof(short)) / (sizeof(int)) + 288, -1,
    -1, -1, -1, -1, -1, -1, -1, -1,
    -1, -1, -1, -1, -1, -1, -1, 5 + 384 * (sizeof(short)) / (sizeof(int)) + 304,
    5 + 384 * (sizeof(short)) / (sizeof(int)) + 320, 5 + 384 * (sizeof(short)) / (sizeof(int)) + 336, -1, -1, -1, -1, -1, -1,
    -1, -1, -1, -1, -1, -1, -1, -1,
    -1, -1, -1, -1, -1, -1, -1, -1,
    -1, -1, -1, -1, -1, -1, -1, -1,
    5 + 384 * (sizeof(short)) / (sizeof(int)) + 352, 5 + 384 * (sizeof(short)) / (sizeof(int)) + 368, 5 + 384 * (sizeof(short)) / (sizeof(int)) + 384, 5 + 384 * (sizeof(short)) / (sizeof(int)) + 400, 5 + 384 * (sizeof(short)) / (sizeof(int)) + 416, 5 + 384 * (sizeof(short)) / (sizeof(int)) + 432, -1, -1,
    5 + 384 * (sizeof(short)) / (sizeof(int)) + 128, 5 + 384 * (sizeof(short)) / (sizeof(int)) + 128, 5 + 384 * (sizeof(short)) / (sizeof(int)) + 128, 5 + 384 * (sizeof(short)) / (sizeof(int)) + 128, 5 + 384 * (sizeof(short)) / (sizeof(int)) + 128, 5 + 384 * (sizeof(short)) / (sizeof(int)) + 128, 5 + 384 * (sizeof(short)) / (sizeof(int)) + 128, 5 + 384 * (sizeof(short)) / (sizeof(int)) + 128,
    5 + 384 * (sizeof(short)) / (sizeof(int)) + 128, 5 + 384 * (sizeof(short)) / (sizeof(int)) + 128, 5 + 384 * (sizeof(short)) / (sizeof(int)) + 128, 5 + 384 * (sizeof(short)) / (sizeof(int)) + 128, 5 + 384 * (sizeof(short)) / (sizeof(int)) + 128, 5 + 384 * (sizeof(short)) / (sizeof(int)) + 128, 5 + 384 * (sizeof(short)) / (sizeof(int)) + 128, 5 + 384 * (sizeof(short)) / (sizeof(int)) + 128,
    5 + 384 * (sizeof(short)) / (sizeof(int)) + 128, 5 + 384 * (sizeof(short)) / (sizeof(int)) + 128, 5 + 384 * (sizeof(short)) / (sizeof(int)) + 128, 5 + 384 * (sizeof(short)) / (sizeof(int)) + 128, 5 + 384 * (sizeof(short)) / (sizeof(int)) + 128, 5 + 384 * (sizeof(short)) / (sizeof(int)) + 128, 5 + 384 * (sizeof(short)) / (sizeof(int)) + 128, 5 + 384 * (sizeof(short)) / (sizeof(int)) + 128,
    5 + 384 * (sizeof(short)) / (sizeof(int)) + 128, 5 + 384 * (sizeof(short)) / (sizeof(int)) + 128, 5 + 384 * (sizeof(short)) / (sizeof(int)) + 128, 5 + 384 * (sizeof(short)) / (sizeof(int)) + 128, 5 + 384 * (sizeof(short)) / (sizeof(int)) + 128, 5 + 384 * (sizeof(short)) / (sizeof(int)) + 128, 5 + 384 * (sizeof(short)) / (sizeof(int)) + 128, 5 + 384 * (sizeof(short)) / (sizeof(int)) + 128,
    5 + 384 * (sizeof(short)) / (sizeof(int)) + 128, 5 + 384 * (sizeof(short)) / (sizeof(int)) + 128, 5 + 384 * (sizeof(short)) / (sizeof(int)) + 128, 5 + 384 * (sizeof(short)) / (sizeof(int)) + 128, 5 + 384 * (sizeof(short)) / (sizeof(int)) + 128, 5 + 384 * (sizeof(short)) / (sizeof(int)) + 128, 5 + 384 * (sizeof(short)) / (sizeof(int)) + 128, 5 + 384 * (sizeof(short)) / (sizeof(int)) + 128,
    5 + 384 * (sizeof(short)) / (sizeof(int)) + 128, 5 + 384 * (sizeof(short)) / (sizeof(int)) + 128, 5 + 384 * (sizeof(short)) / (sizeof(int)) + 128, 5 + 384 * (sizeof(short)) / (sizeof(int)) + 128, 5 + 384 * (sizeof(short)) / (sizeof(int)) + 128, 5 + 384 * (sizeof(short)) / (sizeof(int)) + 128, 5 + 384 * (sizeof(short)) / (sizeof(int)) + 128, 5 + 384 * (sizeof(short)) / (sizeof(int)) + 128,
    5 + 384 * (sizeof(short)) / (sizeof(int)) + 128, 5 + 384 * (sizeof(short)) / (sizeof(int)) + 128, 5 + 384 * (sizeof(short)) / (sizeof(int)) + 128, 5 + 384 * (sizeof(short)) / (sizeof(int)) + 128, 5 + 384 * (sizeof(short)) / (sizeof(int)) + 128, 5 + 384 * (sizeof(short)) / (sizeof(int)) + 128, 5 + 384 * (sizeof(short)) / (sizeof(int)) + 128, 5 + 384 * (sizeof(short)) / (sizeof(int)) + 128,
    5 + 384 * (sizeof(short)) / (sizeof(int)) + 128, 5 + 384 * (sizeof(short)) / (sizeof(int)) + 128, 5 + 384 * (sizeof(short)) / (sizeof(int)) + 128, 5 + 384 * (sizeof(short)) / (sizeof(int)) + 128, 5 + 384 * (sizeof(short)) / (sizeof(int)) + 128, 5 + 384 * (sizeof(short)) / (sizeof(int)) + 128, 5 + 384 * (sizeof(short)) / (sizeof(int)) + 128, 5 + 384 * (sizeof(short)) / (sizeof(int)) + 128,
    5 + 384 * (sizeof(short)) / (sizeof(int)) + 128, 5 + 384 * (sizeof(short)) / (sizeof(int)) + 128, 5 + 384 * (sizeof(short)) / (sizeof(int)) + 128, 5 + 384 * (sizeof(short)) / (sizeof(int)) + 128, 5 + 384 * (sizeof(short)) / (sizeof(int)) + 128, 5 + 384 * (sizeof(short)) / (sizeof(int)) + 128, 5 + 384 * (sizeof(short)) / (sizeof(int)) + 128, 5 + 384 * (sizeof(short)) / (sizeof(int)) + 128,
    5 + 384 * (sizeof(short)) / (sizeof(int)) + 128, 5 + 384 * (sizeof(short)) / (sizeof(int)) + 128, 5 + 384 * (sizeof(short)) / (sizeof(int)) + 128, 5 + 384 * (sizeof(short)) / (sizeof(int)) + 128, 5 + 384 * (sizeof(short)) / (sizeof(int)) + 128, 5 + 384 * (sizeof(short)) / (sizeof(int)) + 128, 5 + 384 * (sizeof(short)) / (sizeof(int)) + 128, 5 + 384 * (sizeof(short)) / (sizeof(int)) + 128,
    5 + 384 * (sizeof(short)) / (sizeof(int)) + 128, 5 + 384 * (sizeof(short)) / (sizeof(int)) + 128, 5 + 384 * (sizeof(short)) / (sizeof(int)) + 128, 5 + 384 * (sizeof(short)) / (sizeof(int)) + 128, 5 + 384 * (sizeof(short)) / (sizeof(int)) + 128, 5 + 384 * (sizeof(short)) / (sizeof(int)) + 128, 5 + 384 * (sizeof(short)) / (sizeof(int)) + 128, 5 + 384 * (sizeof(short)) / (sizeof(int)) + 128,
    5 + 384 * (sizeof(short)) / (sizeof(int)) + 128, 5 + 384 * (sizeof(short)) / (sizeof(int)) + 128, 5 + 384 * (sizeof(short)) / (sizeof(int)) + 128, 5 + 384 * (sizeof(short)) / (sizeof(int)) + 128, 5 + 384 * (sizeof(short)) / (sizeof(int)) + 128, 5 + 384 * (sizeof(short)) / (sizeof(int)) + 128, 5 + 384 * (sizeof(short)) / (sizeof(int)) + 128, 5 + 384 * (sizeof(short)) / (sizeof(int)) + 128,
    5 + 384 * (sizeof(short)) / (sizeof(int)) + 128, 5 + 384 * (sizeof(short)) / (sizeof(int)) + 128, 5 + 384 * (sizeof(short)) / (sizeof(int)) + 128, 5 + 384 * (sizeof(short)) / (sizeof(int)) + 128, 5 + 384 * (sizeof(short)) / (sizeof(int)) + 128, 5 + 384 * (sizeof(short)) / (sizeof(int)) + 128, 5 + 384 * (sizeof(short)) / (sizeof(int)) + 128, 5 + 384 * (sizeof(short)) / (sizeof(int)) + 128,
    5 + 384 * (sizeof(short)) / (sizeof(int)) + 128, 5 + 384 * (sizeof(short)) / (sizeof(int)) + 128, 5 + 384 * (sizeof(short)) / (sizeof(int)) + 128, 5 + 384 * (sizeof(short)) / (sizeof(int)) + 128, 5 + 384 * (sizeof(short)) / (sizeof(int)) + 128, 5 + 384 * (sizeof(short)) / (sizeof(int)) + 128, 5 + 384 * (sizeof(short)) / (sizeof(int)) + 128, 5 + 384 * (sizeof(short)) / (sizeof(int)) + 128,
    5 + 384 * (sizeof(short)) / (sizeof(int)) + 128, 5 + 384 * (sizeof(short)) / (sizeof(int)) + 128, 5 + 384 * (sizeof(short)) / (sizeof(int)) + 128, 5 + 384 * (sizeof(short)) / (sizeof(int)) + 128, 5 + 384 * (sizeof(short)) / (sizeof(int)) + 128, 5 + 384 * (sizeof(short)) / (sizeof(int)) + 128, 5 + 384 * (sizeof(short)) / (sizeof(int)) + 128, 5 + 384 * (sizeof(short)) / (sizeof(int)) + 128,
    5 + 384 * (sizeof(short)) / (sizeof(int)) + 128, 5 + 384 * (sizeof(short)) / (sizeof(int)) + 128, 5 + 384 * (sizeof(short)) / (sizeof(int)) + 128, 5 + 384 * (sizeof(short)) / (sizeof(int)) + 128, 5 + 384 * (sizeof(short)) / (sizeof(int)) + 128, 5 + 384 * (sizeof(short)) / (sizeof(int)) + 128, 5 + 384 * (sizeof(short)) / (sizeof(int)) + 128, 5 + 384 * (sizeof(short)) / (sizeof(int)) + 128
  }, {
    0U, 0U, 0U, 0U, 0U, 0U, 0U, 0U,
    4294967295U, 4294967295U, 4294967295U, 0U, 0U, 0U, 0U, 0U,
    0U, 0U, 0U, 0U, 0U, 0U, 0U, 0U,
    201326592U, 1536U, 0U, 0U, 0U, 0U, 0U, 597504U,
    0U, 0U, 0U, 0U, 0U, 0U, 0U, 0U,
    0U, 0U, 0U, 0U, 0U, 0U, 0U, 1610612736U,
    3145728U, 0U, 1048320U, 2147483648U, 524288U, 1610615810U, 1065008U, 606864384U,
    3104U, 256U, 12079104U, 0U, 14680064U, 2147549184U, 0U, 0U,
    0U, 0U, 0U, 0U, 0U, 0U, 0U, 0U,
    402653184U, 0U, 2162688U, 0U, 0U, 0U, 0U, 0U,
    0U, 0U, 0U, 0U, 4294967295U, 4294967295U, 4294967295U, 4294967295U,
    4294967295U, 4294967295U, 4294967295U, 4294967295U, 4294967295U, 4294967295U, 4294967295U, 4294967295U,
    4294967295U, 2147483647U, 4294967295U, 4294967295U, 4294967295U, 4294967295U, 4294967295U, 4294967295U,
    4294967295U, 4294967295U, 4294967295U, 4294967295U, 4294967295U, 4294967295U, 4294967295U, 4294967295U,
    4294967295U, 4294967295U, 4294902015U, 4294967295U, 4294967295U, 4294967295U, 4294967295U, 4294967295U,
    4294967295U, 4294967295U, 4294967295U, 4294967295U, 4294967295U, 4294967295U, 4294967295U, 4294967295U,
    4294967295U, 4294967295U, 4294967295U, 4294967295U, 4294967295U, 4294967295U, 4294967295U, 4294967295U,
    4294967295U, 4294967295U, 4294967295U, 4294967295U, 4294967295U, 4294967295U, 4294967295U, 4294967295U,
    4294967295U, 4294967295U, 4294967295U, 4294967295U, 4294967295U, 4294967295U, 4294967295U, 4294967295U,
    4294967295U, 4294967295U, 4294967295U, 4294967295U, 4294967295U, 4294967295U, 0U, 0U,
    4294967295U, 4294967295U, 4294967295U, 4294967295U, 4294967295U, 4294967295U, 65535U, 0U,
    0U, 0U, 0U, 0U, 0U, 0U, 0U, 0U,
    0U, 0U, 0U, 0U, 0U, 0U, 0U, 0U,
    0U, 0U, 0U, 536870911U, 0U, 0U, 0U, 0U,
    4294967295U, 4294967295U, 4294967295U, 4294967295U, 4294967295U, 4294967295U, 4294967295U, 4294967295U,
    4294967295U, 4294967295U, 4294967295U, 4294967295U, 4294967295U, 15U, 0U, 0U,
    0U, 0U, 0U, 0U, 0U, 0U, 0U, 0U,
    4294967295U, 4294967295U, 4294967295U, 4294967295U, 4294967295U, 4294967295U, 4294967295U, 4294967295U,
    4294967295U, 4294967295U, 4294967295U, 4294967295U, 4294967295U, 4294967295U, 4294967295U, 4294967295U,
    0U, 0U, 0U, 0U, 0U, 0U, 0U, 0U,
    4294901760U, 4294901760U, 4294967295U, 65535U, 0U, 0U, 0U, 0U,
    4294967295U, 4294967295U, 4294967295U, 1U, 0U, 0U, 0U, 127U,
    0U, 0U, 0U, 0U, 0U, 0U, 0U, 0U,
    0U, 0U, 0U, 0U, 0U, 0U, 0U, 196623U,
    4294967295U, 4294967295U, 4294967295U, 4294967295U, 4294967295U, 4294967295U, 4294967295U, 4294967295U,
    4294967295U, 4294967295U, 4294967295U, 4294967295U, 4294967295U, 4294967295U, 4294967295U, 16777215U,
    4294967295U, 4294967295U, 4294967295U, 4294967295U, 4294967295U, 4294967295U, 4194303U, 0U,
    511U, 0U, 0U, 0U, 0U, 0U, 0U, 0U,
    0U, 0U, 0U, 0U, 0U, 0U, 0U, 0U,
    0U, 0U, 0U, 0U, 0U, 0U, 0U, 1877934080U,
    4294967295U, 4294967295U, 4294967295U, 4294967295U, 4294967295U, 4294967295U, 4294967295U, 4294967295U,
    4294967295U, 7U, 458752U, 4294902000U, 4294967295U, 4294967295U, 4294967295U, 4294967295U,
    4294967295U, 4294967295U, 4294967295U, 4294967295U, 4294967295U, 4294967295U, 4294967295U, 268435455U,
    0U, 0U, 0U, 0U, 0U, 0U, 0U, 0U,
    16U, 0U, 0U, 0U, 0U, 0U, 32768U, 0U,
    0U, 0U, 0U, 0U, 134103040U, 0U, 0U, 0U,
    4294967295U, 4294967295U, 4294967295U, 4294967295U, 4294967295U, 4294967295U, 4294967295U, 4294967295U,
    4294967295U, 4290764801U, 4294967295U, 3758096383U, 1048575U, 4294967295U, 1017855U, 4279369727U,
    4294967295U, 2147483647U, 4294967293U, 4294967295U, 4294967295U, 4294967295U, 4294967295U, 2684354559U,
    4294967295U, 1073741823U, 4294932480U, 67109119U, 6291456U, 16U, 0U, 4160749568U,
    4294967295U, 4294967295U, 65535U, 0U, 4294967295U, 4294967295U, 3773239359U, 535828480U,
    0U, 0U, 0U, 0U, 0U, 0U, 0U, 69631U,
    0U, 0U, 0U, 0U, 0U, 0U, 0U, 0U,
    4294963200U, 4160749567U, 4294967231U, 4294967295U, 4294967295U, 4294967295U, 4294967295U, 4294967295U,
    0U, 0U, 0U, 522125312U, 4294901887U, 134160383U, 67043391U, 8323327U,
    0U, 0U, 0U, 0U, 0U, 0U, 0U, 0U
  } };

c_proto static inline int bitmap_lookup(const void * table, ucs4_t uc);

c_fn static inline int bitmap_lookup(const void * table, ucs4_t uc) {
  unsigned int index1 = uc >> 16;
  if (index1 < ((const int *)table)[0]) {
    int lookup1 = ((const int *)table)[1 + index1];
    if (lookup1 >= 0) {
      unsigned int index2 = (uc >> 9) & 127;
      int lookup2 = ((const short *)table)[lookup1 + index2];
      if (lookup2 >= 0) {
        unsigned int index3 = (uc >> 5) & 15;
        unsigned int lookup3 = ((const unsigned int *)table)[lookup2 + index3];
        return (lookup3 >> (uc & 31)) & 1;
      }
    }
  }
  return 0;
}

c_fn int uc_width(ucs4_t uc, const char * encoding) {
  if ((uc >> 9) < ((size_t)((sizeof((nonspacing_table_ind))) / (sizeof((nonspacing_table_ind[0]))) + 0 * 0))) {
    int ind = nonspacing_table_ind[uc >> 9];
    if (ind >= 0)
      if ((nonspacing_table_data[64 * ind + ((uc >> 3) & 63)] >> (uc & 7)) & 1) {
        if ((uc > 0 && uc < 160) || (uc & ~1) == 8232)
          return -1;
        else
          return 0;
      }
  } else
    if ((uc >> 9) == (917504 >> 9)) {
      if (uc >= 917760) {
        if (uc <= 917999)
          return 0;
      } else {
        if (uc >= 917536 ? uc <= 917631 : uc == 917505)
          return 0;
      }
    }
  if (bitmap_lookup(&u_width2, uc))
    return 2;
  if (uc >= 161 && uc < 65377 && uc != 8361 && is_cjk_encoding(encoding))
    return 2;
  return 1;
}

c_tu_end sourceTU

end Libunistring.LibUniwidth.Width
