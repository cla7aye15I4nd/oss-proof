import C99.DSL

set_option maxRecDepth 2000000
set_option maxHeartbeats 0

namespace Libunistring.LibUnictype.JoiningtypeByname

open C99

c_tu_begin sourceTU "lib/unictype/joiningtype_byname.c"


c_typedef unsigned long size_t;

c_enum {
  UC_JOINING_TYPE_U,
  UC_JOINING_TYPE_T,
  UC_JOINING_TYPE_C,
  UC_JOINING_TYPE_L,
  UC_JOINING_TYPE_R,
  UC_JOINING_TYPE_D
};

c_pp "extern int uc_joining_type_byname(const char *) __attribute__((pure));"
c_proto extern int uc_joining_type_byname(const char * joining_type_name);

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

c_struct named_joining_type {
  int name;
  int joining_type;
};

c_global static const unsigned char gperf_downcase[256] = {
  0, 1, 2, 3, 4, 5, 6, 7,
  8, 9, 10, 11, 12, 13, 14, 15,
  16, 17, 18, 19, 20, 21, 22, 23,
  24, 25, 26, 27, 28, 29, 30, 31,
  32, 33, 34, 35, 36, 37, 38, 39,
  40, 41, 42, 43, 44, 45, 46, 47,
  48, 49, 50, 51, 52, 53, 54, 55,
  56, 57, 58, 59, 60, 61, 62, 63,
  64, 97, 98, 99, 100, 101, 102, 103,
  104, 105, 106, 107, 108, 109, 110, 111,
  112, 113, 114, 115, 116, 117, 118, 119,
  120, 121, 122, 91, 92, 93, 94, 95,
  96, 97, 98, 99, 100, 101, 102, 103,
  104, 105, 106, 107, 108, 109, 110, 111,
  112, 113, 114, 115, 116, 117, 118, 119,
  120, 121, 122, 123, 124, 125, 126, 127,
  128, 129, 130, 131, 132, 133, 134, 135,
  136, 137, 138, 139, 140, 141, 142, 143,
  144, 145, 146, 147, 148, 149, 150, 151,
  152, 153, 154, 155, 156, 157, 158, 159,
  160, 161, 162, 163, 164, 165, 166, 167,
  168, 169, 170, 171, 172, 173, 174, 175,
  176, 177, 178, 179, 180, 181, 182, 183,
  184, 185, 186, 187, 188, 189, 190, 191,
  192, 193, 194, 195, 196, 197, 198, 199,
  200, 201, 202, 203, 204, 205, 206, 207,
  208, 209, 210, 211, 212, 213, 214, 215,
  216, 217, 218, 219, 220, 221, 222, 223,
  224, 225, 226, 227, 228, 229, 230, 231,
  232, 233, 234, 235, 236, 237, 238, 239,
  240, 241, 242, 243, 244, 245, 246, 247,
  248, 249, 250, 251, 252, 253, 254, 255
};

c_fn static int gperf_case_strcmp(const char * s1, const char * s2) {
  for (; ; ) {
    unsigned char c1 = gperf_downcase[(unsigned char)*s1++];
    unsigned char c2 = gperf_downcase[(unsigned char)*s2++];
    if (c1 != 0 && c1 == c2)
      continue;
    return (int)c1 - (int)c2;
  }
}

c_fn static inline unsigned int joining_type_hash(const char * str, size_t len) {
  static const unsigned char asso_values[256] = {
    22, 22, 22, 22, 22, 22, 22, 22,
    22, 22, 22, 22, 22, 22, 22, 22,
    22, 22, 22, 22, 22, 22, 22, 22,
    22, 22, 22, 22, 22, 22, 22, 22,
    22, 22, 22, 22, 22, 22, 22, 22,
    22, 22, 22, 22, 22, 22, 22, 22,
    22, 22, 22, 22, 22, 22, 22, 22,
    22, 22, 22, 22, 22, 22, 22, 22,
    22, 22, 22, 3, 4, 22, 22, 22,
    22, 22, 9, 22, 0, 22, 8, 22,
    22, 22, 1, 22, 6, 2, 22, 22,
    22, 22, 22, 22, 22, 22, 22, 22,
    22, 22, 22, 3, 4, 22, 22, 22,
    22, 22, 9, 22, 0, 22, 8, 22,
    22, 22, 1, 22, 6, 2, 22, 22,
    22, 22, 22, 22, 22, 22, 22, 22,
    22, 22, 22, 22, 22, 22, 22, 22,
    22, 22, 22, 22, 22, 22, 22, 22,
    22, 22, 22, 22, 22, 22, 22, 22,
    22, 22, 22, 22, 22, 22, 22, 22,
    22, 22, 22, 22, 22, 22, 22, 22,
    22, 22, 22, 22, 22, 22, 22, 22,
    22, 22, 22, 22, 22, 22, 22, 22,
    22, 22, 22, 22, 22, 22, 22, 22,
    22, 22, 22, 22, 22, 22, 22, 22,
    22, 22, 22, 22, 22, 22, 22, 22,
    22, 22, 22, 22, 22, 22, 22, 22,
    22, 22, 22, 22, 22, 22, 22, 22,
    22, 22, 22, 22, 22, 22, 22, 22,
    22, 22, 22, 22, 22, 22, 22, 22,
    22, 22, 22, 22, 22, 22, 22, 22,
    22, 22, 22, 22, 22, 22, 22, 22
  };
  return len + asso_values[(unsigned char)str[0]];
}

c_struct joining_type_stringpool_t {
  char joining_type_stringpool_str1[2];
  char joining_type_stringpool_str2[2];
  char joining_type_stringpool_str3[2];
  char joining_type_stringpool_str4[2];
  char joining_type_stringpool_str5[2];
  char joining_type_stringpool_str7[2];
  char joining_type_stringpool_str11[12];
  char joining_type_stringpool_str12[13];
  char joining_type_stringpool_str13[13];
  char joining_type_stringpool_str14[14];
  char joining_type_stringpool_str15[12];
  char joining_type_stringpool_str16[13];
  char joining_type_stringpool_str17[12];
  char joining_type_stringpool_str18[11];
  char joining_type_stringpool_str19[12];
  char joining_type_stringpool_str20[12];
  char joining_type_stringpool_str21[13];
};

c_global static const struct joining_type_stringpool_t joining_type_stringpool_contents = {
  "L", "R", "U", "C", "D", "T", "LeftJoining", "Left Joining",
  "RightJoining", "Right Joining", "DualJoining", "Dual Joining", "Transparent", "NonJoining", "Non Joining", "JoinCausing",
  "Join Causing"
};

c_global static const struct named_joining_type joining_type_names[22] = {
  { -1, 0 }, { (int)(size_t)&((struct joining_type_stringpool_t *)0)->joining_type_stringpool_str1, UC_JOINING_TYPE_L }, { (int)(size_t)&((struct joining_type_stringpool_t *)0)->joining_type_stringpool_str2, UC_JOINING_TYPE_R }, { (int)(size_t)&((struct joining_type_stringpool_t *)0)->joining_type_stringpool_str3, UC_JOINING_TYPE_U }, { (int)(size_t)&((struct joining_type_stringpool_t *)0)->joining_type_stringpool_str4, UC_JOINING_TYPE_C }, { (int)(size_t)&((struct joining_type_stringpool_t *)0)->joining_type_stringpool_str5, UC_JOINING_TYPE_D }, { -1, 0 }, { (int)(size_t)&((struct joining_type_stringpool_t *)0)->joining_type_stringpool_str7, UC_JOINING_TYPE_T },
  { -1, 0 }, { -1, 0 }, { -1, 0 }, { (int)(size_t)&((struct joining_type_stringpool_t *)0)->joining_type_stringpool_str11, UC_JOINING_TYPE_L }, { (int)(size_t)&((struct joining_type_stringpool_t *)0)->joining_type_stringpool_str12, UC_JOINING_TYPE_L }, { (int)(size_t)&((struct joining_type_stringpool_t *)0)->joining_type_stringpool_str13, UC_JOINING_TYPE_R }, { (int)(size_t)&((struct joining_type_stringpool_t *)0)->joining_type_stringpool_str14, UC_JOINING_TYPE_R }, { (int)(size_t)&((struct joining_type_stringpool_t *)0)->joining_type_stringpool_str15, UC_JOINING_TYPE_D },
  { (int)(size_t)&((struct joining_type_stringpool_t *)0)->joining_type_stringpool_str16, UC_JOINING_TYPE_D }, { (int)(size_t)&((struct joining_type_stringpool_t *)0)->joining_type_stringpool_str17, UC_JOINING_TYPE_T }, { (int)(size_t)&((struct joining_type_stringpool_t *)0)->joining_type_stringpool_str18, UC_JOINING_TYPE_U }, { (int)(size_t)&((struct joining_type_stringpool_t *)0)->joining_type_stringpool_str19, UC_JOINING_TYPE_U }, { (int)(size_t)&((struct joining_type_stringpool_t *)0)->joining_type_stringpool_str20, UC_JOINING_TYPE_C }, { (int)(size_t)&((struct joining_type_stringpool_t *)0)->joining_type_stringpool_str21, UC_JOINING_TYPE_C }
};

c_fn static const struct named_joining_type * uc_joining_type_lookup(const char * str, size_t len) {
  if (len <= 13 && len >= 1) {
    unsigned int key = joining_type_hash(str, len);
    if (key <= 21) {
      int o = joining_type_names[key].name;
      if (o >= 0) {
        const char * s = o + ((const char *)&joining_type_stringpool_contents);
        if ((((unsigned char)*str ^ (unsigned char)*s) & ~32) == 0 && !gperf_case_strcmp(str, s))
          return &joining_type_names[key];
      }
    }
  }
  return (struct named_joining_type *)0;
}

c_fn int uc_joining_type_byname(const char * joining_type_name) {
  size_t len = strlen(joining_type_name);
  if (len <= 13) {
    char buf[14];
    {
      const char * p = joining_type_name;
      char * q = buf;
      for (; ; p++, q++) {
        char c = *p;
        if (c == '_' || c == '-')
          c = ' ';
        *q = c;
        if (c == '\x00')
          break;
      }
    }
    const struct named_joining_type * found = uc_joining_type_lookup(buf, len);
    if (found != ((void *)0))
      return found->joining_type;
  }
  return -1;
}

c_tu_end sourceTU

end Libunistring.LibUnictype.JoiningtypeByname
