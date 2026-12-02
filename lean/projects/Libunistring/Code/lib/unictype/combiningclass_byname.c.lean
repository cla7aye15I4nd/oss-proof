import C99.DSL

set_option maxRecDepth 2000000
set_option maxHeartbeats 0

namespace Libunistring.LibUnictype.CombiningclassByname

open C99

c_tu_begin sourceTU "lib/unictype/combiningclass_byname.c"


c_typedef unsigned long size_t;

c_enum {
  UC_CCC_NR = 0,
  UC_CCC_OV = 1,
  UC_CCC_NK = 7,
  UC_CCC_KV = 8,
  UC_CCC_VR = 9,
  UC_CCC_ATBL = 200,
  UC_CCC_ATB = 202,
  UC_CCC_ATA = 214,
  UC_CCC_ATAR = 216,
  UC_CCC_BL = 218,
  UC_CCC_B = 220,
  UC_CCC_BR = 222,
  UC_CCC_L = 224,
  UC_CCC_R = 226,
  UC_CCC_AL = 228,
  UC_CCC_A = 230,
  UC_CCC_AR = 232,
  UC_CCC_DB = 233,
  UC_CCC_DA = 234,
  UC_CCC_IS = 240
};

c_pp "extern int uc_combining_class_byname(const char *) __attribute__((pure));"
c_proto extern int uc_combining_class_byname(const char * ccc_name);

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

c_struct named_combining_class {
  int name;
  int combining_class;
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

c_fn static inline unsigned int combining_class_hash(const char * str, size_t len) {
  static const unsigned char asso_values[256] = {
    67, 67, 67, 67, 67, 67, 67, 67,
    67, 67, 67, 67, 67, 67, 67, 67,
    67, 67, 67, 67, 67, 67, 67, 67,
    67, 67, 67, 67, 67, 67, 67, 67,
    28, 67, 67, 67, 67, 67, 67, 67,
    67, 67, 67, 67, 67, 67, 67, 67,
    67, 67, 67, 67, 67, 67, 67, 67,
    67, 67, 67, 67, 67, 67, 67, 67,
    67, 4, 1, 67, 31, 1, 67, 2,
    8, 6, 67, 47, 15, 67, 11, 1,
    67, 67, 9, 6, 10, 3, 2, 22,
    67, 13, 67, 67, 67, 67, 67, 67,
    67, 4, 1, 67, 31, 1, 67, 2,
    8, 6, 67, 47, 15, 67, 11, 1,
    67, 67, 9, 6, 10, 3, 2, 22,
    67, 13, 67, 67, 67, 67, 67, 67,
    67, 67, 67, 67, 67, 67, 67, 67,
    67, 67, 67, 67, 67, 67, 67, 67,
    67, 67, 67, 67, 67, 67, 67, 67,
    67, 67, 67, 67, 67, 67, 67, 67,
    67, 67, 67, 67, 67, 67, 67, 67,
    67, 67, 67, 67, 67, 67, 67, 67,
    67, 67, 67, 67, 67, 67, 67, 67,
    67, 67, 67, 67, 67, 67, 67, 67,
    67, 67, 67, 67, 67, 67, 67, 67,
    67, 67, 67, 67, 67, 67, 67, 67,
    67, 67, 67, 67, 67, 67, 67, 67,
    67, 67, 67, 67, 67, 67, 67, 67,
    67, 67, 67, 67, 67, 67, 67, 67,
    67, 67, 67, 67, 67, 67, 67, 67,
    67, 67, 67, 67, 67, 67, 67, 67,
    67, 67, 67, 67, 67, 67, 67, 67
  };
  unsigned int hval = len;
  switch (hval) {
  default:
    hval += asso_values[(unsigned char)str[5]];
  __c_fallthrough;
  case 5:
  case 4:
  case 3:
  case 2:
  case 1:
    hval += asso_values[(unsigned char)str[0]];
  break;
  }
  return hval + asso_values[(unsigned char)str[len - 1]];
}

c_struct combining_class_stringpool_t {
  char combining_class_stringpool_str3[2];
  char combining_class_stringpool_str5[3];
  char combining_class_stringpool_str8[4];
  char combining_class_stringpool_str9[2];
  char combining_class_stringpool_str10[6];
  char combining_class_stringpool_str11[4];
  char combining_class_stringpool_str12[3];
  char combining_class_stringpool_str13[3];
  char combining_class_stringpool_str14[3];
  char combining_class_stringpool_str15[3];
  char combining_class_stringpool_str16[7];
  char combining_class_stringpool_str17[5];
  char combining_class_stringpool_str18[3];
  char combining_class_stringpool_str19[2];
  char combining_class_stringpool_str20[6];
  char combining_class_stringpool_str21[3];
  char combining_class_stringpool_str22[3];
  char combining_class_stringpool_str23[5];
  char combining_class_stringpool_str24[6];
  char combining_class_stringpool_str25[8];
  char combining_class_stringpool_str26[14];
  char combining_class_stringpool_str27[15];
  char combining_class_stringpool_str28[6];
  char combining_class_stringpool_str29[5];
  char combining_class_stringpool_str30[11];
  char combining_class_stringpool_str31[2];
  char combining_class_stringpool_str32[14];
  char combining_class_stringpool_str33[11];
  char combining_class_stringpool_str34[3];
  char combining_class_stringpool_str35[10];
  char combining_class_stringpool_str36[15];
  char combining_class_stringpool_str37[3];
  char combining_class_stringpool_str38[10];
  char combining_class_stringpool_str39[18];
  char combining_class_stringpool_str40[19];
  char combining_class_stringpool_str41[20];
  char combining_class_stringpool_str42[21];
  char combining_class_stringpool_str44[12];
  char combining_class_stringpool_str45[13];
  char combining_class_stringpool_str47[14];
  char combining_class_stringpool_str48[15];
  char combining_class_stringpool_str49[11];
  char combining_class_stringpool_str50[12];
  char combining_class_stringpool_str51[3];
  char combining_class_stringpool_str52[11];
  char combining_class_stringpool_str53[12];
  char combining_class_stringpool_str55[13];
  char combining_class_stringpool_str56[14];
  char combining_class_stringpool_str60[3];
  char combining_class_stringpool_str61[12];
  char combining_class_stringpool_str63[13];
  char combining_class_stringpool_str65[12];
  char combining_class_stringpool_str66[13];
};

c_global static const struct combining_class_stringpool_t combining_class_stringpool_contents = {
  "B", "OV", "ATB", "A", "Above", "ATA", "BR", "VR",
  "IS", "AR", "Virama", "ATAR", "BL", "R", "Nukta", "AL",
  "NR", "ATBL", "Right", "Overlay", "AttachedAbove", "Attached Above", "Below", "Left",
  "BelowRight", "L", "IotaSubscript", "AboveRight", "DB", "BelowLeft", "Iota Subscript", "DA",
  "AboveLeft", "AttachedBelowLeft", "AttachedAboveRight", "Attached Below Left", "Attached Above Right", "DoubleAbove", "Double Above", "AttachedBelow",
  "Attached Below", "Below Left", "Below Right", "KV", "Above Left", "Above Right", "NotReordered", "Not Reordered",
  "NK", "KanaVoicing", "Kana Voicing", "DoubleBelow", "Double Below"
};

c_global static const struct named_combining_class combining_class_names[67] = {
  { -1, 0 }, { -1, 0 }, { -1, 0 }, { (int)(size_t)&((struct combining_class_stringpool_t *)0)->combining_class_stringpool_str3, UC_CCC_B }, { -1, 0 }, { (int)(size_t)&((struct combining_class_stringpool_t *)0)->combining_class_stringpool_str5, UC_CCC_OV }, { -1, 0 }, { -1, 0 },
  { (int)(size_t)&((struct combining_class_stringpool_t *)0)->combining_class_stringpool_str8, UC_CCC_ATB }, { (int)(size_t)&((struct combining_class_stringpool_t *)0)->combining_class_stringpool_str9, UC_CCC_A }, { (int)(size_t)&((struct combining_class_stringpool_t *)0)->combining_class_stringpool_str10, UC_CCC_A }, { (int)(size_t)&((struct combining_class_stringpool_t *)0)->combining_class_stringpool_str11, UC_CCC_ATA }, { (int)(size_t)&((struct combining_class_stringpool_t *)0)->combining_class_stringpool_str12, UC_CCC_BR }, { (int)(size_t)&((struct combining_class_stringpool_t *)0)->combining_class_stringpool_str13, UC_CCC_VR }, { (int)(size_t)&((struct combining_class_stringpool_t *)0)->combining_class_stringpool_str14, UC_CCC_IS }, { (int)(size_t)&((struct combining_class_stringpool_t *)0)->combining_class_stringpool_str15, UC_CCC_AR },
  { (int)(size_t)&((struct combining_class_stringpool_t *)0)->combining_class_stringpool_str16, UC_CCC_VR }, { (int)(size_t)&((struct combining_class_stringpool_t *)0)->combining_class_stringpool_str17, UC_CCC_ATAR }, { (int)(size_t)&((struct combining_class_stringpool_t *)0)->combining_class_stringpool_str18, UC_CCC_BL }, { (int)(size_t)&((struct combining_class_stringpool_t *)0)->combining_class_stringpool_str19, UC_CCC_R }, { (int)(size_t)&((struct combining_class_stringpool_t *)0)->combining_class_stringpool_str20, UC_CCC_NK }, { (int)(size_t)&((struct combining_class_stringpool_t *)0)->combining_class_stringpool_str21, UC_CCC_AL }, { (int)(size_t)&((struct combining_class_stringpool_t *)0)->combining_class_stringpool_str22, UC_CCC_NR }, { (int)(size_t)&((struct combining_class_stringpool_t *)0)->combining_class_stringpool_str23, UC_CCC_ATBL },
  { (int)(size_t)&((struct combining_class_stringpool_t *)0)->combining_class_stringpool_str24, UC_CCC_R }, { (int)(size_t)&((struct combining_class_stringpool_t *)0)->combining_class_stringpool_str25, UC_CCC_OV }, { (int)(size_t)&((struct combining_class_stringpool_t *)0)->combining_class_stringpool_str26, UC_CCC_ATA }, { (int)(size_t)&((struct combining_class_stringpool_t *)0)->combining_class_stringpool_str27, UC_CCC_ATA }, { (int)(size_t)&((struct combining_class_stringpool_t *)0)->combining_class_stringpool_str28, UC_CCC_B }, { (int)(size_t)&((struct combining_class_stringpool_t *)0)->combining_class_stringpool_str29, UC_CCC_L }, { (int)(size_t)&((struct combining_class_stringpool_t *)0)->combining_class_stringpool_str30, UC_CCC_BR }, { (int)(size_t)&((struct combining_class_stringpool_t *)0)->combining_class_stringpool_str31, UC_CCC_L },
  { (int)(size_t)&((struct combining_class_stringpool_t *)0)->combining_class_stringpool_str32, UC_CCC_IS }, { (int)(size_t)&((struct combining_class_stringpool_t *)0)->combining_class_stringpool_str33, UC_CCC_AR }, { (int)(size_t)&((struct combining_class_stringpool_t *)0)->combining_class_stringpool_str34, UC_CCC_DB }, { (int)(size_t)&((struct combining_class_stringpool_t *)0)->combining_class_stringpool_str35, UC_CCC_BL }, { (int)(size_t)&((struct combining_class_stringpool_t *)0)->combining_class_stringpool_str36, UC_CCC_IS }, { (int)(size_t)&((struct combining_class_stringpool_t *)0)->combining_class_stringpool_str37, UC_CCC_DA }, { (int)(size_t)&((struct combining_class_stringpool_t *)0)->combining_class_stringpool_str38, UC_CCC_AL }, { (int)(size_t)&((struct combining_class_stringpool_t *)0)->combining_class_stringpool_str39, UC_CCC_ATBL },
  { (int)(size_t)&((struct combining_class_stringpool_t *)0)->combining_class_stringpool_str40, UC_CCC_ATAR }, { (int)(size_t)&((struct combining_class_stringpool_t *)0)->combining_class_stringpool_str41, UC_CCC_ATBL }, { (int)(size_t)&((struct combining_class_stringpool_t *)0)->combining_class_stringpool_str42, UC_CCC_ATAR }, { -1, 0 }, { (int)(size_t)&((struct combining_class_stringpool_t *)0)->combining_class_stringpool_str44, UC_CCC_DA }, { (int)(size_t)&((struct combining_class_stringpool_t *)0)->combining_class_stringpool_str45, UC_CCC_DA }, { -1, 0 }, { (int)(size_t)&((struct combining_class_stringpool_t *)0)->combining_class_stringpool_str47, UC_CCC_ATB },
  { (int)(size_t)&((struct combining_class_stringpool_t *)0)->combining_class_stringpool_str48, UC_CCC_ATB }, { (int)(size_t)&((struct combining_class_stringpool_t *)0)->combining_class_stringpool_str49, UC_CCC_BL }, { (int)(size_t)&((struct combining_class_stringpool_t *)0)->combining_class_stringpool_str50, UC_CCC_BR }, { (int)(size_t)&((struct combining_class_stringpool_t *)0)->combining_class_stringpool_str51, UC_CCC_KV }, { (int)(size_t)&((struct combining_class_stringpool_t *)0)->combining_class_stringpool_str52, UC_CCC_AL }, { (int)(size_t)&((struct combining_class_stringpool_t *)0)->combining_class_stringpool_str53, UC_CCC_AR }, { -1, 0 }, { (int)(size_t)&((struct combining_class_stringpool_t *)0)->combining_class_stringpool_str55, UC_CCC_NR },
  { (int)(size_t)&((struct combining_class_stringpool_t *)0)->combining_class_stringpool_str56, UC_CCC_NR }, { -1, 0 }, { -1, 0 }, { -1, 0 }, { (int)(size_t)&((struct combining_class_stringpool_t *)0)->combining_class_stringpool_str60, UC_CCC_NK }, { (int)(size_t)&((struct combining_class_stringpool_t *)0)->combining_class_stringpool_str61, UC_CCC_KV }, { -1, 0 }, { (int)(size_t)&((struct combining_class_stringpool_t *)0)->combining_class_stringpool_str63, UC_CCC_KV },
  { -1, 0 }, { (int)(size_t)&((struct combining_class_stringpool_t *)0)->combining_class_stringpool_str65, UC_CCC_DB }, { (int)(size_t)&((struct combining_class_stringpool_t *)0)->combining_class_stringpool_str66, UC_CCC_DB }
};

c_fn static const struct named_combining_class * uc_combining_class_lookup(const char * str, size_t len) {
  if (len <= 20 && len >= 1) {
    unsigned int key = combining_class_hash(str, len);
    if (key <= 66) {
      int o = combining_class_names[key].name;
      if (o >= 0) {
        const char * s = o + ((const char *)&combining_class_stringpool_contents);
        if ((((unsigned char)*str ^ (unsigned char)*s) & ~32) == 0 && !gperf_case_strcmp(str, s))
          return &combining_class_names[key];
      }
    }
  }
  return (struct named_combining_class *)0;
}

c_fn int uc_combining_class_byname(const char * ccc_name) {
  size_t len = strlen(ccc_name);
  if (len <= 20) {
    char buf[21];
    {
      const char * p = ccc_name;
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
    const struct named_combining_class * found = uc_combining_class_lookup(buf, len);
    if (found != ((void *)0))
      return found->combining_class;
  }
  return -1;
}

c_tu_end sourceTU

end Libunistring.LibUnictype.CombiningclassByname
