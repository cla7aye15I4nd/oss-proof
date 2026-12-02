import C99.DSL

set_option maxRecDepth 2000000
set_option maxHeartbeats 0

namespace Libunistring.LibUnictype.BidiByname

open C99

c_tu_begin sourceTU "lib/unictype/bidi_byname.c"


c_typedef unsigned long size_t;

c_enum {
  UC_BIDI_L,
  UC_BIDI_LRE,
  UC_BIDI_LRO,
  UC_BIDI_R,
  UC_BIDI_AL,
  UC_BIDI_RLE,
  UC_BIDI_RLO,
  UC_BIDI_PDF,
  UC_BIDI_EN,
  UC_BIDI_ES,
  UC_BIDI_ET,
  UC_BIDI_AN,
  UC_BIDI_CS,
  UC_BIDI_NSM,
  UC_BIDI_BN,
  UC_BIDI_B,
  UC_BIDI_S,
  UC_BIDI_WS,
  UC_BIDI_ON,
  UC_BIDI_LRI,
  UC_BIDI_RLI,
  UC_BIDI_FSI,
  UC_BIDI_PDI
};

c_pp "extern int uc_bidi_class_byname(const char *) __attribute__((pure));"
c_proto extern int uc_bidi_class_byname(const char * bidi_class_name);

c_pp "extern int uc_bidi_category_byname(const char *) __attribute__((pure));"
c_proto extern int uc_bidi_category_byname(const char * category_name);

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

c_struct named_bidi_class {
  int name;
  int bidi_class;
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

c_fn static inline unsigned int bidi_class_hash(const char * str, size_t len) {
  static const unsigned char asso_values[256] = {
    88, 88, 88, 88, 88, 88, 88, 88,
    88, 88, 88, 88, 88, 88, 88, 88,
    88, 88, 88, 88, 88, 88, 88, 88,
    88, 88, 88, 88, 88, 88, 88, 88,
    14, 88, 88, 88, 88, 88, 88, 88,
    88, 88, 88, 88, 88, 88, 88, 88,
    88, 88, 88, 88, 88, 88, 88, 88,
    88, 88, 88, 88, 88, 88, 88, 88,
    88, 5, 31, 22, 88, 2, 53, 2,
    48, 11, 88, 52, 5, 60, 2, 9,
    4, 88, 2, 34, 30, 41, 88, 28,
    88, 88, 88, 88, 88, 88, 88, 88,
    88, 5, 31, 22, 88, 2, 53, 2,
    48, 11, 88, 52, 5, 60, 2, 9,
    4, 88, 2, 34, 30, 41, 88, 28,
    88, 88, 88, 88, 88, 88, 88, 88,
    88, 88, 88, 88, 88, 88, 88, 88,
    88, 88, 88, 88, 88, 88, 88, 88,
    88, 88, 88, 88, 88, 88, 88, 88,
    88, 88, 88, 88, 88, 88, 88, 88,
    88, 88, 88, 88, 88, 88, 88, 88,
    88, 88, 88, 88, 88, 88, 88, 88,
    88, 88, 88, 88, 88, 88, 88, 88,
    88, 88, 88, 88, 88, 88, 88, 88,
    88, 88, 88, 88, 88, 88, 88, 88,
    88, 88, 88, 88, 88, 88, 88, 88,
    88, 88, 88, 88, 88, 88, 88, 88,
    88, 88, 88, 88, 88, 88, 88, 88,
    88, 88, 88, 88, 88, 88, 88, 88,
    88, 88, 88, 88, 88, 88, 88, 88,
    88, 88, 88, 88, 88, 88, 88, 88,
    88, 88, 88, 88, 88, 88, 88, 88
  };
  unsigned int hval = len;
  switch (hval) {
  default:
    hval += asso_values[(unsigned char)str[8]];
  __c_fallthrough;
  case 8:
  case 7:
  case 6:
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

c_struct bidi_class_stringpool_t {
  char bidi_class_stringpool_str5[2];
  char bidi_class_stringpool_str6[3];
  char bidi_class_stringpool_str7[4];
  char bidi_class_stringpool_str9[3];
  char bidi_class_stringpool_str10[4];
  char bidi_class_stringpool_str11[2];
  char bidi_class_stringpool_str12[3];
  char bidi_class_stringpool_str13[3];
  char bidi_class_stringpool_str14[4];
  char bidi_class_stringpool_str16[4];
  char bidi_class_stringpool_str17[4];
  char bidi_class_stringpool_str18[4];
  char bidi_class_stringpool_str19[4];
  char bidi_class_stringpool_str20[15];
  char bidi_class_stringpool_str22[14];
  char bidi_class_stringpool_str24[19];
  char bidi_class_stringpool_str25[20];
  char bidi_class_stringpool_str26[21];
  char bidi_class_stringpool_str27[19];
  char bidi_class_stringpool_str28[20];
  char bidi_class_stringpool_str29[21];
  char bidi_class_stringpool_str30[22];
  char bidi_class_stringpool_str31[23];
  char bidi_class_stringpool_str32[24];
  char bidi_class_stringpool_str33[16];
  char bidi_class_stringpool_str34[3];
  char bidi_class_stringpool_str35[3];
  char bidi_class_stringpool_str36[19];
  char bidi_class_stringpool_str37[20];
  char bidi_class_stringpool_str38[3];
  char bidi_class_stringpool_str39[22];
  char bidi_class_stringpool_str40[23];
  char bidi_class_stringpool_str41[24];
  char bidi_class_stringpool_str42[17];
  char bidi_class_stringpool_str43[16];
  char bidi_class_stringpool_str45[12];
  char bidi_class_stringpool_str46[12];
  char bidi_class_stringpool_str48[12];
  char bidi_class_stringpool_str49[13];
  char bidi_class_stringpool_str50[14];
  char bidi_class_stringpool_str51[24];
  char bidi_class_stringpool_str52[19];
  char bidi_class_stringpool_str53[16];
  char bidi_class_stringpool_str54[17];
  char bidi_class_stringpool_str55[18];
  char bidi_class_stringpool_str56[13];
  char bidi_class_stringpool_str57[22];
  char bidi_class_stringpool_str58[3];
  char bidi_class_stringpool_str59[14];
  char bidi_class_stringpool_str60[4];
  char bidi_class_stringpool_str61[14];
  char bidi_class_stringpool_str62[11];
  char bidi_class_stringpool_str63[2];
  char bidi_class_stringpool_str64[3];
  char bidi_class_stringpool_str65[4];
  char bidi_class_stringpool_str66[17];
  char bidi_class_stringpool_str67[4];
  char bidi_class_stringpool_str68[14];
  char bidi_class_stringpool_str69[2];
  char bidi_class_stringpool_str70[15];
  char bidi_class_stringpool_str71[16];
  char bidi_class_stringpool_str72[19];
  char bidi_class_stringpool_str73[20];
  char bidi_class_stringpool_str77[21];
  char bidi_class_stringpool_str78[23];
  char bidi_class_stringpool_str79[13];
  char bidi_class_stringpool_str82[19];
  char bidi_class_stringpool_str84[21];
  char bidi_class_stringpool_str87[18];
};

c_global static const struct bidi_class_stringpool_t bidi_class_stringpool_contents = {
  "R", "EN", "RLE", "AN", "LRE", "L", "AL", "ON",
  "RLO", "RLI", "LRO", "PDI", "LRI", "EuropeanNumber", "Arabic Letter", "RightToLeftIsolate",
  "RightToLeftOverride", "RightToLeftEmbedding", "LeftToRightIsolate", "LeftToRightOverride", "LeftToRightEmbedding", "Left To Right Isolate", "Left To Right Override", "Left To Right Embedding",
  "European Number", "ET", "BN", "European Separator", "European Terminator", "ES", "Right To Left Isolate", "Right To Left Override",
  "Right To Left Embedding", "Common Separator", "CommonSeparator", "RightToLeft", "White Space", "LeftToRight", "ArabicLetter", "Left To Right",
  "Pop Directional Isolate", "EuropeanTerminator", "BoundaryNeutral", "SegmentSeparator", "EuropeanSeparator", "OtherNeutral", "PopDirectionalIsolate", "CS",
  "Right To Left", "PDF", "Arabic Number", "WhiteSpace", "B", "WS", "NSM", "Boundary Neutral",
  "FSI", "Other Neutral", "S", "NonspacingMark", "Nonspacing Mark", "ParagraphSeparator", "Paragraph Separator", "First Strong Isolate",
  "Pop Directional Format", "ArabicNumber", "FirstStrongIsolate", "PopDirectionalFormat", "Segment Separator"
};

c_global static const struct named_bidi_class bidi_class_names[88] = {
  { -1, 0 }, { -1, 0 }, { -1, 0 }, { -1, 0 }, { -1, 0 }, { (int)(size_t)&((struct bidi_class_stringpool_t *)0)->bidi_class_stringpool_str5, UC_BIDI_R }, { (int)(size_t)&((struct bidi_class_stringpool_t *)0)->bidi_class_stringpool_str6, UC_BIDI_EN }, { (int)(size_t)&((struct bidi_class_stringpool_t *)0)->bidi_class_stringpool_str7, UC_BIDI_RLE },
  { -1, 0 }, { (int)(size_t)&((struct bidi_class_stringpool_t *)0)->bidi_class_stringpool_str9, UC_BIDI_AN }, { (int)(size_t)&((struct bidi_class_stringpool_t *)0)->bidi_class_stringpool_str10, UC_BIDI_LRE }, { (int)(size_t)&((struct bidi_class_stringpool_t *)0)->bidi_class_stringpool_str11, UC_BIDI_L }, { (int)(size_t)&((struct bidi_class_stringpool_t *)0)->bidi_class_stringpool_str12, UC_BIDI_AL }, { (int)(size_t)&((struct bidi_class_stringpool_t *)0)->bidi_class_stringpool_str13, UC_BIDI_ON }, { (int)(size_t)&((struct bidi_class_stringpool_t *)0)->bidi_class_stringpool_str14, UC_BIDI_RLO }, { -1, 0 },
  { (int)(size_t)&((struct bidi_class_stringpool_t *)0)->bidi_class_stringpool_str16, UC_BIDI_RLI }, { (int)(size_t)&((struct bidi_class_stringpool_t *)0)->bidi_class_stringpool_str17, UC_BIDI_LRO }, { (int)(size_t)&((struct bidi_class_stringpool_t *)0)->bidi_class_stringpool_str18, UC_BIDI_PDI }, { (int)(size_t)&((struct bidi_class_stringpool_t *)0)->bidi_class_stringpool_str19, UC_BIDI_LRI }, { (int)(size_t)&((struct bidi_class_stringpool_t *)0)->bidi_class_stringpool_str20, UC_BIDI_EN }, { -1, 0 }, { (int)(size_t)&((struct bidi_class_stringpool_t *)0)->bidi_class_stringpool_str22, UC_BIDI_AL }, { -1, 0 },
  { (int)(size_t)&((struct bidi_class_stringpool_t *)0)->bidi_class_stringpool_str24, UC_BIDI_RLI }, { (int)(size_t)&((struct bidi_class_stringpool_t *)0)->bidi_class_stringpool_str25, UC_BIDI_RLO }, { (int)(size_t)&((struct bidi_class_stringpool_t *)0)->bidi_class_stringpool_str26, UC_BIDI_RLE }, { (int)(size_t)&((struct bidi_class_stringpool_t *)0)->bidi_class_stringpool_str27, UC_BIDI_LRI }, { (int)(size_t)&((struct bidi_class_stringpool_t *)0)->bidi_class_stringpool_str28, UC_BIDI_LRO }, { (int)(size_t)&((struct bidi_class_stringpool_t *)0)->bidi_class_stringpool_str29, UC_BIDI_LRE }, { (int)(size_t)&((struct bidi_class_stringpool_t *)0)->bidi_class_stringpool_str30, UC_BIDI_LRI }, { (int)(size_t)&((struct bidi_class_stringpool_t *)0)->bidi_class_stringpool_str31, UC_BIDI_LRO },
  { (int)(size_t)&((struct bidi_class_stringpool_t *)0)->bidi_class_stringpool_str32, UC_BIDI_LRE }, { (int)(size_t)&((struct bidi_class_stringpool_t *)0)->bidi_class_stringpool_str33, UC_BIDI_EN }, { (int)(size_t)&((struct bidi_class_stringpool_t *)0)->bidi_class_stringpool_str34, UC_BIDI_ET }, { (int)(size_t)&((struct bidi_class_stringpool_t *)0)->bidi_class_stringpool_str35, UC_BIDI_BN }, { (int)(size_t)&((struct bidi_class_stringpool_t *)0)->bidi_class_stringpool_str36, UC_BIDI_ES }, { (int)(size_t)&((struct bidi_class_stringpool_t *)0)->bidi_class_stringpool_str37, UC_BIDI_ET }, { (int)(size_t)&((struct bidi_class_stringpool_t *)0)->bidi_class_stringpool_str38, UC_BIDI_ES }, { (int)(size_t)&((struct bidi_class_stringpool_t *)0)->bidi_class_stringpool_str39, UC_BIDI_RLI },
  { (int)(size_t)&((struct bidi_class_stringpool_t *)0)->bidi_class_stringpool_str40, UC_BIDI_RLO }, { (int)(size_t)&((struct bidi_class_stringpool_t *)0)->bidi_class_stringpool_str41, UC_BIDI_RLE }, { (int)(size_t)&((struct bidi_class_stringpool_t *)0)->bidi_class_stringpool_str42, UC_BIDI_CS }, { (int)(size_t)&((struct bidi_class_stringpool_t *)0)->bidi_class_stringpool_str43, UC_BIDI_CS }, { -1, 0 }, { (int)(size_t)&((struct bidi_class_stringpool_t *)0)->bidi_class_stringpool_str45, UC_BIDI_R }, { (int)(size_t)&((struct bidi_class_stringpool_t *)0)->bidi_class_stringpool_str46, UC_BIDI_WS }, { -1, 0 },
  { (int)(size_t)&((struct bidi_class_stringpool_t *)0)->bidi_class_stringpool_str48, UC_BIDI_L }, { (int)(size_t)&((struct bidi_class_stringpool_t *)0)->bidi_class_stringpool_str49, UC_BIDI_AL }, { (int)(size_t)&((struct bidi_class_stringpool_t *)0)->bidi_class_stringpool_str50, UC_BIDI_L }, { (int)(size_t)&((struct bidi_class_stringpool_t *)0)->bidi_class_stringpool_str51, UC_BIDI_PDI }, { (int)(size_t)&((struct bidi_class_stringpool_t *)0)->bidi_class_stringpool_str52, UC_BIDI_ET }, { (int)(size_t)&((struct bidi_class_stringpool_t *)0)->bidi_class_stringpool_str53, UC_BIDI_BN }, { (int)(size_t)&((struct bidi_class_stringpool_t *)0)->bidi_class_stringpool_str54, UC_BIDI_S }, { (int)(size_t)&((struct bidi_class_stringpool_t *)0)->bidi_class_stringpool_str55, UC_BIDI_ES },
  { (int)(size_t)&((struct bidi_class_stringpool_t *)0)->bidi_class_stringpool_str56, UC_BIDI_ON }, { (int)(size_t)&((struct bidi_class_stringpool_t *)0)->bidi_class_stringpool_str57, UC_BIDI_PDI }, { (int)(size_t)&((struct bidi_class_stringpool_t *)0)->bidi_class_stringpool_str58, UC_BIDI_CS }, { (int)(size_t)&((struct bidi_class_stringpool_t *)0)->bidi_class_stringpool_str59, UC_BIDI_R }, { (int)(size_t)&((struct bidi_class_stringpool_t *)0)->bidi_class_stringpool_str60, UC_BIDI_PDF }, { (int)(size_t)&((struct bidi_class_stringpool_t *)0)->bidi_class_stringpool_str61, UC_BIDI_AN }, { (int)(size_t)&((struct bidi_class_stringpool_t *)0)->bidi_class_stringpool_str62, UC_BIDI_WS }, { (int)(size_t)&((struct bidi_class_stringpool_t *)0)->bidi_class_stringpool_str63, UC_BIDI_B },
  { (int)(size_t)&((struct bidi_class_stringpool_t *)0)->bidi_class_stringpool_str64, UC_BIDI_WS }, { (int)(size_t)&((struct bidi_class_stringpool_t *)0)->bidi_class_stringpool_str65, UC_BIDI_NSM }, { (int)(size_t)&((struct bidi_class_stringpool_t *)0)->bidi_class_stringpool_str66, UC_BIDI_BN }, { (int)(size_t)&((struct bidi_class_stringpool_t *)0)->bidi_class_stringpool_str67, UC_BIDI_FSI }, { (int)(size_t)&((struct bidi_class_stringpool_t *)0)->bidi_class_stringpool_str68, UC_BIDI_ON }, { (int)(size_t)&((struct bidi_class_stringpool_t *)0)->bidi_class_stringpool_str69, UC_BIDI_S }, { (int)(size_t)&((struct bidi_class_stringpool_t *)0)->bidi_class_stringpool_str70, UC_BIDI_NSM }, { (int)(size_t)&((struct bidi_class_stringpool_t *)0)->bidi_class_stringpool_str71, UC_BIDI_NSM },
  { (int)(size_t)&((struct bidi_class_stringpool_t *)0)->bidi_class_stringpool_str72, UC_BIDI_B }, { (int)(size_t)&((struct bidi_class_stringpool_t *)0)->bidi_class_stringpool_str73, UC_BIDI_B }, { -1, 0 }, { -1, 0 }, { -1, 0 }, { (int)(size_t)&((struct bidi_class_stringpool_t *)0)->bidi_class_stringpool_str77, UC_BIDI_FSI }, { (int)(size_t)&((struct bidi_class_stringpool_t *)0)->bidi_class_stringpool_str78, UC_BIDI_PDF }, { (int)(size_t)&((struct bidi_class_stringpool_t *)0)->bidi_class_stringpool_str79, UC_BIDI_AN },
  { -1, 0 }, { -1, 0 }, { (int)(size_t)&((struct bidi_class_stringpool_t *)0)->bidi_class_stringpool_str82, UC_BIDI_FSI }, { -1, 0 }, { (int)(size_t)&((struct bidi_class_stringpool_t *)0)->bidi_class_stringpool_str84, UC_BIDI_PDF }, { -1, 0 }, { -1, 0 }, { (int)(size_t)&((struct bidi_class_stringpool_t *)0)->bidi_class_stringpool_str87, UC_BIDI_S }
};

c_fn static const struct named_bidi_class * uc_bidi_class_lookup(const char * str, size_t len) {
  if (len <= 23 && len >= 1) {
    unsigned int key = bidi_class_hash(str, len);
    if (key <= 87) {
      int o = bidi_class_names[key].name;
      if (o >= 0) {
        const char * s = o + ((const char *)&bidi_class_stringpool_contents);
        if ((((unsigned char)*str ^ (unsigned char)*s) & ~32) == 0 && !gperf_case_strcmp(str, s))
          return &bidi_class_names[key];
      }
    }
  }
  return (struct named_bidi_class *)0;
}

c_fn int uc_bidi_class_byname(const char * bidi_class_name) {
  size_t len = strlen(bidi_class_name);
  if (len <= 23) {
    char buf[24];
    {
      const char * p = bidi_class_name;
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
    const struct named_bidi_class * found = uc_bidi_class_lookup(buf, len);
    if (found != ((void *)0))
      return found->bidi_class;
  }
  return -1;
}

c_fn int uc_bidi_category_byname(const char * category_name) {
  return uc_bidi_class_byname(category_name);
}

c_tu_end sourceTU

end Libunistring.LibUnictype.BidiByname
