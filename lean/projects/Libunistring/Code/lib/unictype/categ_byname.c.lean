import C99.DSL

set_option maxRecDepth 2000000
set_option maxHeartbeats 0

namespace Libunistring.LibUnictype.CategByname

open C99

c_tu_begin sourceTU "lib/unictype/categ_byname.c"


c_typedef unsigned long size_t;

c_typedef unsigned int __uint32_t;

c_typedef __uint32_t uint32_t;

c_typedef uint32_t ucs4_t;

c_typedef struct {
  uint32_t bitmask : 31;
  unsigned int generic : 1;
  union {
    const void * table;
    _Bool (*lookup_fn)(ucs4_t, uint32_t);
  } lookup;
} uc_general_category_t;

c_global extern const uc_general_category_t UC_CATEGORY_L;

c_global extern const uc_general_category_t UC_CATEGORY_LC;

c_global extern const uc_general_category_t UC_CATEGORY_Lu;

c_global extern const uc_general_category_t UC_CATEGORY_Ll;

c_global extern const uc_general_category_t UC_CATEGORY_Lt;

c_global extern const uc_general_category_t UC_CATEGORY_Lm;

c_global extern const uc_general_category_t UC_CATEGORY_Lo;

c_global extern const uc_general_category_t UC_CATEGORY_M;

c_global extern const uc_general_category_t UC_CATEGORY_Mn;

c_global extern const uc_general_category_t UC_CATEGORY_Mc;

c_global extern const uc_general_category_t UC_CATEGORY_Me;

c_global extern const uc_general_category_t UC_CATEGORY_N;

c_global extern const uc_general_category_t UC_CATEGORY_Nd;

c_global extern const uc_general_category_t UC_CATEGORY_Nl;

c_global extern const uc_general_category_t UC_CATEGORY_No;

c_global extern const uc_general_category_t UC_CATEGORY_P;

c_global extern const uc_general_category_t UC_CATEGORY_Pc;

c_global extern const uc_general_category_t UC_CATEGORY_Pd;

c_global extern const uc_general_category_t UC_CATEGORY_Ps;

c_global extern const uc_general_category_t UC_CATEGORY_Pe;

c_global extern const uc_general_category_t UC_CATEGORY_Pi;

c_global extern const uc_general_category_t UC_CATEGORY_Pf;

c_global extern const uc_general_category_t UC_CATEGORY_Po;

c_global extern const uc_general_category_t UC_CATEGORY_S;

c_global extern const uc_general_category_t UC_CATEGORY_Sm;

c_global extern const uc_general_category_t UC_CATEGORY_Sc;

c_global extern const uc_general_category_t UC_CATEGORY_Sk;

c_global extern const uc_general_category_t UC_CATEGORY_So;

c_global extern const uc_general_category_t UC_CATEGORY_Z;

c_global extern const uc_general_category_t UC_CATEGORY_Zs;

c_global extern const uc_general_category_t UC_CATEGORY_Zl;

c_global extern const uc_general_category_t UC_CATEGORY_Zp;

c_global extern const uc_general_category_t UC_CATEGORY_C;

c_global extern const uc_general_category_t UC_CATEGORY_Cc;

c_global extern const uc_general_category_t UC_CATEGORY_Cf;

c_global extern const uc_general_category_t UC_CATEGORY_Cs;

c_global extern const uc_general_category_t UC_CATEGORY_Co;

c_global extern const uc_general_category_t UC_CATEGORY_Cn;

c_global extern const uc_general_category_t _UC_CATEGORY_NONE;

c_pp "extern uc_general_category_t uc_general_category_byname(const char *) __attribute__((pure));"
c_proto extern uc_general_category_t uc_general_category_byname(const char * category_name);

c_pp "extern void abort(void) __attribute__((nothrow, cold, noreturn));"
c_proto extern void abort(void);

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

c_enum {
  UC_CATEGORY_INDEX_L,
  UC_CATEGORY_INDEX_LC,
  UC_CATEGORY_INDEX_Lu,
  UC_CATEGORY_INDEX_Ll,
  UC_CATEGORY_INDEX_Lt,
  UC_CATEGORY_INDEX_Lm,
  UC_CATEGORY_INDEX_Lo,
  UC_CATEGORY_INDEX_M,
  UC_CATEGORY_INDEX_Mn,
  UC_CATEGORY_INDEX_Mc,
  UC_CATEGORY_INDEX_Me,
  UC_CATEGORY_INDEX_N,
  UC_CATEGORY_INDEX_Nd,
  UC_CATEGORY_INDEX_Nl,
  UC_CATEGORY_INDEX_No,
  UC_CATEGORY_INDEX_P,
  UC_CATEGORY_INDEX_Pc,
  UC_CATEGORY_INDEX_Pd,
  UC_CATEGORY_INDEX_Ps,
  UC_CATEGORY_INDEX_Pe,
  UC_CATEGORY_INDEX_Pi,
  UC_CATEGORY_INDEX_Pf,
  UC_CATEGORY_INDEX_Po,
  UC_CATEGORY_INDEX_S,
  UC_CATEGORY_INDEX_Sm,
  UC_CATEGORY_INDEX_Sc,
  UC_CATEGORY_INDEX_Sk,
  UC_CATEGORY_INDEX_So,
  UC_CATEGORY_INDEX_Z,
  UC_CATEGORY_INDEX_Zs,
  UC_CATEGORY_INDEX_Zl,
  UC_CATEGORY_INDEX_Zp,
  UC_CATEGORY_INDEX_C,
  UC_CATEGORY_INDEX_Cc,
  UC_CATEGORY_INDEX_Cf,
  UC_CATEGORY_INDEX_Cs,
  UC_CATEGORY_INDEX_Co,
  UC_CATEGORY_INDEX_Cn
};

c_struct named_category {
  int name;
  unsigned int category_index;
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

c_fn static inline unsigned int general_category_hash(const char * str, size_t len) {
  static const unsigned char asso_values[256] = {
    151, 151, 151, 151, 151, 151, 151, 151,
    151, 151, 151, 151, 151, 151, 151, 151,
    151, 151, 151, 151, 151, 151, 151, 151,
    151, 151, 151, 151, 151, 151, 151, 151,
    1, 151, 151, 151, 151, 151, 151, 151,
    151, 151, 151, 151, 151, 151, 151, 151,
    151, 151, 151, 151, 151, 151, 151, 151,
    151, 151, 151, 151, 151, 151, 151, 151,
    151, 16, 151, 1, 66, 21, 9, 25,
    151, 62, 151, 49, 0, 51, 4, 7,
    6, 151, 25, 42, 5, 8, 151, 151,
    151, 0, 45, 151, 151, 151, 151, 151,
    151, 16, 151, 1, 66, 21, 9, 25,
    151, 62, 151, 49, 0, 51, 4, 7,
    6, 151, 25, 42, 5, 8, 151, 151,
    151, 0, 45, 151, 151, 151, 151, 151,
    151, 151, 151, 151, 151, 151, 151, 151,
    151, 151, 151, 151, 151, 151, 151, 151,
    151, 151, 151, 151, 151, 151, 151, 151,
    151, 151, 151, 151, 151, 151, 151, 151,
    151, 151, 151, 151, 151, 151, 151, 151,
    151, 151, 151, 151, 151, 151, 151, 151,
    151, 151, 151, 151, 151, 151, 151, 151,
    151, 151, 151, 151, 151, 151, 151, 151,
    151, 151, 151, 151, 151, 151, 151, 151,
    151, 151, 151, 151, 151, 151, 151, 151,
    151, 151, 151, 151, 151, 151, 151, 151,
    151, 151, 151, 151, 151, 151, 151, 151,
    151, 151, 151, 151, 151, 151, 151, 151,
    151, 151, 151, 151, 151, 151, 151, 151,
    151, 151, 151, 151, 151, 151, 151, 151,
    151, 151, 151, 151, 151, 151, 151, 151
  };
  unsigned int hval = len;
  switch (hval) {
  default:
    hval += asso_values[(unsigned char)str[6]];
  __c_fallthrough;
  case 6:
  case 5:
  case 4:
  case 3:
  case 2:
    hval += asso_values[(unsigned char)str[1]];
  __c_fallthrough;
  case 1:
    hval += asso_values[(unsigned char)str[0]];
  break;
  }
  return hval + asso_values[(unsigned char)str[len - 1]];
}

c_struct general_category_stringpool_t {
  char general_category_stringpool_str1[2];
  char general_category_stringpool_str2[3];
  char general_category_stringpool_str3[2];
  char general_category_stringpool_str4[3];
  char general_category_stringpool_str5[3];
  char general_category_stringpool_str6[3];
  char general_category_stringpool_str9[2];
  char general_category_stringpool_str10[3];
  char general_category_stringpool_str11[3];
  char general_category_stringpool_str12[3];
  char general_category_stringpool_str13[2];
  char general_category_stringpool_str15[8];
  char general_category_stringpool_str16[3];
  char general_category_stringpool_str17[3];
  char general_category_stringpool_str18[3];
  char general_category_stringpool_str20[3];
  char general_category_stringpool_str21[3];
  char general_category_stringpool_str22[3];
  char general_category_stringpool_str23[12];
  char general_category_stringpool_str24[15];
  char general_category_stringpool_str25[16];
  char general_category_stringpool_str26[3];
  char general_category_stringpool_str27[7];
  char general_category_stringpool_str28[18];
  char general_category_stringpool_str29[17];
  char general_category_stringpool_str36[16];
  char general_category_stringpool_str37[21];
  char general_category_stringpool_str38[22];
  char general_category_stringpool_str39[18];
  char general_category_stringpool_str40[17];
  char general_category_stringpool_str41[17];
  char general_category_stringpool_str42[6];
  char general_category_stringpool_str43[7];
  char general_category_stringpool_str45[12];
  char general_category_stringpool_str46[3];
  char general_category_stringpool_str47[3];
  char general_category_stringpool_str48[7];
  char general_category_stringpool_str49[13];
  char general_category_stringpool_str50[3];
  char general_category_stringpool_str52[7];
  char general_category_stringpool_str53[13];
  char general_category_stringpool_str54[13];
  char general_category_stringpool_str55[3];
  char general_category_stringpool_str56[12];
  char general_category_stringpool_str58[3];
  char general_category_stringpool_str59[3];
  char general_category_stringpool_str60[14];
  char general_category_stringpool_str61[3];
  char general_category_stringpool_str62[13];
  char general_category_stringpool_str63[16];
  char general_category_stringpool_str64[17];
  char general_category_stringpool_str66[13];
  char general_category_stringpool_str69[12];
  char general_category_stringpool_str70[16];
  char general_category_stringpool_str71[17];
  char general_category_stringpool_str74[12];
  char general_category_stringpool_str75[15];
  char general_category_stringpool_str76[16];
  char general_category_stringpool_str78[12];
  char general_category_stringpool_str81[19];
  char general_category_stringpool_str82[20];
  char general_category_stringpool_str83[11];
  char general_category_stringpool_str84[12];
  char general_category_stringpool_str85[2];
  char general_category_stringpool_str87[3];
  char general_category_stringpool_str88[19];
  char general_category_stringpool_str89[20];
  char general_category_stringpool_str91[2];
  char general_category_stringpool_str92[3];
  char general_category_stringpool_str93[15];
  char general_category_stringpool_str94[16];
  char general_category_stringpool_str95[3];
  char general_category_stringpool_str96[10];
  char general_category_stringpool_str98[18];
  char general_category_stringpool_str99[17];
  char general_category_stringpool_str102[10];
  char general_category_stringpool_str103[2];
  char general_category_stringpool_str104[3];
  char general_category_stringpool_str105[16];
  char general_category_stringpool_str106[14];
  char general_category_stringpool_str108[15];
  char general_category_stringpool_str110[17];
  char general_category_stringpool_str113[11];
  char general_category_stringpool_str118[15];
  char general_category_stringpool_str119[16];
  char general_category_stringpool_str120[5];
  char general_category_stringpool_str122[15];
  char general_category_stringpool_str123[16];
  char general_category_stringpool_str124[17];
  char general_category_stringpool_str125[14];
  char general_category_stringpool_str126[15];
  char general_category_stringpool_str128[11];
  char general_category_stringpool_str130[16];
  char general_category_stringpool_str131[3];
  char general_category_stringpool_str132[3];
  char general_category_stringpool_str133[12];
  char general_category_stringpool_str134[13];
  char general_category_stringpool_str138[3];
  char general_category_stringpool_str140[3];
  char general_category_stringpool_str142[3];
  char general_category_stringpool_str146[3];
  char general_category_stringpool_str149[14];
  char general_category_stringpool_str150[15];
};

c_global static const struct general_category_stringpool_t general_category_stringpool_contents = {
  "L", "Ll", "C", "LC", "Cc", "Nl", "N", "Pc",
  "Cn", "Lt", "P", "Control", "Lo", "Co", "Lu", "No",
  "Cf", "Po", "OtherSymbol", "CurrencySymbol", "Currency Symbol", "Pf", "Format", "Close Punctuation",
  "ClosePunctuation", "OpenPunctuation", "ConnectorPunctuation", "Connector Punctuation", "Other Punctuation", "OtherPunctuation", "Open Punctuation", "Other",
  "Number", "Punctuation", "Sc", "Zl", "Symbol", "Other Letter", "Pe", "Letter",
  "Other Number", "Cased Letter", "Mc", "OtherNumber", "So", "Zp", "Letter Number", "Mn",
  "LetterNumber", "LowercaseLetter", "Lowercase Letter", "Other Symbol", "OtherLetter", "UppercaseLetter", "Uppercase Letter", "CasedLetter",
  "NonspacingMark", "Nonspacing Mark", "Math Symbol", "ParagraphSeparator", "Paragraph Separator", "PrivateUse", "Private Use", "S",
  "Cs", "InitialPunctuation", "Initial Punctuation", "Z", "Ps", "ModifierSymbol", "Modifier Symbol", "Me",
  "Surrogate", "Final Punctuation", "FinalPunctuation", "Separator", "M", "Lm", "DashPunctuation", "LineSeparator",
  "SpaceSeparator", "Dash Punctuation", "Unassigned", "ModifierLetter", "Modifier Letter", "Mark", "Line Separator", "TitlecaseLetter",
  "Titlecase Letter", "DecimalNumber", "Decimal Number", "MathSymbol", "Space Separator", "Zs", "Pi", "SpacingMark",
  "Spacing Mark", "Nd", "Pd", "Sk", "Sm", "EnclosingMark", "Enclosing Mark"
};

c_global static const struct named_category general_category_names[151] = {
  { -1, 0 }, { (int)(size_t)&((struct general_category_stringpool_t *)0)->general_category_stringpool_str1, UC_CATEGORY_INDEX_L }, { (int)(size_t)&((struct general_category_stringpool_t *)0)->general_category_stringpool_str2, UC_CATEGORY_INDEX_Ll }, { (int)(size_t)&((struct general_category_stringpool_t *)0)->general_category_stringpool_str3, UC_CATEGORY_INDEX_C }, { (int)(size_t)&((struct general_category_stringpool_t *)0)->general_category_stringpool_str4, UC_CATEGORY_INDEX_LC }, { (int)(size_t)&((struct general_category_stringpool_t *)0)->general_category_stringpool_str5, UC_CATEGORY_INDEX_Cc }, { (int)(size_t)&((struct general_category_stringpool_t *)0)->general_category_stringpool_str6, UC_CATEGORY_INDEX_Nl }, { -1, 0 },
  { -1, 0 }, { (int)(size_t)&((struct general_category_stringpool_t *)0)->general_category_stringpool_str9, UC_CATEGORY_INDEX_N }, { (int)(size_t)&((struct general_category_stringpool_t *)0)->general_category_stringpool_str10, UC_CATEGORY_INDEX_Pc }, { (int)(size_t)&((struct general_category_stringpool_t *)0)->general_category_stringpool_str11, UC_CATEGORY_INDEX_Cn }, { (int)(size_t)&((struct general_category_stringpool_t *)0)->general_category_stringpool_str12, UC_CATEGORY_INDEX_Lt }, { (int)(size_t)&((struct general_category_stringpool_t *)0)->general_category_stringpool_str13, UC_CATEGORY_INDEX_P }, { -1, 0 }, { (int)(size_t)&((struct general_category_stringpool_t *)0)->general_category_stringpool_str15, UC_CATEGORY_INDEX_Cc },
  { (int)(size_t)&((struct general_category_stringpool_t *)0)->general_category_stringpool_str16, UC_CATEGORY_INDEX_Lo }, { (int)(size_t)&((struct general_category_stringpool_t *)0)->general_category_stringpool_str17, UC_CATEGORY_INDEX_Co }, { (int)(size_t)&((struct general_category_stringpool_t *)0)->general_category_stringpool_str18, UC_CATEGORY_INDEX_Lu }, { -1, 0 }, { (int)(size_t)&((struct general_category_stringpool_t *)0)->general_category_stringpool_str20, UC_CATEGORY_INDEX_No }, { (int)(size_t)&((struct general_category_stringpool_t *)0)->general_category_stringpool_str21, UC_CATEGORY_INDEX_Cf }, { (int)(size_t)&((struct general_category_stringpool_t *)0)->general_category_stringpool_str22, UC_CATEGORY_INDEX_Po }, { (int)(size_t)&((struct general_category_stringpool_t *)0)->general_category_stringpool_str23, UC_CATEGORY_INDEX_So },
  { (int)(size_t)&((struct general_category_stringpool_t *)0)->general_category_stringpool_str24, UC_CATEGORY_INDEX_Sc }, { (int)(size_t)&((struct general_category_stringpool_t *)0)->general_category_stringpool_str25, UC_CATEGORY_INDEX_Sc }, { (int)(size_t)&((struct general_category_stringpool_t *)0)->general_category_stringpool_str26, UC_CATEGORY_INDEX_Pf }, { (int)(size_t)&((struct general_category_stringpool_t *)0)->general_category_stringpool_str27, UC_CATEGORY_INDEX_Cf }, { (int)(size_t)&((struct general_category_stringpool_t *)0)->general_category_stringpool_str28, UC_CATEGORY_INDEX_Pe }, { (int)(size_t)&((struct general_category_stringpool_t *)0)->general_category_stringpool_str29, UC_CATEGORY_INDEX_Pe }, { -1, 0 }, { -1, 0 },
  { -1, 0 }, { -1, 0 }, { -1, 0 }, { -1, 0 }, { (int)(size_t)&((struct general_category_stringpool_t *)0)->general_category_stringpool_str36, UC_CATEGORY_INDEX_Ps }, { (int)(size_t)&((struct general_category_stringpool_t *)0)->general_category_stringpool_str37, UC_CATEGORY_INDEX_Pc }, { (int)(size_t)&((struct general_category_stringpool_t *)0)->general_category_stringpool_str38, UC_CATEGORY_INDEX_Pc }, { (int)(size_t)&((struct general_category_stringpool_t *)0)->general_category_stringpool_str39, UC_CATEGORY_INDEX_Po },
  { (int)(size_t)&((struct general_category_stringpool_t *)0)->general_category_stringpool_str40, UC_CATEGORY_INDEX_Po }, { (int)(size_t)&((struct general_category_stringpool_t *)0)->general_category_stringpool_str41, UC_CATEGORY_INDEX_Ps }, { (int)(size_t)&((struct general_category_stringpool_t *)0)->general_category_stringpool_str42, UC_CATEGORY_INDEX_C }, { (int)(size_t)&((struct general_category_stringpool_t *)0)->general_category_stringpool_str43, UC_CATEGORY_INDEX_N }, { -1, 0 }, { (int)(size_t)&((struct general_category_stringpool_t *)0)->general_category_stringpool_str45, UC_CATEGORY_INDEX_P }, { (int)(size_t)&((struct general_category_stringpool_t *)0)->general_category_stringpool_str46, UC_CATEGORY_INDEX_Sc }, { (int)(size_t)&((struct general_category_stringpool_t *)0)->general_category_stringpool_str47, UC_CATEGORY_INDEX_Zl },
  { (int)(size_t)&((struct general_category_stringpool_t *)0)->general_category_stringpool_str48, UC_CATEGORY_INDEX_S }, { (int)(size_t)&((struct general_category_stringpool_t *)0)->general_category_stringpool_str49, UC_CATEGORY_INDEX_Lo }, { (int)(size_t)&((struct general_category_stringpool_t *)0)->general_category_stringpool_str50, UC_CATEGORY_INDEX_Pe }, { -1, 0 }, { (int)(size_t)&((struct general_category_stringpool_t *)0)->general_category_stringpool_str52, UC_CATEGORY_INDEX_L }, { (int)(size_t)&((struct general_category_stringpool_t *)0)->general_category_stringpool_str53, UC_CATEGORY_INDEX_No }, { (int)(size_t)&((struct general_category_stringpool_t *)0)->general_category_stringpool_str54, UC_CATEGORY_INDEX_LC }, { (int)(size_t)&((struct general_category_stringpool_t *)0)->general_category_stringpool_str55, UC_CATEGORY_INDEX_Mc },
  { (int)(size_t)&((struct general_category_stringpool_t *)0)->general_category_stringpool_str56, UC_CATEGORY_INDEX_No }, { -1, 0 }, { (int)(size_t)&((struct general_category_stringpool_t *)0)->general_category_stringpool_str58, UC_CATEGORY_INDEX_So }, { (int)(size_t)&((struct general_category_stringpool_t *)0)->general_category_stringpool_str59, UC_CATEGORY_INDEX_Zp }, { (int)(size_t)&((struct general_category_stringpool_t *)0)->general_category_stringpool_str60, UC_CATEGORY_INDEX_Nl }, { (int)(size_t)&((struct general_category_stringpool_t *)0)->general_category_stringpool_str61, UC_CATEGORY_INDEX_Mn }, { (int)(size_t)&((struct general_category_stringpool_t *)0)->general_category_stringpool_str62, UC_CATEGORY_INDEX_Nl }, { (int)(size_t)&((struct general_category_stringpool_t *)0)->general_category_stringpool_str63, UC_CATEGORY_INDEX_Ll },
  { (int)(size_t)&((struct general_category_stringpool_t *)0)->general_category_stringpool_str64, UC_CATEGORY_INDEX_Ll }, { -1, 0 }, { (int)(size_t)&((struct general_category_stringpool_t *)0)->general_category_stringpool_str66, UC_CATEGORY_INDEX_So }, { -1, 0 }, { -1, 0 }, { (int)(size_t)&((struct general_category_stringpool_t *)0)->general_category_stringpool_str69, UC_CATEGORY_INDEX_Lo }, { (int)(size_t)&((struct general_category_stringpool_t *)0)->general_category_stringpool_str70, UC_CATEGORY_INDEX_Lu }, { (int)(size_t)&((struct general_category_stringpool_t *)0)->general_category_stringpool_str71, UC_CATEGORY_INDEX_Lu },
  { -1, 0 }, { -1, 0 }, { (int)(size_t)&((struct general_category_stringpool_t *)0)->general_category_stringpool_str74, UC_CATEGORY_INDEX_LC }, { (int)(size_t)&((struct general_category_stringpool_t *)0)->general_category_stringpool_str75, UC_CATEGORY_INDEX_Mn }, { (int)(size_t)&((struct general_category_stringpool_t *)0)->general_category_stringpool_str76, UC_CATEGORY_INDEX_Mn }, { -1, 0 }, { (int)(size_t)&((struct general_category_stringpool_t *)0)->general_category_stringpool_str78, UC_CATEGORY_INDEX_Sm }, { -1, 0 },
  { -1, 0 }, { (int)(size_t)&((struct general_category_stringpool_t *)0)->general_category_stringpool_str81, UC_CATEGORY_INDEX_Zp }, { (int)(size_t)&((struct general_category_stringpool_t *)0)->general_category_stringpool_str82, UC_CATEGORY_INDEX_Zp }, { (int)(size_t)&((struct general_category_stringpool_t *)0)->general_category_stringpool_str83, UC_CATEGORY_INDEX_Co }, { (int)(size_t)&((struct general_category_stringpool_t *)0)->general_category_stringpool_str84, UC_CATEGORY_INDEX_Co }, { (int)(size_t)&((struct general_category_stringpool_t *)0)->general_category_stringpool_str85, UC_CATEGORY_INDEX_S }, { -1, 0 }, { (int)(size_t)&((struct general_category_stringpool_t *)0)->general_category_stringpool_str87, UC_CATEGORY_INDEX_Cs },
  { (int)(size_t)&((struct general_category_stringpool_t *)0)->general_category_stringpool_str88, UC_CATEGORY_INDEX_Pi }, { (int)(size_t)&((struct general_category_stringpool_t *)0)->general_category_stringpool_str89, UC_CATEGORY_INDEX_Pi }, { -1, 0 }, { (int)(size_t)&((struct general_category_stringpool_t *)0)->general_category_stringpool_str91, UC_CATEGORY_INDEX_Z }, { (int)(size_t)&((struct general_category_stringpool_t *)0)->general_category_stringpool_str92, UC_CATEGORY_INDEX_Ps }, { (int)(size_t)&((struct general_category_stringpool_t *)0)->general_category_stringpool_str93, UC_CATEGORY_INDEX_Sk }, { (int)(size_t)&((struct general_category_stringpool_t *)0)->general_category_stringpool_str94, UC_CATEGORY_INDEX_Sk }, { (int)(size_t)&((struct general_category_stringpool_t *)0)->general_category_stringpool_str95, UC_CATEGORY_INDEX_Me },
  { (int)(size_t)&((struct general_category_stringpool_t *)0)->general_category_stringpool_str96, UC_CATEGORY_INDEX_Cs }, { -1, 0 }, { (int)(size_t)&((struct general_category_stringpool_t *)0)->general_category_stringpool_str98, UC_CATEGORY_INDEX_Pf }, { (int)(size_t)&((struct general_category_stringpool_t *)0)->general_category_stringpool_str99, UC_CATEGORY_INDEX_Pf }, { -1, 0 }, { -1, 0 }, { (int)(size_t)&((struct general_category_stringpool_t *)0)->general_category_stringpool_str102, UC_CATEGORY_INDEX_Z }, { (int)(size_t)&((struct general_category_stringpool_t *)0)->general_category_stringpool_str103, UC_CATEGORY_INDEX_M },
  { (int)(size_t)&((struct general_category_stringpool_t *)0)->general_category_stringpool_str104, UC_CATEGORY_INDEX_Lm }, { (int)(size_t)&((struct general_category_stringpool_t *)0)->general_category_stringpool_str105, UC_CATEGORY_INDEX_Pd }, { (int)(size_t)&((struct general_category_stringpool_t *)0)->general_category_stringpool_str106, UC_CATEGORY_INDEX_Zl }, { -1, 0 }, { (int)(size_t)&((struct general_category_stringpool_t *)0)->general_category_stringpool_str108, UC_CATEGORY_INDEX_Zs }, { -1, 0 }, { (int)(size_t)&((struct general_category_stringpool_t *)0)->general_category_stringpool_str110, UC_CATEGORY_INDEX_Pd }, { -1, 0 },
  { -1, 0 }, { (int)(size_t)&((struct general_category_stringpool_t *)0)->general_category_stringpool_str113, UC_CATEGORY_INDEX_Cn }, { -1, 0 }, { -1, 0 }, { -1, 0 }, { -1, 0 }, { (int)(size_t)&((struct general_category_stringpool_t *)0)->general_category_stringpool_str118, UC_CATEGORY_INDEX_Lm }, { (int)(size_t)&((struct general_category_stringpool_t *)0)->general_category_stringpool_str119, UC_CATEGORY_INDEX_Lm },
  { (int)(size_t)&((struct general_category_stringpool_t *)0)->general_category_stringpool_str120, UC_CATEGORY_INDEX_M }, { -1, 0 }, { (int)(size_t)&((struct general_category_stringpool_t *)0)->general_category_stringpool_str122, UC_CATEGORY_INDEX_Zl }, { (int)(size_t)&((struct general_category_stringpool_t *)0)->general_category_stringpool_str123, UC_CATEGORY_INDEX_Lt }, { (int)(size_t)&((struct general_category_stringpool_t *)0)->general_category_stringpool_str124, UC_CATEGORY_INDEX_Lt }, { (int)(size_t)&((struct general_category_stringpool_t *)0)->general_category_stringpool_str125, UC_CATEGORY_INDEX_Nd }, { (int)(size_t)&((struct general_category_stringpool_t *)0)->general_category_stringpool_str126, UC_CATEGORY_INDEX_Nd }, { -1, 0 },
  { (int)(size_t)&((struct general_category_stringpool_t *)0)->general_category_stringpool_str128, UC_CATEGORY_INDEX_Sm }, { -1, 0 }, { (int)(size_t)&((struct general_category_stringpool_t *)0)->general_category_stringpool_str130, UC_CATEGORY_INDEX_Zs }, { (int)(size_t)&((struct general_category_stringpool_t *)0)->general_category_stringpool_str131, UC_CATEGORY_INDEX_Zs }, { (int)(size_t)&((struct general_category_stringpool_t *)0)->general_category_stringpool_str132, UC_CATEGORY_INDEX_Pi }, { (int)(size_t)&((struct general_category_stringpool_t *)0)->general_category_stringpool_str133, UC_CATEGORY_INDEX_Mc }, { (int)(size_t)&((struct general_category_stringpool_t *)0)->general_category_stringpool_str134, UC_CATEGORY_INDEX_Mc }, { -1, 0 },
  { -1, 0 }, { -1, 0 }, { (int)(size_t)&((struct general_category_stringpool_t *)0)->general_category_stringpool_str138, UC_CATEGORY_INDEX_Nd }, { -1, 0 }, { (int)(size_t)&((struct general_category_stringpool_t *)0)->general_category_stringpool_str140, UC_CATEGORY_INDEX_Pd }, { -1, 0 }, { (int)(size_t)&((struct general_category_stringpool_t *)0)->general_category_stringpool_str142, UC_CATEGORY_INDEX_Sk }, { -1, 0 },
  { -1, 0 }, { -1, 0 }, { (int)(size_t)&((struct general_category_stringpool_t *)0)->general_category_stringpool_str146, UC_CATEGORY_INDEX_Sm }, { -1, 0 }, { -1, 0 }, { (int)(size_t)&((struct general_category_stringpool_t *)0)->general_category_stringpool_str149, UC_CATEGORY_INDEX_Me }, { (int)(size_t)&((struct general_category_stringpool_t *)0)->general_category_stringpool_str150, UC_CATEGORY_INDEX_Me }
};

c_fn static const struct named_category * uc_general_category_lookup(const char * str, size_t len) {
  if (len <= 21 && len >= 1) {
    unsigned int key = general_category_hash(str, len);
    if (key <= 150) {
      int o = general_category_names[key].name;
      if (o >= 0) {
        const char * s = o + ((const char *)&general_category_stringpool_contents);
        if ((((unsigned char)*str ^ (unsigned char)*s) & ~32) == 0 && !gperf_case_strcmp(str, s))
          return &general_category_names[key];
      }
    }
  }
  return (struct named_category *)0;
}

c_fn uc_general_category_t uc_general_category_byname(const char * category_name) {
  size_t len = strlen(category_name);
  if (len <= 21) {
    char buf[22];
    {
      const char * p = category_name;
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
    const struct named_category * found = uc_general_category_lookup(buf, len);
    if (found != ((void *)0))
      switch (found->category_index) {
      case UC_CATEGORY_INDEX_L:
        return UC_CATEGORY_L;
      case UC_CATEGORY_INDEX_LC:
        return UC_CATEGORY_LC;
      case UC_CATEGORY_INDEX_Lu:
        return UC_CATEGORY_Lu;
      case UC_CATEGORY_INDEX_Ll:
        return UC_CATEGORY_Ll;
      case UC_CATEGORY_INDEX_Lt:
        return UC_CATEGORY_Lt;
      case UC_CATEGORY_INDEX_Lm:
        return UC_CATEGORY_Lm;
      case UC_CATEGORY_INDEX_Lo:
        return UC_CATEGORY_Lo;
      case UC_CATEGORY_INDEX_M:
        return UC_CATEGORY_M;
      case UC_CATEGORY_INDEX_Mn:
        return UC_CATEGORY_Mn;
      case UC_CATEGORY_INDEX_Mc:
        return UC_CATEGORY_Mc;
      case UC_CATEGORY_INDEX_Me:
        return UC_CATEGORY_Me;
      case UC_CATEGORY_INDEX_N:
        return UC_CATEGORY_N;
      case UC_CATEGORY_INDEX_Nd:
        return UC_CATEGORY_Nd;
      case UC_CATEGORY_INDEX_Nl:
        return UC_CATEGORY_Nl;
      case UC_CATEGORY_INDEX_No:
        return UC_CATEGORY_No;
      case UC_CATEGORY_INDEX_P:
        return UC_CATEGORY_P;
      case UC_CATEGORY_INDEX_Pc:
        return UC_CATEGORY_Pc;
      case UC_CATEGORY_INDEX_Pd:
        return UC_CATEGORY_Pd;
      case UC_CATEGORY_INDEX_Ps:
        return UC_CATEGORY_Ps;
      case UC_CATEGORY_INDEX_Pe:
        return UC_CATEGORY_Pe;
      case UC_CATEGORY_INDEX_Pi:
        return UC_CATEGORY_Pi;
      case UC_CATEGORY_INDEX_Pf:
        return UC_CATEGORY_Pf;
      case UC_CATEGORY_INDEX_Po:
        return UC_CATEGORY_Po;
      case UC_CATEGORY_INDEX_S:
        return UC_CATEGORY_S;
      case UC_CATEGORY_INDEX_Sm:
        return UC_CATEGORY_Sm;
      case UC_CATEGORY_INDEX_Sc:
        return UC_CATEGORY_Sc;
      case UC_CATEGORY_INDEX_Sk:
        return UC_CATEGORY_Sk;
      case UC_CATEGORY_INDEX_So:
        return UC_CATEGORY_So;
      case UC_CATEGORY_INDEX_Z:
        return UC_CATEGORY_Z;
      case UC_CATEGORY_INDEX_Zs:
        return UC_CATEGORY_Zs;
      case UC_CATEGORY_INDEX_Zl:
        return UC_CATEGORY_Zl;
      case UC_CATEGORY_INDEX_Zp:
        return UC_CATEGORY_Zp;
      case UC_CATEGORY_INDEX_C:
        return UC_CATEGORY_C;
      case UC_CATEGORY_INDEX_Cc:
        return UC_CATEGORY_Cc;
      case UC_CATEGORY_INDEX_Cf:
        return UC_CATEGORY_Cf;
      case UC_CATEGORY_INDEX_Cs:
        return UC_CATEGORY_Cs;
      case UC_CATEGORY_INDEX_Co:
        return UC_CATEGORY_Co;
      case UC_CATEGORY_INDEX_Cn:
        return UC_CATEGORY_Cn;
      default:
        abort();
      }
  }
  return _UC_CATEGORY_NONE;
}

c_tu_end sourceTU

end Libunistring.LibUnictype.CategByname
