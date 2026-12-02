import C99.DSL

set_option maxRecDepth 2000000
set_option maxHeartbeats 0

namespace Libunistring.LibUnicase.LocaleLanguage

open C99

c_tu_begin sourceTU "lib/unicase/locale-language.c"


c_typedef unsigned long size_t;

c_pp "extern const char * uc_locale_language(void) __attribute__((pure));"
c_proto extern const char * uc_locale_language(void);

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

c_proto extern const char * libunistring_gl_locale_name(int category, const char * categoryname);

c_fn static inline unsigned int uc_locale_language_hash(const char * str, size_t len) {
  static const unsigned short asso_values[273] = {
    462, 462, 462, 462, 462, 462, 462, 462,
    462, 462, 462, 462, 462, 462, 462, 462,
    462, 462, 462, 462, 462, 462, 462, 462,
    462, 462, 462, 462, 462, 462, 462, 462,
    462, 462, 462, 462, 462, 462, 462, 462,
    462, 462, 462, 462, 462, 462, 462, 462,
    462, 462, 462, 462, 462, 462, 462, 462,
    462, 462, 462, 462, 462, 462, 462, 462,
    462, 462, 462, 462, 462, 462, 462, 462,
    462, 462, 462, 462, 462, 462, 462, 462,
    462, 462, 462, 462, 462, 462, 462, 462,
    462, 462, 462, 462, 462, 462, 462, 462,
    462, 462, 462, 4, 48, 12, 35, 124,
    222, 107, 187, 191, 145, 241, 11, 73,
    0, 114, 4, 66, 213, 88, 2, 25,
    31, 209, 10, 160, 157, 154, 247, 175,
    96, 462, 0, 34, 49, 227, 52, 187,
    245, 462, 207, 231, 462, 462, 462, 462,
    462, 462, 462, 462, 462, 462, 462, 462,
    462, 462, 462, 462, 462, 462, 462, 462,
    462, 462, 462, 462, 462, 462, 462, 462,
    462, 462, 462, 462, 462, 462, 462, 462,
    462, 462, 462, 462, 462, 462, 462, 462,
    462, 462, 462, 462, 462, 462, 462, 462,
    462, 462, 462, 462, 462, 462, 462, 462,
    462, 462, 462, 462, 462, 462, 462, 462,
    462, 462, 462, 462, 462, 462, 462, 462,
    462, 462, 462, 462, 462, 462, 462, 462,
    462, 462, 462, 462, 462, 462, 462, 462,
    462, 462, 462, 462, 462, 462, 462, 462,
    462, 462, 462, 462, 462, 462, 462, 462,
    462, 462, 462, 462, 462, 462, 462, 462,
    462, 462, 462, 462, 462, 462, 462, 462,
    462, 462, 462, 462, 462, 462, 462, 462,
    462
  };
  unsigned int hval = len;
  switch (hval) {
  default:
    hval += asso_values[(unsigned char)str[2] + 2];
  __c_fallthrough;
  case 2:
    hval += asso_values[(unsigned char)str[1] + 17];
  __c_fallthrough;
  case 1:
    hval += asso_values[(unsigned char)str[0] + 3];
  break;
  }
  return hval;
}

c_fwd struct stringpool_t;

c_struct stringpool_t {
  char stringpool_str4[3];
  char stringpool_str5[4];
  char stringpool_str6[3];
  char stringpool_str7[4];
  char stringpool_str8[3];
  char stringpool_str11[4];
  char stringpool_str12[3];
  char stringpool_str13[4];
  char stringpool_str14[3];
  char stringpool_str15[4];
  char stringpool_str16[3];
  char stringpool_str17[3];
  char stringpool_str18[3];
  char stringpool_str19[4];
  char stringpool_str23[3];
  char stringpool_str24[3];
  char stringpool_str25[4];
  char stringpool_str28[4];
  char stringpool_str29[3];
  char stringpool_str30[4];
  char stringpool_str31[3];
  char stringpool_str32[4];
  char stringpool_str33[3];
  char stringpool_str35[3];
  char stringpool_str36[3];
  char stringpool_str37[3];
  char stringpool_str38[3];
  char stringpool_str39[3];
  char stringpool_str40[3];
  char stringpool_str41[3];
  char stringpool_str42[4];
  char stringpool_str44[3];
  char stringpool_str45[3];
  char stringpool_str47[3];
  char stringpool_str48[3];
  char stringpool_str50[4];
  char stringpool_str51[3];
  char stringpool_str52[3];
  char stringpool_str53[3];
  char stringpool_str54[3];
  char stringpool_str55[3];
  char stringpool_str56[3];
  char stringpool_str58[3];
  char stringpool_str61[3];
  char stringpool_str62[3];
  char stringpool_str63[3];
  char stringpool_str64[3];
  char stringpool_str65[3];
  char stringpool_str66[4];
  char stringpool_str67[3];
  char stringpool_str69[4];
  char stringpool_str71[3];
  char stringpool_str72[3];
  char stringpool_str73[4];
  char stringpool_str75[3];
  char stringpool_str76[3];
  char stringpool_str77[4];
  char stringpool_str78[3];
  char stringpool_str79[3];
  char stringpool_str84[3];
  char stringpool_str85[3];
  char stringpool_str86[3];
  char stringpool_str88[4];
  char stringpool_str89[3];
  char stringpool_str90[4];
  char stringpool_str91[4];
  char stringpool_str92[3];
  char stringpool_str97[4];
  char stringpool_str98[3];
  char stringpool_str99[3];
  char stringpool_str100[3];
  char stringpool_str102[4];
  char stringpool_str103[4];
  char stringpool_str106[3];
  char stringpool_str108[3];
  char stringpool_str109[3];
  char stringpool_str110[3];
  char stringpool_str113[3];
  char stringpool_str114[4];
  char stringpool_str115[4];
  char stringpool_str116[3];
  char stringpool_str117[3];
  char stringpool_str118[3];
  char stringpool_str119[3];
  char stringpool_str120[3];
  char stringpool_str123[3];
  char stringpool_str125[4];
  char stringpool_str127[3];
  char stringpool_str128[3];
  char stringpool_str130[3];
  char stringpool_str131[4];
  char stringpool_str132[4];
  char stringpool_str133[3];
  char stringpool_str134[3];
  char stringpool_str135[4];
  char stringpool_str137[4];
  char stringpool_str141[3];
  char stringpool_str142[3];
  char stringpool_str143[3];
  char stringpool_str145[4];
  char stringpool_str146[4];
  char stringpool_str147[3];
  char stringpool_str149[3];
  char stringpool_str150[3];
  char stringpool_str151[3];
  char stringpool_str153[4];
  char stringpool_str156[3];
  char stringpool_str157[3];
  char stringpool_str158[3];
  char stringpool_str159[3];
  char stringpool_str160[3];
  char stringpool_str161[3];
  char stringpool_str162[4];
  char stringpool_str163[4];
  char stringpool_str165[4];
  char stringpool_str166[3];
  char stringpool_str167[3];
  char stringpool_str169[3];
  char stringpool_str170[3];
  char stringpool_str171[3];
  char stringpool_str173[3];
  char stringpool_str174[4];
  char stringpool_str175[4];
  char stringpool_str177[3];
  char stringpool_str178[3];
  char stringpool_str179[3];
  char stringpool_str180[4];
  char stringpool_str181[3];
  char stringpool_str182[3];
  char stringpool_str183[4];
  char stringpool_str184[3];
  char stringpool_str186[3];
  char stringpool_str187[4];
  char stringpool_str188[3];
  char stringpool_str189[3];
  char stringpool_str190[3];
  char stringpool_str191[3];
  char stringpool_str193[3];
  char stringpool_str195[3];
  char stringpool_str196[3];
  char stringpool_str197[3];
  char stringpool_str198[4];
  char stringpool_str199[3];
  char stringpool_str200[3];
  char stringpool_str202[3];
  char stringpool_str203[3];
  char stringpool_str204[3];
  char stringpool_str205[3];
  char stringpool_str206[4];
  char stringpool_str207[3];
  char stringpool_str208[3];
  char stringpool_str209[3];
  char stringpool_str210[4];
  char stringpool_str211[3];
  char stringpool_str212[3];
  char stringpool_str213[3];
  char stringpool_str214[4];
  char stringpool_str215[4];
  char stringpool_str217[3];
  char stringpool_str218[4];
  char stringpool_str219[3];
  char stringpool_str220[3];
  char stringpool_str221[3];
  char stringpool_str222[3];
  char stringpool_str223[3];
  char stringpool_str224[3];
  char stringpool_str225[3];
  char stringpool_str226[3];
  char stringpool_str227[3];
  char stringpool_str229[3];
  char stringpool_str230[4];
  char stringpool_str231[3];
  char stringpool_str234[3];
  char stringpool_str235[3];
  char stringpool_str236[3];
  char stringpool_str237[3];
  char stringpool_str240[4];
  char stringpool_str241[3];
  char stringpool_str242[4];
  char stringpool_str244[3];
  char stringpool_str245[3];
  char stringpool_str246[3];
  char stringpool_str247[3];
  char stringpool_str248[4];
  char stringpool_str249[3];
  char stringpool_str250[3];
  char stringpool_str251[3];
  char stringpool_str252[4];
  char stringpool_str253[3];
  char stringpool_str254[3];
  char stringpool_str255[3];
  char stringpool_str257[3];
  char stringpool_str258[3];
  char stringpool_str259[4];
  char stringpool_str260[3];
  char stringpool_str261[3];
  char stringpool_str262[3];
  char stringpool_str264[3];
  char stringpool_str265[3];
  char stringpool_str266[4];
  char stringpool_str267[3];
  char stringpool_str269[3];
  char stringpool_str270[3];
  char stringpool_str272[3];
  char stringpool_str273[3];
  char stringpool_str276[3];
  char stringpool_str277[3];
  char stringpool_str278[4];
  char stringpool_str280[4];
  char stringpool_str281[3];
  char stringpool_str286[4];
  char stringpool_str289[3];
  char stringpool_str291[3];
  char stringpool_str293[4];
  char stringpool_str295[3];
  char stringpool_str296[4];
  char stringpool_str297[3];
  char stringpool_str298[4];
  char stringpool_str300[4];
  char stringpool_str302[3];
  char stringpool_str303[3];
  char stringpool_str304[3];
  char stringpool_str307[3];
  char stringpool_str308[4];
  char stringpool_str309[4];
  char stringpool_str313[3];
  char stringpool_str316[3];
  char stringpool_str320[3];
  char stringpool_str323[3];
  char stringpool_str324[4];
  char stringpool_str329[4];
  char stringpool_str333[4];
  char stringpool_str334[4];
  char stringpool_str335[3];
  char stringpool_str337[3];
  char stringpool_str338[4];
  char stringpool_str343[3];
  char stringpool_str351[4];
  char stringpool_str357[3];
  char stringpool_str364[3];
  char stringpool_str365[3];
  char stringpool_str369[4];
  char stringpool_str371[3];
  char stringpool_str374[3];
  char stringpool_str375[4];
  char stringpool_str376[3];
  char stringpool_str378[3];
  char stringpool_str388[4];
  char stringpool_str397[4];
  char stringpool_str399[3];
  char stringpool_str400[3];
  char stringpool_str414[4];
  char stringpool_str416[4];
  char stringpool_str420[3];
  char stringpool_str424[3];
  char stringpool_str430[3];
  char stringpool_str441[4];
  char stringpool_str448[4];
  char stringpool_str451[3];
  char stringpool_str461[4];
};

c_fn static const char * uc_locale_languages_lookup(const char * str, size_t len) {
  static const struct stringpool_t stringpool_contents = {
    "sq", "men", "se", "man", "sa", "sat", "mi", "min",
    "si", "wen", "be", "ka", "ba", "ban", "ki", "bi",
    "bin", "wal", "te", "bal", "ta", "tet", "mg", "sg",
    "mr", "ti", "sr", "ce", "or", "ca", "mad", "kg",
    "bg", "kr", "br", "sid", "ms", "ae", "ss", "aa",
    "os", "su", "tg", "tr", "ks", "bs", "ug", "ku",
    "kab", "ur", "tiv", "cr", "pa", "kru", "af", "ts",
    "pap", "pi", "la", "ar", "li", "cs", "ceb", "cu",
    "bem", "kam", "sd", "sas", "mo", "as", "so", "ast",
    "tem", "lg", "wo", "ko", "bo", "fa", "mag", "kbd",
    "ab", "ps", "ne", "fi", "na", "to", "nap", "lu",
    "de", "da", "fil", "lua", "co", "ff", "csb", "din",
    "lb", "ru", "fr", "sus", "pam", "ng", "ie", "nr",
    "ia", "tum", "ml", "ii", "sl", "mk", "za", "sk",
    "bej", "kaj", "zap", "oj", "kl", "yi", "kk", "lo",
    "kj", "bug", "kdm", "mn", "ig", "sn", "pag", "tl",
    "nb", "pbb", "tk", "ro", "mos", "kn", "bn", "uk",
    "sv", "ga", "he", "is", "ha", "mai", "iu", "kv",
    "tn", "hi", "nd", "fo", "fon", "ak", "zu", "my",
    "myn", "mh", "no", "ve", "shn", "hil", "sc", "scn",
    "oc", "ky", "vi", "pl", "bh", "cv", "an", "ee",
    "hr", "mt", "war", "st", "ty", "id", "th", "av",
    "raj", "gu", "luo", "cy", "hu", "ch", "ja", "mak",
    "sw", "ln", "sm", "srr", "om", "tt", "yo", "ay",
    "kw", "crh", "km", "bm", "lv", "uz", "rn", "bik",
    "qu", "fj", "nl", "tw", "es", "eu", "gd", "yao",
    "nso", "az", "gon", "ho", "nn", "nds", "pt", "jab",
    "am", "suk", "awa", "lt", "nv", "ik", "vo", "nah",
    "kmb", "dv", "fy", "eo", "ny", "nyn", "umb", "ang",
    "kcg", "rw", "rm", "bho", "gl", "kok", "dz", "gn",
    "zh", "mni", "xh", "it", "fur", "gv", "el", "ace",
    "nym", "en", "hy", "doi", "ilo", "ht", "hz", "jv",
    "hmn", "gsw", "et", "mwr"
  };
  static const unsigned char lengthtable[462] = {
    0, 0, 0, 0, 2, 3, 2, 3,
    2, 0, 0, 3, 2, 3, 2, 3,
    2, 2, 2, 3, 0, 0, 0, 2,
    2, 3, 0, 0, 3, 2, 3, 2,
    3, 2, 0, 2, 2, 2, 2, 2,
    2, 2, 3, 0, 2, 2, 0, 2,
    2, 0, 3, 2, 2, 2, 2, 2,
    2, 0, 2, 0, 0, 2, 2, 2,
    2, 2, 3, 2, 0, 3, 0, 2,
    2, 3, 0, 2, 2, 3, 2, 2,
    0, 0, 0, 0, 2, 2, 2, 0,
    3, 2, 3, 3, 2, 0, 0, 0,
    0, 3, 2, 2, 2, 0, 3, 3,
    0, 0, 2, 0, 2, 2, 2, 0,
    0, 2, 3, 3, 2, 2, 2, 2,
    2, 0, 0, 2, 0, 3, 0, 2,
    2, 0, 2, 3, 3, 2, 2, 3,
    0, 3, 0, 0, 0, 2, 2, 2,
    0, 3, 3, 2, 0, 2, 2, 2,
    0, 3, 0, 0, 2, 2, 2, 2,
    2, 2, 3, 3, 0, 3, 2, 2,
    0, 2, 2, 2, 0, 2, 3, 3,
    0, 2, 2, 2, 3, 2, 2, 3,
    2, 0, 2, 3, 2, 2, 2, 2,
    0, 2, 0, 2, 2, 2, 3, 2,
    2, 0, 2, 2, 2, 2, 3, 2,
    2, 2, 3, 2, 2, 2, 3, 3,
    0, 2, 3, 2, 2, 2, 2, 2,
    2, 2, 2, 2, 0, 2, 3, 2,
    0, 0, 2, 2, 2, 2, 0, 0,
    3, 2, 3, 0, 2, 2, 2, 2,
    3, 2, 2, 2, 3, 2, 2, 2,
    0, 2, 2, 3, 2, 2, 2, 0,
    2, 2, 3, 2, 0, 2, 2, 0,
    2, 2, 0, 0, 2, 2, 3, 0,
    3, 2, 0, 0, 0, 0, 3, 0,
    0, 2, 0, 2, 0, 3, 0, 2,
    3, 2, 3, 0, 3, 0, 2, 2,
    2, 0, 0, 2, 3, 3, 0, 0,
    0, 2, 0, 0, 2, 0, 0, 0,
    2, 0, 0, 2, 3, 0, 0, 0,
    0, 3, 0, 0, 0, 3, 3, 2,
    0, 2, 3, 0, 0, 0, 0, 2,
    0, 0, 0, 0, 0, 0, 0, 3,
    0, 0, 0, 0, 0, 2, 0, 0,
    0, 0, 0, 0, 2, 2, 0, 0,
    0, 3, 0, 2, 0, 0, 2, 3,
    2, 0, 2, 0, 0, 0, 0, 0,
    0, 0, 0, 0, 3, 0, 0, 0,
    0, 0, 0, 0, 0, 3, 0, 2,
    2, 0, 0, 0, 0, 0, 0, 0,
    0, 0, 0, 0, 0, 0, 3, 0,
    3, 0, 0, 0, 2, 0, 0, 0,
    2, 0, 0, 0, 0, 0, 2, 0,
    0, 0, 0, 0, 0, 0, 0, 0,
    0, 3, 0, 0, 0, 0, 0, 0,
    3, 0, 0, 2, 0, 0, 0, 0,
    0, 0, 0, 0, 0, 3
  };
  static const int wordlist[462] = {
    -1, -1, -1, -1, (int)(size_t)&((struct stringpool_t *)0)->stringpool_str4, (int)(size_t)&((struct stringpool_t *)0)->stringpool_str5, (int)(size_t)&((struct stringpool_t *)0)->stringpool_str6, (int)(size_t)&((struct stringpool_t *)0)->stringpool_str7,
    (int)(size_t)&((struct stringpool_t *)0)->stringpool_str8, -1, -1, (int)(size_t)&((struct stringpool_t *)0)->stringpool_str11, (int)(size_t)&((struct stringpool_t *)0)->stringpool_str12, (int)(size_t)&((struct stringpool_t *)0)->stringpool_str13, (int)(size_t)&((struct stringpool_t *)0)->stringpool_str14, (int)(size_t)&((struct stringpool_t *)0)->stringpool_str15,
    (int)(size_t)&((struct stringpool_t *)0)->stringpool_str16, (int)(size_t)&((struct stringpool_t *)0)->stringpool_str17, (int)(size_t)&((struct stringpool_t *)0)->stringpool_str18, (int)(size_t)&((struct stringpool_t *)0)->stringpool_str19, -1, -1, -1, (int)(size_t)&((struct stringpool_t *)0)->stringpool_str23,
    (int)(size_t)&((struct stringpool_t *)0)->stringpool_str24, (int)(size_t)&((struct stringpool_t *)0)->stringpool_str25, -1, -1, (int)(size_t)&((struct stringpool_t *)0)->stringpool_str28, (int)(size_t)&((struct stringpool_t *)0)->stringpool_str29, (int)(size_t)&((struct stringpool_t *)0)->stringpool_str30, (int)(size_t)&((struct stringpool_t *)0)->stringpool_str31,
    (int)(size_t)&((struct stringpool_t *)0)->stringpool_str32, (int)(size_t)&((struct stringpool_t *)0)->stringpool_str33, -1, (int)(size_t)&((struct stringpool_t *)0)->stringpool_str35, (int)(size_t)&((struct stringpool_t *)0)->stringpool_str36, (int)(size_t)&((struct stringpool_t *)0)->stringpool_str37, (int)(size_t)&((struct stringpool_t *)0)->stringpool_str38, (int)(size_t)&((struct stringpool_t *)0)->stringpool_str39,
    (int)(size_t)&((struct stringpool_t *)0)->stringpool_str40, (int)(size_t)&((struct stringpool_t *)0)->stringpool_str41, (int)(size_t)&((struct stringpool_t *)0)->stringpool_str42, -1, (int)(size_t)&((struct stringpool_t *)0)->stringpool_str44, (int)(size_t)&((struct stringpool_t *)0)->stringpool_str45, -1, (int)(size_t)&((struct stringpool_t *)0)->stringpool_str47,
    (int)(size_t)&((struct stringpool_t *)0)->stringpool_str48, -1, (int)(size_t)&((struct stringpool_t *)0)->stringpool_str50, (int)(size_t)&((struct stringpool_t *)0)->stringpool_str51, (int)(size_t)&((struct stringpool_t *)0)->stringpool_str52, (int)(size_t)&((struct stringpool_t *)0)->stringpool_str53, (int)(size_t)&((struct stringpool_t *)0)->stringpool_str54, (int)(size_t)&((struct stringpool_t *)0)->stringpool_str55,
    (int)(size_t)&((struct stringpool_t *)0)->stringpool_str56, -1, (int)(size_t)&((struct stringpool_t *)0)->stringpool_str58, -1, -1, (int)(size_t)&((struct stringpool_t *)0)->stringpool_str61, (int)(size_t)&((struct stringpool_t *)0)->stringpool_str62, (int)(size_t)&((struct stringpool_t *)0)->stringpool_str63,
    (int)(size_t)&((struct stringpool_t *)0)->stringpool_str64, (int)(size_t)&((struct stringpool_t *)0)->stringpool_str65, (int)(size_t)&((struct stringpool_t *)0)->stringpool_str66, (int)(size_t)&((struct stringpool_t *)0)->stringpool_str67, -1, (int)(size_t)&((struct stringpool_t *)0)->stringpool_str69, -1, (int)(size_t)&((struct stringpool_t *)0)->stringpool_str71,
    (int)(size_t)&((struct stringpool_t *)0)->stringpool_str72, (int)(size_t)&((struct stringpool_t *)0)->stringpool_str73, -1, (int)(size_t)&((struct stringpool_t *)0)->stringpool_str75, (int)(size_t)&((struct stringpool_t *)0)->stringpool_str76, (int)(size_t)&((struct stringpool_t *)0)->stringpool_str77, (int)(size_t)&((struct stringpool_t *)0)->stringpool_str78, (int)(size_t)&((struct stringpool_t *)0)->stringpool_str79,
    -1, -1, -1, -1, (int)(size_t)&((struct stringpool_t *)0)->stringpool_str84, (int)(size_t)&((struct stringpool_t *)0)->stringpool_str85, (int)(size_t)&((struct stringpool_t *)0)->stringpool_str86, -1,
    (int)(size_t)&((struct stringpool_t *)0)->stringpool_str88, (int)(size_t)&((struct stringpool_t *)0)->stringpool_str89, (int)(size_t)&((struct stringpool_t *)0)->stringpool_str90, (int)(size_t)&((struct stringpool_t *)0)->stringpool_str91, (int)(size_t)&((struct stringpool_t *)0)->stringpool_str92, -1, -1, -1,
    -1, (int)(size_t)&((struct stringpool_t *)0)->stringpool_str97, (int)(size_t)&((struct stringpool_t *)0)->stringpool_str98, (int)(size_t)&((struct stringpool_t *)0)->stringpool_str99, (int)(size_t)&((struct stringpool_t *)0)->stringpool_str100, -1, (int)(size_t)&((struct stringpool_t *)0)->stringpool_str102, (int)(size_t)&((struct stringpool_t *)0)->stringpool_str103,
    -1, -1, (int)(size_t)&((struct stringpool_t *)0)->stringpool_str106, -1, (int)(size_t)&((struct stringpool_t *)0)->stringpool_str108, (int)(size_t)&((struct stringpool_t *)0)->stringpool_str109, (int)(size_t)&((struct stringpool_t *)0)->stringpool_str110, -1,
    -1, (int)(size_t)&((struct stringpool_t *)0)->stringpool_str113, (int)(size_t)&((struct stringpool_t *)0)->stringpool_str114, (int)(size_t)&((struct stringpool_t *)0)->stringpool_str115, (int)(size_t)&((struct stringpool_t *)0)->stringpool_str116, (int)(size_t)&((struct stringpool_t *)0)->stringpool_str117, (int)(size_t)&((struct stringpool_t *)0)->stringpool_str118, (int)(size_t)&((struct stringpool_t *)0)->stringpool_str119,
    (int)(size_t)&((struct stringpool_t *)0)->stringpool_str120, -1, -1, (int)(size_t)&((struct stringpool_t *)0)->stringpool_str123, -1, (int)(size_t)&((struct stringpool_t *)0)->stringpool_str125, -1, (int)(size_t)&((struct stringpool_t *)0)->stringpool_str127,
    (int)(size_t)&((struct stringpool_t *)0)->stringpool_str128, -1, (int)(size_t)&((struct stringpool_t *)0)->stringpool_str130, (int)(size_t)&((struct stringpool_t *)0)->stringpool_str131, (int)(size_t)&((struct stringpool_t *)0)->stringpool_str132, (int)(size_t)&((struct stringpool_t *)0)->stringpool_str133, (int)(size_t)&((struct stringpool_t *)0)->stringpool_str134, (int)(size_t)&((struct stringpool_t *)0)->stringpool_str135,
    -1, (int)(size_t)&((struct stringpool_t *)0)->stringpool_str137, -1, -1, -1, (int)(size_t)&((struct stringpool_t *)0)->stringpool_str141, (int)(size_t)&((struct stringpool_t *)0)->stringpool_str142, (int)(size_t)&((struct stringpool_t *)0)->stringpool_str143,
    -1, (int)(size_t)&((struct stringpool_t *)0)->stringpool_str145, (int)(size_t)&((struct stringpool_t *)0)->stringpool_str146, (int)(size_t)&((struct stringpool_t *)0)->stringpool_str147, -1, (int)(size_t)&((struct stringpool_t *)0)->stringpool_str149, (int)(size_t)&((struct stringpool_t *)0)->stringpool_str150, (int)(size_t)&((struct stringpool_t *)0)->stringpool_str151,
    -1, (int)(size_t)&((struct stringpool_t *)0)->stringpool_str153, -1, -1, (int)(size_t)&((struct stringpool_t *)0)->stringpool_str156, (int)(size_t)&((struct stringpool_t *)0)->stringpool_str157, (int)(size_t)&((struct stringpool_t *)0)->stringpool_str158, (int)(size_t)&((struct stringpool_t *)0)->stringpool_str159,
    (int)(size_t)&((struct stringpool_t *)0)->stringpool_str160, (int)(size_t)&((struct stringpool_t *)0)->stringpool_str161, (int)(size_t)&((struct stringpool_t *)0)->stringpool_str162, (int)(size_t)&((struct stringpool_t *)0)->stringpool_str163, -1, (int)(size_t)&((struct stringpool_t *)0)->stringpool_str165, (int)(size_t)&((struct stringpool_t *)0)->stringpool_str166, (int)(size_t)&((struct stringpool_t *)0)->stringpool_str167,
    -1, (int)(size_t)&((struct stringpool_t *)0)->stringpool_str169, (int)(size_t)&((struct stringpool_t *)0)->stringpool_str170, (int)(size_t)&((struct stringpool_t *)0)->stringpool_str171, -1, (int)(size_t)&((struct stringpool_t *)0)->stringpool_str173, (int)(size_t)&((struct stringpool_t *)0)->stringpool_str174, (int)(size_t)&((struct stringpool_t *)0)->stringpool_str175,
    -1, (int)(size_t)&((struct stringpool_t *)0)->stringpool_str177, (int)(size_t)&((struct stringpool_t *)0)->stringpool_str178, (int)(size_t)&((struct stringpool_t *)0)->stringpool_str179, (int)(size_t)&((struct stringpool_t *)0)->stringpool_str180, (int)(size_t)&((struct stringpool_t *)0)->stringpool_str181, (int)(size_t)&((struct stringpool_t *)0)->stringpool_str182, (int)(size_t)&((struct stringpool_t *)0)->stringpool_str183,
    (int)(size_t)&((struct stringpool_t *)0)->stringpool_str184, -1, (int)(size_t)&((struct stringpool_t *)0)->stringpool_str186, (int)(size_t)&((struct stringpool_t *)0)->stringpool_str187, (int)(size_t)&((struct stringpool_t *)0)->stringpool_str188, (int)(size_t)&((struct stringpool_t *)0)->stringpool_str189, (int)(size_t)&((struct stringpool_t *)0)->stringpool_str190, (int)(size_t)&((struct stringpool_t *)0)->stringpool_str191,
    -1, (int)(size_t)&((struct stringpool_t *)0)->stringpool_str193, -1, (int)(size_t)&((struct stringpool_t *)0)->stringpool_str195, (int)(size_t)&((struct stringpool_t *)0)->stringpool_str196, (int)(size_t)&((struct stringpool_t *)0)->stringpool_str197, (int)(size_t)&((struct stringpool_t *)0)->stringpool_str198, (int)(size_t)&((struct stringpool_t *)0)->stringpool_str199,
    (int)(size_t)&((struct stringpool_t *)0)->stringpool_str200, -1, (int)(size_t)&((struct stringpool_t *)0)->stringpool_str202, (int)(size_t)&((struct stringpool_t *)0)->stringpool_str203, (int)(size_t)&((struct stringpool_t *)0)->stringpool_str204, (int)(size_t)&((struct stringpool_t *)0)->stringpool_str205, (int)(size_t)&((struct stringpool_t *)0)->stringpool_str206, (int)(size_t)&((struct stringpool_t *)0)->stringpool_str207,
    (int)(size_t)&((struct stringpool_t *)0)->stringpool_str208, (int)(size_t)&((struct stringpool_t *)0)->stringpool_str209, (int)(size_t)&((struct stringpool_t *)0)->stringpool_str210, (int)(size_t)&((struct stringpool_t *)0)->stringpool_str211, (int)(size_t)&((struct stringpool_t *)0)->stringpool_str212, (int)(size_t)&((struct stringpool_t *)0)->stringpool_str213, (int)(size_t)&((struct stringpool_t *)0)->stringpool_str214, (int)(size_t)&((struct stringpool_t *)0)->stringpool_str215,
    -1, (int)(size_t)&((struct stringpool_t *)0)->stringpool_str217, (int)(size_t)&((struct stringpool_t *)0)->stringpool_str218, (int)(size_t)&((struct stringpool_t *)0)->stringpool_str219, (int)(size_t)&((struct stringpool_t *)0)->stringpool_str220, (int)(size_t)&((struct stringpool_t *)0)->stringpool_str221, (int)(size_t)&((struct stringpool_t *)0)->stringpool_str222, (int)(size_t)&((struct stringpool_t *)0)->stringpool_str223,
    (int)(size_t)&((struct stringpool_t *)0)->stringpool_str224, (int)(size_t)&((struct stringpool_t *)0)->stringpool_str225, (int)(size_t)&((struct stringpool_t *)0)->stringpool_str226, (int)(size_t)&((struct stringpool_t *)0)->stringpool_str227, -1, (int)(size_t)&((struct stringpool_t *)0)->stringpool_str229, (int)(size_t)&((struct stringpool_t *)0)->stringpool_str230, (int)(size_t)&((struct stringpool_t *)0)->stringpool_str231,
    -1, -1, (int)(size_t)&((struct stringpool_t *)0)->stringpool_str234, (int)(size_t)&((struct stringpool_t *)0)->stringpool_str235, (int)(size_t)&((struct stringpool_t *)0)->stringpool_str236, (int)(size_t)&((struct stringpool_t *)0)->stringpool_str237, -1, -1,
    (int)(size_t)&((struct stringpool_t *)0)->stringpool_str240, (int)(size_t)&((struct stringpool_t *)0)->stringpool_str241, (int)(size_t)&((struct stringpool_t *)0)->stringpool_str242, -1, (int)(size_t)&((struct stringpool_t *)0)->stringpool_str244, (int)(size_t)&((struct stringpool_t *)0)->stringpool_str245, (int)(size_t)&((struct stringpool_t *)0)->stringpool_str246, (int)(size_t)&((struct stringpool_t *)0)->stringpool_str247,
    (int)(size_t)&((struct stringpool_t *)0)->stringpool_str248, (int)(size_t)&((struct stringpool_t *)0)->stringpool_str249, (int)(size_t)&((struct stringpool_t *)0)->stringpool_str250, (int)(size_t)&((struct stringpool_t *)0)->stringpool_str251, (int)(size_t)&((struct stringpool_t *)0)->stringpool_str252, (int)(size_t)&((struct stringpool_t *)0)->stringpool_str253, (int)(size_t)&((struct stringpool_t *)0)->stringpool_str254, (int)(size_t)&((struct stringpool_t *)0)->stringpool_str255,
    -1, (int)(size_t)&((struct stringpool_t *)0)->stringpool_str257, (int)(size_t)&((struct stringpool_t *)0)->stringpool_str258, (int)(size_t)&((struct stringpool_t *)0)->stringpool_str259, (int)(size_t)&((struct stringpool_t *)0)->stringpool_str260, (int)(size_t)&((struct stringpool_t *)0)->stringpool_str261, (int)(size_t)&((struct stringpool_t *)0)->stringpool_str262, -1,
    (int)(size_t)&((struct stringpool_t *)0)->stringpool_str264, (int)(size_t)&((struct stringpool_t *)0)->stringpool_str265, (int)(size_t)&((struct stringpool_t *)0)->stringpool_str266, (int)(size_t)&((struct stringpool_t *)0)->stringpool_str267, -1, (int)(size_t)&((struct stringpool_t *)0)->stringpool_str269, (int)(size_t)&((struct stringpool_t *)0)->stringpool_str270, -1,
    (int)(size_t)&((struct stringpool_t *)0)->stringpool_str272, (int)(size_t)&((struct stringpool_t *)0)->stringpool_str273, -1, -1, (int)(size_t)&((struct stringpool_t *)0)->stringpool_str276, (int)(size_t)&((struct stringpool_t *)0)->stringpool_str277, (int)(size_t)&((struct stringpool_t *)0)->stringpool_str278, -1,
    (int)(size_t)&((struct stringpool_t *)0)->stringpool_str280, (int)(size_t)&((struct stringpool_t *)0)->stringpool_str281, -1, -1, -1, -1, (int)(size_t)&((struct stringpool_t *)0)->stringpool_str286, -1,
    -1, (int)(size_t)&((struct stringpool_t *)0)->stringpool_str289, -1, (int)(size_t)&((struct stringpool_t *)0)->stringpool_str291, -1, (int)(size_t)&((struct stringpool_t *)0)->stringpool_str293, -1, (int)(size_t)&((struct stringpool_t *)0)->stringpool_str295,
    (int)(size_t)&((struct stringpool_t *)0)->stringpool_str296, (int)(size_t)&((struct stringpool_t *)0)->stringpool_str297, (int)(size_t)&((struct stringpool_t *)0)->stringpool_str298, -1, (int)(size_t)&((struct stringpool_t *)0)->stringpool_str300, -1, (int)(size_t)&((struct stringpool_t *)0)->stringpool_str302, (int)(size_t)&((struct stringpool_t *)0)->stringpool_str303,
    (int)(size_t)&((struct stringpool_t *)0)->stringpool_str304, -1, -1, (int)(size_t)&((struct stringpool_t *)0)->stringpool_str307, (int)(size_t)&((struct stringpool_t *)0)->stringpool_str308, (int)(size_t)&((struct stringpool_t *)0)->stringpool_str309, -1, -1,
    -1, (int)(size_t)&((struct stringpool_t *)0)->stringpool_str313, -1, -1, (int)(size_t)&((struct stringpool_t *)0)->stringpool_str316, -1, -1, -1,
    (int)(size_t)&((struct stringpool_t *)0)->stringpool_str320, -1, -1, (int)(size_t)&((struct stringpool_t *)0)->stringpool_str323, (int)(size_t)&((struct stringpool_t *)0)->stringpool_str324, -1, -1, -1,
    -1, (int)(size_t)&((struct stringpool_t *)0)->stringpool_str329, -1, -1, -1, (int)(size_t)&((struct stringpool_t *)0)->stringpool_str333, (int)(size_t)&((struct stringpool_t *)0)->stringpool_str334, (int)(size_t)&((struct stringpool_t *)0)->stringpool_str335,
    -1, (int)(size_t)&((struct stringpool_t *)0)->stringpool_str337, (int)(size_t)&((struct stringpool_t *)0)->stringpool_str338, -1, -1, -1, -1, (int)(size_t)&((struct stringpool_t *)0)->stringpool_str343,
    -1, -1, -1, -1, -1, -1, -1, (int)(size_t)&((struct stringpool_t *)0)->stringpool_str351,
    -1, -1, -1, -1, -1, (int)(size_t)&((struct stringpool_t *)0)->stringpool_str357, -1, -1,
    -1, -1, -1, -1, (int)(size_t)&((struct stringpool_t *)0)->stringpool_str364, (int)(size_t)&((struct stringpool_t *)0)->stringpool_str365, -1, -1,
    -1, (int)(size_t)&((struct stringpool_t *)0)->stringpool_str369, -1, (int)(size_t)&((struct stringpool_t *)0)->stringpool_str371, -1, -1, (int)(size_t)&((struct stringpool_t *)0)->stringpool_str374, (int)(size_t)&((struct stringpool_t *)0)->stringpool_str375,
    (int)(size_t)&((struct stringpool_t *)0)->stringpool_str376, -1, (int)(size_t)&((struct stringpool_t *)0)->stringpool_str378, -1, -1, -1, -1, -1,
    -1, -1, -1, -1, (int)(size_t)&((struct stringpool_t *)0)->stringpool_str388, -1, -1, -1,
    -1, -1, -1, -1, -1, (int)(size_t)&((struct stringpool_t *)0)->stringpool_str397, -1, (int)(size_t)&((struct stringpool_t *)0)->stringpool_str399,
    (int)(size_t)&((struct stringpool_t *)0)->stringpool_str400, -1, -1, -1, -1, -1, -1, -1,
    -1, -1, -1, -1, -1, -1, (int)(size_t)&((struct stringpool_t *)0)->stringpool_str414, -1,
    (int)(size_t)&((struct stringpool_t *)0)->stringpool_str416, -1, -1, -1, (int)(size_t)&((struct stringpool_t *)0)->stringpool_str420, -1, -1, -1,
    (int)(size_t)&((struct stringpool_t *)0)->stringpool_str424, -1, -1, -1, -1, -1, (int)(size_t)&((struct stringpool_t *)0)->stringpool_str430, -1,
    -1, -1, -1, -1, -1, -1, -1, -1,
    -1, (int)(size_t)&((struct stringpool_t *)0)->stringpool_str441, -1, -1, -1, -1, -1, -1,
    (int)(size_t)&((struct stringpool_t *)0)->stringpool_str448, -1, -1, (int)(size_t)&((struct stringpool_t *)0)->stringpool_str451, -1, -1, -1, -1,
    -1, -1, -1, -1, -1, (int)(size_t)&((struct stringpool_t *)0)->stringpool_str461
  };
  if (len <= 3 && len >= 2) {
    unsigned int key = uc_locale_language_hash(str, len);
    if (key <= 461)
      if (len == lengthtable[key]) {
        const char * s = wordlist[key] + ((const char *)&stringpool_contents);
        if (*str == *s && !memcmp(str + 1, s + 1, len - 1))
          return s;
      }
  }
  return (const char *)0;
}

c_fn const char * uc_locale_language(void) {
  const char * locale_name = libunistring_gl_locale_name(0, "LC_CTYPE");
  const char * p = locale_name;
  while (*p != '\x00' && *p != '_' && *p != '.' && *p != '@')
    p++;
  if (p != locale_name) {
    const char * language = uc_locale_languages_lookup(locale_name, p - locale_name);
    if (language != ((void *)0))
      return language;
  }
  return "";
}

c_tu_end sourceTU

end Libunistring.LibUnicase.LocaleLanguage
