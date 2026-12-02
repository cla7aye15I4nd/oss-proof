import C99.DSL

set_option maxRecDepth 2000000
set_option maxHeartbeats 0

namespace Libunistring.LibUnictype.JoininggroupByname

open C99

c_tu_begin sourceTU "lib/unictype/joininggroup_byname.c"


c_typedef unsigned long size_t;

c_enum {
  UC_JOINING_GROUP_NONE,
  UC_JOINING_GROUP_AIN,
  UC_JOINING_GROUP_ALAPH,
  UC_JOINING_GROUP_ALEF,
  UC_JOINING_GROUP_BEH,
  UC_JOINING_GROUP_BETH,
  UC_JOINING_GROUP_BURUSHASKI_YEH_BARREE,
  UC_JOINING_GROUP_DAL,
  UC_JOINING_GROUP_DALATH_RISH,
  UC_JOINING_GROUP_E,
  UC_JOINING_GROUP_FARSI_YEH,
  UC_JOINING_GROUP_FE,
  UC_JOINING_GROUP_FEH,
  UC_JOINING_GROUP_FINAL_SEMKATH,
  UC_JOINING_GROUP_GAF,
  UC_JOINING_GROUP_GAMAL,
  UC_JOINING_GROUP_HAH,
  UC_JOINING_GROUP_HE,
  UC_JOINING_GROUP_HEH,
  UC_JOINING_GROUP_HEH_GOAL,
  UC_JOINING_GROUP_HETH,
  UC_JOINING_GROUP_KAF,
  UC_JOINING_GROUP_KAPH,
  UC_JOINING_GROUP_KHAPH,
  UC_JOINING_GROUP_KNOTTED_HEH,
  UC_JOINING_GROUP_LAM,
  UC_JOINING_GROUP_LAMADH,
  UC_JOINING_GROUP_MEEM,
  UC_JOINING_GROUP_MIM,
  UC_JOINING_GROUP_NOON,
  UC_JOINING_GROUP_NUN,
  UC_JOINING_GROUP_NYA,
  UC_JOINING_GROUP_PE,
  UC_JOINING_GROUP_QAF,
  UC_JOINING_GROUP_QAPH,
  UC_JOINING_GROUP_REH,
  UC_JOINING_GROUP_REVERSED_PE,
  UC_JOINING_GROUP_SAD,
  UC_JOINING_GROUP_SADHE,
  UC_JOINING_GROUP_SEEN,
  UC_JOINING_GROUP_SEMKATH,
  UC_JOINING_GROUP_SHIN,
  UC_JOINING_GROUP_SWASH_KAF,
  UC_JOINING_GROUP_SYRIAC_WAW,
  UC_JOINING_GROUP_TAH,
  UC_JOINING_GROUP_TAW,
  UC_JOINING_GROUP_TEH_MARBUTA,
  UC_JOINING_GROUP_TEH_MARBUTA_GOAL,
  UC_JOINING_GROUP_TETH,
  UC_JOINING_GROUP_WAW,
  UC_JOINING_GROUP_YEH,
  UC_JOINING_GROUP_YEH_BARREE,
  UC_JOINING_GROUP_YEH_WITH_TAIL,
  UC_JOINING_GROUP_YUDH,
  UC_JOINING_GROUP_YUDH_HE,
  UC_JOINING_GROUP_ZAIN,
  UC_JOINING_GROUP_ZHAIN,
  UC_JOINING_GROUP_ROHINGYA_YEH,
  UC_JOINING_GROUP_STRAIGHT_WAW,
  UC_JOINING_GROUP_MANICHAEAN_ALEPH,
  UC_JOINING_GROUP_MANICHAEAN_BETH,
  UC_JOINING_GROUP_MANICHAEAN_GIMEL,
  UC_JOINING_GROUP_MANICHAEAN_DALETH,
  UC_JOINING_GROUP_MANICHAEAN_WAW,
  UC_JOINING_GROUP_MANICHAEAN_ZAYIN,
  UC_JOINING_GROUP_MANICHAEAN_HETH,
  UC_JOINING_GROUP_MANICHAEAN_TETH,
  UC_JOINING_GROUP_MANICHAEAN_YODH,
  UC_JOINING_GROUP_MANICHAEAN_KAPH,
  UC_JOINING_GROUP_MANICHAEAN_LAMEDH,
  UC_JOINING_GROUP_MANICHAEAN_DHAMEDH,
  UC_JOINING_GROUP_MANICHAEAN_THAMEDH,
  UC_JOINING_GROUP_MANICHAEAN_MEM,
  UC_JOINING_GROUP_MANICHAEAN_NUN,
  UC_JOINING_GROUP_MANICHAEAN_SAMEKH,
  UC_JOINING_GROUP_MANICHAEAN_AYIN,
  UC_JOINING_GROUP_MANICHAEAN_PE,
  UC_JOINING_GROUP_MANICHAEAN_SADHE,
  UC_JOINING_GROUP_MANICHAEAN_QOPH,
  UC_JOINING_GROUP_MANICHAEAN_RESH,
  UC_JOINING_GROUP_MANICHAEAN_TAW,
  UC_JOINING_GROUP_MANICHAEAN_ONE,
  UC_JOINING_GROUP_MANICHAEAN_FIVE,
  UC_JOINING_GROUP_MANICHAEAN_TEN,
  UC_JOINING_GROUP_MANICHAEAN_TWENTY,
  UC_JOINING_GROUP_MANICHAEAN_HUNDRED,
  UC_JOINING_GROUP_AFRICAN_FEH,
  UC_JOINING_GROUP_AFRICAN_QAF,
  UC_JOINING_GROUP_AFRICAN_NOON,
  UC_JOINING_GROUP_MALAYALAM_NGA,
  UC_JOINING_GROUP_MALAYALAM_JA,
  UC_JOINING_GROUP_MALAYALAM_NYA,
  UC_JOINING_GROUP_MALAYALAM_TTA,
  UC_JOINING_GROUP_MALAYALAM_NNA,
  UC_JOINING_GROUP_MALAYALAM_NNNA,
  UC_JOINING_GROUP_MALAYALAM_BHA,
  UC_JOINING_GROUP_MALAYALAM_RA,
  UC_JOINING_GROUP_MALAYALAM_LLA,
  UC_JOINING_GROUP_MALAYALAM_LLLA,
  UC_JOINING_GROUP_MALAYALAM_SSA,
  UC_JOINING_GROUP_HANIFI_ROHINGYA_PA,
  UC_JOINING_GROUP_HANIFI_ROHINGYA_KINNA_YA,
  UC_JOINING_GROUP_THIN_YEH,
  UC_JOINING_GROUP_VERTICAL_TAIL,
  UC_JOINING_GROUP_KASHMIRI_YEH,
  UC_JOINING_GROUP_THIN_NOON,
  UC_JOINING_GROUP_CROWN_BEH,
  UC_JOINING_GROUP_CROWN_HAH,
  UC_JOINING_GROUP_CROWN_SEEN,
  UC_JOINING_GROUP_CROWN_SAD,
  UC_JOINING_GROUP_CROWN_TAH,
  UC_JOINING_GROUP_CROWN_AIN,
  UC_JOINING_GROUP_CROWN_FEH,
  UC_JOINING_GROUP_CROWN_KAF,
  UC_JOINING_GROUP_CROWN_MEEM,
  UC_JOINING_GROUP_CROWN_HEH
};

c_pp "extern int uc_joining_group_byname(const char *) __attribute__((pure));"
c_proto extern int uc_joining_group_byname(const char * joining_group_name);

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

c_struct named_joining_group {
  int name;
  int joining_group;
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

c_fn static inline unsigned int joining_group_hash(const char * str, size_t len) {
  static const unsigned short asso_values[257] = {
    523, 523, 523, 523, 523, 523, 523, 523,
    523, 523, 523, 523, 523, 523, 523, 523,
    523, 523, 523, 523, 523, 523, 523, 523,
    523, 523, 523, 523, 523, 523, 523, 523,
    5, 6, 523, 523, 523, 523, 523, 523,
    523, 523, 523, 523, 523, 523, 523, 523,
    523, 523, 523, 523, 523, 523, 523, 523,
    523, 523, 523, 523, 523, 523, 523, 523,
    523, 5, 16, 5, 109, 8, 91, 57,
    5, 62, 93, 125, 20, 6, 14, 40,
    27, 108, 13, 106, 26, 102, 39, 52,
    20, 95, 167, 16, 523, 523, 523, 523,
    523, 5, 16, 5, 109, 8, 91, 57,
    5, 62, 93, 125, 20, 6, 14, 40,
    27, 108, 13, 106, 26, 102, 39, 52,
    20, 95, 167, 16, 523, 523, 523, 523,
    523, 523, 523, 523, 523, 523, 523, 523,
    523, 523, 523, 523, 523, 523, 523, 523,
    523, 523, 523, 523, 523, 523, 523, 523,
    523, 523, 523, 523, 523, 523, 523, 523,
    523, 523, 523, 523, 523, 523, 523, 523,
    523, 523, 523, 523, 523, 523, 523, 523,
    523, 523, 523, 523, 523, 523, 523, 523,
    523, 523, 523, 523, 523, 523, 523, 523,
    523, 523, 523, 523, 523, 523, 523, 523,
    523, 523, 523, 523, 523, 523, 523, 523,
    523, 523, 523, 523, 523, 523, 523, 523,
    523, 523, 523, 523, 523, 523, 523, 523,
    523, 523, 523, 523, 523, 523, 523, 523,
    523, 523, 523, 523, 523, 523, 523, 523,
    523, 523, 523, 523, 523, 523, 523, 523,
    523, 523, 523, 523, 523, 523, 523, 523,
    523
  };
  unsigned int hval = len;
  switch (hval) {
  default:
    hval += asso_values[(unsigned char)str[11] + 1];
  __c_fallthrough;
  case 11:
    hval += asso_values[(unsigned char)str[10]];
  __c_fallthrough;
  case 10:
    hval += asso_values[(unsigned char)str[9]];
  __c_fallthrough;
  case 9:
  case 8:
    hval += asso_values[(unsigned char)str[7]];
  __c_fallthrough;
  case 7:
    hval += asso_values[(unsigned char)str[6]];
  __c_fallthrough;
  case 6:
    hval += asso_values[(unsigned char)str[5]];
  __c_fallthrough;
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

c_struct joining_group_stringpool_t {
  char joining_group_stringpool_str17[2];
  char joining_group_stringpool_str18[4];
  char joining_group_stringpool_str21[4];
  char joining_group_stringpool_str22[5];
  char joining_group_stringpool_str23[3];
  char joining_group_stringpool_str24[5];
  char joining_group_stringpool_str29[4];
  char joining_group_stringpool_str32[4];
  char joining_group_stringpool_str33[5];
  char joining_group_stringpool_str34[4];
  char joining_group_stringpool_str35[6];
  char joining_group_stringpool_str39[4];
  char joining_group_stringpool_str41[7];
  char joining_group_stringpool_str43[5];
  char joining_group_stringpool_str45[3];
  char joining_group_stringpool_str46[9];
  char joining_group_stringpool_str47[10];
  char joining_group_stringpool_str49[9];
  char joining_group_stringpool_str50[10];
  char joining_group_stringpool_str55[10];
  char joining_group_stringpool_str56[8];
  char joining_group_stringpool_str59[11];
  char joining_group_stringpool_str60[9];
  char joining_group_stringpool_str61[10];
  char joining_group_stringpool_str65[8];
  char joining_group_stringpool_str67[9];
  char joining_group_stringpool_str68[10];
  char joining_group_stringpool_str72[5];
  char joining_group_stringpool_str73[16];
  char joining_group_stringpool_str74[16];
  char joining_group_stringpool_str75[12];
  char joining_group_stringpool_str76[18];
  char joining_group_stringpool_str77[4];
  char joining_group_stringpool_str78[18];
  char joining_group_stringpool_str79[19];
  char joining_group_stringpool_str81[16];
  char joining_group_stringpool_str82[15];
  char joining_group_stringpool_str83[14];
  char joining_group_stringpool_str84[4];
  char joining_group_stringpool_str85[17];
  char joining_group_stringpool_str86[4];
  char joining_group_stringpool_str87[6];
  char joining_group_stringpool_str88[16];
  char joining_group_stringpool_str89[17];
  char joining_group_stringpool_str90[14];
  char joining_group_stringpool_str91[15];
  char joining_group_stringpool_str92[13];
  char joining_group_stringpool_str93[16];
  char joining_group_stringpool_str94[17];
  char joining_group_stringpool_str95[13];
  char joining_group_stringpool_str96[18];
  char joining_group_stringpool_str97[15];
  char joining_group_stringpool_str98[17];
  char joining_group_stringpool_str100[17];
  char joining_group_stringpool_str102[13];
  char joining_group_stringpool_str105[14];
  char joining_group_stringpool_str106[9];
  char joining_group_stringpool_str107[4];
  char joining_group_stringpool_str109[3];
  char joining_group_stringpool_str111[4];
  char joining_group_stringpool_str112[4];
  char joining_group_stringpool_str113[10];
  char joining_group_stringpool_str114[13];
  char joining_group_stringpool_str115[12];
  char joining_group_stringpool_str116[15];
  char joining_group_stringpool_str117[4];
  char joining_group_stringpool_str118[14];
  char joining_group_stringpool_str119[15];
  char joining_group_stringpool_str120[5];
  char joining_group_stringpool_str121[9];
  char joining_group_stringpool_str122[5];
  char joining_group_stringpool_str123[14];
  char joining_group_stringpool_str124[6];
  char joining_group_stringpool_str126[13];
  char joining_group_stringpool_str127[14];
  char joining_group_stringpool_str128[16];
  char joining_group_stringpool_str129[5];
  char joining_group_stringpool_str130[16];
  char joining_group_stringpool_str132[5];
  char joining_group_stringpool_str133[4];
  char joining_group_stringpool_str134[15];
  char joining_group_stringpool_str135[9];
  char joining_group_stringpool_str136[10];
  char joining_group_stringpool_str137[4];
  char joining_group_stringpool_str139[5];
  char joining_group_stringpool_str140[6];
  char joining_group_stringpool_str141[17];
  char joining_group_stringpool_str142[14];
  char joining_group_stringpool_str144[14];
  char joining_group_stringpool_str145[13];
  char joining_group_stringpool_str147[9];
  char joining_group_stringpool_str148[10];
  char joining_group_stringpool_str150[14];
  char joining_group_stringpool_str152[9];
  char joining_group_stringpool_str153[18];
  char joining_group_stringpool_str154[10];
  char joining_group_stringpool_str155[12];
  char joining_group_stringpool_str156[4];
  char joining_group_stringpool_str157[8];
  char joining_group_stringpool_str158[15];
  char joining_group_stringpool_str159[14];
  char joining_group_stringpool_str160[11];
  char joining_group_stringpool_str163[10];
  char joining_group_stringpool_str166[15];
  char joining_group_stringpool_str169[15];
  char joining_group_stringpool_str170[16];
  char joining_group_stringpool_str172[13];
  char joining_group_stringpool_str173[19];
  char joining_group_stringpool_str174[16];
  char joining_group_stringpool_str175[11];
  char joining_group_stringpool_str176[14];
  char joining_group_stringpool_str177[14];
  char joining_group_stringpool_str178[15];
  char joining_group_stringpool_str179[15];
  char joining_group_stringpool_str181[13];
  char joining_group_stringpool_str182[13];
  char joining_group_stringpool_str183[13];
  char joining_group_stringpool_str184[15];
  char joining_group_stringpool_str185[11];
  char joining_group_stringpool_str186[17];
  char joining_group_stringpool_str187[14];
  char joining_group_stringpool_str188[16];
  char joining_group_stringpool_str189[17];
  char joining_group_stringpool_str190[5];
  char joining_group_stringpool_str191[6];
  char joining_group_stringpool_str192[14];
  char joining_group_stringpool_str196[14];
  char joining_group_stringpool_str197[15];
  char joining_group_stringpool_str200[17];
  char joining_group_stringpool_str203[15];
  char joining_group_stringpool_str206[5];
  char joining_group_stringpool_str207[4];
  char joining_group_stringpool_str213[18];
  char joining_group_stringpool_str214[11];
  char joining_group_stringpool_str216[15];
  char joining_group_stringpool_str217[9];
  char joining_group_stringpool_str218[10];
  char joining_group_stringpool_str219[7];
  char joining_group_stringpool_str220[19];
  char joining_group_stringpool_str223[4];
  char joining_group_stringpool_str224[4];
  char joining_group_stringpool_str225[8];
  char joining_group_stringpool_str226[25];
  char joining_group_stringpool_str227[17];
  char joining_group_stringpool_str228[16];
  char joining_group_stringpool_str232[22];
  char joining_group_stringpool_str234[14];
  char joining_group_stringpool_str235[16];
  char joining_group_stringpool_str236[18];
  char joining_group_stringpool_str237[19];
  char joining_group_stringpool_str239[12];
  char joining_group_stringpool_str243[15];
  char joining_group_stringpool_str245[14];
  char joining_group_stringpool_str249[15];
  char joining_group_stringpool_str252[10];
  char joining_group_stringpool_str253[10];
  char joining_group_stringpool_str255[16];
  char joining_group_stringpool_str262[18];
  char joining_group_stringpool_str264[12];
  char joining_group_stringpool_str270[11];
  char joining_group_stringpool_str273[12];
  char joining_group_stringpool_str281[11];
  char joining_group_stringpool_str282[15];
  char joining_group_stringpool_str286[13];
  char joining_group_stringpool_str288[15];
  char joining_group_stringpool_str290[12];
  char joining_group_stringpool_str296[12];
  char joining_group_stringpool_str298[12];
  char joining_group_stringpool_str302[17];
  char joining_group_stringpool_str324[10];
  char joining_group_stringpool_str338[9];
  char joining_group_stringpool_str340[12];
  char joining_group_stringpool_str353[14];
  char joining_group_stringpool_str355[9];
  char joining_group_stringpool_str361[13];
  char joining_group_stringpool_str377[11];
  char joining_group_stringpool_str383[13];
  char joining_group_stringpool_str392[13];
  char joining_group_stringpool_str393[10];
  char joining_group_stringpool_str449[13];
  char joining_group_stringpool_str478[9];
  char joining_group_stringpool_str497[22];
  char joining_group_stringpool_str509[20];
  char joining_group_stringpool_str522[14];
};

c_global static const struct joining_group_stringpool_t joining_group_stringpool_contents = {
  "E", "Hah", "Heh", "Heth", "He", "Meem", "Reh", "Beh",
  "Beth", "Lam", "Alaph", "Tah", "Lamadh", "Teth", "Pe", "CrownHah",
  "Crown Hah", "CrownHeh", "Crown Heh", "CrownMeem", "ThinYeh", "Crown Meem", "CrownBeh", "Crown Beh",
  "HehGoal", "CrownTah", "Crown Tah", "Noon", "Manichaean Beth", "ManichaeanAleph", "MalayalamRa", "Manichaean Lamedh",
  "Mim", "Manichaean Daleth", "Manichaean Dhamedh", "Manichaean Qoph", "Manichaean Mem", "Malayalam Nga", "Ain", "Manichaean Aleph",
  "Taw", "Gamal", "Manichaean Kaph", "Manichaean Gimel", "Malayalam Lla", "Malayalam Llla", "Malayalam Ra", "Manichaean Ayin",
  "Manichaean Zayin", "MalayalamBha", "Manichaean Samekh", "Manichaean One", "Manichaean Sadhe", "ManichaeanLamedh", "MalayalamNna", "MalayalamLlla",
  "Heh Goal", "Feh", "Fe", "Yeh", "Waw", "Crown Ain", "MalayalamLla", "Teh Marbuta",
  "Manichaean Nun", "Nya", "Malayalam Nna", "Malayalam Nnna", "Alef", "CrownAin", "Qaph", "ManichaeanNun",
  "Sadhe", "MalayalamTta", "MalayalamNnna", "Manichaean Five", "Shin", "Manichaean Heth", "Seen", "Nun",
  "Manichaean Waw", "CrownFeh", "Crown Feh", "Dal", "Kaph", "Khaph", "Teh Marbuta Goal", "Malayalam Bha",
  "ManichaeanOne", "MalayalamNga", "ThinNoon", "Thin Noon", "ManichaeanTaw", "Thin Yeh", "ManichaeanThamedh", "YehBarree",
  "MalayalamJa", "Gaf", "Semkath", "ManichaeanHeth", "ManichaeanMem", "Yeh Barree", "CrownSeen", "ManichaeanResh",
  "ManichaeanBeth", "Manichaean Teth", "Malayalam Ja", "Manichaean Thamedh", "Manichaean Resh", "Crown Seen", "ManichaeanWaw", "Manichaean Pe",
  "Manichaean Ten", "ManichaeanTeth", "ManichaeanPe", "VerticalTail", "MalayalamNya", "ManichaeanYodh", "TehMarbuta", "ManichaeanSamekh",
  "ManichaeanTen", "ManichaeanSadhe", "ManichaeanDaleth", "Zain", "Zhain", "Malayalam Tta", "Malayalam Ssa", "ManichaeanQoph",
  "ManichaeanTwenty", "ManichaeanKaph", "Yudh", "Qaf", "ManichaeanHundred", "DalathRish", "Manichaean Taw", "FarsiYeh",
  "Farsi Yeh", "YudhHe", "Hanifi Rohingya Pa", "Sad", "Kaf", "Yudh He", "Hanifi Rohingya Kinna Ya", "HanifiRohingyaPa",
  "ManichaeanGimel", "HanifiRohingyaKinnaYa", "Vertical Tail", "Manichaean Yodh", "ManichaeanDhamedh", "Manichaean Hundred", "RohingyaYeh", "ManichaeanAyin",
  "Malayalam Nya", "ManichaeanFive", "Crown Sad", "Crown Kaf", "ManichaeanZayin", "Manichaean Twenty", "Dalath Rish", "ReversedPe",
  "YehWithTail", "KnottedHeh", "NoJoiningGroup", "MalayalamSsa", "TehMarbutaGoal", "Knotted Heh", "KashmiriYeh", "Reversed Pe",
  "No Joining Group", "SyriacWaw", "CrownKaf", "StraightWaw", "Yeh with tail", "CrownSad", "Straight Waw", "Syriac Waw",
  "FinalSemkath", "Rohingya Yeh", "Swash Kaf", "Kashmiri Yeh", "SwashKaf", "Burushaski Yeh Barree", "BurushaskiYehBarree", "Final Semkath"
};

c_global static const struct named_joining_group joining_group_names[523] = {
  { -1, 0 }, { -1, 0 }, { -1, 0 }, { -1, 0 }, { -1, 0 }, { -1, 0 }, { -1, 0 }, { -1, 0 },
  { -1, 0 }, { -1, 0 }, { -1, 0 }, { -1, 0 }, { -1, 0 }, { -1, 0 }, { -1, 0 }, { -1, 0 },
  { -1, 0 }, { (int)(size_t)&((struct joining_group_stringpool_t *)0)->joining_group_stringpool_str17, UC_JOINING_GROUP_E }, { (int)(size_t)&((struct joining_group_stringpool_t *)0)->joining_group_stringpool_str18, UC_JOINING_GROUP_HAH }, { -1, 0 }, { -1, 0 }, { (int)(size_t)&((struct joining_group_stringpool_t *)0)->joining_group_stringpool_str21, UC_JOINING_GROUP_HEH }, { (int)(size_t)&((struct joining_group_stringpool_t *)0)->joining_group_stringpool_str22, UC_JOINING_GROUP_HETH }, { (int)(size_t)&((struct joining_group_stringpool_t *)0)->joining_group_stringpool_str23, UC_JOINING_GROUP_HE },
  { (int)(size_t)&((struct joining_group_stringpool_t *)0)->joining_group_stringpool_str24, UC_JOINING_GROUP_MEEM }, { -1, 0 }, { -1, 0 }, { -1, 0 }, { -1, 0 }, { (int)(size_t)&((struct joining_group_stringpool_t *)0)->joining_group_stringpool_str29, UC_JOINING_GROUP_REH }, { -1, 0 }, { -1, 0 },
  { (int)(size_t)&((struct joining_group_stringpool_t *)0)->joining_group_stringpool_str32, UC_JOINING_GROUP_BEH }, { (int)(size_t)&((struct joining_group_stringpool_t *)0)->joining_group_stringpool_str33, UC_JOINING_GROUP_BETH }, { (int)(size_t)&((struct joining_group_stringpool_t *)0)->joining_group_stringpool_str34, UC_JOINING_GROUP_LAM }, { (int)(size_t)&((struct joining_group_stringpool_t *)0)->joining_group_stringpool_str35, UC_JOINING_GROUP_ALAPH }, { -1, 0 }, { -1, 0 }, { -1, 0 }, { (int)(size_t)&((struct joining_group_stringpool_t *)0)->joining_group_stringpool_str39, UC_JOINING_GROUP_TAH },
  { -1, 0 }, { (int)(size_t)&((struct joining_group_stringpool_t *)0)->joining_group_stringpool_str41, UC_JOINING_GROUP_LAMADH }, { -1, 0 }, { (int)(size_t)&((struct joining_group_stringpool_t *)0)->joining_group_stringpool_str43, UC_JOINING_GROUP_TETH }, { -1, 0 }, { (int)(size_t)&((struct joining_group_stringpool_t *)0)->joining_group_stringpool_str45, UC_JOINING_GROUP_PE }, { (int)(size_t)&((struct joining_group_stringpool_t *)0)->joining_group_stringpool_str46, UC_JOINING_GROUP_CROWN_HAH }, { (int)(size_t)&((struct joining_group_stringpool_t *)0)->joining_group_stringpool_str47, UC_JOINING_GROUP_CROWN_HAH },
  { -1, 0 }, { (int)(size_t)&((struct joining_group_stringpool_t *)0)->joining_group_stringpool_str49, UC_JOINING_GROUP_CROWN_HEH }, { (int)(size_t)&((struct joining_group_stringpool_t *)0)->joining_group_stringpool_str50, UC_JOINING_GROUP_CROWN_HEH }, { -1, 0 }, { -1, 0 }, { -1, 0 }, { -1, 0 }, { (int)(size_t)&((struct joining_group_stringpool_t *)0)->joining_group_stringpool_str55, UC_JOINING_GROUP_CROWN_MEEM },
  { (int)(size_t)&((struct joining_group_stringpool_t *)0)->joining_group_stringpool_str56, UC_JOINING_GROUP_THIN_YEH }, { -1, 0 }, { -1, 0 }, { (int)(size_t)&((struct joining_group_stringpool_t *)0)->joining_group_stringpool_str59, UC_JOINING_GROUP_CROWN_MEEM }, { (int)(size_t)&((struct joining_group_stringpool_t *)0)->joining_group_stringpool_str60, UC_JOINING_GROUP_CROWN_BEH }, { (int)(size_t)&((struct joining_group_stringpool_t *)0)->joining_group_stringpool_str61, UC_JOINING_GROUP_CROWN_BEH }, { -1, 0 }, { -1, 0 },
  { -1, 0 }, { (int)(size_t)&((struct joining_group_stringpool_t *)0)->joining_group_stringpool_str65, UC_JOINING_GROUP_HEH_GOAL }, { -1, 0 }, { (int)(size_t)&((struct joining_group_stringpool_t *)0)->joining_group_stringpool_str67, UC_JOINING_GROUP_CROWN_TAH }, { (int)(size_t)&((struct joining_group_stringpool_t *)0)->joining_group_stringpool_str68, UC_JOINING_GROUP_CROWN_TAH }, { -1, 0 }, { -1, 0 }, { -1, 0 },
  { (int)(size_t)&((struct joining_group_stringpool_t *)0)->joining_group_stringpool_str72, UC_JOINING_GROUP_NOON }, { (int)(size_t)&((struct joining_group_stringpool_t *)0)->joining_group_stringpool_str73, UC_JOINING_GROUP_MANICHAEAN_BETH }, { (int)(size_t)&((struct joining_group_stringpool_t *)0)->joining_group_stringpool_str74, UC_JOINING_GROUP_MANICHAEAN_ALEPH }, { (int)(size_t)&((struct joining_group_stringpool_t *)0)->joining_group_stringpool_str75, UC_JOINING_GROUP_MALAYALAM_RA }, { (int)(size_t)&((struct joining_group_stringpool_t *)0)->joining_group_stringpool_str76, UC_JOINING_GROUP_MANICHAEAN_LAMEDH }, { (int)(size_t)&((struct joining_group_stringpool_t *)0)->joining_group_stringpool_str77, UC_JOINING_GROUP_MIM }, { (int)(size_t)&((struct joining_group_stringpool_t *)0)->joining_group_stringpool_str78, UC_JOINING_GROUP_MANICHAEAN_DALETH }, { (int)(size_t)&((struct joining_group_stringpool_t *)0)->joining_group_stringpool_str79, UC_JOINING_GROUP_MANICHAEAN_DHAMEDH },
  { -1, 0 }, { (int)(size_t)&((struct joining_group_stringpool_t *)0)->joining_group_stringpool_str81, UC_JOINING_GROUP_MANICHAEAN_QOPH }, { (int)(size_t)&((struct joining_group_stringpool_t *)0)->joining_group_stringpool_str82, UC_JOINING_GROUP_MANICHAEAN_MEM }, { (int)(size_t)&((struct joining_group_stringpool_t *)0)->joining_group_stringpool_str83, UC_JOINING_GROUP_MALAYALAM_NGA }, { (int)(size_t)&((struct joining_group_stringpool_t *)0)->joining_group_stringpool_str84, UC_JOINING_GROUP_AIN }, { (int)(size_t)&((struct joining_group_stringpool_t *)0)->joining_group_stringpool_str85, UC_JOINING_GROUP_MANICHAEAN_ALEPH }, { (int)(size_t)&((struct joining_group_stringpool_t *)0)->joining_group_stringpool_str86, UC_JOINING_GROUP_TAW }, { (int)(size_t)&((struct joining_group_stringpool_t *)0)->joining_group_stringpool_str87, UC_JOINING_GROUP_GAMAL },
  { (int)(size_t)&((struct joining_group_stringpool_t *)0)->joining_group_stringpool_str88, UC_JOINING_GROUP_MANICHAEAN_KAPH }, { (int)(size_t)&((struct joining_group_stringpool_t *)0)->joining_group_stringpool_str89, UC_JOINING_GROUP_MANICHAEAN_GIMEL }, { (int)(size_t)&((struct joining_group_stringpool_t *)0)->joining_group_stringpool_str90, UC_JOINING_GROUP_MALAYALAM_LLA }, { (int)(size_t)&((struct joining_group_stringpool_t *)0)->joining_group_stringpool_str91, UC_JOINING_GROUP_MALAYALAM_LLLA }, { (int)(size_t)&((struct joining_group_stringpool_t *)0)->joining_group_stringpool_str92, UC_JOINING_GROUP_MALAYALAM_RA }, { (int)(size_t)&((struct joining_group_stringpool_t *)0)->joining_group_stringpool_str93, UC_JOINING_GROUP_MANICHAEAN_AYIN }, { (int)(size_t)&((struct joining_group_stringpool_t *)0)->joining_group_stringpool_str94, UC_JOINING_GROUP_MANICHAEAN_ZAYIN }, { (int)(size_t)&((struct joining_group_stringpool_t *)0)->joining_group_stringpool_str95, UC_JOINING_GROUP_MALAYALAM_BHA },
  { (int)(size_t)&((struct joining_group_stringpool_t *)0)->joining_group_stringpool_str96, UC_JOINING_GROUP_MANICHAEAN_SAMEKH }, { (int)(size_t)&((struct joining_group_stringpool_t *)0)->joining_group_stringpool_str97, UC_JOINING_GROUP_MANICHAEAN_ONE }, { (int)(size_t)&((struct joining_group_stringpool_t *)0)->joining_group_stringpool_str98, UC_JOINING_GROUP_MANICHAEAN_SADHE }, { -1, 0 }, { (int)(size_t)&((struct joining_group_stringpool_t *)0)->joining_group_stringpool_str100, UC_JOINING_GROUP_MANICHAEAN_LAMEDH }, { -1, 0 }, { (int)(size_t)&((struct joining_group_stringpool_t *)0)->joining_group_stringpool_str102, UC_JOINING_GROUP_MALAYALAM_NNA }, { -1, 0 },
  { -1, 0 }, { (int)(size_t)&((struct joining_group_stringpool_t *)0)->joining_group_stringpool_str105, UC_JOINING_GROUP_MALAYALAM_LLLA }, { (int)(size_t)&((struct joining_group_stringpool_t *)0)->joining_group_stringpool_str106, UC_JOINING_GROUP_HEH_GOAL }, { (int)(size_t)&((struct joining_group_stringpool_t *)0)->joining_group_stringpool_str107, UC_JOINING_GROUP_FEH }, { -1, 0 }, { (int)(size_t)&((struct joining_group_stringpool_t *)0)->joining_group_stringpool_str109, UC_JOINING_GROUP_FE }, { -1, 0 }, { (int)(size_t)&((struct joining_group_stringpool_t *)0)->joining_group_stringpool_str111, UC_JOINING_GROUP_YEH },
  { (int)(size_t)&((struct joining_group_stringpool_t *)0)->joining_group_stringpool_str112, UC_JOINING_GROUP_WAW }, { (int)(size_t)&((struct joining_group_stringpool_t *)0)->joining_group_stringpool_str113, UC_JOINING_GROUP_CROWN_AIN }, { (int)(size_t)&((struct joining_group_stringpool_t *)0)->joining_group_stringpool_str114, UC_JOINING_GROUP_MALAYALAM_LLA }, { (int)(size_t)&((struct joining_group_stringpool_t *)0)->joining_group_stringpool_str115, UC_JOINING_GROUP_TEH_MARBUTA }, { (int)(size_t)&((struct joining_group_stringpool_t *)0)->joining_group_stringpool_str116, UC_JOINING_GROUP_MANICHAEAN_NUN }, { (int)(size_t)&((struct joining_group_stringpool_t *)0)->joining_group_stringpool_str117, UC_JOINING_GROUP_NYA }, { (int)(size_t)&((struct joining_group_stringpool_t *)0)->joining_group_stringpool_str118, UC_JOINING_GROUP_MALAYALAM_NNA }, { (int)(size_t)&((struct joining_group_stringpool_t *)0)->joining_group_stringpool_str119, UC_JOINING_GROUP_MALAYALAM_NNNA },
  { (int)(size_t)&((struct joining_group_stringpool_t *)0)->joining_group_stringpool_str120, UC_JOINING_GROUP_ALEF }, { (int)(size_t)&((struct joining_group_stringpool_t *)0)->joining_group_stringpool_str121, UC_JOINING_GROUP_CROWN_AIN }, { (int)(size_t)&((struct joining_group_stringpool_t *)0)->joining_group_stringpool_str122, UC_JOINING_GROUP_QAPH }, { (int)(size_t)&((struct joining_group_stringpool_t *)0)->joining_group_stringpool_str123, UC_JOINING_GROUP_MANICHAEAN_NUN }, { (int)(size_t)&((struct joining_group_stringpool_t *)0)->joining_group_stringpool_str124, UC_JOINING_GROUP_SADHE }, { -1, 0 }, { (int)(size_t)&((struct joining_group_stringpool_t *)0)->joining_group_stringpool_str126, UC_JOINING_GROUP_MALAYALAM_TTA }, { (int)(size_t)&((struct joining_group_stringpool_t *)0)->joining_group_stringpool_str127, UC_JOINING_GROUP_MALAYALAM_NNNA },
  { (int)(size_t)&((struct joining_group_stringpool_t *)0)->joining_group_stringpool_str128, UC_JOINING_GROUP_MANICHAEAN_FIVE }, { (int)(size_t)&((struct joining_group_stringpool_t *)0)->joining_group_stringpool_str129, UC_JOINING_GROUP_SHIN }, { (int)(size_t)&((struct joining_group_stringpool_t *)0)->joining_group_stringpool_str130, UC_JOINING_GROUP_MANICHAEAN_HETH }, { -1, 0 }, { (int)(size_t)&((struct joining_group_stringpool_t *)0)->joining_group_stringpool_str132, UC_JOINING_GROUP_SEEN }, { (int)(size_t)&((struct joining_group_stringpool_t *)0)->joining_group_stringpool_str133, UC_JOINING_GROUP_NUN }, { (int)(size_t)&((struct joining_group_stringpool_t *)0)->joining_group_stringpool_str134, UC_JOINING_GROUP_MANICHAEAN_WAW }, { (int)(size_t)&((struct joining_group_stringpool_t *)0)->joining_group_stringpool_str135, UC_JOINING_GROUP_CROWN_FEH },
  { (int)(size_t)&((struct joining_group_stringpool_t *)0)->joining_group_stringpool_str136, UC_JOINING_GROUP_CROWN_FEH }, { (int)(size_t)&((struct joining_group_stringpool_t *)0)->joining_group_stringpool_str137, UC_JOINING_GROUP_DAL }, { -1, 0 }, { (int)(size_t)&((struct joining_group_stringpool_t *)0)->joining_group_stringpool_str139, UC_JOINING_GROUP_KAPH }, { (int)(size_t)&((struct joining_group_stringpool_t *)0)->joining_group_stringpool_str140, UC_JOINING_GROUP_KHAPH }, { (int)(size_t)&((struct joining_group_stringpool_t *)0)->joining_group_stringpool_str141, UC_JOINING_GROUP_TEH_MARBUTA_GOAL }, { (int)(size_t)&((struct joining_group_stringpool_t *)0)->joining_group_stringpool_str142, UC_JOINING_GROUP_MALAYALAM_BHA }, { -1, 0 },
  { (int)(size_t)&((struct joining_group_stringpool_t *)0)->joining_group_stringpool_str144, UC_JOINING_GROUP_MANICHAEAN_ONE }, { (int)(size_t)&((struct joining_group_stringpool_t *)0)->joining_group_stringpool_str145, UC_JOINING_GROUP_MALAYALAM_NGA }, { -1, 0 }, { (int)(size_t)&((struct joining_group_stringpool_t *)0)->joining_group_stringpool_str147, UC_JOINING_GROUP_THIN_NOON }, { (int)(size_t)&((struct joining_group_stringpool_t *)0)->joining_group_stringpool_str148, UC_JOINING_GROUP_THIN_NOON }, { -1, 0 }, { (int)(size_t)&((struct joining_group_stringpool_t *)0)->joining_group_stringpool_str150, UC_JOINING_GROUP_MANICHAEAN_TAW }, { -1, 0 },
  { (int)(size_t)&((struct joining_group_stringpool_t *)0)->joining_group_stringpool_str152, UC_JOINING_GROUP_THIN_YEH }, { (int)(size_t)&((struct joining_group_stringpool_t *)0)->joining_group_stringpool_str153, UC_JOINING_GROUP_MANICHAEAN_THAMEDH }, { (int)(size_t)&((struct joining_group_stringpool_t *)0)->joining_group_stringpool_str154, UC_JOINING_GROUP_YEH_BARREE }, { (int)(size_t)&((struct joining_group_stringpool_t *)0)->joining_group_stringpool_str155, UC_JOINING_GROUP_MALAYALAM_JA }, { (int)(size_t)&((struct joining_group_stringpool_t *)0)->joining_group_stringpool_str156, UC_JOINING_GROUP_GAF }, { (int)(size_t)&((struct joining_group_stringpool_t *)0)->joining_group_stringpool_str157, UC_JOINING_GROUP_SEMKATH }, { (int)(size_t)&((struct joining_group_stringpool_t *)0)->joining_group_stringpool_str158, UC_JOINING_GROUP_MANICHAEAN_HETH }, { (int)(size_t)&((struct joining_group_stringpool_t *)0)->joining_group_stringpool_str159, UC_JOINING_GROUP_MANICHAEAN_MEM },
  { (int)(size_t)&((struct joining_group_stringpool_t *)0)->joining_group_stringpool_str160, UC_JOINING_GROUP_YEH_BARREE }, { -1, 0 }, { -1, 0 }, { (int)(size_t)&((struct joining_group_stringpool_t *)0)->joining_group_stringpool_str163, UC_JOINING_GROUP_CROWN_SEEN }, { -1, 0 }, { -1, 0 }, { (int)(size_t)&((struct joining_group_stringpool_t *)0)->joining_group_stringpool_str166, UC_JOINING_GROUP_MANICHAEAN_RESH }, { -1, 0 },
  { -1, 0 }, { (int)(size_t)&((struct joining_group_stringpool_t *)0)->joining_group_stringpool_str169, UC_JOINING_GROUP_MANICHAEAN_BETH }, { (int)(size_t)&((struct joining_group_stringpool_t *)0)->joining_group_stringpool_str170, UC_JOINING_GROUP_MANICHAEAN_TETH }, { -1, 0 }, { (int)(size_t)&((struct joining_group_stringpool_t *)0)->joining_group_stringpool_str172, UC_JOINING_GROUP_MALAYALAM_JA }, { (int)(size_t)&((struct joining_group_stringpool_t *)0)->joining_group_stringpool_str173, UC_JOINING_GROUP_MANICHAEAN_THAMEDH }, { (int)(size_t)&((struct joining_group_stringpool_t *)0)->joining_group_stringpool_str174, UC_JOINING_GROUP_MANICHAEAN_RESH }, { (int)(size_t)&((struct joining_group_stringpool_t *)0)->joining_group_stringpool_str175, UC_JOINING_GROUP_CROWN_SEEN },
  { (int)(size_t)&((struct joining_group_stringpool_t *)0)->joining_group_stringpool_str176, UC_JOINING_GROUP_MANICHAEAN_WAW }, { (int)(size_t)&((struct joining_group_stringpool_t *)0)->joining_group_stringpool_str177, UC_JOINING_GROUP_MANICHAEAN_PE }, { (int)(size_t)&((struct joining_group_stringpool_t *)0)->joining_group_stringpool_str178, UC_JOINING_GROUP_MANICHAEAN_TEN }, { (int)(size_t)&((struct joining_group_stringpool_t *)0)->joining_group_stringpool_str179, UC_JOINING_GROUP_MANICHAEAN_TETH }, { -1, 0 }, { (int)(size_t)&((struct joining_group_stringpool_t *)0)->joining_group_stringpool_str181, UC_JOINING_GROUP_MANICHAEAN_PE }, { (int)(size_t)&((struct joining_group_stringpool_t *)0)->joining_group_stringpool_str182, UC_JOINING_GROUP_VERTICAL_TAIL }, { (int)(size_t)&((struct joining_group_stringpool_t *)0)->joining_group_stringpool_str183, UC_JOINING_GROUP_MALAYALAM_NYA },
  { (int)(size_t)&((struct joining_group_stringpool_t *)0)->joining_group_stringpool_str184, UC_JOINING_GROUP_MANICHAEAN_YODH }, { (int)(size_t)&((struct joining_group_stringpool_t *)0)->joining_group_stringpool_str185, UC_JOINING_GROUP_TEH_MARBUTA }, { (int)(size_t)&((struct joining_group_stringpool_t *)0)->joining_group_stringpool_str186, UC_JOINING_GROUP_MANICHAEAN_SAMEKH }, { (int)(size_t)&((struct joining_group_stringpool_t *)0)->joining_group_stringpool_str187, UC_JOINING_GROUP_MANICHAEAN_TEN }, { (int)(size_t)&((struct joining_group_stringpool_t *)0)->joining_group_stringpool_str188, UC_JOINING_GROUP_MANICHAEAN_SADHE }, { (int)(size_t)&((struct joining_group_stringpool_t *)0)->joining_group_stringpool_str189, UC_JOINING_GROUP_MANICHAEAN_DALETH }, { (int)(size_t)&((struct joining_group_stringpool_t *)0)->joining_group_stringpool_str190, UC_JOINING_GROUP_ZAIN }, { (int)(size_t)&((struct joining_group_stringpool_t *)0)->joining_group_stringpool_str191, UC_JOINING_GROUP_ZHAIN },
  { (int)(size_t)&((struct joining_group_stringpool_t *)0)->joining_group_stringpool_str192, UC_JOINING_GROUP_MALAYALAM_TTA }, { -1, 0 }, { -1, 0 }, { -1, 0 }, { (int)(size_t)&((struct joining_group_stringpool_t *)0)->joining_group_stringpool_str196, UC_JOINING_GROUP_MALAYALAM_SSA }, { (int)(size_t)&((struct joining_group_stringpool_t *)0)->joining_group_stringpool_str197, UC_JOINING_GROUP_MANICHAEAN_QOPH }, { -1, 0 }, { -1, 0 },
  { (int)(size_t)&((struct joining_group_stringpool_t *)0)->joining_group_stringpool_str200, UC_JOINING_GROUP_MANICHAEAN_TWENTY }, { -1, 0 }, { -1, 0 }, { (int)(size_t)&((struct joining_group_stringpool_t *)0)->joining_group_stringpool_str203, UC_JOINING_GROUP_MANICHAEAN_KAPH }, { -1, 0 }, { -1, 0 }, { (int)(size_t)&((struct joining_group_stringpool_t *)0)->joining_group_stringpool_str206, UC_JOINING_GROUP_YUDH }, { (int)(size_t)&((struct joining_group_stringpool_t *)0)->joining_group_stringpool_str207, UC_JOINING_GROUP_QAF },
  { -1, 0 }, { -1, 0 }, { -1, 0 }, { -1, 0 }, { -1, 0 }, { (int)(size_t)&((struct joining_group_stringpool_t *)0)->joining_group_stringpool_str213, UC_JOINING_GROUP_MANICHAEAN_HUNDRED }, { (int)(size_t)&((struct joining_group_stringpool_t *)0)->joining_group_stringpool_str214, UC_JOINING_GROUP_DALATH_RISH }, { -1, 0 },
  { (int)(size_t)&((struct joining_group_stringpool_t *)0)->joining_group_stringpool_str216, UC_JOINING_GROUP_MANICHAEAN_TAW }, { (int)(size_t)&((struct joining_group_stringpool_t *)0)->joining_group_stringpool_str217, UC_JOINING_GROUP_FARSI_YEH }, { (int)(size_t)&((struct joining_group_stringpool_t *)0)->joining_group_stringpool_str218, UC_JOINING_GROUP_FARSI_YEH }, { (int)(size_t)&((struct joining_group_stringpool_t *)0)->joining_group_stringpool_str219, UC_JOINING_GROUP_YUDH_HE }, { (int)(size_t)&((struct joining_group_stringpool_t *)0)->joining_group_stringpool_str220, UC_JOINING_GROUP_HANIFI_ROHINGYA_PA }, { -1, 0 }, { -1, 0 }, { (int)(size_t)&((struct joining_group_stringpool_t *)0)->joining_group_stringpool_str223, UC_JOINING_GROUP_SAD },
  { (int)(size_t)&((struct joining_group_stringpool_t *)0)->joining_group_stringpool_str224, UC_JOINING_GROUP_KAF }, { (int)(size_t)&((struct joining_group_stringpool_t *)0)->joining_group_stringpool_str225, UC_JOINING_GROUP_YUDH_HE }, { (int)(size_t)&((struct joining_group_stringpool_t *)0)->joining_group_stringpool_str226, UC_JOINING_GROUP_HANIFI_ROHINGYA_KINNA_YA }, { (int)(size_t)&((struct joining_group_stringpool_t *)0)->joining_group_stringpool_str227, UC_JOINING_GROUP_HANIFI_ROHINGYA_PA }, { (int)(size_t)&((struct joining_group_stringpool_t *)0)->joining_group_stringpool_str228, UC_JOINING_GROUP_MANICHAEAN_GIMEL }, { -1, 0 }, { -1, 0 }, { -1, 0 },
  { (int)(size_t)&((struct joining_group_stringpool_t *)0)->joining_group_stringpool_str232, UC_JOINING_GROUP_HANIFI_ROHINGYA_KINNA_YA }, { -1, 0 }, { (int)(size_t)&((struct joining_group_stringpool_t *)0)->joining_group_stringpool_str234, UC_JOINING_GROUP_VERTICAL_TAIL }, { (int)(size_t)&((struct joining_group_stringpool_t *)0)->joining_group_stringpool_str235, UC_JOINING_GROUP_MANICHAEAN_YODH }, { (int)(size_t)&((struct joining_group_stringpool_t *)0)->joining_group_stringpool_str236, UC_JOINING_GROUP_MANICHAEAN_DHAMEDH }, { (int)(size_t)&((struct joining_group_stringpool_t *)0)->joining_group_stringpool_str237, UC_JOINING_GROUP_MANICHAEAN_HUNDRED }, { -1, 0 }, { (int)(size_t)&((struct joining_group_stringpool_t *)0)->joining_group_stringpool_str239, UC_JOINING_GROUP_ROHINGYA_YEH },
  { -1, 0 }, { -1, 0 }, { -1, 0 }, { (int)(size_t)&((struct joining_group_stringpool_t *)0)->joining_group_stringpool_str243, UC_JOINING_GROUP_MANICHAEAN_AYIN }, { -1, 0 }, { (int)(size_t)&((struct joining_group_stringpool_t *)0)->joining_group_stringpool_str245, UC_JOINING_GROUP_MALAYALAM_NYA }, { -1, 0 }, { -1, 0 },
  { -1, 0 }, { (int)(size_t)&((struct joining_group_stringpool_t *)0)->joining_group_stringpool_str249, UC_JOINING_GROUP_MANICHAEAN_FIVE }, { -1, 0 }, { -1, 0 }, { (int)(size_t)&((struct joining_group_stringpool_t *)0)->joining_group_stringpool_str252, UC_JOINING_GROUP_CROWN_SAD }, { (int)(size_t)&((struct joining_group_stringpool_t *)0)->joining_group_stringpool_str253, UC_JOINING_GROUP_CROWN_KAF }, { -1, 0 }, { (int)(size_t)&((struct joining_group_stringpool_t *)0)->joining_group_stringpool_str255, UC_JOINING_GROUP_MANICHAEAN_ZAYIN },
  { -1, 0 }, { -1, 0 }, { -1, 0 }, { -1, 0 }, { -1, 0 }, { -1, 0 }, { (int)(size_t)&((struct joining_group_stringpool_t *)0)->joining_group_stringpool_str262, UC_JOINING_GROUP_MANICHAEAN_TWENTY }, { -1, 0 },
  { (int)(size_t)&((struct joining_group_stringpool_t *)0)->joining_group_stringpool_str264, UC_JOINING_GROUP_DALATH_RISH }, { -1, 0 }, { -1, 0 }, { -1, 0 }, { -1, 0 }, { -1, 0 }, { (int)(size_t)&((struct joining_group_stringpool_t *)0)->joining_group_stringpool_str270, UC_JOINING_GROUP_REVERSED_PE }, { -1, 0 },
  { -1, 0 }, { (int)(size_t)&((struct joining_group_stringpool_t *)0)->joining_group_stringpool_str273, UC_JOINING_GROUP_YEH_WITH_TAIL }, { -1, 0 }, { -1, 0 }, { -1, 0 }, { -1, 0 }, { -1, 0 }, { -1, 0 },
  { -1, 0 }, { (int)(size_t)&((struct joining_group_stringpool_t *)0)->joining_group_stringpool_str281, UC_JOINING_GROUP_KNOTTED_HEH }, { (int)(size_t)&((struct joining_group_stringpool_t *)0)->joining_group_stringpool_str282, UC_JOINING_GROUP_NONE }, { -1, 0 }, { -1, 0 }, { -1, 0 }, { (int)(size_t)&((struct joining_group_stringpool_t *)0)->joining_group_stringpool_str286, UC_JOINING_GROUP_MALAYALAM_SSA }, { -1, 0 },
  { (int)(size_t)&((struct joining_group_stringpool_t *)0)->joining_group_stringpool_str288, UC_JOINING_GROUP_TEH_MARBUTA_GOAL }, { -1, 0 }, { (int)(size_t)&((struct joining_group_stringpool_t *)0)->joining_group_stringpool_str290, UC_JOINING_GROUP_KNOTTED_HEH }, { -1, 0 }, { -1, 0 }, { -1, 0 }, { -1, 0 }, { -1, 0 },
  { (int)(size_t)&((struct joining_group_stringpool_t *)0)->joining_group_stringpool_str296, UC_JOINING_GROUP_KASHMIRI_YEH }, { -1, 0 }, { (int)(size_t)&((struct joining_group_stringpool_t *)0)->joining_group_stringpool_str298, UC_JOINING_GROUP_REVERSED_PE }, { -1, 0 }, { -1, 0 }, { -1, 0 }, { (int)(size_t)&((struct joining_group_stringpool_t *)0)->joining_group_stringpool_str302, UC_JOINING_GROUP_NONE }, { -1, 0 },
  { -1, 0 }, { -1, 0 }, { -1, 0 }, { -1, 0 }, { -1, 0 }, { -1, 0 }, { -1, 0 }, { -1, 0 },
  { -1, 0 }, { -1, 0 }, { -1, 0 }, { -1, 0 }, { -1, 0 }, { -1, 0 }, { -1, 0 }, { -1, 0 },
  { -1, 0 }, { -1, 0 }, { -1, 0 }, { -1, 0 }, { (int)(size_t)&((struct joining_group_stringpool_t *)0)->joining_group_stringpool_str324, UC_JOINING_GROUP_SYRIAC_WAW }, { -1, 0 }, { -1, 0 }, { -1, 0 },
  { -1, 0 }, { -1, 0 }, { -1, 0 }, { -1, 0 }, { -1, 0 }, { -1, 0 }, { -1, 0 }, { -1, 0 },
  { -1, 0 }, { -1, 0 }, { (int)(size_t)&((struct joining_group_stringpool_t *)0)->joining_group_stringpool_str338, UC_JOINING_GROUP_CROWN_KAF }, { -1, 0 }, { (int)(size_t)&((struct joining_group_stringpool_t *)0)->joining_group_stringpool_str340, UC_JOINING_GROUP_STRAIGHT_WAW }, { -1, 0 }, { -1, 0 }, { -1, 0 },
  { -1, 0 }, { -1, 0 }, { -1, 0 }, { -1, 0 }, { -1, 0 }, { -1, 0 }, { -1, 0 }, { -1, 0 },
  { -1, 0 }, { (int)(size_t)&((struct joining_group_stringpool_t *)0)->joining_group_stringpool_str353, UC_JOINING_GROUP_YEH_WITH_TAIL }, { -1, 0 }, { (int)(size_t)&((struct joining_group_stringpool_t *)0)->joining_group_stringpool_str355, UC_JOINING_GROUP_CROWN_SAD }, { -1, 0 }, { -1, 0 }, { -1, 0 }, { -1, 0 },
  { -1, 0 }, { (int)(size_t)&((struct joining_group_stringpool_t *)0)->joining_group_stringpool_str361, UC_JOINING_GROUP_STRAIGHT_WAW }, { -1, 0 }, { -1, 0 }, { -1, 0 }, { -1, 0 }, { -1, 0 }, { -1, 0 },
  { -1, 0 }, { -1, 0 }, { -1, 0 }, { -1, 0 }, { -1, 0 }, { -1, 0 }, { -1, 0 }, { -1, 0 },
  { -1, 0 }, { (int)(size_t)&((struct joining_group_stringpool_t *)0)->joining_group_stringpool_str377, UC_JOINING_GROUP_SYRIAC_WAW }, { -1, 0 }, { -1, 0 }, { -1, 0 }, { -1, 0 }, { -1, 0 }, { (int)(size_t)&((struct joining_group_stringpool_t *)0)->joining_group_stringpool_str383, UC_JOINING_GROUP_FINAL_SEMKATH },
  { -1, 0 }, { -1, 0 }, { -1, 0 }, { -1, 0 }, { -1, 0 }, { -1, 0 }, { -1, 0 }, { -1, 0 },
  { (int)(size_t)&((struct joining_group_stringpool_t *)0)->joining_group_stringpool_str392, UC_JOINING_GROUP_ROHINGYA_YEH }, { (int)(size_t)&((struct joining_group_stringpool_t *)0)->joining_group_stringpool_str393, UC_JOINING_GROUP_SWASH_KAF }, { -1, 0 }, { -1, 0 }, { -1, 0 }, { -1, 0 }, { -1, 0 }, { -1, 0 },
  { -1, 0 }, { -1, 0 }, { -1, 0 }, { -1, 0 }, { -1, 0 }, { -1, 0 }, { -1, 0 }, { -1, 0 },
  { -1, 0 }, { -1, 0 }, { -1, 0 }, { -1, 0 }, { -1, 0 }, { -1, 0 }, { -1, 0 }, { -1, 0 },
  { -1, 0 }, { -1, 0 }, { -1, 0 }, { -1, 0 }, { -1, 0 }, { -1, 0 }, { -1, 0 }, { -1, 0 },
  { -1, 0 }, { -1, 0 }, { -1, 0 }, { -1, 0 }, { -1, 0 }, { -1, 0 }, { -1, 0 }, { -1, 0 },
  { -1, 0 }, { -1, 0 }, { -1, 0 }, { -1, 0 }, { -1, 0 }, { -1, 0 }, { -1, 0 }, { -1, 0 },
  { -1, 0 }, { -1, 0 }, { -1, 0 }, { -1, 0 }, { -1, 0 }, { -1, 0 }, { -1, 0 }, { -1, 0 },
  { -1, 0 }, { (int)(size_t)&((struct joining_group_stringpool_t *)0)->joining_group_stringpool_str449, UC_JOINING_GROUP_KASHMIRI_YEH }, { -1, 0 }, { -1, 0 }, { -1, 0 }, { -1, 0 }, { -1, 0 }, { -1, 0 },
  { -1, 0 }, { -1, 0 }, { -1, 0 }, { -1, 0 }, { -1, 0 }, { -1, 0 }, { -1, 0 }, { -1, 0 },
  { -1, 0 }, { -1, 0 }, { -1, 0 }, { -1, 0 }, { -1, 0 }, { -1, 0 }, { -1, 0 }, { -1, 0 },
  { -1, 0 }, { -1, 0 }, { -1, 0 }, { -1, 0 }, { -1, 0 }, { -1, 0 }, { (int)(size_t)&((struct joining_group_stringpool_t *)0)->joining_group_stringpool_str478, UC_JOINING_GROUP_SWASH_KAF }, { -1, 0 },
  { -1, 0 }, { -1, 0 }, { -1, 0 }, { -1, 0 }, { -1, 0 }, { -1, 0 }, { -1, 0 }, { -1, 0 },
  { -1, 0 }, { -1, 0 }, { -1, 0 }, { -1, 0 }, { -1, 0 }, { -1, 0 }, { -1, 0 }, { -1, 0 },
  { -1, 0 }, { (int)(size_t)&((struct joining_group_stringpool_t *)0)->joining_group_stringpool_str497, UC_JOINING_GROUP_BURUSHASKI_YEH_BARREE }, { -1, 0 }, { -1, 0 }, { -1, 0 }, { -1, 0 }, { -1, 0 }, { -1, 0 },
  { -1, 0 }, { -1, 0 }, { -1, 0 }, { -1, 0 }, { -1, 0 }, { (int)(size_t)&((struct joining_group_stringpool_t *)0)->joining_group_stringpool_str509, UC_JOINING_GROUP_BURUSHASKI_YEH_BARREE }, { -1, 0 }, { -1, 0 },
  { -1, 0 }, { -1, 0 }, { -1, 0 }, { -1, 0 }, { -1, 0 }, { -1, 0 }, { -1, 0 }, { -1, 0 },
  { -1, 0 }, { -1, 0 }, { (int)(size_t)&((struct joining_group_stringpool_t *)0)->joining_group_stringpool_str522, UC_JOINING_GROUP_FINAL_SEMKATH }
};

c_fn static const struct named_joining_group * uc_joining_group_lookup(const char * str, size_t len) {
  if (len <= 24 && len >= 1) {
    unsigned int key = joining_group_hash(str, len);
    if (key <= 522) {
      int o = joining_group_names[key].name;
      if (o >= 0) {
        const char * s = o + ((const char *)&joining_group_stringpool_contents);
        if ((((unsigned char)*str ^ (unsigned char)*s) & ~32) == 0 && !gperf_case_strcmp(str, s))
          return &joining_group_names[key];
      }
    }
  }
  return (struct named_joining_group *)0;
}

c_fn int uc_joining_group_byname(const char * joining_group_name) {
  size_t len = strlen(joining_group_name);
  if (len <= 24) {
    char buf[25];
    {
      const char * p = joining_group_name;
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
    const struct named_joining_group * found = uc_joining_group_lookup(buf, len);
    if (found != ((void *)0))
      return found->joining_group;
  }
  return -1;
}

c_tu_end sourceTU

end Libunistring.LibUnictype.JoininggroupByname
