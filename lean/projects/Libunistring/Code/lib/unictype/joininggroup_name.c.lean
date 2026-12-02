import C99.DSL

set_option maxRecDepth 2000000
set_option maxHeartbeats 0

namespace Libunistring.LibUnictype.JoininggroupName

open C99

c_tu_begin sourceTU "lib/unictype/joininggroup_name.c"


c_typedef unsigned long size_t;

c_pp "extern const char * uc_joining_group_name(int) __attribute__((const));"
c_proto extern const char * uc_joining_group_name(int joining_group);

c_struct joining_group_stringpool_t {
  char NONE[17];
  char AIN[4];
  char ALAPH[6];
  char ALEF[5];
  char BEH[4];
  char BETH[5];
  char BURUSHASKI_YEH_BARREE[22];
  char DAL[4];
  char DALATH_RISH[12];
  char E[2];
  char FARSI_YEH[10];
  char FE[3];
  char FEH[4];
  char FINAL_SEMKATH[14];
  char GAF[4];
  char GAMAL[6];
  char HAH[4];
  char HE[3];
  char HEH[4];
  char HEH_GOAL[9];
  char HETH[5];
  char KAF[4];
  char KAPH[5];
  char KHAPH[6];
  char KNOTTED_HEH[12];
  char LAM[4];
  char LAMADH[7];
  char MEEM[5];
  char MIM[4];
  char NOON[5];
  char NUN[4];
  char NYA[4];
  char PE[3];
  char QAF[4];
  char QAPH[5];
  char REH[4];
  char REVERSED_PE[12];
  char SAD[4];
  char SADHE[6];
  char SEEN[5];
  char SEMKATH[8];
  char SHIN[5];
  char SWASH_KAF[10];
  char SYRIAC_WAW[11];
  char TAH[4];
  char TAW[4];
  char TEH_MARBUTA[12];
  char TEH_MARBUTA_GOAL[17];
  char TETH[5];
  char WAW[4];
  char YEH[4];
  char YEH_BARREE[11];
  char YEH_WITH_TAIL[14];
  char YUDH[5];
  char YUDH_HE[8];
  char ZAIN[5];
  char ZHAIN[6];
  char ROHINGYA_YEH[13];
  char STRAIGHT_WAW[13];
  char MANICHAEAN_ALEPH[17];
  char MANICHAEAN_BETH[16];
  char MANICHAEAN_GIMEL[17];
  char MANICHAEAN_DALETH[18];
  char MANICHAEAN_WAW[15];
  char MANICHAEAN_ZAYIN[17];
  char MANICHAEAN_HETH[16];
  char MANICHAEAN_TETH[16];
  char MANICHAEAN_YODH[16];
  char MANICHAEAN_KAPH[16];
  char MANICHAEAN_LAMEDH[18];
  char MANICHAEAN_DHAMEDH[19];
  char MANICHAEAN_THAMEDH[19];
  char MANICHAEAN_MEM[15];
  char MANICHAEAN_NUN[15];
  char MANICHAEAN_SAMEKH[18];
  char MANICHAEAN_AYIN[16];
  char MANICHAEAN_PE[14];
  char MANICHAEAN_SADHE[17];
  char MANICHAEAN_QOPH[16];
  char MANICHAEAN_RESH[16];
  char MANICHAEAN_TAW[15];
  char MANICHAEAN_ONE[15];
  char MANICHAEAN_FIVE[16];
  char MANICHAEAN_TEN[15];
  char MANICHAEAN_TWENTY[18];
  char MANICHAEAN_HUNDRED[19];
  char MALAYALAM_NGA[14];
  char MALAYALAM_JA[13];
  char MALAYALAM_NYA[14];
  char MALAYALAM_TTA[14];
  char MALAYALAM_NNA[14];
  char MALAYALAM_NNNA[15];
  char MALAYALAM_BHA[14];
  char MALAYALAM_RA[13];
  char MALAYALAM_LLA[14];
  char MALAYALAM_LLLA[15];
  char MALAYALAM_SSA[14];
  char HANIFI_ROHINGYA_PA[19];
  char HANIFI_ROHINGYA_KINNA_YA[25];
  char THIN_YEH[9];
  char VERTICAL_TAIL[14];
  char KASHMIRI_YEH[13];
  char THIN_NOON[10];
  char CROWN_BEH[10];
  char CROWN_HAH[10];
  char CROWN_SEEN[11];
  char CROWN_SAD[10];
  char CROWN_TAH[10];
  char CROWN_AIN[10];
  char CROWN_FEH[10];
  char CROWN_KAF[10];
  char CROWN_MEEM[11];
  char CROWN_HEH[10];
};

c_global static const struct joining_group_stringpool_t joining_group_stringpool_contents = {
  "No Joining Group", "Ain", "Alaph", "Alef", "Beh", "Beth", "Burushaski Yeh Barree", "Dal",
  "Dalath Rish", "E", "Farsi Yeh", "Fe", "Feh", "Final Semkath", "Gaf", "Gamal",
  "Hah", "He", "Heh", "Heh Goal", "Heth", "Kaf", "Kaph", "Khaph",
  "Knotted Heh", "Lam", "Lamadh", "Meem", "Mim", "Noon", "Nun", "Nya",
  "Pe", "Qaf", "Qaph", "Reh", "Reversed Pe", "Sad", "Sadhe", "Seen",
  "Semkath", "Shin", "Swash Kaf", "Syriac Waw", "Tah", "Taw", "Teh Marbuta", "Teh Marbuta Goal",
  "Teth", "Waw", "Yeh", "Yeh Barree", "Yeh With Tail", "Yudh", "Yudh He", "Zain",
  "Zhain", "Rohingya Yeh", "Straight Waw", "Manichaean Aleph", "Manichaean Beth", "Manichaean Gimel", "Manichaean Daleth", "Manichaean Waw",
  "Manichaean Zayin", "Manichaean Heth", "Manichaean Teth", "Manichaean Yodh", "Manichaean Kaph", "Manichaean Lamedh", "Manichaean Dhamedh", "Manichaean Thamedh",
  "Manichaean Mem", "Manichaean Nun", "Manichaean Samekh", "Manichaean Ayin", "Manichaean Pe", "Manichaean Sadhe", "Manichaean Qoph", "Manichaean Resh",
  "Manichaean Taw", "Manichaean One", "Manichaean Five", "Manichaean Ten", "Manichaean Twenty", "Manichaean Hundred", "Malayalam Nga", "Malayalam Ja",
  "Malayalam Nya", "Malayalam Tta", "Malayalam Nna", "Malayalam Nnna", "Malayalam Bha", "Malayalam Ra", "Malayalam Lla", "Malayalam Llla",
  "Malayalam Ssa", "Hanifi Rohingya Pa", "Hanifi Rohingya Kinna Ya", "Thin Yeh", "Vertical Tail", "Kashmiri Yeh", "Thin Noon", "Crown Beh",
  "Crown Hah", "Crown Seen", "Crown Sad", "Crown Tah", "Crown Ain", "Crown Feh", "Crown Kaf", "Crown Meem",
  "Crown Heh"
};

c_global static const int joining_group_index[113] = {
  (int)(size_t)&((struct joining_group_stringpool_t *)0)->NONE, (int)(size_t)&((struct joining_group_stringpool_t *)0)->AIN, (int)(size_t)&((struct joining_group_stringpool_t *)0)->ALAPH, (int)(size_t)&((struct joining_group_stringpool_t *)0)->ALEF, (int)(size_t)&((struct joining_group_stringpool_t *)0)->BEH, (int)(size_t)&((struct joining_group_stringpool_t *)0)->BETH, (int)(size_t)&((struct joining_group_stringpool_t *)0)->BURUSHASKI_YEH_BARREE, (int)(size_t)&((struct joining_group_stringpool_t *)0)->DAL,
  (int)(size_t)&((struct joining_group_stringpool_t *)0)->DALATH_RISH, (int)(size_t)&((struct joining_group_stringpool_t *)0)->E, (int)(size_t)&((struct joining_group_stringpool_t *)0)->FARSI_YEH, (int)(size_t)&((struct joining_group_stringpool_t *)0)->FE, (int)(size_t)&((struct joining_group_stringpool_t *)0)->FEH, (int)(size_t)&((struct joining_group_stringpool_t *)0)->FINAL_SEMKATH, (int)(size_t)&((struct joining_group_stringpool_t *)0)->GAF, (int)(size_t)&((struct joining_group_stringpool_t *)0)->GAMAL,
  (int)(size_t)&((struct joining_group_stringpool_t *)0)->HAH, (int)(size_t)&((struct joining_group_stringpool_t *)0)->HE, (int)(size_t)&((struct joining_group_stringpool_t *)0)->HEH, (int)(size_t)&((struct joining_group_stringpool_t *)0)->HEH_GOAL, (int)(size_t)&((struct joining_group_stringpool_t *)0)->HETH, (int)(size_t)&((struct joining_group_stringpool_t *)0)->KAF, (int)(size_t)&((struct joining_group_stringpool_t *)0)->KAPH, (int)(size_t)&((struct joining_group_stringpool_t *)0)->KHAPH,
  (int)(size_t)&((struct joining_group_stringpool_t *)0)->KNOTTED_HEH, (int)(size_t)&((struct joining_group_stringpool_t *)0)->LAM, (int)(size_t)&((struct joining_group_stringpool_t *)0)->LAMADH, (int)(size_t)&((struct joining_group_stringpool_t *)0)->MEEM, (int)(size_t)&((struct joining_group_stringpool_t *)0)->MIM, (int)(size_t)&((struct joining_group_stringpool_t *)0)->NOON, (int)(size_t)&((struct joining_group_stringpool_t *)0)->NUN, (int)(size_t)&((struct joining_group_stringpool_t *)0)->NYA,
  (int)(size_t)&((struct joining_group_stringpool_t *)0)->PE, (int)(size_t)&((struct joining_group_stringpool_t *)0)->QAF, (int)(size_t)&((struct joining_group_stringpool_t *)0)->QAPH, (int)(size_t)&((struct joining_group_stringpool_t *)0)->REH, (int)(size_t)&((struct joining_group_stringpool_t *)0)->REVERSED_PE, (int)(size_t)&((struct joining_group_stringpool_t *)0)->SAD, (int)(size_t)&((struct joining_group_stringpool_t *)0)->SADHE, (int)(size_t)&((struct joining_group_stringpool_t *)0)->SEEN,
  (int)(size_t)&((struct joining_group_stringpool_t *)0)->SEMKATH, (int)(size_t)&((struct joining_group_stringpool_t *)0)->SHIN, (int)(size_t)&((struct joining_group_stringpool_t *)0)->SWASH_KAF, (int)(size_t)&((struct joining_group_stringpool_t *)0)->SYRIAC_WAW, (int)(size_t)&((struct joining_group_stringpool_t *)0)->TAH, (int)(size_t)&((struct joining_group_stringpool_t *)0)->TAW, (int)(size_t)&((struct joining_group_stringpool_t *)0)->TEH_MARBUTA, (int)(size_t)&((struct joining_group_stringpool_t *)0)->TEH_MARBUTA_GOAL,
  (int)(size_t)&((struct joining_group_stringpool_t *)0)->TETH, (int)(size_t)&((struct joining_group_stringpool_t *)0)->WAW, (int)(size_t)&((struct joining_group_stringpool_t *)0)->YEH, (int)(size_t)&((struct joining_group_stringpool_t *)0)->YEH_BARREE, (int)(size_t)&((struct joining_group_stringpool_t *)0)->YEH_WITH_TAIL, (int)(size_t)&((struct joining_group_stringpool_t *)0)->YUDH, (int)(size_t)&((struct joining_group_stringpool_t *)0)->YUDH_HE, (int)(size_t)&((struct joining_group_stringpool_t *)0)->ZAIN,
  (int)(size_t)&((struct joining_group_stringpool_t *)0)->ZHAIN, (int)(size_t)&((struct joining_group_stringpool_t *)0)->ROHINGYA_YEH, (int)(size_t)&((struct joining_group_stringpool_t *)0)->STRAIGHT_WAW, (int)(size_t)&((struct joining_group_stringpool_t *)0)->MANICHAEAN_ALEPH, (int)(size_t)&((struct joining_group_stringpool_t *)0)->MANICHAEAN_BETH, (int)(size_t)&((struct joining_group_stringpool_t *)0)->MANICHAEAN_GIMEL, (int)(size_t)&((struct joining_group_stringpool_t *)0)->MANICHAEAN_DALETH, (int)(size_t)&((struct joining_group_stringpool_t *)0)->MANICHAEAN_WAW,
  (int)(size_t)&((struct joining_group_stringpool_t *)0)->MANICHAEAN_ZAYIN, (int)(size_t)&((struct joining_group_stringpool_t *)0)->MANICHAEAN_HETH, (int)(size_t)&((struct joining_group_stringpool_t *)0)->MANICHAEAN_TETH, (int)(size_t)&((struct joining_group_stringpool_t *)0)->MANICHAEAN_YODH, (int)(size_t)&((struct joining_group_stringpool_t *)0)->MANICHAEAN_KAPH, (int)(size_t)&((struct joining_group_stringpool_t *)0)->MANICHAEAN_LAMEDH, (int)(size_t)&((struct joining_group_stringpool_t *)0)->MANICHAEAN_DHAMEDH, (int)(size_t)&((struct joining_group_stringpool_t *)0)->MANICHAEAN_THAMEDH,
  (int)(size_t)&((struct joining_group_stringpool_t *)0)->MANICHAEAN_MEM, (int)(size_t)&((struct joining_group_stringpool_t *)0)->MANICHAEAN_NUN, (int)(size_t)&((struct joining_group_stringpool_t *)0)->MANICHAEAN_SAMEKH, (int)(size_t)&((struct joining_group_stringpool_t *)0)->MANICHAEAN_AYIN, (int)(size_t)&((struct joining_group_stringpool_t *)0)->MANICHAEAN_PE, (int)(size_t)&((struct joining_group_stringpool_t *)0)->MANICHAEAN_SADHE, (int)(size_t)&((struct joining_group_stringpool_t *)0)->MANICHAEAN_QOPH, (int)(size_t)&((struct joining_group_stringpool_t *)0)->MANICHAEAN_RESH,
  (int)(size_t)&((struct joining_group_stringpool_t *)0)->MANICHAEAN_TAW, (int)(size_t)&((struct joining_group_stringpool_t *)0)->MANICHAEAN_ONE, (int)(size_t)&((struct joining_group_stringpool_t *)0)->MANICHAEAN_FIVE, (int)(size_t)&((struct joining_group_stringpool_t *)0)->MANICHAEAN_TEN, (int)(size_t)&((struct joining_group_stringpool_t *)0)->MANICHAEAN_TWENTY, (int)(size_t)&((struct joining_group_stringpool_t *)0)->MANICHAEAN_HUNDRED, (int)(size_t)&((struct joining_group_stringpool_t *)0)->MALAYALAM_NGA, (int)(size_t)&((struct joining_group_stringpool_t *)0)->MALAYALAM_JA,
  (int)(size_t)&((struct joining_group_stringpool_t *)0)->MALAYALAM_NYA, (int)(size_t)&((struct joining_group_stringpool_t *)0)->MALAYALAM_TTA, (int)(size_t)&((struct joining_group_stringpool_t *)0)->MALAYALAM_NNA, (int)(size_t)&((struct joining_group_stringpool_t *)0)->MALAYALAM_NNNA, (int)(size_t)&((struct joining_group_stringpool_t *)0)->MALAYALAM_BHA, (int)(size_t)&((struct joining_group_stringpool_t *)0)->MALAYALAM_RA, (int)(size_t)&((struct joining_group_stringpool_t *)0)->MALAYALAM_LLA, (int)(size_t)&((struct joining_group_stringpool_t *)0)->MALAYALAM_LLLA,
  (int)(size_t)&((struct joining_group_stringpool_t *)0)->MALAYALAM_SSA, (int)(size_t)&((struct joining_group_stringpool_t *)0)->HANIFI_ROHINGYA_PA, (int)(size_t)&((struct joining_group_stringpool_t *)0)->HANIFI_ROHINGYA_KINNA_YA, (int)(size_t)&((struct joining_group_stringpool_t *)0)->THIN_YEH, (int)(size_t)&((struct joining_group_stringpool_t *)0)->VERTICAL_TAIL, (int)(size_t)&((struct joining_group_stringpool_t *)0)->KASHMIRI_YEH, (int)(size_t)&((struct joining_group_stringpool_t *)0)->THIN_NOON, (int)(size_t)&((struct joining_group_stringpool_t *)0)->CROWN_BEH,
  (int)(size_t)&((struct joining_group_stringpool_t *)0)->CROWN_HAH, (int)(size_t)&((struct joining_group_stringpool_t *)0)->CROWN_SEEN, (int)(size_t)&((struct joining_group_stringpool_t *)0)->CROWN_SAD, (int)(size_t)&((struct joining_group_stringpool_t *)0)->CROWN_TAH, (int)(size_t)&((struct joining_group_stringpool_t *)0)->CROWN_AIN, (int)(size_t)&((struct joining_group_stringpool_t *)0)->CROWN_FEH, (int)(size_t)&((struct joining_group_stringpool_t *)0)->CROWN_KAF, (int)(size_t)&((struct joining_group_stringpool_t *)0)->CROWN_MEEM,
  (int)(size_t)&((struct joining_group_stringpool_t *)0)->CROWN_HEH
};

c_fn const char * uc_joining_group_name(int joining_group) {
  if (joining_group >= 0 && joining_group < (sizeof((joining_group_index))) / (sizeof((joining_group_index[0]))))
    return ((const char *)&joining_group_stringpool_contents) + joining_group_index[joining_group];
  return ((void *)0);
}

c_tu_end sourceTU

end Libunistring.LibUnictype.JoininggroupName
