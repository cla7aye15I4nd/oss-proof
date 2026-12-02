import C99.DSL

set_option maxRecDepth 2000000
set_option maxHeartbeats 0

namespace Libunistring.LibUnictype.CategName

open C99

c_tu_begin sourceTU "lib/unictype/categ_name.c"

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

c_enum {
  UC_CATEGORY_MASK_L = 31,
  UC_CATEGORY_MASK_LC = 7,
  UC_CATEGORY_MASK_Lu = 1,
  UC_CATEGORY_MASK_Ll = 2,
  UC_CATEGORY_MASK_Lt = 4,
  UC_CATEGORY_MASK_Lm = 8,
  UC_CATEGORY_MASK_Lo = 16,
  UC_CATEGORY_MASK_M = 224,
  UC_CATEGORY_MASK_Mn = 32,
  UC_CATEGORY_MASK_Mc = 64,
  UC_CATEGORY_MASK_Me = 128,
  UC_CATEGORY_MASK_N = 1792,
  UC_CATEGORY_MASK_Nd = 256,
  UC_CATEGORY_MASK_Nl = 512,
  UC_CATEGORY_MASK_No = 1024,
  UC_CATEGORY_MASK_P = 260096,
  UC_CATEGORY_MASK_Pc = 2048,
  UC_CATEGORY_MASK_Pd = 4096,
  UC_CATEGORY_MASK_Ps = 8192,
  UC_CATEGORY_MASK_Pe = 16384,
  UC_CATEGORY_MASK_Pi = 32768,
  UC_CATEGORY_MASK_Pf = 65536,
  UC_CATEGORY_MASK_Po = 131072,
  UC_CATEGORY_MASK_S = 3932160,
  UC_CATEGORY_MASK_Sm = 262144,
  UC_CATEGORY_MASK_Sc = 524288,
  UC_CATEGORY_MASK_Sk = 1048576,
  UC_CATEGORY_MASK_So = 2097152,
  UC_CATEGORY_MASK_Z = 29360128,
  UC_CATEGORY_MASK_Zs = 4194304,
  UC_CATEGORY_MASK_Zl = 8388608,
  UC_CATEGORY_MASK_Zp = 16777216,
  UC_CATEGORY_MASK_C = 1040187392,
  UC_CATEGORY_MASK_Cc = 33554432,
  UC_CATEGORY_MASK_Cf = 67108864,
  UC_CATEGORY_MASK_Cs = 134217728,
  UC_CATEGORY_MASK_Co = 268435456,
  UC_CATEGORY_MASK_Cn = 536870912
};

c_pp "extern const char * uc_general_category_name(uc_general_category_t) __attribute__((pure));"
c_proto extern const char * uc_general_category_name(uc_general_category_t category);

c_global static const char u_category_name[30][3] = {
  "Lu", "Ll", "Lt", "Lm", "Lo", "Mn", "Mc", "Me",
  "Nd", "Nl", "No", "Pc", "Pd", "Ps", "Pe", "Pi",
  "Pf", "Po", "Sm", "Sc", "Sk", "So", "Zs", "Zl",
  "Zp", "Cc", "Cf", "Cs", "Co", "Cn"
};

c_fn const char * uc_general_category_name(uc_general_category_t category) {
  uint32_t bitmask = category.bitmask;
  if (bitmask != 0) {
    if ((bitmask & (bitmask - 1)) == 0) {
      int bit;
      uint32_t n = bitmask;
      static const char ord2_tab[64] = {
        -1, 0, 1, 12, 2, 6, -1, 13,
        3, -1, 7, -1, -1, -1, -1, 14,
        10, 4, -1, -1, 8, -1, -1, 25,
        -1, -1, -1, -1, -1, 21, 27, 15,
        31, 11, 5, -1, -1, -1, -1, -1,
        9, -1, -1, 24, -1, -1, 20, 26,
        30, -1, -1, -1, -1, 23, -1, 19,
        29, -1, 22, 18, 28, 17, 16, -1
      };
      n += n << 4;
      n += n << 6;
      n = (n << 16) - n;
      bit = ord2_tab[n >> 26];
      if (bit < (sizeof((u_category_name))) / (sizeof((u_category_name[0]))))
        return u_category_name[bit];
    } else {
      if (bitmask == UC_CATEGORY_MASK_L)
        return "L";
      if (bitmask == UC_CATEGORY_MASK_LC)
        return "LC";
      if (bitmask == UC_CATEGORY_MASK_M)
        return "M";
      if (bitmask == UC_CATEGORY_MASK_N)
        return "N";
      if (bitmask == UC_CATEGORY_MASK_P)
        return "P";
      if (bitmask == UC_CATEGORY_MASK_S)
        return "S";
      if (bitmask == UC_CATEGORY_MASK_Z)
        return "Z";
      if (bitmask == UC_CATEGORY_MASK_C)
        return "C";
    }
  }
  return ((void *)0);
}

c_tu_end sourceTU

end Libunistring.LibUnictype.CategName
