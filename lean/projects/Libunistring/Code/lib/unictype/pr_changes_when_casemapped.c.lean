import C99.DSL

set_option maxRecDepth 2000000
set_option maxHeartbeats 0

namespace Libunistring.LibUnictype.PrChangesWhenCasemapped

open C99

c_tu_begin sourceTU "lib/unictype/pr_changes_when_casemapped.c"

c_typedef unsigned int __uint32_t;

c_typedef __uint32_t uint32_t;

c_typedef uint32_t ucs4_t;

c_typedef struct {
  _Bool (*test_fn)(ucs4_t);
} uc_property_t;

c_global extern const uc_property_t UC_PROPERTY_CHANGES_WHEN_CASEMAPPED;

c_pp "extern _Bool uc_is_property_changes_when_casemapped(ucs4_t) __attribute__((const));"
c_proto extern _Bool uc_is_property_changes_when_casemapped(ucs4_t uc);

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

c_struct c2lean_anon_1 {
  int header[1];
  int level1[2];
  short level2[256];
  unsigned int level3[320];
};

c_global static const struct c2lean_anon_1 u_property_changes_when_casemapped = { { 2 }, { 3 * (sizeof(int)) / (sizeof(short)) + 0, 3 * (sizeof(int)) / (sizeof(short)) + 128 }, {
    3 + 256 * (sizeof(short)) / (sizeof(int)) + 0, 3 + 256 * (sizeof(short)) / (sizeof(int)) + 16, 3 + 256 * (sizeof(short)) / (sizeof(int)) + 32, -1, -1, -1, -1, -1,
    3 + 256 * (sizeof(short)) / (sizeof(int)) + 48, 3 + 256 * (sizeof(short)) / (sizeof(int)) + 64, -1, -1, -1, -1, 3 + 256 * (sizeof(short)) / (sizeof(int)) + 80, 3 + 256 * (sizeof(short)) / (sizeof(int)) + 96,
    3 + 256 * (sizeof(short)) / (sizeof(int)) + 112, -1, 3 + 256 * (sizeof(short)) / (sizeof(int)) + 128, -1, -1, -1, 3 + 256 * (sizeof(short)) / (sizeof(int)) + 144, -1,
    -1, -1, -1, -1, -1, -1, -1, -1,
    -1, -1, -1, -1, -1, -1, -1, -1,
    -1, -1, -1, -1, -1, -1, -1, -1,
    -1, -1, -1, -1, -1, -1, -1, -1,
    -1, -1, -1, -1, -1, -1, -1, -1,
    -1, -1, -1, -1, -1, -1, -1, -1,
    -1, -1, -1, -1, -1, -1, -1, -1,
    -1, -1, -1, 3 + 256 * (sizeof(short)) / (sizeof(int)) + 160, -1, 3 + 256 * (sizeof(short)) / (sizeof(int)) + 176, -1, -1,
    -1, -1, -1, -1, -1, -1, -1, -1,
    -1, -1, -1, -1, -1, -1, -1, -1,
    -1, -1, -1, -1, -1, -1, -1, -1,
    -1, -1, -1, -1, -1, -1, -1, -1,
    -1, -1, -1, -1, -1, 3 + 256 * (sizeof(short)) / (sizeof(int)) + 192, -1, 3 + 256 * (sizeof(short)) / (sizeof(int)) + 208,
    -1, -1, 3 + 256 * (sizeof(short)) / (sizeof(int)) + 224, -1, -1, -1, 3 + 256 * (sizeof(short)) / (sizeof(int)) + 240, -1,
    -1, -1, -1, -1, 3 + 256 * (sizeof(short)) / (sizeof(int)) + 256, -1, -1, -1,
    -1, -1, -1, -1, -1, -1, -1, -1,
    -1, -1, -1, -1, -1, -1, -1, -1,
    -1, -1, -1, -1, -1, -1, -1, -1,
    -1, -1, -1, -1, -1, -1, -1, -1,
    -1, -1, -1, -1, -1, -1, -1, 3 + 256 * (sizeof(short)) / (sizeof(int)) + 272,
    -1, -1, -1, -1, -1, -1, -1, -1,
    -1, -1, -1, -1, -1, -1, -1, -1,
    -1, -1, -1, -1, -1, -1, -1, -1,
    -1, -1, -1, -1, -1, -1, -1, -1,
    -1, -1, -1, -1, -1, -1, -1, -1,
    -1, -1, -1, -1, -1, -1, -1, -1,
    -1, -1, -1, -1, -1, -1, -1, 3 + 256 * (sizeof(short)) / (sizeof(int)) + 288,
    -1, -1, -1, -1, 3 + 256 * (sizeof(short)) / (sizeof(int)) + 304, -1, -1, -1,
    -1, -1, -1, -1, -1, -1, -1, -1
  }, {
    0U, 0U, 134217726U, 134217726U, 0U, 2097152U, 4286578687U, 4286578687U,
    4294967295U, 4278190079U, 4294967295U, 4294967295U, 4294959103U, 3019895807U, 4294967280U, 4294967295U,
    4294967295U, 4228907005U, 450887679U, 816226171U, 1610882957U, 0U, 0U, 0U,
    0U, 0U, 32U, 3100573696U, 4294956864U, 4294967291U, 4293132287U, 4022337535U,
    4294967295U, 4294967295U, 4294967295U, 4294967295U, 4294966275U, 4294967295U, 4294967295U, 4294967295U,
    4294967295U, 4294901759U, 8388607U, 4294967294U, 255U, 0U, 0U, 0U,
    0U, 0U, 0U, 0U, 0U, 4294967295U, 4294910143U, 3892314111U,
    0U, 0U, 0U, 0U, 0U, 0U, 0U, 0U,
    0U, 0U, 0U, 0U, 0U, 0U, 0U, 0U,
    0U, 0U, 0U, 0U, 0U, 4294967295U, 4294967295U, 1061158911U,
    0U, 0U, 0U, 0U, 4294903807U, 3892314111U, 0U, 0U,
    0U, 0U, 0U, 570425344U, 16384U, 0U, 0U, 0U,
    4294967295U, 4294967295U, 4294967295U, 4294967295U, 1342177279U, 4294967295U, 4294967295U, 4294967295U,
    1061158911U, 4294967295U, 2868854591U, 1073741823U, 4294967295U, 1608515583U, 265232348U, 534519807U,
    0U, 0U, 0U, 0U, 0U, 0U, 0U, 0U,
    0U, 265280U, 16384U, 4294967295U, 24U, 0U, 0U, 0U,
    0U, 0U, 0U, 0U, 0U, 4290772992U, 4294967295U, 1023U,
    0U, 0U, 0U, 0U, 0U, 0U, 0U, 0U,
    4294967295U, 4294967295U, 4294967295U, 3228434431U, 4294967295U, 4294967295U, 4294967295U, 817167U,
    4294967295U, 8383U, 0U, 0U, 0U, 0U, 0U, 0U,
    0U, 0U, 4294967295U, 16383U, 268435455U, 0U, 0U, 0U,
    0U, 4294770684U, 4294967295U, 4261478399U, 4292819199U, 4294934527U, 1073741823U, 6291460U,
    0U, 0U, 0U, 0U, 0U, 0U, 0U, 0U,
    0U, 0U, 530432U, 4294914048U, 4294967295U, 4294967295U, 0U, 0U,
    0U, 0U, 0U, 0U, 0U, 0U, 0U, 0U,
    16253055U, 0U, 0U, 0U, 0U, 0U, 0U, 0U,
    0U, 0U, 0U, 0U, 0U, 0U, 0U, 0U,
    0U, 134217726U, 134217726U, 0U, 0U, 0U, 0U, 0U,
    4294967295U, 4294967295U, 65535U, 0U, 0U, 4294901760U, 4279238655U, 268435455U,
    0U, 0U, 0U, 4160684032U, 4290246655U, 469499899U, 0U, 0U,
    0U, 0U, 0U, 0U, 4294967295U, 524287U, 4294967295U, 524287U,
    0U, 0U, 4294901760U, 4294901823U, 63U, 0U, 0U, 0U,
    0U, 0U, 0U, 0U, 0U, 4294967295U, 4294967295U, 0U,
    0U, 0U, 0U, 0U, 0U, 0U, 0U, 0U,
    0U, 0U, 4294967295U, 4294967295U, 0U, 4194303999U, 1048575U, 0U,
    0U, 0U, 0U, 0U, 0U, 0U, 0U, 0U,
    0U, 0U, 0U, 0U, 0U, 0U, 0U, 0U,
    0U, 0U, 421635U, 4294770432U, 2097152U, 0U, 0U, 0U,
    0U, 0U, 0U, 0U, 0U, 0U, 0U, 0U,
    4294967295U, 4294967295U, 15U, 0U, 0U, 0U, 0U, 0U
  } };

c_fn _Bool uc_is_property_changes_when_casemapped(ucs4_t uc) {
  return bitmap_lookup(&u_property_changes_when_casemapped, uc);
}

c_global const uc_property_t UC_PROPERTY_CHANGES_WHEN_CASEMAPPED = { &uc_is_property_changes_when_casemapped };

c_tu_end sourceTU

end Libunistring.LibUnictype.PrChangesWhenCasemapped
