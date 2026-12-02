import C99.DSL

set_option maxRecDepth 2000000
set_option maxHeartbeats 0

namespace Libunistring.LibUnictype.PrIgnorableControl

open C99

c_tu_begin sourceTU "lib/unictype/pr_ignorable_control.c"

c_typedef unsigned int __uint32_t;

c_typedef __uint32_t uint32_t;

c_typedef uint32_t ucs4_t;

c_typedef struct {
  _Bool (*test_fn)(ucs4_t);
} uc_property_t;

c_global extern const uc_property_t UC_PROPERTY_IGNORABLE_CONTROL;

c_pp "extern _Bool uc_is_property_ignorable_control(ucs4_t) __attribute__((const));"
c_proto extern _Bool uc_is_property_ignorable_control(ucs4_t uc);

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
  int level1[15];
  short level2[384];
  unsigned int level3[176];
};

c_global static const struct c2lean_anon_1 u_property_ignorable_control = { { 15 }, {
    16 * (sizeof(int)) / (sizeof(short)) + 0, 16 * (sizeof(int)) / (sizeof(short)) + 128, -1, -1, -1, -1, -1, -1,
    -1, -1, -1, -1, -1, -1, 16 * (sizeof(int)) / (sizeof(short)) + 256
  }, {
    16 + 384 * (sizeof(short)) / (sizeof(int)) + 0, -1, -1, 16 + 384 * (sizeof(short)) / (sizeof(int)) + 16, 16 + 384 * (sizeof(short)) / (sizeof(int)) + 32, -1, -1, -1,
    -1, -1, -1, -1, 16 + 384 * (sizeof(short)) / (sizeof(int)) + 48, -1, -1, -1,
    16 + 384 * (sizeof(short)) / (sizeof(int)) + 64, -1, -1, -1, -1, -1, -1, -1,
    -1, -1, -1, -1, -1, -1, -1, -1,
    -1, -1, -1, -1, -1, -1, -1, -1,
    -1, -1, -1, -1, -1, -1, -1, -1,
    -1, -1, -1, -1, -1, -1, -1, -1,
    -1, -1, -1, -1, -1, -1, -1, -1,
    -1, -1, -1, -1, -1, -1, -1, -1,
    -1, -1, -1, -1, -1, -1, -1, -1,
    -1, -1, -1, -1, -1, -1, -1, -1,
    -1, -1, -1, -1, -1, -1, -1, -1,
    -1, -1, -1, -1, -1, -1, -1, -1,
    -1, -1, -1, -1, -1, -1, -1, -1,
    -1, -1, -1, -1, -1, -1, -1, -1,
    -1, -1, -1, -1, -1, -1, -1, 16 + 384 * (sizeof(short)) / (sizeof(int)) + 80,
    -1, -1, -1, -1, -1, -1, -1, -1,
    16 + 384 * (sizeof(short)) / (sizeof(int)) + 96, -1, -1, -1, -1, -1, -1, -1,
    -1, -1, -1, -1, -1, -1, -1, -1,
    -1, -1, 16 + 384 * (sizeof(short)) / (sizeof(int)) + 112, -1, -1, -1, -1, -1,
    -1, -1, -1, -1, -1, -1, -1, -1,
    -1, -1, -1, -1, -1, -1, -1, -1,
    -1, -1, -1, -1, -1, -1, -1, -1,
    -1, -1, -1, -1, -1, -1, -1, -1,
    -1, -1, -1, -1, -1, -1, -1, -1,
    -1, -1, -1, -1, -1, -1, -1, -1,
    -1, -1, -1, -1, -1, -1, -1, -1,
    -1, -1, -1, -1, -1, -1, 16 + 384 * (sizeof(short)) / (sizeof(int)) + 128, -1,
    -1, -1, -1, -1, -1, -1, -1, -1,
    16 + 384 * (sizeof(short)) / (sizeof(int)) + 144, -1, -1, -1, -1, -1, -1, -1,
    -1, -1, -1, -1, -1, -1, -1, -1,
    -1, -1, -1, -1, -1, -1, -1, -1,
    16 + 384 * (sizeof(short)) / (sizeof(int)) + 160, -1, -1, -1, -1, -1, -1, -1,
    -1, -1, -1, -1, -1, -1, -1, -1,
    -1, -1, -1, -1, -1, -1, -1, -1,
    -1, -1, -1, -1, -1, -1, -1, -1,
    -1, -1, -1, -1, -1, -1, -1, -1,
    -1, -1, -1, -1, -1, -1, -1, -1,
    -1, -1, -1, -1, -1, -1, -1, -1,
    -1, -1, -1, -1, -1, -1, -1, -1,
    -1, -1, -1, -1, -1, -1, -1, -1,
    -1, -1, -1, -1, -1, -1, -1, -1,
    -1, -1, -1, -1, -1, -1, -1, -1,
    -1, -1, -1, -1, -1, -1, -1, -1,
    -1, -1, -1, -1, -1, -1, -1, -1,
    -1, -1, -1, -1, -1, -1, -1, -1,
    -1, -1, -1, -1, -1, -1, -1, -1,
    -1, -1, -1, -1, -1, -1, -1, -1
  }, {
    268419582U, 0U, 0U, 2147483648U, 4294967263U, 8192U, 0U, 0U,
    0U, 0U, 0U, 0U, 0U, 0U, 0U, 0U,
    268435519U, 0U, 0U, 0U, 0U, 0U, 536870912U, 0U,
    32768U, 0U, 0U, 0U, 0U, 0U, 0U, 0U,
    0U, 0U, 0U, 0U, 196608U, 0U, 0U, 4U,
    0U, 0U, 0U, 0U, 0U, 0U, 0U, 0U,
    16384U, 0U, 0U, 0U, 0U, 0U, 0U, 0U,
    0U, 0U, 0U, 0U, 0U, 0U, 0U, 0U,
    63488U, 31744U, 0U, 65503U, 0U, 0U, 0U, 0U,
    0U, 0U, 0U, 0U, 0U, 0U, 0U, 0U,
    0U, 0U, 0U, 0U, 0U, 0U, 0U, 2147483648U,
    0U, 0U, 0U, 0U, 0U, 0U, 0U, 234881024U,
    0U, 0U, 0U, 0U, 0U, 536870912U, 8192U, 0U,
    0U, 0U, 0U, 0U, 0U, 0U, 0U, 0U,
    0U, 4294901760U, 0U, 0U, 0U, 0U, 0U, 0U,
    0U, 0U, 0U, 0U, 0U, 0U, 0U, 0U,
    0U, 0U, 0U, 0U, 0U, 15U, 0U, 0U,
    0U, 0U, 0U, 0U, 0U, 0U, 0U, 0U,
    0U, 0U, 0U, 0U, 0U, 0U, 0U, 0U,
    0U, 0U, 0U, 133693440U, 0U, 0U, 0U, 0U,
    2U, 4294967295U, 4294967295U, 4294967295U, 0U, 0U, 0U, 0U,
    0U, 0U, 0U, 0U, 0U, 0U, 0U, 0U
  } };

c_fn _Bool uc_is_property_ignorable_control(ucs4_t uc) {
  return bitmap_lookup(&u_property_ignorable_control, uc);
}

c_global const uc_property_t UC_PROPERTY_IGNORABLE_CONTROL = { &uc_is_property_ignorable_control };

c_tu_end sourceTU

end Libunistring.LibUnictype.PrIgnorableControl
