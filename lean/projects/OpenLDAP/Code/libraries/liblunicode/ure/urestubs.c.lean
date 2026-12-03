import C99.DSL

set_option maxRecDepth 2000000
set_option maxHeartbeats 0

namespace OpenLDAP.Liblunicode.Urestubs

open C99

c_tu_begin sourceTU "libraries/liblunicode/ure/urestubs.c"

c_typedef unsigned int ac_uint4;

c_typedef unsigned long ucs4_t;

c_proto extern ucs4_t _ure_tolower(ucs4_t c);

c_proto extern int _ure_matches_properties(unsigned long props, ucs4_t c);

c_proto extern int ucisprop(ac_uint4 code, ac_uint4 mask1, ac_uint4 mask2);

c_proto extern ac_uint4 uctoupper(ac_uint4 code);

c_fn ucs4_t _ure_tolower(ucs4_t c) {
  return uctoupper(c);
}

c_struct ucmaskmap {
  unsigned long mask1;
  unsigned long mask2;
};

c_global static struct ucmaskmap masks[32] = {
  { 1, 0 }, { 2, 0 }, { 8, 0 }, { 16 | 32, 0 }, { 64, 0 }, { 128, 0 }, { 256, 0 }, { 512, 0 },
  { 4096, 0 }, { 16384, 0 }, { 32768, 0 }, { 65536, 0 }, { 131072, 0 }, { 262144, 0 }, { 1048576, 0 }, { 2097152, 0 },
  { 524288, 0 }, { 8388608, 0 }, { 16777216, 0 }, { 33554432, 0 }, { 134217728, 0 }, { 268435456, 0 }, { 536870912, 0 }, { 0, 1073741824 },
  { 0, 2147483648U }, { 0, 1 }, { 0, 2 }, { 0, 4 }, { 0, 8 }, { 0, 16 }, { 0, 32 }, { 0, 64 }
};

c_fn int _ure_matches_properties(unsigned long props, ucs4_t c) {
  int i;
  unsigned long mask1 = 0;
  unsigned long mask2 = 0;
  for (i = 0; i < 32; i++) {
    if (props & (1UL << i)) {
      mask1 |= masks[i].mask1;
      mask2 |= masks[i].mask2;
    }
  }
  return ucisprop(c, mask1, mask2);
}

c_tu_end sourceTU

end OpenLDAP.Liblunicode.Urestubs
