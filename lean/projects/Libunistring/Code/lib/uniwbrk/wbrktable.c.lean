import C99.DSL

set_option maxRecDepth 2000000
set_option maxHeartbeats 0

namespace Libunistring.LibUniwbrk.Wbrktable

open C99

c_tu_begin sourceTU "lib/uniwbrk/wbrktable.c"

c_global extern const int libunistring_uniwbrk_prop_index[23];

c_global extern const unsigned char libunistring_uniwbrk_table[12][12];

c_global const int libunistring_uniwbrk_prop_index[23] = {
  0, 1, 2, 3, 4, 5, 6, 7,
  -1, -1, -1, -1, -1, -1, 8, 9,
  10, -1, -1, -1, -1, -1, 11
};

c_global const unsigned char libunistring_uniwbrk_table[12][12] = {
  {
    1, 1, 1, 1, 1, 1, 1, 1,
    1, 1, 1, 1
  }, {
    1, 0, 1, 1, 1, 1, 1, 0,
    1, 1, 1, 1
  }, {
    1, 1, 0, 1, 1, 1, 0, 0,
    1, 1, 0, 1
  }, {
    1, 1, 1, 1, 1, 1, 1, 1,
    1, 1, 1, 1
  }, {
    1, 1, 1, 1, 1, 1, 1, 1,
    1, 1, 1, 1
  }, {
    1, 1, 1, 1, 1, 1, 1, 1,
    1, 1, 1, 1
  }, {
    1, 1, 0, 1, 1, 1, 0, 0,
    1, 1, 0, 1
  }, {
    1, 0, 0, 1, 1, 1, 0, 0,
    1, 1, 0, 1
  },
  {
    1, 1, 1, 1, 1, 1, 1, 1,
    1, 1, 1, 1
  }, {
    1, 1, 1, 1, 1, 1, 1, 1,
    1, 1, 1, 1
  }, {
    1, 1, 0, 1, 1, 1, 0, 0,
    1, 0, 0, 1
  }, {
    1, 1, 1, 1, 1, 1, 1, 1,
    1, 1, 1, 1
  }
};

c_tu_end sourceTU

end Libunistring.LibUniwbrk.Wbrktable
