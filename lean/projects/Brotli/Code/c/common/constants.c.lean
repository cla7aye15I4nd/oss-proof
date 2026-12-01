import C99.DSL

/-! Prefix-code ranges for block lengths. See `patches/BROTLI-LICENSE`. -/
namespace Brotli.Constants
open C99

c_tu_begin constantsTU "c/common/constants.c"
c_typedef struct {
  unsigned short offset;
  unsigned char nbits;
} BrotliPrefixCodeRange;
c_global const BrotliPrefixCodeRange _kBrotliPrefixCodeRanges[26] = {
{1, 2},     {5, 2},     {9, 2},   {13, 2},    {17, 3},    {25, 3},
    {33, 3},    {41, 3},    {49, 4},  {65, 4},    {81, 4},    {97, 4},
    {113, 5},   {145, 5},   {177, 5}, {209, 5},   {241, 6},   {305, 6},
    {369, 7},   {497, 8},   {753, 9}, {1265, 10}, {2289, 11}, {4337, 12},
    {8433, 13}, {16625, 24}};
c_tu_end constantsTU

end Brotli.Constants
