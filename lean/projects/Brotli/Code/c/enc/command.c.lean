import C99.DSL

/-! Encoder insertion and copy code ranges. See `patches/BROTLI-LICENSE`. -/
namespace Brotli.Command
open C99

c_tu_begin commandTU "c/enc/command.c"
c_pp "#if !defined(_WIN32) && !defined(__CYGWIN__)"
c_pp "#pragma GCC visibility push(hidden)"
c_pp "#endif"
c_global const unsigned int kBrotliInsBase[24] = {
    0,  1,  2,  3,  4,   5,   6,   8,   10,   14,   18,   26,
    34, 50, 66, 98, 130, 194, 322, 578, 1090, 2114, 6210, 22594};
c_global const unsigned int kBrotliInsExtra[24] = {
    0, 0, 0, 0, 0, 0, 1, 1, 2, 2, 3, 3, 4, 4, 5, 5, 6, 7, 8, 9, 10, 12, 14, 24};
c_global const unsigned int kBrotliCopyBase[24] = {
    2,  3,  4,  5,  6,  7,   8,   9,   10,  12,  14,   18,
    22, 30, 38, 54, 70, 102, 134, 198, 326, 582, 1094, 2118};
c_global const unsigned int kBrotliCopyExtra[24] = {
    0, 0, 0, 0, 0, 0, 0, 0, 1, 1, 2, 2, 3, 3, 4, 4, 5, 5, 6, 7, 8, 9, 10, 24};
c_pp "#if !defined(_WIN32) && !defined(__CYGWIN__)"
c_pp "#pragma GCC visibility pop"
c_pp "#endif"
c_tu_end commandTU

end Brotli.Command
