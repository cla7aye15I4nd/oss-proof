import C99.DSL

set_option maxRecDepth 2000000
set_option maxHeartbeats 0

namespace Libunistring.LibUninorm.CanonicalDecomposition

open C99

c_tu_begin sourceTU "lib/uninorm/canonical-decomposition.c"

c_typedef unsigned int __uint32_t;

c_typedef __uint32_t uint32_t;

c_typedef uint32_t ucs4_t;

c_enum {
  UC_DECOMP_CANONICAL,
  UC_DECOMP_FONT,
  UC_DECOMP_NOBREAK,
  UC_DECOMP_INITIAL,
  UC_DECOMP_MEDIAL,
  UC_DECOMP_FINAL,
  UC_DECOMP_ISOLATED,
  UC_DECOMP_CIRCLE,
  UC_DECOMP_SUPER,
  UC_DECOMP_SUB,
  UC_DECOMP_VERTICAL,
  UC_DECOMP_WIDE,
  UC_DECOMP_NARROW,
  UC_DECOMP_SMALL,
  UC_DECOMP_SQUARE,
  UC_DECOMP_FRACTION,
  UC_DECOMP_COMPAT
};

c_proto extern int uc_canonical_decomposition(ucs4_t uc, ucs4_t * decomposition);

c_pp "extern void abort(void) __attribute__((nothrow, cold, noreturn));"
c_proto extern void abort(void);

c_global extern const unsigned char libunistring_gl_uninorm_decomp_chars_table[];

c_typedef struct {
  int level1[191];
  int level2[1024];
  unsigned short level3[9536];
} decomp_index_table_t;

c_global extern const decomp_index_table_t libunistring_gl_uninorm_decomp_index_table;

c_fn static inline unsigned short decomp_index(ucs4_t uc) {
  unsigned int index1 = uc >> 10;
  if (index1 < 191) {
    int lookup1 = libunistring_gl_uninorm_decomp_index_table.level1[index1];
    if (lookup1 >= 0) {
      unsigned int index2 = (uc >> 5) & 31;
      int lookup2 = libunistring_gl_uninorm_decomp_index_table.level2[lookup1 + index2];
      if (lookup2 >= 0) {
        unsigned int index3 = uc & 31;
        return libunistring_gl_uninorm_decomp_index_table.level3[lookup2 + index3];
      }
    }
  }
  return (unsigned short)(-1);
}

c_fn int uc_canonical_decomposition(ucs4_t uc, ucs4_t * decomposition) {
  if (uc >= 44032 && uc < 55204) {
    uc -= 44032;
    unsigned int t = uc % 28;
    if (t == 0) {
      uc = uc / 28;
      unsigned int v = uc % 21;
      unsigned int l = uc / 21;
      decomposition[0] = 4352 + l;
      decomposition[1] = 4449 + v;
      return 2;
    } else {
      decomposition[0] = 44032 + uc - t;
      decomposition[1] = 4519 + t;
      return 2;
    }
  } else
    if (uc < 1114112) {
      unsigned short entry = decomp_index(uc);
      if (entry < 32768) {
        const unsigned char * p = &libunistring_gl_uninorm_decomp_chars_table[3 * entry];
        unsigned int element = (p[0] << 16) | (p[1] << 8) | p[2];
        if (((element >> 18) & 31) != UC_DECOMP_CANONICAL)
          abort();
        unsigned int length = 1;
        for (; ; ) {
          *decomposition = element & 262143;
          if ((element & (1 << 23)) == 0)
            break;
          p += 3;
          element = (p[0] << 16) | (p[1] << 8) | p[2];
          decomposition++;
          length++;
        }
        return length;
      }
    }
  return -1;
}

c_tu_end sourceTU

end Libunistring.LibUninorm.CanonicalDecomposition
