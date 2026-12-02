import C99.DSL

set_option maxRecDepth 2000000
set_option maxHeartbeats 0

namespace Brotli.Huffman

open C99

c_link_alias C2L_HIDDEN := hidden

c_tu_begin sourceTU "c/dec/huffman.c"
c_pp "#undef C99_HIDDEN"
c_pp "#define C99_HIDDEN __attribute__((visibility(\"hidden\")))"


c_typedef unsigned long size_t;

c_pp "extern void * memcpy(void *restrict, const void *restrict, size_t) __attribute__((nothrow, nonnull(1, 2)));"
c_proto extern void * memcpy(void * __dest, const void * __src, size_t __n);

c_typedef unsigned char __uint8_t;

c_typedef unsigned short __uint16_t;

c_typedef unsigned int __uint32_t;

c_typedef unsigned long __uint64_t;

c_typedef __uint8_t uint8_t;

c_typedef __uint16_t uint16_t;

c_typedef __uint32_t uint32_t;

c_typedef __uint64_t uint64_t;

c_pp "static inline uint16_t BrotliUnalignedRead16(const void *) __attribute__((always_inline));"
c_fn static inline uint16_t BrotliUnalignedRead16(const void * p) {
  uint16_t t;
  memcpy(&t, p, (sizeof(t)));
  return t;
}

c_pp "static inline uint32_t BrotliUnalignedRead32(const void *) __attribute__((always_inline));"
c_fn static inline uint32_t BrotliUnalignedRead32(const void * p) {
  uint32_t t;
  memcpy(&t, p, (sizeof(t)));
  return t;
}

c_pp "static inline uint64_t BrotliUnalignedRead64(const void *) __attribute__((always_inline));"
c_fn static inline uint64_t BrotliUnalignedRead64(const void * p) {
  uint64_t t;
  memcpy(&t, p, (sizeof(t)));
  return t;
}

c_pp "static inline size_t BrotliUnalignedReadSizeT(const void *) __attribute__((always_inline));"
c_fn static inline size_t BrotliUnalignedReadSizeT(const void * p) {
  size_t t;
  memcpy(&t, p, (sizeof(t)));
  return t;
}

c_pp "static inline void BrotliUnalignedWrite64(void *, uint64_t) __attribute__((always_inline));"
c_fn static inline void BrotliUnalignedWrite64(void * p, uint64_t v) {
  memcpy(p, &v, (sizeof(v)));
}

c_pp "static inline void * BROTLI_UNALIGNED_LOAD_PTR(const void *) __attribute__((always_inline));"
c_fn static inline void * BROTLI_UNALIGNED_LOAD_PTR(const void * p) {
  void * v;
  memcpy(&v, p, (sizeof(void *)));
  return v;
}

c_pp "static inline void BROTLI_UNALIGNED_STORE_PTR(void *, const void *) __attribute__((always_inline));"
c_fn static inline void BROTLI_UNALIGNED_STORE_PTR(void * p, const void * v) {
  memcpy(p, &v, (sizeof(void *)));
}

c_pp "static inline void BrotliRBit(void) __attribute__((always_inline));"
c_fn static inline void BrotliRBit(void) {
}

c_pp "static inline double brotli_min_double(double, double) __attribute__((always_inline));"
c_fn static inline double brotli_min_double(double a, double b) {
  return a < b ? a : b;
}

c_pp "static inline double brotli_max_double(double, double) __attribute__((always_inline));"
c_fn static inline double brotli_max_double(double a, double b) {
  return a > b ? a : b;
}

c_pp "static inline float brotli_min_float(float, float) __attribute__((always_inline));"
c_fn static inline float brotli_min_float(float a, float b) {
  return a < b ? a : b;
}

c_pp "static inline float brotli_max_float(float, float) __attribute__((always_inline));"
c_fn static inline float brotli_max_float(float a, float b) {
  return a > b ? a : b;
}

c_pp "static inline int brotli_min_int(int, int) __attribute__((always_inline));"
c_fn static inline int brotli_min_int(int a, int b) {
  return a < b ? a : b;
}

c_pp "static inline int brotli_max_int(int, int) __attribute__((always_inline));"
c_fn static inline int brotli_max_int(int a, int b) {
  return a > b ? a : b;
}

c_pp "static inline size_t brotli_min_size_t(size_t, size_t) __attribute__((always_inline));"
c_fn static inline size_t brotli_min_size_t(size_t a, size_t b) {
  return a < b ? a : b;
}

c_pp "static inline size_t brotli_max_size_t(size_t, size_t) __attribute__((always_inline));"
c_fn static inline size_t brotli_max_size_t(size_t a, size_t b) {
  return a > b ? a : b;
}

c_pp "static inline uint32_t brotli_min_uint32_t(uint32_t, uint32_t) __attribute__((always_inline));"
c_fn static inline uint32_t brotli_min_uint32_t(uint32_t a, uint32_t b) {
  return a < b ? a : b;
}

c_pp "static inline uint32_t brotli_max_uint32_t(uint32_t, uint32_t) __attribute__((always_inline));"
c_fn static inline uint32_t brotli_max_uint32_t(uint32_t a, uint32_t b) {
  return a > b ? a : b;
}

c_pp "static inline uint8_t brotli_min_uint8_t(uint8_t, uint8_t) __attribute__((always_inline));"
c_fn static inline uint8_t brotli_min_uint8_t(uint8_t a, uint8_t b) {
  return a < b ? a : b;
}

c_pp "static inline uint8_t brotli_max_uint8_t(uint8_t, uint8_t) __attribute__((always_inline));"
c_fn static inline uint8_t brotli_max_uint8_t(uint8_t a, uint8_t b) {
  return a > b ? a : b;
}

c_pp "static inline int brotli_safe_add_int(int, int, int *) __attribute__((always_inline));"
c_fn static inline int brotli_safe_add_int(int a, int b, int * result) {
  if (b > 0 && a > 2147483647 - b)
    return 0;
  if (b < 0 && a < (-2147483647 - 1) - b)
    return 0;
  *result = a + b;
  return 1;
}

c_proto void * BrotliDefaultAllocFunc(void * opaque, size_t size);

c_proto void BrotliDefaultFreeFunc(void * opaque, void * address);

c_pp "static inline uint16_t BrotliRotateRight16(const uint16_t, size_t) __attribute__((always_inline));"
c_fn static inline uint16_t BrotliRotateRight16(const uint16_t value, size_t count) {
  count &= 15;
  return (value >> count) | (uint16_t)(value << ((0U - count) & 15));
}

c_pp "static inline uint32_t BrotliRotateRight32(const uint32_t, size_t) __attribute__((always_inline));"
c_fn static inline uint32_t BrotliRotateRight32(const uint32_t value, size_t count) {
  count &= 31;
  return (value >> count) | (uint32_t)(value << ((0U - count) & 31));
}

c_pp "static inline uint64_t BrotliRotateRight64(const uint64_t, size_t) __attribute__((always_inline));"
c_fn static inline uint64_t BrotliRotateRight64(const uint64_t value, size_t count) {
  count &= 63;
  return (value >> count) | (uint64_t)(value << ((0U - count) & 63));
}

c_pp "static inline void BrotliSuppressUnusedFunctions(void) __attribute__((always_inline));"
c_pp "__attribute__((unused))"
c_fn static inline void BrotliSuppressUnusedFunctions(void) {
  (void)(&BrotliSuppressUnusedFunctions);
  (void)(&BrotliUnalignedRead16);
  (void)(&BrotliUnalignedRead32);
  (void)(&BrotliUnalignedRead64);
  (void)(&BrotliUnalignedReadSizeT);
  (void)(&BrotliUnalignedWrite64);
  (void)(&BrotliUnalignedRead16);
  (void)(&BrotliUnalignedRead32);
  (void)(&BrotliUnalignedRead64);
  (void)(&BrotliUnalignedWrite64);
  (void)(&BROTLI_UNALIGNED_LOAD_PTR);
  (void)(&BROTLI_UNALIGNED_STORE_PTR);
  (void)(&BrotliRBit);
  (void)(&brotli_min_double);
  (void)(&brotli_max_double);
  (void)(&brotli_min_float);
  (void)(&brotli_max_float);
  (void)(&brotli_min_int);
  (void)(&brotli_max_int);
  (void)(&brotli_min_size_t);
  (void)(&brotli_max_size_t);
  (void)(&brotli_min_uint32_t);
  (void)(&brotli_max_uint32_t);
  (void)(&brotli_min_uint8_t);
  (void)(&brotli_max_uint8_t);
  (void)(&brotli_safe_add_int);
  (void)(&BrotliDefaultAllocFunc);
  (void)(&BrotliDefaultFreeFunc);
  (void)(&BrotliRotateRight16);
  (void)(&BrotliRotateRight32);
  (void)(&BrotliRotateRight64);
}

c_typedef struct {
  uint8_t bits;
  uint16_t value;
} HuffmanCode;

c_pp "static inline HuffmanCode ConstructHuffmanCode(const uint8_t, const uint16_t) __attribute__((always_inline));"
c_fn static inline HuffmanCode ConstructHuffmanCode(const uint8_t bits, const uint16_t value) {
  HuffmanCode h;
  h.bits = bits;
  h.value = value;
  return h;
}

c_proto void C2L_HIDDEN BrotliBuildCodeLengthsHuffmanTable(HuffmanCode * root_table, const uint8_t *const code_lengths, uint16_t * count);

c_proto uint32_t C2L_HIDDEN BrotliBuildHuffmanTable(HuffmanCode * root_table, int root_bits, const uint16_t *const symbol_lists, uint16_t * count);

c_proto uint32_t C2L_HIDDEN BrotliBuildSimpleHuffmanTable(HuffmanCode * table, int root_bits, uint16_t * symbols, uint32_t num_symbols);

c_struct BrotliDistanceCodeLimit {
  uint32_t max_alphabet_size;
  uint32_t max_distance;
};

c_typedef struct BrotliDistanceCodeLimit BrotliDistanceCodeLimit;

c_pp "static inline BrotliDistanceCodeLimit BrotliCalculateDistanceCodeLimit(uint32_t, uint32_t, uint32_t) __attribute__((always_inline));"
c_pp "__attribute__((unused))"
c_fn static inline BrotliDistanceCodeLimit BrotliCalculateDistanceCodeLimit(uint32_t max_distance, uint32_t npostfix, uint32_t ndirect) {
  BrotliDistanceCodeLimit result;
  (void)(&BrotliCalculateDistanceCodeLimit);
  if (max_distance <= ndirect) {
    result.max_alphabet_size = max_distance + 16;
    result.max_distance = max_distance;
    return result;
  } else {
    uint32_t forbidden_distance = max_distance + 1;
    uint32_t offset = forbidden_distance - ndirect - 1;
    uint32_t ndistbits = 0;
    uint32_t tmp;
    uint32_t half;
    uint32_t group;
    uint32_t postfix = (1U << npostfix) - 1;
    uint32_t extra;
    uint32_t start;
    offset = (offset >> npostfix) + 4;
    tmp = offset / 2;
    while (tmp != 0) {
      ndistbits++;
      tmp = tmp >> 1;
    }
    ndistbits.-;
    half = (offset >> ndistbits) & 1;
    group = ((ndistbits - 1) << 1) | half;
    if (group == 0) {
      result.max_alphabet_size = ndirect + 16;
      result.max_distance = ndirect;
      return result;
    }
    group.-;
    ndistbits = (group >> 1) + 1;
    extra = (1U << ndistbits) - 1;
    start = (1U << (ndistbits + 1)) - 4;
    start += (group & 1) << ndistbits;
    result.max_alphabet_size = ((group << npostfix) | postfix) + ndirect + 16 + 1;
    result.max_distance = ((start + extra) << npostfix) + postfix + ndirect + 1;
    return result;
  }
}

c_global static uint8_t kReverseBits[256] = {
  0, 128, 64, 192, 32, 160, 96, 224,
  16, 144, 80, 208, 48, 176, 112, 240,
  8, 136, 72, 200, 40, 168, 104, 232,
  24, 152, 88, 216, 56, 184, 120, 248,
  4, 132, 68, 196, 36, 164, 100, 228,
  20, 148, 84, 212, 52, 180, 116, 244,
  12, 140, 76, 204, 44, 172, 108, 236,
  28, 156, 92, 220, 60, 188, 124, 252,
  2, 130, 66, 194, 34, 162, 98, 226,
  18, 146, 82, 210, 50, 178, 114, 242,
  10, 138, 74, 202, 42, 170, 106, 234,
  26, 154, 90, 218, 58, 186, 122, 250,
  6, 134, 70, 198, 38, 166, 102, 230,
  22, 150, 86, 214, 54, 182, 118, 246,
  14, 142, 78, 206, 46, 174, 110, 238,
  30, 158, 94, 222, 62, 190, 126, 254,
  1, 129, 65, 193, 33, 161, 97, 225,
  17, 145, 81, 209, 49, 177, 113, 241,
  9, 137, 73, 201, 41, 169, 105, 233,
  25, 153, 89, 217, 57, 185, 121, 249,
  5, 133, 69, 197, 37, 165, 101, 229,
  21, 149, 85, 213, 53, 181, 117, 245,
  13, 141, 77, 205, 45, 173, 109, 237,
  29, 157, 93, 221, 61, 189, 125, 253,
  3, 131, 67, 195, 35, 163, 99, 227,
  19, 147, 83, 211, 51, 179, 115, 243,
  11, 139, 75, 203, 43, 171, 107, 235,
  27, 155, 91, 219, 59, 187, 123, 251,
  7, 135, 71, 199, 39, 167, 103, 231,
  23, 151, 87, 215, 55, 183, 119, 247,
  15, 143, 79, 207, 47, 175, 111, 239,
  31, 159, 95, 223, 63, 191, 127, 255
};

c_pp "static inline uint64_t BrotliReverseBits(uint64_t) __attribute__((always_inline));"
c_fn static inline uint64_t BrotliReverseBits(uint64_t num) {
  return kReverseBits[num];
}

c_pp "static inline void ReplicateValue(HuffmanCode *, int, int, HuffmanCode) __attribute__((always_inline));"
c_fn static inline void ReplicateValue(HuffmanCode * table, int step, int end, HuffmanCode code) {
  do {
    end -= step;
    table[end] = code;
  } while (end > 0);
}

c_pp "static inline int NextTableBitSize(const uint16_t *const, int, int) __attribute__((always_inline));"
c_fn static inline int NextTableBitSize(const uint16_t *const count, int len, int root_bits) {
  int left = 1 << (len - root_bits);
  while (len < 15) {
    left -= count[len];
    if (left <= 0)
      break;
    ++len;
    left <<= 1;
  }
  return len - root_bits;
}

c_fn void C2L_HIDDEN BrotliBuildCodeLengthsHuffmanTable(HuffmanCode * table, const uint8_t *const code_lengths, uint16_t * count) {
  HuffmanCode code;
  int symbol;
  uint64_t key;
  uint64_t key_step;
  int step;
  int table_size;
  int sorted[18];
  int offset[6];
  int bits;
  int bits_count;
  ;
  ;
  symbol = -1;
  bits = 1;
  {
    {
      symbol += count[bits];
      offset[bits] = symbol;
      bits++;
    }
    ;
    {
      symbol += count[bits];
      offset[bits] = symbol;
      bits++;
    }
    ;
    {
      symbol += count[bits];
      offset[bits] = symbol;
      bits++;
    }
    ;
    {
      symbol += count[bits];
      offset[bits] = symbol;
      bits++;
    }
    ;
    {
      symbol += count[bits];
      offset[bits] = symbol;
      bits++;
    }
    ;
  }
  ;
  offset[0] = (17 + 1) - 1;
  symbol = (17 + 1);
  do {
    {
      {
        symbol.-;
        sorted[offset[code_lengths[symbol]].-] = symbol;
      }
      ;
      {
        symbol.-;
        sorted[offset[code_lengths[symbol]].-] = symbol;
      }
      ;
      {
        symbol.-;
        sorted[offset[code_lengths[symbol]].-] = symbol;
      }
      ;
      {
        symbol.-;
        sorted[offset[code_lengths[symbol]].-] = symbol;
      }
      ;
      {
        symbol.-;
        sorted[offset[code_lengths[symbol]].-] = symbol;
      }
      ;
      {
        symbol.-;
        sorted[offset[code_lengths[symbol]].-] = symbol;
      }
      ;
    }
    ;
  } while (symbol != 0);
  table_size = 1 << 5;
  if (offset[0] == 0) {
    code = ConstructHuffmanCode(0, (uint16_t)sorted[0]);
    for (key = 0; key < (uint64_t)table_size; ++key) {
      table[key] = code;
    }
    return;
  }
  key = 0;
  key_step = ((uint64_t)1 << (8 - 1 + 0));
  symbol = 0;
  bits = 1;
  step = 2;
  do {
    for (bits_count = count[bits]; bits_count != 0; .-bits_count) {
      code = ConstructHuffmanCode((uint8_t)bits, (uint16_t)sorted[symbol++]);
      ReplicateValue(&table[BrotliReverseBits(key)], step, table_size, code);
      key += key_step;
    }
    step <<= 1;
    key_step >>= 1;
  } while (++bits <= 5);
}

c_fn uint32_t C2L_HIDDEN BrotliBuildHuffmanTable(HuffmanCode * root_table, int root_bits, const uint16_t *const symbol_lists, uint16_t * count) {
  HuffmanCode code;
  HuffmanCode * table;
  int len;
  int symbol;
  uint64_t key;
  uint64_t key_step;
  uint64_t sub_key;
  uint64_t sub_key_step;
  int step;
  int table_bits;
  int table_size;
  int total_size;
  int max_length = -1;
  int bits;
  int bits_count;
  ;
  ;
  while (symbol_lists[max_length] == 65535)
    max_length.-;
  max_length += 15 + 1;
  table = root_table;
  table_bits = root_bits;
  table_size = 1 << table_bits;
  total_size = table_size;
  if (table_bits > max_length) {
    table_bits = max_length;
    table_size = 1 << table_bits;
  }
  key = 0;
  key_step = ((uint64_t)1 << (8 - 1 + 0));
  bits = 1;
  step = 2;
  do {
    symbol = bits - (15 + 1);
    for (bits_count = count[bits]; bits_count != 0; .-bits_count) {
      symbol = symbol_lists[symbol];
      code = ConstructHuffmanCode((uint8_t)bits, (uint16_t)symbol);
      ReplicateValue(&table[BrotliReverseBits(key)], step, table_size, code);
      key += key_step;
    }
    step <<= 1;
    key_step >>= 1;
  } while (++bits <= table_bits);
  while (total_size != table_size) {
    memcpy(&table[table_size], &table[0], (size_t)table_size * (sizeof((table[0]))));
    table_size <<= 1;
  }
  key_step = ((uint64_t)1 << (8 - 1 + 0)) >> (root_bits - 1);
  sub_key = (((uint64_t)1 << (8 - 1 + 0)) << 1);
  sub_key_step = ((uint64_t)1 << (8 - 1 + 0));
  for (len = root_bits + 1, step = 2; len <= max_length; ++len) {
    symbol = len - (15 + 1);
    for (; count[len] != 0; .-count[len]) {
      if (sub_key == (((uint64_t)1 << (8 - 1 + 0)) << 1U)) {
        table += table_size;
        table_bits = NextTableBitSize(count, len, root_bits);
        table_size = 1 << table_bits;
        total_size += table_size;
        sub_key = BrotliReverseBits(key);
        key += key_step;
        root_table[sub_key] = ConstructHuffmanCode((uint8_t)(table_bits + root_bits), (uint16_t)(((size_t)(table - root_table)) - sub_key));
        sub_key = 0;
      }
      symbol = symbol_lists[symbol];
      code = ConstructHuffmanCode((uint8_t)(len - root_bits), (uint16_t)symbol);
      ReplicateValue(&table[BrotliReverseBits(sub_key)], step, table_size, code);
      sub_key += sub_key_step;
    }
    step <<= 1;
    sub_key_step >>= 1;
  }
  return (uint32_t)total_size;
}

c_fn uint32_t C2L_HIDDEN BrotliBuildSimpleHuffmanTable(HuffmanCode * table, int root_bits, uint16_t * val, uint32_t num_symbols) {
  uint32_t table_size = 1;
  const uint32_t goal_size = 1U << root_bits;
  switch (num_symbols) {
  case 0:
    table[0] = ConstructHuffmanCode(0, val[0]);
  break;
  case 1:
    if (val[1] > val[0]) {
      table[0] = ConstructHuffmanCode(1, val[0]);
      table[1] = ConstructHuffmanCode(1, val[1]);
    } else {
      table[0] = ConstructHuffmanCode(1, val[1]);
      table[1] = ConstructHuffmanCode(1, val[0]);
    }
  table_size = 2;
  break;
  case 2:
    table[0] = ConstructHuffmanCode(1, val[0]);
  table[2] = ConstructHuffmanCode(1, val[0]);
  if (val[2] > val[1]) {
    table[1] = ConstructHuffmanCode(2, val[1]);
    table[3] = ConstructHuffmanCode(2, val[2]);
  } else {
    table[1] = ConstructHuffmanCode(2, val[2]);
    table[3] = ConstructHuffmanCode(2, val[1]);
  }
  table_size = 4;
  break;
  case 3:
    {
      int i;
      int k;
      for (i = 0; i < 3; ++i) {
        for (k = i + 1; k < 4; ++k) {
          if (val[k] < val[i]) {
            uint16_t t = val[k];
            val[k] = val[i];
            val[i] = t;
          }
        }
      }
      table[0] = ConstructHuffmanCode(2, val[0]);
      table[2] = ConstructHuffmanCode(2, val[1]);
      table[1] = ConstructHuffmanCode(2, val[2]);
      table[3] = ConstructHuffmanCode(2, val[3]);
      table_size = 4;
      break;
    }
  case 4:
    {
      if (val[3] < val[2]) {
        uint16_t t = val[3];
        val[3] = val[2];
        val[2] = t;
      }
      table[0] = ConstructHuffmanCode(1, val[0]);
      table[1] = ConstructHuffmanCode(2, val[1]);
      table[2] = ConstructHuffmanCode(1, val[0]);
      table[3] = ConstructHuffmanCode(3, val[2]);
      table[4] = ConstructHuffmanCode(1, val[0]);
      table[5] = ConstructHuffmanCode(2, val[1]);
      table[6] = ConstructHuffmanCode(1, val[0]);
      table[7] = ConstructHuffmanCode(3, val[3]);
      table_size = 8;
      break;
    }
  }
  while (table_size != goal_size) {
    memcpy(&table[table_size], &table[0], (size_t)table_size * (sizeof((table[0]))));
    table_size <<= 1;
  }
  return goal_size;
}

c_tu_end sourceTU

end Brotli.Huffman
