import C99.DSL

/- inftree9.c -- generate Huffman trees for efficient decoding
 * Copyright (C) 1995-2026 Mark Adler
 * For conditions of distribution and use, see copyright notice in zlib.h -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

namespace Zlib.Clients.inftree9

open C99

c_tu_begin sourceTU "contrib/infback9/inftree9.c"

c_global extern const char inflate9_copyright[];

c_typedef struct {
  unsigned char op;
  unsigned char bits;
  unsigned short val;
} code;

c_typedef enum { CODES, LENS, DISTS } codetype;

c_proto extern int inflate_table9(codetype type, unsigned short * lens, unsigned int codes, code * * table, unsigned int * bits, unsigned short * work);

c_global const char inflate9_copyright[50] = " inflate9 1.4.0.1 Copyright 1995-2026 Mark Adler ";

c_fn int inflate_table9(codetype type, unsigned short * lens, unsigned int codes, code * * table, unsigned int * bits, unsigned short * work) {
  unsigned int len;
  unsigned int sym;
  unsigned int min;
  unsigned int max;
  unsigned int root;
  unsigned int curr;
  unsigned int drop;
  int left;
  unsigned int used;
  unsigned int huff;
  unsigned int incr;
  unsigned int fill;
  unsigned int low;
  unsigned int mask;
  code this;
  code * next;
  const unsigned short * base;
  const unsigned short * extra;
  unsigned int match;
  unsigned short count[16];
  unsigned short offs[16];
  static const unsigned short lbase[31] = {
    3, 4, 5, 6, 7, 8, 9, 10,
    11, 13, 15, 17, 19, 23, 27, 31,
    35, 43, 51, 59, 67, 83, 99, 115,
    131, 163, 195, 227, 3, 0, 0
  };
  static const unsigned short lext[31] = {
    128, 128, 128, 128, 128, 128, 128, 128,
    129, 129, 129, 129, 130, 130, 130, 130,
    131, 131, 131, 131, 132, 132, 132, 132,
    133, 133, 133, 133, 144, 199, 192
  };
  static const unsigned short dbase[32] = {
    1, 2, 3, 4, 5, 7, 9, 13,
    17, 25, 33, 49, 65, 97, 129, 193,
    257, 385, 513, 769, 1025, 1537, 2049, 3073,
    4097, 6145, 8193, 12289, 16385, 24577, 32769, 49153
  };
  static const unsigned short dext[32] = {
    128, 128, 128, 128, 129, 129, 130, 130,
    131, 131, 132, 132, 133, 133, 134, 134,
    135, 135, 136, 136, 137, 137, 138, 138,
    139, 139, 140, 140, 141, 141, 142, 142
  };
  for (len = 0; len <= 15; len++)
    count[len] = 0;
  for (sym = 0; sym < codes; sym++)
    count[lens[sym]]++;
  root = *bits;
  for (max = 15; max >= 1; max.-)
    if (count[max] != 0)
      break;
  if (root > max)
    root = max;
  if (max == 0)
    return -1;
  for (min = 1; min <= 15; min++)
    if (count[min] != 0)
      break;
  if (root < min)
    root = min;
  left = 1;
  for (len = 1; len <= 15; len++) {
    left <<= 1;
    left -= count[len];
    if (left < 0)
      return -1;
  }
  if (left > 0 && (type == CODES || max != 1))
    return -1;
  offs[1] = 0;
  for (len = 1; len < 15; len++)
    offs[len + 1] = offs[len] + count[len];
  for (sym = 0; sym < codes; sym++)
    if (lens[sym] != 0)
      work[offs[lens[sym]]++] = (unsigned short)sym;
  switch (type) {
  case CODES:
    base = extra = work;
  match = 20;
  break;
  case LENS:
    base = lbase;
  extra = lext;
  match = 257;
  break;
  default:
    base = dbase;
  extra = dext;
  match = 0;
  }
  huff = 0;
  sym = 0;
  len = min;
  next = *table;
  curr = root;
  drop = 0;
  low = (unsigned int)(-1);
  used = 1U << root;
  mask = used - 1;
  if ((type == LENS && used >= 852) || (type == DISTS && used >= 594))
    return 1;
  for (; ; ) {
    this.bits = (unsigned char)(len - drop);
    if ((unsigned int)(work[sym]) + 1 < match) {
      this.op = (unsigned char)0;
      this.val = work[sym];
    } else
      if ((work[sym]) >= match) {
        this.op = (unsigned char)(extra[work[sym] - match]);
        this.val = base[work[sym] - match];
      } else {
        this.op = (unsigned char)(32 + 64);
        this.val = 0;
      }
    incr = 1U << (len - drop);
    fill = 1U << curr;
    do {
      fill -= incr;
      next[(huff >> drop) + fill] = this;
    } while (fill != 0);
    incr = 1U << (len - 1);
    while (huff & incr)
      incr >>= 1;
    if (incr != 0) {
      huff &= incr - 1;
      huff += incr;
    } else
      huff = 0;
    sym++;
    if (.-(count[len]) == 0) {
      if (len == max)
        break;
      len = lens[work[sym]];
    }
    if (len > root && (huff & mask) != low) {
      if (drop == 0)
        drop = root;
      next += 1U << curr;
      curr = len - drop;
      left = (int)(1 << curr);
      while (curr + drop < max) {
        left -= count[curr + drop];
        if (left <= 0)
          break;
        curr++;
        left <<= 1;
      }
      used += 1U << curr;
      if ((type == LENS && used >= 852) || (type == DISTS && used >= 594))
        return 1;
      low = huff & mask;
      (*table)[low].op = (unsigned char)curr;
      (*table)[low].bits = (unsigned char)root;
      (*table)[low].val = (unsigned short)(next - *table);
    }
  }
  this.op = (unsigned char)64;
  this.bits = (unsigned char)(len - drop);
  this.val = (unsigned short)0;
  while (huff != 0) {
    if (drop != 0 && (huff & mask) != low) {
      drop = 0;
      len = root;
      next = *table;
      curr = root;
      this.bits = (unsigned char)len;
    }
    next[huff >> drop] = this;
    incr = 1U << (len - 1);
    while (huff & incr)
      incr >>= 1;
    if (incr != 0) {
      huff &= incr - 1;
      huff += incr;
    } else
      huff = 0;
  }
  *table += used;
  *bits = root;
  return 0;
}

c_tu_end sourceTU

end Zlib.Clients.inftree9
