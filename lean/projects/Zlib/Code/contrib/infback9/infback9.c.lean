import C99.DSL

/- infback9.c -- inflate deflate64 data using a call-back interface
 * Copyright (C) 1995-2008 Mark Adler
 * For conditions of distribution and use, see copyright notice in zlib.h -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

namespace Zlib.Clients.infback9

open C99

c_tu_begin sourceTU "contrib/infback9/infback9.c"


c_typedef unsigned long size_t;

c_typedef unsigned char Byte;

c_typedef unsigned int uInt;

c_typedef unsigned long uLong;

c_typedef Byte Bytef;

c_typedef void * voidpf;

c_typedef voidpf (*alloc_func)(voidpf, uInt, uInt);

c_typedef void (*free_func)(voidpf, voidpf);

c_fwd struct internal_state;

c_struct z_stream_s {
  Bytef * next_in;
  uInt avail_in;
  uLong total_in;
  Bytef * next_out;
  uInt avail_out;
  uLong total_out;
  char * msg;
  struct internal_state * state;
  alloc_func zalloc;
  free_func zfree;
  voidpf opaque;
  int data_type;
  uLong adler;
  uLong reserved;
};

c_typedef struct z_stream_s z_stream;

c_typedef unsigned int (*in_func)(void *, unsigned char * *);

c_typedef int (*out_func)(void *, unsigned char *, unsigned int);

c_pp "extern void * memcpy(void *restrict, const void *restrict, size_t) __attribute__((nothrow, nonnull(1, 2)));"
c_proto extern void * memcpy(void * __dest, const void * __src, size_t __n);

c_proto voidpf zcalloc(voidpf opaque, unsigned int items, unsigned int size);

c_proto void zcfree(voidpf opaque, voidpf ptr);

c_proto extern int inflateBack9(z_stream * strm, in_func in, void * in_desc, out_func out, void * out_desc);

c_proto extern int inflateBack9End(z_stream * strm);

c_proto extern int inflateBack9Init_(z_stream * strm, unsigned char * window, const char * version, int stream_size);

c_typedef struct {
  unsigned char op;
  unsigned char bits;
  unsigned short val;
} code;

c_typedef enum { CODES, LENS, DISTS } codetype;

c_proto extern int inflate_table9(codetype type, unsigned short * lens, unsigned int codes, code * * table, unsigned int * bits, unsigned short * work);

c_typedef enum { TYPE, STORED, TABLE, LEN, DONE, BAD } inflate_mode;

c_struct inflate_state {
  unsigned char * window;
  unsigned int ncode;
  unsigned int nlen;
  unsigned int ndist;
  unsigned int have;
  code * next;
  unsigned short lens[320];
  unsigned short work[288];
  code codes[1446];
};

c_fn int inflateBack9Init_(z_stream * strm, unsigned char * window, const char * version, int stream_size) {
  struct inflate_state * state;
  if (version == 0 || version[0] != "1.4.0.1-motley"[0] || stream_size != (int)((sizeof(z_stream))))
    return (-6);
  if (strm == 0 || window == 0)
    return (-2);
  strm->msg = 0;
  if (strm->zalloc == (alloc_func)0) {
    strm->zalloc = zcalloc;
    strm->opaque = (voidpf)0;
  }
  if (strm->zfree == (free_func)0)
    strm->zfree = zcfree;
  state = (struct inflate_state *)(*((strm)->zalloc))((strm)->opaque, (1), ((sizeof(struct inflate_state))));
  if (state == 0)
    return (-4);
  ;
  strm->state = (voidpf)state;
  state->window = window;
  return 0;
}

c_fn int inflateBack9(z_stream * strm, in_func in, void * in_desc, out_func out, void * out_desc) {
  struct inflate_state * state;
  unsigned char * next;
  unsigned char * put;
  unsigned int have;
  unsigned long left;
  inflate_mode mode;
  int lastblock;
  int wrap;
  unsigned char * window;
  unsigned long hold;
  unsigned int bits;
  unsigned int extra;
  unsigned long length;
  unsigned long offset;
  unsigned long copy;
  unsigned char * from;
  const code * lencode;
  const code * distcode;
  unsigned int lenbits;
  unsigned int distbits;
  code here;
  code last;
  unsigned int len;
  int ret;
  static const unsigned short order[19] = {
    16, 17, 18, 0, 8, 7, 9, 6,
    10, 5, 11, 4, 12, 3, 13, 2,
    14, 1, 15
  };
  static const code lenfix[512] = {
    { 96, 7, 0 }, { 0, 8, 80 }, { 0, 8, 16 }, { 132, 8, 115 }, { 130, 7, 31 }, { 0, 8, 112 }, { 0, 8, 48 }, { 0, 9, 192 },
    { 128, 7, 10 }, { 0, 8, 96 }, { 0, 8, 32 }, { 0, 9, 160 }, { 0, 8, 0 }, { 0, 8, 128 }, { 0, 8, 64 }, { 0, 9, 224 },
    { 128, 7, 6 }, { 0, 8, 88 }, { 0, 8, 24 }, { 0, 9, 144 }, { 131, 7, 59 }, { 0, 8, 120 }, { 0, 8, 56 }, { 0, 9, 208 },
    { 129, 7, 17 }, { 0, 8, 104 }, { 0, 8, 40 }, { 0, 9, 176 }, { 0, 8, 8 }, { 0, 8, 136 }, { 0, 8, 72 }, { 0, 9, 240 },
    { 128, 7, 4 }, { 0, 8, 84 }, { 0, 8, 20 }, { 133, 8, 227 }, { 131, 7, 43 }, { 0, 8, 116 }, { 0, 8, 52 }, { 0, 9, 200 },
    { 129, 7, 13 }, { 0, 8, 100 }, { 0, 8, 36 }, { 0, 9, 168 }, { 0, 8, 4 }, { 0, 8, 132 }, { 0, 8, 68 }, { 0, 9, 232 },
    { 128, 7, 8 }, { 0, 8, 92 }, { 0, 8, 28 }, { 0, 9, 152 }, { 132, 7, 83 }, { 0, 8, 124 }, { 0, 8, 60 }, { 0, 9, 216 },
    { 130, 7, 23 }, { 0, 8, 108 }, { 0, 8, 44 }, { 0, 9, 184 }, { 0, 8, 12 }, { 0, 8, 140 }, { 0, 8, 76 }, { 0, 9, 248 },
    { 128, 7, 3 }, { 0, 8, 82 }, { 0, 8, 18 }, { 133, 8, 163 }, { 131, 7, 35 }, { 0, 8, 114 }, { 0, 8, 50 }, { 0, 9, 196 },
    { 129, 7, 11 }, { 0, 8, 98 }, { 0, 8, 34 }, { 0, 9, 164 }, { 0, 8, 2 }, { 0, 8, 130 }, { 0, 8, 66 }, { 0, 9, 228 },
    { 128, 7, 7 }, { 0, 8, 90 }, { 0, 8, 26 }, { 0, 9, 148 }, { 132, 7, 67 }, { 0, 8, 122 }, { 0, 8, 58 }, { 0, 9, 212 },
    { 130, 7, 19 }, { 0, 8, 106 }, { 0, 8, 42 }, { 0, 9, 180 }, { 0, 8, 10 }, { 0, 8, 138 }, { 0, 8, 74 }, { 0, 9, 244 },
    { 128, 7, 5 }, { 0, 8, 86 }, { 0, 8, 22 }, { 65, 8, 0 }, { 131, 7, 51 }, { 0, 8, 118 }, { 0, 8, 54 }, { 0, 9, 204 },
    { 129, 7, 15 }, { 0, 8, 102 }, { 0, 8, 38 }, { 0, 9, 172 }, { 0, 8, 6 }, { 0, 8, 134 }, { 0, 8, 70 }, { 0, 9, 236 },
    { 128, 7, 9 }, { 0, 8, 94 }, { 0, 8, 30 }, { 0, 9, 156 }, { 132, 7, 99 }, { 0, 8, 126 }, { 0, 8, 62 }, { 0, 9, 220 },
    { 130, 7, 27 }, { 0, 8, 110 }, { 0, 8, 46 }, { 0, 9, 188 }, { 0, 8, 14 }, { 0, 8, 142 }, { 0, 8, 78 }, { 0, 9, 252 },
    { 96, 7, 0 }, { 0, 8, 81 }, { 0, 8, 17 }, { 133, 8, 131 }, { 130, 7, 31 }, { 0, 8, 113 }, { 0, 8, 49 }, { 0, 9, 194 },
    { 128, 7, 10 }, { 0, 8, 97 }, { 0, 8, 33 }, { 0, 9, 162 }, { 0, 8, 1 }, { 0, 8, 129 }, { 0, 8, 65 }, { 0, 9, 226 },
    { 128, 7, 6 }, { 0, 8, 89 }, { 0, 8, 25 }, { 0, 9, 146 }, { 131, 7, 59 }, { 0, 8, 121 }, { 0, 8, 57 }, { 0, 9, 210 },
    { 129, 7, 17 }, { 0, 8, 105 }, { 0, 8, 41 }, { 0, 9, 178 }, { 0, 8, 9 }, { 0, 8, 137 }, { 0, 8, 73 }, { 0, 9, 242 },
    { 128, 7, 4 }, { 0, 8, 85 }, { 0, 8, 21 }, { 144, 8, 3 }, { 131, 7, 43 }, { 0, 8, 117 }, { 0, 8, 53 }, { 0, 9, 202 },
    { 129, 7, 13 }, { 0, 8, 101 }, { 0, 8, 37 }, { 0, 9, 170 }, { 0, 8, 5 }, { 0, 8, 133 }, { 0, 8, 69 }, { 0, 9, 234 },
    { 128, 7, 8 }, { 0, 8, 93 }, { 0, 8, 29 }, { 0, 9, 154 }, { 132, 7, 83 }, { 0, 8, 125 }, { 0, 8, 61 }, { 0, 9, 218 },
    { 130, 7, 23 }, { 0, 8, 109 }, { 0, 8, 45 }, { 0, 9, 186 }, { 0, 8, 13 }, { 0, 8, 141 }, { 0, 8, 77 }, { 0, 9, 250 },
    { 128, 7, 3 }, { 0, 8, 83 }, { 0, 8, 19 }, { 133, 8, 195 }, { 131, 7, 35 }, { 0, 8, 115 }, { 0, 8, 51 }, { 0, 9, 198 },
    { 129, 7, 11 }, { 0, 8, 99 }, { 0, 8, 35 }, { 0, 9, 166 }, { 0, 8, 3 }, { 0, 8, 131 }, { 0, 8, 67 }, { 0, 9, 230 },
    { 128, 7, 7 }, { 0, 8, 91 }, { 0, 8, 27 }, { 0, 9, 150 }, { 132, 7, 67 }, { 0, 8, 123 }, { 0, 8, 59 }, { 0, 9, 214 },
    { 130, 7, 19 }, { 0, 8, 107 }, { 0, 8, 43 }, { 0, 9, 182 }, { 0, 8, 11 }, { 0, 8, 139 }, { 0, 8, 75 }, { 0, 9, 246 },
    { 128, 7, 5 }, { 0, 8, 87 }, { 0, 8, 23 }, { 77, 8, 0 }, { 131, 7, 51 }, { 0, 8, 119 }, { 0, 8, 55 }, { 0, 9, 206 },
    { 129, 7, 15 }, { 0, 8, 103 }, { 0, 8, 39 }, { 0, 9, 174 }, { 0, 8, 7 }, { 0, 8, 135 }, { 0, 8, 71 }, { 0, 9, 238 },
    { 128, 7, 9 }, { 0, 8, 95 }, { 0, 8, 31 }, { 0, 9, 158 }, { 132, 7, 99 }, { 0, 8, 127 }, { 0, 8, 63 }, { 0, 9, 222 },
    { 130, 7, 27 }, { 0, 8, 111 }, { 0, 8, 47 }, { 0, 9, 190 }, { 0, 8, 15 }, { 0, 8, 143 }, { 0, 8, 79 }, { 0, 9, 254 },
    { 96, 7, 0 }, { 0, 8, 80 }, { 0, 8, 16 }, { 132, 8, 115 }, { 130, 7, 31 }, { 0, 8, 112 }, { 0, 8, 48 }, { 0, 9, 193 },
    { 128, 7, 10 }, { 0, 8, 96 }, { 0, 8, 32 }, { 0, 9, 161 }, { 0, 8, 0 }, { 0, 8, 128 }, { 0, 8, 64 }, { 0, 9, 225 },
    { 128, 7, 6 }, { 0, 8, 88 }, { 0, 8, 24 }, { 0, 9, 145 }, { 131, 7, 59 }, { 0, 8, 120 }, { 0, 8, 56 }, { 0, 9, 209 },
    { 129, 7, 17 }, { 0, 8, 104 }, { 0, 8, 40 }, { 0, 9, 177 }, { 0, 8, 8 }, { 0, 8, 136 }, { 0, 8, 72 }, { 0, 9, 241 },
    { 128, 7, 4 }, { 0, 8, 84 }, { 0, 8, 20 }, { 133, 8, 227 }, { 131, 7, 43 }, { 0, 8, 116 }, { 0, 8, 52 }, { 0, 9, 201 },
    { 129, 7, 13 }, { 0, 8, 100 }, { 0, 8, 36 }, { 0, 9, 169 }, { 0, 8, 4 }, { 0, 8, 132 }, { 0, 8, 68 }, { 0, 9, 233 },
    { 128, 7, 8 }, { 0, 8, 92 }, { 0, 8, 28 }, { 0, 9, 153 }, { 132, 7, 83 }, { 0, 8, 124 }, { 0, 8, 60 }, { 0, 9, 217 },
    { 130, 7, 23 }, { 0, 8, 108 }, { 0, 8, 44 }, { 0, 9, 185 }, { 0, 8, 12 }, { 0, 8, 140 }, { 0, 8, 76 }, { 0, 9, 249 },
    { 128, 7, 3 }, { 0, 8, 82 }, { 0, 8, 18 }, { 133, 8, 163 }, { 131, 7, 35 }, { 0, 8, 114 }, { 0, 8, 50 }, { 0, 9, 197 },
    { 129, 7, 11 }, { 0, 8, 98 }, { 0, 8, 34 }, { 0, 9, 165 }, { 0, 8, 2 }, { 0, 8, 130 }, { 0, 8, 66 }, { 0, 9, 229 },
    { 128, 7, 7 }, { 0, 8, 90 }, { 0, 8, 26 }, { 0, 9, 149 }, { 132, 7, 67 }, { 0, 8, 122 }, { 0, 8, 58 }, { 0, 9, 213 },
    { 130, 7, 19 }, { 0, 8, 106 }, { 0, 8, 42 }, { 0, 9, 181 }, { 0, 8, 10 }, { 0, 8, 138 }, { 0, 8, 74 }, { 0, 9, 245 },
    { 128, 7, 5 }, { 0, 8, 86 }, { 0, 8, 22 }, { 65, 8, 0 }, { 131, 7, 51 }, { 0, 8, 118 }, { 0, 8, 54 }, { 0, 9, 205 },
    { 129, 7, 15 }, { 0, 8, 102 }, { 0, 8, 38 }, { 0, 9, 173 }, { 0, 8, 6 }, { 0, 8, 134 }, { 0, 8, 70 }, { 0, 9, 237 },
    { 128, 7, 9 }, { 0, 8, 94 }, { 0, 8, 30 }, { 0, 9, 157 }, { 132, 7, 99 }, { 0, 8, 126 }, { 0, 8, 62 }, { 0, 9, 221 },
    { 130, 7, 27 }, { 0, 8, 110 }, { 0, 8, 46 }, { 0, 9, 189 }, { 0, 8, 14 }, { 0, 8, 142 }, { 0, 8, 78 }, { 0, 9, 253 },
    { 96, 7, 0 }, { 0, 8, 81 }, { 0, 8, 17 }, { 133, 8, 131 }, { 130, 7, 31 }, { 0, 8, 113 }, { 0, 8, 49 }, { 0, 9, 195 },
    { 128, 7, 10 }, { 0, 8, 97 }, { 0, 8, 33 }, { 0, 9, 163 }, { 0, 8, 1 }, { 0, 8, 129 }, { 0, 8, 65 }, { 0, 9, 227 },
    { 128, 7, 6 }, { 0, 8, 89 }, { 0, 8, 25 }, { 0, 9, 147 }, { 131, 7, 59 }, { 0, 8, 121 }, { 0, 8, 57 }, { 0, 9, 211 },
    { 129, 7, 17 }, { 0, 8, 105 }, { 0, 8, 41 }, { 0, 9, 179 }, { 0, 8, 9 }, { 0, 8, 137 }, { 0, 8, 73 }, { 0, 9, 243 },
    { 128, 7, 4 }, { 0, 8, 85 }, { 0, 8, 21 }, { 144, 8, 3 }, { 131, 7, 43 }, { 0, 8, 117 }, { 0, 8, 53 }, { 0, 9, 203 },
    { 129, 7, 13 }, { 0, 8, 101 }, { 0, 8, 37 }, { 0, 9, 171 }, { 0, 8, 5 }, { 0, 8, 133 }, { 0, 8, 69 }, { 0, 9, 235 },
    { 128, 7, 8 }, { 0, 8, 93 }, { 0, 8, 29 }, { 0, 9, 155 }, { 132, 7, 83 }, { 0, 8, 125 }, { 0, 8, 61 }, { 0, 9, 219 },
    { 130, 7, 23 }, { 0, 8, 109 }, { 0, 8, 45 }, { 0, 9, 187 }, { 0, 8, 13 }, { 0, 8, 141 }, { 0, 8, 77 }, { 0, 9, 251 },
    { 128, 7, 3 }, { 0, 8, 83 }, { 0, 8, 19 }, { 133, 8, 195 }, { 131, 7, 35 }, { 0, 8, 115 }, { 0, 8, 51 }, { 0, 9, 199 },
    { 129, 7, 11 }, { 0, 8, 99 }, { 0, 8, 35 }, { 0, 9, 167 }, { 0, 8, 3 }, { 0, 8, 131 }, { 0, 8, 67 }, { 0, 9, 231 },
    { 128, 7, 7 }, { 0, 8, 91 }, { 0, 8, 27 }, { 0, 9, 151 }, { 132, 7, 67 }, { 0, 8, 123 }, { 0, 8, 59 }, { 0, 9, 215 },
    { 130, 7, 19 }, { 0, 8, 107 }, { 0, 8, 43 }, { 0, 9, 183 }, { 0, 8, 11 }, { 0, 8, 139 }, { 0, 8, 75 }, { 0, 9, 247 },
    { 128, 7, 5 }, { 0, 8, 87 }, { 0, 8, 23 }, { 77, 8, 0 }, { 131, 7, 51 }, { 0, 8, 119 }, { 0, 8, 55 }, { 0, 9, 207 },
    { 129, 7, 15 }, { 0, 8, 103 }, { 0, 8, 39 }, { 0, 9, 175 }, { 0, 8, 7 }, { 0, 8, 135 }, { 0, 8, 71 }, { 0, 9, 239 },
    { 128, 7, 9 }, { 0, 8, 95 }, { 0, 8, 31 }, { 0, 9, 159 }, { 132, 7, 99 }, { 0, 8, 127 }, { 0, 8, 63 }, { 0, 9, 223 },
    { 130, 7, 27 }, { 0, 8, 111 }, { 0, 8, 47 }, { 0, 9, 191 }, { 0, 8, 15 }, { 0, 8, 143 }, { 0, 8, 79 }, { 0, 9, 255 }
  };
  static const code distfix[32] = {
    { 128, 5, 1 }, { 135, 5, 257 }, { 131, 5, 17 }, { 139, 5, 4097 }, { 129, 5, 5 }, { 137, 5, 1025 }, { 133, 5, 65 }, { 141, 5, 16385 },
    { 128, 5, 3 }, { 136, 5, 513 }, { 132, 5, 33 }, { 140, 5, 8193 }, { 130, 5, 9 }, { 138, 5, 2049 }, { 134, 5, 129 }, { 142, 5, 32769 },
    { 128, 5, 2 }, { 135, 5, 385 }, { 131, 5, 25 }, { 139, 5, 6145 }, { 129, 5, 7 }, { 137, 5, 1537 }, { 133, 5, 97 }, { 141, 5, 24577 },
    { 128, 5, 4 }, { 136, 5, 769 }, { 132, 5, 49 }, { 140, 5, 12289 }, { 130, 5, 13 }, { 138, 5, 3073 }, { 134, 5, 193 }, { 142, 5, 49153 }
  };
  if (strm == 0 || strm->state == 0)
    return (-2);
  state = (struct inflate_state *)strm->state;
  strm->msg = 0;
  mode = TYPE;
  lastblock = 0;
  wrap = 0;
  window = state->window;
  next = strm->next_in;
  have = next != 0 ? strm->avail_in : 0;
  hold = 0;
  bits = 0;
  put = window;
  left = 65536UL;
  lencode = 0;
  distcode = 0;
  for (; ; )
    switch (mode) {
    case TYPE:
      if (lastblock) {
        do {
          hold >>= bits & 7;
          bits -= bits & 7;
        } while (0);
        mode = DONE;
        break;
      }
    do {
      while (bits < (unsigned int)(3))
        do {
          do {
            if (have == 0) {
              have = in(in_desc, &next);
              if (have == 0) {
                next = 0;
                ret = (-5);
                goto inf_leave;
              }
            }
          } while (0);
          have.-;
          hold += (unsigned long)(*next++) << bits;
          bits += 8;
        } while (0);
    } while (0);
    lastblock = ((unsigned int)hold & ((1U << (1)) - 1));
    do {
      hold >>= (1);
      bits -= (unsigned int)(1);
    } while (0);
    switch (((unsigned int)hold & ((1U << (2)) - 1))) {
    case 0:
      ;
    mode = STORED;
    break;
    case 1:
      lencode = lenfix;
    lenbits = 9;
    distcode = distfix;
    distbits = 5;
    ;
    mode = LEN;
    break;
    case 2:
      ;
    mode = TABLE;
    break;
    case 3:
      strm->msg = (char *)"invalid block type";
    mode = BAD;
    }
    do {
      hold >>= (2);
      bits -= (unsigned int)(2);
    } while (0);
    break;
    case STORED:
      do {
        hold >>= bits & 7;
        bits -= bits & 7;
      } while (0);
    do {
      while (bits < (unsigned int)(32))
        do {
          do {
            if (have == 0) {
              have = in(in_desc, &next);
              if (have == 0) {
                next = 0;
                ret = (-5);
                goto inf_leave;
              }
            }
          } while (0);
          have.-;
          hold += (unsigned long)(*next++) << bits;
          bits += 8;
        } while (0);
    } while (0);
    if ((hold & 65535) != ((hold >> 16) ^ 65535)) {
      strm->msg = (char *)"invalid stored block lengths";
      mode = BAD;
      break;
    }
    length = (unsigned int)hold & 65535;
    ;
    do {
      hold = 0;
      bits = 0;
    } while (0);
    while (length != 0) {
      copy = length;
      do {
        if (have == 0) {
          have = in(in_desc, &next);
          if (have == 0) {
            next = 0;
            ret = (-5);
            goto inf_leave;
          }
        }
      } while (0);
      do {
        if (left == 0) {
          put = window;
          left = 65536UL;
          wrap = 1;
          if (out(out_desc, put, (unsigned int)left)) {
            ret = (-5);
            goto inf_leave;
          }
        }
      } while (0);
      if (copy > have)
        copy = have;
      if (copy > left)
        copy = left;
      memcpy(put, next, copy);
      have -= copy;
      next += copy;
      left -= copy;
      put += copy;
      length -= copy;
    }
    ;
    mode = TYPE;
    break;
    case TABLE:
      do {
        while (bits < (unsigned int)(14))
          do {
            do {
              if (have == 0) {
                have = in(in_desc, &next);
                if (have == 0) {
                  next = 0;
                  ret = (-5);
                  goto inf_leave;
                }
              }
            } while (0);
            have.-;
            hold += (unsigned long)(*next++) << bits;
            bits += 8;
          } while (0);
      } while (0);
    state->nlen = ((unsigned int)hold & ((1U << (5)) - 1)) + 257;
    do {
      hold >>= (5);
      bits -= (unsigned int)(5);
    } while (0);
    state->ndist = ((unsigned int)hold & ((1U << (5)) - 1)) + 1;
    do {
      hold >>= (5);
      bits -= (unsigned int)(5);
    } while (0);
    state->ncode = ((unsigned int)hold & ((1U << (4)) - 1)) + 4;
    do {
      hold >>= (4);
      bits -= (unsigned int)(4);
    } while (0);
    if (state->nlen > 286) {
      strm->msg = (char *)"too many length symbols";
      mode = BAD;
      break;
    }
    ;
    state->have = 0;
    while (state->have < state->ncode) {
      do {
        while (bits < (unsigned int)(3))
          do {
            do {
              if (have == 0) {
                have = in(in_desc, &next);
                if (have == 0) {
                  next = 0;
                  ret = (-5);
                  goto inf_leave;
                }
              }
            } while (0);
            have.-;
            hold += (unsigned long)(*next++) << bits;
            bits += 8;
          } while (0);
      } while (0);
      state->lens[order[state->have++]] = (unsigned short)((unsigned int)hold & ((1U << (3)) - 1));
      do {
        hold >>= (3);
        bits -= (unsigned int)(3);
      } while (0);
    }
    while (state->have < 19)
      state->lens[order[state->have++]] = 0;
    state->next = state->codes;
    lencode = (const code *)(state->next);
    lenbits = 7;
    ret = inflate_table9(CODES, state->lens, 19, &(state->next), &(lenbits), state->work);
    if (ret) {
      strm->msg = (char *)"invalid code lengths set";
      mode = BAD;
      break;
    }
    ;
    state->have = 0;
    while (state->have < state->nlen + state->ndist) {
      for (; ; ) {
        here = lencode[((unsigned int)hold & ((1U << (lenbits)) - 1))];
        if ((unsigned int)(here.bits) <= bits)
          break;
        do {
          do {
            if (have == 0) {
              have = in(in_desc, &next);
              if (have == 0) {
                next = 0;
                ret = (-5);
                goto inf_leave;
              }
            }
          } while (0);
          have.-;
          hold += (unsigned long)(*next++) << bits;
          bits += 8;
        } while (0);
      }
      if (here.val < 16) {
        do {
          while (bits < (unsigned int)(here.bits))
            do {
              do {
                if (have == 0) {
                  have = in(in_desc, &next);
                  if (have == 0) {
                    next = 0;
                    ret = (-5);
                    goto inf_leave;
                  }
                }
              } while (0);
              have.-;
              hold += (unsigned long)(*next++) << bits;
              bits += 8;
            } while (0);
        } while (0);
        do {
          hold >>= (here.bits);
          bits -= (unsigned int)(here.bits);
        } while (0);
        state->lens[state->have++] = here.val;
      } else {
        if (here.val == 16) {
          do {
            while (bits < (unsigned int)(here.bits + 2))
              do {
                do {
                  if (have == 0) {
                    have = in(in_desc, &next);
                    if (have == 0) {
                      next = 0;
                      ret = (-5);
                      goto inf_leave;
                    }
                  }
                } while (0);
                have.-;
                hold += (unsigned long)(*next++) << bits;
                bits += 8;
              } while (0);
          } while (0);
          do {
            hold >>= (here.bits);
            bits -= (unsigned int)(here.bits);
          } while (0);
          if (state->have == 0) {
            strm->msg = (char *)"invalid bit length repeat";
            mode = BAD;
            break;
          }
          len = (unsigned int)(state->lens[state->have - 1]);
          copy = 3 + ((unsigned int)hold & ((1U << (2)) - 1));
          do {
            hold >>= (2);
            bits -= (unsigned int)(2);
          } while (0);
        } else
          if (here.val == 17) {
            do {
              while (bits < (unsigned int)(here.bits + 3))
                do {
                  do {
                    if (have == 0) {
                      have = in(in_desc, &next);
                      if (have == 0) {
                        next = 0;
                        ret = (-5);
                        goto inf_leave;
                      }
                    }
                  } while (0);
                  have.-;
                  hold += (unsigned long)(*next++) << bits;
                  bits += 8;
                } while (0);
            } while (0);
            do {
              hold >>= (here.bits);
              bits -= (unsigned int)(here.bits);
            } while (0);
            len = 0;
            copy = 3 + ((unsigned int)hold & ((1U << (3)) - 1));
            do {
              hold >>= (3);
              bits -= (unsigned int)(3);
            } while (0);
          } else {
            do {
              while (bits < (unsigned int)(here.bits + 7))
                do {
                  do {
                    if (have == 0) {
                      have = in(in_desc, &next);
                      if (have == 0) {
                        next = 0;
                        ret = (-5);
                        goto inf_leave;
                      }
                    }
                  } while (0);
                  have.-;
                  hold += (unsigned long)(*next++) << bits;
                  bits += 8;
                } while (0);
            } while (0);
            do {
              hold >>= (here.bits);
              bits -= (unsigned int)(here.bits);
            } while (0);
            len = 0;
            copy = 11 + ((unsigned int)hold & ((1U << (7)) - 1));
            do {
              hold >>= (7);
              bits -= (unsigned int)(7);
            } while (0);
          }
        if (state->have + copy > state->nlen + state->ndist) {
          strm->msg = (char *)"invalid bit length repeat";
          mode = BAD;
          break;
        }
        while (copy.-)
          state->lens[state->have++] = (unsigned short)len;
      }
    }
    if (mode == BAD)
      break;
    if (state->lens[256] == 0) {
      strm->msg = (char *)"invalid code -- missing end-of-block";
      mode = BAD;
      break;
    }
    state->next = state->codes;
    lencode = (const code *)(state->next);
    lenbits = 9;
    ret = inflate_table9(LENS, state->lens, state->nlen, &(state->next), &(lenbits), state->work);
    if (ret) {
      strm->msg = (char *)"invalid literal/lengths set";
      mode = BAD;
      break;
    }
    distcode = (const code *)(state->next);
    distbits = 6;
    ret = inflate_table9(DISTS, state->lens + state->nlen, state->ndist, &(state->next), &(distbits), state->work);
    if (ret) {
      strm->msg = (char *)"invalid distances set";
      mode = BAD;
      break;
    }
    ;
    mode = LEN;
    case LEN:
      for (; ; ) {
        here = lencode[((unsigned int)hold & ((1U << (lenbits)) - 1))];
        if ((unsigned int)(here.bits) <= bits)
          break;
        do {
          do {
            if (have == 0) {
              have = in(in_desc, &next);
              if (have == 0) {
                next = 0;
                ret = (-5);
                goto inf_leave;
              }
            }
          } while (0);
          have.-;
          hold += (unsigned long)(*next++) << bits;
          bits += 8;
        } while (0);
      }
    if (here.op && (here.op & 240) == 0) {
      last = here;
      for (; ; ) {
        here = lencode[last.val + (((unsigned int)hold & ((1U << (last.bits + last.op)) - 1)) >> last.bits)];
        if ((unsigned int)(last.bits + here.bits) <= bits)
          break;
        do {
          do {
            if (have == 0) {
              have = in(in_desc, &next);
              if (have == 0) {
                next = 0;
                ret = (-5);
                goto inf_leave;
              }
            }
          } while (0);
          have.-;
          hold += (unsigned long)(*next++) << bits;
          bits += 8;
        } while (0);
      }
      do {
        hold >>= (last.bits);
        bits -= (unsigned int)(last.bits);
      } while (0);
    }
    do {
      hold >>= (here.bits);
      bits -= (unsigned int)(here.bits);
    } while (0);
    length = (unsigned int)here.val;
    if (here.op == 0) {
      ;
      do {
        if (left == 0) {
          put = window;
          left = 65536UL;
          wrap = 1;
          if (out(out_desc, put, (unsigned int)left)) {
            ret = (-5);
            goto inf_leave;
          }
        }
      } while (0);
      *put++ = (unsigned char)(length);
      left.-;
      mode = LEN;
      break;
    }
    if (here.op & 32) {
      ;
      mode = TYPE;
      break;
    }
    if (here.op & 64) {
      strm->msg = (char *)"invalid literal/length code";
      mode = BAD;
      break;
    }
    extra = (unsigned int)(here.op) & 31;
    if (extra != 0) {
      do {
        while (bits < (unsigned int)(extra))
          do {
            do {
              if (have == 0) {
                have = in(in_desc, &next);
                if (have == 0) {
                  next = 0;
                  ret = (-5);
                  goto inf_leave;
                }
              }
            } while (0);
            have.-;
            hold += (unsigned long)(*next++) << bits;
            bits += 8;
          } while (0);
      } while (0);
      length += ((unsigned int)hold & ((1U << (extra)) - 1));
      do {
        hold >>= (extra);
        bits -= (unsigned int)(extra);
      } while (0);
    }
    ;
    for (; ; ) {
      here = distcode[((unsigned int)hold & ((1U << (distbits)) - 1))];
      if ((unsigned int)(here.bits) <= bits)
        break;
      do {
        do {
          if (have == 0) {
            have = in(in_desc, &next);
            if (have == 0) {
              next = 0;
              ret = (-5);
              goto inf_leave;
            }
          }
        } while (0);
        have.-;
        hold += (unsigned long)(*next++) << bits;
        bits += 8;
      } while (0);
    }
    if ((here.op & 240) == 0) {
      last = here;
      for (; ; ) {
        here = distcode[last.val + (((unsigned int)hold & ((1U << (last.bits + last.op)) - 1)) >> last.bits)];
        if ((unsigned int)(last.bits + here.bits) <= bits)
          break;
        do {
          do {
            if (have == 0) {
              have = in(in_desc, &next);
              if (have == 0) {
                next = 0;
                ret = (-5);
                goto inf_leave;
              }
            }
          } while (0);
          have.-;
          hold += (unsigned long)(*next++) << bits;
          bits += 8;
        } while (0);
      }
      do {
        hold >>= (last.bits);
        bits -= (unsigned int)(last.bits);
      } while (0);
    }
    do {
      hold >>= (here.bits);
      bits -= (unsigned int)(here.bits);
    } while (0);
    if (here.op & 64) {
      strm->msg = (char *)"invalid distance code";
      mode = BAD;
      break;
    }
    offset = (unsigned int)here.val;
    extra = (unsigned int)(here.op) & 15;
    if (extra != 0) {
      do {
        while (bits < (unsigned int)(extra))
          do {
            do {
              if (have == 0) {
                have = in(in_desc, &next);
                if (have == 0) {
                  next = 0;
                  ret = (-5);
                  goto inf_leave;
                }
              }
            } while (0);
            have.-;
            hold += (unsigned long)(*next++) << bits;
            bits += 8;
          } while (0);
      } while (0);
      offset += ((unsigned int)hold & ((1U << (extra)) - 1));
      do {
        hold >>= (extra);
        bits -= (unsigned int)(extra);
      } while (0);
    }
    if (offset > 65536UL - (wrap ? 0 : left)) {
      strm->msg = (char *)"invalid distance too far back";
      mode = BAD;
      break;
    }
    ;
    do {
      do {
        if (left == 0) {
          put = window;
          left = 65536UL;
          wrap = 1;
          if (out(out_desc, put, (unsigned int)left)) {
            ret = (-5);
            goto inf_leave;
          }
        }
      } while (0);
      copy = 65536UL - offset;
      if (copy < left) {
        from = put + copy;
        copy = left - copy;
      } else {
        from = put - offset;
        copy = left;
      }
      if (copy > length)
        copy = length;
      length -= copy;
      left -= copy;
      do {
        *put++ = *from++;
      } while (.-copy);
    } while (length != 0);
    break;
    case DONE:
      ret = 1;
    if (left < 65536UL) {
      if (out(out_desc, window, (unsigned int)(65536UL - left)))
        ret = (-5);
    }
    goto inf_leave;
    case BAD:
      ret = (-3);
    goto inf_leave;
    default:
      ret = (-2);
    goto inf_leave;
    }
  inf_leave:
  strm->next_in = next;
  strm->avail_in = have;
  return ret;
}

c_fn int inflateBack9End(z_stream * strm) {
  if (strm == 0 || strm->state == 0 || strm->zfree == (free_func)0)
    return (-2);
  (*((strm)->zfree))((strm)->opaque, (voidpf)(strm->state));
  strm->state = 0;
  ;
  return 0;
}

c_tu_end sourceTU

end Zlib.Clients.infback9
