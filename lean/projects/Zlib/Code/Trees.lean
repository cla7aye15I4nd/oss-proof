-- upstream-unit: zlib trees.c
import C99.DSL.Code
import C99.DSL

set_option maxRecDepth 2000000
set_option maxHeartbeats 0

namespace Zlib.Code.Trees

open C99

c_link_alias C2L_HIDDEN := hidden

c_link_alias C2L_EXTERN_HIDDEN := externHidden

c_tu_begin sourceTU "trees.c"


c_typedef unsigned long size_t;

c_typedef unsigned char Byte;

c_typedef unsigned int uInt;

c_typedef unsigned long uLong;

c_typedef Byte Bytef;

c_typedef char charf;

c_typedef int intf;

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

c_typedef z_stream * z_streamp;

c_struct gz_header_s {
  int text;
  uLong time;
  int xflags;
  int os;
  Bytef * extra;
  uInt extra_len;
  uInt extra_max;
  Bytef * name;
  uInt name_max;
  Bytef * comment;
  uInt comm_max;
  int hcrc;
  int done;
};

c_typedef struct gz_header_s gz_header;

c_typedef gz_header * gz_headerp;

c_pp "extern void * memcpy(void *restrict, const void *restrict, size_t) __attribute__((nothrow, nonnull(1, 2)));"
c_proto extern void * memcpy(void * __dest, const void * __src, size_t __n);

c_typedef unsigned char uch;

c_typedef uch uchf;

c_typedef unsigned short ush;

c_typedef ush ushf;

c_typedef unsigned long ulg;

c_struct ct_data_s {
  union {
    ush freq;
    ush code;
  } fc;
  union {
    ush dad;
    ush len;
  } dl;
};

c_typedef struct ct_data_s ct_data;

c_fwd struct static_tree_desc_s;

c_typedef struct static_tree_desc_s static_tree_desc;

c_struct tree_desc_s {
  ct_data * dyn_tree;
  int max_code;
  const static_tree_desc * stat_desc;
};

c_typedef struct tree_desc_s tree_desc;

c_typedef ush Pos;

c_typedef Pos Posf;

c_typedef unsigned int IPos;

c_struct internal_state {
  z_streamp strm;
  int status;
  Bytef * pending_buf;
  ulg pending_buf_size;
  Bytef * pending_out;
  ulg pending;
  int wrap;
  gz_headerp gzhead;
  ulg gzindex;
  Byte method;
  int last_flush;
  uInt w_size;
  uInt w_bits;
  uInt w_mask;
  Bytef * window;
  ulg window_size;
  Posf * prev;
  Posf * head;
  uInt ins_h;
  uInt hash_size;
  uInt hash_bits;
  uInt hash_mask;
  uInt hash_shift;
  long block_start;
  uInt match_length;
  IPos prev_match;
  int match_available;
  uInt strstart;
  uInt match_start;
  uInt lookahead;
  uInt prev_length;
  uInt max_chain_length;
  uInt max_lazy_match;
  int level;
  int strategy;
  uInt good_match;
  int nice_match;
  struct ct_data_s dyn_ltree[573];
  struct ct_data_s dyn_dtree[61];
  struct ct_data_s bl_tree[39];
  struct tree_desc_s l_desc;
  struct tree_desc_s d_desc;
  struct tree_desc_s bl_desc;
  ush bl_count[16];
  int heap[573];
  int heap_len;
  int heap_max;
  uch depth[573];
  uchf * sym_buf;
  uInt lit_bufsize;
  uInt sym_next;
  uInt sym_end;
  ulg opt_len;
  ulg static_len;
  uInt matches;
  uInt insert;
  ush bi_buf;
  int bi_valid;
  int bi_used;
  ulg high_water;
  int slid;
};

c_typedef struct internal_state deflate_state;

c_proto void C2L_HIDDEN _tr_stored_block(deflate_state * s, charf * buf, ulg stored_len, int last);

c_global C2L_EXTERN_HIDDEN const uch _length_code[];

c_global C2L_EXTERN_HIDDEN const uch _dist_code[];

c_global static const int extra_lbits[29] = {
  0, 0, 0, 0, 0, 0, 0, 0,
  1, 1, 1, 1, 2, 2, 2, 2,
  3, 3, 3, 3, 4, 4, 4, 4,
  5, 5, 5, 5, 0
};

c_global static const int extra_dbits[30] = {
  0, 0, 0, 0, 1, 1, 2, 2,
  3, 3, 4, 4, 5, 5, 6, 6,
  7, 7, 8, 8, 9, 9, 10, 10,
  11, 11, 12, 12, 13, 13
};

c_global static const int extra_blbits[19] = {
  0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0,
  2, 3, 7
};

c_global static const uch bl_order[19] = {
  16, 17, 18, 0, 8, 7, 9, 6,
  10, 5, 11, 4, 12, 3, 13, 2,
  14, 1, 15
};

c_global static const ct_data static_ltree[288] = {
  { { .freq = 12 }, { .dad = 8 } }, { { .freq = 140 }, { .dad = 8 } }, { { .freq = 76 }, { .dad = 8 } }, { { .freq = 204 }, { .dad = 8 } }, { { .freq = 44 }, { .dad = 8 } }, { { .freq = 172 }, { .dad = 8 } }, { { .freq = 108 }, { .dad = 8 } }, { { .freq = 236 }, { .dad = 8 } },
  { { .freq = 28 }, { .dad = 8 } }, { { .freq = 156 }, { .dad = 8 } }, { { .freq = 92 }, { .dad = 8 } }, { { .freq = 220 }, { .dad = 8 } }, { { .freq = 60 }, { .dad = 8 } }, { { .freq = 188 }, { .dad = 8 } }, { { .freq = 124 }, { .dad = 8 } }, { { .freq = 252 }, { .dad = 8 } },
  { { .freq = 2 }, { .dad = 8 } }, { { .freq = 130 }, { .dad = 8 } }, { { .freq = 66 }, { .dad = 8 } }, { { .freq = 194 }, { .dad = 8 } }, { { .freq = 34 }, { .dad = 8 } }, { { .freq = 162 }, { .dad = 8 } }, { { .freq = 98 }, { .dad = 8 } }, { { .freq = 226 }, { .dad = 8 } },
  { { .freq = 18 }, { .dad = 8 } }, { { .freq = 146 }, { .dad = 8 } }, { { .freq = 82 }, { .dad = 8 } }, { { .freq = 210 }, { .dad = 8 } }, { { .freq = 50 }, { .dad = 8 } }, { { .freq = 178 }, { .dad = 8 } }, { { .freq = 114 }, { .dad = 8 } }, { { .freq = 242 }, { .dad = 8 } },
  { { .freq = 10 }, { .dad = 8 } }, { { .freq = 138 }, { .dad = 8 } }, { { .freq = 74 }, { .dad = 8 } }, { { .freq = 202 }, { .dad = 8 } }, { { .freq = 42 }, { .dad = 8 } }, { { .freq = 170 }, { .dad = 8 } }, { { .freq = 106 }, { .dad = 8 } }, { { .freq = 234 }, { .dad = 8 } },
  { { .freq = 26 }, { .dad = 8 } }, { { .freq = 154 }, { .dad = 8 } }, { { .freq = 90 }, { .dad = 8 } }, { { .freq = 218 }, { .dad = 8 } }, { { .freq = 58 }, { .dad = 8 } }, { { .freq = 186 }, { .dad = 8 } }, { { .freq = 122 }, { .dad = 8 } }, { { .freq = 250 }, { .dad = 8 } },
  { { .freq = 6 }, { .dad = 8 } }, { { .freq = 134 }, { .dad = 8 } }, { { .freq = 70 }, { .dad = 8 } }, { { .freq = 198 }, { .dad = 8 } }, { { .freq = 38 }, { .dad = 8 } }, { { .freq = 166 }, { .dad = 8 } }, { { .freq = 102 }, { .dad = 8 } }, { { .freq = 230 }, { .dad = 8 } },
  { { .freq = 22 }, { .dad = 8 } }, { { .freq = 150 }, { .dad = 8 } }, { { .freq = 86 }, { .dad = 8 } }, { { .freq = 214 }, { .dad = 8 } }, { { .freq = 54 }, { .dad = 8 } }, { { .freq = 182 }, { .dad = 8 } }, { { .freq = 118 }, { .dad = 8 } }, { { .freq = 246 }, { .dad = 8 } },
  { { .freq = 14 }, { .dad = 8 } }, { { .freq = 142 }, { .dad = 8 } }, { { .freq = 78 }, { .dad = 8 } }, { { .freq = 206 }, { .dad = 8 } }, { { .freq = 46 }, { .dad = 8 } }, { { .freq = 174 }, { .dad = 8 } }, { { .freq = 110 }, { .dad = 8 } }, { { .freq = 238 }, { .dad = 8 } },
  { { .freq = 30 }, { .dad = 8 } }, { { .freq = 158 }, { .dad = 8 } }, { { .freq = 94 }, { .dad = 8 } }, { { .freq = 222 }, { .dad = 8 } }, { { .freq = 62 }, { .dad = 8 } }, { { .freq = 190 }, { .dad = 8 } }, { { .freq = 126 }, { .dad = 8 } }, { { .freq = 254 }, { .dad = 8 } },
  { { .freq = 1 }, { .dad = 8 } }, { { .freq = 129 }, { .dad = 8 } }, { { .freq = 65 }, { .dad = 8 } }, { { .freq = 193 }, { .dad = 8 } }, { { .freq = 33 }, { .dad = 8 } }, { { .freq = 161 }, { .dad = 8 } }, { { .freq = 97 }, { .dad = 8 } }, { { .freq = 225 }, { .dad = 8 } },
  { { .freq = 17 }, { .dad = 8 } }, { { .freq = 145 }, { .dad = 8 } }, { { .freq = 81 }, { .dad = 8 } }, { { .freq = 209 }, { .dad = 8 } }, { { .freq = 49 }, { .dad = 8 } }, { { .freq = 177 }, { .dad = 8 } }, { { .freq = 113 }, { .dad = 8 } }, { { .freq = 241 }, { .dad = 8 } },
  { { .freq = 9 }, { .dad = 8 } }, { { .freq = 137 }, { .dad = 8 } }, { { .freq = 73 }, { .dad = 8 } }, { { .freq = 201 }, { .dad = 8 } }, { { .freq = 41 }, { .dad = 8 } }, { { .freq = 169 }, { .dad = 8 } }, { { .freq = 105 }, { .dad = 8 } }, { { .freq = 233 }, { .dad = 8 } },
  { { .freq = 25 }, { .dad = 8 } }, { { .freq = 153 }, { .dad = 8 } }, { { .freq = 89 }, { .dad = 8 } }, { { .freq = 217 }, { .dad = 8 } }, { { .freq = 57 }, { .dad = 8 } }, { { .freq = 185 }, { .dad = 8 } }, { { .freq = 121 }, { .dad = 8 } }, { { .freq = 249 }, { .dad = 8 } },
  { { .freq = 5 }, { .dad = 8 } }, { { .freq = 133 }, { .dad = 8 } }, { { .freq = 69 }, { .dad = 8 } }, { { .freq = 197 }, { .dad = 8 } }, { { .freq = 37 }, { .dad = 8 } }, { { .freq = 165 }, { .dad = 8 } }, { { .freq = 101 }, { .dad = 8 } }, { { .freq = 229 }, { .dad = 8 } },
  { { .freq = 21 }, { .dad = 8 } }, { { .freq = 149 }, { .dad = 8 } }, { { .freq = 85 }, { .dad = 8 } }, { { .freq = 213 }, { .dad = 8 } }, { { .freq = 53 }, { .dad = 8 } }, { { .freq = 181 }, { .dad = 8 } }, { { .freq = 117 }, { .dad = 8 } }, { { .freq = 245 }, { .dad = 8 } },
  { { .freq = 13 }, { .dad = 8 } }, { { .freq = 141 }, { .dad = 8 } }, { { .freq = 77 }, { .dad = 8 } }, { { .freq = 205 }, { .dad = 8 } }, { { .freq = 45 }, { .dad = 8 } }, { { .freq = 173 }, { .dad = 8 } }, { { .freq = 109 }, { .dad = 8 } }, { { .freq = 237 }, { .dad = 8 } },
  { { .freq = 29 }, { .dad = 8 } }, { { .freq = 157 }, { .dad = 8 } }, { { .freq = 93 }, { .dad = 8 } }, { { .freq = 221 }, { .dad = 8 } }, { { .freq = 61 }, { .dad = 8 } }, { { .freq = 189 }, { .dad = 8 } }, { { .freq = 125 }, { .dad = 8 } }, { { .freq = 253 }, { .dad = 8 } },
  { { .freq = 19 }, { .dad = 9 } }, { { .freq = 275 }, { .dad = 9 } }, { { .freq = 147 }, { .dad = 9 } }, { { .freq = 403 }, { .dad = 9 } }, { { .freq = 83 }, { .dad = 9 } }, { { .freq = 339 }, { .dad = 9 } }, { { .freq = 211 }, { .dad = 9 } }, { { .freq = 467 }, { .dad = 9 } },
  { { .freq = 51 }, { .dad = 9 } }, { { .freq = 307 }, { .dad = 9 } }, { { .freq = 179 }, { .dad = 9 } }, { { .freq = 435 }, { .dad = 9 } }, { { .freq = 115 }, { .dad = 9 } }, { { .freq = 371 }, { .dad = 9 } }, { { .freq = 243 }, { .dad = 9 } }, { { .freq = 499 }, { .dad = 9 } },
  { { .freq = 11 }, { .dad = 9 } }, { { .freq = 267 }, { .dad = 9 } }, { { .freq = 139 }, { .dad = 9 } }, { { .freq = 395 }, { .dad = 9 } }, { { .freq = 75 }, { .dad = 9 } }, { { .freq = 331 }, { .dad = 9 } }, { { .freq = 203 }, { .dad = 9 } }, { { .freq = 459 }, { .dad = 9 } },
  { { .freq = 43 }, { .dad = 9 } }, { { .freq = 299 }, { .dad = 9 } }, { { .freq = 171 }, { .dad = 9 } }, { { .freq = 427 }, { .dad = 9 } }, { { .freq = 107 }, { .dad = 9 } }, { { .freq = 363 }, { .dad = 9 } }, { { .freq = 235 }, { .dad = 9 } }, { { .freq = 491 }, { .dad = 9 } },
  { { .freq = 27 }, { .dad = 9 } }, { { .freq = 283 }, { .dad = 9 } }, { { .freq = 155 }, { .dad = 9 } }, { { .freq = 411 }, { .dad = 9 } }, { { .freq = 91 }, { .dad = 9 } }, { { .freq = 347 }, { .dad = 9 } }, { { .freq = 219 }, { .dad = 9 } }, { { .freq = 475 }, { .dad = 9 } },
  { { .freq = 59 }, { .dad = 9 } }, { { .freq = 315 }, { .dad = 9 } }, { { .freq = 187 }, { .dad = 9 } }, { { .freq = 443 }, { .dad = 9 } }, { { .freq = 123 }, { .dad = 9 } }, { { .freq = 379 }, { .dad = 9 } }, { { .freq = 251 }, { .dad = 9 } }, { { .freq = 507 }, { .dad = 9 } },
  { { .freq = 7 }, { .dad = 9 } }, { { .freq = 263 }, { .dad = 9 } }, { { .freq = 135 }, { .dad = 9 } }, { { .freq = 391 }, { .dad = 9 } }, { { .freq = 71 }, { .dad = 9 } }, { { .freq = 327 }, { .dad = 9 } }, { { .freq = 199 }, { .dad = 9 } }, { { .freq = 455 }, { .dad = 9 } },
  { { .freq = 39 }, { .dad = 9 } }, { { .freq = 295 }, { .dad = 9 } }, { { .freq = 167 }, { .dad = 9 } }, { { .freq = 423 }, { .dad = 9 } }, { { .freq = 103 }, { .dad = 9 } }, { { .freq = 359 }, { .dad = 9 } }, { { .freq = 231 }, { .dad = 9 } }, { { .freq = 487 }, { .dad = 9 } },
  { { .freq = 23 }, { .dad = 9 } }, { { .freq = 279 }, { .dad = 9 } }, { { .freq = 151 }, { .dad = 9 } }, { { .freq = 407 }, { .dad = 9 } }, { { .freq = 87 }, { .dad = 9 } }, { { .freq = 343 }, { .dad = 9 } }, { { .freq = 215 }, { .dad = 9 } }, { { .freq = 471 }, { .dad = 9 } },
  { { .freq = 55 }, { .dad = 9 } }, { { .freq = 311 }, { .dad = 9 } }, { { .freq = 183 }, { .dad = 9 } }, { { .freq = 439 }, { .dad = 9 } }, { { .freq = 119 }, { .dad = 9 } }, { { .freq = 375 }, { .dad = 9 } }, { { .freq = 247 }, { .dad = 9 } }, { { .freq = 503 }, { .dad = 9 } },
  { { .freq = 15 }, { .dad = 9 } }, { { .freq = 271 }, { .dad = 9 } }, { { .freq = 143 }, { .dad = 9 } }, { { .freq = 399 }, { .dad = 9 } }, { { .freq = 79 }, { .dad = 9 } }, { { .freq = 335 }, { .dad = 9 } }, { { .freq = 207 }, { .dad = 9 } }, { { .freq = 463 }, { .dad = 9 } },
  { { .freq = 47 }, { .dad = 9 } }, { { .freq = 303 }, { .dad = 9 } }, { { .freq = 175 }, { .dad = 9 } }, { { .freq = 431 }, { .dad = 9 } }, { { .freq = 111 }, { .dad = 9 } }, { { .freq = 367 }, { .dad = 9 } }, { { .freq = 239 }, { .dad = 9 } }, { { .freq = 495 }, { .dad = 9 } },
  { { .freq = 31 }, { .dad = 9 } }, { { .freq = 287 }, { .dad = 9 } }, { { .freq = 159 }, { .dad = 9 } }, { { .freq = 415 }, { .dad = 9 } }, { { .freq = 95 }, { .dad = 9 } }, { { .freq = 351 }, { .dad = 9 } }, { { .freq = 223 }, { .dad = 9 } }, { { .freq = 479 }, { .dad = 9 } },
  { { .freq = 63 }, { .dad = 9 } }, { { .freq = 319 }, { .dad = 9 } }, { { .freq = 191 }, { .dad = 9 } }, { { .freq = 447 }, { .dad = 9 } }, { { .freq = 127 }, { .dad = 9 } }, { { .freq = 383 }, { .dad = 9 } }, { { .freq = 255 }, { .dad = 9 } }, { { .freq = 511 }, { .dad = 9 } },
  { { .freq = 0 }, { .dad = 7 } }, { { .freq = 64 }, { .dad = 7 } }, { { .freq = 32 }, { .dad = 7 } }, { { .freq = 96 }, { .dad = 7 } }, { { .freq = 16 }, { .dad = 7 } }, { { .freq = 80 }, { .dad = 7 } }, { { .freq = 48 }, { .dad = 7 } }, { { .freq = 112 }, { .dad = 7 } },
  { { .freq = 8 }, { .dad = 7 } }, { { .freq = 72 }, { .dad = 7 } }, { { .freq = 40 }, { .dad = 7 } }, { { .freq = 104 }, { .dad = 7 } }, { { .freq = 24 }, { .dad = 7 } }, { { .freq = 88 }, { .dad = 7 } }, { { .freq = 56 }, { .dad = 7 } }, { { .freq = 120 }, { .dad = 7 } },
  { { .freq = 4 }, { .dad = 7 } }, { { .freq = 68 }, { .dad = 7 } }, { { .freq = 36 }, { .dad = 7 } }, { { .freq = 100 }, { .dad = 7 } }, { { .freq = 20 }, { .dad = 7 } }, { { .freq = 84 }, { .dad = 7 } }, { { .freq = 52 }, { .dad = 7 } }, { { .freq = 116 }, { .dad = 7 } },
  { { .freq = 3 }, { .dad = 8 } }, { { .freq = 131 }, { .dad = 8 } }, { { .freq = 67 }, { .dad = 8 } }, { { .freq = 195 }, { .dad = 8 } }, { { .freq = 35 }, { .dad = 8 } }, { { .freq = 163 }, { .dad = 8 } }, { { .freq = 99 }, { .dad = 8 } }, { { .freq = 227 }, { .dad = 8 } }
};

c_global static const ct_data static_dtree[30] = {
  { { .freq = 0 }, { .dad = 5 } }, { { .freq = 16 }, { .dad = 5 } }, { { .freq = 8 }, { .dad = 5 } }, { { .freq = 24 }, { .dad = 5 } }, { { .freq = 4 }, { .dad = 5 } }, { { .freq = 20 }, { .dad = 5 } }, { { .freq = 12 }, { .dad = 5 } }, { { .freq = 28 }, { .dad = 5 } },
  { { .freq = 2 }, { .dad = 5 } }, { { .freq = 18 }, { .dad = 5 } }, { { .freq = 10 }, { .dad = 5 } }, { { .freq = 26 }, { .dad = 5 } }, { { .freq = 6 }, { .dad = 5 } }, { { .freq = 22 }, { .dad = 5 } }, { { .freq = 14 }, { .dad = 5 } }, { { .freq = 30 }, { .dad = 5 } },
  { { .freq = 1 }, { .dad = 5 } }, { { .freq = 17 }, { .dad = 5 } }, { { .freq = 9 }, { .dad = 5 } }, { { .freq = 25 }, { .dad = 5 } }, { { .freq = 5 }, { .dad = 5 } }, { { .freq = 21 }, { .dad = 5 } }, { { .freq = 13 }, { .dad = 5 } }, { { .freq = 29 }, { .dad = 5 } },
  { { .freq = 3 }, { .dad = 5 } }, { { .freq = 19 }, { .dad = 5 } }, { { .freq = 11 }, { .dad = 5 } }, { { .freq = 27 }, { .dad = 5 } }, { { .freq = 7 }, { .dad = 5 } }, { { .freq = 23 }, { .dad = 5 } }
};

c_global C2L_HIDDEN const uch _dist_code[512] = {
  0, 1, 2, 3, 4, 4, 5, 5,
  6, 6, 6, 6, 7, 7, 7, 7,
  8, 8, 8, 8, 8, 8, 8, 8,
  9, 9, 9, 9, 9, 9, 9, 9,
  10, 10, 10, 10, 10, 10, 10, 10,
  10, 10, 10, 10, 10, 10, 10, 10,
  11, 11, 11, 11, 11, 11, 11, 11,
  11, 11, 11, 11, 11, 11, 11, 11,
  12, 12, 12, 12, 12, 12, 12, 12,
  12, 12, 12, 12, 12, 12, 12, 12,
  12, 12, 12, 12, 12, 12, 12, 12,
  12, 12, 12, 12, 12, 12, 12, 12,
  13, 13, 13, 13, 13, 13, 13, 13,
  13, 13, 13, 13, 13, 13, 13, 13,
  13, 13, 13, 13, 13, 13, 13, 13,
  13, 13, 13, 13, 13, 13, 13, 13,
  14, 14, 14, 14, 14, 14, 14, 14,
  14, 14, 14, 14, 14, 14, 14, 14,
  14, 14, 14, 14, 14, 14, 14, 14,
  14, 14, 14, 14, 14, 14, 14, 14,
  14, 14, 14, 14, 14, 14, 14, 14,
  14, 14, 14, 14, 14, 14, 14, 14,
  14, 14, 14, 14, 14, 14, 14, 14,
  14, 14, 14, 14, 14, 14, 14, 14,
  15, 15, 15, 15, 15, 15, 15, 15,
  15, 15, 15, 15, 15, 15, 15, 15,
  15, 15, 15, 15, 15, 15, 15, 15,
  15, 15, 15, 15, 15, 15, 15, 15,
  15, 15, 15, 15, 15, 15, 15, 15,
  15, 15, 15, 15, 15, 15, 15, 15,
  15, 15, 15, 15, 15, 15, 15, 15,
  15, 15, 15, 15, 15, 15, 15, 15,
  0, 0, 16, 17, 18, 18, 19, 19,
  20, 20, 20, 20, 21, 21, 21, 21,
  22, 22, 22, 22, 22, 22, 22, 22,
  23, 23, 23, 23, 23, 23, 23, 23,
  24, 24, 24, 24, 24, 24, 24, 24,
  24, 24, 24, 24, 24, 24, 24, 24,
  25, 25, 25, 25, 25, 25, 25, 25,
  25, 25, 25, 25, 25, 25, 25, 25,
  26, 26, 26, 26, 26, 26, 26, 26,
  26, 26, 26, 26, 26, 26, 26, 26,
  26, 26, 26, 26, 26, 26, 26, 26,
  26, 26, 26, 26, 26, 26, 26, 26,
  27, 27, 27, 27, 27, 27, 27, 27,
  27, 27, 27, 27, 27, 27, 27, 27,
  27, 27, 27, 27, 27, 27, 27, 27,
  27, 27, 27, 27, 27, 27, 27, 27,
  28, 28, 28, 28, 28, 28, 28, 28,
  28, 28, 28, 28, 28, 28, 28, 28,
  28, 28, 28, 28, 28, 28, 28, 28,
  28, 28, 28, 28, 28, 28, 28, 28,
  28, 28, 28, 28, 28, 28, 28, 28,
  28, 28, 28, 28, 28, 28, 28, 28,
  28, 28, 28, 28, 28, 28, 28, 28,
  28, 28, 28, 28, 28, 28, 28, 28,
  29, 29, 29, 29, 29, 29, 29, 29,
  29, 29, 29, 29, 29, 29, 29, 29,
  29, 29, 29, 29, 29, 29, 29, 29,
  29, 29, 29, 29, 29, 29, 29, 29,
  29, 29, 29, 29, 29, 29, 29, 29,
  29, 29, 29, 29, 29, 29, 29, 29,
  29, 29, 29, 29, 29, 29, 29, 29,
  29, 29, 29, 29, 29, 29, 29, 29
};

c_global C2L_HIDDEN const uch _length_code[256] = {
  0, 1, 2, 3, 4, 5, 6, 7,
  8, 8, 9, 9, 10, 10, 11, 11,
  12, 12, 12, 12, 13, 13, 13, 13,
  14, 14, 14, 14, 15, 15, 15, 15,
  16, 16, 16, 16, 16, 16, 16, 16,
  17, 17, 17, 17, 17, 17, 17, 17,
  18, 18, 18, 18, 18, 18, 18, 18,
  19, 19, 19, 19, 19, 19, 19, 19,
  20, 20, 20, 20, 20, 20, 20, 20,
  20, 20, 20, 20, 20, 20, 20, 20,
  21, 21, 21, 21, 21, 21, 21, 21,
  21, 21, 21, 21, 21, 21, 21, 21,
  22, 22, 22, 22, 22, 22, 22, 22,
  22, 22, 22, 22, 22, 22, 22, 22,
  23, 23, 23, 23, 23, 23, 23, 23,
  23, 23, 23, 23, 23, 23, 23, 23,
  24, 24, 24, 24, 24, 24, 24, 24,
  24, 24, 24, 24, 24, 24, 24, 24,
  24, 24, 24, 24, 24, 24, 24, 24,
  24, 24, 24, 24, 24, 24, 24, 24,
  25, 25, 25, 25, 25, 25, 25, 25,
  25, 25, 25, 25, 25, 25, 25, 25,
  25, 25, 25, 25, 25, 25, 25, 25,
  25, 25, 25, 25, 25, 25, 25, 25,
  26, 26, 26, 26, 26, 26, 26, 26,
  26, 26, 26, 26, 26, 26, 26, 26,
  26, 26, 26, 26, 26, 26, 26, 26,
  26, 26, 26, 26, 26, 26, 26, 26,
  27, 27, 27, 27, 27, 27, 27, 27,
  27, 27, 27, 27, 27, 27, 27, 27,
  27, 27, 27, 27, 27, 27, 27, 27,
  27, 27, 27, 27, 27, 27, 27, 28
};

c_global static const int base_length[29] = {
  0, 1, 2, 3, 4, 5, 6, 7,
  8, 10, 12, 14, 16, 20, 24, 28,
  32, 40, 48, 56, 64, 80, 96, 112,
  128, 160, 192, 224, 0
};

c_global static const int base_dist[30] = {
  0, 1, 2, 3, 4, 6, 8, 12,
  16, 24, 32, 48, 64, 96, 128, 192,
  256, 384, 512, 768, 1024, 1536, 2048, 3072,
  4096, 6144, 8192, 12288, 16384, 24576
};

c_struct static_tree_desc_s {
  const ct_data * static_tree;
  const intf * extra_bits;
  int extra_base;
  int elems;
  int max_length;
};

c_global static const static_tree_desc static_l_desc = { static_ltree, extra_lbits, 256 + 1, (256 + 1 + 29), 15 };

c_global static const static_tree_desc static_d_desc = { static_dtree, extra_dbits, 0, 30, 15 };

c_global static const static_tree_desc static_bl_desc = { (const ct_data *)0, extra_blbits, 0, 19, 7 };

#[unproved]
c_fn static unsigned int bi_reverse(unsigned int code, int len) {
  unsigned int res = 0;
  do {
    res |= code & 1;
    code >>= 1, res <<= 1;
  } while (.-len > 0);
  return res >> 1;
}

abbrev «bi_reverse» := sourceTU_fn_bi_reverse

#[unproved]
c_fn static void bi_flush(deflate_state * s) {
  if (s->bi_valid == 16) {
    {
      {
        s->pending_buf[s->pending++] = (Bytef)((uch)((s->bi_buf) & 255));
      }
      ;
      {
        s->pending_buf[s->pending++] = (Bytef)((uch)((ush)(s->bi_buf) >> 8));
      }
      ;
    }
    ;
    s->bi_buf = 0;
    s->bi_valid = 0;
  } else
    if (s->bi_valid >= 8) {
      {
        s->pending_buf[s->pending++] = (Bytef)((Byte)s->bi_buf);
      }
      ;
      s->bi_buf >>= 8;
      s->bi_valid -= 8;
    }
}

abbrev «bi_flush» := sourceTU_fn_bi_flush

#[unproved]
c_fn static void bi_windup(deflate_state * s) {
  if (s->bi_valid > 8) {
    {
      {
        s->pending_buf[s->pending++] = (Bytef)((uch)((s->bi_buf) & 255));
      }
      ;
      {
        s->pending_buf[s->pending++] = (Bytef)((uch)((ush)(s->bi_buf) >> 8));
      }
      ;
    }
    ;
  } else
    if (s->bi_valid > 0) {
      {
        s->pending_buf[s->pending++] = (Bytef)((Byte)s->bi_buf);
      }
      ;
    }
  s->bi_used = ((s->bi_valid - 1) & 7) + 1;
  s->bi_buf = 0;
  s->bi_valid = 0;
}

abbrev «bi_windup» := sourceTU_fn_bi_windup

#[unproved]
c_fn static void gen_codes(ct_data * tree, int max_code, ushf * bl_count) {
  ush next_code[16];
  unsigned int code = 0;
  int bits;
  int n;
  for (bits = 1; bits <= 15; bits++) {
    code = (code + bl_count[bits - 1]) << 1;
    next_code[bits] = (ush)code;
  }
  ;
  ;
  for (n = 0; n <= max_code; n++) {
    int len = tree[n].dl.len;
    if (len == 0)
      continue;
    tree[n].fc.code = (ush)bi_reverse(next_code[len]++, len);
    ;
  }
}

abbrev «gen_codes» := sourceTU_fn_gen_codes

#[unproved]
c_fn static void tr_static_init(void) {
}

abbrev «tr_static_init» := sourceTU_fn_tr_static_init

#[unproved]
c_fn static void init_block(deflate_state * s) {
  int n;
  for (n = 0; n < (256 + 1 + 29); n++)
    s->dyn_ltree[n].fc.freq = 0;
  for (n = 0; n < 30; n++)
    s->dyn_dtree[n].fc.freq = 0;
  for (n = 0; n < 19; n++)
    s->bl_tree[n].fc.freq = 0;
  s->dyn_ltree[256].fc.freq = 1;
  s->opt_len = s->static_len = 0L;
  s->sym_next = s->matches = 0;
}

abbrev «init_block» := sourceTU_fn_init_block

#[unproved]
c_fn void C2L_HIDDEN _tr_init(deflate_state * s) {
  tr_static_init();
  s->l_desc.dyn_tree = s->dyn_ltree;
  s->l_desc.stat_desc = &static_l_desc;
  s->d_desc.dyn_tree = s->dyn_dtree;
  s->d_desc.stat_desc = &static_d_desc;
  s->bl_desc.dyn_tree = s->bl_tree;
  s->bl_desc.stat_desc = &static_bl_desc;
  s->bi_buf = 0;
  s->bi_valid = 0;
  s->bi_used = 0;
  init_block(s);
}

abbrev «_tr_init» := sourceTU_fn__tr_init

#[unproved]
c_fn static void pqdownheap(deflate_state * s, ct_data * tree, int k) {
  int v = s->heap[k];
  int j = k << 1;
  while (j <= s->heap_len) {
    if (j < s->heap_len && (tree[s->heap[j + 1]].fc.freq < tree[s->heap[j]].fc.freq || (tree[s->heap[j + 1]].fc.freq == tree[s->heap[j]].fc.freq && s->depth[s->heap[j + 1]] <= s->depth[s->heap[j]]))) {
      j++;
    }
    if ((tree[v].fc.freq < tree[s->heap[j]].fc.freq || (tree[v].fc.freq == tree[s->heap[j]].fc.freq && s->depth[v] <= s->depth[s->heap[j]])))
      break;
    s->heap[k] = s->heap[j];
    k = j;
    j <<= 1;
  }
  s->heap[k] = v;
}

abbrev «pqdownheap» := sourceTU_fn_pqdownheap

#[unproved]
c_fn static void gen_bitlen(deflate_state * s, tree_desc * desc) {
  ct_data * tree = desc->dyn_tree;
  int max_code = desc->max_code;
  const ct_data * stree = desc->stat_desc->static_tree;
  const intf * extra = desc->stat_desc->extra_bits;
  int base = desc->stat_desc->extra_base;
  int max_length = desc->stat_desc->max_length;
  int h;
  int n;
  int m;
  int bits;
  int xbits;
  ush f;
  int overflow = 0;
  for (bits = 0; bits <= 15; bits++)
    s->bl_count[bits] = 0;
  tree[s->heap[s->heap_max]].dl.len = 0;
  for (h = s->heap_max + 1; h < (2 * (256 + 1 + 29) + 1); h++) {
    n = s->heap[h];
    bits = tree[tree[n].dl.dad].dl.len + 1;
    if (bits > max_length)
      bits = max_length, overflow++;
    tree[n].dl.len = (ush)bits;
    if (n > max_code)
      continue;
    s->bl_count[bits]++;
    xbits = 0;
    if (n >= base)
      xbits = extra[n - base];
    f = tree[n].fc.freq;
    s->opt_len += (ulg)f * (unsigned int)(bits + xbits);
    if (stree)
      s->static_len += (ulg)f * (unsigned int)(stree[n].dl.len + xbits);
  }
  if (overflow == 0)
    return;
  ;
  do {
    bits = max_length - 1;
    while (s->bl_count[bits] == 0)
      bits.-;
    s->bl_count[bits].-;
    s->bl_count[bits + 1] += 2;
    s->bl_count[max_length].-;
    overflow -= 2;
  } while (overflow > 0);
  for (bits = max_length; bits != 0; bits.-) {
    n = s->bl_count[bits];
    while (n != 0) {
      m = s->heap[.-h];
      if (m > max_code)
        continue;
      if ((unsigned int)tree[m].dl.len != (unsigned int)bits) {
        ;
        s->opt_len += ((ulg)bits - tree[m].dl.len) * tree[m].fc.freq;
        tree[m].dl.len = (ush)bits;
      }
      n.-;
    }
  }
}

abbrev «gen_bitlen» := sourceTU_fn_gen_bitlen

#[unproved]
c_fn static void build_tree(deflate_state * s, tree_desc * desc) {
  ct_data * tree = desc->dyn_tree;
  const ct_data * stree = desc->stat_desc->static_tree;
  int elems = desc->stat_desc->elems;
  int n;
  int m;
  int max_code = -1;
  int node;
  s->heap_len = 0, s->heap_max = (2 * (256 + 1 + 29) + 1);
  for (n = 0; n < elems; n++) {
    if (tree[n].fc.freq != 0) {
      s->heap[++(s->heap_len)] = max_code = n;
      s->depth[n] = 0;
    } else {
      tree[n].dl.len = 0;
    }
  }
  while (s->heap_len < 2) {
    node = s->heap[++(s->heap_len)] = (max_code < 2 ? ++max_code : 0);
    tree[node].fc.freq = 1;
    s->depth[node] = 0;
    s->opt_len.-;
    if (stree)
      s->static_len -= stree[node].dl.len;
  }
  desc->max_code = max_code;
  for (n = s->heap_len / 2; n >= 1; n.-)
    pqdownheap(s, tree, n);
  node = elems;
  do {
    {
      n = s->heap[1];
      s->heap[1] = s->heap[s->heap_len.-];
      pqdownheap(s, tree, 1);
    }
    ;
    m = s->heap[1];
    s->heap[.-(s->heap_max)] = n;
    s->heap[.-(s->heap_max)] = m;
    tree[node].fc.freq = tree[n].fc.freq + tree[m].fc.freq;
    s->depth[node] = (uch)((s->depth[n] >= s->depth[m] ? s->depth[n] : s->depth[m]) + 1);
    tree[n].dl.dad = tree[m].dl.dad = (ush)node;
    s->heap[1] = node++;
    pqdownheap(s, tree, 1);
  } while (s->heap_len >= 2);
  s->heap[.-(s->heap_max)] = s->heap[1];
  gen_bitlen(s, (tree_desc *)desc);
  gen_codes((ct_data *)tree, max_code, s->bl_count);
}

abbrev «build_tree» := sourceTU_fn_build_tree

#[unproved]
c_fn static void scan_tree(deflate_state * s, ct_data * tree, int max_code) {
  int n;
  int prevlen = -1;
  int curlen;
  int nextlen = tree[0].dl.len;
  int count = 0;
  int max_count = 7;
  int min_count = 4;
  if (nextlen == 0)
    max_count = 138, min_count = 3;
  tree[max_code + 1].dl.len = (ush)65535;
  for (n = 0; n <= max_code; n++) {
    curlen = nextlen;
    nextlen = tree[n + 1].dl.len;
    if (++count < max_count && curlen == nextlen) {
      continue;
    } else
      if (count < min_count) {
        s->bl_tree[curlen].fc.freq += (ush)count;
      } else
        if (curlen != 0) {
          if (curlen != prevlen)
            s->bl_tree[curlen].fc.freq++;
          s->bl_tree[16].fc.freq++;
        } else
          if (count <= 10) {
            s->bl_tree[17].fc.freq++;
          } else {
            s->bl_tree[18].fc.freq++;
          }
    count = 0;
    prevlen = curlen;
    if (nextlen == 0) {
      max_count = 138, min_count = 3;
    } else
      if (curlen == nextlen) {
        max_count = 6, min_count = 3;
      } else {
        max_count = 7, min_count = 4;
      }
  }
}

abbrev «scan_tree» := sourceTU_fn_scan_tree

#[unproved]
c_fn static void send_tree(deflate_state * s, ct_data * tree, int max_code) {
  int n;
  int prevlen = -1;
  int curlen;
  int nextlen = tree[0].dl.len;
  int count = 0;
  int max_count = 7;
  int min_count = 4;
  if (nextlen == 0)
    max_count = 138, min_count = 3;
  for (n = 0; n <= max_code; n++) {
    curlen = nextlen;
    nextlen = tree[n + 1].dl.len;
    if (++count < max_count && curlen == nextlen) {
      continue;
    } else
      if (count < min_count) {
        do {
          {
            int len = s->bl_tree[curlen].dl.len;
            if (s->bi_valid > (int)16 - len) {
              int val = (int)s->bl_tree[curlen].fc.code;
              s->bi_buf |= (ush)val << s->bi_valid;
              {
                {
                  s->pending_buf[s->pending++] = (Bytef)((uch)((s->bi_buf) & 255));
                }
                ;
                {
                  s->pending_buf[s->pending++] = (Bytef)((uch)((ush)(s->bi_buf) >> 8));
                }
                ;
              }
              ;
              s->bi_buf = (ush)val >> (16 - s->bi_valid);
              s->bi_valid += len - 16;
            } else {
              s->bi_buf |= (ush)(s->bl_tree[curlen].fc.code) << s->bi_valid;
              s->bi_valid += len;
            }
          }
          ;
        } while (.-count != 0);
      } else
        if (curlen != 0) {
          if (curlen != prevlen) {
            {
              int len = s->bl_tree[curlen].dl.len;
              if (s->bi_valid > (int)16 - len) {
                int val = (int)s->bl_tree[curlen].fc.code;
                s->bi_buf |= (ush)val << s->bi_valid;
                {
                  {
                    s->pending_buf[s->pending++] = (Bytef)((uch)((s->bi_buf) & 255));
                  }
                  ;
                  {
                    s->pending_buf[s->pending++] = (Bytef)((uch)((ush)(s->bi_buf) >> 8));
                  }
                  ;
                }
                ;
                s->bi_buf = (ush)val >> (16 - s->bi_valid);
                s->bi_valid += len - 16;
              } else {
                s->bi_buf |= (ush)(s->bl_tree[curlen].fc.code) << s->bi_valid;
                s->bi_valid += len;
              }
            }
            ;
            count.-;
          }
          ;
          {
            int len = s->bl_tree[16].dl.len;
            if (s->bi_valid > (int)16 - len) {
              int val = (int)s->bl_tree[16].fc.code;
              s->bi_buf |= (ush)val << s->bi_valid;
              {
                {
                  s->pending_buf[s->pending++] = (Bytef)((uch)((s->bi_buf) & 255));
                }
                ;
                {
                  s->pending_buf[s->pending++] = (Bytef)((uch)((ush)(s->bi_buf) >> 8));
                }
                ;
              }
              ;
              s->bi_buf = (ush)val >> (16 - s->bi_valid);
              s->bi_valid += len - 16;
            } else {
              s->bi_buf |= (ush)(s->bl_tree[16].fc.code) << s->bi_valid;
              s->bi_valid += len;
            }
          }
          ;
          {
            int len = 2;
            if (s->bi_valid > (int)16 - len) {
              int val = (int)count - 3;
              s->bi_buf |= (ush)val << s->bi_valid;
              {
                {
                  s->pending_buf[s->pending++] = (Bytef)((uch)((s->bi_buf) & 255));
                }
                ;
                {
                  s->pending_buf[s->pending++] = (Bytef)((uch)((ush)(s->bi_buf) >> 8));
                }
                ;
              }
              ;
              s->bi_buf = (ush)val >> (16 - s->bi_valid);
              s->bi_valid += len - 16;
            } else {
              s->bi_buf |= (ush)(count - 3) << s->bi_valid;
              s->bi_valid += len;
            }
          }
          ;
        } else
          if (count <= 10) {
            {
              int len = s->bl_tree[17].dl.len;
              if (s->bi_valid > (int)16 - len) {
                int val = (int)s->bl_tree[17].fc.code;
                s->bi_buf |= (ush)val << s->bi_valid;
                {
                  {
                    s->pending_buf[s->pending++] = (Bytef)((uch)((s->bi_buf) & 255));
                  }
                  ;
                  {
                    s->pending_buf[s->pending++] = (Bytef)((uch)((ush)(s->bi_buf) >> 8));
                  }
                  ;
                }
                ;
                s->bi_buf = (ush)val >> (16 - s->bi_valid);
                s->bi_valid += len - 16;
              } else {
                s->bi_buf |= (ush)(s->bl_tree[17].fc.code) << s->bi_valid;
                s->bi_valid += len;
              }
            }
            ;
            {
              int len = 3;
              if (s->bi_valid > (int)16 - len) {
                int val = (int)count - 3;
                s->bi_buf |= (ush)val << s->bi_valid;
                {
                  {
                    s->pending_buf[s->pending++] = (Bytef)((uch)((s->bi_buf) & 255));
                  }
                  ;
                  {
                    s->pending_buf[s->pending++] = (Bytef)((uch)((ush)(s->bi_buf) >> 8));
                  }
                  ;
                }
                ;
                s->bi_buf = (ush)val >> (16 - s->bi_valid);
                s->bi_valid += len - 16;
              } else {
                s->bi_buf |= (ush)(count - 3) << s->bi_valid;
                s->bi_valid += len;
              }
            }
            ;
          } else {
            {
              int len = s->bl_tree[18].dl.len;
              if (s->bi_valid > (int)16 - len) {
                int val = (int)s->bl_tree[18].fc.code;
                s->bi_buf |= (ush)val << s->bi_valid;
                {
                  {
                    s->pending_buf[s->pending++] = (Bytef)((uch)((s->bi_buf) & 255));
                  }
                  ;
                  {
                    s->pending_buf[s->pending++] = (Bytef)((uch)((ush)(s->bi_buf) >> 8));
                  }
                  ;
                }
                ;
                s->bi_buf = (ush)val >> (16 - s->bi_valid);
                s->bi_valid += len - 16;
              } else {
                s->bi_buf |= (ush)(s->bl_tree[18].fc.code) << s->bi_valid;
                s->bi_valid += len;
              }
            }
            ;
            {
              int len = 7;
              if (s->bi_valid > (int)16 - len) {
                int val = (int)count - 11;
                s->bi_buf |= (ush)val << s->bi_valid;
                {
                  {
                    s->pending_buf[s->pending++] = (Bytef)((uch)((s->bi_buf) & 255));
                  }
                  ;
                  {
                    s->pending_buf[s->pending++] = (Bytef)((uch)((ush)(s->bi_buf) >> 8));
                  }
                  ;
                }
                ;
                s->bi_buf = (ush)val >> (16 - s->bi_valid);
                s->bi_valid += len - 16;
              } else {
                s->bi_buf |= (ush)(count - 11) << s->bi_valid;
                s->bi_valid += len;
              }
            }
            ;
          }
    count = 0;
    prevlen = curlen;
    if (nextlen == 0) {
      max_count = 138, min_count = 3;
    } else
      if (curlen == nextlen) {
        max_count = 6, min_count = 3;
      } else {
        max_count = 7, min_count = 4;
      }
  }
}

abbrev «send_tree» := sourceTU_fn_send_tree

#[unproved]
c_fn static int build_bl_tree(deflate_state * s) {
  int max_blindex;
  scan_tree(s, (ct_data *)s->dyn_ltree, s->l_desc.max_code);
  scan_tree(s, (ct_data *)s->dyn_dtree, s->d_desc.max_code);
  build_tree(s, (tree_desc *)(&(s->bl_desc)));
  for (max_blindex = 19 - 1; max_blindex >= 3; max_blindex.-) {
    if (s->bl_tree[bl_order[max_blindex]].dl.len != 0)
      break;
  }
  s->opt_len += 3 * ((ulg)max_blindex + 1) + 5 + 5 + 4;
  ;
  return max_blindex;
}

abbrev «build_bl_tree» := sourceTU_fn_build_bl_tree

#[unproved]
c_fn static void send_all_trees(deflate_state * s, int lcodes, int dcodes, int blcodes) {
  int rank;
  ;
  ;
  ;
  {
    int len = 5;
    if (s->bi_valid > (int)16 - len) {
      int val = (int)lcodes - 257;
      s->bi_buf |= (ush)val << s->bi_valid;
      {
        {
          s->pending_buf[s->pending++] = (Bytef)((uch)((s->bi_buf) & 255));
        }
        ;
        {
          s->pending_buf[s->pending++] = (Bytef)((uch)((ush)(s->bi_buf) >> 8));
        }
        ;
      }
      ;
      s->bi_buf = (ush)val >> (16 - s->bi_valid);
      s->bi_valid += len - 16;
    } else {
      s->bi_buf |= (ush)(lcodes - 257) << s->bi_valid;
      s->bi_valid += len;
    }
  }
  ;
  {
    int len = 5;
    if (s->bi_valid > (int)16 - len) {
      int val = (int)dcodes - 1;
      s->bi_buf |= (ush)val << s->bi_valid;
      {
        {
          s->pending_buf[s->pending++] = (Bytef)((uch)((s->bi_buf) & 255));
        }
        ;
        {
          s->pending_buf[s->pending++] = (Bytef)((uch)((ush)(s->bi_buf) >> 8));
        }
        ;
      }
      ;
      s->bi_buf = (ush)val >> (16 - s->bi_valid);
      s->bi_valid += len - 16;
    } else {
      s->bi_buf |= (ush)(dcodes - 1) << s->bi_valid;
      s->bi_valid += len;
    }
  }
  ;
  {
    int len = 4;
    if (s->bi_valid > (int)16 - len) {
      int val = (int)blcodes - 4;
      s->bi_buf |= (ush)val << s->bi_valid;
      {
        {
          s->pending_buf[s->pending++] = (Bytef)((uch)((s->bi_buf) & 255));
        }
        ;
        {
          s->pending_buf[s->pending++] = (Bytef)((uch)((ush)(s->bi_buf) >> 8));
        }
        ;
      }
      ;
      s->bi_buf = (ush)val >> (16 - s->bi_valid);
      s->bi_valid += len - 16;
    } else {
      s->bi_buf |= (ush)(blcodes - 4) << s->bi_valid;
      s->bi_valid += len;
    }
  }
  ;
  for (rank = 0; rank < blcodes; rank++) {
    ;
    {
      int len = 3;
      if (s->bi_valid > (int)16 - len) {
        int val = (int)s->bl_tree[bl_order[rank]].dl.len;
        s->bi_buf |= (ush)val << s->bi_valid;
        {
          {
            s->pending_buf[s->pending++] = (Bytef)((uch)((s->bi_buf) & 255));
          }
          ;
          {
            s->pending_buf[s->pending++] = (Bytef)((uch)((ush)(s->bi_buf) >> 8));
          }
          ;
        }
        ;
        s->bi_buf = (ush)val >> (16 - s->bi_valid);
        s->bi_valid += len - 16;
      } else {
        s->bi_buf |= (ush)(s->bl_tree[bl_order[rank]].dl.len) << s->bi_valid;
        s->bi_valid += len;
      }
    }
    ;
  }
  ;
  send_tree(s, (ct_data *)s->dyn_ltree, lcodes - 1);
  ;
  send_tree(s, (ct_data *)s->dyn_dtree, dcodes - 1);
  ;
}

abbrev «send_all_trees» := sourceTU_fn_send_all_trees

#[unproved]
c_fn void C2L_HIDDEN _tr_stored_block(deflate_state * s, charf * buf, ulg stored_len, int last) {
  {
    int len = 3;
    if (s->bi_valid > (int)16 - len) {
      int val = (int)(0 << 1) + last;
      s->bi_buf |= (ush)val << s->bi_valid;
      {
        {
          s->pending_buf[s->pending++] = (Bytef)((uch)((s->bi_buf) & 255));
        }
        ;
        {
          s->pending_buf[s->pending++] = (Bytef)((uch)((ush)(s->bi_buf) >> 8));
        }
        ;
      }
      ;
      s->bi_buf = (ush)val >> (16 - s->bi_valid);
      s->bi_valid += len - 16;
    } else {
      s->bi_buf |= (ush)((0 << 1) + last) << s->bi_valid;
      s->bi_valid += len;
    }
  }
  ;
  bi_windup(s);
  {
    {
      s->pending_buf[s->pending++] = (Bytef)((uch)(((ush)stored_len) & 255));
    }
    ;
    {
      s->pending_buf[s->pending++] = (Bytef)((uch)((ush)((ush)stored_len) >> 8));
    }
    ;
  }
  ;
  {
    {
      s->pending_buf[s->pending++] = (Bytef)((uch)(((ush)~stored_len) & 255));
    }
    ;
    {
      s->pending_buf[s->pending++] = (Bytef)((uch)((ush)((ush)~stored_len) >> 8));
    }
    ;
  }
  ;
  if (stored_len)
    memcpy(s->pending_buf + s->pending, (Bytef *)buf, stored_len);
  s->pending += stored_len;
}

abbrev «_tr_stored_block» := sourceTU_fn__tr_stored_block

#[unproved]
c_fn void C2L_HIDDEN _tr_flush_bits(deflate_state * s) {
  bi_flush(s);
}

abbrev «_tr_flush_bits» := sourceTU_fn__tr_flush_bits

#[unproved]
c_fn void C2L_HIDDEN _tr_align(deflate_state * s) {
  {
    int len = 3;
    if (s->bi_valid > (int)16 - len) {
      int val = (int)1 << 1;
      s->bi_buf |= (ush)val << s->bi_valid;
      {
        {
          s->pending_buf[s->pending++] = (Bytef)((uch)((s->bi_buf) & 255));
        }
        ;
        {
          s->pending_buf[s->pending++] = (Bytef)((uch)((ush)(s->bi_buf) >> 8));
        }
        ;
      }
      ;
      s->bi_buf = (ush)val >> (16 - s->bi_valid);
      s->bi_valid += len - 16;
    } else {
      s->bi_buf |= (ush)(1 << 1) << s->bi_valid;
      s->bi_valid += len;
    }
  }
  ;
  {
    int len = static_ltree[256].dl.len;
    if (s->bi_valid > (int)16 - len) {
      int val = (int)static_ltree[256].fc.code;
      s->bi_buf |= (ush)val << s->bi_valid;
      {
        {
          s->pending_buf[s->pending++] = (Bytef)((uch)((s->bi_buf) & 255));
        }
        ;
        {
          s->pending_buf[s->pending++] = (Bytef)((uch)((ush)(s->bi_buf) >> 8));
        }
        ;
      }
      ;
      s->bi_buf = (ush)val >> (16 - s->bi_valid);
      s->bi_valid += len - 16;
    } else {
      s->bi_buf |= (ush)(static_ltree[256].fc.code) << s->bi_valid;
      s->bi_valid += len;
    }
  }
  ;
  bi_flush(s);
}

abbrev «_tr_align» := sourceTU_fn__tr_align

#[unproved]
c_fn static void compress_block(deflate_state * s, const ct_data * ltree, const ct_data * dtree) {
  unsigned int dist;
  int lc;
  unsigned int sx = 0;
  unsigned int code;
  int extra;
  if (s->sym_next != 0)
    do {
      dist = s->sym_buf[sx++] & 255;
      dist += (unsigned int)(s->sym_buf[sx++] & 255) << 8;
      lc = s->sym_buf[sx++];
      if (dist == 0) {
        {
          int len = ltree[lc].dl.len;
          if (s->bi_valid > (int)16 - len) {
            int val = (int)ltree[lc].fc.code;
            s->bi_buf |= (ush)val << s->bi_valid;
            {
              {
                s->pending_buf[s->pending++] = (Bytef)((uch)((s->bi_buf) & 255));
              }
              ;
              {
                s->pending_buf[s->pending++] = (Bytef)((uch)((ush)(s->bi_buf) >> 8));
              }
              ;
            }
            ;
            s->bi_buf = (ush)val >> (16 - s->bi_valid);
            s->bi_valid += len - 16;
          } else {
            s->bi_buf |= (ush)(ltree[lc].fc.code) << s->bi_valid;
            s->bi_valid += len;
          }
        }
        ;
        ;
      } else {
        code = _length_code[lc];
        {
          int len = ltree[code + 256 + 1].dl.len;
          if (s->bi_valid > (int)16 - len) {
            int val = (int)ltree[code + 256 + 1].fc.code;
            s->bi_buf |= (ush)val << s->bi_valid;
            {
              {
                s->pending_buf[s->pending++] = (Bytef)((uch)((s->bi_buf) & 255));
              }
              ;
              {
                s->pending_buf[s->pending++] = (Bytef)((uch)((ush)(s->bi_buf) >> 8));
              }
              ;
            }
            ;
            s->bi_buf = (ush)val >> (16 - s->bi_valid);
            s->bi_valid += len - 16;
          } else {
            s->bi_buf |= (ush)(ltree[code + 256 + 1].fc.code) << s->bi_valid;
            s->bi_valid += len;
          }
        }
        ;
        extra = extra_lbits[code];
        if (extra != 0) {
          lc -= base_length[code];
          {
            int len = extra;
            if (s->bi_valid > (int)16 - len) {
              int val = (int)lc;
              s->bi_buf |= (ush)val << s->bi_valid;
              {
                {
                  s->pending_buf[s->pending++] = (Bytef)((uch)((s->bi_buf) & 255));
                }
                ;
                {
                  s->pending_buf[s->pending++] = (Bytef)((uch)((ush)(s->bi_buf) >> 8));
                }
                ;
              }
              ;
              s->bi_buf = (ush)val >> (16 - s->bi_valid);
              s->bi_valid += len - 16;
            } else {
              s->bi_buf |= (ush)(lc) << s->bi_valid;
              s->bi_valid += len;
            }
          }
          ;
        }
        dist.-;
        code = ((dist) < 256 ? _dist_code[dist] : _dist_code[256 + ((dist) >> 7)]);
        ;
        {
          int len = dtree[code].dl.len;
          if (s->bi_valid > (int)16 - len) {
            int val = (int)dtree[code].fc.code;
            s->bi_buf |= (ush)val << s->bi_valid;
            {
              {
                s->pending_buf[s->pending++] = (Bytef)((uch)((s->bi_buf) & 255));
              }
              ;
              {
                s->pending_buf[s->pending++] = (Bytef)((uch)((ush)(s->bi_buf) >> 8));
              }
              ;
            }
            ;
            s->bi_buf = (ush)val >> (16 - s->bi_valid);
            s->bi_valid += len - 16;
          } else {
            s->bi_buf |= (ush)(dtree[code].fc.code) << s->bi_valid;
            s->bi_valid += len;
          }
        }
        ;
        extra = extra_dbits[code];
        if (extra != 0) {
          dist -= (unsigned int)base_dist[code];
          {
            int len = extra;
            if (s->bi_valid > (int)16 - len) {
              int val = (int)(int)dist;
              s->bi_buf |= (ush)val << s->bi_valid;
              {
                {
                  s->pending_buf[s->pending++] = (Bytef)((uch)((s->bi_buf) & 255));
                }
                ;
                {
                  s->pending_buf[s->pending++] = (Bytef)((uch)((ush)(s->bi_buf) >> 8));
                }
                ;
              }
              ;
              s->bi_buf = (ush)val >> (16 - s->bi_valid);
              s->bi_valid += len - 16;
            } else {
              s->bi_buf |= (ush)((int)dist) << s->bi_valid;
              s->bi_valid += len;
            }
          }
          ;
        }
      }
      ;
    } while (sx < s->sym_next);
  {
    int len = ltree[256].dl.len;
    if (s->bi_valid > (int)16 - len) {
      int val = (int)ltree[256].fc.code;
      s->bi_buf |= (ush)val << s->bi_valid;
      {
        {
          s->pending_buf[s->pending++] = (Bytef)((uch)((s->bi_buf) & 255));
        }
        ;
        {
          s->pending_buf[s->pending++] = (Bytef)((uch)((ush)(s->bi_buf) >> 8));
        }
        ;
      }
      ;
      s->bi_buf = (ush)val >> (16 - s->bi_valid);
      s->bi_valid += len - 16;
    } else {
      s->bi_buf |= (ush)(ltree[256].fc.code) << s->bi_valid;
      s->bi_valid += len;
    }
  }
  ;
}

abbrev «compress_block» := sourceTU_fn_compress_block

#[unproved]
c_fn static int detect_data_type(deflate_state * s) {
  unsigned long block_mask = 4093624447UL;
  int n;
  for (n = 0; n <= 31; n++, block_mask >>= 1)
    if ((block_mask & 1) && (s->dyn_ltree[n].fc.freq != 0))
      return 0;
  if (s->dyn_ltree[9].fc.freq != 0 || s->dyn_ltree[10].fc.freq != 0 || s->dyn_ltree[13].fc.freq != 0)
    return 1;
  for (n = 32; n < 256; n++)
    if (s->dyn_ltree[n].fc.freq != 0)
      return 1;
  return 0;
}

abbrev «detect_data_type» := sourceTU_fn_detect_data_type

#[unproved]
c_fn void C2L_HIDDEN _tr_flush_block(deflate_state * s, charf * buf, ulg stored_len, int last) {
  ulg opt_lenb;
  ulg static_lenb;
  int max_blindex = 0;
  if (s->level > 0) {
    if (s->strm->data_type == 2)
      s->strm->data_type = detect_data_type(s);
    build_tree(s, (tree_desc *)(&(s->l_desc)));
    ;
    build_tree(s, (tree_desc *)(&(s->d_desc)));
    ;
    max_blindex = build_bl_tree(s);
    opt_lenb = (s->opt_len + 3 + 7) >> 3;
    static_lenb = (s->static_len + 3 + 7) >> 3;
    ;
    if (static_lenb <= opt_lenb || s->strategy == 4)
      opt_lenb = static_lenb;
  } else {
    ;
    opt_lenb = static_lenb = stored_len + 5;
  }
  if (stored_len + 4 <= opt_lenb && buf != (char *)0) {
    _tr_stored_block(s, buf, stored_len, last);
  } else
    if (static_lenb == opt_lenb) {
      {
        int len = 3;
        if (s->bi_valid > (int)16 - len) {
          int val = (int)(1 << 1) + last;
          s->bi_buf |= (ush)val << s->bi_valid;
          {
            {
              s->pending_buf[s->pending++] = (Bytef)((uch)((s->bi_buf) & 255));
            }
            ;
            {
              s->pending_buf[s->pending++] = (Bytef)((uch)((ush)(s->bi_buf) >> 8));
            }
            ;
          }
          ;
          s->bi_buf = (ush)val >> (16 - s->bi_valid);
          s->bi_valid += len - 16;
        } else {
          s->bi_buf |= (ush)((1 << 1) + last) << s->bi_valid;
          s->bi_valid += len;
        }
      }
      ;
      compress_block(s, (const ct_data *)static_ltree, (const ct_data *)static_dtree);
    } else {
      {
        int len = 3;
        if (s->bi_valid > (int)16 - len) {
          int val = (int)(2 << 1) + last;
          s->bi_buf |= (ush)val << s->bi_valid;
          {
            {
              s->pending_buf[s->pending++] = (Bytef)((uch)((s->bi_buf) & 255));
            }
            ;
            {
              s->pending_buf[s->pending++] = (Bytef)((uch)((ush)(s->bi_buf) >> 8));
            }
            ;
          }
          ;
          s->bi_buf = (ush)val >> (16 - s->bi_valid);
          s->bi_valid += len - 16;
        } else {
          s->bi_buf |= (ush)((2 << 1) + last) << s->bi_valid;
          s->bi_valid += len;
        }
      }
      ;
      send_all_trees(s, s->l_desc.max_code + 1, s->d_desc.max_code + 1, max_blindex + 1);
      compress_block(s, (const ct_data *)s->dyn_ltree, (const ct_data *)s->dyn_dtree);
    }
  ;
  init_block(s);
  if (last) {
    bi_windup(s);
  }
  ;
}

abbrev «_tr_flush_block» := sourceTU_fn__tr_flush_block

#[unproved]
c_fn int C2L_HIDDEN _tr_tally(deflate_state * s, unsigned int dist, unsigned int lc) {
  s->sym_buf[s->sym_next++] = (uch)dist;
  s->sym_buf[s->sym_next++] = (uch)(dist >> 8);
  s->sym_buf[s->sym_next++] = (uch)lc;
  if (dist == 0) {
    s->dyn_ltree[lc].fc.freq++;
  } else {
    s->matches++;
    dist.-;
    ;
    s->dyn_ltree[_length_code[lc] + 256 + 1].fc.freq++;
    s->dyn_dtree[((dist) < 256 ? _dist_code[dist] : _dist_code[256 + ((dist) >> 7)])].fc.freq++;
  }
  return (s->sym_next == s->sym_end);
}

abbrev «_tr_tally» := sourceTU_fn__tr_tally

c_tu_end sourceTU

end Zlib.Code.Trees
