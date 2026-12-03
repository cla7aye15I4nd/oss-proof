import C99.DSL

set_option maxRecDepth 2000000
set_option maxHeartbeats 0

namespace OpenLDAP.Liblber.Decode

open C99

c_tu_begin sourceTU "libraries/liblber/decode.c"

c_include "stdarg.h"


c_typedef long ptrdiff_t;

c_typedef unsigned long size_t;

c_pp "extern void __assert_fail(const char *, const char *, unsigned int, const char *) __attribute__((nothrow, cold, noreturn));"
c_proto extern void __assert_fail(const char * __assertion, const char * __file, unsigned int __line, const char * __function);

c_fwd struct __va_list_tag;

c_pp "extern int sprintf(char *restrict, const char *restrict, ...) __attribute__((nothrow));"
c_proto extern int sprintf(char * __s, const char * __format, ...);

c_pp "extern void * memcpy(void *restrict, const void *restrict, size_t) __attribute__((nothrow, nonnull(1, 2)));"
c_proto extern void * memcpy(void * __dest, const void * __src, size_t __n);

c_pp "extern void * memchr(const void *, int, size_t) __attribute__((nothrow, pure, nonnull(1)));"
c_proto extern void * memchr(const void * __s, int __c, size_t __n);

c_typedef int ber_int_t;

c_typedef unsigned long ber_tag_t;

c_typedef unsigned long ber_len_t;

c_fwd struct berelement;

c_typedef struct berelement BerElement;

c_struct berval {
  ber_len_t bv_len;
  char * bv_val;
};

c_typedef struct berval BerValue;

c_typedef BerValue * BerVarray;

c_typedef int (*BERDecodeCallback)(BerElement *, void *, int);

c_proto extern ber_tag_t ber_get_tag(BerElement * ber);

c_proto extern ber_tag_t ber_skip_tag(BerElement * ber, ber_len_t * len);

c_proto extern ber_tag_t ber_peek_tag(BerElement * ber, ber_len_t * len);

c_proto extern ber_tag_t ber_skip_raw(BerElement * ber, struct berval * bv);

c_proto extern ber_tag_t ber_skip_element(BerElement * ber, struct berval * bv);

c_proto extern ber_tag_t ber_peek_element(const BerElement * ber, struct berval * bv);

c_proto extern ber_tag_t ber_get_int(BerElement * ber, ber_int_t * num);

c_proto extern ber_tag_t ber_get_enum(BerElement * ber, ber_int_t * num);

c_proto extern int ber_decode_int(const struct berval * bv, ber_int_t * num);

c_proto extern ber_tag_t ber_get_stringb(BerElement * ber, char * buf, ber_len_t * len);

c_proto extern ber_tag_t ber_get_stringbv(BerElement * ber, struct berval * bv, int options);

c_proto extern ber_tag_t ber_get_stringa(BerElement * ber, char * * buf);

c_proto extern ber_tag_t ber_get_stringal(BerElement * ber, struct berval * * bv);

c_proto extern ber_tag_t ber_get_bitstringa(BerElement * ber, char * * buf, ber_len_t * len);

c_proto extern ber_tag_t ber_get_null(BerElement * ber);

c_proto extern ber_tag_t ber_get_boolean(BerElement * ber, ber_int_t * boolval);

c_proto extern ber_tag_t ber_first_element(BerElement * ber, ber_len_t * len, char * * last);

c_proto extern ber_tag_t ber_next_element(BerElement * ber, ber_len_t * len, const char * last);

c_proto extern ber_tag_t ber_scanf(BerElement * ber, const char * fmt, ...);

c_proto extern int ber_decode_oid(struct berval * in, struct berval * out);

c_proto extern int ber_pvt_log_printf(int errlvl, int loglvl, const char * fmt, ...);

c_proto extern void * ber_memalloc_x(ber_len_t s, void * ctx);

c_proto extern void ber_memfree_x(void * p, void * ctx);

c_proto extern void ber_memvfree_x(void * * vector, void * ctx);

c_proto extern void ber_bvfree_x(struct berval * bv, void * ctx);

c_proto extern void ber_bvecfree_x(struct berval * * bv, void * ctx);

c_proto extern void ber_bvarray_free_x(BerVarray p, void * ctx);

c_struct lber_options {
  short lbo_valid;
  unsigned short lbo_options;
  int lbo_debug;
};

c_struct berelement {
  struct lber_options ber_opts;
  ber_tag_t ber_tag;
  ber_len_t ber_len;
  ber_tag_t ber_usertag;
  char * ber_buf;
  char * ber_ptr;
  char * ber_end;
  char * ber_sos_ptr;
  char * ber_rwptr;
  void * ber_memctx;
};

c_proto extern int ber_log_dump(int errlvl, int loglvl, BerElement * ber, int inout);

c_fn int ber_decode_oid(BerValue * in, BerValue * out) {
  const unsigned char * der;
  unsigned long val;
  unsigned int val1;
  ber_len_t i;
  char * ptr;
  ((void)(sizeof(((in != ((void *)0)) ? 1 : 0))), __c_stmt_expr({ if (in != ((void *)0)) { } else __assert_fail("in != NULL", "decode.c", 53, __PRETTY_FUNCTION__); }));
  ((void)(sizeof(((out != ((void *)0)) ? 1 : 0))), __c_stmt_expr({ if (out != ((void *)0)) { } else __assert_fail("out != NULL", "decode.c", 54, __PRETTY_FUNCTION__); }));
  if (!out->bv_val || (out->bv_len + 3) / 4 <= in->bv_len)
    return -1;
  ptr = ((void *)0);
  der = (unsigned char *)in->bv_val;
  val = 0;
  for (i = 0; i < in->bv_len; i++) {
    val |= der[i] & 127;
    if (!(der[i] & 128)) {
      if (ptr == ((void *)0)) {
        ptr = out->bv_val;
        val1 = (val < 80 ? val / 40 : 2);
        val -= val1 * 40;
        ptr += sprintf(ptr, "%u", val1);
      }
      ptr += sprintf(ptr, ".%lu", val);
      val = 0;
    } else
      if (val - 1UL < ((unsigned long)-1 - 128) >> 7) {
        val <<= 7;
      } else {
        return -1;
      }
  }
  if (ptr == ((void *)0) || val != 0)
    return -1;
  out->bv_len = ptr - out->bv_val;
  return 0;
}

c_fn static ber_tag_t ber_tag_and_rest(const BerElement * ber, struct berval * bv) {
  ber_tag_t tag;
  ptrdiff_t rest;
  unsigned char * ptr;
  ((void)(sizeof(((ber != ((void *)0)) ? 1 : 0))), __c_stmt_expr({ if (ber != ((void *)0)) { } else __assert_fail("ber != NULL", "decode.c", 97, __PRETTY_FUNCTION__); }));
  ((void)(sizeof(((((ber)->ber_opts.lbo_valid == 2)) ? 1 : 0))), __c_stmt_expr({ if ((ber)->ber_opts.lbo_valid == 2) { } else __assert_fail("LBER_VALID( ber )", "decode.c", 98, __PRETTY_FUNCTION__); }));
  ptr = (unsigned char *)ber->ber_ptr;
  rest = (unsigned char *)ber->ber_end - ptr;
  if (rest <= 0) {
    goto fail;
  }
  tag = ber->ber_tag;
  if ((char *)ptr == ber->ber_buf) {
    tag = *ptr;
  }
  ptr++;
  rest.-;
  if ((tag & ((ber_tag_t)31U)) != ((ber_tag_t)31U)) {
    goto done;
  }
  do {
    if (rest <= 0) {
      break;
    }
    tag <<= 8;
    tag |= *ptr++ & 255U;
    rest.-;
    if (!(tag & ((ber_tag_t)128U))) {
      goto done;
    }
  } while (tag <= (ber_tag_t)-1 / 256);
  fail:
  tag = ((ber_tag_t)-1);
  done:
  bv->bv_len = rest;
  bv->bv_val = (char *)ptr;
  return tag;
}

c_fn ber_tag_t ber_get_tag(BerElement * ber) {
  struct berval bv;
  ber_tag_t tag = ber_tag_and_rest(ber, &bv);
  ber->ber_ptr = bv.bv_val;
  return tag;
}

c_fn ber_tag_t ber_peek_element(const BerElement * ber, struct berval * bv) {
  ber_tag_t tag;
  ber_len_t len;
  ber_len_t rest;
  unsigned int i;
  unsigned char * ptr;
  ((void)(sizeof(((bv != ((void *)0)) ? 1 : 0))), __c_stmt_expr({ if (bv != ((void *)0)) { } else __assert_fail("bv != NULL", "decode.c", 159, __PRETTY_FUNCTION__); }));
  len = 0;
  tag = ber_tag_and_rest(ber, bv);
  rest = bv->bv_len;
  ptr = (unsigned char *)bv->bv_val;
  if (tag == ((ber_tag_t)-1) || rest == 0) {
    goto fail;
  }
  len = *ptr++;
  rest.-;
  if (len & 128U) {
    len &= 127U;
    if (len - 1U > (sizeof(ber_len_t)) - 1U || rest < len) {
      goto fail;
    }
    rest -= len;
    i = len;
    for (len = *ptr++ & 255U; .-i; len |= *ptr++ & 255U) {
      len <<= 8;
    }
  }
  if (len > rest) {
    fail:
    tag = ((ber_tag_t)-1);
  }
  bv->bv_len = len;
  bv->bv_val = (char *)ptr;
  return tag;
}

c_fn ber_tag_t ber_skip_element(BerElement * ber, struct berval * bv) {
  ber_tag_t tag = ber_peek_element(ber, bv);
  if (tag != ((ber_tag_t)-1)) {
    ber->ber_ptr = bv->bv_val + bv->bv_len;
    ber->ber_tag = (ber->ber_ptr < ber->ber_end) ? *(unsigned char *)ber->ber_ptr : ((ber_tag_t)-1);
  }
  return tag;
}

c_fn ber_tag_t ber_skip_raw(BerElement * ber, struct berval * bv) {
  char * val = ber->ber_ptr;
  ber_tag_t tag = ber_skip_element(ber, bv);
  if (tag != ((ber_tag_t)-1)) {
    bv->bv_len += bv->bv_val - val;
    bv->bv_val = val;
  }
  return tag;
}

c_fn ber_tag_t ber_peek_tag(BerElement * ber, ber_len_t * len) {
  struct berval bv;
  ber_tag_t tag = ber_peek_element(ber, &bv);
  *len = bv.bv_len;
  return tag;
}

c_fn ber_tag_t ber_skip_tag(BerElement * ber, ber_len_t * lenp) {
  struct berval bv;
  ber_tag_t tag = ber_peek_element(ber, &bv);
  if (tag != ((ber_tag_t)-1)) {
    ber->ber_ptr = bv.bv_val;
    ber->ber_tag = (ber->ber_ptr < ber->ber_end) ? *(unsigned char *)ber->ber_ptr : ((ber_tag_t)-1);
  }
  *lenp = bv.bv_len;
  return tag;
}

c_fn ber_tag_t ber_get_int(BerElement * ber, ber_int_t * num) {
  struct berval bv;
  ber_tag_t tag = ber_skip_element(ber, &bv);
  if (tag == ((ber_tag_t)-1)) {
    return tag;
  }
  return ber_decode_int(&bv, num) ? ((ber_tag_t)-1) : tag;
}

c_fn int ber_decode_int(const struct berval * bv, ber_int_t * num) {
  ber_len_t len = bv->bv_len;
  if (len > (sizeof(ber_int_t)))
    return -1;
  ((void)(sizeof(((num != ((void *)0)) ? 1 : 0))), __c_stmt_expr({ if (num != ((void *)0)) { } else __assert_fail("num != NULL", "decode.c", 309, __PRETTY_FUNCTION__); }));
  if (len) {
    unsigned char * buf = (unsigned char *)bv->bv_val;
    ber_len_t i;
    ber_int_t netnum = buf[0] & 255;
    netnum = (netnum ^ 128) - 128;
    for (i = 1; i < len; i++) {
      netnum = ((unsigned int)netnum << 8) | buf[i];
    }
    *num = netnum;
  } else {
    *num = 0;
  }
  return 0;
}

c_fn ber_tag_t ber_get_enum(BerElement * ber, ber_int_t * num) {
  return ber_get_int(ber, num);
}

c_fn ber_tag_t ber_get_stringb(BerElement * ber, char * buf, ber_len_t * len) {
  struct berval bv;
  ber_tag_t tag;
  if ((tag = ber_skip_element(ber, &bv)) == ((ber_tag_t)-1)) {
    return ((ber_tag_t)-1);
  }
  if (bv.bv_len >= *len) {
    return ((ber_tag_t)-1);
  }
  memcpy(buf, bv.bv_val, bv.bv_len);
  buf[bv.bv_len] = '\x00';
  *len = bv.bv_len;
  return tag;
}

c_enum bgbvc { ChArray, BvArray, BvVec, BvOff };

c_struct bgbvr {
  const enum bgbvc choice;
  const int option;
  ber_len_t siz;
  ber_len_t off;
  void * result;
};

c_typedef struct bgbvr bgbvr;

c_fwd union stringbvl_u;

c_union stringbvl_u {
  char * * ca;
  BerVarray ba;
  struct berval * * bv;
  char * bo;
};

c_fn static ber_tag_t ber_get_stringbvl(BerElement * ber, bgbvr * b) {
  int i = 0;
  int n;
  ber_tag_t tag;
  ber_len_t tot_size = 0;
  ber_len_t siz = b->siz;
  char * last;
  char * orig;
  struct berval bv;
  struct berval * bvp = ((void *)0);
  union stringbvl_u res;
  tag = ber_skip_tag(ber, &bv.bv_len);
  if (tag != ((ber_tag_t)-1)) {
    tag = 0;
    orig = ber->ber_ptr;
    last = orig + bv.bv_len;
    for (; ber->ber_ptr < last; i++, tot_size += siz) {
      if (ber_skip_element(ber, &bv) == ((ber_tag_t)-1))
        break;
    }
    if (ber->ber_ptr != last) {
      i = 0;
      tag = ((ber_tag_t)-1);
    }
    ber->ber_ptr = orig;
    ber->ber_tag = (orig < ber->ber_end) ? *(unsigned char *)orig : ((ber_tag_t)-1);
  }
  b->siz = i;
  if (i == 0) {
    return tag;
  }
  b->result = ber_memalloc_x(tot_size + siz, ber->ber_memctx);
  if (b->result == ((void *)0)) {
    return ((ber_tag_t)-1);
  }
  switch (b->choice) {
  case ChArray:
    res.ca = b->result;
  res.ca[i] = ((void *)0);
  break;
  case BvArray:
    res.ba = b->result;
  res.ba[i].bv_val = ((void *)0);
  break;
  case BvVec:
    res.bv = b->result;
  res.bv[i] = ((void *)0);
  break;
  case BvOff:
    res.bo = (char *)b->result + b->off;
  ((struct berval *)(res.bo + tot_size))->bv_val = ((void *)0);
  tot_size = 0;
  break;
  }
  n = 0;
  do {
    tag = ber_get_stringbv(ber, &bv, b->option);
    if (tag == ((ber_tag_t)-1)) {
      goto failed;
    }
    switch (b->choice) {
    case ChArray:
      res.ca[n] = bv.bv_val;
    break;
    case BvArray:
      res.ba[n] = bv;
    break;
    case BvVec:
      bvp = ber_memalloc_x((sizeof(struct berval)), ber->ber_memctx);
    if (!bvp) {
      ber_memfree_x(bv.bv_val, ber->ber_memctx);
      goto failed;
    }
    res.bv[n] = bvp;
    *bvp = bv;
    break;
    case BvOff:
      *(struct berval *)(res.bo + tot_size) = bv;
    tot_size += siz;
    break;
    }
  } while (++n < i);
  return tag;
  failed:
  if (b->choice != BvOff) {
    while (.-n >= 0) {
      switch (b->choice) {
      case ChArray:
        ber_memfree_x(res.ca[n], ber->ber_memctx);
      break;
      case BvArray:
        ber_memfree_x(res.ba[n].bv_val, ber->ber_memctx);
      break;
      case BvVec:
        ber_memfree_x(res.bv[n]->bv_val, ber->ber_memctx);
      ber_memfree_x(res.bv[n], ber->ber_memctx);
      break;
      default:
        break;
      }
    }
  }
  ber_memfree_x(b->result, ber->ber_memctx);
  b->result = ((void *)0);
  return ((ber_tag_t)-1);
}

c_fn ber_tag_t ber_get_stringbv(BerElement * ber, struct berval * bv, int option) {
  ber_tag_t tag;
  char * data;
  tag = ber_skip_element(ber, bv);
  if (tag == ((ber_tag_t)-1) || ((option & 4) && bv->bv_len && memchr(bv->bv_val, 0, bv->bv_len - 1))) {
    bv->bv_val = ((void *)0);
    return ((ber_tag_t)-1);
  }
  data = bv->bv_val;
  if (option & 1) {
    bv->bv_val = (char *)ber_memalloc_x(bv->bv_len + 1, ber->ber_memctx);
    if (bv->bv_val == ((void *)0)) {
      return ((ber_tag_t)-1);
    }
    if (bv->bv_len != 0) {
      memcpy(bv->bv_val, data, bv->bv_len);
    }
    data = bv->bv_val;
  }
  if (!(option & 2) && ((option & 1) || data + bv->bv_len < ber->ber_end))
    data[bv->bv_len] = '\x00';
  return tag;
}

c_fn ber_tag_t ber_get_stringbv_null(BerElement * ber, struct berval * bv, int option) {
  ber_tag_t tag;
  char * data;
  tag = ber_skip_element(ber, bv);
  if (tag == ((ber_tag_t)-1) || bv->bv_len == 0) {
    bv->bv_val = ((void *)0);
    return tag;
  }
  if ((option & 4) && memchr(bv->bv_val, 0, bv->bv_len - 1)) {
    bv->bv_val = ((void *)0);
    return ((ber_tag_t)-1);
  }
  data = bv->bv_val;
  if (option & 1) {
    bv->bv_val = (char *)ber_memalloc_x(bv->bv_len + 1, ber->ber_memctx);
    if (bv->bv_val == ((void *)0)) {
      return ((ber_tag_t)-1);
    }
    memcpy(bv->bv_val, data, bv->bv_len);
    data = bv->bv_val;
  }
  if (!(option & 2) && ((option & 1) || data + bv->bv_len < ber->ber_end))
    data[bv->bv_len] = '\x00';
  return tag;
}

c_fn ber_tag_t ber_get_stringa(BerElement * ber, char * * buf) {
  BerValue bv;
  ber_tag_t tag;
  ((void)(sizeof(((buf != ((void *)0)) ? 1 : 0))), __c_stmt_expr({ if (buf != ((void *)0)) { } else __assert_fail("buf != NULL", "decode.c", 586, __PRETTY_FUNCTION__); }));
  tag = ber_get_stringbv(ber, &bv, 1 | 4);
  *buf = bv.bv_val;
  return tag;
}

c_fn ber_tag_t ber_get_stringa_null(BerElement * ber, char * * buf) {
  BerValue bv;
  ber_tag_t tag;
  ((void)(sizeof(((buf != ((void *)0)) ? 1 : 0))), __c_stmt_expr({ if (buf != ((void *)0)) { } else __assert_fail("buf != NULL", "decode.c", 600, __PRETTY_FUNCTION__); }));
  tag = ber_get_stringbv_null(ber, &bv, 1 | 4);
  *buf = bv.bv_val;
  return tag;
}

c_fn ber_tag_t ber_get_stringal(BerElement * ber, struct berval * * bv) {
  ber_tag_t tag;
  ((void)(sizeof(((ber != ((void *)0)) ? 1 : 0))), __c_stmt_expr({ if (ber != ((void *)0)) { } else __assert_fail("ber != NULL", "decode.c", 613, __PRETTY_FUNCTION__); }));
  ((void)(sizeof(((bv != ((void *)0)) ? 1 : 0))), __c_stmt_expr({ if (bv != ((void *)0)) { } else __assert_fail("bv != NULL", "decode.c", 614, __PRETTY_FUNCTION__); }));
  *bv = (struct berval *)ber_memalloc_x((sizeof(struct berval)), ber->ber_memctx);
  if (*bv == ((void *)0)) {
    return ((ber_tag_t)-1);
  }
  tag = ber_get_stringbv(ber, *bv, 1);
  if (tag == ((ber_tag_t)-1)) {
    ber_memfree_x(*bv, ber->ber_memctx);
    *bv = ((void *)0);
  }
  return tag;
}

c_fn ber_tag_t ber_get_bitstringa(BerElement * ber, char * * buf, ber_len_t * blen) {
  ber_tag_t tag;
  struct berval data;
  unsigned char unusedbits;
  ((void)(sizeof(((buf != ((void *)0)) ? 1 : 0))), __c_stmt_expr({ if (buf != ((void *)0)) { } else __assert_fail("buf != NULL", "decode.c", 640, __PRETTY_FUNCTION__); }));
  ((void)(sizeof(((blen != ((void *)0)) ? 1 : 0))), __c_stmt_expr({ if (blen != ((void *)0)) { } else __assert_fail("blen != NULL", "decode.c", 641, __PRETTY_FUNCTION__); }));
  if ((tag = ber_skip_element(ber, &data)) == ((ber_tag_t)-1)) {
    goto fail;
  }
  if (.-data.bv_len > (ber_len_t)-1 / 8) {
    goto fail;
  }
  unusedbits = *(unsigned char *)data.bv_val++;
  if (unusedbits > 7) {
    goto fail;
  }
  if (memchr(data.bv_val, 0, data.bv_len)) {
    goto fail;
  }
  *buf = (char *)ber_memalloc_x(data.bv_len, ber->ber_memctx);
  if (*buf == ((void *)0)) {
    return ((ber_tag_t)-1);
  }
  memcpy(*buf, data.bv_val, data.bv_len);
  *blen = data.bv_len * 8 - unusedbits;
  return tag;
  fail:
  *buf = ((void *)0);
  return ((ber_tag_t)-1);
}

c_fn ber_tag_t ber_get_null(BerElement * ber) {
  ber_len_t len;
  ber_tag_t tag = ber_skip_tag(ber, &len);
  return (len == 0 ? tag : ((ber_tag_t)-1));
}

c_fn ber_tag_t ber_get_boolean(BerElement * ber, ber_int_t * boolval) {
  return ber_get_int(ber, boolval);
}

c_fn ber_tag_t ber_first_element(BerElement * ber, ber_len_t * len, char * * last) {
  ((void)(sizeof(((last != ((void *)0)) ? 1 : 0))), __c_stmt_expr({ if (last != ((void *)0)) { } else __assert_fail("last != NULL", "decode.c", 696, __PRETTY_FUNCTION__); }));
  if (ber_skip_tag(ber, len) == ((ber_tag_t)-1)) {
    *last = ((void *)0);
    return ((ber_tag_t)-1);
  }
  *last = ber->ber_ptr + *len;
  if (*len == 0) {
    return ((ber_tag_t)-1);
  }
  return ber_peek_tag(ber, len);
}

c_fn ber_tag_t ber_next_element(BerElement * ber, ber_len_t * len, const char * last) {
  ((void)(sizeof(((ber != ((void *)0)) ? 1 : 0))), __c_stmt_expr({ if (ber != ((void *)0)) { } else __assert_fail("ber != NULL", "decode.c", 719, __PRETTY_FUNCTION__); }));
  ((void)(sizeof(((last != ((void *)0)) ? 1 : 0))), __c_stmt_expr({ if (last != ((void *)0)) { } else __assert_fail("last != NULL", "decode.c", 720, __PRETTY_FUNCTION__); }));
  ((void)(sizeof(((((ber)->ber_opts.lbo_valid == 2)) ? 1 : 0))), __c_stmt_expr({ if ((ber)->ber_opts.lbo_valid == 2) { } else __assert_fail("LBER_VALID( ber )", "decode.c", 721, __PRETTY_FUNCTION__); }));
  if (ber->ber_ptr >= last) {
    return ((ber_tag_t)-1);
  }
  return ber_peek_tag(ber, len);
}

c_fn ber_tag_t ber_scanf(BerElement * ber, const char * fmt, ...) {
  va_list ap;
  const char * fmt_reset;
  char * s;
  char * * ss;
  char * * * sss;
  struct berval data;
  struct berval * bval;
  struct berval * * bvp;
  struct berval * * * bvpp;
  ber_int_t * i;
  ber_len_t * l;
  ber_tag_t * t;
  ber_tag_t rc;
  ber_len_t len;
  __builtin_va_start(ap, fmt);
  ((void)(sizeof(((ber != ((void *)0)) ? 1 : 0))), __c_stmt_expr({ if (ber != ((void *)0)) { } else __assert_fail("ber != NULL", "decode.c", 748, __PRETTY_FUNCTION__); }));
  ((void)(sizeof(((fmt != ((void *)0)) ? 1 : 0))), __c_stmt_expr({ if (fmt != ((void *)0)) { } else __assert_fail("fmt != NULL", "decode.c", 749, __PRETTY_FUNCTION__); }));
  ((void)(sizeof(((((ber)->ber_opts.lbo_valid == 2)) ? 1 : 0))), __c_stmt_expr({ if ((ber)->ber_opts.lbo_valid == 2) { } else __assert_fail("LBER_VALID( ber )", "decode.c", 750, __PRETTY_FUNCTION__); }));
  fmt_reset = fmt;
  if (ber->ber_opts.lbo_debug & (1 | 16)) {
    ber_pvt_log_printf(1, ber->ber_opts.lbo_debug, "ber_scanf fmt (%s) ber:\x0a", fmt);
    ber_log_dump(16, ber->ber_opts.lbo_debug, ber, 1);
  }
  for (rc = 0; *fmt && rc != ((ber_tag_t)-1); fmt++) {
    switch (*fmt) {
    case '!':
      {
        BERDecodeCallback * f;
        void * p;
        f = va_arg(ap, BERDecodeCallback *);
        p = va_arg(ap, void *);
        rc = (*f)(ber, p, 0);
      }
    break;
    case 'a':
      ss = va_arg(ap, char * *);
    rc = ber_get_stringa(ber, ss);
    break;
    case 'A':
      ss = va_arg(ap, char * *);
    rc = ber_get_stringa_null(ber, ss);
    break;
    case 'b':
      i = va_arg(ap, ber_int_t *);
    rc = ber_get_boolean(ber, i);
    break;
    case 'B':
      ss = va_arg(ap, char * *);
    l = va_arg(ap, ber_len_t *);
    rc = ber_get_bitstringa(ber, ss, l);
    break;
    case 'e':
    case 'i':
      i = va_arg(ap, ber_int_t *);
    rc = ber_get_int(ber, i);
    break;
    case 'l':
      l = va_arg(ap, ber_len_t *);
    rc = ber_peek_tag(ber, l);
    break;
    case 'm':
      bval = va_arg(ap, struct berval *);
    rc = ber_get_stringbv(ber, bval, 0);
    break;
    case 'M':
      {
        bgbvr cookie = { BvOff, 0, 0, 0, 0 };
        bvp = va_arg(ap, struct berval * *);
        l = va_arg(ap, ber_len_t *);
        cookie.siz = *l;
        cookie.off = va_arg(ap, ber_len_t);
        rc = ber_get_stringbvl(ber, &cookie);
        *bvp = cookie.result;
        *l = cookie.siz;
        break;
      }
    case 'n':
      rc = ber_get_null(ber);
    break;
    case 'o':
      bval = va_arg(ap, struct berval *);
    rc = ber_get_stringbv(ber, bval, 1);
    break;
    case 'O':
      bvp = va_arg(ap, struct berval * *);
    rc = ber_get_stringal(ber, bvp);
    break;
    case 's':
      s = va_arg(ap, char *);
    l = va_arg(ap, ber_len_t *);
    rc = ber_get_stringb(ber, s, l);
    break;
    case 't':
      t = va_arg(ap, ber_tag_t *);
    *t = rc = ber_peek_tag(ber, &len);
    break;
    case 'T':
      t = va_arg(ap, ber_tag_t *);
    *t = rc = ber_skip_tag(ber, &len);
    break;
    case 'v':
      {
        bgbvr cookie = { ChArray, 1 | 4, (sizeof(char *)), 0, 0 };
        rc = ber_get_stringbvl(ber, &cookie);
        *(va_arg(ap, char * * *)) = cookie.result;
        break;
      }
    case 'V':
      {
        bgbvr cookie = { BvVec, 1, (sizeof(struct berval *)), 0, 0 };
        rc = ber_get_stringbvl(ber, &cookie);
        *(va_arg(ap, struct berval * * *)) = cookie.result;
        break;
      }
    case 'W':
      {
        bgbvr cookie = { BvArray, 1, (sizeof(struct berval)), 0, 0 };
        rc = ber_get_stringbvl(ber, &cookie);
        *(va_arg(ap, struct berval * *)) = cookie.result;
        break;
      }
    case 'x':
      rc = ber_skip_element(ber, &data);
    break;
    case '{':
    case '[':
      switch (fmt[1]) {
      case 'v':
      case 'V':
      case 'W':
      case 'M':
        break;
      default:
        rc = ber_skip_tag(ber, &len);
      break;
      }
    break;
    case '}':
    case ']':
      break;
    default:
      if (ber->ber_opts.lbo_debug) {
        ber_pvt_log_printf((-1), ber->ber_opts.lbo_debug, "ber_scanf: unknown fmt %c\x0a", *fmt);
      }
    rc = ((ber_tag_t)-1);
    break;
    }
  }
  __builtin_va_end(ap);
  if (rc == ((ber_tag_t)-1)) {
    __builtin_va_start(ap, fmt);
    for (; fmt_reset < fmt; fmt_reset++) {
      switch (*fmt_reset) {
      case '!':
        {
          BERDecodeCallback * f;
          void * p;
          f = va_arg(ap, BERDecodeCallback *);
          p = va_arg(ap, void *);
          (void)(*f)(ber, p, 1);
        }
      break;
      case 'a':
      case 'A':
        ss = va_arg(ap, char * *);
      ber_memfree_x(*ss, ber->ber_memctx);
      *ss = ((void *)0);
      break;
      case 'b':
      case 'e':
      case 'i':
        (void)va_arg(ap, ber_int_t *);
      break;
      case 'l':
        *(va_arg(ap, ber_len_t *)) = 0;
      break;
      case 'm':
        bval = va_arg(ap, struct berval *);
      do {
        (bval)->bv_len = 0;
        (bval)->bv_val = ((void *)0);
      } while (0);
      break;
      case 'M':
        bvp = va_arg(ap, struct berval * *);
      ber_memfree_x(*bvp, ber->ber_memctx);
      *bvp = ((void *)0);
      *(va_arg(ap, ber_len_t *)) = 0;
      (void)va_arg(ap, ber_len_t);
      break;
      case 'o':
        bval = va_arg(ap, struct berval *);
      ber_memfree_x(bval->bv_val, ber->ber_memctx);
      do {
        (bval)->bv_len = 0;
        (bval)->bv_val = ((void *)0);
      } while (0);
      break;
      case 'O':
        bvp = va_arg(ap, struct berval * *);
      ber_bvfree_x(*bvp, ber->ber_memctx);
      *bvp = ((void *)0);
      break;
      case 's':
        (void)va_arg(ap, char *);
      *(va_arg(ap, ber_len_t *)) = 0;
      break;
      case 't':
      case 'T':
        (void)va_arg(ap, ber_tag_t *);
      break;
      case 'B':
        ss = va_arg(ap, char * *);
      ber_memfree_x(*ss, ber->ber_memctx);
      *ss = ((void *)0);
      *(va_arg(ap, ber_len_t *)) = 0;
      break;
      case 'v':
        sss = va_arg(ap, char * * *);
      ber_memvfree_x((void * *)*sss, ber->ber_memctx);
      *sss = ((void *)0);
      break;
      case 'V':
        bvpp = va_arg(ap, struct berval * * *);
      ber_bvecfree_x(*bvpp, ber->ber_memctx);
      *bvpp = ((void *)0);
      break;
      case 'W':
        bvp = va_arg(ap, struct berval * *);
      ber_bvarray_free_x(*bvp, ber->ber_memctx);
      *bvp = ((void *)0);
      break;
      case 'n':
      case 'x':
      case '{':
      case '[':
      case '}':
      case ']':
        break;
      default:
        ((void)(sizeof(((0) ? 1 : 0))), __c_stmt_expr({ if (0) { } else __assert_fail("0", "decode.c", 1026, __PRETTY_FUNCTION__); }));
      }
    }
    __builtin_va_end(ap);
  }
  return rc;
}

c_tu_end sourceTU

end OpenLDAP.Liblber.Decode
