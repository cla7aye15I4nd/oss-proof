import C99.DSL

set_option maxRecDepth 2000000
set_option maxHeartbeats 0

namespace OpenLDAP.Liblber.Encode

open C99

c_tu_begin sourceTU "libraries/liblber/encode.c"

c_include "stdarg.h"


c_typedef unsigned long size_t;

c_pp "extern void __assert_fail(const char *, const char *, unsigned int, const char *) __attribute__((nothrow, cold, noreturn));"
c_proto extern void __assert_fail(const char * __assertion, const char * __file, unsigned int __line, const char * __function);

c_enum {
  _ISupper = ((0) < 8 ? ((1 << (0)) << 8) : ((1 << (0)) >> 8)),
  _ISlower = ((1) < 8 ? ((1 << (1)) << 8) : ((1 << (1)) >> 8)),
  _ISalpha = ((2) < 8 ? ((1 << (2)) << 8) : ((1 << (2)) >> 8)),
  _ISdigit = ((3) < 8 ? ((1 << (3)) << 8) : ((1 << (3)) >> 8)),
  _ISxdigit = ((4) < 8 ? ((1 << (4)) << 8) : ((1 << (4)) >> 8)),
  _ISspace = ((5) < 8 ? ((1 << (5)) << 8) : ((1 << (5)) >> 8)),
  _ISprint = ((6) < 8 ? ((1 << (6)) << 8) : ((1 << (6)) >> 8)),
  _ISgraph = ((7) < 8 ? ((1 << (7)) << 8) : ((1 << (7)) >> 8)),
  _ISblank = ((8) < 8 ? ((1 << (8)) << 8) : ((1 << (8)) >> 8)),
  _IScntrl = ((9) < 8 ? ((1 << (9)) << 8) : ((1 << (9)) >> 8)),
  _ISpunct = ((10) < 8 ? ((1 << (10)) << 8) : ((1 << (10)) >> 8)),
  _ISalnum = ((11) < 8 ? ((1 << (11)) << 8) : ((1 << (11)) >> 8))
};

c_pp "extern const unsigned short ** __ctype_b_loc(void) __attribute__((nothrow, const));"
c_proto extern const unsigned short * * __ctype_b_loc(void);

c_fwd struct __va_list_tag;

c_pp "extern unsigned long strtoul(const char *restrict, char **restrict, int) __attribute__((nothrow, nonnull(1)));"
c_proto extern unsigned long strtoul(const char * __nptr, char * * __endptr, int __base);

c_pp "extern void * memcpy(void *restrict, const void *restrict, size_t) __attribute__((nothrow, nonnull(1, 2)));"
c_proto extern void * memcpy(void * __dest, const void * __src, size_t __n);

c_pp "extern void * memmove(void *, const void *, size_t) __attribute__((nothrow, nonnull(1, 2)));"
c_proto extern void * memmove(void * __dest, const void * __src, size_t __n);

c_pp "extern unsigned long strlen(const char *) __attribute__((nothrow, pure, nonnull(1)));"
c_proto extern unsigned long strlen(const char * __s);

c_typedef int ber_int_t;

c_typedef unsigned int ber_uint_t;

c_typedef unsigned long ber_tag_t;

c_typedef unsigned long ber_len_t;

c_typedef long ber_slen_t;

c_fwd struct berelement;

c_typedef struct berelement BerElement;

c_struct berval {
  ber_len_t bv_len;
  char * bv_val;
};

c_typedef struct berval BerValue;

c_typedef BerValue * BerVarray;

c_proto extern int ber_encode_oid(struct berval * in, struct berval * out);

c_typedef int (*BEREncodeCallback)(BerElement *, void *);

c_proto extern int ber_put_enum(BerElement * ber, ber_int_t num, ber_tag_t tag);

c_proto extern int ber_put_int(BerElement * ber, ber_int_t num, ber_tag_t tag);

c_proto extern int ber_put_ostring(BerElement * ber, const char * str, ber_len_t len, ber_tag_t tag);

c_proto extern int ber_put_berval(BerElement * ber, struct berval * bv, ber_tag_t tag);

c_proto extern int ber_put_string(BerElement * ber, const char * str, ber_tag_t tag);

c_proto extern int ber_put_bitstring(BerElement * ber, const char * str, ber_len_t bitlen, ber_tag_t tag);

c_proto extern int ber_put_null(BerElement * ber, ber_tag_t tag);

c_proto extern int ber_put_boolean(BerElement * ber, ber_int_t boolval, ber_tag_t tag);

c_proto extern int ber_start_seq(BerElement * ber, ber_tag_t tag);

c_proto extern int ber_start_set(BerElement * ber, ber_tag_t tag);

c_proto extern int ber_put_seq(BerElement * ber);

c_proto extern int ber_put_set(BerElement * ber);

c_proto extern int ber_printf(BerElement * ber, const char * fmt, ...);

c_proto extern ber_slen_t ber_write(BerElement * ber, const char * buf, ber_len_t len, int zero);

c_proto extern int ber_pvt_log_printf(int errlvl, int loglvl, const char * fmt, ...);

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

c_proto extern int ber_realloc(BerElement * ber, ber_len_t len);

c_typedef ber_uint_t ber_elem_size_t;

c_fn static unsigned char * ber_prepend_tag(unsigned char * ptr, ber_tag_t tag) {
  do {
    *.-ptr = (unsigned char)tag & 255U;
  } while ((tag >>= 8) != 0);
  return ptr;
}

c_fn static unsigned char * ber_prepend_len(unsigned char * ptr, ber_len_t len) {
  *.-ptr = (unsigned char)len & 255U;
  if (len >= 128) {
    unsigned char * endptr = ptr.-;
    while ((len >>= 8) != 0) {
      *ptr.- = (unsigned char)len & 255U;
    }
    *ptr = (unsigned char)(endptr - ptr) + 128U;
  }
  return ptr;
}

c_fn static int ber_parse_oid_num(char * * ptrp, char * inend, unsigned long max, unsigned long * valp) {
  char * ptr = *ptrp;
  unsigned long val = 0;
  if (ptr >= inend || !((*__ctype_b_loc())[(int)(((unsigned char)*ptr))] & (unsigned short)_ISdigit))
    return -1;
  do {
    unsigned long d = (unsigned char)*ptr++ - '0';
    if (d > max || val > (max - d) / 10)
      return -1;
    val = val * 10 + d;
  } while (ptr < inend && ((*__ctype_b_loc())[(int)(((unsigned char)*ptr))] & (unsigned short)_ISdigit));
  *ptrp = ptr;
  *valp = val;
  return 0;
}

c_fn int ber_encode_oid(BerValue * in, BerValue * out) {
  unsigned char * der;
  unsigned long val1;
  unsigned long val;
  int i;
  int j;
  int len;
  char * ptr;
  char * inend;
  ((void)(sizeof(((in != ((void *)0)) ? 1 : 0))), __c_stmt_expr({ if (in != ((void *)0)) { } else __assert_fail("in != NULL", "encode.c", 138, __PRETTY_FUNCTION__); }));
  ((void)(sizeof(((out != ((void *)0)) ? 1 : 0))), __c_stmt_expr({ if (out != ((void *)0)) { } else __assert_fail("out != NULL", "encode.c", 139, __PRETTY_FUNCTION__); }));
  if (!in->bv_val || in->bv_len < 3 || !out->bv_val || out->bv_len < in->bv_len / 2)
    return -1;
  der = (unsigned char *)out->bv_val;
  ptr = in->bv_val;
  inend = ptr + in->bv_len;
  if (ber_parse_oid_num(&ptr, inend, 2, &val1))
    return -1;
  if (ptr >= inend || *ptr++ != '.')
    return -1;
  if (ber_parse_oid_num(&ptr, inend, val1 < 2 ? 39 : ((unsigned long)-1 - 128) - 80, &val))
    return -1;
  val += val1 * 40;
  for (; ; ) {
    len = 0;
    do {
      der[len++] = (val & 255) | 128;
    } while ((val >>= 7) != 0);
    der[0] &= 127;
    for (i = 0, j = len; i < .-j; i++) {
      unsigned char tmp = der[i];
      der[i] = der[j];
      der[j] = tmp;
    }
    der += len;
    if (ptr == inend)
      break;
    if (*ptr++ != '.')
      return -1;
    if (ber_parse_oid_num(&ptr, inend, ((unsigned long)-1 - 128), &val))
      return -1;
  }
  out->bv_len = (char *)der - out->bv_val;
  return 0;
}

c_fn static int ber_put_int_or_enum(BerElement * ber, ber_int_t num, ber_tag_t tag) {
  ber_uint_t unum;
  unsigned char sign;
  unsigned char data[13];
  unsigned char * ptr;
  sign = 0;
  unum = num;
  if (num < 0) {
    sign = 255U;
    unum = ~unum;
  }
  for (ptr = &data[(sizeof((data))) - 1]; ; unum >>= 8) {
    *ptr.- = (sign ^ (unsigned char)unum) & 255U;
    if (unum < 128)
      break;
  }
  *ptr = (unsigned char)(&data[(sizeof((data))) - 1] - ptr);
  ptr = ber_prepend_tag(ptr, tag);
  return ber_write(ber, (char *)ptr, &data[(sizeof((data)))] - ptr, 0);
}

c_fn int ber_put_enum(BerElement * ber, ber_int_t num, ber_tag_t tag) {
  if (tag == ((ber_tag_t)-1)) {
    tag = ((ber_tag_t)10UL);
  }
  return ber_put_int_or_enum(ber, num, tag);
}

c_fn int ber_put_int(BerElement * ber, ber_int_t num, ber_tag_t tag) {
  if (tag == ((ber_tag_t)-1)) {
    tag = ((ber_tag_t)2UL);
  }
  return ber_put_int_or_enum(ber, num, tag);
}

c_fn int ber_put_ostring(BerElement * ber, const char * str, ber_len_t len, ber_tag_t tag) {
  int rc;
  unsigned char header[17];
  unsigned char * ptr;
  if (tag == ((ber_tag_t)-1)) {
    tag = ((ber_tag_t)4UL);
  }
  if (len > (2147483647 > 4294967295UL ? (ber_len_t)4294967295UL : 2147483647 - (((ber_len_t)((sizeof(ber_tag_t)) * 8 + 7) / 8) + (1 + ((ber_len_t)((sizeof(ber_len_t)) * 8 + 7) / 8))))) {
    return -1;
  }
  ptr = ber_prepend_len(&header[(sizeof((header)))], len);
  ptr = ber_prepend_tag(ptr, tag);
  rc = ber_write(ber, (char *)ptr, &header[(sizeof((header)))] - ptr, 0);
  if (rc >= 0 && ber_write(ber, str, len, 0) >= 0) {
    return rc + (int)len;
  }
  return -1;
}

c_fn int ber_put_berval(BerElement * ber, struct berval * bv, ber_tag_t tag) {
  if (bv == ((void *)0) || bv->bv_len == 0) {
    return ber_put_ostring(ber, "", (ber_len_t)0, tag);
  }
  return ber_put_ostring(ber, bv->bv_val, bv->bv_len, tag);
}

c_fn int ber_put_string(BerElement * ber, const char * str, ber_tag_t tag) {
  ((void)(sizeof(((str != ((void *)0)) ? 1 : 0))), __c_stmt_expr({ if (str != ((void *)0)) { } else __assert_fail("str != NULL", "encode.c", 283, __PRETTY_FUNCTION__); }));
  return ber_put_ostring(ber, str, strlen(str), tag);
}

c_fn int ber_put_bitstring(BerElement * ber, const char * str, ber_len_t blen, ber_tag_t tag) {
  int rc;
  ber_len_t len;
  unsigned char unusedbits;
  unsigned char header[18];
  unsigned char * ptr;
  if (tag == ((ber_tag_t)-1)) {
    tag = ((ber_tag_t)3UL);
  }
  unusedbits = (unsigned char)-blen & 7;
  len = blen / 8 + (unusedbits != 0);
  if (len >= (2147483647 > 4294967295UL ? (ber_len_t)4294967295UL : 2147483647 - (((ber_len_t)((sizeof(ber_tag_t)) * 8 + 7) / 8) + (1 + ((ber_len_t)((sizeof(ber_len_t)) * 8 + 7) / 8))))) {
    return -1;
  }
  header[(sizeof((header))) - 1] = unusedbits;
  ptr = ber_prepend_len(&header[(sizeof((header))) - 1], len + 1);
  ptr = ber_prepend_tag(ptr, tag);
  rc = ber_write(ber, (char *)ptr, &header[(sizeof((header)))] - ptr, 0);
  if (rc >= 0 && ber_write(ber, str, len, 0) >= 0) {
    return rc + (int)len;
  }
  return -1;
}

c_fn int ber_put_null(BerElement * ber, ber_tag_t tag) {
  unsigned char data[9];
  unsigned char * ptr;
  if (tag == ((ber_tag_t)-1)) {
    tag = ((ber_tag_t)5UL);
  }
  data[(sizeof((data))) - 1] = 0;
  ptr = ber_prepend_tag(&data[(sizeof((data))) - 1], tag);
  return ber_write(ber, (char *)ptr, &data[(sizeof((data)))] - ptr, 0);
}

c_fn int ber_put_boolean(BerElement * ber, ber_int_t boolval, ber_tag_t tag) {
  unsigned char data[10];
  unsigned char * ptr;
  if (tag == ((ber_tag_t)-1))
    tag = ((ber_tag_t)1UL);
  data[(sizeof((data))) - 1] = boolval ? 255 : 0;
  data[(sizeof((data))) - 2] = 1;
  ptr = ber_prepend_tag(&data[(sizeof((data))) - 2], tag);
  return ber_write(ber, (char *)ptr, &data[(sizeof((data)))] - ptr, 0);
}

c_struct seqorset_header {
  char xtagbuf[9];
  union {
    ber_elem_size_t offset;
    char padding[4];
  } next_sos;
};

c_typedef struct seqorset_header Seqorset_header;

c_fn static int ber_start_seqorset(BerElement * ber, ber_tag_t tag) {
  Seqorset_header header;
  unsigned char * headptr;
  ber_len_t taglen;
  ber_len_t headlen;
  char * dest;
  char * * p;
  ((void)(sizeof(((ber != ((void *)0)) ? 1 : 0))), __c_stmt_expr({ if (ber != ((void *)0)) { } else __assert_fail("ber != NULL", "encode.c", 389, __PRETTY_FUNCTION__); }));
  ((void)(sizeof(((((ber)->ber_opts.lbo_valid == 2)) ? 1 : 0))), __c_stmt_expr({ if ((ber)->ber_opts.lbo_valid == 2) { } else __assert_fail("LBER_VALID( ber )", "encode.c", 390, __PRETTY_FUNCTION__); }));
  if (ber->ber_sos_ptr == ((void *)0)) {
    header.next_sos.offset = 0;
    p = &ber->ber_ptr;
  } else {
    if ((ber_len_t)-1 > (ber_elem_size_t)-1) {
      if (ber->ber_len > (ber_elem_size_t)-1)
        return -1;
    }
    header.next_sos.offset = ber->ber_len;
    p = &ber->ber_sos_ptr;
  }
  headptr = ber_prepend_tag(((unsigned char *)&(header).next_sos - 1), tag);
  *((unsigned char *)&(header).next_sos - 1) = taglen = ((unsigned char *)&(header).next_sos - 1) - headptr;
  headlen = taglen + (1 + ((sizeof(ber_elem_size_t)) > 4 ? (ber_len_t)(sizeof(ber_elem_size_t)) : 4));
  if (headlen > (ber_len_t)(ber->ber_end - *p)) {
    if (ber_realloc(ber, headlen) != 0)
      return -1;
  }
  dest = *p;
  (memmove(((dest)), ((headptr)), ((headlen))));
  ber->ber_sos_ptr = dest + headlen;
  ber->ber_len = dest + taglen - ber->ber_buf;
  return 0;
}

c_fn int ber_start_seq(BerElement * ber, ber_tag_t tag) {
  if (tag == ((ber_tag_t)-1)) {
    tag = ((ber_tag_t)48UL);
  }
  return ber_start_seqorset(ber, tag);
}

c_fn int ber_start_set(BerElement * ber, ber_tag_t tag) {
  if (tag == ((ber_tag_t)-1)) {
    tag = ((ber_tag_t)49UL);
  }
  return ber_start_seqorset(ber, tag);
}

c_fn static int ber_put_seqorset(BerElement * ber) {
  Seqorset_header header;
  unsigned char * lenptr;
  ber_len_t len;
  ber_len_t xlen;
  ((void)(sizeof(((ber != ((void *)0)) ? 1 : 0))), __c_stmt_expr({ if (ber != ((void *)0)) { } else __assert_fail("ber != NULL", "encode.c", 454, __PRETTY_FUNCTION__); }));
  ((void)(sizeof(((((ber)->ber_opts.lbo_valid == 2)) ? 1 : 0))), __c_stmt_expr({ if ((ber)->ber_opts.lbo_valid == 2) { } else __assert_fail("LBER_VALID( ber )", "encode.c", 455, __PRETTY_FUNCTION__); }));
  if (ber->ber_sos_ptr == ((void *)0))
    return -1;
  lenptr = (unsigned char *)ber->ber_buf + ber->ber_len;
  xlen = ber->ber_sos_ptr - (char *)lenptr;
  if (xlen > (2147483647 > 4294967295UL ? (ber_len_t)4294967295UL : 2147483647 - (((ber_len_t)((sizeof(ber_tag_t)) * 8 + 7) / 8) + (1 + ((ber_len_t)((sizeof(ber_len_t)) * 8 + 7) / 8)))) + (1 + ((sizeof(ber_elem_size_t)) > 4 ? (ber_len_t)(sizeof(ber_elem_size_t)) : 4))) {
    return -1;
  }
  memcpy(((unsigned char *)&(header).next_sos - 1), lenptr, (1 + ((sizeof(ber_elem_size_t)) > 4 ? (ber_len_t)(sizeof(ber_elem_size_t)) : 4)));
  len = xlen - (1 + ((sizeof(ber_elem_size_t)) > 4 ? (ber_len_t)(sizeof(ber_elem_size_t)) : 4));
  if (!(ber->ber_opts.lbo_options & 1)) {
    int i;
    lenptr[0] = (1 + ((sizeof(ber_elem_size_t)) > 4 ? (ber_len_t)(sizeof(ber_elem_size_t)) : 4)) - 1 + 128;
    for (i = (1 + ((sizeof(ber_elem_size_t)) > 4 ? (ber_len_t)(sizeof(ber_elem_size_t)) : 4)); .-i > 0; len >>= 8) {
      lenptr[i] = len & 255U;
    }
  } else {
    unsigned char * p = ber_prepend_len(lenptr + (1 + ((sizeof(ber_elem_size_t)) > 4 ? (ber_len_t)(sizeof(ber_elem_size_t)) : 4)), len);
    ber_len_t unused = p - lenptr;
    if (unused != 0) {
      xlen -= unused;
      (memmove(((lenptr)), ((p)), ((xlen))));
      ber->ber_sos_ptr = (char *)lenptr + xlen;
    }
  }
  ber->ber_len = header.next_sos.offset;
  if (header.next_sos.offset == 0) {
    ber->ber_ptr = ber->ber_sos_ptr;
    ber->ber_sos_ptr = ((void *)0);
  }
  return xlen + *((unsigned char *)&(header).next_sos - 1);
}

c_fn int ber_put_seq(BerElement * ber) {
  return ber_put_seqorset(ber);
}

c_fn int ber_put_set(BerElement * ber) {
  return ber_put_seqorset(ber);
}

c_global static ber_tag_t lber_int_null = 0;

c_fn int ber_printf(BerElement * ber, const char * fmt, ...) {
  va_list ap;
  char * s;
  char * * ss;
  struct berval * bv;
  struct berval * * bvp;
  int rc;
  ber_int_t i;
  ber_len_t len;
  ((void)(sizeof(((ber != ((void *)0)) ? 1 : 0))), __c_stmt_expr({ if (ber != ((void *)0)) { } else __assert_fail("ber != NULL", "encode.c", 523, __PRETTY_FUNCTION__); }));
  ((void)(sizeof(((fmt != ((void *)0)) ? 1 : 0))), __c_stmt_expr({ if (fmt != ((void *)0)) { } else __assert_fail("fmt != NULL", "encode.c", 524, __PRETTY_FUNCTION__); }));
  ((void)(sizeof(((((ber)->ber_opts.lbo_valid == 2)) ? 1 : 0))), __c_stmt_expr({ if ((ber)->ber_opts.lbo_valid == 2) { } else __assert_fail("LBER_VALID( ber )", "encode.c", 525, __PRETTY_FUNCTION__); }));
  __builtin_va_start(ap, fmt);
  for (rc = 0; *fmt && rc != -1; fmt++) {
    switch (*fmt) {
    case '!':
      {
        BEREncodeCallback * f;
        void * p;
        ber->ber_usertag = 0;
        f = va_arg(ap, BEREncodeCallback *);
        p = va_arg(ap, void *);
        rc = (*f)(ber, p);
        if (ber->ber_usertag) {
          goto next;
        }
      }
    break;
    case 'b':
      i = va_arg(ap, ber_int_t);
    rc = ber_put_boolean(ber, i, ber->ber_tag);
    break;
    case 'i':
      i = va_arg(ap, ber_int_t);
    rc = ber_put_int(ber, i, ber->ber_tag);
    break;
    case 'e':
      i = va_arg(ap, ber_int_t);
    rc = ber_put_enum(ber, i, ber->ber_tag);
    break;
    case 'n':
      rc = ber_put_null(ber, ber->ber_tag);
    break;
    case 'N':
      rc = 0;
    if (lber_int_null != 0) {
      rc = ber_put_null(ber, lber_int_null);
    }
    break;
    case 'o':
      s = va_arg(ap, char *);
    len = va_arg(ap, ber_len_t);
    rc = ber_put_ostring(ber, s, len, ber->ber_tag);
    break;
    case 'O':
      bv = va_arg(ap, struct berval *);
    if (bv == ((void *)0))
      break;
    rc = ber_put_berval(ber, bv, ber->ber_tag);
    break;
    case 's':
      s = va_arg(ap, char *);
    rc = ber_put_string(ber, s, ber->ber_tag);
    break;
    case 'B':
    case 'X':
      s = va_arg(ap, char *);
    len = va_arg(ap, ber_len_t);
    rc = ber_put_bitstring(ber, s, len, ber->ber_tag);
    break;
    case 't':
      ber->ber_tag = va_arg(ap, ber_tag_t);
    goto next;
    case 'v':
      if ((ss = va_arg(ap, char * *)) == ((void *)0))
        break;
    for (i = 0; ss[i] != ((void *)0); i++) {
      if ((rc = ber_put_string(ber, ss[i], ber->ber_tag)) == -1)
        break;
    }
    break;
    case 'V':
      if ((bvp = va_arg(ap, struct berval * *)) == ((void *)0))
        break;
    for (i = 0; bvp[i] != ((void *)0); i++) {
      if ((rc = ber_put_berval(ber, bvp[i], ber->ber_tag)) == -1)
        break;
    }
    break;
    case 'W':
      if ((bv = va_arg(ap, BerVarray)) == ((void *)0))
        break;
    for (i = 0; bv[i].bv_val != ((void *)0); i++) {
      if ((rc = ber_put_berval(ber, &bv[i], ber->ber_tag)) == -1)
        break;
    }
    break;
    case '{':
      rc = ber_start_seq(ber, ber->ber_tag);
    break;
    case '}':
      rc = ber_put_seqorset(ber);
    break;
    case '[':
      rc = ber_start_set(ber, ber->ber_tag);
    break;
    case ']':
      rc = ber_put_seqorset(ber);
    break;
    default:
      if (ber->ber_opts.lbo_debug) {
        ber_pvt_log_printf((-1), ber->ber_opts.lbo_debug, "ber_printf: unknown fmt %c\x0a", *fmt);
      }
    rc = -1;
    break;
    }
    ber->ber_tag = ((ber_tag_t)-1);
    next:
    ;
  }
  __builtin_va_end(ap);
  return rc;
}

c_tu_end sourceTU

end OpenLDAP.Liblber.Encode
