import C99.DSL

set_option maxRecDepth 2000000
set_option maxHeartbeats 0

namespace OpenLDAP.Liblunicode.Ucstr

open C99

c_tu_begin sourceTU "libraries/liblunicode/ucstr.c"


c_typedef unsigned long size_t;

c_typedef int __int32_t;

c_typedef unsigned int ac_uint4;

c_pp "extern const __int32_t ** __ctype_tolower_loc(void) __attribute__((nothrow, const));"
c_proto extern const __int32_t * * __ctype_tolower_loc(void);

c_pp "extern int tolower(int) __attribute__((nothrow));"
c_proto extern int tolower(int __c);

c_pp "extern inline int tolower(int) __attribute__((gnu_inline, nothrow));"
c_pp "extern inline __attribute__((gnu_inline)) int tolower(int __c) {"
c_pp "  return __c >= -128 && __c < 256 ? (*__ctype_tolower_loc())[__c] : __c;"
c_pp "}"

c_pp "extern void * memcpy(void *restrict, const void *restrict, size_t) __attribute__((nothrow, nonnull(1, 2)));"
c_proto extern void * memcpy(void * __dest, const void * __src, size_t __n);

c_typedef int ber_int_t;

c_typedef unsigned long ber_len_t;

c_struct berval {
  ber_len_t bv_len;
  char * bv_val;
};

c_proto extern void * ber_memalloc_x(ber_len_t s, void * ctx);

c_proto extern void * ber_memrealloc_x(void * p, ber_len_t s, void * ctx);

c_proto extern void ber_memfree_x(void * p, void * ctx);

c_proto extern struct berval * ber_dupbv_x(struct berval * dst, struct berval * src, void * ctx);

c_proto extern struct berval * ber_str2bv_x(const char * arg0, ber_len_t len, int dup, struct berval * bv, void * ctx);

c_typedef ber_int_t ldap_ucs4_t;

c_proto extern ldap_ucs4_t ldap_x_utf8_to_ucs4(const char * p);

c_proto extern int ldap_x_ucs4_to_utf8(ldap_ucs4_t c, char * buf);

c_proto extern ac_uint4 uctoupper(ac_uint4 code);

c_proto extern ac_uint4 uctolower(ac_uint4 code);

c_proto extern int uccanoncomp(ac_uint4 * str, int len);

c_proto extern int uccompatdecomp(const ac_uint4 * in, int inlen, ac_uint4 * * out, int * outlen, void * ctx);

c_typedef ac_uint4 ldap_unicode_t;

c_global extern const char ldap_utf8_lentab[128];

c_global extern const char ldap_utf8_mintab[32];

c_proto extern int ucstrncmp(const ldap_unicode_t * arg0, const ldap_unicode_t * arg1, ber_len_t arg2);

c_proto extern int ucstrncasecmp(const ldap_unicode_t * arg0, const ldap_unicode_t * arg1, ber_len_t arg2);

c_proto extern ldap_unicode_t * ucstrnchr(const ldap_unicode_t * arg0, ber_len_t arg1, ldap_unicode_t arg2);

c_proto extern ldap_unicode_t * ucstrncasechr(const ldap_unicode_t * arg0, ber_len_t arg1, ldap_unicode_t arg2);

c_proto extern void ucstr2upper(ldap_unicode_t * arg0, ber_len_t arg1);

c_proto extern struct berval * UTF8bvnormalize(struct berval * arg0, struct berval * arg1, unsigned int arg2, void * memctx);

c_proto extern int UTF8bvnormcmp(struct berval * arg0, struct berval * arg1, unsigned int arg2, void * memctx);

c_fn int ucstrncmp(const ldap_unicode_t * u1, const ldap_unicode_t * u2, ber_len_t n) {
  for (; 0 < n; ++u1, ++u2, .-n) {
    if (*u1 != *u2) {
      return *u1 < *u2 ? -1 : +1;
    }
    if (*u1 == 0) {
      return 0;
    }
  }
  return 0;
}

c_fn int ucstrncasecmp(const ldap_unicode_t * u1, const ldap_unicode_t * u2, ber_len_t n) {
  for (; 0 < n; ++u1, ++u2, .-n) {
    ldap_unicode_t uu1 = uctolower(*u1);
    ldap_unicode_t uu2 = uctolower(*u2);
    if (uu1 != uu2) {
      return uu1 < uu2 ? -1 : +1;
    }
    if (uu1 == 0) {
      return 0;
    }
  }
  return 0;
}

c_fn ldap_unicode_t * ucstrnchr(const ldap_unicode_t * u, ber_len_t n, ldap_unicode_t c) {
  for (; 0 < n; ++u, .-n) {
    if (*u == c) {
      return (ldap_unicode_t *)u;
    }
  }
  return ((void *)0);
}

c_fn ldap_unicode_t * ucstrncasechr(const ldap_unicode_t * u, ber_len_t n, ldap_unicode_t c) {
  c = uctolower(c);
  for (; 0 < n; ++u, .-n) {
    if (uctolower(*u) == c) {
      return (ldap_unicode_t *)u;
    }
  }
  return ((void *)0);
}

c_fn void ucstr2upper(ldap_unicode_t * u, ber_len_t n) {
  for (; 0 < n; ++u, .-n) {
    *u = uctoupper(*u);
  }
}

c_fn struct berval * UTF8bvnormalize(struct berval * bv, struct berval * newbv, unsigned int flags, void * ctx) {
  int i;
  int j;
  int len;
  int clen;
  int outpos;
  int ucsoutlen;
  int outsize;
  int last;
  int didnewbv = 0;
  char * out;
  char * outtmp;
  char * s;
  ac_uint4 * ucs;
  ac_uint4 * p;
  ac_uint4 * ucsout;
  static unsigned char mask[7] = { 0, 127, 31, 15, 7, 3, 1 };
  unsigned int casefold = flags & 1U;
  unsigned int approx = flags & 8U;
  if (bv == ((void *)0)) {
    return ((void *)0);
  }
  s = bv->bv_val;
  len = bv->bv_len;
  if (len == 0) {
    return ber_dupbv_x(newbv, bv, ctx);
  }
  if (!newbv) {
    newbv = ber_memalloc_x((sizeof(struct berval)), ctx);
    if (!newbv)
      return ((void *)0);
    didnewbv = 1;
  }
  if ((!(*(const unsigned char *)(s) & 128))) {
    if (casefold) {
      outsize = len + 7;
      out = (char *)ber_memalloc_x(outsize, ctx);
      if (out == ((void *)0)) {
        fail:
        if (didnewbv)
          ber_memfree_x(newbv, ctx);
        return ((void *)0);
      }
      outpos = 0;
      for (i = 1; (i < len) && (!(*(const unsigned char *)(s + i) & 128)); i++) {
        out[outpos++] = (__c_stmt_expr({ int __res; if ((sizeof((s[i - 1]))) > 1) { if (__builtin_constant_p(s[i - 1])) { int __c = (s[i - 1]); __res = __c < -128 || __c > 255 ? __c : (*__ctype_tolower_loc())[__c]; } else __res = tolower(s[i - 1]); } else __res = (*__ctype_tolower_loc())[(int)(s[i - 1])]; __res; }));
      }
      if (i == len) {
        out[outpos++] = (__c_stmt_expr({ int __res; if ((sizeof((s[len - 1]))) > 1) { if (__builtin_constant_p(s[len - 1])) { int __c = (s[len - 1]); __res = __c < -128 || __c > 255 ? __c : (*__ctype_tolower_loc())[__c]; } else __res = tolower(s[len - 1]); } else __res = (*__ctype_tolower_loc())[(int)(s[len - 1])]; __res; }));
        out[outpos] = '\x00';
        newbv->bv_val = out;
        newbv->bv_len = outpos;
        return newbv;
      }
    } else {
      for (i = 1; (i < len) && (!(*(const unsigned char *)(s + i) & 128)); i++) {
      }
      if (i == len) {
        return ber_str2bv_x(s, len, 1, newbv, ctx);
      }
      outsize = len + 7;
      out = (char *)ber_memalloc_x(outsize, ctx);
      if (out == ((void *)0)) {
        goto fail;
      }
      outpos = i - 1;
      memcpy(out, s, outpos);
    }
  } else {
    outsize = len + 7;
    out = (char *)ber_memalloc_x(outsize, ctx);
    if (out == ((void *)0)) {
      goto fail;
    }
    outpos = 0;
    i = 0;
  }
  p = ucs = ber_memalloc_x(len * (sizeof((*ucs))), ctx);
  if (ucs == ((void *)0)) {
    ber_memfree_x(out, ctx);
    goto fail;
  }
  if (i > 0) {
    *p = casefold ? (__c_stmt_expr({ int __res; if ((sizeof((s[i - 1]))) > 1) { if (__builtin_constant_p(s[i - 1])) { int __c = (s[i - 1]); __res = __c < -128 || __c > 255 ? __c : (*__ctype_tolower_loc())[__c]; } else __res = tolower(s[i - 1]); } else __res = (*__ctype_tolower_loc())[(int)(s[i - 1])]; __res; })) : s[i - 1];
    p++;
  }
  for (; ; ) {
    while (i < len) {
      clen = ((!(*(const unsigned char *)(s + i) & 128)) ? 1 : ldap_utf8_lentab[*(const unsigned char *)(s + i) ^ 128]);
      if (clen == 0 || clen > len - i) {
        ber_memfree_x(ucs, ctx);
        ber_memfree_x(out, ctx);
        goto fail;
      }
      clen = (((clen = ((!(*(const unsigned char *)(s + i) & 128)) ? 1 : ldap_utf8_lentab[*(const unsigned char *)(s + i) ^ 128])) < 3 || (ldap_utf8_mintab[*(const unsigned char *)(s + i) & 31] & (s + i)[1])) ? clen : 0);
      if (clen == 0) {
        ber_memfree_x(ucs, ctx);
        ber_memfree_x(out, ctx);
        goto fail;
      }
      if (clen == 1) {
        break;
      }
      *p = s[i] & mask[clen];
      i++;
      for (j = 1; j < clen; j++) {
        if ((s[i] & 192) != 128) {
          ber_memfree_x(ucs, ctx);
          ber_memfree_x(out, ctx);
          goto fail;
        }
        *p <<= 6;
        *p |= s[i] & 63;
        i++;
      }
      if (casefold) {
        *p = uctolower(*p);
      }
      p++;
    }
    uccompatdecomp(ucs, p - ucs, &ucsout, &ucsoutlen, ctx);
    if (approx) {
      for (j = 0; j < ucsoutlen; j++) {
        if (ucsout[j] < 128) {
          if (outpos + 1 >= outsize) {
            outsize += (ucsoutlen - j) + 1;
            outtmp = (char *)ber_memrealloc_x(out, outsize, ctx);
            if (outtmp == ((void *)0)) {
              ber_memfree_x(ucsout, ctx);
              ber_memfree_x(ucs, ctx);
              ber_memfree_x(out, ctx);
              goto fail;
            }
            out = outtmp;
          }
          out[outpos++] = ucsout[j];
        }
      }
    } else {
      ucsoutlen = uccanoncomp(ucsout, ucsoutlen);
      for (j = 0; j < ucsoutlen; j++) {
        if (outsize - outpos < 7) {
          outsize = ucsoutlen - j + outpos + 6;
          outtmp = (char *)ber_memrealloc_x(out, outsize, ctx);
          if (outtmp == ((void *)0)) {
            ber_memfree_x(ucsout, ctx);
            ber_memfree_x(ucs, ctx);
            ber_memfree_x(out, ctx);
            goto fail;
          }
          out = outtmp;
        }
        outpos += ldap_x_ucs4_to_utf8(ucsout[j], &out[outpos]);
      }
    }
    ber_memfree_x(ucsout, ctx);
    ucsout = ((void *)0);
    if (i == len) {
      break;
    }
    last = i;
    if (len - i >= outsize - outpos) {
      outsize += 1 + ((len - i) - (outsize - outpos));
      outtmp = (char *)ber_memrealloc_x(out, outsize, ctx);
      if (outtmp == ((void *)0)) {
        ber_memfree_x(ucs, ctx);
        ber_memfree_x(out, ctx);
        goto fail;
      }
      out = outtmp;
    }
    for (i++; (i < len) && (!(*(const unsigned char *)(s + i) & 128)); i++) {
      out[outpos++] = casefold ? (__c_stmt_expr({ int __res; if ((sizeof((s[i - 1]))) > 1) { if (__builtin_constant_p(s[i - 1])) { int __c = (s[i - 1]); __res = __c < -128 || __c > 255 ? __c : (*__ctype_tolower_loc())[__c]; } else __res = tolower(s[i - 1]); } else __res = (*__ctype_tolower_loc())[(int)(s[i - 1])]; __res; })) : s[i - 1];
    }
    if (i == len) {
      out[outpos++] = casefold ? (__c_stmt_expr({ int __res; if ((sizeof((s[len - 1]))) > 1) { if (__builtin_constant_p(s[len - 1])) { int __c = (s[len - 1]); __res = __c < -128 || __c > 255 ? __c : (*__ctype_tolower_loc())[__c]; } else __res = tolower(s[len - 1]); } else __res = (*__ctype_tolower_loc())[(int)(s[len - 1])]; __res; })) : s[len - 1];
      break;
    }
    *ucs = casefold ? (__c_stmt_expr({ int __res; if ((sizeof((s[i - 1]))) > 1) { if (__builtin_constant_p(s[i - 1])) { int __c = (s[i - 1]); __res = __c < -128 || __c > 255 ? __c : (*__ctype_tolower_loc())[__c]; } else __res = tolower(s[i - 1]); } else __res = (*__ctype_tolower_loc())[(int)(s[i - 1])]; __res; })) : s[i - 1];
    p = ucs + 1;
  }
  ber_memfree_x(ucs, ctx);
  out[outpos] = '\x00';
  newbv->bv_val = out;
  newbv->bv_len = outpos;
  return newbv;
}

c_fn int UTF8bvnormcmp(struct berval * bv1, struct berval * bv2, unsigned int flags, void * ctx) {
  int i;
  int l1;
  int l2;
  int len;
  int ulen;
  int res = 0;
  char * s1;
  char * s2;
  char * done;
  ac_uint4 * ucs;
  ac_uint4 * ucsout1;
  ac_uint4 * ucsout2;
  unsigned int casefold = flags & 1U;
  unsigned int norm1 = flags & 2U;
  unsigned int norm2 = flags & 4U;
  if (bv1 == ((void *)0)) {
    return bv2 == ((void *)0) ? 0 : -1;
  } else
    if (bv2 == ((void *)0)) {
      return 1;
    }
  l1 = bv1->bv_len;
  l2 = bv2->bv_len;
  len = (l1 < l2) ? l1 : l2;
  if (len == 0) {
    return l1 == 0 ? (l2 == 0 ? 0 : -1) : 1;
  }
  s1 = bv1->bv_val;
  s2 = bv2->bv_val;
  done = s1 + len;
  while ((s1 < done) && (!(*(const unsigned char *)(s1) & 128)) && (!(*(const unsigned char *)(s2) & 128))) {
    if (casefold) {
      char c1 = (__c_stmt_expr({ int __res; if ((sizeof((*s1))) > 1) { if (__builtin_constant_p(*s1)) { int __c = (*s1); __res = __c < -128 || __c > 255 ? __c : (*__ctype_tolower_loc())[__c]; } else __res = tolower(*s1); } else __res = (*__ctype_tolower_loc())[(int)(*s1)]; __res; }));
      char c2 = (__c_stmt_expr({ int __res; if ((sizeof((*s2))) > 1) { if (__builtin_constant_p(*s2)) { int __c = (*s2); __res = __c < -128 || __c > 255 ? __c : (*__ctype_tolower_loc())[__c]; } else __res = tolower(*s2); } else __res = (*__ctype_tolower_loc())[(int)(*s2)]; __res; }));
      res = c1 - c2;
    } else {
      res = *s1 - *s2;
    }
    s1++;
    s2++;
    if (res) {
      if (s1 < done) {
        if (!(!(*(const unsigned char *)(s1) & 128)) || !(!(*(const unsigned char *)(s2) & 128))) {
          break;
        }
      } else
        if (((len < l1) && !(!(*(const unsigned char *)(s1) & 128))) || ((len < l2) && !(!(*(const unsigned char *)(s2) & 128)))) {
          break;
        }
      return res;
    }
  }
  i = s1 - done + len;
  if (i > 0) {
    if (!res && (s1 == done) && ((len == l1) || (!(*(const unsigned char *)(s1) & 128))) && ((len == l2) || (!(*(const unsigned char *)(s2) & 128)))) {
      return l1 - l2;
    }
    s1.-;
    s2.-;
    l1 -= i - 1;
    l2 -= i - 1;
  }
  ucs = ber_memalloc_x(((norm1 || l1 > l2) ? l1 : l2) * (sizeof((*ucs))), ctx);
  if (ucs == ((void *)0)) {
    return l1 > l2 ? 1 : -1;
  }
  for (i = 0, ulen = 0; i < l1; i += len, ulen++) {
    len = ((!(*(const unsigned char *)(s1 + i) & 128)) ? 1 : ldap_utf8_lentab[*(const unsigned char *)(s1 + i) ^ 128]);
    if (len == 0 || len > l1 - i) {
      ber_memfree_x(ucs, ctx);
      return -1;
    }
    ucs[ulen] = ldap_x_utf8_to_ucs4(s1 + i);
    if (ucs[ulen] == (2147483648U)) {
      ber_memfree_x(ucs, ctx);
      return -1;
    }
  }
  if (norm1) {
    ucsout1 = ucs;
    l1 = ulen;
    ucs = ber_memalloc_x(l2 * (sizeof((*ucs))), ctx);
    if (ucs == ((void *)0)) {
      ber_memfree_x(ucsout1, ctx);
      return l1 > l2 ? 1 : -1;
    }
  } else {
    uccompatdecomp(ucs, ulen, &ucsout1, &l1, ctx);
    l1 = uccanoncomp(ucsout1, l1);
  }
  for (i = 0, ulen = 0; i < l2; i += len, ulen++) {
    len = ((!(*(const unsigned char *)(s2 + i) & 128)) ? 1 : ldap_utf8_lentab[*(const unsigned char *)(s2 + i) ^ 128]);
    if (len == 0 || len > l2 - i) {
      ber_memfree_x(ucsout1, ctx);
      ber_memfree_x(ucs, ctx);
      return 1;
    }
    ucs[ulen] = ldap_x_utf8_to_ucs4(s2 + i);
    if (ucs[ulen] == (2147483648U)) {
      ber_memfree_x(ucsout1, ctx);
      ber_memfree_x(ucs, ctx);
      return 1;
    }
  }
  if (norm2) {
    ucsout2 = ucs;
    l2 = ulen;
  } else {
    uccompatdecomp(ucs, ulen, &ucsout2, &l2, ctx);
    l2 = uccanoncomp(ucsout2, l2);
    ber_memfree_x(ucs, ctx);
  }
  res = casefold ? ucstrncasecmp(ucsout1, ucsout2, l1 < l2 ? l1 : l2) : ucstrncmp(ucsout1, ucsout2, l1 < l2 ? l1 : l2);
  ber_memfree_x(ucsout1, ctx);
  ber_memfree_x(ucsout2, ctx);
  if (res != 0) {
    return res;
  }
  if (l1 == l2) {
    return 0;
  }
  return l1 > l2 ? 1 : -1;
}

c_tu_end sourceTU

end OpenLDAP.Liblunicode.Ucstr
