import C99.DSL

set_option maxRecDepth 2000000
set_option maxHeartbeats 0

namespace OpenLDAP.Libldap.Utf8

open C99

c_tu_begin sourceTU "libraries/libldap/utf-8.c"

c_typedef int ber_int_t;

c_typedef unsigned long ber_len_t;

c_typedef ber_int_t ldap_ucs4_t;

c_proto extern ldap_ucs4_t ldap_x_utf8_to_ucs4(const char * p);

c_proto extern int ldap_x_ucs4_to_utf8(ldap_ucs4_t c, char * buf);

c_struct berval {
  ber_len_t bv_len;
  char * bv_val;
};

c_proto extern void * ber_memalloc_x(ber_len_t s, void * ctx);

c_proto extern int ldap_ucs_to_utf8s(struct berval * ucs, int csize, struct berval * utf8s);

c_proto extern ber_len_t ldap_utf8_bytes(const char * arg0);

c_proto extern ber_len_t ldap_utf8_chars(const char * arg0);

c_proto extern int ldap_utf8_offset(const char * arg0);

c_proto extern int ldap_utf8_charlen(const char * arg0);

c_proto extern int ldap_utf8_charlen2(const char * arg0);

c_proto extern int ldap_utf8_copy(char * arg0, const char * arg1);

c_proto extern char * ldap_utf8_next(const char * arg0);

c_proto extern char * ldap_utf8_prev(const char * arg0);

c_proto extern int ldap_utf8_isascii(const char * arg0);

c_proto extern int ldap_utf8_isalpha(const char * arg0);

c_proto extern int ldap_utf8_isalnum(const char * arg0);

c_proto extern int ldap_utf8_isdigit(const char * arg0);

c_proto extern int ldap_utf8_isxdigit(const char * arg0);

c_proto extern int ldap_utf8_isspace(const char * arg0);

c_proto extern ber_len_t ldap_utf8_strcspn(const char * str, const char * set);

c_proto extern ber_len_t ldap_utf8_strspn(const char * str, const char * set);

c_proto extern char * ldap_utf8_strchr(const char * str, const char * chr);

c_proto extern char * ldap_utf8_strpbrk(const char * str, const char * set);

c_proto extern char * ldap_utf8_strtok(char * sp, const char * sep, char * * last);

c_global extern const char ldap_utf8_lentab[128];

c_global extern const char ldap_utf8_mintab[32];

c_fn ber_len_t ldap_utf8_bytes(const char * p) {
  ber_len_t bytes;
  for (bytes = 0; p[bytes]; bytes++) {
    ;
  }
  return bytes;
}

c_fn ber_len_t ldap_utf8_chars(const char * p) {
  ber_len_t chars = 0;
  for (; *p; ((p) = ((!(*(const unsigned char *)(p) & 128)) ? (char *)(p) + 1 : ldap_utf8_next((p))))) {
    chars++;
  }
  return chars;
}

c_fn int ldap_utf8_offset(const char * p) {
  return ((!(*(const unsigned char *)(p) & 128)) ? (char *)(p) + 1 : ldap_utf8_next((p))) - p;
}

c_global const char ldap_utf8_lentab[128] = {
  0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 2, 2, 2, 2, 2, 2,
  2, 2, 2, 2, 2, 2, 2, 2,
  2, 2, 2, 2, 2, 2, 2, 2,
  2, 2, 2, 2, 2, 2, 2, 2,
  3, 3, 3, 3, 3, 3, 3, 3,
  3, 3, 3, 3, 3, 3, 3, 3,
  4, 4, 4, 4, 4, 4, 4, 4,
  5, 5, 5, 5, 6, 6, 0, 0
};

c_fn int ldap_utf8_charlen(const char * p) {
  if (!(*p & 128))
    return 1;
  return ldap_utf8_lentab[*(const unsigned char *)p ^ 128];
}

c_global const char ldap_utf8_mintab[32] = {
  (char)32, (char)128, (char)128, (char)128, (char)128, (char)128, (char)128, (char)128,
  (char)128, (char)128, (char)128, (char)128, (char)128, (char)128, (char)128, (char)128,
  (char)48, (char)128, (char)128, (char)128, (char)128, (char)128, (char)128, (char)128,
  (char)56, (char)128, (char)128, (char)128, (char)60, (char)128, (char)0, (char)0
};

c_fn int ldap_utf8_charlen2(const char * p) {
  int i = ((!(*(const unsigned char *)(p) & 128)) ? 1 : ldap_utf8_lentab[*(const unsigned char *)(p) ^ 128]);
  if (i > 2) {
    if (!(ldap_utf8_mintab[*p & 31] & p[1]))
      i = 0;
  }
  return i;
}

c_fn ldap_ucs4_t ldap_x_utf8_to_ucs4(const char * p) {
  const unsigned char * c = (const unsigned char *)p;
  ldap_ucs4_t ch;
  int len;
  int i;
  static unsigned char mask[7] = { 0, 127, 31, 15, 7, 3, 1 };
  len = (((len = ((!(*(const unsigned char *)(p) & 128)) ? 1 : ldap_utf8_lentab[*(const unsigned char *)(p) ^ 128])) < 3 || (ldap_utf8_mintab[*(const unsigned char *)(p) & 31] & (p)[1])) ? len : 0);
  if (len == 0)
    return (2147483648U);
  ch = c[0] & mask[len];
  for (i = 1; i < len; i++) {
    if ((c[i] & 192) != 128) {
      return (2147483648U);
    }
    ch <<= 6;
    ch |= c[i] & 63;
  }
  return ch;
}

c_fn int ldap_x_ucs4_to_utf8(ldap_ucs4_t c, char * buf) {
  int len = 0;
  unsigned char * p = (unsigned char *)buf;
  if (c < 0)
    return 0;
  if (buf == ((void *)0)) {
    if (c < 128)
      return 1;
    else
      if (c < 2048)
        return 2;
      else
        if (c < 65536)
          return 3;
        else
          if (c < 2097152)
            return 4;
          else
            if (c < 67108864)
              return 5;
            else
              return 6;
  }
  if (c < 128) {
    p[len++] = c;
  } else
    if (c < 2048) {
      p[len++] = 192 | (c >> 6);
      p[len++] = 128 | (c & 63);
    } else
      if (c < 65536) {
        p[len++] = 224 | (c >> 12);
        p[len++] = 128 | ((c >> 6) & 63);
        p[len++] = 128 | (c & 63);
      } else
        if (c < 2097152) {
          p[len++] = 240 | (c >> 18);
          p[len++] = 128 | ((c >> 12) & 63);
          p[len++] = 128 | ((c >> 6) & 63);
          p[len++] = 128 | (c & 63);
        } else
          if (c < 67108864) {
            p[len++] = 248 | (c >> 24);
            p[len++] = 128 | ((c >> 18) & 63);
            p[len++] = 128 | ((c >> 12) & 63);
            p[len++] = 128 | ((c >> 6) & 63);
            p[len++] = 128 | (c & 63);
          } else {
            p[len++] = 252 | (c >> 30);
            p[len++] = 128 | ((c >> 24) & 63);
            p[len++] = 128 | ((c >> 18) & 63);
            p[len++] = 128 | ((c >> 12) & 63);
            p[len++] = 128 | ((c >> 6) & 63);
            p[len++] = 128 | (c & 63);
          }
  return len;
}

c_fn int ldap_ucs_to_utf8s(struct berval * ucs, int csize, struct berval * utf8s) {
  unsigned char * in;
  unsigned char * end;
  char * ptr;
  ldap_ucs4_t u;
  unsigned int uv;
  int i;
  ber_len_t l = 0;
  utf8s->bv_val = ((void *)0);
  utf8s->bv_len = 0;
  if (csize != 1 && csize != 2 && csize != 4)
    return (-9);
  in = (unsigned char *)ucs->bv_val;
  end = in + (ucs->bv_len & ~(ber_len_t)(csize - 1));
  for (; in < end; ) {
    uv = *in++;
    if (csize > 1) {
      uv <<= 8;
      uv |= *in++;
    }
    if (csize > 2) {
      uv <<= 8;
      uv |= *in++;
      uv <<= 8;
      uv |= *in++;
    }
    if (uv > 2147483647U)
      return 21;
    u = (ldap_ucs4_t)uv;
    i = u < 0 ? 0 : (u < 128 ? 1 : (u < 2048 ? 2 : (u < 65536 ? 3 : (u < 2097152 ? 4 : (u < 67108864 ? 5 : 6)))));
    if (i == 0)
      return 21;
    if (l > (ber_len_t)-1 - 1 - (ber_len_t)i)
      return (-10);
    l += i;
  }
  utf8s->bv_val = (ber_memalloc_x((l + 1), ((void *)0)));
  if (utf8s->bv_val == ((void *)0))
    return (-10);
  utf8s->bv_len = l;
  ptr = utf8s->bv_val;
  for (in = (unsigned char *)ucs->bv_val; in < end; ) {
    uv = *in++;
    if (csize > 1) {
      uv <<= 8;
      uv |= *in++;
    }
    if (csize > 2) {
      uv <<= 8;
      uv |= *in++;
      uv <<= 8;
      uv |= *in++;
    }
    u = (ldap_ucs4_t)uv;
    ptr += ldap_x_ucs4_to_utf8(u, ptr);
  }
  *ptr = '\x00';
  return 0;
}

c_fn char * ldap_utf8_next(const char * p) {
  int i;
  const unsigned char * u = (const unsigned char *)p;
  if ((!(*(const unsigned char *)(u) & 128))) {
    return (char *)&p[1];
  }
  for (i = 1; i < 6; i++) {
    if ((u[i] & 192) != 128) {
      return (char *)&p[i];
    }
  }
  return (char *)&p[i];
}

c_fn char * ldap_utf8_prev(const char * p) {
  int i;
  const unsigned char * u = (const unsigned char *)p;
  for (i = -1; i > -6; i.-) {
    if ((u[i] & 192) != 128) {
      return (char *)&p[i];
    }
  }
  return (char *)&p[i];
}

c_fn int ldap_utf8_copy(char * dst, const char * src) {
  int i;
  const unsigned char * u = (const unsigned char *)src;
  dst[0] = src[0];
  if ((!(*(const unsigned char *)(u) & 128))) {
    return 1;
  }
  for (i = 1; i < 6; i++) {
    if ((u[i] & 192) != 128) {
      return i;
    }
    dst[i] = src[i];
  }
  return i;
}

c_fn int ldap_utf8_isascii(const char * p) {
  unsigned int c = *(const unsigned char *)p;
  return (!((c) & 128));
}

c_fn int ldap_utf8_isdigit(const char * p) {
  unsigned int c = *(const unsigned char *)p;
  if (!(!((c) & 128)))
    return 0;
  return ((c) >= '0' && (c) <= '9');
}

c_fn int ldap_utf8_isxdigit(const char * p) {
  unsigned int c = *(const unsigned char *)p;
  if (!(!((c) & 128)))
    return 0;
  return (((c) >= '0' && (c) <= '9') || ((c) >= 'a' && (c) <= 'f') || ((c) >= 'A' && (c) <= 'F'));
}

c_fn int ldap_utf8_isspace(const char * p) {
  unsigned int c = *(const unsigned char *)p;
  if (!(!((c) & 128)))
    return 0;
  switch (c) {
  case ' ':
  case '\x09':
  case '\x0a':
  case '\x0d':
  case '\x0b':
  case '\x0c':
    return 1;
  }
  return 0;
}

c_fn int ldap_utf8_isalpha(const char * p) {
  unsigned int c = *(const unsigned char *)p;
  if (!(!((c) & 128)))
    return 0;
  return (((c) >= 'a' && (c) <= 'z') || ((c) >= 'A' && (c) <= 'Z'));
}

c_fn int ldap_utf8_isalnum(const char * p) {
  unsigned int c = *(const unsigned char *)p;
  if (!(!((c) & 128)))
    return 0;
  return ((((c) >= 'a' && (c) <= 'z') || ((c) >= 'A' && (c) <= 'Z')) || ((c) >= '0' && (c) <= '9'));
}

c_fn int ldap_utf8_islower(const char * p) {
  unsigned int c = *(const unsigned char *)p;
  if (!(!((c) & 128)))
    return 0;
  return ((c) >= 'a' && (c) <= 'z');
}

c_fn int ldap_utf8_isupper(const char * p) {
  unsigned int c = *(const unsigned char *)p;
  if (!(!((c) & 128)))
    return 0;
  return ((c) >= 'A' && (c) <= 'Z');
}

c_fn char * ldap_utf8_strchr(const char * str, const char * chr) {
  for (; *str != '\x00'; ((str) = ((!(*(const unsigned char *)(str) & 128)) ? (char *)(str) + 1 : ldap_utf8_next((str))))) {
    if (ldap_x_utf8_to_ucs4(str) == ldap_x_utf8_to_ucs4(chr)) {
      return (char *)str;
    }
  }
  return ((void *)0);
}

c_fn ber_len_t ldap_utf8_strcspn(const char * str, const char * set) {
  const char * cstr;
  const char * cset;
  for (cstr = str; *cstr != '\x00'; ((cstr) = ((!(*(const unsigned char *)(cstr) & 128)) ? (char *)(cstr) + 1 : ldap_utf8_next((cstr))))) {
    for (cset = set; *cset != '\x00'; ((cset) = ((!(*(const unsigned char *)(cset) & 128)) ? (char *)(cset) + 1 : ldap_utf8_next((cset))))) {
      if (ldap_x_utf8_to_ucs4(cstr) == ldap_x_utf8_to_ucs4(cset)) {
        return cstr - str;
      }
    }
  }
  return cstr - str;
}

c_fn ber_len_t ldap_utf8_strspn(const char * str, const char * set) {
  const char * cstr;
  const char * cset;
  for (cstr = str; *cstr != '\x00'; ((cstr) = ((!(*(const unsigned char *)(cstr) & 128)) ? (char *)(cstr) + 1 : ldap_utf8_next((cstr))))) {
    for (cset = set; ; ((cset) = ((!(*(const unsigned char *)(cset) & 128)) ? (char *)(cset) + 1 : ldap_utf8_next((cset))))) {
      if (*cset == '\x00') {
        return cstr - str;
      }
      if (ldap_x_utf8_to_ucs4(cstr) == ldap_x_utf8_to_ucs4(cset)) {
        break;
      }
    }
  }
  return cstr - str;
}

c_fn char * ldap_utf8_strpbrk(const char * str, const char * set) {
  for (; *str != '\x00'; ((str) = ((!(*(const unsigned char *)(str) & 128)) ? (char *)(str) + 1 : ldap_utf8_next((str))))) {
    const char * cset;
    for (cset = set; *cset != '\x00'; ((cset) = ((!(*(const unsigned char *)(cset) & 128)) ? (char *)(cset) + 1 : ldap_utf8_next((cset))))) {
      if (ldap_x_utf8_to_ucs4(str) == ldap_x_utf8_to_ucs4(cset)) {
        return (char *)str;
      }
    }
  }
  return ((void *)0);
}

c_fn char * ldap_utf8_strtok(char * str, const char * sep, char * * last) {
  char * begin;
  char * end;
  if (last == ((void *)0))
    return ((void *)0);
  begin = str ? str : *last;
  begin += ldap_utf8_strspn(begin, sep);
  if (*begin == '\x00') {
    *last = ((void *)0);
    return ((void *)0);
  }
  end = &begin[ldap_utf8_strcspn(begin, sep)];
  if (*end != '\x00') {
    char * next = ((!(*(const unsigned char *)(end) & 128)) ? (char *)(end) + 1 : ldap_utf8_next((end)));
    *end = '\x00';
    end = next;
  }
  *last = end;
  return begin;
}

c_tu_end sourceTU

end OpenLDAP.Libldap.Utf8
