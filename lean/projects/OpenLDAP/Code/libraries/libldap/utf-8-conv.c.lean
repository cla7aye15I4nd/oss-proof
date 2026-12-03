import C99.DSL

set_option maxRecDepth 2000000
set_option maxHeartbeats 0

namespace OpenLDAP.Libldap.Utf8Conv

open C99

c_tu_begin sourceTU "libraries/libldap/utf-8-conv.c"


c_typedef unsigned long size_t;

c_typedef int wchar_t;

c_pp "extern int mbtowc(wchar_t *restrict, const char *restrict, size_t) __attribute__((nothrow));"
c_proto extern int mbtowc(wchar_t * __pwc, const char * __s, size_t __n);

c_pp "extern int wctomb(char *, wchar_t) __attribute__((nothrow));"
c_proto extern int wctomb(char * __s, wchar_t __wchar);

c_pp "extern size_t mbstowcs(wchar_t *restrict, const char *restrict, size_t) __attribute__((nothrow));"
c_proto extern size_t mbstowcs(wchar_t * __pwcs, const char * __s, size_t __n);

c_pp "extern size_t wcstombs(char *restrict, const wchar_t *restrict, size_t) __attribute__((nothrow));"
c_proto extern size_t wcstombs(char * __s, const wchar_t * __pwcs, size_t __n);

c_pp "extern unsigned long strlen(const char *) __attribute__((nothrow, pure, nonnull(1)));"
c_proto extern unsigned long strlen(const char * __s);

c_typedef unsigned long ber_len_t;

c_proto extern void * ber_memalloc_x(ber_len_t s, void * ctx);

c_proto extern void ber_memfree_x(void * p, void * ctx);

c_global extern const char ldap_utf8_lentab[128];

c_global extern const char ldap_utf8_mintab[32];

c_proto extern int ldap_x_utf8_to_wc(wchar_t * wchar, const char * utf8char);

c_proto extern int ldap_x_utf8s_to_wcs(wchar_t * wcstr, const char * utf8str, size_t count);

c_proto extern int ldap_x_wc_to_utf8(char * utf8char, wchar_t wchar, size_t count);

c_proto extern int ldap_x_wcs_to_utf8s(char * utf8str, const wchar_t * wcstr, size_t count);

c_proto extern int ldap_x_utf8_to_mb(char * mbchar, const char * utf8char, int (*ldap_f_wctomb)(char *, wchar_t));

c_proto extern int ldap_x_utf8s_to_mbs(char * mbstr, const char * utf8str, size_t count, size_t (*ldap_f_wcstombs)(char *, const wchar_t *, size_t));

c_proto extern int ldap_x_mb_to_utf8(char * utf8char, const char * mbchar, size_t mbsize, int (*ldap_f_mbtowc)(wchar_t *, const char *, size_t));

c_proto extern int ldap_x_mbs_to_utf8s(char * utf8str, const char * mbstr, size_t count, size_t (*ldap_f_mbstowcs)(wchar_t *, const char *, size_t));

c_global static unsigned char mask[7] = { 0, 127, 31, 15, 7, 3, 1 };

c_fn int ldap_x_utf8_to_wc(wchar_t * wchar, const char * utf8char) {
  int utflen;
  int i;
  wchar_t ch;
  if (utf8char == ((void *)0))
    return -1;
  utflen = (((utflen = ((!(*(const unsigned char *)(utf8char) & 128)) ? 1 : ldap_utf8_lentab[*(const unsigned char *)(utf8char) ^ 128])) < 3 || (ldap_utf8_mintab[*(const unsigned char *)(utf8char) & 31] & (utf8char)[1])) ? utflen : 0);
  if (utflen == 0 || utflen > (int)((sizeof(wchar_t)) * 3 / 2))
    return -1;
  ch = (wchar_t)(utf8char[0] & mask[utflen]);
  for (i = 1; i < utflen; i++) {
    if ((utf8char[i] & 192) != 128)
      return -1;
    ch <<= 6;
    ch |= (wchar_t)(utf8char[i] & 63);
  }
  if (wchar)
    *wchar = ch;
  return utflen;
}

c_fn int ldap_x_utf8s_to_wcs(wchar_t * wcstr, const char * utf8str, size_t count) {
  size_t wclen = 0;
  int utflen;
  int i;
  wchar_t ch;
  if (utf8str == ((void *)0) || !*utf8str) {
    if (wcstr && count > 0)
      *wcstr = 0;
    return 0;
  }
  while (*utf8str && (wcstr == ((void *)0) || wclen < count)) {
    utflen = (((utflen = ((!(*(const unsigned char *)(utf8str) & 128)) ? 1 : ldap_utf8_lentab[*(const unsigned char *)(utf8str) ^ 128])) < 3 || (ldap_utf8_mintab[*(const unsigned char *)(utf8str) & 31] & (utf8str)[1])) ? utflen : 0);
    if (utflen == 0 || utflen > (int)((sizeof(wchar_t)) * 3 / 2))
      return -1;
    ch = (wchar_t)(utf8str[0] & mask[utflen]);
    for (i = 1; i < utflen; i++) {
      if ((utf8str[i] & 192) != 128)
        return -1;
      ch <<= 6;
      ch |= (wchar_t)(utf8str[i] & 63);
    }
    if (wcstr)
      wcstr[wclen] = ch;
    utf8str += utflen;
    wclen++;
  }
  if (wcstr && wclen < count)
    wcstr[wclen] = 0;
  return wclen;
}

c_fn int ldap_x_wc_to_utf8(char * utf8char, wchar_t wchar, size_t count) {
  int len = 0;
  if (utf8char == ((void *)0)) {
    if (wchar < 0)
      return -1;
    if (wchar < 128)
      return 1;
    if (wchar < 2048)
      return 2;
    if (wchar < 65536)
      return 3;
    if (wchar < 2097152)
      return 4;
    if (wchar < 67108864)
      return 5;
    return 6;
    return -1;
  }
  if (wchar < 0) {
    len = -1;
  } else
    if (wchar < 128) {
      if (count >= 1) {
        utf8char[len++] = (char)wchar;
      }
    } else
      if (wchar < 2048) {
        if (count >= 2) {
          utf8char[len++] = 192 | (wchar >> 6);
          utf8char[len++] = 128 | (wchar & 63);
        }
      } else
        if (wchar < 65536) {
          if (count >= 3) {
            utf8char[len++] = 224 | (wchar >> 12);
            utf8char[len++] = 128 | ((wchar >> 6) & 63);
            utf8char[len++] = 128 | (wchar & 63);
          }
        } else
          if (wchar < 2097152) {
            if (count >= 4) {
              utf8char[len++] = 240 | (wchar >> 18);
              utf8char[len++] = 128 | ((wchar >> 12) & 63);
              utf8char[len++] = 128 | ((wchar >> 6) & 63);
              utf8char[len++] = 128 | (wchar & 63);
            }
          } else
            if (wchar < 67108864) {
              if (count >= 5) {
                utf8char[len++] = 248 | (wchar >> 24);
                utf8char[len++] = 128 | ((wchar >> 18) & 63);
                utf8char[len++] = 128 | ((wchar >> 12) & 63);
                utf8char[len++] = 128 | ((wchar >> 6) & 63);
                utf8char[len++] = 128 | (wchar & 63);
              }
            } else {
              if (count >= 6) {
                utf8char[len++] = 252 | (wchar >> 30);
                utf8char[len++] = 128 | ((wchar >> 24) & 63);
                utf8char[len++] = 128 | ((wchar >> 18) & 63);
                utf8char[len++] = 128 | ((wchar >> 12) & 63);
                utf8char[len++] = 128 | ((wchar >> 6) & 63);
                utf8char[len++] = 128 | (wchar & 63);
              }
            }
  return len;
}

c_fn int ldap_x_wcs_to_utf8s(char * utf8str, const wchar_t * wcstr, size_t count) {
  int len = 0;
  int n;
  char * p = utf8str;
  wchar_t empty = 0;
  if (wcstr == ((void *)0))
    wcstr = &empty;
  if (utf8str == ((void *)0)) {
    while (*wcstr) {
      n = ldap_x_wc_to_utf8(((void *)0), *wcstr++, ((sizeof(wchar_t)) * 3 / 2));
      if (n == -1)
        return -1;
      len += n;
    }
    return len;
  }
  n = 1;
  while (*wcstr) {
    n = ldap_x_wc_to_utf8(p, *wcstr++, count);
    if (n <= 0)
      break;
    p += n;
    count -= n;
  }
  if (n == 0) {
    while (count.-)
      *p++ = 0;
  } else
    if (count)
      *p = 0;
  if (n == -1)
    return -1;
  return (p - utf8str);
}

c_fn int ldap_x_utf8_to_mb(char * mbchar, const char * utf8char, int (*f_wctomb)(char *, wchar_t)) {
  wchar_t wchar;
  int n;
  char tmp[6];
  if (f_wctomb == ((void *)0))
    f_wctomb = wctomb;
  n = ldap_x_utf8_to_wc(&wchar, utf8char);
  if (n == -1)
    return -1;
  if (mbchar == ((void *)0))
    n = f_wctomb(tmp, wchar);
  else
    n = f_wctomb(mbchar, wchar);
  return n;
}

c_fn int ldap_x_utf8s_to_mbs(char * mbstr, const char * utf8str, size_t count, size_t (*f_wcstombs)(char *, const wchar_t *, size_t)) {
  wchar_t * wcs;
  size_t wcsize;
  int n;
  if (f_wcstombs == ((void *)0))
    f_wcstombs = wcstombs;
  if (utf8str == ((void *)0) || *utf8str == 0) {
    if (mbstr && count > 0)
      *mbstr = 0;
    return 0;
  }
  wcsize = strlen(utf8str) + 1;
  wcs = (wchar_t *)(ber_memalloc_x((wcsize * (sizeof(wchar_t))), ((void *)0)));
  if (wcs == ((void *)0))
    return -1;
  n = ldap_x_utf8s_to_wcs(wcs, utf8str, wcsize);
  if (n != -1) {
    n = f_wcstombs(mbstr, wcs, count);
  }
  (ber_memfree_x((wcs), ((void *)0)));
  return n;
}

c_fn int ldap_x_mb_to_utf8(char * utf8char, const char * mbchar, size_t mbsize, int (*f_mbtowc)(wchar_t *, const char *, size_t)) {
  wchar_t wchar;
  int n;
  if (f_mbtowc == ((void *)0))
    f_mbtowc = mbtowc;
  if (mbsize == 0)
    return -1;
  if (mbchar == ((void *)0) || *mbchar == 0) {
    if (utf8char)
      *utf8char = 0;
    return 1;
  }
  n = f_mbtowc(&wchar, mbchar, mbsize);
  if (n == -1)
    return -1;
  n = ldap_x_wc_to_utf8(utf8char, wchar, ((sizeof(wchar_t)) * 3 / 2));
  return n;
}

c_fn int ldap_x_mbs_to_utf8s(char * utf8str, const char * mbstr, size_t count, size_t (*f_mbstowcs)(wchar_t *, const char *, size_t)) {
  wchar_t * wcs;
  int n;
  size_t wcsize;
  if (mbstr == ((void *)0))
    mbstr = "";
  if (f_mbstowcs == ((void *)0))
    f_mbstowcs = mbstowcs;
  wcsize = strlen(mbstr) + 1;
  wcs = (wchar_t *)(ber_memalloc_x((wcsize * (sizeof(wchar_t))), ((void *)0)));
  if (wcs == ((void *)0))
    return -1;
  n = f_mbstowcs(wcs, mbstr, wcsize);
  if (n != -1) {
    n = ldap_x_wcs_to_utf8s(utf8str, wcs, count);
  }
  (ber_memfree_x((wcs), ((void *)0)));
  return n;
}

c_tu_end sourceTU

end OpenLDAP.Libldap.Utf8Conv
