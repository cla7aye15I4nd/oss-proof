import C99.DSL

set_option maxRecDepth 2000000
set_option maxHeartbeats 0

namespace OpenLDAP.Libldap.Charray

open C99

c_tu_begin sourceTU "libraries/libldap/charray.c"


c_typedef unsigned long size_t;

c_pp "extern char * strncpy(char *restrict, const char *restrict, size_t) __attribute__((nothrow, nonnull(1, 2)));"
c_proto extern char * strncpy(char * __dest, const char * __src, size_t __n);

c_pp "extern unsigned long strlen(const char *) __attribute__((nothrow, pure, nonnull(1)));"
c_proto extern unsigned long strlen(const char * __s);

c_pp "extern int strcasecmp(const char *, const char *) __attribute__((nothrow, pure, nonnull(1, 2)));"
c_proto extern int strcasecmp(const char * __s1, const char * __s2);

c_typedef unsigned long ber_len_t;

c_proto extern void * ber_memalloc_x(ber_len_t s, void * ctx);

c_proto extern void * ber_memrealloc_x(void * p, ber_len_t s, void * ctx);

c_proto extern void ber_memfree_x(void * p, void * ctx);

c_proto extern char * ber_strdup_x(const char * arg0, void * ctx);

c_proto extern int ldap_charray_add(char * * * a, const char * s);

c_proto extern int ldap_charray_merge(char * * * a, char * * s);

c_proto extern void ldap_charray_free(char * * a);

c_proto extern int ldap_charray_inlist(char * * a, const char * s);

c_proto extern char * * ldap_charray_dup(char * * a);

c_proto extern char * * ldap_str2charray(const char * str, const char * brkstr);

c_proto extern char * ldap_charray2str(char * * array, const char * sep);

c_proto extern char * ldap_utf8_next(const char * arg0);

c_proto extern char * ldap_utf8_strpbrk(const char * str, const char * set);

c_proto extern char * ldap_utf8_strtok(char * sp, const char * sep, char * * last);

c_fn int ldap_charray_add(char * * * a, const char * s) {
  int n;
  if (*a == ((void *)0)) {
    *a = (char * *)(ber_memalloc_x((2 * (sizeof(char *))), ((void *)0)));
    n = 0;
    if (*a == ((void *)0)) {
      return -1;
    }
  } else {
    char * * new;
    for (n = 0; *a != ((void *)0) && (*a)[n] != ((void *)0); n++) {
      ;
    }
    new = (char * *)(ber_memrealloc_x(((char *)*a), ((n + 2) * (sizeof(char *))), ((void *)0)));
    if (new == ((void *)0)) {
      return -1;
    }
    *a = new;
  }
  (*a)[n] = (ber_strdup_x((s), ((void *)0)));
  if ((*a)[n] == ((void *)0)) {
    return 1;
  }
  (*a)[++n] = ((void *)0);
  return 0;
}

c_fn int ldap_charray_merge(char * * * a, char * * s) {
  int i;
  int n;
  int nn;
  char * * aa;
  for (n = 0; *a != ((void *)0) && (*a)[n] != ((void *)0); n++) {
    ;
  }
  for (nn = 0; s[nn] != ((void *)0); nn++) {
    ;
  }
  aa = (char * *)(ber_memrealloc_x(((char *)*a), ((n + nn + 1) * (sizeof(char *))), ((void *)0)));
  if (aa == ((void *)0)) {
    return -1;
  }
  *a = aa;
  for (i = 0; i < nn; i++) {
    (*a)[n + i] = (ber_strdup_x((s[i]), ((void *)0)));
    if ((*a)[n + i] == ((void *)0)) {
      for (.-i; i >= 0; i.-) {
        (ber_memfree_x(((*a)[n + i]), ((void *)0)));
        (*a)[n + i] = ((void *)0);
      }
      return -1;
    }
  }
  (*a)[n + nn] = ((void *)0);
  return 0;
}

c_fn void ldap_charray_free(char * * a) {
  char * * p;
  if (a == ((void *)0)) {
    return;
  }
  for (p = a; *p != ((void *)0); p++) {
    if (*p != ((void *)0)) {
      (ber_memfree_x((*p), ((void *)0)));
    }
  }
  (ber_memfree_x(((char *)a), ((void *)0)));
}

c_fn int ldap_charray_inlist(char * * a, const char * s) {
  int i;
  if (a == ((void *)0))
    return 0;
  for (i = 0; a[i] != ((void *)0); i++) {
    if (strcasecmp(s, a[i]) == 0) {
      return 1;
    }
  }
  return 0;
}

c_fn char * * ldap_charray_dup(char * * a) {
  int i;
  char * * new;
  for (i = 0; a[i] != ((void *)0); i++)
    ;
  new = (char * *)(ber_memalloc_x(((i + 1) * (sizeof(char *))), ((void *)0)));
  if (new == ((void *)0)) {
    return ((void *)0);
  }
  for (i = 0; a[i] != ((void *)0); i++) {
    new[i] = (ber_strdup_x((a[i]), ((void *)0)));
    if (new[i] == ((void *)0)) {
      for (.-i; i >= 0; i.-) {
        (ber_memfree_x((new[i]), ((void *)0)));
      }
      (ber_memfree_x((new), ((void *)0)));
      return ((void *)0);
    }
  }
  new[i] = ((void *)0);
  return (new);
}

c_fn char * * ldap_str2charray(const char * str_in, const char * brkstr) {
  char * * res;
  char * str;
  char * s;
  char * lasts;
  int i;
  str = (ber_strdup_x((str_in), ((void *)0)));
  if (str == ((void *)0)) {
    return ((void *)0);
  }
  i = 1;
  for (s = str; ; ((s) = ((!(*(const unsigned char *)(s) & 128)) ? (char *)(s) + 1 : ldap_utf8_next((s))))) {
    s = ldap_utf8_strpbrk(s, brkstr);
    if (!s)
      break;
    i++;
  }
  res = (char * *)(ber_memalloc_x(((i + 1) * (sizeof(char *))), ((void *)0)));
  if (res == ((void *)0)) {
    (ber_memfree_x((str), ((void *)0)));
    return ((void *)0);
  }
  i = 0;
  for (s = ldap_utf8_strtok(str, brkstr, &lasts); s != ((void *)0); s = ldap_utf8_strtok(((void *)0), brkstr, &lasts)) {
    res[i] = (ber_strdup_x((s), ((void *)0)));
    if (res[i] == ((void *)0)) {
      for (.-i; i >= 0; i.-) {
        (ber_memfree_x((res[i]), ((void *)0)));
      }
      (ber_memfree_x((res), ((void *)0)));
      (ber_memfree_x((str), ((void *)0)));
      return ((void *)0);
    }
    i++;
  }
  res[i] = ((void *)0);
  (ber_memfree_x((str), ((void *)0)));
  return (res);
}

c_fn char * ldap_charray2str(char * * a, const char * sep) {
  char * s;
  char * * v;
  char * p;
  int len;
  int slen;
  if (sep == ((void *)0))
    sep = " ";
  slen = strlen(sep);
  len = 0;
  for (v = a; *v != ((void *)0); v++) {
    len += strlen(*v) + slen;
  }
  if (len == 0) {
    return ((void *)0);
  }
  len -= slen;
  s = (ber_memalloc_x((len + 1), ((void *)0)));
  if (s == ((void *)0)) {
    return ((void *)0);
  }
  p = s;
  for (v = a; *v != ((void *)0); v++) {
    if (v != a) {
      strncpy(p, sep, slen);
      p += slen;
    }
    len = strlen(*v);
    strncpy(p, *v, len);
    p += len;
  }
  *p = '\x00';
  return s;
}

c_tu_end sourceTU

end OpenLDAP.Libldap.Charray
