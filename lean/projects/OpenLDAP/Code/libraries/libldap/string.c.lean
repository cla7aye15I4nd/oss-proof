import C99.DSL

set_option maxRecDepth 2000000
set_option maxHeartbeats 0

namespace OpenLDAP.Libldap.String

open C99

c_tu_begin sourceTU "libraries/libldap/string.c"

c_typedef int __int32_t;

c_pp "extern void __assert_fail(const char *, const char *, unsigned int, const char *) __attribute__((nothrow, cold, noreturn));"
c_proto extern void __assert_fail(const char * __assertion, const char * __file, unsigned int __line, const char * __function);

c_pp "extern unsigned long strspn(const char *, const char *) __attribute__((nothrow, pure, nonnull(1, 2)));"
c_proto extern unsigned long strspn(const char * __s, const char * __accept);

c_pp "extern char * strpbrk(const char *, const char *) __attribute__((nothrow, pure, nonnull(1, 2)));"
c_proto extern char * strpbrk(const char * __s, const char * __accept);

c_proto extern char * ldap_pvt_strtok(char * str, const char * delim, char * * pos);

c_pp "extern const __int32_t ** __ctype_tolower_loc(void) __attribute__((nothrow, const));"
c_proto extern const __int32_t * * __ctype_tolower_loc(void);

c_pp "extern const __int32_t ** __ctype_toupper_loc(void) __attribute__((nothrow, const));"
c_proto extern const __int32_t * * __ctype_toupper_loc(void);

c_pp "extern int tolower(int) __attribute__((nothrow));"
c_proto extern int tolower(int __c);

c_pp "extern int toupper(int) __attribute__((nothrow));"
c_proto extern int toupper(int __c);

c_pp "extern inline int tolower(int) __attribute__((gnu_inline, nothrow));"
c_pp "extern inline __attribute__((gnu_inline)) int tolower(int __c) {"
c_pp "  return __c >= -128 && __c < 256 ? (*__ctype_tolower_loc())[__c] : __c;"
c_pp "}"

c_pp "extern inline int toupper(int) __attribute__((gnu_inline, nothrow));"
c_pp "extern inline __attribute__((gnu_inline)) int toupper(int __c) {"
c_pp "  return __c >= -128 && __c < 256 ? (*__ctype_toupper_loc())[__c] : __c;"
c_pp "}"

c_typedef unsigned long ber_len_t;

c_struct berval {
  ber_len_t bv_len;
  char * bv_val;
};

c_proto extern char * ldap_pvt_str2upper(char * str);

c_proto extern char * ldap_pvt_str2lower(char * str);

c_proto extern struct berval * ldap_pvt_str2upperbv(char * str, struct berval * bv);

c_proto extern struct berval * ldap_pvt_str2lowerbv(char * str, struct berval * bv);

c_fn char * ldap_pvt_strtok(char * str, const char * delim, char * * pos) {
  char * p;
  if (pos == ((void *)0)) {
    return ((void *)0);
  }
  if (str == ((void *)0)) {
    if (*pos == ((void *)0)) {
      return ((void *)0);
    }
    str = *pos;
  }
  str += strspn(str, delim);
  if (*str == '\x00') {
    return ((void *)0);
  }
  p = strpbrk(str, delim);
  if (p == ((void *)0)) {
    *pos = ((void *)0);
  } else {
    *p = '\x00';
    *pos = p + 1;
  }
  return str;
}

c_fn char * ldap_pvt_str2upper(char * str) {
  char * s;
  if (str) {
    for (s = str; *s; s++) {
      *s = (__c_stmt_expr({ int __res; if ((sizeof(((unsigned char)*s))) > 1) { if (__builtin_constant_p((unsigned char)*s)) { int __c = ((unsigned char)*s); __res = __c < -128 || __c > 255 ? __c : (*__ctype_toupper_loc())[__c]; } else __res = toupper((unsigned char)*s); } else __res = (*__ctype_toupper_loc())[(int)((unsigned char)*s)]; __res; }));
    }
  }
  return (str);
}

c_fn struct berval * ldap_pvt_str2upperbv(char * str, struct berval * bv) {
  char * s = ((void *)0);
  ((void)(sizeof(((bv != ((void *)0)) ? 1 : 0))), __c_stmt_expr({ if (bv != ((void *)0)) { } else __assert_fail("bv != NULL", "string.c", 129, __PRETTY_FUNCTION__); }));
  if (str) {
    for (s = str; *s; s++) {
      *s = (__c_stmt_expr({ int __res; if ((sizeof(((unsigned char)*s))) > 1) { if (__builtin_constant_p((unsigned char)*s)) { int __c = ((unsigned char)*s); __res = __c < -128 || __c > 255 ? __c : (*__ctype_toupper_loc())[__c]; } else __res = toupper((unsigned char)*s); } else __res = (*__ctype_toupper_loc())[(int)((unsigned char)*s)]; __res; }));
    }
  }
  bv->bv_val = str;
  bv->bv_len = (ber_len_t)(s - str);
  return (bv);
}

c_fn char * ldap_pvt_str2lower(char * str) {
  char * s;
  if (str) {
    for (s = str; *s; s++) {
      *s = (__c_stmt_expr({ int __res; if ((sizeof(((unsigned char)*s))) > 1) { if (__builtin_constant_p((unsigned char)*s)) { int __c = ((unsigned char)*s); __res = __c < -128 || __c > 255 ? __c : (*__ctype_tolower_loc())[__c]; } else __res = tolower((unsigned char)*s); } else __res = (*__ctype_tolower_loc())[(int)((unsigned char)*s)]; __res; }));
    }
  }
  return (str);
}

c_fn struct berval * ldap_pvt_str2lowerbv(char * str, struct berval * bv) {
  char * s = ((void *)0);
  ((void)(sizeof(((bv != ((void *)0)) ? 1 : 0))), __c_stmt_expr({ if (bv != ((void *)0)) { } else __assert_fail("bv != NULL", "string.c", 164, __PRETTY_FUNCTION__); }));
  if (str) {
    for (s = str; *s; s++) {
      *s = (__c_stmt_expr({ int __res; if ((sizeof(((unsigned char)*s))) > 1) { if (__builtin_constant_p((unsigned char)*s)) { int __c = ((unsigned char)*s); __res = __c < -128 || __c > 255 ? __c : (*__ctype_tolower_loc())[__c]; } else __res = tolower((unsigned char)*s); } else __res = (*__ctype_tolower_loc())[(int)((unsigned char)*s)]; __res; }));
    }
  }
  bv->bv_val = str;
  bv->bv_len = (ber_len_t)(s - str);
  return (bv);
}

c_tu_end sourceTU

end OpenLDAP.Libldap.String
