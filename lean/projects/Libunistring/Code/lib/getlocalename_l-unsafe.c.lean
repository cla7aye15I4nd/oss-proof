import C99.DSL

set_option maxRecDepth 2000000
set_option maxHeartbeats 0

namespace Libunistring.Lib.GetlocalenameLUnsafe

open C99

c_tu_begin sourceTU "lib/getlocalename_l-unsafe.c"


c_fwd struct __locale_data;

c_struct __locale_struct {
  struct __locale_data * __locales[13];
  const unsigned short * __ctype_b;
  const int * __ctype_tolower;
  const int * __ctype_toupper;
  const char * __names[13];
};

c_typedef struct __locale_struct * __locale_t;

c_typedef __locale_t locale_t;

c_typedef unsigned long size_t;

c_proto extern const char * libunistring_setlocale_null(int category);

c_enum storage { STORAGE_INDEFINITE, STORAGE_GLOBAL, STORAGE_THREAD, STORAGE_OBJECT };

c_struct string_with_storage {
  const char * value;
  enum storage storage;
};

c_proto extern struct string_with_storage libunistring_getlocalename_l_unsafe(int category, locale_t locale);

c_pp "inline"
c_fn unsigned char libunistring_stdc_rotate_left_uc(unsigned char v, unsigned int c) {
  return (((v) << ((c) & ((sizeof((v))) * 8 - 1))) | ((v) >> (-(c) & ((sizeof((v))) * 8 - 1))));
}

c_pp "inline"
c_fn unsigned short libunistring_stdc_rotate_left_us(unsigned short v, unsigned int c) {
  return (((v) << ((c) & ((sizeof((v))) * 8 - 1))) | ((v) >> (-(c) & ((sizeof((v))) * 8 - 1))));
}

c_pp "inline"
c_fn unsigned int libunistring_stdc_rotate_left_ui(unsigned int v, unsigned int c) {
  return (((v) << ((c) & ((sizeof((v))) * 8 - 1))) | ((v) >> (-(c) & ((sizeof((v))) * 8 - 1))));
}

c_pp "inline"
c_fn unsigned long libunistring_stdc_rotate_left_ul(unsigned long v, unsigned int c) {
  return (((v) << ((c) & ((sizeof((v))) * 8 - 1))) | ((v) >> (-(c) & ((sizeof((v))) * 8 - 1))));
}

c_pp "inline"
c_fn unsigned long long libunistring_stdc_rotate_left_ull(unsigned long long v, unsigned int c) {
  return (((v) << ((c) & ((sizeof((v))) * 8 - 1))) | ((v) >> (-(c) & ((sizeof((v))) * 8 - 1))));
}

c_pp "extern void abort(void) __attribute__((nothrow, cold, noreturn));"
c_proto extern void abort(void);

c_pp "extern int memcmp(const void *, const void *, size_t) __attribute__((nothrow, pure, nonnull(1, 2)));"
c_proto extern int memcmp(const void * __s1, const void * __s2, size_t __n);

c_pp "extern int strcmp(const char *, const char *) __attribute__((nothrow, pure, nonnull(1, 2)));"
c_proto extern int strcmp(const char * __s1, const char * __s2);

c_pp "extern unsigned long strlen(const char *) __attribute__((nothrow, pure, nonnull(1)));"
c_proto extern unsigned long strlen(const char * __s);

c_pp "inline"
c_fn _Bool libunistring_memeq(const void * __s1, const void * __s2, size_t __n) {
  return !memcmp(__s1, __s2, __n);
}

c_pp "inline"
c_fn _Bool libunistring_streq(const char * __s1, const char * __s2) {
  return !strcmp(__s1, __s2);
}

c_pp "inline const char * libunistring__gl_strnul(const char *) __attribute__((pure));"
c_pp "inline"
c_proto const char * libunistring__gl_strnul(const char * string);

c_pp "inline"
c_fn const char * libunistring__gl_strnul(const char * string) {
  return string + strlen(string);
}

c_typedef int nl_item;

c_proto extern char * nl_langinfo_l(nl_item __item, locale_t __l);

c_fn struct string_with_storage libunistring_getlocalename_l_unsafe(int category, locale_t locale) {
  if (category == 6)
    abort();
  if (locale != ((locale_t)-1L)) {
    const char * name = nl_langinfo_l(((((category)) << 16) | (((int)(-1) & 65535))), locale);
    if (name[0] == '\x00')
      name = locale->__names[category];
    return (struct string_with_storage){ name, STORAGE_OBJECT };
  } else {
    const char * name;
    name = libunistring_setlocale_null(category);
    if (name != ((void *)0))
      return (struct string_with_storage){ name, STORAGE_GLOBAL };
    else
      return (struct string_with_storage){ "", STORAGE_INDEFINITE };
  }
}

c_tu_end sourceTU

end Libunistring.Lib.GetlocalenameLUnsafe
