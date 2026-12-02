import C99.DSL
import Libunistring.Contract

set_option maxRecDepth 2000000
set_option maxHeartbeats 0

namespace Libunistring.Lib.LocalenameUnsafe

open C99 Machine

c_spec_lib C99.Spec

c_tu_begin sourceTU "lib/localename-unsafe.c"


c_pp "extern const char * libunistring_gl_locale_name_default(void) __attribute__((const));"
c_proto extern const char * libunistring_gl_locale_name_default(void);

c_proto extern const char * libunistring_gl_locale_name_unsafe(int category, const char * categoryname);

c_proto extern const char * libunistring_gl_locale_name_thread_unsafe(int category, const char * categoryname);

c_proto extern const char * libunistring_gl_locale_name_posix_unsafe(int category, const char * categoryname);

c_typedef unsigned long size_t;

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

c_pp "extern void abort(void) __attribute__((nothrow, cold, noreturn));"
c_proto extern void abort(void);

c_pp "extern locale_t uselocale(locale_t) __attribute__((nothrow));"
c_proto extern locale_t uselocale(locale_t __dataset);

c_proto extern const char * libunistring_setlocale_null_unlocked(int category);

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

c_enum storage { STORAGE_INDEFINITE, STORAGE_GLOBAL, STORAGE_THREAD, STORAGE_OBJECT };

c_struct string_with_storage {
  const char * value;
  enum storage storage;
};

c_proto extern struct string_with_storage libunistring_getlocalename_l_unsafe(int category, locale_t locale);

c_fn const char * libunistring_gl_locale_name_thread_unsafe(int category, const char * categoryname) {
  if (category == 6)
    abort();
  {
    locale_t thread_locale = uselocale(((void *)0));
    if (thread_locale != ((locale_t)-1L)) {
      struct string_with_storage ret = libunistring_getlocalename_l_unsafe(category, thread_locale);
      return ret.value;
    }
  }
  return ((void *)0);
}

c_fn const char * libunistring_gl_locale_name_posix_unsafe(int category, const char * categoryname) {
  if (category == 6)
    abort();
  {
    const char * locname;
    locname = libunistring_setlocale_null_unlocked(category);
    return locname;
  }
}

c_fn const char * libunistring_gl_locale_name_default(void)
  requires true;
  ensures cstring(ret);
{
  return "C";
}

c_fn const char * libunistring_gl_locale_name_unsafe(int category, const char * categoryname) {
  if (category == 6)
    abort();
  {
    const char * retval = libunistring_gl_locale_name_thread_unsafe(category, categoryname);
    if (retval != ((void *)0))
      return retval;
  }
  {
    const char * retval = libunistring_gl_locale_name_posix_unsafe(category, categoryname);
    if (retval != ((void *)0))
      return retval;
  }
  return libunistring_gl_locale_name_default();
}

c_tu_end sourceTU

end Libunistring.Lib.LocalenameUnsafe
