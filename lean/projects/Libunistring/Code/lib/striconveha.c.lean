import C99.DSL

set_option maxRecDepth 2000000
set_option maxHeartbeats 0

namespace Libunistring.Lib.Striconveha

open C99

c_tu_begin sourceTU "lib/striconveha.c"


c_typedef unsigned long size_t;

c_pp "extern void * malloc(size_t) __attribute__((nothrow, malloc));"
c_proto extern void * malloc(size_t __size);

c_enum iconv_ilseq_handler { iconveh_error, iconveh_question_mark, iconveh_escape_sequence, iconveh_replacement_character };

c_proto extern int libunistring_mem_iconveha(const char * src, size_t srclen, const char * from_codeset, const char * to_codeset, _Bool transliterate, enum iconv_ilseq_handler handler, size_t * offsets, char * * resultp, size_t * lengthp);

c_pp "extern char * libunistring_str_iconveha(const char *, const char *, const char *, _Bool, enum iconv_ilseq_handler) __attribute__((malloc));"
c_proto extern char * libunistring_str_iconveha(const char * src, const char * from_codeset, const char * to_codeset, _Bool transliterate, enum iconv_ilseq_handler handler);

c_proto extern int libunistring_uniconv_register_autodetect(const char * name, const char *const * try_in_order);

c_pp "extern int * __errno_location(void) __attribute__((nothrow, const));"
c_proto extern int * __errno_location(void);

c_pp "extern void * memcpy(void *restrict, const void *restrict, size_t) __attribute__((nothrow, nonnull(1, 2)));"
c_proto extern void * memcpy(void * __dest, const void * __src, size_t __n);

c_pp "extern int memcmp(const void *, const void *, size_t) __attribute__((nothrow, pure, nonnull(1, 2)));"
c_proto extern int memcmp(const void * __s1, const void * __s2, size_t __n);

c_pp "extern int strcmp(const char *, const char *) __attribute__((nothrow, pure, nonnull(1, 2)));"
c_proto extern int strcmp(const char * __s1, const char * __s2);

c_pp "extern char * strdup(const char *) __attribute__((nothrow, malloc, nonnull(1)));"
c_proto extern char * strdup(const char * __s);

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

c_pp "inline const char * libunistring__gl_strnul(const char *) __attribute__((pure, nonnull(1)));"
c_pp "inline"
c_proto const char * libunistring__gl_strnul(const char * string);

c_pp "inline"
c_fn const char * libunistring__gl_strnul(const char * string) {
  return string + strlen(string);
}

c_typedef unsigned long uintptr_t;

c_proto extern void libunistring_freea(void * p);

c_pp "extern void * libunistring_mmalloca(size_t) __attribute__((malloc, alloc_size(1)));"
c_proto extern void * libunistring_mmalloca(size_t n);

c_enum {
  sa_alignment_long = (__alignof(long)),
  sa_alignment_double = (__alignof(double)),
  sa_alignment_longlong = (__alignof(long long)),
  sa_alignment_longdouble = (__alignof(long double)),
  sa_alignment_max = 16
};

c_pp "extern int libunistring_c_strcasecmp(const char *, const char *) __attribute__((pure));"
c_proto extern int libunistring_c_strcasecmp(const char * s1, const char * s2);

c_proto extern int libunistring_mem_iconveh(const char * src, size_t srclen, const char * from_codeset, const char * to_codeset, enum iconv_ilseq_handler handler, size_t * offsets, char * * resultp, size_t * lengthp);

c_pp "extern char * libunistring_str_iconveh(const char *, const char *, const char *, enum iconv_ilseq_handler) __attribute__((malloc));"
c_proto extern char * libunistring_str_iconveh(const char * src, const char * from_codeset, const char * to_codeset, enum iconv_ilseq_handler handler);

c_struct autodetect_alias {
  struct autodetect_alias * next;
  const char * name;
  const char *const * encodings_to_try;
};

c_global static const char *const autodetect_utf8_try[3] = { "UTF-8", "ISO-8859-1", ((void *)0) };

c_global static const char *const autodetect_jp_try[4] = { "ISO-2022-JP-2", "EUC-JP", "SHIFT_JIS", ((void *)0) };

c_global static const char *const autodetect_kr_try[3] = { "ISO-2022-KR", "EUC-KR", ((void *)0) };

c_global static struct autodetect_alias autodetect_predefined[3] = { { &autodetect_predefined[1], "autodetect_utf8", autodetect_utf8_try }, { &autodetect_predefined[2], "autodetect_jp", autodetect_jp_try }, { ((void *)0), "autodetect_kr", autodetect_kr_try } };

c_global static struct autodetect_alias * autodetect_list = &autodetect_predefined[0];

c_global static struct autodetect_alias * * autodetect_list_end = &autodetect_predefined[((sizeof((autodetect_predefined))) / (sizeof((autodetect_predefined[0])))) - 1].next;

c_fn int libunistring_uniconv_register_autodetect(const char * name, const char *const * try_in_order) {
  if (try_in_order[0] == ((void *)0)) {
    (*__errno_location()) = 22;
    return -1;
  }
  size_t namelen = strlen(name) + 1;
  size_t memneed = (sizeof(struct autodetect_alias)) + namelen + (sizeof(char *));
  size_t listlen;
  {
    size_t i;
    for (i = 0; try_in_order[i] != ((void *)0); i++)
      memneed += (sizeof(char *)) + strlen(try_in_order[i]) + 1;
    listlen = i;
  }
  void * memory = malloc(memneed);
  if (memory != ((void *)0)) {
    struct autodetect_alias * new_alias = memory;
    memory = new_alias + 1;
    const char * * new_try_in_order = memory;
    memory = new_try_in_order + listlen + 1;
    char * new_name = memcpy(memory, name, namelen);
    memory = new_name + namelen;
    {
      size_t i;
      for (i = 0; i < listlen; i++) {
        size_t len = strlen(try_in_order[i]) + 1;
        char * copy = memcpy(memory, try_in_order[i], len);
        new_try_in_order[i] = copy;
        memory = copy + len;
      }
      new_try_in_order[i] = ((void *)0);
    }
    new_alias->name = new_name;
    new_alias->encodings_to_try = new_try_in_order;
    new_alias->next = ((void *)0);
    *autodetect_list_end = new_alias;
    autodetect_list_end = &new_alias->next;
    return 0;
  } else {
    (*__errno_location()) = 12;
    return -1;
  }
}

c_fn static int mem_iconveha_notranslit(const char * src, size_t srclen, const char * from_codeset, const char * to_codeset, enum iconv_ilseq_handler handler, size_t * offsets, char * * resultp, size_t * lengthp) {
  int retval = libunistring_mem_iconveh(src, srclen, from_codeset, to_codeset, handler, offsets, resultp, lengthp);
  if (retval >= 0 || (*__errno_location()) != 22)
    return retval;
  else {
    {
      struct autodetect_alias * alias = autodetect_list;
      for (; alias != ((void *)0); alias = alias->next)
        if (libunistring_streq(from_codeset, alias->name)) {
          if (handler != iconveh_error) {
            const char *const * encodings = alias->encodings_to_try;
            do {
              retval = mem_iconveha_notranslit(src, srclen, *encodings, to_codeset, iconveh_error, offsets, resultp, lengthp);
              if (!(retval < 0 && (*__errno_location()) == 84))
                return retval;
              encodings++;
            } while (*encodings != ((void *)0));
          }
          const char *const * encodings = alias->encodings_to_try;
          do {
            retval = mem_iconveha_notranslit(src, srclen, *encodings, to_codeset, handler, offsets, resultp, lengthp);
            if (!(retval < 0 && (*__errno_location()) == 84))
              return retval;
            encodings++;
          } while (*encodings != ((void *)0));
          return -1;
        }
    }
    (*__errno_location()) = 22;
    return -1;
  }
}

c_fn int libunistring_mem_iconveha(const char * src, size_t srclen, const char * from_codeset, const char * to_codeset, _Bool transliterate, enum iconv_ilseq_handler handler, size_t * offsets, char * * resultp, size_t * lengthp) {
  if (srclen == 0) {
    *lengthp = 0;
    return 0;
  }
  if (transliterate) {
    size_t len = strlen(to_codeset);
    char * to_codeset_suffixed = (char *)((len + 10 + 1) < 4032 - (2 * sa_alignment_max - 1) ? (void *)(((uintptr_t)(char *)__builtin_alloca((len + 10 + 1) + 2 * sa_alignment_max - 1) + (2 * sa_alignment_max - 1)) & ~(uintptr_t)(2 * sa_alignment_max - 1)) : libunistring_mmalloca(len + 10 + 1));
    if (to_codeset_suffixed == ((void *)0)) {
      (*__errno_location()) = 12;
      return -1;
    }
    memcpy(to_codeset_suffixed, to_codeset, len);
    memcpy(to_codeset_suffixed + len, "//TRANSLIT", 10 + 1);
    int retval = mem_iconveha_notranslit(src, srclen, from_codeset, to_codeset_suffixed, handler, offsets, resultp, lengthp);
    libunistring_freea(to_codeset_suffixed);
    return retval;
  } else
    return mem_iconveha_notranslit(src, srclen, from_codeset, to_codeset, handler, offsets, resultp, lengthp);
}

c_fn static char * str_iconveha_notranslit(const char * src, const char * from_codeset, const char * to_codeset, enum iconv_ilseq_handler handler) {
  char * result = libunistring_str_iconveh(src, from_codeset, to_codeset, handler);
  if (result != ((void *)0) || (*__errno_location()) != 22)
    return result;
  else {
    {
      struct autodetect_alias * alias = autodetect_list;
      for (; alias != ((void *)0); alias = alias->next)
        if (libunistring_streq(from_codeset, alias->name)) {
          if (handler != iconveh_error) {
            const char *const * encodings = alias->encodings_to_try;
            do {
              result = str_iconveha_notranslit(src, *encodings, to_codeset, iconveh_error);
              if (!(result == ((void *)0) && (*__errno_location()) == 84))
                return result;
              encodings++;
            } while (*encodings != ((void *)0));
          }
          const char *const * encodings = alias->encodings_to_try;
          do {
            result = str_iconveha_notranslit(src, *encodings, to_codeset, handler);
            if (!(result == ((void *)0) && (*__errno_location()) == 84))
              return result;
            encodings++;
          } while (*encodings != ((void *)0));
          return ((void *)0);
        }
    }
    (*__errno_location()) = 22;
    return ((void *)0);
  }
}

c_fn char * libunistring_str_iconveha(const char * src, const char * from_codeset, const char * to_codeset, _Bool transliterate, enum iconv_ilseq_handler handler) {
  if (*src == '\x00' || libunistring_c_strcasecmp(from_codeset, to_codeset) == 0) {
    char * result = strdup(src);
    if (result == ((void *)0))
      (*__errno_location()) = 12;
    return result;
  }
  if (transliterate) {
    size_t len = strlen(to_codeset);
    char * to_codeset_suffixed = (char *)((len + 10 + 1) < 4032 - (2 * sa_alignment_max - 1) ? (void *)(((uintptr_t)(char *)__builtin_alloca((len + 10 + 1) + 2 * sa_alignment_max - 1) + (2 * sa_alignment_max - 1)) & ~(uintptr_t)(2 * sa_alignment_max - 1)) : libunistring_mmalloca(len + 10 + 1));
    if (to_codeset_suffixed == ((void *)0)) {
      (*__errno_location()) = 12;
      return ((void *)0);
    }
    memcpy(to_codeset_suffixed, to_codeset, len);
    memcpy(to_codeset_suffixed + len, "//TRANSLIT", 10 + 1);
    char * result = str_iconveha_notranslit(src, from_codeset, to_codeset_suffixed, handler);
    libunistring_freea(to_codeset_suffixed);
    return result;
  } else
    return str_iconveha_notranslit(src, from_codeset, to_codeset, handler);
}

c_tu_end sourceTU

end Libunistring.Lib.Striconveha
