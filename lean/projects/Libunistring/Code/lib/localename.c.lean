import C99.DSL

set_option maxRecDepth 2000000
set_option maxHeartbeats 0

namespace Libunistring.Lib.Localename

open C99

c_tu_begin sourceTU "lib/localename.c"


c_proto extern const char * libunistring_gl_locale_name(int category, const char * categoryname);

c_proto extern const char * libunistring_gl_locale_name_thread(int category, const char * categoryname);

c_proto extern const char * libunistring_gl_locale_name_posix(int category, const char * categoryname);

c_pp "extern const char * libunistring_gl_locale_name_default(void) __attribute__((const));"
c_proto extern const char * libunistring_gl_locale_name_default(void);

c_proto extern const char * libunistring_gl_locale_name_thread_unsafe(int category, const char * categoryname);

c_proto extern const char * libunistring_gl_locale_name_posix_unsafe(int category, const char * categoryname);

c_typedef unsigned long size_t;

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

c_struct __pthread_internal_list {
  struct __pthread_internal_list * __prev;
  struct __pthread_internal_list * __next;
};

c_typedef struct __pthread_internal_list __pthread_list_t;

c_struct __pthread_mutex_s {
  int __lock;
  unsigned int __count;
  int __owner;
  unsigned int __nusers;
  int __kind;
  short __spins;
  short __unused;
  __pthread_list_t __list;
};

c_typedef union {
  struct __pthread_mutex_s __data;
  char __size[40];
  long __align;
} pthread_mutex_t;

c_pp "extern void * malloc(size_t) __attribute__((nothrow, malloc));"
c_proto extern void * malloc(size_t __size);

c_pp "extern void free(void *) __attribute__((nothrow));"
c_proto extern void free(void * __ptr);

c_pp "extern void abort(void) __attribute__((nothrow, cold, noreturn));"
c_proto extern void abort(void);

c_pp "extern void * memcpy(void *restrict, const void *restrict, size_t) __attribute__((nothrow, nonnull(1, 2)));"
c_proto extern void * memcpy(void * __dest, const void * __src, size_t __n);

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

c_enum {
  PTHREAD_MUTEX_TIMED_NP,
  PTHREAD_MUTEX_RECURSIVE_NP,
  PTHREAD_MUTEX_ERRORCHECK_NP,
  PTHREAD_MUTEX_ADAPTIVE_NP,
  PTHREAD_MUTEX_NORMAL = 0,
  PTHREAD_MUTEX_RECURSIVE = 1,
  PTHREAD_MUTEX_ERRORCHECK = 2,
  PTHREAD_MUTEX_DEFAULT = 0,
  PTHREAD_MUTEX_FAST_NP = 0
};

c_pp "extern int pthread_mutex_lock(pthread_mutex_t *) __attribute__((nothrow, nonnull(1)));"
c_proto extern int pthread_mutex_lock(pthread_mutex_t * __mutex);

c_pp "extern int pthread_mutex_unlock(pthread_mutex_t *) __attribute__((nothrow, nonnull(1)));"
c_proto extern int pthread_mutex_unlock(pthread_mutex_t * __mutex);

c_global extern char __libc_single_threaded;

c_pp "static size_t string_hash(const void *) __attribute__((pure));"
c_fn static size_t string_hash(const void * x) {
  const char * s = (const char *)x;
  size_t h = 0;
  for (; *s; s++)
    h = *s + (((typeof (h))(((sizeof((h))) == 1 ? libunistring_stdc_rotate_left_uc(h, 9) : (sizeof((h))) == (sizeof(unsigned short)) ? libunistring_stdc_rotate_left_us(h, 9) : (sizeof((h))) == (sizeof(0U)) ? libunistring_stdc_rotate_left_ui(h, 9) : (sizeof((h))) == (sizeof(0UL)) ? libunistring_stdc_rotate_left_ul(h, 9) : libunistring_stdc_rotate_left_ull(h, 9)))));
  return h;
}

c_struct struniq_hash_node {
  struct struniq_hash_node *volatile next;
  char contents[];
};

c_global static struct struniq_hash_node *volatile struniq_hash_table[257];

c_global static pthread_mutex_t struniq_lock = { .__data = { 0, 0, 0, 0, PTHREAD_MUTEX_TIMED_NP, 0, 0, { ((void *)0), ((void *)0) } } };

c_fn static const char * struniq(const char * string) {
  size_t hashcode = string_hash(string);
  size_t slot = hashcode % 257;
  {
    struct struniq_hash_node * p = struniq_hash_table[slot];
    for (; p != ((void *)0); p = p->next)
      if (libunistring_streq(p->contents, string))
        return p->contents;
  }
  size_t size = strlen(string) + 1;
  struct struniq_hash_node * new_node = (struct struniq_hash_node *)malloc(((__builtin_offsetof(struct struniq_hash_node, contents) + (alignof(struct struniq_hash_node)) - 1 + (size)) & ~((alignof(struct struniq_hash_node)) - 1)));
  if (new_node == ((void *)0))
    return "C";
  memcpy(new_node->contents, string, size);
  {
    _Bool mt = (!__libc_single_threaded);
    if (mt)
      do {
        if ((1 ? pthread_mutex_lock(&struniq_lock) : 0))
          abort();
      } while (0);
    {
      struct struniq_hash_node * p = struniq_hash_table[slot];
      for (; p != ((void *)0); p = p->next)
        if (libunistring_streq(p->contents, string)) {
          free(new_node);
          new_node = p;
          goto done;
        }
    }
    new_node->next = struniq_hash_table[slot];
    struniq_hash_table[slot] = new_node;
    done:
    if (mt)
      do {
        if ((1 ? pthread_mutex_unlock(&struniq_lock) : 0))
          abort();
      } while (0);
  }
  return new_node->contents;
}

c_fn const char * libunistring_gl_locale_name_thread(int category, const char * categoryname) {
  if (category == 6)
    abort();
  const char * name = libunistring_gl_locale_name_thread_unsafe(category, categoryname);
  if (name != ((void *)0))
    return struniq(name);
  return ((void *)0);
}

c_fn const char * libunistring_gl_locale_name_posix(int category, const char * categoryname) {
  if (category == 6)
    abort();
  const char * name = libunistring_gl_locale_name_posix_unsafe(category, categoryname);
  if (name != ((void *)0))
    return struniq(name);
  return ((void *)0);
}

c_fn const char * libunistring_gl_locale_name(int category, const char * categoryname) {
  if (category == 6)
    abort();
  {
    const char * retval = libunistring_gl_locale_name_thread(category, categoryname);
    if (retval != ((void *)0))
      return retval;
  }
  {
    const char * retval = libunistring_gl_locale_name_posix(category, categoryname);
    if (retval != ((void *)0))
      return retval;
  }
  return libunistring_gl_locale_name_default();
}

c_tu_end sourceTU

end Libunistring.Lib.Localename
