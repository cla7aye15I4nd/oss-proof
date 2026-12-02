import C99.DSL

set_option maxRecDepth 2000000
set_option maxHeartbeats 0

namespace Libidn2.Gl.BasenameLgpl

open C99

c_tu_begin sourceTU "gl/basename-lgpl.c"


c_typedef unsigned long size_t;

c_pp "extern char * last_component(const char *) __attribute__((pure));"
c_proto extern char * last_component(const char * filename);

c_pp "extern size_t base_len(const char *) __attribute__((pure));"
c_proto extern size_t base_len(const char * filename);

c_pp "extern int memcmp(const void *, const void *, size_t) __attribute__((nothrow, pure, nonnull(1, 2)));"
c_proto extern int memcmp(const void * __s1, const void * __s2, size_t __n);

c_pp "extern int strcmp(const char *, const char *) __attribute__((nothrow, pure, nonnull(1, 2)));"
c_proto extern int strcmp(const char * __s1, const char * __s2);

c_pp "extern unsigned long strlen(const char *) __attribute__((nothrow, pure, nonnull(1)));"
c_proto extern unsigned long strlen(const char * __s);

c_pp "inline"
c_fn _Bool memeq(const void * __s1, const void * __s2, size_t __n) {
  return !memcmp(__s1, __s2, __n);
}

c_pp "inline"
c_fn _Bool streq(const char * __s1, const char * __s2) {
  return !strcmp(__s1, __s2);
}

c_fn char * last_component(const char * name) {
  const char * base = name + ((void)(name), 0);
  while ((*base) == '/')
    base++;
  _Bool last_was_slash = 0;
  {
    const char * p = base;
    for (; *p; p++) {
      if ((*p) == '/')
        last_was_slash = 1;
      else
        if (last_was_slash) {
          base = p;
          last_was_slash = 0;
        }
    }
  }
  return (char *)base;
}

c_fn size_t base_len(const char * name) {
  size_t len;
  for (len = strlen(name); 1 < len && ((name[len - 1]) == '/'); len.-)
    continue;
  if (0 && len == 1 && ((name[0]) == '/') && ((name[1]) == '/') && !name[2])
    return 2;
  size_t prefix_len = ((void)(name), 0);
  if (0 && prefix_len && len == prefix_len && ((name[prefix_len]) == '/'))
    return prefix_len + 1;
  return len;
}

c_tu_end sourceTU

end Libidn2.Gl.BasenameLgpl
