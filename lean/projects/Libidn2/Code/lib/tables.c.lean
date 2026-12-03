import C99.DSL

set_option maxRecDepth 2000000
set_option maxHeartbeats 0

namespace Libidn2.Lib.Tables

open C99

c_tu_begin sourceTU "lib/tables.c"


c_typedef unsigned int __uint32_t;

c_typedef __uint32_t uint32_t;

c_typedef unsigned long size_t;

c_pp "extern int memcmp(const void *, const void *, size_t) __attribute__((nothrow, pure, nonnull(1, 2)));"
c_proto extern int memcmp(const void * __s1, const void * __s2, size_t __n);

c_pp "extern int strcmp(const char *, const char *) __attribute__((nothrow, pure, nonnull(1, 2)));"
c_proto extern int strcmp(const char * __s1, const char * __s2);

c_pp "inline"
c_fn _Bool memeq(const void * __s1, const void * __s2, size_t __n) {
  return !memcmp(__s1, __s2, __n);
}

c_pp "inline"
c_fn _Bool streq(const char * __s1, const char * __s2) {
  return !strcmp(__s1, __s2);
}

c_pp "int _idn2_disallowed_p(uint32_t) __attribute__((const));"
c_proto int _idn2_disallowed_p(uint32_t cp);

c_pp "int _idn2_contextj_p(uint32_t) __attribute__((const));"
c_proto int _idn2_contextj_p(uint32_t cp);

c_pp "int _idn2_contexto_p(uint32_t) __attribute__((const));"
c_proto int _idn2_contexto_p(uint32_t cp);

c_pp "int _idn2_unassigned_p(uint32_t) __attribute__((const));"
c_proto int _idn2_unassigned_p(uint32_t cp);

c_typedef int (*__compar_fn_t)(const void *, const void *);

c_pp "extern void * bsearch(const void *, const void *, size_t, size_t, __compar_fn_t) __attribute__((nonnull(1, 2, 5)));"
c_proto extern void * bsearch(const void * __key, const void * __base, size_t __nmemb, size_t __size, __compar_fn_t __compar);

c_pp "extern inline void * bsearch(const void *, const void *, size_t, size_t, __compar_fn_t) __attribute__((nonnull(1, 2, 5), gnu_inline));"
c_pp "extern inline __attribute__((gnu_inline)) void * bsearch(const void * __key, const void * __base, size_t __nmemb, size_t __size, __compar_fn_t __compar) {"
c_pp "  size_t __l, __u, __idx;"
c_pp "  const void * __p;"
c_pp "  int __comparison;"
c_pp "  __l = 0;"
c_pp "  __u = __nmemb;"
c_pp "  while (__l < __u) {"
c_pp "    __idx = (__l + __u) / 2;"
c_pp "    __p = (const void *)(((const char *)__base) + (__idx * __size));"
c_pp "    __comparison = (*__compar)(__key, __p);"
c_pp "    if (__comparison < 0)"
c_pp "      __u = __idx;"
c_pp "    else if (__comparison > 0)"
c_pp "      __l = __idx + 1;"
c_pp "    else {"
c_pp "      return (void *)__p;"
c_pp "    }"
c_pp "  }"
c_pp "  return ((void *)0);"
c_pp "}"

c_enum {
  PVALID,
  CONTEXTJ,
  CONTEXTO,
  DISALLOWED,
  UNASSIGNED
};

c_struct idna_table {
  uint32_t start;
  uint32_t end;
  int state;
};

c_global extern const struct idna_table idna_table[];

c_global extern const size_t idna_table_size;

c_fn static int _compare(const void * p1, const void * p2) {
  const struct idna_table * m1 = (const struct idna_table *)p1;
  const struct idna_table * m2 = (const struct idna_table *)p2;
  if (m1->start < m2->start)
    return -1;
  if (m1->start > m2->end)
    return 1;
  return 0;
}

c_pp "static int property(uint32_t) __attribute__((const));"
c_proto static int property(uint32_t cp);

c_fn static int property(uint32_t cp) {
  const struct idna_table * result;
  struct idna_table key;
  key.start = cp;
  result = (struct idna_table *)(const void *)(bsearch(&key, idna_table, idna_table_size, (sizeof(struct idna_table)), _compare));
  return result ? result->state : UNASSIGNED;
}

c_fn int _idn2_disallowed_p(uint32_t cp) {
  return property(cp) == DISALLOWED;
}

c_fn int _idn2_contextj_p(uint32_t cp) {
  return property(cp) == CONTEXTJ;
}

c_fn int _idn2_contexto_p(uint32_t cp) {
  return property(cp) == CONTEXTO;
}

c_fn int _idn2_unassigned_p(uint32_t cp) {
  return property(cp) == UNASSIGNED;
}

c_tu_end sourceTU

end Libidn2.Lib.Tables
