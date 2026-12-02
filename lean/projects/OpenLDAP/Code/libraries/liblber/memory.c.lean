import C99.DSL

set_option maxRecDepth 2000000
set_option maxHeartbeats 0

namespace OpenLDAP.Liblber.Memory

open C99

c_tu_begin sourceTU "libraries/liblber/memory.c"


c_typedef unsigned long size_t;

c_pp "extern void __assert_fail(const char *, const char *, unsigned int, const char *) __attribute__((nothrow, cold, noreturn));"
c_proto extern void __assert_fail(const char * __assertion, const char * __file, unsigned int __line, const char * __function);

c_pp "extern void * malloc(size_t) __attribute__((nothrow, malloc));"
c_proto extern void * malloc(size_t __size);

c_pp "extern void * calloc(size_t, size_t) __attribute__((nothrow, malloc));"
c_proto extern void * calloc(size_t __nmemb, size_t __size);

c_pp "extern void * realloc(void *, size_t) __attribute__((nothrow));"
c_proto extern void * realloc(void * __ptr, size_t __size);

c_pp "extern void free(void *) __attribute__((nothrow));"
c_proto extern void free(void * __ptr);

c_pp "extern void * memmove(void *, const void *, size_t) __attribute__((nothrow, nonnull(1, 2)));"
c_proto extern void * memmove(void * __dest, const void * __src, size_t __n);

c_pp "extern unsigned long strlen(const char *) __attribute__((nothrow, pure, nonnull(1)));"
c_proto extern unsigned long strlen(const char * __s);

c_typedef unsigned long ber_len_t;

c_typedef_fn void * BER_MEMALLOC_FN(ber_len_t, void *);

c_typedef_fn void * BER_MEMCALLOC_FN(ber_len_t, ber_len_t, void *);

c_typedef_fn void * BER_MEMREALLOC_FN(void *, ber_len_t, void *);

c_typedef_fn void BER_MEMFREE_FN(void *, void *);

c_struct lber_memory_fns {
  BER_MEMALLOC_FN * bmf_malloc;
  BER_MEMCALLOC_FN * bmf_calloc;
  BER_MEMREALLOC_FN * bmf_realloc;
  BER_MEMFREE_FN * bmf_free;
};

c_typedef struct lber_memory_fns BerMemoryFunctions;

c_struct berval {
  ber_len_t bv_len;
  char * bv_val;
};

c_typedef struct berval BerValue;

c_typedef BerValue * BerVarray;

c_proto extern void * ber_memalloc(ber_len_t s);

c_proto extern void * ber_memrealloc(void * p, ber_len_t s);

c_proto extern void * ber_memcalloc(ber_len_t n, ber_len_t s);

c_proto extern void ber_memfree(void * p);

c_proto extern void ber_memvfree(void * * vector);

c_proto extern void ber_bvfree(struct berval * bv);

c_proto extern void ber_bvecfree(struct berval * * bv);

c_proto extern int ber_bvecadd(struct berval * * * bvec, struct berval * bv);

c_proto extern struct berval * ber_dupbv(struct berval * dst, struct berval * src);

c_proto extern struct berval * ber_bvdup(struct berval * src);

c_proto extern struct berval * ber_mem2bv(const char * arg0, ber_len_t len, int duplicate, struct berval * bv);

c_proto extern struct berval * ber_str2bv(const char * arg0, ber_len_t len, int duplicate, struct berval * bv);

c_proto extern char * ber_strdup(const char * arg0);

c_proto extern ber_len_t ber_strnlen(const char * s, ber_len_t len);

c_proto extern char * ber_strndup(const char * s, ber_len_t l);

c_proto extern struct berval * ber_bvreplace(struct berval * dst, const struct berval * src);

c_proto extern void ber_bvarray_free(BerVarray p);

c_proto extern int ber_bvarray_add(BerVarray * p, BerValue * bv);

c_proto extern int * ber_errno_addr(void);

c_proto extern void * ber_memalloc_x(ber_len_t s, void * ctx);

c_proto extern void * ber_memrealloc_x(void * p, ber_len_t s, void * ctx);

c_proto extern void * ber_memcalloc_x(ber_len_t n, ber_len_t s, void * ctx);

c_proto extern void ber_memfree_x(void * p, void * ctx);

c_proto extern void ber_memvfree_x(void * * vector, void * ctx);

c_proto extern void ber_bvfree_x(struct berval * bv, void * ctx);

c_proto extern void ber_bvecfree_x(struct berval * * bv, void * ctx);

c_proto extern int ber_bvecadd_x(struct berval * * * bvec, struct berval * bv, void * ctx);

c_proto extern struct berval * ber_dupbv_x(struct berval * dst, struct berval * src, void * ctx);

c_proto extern struct berval * ber_str2bv_x(const char * arg0, ber_len_t len, int dup, struct berval * bv, void * ctx);

c_proto extern struct berval * ber_mem2bv_x(const char * arg0, ber_len_t len, int dup, struct berval * bv, void * ctx);

c_proto extern char * ber_strdup_x(const char * arg0, void * ctx);

c_proto extern struct berval * ber_bvreplace_x(struct berval * dst, const struct berval * src, void * ctx);

c_proto extern void ber_bvarray_free_x(BerVarray p, void * ctx);

c_proto extern int ber_bvarray_add_x(BerVarray * p, BerValue * bv, void * ctx);

c_proto extern int ber_bvarray_dup_x(BerVarray * dst, BerVarray src, void * ctx);

c_global extern BerMemoryFunctions * ber_int_memory_fns;

c_proto extern char * ber_strndup_x(const char * arg0, ber_len_t arg1, void * ctx);

c_global BerMemoryFunctions * ber_int_memory_fns = ((void *)0);

c_fn void ber_memfree_x(void * p, void * ctx) {
  if (p == ((void *)0)) {
    return;
  }
  ;
  if (ber_int_memory_fns == ((void *)0) || ctx == ((void *)0)) {
    free(p);
    return;
  }
  ((void)(sizeof(((ber_int_memory_fns->bmf_free != 0) ? 1 : 0))), __c_stmt_expr({ if (ber_int_memory_fns->bmf_free != 0) { } else __assert_fail("ber_int_memory_fns->bmf_free != 0", "memory.c", 157, __PRETTY_FUNCTION__); }));
  (*ber_int_memory_fns->bmf_free)(p, ctx);
}

c_fn void ber_memfree(void * p) {
  ber_memfree_x(p, ((void *)0));
}

c_fn void ber_memvfree_x(void * * vec, void * ctx) {
  int i;
  if (vec == ((void *)0)) {
    return;
  }
  ;
  for (i = 0; vec[i] != ((void *)0); i++) {
    ber_memfree_x(vec[i], ctx);
  }
  ber_memfree_x(vec, ctx);
}

c_fn void ber_memvfree(void * * vec) {
  ber_memvfree_x(vec, ((void *)0));
}

c_fn void * ber_memalloc_x(ber_len_t s, void * ctx) {
  void * new;
  if (s == 0) {
    ((void)0);
    return ((void *)0);
  }
  if (ber_int_memory_fns == ((void *)0) || ctx == ((void *)0)) {
    new = malloc(s);
  } else {
    new = (*ber_int_memory_fns->bmf_malloc)(s, ctx);
  }
  if (new == ((void *)0)) {
    (*(ber_errno_addr)()) = 2;
  }
  return new;
}

c_fn void * ber_memalloc(ber_len_t s) {
  return ber_memalloc_x(s, ((void *)0));
}

c_fn void * ber_memcalloc_x(ber_len_t n, ber_len_t s, void * ctx) {
  void * new;
  if (n == 0 || s == 0) {
    ((void)0);
    return ((void *)0);
  }
  if (ber_int_memory_fns == ((void *)0) || ctx == ((void *)0)) {
    new = calloc(n, s);
  } else {
    new = (*ber_int_memory_fns->bmf_calloc)(n, s, ctx);
  }
  if (new == ((void *)0)) {
    (*(ber_errno_addr)()) = 2;
  }
  return new;
}

c_fn void * ber_memcalloc(ber_len_t n, ber_len_t s) {
  return ber_memcalloc_x(n, s, ((void *)0));
}

c_fn void * ber_memrealloc_x(void * p, ber_len_t s, void * ctx) {
  void * new = ((void *)0);
  if (p == ((void *)0)) {
    return ber_memalloc_x(s, ctx);
  }
  if (s == 0) {
    ber_memfree_x(p, ctx);
    return ((void *)0);
  }
  ;
  if (ber_int_memory_fns == ((void *)0) || ctx == ((void *)0)) {
    new = realloc(p, s);
  } else {
    new = (*ber_int_memory_fns->bmf_realloc)(p, s, ctx);
  }
  if (new == ((void *)0)) {
    (*(ber_errno_addr)()) = 2;
  }
  return new;
}

c_fn void * ber_memrealloc(void * p, ber_len_t s) {
  return ber_memrealloc_x(p, s, ((void *)0));
}

c_fn void ber_bvfree_x(struct berval * bv, void * ctx) {
  if (bv == ((void *)0)) {
    return;
  }
  ;
  if (bv->bv_val != ((void *)0)) {
    ber_memfree_x(bv->bv_val, ctx);
  }
  ber_memfree_x((char *)bv, ctx);
}

c_fn void ber_bvfree(struct berval * bv) {
  ber_bvfree_x(bv, ((void *)0));
}

c_fn void ber_bvecfree_x(struct berval * * bv, void * ctx) {
  int i;
  if (bv == ((void *)0)) {
    return;
  }
  ;
  for (i = 0; bv[i] != ((void *)0); i++)
    ;
  for (i.-; i >= 0; i.-) {
    ber_bvfree_x(bv[i], ctx);
  }
  ber_memfree_x((char *)bv, ctx);
}

c_fn void ber_bvecfree(struct berval * * bv) {
  ber_bvecfree_x(bv, ((void *)0));
}

c_fn int ber_bvecadd_x(struct berval * * * bvec, struct berval * bv, void * ctx) {
  ber_len_t i;
  struct berval * * new;
  if (*bvec == ((void *)0)) {
    if (bv == ((void *)0)) {
      return 0;
    }
    *bvec = ber_memalloc_x(2 * (sizeof(struct berval *)), ctx);
    if (*bvec == ((void *)0)) {
      return -1;
    }
    (*bvec)[0] = bv;
    (*bvec)[1] = ((void *)0);
    return 1;
  }
  ;
  for (i = 0; (*bvec)[i] != ((void *)0); i++) {
    ;
  }
  if (bv == ((void *)0)) {
    return i;
  }
  new = ber_memrealloc_x(*bvec, (i + 2) * (sizeof(struct berval *)), ctx);
  if (new == ((void *)0)) {
    return -1;
  }
  *bvec = new;
  (*bvec)[i++] = bv;
  (*bvec)[i] = ((void *)0);
  return i;
}

c_fn int ber_bvecadd(struct berval * * * bvec, struct berval * bv) {
  return ber_bvecadd_x(bvec, bv, ((void *)0));
}

c_fn struct berval * ber_dupbv_x(struct berval * dst, struct berval * src, void * ctx) {
  struct berval * new;
  struct berval tmp;
  if (src == ((void *)0)) {
    (*(ber_errno_addr)()) = 1;
    return ((void *)0);
  }
  if (dst) {
    new = &tmp;
  } else {
    if ((new = ber_memalloc_x((sizeof(struct berval)), ctx)) == ((void *)0)) {
      return ((void *)0);
    }
  }
  if (src->bv_val == ((void *)0)) {
    new->bv_val = ((void *)0);
    new->bv_len = 0;
  } else {
    if ((new->bv_val = ber_memalloc_x(src->bv_len + 1, ctx)) == ((void *)0)) {
      if (!dst)
        ber_memfree_x(new, ctx);
      return ((void *)0);
    }
    (memmove(((new->bv_val)), ((src->bv_val)), ((src->bv_len))));
    new->bv_val[src->bv_len] = '\x00';
    new->bv_len = src->bv_len;
  }
  if (dst) {
    *dst = *new;
    new = dst;
  }
  return new;
}

c_fn struct berval * ber_dupbv(struct berval * dst, struct berval * src) {
  return ber_dupbv_x(dst, src, ((void *)0));
}

c_fn struct berval * ber_bvdup(struct berval * src) {
  return ber_dupbv_x(((void *)0), src, ((void *)0));
}

c_fn struct berval * ber_str2bv_x(const char * s, ber_len_t len, int dup, struct berval * bv, void * ctx) {
  struct berval * new;
  if (s == ((void *)0)) {
    (*(ber_errno_addr)()) = 1;
    return ((void *)0);
  }
  if (bv) {
    new = bv;
  } else {
    if ((new = ber_memalloc_x((sizeof(struct berval)), ctx)) == ((void *)0)) {
      return ((void *)0);
    }
  }
  new->bv_len = len ? len : strlen(s);
  if (dup) {
    if ((new->bv_val = ber_memalloc_x(new->bv_len + 1, ctx)) == ((void *)0)) {
      if (!bv)
        ber_memfree_x(new, ctx);
      return ((void *)0);
    }
    (memmove(((new->bv_val)), ((s)), ((new->bv_len))));
    new->bv_val[new->bv_len] = '\x00';
  } else {
    new->bv_val = (char *)s;
  }
  return (new);
}

c_fn struct berval * ber_str2bv(const char * s, ber_len_t len, int dup, struct berval * bv) {
  return ber_str2bv_x(s, len, dup, bv, ((void *)0));
}

c_fn struct berval * ber_mem2bv_x(const char * s, ber_len_t len, int dup, struct berval * bv, void * ctx) {
  struct berval * new;
  if (s == ((void *)0)) {
    (*(ber_errno_addr)()) = 1;
    return ((void *)0);
  }
  if (bv) {
    new = bv;
  } else {
    if ((new = ber_memalloc_x((sizeof(struct berval)), ctx)) == ((void *)0)) {
      return ((void *)0);
    }
  }
  new->bv_len = len;
  if (dup) {
    if ((new->bv_val = ber_memalloc_x(new->bv_len + 1, ctx)) == ((void *)0)) {
      if (!bv) {
        ber_memfree_x(new, ctx);
      }
      return ((void *)0);
    }
    (memmove(((new->bv_val)), ((s)), ((new->bv_len))));
    new->bv_val[new->bv_len] = '\x00';
  } else {
    new->bv_val = (char *)s;
  }
  return (new);
}

c_fn struct berval * ber_mem2bv(const char * s, ber_len_t len, int dup, struct berval * bv) {
  return ber_mem2bv_x(s, len, dup, bv, ((void *)0));
}

c_fn char * ber_strdup_x(const char * s, void * ctx) {
  char * p;
  size_t len;
  if (s == ((void *)0)) {
    (*(ber_errno_addr)()) = 1;
    return ((void *)0);
  }
  len = strlen(s) + 1;
  if ((p = ber_memalloc_x(len, ctx)) != ((void *)0)) {
    (memmove(((p)), ((s)), ((len))));
  }
  return p;
}

c_fn char * ber_strdup(const char * s) {
  return ber_strdup_x(s, ((void *)0));
}

c_fn ber_len_t ber_strnlen(const char * s, ber_len_t len) {
  ber_len_t l;
  for (l = 0; l < len && s[l] != '\x00'; l++)
    ;
  return l;
}

c_fn char * ber_strndup_x(const char * s, ber_len_t l, void * ctx) {
  char * p;
  size_t len;
  if (s == ((void *)0)) {
    (*(ber_errno_addr)()) = 1;
    return ((void *)0);
  }
  len = ber_strnlen(s, l);
  if ((p = ber_memalloc_x(len + 1, ctx)) != ((void *)0)) {
    (memmove(((p)), ((s)), ((len))));
    p[len] = '\x00';
  }
  return p;
}

c_fn char * ber_strndup(const char * s, ber_len_t l) {
  return ber_strndup_x(s, l, ((void *)0));
}

c_fn struct berval * ber_bvreplace_x(struct berval * dst, const struct berval * src, void * ctx) {
  ((void)(sizeof(((dst != ((void *)0)) ? 1 : 0))), __c_stmt_expr({ if (dst != ((void *)0)) { } else __assert_fail("dst != NULL", "memory.c", 704, __PRETTY_FUNCTION__); }));
  ((void)(sizeof(((!((src)->bv_val == ((void *)0))) ? 1 : 0))), __c_stmt_expr({ if (!((src)->bv_val == ((void *)0))) { } else __assert_fail("!BER_BVISNULL( src )", "memory.c", 705, __PRETTY_FUNCTION__); }));
  if (((dst)->bv_val == ((void *)0)) || dst->bv_len < src->bv_len) {
    char * ptr = ber_memrealloc_x(dst->bv_val, src->bv_len + 1, ctx);
    if (ptr != ((void *)0)) {
      dst->bv_val = ptr;
      dst->bv_len = src->bv_len;
    }
  } else {
    dst->bv_len = src->bv_len;
  }
  if (dst->bv_val != ((void *)0)) {
    (memmove(((dst->bv_val)), ((src->bv_val)), ((dst->bv_len))));
    dst->bv_val[dst->bv_len] = '\x00';
  }
  return dst;
}

c_fn struct berval * ber_bvreplace(struct berval * dst, const struct berval * src) {
  return ber_bvreplace_x(dst, src, ((void *)0));
}

c_fn void ber_bvarray_free_x(BerVarray a, void * ctx) {
  int i;
  if (a) {
    ;
    for (i = 0; a[i].bv_val; i++)
      ;
    for (i.-; i >= 0; i.-) {
      ber_memfree_x(a[i].bv_val, ctx);
    }
    ber_memfree_x(a, ctx);
  }
}

c_fn void ber_bvarray_free(BerVarray a) {
  ber_bvarray_free_x(a, ((void *)0));
}

c_fn int ber_bvarray_dup_x(BerVarray * dst, BerVarray src, void * ctx) {
  int i;
  int j;
  BerVarray new;
  if (!src) {
    *dst = ((void *)0);
    return 0;
  }
  for (i = 0; !((&src[i])->bv_val == ((void *)0)); i++)
    ;
  new = ber_memalloc_x((i + 1) * (sizeof(BerValue)), ctx);
  if (!new)
    return -1;
  for (j = 0; j < i; j++) {
    ber_dupbv_x(&new[j], &src[j], ctx);
    if ((&new[j])->bv_val == ((void *)0)) {
      ber_bvarray_free_x(new, ctx);
      return -1;
    }
  }
  do {
    (&new[j])->bv_len = 0;
    (&new[j])->bv_val = ((void *)0);
  } while (0);
  *dst = new;
  return 0;
}

c_fn int ber_bvarray_add_x(BerVarray * a, BerValue * bv, void * ctx) {
  int n;
  if (*a == ((void *)0)) {
    if (bv == ((void *)0)) {
      return 0;
    }
    n = 0;
    *a = (BerValue *)ber_memalloc_x(2 * (sizeof(BerValue)), ctx);
    if (*a == ((void *)0)) {
      return -1;
    }
  } else {
    BerVarray atmp;
    ;
    for (n = 0; *a != ((void *)0) && (*a)[n].bv_val != ((void *)0); n++) {
      ;
    }
    if (bv == ((void *)0)) {
      return n;
    }
    atmp = (BerValue *)ber_memrealloc_x((char *)*a, (n + 2) * (sizeof(BerValue)), ctx);
    if (atmp == ((void *)0)) {
      return -1;
    }
    *a = atmp;
  }
  (*a)[n++] = *bv;
  (*a)[n].bv_val = ((void *)0);
  (*a)[n].bv_len = 0;
  return n;
}

c_fn int ber_bvarray_add(BerVarray * a, BerValue * bv) {
  return ber_bvarray_add_x(a, bv, ((void *)0));
}

c_tu_end sourceTU

end OpenLDAP.Liblber.Memory
