import C99.DSL

set_option maxRecDepth 2000000
set_option maxHeartbeats 0

namespace OpenSSL.Crypto.SparseArray

open C99

c_tu_begin sourceTU "crypto/sparse_array.c"


c_typedef unsigned long size_t;

c_typedef unsigned long __uintmax_t;

c_typedef __uintmax_t uintmax_t;

c_typedef uintmax_t ossl_uintmax_t;

c_pp "void * CRYPTO_zalloc(size_t, const char *, int) __attribute__((malloc));"
c_proto void * CRYPTO_zalloc(size_t num, const char * file, int line);

c_pp "void * CRYPTO_calloc(size_t, size_t, const char *, int) __attribute__((malloc));"
c_proto void * CRYPTO_calloc(size_t num, size_t size, const char * file, int line);

c_proto void CRYPTO_free(void * ptr, const char * file, int line);

c_fwd struct sparse_array_st;

c_typedef struct sparse_array_st OPENSSL_SA;

c_struct sparse_array_st {
  int levels;
  ossl_uintmax_t top;
  size_t nelem;
  void * * nodes;
};

c_fn OPENSSL_SA * ossl_sa_new(void) {
  OPENSSL_SA * res = CRYPTO_zalloc((sizeof((*res))), "crypto/sparse_array.c", 60);
  return res;
}

c_fn static void sa_doall(const OPENSSL_SA * sa, void (*node)(void * *), void (*leaf)(ossl_uintmax_t, void *, void *), void * arg) {
  int i[16];
  void * nodes[16];
  ossl_uintmax_t idx = 0;
  int l = 0;
  i[0] = 0;
  nodes[0] = sa->nodes;
  while (l >= 0) {
    const int n = i[l];
    void * *const p = nodes[l];
    if (n >= (1 << 4)) {
      if (p != ((void *)0) && node != ((void *)0))
        (*node)(p);
      l.-;
      idx >>= 4;
    } else {
      i[l] = n + 1;
      if (p != ((void *)0) && p[n] != ((void *)0)) {
        idx = (idx & ~((1 << 4) - 1)) | n;
        if (l < sa->levels - 1) {
          i[++l] = 0;
          nodes[l] = p[n];
          idx <<= 4;
        } else
          if (leaf != ((void *)0)) {
            (*leaf)(idx, p[n], arg);
          }
      }
    }
  }
}

c_fn static void sa_free_node(void * * p) {
  CRYPTO_free(p, "crypto/sparse_array.c", 102);
}

c_fn static void sa_free_leaf(ossl_uintmax_t n, void * p, void * arg) {
  CRYPTO_free(p, "crypto/sparse_array.c", 107);
}

c_fn void ossl_sa_free(OPENSSL_SA * sa) {
  if (sa != ((void *)0)) {
    sa_doall(sa, &sa_free_node, ((void *)0), ((void *)0));
    CRYPTO_free(sa, "crypto/sparse_array.c", 114);
  }
}

c_fn void ossl_sa_free_leaves(OPENSSL_SA * sa) {
  sa_doall(sa, &sa_free_node, &sa_free_leaf, ((void *)0));
  CRYPTO_free(sa, "crypto/sparse_array.c", 121);
}

c_struct trampoline_st {
  void (*func)(ossl_uintmax_t, void *);
};

c_fn static void trampoline(ossl_uintmax_t n, void * l, void * arg) {
  ((const struct trampoline_st *)arg)->func(n, l);
}

c_fn void ossl_sa_doall(const OPENSSL_SA * sa, void (*leaf)(ossl_uintmax_t, void *)) {
  struct trampoline_st tramp;
  tramp.func = leaf;
  if (sa != ((void *)0))
    sa_doall(sa, ((void *)0), &trampoline, &tramp);
}

c_fn void ossl_sa_doall_arg(const OPENSSL_SA * sa, void (*leaf)(ossl_uintmax_t, void *, void *), void * arg) {
  if (sa != ((void *)0))
    sa_doall(sa, ((void *)0), leaf, arg);
}

c_fn size_t ossl_sa_num(const OPENSSL_SA * sa) {
  return sa == ((void *)0) ? 0 : sa->nelem;
}

c_fn void * ossl_sa_get(const OPENSSL_SA * sa, ossl_uintmax_t n) {
  int level;
  void * * p;
  void * r = ((void *)0);
  if (sa == ((void *)0) || sa->nelem == 0)
    return ((void *)0);
  if (n <= sa->top) {
    p = sa->nodes;
    for (level = sa->levels - 1; p != ((void *)0) && level > 0; level.-)
      p = (void * *)p[(n >> (4 * level)) & ((1 << 4) - 1)];
    r = p == ((void *)0) ? ((void *)0) : p[n & ((1 << 4) - 1)];
  }
  return r;
}

c_fn static inline void * * alloc_node(void) {
  return CRYPTO_calloc((1 << 4), (sizeof(void *)), "crypto/sparse_array.c", 176);
}

c_fn int ossl_sa_set(OPENSSL_SA * sa, ossl_uintmax_t posn, void * val) {
  int i;
  int level = 1;
  ossl_uintmax_t n = posn;
  void * * p;
  if (sa == ((void *)0))
    return 0;
  for (level = 1; level < (((int)(sizeof(ossl_uintmax_t)) * 8 + 4 - 1) / 4); level++)
    if ((n >>= 4) == 0)
      break;
  for (; sa->levels < level; sa->levels++) {
    p = alloc_node();
    if (p == ((void *)0))
      return 0;
    p[0] = sa->nodes;
    sa->nodes = p;
  }
  if (sa->top < posn)
    sa->top = posn;
  p = sa->nodes;
  for (level = sa->levels - 1; level > 0; level.-) {
    i = (posn >> (4 * level)) & ((1 << 4) - 1);
    if (p[i] == ((void *)0) && (p[i] = alloc_node()) == ((void *)0))
      return 0;
    p = p[i];
  }
  p += posn & ((1 << 4) - 1);
  if (val == ((void *)0) && *p != ((void *)0))
    sa->nelem.-;
  else
    if (val != ((void *)0) && *p == ((void *)0))
      sa->nelem++;
  *p = val;
  return 1;
}

c_tu_end sourceTU

end OpenSSL.Crypto.SparseArray
