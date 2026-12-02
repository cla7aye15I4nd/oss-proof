import C99.DSL

set_option maxRecDepth 2000000
set_option maxHeartbeats 0

namespace OpenSSL.Crypto.Bsearch

open C99

c_tu_begin sourceTU "crypto/bsearch.c"

c_typedef int (*cmpthunk_fn)(const void *, const void *);

c_fn const void * ossl_bsearch(const void * key, const void * base, int num, int size, int (*cmp)(const void *, const void *), int (*cmp_thunk)(cmpthunk_fn, const void *, const void *), int flags) {
  const char * base_ = base;
  int l;
  int h;
  int i = 0;
  int c = 0;
  const char * p = ((void *)0);
  if (num <= 0 || size <= 0 || num > 2147483647 / size)
    return ((void *)0);
  l = 0;
  h = num;
  while (l < h) {
    i = l + (h - l) / 2;
    p = &(base_[i * size]);
    if (cmp_thunk != ((void *)0))
      c = cmp_thunk((cmpthunk_fn)cmp, key, (const void *)p);
    else
      c = cmp(key, p);
    if (c < 0)
      h = i;
    else
      if (c > 0)
        l = i + 1;
      else
        break;
  }
  if (c != 0 && !(flags & 1))
    p = ((void *)0);
  else
    if (c == 0 && (flags & 2)) {
      while (i > 0) {
        if (cmp_thunk != ((void *)0)) {
          if (cmp_thunk((cmpthunk_fn)cmp, key, (const void *)&(base_[(i - 1) * size])))
            break;
        } else {
          if (cmp(key, &(base_[(i - 1) * size])))
            break;
        }
        i.-;
      }
      p = &(base_[i * size]);
    }
  return p;
}

c_tu_end sourceTU

end OpenSSL.Crypto.Bsearch
