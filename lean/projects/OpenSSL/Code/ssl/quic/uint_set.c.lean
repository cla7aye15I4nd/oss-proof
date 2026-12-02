import C99.DSL

set_option maxRecDepth 2000000
set_option maxHeartbeats 0

namespace OpenSSL.SslQuic.UintSet

open C99

c_tu_begin sourceTU "ssl/quic/uint_set.c"


c_typedef unsigned long size_t;

c_typedef unsigned long __uint64_t;

c_typedef __uint64_t uint64_t;

c_pp "void * CRYPTO_malloc(size_t, const char *, int) __attribute__((malloc));"
c_proto void * CRYPTO_malloc(size_t num, const char * file, int line);

c_proto void CRYPTO_free(void * ptr, const char * file, int line);

c_pp "extern void * memset(void *, int, size_t) __attribute__((nothrow, nonnull(1)));"
c_proto extern void * memset(void * __s, int __c, size_t __n);

c_struct uint_range_st {
  uint64_t start;
  uint64_t end;
};

c_typedef struct uint_range_st UINT_RANGE;

c_fwd struct uint_set_item_st;

c_typedef struct uint_set_item_st UINT_SET_ITEM;

c_struct uint_set_item_st {
  struct {
    UINT_SET_ITEM * next;
    UINT_SET_ITEM * prev;
  } ossl_list_uint_set;
  UINT_RANGE range;
};

c_fwd struct ossl_list_st_uint_set;

c_typedef struct ossl_list_st_uint_set OSSL_LIST_uint_set;

c_struct ossl_list_st_uint_set {
  UINT_SET_ITEM * alpha;
  UINT_SET_ITEM * omega;
  size_t num_elems;
};

c_pp "__attribute__((unused))"
c_fn static inline void ossl_list_uint_set_init(OSSL_LIST_uint_set * list) {
  memset(list, 0, (sizeof((*list))));
}

c_pp "__attribute__((unused))"
c_fn static inline void ossl_list_uint_set_init_elem(UINT_SET_ITEM * elem) {
  memset(&elem->ossl_list_uint_set, 0, (sizeof((elem->ossl_list_uint_set))));
}

c_pp "__attribute__((unused))"
c_fn static inline int ossl_list_uint_set_is_empty(const OSSL_LIST_uint_set * list) {
  return list->num_elems == 0;
}

c_pp "__attribute__((unused))"
c_fn static inline UINT_SET_ITEM * ossl_list_uint_set_head(const OSSL_LIST_uint_set * list) {
  ((void)(0));
  return list->alpha;
}

c_pp "__attribute__((unused))"
c_fn static inline UINT_SET_ITEM * ossl_list_uint_set_tail(const OSSL_LIST_uint_set * list) {
  ((void)(0));
  return list->omega;
}

c_pp "__attribute__((unused))"
c_fn static inline UINT_SET_ITEM * ossl_list_uint_set_next(const UINT_SET_ITEM * elem) {
  ((void)(0));
  return elem->ossl_list_uint_set.next;
}

c_pp "__attribute__((unused))"
c_fn static inline UINT_SET_ITEM * ossl_list_uint_set_prev(const UINT_SET_ITEM * elem) {
  ((void)(0));
  return elem->ossl_list_uint_set.prev;
}

c_pp "__attribute__((unused))"
c_fn static inline void ossl_list_uint_set_remove(OSSL_LIST_uint_set * list, UINT_SET_ITEM * elem) {
  ((void)(0));
  if (list->alpha == elem)
    list->alpha = elem->ossl_list_uint_set.next;
  if (list->omega == elem)
    list->omega = elem->ossl_list_uint_set.prev;
  if (elem->ossl_list_uint_set.prev != ((void *)0))
    elem->ossl_list_uint_set.prev->ossl_list_uint_set.next = elem->ossl_list_uint_set.next;
  if (elem->ossl_list_uint_set.next != ((void *)0))
    elem->ossl_list_uint_set.next->ossl_list_uint_set.prev = elem->ossl_list_uint_set.prev;
  list->num_elems.-;
  memset(&elem->ossl_list_uint_set, 0, (sizeof((elem->ossl_list_uint_set))));
}

c_pp "__attribute__((unused))"
c_fn static inline void ossl_list_uint_set_insert_head(OSSL_LIST_uint_set * list, UINT_SET_ITEM * elem) {
  ((void)(0));
  if (list->alpha != ((void *)0))
    list->alpha->ossl_list_uint_set.prev = elem;
  elem->ossl_list_uint_set.next = list->alpha;
  elem->ossl_list_uint_set.prev = ((void *)0);
  list->alpha = elem;
  if (list->omega == ((void *)0))
    list->omega = elem;
  list->num_elems++;
}

c_pp "__attribute__((unused))"
c_fn static inline void ossl_list_uint_set_insert_tail(OSSL_LIST_uint_set * list, UINT_SET_ITEM * elem) {
  ((void)(0));
  if (list->omega != ((void *)0))
    list->omega->ossl_list_uint_set.next = elem;
  elem->ossl_list_uint_set.prev = list->omega;
  elem->ossl_list_uint_set.next = ((void *)0);
  list->omega = elem;
  if (list->alpha == ((void *)0))
    list->alpha = elem;
  list->num_elems++;
}

c_pp "__attribute__((unused))"
c_fn static inline void ossl_list_uint_set_insert_before(OSSL_LIST_uint_set * list, UINT_SET_ITEM * e, UINT_SET_ITEM * elem) {
  ((void)(0));
  elem->ossl_list_uint_set.next = e;
  elem->ossl_list_uint_set.prev = e->ossl_list_uint_set.prev;
  if (e->ossl_list_uint_set.prev != ((void *)0))
    e->ossl_list_uint_set.prev->ossl_list_uint_set.next = elem;
  e->ossl_list_uint_set.prev = elem;
  if (list->alpha == e)
    list->alpha = elem;
  list->num_elems++;
}

c_pp "__attribute__((unused))"
c_fn static inline void ossl_list_uint_set_insert_after(OSSL_LIST_uint_set * list, UINT_SET_ITEM * e, UINT_SET_ITEM * elem) {
  ((void)(0));
  elem->ossl_list_uint_set.prev = e;
  elem->ossl_list_uint_set.next = e->ossl_list_uint_set.next;
  if (e->ossl_list_uint_set.next != ((void *)0))
    e->ossl_list_uint_set.next->ossl_list_uint_set.prev = elem;
  e->ossl_list_uint_set.next = elem;
  if (list->omega == e)
    list->omega = elem;
  list->num_elems++;
}

c_typedef OSSL_LIST_uint_set UINT_SET;

c_fn void ossl_uint_set_init(UINT_SET * s) {
  ossl_list_uint_set_init(s);
}

c_fn void ossl_uint_set_destroy(UINT_SET * s) {
  UINT_SET_ITEM * x;
  UINT_SET_ITEM * xnext;
  for (x = ossl_list_uint_set_head(s); x != ((void *)0); x = xnext) {
    xnext = ossl_list_uint_set_next(x);
    CRYPTO_free(x, "ssl/quic/uint_set.c", 71);
  }
}

c_fn static void uint_set_merge_adjacent(UINT_SET * s, UINT_SET_ITEM * x) {
  UINT_SET_ITEM * xprev = ossl_list_uint_set_prev(x);
  if (xprev == ((void *)0))
    return;
  if (x->range.start - 1 != xprev->range.end)
    return;
  x->range.start = xprev->range.start;
  ossl_list_uint_set_remove(s, xprev);
  CRYPTO_free(xprev, "ssl/quic/uint_set.c", 88);
}

c_fn static uint64_t u64_min(uint64_t x, uint64_t y) {
  return x < y ? x : y;
}

c_fn static uint64_t u64_max(uint64_t x, uint64_t y) {
  return x > y ? x : y;
}

c_fn static int uint_range_overlaps(const UINT_RANGE * a, const UINT_RANGE * b) {
  return u64_min(a->end, b->end) >= u64_max(a->start, b->start);
}

c_fn static UINT_SET_ITEM * create_set_item(uint64_t start, uint64_t end) {
  UINT_SET_ITEM * x = CRYPTO_malloc((sizeof(UINT_SET_ITEM)), "ssl/quic/uint_set.c", 114);
  if (x == ((void *)0))
    return ((void *)0);
  ossl_list_uint_set_init_elem(x);
  x->range.start = start;
  x->range.end = end;
  return x;
}

c_fn int ossl_uint_set_insert(UINT_SET * s, const UINT_RANGE * range) {
  UINT_SET_ITEM * x;
  UINT_SET_ITEM * xnext;
  UINT_SET_ITEM * z;
  UINT_SET_ITEM * zprev;
  UINT_SET_ITEM * f;
  uint64_t start = range->start;
  uint64_t end = range->end;
  if (!__builtin_expect(!!((start <= end) != 0), 1))
    return 0;
  if (ossl_list_uint_set_is_empty(s)) {
    x = create_set_item(start, end);
    if (x == ((void *)0))
      return 0;
    ossl_list_uint_set_insert_head(s, x);
    return 1;
  }
  z = ossl_list_uint_set_tail(s);
  if (start > z->range.end) {
    if (z->range.end + 1 == start) {
      z->range.end = end;
      return 1;
    }
    x = create_set_item(start, end);
    if (x == ((void *)0))
      return 0;
    ossl_list_uint_set_insert_tail(s, x);
    return 1;
  }
  f = ossl_list_uint_set_head(s);
  if (start <= f->range.start && end >= z->range.end) {
    x = ossl_list_uint_set_head(s);
    x->range.start = start;
    x->range.end = end;
    for (x = ossl_list_uint_set_next(x); x != ((void *)0); x = xnext) {
      xnext = ossl_list_uint_set_next(x);
      ossl_list_uint_set_remove(s, x);
      CRYPTO_free(x, "ssl/quic/uint_set.c", 177);
    }
    return 1;
  }
  z = end < f->range.start ? f : z;
  for (; z != ((void *)0); z = zprev) {
    zprev = ossl_list_uint_set_prev(z);
    if (z->range.start <= start && z->range.end >= end)
      return 1;
    if (uint_range_overlaps(&z->range, range)) {
      UINT_SET_ITEM * ovend = z;
      ovend->range.end = u64_max(end, z->range.end);
      while (zprev != ((void *)0) && uint_range_overlaps(&zprev->range, range)) {
        z = zprev;
        zprev = ossl_list_uint_set_prev(z);
      }
      ovend->range.start = u64_min(start, z->range.start);
      while (z != ovend) {
        z = ossl_list_uint_set_next(x = z);
        ossl_list_uint_set_remove(s, x);
        CRYPTO_free(x, "ssl/quic/uint_set.c", 219);
      }
      break;
    } else
      if (end < z->range.start && (zprev == ((void *)0) || start > zprev->range.end)) {
        if (z->range.start == end + 1) {
          z->range.start = start;
          uint_set_merge_adjacent(s, z);
        } else
          if (zprev != ((void *)0) && zprev->range.end + 1 == start) {
            zprev->range.end = end;
            uint_set_merge_adjacent(s, z);
          } else {
            x = create_set_item(start, end);
            if (x == ((void *)0))
              return 0;
            ossl_list_uint_set_insert_before(s, z, x);
          }
        break;
      }
  }
  return 1;
}

c_fn int ossl_uint_set_remove(UINT_SET * s, const UINT_RANGE * range) {
  UINT_SET_ITEM * z;
  UINT_SET_ITEM * zprev;
  UINT_SET_ITEM * y;
  uint64_t start = range->start;
  uint64_t end = range->end;
  if (!__builtin_expect(!!((start <= end) != 0), 1))
    return 0;
  for (z = ossl_list_uint_set_tail(s); z != ((void *)0); z = zprev) {
    zprev = ossl_list_uint_set_prev(z);
    if (start > z->range.end)
      break;
    if (start <= z->range.start && end >= z->range.end) {
      ossl_list_uint_set_remove(s, z);
      CRYPTO_free(z, "ssl/quic/uint_set.c", 281);
    } else
      if (start <= z->range.start && end >= z->range.start) {
        ((void)(0));
        z->range.start = end + 1;
      } else
        if (end >= z->range.end) {
          ((void)(0));
          ((void)(0));
          z->range.end = start - 1;
          break;
        } else
          if (start > z->range.start && end < z->range.end) {
            y = create_set_item(end + 1, z->range.end);
            if (y == ((void *)0))
              return 0;
            ossl_list_uint_set_insert_after(s, z, y);
            z->range.end = start - 1;
            break;
          } else {
            ((void)(0));
          }
  }
  return 1;
}

c_fn int ossl_uint_set_query(const UINT_SET * s, uint64_t v) {
  UINT_SET_ITEM * x;
  if (ossl_list_uint_set_is_empty(s))
    return 0;
  for (x = ossl_list_uint_set_tail(s); x != ((void *)0); x = ossl_list_uint_set_prev(x))
    if (x->range.start <= v && x->range.end >= v)
      return 1;
    else
      if (x->range.end < v)
        return 0;
  return 0;
}

c_tu_end sourceTU

end OpenSSL.SslQuic.UintSet
