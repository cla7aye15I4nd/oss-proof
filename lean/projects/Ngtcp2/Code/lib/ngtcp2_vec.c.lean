import C99.DSL

set_option maxRecDepth 2000000
set_option maxHeartbeats 0

namespace Ngtcp2.Vec

open C99

c_tu_begin sourceTU "lib/ngtcp2_vec.c"


c_typedef unsigned long size_t;

c_typedef unsigned char __uint8_t;

c_typedef long __int64_t;

c_typedef unsigned long __uint64_t;

c_typedef __int64_t int64_t;

c_typedef __uint8_t uint8_t;

c_typedef __uint64_t uint64_t;

c_typedef long ptrdiff_t;

c_typedef ptrdiff_t ngtcp2_ssize;

c_struct ngtcp2_vec {
  uint8_t * base;
  size_t len;
};

c_typedef struct ngtcp2_vec ngtcp2_vec;

c_proto ngtcp2_vec * ngtcp2_vec_init(ngtcp2_vec * vec, const uint8_t * base, size_t len);

c_proto uint64_t ngtcp2_vec_len(const ngtcp2_vec * vec, size_t n);

c_proto int64_t ngtcp2_vec_len_varint(const ngtcp2_vec * vec, size_t n);

c_proto ngtcp2_ssize ngtcp2_vec_split(ngtcp2_vec * dst, size_t * pdstcnt, ngtcp2_vec * src, size_t * psrccnt, int * psrc_tail_split, size_t left, size_t maxcnt);

c_proto size_t ngtcp2_vec_merge(ngtcp2_vec * dst, size_t * pdstcnt, int * pdst_tail_split, ngtcp2_vec * src, size_t * psrccnt, size_t left, size_t maxcnt);

c_proto size_t ngtcp2_vec_copy_at_most(ngtcp2_vec * dst, size_t dstcnt, int * pdst_tail_split, const ngtcp2_vec * src, size_t srccnt, size_t left);

c_proto void ngtcp2_vec_copy(ngtcp2_vec * dst, const ngtcp2_vec * src, size_t cnt);

c_proto void ngtcp2_vec_split_at(ngtcp2_vec * dst, ngtcp2_vec * src, size_t offset);

c_fn static inline uint8_t * ngtcp2_vec_end(const ngtcp2_vec * v) {
  return v->base + v->len;
}

c_fn static inline void ngtcp2_vec_drop(ngtcp2_vec * v, size_t n) {
  v->base += n;
  v->len -= n;
}

c_pp "extern void * memcpy(void *restrict, const void *restrict, size_t) __attribute__((nothrow, nonnull(1, 2)));"
c_proto extern void * memcpy(void * __dest, const void * __src, size_t __n);

c_pp "extern void * memmove(void *, const void *, size_t) __attribute__((nothrow, nonnull(1, 2)));"
c_proto extern void * memmove(void * __dest, const void * __src, size_t __n);

c_pp "extern void __assert_fail(const char *, const char *, unsigned int, const char *) __attribute__((nothrow, noreturn));"
c_proto extern void __assert_fail(const char * __assertion, const char * __file, unsigned int __line, const char * __function);

c_fn ngtcp2_vec * ngtcp2_vec_init(ngtcp2_vec * vec, const uint8_t * base, size_t len) {
  *vec = (ngtcp2_vec){ (uint8_t *)base, len };
  return vec;
}

c_fn uint64_t ngtcp2_vec_len(const ngtcp2_vec * vec, size_t n) {
  size_t i;
  size_t res = 0;
  for (i = 0; i < n; ++i) {
    res += vec[i].len;
  }
  return res;
}

c_fn int64_t ngtcp2_vec_len_varint(const ngtcp2_vec * vec, size_t n) {
  uint64_t res = 0;
  size_t len;
  size_t i;
  for (i = 0; i < n; ++i) {
    len = vec[i].len;
    if (len > ((1ULL << 62) - 1) - res) {
      return -1;
    }
    res += len;
  }
  return (int64_t)res;
}

c_fn ngtcp2_ssize ngtcp2_vec_split(ngtcp2_vec * dst, size_t * pdstcnt, ngtcp2_vec * src, size_t * psrccnt, int * psrc_tail_split, size_t left, size_t maxcnt) {
  size_t i;
  size_t srccnt = *psrccnt;
  size_t nmove;
  size_t extra = 0;
  int src_tail_split = psrc_tail_split ? *psrc_tail_split : 0;
  for (i = 0; i < srccnt; ++i) {
    if (left >= src[i].len) {
      left -= src[i].len;
      continue;
    }
    if (*pdstcnt && src_tail_split && src[srccnt - 1].base + src[srccnt - 1].len == dst[0].base) {
      if (*pdstcnt + srccnt - i - 1 > maxcnt) {
        return -1;
      }
      dst[0].len += src[srccnt - 1].len;
      dst[0].base = src[srccnt - 1].base;
      extra = src[srccnt - 1].len;
      .-srccnt;
    } else
      if (*pdstcnt + srccnt - i > maxcnt) {
        return -1;
      }
    if (left == 0) {
      *psrccnt = i;
      src_tail_split = 0;
    } else {
      *psrccnt = i + 1;
      src_tail_split = 1;
    }
    nmove = srccnt - i;
    if (nmove) {
      memmove(dst + nmove, dst, (sizeof(ngtcp2_vec)) * (*pdstcnt));
      *pdstcnt += nmove;
      memcpy(dst, src + i, (sizeof(ngtcp2_vec)) * nmove);
    }
    ngtcp2_vec_drop(&dst[0], left);
    src[i].len = left;
    if (nmove == 0) {
      extra -= left;
    }
    if (psrc_tail_split) {
      *psrc_tail_split = src_tail_split;
    }
    return (ngtcp2_ssize)(ngtcp2_vec_len(dst, nmove) + extra);
  }
  return 0;
}

c_fn size_t ngtcp2_vec_merge(ngtcp2_vec * dst, size_t * pdstcnt, int * pdst_tail_split, ngtcp2_vec * src, size_t * psrccnt, size_t left, size_t maxcnt) {
  size_t orig_left = left;
  size_t orig_dstcnt = *pdstcnt;
  size_t i = 0;
  ngtcp2_vec * a;
  ngtcp2_vec * b;
  ((void)(sizeof(((maxcnt) ? 1 : 0))), __c_stmt_expr({ if (maxcnt) { } else __assert_fail("maxcnt", __FILE__, 138, __PRETTY_FUNCTION__); }));
  if (left == 0) {
    return 0;
  }
  if (*pdstcnt == 0) {
    if (*psrccnt == 0) {
      return 0;
    }
    a = &dst[0];
    b = &src[0];
    ++*pdstcnt;
    if (left < b->len) {
      a->len = left;
      a->base = b->base;
      ngtcp2_vec_drop(b, left);
      *pdst_tail_split = 1;
      return left;
    }
    *a = *b;
    left -= b->len;
    i = 1;
    *pdst_tail_split = 0;
  }
  for (; left && i < *psrccnt; ++i) {
    a = &dst[*pdstcnt - 1];
    b = &src[i];
    if (left < b->len) {
      if (orig_dstcnt == *pdstcnt && *pdst_tail_split && a->base + a->len == b->base) {
        a->len += left;
      } else
        if (*pdstcnt == maxcnt) {
          break;
        } else {
          dst[*pdstcnt] = (ngtcp2_vec){ b->base, left };
          ++*pdstcnt;
        }
      ngtcp2_vec_drop(b, left);
      left = 0;
      *pdst_tail_split = 1;
      break;
    }
    if (orig_dstcnt == *pdstcnt && *pdst_tail_split && a->base + a->len == b->base) {
      a->len += b->len;
      *pdst_tail_split = 0;
    } else
      if (*pdstcnt == maxcnt) {
        break;
      } else {
        dst[(*pdstcnt)++] = *b;
        *pdst_tail_split = 0;
      }
    left -= b->len;
  }
  memmove(src, src + i, (sizeof(ngtcp2_vec)) * (*psrccnt - i));
  *psrccnt -= i;
  return orig_left - left;
}

c_fn size_t ngtcp2_vec_copy_at_most(ngtcp2_vec * dst, size_t dstcnt, int * pdst_tail_split, const ngtcp2_vec * src, size_t srccnt, size_t left) {
  size_t i;
  size_t j;
  for (i = 0, j = 0; left > 0 && i < srccnt && j < dstcnt; ) {
    if (src[i].len == 0) {
      ++i;
      continue;
    }
    if (src[i].len > left) {
      dst[j] = (ngtcp2_vec){ src[i].base, left };
      *pdst_tail_split = 1;
      return j + 1;
    }
    dst[j] = src[i];
    left -= dst[j].len;
    ++i;
    ++j;
  }
  *pdst_tail_split = 0;
  return j;
}

c_fn void ngtcp2_vec_copy(ngtcp2_vec * dst, const ngtcp2_vec * src, size_t cnt) {
  memcpy(dst, src, (sizeof(ngtcp2_vec)) * cnt);
}

c_fn void ngtcp2_vec_split_at(ngtcp2_vec * dst, ngtcp2_vec * src, size_t offset) {
  ((void)(sizeof(((offset < src->len) ? 1 : 0))), __c_stmt_expr({ if (offset < src->len) { } else __assert_fail("offset < src->len", __FILE__, 254, __PRETTY_FUNCTION__); }));
  *dst = (ngtcp2_vec){ src->base + offset, src->len - offset };
  src->len = offset;
}

c_tu_end sourceTU

end Ngtcp2.Vec
