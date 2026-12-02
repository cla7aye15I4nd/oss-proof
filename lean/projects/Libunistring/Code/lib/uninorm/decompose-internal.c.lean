import C99.DSL

set_option maxRecDepth 2000000
set_option maxHeartbeats 0

namespace Libunistring.LibUninorm.DecomposeInternal

open C99

c_tu_begin sourceTU "lib/uninorm/decompose-internal.c"


c_typedef unsigned long size_t;

c_typedef unsigned int __uint32_t;

c_typedef __uint32_t uint32_t;

c_typedef uint32_t ucs4_t;

c_struct ucs4_with_ccc {
  ucs4_t code;
  int ccc;
};

c_proto extern void libunistring_gl_uninorm_decompose_merge_sort_inplace(struct ucs4_with_ccc * src, size_t n, struct ucs4_with_ccc * tmp);

c_fn static void merge(const struct ucs4_with_ccc * src1, size_t n1, const struct ucs4_with_ccc * src2, size_t n2, struct ucs4_with_ccc * dst) {
  for (; ; ) {
    if (((src1)->ccc - (src2)->ccc) <= 0) {
      *dst++ = *src1++;
      n1.-;
      if (n1 == 0)
        break;
    } else {
      *dst++ = *src2++;
      n2.-;
      if (n2 == 0)
        break;
    }
  }
  if (n1 > 0) {
    if (dst != src1)
      do {
        *dst++ = *src1++;
        n1.-;
      } while (n1 > 0);
  } else {
    if (dst != src2)
      do {
        *dst++ = *src2++;
        n2.-;
      } while (n2 > 0);
  }
}

c_fn static void gl_uninorm_decompose_merge_sort_fromto(const struct ucs4_with_ccc * src, struct ucs4_with_ccc * dst, size_t n, struct ucs4_with_ccc * tmp) {
  switch (n) {
  case 0:
    return;
  case 1:
    dst[0] = src[0];
  return;
  case 2:
    if (((&src[0])->ccc - (&src[1])->ccc) <= 0) {
      dst[0] = src[0];
      dst[1] = src[1];
    } else {
      dst[0] = src[1];
      dst[1] = src[0];
    }
  break;
  case 3:
    if (((&src[0])->ccc - (&src[1])->ccc) <= 0) {
      if (((&src[1])->ccc - (&src[2])->ccc) <= 0) {
        dst[0] = src[0];
        dst[1] = src[1];
        dst[2] = src[2];
      } else
        if (((&src[0])->ccc - (&src[2])->ccc) <= 0) {
          dst[0] = src[0];
          dst[1] = src[2];
          dst[2] = src[1];
        } else {
          dst[0] = src[2];
          dst[1] = src[0];
          dst[2] = src[1];
        }
    } else {
      if (((&src[0])->ccc - (&src[2])->ccc) <= 0) {
        dst[0] = src[1];
        dst[1] = src[0];
        dst[2] = src[2];
      } else
        if (((&src[1])->ccc - (&src[2])->ccc) <= 0) {
          dst[0] = src[1];
          dst[1] = src[2];
          dst[2] = src[0];
        } else {
          dst[0] = src[2];
          dst[1] = src[1];
          dst[2] = src[0];
        }
    }
  break;
  default:
    {
      size_t n1 = n / 2;
      size_t n2 = (n + 1) / 2;
      gl_uninorm_decompose_merge_sort_fromto(src + n1, dst + n1, n2, tmp);
      gl_uninorm_decompose_merge_sort_fromto(src, tmp, n1, dst);
      merge(tmp, n1, dst + n1, n2, dst);
    }
  break;
  }
}

c_fn void libunistring_gl_uninorm_decompose_merge_sort_inplace(struct ucs4_with_ccc * src, size_t n, struct ucs4_with_ccc * tmp) {
  switch (n) {
  case 0:
  case 1:
    return;
  case 2:
    if (((&src[0])->ccc - (&src[1])->ccc) <= 0) {
    } else {
      struct ucs4_with_ccc t = src[0];
      src[0] = src[1];
      src[1] = t;
    }
  break;
  case 3:
    if (((&src[0])->ccc - (&src[1])->ccc) <= 0) {
      if (((&src[1])->ccc - (&src[2])->ccc) <= 0) {
      } else
        if (((&src[0])->ccc - (&src[2])->ccc) <= 0) {
          struct ucs4_with_ccc t = src[1];
          src[1] = src[2];
          src[2] = t;
        } else {
          struct ucs4_with_ccc t = src[0];
          src[0] = src[2];
          src[2] = src[1];
          src[1] = t;
        }
    } else {
      if (((&src[0])->ccc - (&src[2])->ccc) <= 0) {
        struct ucs4_with_ccc t = src[0];
        src[0] = src[1];
        src[1] = t;
      } else
        if (((&src[1])->ccc - (&src[2])->ccc) <= 0) {
          struct ucs4_with_ccc t = src[0];
          src[0] = src[1];
          src[1] = src[2];
          src[2] = t;
        } else {
          struct ucs4_with_ccc t = src[0];
          src[0] = src[2];
          src[2] = t;
        }
    }
  break;
  default:
    {
      size_t n1 = n / 2;
      size_t n2 = (n + 1) / 2;
      libunistring_gl_uninorm_decompose_merge_sort_inplace(src + n1, n2, tmp);
      gl_uninorm_decompose_merge_sort_fromto(src, tmp, n1, tmp + n1);
      merge(tmp, n1, src + n1, n2, src);
    }
  break;
  }
}

c_tu_end sourceTU

end Libunistring.LibUninorm.DecomposeInternal
