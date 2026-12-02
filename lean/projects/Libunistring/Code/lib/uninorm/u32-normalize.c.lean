import C99.DSL

set_option maxRecDepth 2000000
set_option maxHeartbeats 0

namespace Libunistring.LibUninorm.U32Normalize

open C99

c_tu_begin sourceTU "lib/uninorm/u32-normalize.c"


c_typedef long ptrdiff_t;

c_typedef unsigned long size_t;

c_typedef unsigned char __uint8_t;

c_typedef unsigned short __uint16_t;

c_typedef unsigned int __uint32_t;

c_typedef __uint8_t uint8_t;

c_typedef __uint16_t uint16_t;

c_typedef __uint32_t uint32_t;

c_typedef uint32_t ucs4_t;

c_fwd struct unicode_normalization_form;

c_typedef const struct unicode_normalization_form * uninorm_t;

c_proto extern uint32_t * u32_normalize(uninorm_t nf, const uint32_t * s, size_t n, uint32_t * resultbuf, size_t * lengthp);

c_pp "extern int * __errno_location(void) __attribute__((nothrow, const));"
c_proto extern int * __errno_location(void);

c_pp "extern void * malloc(size_t) __attribute__((nothrow, malloc));"
c_proto extern void * malloc(size_t __size);

c_pp "extern void * realloc(void *, size_t) __attribute__((nothrow));"
c_proto extern void * realloc(void * __ptr, size_t __size);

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

c_pp "inline const char * libunistring__gl_strnul(const char *) __attribute__((pure, nonnull(1)));"
c_pp "inline"
c_proto const char * libunistring__gl_strnul(const char * string);

c_pp "inline"
c_fn const char * libunistring__gl_strnul(const char * string) {
  return string + strlen(string);
}

c_proto extern int u8_mbtouc_unsafe_aux(ucs4_t * puc, const uint8_t * s, size_t n);

c_fn static inline int u8_mbtouc_unsafe(ucs4_t * puc, const uint8_t * s, size_t n) {
  uint8_t c = *s;
  if (c < 128) {
    *puc = c;
    return 1;
  } else
    return u8_mbtouc_unsafe_aux(puc, s, n);
}

c_proto extern int u16_mbtouc_unsafe_aux(ucs4_t * puc, const uint16_t * s, size_t n);

c_fn static inline int u16_mbtouc_unsafe(ucs4_t * puc, const uint16_t * s, size_t n) {
  uint16_t c = *s;
  if (c < 55296 || c >= 57344) {
    *puc = c;
    return 1;
  } else
    return u16_mbtouc_unsafe_aux(puc, s, n);
}

c_fn static inline int u32_mbtouc_unsafe(ucs4_t * puc, const uint32_t * s, size_t unnamed_n) {
  uint32_t c = *s;
  if (c < 55296 || (c >= 57344 && c < 1114112))
    *puc = c;
  else
    *puc = 65533;
  return 1;
}

c_proto extern int u8_mbtouc_aux(ucs4_t * puc, const uint8_t * s, size_t n);

c_fn static inline int u8_mbtouc(ucs4_t * puc, const uint8_t * s, size_t n) {
  uint8_t c = *s;
  if (c < 128) {
    *puc = c;
    return 1;
  } else
    return u8_mbtouc_aux(puc, s, n);
}

c_proto extern int u16_mbtouc_aux(ucs4_t * puc, const uint16_t * s, size_t n);

c_fn static inline int u16_mbtouc(ucs4_t * puc, const uint16_t * s, size_t n) {
  uint16_t c = *s;
  if (c < 55296 || c >= 57344) {
    *puc = c;
    return 1;
  } else
    return u16_mbtouc_aux(puc, s, n);
}

c_fn static inline int u32_mbtouc(ucs4_t * puc, const uint32_t * s, size_t unnamed_n) {
  uint32_t c = *s;
  if (c < 55296 || (c >= 57344 && c < 1114112))
    *puc = c;
  else
    *puc = 65533;
  return 1;
}

c_proto extern int u8_uctomb_aux(uint8_t * s, ucs4_t uc, ptrdiff_t n);

c_fn static inline int u8_uctomb(uint8_t * s, ucs4_t uc, ptrdiff_t n) {
  if (uc < 128 && n > 0) {
    s[0] = uc;
    return 1;
  } else
    return u8_uctomb_aux(s, uc, n);
}

c_proto extern int u16_uctomb_aux(uint16_t * s, ucs4_t uc, ptrdiff_t n);

c_fn static inline int u16_uctomb(uint16_t * s, ucs4_t uc, ptrdiff_t n) {
  if (uc < 55296 && n > 0) {
    s[0] = uc;
    return 1;
  } else
    return u16_uctomb_aux(s, uc, n);
}

c_fn static inline int u32_uctomb(uint32_t * s, ucs4_t uc, ptrdiff_t n) {
  if (uc < 55296 || (uc >= 57344 && uc < 1114112)) {
    if (n > 0) {
      *s = uc;
      return 1;
    } else
      return -2;
  } else
    return -1;
}

c_proto extern uint32_t * u32_cpy(uint32_t * dest, const uint32_t * src, size_t n);

c_pp "extern int uc_combining_class(ucs4_t) __attribute__((const));"
c_proto extern int uc_combining_class(ucs4_t uc);

c_struct unicode_normalization_form {
  unsigned int description;
  int (*decomposer)(ucs4_t, ucs4_t *);
  ucs4_t (*composer)(ucs4_t, ucs4_t);
  const struct unicode_normalization_form * decomposing_variant;
};

c_struct ucs4_with_ccc {
  ucs4_t code;
  int ccc;
};

c_proto extern void libunistring_gl_uninorm_decompose_merge_sort_inplace(struct ucs4_with_ccc * src, size_t n, struct ucs4_with_ccc * tmp);

c_fn uint32_t * u32_normalize(uninorm_t nf, const uint32_t * s, size_t n, uint32_t * resultbuf, size_t * lengthp) {
  int (*decomposer)(ucs4_t, ucs4_t *) = nf->decomposer;
  ucs4_t (*composer)(ucs4_t, ucs4_t) = nf->composer;
  uint32_t * result;
  size_t allocated;
  if (resultbuf == ((void *)0)) {
    result = ((void *)0);
    allocated = 0;
  } else {
    result = resultbuf;
    allocated = *lengthp;
  }
  size_t length = 0;
  struct ucs4_with_ccc sortbuf_preallocated[128];
  struct ucs4_with_ccc * sortbuf = sortbuf_preallocated;
  size_t sortbuf_allocated = 64;
  size_t sortbuf_count = 0;
  {
    const uint32_t * s_end = s + n;
    for (; ; ) {
      int count;
      ucs4_t decomposed[32];
      int decomposed_count;
      if (s < s_end) {
        count = u32_mbtouc_unsafe(&decomposed[0], s, s_end - s);
        decomposed_count = 1;
        {
          int curr = 0;
          for (; curr < decomposed_count; ) {
            ucs4_t curr_decomposed[32];
            int curr_decomposed_count;
            curr_decomposed_count = decomposer(decomposed[curr], curr_decomposed);
            if (curr_decomposed_count >= 0) {
              int shift = curr_decomposed_count - 1;
              if (shift < 0)
                abort();
              if (shift > 0) {
                decomposed_count += shift;
                if (decomposed_count > 32)
                  abort();
                {
                  int j = decomposed_count - 1 - shift;
                  for (; j > curr; j.-)
                    decomposed[j + shift] = decomposed[j];
                }
              }
              for (; shift >= 0; shift.-)
                decomposed[curr + shift] = curr_decomposed[shift];
            } else {
              curr++;
            }
          }
        }
      } else {
        count = 0;
        decomposed_count = 0;
      }
      int i = 0;
      for (; ; ) {
        ucs4_t uc;
        int ccc;
        if (s < s_end) {
          if (i == decomposed_count)
            break;
          uc = decomposed[i];
          ccc = uc_combining_class(uc);
        } else {
          uc = 0;
          ccc = 0;
        }
        if (ccc == 0) {
          if (sortbuf_count > 1)
            libunistring_gl_uninorm_decompose_merge_sort_inplace(sortbuf, sortbuf_count, sortbuf + sortbuf_count);
          if (composer != ((void *)0)) {
            if (sortbuf_count > 0 && sortbuf[0].ccc == 0) {
              {
                size_t j = 1;
                for (; j < sortbuf_count; ) {
                  if (sortbuf[j].ccc > sortbuf[j - 1].ccc) {
                    ucs4_t combined = composer(sortbuf[0].code, sortbuf[j].code);
                    if (combined) {
                      sortbuf[0].code = combined;
                      {
                        size_t k = j + 1;
                        for (; k < sortbuf_count; k++)
                          sortbuf[k - 1] = sortbuf[k];
                      }
                      sortbuf_count.-;
                      continue;
                    }
                  }
                  j++;
                }
              }
              if (s < s_end && sortbuf_count == 1) {
                ucs4_t combined = composer(sortbuf[0].code, uc);
                if (combined) {
                  uc = combined;
                  ccc = 0;
                  sortbuf_count = 0;
                }
              }
            }
          }
          {
            size_t j = 0;
            for (; j < sortbuf_count; j++) {
              ucs4_t muc = sortbuf[j].code;
              if (length < allocated) {
                int ret = u32_uctomb(result + length, muc, allocated - length);
                if (ret == -1) {
                  (*__errno_location()) = 22;
                  goto fail;
                }
                if (ret >= 0) {
                  length += ret;
                  goto done_appending;
                }
              }
              {
                size_t old_allocated = allocated;
                size_t new_allocated = 2 * old_allocated;
                if (new_allocated < 64)
                  new_allocated = 64;
                if (new_allocated < old_allocated)
                  abort();
                {
                  uint32_t * larger_result;
                  if (result == ((void *)0)) {
                    larger_result = (uint32_t *)malloc(new_allocated * (sizeof(uint32_t)));
                    if (larger_result == ((void *)0)) {
                      (*__errno_location()) = 12;
                      goto fail;
                    }
                  } else
                    if (result == resultbuf) {
                      larger_result = (uint32_t *)malloc(new_allocated * (sizeof(uint32_t)));
                      if (larger_result == ((void *)0)) {
                        (*__errno_location()) = 12;
                        goto fail;
                      }
                      u32_cpy(larger_result, resultbuf, length);
                    } else {
                      larger_result = (uint32_t *)realloc(result, new_allocated * (sizeof(uint32_t)));
                      if (larger_result == ((void *)0)) {
                        (*__errno_location()) = 12;
                        goto fail;
                      }
                    }
                  result = larger_result;
                  allocated = new_allocated;
                  {
                    int ret = u32_uctomb(result + length, muc, allocated - length);
                    if (ret == -1) {
                      (*__errno_location()) = 22;
                      goto fail;
                    }
                    if (ret < 0)
                      abort();
                    length += ret;
                    goto done_appending;
                  }
                }
              }
              done_appending:
              ;
            }
          }
          sortbuf_count = 0;
        }
        if (!(s < s_end))
          break;
        if (sortbuf_count == sortbuf_allocated) {
          sortbuf_allocated = 2 * sortbuf_allocated;
          if (sortbuf_allocated < sortbuf_count)
            abort();
          struct ucs4_with_ccc * new_sortbuf = (struct ucs4_with_ccc *)malloc(2 * sortbuf_allocated * (sizeof(struct ucs4_with_ccc)));
          if (new_sortbuf == ((void *)0)) {
            (*__errno_location()) = 12;
            goto fail;
          }
          memcpy(new_sortbuf, sortbuf, sortbuf_count * (sizeof(struct ucs4_with_ccc)));
          if (sortbuf != sortbuf_preallocated)
            free(sortbuf);
          sortbuf = new_sortbuf;
        }
        sortbuf[sortbuf_count].code = uc;
        sortbuf[sortbuf_count].ccc = ccc;
        sortbuf_count++;
        i++;
      }
      if (!(s < s_end))
        break;
      s += count;
    }
  }
  if (length == 0) {
    if (result == ((void *)0)) {
      result = (uint32_t *)malloc(1);
      if (result == ((void *)0)) {
        (*__errno_location()) = 12;
        goto fail;
      }
    }
  } else
    if (result != resultbuf && length < allocated) {
      uint32_t * memory = (uint32_t *)realloc(result, length * (sizeof(uint32_t)));
      if (memory != ((void *)0))
        result = memory;
    }
  if (sortbuf_count > 0)
    abort();
  if (sortbuf != sortbuf_preallocated)
    free(sortbuf);
  *lengthp = length;
  return result;
  fail:
  {
    int saved_errno = (*__errno_location());
    if (sortbuf != sortbuf_preallocated)
      free(sortbuf);
    if (result != resultbuf)
      free(result);
    (*__errno_location()) = saved_errno;
  }
  return ((void *)0);
}

c_tu_end sourceTU

end Libunistring.LibUninorm.U32Normalize
