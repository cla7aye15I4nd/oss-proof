import C99.DSL

set_option maxRecDepth 2000000
set_option maxHeartbeats 0

namespace Libunistring.LibUninorm.UninormFilter

open C99

c_tu_begin sourceTU "lib/uninorm/uninorm-filter.c"


c_typedef unsigned long size_t;

c_typedef unsigned int __uint32_t;

c_typedef __uint32_t uint32_t;

c_typedef uint32_t ucs4_t;

c_fwd struct unicode_normalization_form;

c_typedef const struct unicode_normalization_form * uninorm_t;

c_fwd struct uninorm_filter;

c_proto extern int uninorm_filter_free(struct uninorm_filter * filter);

c_proto extern struct uninorm_filter * uninorm_filter_create(uninorm_t nf, int (*stream_func)(void *, ucs4_t), void * stream_data);

c_proto extern int uninorm_filter_write(struct uninorm_filter * filter, ucs4_t uc);

c_proto extern int uninorm_filter_flush(struct uninorm_filter * filter);

c_pp "extern int * __errno_location(void) __attribute__((nothrow, const));"
c_proto extern int * __errno_location(void);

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

c_pp "inline const char * libunistring__gl_strnul(const char *) __attribute__((pure, nonnull(1)));"
c_pp "inline"
c_proto const char * libunistring__gl_strnul(const char * string);

c_pp "inline"
c_fn const char * libunistring__gl_strnul(const char * string) {
  return string + strlen(string);
}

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

c_struct uninorm_filter {
  int (*decomposer)(ucs4_t, ucs4_t *);
  ucs4_t (*composer)(ucs4_t, ucs4_t);
  int (*stream_func)(void *, ucs4_t);
  void * stream_data;
  struct ucs4_with_ccc sortbuf_preallocated[128];
  struct ucs4_with_ccc * sortbuf;
  size_t sortbuf_allocated;
  size_t sortbuf_count;
};

c_fn struct uninorm_filter * uninorm_filter_create(uninorm_t nf, int (*stream_func)(void *, ucs4_t), void * stream_data) {
  struct uninorm_filter * filter = (struct uninorm_filter *)malloc((sizeof(struct uninorm_filter)));
  if (filter == ((void *)0))
    return ((void *)0);
  filter->decomposer = nf->decomposer;
  filter->composer = nf->composer;
  filter->stream_func = stream_func;
  filter->stream_data = stream_data;
  filter->sortbuf = filter->sortbuf_preallocated;
  filter->sortbuf_allocated = 64;
  filter->sortbuf_count = 0;
  return filter;
}

c_fn int uninorm_filter_write(struct uninorm_filter * filter, ucs4_t uc_arg) {
  ucs4_t decomposed[32];
  int decomposed_count;
  decomposed[0] = uc_arg;
  decomposed_count = 1;
  {
    int curr = 0;
    for (; curr < decomposed_count; ) {
      ucs4_t curr_decomposed[32];
      int curr_decomposed_count = filter->decomposer(decomposed[curr], curr_decomposed);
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
  {
    struct ucs4_with_ccc * sortbuf = filter->sortbuf;
    size_t sortbuf_count = filter->sortbuf_count;
    {
      int i = 0;
      for (; i < decomposed_count; i++) {
        ucs4_t uc = decomposed[i];
        int ccc = uc_combining_class(uc);
        if (ccc == 0) {
          if (sortbuf_count > 1)
            libunistring_gl_uninorm_decompose_merge_sort_inplace(sortbuf, sortbuf_count, sortbuf + sortbuf_count);
          if (filter->composer != ((void *)0)) {
            if (sortbuf_count > 0 && sortbuf[0].ccc == 0) {
              {
                size_t j = 1;
                for (; j < sortbuf_count; ) {
                  if (sortbuf[j].ccc > sortbuf[j - 1].ccc) {
                    ucs4_t combined = filter->composer(sortbuf[0].code, sortbuf[j].code);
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
              if (sortbuf_count == 1) {
                ucs4_t combined = filter->composer(sortbuf[0].code, uc);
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
              int ret = filter->stream_func(filter->stream_data, muc);
              if (ret < 0) {
                filter->sortbuf_count = 0;
                return -1;
              }
            }
          }
          sortbuf_count = 0;
        }
        if (sortbuf_count == filter->sortbuf_allocated) {
          if (filter->sortbuf_allocated > (size_t)-1 / (4 * (sizeof(struct ucs4_with_ccc)))) {
            (*__errno_location()) = 12;
            filter->sortbuf_count = sortbuf_count;
            return -1;
          }
          size_t new_allocated = 2 * filter->sortbuf_allocated;
          struct ucs4_with_ccc * new_sortbuf = (struct ucs4_with_ccc *)malloc(2 * new_allocated * (sizeof(struct ucs4_with_ccc)));
          if (new_sortbuf == ((void *)0)) {
            filter->sortbuf_count = sortbuf_count;
            return -1;
          }
          memcpy(new_sortbuf, filter->sortbuf, sortbuf_count * (sizeof(struct ucs4_with_ccc)));
          if (filter->sortbuf != filter->sortbuf_preallocated)
            free(filter->sortbuf);
          filter->sortbuf = new_sortbuf;
          filter->sortbuf_allocated = new_allocated;
          sortbuf = filter->sortbuf;
        }
        sortbuf[sortbuf_count].code = uc;
        sortbuf[sortbuf_count].ccc = ccc;
        sortbuf_count++;
      }
    }
    filter->sortbuf_count = sortbuf_count;
  }
  return 0;
}

c_fn int uninorm_filter_flush(struct uninorm_filter * filter) {
  struct ucs4_with_ccc *const sortbuf = filter->sortbuf;
  size_t sortbuf_count = filter->sortbuf_count;
  if (sortbuf_count > 1)
    libunistring_gl_uninorm_decompose_merge_sort_inplace(sortbuf, sortbuf_count, sortbuf + sortbuf_count);
  if (filter->composer != ((void *)0)) {
    if (sortbuf_count > 0 && sortbuf[0].ccc == 0) {
      {
        size_t j = 1;
        for (; j < sortbuf_count; ) {
          if (sortbuf[j].ccc > sortbuf[j - 1].ccc) {
            ucs4_t combined = filter->composer(sortbuf[0].code, sortbuf[j].code);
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
    }
  }
  {
    size_t j = 0;
    for (; j < sortbuf_count; j++) {
      ucs4_t muc = sortbuf[j].code;
      int ret = filter->stream_func(filter->stream_data, muc);
      if (ret < 0) {
        filter->sortbuf_count = 0;
        return -1;
      }
    }
  }
  filter->sortbuf_count = 0;
  return 0;
}

c_fn int uninorm_filter_free(struct uninorm_filter * filter) {
  int ret = uninorm_filter_flush(filter);
  if (ret < 0)
    return -1;
  if (filter->sortbuf_count > 0)
    abort();
  if (filter->sortbuf != filter->sortbuf_preallocated)
    free(filter->sortbuf);
  free(filter);
  return 0;
}

c_tu_end sourceTU

end Libunistring.LibUninorm.UninormFilter
