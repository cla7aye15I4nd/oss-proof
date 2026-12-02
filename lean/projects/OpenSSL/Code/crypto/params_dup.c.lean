import C99.DSL

set_option maxRecDepth 2000000
set_option maxHeartbeats 0

namespace OpenSSL.Crypto.ParamsDup

open C99

c_tu_begin sourceTU "crypto/params_dup.c"


c_typedef unsigned long size_t;

c_pp "extern void * memcpy(void *restrict, const void *restrict, size_t) __attribute__((nothrow, nonnull(1, 2)));"
c_proto extern void * memcpy(void * __dest, const void * __src, size_t __n);

c_pp "extern void * memset(void *, int, size_t) __attribute__((nothrow, nonnull(1)));"
c_proto extern void * memset(void * __s, int __c, size_t __n);

c_typedef unsigned long __uintmax_t;

c_typedef __uintmax_t uintmax_t;

c_typedef uintmax_t ossl_uintmax_t;

c_fwd struct ossl_param_st;

c_typedef struct ossl_param_st OSSL_PARAM;

c_struct ossl_param_st {
  const char * key;
  unsigned int data_type;
  void * data;
  size_t data_size;
  size_t return_size;
};

c_typedef int (*__compar_fn_t)(const void *, const void *);

c_pp "extern void qsort(void *, size_t, size_t, __compar_fn_t) __attribute__((nonnull(1, 4)));"
c_proto extern void qsort(void * __base, size_t __nmemb, size_t __size, __compar_fn_t __compar);

c_proto int OPENSSL_strcasecmp(const char * s1, const char * s2);

c_pp "void * CRYPTO_zalloc(size_t, const char *, int) __attribute__((malloc));"
c_proto void * CRYPTO_zalloc(size_t num, const char * file, int line);

c_pp "void * CRYPTO_calloc(size_t, size_t, const char *, int) __attribute__((malloc));"
c_proto void * CRYPTO_calloc(size_t num, size_t size, const char * file, int line);

c_proto void CRYPTO_free(void * ptr, const char * file, int line);

c_pp "void * CRYPTO_secure_zalloc(size_t, const char *, int) __attribute__((malloc));"
c_proto void * CRYPTO_secure_zalloc(size_t num, const char * file, int line);

c_proto void CRYPTO_secure_clear_free(void * ptr, size_t num, const char * file, int line);

c_proto int CRYPTO_secure_allocated(const void * ptr);

c_proto void OPENSSL_cleanse(void * ptr, size_t len);

c_proto void ERR_new(void);

c_proto void ERR_set_debug(const char * file, int line, const char * func);

c_proto void ERR_set_error(int lib, int reason, const char * fmt, ...);

c_pp "__attribute__((unused))"
c_fn static inline size_t safe_add_size_t(size_t a, size_t b, int * err) {
  size_t r;
  if (!__builtin_add_overflow(a, b, &r))
    return r;
  *err |= 1;
  return a + b;
}

c_pp "__attribute__((unused))"
c_fn static inline size_t safe_mul_size_t(size_t a, size_t b, int * err) {
  size_t r;
  if (!__builtin_mul_overflow(a, b, &r))
    return r;
  *err |= 1;
  return r;
}

c_pp "__attribute__((unused))"
c_fn static inline void ossl_report_alloc_err_ex(const char *const file, const int line, const int reason) {
  if (file != ((void *)0) || line != 0) {
    ERR_new();
    ERR_set_debug(file, line, ((void *)0));
    ERR_set_error(15, reason, ((void *)0));
  }
}

c_pp "__attribute__((unused))"
c_fn static inline void ossl_report_alloc_err_of(const char *const file, const int line) {
  ossl_report_alloc_err_ex(file, line, 127);
}

c_pp "__attribute__((unused))"
c_fn static inline _Bool ossl_size_mul(const size_t num, const size_t size, size_t * bytes, const char *const file, const int line) {
  int err = 0;
  *bytes = safe_mul_size_t(num, size, &err);
  if (__builtin_expect(!!(err != 0), 0)) {
    ossl_report_alloc_err_of(file, line);
    return 0;
  }
  return 1;
}

c_pp "__attribute__((unused))"
c_fn static inline _Bool ossl_size_add(const size_t size1, const size_t size2, size_t * bytes, const char *const file, const int line) {
  int err = 0;
  *bytes = safe_add_size_t(size1, size2, &err);
  if (__builtin_expect(!!(err != 0), 0)) {
    ossl_report_alloc_err_of(file, line);
    return 0;
  }
  return 1;
}

c_typedef union {
  double align;
  ossl_uintmax_t align_int;
  void * align_ptr;
} OSSL_PARAM_ALIGNED_BLOCK;

c_proto size_t ossl_param_bytes_to_blocks(size_t bytes);

c_proto void ossl_param_set_secure_block(OSSL_PARAM * last, void * secure_buffer, size_t secure_buffer_sz);

c_typedef struct {
  OSSL_PARAM_ALIGNED_BLOCK * alloc;
  OSSL_PARAM_ALIGNED_BLOCK * cur;
  size_t blocks;
  size_t alloc_sz;
} OSSL_PARAM_BUF;

c_fn size_t ossl_param_bytes_to_blocks(size_t bytes) {
  return (bytes + (sizeof(OSSL_PARAM_ALIGNED_BLOCK)) - 1) / (sizeof(OSSL_PARAM_ALIGNED_BLOCK));
}

c_fn static int ossl_param_buf_alloc(OSSL_PARAM_BUF * out, size_t extra_blocks, int is_secure) {
  size_t num_blocks;
  size_t sz = 0;
  if (__builtin_expect(!!(!ossl_size_add(extra_blocks, out->blocks, &num_blocks, "crypto/params_dup.c", 41) || !ossl_size_mul(num_blocks, (sizeof(OSSL_PARAM_ALIGNED_BLOCK)), &sz, "crypto/params_dup.c", 43)), 0))
    return 0;
  out->alloc = is_secure ? CRYPTO_secure_zalloc(sz, "crypto/params_dup.c", 46) : CRYPTO_zalloc(sz, "crypto/params_dup.c", 46);
  if (out->alloc == ((void *)0))
    return 0;
  out->alloc_sz = sz;
  out->cur = out->alloc + extra_blocks;
  return 1;
}

c_fn void ossl_param_set_secure_block(OSSL_PARAM * last, void * secure_buffer, size_t secure_buffer_sz) {
  last->key = ((void *)0);
  last->data_size = secure_buffer_sz;
  last->data = secure_buffer;
  last->data_type = 127;
}

c_fn static OSSL_PARAM * ossl_param_dup(const OSSL_PARAM * src, OSSL_PARAM * dst, OSSL_PARAM_BUF * buf, int * param_count) {
  const OSSL_PARAM * in;
  int has_dst = (dst != ((void *)0));
  int is_secure;
  size_t param_sz;
  size_t blks;
  for (in = src; in->key != ((void *)0); in++) {
    is_secure = CRYPTO_secure_allocated(in->data);
    if (has_dst) {
      *dst = *in;
      dst->data = buf[is_secure].cur;
    }
    if (in->data_type == 7 || in->data_type == 6) {
      param_sz = (sizeof((in->data)));
      if (has_dst)
        *((const void * *)dst->data) = *(const void * *)in->data;
    } else {
      param_sz = in->data_size;
      if (has_dst)
        memcpy(dst->data, in->data, param_sz);
    }
    if (in->data_type == 4)
      param_sz++;
    blks = ossl_param_bytes_to_blocks(param_sz);
    if (has_dst) {
      dst++;
      buf[is_secure].cur += blks;
    } else {
      buf[is_secure].blocks += blks;
    }
    if (param_count != ((void *)0))
      ++*param_count;
  }
  return dst;
}

c_fn OSSL_PARAM * OSSL_PARAM_dup(const OSSL_PARAM * src) {
  size_t param_blocks;
  OSSL_PARAM_BUF buf[2];
  OSSL_PARAM * last;
  OSSL_PARAM * dst;
  int param_count = 1;
  if (src == ((void *)0)) {
    (ERR_new(), ERR_set_debug("crypto/params_dup.c", 113, __func__), ERR_set_error)((15), ((258 | ((1 << 18L) | (2 << 18L)))), ((void *)0));
    return ((void *)0);
  }
  memset(buf, 0, (sizeof((buf))));
  (void)ossl_param_dup(src, ((void *)0), buf, &param_count);
  param_blocks = ossl_param_bytes_to_blocks(param_count * (sizeof((*src))));
  if (!ossl_param_buf_alloc(&buf[0], param_blocks, 0))
    return ((void *)0);
  if (buf[1].blocks > 0 && !ossl_param_buf_alloc(&buf[1], 0, 1)) {
    CRYPTO_free(buf[0].alloc, "crypto/params_dup.c", 133);
    return ((void *)0);
  }
  dst = (OSSL_PARAM *)buf[0].alloc;
  last = ossl_param_dup(src, dst, buf, ((void *)0));
  ossl_param_set_secure_block(last, buf[1].alloc, buf[1].alloc_sz);
  last->return_size = buf[0].alloc_sz;
  return dst;
}

c_fn static int compare_params(const void * left, const void * right) {
  const OSSL_PARAM * l = *(const OSSL_PARAM * *)left;
  const OSSL_PARAM * r = *(const OSSL_PARAM * *)right;
  return OPENSSL_strcasecmp(l->key, r->key);
}

c_fn OSSL_PARAM * OSSL_PARAM_merge(const OSSL_PARAM * p1, const OSSL_PARAM * p2) {
  const OSSL_PARAM * list1[129];
  const OSSL_PARAM * list2[129];
  const OSSL_PARAM * p = ((void *)0);
  const OSSL_PARAM * * p1cur;
  const OSSL_PARAM * * p2cur;
  OSSL_PARAM * params;
  OSSL_PARAM * dst;
  size_t list1_sz = 0;
  size_t list2_sz = 0;
  int diff;
  if (p1 == ((void *)0) && p2 == ((void *)0)) {
    (ERR_new(), ERR_set_debug("crypto/params_dup.c", 165, __func__), ERR_set_error)((15), ((258 | ((1 << 18L) | (2 << 18L)))), ((void *)0));
    return ((void *)0);
  }
  if (p1 != ((void *)0)) {
    for (p = p1; p->key != ((void *)0) && list1_sz < 128; p++)
      list1[list1_sz++] = p;
  }
  list1[list1_sz] = ((void *)0);
  if (p2 != ((void *)0)) {
    for (p = p2; p->key != ((void *)0) && list2_sz < 128; p++)
      list2[list2_sz++] = p;
  }
  list2[list2_sz] = ((void *)0);
  if (list1_sz == 0 && list2_sz == 0) {
    (ERR_new(), ERR_set_debug("crypto/params_dup.c", 183, __func__), ERR_set_error)((15), (131), ((void *)0));
    return ((void *)0);
  }
  qsort(list1, list1_sz, (sizeof(OSSL_PARAM *)), compare_params);
  qsort(list2, list2_sz, (sizeof(OSSL_PARAM *)), compare_params);
  params = CRYPTO_calloc(list1_sz + list2_sz + 1, (sizeof((*p1))), "crypto/params_dup.c", 192);
  if (params == ((void *)0))
    return ((void *)0);
  dst = params;
  p1cur = list1;
  p2cur = list2;
  while (1) {
    if (*p1cur == ((void *)0)) {
      while (*p2cur != ((void *)0)) {
        *dst++ = **p2cur;
        p2cur++;
      }
      break;
    }
    if (*p2cur == ((void *)0)) {
      while (*p1cur != ((void *)0)) {
        *dst++ = **p1cur;
        p1cur++;
      }
      break;
    }
    diff = OPENSSL_strcasecmp((*p1cur)->key, (*p2cur)->key);
    if (diff == 0) {
      *dst++ = **p2cur;
      p2cur++;
      p1cur++;
    } else
      if (diff > 0) {
        *dst++ = **p2cur;
        p2cur++;
      } else {
        *dst++ = **p1cur;
        p1cur++;
      }
  }
  return params;
}

c_fn void OSSL_PARAM_free(OSSL_PARAM * params) {
  if (params != ((void *)0)) {
    OSSL_PARAM * p;
    for (p = params; p->key != ((void *)0); p++)
      ;
    if (p->data_type == 127)
      CRYPTO_secure_clear_free(p->data, p->data_size, "crypto/params_dup.c", 241);
    CRYPTO_free(params, "crypto/params_dup.c", 242);
  }
}

c_fn void OSSL_PARAM_clear_free(OSSL_PARAM * params) {
  if (params != ((void *)0)) {
    OSSL_PARAM * p;
    for (p = params; p->key != ((void *)0); p++)
      ;
    if (p->data_type == 127)
      CRYPTO_secure_clear_free(p->data, p->data_size, "crypto/params_dup.c", 254);
    if (p->return_size > 0 && p->return_size != ((size_t)-1))
      OPENSSL_cleanse(params, p->return_size);
    CRYPTO_free(params, "crypto/params_dup.c", 257);
  }
}

c_tu_end sourceTU

end OpenSSL.Crypto.ParamsDup
