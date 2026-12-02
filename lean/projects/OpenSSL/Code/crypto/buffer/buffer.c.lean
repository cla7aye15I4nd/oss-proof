import C99.DSL

set_option maxRecDepth 2000000
set_option maxHeartbeats 0

namespace OpenSSL.CryptoBuffer.Buffer

open C99

c_tu_begin sourceTU "crypto/buffer/buffer.c"


c_typedef unsigned long size_t;

c_pp "extern void * memcpy(void *restrict, const void *restrict, size_t) __attribute__((nothrow, nonnull(1, 2)));"
c_proto extern void * memcpy(void * __dest, const void * __src, size_t __n);

c_pp "extern void * memset(void *, int, size_t) __attribute__((nothrow, nonnull(1)));"
c_proto extern void * memset(void * __s, int __c, size_t __n);

c_fwd struct buf_mem_st;

c_typedef struct buf_mem_st BUF_MEM;

c_pp "void * CRYPTO_zalloc(size_t, const char *, int) __attribute__((malloc));"
c_proto void * CRYPTO_zalloc(size_t num, const char * file, int line);

c_proto void CRYPTO_free(void * ptr, const char * file, int line);

c_proto void CRYPTO_clear_free(void * ptr, size_t num, const char * file, int line);

c_proto void * CRYPTO_realloc(void * addr, size_t num, const char * file, int line);

c_proto void * CRYPTO_clear_realloc(void * addr, size_t old_num, size_t num, const char * file, int line);

c_pp "void * CRYPTO_secure_malloc(size_t, const char *, int) __attribute__((malloc));"
c_proto void * CRYPTO_secure_malloc(size_t num, const char * file, int line);

c_proto void CRYPTO_secure_clear_free(void * ptr, size_t num, const char * file, int line);

c_struct buf_mem_st {
  size_t length;
  char * data;
  size_t max;
  unsigned long flags;
};

c_proto BUF_MEM * BUF_MEM_new(void);

c_proto void ERR_new(void);

c_proto void ERR_set_debug(const char * file, int line, const char * func);

c_proto void ERR_set_error(int lib, int reason, const char * fmt, ...);

c_fn BUF_MEM * BUF_MEM_new_ex(unsigned long flags) {
  BUF_MEM * ret;
  ret = BUF_MEM_new();
  if (ret != ((void *)0))
    ret->flags = flags;
  return ret;
}

c_fn BUF_MEM * BUF_MEM_new(void) {
  BUF_MEM * ret;
  ret = CRYPTO_zalloc((sizeof((*ret))), "crypto/buffer/buffer.c", 35);
  if (ret == ((void *)0))
    return ((void *)0);
  return ret;
}

c_fn void BUF_MEM_free(BUF_MEM * a) {
  if (a == ((void *)0))
    return;
  if (a->data != ((void *)0)) {
    if (a->flags & 1)
      CRYPTO_secure_clear_free(a->data, a->max, "crypto/buffer/buffer.c", 47);
    else
      CRYPTO_clear_free(a->data, a->max, "crypto/buffer/buffer.c", 49);
  }
  CRYPTO_free(a, "crypto/buffer/buffer.c", 51);
}

c_fn static char * sec_alloc_realloc(BUF_MEM * str, size_t len) {
  char * ret;
  ret = CRYPTO_secure_malloc(len, "crypto/buffer/buffer.c", 60);
  if (str->data != ((void *)0)) {
    if (ret != ((void *)0)) {
      memcpy(ret, str->data, str->length);
      CRYPTO_secure_clear_free(str->data, str->length, "crypto/buffer/buffer.c", 64);
      str->data = ((void *)0);
    }
  }
  return ret;
}

c_fn size_t BUF_MEM_grow(BUF_MEM * str, size_t len) {
  char * ret;
  size_t n;
  if (str->length >= len) {
    str->length = len;
    return len;
  }
  if (str->max >= len) {
    if (str->data != ((void *)0))
      memset(&str->data[str->length], 0, len - str->length);
    str->length = len;
    return len;
  }
  if (len > 1610612732) {
    (ERR_new(), ERR_set_debug("crypto/buffer/buffer.c", 88, __func__), ERR_set_error)((7), ((262 | (2 << 18L))), ((void *)0));
    return 0;
  }
  n = (len + 3) / 3 * 4;
  if ((str->flags & 1))
    ret = sec_alloc_realloc(str, n);
  else
    ret = CRYPTO_realloc(str->data, n, "crypto/buffer/buffer.c", 95);
  if (ret == ((void *)0)) {
    len = 0;
  } else {
    str->data = ret;
    str->max = n;
    memset(&str->data[str->length], 0, len - str->length);
    str->length = len;
  }
  return len;
}

c_fn size_t BUF_MEM_grow_clean(BUF_MEM * str, size_t len) {
  char * ret;
  size_t n;
  if (str->length >= len) {
    if (str->data != ((void *)0))
      memset(&str->data[len], 0, str->length - len);
    str->length = len;
    return len;
  }
  if (str->max >= len) {
    memset(&str->data[str->length], 0, len - str->length);
    str->length = len;
    return len;
  }
  if (len > 1610612732) {
    (ERR_new(), ERR_set_debug("crypto/buffer/buffer.c", 125, __func__), ERR_set_error)((7), ((262 | (2 << 18L))), ((void *)0));
    return 0;
  }
  n = (len + 3) / 3 * 4;
  if ((str->flags & 1))
    ret = sec_alloc_realloc(str, n);
  else
    ret = CRYPTO_clear_realloc(str->data, str->max, n, "crypto/buffer/buffer.c", 132);
  if (ret == ((void *)0)) {
    len = 0;
  } else {
    str->data = ret;
    str->max = n;
    memset(&str->data[str->length], 0, len - str->length);
    str->length = len;
  }
  return len;
}

c_fn void BUF_reverse(unsigned char * out, const unsigned char * in, size_t size) {
  size_t i;
  if (in) {
    out += size - 1;
    for (i = 0; i < size; i++)
      *out.- = *in++;
  } else {
    unsigned char * q;
    char c;
    q = out + size - 1;
    for (i = 0; i < size / 2; i++) {
      c = *q;
      *q.- = *out;
      *out++ = c;
    }
  }
}

c_tu_end sourceTU

end OpenSSL.CryptoBuffer.Buffer
