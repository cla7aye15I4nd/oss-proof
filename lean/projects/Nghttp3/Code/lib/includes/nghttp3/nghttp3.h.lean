import C99.DSL

/-! The part of the nghttp3 public ABI used by the version query, error functions and debug callback setter.
Copyright 2019 nghttp3 contributors, MIT license in `patches/NGHTTP3-LICENSE`. -/

namespace Nghttp3.Version

open C99

/- The system header supplies the C spelling. The target ABI uses an unsigned 64-bit integer. -/
c_typedef unsigned long uint64_t;
c_typedef unsigned int uint32_t;
c_typedef unsigned short uint16_t;
c_typedef unsigned long size_t;
c_typedef long ptrdiff_t;
c_typedef long int64_t;
c_typedef int int32_t;
c_typedef unsigned char uint8_t;

c_header_begin versionABI "lib/includes/nghttp3/nghttp3.h"

c_include "stdlib.h"
c_include "stddef.h"
c_include "stdarg.h"
c_include "stdint.h"

c_typedef ptrdiff_t nghttp3_ssize;

c_typedef struct nghttp3_info {
  int age;
  int version_num;
  const char *version_str;
} nghttp3_info;

c_typedef void *(*nghttp3_malloc)(size_t size, void *user_data);
c_typedef void (*nghttp3_free)(void *ptr, void *user_data);
c_typedef void *(*nghttp3_calloc)(size_t nmemb, size_t size, void *user_data);
c_typedef void *(*nghttp3_realloc)(void *ptr, size_t size, void *user_data);

c_typedef struct nghttp3_mem {
  void *user_data;
  nghttp3_malloc malloc;
  nghttp3_free free;
  nghttp3_calloc calloc;
  nghttp3_realloc realloc;
} nghttp3_mem;

c_proto const nghttp3_mem *nghttp3_mem_default(void);

c_typedef struct nghttp3_vec {
  uint8_t *base;
  size_t len;
} nghttp3_vec;

c_proto uint64_t nghttp3_vec_len(const nghttp3_vec *vec, size_t cnt);

c_typedef struct nghttp3_buf {
  uint8_t *begin;
  uint8_t *end;
  uint8_t *pos;
  uint8_t *last;
} nghttp3_buf;

c_proto void nghttp3_buf_init(nghttp3_buf *buf);
c_proto void nghttp3_buf_free(nghttp3_buf *buf, const nghttp3_mem *mem);
c_proto size_t nghttp3_buf_left(const nghttp3_buf *buf);
c_proto size_t nghttp3_buf_len(const nghttp3_buf *buf);
c_proto void nghttp3_buf_reset(nghttp3_buf *buf);

c_typedef void (*nghttp3_debug_vprintf_callback)(const char *format, va_list args);

c_proto const nghttp3_info *nghttp3_version(int least_version);
c_proto void nghttp3_set_debug_vprintf_callback(nghttp3_debug_vprintf_callback callback);
c_proto const char *nghttp3_strerror(int liberr);
c_proto uint64_t nghttp3_err_infer_quic_app_error_code(int liberr);
c_proto int nghttp3_err_is_fatal(int liberr);

c_proto const uint8_t *nghttp3_get_uvarint(uint64_t *dest, const uint8_t *p);
c_proto size_t nghttp3_get_uvarintlen(const uint8_t *p);
c_proto const uint8_t *nghttp3_get_varint(int64_t *dest, const uint8_t *p);
c_proto uint8_t *nghttp3_put_uvarint(uint8_t *p, uint64_t n);
c_proto size_t nghttp3_put_uvarintlen(uint64_t n);

c_header_end versionABI

end Nghttp3.Version
