import C99.DSL
import Nghttp3.Contract

set_option maxRecDepth 2000000
set_option maxHeartbeats 0

namespace Nghttp3.Lib.Rcbuf

open C99

c_spec_lib C99.Spec
c_spec_pred rcbuf_incref_pre [tags, owned, m] := Nghttp3.Spec.RcbufIncrefPre
c_spec_pred rcbuf_incref_post [tags, m, m'] := Nghttp3.Spec.RcbufIncrefPost
c_spec_pred rcbuf_decref_pre [tags, owned, m] := Nghttp3.Spec.RcbufDecrefPre
c_spec_pred rcbuf_decref_post [tags, m, m'] := Nghttp3.Spec.RcbufDecrefPost
c_spec_pred rcbuf_is_static_pre [tags, m] := Nghttp3.Spec.RcbufIsStaticPre
c_spec_pred rcbuf_is_static_post [tags, m] := Nghttp3.Spec.RcbufIsStaticPost
c_spec_pred rcbuf_get_buf_pre [tags, m] := Nghttp3.Spec.RcbufGetBufPre
c_spec_pred rcbuf_del_pre [tags, owned, m] := Nghttp3.Spec.RcbufDelPre
c_spec_pred heap_free_post [m, m'] := Nghttp3.Spec.HeapFreePost

c_tu_begin rcbufTU "lib/nghttp3_rcbuf.c"


c_typedef unsigned long size_t;

c_typedef unsigned char __uint8_t;

c_typedef int __int32_t;

c_typedef __int32_t int32_t;

c_typedef __uint8_t uint8_t;

c_typedef void * (*nghttp3_malloc)(size_t, void *);

c_typedef void (*nghttp3_free)(void *, void *);

c_typedef void * (*nghttp3_calloc)(size_t, size_t, void *);

c_typedef void * (*nghttp3_realloc)(void *, size_t, void *);

c_struct nghttp3_mem {
  void * user_data;
  nghttp3_malloc malloc;
  nghttp3_free free;
  nghttp3_calloc calloc;
  nghttp3_realloc realloc;
};

c_typedef struct nghttp3_mem nghttp3_mem;

c_struct nghttp3_vec {
  uint8_t * base;
  size_t len;
};

c_typedef struct nghttp3_vec nghttp3_vec;

c_fwd struct nghttp3_rcbuf;

c_typedef struct nghttp3_rcbuf nghttp3_rcbuf;

c_proto void nghttp3_rcbuf_incref(nghttp3_rcbuf * rcbuf);

c_proto void nghttp3_rcbuf_decref(nghttp3_rcbuf * rcbuf);

c_proto nghttp3_vec nghttp3_rcbuf_get_buf(const nghttp3_rcbuf * rcbuf);

c_proto int nghttp3_rcbuf_is_static(const nghttp3_rcbuf * rcbuf);

c_struct nghttp3_rcbuf {
  const nghttp3_mem * mem;
  uint8_t * base;
  size_t len;
  int32_t ref;
};

c_proto int nghttp3_rcbuf_new(nghttp3_rcbuf * * rcbuf_ptr, size_t size, const nghttp3_mem * mem);

c_proto int nghttp3_rcbuf_new2(nghttp3_rcbuf * * rcbuf_ptr, const uint8_t * src, size_t srclen, const nghttp3_mem * mem);

c_proto void nghttp3_rcbuf_del(nghttp3_rcbuf * rcbuf);

c_pp "extern void __assert_fail(const char *, const char *, unsigned int, const char *) __attribute__((nothrow, noreturn));"
c_proto extern void __assert_fail(const char * __assertion, const char * __file, unsigned int __line, const char * __function);

c_proto void * nghttp3_mem_malloc(const nghttp3_mem * mem, size_t size);

c_proto void nghttp3_mem_free(const nghttp3_mem * mem, void * ptr);

c_proto uint8_t * nghttp3_cpymem(uint8_t * dest, const uint8_t * src, size_t n);

c_global extern const uint8_t nghttp3_downcase_tbl[];

c_fn static inline uint8_t nghttp3_downcase_byte(uint8_t c) {
  return nghttp3_downcase_tbl[c];
}

c_fn int nghttp3_rcbuf_new(nghttp3_rcbuf * * rcbuf_ptr, size_t size, const nghttp3_mem * mem) {
  uint8_t * p;
  p = nghttp3_mem_malloc(mem, (sizeof(nghttp3_rcbuf)) + size);
  if (p == ((void *)0)) {
    return -901;
  }
  *rcbuf_ptr = (void *)p;
  (*rcbuf_ptr)->mem = mem;
  (*rcbuf_ptr)->base = p + (sizeof(nghttp3_rcbuf));
  (*rcbuf_ptr)->len = size;
  (*rcbuf_ptr)->ref = 1;
  return 0;
}

c_fn int nghttp3_rcbuf_new2(nghttp3_rcbuf * * rcbuf_ptr, const uint8_t * src, size_t srclen, const nghttp3_mem * mem) {
  int rv;
  uint8_t * p;
  rv = nghttp3_rcbuf_new(rcbuf_ptr, srclen + 1, mem);
  if (rv != 0) {
    return rv;
  }
  (*rcbuf_ptr)->len = srclen;
  p = (*rcbuf_ptr)->base;
  if (srclen) {
    p = nghttp3_cpymem(p, src, srclen);
  }
  *p = '\x00';
  return 0;
}

c_fn void nghttp3_rcbuf_del(nghttp3_rcbuf * rcbuf)
  requires rcbuf_del_pre(rcbuf);
  modifies rcbuf;
  ensures heap_free_post(rcbuf);
{
  nghttp3_mem_free(rcbuf->mem, rcbuf);
}

c_fn void nghttp3_rcbuf_incref(nghttp3_rcbuf * rcbuf)
  requires rcbuf_incref_pre(rcbuf);
  modifies rcbuf;
  ensures rcbuf_incref_post(rcbuf);
{
  if (rcbuf->ref == -1) {
    return;
  }
  ++rcbuf->ref;
}

c_fn void nghttp3_rcbuf_decref(nghttp3_rcbuf * rcbuf)
  requires rcbuf_decref_pre(rcbuf);
  modifies rcbuf;
  ensures rcbuf_decref_post(rcbuf);
{
  if (rcbuf == ((void *)0) || rcbuf->ref == -1) {
    return;
  }
  if (rcbuf->ref > 0) { } else { __assert_fail("rcbuf->ref > 0", __FILE__, 94, __PRETTY_FUNCTION__); }
  if (.-rcbuf->ref == 0) {
    nghttp3_rcbuf_del(rcbuf);
  }
}

c_fn nghttp3_vec nghttp3_rcbuf_get_buf(const nghttp3_rcbuf * rcbuf)
  requires rcbuf_get_buf_pre(rcbuf);
  ensures true;
{
  nghttp3_vec res = { rcbuf->base, rcbuf->len };
  return res;
}

c_fn int nghttp3_rcbuf_is_static(const nghttp3_rcbuf * rcbuf)
  requires rcbuf_is_static_pre(rcbuf);
  ensures rcbuf_is_static_post(rcbuf, ret);
{
  return rcbuf->ref == -1;
}

c_tu_end rcbufTU

end Nghttp3.Lib.Rcbuf
