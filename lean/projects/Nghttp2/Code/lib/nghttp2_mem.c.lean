import C99.DSL
import Nghttp2.Contract

set_option maxRecDepth 2000000
set_option maxHeartbeats 0

namespace Nghttp2.Lib.Mem

open C99

c_spec_lib C99.Spec
c_spec_pred field_eq [tags, m'] := Nghttp2.Spec.FieldEq

c_tu_begin memTU "lib/nghttp2_mem.c"


c_typedef unsigned long size_t;

c_pp "extern void * malloc(size_t) __attribute__((nothrow, malloc));"
c_proto extern void * malloc(size_t __size);

c_pp "extern void * calloc(size_t, size_t) __attribute__((nothrow, malloc));"
c_proto extern void * calloc(size_t __nmemb, size_t __size);

c_pp "extern void * realloc(void *, size_t) __attribute__((nothrow));"
c_proto extern void * realloc(void * __ptr, size_t __size);

c_pp "extern void free(void *) __attribute__((nothrow));"
c_proto extern void free(void * __ptr);

c_typedef void * (*nghttp2_malloc)(size_t, void *);

c_typedef void (*nghttp2_free)(void *, void *);

c_typedef void * (*nghttp2_calloc)(size_t, size_t, void *);

c_typedef void * (*nghttp2_realloc)(void *, size_t, void *);

c_typedef struct {
  void * mem_user_data;
  nghttp2_malloc malloc;
  nghttp2_free free;
  nghttp2_calloc calloc;
  nghttp2_realloc realloc;
} nghttp2_mem;

c_proto nghttp2_mem * nghttp2_mem_default(void);

c_proto void * nghttp2_mem_malloc(nghttp2_mem * mem, size_t size);

c_proto void nghttp2_mem_free(nghttp2_mem * mem, void * ptr);

c_proto void nghttp2_mem_free2(nghttp2_free free_func, void * ptr, void * mem_user_data);

c_proto void * nghttp2_mem_calloc(nghttp2_mem * mem, size_t nmemb, size_t size);

c_proto void * nghttp2_mem_realloc(nghttp2_mem * mem, void * ptr, size_t size);

c_fn static void * default_malloc(size_t size, void * mem_user_data) {
  (void)mem_user_data;
  return malloc(size);
}

c_fn static void default_free(void * ptr, void * mem_user_data) {
  (void)mem_user_data;
  free(ptr);
}

c_fn static void * default_calloc(size_t nmemb, size_t size, void * mem_user_data) {
  (void)mem_user_data;
  return calloc(nmemb, size);
}

c_fn static void * default_realloc(void * ptr, size_t size, void * mem_user_data) {
  (void)mem_user_data;
  return realloc(ptr, size);
}

c_global static nghttp2_mem mem_default = { 0, default_malloc, default_free, default_calloc, default_realloc };

c_fn nghttp2_mem * nghttp2_mem_default(void)
  requires true;
  modifies nothing;
  ensures ret != NULL &&
          field_eq(ret, lean("nghttp2_mem"), lean("mem_user_data"), lean(Machine.Val.null)) &&
          field_eq(ret, lean("nghttp2_mem"), lean("malloc"), lean(Machine.Val.fnPtr "default_malloc")) &&
          field_eq(ret, lean("nghttp2_mem"), lean("free"), lean(Machine.Val.fnPtr "default_free")) &&
          field_eq(ret, lean("nghttp2_mem"), lean("calloc"), lean(Machine.Val.fnPtr "default_calloc")) &&
          field_eq(ret, lean("nghttp2_mem"), lean("realloc"), lean(Machine.Val.fnPtr "default_realloc"));
{
  return &mem_default;
}

c_fn void * nghttp2_mem_malloc(nghttp2_mem * mem, size_t size) {
  return mem->malloc(size, mem->mem_user_data);
}

c_fn void nghttp2_mem_free(nghttp2_mem * mem, void * ptr) {
  mem->free(ptr, mem->mem_user_data);
}

c_fn void nghttp2_mem_free2(nghttp2_free free_func, void * ptr, void * mem_user_data) {
  free_func(ptr, mem_user_data);
}

c_fn void * nghttp2_mem_calloc(nghttp2_mem * mem, size_t nmemb, size_t size) {
  return mem->calloc(nmemb, size, mem->mem_user_data);
}

c_fn void * nghttp2_mem_realloc(nghttp2_mem * mem, void * ptr, size_t size) {
  return mem->realloc(ptr, size, mem->mem_user_data);
}

c_tu_end memTU

end Nghttp2.Lib.Mem
