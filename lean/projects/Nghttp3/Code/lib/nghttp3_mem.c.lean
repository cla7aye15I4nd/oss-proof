import Nghttp3.Code.lib.includes.nghttp3.«nghttp3.h»
import Nghttp3.Contract

/-! Default memory allocator and wrappers from nghttp3 upstream main.
Copyright 2019 nghttp3, 2017 ngtcp2, and 2014 nghttp2 contributors, MIT license. -/

namespace Nghttp3.Mem

open C99 Machine

c_spec_lib C99.Spec
c_spec_pred default_mem_info [tags, m'] := Nghttp3.Spec.DefaultMemInfo
c_spec_pred default_mem_pre [tags, m] := Nghttp3.Spec.DefaultMemInfo
c_spec_pred heap_free_pre [owned, m] := Nghttp3.Spec.HeapFreePre
c_spec_pred heap_free_post [m, m'] := Nghttp3.Spec.HeapFreePost

c_tu_begin memTU "lib/nghttp3_mem.c"
c_include_local "nghttp3_mem.h"
c_include "stdio.h"

c_fn static void *default_malloc(size_t size, void *user_data) {
  (void)user_data;
  return malloc(size);
}

c_fn static void default_free(void *ptr, void *user_data) {
  (void)user_data;
  free(ptr);
}

c_fn static void *default_calloc(size_t nmemb, size_t size, void *user_data) {
  (void)user_data;
  return calloc(nmemb, size);
}

c_fn static void *default_realloc(void *ptr, size_t size, void *user_data) {
  (void)user_data;
  return realloc(ptr, size);
}

c_global static nghttp3_mem mem_default = {
  ((void *)0), default_malloc, default_free, default_calloc, default_realloc
};

c_fn const nghttp3_mem *nghttp3_mem_default(void)
  requires true;
  ensures default_mem_info(ret);
{
  return &mem_default;
}

c_fn void *nghttp3_mem_malloc(const nghttp3_mem *mem, size_t size) {
  return mem->malloc(size, mem->user_data);
}

c_fn void nghttp3_mem_free(const nghttp3_mem *mem, void *ptr)
  requires default_mem_pre(mem) && heap_free_pre(ptr);
  modifies ptr;
  ensures heap_free_post(ptr);
{
  mem->free(ptr, mem->user_data);
}

c_fn void *nghttp3_mem_calloc(const nghttp3_mem *mem, size_t nmemb, size_t size) {
  return mem->calloc(nmemb, size, mem->user_data);
}

c_fn void *nghttp3_mem_realloc(const nghttp3_mem *mem, void *ptr, size_t size) {
  return mem->realloc(ptr, size, mem->user_data);
}

c_tu_end memTU

end Nghttp3.Mem
