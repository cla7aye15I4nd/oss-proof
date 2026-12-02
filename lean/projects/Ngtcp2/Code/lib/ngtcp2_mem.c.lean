import C99.DSL
import Ngtcp2.Contract

set_option maxRecDepth 2000000
set_option maxHeartbeats 0

namespace Ngtcp2.Mem

open C99 Machine

c_spec_lib C99.Spec
c_spec_pred default_mem_info [tags, m'] := Ngtcp2.Spec.DefaultMemInfo

c_tu_begin sourceTU "lib/ngtcp2_mem.c"


c_typedef unsigned long size_t;

c_pp "extern void * malloc(size_t) __attribute__((nothrow, malloc));"
c_proto extern void * malloc(size_t __size);

c_pp "extern void * calloc(size_t, size_t) __attribute__((nothrow, malloc));"
c_proto extern void * calloc(size_t __nmemb, size_t __size);

c_pp "extern void * realloc(void *, size_t) __attribute__((nothrow));"
c_proto extern void * realloc(void * __ptr, size_t __size);

c_pp "extern void free(void *) __attribute__((nothrow));"
c_proto extern void free(void * __ptr);

c_typedef void * (*ngtcp2_malloc)(size_t, void *);

c_typedef void (*ngtcp2_free)(void *, void *);

c_typedef void * (*ngtcp2_calloc)(size_t, size_t, void *);

c_typedef void * (*ngtcp2_realloc)(void *, size_t, void *);

c_struct ngtcp2_mem {
  void * user_data;
  ngtcp2_malloc malloc;
  ngtcp2_free free;
  ngtcp2_calloc calloc;
  ngtcp2_realloc realloc;
};

c_typedef struct ngtcp2_mem ngtcp2_mem;

c_proto const ngtcp2_mem * ngtcp2_mem_default(void);

c_proto void * ngtcp2_mem_malloc(const ngtcp2_mem * mem, size_t size);

c_proto void ngtcp2_mem_free(const ngtcp2_mem * mem, void * ptr);

c_proto void * ngtcp2_mem_calloc(const ngtcp2_mem * mem, size_t nmemb, size_t size);

c_proto void * ngtcp2_mem_realloc(const ngtcp2_mem * mem, void * ptr, size_t size);

c_fn static void * default_malloc(size_t size, void * user_data) {
  (void)user_data;
  return malloc(size);
}

c_fn static void default_free(void * ptr, void * user_data) {
  (void)user_data;
  free(ptr);
}

c_fn static void * default_calloc(size_t nmemb, size_t size, void * user_data) {
  (void)user_data;
  return calloc(nmemb, size);
}

c_fn static void * default_realloc(void * ptr, size_t size, void * user_data) {
  (void)user_data;
  return realloc(ptr, size);
}

c_global static const ngtcp2_mem mem_default = { 0, default_malloc, default_free, default_calloc, default_realloc };

c_fn const ngtcp2_mem * ngtcp2_mem_default(void)
  requires true;
  ensures default_mem_info(ret);
{
  return &mem_default;
}

c_fn void * ngtcp2_mem_malloc(const ngtcp2_mem * mem, size_t size) {
  return mem->malloc(size, mem->user_data);
}

c_fn void ngtcp2_mem_free(const ngtcp2_mem * mem, void * ptr) {
  mem->free(ptr, mem->user_data);
}

c_fn void * ngtcp2_mem_calloc(const ngtcp2_mem * mem, size_t nmemb, size_t size) {
  return mem->calloc(nmemb, size, mem->user_data);
}

c_fn void * ngtcp2_mem_realloc(const ngtcp2_mem * mem, void * ptr, size_t size) {
  return mem->realloc(ptr, size, mem->user_data);
}

c_tu_end sourceTU

end Ngtcp2.Mem
