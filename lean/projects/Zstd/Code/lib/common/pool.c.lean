import C99.DSL

set_option maxRecDepth 2000000
set_option maxHeartbeats 0

namespace Zstd.Pool

open C99

c_tu_begin sourceTU "lib/common/pool.c"


c_typedef long ptrdiff_t;

c_typedef unsigned long size_t;

c_pp "extern void * malloc(size_t) __attribute__((nothrow, malloc));"
c_proto extern void * malloc(size_t __size);

c_pp "extern void * calloc(size_t, size_t) __attribute__((nothrow, malloc));"
c_proto extern void * calloc(size_t __nmemb, size_t __size);

c_pp "extern void free(void *) __attribute__((nothrow));"
c_proto extern void free(void * __ptr);

c_pp "__attribute__((unused))"
c_fn static inline int ZSTD_isPower2(size_t u) {
  return (u & (u - 1)) == 0;
}

c_pp "__attribute__((unused))"
c_fn static inline ptrdiff_t ZSTD_wrappedPtrDiff(const unsigned char * lhs, const unsigned char * rhs) {
  return lhs - rhs;
}

c_pp "__attribute__((unused))"
c_fn static inline const void * ZSTD_wrappedPtrAdd(const void * ptr, ptrdiff_t add) {
  return (const char *)ptr + add;
}

c_pp "__attribute__((unused))"
c_fn static inline const void * ZSTD_wrappedPtrSub(const void * ptr, ptrdiff_t sub) {
  return (const char *)ptr - sub;
}

c_pp "__attribute__((unused))"
c_fn static inline void * ZSTD_maybeNullPtrAdd(void * ptr, ptrdiff_t add) {
  return add > 0 ? (char *)ptr + add : ptr;
}

c_typedef void * (*ZSTD_allocFunction)(void *, size_t);

c_typedef void (*ZSTD_freeFunction)(void *, void *);

c_typedef struct {
  ZSTD_allocFunction customAlloc;
  ZSTD_freeFunction customFree;
  void * opaque;
} ZSTD_customMem;

c_pp "__attribute__((unused))"
c_global static const ZSTD_customMem ZSTD_defaultCMem = { 0, 0, 0 };

c_fwd struct POOL_ctx_s;

c_pp "__attribute__((unused))"
c_fn static inline void * ZSTD_customMalloc(size_t size, ZSTD_customMem customMem) {
  if (customMem.customAlloc)
    return customMem.customAlloc(customMem.opaque, size);
  return malloc(size);
}

c_pp "__attribute__((unused))"
c_fn static inline void * ZSTD_customCalloc(size_t size, ZSTD_customMem customMem) {
  if (customMem.customAlloc) {
    void *const ptr = customMem.customAlloc(customMem.opaque, size);
    if (ptr == 0) {
      return 0;
    }
    __builtin_memset((ptr), (0), (size));
    return ptr;
  }
  return calloc((1), (size));
}

c_pp "__attribute__((unused))"
c_fn static inline void ZSTD_customFree(void * ptr, ZSTD_customMem customMem) {
  if (ptr != 0) {
    if (customMem.customFree)
      customMem.customFree(customMem.opaque, ptr);
    else
      free((ptr));
  }
}

c_typedef struct POOL_ctx_s POOL_ctx;

c_proto POOL_ctx * POOL_create(size_t numThreads, size_t queueSize);

c_proto POOL_ctx * POOL_create_advanced(size_t numThreads, size_t queueSize, ZSTD_customMem customMem);

c_proto void POOL_free(POOL_ctx * ctx);

c_proto void POOL_joinJobs(POOL_ctx * ctx);

c_proto int POOL_resize(POOL_ctx * ctx, size_t numThreads);

c_proto size_t POOL_sizeof(const POOL_ctx * ctx);

c_typedef void (*POOL_function)(void *);

c_proto void POOL_add(POOL_ctx * ctx, POOL_function function, void * opaque);

c_proto int POOL_tryAdd(POOL_ctx * ctx, POOL_function function, void * opaque);

c_struct POOL_ctx_s {
  int dummy;
};

c_global static POOL_ctx g_poolCtx;

c_fn POOL_ctx * POOL_create(size_t numThreads, size_t queueSize) {
  return POOL_create_advanced(numThreads, queueSize, ZSTD_defaultCMem);
}

c_fn POOL_ctx * POOL_create_advanced(size_t numThreads, size_t queueSize, ZSTD_customMem customMem) {
  (void)numThreads;
  (void)queueSize;
  (void)customMem;
  return &g_poolCtx;
}

c_fn void POOL_free(POOL_ctx * ctx) {
  ((void)0);
  (void)ctx;
}

c_fn void POOL_joinJobs(POOL_ctx * ctx) {
  ((void)0);
  (void)ctx;
}

c_fn int POOL_resize(POOL_ctx * ctx, size_t numThreads) {
  (void)ctx;
  (void)numThreads;
  return 0;
}

c_fn void POOL_add(POOL_ctx * ctx, POOL_function function, void * opaque) {
  (void)ctx;
  function(opaque);
}

c_fn int POOL_tryAdd(POOL_ctx * ctx, POOL_function function, void * opaque) {
  (void)ctx;
  function(opaque);
  return 1;
}

c_fn size_t POOL_sizeof(const POOL_ctx * ctx) {
  if (ctx == 0)
    return 0;
  ((void)0);
  return (sizeof((*ctx)));
}

c_tu_end sourceTU

end Zstd.Pool
