import C99.DSL
import Nghttp2.Contract

set_option maxRecDepth 2000000
set_option maxHeartbeats 0

namespace Nghttp2.Lib.Pq

open C99

c_spec_lib C99.Spec
c_spec_pred field_init [tags, m] := Nghttp2.Spec.FieldInit
c_spec_pred field_eq_pre [tags, m] := Nghttp2.Spec.FieldEq
c_spec_pred field_eq [tags, m'] := Nghttp2.Spec.FieldEq

c_tu_begin pqTU "lib/nghttp2_pq.c"


c_typedef unsigned long size_t;

c_typedef signed char __int8_t;

c_typedef unsigned char __uint8_t;

c_typedef short __int16_t;

c_typedef unsigned short __uint16_t;

c_typedef int __int32_t;

c_typedef unsigned int __uint32_t;

c_typedef long __int64_t;

c_typedef unsigned long __uint64_t;

c_typedef __int8_t int8_t;

c_typedef __int16_t int16_t;

c_typedef __int32_t int32_t;

c_typedef __int64_t int64_t;

c_typedef __uint8_t uint8_t;

c_typedef __uint16_t uint16_t;

c_typedef __uint32_t uint32_t;

c_typedef __uint64_t uint64_t;

c_enum {
  NGHTTP2_ERR_INVALID_ARGUMENT = -501,
  NGHTTP2_ERR_BUFFER_ERROR = -502,
  NGHTTP2_ERR_UNSUPPORTED_VERSION = -503,
  NGHTTP2_ERR_WOULDBLOCK = -504,
  NGHTTP2_ERR_PROTO = -505,
  NGHTTP2_ERR_INVALID_FRAME = -506,
  NGHTTP2_ERR_EOF = -507,
  NGHTTP2_ERR_DEFERRED = -508,
  NGHTTP2_ERR_STREAM_ID_NOT_AVAILABLE = -509,
  NGHTTP2_ERR_STREAM_CLOSED = -510,
  NGHTTP2_ERR_STREAM_CLOSING = -511,
  NGHTTP2_ERR_STREAM_SHUT_WR = -512,
  NGHTTP2_ERR_INVALID_STREAM_ID = -513,
  NGHTTP2_ERR_INVALID_STREAM_STATE = -514,
  NGHTTP2_ERR_DEFERRED_DATA_EXIST = -515,
  NGHTTP2_ERR_START_STREAM_NOT_ALLOWED = -516,
  NGHTTP2_ERR_GOAWAY_ALREADY_SENT = -517,
  NGHTTP2_ERR_INVALID_HEADER_BLOCK = -518,
  NGHTTP2_ERR_INVALID_STATE = -519,
  NGHTTP2_ERR_TEMPORAL_CALLBACK_FAILURE = -521,
  NGHTTP2_ERR_FRAME_SIZE_ERROR = -522,
  NGHTTP2_ERR_HEADER_COMP = -523,
  NGHTTP2_ERR_FLOW_CONTROL = -524,
  NGHTTP2_ERR_INSUFF_BUFSIZE = -525,
  NGHTTP2_ERR_PAUSE = -526,
  NGHTTP2_ERR_TOO_MANY_INFLIGHT_SETTINGS = -527,
  NGHTTP2_ERR_PUSH_DISABLED = -528,
  NGHTTP2_ERR_DATA_EXIST = -529,
  NGHTTP2_ERR_SESSION_CLOSING = -530,
  NGHTTP2_ERR_HTTP_HEADER = -531,
  NGHTTP2_ERR_HTTP_MESSAGING = -532,
  NGHTTP2_ERR_REFUSED_STREAM = -533,
  NGHTTP2_ERR_INTERNAL = -534,
  NGHTTP2_ERR_CANCEL = -535,
  NGHTTP2_ERR_SETTINGS_EXPECTED = -536,
  NGHTTP2_ERR_TOO_MANY_SETTINGS = -537,
  NGHTTP2_ERR_FATAL = -900,
  NGHTTP2_ERR_NOMEM = -901,
  NGHTTP2_ERR_CALLBACK_FAILURE = -902,
  NGHTTP2_ERR_BAD_CLIENT_MAGIC = -903,
  NGHTTP2_ERR_FLOODED = -904,
  NGHTTP2_ERR_TOO_MANY_CONTINUATIONS = -905
};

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

c_typedef int (*nghttp2_less)(const void *, const void *);

c_proto void nghttp2_mem_free(nghttp2_mem * mem, void * ptr);

c_proto void * nghttp2_mem_realloc(nghttp2_mem * mem, void * ptr, size_t size);

c_typedef struct {
  size_t index;
} nghttp2_pq_entry;

c_typedef struct {
  nghttp2_pq_entry * * q;
  nghttp2_mem * mem;
  size_t length;
  size_t capacity;
  nghttp2_less less;
} nghttp2_pq;

c_proto void nghttp2_pq_init(nghttp2_pq * pq, nghttp2_less less, nghttp2_mem * mem);

c_proto void nghttp2_pq_free(nghttp2_pq * pq);

c_proto int nghttp2_pq_push(nghttp2_pq * pq, nghttp2_pq_entry * item);

c_proto nghttp2_pq_entry * nghttp2_pq_top(nghttp2_pq * pq);

c_proto void nghttp2_pq_pop(nghttp2_pq * pq);

c_proto int nghttp2_pq_empty(nghttp2_pq * pq);

c_proto size_t nghttp2_pq_size(nghttp2_pq * pq);

c_typedef int (*nghttp2_pq_item_cb)(nghttp2_pq_entry *, void *);

c_proto void nghttp2_pq_update(nghttp2_pq * pq, nghttp2_pq_item_cb fun, void * arg);

c_proto int nghttp2_pq_each(nghttp2_pq * pq, nghttp2_pq_item_cb fun, void * arg);

c_proto void nghttp2_pq_remove(nghttp2_pq * pq, nghttp2_pq_entry * item);

c_pp "extern void __assert_fail(const char *, const char *, unsigned int, const char *) __attribute__((nothrow, noreturn));"
c_proto extern void __assert_fail(const char * __assertion, const char * __file, unsigned int __line, const char * __function);

c_fn static inline int8_t nghttp2_max_int8(int8_t a, int8_t b) {
  return a < b ? b : a;
}

c_fn static inline int16_t nghttp2_max_int16(int16_t a, int16_t b) {
  return a < b ? b : a;
}

c_fn static inline int32_t nghttp2_max_int32(int32_t a, int32_t b) {
  return a < b ? b : a;
}

c_fn static inline int64_t nghttp2_max_int64(int64_t a, int64_t b) {
  return a < b ? b : a;
}

c_fn static inline uint8_t nghttp2_max_uint8(uint8_t a, uint8_t b) {
  return a < b ? b : a;
}

c_fn static inline uint16_t nghttp2_max_uint16(uint16_t a, uint16_t b) {
  return a < b ? b : a;
}

c_fn static inline uint32_t nghttp2_max_uint32(uint32_t a, uint32_t b) {
  return a < b ? b : a;
}

c_fn static inline uint64_t nghttp2_max_uint64(uint64_t a, uint64_t b) {
  return a < b ? b : a;
}

c_fn static inline size_t nghttp2_max_size(size_t a, size_t b) {
  return a < b ? b : a;
}

c_fn static inline int8_t nghttp2_min_int8(int8_t a, int8_t b) {
  return a < b ? a : b;
}

c_fn static inline int16_t nghttp2_min_int16(int16_t a, int16_t b) {
  return a < b ? a : b;
}

c_fn static inline int32_t nghttp2_min_int32(int32_t a, int32_t b) {
  return a < b ? a : b;
}

c_fn static inline int64_t nghttp2_min_int64(int64_t a, int64_t b) {
  return a < b ? a : b;
}

c_fn static inline uint8_t nghttp2_min_uint8(uint8_t a, uint8_t b) {
  return a < b ? a : b;
}

c_fn static inline uint16_t nghttp2_min_uint16(uint16_t a, uint16_t b) {
  return a < b ? a : b;
}

c_fn static inline uint32_t nghttp2_min_uint32(uint32_t a, uint32_t b) {
  return a < b ? a : b;
}

c_fn static inline uint64_t nghttp2_min_uint64(uint64_t a, uint64_t b) {
  return a < b ? a : b;
}

c_fn static inline size_t nghttp2_min_size(size_t a, size_t b) {
  return a < b ? a : b;
}

c_global extern const uint8_t nghttp2_downcase_tbl[];

c_fn static inline uint8_t nghttp2_downcase_byte(uint8_t c) {
  return nghttp2_downcase_tbl[c];
}

c_fn void nghttp2_pq_init(nghttp2_pq * pq, nghttp2_less less, nghttp2_mem * mem) {
  *pq = (nghttp2_pq){ 0, mem, 0, 0, less };
}

c_fn void nghttp2_pq_free(nghttp2_pq * pq) {
  nghttp2_mem_free(pq->mem, pq->q);
  pq->q = ((void *)0);
}

c_fn static void swap(nghttp2_pq * pq, size_t i, size_t j) {
  nghttp2_pq_entry * a = pq->q[i];
  nghttp2_pq_entry * b = pq->q[j];
  pq->q[i] = b;
  b->index = i;
  pq->q[j] = a;
  a->index = j;
}

c_fn static void bubble_up(nghttp2_pq * pq, size_t index) {
  size_t parent;
  while (index != 0) {
    parent = (index - 1) / 2;
    if (!pq->less(pq->q[index], pq->q[parent])) {
      return;
    }
    swap(pq, parent, index);
    index = parent;
  }
}

c_fn int nghttp2_pq_push(nghttp2_pq * pq, nghttp2_pq_entry * item) {
  if (pq->capacity <= pq->length) {
    void * nq;
    size_t ncapacity;
    ncapacity = nghttp2_max_size(4, (pq->capacity * 2));
    nq = nghttp2_mem_realloc(pq->mem, pq->q, ncapacity * (sizeof(nghttp2_pq_entry *)));
    if (nq == ((void *)0)) {
      return NGHTTP2_ERR_NOMEM;
    }
    pq->capacity = ncapacity;
    pq->q = nq;
  }
  pq->q[pq->length] = item;
  item->index = pq->length;
  ++pq->length;
  bubble_up(pq, pq->length - 1);
  return 0;
}

c_fn nghttp2_pq_entry * nghttp2_pq_top(nghttp2_pq * pq)
  requires field_eq_pre(pq, lean("nghttp2_pq"), lean("length"), lean(Machine.Val.int .u64 0)) ||
           (field_init(pq, lean("nghttp2_pq"), lean("length")) &&
            lean(∃ qb qoff v,
              C99.Spec.readField? tags m pq "nghttp2_pq" "q" = some (.ptr qb qoff) ∧
              C99.Sem.readVal tags m qb qoff (.ptr (.structTy "nghttp2_pq_entry")) = some v));
  modifies nothing;
  ensures lean((C99.Spec.readField? tags m pq "nghttp2_pq" "length" = some (.int .u64 0) → ret = .null) ∧
               (∀ len : BitVec 64, C99.Spec.readField? tags m pq "nghttp2_pq" "length" = some (.int .u64 len) →
                 len ≠ 0 → ∃ qb qoff,
                   C99.Spec.readField? tags m pq "nghttp2_pq" "q" = some (.ptr qb qoff) ∧
                   C99.Sem.readVal tags m qb qoff (.ptr (.structTy "nghttp2_pq_entry")) = some ret));
{
  if (pq->length == 0) {
    return ((void *)0);
  } else {
    return pq->q[0];
  }
}

c_fn static void bubble_down(nghttp2_pq * pq, size_t index) {
  size_t i;
  size_t j;
  size_t minindex;
  for (; ; ) {
    j = index * 2 + 1;
    minindex = index;
    for (i = 0; i < 2; ++i, ++j) {
      if (j >= pq->length) {
        break;
      }
      if (pq->less(pq->q[j], pq->q[minindex])) {
        minindex = j;
      }
    }
    if (minindex == index) {
      return;
    }
    swap(pq, index, minindex);
    index = minindex;
  }
}

c_fn void nghttp2_pq_pop(nghttp2_pq * pq) {
  if (pq->length > 0) {
    pq->q[0] = pq->q[pq->length - 1];
    pq->q[0]->index = 0;
    .-pq->length;
    bubble_down(pq, 0);
  }
}

c_fn void nghttp2_pq_remove(nghttp2_pq * pq, nghttp2_pq_entry * item) {
  ((void)(sizeof(((pq->q[item->index] == item) ? 1 : 0))), __c_stmt_expr({ if (pq->q[item->index] == item) { } else __assert_fail("pq->q[item->index] == item", __FILE__, 127, __PRETTY_FUNCTION__); }));
  if (item->index == 0) {
    nghttp2_pq_pop(pq);
    return;
  }
  if (item->index == pq->length - 1) {
    .-pq->length;
    return;
  }
  pq->q[item->index] = pq->q[pq->length - 1];
  pq->q[item->index]->index = item->index;
  .-pq->length;
  if (pq->less(item, pq->q[item->index])) {
    bubble_down(pq, item->index);
  } else {
    bubble_up(pq, item->index);
  }
}

c_fn int nghttp2_pq_empty(nghttp2_pq * pq)
  requires field_init(pq, lean("nghttp2_pq"), lean("length"));
  modifies nothing;
  ensures ret == 0 || ret == 1;
{
  return pq->length == 0;
}

c_fn size_t nghttp2_pq_size(nghttp2_pq * pq)
  requires field_init(pq, lean("nghttp2_pq"), lean("length"));
  modifies nothing;
  ensures field_eq(pq, lean("nghttp2_pq"), lean("length"), lean(Machine.Val.int .u64 ret.toBitVec));
{
  return pq->length;
}

c_fn void nghttp2_pq_update(nghttp2_pq * pq, nghttp2_pq_item_cb fun, void * arg) {
  size_t i;
  int rv = 0;
  if (pq->length == 0) {
    return;
  }
  for (i = 0; i < pq->length; ++i) {
    rv |= (*fun)(pq->q[i], arg);
  }
  if (rv) {
    for (i = pq->length; i > 0; .-i) {
      bubble_down(pq, i - 1);
    }
  }
}

c_fn int nghttp2_pq_each(nghttp2_pq * pq, nghttp2_pq_item_cb fun, void * arg) {
  size_t i;
  if (pq->length == 0) {
    return 0;
  }
  for (i = 0; i < pq->length; ++i) {
    if ((*fun)(pq->q[i], arg)) {
      return 1;
    }
  }
  return 0;
}

c_tu_end pqTU

end Nghttp2.Lib.Pq
