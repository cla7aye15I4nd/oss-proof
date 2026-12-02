import C99.DSL
import Nghttp2.Contract

set_option maxRecDepth 2000000
set_option maxHeartbeats 0

namespace Nghttp2.Lib.OutboundItem

open C99

c_spec_lib C99.Spec
c_spec_pred struct_cell [tags, owned, m] := Nghttp2.Spec.StructCell
c_spec_pred field_init [tags, m] := Nghttp2.Spec.FieldInit
c_spec_pred field_init_post [tags, m'] := Nghttp2.Spec.FieldInit
c_spec_pred field_eq_pre [tags, m] := Nghttp2.Spec.FieldEq
c_spec_pred field_eq [tags, m'] := Nghttp2.Spec.FieldEq

c_tu_begin outboundItemTU "lib/nghttp2_outbound_item.c"


c_typedef unsigned long size_t;

c_typedef unsigned char __uint8_t;

c_typedef int __int32_t;

c_typedef unsigned int __uint32_t;

c_typedef unsigned long __uint64_t;

c_typedef long __ssize_t;

c_typedef __ssize_t ssize_t;

c_typedef __int32_t int32_t;

c_typedef __uint8_t uint8_t;

c_typedef __uint32_t uint32_t;

c_typedef __uint64_t uint64_t;

c_typedef long ptrdiff_t;

c_typedef ptrdiff_t nghttp2_ssize;

c_fwd struct nghttp2_session;

c_typedef struct nghttp2_session nghttp2_session;

c_typedef struct {
  uint8_t * name;
  uint8_t * value;
  size_t namelen;
  size_t valuelen;
  uint8_t flags;
} nghttp2_nv;

c_enum {
  NGHTTP2_DATA = 0,
  NGHTTP2_HEADERS = 1,
  NGHTTP2_PRIORITY = 2,
  NGHTTP2_RST_STREAM = 3,
  NGHTTP2_SETTINGS = 4,
  NGHTTP2_PUSH_PROMISE = 5,
  NGHTTP2_PING = 6,
  NGHTTP2_GOAWAY = 7,
  NGHTTP2_WINDOW_UPDATE = 8,
  NGHTTP2_CONTINUATION = 9,
  NGHTTP2_ALTSVC = 10,
  NGHTTP2_ORIGIN = 12,
  NGHTTP2_PRIORITY_UPDATE = 16
};

c_typedef struct {
  size_t length;
  int32_t stream_id;
  uint8_t type;
  uint8_t flags;
  uint8_t reserved;
} nghttp2_frame_hd;

c_typedef union {
  int fd;
  void * ptr;
} nghttp2_data_source;

c_typedef ssize_t (*nghttp2_data_source_read_callback)(nghttp2_session *, int32_t, uint8_t *, size_t, uint32_t *, nghttp2_data_source *, void *);

c_typedef nghttp2_ssize (*nghttp2_data_source_read_callback2)(nghttp2_session *, int32_t, uint8_t *, size_t, uint32_t *, nghttp2_data_source *, void *);

c_typedef struct {
  nghttp2_data_source source;
  nghttp2_data_source_read_callback read_callback;
} nghttp2_data_provider;

c_typedef struct {
  nghttp2_data_source source;
  nghttp2_data_source_read_callback2 read_callback;
} nghttp2_data_provider2;

c_typedef struct {
  nghttp2_frame_hd hd;
  size_t padlen;
} nghttp2_data;

c_typedef enum { NGHTTP2_HCAT_REQUEST = 0, NGHTTP2_HCAT_RESPONSE = 1, NGHTTP2_HCAT_PUSH_RESPONSE = 2, NGHTTP2_HCAT_HEADERS = 3 } nghttp2_headers_category;

c_typedef struct {
  int32_t stream_id;
  int32_t weight;
  uint8_t exclusive;
} nghttp2_priority_spec;

c_typedef struct {
  nghttp2_frame_hd hd;
  size_t padlen;
  nghttp2_priority_spec pri_spec;
  nghttp2_nv * nva;
  size_t nvlen;
  nghttp2_headers_category cat;
} nghttp2_headers;

c_typedef struct {
  nghttp2_frame_hd hd;
  nghttp2_priority_spec pri_spec;
} nghttp2_priority;

c_typedef struct {
  nghttp2_frame_hd hd;
  uint32_t error_code;
} nghttp2_rst_stream;

c_typedef struct {
  int32_t settings_id;
  uint32_t value;
} nghttp2_settings_entry;

c_typedef struct {
  nghttp2_frame_hd hd;
  size_t niv;
  nghttp2_settings_entry * iv;
} nghttp2_settings;

c_typedef struct {
  nghttp2_frame_hd hd;
  size_t padlen;
  nghttp2_nv * nva;
  size_t nvlen;
  int32_t promised_stream_id;
  uint8_t reserved;
} nghttp2_push_promise;

c_typedef struct {
  nghttp2_frame_hd hd;
  uint8_t opaque_data[8];
} nghttp2_ping;

c_typedef struct {
  nghttp2_frame_hd hd;
  int32_t last_stream_id;
  uint32_t error_code;
  uint8_t * opaque_data;
  size_t opaque_data_len;
  uint8_t reserved;
} nghttp2_goaway;

c_typedef struct {
  nghttp2_frame_hd hd;
  int32_t window_size_increment;
  uint8_t reserved;
} nghttp2_window_update;

c_typedef struct {
  nghttp2_frame_hd hd;
  void * payload;
} nghttp2_extension;

c_typedef union {
  nghttp2_frame_hd hd;
  nghttp2_data data;
  nghttp2_headers headers;
  nghttp2_priority priority;
  nghttp2_rst_stream rst_stream;
  nghttp2_settings settings;
  nghttp2_push_promise push_promise;
  nghttp2_ping ping;
  nghttp2_goaway goaway;
  nghttp2_window_update window_update;
  nghttp2_extension ext;
} nghttp2_frame;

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

c_typedef struct {
  uint8_t * origin;
  size_t origin_len;
  uint8_t * field_value;
  size_t field_value_len;
} nghttp2_ext_altsvc;

c_typedef struct {
  uint8_t * origin;
  size_t origin_len;
} nghttp2_origin_entry;

c_typedef struct {
  size_t nov;
  nghttp2_origin_entry * ov;
} nghttp2_ext_origin;

c_typedef struct {
  int32_t stream_id;
  uint8_t * field_value;
  size_t field_value_len;
} nghttp2_ext_priority_update;

c_fn static inline size_t nghttp2_huff_estimate_decode_length(size_t len) {
  return len * 8 / 5;
}

c_typedef union {
  nghttp2_ext_altsvc altsvc;
  nghttp2_ext_origin origin;
  nghttp2_ext_priority_update priority_update;
} nghttp2_ext_frame_payload;

c_proto void nghttp2_frame_headers_free(nghttp2_headers * frame, nghttp2_mem * mem);

c_proto void nghttp2_frame_priority_free(nghttp2_priority * frame);

c_proto void nghttp2_frame_rst_stream_free(nghttp2_rst_stream * frame);

c_proto void nghttp2_frame_push_promise_free(nghttp2_push_promise * frame, nghttp2_mem * mem);

c_proto void nghttp2_frame_settings_free(nghttp2_settings * frame, nghttp2_mem * mem);

c_proto void nghttp2_frame_ping_free(nghttp2_ping * frame);

c_proto void nghttp2_frame_goaway_free(nghttp2_goaway * frame, nghttp2_mem * mem);

c_proto void nghttp2_frame_window_update_free(nghttp2_window_update * frame);

c_proto void nghttp2_frame_extension_free(nghttp2_extension * frame);

c_proto void nghttp2_frame_altsvc_free(nghttp2_extension * frame, nghttp2_mem * mem);

c_proto void nghttp2_frame_origin_free(nghttp2_extension * frame, nghttp2_mem * mem);

c_proto void nghttp2_frame_priority_update_free(nghttp2_extension * frame, nghttp2_mem * mem);

c_proto void nghttp2_frame_data_free(nghttp2_data * frame);

c_struct nghttp2_data_provider_wrap {
  int version;
  union {
    nghttp2_data_provider v1;
    nghttp2_data_provider2 v2;
  } data_prd;
};

c_typedef struct nghttp2_data_provider_wrap nghttp2_data_provider_wrap;

c_proto nghttp2_data_provider_wrap * nghttp2_data_provider_wrap_v1(nghttp2_data_provider_wrap * dpw, const nghttp2_data_provider * data_prd);

c_proto nghttp2_data_provider_wrap * nghttp2_data_provider_wrap_v2(nghttp2_data_provider_wrap * dpw, const nghttp2_data_provider2 * data_prd);

c_proto int nghttp2_data_provider_wrap_contains_read_callback(const nghttp2_data_provider_wrap * dpw);

c_typedef struct {
  nghttp2_data_provider_wrap dpw;
  void * stream_user_data;
  uint32_t error_code;
  uint8_t canceled;
} nghttp2_headers_aux_data;

c_typedef struct {
  nghttp2_data_provider_wrap dpw;
  uint8_t flags;
  uint8_t eof;
  uint8_t no_copy;
} nghttp2_data_aux_data;

c_typedef struct {
  uint8_t flags;
} nghttp2_goaway_aux_data;

c_typedef struct {
  uint8_t continue_without_stream;
} nghttp2_rst_stream_aux_data;

c_typedef struct {
  uint8_t builtin;
} nghttp2_ext_aux_data;

c_typedef union {
  nghttp2_data_aux_data data;
  nghttp2_headers_aux_data headers;
  nghttp2_goaway_aux_data goaway;
  nghttp2_rst_stream_aux_data rst_stream;
  nghttp2_ext_aux_data ext;
} nghttp2_aux_data;

c_fwd struct nghttp2_outbound_item;

c_typedef struct nghttp2_outbound_item nghttp2_outbound_item;

c_struct nghttp2_outbound_item {
  nghttp2_frame frame;
  nghttp2_ext_frame_payload ext_frame_payload;
  nghttp2_aux_data aux_data;
  uint64_t cycle;
  nghttp2_outbound_item * qnext;
  uint8_t queued;
};

c_proto void nghttp2_outbound_item_init(nghttp2_outbound_item * item);

c_proto void nghttp2_outbound_item_free(nghttp2_outbound_item * item, nghttp2_mem * mem);

c_typedef struct {
  nghttp2_outbound_item * head;
  nghttp2_outbound_item * tail;
  size_t n;
} nghttp2_outbound_queue;

c_proto void nghttp2_outbound_queue_init(nghttp2_outbound_queue * q);

c_proto void nghttp2_outbound_queue_push(nghttp2_outbound_queue * q, nghttp2_outbound_item * item);

c_proto void nghttp2_outbound_queue_pop(nghttp2_outbound_queue * q);

c_proto void nghttp2_outbound_queue_remove(nghttp2_outbound_queue * q, nghttp2_outbound_item * prev, nghttp2_outbound_item * item);

c_pp "extern void __assert_fail(const char *, const char *, unsigned int, const char *) __attribute__((nothrow, noreturn));"
c_proto extern void __assert_fail(const char * __assertion, const char * __file, unsigned int __line, const char * __function);

c_pp "extern void * memset(void *, int, size_t) __attribute__((nothrow, nonnull(1)));"
c_proto extern void * memset(void * __s, int __c, size_t __n);

c_fn nghttp2_data_provider_wrap * nghttp2_data_provider_wrap_v1(nghttp2_data_provider_wrap * dpw, const nghttp2_data_provider * data_prd) {
  if (!data_prd) {
    return ((void *)0);
  }
  *dpw = (nghttp2_data_provider_wrap){ 1, { .v1 = *data_prd } };
  return dpw;
}

c_fn nghttp2_data_provider_wrap * nghttp2_data_provider_wrap_v2(nghttp2_data_provider_wrap * dpw, const nghttp2_data_provider2 * data_prd) {
  if (!data_prd) {
    return ((void *)0);
  }
  *dpw = (nghttp2_data_provider_wrap){ 2, { .v2 = *data_prd } };
  return dpw;
}

c_fn int nghttp2_data_provider_wrap_contains_read_callback(const nghttp2_data_provider_wrap * dpw)
  requires lean(∃ ver : BitVec 32,
             C99.Spec.readField? tags m dpw "nghttp2_data_provider_wrap" "version" = some (.int .i32 ver) ∧
             (ver.toInt = 1 → ∃ b off foff fty, dpw = .ptr b off ∧
               C99.fieldLayout? tags (.structTy "nghttp2_data_provider_wrap") "data_prd" = some (foff, fty) ∧
               (C99.Spec.readField? tags m (.ptr b (Int64.ofInt (off.toInt + foff))) "nghttp2_data_provider" "read_callback").isSome) ∧
             (ver.toInt = 2 → ∃ b off foff fty, dpw = .ptr b off ∧
               C99.fieldLayout? tags (.structTy "nghttp2_data_provider_wrap") "data_prd" = some (foff, fty) ∧
               (C99.Spec.readField? tags m (.ptr b (Int64.ofInt (off.toInt + foff))) "nghttp2_data_provider2" "read_callback").isSome));
  modifies nothing;
  ensures ret == 0 || ret == 1;
{
  switch (dpw->version) {
  case 1:
    return dpw->data_prd.v1.read_callback != ((void *)0);
  case 2:
    return dpw->data_prd.v2.read_callback != ((void *)0);
  default:
    return 0;
  }
}

c_fn void nghttp2_outbound_item_init(nghttp2_outbound_item * item)
  requires struct_cell(item, lean("nghttp2_outbound_item"));
  modifies item;
  ensures field_eq(item, lean("nghttp2_outbound_item"), lean("cycle"), lean(Machine.Val.int .u64 0)) &&
          field_eq(item, lean("nghttp2_outbound_item"), lean("qnext"), lean(Machine.Val.null)) &&
          field_eq(item, lean("nghttp2_outbound_item"), lean("queued"), lean(Machine.Val.int .u8 0));
{
  item->cycle = 0;
  item->qnext = ((void *)0);
  item->queued = 0;
  memset(&item->aux_data, 0, (sizeof(nghttp2_aux_data)));
}

c_fn void nghttp2_outbound_item_free(nghttp2_outbound_item * item, nghttp2_mem * mem) {
  nghttp2_frame * frame;
  if (item == ((void *)0)) {
    return;
  }
  frame = &item->frame;
  switch (frame->hd.type) {
  case NGHTTP2_DATA:
    nghttp2_frame_data_free(&frame->data);
  break;
  case NGHTTP2_HEADERS:
    nghttp2_frame_headers_free(&frame->headers, mem);
  break;
  case NGHTTP2_PRIORITY:
    nghttp2_frame_priority_free(&frame->priority);
  break;
  case NGHTTP2_RST_STREAM:
    nghttp2_frame_rst_stream_free(&frame->rst_stream);
  break;
  case NGHTTP2_SETTINGS:
    nghttp2_frame_settings_free(&frame->settings, mem);
  break;
  case NGHTTP2_PUSH_PROMISE:
    nghttp2_frame_push_promise_free(&frame->push_promise, mem);
  break;
  case NGHTTP2_PING:
    nghttp2_frame_ping_free(&frame->ping);
  break;
  case NGHTTP2_GOAWAY:
    nghttp2_frame_goaway_free(&frame->goaway, mem);
  break;
  case NGHTTP2_WINDOW_UPDATE:
    nghttp2_frame_window_update_free(&frame->window_update);
  break;
  default:
    {
      nghttp2_ext_aux_data * aux_data;
      aux_data = &item->aux_data.ext;
      if (aux_data->builtin == 0) {
        nghttp2_frame_extension_free(&frame->ext);
        break;
      }
      switch (frame->hd.type) {
      case NGHTTP2_ALTSVC:
        nghttp2_frame_altsvc_free(&frame->ext, mem);
      break;
      case NGHTTP2_ORIGIN:
        nghttp2_frame_origin_free(&frame->ext, mem);
      break;
      case NGHTTP2_PRIORITY_UPDATE:
        nghttp2_frame_priority_update_free(&frame->ext, mem);
      break;
      default:
        ((void)(sizeof(((0) ? 1 : 0))), __c_stmt_expr({ if (0) { } else __assert_fail("0", __FILE__, 138, __PRETTY_FUNCTION__); }));
      break;
      }
    }
  }
}

c_fn void nghttp2_outbound_queue_init(nghttp2_outbound_queue * q) {
  *q = (nghttp2_outbound_queue){ 0, 0, 0 };
}

c_fn void nghttp2_outbound_queue_push(nghttp2_outbound_queue * q, nghttp2_outbound_item * item)
  requires struct_cell(q, lean("nghttp2_outbound_queue")) &&
           field_init(q, lean("nghttp2_outbound_queue"), lean("n")) &&
           lean(∃ tail : Machine.Val,
             C99.Spec.readField? tags m q "nghttp2_outbound_queue" "tail" = some tail ∧
             (tail = .null ∨
              (Nghttp2.Spec.StructCell tags owned m tail "nghttp2_outbound_item" ∧
               ∀ b oq ot, q = .ptr b oq → tail = .ptr b ot →
                 ot.toInt + (C99.sizeofTy tags (.structTy "nghttp2_outbound_item") : Int) ≤ oq.toInt ∨
                 oq.toInt + (C99.sizeofTy tags (.structTy "nghttp2_outbound_queue") : Int) ≤ ot.toInt)));
  modifies lean(fun b => C99.Spec.writes [q] b ∨
    ∃ off, C99.Spec.readField? tags m q "nghttp2_outbound_queue" "tail" = some (.ptr b off));
  ensures field_eq(q, lean("nghttp2_outbound_queue"), lean("tail"), item) &&
          field_init_post(q, lean("nghttp2_outbound_queue"), lean("n"));
{
  if (q->tail) {
    q->tail = q->tail->qnext = item;
  } else {
    q->head = q->tail = item;
  }
  ++q->n;
}

c_fn void nghttp2_outbound_queue_pop(nghttp2_outbound_queue * q)
  requires field_eq_pre(q, lean("nghttp2_outbound_queue"), lean("head"), lean(Machine.Val.null)) ||
           (struct_cell(q, lean("nghttp2_outbound_queue")) &&
            field_init(q, lean("nghttp2_outbound_queue"), lean("n")) &&
            lean(∃ hd : Machine.Val,
              C99.Spec.readField? tags m q "nghttp2_outbound_queue" "head" = some hd ∧
              hd ≠ .null ∧
              Nghttp2.Spec.StructCell tags owned m hd "nghttp2_outbound_item" ∧
              Nghttp2.Spec.FieldInit tags m hd "nghttp2_outbound_item" "qnext" ∧
              ∀ b oq oh, q = .ptr b oq → hd = .ptr b oh →
                oh.toInt + (C99.sizeofTy tags (.structTy "nghttp2_outbound_item") : Int) ≤ oq.toInt ∨
                oq.toInt + (C99.sizeofTy tags (.structTy "nghttp2_outbound_queue") : Int) ≤ oh.toInt));
  modifies lean(fun b => C99.Spec.writes [q] b ∨
    ∃ off, C99.Spec.readField? tags m q "nghttp2_outbound_queue" "head" = some (.ptr b off));
  ensures field_init_post(q, lean("nghttp2_outbound_queue"), lean("head"));
{
  nghttp2_outbound_item * item;
  if (!q->head) {
    return;
  }
  item = q->head;
  q->head = q->head->qnext;
  item->qnext = ((void *)0);
  if (!q->head) {
    q->tail = ((void *)0);
  }
  .-q->n;
}

c_fn void nghttp2_outbound_queue_remove(nghttp2_outbound_queue * q, nghttp2_outbound_item * prev, nghttp2_outbound_item * item)
  requires struct_cell(q, lean("nghttp2_outbound_queue")) &&
           field_init(q, lean("nghttp2_outbound_queue"), lean("tail")) &&
           field_init(q, lean("nghttp2_outbound_queue"), lean("n")) &&
           struct_cell(item, lean("nghttp2_outbound_item")) &&
           field_init(item, lean("nghttp2_outbound_item"), lean("qnext")) &&
           lean((prev = .null ∨
                 (Nghttp2.Spec.StructCell tags owned m prev "nghttp2_outbound_item" ∧
                  (∀ b oq op, q = .ptr b oq → prev = .ptr b op →
                    op.toInt + (C99.sizeofTy tags (.structTy "nghttp2_outbound_item") : Int) ≤ oq.toInt ∨
                    oq.toInt + (C99.sizeofTy tags (.structTy "nghttp2_outbound_queue") : Int) ≤ op.toInt) ∧
                  (∀ b oi op, item = .ptr b oi → prev = .ptr b op →
                    op.toInt + (C99.sizeofTy tags (.structTy "nghttp2_outbound_item") : Int) ≤ oi.toInt ∨
                    oi.toInt + (C99.sizeofTy tags (.structTy "nghttp2_outbound_item") : Int) ≤ op.toInt))) ∧
                ∀ b oq oi, q = .ptr b oq → item = .ptr b oi →
                  oi.toInt + (C99.sizeofTy tags (.structTy "nghttp2_outbound_item") : Int) ≤ oq.toInt ∨
                  oq.toInt + (C99.sizeofTy tags (.structTy "nghttp2_outbound_queue") : Int) ≤ oi.toInt);
  modifies q, prev, item;
  ensures field_eq(item, lean("nghttp2_outbound_item"), lean("qnext"), lean(Machine.Val.null)) &&
          field_init_post(q, lean("nghttp2_outbound_queue"), lean("n"));
{
  if (prev) {
    prev->qnext = item->qnext;
  } else {
    q->head = item->qnext;
  }
  if (q->tail == item) {
    q->tail = prev;
  }
  item->qnext = ((void *)0);
  .-q->n;
}

c_tu_end outboundItemTU

end Nghttp2.Lib.OutboundItem
