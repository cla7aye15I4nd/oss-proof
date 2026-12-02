import C99.DSL
import Nghttp2.Contract

set_option maxRecDepth 2000000
set_option maxHeartbeats 0

namespace Nghttp2.Lib.Queue

open C99

c_spec_lib C99.Spec
c_spec_pred field_init [tags, m] := Nghttp2.Spec.FieldInit

c_tu_begin queueTU "lib/nghttp2_queue.c"


c_typedef unsigned long size_t;

c_pp "extern void * malloc(size_t) __attribute__((nothrow, malloc));"
c_proto extern void * malloc(size_t __size);

c_pp "extern void free(void *) __attribute__((nothrow));"
c_proto extern void free(void * __ptr);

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

c_struct nghttp2_queue_cell {
  void * data;
  struct nghttp2_queue_cell * next;
};

c_typedef struct nghttp2_queue_cell nghttp2_queue_cell;

c_typedef struct {
  nghttp2_queue_cell * front;
  nghttp2_queue_cell * back;
} nghttp2_queue;

c_proto void nghttp2_queue_init(nghttp2_queue * queue);

c_proto void nghttp2_queue_free(nghttp2_queue * queue);

c_proto int nghttp2_queue_push(nghttp2_queue * queue, void * data);

c_proto void nghttp2_queue_pop(nghttp2_queue * queue);

c_proto void * nghttp2_queue_front(nghttp2_queue * queue);

c_proto void * nghttp2_queue_back(nghttp2_queue * queue);

c_proto int nghttp2_queue_empty(nghttp2_queue * queue);

c_pp "extern void __assert_fail(const char *, const char *, unsigned int, const char *) __attribute__((nothrow, noreturn));"
c_proto extern void __assert_fail(const char * __assertion, const char * __file, unsigned int __line, const char * __function);

c_fn void nghttp2_queue_init(nghttp2_queue * queue) {
  *queue = (nghttp2_queue){ 0, 0 };
}

c_fn void nghttp2_queue_free(nghttp2_queue * queue) {
  if (!queue) {
    return;
  } else {
    nghttp2_queue_cell * p = queue->front;
    while (p) {
      nghttp2_queue_cell * next = p->next;
      free(p);
      p = next;
    }
  }
}

c_fn int nghttp2_queue_push(nghttp2_queue * queue, void * data) {
  nghttp2_queue_cell * new_cell = (nghttp2_queue_cell *)malloc((sizeof(nghttp2_queue_cell)));
  if (!new_cell) {
    return NGHTTP2_ERR_NOMEM;
  }
  *new_cell = (nghttp2_queue_cell){ data, 0 };
  if (queue->back) {
    queue->back->next = new_cell;
    queue->back = new_cell;
  } else {
    queue->front = queue->back = new_cell;
  }
  return 0;
}

c_fn void nghttp2_queue_pop(nghttp2_queue * queue) {
  nghttp2_queue_cell * front = queue->front;
  ((void)(sizeof(((front) ? 1 : 0))), __c_stmt_expr({ if (front) { } else __assert_fail("front", __FILE__, 66, __PRETTY_FUNCTION__); }));
  queue->front = front->next;
  if (front == queue->back) {
    queue->back = ((void *)0);
  }
  free(front);
}

c_fn void * nghttp2_queue_front(nghttp2_queue * queue) {
  ((void)(sizeof(((queue->front) ? 1 : 0))), __c_stmt_expr({ if (queue->front) { } else __assert_fail("queue->front", __FILE__, 75, __PRETTY_FUNCTION__); }));
  return queue->front->data;
}

c_fn void * nghttp2_queue_back(nghttp2_queue * queue) {
  ((void)(sizeof(((queue->back) ? 1 : 0))), __c_stmt_expr({ if (queue->back) { } else __assert_fail("queue->back", __FILE__, 80, __PRETTY_FUNCTION__); }));
  return queue->back->data;
}

c_fn int nghttp2_queue_empty(nghttp2_queue * queue)
  requires field_init(queue, lean("nghttp2_queue"), lean("front"));
  modifies nothing;
  ensures ret == 0 || ret == 1;
{
  return queue->front == ((void *)0);
}

c_tu_end queueTU

end Nghttp2.Lib.Queue
