import C99.DSL
import Nghttp3.Contract

set_option maxRecDepth 2000000
set_option maxHeartbeats 0

namespace Nghttp3.Lib.Callbacks

open C99

c_spec_lib C99.Spec

c_tu_begin callbacksTU "lib/nghttp3_callbacks.c"


c_typedef unsigned long size_t;

c_typedef unsigned char __uint8_t;

c_typedef int __int32_t;

c_typedef unsigned int __uint32_t;

c_typedef long __int64_t;

c_typedef unsigned long __uint64_t;

c_typedef __int32_t int32_t;

c_typedef __int64_t int64_t;

c_typedef __uint8_t uint8_t;

c_typedef __uint32_t uint32_t;

c_typedef __uint64_t uint64_t;

c_struct nghttp3_vec {
  uint8_t * base;
  size_t len;
};

c_typedef struct nghttp3_vec nghttp3_vec;

c_fwd struct nghttp3_rcbuf;

c_typedef struct nghttp3_rcbuf nghttp3_rcbuf;

c_enum nghttp3_qpack_indexing_strat { NGHTTP3_QPACK_INDEXING_STRAT_NONE, NGHTTP3_QPACK_INDEXING_STRAT_EAGER };

c_typedef enum nghttp3_qpack_indexing_strat nghttp3_qpack_indexing_strat;

c_fwd struct nghttp3_conn;

c_typedef struct nghttp3_conn nghttp3_conn;

c_struct nghttp3_settings {
  uint64_t max_field_section_size;
  size_t qpack_max_dtable_capacity;
  size_t qpack_encoder_max_dtable_capacity;
  size_t qpack_blocked_streams;
  uint8_t enable_connect_protocol;
  uint8_t h3_datagram;
  const nghttp3_vec * origin_list;
  uint64_t glitch_ratelim_burst;
  uint64_t glitch_ratelim_rate;
  nghttp3_qpack_indexing_strat qpack_indexing_strat;
};

c_typedef struct nghttp3_settings nghttp3_settings;

c_struct nghttp3_proto_settings {
  uint64_t max_field_section_size;
  size_t qpack_max_dtable_capacity;
  size_t qpack_blocked_streams;
  uint8_t enable_connect_protocol;
  uint8_t h3_datagram;
};

c_typedef struct nghttp3_proto_settings nghttp3_proto_settings;

c_typedef int (*nghttp3_acked_stream_data)(nghttp3_conn *, int64_t, uint64_t, void *, void *);

c_typedef int (*nghttp3_stream_close)(nghttp3_conn *, int64_t, uint64_t, void *, void *);

c_typedef int (*nghttp3_recv_data)(nghttp3_conn *, int64_t, const uint8_t *, size_t, void *, void *);

c_typedef int (*nghttp3_deferred_consume)(nghttp3_conn *, int64_t, size_t, void *, void *);

c_typedef int (*nghttp3_begin_headers)(nghttp3_conn *, int64_t, void *, void *);

c_typedef int (*nghttp3_recv_header)(nghttp3_conn *, int64_t, int32_t, nghttp3_rcbuf *, nghttp3_rcbuf *, uint8_t, void *, void *);

c_typedef int (*nghttp3_end_headers)(nghttp3_conn *, int64_t, int, void *, void *);

c_typedef int (*nghttp3_end_stream)(nghttp3_conn *, int64_t, void *, void *);

c_typedef int (*nghttp3_stop_sending)(nghttp3_conn *, int64_t, uint64_t, void *, void *);

c_typedef int (*nghttp3_reset_stream)(nghttp3_conn *, int64_t, uint64_t, void *, void *);

c_typedef int (*nghttp3_shutdown)(nghttp3_conn *, int64_t, void *);

c_typedef int (*nghttp3_recv_settings)(nghttp3_conn *, const nghttp3_settings *, void *);

c_typedef int (*nghttp3_recv_origin)(nghttp3_conn *, const uint8_t *, size_t, void *);

c_typedef int (*nghttp3_end_origin)(nghttp3_conn *, void *);

c_typedef void (*nghttp3_rand)(uint8_t *, size_t);

c_typedef int (*nghttp3_recv_settings2)(nghttp3_conn *, const nghttp3_proto_settings *, void *);

c_typedef int (*nghttp3_stream_close2)(nghttp3_conn *, uint32_t, int64_t, uint64_t, uint64_t, void *, void *);

c_struct nghttp3_callbacks {
  nghttp3_acked_stream_data acked_stream_data;
  nghttp3_stream_close stream_close;
  nghttp3_recv_data recv_data;
  nghttp3_deferred_consume deferred_consume;
  nghttp3_begin_headers begin_headers;
  nghttp3_recv_header recv_header;
  nghttp3_end_headers end_headers;
  nghttp3_begin_headers begin_trailers;
  nghttp3_recv_header recv_trailer;
  nghttp3_end_headers end_trailers;
  nghttp3_stop_sending stop_sending;
  nghttp3_end_stream end_stream;
  nghttp3_reset_stream reset_stream;
  nghttp3_shutdown shutdown;
  nghttp3_recv_settings recv_settings;
  nghttp3_recv_origin recv_origin;
  nghttp3_end_origin end_origin;
  nghttp3_rand rand;
  nghttp3_recv_settings2 recv_settings2;
  nghttp3_stream_close2 stream_close2;
};

c_typedef struct nghttp3_callbacks nghttp3_callbacks;

c_proto const nghttp3_callbacks * nghttp3_callbacks_convert_to_latest(nghttp3_callbacks * dest, int callbacks_version, const nghttp3_callbacks * src);

c_proto void nghttp3_callbacks_convert_to_old(int callbacks_version, nghttp3_callbacks * dest, const nghttp3_callbacks * src);

c_proto size_t nghttp3_callbackslen_version(int callbacks_version);

c_pp "extern void * memcpy(void *restrict, const void *restrict, size_t) __attribute__((nothrow, nonnull(1, 2)));"
c_proto extern void * memcpy(void * __dest, const void * __src, size_t __n);

c_pp "extern void * memset(void *, int, size_t) __attribute__((nothrow, nonnull(1)));"
c_proto extern void * memset(void * __s, int __c, size_t __n);

c_pp "extern void __assert_fail(const char *, const char *, unsigned int, const char *) __attribute__((nothrow, noreturn));"
c_proto extern void __assert_fail(const char * __assertion, const char * __file, unsigned int __line, const char * __function);

c_pp "void nghttp3_unreachable_fail(const char *, int, const char *) __attribute__((noreturn));"
c_proto void nghttp3_unreachable_fail(const char * file, int line, const char * func);

c_fn static void callbacks_copy(nghttp3_callbacks * dest, const nghttp3_callbacks * src, int callbacks_version) {
  if (callbacks_version != 4) { } else { __assert_fail("callbacks_version != NGHTTP3_CALLBACKS_VERSION", __FILE__, 35, __PRETTY_FUNCTION__); }
  memcpy(dest, src, nghttp3_callbackslen_version(callbacks_version));
}

c_fn const nghttp3_callbacks * nghttp3_callbacks_convert_to_latest(nghttp3_callbacks * dest, int callbacks_version, const nghttp3_callbacks * src)
  requires callbacks_version >= 1 && callbacks_version <= 4;
  requires lean(C99.Spec.Writable m dest 160) && disjoint_owned(dest);
  requires lean(∃ b off bs, src = Machine.Val.ptr b off ∧ m.readBytes b off (Nghttp3.Spec.callbacksLen callbacks_version.toInt) = some bs);
  requires lean(Nghttp3.Spec.SeparatedSlices dest 160 src (Nghttp3.Spec.callbacksLen callbacks_version.toInt));
  modifies dest;
  ensures (callbacks_version == 4 ==> ret == src) && (callbacks_version != 4 ==> ret == dest && lean(∀ b1 o1 b2 o2 bs, dest = Machine.Val.ptr b1 o1 → src = Machine.Val.ptr b2 o2 → m.readBytes b2 o2 (Nghttp3.Spec.callbacksLen callbacks_version.toInt) = some bs → m'.readBytes b1 o1 160 = some (bs ++ List.replicate (160 - Nghttp3.Spec.callbacksLen callbacks_version.toInt) (.byte 0))));
{
  if (callbacks_version == 4) {
    return src;
  }
  memset(dest, 0, (sizeof(*dest)));
  callbacks_copy(dest, src, callbacks_version);
  return dest;
}

c_fn void nghttp3_callbacks_convert_to_old(int callbacks_version, nghttp3_callbacks * dest, const nghttp3_callbacks * src)
  requires callbacks_version >= 1 && callbacks_version <= 3;
  requires lean(C99.Spec.Writable m dest (Nghttp3.Spec.callbacksLen callbacks_version.toInt)) && disjoint_owned(dest);
  requires lean(∃ b off bs, src = Machine.Val.ptr b off ∧ m.readBytes b off (Nghttp3.Spec.callbacksLen callbacks_version.toInt) = some bs);
  requires lean(Nghttp3.Spec.SeparatedSlices dest (Nghttp3.Spec.callbacksLen callbacks_version.toInt) src (Nghttp3.Spec.callbacksLen callbacks_version.toInt));
  modifies dest;
  ensures lean(∀ b1 o1 b2 o2 bs, dest = Machine.Val.ptr b1 o1 → src = Machine.Val.ptr b2 o2 → m.readBytes b2 o2 (Nghttp3.Spec.callbacksLen callbacks_version.toInt) = some bs → m'.readBytes b1 o1 (Nghttp3.Spec.callbacksLen callbacks_version.toInt) = some bs);
{
  if (callbacks_version != 4) { } else { __assert_fail("callbacks_version != NGHTTP3_CALLBACKS_VERSION", __FILE__, 58, __PRETTY_FUNCTION__); }
  callbacks_copy(dest, src, callbacks_version);
}

c_fn size_t nghttp3_callbackslen_version(int callbacks_version)
  requires callbacks_version >= 1 && callbacks_version <= 4;
  ensures ret == (callbacks_version == 1 ? 120 : callbacks_version == 2 ? 144 : callbacks_version == 3 ? 152 : 160);
{
  nghttp3_callbacks callbacks;
  switch (callbacks_version) {
  case 4:
    return (sizeof((callbacks)));
  case 3:
    return __builtin_offsetof(nghttp3_callbacks, recv_settings2) + (sizeof((callbacks.recv_settings2)));
  case 2:
    return __builtin_offsetof(nghttp3_callbacks, rand) + (sizeof((callbacks.rand)));
  case 1:
    return __builtin_offsetof(nghttp3_callbacks, recv_settings) + (sizeof((callbacks.recv_settings)));
  default:
    nghttp3_unreachable_fail("nghttp3_callbacks.c", 78, __func__);
  }
}

c_tu_end callbacksTU

end Nghttp3.Lib.Callbacks
