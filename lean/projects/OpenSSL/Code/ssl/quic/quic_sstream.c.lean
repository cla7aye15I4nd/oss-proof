import C99.DSL

set_option maxRecDepth 2000000
set_option maxHeartbeats 0

namespace OpenSSL.SslQuic.QuicSstream

open C99

c_tu_begin sourceTU "ssl/quic/quic_sstream.c"


c_typedef unsigned long __uint64_t;

c_typedef __uint64_t uint64_t;

c_typedef unsigned long size_t;

c_pp "void * CRYPTO_malloc(size_t, const char *, int) __attribute__((malloc));"
c_proto void * CRYPTO_malloc(size_t num, const char * file, int line);

c_pp "void * CRYPTO_zalloc(size_t, const char *, int) __attribute__((malloc));"
c_proto void * CRYPTO_zalloc(size_t num, const char * file, int line);

c_proto void CRYPTO_free(void * ptr, const char * file, int line);

c_proto void CRYPTO_clear_free(void * ptr, size_t num, const char * file, int line);

c_proto void OPENSSL_cleanse(void * ptr, size_t len);

c_pp "extern void * memcpy(void *restrict, const void *restrict, size_t) __attribute__((nothrow, nonnull(1, 2)));"
c_proto extern void * memcpy(void * __dest, const void * __src, size_t __n);

c_fwd struct quic_sstream_st;

c_typedef struct quic_sstream_st QUIC_SSTREAM;

c_struct ossl_quic_frame_stream_st {
  uint64_t stream_id;
  uint64_t offset;
  uint64_t len;
  const unsigned char * data;
  unsigned int has_explicit_len : 1;
  unsigned int is_fin : 1;
};

c_typedef struct ossl_quic_frame_stream_st OSSL_QUIC_FRAME_STREAM;

c_struct ossl_qtx_iovec_st {
  const unsigned char * buf;
  size_t buf_len;
};

c_typedef struct ossl_qtx_iovec_st OSSL_QTX_IOVEC;

c_proto int ossl_quic_sstream_get_stream_frame(QUIC_SSTREAM * qss, size_t skip, OSSL_QUIC_FRAME_STREAM * hdr, OSSL_QTX_IOVEC * iov, size_t * num_iov);

c_proto uint64_t ossl_quic_sstream_get_cur_size(QUIC_SSTREAM * qss);

c_struct uint_range_st {
  uint64_t start;
  uint64_t end;
};

c_typedef struct uint_range_st UINT_RANGE;

c_fwd struct uint_set_item_st;

c_typedef struct uint_set_item_st UINT_SET_ITEM;

c_struct uint_set_item_st {
  struct {
    UINT_SET_ITEM * next;
    UINT_SET_ITEM * prev;
  } ossl_list_uint_set;
  UINT_RANGE range;
};

c_fwd struct ossl_list_st_uint_set;

c_typedef struct ossl_list_st_uint_set OSSL_LIST_uint_set;

c_struct ossl_list_st_uint_set {
  UINT_SET_ITEM * alpha;
  UINT_SET_ITEM * omega;
  size_t num_elems;
};

c_pp "__attribute__((unused))"
c_fn static inline size_t ossl_list_uint_set_num(const OSSL_LIST_uint_set * list) {
  return list->num_elems;
}

c_pp "__attribute__((unused))"
c_fn static inline UINT_SET_ITEM * ossl_list_uint_set_head(const OSSL_LIST_uint_set * list) {
  ((void)(0));
  return list->alpha;
}

c_pp "__attribute__((unused))"
c_fn static inline UINT_SET_ITEM * ossl_list_uint_set_next(const UINT_SET_ITEM * elem) {
  ((void)(0));
  return elem->ossl_list_uint_set.next;
}

c_typedef OSSL_LIST_uint_set UINT_SET;

c_proto void ossl_uint_set_init(UINT_SET * s);

c_proto void ossl_uint_set_destroy(UINT_SET * s);

c_proto int ossl_uint_set_insert(UINT_SET * s, const UINT_RANGE * range);

c_proto int ossl_uint_set_remove(UINT_SET * s, const UINT_RANGE * range);

c_struct ring_buf {
  void * start;
  size_t alloc;
  uint64_t head_offset;
  uint64_t ctail_offset;
};

c_fn static inline int ring_buf_init(struct ring_buf * r) {
  r->start = ((void *)0);
  r->alloc = 0;
  r->head_offset = r->ctail_offset = 0;
  return 1;
}

c_fn static inline void ring_buf_destroy(struct ring_buf * r, int cleanse) {
  if (cleanse)
    CRYPTO_clear_free(r->start, r->alloc, "include/internal/ring_buf.h", 63);
  else
    CRYPTO_free(r->start, "include/internal/ring_buf.h", 65);
  r->start = ((void *)0);
  r->alloc = 0;
}

c_fn static inline size_t ring_buf_used(struct ring_buf * r) {
  return (size_t)(r->head_offset - r->ctail_offset);
}

c_fn static inline size_t ring_buf_avail(struct ring_buf * r) {
  return r->alloc - ring_buf_used(r);
}

c_fn static inline size_t ring_buf_push(struct ring_buf * r, const unsigned char * buf, size_t buf_len) {
  size_t pushed = 0;
  size_t avail;
  size_t idx;
  size_t l;
  unsigned char * start = r->start;
  for (; ; ) {
    avail = ring_buf_avail(r);
    if (buf_len > avail)
      buf_len = avail;
    if (buf_len > (((uint64_t)1) << 62) - r->head_offset)
      buf_len = (size_t)((((uint64_t)1) << 62) - r->head_offset);
    if (buf_len == 0)
      break;
    idx = r->head_offset % r->alloc;
    l = r->alloc - idx;
    if (buf_len < l)
      l = buf_len;
    memcpy(start + idx, buf, l);
    r->head_offset += l;
    buf += l;
    buf_len -= l;
    pushed += l;
  }
  return pushed;
}

c_fn static inline int ring_buf_get_buf_at(const struct ring_buf * r, uint64_t logical_offset, const unsigned char * * buf, size_t * buf_len) {
  const unsigned char * start = r->start;
  size_t idx;
  size_t l;
  if (logical_offset > r->head_offset || logical_offset < r->ctail_offset)
    return 0;
  if (r->alloc == 0) {
    *buf = ((void *)0);
    *buf_len = 0;
    return 1;
  }
  idx = logical_offset % r->alloc;
  l = (size_t)(r->head_offset - logical_offset);
  if (l > r->alloc - idx)
    l = r->alloc - idx;
  *buf = start + idx;
  *buf_len = l;
  return 1;
}

c_fn static inline void ring_buf_cpop_range(struct ring_buf * r, uint64_t start, uint64_t end, int cleanse) {
  ((void)(0));
  if (start > r->ctail_offset || end >= (((uint64_t)1) << 62))
    return;
  if (cleanse && r->alloc > 0 && end > r->ctail_offset) {
    size_t idx = r->ctail_offset % r->alloc;
    uint64_t cleanse_end = end + 1;
    size_t l;
    if (cleanse_end > r->head_offset)
      cleanse_end = r->head_offset;
    l = (size_t)(cleanse_end - r->ctail_offset);
    if (l > r->alloc - idx) {
      OPENSSL_cleanse((unsigned char *)r->start + idx, r->alloc - idx);
      l -= r->alloc - idx;
      idx = 0;
    }
    if (l > 0)
      OPENSSL_cleanse((unsigned char *)r->start + idx, l);
  }
  r->ctail_offset = end + 1;
  if (r->head_offset < r->ctail_offset)
    r->head_offset = r->ctail_offset;
}

c_fn static inline int ring_buf_resize(struct ring_buf * r, size_t num_bytes, int cleanse) {
  struct ring_buf rnew = { 0 };
  const unsigned char * src = ((void *)0);
  size_t src_len = 0;
  size_t copied = 0;
  if (num_bytes == r->alloc)
    return 1;
  if (num_bytes < ring_buf_used(r))
    return 0;
  rnew.start = CRYPTO_malloc(num_bytes, "include/internal/ring_buf.h", 249);
  if (rnew.start == ((void *)0))
    return 0;
  rnew.alloc = num_bytes;
  rnew.head_offset = r->head_offset - ring_buf_used(r);
  rnew.ctail_offset = rnew.head_offset;
  for (; ; ) {
    if (!ring_buf_get_buf_at(r, r->ctail_offset + copied, &src, &src_len)) {
      CRYPTO_free(rnew.start, "include/internal/ring_buf.h", 259);
      return 0;
    }
    if (src_len == 0)
      break;
    if (ring_buf_push(&rnew, src, src_len) != src_len) {
      CRYPTO_free(rnew.start, "include/internal/ring_buf.h", 267);
      return 0;
    }
    copied += src_len;
  }
  ((void)(0));
  rnew.ctail_offset = r->ctail_offset;
  ring_buf_destroy(r, cleanse);
  memcpy(r, &rnew, (sizeof((*r))));
  return 1;
}

c_struct quic_sstream_st {
  struct ring_buf ring_buf;
  UINT_SET new_set;
  UINT_SET acked_set;
  unsigned int have_final_size : 1;
  unsigned int sent_final_size : 1;
  unsigned int acked_final_size : 1;
  unsigned int cleanse : 1;
};

c_proto static void qss_cull(QUIC_SSTREAM * qss);

c_fn QUIC_SSTREAM * ossl_quic_sstream_new(size_t init_buf_size) {
  QUIC_SSTREAM * qss;
  qss = CRYPTO_zalloc((sizeof(QUIC_SSTREAM)), "ssl/quic/quic_sstream.c", 64);
  if (qss == ((void *)0))
    return ((void *)0);
  ring_buf_init(&qss->ring_buf);
  if (!ring_buf_resize(&qss->ring_buf, init_buf_size, 0)) {
    ring_buf_destroy(&qss->ring_buf, 0);
    CRYPTO_free(qss, "ssl/quic/quic_sstream.c", 71);
    return ((void *)0);
  }
  ossl_uint_set_init(&qss->new_set);
  ossl_uint_set_init(&qss->acked_set);
  return qss;
}

c_fn void ossl_quic_sstream_free(QUIC_SSTREAM * qss) {
  if (qss == ((void *)0))
    return;
  ossl_uint_set_destroy(&qss->new_set);
  ossl_uint_set_destroy(&qss->acked_set);
  ring_buf_destroy(&qss->ring_buf, qss->cleanse);
  CRYPTO_free(qss, "ssl/quic/quic_sstream.c", 88);
}

c_fn int ossl_quic_sstream_get_stream_frame(QUIC_SSTREAM * qss, size_t skip, OSSL_QUIC_FRAME_STREAM * hdr, OSSL_QTX_IOVEC * iov, size_t * num_iov) {
  size_t num_iov_ = 0;
  size_t src_len = 0;
  size_t total_len = 0;
  size_t i;
  uint64_t max_len;
  const unsigned char * src = ((void *)0);
  UINT_SET_ITEM * range = ossl_list_uint_set_head(&qss->new_set);
  if (*num_iov < 2)
    return 0;
  for (i = 0; i < skip && range != ((void *)0); ++i)
    range = ossl_list_uint_set_next(range);
  if (range == ((void *)0)) {
    if (i < skip)
      return 0;
    if (!qss->have_final_size || qss->sent_final_size)
      return 0;
    hdr->offset = qss->ring_buf.head_offset;
    hdr->len = 0;
    hdr->is_fin = 1;
    *num_iov = 0;
    return 1;
  }
  max_len = range->range.end - range->range.start + 1;
  for (i = 0; ; ++i) {
    if (total_len >= max_len)
      break;
    if (!ring_buf_get_buf_at(&qss->ring_buf, range->range.start + total_len, &src, &src_len))
      return 0;
    if (src_len == 0)
      break;
    ((void)(0));
    if (src_len > max_len - total_len)
      src_len = (size_t)(max_len - total_len);
    iov[num_iov_].buf = src;
    iov[num_iov_].buf_len = src_len;
    total_len += src_len;
    ++num_iov_;
  }
  hdr->offset = range->range.start;
  hdr->len = total_len;
  hdr->is_fin = qss->have_final_size && hdr->offset + hdr->len == qss->ring_buf.head_offset;
  *num_iov = num_iov_;
  return 1;
}

c_fn int ossl_quic_sstream_has_pending(QUIC_SSTREAM * qss) {
  OSSL_QUIC_FRAME_STREAM shdr;
  OSSL_QTX_IOVEC iov[2];
  size_t num_iov = ((sizeof((iov))) / (sizeof(((iov)[0]))));
  return ossl_quic_sstream_get_stream_frame(qss, 0, &shdr, iov, &num_iov);
}

c_fn uint64_t ossl_quic_sstream_get_cur_size(QUIC_SSTREAM * qss) {
  return qss->ring_buf.head_offset;
}

c_fn int ossl_quic_sstream_mark_transmitted(QUIC_SSTREAM * qss, uint64_t start, uint64_t end) {
  UINT_RANGE r;
  r.start = start;
  r.end = end;
  if (!ossl_uint_set_remove(&qss->new_set, &r))
    return 0;
  return 1;
}

c_fn int ossl_quic_sstream_mark_transmitted_fin(QUIC_SSTREAM * qss, uint64_t final_size) {
  if (!qss->have_final_size || final_size != qss->ring_buf.head_offset)
    return 0;
  qss->sent_final_size = 1;
  return 1;
}

c_fn int ossl_quic_sstream_mark_lost(QUIC_SSTREAM * qss, uint64_t start, uint64_t end) {
  UINT_RANGE r;
  r.start = start;
  r.end = end;
  if (!ossl_uint_set_insert(&qss->new_set, &r))
    return 0;
  return 1;
}

c_fn int ossl_quic_sstream_mark_lost_fin(QUIC_SSTREAM * qss) {
  if (qss->acked_final_size)
    return 0;
  qss->sent_final_size = 0;
  return 1;
}

c_fn int ossl_quic_sstream_mark_acked(QUIC_SSTREAM * qss, uint64_t start, uint64_t end) {
  UINT_RANGE r;
  r.start = start;
  r.end = end;
  if (!ossl_uint_set_insert(&qss->acked_set, &r))
    return 0;
  qss_cull(qss);
  return 1;
}

c_fn int ossl_quic_sstream_mark_acked_fin(QUIC_SSTREAM * qss) {
  if (!qss->have_final_size)
    return 0;
  qss->acked_final_size = 1;
  return 1;
}

c_fn void ossl_quic_sstream_fin(QUIC_SSTREAM * qss) {
  if (qss->have_final_size)
    return;
  qss->have_final_size = 1;
}

c_fn int ossl_quic_sstream_get_final_size(QUIC_SSTREAM * qss, uint64_t * final_size) {
  if (!qss->have_final_size)
    return 0;
  if (final_size != ((void *)0))
    *final_size = qss->ring_buf.head_offset;
  return 1;
}

c_fn int ossl_quic_sstream_append(QUIC_SSTREAM * qss, const unsigned char * buf, size_t buf_len, size_t * consumed) {
  size_t l;
  size_t consumed_ = 0;
  UINT_RANGE r;
  struct ring_buf old_ring_buf = qss->ring_buf;
  if (qss->have_final_size) {
    *consumed = 0;
    return 0;
  }
  while (buf_len > 0) {
    l = ring_buf_push(&qss->ring_buf, buf, buf_len);
    if (l == 0)
      break;
    buf += l;
    buf_len -= l;
    consumed_ += l;
  }
  if (consumed_ > 0) {
    r.start = old_ring_buf.head_offset;
    r.end = r.start + consumed_ - 1;
    ((void)(0));
    if (!ossl_uint_set_insert(&qss->new_set, &r)) {
      qss->ring_buf = old_ring_buf;
      *consumed = 0;
      return 0;
    }
  }
  *consumed = consumed_;
  return 1;
}

c_fn static void qss_cull(QUIC_SSTREAM * qss) {
  UINT_SET_ITEM * h = ossl_list_uint_set_head(&qss->acked_set);
  if (h != ((void *)0))
    ring_buf_cpop_range(&qss->ring_buf, h->range.start, h->range.end, qss->cleanse);
}

c_fn int ossl_quic_sstream_set_buffer_size(QUIC_SSTREAM * qss, size_t num_bytes) {
  return ring_buf_resize(&qss->ring_buf, num_bytes, qss->cleanse);
}

c_fn size_t ossl_quic_sstream_get_buffer_size(QUIC_SSTREAM * qss) {
  return qss->ring_buf.alloc;
}

c_fn size_t ossl_quic_sstream_get_buffer_used(QUIC_SSTREAM * qss) {
  return ring_buf_used(&qss->ring_buf);
}

c_fn size_t ossl_quic_sstream_get_buffer_avail(QUIC_SSTREAM * qss) {
  return ring_buf_avail(&qss->ring_buf);
}

c_fn int ossl_quic_sstream_is_totally_acked(QUIC_SSTREAM * qss) {
  UINT_RANGE r;
  uint64_t cur_size;
  if (qss->have_final_size && !qss->acked_final_size)
    return 0;
  if (ossl_quic_sstream_get_cur_size(qss) == 0)
    return 1;
  if (ossl_list_uint_set_num(&qss->acked_set) != 1)
    return 0;
  r = ossl_list_uint_set_head(&qss->acked_set)->range;
  cur_size = qss->ring_buf.head_offset;
  ((void)(0));
  return r.start == 0 && r.end + 1 == cur_size;
}

c_fn void ossl_quic_sstream_adjust_iov(size_t len, OSSL_QTX_IOVEC * iov, size_t num_iov) {
  size_t running = 0;
  size_t i;
  size_t iovlen;
  for (i = 0, running = 0; i < num_iov; ++i) {
    iovlen = iov[i].buf_len;
    if (running >= len)
      iov[i].buf_len = 0;
    else
      if (running + iovlen > len)
        iov[i].buf_len = len - running;
    running += iovlen;
  }
}

c_fn void ossl_quic_sstream_set_cleanse(QUIC_SSTREAM * qss, int cleanse) {
  qss->cleanse = cleanse;
}

c_tu_end sourceTU

end OpenSSL.SslQuic.QuicSstream
