import Nghttp3.Code.lib.includes.nghttp3.«nghttp3.h»
import Nghttp3.Contract

/-! Variable-size buffer operations from nghttp3 upstream main.
Copyright 2019 nghttp3 and 2017 ngtcp2 contributors, MIT license. -/

namespace Nghttp3.Buf

open C99 Machine

c_spec_lib C99.Spec
c_spec_pred buf_cell [tags, owned, m] := Nghttp3.Spec.BufCell
c_spec_pred buf_init_post [tags, owned, m'] := Nghttp3.Spec.BufInitPost
c_spec_pred buf_free_pre [tags, owned, m] := Nghttp3.Spec.BufFreePre
c_spec_pred buf_free_writes [tags, m] := Nghttp3.Spec.bufFreeWrites
c_spec_pred buf_free_post [tags, owned, m, m'] := Nghttp3.Spec.BufFreePost
c_spec_pred buf_left_pre [tags, m] := Nghttp3.Spec.BufLeftPre
c_spec_pred buf_left_post [tags, m] := Nghttp3.Spec.BufLeftPost
c_spec_pred buf_len_pre [tags, m] := Nghttp3.Spec.BufLenPre
c_spec_pred buf_len_post [tags, m] := Nghttp3.Spec.BufLenPost
c_spec_pred buf_span [tags, m] := Nghttp3.Spec.BufSpan
c_spec_pred buf_span_val [tags, m] := Nghttp3.Spec.BufSpanVal
c_spec_pred buf_reset_pre [tags, owned, m] := Nghttp3.Spec.BufResetPre
c_spec_pred buf_reset_post [tags, m, m'] := Nghttp3.Spec.BufResetPost

/- Internal types declared in `lib/nghttp3_buf.h`, registered here for typing without re-emitting. -/
c_typedef enum nghttp3_buf_type {
  NGHTTP3_BUF_TYPE_PRIVATE,
  NGHTTP3_BUF_TYPE_SHARED,
  NGHTTP3_BUF_TYPE_ALIEN,
  NGHTTP3_BUF_TYPE_ALIEN_NO_ACK
} nghttp3_buf_type;

c_typedef struct nghttp3_typed_buf {
  nghttp3_buf buf;
  nghttp3_buf_type type;
} nghttp3_typed_buf;

c_tu_begin bufTU "lib/nghttp3_buf.c"
c_include_local "nghttp3_buf.h"

c_global static const uint8_t inibuf;

c_fn void nghttp3_buf_init(nghttp3_buf *buf)
  requires buf_cell(buf);
  modifies buf;
  ensures buf_init_post(buf);
{
  buf->begin = (uint8_t *)&inibuf;
  buf->end = (uint8_t *)&inibuf;
  buf->pos = (uint8_t *)&inibuf;
  buf->last = (uint8_t *)&inibuf;
}

c_fn void nghttp3_buf_wrap_init(nghttp3_buf *buf, uint8_t *src, size_t len) {
  nghttp3_buf tmp = { src, src + len, src, src };
  *buf = tmp;
}

c_fn void nghttp3_buf_free(nghttp3_buf *buf, const nghttp3_mem *mem)
  requires buf_free_pre(buf, mem);
  modifies buf_free_writes(buf);
  ensures buf_free_post(buf);
{
  if (buf->begin == &inibuf) {
    return;
  }

  nghttp3_mem_free(mem, buf->begin);
}

c_fn size_t nghttp3_buf_left(const nghttp3_buf *buf)
  requires buf_left_pre(buf);
  ensures buf_left_post(buf, ret);
{
  return (size_t)(buf->end - buf->last);
}

c_fn size_t nghttp3_buf_len(const nghttp3_buf *buf)
  requires buf_len_pre(buf);
  ensures buf_len_post(buf, ret);
{
  return (size_t)(buf->last - buf->pos);
}

c_fn size_t nghttp3_buf_cap(const nghttp3_buf *buf)
  requires buf_span(buf, lean("end"), lean("begin"));
  ensures buf_span_val(buf, lean("end"), lean("begin"), ret);
{
  return (size_t)(buf->end - buf->begin);
}

c_fn size_t nghttp3_buf_offset(const nghttp3_buf *buf)
  requires buf_span(buf, lean("pos"), lean("begin"));
  ensures buf_span_val(buf, lean("pos"), lean("begin"), ret);
{
  return (size_t)(buf->pos - buf->begin);
}

c_fn void nghttp3_buf_reset(nghttp3_buf *buf)
  requires buf_reset_pre(buf);
  modifies buf;
  ensures buf_reset_post(buf);
{
  buf->pos = buf->last = buf->begin;
}

c_fn int nghttp3_buf_reserve(nghttp3_buf *buf, size_t size, const nghttp3_mem *mem) {
  uint8_t *p;
  nghttp3_ssize pos_offset;
  nghttp3_ssize last_offset;

  if ((size_t)(buf->end - buf->begin) >= size) {
    return 0;
  }

  pos_offset = buf->pos - buf->begin;
  last_offset = buf->last - buf->begin;

  p = nghttp3_mem_realloc(mem, buf->begin == &inibuf ? ((void *)0) : buf->begin, size);
  if (p == ((void *)0)) {
    return -901;
  }

  {
    nghttp3_buf tmp = { p, p + size, p + pos_offset, p + last_offset };
    *buf = tmp;
  }

  return 0;
}

c_fn void nghttp3_buf_swap(nghttp3_buf *a, nghttp3_buf *b) {
  nghttp3_buf c = *a;

  *a = *b;
  *b = c;
}

c_fn void nghttp3_typed_buf_init(nghttp3_typed_buf *tbuf, const nghttp3_buf *buf, nghttp3_buf_type type) {
  tbuf->buf = *buf;
  tbuf->type = type;
  tbuf->buf.begin = tbuf->buf.pos;
}

c_fn void nghttp3_typed_buf_shared_init(nghttp3_typed_buf *tbuf, const nghttp3_buf *chunk) {
  tbuf->buf = *chunk;
  tbuf->type = NGHTTP3_BUF_TYPE_SHARED;
  tbuf->buf.begin = tbuf->buf.pos = tbuf->buf.last;
}

c_tu_end bufTU

end Nghttp3.Buf
