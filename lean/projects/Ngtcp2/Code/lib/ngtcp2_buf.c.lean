import C99.DSL
import Ngtcp2.Contract

set_option maxRecDepth 2000000
set_option maxHeartbeats 0

namespace Ngtcp2.Buf

open C99 Machine

c_spec_lib C99.Spec
c_spec_pred struct_valid [tags, m] := Ngtcp2.Spec.StructValid
c_spec_pred struct_valid_out [tags, m'] := Ngtcp2.Spec.StructValid
c_spec_pred struct_writable [tags, owned, m] := Ngtcp2.Spec.StructWritable
c_spec_pred struct_mut_valid [tags, owned, m] := Ngtcp2.Spec.StructMutValid
c_spec_pred buf_cap_valid [tags, m] := Ngtcp2.Spec.BufCapValid

c_tu_begin sourceTU "lib/ngtcp2_buf.c"


c_typedef unsigned long size_t;

c_typedef unsigned char __uint8_t;

c_typedef __uint8_t uint8_t;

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

c_struct ngtcp2_buf {
  uint8_t * begin;
  uint8_t * end;
  uint8_t * pos;
  uint8_t * last;
};

c_typedef struct ngtcp2_buf ngtcp2_buf;

c_proto void ngtcp2_buf_init(ngtcp2_buf * buf, uint8_t * begin, size_t len);

c_proto void ngtcp2_buf_reset(ngtcp2_buf * buf);

c_fn static inline size_t ngtcp2_buf_left(const ngtcp2_buf * buf) {
  return (size_t)(buf->end - buf->last);
}

c_proto size_t ngtcp2_buf_cap(const ngtcp2_buf * buf);

c_proto void ngtcp2_buf_trunc(ngtcp2_buf * buf, size_t len);

c_fwd struct ngtcp2_buf_chain;

c_typedef struct ngtcp2_buf_chain ngtcp2_buf_chain;

c_struct ngtcp2_buf_chain {
  ngtcp2_buf_chain * next;
  ngtcp2_buf buf;
};

c_proto int ngtcp2_buf_chain_new(ngtcp2_buf_chain * * pbufchain, size_t len, const ngtcp2_mem * mem);

c_proto void ngtcp2_buf_chain_del(ngtcp2_buf_chain * bufchain, const ngtcp2_mem * mem);

c_proto void * ngtcp2_mem_malloc(const ngtcp2_mem * mem, size_t size);

c_proto void ngtcp2_mem_free(const ngtcp2_mem * mem, void * ptr);

c_fn void ngtcp2_buf_init(ngtcp2_buf * buf, uint8_t * begin, size_t len) {
  *buf = (ngtcp2_buf){ begin, begin + len, begin, begin };
}

c_fn void ngtcp2_buf_reset(ngtcp2_buf * buf)
  requires struct_mut_valid(buf, lean("ngtcp2_buf"));
  modifies buf;
  ensures true;
{
  buf->pos = buf->last = buf->begin;
}

c_fn size_t ngtcp2_buf_cap(const ngtcp2_buf * buf)
  requires struct_valid(buf, lean("ngtcp2_buf")) && buf_cap_valid(buf);
  ensures true;
{
  return (size_t)(buf->end - buf->begin);
}

c_fn void ngtcp2_buf_trunc(ngtcp2_buf * buf, size_t len) {
  if ((size_t)((buf)->last - (buf)->pos) > len) {
    buf->last = buf->pos + len;
  }
}

c_fn int ngtcp2_buf_chain_new(ngtcp2_buf_chain * * pbufchain, size_t len, const ngtcp2_mem * mem) {
  *pbufchain = ngtcp2_mem_malloc(mem, (sizeof(ngtcp2_buf_chain)) + len);
  if (*pbufchain == ((void *)0)) {
    return -501;
  }
  (*pbufchain)->next = ((void *)0);
  ngtcp2_buf_init(&(*pbufchain)->buf, (uint8_t *)(*pbufchain) + (sizeof(ngtcp2_buf_chain)), len);
  return 0;
}

c_fn void ngtcp2_buf_chain_del(ngtcp2_buf_chain * bufchain, const ngtcp2_mem * mem) {
  ngtcp2_mem_free(mem, bufchain);
}

c_tu_end sourceTU

end Ngtcp2.Buf
