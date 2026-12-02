import C99.DSL

set_option maxRecDepth 2000000
set_option maxHeartbeats 0

namespace Nghttp3.Lib.Frame

open C99

c_tu_begin frameTU "lib/nghttp3_frame.c"


c_typedef unsigned long size_t;

c_typedef unsigned char __uint8_t;

c_typedef unsigned int __uint32_t;

c_typedef long __int64_t;

c_typedef unsigned long __uint64_t;

c_typedef __int64_t int64_t;

c_typedef __uint8_t uint8_t;

c_typedef __uint32_t uint32_t;

c_typedef __uint64_t uint64_t;

c_typedef void * (*nghttp3_malloc)(size_t, void *);

c_typedef void (*nghttp3_free)(void *, void *);

c_typedef void * (*nghttp3_calloc)(size_t, size_t, void *);

c_typedef void * (*nghttp3_realloc)(void *, size_t, void *);

c_struct nghttp3_mem {
  void * user_data;
  nghttp3_malloc malloc;
  nghttp3_free free;
  nghttp3_calloc calloc;
  nghttp3_realloc realloc;
};

c_typedef struct nghttp3_mem nghttp3_mem;

c_struct nghttp3_vec {
  uint8_t * base;
  size_t len;
};

c_typedef struct nghttp3_vec nghttp3_vec;

c_struct nghttp3_nv {
  const uint8_t * name;
  const uint8_t * value;
  size_t namelen;
  size_t valuelen;
  uint8_t flags;
};

c_typedef struct nghttp3_nv nghttp3_nv;

c_enum nghttp3_qpack_indexing_strat { NGHTTP3_QPACK_INDEXING_STRAT_NONE, NGHTTP3_QPACK_INDEXING_STRAT_EAGER };

c_typedef enum nghttp3_qpack_indexing_strat nghttp3_qpack_indexing_strat;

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

c_struct nghttp3_pri {
  uint32_t urgency;
  uint8_t inc;
} c_aligned(8);

c_typedef struct nghttp3_pri nghttp3_pri;

c_proto uint8_t * nghttp3_put_uvarint(uint8_t * p, uint64_t n);

c_proto size_t nghttp3_put_uvarintlen(uint64_t n);

c_proto void * nghttp3_mem_malloc(const nghttp3_mem * mem, size_t size);

c_proto void nghttp3_mem_free(const nghttp3_mem * mem, void * ptr);

c_struct nghttp3_frame_headers {
  uint64_t type;
  nghttp3_nv * nva;
  size_t nvlen;
};

c_typedef struct nghttp3_frame_headers nghttp3_frame_headers;

c_struct nghttp3_settings_entry {
  uint64_t id;
  uint64_t value;
};

c_typedef struct nghttp3_settings_entry nghttp3_settings_entry;

c_struct nghttp3_frame_settings {
  uint64_t type;
  size_t niv;
  nghttp3_settings_entry * iv;
  const nghttp3_settings * local_settings;
};

c_typedef struct nghttp3_frame_settings nghttp3_frame_settings;

c_struct nghttp3_frame_goaway {
  uint64_t type;
  int64_t id;
};

c_typedef struct nghttp3_frame_goaway nghttp3_frame_goaway;

c_struct nghttp3_frame_priority_update {
  uint64_t type;
  int64_t pri_elem_id;
  union {
    struct {
      uint8_t * data;
      size_t datalen;
    } ;
    nghttp3_pri pri;
  } ;
};

c_typedef struct nghttp3_frame_priority_update nghttp3_frame_priority_update;

c_struct nghttp3_frame_origin {
  uint64_t type;
  nghttp3_vec origin_list;
};

c_typedef struct nghttp3_frame_origin nghttp3_frame_origin;

c_proto uint8_t * nghttp3_frame_write_hd(uint8_t * dest, uint64_t type, uint64_t payloadlen);

c_proto size_t nghttp3_frame_write_hd_len(uint64_t type, uint64_t payloadlen);

c_proto uint8_t * nghttp3_frame_write_settings(uint8_t * dest, const nghttp3_frame_settings * fr, uint64_t payloadlen);

c_proto size_t nghttp3_frame_write_settings_len(uint64_t * pppayloadlen, const nghttp3_frame_settings * fr);

c_proto uint8_t * nghttp3_frame_write_goaway(uint8_t * dest, const nghttp3_frame_goaway * fr, uint64_t payloadlen);

c_proto size_t nghttp3_frame_write_goaway_len(uint64_t * ppayloadlen, const nghttp3_frame_goaway * fr);

c_proto uint8_t * nghttp3_frame_write_priority_update(uint8_t * dest, const nghttp3_frame_priority_update * fr, uint64_t payloadlen);

c_proto size_t nghttp3_frame_write_priority_update_len(uint64_t * ppayloadlen, const nghttp3_frame_priority_update * fr);

c_proto uint8_t * nghttp3_frame_write_origin(uint8_t * dest, const nghttp3_frame_origin * fr, uint64_t payloadlen);

c_proto size_t nghttp3_frame_write_origin_len(uint64_t * ppayloadlen, const nghttp3_frame_origin * fr);

c_proto int nghttp3_nva_copy(nghttp3_nv * * pnva, const nghttp3_nv * nva, size_t nvlen, const nghttp3_mem * mem);

c_proto void nghttp3_nva_del(nghttp3_nv * nva, const nghttp3_mem * mem);

c_proto void nghttp3_frame_headers_free(nghttp3_frame_headers * fr, const nghttp3_mem * mem);

c_proto void nghttp3_frame_priority_update_free(nghttp3_frame_priority_update * fr, const nghttp3_mem * mem);

c_pp "extern void * memcpy(void *restrict, const void *restrict, size_t) __attribute__((nothrow, nonnull(1, 2)));"
c_proto extern void * memcpy(void * __dest, const void * __src, size_t __n);

c_proto uint8_t * nghttp3_cpymem(uint8_t * dest, const uint8_t * src, size_t n);

c_proto void nghttp3_downcase(uint8_t * s, size_t len);

c_global extern const uint8_t nghttp3_downcase_tbl[];

c_fn static inline uint8_t nghttp3_downcase_byte(uint8_t c) {
  return nghttp3_downcase_tbl[c];
}

c_fn uint8_t * nghttp3_frame_write_hd(uint8_t * p, uint64_t type, uint64_t payloadlen) {
  p = nghttp3_put_uvarint(p, type);
  p = nghttp3_put_uvarint(p, payloadlen);
  return p;
}

c_fn size_t nghttp3_frame_write_hd_len(uint64_t type, uint64_t payloadlen) {
  return nghttp3_put_uvarintlen(type) + nghttp3_put_uvarintlen(payloadlen);
}

c_fn uint8_t * nghttp3_frame_write_settings(uint8_t * p, const nghttp3_frame_settings * fr, uint64_t payloadlen) {
  size_t i;
  p = nghttp3_frame_write_hd(p, fr->type, payloadlen);
  for (i = 0; i < fr->niv; ++i) {
    p = nghttp3_put_uvarint(p, fr->iv[i].id);
    p = nghttp3_put_uvarint(p, fr->iv[i].value);
  }
  return p;
}

c_fn size_t nghttp3_frame_write_settings_len(uint64_t * ppayloadlen, const nghttp3_frame_settings * fr) {
  size_t payloadlen = 0;
  size_t i;
  for (i = 0; i < fr->niv; ++i) {
    payloadlen += nghttp3_put_uvarintlen(fr->iv[i].id) + nghttp3_put_uvarintlen(fr->iv[i].value);
  }
  *ppayloadlen = payloadlen;
  return nghttp3_put_uvarintlen(4U) + nghttp3_put_uvarintlen(payloadlen) + payloadlen;
}

c_fn uint8_t * nghttp3_frame_write_goaway(uint8_t * p, const nghttp3_frame_goaway * fr, uint64_t payloadlen) {
  p = nghttp3_frame_write_hd(p, fr->type, payloadlen);
  p = nghttp3_put_uvarint(p, (uint64_t)fr->id);
  return p;
}

c_fn size_t nghttp3_frame_write_goaway_len(uint64_t * ppayloadlen, const nghttp3_frame_goaway * fr) {
  size_t payloadlen = nghttp3_put_uvarintlen((uint64_t)fr->id);
  *ppayloadlen = payloadlen;
  return nghttp3_put_uvarintlen(7U) + nghttp3_put_uvarintlen(payloadlen) + payloadlen;
}

c_fn uint8_t * nghttp3_frame_write_priority_update(uint8_t * p, const nghttp3_frame_priority_update * fr, uint64_t payloadlen) {
  p = nghttp3_frame_write_hd(p, fr->type, payloadlen);
  p = nghttp3_put_uvarint(p, (uint64_t)fr->pri_elem_id);
  if (fr->datalen) {
    p = nghttp3_cpymem(p, fr->data, fr->datalen);
  }
  return p;
}

c_fn size_t nghttp3_frame_write_priority_update_len(uint64_t * ppayloadlen, const nghttp3_frame_priority_update * fr) {
  size_t payloadlen = nghttp3_put_uvarintlen((uint64_t)fr->pri_elem_id) + fr->datalen;
  *ppayloadlen = payloadlen;
  return nghttp3_put_uvarintlen(fr->type) + nghttp3_put_uvarintlen(payloadlen) + payloadlen;
}

c_fn uint8_t * nghttp3_frame_write_origin(uint8_t * p, const nghttp3_frame_origin * fr, uint64_t payloadlen) {
  p = nghttp3_frame_write_hd(p, fr->type, payloadlen);
  if (fr->origin_list.len) {
    p = nghttp3_cpymem(p, fr->origin_list.base, fr->origin_list.len);
  }
  return p;
}

c_fn size_t nghttp3_frame_write_origin_len(uint64_t * ppayloadlen, const nghttp3_frame_origin * fr) {
  size_t payloadlen = fr->origin_list.len;
  *ppayloadlen = payloadlen;
  return nghttp3_put_uvarintlen(fr->type) + nghttp3_put_uvarintlen(payloadlen) + payloadlen;
}

c_fn int nghttp3_nva_copy(nghttp3_nv * * pnva, const nghttp3_nv * nva, size_t nvlen, const nghttp3_mem * mem) {
  size_t i;
  uint8_t * data;
  size_t buflen;
  nghttp3_nv * p;
  if (nvlen == 0) {
    *pnva = ((void *)0);
    return 0;
  }
  if ((sizeof(nghttp3_nv)) > (18446744073709551615UL) / nvlen) {
    return -101;
  }
  buflen = (sizeof(nghttp3_nv)) * nvlen;
  for (i = 0; i < nvlen; ++i) {
    if ((nva[i].flags & 2U) == 0) {
      if (nva[i].namelen == (18446744073709551615UL) || buflen > (18446744073709551615UL) - nva[i].namelen - 1) {
        return -101;
      }
      buflen += nva[i].namelen + 1;
    }
    if ((nva[i].flags & 4U) == 0) {
      if (nva[i].valuelen == (18446744073709551615UL) || buflen > (18446744073709551615UL) - nva[i].valuelen - 1) {
        return -101;
      }
      buflen += nva[i].valuelen + 1;
    }
  }
  *pnva = nghttp3_mem_malloc(mem, buflen);
  if (*pnva == ((void *)0)) {
    return -901;
  }
  p = *pnva;
  data = (uint8_t *)(*pnva) + (sizeof(nghttp3_nv)) * nvlen;
  for (i = 0; i < nvlen; ++i) {
    p->flags = nva[i].flags;
    p->namelen = nva[i].namelen;
    p->valuelen = nva[i].valuelen;
    if (nva[i].flags & 2U) {
      p->name = nva[i].name;
    } else {
      if (nva[i].namelen) {
        memcpy(data, nva[i].name, nva[i].namelen);
        nghttp3_downcase(data, nva[i].namelen);
      }
      p->name = data;
      data[p->namelen] = '\x00';
      data += nva[i].namelen + 1;
    }
    if (nva[i].flags & 4U) {
      p->value = nva[i].value;
    } else {
      if (nva[i].valuelen) {
        memcpy(data, nva[i].value, nva[i].valuelen);
      }
      p->value = data;
      data[p->valuelen] = '\x00';
      data += nva[i].valuelen + 1;
    }
    ++p;
  }
  return 0;
}

c_fn void nghttp3_nva_del(nghttp3_nv * nva, const nghttp3_mem * mem) {
  nghttp3_mem_free(mem, nva);
}

c_fn void nghttp3_frame_headers_free(nghttp3_frame_headers * fr, const nghttp3_mem * mem) {
  if (fr == ((void *)0)) {
    return;
  }
  nghttp3_nva_del(fr->nva, mem);
}

c_fn void nghttp3_frame_priority_update_free(nghttp3_frame_priority_update * fr, const nghttp3_mem * mem) {
  if (fr == ((void *)0)) {
    return;
  }
  nghttp3_mem_free(mem, fr->data);
}

c_tu_end frameTU

end Nghttp3.Lib.Frame
