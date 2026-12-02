import C99.DSL

set_option maxRecDepth 2000000
set_option maxHeartbeats 0

namespace OpenSSL.SslQuic.QuicStrmReas

open C99

c_tu_begin sourceTU "ssl/quic/quic_strm_reas.c"


c_typedef unsigned long size_t;

c_typedef unsigned char __uint8_t;

c_typedef unsigned short __uint16_t;

c_typedef unsigned int __uint32_t;

c_typedef unsigned long __uint64_t;

c_typedef __uint8_t uint8_t;

c_typedef __uint16_t uint16_t;

c_typedef __uint32_t uint32_t;

c_typedef __uint64_t uint64_t;

c_typedef unsigned long uintptr_t;

c_fwd struct err_state_st;

c_typedef struct err_state_st ERR_STATE;

c_pp "void * CRYPTO_malloc(size_t, const char *, int) __attribute__((malloc));"
c_proto void * CRYPTO_malloc(size_t num, const char * file, int line);

c_pp "void * CRYPTO_zalloc(size_t, const char *, int) __attribute__((malloc));"
c_proto void * CRYPTO_zalloc(size_t num, const char * file, int line);

c_proto void CRYPTO_free(void * ptr, const char * file, int line);

c_proto void * CRYPTO_realloc(void * addr, size_t num, const char * file, int line);

c_proto void OPENSSL_cleanse(void * ptr, size_t len);

c_pp "extern void * memcpy(void *restrict, const void *restrict, size_t) __attribute__((nothrow, nonnull(1, 2)));"
c_proto extern void * memcpy(void * __dest, const void * __src, size_t __n);

c_pp "extern void * memmove(void *, const void *, size_t) __attribute__((nothrow, nonnull(1, 2)));"
c_proto extern void * memmove(void * __dest, const void * __src, size_t __n);

c_pp "extern void * memset(void *, int, size_t) __attribute__((nothrow, nonnull(1)));"
c_proto extern void * memset(void * __s, int __c, size_t __n);

c_struct uint_range_st {
  uint64_t start;
  uint64_t end;
};

c_typedef struct uint_range_st UINT_RANGE;

c_typedef struct {
  uint64_t t;
} OSSL_TIME;

c_fwd union bio_addr_st;

c_typedef union bio_addr_st BIO_ADDR;

c_typedef uint64_t QUIC_PN;

c_struct quic_conn_id_st {
  unsigned char id_len;
  unsigned char id[20];
};

c_typedef struct quic_conn_id_st QUIC_CONN_ID;

c_fwd struct quic_channel_st;

c_typedef struct quic_channel_st QUIC_CHANNEL;

c_fwd struct ossl_qrx_st;

c_typedef struct ossl_qrx_st OSSL_QRX;

c_fwd struct ossl_qrx_pkt_st;

c_typedef struct ossl_qrx_pkt_st OSSL_QRX_PKT;

c_fwd struct quic_rstream_qparm_st;

c_typedef struct quic_rstream_qparm_st QUIC_RSTREAM_QPARM;

c_struct quic_pkt_hdr_st {
  unsigned int type : 8;
  unsigned int spin_bit : 1;
  unsigned int key_phase : 1;
  unsigned int pn_len : 4;
  unsigned int partial : 1;
  unsigned int fixed : 1;
  unsigned int unused : 4;
  unsigned int reserved : 2;
  uint32_t version;
  QUIC_CONN_ID dst_conn_id;
  QUIC_CONN_ID src_conn_id;
  unsigned char pn[4];
  const unsigned char * token;
  size_t token_len;
  size_t len;
  const unsigned char * data;
};

c_typedef struct quic_pkt_hdr_st QUIC_PKT_HDR;

c_typedef unsigned short sa_family_t;

c_pp "struct __attribute__((may_alias)) sockaddr;"
c_struct sockaddr {
  sa_family_t sa_family;
  char sa_data[14];
};

c_typedef uint32_t in_addr_t;

c_struct in_addr {
  in_addr_t s_addr;
};

c_typedef uint16_t in_port_t;

c_struct in6_addr {
  union {
    uint8_t __u6_addr8[16];
    uint16_t __u6_addr16[8];
    uint32_t __u6_addr32[4];
  } __in6_u;
};

c_pp "struct __attribute__((may_alias)) sockaddr_in;"
c_struct sockaddr_in {
  sa_family_t sin_family;
  in_port_t sin_port;
  struct in_addr sin_addr;
  unsigned char sin_zero[8];
};

c_pp "struct __attribute__((may_alias)) sockaddr_in6;"
c_struct sockaddr_in6 {
  sa_family_t sin6_family;
  in_port_t sin6_port;
  uint32_t sin6_flowinfo;
  struct in6_addr sin6_addr;
  uint32_t sin6_scope_id;
};

c_pp "struct __attribute__((may_alias)) sockaddr_un;"
c_struct sockaddr_un {
  sa_family_t sun_family;
  char sun_path[108];
};

c_union bio_addr_st {
  struct sockaddr sa;
  struct sockaddr_in6 s_in6;
  struct sockaddr_in s_in;
  struct sockaddr_un s_un;
};

c_struct ossl_qrx_pkt_st {
  QUIC_PKT_HDR * hdr;
  const BIO_ADDR * peer;
  const BIO_ADDR * local;
  size_t datagram_len;
  QUIC_PN pn;
  OSSL_TIME time;
  OSSL_QRX * qrx;
  uint64_t key_epoch;
  uint64_t datagram_id;
};

c_proto void ossl_qrx_pkt_release(OSSL_QRX_PKT * pkt);

c_proto void ossl_qrx_pkt_up_ref(OSSL_QRX_PKT * pkt);

c_struct ossl_rbt_type {
  int (*t_compare)(const void *, const void *);
  uintptr_t t_offset;
};

c_fwd struct ossl_rbt_entry;

c_struct ossl_rbt_tree {
  struct ossl_rbt_entry * rb_root;
};

c_struct ossl_rbt_entry {
  struct ossl_rbt_entry * rb_parent;
  struct ossl_rbt_entry * rb_left;
  struct ossl_rbt_entry * rb_right;
  unsigned int rb_color;
};

c_fn static inline void ossl_rbt_init(struct ossl_rbt_tree * rb) {
  rb->rb_root = ((void *)0);
}

c_fn static inline int ossl_rbt_empty(struct ossl_rbt_tree * rb) {
  return rb->rb_root == ((void *)0);
}

c_proto void * ossl_rbt_insert(const struct ossl_rbt_type * arg0, struct ossl_rbt_tree * arg1, void * arg2);

c_proto void * ossl_rbt_remove(const struct ossl_rbt_type * arg0, struct ossl_rbt_tree * arg1, void * arg2);

c_proto void * ossl_rbt_find(const struct ossl_rbt_type * arg0, struct ossl_rbt_tree * arg1, const void * arg2);

c_proto void * ossl_rbt_nfind(const struct ossl_rbt_type * arg0, struct ossl_rbt_tree * arg1, const void * arg2);

c_proto void * ossl_rbt_root(const struct ossl_rbt_type * arg0, struct ossl_rbt_tree * arg1);

c_proto void * ossl_rbt_min(const struct ossl_rbt_type * arg0, struct ossl_rbt_tree * arg1);

c_proto void * ossl_rbt_max(const struct ossl_rbt_type * arg0, struct ossl_rbt_tree * arg1);

c_proto void * ossl_rbt_next(const struct ossl_rbt_type * arg0, void * arg1);

c_proto void * ossl_rbt_prev(const struct ossl_rbt_type * arg0, void * arg1);

c_proto void * ossl_rbt_left(const struct ossl_rbt_type * arg0, void * arg1);

c_proto void * ossl_rbt_right(const struct ossl_rbt_type * arg0, void * arg1);

c_proto void * ossl_rbt_parent(const struct ossl_rbt_type * arg0, void * arg1);

c_proto void ossl_rbt_set_left(const struct ossl_rbt_type * arg0, void * arg1, void * arg2);

c_proto void ossl_rbt_set_right(const struct ossl_rbt_type * arg0, void * arg1, void * arg2);

c_proto void ossl_rbt_set_parent(const struct ossl_rbt_type * arg0, void * arg1, void * arg2);

c_proto void ossl_rbt_init_rbe(const struct ossl_rbt_type * arg0, void * arg1);

c_fwd struct srange;

c_struct srange {
  struct ossl_rbt_tree rbh_root;
};

c_struct sframe_set_t {
  struct srange ranges;
  unsigned int fin;
  uint64_t fin_off;
  size_t stream_ranges;
  size_t stream_chunks;
  uint64_t offset;
  UINT_RANGE locked_range;
  unsigned int range_locked;
  int cleanse;
  int move_buffers;
  QUIC_RSTREAM_QPARM * rsqp;
};

c_typedef struct sframe_set_t SFRAME_SET;

c_proto void ossl_quic_channel_raise_protocol_error_loc(QUIC_CHANNEL * ch, uint64_t error_code, uint64_t frame_type, const char * reason, ERR_STATE * err_state, const char * src_file, int src_line, const char * src_func);

c_enum { ST_TYPE_DIRECT, ST_TYPE_PKT, ST_TYPE_HEAP };

c_struct stream_chunk_t {
  struct {
    struct stream_chunk_t * next;
    struct stream_chunk_t * prev;
  } ossl_list_sc;
  UINT_RANGE sc_range;
  int sc_st;
  union {
    const unsigned char * u_data;
    unsigned char * u_data_w;
  } sc_data_u;
  union {
    OSSL_QRX_PKT * u_sc_pkt;
    unsigned char * u_sc_buf;
    unsigned char u_sc_dstorage[16];
  } sc_storage_u;
};

c_struct quic_rstream_qparm_st {
  size_t rsqp_pkt_overhead_treshold;
  size_t rsqp_pkt_overhead_sz;
  size_t rsqp_range_limit;
  QUIC_CHANNEL * rsqp_ch;
};

c_fwd struct ossl_list_st_sc;

c_typedef struct ossl_list_st_sc OSSL_LIST_sc;

c_struct ossl_list_st_sc {
  struct stream_chunk_t * alpha;
  struct stream_chunk_t * omega;
  size_t num_elems;
};

c_pp "__attribute__((unused))"
c_fn static inline void ossl_list_sc_init(OSSL_LIST_sc * list) {
  memset(list, 0, (sizeof((*list))));
}

c_pp "__attribute__((unused))"
c_fn static inline void ossl_list_sc_init_elem(struct stream_chunk_t * elem) {
  memset(&elem->ossl_list_sc, 0, (sizeof((elem->ossl_list_sc))));
}

c_pp "__attribute__((unused))"
c_fn static inline int ossl_list_sc_is_empty(const OSSL_LIST_sc * list) {
  return list->num_elems == 0;
}

c_pp "__attribute__((unused))"
c_fn static inline size_t ossl_list_sc_num(const OSSL_LIST_sc * list) {
  return list->num_elems;
}

c_pp "__attribute__((unused))"
c_fn static inline struct stream_chunk_t * ossl_list_sc_head(const OSSL_LIST_sc * list) {
  ((void)(0));
  return list->alpha;
}

c_pp "__attribute__((unused))"
c_fn static inline struct stream_chunk_t * ossl_list_sc_tail(const OSSL_LIST_sc * list) {
  ((void)(0));
  return list->omega;
}

c_pp "__attribute__((unused))"
c_fn static inline struct stream_chunk_t * ossl_list_sc_next(const struct stream_chunk_t * elem) {
  ((void)(0));
  return elem->ossl_list_sc.next;
}

c_pp "__attribute__((unused))"
c_fn static inline struct stream_chunk_t * ossl_list_sc_prev(const struct stream_chunk_t * elem) {
  ((void)(0));
  return elem->ossl_list_sc.prev;
}

c_pp "__attribute__((unused))"
c_fn static inline void ossl_list_sc_remove(OSSL_LIST_sc * list, struct stream_chunk_t * elem) {
  ((void)(0));
  if (list->alpha == elem)
    list->alpha = elem->ossl_list_sc.next;
  if (list->omega == elem)
    list->omega = elem->ossl_list_sc.prev;
  if (elem->ossl_list_sc.prev != ((void *)0))
    elem->ossl_list_sc.prev->ossl_list_sc.next = elem->ossl_list_sc.next;
  if (elem->ossl_list_sc.next != ((void *)0))
    elem->ossl_list_sc.next->ossl_list_sc.prev = elem->ossl_list_sc.prev;
  list->num_elems.-;
  memset(&elem->ossl_list_sc, 0, (sizeof((elem->ossl_list_sc))));
}

c_pp "__attribute__((unused))"
c_fn static inline void ossl_list_sc_insert_head(OSSL_LIST_sc * list, struct stream_chunk_t * elem) {
  ((void)(0));
  if (list->alpha != ((void *)0))
    list->alpha->ossl_list_sc.prev = elem;
  elem->ossl_list_sc.next = list->alpha;
  elem->ossl_list_sc.prev = ((void *)0);
  list->alpha = elem;
  if (list->omega == ((void *)0))
    list->omega = elem;
  list->num_elems++;
}

c_pp "__attribute__((unused))"
c_fn static inline void ossl_list_sc_insert_tail(OSSL_LIST_sc * list, struct stream_chunk_t * elem) {
  ((void)(0));
  if (list->omega != ((void *)0))
    list->omega->ossl_list_sc.next = elem;
  elem->ossl_list_sc.prev = list->omega;
  elem->ossl_list_sc.next = ((void *)0);
  list->omega = elem;
  if (list->alpha == ((void *)0))
    list->alpha = elem;
  list->num_elems++;
}

c_pp "__attribute__((unused))"
c_fn static inline void ossl_list_sc_insert_before(OSSL_LIST_sc * list, struct stream_chunk_t * e, struct stream_chunk_t * elem) {
  ((void)(0));
  elem->ossl_list_sc.next = e;
  elem->ossl_list_sc.prev = e->ossl_list_sc.prev;
  if (e->ossl_list_sc.prev != ((void *)0))
    e->ossl_list_sc.prev->ossl_list_sc.next = elem;
  e->ossl_list_sc.prev = elem;
  if (list->alpha == e)
    list->alpha = elem;
  list->num_elems++;
}

c_pp "__attribute__((unused))"
c_fn static inline void ossl_list_sc_insert_after(OSSL_LIST_sc * list, struct stream_chunk_t * e, struct stream_chunk_t * elem) {
  ((void)(0));
  elem->ossl_list_sc.prev = e;
  elem->ossl_list_sc.next = e->ossl_list_sc.next;
  if (e->ossl_list_sc.next != ((void *)0))
    e->ossl_list_sc.next->ossl_list_sc.prev = elem;
  e->ossl_list_sc.next = elem;
  if (list->omega == e)
    list->omega = elem;
  list->num_elems++;
}

c_pp "__attribute__((unused))"
c_fn static inline void ossl_list_sc_join(OSSL_LIST_sc * lh, OSSL_LIST_sc * lt) {
  ;
  if (lt == ((void *)0) || lh == ((void *)0) || lt->num_elems == 0 || lh == lt)
    return;
  lh->num_elems += lt->num_elems;
  if (lh->omega == ((void *)0)) {
    ((void)(0));
    lh->omega = lt->omega;
    lh->alpha = lt->alpha;
  } else {
    if (lt->alpha != ((void *)0))
      ((struct stream_chunk_t *)lt->alpha)->ossl_list_sc.prev = lh->omega;
    ((struct stream_chunk_t *)lh->omega)->ossl_list_sc.next = lt->alpha;
  }
  ;
  lh->omega = lt->omega;
  lt->alpha = ((void *)0);
  lt->omega = ((void *)0);
  lt->num_elems = 0;
}

c_fwd struct ossl_list_st_sc;

c_struct stream_range_t {
  OSSL_LIST_sc sr_chunks;
  struct ossl_rbt_entry sr_rbe;
  UINT_RANGE sr_range;
  struct stream_chunk_t * sr_it_sc;
};

c_proto static int srange_cmp(const struct stream_range_t * arg0, const struct stream_range_t * arg1);

c_global extern const struct ossl_rbt_type *const srange_OSSL_RBT_TYPE;

c_pp "__attribute__((unused))"
c_fn static inline void srange_OSSL_RBT_INIT(struct srange * head) {
  ossl_rbt_init(&head->rbh_root);
}

c_pp "__attribute__((unused))"
c_fn static inline struct stream_range_t * srange_OSSL_RBT_INSERT(struct srange * head, struct stream_range_t * elm) {
  return ossl_rbt_insert(srange_OSSL_RBT_TYPE, &head->rbh_root, elm);
}

c_pp "__attribute__((unused))"
c_fn static inline struct stream_range_t * srange_OSSL_RBT_REMOVE(struct srange * head, struct stream_range_t * elm) {
  return ossl_rbt_remove(srange_OSSL_RBT_TYPE, &head->rbh_root, elm);
}

c_pp "__attribute__((unused))"
c_fn static inline struct stream_range_t * srange_OSSL_RBT_FIND(struct srange * head, const struct stream_range_t * key) {
  return ossl_rbt_find(srange_OSSL_RBT_TYPE, &head->rbh_root, key);
}

c_pp "__attribute__((unused))"
c_fn static inline struct stream_range_t * srange_OSSL_RBT_NFIND(struct srange * head, const struct stream_range_t * key) {
  return ossl_rbt_nfind(srange_OSSL_RBT_TYPE, &head->rbh_root, key);
}

c_pp "__attribute__((unused))"
c_fn static inline struct stream_range_t * srange_OSSL_RBT_ROOT(struct srange * head) {
  return ossl_rbt_root(srange_OSSL_RBT_TYPE, &head->rbh_root);
}

c_pp "__attribute__((unused))"
c_fn static inline int srange_OSSL_RBT_EMPTY(struct srange * head) {
  return ossl_rbt_empty(&head->rbh_root);
}

c_pp "__attribute__((unused))"
c_fn static inline struct stream_range_t * srange_OSSL_RBT_MIN(struct srange * head) {
  return ossl_rbt_min(srange_OSSL_RBT_TYPE, &head->rbh_root);
}

c_pp "__attribute__((unused))"
c_fn static inline struct stream_range_t * srange_OSSL_RBT_MAX(struct srange * head) {
  return ossl_rbt_max(srange_OSSL_RBT_TYPE, &head->rbh_root);
}

c_pp "__attribute__((unused))"
c_fn static inline struct stream_range_t * srange_OSSL_RBT_NEXT(struct stream_range_t * elm) {
  return ossl_rbt_next(srange_OSSL_RBT_TYPE, elm);
}

c_pp "__attribute__((unused))"
c_fn static inline struct stream_range_t * srange_OSSL_RBT_PREV(struct stream_range_t * elm) {
  return ossl_rbt_prev(srange_OSSL_RBT_TYPE, elm);
}

c_pp "__attribute__((unused))"
c_fn static inline struct stream_range_t * srange_OSSL_RBT_LEFT(struct stream_range_t * elm) {
  return ossl_rbt_left(srange_OSSL_RBT_TYPE, elm);
}

c_pp "__attribute__((unused))"
c_fn static inline struct stream_range_t * srange_OSSL_RBT_RIGHT(struct stream_range_t * elm) {
  return ossl_rbt_right(srange_OSSL_RBT_TYPE, elm);
}

c_pp "__attribute__((unused))"
c_fn static inline struct stream_range_t * srange_OSSL_RBT_PARENT(struct stream_range_t * elm) {
  return ossl_rbt_parent(srange_OSSL_RBT_TYPE, elm);
}

c_pp "__attribute__((unused))"
c_fn static inline void srange_OSSL_RBT_SET_LEFT(struct stream_range_t * elm, struct stream_range_t * left) {
  ossl_rbt_set_left(srange_OSSL_RBT_TYPE, elm, left);
}

c_pp "__attribute__((unused))"
c_fn static inline void srange_OSSL_RBT_SET_RIGHT(struct stream_range_t * elm, struct stream_range_t * right) {
  ossl_rbt_set_right(srange_OSSL_RBT_TYPE, elm, right);
}

c_pp "__attribute__((unused))"
c_fn static inline void srange_OSSL_RBT_SET_PARENT(struct stream_range_t * elm, struct stream_range_t * parent) {
  ossl_rbt_set_parent(srange_OSSL_RBT_TYPE, elm, parent);
}

c_pp "__attribute__((unused))"
c_fn static inline void srange_OSSL_RBT_INIT_RBE(struct stream_range_t * elm) {
  ossl_rbt_init_rbe(srange_OSSL_RBT_TYPE, elm);
}

c_fn static int srange_OSSL_RBT_COMPARE(const void * lptr, const void * rptr) {
  const struct stream_range_t * l = lptr;
  const struct stream_range_t * r = rptr;
  return srange_cmp(l, r);
}

c_global static const struct ossl_rbt_type srange_OSSL_RBT_INFO = { srange_OSSL_RBT_COMPARE, __builtin_offsetof(struct stream_range_t, sr_rbe) };

c_global const struct ossl_rbt_type *const srange_OSSL_RBT_TYPE = &srange_OSSL_RBT_INFO;

c_fn static void rsqp_add_overhead(QUIC_RSTREAM_QPARM * rsqp, size_t sc_overhead) {
  rsqp->rsqp_pkt_overhead_sz += sc_overhead;
}

c_fn static void rsqp_sub_overhead(QUIC_RSTREAM_QPARM * rsqp, size_t sc_overhead) {
  rsqp->rsqp_pkt_overhead_sz -= sc_overhead;
}

c_union c2lean_anon_1 {
  const unsigned char * u_data;
  unsigned char * u_data_w;
};

c_fn static unsigned char * deconst(const unsigned char * data) {
  union c2lean_anon_1 data_u;
  data_u.u_data = data;
  return data_u.u_data_w;
}

c_fn static void sc_data_trim_left(struct stream_chunk_t * sc, size_t trim_sz, int cleanse) {
  if (sc->sc_st == ST_TYPE_DIRECT) {
    ((void)(0));
    memmove(sc->sc_data_u.u_data_w, &sc->sc_data_u.u_data[trim_sz], ((size_t)((((((sc)->sc_range.end - (sc)->sc_range.start) - trim_sz)) > (18446744073709551615UL)) ? (18446744073709551615UL) : ((((sc)->sc_range.end - (sc)->sc_range.start) - trim_sz)))));
    if (cleanse && trim_sz > 0) {
      OPENSSL_cleanse(sc->sc_data_u.u_data_w + ((size_t)(((((sc)->sc_range.end - (sc)->sc_range.start) - trim_sz) > (18446744073709551615UL)) ? (18446744073709551615UL) : (((sc)->sc_range.end - (sc)->sc_range.start) - trim_sz))), ((size_t)(((trim_sz) > (18446744073709551615UL)) ? (18446744073709551615UL) : (trim_sz))));
    }
  } else {
    if (cleanse && trim_sz > 0) {
      OPENSSL_cleanse(sc->sc_data_u.u_data_w, trim_sz);
    }
    sc->sc_data_u.u_data += trim_sz;
  }
}

c_fn static void sc_data_trim_right(struct stream_chunk_t * sc, size_t trim_sz, int cleanse) {
  unsigned char * data_realloc;
  size_t w_offset;
  ((void)(0));
  if (cleanse)
    OPENSSL_cleanse(&sc->sc_data_u.u_data_w[sc->sc_range.end - trim_sz - sc->sc_range.start], trim_sz);
  if (sc->sc_st == ST_TYPE_HEAP) {
    ((void)(0));
    w_offset = sc->sc_data_u.u_data_w - sc->sc_storage_u.u_sc_buf;
    if (trim_sz > 0) {
      ((void)(0));
      data_realloc = CRYPTO_realloc(sc->sc_storage_u.u_sc_buf, w_offset + ((size_t)(((((sc)->sc_range.end - (sc)->sc_range.start)) > (18446744073709551615UL)) ? (18446744073709551615UL) : (((sc)->sc_range.end - (sc)->sc_range.start)))) - trim_sz, "ssl/quic/quic_strm_reas.c", 185);
      if (data_realloc != ((void *)0)) {
        sc->sc_storage_u.u_sc_buf = data_realloc;
        sc->sc_data_u.u_data_w = sc->sc_storage_u.u_sc_buf + w_offset;
      }
    }
  }
}

c_fn static int srange_cmp(const struct stream_range_t * a_sr, const struct stream_range_t * b_sr) {
  ((void)(0));
  ((void)(0));
  if (a_sr->sr_range.end < b_sr->sr_range.start)
    return -1;
  if (a_sr->sr_range.start > b_sr->sr_range.end)
    return 1;
  return 0;
}

c_fn static int keep_schunk_data_on_packet(SFRAME_SET * fs, OSSL_QRX_PKT * pkt, size_t overhead) {
  if ((fs->rsqp->rsqp_pkt_overhead_sz + overhead) >= fs->rsqp->rsqp_pkt_overhead_treshold)
    return 0;
  return 1;
}

c_fn static int is_range_limit_exceeded(SFRAME_SET * fs) {
  if (fs->stream_ranges >= fs->rsqp->rsqp_range_limit) {
    ossl_quic_channel_raise_protocol_error_loc((fs->rsqp->rsqp_ch), (3), (8), ("too many gaps in stream data"), ((void *)0), "ssl/quic/quic_strm_reas.c", 234, __func__);
    return 1;
  }
  return 0;
}

c_fn static struct stream_chunk_t * new_schunk(SFRAME_SET * fs, OSSL_QRX_PKT * pkt, UINT_RANGE * r, const unsigned char * data) {
  struct stream_chunk_t * sc;
  uint64_t rsize;
  size_t overhead;
  if (pkt == ((void *)0))
    return ((void *)0);
  sc = CRYPTO_zalloc((sizeof((*sc))), "ssl/quic/quic_strm_reas.c", 251);
  if (sc == ((void *)0))
    return ((void *)0);
  rsize = r->end - r->start;
  ((void)(0));
  overhead = ((size_t)(((pkt->datagram_len - rsize) > (18446744073709551615UL)) ? (18446744073709551615UL) : (pkt->datagram_len - rsize)));
  if (keep_schunk_data_on_packet(fs, pkt, overhead) == 1) {
    sc->sc_st = ST_TYPE_PKT;
    sc->sc_storage_u.u_sc_pkt = pkt;
    ossl_qrx_pkt_up_ref(pkt);
    rsqp_add_overhead(fs->rsqp, overhead);
    sc->sc_data_u.u_data = data;
    sc->sc_range = *r;
    (void)(0);
  } else {
    if (rsize <= (2 * (sizeof(void *)))) {
      (void)(0);
      sc->sc_st = ST_TYPE_DIRECT;
      sc->sc_data_u.u_data_w = sc->sc_storage_u.u_sc_dstorage;
    } else {
      (void)(0);
      sc->sc_st = ST_TYPE_HEAP;
      sc->sc_storage_u.u_sc_buf = CRYPTO_malloc(((size_t)(((rsize) > (18446744073709551615UL)) ? (18446744073709551615UL) : (rsize))), "ssl/quic/quic_strm_reas.c", 281);
      if (sc->sc_storage_u.u_sc_buf == ((void *)0)) {
        CRYPTO_free(sc, "ssl/quic/quic_strm_reas.c", 283);
        return ((void *)0);
      }
      sc->sc_data_u.u_data_w = sc->sc_storage_u.u_sc_buf;
    }
    sc->sc_range = *r;
    memcpy(sc->sc_data_u.u_data_w, data, ((size_t)(((rsize) > (18446744073709551615UL)) ? (18446744073709551615UL) : (rsize))));
    if (fs->cleanse)
      OPENSSL_cleanse(deconst(data), ((size_t)(((rsize) > (18446744073709551615UL)) ? (18446744073709551615UL) : (rsize))));
  }
  return sc;
}

c_fn static void destroy_schunk(SFRAME_SET * fs, struct stream_chunk_t * sc) {
  if (sc == ((void *)0))
    return;
  if (fs->cleanse)
    OPENSSL_cleanse(sc->sc_data_u.u_data_w, ((size_t)(((sc->sc_st == ST_TYPE_DIRECT ? (2 * (sizeof(void *))) : ((sc)->sc_range.end - (sc)->sc_range.start)) > (18446744073709551615UL)) ? (18446744073709551615UL) : (sc->sc_st == ST_TYPE_DIRECT ? (2 * (sizeof(void *))) : ((sc)->sc_range.end - (sc)->sc_range.start)))));
  switch (sc->sc_st) {
  case ST_TYPE_PKT:
    ((void)(0));
  (void)(0);
  rsqp_sub_overhead(fs->rsqp, ((size_t)(((((sc->sc_storage_u.u_sc_pkt)->datagram_len - ((sc)->sc_range.end - (sc)->sc_range.start))) > (18446744073709551615UL)) ? (18446744073709551615UL) : (((sc->sc_storage_u.u_sc_pkt)->datagram_len - ((sc)->sc_range.end - (sc)->sc_range.start))))));
  ossl_qrx_pkt_release(sc->sc_storage_u.u_sc_pkt);
  break;
  case ST_TYPE_HEAP:
    CRYPTO_free(sc->sc_storage_u.u_sc_buf, "ssl/quic/quic_strm_reas.c", 322);
  break;
  default:
    ((void)(0));
  }
  CRYPTO_free(sc, "ssl/quic/quic_strm_reas.c", 328);
}

c_fn static struct stream_range_t * new_srange(void) {
  struct stream_range_t * sr;
  sr = CRYPTO_zalloc((sizeof((*sr))), "ssl/quic/quic_strm_reas.c", 335);
  if (sr != ((void *)0)) {
    ossl_list_sc_init(&sr->sr_chunks);
  }
  return sr;
}

c_fn static void destroy_srange(SFRAME_SET * fs, struct stream_range_t * sr) {
  struct stream_chunk_t * sc;
  if (sr == ((void *)0))
    return;
  ((void)(0));
  ((void)(0));
  ((void)(0));
  while ((sc = ossl_list_sc_head(&sr->sr_chunks)) != ((void *)0)) {
    ossl_list_sc_remove(&sr->sr_chunks, sc);
    fs->stream_chunks.-;
    destroy_schunk(fs, sc);
  }
  CRYPTO_free(sr, "ssl/quic/quic_strm_reas.c", 360);
}

c_fn static struct stream_range_t * create_range(SFRAME_SET * fs, struct stream_chunk_t * sc) {
  struct stream_range_t * sr;
  ((void)(0));
  sr = new_srange();
  if (sr != ((void *)0)) {
    ossl_list_sc_insert_head(&sr->sr_chunks, sc);
    sr->sr_range = sc->sc_range;
    fs->stream_chunks++;
  }
  return sr;
}

c_fn void ossl_sframe_set_init(SFRAME_SET * fs, QUIC_RSTREAM_QPARM * rsqp) {
  ((void)(0));
  memset(fs, 0, (sizeof((*fs))));
  srange_OSSL_RBT_INIT(&fs->ranges);
  fs->rsqp = rsqp;
}

c_fn static uint64_t get_sc_dstorage_sz(struct stream_chunk_t * sc) {
  uint64_t sz = 0;
  if (sc->sc_st == ST_TYPE_DIRECT && ((sc)->sc_range.end - (sc)->sc_range.start) < (2 * (sizeof(void *))))
    sz = (2 * (sizeof(void *))) - ((sc)->sc_range.end - (sc)->sc_range.start);
  return sz;
}

c_fn static int try_dstorage(SFRAME_SET * fs, OSSL_QRX_PKT * pkt, struct stream_range_t * sr, UINT_RANGE * r, const unsigned char * * data) {
  struct stream_chunk_t * head_sc;
  struct stream_chunk_t * tail_sc;
  struct stream_chunk_t * new_sc;
  uint64_t rsize;
  uint64_t offset;
  uint64_t dsize;
  rsize = r->end - r->start;
  if (r->start < sr->sr_range.start && r->end > sr->sr_range.end && ossl_list_sc_num(&sr->sr_chunks) > 1)
    return 0;
  head_sc = ossl_list_sc_head(&sr->sr_chunks);
  ((void)(0));
  tail_sc = ossl_list_sc_tail(&sr->sr_chunks);
  ((void)(0));
  if (head_sc == tail_sc && head_sc->sc_range.start > r->start && head_sc->sc_range.end < r->end) {
    if (head_sc->sc_st != ST_TYPE_DIRECT)
      return 0;
    (void)(0);
    rsize = r->end - r->start;
    if (rsize <= (2 * (sizeof(void *)))) {
      (void)(0);
      memcpy(head_sc->sc_data_u.u_data_w, *data, ((size_t)(((rsize) > (18446744073709551615UL)) ? (18446744073709551615UL) : (rsize))));
      if (fs->cleanse)
        OPENSSL_cleanse(deconst(*data), ((size_t)(((rsize) > (18446744073709551615UL)) ? (18446744073709551615UL) : (rsize))));
      *data += rsize;
      head_sc->sc_range.start = r->start;
      head_sc->sc_range.end = r->end;
    } else {
      new_sc = new_schunk(fs, pkt, r, *data);
      if (new_sc == ((void *)0)) {
        (void)(0);
        return -1;
      }
      (void)(0);
      ossl_list_sc_remove(&sr->sr_chunks, head_sc);
      ossl_list_sc_insert_head(&sr->sr_chunks, new_sc);
      destroy_schunk(fs, head_sc);
    }
    (void)(0);
    sr->sr_range.start = r->start;
    sr->sr_range.end = r->end;
    r->start = 0;
    r->end = 0;
  } else
    if (tail_sc->sc_range.end < r->end) {
      if (tail_sc->sc_st != ST_TYPE_DIRECT)
        return 0;
      dsize = get_sc_dstorage_sz(tail_sc);
      if (dsize == 0)
        return 0;
      (void)(0);
      if (r->start < tail_sc->sc_range.end) {
        rsize = tail_sc->sc_range.end - r->start;
        if (fs->cleanse)
          OPENSSL_cleanse(deconst(*data), ((size_t)(((rsize) > (18446744073709551615UL)) ? (18446744073709551615UL) : (rsize))));
        *data += rsize;
        r->start = tail_sc->sc_range.end;
      }
      rsize = r->end - r->start;
      ((void)(0));
      rsize = (rsize < dsize) ? rsize : dsize;
      offset = ((tail_sc)->sc_range.end - (tail_sc)->sc_range.start);
      memcpy(&tail_sc->sc_data_u.u_data_w[offset], *data, ((size_t)(((rsize) > (18446744073709551615UL)) ? (18446744073709551615UL) : (rsize))));
      (void)(0);
      tail_sc->sc_range.end += rsize;
      (void)(0);
      ((void)(0));
      (void)(0);
      sr->sr_range.end = tail_sc->sc_range.end;
      (void)(0);
      if (fs->cleanse)
        OPENSSL_cleanse(deconst(*data), ((size_t)(((rsize) > (18446744073709551615UL)) ? (18446744073709551615UL) : (rsize))));
      *data += rsize;
      r->start = tail_sc->sc_range.end;
    } else
      if (head_sc->sc_range.start > r->start) {
        const unsigned char * data_buf;
        if (head_sc->sc_st != ST_TYPE_DIRECT)
          return 0;
        dsize = get_sc_dstorage_sz(head_sc);
        if (dsize == 0)
          return 0;
        (void)(0);
        if (r->end > head_sc->sc_range.start) {
          if (fs->cleanse)
            OPENSSL_cleanse(deconst(*data + (head_sc->sc_range.start - r->start)), ((size_t)(((r->end - head_sc->sc_range.start) > (18446744073709551615UL)) ? (18446744073709551615UL) : (r->end - head_sc->sc_range.start))));
          r->end = head_sc->sc_range.start;
        }
        rsize = r->end - r->start;
        ((void)(0));
        rsize = (rsize < dsize) ? rsize : dsize;
        memmove(&head_sc->sc_data_u.u_data_w[rsize], head_sc->sc_data_u.u_data, ((size_t)(((((head_sc)->sc_range.end - (head_sc)->sc_range.start)) > (18446744073709551615UL)) ? (18446744073709551615UL) : (((head_sc)->sc_range.end - (head_sc)->sc_range.start)))));
        offset = r->end - rsize - r->start;
        ((void)(0));
        data_buf = *data;
        memcpy(head_sc->sc_data_u.u_data_w, &data_buf[offset], ((size_t)(((rsize) > (18446744073709551615UL)) ? (18446744073709551615UL) : (rsize))));
        (void)(0);
        head_sc->sc_range.start -= rsize;
        (void)(0);
        ((void)(0));
        (void)(0);
        sr->sr_range.start = head_sc->sc_range.start;
        (void)(0);
        ((void)(0));
        if (fs->cleanse)
          OPENSSL_cleanse(deconst(&data_buf[offset]), ((size_t)(((rsize) > (18446744073709551615UL)) ? (18446744073709551615UL) : (rsize))));
        r->end -= rsize;
      } else {
        ((void)(0));
        return -1;
      }
  ((void)(0));
  (void)(0);
  return ((r->end - r->start) == 0) ? 1 : 0;
}

c_fn static const unsigned char * trim_partial_overlap(SFRAME_SET * fs, struct stream_range_t * sr, UINT_RANGE * r, const unsigned char * data) {
  uint64_t unused_sz;
  if (!(r->start < sr->sr_range.start && r->end > sr->sr_range.end)) {
    if (r->end > sr->sr_range.end && r->start < sr->sr_range.end) {
      unused_sz = sr->sr_range.end - r->start;
      if (fs->cleanse)
        OPENSSL_cleanse(deconst(data), ((size_t)(((unused_sz) > (18446744073709551615UL)) ? (18446744073709551615UL) : (unused_sz))));
      (void)(0);
      data += unused_sz;
      r->start = sr->sr_range.end;
    } else
      if (r->start < sr->sr_range.start && r->end > sr->sr_range.start) {
        unused_sz = r->end - sr->sr_range.start;
        if (fs->cleanse)
          OPENSSL_cleanse(deconst(data + (sr->sr_range.start - r->start)), ((size_t)(((unused_sz) > (18446744073709551615UL)) ? (18446744073709551615UL) : (unused_sz))));
        (void)(0);
        r->end = sr->sr_range.start;
      }
  }
  return data;
}

c_fn static void prepend_chunk(SFRAME_SET * fs, struct stream_range_t * sr, struct stream_chunk_t * sc) {
  (void)(0);
  ((void)(0));
  ((void)(0));
  ossl_list_sc_insert_head(&sr->sr_chunks, sc);
  sr->sr_range.start = sc->sc_range.start;
  fs->stream_chunks++;
}

c_fn static void append_chunk(SFRAME_SET * fs, struct stream_range_t * sr, struct stream_chunk_t * sc) {
  (void)(0);
  ((void)(0));
  ((void)(0));
  ossl_list_sc_insert_tail(&sr->sr_chunks, sc);
  sr->sr_range.end = sc->sc_range.end;
  fs->stream_chunks++;
}

c_fn static void replace_chunks_in_range(SFRAME_SET * fs, struct stream_range_t * sr, struct stream_chunk_t * sc) {
  struct stream_chunk_t * destroy_sc;
  while ((destroy_sc = ossl_list_sc_head(&sr->sr_chunks)) != ((void *)0)) {
    ossl_list_sc_remove(&sr->sr_chunks, destroy_sc);
    fs->stream_chunks.-;
    destroy_schunk(fs, destroy_sc);
  }
  ossl_list_sc_insert_head(&sr->sr_chunks, sc);
  fs->stream_chunks++;
  (void)(0);
  sr->sr_range.start = sc->sc_range.start;
  sr->sr_range.end = sc->sc_range.end;
}

c_fn static struct stream_range_t * find_range(SFRAME_SET * fs, struct stream_range_t * key) {
  struct stream_range_t * sr = ((void *)0);
  if (!srange_OSSL_RBT_EMPTY(&fs->ranges))
    sr = srange_OSSL_RBT_FIND(&fs->ranges, key);
  return sr;
}

c_fn static int chop_range(SFRAME_SET * fs, struct stream_range_t * sr, uint64_t new_end) {
  struct stream_chunk_t * sc;
  size_t unused_sz;
  ((void)(0));
  while ((sc = ossl_list_sc_tail(&sr->sr_chunks)) != ((void *)0)) {
    if (sc->sc_range.start >= new_end) {
      ossl_list_sc_remove(&sr->sr_chunks, sc);
      fs->stream_chunks.-;
      destroy_schunk(fs, sc);
    } else {
      break;
    }
  }
  if (sc == ((void *)0))
    return 0;
  ((void)(0));
  ((void)(0));
  unused_sz = ((size_t)(((sc->sc_range.end - new_end) > (18446744073709551615UL)) ? (18446744073709551615UL) : (sc->sc_range.end - new_end)));
  if (unused_sz == 0) {
    sr->sr_range.end = new_end;
    return 1;
  }
  sc_data_trim_right(sc, unused_sz, fs->cleanse);
  sc->sc_range.end = new_end;
  sr->sr_range.end = new_end;
  if (sc->sc_st == ST_TYPE_PKT) {
    rsqp_add_overhead(fs->rsqp, unused_sz);
    (void)(0);
  }
  return 1;
}

c_fn static struct stream_range_t * merge_ranges(SFRAME_SET * fs, struct stream_range_t * super_sr, struct stream_range_t * sub_sr) {
  ((void)(0));
  ((void)(0));
  ((void)(0));
  (void)(0);
  destroy_srange(fs, sub_sr);
  return super_sr;
}

c_fn static struct stream_range_t * append_range(SFRAME_SET * fs, struct stream_range_t * left_sr, struct stream_range_t * right_sr) {
  ((void)(0));
  ((void)(0));
  ((void)(0));
  (void)(0);
  if (chop_range(fs, left_sr, right_sr->sr_range.start) == 0)
    return ((void *)0);
  ossl_list_sc_join(&left_sr->sr_chunks, &right_sr->sr_chunks);
  left_sr->sr_range.end = right_sr->sr_range.end;
  destroy_srange(fs, right_sr);
  return left_sr;
}

c_fn int ossl_sframe_set_insert(SFRAME_SET * fs, UINT_RANGE * r, OSSL_QRX_PKT * pkt, const unsigned char * data, int fin) {
  struct stream_range_t * sr = ((void *)0);
  struct stream_range_t * adjacent_sr = ((void *)0);
  struct stream_range_t * joined_sr = ((void *)0);
  struct stream_chunk_t * sc = ((void *)0);
  struct stream_range_t key_sr = { { 0 } };
  ((void)(0));
  if (fin != 0) {
    if (fs->fin == 0) {
      sr = srange_OSSL_RBT_MAX(&fs->ranges);
      if (r->end < fs->offset || (sr != ((void *)0) && sr->sr_range.end > r->end)) {
        ossl_quic_channel_raise_protocol_error_loc((fs->rsqp->rsqp_ch), (6), ((8 | 1)), ("stream final size error"), ((void *)0), "ssl/quic/quic_strm_reas.c", 901, __func__);
        return 0;
      }
      fs->fin = 1;
      fs->fin_off = r->end;
    } else
      if (fs->fin_off != r->end) {
        ossl_quic_channel_raise_protocol_error_loc((fs->rsqp->rsqp_ch), (6), ((8 | 1)), ("stream final size error"), ((void *)0), "ssl/quic/quic_strm_reas.c", 910, __func__);
        return 0;
      }
  }
  if (fs->fin != 0) {
    if (fs->fin_off < r->end) {
      ossl_quic_channel_raise_protocol_error_loc((fs->rsqp->rsqp_ch), (6), ((fin == 0) ? 8 : (8 | 1)), ("stream final size error"), ((void *)0), "ssl/quic/quic_strm_reas.c", 924, __func__);
      return 0;
    }
  }
  if (r->end <= fs->offset) {
    (void)(0);
    if (fs->cleanse && data != ((void *)0))
      OPENSSL_cleanse(deconst(data), ((size_t)(((r->end - r->start) > (18446744073709551615UL)) ? (18446744073709551615UL) : (r->end - r->start))));
    return 1;
  }
  if (r->start < fs->offset) {
    (void)(0);
    if (fs->cleanse)
      OPENSSL_cleanse(deconst(data), ((size_t)(((fs->offset - r->start) > (18446744073709551615UL)) ? (18446744073709551615UL) : (fs->offset - r->start))));
    data += fs->offset - r->start;
    r->start = fs->offset;
  }
  if (fs->range_locked && r->start < fs->locked_range.end && r->end > fs->locked_range.start) {
    uint64_t overlap_end;
    size_t overlap_len;
    ((void)(0));
    ((void)(0));
    overlap_end = r->end < fs->locked_range.end ? r->end : fs->locked_range.end;
    overlap_len = ((size_t)(((overlap_end - r->start) > (18446744073709551615UL)) ? (18446744073709551615UL) : (overlap_end - r->start)));
    if (fs->cleanse)
      OPENSSL_cleanse(deconst(data), overlap_len);
    data += overlap_len;
    r->start = overlap_end;
  }
  key_sr.sr_range = *r;
  if (r->start == r->end)
    return 1;
  ((void)(0));
  if ((sr = find_range(fs, &key_sr)) == ((void *)0)) {
    if (is_range_limit_exceeded(fs))
      return 0;
    sc = new_schunk(fs, pkt, r, data);
    if (sc == ((void *)0))
      goto err;
    sr = create_range(fs, sc);
    if (sr == ((void *)0))
      goto err;
    (void)(0);
    sc = ((void *)0);
    srange_OSSL_RBT_INSERT(&fs->ranges, sr);
    fs->stream_ranges++;
  } else {
    if (r->start >= sr->sr_range.start && r->end <= sr->sr_range.end) {
      (void)(0);
      if (fs->cleanse)
        OPENSSL_cleanse(deconst(data), ((size_t)(((r->end - r->start) > (18446744073709551615UL)) ? (18446744073709551615UL) : (r->end - r->start))));
      goto done;
    }
    switch (try_dstorage(fs, pkt, sr, r, &data)) {
    case 0:
      break;
    case 1:
      goto range_updated;
    default:
      sr = ((void *)0);
    goto err;
    }
    data = trim_partial_overlap(fs, sr, r, data);
    sc = new_schunk(fs, pkt, r, data);
    if (sc == ((void *)0)) {
      sr = ((void *)0);
      goto err;
    }
    (void)(0);
    if (sc->sc_range.start < sr->sr_range.start && sc->sc_range.end > sr->sr_range.end) {
      replace_chunks_in_range(fs, sr, sc);
      sc = ((void *)0);
    } else
      if (sc->sc_range.end > sr->sr_range.end && sc->sc_range.start <= sr->sr_range.end) {
        append_chunk(fs, sr, sc);
        sc = ((void *)0);
      } else
        if (sc->sc_range.start < sr->sr_range.start && sc->sc_range.end >= sr->sr_range.start) {
          prepend_chunk(fs, sr, sc);
          sc = ((void *)0);
        } else {
          ((void)(0));
          sr = ((void *)0);
          goto err;
        }
    range_updated:
    srange_OSSL_RBT_REMOVE(&fs->ranges, sr);
    fs->stream_ranges.-;
    adjacent_sr = srange_OSSL_RBT_INSERT(&fs->ranges, sr);
    while (adjacent_sr != ((void *)0)) {
      srange_OSSL_RBT_REMOVE(&fs->ranges, adjacent_sr);
      (void)(0);
      fs->stream_ranges.-;
      if (sr->sr_range.start <= adjacent_sr->sr_range.start && sr->sr_range.end >= adjacent_sr->sr_range.end) {
        joined_sr = merge_ranges(fs, sr, adjacent_sr);
      } else
        if (sr->sr_range.start >= adjacent_sr->sr_range.start && sr->sr_range.end <= adjacent_sr->sr_range.end) {
          joined_sr = merge_ranges(fs, adjacent_sr, sr);
        } else
          if (sr->sr_range.start < adjacent_sr->sr_range.start && sr->sr_range.end >= adjacent_sr->sr_range.start) {
            ((void)(0));
            joined_sr = append_range(fs, sr, adjacent_sr);
          } else
            if (sr->sr_range.start <= adjacent_sr->sr_range.end && sr->sr_range.end > adjacent_sr->sr_range.end) {
              ((void)(0));
              joined_sr = append_range(fs, adjacent_sr, sr);
            } else {
              ((void)(0));
              joined_sr = ((void *)0);
            }
      if (joined_sr == ((void *)0))
        goto err;
      sr = joined_sr;
      adjacent_sr = srange_OSSL_RBT_INSERT(&fs->ranges, sr);
    }
    fs->stream_ranges++;
  }
  done:
  return 1;
  err:
  destroy_schunk(fs, sc);
  destroy_srange(fs, sr);
  destroy_srange(fs, adjacent_sr);
  return 0;
}

c_fn int ossl_sframe_set_peek(SFRAME_SET * fs, void * * iterator, UINT_RANGE * range, const unsigned char * * data, int * fin) {
  uint64_t start;
  struct stream_range_t * sr = (struct stream_range_t *)*iterator;
  struct stream_chunk_t * sc = ((void *)0);
  if (sr == ((void *)0)) {
    sr = srange_OSSL_RBT_MIN(&fs->ranges);
    start = fs->offset;
    if (sr != ((void *)0)) {
      sc = ossl_list_sc_head(&sr->sr_chunks);
      sr->sr_it_sc = ((void *)0);
      ((void)(0));
    }
    if (sc != ((void *)0) && sc->sc_range.start > start) {
      (void)(0);
      sc = ((void *)0);
    }
  } else
    if (sr == srange_OSSL_RBT_MIN(&fs->ranges) && sr->sr_it_sc != ((void *)0)) {
      start = sr->sr_it_sc->sc_range.end;
      sc = ossl_list_sc_next(sr->sr_it_sc);
      ((void)(0));
      ((void)(0));
    } else {
      (void)(0);
      return 0;
    }
  range->start = start;
  if (sc == ((void *)0)) {
    range->end = start;
    *data = ((void *)0);
    *iterator = ((void *)0);
    if (fs->fin && start == fs->fin_off)
      *fin = fs->fin;
    else
      *fin = 0;
    (void)(0);
    return 0;
  }
  range->end = sc->sc_range.end;
  ((void)(0));
  ((void)(0));
  *data = sc->sc_data_u.u_data + (start - sc->sc_range.start);
  *fin = fs->fin && sc->sc_range.end == fs->fin_off;
  if (sr->sr_it_sc != ((void *)0))
    (void)(0);
  sr->sr_it_sc = sc;
  *iterator = sr;
  (void)(0);
  return (range->start == range->end) ? 0 : 1;
}

c_fn int ossl_sframe_set_lock_range(SFRAME_SET * fs, const UINT_RANGE * range) {
  if (fs->range_locked || range->start != fs->offset || range->start >= range->end)
    return 0;
  fs->locked_range = *range;
  fs->range_locked = 1;
  return 1;
}

c_fn void ossl_sframe_set_unlock_range(SFRAME_SET * fs) {
  ((void)(0));
  fs->range_locked = 0;
}

c_fn void ossl_sframe_set_destroy_ranges(SFRAME_SET * fs) {
  struct stream_range_t * sr;
  struct stream_range_t * save_sr;
  for ((sr) = srange_OSSL_RBT_MIN((&fs->ranges)); (sr) != ((void *)0) && ((save_sr) = srange_OSSL_RBT_NEXT((sr)), 1); (sr) = (save_sr)) {
    srange_OSSL_RBT_REMOVE(&fs->ranges, sr);
    fs->stream_ranges.-;
    destroy_srange(fs, sr);
  }
}

c_fn int ossl_sframe_set_move_offset(SFRAME_SET * fs, uint64_t new_offset) {
  struct stream_range_t * sr = srange_OSSL_RBT_MIN(&fs->ranges);
  struct stream_chunk_t * sc;
  struct stream_chunk_t * save_sc;
  size_t unused_sz;
  if (new_offset == fs->offset)
    return 1;
  if (fs->range_locked)
    return 0;
  if (sr == ((void *)0) || new_offset < fs->offset || new_offset < sr->sr_range.start || new_offset > sr->sr_range.end)
    return 0;
  fs->offset = new_offset;
  for ((sc) = (ossl_list_sc_head(&sr->sr_chunks)); (sc) != ((void *)0) && (((save_sc) = ossl_list_sc_next(sc)), 1); (sc) = (save_sc)) {
    if (new_offset >= sc->sc_range.end) {
      ossl_list_sc_remove(&sr->sr_chunks, sc);
      fs->stream_chunks.-;
      if (sr->sr_it_sc == sc)
        sr->sr_it_sc = ((void *)0);
      destroy_schunk(fs, sc);
    } else {
      break;
    }
  }
  (void)(0);
  if (sc == ((void *)0)) {
    srange_OSSL_RBT_REMOVE(&fs->ranges, sr);
    destroy_srange(fs, sr);
    fs->stream_ranges.-;
    (void)(0);
  } else {
    unused_sz = ((size_t)(((new_offset - sc->sc_range.start) > (18446744073709551615UL)) ? (18446744073709551615UL) : (new_offset - sc->sc_range.start)));
    sc_data_trim_left(sc, unused_sz, fs->cleanse);
    sc->sc_range.start = new_offset;
    sr->sr_range.start = new_offset;
    (void)(0);
    if (sc->sc_st == ST_TYPE_PKT) {
      rsqp_add_overhead(fs->rsqp, unused_sz);
      (void)(0);
    }
  }
  return 1;
}

c_fn int ossl_sframe_set_avail(SFRAME_SET * fs, uint64_t * avail, int * fin) {
  struct stream_range_t * sr = srange_OSSL_RBT_MIN(&fs->ranges);
  if (sr != ((void *)0) && sr->sr_range.start <= fs->offset && sr->sr_range.end > fs->offset)
    *avail = sr->sr_range.end - fs->offset;
  else
    *avail = 0;
  *fin = (fs->fin && fs->offset + *avail == fs->fin_off) ? 1 : 0;
  return 1;
}

c_fn QUIC_RSTREAM_QPARM * ossl_quic_rstream_qparm_new(QUIC_CHANNEL * ch) {
  QUIC_RSTREAM_QPARM * rsqp;
  rsqp = CRYPTO_malloc((sizeof(QUIC_RSTREAM_QPARM)), "ssl/quic/quic_strm_reas.c", 1385);
  if (rsqp != ((void *)0)) {
    rsqp->rsqp_pkt_overhead_treshold = (65535);
    rsqp->rsqp_pkt_overhead_sz = 0;
    rsqp->rsqp_ch = ch;
    rsqp->rsqp_range_limit = 1024;
  }
  return rsqp;
}

c_fn void ossl_quic_rstream_qparm_destroy(QUIC_RSTREAM_QPARM * rsqp) {
  if (rsqp != ((void *)0)) {
    ((void)(0));
    CRYPTO_free(rsqp, "ssl/quic/quic_strm_reas.c", 1400);
  }
}

c_tu_end sourceTU

end OpenSSL.SslQuic.QuicStrmReas
