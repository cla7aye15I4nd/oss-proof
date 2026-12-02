import C99.DSL

set_option maxRecDepth 2000000
set_option maxHeartbeats 0

namespace OpenSSL.SslRecordMethods.Tls1Meth

open C99

c_tu_begin sourceTU "ssl/record/methods/tls1_meth.c"


c_typedef unsigned long size_t;

c_pp "extern void * memset(void *, int, size_t) __attribute__((nothrow, nonnull(1)));"
c_proto extern void * memset(void * __s, int __c, size_t __n);

c_typedef unsigned char __uint8_t;

c_typedef unsigned short __uint16_t;

c_typedef unsigned int __uint32_t;

c_typedef unsigned long __uint64_t;

c_typedef __uint8_t uint8_t;

c_typedef __uint16_t uint16_t;

c_typedef __uint32_t uint32_t;

c_typedef __uint64_t uint64_t;

c_typedef unsigned long uintptr_t;

c_fwd struct ossl_provider_st;

c_typedef struct ossl_provider_st OSSL_PROVIDER;

c_fwd struct bio_st;

c_typedef struct bio_st BIO;

c_fwd struct buf_mem_st;

c_typedef struct buf_mem_st BUF_MEM;

c_fwd struct evp_cipher_st;

c_typedef struct evp_cipher_st EVP_CIPHER;

c_fwd struct evp_cipher_ctx_st;

c_typedef struct evp_cipher_ctx_st EVP_CIPHER_CTX;

c_fwd struct evp_md_st;

c_typedef struct evp_md_st EVP_MD;

c_fwd struct evp_md_ctx_st;

c_typedef struct evp_md_ctx_st EVP_MD_CTX;

c_fwd struct evp_mac_ctx_st;

c_typedef struct evp_mac_ctx_st EVP_MAC_CTX;

c_fwd struct evp_pkey_st;

c_typedef struct evp_pkey_st EVP_PKEY;

c_fwd struct evp_pkey_ctx_st;

c_typedef struct evp_pkey_ctx_st EVP_PKEY_CTX;

c_fwd struct engine_st;

c_typedef struct engine_st ENGINE;

c_fwd struct comp_ctx_st;

c_typedef struct comp_ctx_st COMP_CTX;

c_fwd struct comp_method_st;

c_typedef struct comp_method_st COMP_METHOD;

c_fwd struct ossl_lib_ctx_st;

c_typedef struct ossl_lib_ctx_st OSSL_LIB_CTX;

c_fwd struct ossl_param_st;

c_typedef struct ossl_param_st OSSL_PARAM;

c_struct ossl_param_st {
  const char * key;
  unsigned int data_type;
  void * data;
  size_t data_size;
  size_t return_size;
};

c_pp "void * CRYPTO_zalloc(size_t, const char *, int) __attribute__((malloc));"
c_proto void * CRYPTO_zalloc(size_t num, const char * file, int line);

c_proto void CRYPTO_free(void * ptr, const char * file, int line);

c_proto OSSL_PARAM OSSL_PARAM_construct_size_t(const char * key, size_t * buf);

c_proto OSSL_PARAM OSSL_PARAM_construct_utf8_string(const char * key, char * buf, size_t bsize);

c_proto OSSL_PARAM OSSL_PARAM_construct_octet_ptr(const char * key, void * * buf, size_t bsize);

c_proto OSSL_PARAM OSSL_PARAM_construct_end(void);

c_fwd union bio_addr_st;

c_typedef union bio_addr_st BIO_ADDR;

c_proto int BIO_dump_indent(BIO * b, const void * bytes, int len, int indent);

c_proto int BIO_printf(BIO * bio, const char * format, ...);

c_proto const char * EVP_MD_get0_name(const EVP_MD * md);

c_proto const EVP_MD * EVP_MD_CTX_get0_md(const EVP_MD_CTX * ctx);

c_proto int EVP_MD_CTX_get_size_ex(const EVP_MD_CTX * ctx);

c_proto EVP_PKEY_CTX * EVP_MD_CTX_get_pkey_ctx(const EVP_MD_CTX * ctx);

c_proto const OSSL_PROVIDER * EVP_CIPHER_get0_provider(const EVP_CIPHER * cipher);

c_proto int EVP_CIPHER_get_block_size(const EVP_CIPHER * cipher);

c_proto int EVP_CIPHER_get_iv_length(const EVP_CIPHER * cipher);

c_proto unsigned long EVP_CIPHER_get_flags(const EVP_CIPHER * cipher);

c_proto int EVP_CIPHER_get_mode(const EVP_CIPHER * cipher);

c_proto const EVP_CIPHER * EVP_CIPHER_CTX_get0_cipher(const EVP_CIPHER_CTX * ctx);

c_proto int EVP_CIPHER_CTX_get_iv_length(const EVP_CIPHER_CTX * ctx);

c_proto int EVP_MD_CTX_ctrl(EVP_MD_CTX * ctx, int cmd, int p1, void * p2);

c_proto EVP_MD_CTX * EVP_MD_CTX_new(void);

c_proto void EVP_MD_CTX_free(EVP_MD_CTX * ctx);

c_proto int EVP_MD_CTX_copy(EVP_MD_CTX * out, const EVP_MD_CTX * in);

c_proto int EVP_CipherInit_ex(EVP_CIPHER_CTX * ctx, const EVP_CIPHER * cipher, ENGINE * impl, const unsigned char * key, const unsigned char * iv, int enc);

c_proto int EVP_CipherUpdate(EVP_CIPHER_CTX * ctx, unsigned char * out, int * outl, const unsigned char * in, int inl);

c_proto int EVP_DigestSignInit_ex(EVP_MD_CTX * ctx, EVP_PKEY_CTX * * pctx, const char * mdname, OSSL_LIB_CTX * libctx, const char * props, EVP_PKEY * pkey, const OSSL_PARAM * params);

c_proto int EVP_DigestSignUpdate(EVP_MD_CTX * ctx, const void * data, size_t dsize);

c_proto int EVP_DigestSignFinal(EVP_MD_CTX * ctx, unsigned char * sigret, size_t * siglen);

c_proto EVP_CIPHER_CTX * EVP_CIPHER_CTX_new(void);

c_proto int EVP_CIPHER_CTX_ctrl(EVP_CIPHER_CTX * ctx, int type, int arg, void * ptr);

c_proto int EVP_CIPHER_CTX_get_params(EVP_CIPHER_CTX * ctx, OSSL_PARAM * params);

c_proto void EVP_PKEY_free(EVP_PKEY * pkey);

c_proto int EVP_PKEY_CTX_set_params(EVP_PKEY_CTX * ctx, const OSSL_PARAM * params);

c_proto EVP_PKEY * EVP_PKEY_new_mac_key(int type, ENGINE * e, const unsigned char * key, int keylen);

c_proto EVP_PKEY * EVP_PKEY_new_raw_private_key_ex(OSSL_LIB_CTX * libctx, const char * keytype, const char * propq, const unsigned char * priv, size_t len);

c_global extern const char *const OSSL_CIPHER_PARAM_tls_mac;

c_global extern const char *const OSSL_MAC_PARAM_properties;

c_global extern const char *const OSSL_MAC_PARAM_tls_data_size;

c_proto int RAND_bytes_ex(OSSL_LIB_CTX * ctx, unsigned char * buf, size_t num, unsigned int strength);

c_proto COMP_CTX * COMP_CTX_new(COMP_METHOD * meth);

c_struct buf_mem_st {
  size_t length;
  char * data;
  size_t max;
  unsigned long flags;
};

c_proto size_t BUF_MEM_grow(BUF_MEM * str, size_t len);

c_proto char ssl3_cbc_record_digest_supported(const EVP_MD_CTX * ctx);

c_proto void ERR_new(void);

c_proto void ERR_set_debug(const char * file, int line, const char * func);

c_proto void ERR_set_error(int lib, int reason, const char * fmt, ...);

c_fwd struct ossl_record_layer_st;

c_typedef struct ossl_record_layer_st OSSL_RECORD_LAYER;

c_struct ossl_record_template_st {
  unsigned char type;
  unsigned int version;
  uint64_t sequence_number;
  uint64_t epoch;
  const unsigned char * buf;
  size_t buflen;
};

c_typedef struct ossl_record_template_st OSSL_RECORD_TEMPLATE;

c_pp "__attribute__((unused))"
c_fn static inline size_t ossl_quic_vlint_encode_len(uint64_t v) {
  if (v < 64)
    return 1;
  if (v < 16384)
    return 2;
  if (v < 1073741824)
    return 4;
  if (v <= (((uint64_t)1 << 62) - 1))
    return 8;
  return 0;
}

c_proto void ossl_quic_vlint_encode_n(unsigned char * buf, uint64_t v, int n);

c_fwd struct wpacket_sub;

c_typedef struct wpacket_sub WPACKET_SUB;

c_struct wpacket_sub {
  WPACKET_SUB * parent;
  size_t packet_len;
  size_t lenbytes;
  size_t pwritten;
  unsigned int flags;
};

c_fwd struct wpacket_st;

c_typedef struct wpacket_st WPACKET;

c_struct wpacket_st {
  BUF_MEM * buf;
  unsigned char * staticbuf;
  size_t curr;
  size_t written;
  size_t maxsize;
  WPACKET_SUB * subs;
  WPACKET_SUB inline_subs[6];
  unsigned int nsubs;
  unsigned int endfirst : 1;
};

c_pp "__attribute__((unused))"
c_fn static inline size_t maxmaxsize(size_t lenbytes) {
  if (lenbytes >= (sizeof(size_t)) || lenbytes == 0)
    return (18446744073709551615UL);
  return ((size_t)1 << (lenbytes * 8)) - 1 + lenbytes;
}

c_pp "__attribute__((unused))"
c_fn static inline WPACKET_SUB * wpacket_sub_new(WPACKET * pkt) {
  WPACKET_SUB * sub;
  uint32_t idx;
  if (pkt->nsubs != 0) {
    idx = __builtin_ffs(pkt->nsubs) - 1;
    pkt->nsubs &= (~(1 << idx));
    sub = &pkt->inline_subs[idx];
    memset(sub, 0, (sizeof((*sub))));
    sub->flags = 8;
  } else {
    sub = CRYPTO_zalloc((sizeof((*sub))), "include/internal/packet_inline.h", 143);
    if (sub == ((void *)0))
      return ((void *)0);
  }
  return sub;
}

c_pp "__attribute__((unused))"
c_fn static inline void wpacket_sub_free(WPACKET * pkt, WPACKET_SUB * sub) {
  if (sub == ((void *)0))
    return;
  if (sub->flags & 8) {
    uintptr_t idx = ((uintptr_t)sub - (uintptr_t)pkt->inline_subs) / (sizeof(WPACKET_SUB));
    pkt->nsubs |= (1 << idx);
    return;
  }
  CRYPTO_free(sub, "include/internal/packet_inline.h", 160);
}

c_pp "__attribute__((unused))"
c_fn static inline unsigned char * WPACKET_get_curr_int(WPACKET * pkt) {
  unsigned char * buf = (((pkt)->staticbuf != ((void *)0)) ? (pkt)->staticbuf : ((pkt)->buf != ((void *)0) ? (unsigned char *)(pkt)->buf->data : ((void *)0)));
  if (buf == ((void *)0))
    return ((void *)0);
  if (pkt->endfirst)
    return buf + pkt->maxsize - pkt->curr;
  return buf + pkt->curr;
}

c_pp "__attribute__((unused))"
c_fn static inline int WPACKET_reserve_bytes_int(WPACKET * pkt, size_t len, unsigned char * * allocbytes) {
  if (!__builtin_expect(!!((pkt->subs != ((void *)0) && len != 0) != 0), 1))
    return 0;
  if (pkt->maxsize - pkt->written < len)
    return 0;
  if (pkt->buf != ((void *)0) && (pkt->buf->length - pkt->written < len)) {
    size_t newlen;
    size_t reflen;
    reflen = (len > pkt->buf->length) ? len : pkt->buf->length;
    if (reflen > (18446744073709551615UL) / 2) {
      newlen = (18446744073709551615UL);
    } else {
      newlen = reflen * 2;
      if (newlen < 256)
        newlen = 256;
    }
    if (BUF_MEM_grow(pkt->buf, newlen) == 0)
      return 0;
  }
  if (allocbytes != ((void *)0)) {
    *allocbytes = WPACKET_get_curr_int(pkt);
    if (pkt->endfirst && *allocbytes != ((void *)0))
      *allocbytes -= len;
  }
  return 1;
}

c_pp "__attribute__((unused))"
c_fn static inline int WPACKET_allocate_bytes_int(WPACKET * pkt, size_t len, unsigned char * * allocbytes) {
  if (!WPACKET_reserve_bytes_int(pkt, len, allocbytes))
    return 0;
  pkt->written += len;
  pkt->curr += len;
  return 1;
}

c_pp "__attribute__((unused))"
c_fn static inline int wpacket_intern_init_len(WPACKET * pkt, size_t lenbytes) {
  unsigned char * lenchars;
  pkt->curr = 0;
  pkt->written = 0;
  pkt->nsubs = (1 << 6) - 1;
  if ((pkt->subs = wpacket_sub_new(pkt)) == ((void *)0))
    return 0;
  if (lenbytes == 0)
    return 1;
  pkt->subs->pwritten = lenbytes;
  pkt->subs->lenbytes = lenbytes;
  if (!WPACKET_allocate_bytes_int(pkt, lenbytes, &lenchars)) {
    wpacket_sub_free(pkt, pkt->subs);
    pkt->subs = ((void *)0);
    return 0;
  }
  pkt->subs->packet_len = 0;
  return 1;
}

c_pp "__attribute__((unused))"
c_fn static inline int WPACKET_init_static_len_int(WPACKET * pkt, unsigned char * buf, size_t len, size_t lenbytes) {
  size_t max = maxmaxsize(lenbytes);
  pkt->staticbuf = buf;
  pkt->buf = ((void *)0);
  pkt->maxsize = (max < len) ? max : len;
  pkt->endfirst = 0;
  pkt->subs = ((void *)0);
  if (!__builtin_expect(!!((buf != ((void *)0) && len > 0) != 0), 1))
    return 0;
  return wpacket_intern_init_len(pkt, lenbytes);
}

c_pp "__attribute__((unused))"
c_fn static inline int put_quic_value(unsigned char * data, size_t value, size_t len) {
  if (data == ((void *)0))
    return 1;
  if (ossl_quic_vlint_encode_len(value) > len)
    return 0;
  ossl_quic_vlint_encode_n(data, value, (int)len);
  return 1;
}

c_pp "__attribute__((unused))"
c_fn static inline int put_value(unsigned char * data, uint64_t value, size_t len) {
  if (data == ((void *)0))
    return 1;
  for (data += len - 1; len > 0; len.-) {
    *data = (unsigned char)(value & 255);
    data.-;
    value >>= 8;
  }
  if (value > 0)
    return 0;
  return 1;
}

c_pp "__attribute__((unused))"
c_fn static inline int WPACKET_put_bytes___int(WPACKET * pkt, uint64_t val, size_t size) {
  unsigned char * data;
  if (!__builtin_expect(!!((size <= (sizeof(uint64_t))) != 0), 1) || !WPACKET_allocate_bytes_int(pkt, size, &data) || !put_value(data, val, size))
    return 0;
  return 1;
}

c_pp "__attribute__((unused))"
c_fn static inline int wpacket_intern_close(WPACKET * pkt, WPACKET_SUB * sub, int doclose) {
  size_t packlen = pkt->written - sub->pwritten;
  if (packlen == 0 && (sub->flags & 1) != 0)
    return 0;
  if (packlen == 0 && sub->flags & 2) {
    if (!doclose)
      return 0;
    if ((pkt->curr - sub->lenbytes) == sub->packet_len) {
      pkt->written -= sub->lenbytes;
      pkt->curr -= sub->lenbytes;
    }
    sub->packet_len = 0;
    sub->lenbytes = 0;
  }
  if (sub->lenbytes > 0) {
    unsigned char * buf = (((pkt)->staticbuf != ((void *)0)) ? (pkt)->staticbuf : ((pkt)->buf != ((void *)0) ? (unsigned char *)(pkt)->buf->data : ((void *)0)));
    if (buf != ((void *)0)) {
      if ((sub->flags & 4) == 0) {
        if (!put_value(&buf[sub->packet_len], packlen, sub->lenbytes))
          return 0;
      } else {
        if (!put_quic_value(&buf[sub->packet_len], packlen, sub->lenbytes))
          return 0;
      }
    }
  } else
    if (pkt->endfirst && sub->parent != ((void *)0) && (packlen != 0 || (sub->flags & 2) == 0)) {
      size_t tmplen = packlen;
      size_t numlenbytes = 1;
      while ((tmplen = tmplen >> 8) > 0)
        numlenbytes++;
      if (!WPACKET_put_bytes___int(pkt, packlen, numlenbytes))
        return 0;
      if (packlen > 127) {
        numlenbytes |= 128;
        if (!WPACKET_put_bytes___int(pkt, numlenbytes, 1))
          return 0;
      }
    }
  if (doclose) {
    pkt->subs = sub->parent;
    wpacket_sub_free(pkt, sub);
  }
  return 1;
}

c_pp "__attribute__((unused))"
c_fn static inline int WPACKET_finish_int(WPACKET * pkt) {
  int ret;
  if (pkt->subs == ((void *)0) || pkt->subs->parent != ((void *)0))
    return 0;
  ret = wpacket_intern_close(pkt, pkt->subs, 1);
  if (ret) {
    wpacket_sub_free(pkt, pkt->subs);
    pkt->subs = ((void *)0);
  }
  return ret;
}

c_pp "__attribute__((unused))"
c_fn static inline int WPACKET_get_total_written_int(WPACKET * pkt, size_t * written) {
  if (!__builtin_expect(!!((written != ((void *)0)) != 0), 1))
    return 0;
  *written = pkt->written;
  return 1;
}

c_pp "__attribute__((unused))"
c_fn static inline void WPACKET_cleanup_int(WPACKET * pkt) {
  WPACKET_SUB * sub;
  WPACKET_SUB * parent;
  for (sub = pkt->subs; sub != ((void *)0); sub = parent) {
    parent = sub->parent;
    wpacket_sub_free(pkt, sub);
  }
  pkt->subs = ((void *)0);
}

c_fn static inline int WPACKET_init_static_len(WPACKET * pkt, unsigned char * buf, size_t len, size_t lenbytes) {
  return WPACKET_init_static_len_int(pkt, buf, len, lenbytes);
}

c_fn static inline int WPACKET_finish(WPACKET * pkt) {
  return WPACKET_finish_int(pkt);
}

c_fn static inline int WPACKET_allocate_bytes(WPACKET * pkt, size_t len, unsigned char * * allocbytes) {
  return WPACKET_allocate_bytes_int(pkt, len, allocbytes);
}

c_fn static inline int WPACKET_put_bytes__(WPACKET * pkt, uint64_t val, size_t bytes) {
  return WPACKET_put_bytes___int(pkt, val, bytes);
}

c_fn static inline int WPACKET_get_total_written(WPACKET * pkt, size_t * written) {
  return WPACKET_get_total_written_int(pkt, written);
}

c_fn static inline void WPACKET_cleanup(WPACKET * pkt) {
  WPACKET_cleanup_int(pkt);
}

c_typedef_fn int OSSL_FUNC_rlayer_skip_early_data_fn(void *);

c_typedef_fn void OSSL_FUNC_rlayer_msg_callback_fn(int, int, int, const void *, size_t, void *);

c_typedef_fn int OSSL_FUNC_rlayer_security_fn(void *, int, int, int, void *);

c_typedef_fn size_t OSSL_FUNC_rlayer_padding_fn(void *, int, size_t);

c_typedef_fn int OSSL_FUNC_rlayer_get_urxe_packet_fn(void *, unsigned char * *, size_t *, void * *);

c_typedef_fn void OSSL_FUNC_rlayer_release_urxe_packet_fn(void *, void *);

c_typedef_fn int OSSL_FUNC_rlayer_block_for_write_fn(void *);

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

c_fwd struct pqueue_st;

c_typedef struct pqueue_st pqueue;

c_fwd struct pitem_st;

c_typedef struct pitem_st pitem;

c_struct pqueue_st {
  pitem * items;
  size_t count;
};

c_struct pitem_st {
  unsigned char priority[8];
  void * data;
  pitem * next;
};

c_struct dtls_bitmap_st {
  uint64_t map;
  uint64_t max_seq_num;
};

c_typedef struct dtls_bitmap_st DTLS_BITMAP;

c_struct tls_buffer_st {
  unsigned char * buf;
  size_t default_len;
  size_t len;
  size_t offset;
  size_t left;
  int app_buffer;
  int type;
};

c_typedef struct tls_buffer_st TLS_BUFFER;

c_struct tls_rl_record_st {
  int rec_version;
  int type;
  size_t length;
  size_t orig_len;
  size_t off;
  unsigned char * data;
  unsigned char * input;
  unsigned char * comp;
  uint64_t epoch;
  uint64_t seq_num;
};

c_typedef struct tls_rl_record_st TLS_RL_RECORD;

c_struct record_functions_st {
  int (*set_crypto_state)(OSSL_RECORD_LAYER *, int, unsigned char *, unsigned char *, size_t, unsigned char *, size_t, unsigned char *, size_t, const EVP_CIPHER *, const EVP_CIPHER *, size_t, int, const EVP_MD *, COMP_METHOD *);
  int (*cipher)(OSSL_RECORD_LAYER *, TLS_RL_RECORD *, size_t, int, unsigned char * *, size_t);
  int (*mac)(OSSL_RECORD_LAYER *, TLS_RL_RECORD *, unsigned char *, int);
  int (*set_protocol_version)(OSSL_RECORD_LAYER *, int);
  int (*read_n)(OSSL_RECORD_LAYER *, size_t, size_t, int, int, size_t *);
  int (*get_more_records)(OSSL_RECORD_LAYER *);
  int (*validate_record_header)(OSSL_RECORD_LAYER *, TLS_RL_RECORD *);
  int (*post_process_record)(OSSL_RECORD_LAYER *, TLS_RL_RECORD *);
  size_t (*get_max_records)(OSSL_RECORD_LAYER *, uint8_t, size_t, size_t, size_t *);
  int (*write_records)(OSSL_RECORD_LAYER *, OSSL_RECORD_TEMPLATE *, size_t);
  int (*allocate_write_buffers)(OSSL_RECORD_LAYER *, OSSL_RECORD_TEMPLATE *, size_t, size_t *);
  int (*initialise_write_packets)(OSSL_RECORD_LAYER *, OSSL_RECORD_TEMPLATE *, size_t, OSSL_RECORD_TEMPLATE *, WPACKET *, TLS_BUFFER *, size_t *);
  uint8_t (*get_record_type)(OSSL_RECORD_LAYER *, OSSL_RECORD_TEMPLATE *);
  int (*prepare_record_header)(OSSL_RECORD_LAYER *, WPACKET *, OSSL_RECORD_TEMPLATE *, uint8_t, unsigned char * *);
  int (*add_record_padding)(OSSL_RECORD_LAYER *, OSSL_RECORD_TEMPLATE *, WPACKET *, TLS_RL_RECORD *);
  int (*prepare_for_encryption)(OSSL_RECORD_LAYER *, size_t, WPACKET *, TLS_RL_RECORD *);
  int (*post_encryption_processing)(OSSL_RECORD_LAYER *, size_t, OSSL_RECORD_TEMPLATE *, WPACKET *, TLS_RL_RECORD *);
  int (*prepare_write_bio)(OSSL_RECORD_LAYER *, int);
};

c_struct ossl_record_layer_st {
  OSSL_LIB_CTX * libctx;
  const char * propq;
  int isdtls;
  int version;
  int role;
  int direction;
  int level;
  const EVP_MD * md;
  uint64_t epoch;
  BIO * prev;
  BIO * bio;
  BIO * next;
  uint64_t options;
  uint32_t mode;
  TLS_BUFFER wbuf[33];
  size_t nextwbuf;
  size_t numwpipes;
  TLS_BUFFER rbuf;
  TLS_RL_RECORD rrec[32];
  size_t num_recs;
  size_t curr_rec;
  size_t num_released;
  int rstate;
  unsigned char * packet;
  size_t packet_length;
  uint64_t sequence;
  int alert;
  int read_ahead;
  size_t empty_record_count;
  int need_empty_fragments;
  EVP_CIPHER_CTX * enc_ctx;
  EVP_CIPHER_CTX * sn_enc_ctx;
  EVP_MAC_CTX * mac_ctx;
  size_t eivlen;
  EVP_MD_CTX * md_ctx;
  COMP_CTX * compctx;
  int is_first_handshake;
  unsigned int max_frag_len;
  uint32_t max_early_data;
  size_t early_data_count;
  size_t block_padding;
  size_t hs_padding;
  int use_etm;
  int stream_mac;
  int tlstree;
  unsigned char * iv;
  unsigned char * nonce;
  int allow_plain_alerts;
  unsigned int is_first_record;
  size_t taglen;
  pqueue unprocessed_rcds;
  DTLS_BITMAP bitmap;
  OSSL_RECORD_LAYER * prev_epoch_rl;
  size_t curr_mtu;
  BIO_ADDR peer;
  unsigned int use_urxe : 1;
  int in_init;
  int dtls13_epoch_1_seq;
  int dtls13_epoch_2_seq;
  void * cbarg;
  OSSL_FUNC_rlayer_skip_early_data_fn * skip_early_data;
  OSSL_FUNC_rlayer_msg_callback_fn * msg_callback;
  OSSL_FUNC_rlayer_security_fn * security;
  OSSL_FUNC_rlayer_padding_fn * padding;
  OSSL_FUNC_rlayer_get_urxe_packet_fn * get_urxe_packet;
  OSSL_FUNC_rlayer_release_urxe_packet_fn * release_urxe_packet;
  OSSL_FUNC_rlayer_block_for_write_fn * block_for_write;
  size_t max_pipelines;
  const struct record_functions_st * funcs;
};

c_proto void ossl_rlayer_fatal(OSSL_RECORD_LAYER * rl, int al, int reason, const char * fmt, ...);

c_proto int ossl_set_tls_provider_parameters(OSSL_RECORD_LAYER * rl, EVP_CIPHER_CTX * ctx, const EVP_CIPHER * ciph, const EVP_MD * md);

c_proto int tls_increment_sequence_ctr(OSSL_RECORD_LAYER * rl);

c_proto int tls_default_read_n(OSSL_RECORD_LAYER * rl, size_t n, size_t max, int extend, int clearold, size_t * readbytes);

c_proto int tls_get_more_records(OSSL_RECORD_LAYER * rl);

c_proto int dtls_get_more_records(OSSL_RECORD_LAYER * rl);

c_proto int dtls_prepare_record_header(OSSL_RECORD_LAYER * rl, WPACKET * thispkt, OSSL_RECORD_TEMPLATE * templ, uint8_t rectype, unsigned char * * recdata);

c_proto int dtls_post_encryption_processing(OSSL_RECORD_LAYER * rl, size_t mac_size, OSSL_RECORD_TEMPLATE * thistempl, WPACKET * thispkt, TLS_RL_RECORD * thiswr);

c_proto int tls_default_set_protocol_version(OSSL_RECORD_LAYER * rl, int version);

c_proto int tls_default_validate_record_header(OSSL_RECORD_LAYER * rl, TLS_RL_RECORD * re);

c_proto int tls_default_post_process_record(OSSL_RECORD_LAYER * rl, TLS_RL_RECORD * rec);

c_proto int tls_setup_write_buffer(OSSL_RECORD_LAYER * rl, size_t numwpipes, size_t firstlen, size_t nextlen);

c_proto int tls_write_records_multiblock(OSSL_RECORD_LAYER * rl, OSSL_RECORD_TEMPLATE * templates, size_t numtempl);

c_proto size_t tls_get_max_records_multiblock(OSSL_RECORD_LAYER * rl, uint8_t type, size_t len, size_t maxfrag, size_t * preffrag);

c_proto size_t tls_get_record_body_alignment_offset(OSSL_RECORD_LAYER * rl, const unsigned char * rec);

c_proto int tls_allocate_write_buffers_default(OSSL_RECORD_LAYER * rl, OSSL_RECORD_TEMPLATE * templates, size_t numtempl, size_t * prefix);

c_proto int tls_initialise_write_packets_default(OSSL_RECORD_LAYER * rl, OSSL_RECORD_TEMPLATE * templates, size_t numtempl, OSSL_RECORD_TEMPLATE * prefixtempl, WPACKET * pkt, TLS_BUFFER * bufs, size_t * wpinited);

c_proto int tls1_allocate_write_buffers(OSSL_RECORD_LAYER * rl, OSSL_RECORD_TEMPLATE * templates, size_t numtempl, size_t * prefix);

c_proto int tls1_initialise_write_packets(OSSL_RECORD_LAYER * rl, OSSL_RECORD_TEMPLATE * templates, size_t numtempl, OSSL_RECORD_TEMPLATE * prefixtempl, WPACKET * pkt, TLS_BUFFER * bufs, size_t * wpinited);

c_proto int tls_prepare_record_header_default(OSSL_RECORD_LAYER * rl, WPACKET * thispkt, OSSL_RECORD_TEMPLATE * templ, uint8_t rectype, unsigned char * * recdata);

c_proto int tls_prepare_for_encryption_default(OSSL_RECORD_LAYER * rl, size_t mac_size, WPACKET * thispkt, TLS_RL_RECORD * thiswr);

c_proto int tls_post_encryption_processing_default(OSSL_RECORD_LAYER * rl, size_t mac_size, OSSL_RECORD_TEMPLATE * thistempl, WPACKET * thispkt, TLS_RL_RECORD * thiswr);

c_proto int tls_write_records_default(OSSL_RECORD_LAYER * rl, OSSL_RECORD_TEMPLATE * templates, size_t numtempl);

c_fn static int tls1_set_crypto_state(OSSL_RECORD_LAYER * rl, int level, unsigned char * snkey, unsigned char * key, size_t keylen, unsigned char * iv, size_t ivlen, unsigned char * mackey, size_t mackeylen, const EVP_CIPHER * snciph, const EVP_CIPHER * ciph, size_t taglen, int mactype, const EVP_MD * md, COMP_METHOD * comp) {
  EVP_CIPHER_CTX * ciph_ctx;
  EVP_PKEY * mac_key;
  OSSL_PARAM params[2];
  OSSL_PARAM * p = params;
  int enc = (rl->direction == 1) ? 1 : 0;
  if (level != 3)
    return -2;
  if ((rl->enc_ctx = EVP_CIPHER_CTX_new()) == ((void *)0)) {
    (ERR_new(), ERR_set_debug("ssl/record/methods/tls1_meth.c", 40, __func__), ossl_rlayer_fatal)((rl), (80), ((6 | (2 << 18L))), ((void *)0));
    return -2;
  }
  ciph_ctx = rl->enc_ctx;
  rl->md_ctx = EVP_MD_CTX_new();
  if (rl->md_ctx == ((void *)0)) {
    (ERR_new(), ERR_set_debug("ssl/record/methods/tls1_meth.c", 48, __func__), ossl_rlayer_fatal)((rl), (80), ((259 | ((1 << 18L) | (2 << 18L)))), ((void *)0));
    return -2;
  }
  if (comp != ((void *)0)) {
    rl->compctx = COMP_CTX_new(comp);
    if (rl->compctx == ((void *)0)) {
      (ERR_new(), ERR_set_debug("ssl/record/methods/tls1_meth.c", 55, __func__), ERR_set_error)((20), (142), ((void *)0));
      return -2;
    }
  }
  if ((EVP_CIPHER_get_flags(ciph) & 2097152) == 0) {
    if (mactype == 855) {
      mac_key = EVP_PKEY_new_raw_private_key_ex(rl->libctx, "HMAC", rl->propq, mackey, mackeylen);
    } else {
      mac_key = EVP_PKEY_new_mac_key(mactype, ((void *)0), mackey, (int)mackeylen);
    }
    if (rl->propq != ((void *)0))
      *p++ = OSSL_PARAM_construct_utf8_string(OSSL_MAC_PARAM_properties, (char *)rl->propq, 0);
    *p = OSSL_PARAM_construct_end();
    if (mac_key == ((void *)0) || EVP_DigestSignInit_ex(rl->md_ctx, ((void *)0), EVP_MD_get0_name(md), rl->libctx, rl->propq, mac_key, params) <= 0) {
      EVP_PKEY_free(mac_key);
      (ERR_new(), ERR_set_debug("ssl/record/methods/tls1_meth.c", 96, __func__), ERR_set_error)((20), ((259 | ((1 << 18L) | (2 << 18L)))), ((void *)0));
      return -2;
    }
    EVP_PKEY_free(mac_key);
  }
  if (EVP_CIPHER_get_mode(ciph) == 6) {
    if (!EVP_CipherInit_ex(ciph_ctx, ciph, ((void *)0), key, ((void *)0), enc) || EVP_CIPHER_CTX_ctrl(ciph_ctx, 18, (int)ivlen, iv) <= 0) {
      (ERR_new(), ERR_set_debug("ssl/record/methods/tls1_meth.c", 107, __func__), ERR_set_error)((20), ((259 | ((1 << 18L) | (2 << 18L)))), ((void *)0));
      return -2;
    }
  } else
    if (EVP_CIPHER_get_mode(ciph) == 7) {
      if (!EVP_CipherInit_ex(ciph_ctx, ciph, ((void *)0), ((void *)0), ((void *)0), enc) || EVP_CIPHER_CTX_ctrl(ciph_ctx, 9, 12, ((void *)0)) <= 0 || EVP_CIPHER_CTX_ctrl(ciph_ctx, 17, (int)taglen, ((void *)0)) <= 0 || EVP_CIPHER_CTX_ctrl(ciph_ctx, 18, (int)ivlen, iv) <= 0 || !EVP_CipherInit_ex(ciph_ctx, ((void *)0), ((void *)0), key, ((void *)0), enc)) {
        (ERR_new(), ERR_set_debug("ssl/record/methods/tls1_meth.c", 122, __func__), ERR_set_error)((20), ((259 | ((1 << 18L) | (2 << 18L)))), ((void *)0));
        return -2;
      }
    } else {
      if (!EVP_CipherInit_ex(ciph_ctx, ciph, ((void *)0), key, iv, enc)) {
        (ERR_new(), ERR_set_debug("ssl/record/methods/tls1_meth.c", 127, __func__), ERR_set_error)((20), ((259 | ((1 << 18L) | (2 << 18L)))), ((void *)0));
        return -2;
      }
    }
  if ((EVP_CIPHER_get_flags(ciph) & 2097152) != 0 && mackeylen != 0 && EVP_CIPHER_CTX_ctrl(ciph_ctx, 23, (int)mackeylen, mackey) <= 0) {
    (ERR_new(), ERR_set_debug("ssl/record/methods/tls1_meth.c", 137, __func__), ERR_set_error)((20), ((259 | ((1 << 18L) | (2 << 18L)))), ((void *)0));
    return -2;
  }
  if (EVP_CIPHER_get0_provider(EVP_CIPHER_CTX_get0_cipher(ciph_ctx)) != ((void *)0) && !ossl_set_tls_provider_parameters(rl, ciph_ctx, ciph, md)) {
    return -2;
  }
  if (((rl)->version == 770 || (rl)->version == 771 || (rl)->version == 256 || (rl)->version == 65279 || (rl)->version == 65277)) {
    int mode = EVP_CIPHER_get_mode(EVP_CIPHER_CTX_get0_cipher(ciph_ctx));
    int eivlen = 0;
    if (mode == 2) {
      eivlen = EVP_CIPHER_CTX_get_iv_length(ciph_ctx);
      if (eivlen < 0) {
        (ERR_new(), ERR_set_debug("ssl/record/methods/tls1_meth.c", 155, __func__), ossl_rlayer_fatal)((rl), (80), (274), ((void *)0));
        return -2;
      }
      if (eivlen <= 1)
        eivlen = 0;
    } else
      if (mode == 6) {
        eivlen = 8;
      } else
        if (mode == 7) {
          eivlen = 8;
        }
    rl->eivlen = (size_t)eivlen;
  }
  return 1;
}

c_fn static int setup_record_header(const OSSL_RECORD_LAYER * rl, TLS_RL_RECORD * rec, unsigned char * buf, size_t buflen) {
  WPACKET hdr;
  size_t hdrsize;
  if (buflen < 13)
    return 0;
  if (!WPACKET_init_static_len(&hdr, buf, 13, 0) || (rl->isdtls && !WPACKET_put_bytes__((&hdr), (rl->epoch), 2)) || (rl->isdtls ? !WPACKET_put_bytes__((&hdr), (rl->sequence), 6) : !WPACKET_put_bytes__((&hdr), (rl->sequence), 8)) || !WPACKET_put_bytes__((&hdr), (rec->type), 1) || !WPACKET_put_bytes__((&hdr), (rl->version), 2) || !WPACKET_put_bytes__((&hdr), (rec->length), 2) || !WPACKET_finish(&hdr) || !WPACKET_get_total_written(&hdr, &hdrsize) || hdrsize != 13) {
    WPACKET_cleanup(&hdr);
    return 0;
  }
  return 1;
}

c_fn static int tls1_cipher(OSSL_RECORD_LAYER * rl, TLS_RL_RECORD * recs, size_t n_recs, int sending, unsigned char * * mac, size_t macsize) {
  EVP_CIPHER_CTX * ds;
  size_t reclen[32];
  unsigned char buf[32][13];
  unsigned char * data[32];
  int pad = 0;
  size_t bs;
  size_t ctr;
  const EVP_CIPHER * enc;
  int outlen;
  if (n_recs == 0) {
    (ERR_new(), ERR_set_debug("ssl/record/methods/tls1_meth.c", 222, __func__), ossl_rlayer_fatal)((rl), (80), ((259 | ((1 << 18L) | (2 << 18L)))), ((void *)0));
    return 0;
  }
  if (EVP_MD_CTX_get0_md(rl->md_ctx)) {
    int n = EVP_MD_CTX_get_size_ex(rl->md_ctx);
    if (!__builtin_expect(!!((n >= 0) != 0), 1)) {
      (ERR_new(), ERR_set_debug("ssl/record/methods/tls1_meth.c", 230, __func__), ossl_rlayer_fatal)((rl), (80), ((259 | ((1 << 18L) | (2 << 18L)))), ((void *)0));
      return 0;
    }
  }
  ds = rl->enc_ctx;
  if (!__builtin_expect(!!((rl->enc_ctx != ((void *)0)) != 0), 1)) {
    (ERR_new(), ERR_set_debug("ssl/record/methods/tls1_meth.c", 236, __func__), ossl_rlayer_fatal)((rl), (80), ((259 | ((1 << 18L) | (2 << 18L)))), ((void *)0));
    return 0;
  }
  enc = EVP_CIPHER_CTX_get0_cipher(rl->enc_ctx);
  if (sending) {
    int ivlen;
    if (((rl)->version == 770 || (rl)->version == 771 || (rl)->version == 256 || (rl)->version == 65279 || (rl)->version == 65277) && EVP_CIPHER_get_mode(enc) == 2)
      ivlen = EVP_CIPHER_get_iv_length(enc);
    else
      ivlen = 0;
    if (ivlen > 1) {
      for (ctr = 0; ctr < n_recs; ctr++) {
        if (recs[ctr].data != recs[ctr].input) {
          (ERR_new(), ERR_set_debug("ssl/record/methods/tls1_meth.c", 254, __func__), ossl_rlayer_fatal)((rl), (80), ((259 | ((1 << 18L) | (2 << 18L)))), ((void *)0));
          return 0;
        } else
          if (RAND_bytes_ex(rl->libctx, recs[ctr].input, ivlen, 0) <= 0) {
            (ERR_new(), ERR_set_debug("ssl/record/methods/tls1_meth.c", 259, __func__), ossl_rlayer_fatal)((rl), (80), ((259 | ((1 << 18L) | (2 << 18L)))), ((void *)0));
            return 0;
          }
      }
    }
  }
  if (!__builtin_expect(!!((enc != ((void *)0)) != 0), 1)) {
    (ERR_new(), ERR_set_debug("ssl/record/methods/tls1_meth.c", 266, __func__), ossl_rlayer_fatal)((rl), (80), ((259 | ((1 << 18L) | (2 << 18L)))), ((void *)0));
    return 0;
  }
  bs = EVP_CIPHER_get_block_size(EVP_CIPHER_CTX_get0_cipher(ds));
  if (bs == 0) {
    (ERR_new(), ERR_set_debug("ssl/record/methods/tls1_meth.c", 273, __func__), ossl_rlayer_fatal)((rl), (80), (186), ((void *)0));
    return 0;
  }
  if (n_recs > 1) {
    if ((EVP_CIPHER_get_flags(EVP_CIPHER_CTX_get0_cipher(ds)) & 8388608) == 0) {
      (ERR_new(), ERR_set_debug("ssl/record/methods/tls1_meth.c", 285, __func__), ossl_rlayer_fatal)((rl), (80), (406), ((void *)0));
      return 0;
    }
  }
  for (ctr = 0; ctr < n_recs; ctr++) {
    reclen[ctr] = recs[ctr].length;
    if ((EVP_CIPHER_get_flags(EVP_CIPHER_CTX_get0_cipher(ds)) & 2097152) != 0) {
      if (!sending && reclen[ctr] < rl->eivlen + rl->taglen)
        return 0;
      if (!setup_record_header(rl, &recs[ctr], buf[ctr], (sizeof((buf[ctr]))))) {
        (ERR_new(), ERR_set_debug("ssl/record/methods/tls1_meth.c", 305, __func__), ossl_rlayer_fatal)((rl), (80), ((259 | ((1 << 18L) | (2 << 18L)))), ((void *)0));
        return 0;
      }
      if (!rl->isdtls && !tls_increment_sequence_ctr(rl)) {
        return 0;
      }
      pad = EVP_CIPHER_CTX_ctrl(ds, 22, 13, buf[ctr]);
      if (pad <= 0) {
        (ERR_new(), ERR_set_debug("ssl/record/methods/tls1_meth.c", 317, __func__), ossl_rlayer_fatal)((rl), (80), ((259 | ((1 << 18L) | (2 << 18L)))), ((void *)0));
        return 0;
      }
      if (sending) {
        reclen[ctr] += pad;
        recs[ctr].length += pad;
      }
    }
    if (!sending) {
      if (reclen[ctr] == 0 || reclen[ctr] % bs != 0) {
        return 0;
      }
    }
  }
  if (n_recs > 1) {
    for (ctr = 0; ctr < n_recs; ctr++)
      data[ctr] = recs[ctr].data;
    if (EVP_CIPHER_CTX_ctrl(ds, 34, (int)n_recs, data) <= 0) {
      (ERR_new(), ERR_set_debug("ssl/record/methods/tls1_meth.c", 342, __func__), ossl_rlayer_fatal)((rl), (80), (406), ((void *)0));
      return 0;
    }
    for (ctr = 0; ctr < n_recs; ctr++)
      data[ctr] = recs[ctr].input;
    if (EVP_CIPHER_CTX_ctrl(ds, 35, (int)n_recs, data) <= 0 || EVP_CIPHER_CTX_ctrl(ds, 36, (int)n_recs, reclen) <= 0) {
      (ERR_new(), ERR_set_debug("ssl/record/methods/tls1_meth.c", 355, __func__), ossl_rlayer_fatal)((rl), (80), (406), ((void *)0));
      return 0;
    }
  }
  if (!rl->isdtls && rl->tlstree) {
    int decrement_seq = 0;
    unsigned char recseq[8];
    unsigned char * p_recseq = recseq;
    (*((p_recseq)++) = (unsigned char)(((rl->sequence) >> 56) & 255), *((p_recseq)++) = (unsigned char)(((rl->sequence) >> 48) & 255), *((p_recseq)++) = (unsigned char)(((rl->sequence) >> 40) & 255), *((p_recseq)++) = (unsigned char)(((rl->sequence) >> 32) & 255), *((p_recseq)++) = (unsigned char)(((rl->sequence) >> 24) & 255), *((p_recseq)++) = (unsigned char)(((rl->sequence) >> 16) & 255), *((p_recseq)++) = (unsigned char)(((rl->sequence) >> 8) & 255), *((p_recseq)++) = (unsigned char)(((rl->sequence)) & 255));
    if (sending && !rl->use_etm)
      decrement_seq = 1;
    if (EVP_CIPHER_CTX_ctrl(ds, 42, decrement_seq, recseq) <= 0) {
      (ERR_new(), ERR_set_debug("ssl/record/methods/tls1_meth.c", 375, __func__), ossl_rlayer_fatal)((rl), (80), ((259 | ((1 << 18L) | (2 << 18L)))), ((void *)0));
      return 0;
    }
  }
  if (n_recs > 1) {
    (ERR_new(), ERR_set_debug("ssl/record/methods/tls1_meth.c", 382, __func__), ossl_rlayer_fatal)((rl), (80), ((259 | ((1 << 18L) | (2 << 18L)))), ((void *)0));
    return 0;
  }
  if (!EVP_CipherUpdate(ds, recs[0].data, &outlen, recs[0].input, (int)reclen[0]))
    return 0;
  recs[0].length = outlen;
  if (!sending) {
    if (EVP_CIPHER_get_mode(enc) == 6) {
      recs[0].data += 8;
      recs[0].input += 8;
    } else
      if (EVP_CIPHER_get_mode(enc) == 7) {
        recs[0].data += 8;
        recs[0].input += 8;
      } else
        if (bs != 1 && ((rl)->version == 770 || (rl)->version == 771 || (rl)->version == 256 || (rl)->version == 65279 || (rl)->version == 65277)) {
          recs[0].data += bs;
          recs[0].input += bs;
          recs[0].orig_len -= bs;
        }
    if (mac != ((void *)0)) {
      OSSL_PARAM params[2];
      OSSL_PARAM * p = params;
      *p++ = OSSL_PARAM_construct_octet_ptr(OSSL_CIPHER_PARAM_tls_mac, (void * *)mac, macsize);
      *p = OSSL_PARAM_construct_end();
      if (!EVP_CIPHER_CTX_get_params(ds, params)) {
        (ERR_new(), ERR_set_debug("ssl/record/methods/tls1_meth.c", 421, __func__), ossl_rlayer_fatal)((rl), (80), ((259 | ((1 << 18L) | (2 << 18L)))), ((void *)0));
        return 0;
      }
    }
  }
  return 1;
}

c_fn static int tls1_mac(OSSL_RECORD_LAYER * rl, TLS_RL_RECORD * rec, unsigned char * md, int sending) {
  unsigned char seq[8];
  unsigned char * p_seq = seq;
  EVP_MD_CTX * hash;
  size_t md_size;
  EVP_MD_CTX * hmac = ((void *)0);
  EVP_MD_CTX * mac_ctx;
  EVP_PKEY_CTX * pkctx;
  unsigned char header[13];
  int t;
  int ret = 0;
  hash = rl->md_ctx;
  (*((p_seq)++) = (unsigned char)(((rl->sequence) >> 56) & 255), *((p_seq)++) = (unsigned char)(((rl->sequence) >> 48) & 255), *((p_seq)++) = (unsigned char)(((rl->sequence) >> 40) & 255), *((p_seq)++) = (unsigned char)(((rl->sequence) >> 32) & 255), *((p_seq)++) = (unsigned char)(((rl->sequence) >> 24) & 255), *((p_seq)++) = (unsigned char)(((rl->sequence) >> 16) & 255), *((p_seq)++) = (unsigned char)(((rl->sequence) >> 8) & 255), *((p_seq)++) = (unsigned char)(((rl->sequence)) & 255));
  t = EVP_MD_CTX_get_size_ex(hash);
  if (!__builtin_expect(!!((t >= 0) != 0), 1))
    return 0;
  md_size = t;
  if (rl->stream_mac) {
    mac_ctx = hash;
  } else {
    hmac = EVP_MD_CTX_new();
    if (hmac == ((void *)0) || !EVP_MD_CTX_copy(hmac, hash)) {
      goto end;
    }
    mac_ctx = hmac;
  }
  if (!rl->isdtls && rl->tlstree && EVP_MD_CTX_ctrl(mac_ctx, 4, 0, seq) <= 0)
    goto end;
  if (!setup_record_header(rl, rec, header, (sizeof((header)))))
    goto end;
  if (!sending && !rl->use_etm && EVP_CIPHER_get_mode(EVP_CIPHER_CTX_get0_cipher(rl->enc_ctx)) == 2 && ssl3_cbc_record_digest_supported(mac_ctx)) {
    OSSL_PARAM tls_hmac_params[2];
    OSSL_PARAM * p = tls_hmac_params;
    *p++ = OSSL_PARAM_construct_size_t(OSSL_MAC_PARAM_tls_data_size, &rec->orig_len);
    *p++ = OSSL_PARAM_construct_end();
    pkctx = EVP_MD_CTX_get_pkey_ctx(mac_ctx);
    if (pkctx == ((void *)0)) {
      (ERR_new(), ERR_set_debug("ssl/record/methods/tls1_meth.c", 479, __func__), ossl_rlayer_fatal)((rl), (80), ((259 | ((1 << 18L) | (2 << 18L)))), ((void *)0));
      goto end;
    }
    if (!EVP_PKEY_CTX_set_params(pkctx, tls_hmac_params))
      goto end;
  }
  if (EVP_DigestSignUpdate(mac_ctx, header, (sizeof((header)))) <= 0 || EVP_DigestSignUpdate(mac_ctx, rec->input, rec->length) <= 0 || EVP_DigestSignFinal(mac_ctx, md, &md_size) <= 0)
    goto end;
  do {
    BIO * trc_out = ((void *)0);
    if (0) {
      BIO_printf(trc_out, "seq:\x0a");
      BIO_dump_indent(trc_out, seq, 8, 4);
      BIO_printf(trc_out, "rec:\x0a");
      BIO_dump_indent(trc_out, rec->data, (int)rec->length, 4);
    }
  } while (0);
  if (!rl->isdtls && !tls_increment_sequence_ctr(rl)) {
    goto end;
  }
  do {
    BIO * trc_out = ((void *)0);
    if (0) {
      BIO_printf(trc_out, "md:\x0a");
      BIO_dump_indent(trc_out, md, (int)md_size, 4);
    }
  } while (0);
  ret = 1;
  end:
  EVP_MD_CTX_free(hmac);
  return ret;
}

c_fn int tls1_allocate_write_buffers(OSSL_RECORD_LAYER * rl, OSSL_RECORD_TEMPLATE * templates, size_t numtempl, size_t * prefix) {
  *prefix = rl->need_empty_fragments && templates[0].type == 23;
  if (!tls_setup_write_buffer(rl, numtempl + *prefix, *prefix ? ((8 - 1) + (16 + 64) + 5 + 1024) : 0, 0)) {
    return 0;
  }
  return 1;
}

c_fn int tls1_initialise_write_packets(OSSL_RECORD_LAYER * rl, OSSL_RECORD_TEMPLATE * templates, size_t numtempl, OSSL_RECORD_TEMPLATE * prefixtempl, WPACKET * pkt, TLS_BUFFER * bufs, size_t * wpinited) {
  size_t align = 0;
  TLS_BUFFER * wb;
  size_t prefix;
  prefix = rl->need_empty_fragments && templates[0].type == 23;
  if (prefix) {
    prefixtempl->buf = ((void *)0);
    prefixtempl->version = templates[0].version;
    prefixtempl->buflen = 0;
    prefixtempl->type = 23;
    wb = &bufs[0];
    align = tls_get_record_body_alignment_offset(rl, ((wb)->buf));
    ((wb)->offset = (align));
    if (!WPACKET_init_static_len(&pkt[0], ((wb)->buf), ((wb)->len), 0)) {
      (ERR_new(), ERR_set_debug("ssl/record/methods/tls1_meth.c", 593, __func__), ossl_rlayer_fatal)((rl), (80), ((259 | ((1 << 18L) | (2 << 18L)))), ((void *)0));
      return 0;
    }
    *wpinited = 1;
    if (!WPACKET_allocate_bytes(&pkt[0], align, ((void *)0))) {
      (ERR_new(), ERR_set_debug("ssl/record/methods/tls1_meth.c", 598, __func__), ossl_rlayer_fatal)((rl), (80), ((259 | ((1 << 18L) | (2 << 18L)))), ((void *)0));
      return 0;
    }
  }
  return tls_initialise_write_packets_default(rl, templates, numtempl, ((void *)0), pkt + prefix, bufs + prefix, wpinited);
}

c_global const struct record_functions_st tls_1_funcs = {
  tls1_set_crypto_state, tls1_cipher, tls1_mac, tls_default_set_protocol_version, tls_default_read_n, tls_get_more_records, tls_default_validate_record_header, tls_default_post_process_record,
  tls_get_max_records_multiblock, tls_write_records_multiblock, tls1_allocate_write_buffers, tls1_initialise_write_packets, ((void *)0), tls_prepare_record_header_default, ((void *)0), tls_prepare_for_encryption_default,
  tls_post_encryption_processing_default, ((void *)0)
};

c_global const struct record_functions_st dtls_1_funcs = {
  tls1_set_crypto_state, tls1_cipher, tls1_mac, tls_default_set_protocol_version, tls_default_read_n, dtls_get_more_records, ((void *)0), ((void *)0),
  ((void *)0), tls_write_records_default, tls_allocate_write_buffers_default, tls_initialise_write_packets_default, ((void *)0), dtls_prepare_record_header, ((void *)0), tls_prepare_for_encryption_default,
  dtls_post_encryption_processing, ((void *)0)
};

c_tu_end sourceTU

end OpenSSL.SslRecordMethods.Tls1Meth
