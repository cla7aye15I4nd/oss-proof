import C99.DSL

set_option maxRecDepth 2000000
set_option maxHeartbeats 0

namespace OpenSSL.CryptoSlhDsa.SlhDsa

open C99

c_tu_begin sourceTU "crypto/slh_dsa/slh_dsa.c"


c_typedef unsigned long size_t;

c_pp "extern void * memcpy(void *restrict, const void *restrict, size_t) __attribute__((nothrow, nonnull(1, 2)));"
c_proto extern void * memcpy(void * __dest, const void * __src, size_t __n);

c_pp "extern void * memset(void *, int, size_t) __attribute__((nothrow, nonnull(1)));"
c_proto extern void * memset(void * __s, int __c, size_t __n);

c_typedef unsigned char __uint8_t;

c_typedef unsigned int __uint32_t;

c_typedef unsigned long __uint64_t;

c_typedef __uint8_t uint8_t;

c_typedef __uint32_t uint32_t;

c_typedef __uint64_t uint64_t;

c_typedef unsigned long uintptr_t;

c_fwd struct buf_mem_st;

c_typedef struct buf_mem_st BUF_MEM;

c_fwd struct evp_md_st;

c_typedef struct evp_md_st EVP_MD;

c_fwd struct evp_mac_st;

c_typedef struct evp_mac_st EVP_MAC;

c_fwd struct evp_mac_ctx_st;

c_typedef struct evp_mac_ctx_st EVP_MAC_CTX;

c_fwd struct ossl_lib_ctx_st;

c_typedef struct ossl_lib_ctx_st OSSL_LIB_CTX;

c_pp "void * CRYPTO_zalloc(size_t, const char *, int) __attribute__((malloc));"
c_proto void * CRYPTO_zalloc(size_t num, const char * file, int line);

c_proto void CRYPTO_free(void * ptr, const char * file, int line);

c_proto void CRYPTO_clear_free(void * ptr, size_t num, const char * file, int line);

c_proto void OPENSSL_cleanse(void * ptr, size_t len);

c_proto void ERR_new(void);

c_proto void ERR_set_debug(const char * file, int line, const char * func);

c_proto void ERR_set_error(int lib, int reason, const char * fmt, ...);

c_fwd struct slh_dsa_hash_ctx_st;

c_typedef struct slh_dsa_hash_ctx_st SLH_DSA_HASH_CTX;

c_fwd struct slh_dsa_key_st;

c_typedef struct slh_dsa_key_st SLH_DSA_KEY;

c_typedef_fn void OSSL_SLH_ADRS_FUNC_zero(uint8_t *);

c_typedef_fn void OSSL_SLH_ADRS_FUNC_copy(uint8_t *, const uint8_t *);

c_typedef_fn void OSSL_SLH_ADRS_FUNC_copy_keypair_address(uint8_t *, const uint8_t *);

c_typedef_fn void OSSL_SLH_ADRS_FUNC_set_tree_address(uint8_t *, uint64_t);

c_typedef_fn void OSSL_SLH_ADRS_FUNC_set_layer_address(uint8_t *, uint32_t);

c_typedef_fn void OSSL_SLH_ADRS_FUNC_set_type_and_clear(uint8_t *, uint32_t);

c_typedef_fn void OSSL_SLH_ADRS_FUNC_set_keypair_address(uint8_t *, uint32_t);

c_typedef_fn void OSSL_SLH_ADRS_FUNC_set_chain_address(uint8_t *, uint32_t);

c_typedef_fn void OSSL_SLH_ADRS_FUNC_set_tree_height(uint8_t *, uint32_t);

c_typedef_fn void OSSL_SLH_ADRS_FUNC_set_hash_address(uint8_t *, uint32_t);

c_typedef_fn void OSSL_SLH_ADRS_FUNC_set_tree_index(uint8_t *, uint32_t);

c_struct slh_adrs_func_st {
  OSSL_SLH_ADRS_FUNC_set_layer_address * set_layer_address;
  OSSL_SLH_ADRS_FUNC_set_tree_address * set_tree_address;
  OSSL_SLH_ADRS_FUNC_set_type_and_clear * set_type_and_clear;
  OSSL_SLH_ADRS_FUNC_set_keypair_address * set_keypair_address;
  OSSL_SLH_ADRS_FUNC_copy_keypair_address * copy_keypair_address;
  OSSL_SLH_ADRS_FUNC_set_chain_address * set_chain_address;
  OSSL_SLH_ADRS_FUNC_set_tree_height * set_tree_height;
  OSSL_SLH_ADRS_FUNC_set_hash_address * set_hash_address;
  OSSL_SLH_ADRS_FUNC_set_tree_index * set_tree_index;
  OSSL_SLH_ADRS_FUNC_zero * zero;
  OSSL_SLH_ADRS_FUNC_copy * copy;
};

c_typedef struct slh_adrs_func_st SLH_ADRS_FUNC;

c_struct buf_mem_st {
  size_t length;
  char * data;
  size_t max;
  unsigned long flags;
};

c_proto size_t BUF_MEM_grow(BUF_MEM * str, size_t len);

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
c_fn static inline int WPACKET_memcpy_int(WPACKET * pkt, const void * src, size_t len) {
  unsigned char * dest;
  if (len == 0)
    return 1;
  if (!WPACKET_allocate_bytes_int(pkt, len, &dest))
    return 0;
  if (dest != ((void *)0))
    memcpy(dest, src, len);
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

c_typedef struct {
  const unsigned char * curr;
  const unsigned char * msgstart;
  size_t remaining;
} PACKET;

c_fn static inline void packet_forward(PACKET * pkt, size_t len) {
  pkt->curr += len;
  pkt->remaining -= len;
}

c_fn static inline size_t PACKET_remaining(const PACKET * pkt) {
  return pkt->remaining;
}

c_fn static inline int PACKET_buf_init(PACKET * pkt, const unsigned char * buf, size_t len) {
  if (len > (size_t)((18446744073709551615UL) / 2))
    return 0;
  pkt->curr = pkt->msgstart = buf;
  pkt->remaining = len;
  return 1;
}

c_fn static inline int PACKET_peek_bytes(const PACKET * pkt, const unsigned char * * data, size_t len) {
  if (PACKET_remaining(pkt) < len)
    return 0;
  *data = pkt->curr;
  return 1;
}

c_fn static inline int PACKET_get_bytes(PACKET * pkt, const unsigned char * * data, size_t len) {
  if (!PACKET_peek_bytes(pkt, data, len))
    return 0;
  packet_forward(pkt, len);
  return 1;
}

c_fn static inline int WPACKET_init_static_len(WPACKET * pkt, unsigned char * buf, size_t len, size_t lenbytes) {
  return WPACKET_init_static_len_int(pkt, buf, len, lenbytes);
}

c_fn static inline int WPACKET_finish(WPACKET * pkt) {
  return WPACKET_finish_int(pkt);
}

c_fn static inline int WPACKET_put_bytes__(WPACKET * pkt, uint64_t val, size_t bytes) {
  return WPACKET_put_bytes___int(pkt, val, bytes);
}

c_fn static inline int WPACKET_memcpy(WPACKET * pkt, const void * src, size_t len) {
  return WPACKET_memcpy_int(pkt, src, len);
}

c_fn static inline unsigned char * WPACKET_get_curr(WPACKET * pkt) {
  return WPACKET_get_curr_int(pkt);
}

c_fn static inline void WPACKET_cleanup(WPACKET * pkt) {
  WPACKET_cleanup_int(pkt);
}

c_typedef_fn int OSSL_SLH_HASHFUNC_H_MSG(SLH_DSA_HASH_CTX *, const uint8_t *, const uint8_t *, const uint8_t *, const uint8_t *, size_t, uint8_t *, size_t);

c_typedef_fn int OSSL_SLH_HASHFUNC_PRF(SLH_DSA_HASH_CTX *, const uint8_t *, const uint8_t *, const uint8_t *, uint8_t *, size_t);

c_typedef_fn int OSSL_SLH_HASHFUNC_PRF_MSG(SLH_DSA_HASH_CTX *, const uint8_t *, const uint8_t *, const uint8_t *, size_t, WPACKET *);

c_typedef_fn int OSSL_SLH_HASHFUNC_F(SLH_DSA_HASH_CTX *, const uint8_t *, const uint8_t *, const uint8_t *, size_t, uint8_t *, size_t);

c_typedef_fn int OSSL_SLH_HASHFUNC_H(SLH_DSA_HASH_CTX *, const uint8_t *, const uint8_t *, const uint8_t *, const uint8_t *, uint8_t *, size_t);

c_typedef_fn int OSSL_SLH_HASHFUNC_wots_pk_gen(SLH_DSA_HASH_CTX *, const uint8_t *, const uint8_t *, uint8_t *, uint8_t *, size_t);

c_typedef_fn int OSSL_SLH_HASHFUNC_prehash_pk_seed(SLH_DSA_HASH_CTX *, const uint8_t *, size_t);

c_typedef_fn int OSSL_SLH_HASHFUNC_prehash_dup(SLH_DSA_HASH_CTX *, const SLH_DSA_HASH_CTX *);

c_struct slh_hash_func_st {
  OSSL_SLH_HASHFUNC_prehash_pk_seed * prehash_pk_seed;
  OSSL_SLH_HASHFUNC_prehash_dup * prehash_dup;
  OSSL_SLH_HASHFUNC_H_MSG * H_MSG;
  OSSL_SLH_HASHFUNC_PRF * PRF;
  OSSL_SLH_HASHFUNC_PRF_MSG * PRF_MSG;
  OSSL_SLH_HASHFUNC_F * F;
  OSSL_SLH_HASHFUNC_H * H;
  OSSL_SLH_HASHFUNC_F * T;
  OSSL_SLH_HASHFUNC_wots_pk_gen * wots_pk_gen;
};

c_typedef struct slh_hash_func_st SLH_HASH_FUNC;

c_struct slh_dsa_params_st {
  const char * alg;
  int type;
  int is_shake;
  uint32_t n;
  uint32_t h;
  uint32_t d;
  uint32_t hm;
  uint32_t a;
  uint32_t k;
  uint32_t m;
  uint32_t security_category;
  uint32_t pk_len;
  uint32_t sig_len;
  size_t sha2_h_and_t_bound;
};

c_typedef struct slh_dsa_params_st SLH_DSA_PARAMS;

c_struct slh_dsa_hash_ctx_st {
  const SLH_DSA_KEY * key;
  void * shactx;
  void * shactx_pkseed;
  size_t shactx_len;
  void * scratch;
  size_t scratch_len;
  EVP_MAC_CTX * hmac_ctx;
  int hmac_digest_used;
};

c_proto int ossl_slh_ht_sign(SLH_DSA_HASH_CTX * ctx, const uint8_t * msg, const uint8_t * sk_seed, const uint8_t * pk_seed, uint64_t tree_id, uint32_t leaf_id, WPACKET * sig_wpkt);

c_proto int ossl_slh_ht_verify(SLH_DSA_HASH_CTX * ctx, const uint8_t * msg, PACKET * sig_rpkt, const uint8_t * pk_seed, uint64_t tree_id, uint32_t leaf_id, const uint8_t * pk_root);

c_proto int ossl_slh_fors_sign(SLH_DSA_HASH_CTX * ctx, const uint8_t * md, const uint8_t * sk_seed, const uint8_t * pk_seed, uint8_t * adrs, WPACKET * sig_wpkt);

c_proto int ossl_slh_fors_pk_from_sig(SLH_DSA_HASH_CTX * ctx, PACKET * sig_rpkt, const uint8_t * md, const uint8_t * pk_seed, uint8_t * adrs, uint8_t * pk_out, size_t pk_out_len);

c_struct slh_dsa_key_st {
  uint8_t priv[128];
  uint8_t * pub;
  OSSL_LIB_CTX * libctx;
  char * propq;
  int has_priv;
  const SLH_DSA_PARAMS * params;
  const SLH_ADRS_FUNC * adrs_func;
  const SLH_HASH_FUNC * hash_func;
  EVP_MD * md;
  EVP_MD * md_sha512;
  EVP_MAC * hmac;
};

c_proto static int get_tree_ids(PACKET * pkt, const SLH_DSA_PARAMS * params, uint64_t * tree_id, uint32_t * leaf_id);

c_fn static int slh_sign_internal(SLH_DSA_HASH_CTX * hctx, const uint8_t * msg, size_t msg_len, uint8_t * sig, size_t * sig_len, size_t sig_size, const uint8_t * opt_rand) {
  int ret = 0;
  const SLH_DSA_KEY * priv = hctx->key;
  const SLH_DSA_PARAMS * params = priv->params;
  size_t sig_len_expected = params->sig_len;
  uint8_t m_digest[49];
  const uint8_t * md;
  size_t md_len = (((params)->k * (params)->a + 7) >> 3);
  PACKET r_packet;
  PACKET * rpkt = &r_packet;
  uint8_t * r;
  uint8_t * sig_fors;
  WPACKET w_packet;
  WPACKET * wpkt = &w_packet;
  const uint8_t * pk_seed;
  const uint8_t * sk_seed;
  uint8_t pk_fors[32];
  uint64_t tree_id;
  uint32_t leaf_id;
  uint8_t adrs[32];
  const SLH_HASH_FUNC * hashf = priv->hash_func;
  const SLH_ADRS_FUNC * adrsf = priv->adrs_func;
  if (sig == ((void *)0)) {
    *sig_len = sig_len_expected;
    return 1;
  }
  if (sig_size < sig_len_expected) {
    (ERR_new(), ERR_set_debug("crypto/slh_dsa/slh_dsa.c", 74, __func__), ERR_set_error)(57, 179, "is %zu, should be at least %zu", sig_size, sig_len_expected);
    return 0;
  }
  if (priv->has_priv == 0) {
    (ERR_new(), ERR_set_debug("crypto/slh_dsa/slh_dsa.c", 80, __func__), ERR_set_error)((57), (128), ((void *)0));
    return 0;
  }
  if (!WPACKET_init_static_len(wpkt, sig, sig_len_expected, 0))
    return 0;
  if (!PACKET_buf_init(rpkt, m_digest, params->m))
    goto err;
  pk_seed = ((priv)->priv + (priv)->params->n * 2);
  sk_seed = ((priv)->priv);
  if (opt_rand == ((void *)0))
    opt_rand = pk_seed;
  adrsf->zero(adrs);
  r = WPACKET_get_curr(wpkt);
  if (!hashf->PRF_MSG(hctx, ((priv)->priv + (priv)->params->n), opt_rand, msg, msg_len, wpkt) || !hashf->H_MSG(hctx, r, pk_seed, ((priv)->priv + (priv)->params->n * 3), msg, msg_len, m_digest, (sizeof((m_digest)))) || !PACKET_get_bytes(rpkt, &md, md_len) || !get_tree_ids(rpkt, params, &tree_id, &leaf_id))
    goto err;
  adrsf->set_tree_address(adrs, tree_id);
  adrsf->set_type_and_clear(adrs, 3);
  adrsf->set_keypair_address(adrs, leaf_id);
  sig_fors = WPACKET_get_curr(wpkt);
  ret = ossl_slh_fors_sign(hctx, md, sk_seed, pk_seed, adrs, wpkt) && PACKET_buf_init(rpkt, sig_fors, WPACKET_get_curr(wpkt) - sig_fors) && ossl_slh_fors_pk_from_sig(hctx, rpkt, md, pk_seed, adrs, pk_fors, (sizeof((pk_fors)))) && ossl_slh_ht_sign(hctx, pk_fors, sk_seed, pk_seed, tree_id, leaf_id, wpkt);
  err:
  if (!WPACKET_finish(wpkt))
    ret = 0;
  OPENSSL_cleanse(m_digest, (sizeof((m_digest))));
  OPENSSL_cleanse(pk_fors, (sizeof((pk_fors))));
  if (ret)
    *sig_len = sig_len_expected;
  else
    OPENSSL_cleanse(sig, sig_len_expected);
  return ret;
}

c_fn static int slh_verify_internal(SLH_DSA_HASH_CTX * hctx, const uint8_t * msg, size_t msg_len, const uint8_t * sig, size_t sig_len) {
  int ret = 0;
  const SLH_DSA_KEY * pub = hctx->key;
  const SLH_HASH_FUNC * hashf = pub->hash_func;
  const SLH_ADRS_FUNC * adrsf = pub->adrs_func;
  uint8_t adrs[32];
  const SLH_DSA_PARAMS * params = pub->params;
  uint32_t n = params->n;
  const uint8_t * pk_seed;
  const uint8_t * pk_root;
  PACKET pkt;
  PACKET * sig_rpkt = &pkt;
  uint8_t m_digest[49];
  const uint8_t * md;
  size_t md_len = (((params)->k * (params)->a + 7) >> 3);
  PACKET pkt2;
  PACKET * m_digest_rpkt = &pkt2;
  const uint8_t * r;
  uint8_t pk_fors[32];
  uint64_t tree_id;
  uint32_t leaf_id;
  if (pub->pub == ((void *)0)) {
    (ERR_new(), ERR_set_debug("crypto/slh_dsa/slh_dsa.c", 177, __func__), ERR_set_error)((57), (128), ((void *)0));
    return 0;
  }
  if (sig_len != params->sig_len || !PACKET_buf_init(sig_rpkt, sig, sig_len))
    return 0;
  if (!PACKET_get_bytes(sig_rpkt, &r, n))
    return 0;
  adrsf->zero(adrs);
  pk_seed = ((pub)->priv + (pub)->params->n * 2);
  pk_root = ((pub)->priv + (pub)->params->n * 3);
  if (!hashf->H_MSG(hctx, r, pk_seed, pk_root, msg, msg_len, m_digest, (sizeof((m_digest)))))
    goto err;
  if (!PACKET_buf_init(m_digest_rpkt, m_digest, (sizeof((m_digest)))) || !PACKET_get_bytes(m_digest_rpkt, &md, md_len) || !get_tree_ids(m_digest_rpkt, params, &tree_id, &leaf_id))
    goto err;
  adrsf->set_tree_address(adrs, tree_id);
  adrsf->set_type_and_clear(adrs, 3);
  adrsf->set_keypair_address(adrs, leaf_id);
  ret = ossl_slh_fors_pk_from_sig(hctx, sig_rpkt, md, pk_seed, adrs, pk_fors, (sizeof((pk_fors)))) && ossl_slh_ht_verify(hctx, pk_fors, sig_rpkt, pk_seed, tree_id, leaf_id, pk_root) && PACKET_remaining(sig_rpkt) == 0;
  err:
  OPENSSL_cleanse(m_digest, (sizeof((m_digest))));
  OPENSSL_cleanse(pk_fors, (sizeof((pk_fors))));
  return ret;
}

c_fn static uint8_t * msg_encode(const uint8_t * msg, size_t msg_len, const uint8_t * ctx, size_t ctx_len, int encode, uint8_t * tmp, size_t tmp_len, size_t * out_len) {
  WPACKET pkt;
  uint8_t * encoded = ((void *)0);
  size_t encoded_len;
  if (encode == 0) {
    *out_len = msg_len;
    return (uint8_t *)msg;
  }
  if (ctx_len > 255)
    return ((void *)0);
  encoded_len = 1 + 1 + ctx_len + msg_len;
  if (encoded_len < msg_len)
    return ((void *)0);
  *out_len = encoded_len;
  if (encoded_len <= tmp_len) {
    encoded = tmp;
  } else {
    encoded = CRYPTO_zalloc(encoded_len, "crypto/slh_dsa/slh_dsa.c", 267);
    if (encoded == ((void *)0))
      return ((void *)0);
  }
  if (!WPACKET_init_static_len(&pkt, encoded, encoded_len, 0) || !WPACKET_put_bytes__((&pkt), (0), 1) || !WPACKET_put_bytes__((&pkt), ((uint8_t)ctx_len), 1) || !WPACKET_memcpy(&pkt, ctx, ctx_len) || !WPACKET_memcpy(&pkt, msg, msg_len) || !WPACKET_finish(&pkt)) {
    if (encoded != tmp)
      CRYPTO_free(encoded, "crypto/slh_dsa/slh_dsa.c", 278);
    encoded = ((void *)0);
    WPACKET_cleanup(&pkt);
  }
  return encoded;
}

c_fn int ossl_slh_dsa_sign(SLH_DSA_HASH_CTX * slh_ctx, const uint8_t * msg, size_t msg_len, const uint8_t * ctx, size_t ctx_len, const uint8_t * add_rand, int encode, unsigned char * sig, size_t * siglen, size_t sigsize) {
  uint8_t m_tmp[1024];
  uint8_t * m = m_tmp;
  size_t m_len = 0;
  int ret = 0;
  if (sig != ((void *)0)) {
    m = msg_encode(msg, msg_len, ctx, ctx_len, encode, m_tmp, (sizeof((m_tmp))), &m_len);
    if (m == ((void *)0))
      return 0;
  }
  ret = slh_sign_internal(slh_ctx, m, m_len, sig, siglen, sigsize, add_rand);
  if (m != msg) {
    if (m != m_tmp)
      CRYPTO_clear_free(m, m_len, "crypto/slh_dsa/slh_dsa.c", 309);
    else
      OPENSSL_cleanse(m_tmp, (sizeof((m_tmp))));
  }
  return ret;
}

c_fn int ossl_slh_dsa_verify(SLH_DSA_HASH_CTX * slh_ctx, const uint8_t * msg, size_t msg_len, const uint8_t * ctx, size_t ctx_len, int encode, const uint8_t * sig, size_t sig_len) {
  uint8_t * m;
  size_t m_len;
  uint8_t m_tmp[1024];
  int ret = 0;
  m = msg_encode(msg, msg_len, ctx, ctx_len, encode, m_tmp, (sizeof((m_tmp))), &m_len);
  if (m == ((void *)0))
    return 0;
  ret = slh_verify_internal(slh_ctx, m, m_len, sig, sig_len);
  if (m != msg) {
    if (m != m_tmp)
      CRYPTO_clear_free(m, m_len, "crypto/slh_dsa/slh_dsa.c", 339);
    else
      OPENSSL_cleanse(m_tmp, (sizeof((m_tmp))));
  }
  return ret;
}

c_fn static uint64_t bytes_to_u64_be(const uint8_t * in, size_t in_len) {
  size_t i;
  uint64_t total = 0;
  for (i = 0; i < in_len; i++)
    total = (total << 8) + *in++;
  return total;
}

c_fn static int get_tree_ids(PACKET * rpkt, const SLH_DSA_PARAMS * params, uint64_t * tree_id, uint32_t * leaf_id) {
  const uint8_t * tree_id_bytes;
  const uint8_t * leaf_id_bytes;
  uint32_t tree_id_len;
  uint32_t leaf_id_len;
  uint64_t tree_id_mask;
  uint64_t leaf_id_mask;
  tree_id_len = ((params->h - params->hm + 7) >> 3);
  leaf_id_len = ((params->hm + 7) >> 3);
  if (!PACKET_get_bytes(rpkt, &tree_id_bytes, tree_id_len) || !PACKET_get_bytes(rpkt, &leaf_id_bytes, leaf_id_len))
    return 0;
  tree_id_mask = (~(uint64_t)0) >> (64 - (params->h - params->hm));
  leaf_id_mask = ((uint64_t)1 << params->hm) - 1;
  *tree_id = bytes_to_u64_be(tree_id_bytes, tree_id_len) & tree_id_mask;
  *leaf_id = (uint32_t)(bytes_to_u64_be(leaf_id_bytes, leaf_id_len) & leaf_id_mask);
  return 1;
}

c_tu_end sourceTU

end OpenSSL.CryptoSlhDsa.SlhDsa
