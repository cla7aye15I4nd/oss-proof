import C99.DSL

set_option maxRecDepth 2000000
set_option maxHeartbeats 0

namespace OpenSSL.CryptoSlhDsa.SlhXmss

open C99

c_tu_begin sourceTU "crypto/slh_dsa/slh_xmss.c"


c_typedef unsigned long size_t;

c_typedef unsigned char __uint8_t;

c_typedef unsigned int __uint32_t;

c_typedef unsigned long __uint64_t;

c_typedef __uint8_t uint8_t;

c_typedef __uint32_t uint32_t;

c_typedef __uint64_t uint64_t;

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

c_proto void OPENSSL_cleanse(void * ptr, size_t len);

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

c_fn static inline int WPACKET_allocate_bytes(WPACKET * pkt, size_t len, unsigned char * * allocbytes) {
  return WPACKET_allocate_bytes_int(pkt, len, allocbytes);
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

c_proto int ossl_slh_wots_pk_gen(SLH_DSA_HASH_CTX * ctx, const uint8_t * sk_seed, const uint8_t * pk_seed, uint8_t * adrs, uint8_t * pk_out, size_t pk_out_len);

c_proto int ossl_slh_wots_sign(SLH_DSA_HASH_CTX * ctx, const uint8_t * msg, const uint8_t * sk_seed, const uint8_t * pk_seed, uint8_t * adrs, WPACKET * sig_wpkt);

c_proto int ossl_slh_wots_pk_from_sig(SLH_DSA_HASH_CTX * ctx, PACKET * sig_rpkt, const uint8_t * msg, const uint8_t * pk_seed, uint8_t * adrs, uint8_t * pk_out, size_t pk_out_len);

c_proto int ossl_slh_xmss_node(SLH_DSA_HASH_CTX * ctx, const uint8_t * sk_seed, uint32_t node_id, uint32_t height, const uint8_t * pk_seed, uint8_t * adrs, uint8_t * pk_out, size_t pk_out_len);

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

c_fn int ossl_slh_xmss_node(SLH_DSA_HASH_CTX * ctx, const uint8_t * sk_seed, uint32_t node_id, uint32_t h, const uint8_t * pk_seed, uint8_t * adrs, uint8_t * pk_out, size_t pk_out_len) {
  const SLH_DSA_KEY * key = ctx->key;
  const SLH_ADRS_FUNC * adrsf = key->adrs_func;
  int ret = 0;
  if (h == 0) {
    adrsf->set_type_and_clear(adrs, 0);
    adrsf->set_keypair_address(adrs, node_id);
    if (ossl_slh_wots_pk_gen(ctx, sk_seed, pk_seed, adrs, pk_out, pk_out_len))
      ret = 1;
  } else {
    uint8_t lnode[32];
    uint8_t rnode[32];
    if (ossl_slh_xmss_node(ctx, sk_seed, 2 * node_id, h - 1, pk_seed, adrs, lnode, (sizeof((lnode)))) && ossl_slh_xmss_node(ctx, sk_seed, 2 * node_id + 1, h - 1, pk_seed, adrs, rnode, (sizeof((rnode))))) {
      adrsf->set_type_and_clear(adrs, 2);
      adrsf->set_tree_height(adrs, h);
      adrsf->set_tree_index(adrs, node_id);
      ret = key->hash_func->H(ctx, pk_seed, adrs, lnode, rnode, pk_out, pk_out_len);
    }
    OPENSSL_cleanse(lnode, (sizeof((lnode))));
    OPENSSL_cleanse(rnode, (sizeof((rnode))));
  }
  return ret;
}

c_fn int ossl_slh_xmss_sign(SLH_DSA_HASH_CTX * ctx, const uint8_t * msg, const uint8_t * sk_seed, uint32_t node_id, const uint8_t * pk_seed, uint8_t * adrs, WPACKET * sig_wpkt) {
  const SLH_DSA_KEY * key = ctx->key;
  const SLH_ADRS_FUNC * adrsf = key->adrs_func;
  uint8_t tmp_adrs[32];
  size_t n = key->params->n;
  uint32_t h;
  uint32_t hm = key->params->hm;
  uint32_t id = node_id;
  uint8_t * auth_path;
  size_t auth_path_len = n;
  adrsf->copy(tmp_adrs, adrs);
  adrsf->set_type_and_clear(adrs, 0);
  adrsf->set_keypair_address(adrs, node_id);
  if (!ossl_slh_wots_sign(ctx, msg, sk_seed, pk_seed, adrs, sig_wpkt))
    return 0;
  adrsf->copy(adrs, tmp_adrs);
  for (h = 0; h < hm; ++h) {
    if (!WPACKET_allocate_bytes(sig_wpkt, auth_path_len, &auth_path) || !ossl_slh_xmss_node(ctx, sk_seed, id ^ 1, h, pk_seed, adrs, auth_path, auth_path_len))
      return 0;
    id >>= 1;
  }
  return 1;
}

c_fn int ossl_slh_xmss_pk_from_sig(SLH_DSA_HASH_CTX * ctx, uint32_t node_id, PACKET * sig_rpkt, const uint8_t * msg, const uint8_t * pk_seed, uint8_t * adrs, uint8_t * pk_out, size_t pk_out_len) {
  const SLH_DSA_KEY * key = ctx->key;
  const SLH_HASH_FUNC * hashf = key->hash_func;
  const SLH_ADRS_FUNC * adrsf = key->adrs_func;
  OSSL_SLH_HASHFUNC_H * H = hashf->H;
  OSSL_SLH_ADRS_FUNC_set_tree_index * set_tree_index = adrsf->set_tree_index;
  OSSL_SLH_ADRS_FUNC_set_tree_height * set_tree_height = adrsf->set_tree_height;
  uint32_t k;
  size_t n = key->params->n;
  uint32_t hm = key->params->hm;
  uint8_t * node = pk_out;
  const uint8_t * auth_path;
  adrsf->set_type_and_clear(adrs, 0);
  adrsf->set_keypair_address(adrs, node_id);
  if (!ossl_slh_wots_pk_from_sig(ctx, sig_rpkt, msg, pk_seed, adrs, node, pk_out_len))
    return 0;
  adrsf->set_type_and_clear(adrs, 2);
  for (k = 0; k < hm; ++k) {
    if (!PACKET_get_bytes(sig_rpkt, &auth_path, n))
      return 0;
    set_tree_height(adrs, k + 1);
    if ((node_id & 1) == 0) {
      node_id >>= 1;
      set_tree_index(adrs, node_id);
      if (!H(ctx, pk_seed, adrs, node, auth_path, node, pk_out_len))
        return 0;
    } else {
      node_id = (node_id - 1) >> 1;
      set_tree_index(adrs, node_id);
      if (!H(ctx, pk_seed, adrs, auth_path, node, node, pk_out_len))
        return 0;
    }
  }
  return 1;
}

c_tu_end sourceTU

end OpenSSL.CryptoSlhDsa.SlhXmss
