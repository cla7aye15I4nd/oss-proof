import C99.DSL

set_option maxRecDepth 2000000
set_option maxHeartbeats 0

namespace OpenSSL.CryptoSlhDsa.SlhWots

open C99

c_tu_begin sourceTU "crypto/slh_dsa/slh_wots.c"


c_typedef unsigned long size_t;

c_pp "extern void * memcpy(void *restrict, const void *restrict, size_t) __attribute__((nothrow, nonnull(1, 2)));"
c_proto extern void * memcpy(void * __dest, const void * __src, size_t __n);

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
c_fn static inline int WPACKET_get_total_written_int(WPACKET * pkt, size_t * written) {
  if (!__builtin_expect(!!((written != ((void *)0)) != 0), 1))
    return 0;
  *written = pkt->written;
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

c_fn static inline int WPACKET_init_static_len(WPACKET * pkt, unsigned char * buf, size_t len, size_t lenbytes) {
  return WPACKET_init_static_len_int(pkt, buf, len, lenbytes);
}

c_fn static inline int WPACKET_finish(WPACKET * pkt) {
  return WPACKET_finish_int(pkt);
}

c_fn static inline int WPACKET_allocate_bytes(WPACKET * pkt, size_t len, unsigned char * * allocbytes) {
  return WPACKET_allocate_bytes_int(pkt, len, allocbytes);
}

c_fn static inline int WPACKET_memcpy(WPACKET * pkt, const void * src, size_t len) {
  return WPACKET_memcpy_int(pkt, src, len);
}

c_fn static inline int WPACKET_get_total_written(WPACKET * pkt, size_t * written) {
  return WPACKET_get_total_written_int(pkt, written);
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

c_fn static inline void slh_bytes_to_nibbles(const uint8_t * in, size_t in_len, uint8_t * out) {
  size_t consumed = 0;
  for (consumed = 0; consumed < in_len; consumed++) {
    *out++ = (*in >> 4);
    *out++ = (*in++ & 15);
  }
}

c_fn static inline void compute_checksum_nibbles(const uint8_t * in, size_t in_len, uint8_t * out) {
  size_t i;
  uint16_t csum = 0;
  for (i = 0; i < in_len; ++i)
    csum += in[i];
  csum = (uint16_t)(15 * in_len) - csum;
  out[0] = (csum >> (2 * 4)) & 15;
  out[1] = (csum >> 4) & 15;
  out[2] = csum & 15;
}

c_fn static int slh_wots_chain(SLH_DSA_HASH_CTX * ctx, const uint8_t * in, uint8_t start_index, uint8_t steps, const uint8_t * pk_seed, uint8_t * adrs, WPACKET * wpkt) {
  const SLH_DSA_KEY * key = ctx->key;
  const SLH_HASH_FUNC * hashf = key->hash_func;
  const SLH_ADRS_FUNC * adrsf = key->adrs_func;
  OSSL_SLH_HASHFUNC_F * F = hashf->F;
  OSSL_SLH_ADRS_FUNC_set_hash_address * set_hash_address = adrsf->set_hash_address;
  size_t j = start_index;
  size_t end_index;
  size_t n = key->params->n;
  uint8_t * tmp;
  size_t tmp_len = n;
  if (steps == 0)
    return WPACKET_memcpy(wpkt, in, n);
  if (!WPACKET_allocate_bytes(wpkt, tmp_len, &tmp))
    return 0;
  set_hash_address(adrs, (uint32_t)(j++));
  if (!F(ctx, pk_seed, adrs, in, n, tmp, tmp_len))
    return 0;
  end_index = start_index + steps;
  for (; j < end_index; ++j) {
    set_hash_address(adrs, (uint32_t)j);
    if (!F(ctx, pk_seed, adrs, tmp, n, tmp, tmp_len))
      return 0;
  }
  return 1;
}

c_fn int ossl_slh_wots_pk_gen(SLH_DSA_HASH_CTX * ctx, const uint8_t * sk_seed, const uint8_t * pk_seed, uint8_t * adrs, uint8_t * pk_out, size_t pk_out_len) {
  int ret = 0;
  const SLH_DSA_KEY * key = ctx->key;
  size_t n = key->params->n;
  size_t len = (2 * (n) + 3);
  uint8_t tmp[2144];
  size_t tmp_len = n * len;
  const SLH_HASH_FUNC * hashf = key->hash_func;
  const SLH_ADRS_FUNC * adrsf = key->adrs_func;
  uint8_t wots_pk_adrs[32];
  if (!hashf->wots_pk_gen(ctx, sk_seed, pk_seed, adrs, tmp, tmp_len))
    goto end;
  adrsf->copy(wots_pk_adrs, adrs);
  adrsf->set_type_and_clear(wots_pk_adrs, 1);
  adrsf->copy_keypair_address(wots_pk_adrs, adrs);
  ret = hashf->T(ctx, pk_seed, wots_pk_adrs, tmp, tmp_len, pk_out, pk_out_len);
  end:
  OPENSSL_cleanse(tmp, tmp_len);
  return ret;
}

c_fn int ossl_slh_wots_sign(SLH_DSA_HASH_CTX * ctx, const uint8_t * msg, const uint8_t * sk_seed, const uint8_t * pk_seed, uint8_t * adrs, WPACKET * sig_wpkt) {
  int ret = 0;
  const SLH_DSA_KEY * key = ctx->key;
  uint8_t msg_and_csum_nibbles[67];
  uint8_t sk[32];
  size_t i;
  size_t n = key->params->n;
  size_t len1 = (2 * (n));
  size_t len = len1 + 3;
  uint8_t sk_adrs[32];
  const SLH_HASH_FUNC * hashf = key->hash_func;
  const SLH_ADRS_FUNC * adrsf = key->adrs_func;
  OSSL_SLH_HASHFUNC_PRF * PRF = hashf->PRF;
  OSSL_SLH_ADRS_FUNC_set_chain_address * set_chain_address = adrsf->set_chain_address;
  slh_bytes_to_nibbles(msg, n, msg_and_csum_nibbles);
  compute_checksum_nibbles(msg_and_csum_nibbles, len1, msg_and_csum_nibbles + len1);
  adrsf->copy(sk_adrs, adrs);
  adrsf->set_type_and_clear(sk_adrs, 5);
  adrsf->copy_keypair_address(sk_adrs, adrs);
  for (i = 0; i < len; ++i) {
    set_chain_address(sk_adrs, (uint32_t)i);
    if (!PRF(ctx, pk_seed, sk_seed, sk_adrs, sk, (sizeof((sk)))))
      goto err;
    set_chain_address(adrs, (uint32_t)i);
    if (!slh_wots_chain(ctx, sk, 0, msg_and_csum_nibbles[i], pk_seed, adrs, sig_wpkt))
      goto err;
  }
  ret = 1;
  err:
  OPENSSL_cleanse(sk, (sizeof((sk))));
  OPENSSL_cleanse(msg_and_csum_nibbles, (sizeof((msg_and_csum_nibbles))));
  return ret;
}

c_fn int ossl_slh_wots_pk_from_sig(SLH_DSA_HASH_CTX * ctx, PACKET * sig_rpkt, const uint8_t * msg, const uint8_t * pk_seed, uint8_t * adrs, uint8_t * pk_out, size_t pk_out_len) {
  int ret = 0;
  const SLH_DSA_KEY * key = ctx->key;
  uint8_t msg_and_csum_nibbles[67];
  size_t i;
  size_t n = key->params->n;
  size_t len1 = (2 * (n));
  size_t len = len1 + 3;
  const uint8_t * sig_i;
  uint8_t tmp[2144];
  WPACKET pkt;
  WPACKET * tmp_pkt = &pkt;
  size_t tmp_len = 0;
  const SLH_HASH_FUNC * hashf = key->hash_func;
  const SLH_ADRS_FUNC * adrsf = key->adrs_func;
  OSSL_SLH_ADRS_FUNC_set_chain_address * set_chain_address = adrsf->set_chain_address;
  uint8_t wots_pk_adrs[32];
  if (!WPACKET_init_static_len(tmp_pkt, tmp, (sizeof((tmp))), 0))
    return 0;
  slh_bytes_to_nibbles(msg, n, msg_and_csum_nibbles);
  compute_checksum_nibbles(msg_and_csum_nibbles, len1, msg_and_csum_nibbles + len1);
  for (i = 0; i < len; ++i) {
    set_chain_address(adrs, (uint32_t)i);
    if (!PACKET_get_bytes(sig_rpkt, &sig_i, n) || !slh_wots_chain(ctx, sig_i, msg_and_csum_nibbles[i], 15 - msg_and_csum_nibbles[i], pk_seed, adrs, tmp_pkt))
      goto err;
  }
  adrsf->copy(wots_pk_adrs, adrs);
  adrsf->set_type_and_clear(wots_pk_adrs, 1);
  adrsf->copy_keypair_address(wots_pk_adrs, adrs);
  if (!WPACKET_get_total_written(tmp_pkt, &tmp_len))
    goto err;
  ret = hashf->T(ctx, pk_seed, wots_pk_adrs, tmp, tmp_len, pk_out, pk_out_len);
  err:
  if (!WPACKET_finish(tmp_pkt))
    ret = 0;
  OPENSSL_cleanse(tmp, (sizeof((tmp))));
  OPENSSL_cleanse(msg_and_csum_nibbles, (sizeof((msg_and_csum_nibbles))));
  return ret;
}

c_tu_end sourceTU

end OpenSSL.CryptoSlhDsa.SlhWots
