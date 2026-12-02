import C99.DSL

set_option maxRecDepth 2000000
set_option maxHeartbeats 0

namespace OpenSSL.CryptoSlhDsa.SlhHash

open C99

c_tu_begin sourceTU "crypto/slh_dsa/slh_hash.c"


c_typedef unsigned long size_t;

c_pp "extern void * memcpy(void *restrict, const void *restrict, size_t) __attribute__((nothrow, nonnull(1, 2)));"
c_proto extern void * memcpy(void * __dest, const void * __src, size_t __n);

c_typedef unsigned char __uint8_t;

c_typedef unsigned int __uint32_t;

c_typedef unsigned long __uint64_t;

c_typedef __uint8_t uint8_t;

c_typedef __uint32_t uint32_t;

c_typedef __uint64_t uint64_t;

c_fwd struct ossl_provider_st;

c_typedef struct ossl_provider_st OSSL_PROVIDER;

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

c_fwd struct ossl_param_st;

c_typedef struct ossl_param_st OSSL_PARAM;

c_struct ossl_param_st {
  const char * key;
  unsigned int data_type;
  void * data;
  size_t data_size;
  size_t return_size;
};

c_pp "void * CRYPTO_malloc(size_t, const char *, int) __attribute__((malloc));"
c_proto void * CRYPTO_malloc(size_t num, const char * file, int line);

c_pp "void * CRYPTO_zalloc(size_t, const char *, int) __attribute__((malloc));"
c_proto void * CRYPTO_zalloc(size_t num, const char * file, int line);

c_proto void * CRYPTO_memdup(const void * str, size_t siz, const char * file, int line);

c_proto void CRYPTO_free(void * ptr, const char * file, int line);

c_proto void OPENSSL_cleanse(void * ptr, size_t len);

c_proto OSSL_PARAM OSSL_PARAM_construct_utf8_string(const char * key, char * buf, size_t bsize);

c_proto OSSL_PARAM OSSL_PARAM_construct_end(void);

c_typedef_fn void * OSSL_FUNC_digest_newctx_fn(void *);

c_typedef_fn int OSSL_FUNC_digest_init_fn(void *, const OSSL_PARAM *);

c_typedef_fn int OSSL_FUNC_digest_update_fn(void *, const unsigned char *, size_t);

c_typedef_fn int OSSL_FUNC_digest_final_fn(void *, unsigned char *, size_t *, size_t);

c_typedef_fn int OSSL_FUNC_digest_squeeze_fn(void *, unsigned char *, size_t *, size_t);

c_typedef_fn int OSSL_FUNC_digest_digest_fn(void *, const unsigned char *, size_t, unsigned char *, size_t *, size_t);

c_typedef_fn void OSSL_FUNC_digest_freectx_fn(void *);

c_typedef_fn void * OSSL_FUNC_digest_dupctx_fn(void *);

c_typedef_fn void OSSL_FUNC_digest_copyctx_fn(void *, void *);

c_typedef_fn int OSSL_FUNC_digest_get_params_fn(OSSL_PARAM *);

c_typedef_fn int OSSL_FUNC_digest_set_ctx_params_fn(void *, const OSSL_PARAM *);

c_typedef_fn int OSSL_FUNC_digest_get_ctx_params_fn(void *, OSSL_PARAM *);

c_typedef_fn const OSSL_PARAM * OSSL_FUNC_digest_gettable_params_fn(void *);

c_typedef_fn const OSSL_PARAM * OSSL_FUNC_digest_settable_ctx_params_fn(void *, void *);

c_typedef_fn const OSSL_PARAM * OSSL_FUNC_digest_gettable_ctx_params_fn(void *, void *);

c_typedef_fn int OSSL_FUNC_digest_serialize_fn(void *, unsigned char *, size_t *);

c_typedef_fn int OSSL_FUNC_digest_deserialize_fn(void *, const unsigned char *, size_t);

c_typedef_fn void * OSSL_FUNC_mac_newctx_fn(void *);

c_typedef_fn void * OSSL_FUNC_mac_dupctx_fn(void *);

c_typedef_fn void OSSL_FUNC_mac_freectx_fn(void *);

c_typedef_fn int OSSL_FUNC_mac_init_fn(void *, const unsigned char *, size_t, const OSSL_PARAM *);

c_typedef_fn int OSSL_FUNC_mac_update_fn(void *, const unsigned char *, size_t);

c_typedef_fn int OSSL_FUNC_mac_final_fn(void *, unsigned char *, size_t *, size_t);

c_typedef_fn const OSSL_PARAM * OSSL_FUNC_mac_gettable_params_fn(void *);

c_typedef_fn const OSSL_PARAM * OSSL_FUNC_mac_gettable_ctx_params_fn(void *, void *);

c_typedef_fn const OSSL_PARAM * OSSL_FUNC_mac_settable_ctx_params_fn(void *, void *);

c_typedef_fn int OSSL_FUNC_mac_get_params_fn(OSSL_PARAM *);

c_typedef_fn int OSSL_FUNC_mac_get_ctx_params_fn(void *, OSSL_PARAM *);

c_typedef_fn int OSSL_FUNC_mac_set_ctx_params_fn(void *, const OSSL_PARAM *);

c_typedef_fn int OSSL_FUNC_mac_init_skey_fn(void *, void *, const OSSL_PARAM *);

c_proto const char * EVP_MD_get0_name(const EVP_MD * md);

c_proto int EVP_MAC_init(EVP_MAC_CTX * ctx, const unsigned char * key, size_t keylen, const OSSL_PARAM * params);

c_proto int EVP_MAC_update(EVP_MAC_CTX * ctx, const unsigned char * data, size_t datalen);

c_proto int EVP_MAC_final(EVP_MAC_CTX * ctx, unsigned char * out, size_t * outl, size_t outsize);

c_global extern const char *const OSSL_MAC_PARAM_digest;

c_global extern const char *const OSSL_MAC_PARAM_properties;

c_proto extern int PKCS1_MGF1(unsigned char * mask, long len, const unsigned char * seed, long seedlen, const EVP_MD * dgst);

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

c_fn static inline int WPACKET_memcpy(WPACKET * pkt, const void * src, size_t len) {
  return WPACKET_memcpy_int(pkt, src, len);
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

c_typedef unsigned int SHA_LONG;

c_struct SHA256state_st {
  SHA_LONG h[8];
  SHA_LONG Nl;
  SHA_LONG Nh;
  SHA_LONG data[16];
  unsigned int num;
  unsigned int md_len;
};

c_typedef struct SHA256state_st SHA256_CTX;

c_proto extern int SHA256_Init(SHA256_CTX * c);

c_proto extern int SHA256_Update(SHA256_CTX * c, const void * data, size_t len);

c_proto extern int SHA256_Final(unsigned char * md, SHA256_CTX * c);

c_typedef unsigned long long SHA_LONG64;

c_struct SHA512state_st {
  SHA_LONG64 h[8];
  SHA_LONG64 Nl;
  SHA_LONG64 Nh;
  union {
    SHA_LONG64 d[16];
    unsigned char p[128];
  } u;
  unsigned int num;
  unsigned int md_len;
};

c_typedef struct SHA512state_st SHA512_CTX;

c_proto extern int SHA512_Init(SHA512_CTX * c);

c_proto extern int SHA512_Update(SHA512_CTX * c, const void * data, size_t len);

c_proto extern int SHA512_Final(unsigned char * md, SHA512_CTX * c);

c_fwd struct keccak_st;

c_typedef struct keccak_st KECCAK1600_CTX;

c_typedef_fn size_t sha3_absorb_fn(KECCAK1600_CTX *, const unsigned char *, size_t);

c_typedef_fn int sha3_final_fn(KECCAK1600_CTX *, unsigned char *, size_t);

c_typedef_fn int sha3_squeeze_fn(KECCAK1600_CTX *, unsigned char *, size_t);

c_struct prov_sha3_meth_st {
  sha3_absorb_fn * absorb;
  sha3_final_fn * final;
  sha3_squeeze_fn * squeeze;
};

c_typedef struct prov_sha3_meth_st PROV_SHA3_METHOD;

c_struct keccak_st {
  uint64_t A[5][5];
  unsigned char buf[168];
  size_t block_size;
  size_t md_size;
  size_t bufsz;
  unsigned char pad;
  PROV_SHA3_METHOD meth;
  int xof_state;
};

c_proto KECCAK1600_CTX * ossl_shake256_new(void);

c_proto void ossl_sha3_reset(KECCAK1600_CTX * ctx);

c_proto int ossl_sha3_absorb(KECCAK1600_CTX * ctx, const unsigned char * in, size_t len);

c_proto int ossl_sha3_squeeze(KECCAK1600_CTX * ctx, unsigned char * out, size_t outlen);

c_typedef struct {
  _Atomic(int) val;
} CRYPTO_REF_COUNT;

c_struct evp_mac_st {
  OSSL_PROVIDER * prov;
  int name_id;
  int no_store;
  char * type_name;
  const char * description;
  CRYPTO_REF_COUNT refcnt;
  OSSL_FUNC_mac_newctx_fn * newctx;
  OSSL_FUNC_mac_dupctx_fn * dupctx;
  OSSL_FUNC_mac_freectx_fn * freectx;
  OSSL_FUNC_mac_init_fn * init;
  OSSL_FUNC_mac_update_fn * update;
  OSSL_FUNC_mac_final_fn * final;
  OSSL_FUNC_mac_gettable_params_fn * gettable_params;
  OSSL_FUNC_mac_gettable_ctx_params_fn * gettable_ctx_params;
  OSSL_FUNC_mac_settable_ctx_params_fn * settable_ctx_params;
  OSSL_FUNC_mac_get_params_fn * get_params;
  OSSL_FUNC_mac_get_ctx_params_fn * get_ctx_params;
  OSSL_FUNC_mac_set_ctx_params_fn * set_ctx_params;
  OSSL_FUNC_mac_init_skey_fn * init_skey;
};

c_struct evp_md_st {
  int type;
  int pkey_type;
  int md_size;
  unsigned long flags;
  int origin;
  int block_size;
  int name_id;
  char * type_name;
  const char * description;
  OSSL_PROVIDER * prov;
  CRYPTO_REF_COUNT refcnt;
  OSSL_FUNC_digest_newctx_fn * newctx;
  OSSL_FUNC_digest_init_fn * dinit;
  OSSL_FUNC_digest_update_fn * dupdate;
  OSSL_FUNC_digest_final_fn * dfinal;
  OSSL_FUNC_digest_squeeze_fn * dsqueeze;
  OSSL_FUNC_digest_digest_fn * digest;
  OSSL_FUNC_digest_freectx_fn * freectx;
  OSSL_FUNC_digest_copyctx_fn * copyctx;
  OSSL_FUNC_digest_dupctx_fn * dupctx;
  OSSL_FUNC_digest_get_params_fn * get_params;
  OSSL_FUNC_digest_set_ctx_params_fn * set_ctx_params;
  OSSL_FUNC_digest_get_ctx_params_fn * get_ctx_params;
  OSSL_FUNC_digest_gettable_params_fn * gettable_params;
  OSSL_FUNC_digest_settable_ctx_params_fn * settable_ctx_params;
  OSSL_FUNC_digest_gettable_ctx_params_fn * gettable_ctx_params;
  OSSL_FUNC_digest_serialize_fn * serialize;
  OSSL_FUNC_digest_deserialize_fn * deserialize;
};

c_proto static int slh_prf_sha256(SLH_DSA_HASH_CTX * arg0, const uint8_t * arg1, const uint8_t * arg2, const uint8_t * arg3, uint8_t * arg4, size_t arg5);

c_proto static int slh_prf_shake(SLH_DSA_HASH_CTX * arg0, const uint8_t * arg1, const uint8_t * arg2, const uint8_t * arg3, uint8_t * arg4, size_t arg5);

c_proto static int slh_f_sha256(SLH_DSA_HASH_CTX * arg0, const uint8_t * arg1, const uint8_t * arg2, const uint8_t * arg3, size_t arg4, uint8_t * arg5, size_t arg6);

c_proto static int slh_f_shake(SLH_DSA_HASH_CTX * arg0, const uint8_t * arg1, const uint8_t * arg2, const uint8_t * arg3, size_t arg4, uint8_t * arg5, size_t arg6);

c_proto static int slh_prf_msg_sha2(SLH_DSA_HASH_CTX * arg0, const uint8_t * arg1, const uint8_t * arg2, const uint8_t * arg3, size_t arg4, WPACKET * arg5);

c_proto static int slh_prf_msg_shake(SLH_DSA_HASH_CTX * arg0, const uint8_t * arg1, const uint8_t * arg2, const uint8_t * arg3, size_t arg4, WPACKET * arg5);

c_proto static int slh_hmsg_sha256(SLH_DSA_HASH_CTX * arg0, const uint8_t * arg1, const uint8_t * arg2, const uint8_t * arg3, const uint8_t * arg4, size_t arg5, uint8_t * arg6, size_t arg7);

c_proto static int slh_hmsg_sha512(SLH_DSA_HASH_CTX * arg0, const uint8_t * arg1, const uint8_t * arg2, const uint8_t * arg3, const uint8_t * arg4, size_t arg5, uint8_t * arg6, size_t arg7);

c_proto static int slh_hmsg_shake(SLH_DSA_HASH_CTX * arg0, const uint8_t * arg1, const uint8_t * arg2, const uint8_t * arg3, const uint8_t * arg4, size_t arg5, uint8_t * arg6, size_t arg7);

c_proto static int slh_h_sha256(SLH_DSA_HASH_CTX * arg0, const uint8_t * arg1, const uint8_t * arg2, const uint8_t * arg3, const uint8_t * arg4, uint8_t * arg5, size_t arg6);

c_proto static int slh_h_sha512(SLH_DSA_HASH_CTX * arg0, const uint8_t * arg1, const uint8_t * arg2, const uint8_t * arg3, const uint8_t * arg4, uint8_t * arg5, size_t arg6);

c_proto static int slh_h_shake(SLH_DSA_HASH_CTX * arg0, const uint8_t * arg1, const uint8_t * arg2, const uint8_t * arg3, const uint8_t * arg4, uint8_t * arg5, size_t arg6);

c_proto static int slh_t_sha256(SLH_DSA_HASH_CTX * arg0, const uint8_t * arg1, const uint8_t * arg2, const uint8_t * arg3, size_t arg4, uint8_t * arg5, size_t arg6);

c_proto static int slh_t_sha512(SLH_DSA_HASH_CTX * arg0, const uint8_t * arg1, const uint8_t * arg2, const uint8_t * arg3, size_t arg4, uint8_t * arg5, size_t arg6);

c_proto static int slh_wots_pk_gen_sha2(SLH_DSA_HASH_CTX * arg0, const uint8_t * arg1, const uint8_t * arg2, uint8_t * arg3, uint8_t * arg4, size_t arg5);

c_proto static int slh_wots_pk_gen_shake(SLH_DSA_HASH_CTX * arg0, const uint8_t * arg1, const uint8_t * arg2, uint8_t * arg3, uint8_t * arg4, size_t arg5);

c_global static const uint8_t zeros[128] = { 0 };

c_fn static int slh_hmsg_shake(SLH_DSA_HASH_CTX * hctx, const uint8_t * r, const uint8_t * pk_seed, const uint8_t * pk_root, const uint8_t * msg, size_t msg_len, uint8_t * out, size_t out_len) {
  KECCAK1600_CTX * sctx = (KECCAK1600_CTX *)(hctx->shactx);
  const SLH_DSA_PARAMS * params = hctx->key->params;
  size_t m = params->m;
  size_t n = params->n;
  ossl_sha3_reset(sctx);
  ossl_sha3_absorb(sctx, r, n);
  ossl_sha3_absorb(sctx, pk_seed, n);
  ossl_sha3_absorb(sctx, pk_root, n);
  ossl_sha3_absorb(sctx, msg, msg_len);
  ossl_sha3_squeeze(sctx, out, m);
  return 1;
}

c_fn static int slh_prf_msg_shake(SLH_DSA_HASH_CTX * hctx, const uint8_t * sk_prf, const uint8_t * opt_rand, const uint8_t * msg, size_t msg_len, WPACKET * pkt) {
  int ret;
  unsigned char out[32];
  const SLH_DSA_PARAMS * params = hctx->key->params;
  size_t n = params->n;
  KECCAK1600_CTX * sctx = (KECCAK1600_CTX *)(hctx->shactx);
  ossl_sha3_reset(sctx);
  ossl_sha3_absorb(sctx, sk_prf, n);
  ossl_sha3_absorb(sctx, opt_rand, n);
  ossl_sha3_absorb(sctx, msg, msg_len);
  ossl_sha3_squeeze(sctx, out, n);
  ret = WPACKET_memcpy(pkt, out, n);
  OPENSSL_cleanse(out, (sizeof((out))));
  return ret;
}

c_fn static int slh_f_shake(SLH_DSA_HASH_CTX * hctx, const uint8_t * pk_seed, const uint8_t * adrs, const uint8_t * m1, size_t m1_len, uint8_t * out, size_t out_len) {
  const SLH_DSA_PARAMS * params = hctx->key->params;
  size_t n = params->n;
  KECCAK1600_CTX * sctx = (KECCAK1600_CTX *)(hctx->scratch);
  *sctx = *((KECCAK1600_CTX *)(hctx->shactx_pkseed));
  ossl_sha3_absorb(sctx, adrs, 32);
  ossl_sha3_absorb(sctx, m1, m1_len);
  ossl_sha3_squeeze(sctx, out, n);
  return 1;
}

c_fn static int slh_prf_shake(SLH_DSA_HASH_CTX * hctx, const uint8_t * pk_seed, const uint8_t * sk_seed, const uint8_t * adrs, uint8_t * out, size_t out_len) {
  const SLH_DSA_PARAMS * params = hctx->key->params;
  size_t n = params->n;
  KECCAK1600_CTX * sctx = (KECCAK1600_CTX *)(hctx->scratch);
  *sctx = *((KECCAK1600_CTX *)(hctx->shactx_pkseed));
  ossl_sha3_absorb(sctx, adrs, 32);
  ossl_sha3_absorb(sctx, sk_seed, n);
  ossl_sha3_squeeze(sctx, out, n);
  return 1;
}

c_fn static int slh_h_shake(SLH_DSA_HASH_CTX * hctx, const uint8_t * pk_seed, const uint8_t * adrs, const uint8_t * m1, const uint8_t * m2, uint8_t * out, size_t out_len) {
  KECCAK1600_CTX * sctx = (KECCAK1600_CTX *)(hctx->scratch);
  const SLH_DSA_PARAMS * params = hctx->key->params;
  size_t n = params->n;
  *sctx = *((KECCAK1600_CTX *)(hctx->shactx_pkseed));
  ossl_sha3_absorb(sctx, adrs, 32);
  ossl_sha3_absorb(sctx, m1, n);
  ossl_sha3_absorb(sctx, m2, n);
  ossl_sha3_squeeze(sctx, out, n);
  return 1;
}

c_fn static int slh_hmsg_sha256(SLH_DSA_HASH_CTX * hctx, const uint8_t * r, const uint8_t * pk_seed, const uint8_t * pk_root, const uint8_t * msg, size_t msg_len, uint8_t * out, size_t out_len) {
  int ret;
  SHA256_CTX * sctx = (SHA256_CTX *)(hctx->scratch);
  const SLH_DSA_PARAMS * params = hctx->key->params;
  size_t m = params->m;
  size_t n = params->n;
  uint8_t seed[96];
  long seed_len = 32 + (long)(2 * n);
  memcpy(seed, r, n);
  memcpy(seed + n, pk_seed, n);
  SHA256_Init(sctx);
  SHA256_Update(sctx, r, n);
  SHA256_Update(sctx, pk_seed, n);
  SHA256_Update(sctx, pk_root, n);
  SHA256_Update(sctx, msg, msg_len);
  ret = SHA256_Final(seed + 2 * n, sctx) && (PKCS1_MGF1(out, (long)m, seed, seed_len, hctx->key->md) == 0);
  OPENSSL_cleanse(seed, (sizeof((seed))));
  return ret;
}

c_fn static int slh_hmsg_sha512(SLH_DSA_HASH_CTX * hctx, const uint8_t * r, const uint8_t * pk_seed, const uint8_t * pk_root, const uint8_t * msg, size_t msg_len, uint8_t * out, size_t out_len) {
  int ret;
  SHA512_CTX * sctx = (SHA512_CTX *)(hctx->scratch);
  const SLH_DSA_PARAMS * params = hctx->key->params;
  size_t m = params->m;
  size_t n = params->n;
  uint8_t seed[128];
  long seed_len = 64 + (long)(2 * n);
  memcpy(seed, r, n);
  memcpy(seed + n, pk_seed, n);
  SHA512_Init(sctx);
  SHA512_Update(sctx, r, n);
  SHA512_Update(sctx, pk_seed, n);
  SHA512_Update(sctx, pk_root, n);
  SHA512_Update(sctx, msg, msg_len);
  ret = SHA512_Final(seed + 2 * n, sctx) && (PKCS1_MGF1(out, (long)m, seed, seed_len, hctx->key->md_sha512) == 0);
  OPENSSL_cleanse(seed, (sizeof((seed))));
  return ret;
}

c_fn static int slh_prf_msg_sha2(SLH_DSA_HASH_CTX * hctx, const uint8_t * sk_prf, const uint8_t * opt_rand, const uint8_t * msg, size_t msg_len, WPACKET * pkt) {
  int ret;
  const SLH_DSA_KEY * key = hctx->key;
  EVP_MAC_CTX * mctx = hctx->hmac_ctx;
  const SLH_DSA_PARAMS * prms = key->params;
  size_t n = prms->n;
  uint8_t mac[64] = { 0 };
  OSSL_PARAM * p = ((void *)0);
  OSSL_PARAM params[3];
  if (hctx->hmac_digest_used == 0) {
    const char * nm = EVP_MD_get0_name(key->md_sha512 == ((void *)0) ? key->md : key->md_sha512);
    p = params;
    *p++ = OSSL_PARAM_construct_utf8_string(OSSL_MAC_PARAM_digest, (char *)nm, 0);
    if (key->propq != ((void *)0))
      *p++ = OSSL_PARAM_construct_utf8_string(OSSL_MAC_PARAM_properties, (char *)key->propq, 0);
    *p = OSSL_PARAM_construct_end();
    p = params;
    hctx->hmac_digest_used = 1;
  }
  ret = EVP_MAC_init(mctx, sk_prf, n, p) == 1 && EVP_MAC_update(mctx, opt_rand, n) == 1 && EVP_MAC_update(mctx, msg, msg_len) == 1 && EVP_MAC_final(mctx, mac, ((void *)0), (sizeof((mac)))) == 1 && WPACKET_memcpy(pkt, mac, n);
  OPENSSL_cleanse(mac, (sizeof((mac))));
  return ret;
}

c_fn static int slh_prf_sha256(SLH_DSA_HASH_CTX * hctx, const uint8_t * pk_seed, const uint8_t * sk_seed, const uint8_t * adrs, uint8_t * out, size_t out_len) {
  SHA256_CTX * sctx = (SHA256_CTX *)(hctx->scratch);
  size_t n = hctx->key->params->n;
  *sctx = *((SHA256_CTX *)hctx->shactx_pkseed);
  SHA256_Update(sctx, adrs, 22);
  SHA256_Update(sctx, sk_seed, n);
  (sctx)->md_len = (unsigned int)n;
  SHA256_Final(out, sctx);
  return 1;
}

c_fn static int slh_wots_pk_gen_sha2(SLH_DSA_HASH_CTX * hctx, const uint8_t * sk_seed, const uint8_t * pk_seed, uint8_t * adrs, uint8_t * pk_out, size_t pk_out_len) {
  int ret = 0;
  size_t n = hctx->key->params->n;
  size_t i;
  size_t j = 0;
  size_t len = (2 * (n) + 3);
  uint8_t sk[32];
  SHA256_CTX * sctx = (SHA256_CTX *)(hctx->shactx_pkseed);
  SHA256_CTX * ctx = (SHA256_CTX *)(hctx->scratch);
  const SLH_ADRS_FUNC * adrsf = hctx->key->adrs_func;
  uint8_t sk_adrs[32];
  OSSL_SLH_ADRS_FUNC_set_chain_address * set_chain_address = adrsf->set_chain_address;
  OSSL_SLH_ADRS_FUNC_set_hash_address * set_hash_address = adrsf->set_hash_address;
  adrsf->copy(sk_adrs, adrs);
  adrsf->set_type_and_clear(sk_adrs, 5);
  adrsf->copy_keypair_address(sk_adrs, adrs);
  for (i = 0; i < len; ++i) {
    set_chain_address(sk_adrs, (uint32_t)i);
    *ctx = *sctx;
    SHA256_Update(ctx, sk_adrs, 22);
    SHA256_Update(ctx, sk_seed, n);
    (ctx)->md_len = (unsigned int)n;
    SHA256_Final(sk, ctx);
    set_chain_address(adrs, (uint32_t)i);
    for (j = 0; j < 15; ++j) {
      set_hash_address(adrs, (uint32_t)j);
      *ctx = *sctx;
      SHA256_Update(ctx, adrs, 22);
      SHA256_Update(ctx, sk, n);
      (ctx)->md_len = (unsigned int)n;
      SHA256_Final(sk, ctx);
    }
    memcpy(pk_out, sk, n);
    pk_out += n;
  }
  ret = 1;
  OPENSSL_cleanse(sk, (sizeof((sk))));
  return ret;
}

c_fn static int slh_wots_pk_gen_shake(SLH_DSA_HASH_CTX * hctx, const uint8_t * sk_seed, const uint8_t * pk_seed, uint8_t * adrs, uint8_t * pk_out, size_t pk_out_len) {
  int ret = 0;
  size_t n = hctx->key->params->n;
  size_t i;
  size_t j = 0;
  size_t len = (2 * (n) + 3);
  uint8_t sk[32];
  const SLH_ADRS_FUNC * adrsf = hctx->key->adrs_func;
  uint8_t sk_adrs[32];
  OSSL_SLH_ADRS_FUNC_set_chain_address * set_chain_address = adrsf->set_chain_address;
  OSSL_SLH_ADRS_FUNC_set_hash_address * set_hash_address = adrsf->set_hash_address;
  KECCAK1600_CTX * sctx = (KECCAK1600_CTX *)(hctx->shactx_pkseed);
  KECCAK1600_CTX * ctx = (KECCAK1600_CTX *)(hctx->scratch);
  adrsf->copy(sk_adrs, adrs);
  adrsf->set_type_and_clear(sk_adrs, 5);
  adrsf->copy_keypair_address(sk_adrs, adrs);
  for (i = 0; i < len; ++i) {
    set_chain_address(sk_adrs, (uint32_t)i);
    *ctx = *sctx;
    ossl_sha3_absorb(ctx, sk_adrs, 32);
    ossl_sha3_absorb(ctx, sk_seed, n);
    ossl_sha3_squeeze(ctx, sk, n);
    set_chain_address(adrs, (uint32_t)i);
    for (j = 0; j < 15; ++j) {
      set_hash_address(adrs, (uint32_t)j);
      *ctx = *sctx;
      ossl_sha3_absorb(ctx, adrs, 32);
      ossl_sha3_absorb(ctx, sk, n);
      ossl_sha3_squeeze(ctx, sk, n);
    }
    memcpy(pk_out, sk, n);
    pk_out += n;
  }
  ret = 1;
  OPENSSL_cleanse(sk, (sizeof((sk))));
  return ret;
}

c_fn static int slh_f_sha256(SLH_DSA_HASH_CTX * hctx, const uint8_t * pk_seed, const uint8_t * adrs, const uint8_t * m1, size_t m1_len, uint8_t * out, size_t out_len) {
  SHA256_CTX * sctx = (SHA256_CTX *)(hctx->scratch);
  *sctx = *((SHA256_CTX *)hctx->shactx_pkseed);
  SHA256_Update(sctx, adrs, 22);
  SHA256_Update(sctx, m1, m1_len);
  (sctx)->md_len = (unsigned int)hctx->key->params->n;
  SHA256_Final(out, sctx);
  return 1;
}

c_fn static int slh_h_sha256(SLH_DSA_HASH_CTX * hctx, const uint8_t * pk_seed, const uint8_t * adrs, const uint8_t * m1, const uint8_t * m2, uint8_t * out, size_t out_len) {
  SHA256_CTX * sctx = (SHA256_CTX *)(hctx->scratch);
  const SLH_DSA_PARAMS * prms = hctx->key->params;
  size_t n = prms->n;
  *sctx = *((SHA256_CTX *)hctx->shactx_pkseed);
  SHA256_Update(sctx, adrs, 22);
  SHA256_Update(sctx, m1, n);
  SHA256_Update(sctx, m2, n);
  (sctx)->md_len = (unsigned int)n;
  SHA256_Final(out, sctx);
  return 1;
}

c_fn static int slh_h_sha512(SLH_DSA_HASH_CTX * hctx, const uint8_t * pk_seed, const uint8_t * adrs, const uint8_t * m1, const uint8_t * m2, uint8_t * out, size_t out_len) {
  SHA512_CTX * sctx = (SHA512_CTX *)(hctx->scratch);
  const SLH_DSA_PARAMS * prms = hctx->key->params;
  size_t n = prms->n;
  SHA512_Init(sctx);
  SHA512_Update(sctx, pk_seed, n);
  SHA512_Update(sctx, zeros, 128 - n);
  SHA512_Update(sctx, adrs, 22);
  SHA512_Update(sctx, m1, n);
  SHA512_Update(sctx, m2, n);
  (sctx)->md_len = (unsigned int)n;
  SHA512_Final(out, sctx);
  return 1;
}

c_fn static int slh_t_sha256(SLH_DSA_HASH_CTX * hctx, const uint8_t * pk_seed, const uint8_t * adrs, const uint8_t * ml, size_t ml_len, uint8_t * out, size_t out_len) {
  SHA256_CTX * sctx = (SHA256_CTX *)(hctx->scratch);
  *sctx = *((SHA256_CTX *)hctx->shactx_pkseed);
  SHA256_Update(sctx, adrs, 22);
  SHA256_Update(sctx, ml, ml_len);
  (sctx)->md_len = (unsigned int)hctx->key->params->n;
  SHA256_Final(out, sctx);
  return 1;
}

c_fn static int slh_t_sha512(SLH_DSA_HASH_CTX * hctx, const uint8_t * pk_seed, const uint8_t * adrs, const uint8_t * ml, size_t ml_len, uint8_t * out, size_t out_len) {
  SHA512_CTX * sctx = (SHA512_CTX *)(hctx->scratch);
  const SLH_DSA_PARAMS * prms = hctx->key->params;
  size_t n = prms->n;
  SHA512_Init(sctx);
  SHA512_Update(sctx, pk_seed, n);
  SHA512_Update(sctx, zeros, 128 - n);
  SHA512_Update(sctx, adrs, 22);
  SHA512_Update(sctx, ml, ml_len);
  (sctx)->md_len = (unsigned int)hctx->key->params->n;
  SHA512_Final(out, sctx);
  return 1;
}

c_fn static int slh_hash_shake_precache(SLH_DSA_HASH_CTX * hctx, const uint8_t * pkseed, size_t n) {
  KECCAK1600_CTX * ctx = ((void *)0);
  KECCAK1600_CTX * seedctx = ((void *)0);
  KECCAK1600_CTX * scratch = ((void *)0);
  ctx = ossl_shake256_new();
  if (ctx == ((void *)0))
    return 0;
  seedctx = CRYPTO_memdup((ctx), (sizeof((*ctx))), "crypto/slh_dsa/slh_hash.c", 436);
  scratch = CRYPTO_malloc((sizeof((*scratch))), "crypto/slh_dsa/slh_hash.c", 437);
  if (seedctx == ((void *)0) || scratch == ((void *)0)) {
    CRYPTO_free(ctx, "crypto/slh_dsa/slh_hash.c", 439);
    CRYPTO_free(seedctx, "crypto/slh_dsa/slh_hash.c", 440);
    CRYPTO_free(scratch, "crypto/slh_dsa/slh_hash.c", 441);
    return 0;
  }
  ossl_sha3_absorb(seedctx, pkseed, n);
  hctx->shactx = (void *)ctx;
  hctx->shactx_pkseed = (void *)seedctx;
  hctx->shactx_len = (sizeof((*ctx)));
  hctx->scratch = (void *)scratch;
  hctx->scratch_len = (sizeof((*scratch)));
  return 1;
}

c_fn static int slh_hash_shake_dup(SLH_DSA_HASH_CTX * dst, const SLH_DSA_HASH_CTX * src) {
  if (src->shactx != ((void *)0)) {
    dst->shactx = CRYPTO_memdup((src->shactx), (sizeof(KECCAK1600_CTX)), "crypto/slh_dsa/slh_hash.c", 456);
    if (dst->shactx == ((void *)0))
      return 0;
  }
  if (src->shactx_pkseed != ((void *)0)) {
    dst->shactx_pkseed = CRYPTO_memdup((src->shactx_pkseed), (sizeof(KECCAK1600_CTX)), "crypto/slh_dsa/slh_hash.c", 461);
    if (dst->shactx_pkseed == ((void *)0)) {
      CRYPTO_free(dst->shactx, "crypto/slh_dsa/slh_hash.c", 463);
      dst->shactx = ((void *)0);
      return 0;
    }
  }
  dst->shactx_len = src->shactx_len;
  if (dst->shactx_pkseed != ((void *)0)) {
    dst->scratch = CRYPTO_malloc((sizeof(KECCAK1600_CTX)), "crypto/slh_dsa/slh_hash.c", 471);
    if (dst->scratch == ((void *)0))
      return 0;
    dst->scratch_len = (sizeof(KECCAK1600_CTX));
  } else {
    dst->scratch = ((void *)0);
    dst->scratch_len = 0;
  }
  return 1;
}

c_fn static int slh_hash_sha256_precache(SLH_DSA_HASH_CTX * hctx, const uint8_t * pkseed, size_t n) {
  SHA256_CTX * ctx = CRYPTO_zalloc((sizeof((*ctx))), "crypto/slh_dsa/slh_hash.c", 484);
  size_t scratch_len = (sizeof(SHA512_CTX));
  if (ctx == ((void *)0))
    return 0;
  if ((hctx->scratch = CRYPTO_malloc(scratch_len, "crypto/slh_dsa/slh_hash.c", 490)) == ((void *)0)) {
    CRYPTO_free(ctx, "crypto/slh_dsa/slh_hash.c", 491);
    return 0;
  }
  hctx->scratch_len = scratch_len;
  SHA256_Init(ctx);
  SHA256_Update(ctx, pkseed, n);
  SHA256_Update(ctx, zeros, 64 - n);
  hctx->shactx_pkseed = (void *)ctx;
  hctx->shactx_len = (sizeof((*ctx)));
  return 1;
}

c_fn static int slh_hash_sha256_dup(SLH_DSA_HASH_CTX * dst, const SLH_DSA_HASH_CTX * src) {
  if (src->shactx_pkseed != ((void *)0)) {
    dst->shactx_pkseed = CRYPTO_memdup((src->shactx_pkseed), (sizeof(SHA256_CTX)), "crypto/slh_dsa/slh_hash.c", 506);
    if (dst->shactx_pkseed == ((void *)0))
      return 0;
  }
  dst->shactx_len = src->shactx_len;
  if (dst->shactx_pkseed != ((void *)0)) {
    dst->scratch = CRYPTO_malloc((sizeof(SHA512_CTX)), "crypto/slh_dsa/slh_hash.c", 517);
    if (dst->scratch == ((void *)0))
      return 0;
    dst->scratch_len = (sizeof(SHA512_CTX));
  } else {
    dst->scratch = ((void *)0);
    dst->scratch_len = 0;
  }
  return 1;
}

c_fn const SLH_HASH_FUNC * ossl_slh_get_hash_fn(int is_shake, int security_category) {
  static const SLH_HASH_FUNC methods[3] = { {
      slh_hash_shake_precache, slh_hash_shake_dup, slh_hmsg_shake, slh_prf_shake, slh_prf_msg_shake, slh_f_shake, slh_h_shake, slh_f_shake,
      slh_wots_pk_gen_shake
    }, {
      slh_hash_sha256_precache, slh_hash_sha256_dup, slh_hmsg_sha256, slh_prf_sha256, slh_prf_msg_sha2, slh_f_sha256, slh_h_sha256, slh_t_sha256,
      slh_wots_pk_gen_sha2
    }, {
      slh_hash_sha256_precache, slh_hash_sha256_dup, slh_hmsg_sha512, slh_prf_sha256, slh_prf_msg_sha2, slh_f_sha256, slh_h_sha512, slh_t_sha512,
      slh_wots_pk_gen_sha2
    } };
  return &methods[is_shake ? 0 : (security_category == 1 ? 1 : 2)];
}

c_tu_end sourceTU

end OpenSSL.CryptoSlhDsa.SlhHash
