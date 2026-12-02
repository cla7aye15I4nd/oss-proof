import C99.DSL

set_option maxRecDepth 2000000
set_option maxHeartbeats 0

namespace OpenSSL.CryptoSlhDsa.SlhDsaKey

open C99

c_tu_begin sourceTU "crypto/slh_dsa/slh_dsa_key.c"


c_typedef unsigned long size_t;

c_pp "extern void * memcpy(void *restrict, const void *restrict, size_t) __attribute__((nothrow, nonnull(1, 2)));"
c_proto extern void * memcpy(void * __dest, const void * __src, size_t __n);

c_pp "extern int memcmp(const void *, const void *, size_t) __attribute__((nothrow, pure, nonnull(1, 2)));"
c_proto extern int memcmp(const void * __s1, const void * __s2, size_t __n);

c_typedef unsigned char __uint8_t;

c_typedef unsigned int __uint32_t;

c_typedef unsigned long __uint64_t;

c_typedef __uint8_t uint8_t;

c_typedef __uint32_t uint32_t;

c_typedef __uint64_t uint64_t;

c_fwd struct bio_st;

c_typedef struct bio_st BIO;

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

c_proto int OPENSSL_strcasecmp(const char * s1, const char * s2);

c_pp "void * CRYPTO_zalloc(size_t, const char *, int) __attribute__((malloc));"
c_proto void * CRYPTO_zalloc(size_t num, const char * file, int line);

c_proto char * CRYPTO_strdup(const char * str, const char * file, int line);

c_proto void CRYPTO_free(void * ptr, const char * file, int line);

c_proto void OPENSSL_cleanse(void * ptr, size_t len);

c_proto int CRYPTO_memcmp(const void * in_a, const void * in_b, size_t len);

c_proto int BIO_printf(BIO * bio, const char * format, ...);

c_proto void ERR_new(void);

c_proto void ERR_set_debug(const char * file, int line, const char * func);

c_proto void ERR_set_error(int lib, int reason, const char * fmt, ...);

c_proto int OSSL_PARAM_get_octet_string(const OSSL_PARAM * p, void * * val, size_t max_len, size_t * used_len);

c_proto EVP_MD * EVP_MD_fetch(OSSL_LIB_CTX * ctx, const char * algorithm, const char * properties);

c_proto int EVP_MD_up_ref(EVP_MD * md);

c_proto void EVP_MD_free(EVP_MD * md);

c_proto EVP_MAC * EVP_MAC_fetch(OSSL_LIB_CTX * libctx, const char * algorithm, const char * properties);

c_proto int EVP_MAC_up_ref(EVP_MAC * mac);

c_proto void EVP_MAC_free(EVP_MAC * mac);

c_proto int RAND_priv_bytes_ex(OSSL_LIB_CTX * ctx, unsigned char * buf, size_t num, unsigned int strength);

c_proto int RAND_bytes_ex(OSSL_LIB_CTX * ctx, unsigned char * buf, size_t num, unsigned int strength);

c_fwd struct slh_dsa_hash_ctx_st;

c_typedef struct slh_dsa_hash_ctx_st SLH_DSA_HASH_CTX;

c_fwd struct slh_dsa_key_st;

c_typedef struct slh_dsa_key_st SLH_DSA_KEY;

c_proto void ossl_slh_dsa_key_free(SLH_DSA_KEY * key);

c_proto void ossl_slh_dsa_key_reset(SLH_DSA_KEY * key);

c_proto const uint8_t * ossl_slh_dsa_key_get_pub(const SLH_DSA_KEY * key);

c_proto const uint8_t * ossl_slh_dsa_key_get_priv(const SLH_DSA_KEY * key);

c_proto size_t ossl_slh_dsa_key_get_pub_len(const SLH_DSA_KEY * key);

c_proto size_t ossl_slh_dsa_key_get_priv_len(const SLH_DSA_KEY * key);

c_proto const char * ossl_slh_dsa_key_get_name(const SLH_DSA_KEY * key);

c_proto SLH_DSA_HASH_CTX * ossl_slh_dsa_hash_ctx_new(const SLH_DSA_KEY * key);

c_proto void ossl_slh_dsa_hash_ctx_free(SLH_DSA_HASH_CTX * ctx);

c_proto int ossl_slh_dsa_hash_ctx_prehash_pk_seed(SLH_DSA_HASH_CTX * ctx, const uint8_t * pkseed, size_t n);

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

c_proto const SLH_ADRS_FUNC * ossl_slh_get_adrs_fn(int is_compressed);

c_struct buf_mem_st {
  size_t length;
  char * data;
  size_t max;
  unsigned long flags;
};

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

c_proto const SLH_HASH_FUNC * ossl_slh_get_hash_fn(int is_shake, int security_category);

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

c_proto const SLH_DSA_PARAMS * ossl_slh_dsa_params_get(const char * alg);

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

c_proto int ossl_bio_print_labeled_buf(BIO * out, const char * label, const unsigned char * buf, size_t buflen);

c_proto static int slh_dsa_compute_pk_root(SLH_DSA_HASH_CTX * ctx, SLH_DSA_KEY * out, int verify);

c_fn static void slh_dsa_key_hash_cleanup(SLH_DSA_KEY * key) {
  CRYPTO_free(key->propq, "crypto/slh_dsa/slh_dsa_key.c", 25);
  EVP_MD_free(key->md_sha512);
  EVP_MD_free(key->md);
  EVP_MAC_free(key->hmac);
  key->md = ((void *)0);
  key->md_sha512 = ((void *)0);
}

c_fn static int slh_dsa_key_hash_init(SLH_DSA_KEY * key) {
  int is_shake = key->params->is_shake;
  int security_category = key->params->security_category;
  const char * digest_alg = is_shake ? "SHAKE-256" : "SHA2-256";
  key->md = EVP_MD_fetch(key->libctx, digest_alg, key->propq);
  if (key->md == ((void *)0))
    return 0;
  if (is_shake == 0) {
    if (security_category != 1) {
      key->md_sha512 = EVP_MD_fetch(key->libctx, "SHA2-512", key->propq);
      if (key->md_sha512 == ((void *)0))
        goto err;
    }
    key->hmac = EVP_MAC_fetch(key->libctx, "HMAC", key->propq);
    if (key->hmac == ((void *)0))
      goto err;
  }
  key->adrs_func = ossl_slh_get_adrs_fn(is_shake == 0);
  key->hash_func = ossl_slh_get_hash_fn(is_shake, security_category);
  return 1;
  err:
  return 0;
}

c_fn static void slh_dsa_key_hash_dup(SLH_DSA_KEY * dst, const SLH_DSA_KEY * src) {
  if (src->md_sha512 != ((void *)0))
    EVP_MD_up_ref(src->md_sha512);
  if (src->md != ((void *)0))
    EVP_MD_up_ref(src->md);
  if (src->hmac != ((void *)0))
    EVP_MAC_up_ref(src->hmac);
}

c_fn OSSL_LIB_CTX * ossl_slh_dsa_key_get0_libctx(const SLH_DSA_KEY * key) {
  return key != ((void *)0) ? key->libctx : ((void *)0);
}

c_fn SLH_DSA_KEY * ossl_slh_dsa_key_new(OSSL_LIB_CTX * libctx, const char * propq, const char * alg) {
  SLH_DSA_KEY * ret;
  const SLH_DSA_PARAMS * params = ossl_slh_dsa_params_get(alg);
  if (params == ((void *)0))
    return ((void *)0);
  ret = CRYPTO_zalloc((sizeof((*ret))), "crypto/slh_dsa/slh_dsa_key.c", 102);
  if (ret != ((void *)0)) {
    ret->libctx = libctx;
    ret->params = params;
    if (propq != ((void *)0)) {
      ret->propq = CRYPTO_strdup(propq, "crypto/slh_dsa/slh_dsa_key.c", 107);
      if (ret->propq == ((void *)0))
        goto err;
    }
    if (!slh_dsa_key_hash_init(ret))
      goto err;
  }
  return ret;
  err:
  ossl_slh_dsa_key_free(ret);
  return ((void *)0);
}

c_fn void ossl_slh_dsa_key_free(SLH_DSA_KEY * key) {
  if (key == ((void *)0))
    return;
  slh_dsa_key_hash_cleanup(key);
  OPENSSL_cleanse(&key->priv, (sizeof((key->priv))) >> 1);
  CRYPTO_free(key, "crypto/slh_dsa/slh_dsa_key.c", 130);
}

c_fn SLH_DSA_KEY * ossl_slh_dsa_key_dup(const SLH_DSA_KEY * src, int selection) {
  SLH_DSA_KEY * ret = ((void *)0);
  if (src == ((void *)0))
    return ((void *)0);
  ret = CRYPTO_zalloc((sizeof((*ret))), "crypto/slh_dsa/slh_dsa_key.c", 148);
  if (ret != ((void *)0)) {
    *ret = *src;
    ret->propq = ((void *)0);
    ret->pub = ((void *)0);
    ret->has_priv = 0;
    slh_dsa_key_hash_dup(ret, src);
    if (src->propq != ((void *)0)) {
      ret->propq = CRYPTO_strdup(src->propq, "crypto/slh_dsa/slh_dsa_key.c", 156);
      if (ret->propq == ((void *)0))
        goto err;
    }
    if ((selection & (1 | 2)) != 0) {
      if (src->pub != ((void *)0))
        ret->pub = ((ret)->priv + (ret)->params->n * 2);
      if ((selection & 1) != 0)
        ret->has_priv = src->has_priv;
    }
  }
  return ret;
  err:
  ossl_slh_dsa_key_free(ret);
  return ((void *)0);
}

c_fn int ossl_slh_dsa_key_equal(const SLH_DSA_KEY * key1, const SLH_DSA_KEY * key2, int selection) {
  int key_checked = 0;
  if (key1->params != key2->params)
    return 0;
  if ((selection & (1 | 2)) != 0) {
    if ((selection & 2) != 0) {
      if (key1->pub != ((void *)0) && key2->pub != ((void *)0)) {
        if (memcmp(key1->pub, key2->pub, key1->params->pk_len) != 0)
          return 0;
        key_checked = 1;
      }
    }
    if (!key_checked && (selection & 1) != 0) {
      if (key1->has_priv && key2->has_priv) {
        if (CRYPTO_memcmp(key1->priv, key2->priv, key1->params->pk_len) != 0)
          return 0;
        key_checked = 1;
      }
    }
    return key_checked;
  }
  return 1;
}

c_fn int ossl_slh_dsa_key_has(const SLH_DSA_KEY * key, int selection) {
  if ((selection & (1 | 2)) != 0) {
    if (key->pub == ((void *)0))
      return 0;
    if ((selection & 1) != 0 && key->has_priv == 0)
      return 0;
    return 1;
  }
  return 0;
}

c_fn int ossl_slh_dsa_key_pairwise_check(const SLH_DSA_KEY * key) {
  int ret;
  SLH_DSA_HASH_CTX * ctx = ((void *)0);
  if (key->pub == ((void *)0) || key->has_priv == 0)
    return 0;
  ctx = ossl_slh_dsa_hash_ctx_new(key);
  if (ctx == ((void *)0))
    return 0;
  ret = slh_dsa_compute_pk_root(ctx, (SLH_DSA_KEY *)key, 1);
  ossl_slh_dsa_hash_ctx_free(ctx);
  return ret;
}

c_fn void ossl_slh_dsa_key_reset(SLH_DSA_KEY * key) {
  key->pub = ((void *)0);
  if (key->has_priv) {
    key->has_priv = 0;
    OPENSSL_cleanse(key->priv, (sizeof((key->priv))));
  }
}

c_fn int ossl_slh_dsa_key_fromdata(SLH_DSA_KEY * key, const OSSL_PARAM * param_pub, const OSSL_PARAM * param_priv, int include_private) {
  size_t priv_len;
  size_t key_len;
  size_t data_len = 0;
  void * p;
  if (key == ((void *)0))
    return 0;
  priv_len = ossl_slh_dsa_key_get_priv_len(key);
  key_len = priv_len >> 1;
  if (include_private) {
    if (param_priv != ((void *)0)) {
      p = key->priv;
      if (!OSSL_PARAM_get_octet_string(param_priv, &p, priv_len, &data_len))
        return 0;
      if (data_len == priv_len) {
        key->has_priv = 1;
        key->pub = ((key)->priv + (key)->params->n * 2);
        return 1;
      }
      if (data_len != key_len)
        goto err;
      key->has_priv = 1;
    }
  }
  p = ((key)->priv + (key)->params->n * 2);
  if (param_pub == ((void *)0) || !OSSL_PARAM_get_octet_string(param_pub, &p, key_len, &data_len) || data_len != key_len)
    goto err;
  key->pub = p;
  return 1;
  err:
  OPENSSL_cleanse(key->priv, (sizeof((key->priv))));
  ossl_slh_dsa_key_reset(key);
  return 0;
}

c_fn static int slh_dsa_compute_pk_root(SLH_DSA_HASH_CTX * ctx, SLH_DSA_KEY * out, int validate) {
  const SLH_DSA_KEY * key = ctx->key;
  const SLH_ADRS_FUNC * adrsf = key->adrs_func;
  uint8_t adrs[32];
  const SLH_DSA_PARAMS * params = key->params;
  size_t n = params->n;
  uint8_t pk_root[32];
  uint8_t * dst;
  adrsf->zero(adrs);
  adrsf->set_layer_address(adrs, params->d - 1);
  dst = validate ? pk_root : ((out)->priv + (out)->params->n * 3);
  return ossl_slh_xmss_node(ctx, ((key)->priv), 0, params->hm, ((key)->priv + (key)->params->n * 2), adrs, dst, n) && (validate == 0 || memcmp(dst, ((out)->priv + (out)->params->n * 3), n) == 0);
}

c_fn int ossl_slh_dsa_generate_key(SLH_DSA_HASH_CTX * ctx, SLH_DSA_KEY * out, OSSL_LIB_CTX * lib_ctx, const uint8_t * entropy, size_t entropy_len) {
  size_t n = out->params->n;
  size_t secret_key_len = 2 * n;
  size_t pk_seed_len = n;
  size_t entropy_len_expected = secret_key_len + pk_seed_len;
  uint8_t * priv = ((out)->priv);
  uint8_t * pub = ((out)->priv + (out)->params->n * 2);
  if (entropy != ((void *)0) && entropy_len != 0) {
    if (entropy_len != entropy_len_expected)
      goto err;
    memcpy(priv, entropy, entropy_len_expected);
  } else {
    if (RAND_priv_bytes_ex(lib_ctx, priv, secret_key_len, 0) <= 0 || RAND_bytes_ex(lib_ctx, pub, pk_seed_len, 0) <= 0)
      goto err;
  }
  if (!ossl_slh_dsa_hash_ctx_prehash_pk_seed(ctx, pub, pk_seed_len) || !slh_dsa_compute_pk_root(ctx, out, 0))
    goto err;
  out->pub = pub;
  out->has_priv = 1;
  return 1;
  err:
  out->pub = ((void *)0);
  out->has_priv = 0;
  OPENSSL_cleanse(priv, secret_key_len);
  return 0;
}

c_fn int ossl_slh_dsa_key_type_matches(const SLH_DSA_KEY * key, const char * alg) {
  return (OPENSSL_strcasecmp(key->params->alg, alg) == 0);
}

c_fn const uint8_t * ossl_slh_dsa_key_get_pub(const SLH_DSA_KEY * key) {
  return key->pub;
}

c_fn size_t ossl_slh_dsa_key_get_pub_len(const SLH_DSA_KEY * key) {
  return 2 * key->params->n;
}

c_fn const uint8_t * ossl_slh_dsa_key_get_priv(const SLH_DSA_KEY * key) {
  return key->has_priv ? key->priv : ((void *)0);
}

c_fn size_t ossl_slh_dsa_key_get_priv_len(const SLH_DSA_KEY * key) {
  return 4 * key->params->n;
}

c_fn size_t ossl_slh_dsa_key_get_n(const SLH_DSA_KEY * key) {
  return key->params->n;
}

c_fn int ossl_slh_dsa_key_get_security_category(const SLH_DSA_KEY * key) {
  return key->params->security_category;
}

c_fn size_t ossl_slh_dsa_key_get_sig_len(const SLH_DSA_KEY * key) {
  return key->params->sig_len;
}

c_fn const char * ossl_slh_dsa_key_get_name(const SLH_DSA_KEY * key) {
  return key->params->alg;
}

c_fn int ossl_slh_dsa_key_get_type(const SLH_DSA_KEY * key) {
  return key->params->type;
}

c_fn int ossl_slh_dsa_set_priv(SLH_DSA_KEY * key, const uint8_t * priv, size_t priv_len) {
  if (ossl_slh_dsa_key_get_priv_len(key) != priv_len)
    return 0;
  memcpy(key->priv, priv, priv_len);
  key->has_priv = 1;
  key->pub = ((key)->priv + (key)->params->n * 2);
  return 1;
}

c_fn int ossl_slh_dsa_set_pub(SLH_DSA_KEY * key, const uint8_t * pub, size_t pub_len) {
  if (ossl_slh_dsa_key_get_pub_len(key) != pub_len)
    return 0;
  key->pub = ((key)->priv + (key)->params->n * 2);
  memcpy(key->pub, pub, pub_len);
  key->has_priv = 0;
  return 1;
}

c_fn int ossl_slh_dsa_key_to_text(BIO * out, const SLH_DSA_KEY * key, int selection) {
  const char * name;
  if (out == ((void *)0) || key == ((void *)0)) {
    (ERR_new(), ERR_set_debug("crypto/slh_dsa/slh_dsa_key.c", 492, __func__), ERR_set_error)((57), ((258 | ((1 << 18L) | (2 << 18L)))), ((void *)0));
    return 0;
  }
  name = ossl_slh_dsa_key_get_name(key);
  if (ossl_slh_dsa_key_get_pub(key) == ((void *)0)) {
    (ERR_new(), ERR_set_debug("crypto/slh_dsa/slh_dsa_key.c", 498, __func__), ERR_set_error)(57, 128, "no %s key material available", name);
    return 0;
  }
  if ((selection & 1) != 0) {
    if (ossl_slh_dsa_key_get_priv(key) == ((void *)0)) {
      (ERR_new(), ERR_set_debug("crypto/slh_dsa/slh_dsa_key.c", 505, __func__), ERR_set_error)(57, 128, "no %s key material available", name);
      return 0;
    }
    if (BIO_printf(out, "%s Private-Key:\x0a", name) <= 0)
      return 0;
    if (!ossl_bio_print_labeled_buf(out, "priv:", ossl_slh_dsa_key_get_priv(key), ossl_slh_dsa_key_get_priv_len(key)))
      return 0;
  } else
    if ((selection & 2) != 0) {
      if (BIO_printf(out, "%s Public-Key:\x0a", name) <= 0)
        return 0;
    }
  if (!ossl_bio_print_labeled_buf(out, "pub:", ossl_slh_dsa_key_get_pub(key), ossl_slh_dsa_key_get_pub_len(key)))
    return 0;
  return 1;
}

c_tu_end sourceTU

end OpenSSL.CryptoSlhDsa.SlhDsaKey
