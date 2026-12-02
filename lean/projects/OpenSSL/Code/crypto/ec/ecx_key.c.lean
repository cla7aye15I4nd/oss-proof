import C99.DSL

set_option maxRecDepth 2000000
set_option maxHeartbeats 0

namespace OpenSSL.CryptoEc.EcxKey

open C99

c_tu_begin sourceTU "crypto/ec/ecx_key.c"


c_typedef unsigned long size_t;

c_typedef unsigned char __uint8_t;

c_typedef __uint8_t uint8_t;

c_fwd struct ossl_lib_ctx_st;

c_typedef struct ossl_lib_ctx_st OSSL_LIB_CTX;

c_pp "void * CRYPTO_zalloc(size_t, const char *, int) __attribute__((malloc));"
c_proto void * CRYPTO_zalloc(size_t num, const char * file, int line);

c_proto char * CRYPTO_strdup(const char * str, const char * file, int line);

c_proto void CRYPTO_free(void * ptr, const char * file, int line);

c_pp "void * CRYPTO_secure_zalloc(size_t, const char *, int) __attribute__((malloc));"
c_proto void * CRYPTO_secure_zalloc(size_t num, const char * file, int line);

c_proto void CRYPTO_secure_clear_free(void * ptr, size_t num, const char * file, int line);

c_proto void ERR_new(void);

c_proto void ERR_set_debug(const char * file, int line, const char * func);

c_proto void ERR_set_error(int lib, int reason, const char * fmt, ...);

c_enum memory_order {
  memory_order_relaxed = 0,
  memory_order_consume = 1,
  memory_order_acquire = 2,
  memory_order_release = 3,
  memory_order_acq_rel = 4,
  memory_order_seq_cst = 5
};

c_typedef struct {
  _Atomic(int) val;
} CRYPTO_REF_COUNT;

c_fn static inline _Bool CRYPTO_UP_REF(CRYPTO_REF_COUNT * refcnt, int * ret) {
  *ret = __c11_atomic_fetch_add(&refcnt->val, 1, memory_order_relaxed) + 1;
  return 1;
}

c_fn static inline int CRYPTO_DOWN_REF(CRYPTO_REF_COUNT * refcnt, int * ret) {
  *ret = __c11_atomic_fetch_sub(&refcnt->val, 1, memory_order_release) - 1;
  if (*ret == 0)
    __c11_atomic_thread_fence(memory_order_acquire);
  return 1;
}

c_pp "__attribute__((unused))"
c_fn static inline int CRYPTO_NEW_REF(CRYPTO_REF_COUNT * refcnt, int n) {
  refcnt->val = n;
  return 1;
}

c_pp "__attribute__((unused))"
c_fn static inline void CRYPTO_FREE_REF(CRYPTO_REF_COUNT * refcnt) {
}

c_fwd struct ecx_key_st;

c_typedef struct ecx_key_st ECX_KEY;

c_typedef enum { ECX_KEY_TYPE_X25519, ECX_KEY_TYPE_X448, ECX_KEY_TYPE_ED25519, ECX_KEY_TYPE_ED448 } ECX_KEY_TYPE;

c_struct ecx_key_st {
  OSSL_LIB_CTX * libctx;
  char * propq;
  unsigned int haspubkey : 1;
  unsigned char pubkey[57];
  unsigned char * privkey;
  size_t keylen;
  ECX_KEY_TYPE type;
  CRYPTO_REF_COUNT references;
};

c_proto int ossl_x25519(uint8_t * out_shared_key, const uint8_t * private_key, const uint8_t * peer_public_value);

c_proto int ossl_x448(uint8_t * out_shared_key, const uint8_t * private_key, const uint8_t * peer_public_value);

c_fn ECX_KEY * ossl_ecx_key_new(OSSL_LIB_CTX * libctx, ECX_KEY_TYPE type, int haspubkey, const char * propq) {
  ECX_KEY * ret = CRYPTO_zalloc((sizeof((*ret))), "crypto/ec/ecx_key.c", 23);
  if (ret == ((void *)0))
    return ((void *)0);
  ret->libctx = libctx;
  ret->haspubkey = haspubkey;
  switch (type) {
  case ECX_KEY_TYPE_X25519:
    ret->keylen = 32;
  break;
  case ECX_KEY_TYPE_X448:
    ret->keylen = 56;
  break;
  case ECX_KEY_TYPE_ED25519:
    ret->keylen = 32;
  break;
  case ECX_KEY_TYPE_ED448:
    ret->keylen = 57;
  break;
  }
  ret->type = type;
  if (!CRYPTO_NEW_REF(&ret->references, 1))
    goto err;
  if (propq != ((void *)0)) {
    ret->propq = CRYPTO_strdup(propq, "crypto/ec/ecx_key.c", 50);
    if (ret->propq == ((void *)0))
      goto err;
  }
  return ret;
  err:
  if (ret != ((void *)0)) {
    CRYPTO_free(ret->propq, "crypto/ec/ecx_key.c", 57);
    CRYPTO_FREE_REF(&ret->references);
  }
  CRYPTO_free(ret, "crypto/ec/ecx_key.c", 60);
  return ((void *)0);
}

c_fn void ossl_ecx_key_free(ECX_KEY * key) {
  int i;
  if (key == ((void *)0))
    return;
  CRYPTO_DOWN_REF(&key->references, &i);
  ((void)0);
  ;
  if (i > 0)
    return;
  ;
  CRYPTO_free(key->propq, "crypto/ec/ecx_key.c", 77);
  CRYPTO_secure_clear_free(key->privkey, key->keylen, "crypto/ec/ecx_key.c", 81);
  CRYPTO_FREE_REF(&key->references);
  CRYPTO_free(key, "crypto/ec/ecx_key.c", 83);
}

c_fn void ossl_ecx_key_set0_libctx(ECX_KEY * key, OSSL_LIB_CTX * libctx) {
  key->libctx = libctx;
}

c_fn int ossl_ecx_key_up_ref(ECX_KEY * key) {
  int i;
  if (!CRYPTO_UP_REF(&key->references, &i))
    return 0;
  ((void)0);
  ;
  ;
  return ((i > 1) ? 1 : 0);
}

c_fn unsigned char * ossl_ecx_key_allocate_privkey(ECX_KEY * key) {
  key->privkey = CRYPTO_secure_zalloc(key->keylen, "crypto/ec/ecx_key.c", 105);
  return key->privkey;
}

c_fn int ossl_ecx_compute_key(ECX_KEY * peer, ECX_KEY * priv, size_t keylen, unsigned char * secret, size_t * secretlen, size_t outlen) {
  if (priv == ((void *)0) || priv->privkey == ((void *)0) || peer == ((void *)0)) {
    (ERR_new(), ERR_set_debug("crypto/ec/ecx_key.c", 116, __func__), ERR_set_error)((57), (128), ((void *)0));
    return 0;
  }
  if (!__builtin_expect(!!((keylen == 32 || keylen == 56) != 0), 1)) {
    (ERR_new(), ERR_set_debug("crypto/ec/ecx_key.c", 122, __func__), ERR_set_error)((57), (105), ((void *)0));
    return 0;
  }
  if (secret == ((void *)0)) {
    *secretlen = keylen;
    return 1;
  }
  if (outlen < keylen) {
    (ERR_new(), ERR_set_debug("crypto/ec/ecx_key.c", 131, __func__), ERR_set_error)((57), (106), ((void *)0));
    return 0;
  }
  if (keylen == 32) {
    if (ossl_x25519(secret, priv->privkey, peer->pubkey) == 0) {
      (ERR_new(), ERR_set_debug("crypto/ec/ecx_key.c", 146, __func__), ERR_set_error)((57), (164), ((void *)0));
      return 0;
    }
  } else {
    if (ossl_x448(secret, priv->privkey, peer->pubkey) == 0) {
      (ERR_new(), ERR_set_debug("crypto/ec/ecx_key.c", 160, __func__), ERR_set_error)((57), (164), ((void *)0));
      return 0;
    }
  }
  *secretlen = keylen;
  return 1;
}

c_tu_end sourceTU

end OpenSSL.CryptoEc.EcxKey
