import C99.DSL

set_option maxRecDepth 2000000
set_option maxHeartbeats 0

namespace OpenSSL.CryptoEcCurve448.Eddsa

open C99

c_tu_begin sourceTU "crypto/ec/curve448/eddsa.c"


c_typedef unsigned long size_t;

c_pp "extern void * memcpy(void *restrict, const void *restrict, size_t) __attribute__((nothrow, nonnull(1, 2)));"
c_proto extern void * memcpy(void * __dest, const void * __src, size_t __n);

c_typedef unsigned char __uint8_t;

c_typedef unsigned long __uint64_t;

c_typedef __uint8_t uint8_t;

c_typedef __uint64_t uint64_t;

c_fwd struct evp_md_st;

c_typedef struct evp_md_st EVP_MD;

c_fwd struct evp_md_ctx_st;

c_typedef struct evp_md_ctx_st EVP_MD_CTX;

c_fwd struct engine_st;

c_typedef struct engine_st ENGINE;

c_fwd struct ossl_lib_ctx_st;

c_typedef struct ossl_lib_ctx_st OSSL_LIB_CTX;

c_proto void OPENSSL_cleanse(void * ptr, size_t len);

c_proto EVP_MD_CTX * EVP_MD_CTX_new(void);

c_proto void EVP_MD_CTX_free(EVP_MD_CTX * ctx);

c_proto int EVP_DigestInit_ex(EVP_MD_CTX * ctx, const EVP_MD * type, ENGINE * impl);

c_proto int EVP_DigestUpdate(EVP_MD_CTX * ctx, const void * d, size_t cnt);

c_proto int EVP_DigestFinalXOF(EVP_MD_CTX * ctx, unsigned char * out, size_t outlen);

c_proto EVP_MD * EVP_MD_fetch(OSSL_LIB_CTX * ctx, const char * algorithm, const char * properties);

c_proto void EVP_MD_free(EVP_MD * md);

c_typedef uint64_t c448_word_t;

c_typedef uint64_t c448_bool_t;

c_typedef enum { C448_SUCCESS = -1, C448_FAILURE = 0 } c448_error_t;

c_fn static inline c448_error_t c448_succeed_if(c448_bool_t x) {
  return (c448_error_t)x;
}

c_typedef uint64_t word_t;

c_struct gf_s {
  word_t limb[8];
} c_aligned(16);

c_typedef struct gf_s gf[1];

c_pp "static inline void gf_weak_reduce(struct gf_s *) __attribute__((always_inline));"
c_proto static inline void gf_weak_reduce(struct gf_s * inout);

c_pp "static inline void gf_add_RAW(struct gf_s *, const struct gf_s *, const struct gf_s *) __attribute__((always_inline));"
c_pp "__attribute__((unused))"
c_fn static inline void gf_add_RAW(struct gf_s * out, const struct gf_s * a, const struct gf_s * b) {
  unsigned int i;
  for (i = 0; i < (64 / (sizeof(word_t))); i++)
    out->limb[i] = a->limb[i] + b->limb[i];
  gf_weak_reduce(out);
}

c_pp "static inline void gf_sub_RAW(struct gf_s *, const struct gf_s *, const struct gf_s *) __attribute__((always_inline));"
c_pp "__attribute__((unused))"
c_fn static inline void gf_sub_RAW(struct gf_s * out, const struct gf_s * a, const struct gf_s * b) {
  uint64_t co1 = ((1ULL << 56) - 1) * 2;
  uint64_t co2 = co1 - 2;
  unsigned int i;
  for (i = 0; i < (64 / (sizeof(word_t))); i++)
    out->limb[i] = a->limb[i] - b->limb[i] + ((i == (64 / (sizeof(word_t))) / 2) ? co2 : co1);
  gf_weak_reduce(out);
}

c_pp "static inline void gf_bias(struct gf_s *, int) __attribute__((always_inline));"
c_pp "__attribute__((unused))"
c_fn static inline void gf_bias(struct gf_s * a, int amt) {
}

c_pp "__attribute__((unused))"
c_fn static inline void gf_weak_reduce(struct gf_s * a) {
  uint64_t mask = (1ULL << 56) - 1;
  uint64_t tmp = a->limb[(64 / (sizeof(word_t))) - 1] >> 56;
  unsigned int i;
  a->limb[(64 / (sizeof(word_t))) / 2] += tmp;
  for (i = (64 / (sizeof(word_t))) - 1; i > 0; i.-)
    a->limb[i] = (a->limb[i] & mask) + (a->limb[i - 1] >> 56);
  a->limb[0] = (a->limb[0] & mask) + tmp;
}

c_typedef struct {
  gf a;
  gf b;
  gf c;
} niels_s;

c_typedef niels_s niels_t[1];

c_struct curve448_precomputed_s {
  niels_t table[80];
};

c_struct curve448_point_s {
  gf x;
  gf y;
  gf z;
  gf t;
};

c_typedef struct curve448_point_s curve448_point_t[1];

c_typedef struct curve448_precomputed_s curve448_precomputed_s;

c_struct curve448_scalar_s {
  c448_word_t limb[7];
};

c_typedef struct curve448_scalar_s curve448_scalar_t[1];

c_global extern const curve448_scalar_t ossl_curve448_scalar_zero;

c_global extern const struct curve448_precomputed_s * ossl_curve448_precomputed_base;

c_proto void ossl_curve448_scalar_decode_long(struct curve448_scalar_s * out, const unsigned char * ser, size_t ser_len);

c_proto void ossl_curve448_scalar_encode(unsigned char * ser, const struct curve448_scalar_s * s);

c_proto void ossl_curve448_scalar_add(struct curve448_scalar_s * out, const struct curve448_scalar_s * a, const struct curve448_scalar_s * b);

c_proto void ossl_curve448_scalar_sub(struct curve448_scalar_s * out, const struct curve448_scalar_s * a, const struct curve448_scalar_s * b);

c_proto void ossl_curve448_scalar_mul(struct curve448_scalar_s * out, const struct curve448_scalar_s * a, const struct curve448_scalar_s * b);

c_proto void ossl_curve448_scalar_halve(struct curve448_scalar_s * out, const struct curve448_scalar_s * a);

c_proto c448_bool_t ossl_curve448_point_eq(const struct curve448_point_s * a, const struct curve448_point_s * b);

c_proto void ossl_curve448_precomputed_scalarmul(struct curve448_point_s * scaled, const curve448_precomputed_s * base, const struct curve448_scalar_s * scalar);

c_proto void ossl_curve448_base_double_scalarmul_non_secret(struct curve448_point_s * combo, const struct curve448_scalar_s * scalar1, const struct curve448_point_s * base2, const struct curve448_scalar_s * scalar2);

c_proto void ossl_curve448_scalar_destroy(struct curve448_scalar_s * scalar);

c_proto void ossl_curve448_point_destroy(struct curve448_point_s * point);

c_proto void ossl_curve448_point_mul_by_ratio_and_encode_like_eddsa(uint8_t * enc, const struct curve448_point_s * p);

c_proto c448_error_t ossl_curve448_point_decode_like_eddsa_and_mul_by_ratio(struct curve448_point_s * p, const uint8_t * enc);

c_fn static c448_error_t oneshot_hash(OSSL_LIB_CTX * ctx, uint8_t * out, size_t outlen, const uint8_t * in, size_t inlen, const char * propq) {
  EVP_MD_CTX * hashctx = EVP_MD_CTX_new();
  EVP_MD * shake256 = ((void *)0);
  c448_error_t ret = C448_FAILURE;
  if (hashctx == ((void *)0))
    return C448_FAILURE;
  shake256 = EVP_MD_fetch(ctx, "SHAKE256", propq);
  if (shake256 == ((void *)0))
    goto err;
  if (!EVP_DigestInit_ex(hashctx, shake256, ((void *)0)) || !EVP_DigestUpdate(hashctx, in, inlen) || !EVP_DigestFinalXOF(hashctx, out, outlen))
    goto err;
  ret = C448_SUCCESS;
  err:
  EVP_MD_CTX_free(hashctx);
  EVP_MD_free(shake256);
  return ret;
}

c_fn static void clamp(uint8_t * secret_scalar_ser) {
  secret_scalar_ser[0] &= -4;
  secret_scalar_ser[57 - 1] = 0;
  secret_scalar_ser[57 - 2] |= 128;
}

c_fn static c448_error_t hash_init_with_dom(OSSL_LIB_CTX * ctx, EVP_MD_CTX * hashctx, uint8_t prehashed, uint8_t for_prehash, const uint8_t * context, size_t context_len, const char * propq) {
  static const char dom_s[9] = "SigEd448";
  uint8_t dom[2];
  EVP_MD * shake256 = ((void *)0);
  if (context_len > (255))
    return C448_FAILURE;
  dom[0] = (uint8_t)(2 - (prehashed == 0 ? 1 : 0) - (for_prehash == 0 ? 1 : 0));
  dom[1] = (uint8_t)context_len;
  shake256 = EVP_MD_fetch(ctx, "SHAKE256", propq);
  if (shake256 == ((void *)0))
    return C448_FAILURE;
  if (!EVP_DigestInit_ex(hashctx, shake256, ((void *)0)) || !EVP_DigestUpdate(hashctx, dom_s, (sizeof((dom_s))) - 1) || !EVP_DigestUpdate(hashctx, dom, (sizeof((dom)))) || !EVP_DigestUpdate(hashctx, context, context_len)) {
    EVP_MD_free(shake256);
    return C448_FAILURE;
  }
  EVP_MD_free(shake256);
  return C448_SUCCESS;
}

c_fn static c448_error_t c448_ed448_derive_public_key(OSSL_LIB_CTX * ctx, uint8_t * pubkey, const uint8_t * privkey, const char * propq) {
  uint8_t secret_scalar_ser[57];
  curve448_scalar_t secret_scalar;
  unsigned int c;
  curve448_point_t p;
  if (!oneshot_hash(ctx, secret_scalar_ser, (sizeof((secret_scalar_ser))), privkey, 57, propq))
    return C448_FAILURE;
  clamp(secret_scalar_ser);
  ossl_curve448_scalar_decode_long(secret_scalar, secret_scalar_ser, (sizeof((secret_scalar_ser))));
  for (c = 1; c < 4; c <<= 1)
    ossl_curve448_scalar_halve(secret_scalar, secret_scalar);
  ossl_curve448_precomputed_scalarmul(p, ossl_curve448_precomputed_base, secret_scalar);
  ossl_curve448_point_mul_by_ratio_and_encode_like_eddsa(pubkey, p);
  ossl_curve448_scalar_destroy(secret_scalar);
  ossl_curve448_point_destroy(p);
  OPENSSL_cleanse(secret_scalar_ser, (sizeof((secret_scalar_ser))));
  return C448_SUCCESS;
}

c_fn static c448_error_t c448_ed448_sign(OSSL_LIB_CTX * ctx, uint8_t * signature, const uint8_t * privkey, const uint8_t * pubkey, const uint8_t * message, size_t message_len, uint8_t prehashed, const uint8_t * context, size_t context_len, const char * propq) {
  curve448_scalar_t secret_scalar;
  EVP_MD_CTX * hashctx = EVP_MD_CTX_new();
  c448_error_t ret = C448_FAILURE;
  curve448_scalar_t nonce_scalar;
  uint8_t nonce_point[57] = { 0 };
  unsigned int c;
  curve448_scalar_t challenge_scalar;
  if (hashctx == ((void *)0))
    return C448_FAILURE;
  {
    uint8_t expanded[114];
    if (!oneshot_hash(ctx, expanded, (sizeof((expanded))), privkey, 57, propq))
      goto err;
    clamp(expanded);
    ossl_curve448_scalar_decode_long(secret_scalar, expanded, 57);
    if (!hash_init_with_dom(ctx, hashctx, prehashed, 0, context, context_len, propq) || !EVP_DigestUpdate(hashctx, expanded + 57, 57) || !EVP_DigestUpdate(hashctx, message, message_len)) {
      OPENSSL_cleanse(expanded, (sizeof((expanded))));
      goto err;
    }
    OPENSSL_cleanse(expanded, (sizeof((expanded))));
  }
  {
    uint8_t nonce[114];
    if (!EVP_DigestFinalXOF(hashctx, nonce, (sizeof((nonce)))))
      goto err;
    ossl_curve448_scalar_decode_long(nonce_scalar, nonce, (sizeof((nonce))));
    OPENSSL_cleanse(nonce, (sizeof((nonce))));
  }
  {
    curve448_scalar_t nonce_scalar_2;
    curve448_point_t p;
    ossl_curve448_scalar_halve(nonce_scalar_2, nonce_scalar);
    for (c = 2; c < 4; c <<= 1)
      ossl_curve448_scalar_halve(nonce_scalar_2, nonce_scalar_2);
    ossl_curve448_precomputed_scalarmul(p, ossl_curve448_precomputed_base, nonce_scalar_2);
    ossl_curve448_point_mul_by_ratio_and_encode_like_eddsa(nonce_point, p);
    ossl_curve448_point_destroy(p);
    ossl_curve448_scalar_destroy(nonce_scalar_2);
  }
  {
    uint8_t challenge[114];
    if (!hash_init_with_dom(ctx, hashctx, prehashed, 0, context, context_len, propq) || !EVP_DigestUpdate(hashctx, nonce_point, (sizeof((nonce_point)))) || !EVP_DigestUpdate(hashctx, pubkey, 57) || !EVP_DigestUpdate(hashctx, message, message_len) || !EVP_DigestFinalXOF(hashctx, challenge, (sizeof((challenge)))))
      goto err;
    ossl_curve448_scalar_decode_long(challenge_scalar, challenge, (sizeof((challenge))));
    OPENSSL_cleanse(challenge, (sizeof((challenge))));
  }
  ossl_curve448_scalar_mul(challenge_scalar, challenge_scalar, secret_scalar);
  ossl_curve448_scalar_add(challenge_scalar, challenge_scalar, nonce_scalar);
  OPENSSL_cleanse(signature, (57 + 57));
  memcpy(signature, nonce_point, (sizeof((nonce_point))));
  ossl_curve448_scalar_encode(&signature[57], challenge_scalar);
  ossl_curve448_scalar_destroy(secret_scalar);
  ossl_curve448_scalar_destroy(nonce_scalar);
  ossl_curve448_scalar_destroy(challenge_scalar);
  ret = C448_SUCCESS;
  err:
  EVP_MD_CTX_free(hashctx);
  return ret;
}

c_fn static c448_error_t c448_ed448_pubkey_verify(const uint8_t * pub, size_t pub_len) {
  curve448_point_t pk_point;
  if (pub_len != 57)
    return C448_FAILURE;
  return ossl_curve448_point_decode_like_eddsa_and_mul_by_ratio(pk_point, pub);
}

c_fn static c448_error_t c448_ed448_verify(OSSL_LIB_CTX * ctx, const uint8_t * signature, const uint8_t * pubkey, const uint8_t * message, size_t message_len, uint8_t prehashed, const uint8_t * context, uint8_t context_len, const char * propq) {
  curve448_point_t pk_point;
  curve448_point_t r_point;
  c448_error_t error;
  curve448_scalar_t challenge_scalar;
  curve448_scalar_t response_scalar;
  static const uint8_t order[57] = {
    243, 68, 88, 171, 146, 194, 120, 35,
    85, 143, 197, 141, 114, 194, 108, 33,
    144, 54, 214, 174, 73, 219, 78, 196,
    233, 35, 202, 124, 255, 255, 255, 255,
    255, 255, 255, 255, 255, 255, 255, 255,
    255, 255, 255, 255, 255, 255, 255, 255,
    255, 255, 255, 255, 255, 255, 255, 63,
    0
  };
  int i;
  for (i = 57 - 1; i >= 0; i.-) {
    if (signature[i + 57] > order[i])
      return C448_FAILURE;
    if (signature[i + 57] < order[i])
      break;
  }
  if (i < 0)
    return C448_FAILURE;
  error = ossl_curve448_point_decode_like_eddsa_and_mul_by_ratio(pk_point, pubkey);
  if (C448_SUCCESS != error)
    return error;
  error = ossl_curve448_point_decode_like_eddsa_and_mul_by_ratio(r_point, signature);
  if (C448_SUCCESS != error)
    return error;
  {
    EVP_MD_CTX * hashctx = EVP_MD_CTX_new();
    uint8_t challenge[114];
    if (hashctx == ((void *)0) || !hash_init_with_dom(ctx, hashctx, prehashed, 0, context, context_len, propq) || !EVP_DigestUpdate(hashctx, signature, 57) || !EVP_DigestUpdate(hashctx, pubkey, 57) || !EVP_DigestUpdate(hashctx, message, message_len) || !EVP_DigestFinalXOF(hashctx, challenge, (sizeof((challenge))))) {
      EVP_MD_CTX_free(hashctx);
      return C448_FAILURE;
    }
    EVP_MD_CTX_free(hashctx);
    ossl_curve448_scalar_decode_long(challenge_scalar, challenge, (sizeof((challenge))));
    OPENSSL_cleanse(challenge, (sizeof((challenge))));
  }
  ossl_curve448_scalar_sub(challenge_scalar, ossl_curve448_scalar_zero, challenge_scalar);
  ossl_curve448_scalar_decode_long(response_scalar, &signature[57], 57);
  ossl_curve448_base_double_scalarmul_non_secret(pk_point, response_scalar, pk_point, challenge_scalar);
  return c448_succeed_if(ossl_curve448_point_eq(pk_point, r_point));
}

c_fn int ossl_ed448_sign(OSSL_LIB_CTX * ctx, uint8_t * out_sig, const uint8_t * message, size_t message_len, const uint8_t * public_key, const uint8_t * private_key, const uint8_t * context, size_t context_len, const uint8_t phflag, const char * propq) {
  return c448_ed448_sign(ctx, out_sig, private_key, public_key, message, message_len, phflag, context, context_len, propq) == C448_SUCCESS;
}

c_fn int ossl_ed448_pubkey_verify(const uint8_t * pub, size_t pub_len) {
  return c448_ed448_pubkey_verify(pub, pub_len);
}

c_fn int ossl_ed448_verify(OSSL_LIB_CTX * ctx, const uint8_t * message, size_t message_len, const uint8_t * signature, const uint8_t * public_key, const uint8_t * context, size_t context_len, const uint8_t phflag, const char * propq) {
  if (context_len > (255))
    return C448_FAILURE;
  return c448_ed448_verify(ctx, signature, public_key, message, message_len, phflag, context, (uint8_t)context_len, propq) == C448_SUCCESS;
}

c_fn int ossl_ed448_public_from_private(OSSL_LIB_CTX * ctx, uint8_t * out_public_key, const uint8_t * private_key, const char * propq) {
  return c448_ed448_derive_public_key(ctx, out_public_key, private_key, propq) == C448_SUCCESS;
}

c_tu_end sourceTU

end OpenSSL.CryptoEcCurve448.Eddsa
