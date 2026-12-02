import C99.DSL

set_option maxRecDepth 2000000
set_option maxHeartbeats 0

namespace OpenSSL.CryptoEvp.LegacySha

open C99

c_tu_begin sourceTU "crypto/evp/legacy_sha.c"


c_typedef unsigned long size_t;

c_fwd struct ossl_provider_st;

c_typedef struct ossl_provider_st OSSL_PROVIDER;

c_fwd struct evp_md_st;

c_typedef struct evp_md_st EVP_MD;

c_fwd struct ossl_param_st;

c_typedef struct ossl_param_st OSSL_PARAM;

c_struct ossl_param_st {
  const char * key;
  unsigned int data_type;
  void * data;
  size_t data_size;
  size_t return_size;
};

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

c_typedef struct {
  _Atomic(int) val;
} CRYPTO_REF_COUNT;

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

c_global static const EVP_MD sha1_md = { 64, 65, 20, 8, 1, (16 * 4) };

c_fn const EVP_MD * EVP_sha1(void) {
  return &sha1_md;
}

c_global static const EVP_MD sha224_md = { 675, 671, 28, 8, 1, (16 * 4) };

c_fn const EVP_MD * EVP_sha224(void) {
  return &sha224_md;
}

c_global static const EVP_MD sha256_md = { 672, 668, 32, 8, 1, (16 * 4) };

c_fn const EVP_MD * EVP_sha256(void) {
  return &sha256_md;
}

c_global static const EVP_MD sha512_224_md = { 1094, 1145, 28, 8, 1, (16 * 8) };

c_fn const EVP_MD * EVP_sha512_224(void) {
  return &sha512_224_md;
}

c_global static const EVP_MD sha512_256_md = { 1095, 1146, 32, 8, 1, (16 * 8) };

c_fn const EVP_MD * EVP_sha512_256(void) {
  return &sha512_256_md;
}

c_global static const EVP_MD sha384_md = { 673, 669, 48, 8, 1, (16 * 8) };

c_fn const EVP_MD * EVP_sha384(void) {
  return &sha384_md;
}

c_global static const EVP_MD sha512_md = { 674, 670, 64, 8, 1, (16 * 8) };

c_fn const EVP_MD * EVP_sha512(void) {
  return &sha512_md;
}

c_fn const EVP_MD * EVP_sha3_224(void) {
  static const EVP_MD sha3_224_md = { 1096, 1116, 224 / 8, 8, 1, (1600 - 224 * 2) / 8 };
  return &sha3_224_md;
}

c_fn const EVP_MD * EVP_sha3_256(void) {
  static const EVP_MD sha3_256_md = { 1097, 1117, 256 / 8, 8, 1, (1600 - 256 * 2) / 8 };
  return &sha3_256_md;
}

c_fn const EVP_MD * EVP_sha3_384(void) {
  static const EVP_MD sha3_384_md = { 1098, 1118, 384 / 8, 8, 1, (1600 - 384 * 2) / 8 };
  return &sha3_384_md;
}

c_fn const EVP_MD * EVP_sha3_512(void) {
  static const EVP_MD sha3_512_md = { 1099, 1119, 512 / 8, 8, 1, (1600 - 512 * 2) / 8 };
  return &sha3_512_md;
}

c_fn const EVP_MD * EVP_shake128(void) {
  static const EVP_MD shake128_md = { 1100, 0, 128 / 8, 2 | 8, 1, (1600 - 128 * 2) / 8 };
  return &shake128_md;
}

c_fn const EVP_MD * EVP_shake256(void) {
  static const EVP_MD shake256_md = { 1101, 0, 256 / 8, 2 | 8, 1, (1600 - 256 * 2) / 8 };
  return &shake256_md;
}

c_tu_end sourceTU

end OpenSSL.CryptoEvp.LegacySha
