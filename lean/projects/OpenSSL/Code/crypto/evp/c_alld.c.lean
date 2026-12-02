import C99.DSL

set_option maxRecDepth 2000000
set_option maxHeartbeats 0

namespace OpenSSL.CryptoEvp.CAlld

open C99

c_tu_begin sourceTU "crypto/evp/c_alld.c"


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

c_proto int OBJ_NAME_add(const char * name, int type, const char * data);

c_proto const EVP_MD * EVP_md4(void);

c_proto const EVP_MD * EVP_md5(void);

c_proto const EVP_MD * EVP_md5_sha1(void);

c_proto const EVP_MD * EVP_blake2b512(void);

c_proto const EVP_MD * EVP_blake2s256(void);

c_proto const EVP_MD * EVP_sha1(void);

c_proto const EVP_MD * EVP_sha224(void);

c_proto const EVP_MD * EVP_sha256(void);

c_proto const EVP_MD * EVP_sha384(void);

c_proto const EVP_MD * EVP_sha512(void);

c_proto const EVP_MD * EVP_sha512_224(void);

c_proto const EVP_MD * EVP_sha512_256(void);

c_proto const EVP_MD * EVP_sha3_224(void);

c_proto const EVP_MD * EVP_sha3_256(void);

c_proto const EVP_MD * EVP_sha3_384(void);

c_proto const EVP_MD * EVP_sha3_512(void);

c_proto const EVP_MD * EVP_shake128(void);

c_proto const EVP_MD * EVP_shake256(void);

c_proto const EVP_MD * EVP_mdc2(void);

c_proto const EVP_MD * EVP_ripemd160(void);

c_proto const EVP_MD * EVP_whirlpool(void);

c_proto const EVP_MD * EVP_sm3(void);

c_proto int EVP_add_digest(const EVP_MD * digest);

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

c_fn void openssl_add_all_digests_int(void) {
  EVP_add_digest(EVP_md4());
  EVP_add_digest(EVP_md5());
  OBJ_NAME_add(("ssl3-md5"), 1 | 32768, ("MD5"));
  EVP_add_digest(EVP_md5_sha1());
  EVP_add_digest(EVP_sha1());
  OBJ_NAME_add(("ssl3-sha1"), 1 | 32768, ("SHA1"));
  OBJ_NAME_add(("RSA-SHA1-2"), 1 | 32768, ("RSA-SHA1"));
  EVP_add_digest(EVP_mdc2());
  EVP_add_digest(EVP_ripemd160());
  OBJ_NAME_add(("ripemd"), 1 | 32768, ("RIPEMD160"));
  OBJ_NAME_add(("rmd160"), 1 | 32768, ("RIPEMD160"));
  EVP_add_digest(EVP_sha224());
  EVP_add_digest(EVP_sha256());
  EVP_add_digest(EVP_sha384());
  EVP_add_digest(EVP_sha512());
  EVP_add_digest(EVP_sha512_224());
  EVP_add_digest(EVP_sha512_256());
  EVP_add_digest(EVP_whirlpool());
  EVP_add_digest(EVP_sm3());
  EVP_add_digest(EVP_blake2b512());
  EVP_add_digest(EVP_blake2s256());
  EVP_add_digest(EVP_sha3_224());
  EVP_add_digest(EVP_sha3_256());
  EVP_add_digest(EVP_sha3_384());
  EVP_add_digest(EVP_sha3_512());
  EVP_add_digest(EVP_shake128());
  EVP_add_digest(EVP_shake256());
}

c_tu_end sourceTU

end OpenSSL.CryptoEvp.CAlld
