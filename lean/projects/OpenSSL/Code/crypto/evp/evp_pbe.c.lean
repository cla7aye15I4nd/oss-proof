import C99.DSL

set_option maxRecDepth 2000000
set_option maxHeartbeats 0

namespace OpenSSL.CryptoEvp.EvpPbe

open C99

c_tu_begin sourceTU "crypto/evp/evp_pbe.c"


c_typedef unsigned long size_t;

c_pp "extern unsigned long strlen(const char *) __attribute__((nothrow, pure, nonnull(1)));"
c_proto extern unsigned long strlen(const char * __s);

c_fwd struct stack_st;

c_typedef struct stack_st OPENSSL_STACK;

c_typedef int (*OPENSSL_sk_compfunc)(const void *, const void *);

c_typedef void (*OPENSSL_sk_freefunc)(void *);

c_typedef void (*OPENSSL_sk_freefunc_thunk)(OPENSSL_sk_freefunc, void *);

c_typedef void * (*OPENSSL_sk_copyfunc)(const void *);

c_typedef void * (*OPENSSL_sk_copyfunc_thunk)(OPENSSL_sk_copyfunc, const void *);

c_proto void * OPENSSL_sk_value(const OPENSSL_STACK * arg0, int arg1);

c_proto OPENSSL_STACK * OPENSSL_sk_new(OPENSSL_sk_compfunc cmp);

c_proto OPENSSL_STACK * OPENSSL_sk_set_thunks(OPENSSL_STACK * st, OPENSSL_sk_freefunc_thunk f_thunk);

c_typedef int (*c2lean_fp_1)(const void *, const void *);

c_proto OPENSSL_STACK * OPENSSL_sk_set_cmp_thunks(OPENSSL_STACK * st, int (*c_thunk)(c2lean_fp_1, const void *, const void *));

c_proto OPENSSL_STACK * OPENSSL_sk_set_copy_thunks(OPENSSL_STACK * st, OPENSSL_sk_copyfunc_thunk cp_thunk);

c_proto void OPENSSL_sk_pop_free(OPENSSL_STACK * st, OPENSSL_sk_freefunc func);

c_proto int OPENSSL_sk_find(const OPENSSL_STACK * st, const void * data);

c_proto int OPENSSL_sk_push(OPENSSL_STACK * st, const void * data);

c_proto void OPENSSL_sk_sort(OPENSSL_STACK * st);

c_fwd struct ossl_provider_st;

c_typedef struct ossl_provider_st OSSL_PROVIDER;

c_fwd struct asn1_string_st;

c_typedef struct asn1_string_st ASN1_INTEGER;

c_typedef struct asn1_string_st ASN1_ENUMERATED;

c_typedef struct asn1_string_st ASN1_BIT_STRING;

c_typedef struct asn1_string_st ASN1_OCTET_STRING;

c_typedef struct asn1_string_st ASN1_PRINTABLESTRING;

c_typedef struct asn1_string_st ASN1_T61STRING;

c_typedef struct asn1_string_st ASN1_IA5STRING;

c_typedef struct asn1_string_st ASN1_GENERALSTRING;

c_typedef struct asn1_string_st ASN1_UNIVERSALSTRING;

c_typedef struct asn1_string_st ASN1_BMPSTRING;

c_typedef struct asn1_string_st ASN1_UTCTIME;

c_typedef struct asn1_string_st ASN1_GENERALIZEDTIME;

c_typedef struct asn1_string_st ASN1_VISIBLESTRING;

c_typedef struct asn1_string_st ASN1_UTF8STRING;

c_typedef struct asn1_string_st ASN1_STRING;

c_typedef int ASN1_BOOLEAN;

c_fwd struct asn1_type_st;

c_typedef struct asn1_type_st ASN1_TYPE;

c_fwd struct asn1_object_st;

c_typedef struct asn1_object_st ASN1_OBJECT;

c_fwd struct evp_cipher_st;

c_typedef struct evp_cipher_st EVP_CIPHER;

c_fwd struct evp_cipher_ctx_st;

c_typedef struct evp_cipher_ctx_st EVP_CIPHER_CTX;

c_fwd struct evp_md_st;

c_typedef struct evp_md_st EVP_MD;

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

c_proto size_t OPENSSL_strlcpy(char * dst, const char * src, size_t siz);

c_pp "void * CRYPTO_zalloc(size_t, const char *, int) __attribute__((malloc));"
c_proto void * CRYPTO_zalloc(size_t num, const char * file, int line);

c_proto void CRYPTO_free(void * ptr, const char * file, int line);

c_fwd struct ASN1_VALUE_st;

c_typedef struct ASN1_VALUE_st ASN1_VALUE;

c_struct asn1_type_st {
  int type;
  union {
    char * ptr;
    ASN1_BOOLEAN boolean;
    ASN1_STRING * asn1_string;
    ASN1_OBJECT * object;
    ASN1_INTEGER * integer;
    ASN1_ENUMERATED * enumerated;
    ASN1_BIT_STRING * bit_string;
    ASN1_OCTET_STRING * octet_string;
    ASN1_PRINTABLESTRING * printablestring;
    ASN1_T61STRING * t61string;
    ASN1_IA5STRING * ia5string;
    ASN1_GENERALSTRING * generalstring;
    ASN1_BMPSTRING * bmpstring;
    ASN1_UNIVERSALSTRING * universalstring;
    ASN1_UTCTIME * utctime;
    ASN1_GENERALIZEDTIME * generalizedtime;
    ASN1_VISIBLESTRING * visiblestring;
    ASN1_UTF8STRING * utf8string;
    ASN1_STRING * set;
    ASN1_STRING * sequence;
    ASN1_VALUE * asn1_value;
  } value;
};

c_proto int i2t_ASN1_OBJECT(char * buf, int buf_len, const ASN1_OBJECT * a);

c_proto void ERR_new(void);

c_proto void ERR_set_debug(const char * file, int line, const char * func);

c_proto void ERR_set_error(int lib, int reason, const char * fmt, ...);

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

c_typedef_fn void * OSSL_FUNC_cipher_newctx_fn(void *);

c_typedef_fn int OSSL_FUNC_cipher_encrypt_init_fn(void *, const unsigned char *, size_t, const unsigned char *, size_t, const OSSL_PARAM *);

c_typedef_fn int OSSL_FUNC_cipher_decrypt_init_fn(void *, const unsigned char *, size_t, const unsigned char *, size_t, const OSSL_PARAM *);

c_typedef_fn int OSSL_FUNC_cipher_update_fn(void *, unsigned char *, size_t *, size_t, const unsigned char *, size_t);

c_typedef_fn int OSSL_FUNC_cipher_final_fn(void *, unsigned char *, size_t *, size_t);

c_typedef_fn int OSSL_FUNC_cipher_cipher_fn(void *, unsigned char *, size_t *, size_t, const unsigned char *, size_t);

c_typedef_fn int OSSL_FUNC_cipher_pipeline_encrypt_init_fn(void *, const unsigned char *, size_t, size_t, const unsigned char * *, size_t, const OSSL_PARAM *);

c_typedef_fn int OSSL_FUNC_cipher_pipeline_decrypt_init_fn(void *, const unsigned char *, size_t, size_t, const unsigned char * *, size_t, const OSSL_PARAM *);

c_typedef_fn int OSSL_FUNC_cipher_pipeline_update_fn(void *, size_t, unsigned char * *, size_t *, const size_t *, const unsigned char * *, const size_t *);

c_typedef_fn int OSSL_FUNC_cipher_pipeline_final_fn(void *, size_t, unsigned char * *, size_t *, const size_t *);

c_typedef_fn void OSSL_FUNC_cipher_freectx_fn(void *);

c_typedef_fn void * OSSL_FUNC_cipher_dupctx_fn(void *);

c_typedef_fn int OSSL_FUNC_cipher_get_params_fn(OSSL_PARAM *);

c_typedef_fn int OSSL_FUNC_cipher_get_ctx_params_fn(void *, OSSL_PARAM *);

c_typedef_fn int OSSL_FUNC_cipher_set_ctx_params_fn(void *, const OSSL_PARAM *);

c_typedef_fn const OSSL_PARAM * OSSL_FUNC_cipher_gettable_params_fn(void *);

c_typedef_fn const OSSL_PARAM * OSSL_FUNC_cipher_settable_ctx_params_fn(void *, void *);

c_typedef_fn const OSSL_PARAM * OSSL_FUNC_cipher_gettable_ctx_params_fn(void *, void *);

c_typedef_fn int OSSL_FUNC_cipher_encrypt_skey_init_fn(void *, void *, const unsigned char *, size_t, const OSSL_PARAM *);

c_typedef_fn int OSSL_FUNC_cipher_decrypt_skey_init_fn(void *, void *, const unsigned char *, size_t, const OSSL_PARAM *);

c_proto const char * OBJ_nid2sn(int n);

c_proto int OBJ_obj2nid(const ASN1_OBJECT * o);

c_proto const void * OBJ_bsearch_(const void * key, const void * base, int num, int size, int (*cmp)(const void *, const void *));

c_typedef_fn int EVP_PBE_KEYGEN(EVP_CIPHER_CTX *, const char *, int, ASN1_TYPE *, const EVP_CIPHER *, const EVP_MD *, int);

c_typedef_fn int EVP_PBE_KEYGEN_EX(EVP_CIPHER_CTX *, const char *, int, ASN1_TYPE *, const EVP_CIPHER *, const EVP_MD *, int, OSSL_LIB_CTX *, const char *);

c_proto int EVP_MD_get_type(const EVP_MD * md);

c_proto int EVP_CIPHER_get_nid(const EVP_CIPHER * cipher);

c_proto EVP_CIPHER * EVP_CIPHER_fetch(OSSL_LIB_CTX * ctx, const char * algorithm, const char * properties);

c_proto void EVP_CIPHER_free(EVP_CIPHER * cipher);

c_proto EVP_MD * EVP_MD_fetch(OSSL_LIB_CTX * ctx, const char * algorithm, const char * properties);

c_proto void EVP_MD_free(EVP_MD * md);

c_proto int PKCS5_PBE_keyivgen(EVP_CIPHER_CTX * ctx, const char * pass, int passlen, ASN1_TYPE * param, const EVP_CIPHER * cipher, const EVP_MD * md, int en_de);

c_proto int PKCS5_PBE_keyivgen_ex(EVP_CIPHER_CTX * cctx, const char * pass, int passlen, ASN1_TYPE * param, const EVP_CIPHER * cipher, const EVP_MD * md, int en_de, OSSL_LIB_CTX * libctx, const char * propq);

c_proto int PKCS5_v2_PBE_keyivgen(EVP_CIPHER_CTX * ctx, const char * pass, int passlen, ASN1_TYPE * param, const EVP_CIPHER * cipher, const EVP_MD * md, int en_de);

c_proto int PKCS5_v2_PBE_keyivgen_ex(EVP_CIPHER_CTX * ctx, const char * pass, int passlen, ASN1_TYPE * param, const EVP_CIPHER * cipher, const EVP_MD * md, int en_de, OSSL_LIB_CTX * libctx, const char * propq);

c_proto int PKCS5_v2_scrypt_keyivgen(EVP_CIPHER_CTX * ctx, const char * pass, int passlen, ASN1_TYPE * param, const EVP_CIPHER * c, const EVP_MD * md, int en_de);

c_proto int PKCS5_v2_scrypt_keyivgen_ex(EVP_CIPHER_CTX * ctx, const char * pass, int passlen, ASN1_TYPE * param, const EVP_CIPHER * c, const EVP_MD * md, int en_de, OSSL_LIB_CTX * libctx, const char * propq);

c_proto int EVP_PBE_CipherInit_ex(ASN1_OBJECT * pbe_obj, const char * pass, int passlen, ASN1_TYPE * param, EVP_CIPHER_CTX * ctx, int en_de, OSSL_LIB_CTX * libctx, const char * propq);

c_proto int EVP_PBE_alg_add_type(int pbe_type, int pbe_nid, int cipher_nid, int md_nid, EVP_PBE_KEYGEN * keygen);

c_proto int EVP_PBE_find_ex(int type, int pbe_nid, int * pcnid, int * pmnid, EVP_PBE_KEYGEN * * pkeygen, EVP_PBE_KEYGEN_EX * * pkeygen_ex);

c_proto int PKCS12_PBE_keyivgen(EVP_CIPHER_CTX * ctx, const char * pass, int passlen, ASN1_TYPE * param, const EVP_CIPHER * cipher, const EVP_MD * md_type, int en_de);

c_proto int PKCS12_PBE_keyivgen_ex(EVP_CIPHER_CTX * ctx, const char * pass, int passlen, ASN1_TYPE * param, const EVP_CIPHER * cipher, const EVP_MD * md_type, int en_de, OSSL_LIB_CTX * libctx, const char * propq);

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

c_struct evp_cipher_st {
  int nid;
  int block_size;
  int key_len;
  int iv_len;
  unsigned long flags;
  int origin;
  int name_id;
  char * type_name;
  const char * description;
  OSSL_PROVIDER * prov;
  CRYPTO_REF_COUNT refcnt;
  OSSL_FUNC_cipher_newctx_fn * newctx;
  OSSL_FUNC_cipher_encrypt_init_fn * einit;
  OSSL_FUNC_cipher_decrypt_init_fn * dinit;
  OSSL_FUNC_cipher_update_fn * cupdate;
  OSSL_FUNC_cipher_final_fn * cfinal;
  OSSL_FUNC_cipher_cipher_fn * ccipher;
  OSSL_FUNC_cipher_pipeline_encrypt_init_fn * p_einit;
  OSSL_FUNC_cipher_pipeline_decrypt_init_fn * p_dinit;
  OSSL_FUNC_cipher_pipeline_update_fn * p_cupdate;
  OSSL_FUNC_cipher_pipeline_final_fn * p_cfinal;
  OSSL_FUNC_cipher_freectx_fn * freectx;
  OSSL_FUNC_cipher_dupctx_fn * dupctx;
  OSSL_FUNC_cipher_get_params_fn * get_params;
  OSSL_FUNC_cipher_get_ctx_params_fn * get_ctx_params;
  OSSL_FUNC_cipher_set_ctx_params_fn * set_ctx_params;
  OSSL_FUNC_cipher_gettable_params_fn * gettable_params;
  OSSL_FUNC_cipher_gettable_ctx_params_fn * gettable_ctx_params;
  OSSL_FUNC_cipher_settable_ctx_params_fn * settable_ctx_params;
  OSSL_FUNC_cipher_encrypt_skey_init_fn * einit_skey;
  OSSL_FUNC_cipher_decrypt_skey_init_fn * dinit_skey;
};

c_struct evp_cipher_ctx_st {
  const EVP_CIPHER * cipher;
  int encrypt;
  int buf_len;
  unsigned char oiv[16];
  unsigned char iv[16];
  unsigned char buf[32];
  int num;
  void * app_data;
  int key_len;
  int iv_len;
  unsigned long flags;
  void * cipher_data;
  int final_used;
  int block_mask;
  unsigned char final[32];
  size_t numpipes;
  void * algctx;
  EVP_CIPHER * fetched_cipher;
};

c_proto int PKCS5_v2_PBKDF2_keyivgen(EVP_CIPHER_CTX * ctx, const char * pass, int passlen, ASN1_TYPE * param, const EVP_CIPHER * c, const EVP_MD * md, int en_de);

c_proto int PKCS5_v2_PBKDF2_keyivgen_ex(EVP_CIPHER_CTX * ctx, const char * pass, int passlen, ASN1_TYPE * param, const EVP_CIPHER * c, const EVP_MD * md, int en_de, OSSL_LIB_CTX * libctx, const char * propq);

c_fwd struct evp_pbe_st;

c_typedef struct evp_pbe_st EVP_PBE_CTL;

c_fwd struct stack_st_EVP_PBE_CTL;

c_typedef int (*sk_EVP_PBE_CTL_compfunc)(const EVP_PBE_CTL *const *, const EVP_PBE_CTL *const *);

c_typedef void (*sk_EVP_PBE_CTL_freefunc)(EVP_PBE_CTL *);

c_typedef EVP_PBE_CTL * (*sk_EVP_PBE_CTL_copyfunc)(const EVP_PBE_CTL *);

c_fn static inline void sk_EVP_PBE_CTL_freefunc_thunk(OPENSSL_sk_freefunc freefunc_arg, void * ptr) {
  sk_EVP_PBE_CTL_freefunc freefunc = (sk_EVP_PBE_CTL_freefunc)freefunc_arg;
  freefunc((EVP_PBE_CTL *)ptr);
}

c_fn static inline void * sk_EVP_PBE_CTL_copyfunc_thunk(OPENSSL_sk_copyfunc copyfunc_arg, const void * ptr) {
  sk_EVP_PBE_CTL_copyfunc copyfunc = (sk_EVP_PBE_CTL_copyfunc)copyfunc_arg;
  return (void *)copyfunc((const EVP_PBE_CTL *)ptr);
}

c_fn static inline int sk_EVP_PBE_CTL_cmpfunc_thunk(int (*cmp)(const void *, const void *), const void * a, const void * b) {
  int (*realcmp)(const EVP_PBE_CTL *const *, const EVP_PBE_CTL *const *) = (int (*)(const EVP_PBE_CTL *const *, const EVP_PBE_CTL *const *))(cmp);
  const EVP_PBE_CTL *const * at = (const EVP_PBE_CTL *const *)a;
  const EVP_PBE_CTL *const * bt = (const EVP_PBE_CTL *const *)b;
  return realcmp(at, bt);
}

c_pp "__attribute__((unused))"
c_fn static inline EVP_PBE_CTL * sk_EVP_PBE_CTL_value(const struct stack_st_EVP_PBE_CTL * sk, int idx) {
  return (EVP_PBE_CTL *)OPENSSL_sk_value((const OPENSSL_STACK *)sk, idx);
}

c_pp "__attribute__((unused))"
c_fn static inline struct stack_st_EVP_PBE_CTL * sk_EVP_PBE_CTL_new(sk_EVP_PBE_CTL_compfunc compare) {
  OPENSSL_STACK * ret = OPENSSL_sk_new((OPENSSL_sk_compfunc)compare);
  OPENSSL_sk_freefunc_thunk f_thunk;
  f_thunk = (OPENSSL_sk_freefunc_thunk)sk_EVP_PBE_CTL_freefunc_thunk;
  OPENSSL_sk_set_cmp_thunks(ret, sk_EVP_PBE_CTL_cmpfunc_thunk);
  OPENSSL_sk_set_copy_thunks(ret, sk_EVP_PBE_CTL_copyfunc_thunk);
  return (struct stack_st_EVP_PBE_CTL *)OPENSSL_sk_set_thunks(ret, f_thunk);
}

c_pp "__attribute__((unused))"
c_fn static inline int sk_EVP_PBE_CTL_push(struct stack_st_EVP_PBE_CTL * sk, EVP_PBE_CTL * ptr) {
  return OPENSSL_sk_push((OPENSSL_STACK *)sk, (const void *)ptr);
}

c_pp "__attribute__((unused))"
c_fn static inline void sk_EVP_PBE_CTL_pop_free(struct stack_st_EVP_PBE_CTL * sk, sk_EVP_PBE_CTL_freefunc freefunc) {
  OPENSSL_sk_freefunc_thunk f_thunk;
  f_thunk = (OPENSSL_sk_freefunc_thunk)sk_EVP_PBE_CTL_freefunc_thunk;
  sk = (struct stack_st_EVP_PBE_CTL *)OPENSSL_sk_set_thunks((OPENSSL_STACK *)sk, f_thunk);
  OPENSSL_sk_pop_free((OPENSSL_STACK *)sk, (OPENSSL_sk_freefunc)freefunc);
}

c_pp "__attribute__((unused))"
c_fn static inline int sk_EVP_PBE_CTL_find(const struct stack_st_EVP_PBE_CTL * sk, EVP_PBE_CTL * ptr) {
  return OPENSSL_sk_find((const OPENSSL_STACK *)sk, (const void *)ptr);
}

c_pp "__attribute__((unused))"
c_fn static inline void sk_EVP_PBE_CTL_sort(struct stack_st_EVP_PBE_CTL * sk) {
  OPENSSL_sk_sort((OPENSSL_STACK *)sk);
}

c_struct evp_pbe_st {
  int pbe_type;
  int pbe_nid;
  int cipher_nid;
  int md_nid;
  EVP_PBE_KEYGEN * keygen;
  EVP_PBE_KEYGEN_EX * keygen_ex;
};

c_global static struct stack_st_EVP_PBE_CTL * pbe_algs;

c_global static const EVP_PBE_CTL builtin_pbe[34] = {
  { 0, 9, 31, 3, PKCS5_PBE_keyivgen, PKCS5_PBE_keyivgen_ex }, { 0, 10, 31, 4, PKCS5_PBE_keyivgen, PKCS5_PBE_keyivgen_ex }, { 0, 68, 166, 64, PKCS5_PBE_keyivgen, PKCS5_PBE_keyivgen_ex }, { 0, 69, -1, -1, PKCS5_v2_PBKDF2_keyivgen, PKCS5_v2_PBKDF2_keyivgen_ex }, { 0, 144, 5, 64, PKCS12_PBE_keyivgen, &PKCS12_PBE_keyivgen_ex }, { 0, 145, 97, 64, PKCS12_PBE_keyivgen, &PKCS12_PBE_keyivgen_ex }, { 0, 146, 44, 64, PKCS12_PBE_keyivgen, &PKCS12_PBE_keyivgen_ex }, { 0, 147, 43, 64, PKCS12_PBE_keyivgen, &PKCS12_PBE_keyivgen_ex },
  { 0, 148, 37, 64, PKCS12_PBE_keyivgen, &PKCS12_PBE_keyivgen_ex }, { 0, 149, 98, 64, PKCS12_PBE_keyivgen, &PKCS12_PBE_keyivgen_ex }, { 0, 161, -1, -1, PKCS5_v2_PBE_keyivgen, &PKCS5_v2_PBE_keyivgen_ex }, { 0, 168, 166, 3, PKCS5_PBE_keyivgen, PKCS5_PBE_keyivgen_ex }, { 0, 169, 166, 4, PKCS5_PBE_keyivgen, PKCS5_PBE_keyivgen_ex }, { 0, 170, 31, 64, PKCS5_PBE_keyivgen, PKCS5_PBE_keyivgen_ex }, { 1, 163, -1, 64, 0 }, { 1, 780, -1, 4, 0 },
  { 1, 781, -1, 64, 0 }, { 1, 797, -1, 4, 0 }, { 1, 798, -1, 675, 0 }, { 1, 799, -1, 672, 0 }, { 1, 800, -1, 673, 0 }, { 1, 801, -1, 674, 0 }, { 1, 810, -1, 809, 0 }, { 1, 988, -1, 982, 0 },
  { 1, 989, -1, 983, 0 }, { 1, 1102, -1, 1096, 0 }, { 1, 1103, -1, 1097, 0 }, { 1, 1104, -1, 1098, 0 }, { 1, 1105, -1, 1099, 0 }, { 1, 1193, -1, 1094, 0 }, { 1, 1194, -1, 1095, 0 }, { 1, 1281, -1, 1143, 0 },
  { 2, 69, -1, -1, PKCS5_v2_PBKDF2_keyivgen, &PKCS5_v2_PBKDF2_keyivgen_ex }, { 2, 973, -1, -1, PKCS5_v2_scrypt_keyivgen, &PKCS5_v2_scrypt_keyivgen_ex }
};

c_fn int EVP_PBE_CipherInit_ex(ASN1_OBJECT * pbe_obj, const char * pass, int passlen, ASN1_TYPE * param, EVP_CIPHER_CTX * ctx, int en_de, OSSL_LIB_CTX * libctx, const char * propq) {
  EVP_CIPHER * cipher = ((void *)0);
  EVP_MD * md = ((void *)0);
  int ret = 0;
  int cipher_nid;
  int md_nid;
  EVP_PBE_KEYGEN_EX * keygen_ex;
  EVP_PBE_KEYGEN * keygen;
  if (!EVP_PBE_find_ex(0, OBJ_obj2nid(pbe_obj), &cipher_nid, &md_nid, &keygen, &keygen_ex)) {
    char obj_tmp[80];
    if (pbe_obj == ((void *)0))
      OPENSSL_strlcpy(obj_tmp, "NULL", (sizeof((obj_tmp))));
    else
      i2t_ASN1_OBJECT(obj_tmp, (sizeof((obj_tmp))), pbe_obj);
    (ERR_new(), ERR_set_debug("crypto/evp/evp_pbe.c", 114, __func__), ERR_set_error)(6, 121, "TYPE=%s", obj_tmp);
    goto err;
  }
  if (pass == ((void *)0)) {
    passlen = 0;
  } else
    if (passlen == -1) {
      size_t plen = strlen(pass);
      if (plen > 2147483647)
        goto err;
      passlen = (int)plen;
    } else
      if (passlen < 0) {
        goto err;
      }
  if (cipher_nid != -1) {
    cipher = EVP_CIPHER_fetch(libctx, OBJ_nid2sn(cipher_nid), propq);
    if (cipher == ((void *)0)) {
      (ERR_new(), ERR_set_debug("crypto/evp/evp_pbe.c", 134, __func__), ERR_set_error)(6, 160, OBJ_nid2sn(cipher_nid));
      goto err;
    }
  }
  if (md_nid != -1) {
    md = EVP_MD_fetch(libctx, OBJ_nid2sn(md_nid), propq);
    if (md == ((void *)0)) {
      (ERR_new(), ERR_set_debug("crypto/evp/evp_pbe.c", 144, __func__), ERR_set_error)((6), (161), ((void *)0));
      goto err;
    }
  }
  if (keygen_ex != ((void *)0))
    ret = keygen_ex(ctx, pass, passlen, param, cipher, md, en_de, libctx, propq);
  else
    ret = keygen(ctx, pass, passlen, param, cipher, md, en_de);
  err:
  EVP_CIPHER_free(cipher);
  EVP_MD_free(md);
  return ret;
}

c_fn int EVP_PBE_CipherInit(ASN1_OBJECT * pbe_obj, const char * pass, int passlen, ASN1_TYPE * param, EVP_CIPHER_CTX * ctx, int en_de) {
  return EVP_PBE_CipherInit_ex(pbe_obj, pass, passlen, param, ctx, en_de, ((void *)0), ((void *)0));
}

c_proto static int pbe2_cmp_BSEARCH_CMP_FN(const void * arg0, const void * arg1);

c_proto static int pbe2_cmp(const EVP_PBE_CTL * arg0, const EVP_PBE_CTL * arg1);

c_proto static EVP_PBE_CTL * OBJ_bsearch_pbe2(EVP_PBE_CTL * key, const EVP_PBE_CTL * base, int num);

c_fn static int pbe2_cmp(const EVP_PBE_CTL * pbe1, const EVP_PBE_CTL * pbe2) {
  int ret = pbe1->pbe_type - pbe2->pbe_type;
  if (ret)
    return ret;
  else
    return pbe1->pbe_nid - pbe2->pbe_nid;
}

c_fn static int pbe2_cmp_BSEARCH_CMP_FN(const void * a_, const void * b_) {
  const EVP_PBE_CTL * a = a_;
  const EVP_PBE_CTL * b = b_;
  return pbe2_cmp(a, b);
}

c_fn static EVP_PBE_CTL * OBJ_bsearch_pbe2(EVP_PBE_CTL * key, const EVP_PBE_CTL * base, int num) {
  return (EVP_PBE_CTL *)OBJ_bsearch_(key, base, num, (sizeof(EVP_PBE_CTL)), pbe2_cmp_BSEARCH_CMP_FN);
}

c_proto extern void dummy_prototype(void);

c_fn static int pbe_cmp(const EVP_PBE_CTL *const * a, const EVP_PBE_CTL *const * b) {
  int ret = (*a)->pbe_type - (*b)->pbe_type;
  if (ret)
    return ret;
  else
    return (*a)->pbe_nid - (*b)->pbe_nid;
}

c_fn int EVP_PBE_alg_add_type(int pbe_type, int pbe_nid, int cipher_nid, int md_nid, EVP_PBE_KEYGEN * keygen) {
  EVP_PBE_CTL * pbe_tmp = ((void *)0);
  if (pbe_algs == ((void *)0)) {
    pbe_algs = sk_EVP_PBE_CTL_new(pbe_cmp);
    if (pbe_algs == ((void *)0)) {
      (ERR_new(), ERR_set_debug("crypto/evp/evp_pbe.c", 200, __func__), ERR_set_error)((6), ((15 | (2 << 18L))), ((void *)0));
      goto err;
    }
  }
  if ((pbe_tmp = CRYPTO_zalloc((sizeof((*pbe_tmp))), "crypto/evp/evp_pbe.c", 205)) == ((void *)0))
    goto err;
  pbe_tmp->pbe_type = pbe_type;
  pbe_tmp->pbe_nid = pbe_nid;
  pbe_tmp->cipher_nid = cipher_nid;
  pbe_tmp->md_nid = md_nid;
  pbe_tmp->keygen = keygen;
  if (!sk_EVP_PBE_CTL_push(pbe_algs, pbe_tmp)) {
    (ERR_new(), ERR_set_debug("crypto/evp/evp_pbe.c", 215, __func__), ERR_set_error)((6), ((15 | (2 << 18L))), ((void *)0));
    goto err;
  }
  return 1;
  err:
  CRYPTO_free(pbe_tmp, "crypto/evp/evp_pbe.c", 221);
  return 0;
}

c_fn int EVP_PBE_alg_add(int nid, const EVP_CIPHER * cipher, const EVP_MD * md, EVP_PBE_KEYGEN * keygen) {
  int cipher_nid;
  int md_nid;
  if (cipher)
    cipher_nid = EVP_CIPHER_get_nid(cipher);
  else
    cipher_nid = -1;
  if (md)
    md_nid = EVP_MD_get_type(md);
  else
    md_nid = -1;
  return EVP_PBE_alg_add_type(0, nid, cipher_nid, md_nid, keygen);
}

c_fn int EVP_PBE_find_ex(int type, int pbe_nid, int * pcnid, int * pmnid, EVP_PBE_KEYGEN * * pkeygen, EVP_PBE_KEYGEN_EX * * pkeygen_ex) {
  EVP_PBE_CTL * pbetmp = ((void *)0);
  EVP_PBE_CTL pbelu;
  int i;
  if (pbe_nid == 0)
    return 0;
  pbelu.pbe_type = type;
  pbelu.pbe_nid = pbe_nid;
  if (pbe_algs != ((void *)0)) {
    sk_EVP_PBE_CTL_sort(pbe_algs);
    i = sk_EVP_PBE_CTL_find(pbe_algs, &pbelu);
    pbetmp = sk_EVP_PBE_CTL_value(pbe_algs, i);
  }
  if (pbetmp == ((void *)0)) {
    pbetmp = OBJ_bsearch_pbe2(&pbelu, builtin_pbe, ((sizeof((builtin_pbe))) / (sizeof(((builtin_pbe)[0])))));
  }
  if (pbetmp == ((void *)0))
    return 0;
  if (pcnid != ((void *)0))
    *pcnid = pbetmp->cipher_nid;
  if (pmnid != ((void *)0))
    *pmnid = pbetmp->md_nid;
  if (pkeygen != ((void *)0))
    *pkeygen = pbetmp->keygen;
  if (pkeygen_ex != ((void *)0))
    *pkeygen_ex = pbetmp->keygen_ex;
  return 1;
}

c_fn int EVP_PBE_find(int type, int pbe_nid, int * pcnid, int * pmnid, EVP_PBE_KEYGEN * * pkeygen) {
  return EVP_PBE_find_ex(type, pbe_nid, pcnid, pmnid, pkeygen, ((void *)0));
}

c_fn static void free_evp_pbe_ctl(EVP_PBE_CTL * pbe) {
  CRYPTO_free(pbe, "crypto/evp/evp_pbe.c", 284);
}

c_fn void EVP_PBE_cleanup(void) {
  sk_EVP_PBE_CTL_pop_free(pbe_algs, free_evp_pbe_ctl);
  pbe_algs = ((void *)0);
}

c_fn int EVP_PBE_get(int * ptype, int * ppbe_nid, size_t num) {
  const EVP_PBE_CTL * tpbe;
  if (num >= ((sizeof((builtin_pbe))) / (sizeof(((builtin_pbe)[0])))))
    return 0;
  tpbe = builtin_pbe + num;
  if (ptype)
    *ptype = tpbe->pbe_type;
  if (ppbe_nid)
    *ppbe_nid = tpbe->pbe_nid;
  return 1;
}

c_tu_end sourceTU

end OpenSSL.CryptoEvp.EvpPbe
