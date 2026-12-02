import C99.DSL

set_option maxRecDepth 2000000
set_option maxHeartbeats 0

namespace OpenSSL.ProvidersImplementationsEncodeDecode.DecodeDer2key

open C99

c_tu_begin sourceTU "providers/implementations/encode_decode/decode_der2key.c"


c_typedef unsigned char __uint8_t;

c_typedef unsigned short __uint16_t;

c_typedef __uint8_t uint8_t;

c_typedef __uint16_t uint16_t;

c_typedef unsigned long size_t;

c_pp "extern void * memset(void *, int, size_t) __attribute__((nothrow, nonnull(1)));"
c_proto extern void * memset(void * __s, int __c, size_t __n);

c_pp "extern int strcmp(const char *, const char *) __attribute__((nothrow, pure, nonnull(1, 2)));"
c_proto extern int strcmp(const char * __s1, const char * __s2);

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

c_fwd struct ASN1_ITEM_st;

c_typedef struct ASN1_ITEM_st ASN1_ITEM;

c_fwd struct evp_md_st;

c_typedef struct evp_md_st EVP_MD;

c_fwd struct dh_st;

c_typedef struct dh_st DH;

c_fwd struct dsa_st;

c_typedef struct dsa_st DSA;

c_fwd struct rsa_st;

c_typedef struct rsa_st RSA;

c_fwd struct ec_key_st;

c_typedef struct ec_key_st EC_KEY;

c_fwd struct X509_algor_st;

c_typedef struct X509_algor_st X509_ALGOR;

c_fwd struct pkcs8_priv_key_info_st;

c_typedef struct pkcs8_priv_key_info_st PKCS8_PRIV_KEY_INFO;

c_fwd struct ossl_lib_ctx_st;

c_typedef struct ossl_lib_ctx_st OSSL_LIB_CTX;

c_fwd struct ossl_dispatch_st;

c_typedef struct ossl_dispatch_st OSSL_DISPATCH;

c_fwd struct ossl_param_st;

c_typedef struct ossl_param_st OSSL_PARAM;

c_fwd struct ossl_core_handle_st;

c_typedef struct ossl_core_handle_st OSSL_CORE_HANDLE;

c_fwd struct ossl_core_bio_st;

c_typedef struct ossl_core_bio_st OSSL_CORE_BIO;

c_struct ossl_dispatch_st {
  int function_id;
  void (*function)(void);
};

c_struct ossl_param_st {
  const char * key;
  unsigned int data_type;
  void * data;
  size_t data_size;
  size_t return_size;
};

c_typedef_fn int OSSL_CALLBACK(const OSSL_PARAM *, void *);

c_typedef_fn int OSSL_PASSPHRASE_CALLBACK(char *, size_t, size_t *, const OSSL_PARAM *, void *);

c_pp "void * CRYPTO_zalloc(size_t, const char *, int) __attribute__((malloc));"
c_proto void * CRYPTO_zalloc(size_t num, const char * file, int line);

c_proto void CRYPTO_free(void * ptr, const char * file, int line);

c_proto int OSSL_PARAM_is_internal_name(const void * ptr);

c_proto OSSL_PARAM OSSL_PARAM_construct_int(const char * key, int * buf);

c_proto OSSL_PARAM OSSL_PARAM_construct_utf8_string(const char * key, char * buf, size_t bsize);

c_proto OSSL_PARAM OSSL_PARAM_construct_octet_string(const char * key, void * buf, size_t bsize);

c_proto OSSL_PARAM OSSL_PARAM_construct_end(void);

c_proto int OSSL_PARAM_get_utf8_string(const OSSL_PARAM * p, char * * val, size_t max_len);

c_typedef_fn int OSSL_FUNC_core_get_params_fn(const OSSL_CORE_HANDLE *, OSSL_PARAM *);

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

c_typedef_fn int OSSL_FUNC_keymgmt_export_fn(void *, int, OSSL_CALLBACK *, void *);

c_typedef_fn void * OSSL_FUNC_decoder_newctx_fn(void *);

c_typedef_fn void OSSL_FUNC_decoder_freectx_fn(void *);

c_typedef_fn int OSSL_FUNC_decoder_set_ctx_params_fn(void *, const OSSL_PARAM *);

c_typedef_fn const OSSL_PARAM * OSSL_FUNC_decoder_settable_ctx_params_fn(void *);

c_typedef_fn int OSSL_FUNC_decoder_decode_fn(void *, OSSL_CORE_BIO *, int, OSSL_CALLBACK *, void *, OSSL_PASSPHRASE_CALLBACK *, void *);

c_typedef_fn int OSSL_FUNC_decoder_export_object_fn(void *, const void *, size_t, OSSL_CALLBACK *, void *);

c_global extern const char *const OSSL_DECODER_PARAM_properties;

c_global extern const char *const OSSL_OBJECT_PARAM_data_type;

c_global extern const char *const OSSL_OBJECT_PARAM_reference;

c_global extern const char *const OSSL_OBJECT_PARAM_type;

c_fwd struct bio_method_st;

c_typedef struct bio_method_st BIO_METHOD;

c_proto void ERR_new(void);

c_proto void ERR_set_debug(const char * file, int line, const char * func);

c_proto void ERR_set_error(int lib, int reason, const char * fmt, ...);

c_proto int ERR_set_mark(void);

c_proto int ERR_pop_to_mark(void);

c_proto int ERR_clear_last_mark(void);

c_fwd struct ASN1_TEMPLATE_st;

c_typedef struct ASN1_TEMPLATE_st ASN1_TEMPLATE;

c_fwd struct ASN1_VALUE_st;

c_typedef struct ASN1_VALUE_st ASN1_VALUE;

c_typedef_fn void * d2i_of_void(void * *, const unsigned char * *, long);

c_typedef_fn const ASN1_ITEM * ASN1_ITEM_EXP(void);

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

c_proto void ASN1_OBJECT_free(ASN1_OBJECT * a);

c_proto extern const ASN1_ITEM * ASN1_OBJECT_it(void);

c_proto extern void ASN1_BIT_STRING_free(ASN1_BIT_STRING * a);

c_proto extern const ASN1_ITEM * ASN1_BIT_STRING_it(void);

c_proto ASN1_VALUE * ASN1_item_d2i_ex(ASN1_VALUE * * val, const unsigned char * * in, long len, const ASN1_ITEM * it, OSSL_LIB_CTX * libctx, const char * propq);

c_proto ASN1_OBJECT * OBJ_nid2obj(int n);

c_proto int OBJ_obj2nid(const ASN1_OBJECT * o);

c_proto int OBJ_cmp(const ASN1_OBJECT * a, const ASN1_OBJECT * b);

c_proto extern int EC_KEY_get_flags(const EC_KEY * key);

c_proto extern void EC_KEY_free(EC_KEY * key);

c_proto extern EC_KEY * d2i_ECPrivateKey(EC_KEY * * key, const unsigned char * * in, long len);

c_proto extern EC_KEY * d2i_ECParameters(EC_KEY * * key, const unsigned char * * in, long len);

c_proto extern int RSA_test_flags(const RSA * r, int flags);

c_proto extern void RSA_free(RSA * r);

c_proto extern RSA * d2i_RSAPublicKey(RSA * * a, const unsigned char * * in, long len);

c_proto extern RSA * d2i_RSAPrivateKey(RSA * * a, const unsigned char * * in, long len);

c_proto extern void DH_free(DH * dh);

c_proto extern DH * d2i_DHparams(DH * * a, const unsigned char * * in, long len);

c_proto extern DH * d2i_DHxparams(DH * * a, const unsigned char * * in, long len);

c_proto extern void DSA_free(DSA * r);

c_proto extern DSA * d2i_DSAPublicKey(DSA * * a, const unsigned char * * in, long len);

c_proto extern DSA * d2i_DSAPrivateKey(DSA * * a, const unsigned char * * in, long len);

c_proto extern DSA * d2i_DSAparams(DSA * * a, const unsigned char * * in, long len);

c_struct X509_algor_st {
  ASN1_OBJECT * algorithm;
  ASN1_TYPE * parameter;
};

c_fwd struct stack_st_X509_ATTRIBUTE;

c_proto void X509_ALGOR_get0(const ASN1_OBJECT * * paobj, int * pptype, const void * * ppval, const X509_ALGOR * algor);

c_proto extern RSA * d2i_RSA_PUBKEY(RSA * * a, const unsigned char * * in, long len);

c_proto extern EC_KEY * d2i_EC_PUBKEY(EC_KEY * * a, const unsigned char * * in, long len);

c_proto extern void PKCS8_PRIV_KEY_INFO_free(PKCS8_PRIV_KEY_INFO * a);

c_proto extern PKCS8_PRIV_KEY_INFO * d2i_PKCS8_PRIV_KEY_INFO(PKCS8_PRIV_KEY_INFO * * a, const unsigned char * * in, long len);

c_proto int PKCS8_pkey_get0(const ASN1_OBJECT * * ppkalg, const unsigned char * * pk, int * ppklen, const X509_ALGOR * * pa, const PKCS8_PRIV_KEY_INFO * p8);

c_struct ASN1_TEMPLATE_st {
  unsigned long flags;
  long tag;
  unsigned long offset;
  const char * field_name;
  ASN1_ITEM_EXP * item;
};

c_struct ASN1_ITEM_st {
  char itype;
  long utype;
  const ASN1_TEMPLATE * templates;
  long tcount;
  const void * funcs;
  long size;
  const char * sname;
};

c_proto void ossl_dh_set0_libctx(DH * d, OSSL_LIB_CTX * libctx);

c_proto DH * ossl_dh_key_from_pkcs8(const PKCS8_PRIV_KEY_INFO * p8inf, OSSL_LIB_CTX * libctx, const char * propq);

c_proto void ossl_dsa_set0_libctx(DSA * d, OSSL_LIB_CTX * libctx);

c_proto DSA * ossl_dsa_key_from_pkcs8(const PKCS8_PRIV_KEY_INFO * p8inf, OSSL_LIB_CTX * libctx, const char * propq);

c_fwd struct ecx_key_st;

c_typedef struct ecx_key_st ECX_KEY;

c_proto void ossl_ec_key_set0_libctx(EC_KEY * key, OSSL_LIB_CTX * libctx);

c_proto EC_KEY * ossl_ec_key_from_pkcs8(const PKCS8_PRIV_KEY_INFO * p8inf, OSSL_LIB_CTX * libctx, const char * propq);

c_typedef struct {
  _Atomic(int) val;
} CRYPTO_REF_COUNT;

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

c_proto void ossl_ecx_key_set0_libctx(ECX_KEY * key, OSSL_LIB_CTX * libctx);

c_proto void ossl_ecx_key_free(ECX_KEY * key);

c_proto ECX_KEY * ossl_ecx_key_from_pkcs8(const PKCS8_PRIV_KEY_INFO * p8inf, OSSL_LIB_CTX * libctx, const char * propq);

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

c_proto void ossl_rsa_set0_libctx(RSA * r, OSSL_LIB_CTX * libctx);

c_proto RSA * ossl_rsa_key_from_pkcs8(const PKCS8_PRIV_KEY_INFO * p8inf, OSSL_LIB_CTX * libctx, const char * propq);

c_proto int ossl_rsa_check_factors(RSA * r);

c_fwd struct ml_dsa_key_st;

c_typedef struct ml_dsa_key_st ML_DSA_KEY;

c_proto void ossl_ml_dsa_key_free(ML_DSA_KEY * key);

c_fwd struct slh_dsa_key_st;

c_typedef struct slh_dsa_key_st SLH_DSA_KEY;

c_proto SLH_DSA_KEY * ossl_slh_dsa_key_new(OSSL_LIB_CTX * libctx, const char * propq, const char * alg);

c_proto void ossl_slh_dsa_key_free(SLH_DSA_KEY * key);

c_proto size_t ossl_slh_dsa_key_get_pub_len(const SLH_DSA_KEY * key);

c_proto int ossl_slh_dsa_set_priv(SLH_DSA_KEY * key, const uint8_t * priv, size_t priv_len);

c_proto int ossl_slh_dsa_set_pub(SLH_DSA_KEY * key, const uint8_t * pub, size_t pub_len);

c_proto const char * ossl_slh_dsa_key_get_name(const SLH_DSA_KEY * key);

c_struct asn1_string_st {
  int length;
  int type;
  unsigned char * data;
  long flags;
};

c_struct asn1_object_st {
  const char * sn;
  const char * ln;
  int nid;
  int length;
  const unsigned char * data;
  int flags;
};

c_struct pkcs8_priv_key_info_st {
  ASN1_INTEGER * version;
  X509_ALGOR * pkeyalg;
  ASN1_OCTET_STRING * pkey;
  struct stack_st_X509_ATTRIBUTE * attributes;
  ASN1_OCTET_STRING * kpub;
};

c_proto DSA * ossl_d2i_DSA_PUBKEY(DSA * * a, const unsigned char * * pp, long length);

c_proto DH * ossl_d2i_DH_PUBKEY(DH * * a, const unsigned char * * pp, long length);

c_proto DH * ossl_d2i_DHx_PUBKEY(DH * * a, const unsigned char * * pp, long length);

c_proto ECX_KEY * ossl_d2i_ED25519_PUBKEY(ECX_KEY * * a, const unsigned char * * pp, long length);

c_proto ECX_KEY * ossl_d2i_ED448_PUBKEY(ECX_KEY * * a, const unsigned char * * pp, long length);

c_proto ECX_KEY * ossl_d2i_X25519_PUBKEY(ECX_KEY * * a, const unsigned char * * pp, long length);

c_proto ECX_KEY * ossl_d2i_X448_PUBKEY(ECX_KEY * * a, const unsigned char * * pp, long length);

c_struct ossl_ml_kem_scalar_st {
  uint16_t c[256];
};

c_typedef struct {
  const char * algorithm_name;
  size_t prvkey_bytes;
  size_t prvalloc;
  size_t pubkey_bytes;
  size_t puballoc;
  size_t ctext_bytes;
  size_t vector_bytes;
  size_t u_vector_bytes;
  int evp_type;
  int bits;
  int rank;
  int du;
  int dv;
  int secbits;
  int security_category;
} ML_KEM_VINFO;

c_struct ossl_ml_kem_key_st {
  const ML_KEM_VINFO * vinfo;
  OSSL_LIB_CTX * libctx;
  EVP_MD * shake128_md;
  EVP_MD * shake256_md;
  EVP_MD * sha3_256_md;
  EVP_MD * sha3_512_md;
  uint8_t * rho;
  uint8_t * pkhash;
  struct ossl_ml_kem_scalar_st * t;
  struct ossl_ml_kem_scalar_st * m;
  struct ossl_ml_kem_scalar_st * s;
  uint8_t * z;
  uint8_t * d;
  int prov_flags;
  uint8_t rho_pkhash[64];
  uint8_t * seedbuf;
  uint8_t * encoded_dk;
};

c_typedef struct ossl_ml_kem_key_st ML_KEM_KEY;

c_proto void ossl_ml_kem_key_free(ML_KEM_KEY * key);

c_struct prov_ctx_st {
  const OSSL_CORE_HANDLE * handle;
  OSSL_LIB_CTX * libctx;
  BIO_METHOD * corebiometh;
  OSSL_FUNC_core_get_params_fn * core_get_params;
};

c_typedef struct prov_ctx_st PROV_CTX;

c_proto OSSL_LIB_CTX * ossl_prov_ctx_get0_libctx(PROV_CTX * ctx);

c_global extern const OSSL_DISPATCH ossl_dh_keymgmt_functions[];

c_global extern const OSSL_DISPATCH ossl_dhx_keymgmt_functions[];

c_global extern const OSSL_DISPATCH ossl_dsa_keymgmt_functions[];

c_global extern const OSSL_DISPATCH ossl_rsa_keymgmt_functions[];

c_global extern const OSSL_DISPATCH ossl_rsapss_keymgmt_functions[];

c_global extern const OSSL_DISPATCH ossl_ec_keymgmt_functions[];

c_global extern const OSSL_DISPATCH ossl_x25519_keymgmt_functions[];

c_global extern const OSSL_DISPATCH ossl_x448_keymgmt_functions[];

c_global extern const OSSL_DISPATCH ossl_ed25519_keymgmt_functions[];

c_global extern const OSSL_DISPATCH ossl_ed448_keymgmt_functions[];

c_global extern const OSSL_DISPATCH ossl_sm2_keymgmt_functions[];

c_global extern const OSSL_DISPATCH ossl_ml_dsa_44_keymgmt_functions[];

c_global extern const OSSL_DISPATCH ossl_ml_dsa_65_keymgmt_functions[];

c_global extern const OSSL_DISPATCH ossl_ml_dsa_87_keymgmt_functions[];

c_global extern const OSSL_DISPATCH ossl_ml_kem_512_keymgmt_functions[];

c_global extern const OSSL_DISPATCH ossl_ml_kem_768_keymgmt_functions[];

c_global extern const OSSL_DISPATCH ossl_ml_kem_1024_keymgmt_functions[];

c_global extern const OSSL_DISPATCH ossl_slh_dsa_sha2_128s_keymgmt_functions[];

c_global extern const OSSL_DISPATCH ossl_slh_dsa_sha2_128f_keymgmt_functions[];

c_global extern const OSSL_DISPATCH ossl_slh_dsa_sha2_192s_keymgmt_functions[];

c_global extern const OSSL_DISPATCH ossl_slh_dsa_sha2_192f_keymgmt_functions[];

c_global extern const OSSL_DISPATCH ossl_slh_dsa_sha2_256s_keymgmt_functions[];

c_global extern const OSSL_DISPATCH ossl_slh_dsa_sha2_256f_keymgmt_functions[];

c_global extern const OSSL_DISPATCH ossl_slh_dsa_shake_128s_keymgmt_functions[];

c_global extern const OSSL_DISPATCH ossl_slh_dsa_shake_128f_keymgmt_functions[];

c_global extern const OSSL_DISPATCH ossl_slh_dsa_shake_192s_keymgmt_functions[];

c_global extern const OSSL_DISPATCH ossl_slh_dsa_shake_192f_keymgmt_functions[];

c_global extern const OSSL_DISPATCH ossl_slh_dsa_shake_256s_keymgmt_functions[];

c_global extern const OSSL_DISPATCH ossl_slh_dsa_shake_256f_keymgmt_functions[];

c_proto OSSL_FUNC_keymgmt_export_fn * ossl_prov_get_keymgmt_export(const OSSL_DISPATCH * fns);

c_proto int ossl_read_der(PROV_CTX * provctx, OSSL_CORE_BIO * cin, unsigned char * * data, long * len);

c_proto ML_DSA_KEY * ossl_ml_dsa_d2i_PUBKEY(const uint8_t * pubenc, int publen, int evp_type, PROV_CTX * provctx, const char * propq);

c_proto ML_DSA_KEY * ossl_ml_dsa_d2i_PKCS8(const uint8_t * prvenc, int prvlen, int evp_type, PROV_CTX * provctx, const char * propq);

c_proto ML_KEM_KEY * ossl_ml_kem_d2i_PUBKEY(const uint8_t * pubenc, int publen, int evp_type, PROV_CTX * provctx, const char * propq);

c_proto ML_KEM_KEY * ossl_ml_kem_d2i_PKCS8(const uint8_t * prvenc, int prvlen, int evp_type, PROV_CTX * provctx, const char * propq);

c_pp "__attribute__((unused))"
c_global static const OSSL_PARAM der2key_set_ctx_params_list[2] = { { (("properties")), (4), ((((void *)0))), (0), ((size_t)-1) }, { ((void *)0), 0, ((void *)0), 0, 0 } };

c_struct der2key_set_ctx_params_st {
  OSSL_PARAM * propq;
};

c_pp "__attribute__((unused))"
c_fn static int der2key_set_ctx_params_decoder(const OSSL_PARAM * p, struct der2key_set_ctx_params_st * r) {
  const char * s;
  memset(r, 0, (sizeof((*r))));
  if (p != ((void *)0))
    for (; (s = p->key) != ((void *)0); p++) {
      if (OSSL_PARAM_is_internal_name(s))
        switch (s == OSSL_DECODER_PARAM_properties ? 1599 : -1) {
        default:
          break;
        case 1599:
          goto ossl_decoder_param_properties;
        }
      if (__builtin_expect(!!(strcmp("properties", s + 0) == 0), 1)) {
        ossl_decoder_param_properties:
        if (__builtin_expect(!!(r->propq != ((void *)0)), 0)) {
          (ERR_new(), ERR_set_debug("./providers/implementations/encode_decode/decode_der2key.inc", 55, __func__), ERR_set_error)(57, 252, "param %s is repeated", s);
          return 0;
        }
        r->propq = (OSSL_PARAM *)p;
      }
    }
  return 1;
}

c_typedef struct {
  ASN1_OBJECT * oid;
} BARE_ALGOR;

c_typedef struct {
  BARE_ALGOR algor;
  ASN1_BIT_STRING * pubkey;
} BARE_PUBKEY;

c_global static const ASN1_TEMPLATE BARE_ALGOR_seq_tt[1] = { { (0), (0), __builtin_offsetof(BARE_ALGOR, oid), "oid", (ASN1_OBJECT_it) } };

c_fn static const ASN1_ITEM * BARE_ALGOR_it(void) {
  static const ASN1_ITEM local_it = { 1, 16, BARE_ALGOR_seq_tt, (sizeof((BARE_ALGOR_seq_tt))) / (sizeof(ASN1_TEMPLATE)), ((void *)0), (sizeof(BARE_ALGOR)), "BARE_ALGOR" };
  return &local_it;
}

c_global static const ASN1_TEMPLATE BARE_PUBKEY_seq_tt[2] = { { ((1 << 12)), (0), __builtin_offsetof(BARE_PUBKEY, algor), "algor", (BARE_ALGOR_it) }, { (0), (0), __builtin_offsetof(BARE_PUBKEY, pubkey), "pubkey", (ASN1_BIT_STRING_it) } };

c_fn static const ASN1_ITEM * BARE_PUBKEY_it(void) {
  static const ASN1_ITEM local_it = { 1, 16, BARE_PUBKEY_seq_tt, (sizeof((BARE_PUBKEY_seq_tt))) / (sizeof(ASN1_TEMPLATE)), ((void *)0), (sizeof(BARE_PUBKEY)), "BARE_PUBKEY" };
  return &local_it;
}

c_fwd struct der2key_ctx_st;

c_typedef_fn int check_key_fn(void *, struct der2key_ctx_st *);

c_typedef_fn void adjust_key_fn(void *, struct der2key_ctx_st *);

c_typedef_fn void free_key_fn(void *);

c_typedef_fn void * d2i_PKCS8_fn(const unsigned char * *, long, struct der2key_ctx_st *);

c_typedef_fn void * d2i_PUBKEY_fn(const unsigned char * *, long, struct der2key_ctx_st *);

c_struct keytype_desc_st {
  const char * keytype_name;
  const OSSL_DISPATCH * fns;
  const char * structure_name;
  int evp_type;
  int selection_mask;
  d2i_of_void * d2i_private_key;
  d2i_of_void * d2i_public_key;
  d2i_of_void * d2i_key_params;
  d2i_PKCS8_fn * d2i_PKCS8;
  d2i_PUBKEY_fn * d2i_PUBKEY;
  check_key_fn * check_key;
  adjust_key_fn * adjust_key;
  free_key_fn * free_key;
};

c_struct der2key_ctx_st {
  PROV_CTX * provctx;
  char propq[256];
  const struct keytype_desc_st * desc;
  int selection;
  unsigned int flag_fatal : 1;
};

c_typedef_fn void * key_from_pkcs8_t(const PKCS8_PRIV_KEY_INFO *, OSSL_LIB_CTX *, const char *);

c_fn static void * der2key_decode_p8(const unsigned char * * input_der, long input_der_len, struct der2key_ctx_st * ctx, key_from_pkcs8_t * key_from_pkcs8) {
  PKCS8_PRIV_KEY_INFO * p8inf = ((void *)0);
  const X509_ALGOR * alg = ((void *)0);
  void * key = ((void *)0);
  if ((p8inf = d2i_PKCS8_PRIV_KEY_INFO(((void *)0), input_der, input_der_len)) != ((void *)0) && PKCS8_pkey_get0(((void *)0), ((void *)0), ((void *)0), &alg, p8inf) && (OBJ_obj2nid(alg->algorithm) == ctx->desc->evp_type || (OBJ_obj2nid(alg->algorithm) == 408 && ctx->desc->evp_type == 1172)))
    key = key_from_pkcs8(p8inf, ossl_prov_ctx_get0_libctx((ctx->provctx)), ctx->propq);
  PKCS8_PRIV_KEY_INFO_free(p8inf);
  return key;
}

c_proto static void der2key_freectx(void * arg0);

c_proto static int der2key_decode(void * arg0, OSSL_CORE_BIO * arg1, int arg2, OSSL_CALLBACK * arg3, void * arg4, OSSL_PASSPHRASE_CALLBACK * arg5, void * arg6);

c_proto static int der2key_export_object(void * arg0, const void * arg1, size_t arg2, OSSL_CALLBACK * arg3, void * arg4);

c_proto static const OSSL_PARAM * der2key_settable_ctx_params(void * arg0);

c_proto static int der2key_set_ctx_params(void * arg0, const OSSL_PARAM * arg1);

c_fn static struct der2key_ctx_st * der2key_newctx(void * provctx, const struct keytype_desc_st * desc) {
  struct der2key_ctx_st * ctx = CRYPTO_zalloc((sizeof((*ctx))), "providers/implementations/encode_decode/decode_der2key.c", 165);
  if (ctx != ((void *)0)) {
    ctx->provctx = provctx;
    ctx->desc = desc;
  }
  return ctx;
}

c_fn static const OSSL_PARAM * der2key_settable_ctx_params(void * provctx) {
  return der2key_set_ctx_params_list;
}

c_fn static int der2key_set_ctx_params(void * vctx, const OSSL_PARAM * params) {
  struct der2key_ctx_st * ctx = vctx;
  struct der2key_set_ctx_params_st p;
  char * str;
  if (ctx == ((void *)0) || !der2key_set_ctx_params_decoder(params, &p))
    return 0;
  str = ctx->propq;
  if (p.propq != ((void *)0) && !OSSL_PARAM_get_utf8_string(p.propq, &str, (sizeof((ctx->propq)))))
    return 0;
  return 1;
}

c_fn static void der2key_freectx(void * vctx) {
  struct der2key_ctx_st * ctx = vctx;
  CRYPTO_free(ctx, "providers/implementations/encode_decode/decode_der2key.c", 200);
}

c_fn static int der2key_check_selection(int selection, const struct keytype_desc_st * desc) {
  int checks[3] = { 1, 2, (4 | 128) };
  size_t i;
  if (selection == 0)
    return 1;
  for (i = 0; i < ((sizeof((checks))) / (sizeof(((checks)[0])))); i++) {
    int check1 = (selection & checks[i]) != 0;
    int check2 = (desc->selection_mask & checks[i]) != 0;
    if (check1)
      return check2;
  }
  return 0;
}

c_fn static int der2key_decode(void * vctx, OSSL_CORE_BIO * cin, int selection, OSSL_CALLBACK * data_cb, void * data_cbarg, OSSL_PASSPHRASE_CALLBACK * pw_cb, void * pw_cbarg) {
  struct der2key_ctx_st * ctx = vctx;
  unsigned char * der = ((void *)0);
  const unsigned char * derp;
  long der_len = 0;
  void * key = ((void *)0);
  int ok = 0;
  ctx->selection = selection;
  if (selection == 0)
    selection = ctx->desc->selection_mask;
  if ((selection & ctx->desc->selection_mask) == 0) {
    (ERR_new(), ERR_set_debug("providers/implementations/encode_decode/decode_der2key.c", 260, __func__), ERR_set_error)((57), ((262 | (2 << 18L))), ((void *)0));
    return 0;
  }
  ok = ossl_read_der(ctx->provctx, cin, &der, &der_len);
  if (!ok)
    goto next;
  ok = 0;
  ERR_set_mark();
  if ((selection & 1) != 0) {
    derp = der;
    if (ctx->desc->d2i_PKCS8 != ((void *)0)) {
      key = ctx->desc->d2i_PKCS8(&derp, der_len, ctx);
      if (ctx->flag_fatal) {
        ERR_clear_last_mark();
        goto end;
      }
    } else
      if (ctx->desc->d2i_private_key != ((void *)0)) {
        key = ctx->desc->d2i_private_key(((void *)0), &derp, der_len);
      }
    if (key == ((void *)0) && ctx->selection != 0) {
      ERR_clear_last_mark();
      goto next;
    }
  }
  if (key == ((void *)0) && (selection & 2) != 0) {
    derp = der;
    if (ctx->desc->d2i_PUBKEY != ((void *)0))
      key = ctx->desc->d2i_PUBKEY(&derp, der_len, ctx);
    else
      if (ctx->desc->d2i_public_key != ((void *)0))
        key = ctx->desc->d2i_public_key(((void *)0), &derp, der_len);
    if (key == ((void *)0) && ctx->selection != 0) {
      ERR_clear_last_mark();
      goto next;
    }
  }
  if (key == ((void *)0) && (selection & (4 | 128)) != 0) {
    derp = der;
    if (ctx->desc->d2i_key_params != ((void *)0))
      key = ctx->desc->d2i_key_params(((void *)0), &derp, der_len);
    if (key == ((void *)0) && ctx->selection != 0) {
      ERR_clear_last_mark();
      goto next;
    }
  }
  if (key == ((void *)0))
    ERR_clear_last_mark();
  else
    ERR_pop_to_mark();
  if (key != ((void *)0) && ctx->desc->check_key != ((void *)0) && !ctx->desc->check_key(key, ctx)) {
    ctx->desc->free_key(key);
    key = ((void *)0);
  }
  if (key != ((void *)0) && ctx->desc->adjust_key != ((void *)0))
    ctx->desc->adjust_key(key, ctx);
  next:
  ok = 1;
  CRYPTO_free(der, "providers/implementations/encode_decode/decode_der2key.c", 341);
  der = ((void *)0);
  if (key != ((void *)0)) {
    OSSL_PARAM params[4];
    int object_type = 2;
    params[0] = OSSL_PARAM_construct_int(OSSL_OBJECT_PARAM_type, &object_type);
    if (strcmp(ctx->desc->keytype_name, "EC") == 0 && (EC_KEY_get_flags(key) & 4) != 0)
      params[1] = OSSL_PARAM_construct_utf8_string(OSSL_OBJECT_PARAM_data_type, "SM2", 0);
    else
      params[1] = OSSL_PARAM_construct_utf8_string(OSSL_OBJECT_PARAM_data_type, (char *)ctx->desc->keytype_name, 0);
    params[2] = OSSL_PARAM_construct_octet_string(OSSL_OBJECT_PARAM_reference, &key, (sizeof((key))));
    params[3] = OSSL_PARAM_construct_end();
    ok = data_cb(params, data_cbarg);
  }
  end:
  ctx->desc->free_key(key);
  CRYPTO_free(der, "providers/implementations/encode_decode/decode_der2key.c", 370);
  return ok;
}

c_fn static int der2key_export_object(void * vctx, const void * reference, size_t reference_sz, OSSL_CALLBACK * export_cb, void * export_cbarg) {
  struct der2key_ctx_st * ctx = vctx;
  OSSL_FUNC_keymgmt_export_fn * export = ossl_prov_get_keymgmt_export(ctx->desc->fns);
  void * keydata;
  if (reference_sz == (sizeof((keydata))) && export != ((void *)0)) {
    int selection = ctx->selection;
    if (selection == 0)
      selection = ((1 | 2) | (4 | 128));
    keydata = *(void * *)reference;
    return export(keydata, selection, export_cb, export_cbarg);
  }
  return 0;
}

c_fn static void dh_free_key(void * key) {
  DH_free(key);
}

c_fn static void * dh_d2i_PKCS8(const unsigned char * * der, long der_len, struct der2key_ctx_st * ctx) {
  return der2key_decode_p8(der, der_len, ctx, (key_from_pkcs8_t *)ossl_dh_key_from_pkcs8);
}

c_fn static void * dh_d2i_PUBKEY(const unsigned char * * der, long der_len, struct der2key_ctx_st * ctx) {
  return ossl_d2i_DH_PUBKEY(((void *)0), der, der_len);
}

c_fn static void * dhx_d2i_PUBKEY(const unsigned char * * der, long der_len, struct der2key_ctx_st * ctx) {
  return ossl_d2i_DHx_PUBKEY(((void *)0), der, der_len);
}

c_fn static void dh_adjust(void * key, struct der2key_ctx_st * ctx) {
  ossl_dh_set0_libctx(key, ossl_prov_ctx_get0_libctx((ctx->provctx)));
}

c_fn static void dsa_free_key(void * key) {
  DSA_free(key);
}

c_fn static void * dsa_d2i_PKCS8(const unsigned char * * der, long der_len, struct der2key_ctx_st * ctx) {
  return der2key_decode_p8(der, der_len, ctx, (key_from_pkcs8_t *)ossl_dsa_key_from_pkcs8);
}

c_fn static void * dsa_d2i_PUBKEY(const unsigned char * * der, long der_len, struct der2key_ctx_st * ctx) {
  return ossl_d2i_DSA_PUBKEY(((void *)0), der, der_len);
}

c_fn static void dsa_adjust(void * key, struct der2key_ctx_st * ctx) {
  ossl_dsa_set0_libctx(key, ossl_prov_ctx_get0_libctx((ctx->provctx)));
}

c_fn static void ec_free_key(void * key) {
  EC_KEY_free(key);
}

c_fn static void * ec_d2i_PKCS8(const unsigned char * * der, long der_len, struct der2key_ctx_st * ctx) {
  return der2key_decode_p8(der, der_len, ctx, (key_from_pkcs8_t *)ossl_ec_key_from_pkcs8);
}

c_fn static void * ec_d2i_PUBKEY(const unsigned char * * der, long der_len, struct der2key_ctx_st * ctx) {
  return d2i_EC_PUBKEY(((void *)0), der, der_len);
}

c_fn static int ec_check(void * key, struct der2key_ctx_st * ctx) {
  int ret = 0;
  int sm2 = (EC_KEY_get_flags(key) & 4) != 0;
  if (sm2)
    ret = ctx->desc->evp_type == 1172 || ctx->desc->evp_type == 408;
  else
    ret = ctx->desc->evp_type != 1172;
  return ret;
}

c_fn static void ec_adjust(void * key, struct der2key_ctx_st * ctx) {
  ossl_ec_key_set0_libctx(key, ossl_prov_ctx_get0_libctx((ctx->provctx)));
}

c_fn static void * ecx_d2i_PKCS8(const unsigned char * * der, long der_len, struct der2key_ctx_st * ctx) {
  return der2key_decode_p8(der, der_len, ctx, (key_from_pkcs8_t *)ossl_ecx_key_from_pkcs8);
}

c_fn static void * ed25519_d2i_PUBKEY(const unsigned char * * der, long der_len, struct der2key_ctx_st * ctx) {
  return ossl_d2i_ED25519_PUBKEY(((void *)0), der, der_len);
}

c_fn static void * ed448_d2i_PUBKEY(const unsigned char * * der, long der_len, struct der2key_ctx_st * ctx) {
  return ossl_d2i_ED448_PUBKEY(((void *)0), der, der_len);
}

c_fn static void * x25519_d2i_PUBKEY(const unsigned char * * der, long der_len, struct der2key_ctx_st * ctx) {
  return ossl_d2i_X25519_PUBKEY(((void *)0), der, der_len);
}

c_fn static void * x448_d2i_PUBKEY(const unsigned char * * der, long der_len, struct der2key_ctx_st * ctx) {
  return ossl_d2i_X448_PUBKEY(((void *)0), der, der_len);
}

c_fn static void ecx_key_adjust(void * key, struct der2key_ctx_st * ctx) {
  ossl_ecx_key_set0_libctx(key, ossl_prov_ctx_get0_libctx((ctx->provctx)));
}

c_fn static void ecx_free_key(void * key) {
  ossl_ecx_key_free(key);
}

c_fn static void * sm2_d2i_PKCS8(const unsigned char * * der, long der_len, struct der2key_ctx_st * ctx) {
  return der2key_decode_p8(der, der_len, ctx, (key_from_pkcs8_t *)ossl_ec_key_from_pkcs8);
}

c_fn static void * ml_kem_d2i_PKCS8(const uint8_t * * der, long der_len, struct der2key_ctx_st * ctx) {
  ML_KEM_KEY * key;
  key = ossl_ml_kem_d2i_PKCS8(*der, der_len, ctx->desc->evp_type, ctx->provctx, ctx->propq);
  if (key != ((void *)0))
    *der += der_len;
  return key;
}

c_fn static inline void * ml_kem_d2i_PUBKEY(const uint8_t * * der, long der_len, struct der2key_ctx_st * ctx) {
  ML_KEM_KEY * key;
  key = ossl_ml_kem_d2i_PUBKEY(*der, der_len, ctx->desc->evp_type, ctx->provctx, ctx->propq);
  if (key != ((void *)0))
    *der += der_len;
  return key;
}

c_fn static void ml_kem_free_key(void * key) {
  ossl_ml_kem_key_free(key);
}

c_fn static void slh_dsa_free_key(void * key) {
  ossl_slh_dsa_key_free(key);
}

c_fn static void * slh_dsa_d2i_PKCS8(const uint8_t * * der, long der_len, struct der2key_ctx_st * ctx) {
  SLH_DSA_KEY * key = ((void *)0);
  SLH_DSA_KEY * ret = ((void *)0);
  OSSL_LIB_CTX * libctx = ossl_prov_ctx_get0_libctx((ctx->provctx));
  PKCS8_PRIV_KEY_INFO * p8inf = ((void *)0);
  const unsigned char * p;
  const X509_ALGOR * alg = ((void *)0);
  int plen;
  int ptype;
  if ((p8inf = d2i_PKCS8_PRIV_KEY_INFO(((void *)0), der, der_len)) == ((void *)0) || !PKCS8_pkey_get0(((void *)0), &p, &plen, &alg, p8inf))
    goto end;
  if ((X509_ALGOR_get0(((void *)0), &ptype, ((void *)0), alg), ptype != -1)) {
    (ERR_new(), ERR_set_debug("providers/implementations/encode_decode/decode_der2key.c", 689, __func__), ERR_set_error)(57, 249, "unexpected parameters with a PKCS#8 %s private key", ctx->desc->keytype_name);
    goto end;
  }
  if (OBJ_obj2nid(alg->algorithm) != ctx->desc->evp_type)
    goto end;
  if ((key = ossl_slh_dsa_key_new(libctx, ctx->propq, ctx->desc->keytype_name)) == ((void *)0))
    goto end;
  if (!ossl_slh_dsa_set_priv(key, p, plen))
    goto end;
  ret = key;
  end:
  PKCS8_PRIV_KEY_INFO_free(p8inf);
  if (ret == ((void *)0))
    ossl_slh_dsa_key_free(key);
  return ret;
}

c_fn static inline void * slh_dsa_d2i_PUBKEY(const uint8_t * * der, long der_len, struct der2key_ctx_st * ctx) {
  int ok = 0;
  OSSL_LIB_CTX * libctx = ossl_prov_ctx_get0_libctx((ctx->provctx));
  SLH_DSA_KEY * ret = ((void *)0);
  BARE_PUBKEY * spki = ((void *)0);
  const uint8_t * end = *der;
  size_t len;
  ret = ossl_slh_dsa_key_new(libctx, ctx->propq, ctx->desc->keytype_name);
  if (ret == ((void *)0))
    return ((void *)0);
  len = ossl_slh_dsa_key_get_pub_len(ret);
  if (der_len != 18 + (long)len) {
    (ERR_new(), ERR_set_debug("providers/implementations/encode_decode/decode_der2key.c", 741, __func__), ERR_set_error)(57, 141, "unexpected %s public key length: %ld != %ld", ctx->desc->keytype_name, der_len, 18 + (long)len);
    goto err;
  }
  if ((spki = CRYPTO_zalloc((sizeof((*spki))), "providers/implementations/encode_decode/decode_der2key.c", 748)) == ((void *)0))
    goto err;
  if (ASN1_item_d2i_ex((ASN1_VALUE * *)&spki, &end, der_len, (BARE_PUBKEY_it()), ((void *)0), ((void *)0)) == ((void *)0)) {
    (ERR_new(), ERR_set_debug("providers/implementations/encode_decode/decode_der2key.c", 755, __func__), ERR_set_error)(57, 141, "malformed %s public key ASN.1 encoding", ossl_slh_dsa_key_get_name(ret));
    goto err;
  }
  if ((spki->pubkey->flags & 7) != 0 || end != *der + der_len) {
    (ERR_new(), ERR_set_debug("providers/implementations/encode_decode/decode_der2key.c", 763, __func__), ERR_set_error)(57, 141, "malformed %s public key ASN.1 encoding", ossl_slh_dsa_key_get_name(ret));
    goto err;
  }
  if (OBJ_cmp(OBJ_nid2obj(ctx->desc->evp_type), spki->algor.oid) != 0) {
    (ERR_new(), ERR_set_debug("providers/implementations/encode_decode/decode_der2key.c", 769, __func__), ERR_set_error)(57, 141, "unexpected algorithm OID for an %s public key", ossl_slh_dsa_key_get_name(ret));
    goto err;
  }
  if (!ossl_slh_dsa_set_pub(ret, spki->pubkey->data, spki->pubkey->length)) {
    (ERR_new(), ERR_set_debug("providers/implementations/encode_decode/decode_der2key.c", 776, __func__), ERR_set_error)(57, 141, "failed to parse %s public key from the input data", ossl_slh_dsa_key_get_name(ret));
    goto err;
  }
  ok = 1;
  err:
  if (spki != ((void *)0)) {
    ASN1_OBJECT_free(spki->algor.oid);
    ASN1_BIT_STRING_free(spki->pubkey);
    CRYPTO_free(spki, "providers/implementations/encode_decode/decode_der2key.c", 786);
  }
  if (!ok) {
    ossl_slh_dsa_key_free(ret);
    ret = ((void *)0);
  }
  return ret;
}

c_fn static void rsa_free_key(void * key) {
  RSA_free(key);
}

c_fn static void * rsa_d2i_PKCS8(const unsigned char * * der, long der_len, struct der2key_ctx_st * ctx) {
  return der2key_decode_p8(der, der_len, ctx, (key_from_pkcs8_t *)ossl_rsa_key_from_pkcs8);
}

c_fn static void * rsa_d2i_PUBKEY(const unsigned char * * der, long der_len, struct der2key_ctx_st * ctx) {
  return d2i_RSA_PUBKEY(((void *)0), der, der_len);
}

c_fn static int rsa_check(void * key, struct der2key_ctx_st * ctx) {
  int valid;
  switch (RSA_test_flags(key, 61440)) {
  case 0:
    valid = (ctx->desc->evp_type == 6);
  break;
  case 4096:
    valid = (ctx->desc->evp_type == 912);
  break;
  default:
    valid = 0;
  }
  valid = (valid && ossl_rsa_check_factors(key));
  return valid;
}

c_fn static void rsa_adjust(void * key, struct der2key_ctx_st * ctx) {
  ossl_rsa_set0_libctx(key, ossl_prov_ctx_get0_libctx((ctx->provctx)));
}

c_fn static void ml_dsa_free_key(void * key) {
  ossl_ml_dsa_key_free(key);
}

c_fn static void * ml_dsa_d2i_PKCS8(const uint8_t * * der, long der_len, struct der2key_ctx_st * ctx) {
  ML_DSA_KEY * key;
  key = ossl_ml_dsa_d2i_PKCS8(*der, der_len, ctx->desc->evp_type, ctx->provctx, ctx->propq);
  if (key != ((void *)0))
    *der += der_len;
  return key;
}

c_fn static inline void * ml_dsa_d2i_PUBKEY(const uint8_t * * der, long der_len, struct der2key_ctx_st * ctx) {
  ML_DSA_KEY * key;
  key = ossl_ml_dsa_d2i_PUBKEY(*der, der_len, ctx->desc->evp_type, ctx->provctx, ctx->propq);
  if (key != ((void *)0))
    *der += der_len;
  return key;
}

c_global static const struct keytype_desc_st PrivateKeyInfo_dh_desc = {
  "DH", ossl_dh_keymgmt_functions, "PrivateKeyInfo", 28, (1), ((void *)0), ((void *)0), ((void *)0),
  dh_d2i_PKCS8, ((void *)0), ((void *)0), dh_adjust, dh_free_key
};

c_proto static void * PrivateKeyInfo_der2dh_newctx(void * arg0);

c_fn static void * PrivateKeyInfo_der2dh_newctx(void * provctx) {
  return der2key_newctx(provctx, &PrivateKeyInfo_dh_desc);
}

c_fn static int PrivateKeyInfo_der2dh_does_selection(void * provctx, int selection) {
  return der2key_check_selection(selection, &PrivateKeyInfo_dh_desc);
}

c_global const OSSL_DISPATCH ossl_PrivateKeyInfo_der_to_dh_decoder_functions[8] = { { 1, (void (*)(void))PrivateKeyInfo_der2dh_newctx }, { 2, (void (*)(void))der2key_freectx }, { 10, (void (*)(void))PrivateKeyInfo_der2dh_does_selection }, { 11, (void (*)(void))der2key_decode }, { 20, (void (*)(void))der2key_export_object }, { 6, (void (*)(void))der2key_settable_ctx_params }, { 5, (void (*)(void))der2key_set_ctx_params }, { 0, ((void *)0) } };

c_global static const struct keytype_desc_st SubjectPublicKeyInfo_dh_desc = {
  "DH", ossl_dh_keymgmt_functions, "SubjectPublicKeyInfo", 28, (2), ((void *)0), ((void *)0), ((void *)0),
  ((void *)0), dh_d2i_PUBKEY, ((void *)0), dh_adjust, dh_free_key
};

c_proto static void * SubjectPublicKeyInfo_der2dh_newctx(void * arg0);

c_fn static void * SubjectPublicKeyInfo_der2dh_newctx(void * provctx) {
  return der2key_newctx(provctx, &SubjectPublicKeyInfo_dh_desc);
}

c_fn static int SubjectPublicKeyInfo_der2dh_does_selection(void * provctx, int selection) {
  return der2key_check_selection(selection, &SubjectPublicKeyInfo_dh_desc);
}

c_global const OSSL_DISPATCH ossl_SubjectPublicKeyInfo_der_to_dh_decoder_functions[8] = { { 1, (void (*)(void))SubjectPublicKeyInfo_der2dh_newctx }, { 2, (void (*)(void))der2key_freectx }, { 10, (void (*)(void))SubjectPublicKeyInfo_der2dh_does_selection }, { 11, (void (*)(void))der2key_decode }, { 20, (void (*)(void))der2key_export_object }, { 6, (void (*)(void))der2key_settable_ctx_params }, { 5, (void (*)(void))der2key_set_ctx_params }, { 0, ((void *)0) } };

c_global static const struct keytype_desc_st type_specific_params_dh_desc = {
  "DH", ossl_dh_keymgmt_functions, "type-specific", 28, ((4 | 128)), ((void *)0), ((void *)0), (d2i_of_void *)d2i_DHparams,
  ((void *)0), ((void *)0), ((void *)0), dh_adjust, dh_free_key
};

c_proto static void * type_specific_params_der2dh_newctx(void * arg0);

c_fn static void * type_specific_params_der2dh_newctx(void * provctx) {
  return der2key_newctx(provctx, &type_specific_params_dh_desc);
}

c_fn static int type_specific_params_der2dh_does_selection(void * provctx, int selection) {
  return der2key_check_selection(selection, &type_specific_params_dh_desc);
}

c_global const OSSL_DISPATCH ossl_type_specific_params_der_to_dh_decoder_functions[8] = { { 1, (void (*)(void))type_specific_params_der2dh_newctx }, { 2, (void (*)(void))der2key_freectx }, { 10, (void (*)(void))type_specific_params_der2dh_does_selection }, { 11, (void (*)(void))der2key_decode }, { 20, (void (*)(void))der2key_export_object }, { 6, (void (*)(void))der2key_settable_ctx_params }, { 5, (void (*)(void))der2key_set_ctx_params }, { 0, ((void *)0) } };

c_global static const struct keytype_desc_st DH_dh_desc = {
  "DH", ossl_dh_keymgmt_functions, "DH", 28, ((4 | 128)), ((void *)0), ((void *)0), (d2i_of_void *)d2i_DHparams,
  ((void *)0), ((void *)0), ((void *)0), dh_adjust, dh_free_key
};

c_proto static void * DH_der2dh_newctx(void * arg0);

c_fn static void * DH_der2dh_newctx(void * provctx) {
  return der2key_newctx(provctx, &DH_dh_desc);
}

c_fn static int DH_der2dh_does_selection(void * provctx, int selection) {
  return der2key_check_selection(selection, &DH_dh_desc);
}

c_global const OSSL_DISPATCH ossl_DH_der_to_dh_decoder_functions[8] = { { 1, (void (*)(void))DH_der2dh_newctx }, { 2, (void (*)(void))der2key_freectx }, { 10, (void (*)(void))DH_der2dh_does_selection }, { 11, (void (*)(void))der2key_decode }, { 20, (void (*)(void))der2key_export_object }, { 6, (void (*)(void))der2key_settable_ctx_params }, { 5, (void (*)(void))der2key_set_ctx_params }, { 0, ((void *)0) } };

c_global static const struct keytype_desc_st PrivateKeyInfo_dhx_desc = {
  "DHX", ossl_dhx_keymgmt_functions, "PrivateKeyInfo", 920, (1), ((void *)0), ((void *)0), ((void *)0),
  dh_d2i_PKCS8, ((void *)0), ((void *)0), dh_adjust, dh_free_key
};

c_proto static void * PrivateKeyInfo_der2dhx_newctx(void * arg0);

c_fn static void * PrivateKeyInfo_der2dhx_newctx(void * provctx) {
  return der2key_newctx(provctx, &PrivateKeyInfo_dhx_desc);
}

c_fn static int PrivateKeyInfo_der2dhx_does_selection(void * provctx, int selection) {
  return der2key_check_selection(selection, &PrivateKeyInfo_dhx_desc);
}

c_global const OSSL_DISPATCH ossl_PrivateKeyInfo_der_to_dhx_decoder_functions[8] = { { 1, (void (*)(void))PrivateKeyInfo_der2dhx_newctx }, { 2, (void (*)(void))der2key_freectx }, { 10, (void (*)(void))PrivateKeyInfo_der2dhx_does_selection }, { 11, (void (*)(void))der2key_decode }, { 20, (void (*)(void))der2key_export_object }, { 6, (void (*)(void))der2key_settable_ctx_params }, { 5, (void (*)(void))der2key_set_ctx_params }, { 0, ((void *)0) } };

c_global static const struct keytype_desc_st SubjectPublicKeyInfo_dhx_desc = {
  "DHX", ossl_dhx_keymgmt_functions, "SubjectPublicKeyInfo", 920, (2), ((void *)0), ((void *)0), ((void *)0),
  ((void *)0), dhx_d2i_PUBKEY, ((void *)0), dh_adjust, dh_free_key
};

c_proto static void * SubjectPublicKeyInfo_der2dhx_newctx(void * arg0);

c_fn static void * SubjectPublicKeyInfo_der2dhx_newctx(void * provctx) {
  return der2key_newctx(provctx, &SubjectPublicKeyInfo_dhx_desc);
}

c_fn static int SubjectPublicKeyInfo_der2dhx_does_selection(void * provctx, int selection) {
  return der2key_check_selection(selection, &SubjectPublicKeyInfo_dhx_desc);
}

c_global const OSSL_DISPATCH ossl_SubjectPublicKeyInfo_der_to_dhx_decoder_functions[8] = { { 1, (void (*)(void))SubjectPublicKeyInfo_der2dhx_newctx }, { 2, (void (*)(void))der2key_freectx }, { 10, (void (*)(void))SubjectPublicKeyInfo_der2dhx_does_selection }, { 11, (void (*)(void))der2key_decode }, { 20, (void (*)(void))der2key_export_object }, { 6, (void (*)(void))der2key_settable_ctx_params }, { 5, (void (*)(void))der2key_set_ctx_params }, { 0, ((void *)0) } };

c_global static const struct keytype_desc_st type_specific_params_dhx_desc = {
  "DHX", ossl_dhx_keymgmt_functions, "type-specific", 920, ((4 | 128)), ((void *)0), ((void *)0), (d2i_of_void *)d2i_DHxparams,
  ((void *)0), ((void *)0), ((void *)0), dh_adjust, dh_free_key
};

c_proto static void * type_specific_params_der2dhx_newctx(void * arg0);

c_fn static void * type_specific_params_der2dhx_newctx(void * provctx) {
  return der2key_newctx(provctx, &type_specific_params_dhx_desc);
}

c_fn static int type_specific_params_der2dhx_does_selection(void * provctx, int selection) {
  return der2key_check_selection(selection, &type_specific_params_dhx_desc);
}

c_global const OSSL_DISPATCH ossl_type_specific_params_der_to_dhx_decoder_functions[8] = { { 1, (void (*)(void))type_specific_params_der2dhx_newctx }, { 2, (void (*)(void))der2key_freectx }, { 10, (void (*)(void))type_specific_params_der2dhx_does_selection }, { 11, (void (*)(void))der2key_decode }, { 20, (void (*)(void))der2key_export_object }, { 6, (void (*)(void))der2key_settable_ctx_params }, { 5, (void (*)(void))der2key_set_ctx_params }, { 0, ((void *)0) } };

c_global static const struct keytype_desc_st DHX_dhx_desc = {
  "DHX", ossl_dhx_keymgmt_functions, "DHX", 920, ((4 | 128)), ((void *)0), ((void *)0), (d2i_of_void *)d2i_DHxparams,
  ((void *)0), ((void *)0), ((void *)0), dh_adjust, dh_free_key
};

c_proto static void * DHX_der2dhx_newctx(void * arg0);

c_fn static void * DHX_der2dhx_newctx(void * provctx) {
  return der2key_newctx(provctx, &DHX_dhx_desc);
}

c_fn static int DHX_der2dhx_does_selection(void * provctx, int selection) {
  return der2key_check_selection(selection, &DHX_dhx_desc);
}

c_global const OSSL_DISPATCH ossl_DHX_der_to_dhx_decoder_functions[8] = { { 1, (void (*)(void))DHX_der2dhx_newctx }, { 2, (void (*)(void))der2key_freectx }, { 10, (void (*)(void))DHX_der2dhx_does_selection }, { 11, (void (*)(void))der2key_decode }, { 20, (void (*)(void))der2key_export_object }, { 6, (void (*)(void))der2key_settable_ctx_params }, { 5, (void (*)(void))der2key_set_ctx_params }, { 0, ((void *)0) } };

c_global static const struct keytype_desc_st PrivateKeyInfo_dsa_desc = {
  "DSA", ossl_dsa_keymgmt_functions, "PrivateKeyInfo", 116, (1), ((void *)0), ((void *)0), ((void *)0),
  dsa_d2i_PKCS8, ((void *)0), ((void *)0), dsa_adjust, dsa_free_key
};

c_proto static void * PrivateKeyInfo_der2dsa_newctx(void * arg0);

c_fn static void * PrivateKeyInfo_der2dsa_newctx(void * provctx) {
  return der2key_newctx(provctx, &PrivateKeyInfo_dsa_desc);
}

c_fn static int PrivateKeyInfo_der2dsa_does_selection(void * provctx, int selection) {
  return der2key_check_selection(selection, &PrivateKeyInfo_dsa_desc);
}

c_global const OSSL_DISPATCH ossl_PrivateKeyInfo_der_to_dsa_decoder_functions[8] = { { 1, (void (*)(void))PrivateKeyInfo_der2dsa_newctx }, { 2, (void (*)(void))der2key_freectx }, { 10, (void (*)(void))PrivateKeyInfo_der2dsa_does_selection }, { 11, (void (*)(void))der2key_decode }, { 20, (void (*)(void))der2key_export_object }, { 6, (void (*)(void))der2key_settable_ctx_params }, { 5, (void (*)(void))der2key_set_ctx_params }, { 0, ((void *)0) } };

c_global static const struct keytype_desc_st SubjectPublicKeyInfo_dsa_desc = {
  "DSA", ossl_dsa_keymgmt_functions, "SubjectPublicKeyInfo", 116, (2), ((void *)0), ((void *)0), ((void *)0),
  ((void *)0), dsa_d2i_PUBKEY, ((void *)0), dsa_adjust, dsa_free_key
};

c_proto static void * SubjectPublicKeyInfo_der2dsa_newctx(void * arg0);

c_fn static void * SubjectPublicKeyInfo_der2dsa_newctx(void * provctx) {
  return der2key_newctx(provctx, &SubjectPublicKeyInfo_dsa_desc);
}

c_fn static int SubjectPublicKeyInfo_der2dsa_does_selection(void * provctx, int selection) {
  return der2key_check_selection(selection, &SubjectPublicKeyInfo_dsa_desc);
}

c_global const OSSL_DISPATCH ossl_SubjectPublicKeyInfo_der_to_dsa_decoder_functions[8] = { { 1, (void (*)(void))SubjectPublicKeyInfo_der2dsa_newctx }, { 2, (void (*)(void))der2key_freectx }, { 10, (void (*)(void))SubjectPublicKeyInfo_der2dsa_does_selection }, { 11, (void (*)(void))der2key_decode }, { 20, (void (*)(void))der2key_export_object }, { 6, (void (*)(void))der2key_settable_ctx_params }, { 5, (void (*)(void))der2key_set_ctx_params }, { 0, ((void *)0) } };

c_global static const struct keytype_desc_st type_specific_dsa_desc = {
  "DSA", ossl_dsa_keymgmt_functions, "type-specific", 116, (((1 | 2) | (4 | 128))), (d2i_of_void *)d2i_DSAPrivateKey, (d2i_of_void *)d2i_DSAPublicKey, (d2i_of_void *)d2i_DSAparams,
  ((void *)0), ((void *)0), ((void *)0), dsa_adjust, dsa_free_key
};

c_proto static void * type_specific_der2dsa_newctx(void * arg0);

c_fn static void * type_specific_der2dsa_newctx(void * provctx) {
  return der2key_newctx(provctx, &type_specific_dsa_desc);
}

c_fn static int type_specific_der2dsa_does_selection(void * provctx, int selection) {
  return der2key_check_selection(selection, &type_specific_dsa_desc);
}

c_global const OSSL_DISPATCH ossl_type_specific_der_to_dsa_decoder_functions[8] = { { 1, (void (*)(void))type_specific_der2dsa_newctx }, { 2, (void (*)(void))der2key_freectx }, { 10, (void (*)(void))type_specific_der2dsa_does_selection }, { 11, (void (*)(void))der2key_decode }, { 20, (void (*)(void))der2key_export_object }, { 6, (void (*)(void))der2key_settable_ctx_params }, { 5, (void (*)(void))der2key_set_ctx_params }, { 0, ((void *)0) } };

c_global static const struct keytype_desc_st DSA_dsa_desc = {
  "DSA", ossl_dsa_keymgmt_functions, "DSA", 116, (((1 | 2) | (4 | 128))), (d2i_of_void *)d2i_DSAPrivateKey, (d2i_of_void *)d2i_DSAPublicKey, (d2i_of_void *)d2i_DSAparams,
  ((void *)0), ((void *)0), ((void *)0), dsa_adjust, dsa_free_key
};

c_proto static void * DSA_der2dsa_newctx(void * arg0);

c_fn static void * DSA_der2dsa_newctx(void * provctx) {
  return der2key_newctx(provctx, &DSA_dsa_desc);
}

c_fn static int DSA_der2dsa_does_selection(void * provctx, int selection) {
  return der2key_check_selection(selection, &DSA_dsa_desc);
}

c_global const OSSL_DISPATCH ossl_DSA_der_to_dsa_decoder_functions[8] = { { 1, (void (*)(void))DSA_der2dsa_newctx }, { 2, (void (*)(void))der2key_freectx }, { 10, (void (*)(void))DSA_der2dsa_does_selection }, { 11, (void (*)(void))der2key_decode }, { 20, (void (*)(void))der2key_export_object }, { 6, (void (*)(void))der2key_settable_ctx_params }, { 5, (void (*)(void))der2key_set_ctx_params }, { 0, ((void *)0) } };

c_global static const struct keytype_desc_st PrivateKeyInfo_ec_desc = {
  "EC", ossl_ec_keymgmt_functions, "PrivateKeyInfo", 408, (1), ((void *)0), ((void *)0), ((void *)0),
  ec_d2i_PKCS8, ((void *)0), ec_check, ec_adjust, ec_free_key
};

c_proto static void * PrivateKeyInfo_der2ec_newctx(void * arg0);

c_fn static void * PrivateKeyInfo_der2ec_newctx(void * provctx) {
  return der2key_newctx(provctx, &PrivateKeyInfo_ec_desc);
}

c_fn static int PrivateKeyInfo_der2ec_does_selection(void * provctx, int selection) {
  return der2key_check_selection(selection, &PrivateKeyInfo_ec_desc);
}

c_global const OSSL_DISPATCH ossl_PrivateKeyInfo_der_to_ec_decoder_functions[8] = { { 1, (void (*)(void))PrivateKeyInfo_der2ec_newctx }, { 2, (void (*)(void))der2key_freectx }, { 10, (void (*)(void))PrivateKeyInfo_der2ec_does_selection }, { 11, (void (*)(void))der2key_decode }, { 20, (void (*)(void))der2key_export_object }, { 6, (void (*)(void))der2key_settable_ctx_params }, { 5, (void (*)(void))der2key_set_ctx_params }, { 0, ((void *)0) } };

c_global static const struct keytype_desc_st SubjectPublicKeyInfo_ec_desc = {
  "EC", ossl_ec_keymgmt_functions, "SubjectPublicKeyInfo", 408, (2), ((void *)0), ((void *)0), ((void *)0),
  ((void *)0), ec_d2i_PUBKEY, ec_check, ec_adjust, ec_free_key
};

c_proto static void * SubjectPublicKeyInfo_der2ec_newctx(void * arg0);

c_fn static void * SubjectPublicKeyInfo_der2ec_newctx(void * provctx) {
  return der2key_newctx(provctx, &SubjectPublicKeyInfo_ec_desc);
}

c_fn static int SubjectPublicKeyInfo_der2ec_does_selection(void * provctx, int selection) {
  return der2key_check_selection(selection, &SubjectPublicKeyInfo_ec_desc);
}

c_global const OSSL_DISPATCH ossl_SubjectPublicKeyInfo_der_to_ec_decoder_functions[8] = { { 1, (void (*)(void))SubjectPublicKeyInfo_der2ec_newctx }, { 2, (void (*)(void))der2key_freectx }, { 10, (void (*)(void))SubjectPublicKeyInfo_der2ec_does_selection }, { 11, (void (*)(void))der2key_decode }, { 20, (void (*)(void))der2key_export_object }, { 6, (void (*)(void))der2key_settable_ctx_params }, { 5, (void (*)(void))der2key_set_ctx_params }, { 0, ((void *)0) } };

c_global static const struct keytype_desc_st type_specific_no_pub_ec_desc = {
  "EC", ossl_ec_keymgmt_functions, "type-specific", 408, (1 | (4 | 128)), (d2i_of_void *)d2i_ECPrivateKey, ((void *)0), (d2i_of_void *)d2i_ECParameters,
  ((void *)0), ((void *)0), ec_check, ec_adjust, ec_free_key
};

c_proto static void * type_specific_no_pub_der2ec_newctx(void * arg0);

c_fn static void * type_specific_no_pub_der2ec_newctx(void * provctx) {
  return der2key_newctx(provctx, &type_specific_no_pub_ec_desc);
}

c_fn static int type_specific_no_pub_der2ec_does_selection(void * provctx, int selection) {
  return der2key_check_selection(selection, &type_specific_no_pub_ec_desc);
}

c_global const OSSL_DISPATCH ossl_type_specific_no_pub_der_to_ec_decoder_functions[8] = { { 1, (void (*)(void))type_specific_no_pub_der2ec_newctx }, { 2, (void (*)(void))der2key_freectx }, { 10, (void (*)(void))type_specific_no_pub_der2ec_does_selection }, { 11, (void (*)(void))der2key_decode }, { 20, (void (*)(void))der2key_export_object }, { 6, (void (*)(void))der2key_settable_ctx_params }, { 5, (void (*)(void))der2key_set_ctx_params }, { 0, ((void *)0) } };

c_global static const struct keytype_desc_st EC_ec_desc = {
  "EC", ossl_ec_keymgmt_functions, "EC", 408, (1 | (4 | 128)), (d2i_of_void *)d2i_ECPrivateKey, ((void *)0), (d2i_of_void *)d2i_ECParameters,
  ((void *)0), ((void *)0), ec_check, ec_adjust, ec_free_key
};

c_proto static void * EC_der2ec_newctx(void * arg0);

c_fn static void * EC_der2ec_newctx(void * provctx) {
  return der2key_newctx(provctx, &EC_ec_desc);
}

c_fn static int EC_der2ec_does_selection(void * provctx, int selection) {
  return der2key_check_selection(selection, &EC_ec_desc);
}

c_global const OSSL_DISPATCH ossl_EC_der_to_ec_decoder_functions[8] = { { 1, (void (*)(void))EC_der2ec_newctx }, { 2, (void (*)(void))der2key_freectx }, { 10, (void (*)(void))EC_der2ec_does_selection }, { 11, (void (*)(void))der2key_decode }, { 20, (void (*)(void))der2key_export_object }, { 6, (void (*)(void))der2key_settable_ctx_params }, { 5, (void (*)(void))der2key_set_ctx_params }, { 0, ((void *)0) } };

c_global static const struct keytype_desc_st PrivateKeyInfo_x25519_desc = {
  "X25519", ossl_x25519_keymgmt_functions, "PrivateKeyInfo", 1034, (1), ((void *)0), ((void *)0), ((void *)0),
  ecx_d2i_PKCS8, ((void *)0), ((void *)0), ecx_key_adjust, ecx_free_key
};

c_proto static void * PrivateKeyInfo_der2x25519_newctx(void * arg0);

c_fn static void * PrivateKeyInfo_der2x25519_newctx(void * provctx) {
  return der2key_newctx(provctx, &PrivateKeyInfo_x25519_desc);
}

c_fn static int PrivateKeyInfo_der2x25519_does_selection(void * provctx, int selection) {
  return der2key_check_selection(selection, &PrivateKeyInfo_x25519_desc);
}

c_global const OSSL_DISPATCH ossl_PrivateKeyInfo_der_to_x25519_decoder_functions[8] = { { 1, (void (*)(void))PrivateKeyInfo_der2x25519_newctx }, { 2, (void (*)(void))der2key_freectx }, { 10, (void (*)(void))PrivateKeyInfo_der2x25519_does_selection }, { 11, (void (*)(void))der2key_decode }, { 20, (void (*)(void))der2key_export_object }, { 6, (void (*)(void))der2key_settable_ctx_params }, { 5, (void (*)(void))der2key_set_ctx_params }, { 0, ((void *)0) } };

c_global static const struct keytype_desc_st SubjectPublicKeyInfo_x25519_desc = {
  "X25519", ossl_x25519_keymgmt_functions, "SubjectPublicKeyInfo", 1034, (2), ((void *)0), ((void *)0), ((void *)0),
  ((void *)0), x25519_d2i_PUBKEY, ((void *)0), ecx_key_adjust, ecx_free_key
};

c_proto static void * SubjectPublicKeyInfo_der2x25519_newctx(void * arg0);

c_fn static void * SubjectPublicKeyInfo_der2x25519_newctx(void * provctx) {
  return der2key_newctx(provctx, &SubjectPublicKeyInfo_x25519_desc);
}

c_fn static int SubjectPublicKeyInfo_der2x25519_does_selection(void * provctx, int selection) {
  return der2key_check_selection(selection, &SubjectPublicKeyInfo_x25519_desc);
}

c_global const OSSL_DISPATCH ossl_SubjectPublicKeyInfo_der_to_x25519_decoder_functions[8] = { { 1, (void (*)(void))SubjectPublicKeyInfo_der2x25519_newctx }, { 2, (void (*)(void))der2key_freectx }, { 10, (void (*)(void))SubjectPublicKeyInfo_der2x25519_does_selection }, { 11, (void (*)(void))der2key_decode }, { 20, (void (*)(void))der2key_export_object }, { 6, (void (*)(void))der2key_settable_ctx_params }, { 5, (void (*)(void))der2key_set_ctx_params }, { 0, ((void *)0) } };

c_global static const struct keytype_desc_st PrivateKeyInfo_x448_desc = {
  "X448", ossl_x448_keymgmt_functions, "PrivateKeyInfo", 1035, (1), ((void *)0), ((void *)0), ((void *)0),
  ecx_d2i_PKCS8, ((void *)0), ((void *)0), ecx_key_adjust, ecx_free_key
};

c_proto static void * PrivateKeyInfo_der2x448_newctx(void * arg0);

c_fn static void * PrivateKeyInfo_der2x448_newctx(void * provctx) {
  return der2key_newctx(provctx, &PrivateKeyInfo_x448_desc);
}

c_fn static int PrivateKeyInfo_der2x448_does_selection(void * provctx, int selection) {
  return der2key_check_selection(selection, &PrivateKeyInfo_x448_desc);
}

c_global const OSSL_DISPATCH ossl_PrivateKeyInfo_der_to_x448_decoder_functions[8] = { { 1, (void (*)(void))PrivateKeyInfo_der2x448_newctx }, { 2, (void (*)(void))der2key_freectx }, { 10, (void (*)(void))PrivateKeyInfo_der2x448_does_selection }, { 11, (void (*)(void))der2key_decode }, { 20, (void (*)(void))der2key_export_object }, { 6, (void (*)(void))der2key_settable_ctx_params }, { 5, (void (*)(void))der2key_set_ctx_params }, { 0, ((void *)0) } };

c_global static const struct keytype_desc_st SubjectPublicKeyInfo_x448_desc = {
  "X448", ossl_x448_keymgmt_functions, "SubjectPublicKeyInfo", 1035, (2), ((void *)0), ((void *)0), ((void *)0),
  ((void *)0), x448_d2i_PUBKEY, ((void *)0), ecx_key_adjust, ecx_free_key
};

c_proto static void * SubjectPublicKeyInfo_der2x448_newctx(void * arg0);

c_fn static void * SubjectPublicKeyInfo_der2x448_newctx(void * provctx) {
  return der2key_newctx(provctx, &SubjectPublicKeyInfo_x448_desc);
}

c_fn static int SubjectPublicKeyInfo_der2x448_does_selection(void * provctx, int selection) {
  return der2key_check_selection(selection, &SubjectPublicKeyInfo_x448_desc);
}

c_global const OSSL_DISPATCH ossl_SubjectPublicKeyInfo_der_to_x448_decoder_functions[8] = { { 1, (void (*)(void))SubjectPublicKeyInfo_der2x448_newctx }, { 2, (void (*)(void))der2key_freectx }, { 10, (void (*)(void))SubjectPublicKeyInfo_der2x448_does_selection }, { 11, (void (*)(void))der2key_decode }, { 20, (void (*)(void))der2key_export_object }, { 6, (void (*)(void))der2key_settable_ctx_params }, { 5, (void (*)(void))der2key_set_ctx_params }, { 0, ((void *)0) } };

c_global static const struct keytype_desc_st PrivateKeyInfo_ed25519_desc = {
  "ED25519", ossl_ed25519_keymgmt_functions, "PrivateKeyInfo", 1087, (1), ((void *)0), ((void *)0), ((void *)0),
  ecx_d2i_PKCS8, ((void *)0), ((void *)0), ecx_key_adjust, ecx_free_key
};

c_proto static void * PrivateKeyInfo_der2ed25519_newctx(void * arg0);

c_fn static void * PrivateKeyInfo_der2ed25519_newctx(void * provctx) {
  return der2key_newctx(provctx, &PrivateKeyInfo_ed25519_desc);
}

c_fn static int PrivateKeyInfo_der2ed25519_does_selection(void * provctx, int selection) {
  return der2key_check_selection(selection, &PrivateKeyInfo_ed25519_desc);
}

c_global const OSSL_DISPATCH ossl_PrivateKeyInfo_der_to_ed25519_decoder_functions[8] = { { 1, (void (*)(void))PrivateKeyInfo_der2ed25519_newctx }, { 2, (void (*)(void))der2key_freectx }, { 10, (void (*)(void))PrivateKeyInfo_der2ed25519_does_selection }, { 11, (void (*)(void))der2key_decode }, { 20, (void (*)(void))der2key_export_object }, { 6, (void (*)(void))der2key_settable_ctx_params }, { 5, (void (*)(void))der2key_set_ctx_params }, { 0, ((void *)0) } };

c_global static const struct keytype_desc_st SubjectPublicKeyInfo_ed25519_desc = {
  "ED25519", ossl_ed25519_keymgmt_functions, "SubjectPublicKeyInfo", 1087, (2), ((void *)0), ((void *)0), ((void *)0),
  ((void *)0), ed25519_d2i_PUBKEY, ((void *)0), ecx_key_adjust, ecx_free_key
};

c_proto static void * SubjectPublicKeyInfo_der2ed25519_newctx(void * arg0);

c_fn static void * SubjectPublicKeyInfo_der2ed25519_newctx(void * provctx) {
  return der2key_newctx(provctx, &SubjectPublicKeyInfo_ed25519_desc);
}

c_fn static int SubjectPublicKeyInfo_der2ed25519_does_selection(void * provctx, int selection) {
  return der2key_check_selection(selection, &SubjectPublicKeyInfo_ed25519_desc);
}

c_global const OSSL_DISPATCH ossl_SubjectPublicKeyInfo_der_to_ed25519_decoder_functions[8] = { { 1, (void (*)(void))SubjectPublicKeyInfo_der2ed25519_newctx }, { 2, (void (*)(void))der2key_freectx }, { 10, (void (*)(void))SubjectPublicKeyInfo_der2ed25519_does_selection }, { 11, (void (*)(void))der2key_decode }, { 20, (void (*)(void))der2key_export_object }, { 6, (void (*)(void))der2key_settable_ctx_params }, { 5, (void (*)(void))der2key_set_ctx_params }, { 0, ((void *)0) } };

c_global static const struct keytype_desc_st PrivateKeyInfo_ed448_desc = {
  "ED448", ossl_ed448_keymgmt_functions, "PrivateKeyInfo", 1088, (1), ((void *)0), ((void *)0), ((void *)0),
  ecx_d2i_PKCS8, ((void *)0), ((void *)0), ecx_key_adjust, ecx_free_key
};

c_proto static void * PrivateKeyInfo_der2ed448_newctx(void * arg0);

c_fn static void * PrivateKeyInfo_der2ed448_newctx(void * provctx) {
  return der2key_newctx(provctx, &PrivateKeyInfo_ed448_desc);
}

c_fn static int PrivateKeyInfo_der2ed448_does_selection(void * provctx, int selection) {
  return der2key_check_selection(selection, &PrivateKeyInfo_ed448_desc);
}

c_global const OSSL_DISPATCH ossl_PrivateKeyInfo_der_to_ed448_decoder_functions[8] = { { 1, (void (*)(void))PrivateKeyInfo_der2ed448_newctx }, { 2, (void (*)(void))der2key_freectx }, { 10, (void (*)(void))PrivateKeyInfo_der2ed448_does_selection }, { 11, (void (*)(void))der2key_decode }, { 20, (void (*)(void))der2key_export_object }, { 6, (void (*)(void))der2key_settable_ctx_params }, { 5, (void (*)(void))der2key_set_ctx_params }, { 0, ((void *)0) } };

c_global static const struct keytype_desc_st SubjectPublicKeyInfo_ed448_desc = {
  "ED448", ossl_ed448_keymgmt_functions, "SubjectPublicKeyInfo", 1088, (2), ((void *)0), ((void *)0), ((void *)0),
  ((void *)0), ed448_d2i_PUBKEY, ((void *)0), ecx_key_adjust, ecx_free_key
};

c_proto static void * SubjectPublicKeyInfo_der2ed448_newctx(void * arg0);

c_fn static void * SubjectPublicKeyInfo_der2ed448_newctx(void * provctx) {
  return der2key_newctx(provctx, &SubjectPublicKeyInfo_ed448_desc);
}

c_fn static int SubjectPublicKeyInfo_der2ed448_does_selection(void * provctx, int selection) {
  return der2key_check_selection(selection, &SubjectPublicKeyInfo_ed448_desc);
}

c_global const OSSL_DISPATCH ossl_SubjectPublicKeyInfo_der_to_ed448_decoder_functions[8] = { { 1, (void (*)(void))SubjectPublicKeyInfo_der2ed448_newctx }, { 2, (void (*)(void))der2key_freectx }, { 10, (void (*)(void))SubjectPublicKeyInfo_der2ed448_does_selection }, { 11, (void (*)(void))der2key_decode }, { 20, (void (*)(void))der2key_export_object }, { 6, (void (*)(void))der2key_settable_ctx_params }, { 5, (void (*)(void))der2key_set_ctx_params }, { 0, ((void *)0) } };

c_global static const struct keytype_desc_st PrivateKeyInfo_sm2_desc = {
  "SM2", ossl_sm2_keymgmt_functions, "PrivateKeyInfo", 1172, (1), ((void *)0), ((void *)0), ((void *)0),
  sm2_d2i_PKCS8, ((void *)0), ec_check, ec_adjust, ec_free_key
};

c_proto static void * PrivateKeyInfo_der2sm2_newctx(void * arg0);

c_fn static void * PrivateKeyInfo_der2sm2_newctx(void * provctx) {
  return der2key_newctx(provctx, &PrivateKeyInfo_sm2_desc);
}

c_fn static int PrivateKeyInfo_der2sm2_does_selection(void * provctx, int selection) {
  return der2key_check_selection(selection, &PrivateKeyInfo_sm2_desc);
}

c_global const OSSL_DISPATCH ossl_PrivateKeyInfo_der_to_sm2_decoder_functions[8] = { { 1, (void (*)(void))PrivateKeyInfo_der2sm2_newctx }, { 2, (void (*)(void))der2key_freectx }, { 10, (void (*)(void))PrivateKeyInfo_der2sm2_does_selection }, { 11, (void (*)(void))der2key_decode }, { 20, (void (*)(void))der2key_export_object }, { 6, (void (*)(void))der2key_settable_ctx_params }, { 5, (void (*)(void))der2key_set_ctx_params }, { 0, ((void *)0) } };

c_global static const struct keytype_desc_st SubjectPublicKeyInfo_sm2_desc = {
  "SM2", ossl_sm2_keymgmt_functions, "SubjectPublicKeyInfo", 1172, (2), ((void *)0), ((void *)0), ((void *)0),
  ((void *)0), ec_d2i_PUBKEY, ec_check, ec_adjust, ec_free_key
};

c_proto static void * SubjectPublicKeyInfo_der2sm2_newctx(void * arg0);

c_fn static void * SubjectPublicKeyInfo_der2sm2_newctx(void * provctx) {
  return der2key_newctx(provctx, &SubjectPublicKeyInfo_sm2_desc);
}

c_fn static int SubjectPublicKeyInfo_der2sm2_does_selection(void * provctx, int selection) {
  return der2key_check_selection(selection, &SubjectPublicKeyInfo_sm2_desc);
}

c_global const OSSL_DISPATCH ossl_SubjectPublicKeyInfo_der_to_sm2_decoder_functions[8] = { { 1, (void (*)(void))SubjectPublicKeyInfo_der2sm2_newctx }, { 2, (void (*)(void))der2key_freectx }, { 10, (void (*)(void))SubjectPublicKeyInfo_der2sm2_does_selection }, { 11, (void (*)(void))der2key_decode }, { 20, (void (*)(void))der2key_export_object }, { 6, (void (*)(void))der2key_settable_ctx_params }, { 5, (void (*)(void))der2key_set_ctx_params }, { 0, ((void *)0) } };

c_global static const struct keytype_desc_st type_specific_no_pub_sm2_desc = {
  "SM2", ossl_sm2_keymgmt_functions, "type-specific", 1172, (1 | (4 | 128)), (d2i_of_void *)d2i_ECPrivateKey, ((void *)0), (d2i_of_void *)d2i_ECParameters,
  ((void *)0), ((void *)0), ec_check, ec_adjust, ec_free_key
};

c_proto static void * type_specific_no_pub_der2sm2_newctx(void * arg0);

c_fn static void * type_specific_no_pub_der2sm2_newctx(void * provctx) {
  return der2key_newctx(provctx, &type_specific_no_pub_sm2_desc);
}

c_fn static int type_specific_no_pub_der2sm2_does_selection(void * provctx, int selection) {
  return der2key_check_selection(selection, &type_specific_no_pub_sm2_desc);
}

c_global const OSSL_DISPATCH ossl_type_specific_no_pub_der_to_sm2_decoder_functions[8] = { { 1, (void (*)(void))type_specific_no_pub_der2sm2_newctx }, { 2, (void (*)(void))der2key_freectx }, { 10, (void (*)(void))type_specific_no_pub_der2sm2_does_selection }, { 11, (void (*)(void))der2key_decode }, { 20, (void (*)(void))der2key_export_object }, { 6, (void (*)(void))der2key_settable_ctx_params }, { 5, (void (*)(void))der2key_set_ctx_params }, { 0, ((void *)0) } };

c_global static const struct keytype_desc_st PrivateKeyInfo_ml_kem_512_desc = {
  "ML-KEM-512", ossl_ml_kem_512_keymgmt_functions, "PrivateKeyInfo", 1454, (1), ((void *)0), ((void *)0), ((void *)0),
  ml_kem_d2i_PKCS8, ((void *)0), ((void *)0), ((void *)0), ml_kem_free_key
};

c_proto static void * PrivateKeyInfo_der2ml_kem_512_newctx(void * arg0);

c_fn static void * PrivateKeyInfo_der2ml_kem_512_newctx(void * provctx) {
  return der2key_newctx(provctx, &PrivateKeyInfo_ml_kem_512_desc);
}

c_fn static int PrivateKeyInfo_der2ml_kem_512_does_selection(void * provctx, int selection) {
  return der2key_check_selection(selection, &PrivateKeyInfo_ml_kem_512_desc);
}

c_global const OSSL_DISPATCH ossl_PrivateKeyInfo_der_to_ml_kem_512_decoder_functions[8] = { { 1, (void (*)(void))PrivateKeyInfo_der2ml_kem_512_newctx }, { 2, (void (*)(void))der2key_freectx }, { 10, (void (*)(void))PrivateKeyInfo_der2ml_kem_512_does_selection }, { 11, (void (*)(void))der2key_decode }, { 20, (void (*)(void))der2key_export_object }, { 6, (void (*)(void))der2key_settable_ctx_params }, { 5, (void (*)(void))der2key_set_ctx_params }, { 0, ((void *)0) } };

c_global static const struct keytype_desc_st SubjectPublicKeyInfo_ml_kem_512_desc = {
  "ML-KEM-512", ossl_ml_kem_512_keymgmt_functions, "SubjectPublicKeyInfo", 1454, (2), ((void *)0), ((void *)0), ((void *)0),
  ((void *)0), ml_kem_d2i_PUBKEY, ((void *)0), ((void *)0), ml_kem_free_key
};

c_proto static void * SubjectPublicKeyInfo_der2ml_kem_512_newctx(void * arg0);

c_fn static void * SubjectPublicKeyInfo_der2ml_kem_512_newctx(void * provctx) {
  return der2key_newctx(provctx, &SubjectPublicKeyInfo_ml_kem_512_desc);
}

c_fn static int SubjectPublicKeyInfo_der2ml_kem_512_does_selection(void * provctx, int selection) {
  return der2key_check_selection(selection, &SubjectPublicKeyInfo_ml_kem_512_desc);
}

c_global const OSSL_DISPATCH ossl_SubjectPublicKeyInfo_der_to_ml_kem_512_decoder_functions[8] = { { 1, (void (*)(void))SubjectPublicKeyInfo_der2ml_kem_512_newctx }, { 2, (void (*)(void))der2key_freectx }, { 10, (void (*)(void))SubjectPublicKeyInfo_der2ml_kem_512_does_selection }, { 11, (void (*)(void))der2key_decode }, { 20, (void (*)(void))der2key_export_object }, { 6, (void (*)(void))der2key_settable_ctx_params }, { 5, (void (*)(void))der2key_set_ctx_params }, { 0, ((void *)0) } };

c_global static const struct keytype_desc_st PrivateKeyInfo_ml_kem_768_desc = {
  "ML-KEM-768", ossl_ml_kem_768_keymgmt_functions, "PrivateKeyInfo", 1455, (1), ((void *)0), ((void *)0), ((void *)0),
  ml_kem_d2i_PKCS8, ((void *)0), ((void *)0), ((void *)0), ml_kem_free_key
};

c_proto static void * PrivateKeyInfo_der2ml_kem_768_newctx(void * arg0);

c_fn static void * PrivateKeyInfo_der2ml_kem_768_newctx(void * provctx) {
  return der2key_newctx(provctx, &PrivateKeyInfo_ml_kem_768_desc);
}

c_fn static int PrivateKeyInfo_der2ml_kem_768_does_selection(void * provctx, int selection) {
  return der2key_check_selection(selection, &PrivateKeyInfo_ml_kem_768_desc);
}

c_global const OSSL_DISPATCH ossl_PrivateKeyInfo_der_to_ml_kem_768_decoder_functions[8] = { { 1, (void (*)(void))PrivateKeyInfo_der2ml_kem_768_newctx }, { 2, (void (*)(void))der2key_freectx }, { 10, (void (*)(void))PrivateKeyInfo_der2ml_kem_768_does_selection }, { 11, (void (*)(void))der2key_decode }, { 20, (void (*)(void))der2key_export_object }, { 6, (void (*)(void))der2key_settable_ctx_params }, { 5, (void (*)(void))der2key_set_ctx_params }, { 0, ((void *)0) } };

c_global static const struct keytype_desc_st SubjectPublicKeyInfo_ml_kem_768_desc = {
  "ML-KEM-768", ossl_ml_kem_768_keymgmt_functions, "SubjectPublicKeyInfo", 1455, (2), ((void *)0), ((void *)0), ((void *)0),
  ((void *)0), ml_kem_d2i_PUBKEY, ((void *)0), ((void *)0), ml_kem_free_key
};

c_proto static void * SubjectPublicKeyInfo_der2ml_kem_768_newctx(void * arg0);

c_fn static void * SubjectPublicKeyInfo_der2ml_kem_768_newctx(void * provctx) {
  return der2key_newctx(provctx, &SubjectPublicKeyInfo_ml_kem_768_desc);
}

c_fn static int SubjectPublicKeyInfo_der2ml_kem_768_does_selection(void * provctx, int selection) {
  return der2key_check_selection(selection, &SubjectPublicKeyInfo_ml_kem_768_desc);
}

c_global const OSSL_DISPATCH ossl_SubjectPublicKeyInfo_der_to_ml_kem_768_decoder_functions[8] = { { 1, (void (*)(void))SubjectPublicKeyInfo_der2ml_kem_768_newctx }, { 2, (void (*)(void))der2key_freectx }, { 10, (void (*)(void))SubjectPublicKeyInfo_der2ml_kem_768_does_selection }, { 11, (void (*)(void))der2key_decode }, { 20, (void (*)(void))der2key_export_object }, { 6, (void (*)(void))der2key_settable_ctx_params }, { 5, (void (*)(void))der2key_set_ctx_params }, { 0, ((void *)0) } };

c_global static const struct keytype_desc_st PrivateKeyInfo_ml_kem_1024_desc = {
  "ML-KEM-1024", ossl_ml_kem_1024_keymgmt_functions, "PrivateKeyInfo", 1456, (1), ((void *)0), ((void *)0), ((void *)0),
  ml_kem_d2i_PKCS8, ((void *)0), ((void *)0), ((void *)0), ml_kem_free_key
};

c_proto static void * PrivateKeyInfo_der2ml_kem_1024_newctx(void * arg0);

c_fn static void * PrivateKeyInfo_der2ml_kem_1024_newctx(void * provctx) {
  return der2key_newctx(provctx, &PrivateKeyInfo_ml_kem_1024_desc);
}

c_fn static int PrivateKeyInfo_der2ml_kem_1024_does_selection(void * provctx, int selection) {
  return der2key_check_selection(selection, &PrivateKeyInfo_ml_kem_1024_desc);
}

c_global const OSSL_DISPATCH ossl_PrivateKeyInfo_der_to_ml_kem_1024_decoder_functions[8] = { { 1, (void (*)(void))PrivateKeyInfo_der2ml_kem_1024_newctx }, { 2, (void (*)(void))der2key_freectx }, { 10, (void (*)(void))PrivateKeyInfo_der2ml_kem_1024_does_selection }, { 11, (void (*)(void))der2key_decode }, { 20, (void (*)(void))der2key_export_object }, { 6, (void (*)(void))der2key_settable_ctx_params }, { 5, (void (*)(void))der2key_set_ctx_params }, { 0, ((void *)0) } };

c_global static const struct keytype_desc_st SubjectPublicKeyInfo_ml_kem_1024_desc = {
  "ML-KEM-1024", ossl_ml_kem_1024_keymgmt_functions, "SubjectPublicKeyInfo", 1456, (2), ((void *)0), ((void *)0), ((void *)0),
  ((void *)0), ml_kem_d2i_PUBKEY, ((void *)0), ((void *)0), ml_kem_free_key
};

c_proto static void * SubjectPublicKeyInfo_der2ml_kem_1024_newctx(void * arg0);

c_fn static void * SubjectPublicKeyInfo_der2ml_kem_1024_newctx(void * provctx) {
  return der2key_newctx(provctx, &SubjectPublicKeyInfo_ml_kem_1024_desc);
}

c_fn static int SubjectPublicKeyInfo_der2ml_kem_1024_does_selection(void * provctx, int selection) {
  return der2key_check_selection(selection, &SubjectPublicKeyInfo_ml_kem_1024_desc);
}

c_global const OSSL_DISPATCH ossl_SubjectPublicKeyInfo_der_to_ml_kem_1024_decoder_functions[8] = { { 1, (void (*)(void))SubjectPublicKeyInfo_der2ml_kem_1024_newctx }, { 2, (void (*)(void))der2key_freectx }, { 10, (void (*)(void))SubjectPublicKeyInfo_der2ml_kem_1024_does_selection }, { 11, (void (*)(void))der2key_decode }, { 20, (void (*)(void))der2key_export_object }, { 6, (void (*)(void))der2key_settable_ctx_params }, { 5, (void (*)(void))der2key_set_ctx_params }, { 0, ((void *)0) } };

c_global static const struct keytype_desc_st PrivateKeyInfo_slh_dsa_sha2_128s_desc = {
  "SLH-DSA-SHA2-128s", ossl_slh_dsa_sha2_128s_keymgmt_functions, "PrivateKeyInfo", 1460, (1), ((void *)0), ((void *)0), ((void *)0),
  slh_dsa_d2i_PKCS8, ((void *)0), ((void *)0), ((void *)0), slh_dsa_free_key
};

c_proto static void * PrivateKeyInfo_der2slh_dsa_sha2_128s_newctx(void * arg0);

c_fn static void * PrivateKeyInfo_der2slh_dsa_sha2_128s_newctx(void * provctx) {
  return der2key_newctx(provctx, &PrivateKeyInfo_slh_dsa_sha2_128s_desc);
}

c_fn static int PrivateKeyInfo_der2slh_dsa_sha2_128s_does_selection(void * provctx, int selection) {
  return der2key_check_selection(selection, &PrivateKeyInfo_slh_dsa_sha2_128s_desc);
}

c_global const OSSL_DISPATCH ossl_PrivateKeyInfo_der_to_slh_dsa_sha2_128s_decoder_functions[8] = { { 1, (void (*)(void))PrivateKeyInfo_der2slh_dsa_sha2_128s_newctx }, { 2, (void (*)(void))der2key_freectx }, { 10, (void (*)(void))PrivateKeyInfo_der2slh_dsa_sha2_128s_does_selection }, { 11, (void (*)(void))der2key_decode }, { 20, (void (*)(void))der2key_export_object }, { 6, (void (*)(void))der2key_settable_ctx_params }, { 5, (void (*)(void))der2key_set_ctx_params }, { 0, ((void *)0) } };

c_global static const struct keytype_desc_st PrivateKeyInfo_slh_dsa_sha2_128f_desc = {
  "SLH-DSA-SHA2-128f", ossl_slh_dsa_sha2_128f_keymgmt_functions, "PrivateKeyInfo", 1461, (1), ((void *)0), ((void *)0), ((void *)0),
  slh_dsa_d2i_PKCS8, ((void *)0), ((void *)0), ((void *)0), slh_dsa_free_key
};

c_proto static void * PrivateKeyInfo_der2slh_dsa_sha2_128f_newctx(void * arg0);

c_fn static void * PrivateKeyInfo_der2slh_dsa_sha2_128f_newctx(void * provctx) {
  return der2key_newctx(provctx, &PrivateKeyInfo_slh_dsa_sha2_128f_desc);
}

c_fn static int PrivateKeyInfo_der2slh_dsa_sha2_128f_does_selection(void * provctx, int selection) {
  return der2key_check_selection(selection, &PrivateKeyInfo_slh_dsa_sha2_128f_desc);
}

c_global const OSSL_DISPATCH ossl_PrivateKeyInfo_der_to_slh_dsa_sha2_128f_decoder_functions[8] = { { 1, (void (*)(void))PrivateKeyInfo_der2slh_dsa_sha2_128f_newctx }, { 2, (void (*)(void))der2key_freectx }, { 10, (void (*)(void))PrivateKeyInfo_der2slh_dsa_sha2_128f_does_selection }, { 11, (void (*)(void))der2key_decode }, { 20, (void (*)(void))der2key_export_object }, { 6, (void (*)(void))der2key_settable_ctx_params }, { 5, (void (*)(void))der2key_set_ctx_params }, { 0, ((void *)0) } };

c_global static const struct keytype_desc_st PrivateKeyInfo_slh_dsa_sha2_192s_desc = {
  "SLH-DSA-SHA2-192s", ossl_slh_dsa_sha2_192s_keymgmt_functions, "PrivateKeyInfo", 1462, (1), ((void *)0), ((void *)0), ((void *)0),
  slh_dsa_d2i_PKCS8, ((void *)0), ((void *)0), ((void *)0), slh_dsa_free_key
};

c_proto static void * PrivateKeyInfo_der2slh_dsa_sha2_192s_newctx(void * arg0);

c_fn static void * PrivateKeyInfo_der2slh_dsa_sha2_192s_newctx(void * provctx) {
  return der2key_newctx(provctx, &PrivateKeyInfo_slh_dsa_sha2_192s_desc);
}

c_fn static int PrivateKeyInfo_der2slh_dsa_sha2_192s_does_selection(void * provctx, int selection) {
  return der2key_check_selection(selection, &PrivateKeyInfo_slh_dsa_sha2_192s_desc);
}

c_global const OSSL_DISPATCH ossl_PrivateKeyInfo_der_to_slh_dsa_sha2_192s_decoder_functions[8] = { { 1, (void (*)(void))PrivateKeyInfo_der2slh_dsa_sha2_192s_newctx }, { 2, (void (*)(void))der2key_freectx }, { 10, (void (*)(void))PrivateKeyInfo_der2slh_dsa_sha2_192s_does_selection }, { 11, (void (*)(void))der2key_decode }, { 20, (void (*)(void))der2key_export_object }, { 6, (void (*)(void))der2key_settable_ctx_params }, { 5, (void (*)(void))der2key_set_ctx_params }, { 0, ((void *)0) } };

c_global static const struct keytype_desc_st PrivateKeyInfo_slh_dsa_sha2_192f_desc = {
  "SLH-DSA-SHA2-192f", ossl_slh_dsa_sha2_192f_keymgmt_functions, "PrivateKeyInfo", 1463, (1), ((void *)0), ((void *)0), ((void *)0),
  slh_dsa_d2i_PKCS8, ((void *)0), ((void *)0), ((void *)0), slh_dsa_free_key
};

c_proto static void * PrivateKeyInfo_der2slh_dsa_sha2_192f_newctx(void * arg0);

c_fn static void * PrivateKeyInfo_der2slh_dsa_sha2_192f_newctx(void * provctx) {
  return der2key_newctx(provctx, &PrivateKeyInfo_slh_dsa_sha2_192f_desc);
}

c_fn static int PrivateKeyInfo_der2slh_dsa_sha2_192f_does_selection(void * provctx, int selection) {
  return der2key_check_selection(selection, &PrivateKeyInfo_slh_dsa_sha2_192f_desc);
}

c_global const OSSL_DISPATCH ossl_PrivateKeyInfo_der_to_slh_dsa_sha2_192f_decoder_functions[8] = { { 1, (void (*)(void))PrivateKeyInfo_der2slh_dsa_sha2_192f_newctx }, { 2, (void (*)(void))der2key_freectx }, { 10, (void (*)(void))PrivateKeyInfo_der2slh_dsa_sha2_192f_does_selection }, { 11, (void (*)(void))der2key_decode }, { 20, (void (*)(void))der2key_export_object }, { 6, (void (*)(void))der2key_settable_ctx_params }, { 5, (void (*)(void))der2key_set_ctx_params }, { 0, ((void *)0) } };

c_global static const struct keytype_desc_st PrivateKeyInfo_slh_dsa_sha2_256s_desc = {
  "SLH-DSA-SHA2-256s", ossl_slh_dsa_sha2_256s_keymgmt_functions, "PrivateKeyInfo", 1464, (1), ((void *)0), ((void *)0), ((void *)0),
  slh_dsa_d2i_PKCS8, ((void *)0), ((void *)0), ((void *)0), slh_dsa_free_key
};

c_proto static void * PrivateKeyInfo_der2slh_dsa_sha2_256s_newctx(void * arg0);

c_fn static void * PrivateKeyInfo_der2slh_dsa_sha2_256s_newctx(void * provctx) {
  return der2key_newctx(provctx, &PrivateKeyInfo_slh_dsa_sha2_256s_desc);
}

c_fn static int PrivateKeyInfo_der2slh_dsa_sha2_256s_does_selection(void * provctx, int selection) {
  return der2key_check_selection(selection, &PrivateKeyInfo_slh_dsa_sha2_256s_desc);
}

c_global const OSSL_DISPATCH ossl_PrivateKeyInfo_der_to_slh_dsa_sha2_256s_decoder_functions[8] = { { 1, (void (*)(void))PrivateKeyInfo_der2slh_dsa_sha2_256s_newctx }, { 2, (void (*)(void))der2key_freectx }, { 10, (void (*)(void))PrivateKeyInfo_der2slh_dsa_sha2_256s_does_selection }, { 11, (void (*)(void))der2key_decode }, { 20, (void (*)(void))der2key_export_object }, { 6, (void (*)(void))der2key_settable_ctx_params }, { 5, (void (*)(void))der2key_set_ctx_params }, { 0, ((void *)0) } };

c_global static const struct keytype_desc_st PrivateKeyInfo_slh_dsa_sha2_256f_desc = {
  "SLH-DSA-SHA2-256f", ossl_slh_dsa_sha2_256f_keymgmt_functions, "PrivateKeyInfo", 1465, (1), ((void *)0), ((void *)0), ((void *)0),
  slh_dsa_d2i_PKCS8, ((void *)0), ((void *)0), ((void *)0), slh_dsa_free_key
};

c_proto static void * PrivateKeyInfo_der2slh_dsa_sha2_256f_newctx(void * arg0);

c_fn static void * PrivateKeyInfo_der2slh_dsa_sha2_256f_newctx(void * provctx) {
  return der2key_newctx(provctx, &PrivateKeyInfo_slh_dsa_sha2_256f_desc);
}

c_fn static int PrivateKeyInfo_der2slh_dsa_sha2_256f_does_selection(void * provctx, int selection) {
  return der2key_check_selection(selection, &PrivateKeyInfo_slh_dsa_sha2_256f_desc);
}

c_global const OSSL_DISPATCH ossl_PrivateKeyInfo_der_to_slh_dsa_sha2_256f_decoder_functions[8] = { { 1, (void (*)(void))PrivateKeyInfo_der2slh_dsa_sha2_256f_newctx }, { 2, (void (*)(void))der2key_freectx }, { 10, (void (*)(void))PrivateKeyInfo_der2slh_dsa_sha2_256f_does_selection }, { 11, (void (*)(void))der2key_decode }, { 20, (void (*)(void))der2key_export_object }, { 6, (void (*)(void))der2key_settable_ctx_params }, { 5, (void (*)(void))der2key_set_ctx_params }, { 0, ((void *)0) } };

c_global static const struct keytype_desc_st PrivateKeyInfo_slh_dsa_shake_128s_desc = {
  "SLH-DSA-SHAKE-128s", ossl_slh_dsa_shake_128s_keymgmt_functions, "PrivateKeyInfo", 1466, (1), ((void *)0), ((void *)0), ((void *)0),
  slh_dsa_d2i_PKCS8, ((void *)0), ((void *)0), ((void *)0), slh_dsa_free_key
};

c_proto static void * PrivateKeyInfo_der2slh_dsa_shake_128s_newctx(void * arg0);

c_fn static void * PrivateKeyInfo_der2slh_dsa_shake_128s_newctx(void * provctx) {
  return der2key_newctx(provctx, &PrivateKeyInfo_slh_dsa_shake_128s_desc);
}

c_fn static int PrivateKeyInfo_der2slh_dsa_shake_128s_does_selection(void * provctx, int selection) {
  return der2key_check_selection(selection, &PrivateKeyInfo_slh_dsa_shake_128s_desc);
}

c_global const OSSL_DISPATCH ossl_PrivateKeyInfo_der_to_slh_dsa_shake_128s_decoder_functions[8] = { { 1, (void (*)(void))PrivateKeyInfo_der2slh_dsa_shake_128s_newctx }, { 2, (void (*)(void))der2key_freectx }, { 10, (void (*)(void))PrivateKeyInfo_der2slh_dsa_shake_128s_does_selection }, { 11, (void (*)(void))der2key_decode }, { 20, (void (*)(void))der2key_export_object }, { 6, (void (*)(void))der2key_settable_ctx_params }, { 5, (void (*)(void))der2key_set_ctx_params }, { 0, ((void *)0) } };

c_global static const struct keytype_desc_st PrivateKeyInfo_slh_dsa_shake_128f_desc = {
  "SLH-DSA-SHAKE-128f", ossl_slh_dsa_shake_128f_keymgmt_functions, "PrivateKeyInfo", 1467, (1), ((void *)0), ((void *)0), ((void *)0),
  slh_dsa_d2i_PKCS8, ((void *)0), ((void *)0), ((void *)0), slh_dsa_free_key
};

c_proto static void * PrivateKeyInfo_der2slh_dsa_shake_128f_newctx(void * arg0);

c_fn static void * PrivateKeyInfo_der2slh_dsa_shake_128f_newctx(void * provctx) {
  return der2key_newctx(provctx, &PrivateKeyInfo_slh_dsa_shake_128f_desc);
}

c_fn static int PrivateKeyInfo_der2slh_dsa_shake_128f_does_selection(void * provctx, int selection) {
  return der2key_check_selection(selection, &PrivateKeyInfo_slh_dsa_shake_128f_desc);
}

c_global const OSSL_DISPATCH ossl_PrivateKeyInfo_der_to_slh_dsa_shake_128f_decoder_functions[8] = { { 1, (void (*)(void))PrivateKeyInfo_der2slh_dsa_shake_128f_newctx }, { 2, (void (*)(void))der2key_freectx }, { 10, (void (*)(void))PrivateKeyInfo_der2slh_dsa_shake_128f_does_selection }, { 11, (void (*)(void))der2key_decode }, { 20, (void (*)(void))der2key_export_object }, { 6, (void (*)(void))der2key_settable_ctx_params }, { 5, (void (*)(void))der2key_set_ctx_params }, { 0, ((void *)0) } };

c_global static const struct keytype_desc_st PrivateKeyInfo_slh_dsa_shake_192s_desc = {
  "SLH-DSA-SHAKE-192s", ossl_slh_dsa_shake_192s_keymgmt_functions, "PrivateKeyInfo", 1468, (1), ((void *)0), ((void *)0), ((void *)0),
  slh_dsa_d2i_PKCS8, ((void *)0), ((void *)0), ((void *)0), slh_dsa_free_key
};

c_proto static void * PrivateKeyInfo_der2slh_dsa_shake_192s_newctx(void * arg0);

c_fn static void * PrivateKeyInfo_der2slh_dsa_shake_192s_newctx(void * provctx) {
  return der2key_newctx(provctx, &PrivateKeyInfo_slh_dsa_shake_192s_desc);
}

c_fn static int PrivateKeyInfo_der2slh_dsa_shake_192s_does_selection(void * provctx, int selection) {
  return der2key_check_selection(selection, &PrivateKeyInfo_slh_dsa_shake_192s_desc);
}

c_global const OSSL_DISPATCH ossl_PrivateKeyInfo_der_to_slh_dsa_shake_192s_decoder_functions[8] = { { 1, (void (*)(void))PrivateKeyInfo_der2slh_dsa_shake_192s_newctx }, { 2, (void (*)(void))der2key_freectx }, { 10, (void (*)(void))PrivateKeyInfo_der2slh_dsa_shake_192s_does_selection }, { 11, (void (*)(void))der2key_decode }, { 20, (void (*)(void))der2key_export_object }, { 6, (void (*)(void))der2key_settable_ctx_params }, { 5, (void (*)(void))der2key_set_ctx_params }, { 0, ((void *)0) } };

c_global static const struct keytype_desc_st PrivateKeyInfo_slh_dsa_shake_192f_desc = {
  "SLH-DSA-SHAKE-192f", ossl_slh_dsa_shake_192f_keymgmt_functions, "PrivateKeyInfo", 1469, (1), ((void *)0), ((void *)0), ((void *)0),
  slh_dsa_d2i_PKCS8, ((void *)0), ((void *)0), ((void *)0), slh_dsa_free_key
};

c_proto static void * PrivateKeyInfo_der2slh_dsa_shake_192f_newctx(void * arg0);

c_fn static void * PrivateKeyInfo_der2slh_dsa_shake_192f_newctx(void * provctx) {
  return der2key_newctx(provctx, &PrivateKeyInfo_slh_dsa_shake_192f_desc);
}

c_fn static int PrivateKeyInfo_der2slh_dsa_shake_192f_does_selection(void * provctx, int selection) {
  return der2key_check_selection(selection, &PrivateKeyInfo_slh_dsa_shake_192f_desc);
}

c_global const OSSL_DISPATCH ossl_PrivateKeyInfo_der_to_slh_dsa_shake_192f_decoder_functions[8] = { { 1, (void (*)(void))PrivateKeyInfo_der2slh_dsa_shake_192f_newctx }, { 2, (void (*)(void))der2key_freectx }, { 10, (void (*)(void))PrivateKeyInfo_der2slh_dsa_shake_192f_does_selection }, { 11, (void (*)(void))der2key_decode }, { 20, (void (*)(void))der2key_export_object }, { 6, (void (*)(void))der2key_settable_ctx_params }, { 5, (void (*)(void))der2key_set_ctx_params }, { 0, ((void *)0) } };

c_global static const struct keytype_desc_st PrivateKeyInfo_slh_dsa_shake_256s_desc = {
  "SLH-DSA-SHAKE-256s", ossl_slh_dsa_shake_256s_keymgmt_functions, "PrivateKeyInfo", 1470, (1), ((void *)0), ((void *)0), ((void *)0),
  slh_dsa_d2i_PKCS8, ((void *)0), ((void *)0), ((void *)0), slh_dsa_free_key
};

c_proto static void * PrivateKeyInfo_der2slh_dsa_shake_256s_newctx(void * arg0);

c_fn static void * PrivateKeyInfo_der2slh_dsa_shake_256s_newctx(void * provctx) {
  return der2key_newctx(provctx, &PrivateKeyInfo_slh_dsa_shake_256s_desc);
}

c_fn static int PrivateKeyInfo_der2slh_dsa_shake_256s_does_selection(void * provctx, int selection) {
  return der2key_check_selection(selection, &PrivateKeyInfo_slh_dsa_shake_256s_desc);
}

c_global const OSSL_DISPATCH ossl_PrivateKeyInfo_der_to_slh_dsa_shake_256s_decoder_functions[8] = { { 1, (void (*)(void))PrivateKeyInfo_der2slh_dsa_shake_256s_newctx }, { 2, (void (*)(void))der2key_freectx }, { 10, (void (*)(void))PrivateKeyInfo_der2slh_dsa_shake_256s_does_selection }, { 11, (void (*)(void))der2key_decode }, { 20, (void (*)(void))der2key_export_object }, { 6, (void (*)(void))der2key_settable_ctx_params }, { 5, (void (*)(void))der2key_set_ctx_params }, { 0, ((void *)0) } };

c_global static const struct keytype_desc_st PrivateKeyInfo_slh_dsa_shake_256f_desc = {
  "SLH-DSA-SHAKE-256f", ossl_slh_dsa_shake_256f_keymgmt_functions, "PrivateKeyInfo", 1471, (1), ((void *)0), ((void *)0), ((void *)0),
  slh_dsa_d2i_PKCS8, ((void *)0), ((void *)0), ((void *)0), slh_dsa_free_key
};

c_proto static void * PrivateKeyInfo_der2slh_dsa_shake_256f_newctx(void * arg0);

c_fn static void * PrivateKeyInfo_der2slh_dsa_shake_256f_newctx(void * provctx) {
  return der2key_newctx(provctx, &PrivateKeyInfo_slh_dsa_shake_256f_desc);
}

c_fn static int PrivateKeyInfo_der2slh_dsa_shake_256f_does_selection(void * provctx, int selection) {
  return der2key_check_selection(selection, &PrivateKeyInfo_slh_dsa_shake_256f_desc);
}

c_global const OSSL_DISPATCH ossl_PrivateKeyInfo_der_to_slh_dsa_shake_256f_decoder_functions[8] = { { 1, (void (*)(void))PrivateKeyInfo_der2slh_dsa_shake_256f_newctx }, { 2, (void (*)(void))der2key_freectx }, { 10, (void (*)(void))PrivateKeyInfo_der2slh_dsa_shake_256f_does_selection }, { 11, (void (*)(void))der2key_decode }, { 20, (void (*)(void))der2key_export_object }, { 6, (void (*)(void))der2key_settable_ctx_params }, { 5, (void (*)(void))der2key_set_ctx_params }, { 0, ((void *)0) } };

c_global static const struct keytype_desc_st SubjectPublicKeyInfo_slh_dsa_sha2_128s_desc = {
  "SLH-DSA-SHA2-128s", ossl_slh_dsa_sha2_128s_keymgmt_functions, "SubjectPublicKeyInfo", 1460, (2), ((void *)0), ((void *)0), ((void *)0),
  ((void *)0), slh_dsa_d2i_PUBKEY, ((void *)0), ((void *)0), slh_dsa_free_key
};

c_proto static void * SubjectPublicKeyInfo_der2slh_dsa_sha2_128s_newctx(void * arg0);

c_fn static void * SubjectPublicKeyInfo_der2slh_dsa_sha2_128s_newctx(void * provctx) {
  return der2key_newctx(provctx, &SubjectPublicKeyInfo_slh_dsa_sha2_128s_desc);
}

c_fn static int SubjectPublicKeyInfo_der2slh_dsa_sha2_128s_does_selection(void * provctx, int selection) {
  return der2key_check_selection(selection, &SubjectPublicKeyInfo_slh_dsa_sha2_128s_desc);
}

c_global const OSSL_DISPATCH ossl_SubjectPublicKeyInfo_der_to_slh_dsa_sha2_128s_decoder_functions[8] = { { 1, (void (*)(void))SubjectPublicKeyInfo_der2slh_dsa_sha2_128s_newctx }, { 2, (void (*)(void))der2key_freectx }, { 10, (void (*)(void))SubjectPublicKeyInfo_der2slh_dsa_sha2_128s_does_selection }, { 11, (void (*)(void))der2key_decode }, { 20, (void (*)(void))der2key_export_object }, { 6, (void (*)(void))der2key_settable_ctx_params }, { 5, (void (*)(void))der2key_set_ctx_params }, { 0, ((void *)0) } };

c_global static const struct keytype_desc_st SubjectPublicKeyInfo_slh_dsa_sha2_128f_desc = {
  "SLH-DSA-SHA2-128f", ossl_slh_dsa_sha2_128f_keymgmt_functions, "SubjectPublicKeyInfo", 1461, (2), ((void *)0), ((void *)0), ((void *)0),
  ((void *)0), slh_dsa_d2i_PUBKEY, ((void *)0), ((void *)0), slh_dsa_free_key
};

c_proto static void * SubjectPublicKeyInfo_der2slh_dsa_sha2_128f_newctx(void * arg0);

c_fn static void * SubjectPublicKeyInfo_der2slh_dsa_sha2_128f_newctx(void * provctx) {
  return der2key_newctx(provctx, &SubjectPublicKeyInfo_slh_dsa_sha2_128f_desc);
}

c_fn static int SubjectPublicKeyInfo_der2slh_dsa_sha2_128f_does_selection(void * provctx, int selection) {
  return der2key_check_selection(selection, &SubjectPublicKeyInfo_slh_dsa_sha2_128f_desc);
}

c_global const OSSL_DISPATCH ossl_SubjectPublicKeyInfo_der_to_slh_dsa_sha2_128f_decoder_functions[8] = { { 1, (void (*)(void))SubjectPublicKeyInfo_der2slh_dsa_sha2_128f_newctx }, { 2, (void (*)(void))der2key_freectx }, { 10, (void (*)(void))SubjectPublicKeyInfo_der2slh_dsa_sha2_128f_does_selection }, { 11, (void (*)(void))der2key_decode }, { 20, (void (*)(void))der2key_export_object }, { 6, (void (*)(void))der2key_settable_ctx_params }, { 5, (void (*)(void))der2key_set_ctx_params }, { 0, ((void *)0) } };

c_global static const struct keytype_desc_st SubjectPublicKeyInfo_slh_dsa_sha2_192s_desc = {
  "SLH-DSA-SHA2-192s", ossl_slh_dsa_sha2_192s_keymgmt_functions, "SubjectPublicKeyInfo", 1462, (2), ((void *)0), ((void *)0), ((void *)0),
  ((void *)0), slh_dsa_d2i_PUBKEY, ((void *)0), ((void *)0), slh_dsa_free_key
};

c_proto static void * SubjectPublicKeyInfo_der2slh_dsa_sha2_192s_newctx(void * arg0);

c_fn static void * SubjectPublicKeyInfo_der2slh_dsa_sha2_192s_newctx(void * provctx) {
  return der2key_newctx(provctx, &SubjectPublicKeyInfo_slh_dsa_sha2_192s_desc);
}

c_fn static int SubjectPublicKeyInfo_der2slh_dsa_sha2_192s_does_selection(void * provctx, int selection) {
  return der2key_check_selection(selection, &SubjectPublicKeyInfo_slh_dsa_sha2_192s_desc);
}

c_global const OSSL_DISPATCH ossl_SubjectPublicKeyInfo_der_to_slh_dsa_sha2_192s_decoder_functions[8] = { { 1, (void (*)(void))SubjectPublicKeyInfo_der2slh_dsa_sha2_192s_newctx }, { 2, (void (*)(void))der2key_freectx }, { 10, (void (*)(void))SubjectPublicKeyInfo_der2slh_dsa_sha2_192s_does_selection }, { 11, (void (*)(void))der2key_decode }, { 20, (void (*)(void))der2key_export_object }, { 6, (void (*)(void))der2key_settable_ctx_params }, { 5, (void (*)(void))der2key_set_ctx_params }, { 0, ((void *)0) } };

c_global static const struct keytype_desc_st SubjectPublicKeyInfo_slh_dsa_sha2_192f_desc = {
  "SLH-DSA-SHA2-192f", ossl_slh_dsa_sha2_192f_keymgmt_functions, "SubjectPublicKeyInfo", 1463, (2), ((void *)0), ((void *)0), ((void *)0),
  ((void *)0), slh_dsa_d2i_PUBKEY, ((void *)0), ((void *)0), slh_dsa_free_key
};

c_proto static void * SubjectPublicKeyInfo_der2slh_dsa_sha2_192f_newctx(void * arg0);

c_fn static void * SubjectPublicKeyInfo_der2slh_dsa_sha2_192f_newctx(void * provctx) {
  return der2key_newctx(provctx, &SubjectPublicKeyInfo_slh_dsa_sha2_192f_desc);
}

c_fn static int SubjectPublicKeyInfo_der2slh_dsa_sha2_192f_does_selection(void * provctx, int selection) {
  return der2key_check_selection(selection, &SubjectPublicKeyInfo_slh_dsa_sha2_192f_desc);
}

c_global const OSSL_DISPATCH ossl_SubjectPublicKeyInfo_der_to_slh_dsa_sha2_192f_decoder_functions[8] = { { 1, (void (*)(void))SubjectPublicKeyInfo_der2slh_dsa_sha2_192f_newctx }, { 2, (void (*)(void))der2key_freectx }, { 10, (void (*)(void))SubjectPublicKeyInfo_der2slh_dsa_sha2_192f_does_selection }, { 11, (void (*)(void))der2key_decode }, { 20, (void (*)(void))der2key_export_object }, { 6, (void (*)(void))der2key_settable_ctx_params }, { 5, (void (*)(void))der2key_set_ctx_params }, { 0, ((void *)0) } };

c_global static const struct keytype_desc_st SubjectPublicKeyInfo_slh_dsa_sha2_256s_desc = {
  "SLH-DSA-SHA2-256s", ossl_slh_dsa_sha2_256s_keymgmt_functions, "SubjectPublicKeyInfo", 1464, (2), ((void *)0), ((void *)0), ((void *)0),
  ((void *)0), slh_dsa_d2i_PUBKEY, ((void *)0), ((void *)0), slh_dsa_free_key
};

c_proto static void * SubjectPublicKeyInfo_der2slh_dsa_sha2_256s_newctx(void * arg0);

c_fn static void * SubjectPublicKeyInfo_der2slh_dsa_sha2_256s_newctx(void * provctx) {
  return der2key_newctx(provctx, &SubjectPublicKeyInfo_slh_dsa_sha2_256s_desc);
}

c_fn static int SubjectPublicKeyInfo_der2slh_dsa_sha2_256s_does_selection(void * provctx, int selection) {
  return der2key_check_selection(selection, &SubjectPublicKeyInfo_slh_dsa_sha2_256s_desc);
}

c_global const OSSL_DISPATCH ossl_SubjectPublicKeyInfo_der_to_slh_dsa_sha2_256s_decoder_functions[8] = { { 1, (void (*)(void))SubjectPublicKeyInfo_der2slh_dsa_sha2_256s_newctx }, { 2, (void (*)(void))der2key_freectx }, { 10, (void (*)(void))SubjectPublicKeyInfo_der2slh_dsa_sha2_256s_does_selection }, { 11, (void (*)(void))der2key_decode }, { 20, (void (*)(void))der2key_export_object }, { 6, (void (*)(void))der2key_settable_ctx_params }, { 5, (void (*)(void))der2key_set_ctx_params }, { 0, ((void *)0) } };

c_global static const struct keytype_desc_st SubjectPublicKeyInfo_slh_dsa_sha2_256f_desc = {
  "SLH-DSA-SHA2-256f", ossl_slh_dsa_sha2_256f_keymgmt_functions, "SubjectPublicKeyInfo", 1465, (2), ((void *)0), ((void *)0), ((void *)0),
  ((void *)0), slh_dsa_d2i_PUBKEY, ((void *)0), ((void *)0), slh_dsa_free_key
};

c_proto static void * SubjectPublicKeyInfo_der2slh_dsa_sha2_256f_newctx(void * arg0);

c_fn static void * SubjectPublicKeyInfo_der2slh_dsa_sha2_256f_newctx(void * provctx) {
  return der2key_newctx(provctx, &SubjectPublicKeyInfo_slh_dsa_sha2_256f_desc);
}

c_fn static int SubjectPublicKeyInfo_der2slh_dsa_sha2_256f_does_selection(void * provctx, int selection) {
  return der2key_check_selection(selection, &SubjectPublicKeyInfo_slh_dsa_sha2_256f_desc);
}

c_global const OSSL_DISPATCH ossl_SubjectPublicKeyInfo_der_to_slh_dsa_sha2_256f_decoder_functions[8] = { { 1, (void (*)(void))SubjectPublicKeyInfo_der2slh_dsa_sha2_256f_newctx }, { 2, (void (*)(void))der2key_freectx }, { 10, (void (*)(void))SubjectPublicKeyInfo_der2slh_dsa_sha2_256f_does_selection }, { 11, (void (*)(void))der2key_decode }, { 20, (void (*)(void))der2key_export_object }, { 6, (void (*)(void))der2key_settable_ctx_params }, { 5, (void (*)(void))der2key_set_ctx_params }, { 0, ((void *)0) } };

c_global static const struct keytype_desc_st SubjectPublicKeyInfo_slh_dsa_shake_128s_desc = {
  "SLH-DSA-SHAKE-128s", ossl_slh_dsa_shake_128s_keymgmt_functions, "SubjectPublicKeyInfo", 1466, (2), ((void *)0), ((void *)0), ((void *)0),
  ((void *)0), slh_dsa_d2i_PUBKEY, ((void *)0), ((void *)0), slh_dsa_free_key
};

c_proto static void * SubjectPublicKeyInfo_der2slh_dsa_shake_128s_newctx(void * arg0);

c_fn static void * SubjectPublicKeyInfo_der2slh_dsa_shake_128s_newctx(void * provctx) {
  return der2key_newctx(provctx, &SubjectPublicKeyInfo_slh_dsa_shake_128s_desc);
}

c_fn static int SubjectPublicKeyInfo_der2slh_dsa_shake_128s_does_selection(void * provctx, int selection) {
  return der2key_check_selection(selection, &SubjectPublicKeyInfo_slh_dsa_shake_128s_desc);
}

c_global const OSSL_DISPATCH ossl_SubjectPublicKeyInfo_der_to_slh_dsa_shake_128s_decoder_functions[8] = { { 1, (void (*)(void))SubjectPublicKeyInfo_der2slh_dsa_shake_128s_newctx }, { 2, (void (*)(void))der2key_freectx }, { 10, (void (*)(void))SubjectPublicKeyInfo_der2slh_dsa_shake_128s_does_selection }, { 11, (void (*)(void))der2key_decode }, { 20, (void (*)(void))der2key_export_object }, { 6, (void (*)(void))der2key_settable_ctx_params }, { 5, (void (*)(void))der2key_set_ctx_params }, { 0, ((void *)0) } };

c_global static const struct keytype_desc_st SubjectPublicKeyInfo_slh_dsa_shake_128f_desc = {
  "SLH-DSA-SHAKE-128f", ossl_slh_dsa_shake_128f_keymgmt_functions, "SubjectPublicKeyInfo", 1467, (2), ((void *)0), ((void *)0), ((void *)0),
  ((void *)0), slh_dsa_d2i_PUBKEY, ((void *)0), ((void *)0), slh_dsa_free_key
};

c_proto static void * SubjectPublicKeyInfo_der2slh_dsa_shake_128f_newctx(void * arg0);

c_fn static void * SubjectPublicKeyInfo_der2slh_dsa_shake_128f_newctx(void * provctx) {
  return der2key_newctx(provctx, &SubjectPublicKeyInfo_slh_dsa_shake_128f_desc);
}

c_fn static int SubjectPublicKeyInfo_der2slh_dsa_shake_128f_does_selection(void * provctx, int selection) {
  return der2key_check_selection(selection, &SubjectPublicKeyInfo_slh_dsa_shake_128f_desc);
}

c_global const OSSL_DISPATCH ossl_SubjectPublicKeyInfo_der_to_slh_dsa_shake_128f_decoder_functions[8] = { { 1, (void (*)(void))SubjectPublicKeyInfo_der2slh_dsa_shake_128f_newctx }, { 2, (void (*)(void))der2key_freectx }, { 10, (void (*)(void))SubjectPublicKeyInfo_der2slh_dsa_shake_128f_does_selection }, { 11, (void (*)(void))der2key_decode }, { 20, (void (*)(void))der2key_export_object }, { 6, (void (*)(void))der2key_settable_ctx_params }, { 5, (void (*)(void))der2key_set_ctx_params }, { 0, ((void *)0) } };

c_global static const struct keytype_desc_st SubjectPublicKeyInfo_slh_dsa_shake_192s_desc = {
  "SLH-DSA-SHAKE-192s", ossl_slh_dsa_shake_192s_keymgmt_functions, "SubjectPublicKeyInfo", 1468, (2), ((void *)0), ((void *)0), ((void *)0),
  ((void *)0), slh_dsa_d2i_PUBKEY, ((void *)0), ((void *)0), slh_dsa_free_key
};

c_proto static void * SubjectPublicKeyInfo_der2slh_dsa_shake_192s_newctx(void * arg0);

c_fn static void * SubjectPublicKeyInfo_der2slh_dsa_shake_192s_newctx(void * provctx) {
  return der2key_newctx(provctx, &SubjectPublicKeyInfo_slh_dsa_shake_192s_desc);
}

c_fn static int SubjectPublicKeyInfo_der2slh_dsa_shake_192s_does_selection(void * provctx, int selection) {
  return der2key_check_selection(selection, &SubjectPublicKeyInfo_slh_dsa_shake_192s_desc);
}

c_global const OSSL_DISPATCH ossl_SubjectPublicKeyInfo_der_to_slh_dsa_shake_192s_decoder_functions[8] = { { 1, (void (*)(void))SubjectPublicKeyInfo_der2slh_dsa_shake_192s_newctx }, { 2, (void (*)(void))der2key_freectx }, { 10, (void (*)(void))SubjectPublicKeyInfo_der2slh_dsa_shake_192s_does_selection }, { 11, (void (*)(void))der2key_decode }, { 20, (void (*)(void))der2key_export_object }, { 6, (void (*)(void))der2key_settable_ctx_params }, { 5, (void (*)(void))der2key_set_ctx_params }, { 0, ((void *)0) } };

c_global static const struct keytype_desc_st SubjectPublicKeyInfo_slh_dsa_shake_192f_desc = {
  "SLH-DSA-SHAKE-192f", ossl_slh_dsa_shake_192f_keymgmt_functions, "SubjectPublicKeyInfo", 1469, (2), ((void *)0), ((void *)0), ((void *)0),
  ((void *)0), slh_dsa_d2i_PUBKEY, ((void *)0), ((void *)0), slh_dsa_free_key
};

c_proto static void * SubjectPublicKeyInfo_der2slh_dsa_shake_192f_newctx(void * arg0);

c_fn static void * SubjectPublicKeyInfo_der2slh_dsa_shake_192f_newctx(void * provctx) {
  return der2key_newctx(provctx, &SubjectPublicKeyInfo_slh_dsa_shake_192f_desc);
}

c_fn static int SubjectPublicKeyInfo_der2slh_dsa_shake_192f_does_selection(void * provctx, int selection) {
  return der2key_check_selection(selection, &SubjectPublicKeyInfo_slh_dsa_shake_192f_desc);
}

c_global const OSSL_DISPATCH ossl_SubjectPublicKeyInfo_der_to_slh_dsa_shake_192f_decoder_functions[8] = { { 1, (void (*)(void))SubjectPublicKeyInfo_der2slh_dsa_shake_192f_newctx }, { 2, (void (*)(void))der2key_freectx }, { 10, (void (*)(void))SubjectPublicKeyInfo_der2slh_dsa_shake_192f_does_selection }, { 11, (void (*)(void))der2key_decode }, { 20, (void (*)(void))der2key_export_object }, { 6, (void (*)(void))der2key_settable_ctx_params }, { 5, (void (*)(void))der2key_set_ctx_params }, { 0, ((void *)0) } };

c_global static const struct keytype_desc_st SubjectPublicKeyInfo_slh_dsa_shake_256s_desc = {
  "SLH-DSA-SHAKE-256s", ossl_slh_dsa_shake_256s_keymgmt_functions, "SubjectPublicKeyInfo", 1470, (2), ((void *)0), ((void *)0), ((void *)0),
  ((void *)0), slh_dsa_d2i_PUBKEY, ((void *)0), ((void *)0), slh_dsa_free_key
};

c_proto static void * SubjectPublicKeyInfo_der2slh_dsa_shake_256s_newctx(void * arg0);

c_fn static void * SubjectPublicKeyInfo_der2slh_dsa_shake_256s_newctx(void * provctx) {
  return der2key_newctx(provctx, &SubjectPublicKeyInfo_slh_dsa_shake_256s_desc);
}

c_fn static int SubjectPublicKeyInfo_der2slh_dsa_shake_256s_does_selection(void * provctx, int selection) {
  return der2key_check_selection(selection, &SubjectPublicKeyInfo_slh_dsa_shake_256s_desc);
}

c_global const OSSL_DISPATCH ossl_SubjectPublicKeyInfo_der_to_slh_dsa_shake_256s_decoder_functions[8] = { { 1, (void (*)(void))SubjectPublicKeyInfo_der2slh_dsa_shake_256s_newctx }, { 2, (void (*)(void))der2key_freectx }, { 10, (void (*)(void))SubjectPublicKeyInfo_der2slh_dsa_shake_256s_does_selection }, { 11, (void (*)(void))der2key_decode }, { 20, (void (*)(void))der2key_export_object }, { 6, (void (*)(void))der2key_settable_ctx_params }, { 5, (void (*)(void))der2key_set_ctx_params }, { 0, ((void *)0) } };

c_global static const struct keytype_desc_st SubjectPublicKeyInfo_slh_dsa_shake_256f_desc = {
  "SLH-DSA-SHAKE-256f", ossl_slh_dsa_shake_256f_keymgmt_functions, "SubjectPublicKeyInfo", 1471, (2), ((void *)0), ((void *)0), ((void *)0),
  ((void *)0), slh_dsa_d2i_PUBKEY, ((void *)0), ((void *)0), slh_dsa_free_key
};

c_proto static void * SubjectPublicKeyInfo_der2slh_dsa_shake_256f_newctx(void * arg0);

c_fn static void * SubjectPublicKeyInfo_der2slh_dsa_shake_256f_newctx(void * provctx) {
  return der2key_newctx(provctx, &SubjectPublicKeyInfo_slh_dsa_shake_256f_desc);
}

c_fn static int SubjectPublicKeyInfo_der2slh_dsa_shake_256f_does_selection(void * provctx, int selection) {
  return der2key_check_selection(selection, &SubjectPublicKeyInfo_slh_dsa_shake_256f_desc);
}

c_global const OSSL_DISPATCH ossl_SubjectPublicKeyInfo_der_to_slh_dsa_shake_256f_decoder_functions[8] = { { 1, (void (*)(void))SubjectPublicKeyInfo_der2slh_dsa_shake_256f_newctx }, { 2, (void (*)(void))der2key_freectx }, { 10, (void (*)(void))SubjectPublicKeyInfo_der2slh_dsa_shake_256f_does_selection }, { 11, (void (*)(void))der2key_decode }, { 20, (void (*)(void))der2key_export_object }, { 6, (void (*)(void))der2key_settable_ctx_params }, { 5, (void (*)(void))der2key_set_ctx_params }, { 0, ((void *)0) } };

c_global static const struct keytype_desc_st PrivateKeyInfo_rsa_desc = {
  "RSA", ossl_rsa_keymgmt_functions, "PrivateKeyInfo", 6, (1), ((void *)0), ((void *)0), ((void *)0),
  rsa_d2i_PKCS8, ((void *)0), rsa_check, rsa_adjust, rsa_free_key
};

c_proto static void * PrivateKeyInfo_der2rsa_newctx(void * arg0);

c_fn static void * PrivateKeyInfo_der2rsa_newctx(void * provctx) {
  return der2key_newctx(provctx, &PrivateKeyInfo_rsa_desc);
}

c_fn static int PrivateKeyInfo_der2rsa_does_selection(void * provctx, int selection) {
  return der2key_check_selection(selection, &PrivateKeyInfo_rsa_desc);
}

c_global const OSSL_DISPATCH ossl_PrivateKeyInfo_der_to_rsa_decoder_functions[8] = { { 1, (void (*)(void))PrivateKeyInfo_der2rsa_newctx }, { 2, (void (*)(void))der2key_freectx }, { 10, (void (*)(void))PrivateKeyInfo_der2rsa_does_selection }, { 11, (void (*)(void))der2key_decode }, { 20, (void (*)(void))der2key_export_object }, { 6, (void (*)(void))der2key_settable_ctx_params }, { 5, (void (*)(void))der2key_set_ctx_params }, { 0, ((void *)0) } };

c_global static const struct keytype_desc_st SubjectPublicKeyInfo_rsa_desc = {
  "RSA", ossl_rsa_keymgmt_functions, "SubjectPublicKeyInfo", 6, (2), ((void *)0), ((void *)0), ((void *)0),
  ((void *)0), rsa_d2i_PUBKEY, rsa_check, rsa_adjust, rsa_free_key
};

c_proto static void * SubjectPublicKeyInfo_der2rsa_newctx(void * arg0);

c_fn static void * SubjectPublicKeyInfo_der2rsa_newctx(void * provctx) {
  return der2key_newctx(provctx, &SubjectPublicKeyInfo_rsa_desc);
}

c_fn static int SubjectPublicKeyInfo_der2rsa_does_selection(void * provctx, int selection) {
  return der2key_check_selection(selection, &SubjectPublicKeyInfo_rsa_desc);
}

c_global const OSSL_DISPATCH ossl_SubjectPublicKeyInfo_der_to_rsa_decoder_functions[8] = { { 1, (void (*)(void))SubjectPublicKeyInfo_der2rsa_newctx }, { 2, (void (*)(void))der2key_freectx }, { 10, (void (*)(void))SubjectPublicKeyInfo_der2rsa_does_selection }, { 11, (void (*)(void))der2key_decode }, { 20, (void (*)(void))der2key_export_object }, { 6, (void (*)(void))der2key_settable_ctx_params }, { 5, (void (*)(void))der2key_set_ctx_params }, { 0, ((void *)0) } };

c_global static const struct keytype_desc_st type_specific_keypair_rsa_desc = {
  "RSA", ossl_rsa_keymgmt_functions, "type-specific", 6, ((1 | 2)), (d2i_of_void *)d2i_RSAPrivateKey, (d2i_of_void *)d2i_RSAPublicKey, ((void *)0),
  ((void *)0), ((void *)0), rsa_check, rsa_adjust, rsa_free_key
};

c_proto static void * type_specific_keypair_der2rsa_newctx(void * arg0);

c_fn static void * type_specific_keypair_der2rsa_newctx(void * provctx) {
  return der2key_newctx(provctx, &type_specific_keypair_rsa_desc);
}

c_fn static int type_specific_keypair_der2rsa_does_selection(void * provctx, int selection) {
  return der2key_check_selection(selection, &type_specific_keypair_rsa_desc);
}

c_global const OSSL_DISPATCH ossl_type_specific_keypair_der_to_rsa_decoder_functions[8] = { { 1, (void (*)(void))type_specific_keypair_der2rsa_newctx }, { 2, (void (*)(void))der2key_freectx }, { 10, (void (*)(void))type_specific_keypair_der2rsa_does_selection }, { 11, (void (*)(void))der2key_decode }, { 20, (void (*)(void))der2key_export_object }, { 6, (void (*)(void))der2key_settable_ctx_params }, { 5, (void (*)(void))der2key_set_ctx_params }, { 0, ((void *)0) } };

c_global static const struct keytype_desc_st RSA_rsa_desc = {
  "RSA", ossl_rsa_keymgmt_functions, "RSA", 6, ((1 | 2)), (d2i_of_void *)d2i_RSAPrivateKey, (d2i_of_void *)d2i_RSAPublicKey, ((void *)0),
  ((void *)0), ((void *)0), rsa_check, rsa_adjust, rsa_free_key
};

c_proto static void * RSA_der2rsa_newctx(void * arg0);

c_fn static void * RSA_der2rsa_newctx(void * provctx) {
  return der2key_newctx(provctx, &RSA_rsa_desc);
}

c_fn static int RSA_der2rsa_does_selection(void * provctx, int selection) {
  return der2key_check_selection(selection, &RSA_rsa_desc);
}

c_global const OSSL_DISPATCH ossl_RSA_der_to_rsa_decoder_functions[8] = { { 1, (void (*)(void))RSA_der2rsa_newctx }, { 2, (void (*)(void))der2key_freectx }, { 10, (void (*)(void))RSA_der2rsa_does_selection }, { 11, (void (*)(void))der2key_decode }, { 20, (void (*)(void))der2key_export_object }, { 6, (void (*)(void))der2key_settable_ctx_params }, { 5, (void (*)(void))der2key_set_ctx_params }, { 0, ((void *)0) } };

c_global static const struct keytype_desc_st PrivateKeyInfo_rsapss_desc = {
  "RSA-PSS", ossl_rsapss_keymgmt_functions, "PrivateKeyInfo", 912, (1), ((void *)0), ((void *)0), ((void *)0),
  rsa_d2i_PKCS8, ((void *)0), rsa_check, rsa_adjust, rsa_free_key
};

c_proto static void * PrivateKeyInfo_der2rsapss_newctx(void * arg0);

c_fn static void * PrivateKeyInfo_der2rsapss_newctx(void * provctx) {
  return der2key_newctx(provctx, &PrivateKeyInfo_rsapss_desc);
}

c_fn static int PrivateKeyInfo_der2rsapss_does_selection(void * provctx, int selection) {
  return der2key_check_selection(selection, &PrivateKeyInfo_rsapss_desc);
}

c_global const OSSL_DISPATCH ossl_PrivateKeyInfo_der_to_rsapss_decoder_functions[8] = { { 1, (void (*)(void))PrivateKeyInfo_der2rsapss_newctx }, { 2, (void (*)(void))der2key_freectx }, { 10, (void (*)(void))PrivateKeyInfo_der2rsapss_does_selection }, { 11, (void (*)(void))der2key_decode }, { 20, (void (*)(void))der2key_export_object }, { 6, (void (*)(void))der2key_settable_ctx_params }, { 5, (void (*)(void))der2key_set_ctx_params }, { 0, ((void *)0) } };

c_global static const struct keytype_desc_st SubjectPublicKeyInfo_rsapss_desc = {
  "RSA-PSS", ossl_rsapss_keymgmt_functions, "SubjectPublicKeyInfo", 912, (2), ((void *)0), ((void *)0), ((void *)0),
  ((void *)0), rsa_d2i_PUBKEY, rsa_check, rsa_adjust, rsa_free_key
};

c_proto static void * SubjectPublicKeyInfo_der2rsapss_newctx(void * arg0);

c_fn static void * SubjectPublicKeyInfo_der2rsapss_newctx(void * provctx) {
  return der2key_newctx(provctx, &SubjectPublicKeyInfo_rsapss_desc);
}

c_fn static int SubjectPublicKeyInfo_der2rsapss_does_selection(void * provctx, int selection) {
  return der2key_check_selection(selection, &SubjectPublicKeyInfo_rsapss_desc);
}

c_global const OSSL_DISPATCH ossl_SubjectPublicKeyInfo_der_to_rsapss_decoder_functions[8] = { { 1, (void (*)(void))SubjectPublicKeyInfo_der2rsapss_newctx }, { 2, (void (*)(void))der2key_freectx }, { 10, (void (*)(void))SubjectPublicKeyInfo_der2rsapss_does_selection }, { 11, (void (*)(void))der2key_decode }, { 20, (void (*)(void))der2key_export_object }, { 6, (void (*)(void))der2key_settable_ctx_params }, { 5, (void (*)(void))der2key_set_ctx_params }, { 0, ((void *)0) } };

c_global static const struct keytype_desc_st PrivateKeyInfo_ml_dsa_44_desc = {
  "ML-DSA-44", ossl_ml_dsa_44_keymgmt_functions, "PrivateKeyInfo", 1457, (1), ((void *)0), ((void *)0), ((void *)0),
  ml_dsa_d2i_PKCS8, ((void *)0), ((void *)0), ((void *)0), ml_dsa_free_key
};

c_proto static void * PrivateKeyInfo_der2ml_dsa_44_newctx(void * arg0);

c_fn static void * PrivateKeyInfo_der2ml_dsa_44_newctx(void * provctx) {
  return der2key_newctx(provctx, &PrivateKeyInfo_ml_dsa_44_desc);
}

c_fn static int PrivateKeyInfo_der2ml_dsa_44_does_selection(void * provctx, int selection) {
  return der2key_check_selection(selection, &PrivateKeyInfo_ml_dsa_44_desc);
}

c_global const OSSL_DISPATCH ossl_PrivateKeyInfo_der_to_ml_dsa_44_decoder_functions[8] = { { 1, (void (*)(void))PrivateKeyInfo_der2ml_dsa_44_newctx }, { 2, (void (*)(void))der2key_freectx }, { 10, (void (*)(void))PrivateKeyInfo_der2ml_dsa_44_does_selection }, { 11, (void (*)(void))der2key_decode }, { 20, (void (*)(void))der2key_export_object }, { 6, (void (*)(void))der2key_settable_ctx_params }, { 5, (void (*)(void))der2key_set_ctx_params }, { 0, ((void *)0) } };

c_global static const struct keytype_desc_st SubjectPublicKeyInfo_ml_dsa_44_desc = {
  "ML-DSA-44", ossl_ml_dsa_44_keymgmt_functions, "SubjectPublicKeyInfo", 1457, (2), ((void *)0), ((void *)0), ((void *)0),
  ((void *)0), ml_dsa_d2i_PUBKEY, ((void *)0), ((void *)0), ml_dsa_free_key
};

c_proto static void * SubjectPublicKeyInfo_der2ml_dsa_44_newctx(void * arg0);

c_fn static void * SubjectPublicKeyInfo_der2ml_dsa_44_newctx(void * provctx) {
  return der2key_newctx(provctx, &SubjectPublicKeyInfo_ml_dsa_44_desc);
}

c_fn static int SubjectPublicKeyInfo_der2ml_dsa_44_does_selection(void * provctx, int selection) {
  return der2key_check_selection(selection, &SubjectPublicKeyInfo_ml_dsa_44_desc);
}

c_global const OSSL_DISPATCH ossl_SubjectPublicKeyInfo_der_to_ml_dsa_44_decoder_functions[8] = { { 1, (void (*)(void))SubjectPublicKeyInfo_der2ml_dsa_44_newctx }, { 2, (void (*)(void))der2key_freectx }, { 10, (void (*)(void))SubjectPublicKeyInfo_der2ml_dsa_44_does_selection }, { 11, (void (*)(void))der2key_decode }, { 20, (void (*)(void))der2key_export_object }, { 6, (void (*)(void))der2key_settable_ctx_params }, { 5, (void (*)(void))der2key_set_ctx_params }, { 0, ((void *)0) } };

c_global static const struct keytype_desc_st PrivateKeyInfo_ml_dsa_65_desc = {
  "ML-DSA-65", ossl_ml_dsa_65_keymgmt_functions, "PrivateKeyInfo", 1458, (1), ((void *)0), ((void *)0), ((void *)0),
  ml_dsa_d2i_PKCS8, ((void *)0), ((void *)0), ((void *)0), ml_dsa_free_key
};

c_proto static void * PrivateKeyInfo_der2ml_dsa_65_newctx(void * arg0);

c_fn static void * PrivateKeyInfo_der2ml_dsa_65_newctx(void * provctx) {
  return der2key_newctx(provctx, &PrivateKeyInfo_ml_dsa_65_desc);
}

c_fn static int PrivateKeyInfo_der2ml_dsa_65_does_selection(void * provctx, int selection) {
  return der2key_check_selection(selection, &PrivateKeyInfo_ml_dsa_65_desc);
}

c_global const OSSL_DISPATCH ossl_PrivateKeyInfo_der_to_ml_dsa_65_decoder_functions[8] = { { 1, (void (*)(void))PrivateKeyInfo_der2ml_dsa_65_newctx }, { 2, (void (*)(void))der2key_freectx }, { 10, (void (*)(void))PrivateKeyInfo_der2ml_dsa_65_does_selection }, { 11, (void (*)(void))der2key_decode }, { 20, (void (*)(void))der2key_export_object }, { 6, (void (*)(void))der2key_settable_ctx_params }, { 5, (void (*)(void))der2key_set_ctx_params }, { 0, ((void *)0) } };

c_global static const struct keytype_desc_st SubjectPublicKeyInfo_ml_dsa_65_desc = {
  "ML-DSA-65", ossl_ml_dsa_65_keymgmt_functions, "SubjectPublicKeyInfo", 1458, (2), ((void *)0), ((void *)0), ((void *)0),
  ((void *)0), ml_dsa_d2i_PUBKEY, ((void *)0), ((void *)0), ml_dsa_free_key
};

c_proto static void * SubjectPublicKeyInfo_der2ml_dsa_65_newctx(void * arg0);

c_fn static void * SubjectPublicKeyInfo_der2ml_dsa_65_newctx(void * provctx) {
  return der2key_newctx(provctx, &SubjectPublicKeyInfo_ml_dsa_65_desc);
}

c_fn static int SubjectPublicKeyInfo_der2ml_dsa_65_does_selection(void * provctx, int selection) {
  return der2key_check_selection(selection, &SubjectPublicKeyInfo_ml_dsa_65_desc);
}

c_global const OSSL_DISPATCH ossl_SubjectPublicKeyInfo_der_to_ml_dsa_65_decoder_functions[8] = { { 1, (void (*)(void))SubjectPublicKeyInfo_der2ml_dsa_65_newctx }, { 2, (void (*)(void))der2key_freectx }, { 10, (void (*)(void))SubjectPublicKeyInfo_der2ml_dsa_65_does_selection }, { 11, (void (*)(void))der2key_decode }, { 20, (void (*)(void))der2key_export_object }, { 6, (void (*)(void))der2key_settable_ctx_params }, { 5, (void (*)(void))der2key_set_ctx_params }, { 0, ((void *)0) } };

c_global static const struct keytype_desc_st PrivateKeyInfo_ml_dsa_87_desc = {
  "ML-DSA-87", ossl_ml_dsa_87_keymgmt_functions, "PrivateKeyInfo", 1459, (1), ((void *)0), ((void *)0), ((void *)0),
  ml_dsa_d2i_PKCS8, ((void *)0), ((void *)0), ((void *)0), ml_dsa_free_key
};

c_proto static void * PrivateKeyInfo_der2ml_dsa_87_newctx(void * arg0);

c_fn static void * PrivateKeyInfo_der2ml_dsa_87_newctx(void * provctx) {
  return der2key_newctx(provctx, &PrivateKeyInfo_ml_dsa_87_desc);
}

c_fn static int PrivateKeyInfo_der2ml_dsa_87_does_selection(void * provctx, int selection) {
  return der2key_check_selection(selection, &PrivateKeyInfo_ml_dsa_87_desc);
}

c_global const OSSL_DISPATCH ossl_PrivateKeyInfo_der_to_ml_dsa_87_decoder_functions[8] = { { 1, (void (*)(void))PrivateKeyInfo_der2ml_dsa_87_newctx }, { 2, (void (*)(void))der2key_freectx }, { 10, (void (*)(void))PrivateKeyInfo_der2ml_dsa_87_does_selection }, { 11, (void (*)(void))der2key_decode }, { 20, (void (*)(void))der2key_export_object }, { 6, (void (*)(void))der2key_settable_ctx_params }, { 5, (void (*)(void))der2key_set_ctx_params }, { 0, ((void *)0) } };

c_global static const struct keytype_desc_st SubjectPublicKeyInfo_ml_dsa_87_desc = {
  "ML-DSA-87", ossl_ml_dsa_87_keymgmt_functions, "SubjectPublicKeyInfo", 1459, (2), ((void *)0), ((void *)0), ((void *)0),
  ((void *)0), ml_dsa_d2i_PUBKEY, ((void *)0), ((void *)0), ml_dsa_free_key
};

c_proto static void * SubjectPublicKeyInfo_der2ml_dsa_87_newctx(void * arg0);

c_fn static void * SubjectPublicKeyInfo_der2ml_dsa_87_newctx(void * provctx) {
  return der2key_newctx(provctx, &SubjectPublicKeyInfo_ml_dsa_87_desc);
}

c_fn static int SubjectPublicKeyInfo_der2ml_dsa_87_does_selection(void * provctx, int selection) {
  return der2key_check_selection(selection, &SubjectPublicKeyInfo_ml_dsa_87_desc);
}

c_global const OSSL_DISPATCH ossl_SubjectPublicKeyInfo_der_to_ml_dsa_87_decoder_functions[8] = { { 1, (void (*)(void))SubjectPublicKeyInfo_der2ml_dsa_87_newctx }, { 2, (void (*)(void))der2key_freectx }, { 10, (void (*)(void))SubjectPublicKeyInfo_der2ml_dsa_87_does_selection }, { 11, (void (*)(void))der2key_decode }, { 20, (void (*)(void))der2key_export_object }, { 6, (void (*)(void))der2key_settable_ctx_params }, { 5, (void (*)(void))der2key_set_ctx_params }, { 0, ((void *)0) } };

c_tu_end sourceTU

end OpenSSL.ProvidersImplementationsEncodeDecode.DecodeDer2key
