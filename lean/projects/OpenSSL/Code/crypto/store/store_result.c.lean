import C99.DSL

set_option maxRecDepth 2000000
set_option maxHeartbeats 0

namespace OpenSSL.CryptoStore.StoreResult

open C99

c_tu_begin sourceTU "crypto/store/store_result.c"

c_include "stdarg.h"


c_typedef unsigned int __uint32_t;

c_typedef unsigned long __uint64_t;

c_typedef __uint32_t uint32_t;

c_typedef __uint64_t uint64_t;

c_typedef unsigned long size_t;

c_fwd struct __va_list_tag;

c_fwd struct stack_st;

c_typedef struct stack_st OPENSSL_STACK;

c_typedef void (*OPENSSL_sk_freefunc)(void *);

c_typedef void (*OPENSSL_sk_freefunc_thunk)(OPENSSL_sk_freefunc, void *);

c_typedef void * (*OPENSSL_sk_copyfunc)(const void *);

c_typedef void * (*OPENSSL_sk_copyfunc_thunk)(OPENSSL_sk_copyfunc, const void *);

c_proto int OPENSSL_sk_num(const OPENSSL_STACK * arg0);

c_proto void * OPENSSL_sk_value(const OPENSSL_STACK * arg0, int arg1);

c_proto OPENSSL_STACK * OPENSSL_sk_new_null(void);

c_proto OPENSSL_STACK * OPENSSL_sk_set_thunks(OPENSSL_STACK * st, OPENSSL_sk_freefunc_thunk f_thunk);

c_typedef int (*c2lean_fp_1)(const void *, const void *);

c_proto OPENSSL_STACK * OPENSSL_sk_set_cmp_thunks(OPENSSL_STACK * st, int (*c_thunk)(c2lean_fp_1, const void *, const void *));

c_proto OPENSSL_STACK * OPENSSL_sk_set_copy_thunks(OPENSSL_STACK * st, OPENSSL_sk_copyfunc_thunk cp_thunk);

c_proto void OPENSSL_sk_pop_free(OPENSSL_STACK * st, OPENSSL_sk_freefunc func);

c_proto int OPENSSL_sk_push(OPENSSL_STACK * st, const void * data);

c_proto void * OPENSSL_sk_shift(OPENSSL_STACK * st);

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

c_typedef struct asn1_string_st ASN1_TIME;

c_typedef struct asn1_string_st ASN1_GENERALIZEDTIME;

c_typedef struct asn1_string_st ASN1_VISIBLESTRING;

c_typedef struct asn1_string_st ASN1_UTF8STRING;

c_typedef struct asn1_string_st ASN1_STRING;

c_typedef int ASN1_BOOLEAN;

c_typedef int ASN1_NULL;

c_fwd struct asn1_type_st;

c_typedef struct asn1_type_st ASN1_TYPE;

c_fwd struct asn1_object_st;

c_typedef struct asn1_object_st ASN1_OBJECT;

c_fwd struct ASN1_ITEM_st;

c_typedef struct ASN1_ITEM_st ASN1_ITEM;

c_fwd struct asn1_pctx_st;

c_typedef struct asn1_pctx_st ASN1_PCTX;

c_fwd struct bio_st;

c_typedef struct bio_st BIO;

c_fwd struct buf_mem_st;

c_typedef struct buf_mem_st BUF_MEM;

c_fwd struct evp_md_st;

c_typedef struct evp_md_st EVP_MD;

c_fwd struct evp_md_ctx_st;

c_typedef struct evp_md_ctx_st EVP_MD_CTX;

c_fwd struct evp_pkey_st;

c_typedef struct evp_pkey_st EVP_PKEY;

c_fwd struct evp_skey_st;

c_typedef struct evp_skey_st EVP_SKEY;

c_fwd struct evp_pkey_asn1_method_st;

c_typedef struct evp_pkey_asn1_method_st EVP_PKEY_ASN1_METHOD;

c_fwd struct evp_keymgmt_st;

c_typedef struct evp_keymgmt_st EVP_KEYMGMT;

c_fwd struct evp_skeymgmt_st;

c_typedef struct evp_skeymgmt_st EVP_SKEYMGMT;

c_fwd struct dh_st;

c_fwd struct dsa_st;

c_fwd struct rsa_st;

c_fwd struct ec_key_st;

c_fwd struct x509_st;

c_typedef struct x509_st X509;

c_fwd struct X509_algor_st;

c_typedef struct X509_algor_st X509_ALGOR;

c_fwd struct X509_crl_st;

c_typedef struct X509_crl_st X509_CRL;

c_fwd struct x509_crl_method_st;

c_typedef struct x509_crl_method_st X509_CRL_METHOD;

c_fwd struct X509_name_st;

c_typedef struct X509_name_st X509_NAME;

c_fwd struct X509_pubkey_st;

c_typedef struct X509_pubkey_st X509_PUBKEY;

c_fwd struct x509_sig_info_st;

c_typedef struct x509_sig_info_st X509_SIG_INFO;

c_fwd struct pkcs8_priv_key_info_st;

c_typedef struct pkcs8_priv_key_info_st PKCS8_PRIV_KEY_INFO;

c_fwd struct ui_method_st;

c_typedef struct ui_method_st UI_METHOD;

c_fwd struct X509_POLICY_CACHE_st;

c_typedef struct X509_POLICY_CACHE_st X509_POLICY_CACHE;

c_fwd struct AUTHORITY_KEYID_st;

c_typedef struct AUTHORITY_KEYID_st AUTHORITY_KEYID;

c_fwd struct ISSUING_DIST_POINT_st;

c_typedef struct ISSUING_DIST_POINT_st ISSUING_DIST_POINT;

c_fwd struct NAME_CONSTRAINTS_st;

c_typedef struct NAME_CONSTRAINTS_st NAME_CONSTRAINTS;

c_fwd struct crypto_ex_data_st;

c_typedef struct crypto_ex_data_st CRYPTO_EX_DATA;

c_fwd struct ossl_store_info_st;

c_typedef struct ossl_store_info_st OSSL_STORE_INFO;

c_fwd struct ossl_store_search_st;

c_typedef struct ossl_store_search_st OSSL_STORE_SEARCH;

c_fwd struct ossl_store_loader_st;

c_typedef struct ossl_store_loader_st OSSL_STORE_LOADER;

c_fwd struct ossl_lib_ctx_st;

c_typedef struct ossl_lib_ctx_st OSSL_LIB_CTX;

c_fwd struct ossl_param_st;

c_typedef struct ossl_param_st OSSL_PARAM;

c_typedef_fn int pem_password_cb(char *, int, int, void *);

c_fwd struct ossl_decoder_ctx_st;

c_typedef struct ossl_decoder_ctx_st OSSL_DECODER_CTX;

c_fwd struct ossl_core_bio_st;

c_typedef struct ossl_core_bio_st OSSL_CORE_BIO;

c_struct ossl_param_st {
  const char * key;
  unsigned int data_type;
  void * data;
  size_t data_size;
  size_t return_size;
};

c_typedef_fn int OSSL_CALLBACK(const OSSL_PARAM *, void *);

c_typedef_fn int OSSL_PASSPHRASE_CALLBACK(char *, size_t, size_t *, const OSSL_PARAM *, void *);

c_typedef void CRYPTO_RWLOCK;

c_proto int OPENSSL_strcasecmp(const char * s1, const char * s2);

c_fwd struct stack_st_void;

c_struct crypto_ex_data_st {
  OSSL_LIB_CTX * ctx;
  struct stack_st_void * sk;
};

c_fwd struct stack_st_void;

c_proto char * CRYPTO_strdup(const char * str, const char * file, int line);

c_proto void CRYPTO_free(void * ptr, const char * file, int line);

c_proto void OPENSSL_cleanse(void * ptr, size_t len);

c_pp "extern void * memset(void *, int, size_t) __attribute__((nothrow, nonnull(1)));"
c_proto extern void * memset(void * __s, int __c, size_t __n);

c_global extern const char *const OSSL_OBJECT_PARAM_reference;

c_global extern const char *const OSSL_PASSPHRASE_PARAM_info;

c_proto void ERR_new(void);

c_proto void ERR_set_debug(const char * file, int line, const char * func);

c_proto void ERR_set_error(int lib, int reason, const char * fmt, ...);

c_proto int ERR_set_mark(void);

c_proto int ERR_pop_to_mark(void);

c_proto int ERR_clear_last_mark(void);

c_struct buf_mem_st {
  size_t length;
  char * data;
  size_t max;
  unsigned long flags;
};

c_proto const OSSL_PARAM * OSSL_PARAM_locate_const(const OSSL_PARAM * p, const char * key);

c_proto OSSL_PARAM OSSL_PARAM_construct_octet_ptr(const char * key, void * * buf, size_t bsize);

c_proto OSSL_PARAM OSSL_PARAM_construct_end(void);

c_proto int OSSL_PARAM_get_int(const OSSL_PARAM * p, int * val);

c_proto int OSSL_PARAM_get_utf8_string_ptr(const OSSL_PARAM * p, const char * * val);

c_proto int OSSL_PARAM_get_octet_string_ptr(const OSSL_PARAM * p, const void * * val, size_t * used_len);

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

c_typedef_fn int OSSL_FUNC_keymgmt_import_fn(void *, int, const OSSL_PARAM *);

c_typedef_fn void * OSSL_FUNC_store_open_fn(void *, const char *);

c_typedef_fn void * OSSL_FUNC_store_attach_fn(void *, OSSL_CORE_BIO *);

c_typedef_fn const OSSL_PARAM * OSSL_FUNC_store_settable_ctx_params_fn(void *);

c_typedef_fn int OSSL_FUNC_store_set_ctx_params_fn(void *, const OSSL_PARAM *);

c_typedef_fn int OSSL_FUNC_store_load_fn(void *, OSSL_CALLBACK *, void *, OSSL_PASSPHRASE_CALLBACK *, void *);

c_typedef_fn int OSSL_FUNC_store_eof_fn(void *);

c_typedef_fn int OSSL_FUNC_store_close_fn(void *);

c_typedef_fn int OSSL_FUNC_store_export_object_fn(void *, const void *, size_t, OSSL_CALLBACK *, void *);

c_typedef_fn int OSSL_FUNC_store_delete_fn(void *, const char *, const OSSL_PARAM *, OSSL_PASSPHRASE_CALLBACK *, void *);

c_typedef_fn void * OSSL_FUNC_store_open_ex_fn(void *, const char *, const OSSL_PARAM *, OSSL_PASSPHRASE_CALLBACK *, void *);

c_fwd struct stack_st_X509_ALGOR;

c_struct ASN1_ENCODING_st {
  unsigned char * enc;
  long len;
  int modified;
};

c_typedef struct ASN1_ENCODING_st ASN1_ENCODING;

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

c_fwd struct stack_st_ASN1_OBJECT;

c_fwd struct stack_st_EVP_SKEY;

c_typedef void (*sk_EVP_SKEY_freefunc)(EVP_SKEY *);

c_pp "__attribute__((unused))"
c_fn static inline const OPENSSL_STACK * ossl_check_const_EVP_SKEY_sk_type(const struct stack_st_EVP_SKEY * sk) {
  return (const OPENSSL_STACK *)sk;
}

c_pp "__attribute__((unused))"
c_fn static inline OPENSSL_STACK * ossl_check_EVP_SKEY_sk_type(struct stack_st_EVP_SKEY * sk) {
  return (OPENSSL_STACK *)sk;
}

c_pp "__attribute__((unused))"
c_fn static inline OPENSSL_sk_freefunc ossl_check_EVP_SKEY_freefunc_type(sk_EVP_SKEY_freefunc fr) {
  return (OPENSSL_sk_freefunc)fr;
}

c_proto void EVP_PKEY_free(EVP_PKEY * pkey);

c_proto EVP_KEYMGMT * EVP_KEYMGMT_fetch(OSSL_LIB_CTX * ctx, const char * algorithm, const char * properties);

c_proto void EVP_KEYMGMT_free(EVP_KEYMGMT * keymgmt);

c_proto const OSSL_PROVIDER * EVP_KEYMGMT_get0_provider(const EVP_KEYMGMT * keymgmt);

c_proto void EVP_SKEYMGMT_free(EVP_SKEYMGMT * keymgmt);

c_proto EVP_SKEY * EVP_SKEY_import_raw_key(OSSL_LIB_CTX * libctx, const char * skeymgmtname, unsigned char * key, size_t keylen, const char * propquery);

c_proto EVP_SKEY * EVP_SKEY_import_SKEYMGMT(OSSL_LIB_CTX * libctx, EVP_SKEYMGMT * skeymgmt, int selection, const OSSL_PARAM * params);

c_proto void EVP_SKEY_free(EVP_SKEY * skey);

c_fwd struct stack_st_X509;

c_pp "__attribute__((unused))"
c_fn static inline const OPENSSL_STACK * ossl_check_const_X509_sk_type(const struct stack_st_X509 * sk) {
  return (const OPENSSL_STACK *)sk;
}

c_pp "__attribute__((unused))"
c_fn static inline OPENSSL_STACK * ossl_check_X509_sk_type(struct stack_st_X509 * sk) {
  return (OPENSSL_STACK *)sk;
}

c_fwd struct stack_st_X509_REVOKED;

c_struct X509_algor_st {
  ASN1_OBJECT * algorithm;
  ASN1_TYPE * parameter;
};

c_struct X509_val_st {
  ASN1_TIME * notBefore;
  ASN1_TIME * notAfter;
};

c_typedef struct X509_val_st X509_VAL;

c_fwd struct X509_sig_st;

c_typedef struct X509_sig_st X509_SIG;

c_fwd struct stack_st_X509_NAME_ENTRY;

c_fwd struct stack_st_X509_EXTENSION;

c_fwd struct stack_st_X509_ATTRIBUTE;

c_fwd struct x509_cert_aux_st;

c_typedef struct x509_cert_aux_st X509_CERT_AUX;

c_fwd struct x509_cinf_st;

c_typedef struct x509_cinf_st X509_CINF;

c_fwd struct X509_crl_info_st;

c_typedef struct X509_crl_info_st X509_CRL_INFO;

c_proto EVP_PKEY * d2i_PUBKEY_ex(EVP_PKEY * * a, const unsigned char * * pp, long length, OSSL_LIB_CTX * libctx, const char * propq);

c_proto extern void X509_SIG_free(X509_SIG * a);

c_proto extern X509_SIG * d2i_X509_SIG(X509_SIG * * a, const unsigned char * * in, long len);

c_proto void X509_SIG_get0(const X509_SIG * sig, const X509_ALGOR * * palg, const ASN1_OCTET_STRING * * pdigest);

c_proto extern void X509_free(X509 * a);

c_proto extern X509 * d2i_X509(X509 * * a, const unsigned char * * in, long len);

c_proto X509 * X509_new_ex(OSSL_LIB_CTX * libctx, const char * propq);

c_proto extern X509 * d2i_X509_AUX(X509 * * a, const unsigned char * * in, long len);

c_proto extern void X509_CRL_free(X509_CRL * a);

c_proto extern X509_CRL * d2i_X509_CRL(X509_CRL * * a, const unsigned char * * in, long len);

c_proto void OSSL_STACK_OF_X509_free(struct stack_st_X509 * certs);

c_proto extern void PKCS8_PRIV_KEY_INFO_free(PKCS8_PRIV_KEY_INFO * a);

c_proto extern PKCS8_PRIV_KEY_INFO * d2i_PKCS8_PRIV_KEY_INFO(PKCS8_PRIV_KEY_INFO * * a, const unsigned char * * in, long len);

c_proto EVP_PKEY * EVP_PKCS82PKEY_ex(const PKCS8_PRIV_KEY_INFO * p8, OSSL_LIB_CTX * libctx, const char * propq);

c_fwd struct PKCS12_st;

c_typedef struct PKCS12_st PKCS12;

c_proto int PKCS12_mac_present(const PKCS12 * p12);

c_proto unsigned char * PKCS12_pbe_crypt(const X509_ALGOR * algor, const char * pass, int passlen, const unsigned char * in, int inlen, unsigned char * * data, int * datalen, int en_de);

c_proto PKCS12 * PKCS12_init_ex(int mode, OSSL_LIB_CTX * ctx, const char * propq);

c_proto int PKCS12_verify_mac(PKCS12 * p12, const char * pass, int passlen);

c_proto extern void PKCS12_free(PKCS12 * a);

c_proto extern PKCS12 * d2i_PKCS12(PKCS12 * * a, const unsigned char * * in, long len);

c_fwd struct pkcs12_parse_ctx_st;

c_typedef struct pkcs12_parse_ctx_st PKCS12_PARSE_CTX;

c_proto PKCS12_PARSE_CTX * PKCS12_PARSE_CTX_new(void);

c_proto void PKCS12_PARSE_CTX_free(PKCS12_PARSE_CTX * ctx);

c_proto void PKCS12_PARSE_CTX_set_pkey(PKCS12_PARSE_CTX * ctx, EVP_PKEY * * pkey);

c_proto void PKCS12_PARSE_CTX_set_cert(PKCS12_PARSE_CTX * ctx, X509 * * cert);

c_proto void PKCS12_PARSE_CTX_set_ca(PKCS12_PARSE_CTX * ctx, struct stack_st_X509 * * ca);

c_proto void PKCS12_PARSE_CTX_set_skeys(PKCS12_PARSE_CTX * ctx, struct stack_st_EVP_SKEY * * skeys);

c_proto int PKCS12_parse_ex(PKCS12 * p12, const char * pass, PKCS12_PARSE_CTX * ctx, OSSL_LIB_CTX * libctx, const char * propq);

c_proto int OSSL_PROVIDER_available(OSSL_LIB_CTX * arg0, const char * name);

c_proto const char * OSSL_PROVIDER_get0_name(const OSSL_PROVIDER * prov);

c_proto void OSSL_DECODER_CTX_free(OSSL_DECODER_CTX * ctx);

c_proto int OSSL_DECODER_CTX_set_passphrase_cb(OSSL_DECODER_CTX * ctx, OSSL_PASSPHRASE_CALLBACK * cb, void * cbarg);

c_proto int OSSL_DECODER_from_data(OSSL_DECODER_CTX * ctx, const unsigned char * * pdata, size_t * pdata_len);

c_proto OSSL_DECODER_CTX * OSSL_DECODER_CTX_new_for_pkey(EVP_PKEY * * pkey, const char * input_type, const char * input_struct, const char * keytype, int selection, OSSL_LIB_CTX * libctx, const char * propquery);

c_fwd struct ossl_store_ctx_st;

c_typedef struct ossl_store_ctx_st OSSL_STORE_CTX;

c_typedef OSSL_STORE_INFO * (*OSSL_STORE_post_process_info_fn)(OSSL_STORE_INFO *, void *);

c_proto OSSL_STORE_INFO * OSSL_STORE_INFO_new_NAME(char * name);

c_proto int OSSL_STORE_INFO_set0_NAME_description(OSSL_STORE_INFO * info, char * desc);

c_proto OSSL_STORE_INFO * OSSL_STORE_INFO_new_PARAMS(EVP_PKEY * params);

c_proto OSSL_STORE_INFO * OSSL_STORE_INFO_new_PUBKEY(EVP_PKEY * pubkey);

c_proto OSSL_STORE_INFO * OSSL_STORE_INFO_new_PKEY(EVP_PKEY * pkey);

c_proto OSSL_STORE_INFO * OSSL_STORE_INFO_new_CERT(X509 * x509);

c_proto OSSL_STORE_INFO * OSSL_STORE_INFO_new_CRL(X509_CRL * crl);

c_proto OSSL_STORE_INFO * OSSL_STORE_INFO_new_SKEY(EVP_SKEY * skey);

c_proto void OSSL_STORE_INFO_free(OSSL_STORE_INFO * info);

c_proto const OSSL_PROVIDER * OSSL_STORE_LOADER_get0_provider(const OSSL_STORE_LOADER * loader);

c_fwd struct ossl_store_loader_ctx_st;

c_typedef struct ossl_store_loader_ctx_st OSSL_STORE_LOADER_CTX;

c_typedef OSSL_STORE_LOADER_CTX * (*OSSL_STORE_open_fn)(const OSSL_STORE_LOADER *, const char *, const UI_METHOD *, void *);

c_typedef OSSL_STORE_LOADER_CTX * (*OSSL_STORE_open_ex_fn)(const OSSL_STORE_LOADER *, const char *, OSSL_LIB_CTX *, const char *, const UI_METHOD *, void *);

c_typedef OSSL_STORE_LOADER_CTX * (*OSSL_STORE_attach_fn)(const OSSL_STORE_LOADER *, BIO *, OSSL_LIB_CTX *, const char *, const UI_METHOD *, void *);

c_typedef int (*OSSL_STORE_ctrl_fn)(OSSL_STORE_LOADER_CTX *, int, va_list);

c_typedef int (*OSSL_STORE_expect_fn)(OSSL_STORE_LOADER_CTX *, int);

c_typedef int (*OSSL_STORE_find_fn)(OSSL_STORE_LOADER_CTX *, const OSSL_STORE_SEARCH *);

c_typedef OSSL_STORE_INFO * (*OSSL_STORE_load_fn)(OSSL_STORE_LOADER_CTX *, const UI_METHOD *, void *);

c_typedef int (*OSSL_STORE_eof_fn)(OSSL_STORE_LOADER_CTX *);

c_typedef int (*OSSL_STORE_error_fn)(OSSL_STORE_LOADER_CTX *);

c_typedef int (*OSSL_STORE_close_fn)(OSSL_STORE_LOADER_CTX *);

c_proto OSSL_LIB_CTX * ossl_provider_libctx(const OSSL_PROVIDER * prov);

c_enum { is_expl_passphrase = 1, is_pem_password, is_ossl_passphrase, is_ui_method };

c_struct ossl_passphrase_data_st {
  unsigned int type;
  union {
    struct {
      char * passphrase_copy;
      size_t passphrase_len;
    } expl_passphrase;
    struct {
      pem_password_cb * password_cb;
      void * password_cbarg;
    } pem_password;
    struct {
      OSSL_PASSPHRASE_CALLBACK * passphrase_cb;
      void * passphrase_cbarg;
    } ossl_passphrase;
    struct {
      const UI_METHOD * ui_method;
      void * ui_method_data;
    } ui_method;
  } _;
  unsigned int flag_cache_passphrase : 1;
  char * cached_passphrase;
  size_t cached_passphrase_len;
};

c_proto int ossl_pw_get_passphrase(char * pass, size_t pass_size, size_t * pass_len, const OSSL_PARAM * params, int verify, struct ossl_passphrase_data_st * data);

c_proto int ossl_pw_passphrase_callback_dec(char * arg0, size_t arg1, size_t * arg2, const OSSL_PARAM * arg3, void * arg4);

c_proto int ossl_decoder_ctx_get_harderr(const OSSL_DECODER_CTX * ctx);

c_typedef struct {
  _Atomic(int) val;
} CRYPTO_REF_COUNT;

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

c_fwd struct stack_st_OP_CACHE_ELEM;

c_union legacy_pkey_st {
  void * ptr;
  struct rsa_st * rsa;
  struct dsa_st * dsa;
  struct dh_st * dh;
  struct ec_key_st * ec;
  ECX_KEY * ecx;
};

c_struct evp_pkey_st {
  int type;
  int save_type;
  const EVP_PKEY_ASN1_METHOD * ameth;
  union legacy_pkey_st pkey;
  union legacy_pkey_st legacy_cache_pkey;
  CRYPTO_REF_COUNT references;
  CRYPTO_RWLOCK * lock;
  struct stack_st_X509_ATTRIBUTE * attributes;
  int save_parameters;
  CRYPTO_EX_DATA ex_data;
  EVP_KEYMGMT * keymgmt;
  void * keydata;
  size_t dirty_cnt;
  struct stack_st_OP_CACHE_ELEM * operation_cache;
  size_t dirty_cnt_copy;
  struct {
    int bits;
    int security_bits;
    int security_category;
    int size;
  } cache;
};

c_struct evp_skey_st {
  CRYPTO_REF_COUNT references;
  CRYPTO_RWLOCK * lock;
  void * keydata;
  EVP_SKEYMGMT * skeymgmt;
};

c_struct evp_keymgmt_util_try_import_data_st {
  EVP_KEYMGMT * keymgmt;
  void * keydata;
  int selection;
};

c_proto int evp_keymgmt_util_try_import(const OSSL_PARAM * params, void * arg);

c_proto EVP_PKEY * evp_keymgmt_util_make_pkey(EVP_KEYMGMT * keymgmt, void * keydata);

c_proto int evp_keymgmt_util_has(EVP_PKEY * pk, int selection);

c_proto void * evp_keymgmt_load(const EVP_KEYMGMT * keymgmt, const void * objref, size_t objref_sz);

c_proto EVP_KEYMGMT * evp_keymgmt_fetch_from_prov(OSSL_PROVIDER * prov, const char * name, const char * properties);

c_proto EVP_SKEYMGMT * evp_skeymgmt_fetch_from_prov(OSSL_PROVIDER * prov, const char * name, const char * properties);

c_fwd struct stack_st_GENERAL_NAME;

c_typedef struct stack_st_GENERAL_NAME GENERAL_NAMES;

c_fwd struct stack_st_GENERAL_NAMES;

c_struct DIST_POINT_NAME_st {
  int type;
  union {
    GENERAL_NAMES * fullname;
    struct stack_st_X509_NAME_ENTRY * relativename;
  } name;
  X509_NAME * dpname;
};

c_typedef struct DIST_POINT_NAME_st DIST_POINT_NAME;

c_fwd struct stack_st_DIST_POINT;

c_struct AUTHORITY_KEYID_st {
  ASN1_OCTET_STRING * keyid;
  GENERAL_NAMES * issuer;
  ASN1_INTEGER * serial;
};

c_fwd struct stack_st_GENERAL_SUBTREE;

c_struct NAME_CONSTRAINTS_st {
  struct stack_st_GENERAL_SUBTREE * permittedSubtrees;
  struct stack_st_GENERAL_SUBTREE * excludedSubtrees;
};

c_struct ISSUING_DIST_POINT_st {
  DIST_POINT_NAME * distpoint;
  int onlyuser;
  int onlyCA;
  ASN1_BIT_STRING * onlysomereasons;
  int indirectCRL;
  int onlyattr;
};

c_fwd struct stack_st_ASIdOrRange;

c_typedef struct stack_st_ASIdOrRange ASIdOrRanges;

c_struct ASIdentifierChoice_st {
  int type;
  union {
    ASN1_NULL * inherit;
    ASIdOrRanges * asIdsOrRanges;
  } u;
};

c_typedef struct ASIdentifierChoice_st ASIdentifierChoice;

c_struct ASIdentifiers_st {
  ASIdentifierChoice * asnum;
  ASIdentifierChoice * rdi;
};

c_fwd struct stack_st_IPAddressFamily;

c_struct asn1_string_st {
  int length;
  int type;
  unsigned char * data;
  long flags;
};

c_struct evp_pkey_asn1_method_st {
  int pkey_id;
  int pkey_base_id;
  unsigned long pkey_flags;
  char * pem_str;
  char * info;
  int (*pub_decode)(EVP_PKEY *, const X509_PUBKEY *);
  int (*pub_encode)(X509_PUBKEY *, const EVP_PKEY *);
  int (*pub_cmp)(const EVP_PKEY *, const EVP_PKEY *);
  int (*pub_print)(BIO *, const EVP_PKEY *, int, ASN1_PCTX *);
  int (*priv_decode)(EVP_PKEY *, const PKCS8_PRIV_KEY_INFO *);
  int (*priv_encode)(PKCS8_PRIV_KEY_INFO *, const EVP_PKEY *);
  int (*priv_print)(BIO *, const EVP_PKEY *, int, ASN1_PCTX *);
  int (*pkey_size)(const EVP_PKEY *);
  int (*pkey_bits)(const EVP_PKEY *);
  int (*pkey_security_bits)(const EVP_PKEY *);
  int (*param_decode)(EVP_PKEY *, const unsigned char * *, int);
  int (*param_encode)(const EVP_PKEY *, unsigned char * *);
  int (*param_missing)(const EVP_PKEY *);
  int (*param_copy)(EVP_PKEY *, const EVP_PKEY *);
  int (*param_cmp)(const EVP_PKEY *, const EVP_PKEY *);
  int (*param_print)(BIO *, const EVP_PKEY *, int, ASN1_PCTX *);
  int (*sig_print)(BIO *, const X509_ALGOR *, const ASN1_STRING *, int, ASN1_PCTX *);
  void (*pkey_free)(EVP_PKEY *);
  int (*pkey_ctrl)(EVP_PKEY *, int, long, void *);
  int (*old_priv_decode)(EVP_PKEY *, const unsigned char * *, int);
  int (*old_priv_encode)(const EVP_PKEY *, unsigned char * *);
  int (*item_verify)(EVP_MD_CTX *, const ASN1_ITEM *, const void *, const X509_ALGOR *, const ASN1_BIT_STRING *, EVP_PKEY *);
  int (*item_sign)(EVP_MD_CTX *, const ASN1_ITEM *, const void *, X509_ALGOR *, X509_ALGOR *, ASN1_BIT_STRING *);
  int (*siginf_set)(X509_SIG_INFO *, const X509_ALGOR *, const ASN1_STRING *);
  int (*pkey_check)(const EVP_PKEY *);
  int (*pkey_public_check)(const EVP_PKEY *);
  int (*pkey_param_check)(const EVP_PKEY *);
  int (*set_priv_key)(EVP_PKEY *, const unsigned char *, size_t);
  int (*set_pub_key)(EVP_PKEY *, const unsigned char *, size_t);
  int (*get_priv_key)(const EVP_PKEY *, unsigned char *, size_t *);
  int (*get_pub_key)(const EVP_PKEY *, unsigned char *, size_t *);
  size_t (*dirty_cnt)(const EVP_PKEY *);
  int (*export_to)(const EVP_PKEY *, void *, OSSL_FUNC_keymgmt_import_fn *, OSSL_LIB_CTX *, const char *);
  OSSL_CALLBACK * import_from;
  int (*copy)(EVP_PKEY *, EVP_PKEY *);
  int (*priv_decode_ex)(EVP_PKEY *, const PKCS8_PRIV_KEY_INFO *, OSSL_LIB_CTX *, const char *);
};

c_struct asn1_object_st {
  const char * sn;
  const char * ln;
  int nid;
  int length;
  const unsigned char * data;
  int flags;
};

c_struct asn1_pctx_st {
  unsigned long flags;
  unsigned long nm_flags;
  unsigned long cert_flags;
  unsigned long oid_flags;
  unsigned long str_flags;
};

c_struct X509_name_st {
  struct stack_st_X509_NAME_ENTRY * entries;
  int modified;
  BUF_MEM * bytes;
  unsigned char * canon_enc;
  int canon_enclen;
  uint64_t canon_hash;
};

c_struct x509_sig_info_st {
  int mdnid;
  int pknid;
  int secbits;
  uint32_t flags;
};

c_struct X509_crl_info_st {
  ASN1_INTEGER * version;
  X509_ALGOR sig_alg;
  X509_NAME * issuer;
  ASN1_TIME * lastUpdate;
  ASN1_TIME * nextUpdate;
  struct stack_st_X509_REVOKED * revoked;
  struct stack_st_X509_EXTENSION * extensions;
  ASN1_ENCODING enc;
};

c_struct X509_crl_st {
  X509_CRL_INFO crl;
  X509_ALGOR sig_alg;
  ASN1_BIT_STRING signature;
  CRYPTO_REF_COUNT references;
  int flags;
  AUTHORITY_KEYID * akid;
  ISSUING_DIST_POINT * idp;
  int idp_flags;
  int idp_reasons;
  ASN1_INTEGER * crl_number;
  ASN1_INTEGER * base_crl_number;
  struct stack_st_GENERAL_NAMES * issuers;
  unsigned char fingerprint[8];
  const X509_CRL_METHOD * meth;
  void * meth_data;
  CRYPTO_RWLOCK * lock;
  OSSL_LIB_CTX * libctx;
  char * propq;
};

c_struct x509_cert_aux_st {
  struct stack_st_ASN1_OBJECT * trust;
  struct stack_st_ASN1_OBJECT * reject;
  ASN1_UTF8STRING * alias;
  ASN1_OCTET_STRING * keyid;
  struct stack_st_X509_ALGOR * other;
};

c_struct x509_cinf_st {
  ASN1_INTEGER * version;
  ASN1_INTEGER serialNumber;
  X509_ALGOR signature;
  X509_NAME * issuer;
  X509_VAL validity;
  X509_NAME * subject;
  X509_PUBKEY * key;
  ASN1_BIT_STRING * issuerUID;
  ASN1_BIT_STRING * subjectUID;
  struct stack_st_X509_EXTENSION * extensions;
  ASN1_ENCODING enc;
};

c_struct x509_st {
  X509_CINF cert_info;
  X509_ALGOR sig_alg;
  ASN1_BIT_STRING signature;
  CRYPTO_REF_COUNT references;
  CRYPTO_EX_DATA ex_data;
  long ex_pathlen;
  long ex_pcpathlen;
  uint32_t ex_flags;
  uint32_t ex_kusage;
  uint32_t ex_xkusage;
  uint32_t ex_nscert;
  ASN1_OCTET_STRING * skid;
  AUTHORITY_KEYID * akid;
  X509_POLICY_CACHE * policy_cache;
  struct stack_st_DIST_POINT * crldp;
  struct stack_st_GENERAL_NAME * altname;
  NAME_CONSTRAINTS * nc;
  struct stack_st_IPAddressFamily * rfc3779_addr;
  struct ASIdentifiers_st * rfc3779_asid;
  unsigned char fingerprint[8];
  X509_CERT_AUX * aux;
  CRYPTO_RWLOCK * lock;
  volatile int ex_cached;
  ASN1_OCTET_STRING * distinguishing_id;
};

c_struct pkcs8_priv_key_info_st {
  ASN1_INTEGER * version;
  X509_ALGOR * pkeyalg;
  ASN1_OCTET_STRING * pkey;
  struct stack_st_X509_ATTRIBUTE * attributes;
  ASN1_OCTET_STRING * kpub;
};

c_struct X509_sig_st {
  X509_ALGOR * algor;
  ASN1_OCTET_STRING * digest;
};

c_proto int ossl_x509_crl_set0_libctx(X509_CRL * x, OSSL_LIB_CTX * libctx, const char * propq);

c_struct ossl_store_info_st {
  int type;
  union {
    void * data;
    struct {
      char * name;
      char * desc;
    } name;
    EVP_PKEY * params;
    EVP_PKEY * pubkey;
    EVP_PKEY * pkey;
    X509 * x509;
    X509_CRL * crl;
    EVP_SKEY * skey;
  } _;
};

c_fwd struct stack_st_OSSL_STORE_INFO;

c_typedef void (*sk_OSSL_STORE_INFO_freefunc)(OSSL_STORE_INFO *);

c_typedef OSSL_STORE_INFO * (*sk_OSSL_STORE_INFO_copyfunc)(const OSSL_STORE_INFO *);

c_fn static inline void sk_OSSL_STORE_INFO_freefunc_thunk(OPENSSL_sk_freefunc freefunc_arg, void * ptr) {
  sk_OSSL_STORE_INFO_freefunc freefunc = (sk_OSSL_STORE_INFO_freefunc)freefunc_arg;
  freefunc((OSSL_STORE_INFO *)ptr);
}

c_fn static inline void * sk_OSSL_STORE_INFO_copyfunc_thunk(OPENSSL_sk_copyfunc copyfunc_arg, const void * ptr) {
  sk_OSSL_STORE_INFO_copyfunc copyfunc = (sk_OSSL_STORE_INFO_copyfunc)copyfunc_arg;
  return (void *)copyfunc((const OSSL_STORE_INFO *)ptr);
}

c_fn static inline int sk_OSSL_STORE_INFO_cmpfunc_thunk(int (*cmp)(const void *, const void *), const void * a, const void * b) {
  int (*realcmp)(const OSSL_STORE_INFO *const *, const OSSL_STORE_INFO *const *) = (int (*)(const OSSL_STORE_INFO *const *, const OSSL_STORE_INFO *const *))(cmp);
  const OSSL_STORE_INFO *const * at = (const OSSL_STORE_INFO *const *)a;
  const OSSL_STORE_INFO *const * bt = (const OSSL_STORE_INFO *const *)b;
  return realcmp(at, bt);
}

c_pp "__attribute__((unused))"
c_fn static inline struct stack_st_OSSL_STORE_INFO * sk_OSSL_STORE_INFO_new_null(void) {
  OPENSSL_STACK * ret = OPENSSL_sk_new_null();
  OPENSSL_sk_freefunc_thunk f_thunk;
  f_thunk = (OPENSSL_sk_freefunc_thunk)sk_OSSL_STORE_INFO_freefunc_thunk;
  OPENSSL_sk_set_cmp_thunks(ret, sk_OSSL_STORE_INFO_cmpfunc_thunk);
  OPENSSL_sk_set_copy_thunks(ret, sk_OSSL_STORE_INFO_copyfunc_thunk);
  return (struct stack_st_OSSL_STORE_INFO *)OPENSSL_sk_set_thunks(ret, f_thunk);
}

c_pp "__attribute__((unused))"
c_fn static inline int sk_OSSL_STORE_INFO_push(struct stack_st_OSSL_STORE_INFO * sk, OSSL_STORE_INFO * ptr) {
  return OPENSSL_sk_push((OPENSSL_STACK *)sk, (const void *)ptr);
}

c_pp "__attribute__((unused))"
c_fn static inline OSSL_STORE_INFO * sk_OSSL_STORE_INFO_shift(struct stack_st_OSSL_STORE_INFO * sk) {
  return (OSSL_STORE_INFO *)OPENSSL_sk_shift((OPENSSL_STACK *)sk);
}

c_pp "__attribute__((unused))"
c_fn static inline void sk_OSSL_STORE_INFO_pop_free(struct stack_st_OSSL_STORE_INFO * sk, sk_OSSL_STORE_INFO_freefunc freefunc) {
  OPENSSL_sk_freefunc_thunk f_thunk;
  f_thunk = (OPENSSL_sk_freefunc_thunk)sk_OSSL_STORE_INFO_freefunc_thunk;
  sk = (struct stack_st_OSSL_STORE_INFO *)OPENSSL_sk_set_thunks((OPENSSL_STACK *)sk, f_thunk);
  OPENSSL_sk_pop_free((OPENSSL_STACK *)sk, (OPENSSL_sk_freefunc)freefunc);
}

c_struct ossl_store_search_st {
  int search_type;
  const X509_NAME * name;
  const ASN1_INTEGER * serial;
  const EVP_MD * digest;
  const unsigned char * string;
  size_t stringlength;
};

c_struct ossl_store_loader_st {
  const char * scheme;
  OSSL_STORE_open_fn open;
  OSSL_STORE_attach_fn attach;
  OSSL_STORE_ctrl_fn ctrl;
  OSSL_STORE_expect_fn expect;
  OSSL_STORE_find_fn find;
  OSSL_STORE_load_fn load;
  OSSL_STORE_eof_fn eof;
  OSSL_STORE_error_fn error;
  OSSL_STORE_close_fn closefn;
  OSSL_STORE_open_ex_fn open_ex;
  OSSL_PROVIDER * prov;
  int scheme_id;
  const char * propdef;
  const char * description;
  int no_store;
  CRYPTO_REF_COUNT refcnt;
  OSSL_FUNC_store_open_fn * p_open;
  OSSL_FUNC_store_attach_fn * p_attach;
  OSSL_FUNC_store_settable_ctx_params_fn * p_settable_ctx_params;
  OSSL_FUNC_store_set_ctx_params_fn * p_set_ctx_params;
  OSSL_FUNC_store_load_fn * p_load;
  OSSL_FUNC_store_eof_fn * p_eof;
  OSSL_FUNC_store_close_fn * p_close;
  OSSL_FUNC_store_export_object_fn * p_export_object;
  OSSL_FUNC_store_delete_fn * p_delete;
  OSSL_FUNC_store_open_ex_fn * p_open_ex;
};

c_struct ossl_store_ctx_st {
  const OSSL_STORE_LOADER * loader;
  OSSL_STORE_LOADER * fetched_loader;
  OSSL_STORE_LOADER_CTX * loader_ctx;
  OSSL_STORE_post_process_info_fn post_process;
  void * post_process_data;
  int expected_type;
  char * properties;
  int loading;
  int error_flag;
  struct stack_st_OSSL_STORE_INFO * cached_info;
  struct ossl_passphrase_data_st pwdata;
};

c_struct ossl_load_result_data_st {
  OSSL_STORE_INFO * v;
  OSSL_STORE_CTX * ctx;
};

c_struct extracted_param_data_st {
  int object_type;
  const char * data_type;
  const char * input_type;
  const char * data_structure;
  const char * utf8_data;
  const void * octet_data;
  size_t octet_data_size;
  const void * ref;
  size_t ref_size;
  const char * desc;
};

c_proto static int try_name(struct extracted_param_data_st * arg0, OSSL_STORE_INFO * * arg1);

c_proto static int try_key(struct extracted_param_data_st * arg0, OSSL_STORE_INFO * * arg1, OSSL_STORE_CTX * arg2, const OSSL_PROVIDER * arg3, OSSL_LIB_CTX * arg4, const char * arg5);

c_proto static int try_cert(struct extracted_param_data_st * arg0, OSSL_STORE_INFO * * arg1, OSSL_LIB_CTX * arg2, const char * arg3);

c_proto static int try_crl(struct extracted_param_data_st * arg0, OSSL_STORE_INFO * * arg1, OSSL_LIB_CTX * arg2, const char * arg3);

c_proto static int try_pkcs12(struct extracted_param_data_st * arg0, OSSL_STORE_INFO * * arg1, OSSL_STORE_CTX * arg2, OSSL_LIB_CTX * arg3, const char * arg4);

c_proto static int try_skey(struct extracted_param_data_st * arg0, OSSL_STORE_INFO * * arg1, const OSSL_PROVIDER * arg2, OSSL_LIB_CTX * arg3, const char * arg4);

c_fn int ossl_store_handle_load_result(const OSSL_PARAM * params, void * arg) {
  struct ossl_load_result_data_st * cbdata = arg;
  OSSL_STORE_INFO * * v = &cbdata->v;
  OSSL_STORE_CTX * ctx = cbdata->ctx;
  const OSSL_PROVIDER * provider = OSSL_STORE_LOADER_get0_provider(ctx->fetched_loader);
  OSSL_LIB_CTX * libctx = ossl_provider_libctx(provider);
  const char * propq = ctx->properties;
  const OSSL_PARAM * p;
  struct extracted_param_data_st helper_data;
  memset(&helper_data, 0, (sizeof((helper_data))));
  helper_data.object_type = 0;
  if ((p = OSSL_PARAM_locate_const(params, "type")) != ((void *)0) && !OSSL_PARAM_get_int(p, &helper_data.object_type))
    return 0;
  p = OSSL_PARAM_locate_const(params, "data-type");
  if (p != ((void *)0) && !OSSL_PARAM_get_utf8_string_ptr(p, &helper_data.data_type))
    return 0;
  p = OSSL_PARAM_locate_const(params, "data");
  if (p != ((void *)0) && !OSSL_PARAM_get_octet_string_ptr(p, &helper_data.octet_data, &helper_data.octet_data_size) && !OSSL_PARAM_get_utf8_string_ptr(p, &helper_data.utf8_data))
    return 0;
  p = OSSL_PARAM_locate_const(params, "data-structure");
  if (p != ((void *)0) && !OSSL_PARAM_get_utf8_string_ptr(p, &helper_data.data_structure))
    return 0;
  p = OSSL_PARAM_locate_const(params, "input-type");
  if (p != ((void *)0) && !OSSL_PARAM_get_utf8_string_ptr(p, &helper_data.input_type))
    return 0;
  p = OSSL_PARAM_locate_const(params, "reference");
  if (p != ((void *)0) && !OSSL_PARAM_get_octet_string_ptr(p, &helper_data.ref, &helper_data.ref_size))
    return 0;
  p = OSSL_PARAM_locate_const(params, "desc");
  if (p != ((void *)0) && !OSSL_PARAM_get_utf8_string_ptr(p, &helper_data.desc))
    return 0;
  ERR_set_mark();
  if (*v == ((void *)0) && !try_name(&helper_data, v))
    goto err;
  ERR_pop_to_mark();
  ERR_set_mark();
  if (*v == ((void *)0) && !try_key(&helper_data, v, ctx, provider, libctx, propq))
    goto err;
  ERR_pop_to_mark();
  ERR_set_mark();
  if (*v == ((void *)0) && !try_cert(&helper_data, v, libctx, propq))
    goto err;
  ERR_pop_to_mark();
  ERR_set_mark();
  if (*v == ((void *)0) && !try_crl(&helper_data, v, libctx, propq))
    goto err;
  ERR_pop_to_mark();
  ERR_set_mark();
  if (*v == ((void *)0) && !try_pkcs12(&helper_data, v, ctx, libctx, propq))
    goto err;
  ERR_pop_to_mark();
  ERR_set_mark();
  if (*v == ((void *)0) && !try_skey(&helper_data, v, provider, libctx, propq))
    goto err;
  ERR_pop_to_mark();
  if (*v == ((void *)0)) {
    const char * hint = "";
    if (!OSSL_PROVIDER_available(libctx, "default"))
      hint = ":maybe need to load the default provider?";
    if (provider != ((void *)0))
      (ERR_new(), ERR_set_debug("crypto/store/store_result.c", 166, __func__), ERR_set_error)(44, (268 | (2 << 18L)), "provider=%s%s", OSSL_PROVIDER_get0_name(provider), hint);
    else
      if (hint[0] != '\x00')
        (ERR_new(), ERR_set_debug("crypto/store/store_result.c", 169, __func__), ERR_set_error)(44, (268 | (2 << 18L)), "%s", hint);
      else
        (ERR_new(), ERR_set_debug("crypto/store/store_result.c", 171, __func__), ERR_set_error)((44), ((268 | (2 << 18L))), ((void *)0));
  }
  return (*v != ((void *)0));
  err:
  ERR_clear_last_mark();
  return 0;
}

c_fn static int try_name(struct extracted_param_data_st * data, OSSL_STORE_INFO * * v) {
  if (data->object_type == 1) {
    char * newname = ((void *)0);
    char * newdesc = ((void *)0);
    if (data->utf8_data == ((void *)0))
      return 0;
    if ((newname = CRYPTO_strdup(data->utf8_data, "crypto/store/store_result.c", 187)) == ((void *)0) || (data->desc != ((void *)0) && (newdesc = CRYPTO_strdup(data->desc, "crypto/store/store_result.c", 189)) == ((void *)0)) || (*v = OSSL_STORE_INFO_new_NAME(newname)) == ((void *)0)) {
      CRYPTO_free(newname, "crypto/store/store_result.c", 191);
      CRYPTO_free(newdesc, "crypto/store/store_result.c", 192);
      return 0;
    }
    OSSL_STORE_INFO_set0_NAME_description(*v, newdesc);
  }
  return 1;
}

c_fn static EVP_PKEY * try_key_ref(struct extracted_param_data_st * data, OSSL_STORE_CTX * ctx, const OSSL_PROVIDER * provider, OSSL_LIB_CTX * libctx, const char * propq) {
  EVP_PKEY * pk = ((void *)0);
  EVP_KEYMGMT * keymgmt = ((void *)0);
  void * keydata = ((void *)0);
  int try_fallback = 2;
  if (data->data_type == ((void *)0))
    return 0;
  keymgmt = EVP_KEYMGMT_fetch(libctx, data->data_type, propq);
  ERR_set_mark();
  while (keymgmt != ((void *)0) && keydata == ((void *)0) && try_fallback.- > 0) {
    if (EVP_KEYMGMT_get0_provider(keymgmt) == provider) {
      try_fallback = 0;
      keydata = evp_keymgmt_load(keymgmt, data->ref, data->ref_size);
    } else {
      struct evp_keymgmt_util_try_import_data_st import_data;
      OSSL_FUNC_store_export_object_fn * export_object = ctx->fetched_loader->p_export_object;
      import_data.keymgmt = keymgmt;
      import_data.keydata = ((void *)0);
      import_data.selection = ((1 | 2) | (4 | 128));
      if (export_object != ((void *)0)) {
        (void)export_object(ctx->loader_ctx, data->ref, data->ref_size, &evp_keymgmt_util_try_import, &import_data);
      }
      keydata = import_data.keydata;
    }
    if (keydata == ((void *)0) && try_fallback > 0) {
      EVP_KEYMGMT_free(keymgmt);
      keymgmt = evp_keymgmt_fetch_from_prov((OSSL_PROVIDER *)provider, data->data_type, propq);
      if (keymgmt != ((void *)0)) {
        ERR_pop_to_mark();
        ERR_set_mark();
      }
    }
  }
  if (keydata != ((void *)0)) {
    ERR_pop_to_mark();
    pk = evp_keymgmt_util_make_pkey(keymgmt, keydata);
  } else {
    ERR_clear_last_mark();
  }
  EVP_KEYMGMT_free(keymgmt);
  return pk;
}

c_fn static EVP_PKEY * try_key_value(struct extracted_param_data_st * data, OSSL_STORE_CTX * ctx, OSSL_PASSPHRASE_CALLBACK * cb, void * cbarg, OSSL_LIB_CTX * libctx, const char * propq, int * harderr) {
  EVP_PKEY * pk = ((void *)0);
  OSSL_DECODER_CTX * decoderctx = ((void *)0);
  const unsigned char * pdata = data->octet_data;
  size_t pdatalen = data->octet_data_size;
  int selection = 0;
  switch (ctx->expected_type) {
  case 0:
    break;
  case 2:
    selection = (4 | 128);
  break;
  case 3:
    selection = 2 | (4 | 128);
  break;
  case 4:
    selection = ((1 | 2) | (4 | 128));
  break;
  default:
    return ((void *)0);
  }
  decoderctx = OSSL_DECODER_CTX_new_for_pkey(&pk, data->input_type, data->data_structure, data->data_type, selection, libctx, propq);
  if (decoderctx == ((void *)0)) {
    *harderr = 1;
    return ((void *)0);
  }
  (void)OSSL_DECODER_CTX_set_passphrase_cb(decoderctx, cb, cbarg);
  (void)OSSL_DECODER_from_data(decoderctx, &pdata, &pdatalen);
  *harderr = ossl_decoder_ctx_get_harderr(decoderctx);
  OSSL_DECODER_CTX_free(decoderctx);
  return pk;
}

c_typedef_fn OSSL_STORE_INFO * store_info_new_fn(EVP_PKEY *);

c_fn static EVP_PKEY * try_key_value_legacy(struct extracted_param_data_st * data, store_info_new_fn * * store_info_new, OSSL_STORE_CTX * ctx, OSSL_PASSPHRASE_CALLBACK * cb, void * cbarg, OSSL_LIB_CTX * libctx, const char * propq) {
  EVP_PKEY * pk = ((void *)0);
  const unsigned char * der = data->octet_data;
  const unsigned char * derp;
  long der_len = (long)data->octet_data_size;
  if (ctx->expected_type == 0 || ctx->expected_type == 3) {
    derp = der;
    pk = d2i_PUBKEY_ex(((void *)0), &derp, der_len, libctx, propq);
    if (pk != ((void *)0))
      *store_info_new = OSSL_STORE_INFO_new_PUBKEY;
  }
  if (pk == ((void *)0) && (ctx->expected_type == 0 || ctx->expected_type == 4)) {
    unsigned char * new_der = ((void *)0);
    X509_SIG * p8 = ((void *)0);
    PKCS8_PRIV_KEY_INFO * p8info = ((void *)0);
    derp = der;
    p8 = d2i_X509_SIG(((void *)0), &derp, der_len);
    if (p8 != ((void *)0)) {
      char pbuf[1024];
      size_t plen = 0;
      if (!cb(pbuf, (sizeof((pbuf))), &plen, ((void *)0), cbarg)) {
        (ERR_new(), ERR_set_debug("crypto/store/store_result.c", 368, __func__), ERR_set_error)((44), (115), ((void *)0));
      } else {
        const X509_ALGOR * alg = ((void *)0);
        const ASN1_OCTET_STRING * oct = ((void *)0);
        int len = 0;
        X509_SIG_get0(p8, &alg, &oct);
        PKCS12_pbe_crypt(alg, pbuf, (int)plen, oct->data, oct->length, &new_der, &len, 0);
        der_len = len;
        der = new_der;
      }
      X509_SIG_free(p8);
    }
    if (der != ((void *)0)) {
      derp = der;
      p8info = d2i_PKCS8_PRIV_KEY_INFO(((void *)0), &derp, der_len);
      if (p8info != ((void *)0)) {
        pk = EVP_PKCS82PKEY_ex(p8info, libctx, propq);
        PKCS8_PRIV_KEY_INFO_free(p8info);
      }
    }
    if (pk != ((void *)0))
      *store_info_new = OSSL_STORE_INFO_new_PKEY;
    CRYPTO_free(new_der, "crypto/store/store_result.c", 407);
  }
  return pk;
}

c_fn static int try_key(struct extracted_param_data_st * data, OSSL_STORE_INFO * * v, OSSL_STORE_CTX * ctx, const OSSL_PROVIDER * provider, OSSL_LIB_CTX * libctx, const char * propq) {
  store_info_new_fn * store_info_new = ((void *)0);
  int harderr = 0;
  if (data->object_type == 0 || data->object_type == 2) {
    EVP_PKEY * pk = ((void *)0);
    if (data->object_type == 2 && data->ref != ((void *)0)) {
      pk = try_key_ref(data, ctx, provider, libctx, propq);
      if (pk == ((void *)0))
        return 0;
    } else
      if (data->octet_data != ((void *)0)) {
        OSSL_PASSPHRASE_CALLBACK * cb = ossl_pw_passphrase_callback_dec;
        void * cbarg = &ctx->pwdata;
        pk = try_key_value(data, ctx, cb, cbarg, libctx, propq, &harderr);
        if (pk == ((void *)0) && harderr == 0)
          pk = try_key_value_legacy(data, &store_info_new, ctx, cb, cbarg, libctx, propq);
      }
    if (pk != ((void *)0)) {
      data->object_type = 2;
      if (store_info_new == ((void *)0)) {
        if (evp_keymgmt_util_has(pk, 1))
          store_info_new = OSSL_STORE_INFO_new_PKEY;
        else
          if (evp_keymgmt_util_has(pk, 2))
            store_info_new = OSSL_STORE_INFO_new_PUBKEY;
          else
            store_info_new = OSSL_STORE_INFO_new_PARAMS;
      }
      *v = store_info_new(pk);
    }
    if (*v == ((void *)0))
      EVP_PKEY_free(pk);
  }
  return harderr == 0;
}

c_fn static int try_cert(struct extracted_param_data_st * data, OSSL_STORE_INFO * * v, OSSL_LIB_CTX * libctx, const char * propq) {
  if (data->object_type == 0 || data->object_type == 3) {
    int ignore_trusted = 1;
    X509 * cert = X509_new_ex(libctx, propq);
    if (cert == ((void *)0))
      return 0;
    if (data->data_type != ((void *)0) && (OPENSSL_strcasecmp(data->data_type, "TRUSTED CERTIFICATE") == 0))
      ignore_trusted = 0;
    if (d2i_X509_AUX(&cert, (const unsigned char * *)&data->octet_data, (long)data->octet_data_size) == ((void *)0) && (!ignore_trusted || d2i_X509(&cert, (const unsigned char * *)&data->octet_data, (long)data->octet_data_size) == ((void *)0))) {
      X509_free(cert);
      cert = ((void *)0);
    }
    if (cert != ((void *)0)) {
      data->object_type = 3;
      *v = OSSL_STORE_INFO_new_CERT(cert);
      if (*v == ((void *)0))
        X509_free(cert);
    }
  }
  return 1;
}

c_fn static int try_crl(struct extracted_param_data_st * data, OSSL_STORE_INFO * * v, OSSL_LIB_CTX * libctx, const char * propq) {
  if (data->object_type == 0 || data->object_type == 4) {
    X509_CRL * crl;
    crl = d2i_X509_CRL(((void *)0), (const unsigned char * *)&data->octet_data, (long)data->octet_data_size);
    if (crl != ((void *)0))
      data->object_type = 4;
    if (crl != ((void *)0) && !ossl_x509_crl_set0_libctx(crl, libctx, propq)) {
      X509_CRL_free(crl);
      crl = ((void *)0);
    }
    if (crl != ((void *)0))
      *v = OSSL_STORE_INFO_new_CRL(crl);
    if (*v == ((void *)0))
      X509_CRL_free(crl);
  }
  return 1;
}

c_fn static int try_pkcs12(struct extracted_param_data_st * data, OSSL_STORE_INFO * * v, OSSL_STORE_CTX * ctx, OSSL_LIB_CTX * libctx, const char * propq) {
  int ok = 1;
  if (data->object_type == 0) {
    PKCS12 * p12 = PKCS12_init_ex(21, libctx, propq);
    if (p12 == ((void *)0))
      return 0;
    p12 = d2i_PKCS12(&p12, (const unsigned char * *)&data->octet_data, (long)data->octet_data_size);
    if (p12 != ((void *)0)) {
      char * pass = ((void *)0);
      char tpass[1025];
      size_t tpass_len;
      EVP_PKEY * pkey = ((void *)0);
      X509 * cert = ((void *)0);
      struct stack_st_X509 * chain = ((void *)0);
      struct stack_st_EVP_SKEY * skeys = ((void *)0);
      PKCS12_PARSE_CTX * pctx = ((void *)0);
      data->object_type = -1;
      ok = 0;
      if (!PKCS12_mac_present(p12) || PKCS12_verify_mac(p12, ((void *)0), 0)) {
        pass = ((void *)0);
      } else
        if (PKCS12_verify_mac(p12, "", 0)) {
          pass = "";
        } else {
          static char prompt_info[26] = "PKCS12 import pass phrase";
          OSSL_PARAM pw_params[2] = { { ((OSSL_PASSPHRASE_PARAM_info)), (4), ((prompt_info)), ((sizeof((prompt_info))) - 1), ((size_t)-1) }, { ((void *)0), 0, ((void *)0), 0, 0 } };
          if (!ossl_pw_get_passphrase(tpass, (sizeof((tpass))) - 1, &tpass_len, pw_params, 0, &ctx->pwdata)) {
            (ERR_new(), ERR_set_debug("crypto/store/store_result.c", 608, __func__), ERR_set_error)((44), (114), ((void *)0));
            goto p12_end;
          }
          pass = tpass;
          pass[tpass_len] = '\x00';
          if (!PKCS12_verify_mac(p12, pass, (int)tpass_len)) {
            (ERR_new(), ERR_set_debug("crypto/store/store_result.c", 618, __func__), ERR_set_error)(44, 113, tpass_len == 0 ? "empty password" : "maybe wrong password");
            goto p12_end;
          }
        }
      if ((pctx = PKCS12_PARSE_CTX_new()) == ((void *)0))
        goto p12_end;
      PKCS12_PARSE_CTX_set_pkey(pctx, &pkey);
      PKCS12_PARSE_CTX_set_cert(pctx, &cert);
      PKCS12_PARSE_CTX_set_ca(pctx, &chain);
      PKCS12_PARSE_CTX_set_skeys(pctx, &skeys);
      if (PKCS12_parse_ex(p12, pass, pctx, libctx, propq)) {
        struct stack_st_OSSL_STORE_INFO * infos = ((void *)0);
        OSSL_STORE_INFO * osi_pkey = ((void *)0);
        OSSL_STORE_INFO * osi_cert = ((void *)0);
        OSSL_STORE_INFO * osi_ca = ((void *)0);
        OSSL_STORE_INFO * osi_skey = ((void *)0);
        ok = 1;
        if ((infos = sk_OSSL_STORE_INFO_new_null()) != ((void *)0)) {
          if (pkey != ((void *)0)) {
            if ((osi_pkey = OSSL_STORE_INFO_new_PKEY(pkey)) != ((void *)0) && (pkey = ((void *)0)) == ((void *)0) && sk_OSSL_STORE_INFO_push(infos, osi_pkey) != 0)
              osi_pkey = ((void *)0);
            else
              ok = 0;
          }
          if (ok && cert != ((void *)0)) {
            if ((osi_cert = OSSL_STORE_INFO_new_CERT(cert)) != ((void *)0) && (cert = ((void *)0)) == ((void *)0) && sk_OSSL_STORE_INFO_push(infos, osi_cert) != 0)
              osi_cert = ((void *)0);
            else
              ok = 0;
          }
          while (ok && OPENSSL_sk_num(ossl_check_const_EVP_SKEY_sk_type(skeys)) > 0) {
            EVP_SKEY * sk = ((EVP_SKEY *)OPENSSL_sk_value(ossl_check_const_EVP_SKEY_sk_type(skeys), (0)));
            if ((osi_skey = OSSL_STORE_INFO_new_SKEY(sk)) != ((void *)0) && ((EVP_SKEY *)OPENSSL_sk_shift(ossl_check_EVP_SKEY_sk_type(skeys))) != ((void *)0) && sk_OSSL_STORE_INFO_push(infos, osi_skey) != 0)
              osi_skey = ((void *)0);
            else
              ok = 0;
          }
          while (ok && OPENSSL_sk_num(ossl_check_const_X509_sk_type(chain)) > 0) {
            X509 * ca = ((X509 *)OPENSSL_sk_value(ossl_check_const_X509_sk_type(chain), (0)));
            if ((osi_ca = OSSL_STORE_INFO_new_CERT(ca)) != ((void *)0) && ((X509 *)OPENSSL_sk_shift(ossl_check_X509_sk_type(chain))) != ((void *)0) && sk_OSSL_STORE_INFO_push(infos, osi_ca) != 0)
              osi_ca = ((void *)0);
            else
              ok = 0;
          }
        }
        EVP_PKEY_free(pkey);
        X509_free(cert);
        OSSL_STACK_OF_X509_free(chain);
        OPENSSL_sk_pop_free(ossl_check_EVP_SKEY_sk_type(skeys), ossl_check_EVP_SKEY_freefunc_type(EVP_SKEY_free));
        OSSL_STORE_INFO_free(osi_pkey);
        OSSL_STORE_INFO_free(osi_cert);
        OSSL_STORE_INFO_free(osi_ca);
        OSSL_STORE_INFO_free(osi_skey);
        if (!ok) {
          sk_OSSL_STORE_INFO_pop_free(infos, OSSL_STORE_INFO_free);
          infos = ((void *)0);
        }
        ctx->cached_info = infos;
      }
      PKCS12_PARSE_CTX_free(pctx);
      p12_end:
      OPENSSL_cleanse(tpass, (sizeof((tpass))));
      PKCS12_free(p12);
    }
    *v = sk_OSSL_STORE_INFO_shift(ctx->cached_info);
  }
  return ok;
}

c_fn static int try_skey(struct extracted_param_data_st * data, OSSL_STORE_INFO * * v, const OSSL_PROVIDER * provider, OSSL_LIB_CTX * libctx, const char * propq) {
  EVP_SKEY * skey = ((void *)0);
  const char * skeymgmt_name = data->data_type == ((void *)0) ? "GENERIC-SECRET" : data->data_type;
  size_t keysize = 0;
  unsigned char * keybytes = ((void *)0);
  if (data->object_type != 5)
    return 0;
  if (data->octet_data != ((void *)0)) {
    keysize = data->octet_data_size;
    keybytes = (unsigned char *)data->octet_data;
    skey = EVP_SKEY_import_raw_key(libctx, skeymgmt_name, keybytes, keysize, propq);
  } else
    if (data->ref != ((void *)0)) {
      EVP_SKEYMGMT * skeymgmt = evp_skeymgmt_fetch_from_prov((OSSL_PROVIDER *)provider, skeymgmt_name, propq);
      OSSL_PARAM params[2];
      if (skeymgmt == ((void *)0))
        return 0;
      keysize = data->ref_size;
      keybytes = (unsigned char *)data->ref;
      params[0] = OSSL_PARAM_construct_octet_ptr(OSSL_OBJECT_PARAM_reference, (void * *)&keybytes, keysize);
      params[1] = OSSL_PARAM_construct_end();
      skey = EVP_SKEY_import_SKEYMGMT(libctx, skeymgmt, (1 | 2), params);
      EVP_SKEYMGMT_free(skeymgmt);
    }
  if (skey != ((void *)0))
    *v = OSSL_STORE_INFO_new_SKEY(skey);
  if (*v == ((void *)0))
    EVP_SKEY_free(skey);
  return 1;
}

c_tu_end sourceTU

end OpenSSL.CryptoStore.StoreResult
