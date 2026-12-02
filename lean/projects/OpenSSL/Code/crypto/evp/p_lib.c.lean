import C99.DSL

set_option maxRecDepth 2000000
set_option maxHeartbeats 0

namespace OpenSSL.CryptoEvp.PLib

open C99

c_tu_begin sourceTU "crypto/evp/p_lib.c"


c_typedef unsigned long size_t;

c_typedef unsigned int __uint32_t;

c_typedef unsigned long __uint64_t;

c_typedef long __off_t;

c_typedef long __off64_t;

c_fwd struct _IO_FILE;

c_typedef struct _IO_FILE FILE;

c_fwd struct _IO_marker;

c_fwd struct _IO_codecvt;

c_fwd struct _IO_wide_data;

c_typedef void _IO_lock_t;

c_struct _IO_FILE {
  int _flags;
  char * _IO_read_ptr;
  char * _IO_read_end;
  char * _IO_read_base;
  char * _IO_write_base;
  char * _IO_write_ptr;
  char * _IO_write_end;
  char * _IO_buf_base;
  char * _IO_buf_end;
  char * _IO_save_base;
  char * _IO_backup_base;
  char * _IO_save_end;
  struct _IO_marker * _markers;
  struct _IO_FILE * _chain;
  int _fileno;
  int _flags2 : 24;
  char _short_backupbuf[1];
  __off_t _old_offset;
  unsigned short _cur_column;
  signed char _vtable_offset;
  char _shortbuf[1];
  _IO_lock_t * _lock;
  __off64_t _offset;
  struct _IO_codecvt * _codecvt;
  struct _IO_wide_data * _wide_data;
  struct _IO_FILE * _freeres_list;
  void * _freeres_buf;
  struct _IO_FILE * * _prevchain;
  int _mode;
  int _unused3;
  __uint64_t _total_written;
  char _unused2[8];
};

c_pp "extern void * memset(void *, int, size_t) __attribute__((nothrow, nonnull(1)));"
c_proto extern void * memset(void * __s, int __c, size_t __n);

c_pp "extern int strcmp(const char *, const char *) __attribute__((nothrow, pure, nonnull(1, 2)));"
c_proto extern int strcmp(const char * __s1, const char * __s2);

c_pp "extern unsigned long strlen(const char *) __attribute__((nothrow, pure, nonnull(1)));"
c_proto extern unsigned long strlen(const char * __s);

c_typedef __uint32_t uint32_t;

c_fwd struct stack_st;

c_typedef struct stack_st OPENSSL_STACK;

c_typedef void (*OPENSSL_sk_freefunc)(void *);

c_proto void OPENSSL_sk_pop_free(OPENSSL_STACK * st, OPENSSL_sk_freefunc func);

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

c_fwd struct asn1_pctx_st;

c_typedef struct asn1_pctx_st ASN1_PCTX;

c_fwd struct bio_st;

c_typedef struct bio_st BIO;

c_fwd struct bignum_st;

c_typedef struct bignum_st BIGNUM;

c_fwd struct evp_cipher_st;

c_typedef struct evp_cipher_st EVP_CIPHER;

c_fwd struct evp_md_st;

c_typedef struct evp_md_st EVP_MD;

c_fwd struct evp_md_ctx_st;

c_typedef struct evp_md_ctx_st EVP_MD_CTX;

c_fwd struct evp_pkey_st;

c_typedef struct evp_pkey_st EVP_PKEY;

c_fwd struct evp_pkey_asn1_method_st;

c_typedef struct evp_pkey_asn1_method_st EVP_PKEY_ASN1_METHOD;

c_fwd struct evp_pkey_ctx_st;

c_typedef struct evp_pkey_ctx_st EVP_PKEY_CTX;

c_fwd struct evp_keymgmt_st;

c_typedef struct evp_keymgmt_st EVP_KEYMGMT;

c_fwd struct evp_keyexch_st;

c_typedef struct evp_keyexch_st EVP_KEYEXCH;

c_fwd struct evp_signature_st;

c_typedef struct evp_signature_st EVP_SIGNATURE;

c_fwd struct evp_asym_cipher_st;

c_typedef struct evp_asym_cipher_st EVP_ASYM_CIPHER;

c_fwd struct evp_kem_st;

c_typedef struct evp_kem_st EVP_KEM;

c_fwd struct dh_st;

c_typedef struct dh_st DH;

c_fwd struct dsa_st;

c_typedef struct dsa_st DSA;

c_fwd struct rsa_st;

c_fwd struct ec_key_st;

c_typedef struct ec_key_st EC_KEY;

c_fwd struct X509_algor_st;

c_typedef struct X509_algor_st X509_ALGOR;

c_fwd struct X509_pubkey_st;

c_typedef struct X509_pubkey_st X509_PUBKEY;

c_fwd struct x509_sig_info_st;

c_typedef struct x509_sig_info_st X509_SIG_INFO;

c_fwd struct pkcs8_priv_key_info_st;

c_typedef struct pkcs8_priv_key_info_st PKCS8_PRIV_KEY_INFO;

c_fwd struct engine_st;

c_typedef struct engine_st ENGINE;

c_fwd struct crypto_ex_data_st;

c_typedef struct crypto_ex_data_st CRYPTO_EX_DATA;

c_fwd struct ossl_lib_ctx_st;

c_typedef struct ossl_lib_ctx_st OSSL_LIB_CTX;

c_fwd struct ossl_item_st;

c_typedef struct ossl_item_st OSSL_ITEM;

c_fwd struct ossl_param_st;

c_typedef struct ossl_param_st OSSL_PARAM;

c_fwd struct ossl_encoder_ctx_st;

c_typedef struct ossl_encoder_ctx_st OSSL_ENCODER_CTX;

c_struct ossl_item_st {
  unsigned int id;
  void * ptr;
};

c_struct ossl_param_st {
  const char * key;
  unsigned int data_type;
  void * data;
  size_t data_size;
  size_t return_size;
};

c_typedef_fn int OSSL_CALLBACK(const OSSL_PARAM *, void *);

c_typedef void CRYPTO_RWLOCK;

c_proto CRYPTO_RWLOCK * CRYPTO_THREAD_lock_new(void);

c_proto int CRYPTO_THREAD_read_lock(CRYPTO_RWLOCK * lock);

c_proto int CRYPTO_THREAD_write_lock(CRYPTO_RWLOCK * lock);

c_proto int CRYPTO_THREAD_unlock(CRYPTO_RWLOCK * lock);

c_proto void CRYPTO_THREAD_lock_free(CRYPTO_RWLOCK * lock);

c_proto size_t OPENSSL_strlcpy(char * dst, const char * src, size_t siz);

c_proto int OPENSSL_strcasecmp(const char * s1, const char * s2);

c_fwd struct stack_st_void;

c_struct crypto_ex_data_st {
  OSSL_LIB_CTX * ctx;
  struct stack_st_void * sk;
};

c_fwd struct stack_st_void;

c_proto int CRYPTO_new_ex_data(int class_index, void * obj, CRYPTO_EX_DATA * ad);

c_proto int CRYPTO_dup_ex_data(int class_index, CRYPTO_EX_DATA * to, const CRYPTO_EX_DATA * from);

c_proto void CRYPTO_free_ex_data(int class_index, void * obj, CRYPTO_EX_DATA * ad);

c_proto int CRYPTO_set_ex_data(CRYPTO_EX_DATA * ad, int idx, void * val);

c_proto void * CRYPTO_get_ex_data(const CRYPTO_EX_DATA * ad, int idx);

c_pp "void * CRYPTO_malloc(size_t, const char *, int) __attribute__((malloc));"
c_proto void * CRYPTO_malloc(size_t num, const char * file, int line);

c_pp "void * CRYPTO_zalloc(size_t, const char *, int) __attribute__((malloc));"
c_proto void * CRYPTO_zalloc(size_t num, const char * file, int line);

c_proto void CRYPTO_free(void * ptr, const char * file, int line);

c_proto void CRYPTO_clear_free(void * ptr, size_t num, const char * file, int line);

c_proto void OPENSSL_cleanse(void * ptr, size_t len);

c_fwd struct bio_method_st;

c_typedef struct bio_method_st BIO_METHOD;

c_proto BIO * BIO_new_fp(FILE * stream, int close_flag);

c_proto BIO * BIO_new(const BIO_METHOD * type);

c_proto int BIO_free(BIO * a);

c_proto int BIO_indent(BIO * b, int indent, int max);

c_proto long BIO_ctrl(BIO * bp, int cmd, long larg, void * parg);

c_proto BIO * BIO_push(BIO * b, BIO * append);

c_proto BIO * BIO_pop(BIO * b);

c_proto const BIO_METHOD * BIO_f_prefix(void);

c_proto int BIO_printf(BIO * bio, const char * format, ...);

c_proto int BN_num_bits(const BIGNUM * a);

c_proto int BN_bn2nativepad(const BIGNUM * a, unsigned char * to, int tolen);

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

c_proto void ERR_new(void);

c_proto void ERR_set_debug(const char * file, int line, const char * func);

c_proto void ERR_set_error(int lib, int reason, const char * fmt, ...);

c_proto int ERR_set_mark(void);

c_proto int ERR_pop_to_mark(void);

c_proto int ERR_clear_last_mark(void);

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

c_fwd struct ossl_namemap_st;

c_typedef struct ossl_namemap_st OSSL_NAMEMAP;

c_proto OSSL_NAMEMAP * ossl_namemap_stored(OSSL_LIB_CTX * libctx);

c_proto int ossl_namemap_name2num(const OSSL_NAMEMAP * namemap, const char * name);

c_proto int ossl_namemap_doall_names(const OSSL_NAMEMAP * namemap, int number, void (*fn)(const char *, void *), void * data);

c_proto const char * OBJ_nid2ln(int n);

c_proto const char * OBJ_nid2sn(int n);

c_proto int OBJ_ln2nid(const char * s);

c_proto int OBJ_sn2nid(const char * s);

c_proto const OSSL_PARAM * OSSL_PARAM_locate_const(const OSSL_PARAM * p, const char * key);

c_proto OSSL_PARAM OSSL_PARAM_construct_int(const char * key, int * buf);

c_proto OSSL_PARAM OSSL_PARAM_construct_size_t(const char * key, size_t * buf);

c_proto OSSL_PARAM OSSL_PARAM_construct_BN(const char * key, unsigned char * buf, size_t bsize);

c_proto OSSL_PARAM OSSL_PARAM_construct_utf8_string(const char * key, char * buf, size_t bsize);

c_proto OSSL_PARAM OSSL_PARAM_construct_octet_string(const char * key, void * buf, size_t bsize);

c_proto OSSL_PARAM OSSL_PARAM_construct_octet_ptr(const char * key, void * * buf, size_t bsize);

c_proto OSSL_PARAM OSSL_PARAM_construct_end(void);

c_proto int OSSL_PARAM_get_BN(const OSSL_PARAM * p, BIGNUM * * val);

c_proto int OSSL_PARAM_get_octet_string(const OSSL_PARAM * p, void * * val, size_t max_len, size_t * used_len);

c_proto int OSSL_PARAM_modified(const OSSL_PARAM * p);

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

c_typedef_fn void * OSSL_FUNC_skeymgmt_import_fn(void *, int, const OSSL_PARAM *);

c_typedef_fn void * OSSL_FUNC_keymgmt_new_fn(void *);

c_typedef_fn void * OSSL_FUNC_keymgmt_new_ex_fn(void *, const OSSL_PARAM *);

c_typedef_fn void * OSSL_FUNC_keymgmt_gen_init_fn(void *, int, const OSSL_PARAM *);

c_typedef_fn int OSSL_FUNC_keymgmt_gen_set_template_fn(void *, void *);

c_typedef_fn int OSSL_FUNC_keymgmt_gen_set_params_fn(void *, const OSSL_PARAM *);

c_typedef_fn const OSSL_PARAM * OSSL_FUNC_keymgmt_gen_settable_params_fn(void *, void *);

c_typedef_fn int OSSL_FUNC_keymgmt_gen_get_params_fn(void *, OSSL_PARAM *);

c_typedef_fn const OSSL_PARAM * OSSL_FUNC_keymgmt_gen_gettable_params_fn(void *, void *);

c_typedef_fn void * OSSL_FUNC_keymgmt_gen_fn(void *, OSSL_CALLBACK *, void *);

c_typedef_fn void OSSL_FUNC_keymgmt_gen_cleanup_fn(void *);

c_typedef_fn void * OSSL_FUNC_keymgmt_load_fn(const void *, size_t);

c_typedef_fn void OSSL_FUNC_keymgmt_free_fn(void *);

c_typedef_fn int OSSL_FUNC_keymgmt_get_params_fn(void *, OSSL_PARAM *);

c_typedef_fn const OSSL_PARAM * OSSL_FUNC_keymgmt_gettable_params_fn(void *);

c_typedef_fn int OSSL_FUNC_keymgmt_set_params_fn(void *, const OSSL_PARAM *);

c_typedef_fn const OSSL_PARAM * OSSL_FUNC_keymgmt_settable_params_fn(void *);

c_typedef_fn const char * OSSL_FUNC_keymgmt_query_operation_name_fn(int);

c_typedef_fn int OSSL_FUNC_keymgmt_has_fn(const void *, int);

c_typedef_fn int OSSL_FUNC_keymgmt_validate_fn(const void *, int, int);

c_typedef_fn int OSSL_FUNC_keymgmt_match_fn(const void *, const void *, int);

c_typedef_fn int OSSL_FUNC_keymgmt_import_fn(void *, int, const OSSL_PARAM *);

c_typedef_fn const OSSL_PARAM * OSSL_FUNC_keymgmt_import_types_fn(int);

c_typedef_fn int OSSL_FUNC_keymgmt_export_fn(void *, int, OSSL_CALLBACK *, void *);

c_typedef_fn const OSSL_PARAM * OSSL_FUNC_keymgmt_export_types_fn(int);

c_typedef_fn void * OSSL_FUNC_keymgmt_dup_fn(const void *, int);

c_typedef_fn const OSSL_PARAM * OSSL_FUNC_keymgmt_import_types_ex_fn(void *, int);

c_typedef_fn const OSSL_PARAM * OSSL_FUNC_keymgmt_export_types_ex_fn(void *, int);

c_typedef_fn void * OSSL_FUNC_keyexch_newctx_fn(void *);

c_typedef_fn int OSSL_FUNC_keyexch_init_fn(void *, void *, const OSSL_PARAM *);

c_typedef_fn int OSSL_FUNC_keyexch_derive_fn(void *, unsigned char *, size_t *, size_t);

c_typedef_fn int OSSL_FUNC_keyexch_set_peer_fn(void *, void *);

c_typedef_fn void OSSL_FUNC_keyexch_freectx_fn(void *);

c_typedef_fn void * OSSL_FUNC_keyexch_dupctx_fn(void *);

c_typedef_fn int OSSL_FUNC_keyexch_set_ctx_params_fn(void *, const OSSL_PARAM *);

c_typedef_fn const OSSL_PARAM * OSSL_FUNC_keyexch_settable_ctx_params_fn(void *, void *);

c_typedef_fn int OSSL_FUNC_keyexch_get_ctx_params_fn(void *, OSSL_PARAM *);

c_typedef_fn const OSSL_PARAM * OSSL_FUNC_keyexch_gettable_ctx_params_fn(void *, void *);

c_typedef_fn void * OSSL_FUNC_keyexch_derive_skey_fn(void *, const char *, void *, OSSL_FUNC_skeymgmt_import_fn *, size_t, const OSSL_PARAM *);

c_typedef_fn void * OSSL_FUNC_signature_newctx_fn(void *, const char *);

c_typedef_fn int OSSL_FUNC_signature_sign_init_fn(void *, void *, const OSSL_PARAM *);

c_typedef_fn int OSSL_FUNC_signature_sign_fn(void *, unsigned char *, size_t *, size_t, const unsigned char *, size_t);

c_typedef_fn int OSSL_FUNC_signature_sign_message_init_fn(void *, void *, const OSSL_PARAM *);

c_typedef_fn int OSSL_FUNC_signature_sign_message_update_fn(void *, const unsigned char *, size_t);

c_typedef_fn int OSSL_FUNC_signature_sign_message_final_fn(void *, unsigned char *, size_t *, size_t);

c_typedef_fn int OSSL_FUNC_signature_verify_init_fn(void *, void *, const OSSL_PARAM *);

c_typedef_fn int OSSL_FUNC_signature_verify_fn(void *, const unsigned char *, size_t, const unsigned char *, size_t);

c_typedef_fn int OSSL_FUNC_signature_verify_message_init_fn(void *, void *, const OSSL_PARAM *);

c_typedef_fn int OSSL_FUNC_signature_verify_message_update_fn(void *, const unsigned char *, size_t);

c_typedef_fn int OSSL_FUNC_signature_verify_message_final_fn(void *);

c_typedef_fn int OSSL_FUNC_signature_verify_recover_init_fn(void *, void *, const OSSL_PARAM *);

c_typedef_fn int OSSL_FUNC_signature_verify_recover_fn(void *, unsigned char *, size_t *, size_t, const unsigned char *, size_t);

c_typedef_fn int OSSL_FUNC_signature_digest_sign_init_fn(void *, const char *, void *, const OSSL_PARAM *);

c_typedef_fn int OSSL_FUNC_signature_digest_sign_update_fn(void *, const unsigned char *, size_t);

c_typedef_fn int OSSL_FUNC_signature_digest_sign_final_fn(void *, unsigned char *, size_t *, size_t);

c_typedef_fn int OSSL_FUNC_signature_digest_sign_fn(void *, unsigned char *, size_t *, size_t, const unsigned char *, size_t);

c_typedef_fn int OSSL_FUNC_signature_digest_verify_init_fn(void *, const char *, void *, const OSSL_PARAM *);

c_typedef_fn int OSSL_FUNC_signature_digest_verify_update_fn(void *, const unsigned char *, size_t);

c_typedef_fn int OSSL_FUNC_signature_digest_verify_final_fn(void *, const unsigned char *, size_t);

c_typedef_fn int OSSL_FUNC_signature_digest_verify_fn(void *, const unsigned char *, size_t, const unsigned char *, size_t);

c_typedef_fn void OSSL_FUNC_signature_freectx_fn(void *);

c_typedef_fn void * OSSL_FUNC_signature_dupctx_fn(void *);

c_typedef_fn int OSSL_FUNC_signature_get_ctx_params_fn(void *, OSSL_PARAM *);

c_typedef_fn const OSSL_PARAM * OSSL_FUNC_signature_gettable_ctx_params_fn(void *, void *);

c_typedef_fn int OSSL_FUNC_signature_set_ctx_params_fn(void *, const OSSL_PARAM *);

c_typedef_fn const OSSL_PARAM * OSSL_FUNC_signature_settable_ctx_params_fn(void *, void *);

c_typedef_fn int OSSL_FUNC_signature_get_ctx_md_params_fn(void *, OSSL_PARAM *);

c_typedef_fn const OSSL_PARAM * OSSL_FUNC_signature_gettable_ctx_md_params_fn(void *);

c_typedef_fn int OSSL_FUNC_signature_set_ctx_md_params_fn(void *, const OSSL_PARAM *);

c_typedef_fn const OSSL_PARAM * OSSL_FUNC_signature_settable_ctx_md_params_fn(void *);

c_typedef_fn const char * * OSSL_FUNC_signature_query_key_types_fn(void);

c_typedef_fn void * OSSL_FUNC_asym_cipher_newctx_fn(void *);

c_typedef_fn int OSSL_FUNC_asym_cipher_encrypt_init_fn(void *, void *, const OSSL_PARAM *);

c_typedef_fn int OSSL_FUNC_asym_cipher_encrypt_fn(void *, unsigned char *, size_t *, size_t, const unsigned char *, size_t);

c_typedef_fn int OSSL_FUNC_asym_cipher_decrypt_init_fn(void *, void *, const OSSL_PARAM *);

c_typedef_fn int OSSL_FUNC_asym_cipher_decrypt_fn(void *, unsigned char *, size_t *, size_t, const unsigned char *, size_t);

c_typedef_fn void OSSL_FUNC_asym_cipher_freectx_fn(void *);

c_typedef_fn void * OSSL_FUNC_asym_cipher_dupctx_fn(void *);

c_typedef_fn int OSSL_FUNC_asym_cipher_get_ctx_params_fn(void *, OSSL_PARAM *);

c_typedef_fn const OSSL_PARAM * OSSL_FUNC_asym_cipher_gettable_ctx_params_fn(void *, void *);

c_typedef_fn int OSSL_FUNC_asym_cipher_set_ctx_params_fn(void *, const OSSL_PARAM *);

c_typedef_fn const OSSL_PARAM * OSSL_FUNC_asym_cipher_settable_ctx_params_fn(void *, void *);

c_typedef_fn void * OSSL_FUNC_kem_newctx_fn(void *);

c_typedef_fn int OSSL_FUNC_kem_encapsulate_init_fn(void *, void *, const OSSL_PARAM *);

c_typedef_fn int OSSL_FUNC_kem_auth_encapsulate_init_fn(void *, void *, void *, const OSSL_PARAM *);

c_typedef_fn int OSSL_FUNC_kem_encapsulate_fn(void *, unsigned char *, size_t *, unsigned char *, size_t *);

c_typedef_fn int OSSL_FUNC_kem_decapsulate_init_fn(void *, void *, const OSSL_PARAM *);

c_typedef_fn int OSSL_FUNC_kem_auth_decapsulate_init_fn(void *, void *, void *, const OSSL_PARAM *);

c_typedef_fn int OSSL_FUNC_kem_decapsulate_fn(void *, unsigned char *, size_t *, const unsigned char *, size_t);

c_typedef_fn void OSSL_FUNC_kem_freectx_fn(void *);

c_typedef_fn void * OSSL_FUNC_kem_dupctx_fn(void *);

c_typedef_fn int OSSL_FUNC_kem_get_ctx_params_fn(void *, OSSL_PARAM *);

c_typedef_fn const OSSL_PARAM * OSSL_FUNC_kem_gettable_ctx_params_fn(void *, void *);

c_typedef_fn int OSSL_FUNC_kem_set_ctx_params_fn(void *, const OSSL_PARAM *);

c_typedef_fn const OSSL_PARAM * OSSL_FUNC_kem_settable_ctx_params_fn(void *, void *);

c_proto const char * EVP_CIPHER_get0_name(const EVP_CIPHER * cipher);

c_proto EVP_MD_CTX * EVP_MD_CTX_new(void);

c_proto void EVP_MD_CTX_free(EVP_MD_CTX * ctx);

c_proto EVP_MD * EVP_MD_fetch(OSSL_LIB_CTX * ctx, const char * algorithm, const char * properties);

c_proto void EVP_MD_free(EVP_MD * md);

c_proto int EVP_DigestSignInit_ex(EVP_MD_CTX * ctx, EVP_PKEY_CTX * * pctx, const char * mdname, OSSL_LIB_CTX * libctx, const char * props, EVP_PKEY * pkey, const OSSL_PARAM * params);

c_proto int EVP_PKEY_type(int type);

c_proto int EVP_PKEY_get_id(const EVP_PKEY * pkey);

c_proto int EVP_PKEY_get_base_id(const EVP_PKEY * pkey);

c_proto int EVP_PKEY_set_type(EVP_PKEY * pkey, int type);

c_proto int EVP_PKEY_set_type_by_keymgmt(EVP_PKEY * pkey, EVP_KEYMGMT * keymgmt);

c_proto extern int EVP_PKEY_assign(EVP_PKEY * pkey, int type, void * key);

c_proto extern const struct ec_key_st * EVP_PKEY_get0_EC_KEY(const EVP_PKEY * pkey);

c_proto EVP_PKEY * EVP_PKEY_new(void);

c_proto void EVP_PKEY_free(EVP_PKEY * pkey);

c_proto int EVP_PKEY_missing_parameters(const EVP_PKEY * pkey);

c_proto int EVP_PKEY_parameters_eq(const EVP_PKEY * a, const EVP_PKEY * b);

c_proto int EVP_PKEY_eq(const EVP_PKEY * a, const EVP_PKEY * b);

c_proto int EVP_PKEY_print_public(BIO * out, const EVP_PKEY * pkey, int indent, ASN1_PCTX * pctx);

c_proto int EVP_PKEY_print_private(BIO * out, const EVP_PKEY * pkey, int indent, ASN1_PCTX * pctx);

c_proto int EVP_PKEY_print_params(BIO * out, const EVP_PKEY * pkey, int indent, ASN1_PCTX * pctx);

c_proto int EVP_PKEY_get_default_digest_nid(EVP_PKEY * pkey, int * pnid);

c_proto int EVP_PKEY_get_default_digest_name(EVP_PKEY * pkey, char * mdname, size_t mdname_sz);

c_proto int EVP_KEYMGMT_up_ref(EVP_KEYMGMT * keymgmt);

c_proto void EVP_KEYMGMT_free(EVP_KEYMGMT * keymgmt);

c_proto const OSSL_PROVIDER * EVP_KEYMGMT_get0_provider(const EVP_KEYMGMT * keymgmt);

c_proto const char * EVP_KEYMGMT_get0_name(const EVP_KEYMGMT * keymgmt);

c_proto int EVP_KEYMGMT_is_a(const EVP_KEYMGMT * keymgmt, const char * name);

c_proto int EVP_KEYMGMT_names_do_all(const EVP_KEYMGMT * keymgmt, void (*fn)(const char *, void *), void * data);

c_proto const OSSL_PARAM * EVP_KEYMGMT_gettable_params(const EVP_KEYMGMT * keymgmt);

c_proto const OSSL_PARAM * EVP_KEYMGMT_settable_params(const EVP_KEYMGMT * keymgmt);

c_proto EVP_PKEY_CTX * EVP_PKEY_CTX_new_from_name(OSSL_LIB_CTX * libctx, const char * name, const char * propquery);

c_proto EVP_PKEY_CTX * EVP_PKEY_CTX_new_from_pkey(OSSL_LIB_CTX * libctx, EVP_PKEY * pkey, const char * propquery);

c_proto void EVP_PKEY_CTX_free(EVP_PKEY_CTX * ctx);

c_proto void EVP_SIGNATURE_free(EVP_SIGNATURE * signature);

c_proto EVP_SIGNATURE * EVP_SIGNATURE_fetch(OSSL_LIB_CTX * ctx, const char * algorithm, const char * properties);

c_typedef_fn int EVP_PKEY_gen_cb(EVP_PKEY_CTX *);

c_proto int EVP_PKEY_fromdata_init(EVP_PKEY_CTX * ctx);

c_proto int EVP_PKEY_fromdata(EVP_PKEY_CTX * ctx, EVP_PKEY * * ppkey, int selection, OSSL_PARAM * param);

c_proto int EVP_PKEY_get_params(const EVP_PKEY * pkey, OSSL_PARAM * params);

c_proto int EVP_PKEY_get_utf8_string_param(const EVP_PKEY * pkey, const char * key_name, char * str, size_t max_buf_sz, size_t * out_sz);

c_proto int EVP_PKEY_get_octet_string_param(const EVP_PKEY * pkey, const char * key_name, unsigned char * buf, size_t max_buf_sz, size_t * out_sz);

c_proto int EVP_PKEY_set_params(EVP_PKEY * pkey, OSSL_PARAM * params);

c_proto int EVP_PKEY_set_octet_string_param(EVP_PKEY * pkey, const char * key_name, const unsigned char * buf, size_t bsize);

c_proto extern void DH_free(DH * dh);

c_proto extern int DH_up_ref(DH * dh);

c_proto extern const BIGNUM * DH_get0_q(const DH * dh);

c_proto extern void DSA_free(DSA * r);

c_proto extern int DSA_up_ref(DSA * r);

c_typedef enum { POINT_CONVERSION_COMPRESSED = 2, POINT_CONVERSION_UNCOMPRESSED = 4, POINT_CONVERSION_HYBRID = 6 } point_conversion_form_t;

c_fwd struct ec_group_st;

c_typedef struct ec_group_st EC_GROUP;

c_proto int EC_GROUP_get_curve_name(const EC_GROUP * group);

c_proto int EC_GROUP_get_field_type(const EC_GROUP * group);

c_proto extern const EC_GROUP * EC_KEY_get0_group(const EC_KEY * key);

c_proto extern point_conversion_form_t EC_KEY_get_conv_form(const EC_KEY * key);

c_proto extern int EC_KEY_can_sign(const EC_KEY * eckey);

c_proto void OSSL_ENCODER_CTX_free(OSSL_ENCODER_CTX * ctx);

c_proto int OSSL_ENCODER_CTX_get_num_encoders(OSSL_ENCODER_CTX * ctx);

c_proto int OSSL_ENCODER_to_bio(OSSL_ENCODER_CTX * ctx, BIO * out);

c_proto OSSL_ENCODER_CTX * OSSL_ENCODER_CTX_new_for_pkey(const EVP_PKEY * pkey, int selection, const char * output_type, const char * output_struct, const char * propquery);

c_global extern const char *const OSSL_PKEY_PARAM_cipher;

c_global extern const char *const OSSL_PKEY_PARAM_ec_field_type;

c_global extern const char *const OSSL_PKEY_PARAM_ec_point_conversion_format;

c_global extern const char *const OSSL_PKEY_PARAM_encoded_public_key;

c_global extern const char *const OSSL_PKEY_PARAM_group_name;

c_global extern const char *const OSSL_PKEY_PARAM_priv_key;

c_global extern const char *const OSSL_PKEY_PARAM_properties;

c_global extern const char *const OSSL_PKEY_PARAM_pub_key;

c_proto const char * OSSL_PROVIDER_get0_name(const OSSL_PROVIDER * prov);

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

c_proto int ossl_ecx_key_up_ref(ECX_KEY * key);

c_struct evp_pkey_ctx_st {
  int operation;
  OSSL_LIB_CTX * libctx;
  char * propquery;
  const char * keytype;
  EVP_KEYMGMT * keymgmt;
  union {
    struct {
      void * genctx;
    } keymgmt;
    struct {
      EVP_KEYEXCH * exchange;
      void * algctx;
    } kex;
    struct {
      EVP_SIGNATURE * signature;
      void * algctx;
    } sig;
    struct {
      EVP_ASYM_CIPHER * cipher;
      void * algctx;
    } ciph;
    struct {
      EVP_KEM * kem;
      void * algctx;
    } encap;
  } op;
  struct {
    char * dist_id_name;
    void * dist_id;
    size_t dist_id_len;
    unsigned int dist_id_set : 1;
  } cached_parameters;
  void * app_data;
  EVP_PKEY_gen_cb * pkey_gencb;
  int * keygen_info;
  int keygen_info_count;
  int legacy_keytype;
  EVP_PKEY * pkey;
  EVP_PKEY * peerkey;
  void * data;
  BIGNUM * rsa_pubexp;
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

c_typedef struct {
  EVP_KEYMGMT * keymgmt;
  void * keydata;
  size_t gen;
  int selection;
} OP_CACHE_ELEM;

c_fwd struct stack_st_OP_CACHE_ELEM;

c_union legacy_pkey_st {
  void * ptr;
  struct rsa_st * rsa;
  struct dsa_st * dsa;
  struct dh_st * dh;
  struct ec_key_st * ec;
  ECX_KEY * ecx;
};

c_fwd struct stack_st_X509_ATTRIBUTE;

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

c_proto void * evp_pkey_export_to_provider(EVP_PKEY * pk, OSSL_LIB_CTX * libctx, EVP_KEYMGMT * * keymgmt, const char * propquery);

c_proto int evp_pkey_copy_downgraded(EVP_PKEY * * dest, const EVP_PKEY * src);

c_proto void * evp_pkey_get_legacy(EVP_PKEY * pk);

c_proto void evp_pkey_free_legacy(EVP_PKEY * x);

c_proto int evp_keymgmt_util_export(const EVP_PKEY * pk, int selection, OSSL_CALLBACK * export_cb, void * export_cbarg);

c_proto void * evp_keymgmt_util_export_to_provider(EVP_PKEY * pk, EVP_KEYMGMT * keymgmt, int selection);

c_proto OP_CACHE_ELEM * evp_keymgmt_util_find_operation_cache(EVP_PKEY * pk, EVP_KEYMGMT * keymgmt, int selection);

c_proto void evp_keymgmt_util_clear_operation_cache(EVP_PKEY * pk);

c_proto int evp_keymgmt_util_cache_keydata(EVP_PKEY * pk, EVP_KEYMGMT * keymgmt, void * keydata, int selection);

c_proto int evp_keymgmt_util_has(EVP_PKEY * pk, int selection);

c_proto int evp_keymgmt_util_match(EVP_PKEY * pk1, EVP_PKEY * pk2, int selection);

c_proto int evp_keymgmt_util_copy(EVP_PKEY * to, EVP_PKEY * from, int selection);

c_proto int evp_keymgmt_util_get_deflt_digest_name(EVP_KEYMGMT * keymgmt, void * keydata, char * mdname, size_t mdname_sz);

c_proto const char * evp_keymgmt_util_query_operation_name(EVP_KEYMGMT * keymgmt, int op_id);

c_proto void * evp_keymgmt_newdata(const EVP_KEYMGMT * keymgmt, const OSSL_PARAM * params);

c_proto void evp_keymgmt_freedata(const EVP_KEYMGMT * keymgmt, void * keyddata);

c_proto int evp_keymgmt_get_params(const EVP_KEYMGMT * keymgmt, void * keydata, OSSL_PARAM * params);

c_proto int evp_keymgmt_set_params(const EVP_KEYMGMT * keymgmt, void * keydata, const OSSL_PARAM * params);

c_proto int evp_keymgmt_match(const EVP_KEYMGMT * keymgmt, const void * keydata1, const void * keydata2, int selection);

c_proto int evp_keymgmt_export(const EVP_KEYMGMT * keymgmt, void * keydata, int selection, OSSL_CALLBACK * param_cb, void * cbarg);

c_proto void * evp_keymgmt_dup(const EVP_KEYMGMT * keymgmt, const void * keydata_from, int selection);

c_proto int evp_pkey_name2type(const char * name);

c_proto int evp_pkey_get_params_to_ctrl(const EVP_PKEY * pkey, OSSL_PARAM * params);

c_proto DH * evp_pkey_get0_DH_int(const EVP_PKEY * pkey);

c_proto const EVP_PKEY_ASN1_METHOD * evp_pkey_asn1_find(int type);

c_proto const EVP_PKEY_ASN1_METHOD * evp_pkey_asn1_find_str(const char * str, int len);

c_proto int ossl_dh_is_named_safe_prime_group(const DH * dh);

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

c_struct X509_algor_st {
  ASN1_OBJECT * algorithm;
  ASN1_TYPE * parameter;
};

c_fwd struct x509_attributes_st;

c_typedef struct x509_attributes_st X509_ATTRIBUTE;

c_fwd struct stack_st_X509_ATTRIBUTE;

c_typedef void (*sk_X509_ATTRIBUTE_freefunc)(X509_ATTRIBUTE *);

c_pp "__attribute__((unused))"
c_fn static inline OPENSSL_STACK * ossl_check_X509_ATTRIBUTE_sk_type(struct stack_st_X509_ATTRIBUTE * sk) {
  return (OPENSSL_STACK *)sk;
}

c_pp "__attribute__((unused))"
c_fn static inline OPENSSL_sk_freefunc ossl_check_X509_ATTRIBUTE_freefunc_type(sk_X509_ATTRIBUTE_freefunc fr) {
  return (OPENSSL_sk_freefunc)fr;
}

c_proto extern void X509_ATTRIBUTE_free(X509_ATTRIBUTE * a);

c_struct x509_sig_info_st {
  int mdnid;
  int pknid;
  int secbits;
  uint32_t flags;
};

c_struct pkcs8_priv_key_info_st {
  ASN1_INTEGER * version;
  X509_ALGOR * pkeyalg;
  ASN1_OCTET_STRING * pkey;
  struct stack_st_X509_ATTRIBUTE * attributes;
  ASN1_OCTET_STRING * kpub;
};

c_proto struct stack_st_X509_ATTRIBUTE * ossl_x509at_dup(const struct stack_st_X509_ATTRIBUTE * x);

c_proto OSSL_LIB_CTX * ossl_provider_libctx(const OSSL_PROVIDER * prov);

c_struct evp_md_ctx_st {
  const EVP_MD * reqdigest;
  const EVP_MD * digest;
  unsigned long flags;
  EVP_PKEY_CTX * pctx;
  void * algctx;
  EVP_MD * fetched_digest;
};

c_struct evp_keymgmt_st {
  int id;
  int name_id;
  int no_store;
  int legacy_alg;
  char * type_name;
  const char * description;
  OSSL_PROVIDER * prov;
  CRYPTO_REF_COUNT refcnt;
  OSSL_FUNC_keymgmt_new_fn * new;
  OSSL_FUNC_keymgmt_new_ex_fn * new_ex;
  OSSL_FUNC_keymgmt_free_fn * free;
  OSSL_FUNC_keymgmt_get_params_fn * get_params;
  OSSL_FUNC_keymgmt_gettable_params_fn * gettable_params;
  OSSL_FUNC_keymgmt_set_params_fn * set_params;
  OSSL_FUNC_keymgmt_settable_params_fn * settable_params;
  OSSL_FUNC_keymgmt_gen_init_fn * gen_init;
  OSSL_FUNC_keymgmt_gen_set_template_fn * gen_set_template;
  OSSL_FUNC_keymgmt_gen_get_params_fn * gen_get_params;
  OSSL_FUNC_keymgmt_gen_gettable_params_fn * gen_gettable_params;
  OSSL_FUNC_keymgmt_gen_set_params_fn * gen_set_params;
  OSSL_FUNC_keymgmt_gen_settable_params_fn * gen_settable_params;
  OSSL_FUNC_keymgmt_gen_fn * gen;
  OSSL_FUNC_keymgmt_gen_cleanup_fn * gen_cleanup;
  OSSL_FUNC_keymgmt_load_fn * load;
  OSSL_FUNC_keymgmt_query_operation_name_fn * query_operation_name;
  OSSL_FUNC_keymgmt_has_fn * has;
  OSSL_FUNC_keymgmt_validate_fn * validate;
  OSSL_FUNC_keymgmt_match_fn * match;
  OSSL_FUNC_keymgmt_import_fn * import;
  OSSL_FUNC_keymgmt_import_types_fn * import_types;
  OSSL_FUNC_keymgmt_import_types_ex_fn * import_types_ex;
  OSSL_FUNC_keymgmt_export_fn * export;
  OSSL_FUNC_keymgmt_export_types_fn * export_types;
  OSSL_FUNC_keymgmt_export_types_ex_fn * export_types_ex;
  OSSL_FUNC_keymgmt_dup_fn * dup;
};

c_struct evp_keyexch_st {
  int name_id;
  int no_store;
  char * type_name;
  const char * description;
  OSSL_PROVIDER * prov;
  CRYPTO_REF_COUNT refcnt;
  OSSL_FUNC_keyexch_newctx_fn * newctx;
  OSSL_FUNC_keyexch_init_fn * init;
  OSSL_FUNC_keyexch_set_peer_fn * set_peer;
  OSSL_FUNC_keyexch_derive_fn * derive;
  OSSL_FUNC_keyexch_freectx_fn * freectx;
  OSSL_FUNC_keyexch_dupctx_fn * dupctx;
  OSSL_FUNC_keyexch_set_ctx_params_fn * set_ctx_params;
  OSSL_FUNC_keyexch_settable_ctx_params_fn * settable_ctx_params;
  OSSL_FUNC_keyexch_get_ctx_params_fn * get_ctx_params;
  OSSL_FUNC_keyexch_gettable_ctx_params_fn * gettable_ctx_params;
  OSSL_FUNC_keyexch_derive_skey_fn * derive_skey;
};

c_struct evp_signature_st {
  int name_id;
  int no_store;
  char * type_name;
  const char * description;
  OSSL_PROVIDER * prov;
  CRYPTO_REF_COUNT refcnt;
  OSSL_FUNC_signature_newctx_fn * newctx;
  OSSL_FUNC_signature_sign_init_fn * sign_init;
  OSSL_FUNC_signature_sign_fn * sign;
  OSSL_FUNC_signature_sign_message_init_fn * sign_message_init;
  OSSL_FUNC_signature_sign_message_update_fn * sign_message_update;
  OSSL_FUNC_signature_sign_message_final_fn * sign_message_final;
  OSSL_FUNC_signature_verify_init_fn * verify_init;
  OSSL_FUNC_signature_verify_fn * verify;
  OSSL_FUNC_signature_verify_message_init_fn * verify_message_init;
  OSSL_FUNC_signature_verify_message_update_fn * verify_message_update;
  OSSL_FUNC_signature_verify_message_final_fn * verify_message_final;
  OSSL_FUNC_signature_verify_recover_init_fn * verify_recover_init;
  OSSL_FUNC_signature_verify_recover_fn * verify_recover;
  OSSL_FUNC_signature_digest_sign_init_fn * digest_sign_init;
  OSSL_FUNC_signature_digest_sign_update_fn * digest_sign_update;
  OSSL_FUNC_signature_digest_sign_final_fn * digest_sign_final;
  OSSL_FUNC_signature_digest_sign_fn * digest_sign;
  OSSL_FUNC_signature_digest_verify_init_fn * digest_verify_init;
  OSSL_FUNC_signature_digest_verify_update_fn * digest_verify_update;
  OSSL_FUNC_signature_digest_verify_final_fn * digest_verify_final;
  OSSL_FUNC_signature_digest_verify_fn * digest_verify;
  OSSL_FUNC_signature_freectx_fn * freectx;
  OSSL_FUNC_signature_dupctx_fn * dupctx;
  OSSL_FUNC_signature_get_ctx_params_fn * get_ctx_params;
  OSSL_FUNC_signature_gettable_ctx_params_fn * gettable_ctx_params;
  OSSL_FUNC_signature_set_ctx_params_fn * set_ctx_params;
  OSSL_FUNC_signature_settable_ctx_params_fn * settable_ctx_params;
  OSSL_FUNC_signature_get_ctx_md_params_fn * get_ctx_md_params;
  OSSL_FUNC_signature_gettable_ctx_md_params_fn * gettable_ctx_md_params;
  OSSL_FUNC_signature_set_ctx_md_params_fn * set_ctx_md_params;
  OSSL_FUNC_signature_settable_ctx_md_params_fn * settable_ctx_md_params;
  OSSL_FUNC_signature_query_key_types_fn * query_key_types;
};

c_struct evp_asym_cipher_st {
  int name_id;
  int no_store;
  char * type_name;
  const char * description;
  OSSL_PROVIDER * prov;
  CRYPTO_REF_COUNT refcnt;
  OSSL_FUNC_asym_cipher_newctx_fn * newctx;
  OSSL_FUNC_asym_cipher_encrypt_init_fn * encrypt_init;
  OSSL_FUNC_asym_cipher_encrypt_fn * encrypt;
  OSSL_FUNC_asym_cipher_decrypt_init_fn * decrypt_init;
  OSSL_FUNC_asym_cipher_decrypt_fn * decrypt;
  OSSL_FUNC_asym_cipher_freectx_fn * freectx;
  OSSL_FUNC_asym_cipher_dupctx_fn * dupctx;
  OSSL_FUNC_asym_cipher_get_ctx_params_fn * get_ctx_params;
  OSSL_FUNC_asym_cipher_gettable_ctx_params_fn * gettable_ctx_params;
  OSSL_FUNC_asym_cipher_set_ctx_params_fn * set_ctx_params;
  OSSL_FUNC_asym_cipher_settable_ctx_params_fn * settable_ctx_params;
};

c_struct evp_kem_st {
  int name_id;
  int no_store;
  char * type_name;
  const char * description;
  OSSL_PROVIDER * prov;
  CRYPTO_REF_COUNT refcnt;
  OSSL_FUNC_kem_newctx_fn * newctx;
  OSSL_FUNC_kem_encapsulate_init_fn * encapsulate_init;
  OSSL_FUNC_kem_encapsulate_fn * encapsulate;
  OSSL_FUNC_kem_decapsulate_init_fn * decapsulate_init;
  OSSL_FUNC_kem_decapsulate_fn * decapsulate;
  OSSL_FUNC_kem_freectx_fn * freectx;
  OSSL_FUNC_kem_dupctx_fn * dupctx;
  OSSL_FUNC_kem_get_ctx_params_fn * get_ctx_params;
  OSSL_FUNC_kem_gettable_ctx_params_fn * gettable_ctx_params;
  OSSL_FUNC_kem_set_ctx_params_fn * set_ctx_params;
  OSSL_FUNC_kem_settable_ctx_params_fn * settable_ctx_params;
  OSSL_FUNC_kem_auth_encapsulate_init_fn * auth_encapsulate_init;
  OSSL_FUNC_kem_auth_decapsulate_init_fn * auth_decapsulate_init;
};

c_proto static int pkey_set_type(EVP_PKEY * pkey, int type, const char * str, int len, EVP_KEYMGMT * keymgmt);

c_proto static void evp_pkey_free_it(EVP_PKEY * key);

c_fn int EVP_PKEY_get_bits(const EVP_PKEY * pkey) {
  int size = 0;
  if (pkey != ((void *)0)) {
    size = pkey->cache.bits;
    if (pkey->ameth != ((void *)0) && pkey->ameth->pkey_bits != ((void *)0))
      size = pkey->ameth->pkey_bits(pkey);
  }
  if (size <= 0) {
    (ERR_new(), ERR_set_debug("crypto/evp/p_lib.c", 70, __func__), ERR_set_error)((6), (166), ((void *)0));
    return 0;
  }
  return size;
}

c_fn int EVP_PKEY_get_security_bits(const EVP_PKEY * pkey) {
  int size = 0;
  if (pkey != ((void *)0)) {
    size = pkey->cache.security_bits;
    if (pkey->ameth != ((void *)0) && pkey->ameth->pkey_security_bits != ((void *)0))
      size = pkey->ameth->pkey_security_bits(pkey);
  }
  if (size <= 0) {
    (ERR_new(), ERR_set_debug("crypto/evp/p_lib.c", 86, __func__), ERR_set_error)((6), (168), ((void *)0));
    return 0;
  }
  return size;
}

c_fn int EVP_PKEY_get_security_category(const EVP_PKEY * pkey) {
  return pkey != ((void *)0) ? pkey->cache.security_category : -1;
}

c_fn int EVP_PKEY_save_parameters(EVP_PKEY * pkey, int mode) {
  if (pkey->type == 116) {
    int ret = pkey->save_parameters;
    if (mode >= 0)
      pkey->save_parameters = mode;
    return ret;
  }
  if (pkey->type == 408) {
    int ret = pkey->save_parameters;
    if (mode >= 0)
      pkey->save_parameters = mode;
    return ret;
  }
  return 0;
}

c_fn int EVP_PKEY_set_ex_data(EVP_PKEY * key, int idx, void * arg) {
  return CRYPTO_set_ex_data(&key->ex_data, idx, arg);
}

c_fn void * EVP_PKEY_get_ex_data(const EVP_PKEY * key, int idx) {
  return CRYPTO_get_ex_data(&key->ex_data, idx);
}

c_fn int EVP_PKEY_copy_parameters(EVP_PKEY * to, const EVP_PKEY * from) {
  EVP_PKEY * downgraded_from = ((void *)0);
  int ok = 0;
  if (((to)->type != 0 && (to)->keymgmt == ((void *)0)) && ((from)->keymgmt != ((void *)0))) {
    if (!evp_pkey_copy_downgraded(&downgraded_from, from))
      goto end;
    from = downgraded_from;
  }
  if (((to)->type == 0 && (to)->keymgmt == ((void *)0))) {
    if (((from)->type != 0 && (from)->keymgmt == ((void *)0))) {
      if (EVP_PKEY_set_type(to, from->type) == 0)
        goto end;
    } else {
      if (EVP_PKEY_set_type_by_keymgmt(to, from->keymgmt) == 0)
        goto end;
    }
  } else
    if (((to)->type != 0 && (to)->keymgmt == ((void *)0))) {
      if (to->type != from->type) {
        (ERR_new(), ERR_set_debug("crypto/evp/p_lib.c", 179, __func__), ERR_set_error)((6), (101), ((void *)0));
        goto end;
      }
    }
  if (EVP_PKEY_missing_parameters(from)) {
    (ERR_new(), ERR_set_debug("crypto/evp/p_lib.c", 186, __func__), ERR_set_error)((6), (103), ((void *)0));
    goto end;
  }
  if (!EVP_PKEY_missing_parameters(to)) {
    if (EVP_PKEY_parameters_eq(to, from) == 1)
      ok = 1;
    else
      (ERR_new(), ERR_set_debug("crypto/evp/p_lib.c", 194, __func__), ERR_set_error)((6), (153), ((void *)0));
    goto end;
  }
  if (to->keymgmt != ((void *)0) && from->keymgmt != ((void *)0)) {
    ok = evp_keymgmt_util_copy(to, (EVP_PKEY *)from, 4);
    goto end;
  }
  if (to->keymgmt != ((void *)0) && to->keydata == ((void *)0)) {
    EVP_KEYMGMT * to_keymgmt = to->keymgmt;
    void * from_keydata = evp_pkey_export_to_provider((EVP_PKEY *)from, ((void *)0), &to_keymgmt, ((void *)0));
    if (from_keydata == ((void *)0))
      (ERR_new(), ERR_set_debug("crypto/evp/p_lib.c", 222, __func__), ERR_set_error)((6), (101), ((void *)0));
    else
      ok = (to->keydata = evp_keymgmt_dup(to->keymgmt, from_keydata, 4)) != ((void *)0);
    goto end;
  }
  if (from->ameth != ((void *)0) && from->ameth->param_copy != ((void *)0))
    ok = from->ameth->param_copy(to, from);
  end:
  EVP_PKEY_free(downgraded_from);
  return ok;
}

c_fn int EVP_PKEY_missing_parameters(const EVP_PKEY * pkey) {
  if (pkey != ((void *)0)) {
    if (pkey->keymgmt != ((void *)0))
      return !evp_keymgmt_util_has((EVP_PKEY *)pkey, 4);
    if (pkey->ameth != ((void *)0) && pkey->ameth->param_missing != ((void *)0))
      return pkey->ameth->param_missing(pkey);
  }
  return 0;
}

c_fn static int evp_pkey_cmp_any(const EVP_PKEY * a, const EVP_PKEY * b, int selection) {
  EVP_KEYMGMT * keymgmt1 = ((void *)0);
  EVP_KEYMGMT * keymgmt2 = ((void *)0);
  void * keydata1 = ((void *)0);
  void * keydata2 = ((void *)0);
  void * tmp_keydata = ((void *)0);
  if (!__builtin_expect(!!((((a)->keymgmt != ((void *)0)) || ((b)->keymgmt != ((void *)0))) != 0), 1))
    return -2;
  if (((a)->keymgmt != ((void *)0)) && ((b)->keymgmt != ((void *)0)))
    return evp_keymgmt_util_match((EVP_PKEY *)a, (EVP_PKEY *)b, selection);
  if (((a)->type != 0 && (a)->keymgmt == ((void *)0)) && !EVP_KEYMGMT_is_a(b->keymgmt, OBJ_nid2sn(a->type)))
    return -1;
  if (((b)->type != 0 && (b)->keymgmt == ((void *)0)) && !EVP_KEYMGMT_is_a(a->keymgmt, OBJ_nid2sn(b->type)))
    return -1;
  keymgmt1 = a->keymgmt;
  keydata1 = a->keydata;
  keymgmt2 = b->keymgmt;
  keydata2 = b->keydata;
  if (keymgmt2 != ((void *)0) && keymgmt2->match != ((void *)0)) {
    tmp_keydata = evp_pkey_export_to_provider((EVP_PKEY *)a, ((void *)0), &keymgmt2, ((void *)0));
    if (tmp_keydata != ((void *)0)) {
      keymgmt1 = keymgmt2;
      keydata1 = tmp_keydata;
    }
  }
  if (tmp_keydata == ((void *)0) && keymgmt1 != ((void *)0) && keymgmt1->match != ((void *)0)) {
    tmp_keydata = evp_pkey_export_to_provider((EVP_PKEY *)b, ((void *)0), &keymgmt1, ((void *)0));
    if (tmp_keydata != ((void *)0)) {
      keymgmt2 = keymgmt1;
      keydata2 = tmp_keydata;
    }
  }
  if (keymgmt1 != keymgmt2)
    return -2;
  if (keymgmt1 == ((void *)0))
    return -2;
  return evp_keymgmt_match(keymgmt1, keydata1, keydata2, selection);
}

c_fn int EVP_PKEY_cmp_parameters(const EVP_PKEY * a, const EVP_PKEY * b) {
  return EVP_PKEY_parameters_eq(a, b);
}

c_fn int EVP_PKEY_parameters_eq(const EVP_PKEY * a, const EVP_PKEY * b) {
  if (a->keymgmt != ((void *)0) || b->keymgmt != ((void *)0))
    return evp_pkey_cmp_any(a, b, 4);
  if (a->type != b->type)
    return -1;
  if (a->ameth != ((void *)0) && a->ameth->param_cmp != ((void *)0))
    return a->ameth->param_cmp(a, b);
  return -2;
}

c_fn int EVP_PKEY_cmp(const EVP_PKEY * a, const EVP_PKEY * b) {
  return EVP_PKEY_eq(a, b);
}

c_fn int EVP_PKEY_eq(const EVP_PKEY * a, const EVP_PKEY * b) {
  if (a == b)
    return 1;
  if (a == ((void *)0) || b == ((void *)0))
    return 0;
  if (a->keymgmt != ((void *)0) || b->keymgmt != ((void *)0)) {
    int selection = 4;
    if (evp_keymgmt_util_has((EVP_PKEY *)a, 2) && evp_keymgmt_util_has((EVP_PKEY *)b, 2))
      selection |= 2;
    else
      selection |= (1 | 2);
    return evp_pkey_cmp_any(a, b, selection);
  }
  if (a->type != b->type)
    return -1;
  if (a->ameth != ((void *)0)) {
    int ret;
    if (a->ameth->param_cmp != ((void *)0)) {
      ret = a->ameth->param_cmp(a, b);
      if (ret <= 0)
        return ret;
    }
    if (a->ameth->pub_cmp != ((void *)0))
      return a->ameth->pub_cmp(a, b);
  }
  return -2;
}

c_fn static EVP_PKEY * new_raw_key_int(OSSL_LIB_CTX * libctx, const char * strtype, const char * propq, int nidtype, const unsigned char * key, size_t len, int key_is_priv) {
  EVP_PKEY * pkey = ((void *)0);
  EVP_PKEY_CTX * ctx = ((void *)0);
  int result = 0;
  ctx = EVP_PKEY_CTX_new_from_name(libctx, strtype != ((void *)0) ? strtype : OBJ_nid2sn(nidtype), propq);
  if (ctx == ((void *)0))
    goto err;
  ERR_set_mark();
  if (EVP_PKEY_fromdata_init(ctx) == 1) {
    OSSL_PARAM params[2] = { { ((void *)0), 0, ((void *)0), 0, 0 }, { ((void *)0), 0, ((void *)0), 0, 0 } };
    ERR_clear_last_mark();
    params[0] = OSSL_PARAM_construct_octet_string(key_is_priv ? OSSL_PKEY_PARAM_priv_key : OSSL_PKEY_PARAM_pub_key, (void *)key, len);
    if (EVP_PKEY_fromdata(ctx, &pkey, ((((4 | 128)) | 2) | 1), params) != 1) {
      (ERR_new(), ERR_set_debug("crypto/evp/p_lib.c", 445, __func__), ERR_set_error)((6), (180), ((void *)0));
      goto err;
    }
    EVP_PKEY_CTX_free(ctx);
    return pkey;
  }
  ERR_pop_to_mark();
  pkey = EVP_PKEY_new();
  if (pkey == ((void *)0)) {
    (ERR_new(), ERR_set_debug("crypto/evp/p_lib.c", 460, __func__), ERR_set_error)((6), ((6 | (2 << 18L))), ((void *)0));
    goto err;
  }
  if (!pkey_set_type(pkey, nidtype, strtype, -1, ((void *)0))) {
    goto err;
  }
  if (!__builtin_expect(!!((pkey->ameth != ((void *)0)) != 0), 1))
    goto err;
  if (key_is_priv) {
    if (pkey->ameth->set_priv_key == ((void *)0)) {
      (ERR_new(), ERR_set_debug("crypto/evp/p_lib.c", 474, __func__), ERR_set_error)((6), (150), ((void *)0));
      goto err;
    }
    if (!pkey->ameth->set_priv_key(pkey, key, len)) {
      (ERR_new(), ERR_set_debug("crypto/evp/p_lib.c", 479, __func__), ERR_set_error)((6), (180), ((void *)0));
      goto err;
    }
  } else {
    if (pkey->ameth->set_pub_key == ((void *)0)) {
      (ERR_new(), ERR_set_debug("crypto/evp/p_lib.c", 484, __func__), ERR_set_error)((6), (150), ((void *)0));
      goto err;
    }
    if (!pkey->ameth->set_pub_key(pkey, key, len)) {
      (ERR_new(), ERR_set_debug("crypto/evp/p_lib.c", 489, __func__), ERR_set_error)((6), (180), ((void *)0));
      goto err;
    }
  }
  result = 1;
  err:
  if (!result) {
    EVP_PKEY_free(pkey);
    pkey = ((void *)0);
  }
  EVP_PKEY_CTX_free(ctx);
  return pkey;
}

c_fn EVP_PKEY * EVP_PKEY_new_raw_private_key_ex(OSSL_LIB_CTX * libctx, const char * keytype, const char * propq, const unsigned char * priv, size_t len) {
  return new_raw_key_int(libctx, keytype, propq, 0, priv, len, 1);
}

c_fn EVP_PKEY * EVP_PKEY_new_raw_private_key(int type, ENGINE * e, const unsigned char * priv, size_t len) {
  if (!__builtin_expect(!!((e == ((void *)0)) != 0), 1))
    return ((void *)0);
  return new_raw_key_int(((void *)0), ((void *)0), ((void *)0), type, priv, len, 1);
}

c_fn EVP_PKEY * EVP_PKEY_new_raw_public_key_ex(OSSL_LIB_CTX * libctx, const char * keytype, const char * propq, const unsigned char * pub, size_t len) {
  return new_raw_key_int(libctx, keytype, propq, 0, pub, len, 0);
}

c_fn EVP_PKEY * EVP_PKEY_new_raw_public_key(int type, ENGINE * e, const unsigned char * pub, size_t len) {
  if (!__builtin_expect(!!((e == ((void *)0)) != 0), 1))
    return ((void *)0);
  return new_raw_key_int(((void *)0), ((void *)0), ((void *)0), type, pub, len, 0);
}

c_struct raw_key_details_st {
  unsigned char * * key;
  size_t * len;
  int selection;
};

c_proto static int get_raw_key_details(const OSSL_PARAM * arg0, void * arg1);

c_fn static int get_raw_key_details(const OSSL_PARAM * params, void * arg) {
  const OSSL_PARAM * p = ((void *)0);
  struct raw_key_details_st * raw_key = arg;
  if (raw_key->selection == 1) {
    if ((p = OSSL_PARAM_locate_const(params, "priv")) != ((void *)0))
      return OSSL_PARAM_get_octet_string(p, (void * *)raw_key->key, raw_key->key == ((void *)0) ? 0 : *raw_key->len, raw_key->len);
  } else
    if (raw_key->selection == 2) {
      if ((p = OSSL_PARAM_locate_const(params, "pub")) != ((void *)0))
        return OSSL_PARAM_get_octet_string(p, (void * *)raw_key->key, raw_key->key == ((void *)0) ? 0 : *raw_key->len, raw_key->len);
    }
  return 0;
}

c_fn int EVP_PKEY_get_raw_private_key(const EVP_PKEY * pkey, unsigned char * priv, size_t * len) {
  if (pkey->keymgmt != ((void *)0)) {
    struct raw_key_details_st raw_key;
    raw_key.key = priv == ((void *)0) ? ((void *)0) : &priv;
    raw_key.len = len;
    raw_key.selection = 1;
    return evp_keymgmt_util_export(pkey, 1, get_raw_key_details, &raw_key);
  }
  if (pkey->ameth == ((void *)0)) {
    (ERR_new(), ERR_set_debug("crypto/evp/p_lib.c", 583, __func__), ERR_set_error)((6), (150), ((void *)0));
    return 0;
  }
  if (pkey->ameth->get_priv_key == ((void *)0)) {
    (ERR_new(), ERR_set_debug("crypto/evp/p_lib.c", 588, __func__), ERR_set_error)((6), (150), ((void *)0));
    return 0;
  }
  if (!pkey->ameth->get_priv_key(pkey, priv, len)) {
    (ERR_new(), ERR_set_debug("crypto/evp/p_lib.c", 593, __func__), ERR_set_error)((6), (182), ((void *)0));
    return 0;
  }
  return 1;
}

c_fn int EVP_PKEY_get_raw_public_key(const EVP_PKEY * pkey, unsigned char * pub, size_t * len) {
  if (pkey->keymgmt != ((void *)0)) {
    struct raw_key_details_st raw_key;
    raw_key.key = pub == ((void *)0) ? ((void *)0) : &pub;
    raw_key.len = len;
    raw_key.selection = 2;
    return evp_keymgmt_util_export(pkey, 2, get_raw_key_details, &raw_key);
  }
  if (pkey->ameth == ((void *)0)) {
    (ERR_new(), ERR_set_debug("crypto/evp/p_lib.c", 615, __func__), ERR_set_error)((6), (150), ((void *)0));
    return 0;
  }
  if (pkey->ameth->get_pub_key == ((void *)0)) {
    (ERR_new(), ERR_set_debug("crypto/evp/p_lib.c", 620, __func__), ERR_set_error)((6), (150), ((void *)0));
    return 0;
  }
  if (!pkey->ameth->get_pub_key(pkey, pub, len)) {
    (ERR_new(), ERR_set_debug("crypto/evp/p_lib.c", 625, __func__), ERR_set_error)((6), (182), ((void *)0));
    return 0;
  }
  return 1;
}

c_fn static EVP_PKEY * new_cmac_key_int(const unsigned char * priv, size_t len, const char * cipher_name, const EVP_CIPHER * cipher, OSSL_LIB_CTX * libctx, const char * propq) {
  OSSL_PARAM params[5];
  OSSL_PARAM * p = params;
  EVP_PKEY * pkey = ((void *)0);
  EVP_PKEY_CTX * ctx;
  if (cipher != ((void *)0))
    cipher_name = EVP_CIPHER_get0_name(cipher);
  if (cipher_name == ((void *)0)) {
    (ERR_new(), ERR_set_debug("crypto/evp/p_lib.c", 647, __func__), ERR_set_error)((6), (180), ((void *)0));
    return ((void *)0);
  }
  ctx = EVP_PKEY_CTX_new_from_name(libctx, "CMAC", propq);
  if (ctx == ((void *)0))
    goto err;
  if (EVP_PKEY_fromdata_init(ctx) <= 0) {
    (ERR_new(), ERR_set_debug("crypto/evp/p_lib.c", 656, __func__), ERR_set_error)((6), (180), ((void *)0));
    goto err;
  }
  *p++ = OSSL_PARAM_construct_octet_string(OSSL_PKEY_PARAM_priv_key, (void *)priv, len);
  *p++ = OSSL_PARAM_construct_utf8_string(OSSL_PKEY_PARAM_cipher, (char *)cipher_name, 0);
  if (propq != ((void *)0))
    *p++ = OSSL_PARAM_construct_utf8_string(OSSL_PKEY_PARAM_properties, (char *)propq, 0);
  *p = OSSL_PARAM_construct_end();
  if (EVP_PKEY_fromdata(ctx, &pkey, ((((4 | 128)) | 2) | 1), params) <= 0) {
    (ERR_new(), ERR_set_debug("crypto/evp/p_lib.c", 670, __func__), ERR_set_error)((6), (180), ((void *)0));
    goto err;
  }
  err:
  EVP_PKEY_CTX_free(ctx);
  return pkey;
}

c_fn EVP_PKEY * EVP_PKEY_new_CMAC_key(ENGINE * e, const unsigned char * priv, size_t len, const EVP_CIPHER * cipher) {
  if (!__builtin_expect(!!((e == ((void *)0)) != 0), 1))
    return ((void *)0);
  return new_cmac_key_int(priv, len, ((void *)0), cipher, ((void *)0), ((void *)0));
}

c_fn int EVP_PKEY_set_type(EVP_PKEY * pkey, int type) {
  return pkey_set_type(pkey, type, ((void *)0), -1, ((void *)0));
}

c_fn int EVP_PKEY_set_type_str(EVP_PKEY * pkey, const char * str, int len) {
  return pkey_set_type(pkey, 0, str, len, ((void *)0));
}

c_fn int EVP_PKEY_assign(EVP_PKEY * pkey, int type, void * key) {
  int pktype;
  pktype = EVP_PKEY_type(type);
  if ((key != ((void *)0)) && (pktype == 408 || pktype == 1172)) {
    const EC_GROUP * group = EC_KEY_get0_group(key);
    if (group != ((void *)0)) {
      int curve = EC_GROUP_get_curve_name(group);
      if (curve == 1172 && pktype == 408)
        type = 1172;
      else
        if (curve != 1172 && pktype == 1172)
          type = 408;
    }
  }
  if (pkey == ((void *)0) || !EVP_PKEY_set_type(pkey, type))
    return 0;
  pkey->pkey.ptr = key;
  return (key != ((void *)0));
}

c_fn void * EVP_PKEY_get0(const EVP_PKEY * pkey) {
  if (pkey == ((void *)0))
    return ((void *)0);
  if (!((pkey)->keymgmt != ((void *)0)))
    return pkey->pkey.ptr;
  return ((void *)0);
}

c_fn const unsigned char * EVP_PKEY_get0_hmac(const EVP_PKEY * pkey, size_t * len) {
  const ASN1_OCTET_STRING * os = ((void *)0);
  if (pkey->type != 855) {
    (ERR_new(), ERR_set_debug("crypto/evp/p_lib.c", 751, __func__), ERR_set_error)((6), (174), ((void *)0));
    return ((void *)0);
  }
  os = evp_pkey_get_legacy((EVP_PKEY *)pkey);
  if (os != ((void *)0)) {
    *len = os->length;
    return os->data;
  }
  return ((void *)0);
}

c_fn const unsigned char * EVP_PKEY_get0_poly1305(const EVP_PKEY * pkey, size_t * len) {
  const ASN1_OCTET_STRING * os = ((void *)0);
  if (pkey->type != 1061) {
    (ERR_new(), ERR_set_debug("crypto/evp/p_lib.c", 767, __func__), ERR_set_error)((6), (164), ((void *)0));
    return ((void *)0);
  }
  os = evp_pkey_get_legacy((EVP_PKEY *)pkey);
  if (os != ((void *)0)) {
    *len = os->length;
    return os->data;
  }
  return ((void *)0);
}

c_fn const unsigned char * EVP_PKEY_get0_siphash(const EVP_PKEY * pkey, size_t * len) {
  const ASN1_OCTET_STRING * os = ((void *)0);
  if (pkey->type != 1062) {
    (ERR_new(), ERR_set_debug("crypto/evp/p_lib.c", 785, __func__), ERR_set_error)((6), (175), ((void *)0));
    return ((void *)0);
  }
  os = evp_pkey_get_legacy((EVP_PKEY *)pkey);
  if (os != ((void *)0)) {
    *len = os->length;
    return os->data;
  }
  return ((void *)0);
}

c_fn static DSA * evp_pkey_get0_DSA_int(const EVP_PKEY * pkey) {
  if (pkey->type != 116) {
    (ERR_new(), ERR_set_debug("crypto/evp/p_lib.c", 801, __func__), ERR_set_error)((6), (129), ((void *)0));
    return ((void *)0);
  }
  return evp_pkey_get_legacy((EVP_PKEY *)pkey);
}

c_fn const struct dsa_st * EVP_PKEY_get0_DSA(const EVP_PKEY * pkey) {
  return evp_pkey_get0_DSA_int(pkey);
}

c_fn int EVP_PKEY_set1_DSA(EVP_PKEY * pkey, DSA * key) {
  int ret;
  if (!DSA_up_ref(key))
    return 0;
  ret = EVP_PKEY_assign((pkey), 116, (key));
  if (!ret)
    DSA_free(key);
  return ret;
}

c_fn struct dsa_st * EVP_PKEY_get1_DSA(EVP_PKEY * pkey) {
  DSA * ret = evp_pkey_get0_DSA_int(pkey);
  if (ret != ((void *)0) && !DSA_up_ref(ret))
    return ((void *)0);
  return ret;
}

c_fn static const ECX_KEY * evp_pkey_get0_ECX_KEY(const EVP_PKEY * pkey, int type) {
  if (EVP_PKEY_get_base_id(pkey) != type) {
    (ERR_new(), ERR_set_debug("crypto/evp/p_lib.c", 841, __func__), ERR_set_error)((6), (219), ((void *)0));
    return ((void *)0);
  }
  return evp_pkey_get_legacy((EVP_PKEY *)pkey);
}

c_fn static ECX_KEY * evp_pkey_get1_ECX_KEY(EVP_PKEY * pkey, int type) {
  ECX_KEY * ret = (ECX_KEY *)evp_pkey_get0_ECX_KEY(pkey, type);
  if (ret != ((void *)0) && !ossl_ecx_key_up_ref(ret))
    ret = ((void *)0);
  return ret;
}

c_fn ECX_KEY * ossl_evp_pkey_get1_X25519(EVP_PKEY * pkey) {
  return evp_pkey_get1_ECX_KEY(pkey, 1034);
}

c_fn ECX_KEY * ossl_evp_pkey_get1_X448(EVP_PKEY * pkey) {
  return evp_pkey_get1_ECX_KEY(pkey, 1035);
}

c_fn ECX_KEY * ossl_evp_pkey_get1_ED25519(EVP_PKEY * pkey) {
  return evp_pkey_get1_ECX_KEY(pkey, 1087);
}

c_fn ECX_KEY * ossl_evp_pkey_get1_ED448(EVP_PKEY * pkey) {
  return evp_pkey_get1_ECX_KEY(pkey, 1088);
}

c_fn int EVP_PKEY_set1_DH(EVP_PKEY * pkey, DH * dhkey) {
  int ret;
  int type;
  if (ossl_dh_is_named_safe_prime_group(dhkey))
    type = 28;
  else
    type = DH_get0_q(dhkey) == ((void *)0) ? 28 : 920;
  if (!DH_up_ref(dhkey))
    return 0;
  ret = EVP_PKEY_assign(pkey, type, dhkey);
  if (!ret)
    DH_free(dhkey);
  return ret;
}

c_fn DH * evp_pkey_get0_DH_int(const EVP_PKEY * pkey) {
  if (pkey->type != 28 && pkey->type != 920) {
    (ERR_new(), ERR_set_debug("crypto/evp/p_lib.c", 912, __func__), ERR_set_error)((6), (128), ((void *)0));
    return ((void *)0);
  }
  return evp_pkey_get_legacy((EVP_PKEY *)pkey);
}

c_fn const struct dh_st * EVP_PKEY_get0_DH(const EVP_PKEY * pkey) {
  return evp_pkey_get0_DH_int(pkey);
}

c_fn struct dh_st * EVP_PKEY_get1_DH(EVP_PKEY * pkey) {
  DH * ret = evp_pkey_get0_DH_int(pkey);
  if (ret != ((void *)0) && !DH_up_ref(ret))
    ret = ((void *)0);
  return ret;
}

c_fn int EVP_PKEY_get_id(const EVP_PKEY * pkey) {
  return pkey->type;
}

c_fn int EVP_PKEY_get_base_id(const EVP_PKEY * pkey) {
  return EVP_PKEY_type(pkey->type);
}

c_global static const OSSL_ITEM standard_name2type[12] = {
  { 6, "RSA" }, { 912, "RSA-PSS" }, { 408, "EC" }, { 1087, "ED25519" }, { 1088, "ED448" }, { 1034, "X25519" }, { 1035, "X448" }, { 1172, "SM2" },
  { 28, "DH" }, { 920, "X9.42 DH" }, { 920, "DHX" }, { 116, "DSA" }
};

c_fn int evp_pkey_name2type(const char * name) {
  int type;
  size_t i;
  for (i = 0; i < ((sizeof((standard_name2type))) / (sizeof(((standard_name2type)[0])))); i++) {
    if (OPENSSL_strcasecmp(name, standard_name2type[i].ptr) == 0)
      return (int)standard_name2type[i].id;
  }
  if ((type = EVP_PKEY_type(OBJ_sn2nid(name))) != 0)
    return type;
  return EVP_PKEY_type(OBJ_ln2nid(name));
}

c_fn const char * evp_pkey_type2name(int type) {
  size_t i;
  for (i = 0; i < ((sizeof((standard_name2type))) / (sizeof(((standard_name2type)[0])))); i++) {
    if (type == (int)standard_name2type[i].id)
      return standard_name2type[i].ptr;
  }
  return OBJ_nid2sn(type);
}

c_fn int EVP_PKEY_is_a(const EVP_PKEY * pkey, const char * name) {
  if (pkey == ((void *)0))
    return 0;
  if (pkey->keymgmt == ((void *)0))
    return pkey->type == evp_pkey_name2type(name);
  return EVP_KEYMGMT_is_a(pkey->keymgmt, name);
}

c_fn int EVP_PKEY_type_names_do_all(const EVP_PKEY * pkey, void (*fn)(const char *, void *), void * data) {
  if (!((pkey)->type != 0 || (pkey)->keymgmt != ((void *)0)))
    return 0;
  if (!((pkey)->keymgmt != ((void *)0))) {
    const char * name = OBJ_nid2sn(EVP_PKEY_get_id(pkey));
    fn(name, data);
    return 1;
  }
  return EVP_KEYMGMT_names_do_all(pkey->keymgmt, fn, data);
}

c_fn int EVP_PKEY_can_sign(const EVP_PKEY * pkey) {
  if (pkey->keymgmt == ((void *)0)) {
    switch (EVP_PKEY_get_base_id(pkey)) {
    case 6:
    case 912:
      return 1;
    case 116:
      return 1;
    case 1087:
    case 1088:
      return 1;
    case 408:
      return EC_KEY_can_sign(pkey->pkey.ec);
    default:
      break;
    }
  } else {
    const OSSL_PROVIDER * prov = EVP_KEYMGMT_get0_provider(pkey->keymgmt);
    OSSL_LIB_CTX * libctx = ossl_provider_libctx(prov);
    EVP_SIGNATURE * sig;
    const char * name;
    name = evp_keymgmt_util_query_operation_name(pkey->keymgmt, 12);
    sig = EVP_SIGNATURE_fetch(libctx, name, ((void *)0));
    if (sig != ((void *)0)) {
      EVP_SIGNATURE_free(sig);
      return 1;
    }
  }
  return 0;
}

c_fn static int print_reset_indent(BIO * * out, int pop_f_prefix, long saved_indent) {
  BIO_ctrl((*out), 80, (saved_indent), ((void *)0));
  if (pop_f_prefix) {
    BIO * next = BIO_pop(*out);
    BIO_free(*out);
    *out = next;
  }
  return 1;
}

c_fn static int print_set_indent(BIO * * out, int * pop_f_prefix, long * saved_indent, long indent) {
  *pop_f_prefix = 0;
  *saved_indent = 0;
  if (indent > 0) {
    long i = BIO_ctrl((*out), 81, 0, ((void *)0));
    *saved_indent = (i < 0 ? 0 : i);
    if (BIO_ctrl((*out), 80, (indent), ((void *)0)) <= 0) {
      BIO * prefbio = BIO_new(BIO_f_prefix());
      if (prefbio == ((void *)0))
        return 0;
      *out = BIO_push(prefbio, *out);
      *pop_f_prefix = 1;
    }
    if (BIO_ctrl((*out), 80, (indent), ((void *)0)) <= 0) {
      print_reset_indent(out, *pop_f_prefix, *saved_indent);
      return 0;
    }
  }
  return 1;
}

c_fn static int unsup_alg(BIO * out, const EVP_PKEY * pkey, int indent, const char * kstr) {
  return BIO_indent(out, indent, 128) && BIO_printf(out, "%s algorithm \"%s\" unsupported\x0a", kstr, OBJ_nid2ln(pkey->type)) > 0;
}

c_fn static int print_pkey(const EVP_PKEY * pkey, BIO * out, int indent, int selection, const char * propquery, int (*legacy_print)(BIO *, const EVP_PKEY *, int, ASN1_PCTX *), ASN1_PCTX * legacy_pctx) {
  int pop_f_prefix;
  long saved_indent;
  OSSL_ENCODER_CTX * ctx = ((void *)0);
  int ret = -2;
  if (!print_set_indent(&out, &pop_f_prefix, &saved_indent, indent))
    return 0;
  ctx = OSSL_ENCODER_CTX_new_for_pkey(pkey, selection, "TEXT", ((void *)0), propquery);
  if (OSSL_ENCODER_CTX_get_num_encoders(ctx) != 0)
    ret = OSSL_ENCODER_to_bio(ctx, out);
  OSSL_ENCODER_CTX_free(ctx);
  if (ret != -2)
    goto end;
  if (legacy_print != ((void *)0))
    ret = legacy_print(out, pkey, 0, legacy_pctx);
  else
    ret = unsup_alg(out, pkey, 0, "Public Key");
  end:
  print_reset_indent(&out, pop_f_prefix, saved_indent);
  return ret;
}

c_fn int EVP_PKEY_print_public(BIO * out, const EVP_PKEY * pkey, int indent, ASN1_PCTX * pctx) {
  return print_pkey(pkey, out, indent, (((4 | 128)) | 2), ((void *)0), (pkey->ameth != ((void *)0) ? pkey->ameth->pub_print : ((void *)0)), pctx);
}

c_fn int EVP_PKEY_print_private(BIO * out, const EVP_PKEY * pkey, int indent, ASN1_PCTX * pctx) {
  return print_pkey(pkey, out, indent, (((4 | 128)) | 1), ((void *)0), (pkey->ameth != ((void *)0) ? pkey->ameth->priv_print : ((void *)0)), pctx);
}

c_fn int EVP_PKEY_print_params(BIO * out, const EVP_PKEY * pkey, int indent, ASN1_PCTX * pctx) {
  return print_pkey(pkey, out, indent, ((4 | 128)), ((void *)0), (pkey->ameth != ((void *)0) ? pkey->ameth->param_print : ((void *)0)), pctx);
}

c_fn int EVP_PKEY_print_public_fp(FILE * fp, const EVP_PKEY * pkey, int indent, ASN1_PCTX * pctx) {
  int ret;
  BIO * b = BIO_new_fp(fp, 0);
  if (b == ((void *)0))
    return 0;
  ret = EVP_PKEY_print_public(b, pkey, indent, pctx);
  BIO_free(b);
  return ret;
}

c_fn int EVP_PKEY_print_private_fp(FILE * fp, const EVP_PKEY * pkey, int indent, ASN1_PCTX * pctx) {
  int ret;
  BIO * b = BIO_new_fp(fp, 0);
  if (b == ((void *)0))
    return 0;
  ret = EVP_PKEY_print_private(b, pkey, indent, pctx);
  BIO_free(b);
  return ret;
}

c_fn int EVP_PKEY_print_params_fp(FILE * fp, const EVP_PKEY * pkey, int indent, ASN1_PCTX * pctx) {
  int ret;
  BIO * b = BIO_new_fp(fp, 0);
  if (b == ((void *)0))
    return 0;
  ret = EVP_PKEY_print_params(b, pkey, indent, pctx);
  BIO_free(b);
  return ret;
}

c_fn static void mdname2nid(const char * mdname, void * data) {
  int * nid = (int *)data;
  if (*nid != 0)
    return;
  *nid = OBJ_sn2nid(mdname);
  if (*nid == 0)
    *nid = OBJ_ln2nid(mdname);
}

c_fn static int legacy_asn1_ctrl_to_param(EVP_PKEY * pkey, int op, int arg1, void * arg2) {
  if (pkey->keymgmt == ((void *)0))
    return 0;
  switch (op) {
  case 3:
    {
      char mdname[80] = "";
      int rv = EVP_PKEY_get_default_digest_name(pkey, mdname, (sizeof((mdname))));
      if (rv > 0) {
        int mdnum;
        OSSL_LIB_CTX * libctx = ossl_provider_libctx(pkey->keymgmt->prov);
        EVP_MD * md;
        OSSL_NAMEMAP * namemap;
        int nid = 0;
        (void)ERR_set_mark();
        md = EVP_MD_fetch(libctx, mdname, ((void *)0));
        (void)ERR_pop_to_mark();
        namemap = ossl_namemap_stored(libctx);
        EVP_MD_free(md);
        mdnum = ossl_namemap_name2num(namemap, mdname);
        if (mdnum == 0)
          return 0;
        if (!ossl_namemap_doall_names(namemap, mdnum, mdname2nid, &nid))
          return 0;
        *(int *)arg2 = nid;
      }
      return rv;
    }
  default:
    return -2;
  }
}

c_fn static int evp_pkey_asn1_ctrl(EVP_PKEY * pkey, int op, int arg1, void * arg2) {
  if (pkey->ameth == ((void *)0))
    return legacy_asn1_ctrl_to_param(pkey, op, arg1, arg2);
  if (pkey->ameth->pkey_ctrl == ((void *)0))
    return -2;
  return pkey->ameth->pkey_ctrl(pkey, op, arg1, arg2);
}

c_fn int EVP_PKEY_get_default_digest_nid(EVP_PKEY * pkey, int * pnid) {
  if (pkey == ((void *)0))
    return 0;
  return evp_pkey_asn1_ctrl(pkey, 3, 0, pnid);
}

c_fn int EVP_PKEY_get_default_digest_name(EVP_PKEY * pkey, char * mdname, size_t mdname_sz) {
  if (pkey->ameth == ((void *)0))
    return evp_keymgmt_util_get_deflt_digest_name(pkey->keymgmt, pkey->keydata, mdname, mdname_sz);
  {
    int nid = 0;
    int rv = EVP_PKEY_get_default_digest_nid(pkey, &nid);
    const char * name = rv > 0 ? OBJ_nid2sn(nid) : ((void *)0);
    if (rv > 0)
      OPENSSL_strlcpy(mdname, name, mdname_sz);
    return rv;
  }
}

c_fn int EVP_PKEY_get_group_name(const EVP_PKEY * pkey, char * gname, size_t gname_sz, size_t * gname_len) {
  return EVP_PKEY_get_utf8_string_param(pkey, OSSL_PKEY_PARAM_group_name, gname, gname_sz, gname_len);
}

c_fn int EVP_PKEY_digestsign_supports_digest(EVP_PKEY * pkey, OSSL_LIB_CTX * libctx, const char * name, const char * propq) {
  int rv;
  EVP_MD_CTX * ctx = ((void *)0);
  if ((ctx = EVP_MD_CTX_new()) == ((void *)0))
    return -1;
  ERR_set_mark();
  rv = EVP_DigestSignInit_ex(ctx, ((void *)0), name, libctx, propq, pkey, ((void *)0));
  ERR_pop_to_mark();
  EVP_MD_CTX_free(ctx);
  return rv;
}

c_fn int EVP_PKEY_set1_encoded_public_key(EVP_PKEY * pkey, const unsigned char * pub, size_t publen) {
  if (pkey == ((void *)0))
    return 0;
  if (((pkey)->keymgmt != ((void *)0)))
    return EVP_PKEY_set_octet_string_param(pkey, OSSL_PKEY_PARAM_encoded_public_key, (unsigned char *)pub, publen);
  if (publen > 2147483647)
    return 0;
  if (evp_pkey_asn1_ctrl(pkey, 9, (int)publen, (void *)pub) <= 0)
    return 0;
  return 1;
}

c_fn size_t EVP_PKEY_get1_encoded_public_key(EVP_PKEY * pkey, unsigned char * * ppub) {
  if (pkey == ((void *)0))
    return 0;
  if (((pkey)->keymgmt != ((void *)0))) {
    size_t return_size = ((size_t)-1);
    unsigned char * buf;
    EVP_PKEY_get_octet_string_param(pkey, OSSL_PKEY_PARAM_encoded_public_key, ((void *)0), 0, &return_size);
    if (return_size == ((size_t)-1))
      return 0;
    *ppub = ((void *)0);
    buf = CRYPTO_malloc(return_size, "crypto/evp/p_lib.c", 1374);
    if (buf == ((void *)0))
      return 0;
    if (!EVP_PKEY_get_octet_string_param(pkey, OSSL_PKEY_PARAM_encoded_public_key, buf, return_size, ((void *)0))) {
      CRYPTO_free(buf, "crypto/evp/p_lib.c", 1381);
      return 0;
    }
    *ppub = buf;
    return return_size;
  }
  {
    int rv = evp_pkey_asn1_ctrl(pkey, 10, 0, ppub);
    if (rv <= 0)
      return 0;
    return rv;
  }
}

c_fn EVP_PKEY * EVP_PKEY_new(void) {
  EVP_PKEY * ret = CRYPTO_zalloc((sizeof((*ret))), "crypto/evp/p_lib.c", 1402);
  if (ret == ((void *)0))
    return ((void *)0);
  ret->type = 0;
  ret->save_type = 0;
  if (!CRYPTO_NEW_REF(&ret->references, 1))
    goto err;
  ret->lock = CRYPTO_THREAD_lock_new();
  if (ret->lock == ((void *)0)) {
    (ERR_new(), ERR_set_debug("crypto/evp/p_lib.c", 1415, __func__), ERR_set_error)((6), ((15 | (2 << 18L))), ((void *)0));
    goto err;
  }
  ret->save_parameters = 1;
  if (!CRYPTO_new_ex_data(17, ret, &ret->ex_data)) {
    (ERR_new(), ERR_set_debug("crypto/evp/p_lib.c", 1422, __func__), ERR_set_error)((6), ((15 | (2 << 18L))), ((void *)0));
    goto err;
  }
  return ret;
  err:
  CRYPTO_FREE_REF(&ret->references);
  CRYPTO_THREAD_lock_free(ret->lock);
  CRYPTO_free(ret, "crypto/evp/p_lib.c", 1431);
  return ((void *)0);
}

c_fn static int pkey_set_type(EVP_PKEY * pkey, int type, const char * str, int len, EVP_KEYMGMT * keymgmt) {
  const EVP_PKEY_ASN1_METHOD * ameth = ((void *)0);
  if (!__builtin_expect(!!((type == 0 || keymgmt == ((void *)0)) != 0), 1)) {
    (ERR_new(), ERR_set_debug("crypto/evp/p_lib.c", 1460, __func__), ERR_set_error)((6), ((259 | ((1 << 18L) | (2 << 18L)))), ((void *)0));
    return 0;
  }
  if (pkey != ((void *)0)) {
    int free_it = 0;
    free_it = free_it || pkey->pkey.ptr != ((void *)0);
    free_it = free_it || pkey->keydata != ((void *)0);
    if (free_it)
      evp_pkey_free_it(pkey);
    if (pkey->type != 0 && type == pkey->save_type && pkey->ameth != ((void *)0))
      return 1;
  }
  if (str != ((void *)0))
    ameth = evp_pkey_asn1_find_str(str, len);
  else
    if (type != 0)
      ameth = evp_pkey_asn1_find(type);
  {
    int check = 1;
    check = check && ameth == ((void *)0);
    check = check && keymgmt == ((void *)0);
    if (check) {
      (ERR_new(), ERR_set_debug("crypto/evp/p_lib.c", 1499, __func__), ERR_set_error)((6), (156), ((void *)0));
      return 0;
    }
  }
  if (pkey != ((void *)0)) {
    if (keymgmt != ((void *)0) && !EVP_KEYMGMT_up_ref(keymgmt)) {
      (ERR_new(), ERR_set_debug("crypto/evp/p_lib.c", 1505, __func__), ERR_set_error)((6), ((259 | ((1 << 18L) | (2 << 18L)))), ((void *)0));
      return 0;
    }
    pkey->keymgmt = keymgmt;
    pkey->save_type = type;
    pkey->type = type;
    if (keymgmt == ((void *)0))
      pkey->ameth = ameth;
    if (ameth != ((void *)0)) {
      if (type == 0)
        pkey->type = ameth->pkey_id;
    } else {
      pkey->type = -1;
    }
  }
  return 1;
}

c_fn static void find_ameth(const char * name, void * data) {
  const char * * str = data;
  ERR_set_mark();
  if (pkey_set_type(((void *)0), 0, name, (int)strlen(name), ((void *)0))) {
    if (str[0] == ((void *)0))
      str[0] = name;
    else
      if (str[1] == ((void *)0))
        str[1] = name;
  }
  ERR_pop_to_mark();
}

c_fn int EVP_PKEY_set_type_by_keymgmt(EVP_PKEY * pkey, EVP_KEYMGMT * keymgmt) {
  const char * str[2] = { ((void *)0), ((void *)0) };
  if (!EVP_KEYMGMT_names_do_all(keymgmt, find_ameth, &str) || str[1] != ((void *)0)) {
    (ERR_new(), ERR_set_debug("crypto/evp/p_lib.c", 1579, __func__), ERR_set_error)((6), ((259 | ((1 << 18L) | (2 << 18L)))), ((void *)0));
    return 0;
  }
  return pkey_set_type(pkey, 0, str[0], (str[0] == ((void *)0) ? -1 : (int)strlen(str[0])), keymgmt);
}

c_fn int EVP_PKEY_up_ref(EVP_PKEY * pkey) {
  int i;
  if (!CRYPTO_UP_REF(&pkey->references, &i))
    return 0;
  ((void)0);
  ;
  ;
  return ((i > 1) ? 1 : 0);
}

c_fn EVP_PKEY * EVP_PKEY_dup(EVP_PKEY * pkey) {
  EVP_PKEY * dup_pk;
  if (pkey == ((void *)0)) {
    (ERR_new(), ERR_set_debug("crypto/evp/p_lib.c", 1611, __func__), ERR_set_error)((6), ((258 | ((1 << 18L) | (2 << 18L)))), ((void *)0));
    return ((void *)0);
  }
  if ((dup_pk = EVP_PKEY_new()) == ((void *)0))
    return ((void *)0);
  if (((pkey)->type == 0 && (pkey)->keymgmt == ((void *)0)))
    goto done;
  if (((pkey)->keymgmt != ((void *)0))) {
    if (!evp_keymgmt_util_copy(dup_pk, pkey, ((1 | 2) | (4 | 128))))
      goto err;
    goto done;
  }
  if (((pkey)->type != 0 && (pkey)->keymgmt == ((void *)0))) {
    const EVP_PKEY_ASN1_METHOD * ameth = pkey->ameth;
    if (ameth == ((void *)0) || ameth->copy == ((void *)0)) {
      if (pkey->pkey.ptr == ((void *)0) && EVP_PKEY_set_type(dup_pk, pkey->type) != 0)
        goto done;
      (ERR_new(), ERR_set_debug("crypto/evp/p_lib.c", 1639, __func__), ERR_set_error)((6), (224), ((void *)0));
      goto err;
    }
    if (!ameth->copy(dup_pk, pkey))
      goto err;
    goto done;
  }
  goto err;
  done:
  if (!CRYPTO_dup_ex_data(17, &dup_pk->ex_data, &pkey->ex_data))
    goto err;
  if (pkey->attributes != ((void *)0)) {
    if ((dup_pk->attributes = ossl_x509at_dup(pkey->attributes)) == ((void *)0))
      goto err;
  }
  return dup_pk;
  err:
  EVP_PKEY_free(dup_pk);
  return ((void *)0);
}

c_fn void evp_pkey_free_legacy(EVP_PKEY * x) {
  const EVP_PKEY_ASN1_METHOD * ameth = x->ameth;
  if (ameth == ((void *)0) && x->legacy_cache_pkey.ptr != ((void *)0))
    ameth = evp_pkey_asn1_find(x->type);
  if (ameth != ((void *)0)) {
    if (x->legacy_cache_pkey.ptr != ((void *)0)) {
      ((void)(0));
      x->pkey = x->legacy_cache_pkey;
      x->legacy_cache_pkey.ptr = ((void *)0);
    }
    if (ameth->pkey_free != ((void *)0))
      ameth->pkey_free(x);
    x->pkey.ptr = ((void *)0);
  }
}

c_fn static void evp_pkey_free_it(EVP_PKEY * x) {
  evp_keymgmt_util_clear_operation_cache(x);
  evp_pkey_free_legacy(x);
  if (x->keymgmt != ((void *)0)) {
    evp_keymgmt_freedata(x->keymgmt, x->keydata);
    EVP_KEYMGMT_free(x->keymgmt);
    x->keymgmt = ((void *)0);
    x->keydata = ((void *)0);
  }
  x->type = 0;
}

c_fn void EVP_PKEY_free(EVP_PKEY * x) {
  int i;
  if (x == ((void *)0))
    return;
  CRYPTO_DOWN_REF(&x->references, &i);
  ((void)0);
  ;
  if (i > 0)
    return;
  ;
  evp_pkey_free_it(x);
  CRYPTO_free_ex_data(17, x, &x->ex_data);
  CRYPTO_THREAD_lock_free(x->lock);
  CRYPTO_FREE_REF(&x->references);
  OPENSSL_sk_pop_free(ossl_check_X509_ATTRIBUTE_sk_type(x->attributes), ossl_check_X509_ATTRIBUTE_freefunc_type(X509_ATTRIBUTE_free));
  CRYPTO_free(x, "crypto/evp/p_lib.c", 1734);
}

c_fn int EVP_PKEY_get_size(const EVP_PKEY * pkey) {
  int size = 0;
  if (pkey != ((void *)0)) {
    size = pkey->cache.size;
    if (pkey->ameth != ((void *)0) && pkey->ameth->pkey_size != ((void *)0))
      size = pkey->ameth->pkey_size(pkey);
  }
  if (size <= 0) {
    (ERR_new(), ERR_set_debug("crypto/evp/p_lib.c", 1749, __func__), ERR_set_error)((6), (167), ((void *)0));
    return 0;
  }
  return size;
}

c_fn const char * EVP_PKEY_get0_description(const EVP_PKEY * pkey) {
  if (!((pkey)->pkey.ptr != ((void *)0) || (pkey)->keydata != ((void *)0)))
    return ((void *)0);
  if (((pkey)->keymgmt != ((void *)0)) && pkey->keymgmt->description != ((void *)0))
    return pkey->keymgmt->description;
  if (pkey->ameth != ((void *)0))
    return pkey->ameth->info;
  return ((void *)0);
}

c_fn void * evp_pkey_export_to_provider(EVP_PKEY * pk, OSSL_LIB_CTX * libctx, EVP_KEYMGMT * * keymgmt, const char * propquery) {
  EVP_KEYMGMT * allocated_keymgmt = ((void *)0);
  EVP_KEYMGMT * tmp_keymgmt = ((void *)0);
  int selection = ((1 | 2) | (4 | 128));
  void * keydata = ((void *)0);
  int check;
  if (pk == ((void *)0))
    return ((void *)0);
  check = 1;
  check = check && pk->pkey.ptr == ((void *)0);
  check = check && pk->keydata == ((void *)0);
  if (check)
    return ((void *)0);
  if (pk->pkey.ptr != ((void *)0)) {
    if (pk->ameth->dirty_cnt == ((void *)0) || pk->ameth->export_to == ((void *)0))
      return ((void *)0);
  }
  if (keymgmt != ((void *)0)) {
    tmp_keymgmt = *keymgmt;
    *keymgmt = ((void *)0);
  }
  if (tmp_keymgmt == ((void *)0)) {
    EVP_PKEY_CTX * ctx = EVP_PKEY_CTX_new_from_pkey(libctx, pk, propquery);
    if (ctx == ((void *)0))
      goto end;
    allocated_keymgmt = tmp_keymgmt = ctx->keymgmt;
    ctx->keymgmt = ((void *)0);
    EVP_PKEY_CTX_free(ctx);
  }
  if (tmp_keymgmt == ((void *)0))
    goto end;
  if (pk->pkey.ptr != ((void *)0)) {
    OP_CACHE_ELEM * op;
    OSSL_PARAM params[2] = { { ((void *)0), 0, ((void *)0), 0, 0 }, { ((void *)0), 0, ((void *)0), 0, 0 } };
    OSSL_PARAM * p = ((void *)0);
    if (pk->ameth->dirty_cnt(pk) == pk->dirty_cnt_copy) {
      if (!CRYPTO_THREAD_read_lock(pk->lock))
        goto end;
      op = evp_keymgmt_util_find_operation_cache(pk, tmp_keymgmt, selection);
      if (op != ((void *)0) && op->keymgmt != ((void *)0)) {
        keydata = op->keydata;
        CRYPTO_THREAD_unlock(pk->lock);
        goto end;
      }
      CRYPTO_THREAD_unlock(pk->lock);
    }
    if (!EVP_KEYMGMT_is_a(tmp_keymgmt, OBJ_nid2sn(pk->type)))
      goto end;
    if (strcmp(OSSL_PROVIDER_get0_name(EVP_KEYMGMT_get0_provider(tmp_keymgmt)), "default") == 0) {
      params[0] = OSSL_PARAM_construct_octet_ptr("legacy-object", &pk->pkey.ptr, (sizeof((pk->pkey.ptr))));
      p = params;
    } else
      if (propquery != ((void *)0)) {
        params[0] = OSSL_PARAM_construct_utf8_string(OSSL_PKEY_PARAM_properties, (char *)propquery, 0);
        p = params;
      }
    keydata = evp_keymgmt_newdata(tmp_keymgmt, p);
    if (keydata == ((void *)0))
      goto end;
    if (keydata != pk->pkey.ptr && !pk->ameth->export_to(pk, keydata, tmp_keymgmt->import, libctx, propquery)) {
      evp_keymgmt_freedata(tmp_keymgmt, keydata);
      keydata = ((void *)0);
      goto end;
    }
    if (!EVP_KEYMGMT_up_ref(tmp_keymgmt)) {
      evp_keymgmt_freedata(tmp_keymgmt, keydata);
      keydata = ((void *)0);
      goto end;
    }
    if (!CRYPTO_THREAD_write_lock(pk->lock))
      goto end;
    if (pk->ameth->dirty_cnt(pk) != pk->dirty_cnt_copy)
      evp_keymgmt_util_clear_operation_cache(pk);
    EVP_KEYMGMT_free(tmp_keymgmt);
    op = evp_keymgmt_util_find_operation_cache(pk, tmp_keymgmt, selection);
    if (op != ((void *)0) && op->keymgmt != ((void *)0)) {
      void * tmp_keydata = op->keydata;
      CRYPTO_THREAD_unlock(pk->lock);
      evp_keymgmt_freedata(tmp_keymgmt, keydata);
      keydata = tmp_keydata;
      goto end;
    }
    if (!evp_keymgmt_util_cache_keydata(pk, tmp_keymgmt, keydata, selection)) {
      CRYPTO_THREAD_unlock(pk->lock);
      evp_keymgmt_freedata(tmp_keymgmt, keydata);
      keydata = ((void *)0);
      goto end;
    }
    pk->dirty_cnt_copy = pk->ameth->dirty_cnt(pk);
    CRYPTO_THREAD_unlock(pk->lock);
    goto end;
  }
  keydata = evp_keymgmt_util_export_to_provider(pk, tmp_keymgmt, selection);
  end:
  if (keydata == ((void *)0))
    tmp_keymgmt = ((void *)0);
  if (keymgmt != ((void *)0) && tmp_keymgmt != ((void *)0)) {
    *keymgmt = tmp_keymgmt;
    allocated_keymgmt = ((void *)0);
  }
  EVP_KEYMGMT_free(allocated_keymgmt);
  return keydata;
}

c_fn int evp_pkey_copy_downgraded(EVP_PKEY * * dest, const EVP_PKEY * src) {
  EVP_PKEY * allocpkey = ((void *)0);
  if (!__builtin_expect(!!((dest != ((void *)0)) != 0), 1))
    return 0;
  if (((src)->pkey.ptr != ((void *)0) || (src)->keydata != ((void *)0)) && ((src)->keymgmt != ((void *)0))) {
    EVP_KEYMGMT * keymgmt = src->keymgmt;
    void * keydata = src->keydata;
    int type = src->type;
    const char * keytype = ((void *)0);
    keytype = EVP_KEYMGMT_get0_name(keymgmt);
    if (!__builtin_expect(!!((type != 0) != 0), 1)) {
      (ERR_new(), ERR_set_debug("crypto/evp/p_lib.c", 1991, __func__), ERR_set_error)(6, (259 | ((1 << 18L) | (2 << 18L))), "keymgmt key type = %s but legacy type = EVP_PKEY_NONE", keytype);
      return 0;
    }
    if (type != -1)
      keytype = OBJ_nid2sn(type);
    if (*dest == ((void *)0)) {
      allocpkey = *dest = EVP_PKEY_new();
      if (*dest == ((void *)0)) {
        (ERR_new(), ERR_set_debug("crypto/evp/p_lib.c", 2005, __func__), ERR_set_error)((6), ((6 | (2 << 18L))), ((void *)0));
        return 0;
      }
    } else {
      evp_pkey_free_it(*dest);
    }
    if (EVP_PKEY_set_type(*dest, type)) {
      if (keydata == ((void *)0))
        return 1;
      if ((*dest)->ameth->import_from == ((void *)0)) {
        (ERR_new(), ERR_set_debug("crypto/evp/p_lib.c", 2018, __func__), ERR_set_error)(6, 206, "key type = %s", keytype);
      } else {
        OSSL_LIB_CTX * libctx = ossl_provider_libctx(keymgmt->prov);
        EVP_PKEY_CTX * pctx = EVP_PKEY_CTX_new_from_pkey(libctx, *dest, ((void *)0));
        if (pctx == ((void *)0))
          (ERR_new(), ERR_set_debug("crypto/evp/p_lib.c", 2029, __func__), ERR_set_error)((6), ((6 | (2 << 18L))), ((void *)0));
        if (pctx != ((void *)0) && evp_keymgmt_export(keymgmt, keydata, ((1 | 2) | (4 | 128)), (*dest)->ameth->import_from, pctx)) {
          (*dest)->dirty_cnt_copy = (*dest)->ameth->dirty_cnt(*dest);
          EVP_PKEY_CTX_free(pctx);
          return 1;
        }
        EVP_PKEY_CTX_free(pctx);
      }
      (ERR_new(), ERR_set_debug("crypto/evp/p_lib.c", 2045, __func__), ERR_set_error)(6, 205, "key type = %s", keytype);
    }
  }
  if (allocpkey != ((void *)0)) {
    EVP_PKEY_free(allocpkey);
    *dest = ((void *)0);
  }
  return 0;
}

c_fn void * evp_pkey_get_legacy(EVP_PKEY * pk) {
  EVP_PKEY * tmp_copy = ((void *)0);
  void * ret = ((void *)0);
  if (!__builtin_expect(!!((pk != ((void *)0)) != 0), 1))
    return ((void *)0);
  if (!((pk)->pkey.ptr != ((void *)0) || (pk)->keydata != ((void *)0)))
    return ((void *)0);
  if (!((pk)->keymgmt != ((void *)0)))
    return pk->pkey.ptr;
  if (!CRYPTO_THREAD_read_lock(pk->lock))
    return ((void *)0);
  ret = pk->legacy_cache_pkey.ptr;
  if (!CRYPTO_THREAD_unlock(pk->lock))
    return ((void *)0);
  if (ret != ((void *)0))
    return ret;
  if (!evp_pkey_copy_downgraded(&tmp_copy, pk))
    goto err;
  if (!CRYPTO_THREAD_write_lock(pk->lock))
    goto err;
  ret = pk->legacy_cache_pkey.ptr;
  if (ret == ((void *)0)) {
    ret = pk->legacy_cache_pkey.ptr = tmp_copy->pkey.ptr;
    tmp_copy->pkey.ptr = ((void *)0);
  }
  if (!CRYPTO_THREAD_unlock(pk->lock)) {
    ret = ((void *)0);
    goto err;
  }
  err:
  EVP_PKEY_free(tmp_copy);
  return ret;
}

c_fn int EVP_PKEY_get_bn_param(const EVP_PKEY * pkey, const char * key_name, BIGNUM * * bn) {
  int ret = 0;
  OSSL_PARAM params[2];
  unsigned char buffer[2048];
  unsigned char * buf = ((void *)0);
  size_t buf_sz = 0;
  if (key_name == ((void *)0) || bn == ((void *)0))
    return 0;
  memset(buffer, 0, (sizeof((buffer))));
  params[0] = OSSL_PARAM_construct_BN(key_name, buffer, (sizeof((buffer))));
  params[1] = OSSL_PARAM_construct_end();
  if (!EVP_PKEY_get_params(pkey, params)) {
    if (!OSSL_PARAM_modified(params) || params[0].return_size == 0)
      return 0;
    buf_sz = params[0].return_size;
    buf = CRYPTO_zalloc(buf_sz, "crypto/evp/p_lib.c", 2135);
    if (buf == ((void *)0))
      return 0;
    params[0].data = buf;
    params[0].data_size = buf_sz;
    if (!EVP_PKEY_get_params(pkey, params))
      goto err;
  }
  if (!OSSL_PARAM_modified(params))
    goto err;
  ret = OSSL_PARAM_get_BN(params, bn);
  err:
  if (buf != ((void *)0)) {
    if (OSSL_PARAM_modified(params))
      CRYPTO_clear_free(buf, buf_sz, "crypto/evp/p_lib.c", 2151);
    else
      CRYPTO_free(buf, "crypto/evp/p_lib.c", 2153);
  } else
    if (OSSL_PARAM_modified(params)) {
      OPENSSL_cleanse(buffer, params[0].data_size);
    }
  return ret;
}

c_fn int EVP_PKEY_get_octet_string_param(const EVP_PKEY * pkey, const char * key_name, unsigned char * buf, size_t max_buf_sz, size_t * out_len) {
  OSSL_PARAM params[2];
  int ret1 = 0;
  int ret2 = 0;
  if (key_name == ((void *)0))
    return 0;
  params[0] = OSSL_PARAM_construct_octet_string(key_name, buf, max_buf_sz);
  params[1] = OSSL_PARAM_construct_end();
  if ((ret1 = EVP_PKEY_get_params(pkey, params)))
    ret2 = OSSL_PARAM_modified(params);
  if (ret2 && out_len != ((void *)0))
    *out_len = params[0].return_size;
  return ret1 && ret2;
}

c_fn int EVP_PKEY_get_utf8_string_param(const EVP_PKEY * pkey, const char * key_name, char * str, size_t max_buf_sz, size_t * out_len) {
  OSSL_PARAM params[2];
  int ret1 = 0;
  int ret2 = 0;
  if (key_name == ((void *)0))
    return 0;
  params[0] = OSSL_PARAM_construct_utf8_string(key_name, str, max_buf_sz);
  params[1] = OSSL_PARAM_construct_end();
  if ((ret1 = EVP_PKEY_get_params(pkey, params)))
    ret2 = OSSL_PARAM_modified(params);
  if (ret2 && out_len != ((void *)0))
    *out_len = params[0].return_size;
  if (ret2 && params[0].return_size == max_buf_sz)
    return 0;
  if (ret2 && str != ((void *)0))
    str[params[0].return_size] = '\x00';
  return ret1 && ret2;
}

c_fn int EVP_PKEY_get_int_param(const EVP_PKEY * pkey, const char * key_name, int * out) {
  OSSL_PARAM params[2];
  if (key_name == ((void *)0))
    return 0;
  params[0] = OSSL_PARAM_construct_int(key_name, out);
  params[1] = OSSL_PARAM_construct_end();
  return EVP_PKEY_get_params(pkey, params) && OSSL_PARAM_modified(params);
}

c_fn int EVP_PKEY_get_size_t_param(const EVP_PKEY * pkey, const char * key_name, size_t * out) {
  OSSL_PARAM params[2];
  if (key_name == ((void *)0))
    return 0;
  params[0] = OSSL_PARAM_construct_size_t(key_name, out);
  params[1] = OSSL_PARAM_construct_end();
  return EVP_PKEY_get_params(pkey, params) && OSSL_PARAM_modified(params);
}

c_fn int EVP_PKEY_set_int_param(EVP_PKEY * pkey, const char * key_name, int in) {
  OSSL_PARAM params[2];
  if (key_name == ((void *)0))
    return 0;
  params[0] = OSSL_PARAM_construct_int(key_name, &in);
  params[1] = OSSL_PARAM_construct_end();
  return EVP_PKEY_set_params(pkey, params);
}

c_fn int EVP_PKEY_set_size_t_param(EVP_PKEY * pkey, const char * key_name, size_t in) {
  OSSL_PARAM params[2];
  if (key_name == ((void *)0))
    return 0;
  params[0] = OSSL_PARAM_construct_size_t(key_name, &in);
  params[1] = OSSL_PARAM_construct_end();
  return EVP_PKEY_set_params(pkey, params);
}

c_fn int EVP_PKEY_set_bn_param(EVP_PKEY * pkey, const char * key_name, const BIGNUM * bn) {
  OSSL_PARAM params[2];
  unsigned char buffer[2048];
  int bsize = 0;
  if (key_name == ((void *)0) || bn == ((void *)0) || pkey == ((void *)0) || !((pkey)->pkey.ptr != ((void *)0) || (pkey)->keydata != ((void *)0)))
    return 0;
  bsize = ((BN_num_bits(bn) + 7) / 8);
  if (!__builtin_expect(!!((bsize <= (int)(sizeof((buffer)))) != 0), 1))
    return 0;
  if (BN_bn2nativepad(bn, buffer, bsize) < 0)
    return 0;
  params[0] = OSSL_PARAM_construct_BN(key_name, buffer, bsize);
  params[1] = OSSL_PARAM_construct_end();
  return EVP_PKEY_set_params(pkey, params);
}

c_fn int EVP_PKEY_set_utf8_string_param(EVP_PKEY * pkey, const char * key_name, const char * str) {
  OSSL_PARAM params[2];
  if (key_name == ((void *)0))
    return 0;
  params[0] = OSSL_PARAM_construct_utf8_string(key_name, (char *)str, 0);
  params[1] = OSSL_PARAM_construct_end();
  return EVP_PKEY_set_params(pkey, params);
}

c_fn int EVP_PKEY_set_octet_string_param(EVP_PKEY * pkey, const char * key_name, const unsigned char * buf, size_t bsize) {
  OSSL_PARAM params[2];
  if (key_name == ((void *)0))
    return 0;
  params[0] = OSSL_PARAM_construct_octet_string(key_name, (unsigned char *)buf, bsize);
  params[1] = OSSL_PARAM_construct_end();
  return EVP_PKEY_set_params(pkey, params);
}

c_fn const OSSL_PARAM * EVP_PKEY_settable_params(const EVP_PKEY * pkey) {
  return (pkey != ((void *)0) && ((pkey)->keymgmt != ((void *)0))) ? EVP_KEYMGMT_settable_params(pkey->keymgmt) : ((void *)0);
}

c_fn int EVP_PKEY_set_params(EVP_PKEY * pkey, OSSL_PARAM * params) {
  if (pkey != ((void *)0)) {
    if (((pkey)->keymgmt != ((void *)0))) {
      int ret;
      if (pkey->keymgmt->set_params == ((void *)0))
        return 1;
      ret = evp_keymgmt_set_params(pkey->keymgmt, pkey->keydata, params);
      if (!CRYPTO_THREAD_write_lock(pkey->lock))
        return 0;
      pkey->dirty_cnt++;
      CRYPTO_THREAD_unlock(pkey->lock);
      return ret;
    }
  }
  (ERR_new(), ERR_set_debug("crypto/evp/p_lib.c", 2354, __func__), ERR_set_error)((6), (163), ((void *)0));
  return 0;
}

c_fn const OSSL_PARAM * EVP_PKEY_gettable_params(const EVP_PKEY * pkey) {
  return (pkey != ((void *)0) && ((pkey)->keymgmt != ((void *)0))) ? EVP_KEYMGMT_gettable_params(pkey->keymgmt) : ((void *)0);
}

c_fn int EVP_PKEY_get_params(const EVP_PKEY * pkey, OSSL_PARAM * params) {
  if (pkey != ((void *)0)) {
    if (((pkey)->keymgmt != ((void *)0)))
      return evp_keymgmt_get_params(pkey->keymgmt, pkey->keydata, params) > 0;
    else
      if (((pkey)->type != 0 && (pkey)->keymgmt == ((void *)0)))
        return evp_pkey_get_params_to_ctrl(pkey, params) > 0;
  }
  (ERR_new(), ERR_set_debug("crypto/evp/p_lib.c", 2375, __func__), ERR_set_error)((6), (163), ((void *)0));
  return 0;
}

c_fn int EVP_PKEY_get_ec_point_conv_form(const EVP_PKEY * pkey) {
  char name[80];
  size_t name_len;
  if (pkey == ((void *)0))
    return 0;
  if (pkey->keymgmt == ((void *)0) || pkey->keydata == ((void *)0)) {
    const EC_KEY * ec = EVP_PKEY_get0_EC_KEY(pkey);
    if (ec != ((void *)0))
      return EC_KEY_get_conv_form(ec);
    return 0;
  }
  if (!EVP_PKEY_get_utf8_string_param(pkey, OSSL_PKEY_PARAM_ec_point_conversion_format, name, (sizeof((name))), &name_len))
    return 0;
  if (strcmp(name, "uncompressed") == 0)
    return POINT_CONVERSION_UNCOMPRESSED;
  if (strcmp(name, "compressed") == 0)
    return POINT_CONVERSION_COMPRESSED;
  if (strcmp(name, "hybrid") == 0)
    return POINT_CONVERSION_HYBRID;
  return 0;
}

c_fn int EVP_PKEY_get_field_type(const EVP_PKEY * pkey) {
  char fstr[80];
  size_t fstrlen;
  if (pkey == ((void *)0))
    return 0;
  if (pkey->keymgmt == ((void *)0) || pkey->keydata == ((void *)0)) {
    const EC_KEY * ec = EVP_PKEY_get0_EC_KEY(pkey);
    const EC_GROUP * grp;
    if (ec == ((void *)0))
      return 0;
    grp = EC_KEY_get0_group(ec);
    if (grp == ((void *)0))
      return 0;
    return EC_GROUP_get_field_type(grp);
  }
  if (!EVP_PKEY_get_utf8_string_param(pkey, OSSL_PKEY_PARAM_ec_field_type, fstr, (sizeof((fstr))), &fstrlen))
    return 0;
  if (strcmp(fstr, "prime-field") == 0)
    return 406;
  else
    if (strcmp(fstr, "characteristic-two-field"))
      return 407;
  return 0;
}

c_tu_end sourceTU

end OpenSSL.CryptoEvp.PLib
