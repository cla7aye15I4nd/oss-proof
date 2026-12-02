import C99.DSL

set_option maxRecDepth 2000000
set_option maxHeartbeats 0

namespace OpenSSL.CryptoPem.PemPkey

open C99

c_tu_begin sourceTU "crypto/pem/pem_pkey.c"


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

c_pp "extern int snprintf(char *restrict, size_t, const char *restrict, ...) __attribute__((nothrow));"
c_proto extern int snprintf(char * __s, size_t __maxlen, const char * __format, ...);

c_typedef __uint32_t uint32_t;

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

c_fwd struct evp_cipher_st;

c_typedef struct evp_cipher_st EVP_CIPHER;

c_fwd struct evp_md_ctx_st;

c_typedef struct evp_md_ctx_st EVP_MD_CTX;

c_fwd struct evp_pkey_st;

c_typedef struct evp_pkey_st EVP_PKEY;

c_fwd struct evp_pkey_asn1_method_st;

c_typedef struct evp_pkey_asn1_method_st EVP_PKEY_ASN1_METHOD;

c_fwd struct evp_keymgmt_st;

c_typedef struct evp_keymgmt_st EVP_KEYMGMT;

c_fwd struct dh_st;

c_fwd struct dsa_st;

c_fwd struct rsa_st;

c_fwd struct ec_key_st;

c_fwd struct X509_algor_st;

c_typedef struct X509_algor_st X509_ALGOR;

c_fwd struct X509_pubkey_st;

c_typedef struct X509_pubkey_st X509_PUBKEY;

c_fwd struct x509_sig_info_st;

c_typedef struct x509_sig_info_st X509_SIG_INFO;

c_fwd struct pkcs8_priv_key_info_st;

c_typedef struct pkcs8_priv_key_info_st PKCS8_PRIV_KEY_INFO;

c_fwd struct ui_method_st;

c_typedef struct ui_method_st UI_METHOD;

c_fwd struct crypto_ex_data_st;

c_typedef struct crypto_ex_data_st CRYPTO_EX_DATA;

c_fwd struct ossl_lib_ctx_st;

c_typedef struct ossl_lib_ctx_st OSSL_LIB_CTX;

c_fwd struct ossl_param_st;

c_typedef struct ossl_param_st OSSL_PARAM;

c_typedef_fn int pem_password_cb(char *, int, int, void *);

c_fwd struct ossl_encoder_ctx_st;

c_typedef struct ossl_encoder_ctx_st OSSL_ENCODER_CTX;

c_fwd struct ossl_decoder_ctx_st;

c_typedef struct ossl_decoder_ctx_st OSSL_DECODER_CTX;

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

c_fwd struct stack_st_void;

c_struct crypto_ex_data_st {
  OSSL_LIB_CTX * ctx;
  struct stack_st_void * sk;
};

c_fwd struct stack_st_void;

c_proto void CRYPTO_secure_free(void * ptr, const char * file, int line);

c_proto void CRYPTO_secure_clear_free(void * ptr, size_t num, const char * file, int line);

c_proto void OPENSSL_cleanse(void * ptr, size_t len);

c_fwd struct bio_method_st;

c_typedef struct bio_method_st BIO_METHOD;

c_proto const BIO_METHOD * BIO_s_file(void);

c_proto BIO * BIO_new_fp(FILE * stream, int close_flag);

c_proto BIO * BIO_new(const BIO_METHOD * type);

c_proto int BIO_free(BIO * a);

c_proto long BIO_ctrl(BIO * bp, int cmd, long larg, void * parg);

c_proto int BIO_eof(BIO * b);

c_proto BIO * BIO_push(BIO * b, BIO * append);

c_proto BIO * BIO_pop(BIO * b);

c_proto const BIO_METHOD * BIO_f_readbuffer(void);

c_fwd struct ASN1_VALUE_st;

c_typedef struct ASN1_VALUE_st ASN1_VALUE;

c_typedef_fn int i2d_of_void(const void *, unsigned char * *);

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

c_pp "extern int strcmp(const char *, const char *) __attribute__((nothrow, pure, nonnull(1, 2)));"
c_proto extern int strcmp(const char * __s1, const char * __s2);

c_pp "extern unsigned long strlen(const char *) __attribute__((nothrow, pure, nonnull(1)));"
c_proto extern unsigned long strlen(const char * __s);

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

c_typedef_fn int OSSL_FUNC_keymgmt_import_fn(void *, int, const OSSL_PARAM *);

c_proto const char * EVP_CIPHER_get0_name(const EVP_CIPHER * cipher);

c_proto int EVP_PKEY_set_type_str(EVP_PKEY * pkey, const char * str, int len);

c_proto EVP_PKEY * EVP_PKEY_new(void);

c_proto void EVP_PKEY_free(EVP_PKEY * pkey);

c_proto int i2d_PrivateKey(const EVP_PKEY * a, unsigned char * * pp);

c_struct X509_algor_st {
  ASN1_OBJECT * algorithm;
  ASN1_TYPE * parameter;
};

c_fwd struct X509_sig_st;

c_typedef struct X509_sig_st X509_SIG;

c_fwd struct stack_st_X509_ATTRIBUTE;

c_proto extern void X509_SIG_free(X509_SIG * a);

c_proto extern X509_SIG * d2i_X509_SIG(X509_SIG * * a, const unsigned char * * in, long len);

c_proto extern void PKCS8_PRIV_KEY_INFO_free(PKCS8_PRIV_KEY_INFO * a);

c_proto extern PKCS8_PRIV_KEY_INFO * d2i_PKCS8_PRIV_KEY_INFO(PKCS8_PRIV_KEY_INFO * * a, const unsigned char * * in, long len);

c_proto PKCS8_PRIV_KEY_INFO * PKCS8_decrypt(const X509_SIG * p8, const char * pass, int passlen);

c_proto int PEM_bytes_read_bio_secmem(unsigned char * * pdata, long * plen, char * * pnm, const char * name, BIO * bp, pem_password_cb * cb, void * u);

c_proto int PEM_bytes_read_bio(unsigned char * * pdata, long * plen, char * * pnm, const char * name, BIO * bp, pem_password_cb * cb, void * u);

c_proto int PEM_ASN1_write_bio(i2d_of_void * i2d, const char * name, BIO * bp, const void * x, const EVP_CIPHER * enc, const unsigned char * kstr, int klen, pem_password_cb * cb, void * u);

c_proto int PEM_def_callback(char * buf, int num, int rwflag, void * userdata);

c_proto extern EVP_PKEY * PEM_read_bio_PrivateKey_ex(BIO * out, EVP_PKEY * * x, pem_password_cb * cb, void * u, OSSL_LIB_CTX * libctx, const char * propq);

c_proto extern EVP_PKEY * PEM_read_PrivateKey_ex(FILE * out, EVP_PKEY * * x, pem_password_cb * cb, void * u, OSSL_LIB_CTX * libctx, const char * propq);

c_proto extern int PEM_write_bio_PrivateKey_ex(BIO * out, const EVP_PKEY * x, const EVP_CIPHER * enc, const unsigned char * kstr, int klen, pem_password_cb * cb, void * u, OSSL_LIB_CTX * libctx, const char * propq);

c_proto extern int PEM_write_PrivateKey_ex(FILE * out, const EVP_PKEY * x, const EVP_CIPHER * enc, const unsigned char * kstr, int klen, pem_password_cb * cb, void * u, OSSL_LIB_CTX * libctx, const char * propq);

c_proto extern EVP_PKEY * PEM_read_bio_PUBKEY_ex(BIO * out, EVP_PKEY * * x, pem_password_cb * cb, void * u, OSSL_LIB_CTX * libctx, const char * propq);

c_proto extern EVP_PKEY * PEM_read_PUBKEY_ex(FILE * out, EVP_PKEY * * x, pem_password_cb * cb, void * u, OSSL_LIB_CTX * libctx, const char * propq);

c_proto int PEM_write_bio_PrivateKey_traditional(BIO * bp, const EVP_PKEY * x, const EVP_CIPHER * enc, const unsigned char * kstr, int klen, pem_password_cb * cb, void * u);

c_proto int PEM_write_bio_PKCS8PrivateKey(BIO * arg0, const EVP_PKEY * arg1, const EVP_CIPHER * arg2, const char * kstr, int klen, pem_password_cb * cb, void * u);

c_proto EVP_PKEY * PEM_read_bio_Parameters_ex(BIO * bp, EVP_PKEY * * x, OSSL_LIB_CTX * libctx, const char * propq);

c_proto void OSSL_DECODER_CTX_free(OSSL_DECODER_CTX * ctx);

c_proto int OSSL_DECODER_CTX_set_pem_password_cb(OSSL_DECODER_CTX * ctx, pem_password_cb * cb, void * cbarg);

c_proto int OSSL_DECODER_from_bio(OSSL_DECODER_CTX * ctx, BIO * in);

c_proto OSSL_DECODER_CTX * OSSL_DECODER_CTX_new_for_pkey(EVP_PKEY * * pkey, const char * input_type, const char * input_struct, const char * keytype, int selection, OSSL_LIB_CTX * libctx, const char * propquery);

c_pp "__attribute__((unused))"
c_fn static inline int ERR_GET_REASON(unsigned long errcode) {
  if ((((errcode) & ((unsigned int)2147483647 + 1)) != 0))
    return errcode & ((unsigned int)2147483647);
  return errcode & 8388607;
}

c_proto void ERR_new(void);

c_proto void ERR_set_debug(const char * file, int line, const char * func);

c_proto void ERR_set_error(int lib, int reason, const char * fmt, ...);

c_proto unsigned long ERR_peek_error(void);

c_proto unsigned long ERR_peek_last_error(void);

c_proto int ERR_set_mark(void);

c_proto int ERR_pop_to_mark(void);

c_proto int ERR_clear_last_mark(void);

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

c_proto void ossl_pw_clear_passphrase_data(struct ossl_passphrase_data_st * data);

c_proto int ossl_pw_set_pem_password_cb(struct ossl_passphrase_data_st * data, pem_password_cb * cb, void * cbarg);

c_proto int ossl_pw_enable_passphrase_caching(struct ossl_passphrase_data_st * data);

c_proto int ossl_pw_pem_password(char * arg0, int arg1, int arg2, void * arg3);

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

c_proto EVP_PKEY * ossl_d2i_PrivateKey_legacy(int keytype, EVP_PKEY * * a, const unsigned char * * pp, long length, OSSL_LIB_CTX * libctx, const char * propq);

c_typedef struct {
  _Atomic(int) val;
} CRYPTO_REF_COUNT;

c_fwd struct ecx_key_st;

c_typedef struct ecx_key_st ECX_KEY;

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

c_struct X509_sig_st {
  X509_ALGOR * algor;
  ASN1_OCTET_STRING * digest;
};

c_proto EVP_PKEY * ossl_d2i_PUBKEY_legacy(EVP_PKEY * * a, const unsigned char * * pp, long length);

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

c_proto int evp_pkey_copy_downgraded(EVP_PKEY * * dest, const EVP_PKEY * src);

c_proto EVP_PKEY * evp_pkcs82pkey_legacy(const PKCS8_PRIV_KEY_INFO * p8inf, OSSL_LIB_CTX * libctx, const char * propq);

c_proto int evp_keymgmt_util_has(EVP_PKEY * pk, int selection);

c_proto const EVP_PKEY_ASN1_METHOD * evp_pkey_asn1_find_str(const char * str, int len);

c_proto void OSSL_ENCODER_CTX_free(OSSL_ENCODER_CTX * ctx);

c_proto int OSSL_ENCODER_CTX_set_passphrase(OSSL_ENCODER_CTX * ctx, const unsigned char * kstr, size_t klen);

c_proto int OSSL_ENCODER_CTX_set_pem_password_cb(OSSL_ENCODER_CTX * ctx, pem_password_cb * cb, void * cbarg);

c_proto int OSSL_ENCODER_CTX_set_cipher(OSSL_ENCODER_CTX * ctx, const char * cipher_name, const char * propquery);

c_proto int OSSL_ENCODER_CTX_get_num_encoders(OSSL_ENCODER_CTX * ctx);

c_proto int OSSL_ENCODER_to_bio(OSSL_ENCODER_CTX * ctx, BIO * out);

c_proto OSSL_ENCODER_CTX * OSSL_ENCODER_CTX_new_for_pkey(const EVP_PKEY * pkey, int selection, const char * output_type, const char * output_struct, const char * propquery);

c_proto int ossl_pem_check_suffix(const char * pem_str, const char * suffix);

c_fn static EVP_PKEY * pem_read_bio_key_decoder(BIO * bp, EVP_PKEY * * x, pem_password_cb * cb, void * u, OSSL_LIB_CTX * libctx, const char * propq, int selection) {
  EVP_PKEY * pkey = ((void *)0);
  OSSL_DECODER_CTX * dctx = ((void *)0);
  int pos;
  int newpos;
  if ((pos = (int)BIO_ctrl(bp, 133, 0, ((void *)0))) < 0)
    return ((void *)0);
  dctx = OSSL_DECODER_CTX_new_for_pkey(&pkey, "PEM", ((void *)0), ((void *)0), selection, libctx, propq);
  if (dctx == ((void *)0))
    return ((void *)0);
  if (cb == ((void *)0))
    cb = PEM_def_callback;
  if (!OSSL_DECODER_CTX_set_pem_password_cb(dctx, cb, u))
    goto err;
  ERR_set_mark();
  while (!OSSL_DECODER_from_bio(dctx, bp) || pkey == ((void *)0))
    if (BIO_eof(bp) != 0 || (newpos = (int)BIO_ctrl(bp, 133, 0, ((void *)0))) < 0 || newpos <= pos) {
      ERR_clear_last_mark();
      goto err;
    } else {
      if (ERR_GET_REASON(ERR_peek_error()) == (268 | (2 << 18L))) {
        ERR_pop_to_mark();
        ERR_set_mark();
      } else {
        ERR_clear_last_mark();
        goto err;
      }
      pos = newpos;
    }
  ERR_pop_to_mark();
  if ((selection & 1) != 0)
    selection = selection & ~2;
  if (!evp_keymgmt_util_has(pkey, selection)) {
    EVP_PKEY_free(pkey);
    pkey = ((void *)0);
    (ERR_new(), ERR_set_debug("crypto/pem/pem_pkey.c", 86, __func__), ERR_set_error)((9), (126), ((void *)0));
    goto err;
  }
  if (x != ((void *)0)) {
    EVP_PKEY_free(*x);
    *x = pkey;
  }
  err:
  OSSL_DECODER_CTX_free(dctx);
  return pkey;
}

c_fn static EVP_PKEY * pem_read_bio_key_legacy(BIO * bp, EVP_PKEY * * x, pem_password_cb * cb, void * u, OSSL_LIB_CTX * libctx, const char * propq, int selection) {
  char * nm = ((void *)0);
  const unsigned char * p = ((void *)0);
  unsigned char * data = ((void *)0);
  long len;
  int slen;
  EVP_PKEY * ret = ((void *)0);
  ERR_set_mark();
  if ((selection & 1) != 0) {
    if (!PEM_bytes_read_bio_secmem(&data, &len, &nm, "ANY PRIVATE KEY", bp, cb, u)) {
      ERR_pop_to_mark();
      return ((void *)0);
    }
  } else {
    const char * pem_string = "PARAMETERS";
    if ((selection & 2) != 0)
      pem_string = "PUBLIC KEY";
    if (!PEM_bytes_read_bio(&data, &len, &nm, pem_string, bp, cb, u)) {
      ERR_pop_to_mark();
      return ((void *)0);
    }
  }
  ERR_clear_last_mark();
  p = data;
  if (strcmp(nm, "PRIVATE KEY") == 0) {
    PKCS8_PRIV_KEY_INFO * p8inf;
    if ((p8inf = d2i_PKCS8_PRIV_KEY_INFO(((void *)0), &p, len)) == ((void *)0))
      goto p8err;
    ret = evp_pkcs82pkey_legacy(p8inf, libctx, propq);
    if (x != ((void *)0)) {
      EVP_PKEY_free(*x);
      *x = ret;
    }
    PKCS8_PRIV_KEY_INFO_free(p8inf);
  } else
    if (strcmp(nm, "ENCRYPTED PRIVATE KEY") == 0) {
      PKCS8_PRIV_KEY_INFO * p8inf;
      X509_SIG * p8;
      int klen;
      char psbuf[1024];
      if ((p8 = d2i_X509_SIG(((void *)0), &p, len)) == ((void *)0))
        goto p8err;
      if (cb != ((void *)0))
        klen = cb(psbuf, 1024, 0, u);
      else
        klen = PEM_def_callback(psbuf, 1024, 0, u);
      if (klen < 0) {
        (ERR_new(), ERR_set_debug("crypto/pem/pem_pkey.c", 160, __func__), ERR_set_error)((9), (104), ((void *)0));
        X509_SIG_free(p8);
        goto err;
      }
      p8inf = PKCS8_decrypt(p8, psbuf, klen);
      X509_SIG_free(p8);
      OPENSSL_cleanse(psbuf, klen);
      if (p8inf == ((void *)0))
        goto p8err;
      ret = evp_pkcs82pkey_legacy(p8inf, libctx, propq);
      if (x != ((void *)0)) {
        EVP_PKEY_free(*x);
        *x = ret;
      }
      PKCS8_PRIV_KEY_INFO_free(p8inf);
    } else
      if ((slen = ossl_pem_check_suffix(nm, "PRIVATE KEY")) > 0) {
        const EVP_PKEY_ASN1_METHOD * ameth;
        ameth = evp_pkey_asn1_find_str(nm, slen);
        if (ameth == ((void *)0) || ameth->old_priv_decode == ((void *)0))
          goto p8err;
        ret = ossl_d2i_PrivateKey_legacy(ameth->pkey_id, x, &p, len, libctx, propq);
      } else
        if ((selection & 1) == 0 && (selection & 2) != 0) {
          ret = ossl_d2i_PUBKEY_legacy(x, &p, len);
        } else
          if ((selection & ((((4 | 128)) | 2) | 1)) == 0 && (slen = ossl_pem_check_suffix(nm, "PARAMETERS")) > 0) {
            ret = EVP_PKEY_new();
            if (ret == ((void *)0))
              goto err;
            if (!EVP_PKEY_set_type_str(ret, nm, slen) || !ret->ameth->param_decode || !ret->ameth->param_decode(ret, &p, len)) {
              EVP_PKEY_free(ret);
              ret = ((void *)0);
              goto err;
            }
            if (x) {
              EVP_PKEY_free(*x);
              *x = ret;
            }
          }
  p8err:
  if (ret == ((void *)0) && ERR_peek_last_error() == 0)
    (ERR_new(), ERR_set_debug("crypto/pem/pem_pkey.c", 208, __func__), ERR_set_error)((9), ((13 | (2 << 18L))), ((void *)0));
  err:
  CRYPTO_secure_free(nm, "crypto/pem/pem_pkey.c", 210);
  CRYPTO_secure_clear_free(data, len, "crypto/pem/pem_pkey.c", 211);
  return ret;
}

c_fn static EVP_PKEY * pem_read_bio_key(BIO * bp, EVP_PKEY * * x, pem_password_cb * cb, void * u, OSSL_LIB_CTX * libctx, const char * propq, int selection) {
  EVP_PKEY * ret = ((void *)0);
  BIO * new_bio = ((void *)0);
  int pos;
  struct ossl_passphrase_data_st pwdata = { 0 };
  if ((pos = (int)BIO_ctrl(bp, 133, 0, ((void *)0))) < 0) {
    new_bio = BIO_new(BIO_f_readbuffer());
    if (new_bio == ((void *)0))
      return ((void *)0);
    bp = BIO_push(new_bio, bp);
    pos = (int)BIO_ctrl(bp, 133, 0, ((void *)0));
  }
  if (cb == ((void *)0))
    cb = PEM_def_callback;
  if (!ossl_pw_set_pem_password_cb(&pwdata, cb, u) || !ossl_pw_enable_passphrase_caching(&pwdata))
    goto err;
  ERR_set_mark();
  ret = pem_read_bio_key_decoder(bp, x, ossl_pw_pem_password, &pwdata, libctx, propq, selection);
  if (ret == ((void *)0) && ((int)BIO_ctrl(bp, 128, pos, ((void *)0)) < 0 || (ret = pem_read_bio_key_legacy(bp, x, ossl_pw_pem_password, &pwdata, libctx, propq, selection)) == ((void *)0)))
    ERR_clear_last_mark();
  else
    ERR_pop_to_mark();
  err:
  ossl_pw_clear_passphrase_data(&pwdata);
  if (new_bio != ((void *)0)) {
    BIO_pop(new_bio);
    BIO_free(new_bio);
  }
  return ret;
}

c_fn EVP_PKEY * PEM_read_bio_PUBKEY_ex(BIO * bp, EVP_PKEY * * x, pem_password_cb * cb, void * u, OSSL_LIB_CTX * libctx, const char * propq) {
  return pem_read_bio_key(bp, x, cb, u, libctx, propq, (((4 | 128)) | 2));
}

c_fn EVP_PKEY * PEM_read_bio_PUBKEY(BIO * bp, EVP_PKEY * * x, pem_password_cb * cb, void * u) {
  return PEM_read_bio_PUBKEY_ex(bp, x, cb, u, ((void *)0), ((void *)0));
}

c_fn EVP_PKEY * PEM_read_PUBKEY_ex(FILE * fp, EVP_PKEY * * x, pem_password_cb * cb, void * u, OSSL_LIB_CTX * libctx, const char * propq) {
  BIO * b;
  EVP_PKEY * ret;
  if ((b = BIO_new(BIO_s_file())) == ((void *)0)) {
    (ERR_new(), ERR_set_debug("crypto/pem/pem_pkey.c", 287, __func__), ERR_set_error)((9), ((7 | (2 << 18L))), ((void *)0));
    return 0;
  }
  BIO_ctrl(b, 106, 0, (char *)(fp));
  ret = PEM_read_bio_PUBKEY_ex(b, x, cb, u, libctx, propq);
  BIO_free(b);
  return ret;
}

c_fn EVP_PKEY * PEM_read_PUBKEY(FILE * fp, EVP_PKEY * * x, pem_password_cb * cb, void * u) {
  return PEM_read_PUBKEY_ex(fp, x, cb, u, ((void *)0), ((void *)0));
}

c_fn EVP_PKEY * PEM_read_bio_PrivateKey_ex(BIO * bp, EVP_PKEY * * x, pem_password_cb * cb, void * u, OSSL_LIB_CTX * libctx, const char * propq) {
  return pem_read_bio_key(bp, x, cb, u, libctx, propq, ((((4 | 128)) | 2) | 1));
}

c_fn EVP_PKEY * PEM_read_bio_PrivateKey(BIO * bp, EVP_PKEY * * x, pem_password_cb * cb, void * u) {
  return PEM_read_bio_PrivateKey_ex(bp, x, cb, u, ((void *)0), ((void *)0));
}

c_fn int PEM_write_bio_PrivateKey_ex(BIO * out, const EVP_PKEY * x, const EVP_CIPHER * enc, const unsigned char * kstr, int klen, pem_password_cb * cb, void * u, OSSL_LIB_CTX * libctx, const char * propq) {
  int ret = 0;
  OSSL_ENCODER_CTX * ctx = OSSL_ENCODER_CTX_new_for_pkey(x, ((((4 | 128)) | 2) | 1), "PEM", "PrivateKeyInfo", (propq));
  if (OSSL_ENCODER_CTX_get_num_encoders(ctx) == 0) {
    OSSL_ENCODER_CTX_free(ctx);
    goto legacy;
  }
  ;
  ret = 1;
  if (kstr == ((void *)0) && cb == ((void *)0)) {
    if (u != ((void *)0)) {
      kstr = u;
      klen = (int)strlen(u);
    } else {
      cb = PEM_def_callback;
    }
  }
  if (enc != ((void *)0)) {
    ret = 0;
    if (OSSL_ENCODER_CTX_set_cipher(ctx, EVP_CIPHER_get0_name(enc), ((void *)0))) {
      ret = 1;
      if (kstr != ((void *)0) && !OSSL_ENCODER_CTX_set_passphrase(ctx, kstr, klen))
        ret = 0;
      else
        if (cb != ((void *)0) && !OSSL_ENCODER_CTX_set_pem_password_cb(ctx, cb, u))
          ret = 0;
    }
  }
  if (!ret) {
    OSSL_ENCODER_CTX_free(ctx);
    return 0;
  }
  ;
  ret = OSSL_ENCODER_to_bio(ctx, out);
  OSSL_ENCODER_CTX_free(ctx);
  return ret;
  legacy:
  if (x != ((void *)0) && (x->ameth == ((void *)0) || x->ameth->priv_encode != ((void *)0)))
    return PEM_write_bio_PKCS8PrivateKey(out, x, enc, (const char *)kstr, klen, cb, u);
  return PEM_write_bio_PrivateKey_traditional(out, x, enc, kstr, klen, cb, u);
}

c_fn int PEM_write_bio_PrivateKey(BIO * out, const EVP_PKEY * x, const EVP_CIPHER * enc, const unsigned char * kstr, int klen, pem_password_cb * cb, void * u) {
  return PEM_write_bio_PrivateKey_ex(out, x, enc, kstr, klen, cb, u, ((void *)0), ((void *)0));
}

c_fn int PEM_write_bio_PrivateKey_traditional(BIO * bp, const EVP_PKEY * x, const EVP_CIPHER * enc, const unsigned char * kstr, int klen, pem_password_cb * cb, void * u) {
  char pem_str[80];
  EVP_PKEY * copy = ((void *)0);
  int ret;
  if (x == ((void *)0))
    return 0;
  if (((x)->pkey.ptr != ((void *)0) || (x)->keydata != ((void *)0)) && ((x)->keymgmt != ((void *)0)) && evp_pkey_copy_downgraded(&copy, x))
    x = copy;
  if (x->ameth == ((void *)0) || x->ameth->old_priv_encode == ((void *)0)) {
    (ERR_new(), ERR_set_debug("crypto/pem/pem_pkey.c", 359, __func__), ERR_set_error)((9), (110), ((void *)0));
    EVP_PKEY_free(copy);
    return 0;
  }
  snprintf(pem_str, 80, "%s PRIVATE KEY", x->ameth->pem_str);
  ret = PEM_ASN1_write_bio((i2d_of_void *)i2d_PrivateKey, pem_str, bp, x, enc, kstr, klen, cb, u);
  EVP_PKEY_free(copy);
  return ret;
}

c_fn static int no_password_cb(char * buf, int num, int rwflag, void * userdata) {
  return -1;
}

c_fn EVP_PKEY * PEM_read_bio_Parameters_ex(BIO * bp, EVP_PKEY * * x, OSSL_LIB_CTX * libctx, const char * propq) {
  return pem_read_bio_key(bp, x, no_password_cb, ((void *)0), libctx, propq, ((4 | 128)));
}

c_fn EVP_PKEY * PEM_read_bio_Parameters(BIO * bp, EVP_PKEY * * x) {
  return PEM_read_bio_Parameters_ex(bp, x, ((void *)0), ((void *)0));
}

c_fn int PEM_write_bio_Parameters(BIO * out, const EVP_PKEY * x) {
  char pem_str[80];
  int ret = 0;
  OSSL_ENCODER_CTX * ctx = OSSL_ENCODER_CTX_new_for_pkey(x, ((4 | 128)), "PEM", "type-specific", (((void *)0)));
  if (OSSL_ENCODER_CTX_get_num_encoders(ctx) == 0) {
    OSSL_ENCODER_CTX_free(ctx);
    goto legacy;
  }
  ;
  ret = OSSL_ENCODER_to_bio(ctx, out);
  OSSL_ENCODER_CTX_free(ctx);
  return ret;
  legacy:
  if (!x->ameth || !x->ameth->param_encode)
    return 0;
  snprintf(pem_str, 80, "%s PARAMETERS", x->ameth->pem_str);
  return PEM_ASN1_write_bio((i2d_of_void *)x->ameth->param_encode, pem_str, out, x, ((void *)0), ((void *)0), 0, 0, ((void *)0));
}

c_fn EVP_PKEY * PEM_read_PrivateKey_ex(FILE * fp, EVP_PKEY * * x, pem_password_cb * cb, void * u, OSSL_LIB_CTX * libctx, const char * propq) {
  BIO * b;
  EVP_PKEY * ret;
  if ((b = BIO_new(BIO_s_file())) == ((void *)0)) {
    (ERR_new(), ERR_set_debug("crypto/pem/pem_pkey.c", 417, __func__), ERR_set_error)((9), ((7 | (2 << 18L))), ((void *)0));
    return 0;
  }
  BIO_ctrl(b, 106, 0, (char *)(fp));
  ret = PEM_read_bio_PrivateKey_ex(b, x, cb, u, libctx, propq);
  BIO_free(b);
  return ret;
}

c_fn EVP_PKEY * PEM_read_PrivateKey(FILE * fp, EVP_PKEY * * x, pem_password_cb * cb, void * u) {
  return PEM_read_PrivateKey_ex(fp, x, cb, u, ((void *)0), ((void *)0));
}

c_fn int PEM_write_PrivateKey_ex(FILE * out, const EVP_PKEY * x, const EVP_CIPHER * enc, const unsigned char * kstr, int klen, pem_password_cb * cb, void * u, OSSL_LIB_CTX * libctx, const char * propq) {
  BIO * b;
  int ret;
  if ((b = BIO_new_fp(out, 0)) == ((void *)0)) {
    (ERR_new(), ERR_set_debug("crypto/pem/pem_pkey.c", 438, __func__), ERR_set_error)((9), ((7 | (2 << 18L))), ((void *)0));
    return 0;
  }
  ret = PEM_write_bio_PrivateKey_ex(b, x, enc, kstr, klen, cb, u, libctx, propq);
  BIO_free(b);
  return ret;
}

c_fn int PEM_write_PrivateKey(FILE * out, const EVP_PKEY * x, const EVP_CIPHER * enc, const unsigned char * kstr, int klen, pem_password_cb * cb, void * u) {
  return PEM_write_PrivateKey_ex(out, x, enc, kstr, klen, cb, u, ((void *)0), ((void *)0));
}

c_tu_end sourceTU

end OpenSSL.CryptoPem.PemPkey
