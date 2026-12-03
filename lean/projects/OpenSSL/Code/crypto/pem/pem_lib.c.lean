import C99.DSL

set_option maxRecDepth 2000000
set_option maxHeartbeats 0

namespace OpenSSL.CryptoPem.PemLib

open C99

c_tu_begin sourceTU "crypto/pem/pem_lib.c"


c_typedef unsigned long size_t;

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

c_proto int ossl_ctype_check(int c, unsigned int mask);

c_pp "extern void * memcpy(void *restrict, const void *restrict, size_t) __attribute__((nothrow, nonnull(1, 2)));"
c_proto extern void * memcpy(void * __dest, const void * __src, size_t __n);

c_pp "extern void * memmove(void *, const void *, size_t) __attribute__((nothrow, nonnull(1, 2)));"
c_proto extern void * memmove(void * __dest, const void * __src, size_t __n);

c_pp "extern void * memset(void *, int, size_t) __attribute__((nothrow, nonnull(1)));"
c_proto extern void * memset(void * __s, int __c, size_t __n);

c_pp "extern int memcmp(const void *, const void *, size_t) __attribute__((nothrow, pure, nonnull(1, 2)));"
c_proto extern int memcmp(const void * __s1, const void * __s2, size_t __n);

c_pp "extern void * memchr(const void *, int, size_t) __attribute__((nothrow, pure, nonnull(1)));"
c_proto extern void * memchr(const void * __s, int __c, size_t __n);

c_pp "extern char * strcpy(char *restrict, const char *restrict) __attribute__((nothrow, nonnull(1, 2)));"
c_proto extern char * strcpy(char * __dest, const char * __src);

c_pp "extern int strcmp(const char *, const char *) __attribute__((nothrow, pure, nonnull(1, 2)));"
c_proto extern int strcmp(const char * __s1, const char * __s2);

c_pp "extern int strncmp(const char *, const char *, size_t) __attribute__((nothrow, pure, nonnull(1, 2)));"
c_proto extern int strncmp(const char * __s1, const char * __s2, size_t __n);

c_pp "extern unsigned long strcspn(const char *, const char *) __attribute__((nothrow, pure, nonnull(1, 2)));"
c_proto extern unsigned long strcspn(const char * __s, const char * __reject);

c_pp "extern unsigned long strspn(const char *, const char *) __attribute__((nothrow, pure, nonnull(1, 2)));"
c_proto extern unsigned long strspn(const char * __s, const char * __accept);

c_pp "extern unsigned long strlen(const char *) __attribute__((nothrow, pure, nonnull(1)));"
c_proto extern unsigned long strlen(const char * __s);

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

c_fwd struct buf_mem_st;

c_typedef struct buf_mem_st BUF_MEM;

c_fwd struct evp_cipher_st;

c_typedef struct evp_cipher_st EVP_CIPHER;

c_fwd struct evp_cipher_ctx_st;

c_typedef struct evp_cipher_ctx_st EVP_CIPHER_CTX;

c_fwd struct evp_md_st;

c_typedef struct evp_md_st EVP_MD;

c_fwd struct evp_md_ctx_st;

c_typedef struct evp_md_ctx_st EVP_MD_CTX;

c_fwd struct evp_pkey_st;

c_typedef struct evp_pkey_st EVP_PKEY;

c_fwd struct evp_pkey_asn1_method_st;

c_typedef struct evp_pkey_asn1_method_st EVP_PKEY_ASN1_METHOD;

c_fwd struct evp_keymgmt_st;

c_typedef struct evp_keymgmt_st EVP_KEYMGMT;

c_fwd struct evp_Encode_Ctx_st;

c_typedef struct evp_Encode_Ctx_st EVP_ENCODE_CTX;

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

c_fwd struct engine_st;

c_typedef struct engine_st ENGINE;

c_fwd struct crypto_ex_data_st;

c_typedef struct crypto_ex_data_st CRYPTO_EX_DATA;

c_fwd struct ossl_lib_ctx_st;

c_typedef struct ossl_lib_ctx_st OSSL_LIB_CTX;

c_fwd struct ossl_param_st;

c_typedef struct ossl_param_st OSSL_PARAM;

c_typedef_fn int pem_password_cb(char *, int, int, void *);

c_struct ossl_param_st {
  const char * key;
  unsigned int data_type;
  void * data;
  size_t data_size;
  size_t return_size;
};

c_typedef_fn int OSSL_CALLBACK(const OSSL_PARAM *, void *);

c_typedef void CRYPTO_RWLOCK;

c_proto int OPENSSL_hexchar2int(unsigned char c);

c_fwd struct stack_st_void;

c_struct crypto_ex_data_st {
  OSSL_LIB_CTX * ctx;
  struct stack_st_void * sk;
};

c_fwd struct stack_st_void;

c_pp "void * CRYPTO_malloc(size_t, const char *, int) __attribute__((malloc));"
c_proto void * CRYPTO_malloc(size_t num, const char * file, int line);

c_pp "void * CRYPTO_malloc_array(size_t, size_t, const char *, int) __attribute__((malloc));"
c_proto void * CRYPTO_malloc_array(size_t num, size_t size, const char * file, int line);

c_proto void CRYPTO_free(void * ptr, const char * file, int line);

c_proto void CRYPTO_clear_free(void * ptr, size_t num, const char * file, int line);

c_pp "void * CRYPTO_secure_malloc(size_t, const char *, int) __attribute__((malloc));"
c_proto void * CRYPTO_secure_malloc(size_t num, const char * file, int line);

c_proto void CRYPTO_secure_clear_free(void * ptr, size_t num, const char * file, int line);

c_proto void OPENSSL_cleanse(void * ptr, size_t len);

c_struct buf_mem_st {
  size_t length;
  char * data;
  size_t max;
  unsigned long flags;
};

c_fwd struct bio_method_st;

c_typedef struct bio_method_st BIO_METHOD;

c_proto const BIO_METHOD * BIO_s_file(void);

c_proto BIO * BIO_new(const BIO_METHOD * type);

c_proto int BIO_free(BIO * a);

c_proto int BIO_read(BIO * b, void * data, int dlen);

c_proto int BIO_gets(BIO * bp, char * buf, int size);

c_proto int BIO_write(BIO * b, const void * data, int dlen);

c_proto int BIO_puts(BIO * bp, const char * buf);

c_proto long BIO_ctrl(BIO * bp, int cmd, long larg, void * parg);

c_proto const BIO_METHOD * BIO_s_mem(void);

c_proto const BIO_METHOD * BIO_s_secmem(void);

c_fwd struct ASN1_VALUE_st;

c_typedef struct ASN1_VALUE_st ASN1_VALUE;

c_typedef_fn void * d2i_of_void(void * *, const unsigned char * *, long);

c_typedef_fn int i2d_of_void(const void *, unsigned char * *);

c_typedef_fn int OSSL_i2d_of_void_ctx(const void *, unsigned char * *, void *);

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

c_proto void ERR_add_error_data(int num, ...);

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

c_typedef_fn int OSSL_FUNC_keymgmt_import_fn(void *, int, const OSSL_PARAM *);

c_struct evp_cipher_info_st {
  const EVP_CIPHER * cipher;
  unsigned char iv[16];
};

c_typedef struct evp_cipher_info_st EVP_CIPHER_INFO;

c_proto const char * EVP_CIPHER_get0_name(const EVP_CIPHER * cipher);

c_proto int EVP_CIPHER_get_iv_length(const EVP_CIPHER * cipher);

c_proto int EVP_read_pw_string_min(char * buf, int minlen, int maxlen, const char * prompt, int verify);

c_proto char * EVP_get_pw_prompt(void);

c_proto int EVP_BytesToKey(const EVP_CIPHER * type, const EVP_MD * md, const unsigned char * salt, const unsigned char * data, int datal, int count, unsigned char * key, unsigned char * iv);

c_proto int EVP_EncryptInit_ex(EVP_CIPHER_CTX * ctx, const EVP_CIPHER * cipher, ENGINE * impl, const unsigned char * key, const unsigned char * iv);

c_proto int EVP_EncryptUpdate(EVP_CIPHER_CTX * ctx, unsigned char * out, int * outl, const unsigned char * in, int inl);

c_proto int EVP_EncryptFinal_ex(EVP_CIPHER_CTX * ctx, unsigned char * out, int * outl);

c_proto int EVP_DecryptInit_ex(EVP_CIPHER_CTX * ctx, const EVP_CIPHER * cipher, ENGINE * impl, const unsigned char * key, const unsigned char * iv);

c_proto int EVP_DecryptUpdate(EVP_CIPHER_CTX * ctx, unsigned char * out, int * outl, const unsigned char * in, int inl);

c_proto int EVP_DecryptFinal_ex(EVP_CIPHER_CTX * ctx, unsigned char * outm, int * outl);

c_proto EVP_ENCODE_CTX * EVP_ENCODE_CTX_new(void);

c_proto void EVP_ENCODE_CTX_free(EVP_ENCODE_CTX * ctx);

c_proto void EVP_EncodeInit(EVP_ENCODE_CTX * ctx);

c_proto int EVP_EncodeUpdate(EVP_ENCODE_CTX * ctx, unsigned char * out, int * outl, const unsigned char * in, int inl);

c_proto void EVP_EncodeFinal(EVP_ENCODE_CTX * ctx, unsigned char * out, int * outl);

c_proto void EVP_DecodeInit(EVP_ENCODE_CTX * ctx);

c_proto int EVP_DecodeUpdate(EVP_ENCODE_CTX * ctx, unsigned char * out, int * outl, const unsigned char * in, int inl);

c_proto int EVP_DecodeFinal(EVP_ENCODE_CTX * ctx, unsigned char * out, int * outl);

c_proto EVP_CIPHER_CTX * EVP_CIPHER_CTX_new(void);

c_proto void EVP_CIPHER_CTX_free(EVP_CIPHER_CTX * c);

c_proto const EVP_MD * EVP_md5(void);

c_proto const EVP_CIPHER * EVP_get_cipherbyname(const char * name);

c_proto int RAND_bytes(unsigned char * buf, int num);

c_struct X509_algor_st {
  ASN1_OBJECT * algorithm;
  ASN1_TYPE * parameter;
};

c_fwd struct stack_st_X509_ATTRIBUTE;

c_proto int PEM_get_EVP_CIPHER_INFO(char * header, EVP_CIPHER_INFO * cipher);

c_proto int PEM_do_header(EVP_CIPHER_INFO * cipher, unsigned char * data, long * len, pem_password_cb * callback, void * u);

c_proto int PEM_read_bio(BIO * bp, char * * name, char * * header, unsigned char * * data, long * len);

c_proto int PEM_read_bio_ex(BIO * bp, char * * name, char * * header, unsigned char * * data, long * len, unsigned int flags);

c_proto int PEM_write_bio(BIO * bp, const char * name, const char * hdr, const unsigned char * data, long len);

c_proto void * PEM_ASN1_read_bio(d2i_of_void * d2i, const char * name, BIO * bp, void * * x, pem_password_cb * cb, void * u);

c_proto int PEM_ASN1_write_bio(i2d_of_void * i2d, const char * name, BIO * bp, const void * x, const EVP_CIPHER * enc, const unsigned char * kstr, int klen, pem_password_cb * cb, void * u);

c_proto int PEM_def_callback(char * buf, int num, int rwflag, void * userdata);

c_proto void PEM_proc_type(char * buf, int type);

c_proto void PEM_dek_info(char * buf, const char * type, int len, const char * str);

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

c_proto const EVP_PKEY_ASN1_METHOD * evp_pkey_asn1_find_str(const char * str, int len);

c_proto static int load_iv(char * * fromp, unsigned char * to, int num);

c_proto static int check_pem(const char * nm, const char * name);

c_proto int ossl_pem_check_suffix(const char * pem_str, const char * suffix);

c_fn int PEM_def_callback(char * buf, int num, int rwflag, void * userdata) {
  int i;
  int min_len;
  const char * prompt;
  if (buf == ((void *)0) || num < 0)
    return -1;
  if (userdata) {
    size_t len = strlen(userdata);
    i = (len > (size_t)num) ? num : (int)len;
    memcpy(buf, userdata, i);
    return i;
  }
  prompt = EVP_get_pw_prompt();
  if (prompt == ((void *)0))
    prompt = "Enter PEM pass phrase:";
  min_len = rwflag ? 4 : 0;
  i = EVP_read_pw_string_min(buf, min_len, num, prompt, rwflag);
  if (i != 0) {
    (ERR_new(), ERR_set_debug("crypto/pem/pem_lib.c", 68, __func__), ERR_set_error)((9), (109), ((void *)0));
    memset(buf, 0, (unsigned int)num);
    return -1;
  }
  return (int)strlen(buf);
}

c_fn void PEM_proc_type(char * buf, int type) {
  const char * str;
  size_t len;
  char * p;
  if (buf == ((void *)0))
    return;
  len = strlen(buf);
  if (len >= 1024)
    return;
  p = buf + len;
  if (type == 10)
    str = "ENCRYPTED";
  else
    if (type == 30)
      str = "MIC-CLEAR";
    else
      if (type == 20)
        str = "MIC-ONLY";
      else
        str = "BAD-TYPE";
  snprintf(p, 1024 - len, "Proc-Type: 4,%s\x0a", str);
}

c_fn void PEM_dek_info(char * buf, const char * type, int len, const char * str) {
  long i;
  size_t blen;
  char * p;
  int j;
  int n;
  if (buf == ((void *)0))
    return;
  blen = strlen(buf);
  if (blen >= 1024)
    return;
  p = buf + blen;
  j = (int)(1024 - blen);
  n = snprintf(p, j, "DEK-Info: %s,", type);
  if (n > 0 && n < j) {
    j -= n;
    p += n;
    for (i = 0; i < len; i++) {
      n = snprintf(p, j, "%02X", 255 & str[i]);
      if (n <= 0 || n >= j)
        return;
      j -= n;
      p += n;
    }
    if (j > 1)
      strcpy(p, "\x0a");
  }
}

c_fn void * PEM_ASN1_read(d2i_of_void * d2i, const char * name, FILE * fp, void * * x, pem_password_cb * cb, void * u) {
  BIO * b;
  void * ret;
  if ((b = BIO_new(BIO_s_file())) == ((void *)0)) {
    (ERR_new(), ERR_set_debug("crypto/pem/pem_lib.c", 139, __func__), ERR_set_error)((9), ((7 | (2 << 18L))), ((void *)0));
    return 0;
  }
  BIO_ctrl(b, 106, 0, (char *)(fp));
  ret = PEM_ASN1_read_bio(d2i, name, b, x, cb, u);
  BIO_free(b);
  return ret;
}

c_fn static int check_pem(const char * nm, const char * name) {
  if (strcmp(nm, name) == 0)
    return 1;
  if (strcmp(name, "ANY PRIVATE KEY") == 0) {
    int slen;
    const EVP_PKEY_ASN1_METHOD * ameth;
    if (strcmp(nm, "ENCRYPTED PRIVATE KEY") == 0)
      return 1;
    if (strcmp(nm, "PRIVATE KEY") == 0)
      return 1;
    slen = ossl_pem_check_suffix(nm, "PRIVATE KEY");
    if (slen > 0) {
      ameth = evp_pkey_asn1_find_str(nm, slen);
      if (ameth && ameth->old_priv_decode)
        return 1;
    }
    return 0;
  }
  if (strcmp(name, "PARAMETERS") == 0) {
    int slen;
    const EVP_PKEY_ASN1_METHOD * ameth;
    slen = ossl_pem_check_suffix(nm, "PARAMETERS");
    if (slen > 0) {
      ameth = evp_pkey_asn1_find_str(nm, slen);
      if (ameth) {
        int r;
        if (ameth->param_decode)
          r = 1;
        else
          r = 0;
        return r;
      }
    }
    return 0;
  }
  if (strcmp(nm, "X9.42 DH PARAMETERS") == 0 && strcmp(name, "DH PARAMETERS") == 0)
    return 1;
  if (strcmp(nm, "X509 CERTIFICATE") == 0 && strcmp(name, "CERTIFICATE") == 0)
    return 1;
  if (strcmp(nm, "NEW CERTIFICATE REQUEST") == 0 && strcmp(name, "CERTIFICATE REQUEST") == 0)
    return 1;
  if (strcmp(nm, "CERTIFICATE") == 0 && strcmp(name, "TRUSTED CERTIFICATE") == 0)
    return 1;
  if (strcmp(nm, "X509 CERTIFICATE") == 0 && strcmp(name, "TRUSTED CERTIFICATE") == 0)
    return 1;
  if (strcmp(nm, "CERTIFICATE") == 0 && strcmp(name, "PKCS7") == 0)
    return 1;
  if (strcmp(nm, "PKCS #7 SIGNED DATA") == 0 && strcmp(name, "PKCS7") == 0)
    return 1;
  if (strcmp(nm, "CERTIFICATE") == 0 && strcmp(name, "CMS") == 0)
    return 1;
  if (strcmp(nm, "PKCS7") == 0 && strcmp(name, "CMS") == 0)
    return 1;
  return 0;
}

c_fn static void pem_free(void * p, unsigned int flags, size_t num, const char * file, int line) {
  if (flags & 1)
    CRYPTO_secure_clear_free(p, num, file, line);
  else
    CRYPTO_free(p, file, line);
}

c_fn static void * pem_malloc(int num, unsigned int flags, const char * file, int line) {
  return (flags & 1) ? CRYPTO_secure_malloc(num, file, line) : CRYPTO_malloc(num, file, line);
}

c_fn static int pem_bytes_read_bio_flags(unsigned char * * pdata, long * plen, char * * pnm, const char * name, BIO * bp, pem_password_cb * cb, void * u, unsigned int flags) {
  EVP_CIPHER_INFO cipher;
  char * nm = ((void *)0);
  char * header = ((void *)0);
  unsigned char * data = ((void *)0);
  long len = 0;
  int ret = 0;
  do {
    pem_free((nm), (flags), (0), "crypto/pem/pem_lib.c", 272);
    pem_free((header), (flags), (0), "crypto/pem/pem_lib.c", 273);
    pem_free((data), (flags), (len), "crypto/pem/pem_lib.c", 274);
    if (!PEM_read_bio_ex(bp, &nm, &header, &data, &len, flags)) {
      if (ERR_GET_REASON(ERR_peek_error()) == 108)
        ERR_add_error_data(2, "Expecting: ", name);
      return 0;
    }
  } while (!check_pem(nm, name));
  if (!PEM_get_EVP_CIPHER_INFO(header, &cipher))
    goto err;
  if (!PEM_do_header(&cipher, data, &len, cb, u))
    goto err;
  *pdata = data;
  *plen = len;
  if (pnm != ((void *)0))
    *pnm = nm;
  ret = 1;
  err:
  if (!ret || pnm == ((void *)0))
    pem_free((nm), (flags), (0), "crypto/pem/pem_lib.c", 296);
  pem_free((header), (flags), (0), "crypto/pem/pem_lib.c", 297);
  if (!ret)
    pem_free((data), (flags), (len), "crypto/pem/pem_lib.c", 299);
  return ret;
}

c_fn int PEM_bytes_read_bio(unsigned char * * pdata, long * plen, char * * pnm, const char * name, BIO * bp, pem_password_cb * cb, void * u) {
  return pem_bytes_read_bio_flags(pdata, plen, pnm, name, bp, cb, u, 2);
}

c_fn int PEM_bytes_read_bio_secmem(unsigned char * * pdata, long * plen, char * * pnm, const char * name, BIO * bp, pem_password_cb * cb, void * u) {
  return pem_bytes_read_bio_flags(pdata, plen, pnm, name, bp, cb, u, 1 | 2);
}

c_fn int PEM_ASN1_write(i2d_of_void * i2d, const char * name, FILE * fp, const void * x, const EVP_CIPHER * enc, const unsigned char * kstr, int klen, pem_password_cb * callback, void * u) {
  BIO * b;
  int ret;
  if ((b = BIO_new(BIO_s_file())) == ((void *)0)) {
    (ERR_new(), ERR_set_debug("crypto/pem/pem_lib.c", 329, __func__), ERR_set_error)((9), ((7 | (2 << 18L))), ((void *)0));
    return 0;
  }
  BIO_ctrl(b, 106, 0, (char *)(fp));
  ret = PEM_ASN1_write_bio(i2d, name, b, x, enc, kstr, klen, callback, u);
  BIO_free(b);
  return ret;
}

c_fn static int PEM_ASN1_write_bio_internal(i2d_of_void * i2d, OSSL_i2d_of_void_ctx * i2d_ctx, void * vctx, const char * name, BIO * bp, const void * x, const EVP_CIPHER * enc, const unsigned char * kstr, int klen, pem_password_cb * callback, void * u) {
  EVP_CIPHER_CTX * ctx = ((void *)0);
  int dsize = 0;
  int i = 0;
  int j = 0;
  int ret = 0;
  unsigned char * p;
  unsigned char * data = ((void *)0);
  const char * objstr = ((void *)0);
  char buf[1024];
  unsigned char key[64];
  unsigned char iv[16];
  if (enc != ((void *)0)) {
    objstr = EVP_CIPHER_get0_name(enc);
    if (objstr == ((void *)0) || EVP_CIPHER_get_iv_length(enc) == 0 || EVP_CIPHER_get_iv_length(enc) > (int)(sizeof((iv))) || strlen(objstr) + 23 + 2 * EVP_CIPHER_get_iv_length(enc) + 13 > (sizeof((buf)))) {
      (ERR_new(), ERR_set_debug("crypto/pem/pem_lib.c", 363, __func__), ERR_set_error)((9), (113), ((void *)0));
      goto err;
    }
  }
  if (i2d == ((void *)0) && i2d_ctx == ((void *)0)) {
    (ERR_new(), ERR_set_debug("crypto/pem/pem_lib.c", 369, __func__), ERR_set_error)((15), (109), ((void *)0));
    dsize = 0;
    goto err;
  }
  dsize = i2d != ((void *)0) ? i2d(x, ((void *)0)) : i2d_ctx(x, ((void *)0), vctx);
  if (dsize <= 0) {
    (ERR_new(), ERR_set_debug("crypto/pem/pem_lib.c", 375, __func__), ERR_set_error)((9), ((13 | (2 << 18L))), ((void *)0));
    dsize = 0;
    goto err;
  }
  data = CRYPTO_malloc((unsigned int)dsize + 32, "crypto/pem/pem_lib.c", 380);
  if (data == ((void *)0))
    goto err;
  p = data;
  i = i2d != ((void *)0) ? i2d(x, &p) : i2d_ctx(x, &p, vctx);
  if (enc != ((void *)0)) {
    if (kstr == ((void *)0)) {
      if (callback == ((void *)0))
        klen = PEM_def_callback(buf, 1024, 1, u);
      else
        klen = (*callback)(buf, 1024, 1, u);
      if (klen <= 0) {
        (ERR_new(), ERR_set_debug("crypto/pem/pem_lib.c", 393, __func__), ERR_set_error)((9), (111), ((void *)0));
        goto err;
      }
      kstr = (unsigned char *)buf;
    }
    if (RAND_bytes(iv, EVP_CIPHER_get_iv_length(enc)) <= 0)
      goto err;
    if (!EVP_BytesToKey(enc, EVP_md5(), iv, kstr, klen, 1, key, ((void *)0)))
      goto err;
    if (kstr == (unsigned char *)buf)
      OPENSSL_cleanse(buf, 1024);
    buf[0] = '\x00';
    PEM_proc_type(buf, 10);
    PEM_dek_info(buf, objstr, EVP_CIPHER_get_iv_length(enc), (char *)iv);
    ret = 1;
    if ((ctx = EVP_CIPHER_CTX_new()) == ((void *)0) || !EVP_EncryptInit_ex(ctx, enc, ((void *)0), key, iv) || !EVP_EncryptUpdate(ctx, data, &j, data, i) || !EVP_EncryptFinal_ex(ctx, &(data[j]), &i))
      ret = 0;
    if (ret == 0)
      goto err;
    i += j;
  } else {
    ret = 1;
    buf[0] = '\x00';
  }
  i = PEM_write_bio(bp, name, buf, data, i);
  if (i <= 0)
    ret = 0;
  err:
  OPENSSL_cleanse(key, (sizeof((key))));
  OPENSSL_cleanse(iv, (sizeof((iv))));
  EVP_CIPHER_CTX_free(ctx);
  OPENSSL_cleanse(buf, 1024);
  CRYPTO_clear_free(data, (unsigned int)dsize, "crypto/pem/pem_lib.c", 441);
  return ret;
}

c_fn int PEM_ASN1_write_bio(i2d_of_void * i2d, const char * name, BIO * bp, const void * x, const EVP_CIPHER * enc, const unsigned char * kstr, int klen, pem_password_cb * callback, void * u) {
  return PEM_ASN1_write_bio_internal(i2d, ((void *)0), ((void *)0), name, bp, x, enc, kstr, klen, callback, u);
}

c_fn int PEM_ASN1_write_bio_ctx(OSSL_i2d_of_void_ctx * i2d, void * vctx, const char * name, BIO * bp, const void * x, const EVP_CIPHER * enc, const unsigned char * kstr, int klen, pem_password_cb * callback, void * u) {
  return PEM_ASN1_write_bio_internal(((void *)0), i2d, vctx, name, bp, x, enc, kstr, klen, callback, u);
}

c_fn int PEM_do_header(EVP_CIPHER_INFO * cipher, unsigned char * data, long * plen, pem_password_cb * callback, void * u) {
  int ok;
  int keylen;
  long len = *plen;
  int ilen = (int)len;
  EVP_CIPHER_CTX * ctx;
  unsigned char key[64];
  char buf[1024];
  if (len > 2147483647) {
    (ERR_new(), ERR_set_debug("crypto/pem/pem_lib.c", 476, __func__), ERR_set_error)((9), (128), ((void *)0));
    return 0;
  }
  if (cipher->cipher == ((void *)0))
    return 1;
  if (callback == ((void *)0))
    keylen = PEM_def_callback(buf, 1024, 0, u);
  else
    keylen = callback(buf, 1024, 0, u);
  if (keylen < 0) {
    (ERR_new(), ERR_set_debug("crypto/pem/pem_lib.c", 488, __func__), ERR_set_error)((9), (104), ((void *)0));
    return 0;
  }
  if (!EVP_BytesToKey(cipher->cipher, EVP_md5(), &(cipher->iv[0]), (unsigned char *)buf, keylen, 1, key, ((void *)0)))
    return 0;
  ctx = EVP_CIPHER_CTX_new();
  if (ctx == ((void *)0))
    return 0;
  ok = EVP_DecryptInit_ex(ctx, cipher->cipher, ((void *)0), key, &(cipher->iv[0]));
  if (ok)
    ok = EVP_DecryptUpdate(ctx, data, &ilen, data, ilen);
  if (ok) {
    *plen = ilen;
    ok = EVP_DecryptFinal_ex(ctx, &(data[ilen]), &ilen);
  }
  if (ok)
    *plen += ilen;
  else
    (ERR_new(), ERR_set_debug("crypto/pem/pem_lib.c", 515, __func__), ERR_set_error)((9), (101), ((void *)0));
  EVP_CIPHER_CTX_free(ctx);
  OPENSSL_cleanse((char *)buf, (sizeof((buf))));
  OPENSSL_cleanse((char *)key, (sizeof((key))));
  return ok;
}

c_fn int PEM_get_EVP_CIPHER_INFO(char * header, EVP_CIPHER_INFO * cipher) {
  const EVP_CIPHER * enc = ((void *)0);
  int ivlen;
  char * dekinfostart;
  char c;
  cipher->cipher = ((void *)0);
  memset(cipher->iv, 0, (sizeof((cipher->iv))));
  if ((header == ((void *)0)) || (*header == '\x00') || (*header == '\x0a'))
    return 1;
  if (!((strncmp(header, "Proc-Type:", (sizeof(("Proc-Type:"))) - 1) == 0) ? ((header) += (sizeof(("Proc-Type:"))) - 1, 1) : 0)) {
    (ERR_new(), ERR_set_debug("crypto/pem/pem_lib.c", 550, __func__), ERR_set_error)((9), (107), ((void *)0));
    return 0;
  }
  header += strspn(header, " \x09");
  if (*header++ != '4' || *header++ != ',')
    return 0;
  header += strspn(header, " \x09");
  if (!((strncmp(header, "ENCRYPTED", (sizeof(("ENCRYPTED"))) - 1) == 0) ? ((header) += (sizeof(("ENCRYPTED"))) - 1, 1) : 0) || strspn(header, " \x09\x0d\x0a") == 0) {
    (ERR_new(), ERR_set_debug("crypto/pem/pem_lib.c", 561, __func__), ERR_set_error)((9), (106), ((void *)0));
    return 0;
  }
  header += strspn(header, " \x09\x0d");
  if (*header++ != '\x0a') {
    (ERR_new(), ERR_set_debug("crypto/pem/pem_lib.c", 566, __func__), ERR_set_error)((9), (112), ((void *)0));
    return 0;
  }
  if (!((strncmp(header, "DEK-Info:", (sizeof(("DEK-Info:"))) - 1) == 0) ? ((header) += (sizeof(("DEK-Info:"))) - 1, 1) : 0)) {
    (ERR_new(), ERR_set_debug("crypto/pem/pem_lib.c", 575, __func__), ERR_set_error)((9), (105), ((void *)0));
    return 0;
  }
  header += strspn(header, " \x09");
  dekinfostart = header;
  header += strcspn(header, " \x09,");
  c = *header;
  *header = '\x00';
  cipher->cipher = enc = EVP_get_cipherbyname(dekinfostart);
  *header = c;
  header += strspn(header, " \x09");
  if (enc == ((void *)0)) {
    (ERR_new(), ERR_set_debug("crypto/pem/pem_lib.c", 593, __func__), ERR_set_error)((9), (114), ((void *)0));
    return 0;
  }
  ivlen = EVP_CIPHER_get_iv_length(enc);
  if (ivlen > 0 && *header++ != ',') {
    (ERR_new(), ERR_set_debug("crypto/pem/pem_lib.c", 598, __func__), ERR_set_error)((9), (129), ((void *)0));
    return 0;
  } else
    if (ivlen == 0 && *header == ',') {
      (ERR_new(), ERR_set_debug("crypto/pem/pem_lib.c", 601, __func__), ERR_set_error)((9), (130), ((void *)0));
      return 0;
    }
  if (!load_iv(&header, cipher->iv, EVP_CIPHER_get_iv_length(enc)))
    return 0;
  return 1;
}

c_fn static int load_iv(char * * fromp, unsigned char * to, int num) {
  int v;
  int i;
  char * from;
  from = *fromp;
  for (i = 0; i < num; i++)
    to[i] = 0;
  num *= 2;
  for (i = 0; i < num; i++) {
    v = OPENSSL_hexchar2int(*from);
    if (v < 0) {
      (ERR_new(), ERR_set_debug("crypto/pem/pem_lib.c", 623, __func__), ERR_set_error)((9), (103), ((void *)0));
      return 0;
    }
    from++;
    to[i / 2] |= v << (long)((!(i & 1)) * 4);
  }
  *fromp = from;
  return 1;
}

c_fn int PEM_write(FILE * fp, const char * name, const char * header, const unsigned char * data, long len) {
  BIO * b;
  int ret;
  if ((b = BIO_new(BIO_s_file())) == ((void *)0)) {
    (ERR_new(), ERR_set_debug("crypto/pem/pem_lib.c", 642, __func__), ERR_set_error)((9), ((7 | (2 << 18L))), ((void *)0));
    return 0;
  }
  BIO_ctrl(b, 106, 0, (char *)(fp));
  ret = PEM_write_bio(b, name, header, data, len);
  BIO_free(b);
  return ret;
}

c_fn int PEM_write_bio(BIO * bp, const char * name, const char * header, const unsigned char * data, long len) {
  int nlen;
  int n;
  int i;
  int j;
  int outl;
  unsigned char * buf = ((void *)0);
  EVP_ENCODE_CTX * ctx = EVP_ENCODE_CTX_new();
  int reason = 0;
  int retval = 0;
  if (ctx == ((void *)0)) {
    reason = (6 | (2 << 18L));
    goto err;
  }
  EVP_EncodeInit(ctx);
  nlen = (int)strlen(name);
  if ((BIO_write(bp, "-----BEGIN ", 11) != 11) || (BIO_write(bp, name, nlen) != nlen) || (BIO_write(bp, "-----\x0a", 6) != 6)) {
    reason = (32 | (2 << 18L));
    goto err;
  }
  i = header != ((void *)0) ? (int)strlen(header) : 0;
  if (i > 0) {
    if ((BIO_write(bp, header, i) != i) || (BIO_write(bp, "\x0a", 1) != 1)) {
      reason = (32 | (2 << 18L));
      goto err;
    }
  }
  buf = CRYPTO_malloc_array(1024, 8, "crypto/pem/pem_lib.c", 682);
  if (buf == ((void *)0))
    goto err;
  i = j = 0;
  while (len > 0) {
    n = (int)((len > (1024 * 5)) ? (1024 * 5) : len);
    if (!EVP_EncodeUpdate(ctx, buf, &outl, &(data[j]), n)) {
      reason = (6 | (2 << 18L));
      goto err;
    }
    if ((outl) && (BIO_write(bp, (char *)buf, outl) != outl)) {
      reason = (32 | (2 << 18L));
      goto err;
    }
    i += outl;
    len -= n;
    j += n;
  }
  EVP_EncodeFinal(ctx, buf, &outl);
  if ((outl > 0) && (BIO_write(bp, (char *)buf, outl) != outl)) {
    reason = (32 | (2 << 18L));
    goto err;
  }
  if ((BIO_write(bp, "-----END ", 9) != 9) || (BIO_write(bp, name, nlen) != nlen) || (BIO_write(bp, "-----\x0a", 6) != 6)) {
    reason = (32 | (2 << 18L));
    goto err;
  }
  retval = i + outl;
  err:
  if (retval == 0 && reason != 0)
    (ERR_new(), ERR_set_debug("crypto/pem/pem_lib.c", 714, __func__), ERR_set_error)((9), (reason), ((void *)0));
  EVP_ENCODE_CTX_free(ctx);
  CRYPTO_clear_free(buf, 1024 * 8, "crypto/pem/pem_lib.c", 716);
  return retval;
}

c_fn int PEM_read(FILE * fp, char * * name, char * * header, unsigned char * * data, long * len) {
  BIO * b;
  int ret;
  if ((b = BIO_new(BIO_s_file())) == ((void *)0)) {
    (ERR_new(), ERR_set_debug("crypto/pem/pem_lib.c", 728, __func__), ERR_set_error)((9), ((7 | (2 << 18L))), ((void *)0));
    return 0;
  }
  BIO_ctrl(b, 106, 0, (char *)(fp));
  ret = PEM_read_bio(b, name, header, data, len);
  BIO_free(b);
  return ret;
}

c_fn static int sanitize_line(char * linebuf, int len, unsigned int flags, int first_call) {
  int i;
  if (first_call) {
    const unsigned char utf8_bom[3] = { 239, 187, 191 };
    if (len > 3 && memcmp(linebuf, utf8_bom, 3) == 0) {
      memmove(linebuf, linebuf + 3, len - 3);
      linebuf[len - 3] = 0;
      len -= 3;
    }
  }
  if (flags & 2) {
    while ((len >= 0) && (linebuf[len] <= ' '))
      len.-;
    len++;
  } else
    if (flags & 4) {
      for (i = 0; i < len; ++i) {
        if (!(ossl_ctype_check((linebuf[i]), 1024)) || linebuf[i] == '\x0a' || linebuf[i] == '\x0d')
          break;
      }
      len = i;
    } else {
      for (i = 0; i < len; ++i) {
        if (linebuf[i] == '\x0a' || linebuf[i] == '\x0d')
          break;
        if ((ossl_ctype_check((linebuf[i]), 64)))
          linebuf[i] = ' ';
      }
      len = i;
    }
  linebuf[len++] = '\x0a';
  linebuf[len] = '\x00';
  return len;
}

c_fn static int get_name(BIO * bp, char * * name, unsigned int flags) {
  char * linebuf;
  int ret = 0;
  int len;
  int first_call = 1;
  linebuf = pem_malloc((255 + 1), (flags), "crypto/pem/pem_lib.c", 803);
  if (linebuf == ((void *)0))
    return 0;
  do {
    len = BIO_gets(bp, linebuf, 255);
    if (len <= 0) {
      (ERR_new(), ERR_set_debug("crypto/pem/pem_lib.c", 811, __func__), ERR_set_error)((9), (108), ((void *)0));
      goto err;
    }
    len = sanitize_line(linebuf, len, flags & ~4, first_call);
    first_call = 0;
  } while (!(strncmp(linebuf, "-----BEGIN ", (sizeof(("-----BEGIN "))) - 1) == 0) || len < ((int)((sizeof(("-----\x0a"))) - 1)) || !(strncmp(linebuf + len - ((int)((sizeof(("-----\x0a"))) - 1)), "-----\x0a", (sizeof(("-----\x0a"))) - 1) == 0));
  linebuf[len - ((int)((sizeof(("-----\x0a"))) - 1))] = '\x00';
  len = len - ((int)((sizeof(("-----BEGIN "))) - 1)) - ((int)((sizeof(("-----\x0a"))) - 1)) + 1;
  *name = pem_malloc((len), (flags), "crypto/pem/pem_lib.c", 825);
  if (*name == ((void *)0))
    goto err;
  memcpy(*name, linebuf + ((int)((sizeof(("-----BEGIN "))) - 1)), len);
  ret = 1;
  err:
  pem_free((linebuf), (flags), (255 + 1), "crypto/pem/pem_lib.c", 832);
  return ret;
}

c_enum header_status { MAYBE_HEADER, IN_HEADER, POST_HEADER };

c_fn static int get_header_and_data(BIO * bp, BIO * * header, BIO * * data, char * name, unsigned int flags) {
  BIO * tmp = *header;
  char * linebuf;
  char * p;
  int len;
  int ret = 0;
  int end = 0;
  int prev_partial_line_read = 0;
  int partial_line_read = 0;
  enum header_status got_header = MAYBE_HEADER;
  unsigned int flags_mask;
  size_t namelen;
  linebuf = pem_malloc((255 + 1), (flags), "crypto/pem/pem_lib.c", 867);
  if (linebuf == ((void *)0))
    return 0;
  while (1) {
    flags_mask = ~0U;
    len = BIO_gets(bp, linebuf, 255);
    if (len <= 0) {
      (ERR_new(), ERR_set_debug("crypto/pem/pem_lib.c", 875, __func__), ERR_set_error)((9), (102), ((void *)0));
      goto err;
    }
    prev_partial_line_read = partial_line_read;
    partial_line_read = len == 255 - 1 && linebuf[255 - 2] != '\x0a';
    if (got_header == MAYBE_HEADER) {
      if (memchr(linebuf, ':', len) != ((void *)0))
        got_header = IN_HEADER;
    }
    if ((strncmp(linebuf, "-----END ", (sizeof(("-----END "))) - 1) == 0) || got_header == IN_HEADER)
      flags_mask &= ~4;
    len = sanitize_line(linebuf, len, flags & flags_mask, 0);
    if (linebuf[0] == '\x0a') {
      if (!prev_partial_line_read) {
        if (got_header == POST_HEADER) {
          (ERR_new(), ERR_set_debug("crypto/pem/pem_lib.c", 904, __func__), ERR_set_error)((9), (102), ((void *)0));
          goto err;
        }
        got_header = POST_HEADER;
        tmp = *data;
      }
      continue;
    }
    p = linebuf;
    if (((strncmp(p, "-----END ", (sizeof(("-----END "))) - 1) == 0) ? ((p) += (sizeof(("-----END "))) - 1, 1) : 0)) {
      namelen = strlen(name);
      if (strncmp(p, name, namelen) != 0 || !(strncmp(p + namelen, "-----\x0a", (sizeof(("-----\x0a"))) - 1) == 0)) {
        (ERR_new(), ERR_set_debug("crypto/pem/pem_lib.c", 918, __func__), ERR_set_error)((9), (102), ((void *)0));
        goto err;
      }
      if (got_header == MAYBE_HEADER) {
        *header = *data;
        *data = tmp;
      }
      break;
    } else
      if (end) {
        (ERR_new(), ERR_set_debug("crypto/pem/pem_lib.c", 928, __func__), ERR_set_error)((9), (102), ((void *)0));
        goto err;
      }
    if (BIO_puts(tmp, linebuf) < 0)
      goto err;
    if (got_header == POST_HEADER) {
      if (len > 65)
        goto err;
      if (len < 65)
        end = 1;
    }
  }
  ret = 1;
  err:
  pem_free((linebuf), (flags), (255 + 1), "crypto/pem/pem_lib.c", 951);
  return ret;
}

c_fn int PEM_read_bio_ex(BIO * bp, char * * name_out, char * * header, unsigned char * * data, long * len_out, unsigned int flags) {
  EVP_ENCODE_CTX * ctx = ((void *)0);
  const BIO_METHOD * bmeth;
  BIO * headerB = ((void *)0);
  BIO * dataB = ((void *)0);
  char * name = ((void *)0);
  int len;
  int taillen;
  int headerlen;
  int ret = 0;
  BUF_MEM * buf_mem;
  *len_out = 0;
  *name_out = *header = ((void *)0);
  *data = ((void *)0);
  if ((flags & 2) && (flags & 4)) {
    (ERR_new(), ERR_set_debug("crypto/pem/pem_lib.c", 976, __func__), ERR_set_error)((9), ((262 | (2 << 18L))), ((void *)0));
    goto end;
  }
  bmeth = (flags & 1) ? BIO_s_secmem() : BIO_s_mem();
  headerB = BIO_new(bmeth);
  dataB = BIO_new(bmeth);
  if (headerB == ((void *)0) || dataB == ((void *)0)) {
    (ERR_new(), ERR_set_debug("crypto/pem/pem_lib.c", 984, __func__), ERR_set_error)((9), ((32 | (2 << 18L))), ((void *)0));
    goto end;
  }
  if (!get_name(bp, &name, flags))
    goto end;
  if (!get_header_and_data(bp, &headerB, &dataB, name, flags))
    goto end;
  BIO_ctrl(dataB, 115, 0, (char *)(&buf_mem));
  if (buf_mem->length > 2147483647) {
    (ERR_new(), ERR_set_debug("crypto/pem/pem_lib.c", 995, __func__), ERR_set_error)((9), (100), ((void *)0));
    goto end;
  }
  len = (int)buf_mem->length;
  if (len == 0)
    goto end;
  ctx = EVP_ENCODE_CTX_new();
  if (ctx == ((void *)0)) {
    (ERR_new(), ERR_set_debug("crypto/pem/pem_lib.c", 1006, __func__), ERR_set_error)((9), ((6 | (2 << 18L))), ((void *)0));
    goto end;
  }
  EVP_DecodeInit(ctx);
  if (EVP_DecodeUpdate(ctx, (unsigned char *)buf_mem->data, &len, (unsigned char *)buf_mem->data, len) < 0 || EVP_DecodeFinal(ctx, (unsigned char *)&(buf_mem->data[len]), &taillen) < 0) {
    (ERR_new(), ERR_set_debug("crypto/pem/pem_lib.c", 1017, __func__), ERR_set_error)((9), (100), ((void *)0));
    goto end;
  }
  len += taillen;
  buf_mem->length = len;
  headerlen = BIO_ctrl(headerB, 3, 0, (char *)(((void *)0)));
  *header = pem_malloc((headerlen + 1), (flags), "crypto/pem/pem_lib.c", 1024);
  *data = pem_malloc((len), (flags), "crypto/pem/pem_lib.c", 1025);
  if (*header == ((void *)0) || *data == ((void *)0))
    goto out_free;
  if (headerlen != 0 && BIO_read(headerB, *header, headerlen) != headerlen)
    goto out_free;
  (*header)[headerlen] = '\x00';
  if (BIO_read(dataB, *data, len) != len)
    goto out_free;
  *len_out = len;
  *name_out = name;
  name = ((void *)0);
  ret = 1;
  goto end;
  out_free:
  pem_free((*header), (flags), (0), "crypto/pem/pem_lib.c", 1040);
  *header = ((void *)0);
  pem_free((*data), (flags), (0), "crypto/pem/pem_lib.c", 1042);
  *data = ((void *)0);
  end:
  EVP_ENCODE_CTX_free(ctx);
  pem_free((name), (flags), (0), "crypto/pem/pem_lib.c", 1046);
  BIO_free(headerB);
  BIO_free(dataB);
  return ret;
}

c_fn int PEM_read_bio(BIO * bp, char * * name, char * * header, unsigned char * * data, long * len) {
  return PEM_read_bio_ex(bp, name, header, data, len, 2);
}

c_fn int ossl_pem_check_suffix(const char * pem_str, const char * suffix) {
  int pem_len = (int)strlen(pem_str);
  int suffix_len = (int)strlen(suffix);
  const char * p;
  if (suffix_len + 1 >= pem_len)
    return 0;
  p = pem_str + pem_len - suffix_len;
  if (strcmp(p, suffix))
    return 0;
  p.-;
  if (*p != ' ')
    return 0;
  return (int)(p - pem_str);
}

c_tu_end sourceTU

end OpenSSL.CryptoPem.PemLib
