import C99.DSL

set_option maxRecDepth 2000000
set_option maxHeartbeats 0

namespace OpenSSL.CryptoX509.TX509

open C99

c_tu_begin sourceTU "crypto/x509/t_x509.c"


c_typedef unsigned long size_t;

c_typedef unsigned int __uint32_t;

c_typedef long __int64_t;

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

c_typedef __int64_t int64_t;

c_typedef __uint32_t uint32_t;

c_typedef __uint64_t uint64_t;

c_fwd struct stack_st;

c_typedef struct stack_st OPENSSL_STACK;

c_typedef void (*OPENSSL_sk_freefunc)(void *);

c_proto int OPENSSL_sk_num(const OPENSSL_STACK * arg0);

c_proto void * OPENSSL_sk_value(const OPENSSL_STACK * arg0, int arg1);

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

c_fwd struct evp_pkey_asn1_method_st;

c_typedef struct evp_pkey_asn1_method_st EVP_PKEY_ASN1_METHOD;

c_fwd struct evp_keymgmt_st;

c_typedef struct evp_keymgmt_st EVP_KEYMGMT;

c_fwd struct dh_st;

c_fwd struct dsa_st;

c_fwd struct rsa_st;

c_fwd struct ec_key_st;

c_fwd struct ssl_dane_st;

c_typedef struct ssl_dane_st SSL_DANE;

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

c_fwd struct x509_store_st;

c_typedef struct x509_store_st X509_STORE;

c_fwd struct x509_store_ctx_st;

c_typedef struct x509_store_ctx_st X509_STORE_CTX;

c_fwd struct X509_VERIFY_PARAM_st;

c_typedef struct X509_VERIFY_PARAM_st X509_VERIFY_PARAM;

c_fwd struct x509_sig_info_st;

c_typedef struct x509_sig_info_st X509_SIG_INFO;

c_fwd struct pkcs8_priv_key_info_st;

c_typedef struct pkcs8_priv_key_info_st PKCS8_PRIV_KEY_INFO;

c_fwd struct engine_st;

c_typedef struct engine_st ENGINE;

c_fwd struct X509_POLICY_TREE_st;

c_typedef struct X509_POLICY_TREE_st X509_POLICY_TREE;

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

c_typedef_fn int OSSL_CALLBACK(const OSSL_PARAM *, void *);

c_typedef void CRYPTO_RWLOCK;

c_fwd struct stack_st_void;

c_struct crypto_ex_data_st {
  OSSL_LIB_CTX * ctx;
  struct stack_st_void * sk;
};

c_fwd struct stack_st_void;

c_pp "void * CRYPTO_malloc(size_t, const char *, int) __attribute__((malloc));"
c_proto void * CRYPTO_malloc(size_t num, const char * file, int line);

c_proto void CRYPTO_free(void * ptr, const char * file, int line);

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

c_proto int BIO_write(BIO * b, const void * data, int dlen);

c_proto int BIO_puts(BIO * bp, const char * buf);

c_proto int BIO_indent(BIO * b, int indent, int max);

c_proto long BIO_ctrl(BIO * bp, int cmd, long larg, void * parg);

c_proto const BIO_METHOD * BIO_s_mem(void);

c_proto int BIO_printf(BIO * bio, const char * format, ...);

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

c_pp "__attribute__((unused))"
c_fn static inline const OPENSSL_STACK * ossl_check_const_ASN1_OBJECT_sk_type(const struct stack_st_ASN1_OBJECT * sk) {
  return (const OPENSSL_STACK *)sk;
}

c_proto size_t ASN1_STRING_get_length(const ASN1_STRING * x);

c_proto const unsigned char * ASN1_STRING_get0_data(const ASN1_STRING * x);

c_proto int i2a_ASN1_OBJECT(BIO * bp, const ASN1_OBJECT * a);

c_proto int ASN1_INTEGER_get_int64(int64_t * pr, const ASN1_INTEGER * a);

c_proto void ERR_new(void);

c_proto void ERR_set_debug(const char * file, int line, const char * func);

c_proto void ERR_set_error(int lib, int reason, const char * fmt, ...);

c_proto void ERR_print_errors(BIO * bp);

c_proto void ERR_add_error_mem_bio(const char * sep, BIO * bio);

c_proto int ERR_set_mark(void);

c_proto int ERR_pop_to_mark(void);

c_proto int OBJ_obj2nid(const ASN1_OBJECT * o);

c_proto int OBJ_obj2txt(char * buf, int buf_len, const ASN1_OBJECT * a, int no_name);

c_proto int OBJ_find_sigid_algs(int signid, int * pdig_nid, int * ppkey_nid);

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

c_proto int EVP_Digest(const void * data, size_t count, unsigned char * md, unsigned int * size, const EVP_MD * type, ENGINE * impl);

c_proto EVP_MD * EVP_MD_fetch(OSSL_LIB_CTX * ctx, const char * algorithm, const char * properties);

c_proto void EVP_MD_free(EVP_MD * md);

c_proto int EVP_PKEY_print_public(BIO * out, const EVP_PKEY * pkey, int indent, ASN1_PCTX * pctx);

c_fwd struct stack_st_X509;

c_typedef void (*sk_X509_freefunc)(X509 *);

c_pp "__attribute__((unused))"
c_fn static inline const OPENSSL_STACK * ossl_check_const_X509_sk_type(const struct stack_st_X509 * sk) {
  return (const OPENSSL_STACK *)sk;
}

c_pp "__attribute__((unused))"
c_fn static inline OPENSSL_STACK * ossl_check_X509_sk_type(struct stack_st_X509 * sk) {
  return (OPENSSL_STACK *)sk;
}

c_pp "__attribute__((unused))"
c_fn static inline OPENSSL_sk_freefunc ossl_check_X509_freefunc_type(sk_X509_freefunc fr) {
  return (OPENSSL_sk_freefunc)fr;
}

c_fwd struct stack_st_X509_REVOKED;

c_fwd struct stack_st_X509_CRL;

c_struct X509_algor_st {
  ASN1_OBJECT * algorithm;
  ASN1_TYPE * parameter;
};

c_struct X509_val_st {
  ASN1_TIME * notBefore;
  ASN1_TIME * notAfter;
};

c_typedef struct X509_val_st X509_VAL;

c_fwd struct stack_st_X509_NAME_ENTRY;

c_fwd struct stack_st_X509_EXTENSION;

c_fwd struct stack_st_X509_ATTRIBUTE;

c_fwd struct x509_cert_aux_st;

c_typedef struct x509_cert_aux_st X509_CERT_AUX;

c_fwd struct x509_cinf_st;

c_typedef struct x509_cinf_st X509_CINF;

c_fwd struct X509_crl_info_st;

c_typedef struct X509_crl_info_st X509_CRL_INFO;

c_fwd struct stack_st_OCSP_RESPONSE;

c_proto int X509_trusted(const X509 * x);

c_proto const struct stack_st_ASN1_OBJECT * X509_get0_trust_objects(const X509 * x);

c_proto const struct stack_st_ASN1_OBJECT * X509_get0_reject_objects(const X509 * x);

c_typedef int (*X509_STORE_CTX_get_issuer_fn)(X509 * *, X509_STORE_CTX *, const X509 *);

c_typedef int (*X509_STORE_CTX_check_issued_fn)(X509_STORE_CTX *, const X509 *, const X509 *);

c_proto struct stack_st_X509 * X509_STORE_get1_all_certs(X509_STORE * xs);

c_proto X509_VERIFY_PARAM * X509_STORE_get0_param(const X509_STORE * xs);

c_proto X509_STORE * X509_STORE_CTX_get0_store(const X509_STORE_CTX * ctx);

c_proto struct stack_st_X509 * X509_STORE_CTX_get0_untrusted(const X509_STORE_CTX * ctx);

c_proto int X509_STORE_CTX_get_error(const X509_STORE_CTX * ctx);

c_proto int X509_STORE_CTX_get_error_depth(const X509_STORE_CTX * ctx);

c_proto X509 * X509_STORE_CTX_get_current_cert(const X509_STORE_CTX * ctx);

c_proto X509_STORE_CTX * X509_STORE_CTX_get0_parent_ctx(const X509_STORE_CTX * ctx);

c_proto X509_VERIFY_PARAM * X509_VERIFY_PARAM_new(void);

c_proto void X509_VERIFY_PARAM_free(X509_VERIFY_PARAM * param);

c_proto char * X509_VERIFY_PARAM_get0_host(X509_VERIFY_PARAM * param, int idx);

c_proto char * X509_VERIFY_PARAM_get0_email(X509_VERIFY_PARAM * param);

c_proto char * X509_VERIFY_PARAM_get1_ip_asc(X509_VERIFY_PARAM * param);

c_proto const char * X509_verify_cert_error_string(long n);

c_proto int X509_signature_dump(BIO * bp, const ASN1_STRING * sig, int indent);

c_proto int X509_signature_print(BIO * bp, const X509_ALGOR * alg, const ASN1_STRING * sig);

c_proto int X509_check_certificate_times(const X509_VERIFY_PARAM * vpm, const X509 * x, int * error);

c_proto extern int i2d_X509_NAME(const X509_NAME * a, unsigned char * * out);

c_proto extern void X509_free(X509 * a);

c_proto void X509_get0_signature(const ASN1_BIT_STRING * * psig, const X509_ALGOR * * palg, const X509 * x);

c_proto const unsigned char * X509_alias_get0(const X509 * x, int * len);

c_proto const unsigned char * X509_keyid_get0(const X509 * x, int * len);

c_proto long X509_get_version(const X509 * x);

c_proto const ASN1_INTEGER * X509_get0_serialNumber(const X509 * x);

c_proto const X509_NAME * X509_get_issuer_name(const X509 * a);

c_proto const X509_NAME * X509_get_subject_name(const X509 * a);

c_proto const ASN1_TIME * X509_get0_notBefore(const X509 * x);

c_proto const ASN1_TIME * X509_get0_notAfter(const X509 * x);

c_proto EVP_PKEY * X509_get0_pubkey(const X509 * x);

c_proto const X509_PUBKEY * X509_get_X509_PUBKEY(const X509 * x);

c_proto const struct stack_st_X509_EXTENSION * X509_get0_extensions(const X509 * x);

c_proto void X509_get0_uids(const X509 * x, const ASN1_BIT_STRING * * piuid, const ASN1_BIT_STRING * * psuid);

c_proto const X509_ALGOR * X509_get0_tbs_sigalg(const X509 * x);

c_proto const ASN1_BIT_STRING * X509_get0_pubkey_bitstr(const X509 * x);

c_proto void OSSL_STACK_OF_X509_free(struct stack_st_X509 * certs);

c_proto int X509_aux_print(BIO * out, const X509 * x, int indent);

c_proto int X509_print_ex_fp(FILE * bp, const X509 * x, unsigned long nmflag, unsigned long cflag);

c_proto int X509_NAME_print_ex(BIO * out, const X509_NAME * nm, int indent, unsigned long flags);

c_proto int X509_print_ex(BIO * bp, const X509 * x, unsigned long nmflag, unsigned long cflag);

c_proto int X509_PUBKEY_get0_param(ASN1_OBJECT * * ppkalg, const unsigned char * * pk, int * ppklen, X509_ALGOR * * pa, const X509_PUBKEY * pub);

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

c_proto int X509V3_extensions_print(BIO * out, const char * title, const struct stack_st_X509_EXTENSION * exts, unsigned long flag, int indent);

c_proto int X509_check_issued(const X509 * issuer, const X509 * subject);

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

c_proto int ossl_asn1_time_print_ex(BIO * bp, const ASN1_TIME * tm, unsigned long flags);

c_typedef struct {
  _Atomic(int) val;
} CRYPTO_REF_COUNT;

c_fwd struct ecx_key_st;

c_typedef struct ecx_key_st ECX_KEY;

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

c_struct x509_store_ctx_st {
  X509_STORE * store;
  X509 * cert;
  struct stack_st_X509 * untrusted;
  struct stack_st_X509_CRL * crls;
  struct stack_st_OCSP_RESPONSE * ocsp_resp;
  X509_VERIFY_PARAM * param;
  void * other_ctx;
  int (*verify)(X509_STORE_CTX *);
  int (*verify_cb)(int, X509_STORE_CTX *);
  X509_STORE_CTX_get_issuer_fn get_issuer;
  X509_STORE_CTX_check_issued_fn check_issued;
  int (*check_revocation)(X509_STORE_CTX *);
  int (*get_crl)(X509_STORE_CTX *, X509_CRL * *, X509 *);
  int (*check_crl)(X509_STORE_CTX *, X509_CRL *);
  int (*cert_crl)(X509_STORE_CTX *, X509_CRL *, X509 *);
  int (*check_policy)(X509_STORE_CTX *);
  struct stack_st_X509 * (*lookup_certs)(const X509_STORE_CTX *, const X509_NAME *);
  struct stack_st_X509_CRL * (*lookup_crls)(const X509_STORE_CTX *, const X509_NAME *);
  int (*cleanup)(X509_STORE_CTX *);
  int valid;
  int num_untrusted;
  struct stack_st_X509 * chain;
  X509_POLICY_TREE * tree;
  int explicit_policy;
  int error_depth;
  int error;
  X509 * current_cert;
  X509 * current_issuer;
  X509_CRL * current_crl;
  int current_crl_score;
  unsigned int current_reasons;
  X509_STORE_CTX * parent;
  CRYPTO_EX_DATA ex_data;
  SSL_DANE * dane;
  int bare_ta_signed;
  EVP_PKEY * rpk;
  OSSL_LIB_CTX * libctx;
  char * propq;
};

c_struct pkcs8_priv_key_info_st {
  ASN1_INTEGER * version;
  X509_ALGOR * pkeyalg;
  ASN1_OCTET_STRING * pkey;
  struct stack_st_X509_ATTRIBUTE * attributes;
  ASN1_OCTET_STRING * kpub;
};

c_proto int ossl_x509_print_ex_brief(BIO * bio, const X509 * cert, unsigned long neg_cflags);

c_proto void ossl_x509_get0_libctx(const X509 * x, OSSL_LIB_CTX * * libctx, const char * * propq);

c_proto int ossl_serial_number_print(BIO * out, const ASN1_INTEGER * bs, int indent);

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

c_proto const EVP_PKEY_ASN1_METHOD * evp_pkey_asn1_find(int type);

c_fn void OSSL_STACK_OF_X509_free(struct stack_st_X509 * certs) {
  OPENSSL_sk_pop_free(ossl_check_X509_sk_type(certs), ossl_check_X509_freefunc_type(X509_free));
}

c_fn int X509_print_fp(FILE * fp, const X509 * x) {
  return X509_print_ex_fp(fp, x, 0, 0);
}

c_fn int X509_print_ex_fp(FILE * fp, const X509 * x, unsigned long nmflag, unsigned long cflag) {
  BIO * b;
  int ret;
  if ((b = BIO_new(BIO_s_file())) == ((void *)0)) {
    (ERR_new(), ERR_set_debug("crypto/x509/t_x509.c", 38, __func__), ERR_set_error)((11), ((7 | (2 << 18L))), ((void *)0));
    return 0;
  }
  BIO_ctrl(b, 106, 0, (char *)(fp));
  ret = X509_print_ex(b, x, nmflag, cflag);
  BIO_free(b);
  return ret;
}

c_fn int X509_print(BIO * bp, const X509 * x) {
  return X509_print_ex(bp, x, 0, 0);
}

c_fn int X509_print_ex(BIO * bp, const X509 * x, unsigned long nmflags, unsigned long cflag) {
  long l;
  int ret = 0;
  char mlch = ' ';
  int nmindent = 0;
  int printok = 0;
  EVP_PKEY * pkey = ((void *)0);
  if ((nmflags & (15 << 16)) == (4 << 16)) {
    mlch = '\x0a';
    nmindent = 12;
  }
  if (nmflags == 0)
    printok = 1;
  if (!(cflag & 1L)) {
    if (BIO_write(bp, "Certificate:\x0a", 13) <= 0)
      goto err;
    if (BIO_write(bp, "    Data:\x0a", 10) <= 0)
      goto err;
  }
  if (!(cflag & (1L << 1))) {
    l = X509_get_version(x);
    if (l >= 0 && l <= 2) {
      if (BIO_printf(bp, "%8sVersion: %ld (0x%lx)\x0a", "", l + 1, (unsigned long)l) <= 0)
        goto err;
    } else {
      if (BIO_printf(bp, "%8sVersion: Unknown (%ld)\x0a", "", l) <= 0)
        goto err;
    }
  }
  if (!(cflag & (1L << 2))) {
    const ASN1_INTEGER * bs = X509_get0_serialNumber(x);
    if (BIO_write(bp, "        Serial Number:", 22) <= 0)
      goto err;
    if (ossl_serial_number_print(bp, bs, 12) != 0)
      goto err;
    if (BIO_puts(bp, "\x0a") <= 0)
      goto err;
  }
  if (!(cflag & (1L << 3))) {
    const X509_ALGOR * tsig_alg = X509_get0_tbs_sigalg(x);
    if (BIO_puts(bp, "    ") <= 0)
      goto err;
    if (X509_signature_print(bp, tsig_alg, ((void *)0)) <= 0)
      goto err;
  }
  if (!(cflag & (1L << 4))) {
    if (BIO_printf(bp, "        Issuer:%c", mlch) <= 0)
      goto err;
    if (X509_NAME_print_ex(bp, X509_get_issuer_name(x), nmindent, nmflags) < printok)
      goto err;
    if (BIO_write(bp, "\x0a", 1) <= 0)
      goto err;
  }
  if (!(cflag & (1L << 5))) {
    if (BIO_write(bp, "        Validity\x0a", 17) <= 0)
      goto err;
    if (BIO_write(bp, "            Not Before: ", 24) <= 0)
      goto err;
    if (ossl_asn1_time_print_ex(bp, X509_get0_notBefore(x), 0UL) == 0)
      goto err;
    if (BIO_write(bp, "\x0a            Not After : ", 25) <= 0)
      goto err;
    if (ossl_asn1_time_print_ex(bp, X509_get0_notAfter(x), 0UL) == 0)
      goto err;
    if (BIO_write(bp, "\x0a", 1) <= 0)
      goto err;
  }
  if (!(cflag & (1L << 6))) {
    if (BIO_printf(bp, "        Subject:%c", mlch) <= 0)
      goto err;
    if (X509_NAME_print_ex(bp, X509_get_subject_name(x), nmindent, nmflags) < printok)
      goto err;
    if (BIO_write(bp, "\x0a", 1) <= 0)
      goto err;
  }
  if (!(cflag & (1L << 7))) {
    const X509_PUBKEY * xpkey = X509_get_X509_PUBKEY(x);
    ASN1_OBJECT * xpoid;
    X509_PUBKEY_get0_param(&xpoid, ((void *)0), ((void *)0), ((void *)0), xpkey);
    if (BIO_write(bp, "        Subject Public Key Info:\x0a", 33) <= 0)
      goto err;
    if (BIO_printf(bp, "%12sPublic Key Algorithm: ", "") <= 0)
      goto err;
    if (i2a_ASN1_OBJECT(bp, xpoid) <= 0)
      goto err;
    if (BIO_puts(bp, "\x0a") <= 0)
      goto err;
    pkey = X509_get0_pubkey(x);
    if (pkey == ((void *)0)) {
      BIO_printf(bp, "%12sUnable to load Public Key\x0a", "");
      ERR_print_errors(bp);
    } else {
      EVP_PKEY_print_public(bp, pkey, 16, ((void *)0));
    }
  }
  if (!(cflag & (1L << 12))) {
    const ASN1_BIT_STRING * iuid;
    const ASN1_BIT_STRING * suid;
    X509_get0_uids(x, &iuid, &suid);
    if (iuid != ((void *)0)) {
      if (BIO_printf(bp, "%8sIssuer Unique ID: ", "") <= 0)
        goto err;
      if (!X509_signature_dump(bp, iuid, 12))
        goto err;
    }
    if (suid != ((void *)0)) {
      if (BIO_printf(bp, "%8sSubject Unique ID: ", "") <= 0)
        goto err;
      if (!X509_signature_dump(bp, suid, 12))
        goto err;
    }
  }
  if (!(cflag & (1L << 8)) && !X509V3_extensions_print(bp, "X509v3 extensions", X509_get0_extensions(x), cflag, 8))
    goto err;
  if (!(cflag & (1L << 9))) {
    const X509_ALGOR * sig_alg;
    const ASN1_BIT_STRING * sig;
    X509_get0_signature(&sig, &sig_alg, x);
    if (X509_signature_print(bp, sig_alg, sig) <= 0)
      goto err;
  }
  if (!(cflag & (1L << 10))) {
    if (!X509_aux_print(bp, x, 0))
      goto err;
  }
  ret = 1;
  err:
  return ret;
}

c_fn int X509_ocspid_print(BIO * bp, const X509 * x) {
  unsigned char * der = ((void *)0);
  unsigned char * dertmp;
  int derlen;
  int i;
  unsigned char SHA1md[20];
  const ASN1_BIT_STRING * keybstr;
  const X509_NAME * subj;
  EVP_MD * md = ((void *)0);
  OSSL_LIB_CTX * libctx;
  const char * propq;
  if (x == ((void *)0) || bp == ((void *)0))
    return 0;
  if (BIO_printf(bp, "        Subject OCSP hash: ") <= 0)
    goto err;
  subj = X509_get_subject_name(x);
  derlen = i2d_X509_NAME(subj, ((void *)0));
  if (derlen <= 0)
    goto err;
  if ((der = dertmp = CRYPTO_malloc(derlen, "crypto/x509/t_x509.c", 220)) == ((void *)0))
    goto err;
  if (i2d_X509_NAME(subj, &dertmp) < 0)
    goto err;
  ossl_x509_get0_libctx(x, &libctx, &propq);
  md = EVP_MD_fetch(libctx, "SHA1", propq);
  if (md == ((void *)0))
    goto err;
  if (!EVP_Digest(der, derlen, SHA1md, ((void *)0), md, ((void *)0)))
    goto err;
  for (i = 0; i < 20; i++) {
    if (BIO_printf(bp, "%02X", SHA1md[i]) <= 0)
      goto err;
  }
  CRYPTO_free(der, "crypto/x509/t_x509.c", 235);
  der = ((void *)0);
  if (BIO_printf(bp, "\x0a        Public key OCSP hash: ") <= 0)
    goto err;
  keybstr = X509_get0_pubkey_bitstr(x);
  if (keybstr == ((void *)0))
    goto err;
  if (!EVP_Digest(ASN1_STRING_get0_data(keybstr), ASN1_STRING_get_length(keybstr), SHA1md, ((void *)0), md, ((void *)0)))
    goto err;
  for (i = 0; i < 20; i++) {
    if (BIO_printf(bp, "%02X", SHA1md[i]) <= 0)
      goto err;
  }
  BIO_printf(bp, "\x0a");
  EVP_MD_free(md);
  return 1;
  err:
  CRYPTO_free(der, "crypto/x509/t_x509.c", 261);
  EVP_MD_free(md);
  return 0;
}

c_fn int X509_signature_dump(BIO * bp, const ASN1_STRING * sig, int indent) {
  const unsigned char * s;
  int i;
  int n;
  n = sig->length;
  s = sig->data;
  for (i = 0; i < n; i++) {
    if ((i % 24) == 0) {
      if (i > 0 && BIO_write(bp, "\x0a", 1) <= 0)
        return 0;
      if (BIO_indent(bp, indent, indent) <= 0)
        return 0;
    }
    if (BIO_printf(bp, "%02x%s", s[i], ((i + 1) == n) ? "" : ":") <= 0)
      return 0;
  }
  if (BIO_write(bp, "\x0a", 1) != 1)
    return 0;
  return 1;
}

c_fn int X509_signature_print(BIO * bp, const X509_ALGOR * sigalg, const ASN1_STRING * sig) {
  int sig_nid;
  int indent = 4;
  if (BIO_printf(bp, "%*sSignature Algorithm: ", indent, "") <= 0)
    return 0;
  if (i2a_ASN1_OBJECT(bp, sigalg->algorithm) <= 0)
    return 0;
  if (sig && BIO_printf(bp, "\x0a%*sSignature Value:", indent, "") <= 0)
    return 0;
  sig_nid = OBJ_obj2nid(sigalg->algorithm);
  if (sig_nid != 0) {
    int pkey_nid;
    int dig_nid;
    const EVP_PKEY_ASN1_METHOD * ameth;
    if (OBJ_find_sigid_algs(sig_nid, &dig_nid, &pkey_nid)) {
      ameth = evp_pkey_asn1_find(pkey_nid);
      if (ameth && ameth->sig_print)
        return ameth->sig_print(bp, sigalg, sig, indent + 4, 0);
    }
  }
  if (BIO_write(bp, "\x0a", 1) != 1)
    return 0;
  if (sig)
    return X509_signature_dump(bp, sig, indent + 4);
  return 1;
}

c_fn int X509_aux_print(BIO * out, const X509 * x, int indent) {
  char oidstr[80];
  char first;
  const struct stack_st_ASN1_OBJECT * trust;
  const struct stack_st_ASN1_OBJECT * reject;
  const unsigned char * alias;
  const unsigned char * keyid;
  int keyidlen;
  int i;
  if (X509_trusted(x) == 0)
    return 1;
  trust = X509_get0_trust_objects(x);
  reject = X509_get0_reject_objects(x);
  if (trust) {
    first = 1;
    BIO_printf(out, "%*sTrusted Uses:\x0a%*s", indent, "", indent + 2, "");
    for (i = 0; i < OPENSSL_sk_num(ossl_check_const_ASN1_OBJECT_sk_type(trust)); i++) {
      if (!first)
        BIO_puts(out, ", ");
      else
        first = 0;
      OBJ_obj2txt(oidstr, (sizeof((oidstr))), ((ASN1_OBJECT *)OPENSSL_sk_value(ossl_check_const_ASN1_OBJECT_sk_type(trust), (i))), 0);
      BIO_puts(out, oidstr);
    }
    BIO_puts(out, "\x0a");
  } else
    BIO_printf(out, "%*sNo Trusted Uses.\x0a", indent, "");
  if (reject) {
    first = 1;
    BIO_printf(out, "%*sRejected Uses:\x0a%*s", indent, "", indent + 2, "");
    for (i = 0; i < OPENSSL_sk_num(ossl_check_const_ASN1_OBJECT_sk_type(reject)); i++) {
      if (!first)
        BIO_puts(out, ", ");
      else
        first = 0;
      OBJ_obj2txt(oidstr, (sizeof((oidstr))), ((ASN1_OBJECT *)OPENSSL_sk_value(ossl_check_const_ASN1_OBJECT_sk_type(reject), (i))), 0);
      BIO_puts(out, oidstr);
    }
    BIO_puts(out, "\x0a");
  } else
    BIO_printf(out, "%*sNo Rejected Uses.\x0a", indent, "");
  alias = X509_alias_get0(x, &i);
  if (alias)
    BIO_printf(out, "%*sAlias: %.*s\x0a", indent, "", i, alias);
  keyid = X509_keyid_get0(x, &keyidlen);
  if (keyid) {
    BIO_printf(out, "%*sKey Id: ", indent, "");
    for (i = 0; i < keyidlen; i++)
      BIO_printf(out, "%s%02X", i ? ":" : "", keyid[i]);
    BIO_write(out, "\x0a", 1);
  }
  return 1;
}

c_fn int ossl_x509_print_ex_brief(BIO * bio, const X509 * cert, unsigned long neg_cflags) {
  unsigned long flags = (1 | 2 | 4 | 16 | 256 | 512) | 8 | (2 << 16) | 0;
  X509_VERIFY_PARAM * vpm = X509_VERIFY_PARAM_new();
  int error;
  int ret = 0;
  if (vpm == ((void *)0)) {
    ret = BIO_printf(bio, "    (malloc failed)\x0a") > 0;
    goto err;
  }
  if (cert == ((void *)0)) {
    ret = BIO_printf(bio, "    (no certificate)\x0a") > 0;
    goto err;
  }
  if (BIO_printf(bio, "    certificate\x0a") <= 0 || !X509_print_ex(bio, cert, flags, ~(1L << 6)))
    goto err;
  if (X509_check_issued(cert, cert) == 0) {
    if (BIO_printf(bio, "        self-issued\x0a") <= 0)
      goto err;
  } else {
    if (BIO_printf(bio, " ") <= 0 || !X509_print_ex(bio, cert, flags, ~(1L << 4)))
      goto err;
  }
  if (!X509_print_ex(bio, cert, flags, ~((1L << 2) | (1L << 5))))
    goto err;
  if (!X509_check_certificate_times(vpm, cert, &error)) {
    if (BIO_printf(bio, "        %s\x0a", X509_verify_cert_error_string(error)) <= 0)
      goto err;
  }
  ret = X509_print_ex(bio, cert, flags, ~neg_cflags & ~(1L << 13));
  err:
  X509_VERIFY_PARAM_free(vpm);
  return ret;
}

c_fn static int print_certs(BIO * bio, const struct stack_st_X509 * certs) {
  int i;
  if (certs == ((void *)0) || OPENSSL_sk_num(ossl_check_const_X509_sk_type(certs)) <= 0)
    return BIO_printf(bio, "    (no certificates)\x0a") >= 0;
  for (i = 0; i < OPENSSL_sk_num(ossl_check_const_X509_sk_type(certs)); i++) {
    X509 * cert = ((X509 *)OPENSSL_sk_value(ossl_check_const_X509_sk_type(certs), (i)));
    if (cert != ((void *)0)) {
      if (!ossl_x509_print_ex_brief(bio, cert, 0))
        return 0;
      if (!X509V3_extensions_print(bio, ((void *)0), X509_get0_extensions(cert), (1L << 13), 8))
        return 0;
    }
  }
  return 1;
}

c_fn static int print_store_certs(BIO * bio, X509_STORE * store) {
  if (store != ((void *)0)) {
    struct stack_st_X509 * certs = X509_STORE_get1_all_certs(store);
    int ret = print_certs(bio, certs);
    OSSL_STACK_OF_X509_free(certs);
    return ret;
  } else {
    return BIO_printf(bio, "    (no trusted store)\x0a") >= 0;
  }
}

c_fn int X509_STORE_CTX_print_verify_cb(int ok, X509_STORE_CTX * ctx) {
  if (ok == 0 && ctx != ((void *)0)) {
    int cert_error = X509_STORE_CTX_get_error(ctx);
    BIO * bio = BIO_new(BIO_s_mem());
    if (bio == ((void *)0))
      return 0;
    BIO_printf(bio, "%s at depth = %d error = %d (%s)\x0a", X509_STORE_CTX_get0_parent_ctx(ctx) != ((void *)0) ? "CRL path validation" : "Certificate verification", X509_STORE_CTX_get_error_depth(ctx), cert_error, X509_verify_cert_error_string(cert_error));
    {
      X509_STORE * ts = X509_STORE_CTX_get0_store(ctx);
      X509_VERIFY_PARAM * vpm = X509_STORE_get0_param(ts);
      char * str;
      int idx = 0;
      switch (cert_error) {
      case 62:
        BIO_printf(bio, "Expected hostname(s) = ");
      while ((str = X509_VERIFY_PARAM_get0_host(vpm, idx++)) != ((void *)0))
        BIO_printf(bio, "%s%s", idx == 1 ? "" : ", ", str);
      BIO_printf(bio, "\x0a");
      break;
      case 63:
        str = X509_VERIFY_PARAM_get0_email(vpm);
      if (str != ((void *)0))
        BIO_printf(bio, "Expected email address = %s\x0a", str);
      break;
      case 64:
        str = X509_VERIFY_PARAM_get1_ip_asc(vpm);
      if (str != ((void *)0))
        BIO_printf(bio, "Expected IP address = %s\x0a", str);
      CRYPTO_free(str, "crypto/x509/t_x509.c", 493);
      break;
      default:
        break;
      }
    }
    BIO_printf(bio, "Failure for:\x0a");
    ossl_x509_print_ex_brief(bio, X509_STORE_CTX_get_current_cert(ctx), (1L << 8));
    if (cert_error == 27 || cert_error == 18 || cert_error == 19 || cert_error == 2 || cert_error == 20 || cert_error == 33 || cert_error == 70) {
      BIO_printf(bio, "Non-trusted certs:\x0a");
      print_certs(bio, X509_STORE_CTX_get0_untrusted(ctx));
      BIO_printf(bio, "Certs in trust store:\x0a");
      print_store_certs(bio, X509_STORE_CTX_get0_store(ctx));
    }
    (ERR_new(), ERR_set_debug("crypto/x509/t_x509.c", 515, __func__), ERR_set_error)((11), (139), ((void *)0));
    ERR_add_error_mem_bio("\x0a", bio);
    BIO_free(bio);
  }
  return ok;
}

c_fn int ossl_serial_number_print(BIO * out, const ASN1_INTEGER * bs, int indent) {
  int i;
  int ok;
  int64_t l;
  uint64_t ul;
  const char * neg;
  if (bs->length == 0) {
    if (BIO_puts(out, " (Empty)") <= 0)
      return -1;
    return 0;
  }
  ERR_set_mark();
  ok = ASN1_INTEGER_get_int64(&l, bs);
  ERR_pop_to_mark();
  if (ok) {
    if (bs->type == (2 | 256)) {
      ul = 0 - (uint64_t)l;
      neg = "-";
    } else {
      ul = l;
      neg = "";
    }
    if (BIO_printf(out, " %s%ju (%s0x%jx)", neg, ul, neg, ul) <= 0)
      return -1;
  } else {
    neg = (bs->type == (2 | 256)) ? " (Negative)" : "";
    if (BIO_printf(out, "\x0a%*s%s", indent, "", neg) <= 0)
      return -1;
    for (i = 0; i < bs->length - 1; i++) {
      if (BIO_printf(out, "%02x%c", bs->data[i], ':') <= 0)
        return -1;
    }
    if (BIO_printf(out, "%02x", bs->data[i]) <= 0)
      return -1;
  }
  return 0;
}

c_tu_end sourceTU

end OpenSSL.CryptoX509.TX509
