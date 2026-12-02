import C99.DSL

set_option maxRecDepth 2000000
set_option maxHeartbeats 0

namespace OpenSSL.CryptoX509.XAll

open C99

c_tu_begin sourceTU "crypto/x509/x_all.c"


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

c_typedef __uint32_t uint32_t;

c_typedef __uint64_t uint64_t;

c_fwd struct stack_st;

c_typedef struct stack_st OPENSSL_STACK;

c_typedef void (*OPENSSL_sk_freefunc)(void *);

c_proto int OPENSSL_sk_num(const OPENSSL_STACK * arg0);

c_proto void * OPENSSL_sk_value(const OPENSSL_STACK * arg0, int arg1);

c_proto void OPENSSL_sk_pop_free(OPENSSL_STACK * st, OPENSSL_sk_freefunc func);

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

c_fwd struct bio_st;

c_typedef struct bio_st BIO;

c_fwd struct buf_mem_st;

c_typedef struct buf_mem_st BUF_MEM;

c_fwd struct evp_cipher_st;

c_typedef struct evp_cipher_st EVP_CIPHER;

c_fwd struct evp_md_st;

c_typedef struct evp_md_st EVP_MD;

c_fwd struct evp_md_ctx_st;

c_typedef struct evp_md_ctx_st EVP_MD_CTX;

c_fwd struct evp_pkey_st;

c_typedef struct evp_pkey_st EVP_PKEY;

c_fwd struct dsa_st;

c_typedef struct dsa_st DSA;

c_fwd struct rsa_st;

c_typedef struct rsa_st RSA;

c_fwd struct rsa_pss_params_st;

c_typedef struct rsa_pss_params_st RSA_PSS_PARAMS;

c_fwd struct ec_key_st;

c_typedef struct ec_key_st EC_KEY;

c_fwd struct x509_st;

c_typedef struct x509_st X509;

c_fwd struct X509_algor_st;

c_typedef struct X509_algor_st X509_ALGOR;

c_fwd struct X509_crl_st;

c_typedef struct X509_crl_st X509_CRL;

c_fwd struct x509_crl_method_st;

c_typedef struct x509_crl_method_st X509_CRL_METHOD;

c_fwd struct x509_revoked_st;

c_typedef struct x509_revoked_st X509_REVOKED;

c_fwd struct X509_name_st;

c_typedef struct X509_name_st X509_NAME;

c_fwd struct X509_pubkey_st;

c_typedef struct X509_pubkey_st X509_PUBKEY;

c_fwd struct pkcs8_priv_key_info_st;

c_typedef struct pkcs8_priv_key_info_st PKCS8_PRIV_KEY_INFO;

c_fwd struct engine_st;

c_typedef struct engine_st ENGINE;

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

c_typedef void CRYPTO_RWLOCK;

c_fwd struct stack_st_void;

c_struct crypto_ex_data_st {
  OSSL_LIB_CTX * ctx;
  struct stack_st_void * sk;
};

c_fwd struct stack_st_void;

c_proto void CRYPTO_free(void * ptr, const char * file, int line);

c_struct buf_mem_st {
  size_t length;
  char * data;
  size_t max;
  unsigned long flags;
};

c_proto void BUF_MEM_free(BUF_MEM * a);

c_fwd struct bio_method_st;

c_typedef struct bio_method_st BIO_METHOD;

c_proto const BIO_METHOD * BIO_s_file(void);

c_proto BIO * BIO_new(const BIO_METHOD * type);

c_proto int BIO_free(BIO * a);

c_proto long BIO_ctrl(BIO * bp, int cmd, long larg, void * parg);

c_fwd struct stack_st_X509_ALGOR;

c_struct ASN1_ENCODING_st {
  unsigned char * enc;
  long len;
  int modified;
};

c_typedef struct ASN1_ENCODING_st ASN1_ENCODING;

c_fwd struct ASN1_VALUE_st;

c_typedef struct ASN1_VALUE_st ASN1_VALUE;

c_typedef_fn void * d2i_of_void(void * *, const unsigned char * *, long);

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

c_fwd struct stack_st_ASN1_OBJECT;

c_proto extern ASN1_OCTET_STRING * ASN1_OCTET_STRING_new(void);

c_proto extern void ASN1_OCTET_STRING_free(ASN1_OCTET_STRING * a);

c_proto int ASN1_OCTET_STRING_set(ASN1_OCTET_STRING * str, const unsigned char * data, int len);

c_proto int ASN1_item_sign_ex(const ASN1_ITEM * it, X509_ALGOR * algor1, X509_ALGOR * algor2, ASN1_BIT_STRING * signature, const void * data, const ASN1_OCTET_STRING * id, EVP_PKEY * pkey, const EVP_MD * md, OSSL_LIB_CTX * libctx, const char * propq);

c_proto int ASN1_item_verify_ex(const ASN1_ITEM * it, const X509_ALGOR * alg, const ASN1_BIT_STRING * signature, const void * data, const ASN1_OCTET_STRING * id, EVP_PKEY * pkey, OSSL_LIB_CTX * libctx, const char * propq);

c_proto void * ASN1_d2i_fp(void * (*xnew)(void), d2i_of_void * d2i, FILE * in, void * * x);

c_proto void * ASN1_item_d2i_fp_ex(const ASN1_ITEM * it, FILE * in, void * x, OSSL_LIB_CTX * libctx, const char * propq);

c_proto void * ASN1_item_d2i_fp(const ASN1_ITEM * it, FILE * in, void * x);

c_proto int ASN1_i2d_fp(i2d_of_void * i2d, FILE * out, const void * x);

c_proto int ASN1_item_i2d_fp(const ASN1_ITEM * it, FILE * out, const void * x);

c_proto void * ASN1_d2i_bio(void * (*xnew)(void), d2i_of_void * d2i, BIO * in, void * * x);

c_proto void * ASN1_item_d2i_bio_ex(const ASN1_ITEM * it, BIO * in, void * pval, OSSL_LIB_CTX * libctx, const char * propq);

c_proto void * ASN1_item_d2i_bio(const ASN1_ITEM * it, BIO * in, void * pval);

c_proto int ASN1_i2d_bio(i2d_of_void * i2d, BIO * out, const void * x);

c_proto int ASN1_item_i2d_bio(const ASN1_ITEM * it, BIO * out, const void * x);

c_proto int ASN1_item_i2d(const ASN1_VALUE * val, unsigned char * * out, const ASN1_ITEM * it);

c_proto void ERR_new(void);

c_proto void ERR_set_debug(const char * file, int line, const char * func);

c_proto void ERR_set_error(int lib, int reason, const char * fmt, ...);

c_proto const char * OBJ_nid2sn(int n);

c_proto int OBJ_find_sigid_algs(int signid, int * pdig_nid, int * ppkey_nid);

c_proto const char * EVP_MD_get0_name(const EVP_MD * md);

c_proto int EVP_Digest(const void * data, size_t count, unsigned char * md, unsigned int * size, const EVP_MD * type, ENGINE * impl);

c_proto EVP_MD * EVP_MD_fetch(OSSL_LIB_CTX * ctx, const char * algorithm, const char * properties);

c_proto void EVP_MD_free(EVP_MD * md);

c_proto EVP_PKEY * EVP_PKEY_new(void);

c_proto EVP_PKEY * d2i_AutoPrivateKey_ex(EVP_PKEY * * a, const unsigned char * * pp, long length, OSSL_LIB_CTX * libctx, const char * propq);

c_proto EVP_PKEY * d2i_AutoPrivateKey(EVP_PKEY * * a, const unsigned char * * pp, long length);

c_proto int i2d_PrivateKey(const EVP_PKEY * a, unsigned char * * pp);

c_proto extern EC_KEY * EC_KEY_new(void);

c_proto extern EC_KEY * d2i_ECPrivateKey(EC_KEY * * key, const unsigned char * * in, long len);

c_proto extern int i2d_ECPrivateKey(const EC_KEY * key, unsigned char * * out);

c_proto extern RSA * RSA_new(void);

c_proto extern const ASN1_ITEM * RSAPublicKey_it(void);

c_proto extern const ASN1_ITEM * RSAPrivateKey_it(void);

c_struct rsa_pss_params_st {
  X509_ALGOR * hashAlgorithm;
  X509_ALGOR * maskGenAlgorithm;
  ASN1_INTEGER * saltLength;
  ASN1_INTEGER * trailerField;
  X509_ALGOR * maskHash;
};

c_proto extern void RSA_PSS_PARAMS_free(RSA_PSS_PARAMS * a);

c_proto extern DSA * DSA_new(void);

c_proto extern DSA * d2i_DSAPrivateKey(DSA * * a, const unsigned char * * in, long len);

c_proto extern int i2d_DSAPrivateKey(const DSA * a, unsigned char * * out);

c_fwd struct stack_st_X509;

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

c_fwd struct X509_sig_st;

c_typedef struct X509_sig_st X509_SIG;

c_fwd struct stack_st_X509_NAME_ENTRY;

c_fwd struct X509_extension_st;

c_typedef struct X509_extension_st X509_EXTENSION;

c_fwd struct stack_st_X509_EXTENSION;

c_typedef void (*sk_X509_EXTENSION_freefunc)(X509_EXTENSION *);

c_pp "__attribute__((unused))"
c_fn static inline const OPENSSL_STACK * ossl_check_const_X509_EXTENSION_sk_type(const struct stack_st_X509_EXTENSION * sk) {
  return (const OPENSSL_STACK *)sk;
}

c_pp "__attribute__((unused))"
c_fn static inline OPENSSL_STACK * ossl_check_X509_EXTENSION_sk_type(struct stack_st_X509_EXTENSION * sk) {
  return (OPENSSL_STACK *)sk;
}

c_pp "__attribute__((unused))"
c_fn static inline OPENSSL_sk_freefunc ossl_check_X509_EXTENSION_freefunc_type(sk_X509_EXTENSION_freefunc fr) {
  return (OPENSSL_sk_freefunc)fr;
}

c_typedef struct stack_st_X509_EXTENSION X509_EXTENSIONS;

c_fwd struct stack_st_X509_ATTRIBUTE;

c_fwd struct X509_req_info_st;

c_typedef struct X509_req_info_st X509_REQ_INFO;

c_fwd struct X509_req_st;

c_typedef struct X509_req_st X509_REQ;

c_fwd struct x509_cert_aux_st;

c_typedef struct x509_cert_aux_st X509_CERT_AUX;

c_fwd struct x509_cinf_st;

c_typedef struct x509_cinf_st X509_CINF;

c_fwd struct X509_crl_info_st;

c_typedef struct X509_crl_info_st X509_CRL_INFO;

c_struct Netscape_spkac_st {
  X509_PUBKEY * pubkey;
  ASN1_IA5STRING * challenge;
};

c_typedef struct Netscape_spkac_st NETSCAPE_SPKAC;

c_struct Netscape_spki_st {
  NETSCAPE_SPKAC * spkac;
  X509_ALGOR sig_algor;
  ASN1_BIT_STRING * signature;
};

c_typedef struct Netscape_spki_st NETSCAPE_SPKI;

c_struct PKCS7_CTX_st {
  OSSL_LIB_CTX * libctx;
  char * propq;
};

c_typedef struct PKCS7_CTX_st PKCS7_CTX;

c_struct pkcs7_issuer_and_serial_st {
  X509_NAME * issuer;
  ASN1_INTEGER * serial;
};

c_typedef struct pkcs7_issuer_and_serial_st PKCS7_ISSUER_AND_SERIAL;

c_fwd struct stack_st_PKCS7_SIGNER_INFO;

c_fwd struct stack_st_PKCS7_RECIP_INFO;

c_fwd struct pkcs7_st;

c_struct pkcs7_signed_st {
  ASN1_INTEGER * version;
  struct stack_st_X509_ALGOR * md_algs;
  struct stack_st_X509 * cert;
  struct stack_st_X509_CRL * crl;
  struct stack_st_PKCS7_SIGNER_INFO * signer_info;
  struct pkcs7_st * contents;
};

c_typedef struct pkcs7_signed_st PKCS7_SIGNED;

c_struct pkcs7_enc_content_st {
  ASN1_OBJECT * content_type;
  X509_ALGOR * algorithm;
  ASN1_OCTET_STRING * enc_data;
  const EVP_CIPHER * cipher;
  const PKCS7_CTX * ctx;
};

c_typedef struct pkcs7_enc_content_st PKCS7_ENC_CONTENT;

c_struct pkcs7_enveloped_st {
  ASN1_INTEGER * version;
  struct stack_st_PKCS7_RECIP_INFO * recipientinfo;
  PKCS7_ENC_CONTENT * enc_data;
};

c_typedef struct pkcs7_enveloped_st PKCS7_ENVELOPE;

c_struct pkcs7_signedandenveloped_st {
  ASN1_INTEGER * version;
  struct stack_st_X509_ALGOR * md_algs;
  struct stack_st_X509 * cert;
  struct stack_st_X509_CRL * crl;
  struct stack_st_PKCS7_SIGNER_INFO * signer_info;
  PKCS7_ENC_CONTENT * enc_data;
  struct stack_st_PKCS7_RECIP_INFO * recipientinfo;
};

c_typedef struct pkcs7_signedandenveloped_st PKCS7_SIGN_ENVELOPE;

c_struct pkcs7_digest_st {
  ASN1_INTEGER * version;
  X509_ALGOR * md;
  struct pkcs7_st * contents;
  ASN1_OCTET_STRING * digest;
};

c_typedef struct pkcs7_digest_st PKCS7_DIGEST;

c_struct pkcs7_encrypted_st {
  ASN1_INTEGER * version;
  PKCS7_ENC_CONTENT * enc_data;
};

c_typedef struct pkcs7_encrypted_st PKCS7_ENCRYPT;

c_struct pkcs7_st {
  unsigned char * asn1;
  long length;
  int state;
  int detached;
  ASN1_OBJECT * type;
  union {
    char * ptr;
    ASN1_OCTET_STRING * data;
    PKCS7_SIGNED * sign;
    PKCS7_ENVELOPE * enveloped;
    PKCS7_SIGN_ENVELOPE * signed_and_enveloped;
    PKCS7_DIGEST * digest;
    PKCS7_ENCRYPT * encrypted;
    ASN1_TYPE * other;
  } d;
  PKCS7_CTX ctx;
};

c_typedef struct pkcs7_st PKCS7;

c_proto extern const ASN1_ITEM * PKCS7_ISSUER_AND_SERIAL_it(void);

c_proto extern const ASN1_ITEM * PKCS7_it(void);

c_proto int X509_REQ_verify_ex(X509_REQ * a, EVP_PKEY * r, OSSL_LIB_CTX * libctx, const char * propq);

c_proto int X509_digest(const X509 * data, const EVP_MD * type, unsigned char * md, unsigned int * len);

c_fwd struct stack_st_CONF_VALUE;

c_typedef BIO * (*OSSL_HTTP_bio_cb_t)(BIO *, void *, int, int);

c_proto BIO * OSSL_HTTP_get(const char * url, const char * proxy, const char * no_proxy, BIO * bio, BIO * rbio, OSSL_HTTP_bio_cb_t bio_update_fn, void * arg, int buf_size, const struct stack_st_CONF_VALUE * headers, const char * expected_content_type, int expect_asn1, size_t max_resp_len, int timeout);

c_proto int i2d_PKCS8_PRIV_KEY_INFO_fp(FILE * fp, const PKCS8_PRIV_KEY_INFO * p8inf);

c_proto int i2d_PKCS8_PRIV_KEY_INFO_bio(BIO * bp, const PKCS8_PRIV_KEY_INFO * p8inf);

c_proto EVP_PKEY * d2i_PrivateKey_ex_bio(BIO * bp, EVP_PKEY * * a, OSSL_LIB_CTX * libctx, const char * propq);

c_proto EVP_PKEY * d2i_PUBKEY_ex_bio(BIO * bp, EVP_PKEY * * a, OSSL_LIB_CTX * libctx, const char * propq);

c_proto int X509_ALGOR_cmp(const X509_ALGOR * a, const X509_ALGOR * b);

c_proto extern const ASN1_ITEM * X509_PUBKEY_it(void);

c_proto extern EVP_PKEY * d2i_PUBKEY(EVP_PKEY * * a, const unsigned char * * in, long len);

c_proto extern int i2d_PUBKEY(const EVP_PKEY * a, unsigned char * * out);

c_proto EVP_PKEY * d2i_PUBKEY_ex(EVP_PKEY * * a, const unsigned char * * pp, long length, OSSL_LIB_CTX * libctx, const char * propq);

c_proto extern RSA * d2i_RSA_PUBKEY(RSA * * a, const unsigned char * * in, long len);

c_proto extern int i2d_RSA_PUBKEY(const RSA * a, unsigned char * * out);

c_proto extern DSA * d2i_DSA_PUBKEY(DSA * * a, const unsigned char * * in, long len);

c_proto extern int i2d_DSA_PUBKEY(const DSA * a, unsigned char * * out);

c_proto extern EC_KEY * d2i_EC_PUBKEY(EC_KEY * * a, const unsigned char * * in, long len);

c_proto extern int i2d_EC_PUBKEY(const EC_KEY * a, unsigned char * * out);

c_proto extern const ASN1_ITEM * X509_SIG_it(void);

c_proto extern const ASN1_ITEM * X509_REQ_INFO_it(void);

c_proto extern const ASN1_ITEM * X509_REQ_it(void);

c_proto extern void X509_EXTENSION_free(X509_EXTENSION * a);

c_proto extern const ASN1_ITEM * X509_NAME_it(void);

c_proto extern const ASN1_ITEM * X509_CINF_it(void);

c_proto extern const ASN1_ITEM * X509_it(void);

c_proto int X509_get_signature_nid(const X509 * x);

c_proto extern const ASN1_ITEM * X509_CRL_INFO_it(void);

c_proto extern const ASN1_ITEM * X509_CRL_it(void);

c_proto extern const ASN1_ITEM * NETSCAPE_SPKAC_it(void);

c_proto int ASN1_item_digest(const ASN1_ITEM * it, const EVP_MD * type, void * data, unsigned char * md, unsigned int * len);

c_proto int ASN1_item_verify(const ASN1_ITEM * it, const X509_ALGOR * alg, const ASN1_BIT_STRING * signature, const void * data, EVP_PKEY * pkey);

c_proto int ASN1_item_sign_ctx(const ASN1_ITEM * it, X509_ALGOR * algor1, X509_ALGOR * algor2, ASN1_BIT_STRING * signature, const void * data, EVP_MD_CTX * ctx);

c_proto int X509_set_version(X509 * x, long version);

c_proto const struct stack_st_X509_EXTENSION * X509_get0_extensions(const X509 * x);

c_proto const ASN1_BIT_STRING * X509_get0_pubkey_bitstr(const X509 * x);

c_proto long X509_REQ_get_version(const X509_REQ * req);

c_proto extern void PKCS8_PRIV_KEY_INFO_free(PKCS8_PRIV_KEY_INFO * a);

c_proto extern const ASN1_ITEM * PKCS8_PRIV_KEY_INFO_it(void);

c_proto PKCS8_PRIV_KEY_INFO * EVP_PKEY2PKCS8(const EVP_PKEY * pkey);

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

c_fwd struct X509_acert_st;

c_typedef struct X509_acert_st X509_ACERT;

c_fwd struct X509_acert_info_st;

c_typedef struct X509_acert_info_st X509_ACERT_INFO;

c_fwd struct ossl_object_digest_info_st;

c_typedef struct ossl_object_digest_info_st OSSL_OBJECT_DIGEST_INFO;

c_fwd struct ossl_issuer_serial_st;

c_typedef struct ossl_issuer_serial_st OSSL_ISSUER_SERIAL;

c_fwd struct X509_acert_issuer_v2form_st;

c_typedef struct X509_acert_issuer_v2form_st X509_ACERT_ISSUER_V2FORM;

c_proto extern const ASN1_ITEM * X509_ACERT_it(void);

c_proto extern const ASN1_ITEM * X509_ACERT_INFO_it(void);

c_proto int asn1_d2i_read_bio(BIO * in, BUF_MEM * * pb);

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

c_proto void ossl_pkcs7_SignerInfos_set_ctx(PKCS7 * p7);

c_typedef struct {
  _Atomic(int) val;
} CRYPTO_REF_COUNT;

c_fwd struct siphash_st;

c_typedef struct siphash_st SIPHASH;

c_proto int SipHash_set_hash_size(SIPHASH * ctx, size_t hash_size);

c_proto int SipHash_Init(SIPHASH * ctx, const unsigned char * k, int crounds, int drounds);

c_proto void SipHash_Update(SIPHASH * ctx, const unsigned char * in, size_t inlen);

c_proto int SipHash_Final(SIPHASH * ctx, unsigned char * out, size_t outlen);

c_struct siphash_st {
  uint64_t total_inlen;
  uint64_t v0;
  uint64_t v1;
  uint64_t v2;
  uint64_t v3;
  unsigned int len;
  unsigned int hash_size;
  unsigned int crounds;
  unsigned int drounds;
  unsigned char leavings[8];
};

c_struct X509_name_st {
  struct stack_st_X509_NAME_ENTRY * entries;
  int modified;
  BUF_MEM * bytes;
  unsigned char * canon_enc;
  int canon_enclen;
  uint64_t canon_hash;
};

c_struct X509_req_info_st {
  ASN1_ENCODING enc;
  ASN1_INTEGER * version;
  X509_NAME * subject;
  X509_PUBKEY * pubkey;
  struct stack_st_X509_ATTRIBUTE * attributes;
};

c_struct X509_req_st {
  X509_REQ_INFO req_info;
  X509_ALGOR sig_alg;
  ASN1_BIT_STRING * signature;
  CRYPTO_REF_COUNT references;
  CRYPTO_RWLOCK * lock;
  ASN1_OCTET_STRING * distinguishing_id;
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

c_struct x509_revoked_st {
  ASN1_INTEGER serialNumber;
  ASN1_TIME * revocationDate;
  struct stack_st_X509_EXTENSION * extensions;
  struct stack_st_GENERAL_NAME * issuer;
  int reason;
  int sequence;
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

c_proto int ossl_x509_verify_ex(const X509 * a, EVP_PKEY * r, OSSL_LIB_CTX * libctx, const char * propq);

c_proto ASN1_OCTET_STRING * ossl_x509_digest_sig_ex(const X509 * cert, EVP_MD * * md_used, int * md_is_fallback, OSSL_LIB_CTX * libctx, const char * propq);

c_proto void ossl_x509_get0_libctx(const X509 * x, OSSL_LIB_CTX * * libctx, const char * * propq);

c_proto void ossl_x509_req_get0_libctx(const X509_REQ * x, OSSL_LIB_CTX * * libctx, const char * * propq);

c_proto int ossl_asn1_item_digest_ex(const ASN1_ITEM * it, const EVP_MD * type, void * data, unsigned char * md, unsigned int * len, OSSL_LIB_CTX * libctx, const char * propq);

c_proto struct stack_st_X509_EXTENSION * ossl_x509_req_get1_extensions_by_nid(const X509_REQ * req, int nid);

c_struct ossl_object_digest_info_st {
  ASN1_ENUMERATED digestedObjectType;
  ASN1_OBJECT * otherObjectTypeID;
  X509_ALGOR digestAlgorithm;
  ASN1_BIT_STRING objectDigest;
};

c_struct ossl_issuer_serial_st {
  struct stack_st_GENERAL_NAME * issuer;
  ASN1_INTEGER serial;
  ASN1_BIT_STRING * issuerUID;
};

c_struct X509_acert_issuer_v2form_st {
  struct stack_st_GENERAL_NAME * issuerName;
  OSSL_ISSUER_SERIAL * baseCertificateId;
  OSSL_OBJECT_DIGEST_INFO * objectDigestInfo;
};

c_struct X509_acert_issuer_st {
  int type;
  union {
    struct stack_st_GENERAL_NAME * v1Form;
    X509_ACERT_ISSUER_V2FORM * v2Form;
  } u;
};

c_typedef struct X509_acert_issuer_st X509_ACERT_ISSUER;

c_struct X509_holder_st {
  OSSL_ISSUER_SERIAL * baseCertificateID;
  struct stack_st_GENERAL_NAME * entityName;
  OSSL_OBJECT_DIGEST_INFO * objectDigestInfo;
};

c_typedef struct X509_holder_st X509_HOLDER;

c_struct X509_acert_info_st {
  ASN1_INTEGER version;
  X509_HOLDER holder;
  X509_ACERT_ISSUER issuer;
  X509_ALGOR signature;
  ASN1_INTEGER serialNumber;
  X509_VAL validityPeriod;
  struct stack_st_X509_ATTRIBUTE * attributes;
  ASN1_BIT_STRING * issuerUID;
  X509_EXTENSIONS * extensions;
};

c_struct X509_acert_st {
  X509_ACERT_INFO * acinfo;
  X509_ALGOR sig_alg;
  ASN1_BIT_STRING signature;
};

c_proto int ossl_rsa_pss_get_param_unverified(const RSA_PSS_PARAMS * pss, const EVP_MD * * pmd, const EVP_MD * * pmgf1md, int * psaltlen, int * ptrailerField);

c_proto RSA_PSS_PARAMS * ossl_rsa_pss_decode(const X509_ALGOR * alg);

c_struct X509_extension_st {
  ASN1_OBJECT * object;
  ASN1_BOOLEAN critical;
  ASN1_OCTET_STRING value;
};

c_struct x509_crl_method_st {
  int flags;
  int (*crl_init)(X509_CRL *);
  int (*crl_free)(X509_CRL *);
  int (*crl_lookup)(X509_CRL *, X509_REVOKED * *, const ASN1_INTEGER *, const X509_NAME *);
  int (*crl_verify)(X509_CRL *, EVP_PKEY *);
};

c_proto int ossl_ignored_x509_extension(const X509_EXTENSION * ex, int flags);

c_fn static void * RSA_new_thunk(void) {
  return RSA_new();
}

c_fn static void * d2i_RSA_PUBKEY_thunk(void * * a, const unsigned char * * in, long len) {
  return d2i_RSA_PUBKEY((RSA * *)a, in, len);
}

c_fn static int i2d_RSA_PUBKEY_thunk(const void * a, unsigned char * * out) {
  return i2d_RSA_PUBKEY((const RSA *)a, out);
}

c_fn static void * EVP_PKEY_new_thunk(void) {
  return EVP_PKEY_new();
}

c_fn static void * d2i_AutoPrivateKey_thunk(void * * a, const unsigned char * * in, long len) {
  return d2i_AutoPrivateKey((EVP_PKEY * *)a, in, len);
}

c_fn static void * d2i_PUBKEY_thunk(void * * a, const unsigned char * * in, long len) {
  return d2i_PUBKEY((EVP_PKEY * *)a, in, len);
}

c_fn static int i2d_PrivateKey_thunk(const void * a, unsigned char * * out) {
  return i2d_PrivateKey((const EVP_PKEY *)a, out);
}

c_fn static int i2d_PUBKEY_thunk(const void * a, unsigned char * * out) {
  return i2d_PUBKEY((const EVP_PKEY *)a, out);
}

c_fn static void * DSA_new_thunk(void) {
  return DSA_new();
}

c_fn static void * d2i_DSAPrivateKey_thunk(void * * a, const unsigned char * * in, long len) {
  return d2i_DSAPrivateKey((DSA * *)a, in, len);
}

c_fn static int i2d_DSAPrivateKey_thunk(const void * a, unsigned char * * out) {
  return i2d_DSAPrivateKey((const DSA *)a, out);
}

c_fn static void * d2i_DSA_PUBKEY_thunk(void * * a, const unsigned char * * in, long len) {
  return d2i_DSA_PUBKEY((DSA * *)a, in, len);
}

c_fn static int i2d_DSA_PUBKEY_thunk(const void * a, unsigned char * * out) {
  return i2d_DSA_PUBKEY((const DSA *)a, out);
}

c_fn static void * EC_KEY_new_thunk(void) {
  return EC_KEY_new();
}

c_fn static void * d2i_EC_PUBKEY_thunk(void * * a, const unsigned char * * in, long len) {
  return d2i_EC_PUBKEY((EC_KEY * *)a, in, len);
}

c_fn static int i2d_EC_PUBKEY_thunk(const void * a, unsigned char * * out) {
  return i2d_EC_PUBKEY((const EC_KEY *)a, out);
}

c_fn static void * d2i_ECPrivateKey_thunk(void * * a, const unsigned char * * in, long len) {
  return d2i_ECPrivateKey((EC_KEY * *)a, in, len);
}

c_fn static int i2d_ECPrivateKey_thunk(const void * a, unsigned char * * out) {
  return i2d_ECPrivateKey((const EC_KEY *)a, out);
}

c_fn int ossl_x509_verify_ex(const X509 * a, EVP_PKEY * r, OSSL_LIB_CTX * libctx, const char * propq) {
  if (X509_ALGOR_cmp(&a->sig_alg, &a->cert_info.signature) != 0)
    return 0;
  return ASN1_item_verify_ex((X509_CINF_it()), &a->sig_alg, &a->signature, &a->cert_info, a->distinguishing_id, r, libctx, propq);
}

c_fn int X509_verify(const X509 * a, EVP_PKEY * r) {
  OSSL_LIB_CTX * libctx;
  const char * propq;
  ossl_x509_get0_libctx(a, &libctx, &propq);
  return ossl_x509_verify_ex(a, r, libctx, propq);
}

c_fn int X509_REQ_verify_ex(X509_REQ * a, EVP_PKEY * r, OSSL_LIB_CTX * libctx, const char * propq) {
  if (X509_REQ_get_version(a) != 0) {
    (ERR_new(), ERR_set_debug("crypto/x509/x_all.c", 157, __func__), ERR_set_error)((11), (145), ((void *)0));
    return -1;
  }
  return ASN1_item_verify_ex((X509_REQ_INFO_it()), &a->sig_alg, a->signature, &a->req_info, a->distinguishing_id, r, libctx, propq);
}

c_fn int X509_REQ_verify(X509_REQ * a, EVP_PKEY * r) {
  return X509_REQ_verify_ex(a, r, ((void *)0), ((void *)0));
}

c_fn int X509_ACERT_verify(X509_ACERT * a, EVP_PKEY * r) {
  if (X509_ALGOR_cmp(&a->sig_alg, &a->acinfo->signature) != 0)
    return 0;
  return ASN1_item_verify_ex((X509_ACERT_INFO_it()), &a->sig_alg, &a->signature, a->acinfo, ((void *)0), r, ((void *)0), ((void *)0));
}

c_fn int NETSCAPE_SPKI_verify(NETSCAPE_SPKI * a, EVP_PKEY * r) {
  return ASN1_item_verify((NETSCAPE_SPKAC_it()), &a->sig_algor, a->signature, a->spkac, r);
}

c_fn static int bad_keyid_exts(const struct stack_st_X509_EXTENSION * exts) {
  int i;
  int n = OPENSSL_sk_num(ossl_check_const_X509_EXTENSION_sk_type(exts));
  for (i = 0; i < n; ++i) {
    X509_EXTENSION * ext = ((X509_EXTENSION *)OPENSSL_sk_value(ossl_check_const_X509_EXTENSION_sk_type(exts), (i)));
    if (ossl_ignored_x509_extension(ext, 0L))
      return 1;
  }
  return 0;
}

c_fn int X509_sign(X509 * x, EVP_PKEY * pkey, const EVP_MD * md) {
  const struct stack_st_X509_EXTENSION * exts;
  OSSL_LIB_CTX * libctx;
  const char * propq;
  if (x == ((void *)0)) {
    (ERR_new(), ERR_set_debug("crypto/x509/x_all.c", 209, __func__), ERR_set_error)((11), ((258 | ((1 << 18L) | (2 << 18L)))), ((void *)0));
    return 0;
  }
  if ((exts = X509_get0_extensions(x)) != ((void *)0) && OPENSSL_sk_num(ossl_check_const_X509_EXTENSION_sk_type(exts)) > 0 && (bad_keyid_exts(exts) || !X509_set_version(x, 2)))
    return 0;
  x->cert_info.enc.modified = 1;
  ossl_x509_get0_libctx(x, &libctx, &propq);
  return ASN1_item_sign_ex((X509_CINF_it()), &x->cert_info.signature, &x->sig_alg, &x->signature, &x->cert_info, ((void *)0), pkey, md, libctx, propq);
}

c_fn int X509_sign_ctx(X509 * x, EVP_MD_CTX * ctx) {
  const struct stack_st_X509_EXTENSION * exts;
  if (x == ((void *)0)) {
    (ERR_new(), ERR_set_debug("crypto/x509/x_all.c", 236, __func__), ERR_set_error)((11), ((258 | ((1 << 18L) | (2 << 18L)))), ((void *)0));
    return 0;
  }
  if ((exts = X509_get0_extensions(x)) != ((void *)0) && bad_keyid_exts(exts))
    return 0;
  if (OPENSSL_sk_num(ossl_check_const_X509_EXTENSION_sk_type(X509_get0_extensions(x))) > 0 && !X509_set_version(x, 2))
    return 0;
  x->cert_info.enc.modified = 1;
  return ASN1_item_sign_ctx((X509_CINF_it()), &x->cert_info.signature, &x->sig_alg, &x->signature, &x->cert_info, ctx);
}

c_fn static ASN1_VALUE * simple_get_asn1(const char * url, BIO * bio, BIO * rbio, int timeout, const ASN1_ITEM * it) {
  size_t max_resp_len = (it == (X509_CRL_it())) ? (32 * 1024 * 1024) : (100 * 1024);
  BIO * mem = OSSL_HTTP_get(url, ((void *)0), ((void *)0), bio, rbio, ((void *)0), ((void *)0), 1024, ((void *)0), ((void *)0), 1, max_resp_len, timeout);
  ASN1_VALUE * res = ASN1_item_d2i_bio(it, mem, ((void *)0));
  BIO_free(mem);
  return res;
}

c_fn X509 * X509_load_http(const char * url, BIO * bio, BIO * rbio, int timeout) {
  return (X509 *)simple_get_asn1(url, bio, rbio, timeout, (X509_it()));
}

c_fn int X509_REQ_sign(X509_REQ * x, EVP_PKEY * pkey, const EVP_MD * md) {
  struct stack_st_X509_EXTENSION * exts;
  OSSL_LIB_CTX * libctx;
  const char * propq;
  int bad = 0;
  if (x == ((void *)0)) {
    (ERR_new(), ERR_set_debug("crypto/x509/x_all.c", 283, __func__), ERR_set_error)((11), ((258 | ((1 << 18L) | (2 << 18L)))), ((void *)0));
    return 0;
  }
  if ((exts = ossl_x509_req_get1_extensions_by_nid(x, 172)) != ((void *)0))
    bad = bad_keyid_exts(exts);
  OPENSSL_sk_pop_free(ossl_check_X509_EXTENSION_sk_type(exts), ossl_check_X509_EXTENSION_freefunc_type(X509_EXTENSION_free));
  if (bad)
    return 0;
  x->req_info.enc.modified = 1;
  ossl_x509_req_get0_libctx(x, &libctx, &propq);
  return ASN1_item_sign_ex((X509_REQ_INFO_it()), &x->sig_alg, ((void *)0), x->signature, &x->req_info, ((void *)0), pkey, md, libctx, propq);
}

c_fn int X509_REQ_sign_ctx(X509_REQ * x, EVP_MD_CTX * ctx) {
  struct stack_st_X509_EXTENSION * exts;
  int bad = 0;
  if (x == ((void *)0)) {
    (ERR_new(), ERR_set_debug("crypto/x509/x_all.c", 304, __func__), ERR_set_error)((11), ((258 | ((1 << 18L) | (2 << 18L)))), ((void *)0));
    return 0;
  }
  if ((exts = ossl_x509_req_get1_extensions_by_nid(x, 172)) != ((void *)0))
    bad = bad_keyid_exts(exts);
  OPENSSL_sk_pop_free(ossl_check_X509_EXTENSION_sk_type(exts), ossl_check_X509_EXTENSION_freefunc_type(X509_EXTENSION_free));
  if (bad)
    return 0;
  x->req_info.enc.modified = 1;
  return ASN1_item_sign_ctx((X509_REQ_INFO_it()), &x->sig_alg, ((void *)0), x->signature, &x->req_info, ctx);
}

c_fn int X509_CRL_sign(X509_CRL * x, EVP_PKEY * pkey, const EVP_MD * md) {
  if (x == ((void *)0)) {
    (ERR_new(), ERR_set_debug("crypto/x509/x_all.c", 321, __func__), ERR_set_error)((11), ((258 | ((1 << 18L) | (2 << 18L)))), ((void *)0));
    return 0;
  }
  x->crl.enc.modified = 1;
  return ASN1_item_sign_ex((X509_CRL_INFO_it()), &x->crl.sig_alg, &x->sig_alg, &x->signature, &x->crl, ((void *)0), pkey, md, x->libctx, x->propq);
}

c_fn int X509_CRL_sign_ctx(X509_CRL * x, EVP_MD_CTX * ctx) {
  if (x == ((void *)0)) {
    (ERR_new(), ERR_set_debug("crypto/x509/x_all.c", 333, __func__), ERR_set_error)((11), ((258 | ((1 << 18L) | (2 << 18L)))), ((void *)0));
    return 0;
  }
  x->crl.enc.modified = 1;
  return ASN1_item_sign_ctx((X509_CRL_INFO_it()), &x->crl.sig_alg, &x->sig_alg, &x->signature, &x->crl, ctx);
}

c_fn X509_CRL * X509_CRL_load_http(const char * url, BIO * bio, BIO * rbio, int timeout) {
  return (X509_CRL *)simple_get_asn1(url, bio, rbio, timeout, (X509_CRL_it()));
}

c_fn int X509_ACERT_sign(X509_ACERT * x, EVP_PKEY * pkey, const EVP_MD * md) {
  return ASN1_item_sign_ex((X509_ACERT_INFO_it()), &x->sig_alg, &x->acinfo->signature, &x->signature, x->acinfo, ((void *)0), pkey, md, ((void *)0), ((void *)0));
}

c_fn int X509_ACERT_sign_ctx(X509_ACERT * x, EVP_MD_CTX * ctx) {
  return ASN1_item_sign_ctx((X509_ACERT_INFO_it()), &x->sig_alg, &x->acinfo->signature, &x->signature, x->acinfo, ctx);
}

c_fn int NETSCAPE_SPKI_sign(NETSCAPE_SPKI * x, EVP_PKEY * pkey, const EVP_MD * md) {
  return ASN1_item_sign_ex((NETSCAPE_SPKAC_it()), &x->sig_algor, ((void *)0), x->signature, x->spkac, ((void *)0), pkey, md, ((void *)0), ((void *)0));
}

c_fn X509 * d2i_X509_fp(FILE * fp, X509 * * x509) {
  return ASN1_item_d2i_fp((X509_it()), fp, x509);
}

c_fn int i2d_X509_fp(FILE * fp, const X509 * x509) {
  return ASN1_item_i2d_fp((X509_it()), fp, x509);
}

c_fn X509 * d2i_X509_bio(BIO * bp, X509 * * x509) {
  return ASN1_item_d2i_bio((X509_it()), bp, x509);
}

c_fn int i2d_X509_bio(BIO * bp, const X509 * x509) {
  return ASN1_item_i2d_bio((X509_it()), bp, x509);
}

c_fn X509_CRL * d2i_X509_CRL_fp(FILE * fp, X509_CRL * * crl) {
  return ASN1_item_d2i_fp((X509_CRL_it()), fp, crl);
}

c_fn int i2d_X509_CRL_fp(FILE * fp, const X509_CRL * crl) {
  return ASN1_item_i2d_fp((X509_CRL_it()), fp, crl);
}

c_fn X509_CRL * d2i_X509_CRL_bio(BIO * bp, X509_CRL * * crl) {
  return ASN1_item_d2i_bio((X509_CRL_it()), bp, crl);
}

c_fn int i2d_X509_CRL_bio(BIO * bp, const X509_CRL * crl) {
  return ASN1_item_i2d_bio((X509_CRL_it()), bp, crl);
}

c_fn PKCS7 * d2i_PKCS7_fp(FILE * fp, PKCS7 * * p7) {
  PKCS7 * ret;
  OSSL_LIB_CTX * libctx = ((void *)0);
  const char * propq = ((void *)0);
  if (p7 != ((void *)0) && *p7 != ((void *)0)) {
    libctx = (*p7)->ctx.libctx;
    propq = (*p7)->ctx.propq;
  }
  ret = ASN1_item_d2i_fp_ex((PKCS7_it()), fp, p7, libctx, propq);
  if (ret != ((void *)0))
    ossl_pkcs7_SignerInfos_set_ctx(ret);
  return ret;
}

c_fn int i2d_PKCS7_fp(FILE * fp, const PKCS7 * p7) {
  return ASN1_item_i2d_fp((PKCS7_it()), fp, p7);
}

c_fn PKCS7 * d2i_PKCS7_bio(BIO * bp, PKCS7 * * p7) {
  PKCS7 * ret;
  OSSL_LIB_CTX * libctx = ((void *)0);
  const char * propq = ((void *)0);
  if (p7 != ((void *)0) && *p7 != ((void *)0)) {
    libctx = (*p7)->ctx.libctx;
    propq = (*p7)->ctx.propq;
  }
  ret = ASN1_item_d2i_bio_ex((PKCS7_it()), bp, p7, libctx, propq);
  if (ret != ((void *)0))
    ossl_pkcs7_SignerInfos_set_ctx(ret);
  return ret;
}

c_fn int i2d_PKCS7_bio(BIO * bp, const PKCS7 * p7) {
  return ASN1_item_i2d_bio((PKCS7_it()), bp, p7);
}

c_fn X509_REQ * d2i_X509_REQ_fp(FILE * fp, X509_REQ * * req) {
  return ASN1_item_d2i_fp((X509_REQ_it()), fp, req);
}

c_fn int i2d_X509_REQ_fp(FILE * fp, const X509_REQ * req) {
  return ASN1_item_i2d_fp((X509_REQ_it()), fp, req);
}

c_fn X509_REQ * d2i_X509_REQ_bio(BIO * bp, X509_REQ * * req) {
  OSSL_LIB_CTX * libctx = ((void *)0);
  const char * propq = ((void *)0);
  if (req != ((void *)0) && *req != ((void *)0))
    ossl_x509_req_get0_libctx(*req, &libctx, &propq);
  return ASN1_item_d2i_bio_ex((X509_REQ_it()), bp, req, libctx, propq);
}

c_fn int i2d_X509_REQ_bio(BIO * bp, const X509_REQ * req) {
  return ASN1_item_i2d_bio((X509_REQ_it()), bp, req);
}

c_fn RSA * d2i_RSAPrivateKey_fp(FILE * fp, RSA * * rsa) {
  return ASN1_item_d2i_fp((RSAPrivateKey_it()), fp, rsa);
}

c_fn int i2d_RSAPrivateKey_fp(FILE * fp, const RSA * rsa) {
  return ASN1_item_i2d_fp((RSAPrivateKey_it()), fp, rsa);
}

c_fn RSA * d2i_RSAPublicKey_fp(FILE * fp, RSA * * rsa) {
  return ASN1_item_d2i_fp((RSAPublicKey_it()), fp, rsa);
}

c_fn RSA * d2i_RSA_PUBKEY_fp(FILE * fp, RSA * * rsa) {
  return ASN1_d2i_fp(RSA_new_thunk, d2i_RSA_PUBKEY_thunk, fp, ((void * *)(1 ? rsa : (RSA * *)0)));
}

c_fn int i2d_RSAPublicKey_fp(FILE * fp, const RSA * rsa) {
  return ASN1_item_i2d_fp((RSAPublicKey_it()), fp, rsa);
}

c_fn int i2d_RSA_PUBKEY_fp(FILE * fp, const RSA * rsa) {
  return ASN1_i2d_fp(i2d_RSA_PUBKEY_thunk, fp, rsa);
}

c_fn RSA * d2i_RSAPrivateKey_bio(BIO * bp, RSA * * rsa) {
  return ASN1_item_d2i_bio((RSAPrivateKey_it()), bp, rsa);
}

c_fn int i2d_RSAPrivateKey_bio(BIO * bp, const RSA * rsa) {
  return ASN1_item_i2d_bio((RSAPrivateKey_it()), bp, rsa);
}

c_fn RSA * d2i_RSAPublicKey_bio(BIO * bp, RSA * * rsa) {
  return ASN1_item_d2i_bio((RSAPublicKey_it()), bp, rsa);
}

c_fn RSA * d2i_RSA_PUBKEY_bio(BIO * bp, RSA * * rsa) {
  return ASN1_d2i_bio(RSA_new_thunk, d2i_RSA_PUBKEY_thunk, bp, ((void * *)(1 ? rsa : (RSA * *)0)));
}

c_fn int i2d_RSAPublicKey_bio(BIO * bp, const RSA * rsa) {
  return ASN1_item_i2d_bio((RSAPublicKey_it()), bp, rsa);
}

c_fn int i2d_RSA_PUBKEY_bio(BIO * bp, const RSA * rsa) {
  return ASN1_i2d_bio(i2d_RSA_PUBKEY_thunk, bp, rsa);
}

c_fn DSA * d2i_DSAPrivateKey_fp(FILE * fp, DSA * * dsa) {
  return ASN1_d2i_fp(DSA_new_thunk, d2i_DSAPrivateKey_thunk, fp, ((void * *)(1 ? dsa : (DSA * *)0)));
}

c_fn int i2d_DSAPrivateKey_fp(FILE * fp, const DSA * dsa) {
  return ASN1_i2d_fp(i2d_DSAPrivateKey_thunk, fp, ((void *)(1 ? dsa : (const DSA *)0)));
}

c_fn DSA * d2i_DSA_PUBKEY_fp(FILE * fp, DSA * * dsa) {
  return ASN1_d2i_fp(DSA_new_thunk, d2i_DSA_PUBKEY_thunk, fp, ((void * *)(1 ? dsa : (DSA * *)0)));
}

c_fn int i2d_DSA_PUBKEY_fp(FILE * fp, const DSA * dsa) {
  return ASN1_i2d_fp(i2d_DSA_PUBKEY_thunk, fp, ((void *)(1 ? dsa : (const DSA *)0)));
}

c_fn DSA * d2i_DSAPrivateKey_bio(BIO * bp, DSA * * dsa) {
  return ASN1_d2i_bio(DSA_new_thunk, d2i_DSAPrivateKey_thunk, bp, (void * *)dsa);
}

c_fn int i2d_DSAPrivateKey_bio(BIO * bp, const DSA * dsa) {
  return ASN1_i2d_bio(i2d_DSAPrivateKey_thunk, bp, ((void *)(1 ? dsa : (const DSA *)0)));
}

c_fn DSA * d2i_DSA_PUBKEY_bio(BIO * bp, DSA * * dsa) {
  return ASN1_d2i_bio(DSA_new_thunk, d2i_DSA_PUBKEY_thunk, bp, (void * *)dsa);
}

c_fn int i2d_DSA_PUBKEY_bio(BIO * bp, const DSA * dsa) {
  return ASN1_i2d_bio(i2d_DSA_PUBKEY_thunk, bp, dsa);
}

c_fn EC_KEY * d2i_EC_PUBKEY_fp(FILE * fp, EC_KEY * * eckey) {
  return ASN1_d2i_fp(EC_KEY_new_thunk, d2i_EC_PUBKEY_thunk, fp, ((void * *)(1 ? eckey : (EC_KEY * *)0)));
}

c_fn int i2d_EC_PUBKEY_fp(FILE * fp, const EC_KEY * eckey) {
  return ASN1_i2d_fp(i2d_EC_PUBKEY_thunk, fp, ((void *)(1 ? eckey : (const EC_KEY *)0)));
}

c_fn EC_KEY * d2i_ECPrivateKey_fp(FILE * fp, EC_KEY * * eckey) {
  return ASN1_d2i_fp(EC_KEY_new_thunk, d2i_ECPrivateKey_thunk, fp, ((void * *)(1 ? eckey : (EC_KEY * *)0)));
}

c_fn int i2d_ECPrivateKey_fp(FILE * fp, const EC_KEY * eckey) {
  return ASN1_i2d_fp(i2d_ECPrivateKey_thunk, fp, ((void *)(1 ? eckey : (const EC_KEY *)0)));
}

c_fn EC_KEY * d2i_EC_PUBKEY_bio(BIO * bp, EC_KEY * * eckey) {
  return ASN1_d2i_bio(EC_KEY_new_thunk, d2i_EC_PUBKEY_thunk, bp, ((void * *)(1 ? eckey : (EC_KEY * *)0)));
}

c_fn int i2d_EC_PUBKEY_bio(BIO * bp, const EC_KEY * ecdsa) {
  return ASN1_i2d_bio(i2d_EC_PUBKEY_thunk, bp, ((void *)(1 ? ecdsa : (const EC_KEY *)0)));
}

c_fn EC_KEY * d2i_ECPrivateKey_bio(BIO * bp, EC_KEY * * eckey) {
  return ASN1_d2i_bio(EC_KEY_new_thunk, d2i_ECPrivateKey_thunk, bp, ((void * *)(1 ? eckey : (EC_KEY * *)0)));
}

c_fn int i2d_ECPrivateKey_bio(BIO * bp, const EC_KEY * eckey) {
  return ASN1_i2d_bio(i2d_ECPrivateKey_thunk, bp, ((void *)(1 ? eckey : (const EC_KEY *)0)));
}

c_fn int X509_pubkey_digest(const X509 * data, const EVP_MD * type, unsigned char * md, unsigned int * len) {
  const ASN1_BIT_STRING * key = X509_get0_pubkey_bitstr(data);
  if (key == ((void *)0))
    return 0;
  return EVP_Digest(key->data, key->length, md, len, type, ((void *)0));
}

c_fn int ossl_x509_internal_fingerprint(const ASN1_ITEM * it, const void * val, unsigned char * hash) {
  static const unsigned char key[16] = { 0 };
  SIPHASH ctx = { 0 };
  unsigned char * der = ((void *)0);
  int der_len;
  der_len = ASN1_item_i2d((const ASN1_VALUE *)val, &der, it);
  if (der_len < 0)
    return 0;
  (void)SipHash_set_hash_size(&ctx, 8);
  (void)SipHash_Init(&ctx, key, 0, 0);
  SipHash_Update(&ctx, der, (size_t)der_len);
  (void)SipHash_Final(&ctx, hash, 8);
  CRYPTO_free(der, "crypto/x509/x_all.c", 676);
  return 1;
}

c_fn int X509_digest(const X509 * cert, const EVP_MD * md, unsigned char * data, unsigned int * len) {
  OSSL_LIB_CTX * libctx;
  const char * propq;
  ossl_x509_get0_libctx(cert, &libctx, &propq);
  return ossl_asn1_item_digest_ex((X509_it()), md, (char *)cert, data, len, libctx, propq);
}

c_fn ASN1_OCTET_STRING * ossl_x509_digest_sig_ex(const X509 * cert, EVP_MD * * md_used, int * md_is_fallback, OSSL_LIB_CTX * libctx, const char * propq) {
  unsigned int len;
  unsigned char hash[64];
  int mdnid;
  int pknid;
  EVP_MD * md = ((void *)0);
  const char * md_name;
  ASN1_OCTET_STRING * new;
  if (md_used != ((void *)0))
    *md_used = ((void *)0);
  if (md_is_fallback != ((void *)0))
    *md_is_fallback = 0;
  if (!OBJ_find_sigid_algs(X509_get_signature_nid(cert), &mdnid, &pknid)) {
    (ERR_new(), ERR_set_debug("crypto/x509/x_all.c", 708, __func__), ERR_set_error)((11), (144), ((void *)0));
    return ((void *)0);
  }
  if (mdnid == 0) {
    if (pknid == 912) {
      RSA_PSS_PARAMS * pss = ossl_rsa_pss_decode(&cert->sig_alg);
      const EVP_MD * mgf1md;
      const EVP_MD * mmd = ((void *)0);
      int saltlen;
      int trailerfield;
      if (pss == ((void *)0) || !ossl_rsa_pss_get_param_unverified(pss, &mmd, &mgf1md, &saltlen, &trailerfield) || mmd == ((void *)0)) {
        RSA_PSS_PARAMS_free(pss);
        (ERR_new(), ERR_set_debug("crypto/x509/x_all.c", 724, __func__), ERR_set_error)((11), (111), ((void *)0));
        return ((void *)0);
      }
      RSA_PSS_PARAMS_free(pss);
      if ((md = EVP_MD_fetch(libctx, EVP_MD_get0_name(mmd), propq)) == ((void *)0))
        return ((void *)0);
    } else
      if (pknid != 0) {
        switch (pknid) {
        case 1087:
          md_name = "SHA512";
        break;
        case 1088:
          md_name = "SHAKE256";
        break;
        default:
          md_name = "SHA256";
        break;
        }
        if ((md = EVP_MD_fetch(libctx, md_name, propq)) == ((void *)0))
          return ((void *)0);
        if (md_is_fallback != ((void *)0))
          *md_is_fallback = 1;
      } else {
        (ERR_new(), ERR_set_debug("crypto/x509/x_all.c", 755, __func__), ERR_set_error)((11), (111), ((void *)0));
        return ((void *)0);
      }
  } else
    if ((md = EVP_MD_fetch(libctx, OBJ_nid2sn(mdnid), propq)) == ((void *)0)) {
      (ERR_new(), ERR_set_debug("crypto/x509/x_all.c", 761, __func__), ERR_set_error)((11), (111), ((void *)0));
      return ((void *)0);
    }
  if (!X509_digest(cert, md, hash, &len) || (new = ASN1_OCTET_STRING_new()) == ((void *)0))
    goto err;
  if (ASN1_OCTET_STRING_set(new, hash, len)) {
    if (md_used != ((void *)0))
      *md_used = md;
    else
      EVP_MD_free(md);
    return new;
  }
  ASN1_OCTET_STRING_free(new);
  err:
  EVP_MD_free(md);
  return ((void *)0);
}

c_fn ASN1_OCTET_STRING * X509_digest_sig(const X509 * cert, EVP_MD * * md_used, int * md_is_fallback) {
  OSSL_LIB_CTX * libctx;
  const char * propq;
  if (cert == ((void *)0)) {
    if (md_used != ((void *)0))
      *md_used = ((void *)0);
    if (md_is_fallback != ((void *)0))
      *md_is_fallback = 0;
    (ERR_new(), ERR_set_debug("crypto/x509/x_all.c", 792, __func__), ERR_set_error)((11), ((258 | ((1 << 18L) | (2 << 18L)))), ((void *)0));
    return ((void *)0);
  }
  ossl_x509_get0_libctx(cert, &libctx, &propq);
  return ossl_x509_digest_sig_ex(cert, md_used, md_is_fallback, libctx, propq);
}

c_fn int X509_CRL_digest(const X509_CRL * data, const EVP_MD * type, unsigned char * md, unsigned int * len) {
  if (type == ((void *)0)) {
    (ERR_new(), ERR_set_debug("crypto/x509/x_all.c", 803, __func__), ERR_set_error)((11), ((258 | ((1 << 18L) | (2 << 18L)))), ((void *)0));
    return 0;
  }
  return ossl_asn1_item_digest_ex((X509_CRL_it()), type, (char *)data, md, len, data->libctx, data->propq);
}

c_fn int X509_REQ_digest(const X509_REQ * data, const EVP_MD * type, unsigned char * md, unsigned int * len) {
  OSSL_LIB_CTX * libctx;
  const char * propq;
  ossl_x509_req_get0_libctx(data, &libctx, &propq);
  return ossl_asn1_item_digest_ex((X509_REQ_it()), type, (char *)data, md, len, libctx, propq);
}

c_fn int X509_NAME_digest(const X509_NAME * data, const EVP_MD * type, unsigned char * md, unsigned int * len) {
  return ASN1_item_digest((X509_NAME_it()), type, (char *)data, md, len);
}

c_fn int PKCS7_ISSUER_AND_SERIAL_digest(PKCS7_ISSUER_AND_SERIAL * data, const EVP_MD * type, unsigned char * md, unsigned int * len) {
  return ASN1_item_digest((PKCS7_ISSUER_AND_SERIAL_it()), type, (char *)data, md, len);
}

c_fn X509_SIG * d2i_PKCS8_fp(FILE * fp, X509_SIG * * p8) {
  return ASN1_item_d2i_fp((X509_SIG_it()), fp, p8);
}

c_fn int i2d_PKCS8_fp(FILE * fp, const X509_SIG * p8) {
  return ASN1_item_i2d_fp((X509_SIG_it()), fp, p8);
}

c_fn X509_SIG * d2i_PKCS8_bio(BIO * bp, X509_SIG * * p8) {
  return ASN1_item_d2i_bio((X509_SIG_it()), bp, p8);
}

c_fn int i2d_PKCS8_bio(BIO * bp, const X509_SIG * p8) {
  return ASN1_item_i2d_bio((X509_SIG_it()), bp, p8);
}

c_fn X509_PUBKEY * d2i_X509_PUBKEY_fp(FILE * fp, X509_PUBKEY * * xpk) {
  return ASN1_item_d2i_fp((X509_PUBKEY_it()), fp, xpk);
}

c_fn int i2d_X509_PUBKEY_fp(FILE * fp, const X509_PUBKEY * xpk) {
  return ASN1_item_i2d_fp((X509_PUBKEY_it()), fp, xpk);
}

c_fn X509_PUBKEY * d2i_X509_PUBKEY_bio(BIO * bp, X509_PUBKEY * * xpk) {
  return ASN1_item_d2i_bio((X509_PUBKEY_it()), bp, xpk);
}

c_fn int i2d_X509_PUBKEY_bio(BIO * bp, const X509_PUBKEY * xpk) {
  return ASN1_item_i2d_bio((X509_PUBKEY_it()), bp, xpk);
}

c_fn PKCS8_PRIV_KEY_INFO * d2i_PKCS8_PRIV_KEY_INFO_fp(FILE * fp, PKCS8_PRIV_KEY_INFO * * p8inf) {
  return ASN1_item_d2i_fp((PKCS8_PRIV_KEY_INFO_it()), fp, p8inf);
}

c_fn int i2d_PKCS8_PRIV_KEY_INFO_fp(FILE * fp, const PKCS8_PRIV_KEY_INFO * p8inf) {
  return ASN1_item_i2d_fp((PKCS8_PRIV_KEY_INFO_it()), fp, p8inf);
}

c_fn int i2d_PKCS8PrivateKeyInfo_fp(FILE * fp, const EVP_PKEY * key) {
  PKCS8_PRIV_KEY_INFO * p8inf;
  int ret;
  p8inf = EVP_PKEY2PKCS8(key);
  if (p8inf == ((void *)0))
    return 0;
  ret = i2d_PKCS8_PRIV_KEY_INFO_fp(fp, p8inf);
  PKCS8_PRIV_KEY_INFO_free(p8inf);
  return ret;
}

c_fn int i2d_PrivateKey_fp(FILE * fp, const EVP_PKEY * pkey) {
  return ASN1_i2d_fp(i2d_PrivateKey_thunk, fp, ((void *)(1 ? pkey : (const EVP_PKEY *)0)));
}

c_fn EVP_PKEY * d2i_PrivateKey_fp(FILE * fp, EVP_PKEY * * a) {
  return ASN1_d2i_fp(EVP_PKEY_new_thunk, d2i_AutoPrivateKey_thunk, fp, ((void * *)(1 ? a : (EVP_PKEY * *)0)));
}

c_fn EVP_PKEY * d2i_PrivateKey_ex_fp(FILE * fp, EVP_PKEY * * a, OSSL_LIB_CTX * libctx, const char * propq) {
  BIO * b;
  void * ret;
  if ((b = BIO_new(BIO_s_file())) == ((void *)0)) {
    (ERR_new(), ERR_set_debug("crypto/x509/x_all.c", 924, __func__), ERR_set_error)((11), ((7 | (2 << 18L))), ((void *)0));
    return ((void *)0);
  }
  BIO_ctrl(b, 106, 0, (char *)(fp));
  ret = d2i_PrivateKey_ex_bio(b, a, libctx, propq);
  BIO_free(b);
  return ret;
}

c_fn int i2d_PUBKEY_fp(FILE * fp, const EVP_PKEY * pkey) {
  return ASN1_i2d_fp(i2d_PUBKEY_thunk, fp, ((void *)(1 ? pkey : (const EVP_PKEY *)0)));
}

c_fn EVP_PKEY * d2i_PUBKEY_ex_fp(FILE * fp, EVP_PKEY * * a, OSSL_LIB_CTX * libctx, const char * propq) {
  BIO * b;
  void * ret;
  if ((b = BIO_new(BIO_s_file())) == ((void *)0)) {
    (ERR_new(), ERR_set_debug("crypto/x509/x_all.c", 946, __func__), ERR_set_error)((11), ((7 | (2 << 18L))), ((void *)0));
    return ((void *)0);
  }
  BIO_ctrl(b, 106, 0, (char *)(fp));
  ret = d2i_PUBKEY_ex_bio(b, a, libctx, propq);
  BIO_free(b);
  return ret;
}

c_fn EVP_PKEY * d2i_PUBKEY_fp(FILE * fp, EVP_PKEY * * a) {
  return ASN1_d2i_fp(EVP_PKEY_new_thunk, d2i_PUBKEY_thunk, fp, ((void * *)(1 ? a : (EVP_PKEY * *)0)));
}

c_fn PKCS8_PRIV_KEY_INFO * d2i_PKCS8_PRIV_KEY_INFO_bio(BIO * bp, PKCS8_PRIV_KEY_INFO * * p8inf) {
  return ASN1_item_d2i_bio((PKCS8_PRIV_KEY_INFO_it()), bp, p8inf);
}

c_fn int i2d_PKCS8_PRIV_KEY_INFO_bio(BIO * bp, const PKCS8_PRIV_KEY_INFO * p8inf) {
  return ASN1_item_i2d_bio((PKCS8_PRIV_KEY_INFO_it()), bp, p8inf);
}

c_fn int i2d_PKCS8PrivateKeyInfo_bio(BIO * bp, const EVP_PKEY * key) {
  PKCS8_PRIV_KEY_INFO * p8inf;
  int ret;
  p8inf = EVP_PKEY2PKCS8(key);
  if (p8inf == ((void *)0))
    return 0;
  ret = i2d_PKCS8_PRIV_KEY_INFO_bio(bp, p8inf);
  PKCS8_PRIV_KEY_INFO_free(p8inf);
  return ret;
}

c_fn int i2d_PrivateKey_bio(BIO * bp, const EVP_PKEY * pkey) {
  return ASN1_i2d_bio(i2d_PrivateKey_thunk, bp, ((void *)(1 ? pkey : (const EVP_PKEY *)0)));
}

c_fn EVP_PKEY * d2i_PrivateKey_bio(BIO * bp, EVP_PKEY * * a) {
  return ASN1_d2i_bio(EVP_PKEY_new_thunk, d2i_AutoPrivateKey_thunk, bp, ((void * *)(1 ? a : (EVP_PKEY * *)0)));
}

c_fn EVP_PKEY * d2i_PrivateKey_ex_bio(BIO * bp, EVP_PKEY * * a, OSSL_LIB_CTX * libctx, const char * propq) {
  BUF_MEM * b = ((void *)0);
  const unsigned char * p;
  void * ret = ((void *)0);
  int len;
  len = asn1_d2i_read_bio(bp, &b);
  if (len < 0)
    goto err;
  p = (unsigned char *)b->data;
  ret = d2i_AutoPrivateKey_ex(a, &p, len, libctx, propq);
  err:
  BUF_MEM_free(b);
  return ret;
}

c_fn int i2d_PUBKEY_bio(BIO * bp, const EVP_PKEY * pkey) {
  return ASN1_i2d_bio(i2d_PUBKEY_thunk, bp, ((void *)(1 ? pkey : (const EVP_PKEY *)0)));
}

c_fn EVP_PKEY * d2i_PUBKEY_ex_bio(BIO * bp, EVP_PKEY * * a, OSSL_LIB_CTX * libctx, const char * propq) {
  BUF_MEM * b = ((void *)0);
  const unsigned char * p;
  void * ret = ((void *)0);
  int len;
  len = asn1_d2i_read_bio(bp, &b);
  if (len < 0)
    goto err;
  p = (unsigned char *)b->data;
  ret = d2i_PUBKEY_ex(a, &p, len, libctx, propq);
  err:
  BUF_MEM_free(b);
  return ret;
}

c_fn EVP_PKEY * d2i_PUBKEY_bio(BIO * bp, EVP_PKEY * * a) {
  return ASN1_d2i_bio(EVP_PKEY_new_thunk, d2i_PUBKEY_thunk, bp, ((void * *)(1 ? a : (EVP_PKEY * *)0)));
}

c_fn X509_ACERT * d2i_X509_ACERT_fp(FILE * fp, X509_ACERT * * acert) {
  return ASN1_item_d2i_fp((X509_ACERT_it()), fp, acert);
}

c_fn int i2d_X509_ACERT_fp(FILE * fp, const X509_ACERT * acert) {
  return ASN1_item_i2d_fp((X509_ACERT_it()), fp, acert);
}

c_fn X509_ACERT * d2i_X509_ACERT_bio(BIO * bp, X509_ACERT * * acert) {
  return ASN1_item_d2i_bio((X509_ACERT_it()), bp, acert);
}

c_fn int i2d_X509_ACERT_bio(BIO * bp, const X509_ACERT * acert) {
  return ASN1_item_i2d_bio((X509_ACERT_it()), bp, acert);
}

c_tu_end sourceTU

end OpenSSL.CryptoX509.XAll
