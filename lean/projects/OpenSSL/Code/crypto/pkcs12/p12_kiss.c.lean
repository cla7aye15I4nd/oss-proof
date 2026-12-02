import C99.DSL

set_option maxRecDepth 2000000
set_option maxHeartbeats 0

namespace OpenSSL.CryptoPkcs12.P12Kiss

open C99

c_tu_begin sourceTU "crypto/pkcs12/p12_kiss.c"


c_typedef unsigned long size_t;

c_typedef unsigned int __uint32_t;

c_typedef unsigned long __uint64_t;

c_typedef __uint32_t uint32_t;

c_typedef __uint64_t uint64_t;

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

c_proto void OPENSSL_sk_free(OPENSSL_STACK * arg0);

c_proto void OPENSSL_sk_pop_free(OPENSSL_STACK * st, OPENSSL_sk_freefunc func);

c_proto int OPENSSL_sk_push(OPENSSL_STACK * st, const void * data);

c_proto void * OPENSSL_sk_shift(OPENSSL_STACK * st);

c_proto void * OPENSSL_sk_pop(OPENSSL_STACK * st);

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

c_fwd struct buf_mem_st;

c_typedef struct buf_mem_st BUF_MEM;

c_fwd struct evp_cipher_st;

c_typedef struct evp_cipher_st EVP_CIPHER;

c_fwd struct evp_pkey_st;

c_typedef struct evp_pkey_st EVP_PKEY;

c_fwd struct evp_skey_st;

c_typedef struct evp_skey_st EVP_SKEY;

c_fwd struct x509_st;

c_typedef struct x509_st X509;

c_fwd struct X509_algor_st;

c_typedef struct X509_algor_st X509_ALGOR;

c_fwd struct X509_name_st;

c_typedef struct X509_name_st X509_NAME;

c_fwd struct X509_pubkey_st;

c_typedef struct X509_pubkey_st X509_PUBKEY;

c_fwd struct pkcs8_priv_key_info_st;

c_typedef struct pkcs8_priv_key_info_st PKCS8_PRIV_KEY_INFO;

c_fwd struct X509_POLICY_CACHE_st;

c_typedef struct X509_POLICY_CACHE_st X509_POLICY_CACHE;

c_fwd struct AUTHORITY_KEYID_st;

c_typedef struct AUTHORITY_KEYID_st AUTHORITY_KEYID;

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

c_typedef void CRYPTO_RWLOCK;

c_fwd struct stack_st_void;

c_struct crypto_ex_data_st {
  OSSL_LIB_CTX * ctx;
  struct stack_st_void * sk;
};

c_fwd struct stack_st_void;

c_pp "void * CRYPTO_zalloc(size_t, const char *, int) __attribute__((malloc));"
c_proto void * CRYPTO_zalloc(size_t num, const char * file, int line);

c_proto void CRYPTO_free(void * ptr, const char * file, int line);

c_struct buf_mem_st {
  size_t length;
  char * data;
  size_t max;
  unsigned long flags;
};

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

c_proto int ASN1_STRING_to_UTF8(unsigned char * * out, const ASN1_STRING * in);

c_pp "__attribute__((unused))"
c_fn static inline int ERR_GET_LIB(unsigned long errcode) {
  if ((((errcode) & ((unsigned int)2147483647 + 1)) != 0))
    return 2;
  return (errcode >> 23L) & 255;
}

c_pp "__attribute__((unused))"
c_fn static inline int ERR_GET_REASON(unsigned long errcode) {
  if ((((errcode) & ((unsigned int)2147483647 + 1)) != 0))
    return errcode & ((unsigned int)2147483647);
  return errcode & 8388607;
}

c_proto void ERR_new(void);

c_proto void ERR_set_debug(const char * file, int line, const char * func);

c_proto void ERR_set_error(int lib, int reason, const char * fmt, ...);

c_proto unsigned long ERR_peek_last_error(void);

c_proto int ERR_set_mark(void);

c_proto int ERR_pop_to_mark(void);

c_proto OSSL_PARAM OSSL_PARAM_construct_utf8_string(const char * key, char * buf, size_t bsize);

c_proto OSSL_PARAM OSSL_PARAM_construct_octet_string(const char * key, void * buf, size_t bsize);

c_proto OSSL_PARAM OSSL_PARAM_construct_end(void);

c_proto int OBJ_obj2nid(const ASN1_OBJECT * o);

c_fwd struct stack_st_EVP_SKEY;

c_typedef void (*sk_EVP_SKEY_freefunc)(EVP_SKEY *);

c_typedef EVP_SKEY * (*sk_EVP_SKEY_copyfunc)(const EVP_SKEY *);

c_fn static inline void sk_EVP_SKEY_freefunc_thunk(OPENSSL_sk_freefunc freefunc_arg, void * ptr) {
  sk_EVP_SKEY_freefunc freefunc = (sk_EVP_SKEY_freefunc)freefunc_arg;
  freefunc((EVP_SKEY *)ptr);
}

c_fn static inline void * sk_EVP_SKEY_copyfunc_thunk(OPENSSL_sk_copyfunc copyfunc_arg, const void * ptr) {
  sk_EVP_SKEY_copyfunc copyfunc = (sk_EVP_SKEY_copyfunc)copyfunc_arg;
  return (void *)copyfunc((const EVP_SKEY *)ptr);
}

c_fn static inline int sk_EVP_SKEY_cmpfunc_thunk(int (*cmp)(const void *, const void *), const void * a, const void * b) {
  int (*realcmp)(const EVP_SKEY *const *, const EVP_SKEY *const *) = (int (*)(const EVP_SKEY *const *, const EVP_SKEY *const *))(cmp);
  const EVP_SKEY *const * at = (const EVP_SKEY *const *)a;
  const EVP_SKEY *const * bt = (const EVP_SKEY *const *)b;
  return realcmp(at, bt);
}

c_pp "__attribute__((unused))"
c_fn static inline EVP_SKEY * ossl_check_EVP_SKEY_type(EVP_SKEY * ptr) {
  return ptr;
}

c_pp "__attribute__((unused))"
c_fn static inline const OPENSSL_STACK * ossl_check_const_EVP_SKEY_sk_type(const struct stack_st_EVP_SKEY * sk) {
  return (const OPENSSL_STACK *)sk;
}

c_pp "__attribute__((unused))"
c_fn static inline OPENSSL_STACK * ossl_check_EVP_SKEY_sk_type(struct stack_st_EVP_SKEY * sk) {
  return (OPENSSL_STACK *)sk;
}

c_proto void EVP_PKEY_free(EVP_PKEY * pkey);

c_proto void EVP_SKEY_free(EVP_SKEY * skey);

c_fwd struct stack_st_X509;

c_typedef void (*sk_X509_freefunc)(X509 *);

c_typedef X509 * (*sk_X509_copyfunc)(const X509 *);

c_fn static inline void sk_X509_freefunc_thunk(OPENSSL_sk_freefunc freefunc_arg, void * ptr) {
  sk_X509_freefunc freefunc = (sk_X509_freefunc)freefunc_arg;
  freefunc((X509 *)ptr);
}

c_fn static inline void * sk_X509_copyfunc_thunk(OPENSSL_sk_copyfunc copyfunc_arg, const void * ptr) {
  sk_X509_copyfunc copyfunc = (sk_X509_copyfunc)copyfunc_arg;
  return (void *)copyfunc((const X509 *)ptr);
}

c_fn static inline int sk_X509_cmpfunc_thunk(int (*cmp)(const void *, const void *), const void * a, const void * b) {
  int (*realcmp)(const X509 *const *, const X509 *const *) = (int (*)(const X509 *const *, const X509 *const *))(cmp);
  const X509 *const * at = (const X509 *const *)a;
  const X509 *const * bt = (const X509 *const *)b;
  return realcmp(at, bt);
}

c_pp "__attribute__((unused))"
c_fn static inline X509 * ossl_check_X509_type(X509 * ptr) {
  return ptr;
}

c_pp "__attribute__((unused))"
c_fn static inline const OPENSSL_STACK * ossl_check_const_X509_sk_type(const struct stack_st_X509 * sk) {
  return (const OPENSSL_STACK *)sk;
}

c_pp "__attribute__((unused))"
c_fn static inline OPENSSL_STACK * ossl_check_X509_sk_type(struct stack_st_X509 * sk) {
  return (OPENSSL_STACK *)sk;
}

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

c_fwd struct stack_st_X509_EXTENSION;

c_fwd struct stack_st_X509_ATTRIBUTE;

c_fwd struct x509_cert_aux_st;

c_typedef struct x509_cert_aux_st X509_CERT_AUX;

c_fwd struct x509_cinf_st;

c_typedef struct x509_cinf_st X509_CINF;

c_struct PKCS7_CTX_st {
  OSSL_LIB_CTX * libctx;
  char * propq;
};

c_typedef struct PKCS7_CTX_st PKCS7_CTX;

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

c_fwd struct stack_st_PKCS7;

c_typedef void (*sk_PKCS7_freefunc)(PKCS7 *);

c_pp "__attribute__((unused))"
c_fn static inline const OPENSSL_STACK * ossl_check_const_PKCS7_sk_type(const struct stack_st_PKCS7 * sk) {
  return (const OPENSSL_STACK *)sk;
}

c_pp "__attribute__((unused))"
c_fn static inline OPENSSL_STACK * ossl_check_PKCS7_sk_type(struct stack_st_PKCS7 * sk) {
  return (OPENSSL_STACK *)sk;
}

c_pp "__attribute__((unused))"
c_fn static inline OPENSSL_sk_freefunc ossl_check_PKCS7_freefunc_type(sk_PKCS7_freefunc fr) {
  return (OPENSSL_sk_freefunc)fr;
}

c_proto extern void PKCS7_free(PKCS7 * a);

c_proto extern void X509_free(X509 * a);

c_proto int X509_alias_set1(X509 * x, const unsigned char * name, int len);

c_proto int X509_keyid_set1(X509 * x, const unsigned char * id, int len);

c_proto int X509_check_private_key(const X509 * cert, const EVP_PKEY * pkey);

c_proto void OSSL_STACK_OF_X509_free(struct stack_st_X509 * certs);

c_proto extern void PKCS8_PRIV_KEY_INFO_free(PKCS8_PRIV_KEY_INFO * a);

c_proto EVP_PKEY * EVP_PKCS82PKEY_ex(const PKCS8_PRIV_KEY_INFO * p8, OSSL_LIB_CTX * libctx, const char * propq);

c_fwd struct PKCS12_MAC_DATA_st;

c_typedef struct PKCS12_MAC_DATA_st PKCS12_MAC_DATA;

c_fwd struct PKCS12_st;

c_typedef struct PKCS12_st PKCS12;

c_fwd struct PKCS12_SAFEBAG_st;

c_typedef struct PKCS12_SAFEBAG_st PKCS12_SAFEBAG;

c_fwd struct stack_st_PKCS12_SAFEBAG;

c_typedef void (*sk_PKCS12_SAFEBAG_freefunc)(PKCS12_SAFEBAG *);

c_pp "__attribute__((unused))"
c_fn static inline const OPENSSL_STACK * ossl_check_const_PKCS12_SAFEBAG_sk_type(const struct stack_st_PKCS12_SAFEBAG * sk) {
  return (const OPENSSL_STACK *)sk;
}

c_pp "__attribute__((unused))"
c_fn static inline OPENSSL_STACK * ossl_check_PKCS12_SAFEBAG_sk_type(struct stack_st_PKCS12_SAFEBAG * sk) {
  return (OPENSSL_STACK *)sk;
}

c_pp "__attribute__((unused))"
c_fn static inline OPENSSL_sk_freefunc ossl_check_PKCS12_SAFEBAG_freefunc_type(sk_PKCS12_SAFEBAG_freefunc fr) {
  return (OPENSSL_sk_freefunc)fr;
}

c_proto int PKCS12_mac_present(const PKCS12 * p12);

c_proto const ASN1_TYPE * PKCS12_SAFEBAG_get0_attr(const PKCS12_SAFEBAG * bag, int attr_nid);

c_proto int PKCS12_SAFEBAG_get_nid(const PKCS12_SAFEBAG * bag);

c_proto int PKCS12_SAFEBAG_get_bag_nid(const PKCS12_SAFEBAG * bag);

c_proto X509 * PKCS12_SAFEBAG_get1_cert_ex(const PKCS12_SAFEBAG * bag, OSSL_LIB_CTX * libctx, const char * propq);

c_proto EVP_SKEY * PKCS8_PRIV_KEY_INFO_get1_skey(const PKCS8_PRIV_KEY_INFO * p8inf, OSSL_LIB_CTX * libctx, const char * propq, const OSSL_PARAM * extra_params, int strict);

c_proto const struct stack_st_PKCS12_SAFEBAG * PKCS12_SAFEBAG_get0_safes(const PKCS12_SAFEBAG * bag);

c_proto const PKCS8_PRIV_KEY_INFO * PKCS12_SAFEBAG_get0_p8inf(const PKCS12_SAFEBAG * bag);

c_proto PKCS8_PRIV_KEY_INFO * PKCS12_decrypt_skey_ex(const PKCS12_SAFEBAG * bag, const char * pass, int passlen, OSSL_LIB_CTX * ctx, const char * propq);

c_proto PKCS8_PRIV_KEY_INFO * PKCS12_decrypt_secretbag(const PKCS12_SAFEBAG * bag, const char * pass, int passlen, OSSL_LIB_CTX * ctx, const char * propq);

c_proto struct stack_st_PKCS12_SAFEBAG * PKCS12_unpack_p7data(PKCS7 * p7);

c_proto extern void PKCS12_SAFEBAG_free(PKCS12_SAFEBAG * a);

c_fwd struct pkcs12_parse_ctx_st;

c_typedef struct pkcs12_parse_ctx_st PKCS12_PARSE_CTX;

c_proto PKCS12_PARSE_CTX * PKCS12_PARSE_CTX_new(void);

c_proto void PKCS12_PARSE_CTX_free(PKCS12_PARSE_CTX * ctx);

c_proto void PKCS12_PARSE_CTX_set_pkey(PKCS12_PARSE_CTX * ctx, EVP_PKEY * * pkey);

c_proto void PKCS12_PARSE_CTX_set_cert(PKCS12_PARSE_CTX * ctx, X509 * * cert);

c_proto void PKCS12_PARSE_CTX_set_ca(PKCS12_PARSE_CTX * ctx, struct stack_st_X509 * * ca);

c_proto int PKCS12_parse_ex(PKCS12 * p12, const char * pass, PKCS12_PARSE_CTX * ctx, OSSL_LIB_CTX * libctx, const char * propq);

c_global extern const char *const OSSL_SKEY_PARAM_alias;

c_global extern const char *const OSSL_SKEY_PARAM_local_keyid;

c_struct PKCS12_MAC_DATA_st {
  X509_SIG * dinfo;
  ASN1_OCTET_STRING * salt;
  ASN1_INTEGER * iter;
};

c_struct PKCS12_st {
  ASN1_INTEGER * version;
  PKCS12_MAC_DATA * mac;
  PKCS7 * authsafes;
};

c_fwd struct pkcs12_bag_st;

c_struct PKCS12_SAFEBAG_st {
  ASN1_OBJECT * type;
  union {
    struct pkcs12_bag_st * bag;
    struct pkcs8_priv_key_info_st * keybag;
    X509_SIG * shkeybag;
    struct stack_st_PKCS12_SAFEBAG * safes;
    ASN1_TYPE * other;
  } value;
  struct stack_st_X509_ATTRIBUTE * attrib;
};

c_struct pkcs12_bag_st {
  ASN1_OBJECT * type;
  union {
    ASN1_OCTET_STRING * x509cert;
    ASN1_OCTET_STRING * x509crl;
    ASN1_OCTET_STRING * octet;
    ASN1_IA5STRING * sdsicert;
    ASN1_TYPE * other;
  } value;
};

c_struct pkcs12_parse_ctx_st {
  EVP_PKEY * * pkey;
  X509 * * cert;
  struct stack_st_X509 * * ca;
  struct stack_st_EVP_SKEY * * skeys;
  struct stack_st_X509 * ocerts;
};

c_proto int ossl_pkcs12_verify_mac(PKCS12 * p12, const char * pass, int passlen, OSSL_LIB_CTX * libctx, const char * propq);

c_proto struct stack_st_PKCS7 * ossl_pkcs12_unpack_authsafes_ex(const PKCS12 * p12, OSSL_LIB_CTX * libctx, const char * propq);

c_proto struct stack_st_PKCS12_SAFEBAG * ossl_pkcs12_unpack_p7encdata_ex(PKCS7 * p7, const char * pass, int passlen, OSSL_LIB_CTX * libctx, const char * propq);

c_typedef struct {
  _Atomic(int) val;
} CRYPTO_REF_COUNT;

c_fwd struct stack_st_GENERAL_NAME;

c_typedef struct stack_st_GENERAL_NAME GENERAL_NAMES;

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

c_struct asn1_object_st {
  const char * sn;
  const char * ln;
  int nid;
  int length;
  const unsigned char * data;
  int flags;
};

c_struct X509_name_st {
  struct stack_st_X509_NAME_ENTRY * entries;
  int modified;
  BUF_MEM * bytes;
  unsigned char * canon_enc;
  int canon_enclen;
  uint64_t canon_hash;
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

c_proto int ossl_x509_add_cert_new(struct stack_st_X509 * * sk, const X509 * cert, int flags);

c_proto static int parse_pk12(PKCS12 * p12, const char * pass, int passlen, PKCS12_PARSE_CTX * ctx, OSSL_LIB_CTX * libctx, const char * propq);

c_proto static int parse_bags(const struct stack_st_PKCS12_SAFEBAG * bags, const char * pass, int passlen, PKCS12_PARSE_CTX * ctx, OSSL_LIB_CTX * libctx, const char * propq);

c_proto static int parse_bag(PKCS12_SAFEBAG * bag, const char * pass, int passlen, PKCS12_PARSE_CTX * ctx, OSSL_LIB_CTX * libctx, const char * propq);

c_fn PKCS12_PARSE_CTX * PKCS12_PARSE_CTX_new(void) {
  return CRYPTO_zalloc((sizeof(PKCS12_PARSE_CTX)), "crypto/pkcs12/p12_kiss.c", 34);
}

c_fn void PKCS12_PARSE_CTX_free(PKCS12_PARSE_CTX * ctx) {
  CRYPTO_free(ctx, "crypto/pkcs12/p12_kiss.c", 39);
}

c_fn void PKCS12_PARSE_CTX_set_pkey(PKCS12_PARSE_CTX * ctx, EVP_PKEY * * pkey) {
  ctx->pkey = pkey;
}

c_fn void PKCS12_PARSE_CTX_set_cert(PKCS12_PARSE_CTX * ctx, X509 * * cert) {
  ctx->cert = cert;
}

c_fn void PKCS12_PARSE_CTX_set_ca(PKCS12_PARSE_CTX * ctx, struct stack_st_X509 * * ca) {
  ctx->ca = ca;
}

c_fn void PKCS12_PARSE_CTX_set_skeys(PKCS12_PARSE_CTX * ctx, struct stack_st_EVP_SKEY * * skeys) {
  ctx->skeys = skeys;
}

c_fn int PKCS12_parse_ex(PKCS12 * p12, const char * pass, PKCS12_PARSE_CTX * ctx, OSSL_LIB_CTX * libctx, const char * propq) {
  X509 * x = ((void *)0);
  struct stack_st_X509 * initial_ca = ((void *)0);
  struct stack_st_EVP_SKEY * initial_skeys = ((void *)0);
  int initial_ca_count = 0;
  int initial_skeys_count = 0;
  int ca_added_count = 0;
  int skeys_added_count = 0;
  if (p12 == ((void *)0)) {
    (ERR_new(), ERR_set_debug("crypto/pkcs12/p12_kiss.c", 80, __func__), ERR_set_error)((35), (105), ((void *)0));
    return 0;
  }
  if (ctx == ((void *)0)) {
    (ERR_new(), ERR_set_debug("crypto/pkcs12/p12_kiss.c", 85, __func__), ERR_set_error)((35), ((258 | ((1 << 18L) | (2 << 18L)))), ((void *)0));
    return 0;
  }
  initial_ca = ctx->ca != ((void *)0) ? *ctx->ca : ((void *)0);
  initial_ca_count = initial_ca == ((void *)0) ? 0 : OPENSSL_sk_num(ossl_check_const_X509_sk_type(initial_ca));
  initial_skeys = ctx->skeys != ((void *)0) ? *ctx->skeys : ((void *)0);
  initial_skeys_count = initial_skeys == ((void *)0) ? 0 : OPENSSL_sk_num(ossl_check_const_EVP_SKEY_sk_type(initial_skeys));
  if (ctx->pkey != ((void *)0))
    *ctx->pkey = ((void *)0);
  if (ctx->cert != ((void *)0))
    *ctx->cert = ((void *)0);
  ctx->ocerts = ((void *)0);
  if (PKCS12_mac_present(p12)) {
    if (pass == ((void *)0) || *pass == '\x00') {
      if (ossl_pkcs12_verify_mac(p12, ((void *)0), 0, libctx, propq))
        pass = ((void *)0);
      else
        if (ossl_pkcs12_verify_mac(p12, "", 0, libctx, propq))
          pass = "";
        else {
          (ERR_new(), ERR_set_debug("crypto/pkcs12/p12_kiss.c", 114, __func__), ERR_set_error)((35), (113), ((void *)0));
          goto err;
        }
    } else
      if (!ossl_pkcs12_verify_mac(p12, pass, -1, libctx, propq)) {
        (ERR_new(), ERR_set_debug("crypto/pkcs12/p12_kiss.c", 118, __func__), ERR_set_error)((35), (113), ((void *)0));
        goto err;
      }
  } else
    if (pass == ((void *)0) || *pass == '\x00') {
      pass = ((void *)0);
    }
  if ((ctx->cert != ((void *)0) || ctx->ca != ((void *)0)) && (ctx->ocerts = ((struct stack_st_X509 *)OPENSSL_sk_set_thunks(OPENSSL_sk_set_copy_thunks(OPENSSL_sk_set_cmp_thunks(OPENSSL_sk_new_null(), sk_X509_cmpfunc_thunk), sk_X509_copyfunc_thunk), sk_X509_freefunc_thunk))) == ((void *)0)) {
    (ERR_new(), ERR_set_debug("crypto/pkcs12/p12_kiss.c", 128, __func__), ERR_set_error)((35), ((15 | (2 << 18L))), ((void *)0));
    goto err;
  }
  if (!parse_pk12(p12, pass, -1, ctx, libctx, propq)) {
    int err = ERR_peek_last_error();
    if (ERR_GET_LIB(err) != 6 && ERR_GET_REASON(err) != 156)
      (ERR_new(), ERR_set_debug("crypto/pkcs12/p12_kiss.c", 137, __func__), ERR_set_error)((35), (114), ((void *)0));
    goto err;
  }
  while ((x = ((X509 *)OPENSSL_sk_shift(ossl_check_X509_sk_type(ctx->ocerts)))) != ((void *)0)) {
    if (ctx->pkey != ((void *)0) && *ctx->pkey != ((void *)0) && ctx->cert != ((void *)0) && *ctx->cert == ((void *)0)) {
      int match;
      ERR_set_mark();
      match = X509_check_private_key(x, *ctx->pkey);
      ERR_pop_to_mark();
      if (match) {
        *ctx->cert = x;
        continue;
      }
    }
    if (ctx->ca != ((void *)0)) {
      if (!ossl_x509_add_cert_new(ctx->ca, x, 0))
        goto err;
      continue;
    }
    X509_free(x);
  }
  OPENSSL_sk_free(ossl_check_X509_sk_type(ctx->ocerts));
  ctx->ocerts = ((void *)0);
  return 1;
  err:
  if (ctx->pkey != ((void *)0)) {
    EVP_PKEY_free(*ctx->pkey);
    *ctx->pkey = ((void *)0);
  }
  if (ctx->cert != ((void *)0)) {
    X509_free(*ctx->cert);
    *ctx->cert = ((void *)0);
  }
  skeys_added_count = ctx->skeys == ((void *)0) || *ctx->skeys == ((void *)0) ? 0 : OPENSSL_sk_num(ossl_check_const_EVP_SKEY_sk_type(*ctx->skeys)) - initial_skeys_count;
  while (skeys_added_count > 0) {
    EVP_SKEY * t_skey = ((EVP_SKEY *)OPENSSL_sk_pop(ossl_check_EVP_SKEY_sk_type(*ctx->skeys)));
    EVP_SKEY_free(t_skey);
    skeys_added_count.-;
  }
  if (initial_skeys == ((void *)0) && ctx->skeys != ((void *)0)) {
    OPENSSL_sk_free(ossl_check_EVP_SKEY_sk_type(*ctx->skeys));
    *ctx->skeys = ((void *)0);
  }
  ca_added_count = ctx->ca == ((void *)0) || *ctx->ca == ((void *)0) ? 0 : OPENSSL_sk_num(ossl_check_const_X509_sk_type(*ctx->ca)) - initial_ca_count;
  while (ca_added_count > 0) {
    X509 * t_cert = ((X509 *)OPENSSL_sk_pop(ossl_check_X509_sk_type(*ctx->ca)));
    X509_free(t_cert);
    ca_added_count.-;
  }
  if (initial_ca == ((void *)0) && ctx->ca != ((void *)0)) {
    OPENSSL_sk_free(ossl_check_X509_sk_type(*ctx->ca));
    *ctx->ca = ((void *)0);
  }
  X509_free(x);
  OSSL_STACK_OF_X509_free(ctx->ocerts);
  ctx->ocerts = ((void *)0);
  return 0;
}

c_fn int PKCS12_parse(PKCS12 * p12, const char * pass, EVP_PKEY * * pkey, X509 * * cert, struct stack_st_X509 * * ca) {
  PKCS12_PARSE_CTX * ctx;
  int ret;
  if (pkey != ((void *)0))
    *pkey = ((void *)0);
  if (cert != ((void *)0))
    *cert = ((void *)0);
  if (p12 == ((void *)0)) {
    (ERR_new(), ERR_set_debug("crypto/pkcs12/p12_kiss.c", 219, __func__), ERR_set_error)((35), (105), ((void *)0));
    return 0;
  }
  ctx = PKCS12_PARSE_CTX_new();
  if (ctx == ((void *)0))
    return 0;
  PKCS12_PARSE_CTX_set_pkey(ctx, pkey);
  PKCS12_PARSE_CTX_set_cert(ctx, cert);
  PKCS12_PARSE_CTX_set_ca(ctx, ca);
  ret = PKCS12_parse_ex(p12, pass, ctx, p12->authsafes->ctx.libctx, p12->authsafes->ctx.propq);
  PKCS12_PARSE_CTX_free(ctx);
  return ret;
}

c_fn static int parse_pk12(PKCS12 * p12, const char * pass, int passlen, PKCS12_PARSE_CTX * ctx, OSSL_LIB_CTX * libctx, const char * propq) {
  struct stack_st_PKCS7 * asafes;
  struct stack_st_PKCS12_SAFEBAG * bags;
  int i;
  int bagnid;
  PKCS7 * p7;
  if ((asafes = ossl_pkcs12_unpack_authsafes_ex(p12, libctx, propq)) == ((void *)0))
    return 0;
  for (i = 0; i < OPENSSL_sk_num(ossl_check_const_PKCS7_sk_type(asafes)); i++) {
    p7 = ((PKCS7 *)OPENSSL_sk_value(ossl_check_const_PKCS7_sk_type(asafes), (i)));
    bagnid = OBJ_obj2nid(p7->type);
    if (bagnid == 21) {
      bags = PKCS12_unpack_p7data(p7);
    } else
      if (bagnid == 26) {
        bags = ossl_pkcs12_unpack_p7encdata_ex(p7, pass, passlen, libctx, propq);
      } else
        continue;
    if (!bags) {
      OPENSSL_sk_pop_free(ossl_check_PKCS7_sk_type(asafes), ossl_check_PKCS7_freefunc_type(PKCS7_free));
      return 0;
    }
    if (!parse_bags(bags, pass, passlen, ctx, libctx, propq)) {
      OPENSSL_sk_pop_free(ossl_check_PKCS12_SAFEBAG_sk_type(bags), ossl_check_PKCS12_SAFEBAG_freefunc_type(PKCS12_SAFEBAG_free));
      OPENSSL_sk_pop_free(ossl_check_PKCS7_sk_type(asafes), ossl_check_PKCS7_freefunc_type(PKCS7_free));
      return 0;
    }
    OPENSSL_sk_pop_free(ossl_check_PKCS12_SAFEBAG_sk_type(bags), ossl_check_PKCS12_SAFEBAG_freefunc_type(PKCS12_SAFEBAG_free));
  }
  OPENSSL_sk_pop_free(ossl_check_PKCS7_sk_type(asafes), ossl_check_PKCS7_freefunc_type(PKCS7_free));
  return 1;
}

c_fn static int parse_bags(const struct stack_st_PKCS12_SAFEBAG * bags, const char * pass, int passlen, PKCS12_PARSE_CTX * ctx, OSSL_LIB_CTX * libctx, const char * propq) {
  int i;
  for (i = 0; i < OPENSSL_sk_num(ossl_check_const_PKCS12_SAFEBAG_sk_type(bags)); i++) {
    if (!parse_bag(((PKCS12_SAFEBAG *)OPENSSL_sk_value(ossl_check_const_PKCS12_SAFEBAG_sk_type(bags), (i))), pass, passlen, ctx, libctx, propq))
      return 0;
  }
  return 1;
}

c_fn static int parse_bag(PKCS12_SAFEBAG * bag, const char * pass, int passlen, PKCS12_PARSE_CTX * ctx, OSSL_LIB_CTX * libctx, const char * propq) {
  PKCS8_PRIV_KEY_INFO * p8;
  X509 * x509;
  const ASN1_TYPE * attrib;
  ASN1_BMPSTRING * fname = ((void *)0);
  ASN1_OCTET_STRING * lkid = ((void *)0);
  if ((attrib = PKCS12_SAFEBAG_get0_attr(bag, 156))) {
    if (attrib->type != 30)
      return 0;
    fname = attrib->value.bmpstring;
  }
  if ((attrib = PKCS12_SAFEBAG_get0_attr(bag, 157))) {
    if (attrib->type != 4)
      return 0;
    lkid = attrib->value.octet_string;
  }
  switch (PKCS12_SAFEBAG_get_nid(bag)) {
  case 150:
    if (ctx->pkey == ((void *)0) || *ctx->pkey != ((void *)0))
      return 1;
  *ctx->pkey = EVP_PKCS82PKEY_ex(PKCS12_SAFEBAG_get0_p8inf(bag), libctx, propq);
  if (*ctx->pkey == ((void *)0))
    return 0;
  break;
  case 151:
    if (ctx->pkey == ((void *)0) || *ctx->pkey != ((void *)0))
      return 1;
  if ((p8 = PKCS12_decrypt_skey_ex(bag, pass, passlen, libctx, propq)) == ((void *)0))
    return 0;
  *ctx->pkey = EVP_PKCS82PKEY_ex(p8, libctx, propq);
  PKCS8_PRIV_KEY_INFO_free(p8);
  if (!(*ctx->pkey))
    return 0;
  break;
  case 152:
    if (ctx->ocerts == ((void *)0) || PKCS12_SAFEBAG_get_bag_nid(bag) != 158)
      return 1;
  if ((x509 = PKCS12_SAFEBAG_get1_cert_ex(bag, libctx, propq)) == ((void *)0))
    return 0;
  if (lkid && !X509_keyid_set1(x509, lkid->data, lkid->length)) {
    X509_free(x509);
    return 0;
  }
  if (fname) {
    int len;
    int r;
    unsigned char * data;
    len = ASN1_STRING_to_UTF8(&data, fname);
    if (len >= 0) {
      r = X509_alias_set1(x509, data, len);
      CRYPTO_free(data, "crypto/pkcs12/p12_kiss.c", 350);
      if (!r) {
        X509_free(x509);
        return 0;
      }
    }
  }
  if (!OPENSSL_sk_push(ossl_check_X509_sk_type(ctx->ocerts), ossl_check_X509_type(x509))) {
    X509_free(x509);
    return 0;
  }
  break;
  case 154:
    if (ctx->skeys == ((void *)0))
      return 1;
  if (PKCS12_SAFEBAG_get_bag_nid(bag) != 151)
    return 1;
  {
    EVP_SKEY * skey;
    OSSL_PARAM extra[3];
    int nparams = 0;
    unsigned char * fname_utf8 = ((void *)0);
    int fname_utf8_len = 0;
    PKCS8_PRIV_KEY_INFO * p8sb = PKCS12_decrypt_secretbag(bag, pass, passlen, libctx, propq);
    if (p8sb == ((void *)0))
      return 0;
    if (fname) {
      fname_utf8_len = ASN1_STRING_to_UTF8(&fname_utf8, fname);
      if (fname_utf8_len >= 0)
        extra[nparams++] = OSSL_PARAM_construct_utf8_string(OSSL_SKEY_PARAM_alias, (char *)fname_utf8, (size_t)fname_utf8_len);
    }
    if (lkid)
      extra[nparams++] = OSSL_PARAM_construct_octet_string(OSSL_SKEY_PARAM_local_keyid, lkid->data, (size_t)lkid->length);
    extra[nparams] = OSSL_PARAM_construct_end();
    skey = PKCS8_PRIV_KEY_INFO_get1_skey(p8sb, libctx, propq, extra, 1);
    PKCS8_PRIV_KEY_INFO_free(p8sb);
    CRYPTO_free(fname_utf8, "crypto/pkcs12/p12_kiss.c", 398);
    if (skey == ((void *)0)) {
      (ERR_new(), ERR_set_debug("crypto/pkcs12/p12_kiss.c", 400, __func__), ERR_set_error)((35), (114), ((void *)0));
      return 0;
    }
    if (*ctx->skeys == ((void *)0) && (*ctx->skeys = ((struct stack_st_EVP_SKEY *)OPENSSL_sk_set_thunks(OPENSSL_sk_set_copy_thunks(OPENSSL_sk_set_cmp_thunks(OPENSSL_sk_new_null(), sk_EVP_SKEY_cmpfunc_thunk), sk_EVP_SKEY_copyfunc_thunk), sk_EVP_SKEY_freefunc_thunk))) == ((void *)0)) {
      EVP_SKEY_free(skey);
      return 0;
    }
    if (!OPENSSL_sk_push(ossl_check_EVP_SKEY_sk_type(*ctx->skeys), ossl_check_EVP_SKEY_type(skey))) {
      EVP_SKEY_free(skey);
      return 0;
    }
  }
  return 1;
  case 155:
    return parse_bags(PKCS12_SAFEBAG_get0_safes(bag), pass, passlen, ctx, libctx, propq);
  default:
    return 1;
  }
  return 1;
}

c_tu_end sourceTU

end OpenSSL.CryptoPkcs12.P12Kiss
