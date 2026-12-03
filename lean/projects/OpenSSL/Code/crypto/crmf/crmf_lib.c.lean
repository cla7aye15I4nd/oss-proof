import C99.DSL

set_option maxRecDepth 2000000
set_option maxHeartbeats 0

namespace OpenSSL.CryptoCrmf.CrmfLib

open C99

c_tu_begin sourceTU "crypto/crmf/crmf_lib.c"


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

c_typedef unsigned int __uint32_t;

c_typedef long __int64_t;

c_typedef unsigned long __uint64_t;

c_typedef __int64_t int64_t;

c_typedef __uint32_t uint32_t;

c_typedef __uint64_t uint64_t;

c_typedef unsigned long size_t;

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

c_fwd struct evp_cipher_ctx_st;

c_typedef struct evp_cipher_ctx_st EVP_CIPHER_CTX;

c_fwd struct evp_md_st;

c_typedef struct evp_md_st EVP_MD;

c_fwd struct evp_pkey_st;

c_typedef struct evp_pkey_st EVP_PKEY;

c_fwd struct evp_pkey_ctx_st;

c_typedef struct evp_pkey_ctx_st EVP_PKEY_CTX;

c_fwd struct x509_st;

c_typedef struct x509_st X509;

c_fwd struct X509_algor_st;

c_typedef struct X509_algor_st X509_ALGOR;

c_fwd struct X509_name_st;

c_typedef struct X509_name_st X509_NAME;

c_fwd struct X509_pubkey_st;

c_typedef struct X509_pubkey_st X509_PUBKEY;

c_fwd struct x509_store_st;

c_typedef struct x509_store_st X509_STORE;

c_fwd struct X509_VERIFY_PARAM_st;

c_typedef struct X509_VERIFY_PARAM_st X509_VERIFY_PARAM;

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

c_proto void CRYPTO_clear_free(void * ptr, size_t num, const char * file, int line);

c_proto int BIO_free(BIO * a);

c_struct buf_mem_st {
  size_t length;
  char * data;
  size_t max;
  unsigned long flags;
};

c_pp "extern int strcmp(const char *, const char *) __attribute__((nothrow, pure, nonnull(1, 2)));"
c_proto extern int strcmp(const char * __s1, const char * __s2);

c_fwd struct stack_st_X509_ALGOR;

c_struct ASN1_ENCODING_st {
  unsigned char * enc;
  long len;
  int modified;
};

c_typedef struct ASN1_ENCODING_st ASN1_ENCODING;

c_fwd struct ASN1_TEMPLATE_st;

c_typedef struct ASN1_TEMPLATE_st ASN1_TEMPLATE;

c_fwd struct ASN1_VALUE_st;

c_typedef struct ASN1_VALUE_st ASN1_VALUE;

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

c_fwd struct stack_st_ASN1_OBJECT;

c_typedef void (*sk_ASN1_OBJECT_freefunc)(ASN1_OBJECT *);

c_pp "__attribute__((unused))"
c_fn static inline const OPENSSL_STACK * ossl_check_const_ASN1_OBJECT_sk_type(const struct stack_st_ASN1_OBJECT * sk) {
  return (const OPENSSL_STACK *)sk;
}

c_pp "__attribute__((unused))"
c_fn static inline OPENSSL_STACK * ossl_check_ASN1_OBJECT_sk_type(struct stack_st_ASN1_OBJECT * sk) {
  return (OPENSSL_STACK *)sk;
}

c_pp "__attribute__((unused))"
c_fn static inline OPENSSL_sk_freefunc ossl_check_ASN1_OBJECT_freefunc_type(sk_ASN1_OBJECT_freefunc fr) {
  return (OPENSSL_sk_freefunc)fr;
}

c_proto void ASN1_OBJECT_free(ASN1_OBJECT * a);

c_proto extern ASN1_STRING * ASN1_STRING_dup(const ASN1_STRING * a);

c_proto extern ASN1_INTEGER * ASN1_INTEGER_new(void);

c_proto extern void ASN1_INTEGER_free(ASN1_INTEGER * a);

c_proto extern ASN1_INTEGER * ASN1_INTEGER_dup(const ASN1_INTEGER * a);

c_proto extern ASN1_NULL * ASN1_NULL_new(void);

c_proto int ASN1_INTEGER_get_int64(int64_t * pr, const ASN1_INTEGER * a);

c_proto int ASN1_INTEGER_set(ASN1_INTEGER * a, long v);

c_proto int ASN1_item_sign_ex(const ASN1_ITEM * it, X509_ALGOR * algor1, X509_ALGOR * algor2, ASN1_BIT_STRING * signature, const void * data, const ASN1_OCTET_STRING * id, EVP_PKEY * pkey, const EVP_MD * md, OSSL_LIB_CTX * libctx, const char * propq);

c_proto int ASN1_item_verify_ex(const ASN1_ITEM * it, const X509_ALGOR * alg, const ASN1_BIT_STRING * signature, const void * data, const ASN1_OCTET_STRING * id, EVP_PKEY * pkey, OSSL_LIB_CTX * libctx, const char * propq);

c_proto void * ASN1_item_d2i_bio(const ASN1_ITEM * it, BIO * in, void * pval);

c_proto int ASN1_TYPE_get_octetstring(const ASN1_TYPE * a, unsigned char * data, int max_len);

c_proto ASN1_OBJECT * OBJ_nid2obj(int n);

c_proto int OBJ_obj2nid(const ASN1_OBJECT * o);

c_proto int OBJ_obj2txt(char * buf, int buf_len, const ASN1_OBJECT * a, int no_name);

c_proto int EVP_CIPHER_get_block_size(const EVP_CIPHER * cipher);

c_proto int EVP_CIPHER_get_key_length(const EVP_CIPHER * cipher);

c_proto int EVP_CIPHER_get_iv_length(const EVP_CIPHER * cipher);

c_proto EVP_CIPHER * EVP_CIPHER_fetch(OSSL_LIB_CTX * ctx, const char * algorithm, const char * properties);

c_proto void EVP_CIPHER_free(EVP_CIPHER * cipher);

c_proto int EVP_DecryptInit(EVP_CIPHER_CTX * ctx, const EVP_CIPHER * cipher, const unsigned char * key, const unsigned char * iv);

c_proto int EVP_DecryptUpdate(EVP_CIPHER_CTX * ctx, unsigned char * out, int * outl, const unsigned char * in, int inl);

c_proto int EVP_DecryptFinal(EVP_CIPHER_CTX * ctx, unsigned char * outm, int * outl);

c_proto EVP_CIPHER_CTX * EVP_CIPHER_CTX_new(void);

c_proto void EVP_CIPHER_CTX_free(EVP_CIPHER_CTX * c);

c_proto int EVP_CIPHER_CTX_set_padding(EVP_CIPHER_CTX * c, int pad);

c_proto EVP_PKEY * d2i_AutoPrivateKey_ex(EVP_PKEY * * a, const unsigned char * * pp, long length, OSSL_LIB_CTX * libctx, const char * propq);

c_proto int EVP_PKEY_get_default_digest_name(EVP_PKEY * pkey, char * mdname, size_t mdname_sz);

c_proto EVP_PKEY_CTX * EVP_PKEY_CTX_new_from_pkey(OSSL_LIB_CTX * libctx, EVP_PKEY * pkey, const char * propquery);

c_proto void EVP_PKEY_CTX_free(EVP_PKEY_CTX * ctx);

c_proto int EVP_PKEY_decrypt_init(EVP_PKEY_CTX * ctx);

c_proto int EVP_PKEY_decrypt(EVP_PKEY_CTX * ctx, unsigned char * out, size_t * outlen, const unsigned char * in, size_t inlen);

c_fwd struct stack_st_X509;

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

c_fwd struct X509_extension_st;

c_typedef struct X509_extension_st X509_EXTENSION;

c_fwd struct stack_st_X509_EXTENSION;

c_typedef void (*sk_X509_EXTENSION_freefunc)(X509_EXTENSION *);

c_typedef X509_EXTENSION * (*sk_X509_EXTENSION_copyfunc)(const X509_EXTENSION *);

c_fn static inline void sk_X509_EXTENSION_freefunc_thunk(OPENSSL_sk_freefunc freefunc_arg, void * ptr) {
  sk_X509_EXTENSION_freefunc freefunc = (sk_X509_EXTENSION_freefunc)freefunc_arg;
  freefunc((X509_EXTENSION *)ptr);
}

c_fn static inline void * sk_X509_EXTENSION_copyfunc_thunk(OPENSSL_sk_copyfunc copyfunc_arg, const void * ptr) {
  sk_X509_EXTENSION_copyfunc copyfunc = (sk_X509_EXTENSION_copyfunc)copyfunc_arg;
  return (void *)copyfunc((const X509_EXTENSION *)ptr);
}

c_fn static inline int sk_X509_EXTENSION_cmpfunc_thunk(int (*cmp)(const void *, const void *), const void * a, const void * b) {
  int (*realcmp)(const X509_EXTENSION *const *, const X509_EXTENSION *const *) = (int (*)(const X509_EXTENSION *const *, const X509_EXTENSION *const *))(cmp);
  const X509_EXTENSION *const * at = (const X509_EXTENSION *const *)a;
  const X509_EXTENSION *const * bt = (const X509_EXTENSION *const *)b;
  return realcmp(at, bt);
}

c_pp "__attribute__((unused))"
c_fn static inline X509_EXTENSION * ossl_check_X509_EXTENSION_type(X509_EXTENSION * ptr) {
  return ptr;
}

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

c_proto int X509_STORE_set_purpose(X509_STORE * xs, int purpose);

c_proto X509_VERIFY_PARAM * X509_STORE_get0_param(const X509_STORE * xs);

c_proto int X509_VERIFY_PARAM_get_purpose(const X509_VERIFY_PARAM * param);

c_proto X509 * d2i_X509_bio(BIO * bp, X509 * * x509);

c_proto EVP_PKEY * d2i_PrivateKey_ex_bio(BIO * bp, EVP_PKEY * * a, OSSL_LIB_CTX * libctx, const char * propq);

c_proto extern X509_PUBKEY * X509_PUBKEY_dup(const X509_PUBKEY * a);

c_proto int X509_PUBKEY_set(X509_PUBKEY * * x, EVP_PKEY * pkey);

c_proto EVP_PKEY * X509_PUBKEY_get0(const X509_PUBKEY * key);

c_proto extern void X509_EXTENSION_free(X509_EXTENSION * a);

c_proto int X509_NAME_set(X509_NAME * * xn, const X509_NAME * name);

c_proto extern void X509_free(X509 * a);

c_proto extern X509 * d2i_X509(X509 * * a, const unsigned char * * in, long len);

c_proto X509 * X509_new_ex(OSSL_LIB_CTX * libctx, const char * propq);

c_proto void * X509_get_ext_d2i(const X509 * x, int nid, int * crit, int * idx);

c_proto int X509_PUBKEY_get0_param(ASN1_OBJECT * * ppkalg, const unsigned char * * pk, int * ppklen, X509_ALGOR * * pa, const X509_PUBKEY * pub);

c_proto int X509_PUBKEY_eq(const X509_PUBKEY * a, const X509_PUBKEY * b);

c_struct otherName_st {
  ASN1_OBJECT * type_id;
  ASN1_TYPE * value;
};

c_typedef struct otherName_st OTHERNAME;

c_struct EDIPartyName_st {
  ASN1_STRING * nameAssigner;
  ASN1_STRING * partyName;
};

c_typedef struct EDIPartyName_st EDIPARTYNAME;

c_struct GENERAL_NAME_st {
  int type;
  union {
    char * ptr;
    OTHERNAME * otherName;
    ASN1_IA5STRING * rfc822Name;
    ASN1_IA5STRING * dNSName;
    ASN1_STRING * x400Address;
    X509_NAME * directoryName;
    EDIPARTYNAME * ediPartyName;
    ASN1_IA5STRING * uniformResourceIdentifier;
    ASN1_OCTET_STRING * iPAddress;
    ASN1_OBJECT * registeredID;
    ASN1_OCTET_STRING * ip;
    X509_NAME * dirn;
    ASN1_IA5STRING * ia5;
    ASN1_OBJECT * rid;
    ASN1_TYPE * other;
  } d;
};

c_typedef struct GENERAL_NAME_st GENERAL_NAME;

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

c_struct x509_purpose_st {
  int purpose;
  int trust;
  int flags;
  int (*check_purpose)(const struct x509_purpose_st *, const X509 *, int);
  char * name;
  char * sname;
  void * usr_data;
};

c_typedef struct x509_purpose_st X509_PURPOSE;

c_proto extern void GENERAL_NAME_free(GENERAL_NAME * a);

c_proto int X509_PURPOSE_get_unused_id(OSSL_LIB_CTX * libctx);

c_proto int X509_PURPOSE_get_by_sname(const char * sname);

c_proto int X509_PURPOSE_add(int id, int trust, int flags, int (*ck)(const X509_PURPOSE *, const X509 *, int), const char * name, const char * sname, void * arg);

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

c_fwd struct CMS_EnvelopedData_st;

c_typedef struct CMS_EnvelopedData_st CMS_EnvelopedData;

c_fwd struct CMS_SignedData_st;

c_typedef struct CMS_SignedData_st CMS_SignedData;

c_proto extern void CMS_SignedData_free(CMS_SignedData * a);

c_proto BIO * CMS_EnvelopedData_decrypt(CMS_EnvelopedData * env, BIO * detached_data, EVP_PKEY * pkey, X509 * cert, ASN1_OCTET_STRING * secret, unsigned int flags, OSSL_LIB_CTX * libctx, const char * propq);

c_proto BIO * CMS_SignedData_verify(CMS_SignedData * sd, BIO * detached_data, const struct stack_st_X509 * scerts, X509_STORE * store, const struct stack_st_X509 * extra, const struct stack_st_X509_CRL * crls, unsigned int flags, OSSL_LIB_CTX * libctx, const char * propq);

c_fwd struct ossl_crmf_encryptedvalue_st;

c_typedef struct ossl_crmf_encryptedvalue_st OSSL_CRMF_ENCRYPTEDVALUE;

c_fwd struct ossl_crmf_encryptedkey_st;

c_typedef struct ossl_crmf_encryptedkey_st OSSL_CRMF_ENCRYPTEDKEY;

c_proto extern OSSL_CRMF_ENCRYPTEDKEY * OSSL_CRMF_ENCRYPTEDKEY_new(void);

c_fwd struct ossl_crmf_msg_st;

c_typedef struct ossl_crmf_msg_st OSSL_CRMF_MSG;

c_fwd struct stack_st_OSSL_CRMF_MSG;

c_pp "__attribute__((unused))"
c_fn static inline const OPENSSL_STACK * ossl_check_const_OSSL_CRMF_MSG_sk_type(const struct stack_st_OSSL_CRMF_MSG * sk) {
  return (const OPENSSL_STACK *)sk;
}

c_fwd struct ossl_crmf_attributetypeandvalue_st;

c_typedef struct ossl_crmf_attributetypeandvalue_st OSSL_CRMF_ATTRIBUTETYPEANDVALUE;

c_proto void OSSL_CRMF_ATTRIBUTETYPEANDVALUE_free(OSSL_CRMF_ATTRIBUTETYPEANDVALUE * v);

c_fwd struct stack_st_OSSL_CRMF_ATTRIBUTETYPEANDVALUE;

c_typedef void (*sk_OSSL_CRMF_ATTRIBUTETYPEANDVALUE_freefunc)(OSSL_CRMF_ATTRIBUTETYPEANDVALUE *);

c_typedef OSSL_CRMF_ATTRIBUTETYPEANDVALUE * (*sk_OSSL_CRMF_ATTRIBUTETYPEANDVALUE_copyfunc)(const OSSL_CRMF_ATTRIBUTETYPEANDVALUE *);

c_fn static inline void sk_OSSL_CRMF_ATTRIBUTETYPEANDVALUE_freefunc_thunk(OPENSSL_sk_freefunc freefunc_arg, void * ptr) {
  sk_OSSL_CRMF_ATTRIBUTETYPEANDVALUE_freefunc freefunc = (sk_OSSL_CRMF_ATTRIBUTETYPEANDVALUE_freefunc)freefunc_arg;
  freefunc((OSSL_CRMF_ATTRIBUTETYPEANDVALUE *)ptr);
}

c_fn static inline void * sk_OSSL_CRMF_ATTRIBUTETYPEANDVALUE_copyfunc_thunk(OPENSSL_sk_copyfunc copyfunc_arg, const void * ptr) {
  sk_OSSL_CRMF_ATTRIBUTETYPEANDVALUE_copyfunc copyfunc = (sk_OSSL_CRMF_ATTRIBUTETYPEANDVALUE_copyfunc)copyfunc_arg;
  return (void *)copyfunc((const OSSL_CRMF_ATTRIBUTETYPEANDVALUE *)ptr);
}

c_fn static inline int sk_OSSL_CRMF_ATTRIBUTETYPEANDVALUE_cmpfunc_thunk(int (*cmp)(const void *, const void *), const void * a, const void * b) {
  int (*realcmp)(const OSSL_CRMF_ATTRIBUTETYPEANDVALUE *const *, const OSSL_CRMF_ATTRIBUTETYPEANDVALUE *const *) = (int (*)(const OSSL_CRMF_ATTRIBUTETYPEANDVALUE *const *, const OSSL_CRMF_ATTRIBUTETYPEANDVALUE *const *))(cmp);
  const OSSL_CRMF_ATTRIBUTETYPEANDVALUE *const * at = (const OSSL_CRMF_ATTRIBUTETYPEANDVALUE *const *)a;
  const OSSL_CRMF_ATTRIBUTETYPEANDVALUE *const * bt = (const OSSL_CRMF_ATTRIBUTETYPEANDVALUE *const *)b;
  return realcmp(at, bt);
}

c_pp "__attribute__((unused))"
c_fn static inline OSSL_CRMF_ATTRIBUTETYPEANDVALUE * ossl_check_OSSL_CRMF_ATTRIBUTETYPEANDVALUE_type(OSSL_CRMF_ATTRIBUTETYPEANDVALUE * ptr) {
  return ptr;
}

c_pp "__attribute__((unused))"
c_fn static inline const OPENSSL_STACK * ossl_check_const_OSSL_CRMF_ATTRIBUTETYPEANDVALUE_sk_type(const struct stack_st_OSSL_CRMF_ATTRIBUTETYPEANDVALUE * sk) {
  return (const OPENSSL_STACK *)sk;
}

c_pp "__attribute__((unused))"
c_fn static inline OPENSSL_STACK * ossl_check_OSSL_CRMF_ATTRIBUTETYPEANDVALUE_sk_type(struct stack_st_OSSL_CRMF_ATTRIBUTETYPEANDVALUE * sk) {
  return (OPENSSL_STACK *)sk;
}

c_fwd struct ossl_crmf_poposigningkey_st;

c_typedef struct ossl_crmf_poposigningkey_st OSSL_CRMF_POPOSIGNINGKEY;

c_fwd struct ossl_crmf_certrequest_st;

c_typedef struct ossl_crmf_certrequest_st OSSL_CRMF_CERTREQUEST;

c_fwd struct ossl_crmf_certid_st;

c_typedef struct ossl_crmf_certid_st OSSL_CRMF_CERTID;

c_proto extern OSSL_CRMF_CERTID * OSSL_CRMF_CERTID_new(void);

c_proto extern void OSSL_CRMF_CERTID_free(OSSL_CRMF_CERTID * a);

c_proto extern OSSL_CRMF_CERTID * OSSL_CRMF_CERTID_dup(const OSSL_CRMF_CERTID * a);

c_fwd struct ossl_crmf_pkipublicationinfo_st;

c_typedef struct ossl_crmf_pkipublicationinfo_st OSSL_CRMF_PKIPUBLICATIONINFO;

c_fwd struct ossl_crmf_singlepubinfo_st;

c_typedef struct ossl_crmf_singlepubinfo_st OSSL_CRMF_SINGLEPUBINFO;

c_fwd struct ossl_crmf_certtemplate_st;

c_typedef struct ossl_crmf_certtemplate_st OSSL_CRMF_CERTTEMPLATE;

c_typedef struct stack_st_OSSL_CRMF_MSG OSSL_CRMF_MSGS;

c_fwd struct ossl_crmf_optionalvalidity_st;

c_typedef struct ossl_crmf_optionalvalidity_st OSSL_CRMF_OPTIONALVALIDITY;

c_proto OSSL_CRMF_CERTTEMPLATE * OSSL_CRMF_MSG_get0_tmpl(const OSSL_CRMF_MSG * crm);

c_proto X509_PUBKEY * OSSL_CRMF_CERTTEMPLATE_get0_publicKey(const OSSL_CRMF_CERTTEMPLATE * tmpl);

c_proto X509 * OSSL_CRMF_ENCRYPTEDVALUE_get1_encCert(const OSSL_CRMF_ENCRYPTEDVALUE * ecert, OSSL_LIB_CTX * libctx, const char * propq, EVP_PKEY * pkey);

c_proto unsigned char * OSSL_CRMF_ENCRYPTEDVALUE_decrypt(const OSSL_CRMF_ENCRYPTEDVALUE * enc, OSSL_LIB_CTX * libctx, const char * propq, EVP_PKEY * pkey, int * outlen);

c_struct ossl_crmf_attributetypeandvalue_st {
  ASN1_OBJECT * type;
  union {
    ASN1_UTF8STRING * regToken;
    ASN1_UTF8STRING * authenticator;
    OSSL_CRMF_PKIPUBLICATIONINFO * pkiPublicationInfo;
    OSSL_CRMF_CERTID * oldCertID;
    X509_PUBKEY * protocolEncrKey;
    X509_ALGOR * algId;
    ASN1_INTEGER * rsaKeyLen;
    ASN1_UTF8STRING * utf8Pairs;
    OSSL_CRMF_CERTREQUEST * certReq;
    ASN1_TYPE * other;
  } value;
};

c_proto extern OSSL_CRMF_ATTRIBUTETYPEANDVALUE * OSSL_CRMF_ATTRIBUTETYPEANDVALUE_new(void);

c_struct ossl_crmf_encryptedvalue_st {
  X509_ALGOR * intendedAlg;
  X509_ALGOR * symmAlg;
  ASN1_BIT_STRING * encSymmKey;
  X509_ALGOR * keyAlg;
  ASN1_OCTET_STRING * valueHint;
  ASN1_BIT_STRING * encValue;
};

c_struct ossl_crmf_encryptedkey_st {
  int type;
  union {
    OSSL_CRMF_ENCRYPTEDVALUE * encryptedValue;
    CMS_EnvelopedData * envelopedData;
  } value;
};

c_struct ossl_crmf_certid_st {
  GENERAL_NAME * issuer;
  ASN1_INTEGER * serialNumber;
};

c_struct ossl_crmf_singlepubinfo_st {
  ASN1_INTEGER * pubMethod;
  GENERAL_NAME * pubLocation;
};

c_fwd struct stack_st_OSSL_CRMF_SINGLEPUBINFO;

c_typedef void (*sk_OSSL_CRMF_SINGLEPUBINFO_freefunc)(OSSL_CRMF_SINGLEPUBINFO *);

c_typedef OSSL_CRMF_SINGLEPUBINFO * (*sk_OSSL_CRMF_SINGLEPUBINFO_copyfunc)(const OSSL_CRMF_SINGLEPUBINFO *);

c_fn static inline void sk_OSSL_CRMF_SINGLEPUBINFO_freefunc_thunk(OPENSSL_sk_freefunc freefunc_arg, void * ptr) {
  sk_OSSL_CRMF_SINGLEPUBINFO_freefunc freefunc = (sk_OSSL_CRMF_SINGLEPUBINFO_freefunc)freefunc_arg;
  freefunc((OSSL_CRMF_SINGLEPUBINFO *)ptr);
}

c_fn static inline void * sk_OSSL_CRMF_SINGLEPUBINFO_copyfunc_thunk(OPENSSL_sk_copyfunc copyfunc_arg, const void * ptr) {
  sk_OSSL_CRMF_SINGLEPUBINFO_copyfunc copyfunc = (sk_OSSL_CRMF_SINGLEPUBINFO_copyfunc)copyfunc_arg;
  return (void *)copyfunc((const OSSL_CRMF_SINGLEPUBINFO *)ptr);
}

c_fn static inline int sk_OSSL_CRMF_SINGLEPUBINFO_cmpfunc_thunk(int (*cmp)(const void *, const void *), const void * a, const void * b) {
  int (*realcmp)(const OSSL_CRMF_SINGLEPUBINFO *const *, const OSSL_CRMF_SINGLEPUBINFO *const *) = (int (*)(const OSSL_CRMF_SINGLEPUBINFO *const *, const OSSL_CRMF_SINGLEPUBINFO *const *))(cmp);
  const OSSL_CRMF_SINGLEPUBINFO *const * at = (const OSSL_CRMF_SINGLEPUBINFO *const *)a;
  const OSSL_CRMF_SINGLEPUBINFO *const * bt = (const OSSL_CRMF_SINGLEPUBINFO *const *)b;
  return realcmp(at, bt);
}

c_pp "__attribute__((unused))"
c_fn static inline struct stack_st_OSSL_CRMF_SINGLEPUBINFO * sk_OSSL_CRMF_SINGLEPUBINFO_new_null(void) {
  OPENSSL_STACK * ret = OPENSSL_sk_new_null();
  OPENSSL_sk_freefunc_thunk f_thunk;
  f_thunk = (OPENSSL_sk_freefunc_thunk)sk_OSSL_CRMF_SINGLEPUBINFO_freefunc_thunk;
  OPENSSL_sk_set_cmp_thunks(ret, sk_OSSL_CRMF_SINGLEPUBINFO_cmpfunc_thunk);
  OPENSSL_sk_set_copy_thunks(ret, sk_OSSL_CRMF_SINGLEPUBINFO_copyfunc_thunk);
  return (struct stack_st_OSSL_CRMF_SINGLEPUBINFO *)OPENSSL_sk_set_thunks(ret, f_thunk);
}

c_pp "__attribute__((unused))"
c_fn static inline int sk_OSSL_CRMF_SINGLEPUBINFO_push(struct stack_st_OSSL_CRMF_SINGLEPUBINFO * sk, OSSL_CRMF_SINGLEPUBINFO * ptr) {
  return OPENSSL_sk_push((OPENSSL_STACK *)sk, (const void *)ptr);
}

c_typedef struct stack_st_OSSL_CRMF_SINGLEPUBINFO OSSL_CRMF_PUBINFOS;

c_struct ossl_crmf_pkipublicationinfo_st {
  ASN1_INTEGER * action;
  OSSL_CRMF_PUBINFOS * pubInfos;
};

c_proto extern OSSL_CRMF_PKIPUBLICATIONINFO * OSSL_CRMF_PKIPUBLICATIONINFO_dup(const OSSL_CRMF_PKIPUBLICATIONINFO * a);

c_struct ossl_crmf_pkmacvalue_st {
  X509_ALGOR * algId;
  ASN1_BIT_STRING * value;
};

c_typedef struct ossl_crmf_pkmacvalue_st OSSL_CRMF_PKMACVALUE;

c_struct ossl_crmf_popoprivkey_st {
  int type;
  union {
    ASN1_BIT_STRING * thisMessage;
    ASN1_INTEGER * subsequentMessage;
    ASN1_BIT_STRING * dhMAC;
    OSSL_CRMF_PKMACVALUE * agreeMAC;
    ASN1_NULL * encryptedKey;
  } value;
};

c_typedef struct ossl_crmf_popoprivkey_st OSSL_CRMF_POPOPRIVKEY;

c_proto extern OSSL_CRMF_POPOPRIVKEY * OSSL_CRMF_POPOPRIVKEY_new(void);

c_struct ossl_crmf_poposigningkeyinput_authinfo_st {
  int type;
  union {
    GENERAL_NAME * sender;
    OSSL_CRMF_PKMACVALUE * publicKeyMAC;
  } value;
};

c_typedef struct ossl_crmf_poposigningkeyinput_authinfo_st OSSL_CRMF_POPOSIGNINGKEYINPUT_AUTHINFO;

c_struct ossl_crmf_poposigningkeyinput_st {
  OSSL_CRMF_POPOSIGNINGKEYINPUT_AUTHINFO * authInfo;
  X509_PUBKEY * publicKey;
};

c_typedef struct ossl_crmf_poposigningkeyinput_st OSSL_CRMF_POPOSIGNINGKEYINPUT;

c_proto extern const ASN1_ITEM * OSSL_CRMF_POPOSIGNINGKEYINPUT_it(void);

c_struct ossl_crmf_poposigningkey_st {
  OSSL_CRMF_POPOSIGNINGKEYINPUT * poposkInput;
  X509_ALGOR * algorithmIdentifier;
  ASN1_BIT_STRING * signature;
};

c_proto extern OSSL_CRMF_POPOSIGNINGKEY * OSSL_CRMF_POPOSIGNINGKEY_new(void);

c_proto extern void OSSL_CRMF_POPOSIGNINGKEY_free(OSSL_CRMF_POPOSIGNINGKEY * a);

c_struct ossl_crmf_popo_st {
  int type;
  union {
    ASN1_NULL * raVerified;
    OSSL_CRMF_POPOSIGNINGKEY * signature;
    OSSL_CRMF_POPOPRIVKEY * keyEncipherment;
    OSSL_CRMF_POPOPRIVKEY * keyAgreement;
  } value;
};

c_typedef struct ossl_crmf_popo_st OSSL_CRMF_POPO;

c_proto extern OSSL_CRMF_POPO * OSSL_CRMF_POPO_new(void);

c_proto extern void OSSL_CRMF_POPO_free(OSSL_CRMF_POPO * a);

c_struct ossl_crmf_optionalvalidity_st {
  ASN1_TIME * notBefore;
  ASN1_TIME * notAfter;
};

c_proto extern OSSL_CRMF_OPTIONALVALIDITY * OSSL_CRMF_OPTIONALVALIDITY_new(void);

c_proto extern void OSSL_CRMF_OPTIONALVALIDITY_free(OSSL_CRMF_OPTIONALVALIDITY * a);

c_struct ossl_crmf_certtemplate_st {
  ASN1_INTEGER * version;
  ASN1_INTEGER * serialNumber;
  X509_ALGOR * signingAlg;
  const X509_NAME * issuer;
  OSSL_CRMF_OPTIONALVALIDITY * validity;
  const X509_NAME * subject;
  X509_PUBKEY * publicKey;
  ASN1_BIT_STRING * issuerUID;
  ASN1_BIT_STRING * subjectUID;
  struct stack_st_X509_EXTENSION * extensions;
};

c_struct ossl_crmf_certrequest_st {
  ASN1_INTEGER * certReqId;
  OSSL_CRMF_CERTTEMPLATE * certTemplate;
  struct stack_st_OSSL_CRMF_ATTRIBUTETYPEANDVALUE * controls;
};

c_proto extern const ASN1_ITEM * OSSL_CRMF_CERTREQUEST_it(void);

c_proto extern OSSL_CRMF_CERTREQUEST * OSSL_CRMF_CERTREQUEST_dup(const OSSL_CRMF_CERTREQUEST * a);

c_struct ossl_crmf_msg_st {
  OSSL_CRMF_CERTREQUEST * certReq;
  OSSL_CRMF_POPO * popo;
  struct stack_st_OSSL_CRMF_ATTRIBUTETYPEANDVALUE * regInfo;
};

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

c_proto static inline unsigned int constant_time_msb(unsigned int a);

c_proto static inline unsigned int constant_time_is_zero(unsigned int a);

c_fn static inline unsigned int constant_time_msb(unsigned int a) {
  return 0 - (a >> ((sizeof((a))) * 8 - 1));
}

c_fn static inline size_t constant_time_msb_s(size_t a) {
  return 0 - (a >> ((sizeof((a))) * 8 - 1));
}

c_fn static inline unsigned int constant_time_is_zero(unsigned int a) {
  return constant_time_msb(~a & (a - 1));
}

c_fn static inline size_t constant_time_is_zero_s(size_t a) {
  return constant_time_msb_s(~a & (a - 1));
}

c_fn static inline size_t constant_time_eq_s(size_t a, size_t b) {
  return constant_time_is_zero_s(a ^ b);
}

c_proto void ERR_new(void);

c_proto void ERR_set_debug(const char * file, int line, const char * func);

c_proto void ERR_set_error(int lib, int reason, const char * fmt, ...);

c_proto void ERR_clear_error(void);

c_typedef struct {
  _Atomic(int) val;
} CRYPTO_REF_COUNT;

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

c_proto int ossl_x509_check_private_key(const EVP_PKEY * k, const EVP_PKEY * pkey);

c_fn static int OSSL_CRMF_MSG_push0_regCtrl(OSSL_CRMF_MSG * crm, OSSL_CRMF_ATTRIBUTETYPEANDVALUE * ctrl) {
  int new = 0;
  if (crm == ((void *)0) || crm->certReq == ((void *)0) || ctrl == ((void *)0)) {
    (ERR_new(), ERR_set_debug("crypto/crmf/crmf_lib.c", 89, __func__), ERR_set_error)((56), (109), ((void *)0));
    return 0;
  }
  if (crm->certReq->controls == ((void *)0)) {
    crm->certReq->controls = ((struct stack_st_OSSL_CRMF_ATTRIBUTETYPEANDVALUE *)OPENSSL_sk_set_thunks(OPENSSL_sk_set_copy_thunks(OPENSSL_sk_set_cmp_thunks(OPENSSL_sk_new_null(), sk_OSSL_CRMF_ATTRIBUTETYPEANDVALUE_cmpfunc_thunk), sk_OSSL_CRMF_ATTRIBUTETYPEANDVALUE_copyfunc_thunk), sk_OSSL_CRMF_ATTRIBUTETYPEANDVALUE_freefunc_thunk));
    if (crm->certReq->controls == ((void *)0))
      goto err;
    new = 1;
  }
  if (!OPENSSL_sk_push(ossl_check_OSSL_CRMF_ATTRIBUTETYPEANDVALUE_sk_type(crm->certReq->controls), ossl_check_OSSL_CRMF_ATTRIBUTETYPEANDVALUE_type(ctrl)))
    goto err;
  return 1;
  err:
  if (new != 0) {
    OPENSSL_sk_free(ossl_check_OSSL_CRMF_ATTRIBUTETYPEANDVALUE_sk_type(crm->certReq->controls));
    crm->certReq->controls = ((void *)0);
  }
  return 0;
}

c_fn ASN1_UTF8STRING * OSSL_CRMF_MSG_get0_regCtrl_regToken(const OSSL_CRMF_MSG * msg) {
  int i;
  struct stack_st_OSSL_CRMF_ATTRIBUTETYPEANDVALUE * controls;
  OSSL_CRMF_ATTRIBUTETYPEANDVALUE * atav = ((void *)0);
  if (msg == ((void *)0) || msg->certReq == ((void *)0))
    return ((void *)0);
  controls = msg->certReq->controls;
  for (i = 0; i < OPENSSL_sk_num(ossl_check_const_OSSL_CRMF_ATTRIBUTETYPEANDVALUE_sk_type(controls)); i++) {
    atav = ((OSSL_CRMF_ATTRIBUTETYPEANDVALUE *)OPENSSL_sk_value(ossl_check_const_OSSL_CRMF_ATTRIBUTETYPEANDVALUE_sk_type(controls), (i)));
    if (OBJ_obj2nid(atav->type) == 315)
      return atav->value.regToken;
  }
  return ((void *)0);
}

c_fn int OSSL_CRMF_MSG_set1_regCtrl_regToken(OSSL_CRMF_MSG * msg, const ASN1_STRING * in) {
  OSSL_CRMF_ATTRIBUTETYPEANDVALUE * atav = ((void *)0);
  if (msg == ((void *)0) || in == ((void *)0))
    goto err;
  if ((atav = OSSL_CRMF_ATTRIBUTETYPEANDVALUE_new()) == ((void *)0))
    goto err;
  if ((atav->type = OBJ_nid2obj(315)) == ((void *)0))
    goto err;
  if ((atav->value.regToken = ASN1_STRING_dup(in)) == ((void *)0))
    goto err;
  if (!OSSL_CRMF_MSG_push0_regCtrl(msg, atav))
    goto err;
  return 1;
  err:
  OSSL_CRMF_ATTRIBUTETYPEANDVALUE_free(atav);
  return 0;
}

c_fn ASN1_UTF8STRING * OSSL_CRMF_MSG_get0_regCtrl_authenticator(const OSSL_CRMF_MSG * msg) {
  int i;
  struct stack_st_OSSL_CRMF_ATTRIBUTETYPEANDVALUE * controls;
  OSSL_CRMF_ATTRIBUTETYPEANDVALUE * atav = ((void *)0);
  if (msg == ((void *)0) || msg->certReq == ((void *)0))
    return ((void *)0);
  controls = msg->certReq->controls;
  for (i = 0; i < OPENSSL_sk_num(ossl_check_const_OSSL_CRMF_ATTRIBUTETYPEANDVALUE_sk_type(controls)); i++) {
    atav = ((OSSL_CRMF_ATTRIBUTETYPEANDVALUE *)OPENSSL_sk_value(ossl_check_const_OSSL_CRMF_ATTRIBUTETYPEANDVALUE_sk_type(controls), (i)));
    if (OBJ_obj2nid(atav->type) == 316)
      return atav->value.authenticator;
  }
  return ((void *)0);
}

c_fn int OSSL_CRMF_MSG_set1_regCtrl_authenticator(OSSL_CRMF_MSG * msg, const ASN1_UTF8STRING * in) {
  OSSL_CRMF_ATTRIBUTETYPEANDVALUE * atav = ((void *)0);
  if (msg == ((void *)0) || in == ((void *)0))
    goto err;
  if ((atav = OSSL_CRMF_ATTRIBUTETYPEANDVALUE_new()) == ((void *)0))
    goto err;
  if ((atav->type = OBJ_nid2obj(316)) == ((void *)0))
    goto err;
  if ((atav->value.authenticator = ASN1_STRING_dup(in)) == ((void *)0))
    goto err;
  if (!OSSL_CRMF_MSG_push0_regCtrl(msg, atav))
    goto err;
  return 1;
  err:
  OSSL_CRMF_ATTRIBUTETYPEANDVALUE_free(atav);
  return 0;
}

c_fn int OSSL_CRMF_MSG_set0_SinglePubInfo(OSSL_CRMF_SINGLEPUBINFO * spi, int method, GENERAL_NAME * nm) {
  if (spi == ((void *)0) || method < 0 || method > 3) {
    (ERR_new(), ERR_set_debug("crypto/crmf/crmf_lib.c", 124, __func__), ERR_set_error)((56), ((262 | (2 << 18L))), ((void *)0));
    return 0;
  }
  if (!ASN1_INTEGER_set(spi->pubMethod, method))
    return 0;
  if (spi->pubLocation != nm) {
    GENERAL_NAME_free(spi->pubLocation);
    spi->pubLocation = nm;
  }
  return 1;
}

c_fn int OSSL_CRMF_MSG_PKIPublicationInfo_push0_SinglePubInfo(OSSL_CRMF_PKIPUBLICATIONINFO * pi, OSSL_CRMF_SINGLEPUBINFO * spi) {
  if (pi == ((void *)0) || spi == ((void *)0)) {
    (ERR_new(), ERR_set_debug("crypto/crmf/crmf_lib.c", 141, __func__), ERR_set_error)((56), (109), ((void *)0));
    return 0;
  }
  if (pi->pubInfos == ((void *)0))
    pi->pubInfos = sk_OSSL_CRMF_SINGLEPUBINFO_new_null();
  if (pi->pubInfos == ((void *)0))
    return 0;
  return sk_OSSL_CRMF_SINGLEPUBINFO_push(pi->pubInfos, spi);
}

c_fn int OSSL_CRMF_MSG_set_PKIPublicationInfo_action(OSSL_CRMF_PKIPUBLICATIONINFO * pi, int action) {
  if (pi == ((void *)0) || action < 0 || action > 1) {
    (ERR_new(), ERR_set_debug("crypto/crmf/crmf_lib.c", 158, __func__), ERR_set_error)((56), ((262 | (2 << 18L))), ((void *)0));
    return 0;
  }
  return ASN1_INTEGER_set(pi->action, action);
}

c_fn OSSL_CRMF_PKIPUBLICATIONINFO * OSSL_CRMF_MSG_get0_regCtrl_pkiPublicationInfo(const OSSL_CRMF_MSG * msg) {
  int i;
  struct stack_st_OSSL_CRMF_ATTRIBUTETYPEANDVALUE * controls;
  OSSL_CRMF_ATTRIBUTETYPEANDVALUE * atav = ((void *)0);
  if (msg == ((void *)0) || msg->certReq == ((void *)0))
    return ((void *)0);
  controls = msg->certReq->controls;
  for (i = 0; i < OPENSSL_sk_num(ossl_check_const_OSSL_CRMF_ATTRIBUTETYPEANDVALUE_sk_type(controls)); i++) {
    atav = ((OSSL_CRMF_ATTRIBUTETYPEANDVALUE *)OPENSSL_sk_value(ossl_check_const_OSSL_CRMF_ATTRIBUTETYPEANDVALUE_sk_type(controls), (i)));
    if (OBJ_obj2nid(atav->type) == 317)
      return atav->value.pkiPublicationInfo;
  }
  return ((void *)0);
}

c_fn int OSSL_CRMF_MSG_set1_regCtrl_pkiPublicationInfo(OSSL_CRMF_MSG * msg, const OSSL_CRMF_PKIPUBLICATIONINFO * in) {
  OSSL_CRMF_ATTRIBUTETYPEANDVALUE * atav = ((void *)0);
  if (msg == ((void *)0) || in == ((void *)0))
    goto err;
  if ((atav = OSSL_CRMF_ATTRIBUTETYPEANDVALUE_new()) == ((void *)0))
    goto err;
  if ((atav->type = OBJ_nid2obj(317)) == ((void *)0))
    goto err;
  if ((atav->value.pkiPublicationInfo = OSSL_CRMF_PKIPUBLICATIONINFO_dup(in)) == ((void *)0))
    goto err;
  if (!OSSL_CRMF_MSG_push0_regCtrl(msg, atav))
    goto err;
  return 1;
  err:
  OSSL_CRMF_ATTRIBUTETYPEANDVALUE_free(atav);
  return 0;
}

c_fn OSSL_CRMF_CERTID * OSSL_CRMF_MSG_get0_regCtrl_oldCertID(const OSSL_CRMF_MSG * msg) {
  int i;
  struct stack_st_OSSL_CRMF_ATTRIBUTETYPEANDVALUE * controls;
  OSSL_CRMF_ATTRIBUTETYPEANDVALUE * atav = ((void *)0);
  if (msg == ((void *)0) || msg->certReq == ((void *)0))
    return ((void *)0);
  controls = msg->certReq->controls;
  for (i = 0; i < OPENSSL_sk_num(ossl_check_const_OSSL_CRMF_ATTRIBUTETYPEANDVALUE_sk_type(controls)); i++) {
    atav = ((OSSL_CRMF_ATTRIBUTETYPEANDVALUE *)OPENSSL_sk_value(ossl_check_const_OSSL_CRMF_ATTRIBUTETYPEANDVALUE_sk_type(controls), (i)));
    if (OBJ_obj2nid(atav->type) == 319)
      return atav->value.oldCertID;
  }
  return ((void *)0);
}

c_fn int OSSL_CRMF_MSG_set1_regCtrl_oldCertID(OSSL_CRMF_MSG * msg, const OSSL_CRMF_CERTID * in) {
  OSSL_CRMF_ATTRIBUTETYPEANDVALUE * atav = ((void *)0);
  if (msg == ((void *)0) || in == ((void *)0))
    goto err;
  if ((atav = OSSL_CRMF_ATTRIBUTETYPEANDVALUE_new()) == ((void *)0))
    goto err;
  if ((atav->type = OBJ_nid2obj(319)) == ((void *)0))
    goto err;
  if ((atav->value.oldCertID = OSSL_CRMF_CERTID_dup(in)) == ((void *)0))
    goto err;
  if (!OSSL_CRMF_MSG_push0_regCtrl(msg, atav))
    goto err;
  return 1;
  err:
  OSSL_CRMF_ATTRIBUTETYPEANDVALUE_free(atav);
  return 0;
}

c_fn OSSL_CRMF_CERTID * OSSL_CRMF_CERTID_gen(const X509_NAME * issuer, const ASN1_INTEGER * serial) {
  OSSL_CRMF_CERTID * cid = ((void *)0);
  if (issuer == ((void *)0) || serial == ((void *)0)) {
    (ERR_new(), ERR_set_debug("crypto/crmf/crmf_lib.c", 178, __func__), ERR_set_error)((56), (109), ((void *)0));
    return ((void *)0);
  }
  if ((cid = OSSL_CRMF_CERTID_new()) == ((void *)0))
    goto err;
  if (!X509_NAME_set(&cid->issuer->d.directoryName, issuer))
    goto err;
  cid->issuer->type = 4;
  ASN1_INTEGER_free(cid->serialNumber);
  if ((cid->serialNumber = ASN1_INTEGER_dup(serial)) == ((void *)0))
    goto err;
  return cid;
  err:
  OSSL_CRMF_CERTID_free(cid);
  return ((void *)0);
}

c_fn X509_PUBKEY * OSSL_CRMF_MSG_get0_regCtrl_protocolEncrKey(const OSSL_CRMF_MSG * msg) {
  int i;
  struct stack_st_OSSL_CRMF_ATTRIBUTETYPEANDVALUE * controls;
  OSSL_CRMF_ATTRIBUTETYPEANDVALUE * atav = ((void *)0);
  if (msg == ((void *)0) || msg->certReq == ((void *)0))
    return ((void *)0);
  controls = msg->certReq->controls;
  for (i = 0; i < OPENSSL_sk_num(ossl_check_const_OSSL_CRMF_ATTRIBUTETYPEANDVALUE_sk_type(controls)); i++) {
    atav = ((OSSL_CRMF_ATTRIBUTETYPEANDVALUE *)OPENSSL_sk_value(ossl_check_const_OSSL_CRMF_ATTRIBUTETYPEANDVALUE_sk_type(controls), (i)));
    if (OBJ_obj2nid(atav->type) == 320)
      return atav->value.protocolEncrKey;
  }
  return ((void *)0);
}

c_fn int OSSL_CRMF_MSG_set1_regCtrl_protocolEncrKey(OSSL_CRMF_MSG * msg, const X509_PUBKEY * in) {
  OSSL_CRMF_ATTRIBUTETYPEANDVALUE * atav = ((void *)0);
  if (msg == ((void *)0) || in == ((void *)0))
    goto err;
  if ((atav = OSSL_CRMF_ATTRIBUTETYPEANDVALUE_new()) == ((void *)0))
    goto err;
  if ((atav->type = OBJ_nid2obj(320)) == ((void *)0))
    goto err;
  if ((atav->value.protocolEncrKey = X509_PUBKEY_dup(in)) == ((void *)0))
    goto err;
  if (!OSSL_CRMF_MSG_push0_regCtrl(msg, atav))
    goto err;
  return 1;
  err:
  OSSL_CRMF_ATTRIBUTETYPEANDVALUE_free(atav);
  return 0;
}

c_fn static int OSSL_CRMF_MSG_push0_regInfo(OSSL_CRMF_MSG * crm, OSSL_CRMF_ATTRIBUTETYPEANDVALUE * ri) {
  struct stack_st_OSSL_CRMF_ATTRIBUTETYPEANDVALUE * info = ((void *)0);
  if (crm == ((void *)0) || ri == ((void *)0)) {
    (ERR_new(), ERR_set_debug("crypto/crmf/crmf_lib.c", 216, __func__), ERR_set_error)((56), (109), ((void *)0));
    return 0;
  }
  if (crm->regInfo == ((void *)0))
    crm->regInfo = info = ((struct stack_st_OSSL_CRMF_ATTRIBUTETYPEANDVALUE *)OPENSSL_sk_set_thunks(OPENSSL_sk_set_copy_thunks(OPENSSL_sk_set_cmp_thunks(OPENSSL_sk_new_null(), sk_OSSL_CRMF_ATTRIBUTETYPEANDVALUE_cmpfunc_thunk), sk_OSSL_CRMF_ATTRIBUTETYPEANDVALUE_copyfunc_thunk), sk_OSSL_CRMF_ATTRIBUTETYPEANDVALUE_freefunc_thunk));
  if (crm->regInfo == ((void *)0))
    goto err;
  if (!OPENSSL_sk_push(ossl_check_OSSL_CRMF_ATTRIBUTETYPEANDVALUE_sk_type(crm->regInfo), ossl_check_OSSL_CRMF_ATTRIBUTETYPEANDVALUE_type(ri)))
    goto err;
  return 1;
  err:
  if (info != ((void *)0))
    crm->regInfo = ((void *)0);
  OPENSSL_sk_free(ossl_check_OSSL_CRMF_ATTRIBUTETYPEANDVALUE_sk_type(info));
  return 0;
}

c_fn ASN1_UTF8STRING * OSSL_CRMF_MSG_get0_regInfo_utf8Pairs(const OSSL_CRMF_MSG * msg) {
  int i;
  struct stack_st_OSSL_CRMF_ATTRIBUTETYPEANDVALUE * controls;
  OSSL_CRMF_ATTRIBUTETYPEANDVALUE * atav = ((void *)0);
  if (msg == ((void *)0) || msg->certReq == ((void *)0))
    return ((void *)0);
  controls = msg->certReq->controls;
  for (i = 0; i < OPENSSL_sk_num(ossl_check_const_OSSL_CRMF_ATTRIBUTETYPEANDVALUE_sk_type(controls)); i++) {
    atav = ((OSSL_CRMF_ATTRIBUTETYPEANDVALUE *)OPENSSL_sk_value(ossl_check_const_OSSL_CRMF_ATTRIBUTETYPEANDVALUE_sk_type(controls), (i)));
    if (OBJ_obj2nid(atav->type) == 321)
      return atav->value.utf8Pairs;
  }
  return ((void *)0);
}

c_fn int OSSL_CRMF_MSG_set1_regInfo_utf8Pairs(OSSL_CRMF_MSG * msg, const ASN1_UTF8STRING * in) {
  OSSL_CRMF_ATTRIBUTETYPEANDVALUE * atav = ((void *)0);
  if (msg == ((void *)0) || in == ((void *)0))
    goto err;
  if ((atav = OSSL_CRMF_ATTRIBUTETYPEANDVALUE_new()) == ((void *)0))
    goto err;
  if ((atav->type = OBJ_nid2obj(321)) == ((void *)0))
    goto err;
  if ((atav->value.utf8Pairs = ASN1_STRING_dup(in)) == ((void *)0))
    goto err;
  if (!OSSL_CRMF_MSG_push0_regInfo(msg, atav))
    goto err;
  return 1;
  err:
  OSSL_CRMF_ATTRIBUTETYPEANDVALUE_free(atav);
  return 0;
}

c_fn OSSL_CRMF_CERTREQUEST * OSSL_CRMF_MSG_get0_regInfo_certReq(const OSSL_CRMF_MSG * msg) {
  int i;
  struct stack_st_OSSL_CRMF_ATTRIBUTETYPEANDVALUE * controls;
  OSSL_CRMF_ATTRIBUTETYPEANDVALUE * atav = ((void *)0);
  if (msg == ((void *)0) || msg->certReq == ((void *)0))
    return ((void *)0);
  controls = msg->certReq->controls;
  for (i = 0; i < OPENSSL_sk_num(ossl_check_const_OSSL_CRMF_ATTRIBUTETYPEANDVALUE_sk_type(controls)); i++) {
    atav = ((OSSL_CRMF_ATTRIBUTETYPEANDVALUE *)OPENSSL_sk_value(ossl_check_const_OSSL_CRMF_ATTRIBUTETYPEANDVALUE_sk_type(controls), (i)));
    if (OBJ_obj2nid(atav->type) == 322)
      return atav->value.certReq;
  }
  return ((void *)0);
}

c_fn int OSSL_CRMF_MSG_set1_regInfo_certReq(OSSL_CRMF_MSG * msg, const OSSL_CRMF_CERTREQUEST * in) {
  OSSL_CRMF_ATTRIBUTETYPEANDVALUE * atav = ((void *)0);
  if (msg == ((void *)0) || in == ((void *)0))
    goto err;
  if ((atav = OSSL_CRMF_ATTRIBUTETYPEANDVALUE_new()) == ((void *)0))
    goto err;
  if ((atav->type = OBJ_nid2obj(322)) == ((void *)0))
    goto err;
  if ((atav->value.certReq = OSSL_CRMF_CERTREQUEST_dup(in)) == ((void *)0))
    goto err;
  if (!OSSL_CRMF_MSG_push0_regInfo(msg, atav))
    goto err;
  return 1;
  err:
  OSSL_CRMF_ATTRIBUTETYPEANDVALUE_free(atav);
  return 0;
}

c_fn OSSL_CRMF_CERTTEMPLATE * OSSL_CRMF_MSG_get0_tmpl(const OSSL_CRMF_MSG * crm) {
  if (crm == ((void *)0) || crm->certReq == ((void *)0)) {
    (ERR_new(), ERR_set_debug("crypto/crmf/crmf_lib.c", 245, __func__), ERR_set_error)((56), (109), ((void *)0));
    return ((void *)0);
  }
  return crm->certReq->certTemplate;
}

c_fn int OSSL_CRMF_MSG_set0_validity(OSSL_CRMF_MSG * crm, ASN1_TIME * notBefore, ASN1_TIME * notAfter) {
  OSSL_CRMF_OPTIONALVALIDITY * vld;
  OSSL_CRMF_CERTTEMPLATE * tmpl = OSSL_CRMF_MSG_get0_tmpl(crm);
  if (tmpl == ((void *)0)) {
    (ERR_new(), ERR_set_debug("crypto/crmf/crmf_lib.c", 258, __func__), ERR_set_error)((56), (109), ((void *)0));
    return 0;
  }
  if ((vld = OSSL_CRMF_OPTIONALVALIDITY_new()) == ((void *)0))
    return 0;
  vld->notBefore = notBefore;
  vld->notAfter = notAfter;
  OSSL_CRMF_OPTIONALVALIDITY_free(tmpl->validity);
  tmpl->validity = vld;
  return 1;
}

c_fn int OSSL_CRMF_MSG_set_certReqId(OSSL_CRMF_MSG * crm, int rid) {
  if (crm == ((void *)0) || crm->certReq == ((void *)0) || crm->certReq->certReqId == ((void *)0)) {
    (ERR_new(), ERR_set_debug("crypto/crmf/crmf_lib.c", 274, __func__), ERR_set_error)((56), (109), ((void *)0));
    return 0;
  }
  return ASN1_INTEGER_set(crm->certReq->certReqId, rid);
}

c_fn static int crmf_asn1_get_int(const ASN1_INTEGER * a) {
  int64_t res;
  if (!ASN1_INTEGER_get_int64(&res, a)) {
    (ERR_new(), ERR_set_debug("crypto/crmf/crmf_lib.c", 287, __func__), ERR_set_error)((56), (187), ((void *)0));
    return -1;
  }
  if (res < (-2147483647 - 1)) {
    (ERR_new(), ERR_set_debug("crypto/crmf/crmf_lib.c", 291, __func__), ERR_set_error)((56), (224), ((void *)0));
    return -1;
  }
  if (res > 2147483647) {
    (ERR_new(), ERR_set_debug("crypto/crmf/crmf_lib.c", 295, __func__), ERR_set_error)((56), (223), ((void *)0));
    return -1;
  }
  return (int)res;
}

c_fn int OSSL_CRMF_MSG_get_certReqId(const OSSL_CRMF_MSG * crm) {
  if (crm == ((void *)0) || crm->certReq == ((void *)0)) {
    (ERR_new(), ERR_set_debug("crypto/crmf/crmf_lib.c", 304, __func__), ERR_set_error)((56), (109), ((void *)0));
    return -1;
  }
  return crmf_asn1_get_int(crm->certReq->certReqId);
}

c_fn int OSSL_CRMF_MSG_set0_extensions(OSSL_CRMF_MSG * crm, X509_EXTENSIONS * exts) {
  OSSL_CRMF_CERTTEMPLATE * tmpl = OSSL_CRMF_MSG_get0_tmpl(crm);
  if (tmpl == ((void *)0)) {
    (ERR_new(), ERR_set_debug("crypto/crmf/crmf_lib.c", 316, __func__), ERR_set_error)((56), (109), ((void *)0));
    return 0;
  }
  if (tmpl->extensions == exts) {
    if (OPENSSL_sk_num(ossl_check_const_X509_EXTENSION_sk_type(exts)) == 0) {
      OPENSSL_sk_free(ossl_check_X509_EXTENSION_sk_type(exts));
      tmpl->extensions = ((void *)0);
    }
    return 1;
  }
  if (OPENSSL_sk_num(ossl_check_const_X509_EXTENSION_sk_type(exts)) == 0) {
    OPENSSL_sk_free(ossl_check_X509_EXTENSION_sk_type(exts));
    exts = ((void *)0);
  }
  OPENSSL_sk_pop_free(ossl_check_X509_EXTENSION_sk_type(tmpl->extensions), ossl_check_X509_EXTENSION_freefunc_type(X509_EXTENSION_free));
  tmpl->extensions = exts;
  return 1;
}

c_fn int OSSL_CRMF_MSG_push0_extension(OSSL_CRMF_MSG * crm, X509_EXTENSION * ext) {
  int new = 0;
  OSSL_CRMF_CERTTEMPLATE * tmpl = OSSL_CRMF_MSG_get0_tmpl(crm);
  if (tmpl == ((void *)0) || ext == ((void *)0)) {
    (ERR_new(), ERR_set_debug("crypto/crmf/crmf_lib.c", 345, __func__), ERR_set_error)((56), (109), ((void *)0));
    return 0;
  }
  if (tmpl->extensions == ((void *)0)) {
    if ((tmpl->extensions = ((struct stack_st_X509_EXTENSION *)OPENSSL_sk_set_thunks(OPENSSL_sk_set_copy_thunks(OPENSSL_sk_set_cmp_thunks(OPENSSL_sk_new_null(), sk_X509_EXTENSION_cmpfunc_thunk), sk_X509_EXTENSION_copyfunc_thunk), sk_X509_EXTENSION_freefunc_thunk))) == ((void *)0))
      goto err;
    new = 1;
  }
  if (!OPENSSL_sk_push(ossl_check_X509_EXTENSION_sk_type(tmpl->extensions), ossl_check_X509_EXTENSION_type(ext)))
    goto err;
  return 1;
  err:
  if (new != 0) {
    OPENSSL_sk_free(ossl_check_X509_EXTENSION_sk_type(tmpl->extensions));
    tmpl->extensions = ((void *)0);
  }
  return 0;
}

c_fn static int create_popo_signature(OSSL_CRMF_POPOSIGNINGKEY * ps, const OSSL_CRMF_CERTREQUEST * cr, EVP_PKEY * pkey, const EVP_MD * digest, OSSL_LIB_CTX * libctx, const char * propq) {
  char name[80] = "";
  EVP_PKEY * pub;
  if (ps == ((void *)0) || cr == ((void *)0) || pkey == ((void *)0)) {
    (ERR_new(), ERR_set_debug("crypto/crmf/crmf_lib.c", 375, __func__), ERR_set_error)((56), (109), ((void *)0));
    return 0;
  }
  pub = X509_PUBKEY_get0(cr->certTemplate->publicKey);
  if (!ossl_x509_check_private_key(pub, pkey))
    return 0;
  if (ps->poposkInput != ((void *)0)) {
    (ERR_new(), ERR_set_debug("crypto/crmf/crmf_lib.c", 384, __func__), ERR_set_error)((56), (113), ((void *)0));
    return 0;
  }
  if (EVP_PKEY_get_default_digest_name(pkey, name, (sizeof((name)))) > 0 && strcmp(name, "UNDEF") == 0)
    digest = ((void *)0);
  if (ASN1_item_sign_ex((OSSL_CRMF_CERTREQUEST_it()), ps->algorithmIdentifier, ((void *)0), ps->signature, cr, ((void *)0), pkey, digest, libctx, propq) != 0)
    return 1;
  (ERR_new(), ERR_set_debug("crypto/crmf/crmf_lib.c", 398, __func__), ERR_set_error)((56), (129), ((void *)0));
  return 0;
}

c_fn int OSSL_CRMF_MSG_create_popo(int meth, OSSL_CRMF_MSG * crm, EVP_PKEY * pkey, const EVP_MD * digest, OSSL_LIB_CTX * libctx, const char * propq) {
  OSSL_CRMF_POPO * pp = ((void *)0);
  ASN1_INTEGER * tag = ((void *)0);
  if (crm == ((void *)0) || (meth == 1 && pkey == ((void *)0))) {
    (ERR_new(), ERR_set_debug("crypto/crmf/crmf_lib.c", 410, __func__), ERR_set_error)((56), (109), ((void *)0));
    return 0;
  }
  if (meth == -1)
    goto end;
  if ((pp = OSSL_CRMF_POPO_new()) == ((void *)0))
    goto err;
  pp->type = meth;
  switch (meth) {
  case 0:
    if ((pp->value.raVerified = ASN1_NULL_new()) == ((void *)0))
      goto err;
  break;
  case 1:
    {
      OSSL_CRMF_POPOSIGNINGKEY * ps = OSSL_CRMF_POPOSIGNINGKEY_new();
      if (ps == ((void *)0))
        goto err;
      if (!create_popo_signature(ps, crm->certReq, pkey, digest, libctx, propq)) {
        OSSL_CRMF_POPOSIGNINGKEY_free(ps);
        goto err;
      }
      pp->value.signature = ps;
    }
  break;
  case 2:
    if ((pp->value.keyEncipherment = OSSL_CRMF_POPOPRIVKEY_new()) == ((void *)0))
      goto err;
  tag = ASN1_INTEGER_new();
  pp->value.keyEncipherment->type = 1;
  pp->value.keyEncipherment->value.subsequentMessage = tag;
  if (tag == ((void *)0) || !ASN1_INTEGER_set(tag, 0))
    goto err;
  break;
  default:
    (ERR_new(), ERR_set_debug("crypto/crmf/crmf_lib.c", 451, __func__), ERR_set_error)((56), (115), ((void *)0));
  goto err;
  }
  end:
  OSSL_CRMF_POPO_free(crm->popo);
  crm->popo = pp;
  return 1;
  err:
  OSSL_CRMF_POPO_free(pp);
  return 0;
}

c_fn int OSSL_CRMF_MSGS_verify_popo(const OSSL_CRMF_MSGS * reqs, int rid, int acceptRAVerified, OSSL_LIB_CTX * libctx, const char * propq) {
  OSSL_CRMF_MSG * req = ((void *)0);
  X509_PUBKEY * pubkey = ((void *)0);
  OSSL_CRMF_POPOSIGNINGKEY * sig = ((void *)0);
  const ASN1_ITEM * it;
  void * asn;
  if (reqs == ((void *)0) || (req = ((OSSL_CRMF_MSG *)OPENSSL_sk_value(ossl_check_const_OSSL_CRMF_MSG_sk_type(reqs), (rid)))) == ((void *)0)) {
    (ERR_new(), ERR_set_debug("crypto/crmf/crmf_lib.c", 477, __func__), ERR_set_error)((56), (109), ((void *)0));
    return 0;
  }
  if (req->popo == ((void *)0)) {
    (ERR_new(), ERR_set_debug("crypto/crmf/crmf_lib.c", 482, __func__), ERR_set_error)((56), (121), ((void *)0));
    return 0;
  }
  switch (req->popo->type) {
  case 0:
    if (!acceptRAVerified) {
      (ERR_new(), ERR_set_debug("crypto/crmf/crmf_lib.c", 489, __func__), ERR_set_error)((56), (120), ((void *)0));
      return 0;
    }
  break;
  case 1:
    pubkey = req->certReq->certTemplate->publicKey;
  if (pubkey == ((void *)0)) {
    (ERR_new(), ERR_set_debug("crypto/crmf/crmf_lib.c", 496, __func__), ERR_set_error)((56), (118), ((void *)0));
    return 0;
  }
  sig = req->popo->value.signature;
  if (sig->poposkInput != ((void *)0)) {
    if (sig->poposkInput->publicKey == ((void *)0)) {
      (ERR_new(), ERR_set_debug("crypto/crmf/crmf_lib.c", 507, __func__), ERR_set_error)((56), (118), ((void *)0));
      return 0;
    }
    if (X509_PUBKEY_eq(pubkey, sig->poposkInput->publicKey) != 1) {
      (ERR_new(), ERR_set_debug("crypto/crmf/crmf_lib.c", 511, __func__), ERR_set_error)((56), (117), ((void *)0));
      return 0;
    }
    it = (OSSL_CRMF_POPOSIGNINGKEYINPUT_it());
    asn = sig->poposkInput;
  } else {
    if (req->certReq->certTemplate->subject == ((void *)0)) {
      (ERR_new(), ERR_set_debug("crypto/crmf/crmf_lib.c", 524, __func__), ERR_set_error)((56), (119), ((void *)0));
      return 0;
    }
    it = (OSSL_CRMF_CERTREQUEST_it());
    asn = req->certReq;
  }
  if (ASN1_item_verify_ex(it, sig->algorithmIdentifier, sig->signature, asn, ((void *)0), X509_PUBKEY_get0(pubkey), libctx, propq) < 1)
    return 0;
  break;
  case 2:
  case 3:
  default:
    (ERR_new(), ERR_set_debug("crypto/crmf/crmf_lib.c", 545, __func__), ERR_set_error)((56), (116), ((void *)0));
  return 0;
  }
  return 1;
}

c_fn int OSSL_CRMF_MSG_centralkeygen_requested(const OSSL_CRMF_MSG * crm, const X509_REQ * p10) {
  X509_PUBKEY * pubkey = ((void *)0);
  const unsigned char * pk = ((void *)0);
  int pklen;
  int ret = 0;
  if (crm == ((void *)0) && p10 == ((void *)0)) {
    (ERR_new(), ERR_set_debug("crypto/crmf/crmf_lib.c", 558, __func__), ERR_set_error)((56), (109), ((void *)0));
    return -1;
  }
  if (crm != ((void *)0))
    pubkey = OSSL_CRMF_CERTTEMPLATE_get0_publicKey(OSSL_CRMF_MSG_get0_tmpl(crm));
  else
    pubkey = p10->req_info.pubkey;
  if (pubkey == ((void *)0) || (X509_PUBKEY_get0_param(((void *)0), &pk, &pklen, ((void *)0), pubkey) && pklen == 0))
    ret = 1;
  if (crm != ((void *)0) && ret != (crm->popo == ((void *)0))) {
    (ERR_new(), ERR_set_debug("crypto/crmf/crmf_lib.c", 577, __func__), ERR_set_error)((56), (128), ((void *)0));
    return -2;
  }
  return ret;
}

c_fn X509_PUBKEY * OSSL_CRMF_CERTTEMPLATE_get0_publicKey(const OSSL_CRMF_CERTTEMPLATE * tmpl) {
  return tmpl != ((void *)0) ? tmpl->publicKey : ((void *)0);
}

c_fn const ASN1_INTEGER * OSSL_CRMF_CERTTEMPLATE_get0_serialNumber(const OSSL_CRMF_CERTTEMPLATE * tmpl) {
  return tmpl != ((void *)0) ? tmpl->serialNumber : ((void *)0);
}

c_fn const X509_NAME * OSSL_CRMF_CERTTEMPLATE_get0_subject(const OSSL_CRMF_CERTTEMPLATE * tmpl) {
  return tmpl != ((void *)0) ? tmpl->subject : ((void *)0);
}

c_fn const X509_NAME * OSSL_CRMF_CERTTEMPLATE_get0_issuer(const OSSL_CRMF_CERTTEMPLATE * tmpl) {
  return tmpl != ((void *)0) ? tmpl->issuer : ((void *)0);
}

c_fn X509_EXTENSIONS * OSSL_CRMF_CERTTEMPLATE_get0_extensions(const OSSL_CRMF_CERTTEMPLATE * tmpl) {
  return tmpl != ((void *)0) ? tmpl->extensions : ((void *)0);
}

c_fn const X509_NAME * OSSL_CRMF_CERTID_get0_issuer(const OSSL_CRMF_CERTID * cid) {
  return cid != ((void *)0) && cid->issuer->type == 4 ? cid->issuer->d.directoryName : ((void *)0);
}

c_fn const ASN1_INTEGER * OSSL_CRMF_CERTID_get0_serialNumber(const OSSL_CRMF_CERTID * cid) {
  return cid != ((void *)0) ? cid->serialNumber : ((void *)0);
}

c_fn int OSSL_CRMF_CERTTEMPLATE_fill(OSSL_CRMF_CERTTEMPLATE * tmpl, EVP_PKEY * pubkey, const X509_NAME * subject, const X509_NAME * issuer, const ASN1_INTEGER * serial) {
  if (tmpl == ((void *)0)) {
    (ERR_new(), ERR_set_debug("crypto/crmf/crmf_lib.c", 632, __func__), ERR_set_error)((56), (109), ((void *)0));
    return 0;
  }
  if (subject != ((void *)0) && !X509_NAME_set((X509_NAME * *)&tmpl->subject, subject))
    return 0;
  if (issuer != ((void *)0) && !X509_NAME_set((X509_NAME * *)&tmpl->issuer, issuer))
    return 0;
  if (serial != ((void *)0)) {
    ASN1_INTEGER * dup = ASN1_INTEGER_dup(serial);
    if (dup == ((void *)0))
      return 0;
    ASN1_INTEGER_free(tmpl->serialNumber);
    tmpl->serialNumber = dup;
  }
  if (pubkey != ((void *)0) && !X509_PUBKEY_set(&tmpl->publicKey, pubkey))
    return 0;
  return 1;
}

c_proto extern const ASN1_ITEM * CMS_SignedData_it(void);

c_fn static int check_cmKGA(const X509_PURPOSE * purpose, const X509 * x, int ca) {
  struct stack_st_ASN1_OBJECT * ekus;
  int i;
  int ret = 1;
  if (ca)
    return ret;
  ekus = X509_get_ext_d2i(x, 126, ((void *)0), ((void *)0));
  for (i = 0; i < OPENSSL_sk_num(ossl_check_const_ASN1_OBJECT_sk_type(ekus)); i++) {
    if (OBJ_obj2nid(((ASN1_OBJECT *)OPENSSL_sk_value(ossl_check_const_ASN1_OBJECT_sk_type(ekus), (i)))) == 1222)
      goto end;
  }
  ret = 0;
  end:
  OPENSSL_sk_pop_free(ossl_check_ASN1_OBJECT_sk_type(ekus), ossl_check_ASN1_OBJECT_freefunc_type(ASN1_OBJECT_free));
  return ret;
}

c_fn EVP_PKEY * OSSL_CRMF_ENCRYPTEDKEY_get1_pkey(const OSSL_CRMF_ENCRYPTEDKEY * encryptedKey, X509_STORE * ts, struct stack_st_X509 * extra, EVP_PKEY * pkey, X509 * cert, ASN1_OCTET_STRING * secret, OSSL_LIB_CTX * libctx, const char * propq) {
  BIO * bio = ((void *)0);
  CMS_SignedData * sd = ((void *)0);
  BIO * pkey_bio = ((void *)0);
  int purpose_id;
  int bak_purpose_id;
  X509_VERIFY_PARAM * vpm;
  EVP_PKEY * ret = ((void *)0);
  if (encryptedKey == ((void *)0)) {
    (ERR_new(), ERR_set_debug("crypto/crmf/crmf_lib.c", 691, __func__), ERR_set_error)((56), (109), ((void *)0));
    return ((void *)0);
  }
  if (encryptedKey->type != 1) {
    unsigned char * p;
    const unsigned char * p_copy;
    int len;
    p = OSSL_CRMF_ENCRYPTEDVALUE_decrypt(encryptedKey->value.encryptedValue, libctx, propq, pkey, &len);
    if ((p_copy = p) != ((void *)0))
      ret = d2i_AutoPrivateKey_ex(((void *)0), &p_copy, len, libctx, propq);
    CRYPTO_free(p, "crypto/crmf/crmf_lib.c", 703);
    return ret;
  }
  if (ts == ((void *)0)) {
    (ERR_new(), ERR_set_debug("crypto/crmf/crmf_lib.c", 709, __func__), ERR_set_error)((56), (109), ((void *)0));
    return ((void *)0);
  }
  if ((bio = CMS_EnvelopedData_decrypt(encryptedKey->value.envelopedData, ((void *)0), pkey, cert, secret, 0, libctx, propq)) == ((void *)0)) {
    (ERR_new(), ERR_set_debug("crypto/crmf/crmf_lib.c", 716, __func__), ERR_set_error)((56), (124), ((void *)0));
    goto end;
  }
  sd = ASN1_item_d2i_bio((CMS_SignedData_it()), bio, ((void *)0));
  if (sd == ((void *)0))
    goto end;
  if ((purpose_id = X509_PURPOSE_get_by_sname("cmKGA")) < 0) {
    purpose_id = X509_PURPOSE_get_unused_id(libctx);
    if (!X509_PURPOSE_add(purpose_id, 1, 0, check_cmKGA, "Certificate Management Key Generation Authority", "cmKGA", ((void *)0)))
      goto end;
  }
  if ((vpm = X509_STORE_get0_param(ts)) == ((void *)0))
    goto end;
  bak_purpose_id = X509_VERIFY_PARAM_get_purpose(vpm);
  if (!X509_STORE_set_purpose(ts, purpose_id)) {
    (ERR_new(), ERR_set_debug("crypto/crmf/crmf_lib.c", 735, __func__), ERR_set_error)((56), (126), ((void *)0));
    goto end;
  }
  pkey_bio = CMS_SignedData_verify(sd, ((void *)0), ((void *)0), ts, extra, ((void *)0), 0, libctx, propq);
  if (!X509_STORE_set_purpose(ts, bak_purpose_id)) {
    (ERR_new(), ERR_set_debug("crypto/crmf/crmf_lib.c", 743, __func__), ERR_set_error)((56), (126), ((void *)0));
    goto end;
  }
  if (pkey_bio == ((void *)0)) {
    (ERR_new(), ERR_set_debug("crypto/crmf/crmf_lib.c", 748, __func__), ERR_set_error)((56), (127), ((void *)0));
    goto end;
  }
  if ((ret = d2i_PrivateKey_ex_bio(pkey_bio, ((void *)0), libctx, propq)) == ((void *)0))
    (ERR_new(), ERR_set_debug("crypto/crmf/crmf_lib.c", 754, __func__), ERR_set_error)((56), (123), ((void *)0));
  end:
  CMS_SignedData_free(sd);
  BIO_free(bio);
  BIO_free(pkey_bio);
  return ret;
}

c_fn unsigned char * OSSL_CRMF_ENCRYPTEDVALUE_decrypt(const OSSL_CRMF_ENCRYPTEDVALUE * enc, OSSL_LIB_CTX * libctx, const char * propq, EVP_PKEY * pkey, int * outlen) {
  EVP_CIPHER_CTX * evp_ctx = ((void *)0);
  unsigned char * ek = ((void *)0);
  size_t eksize = 0;
  EVP_CIPHER * cipher = ((void *)0);
  int cikeysize = 0;
  unsigned char * iv = ((void *)0);
  int iv_len;
  unsigned char * out = ((void *)0);
  int n;
  int ret = 0;
  EVP_PKEY_CTX * pkctx = ((void *)0);
  char name[50];
  if (outlen == ((void *)0)) {
    (ERR_new(), ERR_set_debug("crypto/crmf/crmf_lib.c", 786, __func__), ERR_set_error)((56), (109), ((void *)0));
    return ((void *)0);
  }
  *outlen = 0;
  if (enc == ((void *)0) || enc->symmAlg == ((void *)0) || enc->encSymmKey == ((void *)0) || enc->encValue == ((void *)0) || pkey == ((void *)0)) {
    (ERR_new(), ERR_set_debug("crypto/crmf/crmf_lib.c", 792, __func__), ERR_set_error)((56), (109), ((void *)0));
    return ((void *)0);
  }
  OBJ_obj2txt(name, (sizeof((name))), enc->symmAlg->algorithm, 0);
  cipher = EVP_CIPHER_fetch(libctx, name, propq);
  if (cipher == ((void *)0)) {
    (ERR_new(), ERR_set_debug("crypto/crmf/crmf_lib.c", 800, __func__), ERR_set_error)((56), (114), ((void *)0));
    goto end;
  }
  cikeysize = EVP_CIPHER_get_key_length(cipher);
  pkctx = EVP_PKEY_CTX_new_from_pkey(libctx, pkey, propq);
  if (pkctx != ((void *)0) && EVP_PKEY_decrypt_init(pkctx) > 0) {
    ASN1_BIT_STRING * encKey = enc->encSymmKey;
    size_t failure;
    int retval;
    if (EVP_PKEY_decrypt(pkctx, ((void *)0), &eksize, encKey->data, encKey->length) <= 0 || (ek = CRYPTO_malloc(eksize, "crypto/crmf/crmf_lib.c", 815)) == ((void *)0))
      goto end;
    retval = EVP_PKEY_decrypt(pkctx, ek, &eksize, encKey->data, encKey->length);
    failure = ~constant_time_is_zero_s(constant_time_msb(retval) | constant_time_is_zero(retval));
    failure |= ~constant_time_eq_s(eksize, (size_t)cikeysize);
    if (failure) {
      ERR_clear_error();
      (ERR_new(), ERR_set_debug("crypto/crmf/crmf_lib.c", 823, __func__), ERR_set_error)((56), (106), ((void *)0));
      goto end;
    }
  } else {
    goto end;
  }
  iv_len = EVP_CIPHER_get_iv_length(cipher);
  if ((iv = CRYPTO_malloc(iv_len, "crypto/crmf/crmf_lib.c", 830)) == ((void *)0))
    goto end;
  if (enc->symmAlg->parameter == ((void *)0) || ASN1_TYPE_get_octetstring(enc->symmAlg->parameter, iv, iv_len) != iv_len) {
    (ERR_new(), ERR_set_debug("crypto/crmf/crmf_lib.c", 835, __func__), ERR_set_error)((56), (101), ((void *)0));
    goto end;
  }
  if ((out = CRYPTO_malloc(enc->encValue->length + EVP_CIPHER_get_block_size(cipher), "crypto/crmf/crmf_lib.c", 839)) == ((void *)0) || (evp_ctx = EVP_CIPHER_CTX_new()) == ((void *)0))
    goto end;
  EVP_CIPHER_CTX_set_padding(evp_ctx, 0);
  if (!EVP_DecryptInit(evp_ctx, cipher, ek, iv) || !EVP_DecryptUpdate(evp_ctx, out, outlen, enc->encValue->data, enc->encValue->length) || !EVP_DecryptFinal(evp_ctx, out + *outlen, &n)) {
    (ERR_new(), ERR_set_debug("crypto/crmf/crmf_lib.c", 849, __func__), ERR_set_error)((56), (125), ((void *)0));
    goto end;
  }
  *outlen += n;
  ret = 1;
  end:
  EVP_PKEY_CTX_free(pkctx);
  EVP_CIPHER_CTX_free(evp_ctx);
  EVP_CIPHER_free(cipher);
  CRYPTO_clear_free(ek, eksize, "crypto/crmf/crmf_lib.c", 859);
  CRYPTO_free(iv, "crypto/crmf/crmf_lib.c", 860);
  if (ret)
    return out;
  CRYPTO_free(out, "crypto/crmf/crmf_lib.c", 863);
  return ((void *)0);
}

c_fn X509 * OSSL_CRMF_ENCRYPTEDVALUE_get1_encCert(const OSSL_CRMF_ENCRYPTEDVALUE * ecert, OSSL_LIB_CTX * libctx, const char * propq, EVP_PKEY * pkey) {
  unsigned char * buf = ((void *)0);
  const unsigned char * p;
  int len;
  X509 * cert = ((void *)0);
  buf = OSSL_CRMF_ENCRYPTEDVALUE_decrypt(ecert, libctx, propq, pkey, &len);
  if ((p = buf) == ((void *)0) || (cert = X509_new_ex(libctx, propq)) == ((void *)0))
    goto end;
  if (d2i_X509(&cert, &p, len) == ((void *)0)) {
    (ERR_new(), ERR_set_debug("crypto/crmf/crmf_lib.c", 888, __func__), ERR_set_error)((56), (104), ((void *)0));
    X509_free(cert);
    cert = ((void *)0);
  }
  end:
  CRYPTO_free(buf, "crypto/crmf/crmf_lib.c", 894);
  return cert;
}

c_fn X509 * OSSL_CRMF_ENCRYPTEDKEY_get1_encCert(const OSSL_CRMF_ENCRYPTEDKEY * ecert, OSSL_LIB_CTX * libctx, const char * propq, EVP_PKEY * pkey, unsigned int flags) {
  BIO * bio;
  X509 * cert = ((void *)0);
  if (ecert->type != 1)
    return OSSL_CRMF_ENCRYPTEDVALUE_get1_encCert(ecert->value.encryptedValue, libctx, propq, pkey);
  bio = CMS_EnvelopedData_decrypt(ecert->value.envelopedData, ((void *)0), pkey, ((void *)0), ((void *)0), flags, libctx, propq);
  if (bio == ((void *)0))
    return ((void *)0);
  cert = d2i_X509_bio(bio, ((void *)0));
  if (cert == ((void *)0))
    (ERR_new(), ERR_set_debug("crypto/crmf/crmf_lib.c", 925, __func__), ERR_set_error)((56), (104), ((void *)0));
  BIO_free(bio);
  return cert;
}

c_fn OSSL_CRMF_ENCRYPTEDKEY * OSSL_CRMF_ENCRYPTEDKEY_init_envdata(CMS_EnvelopedData * envdata) {
  OSSL_CRMF_ENCRYPTEDKEY * ek = OSSL_CRMF_ENCRYPTEDKEY_new();
  if (ek == ((void *)0))
    return ((void *)0);
  ek->type = 1;
  ek->value.envelopedData = envdata;
  return ek;
}

c_tu_end sourceTU

end OpenSSL.CryptoCrmf.CrmfLib
