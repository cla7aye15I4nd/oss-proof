import C99.DSL

set_option maxRecDepth 2000000
set_option maxHeartbeats 0

namespace OpenSSL.CryptoCms.CmsLib

open C99

c_tu_begin sourceTU "crypto/cms/cms_lib.c"


c_typedef unsigned long size_t;

c_typedef int __int32_t;

c_typedef unsigned int __uint32_t;

c_typedef unsigned long __uint64_t;

c_typedef __int32_t int32_t;

c_typedef __uint32_t uint32_t;

c_typedef __uint64_t uint64_t;

c_fwd struct stack_st;

c_typedef struct stack_st OPENSSL_STACK;

c_typedef int (*OPENSSL_sk_compfunc)(const void *, const void *);

c_typedef void (*OPENSSL_sk_freefunc)(void *);

c_typedef void (*OPENSSL_sk_freefunc_thunk)(OPENSSL_sk_freefunc, void *);

c_typedef void * (*OPENSSL_sk_copyfunc)(const void *);

c_typedef void * (*OPENSSL_sk_copyfunc_thunk)(OPENSSL_sk_copyfunc, const void *);

c_proto int OPENSSL_sk_num(const OPENSSL_STACK * arg0);

c_proto void * OPENSSL_sk_value(const OPENSSL_STACK * arg0, int arg1);

c_proto OPENSSL_STACK * OPENSSL_sk_new_null(void);

c_proto OPENSSL_STACK * OPENSSL_sk_new_reserve(OPENSSL_sk_compfunc c, int n);

c_proto OPENSSL_STACK * OPENSSL_sk_set_thunks(OPENSSL_STACK * st, OPENSSL_sk_freefunc_thunk f_thunk);

c_typedef int (*c2lean_fp_1)(const void *, const void *);

c_proto OPENSSL_STACK * OPENSSL_sk_set_cmp_thunks(OPENSSL_STACK * st, int (*c_thunk)(c2lean_fp_1, const void *, const void *));

c_proto OPENSSL_STACK * OPENSSL_sk_set_copy_thunks(OPENSSL_STACK * st, OPENSSL_sk_copyfunc_thunk cp_thunk);

c_proto void OPENSSL_sk_free(OPENSSL_STACK * arg0);

c_proto void OPENSSL_sk_pop_free(OPENSSL_STACK * st, OPENSSL_sk_freefunc func);

c_proto int OPENSSL_sk_push(OPENSSL_STACK * st, const void * data);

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

c_fwd struct evp_cipher_st;

c_typedef struct evp_cipher_st EVP_CIPHER;

c_fwd struct evp_md_st;

c_typedef struct evp_md_st EVP_MD;

c_fwd struct evp_md_ctx_st;

c_typedef struct evp_md_ctx_st EVP_MD_CTX;

c_fwd struct evp_pkey_st;

c_typedef struct evp_pkey_st EVP_PKEY;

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

c_typedef void CRYPTO_RWLOCK;

c_fwd struct stack_st_void;

c_struct crypto_ex_data_st {
  OSSL_LIB_CTX * ctx;
  struct stack_st_void * sk;
};

c_fwd struct stack_st_void;

c_proto char * CRYPTO_strdup(const char * str, const char * file, int line);

c_proto void BIO_set_flags(BIO * b, int flags);

c_fwd struct bio_method_st;

c_typedef struct bio_method_st BIO_METHOD;

c_proto BIO * BIO_new(const BIO_METHOD * type);

c_proto int BIO_free(BIO * a);

c_proto long BIO_ctrl(BIO * bp, int cmd, long larg, void * parg);

c_proto BIO * BIO_push(BIO * b, BIO * append);

c_proto BIO * BIO_find_type(BIO * b, int bio_type);

c_proto BIO * BIO_next(BIO * b);

c_proto const BIO_METHOD * BIO_s_mem(void);

c_proto BIO * BIO_new_mem_buf(const void * buf, int len);

c_proto const BIO_METHOD * BIO_s_null(void);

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

c_proto void ASN1_OBJECT_free(ASN1_OBJECT * a);

c_proto int ASN1_STRING_copy(ASN1_STRING * dst, const ASN1_STRING * str);

c_proto extern ASN1_STRING * ASN1_STRING_dup(const ASN1_STRING * a);

c_proto void ASN1_STRING_set0(ASN1_STRING * str, void * data, int len);

c_proto int ASN1_INTEGER_cmp(const ASN1_INTEGER * x, const ASN1_INTEGER * y);

c_proto extern ASN1_OCTET_STRING * ASN1_OCTET_STRING_new(void);

c_proto extern void ASN1_OCTET_STRING_free(ASN1_OCTET_STRING * a);

c_proto int ASN1_OCTET_STRING_cmp(const ASN1_OCTET_STRING * a, const ASN1_OCTET_STRING * b);

c_proto int ASN1_item_i2d_bio(const ASN1_ITEM * it, BIO * out, const void * x);

c_proto ASN1_VALUE * ASN1_item_new(const ASN1_ITEM * it);

c_proto ASN1_VALUE * ASN1_item_new_ex(const ASN1_ITEM * it, OSSL_LIB_CTX * libctx, const char * propq);

c_proto void ASN1_item_free(ASN1_VALUE * val, const ASN1_ITEM * it);

c_proto ASN1_VALUE * ASN1_item_d2i_ex(ASN1_VALUE * * val, const unsigned char * * in, long len, const ASN1_ITEM * it, OSSL_LIB_CTX * libctx, const char * propq);

c_proto int ASN1_item_i2d(const ASN1_VALUE * val, unsigned char * * out, const ASN1_ITEM * it);

c_proto int ASN1_item_print(BIO * out, const ASN1_VALUE * ifld, int indent, const ASN1_ITEM * it, const ASN1_PCTX * pctx);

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

c_struct buf_mem_st {
  size_t length;
  char * data;
  size_t max;
  unsigned long flags;
};

c_proto OSSL_PARAM OSSL_PARAM_construct_size_t(const char * key, size_t * buf);

c_proto OSSL_PARAM OSSL_PARAM_construct_end(void);

c_proto extern ASN1_OBJECT * OBJ_dup(const ASN1_OBJECT * a);

c_proto ASN1_OBJECT * OBJ_nid2obj(int n);

c_proto int OBJ_obj2nid(const ASN1_OBJECT * o);

c_proto int OBJ_obj2txt(char * buf, int buf_len, const ASN1_OBJECT * a, int no_name);

c_proto int OBJ_sn2nid(const char * s);

c_proto int EVP_MD_get_type(const EVP_MD * md);

c_proto const char * EVP_MD_get0_name(const EVP_MD * md);

c_proto int EVP_MD_is_a(const EVP_MD * md, const char * name);

c_proto int EVP_MD_get_pkey_type(const EVP_MD * md);

c_proto int EVP_MD_xof(const EVP_MD * md);

c_proto const EVP_MD * EVP_MD_CTX_get0_md(const EVP_MD_CTX * ctx);

c_proto int EVP_MD_CTX_set_params(EVP_MD_CTX * ctx, const OSSL_PARAM * params);

c_proto int EVP_MD_CTX_copy_ex(EVP_MD_CTX * out, const EVP_MD_CTX * in);

c_proto EVP_MD * EVP_MD_fetch(OSSL_LIB_CTX * ctx, const char * algorithm, const char * properties);

c_proto void EVP_MD_free(EVP_MD * md);

c_proto const BIO_METHOD * BIO_f_md(void);

c_fwd struct stack_st_X509;

c_typedef int (*sk_X509_compfunc)(const X509 *const *, const X509 *const *);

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
c_fn static inline const OPENSSL_STACK * ossl_check_const_X509_sk_type(const struct stack_st_X509 * sk) {
  return (const OPENSSL_STACK *)sk;
}

c_pp "__attribute__((unused))"
c_fn static inline OPENSSL_STACK * ossl_check_X509_sk_type(struct stack_st_X509 * sk) {
  return (OPENSSL_STACK *)sk;
}

c_pp "__attribute__((unused))"
c_fn static inline OPENSSL_sk_compfunc ossl_check_X509_compfunc_type(sk_X509_compfunc cmp) {
  return (OPENSSL_sk_compfunc)cmp;
}

c_fwd struct stack_st_X509_REVOKED;

c_fwd struct stack_st_X509_CRL;

c_typedef int (*sk_X509_CRL_compfunc)(const X509_CRL *const *, const X509_CRL *const *);

c_typedef void (*sk_X509_CRL_freefunc)(X509_CRL *);

c_typedef X509_CRL * (*sk_X509_CRL_copyfunc)(const X509_CRL *);

c_fn static inline void sk_X509_CRL_freefunc_thunk(OPENSSL_sk_freefunc freefunc_arg, void * ptr) {
  sk_X509_CRL_freefunc freefunc = (sk_X509_CRL_freefunc)freefunc_arg;
  freefunc((X509_CRL *)ptr);
}

c_fn static inline void * sk_X509_CRL_copyfunc_thunk(OPENSSL_sk_copyfunc copyfunc_arg, const void * ptr) {
  sk_X509_CRL_copyfunc copyfunc = (sk_X509_CRL_copyfunc)copyfunc_arg;
  return (void *)copyfunc((const X509_CRL *)ptr);
}

c_fn static inline int sk_X509_CRL_cmpfunc_thunk(int (*cmp)(const void *, const void *), const void * a, const void * b) {
  int (*realcmp)(const X509_CRL *const *, const X509_CRL *const *) = (int (*)(const X509_CRL *const *, const X509_CRL *const *))(cmp);
  const X509_CRL *const * at = (const X509_CRL *const *)a;
  const X509_CRL *const * bt = (const X509_CRL *const *)b;
  return realcmp(at, bt);
}

c_pp "__attribute__((unused))"
c_fn static inline X509_CRL * ossl_check_X509_CRL_type(X509_CRL * ptr) {
  return ptr;
}

c_pp "__attribute__((unused))"
c_fn static inline const OPENSSL_STACK * ossl_check_const_X509_CRL_sk_type(const struct stack_st_X509_CRL * sk) {
  return (const OPENSSL_STACK *)sk;
}

c_pp "__attribute__((unused))"
c_fn static inline OPENSSL_STACK * ossl_check_X509_CRL_sk_type(struct stack_st_X509_CRL * sk) {
  return (OPENSSL_STACK *)sk;
}

c_pp "__attribute__((unused))"
c_fn static inline OPENSSL_sk_compfunc ossl_check_X509_CRL_compfunc_type(sk_X509_CRL_compfunc cmp) {
  return (OPENSSL_sk_compfunc)cmp;
}

c_pp "__attribute__((unused))"
c_fn static inline OPENSSL_sk_freefunc ossl_check_X509_CRL_freefunc_type(sk_X509_CRL_freefunc fr) {
  return (OPENSSL_sk_freefunc)fr;
}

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

c_proto void X509_ALGOR_get0(const ASN1_OBJECT * * paobj, int * pptype, const void * * ppval, const X509_ALGOR * algor);

c_proto int X509_NAME_set(X509_NAME * * xn, const X509_NAME * name);

c_proto extern void X509_free(X509 * a);

c_proto extern void X509_CRL_free(X509_CRL * a);

c_proto const ASN1_INTEGER * X509_get0_serialNumber(const X509 * x);

c_proto const X509_NAME * X509_get_issuer_name(const X509 * a);

c_proto int X509_up_ref(X509 * x);

c_proto int X509_CRL_up_ref(X509_CRL * crl);

c_proto void OSSL_STACK_OF_X509_free(struct stack_st_X509 * certs);

c_proto int X509_add_cert(struct stack_st_X509 * sk, const X509 * cert, int flags);

c_proto int X509_cmp(const X509 * a, const X509 * b);

c_proto int X509_NAME_cmp(const X509_NAME * a, const X509_NAME * b);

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

c_proto const ASN1_OCTET_STRING * X509_get0_subject_key_id(const X509 * x);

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

c_proto void ERR_new(void);

c_proto void ERR_set_debug(const char * file, int line, const char * func);

c_proto void ERR_set_error(int lib, int reason, const char * fmt, ...);

c_proto int ERR_set_mark(void);

c_proto int ERR_pop_to_mark(void);

c_fwd struct CMS_EnvelopedData_st;

c_typedef struct CMS_EnvelopedData_st CMS_EnvelopedData;

c_fwd struct CMS_ContentInfo_st;

c_typedef struct CMS_ContentInfo_st CMS_ContentInfo;

c_fwd struct CMS_SignedData_st;

c_typedef struct CMS_SignedData_st CMS_SignedData;

c_fwd struct CMS_CertificateChoices;

c_typedef struct CMS_CertificateChoices CMS_CertificateChoices;

c_fwd struct CMS_RevocationInfoChoice_st;

c_typedef struct CMS_RevocationInfoChoice_st CMS_RevocationInfoChoice;

c_fwd struct stack_st_CMS_SignerInfo;

c_fwd struct stack_st_CMS_RecipientInfo;

c_fwd struct stack_st_CMS_RevocationInfoChoice;

c_typedef void (*sk_CMS_RevocationInfoChoice_freefunc)(CMS_RevocationInfoChoice *);

c_typedef CMS_RevocationInfoChoice * (*sk_CMS_RevocationInfoChoice_copyfunc)(const CMS_RevocationInfoChoice *);

c_fn static inline void sk_CMS_RevocationInfoChoice_freefunc_thunk(OPENSSL_sk_freefunc freefunc_arg, void * ptr) {
  sk_CMS_RevocationInfoChoice_freefunc freefunc = (sk_CMS_RevocationInfoChoice_freefunc)freefunc_arg;
  freefunc((CMS_RevocationInfoChoice *)ptr);
}

c_fn static inline void * sk_CMS_RevocationInfoChoice_copyfunc_thunk(OPENSSL_sk_copyfunc copyfunc_arg, const void * ptr) {
  sk_CMS_RevocationInfoChoice_copyfunc copyfunc = (sk_CMS_RevocationInfoChoice_copyfunc)copyfunc_arg;
  return (void *)copyfunc((const CMS_RevocationInfoChoice *)ptr);
}

c_fn static inline int sk_CMS_RevocationInfoChoice_cmpfunc_thunk(int (*cmp)(const void *, const void *), const void * a, const void * b) {
  int (*realcmp)(const CMS_RevocationInfoChoice *const *, const CMS_RevocationInfoChoice *const *) = (int (*)(const CMS_RevocationInfoChoice *const *, const CMS_RevocationInfoChoice *const *))(cmp);
  const CMS_RevocationInfoChoice *const * at = (const CMS_RevocationInfoChoice *const *)a;
  const CMS_RevocationInfoChoice *const * bt = (const CMS_RevocationInfoChoice *const *)b;
  return realcmp(at, bt);
}

c_pp "__attribute__((unused))"
c_fn static inline CMS_RevocationInfoChoice * ossl_check_CMS_RevocationInfoChoice_type(CMS_RevocationInfoChoice * ptr) {
  return ptr;
}

c_pp "__attribute__((unused))"
c_fn static inline const OPENSSL_STACK * ossl_check_const_CMS_RevocationInfoChoice_sk_type(const struct stack_st_CMS_RevocationInfoChoice * sk) {
  return (const OPENSSL_STACK *)sk;
}

c_pp "__attribute__((unused))"
c_fn static inline OPENSSL_STACK * ossl_check_CMS_RevocationInfoChoice_sk_type(struct stack_st_CMS_RevocationInfoChoice * sk) {
  return (OPENSSL_STACK *)sk;
}

c_proto extern void CMS_ContentInfo_free(CMS_ContentInfo * a);

c_proto extern const ASN1_ITEM * CMS_ContentInfo_it(void);

c_proto extern CMS_EnvelopedData * CMS_EnvelopedData_dup(const CMS_EnvelopedData * a);

c_proto CMS_ContentInfo * CMS_ContentInfo_new_ex(OSSL_LIB_CTX * libctx, const char * propq);

c_proto ASN1_OCTET_STRING * * CMS_get0_content(CMS_ContentInfo * cms);

c_proto int CMS_set_detached(CMS_ContentInfo * cms, int detached);

c_proto CMS_ContentInfo * CMS_sign_ex(X509 * signcert, EVP_PKEY * pkey, const struct stack_st_X509 * certs, BIO * data, unsigned int flags, OSSL_LIB_CTX * libctx, const char * propq);

c_proto CMS_ContentInfo * CMS_encrypt_ex(const struct stack_st_X509 * certs, BIO * in, const EVP_CIPHER * cipher, unsigned int flags, OSSL_LIB_CTX * libctx, const char * propq);

c_proto CMS_CertificateChoices * CMS_add0_CertificateChoices(CMS_ContentInfo * cms);

c_proto int CMS_add0_cert(CMS_ContentInfo * cms, X509 * cert);

c_proto CMS_RevocationInfoChoice * CMS_add0_RevocationInfoChoice(CMS_ContentInfo * cms);

c_proto int CMS_add0_crl(CMS_ContentInfo * cms, X509_CRL * crl);

c_global extern const char *const OSSL_DIGEST_PARAM_xoflen;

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

c_fwd struct CMS_IssuerAndSerialNumber_st;

c_typedef struct CMS_IssuerAndSerialNumber_st CMS_IssuerAndSerialNumber;

c_fwd struct CMS_EncapsulatedContentInfo_st;

c_typedef struct CMS_EncapsulatedContentInfo_st CMS_EncapsulatedContentInfo;

c_fwd struct CMS_OtherRevocationInfoFormat_st;

c_typedef struct CMS_OtherRevocationInfoFormat_st CMS_OtherRevocationInfoFormat;

c_fwd struct CMS_OriginatorInfo_st;

c_typedef struct CMS_OriginatorInfo_st CMS_OriginatorInfo;

c_fwd struct CMS_EncryptedContentInfo_st;

c_typedef struct CMS_EncryptedContentInfo_st CMS_EncryptedContentInfo;

c_fwd struct CMS_DigestedData_st;

c_typedef struct CMS_DigestedData_st CMS_DigestedData;

c_fwd struct CMS_EncryptedData_st;

c_typedef struct CMS_EncryptedData_st CMS_EncryptedData;

c_fwd struct CMS_AuthenticatedData_st;

c_typedef struct CMS_AuthenticatedData_st CMS_AuthenticatedData;

c_fwd struct CMS_AuthEnvelopedData_st;

c_typedef struct CMS_AuthEnvelopedData_st CMS_AuthEnvelopedData;

c_fwd struct CMS_CompressedData_st;

c_typedef struct CMS_CompressedData_st CMS_CompressedData;

c_fwd struct CMS_OtherCertificateFormat_st;

c_typedef struct CMS_OtherCertificateFormat_st CMS_OtherCertificateFormat;

c_fwd struct CMS_CTX_st;

c_typedef struct CMS_CTX_st CMS_CTX;

c_struct CMS_CTX_st {
  OSSL_LIB_CTX * libctx;
  char * propq;
};

c_struct CMS_ContentInfo_st {
  ASN1_OBJECT * contentType;
  union {
    ASN1_OCTET_STRING * data;
    CMS_SignedData * signedData;
    CMS_EnvelopedData * envelopedData;
    CMS_DigestedData * digestedData;
    CMS_EncryptedData * encryptedData;
    CMS_AuthEnvelopedData * authEnvelopedData;
    CMS_AuthenticatedData * authenticatedData;
    CMS_CompressedData * compressedData;
    ASN1_TYPE * other;
    void * otherData;
  } d;
  CMS_CTX ctx;
  int contentIncomplete;
};

c_fwd struct stack_st_CMS_CertificateChoices;

c_typedef void (*sk_CMS_CertificateChoices_freefunc)(CMS_CertificateChoices *);

c_typedef CMS_CertificateChoices * (*sk_CMS_CertificateChoices_copyfunc)(const CMS_CertificateChoices *);

c_fn static inline void sk_CMS_CertificateChoices_freefunc_thunk(OPENSSL_sk_freefunc freefunc_arg, void * ptr) {
  sk_CMS_CertificateChoices_freefunc freefunc = (sk_CMS_CertificateChoices_freefunc)freefunc_arg;
  freefunc((CMS_CertificateChoices *)ptr);
}

c_fn static inline void * sk_CMS_CertificateChoices_copyfunc_thunk(OPENSSL_sk_copyfunc copyfunc_arg, const void * ptr) {
  sk_CMS_CertificateChoices_copyfunc copyfunc = (sk_CMS_CertificateChoices_copyfunc)copyfunc_arg;
  return (void *)copyfunc((const CMS_CertificateChoices *)ptr);
}

c_fn static inline int sk_CMS_CertificateChoices_cmpfunc_thunk(int (*cmp)(const void *, const void *), const void * a, const void * b) {
  int (*realcmp)(const CMS_CertificateChoices *const *, const CMS_CertificateChoices *const *) = (int (*)(const CMS_CertificateChoices *const *, const CMS_CertificateChoices *const *))(cmp);
  const CMS_CertificateChoices *const * at = (const CMS_CertificateChoices *const *)a;
  const CMS_CertificateChoices *const * bt = (const CMS_CertificateChoices *const *)b;
  return realcmp(at, bt);
}

c_pp "__attribute__((unused))"
c_fn static inline int sk_CMS_CertificateChoices_num(const struct stack_st_CMS_CertificateChoices * sk) {
  return OPENSSL_sk_num((const OPENSSL_STACK *)sk);
}

c_pp "__attribute__((unused))"
c_fn static inline CMS_CertificateChoices * sk_CMS_CertificateChoices_value(const struct stack_st_CMS_CertificateChoices * sk, int idx) {
  return (CMS_CertificateChoices *)OPENSSL_sk_value((const OPENSSL_STACK *)sk, idx);
}

c_pp "__attribute__((unused))"
c_fn static inline struct stack_st_CMS_CertificateChoices * sk_CMS_CertificateChoices_new_null(void) {
  OPENSSL_STACK * ret = OPENSSL_sk_new_null();
  OPENSSL_sk_freefunc_thunk f_thunk;
  f_thunk = (OPENSSL_sk_freefunc_thunk)sk_CMS_CertificateChoices_freefunc_thunk;
  OPENSSL_sk_set_cmp_thunks(ret, sk_CMS_CertificateChoices_cmpfunc_thunk);
  OPENSSL_sk_set_copy_thunks(ret, sk_CMS_CertificateChoices_copyfunc_thunk);
  return (struct stack_st_CMS_CertificateChoices *)OPENSSL_sk_set_thunks(ret, f_thunk);
}

c_pp "__attribute__((unused))"
c_fn static inline int sk_CMS_CertificateChoices_push(struct stack_st_CMS_CertificateChoices * sk, CMS_CertificateChoices * ptr) {
  return OPENSSL_sk_push((OPENSSL_STACK *)sk, (const void *)ptr);
}

c_struct CMS_SignedData_st {
  int32_t version;
  struct stack_st_X509_ALGOR * digestAlgorithms;
  CMS_EncapsulatedContentInfo * encapContentInfo;
  struct stack_st_CMS_CertificateChoices * certificates;
  struct stack_st_CMS_RevocationInfoChoice * crls;
  struct stack_st_CMS_SignerInfo * signerInfos;
};

c_struct CMS_EncapsulatedContentInfo_st {
  ASN1_OBJECT * eContentType;
  ASN1_OCTET_STRING * eContent;
  int partial;
};

c_struct CMS_EnvelopedData_st {
  int32_t version;
  CMS_OriginatorInfo * originatorInfo;
  struct stack_st_CMS_RecipientInfo * recipientInfos;
  CMS_EncryptedContentInfo * encryptedContentInfo;
  struct stack_st_X509_ATTRIBUTE * unprotectedAttrs;
};

c_struct CMS_OriginatorInfo_st {
  struct stack_st_CMS_CertificateChoices * certificates;
  struct stack_st_CMS_RevocationInfoChoice * crls;
};

c_struct CMS_EncryptedContentInfo_st {
  ASN1_OBJECT * contentType;
  X509_ALGOR * contentEncryptionAlgorithm;
  ASN1_OCTET_STRING * encryptedContent;
  const EVP_CIPHER * cipher;
  unsigned char * key;
  size_t keylen;
  unsigned char * tag;
  size_t taglen;
  int debug;
  int havenocert;
  int harderr;
};

c_struct CMS_DigestedData_st {
  int32_t version;
  X509_ALGOR * digestAlgorithm;
  CMS_EncapsulatedContentInfo * encapContentInfo;
  ASN1_OCTET_STRING * digest;
};

c_struct CMS_EncryptedData_st {
  int32_t version;
  CMS_EncryptedContentInfo * encryptedContentInfo;
  struct stack_st_X509_ATTRIBUTE * unprotectedAttrs;
};

c_struct CMS_AuthenticatedData_st {
  int32_t version;
  CMS_OriginatorInfo * originatorInfo;
  struct stack_st_CMS_RecipientInfo * recipientInfos;
  X509_ALGOR * macAlgorithm;
  X509_ALGOR * digestAlgorithm;
  CMS_EncapsulatedContentInfo * encapContentInfo;
  struct stack_st_X509_ATTRIBUTE * authAttrs;
  ASN1_OCTET_STRING * mac;
  struct stack_st_X509_ATTRIBUTE * unauthAttrs;
};

c_struct CMS_AuthEnvelopedData_st {
  int32_t version;
  CMS_OriginatorInfo * originatorInfo;
  struct stack_st_CMS_RecipientInfo * recipientInfos;
  CMS_EncryptedContentInfo * authEncryptedContentInfo;
  struct stack_st_X509_ATTRIBUTE * authAttrs;
  ASN1_OCTET_STRING * mac;
  struct stack_st_X509_ATTRIBUTE * unauthAttrs;
};

c_struct CMS_CompressedData_st {
  int32_t version;
  X509_ALGOR * compressionAlgorithm;
  struct stack_st_CMS_RecipientInfo * recipientInfos;
  CMS_EncapsulatedContentInfo * encapContentInfo;
};

c_struct CMS_RevocationInfoChoice_st {
  int type;
  union {
    X509_CRL * crl;
    CMS_OtherRevocationInfoFormat * other;
  } d;
};

c_struct CMS_OtherRevocationInfoFormat_st {
  ASN1_OBJECT * otherRevInfoFormat;
  ASN1_TYPE * otherRevInfo;
};

c_struct CMS_CertificateChoices {
  int type;
  union {
    X509 * certificate;
    ASN1_STRING * extendedCertificate;
    ASN1_STRING * v1AttrCert;
    ASN1_STRING * v2AttrCert;
    CMS_OtherCertificateFormat * other;
  } d;
};

c_struct CMS_OtherCertificateFormat_st {
  ASN1_OBJECT * otherCertFormat;
  ASN1_TYPE * otherCert;
};

c_struct CMS_IssuerAndSerialNumber_st {
  X509_NAME * issuer;
  ASN1_INTEGER * serialNumber;
};

c_proto extern const ASN1_ITEM * CMS_IssuerAndSerialNumber_it(void);

c_proto BIO * ossl_cms_content_bio(CMS_ContentInfo * cms);

c_proto const CMS_CTX * ossl_cms_get0_cmsctx(const CMS_ContentInfo * cms);

c_proto OSSL_LIB_CTX * ossl_cms_ctx_get0_libctx(const CMS_CTX * ctx);

c_proto const char * ossl_cms_ctx_get0_propq(const CMS_CTX * ctx);

c_proto void ossl_cms_infos_set_cmsctx(CMS_ContentInfo * ci);

c_proto int ossl_cms_DataFinal(CMS_ContentInfo * cms, BIO * cmsbio, BIO * data, const unsigned char * precomp_md, unsigned int precomp_mdlen);

c_proto BIO * ossl_cms_DigestedData_init_bio(const CMS_ContentInfo * cms);

c_proto int ossl_cms_DigestedData_do_final(const CMS_ContentInfo * cms, BIO * chain, int verify);

c_proto BIO * ossl_cms_SignedData_init_bio(CMS_ContentInfo * cms);

c_proto int ossl_cms_SignedData_final(CMS_ContentInfo * cms, BIO * chain, BIO * data, const unsigned char * precomp_md, unsigned int precomp_mdlen);

c_proto BIO * ossl_cms_EncryptedData_init_bio(const CMS_ContentInfo * cms);

c_proto BIO * ossl_cms_EnvelopedData_init_bio(CMS_ContentInfo * cms);

c_proto int ossl_cms_EnvelopedData_final(CMS_ContentInfo * cms, BIO * chain);

c_proto BIO * ossl_cms_AuthEnvelopedData_init_bio(CMS_ContentInfo * cms);

c_proto int ossl_cms_AuthEnvelopedData_final(CMS_ContentInfo * cms, BIO * cmsbio);

c_proto void ossl_cms_RecipientInfos_set_cmsctx(CMS_ContentInfo * cms);

c_proto void ossl_cms_SignerInfos_set_cmsctx(CMS_ContentInfo * cms);

c_proto int ossl_cms_get1_certs_ex(CMS_ContentInfo * cms, struct stack_st_X509 * * certs);

c_proto int ossl_cms_get1_crls_ex(CMS_ContentInfo * cms, struct stack_st_X509_CRL * * crls);

c_proto extern const ASN1_ITEM * CMS_CertificateChoices_it(void);

c_proto extern const ASN1_ITEM * CMS_RevocationInfoChoice_it(void);

c_proto extern const ASN1_ITEM * CMS_SignedData_it(void);

c_proto static struct stack_st_CMS_CertificateChoices * * cms_get0_certificate_choices(CMS_ContentInfo * cms);

c_fn CMS_ContentInfo * CMS_ContentInfo_new(void) {
  return (CMS_ContentInfo *)ASN1_item_new((CMS_ContentInfo_it()));
}

c_fn void CMS_ContentInfo_free(CMS_ContentInfo * a) {
  ASN1_item_free((ASN1_VALUE *)a, (CMS_ContentInfo_it()));
}

c_fn int CMS_ContentInfo_print_ctx(BIO * out, const CMS_ContentInfo * x, int indent, const ASN1_PCTX * pctx) {
  return ASN1_item_print(out, (const ASN1_VALUE *)x, indent, (CMS_ContentInfo_it()), pctx);
}

c_fn CMS_ContentInfo * d2i_CMS_ContentInfo(CMS_ContentInfo * * a, const unsigned char * * in, long len) {
  CMS_ContentInfo * ci;
  const CMS_CTX * ctx = ossl_cms_get0_cmsctx(a == ((void *)0) ? ((void *)0) : *a);
  ci = (CMS_ContentInfo *)ASN1_item_d2i_ex((ASN1_VALUE * *)a, in, len, (CMS_ContentInfo_it()), ossl_cms_ctx_get0_libctx(ctx), ossl_cms_ctx_get0_propq(ctx));
  if (ci != ((void *)0)) {
    ERR_set_mark();
    ossl_cms_infos_set_cmsctx(ci);
    ERR_pop_to_mark();
  }
  return ci;
}

c_fn int i2d_CMS_ContentInfo(const CMS_ContentInfo * a, unsigned char * * out) {
  return ASN1_item_i2d((const ASN1_VALUE *)a, out, (CMS_ContentInfo_it()));
}

c_fn CMS_ContentInfo * CMS_ContentInfo_new_ex(OSSL_LIB_CTX * libctx, const char * propq) {
  CMS_ContentInfo * ci;
  ci = (CMS_ContentInfo *)ASN1_item_new_ex((CMS_ContentInfo_it()), libctx, propq);
  if (ci != ((void *)0)) {
    ci->ctx.libctx = libctx;
    ci->ctx.propq = ((void *)0);
    if (propq != ((void *)0)) {
      ci->ctx.propq = CRYPTO_strdup(propq, "crypto/cms/cms_lib.c", 64);
      if (ci->ctx.propq == ((void *)0)) {
        CMS_ContentInfo_free(ci);
        ci = ((void *)0);
      }
    }
  }
  return ci;
}

c_fn const CMS_CTX * ossl_cms_get0_cmsctx(const CMS_ContentInfo * cms) {
  return cms != ((void *)0) ? &cms->ctx : ((void *)0);
}

c_fn OSSL_LIB_CTX * ossl_cms_ctx_get0_libctx(const CMS_CTX * ctx) {
  return ctx != ((void *)0) ? ctx->libctx : ((void *)0);
}

c_fn const char * ossl_cms_ctx_get0_propq(const CMS_CTX * ctx) {
  return ctx != ((void *)0) ? ctx->propq : ((void *)0);
}

c_fn void ossl_cms_infos_set_cmsctx(CMS_ContentInfo * ci) {
  ossl_cms_SignerInfos_set_cmsctx(ci);
  ossl_cms_RecipientInfos_set_cmsctx(ci);
}

c_fn const ASN1_OBJECT * CMS_get0_type(const CMS_ContentInfo * cms) {
  return cms->contentType;
}

c_fn CMS_ContentInfo * ossl_cms_Data_create(OSSL_LIB_CTX * libctx, const char * propq) {
  CMS_ContentInfo * cms = CMS_ContentInfo_new_ex(libctx, propq);
  if (cms != ((void *)0)) {
    cms->contentType = OBJ_nid2obj(21);
    CMS_set_detached(cms, 0);
  }
  return cms;
}

c_fn BIO * ossl_cms_content_bio(CMS_ContentInfo * cms) {
  ASN1_OCTET_STRING * * pos = CMS_get0_content(cms);
  if (pos == ((void *)0))
    return ((void *)0);
  if (*pos == ((void *)0))
    return BIO_new(BIO_s_null());
  if (*pos == ((void *)0) || cms->contentIncomplete)
    return BIO_new(BIO_s_mem());
  return BIO_new_mem_buf((*pos)->data, (*pos)->length);
}

c_fn BIO * CMS_dataInit(CMS_ContentInfo * cms, BIO * icont) {
  BIO * cmsbio;
  BIO * cont;
  if (icont)
    cont = icont;
  else
    cont = ossl_cms_content_bio(cms);
  if (!cont) {
    (ERR_new(), ERR_set_debug("crypto/cms/cms_lib.c", 138, __func__), ERR_set_error)((46), (127), ((void *)0));
    return ((void *)0);
  }
  switch (OBJ_obj2nid(cms->contentType)) {
  case 21:
    return cont;
  case 22:
    cmsbio = ossl_cms_SignedData_init_bio(cms);
  break;
  case 25:
    cmsbio = ossl_cms_DigestedData_init_bio(cms);
  break;
  case 26:
    cmsbio = ossl_cms_EncryptedData_init_bio(cms);
  break;
  case 23:
    cmsbio = ossl_cms_EnvelopedData_init_bio(cms);
  break;
  case 1059:
    cmsbio = ossl_cms_AuthEnvelopedData_init_bio(cms);
  break;
  default:
    (ERR_new(), ERR_set_debug("crypto/cms/cms_lib.c", 172, __func__), ERR_set_error)((46), (156), ((void *)0));
  goto err;
  }
  if (cmsbio)
    return BIO_push(cmsbio, cont);
  err:
  if (!icont)
    BIO_free(cont);
  return ((void *)0);
}

c_fn int CMS_dataFinal(CMS_ContentInfo * cms, BIO * cmsbio) {
  return ossl_cms_DataFinal(cms, cmsbio, ((void *)0), ((void *)0), 0);
}

c_fn int CMS_dataFinal_ex(CMS_ContentInfo * cms, BIO * cmsbio, BIO * data) {
  return ossl_cms_DataFinal(cms, cmsbio, data, ((void *)0), 0);
}

c_fn int ossl_cms_DataFinal(CMS_ContentInfo * cms, BIO * cmsbio, BIO * data, const unsigned char * precomp_md, unsigned int precomp_mdlen) {
  ASN1_OCTET_STRING * * pos = CMS_get0_content(cms);
  if (pos == ((void *)0))
    return 0;
  if (*pos && cms->contentIncomplete) {
    BIO * mbio;
    unsigned char * cont;
    long contlen;
    mbio = BIO_find_type(cmsbio, (1 | 1024));
    if (!mbio) {
      (ERR_new(), ERR_set_debug("crypto/cms/cms_lib.c", 210, __func__), ERR_set_error)((46), (105), ((void *)0));
      return 0;
    }
    contlen = BIO_ctrl(mbio, 3, 0, (char *)(&cont));
    BIO_set_flags(mbio, 512);
    BIO_ctrl(mbio, 130, 0, ((void *)0));
    ASN1_STRING_set0(*pos, cont, contlen);
    cms->contentIncomplete = 0;
  }
  switch (OBJ_obj2nid(cms->contentType)) {
  case 21:
  case 26:
  case 786:
    return 1;
  case 23:
    return ossl_cms_EnvelopedData_final(cms, cmsbio);
  case 1059:
    return ossl_cms_AuthEnvelopedData_final(cms, cmsbio);
  case 22:
    return ossl_cms_SignedData_final(cms, cmsbio, data, precomp_md, precomp_mdlen);
  case 25:
    return ossl_cms_DigestedData_do_final(cms, cmsbio, 0);
  default:
    (ERR_new(), ERR_set_debug("crypto/cms/cms_lib.c", 243, __func__), ERR_set_error)((46), (156), ((void *)0));
  return 0;
  }
}

c_fn ASN1_OCTET_STRING * * CMS_get0_content(CMS_ContentInfo * cms) {
  switch (OBJ_obj2nid(cms->contentType)) {
  case 21:
    return &cms->d.data;
  case 22:
    return &cms->d.signedData->encapContentInfo->eContent;
  case 23:
    return &cms->d.envelopedData->encryptedContentInfo->encryptedContent;
  case 25:
    return &cms->d.digestedData->encapContentInfo->eContent;
  case 26:
    return &cms->d.encryptedData->encryptedContentInfo->encryptedContent;
  case 1059:
    return &cms->d.authEnvelopedData->authEncryptedContentInfo->encryptedContent;
  case 205:
    return &cms->d.authenticatedData->encapContentInfo->eContent;
  case 786:
    return &cms->d.compressedData->encapContentInfo->eContent;
  default:
    if (cms->d.other != ((void *)0) && cms->d.other->type == 4)
      return &cms->d.other->value.octet_string;
  (ERR_new(), ERR_set_debug("crypto/cms/cms_lib.c", 285, __func__), ERR_set_error)((46), (152), ((void *)0));
  return ((void *)0);
  }
}

c_fn static ASN1_OBJECT * * cms_get0_econtent_type(CMS_ContentInfo * cms) {
  switch (OBJ_obj2nid(cms->contentType)) {
  case 22:
    return &cms->d.signedData->encapContentInfo->eContentType;
  case 23:
    return &cms->d.envelopedData->encryptedContentInfo->contentType;
  case 25:
    return &cms->d.digestedData->encapContentInfo->eContentType;
  case 26:
    return &cms->d.encryptedData->encryptedContentInfo->contentType;
  case 1059:
    return &cms->d.authEnvelopedData->authEncryptedContentInfo->contentType;
  case 205:
    return &cms->d.authenticatedData->encapContentInfo->eContentType;
  case 786:
    return &cms->d.compressedData->encapContentInfo->eContentType;
  default:
    (ERR_new(), ERR_set_debug("crypto/cms/cms_lib.c", 321, __func__), ERR_set_error)((46), (152), ((void *)0));
  return ((void *)0);
  }
}

c_fn const ASN1_OBJECT * CMS_get0_eContentType(CMS_ContentInfo * cms) {
  ASN1_OBJECT * * petype;
  petype = cms_get0_econtent_type(cms);
  if (petype)
    return *petype;
  return ((void *)0);
}

c_fn int CMS_set1_eContentType(CMS_ContentInfo * cms, const ASN1_OBJECT * oid) {
  ASN1_OBJECT * * petype;
  ASN1_OBJECT * etype;
  petype = cms_get0_econtent_type(cms);
  if (petype == ((void *)0))
    return 0;
  if (oid == ((void *)0))
    return 1;
  etype = OBJ_dup(oid);
  if (etype == ((void *)0))
    return 0;
  ASN1_OBJECT_free(*petype);
  *petype = etype;
  return 1;
}

c_fn int CMS_is_detached(CMS_ContentInfo * cms) {
  ASN1_OCTET_STRING * * pos;
  pos = CMS_get0_content(cms);
  if (pos == ((void *)0))
    return -1;
  if (*pos != ((void *)0))
    return 0;
  return 1;
}

c_fn int CMS_set_detached(CMS_ContentInfo * cms, int detached) {
  ASN1_OCTET_STRING * * pos;
  pos = CMS_get0_content(cms);
  if (pos == ((void *)0))
    return 0;
  if (detached) {
    ASN1_OCTET_STRING_free(*pos);
    *pos = ((void *)0);
    cms->contentIncomplete = 0;
    return 1;
  }
  if (*pos == ((void *)0))
    *pos = ASN1_OCTET_STRING_new();
  if (*pos != ((void *)0)) {
    cms->contentIncomplete = 1;
    return 1;
  }
  (ERR_new(), ERR_set_debug("crypto/cms/cms_lib.c", 383, __func__), ERR_set_error)((46), ((13 | (2 << 18L))), ((void *)0));
  return 0;
}

c_fn BIO * ossl_cms_DigestAlgorithm_init_bio(X509_ALGOR * digestAlgorithm, const CMS_CTX * ctx) {
  BIO * mdbio = ((void *)0);
  const ASN1_OBJECT * digestoid;
  EVP_MD * digest = ((void *)0);
  char alg[50];
  size_t xof_len = 0;
  X509_ALGOR_get0(&digestoid, ((void *)0), ((void *)0), digestAlgorithm);
  OBJ_obj2txt(alg, (sizeof((alg))), digestoid, 0);
  digest = EVP_MD_fetch(ossl_cms_ctx_get0_libctx(ctx), alg, ossl_cms_ctx_get0_propq(ctx));
  if (digest == ((void *)0)) {
    (ERR_new(), ERR_set_debug("crypto/cms/cms_lib.c", 405, __func__), ERR_set_error)((46), (149), ((void *)0));
    goto err;
  }
  mdbio = BIO_new(BIO_f_md());
  if (mdbio == ((void *)0) || BIO_ctrl(mdbio, 111, 0, (void *)(digest)) <= 0) {
    (ERR_new(), ERR_set_debug("crypto/cms/cms_lib.c", 411, __func__), ERR_set_error)((46), (119), ((void *)0));
    goto err;
  }
  if (EVP_MD_xof(digest)) {
    if (EVP_MD_is_a(digest, "SHAKE128"))
      xof_len = 32;
    else
      if (EVP_MD_is_a(digest, "SHAKE256"))
        xof_len = 64;
    if (xof_len > 0) {
      EVP_MD_CTX * mdctx;
      OSSL_PARAM params[2];
      if (BIO_ctrl(mdbio, 120, 0, (&mdctx)) <= 0 || mdctx == ((void *)0))
        goto err;
      params[0] = OSSL_PARAM_construct_size_t(OSSL_DIGEST_PARAM_xoflen, &xof_len);
      params[1] = OSSL_PARAM_construct_end();
      if (!EVP_MD_CTX_set_params(mdctx, params))
        goto err;
    }
  }
  EVP_MD_free(digest);
  return mdbio;
  err:
  EVP_MD_free(digest);
  BIO_free(mdbio);
  return ((void *)0);
}

c_fn int ossl_cms_DigestAlgorithm_find_ctx(EVP_MD_CTX * mctx, BIO * chain, X509_ALGOR * mdalg) {
  int nid;
  const ASN1_OBJECT * mdoid;
  X509_ALGOR_get0(&mdoid, ((void *)0), ((void *)0), mdalg);
  nid = OBJ_obj2nid(mdoid);
  for (; ; ) {
    EVP_MD_CTX * mtmp;
    chain = BIO_find_type(chain, (8 | 512));
    if (chain == ((void *)0)) {
      (ERR_new(), ERR_set_debug("crypto/cms/cms_lib.c", 454, __func__), ERR_set_error)((46), (131), ((void *)0));
      return 0;
    }
    BIO_ctrl(chain, 120, 0, (&mtmp));
    if (EVP_MD_get_type(EVP_MD_CTX_get0_md(mtmp)) == nid || OBJ_sn2nid(EVP_MD_get0_name(EVP_MD_CTX_get0_md(mtmp))) == nid || EVP_MD_get_pkey_type(EVP_MD_CTX_get0_md(mtmp)) == nid)
      return EVP_MD_CTX_copy_ex(mctx, mtmp);
    chain = BIO_next(chain);
  }
}

c_fn static struct stack_st_CMS_CertificateChoices * * cms_get0_certificate_choices(CMS_ContentInfo * cms) {
  switch (OBJ_obj2nid(cms->contentType)) {
  case 22:
    return &cms->d.signedData->certificates;
  case 23:
    if (cms->d.envelopedData->originatorInfo == ((void *)0))
      return ((void *)0);
  return &cms->d.envelopedData->originatorInfo->certificates;
  case 1059:
    if (cms->d.authEnvelopedData->originatorInfo == ((void *)0))
      return ((void *)0);
  return &cms->d.authEnvelopedData->originatorInfo->certificates;
  default:
    (ERR_new(), ERR_set_debug("crypto/cms/cms_lib.c", 489, __func__), ERR_set_error)((46), (152), ((void *)0));
  return ((void *)0);
  }
}

c_fn CMS_CertificateChoices * CMS_add0_CertificateChoices(CMS_ContentInfo * cms) {
  struct stack_st_CMS_CertificateChoices * * pcerts;
  CMS_CertificateChoices * cch;
  pcerts = cms_get0_certificate_choices(cms);
  if (pcerts == ((void *)0))
    return ((void *)0);
  if (*pcerts == ((void *)0))
    *pcerts = sk_CMS_CertificateChoices_new_null();
  if (*pcerts == ((void *)0))
    return ((void *)0);
  cch = (CMS_CertificateChoices *)ASN1_item_new((CMS_CertificateChoices_it()));
  if (!cch)
    return ((void *)0);
  if (!sk_CMS_CertificateChoices_push(*pcerts, cch)) {
    ASN1_item_free(((void *)(1 ? cch : (CMS_CertificateChoices *)0)), (CMS_CertificateChoices_it()));
    return ((void *)0);
  }
  return cch;
}

c_fn int CMS_add0_cert(CMS_ContentInfo * cms, X509 * cert) {
  CMS_CertificateChoices * cch;
  struct stack_st_CMS_CertificateChoices * * pcerts;
  int i;
  pcerts = cms_get0_certificate_choices(cms);
  if (pcerts == ((void *)0))
    return 0;
  for (i = 0; i < sk_CMS_CertificateChoices_num(*pcerts); i++) {
    cch = sk_CMS_CertificateChoices_value(*pcerts, i);
    if (cch->type == 0) {
      if (X509_cmp(cch->d.certificate, cert) == 0) {
        X509_free(cert);
        return 1;
      }
    }
  }
  cch = CMS_add0_CertificateChoices(cms);
  if (!cch)
    return 0;
  cch->type = 0;
  cch->d.certificate = cert;
  return 1;
}

c_fn int CMS_add1_cert(CMS_ContentInfo * cms, X509 * cert) {
  if (!X509_up_ref(cert))
    return 0;
  if (CMS_add0_cert(cms, cert))
    return 1;
  X509_free(cert);
  return 0;
}

c_fn static struct stack_st_CMS_RevocationInfoChoice * * cms_get0_revocation_choices(CMS_ContentInfo * cms) {
  switch (OBJ_obj2nid(cms->contentType)) {
  case 22:
    return &cms->d.signedData->crls;
  case 23:
    if (cms->d.envelopedData->originatorInfo == ((void *)0))
      return ((void *)0);
  return &cms->d.envelopedData->originatorInfo->crls;
  case 1059:
    if (cms->d.authEnvelopedData->originatorInfo == ((void *)0))
      return ((void *)0);
  return &cms->d.authEnvelopedData->originatorInfo->crls;
  default:
    (ERR_new(), ERR_set_debug("crypto/cms/cms_lib.c", 572, __func__), ERR_set_error)((46), (152), ((void *)0));
  return ((void *)0);
  }
}

c_fn CMS_RevocationInfoChoice * CMS_add0_RevocationInfoChoice(CMS_ContentInfo * cms) {
  struct stack_st_CMS_RevocationInfoChoice * * pcrls;
  CMS_RevocationInfoChoice * rch;
  pcrls = cms_get0_revocation_choices(cms);
  if (pcrls == ((void *)0))
    return ((void *)0);
  if (*pcrls == ((void *)0))
    *pcrls = ((struct stack_st_CMS_RevocationInfoChoice *)OPENSSL_sk_set_thunks(OPENSSL_sk_set_copy_thunks(OPENSSL_sk_set_cmp_thunks(OPENSSL_sk_new_null(), sk_CMS_RevocationInfoChoice_cmpfunc_thunk), sk_CMS_RevocationInfoChoice_copyfunc_thunk), sk_CMS_RevocationInfoChoice_freefunc_thunk));
  if (*pcrls == ((void *)0))
    return ((void *)0);
  rch = (CMS_RevocationInfoChoice *)ASN1_item_new((CMS_RevocationInfoChoice_it()));
  if (rch == ((void *)0))
    return ((void *)0);
  if (!OPENSSL_sk_push(ossl_check_CMS_RevocationInfoChoice_sk_type(*pcrls), ossl_check_CMS_RevocationInfoChoice_type(rch))) {
    ASN1_item_free(((void *)(1 ? rch : (CMS_RevocationInfoChoice *)0)), (CMS_RevocationInfoChoice_it()));
    return ((void *)0);
  }
  return rch;
}

c_fn int CMS_add0_crl(CMS_ContentInfo * cms, X509_CRL * crl) {
  CMS_RevocationInfoChoice * rch = CMS_add0_RevocationInfoChoice(cms);
  if (rch == ((void *)0))
    return 0;
  rch->type = 0;
  rch->d.crl = crl;
  return 1;
}

c_fn int CMS_add1_crl(CMS_ContentInfo * cms, X509_CRL * crl) {
  if (!X509_CRL_up_ref(crl))
    return 0;
  if (CMS_add0_crl(cms, crl))
    return 1;
  X509_CRL_free(crl);
  return 0;
}

c_fn struct stack_st_X509 * CMS_get1_certs(CMS_ContentInfo * cms) {
  struct stack_st_X509 * certs = ((void *)0);
  if (!ossl_cms_get1_certs_ex(cms, &certs))
    return ((void *)0);
  if (OPENSSL_sk_num(ossl_check_const_X509_sk_type(certs)) == 0) {
    OPENSSL_sk_free(ossl_check_X509_sk_type(certs));
    return ((void *)0);
  }
  return certs;
}

c_fn int ossl_cms_get1_certs_ex(CMS_ContentInfo * cms, struct stack_st_X509 * * certs) {
  CMS_CertificateChoices * cch;
  struct stack_st_CMS_CertificateChoices * * pcerts;
  int i;
  int n;
  if (certs == ((void *)0))
    return 0;
  *certs = ((void *)0);
  pcerts = cms_get0_certificate_choices(cms);
  if (pcerts == ((void *)0))
    return 0;
  n = sk_CMS_CertificateChoices_num(*pcerts);
  if ((*certs = ((struct stack_st_X509 *)OPENSSL_sk_set_thunks(OPENSSL_sk_set_copy_thunks(OPENSSL_sk_set_cmp_thunks(OPENSSL_sk_new_reserve(ossl_check_X509_compfunc_type(((void *)0)), (n)), sk_X509_cmpfunc_thunk), sk_X509_copyfunc_thunk), sk_X509_freefunc_thunk))) == ((void *)0))
    return 0;
  for (i = 0; i < n; i++) {
    cch = sk_CMS_CertificateChoices_value(*pcerts, i);
    if (cch->type == 0) {
      if (!X509_add_cert(*certs, cch->d.certificate, 1)) {
        OSSL_STACK_OF_X509_free(*certs);
        *certs = ((void *)0);
        return 0;
      }
    }
  }
  return 1;
}

c_fn struct stack_st_X509_CRL * CMS_get1_crls(CMS_ContentInfo * cms) {
  struct stack_st_X509_CRL * crls = ((void *)0);
  if (!ossl_cms_get1_crls_ex(cms, &crls))
    return ((void *)0);
  if (OPENSSL_sk_num(ossl_check_const_X509_CRL_sk_type(crls)) == 0) {
    OPENSSL_sk_free(ossl_check_X509_CRL_sk_type(crls));
    return ((void *)0);
  }
  return crls;
}

c_fn int ossl_cms_get1_crls_ex(CMS_ContentInfo * cms, struct stack_st_X509_CRL * * crls) {
  struct stack_st_CMS_RevocationInfoChoice * * pcrls;
  CMS_RevocationInfoChoice * rch;
  int i;
  int n;
  if (crls == ((void *)0))
    return 0;
  *crls = ((void *)0);
  pcrls = cms_get0_revocation_choices(cms);
  if (pcrls == ((void *)0))
    return 0;
  n = OPENSSL_sk_num(ossl_check_const_CMS_RevocationInfoChoice_sk_type(*pcrls));
  if ((*crls = ((struct stack_st_X509_CRL *)OPENSSL_sk_set_thunks(OPENSSL_sk_set_copy_thunks(OPENSSL_sk_set_cmp_thunks(OPENSSL_sk_new_reserve(ossl_check_X509_CRL_compfunc_type(((void *)0)), (n)), sk_X509_CRL_cmpfunc_thunk), sk_X509_CRL_copyfunc_thunk), sk_X509_CRL_freefunc_thunk))) == ((void *)0))
    return 0;
  for (i = 0; i < n; i++) {
    rch = ((CMS_RevocationInfoChoice *)OPENSSL_sk_value(ossl_check_const_CMS_RevocationInfoChoice_sk_type(*pcrls), (i)));
    if (rch->type == 0) {
      if (!X509_CRL_up_ref(rch->d.crl) || !__builtin_expect(!!((OPENSSL_sk_push(ossl_check_X509_CRL_sk_type(*crls), ossl_check_X509_CRL_type(rch->d.crl))) != 0), 1)) {
        OPENSSL_sk_pop_free(ossl_check_X509_CRL_sk_type(*crls), ossl_check_X509_CRL_freefunc_type(X509_CRL_free));
        *crls = ((void *)0);
        return 0;
      }
    }
  }
  return 1;
}

c_fn int ossl_cms_ias_cert_cmp(CMS_IssuerAndSerialNumber * ias, X509 * cert) {
  int ret;
  ret = X509_NAME_cmp(ias->issuer, X509_get_issuer_name(cert));
  if (ret)
    return ret;
  return ASN1_INTEGER_cmp(ias->serialNumber, X509_get0_serialNumber(cert));
}

c_fn int ossl_cms_keyid_cert_cmp(ASN1_OCTET_STRING * keyid, X509 * cert) {
  const ASN1_OCTET_STRING * cert_keyid = X509_get0_subject_key_id(cert);
  if (cert_keyid == ((void *)0))
    return -1;
  return ASN1_OCTET_STRING_cmp(keyid, cert_keyid);
}

c_fn int ossl_cms_set1_ias(CMS_IssuerAndSerialNumber * * pias, X509 * cert) {
  CMS_IssuerAndSerialNumber * ias;
  ias = (CMS_IssuerAndSerialNumber *)ASN1_item_new((CMS_IssuerAndSerialNumber_it()));
  if (!ias) {
    (ERR_new(), ERR_set_debug("crypto/cms/cms_lib.c", 734, __func__), ERR_set_error)((46), ((13 | (2 << 18L))), ((void *)0));
    goto err;
  }
  if (!X509_NAME_set(&ias->issuer, X509_get_issuer_name(cert))) {
    (ERR_new(), ERR_set_debug("crypto/cms/cms_lib.c", 738, __func__), ERR_set_error)((46), ((11 | (2 << 18L))), ((void *)0));
    goto err;
  }
  if (!ASN1_STRING_copy(ias->serialNumber, X509_get0_serialNumber(cert))) {
    (ERR_new(), ERR_set_debug("crypto/cms/cms_lib.c", 742, __func__), ERR_set_error)((46), ((13 | (2 << 18L))), ((void *)0));
    goto err;
  }
  ASN1_item_free(((void *)(1 ? *pias : (CMS_IssuerAndSerialNumber *)0)), (CMS_IssuerAndSerialNumber_it()));
  *pias = ias;
  return 1;
  err:
  ASN1_item_free(((void *)(1 ? ias : (CMS_IssuerAndSerialNumber *)0)), (CMS_IssuerAndSerialNumber_it()));
  return 0;
}

c_fn int ossl_cms_set1_keyid(ASN1_OCTET_STRING * * pkeyid, X509 * cert) {
  ASN1_OCTET_STRING * keyid = ((void *)0);
  const ASN1_OCTET_STRING * cert_keyid;
  cert_keyid = X509_get0_subject_key_id(cert);
  if (cert_keyid == ((void *)0)) {
    (ERR_new(), ERR_set_debug("crypto/cms/cms_lib.c", 759, __func__), ERR_set_error)((46), (160), ((void *)0));
    return 0;
  }
  keyid = ASN1_STRING_dup(cert_keyid);
  if (!keyid) {
    (ERR_new(), ERR_set_debug("crypto/cms/cms_lib.c", 764, __func__), ERR_set_error)((46), ((13 | (2 << 18L))), ((void *)0));
    return 0;
  }
  ASN1_OCTET_STRING_free(*pkeyid);
  *pkeyid = keyid;
  return 1;
}

c_fn CMS_EnvelopedData * ossl_cms_sign_encrypt(BIO * data, X509 * sign_cert, struct stack_st_X509 * certs, EVP_PKEY * sign_key, unsigned int sign_flags, struct stack_st_X509 * enc_recip, const EVP_CIPHER * cipher, unsigned int enc_flags, OSSL_LIB_CTX * libctx, const char * propq) {
  CMS_EnvelopedData * evd = ((void *)0);
  BIO * privbio = ((void *)0);
  BIO * signbio = ((void *)0);
  CMS_ContentInfo * signcms = ((void *)0);
  CMS_ContentInfo * evpcms = ((void *)0);
  if (data == ((void *)0) || sign_key == ((void *)0) || sign_cert == ((void *)0) || enc_recip == ((void *)0)) {
    (ERR_new(), ERR_set_debug("crypto/cms/cms_lib.c", 783, __func__), ERR_set_error)((46), ((258 | ((1 << 18L) | (2 << 18L)))), ((void *)0));
    return ((void *)0);
  }
  signcms = CMS_sign_ex(sign_cert, sign_key, certs, data, sign_flags, libctx, propq);
  if (signcms == ((void *)0))
    goto err;
  signbio = BIO_new(BIO_s_mem());
  if (signbio == ((void *)0) || ASN1_item_i2d_bio((CMS_SignedData_it()), signbio, signcms->d.signedData) <= 0)
    goto err;
  evpcms = CMS_encrypt_ex(enc_recip, signbio, cipher, enc_flags, libctx, propq);
  if (evpcms == ((void *)0))
    goto err;
  evd = CMS_EnvelopedData_dup(evpcms->d.envelopedData);
  err:
  BIO_free(privbio);
  BIO_free(signbio);
  CMS_ContentInfo_free(signcms);
  CMS_ContentInfo_free(evpcms);
  return evd;
}

c_tu_end sourceTU

end OpenSSL.CryptoCms.CmsLib
