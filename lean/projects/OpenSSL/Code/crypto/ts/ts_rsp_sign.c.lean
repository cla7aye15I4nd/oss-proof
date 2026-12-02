import C99.DSL

set_option maxRecDepth 2000000
set_option maxHeartbeats 0

namespace OpenSSL.CryptoTs.TsRspSign

open C99

c_tu_begin sourceTU "crypto/ts/ts_rsp_sign.c"


c_typedef unsigned long size_t;

c_typedef unsigned char __uint8_t;

c_typedef unsigned long __uint64_t;

c_typedef long __time_t;

c_typedef long __suseconds_t;

c_pp "extern int snprintf(char *restrict, size_t, const char *restrict, ...) __attribute__((nothrow));"
c_proto extern int snprintf(char * __s, size_t __maxlen, const char * __format, ...);

c_typedef __uint8_t uint8_t;

c_typedef __uint64_t uint64_t;

c_typedef __time_t time_t;

c_struct timeval {
  __time_t tv_sec;
  __suseconds_t tv_usec;
};

c_struct tm {
  int tm_sec;
  int tm_min;
  int tm_hour;
  int tm_mday;
  int tm_mon;
  int tm_year;
  int tm_wday;
  int tm_yday;
  int tm_isdst;
  long tm_gmtoff;
  const char * tm_zone;
};

c_fwd struct stack_st;

c_typedef struct stack_st OPENSSL_STACK;

c_typedef int (*OPENSSL_sk_compfunc)(const void *, const void *);

c_typedef void (*OPENSSL_sk_freefunc)(void *);

c_typedef void (*OPENSSL_sk_freefunc_thunk)(OPENSSL_sk_freefunc, void *);

c_typedef void * (*OPENSSL_sk_copyfunc)(const void *);

c_typedef void * (*OPENSSL_sk_copyfunc_thunk)(OPENSSL_sk_copyfunc, const void *);

c_proto int OPENSSL_sk_num(const OPENSSL_STACK * arg0);

c_proto void * OPENSSL_sk_value(const OPENSSL_STACK * arg0, int arg1);

c_proto void * OPENSSL_sk_set(OPENSSL_STACK * st, int i, const void * data);

c_proto OPENSSL_STACK * OPENSSL_sk_new(OPENSSL_sk_compfunc cmp);

c_proto OPENSSL_STACK * OPENSSL_sk_new_null(void);

c_proto OPENSSL_STACK * OPENSSL_sk_new_reserve(OPENSSL_sk_compfunc c, int n);

c_proto OPENSSL_STACK * OPENSSL_sk_set_thunks(OPENSSL_STACK * st, OPENSSL_sk_freefunc_thunk f_thunk);

c_typedef int (*c2lean_fp_1)(const void *, const void *);

c_proto OPENSSL_STACK * OPENSSL_sk_set_cmp_thunks(OPENSSL_STACK * st, int (*c_thunk)(c2lean_fp_1, const void *, const void *));

c_proto OPENSSL_STACK * OPENSSL_sk_set_copy_thunks(OPENSSL_STACK * st, OPENSSL_sk_copyfunc_thunk cp_thunk);

c_proto int OPENSSL_sk_reserve(OPENSSL_STACK * st, int n);

c_proto void OPENSSL_sk_free(OPENSSL_STACK * arg0);

c_proto void OPENSSL_sk_pop_free(OPENSSL_STACK * st, OPENSSL_sk_freefunc func);

c_proto OPENSSL_STACK * OPENSSL_sk_deep_copy(const OPENSSL_STACK * arg0, OPENSSL_sk_copyfunc c, OPENSSL_sk_freefunc f);

c_proto int OPENSSL_sk_insert(OPENSSL_STACK * sk, const void * data, int where);

c_proto void * OPENSSL_sk_delete(OPENSSL_STACK * st, int loc);

c_proto void * OPENSSL_sk_delete_ptr(OPENSSL_STACK * st, const void * p);

c_proto int OPENSSL_sk_find(const OPENSSL_STACK * st, const void * data);

c_proto int OPENSSL_sk_find_ex(const OPENSSL_STACK * st, const void * data);

c_proto int OPENSSL_sk_find_all(const OPENSSL_STACK * st, const void * data, int * pnum);

c_proto int OPENSSL_sk_push(OPENSSL_STACK * st, const void * data);

c_proto int OPENSSL_sk_unshift(OPENSSL_STACK * st, const void * data);

c_proto void * OPENSSL_sk_shift(OPENSSL_STACK * st);

c_proto void * OPENSSL_sk_pop(OPENSSL_STACK * st);

c_proto void OPENSSL_sk_zero(OPENSSL_STACK * st);

c_proto OPENSSL_sk_compfunc OPENSSL_sk_set_cmp_func(OPENSSL_STACK * sk, OPENSSL_sk_compfunc cmp);

c_proto OPENSSL_STACK * OPENSSL_sk_dup(const OPENSSL_STACK * st);

c_proto void OPENSSL_sk_sort(OPENSSL_STACK * st);

c_proto int OPENSSL_sk_is_sorted(const OPENSSL_STACK * st);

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

c_fwd struct bio_st;

c_typedef struct bio_st BIO;

c_fwd struct evp_cipher_st;

c_typedef struct evp_cipher_st EVP_CIPHER;

c_fwd struct evp_md_st;

c_typedef struct evp_md_st EVP_MD;

c_fwd struct evp_pkey_st;

c_typedef struct evp_pkey_st EVP_PKEY;

c_fwd struct x509_st;

c_typedef struct x509_st X509;

c_fwd struct X509_algor_st;

c_typedef struct X509_algor_st X509_ALGOR;

c_fwd struct X509_name_st;

c_typedef struct X509_name_st X509_NAME;

c_fwd struct ossl_lib_ctx_st;

c_typedef struct ossl_lib_ctx_st OSSL_LIB_CTX;

c_pp "void * CRYPTO_malloc(size_t, const char *, int) __attribute__((malloc));"
c_proto void * CRYPTO_malloc(size_t num, const char * file, int line);

c_pp "void * CRYPTO_zalloc(size_t, const char *, int) __attribute__((malloc));"
c_proto void * CRYPTO_zalloc(size_t num, const char * file, int line);

c_proto char * CRYPTO_strdup(const char * str, const char * file, int line);

c_proto void CRYPTO_free(void * ptr, const char * file, int line);

c_proto struct tm * OPENSSL_gmtime(const time_t * timer, struct tm * result);

c_proto void BIO_free_all(BIO * a);

c_fwd struct stack_st_X509_ALGOR;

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

c_proto extern ASN1_TYPE * ASN1_TYPE_new(void);

c_proto int ASN1_TYPE_get(const ASN1_TYPE * a);

c_proto void ASN1_TYPE_set(ASN1_TYPE * a, int type, void * value);

c_fwd struct stack_st_ASN1_OBJECT;

c_typedef void (*sk_ASN1_OBJECT_freefunc)(ASN1_OBJECT *);

c_typedef ASN1_OBJECT * (*sk_ASN1_OBJECT_copyfunc)(const ASN1_OBJECT *);

c_fn static inline void sk_ASN1_OBJECT_freefunc_thunk(OPENSSL_sk_freefunc freefunc_arg, void * ptr) {
  sk_ASN1_OBJECT_freefunc freefunc = (sk_ASN1_OBJECT_freefunc)freefunc_arg;
  freefunc((ASN1_OBJECT *)ptr);
}

c_fn static inline void * sk_ASN1_OBJECT_copyfunc_thunk(OPENSSL_sk_copyfunc copyfunc_arg, const void * ptr) {
  sk_ASN1_OBJECT_copyfunc copyfunc = (sk_ASN1_OBJECT_copyfunc)copyfunc_arg;
  return (void *)copyfunc((const ASN1_OBJECT *)ptr);
}

c_fn static inline int sk_ASN1_OBJECT_cmpfunc_thunk(int (*cmp)(const void *, const void *), const void * a, const void * b) {
  int (*realcmp)(const ASN1_OBJECT *const *, const ASN1_OBJECT *const *) = (int (*)(const ASN1_OBJECT *const *, const ASN1_OBJECT *const *))(cmp);
  const ASN1_OBJECT *const * at = (const ASN1_OBJECT *const *)a;
  const ASN1_OBJECT *const * bt = (const ASN1_OBJECT *const *)b;
  return realcmp(at, bt);
}

c_pp "__attribute__((unused))"
c_fn static inline ASN1_OBJECT * ossl_check_ASN1_OBJECT_type(ASN1_OBJECT * ptr) {
  return ptr;
}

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

c_proto ASN1_STRING * ASN1_STRING_new(void);

c_proto void ASN1_STRING_free(ASN1_STRING * a);

c_proto size_t ASN1_STRING_get_length(const ASN1_STRING * x);

c_proto extern ASN1_BIT_STRING * ASN1_BIT_STRING_new(void);

c_proto int ASN1_BIT_STRING_set_bit(ASN1_BIT_STRING * a, int n, int value);

c_proto extern ASN1_INTEGER * ASN1_INTEGER_new(void);

c_proto extern void ASN1_INTEGER_free(ASN1_INTEGER * a);

c_proto int ASN1_GENERALIZEDTIME_set_string(ASN1_GENERALIZEDTIME * s, const char * str);

c_proto extern ASN1_OCTET_STRING * ASN1_OCTET_STRING_new(void);

c_proto extern void ASN1_OCTET_STRING_free(ASN1_OCTET_STRING * a);

c_fwd struct stack_st_ASN1_UTF8STRING;

c_typedef void (*sk_ASN1_UTF8STRING_freefunc)(ASN1_UTF8STRING *);

c_typedef ASN1_UTF8STRING * (*sk_ASN1_UTF8STRING_copyfunc)(const ASN1_UTF8STRING *);

c_fn static inline void sk_ASN1_UTF8STRING_freefunc_thunk(OPENSSL_sk_freefunc freefunc_arg, void * ptr) {
  sk_ASN1_UTF8STRING_freefunc freefunc = (sk_ASN1_UTF8STRING_freefunc)freefunc_arg;
  freefunc((ASN1_UTF8STRING *)ptr);
}

c_fn static inline void * sk_ASN1_UTF8STRING_copyfunc_thunk(OPENSSL_sk_copyfunc copyfunc_arg, const void * ptr) {
  sk_ASN1_UTF8STRING_copyfunc copyfunc = (sk_ASN1_UTF8STRING_copyfunc)copyfunc_arg;
  return (void *)copyfunc((const ASN1_UTF8STRING *)ptr);
}

c_fn static inline int sk_ASN1_UTF8STRING_cmpfunc_thunk(int (*cmp)(const void *, const void *), const void * a, const void * b) {
  int (*realcmp)(const ASN1_UTF8STRING *const *, const ASN1_UTF8STRING *const *) = (int (*)(const ASN1_UTF8STRING *const *, const ASN1_UTF8STRING *const *))(cmp);
  const ASN1_UTF8STRING *const * at = (const ASN1_UTF8STRING *const *)a;
  const ASN1_UTF8STRING *const * bt = (const ASN1_UTF8STRING *const *)b;
  return realcmp(at, bt);
}

c_pp "__attribute__((unused))"
c_fn static inline ASN1_UTF8STRING * ossl_check_ASN1_UTF8STRING_type(ASN1_UTF8STRING * ptr) {
  return ptr;
}

c_pp "__attribute__((unused))"
c_fn static inline OPENSSL_STACK * ossl_check_ASN1_UTF8STRING_sk_type(struct stack_st_ASN1_UTF8STRING * sk) {
  return (OPENSSL_STACK *)sk;
}

c_proto extern ASN1_UTF8STRING * ASN1_UTF8STRING_new(void);

c_proto extern void ASN1_UTF8STRING_free(ASN1_UTF8STRING * a);

c_proto extern ASN1_GENERALIZEDTIME * ASN1_GENERALIZEDTIME_new(void);

c_proto extern void ASN1_GENERALIZEDTIME_free(ASN1_GENERALIZEDTIME * a);

c_proto int ASN1_INTEGER_set(ASN1_INTEGER * a, long v);

c_proto long ASN1_INTEGER_get(const ASN1_INTEGER * a);

c_proto extern ASN1_OBJECT * OBJ_dup(const ASN1_OBJECT * a);

c_proto ASN1_OBJECT * OBJ_nid2obj(int n);

c_proto int OBJ_obj2txt(char * buf, int buf_len, const ASN1_OBJECT * a, int no_name);

c_proto int OBJ_cmp(const ASN1_OBJECT * a, const ASN1_OBJECT * b);

c_pp "extern unsigned long strlen(const char *) __attribute__((nothrow, pure, nonnull(1)));"
c_proto extern unsigned long strlen(const char * __s);

c_proto const char * EVP_MD_get0_name(const EVP_MD * md);

c_proto int EVP_MD_is_a(const EVP_MD * md, const char * name);

c_proto const OSSL_PROVIDER * EVP_MD_get0_provider(const EVP_MD * md);

c_proto int EVP_MD_get_size(const EVP_MD * md);

c_proto EVP_MD * EVP_MD_fetch(OSSL_LIB_CTX * ctx, const char * algorithm, const char * properties);

c_proto void EVP_MD_free(EVP_MD * md);

c_proto int EVP_PKEY_up_ref(EVP_PKEY * pkey);

c_proto void EVP_PKEY_free(EVP_PKEY * pkey);

c_fwd struct stack_st_X509;

c_pp "__attribute__((unused))"
c_fn static inline const OPENSSL_STACK * ossl_check_const_X509_sk_type(const struct stack_st_X509 * sk) {
  return (const OPENSSL_STACK *)sk;
}

c_fwd struct stack_st_X509_CRL;

c_struct X509_algor_st {
  ASN1_OBJECT * algorithm;
  ASN1_TYPE * parameter;
};

c_fwd struct X509_extension_st;

c_typedef struct X509_extension_st X509_EXTENSION;

c_fwd struct stack_st_X509_EXTENSION;

c_pp "__attribute__((unused))"
c_fn static inline const OPENSSL_STACK * ossl_check_const_X509_EXTENSION_sk_type(const struct stack_st_X509_EXTENSION * sk) {
  return (const OPENSSL_STACK *)sk;
}

c_fwd struct stack_st_X509_ATTRIBUTE;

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

c_struct pkcs7_signer_info_st {
  ASN1_INTEGER * version;
  PKCS7_ISSUER_AND_SERIAL * issuer_and_serial;
  X509_ALGOR * digest_alg;
  struct stack_st_X509_ATTRIBUTE * auth_attr;
  X509_ALGOR * digest_enc_alg;
  ASN1_OCTET_STRING * enc_digest;
  struct stack_st_X509_ATTRIBUTE * unauth_attr;
  EVP_PKEY * pkey;
  const PKCS7_CTX * ctx;
};

c_typedef struct pkcs7_signer_info_st PKCS7_SIGNER_INFO;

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

c_proto extern PKCS7 * PKCS7_new(void);

c_proto extern void PKCS7_free(PKCS7 * a);

c_proto PKCS7 * PKCS7_new_ex(OSSL_LIB_CTX * libctx, const char * propq);

c_proto int PKCS7_set_type(PKCS7 * p7, int type);

c_proto int PKCS7_set_content(PKCS7 * p7, PKCS7 * p7_data);

c_proto int PKCS7_add_certificate(PKCS7 * p7, X509 * cert);

c_proto BIO * PKCS7_dataInit(PKCS7 * p7, BIO * bio);

c_proto int PKCS7_dataFinal(PKCS7 * p7, BIO * bio);

c_proto PKCS7_SIGNER_INFO * PKCS7_add_signature(PKCS7 * p7, X509 * x509, EVP_PKEY * pkey, const EVP_MD * dgst);

c_proto int PKCS7_add_signed_attribute(PKCS7_SIGNER_INFO * p7si, int nid, int type, void * data);

c_proto extern X509_NAME * X509_NAME_dup(const X509_NAME * a);

c_proto extern void X509_free(X509 * a);

c_proto const X509_NAME * X509_get_subject_name(const X509 * a);

c_proto int X509_up_ref(X509 * x);

c_proto int X509_check_private_key(const X509 * cert, const EVP_PKEY * pkey);

c_proto void OSSL_STACK_OF_X509_free(struct stack_st_X509 * certs);

c_proto struct stack_st_X509 * X509_chain_up_ref(struct stack_st_X509 * chain);

c_fwd struct ESS_signing_cert;

c_typedef struct ESS_signing_cert ESS_SIGNING_CERT;

c_fwd struct stack_st_ESS_CERT_ID;

c_fwd struct ESS_signing_cert_v2_st;

c_typedef struct ESS_signing_cert_v2_st ESS_SIGNING_CERT_V2;

c_fwd struct stack_st_ESS_CERT_ID_V2;

c_proto extern void ESS_SIGNING_CERT_free(ESS_SIGNING_CERT * a);

c_proto extern int i2d_ESS_SIGNING_CERT(const ESS_SIGNING_CERT * a, unsigned char * * out);

c_proto extern void ESS_SIGNING_CERT_V2_free(ESS_SIGNING_CERT_V2 * a);

c_proto extern int i2d_ESS_SIGNING_CERT_V2(const ESS_SIGNING_CERT_V2 * a, unsigned char * * out);

c_proto ESS_SIGNING_CERT * OSSL_ESS_signing_cert_new_init(const X509 * signcert, const struct stack_st_X509 * certs, int set_issuer_serial);

c_proto ESS_SIGNING_CERT_V2 * OSSL_ESS_signing_cert_v2_new_init(const EVP_MD * hash_alg, const X509 * signcert, const struct stack_st_X509 * certs, int set_issuer_serial);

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

c_fwd struct stack_st_POLICYINFO;

c_proto extern GENERAL_NAME * GENERAL_NAME_new(void);

c_proto extern void GENERAL_NAME_free(GENERAL_NAME * a);

c_proto int X509_check_purpose(const X509 * x, int id, int ca);

c_fwd struct TS_msg_imprint_st;

c_typedef struct TS_msg_imprint_st TS_MSG_IMPRINT;

c_fwd struct TS_req_st;

c_typedef struct TS_req_st TS_REQ;

c_fwd struct TS_accuracy_st;

c_typedef struct TS_accuracy_st TS_ACCURACY;

c_fwd struct TS_tst_info_st;

c_typedef struct TS_tst_info_st TS_TST_INFO;

c_fwd struct TS_status_info_st;

c_typedef struct TS_status_info_st TS_STATUS_INFO;

c_fwd struct TS_resp_st;

c_typedef struct TS_resp_st TS_RESP;

c_proto extern void TS_REQ_free(TS_REQ * a);

c_proto TS_REQ * d2i_TS_REQ_bio(BIO * fp, TS_REQ * * a);

c_proto extern TS_RESP * TS_RESP_new(void);

c_proto extern void TS_RESP_free(TS_RESP * a);

c_proto extern TS_STATUS_INFO * TS_STATUS_INFO_new(void);

c_proto extern void TS_STATUS_INFO_free(TS_STATUS_INFO * a);

c_proto extern TS_TST_INFO * TS_TST_INFO_new(void);

c_proto extern void TS_TST_INFO_free(TS_TST_INFO * a);

c_proto int i2d_TS_TST_INFO_bio(BIO * bio, const TS_TST_INFO * a);

c_proto extern TS_ACCURACY * TS_ACCURACY_new(void);

c_proto extern void TS_ACCURACY_free(TS_ACCURACY * a);

c_proto long TS_REQ_get_version(const TS_REQ * a);

c_proto int TS_RESP_set_status_info(TS_RESP * a, TS_STATUS_INFO * info);

c_proto void TS_RESP_set_tst_info(TS_RESP * a, PKCS7 * p7, TS_TST_INFO * tst_info);

c_proto int TS_TST_INFO_set_version(TS_TST_INFO * a, long version);

c_proto int TS_TST_INFO_set_policy_id(TS_TST_INFO * a, ASN1_OBJECT * policy_id);

c_proto int TS_TST_INFO_set_msg_imprint(TS_TST_INFO * a, TS_MSG_IMPRINT * msg_imprint);

c_proto int TS_TST_INFO_set_serial(TS_TST_INFO * a, const ASN1_INTEGER * serial);

c_proto int TS_TST_INFO_set_time(TS_TST_INFO * a, const ASN1_GENERALIZEDTIME * gtime);

c_proto int TS_TST_INFO_set_accuracy(TS_TST_INFO * a, TS_ACCURACY * accuracy);

c_proto int TS_ACCURACY_set_seconds(TS_ACCURACY * a, const ASN1_INTEGER * seconds);

c_proto int TS_ACCURACY_set_millis(TS_ACCURACY * a, const ASN1_INTEGER * millis);

c_proto int TS_ACCURACY_set_micros(TS_ACCURACY * a, const ASN1_INTEGER * micros);

c_proto int TS_TST_INFO_set_ordering(TS_TST_INFO * a, int ordering);

c_proto int TS_TST_INFO_set_nonce(TS_TST_INFO * a, const ASN1_INTEGER * nonce);

c_proto int TS_TST_INFO_set_tsa(TS_TST_INFO * a, GENERAL_NAME * tsa);

c_fwd struct TS_resp_ctx;

c_typedef ASN1_INTEGER * (*TS_serial_cb)(struct TS_resp_ctx *, void *);

c_typedef int (*TS_time_cb)(struct TS_resp_ctx *, void *, long *, long *);

c_typedef int (*TS_extension_cb)(struct TS_resp_ctx *, X509_EXTENSION *, void *);

c_typedef struct TS_resp_ctx TS_RESP_CTX;

c_proto TS_RESP_CTX * TS_RESP_CTX_new_ex(OSSL_LIB_CTX * libctx, const char * propq);

c_proto int TS_RESP_CTX_set_status_info(TS_RESP_CTX * ctx, int status, const char * text);

c_proto int TS_RESP_CTX_set_status_info_cond(TS_RESP_CTX * ctx, int status, const char * text);

c_proto int TS_RESP_CTX_add_failure_info(TS_RESP_CTX * ctx, int failure);

c_proto void ERR_new(void);

c_proto void ERR_set_debug(const char * file, int line, const char * func);

c_proto void ERR_set_error(int lib, int reason, const char * fmt, ...);

c_typedef struct {
  uint64_t t;
} OSSL_TIME;

c_pp "__attribute__((unused))"
c_fn static inline uint64_t safe_add_time(uint64_t a, uint64_t b, int * err) {
  uint64_t r;
  if (!__builtin_add_overflow(a, b, &r))
    return r;
  *err |= 1;
  return a + b;
}

c_pp "__attribute__((unused))"
c_fn static inline OSSL_TIME ossl_ticks2time(uint64_t ticks) {
  OSSL_TIME r;
  r.t = ticks;
  return r;
}

c_proto OSSL_TIME ossl_time_now(void);

c_pp "__attribute__((unused))"
c_fn static inline OSSL_TIME ossl_time_zero(void) {
  return ossl_ticks2time(0);
}

c_pp "__attribute__((unused))"
c_fn static inline OSSL_TIME ossl_time_infinite(void) {
  return ossl_ticks2time(~(uint64_t)0);
}

c_pp "__attribute__((unused))"
c_fn static inline struct timeval ossl_time_to_timeval(OSSL_TIME t) {
  struct timeval tv;
  int err = 0;
  t.t = safe_add_time(t.t, ((((uint64_t)1000000000) / 1000) / 1000) - 1, &err);
  if (err)
    t = ossl_time_infinite();
  tv.tv_sec = (time_t)(t.t / ((uint64_t)1000000000));
  tv.tv_usec = (t.t % ((uint64_t)1000000000)) / ((((uint64_t)1000000000) / 1000) / 1000);
  return tv;
}

c_pp "__attribute__((unused))"
c_fn static inline int ossl_time_compare(OSSL_TIME a, OSSL_TIME b) {
  if (a.t > b.t)
    return 1;
  if (a.t < b.t)
    return -1;
  return 0;
}

c_pp "__attribute__((unused))"
c_fn static inline int ossl_time_is_zero(OSSL_TIME t) {
  return ossl_time_compare(t, ossl_time_zero()) == 0;
}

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

c_proto int ossl_asn1_string_set1_data(ASN1_STRING * str, const uint8_t * data, size_t len);

c_proto int ossl_asn1_string_set1_string(ASN1_STRING * str, const char * c_string);

c_struct ESS_signing_cert {
  struct stack_st_ESS_CERT_ID * cert_ids;
  struct stack_st_POLICYINFO * policy_info;
};

c_struct ESS_signing_cert_v2_st {
  struct stack_st_ESS_CERT_ID_V2 * cert_ids;
  struct stack_st_POLICYINFO * policy_info;
};

c_struct TS_msg_imprint_st {
  X509_ALGOR * hash_algo;
  ASN1_OCTET_STRING * hashed_msg;
};

c_struct TS_resp_st {
  TS_STATUS_INFO * status_info;
  PKCS7 * token;
  TS_TST_INFO * tst_info;
};

c_struct TS_req_st {
  ASN1_INTEGER * version;
  TS_MSG_IMPRINT * msg_imprint;
  ASN1_OBJECT * policy_id;
  ASN1_INTEGER * nonce;
  ASN1_BOOLEAN cert_req;
  struct stack_st_X509_EXTENSION * extensions;
};

c_struct TS_accuracy_st {
  ASN1_INTEGER * seconds;
  ASN1_INTEGER * millis;
  ASN1_INTEGER * micros;
};

c_struct TS_tst_info_st {
  ASN1_INTEGER * version;
  ASN1_OBJECT * policy_id;
  TS_MSG_IMPRINT * msg_imprint;
  ASN1_INTEGER * serial;
  ASN1_GENERALIZEDTIME * time;
  TS_ACCURACY * accuracy;
  ASN1_BOOLEAN ordering;
  ASN1_INTEGER * nonce;
  GENERAL_NAME * tsa;
  struct stack_st_X509_EXTENSION * extensions;
};

c_struct TS_status_info_st {
  ASN1_INTEGER * status;
  struct stack_st_ASN1_UTF8STRING * text;
  ASN1_BIT_STRING * failure_info;
};

c_fwd struct stack_st_EVP_MD;

c_struct TS_resp_ctx {
  X509 * signer_cert;
  EVP_PKEY * signer_key;
  const EVP_MD * signer_md;
  const EVP_MD * ess_cert_id_digest;
  struct stack_st_X509 * certs;
  struct stack_st_ASN1_OBJECT * policies;
  ASN1_OBJECT * default_policy;
  struct stack_st_EVP_MD * mds;
  ASN1_INTEGER * seconds;
  ASN1_INTEGER * millis;
  ASN1_INTEGER * micros;
  unsigned int clock_precision_digits;
  unsigned int flags;
  TS_serial_cb serial_cb;
  void * serial_cb_data;
  TS_time_cb time_cb;
  void * time_cb_data;
  TS_extension_cb extension_cb;
  void * extension_cb_data;
  TS_REQ * request;
  TS_RESP * response;
  TS_TST_INFO * tst_info;
  OSSL_LIB_CTX * libctx;
  char * propq;
};

c_fwd struct stack_st_EVP_MD;

c_typedef int (*sk_EVP_MD_compfunc)(const EVP_MD *const *, const EVP_MD *const *);

c_typedef void (*sk_EVP_MD_freefunc)(EVP_MD *);

c_typedef EVP_MD * (*sk_EVP_MD_copyfunc)(const EVP_MD *);

c_fn static inline void sk_EVP_MD_freefunc_thunk(OPENSSL_sk_freefunc freefunc_arg, void * ptr) {
  sk_EVP_MD_freefunc freefunc = (sk_EVP_MD_freefunc)freefunc_arg;
  freefunc((EVP_MD *)ptr);
}

c_fn static inline void * sk_EVP_MD_copyfunc_thunk(OPENSSL_sk_copyfunc copyfunc_arg, const void * ptr) {
  sk_EVP_MD_copyfunc copyfunc = (sk_EVP_MD_copyfunc)copyfunc_arg;
  return (void *)copyfunc((const EVP_MD *)ptr);
}

c_fn static inline int sk_EVP_MD_cmpfunc_thunk(int (*cmp)(const void *, const void *), const void * a, const void * b) {
  int (*realcmp)(const EVP_MD *const *, const EVP_MD *const *) = (int (*)(const EVP_MD *const *, const EVP_MD *const *))(cmp);
  const EVP_MD *const * at = (const EVP_MD *const *)a;
  const EVP_MD *const * bt = (const EVP_MD *const *)b;
  return realcmp(at, bt);
}

c_pp "__attribute__((unused))"
c_fn static inline int sk_EVP_MD_num(const struct stack_st_EVP_MD * sk) {
  return OPENSSL_sk_num((const OPENSSL_STACK *)sk);
}

c_pp "__attribute__((unused))"
c_fn static inline const EVP_MD * sk_EVP_MD_value(const struct stack_st_EVP_MD * sk, int idx) {
  return (const EVP_MD *)OPENSSL_sk_value((const OPENSSL_STACK *)sk, idx);
}

c_pp "__attribute__((unused))"
c_fn static inline struct stack_st_EVP_MD * sk_EVP_MD_new(sk_EVP_MD_compfunc compare) {
  OPENSSL_STACK * ret = OPENSSL_sk_new((OPENSSL_sk_compfunc)compare);
  OPENSSL_sk_freefunc_thunk f_thunk;
  f_thunk = (OPENSSL_sk_freefunc_thunk)sk_EVP_MD_freefunc_thunk;
  OPENSSL_sk_set_cmp_thunks(ret, sk_EVP_MD_cmpfunc_thunk);
  OPENSSL_sk_set_copy_thunks(ret, sk_EVP_MD_copyfunc_thunk);
  return (struct stack_st_EVP_MD *)OPENSSL_sk_set_thunks(ret, f_thunk);
}

c_pp "__attribute__((unused))"
c_fn static inline struct stack_st_EVP_MD * sk_EVP_MD_new_null(void) {
  OPENSSL_STACK * ret = OPENSSL_sk_new_null();
  OPENSSL_sk_freefunc_thunk f_thunk;
  f_thunk = (OPENSSL_sk_freefunc_thunk)sk_EVP_MD_freefunc_thunk;
  OPENSSL_sk_set_cmp_thunks(ret, sk_EVP_MD_cmpfunc_thunk);
  OPENSSL_sk_set_copy_thunks(ret, sk_EVP_MD_copyfunc_thunk);
  return (struct stack_st_EVP_MD *)OPENSSL_sk_set_thunks(ret, f_thunk);
}

c_pp "__attribute__((unused))"
c_fn static inline struct stack_st_EVP_MD * sk_EVP_MD_new_reserve(sk_EVP_MD_compfunc compare, int n) {
  OPENSSL_STACK * ret = OPENSSL_sk_new_reserve((OPENSSL_sk_compfunc)compare, n);
  OPENSSL_sk_freefunc_thunk f_thunk;
  f_thunk = (OPENSSL_sk_freefunc_thunk)sk_EVP_MD_freefunc_thunk;
  OPENSSL_sk_set_cmp_thunks(ret, sk_EVP_MD_cmpfunc_thunk);
  OPENSSL_sk_set_copy_thunks(ret, sk_EVP_MD_copyfunc_thunk);
  return (struct stack_st_EVP_MD *)OPENSSL_sk_set_thunks(ret, f_thunk);
}

c_pp "__attribute__((unused))"
c_fn static inline int sk_EVP_MD_reserve(struct stack_st_EVP_MD * sk, int n) {
  return OPENSSL_sk_reserve((OPENSSL_STACK *)sk, n);
}

c_pp "__attribute__((unused))"
c_fn static inline void sk_EVP_MD_free(struct stack_st_EVP_MD * sk) {
  OPENSSL_sk_free((OPENSSL_STACK *)sk);
}

c_pp "__attribute__((unused))"
c_fn static inline void sk_EVP_MD_zero(struct stack_st_EVP_MD * sk) {
  OPENSSL_sk_zero((OPENSSL_STACK *)sk);
}

c_pp "__attribute__((unused))"
c_fn static inline const EVP_MD * sk_EVP_MD_delete(struct stack_st_EVP_MD * sk, int i) {
  return (const EVP_MD *)OPENSSL_sk_delete((OPENSSL_STACK *)sk, i);
}

c_pp "__attribute__((unused))"
c_fn static inline const EVP_MD * sk_EVP_MD_delete_ptr(struct stack_st_EVP_MD * sk, const EVP_MD * ptr) {
  return (const EVP_MD *)OPENSSL_sk_delete_ptr((OPENSSL_STACK *)sk, (const void *)ptr);
}

c_pp "__attribute__((unused))"
c_fn static inline int sk_EVP_MD_push(struct stack_st_EVP_MD * sk, const EVP_MD * ptr) {
  return OPENSSL_sk_push((OPENSSL_STACK *)sk, (const void *)ptr);
}

c_pp "__attribute__((unused))"
c_fn static inline int sk_EVP_MD_unshift(struct stack_st_EVP_MD * sk, const EVP_MD * ptr) {
  return OPENSSL_sk_unshift((OPENSSL_STACK *)sk, (const void *)ptr);
}

c_pp "__attribute__((unused))"
c_fn static inline const EVP_MD * sk_EVP_MD_pop(struct stack_st_EVP_MD * sk) {
  return (const EVP_MD *)OPENSSL_sk_pop((OPENSSL_STACK *)sk);
}

c_pp "__attribute__((unused))"
c_fn static inline const EVP_MD * sk_EVP_MD_shift(struct stack_st_EVP_MD * sk) {
  return (const EVP_MD *)OPENSSL_sk_shift((OPENSSL_STACK *)sk);
}

c_pp "__attribute__((unused))"
c_fn static inline void sk_EVP_MD_pop_free(struct stack_st_EVP_MD * sk, sk_EVP_MD_freefunc freefunc) {
  OPENSSL_sk_freefunc_thunk f_thunk;
  f_thunk = (OPENSSL_sk_freefunc_thunk)sk_EVP_MD_freefunc_thunk;
  sk = (struct stack_st_EVP_MD *)OPENSSL_sk_set_thunks((OPENSSL_STACK *)sk, f_thunk);
  OPENSSL_sk_pop_free((OPENSSL_STACK *)sk, (OPENSSL_sk_freefunc)freefunc);
}

c_pp "__attribute__((unused))"
c_fn static inline int sk_EVP_MD_insert(struct stack_st_EVP_MD * sk, const EVP_MD * ptr, int idx) {
  return OPENSSL_sk_insert((OPENSSL_STACK *)sk, (const void *)ptr, idx);
}

c_pp "__attribute__((unused))"
c_fn static inline const EVP_MD * sk_EVP_MD_set(struct stack_st_EVP_MD * sk, int idx, const EVP_MD * ptr) {
  return (const EVP_MD *)OPENSSL_sk_set((OPENSSL_STACK *)sk, idx, (const void *)ptr);
}

c_pp "__attribute__((unused))"
c_fn static inline int sk_EVP_MD_find(const struct stack_st_EVP_MD * sk, const EVP_MD * ptr) {
  return OPENSSL_sk_find((const OPENSSL_STACK *)sk, (const void *)ptr);
}

c_pp "__attribute__((unused))"
c_fn static inline int sk_EVP_MD_find_ex(const struct stack_st_EVP_MD * sk, const EVP_MD * ptr) {
  return OPENSSL_sk_find_ex((const OPENSSL_STACK *)sk, (const void *)ptr);
}

c_pp "__attribute__((unused))"
c_fn static inline int sk_EVP_MD_find_all(const struct stack_st_EVP_MD * sk, const EVP_MD * ptr, int * pnum) {
  return OPENSSL_sk_find_all((const OPENSSL_STACK *)sk, (const void *)ptr, pnum);
}

c_pp "__attribute__((unused))"
c_fn static inline void sk_EVP_MD_sort(struct stack_st_EVP_MD * sk) {
  OPENSSL_sk_sort((OPENSSL_STACK *)sk);
}

c_pp "__attribute__((unused))"
c_fn static inline int sk_EVP_MD_is_sorted(const struct stack_st_EVP_MD * sk) {
  return OPENSSL_sk_is_sorted((const OPENSSL_STACK *)sk);
}

c_pp "__attribute__((unused))"
c_fn static inline struct stack_st_EVP_MD * sk_EVP_MD_dup(const struct stack_st_EVP_MD * sk) {
  OPENSSL_STACK * ret = OPENSSL_sk_dup((const OPENSSL_STACK *)sk);
  OPENSSL_sk_freefunc_thunk f_thunk;
  f_thunk = (OPENSSL_sk_freefunc_thunk)sk_EVP_MD_freefunc_thunk;
  OPENSSL_sk_set_cmp_thunks(ret, sk_EVP_MD_cmpfunc_thunk);
  OPENSSL_sk_set_copy_thunks(ret, sk_EVP_MD_copyfunc_thunk);
  return (struct stack_st_EVP_MD *)OPENSSL_sk_set_thunks(ret, f_thunk);
}

c_pp "__attribute__((unused))"
c_fn static inline struct stack_st_EVP_MD * sk_EVP_MD_deep_copy(const struct stack_st_EVP_MD * sk, sk_EVP_MD_copyfunc copyfunc, sk_EVP_MD_freefunc freefunc) {
  OPENSSL_STACK * ret = OPENSSL_sk_deep_copy((const OPENSSL_STACK *)sk, (OPENSSL_sk_copyfunc)copyfunc, (OPENSSL_sk_freefunc)freefunc);
  OPENSSL_sk_freefunc_thunk f_thunk;
  f_thunk = (OPENSSL_sk_freefunc_thunk)sk_EVP_MD_freefunc_thunk;
  OPENSSL_sk_set_cmp_thunks(ret, sk_EVP_MD_cmpfunc_thunk);
  OPENSSL_sk_set_copy_thunks(ret, sk_EVP_MD_copyfunc_thunk);
  return (struct stack_st_EVP_MD *)OPENSSL_sk_set_thunks(ret, f_thunk);
}

c_pp "__attribute__((unused))"
c_fn static inline sk_EVP_MD_compfunc sk_EVP_MD_set_cmp_func(struct stack_st_EVP_MD * sk, sk_EVP_MD_compfunc compare) {
  return (sk_EVP_MD_compfunc)OPENSSL_sk_set_cmp_func((OPENSSL_STACK *)sk, (OPENSSL_sk_compfunc)compare);
}

c_proto static ASN1_INTEGER * def_serial_cb(struct TS_resp_ctx * arg0, void * arg1);

c_proto static int def_time_cb(struct TS_resp_ctx * arg0, void * arg1, long * sec, long * usec);

c_proto static int def_extension_cb(struct TS_resp_ctx * arg0, X509_EXTENSION * arg1, void * arg2);

c_proto static void ts_RESP_CTX_init(TS_RESP_CTX * ctx);

c_proto static void ts_RESP_CTX_cleanup(TS_RESP_CTX * ctx);

c_proto static int ts_RESP_check_request(TS_RESP_CTX * ctx);

c_proto static ASN1_OBJECT * ts_RESP_get_policy(TS_RESP_CTX * ctx);

c_proto static TS_TST_INFO * ts_RESP_create_tst_info(TS_RESP_CTX * ctx, ASN1_OBJECT * policy);

c_proto static int ts_RESP_process_extensions(TS_RESP_CTX * ctx);

c_proto static int ts_RESP_sign(TS_RESP_CTX * ctx);

c_proto static int ts_TST_INFO_content_new(PKCS7 * p7);

c_proto static ASN1_GENERALIZEDTIME * TS_RESP_set_genTime_with_precision(ASN1_GENERALIZEDTIME * arg0, long arg1, long arg2, unsigned int arg3);

c_fn static ASN1_INTEGER * def_serial_cb(struct TS_resp_ctx * ctx, void * data) {
  ASN1_INTEGER * serial = ASN1_INTEGER_new();
  if (serial == ((void *)0))
    goto err;
  if (!ASN1_INTEGER_set(serial, 1))
    goto err;
  return serial;
  err:
  (ERR_new(), ERR_set_debug("crypto/ts/ts_rsp_sign.c", 57, __func__), ERR_set_error)((47), ((13 | (2 << 18L))), ((void *)0));
  TS_RESP_CTX_set_status_info(ctx, 2, "Error during serial number generation.");
  ASN1_INTEGER_free(serial);
  return ((void *)0);
}

c_fn static int def_time_cb(struct TS_resp_ctx * ctx, void * data, long * sec, long * usec) {
  OSSL_TIME t;
  struct timeval tv;
  t = ossl_time_now();
  if (ossl_time_is_zero(t)) {
    (ERR_new(), ERR_set_debug("crypto/ts/ts_rsp_sign.c", 72, __func__), ERR_set_error)((47), (122), ((void *)0));
    TS_RESP_CTX_set_status_info(ctx, 2, "Time is not available.");
    TS_RESP_CTX_add_failure_info(ctx, 14);
    return 0;
  }
  tv = ossl_time_to_timeval(t);
  *sec = (long)tv.tv_sec;
  *usec = (long)tv.tv_usec;
  return 1;
}

c_fn static int def_extension_cb(struct TS_resp_ctx * ctx, X509_EXTENSION * ext, void * data) {
  TS_RESP_CTX_set_status_info(ctx, 2, "Unsupported extension.");
  TS_RESP_CTX_add_failure_info(ctx, 16);
  return 0;
}

c_fn TS_RESP_CTX * TS_RESP_CTX_new_ex(OSSL_LIB_CTX * libctx, const char * propq) {
  TS_RESP_CTX * ctx;
  if ((ctx = CRYPTO_zalloc((sizeof((*ctx))), "crypto/ts/ts_rsp_sign.c", 100)) == ((void *)0))
    return ((void *)0);
  if (propq != ((void *)0)) {
    ctx->propq = CRYPTO_strdup(propq, "crypto/ts/ts_rsp_sign.c", 104);
    if (ctx->propq == ((void *)0)) {
      CRYPTO_free(ctx, "crypto/ts/ts_rsp_sign.c", 106);
      return ((void *)0);
    }
  }
  ctx->libctx = libctx;
  ctx->serial_cb = def_serial_cb;
  ctx->time_cb = def_time_cb;
  ctx->extension_cb = def_extension_cb;
  return ctx;
}

c_fn TS_RESP_CTX * TS_RESP_CTX_new(void) {
  return TS_RESP_CTX_new_ex(((void *)0), ((void *)0));
}

c_fn void TS_RESP_CTX_free(TS_RESP_CTX * ctx) {
  if (!ctx)
    return;
  CRYPTO_free(ctx->propq, "crypto/ts/ts_rsp_sign.c", 128);
  X509_free(ctx->signer_cert);
  EVP_PKEY_free(ctx->signer_key);
  OSSL_STACK_OF_X509_free(ctx->certs);
  OPENSSL_sk_pop_free(ossl_check_ASN1_OBJECT_sk_type(ctx->policies), ossl_check_ASN1_OBJECT_freefunc_type(ASN1_OBJECT_free));
  ASN1_OBJECT_free(ctx->default_policy);
  sk_EVP_MD_free(ctx->mds);
  ASN1_INTEGER_free(ctx->seconds);
  ASN1_INTEGER_free(ctx->millis);
  ASN1_INTEGER_free(ctx->micros);
  CRYPTO_free(ctx, "crypto/ts/ts_rsp_sign.c", 138);
}

c_fn int TS_RESP_CTX_set_signer_cert(TS_RESP_CTX * ctx, X509 * signer) {
  if (X509_check_purpose(signer, 9, 0) != 1) {
    (ERR_new(), ERR_set_debug("crypto/ts/ts_rsp_sign.c", 144, __func__), ERR_set_error)((47), (117), ((void *)0));
    return 0;
  }
  if (!X509_up_ref(signer))
    return 0;
  X509_free(ctx->signer_cert);
  ctx->signer_cert = signer;
  return 1;
}

c_fn int TS_RESP_CTX_set_signer_key(TS_RESP_CTX * ctx, EVP_PKEY * key) {
  if (!EVP_PKEY_up_ref(key))
    return 0;
  EVP_PKEY_free(ctx->signer_key);
  ctx->signer_key = key;
  return 1;
}

c_fn int TS_RESP_CTX_set_signer_digest(TS_RESP_CTX * ctx, const EVP_MD * md) {
  ctx->signer_md = md;
  return 1;
}

c_fn int TS_RESP_CTX_set_def_policy(TS_RESP_CTX * ctx, const ASN1_OBJECT * def_policy) {
  ASN1_OBJECT_free(ctx->default_policy);
  if ((ctx->default_policy = OBJ_dup(def_policy)) == ((void *)0))
    goto err;
  return 1;
  err:
  (ERR_new(), ERR_set_debug("crypto/ts/ts_rsp_sign.c", 180, __func__), ERR_set_error)((47), ((8 | (2 << 18L))), ((void *)0));
  return 0;
}

c_fn int TS_RESP_CTX_set_certs(TS_RESP_CTX * ctx, struct stack_st_X509 * certs) {
  OSSL_STACK_OF_X509_free(ctx->certs);
  ctx->certs = ((void *)0);
  return certs == ((void *)0) || (ctx->certs = X509_chain_up_ref(certs)) != ((void *)0);
}

c_fn int TS_RESP_CTX_add_policy(TS_RESP_CTX * ctx, const ASN1_OBJECT * policy) {
  ASN1_OBJECT * copy = ((void *)0);
  if (ctx->policies == ((void *)0) && (ctx->policies = ((struct stack_st_ASN1_OBJECT *)OPENSSL_sk_set_thunks(OPENSSL_sk_set_copy_thunks(OPENSSL_sk_set_cmp_thunks(OPENSSL_sk_new_null(), sk_ASN1_OBJECT_cmpfunc_thunk), sk_ASN1_OBJECT_copyfunc_thunk), sk_ASN1_OBJECT_freefunc_thunk))) == ((void *)0)) {
    (ERR_new(), ERR_set_debug("crypto/ts/ts_rsp_sign.c", 198, __func__), ERR_set_error)((47), ((15 | (2 << 18L))), ((void *)0));
    goto err;
  }
  if ((copy = OBJ_dup(policy)) == ((void *)0)) {
    (ERR_new(), ERR_set_debug("crypto/ts/ts_rsp_sign.c", 202, __func__), ERR_set_error)((47), ((8 | (2 << 18L))), ((void *)0));
    goto err;
  }
  if (!OPENSSL_sk_push(ossl_check_ASN1_OBJECT_sk_type(ctx->policies), ossl_check_ASN1_OBJECT_type(copy))) {
    (ERR_new(), ERR_set_debug("crypto/ts/ts_rsp_sign.c", 206, __func__), ERR_set_error)((47), ((15 | (2 << 18L))), ((void *)0));
    goto err;
  }
  return 1;
  err:
  ASN1_OBJECT_free(copy);
  return 0;
}

c_fn int TS_RESP_CTX_add_md(TS_RESP_CTX * ctx, const EVP_MD * md) {
  if (ctx->mds == ((void *)0) && (ctx->mds = sk_EVP_MD_new_null()) == ((void *)0))
    goto err;
  if (!sk_EVP_MD_push(ctx->mds, md))
    goto err;
  return 1;
  err:
  (ERR_new(), ERR_set_debug("crypto/ts/ts_rsp_sign.c", 226, __func__), ERR_set_error)((47), ((15 | (2 << 18L))), ((void *)0));
  return 0;
}

c_fn int TS_RESP_CTX_set_accuracy(TS_RESP_CTX * ctx, int secs, int millis, int micros) {
  ASN1_INTEGER_free(ctx->seconds);
  ctx->seconds = ((void *)0);
  ASN1_INTEGER_free(ctx->millis);
  ctx->millis = ((void *)0);
  ASN1_INTEGER_free(ctx->micros);
  ctx->micros = ((void *)0);
  ;
  if (secs && ((ctx->seconds = ASN1_INTEGER_new()) == ((void *)0) || !ASN1_INTEGER_set(ctx->seconds, secs)))
    goto err;
  if (millis && ((ctx->millis = ASN1_INTEGER_new()) == ((void *)0) || !ASN1_INTEGER_set(ctx->millis, millis)))
    goto err;
  if (micros && ((ctx->micros = ASN1_INTEGER_new()) == ((void *)0) || !ASN1_INTEGER_set(ctx->micros, micros)))
    goto err;
  return 1;
  err:
  ASN1_INTEGER_free(ctx->seconds);
  ctx->seconds = ((void *)0);
  ASN1_INTEGER_free(ctx->millis);
  ctx->millis = ((void *)0);
  ASN1_INTEGER_free(ctx->micros);
  ctx->micros = ((void *)0);
  ;
  (ERR_new(), ERR_set_debug("crypto/ts/ts_rsp_sign.c", 259, __func__), ERR_set_error)((47), ((13 | (2 << 18L))), ((void *)0));
  return 0;
}

c_fn void TS_RESP_CTX_add_flags(TS_RESP_CTX * ctx, int flags) {
  ctx->flags |= flags;
}

c_fn void TS_RESP_CTX_set_serial_cb(TS_RESP_CTX * ctx, TS_serial_cb cb, void * data) {
  ctx->serial_cb = cb;
  ctx->serial_cb_data = data;
}

c_fn void TS_RESP_CTX_set_time_cb(TS_RESP_CTX * ctx, TS_time_cb cb, void * data) {
  ctx->time_cb = cb;
  ctx->time_cb_data = data;
}

c_fn void TS_RESP_CTX_set_extension_cb(TS_RESP_CTX * ctx, TS_extension_cb cb, void * data) {
  ctx->extension_cb = cb;
  ctx->extension_cb_data = data;
}

c_fn int TS_RESP_CTX_set_status_info(TS_RESP_CTX * ctx, int status, const char * text) {
  TS_STATUS_INFO * si = ((void *)0);
  ASN1_UTF8STRING * utf8_text = ((void *)0);
  int ret = 0;
  if ((si = TS_STATUS_INFO_new()) == ((void *)0)) {
    (ERR_new(), ERR_set_debug("crypto/ts/ts_rsp_sign.c", 295, __func__), ERR_set_error)((47), ((47 | (2 << 18L))), ((void *)0));
    goto err;
  }
  if (!ASN1_INTEGER_set(si->status, status)) {
    (ERR_new(), ERR_set_debug("crypto/ts/ts_rsp_sign.c", 299, __func__), ERR_set_error)((47), ((13 | (2 << 18L))), ((void *)0));
    goto err;
  }
  if (text) {
    if ((utf8_text = ASN1_UTF8STRING_new()) == ((void *)0) || !ossl_asn1_string_set1_string(utf8_text, text)) {
      (ERR_new(), ERR_set_debug("crypto/ts/ts_rsp_sign.c", 305, __func__), ERR_set_error)((47), ((13 | (2 << 18L))), ((void *)0));
      goto err;
    }
    if (si->text == ((void *)0) && (si->text = ((struct stack_st_ASN1_UTF8STRING *)OPENSSL_sk_set_thunks(OPENSSL_sk_set_copy_thunks(OPENSSL_sk_set_cmp_thunks(OPENSSL_sk_new_null(), sk_ASN1_UTF8STRING_cmpfunc_thunk), sk_ASN1_UTF8STRING_copyfunc_thunk), sk_ASN1_UTF8STRING_freefunc_thunk))) == ((void *)0)) {
      (ERR_new(), ERR_set_debug("crypto/ts/ts_rsp_sign.c", 310, __func__), ERR_set_error)((47), ((15 | (2 << 18L))), ((void *)0));
      goto err;
    }
    if (!OPENSSL_sk_push(ossl_check_ASN1_UTF8STRING_sk_type(si->text), ossl_check_ASN1_UTF8STRING_type(utf8_text))) {
      (ERR_new(), ERR_set_debug("crypto/ts/ts_rsp_sign.c", 314, __func__), ERR_set_error)((47), ((15 | (2 << 18L))), ((void *)0));
      goto err;
    }
    utf8_text = ((void *)0);
  }
  if (!TS_RESP_set_status_info(ctx->response, si)) {
    (ERR_new(), ERR_set_debug("crypto/ts/ts_rsp_sign.c", 320, __func__), ERR_set_error)((47), ((47 | (2 << 18L))), ((void *)0));
    goto err;
  }
  ret = 1;
  err:
  TS_STATUS_INFO_free(si);
  ASN1_UTF8STRING_free(utf8_text);
  return ret;
}

c_fn int TS_RESP_CTX_set_status_info_cond(TS_RESP_CTX * ctx, int status, const char * text) {
  int ret = 1;
  TS_STATUS_INFO * si = ctx->response->status_info;
  if (ASN1_INTEGER_get(si->status) == 0) {
    ret = TS_RESP_CTX_set_status_info(ctx, status, text);
  }
  return ret;
}

c_fn int TS_RESP_CTX_add_failure_info(TS_RESP_CTX * ctx, int failure) {
  TS_STATUS_INFO * si = ctx->response->status_info;
  if (si->failure_info == ((void *)0) && (si->failure_info = ASN1_BIT_STRING_new()) == ((void *)0))
    goto err;
  if (!ASN1_BIT_STRING_set_bit(si->failure_info, failure, 1))
    goto err;
  return 1;
  err:
  (ERR_new(), ERR_set_debug("crypto/ts/ts_rsp_sign.c", 352, __func__), ERR_set_error)((47), ((13 | (2 << 18L))), ((void *)0));
  return 0;
}

c_fn TS_REQ * TS_RESP_CTX_get_request(TS_RESP_CTX * ctx) {
  return ctx->request;
}

c_fn TS_TST_INFO * TS_RESP_CTX_get_tst_info(TS_RESP_CTX * ctx) {
  return ctx->tst_info;
}

c_fn int TS_RESP_CTX_set_clock_precision_digits(TS_RESP_CTX * ctx, unsigned int precision) {
  if (precision > 6)
    return 0;
  ctx->clock_precision_digits = precision;
  return 1;
}

c_fn TS_RESP * TS_RESP_create_response(TS_RESP_CTX * ctx, BIO * req_bio) {
  ASN1_OBJECT * policy;
  TS_RESP * response;
  int result = 0;
  ts_RESP_CTX_init(ctx);
  if ((ctx->response = TS_RESP_new()) == ((void *)0)) {
    (ERR_new(), ERR_set_debug("crypto/ts/ts_rsp_sign.c", 385, __func__), ERR_set_error)((47), ((47 | (2 << 18L))), ((void *)0));
    goto end;
  }
  if ((ctx->request = d2i_TS_REQ_bio(req_bio, ((void *)0))) == ((void *)0)) {
    TS_RESP_CTX_set_status_info(ctx, 2, "Bad request format or system error.");
    TS_RESP_CTX_add_failure_info(ctx, 5);
    goto end;
  }
  if (!TS_RESP_CTX_set_status_info(ctx, 0, ((void *)0)))
    goto end;
  if (!ts_RESP_check_request(ctx))
    goto end;
  if ((policy = ts_RESP_get_policy(ctx)) == ((void *)0))
    goto end;
  if ((ctx->tst_info = ts_RESP_create_tst_info(ctx, policy)) == ((void *)0))
    goto end;
  if (!ts_RESP_process_extensions(ctx))
    goto end;
  if (!ts_RESP_sign(ctx))
    goto end;
  result = 1;
  end:
  if (!result) {
    (ERR_new(), ERR_set_debug("crypto/ts/ts_rsp_sign.c", 410, __func__), ERR_set_error)((47), (121), ((void *)0));
    if (ctx->response != ((void *)0)) {
      if (TS_RESP_CTX_set_status_info_cond(ctx, 2, "Error during response generation.") == 0) {
        TS_RESP_free(ctx->response);
        ctx->response = ((void *)0);
      }
    }
  }
  response = ctx->response;
  ctx->response = ((void *)0);
  ts_RESP_CTX_cleanup(ctx);
  return response;
}

c_fn static void ts_RESP_CTX_init(TS_RESP_CTX * ctx) {
  ctx->request = ((void *)0);
  ctx->response = ((void *)0);
  ctx->tst_info = ((void *)0);
}

c_fn static void ts_RESP_CTX_cleanup(TS_RESP_CTX * ctx) {
  TS_REQ_free(ctx->request);
  ctx->request = ((void *)0);
  TS_RESP_free(ctx->response);
  ctx->response = ((void *)0);
  TS_TST_INFO_free(ctx->tst_info);
  ctx->tst_info = ((void *)0);
}

c_fn static int ts_RESP_check_request(TS_RESP_CTX * ctx) {
  TS_REQ * request = ctx->request;
  TS_MSG_IMPRINT * msg_imprint;
  X509_ALGOR * md_alg;
  char md_alg_name[50];
  const ASN1_OCTET_STRING * digest;
  const EVP_MD * md = ((void *)0);
  int i;
  int md_size;
  if (TS_REQ_get_version(request) != 1) {
    TS_RESP_CTX_set_status_info(ctx, 2, "Bad request version.");
    TS_RESP_CTX_add_failure_info(ctx, 2);
    return 0;
  }
  msg_imprint = request->msg_imprint;
  md_alg = msg_imprint->hash_algo;
  OBJ_obj2txt(md_alg_name, (sizeof((md_alg_name))), md_alg->algorithm, 0);
  for (i = 0; !md && i < sk_EVP_MD_num(ctx->mds); ++i) {
    const EVP_MD * current_md = sk_EVP_MD_value(ctx->mds, i);
    if (EVP_MD_is_a(current_md, md_alg_name))
      md = current_md;
  }
  if (!md) {
    TS_RESP_CTX_set_status_info(ctx, 2, "Message digest algorithm is not supported.");
    TS_RESP_CTX_add_failure_info(ctx, 0);
    return 0;
  }
  md_size = EVP_MD_get_size(md);
  if (md_size <= 0)
    return 0;
  if (md_alg->parameter && ASN1_TYPE_get(md_alg->parameter) != 5) {
    TS_RESP_CTX_set_status_info(ctx, 2, "Superfluous message digest parameter.");
    TS_RESP_CTX_add_failure_info(ctx, 0);
    return 0;
  }
  digest = msg_imprint->hashed_msg;
  if (ASN1_STRING_get_length(digest) != (size_t)md_size) {
    TS_RESP_CTX_set_status_info(ctx, 2, "Bad message digest.");
    TS_RESP_CTX_add_failure_info(ctx, 5);
    return 0;
  }
  return 1;
}

c_fn static ASN1_OBJECT * ts_RESP_get_policy(TS_RESP_CTX * ctx) {
  ASN1_OBJECT * requested = ctx->request->policy_id;
  ASN1_OBJECT * policy = ((void *)0);
  int i;
  if (ctx->default_policy == ((void *)0)) {
    (ERR_new(), ERR_set_debug("crypto/ts/ts_rsp_sign.c", 511, __func__), ERR_set_error)((47), (102), ((void *)0));
    return ((void *)0);
  }
  if (!requested || !OBJ_cmp(requested, ctx->default_policy))
    policy = ctx->default_policy;
  for (i = 0; !policy && i < OPENSSL_sk_num(ossl_check_const_ASN1_OBJECT_sk_type(ctx->policies)); ++i) {
    ASN1_OBJECT * current = ((ASN1_OBJECT *)OPENSSL_sk_value(ossl_check_const_ASN1_OBJECT_sk_type(ctx->policies), (i)));
    if (!OBJ_cmp(requested, current))
      policy = current;
  }
  if (policy == ((void *)0)) {
    (ERR_new(), ERR_set_debug("crypto/ts/ts_rsp_sign.c", 524, __func__), ERR_set_error)((47), (125), ((void *)0));
    TS_RESP_CTX_set_status_info(ctx, 2, "Requested policy is not supported.");
    TS_RESP_CTX_add_failure_info(ctx, 15);
  }
  return policy;
}

c_fn static TS_TST_INFO * ts_RESP_create_tst_info(TS_RESP_CTX * ctx, ASN1_OBJECT * policy) {
  int result = 0;
  TS_TST_INFO * tst_info = ((void *)0);
  ASN1_INTEGER * serial = ((void *)0);
  ASN1_GENERALIZEDTIME * asn1_time = ((void *)0);
  long sec;
  long usec;
  TS_ACCURACY * accuracy = ((void *)0);
  const ASN1_INTEGER * nonce;
  GENERAL_NAME * tsa_name = ((void *)0);
  if ((tst_info = TS_TST_INFO_new()) == ((void *)0))
    goto end;
  if (!TS_TST_INFO_set_version(tst_info, 1))
    goto end;
  if (!TS_TST_INFO_set_policy_id(tst_info, policy))
    goto end;
  if (!TS_TST_INFO_set_msg_imprint(tst_info, ctx->request->msg_imprint))
    goto end;
  if ((serial = ctx->serial_cb(ctx, ctx->serial_cb_data)) == ((void *)0) || !TS_TST_INFO_set_serial(tst_info, serial))
    goto end;
  if (!ctx->time_cb(ctx, ctx->time_cb_data, &sec, &usec) || (asn1_time = TS_RESP_set_genTime_with_precision(((void *)0), sec, usec, ctx->clock_precision_digits)) == ((void *)0) || !TS_TST_INFO_set_time(tst_info, asn1_time))
    goto end;
  if ((ctx->seconds || ctx->millis || ctx->micros) && (accuracy = TS_ACCURACY_new()) == ((void *)0))
    goto end;
  if (ctx->seconds && !TS_ACCURACY_set_seconds(accuracy, ctx->seconds))
    goto end;
  if (ctx->millis && !TS_ACCURACY_set_millis(accuracy, ctx->millis))
    goto end;
  if (ctx->micros && !TS_ACCURACY_set_micros(accuracy, ctx->micros))
    goto end;
  if (accuracy && !TS_TST_INFO_set_accuracy(tst_info, accuracy))
    goto end;
  if ((ctx->flags & 2) && !TS_TST_INFO_set_ordering(tst_info, 1))
    goto end;
  if ((nonce = ctx->request->nonce) != ((void *)0) && !TS_TST_INFO_set_nonce(tst_info, nonce))
    goto end;
  if (ctx->flags & 1) {
    if ((tsa_name = GENERAL_NAME_new()) == ((void *)0))
      goto end;
    tsa_name->type = 4;
    tsa_name->d.dirn = X509_NAME_dup(X509_get_subject_name(ctx->signer_cert));
    if (!tsa_name->d.dirn)
      goto end;
    if (!TS_TST_INFO_set_tsa(tst_info, tsa_name))
      goto end;
  }
  result = 1;
  end:
  if (!result) {
    TS_TST_INFO_free(tst_info);
    tst_info = ((void *)0);
    (ERR_new(), ERR_set_debug("crypto/ts/ts_rsp_sign.c", 600, __func__), ERR_set_error)((47), (123), ((void *)0));
    TS_RESP_CTX_set_status_info_cond(ctx, 2, "Error during TSTInfo generation.");
  }
  GENERAL_NAME_free(tsa_name);
  TS_ACCURACY_free(accuracy);
  ASN1_GENERALIZEDTIME_free(asn1_time);
  ASN1_INTEGER_free(serial);
  return tst_info;
}

c_fn static int ts_RESP_process_extensions(TS_RESP_CTX * ctx) {
  struct stack_st_X509_EXTENSION * exts = ctx->request->extensions;
  int i;
  int ok = 1;
  for (i = 0; ok && i < OPENSSL_sk_num(ossl_check_const_X509_EXTENSION_sk_type(exts)); ++i) {
    X509_EXTENSION * ext = ((X509_EXTENSION *)OPENSSL_sk_value(ossl_check_const_X509_EXTENSION_sk_type(exts), (i)));
    ok = (*ctx->extension_cb)(ctx, ext, ((void *)0));
  }
  return ok;
}

c_fn static int ossl_ess_add1_signing_cert(PKCS7_SIGNER_INFO * si, const ESS_SIGNING_CERT * sc) {
  ASN1_STRING * seq = ((void *)0);
  int len;
  unsigned char * p;
  unsigned char * pp;
  len = i2d_ESS_SIGNING_CERT(sc, ((void *)0));
  if (len <= 0)
    return 0;
  pp = CRYPTO_malloc(len, "crypto/ts/ts_rsp_sign.c", 645);
  if (pp == ((void *)0))
    return 0;
  p = pp;
  i2d_ESS_SIGNING_CERT(sc, &p);
  if ((seq = ASN1_STRING_new()) == ((void *)0) || !ossl_asn1_string_set1_data(seq, pp, len)) {
    ASN1_STRING_free(seq);
    CRYPTO_free(pp, "crypto/ts/ts_rsp_sign.c", 653);
    return 0;
  }
  CRYPTO_free(pp, "crypto/ts/ts_rsp_sign.c", 657);
  if (!PKCS7_add_signed_attribute(si, 223, 16, seq)) {
    ASN1_STRING_free(seq);
    return 0;
  }
  return 1;
}

c_fn static int ossl_ess_add1_signing_cert_v2(PKCS7_SIGNER_INFO * si, const ESS_SIGNING_CERT_V2 * sc) {
  ASN1_STRING * seq = ((void *)0);
  int len;
  unsigned char * p;
  unsigned char * pp;
  len = i2d_ESS_SIGNING_CERT_V2(sc, ((void *)0));
  if (len <= 0)
    return 0;
  pp = CRYPTO_malloc(len, "crypto/ts/ts_rsp_sign.c", 676);
  if (pp == ((void *)0))
    return 0;
  p = pp;
  i2d_ESS_SIGNING_CERT_V2(sc, &p);
  if ((seq = ASN1_STRING_new()) == ((void *)0) || !ossl_asn1_string_set1_data(seq, pp, len)) {
    ASN1_STRING_free(seq);
    CRYPTO_free(pp, "crypto/ts/ts_rsp_sign.c", 684);
    return 0;
  }
  CRYPTO_free(pp, "crypto/ts/ts_rsp_sign.c", 688);
  if (!PKCS7_add_signed_attribute(si, 1086, 16, seq)) {
    ASN1_STRING_free(seq);
    return 0;
  }
  return 1;
}

c_fn static int ts_RESP_sign(TS_RESP_CTX * ctx) {
  int ret = 0;
  PKCS7 * p7 = ((void *)0);
  PKCS7_SIGNER_INFO * si;
  struct stack_st_X509 * certs;
  ESS_SIGNING_CERT_V2 * sc2 = ((void *)0);
  ESS_SIGNING_CERT * sc = ((void *)0);
  ASN1_OBJECT * oid;
  BIO * p7bio = ((void *)0);
  int i;
  EVP_MD * signer_md = ((void *)0);
  if (!X509_check_private_key(ctx->signer_cert, ctx->signer_key)) {
    (ERR_new(), ERR_set_debug("crypto/ts/ts_rsp_sign.c", 711, __func__), ERR_set_error)((47), (120), ((void *)0));
    goto err;
  }
  if ((p7 = PKCS7_new_ex(ctx->libctx, ctx->propq)) == ((void *)0)) {
    (ERR_new(), ERR_set_debug("crypto/ts/ts_rsp_sign.c", 716, __func__), ERR_set_error)((47), ((13 | (2 << 18L))), ((void *)0));
    goto err;
  }
  if (!PKCS7_set_type(p7, 22))
    goto err;
  if (!ASN1_INTEGER_set(p7->d.sign->version, 3))
    goto err;
  if (ctx->request->cert_req) {
    PKCS7_add_certificate(p7, ctx->signer_cert);
    if (ctx->certs) {
      for (i = 0; i < OPENSSL_sk_num(ossl_check_const_X509_sk_type(ctx->certs)); ++i) {
        X509 * cert = ((X509 *)OPENSSL_sk_value(ossl_check_const_X509_sk_type(ctx->certs), (i)));
        PKCS7_add_certificate(p7, cert);
      }
    }
  }
  if (ctx->signer_md == ((void *)0))
    signer_md = EVP_MD_fetch(ctx->libctx, "SHA256", ctx->propq);
  else
    if (EVP_MD_get0_provider(ctx->signer_md) == ((void *)0))
      signer_md = EVP_MD_fetch(ctx->libctx, EVP_MD_get0_name(ctx->signer_md), ctx->propq);
    else
      signer_md = (EVP_MD *)ctx->signer_md;
  if ((si = PKCS7_add_signature(p7, ctx->signer_cert, ctx->signer_key, signer_md)) == ((void *)0)) {
    (ERR_new(), ERR_set_debug("crypto/ts/ts_rsp_sign.c", 745, __func__), ERR_set_error)((47), (118), ((void *)0));
    goto err;
  }
  oid = OBJ_nid2obj(207);
  if (!PKCS7_add_signed_attribute(si, 50, 6, oid)) {
    (ERR_new(), ERR_set_debug("crypto/ts/ts_rsp_sign.c", 752, __func__), ERR_set_error)((47), (119), ((void *)0));
    goto err;
  }
  certs = ctx->flags & 4 ? ctx->certs : ((void *)0);
  if (ctx->ess_cert_id_digest == ((void *)0) || EVP_MD_is_a(ctx->ess_cert_id_digest, "SHA1")) {
    if ((sc = OSSL_ESS_signing_cert_new_init(ctx->signer_cert, certs, 0)) == ((void *)0))
      goto err;
    if (!ossl_ess_add1_signing_cert(si, sc)) {
      (ERR_new(), ERR_set_debug("crypto/ts/ts_rsp_sign.c", 765, __func__), ERR_set_error)((47), (116), ((void *)0));
      goto err;
    }
  } else {
    sc2 = OSSL_ESS_signing_cert_v2_new_init(ctx->ess_cert_id_digest, ctx->signer_cert, certs, 0);
    if (sc2 == ((void *)0))
      goto err;
    if (!ossl_ess_add1_signing_cert_v2(si, sc2)) {
      (ERR_new(), ERR_set_debug("crypto/ts/ts_rsp_sign.c", 775, __func__), ERR_set_error)((47), (139), ((void *)0));
      goto err;
    }
  }
  if (!ts_TST_INFO_content_new(p7))
    goto err;
  if ((p7bio = PKCS7_dataInit(p7, ((void *)0))) == ((void *)0)) {
    (ERR_new(), ERR_set_debug("crypto/ts/ts_rsp_sign.c", 783, __func__), ERR_set_error)((47), ((33 | (2 << 18L))), ((void *)0));
    goto err;
  }
  if (!i2d_TS_TST_INFO_bio(p7bio, ctx->tst_info)) {
    (ERR_new(), ERR_set_debug("crypto/ts/ts_rsp_sign.c", 787, __func__), ERR_set_error)((47), (124), ((void *)0));
    goto err;
  }
  if (!PKCS7_dataFinal(p7, p7bio)) {
    (ERR_new(), ERR_set_debug("crypto/ts/ts_rsp_sign.c", 791, __func__), ERR_set_error)((47), (124), ((void *)0));
    goto err;
  }
  TS_RESP_set_tst_info(ctx->response, p7, ctx->tst_info);
  p7 = ((void *)0);
  ctx->tst_info = ((void *)0);
  ret = 1;
  err:
  if (signer_md != ctx->signer_md)
    EVP_MD_free(signer_md);
  if (!ret)
    TS_RESP_CTX_set_status_info_cond(ctx, 2, "Error during signature generation.");
  BIO_free_all(p7bio);
  ESS_SIGNING_CERT_V2_free(sc2);
  ESS_SIGNING_CERT_free(sc);
  PKCS7_free(p7);
  return ret;
}

c_fn static int ts_TST_INFO_content_new(PKCS7 * p7) {
  PKCS7 * ret = ((void *)0);
  ASN1_OCTET_STRING * octet_string = ((void *)0);
  if ((ret = PKCS7_new()) == ((void *)0))
    goto err;
  if ((ret->d.other = ASN1_TYPE_new()) == ((void *)0))
    goto err;
  ret->type = OBJ_nid2obj(207);
  if ((octet_string = ASN1_OCTET_STRING_new()) == ((void *)0))
    goto err;
  ASN1_TYPE_set(ret->d.other, 4, octet_string);
  octet_string = ((void *)0);
  if (!PKCS7_set_content(p7, ret))
    goto err;
  return 1;
  err:
  ASN1_OCTET_STRING_free(octet_string);
  PKCS7_free(ret);
  return 0;
}

c_fn static ASN1_GENERALIZEDTIME * TS_RESP_set_genTime_with_precision(ASN1_GENERALIZEDTIME * asn1_time, long sec, long usec, unsigned int precision) {
  time_t time_sec = (time_t)sec;
  struct tm * tm = ((void *)0);
  struct tm tm_result;
  char genTime_str[23];
  char * p = genTime_str;
  char * p_end = genTime_str + (sizeof((genTime_str)));
  int n;
  if (precision > 6)
    goto err;
  if ((tm = OPENSSL_gmtime(&time_sec, &tm_result)) == ((void *)0))
    goto err;
  n = snprintf(p, p_end - p, "%04d%02d%02d%02d%02d%02d", tm->tm_year + 1900, tm->tm_mon + 1, tm->tm_mday, tm->tm_hour, tm->tm_min, tm->tm_sec);
  if (n < 0 || n >= p_end - p)
    goto err;
  p += n;
  if (precision > 0) {
    snprintf(p, 2 + precision, ".%06ld", usec);
    p += strlen(p);
    while (*.-p == '0')
      continue;
    if (*p != '.')
      ++p;
  }
  *p++ = 'Z';
  *p++ = '\x00';
  if (asn1_time == ((void *)0) && (asn1_time = ASN1_GENERALIZEDTIME_new()) == ((void *)0))
    goto err;
  if (!ASN1_GENERALIZEDTIME_set_string(asn1_time, genTime_str)) {
    ASN1_GENERALIZEDTIME_free(asn1_time);
    goto err;
  }
  return asn1_time;
  err:
  (ERR_new(), ERR_set_debug("crypto/ts/ts_rsp_sign.c", 909, __func__), ERR_set_error)((47), (115), ((void *)0));
  return ((void *)0);
}

c_fn int TS_RESP_CTX_set_ess_cert_id_digest(TS_RESP_CTX * ctx, const EVP_MD * md) {
  ctx->ess_cert_id_digest = md;
  return 1;
}

c_tu_end sourceTU

end OpenSSL.CryptoTs.TsRspSign
