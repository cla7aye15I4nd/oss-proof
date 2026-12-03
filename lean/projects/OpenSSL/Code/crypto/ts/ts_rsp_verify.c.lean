import C99.DSL

set_option maxRecDepth 2000000
set_option maxHeartbeats 0

namespace OpenSSL.CryptoTs.TsRspVerify

open C99

c_tu_begin sourceTU "crypto/ts/ts_rsp_verify.c"


c_typedef unsigned long size_t;

c_typedef unsigned int __uint32_t;

c_typedef __uint32_t uint32_t;

c_fwd struct stack_st;

c_typedef struct stack_st OPENSSL_STACK;

c_typedef int (*OPENSSL_sk_compfunc)(const void *, const void *);

c_typedef void (*OPENSSL_sk_freefunc)(void *);

c_typedef void (*OPENSSL_sk_freefunc_thunk)(OPENSSL_sk_freefunc, void *);

c_typedef void * (*OPENSSL_sk_copyfunc)(const void *);

c_typedef void * (*OPENSSL_sk_copyfunc_thunk)(OPENSSL_sk_copyfunc, const void *);

c_proto int OPENSSL_sk_num(const OPENSSL_STACK * arg0);

c_proto void * OPENSSL_sk_value(const OPENSSL_STACK * arg0, int arg1);

c_proto OPENSSL_STACK * OPENSSL_sk_new_reserve(OPENSSL_sk_compfunc c, int n);

c_proto OPENSSL_STACK * OPENSSL_sk_set_thunks(OPENSSL_STACK * st, OPENSSL_sk_freefunc_thunk f_thunk);

c_typedef int (*c2lean_fp_1)(const void *, const void *);

c_proto OPENSSL_STACK * OPENSSL_sk_set_cmp_thunks(OPENSSL_STACK * st, int (*c_thunk)(c2lean_fp_1, const void *, const void *));

c_proto OPENSSL_STACK * OPENSSL_sk_set_copy_thunks(OPENSSL_STACK * st, OPENSSL_sk_copyfunc_thunk cp_thunk);

c_proto void OPENSSL_sk_free(OPENSSL_STACK * arg0);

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

c_fwd struct evp_md_ctx_st;

c_typedef struct evp_md_ctx_st EVP_MD_CTX;

c_fwd struct evp_pkey_st;

c_typedef struct evp_pkey_st EVP_PKEY;

c_fwd struct x509_st;

c_typedef struct x509_st X509;

c_fwd struct X509_algor_st;

c_typedef struct X509_algor_st X509_ALGOR;

c_fwd struct X509_name_st;

c_typedef struct X509_name_st X509_NAME;

c_fwd struct x509_store_st;

c_typedef struct x509_store_st X509_STORE;

c_fwd struct x509_store_ctx_st;

c_typedef struct x509_store_ctx_st X509_STORE_CTX;

c_fwd struct ossl_lib_ctx_st;

c_typedef struct ossl_lib_ctx_st OSSL_LIB_CTX;

c_pp "void * CRYPTO_malloc(size_t, const char *, int) __attribute__((malloc));"
c_proto void * CRYPTO_malloc(size_t num, const char * file, int line);

c_proto void CRYPTO_free(void * ptr, const char * file, int line);

c_proto int BIO_read(BIO * b, void * data, int dlen);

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

c_proto int ASN1_TYPE_get(const ASN1_TYPE * a);

c_proto size_t ASN1_STRING_get_length(const ASN1_STRING * x);

c_proto const unsigned char * ASN1_STRING_get0_data(const ASN1_STRING * x);

c_proto int ASN1_BIT_STRING_get_bit(const ASN1_BIT_STRING * a, int n);

c_proto int ASN1_INTEGER_cmp(const ASN1_INTEGER * x, const ASN1_INTEGER * y);

c_fwd struct stack_st_ASN1_UTF8STRING;

c_pp "__attribute__((unused))"
c_fn static inline const OPENSSL_STACK * ossl_check_const_ASN1_UTF8STRING_sk_type(const struct stack_st_ASN1_UTF8STRING * sk) {
  return (const OPENSSL_STACK *)sk;
}

c_proto long ASN1_INTEGER_get(const ASN1_INTEGER * a);

c_proto int OBJ_obj2nid(const ASN1_OBJECT * o);

c_proto int OBJ_obj2txt(char * buf, int buf_len, const ASN1_OBJECT * a, int no_name);

c_proto int OBJ_cmp(const ASN1_OBJECT * a, const ASN1_OBJECT * b);

c_pp "extern int memcmp(const void *, const void *, size_t) __attribute__((nothrow, pure, nonnull(1, 2)));"
c_proto extern int memcmp(const void * __s1, const void * __s2, size_t __n);

c_proto int EVP_MD_get_size(const EVP_MD * md);

c_proto EVP_MD_CTX * EVP_MD_CTX_new(void);

c_proto void EVP_MD_CTX_free(EVP_MD_CTX * ctx);

c_proto int EVP_DigestUpdate(EVP_MD_CTX * ctx, const void * d, size_t cnt);

c_proto int EVP_DigestInit(EVP_MD_CTX * ctx, const EVP_MD * type);

c_proto int EVP_DigestFinal(EVP_MD_CTX * ctx, unsigned char * md, unsigned int * s);

c_proto EVP_MD * EVP_MD_fetch(OSSL_LIB_CTX * ctx, const char * algorithm, const char * properties);

c_proto void EVP_MD_free(EVP_MD * md);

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

c_fwd struct stack_st_X509_CRL;

c_struct X509_algor_st {
  ASN1_OBJECT * algorithm;
  ASN1_TYPE * parameter;
};

c_fwd struct stack_st_X509_EXTENSION;

c_fwd struct stack_st_X509_ATTRIBUTE;

c_proto int X509_verify_cert(X509_STORE_CTX * ctx);

c_proto X509_STORE_CTX * X509_STORE_CTX_new(void);

c_proto void X509_STORE_CTX_free(X509_STORE_CTX * ctx);

c_proto int X509_STORE_CTX_init(X509_STORE_CTX * ctx, X509_STORE * trust_store, const X509 * target, struct stack_st_X509 * untrusted);

c_proto int X509_STORE_CTX_get_error(const X509_STORE_CTX * ctx);

c_proto struct stack_st_X509 * X509_STORE_CTX_get1_chain(const X509_STORE_CTX * ctx);

c_proto int X509_STORE_CTX_set_purpose(X509_STORE_CTX * ctx, int purpose);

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

c_pp "__attribute__((unused))"
c_fn static inline const OPENSSL_STACK * ossl_check_const_PKCS7_SIGNER_INFO_sk_type(const struct stack_st_PKCS7_SIGNER_INFO * sk) {
  return (const OPENSSL_STACK *)sk;
}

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

c_proto long PKCS7_ctrl(PKCS7 * p7, int cmd, long larg, char * parg);

c_proto int PKCS7_signatureVerify(BIO * bio, PKCS7 * p7, PKCS7_SIGNER_INFO * si, const X509 * signer);

c_proto BIO * PKCS7_dataInit(PKCS7 * p7, BIO * bio);

c_proto struct stack_st_PKCS7_SIGNER_INFO * PKCS7_get_signer_info(PKCS7 * p7);

c_proto const ASN1_TYPE * PKCS7_get_signed_attribute(const PKCS7_SIGNER_INFO * si, int nid);

c_proto struct stack_st_X509 * PKCS7_get0_signers(PKCS7 * p7, const struct stack_st_X509 * certs, int flags);

c_proto const char * X509_verify_cert_error_string(long n);

c_proto extern X509_ALGOR * X509_ALGOR_dup(const X509_ALGOR * a);

c_proto extern void X509_ALGOR_free(X509_ALGOR * a);

c_proto extern void X509_free(X509 * a);

c_proto const X509_NAME * X509_get_subject_name(const X509 * a);

c_proto int X509_up_ref(X509 * x);

c_proto void OSSL_STACK_OF_X509_free(struct stack_st_X509 * certs);

c_proto int X509_add_certs(struct stack_st_X509 * sk, const struct stack_st_X509 * certs, int flags);

c_proto int X509_NAME_cmp(const X509_NAME * a, const X509_NAME * b);

c_proto void * X509_get_ext_d2i(const X509 * x, int nid, int * crit, int * idx);

c_fwd struct ESS_signing_cert;

c_typedef struct ESS_signing_cert ESS_SIGNING_CERT;

c_fwd struct stack_st_ESS_CERT_ID;

c_fwd struct ESS_signing_cert_v2_st;

c_typedef struct ESS_signing_cert_v2_st ESS_SIGNING_CERT_V2;

c_fwd struct stack_st_ESS_CERT_ID_V2;

c_proto extern void ESS_SIGNING_CERT_free(ESS_SIGNING_CERT * a);

c_proto extern ESS_SIGNING_CERT * d2i_ESS_SIGNING_CERT(ESS_SIGNING_CERT * * a, const unsigned char * * in, long len);

c_proto extern void ESS_SIGNING_CERT_V2_free(ESS_SIGNING_CERT_V2 * a);

c_proto extern ESS_SIGNING_CERT_V2 * d2i_ESS_SIGNING_CERT_V2(ESS_SIGNING_CERT_V2 * * a, const unsigned char * * in, long len);

c_proto int OSSL_ESS_check_signing_certs(const ESS_SIGNING_CERT * ss, const ESS_SIGNING_CERT_V2 * ssv2, const struct stack_st_X509 * chain, int require_signing_cert);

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

c_pp "__attribute__((unused))"
c_fn static inline const OPENSSL_STACK * ossl_check_const_GENERAL_NAME_sk_type(const struct stack_st_GENERAL_NAME * sk) {
  return (const OPENSSL_STACK *)sk;
}

c_typedef struct stack_st_GENERAL_NAME GENERAL_NAMES;

c_fwd struct stack_st_POLICYINFO;

c_proto int GENERAL_NAME_cmp(GENERAL_NAME * a, GENERAL_NAME * b);

c_proto extern void GENERAL_NAMES_free(GENERAL_NAMES * a);

c_fwd struct TS_msg_imprint_st;

c_typedef struct TS_msg_imprint_st TS_MSG_IMPRINT;

c_fwd struct TS_accuracy_st;

c_typedef struct TS_accuracy_st TS_ACCURACY;

c_fwd struct TS_tst_info_st;

c_typedef struct TS_tst_info_st TS_TST_INFO;

c_fwd struct TS_status_info_st;

c_typedef struct TS_status_info_st TS_STATUS_INFO;

c_fwd struct TS_resp_st;

c_typedef struct TS_resp_st TS_RESP;

c_proto extern void TS_TST_INFO_free(TS_TST_INFO * a);

c_proto TS_TST_INFO * PKCS7_to_TS_TST_INFO(PKCS7 * token);

c_proto long TS_TST_INFO_get_version(const TS_TST_INFO * a);

c_proto int TS_RESP_verify_signature(PKCS7 * token, const struct stack_st_X509 * certs, X509_STORE * store, X509 * * signer_out);

c_fwd struct TS_verify_ctx;

c_typedef struct TS_verify_ctx TS_VERIFY_CTX;

c_proto void ERR_new(void);

c_proto void ERR_set_debug(const char * file, int line, const char * func);

c_proto void ERR_set_error(int lib, int reason, const char * fmt, ...);

c_proto char * ossl_sk_ASN1_UTF8STRING2text(struct stack_st_ASN1_UTF8STRING * text, const char * sep, size_t max_len);

c_proto int ossl_asprintf(char * * str, const char * format, ...);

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

c_struct TS_verify_ctx {
  unsigned int flags;
  X509_STORE * store;
  struct stack_st_X509 * certs;
  ASN1_OBJECT * policy;
  X509_ALGOR * md_alg;
  unsigned char * imprint;
  unsigned int imprint_len;
  BIO * data;
  ASN1_INTEGER * nonce;
  GENERAL_NAME * tsa_name;
};

c_proto static int ts_verify_cert(X509_STORE * store, struct stack_st_X509 * untrusted, X509 * signer, struct stack_st_X509 * * chain);

c_proto static int ts_check_signing_certs(const PKCS7_SIGNER_INFO * si, const struct stack_st_X509 * chain);

c_proto static int int_ts_RESP_verify_token(TS_VERIFY_CTX * ctx, PKCS7 * token, TS_TST_INFO * tst_info);

c_proto static int ts_check_status_info(TS_RESP * response);

c_proto static char * ts_get_status_text(struct stack_st_ASN1_UTF8STRING * text);

c_proto static int ts_check_policy(const ASN1_OBJECT * req_oid, const TS_TST_INFO * tst_info);

c_proto static int ts_compute_imprint(BIO * data, TS_TST_INFO * tst_info, X509_ALGOR * * md_alg, unsigned char * * imprint, unsigned int * imprint_len);

c_proto static int ts_check_imprints(X509_ALGOR * algor_a, const unsigned char * imprint_a, unsigned int len_a, TS_TST_INFO * tst_info);

c_proto static int ts_check_nonces(const ASN1_INTEGER * a, TS_TST_INFO * tst_info);

c_proto static int ts_check_signer_name(GENERAL_NAME * tsa_name, X509 * signer);

c_proto static int ts_find_name(struct stack_st_GENERAL_NAME * gen_names, GENERAL_NAME * name);

c_global static const char * ts_status_text[6] = { "granted", "grantedWithMods", "rejection", "waiting", "revocationWarning", "revocationNotification" };

c_struct c2lean_anon_1 {
  int code;
  const char * text;
};

c_global static const struct c2lean_anon_1 ts_failure_info[8] = { { 0, "badAlg" }, { 2, "badRequest" }, { 5, "badDataFormat" }, { 14, "timeNotAvailable" }, { 15, "unacceptedPolicy" }, { 16, "unacceptedExtension" }, { 17, "addInfoNotAvailable" }, { 25, "systemFailure" } };

c_fn static uint32_t ts_failure_mask(ASN1_BIT_STRING * bs) {
  uint32_t mask = 0;
  size_t i;
  for (i = 0; i < ((sizeof((ts_failure_info))) / (sizeof(((ts_failure_info)[0])))); i++)
    if (ASN1_BIT_STRING_get_bit(bs, ts_failure_info[i].code))
      mask |= 1U << i;
  return mask;
}

c_fn static const char * ts_failure_text(uint32_t mask, int idx) {
  return (mask & (1U << idx)) ? ts_failure_info[idx].text : "";
}

c_fn static const char * ts_failure_sep(uint32_t mask, int idx) {
  return (mask & (1U << idx)) && (mask & ((1U << idx) - 1)) ? "," : "";
}

c_fn int TS_RESP_verify_signature(PKCS7 * token, const struct stack_st_X509 * certs, X509_STORE * store, X509 * * signer_out) {
  struct stack_st_PKCS7_SIGNER_INFO * sinfos = ((void *)0);
  PKCS7_SIGNER_INFO * si;
  struct stack_st_X509 * untrusted = ((void *)0);
  struct stack_st_X509 * signers = ((void *)0);
  X509 * signer;
  struct stack_st_X509 * chain = ((void *)0);
  char buf[4096];
  int i;
  int j = 0;
  int ret = 0;
  BIO * p7bio = ((void *)0);
  if (!token) {
    (ERR_new(), ERR_set_debug("crypto/ts/ts_rsp_verify.c", 127, __func__), ERR_set_error)((47), (102), ((void *)0));
    goto err;
  }
  if (!(OBJ_obj2nid((token)->type) == 22)) {
    (ERR_new(), ERR_set_debug("crypto/ts/ts_rsp_verify.c", 131, __func__), ERR_set_error)((47), (114), ((void *)0));
    goto err;
  }
  sinfos = PKCS7_get_signer_info(token);
  if (!sinfos || OPENSSL_sk_num(ossl_check_const_PKCS7_SIGNER_INFO_sk_type(sinfos)) != 1) {
    (ERR_new(), ERR_set_debug("crypto/ts/ts_rsp_verify.c", 136, __func__), ERR_set_error)((47), (110), ((void *)0));
    goto err;
  }
  si = ((PKCS7_SIGNER_INFO *)OPENSSL_sk_value(ossl_check_const_PKCS7_SIGNER_INFO_sk_type(sinfos), (0)));
  if (PKCS7_ctrl(token, 2, 0, ((void *)0))) {
    (ERR_new(), ERR_set_debug("crypto/ts/ts_rsp_verify.c", 141, __func__), ERR_set_error)((47), (106), ((void *)0));
    goto err;
  }
  signers = PKCS7_get0_signers(token, certs, 0);
  if (!signers || OPENSSL_sk_num(ossl_check_const_X509_sk_type(signers)) != 1)
    goto err;
  signer = ((X509 *)OPENSSL_sk_value(ossl_check_const_X509_sk_type(signers), (0)));
  untrusted = ((struct stack_st_X509 *)OPENSSL_sk_set_thunks(OPENSSL_sk_set_copy_thunks(OPENSSL_sk_set_cmp_thunks(OPENSSL_sk_new_reserve(ossl_check_X509_compfunc_type(((void *)0)), (OPENSSL_sk_num(ossl_check_const_X509_sk_type(certs)) + OPENSSL_sk_num(ossl_check_const_X509_sk_type(token->d.sign->cert)))), sk_X509_cmpfunc_thunk), sk_X509_copyfunc_thunk), sk_X509_freefunc_thunk));
  if (untrusted == ((void *)0) || !X509_add_certs(untrusted, certs, 0) || !X509_add_certs(untrusted, token->d.sign->cert, 0))
    goto err;
  if (!ts_verify_cert(store, untrusted, signer, &chain))
    goto err;
  if (!ts_check_signing_certs(si, chain))
    goto err;
  p7bio = PKCS7_dataInit(token, ((void *)0));
  while ((i = BIO_read(p7bio, buf, (sizeof((buf))))) > 0)
    continue;
  j = PKCS7_signatureVerify(p7bio, token, si, signer);
  if (j <= 0) {
    (ERR_new(), ERR_set_debug("crypto/ts/ts_rsp_verify.c", 171, __func__), ERR_set_error)((47), (109), ((void *)0));
    goto err;
  }
  if (signer_out) {
    if (!X509_up_ref(signer))
      goto err;
    *signer_out = signer;
  }
  ret = 1;
  err:
  BIO_free_all(p7bio);
  OPENSSL_sk_free(ossl_check_X509_sk_type(untrusted));
  OSSL_STACK_OF_X509_free(chain);
  OPENSSL_sk_free(ossl_check_X509_sk_type(signers));
  return ret;
}

c_fn static int ts_verify_cert(X509_STORE * store, struct stack_st_X509 * untrusted, X509 * signer, struct stack_st_X509 * * chain) {
  X509_STORE_CTX * cert_ctx = ((void *)0);
  int i;
  int ret = 0;
  *chain = ((void *)0);
  cert_ctx = X509_STORE_CTX_new();
  if (cert_ctx == ((void *)0)) {
    (ERR_new(), ERR_set_debug("crypto/ts/ts_rsp_verify.c", 206, __func__), ERR_set_error)((47), ((11 | (2 << 18L))), ((void *)0));
    goto err;
  }
  if (!X509_STORE_CTX_init(cert_ctx, store, signer, untrusted))
    goto end;
  X509_STORE_CTX_set_purpose(cert_ctx, 9);
  i = X509_verify_cert(cert_ctx);
  if (i <= 0) {
    int j = X509_STORE_CTX_get_error(cert_ctx);
    (ERR_new(), ERR_set_debug("crypto/ts/ts_rsp_verify.c", 215, __func__), ERR_set_error)(47, 100, "Verify error:%s", X509_verify_cert_error_string(j));
    goto err;
  }
  *chain = X509_STORE_CTX_get1_chain(cert_ctx);
  ret = 1;
  goto end;
  err:
  ret = 0;
  end:
  X509_STORE_CTX_free(cert_ctx);
  return ret;
}

c_fn static ESS_SIGNING_CERT * ossl_ess_get_signing_cert(const PKCS7_SIGNER_INFO * si) {
  const ASN1_TYPE * attr;
  const unsigned char * p;
  size_t len;
  attr = PKCS7_get_signed_attribute(si, 223);
  if (attr == ((void *)0) || attr->type != 16)
    return ((void *)0);
  p = ASN1_STRING_get0_data(attr->value.sequence);
  len = ASN1_STRING_get_length(attr->value.sequence);
  if (len > 2147483647)
    return ((void *)0);
  return d2i_ESS_SIGNING_CERT(((void *)0), &p, (int)len);
}

c_fn static ESS_SIGNING_CERT_V2 * ossl_ess_get_signing_cert_v2(const PKCS7_SIGNER_INFO * si) {
  const ASN1_TYPE * attr;
  const unsigned char * p;
  size_t len;
  attr = PKCS7_get_signed_attribute(si, 1086);
  if (attr == ((void *)0) || attr->type != 16)
    return ((void *)0);
  p = ASN1_STRING_get0_data(attr->value.sequence);
  len = ASN1_STRING_get_length(attr->value.sequence);
  if (len > 2147483647)
    return ((void *)0);
  return d2i_ESS_SIGNING_CERT_V2(((void *)0), &p, (int)len);
}

c_fn static int ts_check_signing_certs(const PKCS7_SIGNER_INFO * si, const struct stack_st_X509 * chain) {
  ESS_SIGNING_CERT * ss = ossl_ess_get_signing_cert(si);
  ESS_SIGNING_CERT_V2 * ssv2 = ossl_ess_get_signing_cert_v2(si);
  int ret = OSSL_ESS_check_signing_certs(ss, ssv2, chain, 1) > 0;
  ESS_SIGNING_CERT_free(ss);
  ESS_SIGNING_CERT_V2_free(ssv2);
  return ret;
}

c_fn int TS_RESP_verify_response(TS_VERIFY_CTX * ctx, TS_RESP * response) {
  PKCS7 * token = response->token;
  TS_TST_INFO * tst_info = response->tst_info;
  int ret = 0;
  if (!ts_check_status_info(response))
    goto err;
  if (token == ((void *)0) || tst_info == ((void *)0)) {
    (ERR_new(), ERR_set_debug("crypto/ts/ts_rsp_verify.c", 290, __func__), ERR_set_error)((47), (130), ((void *)0));
    goto err;
  }
  if (!int_ts_RESP_verify_token(ctx, token, tst_info))
    goto err;
  ret = 1;
  err:
  return ret;
}

c_fn int TS_RESP_verify_token(TS_VERIFY_CTX * ctx, PKCS7 * token) {
  TS_TST_INFO * tst_info = PKCS7_to_TS_TST_INFO(token);
  int ret = 0;
  if (tst_info) {
    ret = int_ts_RESP_verify_token(ctx, token, tst_info);
    TS_TST_INFO_free(tst_info);
  }
  return ret;
}

c_fn static int int_ts_RESP_verify_token(TS_VERIFY_CTX * ctx, PKCS7 * token, TS_TST_INFO * tst_info) {
  X509 * signer = ((void *)0);
  GENERAL_NAME * tsa_name;
  X509_ALGOR * md_alg = ((void *)0);
  unsigned char * imprint = ((void *)0);
  unsigned int imprint_len = 0;
  int ret = 0;
  int flags = ctx->flags;
  if (token == ((void *)0) || tst_info == ((void *)0)) {
    (ERR_new(), ERR_set_debug("crypto/ts/ts_rsp_verify.c", 340, __func__), ERR_set_error)((47), (130), ((void *)0));
    goto err;
  }
  tsa_name = tst_info->tsa;
  if (((flags & (1U << 6)) && tsa_name != ((void *)0)) || (flags & (1U << 7))) {
    flags |= (1U << 0);
  }
  if ((flags & (1U << 0)) && !TS_RESP_verify_signature(token, ctx->certs, ctx->store, &signer))
    goto err;
  if ((flags & (1U << 1)) && TS_TST_INFO_get_version(tst_info) != 1) {
    (ERR_new(), ERR_set_debug("crypto/ts/ts_rsp_verify.c", 356, __func__), ERR_set_error)((47), (113), ((void *)0));
    goto err;
  }
  if ((flags & (1U << 2)) && !ts_check_policy(ctx->policy, tst_info))
    goto err;
  if ((flags & (1U << 3)) && !ts_check_imprints(ctx->md_alg, ctx->imprint, ctx->imprint_len, tst_info))
    goto err;
  if ((flags & (1U << 4)) && (!ts_compute_imprint(ctx->data, tst_info, &md_alg, &imprint, &imprint_len) || !ts_check_imprints(md_alg, imprint, imprint_len, tst_info)))
    goto err;
  if ((flags & (1U << 5)) && !ts_check_nonces(ctx->nonce, tst_info))
    goto err;
  if ((flags & (1U << 6)) && tsa_name && !ts_check_signer_name(tsa_name, signer)) {
    (ERR_new(), ERR_set_debug("crypto/ts/ts_rsp_verify.c", 376, __func__), ERR_set_error)((47), (111), ((void *)0));
    goto err;
  }
  if ((flags & (1U << 7)) && !ts_check_signer_name(ctx->tsa_name, signer)) {
    (ERR_new(), ERR_set_debug("crypto/ts/ts_rsp_verify.c", 381, __func__), ERR_set_error)((47), (112), ((void *)0));
    goto err;
  }
  ret = 1;
  err:
  X509_free(signer);
  X509_ALGOR_free(md_alg);
  CRYPTO_free(imprint, "crypto/ts/ts_rsp_verify.c", 389);
  return ret;
}

c_fn static int ts_check_status_info(TS_RESP * response) {
  TS_STATUS_INFO * info = response->status_info;
  long status = ASN1_INTEGER_get(info->status);
  const char * status_text = ((void *)0);
  const char * mfail_msg = ((void *)0);
  char * embedded_status_text = ((void *)0);
  char * failure_text = ((void *)0);
  uint32_t mask;
  if (status == 0 || status == 1)
    return 1;
  if (0 <= status && status < (long)((sizeof((ts_status_text))) / (sizeof(((ts_status_text)[0])))))
    status_text = ts_status_text[status];
  else
    status_text = "unknown code";
  if (OPENSSL_sk_num(ossl_check_const_ASN1_UTF8STRING_sk_type(info->text)) > 0 && (embedded_status_text = ts_get_status_text(info->text)) == ((void *)0))
    return 0;
  mask = info->failure_info != ((void *)0) ? ts_failure_mask(info->failure_info) : 0;
  if (mask != 0 && ossl_asprintf(&failure_text, "%s%s%s%s%s%s%s%s%s%s%s%s%s%s%s", ts_failure_text(mask, 0), ts_failure_sep(mask, 1), ts_failure_text(mask, 1), ts_failure_sep(mask, 2), ts_failure_text(mask, 2), ts_failure_sep(mask, 3), ts_failure_text(mask, 3), ts_failure_sep(mask, 4), ts_failure_text(mask, 4), ts_failure_sep(mask, 5), ts_failure_text(mask, 5), ts_failure_sep(mask, 6), ts_failure_text(mask, 6), ts_failure_sep(mask, 7), ts_failure_text(mask, 7)) < 0)
    mfail_msg = "unable to display, malloc failed";
  (ERR_new(), ERR_set_debug("crypto/ts/ts_rsp_verify.c", 432, __func__), ERR_set_error)(47, 107, "status code: %s, status text: %s, failure codes: %s", status_text, embedded_status_text != ((void *)0) ? embedded_status_text : "unspecified", failure_text != ((void *)0) ? failure_text : mfail_msg != ((void *)0) ? mfail_msg : "unspecified");
  CRYPTO_free(embedded_status_text, "crypto/ts/ts_rsp_verify.c", 438);
  CRYPTO_free(failure_text, "crypto/ts/ts_rsp_verify.c", 439);
  return 0;
}

c_fn static char * ts_get_status_text(struct stack_st_ASN1_UTF8STRING * text) {
  return ossl_sk_ASN1_UTF8STRING2text(text, "/", (1024 * 1024));
}

c_fn static int ts_check_policy(const ASN1_OBJECT * req_oid, const TS_TST_INFO * tst_info) {
  const ASN1_OBJECT * resp_oid = tst_info->policy_id;
  if (OBJ_cmp(req_oid, resp_oid) != 0) {
    (ERR_new(), ERR_set_debug("crypto/ts/ts_rsp_verify.c", 455, __func__), ERR_set_error)((47), (108), ((void *)0));
    return 0;
  }
  return 1;
}

c_fn static int ts_compute_imprint(BIO * data, TS_TST_INFO * tst_info, X509_ALGOR * * md_alg, unsigned char * * imprint, unsigned int * imprint_len) {
  TS_MSG_IMPRINT * msg_imprint = tst_info->msg_imprint;
  X509_ALGOR * md_alg_resp = msg_imprint->hash_algo;
  EVP_MD * md = ((void *)0);
  EVP_MD_CTX * md_ctx = ((void *)0);
  unsigned char buffer[4096];
  char name[50];
  int length;
  *md_alg = ((void *)0);
  *imprint = ((void *)0);
  if ((*md_alg = X509_ALGOR_dup(md_alg_resp)) == ((void *)0))
    goto err;
  OBJ_obj2txt(name, (sizeof((name))), md_alg_resp->algorithm, 0);
  md = EVP_MD_fetch(((void *)0), name, ((void *)0));
  if (md == ((void *)0)) {
    goto err;
  }
  length = EVP_MD_get_size(md);
  if (length <= 0)
    goto err;
  *imprint_len = length;
  if ((*imprint = CRYPTO_malloc(*imprint_len, "crypto/ts/ts_rsp_verify.c", 491)) == ((void *)0))
    goto err;
  md_ctx = EVP_MD_CTX_new();
  if (md_ctx == ((void *)0)) {
    (ERR_new(), ERR_set_debug("crypto/ts/ts_rsp_verify.c", 496, __func__), ERR_set_error)((47), ((6 | (2 << 18L))), ((void *)0));
    goto err;
  }
  if (!EVP_DigestInit(md_ctx, md))
    goto err;
  EVP_MD_free(md);
  md = ((void *)0);
  while ((length = BIO_read(data, buffer, (sizeof((buffer))))) > 0) {
    if (!EVP_DigestUpdate(md_ctx, buffer, length))
      goto err;
  }
  if (!EVP_DigestFinal(md_ctx, *imprint, ((void *)0)))
    goto err;
  EVP_MD_CTX_free(md_ctx);
  return 1;
  err:
  EVP_MD_CTX_free(md_ctx);
  EVP_MD_free(md);
  X509_ALGOR_free(*md_alg);
  *md_alg = ((void *)0);
  CRYPTO_free(*imprint, "crypto/ts/ts_rsp_verify.c", 517);
  *imprint_len = 0;
  *imprint = 0;
  return 0;
}

c_fn static int ts_check_imprints(X509_ALGOR * algor_a, const unsigned char * imprint_a, unsigned int len_a, TS_TST_INFO * tst_info) {
  TS_MSG_IMPRINT * b = tst_info->msg_imprint;
  X509_ALGOR * algor_b = b->hash_algo;
  int ret = 0;
  size_t len;
  if (algor_a) {
    if (OBJ_cmp(algor_a->algorithm, algor_b->algorithm))
      goto err;
    if ((algor_a->parameter && ASN1_TYPE_get(algor_a->parameter) != 5) || (algor_b->parameter && ASN1_TYPE_get(algor_b->parameter) != 5))
      goto err;
  }
  if (imprint_a == ((void *)0))
    goto err;
  len = ASN1_STRING_get_length(b->hashed_msg);
  if (len > 2147483647)
    goto err;
  ret = len_a == (unsigned int)len && memcmp(imprint_a, ASN1_STRING_get0_data(b->hashed_msg), len) == 0;
  err:
  if (!ret)
    (ERR_new(), ERR_set_debug("crypto/ts/ts_rsp_verify.c", 554, __func__), ERR_set_error)((47), (103), ((void *)0));
  return ret;
}

c_fn static int ts_check_nonces(const ASN1_INTEGER * a, TS_TST_INFO * tst_info) {
  const ASN1_INTEGER * b = tst_info->nonce;
  if (!b) {
    (ERR_new(), ERR_set_debug("crypto/ts/ts_rsp_verify.c", 563, __func__), ERR_set_error)((47), (105), ((void *)0));
    return 0;
  }
  if (a == ((void *)0) || ASN1_INTEGER_cmp(a, b) != 0) {
    (ERR_new(), ERR_set_debug("crypto/ts/ts_rsp_verify.c", 569, __func__), ERR_set_error)((47), (104), ((void *)0));
    return 0;
  }
  return 1;
}

c_fn static int ts_check_signer_name(GENERAL_NAME * tsa_name, X509 * signer) {
  struct stack_st_GENERAL_NAME * gen_names = ((void *)0);
  int idx = -1;
  int found = 0;
  if (tsa_name == ((void *)0) || signer == ((void *)0))
    return 0;
  if (tsa_name->type == 4 && X509_NAME_cmp((tsa_name->d.dirn), (X509_get_subject_name(signer))) == 0)
    return 1;
  gen_names = X509_get_ext_d2i(signer, 85, ((void *)0), &idx);
  while (gen_names != ((void *)0)) {
    found = ts_find_name(gen_names, tsa_name) >= 0;
    if (found)
      break;
    GENERAL_NAMES_free(gen_names);
    gen_names = X509_get_ext_d2i(signer, 85, ((void *)0), &idx);
  }
  GENERAL_NAMES_free(gen_names);
  return found;
}

c_fn static int ts_find_name(struct stack_st_GENERAL_NAME * gen_names, GENERAL_NAME * name) {
  int i;
  int found;
  for (i = 0, found = 0; !found && i < OPENSSL_sk_num(ossl_check_const_GENERAL_NAME_sk_type(gen_names)); ++i) {
    GENERAL_NAME * current = ((GENERAL_NAME *)OPENSSL_sk_value(ossl_check_const_GENERAL_NAME_sk_type(gen_names), (i)));
    found = GENERAL_NAME_cmp(current, name) == 0;
  }
  return found ? i - 1 : -1;
}

c_tu_end sourceTU

end OpenSSL.CryptoTs.TsRspVerify
