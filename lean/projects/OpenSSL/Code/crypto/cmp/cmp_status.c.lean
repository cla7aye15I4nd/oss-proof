import C99.DSL

set_option maxRecDepth 2000000
set_option maxHeartbeats 0

namespace OpenSSL.CryptoCmp.CmpStatus

open C99

c_tu_begin sourceTU "crypto/cmp/cmp_status.c"


c_typedef unsigned long size_t;

c_typedef unsigned int __uint32_t;

c_typedef unsigned long __uint64_t;

c_typedef long __time_t;

c_pp "extern int snprintf(char *restrict, size_t, const char *restrict, ...) __attribute__((nothrow));"
c_proto extern int snprintf(char * __s, size_t __maxlen, const char * __format, ...);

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

c_proto int OPENSSL_sk_push(OPENSSL_STACK * st, const void * data);

c_typedef __uint32_t uint32_t;

c_typedef __uint64_t uint64_t;

c_typedef __time_t time_t;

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

c_fwd struct bio_st;

c_typedef struct bio_st BIO;

c_fwd struct buf_mem_st;

c_typedef struct buf_mem_st BUF_MEM;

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

c_fwd struct X509_pubkey_st;

c_typedef struct X509_pubkey_st X509_PUBKEY;

c_fwd struct x509_store_st;

c_typedef struct x509_store_st X509_STORE;

c_fwd struct X509_POLICY_CACHE_st;

c_typedef struct X509_POLICY_CACHE_st X509_POLICY_CACHE;

c_fwd struct AUTHORITY_KEYID_st;

c_typedef struct AUTHORITY_KEYID_st AUTHORITY_KEYID;

c_fwd struct NAME_CONSTRAINTS_st;

c_typedef struct NAME_CONSTRAINTS_st NAME_CONSTRAINTS;

c_fwd struct crypto_ex_data_st;

c_typedef struct crypto_ex_data_st CRYPTO_EX_DATA;

c_fwd struct ossl_http_req_ctx_st;

c_typedef struct ossl_http_req_ctx_st OSSL_HTTP_REQ_CTX;

c_fwd struct ossl_lib_ctx_st;

c_typedef struct ossl_lib_ctx_st OSSL_LIB_CTX;

c_typedef void CRYPTO_RWLOCK;

c_fwd struct stack_st_void;

c_struct crypto_ex_data_st {
  OSSL_LIB_CTX * ctx;
  struct stack_st_void * sk;
};

c_fwd struct stack_st_void;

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

c_proto size_t ASN1_STRING_get_length(const ASN1_STRING * x);

c_proto const unsigned char * ASN1_STRING_get0_data(const ASN1_STRING * x);

c_proto extern ASN1_BIT_STRING * ASN1_BIT_STRING_new(void);

c_proto int ASN1_BIT_STRING_set_bit(ASN1_BIT_STRING * a, int n, int value);

c_proto int ASN1_BIT_STRING_get_bit(const ASN1_BIT_STRING * a, int n);

c_fwd struct stack_st_ASN1_INTEGER;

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
c_fn static inline const OPENSSL_STACK * ossl_check_const_ASN1_UTF8STRING_sk_type(const struct stack_st_ASN1_UTF8STRING * sk) {
  return (const OPENSSL_STACK *)sk;
}

c_pp "__attribute__((unused))"
c_fn static inline OPENSSL_STACK * ossl_check_ASN1_UTF8STRING_sk_type(struct stack_st_ASN1_UTF8STRING * sk) {
  return (OPENSSL_STACK *)sk;
}

c_proto extern ASN1_UTF8STRING * ASN1_UTF8STRING_new(void);

c_proto extern void ASN1_UTF8STRING_free(ASN1_UTF8STRING * a);

c_proto int ASN1_INTEGER_set(ASN1_INTEGER * a, long v);

c_proto long ASN1_INTEGER_get(const ASN1_INTEGER * a);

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

c_fwd struct stack_st_X509_EXTENSION;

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

c_typedef BIO * (*OSSL_HTTP_bio_cb_t)(BIO *, void *, int, int);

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

c_fwd struct stack_st_POLICYINFO;

c_typedef struct stack_st_POLICYINFO CERTIFICATEPOLICIES;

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

c_fwd struct stack_st_OSSL_CRMF_MSG;

c_fwd struct ossl_crmf_certid_st;

c_typedef struct ossl_crmf_certid_st OSSL_CRMF_CERTID;

c_fwd struct stack_st_OSSL_CRMF_CERTID;

c_typedef struct stack_st_OSSL_CRMF_MSG OSSL_CRMF_MSGS;

c_typedef int OSSL_CMP_severity;

c_typedef int (*OSSL_CMP_log_cb_t)(const char *, const char *, int, OSSL_CMP_severity, const char *);

c_typedef ASN1_BIT_STRING OSSL_CMP_PKIFAILUREINFO;

c_typedef ASN1_INTEGER OSSL_CMP_PKISTATUS;

c_fwd struct ossl_cmp_ctx_st;

c_typedef struct ossl_cmp_ctx_st OSSL_CMP_CTX;

c_fwd struct ossl_cmp_pkiheader_st;

c_typedef struct ossl_cmp_pkiheader_st OSSL_CMP_PKIHEADER;

c_fwd struct ossl_cmp_msg_st;

c_typedef struct ossl_cmp_msg_st OSSL_CMP_MSG;

c_fwd struct stack_st_OSSL_CMP_CERTSTATUS;

c_fwd struct stack_st_OSSL_CMP_ITAV;

c_fwd struct ossl_cmp_revrepcontent_st;

c_typedef struct ossl_cmp_revrepcontent_st OSSL_CMP_REVREPCONTENT;

c_fwd struct ossl_cmp_pkisi_st;

c_typedef struct ossl_cmp_pkisi_st OSSL_CMP_PKISI;

c_proto extern OSSL_CMP_PKISI * OSSL_CMP_PKISI_new(void);

c_proto extern void OSSL_CMP_PKISI_free(OSSL_CMP_PKISI * a);

c_fwd struct stack_st_OSSL_CMP_PKISI;

c_fwd struct ossl_cmp_certrepmessage_st;

c_typedef struct ossl_cmp_certrepmessage_st OSSL_CMP_CERTREPMESSAGE;

c_fwd struct stack_st_OSSL_CMP_POLLREP;

c_typedef struct stack_st_OSSL_CMP_POLLREP OSSL_CMP_POLLREPCONTENT;

c_fwd struct stack_st_OSSL_CMP_CERTRESPONSE;

c_typedef struct stack_st_ASN1_UTF8STRING OSSL_CMP_PKIFREETEXT;

c_typedef OSSL_CMP_MSG * (*OSSL_CMP_transfer_cb_t)(OSSL_CMP_CTX *, const OSSL_CMP_MSG *);

c_typedef int (*OSSL_CMP_certConf_cb_t)(OSSL_CMP_CTX *, X509 *, int, const char * *);

c_proto int OSSL_CMP_CTX_get_status(const OSSL_CMP_CTX * ctx);

c_proto OSSL_CMP_PKIFREETEXT * OSSL_CMP_CTX_get0_statusString(const OSSL_CMP_CTX * ctx);

c_proto int OSSL_CMP_CTX_get_failInfoCode(const OSSL_CMP_CTX * ctx);

c_proto void ERR_new(void);

c_proto void ERR_set_debug(const char * file, int line, const char * func);

c_proto void ERR_set_error(int lib, int reason, const char * fmt, ...);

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

c_proto int ossl_asn1_string_set1_string(ASN1_STRING * str, const char * c_string);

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

c_struct ossl_cmp_ctx_st {
  OSSL_LIB_CTX * libctx;
  char * propq;
  OSSL_CMP_log_cb_t log_cb;
  OSSL_CMP_severity log_verbosity;
  OSSL_CMP_transfer_cb_t transfer_cb;
  void * transfer_cb_arg;
  OSSL_HTTP_REQ_CTX * http_ctx;
  char * serverPath;
  char * server;
  int serverPort;
  char * proxy;
  char * no_proxy;
  int keep_alive;
  int msg_timeout;
  int total_timeout;
  int tls_used;
  time_t end_time;
  OSSL_HTTP_bio_cb_t http_cb;
  void * http_cb_arg;
  int unprotectedErrors;
  int nonmatchedErrorNonces;
  int noCacheExtraCerts;
  X509 * srvCert;
  X509 * validatedPeerCert;
  X509_NAME * expected_sender;
  X509_STORE * trusted;
  struct stack_st_X509 * untrusted;
  int ignore_keyusage;
  int permitTAInExtraCertsForIR;
  int unprotectedSend;
  X509 * cert;
  struct stack_st_X509 * chain;
  EVP_PKEY * pkey;
  ASN1_OCTET_STRING * referenceValue;
  ASN1_OCTET_STRING * secretValue;
  size_t pbm_slen;
  EVP_MD * pbm_owf;
  int pbm_itercnt;
  int pbm_mac;
  X509_NAME * recipient;
  EVP_MD * digest;
  ASN1_OCTET_STRING * transactionID;
  ASN1_OCTET_STRING * senderNonce;
  ASN1_OCTET_STRING * recipNonce;
  ASN1_OCTET_STRING * first_senderNonce;
  ASN1_UTF8STRING * freeText;
  struct stack_st_OSSL_CMP_ITAV * geninfo_ITAVs;
  int implicitConfirm;
  int disableConfirm;
  struct stack_st_X509 * extraCertsOut;
  EVP_PKEY * newPkey;
  int newPkey_priv;
  X509_NAME * issuer;
  ASN1_INTEGER * serialNumber;
  int days;
  X509_NAME * subjectName;
  struct stack_st_GENERAL_NAME * subjectAltNames;
  int SubjectAltName_nodefault;
  int setSubjectAltNameCritical;
  X509_EXTENSIONS * reqExtensions;
  CERTIFICATEPOLICIES * policies;
  int setPoliciesCritical;
  int popoMethod;
  X509 * oldCert;
  X509_REQ * p10CSR;
  int revocationReason;
  struct stack_st_OSSL_CMP_ITAV * genm_ITAVs;
  int status;
  OSSL_CMP_PKIFREETEXT * statusString;
  int failInfoCode;
  X509 * newCert;
  struct stack_st_X509 * newChain;
  struct stack_st_X509 * caPubs;
  struct stack_st_X509 * extraCertsIn;
  OSSL_CMP_certConf_cb_t certConf_cb;
  void * certConf_cb_arg;
};

c_struct ossl_cmp_revanncontent_st {
  ASN1_INTEGER * status;
  OSSL_CRMF_CERTID * certId;
  ASN1_GENERALIZEDTIME * willBeRevokedAt;
  ASN1_GENERALIZEDTIME * badSinceDate;
  X509_EXTENSIONS * crlDetails;
};

c_typedef struct ossl_cmp_revanncontent_st OSSL_CMP_REVANNCONTENT;

c_struct ossl_cmp_cakeyupdanncontent_st {
  X509 * oldWithNew;
  X509 * newWithOld;
  X509 * newWithNew;
};

c_typedef struct ossl_cmp_cakeyupdanncontent_st OSSL_CMP_CAKEYUPDANNCONTENT;

c_fwd struct stack_st_OSSL_CMP_MSG;

c_typedef struct stack_st_OSSL_CMP_MSG OSSL_CMP_MSGS;

c_struct ossl_cmp_pkisi_st {
  OSSL_CMP_PKISTATUS * status;
  OSSL_CMP_PKIFREETEXT * statusString;
  OSSL_CMP_PKIFAILUREINFO * failInfo;
};

c_fwd struct stack_st_OSSL_CMP_REVDETAILS;

c_struct ossl_cmp_revrepcontent_st {
  struct stack_st_OSSL_CMP_PKISI * status;
  struct stack_st_OSSL_CRMF_CERTID * revCerts;
  struct stack_st_X509_CRL * crls;
};

c_fwd struct stack_st_OSSL_CMP_CERTIFIEDKEYPAIR;

c_struct ossl_cmp_keyrecrepcontent_st {
  OSSL_CMP_PKISI * status;
  X509 * newSigCert;
  struct stack_st_X509 * caCerts;
  struct stack_st_OSSL_CMP_CERTIFIEDKEYPAIR * keyPairHist;
};

c_typedef struct ossl_cmp_keyrecrepcontent_st OSSL_CMP_KEYRECREPCONTENT;

c_struct ossl_cmp_errormsgcontent_st {
  OSSL_CMP_PKISI * pKIStatusInfo;
  ASN1_INTEGER * errorCode;
  OSSL_CMP_PKIFREETEXT * errorDetails;
};

c_typedef struct ossl_cmp_errormsgcontent_st OSSL_CMP_ERRORMSGCONTENT;

c_typedef struct stack_st_OSSL_CMP_CERTSTATUS OSSL_CMP_CERTCONFIRMCONTENT;

c_struct ossl_cmp_certrepmessage_st {
  struct stack_st_X509 * caPubs;
  struct stack_st_OSSL_CMP_CERTRESPONSE * response;
};

c_fwd struct stack_st_OSSL_CMP_POLLREQ;

c_typedef struct stack_st_OSSL_CMP_POLLREQ OSSL_CMP_POLLREQCONTENT;

c_struct ossl_cmp_pkiheader_st {
  ASN1_INTEGER * pvno;
  GENERAL_NAME * sender;
  GENERAL_NAME * recipient;
  ASN1_GENERALIZEDTIME * messageTime;
  X509_ALGOR * protectionAlg;
  ASN1_OCTET_STRING * senderKID;
  ASN1_OCTET_STRING * recipKID;
  ASN1_OCTET_STRING * transactionID;
  ASN1_OCTET_STRING * senderNonce;
  ASN1_OCTET_STRING * recipNonce;
  OSSL_CMP_PKIFREETEXT * freeText;
  struct stack_st_OSSL_CMP_ITAV * generalInfo;
};

c_fwd struct stack_st_OSSL_CMP_CHALLENGE;

c_typedef struct stack_st_OSSL_CMP_CHALLENGE OSSL_CMP_POPODECKEYCHALLCONTENT;

c_typedef struct stack_st_ASN1_INTEGER OSSL_CMP_POPODECKEYRESPCONTENT;

c_typedef struct stack_st_OSSL_CMP_REVDETAILS OSSL_CMP_REVREQCONTENT;

c_typedef struct stack_st_X509_CRL OSSL_CMP_CRLANNCONTENT;

c_typedef struct stack_st_OSSL_CMP_ITAV OSSL_CMP_GENMSGCONTENT;

c_typedef struct stack_st_OSSL_CMP_ITAV OSSL_CMP_GENREPCONTENT;

c_struct ossl_cmp_pkibody_st {
  int type;
  union {
    OSSL_CRMF_MSGS * ir;
    OSSL_CMP_CERTREPMESSAGE * ip;
    OSSL_CRMF_MSGS * cr;
    OSSL_CMP_CERTREPMESSAGE * cp;
    X509_REQ * p10cr;
    OSSL_CMP_POPODECKEYCHALLCONTENT * popdecc;
    OSSL_CMP_POPODECKEYRESPCONTENT * popdecr;
    OSSL_CRMF_MSGS * kur;
    OSSL_CMP_CERTREPMESSAGE * kup;
    OSSL_CRMF_MSGS * krr;
    OSSL_CMP_KEYRECREPCONTENT * krp;
    OSSL_CMP_REVREQCONTENT * rr;
    OSSL_CMP_REVREPCONTENT * rp;
    OSSL_CRMF_MSGS * ccr;
    OSSL_CMP_CERTREPMESSAGE * ccp;
    OSSL_CMP_CAKEYUPDANNCONTENT * ckuann;
    X509 * cann;
    OSSL_CMP_REVANNCONTENT * rann;
    OSSL_CMP_CRLANNCONTENT * crlann;
    ASN1_TYPE * pkiconf;
    OSSL_CMP_MSGS * nested;
    OSSL_CMP_GENMSGCONTENT * genm;
    OSSL_CMP_GENREPCONTENT * genp;
    OSSL_CMP_ERRORMSGCONTENT * error;
    OSSL_CMP_CERTCONFIRMCONTENT * certConf;
    OSSL_CMP_POLLREQCONTENT * pollReq;
    OSSL_CMP_POLLREPCONTENT * pollRep;
  } value;
};

c_typedef struct ossl_cmp_pkibody_st OSSL_CMP_PKIBODY;

c_struct ossl_cmp_msg_st {
  OSSL_CMP_PKIHEADER * header;
  OSSL_CMP_PKIBODY * body;
  ASN1_BIT_STRING * protection;
  struct stack_st_X509 * extraCerts;
  OSSL_LIB_CTX * libctx;
  char * propq;
};

c_proto int ossl_cmp_asn1_get_int(const ASN1_INTEGER * a);

c_proto const char * ossl_cmp_PKIStatus_to_string(int status);

c_proto int ossl_cmp_pkisi_get_pkifailureinfo(const OSSL_CMP_PKISI * si);

c_fn int ossl_cmp_pkisi_get_status(const OSSL_CMP_PKISI * si) {
  int res;
  if (!__builtin_expect(!!((si != ((void *)0) && si->status != ((void *)0)) != 0), 1))
    return -1;
  res = ossl_cmp_asn1_get_int(si->status);
  return res == -2 ? -1 : res;
}

c_fn const char * ossl_cmp_PKIStatus_to_string(int status) {
  switch (status) {
  case 0:
    return "PKIStatus: accepted";
  case 1:
    return "PKIStatus: granted with modifications";
  case 2:
    return "PKIStatus: rejection";
  case 3:
    return "PKIStatus: waiting";
  case 4:
    return "PKIStatus: revocation warning - a revocation of the cert is imminent";
  case 5:
    return "PKIStatus: revocation notification - a revocation of the cert has occurred";
  case 6:
    return "PKIStatus: key update warning - update already done for the cert";
  default:
    (ERR_new(), ERR_set_debug("crypto/cmp/cmp_status.c", 48, __func__), ERR_set_error)(58, 107, "PKIStatus: invalid=%d", status);
  return ((void *)0);
  }
}

c_fn OSSL_CMP_PKIFREETEXT * ossl_cmp_pkisi_get0_statusString(const OSSL_CMP_PKISI * si) {
  if (!__builtin_expect(!!((si != ((void *)0)) != 0), 1))
    return ((void *)0);
  return si->statusString;
}

c_fn int ossl_cmp_pkisi_get_pkifailureinfo(const OSSL_CMP_PKISI * si) {
  int i;
  int res = 0;
  if (!__builtin_expect(!!((si != ((void *)0)) != 0), 1))
    return -1;
  if (si->failInfo != ((void *)0))
    for (i = 0; i <= 26; i++)
      if (ASN1_BIT_STRING_get_bit(si->failInfo, i))
        res |= 1 << i;
  return res;
}

c_fn static const char * CMP_PKIFAILUREINFO_to_string(int number) {
  switch (number) {
  case 0:
    return "badAlg";
  case 1:
    return "badMessageCheck";
  case 2:
    return "badRequest";
  case 3:
    return "badTime";
  case 4:
    return "badCertId";
  case 5:
    return "badDataFormat";
  case 6:
    return "wrongAuthority";
  case 7:
    return "incorrectData";
  case 8:
    return "missingTimeStamp";
  case 9:
    return "badPOP";
  case 10:
    return "certRevoked";
  case 11:
    return "certConfirmed";
  case 12:
    return "wrongIntegrity";
  case 13:
    return "badRecipientNonce";
  case 14:
    return "timeNotAvailable";
  case 15:
    return "unacceptedPolicy";
  case 16:
    return "unacceptedExtension";
  case 17:
    return "addInfoNotAvailable";
  case 18:
    return "badSenderNonce";
  case 19:
    return "badCertTemplate";
  case 20:
    return "signerNotTrusted";
  case 21:
    return "transactionIdInUse";
  case 22:
    return "unsupportedVersion";
  case 23:
    return "notAuthorized";
  case 24:
    return "systemUnavail";
  case 25:
    return "systemFailure";
  case 26:
    return "duplicateCertReq";
  default:
    return ((void *)0);
  }
}

c_fn int ossl_cmp_pkisi_check_pkifailureinfo(const OSSL_CMP_PKISI * si, int bit_index) {
  if (!__builtin_expect(!!((si != ((void *)0) && si->failInfo != ((void *)0)) != 0), 1))
    return -1;
  if (bit_index < 0 || bit_index > 26) {
    (ERR_new(), ERR_set_debug("crypto/cmp/cmp_status.c", 146, __func__), ERR_set_error)((58), (100), ((void *)0));
    return -1;
  }
  return ASN1_BIT_STRING_get_bit(si->failInfo, bit_index);
}

c_fn static char * snprint_PKIStatusInfo_parts(int status, int fail_info, const OSSL_CMP_PKIFREETEXT * status_strings, char * buf, size_t bufsize) {
  int failure;
  const char * status_string;
  const char * failure_string;
  ASN1_UTF8STRING * text;
  int i;
  int printed_chars;
  int failinfo_found = 0;
  int n_status_strings;
  char * write_ptr = buf;
  if (buf == ((void *)0) || status < 0 || (status_string = ossl_cmp_PKIStatus_to_string(status)) == ((void *)0))
    return ((void *)0);
  printed_chars = snprintf(write_ptr, bufsize, "%s", status_string);
  if (printed_chars < 0 || (size_t)printed_chars >= bufsize)
    return ((void *)0);
  write_ptr += printed_chars;
  bufsize -= printed_chars;
  ;
  if (fail_info != -1 && fail_info != 0) {
    printed_chars = snprintf(write_ptr, bufsize, "; PKIFailureInfo: ");
    if (printed_chars < 0 || (size_t)printed_chars >= bufsize)
      return ((void *)0);
    write_ptr += printed_chars;
    bufsize -= printed_chars;
    ;
    for (failure = 0; failure <= 26; failure++) {
      if ((fail_info & (1 << failure)) != 0) {
        failure_string = CMP_PKIFAILUREINFO_to_string(failure);
        if (failure_string != ((void *)0)) {
          printed_chars = snprintf(write_ptr, bufsize, "%s%s", failinfo_found ? ", " : "", failure_string);
          if (printed_chars < 0 || (size_t)printed_chars >= bufsize)
            return ((void *)0);
          write_ptr += printed_chars;
          bufsize -= printed_chars;
          ;
          failinfo_found = 1;
        }
      }
    }
  }
  if (!failinfo_found && status != 0 && status != 1) {
    printed_chars = snprintf(write_ptr, bufsize, "; <no failure info>");
    if (printed_chars < 0 || (size_t)printed_chars >= bufsize)
      return ((void *)0);
    write_ptr += printed_chars;
    bufsize -= printed_chars;
    ;
  }
  n_status_strings = OPENSSL_sk_num(ossl_check_const_ASN1_UTF8STRING_sk_type(status_strings));
  if (n_status_strings > 0) {
    printed_chars = snprintf(write_ptr, bufsize, "; StatusString%s: ", n_status_strings > 1 ? "s" : "");
    if (printed_chars < 0 || (size_t)printed_chars >= bufsize)
      return ((void *)0);
    write_ptr += printed_chars;
    bufsize -= printed_chars;
    ;
    for (i = 0; i < n_status_strings; i++) {
      text = ((ASN1_UTF8STRING *)OPENSSL_sk_value(ossl_check_const_ASN1_UTF8STRING_sk_type(status_strings), (i)));
      printed_chars = snprintf(write_ptr, bufsize, "\"%.*s\"%s", (int)ASN1_STRING_get_length(text), ASN1_STRING_get_length(text) ? ASN1_STRING_get0_data(text) : (const unsigned char *)"", i < n_status_strings - 1 ? ", " : "");
      if (printed_chars < 0 || (size_t)printed_chars >= bufsize)
        return ((void *)0);
      write_ptr += printed_chars;
      bufsize -= printed_chars;
      ;
    }
  }
  return buf;
}

c_fn char * OSSL_CMP_snprint_PKIStatusInfo(const OSSL_CMP_PKISI * statusInfo, char * buf, size_t bufsize) {
  int failure_info;
  if (statusInfo == ((void *)0)) {
    (ERR_new(), ERR_set_debug("crypto/cmp/cmp_status.c", 236, __func__), ERR_set_error)((58), (103), ((void *)0));
    return ((void *)0);
  }
  failure_info = ossl_cmp_pkisi_get_pkifailureinfo(statusInfo);
  return snprint_PKIStatusInfo_parts(ASN1_INTEGER_get(statusInfo->status), failure_info, statusInfo->statusString, buf, bufsize);
}

c_fn char * OSSL_CMP_CTX_snprint_PKIStatus(const OSSL_CMP_CTX * ctx, char * buf, size_t bufsize) {
  if (ctx == ((void *)0)) {
    (ERR_new(), ERR_set_debug("crypto/cmp/cmp_status.c", 251, __func__), ERR_set_error)((58), (103), ((void *)0));
    return ((void *)0);
  }
  return snprint_PKIStatusInfo_parts(OSSL_CMP_CTX_get_status(ctx), OSSL_CMP_CTX_get_failInfoCode(ctx), OSSL_CMP_CTX_get0_statusString(ctx), buf, bufsize);
}

c_fn OSSL_CMP_PKISI * OSSL_CMP_STATUSINFO_new(int status, int fail_info, const char * text) {
  OSSL_CMP_PKISI * si = OSSL_CMP_PKISI_new();
  ASN1_UTF8STRING * utf8_text = ((void *)0);
  int failure;
  if (si == ((void *)0))
    goto err;
  if (!ASN1_INTEGER_set(si->status, status))
    goto err;
  if (text != ((void *)0)) {
    if ((utf8_text = ASN1_UTF8STRING_new()) == ((void *)0) || !ossl_asn1_string_set1_string(utf8_text, text))
      goto err;
    if ((si->statusString = ((struct stack_st_ASN1_UTF8STRING *)OPENSSL_sk_set_thunks(OPENSSL_sk_set_copy_thunks(OPENSSL_sk_set_cmp_thunks(OPENSSL_sk_new_null(), sk_ASN1_UTF8STRING_cmpfunc_thunk), sk_ASN1_UTF8STRING_copyfunc_thunk), sk_ASN1_UTF8STRING_freefunc_thunk))) == ((void *)0))
      goto err;
    if (!OPENSSL_sk_push(ossl_check_ASN1_UTF8STRING_sk_type(si->statusString), ossl_check_ASN1_UTF8STRING_type(utf8_text)))
      goto err;
    utf8_text = ((void *)0);
  }
  for (failure = 0; failure <= 26; failure++) {
    if ((fail_info & (1 << failure)) != 0) {
      if (si->failInfo == ((void *)0) && (si->failInfo = ASN1_BIT_STRING_new()) == ((void *)0))
        goto err;
      if (!ASN1_BIT_STRING_set_bit(si->failInfo, failure, 1))
        goto err;
    }
  }
  return si;
  err:
  OSSL_CMP_PKISI_free(si);
  ASN1_UTF8STRING_free(utf8_text);
  return ((void *)0);
}

c_tu_end sourceTU

end OpenSSL.CryptoCmp.CmpStatus
