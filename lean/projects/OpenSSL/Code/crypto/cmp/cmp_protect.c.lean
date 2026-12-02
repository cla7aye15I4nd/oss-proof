import C99.DSL

set_option maxRecDepth 2000000
set_option maxHeartbeats 0

namespace OpenSSL.CryptoCmp.CmpProtect

open C99

c_tu_begin sourceTU "crypto/cmp/cmp_protect.c"


c_fwd struct stack_st;

c_typedef struct stack_st OPENSSL_STACK;

c_proto int OPENSSL_sk_num(const OPENSSL_STACK * arg0);

c_proto void OPENSSL_sk_free(OPENSSL_STACK * arg0);

c_typedef unsigned char __uint8_t;

c_typedef unsigned int __uint32_t;

c_typedef unsigned long __uint64_t;

c_typedef long __time_t;

c_typedef __uint8_t uint8_t;

c_typedef __uint32_t uint32_t;

c_typedef __uint64_t uint64_t;

c_typedef __time_t time_t;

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

c_proto void CRYPTO_free(void * ptr, const char * file, int line);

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

c_proto ASN1_STRING * ASN1_STRING_new(void);

c_proto void ASN1_STRING_free(ASN1_STRING * a);

c_proto size_t ASN1_STRING_get_length(const ASN1_STRING * x);

c_proto const unsigned char * ASN1_STRING_get0_data(const ASN1_STRING * x);

c_proto extern ASN1_BIT_STRING * ASN1_BIT_STRING_new(void);

c_proto extern void ASN1_BIT_STRING_free(ASN1_BIT_STRING * a);

c_proto int ASN1_BIT_STRING_set1(ASN1_BIT_STRING * abs, const uint8_t * data, size_t length, int unused_bits);

c_fwd struct stack_st_ASN1_INTEGER;

c_fwd struct stack_st_ASN1_UTF8STRING;

c_proto int ASN1_item_sign_ex(const ASN1_ITEM * it, X509_ALGOR * algor1, X509_ALGOR * algor2, ASN1_BIT_STRING * signature, const void * data, const ASN1_OCTET_STRING * id, EVP_PKEY * pkey, const EVP_MD * md, OSSL_LIB_CTX * libctx, const char * propq);

c_proto int OBJ_obj2nid(const ASN1_OBJECT * o);

c_proto int EVP_MD_get_type(const EVP_MD * md);

c_proto int EVP_PKEY_get_default_digest_name(EVP_PKEY * pkey, char * mdname, size_t mdname_sz);

c_fwd struct stack_st_X509;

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

c_proto struct stack_st_X509 * X509_build_chain(const X509 * target, struct stack_st_X509 * certs, X509_STORE * store, int with_self_signed, OSSL_LIB_CTX * libctx, const char * propq);

c_typedef BIO * (*OSSL_HTTP_bio_cb_t)(BIO *, void *, int, int);

c_proto void X509_ALGOR_get0(const ASN1_OBJECT * * paobj, int * pptype, const void * * ppval, const X509_ALGOR * algor);

c_proto extern X509_ALGOR * X509_ALGOR_new(void);

c_proto extern void X509_ALGOR_free(X509_ALGOR * a);

c_proto int X509_check_private_key(const X509 * cert, const EVP_PKEY * pkey);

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

c_fwd struct stack_st_OSSL_CRMF_MSG;

c_fwd struct ossl_crmf_pbmparameter_st;

c_typedef struct ossl_crmf_pbmparameter_st OSSL_CRMF_PBMPARAMETER;

c_proto extern void OSSL_CRMF_PBMPARAMETER_free(OSSL_CRMF_PBMPARAMETER * a);

c_proto extern OSSL_CRMF_PBMPARAMETER * d2i_OSSL_CRMF_PBMPARAMETER(OSSL_CRMF_PBMPARAMETER * * a, const unsigned char * * in, long len);

c_proto extern int i2d_OSSL_CRMF_PBMPARAMETER(const OSSL_CRMF_PBMPARAMETER * a, unsigned char * * out);

c_fwd struct ossl_crmf_certid_st;

c_typedef struct ossl_crmf_certid_st OSSL_CRMF_CERTID;

c_fwd struct stack_st_OSSL_CRMF_CERTID;

c_typedef struct stack_st_OSSL_CRMF_MSG OSSL_CRMF_MSGS;

c_proto OSSL_CRMF_PBMPARAMETER * OSSL_CRMF_pbmp_new(OSSL_LIB_CTX * libctx, size_t slen, int owfnid, size_t itercnt, int macnid);

c_proto int OSSL_CRMF_pbm_new(OSSL_LIB_CTX * libctx, const char * propq, const OSSL_CRMF_PBMPARAMETER * pbmp, const unsigned char * msg, size_t msglen, const unsigned char * sec, size_t seclen, unsigned char * * mac, size_t * maclen);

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

c_fwd struct stack_st_OSSL_CMP_PKISI;

c_fwd struct ossl_cmp_certrepmessage_st;

c_typedef struct ossl_cmp_certrepmessage_st OSSL_CMP_CERTREPMESSAGE;

c_fwd struct stack_st_OSSL_CMP_POLLREP;

c_typedef struct stack_st_OSSL_CMP_POLLREP OSSL_CMP_POLLREPCONTENT;

c_fwd struct stack_st_OSSL_CMP_CERTRESPONSE;

c_typedef struct stack_st_ASN1_UTF8STRING OSSL_CMP_PKIFREETEXT;

c_proto void OSSL_CMP_CTX_print_errors(const OSSL_CMP_CTX * ctx);

c_typedef OSSL_CMP_MSG * (*OSSL_CMP_transfer_cb_t)(OSSL_CMP_CTX *, const OSSL_CMP_MSG *);

c_typedef int (*OSSL_CMP_certConf_cb_t)(OSSL_CMP_CTX *, X509 *, int, const char * *);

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

c_proto X509_ALGOR * ossl_X509_ALGOR_from_nid(int nid, int ptype, void * pval);

c_proto int ossl_asn1_string_set1_data(ASN1_STRING * str, const uint8_t * data, size_t len);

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

c_proto int ossl_x509_add_cert_new(struct stack_st_X509 * * sk, const X509 * cert, int flags);

c_proto int ossl_x509_add_certs_new(struct stack_st_X509 * * p_sk, const struct stack_st_X509 * certs, int flags);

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

c_struct ossl_cmp_protectedpart_st {
  OSSL_CMP_PKIHEADER * header;
  OSSL_CMP_PKIBODY * body;
};

c_typedef struct ossl_cmp_protectedpart_st OSSL_CMP_PROTECTEDPART;

c_proto extern int i2d_OSSL_CMP_PROTECTEDPART(const OSSL_CMP_PROTECTEDPART * a, unsigned char * * out);

c_proto extern const ASN1_ITEM * OSSL_CMP_PROTECTEDPART_it(void);

c_proto int ossl_cmp_print_log(OSSL_CMP_severity level, const OSSL_CMP_CTX * ctx, const char * func, const char * file, int line, const char * level_str, const char * format, ...);

c_proto int ossl_cmp_general_name_is_NULL_DN(GENERAL_NAME * name);

c_proto int ossl_cmp_hdr_set1_senderKID(OSSL_CMP_PKIHEADER * hdr, const ASN1_OCTET_STRING * senderKID);

c_proto void ossl_cmp_set_own_chain(OSSL_CMP_CTX * ctx);

c_proto int ossl_cmp_msg_add_extraCerts(OSSL_CMP_CTX * ctx, OSSL_CMP_MSG * msg);

c_proto ASN1_BIT_STRING * ossl_cmp_calc_protection(const OSSL_CMP_CTX * ctx, const OSSL_CMP_MSG * msg);

c_fn ASN1_BIT_STRING * ossl_cmp_calc_protection(const OSSL_CMP_CTX * ctx, const OSSL_CMP_MSG * msg) {
  ASN1_BIT_STRING * prot = ((void *)0);
  OSSL_CMP_PROTECTEDPART prot_part;
  const ASN1_OBJECT * algorOID = ((void *)0);
  const void * ppval = ((void *)0);
  int pptype = 0;
  if (!__builtin_expect(!!((ctx != ((void *)0) && msg != ((void *)0)) != 0), 1))
    return ((void *)0);
  prot_part.header = msg->header;
  prot_part.body = msg->body;
  if (msg->header->protectionAlg == ((void *)0)) {
    (ERR_new(), ERR_set_debug("crypto/cmp/cmp_protect.c", 43, __func__), ERR_set_error)((58), (134), ((void *)0));
    return ((void *)0);
  }
  X509_ALGOR_get0(&algorOID, &pptype, &ppval, msg->header->protectionAlg);
  if (OBJ_obj2nid(algorOID) == 782) {
    int len;
    size_t prot_part_der_len;
    unsigned char * prot_part_der = ((void *)0);
    size_t sig_len;
    unsigned char * protection = ((void *)0);
    OSSL_CRMF_PBMPARAMETER * pbm = ((void *)0);
    ASN1_STRING * pbm_str = ((void *)0);
    const unsigned char * pbm_str_uc = ((void *)0);
    if (ctx->secretValue == ((void *)0)) {
      (ERR_new(), ERR_set_debug("crypto/cmp/cmp_protect.c", 59, __func__), ERR_set_error)((58), (166), ((void *)0));
      return ((void *)0);
    }
    if (pptype != 16 || ppval == ((void *)0)) {
      (ERR_new(), ERR_set_debug("crypto/cmp/cmp_protect.c", 63, __func__), ERR_set_error)((58), (115), ((void *)0));
      return ((void *)0);
    }
    len = i2d_OSSL_CMP_PROTECTEDPART(&prot_part, &prot_part_der);
    if (len < 0 || prot_part_der == ((void *)0)) {
      (ERR_new(), ERR_set_debug("crypto/cmp/cmp_protect.c", 69, __func__), ERR_set_error)((58), (115), ((void *)0));
      goto end;
    }
    prot_part_der_len = (size_t)len;
    pbm_str = (ASN1_STRING *)ppval;
    pbm_str_uc = ASN1_STRING_get0_data(pbm_str);
    if (ASN1_STRING_get_length(pbm_str) > 2147483647) {
      (ERR_new(), ERR_set_debug("crypto/cmp/cmp_protect.c", 77, __func__), ERR_set_error)((58), (138), ((void *)0));
      goto end;
    }
    pbm = d2i_OSSL_CRMF_PBMPARAMETER(((void *)0), &pbm_str_uc, (long)ASN1_STRING_get_length(pbm_str));
    if (pbm == ((void *)0)) {
      (ERR_new(), ERR_set_debug("crypto/cmp/cmp_protect.c", 82, __func__), ERR_set_error)((58), (138), ((void *)0));
      goto end;
    }
    if (!OSSL_CRMF_pbm_new(ctx->libctx, ctx->propq, pbm, prot_part_der, prot_part_der_len, ASN1_STRING_get0_data(ctx->secretValue), ASN1_STRING_get_length(ctx->secretValue), &protection, &sig_len))
      goto end;
    if (sig_len > 2147483647 || (prot = ASN1_BIT_STRING_new()) == ((void *)0))
      goto end;
    if (!ASN1_BIT_STRING_set1(prot, protection, (int)sig_len, 0)) {
      ASN1_BIT_STRING_free(prot);
      prot = ((void *)0);
    }
    end:
    OSSL_CRMF_PBMPARAMETER_free(pbm);
    CRYPTO_free(protection, "crypto/cmp/cmp_protect.c", 101);
    CRYPTO_free(prot_part_der, "crypto/cmp/cmp_protect.c", 102);
    return prot;
  } else {
    const EVP_MD * md = ctx->digest;
    char name[80] = "";
    if (ctx->pkey == ((void *)0)) {
      (ERR_new(), ERR_set_debug("crypto/cmp/cmp_protect.c", 110, __func__), ERR_set_error)((58), (130), ((void *)0));
      return ((void *)0);
    }
    if (EVP_PKEY_get_default_digest_name(ctx->pkey, name, (sizeof((name)))) > 0 && strcmp(name, "UNDEF") == 0)
      md = ((void *)0);
    if ((prot = ASN1_BIT_STRING_new()) == ((void *)0))
      return ((void *)0);
    if (ASN1_item_sign_ex((OSSL_CMP_PROTECTEDPART_it()), msg->header->protectionAlg, ((void *)0), prot, &prot_part, ((void *)0), ctx->pkey, md, ctx->libctx, ctx->propq) != 0)
      return prot;
    ASN1_BIT_STRING_free(prot);
    return ((void *)0);
  }
}

c_fn void ossl_cmp_set_own_chain(OSSL_CMP_CTX * ctx) {
  if (!__builtin_expect(!!((ctx != ((void *)0)) != 0), 1))
    return;
  if (ctx->chain == ((void *)0)) {
    ossl_cmp_print_log(7, ctx, __func__, "crypto/cmp/cmp_protect.c", 136, "DEBUG", "%s", "trying to build chain for own CMP signer cert");
    ctx->chain = X509_build_chain(ctx->cert, ctx->untrusted, ((void *)0), 0, ctx->libctx, ctx->propq);
    if (ctx->chain != ((void *)0)) {
      ossl_cmp_print_log(7, ctx, __func__, "crypto/cmp/cmp_protect.c", 140, "DEBUG", "%s", "success building chain for own CMP signer cert");
    } else {
      OSSL_CMP_CTX_print_errors(ctx);
      ossl_cmp_print_log(4, ctx, __func__, "crypto/cmp/cmp_protect.c", 144, "WARN", "%s", "could not build chain for own CMP signer cert");
    }
  }
}

c_fn int ossl_cmp_msg_add_extraCerts(OSSL_CMP_CTX * ctx, OSSL_CMP_MSG * msg) {
  if (!__builtin_expect(!!((ctx != ((void *)0) && msg != ((void *)0)) != 0), 1))
    return 0;
  if (!ctx->unprotectedSend && ctx->secretValue == ((void *)0) && ctx->cert != ((void *)0) && ctx->pkey != ((void *)0)) {
    int prepend = 1 | 4 | 2 | 8;
    ossl_cmp_set_own_chain(ctx);
    if (ctx->chain != ((void *)0)) {
      if (!ossl_x509_add_certs_new(&msg->extraCerts, ctx->chain, prepend))
        return 0;
    } else {
      if (!ossl_x509_add_cert_new(&msg->extraCerts, ctx->cert, prepend))
        return 0;
      ossl_cmp_print_log(7, ctx, __func__, "crypto/cmp/cmp_protect.c", 169, "DEBUG", "%s", "fallback: adding just own CMP signer cert");
    }
  }
  if (!ossl_x509_add_certs_new(&msg->extraCerts, ctx->extraCertsOut, 1 | 4))
    return 0;
  if (OPENSSL_sk_num(ossl_check_const_X509_sk_type(msg->extraCerts)) == 0) {
    OPENSSL_sk_free(ossl_check_X509_sk_type(msg->extraCerts));
    msg->extraCerts = ((void *)0);
  }
  return 1;
}

c_fn static X509_ALGOR * pbmac_algor(const OSSL_CMP_CTX * ctx) {
  OSSL_CRMF_PBMPARAMETER * pbm = ((void *)0);
  unsigned char * pbm_der = ((void *)0);
  int pbm_der_len;
  ASN1_STRING * pbm_str = ((void *)0);
  X509_ALGOR * alg = ((void *)0);
  if (!__builtin_expect(!!((ctx != ((void *)0)) != 0), 1))
    return ((void *)0);
  pbm = OSSL_CRMF_pbmp_new(ctx->libctx, ctx->pbm_slen, EVP_MD_get_type(ctx->pbm_owf), ctx->pbm_itercnt, ctx->pbm_mac);
  pbm_str = ASN1_STRING_new();
  if (pbm == ((void *)0) || pbm_str == ((void *)0))
    goto err;
  if ((pbm_der_len = i2d_OSSL_CRMF_PBMPARAMETER(pbm, &pbm_der)) < 0)
    goto err;
  if (!ossl_asn1_string_set1_data(pbm_str, pbm_der, pbm_der_len))
    goto err;
  alg = ossl_X509_ALGOR_from_nid(782, 16, pbm_str);
  err:
  if (alg == ((void *)0))
    ASN1_STRING_free(pbm_str);
  CRYPTO_free(pbm_der, "crypto/cmp/cmp_protect.c", 216);
  OSSL_CRMF_PBMPARAMETER_free(pbm);
  return alg;
}

c_fn static int set_senderKID(const OSSL_CMP_CTX * ctx, OSSL_CMP_MSG * msg, const ASN1_OCTET_STRING * id) {
  if (id == ((void *)0))
    id = ctx->referenceValue;
  return id == ((void *)0) || ossl_cmp_hdr_set1_senderKID(msg->header, id);
}

c_fn int ossl_cmp_msg_protect(OSSL_CMP_CTX * ctx, OSSL_CMP_MSG * msg) {
  if (!__builtin_expect(!!((ctx != ((void *)0) && msg != ((void *)0)) != 0), 1))
    return 0;
  X509_ALGOR_free(msg->header->protectionAlg);
  msg->header->protectionAlg = ((void *)0);
  ASN1_BIT_STRING_free(msg->protection);
  msg->protection = ((void *)0);
  if (ctx->unprotectedSend) {
    if (!set_senderKID(ctx, msg, ((void *)0)))
      goto err;
  } else
    if (ctx->secretValue != ((void *)0)) {
      if ((msg->header->protectionAlg = pbmac_algor(ctx)) == ((void *)0))
        goto err;
      if (!set_senderKID(ctx, msg, ((void *)0)))
        goto err;
    } else
      if (ctx->cert != ((void *)0) && ctx->pkey != ((void *)0)) {
        if (!X509_check_private_key(ctx->cert, ctx->pkey)) {
          (ERR_new(), ERR_set_debug("crypto/cmp/cmp_protect.c", 264, __func__), ERR_set_error)((58), (114), ((void *)0));
          goto err;
        }
        if ((msg->header->protectionAlg = X509_ALGOR_new()) == ((void *)0))
          goto err;
        if (!set_senderKID(ctx, msg, X509_get0_subject_key_id(ctx->cert)))
          goto err;
      } else {
        (ERR_new(), ERR_set_debug("crypto/cmp/cmp_protect.c", 280, __func__), ERR_set_error)((58), (130), ((void *)0));
        goto err;
      }
  if (!ctx->unprotectedSend && ((msg->protection = ossl_cmp_calc_protection(ctx, msg)) == ((void *)0)))
    goto err;
  if (!ossl_cmp_msg_add_extraCerts(ctx, msg))
    goto err;
  if (!(ossl_cmp_general_name_is_NULL_DN(msg->header->sender) && msg->header->senderKID == ((void *)0)))
    return 1;
  (ERR_new(), ERR_set_debug("crypto/cmp/cmp_protect.c", 305, __func__), ERR_set_error)((58), (111), ((void *)0));
  err:
  (ERR_new(), ERR_set_debug("crypto/cmp/cmp_protect.c", 308, __func__), ERR_set_error)((58), (127), ((void *)0));
  return 0;
}

c_tu_end sourceTU

end OpenSSL.CryptoCmp.CmpProtect
