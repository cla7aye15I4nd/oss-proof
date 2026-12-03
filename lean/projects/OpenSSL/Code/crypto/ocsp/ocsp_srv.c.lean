import C99.DSL

set_option maxRecDepth 2000000
set_option maxHeartbeats 0

namespace OpenSSL.CryptoOcsp.OcspSrv

open C99

c_tu_begin sourceTU "crypto/ocsp/ocsp_srv.c"


c_typedef unsigned long size_t;

c_typedef unsigned int __uint32_t;

c_typedef unsigned long __uint64_t;

c_pp "extern int memcmp(const void *, const void *, size_t) __attribute__((nothrow, pure, nonnull(1, 2)));"
c_proto extern int memcmp(const void * __s1, const void * __s2, size_t __n);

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

c_fwd struct buf_mem_st;

c_typedef struct buf_mem_st BUF_MEM;

c_fwd struct evp_md_st;

c_typedef struct evp_md_st EVP_MD;

c_fwd struct evp_md_ctx_st;

c_typedef struct evp_md_ctx_st EVP_MD_CTX;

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

c_fwd struct X509_POLICY_CACHE_st;

c_typedef struct X509_POLICY_CACHE_st X509_POLICY_CACHE;

c_fwd struct AUTHORITY_KEYID_st;

c_typedef struct AUTHORITY_KEYID_st AUTHORITY_KEYID;

c_fwd struct NAME_CONSTRAINTS_st;

c_typedef struct NAME_CONSTRAINTS_st NAME_CONSTRAINTS;

c_fwd struct crypto_ex_data_st;

c_typedef struct crypto_ex_data_st CRYPTO_EX_DATA;

c_fwd struct ocsp_response_st;

c_typedef struct ocsp_response_st OCSP_RESPONSE;

c_fwd struct ocsp_responder_id_st;

c_typedef struct ocsp_responder_id_st OCSP_RESPID;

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

c_proto extern ASN1_ENUMERATED * ASN1_ENUMERATED_new(void);

c_proto extern ASN1_OCTET_STRING * ASN1_OCTET_STRING_new(void);

c_proto extern void ASN1_OCTET_STRING_free(ASN1_OCTET_STRING * a);

c_proto int ASN1_OCTET_STRING_set(ASN1_OCTET_STRING * str, const unsigned char * data, int len);

c_proto extern ASN1_NULL * ASN1_NULL_new(void);

c_proto ASN1_GENERALIZEDTIME * ASN1_TIME_to_generalizedtime(const ASN1_TIME * t, ASN1_GENERALIZEDTIME * * out);

c_proto int ASN1_ENUMERATED_set(ASN1_ENUMERATED * a, long v);

c_proto ASN1_STRING * ASN1_item_pack(void * obj, const ASN1_ITEM * it, ASN1_OCTET_STRING * * oct);

c_proto void ERR_new(void);

c_proto void ERR_set_debug(const char * file, int line, const char * func);

c_proto void ERR_set_error(int lib, int reason, const char * fmt, ...);

c_proto ASN1_OBJECT * OBJ_nid2obj(int n);

c_proto const char * EVP_MD_get0_name(const EVP_MD * md);

c_proto EVP_PKEY_CTX * EVP_MD_CTX_get_pkey_ctx(const EVP_MD_CTX * ctx);

c_proto EVP_MD_CTX * EVP_MD_CTX_new(void);

c_proto void EVP_MD_CTX_free(EVP_MD_CTX * ctx);

c_proto EVP_MD * EVP_MD_fetch(OSSL_LIB_CTX * ctx, const char * algorithm, const char * properties);

c_proto void EVP_MD_free(EVP_MD * md);

c_proto int EVP_DigestSignInit_ex(EVP_MD_CTX * ctx, EVP_PKEY_CTX * * pctx, const char * mdname, OSSL_LIB_CTX * libctx, const char * props, EVP_PKEY * pkey, const OSSL_PARAM * params);

c_proto EVP_PKEY * EVP_PKEY_CTX_get0_pkey(EVP_PKEY_CTX * ctx);

c_fwd struct stack_st_X509;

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

c_fwd struct x509_cert_aux_st;

c_typedef struct x509_cert_aux_st X509_CERT_AUX;

c_fwd struct x509_cinf_st;

c_typedef struct x509_cinf_st X509_CINF;

c_proto int X509_pubkey_digest(const X509 * data, const EVP_MD * type, unsigned char * md, unsigned int * len);

c_proto ASN1_TIME * X509_gmtime_adj(ASN1_TIME * s, long adj);

c_proto extern X509_NAME * X509_NAME_dup(const X509_NAME * a);

c_proto extern void X509_NAME_free(X509_NAME * a);

c_proto int X509_NAME_set(X509_NAME * * xn, const X509_NAME * name);

c_proto int ASN1_item_sign_ctx(const ASN1_ITEM * it, X509_ALGOR * algor1, X509_ALGOR * algor2, ASN1_BIT_STRING * signature, const void * data, EVP_MD_CTX * ctx);

c_proto const X509_NAME * X509_get_subject_name(const X509 * a);

c_proto int X509_check_private_key(const X509 * cert, const EVP_PKEY * pkey);

c_proto int X509_add_certs(struct stack_st_X509 * sk, const struct stack_st_X509 * certs, int flags);

c_proto int X509_NAME_cmp(const X509_NAME * a, const X509_NAME * b);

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

c_fwd struct ocsp_cert_id_st;

c_typedef struct ocsp_cert_id_st OCSP_CERTID;

c_fwd struct ocsp_one_request_st;

c_typedef struct ocsp_one_request_st OCSP_ONEREQ;

c_fwd struct ocsp_req_info_st;

c_typedef struct ocsp_req_info_st OCSP_REQINFO;

c_fwd struct ocsp_signature_st;

c_typedef struct ocsp_signature_st OCSP_SIGNATURE;

c_fwd struct ocsp_request_st;

c_typedef struct ocsp_request_st OCSP_REQUEST;

c_fwd struct stack_st_OCSP_ONEREQ;

c_pp "__attribute__((unused))"
c_fn static inline const OPENSSL_STACK * ossl_check_const_OCSP_ONEREQ_sk_type(const struct stack_st_OCSP_ONEREQ * sk) {
  return (const OPENSSL_STACK *)sk;
}

c_fwd struct ocsp_resp_bytes_st;

c_typedef struct ocsp_resp_bytes_st OCSP_RESPBYTES;

c_fwd struct ocsp_revoked_info_st;

c_typedef struct ocsp_revoked_info_st OCSP_REVOKEDINFO;

c_fwd struct ocsp_cert_status_st;

c_typedef struct ocsp_cert_status_st OCSP_CERTSTATUS;

c_fwd struct ocsp_single_response_st;

c_typedef struct ocsp_single_response_st OCSP_SINGLERESP;

c_fwd struct stack_st_OCSP_SINGLERESP;

c_typedef void (*sk_OCSP_SINGLERESP_freefunc)(OCSP_SINGLERESP *);

c_typedef OCSP_SINGLERESP * (*sk_OCSP_SINGLERESP_copyfunc)(const OCSP_SINGLERESP *);

c_fn static inline void sk_OCSP_SINGLERESP_freefunc_thunk(OPENSSL_sk_freefunc freefunc_arg, void * ptr) {
  sk_OCSP_SINGLERESP_freefunc freefunc = (sk_OCSP_SINGLERESP_freefunc)freefunc_arg;
  freefunc((OCSP_SINGLERESP *)ptr);
}

c_fn static inline void * sk_OCSP_SINGLERESP_copyfunc_thunk(OPENSSL_sk_copyfunc copyfunc_arg, const void * ptr) {
  sk_OCSP_SINGLERESP_copyfunc copyfunc = (sk_OCSP_SINGLERESP_copyfunc)copyfunc_arg;
  return (void *)copyfunc((const OCSP_SINGLERESP *)ptr);
}

c_fn static inline int sk_OCSP_SINGLERESP_cmpfunc_thunk(int (*cmp)(const void *, const void *), const void * a, const void * b) {
  int (*realcmp)(const OCSP_SINGLERESP *const *, const OCSP_SINGLERESP *const *) = (int (*)(const OCSP_SINGLERESP *const *, const OCSP_SINGLERESP *const *))(cmp);
  const OCSP_SINGLERESP *const * at = (const OCSP_SINGLERESP *const *)a;
  const OCSP_SINGLERESP *const * bt = (const OCSP_SINGLERESP *const *)b;
  return realcmp(at, bt);
}

c_pp "__attribute__((unused))"
c_fn static inline OCSP_SINGLERESP * ossl_check_OCSP_SINGLERESP_type(OCSP_SINGLERESP * ptr) {
  return ptr;
}

c_pp "__attribute__((unused))"
c_fn static inline OPENSSL_STACK * ossl_check_OCSP_SINGLERESP_sk_type(struct stack_st_OCSP_SINGLERESP * sk) {
  return (OPENSSL_STACK *)sk;
}

c_fwd struct ocsp_response_data_st;

c_typedef struct ocsp_response_data_st OCSP_RESPDATA;

c_fwd struct ocsp_basic_response_st;

c_typedef struct ocsp_basic_response_st OCSP_BASICRESP;

c_proto extern OCSP_CERTID * OCSP_CERTID_dup(const OCSP_CERTID * a);

c_proto int OCSP_basic_add1_cert(OCSP_BASICRESP * resp, X509 * cert);

c_proto int OCSP_basic_sign_ctx(OCSP_BASICRESP * brsp, X509 * signer, EVP_MD_CTX * ctx, const struct stack_st_X509 * certs, unsigned long flags);

c_proto int OCSP_RESPID_set_by_name(OCSP_RESPID * respid, X509 * cert);

c_proto int OCSP_RESPID_set_by_key_ex(OCSP_RESPID * respid, X509 * cert, OSSL_LIB_CTX * libctx, const char * propq);

c_proto int OCSP_RESPID_set_by_key(OCSP_RESPID * respid, X509 * cert);

c_proto int OCSP_RESPID_match_ex(OCSP_RESPID * respid, X509 * cert, OSSL_LIB_CTX * libctx, const char * propq);

c_proto extern OCSP_SINGLERESP * OCSP_SINGLERESP_new(void);

c_proto extern void OCSP_SINGLERESP_free(OCSP_SINGLERESP * a);

c_proto extern OCSP_REVOKEDINFO * OCSP_REVOKEDINFO_new(void);

c_proto extern const ASN1_ITEM * OCSP_BASICRESP_it(void);

c_proto extern const ASN1_ITEM * OCSP_RESPDATA_it(void);

c_proto extern OCSP_RESPONSE * OCSP_RESPONSE_new(void);

c_proto extern void OCSP_RESPONSE_free(OCSP_RESPONSE * a);

c_proto extern OCSP_RESPBYTES * OCSP_RESPBYTES_new(void);

c_proto extern void OCSP_CERTID_free(OCSP_CERTID * a);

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

c_proto void ossl_x509_get0_libctx(const X509 * x, OSSL_LIB_CTX * * libctx, const char * * propq);

c_proto int ossl_x509_add_cert_new(struct stack_st_X509 * * sk, const X509 * cert, int flags);

c_struct ocsp_cert_id_st {
  X509_ALGOR hashAlgorithm;
  ASN1_OCTET_STRING issuerNameHash;
  ASN1_OCTET_STRING issuerKeyHash;
  ASN1_INTEGER serialNumber;
};

c_struct ocsp_one_request_st {
  OCSP_CERTID * reqCert;
  struct stack_st_X509_EXTENSION * singleRequestExtensions;
};

c_struct ocsp_req_info_st {
  ASN1_INTEGER * version;
  GENERAL_NAME * requestorName;
  struct stack_st_OCSP_ONEREQ * requestList;
  struct stack_st_X509_EXTENSION * requestExtensions;
};

c_struct ocsp_signature_st {
  X509_ALGOR signatureAlgorithm;
  ASN1_BIT_STRING * signature;
  struct stack_st_X509 * certs;
};

c_struct ocsp_request_st {
  OCSP_REQINFO tbsRequest;
  OCSP_SIGNATURE * optionalSignature;
};

c_struct ocsp_resp_bytes_st {
  ASN1_OBJECT * responseType;
  ASN1_OCTET_STRING * response;
};

c_struct ocsp_response_st {
  ASN1_ENUMERATED * responseStatus;
  OCSP_RESPBYTES * responseBytes;
};

c_struct ocsp_responder_id_st {
  int type;
  union {
    X509_NAME * byName;
    ASN1_OCTET_STRING * byKey;
  } value;
};

c_struct ocsp_revoked_info_st {
  ASN1_GENERALIZEDTIME * revocationTime;
  ASN1_ENUMERATED * revocationReason;
};

c_struct ocsp_cert_status_st {
  int type;
  union {
    ASN1_NULL * good;
    OCSP_REVOKEDINFO * revoked;
    ASN1_NULL * unknown;
  } value;
};

c_struct ocsp_single_response_st {
  OCSP_CERTID * certId;
  OCSP_CERTSTATUS * certStatus;
  ASN1_GENERALIZEDTIME * thisUpdate;
  ASN1_GENERALIZEDTIME * nextUpdate;
  struct stack_st_X509_EXTENSION * singleExtensions;
};

c_struct ocsp_response_data_st {
  ASN1_INTEGER * version;
  OCSP_RESPID responderId;
  ASN1_GENERALIZEDTIME * producedAt;
  struct stack_st_OCSP_SINGLERESP * responses;
  struct stack_st_X509_EXTENSION * responseExtensions;
};

c_struct ocsp_basic_response_st {
  OCSP_RESPDATA tbsResponseData;
  X509_ALGOR signatureAlgorithm;
  ASN1_BIT_STRING * signature;
  struct stack_st_X509 * certs;
};

c_fn int OCSP_request_onereq_count(OCSP_REQUEST * req) {
  return OPENSSL_sk_num(ossl_check_const_OCSP_ONEREQ_sk_type(req->tbsRequest.requestList));
}

c_fn OCSP_ONEREQ * OCSP_request_onereq_get0(OCSP_REQUEST * req, int i) {
  return ((OCSP_ONEREQ *)OPENSSL_sk_value(ossl_check_const_OCSP_ONEREQ_sk_type(req->tbsRequest.requestList), (i)));
}

c_fn OCSP_CERTID * OCSP_onereq_get0_id(OCSP_ONEREQ * one) {
  return one->reqCert;
}

c_fn int OCSP_id_get0_info(ASN1_OCTET_STRING * * piNameHash, ASN1_OBJECT * * pmd, ASN1_OCTET_STRING * * pikeyHash, ASN1_INTEGER * * pserial, OCSP_CERTID * cid) {
  if (!cid)
    return 0;
  if (pmd)
    *pmd = cid->hashAlgorithm.algorithm;
  if (piNameHash)
    *piNameHash = &cid->issuerNameHash;
  if (pikeyHash)
    *pikeyHash = &cid->issuerKeyHash;
  if (pserial)
    *pserial = &cid->serialNumber;
  return 1;
}

c_fn int OCSP_request_is_signed(OCSP_REQUEST * req) {
  if (req->optionalSignature)
    return 1;
  return 0;
}

c_fn OCSP_RESPONSE * OCSP_response_create(int status, OCSP_BASICRESP * bs) {
  OCSP_RESPONSE * rsp = ((void *)0);
  if ((rsp = OCSP_RESPONSE_new()) == ((void *)0))
    goto err;
  if (!(ASN1_ENUMERATED_set(rsp->responseStatus, status)))
    goto err;
  if (!bs)
    return rsp;
  if ((rsp->responseBytes = OCSP_RESPBYTES_new()) == ((void *)0))
    goto err;
  rsp->responseBytes->responseType = OBJ_nid2obj(365);
  if (!ASN1_item_pack(bs, (OCSP_BASICRESP_it()), &rsp->responseBytes->response))
    goto err;
  return rsp;
  err:
  OCSP_RESPONSE_free(rsp);
  return ((void *)0);
}

c_fn OCSP_SINGLERESP * OCSP_basic_add1_status(OCSP_BASICRESP * rsp, OCSP_CERTID * cid, int status, int reason, ASN1_TIME * revtime, ASN1_TIME * thisupd, ASN1_TIME * nextupd) {
  OCSP_SINGLERESP * single = ((void *)0);
  OCSP_CERTSTATUS * cs;
  OCSP_REVOKEDINFO * ri;
  if (rsp->tbsResponseData.responses == ((void *)0) && (rsp->tbsResponseData.responses = ((struct stack_st_OCSP_SINGLERESP *)OPENSSL_sk_set_thunks(OPENSSL_sk_set_copy_thunks(OPENSSL_sk_set_cmp_thunks(OPENSSL_sk_new_null(), sk_OCSP_SINGLERESP_cmpfunc_thunk), sk_OCSP_SINGLERESP_copyfunc_thunk), sk_OCSP_SINGLERESP_freefunc_thunk))) == ((void *)0))
    goto err;
  if ((single = OCSP_SINGLERESP_new()) == ((void *)0))
    goto err;
  if (!ASN1_TIME_to_generalizedtime(thisupd, &single->thisUpdate))
    goto err;
  if (nextupd && !ASN1_TIME_to_generalizedtime(nextupd, &single->nextUpdate))
    goto err;
  OCSP_CERTID_free(single->certId);
  if ((single->certId = OCSP_CERTID_dup(cid)) == ((void *)0))
    goto err;
  cs = single->certStatus;
  switch (cs->type = status) {
  case 1:
    if (!revtime) {
      (ERR_new(), ERR_set_debug("crypto/ocsp/ocsp_srv.c", 118, __func__), ERR_set_error)((39), (109), ((void *)0));
      goto err;
    }
  if ((cs->value.revoked = ri = OCSP_REVOKEDINFO_new()) == ((void *)0))
    goto err;
  if (!ASN1_TIME_to_generalizedtime(revtime, &ri->revocationTime))
    goto err;
  if (reason != -1) {
    if ((ri->revocationReason = ASN1_ENUMERATED_new()) == ((void *)0))
      goto err;
    if (!(ASN1_ENUMERATED_set(ri->revocationReason, reason)))
      goto err;
  }
  break;
  case 0:
    if ((cs->value.good = ASN1_NULL_new()) == ((void *)0))
      goto err;
  break;
  case 2:
    if ((cs->value.unknown = ASN1_NULL_new()) == ((void *)0))
      goto err;
  break;
  default:
    goto err;
  }
  if (!(OPENSSL_sk_push(ossl_check_OCSP_SINGLERESP_sk_type(rsp->tbsResponseData.responses), ossl_check_OCSP_SINGLERESP_type(single))))
    goto err;
  return single;
  err:
  OCSP_SINGLERESP_free(single);
  return ((void *)0);
}

c_fn int OCSP_basic_add1_cert(OCSP_BASICRESP * resp, X509 * cert) {
  return ossl_x509_add_cert_new(&resp->certs, cert, 1);
}

c_fn int OCSP_basic_sign_ctx(OCSP_BASICRESP * brsp, X509 * signer, EVP_MD_CTX * ctx, const struct stack_st_X509 * certs, unsigned long flags) {
  OCSP_RESPID * rid;
  EVP_PKEY_CTX * pkctx;
  EVP_PKEY * pkey;
  if (ctx == ((void *)0) || (pkctx = EVP_MD_CTX_get_pkey_ctx(ctx)) == ((void *)0)) {
    (ERR_new(), ERR_set_debug("crypto/ocsp/ocsp_srv.c", 174, __func__), ERR_set_error)((39), (130), ((void *)0));
    goto err;
  }
  pkey = EVP_PKEY_CTX_get0_pkey(pkctx);
  if (pkey == ((void *)0) || !X509_check_private_key(signer, pkey)) {
    (ERR_new(), ERR_set_debug("crypto/ocsp/ocsp_srv.c", 180, __func__), ERR_set_error)((39), (110), ((void *)0));
    goto err;
  }
  if (!(flags & 1)) {
    if (!OCSP_basic_add1_cert(brsp, signer) || !X509_add_certs(brsp->certs, certs, 1))
      goto err;
  }
  rid = &brsp->tbsResponseData.responderId;
  if (flags & 1024) {
    if (!OCSP_RESPID_set_by_key(rid, signer))
      goto err;
  } else
    if (!OCSP_RESPID_set_by_name(rid, signer)) {
      goto err;
    }
  if (!(flags & 2048) && !X509_gmtime_adj(brsp->tbsResponseData.producedAt, 0))
    goto err;
  if (!ASN1_item_sign_ctx((OCSP_RESPDATA_it()), &(brsp)->signatureAlgorithm, ((void *)0), (brsp)->signature, &(brsp)->tbsResponseData, ctx))
    goto err;
  return 1;
  err:
  return 0;
}

c_fn int OCSP_basic_sign(OCSP_BASICRESP * brsp, X509 * signer, EVP_PKEY * key, const EVP_MD * dgst, const struct stack_st_X509 * certs, unsigned long flags) {
  EVP_MD_CTX * ctx = EVP_MD_CTX_new();
  EVP_PKEY_CTX * pkctx = ((void *)0);
  OSSL_LIB_CTX * libctx;
  const char * propq;
  int i;
  if (ctx == ((void *)0))
    return 0;
  ossl_x509_get0_libctx(signer, &libctx, &propq);
  if (!EVP_DigestSignInit_ex(ctx, &pkctx, EVP_MD_get0_name(dgst), libctx, propq, key, ((void *)0))) {
    EVP_MD_CTX_free(ctx);
    return 0;
  }
  i = OCSP_basic_sign_ctx(brsp, signer, ctx, certs, flags);
  EVP_MD_CTX_free(ctx);
  return i;
}

c_fn int OCSP_RESPID_set_by_name(OCSP_RESPID * respid, X509 * cert) {
  X509_NAME * name;
  if (respid == ((void *)0) || cert == ((void *)0))
    return 0;
  name = X509_NAME_dup(X509_get_subject_name(cert));
  if (name == ((void *)0))
    return 0;
  if (respid->type == 1)
    ASN1_OCTET_STRING_free(respid->value.byKey);
  else
    if (respid->type == 0)
      X509_NAME_free(respid->value.byName);
  respid->value.byName = name;
  respid->type = 0;
  return 1;
}

c_fn int OCSP_RESPID_set_by_key_ex(OCSP_RESPID * respid, X509 * cert, OSSL_LIB_CTX * libctx, const char * propq) {
  ASN1_OCTET_STRING * byKey = ((void *)0);
  unsigned char md[20];
  EVP_MD * sha1;
  int ret = 0;
  if (respid == ((void *)0) || cert == ((void *)0))
    return 0;
  sha1 = EVP_MD_fetch(libctx, "SHA1", propq);
  if (sha1 == ((void *)0))
    return 0;
  if (!X509_pubkey_digest(cert, sha1, md, ((void *)0)))
    goto err;
  byKey = ASN1_OCTET_STRING_new();
  if (byKey == ((void *)0))
    goto err;
  if (!(ASN1_OCTET_STRING_set(byKey, md, 20))) {
    ASN1_OCTET_STRING_free(byKey);
    goto err;
  }
  if (respid->type == 1)
    ASN1_OCTET_STRING_free(respid->value.byKey);
  else
    if (respid->type == 0)
      X509_NAME_free(respid->value.byName);
  respid->type = 1;
  respid->value.byKey = byKey;
  ret = 1;
  err:
  EVP_MD_free(sha1);
  return ret;
}

c_fn int OCSP_RESPID_set_by_key(OCSP_RESPID * respid, X509 * cert) {
  OSSL_LIB_CTX * libctx;
  const char * propq;
  if (cert == ((void *)0))
    return 0;
  ossl_x509_get0_libctx(cert, &libctx, &propq);
  return OCSP_RESPID_set_by_key_ex(respid, cert, libctx, propq);
}

c_fn int OCSP_RESPID_match_ex(OCSP_RESPID * respid, X509 * cert, OSSL_LIB_CTX * libctx, const char * propq) {
  EVP_MD * sha1 = ((void *)0);
  int ret = 0;
  if (respid->type == 1) {
    unsigned char md[20];
    sha1 = EVP_MD_fetch(libctx, "SHA1", propq);
    if (sha1 == ((void *)0))
      goto err;
    if (respid->value.byKey == ((void *)0))
      goto err;
    if (!X509_pubkey_digest(cert, sha1, md, ((void *)0)))
      goto err;
    ret = (ASN1_STRING_get_length(respid->value.byKey) == 20) && (memcmp(ASN1_STRING_get0_data(respid->value.byKey), md, 20) == 0);
  } else
    if (respid->type == 0) {
      if (respid->value.byName == ((void *)0))
        return 0;
      return X509_NAME_cmp(respid->value.byName, X509_get_subject_name(cert)) == 0;
    }
  err:
  EVP_MD_free(sha1);
  return ret;
}

c_fn int OCSP_RESPID_match(OCSP_RESPID * respid, X509 * cert) {
  OSSL_LIB_CTX * libctx;
  const char * propq;
  if (cert == ((void *)0))
    return 0;
  ossl_x509_get0_libctx(cert, &libctx, &propq);
  return OCSP_RESPID_match_ex(respid, cert, libctx, propq);
}

c_tu_end sourceTU

end OpenSSL.CryptoOcsp.OcspSrv
