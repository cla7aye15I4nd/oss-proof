import C99.DSL

set_option maxRecDepth 2000000
set_option maxHeartbeats 0

namespace OpenSSL.CryptoOcsp.OcspCl

open C99

c_tu_begin sourceTU "crypto/ocsp/ocsp_cl.c"


c_typedef unsigned long size_t;

c_typedef unsigned int __uint32_t;

c_typedef long __int64_t;

c_typedef unsigned long __uint64_t;

c_typedef long __time_t;

c_typedef __time_t time_t;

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

c_pp "extern time_t time(time_t *) __attribute__((nothrow));"
c_proto extern time_t time(time_t * __timer);

c_typedef __int64_t int64_t;

c_typedef __uint32_t uint32_t;

c_typedef __uint64_t uint64_t;

c_fwd struct stack_st;

c_typedef struct stack_st OPENSSL_STACK;

c_proto int OPENSSL_sk_num(const OPENSSL_STACK * arg0);

c_proto void * OPENSSL_sk_value(const OPENSSL_STACK * arg0, int arg1);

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

c_proto int ASN1_GENERALIZEDTIME_check(const ASN1_GENERALIZEDTIME * a);

c_proto extern ASN1_OCTET_STRING * ASN1_OCTET_STRING_dup(const ASN1_OCTET_STRING * a);

c_proto int ASN1_TIME_to_tm(const ASN1_TIME * s, struct tm * tm);

c_proto long ASN1_ENUMERATED_get(const ASN1_ENUMERATED * a);

c_proto int ASN1_item_sign_ex(const ASN1_ITEM * it, X509_ALGOR * algor1, X509_ALGOR * algor2, ASN1_BIT_STRING * signature, const void * data, const ASN1_OCTET_STRING * id, EVP_PKEY * pkey, const EVP_MD * md, OSSL_LIB_CTX * libctx, const char * propq);

c_proto void * ASN1_item_unpack(const ASN1_STRING * oct, const ASN1_ITEM * it);

c_proto void ERR_new(void);

c_proto void ERR_set_debug(const char * file, int line, const char * func);

c_proto void ERR_set_error(int lib, int reason, const char * fmt, ...);

c_proto int OBJ_obj2nid(const ASN1_OBJECT * o);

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

c_proto extern X509_NAME * X509_NAME_dup(const X509_NAME * a);

c_proto const X509_NAME * X509_get_subject_name(const X509 * a);

c_proto int X509_check_private_key(const X509 * cert, const EVP_PKEY * pkey);

c_proto int X509_add_certs(struct stack_st_X509 * sk, const struct stack_st_X509 * certs, int flags);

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

c_proto int GENERAL_NAME_set1_X509_NAME(GENERAL_NAME * * tgt, const X509_NAME * src);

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
c_fn static inline OCSP_ONEREQ * ossl_check_OCSP_ONEREQ_type(OCSP_ONEREQ * ptr) {
  return ptr;
}

c_pp "__attribute__((unused))"
c_fn static inline OPENSSL_STACK * ossl_check_OCSP_ONEREQ_sk_type(struct stack_st_OCSP_ONEREQ * sk) {
  return (OPENSSL_STACK *)sk;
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

c_pp "__attribute__((unused))"
c_fn static inline const OPENSSL_STACK * ossl_check_const_OCSP_SINGLERESP_sk_type(const struct stack_st_OCSP_SINGLERESP * sk) {
  return (const OPENSSL_STACK *)sk;
}

c_fwd struct ocsp_response_data_st;

c_typedef struct ocsp_response_data_st OCSP_RESPDATA;

c_fwd struct ocsp_basic_response_st;

c_typedef struct ocsp_basic_response_st OCSP_BASICRESP;

c_proto int OCSP_request_set1_name(OCSP_REQUEST * req, const X509_NAME * nm);

c_proto int OCSP_request_add1_cert(OCSP_REQUEST * req, X509 * cert);

c_proto OCSP_SINGLERESP * OCSP_resp_get0(OCSP_BASICRESP * bs, int idx);

c_proto int OCSP_resp_find(OCSP_BASICRESP * bs, OCSP_CERTID * id, int last);

c_proto int OCSP_single_get0_status(OCSP_SINGLERESP * single, int * reason, ASN1_GENERALIZEDTIME * * revtime, ASN1_GENERALIZEDTIME * * thisupd, ASN1_GENERALIZEDTIME * * nextupd);

c_proto int OCSP_id_cmp(const OCSP_CERTID * a, const OCSP_CERTID * b);

c_proto extern const ASN1_ITEM * OCSP_BASICRESP_it(void);

c_proto extern OCSP_ONEREQ * OCSP_ONEREQ_new(void);

c_proto extern void OCSP_ONEREQ_free(OCSP_ONEREQ * a);

c_proto extern void OCSP_CERTID_free(OCSP_CERTID * a);

c_proto extern OCSP_SIGNATURE * OCSP_SIGNATURE_new(void);

c_proto extern void OCSP_SIGNATURE_free(OCSP_SIGNATURE * a);

c_proto extern const ASN1_ITEM * OCSP_REQINFO_it(void);

c_proto int OPENSSL_tm_to_posix(const struct tm * tm, int64_t * out);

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

c_fn OCSP_ONEREQ * OCSP_request_add0_id(OCSP_REQUEST * req, OCSP_CERTID * cid) {
  OCSP_ONEREQ * one = ((void *)0);
  if ((one = OCSP_ONEREQ_new()) == ((void *)0))
    return ((void *)0);
  OCSP_CERTID_free(one->reqCert);
  one->reqCert = cid;
  if (req && !OPENSSL_sk_push(ossl_check_OCSP_ONEREQ_sk_type(req->tbsRequest.requestList), ossl_check_OCSP_ONEREQ_type(one))) {
    one->reqCert = ((void *)0);
    OCSP_ONEREQ_free(one);
    return ((void *)0);
  }
  return one;
}

c_fn int OCSP_request_set1_name(OCSP_REQUEST * req, const X509_NAME * nm) {
  return GENERAL_NAME_set1_X509_NAME(&req->tbsRequest.requestorName, nm);
}

c_fn int OCSP_request_add1_cert(OCSP_REQUEST * req, X509 * cert) {
  if (req->optionalSignature == ((void *)0) && (req->optionalSignature = OCSP_SIGNATURE_new()) == ((void *)0))
    return 0;
  if (cert == ((void *)0))
    return 1;
  return ossl_x509_add_cert_new(&req->optionalSignature->certs, cert, 1);
}

c_fn int OCSP_request_sign(OCSP_REQUEST * req, X509 * signer, EVP_PKEY * key, const EVP_MD * dgst, const struct stack_st_X509 * certs, unsigned long flags) {
  OSSL_LIB_CTX * libctx;
  const char * propq;
  if (req == ((void *)0) || signer == ((void *)0))
    return 0;
  if (!OCSP_request_set1_name(req, X509_get_subject_name(signer)))
    goto err;
  OCSP_SIGNATURE_free(req->optionalSignature);
  if ((req->optionalSignature = OCSP_SIGNATURE_new()) == ((void *)0))
    goto err;
  if (key != ((void *)0)) {
    if (!X509_check_private_key(signer, key)) {
      (ERR_new(), ERR_set_debug("crypto/ocsp/ocsp_cl.c", 90, __func__), ERR_set_error)((39), (110), ((void *)0));
      goto err;
    }
    ossl_x509_get0_libctx(signer, &libctx, &propq);
    if (!ASN1_item_sign_ex((OCSP_REQINFO_it()), &(req)->optionalSignature->signatureAlgorithm, ((void *)0), (req)->optionalSignature->signature, &(req)->tbsRequest, ((void *)0), key, dgst, libctx, propq))
      goto err;
  }
  if ((flags & 1) == 0) {
    if (!OCSP_request_add1_cert(req, signer) || !X509_add_certs(req->optionalSignature->certs, certs, 1))
      goto err;
  }
  return 1;
  err:
  OCSP_SIGNATURE_free(req->optionalSignature);
  req->optionalSignature = ((void *)0);
  return 0;
}

c_fn int OCSP_response_status(OCSP_RESPONSE * resp) {
  return ASN1_ENUMERATED_get(resp->responseStatus);
}

c_fn OCSP_BASICRESP * OCSP_response_get1_basic(OCSP_RESPONSE * resp) {
  OCSP_RESPBYTES * rb = resp->responseBytes;
  if (rb == ((void *)0)) {
    (ERR_new(), ERR_set_debug("crypto/ocsp/ocsp_cl.c", 127, __func__), ERR_set_error)((39), (108), ((void *)0));
    return ((void *)0);
  }
  if (OBJ_obj2nid(rb->responseType) != 365) {
    (ERR_new(), ERR_set_debug("crypto/ocsp/ocsp_cl.c", 131, __func__), ERR_set_error)((39), (104), ((void *)0));
    return ((void *)0);
  }
  return ASN1_item_unpack(rb->response, (OCSP_BASICRESP_it()));
}

c_fn const ASN1_OCTET_STRING * OCSP_resp_get0_signature(const OCSP_BASICRESP * bs) {
  return bs->signature;
}

c_fn const X509_ALGOR * OCSP_resp_get0_tbs_sigalg(const OCSP_BASICRESP * bs) {
  return &bs->signatureAlgorithm;
}

c_fn const OCSP_RESPDATA * OCSP_resp_get0_respdata(const OCSP_BASICRESP * bs) {
  return &bs->tbsResponseData;
}

c_fn int OCSP_resp_count(OCSP_BASICRESP * bs) {
  if (bs == ((void *)0))
    return -1;
  return OPENSSL_sk_num(ossl_check_const_OCSP_SINGLERESP_sk_type(bs->tbsResponseData.responses));
}

c_fn OCSP_SINGLERESP * OCSP_resp_get0(OCSP_BASICRESP * bs, int idx) {
  if (bs == ((void *)0))
    return ((void *)0);
  return ((OCSP_SINGLERESP *)OPENSSL_sk_value(ossl_check_const_OCSP_SINGLERESP_sk_type(bs->tbsResponseData.responses), (idx)));
}

c_fn const ASN1_GENERALIZEDTIME * OCSP_resp_get0_produced_at(const OCSP_BASICRESP * bs) {
  return bs->tbsResponseData.producedAt;
}

c_fn const struct stack_st_X509 * OCSP_resp_get0_certs(const OCSP_BASICRESP * bs) {
  return bs->certs;
}

c_fn int OCSP_resp_get0_id(const OCSP_BASICRESP * bs, const ASN1_OCTET_STRING * * pid, const X509_NAME * * pname) {
  const OCSP_RESPID * rid = &bs->tbsResponseData.responderId;
  if (rid->type == 0) {
    *pname = rid->value.byName;
    *pid = ((void *)0);
  } else
    if (rid->type == 1) {
      *pid = rid->value.byKey;
      *pname = ((void *)0);
    } else {
      return 0;
    }
  return 1;
}

c_fn int OCSP_resp_get1_id(const OCSP_BASICRESP * bs, ASN1_OCTET_STRING * * pid, X509_NAME * * pname) {
  const OCSP_RESPID * rid = &bs->tbsResponseData.responderId;
  if (rid->type == 0) {
    *pname = X509_NAME_dup(rid->value.byName);
    *pid = ((void *)0);
  } else
    if (rid->type == 1) {
      *pid = ASN1_OCTET_STRING_dup(rid->value.byKey);
      *pname = ((void *)0);
    } else {
      return 0;
    }
  if (*pname == ((void *)0) && *pid == ((void *)0))
    return 0;
  return 1;
}

c_fn int OCSP_resp_find(OCSP_BASICRESP * bs, OCSP_CERTID * id, int last) {
  int i;
  int n;
  struct stack_st_OCSP_SINGLERESP * sresp;
  OCSP_SINGLERESP * single;
  if (bs == ((void *)0))
    return -1;
  sresp = bs->tbsResponseData.responses;
  n = OPENSSL_sk_num(ossl_check_const_OCSP_SINGLERESP_sk_type(sresp));
  if (last >= n)
    return -1;
  if (last < 0)
    last = 0;
  else
    last++;
  for (i = last; i < n; i++) {
    single = ((OCSP_SINGLERESP *)OPENSSL_sk_value(ossl_check_const_OCSP_SINGLERESP_sk_type(sresp), (i)));
    if (!OCSP_id_cmp(id, single->certId))
      return i;
  }
  return -1;
}

c_fn int OCSP_single_get0_status(OCSP_SINGLERESP * single, int * reason, ASN1_GENERALIZEDTIME * * revtime, ASN1_GENERALIZEDTIME * * thisupd, ASN1_GENERALIZEDTIME * * nextupd) {
  int ret;
  OCSP_CERTSTATUS * cst;
  if (single == ((void *)0))
    return -1;
  cst = single->certStatus;
  ret = cst->type;
  if (ret == 1) {
    OCSP_REVOKEDINFO * rev = cst->value.revoked;
    if (revtime)
      *revtime = rev->revocationTime;
    if (reason) {
      if (rev->revocationReason)
        *reason = ASN1_ENUMERATED_get(rev->revocationReason);
      else
        *reason = -1;
    }
  }
  if (thisupd != ((void *)0))
    *thisupd = single->thisUpdate;
  if (nextupd != ((void *)0))
    *nextupd = single->nextUpdate;
  return ret;
}

c_fn int OCSP_resp_find_status(OCSP_BASICRESP * bs, OCSP_CERTID * id, int * status, int * reason, ASN1_GENERALIZEDTIME * * revtime, ASN1_GENERALIZEDTIME * * thisupd, ASN1_GENERALIZEDTIME * * nextupd) {
  int i = OCSP_resp_find(bs, id, -1);
  OCSP_SINGLERESP * single;
  if (i < 0)
    return 0;
  single = OCSP_resp_get0(bs, i);
  i = OCSP_single_get0_status(single, reason, revtime, thisupd, nextupd);
  if (status != ((void *)0))
    *status = i;
  return 1;
}

c_fn static int gentime_to_posix(ASN1_GENERALIZEDTIME * time, int64_t * out_time) {
  struct tm ctm;
  if (!ASN1_GENERALIZEDTIME_check(time))
    return 0;
  if (!ASN1_TIME_to_tm(time, &ctm))
    return 0;
  if (!OPENSSL_tm_to_posix(&ctm, out_time))
    return 0;
  return 1;
}

c_fn int OCSP_check_validity(ASN1_GENERALIZEDTIME * thisupd, ASN1_GENERALIZEDTIME * nextupd, long nsec, long maxsec) {
  int64_t t_now;
  int64_t this_time;
  int64_t next_time;
  int ret = 0;
  if (nsec < 0)
    nsec = 0;
  t_now = (int64_t)time(((void *)0));
  if (!gentime_to_posix(thisupd, &this_time)) {
    (ERR_new(), ERR_set_debug("crypto/ocsp/ocsp_cl.c", 337, __func__), ERR_set_error)((39), (123), ((void *)0));
    goto err;
  }
  if (this_time > t_now + nsec) {
    (ERR_new(), ERR_set_debug("crypto/ocsp/ocsp_cl.c", 342, __func__), ERR_set_error)((39), (126), ((void *)0));
    goto err;
  }
  if (maxsec >= 0 && this_time < t_now - maxsec) {
    (ERR_new(), ERR_set_debug("crypto/ocsp/ocsp_cl.c", 350, __func__), ERR_set_error)((39), (127), ((void *)0));
    goto err;
  }
  if (nextupd != ((void *)0)) {
    if (!gentime_to_posix(nextupd, &next_time)) {
      (ERR_new(), ERR_set_debug("crypto/ocsp/ocsp_cl.c", 356, __func__), ERR_set_error)((39), (122), ((void *)0));
      goto err;
    }
    if (next_time < t_now - nsec) {
      (ERR_new(), ERR_set_debug("crypto/ocsp/ocsp_cl.c", 361, __func__), ERR_set_error)((39), (125), ((void *)0));
      goto err;
    }
    if (next_time < this_time) {
      (ERR_new(), ERR_set_debug("crypto/ocsp/ocsp_cl.c", 366, __func__), ERR_set_error)((39), (124), ((void *)0));
      goto err;
    }
  }
  ret = 1;
  err:
  return ret;
}

c_fn const OCSP_CERTID * OCSP_SINGLERESP_get0_id(const OCSP_SINGLERESP * single) {
  return single->certId;
}

c_tu_end sourceTU

end OpenSSL.CryptoOcsp.OcspCl
