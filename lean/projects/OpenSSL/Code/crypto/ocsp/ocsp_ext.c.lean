import C99.DSL

set_option maxRecDepth 2000000
set_option maxHeartbeats 0

namespace OpenSSL.CryptoOcsp.OcspExt

open C99

c_tu_begin sourceTU "crypto/ocsp/ocsp_ext.c"


c_typedef unsigned long size_t;

c_typedef unsigned long __uint64_t;

c_pp "extern void * memcpy(void *restrict, const void *restrict, size_t) __attribute__((nothrow, nonnull(1, 2)));"
c_proto extern void * memcpy(void * __dest, const void * __src, size_t __n);

c_typedef __uint64_t uint64_t;

c_fwd struct stack_st;

c_typedef struct stack_st OPENSSL_STACK;

c_typedef void (*OPENSSL_sk_freefunc)(void *);

c_typedef void (*OPENSSL_sk_freefunc_thunk)(OPENSSL_sk_freefunc, void *);

c_typedef void * (*OPENSSL_sk_copyfunc)(const void *);

c_typedef void * (*OPENSSL_sk_copyfunc_thunk)(OPENSSL_sk_copyfunc, const void *);

c_proto OPENSSL_STACK * OPENSSL_sk_new_null(void);

c_proto OPENSSL_STACK * OPENSSL_sk_set_thunks(OPENSSL_STACK * st, OPENSSL_sk_freefunc_thunk f_thunk);

c_typedef int (*c2lean_fp_1)(const void *, const void *);

c_proto OPENSSL_STACK * OPENSSL_sk_set_cmp_thunks(OPENSSL_STACK * st, int (*c_thunk)(c2lean_fp_1, const void *, const void *));

c_proto OPENSSL_STACK * OPENSSL_sk_set_copy_thunks(OPENSSL_STACK * st, OPENSSL_sk_copyfunc_thunk cp_thunk);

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

c_fwd struct X509_algor_st;

c_typedef struct X509_algor_st X509_ALGOR;

c_fwd struct X509_name_st;

c_typedef struct X509_name_st X509_NAME;

c_fwd struct ocsp_responder_id_st;

c_typedef struct ocsp_responder_id_st OCSP_RESPID;

c_pp "void * CRYPTO_malloc(size_t, const char *, int) __attribute__((malloc));"
c_proto void * CRYPTO_malloc(size_t num, const char * file, int line);

c_proto void CRYPTO_free(void * ptr, const char * file, int line);

c_struct buf_mem_st {
  size_t length;
  char * data;
  size_t max;
  unsigned long flags;
};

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
c_fn static inline OPENSSL_STACK * ossl_check_ASN1_OBJECT_sk_type(struct stack_st_ASN1_OBJECT * sk) {
  return (OPENSSL_STACK *)sk;
}

c_pp "__attribute__((unused))"
c_fn static inline OPENSSL_sk_freefunc ossl_check_ASN1_OBJECT_freefunc_type(sk_ASN1_OBJECT_freefunc fr) {
  return (OPENSSL_sk_freefunc)fr;
}

c_proto void ASN1_OBJECT_free(ASN1_OBJECT * a);

c_proto extern ASN1_INTEGER * ASN1_INTEGER_new(void);

c_proto int ASN1_GENERALIZEDTIME_set_string(ASN1_GENERALIZEDTIME * s, const char * str);

c_proto int ASN1_OCTET_STRING_cmp(const ASN1_OCTET_STRING * a, const ASN1_OCTET_STRING * b);

c_proto extern ASN1_IA5STRING * ASN1_IA5STRING_new(void);

c_proto extern void ASN1_IA5STRING_free(ASN1_IA5STRING * a);

c_proto extern ASN1_GENERALIZEDTIME * ASN1_GENERALIZEDTIME_new(void);

c_proto extern void ASN1_GENERALIZEDTIME_free(ASN1_GENERALIZEDTIME * a);

c_proto int ASN1_INTEGER_set(ASN1_INTEGER * a, long v);

c_proto void ASN1_put_object(unsigned char * * pp, int constructed, int length, int tag, int xclass);

c_proto int ASN1_object_size(int constructed, int length, int tag);

c_proto ASN1_OBJECT * OBJ_nid2obj(int n);

c_proto int OBJ_txt2nid(const char * s);

c_fwd struct stack_st_X509;

c_struct X509_algor_st {
  ASN1_OBJECT * algorithm;
  ASN1_TYPE * parameter;
};

c_fwd struct stack_st_X509_NAME_ENTRY;

c_fwd struct X509_extension_st;

c_typedef struct X509_extension_st X509_EXTENSION;

c_fwd struct stack_st_X509_EXTENSION;

c_proto extern X509_NAME * X509_NAME_dup(const X509_NAME * a);

c_proto extern void X509_NAME_free(X509_NAME * a);

c_proto int X509v3_get_ext_count(const struct stack_st_X509_EXTENSION * x);

c_proto int X509v3_get_ext_by_NID(const struct stack_st_X509_EXTENSION * x, int nid, int lastpos);

c_proto int X509v3_get_ext_by_OBJ(const struct stack_st_X509_EXTENSION * x, const ASN1_OBJECT * obj, int lastpos);

c_proto int X509v3_get_ext_by_critical(const struct stack_st_X509_EXTENSION * x, int crit, int lastpos);

c_proto const X509_EXTENSION * X509v3_get_ext(const struct stack_st_X509_EXTENSION * x, int loc);

c_proto X509_EXTENSION * X509v3_delete_extension(struct stack_st_X509_EXTENSION * * x, int loc);

c_proto struct stack_st_X509_EXTENSION * X509v3_add_ext(struct stack_st_X509_EXTENSION * * x, const X509_EXTENSION * ex, int loc);

c_proto const ASN1_OCTET_STRING * X509_EXTENSION_get_data(const X509_EXTENSION * ne);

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

c_struct ACCESS_DESCRIPTION_st {
  ASN1_OBJECT * method;
  GENERAL_NAME * location;
};

c_typedef struct ACCESS_DESCRIPTION_st ACCESS_DESCRIPTION;

c_fwd struct stack_st_ACCESS_DESCRIPTION;

c_typedef void (*sk_ACCESS_DESCRIPTION_freefunc)(ACCESS_DESCRIPTION *);

c_typedef ACCESS_DESCRIPTION * (*sk_ACCESS_DESCRIPTION_copyfunc)(const ACCESS_DESCRIPTION *);

c_fn static inline void sk_ACCESS_DESCRIPTION_freefunc_thunk(OPENSSL_sk_freefunc freefunc_arg, void * ptr) {
  sk_ACCESS_DESCRIPTION_freefunc freefunc = (sk_ACCESS_DESCRIPTION_freefunc)freefunc_arg;
  freefunc((ACCESS_DESCRIPTION *)ptr);
}

c_fn static inline void * sk_ACCESS_DESCRIPTION_copyfunc_thunk(OPENSSL_sk_copyfunc copyfunc_arg, const void * ptr) {
  sk_ACCESS_DESCRIPTION_copyfunc copyfunc = (sk_ACCESS_DESCRIPTION_copyfunc)copyfunc_arg;
  return (void *)copyfunc((const ACCESS_DESCRIPTION *)ptr);
}

c_fn static inline int sk_ACCESS_DESCRIPTION_cmpfunc_thunk(int (*cmp)(const void *, const void *), const void * a, const void * b) {
  int (*realcmp)(const ACCESS_DESCRIPTION *const *, const ACCESS_DESCRIPTION *const *) = (int (*)(const ACCESS_DESCRIPTION *const *, const ACCESS_DESCRIPTION *const *))(cmp);
  const ACCESS_DESCRIPTION *const * at = (const ACCESS_DESCRIPTION *const *)a;
  const ACCESS_DESCRIPTION *const * bt = (const ACCESS_DESCRIPTION *const *)b;
  return realcmp(at, bt);
}

c_pp "__attribute__((unused))"
c_fn static inline ACCESS_DESCRIPTION * ossl_check_ACCESS_DESCRIPTION_type(ACCESS_DESCRIPTION * ptr) {
  return ptr;
}

c_pp "__attribute__((unused))"
c_fn static inline OPENSSL_STACK * ossl_check_ACCESS_DESCRIPTION_sk_type(struct stack_st_ACCESS_DESCRIPTION * sk) {
  return (OPENSSL_STACK *)sk;
}

c_proto extern ACCESS_DESCRIPTION * ACCESS_DESCRIPTION_new(void);

c_proto extern void ACCESS_DESCRIPTION_free(ACCESS_DESCRIPTION * a);

c_proto void * X509V3_get_d2i(const struct stack_st_X509_EXTENSION * x, int nid, int * crit, int * idx);

c_proto X509_EXTENSION * X509V3_EXT_i2d(int ext_nid, int crit, void * ext_struc);

c_proto int X509V3_add1_i2d(struct stack_st_X509_EXTENSION * * x, int nid, void * value, int crit, unsigned long flags);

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

c_fwd struct ocsp_revoked_info_st;

c_typedef struct ocsp_revoked_info_st OCSP_REVOKEDINFO;

c_fwd struct ocsp_cert_status_st;

c_typedef struct ocsp_cert_status_st OCSP_CERTSTATUS;

c_fwd struct ocsp_single_response_st;

c_typedef struct ocsp_single_response_st OCSP_SINGLERESP;

c_fwd struct stack_st_OCSP_SINGLERESP;

c_fwd struct ocsp_response_data_st;

c_typedef struct ocsp_response_data_st OCSP_RESPDATA;

c_fwd struct ocsp_basic_response_st;

c_typedef struct ocsp_basic_response_st OCSP_BASICRESP;

c_fwd struct ocsp_crl_id_st;

c_typedef struct ocsp_crl_id_st OCSP_CRLID;

c_fwd struct ocsp_service_locator_st;

c_typedef struct ocsp_service_locator_st OCSP_SERVICELOC;

c_proto int OCSP_REQUEST_get_ext_by_NID(OCSP_REQUEST * x, int nid, int lastpos);

c_proto const X509_EXTENSION * OCSP_REQUEST_get_ext(OCSP_REQUEST * x, int loc);

c_proto int OCSP_BASICRESP_get_ext_by_NID(OCSP_BASICRESP * x, int nid, int lastpos);

c_proto const X509_EXTENSION * OCSP_BASICRESP_get_ext(OCSP_BASICRESP * x, int loc);

c_proto int OCSP_BASICRESP_add_ext(OCSP_BASICRESP * x, const X509_EXTENSION * ex, int loc);

c_proto extern OCSP_CRLID * OCSP_CRLID_new(void);

c_proto extern void OCSP_CRLID_free(OCSP_CRLID * a);

c_proto extern OCSP_SERVICELOC * OCSP_SERVICELOC_new(void);

c_proto extern void OCSP_SERVICELOC_free(OCSP_SERVICELOC * a);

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

c_struct ocsp_crl_id_st {
  ASN1_IA5STRING * crlUrl;
  ASN1_INTEGER * crlNum;
  ASN1_GENERALIZEDTIME * crlTime;
};

c_struct ocsp_service_locator_st {
  X509_NAME * issuer;
  struct stack_st_ACCESS_DESCRIPTION * locator;
};

c_proto int RAND_bytes(unsigned char * buf, int num);

c_fn int OCSP_REQUEST_get_ext_count(OCSP_REQUEST * x) {
  return X509v3_get_ext_count(x->tbsRequest.requestExtensions);
}

c_fn int OCSP_REQUEST_get_ext_by_NID(OCSP_REQUEST * x, int nid, int lastpos) {
  return (X509v3_get_ext_by_NID(x->tbsRequest.requestExtensions, nid, lastpos));
}

c_fn int OCSP_REQUEST_get_ext_by_OBJ(OCSP_REQUEST * x, const ASN1_OBJECT * obj, int lastpos) {
  return (X509v3_get_ext_by_OBJ(x->tbsRequest.requestExtensions, obj, lastpos));
}

c_fn int OCSP_REQUEST_get_ext_by_critical(OCSP_REQUEST * x, int crit, int lastpos) {
  return (X509v3_get_ext_by_critical(x->tbsRequest.requestExtensions, crit, lastpos));
}

c_fn const X509_EXTENSION * OCSP_REQUEST_get_ext(OCSP_REQUEST * x, int loc) {
  return X509v3_get_ext(x->tbsRequest.requestExtensions, loc);
}

c_fn X509_EXTENSION * OCSP_REQUEST_delete_ext(OCSP_REQUEST * x, int loc) {
  return X509v3_delete_extension(&x->tbsRequest.requestExtensions, loc);
}

c_fn void * OCSP_REQUEST_get1_ext_d2i(OCSP_REQUEST * x, int nid, int * crit, int * idx) {
  return X509V3_get_d2i(x->tbsRequest.requestExtensions, nid, crit, idx);
}

c_fn int OCSP_REQUEST_add1_ext_i2d(OCSP_REQUEST * x, int nid, void * value, int crit, unsigned long flags) {
  return X509V3_add1_i2d(&x->tbsRequest.requestExtensions, nid, value, crit, flags);
}

c_fn int OCSP_REQUEST_add_ext(OCSP_REQUEST * x, const X509_EXTENSION * ex, int loc) {
  return (X509v3_add_ext(&(x->tbsRequest.requestExtensions), ex, loc) != ((void *)0));
}

c_fn int OCSP_ONEREQ_get_ext_count(OCSP_ONEREQ * x) {
  return X509v3_get_ext_count(x->singleRequestExtensions);
}

c_fn int OCSP_ONEREQ_get_ext_by_NID(OCSP_ONEREQ * x, int nid, int lastpos) {
  return X509v3_get_ext_by_NID(x->singleRequestExtensions, nid, lastpos);
}

c_fn int OCSP_ONEREQ_get_ext_by_OBJ(OCSP_ONEREQ * x, const ASN1_OBJECT * obj, int lastpos) {
  return X509v3_get_ext_by_OBJ(x->singleRequestExtensions, obj, lastpos);
}

c_fn int OCSP_ONEREQ_get_ext_by_critical(OCSP_ONEREQ * x, int crit, int lastpos) {
  return (X509v3_get_ext_by_critical(x->singleRequestExtensions, crit, lastpos));
}

c_fn const X509_EXTENSION * OCSP_ONEREQ_get_ext(OCSP_ONEREQ * x, int loc) {
  return X509v3_get_ext(x->singleRequestExtensions, loc);
}

c_fn X509_EXTENSION * OCSP_ONEREQ_delete_ext(OCSP_ONEREQ * x, int loc) {
  return X509v3_delete_extension(&x->singleRequestExtensions, loc);
}

c_fn void * OCSP_ONEREQ_get1_ext_d2i(OCSP_ONEREQ * x, int nid, int * crit, int * idx) {
  return X509V3_get_d2i(x->singleRequestExtensions, nid, crit, idx);
}

c_fn int OCSP_ONEREQ_add1_ext_i2d(OCSP_ONEREQ * x, int nid, void * value, int crit, unsigned long flags) {
  return X509V3_add1_i2d(&x->singleRequestExtensions, nid, value, crit, flags);
}

c_fn int OCSP_ONEREQ_add_ext(OCSP_ONEREQ * x, const X509_EXTENSION * ex, int loc) {
  return (X509v3_add_ext(&(x->singleRequestExtensions), ex, loc) != ((void *)0));
}

c_fn int OCSP_BASICRESP_get_ext_count(OCSP_BASICRESP * x) {
  return X509v3_get_ext_count(x->tbsResponseData.responseExtensions);
}

c_fn int OCSP_BASICRESP_get_ext_by_NID(OCSP_BASICRESP * x, int nid, int lastpos) {
  return (X509v3_get_ext_by_NID(x->tbsResponseData.responseExtensions, nid, lastpos));
}

c_fn int OCSP_BASICRESP_get_ext_by_OBJ(OCSP_BASICRESP * x, const ASN1_OBJECT * obj, int lastpos) {
  return (X509v3_get_ext_by_OBJ(x->tbsResponseData.responseExtensions, obj, lastpos));
}

c_fn int OCSP_BASICRESP_get_ext_by_critical(OCSP_BASICRESP * x, int crit, int lastpos) {
  return (X509v3_get_ext_by_critical(x->tbsResponseData.responseExtensions, crit, lastpos));
}

c_fn const X509_EXTENSION * OCSP_BASICRESP_get_ext(OCSP_BASICRESP * x, int loc) {
  return X509v3_get_ext(x->tbsResponseData.responseExtensions, loc);
}

c_fn X509_EXTENSION * OCSP_BASICRESP_delete_ext(OCSP_BASICRESP * x, int loc) {
  return X509v3_delete_extension(&x->tbsResponseData.responseExtensions, loc);
}

c_fn void * OCSP_BASICRESP_get1_ext_d2i(OCSP_BASICRESP * x, int nid, int * crit, int * idx) {
  return X509V3_get_d2i(x->tbsResponseData.responseExtensions, nid, crit, idx);
}

c_fn int OCSP_BASICRESP_add1_ext_i2d(OCSP_BASICRESP * x, int nid, void * value, int crit, unsigned long flags) {
  return X509V3_add1_i2d(&x->tbsResponseData.responseExtensions, nid, value, crit, flags);
}

c_fn int OCSP_BASICRESP_add_ext(OCSP_BASICRESP * x, const X509_EXTENSION * ex, int loc) {
  return (X509v3_add_ext(&(x->tbsResponseData.responseExtensions), ex, loc) != ((void *)0));
}

c_fn int OCSP_SINGLERESP_get_ext_count(OCSP_SINGLERESP * x) {
  return X509v3_get_ext_count(x->singleExtensions);
}

c_fn int OCSP_SINGLERESP_get_ext_by_NID(OCSP_SINGLERESP * x, int nid, int lastpos) {
  return X509v3_get_ext_by_NID(x->singleExtensions, nid, lastpos);
}

c_fn int OCSP_SINGLERESP_get_ext_by_OBJ(OCSP_SINGLERESP * x, const ASN1_OBJECT * obj, int lastpos) {
  return X509v3_get_ext_by_OBJ(x->singleExtensions, obj, lastpos);
}

c_fn int OCSP_SINGLERESP_get_ext_by_critical(OCSP_SINGLERESP * x, int crit, int lastpos) {
  return X509v3_get_ext_by_critical(x->singleExtensions, crit, lastpos);
}

c_fn const X509_EXTENSION * OCSP_SINGLERESP_get_ext(OCSP_SINGLERESP * x, int loc) {
  return X509v3_get_ext(x->singleExtensions, loc);
}

c_fn X509_EXTENSION * OCSP_SINGLERESP_delete_ext(OCSP_SINGLERESP * x, int loc) {
  return X509v3_delete_extension(&x->singleExtensions, loc);
}

c_fn void * OCSP_SINGLERESP_get1_ext_d2i(OCSP_SINGLERESP * x, int nid, int * crit, int * idx) {
  return X509V3_get_d2i(x->singleExtensions, nid, crit, idx);
}

c_fn int OCSP_SINGLERESP_add1_ext_i2d(OCSP_SINGLERESP * x, int nid, void * value, int crit, unsigned long flags) {
  return X509V3_add1_i2d(&x->singleExtensions, nid, value, crit, flags);
}

c_fn int OCSP_SINGLERESP_add_ext(OCSP_SINGLERESP * x, const X509_EXTENSION * ex, int loc) {
  return (X509v3_add_ext(&(x->singleExtensions), ex, loc) != ((void *)0));
}

c_fn static int ocsp_add1_nonce(struct stack_st_X509_EXTENSION * * exts, unsigned char * val, int len) {
  unsigned char * tmpval;
  ASN1_OCTET_STRING os;
  int ret = 0;
  if (len <= 0)
    len = 16;
  os.length = ASN1_object_size(0, len, 4);
  if (os.length < 0)
    return 0;
  os.data = CRYPTO_malloc(os.length, "crypto/ocsp/ocsp_ext.c", 254);
  if (os.data == ((void *)0))
    goto err;
  tmpval = os.data;
  ASN1_put_object(&tmpval, 0, len, 4, 0);
  if (val)
    memcpy(tmpval, val, len);
  else
    if (RAND_bytes(tmpval, len) <= 0)
      goto err;
  if (X509V3_add1_i2d(exts, 366, &os, 0, 2L) <= 0)
    goto err;
  ret = 1;
  err:
  CRYPTO_free(os.data, "crypto/ocsp/ocsp_ext.c", 269);
  return ret;
}

c_fn int OCSP_request_add1_nonce(OCSP_REQUEST * req, unsigned char * val, int len) {
  return ocsp_add1_nonce(&req->tbsRequest.requestExtensions, val, len);
}

c_fn int OCSP_basic_add1_nonce(OCSP_BASICRESP * resp, unsigned char * val, int len) {
  return ocsp_add1_nonce(&resp->tbsResponseData.responseExtensions, val, len);
}

c_fn int OCSP_check_nonce(OCSP_REQUEST * req, OCSP_BASICRESP * bs) {
  int req_idx;
  int resp_idx;
  const X509_EXTENSION * req_ext;
  const X509_EXTENSION * resp_ext;
  req_idx = OCSP_REQUEST_get_ext_by_NID(req, 366, -1);
  resp_idx = OCSP_BASICRESP_get_ext_by_NID(bs, 366, -1);
  if ((req_idx < 0) && (resp_idx < 0))
    return 2;
  if ((req_idx >= 0) && (resp_idx < 0))
    return -1;
  if ((req_idx < 0) && (resp_idx >= 0))
    return 3;
  req_ext = OCSP_REQUEST_get_ext(req, req_idx);
  resp_ext = OCSP_BASICRESP_get_ext(bs, resp_idx);
  if (ASN1_OCTET_STRING_cmp(X509_EXTENSION_get_data(req_ext), X509_EXTENSION_get_data(resp_ext)))
    return 0;
  return 1;
}

c_fn int OCSP_copy_nonce(OCSP_BASICRESP * resp, OCSP_REQUEST * req) {
  const X509_EXTENSION * req_ext;
  int req_idx;
  req_idx = OCSP_REQUEST_get_ext_by_NID(req, 366, -1);
  if (req_idx < 0)
    return 2;
  req_ext = OCSP_REQUEST_get_ext(req, req_idx);
  return OCSP_BASICRESP_add_ext(resp, req_ext, -1);
}

c_fn X509_EXTENSION * OCSP_crlID_new(const char * url, long * n, char * tim) {
  X509_EXTENSION * x = ((void *)0);
  OCSP_CRLID * cid = ((void *)0);
  if ((cid = OCSP_CRLID_new()) == ((void *)0))
    goto err;
  if (url) {
    if ((cid->crlUrl = ASN1_IA5STRING_new()) == ((void *)0))
      goto err;
    if (!(ossl_asn1_string_set1_string(cid->crlUrl, url)))
      goto err;
  }
  if (n) {
    if ((cid->crlNum = ASN1_INTEGER_new()) == ((void *)0))
      goto err;
    if (!(ASN1_INTEGER_set(cid->crlNum, *n)))
      goto err;
  }
  if (tim) {
    if ((cid->crlTime = ASN1_GENERALIZEDTIME_new()) == ((void *)0))
      goto err;
    if (!(ASN1_GENERALIZEDTIME_set_string(cid->crlTime, tim)))
      goto err;
  }
  x = X509V3_EXT_i2d(367, 0, cid);
  err:
  OCSP_CRLID_free(cid);
  return x;
}

c_fn X509_EXTENSION * OCSP_accept_responses_new(char * * oids) {
  int nid;
  struct stack_st_ASN1_OBJECT * sk = ((void *)0);
  ASN1_OBJECT * o = ((void *)0);
  X509_EXTENSION * x = ((void *)0);
  if ((sk = ((struct stack_st_ASN1_OBJECT *)OPENSSL_sk_set_thunks(OPENSSL_sk_set_copy_thunks(OPENSSL_sk_set_cmp_thunks(OPENSSL_sk_new_null(), sk_ASN1_OBJECT_cmpfunc_thunk), sk_ASN1_OBJECT_copyfunc_thunk), sk_ASN1_OBJECT_freefunc_thunk))) == ((void *)0))
    goto err;
  while (oids && *oids) {
    if ((nid = OBJ_txt2nid(*oids)) != 0 && (o = OBJ_nid2obj(nid)))
      if (!OPENSSL_sk_push(ossl_check_ASN1_OBJECT_sk_type(sk), ossl_check_ASN1_OBJECT_type(o)))
        goto err;
    oids++;
  }
  x = X509V3_EXT_i2d(368, 0, sk);
  err:
  OPENSSL_sk_pop_free(ossl_check_ASN1_OBJECT_sk_type(sk), ossl_check_ASN1_OBJECT_freefunc_type(ASN1_OBJECT_free));
  return x;
}

c_fn X509_EXTENSION * OCSP_archive_cutoff_new(char * tim) {
  X509_EXTENSION * x = ((void *)0);
  ASN1_GENERALIZEDTIME * gt = ((void *)0);
  if ((gt = ASN1_GENERALIZEDTIME_new()) == ((void *)0))
    goto err;
  if (!(ASN1_GENERALIZEDTIME_set_string(gt, tim)))
    goto err;
  x = X509V3_EXT_i2d(370, 0, gt);
  err:
  ASN1_GENERALIZEDTIME_free(gt);
  return x;
}

c_fn X509_EXTENSION * OCSP_url_svcloc_new(const X509_NAME * issuer, const char * * urls) {
  X509_EXTENSION * x = ((void *)0);
  ASN1_IA5STRING * ia5 = ((void *)0);
  OCSP_SERVICELOC * sloc = ((void *)0);
  ACCESS_DESCRIPTION * ad = ((void *)0);
  if ((sloc = OCSP_SERVICELOC_new()) == ((void *)0))
    goto err;
  X509_NAME_free(sloc->issuer);
  if ((sloc->issuer = X509_NAME_dup(issuer)) == ((void *)0))
    goto err;
  if (urls && *urls && (sloc->locator = ((struct stack_st_ACCESS_DESCRIPTION *)OPENSSL_sk_set_thunks(OPENSSL_sk_set_copy_thunks(OPENSSL_sk_set_cmp_thunks(OPENSSL_sk_new_null(), sk_ACCESS_DESCRIPTION_cmpfunc_thunk), sk_ACCESS_DESCRIPTION_copyfunc_thunk), sk_ACCESS_DESCRIPTION_freefunc_thunk))) == ((void *)0))
    goto err;
  while (urls && *urls) {
    if ((ad = ACCESS_DESCRIPTION_new()) == ((void *)0))
      goto err;
    if ((ad->method = OBJ_nid2obj(178)) == ((void *)0))
      goto err;
    if ((ia5 = ASN1_IA5STRING_new()) == ((void *)0))
      goto err;
    if (!ossl_asn1_string_set1_string((ASN1_STRING *)ia5, *urls))
      goto err;
    ad->location->type = 6;
    ad->location->d.ia5 = ia5;
    ia5 = ((void *)0);
    if (!OPENSSL_sk_push(ossl_check_ACCESS_DESCRIPTION_sk_type(sloc->locator), ossl_check_ACCESS_DESCRIPTION_type(ad)))
      goto err;
    ad = ((void *)0);
    urls++;
  }
  x = X509V3_EXT_i2d(371, 0, sloc);
  err:
  ASN1_IA5STRING_free(ia5);
  ACCESS_DESCRIPTION_free(ad);
  OCSP_SERVICELOC_free(sloc);
  return x;
}

c_tu_end sourceTU

end OpenSSL.CryptoOcsp.OcspExt
