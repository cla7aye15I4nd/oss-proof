import C99.DSL

set_option maxRecDepth 2000000
set_option maxHeartbeats 0

namespace OpenSSL.CryptoOcsp.OcspAsn

open C99

c_tu_begin sourceTU "crypto/ocsp/ocsp_asn.c"


c_typedef unsigned long size_t;

c_typedef unsigned long __uint64_t;

c_typedef __uint64_t uint64_t;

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

c_fwd struct ASN1_ITEM_st;

c_typedef struct ASN1_ITEM_st ASN1_ITEM;

c_fwd struct buf_mem_st;

c_typedef struct buf_mem_st BUF_MEM;

c_fwd struct X509_algor_st;

c_typedef struct X509_algor_st X509_ALGOR;

c_fwd struct X509_name_st;

c_typedef struct X509_name_st X509_NAME;

c_fwd struct ocsp_response_st;

c_typedef struct ocsp_response_st OCSP_RESPONSE;

c_fwd struct ocsp_responder_id_st;

c_typedef struct ocsp_responder_id_st OCSP_RESPID;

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

c_proto extern const ASN1_ITEM * ASN1_OBJECT_it(void);

c_proto extern const ASN1_ITEM * ASN1_BIT_STRING_it(void);

c_proto extern const ASN1_ITEM * ASN1_INTEGER_it(void);

c_proto extern const ASN1_ITEM * ASN1_ENUMERATED_it(void);

c_proto extern const ASN1_ITEM * ASN1_OCTET_STRING_it(void);

c_proto extern const ASN1_ITEM * ASN1_NULL_it(void);

c_proto extern const ASN1_ITEM * ASN1_IA5STRING_it(void);

c_proto extern const ASN1_ITEM * ASN1_GENERALIZEDTIME_it(void);

c_proto ASN1_VALUE * ASN1_item_new(const ASN1_ITEM * it);

c_proto void ASN1_item_free(ASN1_VALUE * val, const ASN1_ITEM * it);

c_proto ASN1_VALUE * ASN1_item_d2i(ASN1_VALUE * * val, const unsigned char * * in, long len, const ASN1_ITEM * it);

c_proto int ASN1_item_i2d(const ASN1_VALUE * val, unsigned char * * out, const ASN1_ITEM * it);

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

c_fwd struct stack_st_X509;

c_struct X509_algor_st {
  ASN1_OBJECT * algorithm;
  ASN1_TYPE * parameter;
};

c_fwd struct stack_st_X509_NAME_ENTRY;

c_fwd struct stack_st_X509_EXTENSION;

c_proto extern const ASN1_ITEM * X509_ALGOR_it(void);

c_proto extern const ASN1_ITEM * X509_EXTENSION_it(void);

c_proto extern const ASN1_ITEM * X509_NAME_it(void);

c_proto extern const ASN1_ITEM * X509_it(void);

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

c_fwd struct stack_st_ACCESS_DESCRIPTION;

c_proto extern const ASN1_ITEM * GENERAL_NAME_it(void);

c_proto extern const ASN1_ITEM * ACCESS_DESCRIPTION_it(void);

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

c_fwd struct ocsp_resp_bytes_st;

c_typedef struct ocsp_resp_bytes_st OCSP_RESPBYTES;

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

c_proto extern const ASN1_ITEM * OCSP_SINGLERESP_it(void);

c_proto extern const ASN1_ITEM * OCSP_CERTSTATUS_it(void);

c_proto extern const ASN1_ITEM * OCSP_REVOKEDINFO_it(void);

c_proto extern const ASN1_ITEM * OCSP_BASICRESP_it(void);

c_proto extern const ASN1_ITEM * OCSP_RESPDATA_it(void);

c_proto extern const ASN1_ITEM * OCSP_RESPID_it(void);

c_proto extern const ASN1_ITEM * OCSP_RESPONSE_it(void);

c_proto extern const ASN1_ITEM * OCSP_RESPBYTES_it(void);

c_proto extern const ASN1_ITEM * OCSP_ONEREQ_it(void);

c_proto extern const ASN1_ITEM * OCSP_CERTID_it(void);

c_proto extern const ASN1_ITEM * OCSP_REQUEST_it(void);

c_proto extern const ASN1_ITEM * OCSP_SIGNATURE_it(void);

c_proto extern const ASN1_ITEM * OCSP_REQINFO_it(void);

c_proto extern const ASN1_ITEM * OCSP_CRLID_it(void);

c_proto extern const ASN1_ITEM * OCSP_SERVICELOC_it(void);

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

c_struct ocsp_crl_id_st {
  ASN1_IA5STRING * crlUrl;
  ASN1_INTEGER * crlNum;
  ASN1_GENERALIZEDTIME * crlTime;
};

c_struct ocsp_service_locator_st {
  X509_NAME * issuer;
  struct stack_st_ACCESS_DESCRIPTION * locator;
};

c_global static const ASN1_TEMPLATE OCSP_SIGNATURE_seq_tt[3] = { { ((1 << 12)), (0), __builtin_offsetof(OCSP_SIGNATURE, signatureAlgorithm), "signatureAlgorithm", (X509_ALGOR_it) }, { (0), (0), __builtin_offsetof(OCSP_SIGNATURE, signature), "signature", (ASN1_BIT_STRING_it) }, { (((2 << 3) | (2 << 6)) | ((2 << 1) | (1))), (0), __builtin_offsetof(OCSP_SIGNATURE, certs), "certs", (X509_it) } };

c_fn const ASN1_ITEM * OCSP_SIGNATURE_it(void) {
  static const ASN1_ITEM local_it = { 1, 16, OCSP_SIGNATURE_seq_tt, (sizeof((OCSP_SIGNATURE_seq_tt))) / (sizeof(ASN1_TEMPLATE)), ((void *)0), (sizeof(OCSP_SIGNATURE)), "OCSP_SIGNATURE" };
  return &local_it;
}

c_fn OCSP_SIGNATURE * d2i_OCSP_SIGNATURE(OCSP_SIGNATURE * * a, const unsigned char * * in, long len) {
  return (OCSP_SIGNATURE *)ASN1_item_d2i((ASN1_VALUE * *)a, in, len, (OCSP_SIGNATURE_it()));
}

c_fn int i2d_OCSP_SIGNATURE(const OCSP_SIGNATURE * a, unsigned char * * out) {
  return ASN1_item_i2d((const ASN1_VALUE *)a, out, (OCSP_SIGNATURE_it()));
}

c_fn OCSP_SIGNATURE * OCSP_SIGNATURE_new(void) {
  return (OCSP_SIGNATURE *)ASN1_item_new((OCSP_SIGNATURE_it()));
}

c_fn void OCSP_SIGNATURE_free(OCSP_SIGNATURE * a) {
  ASN1_item_free((ASN1_VALUE *)a, (OCSP_SIGNATURE_it()));
}

c_global static const ASN1_TEMPLATE OCSP_CERTID_seq_tt[4] = { { ((1 << 12)), (0), __builtin_offsetof(OCSP_CERTID, hashAlgorithm), "hashAlgorithm", (X509_ALGOR_it) }, { ((1 << 12)), (0), __builtin_offsetof(OCSP_CERTID, issuerNameHash), "issuerNameHash", (ASN1_OCTET_STRING_it) }, { ((1 << 12)), (0), __builtin_offsetof(OCSP_CERTID, issuerKeyHash), "issuerKeyHash", (ASN1_OCTET_STRING_it) }, { ((1 << 12)), (0), __builtin_offsetof(OCSP_CERTID, serialNumber), "serialNumber", (ASN1_INTEGER_it) } };

c_fn const ASN1_ITEM * OCSP_CERTID_it(void) {
  static const ASN1_ITEM local_it = { 1, 16, OCSP_CERTID_seq_tt, (sizeof((OCSP_CERTID_seq_tt))) / (sizeof(ASN1_TEMPLATE)), ((void *)0), (sizeof(OCSP_CERTID)), "OCSP_CERTID" };
  return &local_it;
}

c_fn OCSP_CERTID * d2i_OCSP_CERTID(OCSP_CERTID * * a, const unsigned char * * in, long len) {
  return (OCSP_CERTID *)ASN1_item_d2i((ASN1_VALUE * *)a, in, len, (OCSP_CERTID_it()));
}

c_fn int i2d_OCSP_CERTID(const OCSP_CERTID * a, unsigned char * * out) {
  return ASN1_item_i2d((const ASN1_VALUE *)a, out, (OCSP_CERTID_it()));
}

c_fn OCSP_CERTID * OCSP_CERTID_new(void) {
  return (OCSP_CERTID *)ASN1_item_new((OCSP_CERTID_it()));
}

c_fn void OCSP_CERTID_free(OCSP_CERTID * a) {
  ASN1_item_free((ASN1_VALUE *)a, (OCSP_CERTID_it()));
}

c_global static const ASN1_TEMPLATE OCSP_ONEREQ_seq_tt[2] = { { (0), (0), __builtin_offsetof(OCSP_ONEREQ, reqCert), "reqCert", (OCSP_CERTID_it) }, { (((2 << 3) | (2 << 6)) | ((2 << 1) | (1))), (0), __builtin_offsetof(OCSP_ONEREQ, singleRequestExtensions), "singleRequestExtensions", (X509_EXTENSION_it) } };

c_fn const ASN1_ITEM * OCSP_ONEREQ_it(void) {
  static const ASN1_ITEM local_it = { 1, 16, OCSP_ONEREQ_seq_tt, (sizeof((OCSP_ONEREQ_seq_tt))) / (sizeof(ASN1_TEMPLATE)), ((void *)0), (sizeof(OCSP_ONEREQ)), "OCSP_ONEREQ" };
  return &local_it;
}

c_fn OCSP_ONEREQ * d2i_OCSP_ONEREQ(OCSP_ONEREQ * * a, const unsigned char * * in, long len) {
  return (OCSP_ONEREQ *)ASN1_item_d2i((ASN1_VALUE * *)a, in, len, (OCSP_ONEREQ_it()));
}

c_fn int i2d_OCSP_ONEREQ(const OCSP_ONEREQ * a, unsigned char * * out) {
  return ASN1_item_i2d((const ASN1_VALUE *)a, out, (OCSP_ONEREQ_it()));
}

c_fn OCSP_ONEREQ * OCSP_ONEREQ_new(void) {
  return (OCSP_ONEREQ *)ASN1_item_new((OCSP_ONEREQ_it()));
}

c_fn void OCSP_ONEREQ_free(OCSP_ONEREQ * a) {
  ASN1_item_free((ASN1_VALUE *)a, (OCSP_ONEREQ_it()));
}

c_global static const ASN1_TEMPLATE OCSP_REQINFO_seq_tt[4] = { { (((2 << 3) | (2 << 6)) | ((1))), (0), __builtin_offsetof(OCSP_REQINFO, version), "version", (ASN1_INTEGER_it) }, { (((2 << 3) | (2 << 6)) | ((1))), (1), __builtin_offsetof(OCSP_REQINFO, requestorName), "requestorName", (GENERAL_NAME_it) }, { ((2 << 1)), (0), __builtin_offsetof(OCSP_REQINFO, requestList), "requestList", (OCSP_ONEREQ_it) }, { (((2 << 3) | (2 << 6)) | ((2 << 1) | (1))), (2), __builtin_offsetof(OCSP_REQINFO, requestExtensions), "requestExtensions", (X509_EXTENSION_it) } };

c_fn const ASN1_ITEM * OCSP_REQINFO_it(void) {
  static const ASN1_ITEM local_it = { 1, 16, OCSP_REQINFO_seq_tt, (sizeof((OCSP_REQINFO_seq_tt))) / (sizeof(ASN1_TEMPLATE)), ((void *)0), (sizeof(OCSP_REQINFO)), "OCSP_REQINFO" };
  return &local_it;
}

c_fn OCSP_REQINFO * d2i_OCSP_REQINFO(OCSP_REQINFO * * a, const unsigned char * * in, long len) {
  return (OCSP_REQINFO *)ASN1_item_d2i((ASN1_VALUE * *)a, in, len, (OCSP_REQINFO_it()));
}

c_fn int i2d_OCSP_REQINFO(const OCSP_REQINFO * a, unsigned char * * out) {
  return ASN1_item_i2d((const ASN1_VALUE *)a, out, (OCSP_REQINFO_it()));
}

c_fn OCSP_REQINFO * OCSP_REQINFO_new(void) {
  return (OCSP_REQINFO *)ASN1_item_new((OCSP_REQINFO_it()));
}

c_fn void OCSP_REQINFO_free(OCSP_REQINFO * a) {
  ASN1_item_free((ASN1_VALUE *)a, (OCSP_REQINFO_it()));
}

c_global static const ASN1_TEMPLATE OCSP_REQUEST_seq_tt[2] = { { ((1 << 12)), (0), __builtin_offsetof(OCSP_REQUEST, tbsRequest), "tbsRequest", (OCSP_REQINFO_it) }, { (((2 << 3) | (2 << 6)) | ((1))), (0), __builtin_offsetof(OCSP_REQUEST, optionalSignature), "optionalSignature", (OCSP_SIGNATURE_it) } };

c_fn const ASN1_ITEM * OCSP_REQUEST_it(void) {
  static const ASN1_ITEM local_it = { 1, 16, OCSP_REQUEST_seq_tt, (sizeof((OCSP_REQUEST_seq_tt))) / (sizeof(ASN1_TEMPLATE)), ((void *)0), (sizeof(OCSP_REQUEST)), "OCSP_REQUEST" };
  return &local_it;
}

c_fn OCSP_REQUEST * d2i_OCSP_REQUEST(OCSP_REQUEST * * a, const unsigned char * * in, long len) {
  return (OCSP_REQUEST *)ASN1_item_d2i((ASN1_VALUE * *)a, in, len, (OCSP_REQUEST_it()));
}

c_fn int i2d_OCSP_REQUEST(const OCSP_REQUEST * a, unsigned char * * out) {
  return ASN1_item_i2d((const ASN1_VALUE *)a, out, (OCSP_REQUEST_it()));
}

c_fn OCSP_REQUEST * OCSP_REQUEST_new(void) {
  return (OCSP_REQUEST *)ASN1_item_new((OCSP_REQUEST_it()));
}

c_fn void OCSP_REQUEST_free(OCSP_REQUEST * a) {
  ASN1_item_free((ASN1_VALUE *)a, (OCSP_REQUEST_it()));
}

c_global static const ASN1_TEMPLATE OCSP_RESPBYTES_seq_tt[2] = { { (0), (0), __builtin_offsetof(OCSP_RESPBYTES, responseType), "responseType", (ASN1_OBJECT_it) }, { (0), (0), __builtin_offsetof(OCSP_RESPBYTES, response), "response", (ASN1_OCTET_STRING_it) } };

c_fn const ASN1_ITEM * OCSP_RESPBYTES_it(void) {
  static const ASN1_ITEM local_it = { 1, 16, OCSP_RESPBYTES_seq_tt, (sizeof((OCSP_RESPBYTES_seq_tt))) / (sizeof(ASN1_TEMPLATE)), ((void *)0), (sizeof(OCSP_RESPBYTES)), "OCSP_RESPBYTES" };
  return &local_it;
}

c_fn OCSP_RESPBYTES * d2i_OCSP_RESPBYTES(OCSP_RESPBYTES * * a, const unsigned char * * in, long len) {
  return (OCSP_RESPBYTES *)ASN1_item_d2i((ASN1_VALUE * *)a, in, len, (OCSP_RESPBYTES_it()));
}

c_fn int i2d_OCSP_RESPBYTES(const OCSP_RESPBYTES * a, unsigned char * * out) {
  return ASN1_item_i2d((const ASN1_VALUE *)a, out, (OCSP_RESPBYTES_it()));
}

c_fn OCSP_RESPBYTES * OCSP_RESPBYTES_new(void) {
  return (OCSP_RESPBYTES *)ASN1_item_new((OCSP_RESPBYTES_it()));
}

c_fn void OCSP_RESPBYTES_free(OCSP_RESPBYTES * a) {
  ASN1_item_free((ASN1_VALUE *)a, (OCSP_RESPBYTES_it()));
}

c_global static const ASN1_TEMPLATE OCSP_RESPONSE_seq_tt[2] = { { (0), (0), __builtin_offsetof(OCSP_RESPONSE, responseStatus), "responseStatus", (ASN1_ENUMERATED_it) }, { (((2 << 3) | (2 << 6)) | ((1))), (0), __builtin_offsetof(OCSP_RESPONSE, responseBytes), "responseBytes", (OCSP_RESPBYTES_it) } };

c_fn const ASN1_ITEM * OCSP_RESPONSE_it(void) {
  static const ASN1_ITEM local_it = { 1, 16, OCSP_RESPONSE_seq_tt, (sizeof((OCSP_RESPONSE_seq_tt))) / (sizeof(ASN1_TEMPLATE)), ((void *)0), (sizeof(OCSP_RESPONSE)), "OCSP_RESPONSE" };
  return &local_it;
}

c_fn OCSP_RESPONSE * d2i_OCSP_RESPONSE(OCSP_RESPONSE * * a, const unsigned char * * in, long len) {
  return (OCSP_RESPONSE *)ASN1_item_d2i((ASN1_VALUE * *)a, in, len, (OCSP_RESPONSE_it()));
}

c_fn int i2d_OCSP_RESPONSE(const OCSP_RESPONSE * a, unsigned char * * out) {
  return ASN1_item_i2d((const ASN1_VALUE *)a, out, (OCSP_RESPONSE_it()));
}

c_fn OCSP_RESPONSE * OCSP_RESPONSE_new(void) {
  return (OCSP_RESPONSE *)ASN1_item_new((OCSP_RESPONSE_it()));
}

c_fn void OCSP_RESPONSE_free(OCSP_RESPONSE * a) {
  ASN1_item_free((ASN1_VALUE *)a, (OCSP_RESPONSE_it()));
}

c_global static const ASN1_TEMPLATE OCSP_RESPID_ch_tt[2] = { { (((2 << 3) | (2 << 6)) | (0)), (1), __builtin_offsetof(OCSP_RESPID, value.byName), "value.byName", (X509_NAME_it) }, { (((2 << 3) | (2 << 6)) | (0)), (2), __builtin_offsetof(OCSP_RESPID, value.byKey), "value.byKey", (ASN1_OCTET_STRING_it) } };

c_fn const ASN1_ITEM * OCSP_RESPID_it(void) {
  static const ASN1_ITEM local_it = { 2, __builtin_offsetof(OCSP_RESPID, type), OCSP_RESPID_ch_tt, (sizeof((OCSP_RESPID_ch_tt))) / (sizeof(ASN1_TEMPLATE)), ((void *)0), (sizeof(OCSP_RESPID)), "OCSP_RESPID" };
  return &local_it;
}

c_fn OCSP_RESPID * d2i_OCSP_RESPID(OCSP_RESPID * * a, const unsigned char * * in, long len) {
  return (OCSP_RESPID *)ASN1_item_d2i((ASN1_VALUE * *)a, in, len, (OCSP_RESPID_it()));
}

c_fn int i2d_OCSP_RESPID(const OCSP_RESPID * a, unsigned char * * out) {
  return ASN1_item_i2d((const ASN1_VALUE *)a, out, (OCSP_RESPID_it()));
}

c_fn OCSP_RESPID * OCSP_RESPID_new(void) {
  return (OCSP_RESPID *)ASN1_item_new((OCSP_RESPID_it()));
}

c_fn void OCSP_RESPID_free(OCSP_RESPID * a) {
  ASN1_item_free((ASN1_VALUE *)a, (OCSP_RESPID_it()));
}

c_global static const ASN1_TEMPLATE OCSP_REVOKEDINFO_seq_tt[2] = { { (0), (0), __builtin_offsetof(OCSP_REVOKEDINFO, revocationTime), "revocationTime", (ASN1_GENERALIZEDTIME_it) }, { (((2 << 3) | (2 << 6)) | ((1))), (0), __builtin_offsetof(OCSP_REVOKEDINFO, revocationReason), "revocationReason", (ASN1_ENUMERATED_it) } };

c_fn const ASN1_ITEM * OCSP_REVOKEDINFO_it(void) {
  static const ASN1_ITEM local_it = { 1, 16, OCSP_REVOKEDINFO_seq_tt, (sizeof((OCSP_REVOKEDINFO_seq_tt))) / (sizeof(ASN1_TEMPLATE)), ((void *)0), (sizeof(OCSP_REVOKEDINFO)), "OCSP_REVOKEDINFO" };
  return &local_it;
}

c_fn OCSP_REVOKEDINFO * d2i_OCSP_REVOKEDINFO(OCSP_REVOKEDINFO * * a, const unsigned char * * in, long len) {
  return (OCSP_REVOKEDINFO *)ASN1_item_d2i((ASN1_VALUE * *)a, in, len, (OCSP_REVOKEDINFO_it()));
}

c_fn int i2d_OCSP_REVOKEDINFO(const OCSP_REVOKEDINFO * a, unsigned char * * out) {
  return ASN1_item_i2d((const ASN1_VALUE *)a, out, (OCSP_REVOKEDINFO_it()));
}

c_fn OCSP_REVOKEDINFO * OCSP_REVOKEDINFO_new(void) {
  return (OCSP_REVOKEDINFO *)ASN1_item_new((OCSP_REVOKEDINFO_it()));
}

c_fn void OCSP_REVOKEDINFO_free(OCSP_REVOKEDINFO * a) {
  ASN1_item_free((ASN1_VALUE *)a, (OCSP_REVOKEDINFO_it()));
}

c_global static const ASN1_TEMPLATE OCSP_CERTSTATUS_ch_tt[3] = { { (((1 << 3) | (2 << 6)) | (0)), (0), __builtin_offsetof(OCSP_CERTSTATUS, value.good), "value.good", (ASN1_NULL_it) }, { (((1 << 3) | (2 << 6)) | (0)), (1), __builtin_offsetof(OCSP_CERTSTATUS, value.revoked), "value.revoked", (OCSP_REVOKEDINFO_it) }, { (((1 << 3) | (2 << 6)) | (0)), (2), __builtin_offsetof(OCSP_CERTSTATUS, value.unknown), "value.unknown", (ASN1_NULL_it) } };

c_fn const ASN1_ITEM * OCSP_CERTSTATUS_it(void) {
  static const ASN1_ITEM local_it = { 2, __builtin_offsetof(OCSP_CERTSTATUS, type), OCSP_CERTSTATUS_ch_tt, (sizeof((OCSP_CERTSTATUS_ch_tt))) / (sizeof(ASN1_TEMPLATE)), ((void *)0), (sizeof(OCSP_CERTSTATUS)), "OCSP_CERTSTATUS" };
  return &local_it;
}

c_fn OCSP_CERTSTATUS * d2i_OCSP_CERTSTATUS(OCSP_CERTSTATUS * * a, const unsigned char * * in, long len) {
  return (OCSP_CERTSTATUS *)ASN1_item_d2i((ASN1_VALUE * *)a, in, len, (OCSP_CERTSTATUS_it()));
}

c_fn int i2d_OCSP_CERTSTATUS(const OCSP_CERTSTATUS * a, unsigned char * * out) {
  return ASN1_item_i2d((const ASN1_VALUE *)a, out, (OCSP_CERTSTATUS_it()));
}

c_fn OCSP_CERTSTATUS * OCSP_CERTSTATUS_new(void) {
  return (OCSP_CERTSTATUS *)ASN1_item_new((OCSP_CERTSTATUS_it()));
}

c_fn void OCSP_CERTSTATUS_free(OCSP_CERTSTATUS * a) {
  ASN1_item_free((ASN1_VALUE *)a, (OCSP_CERTSTATUS_it()));
}

c_global static const ASN1_TEMPLATE OCSP_SINGLERESP_seq_tt[5] = { { (0), (0), __builtin_offsetof(OCSP_SINGLERESP, certId), "certId", (OCSP_CERTID_it) }, { (0), (0), __builtin_offsetof(OCSP_SINGLERESP, certStatus), "certStatus", (OCSP_CERTSTATUS_it) }, { (0), (0), __builtin_offsetof(OCSP_SINGLERESP, thisUpdate), "thisUpdate", (ASN1_GENERALIZEDTIME_it) }, { (((2 << 3) | (2 << 6)) | ((1))), (0), __builtin_offsetof(OCSP_SINGLERESP, nextUpdate), "nextUpdate", (ASN1_GENERALIZEDTIME_it) }, { (((2 << 3) | (2 << 6)) | ((2 << 1) | (1))), (1), __builtin_offsetof(OCSP_SINGLERESP, singleExtensions), "singleExtensions", (X509_EXTENSION_it) } };

c_fn const ASN1_ITEM * OCSP_SINGLERESP_it(void) {
  static const ASN1_ITEM local_it = { 1, 16, OCSP_SINGLERESP_seq_tt, (sizeof((OCSP_SINGLERESP_seq_tt))) / (sizeof(ASN1_TEMPLATE)), ((void *)0), (sizeof(OCSP_SINGLERESP)), "OCSP_SINGLERESP" };
  return &local_it;
}

c_fn OCSP_SINGLERESP * d2i_OCSP_SINGLERESP(OCSP_SINGLERESP * * a, const unsigned char * * in, long len) {
  return (OCSP_SINGLERESP *)ASN1_item_d2i((ASN1_VALUE * *)a, in, len, (OCSP_SINGLERESP_it()));
}

c_fn int i2d_OCSP_SINGLERESP(const OCSP_SINGLERESP * a, unsigned char * * out) {
  return ASN1_item_i2d((const ASN1_VALUE *)a, out, (OCSP_SINGLERESP_it()));
}

c_fn OCSP_SINGLERESP * OCSP_SINGLERESP_new(void) {
  return (OCSP_SINGLERESP *)ASN1_item_new((OCSP_SINGLERESP_it()));
}

c_fn void OCSP_SINGLERESP_free(OCSP_SINGLERESP * a) {
  ASN1_item_free((ASN1_VALUE *)a, (OCSP_SINGLERESP_it()));
}

c_global static const ASN1_TEMPLATE OCSP_RESPDATA_seq_tt[5] = { { (((2 << 3) | (2 << 6)) | ((1))), (0), __builtin_offsetof(OCSP_RESPDATA, version), "version", (ASN1_INTEGER_it) }, { ((1 << 12)), (0), __builtin_offsetof(OCSP_RESPDATA, responderId), "responderId", (OCSP_RESPID_it) }, { (0), (0), __builtin_offsetof(OCSP_RESPDATA, producedAt), "producedAt", (ASN1_GENERALIZEDTIME_it) }, { ((2 << 1)), (0), __builtin_offsetof(OCSP_RESPDATA, responses), "responses", (OCSP_SINGLERESP_it) }, { (((2 << 3) | (2 << 6)) | ((2 << 1) | (1))), (1), __builtin_offsetof(OCSP_RESPDATA, responseExtensions), "responseExtensions", (X509_EXTENSION_it) } };

c_fn const ASN1_ITEM * OCSP_RESPDATA_it(void) {
  static const ASN1_ITEM local_it = { 1, 16, OCSP_RESPDATA_seq_tt, (sizeof((OCSP_RESPDATA_seq_tt))) / (sizeof(ASN1_TEMPLATE)), ((void *)0), (sizeof(OCSP_RESPDATA)), "OCSP_RESPDATA" };
  return &local_it;
}

c_fn OCSP_RESPDATA * d2i_OCSP_RESPDATA(OCSP_RESPDATA * * a, const unsigned char * * in, long len) {
  return (OCSP_RESPDATA *)ASN1_item_d2i((ASN1_VALUE * *)a, in, len, (OCSP_RESPDATA_it()));
}

c_fn int i2d_OCSP_RESPDATA(const OCSP_RESPDATA * a, unsigned char * * out) {
  return ASN1_item_i2d((const ASN1_VALUE *)a, out, (OCSP_RESPDATA_it()));
}

c_fn OCSP_RESPDATA * OCSP_RESPDATA_new(void) {
  return (OCSP_RESPDATA *)ASN1_item_new((OCSP_RESPDATA_it()));
}

c_fn void OCSP_RESPDATA_free(OCSP_RESPDATA * a) {
  ASN1_item_free((ASN1_VALUE *)a, (OCSP_RESPDATA_it()));
}

c_global static const ASN1_TEMPLATE OCSP_BASICRESP_seq_tt[4] = { { ((1 << 12)), (0), __builtin_offsetof(OCSP_BASICRESP, tbsResponseData), "tbsResponseData", (OCSP_RESPDATA_it) }, { ((1 << 12)), (0), __builtin_offsetof(OCSP_BASICRESP, signatureAlgorithm), "signatureAlgorithm", (X509_ALGOR_it) }, { (0), (0), __builtin_offsetof(OCSP_BASICRESP, signature), "signature", (ASN1_BIT_STRING_it) }, { (((2 << 3) | (2 << 6)) | ((2 << 1) | (1))), (0), __builtin_offsetof(OCSP_BASICRESP, certs), "certs", (X509_it) } };

c_fn const ASN1_ITEM * OCSP_BASICRESP_it(void) {
  static const ASN1_ITEM local_it = { 1, 16, OCSP_BASICRESP_seq_tt, (sizeof((OCSP_BASICRESP_seq_tt))) / (sizeof(ASN1_TEMPLATE)), ((void *)0), (sizeof(OCSP_BASICRESP)), "OCSP_BASICRESP" };
  return &local_it;
}

c_fn OCSP_BASICRESP * d2i_OCSP_BASICRESP(OCSP_BASICRESP * * a, const unsigned char * * in, long len) {
  return (OCSP_BASICRESP *)ASN1_item_d2i((ASN1_VALUE * *)a, in, len, (OCSP_BASICRESP_it()));
}

c_fn int i2d_OCSP_BASICRESP(const OCSP_BASICRESP * a, unsigned char * * out) {
  return ASN1_item_i2d((const ASN1_VALUE *)a, out, (OCSP_BASICRESP_it()));
}

c_fn OCSP_BASICRESP * OCSP_BASICRESP_new(void) {
  return (OCSP_BASICRESP *)ASN1_item_new((OCSP_BASICRESP_it()));
}

c_fn void OCSP_BASICRESP_free(OCSP_BASICRESP * a) {
  ASN1_item_free((ASN1_VALUE *)a, (OCSP_BASICRESP_it()));
}

c_global static const ASN1_TEMPLATE OCSP_CRLID_seq_tt[3] = { { (((2 << 3) | (2 << 6)) | ((1))), (0), __builtin_offsetof(OCSP_CRLID, crlUrl), "crlUrl", (ASN1_IA5STRING_it) }, { (((2 << 3) | (2 << 6)) | ((1))), (1), __builtin_offsetof(OCSP_CRLID, crlNum), "crlNum", (ASN1_INTEGER_it) }, { (((2 << 3) | (2 << 6)) | ((1))), (2), __builtin_offsetof(OCSP_CRLID, crlTime), "crlTime", (ASN1_GENERALIZEDTIME_it) } };

c_fn const ASN1_ITEM * OCSP_CRLID_it(void) {
  static const ASN1_ITEM local_it = { 1, 16, OCSP_CRLID_seq_tt, (sizeof((OCSP_CRLID_seq_tt))) / (sizeof(ASN1_TEMPLATE)), ((void *)0), (sizeof(OCSP_CRLID)), "OCSP_CRLID" };
  return &local_it;
}

c_fn OCSP_CRLID * d2i_OCSP_CRLID(OCSP_CRLID * * a, const unsigned char * * in, long len) {
  return (OCSP_CRLID *)ASN1_item_d2i((ASN1_VALUE * *)a, in, len, (OCSP_CRLID_it()));
}

c_fn int i2d_OCSP_CRLID(const OCSP_CRLID * a, unsigned char * * out) {
  return ASN1_item_i2d((const ASN1_VALUE *)a, out, (OCSP_CRLID_it()));
}

c_fn OCSP_CRLID * OCSP_CRLID_new(void) {
  return (OCSP_CRLID *)ASN1_item_new((OCSP_CRLID_it()));
}

c_fn void OCSP_CRLID_free(OCSP_CRLID * a) {
  ASN1_item_free((ASN1_VALUE *)a, (OCSP_CRLID_it()));
}

c_global static const ASN1_TEMPLATE OCSP_SERVICELOC_seq_tt[2] = { { (0), (0), __builtin_offsetof(OCSP_SERVICELOC, issuer), "issuer", (X509_NAME_it) }, { ((2 << 1) | (1)), (0), __builtin_offsetof(OCSP_SERVICELOC, locator), "locator", (ACCESS_DESCRIPTION_it) } };

c_fn const ASN1_ITEM * OCSP_SERVICELOC_it(void) {
  static const ASN1_ITEM local_it = { 1, 16, OCSP_SERVICELOC_seq_tt, (sizeof((OCSP_SERVICELOC_seq_tt))) / (sizeof(ASN1_TEMPLATE)), ((void *)0), (sizeof(OCSP_SERVICELOC)), "OCSP_SERVICELOC" };
  return &local_it;
}

c_fn OCSP_SERVICELOC * d2i_OCSP_SERVICELOC(OCSP_SERVICELOC * * a, const unsigned char * * in, long len) {
  return (OCSP_SERVICELOC *)ASN1_item_d2i((ASN1_VALUE * *)a, in, len, (OCSP_SERVICELOC_it()));
}

c_fn int i2d_OCSP_SERVICELOC(const OCSP_SERVICELOC * a, unsigned char * * out) {
  return ASN1_item_i2d((const ASN1_VALUE *)a, out, (OCSP_SERVICELOC_it()));
}

c_fn OCSP_SERVICELOC * OCSP_SERVICELOC_new(void) {
  return (OCSP_SERVICELOC *)ASN1_item_new((OCSP_SERVICELOC_it()));
}

c_fn void OCSP_SERVICELOC_free(OCSP_SERVICELOC * a) {
  ASN1_item_free((ASN1_VALUE *)a, (OCSP_SERVICELOC_it()));
}

c_tu_end sourceTU

end OpenSSL.CryptoOcsp.OcspAsn
