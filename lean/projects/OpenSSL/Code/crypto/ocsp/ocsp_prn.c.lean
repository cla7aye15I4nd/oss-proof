import C99.DSL

set_option maxRecDepth 2000000
set_option maxHeartbeats 0

namespace OpenSSL.CryptoOcsp.OcspPrn

open C99

c_tu_begin sourceTU "crypto/ocsp/ocsp_prn.c"


c_typedef unsigned int __uint32_t;

c_typedef unsigned long __uint64_t;

c_typedef __uint32_t uint32_t;

c_typedef __uint64_t uint64_t;

c_typedef unsigned long size_t;

c_fwd struct stack_st;

c_typedef struct stack_st OPENSSL_STACK;

c_proto int OPENSSL_sk_num(const OPENSSL_STACK * arg0);

c_proto void * OPENSSL_sk_value(const OPENSSL_STACK * arg0, int arg1);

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

c_proto int BIO_write(BIO * b, const void * data, int dlen);

c_proto int BIO_puts(BIO * bp, const char * buf);

c_proto int BIO_printf(BIO * bio, const char * format, ...);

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

c_proto int i2a_ASN1_INTEGER(BIO * bp, const ASN1_INTEGER * a);

c_proto int i2a_ASN1_OBJECT(BIO * bp, const ASN1_OBJECT * a);

c_proto int i2a_ASN1_STRING(BIO * bp, const ASN1_STRING * a, int type);

c_proto long ASN1_INTEGER_get(const ASN1_INTEGER * a);

c_proto long ASN1_ENUMERATED_get(const ASN1_ENUMERATED * a);

c_proto int ASN1_GENERALIZEDTIME_print(BIO * fp, const ASN1_GENERALIZEDTIME * a);

c_struct buf_mem_st {
  size_t length;
  char * data;
  size_t max;
  unsigned long flags;
};

c_proto int OBJ_obj2nid(const ASN1_OBJECT * o);

c_fwd struct stack_st_X509;

c_pp "__attribute__((unused))"
c_fn static inline const OPENSSL_STACK * ossl_check_const_X509_sk_type(const struct stack_st_X509 * sk) {
  return (const OPENSSL_STACK *)sk;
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

c_fwd struct x509_cert_aux_st;

c_typedef struct x509_cert_aux_st X509_CERT_AUX;

c_fwd struct x509_cinf_st;

c_typedef struct x509_cinf_st X509_CINF;

c_proto int X509_signature_print(BIO * bp, const X509_ALGOR * alg, const ASN1_STRING * sig);

c_proto int X509_NAME_print_ex(BIO * out, const X509_NAME * nm, int indent, unsigned long flags);

c_proto int X509_print(BIO * bp, const X509 * x);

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

c_proto int GENERAL_NAME_print(BIO * out, GENERAL_NAME * gen);

c_proto int X509V3_extensions_print(BIO * out, const char * title, const struct stack_st_X509_EXTENSION * exts, unsigned long flag, int indent);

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

c_pp "__attribute__((unused))"
c_fn static inline const OPENSSL_STACK * ossl_check_const_OCSP_SINGLERESP_sk_type(const struct stack_st_OCSP_SINGLERESP * sk) {
  return (const OPENSSL_STACK *)sk;
}

c_fwd struct ocsp_response_data_st;

c_typedef struct ocsp_response_data_st OCSP_RESPDATA;

c_fwd struct ocsp_basic_response_st;

c_typedef struct ocsp_basic_response_st OCSP_BASICRESP;

c_proto OCSP_BASICRESP * OCSP_response_get1_basic(OCSP_RESPONSE * resp);

c_proto extern void OCSP_BASICRESP_free(OCSP_BASICRESP * a);

c_proto const char * OCSP_response_status_str(long s);

c_proto const char * OCSP_cert_status_str(long s);

c_proto const char * OCSP_crl_reason_str(long s);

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

c_proto extern int PEM_write_bio_X509(BIO * out, const X509 * x);

c_fn static int ocsp_certid_print(BIO * bp, OCSP_CERTID * a, int indent) {
  BIO_printf(bp, "%*sCertificate ID:\x0a", indent, "");
  indent += 2;
  BIO_printf(bp, "%*sHash Algorithm: ", indent, "");
  i2a_ASN1_OBJECT(bp, a->hashAlgorithm.algorithm);
  BIO_printf(bp, "\x0a%*sIssuer Name Hash: ", indent, "");
  i2a_ASN1_STRING(bp, &a->issuerNameHash, 0);
  BIO_printf(bp, "\x0a%*sIssuer Key Hash: ", indent, "");
  i2a_ASN1_STRING(bp, &a->issuerKeyHash, 0);
  BIO_printf(bp, "\x0a%*sSerial Number: ", indent, "");
  i2a_ASN1_INTEGER(bp, &a->serialNumber);
  BIO_printf(bp, "\x0a");
  return 1;
}

c_typedef struct {
  long t;
  const char * m;
} OCSP_TBLSTR;

c_fn static const char * do_table2string(long s, const OCSP_TBLSTR * ts, size_t len) {
  size_t i;
  for (i = 0; i < len; i++, ts++)
    if (ts->t == s)
      return ts->m;
  return "(UNKNOWN)";
}

c_fn const char * OCSP_response_status_str(long s) {
  static const OCSP_TBLSTR rstat_tbl[6] = { { 0, "successful" }, { 1, "malformedrequest" }, { 2, "internalerror" }, { 3, "trylater" }, { 5, "sigrequired" }, { 6, "unauthorized" } };
  return do_table2string(s, rstat_tbl, ((sizeof((rstat_tbl))) / (sizeof(((rstat_tbl)[0])))));
}

c_fn const char * OCSP_cert_status_str(long s) {
  static const OCSP_TBLSTR cstat_tbl[3] = { { 0, "good" }, { 1, "revoked" }, { 2, "unknown" } };
  return do_table2string(s, cstat_tbl, ((sizeof((cstat_tbl))) / (sizeof(((cstat_tbl)[0])))));
}

c_fn const char * OCSP_crl_reason_str(long s) {
  static const OCSP_TBLSTR reason_tbl[10] = {
    { 0, "unspecified" }, { 1, "keyCompromise" }, { 2, "cACompromise" }, { 3, "affiliationChanged" }, { 4, "superseded" }, { 5, "cessationOfOperation" }, { 6, "certificateHold" }, { 8, "removeFromCRL" },
    { 9, "privilegeWithdrawn" }, { 10, "aACompromise" }
  };
  return do_table2string(s, reason_tbl, ((sizeof((reason_tbl))) / (sizeof(((reason_tbl)[0])))));
}

c_fn int OCSP_REQUEST_print(BIO * bp, OCSP_REQUEST * o, unsigned long flags) {
  int i;
  long l;
  OCSP_CERTID * cid = ((void *)0);
  OCSP_ONEREQ * one = ((void *)0);
  OCSP_REQINFO * inf = &o->tbsRequest;
  OCSP_SIGNATURE * sig = o->optionalSignature;
  if (BIO_write(bp, "OCSP Request Data:\x0a", 19) <= 0)
    goto err;
  l = ASN1_INTEGER_get(inf->version);
  if (l >= 0 && l < 9223372036854775807L) {
    if (BIO_printf(bp, "    Version: %ld (0x%lx)", l + 1, l) <= 0)
      goto err;
  } else
    if (BIO_printf(bp, "    Version: <unsupported>") <= 0) {
      goto err;
    }
  if (inf->requestorName != ((void *)0)) {
    if (BIO_write(bp, "\x0a    Requestor Name: ", 21) <= 0)
      goto err;
    GENERAL_NAME_print(bp, inf->requestorName);
  }
  if (BIO_write(bp, "\x0a    Requestor List:\x0a", 21) <= 0)
    goto err;
  for (i = 0; i < OPENSSL_sk_num(ossl_check_const_OCSP_ONEREQ_sk_type(inf->requestList)); i++) {
    one = ((OCSP_ONEREQ *)OPENSSL_sk_value(ossl_check_const_OCSP_ONEREQ_sk_type(inf->requestList), (i)));
    cid = one->reqCert;
    ocsp_certid_print(bp, cid, 8);
    if (!X509V3_extensions_print(bp, "Request Single Extensions", one->singleRequestExtensions, flags, 8))
      goto err;
  }
  if (!X509V3_extensions_print(bp, "Request Extensions", inf->requestExtensions, flags, 4))
    goto err;
  if (sig) {
    X509_signature_print(bp, &sig->signatureAlgorithm, sig->signature);
    for (i = 0; i < OPENSSL_sk_num(ossl_check_const_X509_sk_type(sig->certs)); i++) {
      X509_print(bp, ((X509 *)OPENSSL_sk_value(ossl_check_const_X509_sk_type(sig->certs), (i))));
      PEM_write_bio_X509(bp, ((X509 *)OPENSSL_sk_value(ossl_check_const_X509_sk_type(sig->certs), (i))));
    }
  }
  return 1;
  err:
  return 0;
}

c_fn int OCSP_RESPONSE_print(BIO * bp, OCSP_RESPONSE * o, unsigned long flags) {
  int i;
  int ret = 0;
  long l;
  OCSP_CERTID * cid = ((void *)0);
  OCSP_BASICRESP * br = ((void *)0);
  OCSP_RESPID * rid = ((void *)0);
  OCSP_RESPDATA * rd = ((void *)0);
  OCSP_CERTSTATUS * cst = ((void *)0);
  OCSP_REVOKEDINFO * rev = ((void *)0);
  OCSP_SINGLERESP * single = ((void *)0);
  OCSP_RESPBYTES * rb = o->responseBytes;
  if (BIO_puts(bp, "OCSP Response Data:\x0a") <= 0)
    goto err;
  l = ASN1_ENUMERATED_get(o->responseStatus);
  if (BIO_printf(bp, "    OCSP Response Status: %s (0x%lx)\x0a", OCSP_response_status_str(l), l) <= 0)
    goto err;
  if (rb == ((void *)0))
    return 1;
  if (BIO_puts(bp, "    Response Type: ") <= 0)
    goto err;
  if (i2a_ASN1_OBJECT(bp, rb->responseType) <= 0)
    goto err;
  if (OBJ_obj2nid(rb->responseType) != 365) {
    BIO_puts(bp, " (unknown response type)\x0a");
    return 1;
  }
  if ((br = OCSP_response_get1_basic(o)) == ((void *)0))
    goto err;
  rd = &br->tbsResponseData;
  l = ASN1_INTEGER_get(rd->version);
  if (l >= 0 && l < 9223372036854775807L) {
    if (BIO_printf(bp, "\x0a    Version: %ld (0x%lx)\x0a", l + 1, l) <= 0)
      goto err;
  } else
    if (BIO_printf(bp, "\x0a    Version: <unsupported>\x0a") <= 0) {
      goto err;
    }
  if (BIO_puts(bp, "    Responder Id: ") <= 0)
    goto err;
  rid = &rd->responderId;
  switch (rid->type) {
  case 0:
    X509_NAME_print_ex(bp, rid->value.byName, 0, ((1 | 2 | 4 | 16 | 256 | 512) | 8 | (2 << 16) | (1 << 23) | 0));
  break;
  case 1:
    i2a_ASN1_STRING(bp, rid->value.byKey, 0);
  break;
  }
  if (BIO_printf(bp, "\x0a    Produced At: ") <= 0)
    goto err;
  if (!ASN1_GENERALIZEDTIME_print(bp, rd->producedAt))
    goto err;
  if (BIO_printf(bp, "\x0a    Responses:\x0a") <= 0)
    goto err;
  for (i = 0; i < OPENSSL_sk_num(ossl_check_const_OCSP_SINGLERESP_sk_type(rd->responses)); i++) {
    if (!((OCSP_SINGLERESP *)OPENSSL_sk_value(ossl_check_const_OCSP_SINGLERESP_sk_type(rd->responses), (i))))
      continue;
    single = ((OCSP_SINGLERESP *)OPENSSL_sk_value(ossl_check_const_OCSP_SINGLERESP_sk_type(rd->responses), (i)));
    cid = single->certId;
    if (ocsp_certid_print(bp, cid, 4) <= 0)
      goto err;
    cst = single->certStatus;
    if (BIO_printf(bp, "    Cert Status: %s", OCSP_cert_status_str(cst->type)) <= 0)
      goto err;
    if (cst->type == 1) {
      rev = cst->value.revoked;
      if (BIO_printf(bp, "\x0a    Revocation Time: ") <= 0)
        goto err;
      if (!ASN1_GENERALIZEDTIME_print(bp, rev->revocationTime))
        goto err;
      if (rev->revocationReason) {
        l = ASN1_ENUMERATED_get(rev->revocationReason);
        if (BIO_printf(bp, "\x0a    Revocation Reason: %s (0x%lx)", OCSP_crl_reason_str(l), l) <= 0)
          goto err;
      }
    }
    if (BIO_printf(bp, "\x0a    This Update: ") <= 0)
      goto err;
    if (!ASN1_GENERALIZEDTIME_print(bp, single->thisUpdate))
      goto err;
    if (single->nextUpdate) {
      if (BIO_printf(bp, "\x0a    Next Update: ") <= 0)
        goto err;
      if (!ASN1_GENERALIZEDTIME_print(bp, single->nextUpdate))
        goto err;
    }
    if (BIO_write(bp, "\x0a", 1) <= 0)
      goto err;
    if (!X509V3_extensions_print(bp, "Response Single Extensions", single->singleExtensions, flags, 8))
      goto err;
    if (BIO_write(bp, "\x0a", 1) <= 0)
      goto err;
  }
  if (!X509V3_extensions_print(bp, "Response Extensions", rd->responseExtensions, flags, 4))
    goto err;
  if (X509_signature_print(bp, &br->signatureAlgorithm, br->signature) <= 0)
    goto err;
  for (i = 0; i < OPENSSL_sk_num(ossl_check_const_X509_sk_type(br->certs)); i++) {
    X509_print(bp, ((X509 *)OPENSSL_sk_value(ossl_check_const_X509_sk_type(br->certs), (i))));
    PEM_write_bio_X509(bp, ((X509 *)OPENSSL_sk_value(ossl_check_const_X509_sk_type(br->certs), (i))));
  }
  ret = 1;
  err:
  OCSP_BASICRESP_free(br);
  return ret;
}

c_tu_end sourceTU

end OpenSSL.CryptoOcsp.OcspPrn
