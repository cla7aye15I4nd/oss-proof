import C99.DSL

set_option maxRecDepth 2000000
set_option maxHeartbeats 0

namespace OpenSSL.CryptoCt.CtPrn

open C99

c_tu_begin sourceTU "crypto/ct/ct_prn.c"


c_typedef unsigned long size_t;

c_typedef unsigned char __uint8_t;

c_typedef unsigned long __uint64_t;

c_typedef long __time_t;

c_pp "extern int snprintf(char *restrict, size_t, const char *restrict, ...) __attribute__((nothrow));"
c_proto extern int snprintf(char * __s, size_t __maxlen, const char * __format, ...);

c_typedef __time_t time_t;

c_typedef __uint8_t uint8_t;

c_typedef __uint64_t uint64_t;

c_fwd struct stack_st;

c_typedef struct stack_st OPENSSL_STACK;

c_proto int OPENSSL_sk_num(const OPENSSL_STACK * arg0);

c_proto void * OPENSSL_sk_value(const OPENSSL_STACK * arg0, int arg1);

c_fwd struct asn1_string_st;

c_typedef struct asn1_string_st ASN1_GENERALIZEDTIME;

c_typedef struct asn1_string_st ASN1_STRING;

c_fwd struct bio_st;

c_typedef struct bio_st BIO;

c_fwd struct sct_st;

c_typedef struct sct_st SCT;

c_fwd struct ctlog_st;

c_typedef struct ctlog_st CTLOG;

c_fwd struct ctlog_store_st;

c_typedef struct ctlog_store_st CTLOG_STORE;

c_proto int BIO_hex_string(BIO * out, int indent, int width, const void * data, int datalen);

c_proto int BIO_printf(BIO * bio, const char * format, ...);

c_proto const unsigned char * ASN1_STRING_get0_data(const ASN1_STRING * x);

c_proto ASN1_GENERALIZEDTIME * ASN1_GENERALIZEDTIME_adj(ASN1_GENERALIZEDTIME * s, time_t t, int offset_day, long offset_sec);

c_proto int ASN1_GENERALIZEDTIME_set_string(ASN1_GENERALIZEDTIME * s, const char * str);

c_proto extern ASN1_GENERALIZEDTIME * ASN1_GENERALIZEDTIME_new(void);

c_proto extern void ASN1_GENERALIZEDTIME_free(ASN1_GENERALIZEDTIME * a);

c_proto int ASN1_GENERALIZEDTIME_print(BIO * fp, const ASN1_GENERALIZEDTIME * a);

c_proto const char * OBJ_nid2ln(int n);

c_fwd struct stack_st_SCT;

c_pp "__attribute__((unused))"
c_fn static inline const OPENSSL_STACK * ossl_check_const_SCT_sk_type(const struct stack_st_SCT * sk) {
  return (const OPENSSL_STACK *)sk;
}

c_typedef enum { CT_LOG_ENTRY_TYPE_NOT_SET = -1, CT_LOG_ENTRY_TYPE_X509 = 0, CT_LOG_ENTRY_TYPE_PRECERT = 1 } ct_log_entry_type_t;

c_typedef enum { SCT_VERSION_NOT_SET = -1, SCT_VERSION_V1 = 0 } sct_version_t;

c_typedef enum { SCT_SOURCE_UNKNOWN, SCT_SOURCE_TLS_EXTENSION, SCT_SOURCE_X509V3_EXTENSION, SCT_SOURCE_OCSP_STAPLED_RESPONSE } sct_source_t;

c_typedef enum { SCT_VALIDATION_STATUS_NOT_SET, SCT_VALIDATION_STATUS_UNKNOWN_LOG, SCT_VALIDATION_STATUS_VALID, SCT_VALIDATION_STATUS_INVALID, SCT_VALIDATION_STATUS_UNVERIFIED, SCT_VALIDATION_STATUS_UNKNOWN_VERSION } sct_validation_status_t;

c_proto int SCT_get_signature_nid(const SCT * sct);

c_proto void SCT_print(const SCT * sct, BIO * out, int indent, const CTLOG_STORE * logs);

c_proto sct_validation_status_t SCT_get_validation_status(const SCT * sct);

c_proto const char * CTLOG_get0_name(const CTLOG * log);

c_proto const CTLOG * CTLOG_STORE_get0_log_by_id(const CTLOG_STORE * store, const uint8_t * log_id, size_t log_id_len);

c_struct sct_st {
  sct_version_t version;
  unsigned char * sct;
  size_t sct_len;
  unsigned char * log_id;
  size_t log_id_len;
  uint64_t timestamp;
  unsigned char * ext;
  size_t ext_len;
  unsigned char hash_alg;
  unsigned char sig_alg;
  unsigned char * sig;
  size_t sig_len;
  ct_log_entry_type_t entry_type;
  sct_source_t source;
  sct_validation_status_t validation_status;
};

c_fn static void SCT_signature_algorithms_print(const SCT * sct, BIO * out) {
  int nid = SCT_get_signature_nid(sct);
  if (nid == 0)
    BIO_printf(out, "%02X%02X", sct->hash_alg, sct->sig_alg);
  else
    BIO_printf(out, "%s", OBJ_nid2ln(nid));
}

c_fn static void timestamp_print(uint64_t timestamp, BIO * out) {
  ASN1_GENERALIZEDTIME * gen = ASN1_GENERALIZEDTIME_new();
  char genstr[20];
  if (gen == ((void *)0))
    return;
  ASN1_GENERALIZEDTIME_adj(gen, (time_t)0, (int)(timestamp / 86400000), (timestamp % 86400000) / 1000);
  snprintf(genstr, (sizeof((genstr))), "%.14s.%03dZ", ASN1_STRING_get0_data(gen), (unsigned int)(timestamp % 1000));
  if (ASN1_GENERALIZEDTIME_set_string(gen, genstr))
    ASN1_GENERALIZEDTIME_print(out, gen);
  ASN1_GENERALIZEDTIME_free(gen);
}

c_fn const char * SCT_validation_status_string(const SCT * sct) {
  switch (SCT_get_validation_status(sct)) {
  case SCT_VALIDATION_STATUS_NOT_SET:
    return "not set";
  case SCT_VALIDATION_STATUS_UNKNOWN_VERSION:
    return "unknown version";
  case SCT_VALIDATION_STATUS_UNKNOWN_LOG:
    return "unknown log";
  case SCT_VALIDATION_STATUS_UNVERIFIED:
    return "unverified";
  case SCT_VALIDATION_STATUS_INVALID:
    return "invalid";
  case SCT_VALIDATION_STATUS_VALID:
    return "valid";
  }
  return "unknown status";
}

c_fn void SCT_print(const SCT * sct, BIO * out, int indent, const CTLOG_STORE * log_store) {
  const CTLOG * log = ((void *)0);
  if (log_store != ((void *)0)) {
    log = CTLOG_STORE_get0_log_by_id(log_store, sct->log_id, sct->log_id_len);
  }
  BIO_printf(out, "%*sSigned Certificate Timestamp:", indent, "");
  BIO_printf(out, "\x0a%*sVersion   : ", indent + 4, "");
  if (sct->version != SCT_VERSION_V1) {
    BIO_printf(out, "unknown\x0a%*s", indent + 16, "");
    BIO_hex_string(out, indent + 16, 16, sct->sct, (int)sct->sct_len);
    return;
  }
  BIO_printf(out, "v1 (0x0)");
  if (log != ((void *)0)) {
    BIO_printf(out, "\x0a%*sLog       : %s", indent + 4, "", CTLOG_get0_name(log));
  }
  BIO_printf(out, "\x0a%*sLog ID    : ", indent + 4, "");
  BIO_hex_string(out, indent + 16, 16, sct->log_id, (int)sct->log_id_len);
  BIO_printf(out, "\x0a%*sTimestamp : ", indent + 4, "");
  timestamp_print(sct->timestamp, out);
  BIO_printf(out, "\x0a%*sExtensions: ", indent + 4, "");
  if (sct->ext_len == 0)
    BIO_printf(out, "none");
  else
    BIO_hex_string(out, indent + 16, 16, sct->ext, (int)sct->ext_len);
  BIO_printf(out, "\x0a%*sSignature : ", indent + 4, "");
  SCT_signature_algorithms_print(sct, out);
  BIO_printf(out, "\x0a%*s            ", indent + 4, "");
  BIO_hex_string(out, indent + 16, 16, sct->sig, (int)sct->sig_len);
}

c_fn void SCT_LIST_print(const struct stack_st_SCT * sct_list, BIO * out, int indent, const char * separator, const CTLOG_STORE * log_store) {
  int sct_count = OPENSSL_sk_num(ossl_check_const_SCT_sk_type(sct_list));
  int i;
  for (i = 0; i < sct_count; ++i) {
    SCT * sct = ((SCT *)OPENSSL_sk_value(ossl_check_const_SCT_sk_type(sct_list), (i)));
    SCT_print(sct, out, indent, log_store);
    if (i < OPENSSL_sk_num(ossl_check_const_SCT_sk_type(sct_list)) - 1)
      BIO_printf(out, "%s", separator);
  }
}

c_tu_end sourceTU

end OpenSSL.CryptoCt.CtPrn
