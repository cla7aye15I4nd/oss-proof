import C99.DSL

set_option maxRecDepth 2000000
set_option maxHeartbeats 0

namespace OpenSSL.CryptoEss.EssAsn1

open C99

c_tu_begin sourceTU "crypto/ess/ess_asn1.c"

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

c_fwd struct ASN1_ITEM_st;

c_typedef struct ASN1_ITEM_st ASN1_ITEM;

c_fwd struct X509_algor_st;

c_typedef struct X509_algor_st X509_ALGOR;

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

c_proto extern const ASN1_ITEM * ASN1_INTEGER_it(void);

c_proto extern const ASN1_ITEM * ASN1_OCTET_STRING_it(void);

c_proto void * ASN1_item_dup(const ASN1_ITEM * it, const void * x);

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

c_struct X509_algor_st {
  ASN1_OBJECT * algorithm;
  ASN1_TYPE * parameter;
};

c_proto extern const ASN1_ITEM * X509_ALGOR_it(void);

c_fwd struct stack_st_GENERAL_NAME;

c_fwd struct stack_st_POLICYINFO;

c_proto extern const ASN1_ITEM * GENERAL_NAME_it(void);

c_proto extern const ASN1_ITEM * POLICYINFO_it(void);

c_fwd struct ESS_issuer_serial;

c_typedef struct ESS_issuer_serial ESS_ISSUER_SERIAL;

c_fwd struct ESS_cert_id;

c_typedef struct ESS_cert_id ESS_CERT_ID;

c_fwd struct ESS_signing_cert;

c_typedef struct ESS_signing_cert ESS_SIGNING_CERT;

c_fwd struct stack_st_ESS_CERT_ID;

c_fwd struct ESS_signing_cert_v2_st;

c_typedef struct ESS_signing_cert_v2_st ESS_SIGNING_CERT_V2;

c_fwd struct ESS_cert_id_v2_st;

c_typedef struct ESS_cert_id_v2_st ESS_CERT_ID_V2;

c_fwd struct stack_st_ESS_CERT_ID_V2;

c_proto extern const ASN1_ITEM * ESS_SIGNING_CERT_it(void);

c_proto extern const ASN1_ITEM * ESS_SIGNING_CERT_V2_it(void);

c_struct ESS_issuer_serial {
  struct stack_st_GENERAL_NAME * issuer;
  ASN1_INTEGER * serial;
};

c_struct ESS_cert_id {
  ASN1_OCTET_STRING * hash;
  ESS_ISSUER_SERIAL * issuer_serial;
};

c_struct ESS_signing_cert {
  struct stack_st_ESS_CERT_ID * cert_ids;
  struct stack_st_POLICYINFO * policy_info;
};

c_struct ESS_cert_id_v2_st {
  X509_ALGOR * hash_alg;
  ASN1_OCTET_STRING * hash;
  ESS_ISSUER_SERIAL * issuer_serial;
};

c_struct ESS_signing_cert_v2_st {
  struct stack_st_ESS_CERT_ID_V2 * cert_ids;
  struct stack_st_POLICYINFO * policy_info;
};

c_global static const ASN1_TEMPLATE ESS_ISSUER_SERIAL_seq_tt[2] = { { ((2 << 1)), (0), __builtin_offsetof(ESS_ISSUER_SERIAL, issuer), "issuer", (GENERAL_NAME_it) }, { (0), (0), __builtin_offsetof(ESS_ISSUER_SERIAL, serial), "serial", (ASN1_INTEGER_it) } };

c_fn static const ASN1_ITEM * ESS_ISSUER_SERIAL_it(void) {
  static const ASN1_ITEM local_it = { 1, 16, ESS_ISSUER_SERIAL_seq_tt, (sizeof((ESS_ISSUER_SERIAL_seq_tt))) / (sizeof(ASN1_TEMPLATE)), ((void *)0), (sizeof(ESS_ISSUER_SERIAL)), "ESS_ISSUER_SERIAL" };
  return &local_it;
}

c_fn ESS_ISSUER_SERIAL * d2i_ESS_ISSUER_SERIAL(ESS_ISSUER_SERIAL * * a, const unsigned char * * in, long len) {
  return (ESS_ISSUER_SERIAL *)ASN1_item_d2i((ASN1_VALUE * *)a, in, len, (ESS_ISSUER_SERIAL_it()));
}

c_fn int i2d_ESS_ISSUER_SERIAL(const ESS_ISSUER_SERIAL * a, unsigned char * * out) {
  return ASN1_item_i2d((const ASN1_VALUE *)a, out, (ESS_ISSUER_SERIAL_it()));
}

c_fn ESS_ISSUER_SERIAL * ESS_ISSUER_SERIAL_new(void) {
  return (ESS_ISSUER_SERIAL *)ASN1_item_new((ESS_ISSUER_SERIAL_it()));
}

c_fn void ESS_ISSUER_SERIAL_free(ESS_ISSUER_SERIAL * a) {
  ASN1_item_free((ASN1_VALUE *)a, (ESS_ISSUER_SERIAL_it()));
}

c_fn ESS_ISSUER_SERIAL * ESS_ISSUER_SERIAL_dup(const ESS_ISSUER_SERIAL * x) {
  return ASN1_item_dup((ESS_ISSUER_SERIAL_it()), x);
}

c_global static const ASN1_TEMPLATE ESS_CERT_ID_seq_tt[2] = { { (0), (0), __builtin_offsetof(ESS_CERT_ID, hash), "hash", (ASN1_OCTET_STRING_it) }, { ((1)), (0), __builtin_offsetof(ESS_CERT_ID, issuer_serial), "issuer_serial", (ESS_ISSUER_SERIAL_it) } };

c_fn static const ASN1_ITEM * ESS_CERT_ID_it(void) {
  static const ASN1_ITEM local_it = { 1, 16, ESS_CERT_ID_seq_tt, (sizeof((ESS_CERT_ID_seq_tt))) / (sizeof(ASN1_TEMPLATE)), ((void *)0), (sizeof(ESS_CERT_ID)), "ESS_CERT_ID" };
  return &local_it;
}

c_fn ESS_CERT_ID * d2i_ESS_CERT_ID(ESS_CERT_ID * * a, const unsigned char * * in, long len) {
  return (ESS_CERT_ID *)ASN1_item_d2i((ASN1_VALUE * *)a, in, len, (ESS_CERT_ID_it()));
}

c_fn int i2d_ESS_CERT_ID(const ESS_CERT_ID * a, unsigned char * * out) {
  return ASN1_item_i2d((const ASN1_VALUE *)a, out, (ESS_CERT_ID_it()));
}

c_fn ESS_CERT_ID * ESS_CERT_ID_new(void) {
  return (ESS_CERT_ID *)ASN1_item_new((ESS_CERT_ID_it()));
}

c_fn void ESS_CERT_ID_free(ESS_CERT_ID * a) {
  ASN1_item_free((ASN1_VALUE *)a, (ESS_CERT_ID_it()));
}

c_fn ESS_CERT_ID * ESS_CERT_ID_dup(const ESS_CERT_ID * x) {
  return ASN1_item_dup((ESS_CERT_ID_it()), x);
}

c_global static const ASN1_TEMPLATE ESS_SIGNING_CERT_seq_tt[2] = { { ((2 << 1)), (0), __builtin_offsetof(ESS_SIGNING_CERT, cert_ids), "cert_ids", (ESS_CERT_ID_it) }, { ((2 << 1) | (1)), (0), __builtin_offsetof(ESS_SIGNING_CERT, policy_info), "policy_info", (POLICYINFO_it) } };

c_fn const ASN1_ITEM * ESS_SIGNING_CERT_it(void) {
  static const ASN1_ITEM local_it = { 1, 16, ESS_SIGNING_CERT_seq_tt, (sizeof((ESS_SIGNING_CERT_seq_tt))) / (sizeof(ASN1_TEMPLATE)), ((void *)0), (sizeof(ESS_SIGNING_CERT)), "ESS_SIGNING_CERT" };
  return &local_it;
}

c_fn ESS_SIGNING_CERT * d2i_ESS_SIGNING_CERT(ESS_SIGNING_CERT * * a, const unsigned char * * in, long len) {
  return (ESS_SIGNING_CERT *)ASN1_item_d2i((ASN1_VALUE * *)a, in, len, (ESS_SIGNING_CERT_it()));
}

c_fn int i2d_ESS_SIGNING_CERT(const ESS_SIGNING_CERT * a, unsigned char * * out) {
  return ASN1_item_i2d((const ASN1_VALUE *)a, out, (ESS_SIGNING_CERT_it()));
}

c_fn ESS_SIGNING_CERT * ESS_SIGNING_CERT_new(void) {
  return (ESS_SIGNING_CERT *)ASN1_item_new((ESS_SIGNING_CERT_it()));
}

c_fn void ESS_SIGNING_CERT_free(ESS_SIGNING_CERT * a) {
  ASN1_item_free((ASN1_VALUE *)a, (ESS_SIGNING_CERT_it()));
}

c_fn ESS_SIGNING_CERT * ESS_SIGNING_CERT_dup(const ESS_SIGNING_CERT * x) {
  return ASN1_item_dup((ESS_SIGNING_CERT_it()), x);
}

c_global static const ASN1_TEMPLATE ESS_CERT_ID_V2_seq_tt[3] = { { ((1)), (0), __builtin_offsetof(ESS_CERT_ID_V2, hash_alg), "hash_alg", (X509_ALGOR_it) }, { (0), (0), __builtin_offsetof(ESS_CERT_ID_V2, hash), "hash", (ASN1_OCTET_STRING_it) }, { ((1)), (0), __builtin_offsetof(ESS_CERT_ID_V2, issuer_serial), "issuer_serial", (ESS_ISSUER_SERIAL_it) } };

c_fn static const ASN1_ITEM * ESS_CERT_ID_V2_it(void) {
  static const ASN1_ITEM local_it = { 1, 16, ESS_CERT_ID_V2_seq_tt, (sizeof((ESS_CERT_ID_V2_seq_tt))) / (sizeof(ASN1_TEMPLATE)), ((void *)0), (sizeof(ESS_CERT_ID_V2)), "ESS_CERT_ID_V2" };
  return &local_it;
}

c_fn ESS_CERT_ID_V2 * d2i_ESS_CERT_ID_V2(ESS_CERT_ID_V2 * * a, const unsigned char * * in, long len) {
  return (ESS_CERT_ID_V2 *)ASN1_item_d2i((ASN1_VALUE * *)a, in, len, (ESS_CERT_ID_V2_it()));
}

c_fn int i2d_ESS_CERT_ID_V2(const ESS_CERT_ID_V2 * a, unsigned char * * out) {
  return ASN1_item_i2d((const ASN1_VALUE *)a, out, (ESS_CERT_ID_V2_it()));
}

c_fn ESS_CERT_ID_V2 * ESS_CERT_ID_V2_new(void) {
  return (ESS_CERT_ID_V2 *)ASN1_item_new((ESS_CERT_ID_V2_it()));
}

c_fn void ESS_CERT_ID_V2_free(ESS_CERT_ID_V2 * a) {
  ASN1_item_free((ASN1_VALUE *)a, (ESS_CERT_ID_V2_it()));
}

c_fn ESS_CERT_ID_V2 * ESS_CERT_ID_V2_dup(const ESS_CERT_ID_V2 * x) {
  return ASN1_item_dup((ESS_CERT_ID_V2_it()), x);
}

c_global static const ASN1_TEMPLATE ESS_SIGNING_CERT_V2_seq_tt[2] = { { ((2 << 1)), (0), __builtin_offsetof(ESS_SIGNING_CERT_V2, cert_ids), "cert_ids", (ESS_CERT_ID_V2_it) }, { ((2 << 1) | (1)), (0), __builtin_offsetof(ESS_SIGNING_CERT_V2, policy_info), "policy_info", (POLICYINFO_it) } };

c_fn const ASN1_ITEM * ESS_SIGNING_CERT_V2_it(void) {
  static const ASN1_ITEM local_it = { 1, 16, ESS_SIGNING_CERT_V2_seq_tt, (sizeof((ESS_SIGNING_CERT_V2_seq_tt))) / (sizeof(ASN1_TEMPLATE)), ((void *)0), (sizeof(ESS_SIGNING_CERT_V2)), "ESS_SIGNING_CERT_V2" };
  return &local_it;
}

c_fn ESS_SIGNING_CERT_V2 * d2i_ESS_SIGNING_CERT_V2(ESS_SIGNING_CERT_V2 * * a, const unsigned char * * in, long len) {
  return (ESS_SIGNING_CERT_V2 *)ASN1_item_d2i((ASN1_VALUE * *)a, in, len, (ESS_SIGNING_CERT_V2_it()));
}

c_fn int i2d_ESS_SIGNING_CERT_V2(const ESS_SIGNING_CERT_V2 * a, unsigned char * * out) {
  return ASN1_item_i2d((const ASN1_VALUE *)a, out, (ESS_SIGNING_CERT_V2_it()));
}

c_fn ESS_SIGNING_CERT_V2 * ESS_SIGNING_CERT_V2_new(void) {
  return (ESS_SIGNING_CERT_V2 *)ASN1_item_new((ESS_SIGNING_CERT_V2_it()));
}

c_fn void ESS_SIGNING_CERT_V2_free(ESS_SIGNING_CERT_V2 * a) {
  ASN1_item_free((ASN1_VALUE *)a, (ESS_SIGNING_CERT_V2_it()));
}

c_fn ESS_SIGNING_CERT_V2 * ESS_SIGNING_CERT_V2_dup(const ESS_SIGNING_CERT_V2 * x) {
  return ASN1_item_dup((ESS_SIGNING_CERT_V2_it()), x);
}

c_tu_end sourceTU

end OpenSSL.CryptoEss.EssAsn1
