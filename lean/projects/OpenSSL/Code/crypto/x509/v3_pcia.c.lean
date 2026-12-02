import C99.DSL

set_option maxRecDepth 2000000
set_option maxHeartbeats 0

namespace OpenSSL.CryptoX509.V3Pcia

open C99

c_tu_begin sourceTU "crypto/x509/v3_pcia.c"

c_fwd struct asn1_string_st;

c_typedef struct asn1_string_st ASN1_INTEGER;

c_typedef struct asn1_string_st ASN1_OCTET_STRING;

c_fwd struct asn1_object_st;

c_typedef struct asn1_object_st ASN1_OBJECT;

c_fwd struct ASN1_ITEM_st;

c_typedef struct ASN1_ITEM_st ASN1_ITEM;

c_fwd struct ASN1_TEMPLATE_st;

c_typedef struct ASN1_TEMPLATE_st ASN1_TEMPLATE;

c_fwd struct ASN1_VALUE_st;

c_typedef struct ASN1_VALUE_st ASN1_VALUE;

c_typedef_fn const ASN1_ITEM * ASN1_ITEM_EXP(void);

c_proto extern const ASN1_ITEM * ASN1_OBJECT_it(void);

c_proto extern const ASN1_ITEM * ASN1_INTEGER_it(void);

c_proto extern const ASN1_ITEM * ASN1_OCTET_STRING_it(void);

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

c_struct PROXY_POLICY_st {
  ASN1_OBJECT * policyLanguage;
  ASN1_OCTET_STRING * policy;
};

c_typedef struct PROXY_POLICY_st PROXY_POLICY;

c_struct PROXY_CERT_INFO_EXTENSION_st {
  ASN1_INTEGER * pcPathLengthConstraint;
  PROXY_POLICY * proxyPolicy;
};

c_typedef struct PROXY_CERT_INFO_EXTENSION_st PROXY_CERT_INFO_EXTENSION;

c_proto extern const ASN1_ITEM * PROXY_POLICY_it(void);

c_proto extern const ASN1_ITEM * PROXY_CERT_INFO_EXTENSION_it(void);

c_global static const ASN1_TEMPLATE PROXY_POLICY_seq_tt[2] = { { (0), (0), __builtin_offsetof(PROXY_POLICY, policyLanguage), "policyLanguage", (ASN1_OBJECT_it) }, { ((1)), (0), __builtin_offsetof(PROXY_POLICY, policy), "policy", (ASN1_OCTET_STRING_it) } };

c_fn const ASN1_ITEM * PROXY_POLICY_it(void) {
  static const ASN1_ITEM local_it = { 1, 16, PROXY_POLICY_seq_tt, (sizeof((PROXY_POLICY_seq_tt))) / (sizeof(ASN1_TEMPLATE)), ((void *)0), (sizeof(PROXY_POLICY)), "PROXY_POLICY" };
  return &local_it;
}

c_fn PROXY_POLICY * d2i_PROXY_POLICY(PROXY_POLICY * * a, const unsigned char * * in, long len) {
  return (PROXY_POLICY *)ASN1_item_d2i((ASN1_VALUE * *)a, in, len, (PROXY_POLICY_it()));
}

c_fn int i2d_PROXY_POLICY(const PROXY_POLICY * a, unsigned char * * out) {
  return ASN1_item_i2d((const ASN1_VALUE *)a, out, (PROXY_POLICY_it()));
}

c_fn PROXY_POLICY * PROXY_POLICY_new(void) {
  return (PROXY_POLICY *)ASN1_item_new((PROXY_POLICY_it()));
}

c_fn void PROXY_POLICY_free(PROXY_POLICY * a) {
  ASN1_item_free((ASN1_VALUE *)a, (PROXY_POLICY_it()));
}

c_global static const ASN1_TEMPLATE PROXY_CERT_INFO_EXTENSION_seq_tt[2] = { { ((1)), (0), __builtin_offsetof(PROXY_CERT_INFO_EXTENSION, pcPathLengthConstraint), "pcPathLengthConstraint", (ASN1_INTEGER_it) }, { (0), (0), __builtin_offsetof(PROXY_CERT_INFO_EXTENSION, proxyPolicy), "proxyPolicy", (PROXY_POLICY_it) } };

c_fn const ASN1_ITEM * PROXY_CERT_INFO_EXTENSION_it(void) {
  static const ASN1_ITEM local_it = { 1, 16, PROXY_CERT_INFO_EXTENSION_seq_tt, (sizeof((PROXY_CERT_INFO_EXTENSION_seq_tt))) / (sizeof(ASN1_TEMPLATE)), ((void *)0), (sizeof(PROXY_CERT_INFO_EXTENSION)), "PROXY_CERT_INFO_EXTENSION" };
  return &local_it;
}

c_fn PROXY_CERT_INFO_EXTENSION * d2i_PROXY_CERT_INFO_EXTENSION(PROXY_CERT_INFO_EXTENSION * * a, const unsigned char * * in, long len) {
  return (PROXY_CERT_INFO_EXTENSION *)ASN1_item_d2i((ASN1_VALUE * *)a, in, len, (PROXY_CERT_INFO_EXTENSION_it()));
}

c_fn int i2d_PROXY_CERT_INFO_EXTENSION(const PROXY_CERT_INFO_EXTENSION * a, unsigned char * * out) {
  return ASN1_item_i2d((const ASN1_VALUE *)a, out, (PROXY_CERT_INFO_EXTENSION_it()));
}

c_fn PROXY_CERT_INFO_EXTENSION * PROXY_CERT_INFO_EXTENSION_new(void) {
  return (PROXY_CERT_INFO_EXTENSION *)ASN1_item_new((PROXY_CERT_INFO_EXTENSION_it()));
}

c_fn void PROXY_CERT_INFO_EXTENSION_free(PROXY_CERT_INFO_EXTENSION * a) {
  ASN1_item_free((ASN1_VALUE *)a, (PROXY_CERT_INFO_EXTENSION_it()));
}

c_tu_end sourceTU

end OpenSSL.CryptoX509.V3Pcia
