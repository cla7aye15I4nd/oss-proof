import C99.DSL

set_option maxRecDepth 2000000
set_option maxHeartbeats 0

namespace OpenSSL.CryptoX509.V3Akeya

open C99

c_tu_begin sourceTU "crypto/x509/v3_akeya.c"

c_fwd struct asn1_string_st;

c_typedef struct asn1_string_st ASN1_INTEGER;

c_typedef struct asn1_string_st ASN1_OCTET_STRING;

c_fwd struct ASN1_ITEM_st;

c_typedef struct ASN1_ITEM_st ASN1_ITEM;

c_fwd struct AUTHORITY_KEYID_st;

c_typedef struct AUTHORITY_KEYID_st AUTHORITY_KEYID;

c_fwd struct ASN1_TEMPLATE_st;

c_typedef struct ASN1_TEMPLATE_st ASN1_TEMPLATE;

c_fwd struct ASN1_VALUE_st;

c_typedef struct ASN1_VALUE_st ASN1_VALUE;

c_typedef_fn const ASN1_ITEM * ASN1_ITEM_EXP(void);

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

c_fwd struct stack_st_GENERAL_NAME;

c_typedef struct stack_st_GENERAL_NAME GENERAL_NAMES;

c_struct AUTHORITY_KEYID_st {
  ASN1_OCTET_STRING * keyid;
  GENERAL_NAMES * issuer;
  ASN1_INTEGER * serial;
};

c_proto extern const ASN1_ITEM * AUTHORITY_KEYID_it(void);

c_proto extern const ASN1_ITEM * GENERAL_NAME_it(void);

c_global static const ASN1_TEMPLATE AUTHORITY_KEYID_seq_tt[3] = { { (((1 << 3) | (2 << 6)) | ((1))), (0), __builtin_offsetof(AUTHORITY_KEYID, keyid), "keyid", (ASN1_OCTET_STRING_it) }, { (((1 << 3) | (2 << 6)) | ((2 << 1) | (1))), (1), __builtin_offsetof(AUTHORITY_KEYID, issuer), "issuer", (GENERAL_NAME_it) }, { (((1 << 3) | (2 << 6)) | ((1))), (2), __builtin_offsetof(AUTHORITY_KEYID, serial), "serial", (ASN1_INTEGER_it) } };

c_fn const ASN1_ITEM * AUTHORITY_KEYID_it(void) {
  static const ASN1_ITEM local_it = { 1, 16, AUTHORITY_KEYID_seq_tt, (sizeof((AUTHORITY_KEYID_seq_tt))) / (sizeof(ASN1_TEMPLATE)), ((void *)0), (sizeof(AUTHORITY_KEYID)), "AUTHORITY_KEYID" };
  return &local_it;
}

c_fn AUTHORITY_KEYID * d2i_AUTHORITY_KEYID(AUTHORITY_KEYID * * a, const unsigned char * * in, long len) {
  return (AUTHORITY_KEYID *)ASN1_item_d2i((ASN1_VALUE * *)a, in, len, (AUTHORITY_KEYID_it()));
}

c_fn int i2d_AUTHORITY_KEYID(const AUTHORITY_KEYID * a, unsigned char * * out) {
  return ASN1_item_i2d((const ASN1_VALUE *)a, out, (AUTHORITY_KEYID_it()));
}

c_fn AUTHORITY_KEYID * AUTHORITY_KEYID_new(void) {
  return (AUTHORITY_KEYID *)ASN1_item_new((AUTHORITY_KEYID_it()));
}

c_fn void AUTHORITY_KEYID_free(AUTHORITY_KEYID * a) {
  ASN1_item_free((ASN1_VALUE *)a, (AUTHORITY_KEYID_it()));
}

c_tu_end sourceTU

end OpenSSL.CryptoX509.V3Akeya
