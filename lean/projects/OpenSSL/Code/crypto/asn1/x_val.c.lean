import C99.DSL

set_option maxRecDepth 2000000
set_option maxHeartbeats 0

namespace OpenSSL.CryptoAsn1.XVal

open C99

c_tu_begin sourceTU "crypto/asn1/x_val.c"

c_fwd struct asn1_string_st;

c_typedef struct asn1_string_st ASN1_TIME;

c_fwd struct ASN1_ITEM_st;

c_typedef struct ASN1_ITEM_st ASN1_ITEM;

c_fwd struct ASN1_TEMPLATE_st;

c_typedef struct ASN1_TEMPLATE_st ASN1_TEMPLATE;

c_fwd struct ASN1_VALUE_st;

c_typedef struct ASN1_VALUE_st ASN1_VALUE;

c_typedef_fn const ASN1_ITEM * ASN1_ITEM_EXP(void);

c_proto extern const ASN1_ITEM * ASN1_TIME_it(void);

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

c_struct X509_val_st {
  ASN1_TIME * notBefore;
  ASN1_TIME * notAfter;
};

c_typedef struct X509_val_st X509_VAL;

c_proto extern const ASN1_ITEM * X509_VAL_it(void);

c_global static const ASN1_TEMPLATE X509_VAL_seq_tt[2] = { { (0), (0), __builtin_offsetof(X509_VAL, notBefore), "notBefore", (ASN1_TIME_it) }, { (0), (0), __builtin_offsetof(X509_VAL, notAfter), "notAfter", (ASN1_TIME_it) } };

c_fn const ASN1_ITEM * X509_VAL_it(void) {
  static const ASN1_ITEM local_it = { 1, 16, X509_VAL_seq_tt, (sizeof((X509_VAL_seq_tt))) / (sizeof(ASN1_TEMPLATE)), ((void *)0), (sizeof(X509_VAL)), "X509_VAL" };
  return &local_it;
}

c_fn X509_VAL * d2i_X509_VAL(X509_VAL * * a, const unsigned char * * in, long len) {
  return (X509_VAL *)ASN1_item_d2i((ASN1_VALUE * *)a, in, len, (X509_VAL_it()));
}

c_fn int i2d_X509_VAL(const X509_VAL * a, unsigned char * * out) {
  return ASN1_item_i2d((const ASN1_VALUE *)a, out, (X509_VAL_it()));
}

c_fn X509_VAL * X509_VAL_new(void) {
  return (X509_VAL *)ASN1_item_new((X509_VAL_it()));
}

c_fn void X509_VAL_free(X509_VAL * a) {
  ASN1_item_free((ASN1_VALUE *)a, (X509_VAL_it()));
}

c_tu_end sourceTU

end OpenSSL.CryptoAsn1.XVal
