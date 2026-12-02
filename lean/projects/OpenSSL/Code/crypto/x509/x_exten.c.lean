import C99.DSL

set_option maxRecDepth 2000000
set_option maxHeartbeats 0

namespace OpenSSL.CryptoX509.XExten

open C99

c_tu_begin sourceTU "crypto/x509/x_exten.c"

c_fwd struct asn1_string_st;

c_typedef struct asn1_string_st ASN1_OCTET_STRING;

c_typedef int ASN1_BOOLEAN;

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

c_proto extern const ASN1_ITEM * ASN1_OCTET_STRING_it(void);

c_proto void * ASN1_item_dup(const ASN1_ITEM * it, const void * x);

c_proto ASN1_VALUE * ASN1_item_new(const ASN1_ITEM * it);

c_proto void ASN1_item_free(ASN1_VALUE * val, const ASN1_ITEM * it);

c_proto ASN1_VALUE * ASN1_item_d2i(ASN1_VALUE * * val, const unsigned char * * in, long len, const ASN1_ITEM * it);

c_proto int ASN1_item_i2d(const ASN1_VALUE * val, unsigned char * * out, const ASN1_ITEM * it);

c_fwd struct X509_extension_st;

c_typedef struct X509_extension_st X509_EXTENSION;

c_fwd struct stack_st_X509_EXTENSION;

c_typedef struct stack_st_X509_EXTENSION X509_EXTENSIONS;

c_proto extern const ASN1_ITEM * X509_EXTENSION_it(void);

c_proto extern const ASN1_ITEM * X509_EXTENSIONS_it(void);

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

c_proto extern const ASN1_ITEM * ASN1_FBOOLEAN_it(void);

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

c_struct X509_extension_st {
  ASN1_OBJECT * object;
  ASN1_BOOLEAN critical;
  ASN1_OCTET_STRING value;
};

c_global static const ASN1_TEMPLATE X509_EXTENSION_seq_tt[3] = { { (0), (0), __builtin_offsetof(X509_EXTENSION, object), "object", (ASN1_OBJECT_it) }, { ((1)), (0), __builtin_offsetof(X509_EXTENSION, critical), "critical", (ASN1_FBOOLEAN_it) }, { ((1 << 12)), (0), __builtin_offsetof(X509_EXTENSION, value), "value", (ASN1_OCTET_STRING_it) } };

c_fn const ASN1_ITEM * X509_EXTENSION_it(void) {
  static const ASN1_ITEM local_it = { 1, 16, X509_EXTENSION_seq_tt, (sizeof((X509_EXTENSION_seq_tt))) / (sizeof(ASN1_TEMPLATE)), ((void *)0), (sizeof(X509_EXTENSION)), "X509_EXTENSION" };
  return &local_it;
}

c_global static const ASN1_TEMPLATE X509_EXTENSIONS_item_tt = { ((2 << 1)), (0), 0, "Extension", (X509_EXTENSION_it) };

c_fn const ASN1_ITEM * X509_EXTENSIONS_it(void) {
  static const ASN1_ITEM local_it = { 0, -1, &X509_EXTENSIONS_item_tt, 0, ((void *)0), 0, "X509_EXTENSIONS" };
  return &local_it;
}

c_fn X509_EXTENSION * d2i_X509_EXTENSION(X509_EXTENSION * * a, const unsigned char * * in, long len) {
  return (X509_EXTENSION *)ASN1_item_d2i((ASN1_VALUE * *)a, in, len, (X509_EXTENSION_it()));
}

c_fn int i2d_X509_EXTENSION(const X509_EXTENSION * a, unsigned char * * out) {
  return ASN1_item_i2d((const ASN1_VALUE *)a, out, (X509_EXTENSION_it()));
}

c_fn X509_EXTENSION * X509_EXTENSION_new(void) {
  return (X509_EXTENSION *)ASN1_item_new((X509_EXTENSION_it()));
}

c_fn void X509_EXTENSION_free(X509_EXTENSION * a) {
  ASN1_item_free((ASN1_VALUE *)a, (X509_EXTENSION_it()));
}

c_fn X509_EXTENSIONS * d2i_X509_EXTENSIONS(X509_EXTENSIONS * * a, const unsigned char * * in, long len) {
  return (X509_EXTENSIONS *)ASN1_item_d2i((ASN1_VALUE * *)a, in, len, (X509_EXTENSIONS_it()));
}

c_fn int i2d_X509_EXTENSIONS(const X509_EXTENSIONS * a, unsigned char * * out) {
  return ASN1_item_i2d((const ASN1_VALUE *)a, out, (X509_EXTENSIONS_it()));
}

c_fn X509_EXTENSION * X509_EXTENSION_dup(const X509_EXTENSION * x) {
  return ASN1_item_dup((X509_EXTENSION_it()), x);
}

c_tu_end sourceTU

end OpenSSL.CryptoX509.XExten
