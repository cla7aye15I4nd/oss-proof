import C99.DSL

set_option maxRecDepth 2000000
set_option maxHeartbeats 0

namespace OpenSSL.CryptoAsn1.TasnTyp

open C99

c_tu_begin sourceTU "crypto/asn1/tasn_typ.c"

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

c_fwd struct stack_st_ASN1_TYPE;

c_typedef struct stack_st_ASN1_TYPE ASN1_SEQUENCE_ANY;

c_proto extern const ASN1_ITEM * ASN1_SEQUENCE_ANY_it(void);

c_proto extern const ASN1_ITEM * ASN1_SET_ANY_it(void);

c_proto extern const ASN1_ITEM * ASN1_ANY_it(void);

c_proto void ASN1_STRING_free(ASN1_STRING * a);

c_proto ASN1_STRING * ASN1_STRING_type_new(int type);

c_proto extern const ASN1_ITEM * ASN1_BIT_STRING_it(void);

c_proto extern const ASN1_ITEM * ASN1_INTEGER_it(void);

c_proto extern const ASN1_ITEM * ASN1_ENUMERATED_it(void);

c_proto extern const ASN1_ITEM * ASN1_OCTET_STRING_it(void);

c_proto extern const ASN1_ITEM * ASN1_VISIBLESTRING_it(void);

c_proto extern const ASN1_ITEM * ASN1_UNIVERSALSTRING_it(void);

c_proto extern const ASN1_ITEM * ASN1_UTF8STRING_it(void);

c_proto extern const ASN1_ITEM * ASN1_NULL_it(void);

c_proto extern const ASN1_ITEM * ASN1_BMPSTRING_it(void);

c_proto extern const ASN1_ITEM * ASN1_PRINTABLE_it(void);

c_proto extern const ASN1_ITEM * DIRECTORYSTRING_it(void);

c_proto extern const ASN1_ITEM * DISPLAYTEXT_it(void);

c_proto extern const ASN1_ITEM * ASN1_PRINTABLESTRING_it(void);

c_proto extern const ASN1_ITEM * ASN1_T61STRING_it(void);

c_proto extern const ASN1_ITEM * ASN1_IA5STRING_it(void);

c_proto extern const ASN1_ITEM * ASN1_GENERALSTRING_it(void);

c_proto extern const ASN1_ITEM * ASN1_UTCTIME_it(void);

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

c_fn const ASN1_ITEM * ASN1_OCTET_STRING_it(void) {
  static const ASN1_ITEM local_it = { 0, 4, ((void *)0), 0, ((void *)0), 0, "ASN1_OCTET_STRING" };
  return &local_it;
}

c_fn ASN1_OCTET_STRING * d2i_ASN1_OCTET_STRING(ASN1_OCTET_STRING * * a, const unsigned char * * in, long len) {
  return (ASN1_OCTET_STRING *)ASN1_item_d2i((ASN1_VALUE * *)a, in, len, (ASN1_OCTET_STRING_it()));
}

c_fn int i2d_ASN1_OCTET_STRING(const ASN1_OCTET_STRING * a, unsigned char * * out) {
  return ASN1_item_i2d((const ASN1_VALUE *)a, out, (ASN1_OCTET_STRING_it()));
}

c_fn ASN1_OCTET_STRING * ASN1_OCTET_STRING_new(void) {
  return ASN1_STRING_type_new(4);
}

c_fn void ASN1_OCTET_STRING_free(ASN1_OCTET_STRING * x) {
  ASN1_STRING_free(x);
}

c_fn const ASN1_ITEM * ASN1_INTEGER_it(void) {
  static const ASN1_ITEM local_it = { 0, 2, ((void *)0), 0, ((void *)0), 0, "ASN1_INTEGER" };
  return &local_it;
}

c_fn ASN1_INTEGER * d2i_ASN1_INTEGER(ASN1_INTEGER * * a, const unsigned char * * in, long len) {
  return (ASN1_INTEGER *)ASN1_item_d2i((ASN1_VALUE * *)a, in, len, (ASN1_INTEGER_it()));
}

c_fn int i2d_ASN1_INTEGER(const ASN1_INTEGER * a, unsigned char * * out) {
  return ASN1_item_i2d((const ASN1_VALUE *)a, out, (ASN1_INTEGER_it()));
}

c_fn ASN1_INTEGER * ASN1_INTEGER_new(void) {
  return ASN1_STRING_type_new(2);
}

c_fn void ASN1_INTEGER_free(ASN1_INTEGER * x) {
  ASN1_STRING_free(x);
}

c_fn const ASN1_ITEM * ASN1_ENUMERATED_it(void) {
  static const ASN1_ITEM local_it = { 0, 10, ((void *)0), 0, ((void *)0), 0, "ASN1_ENUMERATED" };
  return &local_it;
}

c_fn ASN1_ENUMERATED * d2i_ASN1_ENUMERATED(ASN1_ENUMERATED * * a, const unsigned char * * in, long len) {
  return (ASN1_ENUMERATED *)ASN1_item_d2i((ASN1_VALUE * *)a, in, len, (ASN1_ENUMERATED_it()));
}

c_fn int i2d_ASN1_ENUMERATED(const ASN1_ENUMERATED * a, unsigned char * * out) {
  return ASN1_item_i2d((const ASN1_VALUE *)a, out, (ASN1_ENUMERATED_it()));
}

c_fn ASN1_ENUMERATED * ASN1_ENUMERATED_new(void) {
  return ASN1_STRING_type_new(10);
}

c_fn void ASN1_ENUMERATED_free(ASN1_ENUMERATED * x) {
  ASN1_STRING_free(x);
}

c_fn const ASN1_ITEM * ASN1_BIT_STRING_it(void) {
  static const ASN1_ITEM local_it = { 0, 3, ((void *)0), 0, ((void *)0), 0, "ASN1_BIT_STRING" };
  return &local_it;
}

c_fn ASN1_BIT_STRING * d2i_ASN1_BIT_STRING(ASN1_BIT_STRING * * a, const unsigned char * * in, long len) {
  return (ASN1_BIT_STRING *)ASN1_item_d2i((ASN1_VALUE * *)a, in, len, (ASN1_BIT_STRING_it()));
}

c_fn int i2d_ASN1_BIT_STRING(const ASN1_BIT_STRING * a, unsigned char * * out) {
  return ASN1_item_i2d((const ASN1_VALUE *)a, out, (ASN1_BIT_STRING_it()));
}

c_fn ASN1_BIT_STRING * ASN1_BIT_STRING_new(void) {
  return ASN1_STRING_type_new(3);
}

c_fn void ASN1_BIT_STRING_free(ASN1_BIT_STRING * x) {
  ASN1_STRING_free(x);
}

c_fn const ASN1_ITEM * ASN1_UTF8STRING_it(void) {
  static const ASN1_ITEM local_it = { 0, 12, ((void *)0), 0, ((void *)0), 0, "ASN1_UTF8STRING" };
  return &local_it;
}

c_fn ASN1_UTF8STRING * d2i_ASN1_UTF8STRING(ASN1_UTF8STRING * * a, const unsigned char * * in, long len) {
  return (ASN1_UTF8STRING *)ASN1_item_d2i((ASN1_VALUE * *)a, in, len, (ASN1_UTF8STRING_it()));
}

c_fn int i2d_ASN1_UTF8STRING(const ASN1_UTF8STRING * a, unsigned char * * out) {
  return ASN1_item_i2d((const ASN1_VALUE *)a, out, (ASN1_UTF8STRING_it()));
}

c_fn ASN1_UTF8STRING * ASN1_UTF8STRING_new(void) {
  return ASN1_STRING_type_new(12);
}

c_fn void ASN1_UTF8STRING_free(ASN1_UTF8STRING * x) {
  ASN1_STRING_free(x);
}

c_fn const ASN1_ITEM * ASN1_PRINTABLESTRING_it(void) {
  static const ASN1_ITEM local_it = { 0, 19, ((void *)0), 0, ((void *)0), 0, "ASN1_PRINTABLESTRING" };
  return &local_it;
}

c_fn ASN1_PRINTABLESTRING * d2i_ASN1_PRINTABLESTRING(ASN1_PRINTABLESTRING * * a, const unsigned char * * in, long len) {
  return (ASN1_PRINTABLESTRING *)ASN1_item_d2i((ASN1_VALUE * *)a, in, len, (ASN1_PRINTABLESTRING_it()));
}

c_fn int i2d_ASN1_PRINTABLESTRING(const ASN1_PRINTABLESTRING * a, unsigned char * * out) {
  return ASN1_item_i2d((const ASN1_VALUE *)a, out, (ASN1_PRINTABLESTRING_it()));
}

c_fn ASN1_PRINTABLESTRING * ASN1_PRINTABLESTRING_new(void) {
  return ASN1_STRING_type_new(19);
}

c_fn void ASN1_PRINTABLESTRING_free(ASN1_PRINTABLESTRING * x) {
  ASN1_STRING_free(x);
}

c_fn const ASN1_ITEM * ASN1_T61STRING_it(void) {
  static const ASN1_ITEM local_it = { 0, 20, ((void *)0), 0, ((void *)0), 0, "ASN1_T61STRING" };
  return &local_it;
}

c_fn ASN1_T61STRING * d2i_ASN1_T61STRING(ASN1_T61STRING * * a, const unsigned char * * in, long len) {
  return (ASN1_T61STRING *)ASN1_item_d2i((ASN1_VALUE * *)a, in, len, (ASN1_T61STRING_it()));
}

c_fn int i2d_ASN1_T61STRING(const ASN1_T61STRING * a, unsigned char * * out) {
  return ASN1_item_i2d((const ASN1_VALUE *)a, out, (ASN1_T61STRING_it()));
}

c_fn ASN1_T61STRING * ASN1_T61STRING_new(void) {
  return ASN1_STRING_type_new(20);
}

c_fn void ASN1_T61STRING_free(ASN1_T61STRING * x) {
  ASN1_STRING_free(x);
}

c_fn const ASN1_ITEM * ASN1_IA5STRING_it(void) {
  static const ASN1_ITEM local_it = { 0, 22, ((void *)0), 0, ((void *)0), 0, "ASN1_IA5STRING" };
  return &local_it;
}

c_fn ASN1_IA5STRING * d2i_ASN1_IA5STRING(ASN1_IA5STRING * * a, const unsigned char * * in, long len) {
  return (ASN1_IA5STRING *)ASN1_item_d2i((ASN1_VALUE * *)a, in, len, (ASN1_IA5STRING_it()));
}

c_fn int i2d_ASN1_IA5STRING(const ASN1_IA5STRING * a, unsigned char * * out) {
  return ASN1_item_i2d((const ASN1_VALUE *)a, out, (ASN1_IA5STRING_it()));
}

c_fn ASN1_IA5STRING * ASN1_IA5STRING_new(void) {
  return ASN1_STRING_type_new(22);
}

c_fn void ASN1_IA5STRING_free(ASN1_IA5STRING * x) {
  ASN1_STRING_free(x);
}

c_fn const ASN1_ITEM * ASN1_GENERALSTRING_it(void) {
  static const ASN1_ITEM local_it = { 0, 27, ((void *)0), 0, ((void *)0), 0, "ASN1_GENERALSTRING" };
  return &local_it;
}

c_fn ASN1_GENERALSTRING * d2i_ASN1_GENERALSTRING(ASN1_GENERALSTRING * * a, const unsigned char * * in, long len) {
  return (ASN1_GENERALSTRING *)ASN1_item_d2i((ASN1_VALUE * *)a, in, len, (ASN1_GENERALSTRING_it()));
}

c_fn int i2d_ASN1_GENERALSTRING(const ASN1_GENERALSTRING * a, unsigned char * * out) {
  return ASN1_item_i2d((const ASN1_VALUE *)a, out, (ASN1_GENERALSTRING_it()));
}

c_fn ASN1_GENERALSTRING * ASN1_GENERALSTRING_new(void) {
  return ASN1_STRING_type_new(27);
}

c_fn void ASN1_GENERALSTRING_free(ASN1_GENERALSTRING * x) {
  ASN1_STRING_free(x);
}

c_fn const ASN1_ITEM * ASN1_UTCTIME_it(void) {
  static const ASN1_ITEM local_it = { 0, 23, ((void *)0), 0, ((void *)0), 0, "ASN1_UTCTIME" };
  return &local_it;
}

c_fn ASN1_UTCTIME * d2i_ASN1_UTCTIME(ASN1_UTCTIME * * a, const unsigned char * * in, long len) {
  return (ASN1_UTCTIME *)ASN1_item_d2i((ASN1_VALUE * *)a, in, len, (ASN1_UTCTIME_it()));
}

c_fn int i2d_ASN1_UTCTIME(const ASN1_UTCTIME * a, unsigned char * * out) {
  return ASN1_item_i2d((const ASN1_VALUE *)a, out, (ASN1_UTCTIME_it()));
}

c_fn ASN1_UTCTIME * ASN1_UTCTIME_new(void) {
  return ASN1_STRING_type_new(23);
}

c_fn void ASN1_UTCTIME_free(ASN1_UTCTIME * x) {
  ASN1_STRING_free(x);
}

c_fn const ASN1_ITEM * ASN1_GENERALIZEDTIME_it(void) {
  static const ASN1_ITEM local_it = { 0, 24, ((void *)0), 0, ((void *)0), 0, "ASN1_GENERALIZEDTIME" };
  return &local_it;
}

c_fn ASN1_GENERALIZEDTIME * d2i_ASN1_GENERALIZEDTIME(ASN1_GENERALIZEDTIME * * a, const unsigned char * * in, long len) {
  return (ASN1_GENERALIZEDTIME *)ASN1_item_d2i((ASN1_VALUE * *)a, in, len, (ASN1_GENERALIZEDTIME_it()));
}

c_fn int i2d_ASN1_GENERALIZEDTIME(const ASN1_GENERALIZEDTIME * a, unsigned char * * out) {
  return ASN1_item_i2d((const ASN1_VALUE *)a, out, (ASN1_GENERALIZEDTIME_it()));
}

c_fn ASN1_GENERALIZEDTIME * ASN1_GENERALIZEDTIME_new(void) {
  return ASN1_STRING_type_new(24);
}

c_fn void ASN1_GENERALIZEDTIME_free(ASN1_GENERALIZEDTIME * x) {
  ASN1_STRING_free(x);
}

c_fn const ASN1_ITEM * ASN1_VISIBLESTRING_it(void) {
  static const ASN1_ITEM local_it = { 0, 26, ((void *)0), 0, ((void *)0), 0, "ASN1_VISIBLESTRING" };
  return &local_it;
}

c_fn ASN1_VISIBLESTRING * d2i_ASN1_VISIBLESTRING(ASN1_VISIBLESTRING * * a, const unsigned char * * in, long len) {
  return (ASN1_VISIBLESTRING *)ASN1_item_d2i((ASN1_VALUE * *)a, in, len, (ASN1_VISIBLESTRING_it()));
}

c_fn int i2d_ASN1_VISIBLESTRING(const ASN1_VISIBLESTRING * a, unsigned char * * out) {
  return ASN1_item_i2d((const ASN1_VALUE *)a, out, (ASN1_VISIBLESTRING_it()));
}

c_fn ASN1_VISIBLESTRING * ASN1_VISIBLESTRING_new(void) {
  return ASN1_STRING_type_new(26);
}

c_fn void ASN1_VISIBLESTRING_free(ASN1_VISIBLESTRING * x) {
  ASN1_STRING_free(x);
}

c_fn const ASN1_ITEM * ASN1_UNIVERSALSTRING_it(void) {
  static const ASN1_ITEM local_it = { 0, 28, ((void *)0), 0, ((void *)0), 0, "ASN1_UNIVERSALSTRING" };
  return &local_it;
}

c_fn ASN1_UNIVERSALSTRING * d2i_ASN1_UNIVERSALSTRING(ASN1_UNIVERSALSTRING * * a, const unsigned char * * in, long len) {
  return (ASN1_UNIVERSALSTRING *)ASN1_item_d2i((ASN1_VALUE * *)a, in, len, (ASN1_UNIVERSALSTRING_it()));
}

c_fn int i2d_ASN1_UNIVERSALSTRING(const ASN1_UNIVERSALSTRING * a, unsigned char * * out) {
  return ASN1_item_i2d((const ASN1_VALUE *)a, out, (ASN1_UNIVERSALSTRING_it()));
}

c_fn ASN1_UNIVERSALSTRING * ASN1_UNIVERSALSTRING_new(void) {
  return ASN1_STRING_type_new(28);
}

c_fn void ASN1_UNIVERSALSTRING_free(ASN1_UNIVERSALSTRING * x) {
  ASN1_STRING_free(x);
}

c_fn const ASN1_ITEM * ASN1_BMPSTRING_it(void) {
  static const ASN1_ITEM local_it = { 0, 30, ((void *)0), 0, ((void *)0), 0, "ASN1_BMPSTRING" };
  return &local_it;
}

c_fn ASN1_BMPSTRING * d2i_ASN1_BMPSTRING(ASN1_BMPSTRING * * a, const unsigned char * * in, long len) {
  return (ASN1_BMPSTRING *)ASN1_item_d2i((ASN1_VALUE * *)a, in, len, (ASN1_BMPSTRING_it()));
}

c_fn int i2d_ASN1_BMPSTRING(const ASN1_BMPSTRING * a, unsigned char * * out) {
  return ASN1_item_i2d((const ASN1_VALUE *)a, out, (ASN1_BMPSTRING_it()));
}

c_fn ASN1_BMPSTRING * ASN1_BMPSTRING_new(void) {
  return ASN1_STRING_type_new(30);
}

c_fn void ASN1_BMPSTRING_free(ASN1_BMPSTRING * x) {
  ASN1_STRING_free(x);
}

c_fn const ASN1_ITEM * ASN1_NULL_it(void) {
  static const ASN1_ITEM local_it = { 0, 5, ((void *)0), 0, ((void *)0), 0, "ASN1_NULL" };
  return &local_it;
}

c_fn ASN1_NULL * d2i_ASN1_NULL(ASN1_NULL * * a, const unsigned char * * in, long len) {
  return (ASN1_NULL *)ASN1_item_d2i((ASN1_VALUE * *)a, in, len, (ASN1_NULL_it()));
}

c_fn int i2d_ASN1_NULL(const ASN1_NULL * a, unsigned char * * out) {
  return ASN1_item_i2d((const ASN1_VALUE *)a, out, (ASN1_NULL_it()));
}

c_fn ASN1_NULL * ASN1_NULL_new(void) {
  return (ASN1_NULL *)ASN1_item_new((ASN1_NULL_it()));
}

c_fn void ASN1_NULL_free(ASN1_NULL * a) {
  ASN1_item_free((ASN1_VALUE *)a, (ASN1_NULL_it()));
}

c_fn const ASN1_ITEM * ASN1_OBJECT_it(void) {
  static const ASN1_ITEM local_it = { 0, 6, ((void *)0), 0, ((void *)0), 0, "ASN1_OBJECT" };
  return &local_it;
}

c_fn const ASN1_ITEM * ASN1_ANY_it(void) {
  static const ASN1_ITEM local_it = { 0, -4, ((void *)0), 0, ((void *)0), 0, "ASN1_ANY" };
  return &local_it;
}

c_fn const ASN1_ITEM * ASN1_SEQUENCE_it(void) {
  static const ASN1_ITEM local_it = { 0, 16, ((void *)0), 0, ((void *)0), 0, "ASN1_SEQUENCE" };
  return &local_it;
}

c_fn ASN1_TYPE * d2i_ASN1_TYPE(ASN1_TYPE * * a, const unsigned char * * in, long len) {
  return (ASN1_TYPE *)ASN1_item_d2i((ASN1_VALUE * *)a, in, len, (ASN1_ANY_it()));
}

c_fn int i2d_ASN1_TYPE(const ASN1_TYPE * a, unsigned char * * out) {
  return ASN1_item_i2d((const ASN1_VALUE *)a, out, (ASN1_ANY_it()));
}

c_fn ASN1_TYPE * ASN1_TYPE_new(void) {
  return (ASN1_TYPE *)ASN1_item_new((ASN1_ANY_it()));
}

c_fn void ASN1_TYPE_free(ASN1_TYPE * a) {
  ASN1_item_free((ASN1_VALUE *)a, (ASN1_ANY_it()));
}

c_fn const ASN1_ITEM * ASN1_PRINTABLE_it(void) {
  static const ASN1_ITEM local_it = { 5, 1 | 2 | 4 | 16 | 1024 | 256 | 2048 | 8192 | 65536 | 4096, ((void *)0), 0, ((void *)0), (sizeof(ASN1_STRING)), "ASN1_PRINTABLE" };
  return &local_it;
}

c_fn ASN1_STRING * d2i_ASN1_PRINTABLE(ASN1_STRING * * a, const unsigned char * * in, long len) {
  return (ASN1_STRING *)ASN1_item_d2i((ASN1_VALUE * *)a, in, len, (ASN1_PRINTABLE_it()));
}

c_fn int i2d_ASN1_PRINTABLE(const ASN1_STRING * a, unsigned char * * out) {
  return ASN1_item_i2d((const ASN1_VALUE *)a, out, (ASN1_PRINTABLE_it()));
}

c_fn ASN1_STRING * ASN1_PRINTABLE_new(void) {
  return (ASN1_STRING *)ASN1_item_new((ASN1_PRINTABLE_it()));
}

c_fn void ASN1_PRINTABLE_free(ASN1_STRING * a) {
  ASN1_item_free((ASN1_VALUE *)a, (ASN1_PRINTABLE_it()));
}

c_fn const ASN1_ITEM * DISPLAYTEXT_it(void) {
  static const ASN1_ITEM local_it = { 5, 16 | 64 | 2048 | 8192, ((void *)0), 0, ((void *)0), (sizeof(ASN1_STRING)), "DISPLAYTEXT" };
  return &local_it;
}

c_fn ASN1_STRING * d2i_DISPLAYTEXT(ASN1_STRING * * a, const unsigned char * * in, long len) {
  return (ASN1_STRING *)ASN1_item_d2i((ASN1_VALUE * *)a, in, len, (DISPLAYTEXT_it()));
}

c_fn int i2d_DISPLAYTEXT(const ASN1_STRING * a, unsigned char * * out) {
  return ASN1_item_i2d((const ASN1_VALUE *)a, out, (DISPLAYTEXT_it()));
}

c_fn ASN1_STRING * DISPLAYTEXT_new(void) {
  return (ASN1_STRING *)ASN1_item_new((DISPLAYTEXT_it()));
}

c_fn void DISPLAYTEXT_free(ASN1_STRING * a) {
  ASN1_item_free((ASN1_VALUE *)a, (DISPLAYTEXT_it()));
}

c_fn const ASN1_ITEM * DIRECTORYSTRING_it(void) {
  static const ASN1_ITEM local_it = { 5, 2 | 4 | 2048 | 256 | 8192, ((void *)0), 0, ((void *)0), (sizeof(ASN1_STRING)), "DIRECTORYSTRING" };
  return &local_it;
}

c_fn ASN1_STRING * d2i_DIRECTORYSTRING(ASN1_STRING * * a, const unsigned char * * in, long len) {
  return (ASN1_STRING *)ASN1_item_d2i((ASN1_VALUE * *)a, in, len, (DIRECTORYSTRING_it()));
}

c_fn int i2d_DIRECTORYSTRING(const ASN1_STRING * a, unsigned char * * out) {
  return ASN1_item_i2d((const ASN1_VALUE *)a, out, (DIRECTORYSTRING_it()));
}

c_fn ASN1_STRING * DIRECTORYSTRING_new(void) {
  return (ASN1_STRING *)ASN1_item_new((DIRECTORYSTRING_it()));
}

c_fn void DIRECTORYSTRING_free(ASN1_STRING * a) {
  ASN1_item_free((ASN1_VALUE *)a, (DIRECTORYSTRING_it()));
}

c_fn const ASN1_ITEM * ASN1_BOOLEAN_it(void) {
  static const ASN1_ITEM local_it = { 0, 1, ((void *)0), 0, ((void *)0), -1, "ASN1_BOOLEAN" };
  return &local_it;
}

c_fn const ASN1_ITEM * ASN1_TBOOLEAN_it(void) {
  static const ASN1_ITEM local_it = { 0, 1, ((void *)0), 0, ((void *)0), 1, "ASN1_TBOOLEAN" };
  return &local_it;
}

c_fn const ASN1_ITEM * ASN1_FBOOLEAN_it(void) {
  static const ASN1_ITEM local_it = { 0, 1, ((void *)0), 0, ((void *)0), 0, "ASN1_FBOOLEAN" };
  return &local_it;
}

c_fn const ASN1_ITEM * ASN1_OCTET_STRING_NDEF_it(void) {
  static const ASN1_ITEM local_it = { 0, 4, ((void *)0), 0, ((void *)0), (1 << 11), "ASN1_OCTET_STRING_NDEF" };
  return &local_it;
}

c_global static const ASN1_TEMPLATE ASN1_SEQUENCE_ANY_item_tt = { ((2 << 1)), (0), 0, "ASN1_SEQUENCE_ANY", (ASN1_ANY_it) };

c_fn const ASN1_ITEM * ASN1_SEQUENCE_ANY_it(void) {
  static const ASN1_ITEM local_it = { 0, -1, &ASN1_SEQUENCE_ANY_item_tt, 0, ((void *)0), 0, "ASN1_SEQUENCE_ANY" };
  return &local_it;
}

c_global static const ASN1_TEMPLATE ASN1_SET_ANY_item_tt = { ((1 << 1)), (0), 0, "ASN1_SET_ANY", (ASN1_ANY_it) };

c_fn const ASN1_ITEM * ASN1_SET_ANY_it(void) {
  static const ASN1_ITEM local_it = { 0, -1, &ASN1_SET_ANY_item_tt, 0, ((void *)0), 0, "ASN1_SET_ANY" };
  return &local_it;
}

c_fn ASN1_SEQUENCE_ANY * d2i_ASN1_SEQUENCE_ANY(ASN1_SEQUENCE_ANY * * a, const unsigned char * * in, long len) {
  return (ASN1_SEQUENCE_ANY *)ASN1_item_d2i((ASN1_VALUE * *)a, in, len, (ASN1_SEQUENCE_ANY_it()));
}

c_fn int i2d_ASN1_SEQUENCE_ANY(const ASN1_SEQUENCE_ANY * a, unsigned char * * out) {
  return ASN1_item_i2d((const ASN1_VALUE *)a, out, (ASN1_SEQUENCE_ANY_it()));
}

c_fn ASN1_SEQUENCE_ANY * d2i_ASN1_SET_ANY(ASN1_SEQUENCE_ANY * * a, const unsigned char * * in, long len) {
  return (ASN1_SEQUENCE_ANY *)ASN1_item_d2i((ASN1_VALUE * *)a, in, len, (ASN1_SET_ANY_it()));
}

c_fn int i2d_ASN1_SET_ANY(const ASN1_SEQUENCE_ANY * a, unsigned char * * out) {
  return ASN1_item_i2d((const ASN1_VALUE *)a, out, (ASN1_SET_ANY_it()));
}

c_tu_end sourceTU

end OpenSSL.CryptoAsn1.TasnTyp
