import C99.DSL

set_option maxRecDepth 2000000
set_option maxHeartbeats 0

namespace OpenSSL.CryptoX509.XAttrib

open C99

c_tu_begin sourceTU "crypto/x509/x_attrib.c"


c_typedef unsigned long size_t;

c_typedef long __int64_t;

c_typedef unsigned long __uint64_t;

c_typedef __int64_t int64_t;

c_typedef __uint64_t uint64_t;

c_fwd struct stack_st;

c_typedef struct stack_st OPENSSL_STACK;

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

c_fwd struct asn1_type_st;

c_typedef struct asn1_type_st ASN1_TYPE;

c_fwd struct asn1_object_st;

c_typedef struct asn1_object_st ASN1_OBJECT;

c_fwd struct ASN1_ITEM_st;

c_typedef struct ASN1_ITEM_st ASN1_ITEM;

c_fwd struct bio_st;

c_typedef struct bio_st BIO;

c_fwd struct buf_mem_st;

c_typedef struct buf_mem_st BUF_MEM;

c_fwd struct X509_name_st;

c_typedef struct X509_name_st X509_NAME;

c_struct buf_mem_st {
  size_t length;
  char * data;
  size_t max;
  unsigned long flags;
};

c_proto int BIO_puts(BIO * bp, const char * buf);

c_proto int BIO_printf(BIO * bio, const char * format, ...);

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

c_pp "__attribute__((unused))"
c_fn static inline ASN1_TYPE * ossl_check_ASN1_TYPE_type(ASN1_TYPE * ptr) {
  return ptr;
}

c_pp "__attribute__((unused))"
c_fn static inline OPENSSL_STACK * ossl_check_ASN1_TYPE_sk_type(struct stack_st_ASN1_TYPE * sk) {
  return (OPENSSL_STACK *)sk;
}

c_proto extern ASN1_TYPE * ASN1_TYPE_new(void);

c_proto extern void ASN1_TYPE_free(ASN1_TYPE * a);

c_proto extern const ASN1_ITEM * ASN1_ANY_it(void);

c_proto void ASN1_TYPE_set(ASN1_TYPE * a, int type, void * value);

c_proto extern const ASN1_ITEM * ASN1_OBJECT_it(void);

c_proto int ASN1_INTEGER_get_int64(int64_t * pr, const ASN1_INTEGER * a);

c_proto int ASN1_ENUMERATED_get_int64(int64_t * pr, const ASN1_ENUMERATED * a);

c_proto void * ASN1_item_dup(const ASN1_ITEM * it, const void * x);

c_proto int ASN1_parse_dump(BIO * bp, const unsigned char * pp, long len, int indent, int dump);

c_proto ASN1_VALUE * ASN1_item_new(const ASN1_ITEM * it);

c_proto void ASN1_item_free(ASN1_VALUE * val, const ASN1_ITEM * it);

c_proto ASN1_VALUE * ASN1_item_d2i(ASN1_VALUE * * val, const unsigned char * * in, long len, const ASN1_ITEM * it);

c_proto int ASN1_item_i2d(const ASN1_VALUE * val, unsigned char * * out, const ASN1_ITEM * it);

c_proto ASN1_OBJECT * OBJ_nid2obj(int n);

c_proto const char * OBJ_nid2ln(int n);

c_proto int OBJ_obj2nid(const ASN1_OBJECT * o);

c_proto int OBJ_obj2txt(char * buf, int buf_len, const ASN1_OBJECT * a, int no_name);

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

c_fwd struct stack_st_X509_NAME_ENTRY;

c_fwd struct x509_attributes_st;

c_typedef struct x509_attributes_st X509_ATTRIBUTE;

c_proto extern X509_ATTRIBUTE * X509_ATTRIBUTE_new(void);

c_proto extern void X509_ATTRIBUTE_free(X509_ATTRIBUTE * a);

c_proto extern const ASN1_ITEM * X509_ATTRIBUTE_it(void);

c_proto extern void X509_NAME_free(X509_NAME * a);

c_proto extern X509_NAME * d2i_X509_NAME(X509_NAME * * a, const unsigned char * * in, long len);

c_proto int X509_NAME_print_ex(BIO * out, const X509_NAME * nm, int indent, unsigned long flags);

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

c_proto int ossl_bio_print_hex(BIO * out, unsigned char * buf, int len);

c_struct x509_attributes_st {
  ASN1_OBJECT * object;
  struct stack_st_ASN1_TYPE * set;
};

c_global static const ASN1_TEMPLATE X509_ATTRIBUTE_seq_tt[2] = { { (0), (0), __builtin_offsetof(X509_ATTRIBUTE, object), "object", (ASN1_OBJECT_it) }, { ((1 << 1)), (0), __builtin_offsetof(X509_ATTRIBUTE, set), "set", (ASN1_ANY_it) } };

c_fn const ASN1_ITEM * X509_ATTRIBUTE_it(void) {
  static const ASN1_ITEM local_it = { 1, 16, X509_ATTRIBUTE_seq_tt, (sizeof((X509_ATTRIBUTE_seq_tt))) / (sizeof(ASN1_TEMPLATE)), ((void *)0), (sizeof(X509_ATTRIBUTE)), "X509_ATTRIBUTE" };
  return &local_it;
}

c_fn X509_ATTRIBUTE * d2i_X509_ATTRIBUTE(X509_ATTRIBUTE * * a, const unsigned char * * in, long len) {
  return (X509_ATTRIBUTE *)ASN1_item_d2i((ASN1_VALUE * *)a, in, len, (X509_ATTRIBUTE_it()));
}

c_fn int i2d_X509_ATTRIBUTE(const X509_ATTRIBUTE * a, unsigned char * * out) {
  return ASN1_item_i2d((const ASN1_VALUE *)a, out, (X509_ATTRIBUTE_it()));
}

c_fn X509_ATTRIBUTE * X509_ATTRIBUTE_new(void) {
  return (X509_ATTRIBUTE *)ASN1_item_new((X509_ATTRIBUTE_it()));
}

c_fn void X509_ATTRIBUTE_free(X509_ATTRIBUTE * a) {
  ASN1_item_free((ASN1_VALUE *)a, (X509_ATTRIBUTE_it()));
}

c_fn X509_ATTRIBUTE * X509_ATTRIBUTE_dup(const X509_ATTRIBUTE * x) {
  return ASN1_item_dup((X509_ATTRIBUTE_it()), x);
}

c_fn X509_ATTRIBUTE * X509_ATTRIBUTE_create(int nid, int atrtype, void * value) {
  X509_ATTRIBUTE * ret = ((void *)0);
  ASN1_TYPE * val = ((void *)0);
  ASN1_OBJECT * oid;
  if ((oid = OBJ_nid2obj(nid)) == ((void *)0))
    return ((void *)0);
  if ((ret = X509_ATTRIBUTE_new()) == ((void *)0))
    return ((void *)0);
  ret->object = oid;
  if ((val = ASN1_TYPE_new()) == ((void *)0))
    goto err;
  if (!OPENSSL_sk_push(ossl_check_ASN1_TYPE_sk_type(ret->set), ossl_check_ASN1_TYPE_type(val)))
    goto err;
  ASN1_TYPE_set(val, atrtype, value);
  return ret;
  err:
  X509_ATTRIBUTE_free(ret);
  ASN1_TYPE_free(val);
  return ((void *)0);
}

c_fn static int print_oid(BIO * out, const ASN1_OBJECT * oid) {
  const char * ln;
  char objbuf[80];
  int rc;
  if (OBJ_obj2txt(objbuf, (sizeof((objbuf))), oid, 1) <= 0)
    return 0;
  ln = OBJ_nid2ln(OBJ_obj2nid(oid));
  rc = (ln != ((void *)0)) ? BIO_printf(out, "%s (%s)", objbuf, ln) : BIO_printf(out, "%s", objbuf);
  return (rc >= 0);
}

c_fn int ossl_print_attribute_value(BIO * out, int obj_nid, const ASN1_TYPE * av, int indent) {
  ASN1_STRING * str;
  unsigned char * value;
  X509_NAME * xn = ((void *)0);
  int64_t int_val;
  int ret = 1;
  switch (av->type) {
  case 1:
    if (av->value.boolean) {
      return BIO_printf(out, "%*sTRUE", indent, "") >= 4;
    } else {
      return BIO_printf(out, "%*sFALSE", indent, "") >= 5;
    }
  case 2:
    if (BIO_printf(out, "%*s", indent, "") < 0)
      return 0;
  if (ASN1_INTEGER_get_int64(&int_val, av->value.integer) > 0)
    return BIO_printf(out, "%lld", (long long)int_val) > 0;
  str = av->value.integer;
  return ossl_bio_print_hex(out, str->data, str->length);
  case 10:
    if (BIO_printf(out, "%*s", indent, "") < 0)
      return 0;
  if (ASN1_ENUMERATED_get_int64(&int_val, av->value.enumerated) > 0)
    return BIO_printf(out, "%lld", (long long)int_val) > 0;
  str = av->value.enumerated;
  return ossl_bio_print_hex(out, str->data, str->length);
  case 3:
    if (BIO_printf(out, "%*s", indent, "") < 0)
      return 0;
  return ossl_bio_print_hex(out, av->value.bit_string->data, av->value.bit_string->length);
  case 4:
  case 21:
    if (BIO_printf(out, "%*s", indent, "") < 0)
      return 0;
  return ossl_bio_print_hex(out, av->value.octet_string->data, av->value.octet_string->length);
  case 5:
    return BIO_printf(out, "%*sNULL", indent, "") >= 4;
  case 6:
    if (BIO_printf(out, "%*s", indent, "") < 0)
      return 0;
  return print_oid(out, av->value.object);
  case 27:
  case 25:
  case 7:
    return BIO_printf(out, "%*s%.*s", indent, "", av->value.generalstring->length, av->value.generalstring->length ? av->value.generalstring->data : (const unsigned char *)"") >= 0;
  case 12:
    return BIO_printf(out, "%*s%.*s", indent, "", av->value.utf8string->length, av->value.utf8string->length ? av->value.utf8string->data : (const unsigned char *)"") >= 0;
  case 9:
    return BIO_printf(out, "%*sREAL", indent, "") >= 4;
  case 16:
    switch (obj_nid) {
    case 0:
      break;
    case 875:
    case 877:
    case 878:
    case 467:
    case 471:
    case 474:
    case 485:
    case 500:
    case 876:
      value = av->value.sequence->data;
    xn = d2i_X509_NAME(((void *)0), (const unsigned char * *)&value, av->value.sequence->length);
    if (xn == ((void *)0)) {
      BIO_puts(out, "(COULD NOT DECODE DISTINGUISHED NAME)\x0a");
      return 0;
    }
    if (X509_NAME_print_ex(out, xn, indent, (2 << 16)) <= 0)
      ret = 0;
    X509_NAME_free(xn);
    return ret;
    default:
      break;
    }
  return ASN1_parse_dump(out, av->value.sequence->data, av->value.sequence->length, indent, 1) > 0;
  case 17:
    return ASN1_parse_dump(out, av->value.set->data, av->value.set->length, indent, 1) > 0;
  case 26:
  case 23:
  case 24:
  case 18:
    return BIO_printf(out, "%*s%.*s", indent, "", av->value.visiblestring->length, av->value.visiblestring->length ? av->value.visiblestring->data : (const unsigned char *)"") >= 0;
  case 19:
    return BIO_printf(out, "%*s%.*s", indent, "", av->value.printablestring->length, av->value.printablestring->length ? av->value.printablestring->data : (const unsigned char *)"") >= 0;
  case 20:
    return BIO_printf(out, "%*s%.*s", indent, "", av->value.t61string->length, av->value.t61string->length ? av->value.t61string->data : (const unsigned char *)"") >= 0;
  case 22:
    return BIO_printf(out, "%*s%.*s", indent, "", av->value.ia5string->length, av->value.ia5string->length ? av->value.ia5string->data : (const unsigned char *)"") >= 0;
  default:
    return BIO_printf(out, "%*s<Unsupported tag %d>", indent, "", av->type) >= 0;
  }
}

c_tu_end sourceTU

end OpenSSL.CryptoX509.XAttrib
