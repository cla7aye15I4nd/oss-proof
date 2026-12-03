import C99.DSL

set_option maxRecDepth 2000000
set_option maxHeartbeats 0

namespace OpenSSL.CryptoAsn1.AType

open C99

c_tu_begin sourceTU "crypto/asn1/a_type.c"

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

c_proto extern ASN1_TYPE * ASN1_TYPE_new(void);

c_proto void ASN1_TYPE_set(ASN1_TYPE * a, int type, void * value);

c_proto extern ASN1_STRING * ASN1_STRING_dup(const ASN1_STRING * a);

c_proto int ASN1_STRING_cmp(const ASN1_STRING * a, const ASN1_STRING * b);

c_proto extern void ASN1_OCTET_STRING_free(ASN1_OCTET_STRING * a);

c_proto void * ASN1_item_unpack(const ASN1_STRING * oct, const ASN1_ITEM * it);

c_proto ASN1_STRING * ASN1_item_pack(void * obj, const ASN1_ITEM * it, ASN1_OCTET_STRING * * oct);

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

c_proto extern ASN1_OBJECT * OBJ_dup(const ASN1_OBJECT * a);

c_proto int OBJ_cmp(const ASN1_OBJECT * a, const ASN1_OBJECT * b);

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

c_proto void ossl_asn1_primitive_free(ASN1_VALUE * * pval, const ASN1_ITEM * it, int embed);

c_fn int ASN1_TYPE_get(const ASN1_TYPE * a) {
  if (a->type == 1 || a->type == 5 || a->value.ptr != ((void *)0))
    return a->type;
  else
    return 0;
}

c_fn void ASN1_TYPE_set(ASN1_TYPE * a, int type, void * value) {
  if (a->type != 1 && a->type != 5 && a->value.ptr != ((void *)0)) {
    if (type != 1 && type != 5 && a->value.ptr == value) {
      a->type = type;
      return;
    }
    ASN1_TYPE * * tmp_a = &a;
    ossl_asn1_primitive_free((ASN1_VALUE * *)tmp_a, ((void *)0), 0);
  }
  a->type = type;
  if (type == 1) {
    a->value.ptr = ((void *)0);
    a->value.boolean = value ? 255 : 0;
  } else
    if (type == 5) {
      a->value.ptr = ((void *)0);
    } else {
      a->value.ptr = value;
    }
}

c_fn int ASN1_TYPE_set1(ASN1_TYPE * a, int type, const void * value) {
  if (!value || (type == 1) || (type == 5)) {
    void * p = (type == 5) ? ((void *)0) : (void *)value;
    ASN1_TYPE_set(a, type, p);
  } else
    if (type == 6) {
      ASN1_OBJECT * odup;
      odup = OBJ_dup(value);
      if (!odup)
        return 0;
      ASN1_TYPE_set(a, type, odup);
    } else {
      ASN1_STRING * sdup;
      sdup = ASN1_STRING_dup(value);
      if (!sdup)
        return 0;
      ASN1_TYPE_set(a, type, sdup);
    }
  return 1;
}

c_fn int ASN1_TYPE_cmp(const ASN1_TYPE * a, const ASN1_TYPE * b) {
  int result = -1;
  if (!a || !b || a->type != b->type)
    return -1;
  switch (a->type) {
  case 6:
    result = OBJ_cmp(a->value.object, b->value.object);
  break;
  case 1:
    result = a->value.boolean - b->value.boolean;
  break;
  case 5:
    result = 0;
  break;
  case 2:
  case 10:
  case 3:
  case 4:
  case 16:
  case 17:
  case 18:
  case 19:
  case 20:
  case 21:
  case 22:
  case 23:
  case 24:
  case 25:
  case 26:
  case 27:
  case 28:
  case 30:
  case 12:
  case -3:
  default:
    result = ASN1_STRING_cmp((ASN1_STRING *)a->value.ptr, (ASN1_STRING *)b->value.ptr);
  break;
  }
  return result;
}

c_fn ASN1_TYPE * ASN1_TYPE_pack_sequence(const ASN1_ITEM * it, void * s, ASN1_TYPE * * t) {
  ASN1_OCTET_STRING * oct;
  ASN1_TYPE * rt;
  oct = ASN1_item_pack(s, it, ((void *)0));
  if (oct == ((void *)0))
    return ((void *)0);
  if (t && *t) {
    rt = *t;
  } else {
    rt = ASN1_TYPE_new();
    if (rt == ((void *)0)) {
      ASN1_OCTET_STRING_free(oct);
      return ((void *)0);
    }
    if (t)
      *t = rt;
  }
  ASN1_TYPE_set(rt, 16, oct);
  return rt;
}

c_fn void * ASN1_TYPE_unpack_sequence(const ASN1_ITEM * it, const ASN1_TYPE * t) {
  if (t == ((void *)0) || t->type != 16 || t->value.sequence == ((void *)0))
    return ((void *)0);
  return ASN1_item_unpack(t->value.sequence, it);
}

c_tu_end sourceTU

end OpenSSL.CryptoAsn1.AType
