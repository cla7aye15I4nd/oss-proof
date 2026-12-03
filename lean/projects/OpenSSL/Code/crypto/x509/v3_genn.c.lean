import C99.DSL

set_option maxRecDepth 2000000
set_option maxHeartbeats 0

namespace OpenSSL.CryptoX509.V3Genn

open C99

c_tu_begin sourceTU "crypto/x509/v3_genn.c"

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

c_fwd struct X509_name_st;

c_typedef struct X509_name_st X509_NAME;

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

c_proto extern void ASN1_TYPE_free(ASN1_TYPE * a);

c_proto extern const ASN1_ITEM * ASN1_ANY_it(void);

c_proto int ASN1_TYPE_cmp(const ASN1_TYPE * a, const ASN1_TYPE * b);

c_proto void ASN1_OBJECT_free(ASN1_OBJECT * a);

c_proto extern const ASN1_ITEM * ASN1_OBJECT_it(void);

c_proto void ASN1_STRING_free(ASN1_STRING * a);

c_proto int ASN1_STRING_cmp(const ASN1_STRING * a, const ASN1_STRING * b);

c_proto extern void ASN1_OCTET_STRING_free(ASN1_OCTET_STRING * a);

c_proto extern const ASN1_ITEM * ASN1_OCTET_STRING_it(void);

c_proto int ASN1_OCTET_STRING_cmp(const ASN1_OCTET_STRING * a, const ASN1_OCTET_STRING * b);

c_proto extern const ASN1_ITEM * DIRECTORYSTRING_it(void);

c_proto extern void ASN1_IA5STRING_free(ASN1_IA5STRING * a);

c_proto extern const ASN1_ITEM * ASN1_IA5STRING_it(void);

c_proto void * ASN1_item_dup(const ASN1_ITEM * it, const void * x);

c_proto ASN1_VALUE * ASN1_item_new(const ASN1_ITEM * it);

c_proto void ASN1_item_free(ASN1_VALUE * val, const ASN1_ITEM * it);

c_proto ASN1_VALUE * ASN1_item_d2i(ASN1_VALUE * * val, const unsigned char * * in, long len, const ASN1_ITEM * it);

c_proto int ASN1_item_i2d(const ASN1_VALUE * val, unsigned char * * out, const ASN1_ITEM * it);

c_proto void ERR_new(void);

c_proto void ERR_set_debug(const char * file, int line, const char * func);

c_proto void ERR_set_error(int lib, int reason, const char * fmt, ...);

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

c_proto extern const ASN1_ITEM * ASN1_SEQUENCE_it(void);

c_proto int OBJ_cmp(const ASN1_OBJECT * a, const ASN1_OBJECT * b);

c_proto extern X509_NAME * X509_NAME_new(void);

c_proto extern void X509_NAME_free(X509_NAME * a);

c_proto extern const ASN1_ITEM * X509_NAME_it(void);

c_proto int X509_NAME_set(X509_NAME * * xn, const X509_NAME * name);

c_proto int X509_NAME_cmp(const X509_NAME * a, const X509_NAME * b);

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

c_proto extern GENERAL_NAME * GENERAL_NAME_new(void);

c_proto extern void GENERAL_NAME_free(GENERAL_NAME * a);

c_proto extern const ASN1_ITEM * GENERAL_NAME_it(void);

c_proto extern const ASN1_ITEM * GENERAL_NAMES_it(void);

c_proto extern OTHERNAME * OTHERNAME_new(void);

c_proto extern void OTHERNAME_free(OTHERNAME * a);

c_proto extern const ASN1_ITEM * OTHERNAME_it(void);

c_proto extern void EDIPARTYNAME_free(EDIPARTYNAME * a);

c_proto extern const ASN1_ITEM * EDIPARTYNAME_it(void);

c_proto int OTHERNAME_cmp(OTHERNAME * a, OTHERNAME * b);

c_proto void GENERAL_NAME_set0_value(GENERAL_NAME * a, int type, void * value);

c_global static const ASN1_TEMPLATE OTHERNAME_seq_tt[2] = { { (0), (0), __builtin_offsetof(OTHERNAME, type_id), "type_id", (ASN1_OBJECT_it) }, { (((2 << 3) | (2 << 6)) | (0)), (0), __builtin_offsetof(OTHERNAME, value), "value", (ASN1_ANY_it) } };

c_fn const ASN1_ITEM * OTHERNAME_it(void) {
  static const ASN1_ITEM local_it = { 1, 16, OTHERNAME_seq_tt, (sizeof((OTHERNAME_seq_tt))) / (sizeof(ASN1_TEMPLATE)), ((void *)0), (sizeof(OTHERNAME)), "OTHERNAME" };
  return &local_it;
}

c_fn OTHERNAME * d2i_OTHERNAME(OTHERNAME * * a, const unsigned char * * in, long len) {
  return (OTHERNAME *)ASN1_item_d2i((ASN1_VALUE * *)a, in, len, (OTHERNAME_it()));
}

c_fn int i2d_OTHERNAME(const OTHERNAME * a, unsigned char * * out) {
  return ASN1_item_i2d((const ASN1_VALUE *)a, out, (OTHERNAME_it()));
}

c_fn OTHERNAME * OTHERNAME_new(void) {
  return (OTHERNAME *)ASN1_item_new((OTHERNAME_it()));
}

c_fn void OTHERNAME_free(OTHERNAME * a) {
  ASN1_item_free((ASN1_VALUE *)a, (OTHERNAME_it()));
}

c_global static const ASN1_TEMPLATE EDIPARTYNAME_seq_tt[2] = { { (((2 << 3) | (2 << 6)) | ((1))), (0), __builtin_offsetof(EDIPARTYNAME, nameAssigner), "nameAssigner", (DIRECTORYSTRING_it) }, { (((2 << 3) | (2 << 6)) | (0)), (1), __builtin_offsetof(EDIPARTYNAME, partyName), "partyName", (DIRECTORYSTRING_it) } };

c_fn const ASN1_ITEM * EDIPARTYNAME_it(void) {
  static const ASN1_ITEM local_it = { 1, 16, EDIPARTYNAME_seq_tt, (sizeof((EDIPARTYNAME_seq_tt))) / (sizeof(ASN1_TEMPLATE)), ((void *)0), (sizeof(EDIPARTYNAME)), "EDIPARTYNAME" };
  return &local_it;
}

c_fn EDIPARTYNAME * d2i_EDIPARTYNAME(EDIPARTYNAME * * a, const unsigned char * * in, long len) {
  return (EDIPARTYNAME *)ASN1_item_d2i((ASN1_VALUE * *)a, in, len, (EDIPARTYNAME_it()));
}

c_fn int i2d_EDIPARTYNAME(const EDIPARTYNAME * a, unsigned char * * out) {
  return ASN1_item_i2d((const ASN1_VALUE *)a, out, (EDIPARTYNAME_it()));
}

c_fn EDIPARTYNAME * EDIPARTYNAME_new(void) {
  return (EDIPARTYNAME *)ASN1_item_new((EDIPARTYNAME_it()));
}

c_fn void EDIPARTYNAME_free(EDIPARTYNAME * a) {
  ASN1_item_free((ASN1_VALUE *)a, (EDIPARTYNAME_it()));
}

c_global static const ASN1_TEMPLATE GENERAL_NAME_ch_tt[9] = {
  { (((1 << 3) | (2 << 6)) | (0)), (0), __builtin_offsetof(GENERAL_NAME, d.otherName), "d.otherName", (OTHERNAME_it) }, { (((1 << 3) | (2 << 6)) | (0)), (1), __builtin_offsetof(GENERAL_NAME, d.rfc822Name), "d.rfc822Name", (ASN1_IA5STRING_it) }, { (((1 << 3) | (2 << 6)) | (0)), (2), __builtin_offsetof(GENERAL_NAME, d.dNSName), "d.dNSName", (ASN1_IA5STRING_it) }, { (((1 << 3) | (2 << 6)) | (0)), (3), __builtin_offsetof(GENERAL_NAME, d.x400Address), "d.x400Address", (ASN1_SEQUENCE_it) }, { (((2 << 3) | (2 << 6)) | (0)), (4), __builtin_offsetof(GENERAL_NAME, d.directoryName), "d.directoryName", (X509_NAME_it) }, { (((1 << 3) | (2 << 6)) | (0)), (5), __builtin_offsetof(GENERAL_NAME, d.ediPartyName), "d.ediPartyName", (EDIPARTYNAME_it) }, { (((1 << 3) | (2 << 6)) | (0)), (6), __builtin_offsetof(GENERAL_NAME, d.uniformResourceIdentifier), "d.uniformResourceIdentifier", (ASN1_IA5STRING_it) }, { (((1 << 3) | (2 << 6)) | (0)), (7), __builtin_offsetof(GENERAL_NAME, d.iPAddress), "d.iPAddress", (ASN1_OCTET_STRING_it) },
  { (((1 << 3) | (2 << 6)) | (0)), (8), __builtin_offsetof(GENERAL_NAME, d.registeredID), "d.registeredID", (ASN1_OBJECT_it) }
};

c_fn const ASN1_ITEM * GENERAL_NAME_it(void) {
  static const ASN1_ITEM local_it = { 2, __builtin_offsetof(GENERAL_NAME, type), GENERAL_NAME_ch_tt, (sizeof((GENERAL_NAME_ch_tt))) / (sizeof(ASN1_TEMPLATE)), ((void *)0), (sizeof(GENERAL_NAME)), "GENERAL_NAME" };
  return &local_it;
}

c_fn GENERAL_NAME * d2i_GENERAL_NAME(GENERAL_NAME * * a, const unsigned char * * in, long len) {
  return (GENERAL_NAME *)ASN1_item_d2i((ASN1_VALUE * *)a, in, len, (GENERAL_NAME_it()));
}

c_fn int i2d_GENERAL_NAME(const GENERAL_NAME * a, unsigned char * * out) {
  return ASN1_item_i2d((const ASN1_VALUE *)a, out, (GENERAL_NAME_it()));
}

c_fn GENERAL_NAME * GENERAL_NAME_new(void) {
  return (GENERAL_NAME *)ASN1_item_new((GENERAL_NAME_it()));
}

c_fn void GENERAL_NAME_free(GENERAL_NAME * a) {
  ASN1_item_free((ASN1_VALUE *)a, (GENERAL_NAME_it()));
}

c_global static const ASN1_TEMPLATE GENERAL_NAMES_item_tt = { ((2 << 1)), (0), 0, "GeneralNames", (GENERAL_NAME_it) };

c_fn const ASN1_ITEM * GENERAL_NAMES_it(void) {
  static const ASN1_ITEM local_it = { 0, -1, &GENERAL_NAMES_item_tt, 0, ((void *)0), 0, "GENERAL_NAMES" };
  return &local_it;
}

c_fn GENERAL_NAMES * d2i_GENERAL_NAMES(GENERAL_NAMES * * a, const unsigned char * * in, long len) {
  return (GENERAL_NAMES *)ASN1_item_d2i((ASN1_VALUE * *)a, in, len, (GENERAL_NAMES_it()));
}

c_fn int i2d_GENERAL_NAMES(const GENERAL_NAMES * a, unsigned char * * out) {
  return ASN1_item_i2d((const ASN1_VALUE *)a, out, (GENERAL_NAMES_it()));
}

c_fn GENERAL_NAMES * GENERAL_NAMES_new(void) {
  return (GENERAL_NAMES *)ASN1_item_new((GENERAL_NAMES_it()));
}

c_fn void GENERAL_NAMES_free(GENERAL_NAMES * a) {
  ASN1_item_free((ASN1_VALUE *)a, (GENERAL_NAMES_it()));
}

c_fn GENERAL_NAME * GENERAL_NAME_dup(const GENERAL_NAME * x) {
  return ASN1_item_dup((GENERAL_NAME_it()), x);
}

c_fn int GENERAL_NAME_set1_X509_NAME(GENERAL_NAME * * tgt, const X509_NAME * src) {
  GENERAL_NAME * name;
  if (tgt == ((void *)0)) {
    (ERR_new(), ERR_set_debug("crypto/x509/v3_genn.c", 59, __func__), ERR_set_error)((34), (107), ((void *)0));
    return 0;
  }
  if ((name = GENERAL_NAME_new()) == ((void *)0))
    return 0;
  name->type = 4;
  if (src == ((void *)0)) {
    if ((name->d.directoryName = X509_NAME_new()) == ((void *)0))
      goto err;
  } else
    if (!X509_NAME_set(&name->d.directoryName, src)) {
      goto err;
    }
  GENERAL_NAME_free(*tgt);
  *tgt = name;
  return 1;
  err:
  GENERAL_NAME_free(name);
  return 0;
}

c_fn static int edipartyname_cmp(const EDIPARTYNAME * a, const EDIPARTYNAME * b) {
  int res;
  if (a == ((void *)0) || b == ((void *)0)) {
    return -1;
  }
  if (a->nameAssigner == ((void *)0) && b->nameAssigner != ((void *)0))
    return -1;
  if (a->nameAssigner != ((void *)0) && b->nameAssigner == ((void *)0))
    return 1;
  if (a->nameAssigner != ((void *)0)) {
    res = ASN1_STRING_cmp(a->nameAssigner, b->nameAssigner);
    if (res != 0)
      return res;
  }
  if (a->partyName == ((void *)0) || b->partyName == ((void *)0))
    return -1;
  return ASN1_STRING_cmp(a->partyName, b->partyName);
}

c_fn int GENERAL_NAME_cmp(GENERAL_NAME * a, GENERAL_NAME * b) {
  int result = -1;
  if (!a || !b || a->type != b->type)
    return -1;
  switch (a->type) {
  case 3:
    result = ASN1_STRING_cmp(a->d.x400Address, b->d.x400Address);
  break;
  case 5:
    result = edipartyname_cmp(a->d.ediPartyName, b->d.ediPartyName);
  break;
  case 0:
    result = OTHERNAME_cmp(a->d.otherName, b->d.otherName);
  break;
  case 1:
  case 2:
  case 6:
    result = ASN1_STRING_cmp(a->d.ia5, b->d.ia5);
  break;
  case 4:
    result = X509_NAME_cmp(a->d.dirn, b->d.dirn);
  break;
  case 7:
    result = ASN1_OCTET_STRING_cmp(a->d.ip, b->d.ip);
  break;
  case 8:
    result = OBJ_cmp(a->d.rid, b->d.rid);
  break;
  }
  return result;
}

c_fn int OTHERNAME_cmp(OTHERNAME * a, OTHERNAME * b) {
  int result = -1;
  if (!a || !b)
    return -1;
  if ((result = OBJ_cmp(a->type_id, b->type_id)) != 0)
    return result;
  result = ASN1_TYPE_cmp(a->value, b->value);
  return result;
}

c_fn void GENERAL_NAME_set0_value(GENERAL_NAME * a, int type, void * value) {
  if (a == ((void *)0))
    return;
  if (a->type == type && a->d.ptr == value)
    return;
  if (a->d.ptr != ((void *)0) && a->d.ptr != value) {
    switch (a->type) {
    case 3:
      ASN1_STRING_free(a->d.x400Address);
    break;
    case 5:
      EDIPARTYNAME_free(a->d.ediPartyName);
    break;
    case 0:
      OTHERNAME_free(a->d.otherName);
    break;
    case 1:
    case 2:
    case 6:
      ASN1_IA5STRING_free(a->d.ia5);
    break;
    case 4:
      X509_NAME_free(a->d.dirn);
    break;
    case 7:
      ASN1_OCTET_STRING_free(a->d.ip);
    break;
    case 8:
      ASN1_OBJECT_free(a->d.rid);
    break;
    }
    a->d.ptr = ((void *)0);
  }
  switch (type) {
  case 3:
    a->d.x400Address = value;
  break;
  case 5:
    a->d.ediPartyName = value;
  break;
  case 0:
    a->d.otherName = value;
  break;
  case 1:
  case 2:
  case 6:
    a->d.ia5 = value;
  break;
  case 4:
    a->d.dirn = value;
  break;
  case 7:
    a->d.ip = value;
  break;
  case 8:
    a->d.rid = value;
  break;
  }
  a->type = type;
}

c_fn void * GENERAL_NAME_get0_value(const GENERAL_NAME * a, int * ptype) {
  if (ptype)
    *ptype = a->type;
  switch (a->type) {
  case 3:
    return a->d.x400Address;
  case 5:
    return a->d.ediPartyName;
  case 0:
    return a->d.otherName;
  case 1:
  case 2:
  case 6:
    return a->d.ia5;
  case 4:
    return a->d.dirn;
  case 7:
    return a->d.ip;
  case 8:
    return a->d.rid;
  default:
    return ((void *)0);
  }
}

c_fn int GENERAL_NAME_set0_othername(GENERAL_NAME * gen, ASN1_OBJECT * oid, ASN1_TYPE * value) {
  OTHERNAME * oth;
  oth = OTHERNAME_new();
  if (oth == ((void *)0))
    return 0;
  ASN1_TYPE_free(oth->value);
  oth->type_id = oid;
  oth->value = value;
  GENERAL_NAME_set0_value(gen, 0, oth);
  return 1;
}

c_fn int GENERAL_NAME_get0_otherName(const GENERAL_NAME * gen, ASN1_OBJECT * * poid, ASN1_TYPE * * pvalue) {
  if (gen == ((void *)0) || gen->type != 0 || gen->d.otherName == ((void *)0))
    return 0;
  if (poid)
    *poid = gen->d.otherName->type_id;
  if (pvalue)
    *pvalue = gen->d.otherName->value;
  return 1;
}

c_tu_end sourceTU

end OpenSSL.CryptoX509.V3Genn
