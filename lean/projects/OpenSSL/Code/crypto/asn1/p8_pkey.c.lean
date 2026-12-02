import C99.DSL

set_option maxRecDepth 2000000
set_option maxHeartbeats 0

namespace OpenSSL.CryptoAsn1.P8Pkey

open C99

c_tu_begin sourceTU "crypto/asn1/p8_pkey.c"


c_typedef unsigned long size_t;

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

c_fwd struct pkcs8_priv_key_info_st;

c_typedef struct pkcs8_priv_key_info_st PKCS8_PRIV_KEY_INFO;

c_proto void OPENSSL_cleanse(void * ptr, size_t len);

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

c_proto void ASN1_STRING_set0(ASN1_STRING * str, void * data, int len);

c_proto size_t ASN1_STRING_get_length(const ASN1_STRING * x);

c_proto const unsigned char * ASN1_STRING_get0_data(const ASN1_STRING * x);

c_proto extern const ASN1_ITEM * ASN1_BIT_STRING_it(void);

c_proto extern const ASN1_ITEM * ASN1_INTEGER_it(void);

c_proto extern const ASN1_ITEM * ASN1_OCTET_STRING_it(void);

c_proto int ASN1_INTEGER_set(ASN1_INTEGER * a, long v);

c_proto long ASN1_INTEGER_get(const ASN1_INTEGER * a);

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

c_typedef_fn int ASN1_aux_cb(int, ASN1_VALUE * *, const ASN1_ITEM *, void *);

c_typedef_fn int ASN1_aux_const_cb(int, const ASN1_VALUE * *, const ASN1_ITEM *, void *);

c_struct ASN1_AUX_st {
  void * app_data;
  int flags;
  int ref_offset;
  int ref_lock;
  ASN1_aux_cb * asn1_cb;
  int enc_offset;
  ASN1_aux_const_cb * asn1_const_cb;
};

c_typedef struct ASN1_AUX_st ASN1_AUX;

c_struct X509_algor_st {
  ASN1_OBJECT * algorithm;
  ASN1_TYPE * parameter;
};

c_fwd struct x509_attributes_st;

c_typedef struct x509_attributes_st X509_ATTRIBUTE;

c_fwd struct stack_st_X509_ATTRIBUTE;

c_proto int X509_ALGOR_set0(X509_ALGOR * alg, ASN1_OBJECT * aobj, int ptype, void * pval);

c_proto extern const ASN1_ITEM * X509_ALGOR_it(void);

c_proto extern const ASN1_ITEM * X509_ATTRIBUTE_it(void);

c_proto struct stack_st_X509_ATTRIBUTE * X509at_add1_attr(struct stack_st_X509_ATTRIBUTE * * x, X509_ATTRIBUTE * attr);

c_proto struct stack_st_X509_ATTRIBUTE * X509at_add1_attr_by_OBJ(struct stack_st_X509_ATTRIBUTE * * x, const ASN1_OBJECT * obj, int type, const unsigned char * bytes, int len);

c_proto struct stack_st_X509_ATTRIBUTE * X509at_add1_attr_by_NID(struct stack_st_X509_ATTRIBUTE * * x, int nid, int type, const unsigned char * bytes, int len);

c_proto extern const ASN1_ITEM * PKCS8_PRIV_KEY_INFO_it(void);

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

c_struct pkcs8_priv_key_info_st {
  ASN1_INTEGER * version;
  X509_ALGOR * pkeyalg;
  ASN1_OCTET_STRING * pkey;
  struct stack_st_X509_ATTRIBUTE * attributes;
  ASN1_OCTET_STRING * kpub;
};

c_fn static int pkey_cb(int operation, ASN1_VALUE * * pval, const ASN1_ITEM * it, void * exarg) {
  PKCS8_PRIV_KEY_INFO * key;
  int version;
  switch (operation) {
  case 2:
    key = (PKCS8_PRIV_KEY_INFO *)*pval;
  if (key->pkey)
    OPENSSL_cleanse(key->pkey->data, key->pkey->length);
  break;
  case 5:
    key = (PKCS8_PRIV_KEY_INFO *)*pval;
  version = ASN1_INTEGER_get(key->version);
  if (version < 0 || version > 1)
    return 0;
  if (version == 0 && key->kpub != ((void *)0))
    return 0;
  break;
  }
  return 1;
}

c_global static const ASN1_AUX PKCS8_PRIV_KEY_INFO_aux = { ((void *)0), 0, 0, 0, pkey_cb, 0, ((void *)0) };

c_global static const ASN1_TEMPLATE PKCS8_PRIV_KEY_INFO_seq_tt[5] = { { (0), (0), __builtin_offsetof(PKCS8_PRIV_KEY_INFO, version), "version", (ASN1_INTEGER_it) }, { (0), (0), __builtin_offsetof(PKCS8_PRIV_KEY_INFO, pkeyalg), "pkeyalg", (X509_ALGOR_it) }, { (0), (0), __builtin_offsetof(PKCS8_PRIV_KEY_INFO, pkey), "pkey", (ASN1_OCTET_STRING_it) }, { (((1 << 3) | (2 << 6)) | ((1 << 1) | (1))), (0), __builtin_offsetof(PKCS8_PRIV_KEY_INFO, attributes), "attributes", (X509_ATTRIBUTE_it) }, { (((1 << 3) | (2 << 6)) | ((1))), (1), __builtin_offsetof(PKCS8_PRIV_KEY_INFO, kpub), "kpub", (ASN1_BIT_STRING_it) } };

c_fn const ASN1_ITEM * PKCS8_PRIV_KEY_INFO_it(void) {
  static const ASN1_ITEM local_it = { 1, 16, PKCS8_PRIV_KEY_INFO_seq_tt, (sizeof((PKCS8_PRIV_KEY_INFO_seq_tt))) / (sizeof(ASN1_TEMPLATE)), &PKCS8_PRIV_KEY_INFO_aux, (sizeof(PKCS8_PRIV_KEY_INFO)), "PKCS8_PRIV_KEY_INFO" };
  return &local_it;
}

c_fn PKCS8_PRIV_KEY_INFO * d2i_PKCS8_PRIV_KEY_INFO(PKCS8_PRIV_KEY_INFO * * a, const unsigned char * * in, long len) {
  return (PKCS8_PRIV_KEY_INFO *)ASN1_item_d2i((ASN1_VALUE * *)a, in, len, (PKCS8_PRIV_KEY_INFO_it()));
}

c_fn int i2d_PKCS8_PRIV_KEY_INFO(const PKCS8_PRIV_KEY_INFO * a, unsigned char * * out) {
  return ASN1_item_i2d((const ASN1_VALUE *)a, out, (PKCS8_PRIV_KEY_INFO_it()));
}

c_fn PKCS8_PRIV_KEY_INFO * PKCS8_PRIV_KEY_INFO_new(void) {
  return (PKCS8_PRIV_KEY_INFO *)ASN1_item_new((PKCS8_PRIV_KEY_INFO_it()));
}

c_fn void PKCS8_PRIV_KEY_INFO_free(PKCS8_PRIV_KEY_INFO * a) {
  ASN1_item_free((ASN1_VALUE *)a, (PKCS8_PRIV_KEY_INFO_it()));
}

c_fn int PKCS8_pkey_set0(PKCS8_PRIV_KEY_INFO * priv, ASN1_OBJECT * aobj, int version, int ptype, void * pval, unsigned char * penc, int penclen) {
  if (version >= 0) {
    if (version > 1)
      return 0;
    if (!ASN1_INTEGER_set(priv->version, version))
      return 0;
  }
  if (!X509_ALGOR_set0(priv->pkeyalg, aobj, ptype, pval))
    return 0;
  if (penc)
    ASN1_STRING_set0(priv->pkey, penc, penclen);
  return 1;
}

c_fn int PKCS8_pkey_get0(const ASN1_OBJECT * * ppkalg, const unsigned char * * pk, int * ppklen, const X509_ALGOR * * pa, const PKCS8_PRIV_KEY_INFO * p8) {
  if (ASN1_STRING_get_length(p8->pkey) > 2147483647)
    return 0;
  if (ppkalg)
    *ppkalg = p8->pkeyalg->algorithm;
  if (pk) {
    *pk = ASN1_STRING_get0_data(p8->pkey);
    *ppklen = (int)ASN1_STRING_get_length(p8->pkey);
  }
  if (pa)
    *pa = p8->pkeyalg;
  return 1;
}

c_fn const struct stack_st_X509_ATTRIBUTE * PKCS8_pkey_get0_attrs(const PKCS8_PRIV_KEY_INFO * p8) {
  return p8->attributes;
}

c_fn int PKCS8_pkey_add1_attr_by_NID(PKCS8_PRIV_KEY_INFO * p8, int nid, int type, const unsigned char * bytes, int len) {
  if (X509at_add1_attr_by_NID(&p8->attributes, nid, type, bytes, len) != ((void *)0))
    return 1;
  return 0;
}

c_fn int PKCS8_pkey_add1_attr_by_OBJ(PKCS8_PRIV_KEY_INFO * p8, const ASN1_OBJECT * obj, int type, const unsigned char * bytes, int len) {
  return (X509at_add1_attr_by_OBJ(&p8->attributes, obj, type, bytes, len) != ((void *)0));
}

c_fn int PKCS8_pkey_add1_attr(PKCS8_PRIV_KEY_INFO * p8, X509_ATTRIBUTE * attr) {
  return (X509at_add1_attr(&p8->attributes, attr) != ((void *)0));
}

c_tu_end sourceTU

end OpenSSL.CryptoAsn1.P8Pkey
