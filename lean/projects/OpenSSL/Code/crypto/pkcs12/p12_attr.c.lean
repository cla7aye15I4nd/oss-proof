import C99.DSL

set_option maxRecDepth 2000000
set_option maxHeartbeats 0

namespace OpenSSL.CryptoPkcs12.P12Attr

open C99

c_tu_begin sourceTU "crypto/pkcs12/p12_attr.c"

c_fwd struct stack_st;

c_typedef struct stack_st OPENSSL_STACK;

c_typedef void (*OPENSSL_sk_freefunc)(void *);

c_proto void OPENSSL_sk_free(OPENSSL_STACK * arg0);

c_proto void OPENSSL_sk_pop_free(OPENSSL_STACK * st, OPENSSL_sk_freefunc func);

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

c_fwd struct pkcs8_priv_key_info_st;

c_typedef struct pkcs8_priv_key_info_st PKCS8_PRIV_KEY_INFO;

c_fwd struct ASN1_VALUE_st;

c_typedef struct ASN1_VALUE_st ASN1_VALUE;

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

c_fwd struct X509_sig_st;

c_typedef struct X509_sig_st X509_SIG;

c_fwd struct x509_attributes_st;

c_typedef struct x509_attributes_st X509_ATTRIBUTE;

c_fwd struct stack_st_X509_ATTRIBUTE;

c_pp "__attribute__((unused))"
c_fn static inline OPENSSL_STACK * ossl_check_X509_ATTRIBUTE_sk_type(struct stack_st_X509_ATTRIBUTE * sk) {
  return (OPENSSL_STACK *)sk;
}

c_typedef void (*sk_X509_ATTRIBUTE_freefunc)(X509_ATTRIBUTE *);

c_pp "__attribute__((unused))"
c_fn static inline OPENSSL_sk_freefunc ossl_check_X509_ATTRIBUTE_freefunc_type(sk_X509_ATTRIBUTE_freefunc fr) {
  return (OPENSSL_sk_freefunc)fr;
}

c_proto extern void X509_ATTRIBUTE_free(X509_ATTRIBUTE * a);

c_proto int X509at_get_attr_by_NID(const struct stack_st_X509_ATTRIBUTE * x, int nid, int lastpos);

c_proto X509_ATTRIBUTE * X509at_get_attr(const struct stack_st_X509_ATTRIBUTE * x, int loc);

c_proto struct stack_st_X509_ATTRIBUTE * X509at_add1_attr_by_NID(struct stack_st_X509_ATTRIBUTE * * x, int nid, int type, const unsigned char * bytes, int len);

c_proto struct stack_st_X509_ATTRIBUTE * X509at_add1_attr_by_txt(struct stack_st_X509_ATTRIBUTE * * x, const char * attrname, int type, const unsigned char * bytes, int len);

c_proto const ASN1_TYPE * X509_ATTRIBUTE_get0_type(const X509_ATTRIBUTE * attr, int idx);

c_proto int PKCS8_pkey_add1_attr_by_NID(PKCS8_PRIV_KEY_INFO * p8, int nid, int type, const unsigned char * bytes, int len);

c_fwd struct PKCS12_SAFEBAG_st;

c_typedef struct PKCS12_SAFEBAG_st PKCS12_SAFEBAG;

c_fwd struct stack_st_PKCS12_SAFEBAG;

c_proto const ASN1_TYPE * PKCS12_SAFEBAG_get0_attr(const PKCS12_SAFEBAG * bag, int attr_nid);

c_proto char * OPENSSL_uni2utf8(const unsigned char * uni, int unilen);

c_fwd struct pkcs12_bag_st;

c_struct PKCS12_SAFEBAG_st {
  ASN1_OBJECT * type;
  union {
    struct pkcs12_bag_st * bag;
    struct pkcs8_priv_key_info_st * keybag;
    X509_SIG * shkeybag;
    struct stack_st_PKCS12_SAFEBAG * safes;
    ASN1_TYPE * other;
  } value;
  struct stack_st_X509_ATTRIBUTE * attrib;
};

c_struct pkcs12_bag_st {
  ASN1_OBJECT * type;
  union {
    ASN1_OCTET_STRING * x509cert;
    ASN1_OCTET_STRING * x509crl;
    ASN1_OCTET_STRING * octet;
    ASN1_IA5STRING * sdsicert;
    ASN1_TYPE * other;
  } value;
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

c_fn int PKCS12_add_localkeyid(PKCS12_SAFEBAG * bag, const unsigned char * name, int namelen) {
  if (X509at_add1_attr_by_NID(&bag->attrib, 157, 4, name, namelen) != ((void *)0))
    return 1;
  else
    return 0;
}

c_fn int PKCS8_add_keyusage(PKCS8_PRIV_KEY_INFO * p8, int usage) {
  unsigned char us_val = (unsigned char)usage;
  return PKCS8_pkey_add1_attr_by_NID(p8, 83, 3, &us_val, 1);
}

c_fn int PKCS12_add_friendlyname_asc(PKCS12_SAFEBAG * bag, const char * name, int namelen) {
  if (X509at_add1_attr_by_NID(&bag->attrib, 156, (4096 | 1), (unsigned char *)name, namelen) != ((void *)0))
    return 1;
  else
    return 0;
}

c_fn int PKCS12_add_friendlyname_utf8(PKCS12_SAFEBAG * bag, const char * name, int namelen) {
  if (X509at_add1_attr_by_NID(&bag->attrib, 156, (4096), (unsigned char *)name, namelen) != ((void *)0))
    return 1;
  else
    return 0;
}

c_fn int PKCS12_add_friendlyname_uni(PKCS12_SAFEBAG * bag, const unsigned char * name, int namelen) {
  if (X509at_add1_attr_by_NID(&bag->attrib, 156, (4096 | 2), name, namelen) != ((void *)0))
    return 1;
  else
    return 0;
}

c_fn int PKCS12_add_CSPName_asc(PKCS12_SAFEBAG * bag, const char * name, int namelen) {
  if (X509at_add1_attr_by_NID(&bag->attrib, 417, (4096 | 1), (unsigned char *)name, namelen) != ((void *)0))
    return 1;
  else
    return 0;
}

c_fn int PKCS12_add1_attr_by_NID(PKCS12_SAFEBAG * bag, int nid, int type, const unsigned char * bytes, int len) {
  if (X509at_add1_attr_by_NID(&bag->attrib, nid, type, bytes, len) != ((void *)0))
    return 1;
  else
    return 0;
}

c_fn int PKCS12_add1_attr_by_txt(PKCS12_SAFEBAG * bag, const char * attrname, int type, const unsigned char * bytes, int len) {
  if (X509at_add1_attr_by_txt(&bag->attrib, attrname, type, bytes, len) != ((void *)0))
    return 1;
  else
    return 0;
}

c_fn const ASN1_TYPE * PKCS12_get_attr_gen(const struct stack_st_X509_ATTRIBUTE * attrs, int attr_nid) {
  int i = X509at_get_attr_by_NID(attrs, attr_nid, -1);
  if (i < 0)
    return ((void *)0);
  return X509_ATTRIBUTE_get0_type(X509at_get_attr(attrs, i), 0);
}

c_fn char * PKCS12_get_friendlyname(PKCS12_SAFEBAG * bag) {
  const ASN1_TYPE * atype;
  if ((atype = PKCS12_SAFEBAG_get0_attr(bag, 156)) == ((void *)0))
    return ((void *)0);
  if (atype->type != 30)
    return ((void *)0);
  return OPENSSL_uni2utf8(atype->value.bmpstring->data, atype->value.bmpstring->length);
}

c_fn const struct stack_st_X509_ATTRIBUTE * PKCS12_SAFEBAG_get0_attrs(const PKCS12_SAFEBAG * bag) {
  return bag->attrib;
}

c_fn void PKCS12_SAFEBAG_set0_attrs(PKCS12_SAFEBAG * bag, struct stack_st_X509_ATTRIBUTE * attrs) {
  if (bag->attrib != attrs)
    OPENSSL_sk_pop_free(ossl_check_X509_ATTRIBUTE_sk_type(bag->attrib), ossl_check_X509_ATTRIBUTE_freefunc_type(X509_ATTRIBUTE_free));
  bag->attrib = attrs;
}

c_tu_end sourceTU

end OpenSSL.CryptoPkcs12.P12Attr
