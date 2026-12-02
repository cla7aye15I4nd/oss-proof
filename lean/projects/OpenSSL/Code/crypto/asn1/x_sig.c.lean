import C99.DSL

set_option maxRecDepth 2000000
set_option maxHeartbeats 0

namespace OpenSSL.CryptoAsn1.XSig

open C99

c_tu_begin sourceTU "crypto/asn1/x_sig.c"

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

c_struct X509_algor_st {
  ASN1_OBJECT * algorithm;
  ASN1_TYPE * parameter;
};

c_fwd struct X509_sig_st;

c_typedef struct X509_sig_st X509_SIG;

c_proto extern const ASN1_ITEM * X509_ALGOR_it(void);

c_proto extern const ASN1_ITEM * X509_SIG_it(void);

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

c_struct X509_sig_st {
  X509_ALGOR * algor;
  ASN1_OCTET_STRING * digest;
};

c_global static const ASN1_TEMPLATE X509_SIG_seq_tt[2] = { { (0), (0), __builtin_offsetof(X509_SIG, algor), "algor", (X509_ALGOR_it) }, { (0), (0), __builtin_offsetof(X509_SIG, digest), "digest", (ASN1_OCTET_STRING_it) } };

c_fn const ASN1_ITEM * X509_SIG_it(void) {
  static const ASN1_ITEM local_it = { 1, 16, X509_SIG_seq_tt, (sizeof((X509_SIG_seq_tt))) / (sizeof(ASN1_TEMPLATE)), ((void *)0), (sizeof(X509_SIG)), "X509_SIG" };
  return &local_it;
}

c_fn X509_SIG * d2i_X509_SIG(X509_SIG * * a, const unsigned char * * in, long len) {
  return (X509_SIG *)ASN1_item_d2i((ASN1_VALUE * *)a, in, len, (X509_SIG_it()));
}

c_fn int i2d_X509_SIG(const X509_SIG * a, unsigned char * * out) {
  return ASN1_item_i2d((const ASN1_VALUE *)a, out, (X509_SIG_it()));
}

c_fn X509_SIG * X509_SIG_new(void) {
  return (X509_SIG *)ASN1_item_new((X509_SIG_it()));
}

c_fn void X509_SIG_free(X509_SIG * a) {
  ASN1_item_free((ASN1_VALUE *)a, (X509_SIG_it()));
}

c_fn void X509_SIG_get0(const X509_SIG * sig, const X509_ALGOR * * palg, const ASN1_OCTET_STRING * * pdigest) {
  if (palg)
    *palg = sig->algor;
  if (pdigest)
    *pdigest = sig->digest;
}

c_fn void X509_SIG_getm(X509_SIG * sig, X509_ALGOR * * palg, ASN1_OCTET_STRING * * pdigest) {
  if (palg)
    *palg = sig->algor;
  if (pdigest)
    *pdigest = sig->digest;
}

c_tu_end sourceTU

end OpenSSL.CryptoAsn1.XSig
