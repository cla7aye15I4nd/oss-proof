import C99.DSL

set_option maxRecDepth 2000000
set_option maxHeartbeats 0

namespace OpenSSL.CryptoAsn1.XSpki

open C99

c_tu_begin sourceTU "crypto/asn1/x_spki.c"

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

c_fwd struct X509_pubkey_st;

c_typedef struct X509_pubkey_st X509_PUBKEY;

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

c_proto extern const ASN1_ITEM * ASN1_BIT_STRING_it(void);

c_proto extern const ASN1_ITEM * ASN1_IA5STRING_it(void);

c_proto ASN1_VALUE * ASN1_item_new(const ASN1_ITEM * it);

c_proto void ASN1_item_free(ASN1_VALUE * val, const ASN1_ITEM * it);

c_proto ASN1_VALUE * ASN1_item_d2i(ASN1_VALUE * * val, const unsigned char * * in, long len, const ASN1_ITEM * it);

c_proto int ASN1_item_i2d(const ASN1_VALUE * val, unsigned char * * out, const ASN1_ITEM * it);

c_struct X509_algor_st {
  ASN1_OBJECT * algorithm;
  ASN1_TYPE * parameter;
};

c_struct Netscape_spkac_st {
  X509_PUBKEY * pubkey;
  ASN1_IA5STRING * challenge;
};

c_typedef struct Netscape_spkac_st NETSCAPE_SPKAC;

c_struct Netscape_spki_st {
  NETSCAPE_SPKAC * spkac;
  X509_ALGOR sig_algor;
  ASN1_BIT_STRING * signature;
};

c_typedef struct Netscape_spki_st NETSCAPE_SPKI;

c_proto extern const ASN1_ITEM * X509_ALGOR_it(void);

c_proto extern const ASN1_ITEM * X509_PUBKEY_it(void);

c_proto extern const ASN1_ITEM * NETSCAPE_SPKI_it(void);

c_proto extern const ASN1_ITEM * NETSCAPE_SPKAC_it(void);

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

c_global static const ASN1_TEMPLATE NETSCAPE_SPKAC_seq_tt[2] = { { (0), (0), __builtin_offsetof(NETSCAPE_SPKAC, pubkey), "pubkey", (X509_PUBKEY_it) }, { (0), (0), __builtin_offsetof(NETSCAPE_SPKAC, challenge), "challenge", (ASN1_IA5STRING_it) } };

c_fn const ASN1_ITEM * NETSCAPE_SPKAC_it(void) {
  static const ASN1_ITEM local_it = { 1, 16, NETSCAPE_SPKAC_seq_tt, (sizeof((NETSCAPE_SPKAC_seq_tt))) / (sizeof(ASN1_TEMPLATE)), ((void *)0), (sizeof(NETSCAPE_SPKAC)), "NETSCAPE_SPKAC" };
  return &local_it;
}

c_fn NETSCAPE_SPKAC * d2i_NETSCAPE_SPKAC(NETSCAPE_SPKAC * * a, const unsigned char * * in, long len) {
  return (NETSCAPE_SPKAC *)ASN1_item_d2i((ASN1_VALUE * *)a, in, len, (NETSCAPE_SPKAC_it()));
}

c_fn int i2d_NETSCAPE_SPKAC(const NETSCAPE_SPKAC * a, unsigned char * * out) {
  return ASN1_item_i2d((const ASN1_VALUE *)a, out, (NETSCAPE_SPKAC_it()));
}

c_fn NETSCAPE_SPKAC * NETSCAPE_SPKAC_new(void) {
  return (NETSCAPE_SPKAC *)ASN1_item_new((NETSCAPE_SPKAC_it()));
}

c_fn void NETSCAPE_SPKAC_free(NETSCAPE_SPKAC * a) {
  ASN1_item_free((ASN1_VALUE *)a, (NETSCAPE_SPKAC_it()));
}

c_global static const ASN1_TEMPLATE NETSCAPE_SPKI_seq_tt[3] = { { (0), (0), __builtin_offsetof(NETSCAPE_SPKI, spkac), "spkac", (NETSCAPE_SPKAC_it) }, { ((1 << 12)), (0), __builtin_offsetof(NETSCAPE_SPKI, sig_algor), "sig_algor", (X509_ALGOR_it) }, { (0), (0), __builtin_offsetof(NETSCAPE_SPKI, signature), "signature", (ASN1_BIT_STRING_it) } };

c_fn const ASN1_ITEM * NETSCAPE_SPKI_it(void) {
  static const ASN1_ITEM local_it = { 1, 16, NETSCAPE_SPKI_seq_tt, (sizeof((NETSCAPE_SPKI_seq_tt))) / (sizeof(ASN1_TEMPLATE)), ((void *)0), (sizeof(NETSCAPE_SPKI)), "NETSCAPE_SPKI" };
  return &local_it;
}

c_fn NETSCAPE_SPKI * d2i_NETSCAPE_SPKI(NETSCAPE_SPKI * * a, const unsigned char * * in, long len) {
  return (NETSCAPE_SPKI *)ASN1_item_d2i((ASN1_VALUE * *)a, in, len, (NETSCAPE_SPKI_it()));
}

c_fn int i2d_NETSCAPE_SPKI(const NETSCAPE_SPKI * a, unsigned char * * out) {
  return ASN1_item_i2d((const ASN1_VALUE *)a, out, (NETSCAPE_SPKI_it()));
}

c_fn NETSCAPE_SPKI * NETSCAPE_SPKI_new(void) {
  return (NETSCAPE_SPKI *)ASN1_item_new((NETSCAPE_SPKI_it()));
}

c_fn void NETSCAPE_SPKI_free(NETSCAPE_SPKI * a) {
  ASN1_item_free((ASN1_VALUE *)a, (NETSCAPE_SPKI_it()));
}

c_tu_end sourceTU

end OpenSSL.CryptoAsn1.XSpki
