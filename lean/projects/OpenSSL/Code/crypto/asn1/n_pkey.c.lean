import C99.DSL

set_option maxRecDepth 2000000
set_option maxHeartbeats 0

namespace OpenSSL.CryptoAsn1.NPkey

open C99

c_tu_begin sourceTU "crypto/asn1/n_pkey.c"

c_typedef int __int32_t;

c_typedef __int32_t int32_t;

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

c_proto extern const ASN1_ITEM * INT32_it(void);

c_struct X509_algor_st {
  ASN1_OBJECT * algorithm;
  ASN1_TYPE * parameter;
};

c_fwd struct X509_sig_st;

c_typedef struct X509_sig_st X509_SIG;

c_proto extern const ASN1_ITEM * X509_ALGOR_it(void);

c_proto extern const ASN1_ITEM * X509_SIG_it(void);

c_struct netscape_pkey_st {
  int32_t version;
  X509_ALGOR * algor;
  ASN1_OCTET_STRING * private_key;
};

c_typedef struct netscape_pkey_st NETSCAPE_PKEY;

c_struct netscape_encrypted_pkey_st {
  ASN1_OCTET_STRING * os;
  X509_SIG * enckey;
};

c_typedef struct netscape_encrypted_pkey_st NETSCAPE_ENCRYPTED_PKEY;

c_global static const ASN1_AUX NETSCAPE_ENCRYPTED_PKEY_aux = { ((void *)0), 4, 0, 0, 0, 0 };

c_global static const ASN1_TEMPLATE NETSCAPE_ENCRYPTED_PKEY_seq_tt[2] = { { (0), (0), __builtin_offsetof(NETSCAPE_ENCRYPTED_PKEY, os), "os", (ASN1_OCTET_STRING_it) }, { (0), (0), __builtin_offsetof(NETSCAPE_ENCRYPTED_PKEY, enckey), "enckey", (X509_SIG_it) } };

c_fn static const ASN1_ITEM * NETSCAPE_ENCRYPTED_PKEY_it(void) {
  static const ASN1_ITEM local_it = { 1, 16, NETSCAPE_ENCRYPTED_PKEY_seq_tt, (sizeof((NETSCAPE_ENCRYPTED_PKEY_seq_tt))) / (sizeof(ASN1_TEMPLATE)), &NETSCAPE_ENCRYPTED_PKEY_aux, (sizeof(NETSCAPE_ENCRYPTED_PKEY)), "NETSCAPE_ENCRYPTED_PKEY" };
  return &local_it;
}

c_proto extern NETSCAPE_ENCRYPTED_PKEY * NETSCAPE_ENCRYPTED_PKEY_new(void);

c_proto extern void NETSCAPE_ENCRYPTED_PKEY_free(NETSCAPE_ENCRYPTED_PKEY * a);

c_proto extern NETSCAPE_ENCRYPTED_PKEY * d2i_NETSCAPE_ENCRYPTED_PKEY(NETSCAPE_ENCRYPTED_PKEY * * a, const unsigned char * * in, long len);

c_proto extern int i2d_NETSCAPE_ENCRYPTED_PKEY(const NETSCAPE_ENCRYPTED_PKEY * a, unsigned char * * out);

c_fn NETSCAPE_ENCRYPTED_PKEY * d2i_NETSCAPE_ENCRYPTED_PKEY(NETSCAPE_ENCRYPTED_PKEY * * a, const unsigned char * * in, long len) {
  return (NETSCAPE_ENCRYPTED_PKEY *)ASN1_item_d2i((ASN1_VALUE * *)a, in, len, (NETSCAPE_ENCRYPTED_PKEY_it()));
}

c_fn int i2d_NETSCAPE_ENCRYPTED_PKEY(const NETSCAPE_ENCRYPTED_PKEY * a, unsigned char * * out) {
  return ASN1_item_i2d((const ASN1_VALUE *)a, out, (NETSCAPE_ENCRYPTED_PKEY_it()));
}

c_fn NETSCAPE_ENCRYPTED_PKEY * NETSCAPE_ENCRYPTED_PKEY_new(void) {
  return (NETSCAPE_ENCRYPTED_PKEY *)ASN1_item_new((NETSCAPE_ENCRYPTED_PKEY_it()));
}

c_fn void NETSCAPE_ENCRYPTED_PKEY_free(NETSCAPE_ENCRYPTED_PKEY * a) {
  ASN1_item_free((ASN1_VALUE *)a, (NETSCAPE_ENCRYPTED_PKEY_it()));
}

c_global static const ASN1_TEMPLATE NETSCAPE_PKEY_seq_tt[3] = { { ((1 << 12)), (0), __builtin_offsetof(NETSCAPE_PKEY, version), "version", (INT32_it) }, { (0), (0), __builtin_offsetof(NETSCAPE_PKEY, algor), "algor", (X509_ALGOR_it) }, { (0), (0), __builtin_offsetof(NETSCAPE_PKEY, private_key), "private_key", (ASN1_OCTET_STRING_it) } };

c_fn static const ASN1_ITEM * NETSCAPE_PKEY_it(void) {
  static const ASN1_ITEM local_it = { 1, 16, NETSCAPE_PKEY_seq_tt, (sizeof((NETSCAPE_PKEY_seq_tt))) / (sizeof(ASN1_TEMPLATE)), ((void *)0), (sizeof(NETSCAPE_PKEY)), "NETSCAPE_PKEY" };
  return &local_it;
}

c_proto extern NETSCAPE_PKEY * NETSCAPE_PKEY_new(void);

c_proto extern void NETSCAPE_PKEY_free(NETSCAPE_PKEY * a);

c_proto extern NETSCAPE_PKEY * d2i_NETSCAPE_PKEY(NETSCAPE_PKEY * * a, const unsigned char * * in, long len);

c_proto extern int i2d_NETSCAPE_PKEY(const NETSCAPE_PKEY * a, unsigned char * * out);

c_fn NETSCAPE_PKEY * d2i_NETSCAPE_PKEY(NETSCAPE_PKEY * * a, const unsigned char * * in, long len) {
  return (NETSCAPE_PKEY *)ASN1_item_d2i((ASN1_VALUE * *)a, in, len, (NETSCAPE_PKEY_it()));
}

c_fn int i2d_NETSCAPE_PKEY(const NETSCAPE_PKEY * a, unsigned char * * out) {
  return ASN1_item_i2d((const ASN1_VALUE *)a, out, (NETSCAPE_PKEY_it()));
}

c_fn NETSCAPE_PKEY * NETSCAPE_PKEY_new(void) {
  return (NETSCAPE_PKEY *)ASN1_item_new((NETSCAPE_PKEY_it()));
}

c_fn void NETSCAPE_PKEY_free(NETSCAPE_PKEY * a) {
  ASN1_item_free((ASN1_VALUE *)a, (NETSCAPE_PKEY_it()));
}

c_tu_end sourceTU

end OpenSSL.CryptoAsn1.NPkey
