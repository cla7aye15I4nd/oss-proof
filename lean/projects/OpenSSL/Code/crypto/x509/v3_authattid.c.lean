import C99.DSL

set_option maxRecDepth 2000000
set_option maxHeartbeats 0

namespace OpenSSL.CryptoX509.V3Authattid

open C99

c_tu_begin sourceTU "crypto/x509/v3_authattid.c"

c_fwd struct stack_st;

c_typedef struct stack_st OPENSSL_STACK;

c_proto int OPENSSL_sk_num(const OPENSSL_STACK * arg0);

c_proto void * OPENSSL_sk_value(const OPENSSL_STACK * arg0, int arg1);

c_fwd struct asn1_string_st;

c_typedef struct asn1_string_st ASN1_INTEGER;

c_typedef struct asn1_string_st ASN1_BIT_STRING;

c_typedef struct asn1_string_st ASN1_STRING;

c_fwd struct ASN1_ITEM_st;

c_typedef struct ASN1_ITEM_st ASN1_ITEM;

c_fwd struct bio_st;

c_typedef struct bio_st BIO;

c_fwd struct evp_pkey_st;

c_typedef struct evp_pkey_st EVP_PKEY;

c_fwd struct x509_st;

c_typedef struct x509_st X509;

c_fwd struct X509_crl_st;

c_typedef struct X509_crl_st X509_CRL;

c_proto int BIO_puts(BIO * bp, const char * buf);

c_proto int BIO_printf(BIO * bio, const char * format, ...);

c_fwd struct ASN1_TEMPLATE_st;

c_typedef struct ASN1_TEMPLATE_st ASN1_TEMPLATE;

c_fwd struct ASN1_VALUE_st;

c_typedef struct ASN1_VALUE_st ASN1_VALUE;

c_typedef_fn const ASN1_ITEM * ASN1_ITEM_EXP(void);

c_proto int i2a_ASN1_INTEGER(BIO * bp, const ASN1_INTEGER * a);

c_proto int i2a_ASN1_STRING(BIO * bp, const ASN1_STRING * a, int type);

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

c_fwd struct X509_req_st;

c_typedef struct X509_req_st X509_REQ;

c_fwd struct stack_st_CONF_VALUE;

c_typedef void * (*X509V3_EXT_NEW)(void);

c_typedef void (*X509V3_EXT_FREE)(void *);

c_typedef void * (*X509V3_EXT_D2I)(void *, const unsigned char * *, long);

c_typedef int (*X509V3_EXT_I2D)(const void *, unsigned char * *);

c_fwd struct v3_ext_method;

c_typedef struct stack_st_CONF_VALUE * (*X509V3_EXT_I2V)(const struct v3_ext_method *, void *, struct stack_st_CONF_VALUE *);

c_fwd struct v3_ext_ctx;

c_typedef void * (*X509V3_EXT_V2I)(const struct v3_ext_method *, struct v3_ext_ctx *, struct stack_st_CONF_VALUE *);

c_typedef char * (*X509V3_EXT_I2S)(const struct v3_ext_method *, void *);

c_typedef void * (*X509V3_EXT_S2I)(const struct v3_ext_method *, struct v3_ext_ctx *, const char *);

c_typedef int (*X509V3_EXT_I2R)(const struct v3_ext_method *, void *, BIO *, int);

c_typedef void * (*X509V3_EXT_R2I)(const struct v3_ext_method *, struct v3_ext_ctx *, const char *);

c_struct v3_ext_method {
  int ext_nid;
  int ext_flags;
  ASN1_ITEM_EXP * it;
  X509V3_EXT_NEW ext_new;
  X509V3_EXT_FREE ext_free;
  X509V3_EXT_D2I d2i;
  X509V3_EXT_I2D i2d;
  X509V3_EXT_I2S i2s;
  X509V3_EXT_S2I s2i;
  X509V3_EXT_I2V i2v;
  X509V3_EXT_V2I v2i;
  X509V3_EXT_I2R i2r;
  X509V3_EXT_R2I r2i;
  void * usr_data;
};

c_struct X509V3_CONF_METHOD_st {
  char * (*get_string)(void *, const char *, const char *);
  struct stack_st_CONF_VALUE * (*get_section)(void *, const char *);
  void (*free_string)(void *, char *);
  void (*free_section)(void *, struct stack_st_CONF_VALUE *);
};

c_typedef struct X509V3_CONF_METHOD_st X509V3_CONF_METHOD;

c_struct v3_ext_ctx {
  int flags;
  X509 * issuer_cert;
  X509 * subject_cert;
  X509_REQ * subject_req;
  X509_CRL * crl;
  X509V3_CONF_METHOD * db_meth;
  void * db;
  EVP_PKEY * issuer_pkey;
};

c_typedef struct v3_ext_method X509V3_EXT_METHOD;

c_fwd struct stack_st_GENERAL_NAME;

c_typedef struct stack_st_GENERAL_NAME GENERAL_NAMES;

c_proto int OSSL_GENERAL_NAMES_print(BIO * out, GENERAL_NAMES * gens, int indent);

c_fwd struct ossl_issuer_serial_st;

c_typedef struct ossl_issuer_serial_st OSSL_ISSUER_SERIAL;

c_fwd struct stack_st_OSSL_ISSUER_SERIAL;

c_typedef struct stack_st_OSSL_ISSUER_SERIAL OSSL_AUTHORITY_ATTRIBUTE_ID_SYNTAX;

c_proto extern const ASN1_ITEM * OSSL_AUTHORITY_ATTRIBUTE_ID_SYNTAX_it(void);

c_pp "__attribute__((unused))"
c_fn static inline const OPENSSL_STACK * ossl_check_const_OSSL_ISSUER_SERIAL_sk_type(const struct stack_st_OSSL_ISSUER_SERIAL * sk) {
  return (const OPENSSL_STACK *)sk;
}

c_struct asn1_string_st {
  int length;
  int type;
  unsigned char * data;
  long flags;
};

c_struct ossl_issuer_serial_st {
  struct stack_st_GENERAL_NAME * issuer;
  ASN1_INTEGER serial;
  ASN1_BIT_STRING * issuerUID;
};

c_proto extern const ASN1_ITEM * OSSL_ISSUER_SERIAL_it(void);

c_global static const ASN1_TEMPLATE OSSL_AUTHORITY_ATTRIBUTE_ID_SYNTAX_item_tt = { ((2 << 1)), (0), 0, "OSSL_AUTHORITY_ATTRIBUTE_ID_SYNTAX", (OSSL_ISSUER_SERIAL_it) };

c_fn const ASN1_ITEM * OSSL_AUTHORITY_ATTRIBUTE_ID_SYNTAX_it(void) {
  static const ASN1_ITEM local_it = { 0, -1, &OSSL_AUTHORITY_ATTRIBUTE_ID_SYNTAX_item_tt, 0, ((void *)0), 0, "OSSL_AUTHORITY_ATTRIBUTE_ID_SYNTAX" };
  return &local_it;
}

c_fn OSSL_AUTHORITY_ATTRIBUTE_ID_SYNTAX * d2i_OSSL_AUTHORITY_ATTRIBUTE_ID_SYNTAX(OSSL_AUTHORITY_ATTRIBUTE_ID_SYNTAX * * a, const unsigned char * * in, long len) {
  return (OSSL_AUTHORITY_ATTRIBUTE_ID_SYNTAX *)ASN1_item_d2i((ASN1_VALUE * *)a, in, len, (OSSL_AUTHORITY_ATTRIBUTE_ID_SYNTAX_it()));
}

c_fn int i2d_OSSL_AUTHORITY_ATTRIBUTE_ID_SYNTAX(const OSSL_AUTHORITY_ATTRIBUTE_ID_SYNTAX * a, unsigned char * * out) {
  return ASN1_item_i2d((const ASN1_VALUE *)a, out, (OSSL_AUTHORITY_ATTRIBUTE_ID_SYNTAX_it()));
}

c_fn OSSL_AUTHORITY_ATTRIBUTE_ID_SYNTAX * OSSL_AUTHORITY_ATTRIBUTE_ID_SYNTAX_new(void) {
  return (OSSL_AUTHORITY_ATTRIBUTE_ID_SYNTAX *)ASN1_item_new((OSSL_AUTHORITY_ATTRIBUTE_ID_SYNTAX_it()));
}

c_fn void OSSL_AUTHORITY_ATTRIBUTE_ID_SYNTAX_free(OSSL_AUTHORITY_ATTRIBUTE_ID_SYNTAX * a) {
  ASN1_item_free((ASN1_VALUE *)a, (OSSL_AUTHORITY_ATTRIBUTE_ID_SYNTAX_it()));
}

c_fn static int i2r_ISSUER_SERIAL(X509V3_EXT_METHOD * method, OSSL_ISSUER_SERIAL * iss, BIO * out, int indent) {
  if (iss->issuer != ((void *)0)) {
    BIO_printf(out, "%*sIssuer Names:\x0a", indent, "");
    OSSL_GENERAL_NAMES_print(out, iss->issuer, indent);
    BIO_puts(out, "\x0a");
  } else {
    BIO_printf(out, "%*sIssuer Names: <none>\x0a", indent, "");
  }
  BIO_printf(out, "%*sIssuer Serial: ", indent, "");
  if (i2a_ASN1_INTEGER(out, &(iss->serial)) <= 0)
    return 0;
  BIO_puts(out, "\x0a");
  if (iss->issuerUID != ((void *)0)) {
    BIO_printf(out, "%*sIssuer UID: ", indent, "");
    if (i2a_ASN1_STRING(out, iss->issuerUID, 3) <= 0)
      return 0;
    BIO_puts(out, "\x0a");
  } else {
    BIO_printf(out, "%*sIssuer UID: <none>\x0a", indent, "");
  }
  return 1;
}

c_fn static int i2r_auth_attr_id(X509V3_EXT_METHOD * method, OSSL_AUTHORITY_ATTRIBUTE_ID_SYNTAX * aids, BIO * out, int indent) {
  int i;
  OSSL_ISSUER_SERIAL * aid;
  for (i = 0; i < OPENSSL_sk_num(ossl_check_const_OSSL_ISSUER_SERIAL_sk_type(aids)); i++) {
    if (BIO_printf(out, "%*sIssuer-Serials:\x0a", indent, "") <= 0)
      return 0;
    aid = ((OSSL_ISSUER_SERIAL *)OPENSSL_sk_value(ossl_check_const_OSSL_ISSUER_SERIAL_sk_type(aids), (i)));
    if (i2r_ISSUER_SERIAL(method, aid, out, indent + 4) <= 0)
      return 0;
    if (BIO_puts(out, "\x0a") <= 0)
      return 0;
  }
  return 1;
}

c_global const X509V3_EXT_METHOD ossl_v3_authority_attribute_identifier = {
  1295, 4, (OSSL_AUTHORITY_ATTRIBUTE_ID_SYNTAX_it), 0, 0, 0, 0, 0,
  0, 0, 0, (X509V3_EXT_I2R)i2r_auth_attr_id, 0, ((void *)0)
};

c_tu_end sourceTU

end OpenSSL.CryptoX509.V3Authattid
