import C99.DSL

set_option maxRecDepth 2000000
set_option maxHeartbeats 0

namespace OpenSSL.CryptoX509.V3Bitst

open C99

c_tu_begin sourceTU "crypto/x509/v3_bitst.c"

c_pp "extern int strcmp(const char *, const char *) __attribute__((nothrow, pure, nonnull(1, 2)));"
c_proto extern int strcmp(const char * __s1, const char * __s2);

c_fwd struct stack_st;

c_typedef struct stack_st OPENSSL_STACK;

c_proto int OPENSSL_sk_num(const OPENSSL_STACK * arg0);

c_proto void * OPENSSL_sk_value(const OPENSSL_STACK * arg0, int arg1);

c_fwd struct asn1_string_st;

c_typedef struct asn1_string_st ASN1_BIT_STRING;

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

c_fwd struct v3_ext_ctx;

c_typedef struct v3_ext_ctx X509V3_CTX;

c_typedef_fn const ASN1_ITEM * ASN1_ITEM_EXP(void);

c_struct BIT_STRING_BITNAME_st {
  int bitnum;
  const char * lname;
  const char * sname;
};

c_typedef struct BIT_STRING_BITNAME_st BIT_STRING_BITNAME;

c_proto extern ASN1_BIT_STRING * ASN1_BIT_STRING_new(void);

c_proto extern void ASN1_BIT_STRING_free(ASN1_BIT_STRING * a);

c_proto extern const ASN1_ITEM * ASN1_BIT_STRING_it(void);

c_proto int ASN1_BIT_STRING_set_bit(ASN1_BIT_STRING * a, int n, int value);

c_proto int ASN1_BIT_STRING_get_bit(const ASN1_BIT_STRING * a, int n);

c_proto void ERR_new(void);

c_proto void ERR_set_debug(const char * file, int line, const char * func);

c_proto void ERR_set_error(int lib, int reason, const char * fmt, ...);

c_typedef struct {
  char * section;
  char * name;
  char * value;
} CONF_VALUE;

c_fwd struct stack_st_CONF_VALUE;

c_pp "__attribute__((unused))"
c_fn static inline const OPENSSL_STACK * ossl_check_const_CONF_VALUE_sk_type(const struct stack_st_CONF_VALUE * sk) {
  return (const OPENSSL_STACK *)sk;
}

c_fwd struct X509_req_st;

c_typedef struct X509_req_st X509_REQ;

c_typedef void * (*X509V3_EXT_NEW)(void);

c_typedef void (*X509V3_EXT_FREE)(void *);

c_typedef void * (*X509V3_EXT_D2I)(void *, const unsigned char * *, long);

c_typedef int (*X509V3_EXT_I2D)(const void *, unsigned char * *);

c_fwd struct v3_ext_method;

c_typedef struct stack_st_CONF_VALUE * (*X509V3_EXT_I2V)(const struct v3_ext_method *, void *, struct stack_st_CONF_VALUE *);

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

c_proto ASN1_BIT_STRING * v2i_ASN1_BIT_STRING(X509V3_EXT_METHOD * method, X509V3_CTX * ctx, struct stack_st_CONF_VALUE * nval);

c_proto struct stack_st_CONF_VALUE * i2v_ASN1_BIT_STRING(X509V3_EXT_METHOD * method, ASN1_BIT_STRING * bits, struct stack_st_CONF_VALUE * extlist);

c_proto int X509V3_add_value(const char * name, const char * value, struct stack_st_CONF_VALUE * * extlist);

c_global static BIT_STRING_BITNAME ns_cert_type_table[9] = {
  { 0, "SSL Client", "client" }, { 1, "SSL Server", "server" }, { 2, "S/MIME", "email" }, { 3, "Object Signing", "objsign" }, { 4, "Unused", "reserved" }, { 5, "SSL CA", "sslCA" }, { 6, "S/MIME CA", "emailCA" }, { 7, "Object Signing CA", "objCA" },
  { -1, ((void *)0), ((void *)0) }
};

c_global static BIT_STRING_BITNAME key_usage_type_table[11] = {
  { 0, "Digital Signature", "digitalSignature" }, { 1, "Non Repudiation", "nonRepudiation" }, { 1, "Content Commitment", "contentCommitment" }, { 2, "Key Encipherment", "keyEncipherment" }, { 3, "Data Encipherment", "dataEncipherment" }, { 4, "Key Agreement", "keyAgreement" }, { 5, "Certificate Sign", "keyCertSign" }, { 6, "CRL Sign", "cRLSign" },
  { 7, "Encipher Only", "encipherOnly" }, { 8, "Decipher Only", "decipherOnly" }, { -1, ((void *)0), ((void *)0) }
};

c_global const X509V3_EXT_METHOD ossl_v3_nscert = {
  71, 0, (ASN1_BIT_STRING_it), 0, 0, 0, 0, 0,
  0, (X509V3_EXT_I2V)i2v_ASN1_BIT_STRING, (X509V3_EXT_V2I)v2i_ASN1_BIT_STRING, ((void *)0), ((void *)0), ns_cert_type_table
};

c_global const X509V3_EXT_METHOD ossl_v3_key_usage = {
  83, 0, (ASN1_BIT_STRING_it), 0, 0, 0, 0, 0,
  0, (X509V3_EXT_I2V)i2v_ASN1_BIT_STRING, (X509V3_EXT_V2I)v2i_ASN1_BIT_STRING, ((void *)0), ((void *)0), key_usage_type_table
};

c_fn struct stack_st_CONF_VALUE * i2v_ASN1_BIT_STRING(X509V3_EXT_METHOD * method, ASN1_BIT_STRING * bits, struct stack_st_CONF_VALUE * ret) {
  BIT_STRING_BITNAME * bnam;
  int last_seen_bit = -1;
  for (bnam = method->usr_data; bnam->lname; bnam++) {
    if (last_seen_bit == bnam->bitnum)
      continue;
    last_seen_bit = bnam->bitnum;
    if (ASN1_BIT_STRING_get_bit(bits, bnam->bitnum))
      X509V3_add_value(bnam->lname, ((void *)0), &ret);
  }
  return ret;
}

c_fn ASN1_BIT_STRING * v2i_ASN1_BIT_STRING(X509V3_EXT_METHOD * method, X509V3_CTX * ctx, struct stack_st_CONF_VALUE * nval) {
  CONF_VALUE * val;
  ASN1_BIT_STRING * bs;
  int i;
  BIT_STRING_BITNAME * bnam;
  if ((bs = ASN1_BIT_STRING_new()) == ((void *)0)) {
    (ERR_new(), ERR_set_debug("crypto/x509/v3_bitst.c", 76, __func__), ERR_set_error)((34), ((13 | (2 << 18L))), ((void *)0));
    return ((void *)0);
  }
  for (i = 0; i < OPENSSL_sk_num(ossl_check_const_CONF_VALUE_sk_type(nval)); i++) {
    val = ((CONF_VALUE *)OPENSSL_sk_value(ossl_check_const_CONF_VALUE_sk_type(nval), (i)));
    for (bnam = method->usr_data; bnam->lname; bnam++) {
      if (strcmp(bnam->sname, val->name) == 0 || strcmp(bnam->lname, val->name) == 0) {
        if (!ASN1_BIT_STRING_set_bit(bs, bnam->bitnum, 1)) {
          (ERR_new(), ERR_set_debug("crypto/x509/v3_bitst.c", 85, __func__), ERR_set_error)((34), ((13 | (2 << 18L))), ((void *)0));
          ASN1_BIT_STRING_free(bs);
          return ((void *)0);
        }
        break;
      }
    }
    if (!bnam->lname) {
      (ERR_new(), ERR_set_debug("crypto/x509/v3_bitst.c", 93, __func__), ERR_set_error)(34, 111, "%s", val->name);
      ASN1_BIT_STRING_free(bs);
      return ((void *)0);
    }
  }
  return bs;
}

c_tu_end sourceTU

end OpenSSL.CryptoX509.V3Bitst
