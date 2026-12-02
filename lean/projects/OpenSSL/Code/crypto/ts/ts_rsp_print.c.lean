import C99.DSL

set_option maxRecDepth 2000000
set_option maxHeartbeats 0

namespace OpenSSL.CryptoTs.TsRspPrint

open C99

c_tu_begin sourceTU "crypto/ts/ts_rsp_print.c"

c_fwd struct stack_st;

c_typedef struct stack_st OPENSSL_STACK;

c_typedef void (*OPENSSL_sk_freefunc)(void *);

c_proto int OPENSSL_sk_num(const OPENSSL_STACK * arg0);

c_proto void * OPENSSL_sk_value(const OPENSSL_STACK * arg0, int arg1);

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

c_fwd struct ASN1_ITEM_st;

c_typedef struct ASN1_ITEM_st ASN1_ITEM;

c_fwd struct bio_st;

c_typedef struct bio_st BIO;

c_fwd struct evp_cipher_st;

c_typedef struct evp_cipher_st EVP_CIPHER;

c_fwd struct evp_pkey_st;

c_typedef struct evp_pkey_st EVP_PKEY;

c_fwd struct x509_st;

c_typedef struct x509_st X509;

c_fwd struct X509_algor_st;

c_typedef struct X509_algor_st X509_ALGOR;

c_fwd struct X509_crl_st;

c_typedef struct X509_crl_st X509_CRL;

c_fwd struct X509_name_st;

c_typedef struct X509_name_st X509_NAME;

c_fwd struct ossl_lib_ctx_st;

c_typedef struct ossl_lib_ctx_st OSSL_LIB_CTX;

c_proto int BIO_write(BIO * b, const void * data, int dlen);

c_proto int BIO_puts(BIO * bp, const char * buf);

c_proto int BIO_printf(BIO * bio, const char * format, ...);

c_fwd struct stack_st_X509_ALGOR;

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

c_proto int ASN1_BIT_STRING_get_bit(const ASN1_BIT_STRING * a, int n);

c_fwd struct stack_st_ASN1_UTF8STRING;

c_pp "__attribute__((unused))"
c_fn static inline const OPENSSL_STACK * ossl_check_const_ASN1_UTF8STRING_sk_type(const struct stack_st_ASN1_UTF8STRING * sk) {
  return (const OPENSSL_STACK *)sk;
}

c_proto long ASN1_INTEGER_get(const ASN1_INTEGER * a);

c_proto int ASN1_GENERALIZEDTIME_print(BIO * fp, const ASN1_GENERALIZEDTIME * a);

c_proto int ASN1_STRING_print_ex(BIO * out, const ASN1_STRING * str, unsigned long flags);

c_fwd struct stack_st_X509;

c_fwd struct stack_st_X509_CRL;

c_struct X509_algor_st {
  ASN1_OBJECT * algorithm;
  ASN1_TYPE * parameter;
};

c_fwd struct stack_st_X509_EXTENSION;

c_fwd struct X509_req_st;

c_typedef struct X509_req_st X509_REQ;

c_struct PKCS7_CTX_st {
  OSSL_LIB_CTX * libctx;
  char * propq;
};

c_typedef struct PKCS7_CTX_st PKCS7_CTX;

c_fwd struct stack_st_PKCS7_SIGNER_INFO;

c_fwd struct stack_st_PKCS7_RECIP_INFO;

c_fwd struct pkcs7_st;

c_struct pkcs7_signed_st {
  ASN1_INTEGER * version;
  struct stack_st_X509_ALGOR * md_algs;
  struct stack_st_X509 * cert;
  struct stack_st_X509_CRL * crl;
  struct stack_st_PKCS7_SIGNER_INFO * signer_info;
  struct pkcs7_st * contents;
};

c_typedef struct pkcs7_signed_st PKCS7_SIGNED;

c_struct pkcs7_enc_content_st {
  ASN1_OBJECT * content_type;
  X509_ALGOR * algorithm;
  ASN1_OCTET_STRING * enc_data;
  const EVP_CIPHER * cipher;
  const PKCS7_CTX * ctx;
};

c_typedef struct pkcs7_enc_content_st PKCS7_ENC_CONTENT;

c_struct pkcs7_enveloped_st {
  ASN1_INTEGER * version;
  struct stack_st_PKCS7_RECIP_INFO * recipientinfo;
  PKCS7_ENC_CONTENT * enc_data;
};

c_typedef struct pkcs7_enveloped_st PKCS7_ENVELOPE;

c_struct pkcs7_signedandenveloped_st {
  ASN1_INTEGER * version;
  struct stack_st_X509_ALGOR * md_algs;
  struct stack_st_X509 * cert;
  struct stack_st_X509_CRL * crl;
  struct stack_st_PKCS7_SIGNER_INFO * signer_info;
  PKCS7_ENC_CONTENT * enc_data;
  struct stack_st_PKCS7_RECIP_INFO * recipientinfo;
};

c_typedef struct pkcs7_signedandenveloped_st PKCS7_SIGN_ENVELOPE;

c_struct pkcs7_digest_st {
  ASN1_INTEGER * version;
  X509_ALGOR * md;
  struct pkcs7_st * contents;
  ASN1_OCTET_STRING * digest;
};

c_typedef struct pkcs7_digest_st PKCS7_DIGEST;

c_struct pkcs7_encrypted_st {
  ASN1_INTEGER * version;
  PKCS7_ENC_CONTENT * enc_data;
};

c_typedef struct pkcs7_encrypted_st PKCS7_ENCRYPT;

c_struct pkcs7_st {
  unsigned char * asn1;
  long length;
  int state;
  int detached;
  ASN1_OBJECT * type;
  union {
    char * ptr;
    ASN1_OCTET_STRING * data;
    PKCS7_SIGNED * sign;
    PKCS7_ENVELOPE * enveloped;
    PKCS7_SIGN_ENVELOPE * signed_and_enveloped;
    PKCS7_DIGEST * digest;
    PKCS7_ENCRYPT * encrypted;
    ASN1_TYPE * other;
  } d;
  PKCS7_CTX ctx;
};

c_typedef struct pkcs7_st PKCS7;

c_typedef struct {
  char * section;
  char * name;
  char * value;
} CONF_VALUE;

c_fwd struct stack_st_CONF_VALUE;

c_typedef void (*sk_CONF_VALUE_freefunc)(CONF_VALUE *);

c_pp "__attribute__((unused))"
c_fn static inline OPENSSL_STACK * ossl_check_CONF_VALUE_sk_type(struct stack_st_CONF_VALUE * sk) {
  return (OPENSSL_STACK *)sk;
}

c_pp "__attribute__((unused))"
c_fn static inline OPENSSL_sk_freefunc ossl_check_CONF_VALUE_freefunc_type(sk_CONF_VALUE_freefunc fr) {
  return (OPENSSL_sk_freefunc)fr;
}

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

c_proto struct stack_st_CONF_VALUE * i2v_GENERAL_NAME(X509V3_EXT_METHOD * method, GENERAL_NAME * gen, struct stack_st_CONF_VALUE * ret);

c_proto void X509V3_conf_free(CONF_VALUE * val);

c_proto void X509V3_EXT_val_prn(BIO * out, struct stack_st_CONF_VALUE * val, int indent, int ml);

c_fwd struct TS_msg_imprint_st;

c_typedef struct TS_msg_imprint_st TS_MSG_IMPRINT;

c_fwd struct TS_accuracy_st;

c_typedef struct TS_accuracy_st TS_ACCURACY;

c_fwd struct TS_tst_info_st;

c_typedef struct TS_tst_info_st TS_TST_INFO;

c_fwd struct TS_status_info_st;

c_typedef struct TS_status_info_st TS_STATUS_INFO;

c_fwd struct TS_resp_st;

c_typedef struct TS_resp_st TS_RESP;

c_proto int TS_STATUS_INFO_print_bio(BIO * bio, TS_STATUS_INFO * a);

c_proto int TS_TST_INFO_print_bio(BIO * bio, TS_TST_INFO * a);

c_proto int TS_ASN1_INTEGER_print_bio(BIO * bio, const ASN1_INTEGER * num);

c_proto int TS_OBJ_print_bio(BIO * bio, const ASN1_OBJECT * obj);

c_proto int TS_ext_print_bio(BIO * bio, const struct stack_st_X509_EXTENSION * extensions);

c_proto int TS_MSG_IMPRINT_print_bio(BIO * bio, TS_MSG_IMPRINT * msg);

c_struct TS_msg_imprint_st {
  X509_ALGOR * hash_algo;
  ASN1_OCTET_STRING * hashed_msg;
};

c_struct TS_resp_st {
  TS_STATUS_INFO * status_info;
  PKCS7 * token;
  TS_TST_INFO * tst_info;
};

c_struct TS_accuracy_st {
  ASN1_INTEGER * seconds;
  ASN1_INTEGER * millis;
  ASN1_INTEGER * micros;
};

c_struct TS_tst_info_st {
  ASN1_INTEGER * version;
  ASN1_OBJECT * policy_id;
  TS_MSG_IMPRINT * msg_imprint;
  ASN1_INTEGER * serial;
  ASN1_GENERALIZEDTIME * time;
  TS_ACCURACY * accuracy;
  ASN1_BOOLEAN ordering;
  ASN1_INTEGER * nonce;
  GENERAL_NAME * tsa;
  struct stack_st_X509_EXTENSION * extensions;
};

c_struct TS_status_info_st {
  ASN1_INTEGER * status;
  struct stack_st_ASN1_UTF8STRING * text;
  ASN1_BIT_STRING * failure_info;
};

c_struct status_map_st {
  int bit;
  const char * text;
};

c_proto static int ts_status_map_print(BIO * bio, const struct status_map_st * a, const ASN1_BIT_STRING * v);

c_proto static int ts_ACCURACY_print_bio(BIO * bio, const TS_ACCURACY * accuracy);

c_fn int TS_RESP_print_bio(BIO * bio, TS_RESP * a) {
  BIO_printf(bio, "Status info:\x0a");
  TS_STATUS_INFO_print_bio(bio, a->status_info);
  BIO_printf(bio, "\x0aTST info:\x0a");
  if (a->tst_info != ((void *)0))
    TS_TST_INFO_print_bio(bio, a->tst_info);
  else
    BIO_printf(bio, "Not included.\x0a");
  return 1;
}

c_fn int TS_STATUS_INFO_print_bio(BIO * bio, TS_STATUS_INFO * a) {
  static const char *const status_map[6] = { "Granted.", "Granted with modifications.", "Rejected.", "Waiting.", "Revocation warning.", "Revoked." };
  static const struct status_map_st failure_map[9] = {
    { 0, "unrecognized or unsupported algorithm identifier" }, { 2, "transaction not permitted or supported" }, { 5, "the data submitted has the wrong format" }, { 14, "the TSA's time source is not available" }, { 15, "the requested TSA policy is not supported by the TSA" }, { 16, "the requested extension is not supported by the TSA" }, { 17, "the additional information requested could not be understood or is not available" }, { 25, "the request cannot be handled due to system failure" },
    { -1, ((void *)0) }
  };
  long status;
  int i;
  int lines = 0;
  BIO_printf(bio, "Status: ");
  status = ASN1_INTEGER_get(a->status);
  if (0 <= status && status < (long)((sizeof((status_map))) / (sizeof(((status_map)[0])))))
    BIO_printf(bio, "%s\x0a", status_map[status]);
  else
    BIO_printf(bio, "out of bounds\x0a");
  BIO_printf(bio, "Status description: ");
  for (i = 0; i < OPENSSL_sk_num(ossl_check_const_ASN1_UTF8STRING_sk_type(a->text)); ++i) {
    if (i > 0)
      BIO_puts(bio, "\x09");
    ASN1_STRING_print_ex(bio, ((ASN1_UTF8STRING *)OPENSSL_sk_value(ossl_check_const_ASN1_UTF8STRING_sk_type(a->text), (i))), 0);
    BIO_puts(bio, "\x0a");
  }
  if (i == 0)
    BIO_printf(bio, "unspecified\x0a");
  BIO_printf(bio, "Failure info: ");
  if (a->failure_info != ((void *)0))
    lines = ts_status_map_print(bio, failure_map, a->failure_info);
  if (lines == 0)
    BIO_printf(bio, "unspecified");
  BIO_printf(bio, "\x0a");
  return 1;
}

c_fn static int ts_status_map_print(BIO * bio, const struct status_map_st * a, const ASN1_BIT_STRING * v) {
  int lines = 0;
  for (; a->bit >= 0; ++a) {
    if (ASN1_BIT_STRING_get_bit(v, a->bit)) {
      if (++lines > 1)
        BIO_printf(bio, ", ");
      BIO_printf(bio, "%s", a->text);
    }
  }
  return lines;
}

c_fn int TS_TST_INFO_print_bio(BIO * bio, TS_TST_INFO * a) {
  int v;
  if (a == ((void *)0))
    return 0;
  v = ASN1_INTEGER_get(a->version);
  BIO_printf(bio, "Version: %d\x0a", v);
  BIO_printf(bio, "Policy OID: ");
  TS_OBJ_print_bio(bio, a->policy_id);
  TS_MSG_IMPRINT_print_bio(bio, a->msg_imprint);
  BIO_printf(bio, "Serial number: ");
  if (a->serial == ((void *)0))
    BIO_printf(bio, "unspecified");
  else
    TS_ASN1_INTEGER_print_bio(bio, a->serial);
  BIO_write(bio, "\x0a", 1);
  BIO_printf(bio, "Time stamp: ");
  ASN1_GENERALIZEDTIME_print(bio, a->time);
  BIO_write(bio, "\x0a", 1);
  BIO_printf(bio, "Accuracy: ");
  if (a->accuracy == ((void *)0))
    BIO_printf(bio, "unspecified");
  else
    ts_ACCURACY_print_bio(bio, a->accuracy);
  BIO_write(bio, "\x0a", 1);
  BIO_printf(bio, "Ordering: %s\x0a", a->ordering ? "yes" : "no");
  BIO_printf(bio, "Nonce: ");
  if (a->nonce == ((void *)0))
    BIO_printf(bio, "unspecified");
  else
    TS_ASN1_INTEGER_print_bio(bio, a->nonce);
  BIO_write(bio, "\x0a", 1);
  BIO_printf(bio, "TSA: ");
  if (a->tsa == ((void *)0))
    BIO_printf(bio, "unspecified");
  else {
    struct stack_st_CONF_VALUE * nval;
    if ((nval = i2v_GENERAL_NAME(((void *)0), a->tsa, ((void *)0))))
      X509V3_EXT_val_prn(bio, nval, 0, 0);
    OPENSSL_sk_pop_free(ossl_check_CONF_VALUE_sk_type(nval), ossl_check_CONF_VALUE_freefunc_type(X509V3_conf_free));
  }
  BIO_write(bio, "\x0a", 1);
  TS_ext_print_bio(bio, a->extensions);
  return 1;
}

c_fn static int ts_ACCURACY_print_bio(BIO * bio, const TS_ACCURACY * a) {
  if (a->seconds != ((void *)0))
    TS_ASN1_INTEGER_print_bio(bio, a->seconds);
  else
    BIO_printf(bio, "unspecified");
  BIO_printf(bio, " seconds, ");
  if (a->millis != ((void *)0))
    TS_ASN1_INTEGER_print_bio(bio, a->millis);
  else
    BIO_printf(bio, "unspecified");
  BIO_printf(bio, " millis, ");
  if (a->micros != ((void *)0))
    TS_ASN1_INTEGER_print_bio(bio, a->micros);
  else
    BIO_printf(bio, "unspecified");
  BIO_printf(bio, " micros");
  return 1;
}

c_tu_end sourceTU

end OpenSSL.CryptoTs.TsRspPrint
