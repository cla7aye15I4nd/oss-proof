import C99.DSL

set_option maxRecDepth 2000000
set_option maxHeartbeats 0

namespace OpenSSL.CryptoTs.TsReqPrint

open C99

c_tu_begin sourceTU "crypto/ts/ts_req_print.c"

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

c_fwd struct bio_st;

c_typedef struct bio_st BIO;

c_fwd struct X509_algor_st;

c_typedef struct X509_algor_st X509_ALGOR;

c_proto int BIO_write(BIO * b, const void * data, int dlen);

c_proto int BIO_printf(BIO * bio, const char * format, ...);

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

c_struct X509_algor_st {
  ASN1_OBJECT * algorithm;
  ASN1_TYPE * parameter;
};

c_fwd struct stack_st_X509_EXTENSION;

c_fwd struct TS_msg_imprint_st;

c_typedef struct TS_msg_imprint_st TS_MSG_IMPRINT;

c_fwd struct TS_req_st;

c_typedef struct TS_req_st TS_REQ;

c_proto long TS_REQ_get_version(const TS_REQ * a);

c_proto ASN1_OBJECT * TS_REQ_get_policy_id(TS_REQ * a);

c_proto int TS_ASN1_INTEGER_print_bio(BIO * bio, const ASN1_INTEGER * num);

c_proto int TS_OBJ_print_bio(BIO * bio, const ASN1_OBJECT * obj);

c_proto int TS_ext_print_bio(BIO * bio, const struct stack_st_X509_EXTENSION * extensions);

c_proto int TS_MSG_IMPRINT_print_bio(BIO * bio, TS_MSG_IMPRINT * msg);

c_struct TS_msg_imprint_st {
  X509_ALGOR * hash_algo;
  ASN1_OCTET_STRING * hashed_msg;
};

c_struct TS_req_st {
  ASN1_INTEGER * version;
  TS_MSG_IMPRINT * msg_imprint;
  ASN1_OBJECT * policy_id;
  ASN1_INTEGER * nonce;
  ASN1_BOOLEAN cert_req;
  struct stack_st_X509_EXTENSION * extensions;
};

c_fn int TS_REQ_print_bio(BIO * bio, TS_REQ * a) {
  int v;
  ASN1_OBJECT * policy_id;
  if (a == ((void *)0))
    return 0;
  v = TS_REQ_get_version(a);
  BIO_printf(bio, "Version: %d\x0a", v);
  TS_MSG_IMPRINT_print_bio(bio, a->msg_imprint);
  BIO_printf(bio, "Policy OID: ");
  policy_id = TS_REQ_get_policy_id(a);
  if (policy_id == ((void *)0))
    BIO_printf(bio, "unspecified\x0a");
  else
    TS_OBJ_print_bio(bio, policy_id);
  BIO_printf(bio, "Nonce: ");
  if (a->nonce == ((void *)0))
    BIO_printf(bio, "unspecified");
  else
    TS_ASN1_INTEGER_print_bio(bio, a->nonce);
  BIO_write(bio, "\x0a", 1);
  BIO_printf(bio, "Certificate required: %s\x0a", a->cert_req ? "yes" : "no");
  TS_ext_print_bio(bio, a->extensions);
  return 1;
}

c_tu_end sourceTU

end OpenSSL.CryptoTs.TsReqPrint
