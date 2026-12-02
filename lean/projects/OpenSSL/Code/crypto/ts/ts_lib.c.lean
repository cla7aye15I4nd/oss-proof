import C99.DSL

set_option maxRecDepth 2000000
set_option maxHeartbeats 0

namespace OpenSSL.CryptoTs.TsLib

open C99

c_tu_begin sourceTU "crypto/ts/ts_lib.c"


c_typedef unsigned long size_t;

c_pp "extern unsigned long strlen(const char *) __attribute__((nothrow, pure, nonnull(1)));"
c_proto extern unsigned long strlen(const char * __s);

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

c_fwd struct bignum_st;

c_typedef struct bignum_st BIGNUM;

c_fwd struct X509_algor_st;

c_typedef struct X509_algor_st X509_ALGOR;

c_proto void CRYPTO_free(void * ptr, const char * file, int line);

c_proto int BIO_write(BIO * b, const void * data, int dlen);

c_proto int BIO_dump_indent(BIO * b, const void * bytes, int len, int indent);

c_proto int BIO_printf(BIO * bio, const char * format, ...);

c_proto void BN_free(BIGNUM * a);

c_proto char * BN_bn2hex(const BIGNUM * a);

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

c_proto size_t ASN1_STRING_get_length(const ASN1_STRING * x);

c_proto const unsigned char * ASN1_STRING_get0_data(const ASN1_STRING * x);

c_proto int i2a_ASN1_OBJECT(BIO * bp, const ASN1_OBJECT * a);

c_proto BIGNUM * ASN1_INTEGER_to_BN(const ASN1_INTEGER * ai, BIGNUM * bn);

c_proto int ASN1_STRING_print(BIO * bp, const ASN1_STRING * v);

c_proto const char * OBJ_nid2ln(int n);

c_proto int OBJ_obj2nid(const ASN1_OBJECT * o);

c_proto int OBJ_obj2txt(char * buf, int buf_len, const ASN1_OBJECT * a, int no_name);

c_struct X509_algor_st {
  ASN1_OBJECT * algorithm;
  ASN1_TYPE * parameter;
};

c_fwd struct X509_extension_st;

c_typedef struct X509_extension_st X509_EXTENSION;

c_fwd struct stack_st_X509_EXTENSION;

c_proto int X509v3_get_ext_count(const struct stack_st_X509_EXTENSION * x);

c_proto const X509_EXTENSION * X509v3_get_ext(const struct stack_st_X509_EXTENSION * x, int loc);

c_proto const ASN1_OBJECT * X509_EXTENSION_get_object(const X509_EXTENSION * ex);

c_proto const ASN1_OCTET_STRING * X509_EXTENSION_get_data(const X509_EXTENSION * ne);

c_proto int X509_EXTENSION_get_critical(const X509_EXTENSION * ex);

c_proto int X509V3_EXT_print(BIO * out, const X509_EXTENSION * ext, unsigned long flag, int indent);

c_fwd struct TS_msg_imprint_st;

c_typedef struct TS_msg_imprint_st TS_MSG_IMPRINT;

c_proto int TS_X509_ALGOR_print_bio(BIO * bio, const X509_ALGOR * alg);

c_struct TS_msg_imprint_st {
  X509_ALGOR * hash_algo;
  ASN1_OCTET_STRING * hashed_msg;
};

c_fn int TS_ASN1_INTEGER_print_bio(BIO * bio, const ASN1_INTEGER * num) {
  BIGNUM * num_bn;
  int result = 0;
  char * hex;
  num_bn = ASN1_INTEGER_to_BN(num, ((void *)0));
  if (num_bn == ((void *)0))
    return -1;
  if ((hex = BN_bn2hex(num_bn))) {
    result = BIO_write(bio, "0x", 2) > 0;
    result = result && BIO_write(bio, hex, (int)strlen(hex)) > 0;
    CRYPTO_free(hex, "crypto/ts/ts_lib.c", 31);
  }
  BN_free(num_bn);
  return result;
}

c_fn int TS_OBJ_print_bio(BIO * bio, const ASN1_OBJECT * obj) {
  char obj_txt[128];
  OBJ_obj2txt(obj_txt, (sizeof((obj_txt))), obj, 0);
  BIO_printf(bio, "%s\x0a", obj_txt);
  return 1;
}

c_fn int TS_ext_print_bio(BIO * bio, const struct stack_st_X509_EXTENSION * extensions) {
  int i;
  int critical;
  int n;
  const X509_EXTENSION * ex;
  const ASN1_OBJECT * obj;
  BIO_printf(bio, "Extensions:\x0a");
  n = X509v3_get_ext_count(extensions);
  for (i = 0; i < n; i++) {
    ex = X509v3_get_ext(extensions, i);
    obj = X509_EXTENSION_get_object(ex);
    if (i2a_ASN1_OBJECT(bio, obj) < 0)
      return 0;
    critical = X509_EXTENSION_get_critical(ex);
    BIO_printf(bio, ":%s\x0a", critical ? " critical" : "");
    if (!X509V3_EXT_print(bio, ex, 0, 4)) {
      BIO_printf(bio, "%4s", "");
      ASN1_STRING_print(bio, X509_EXTENSION_get_data(ex));
    }
    BIO_write(bio, "\x0a", 1);
  }
  return 1;
}

c_fn int TS_X509_ALGOR_print_bio(BIO * bio, const X509_ALGOR * alg) {
  int i = OBJ_obj2nid(alg->algorithm);
  return BIO_printf(bio, "Hash Algorithm: %s\x0a", (i == 0) ? "UNKNOWN" : OBJ_nid2ln(i));
}

c_fn int TS_MSG_IMPRINT_print_bio(BIO * bio, TS_MSG_IMPRINT * a) {
  ASN1_OCTET_STRING * msg;
  TS_X509_ALGOR_print_bio(bio, a->hash_algo);
  BIO_printf(bio, "Message data:\x0a");
  msg = a->hashed_msg;
  BIO_dump_indent(bio, (const char *)ASN1_STRING_get0_data(msg), (int)ASN1_STRING_get_length(msg), 4);
  return 1;
}

c_tu_end sourceTU

end OpenSSL.CryptoTs.TsLib
