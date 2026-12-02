import C99.DSL

set_option maxRecDepth 2000000
set_option maxHeartbeats 0

namespace OpenSSL.CryptoPkcs7.Pk7Attr

open C99

c_tu_begin sourceTU "crypto/pkcs7/pk7_attr.c"


c_typedef unsigned long size_t;

c_typedef unsigned char __uint8_t;

c_typedef __uint8_t uint8_t;

c_fwd struct stack_st;

c_typedef struct stack_st OPENSSL_STACK;

c_proto int OPENSSL_sk_push(OPENSSL_STACK * st, const void * data);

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

c_typedef struct asn1_string_st ASN1_TIME;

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

c_fwd struct evp_pkey_st;

c_typedef struct evp_pkey_st EVP_PKEY;

c_fwd struct X509_algor_st;

c_typedef struct X509_algor_st X509_ALGOR;

c_fwd struct X509_name_st;

c_typedef struct X509_name_st X509_NAME;

c_fwd struct ossl_lib_ctx_st;

c_typedef struct ossl_lib_ctx_st OSSL_LIB_CTX;

c_fwd struct stack_st_X509_ALGOR;

c_pp "__attribute__((unused))"
c_fn static inline X509_ALGOR * ossl_check_X509_ALGOR_type(X509_ALGOR * ptr) {
  return ptr;
}

c_pp "__attribute__((unused))"
c_fn static inline OPENSSL_STACK * ossl_check_X509_ALGOR_sk_type(struct stack_st_X509_ALGOR * sk) {
  return (OPENSSL_STACK *)sk;
}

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

c_proto extern ASN1_TYPE * ASN1_TYPE_new(void);

c_proto void ASN1_OBJECT_free(ASN1_OBJECT * a);

c_proto ASN1_STRING * ASN1_STRING_new(void);

c_proto void ASN1_STRING_free(ASN1_STRING * a);

c_proto size_t ASN1_STRING_get_length(const ASN1_STRING * x);

c_proto const unsigned char * ASN1_STRING_get0_data(const ASN1_STRING * x);

c_proto extern ASN1_INTEGER * ASN1_INTEGER_new(void);

c_proto extern void ASN1_INTEGER_free(ASN1_INTEGER * a);

c_proto extern ASN1_OCTET_STRING * ASN1_OCTET_STRING_new(void);

c_proto extern void ASN1_OCTET_STRING_free(ASN1_OCTET_STRING * a);

c_proto extern void ASN1_TIME_free(ASN1_TIME * a);

c_proto int ASN1_INTEGER_set(ASN1_INTEGER * a, long v);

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

c_proto ASN1_OBJECT * OBJ_nid2obj(int n);

c_struct X509_algor_st {
  ASN1_OBJECT * algorithm;
  ASN1_TYPE * parameter;
};

c_fwd struct stack_st_X509_ATTRIBUTE;

c_struct PKCS7_CTX_st {
  OSSL_LIB_CTX * libctx;
  char * propq;
};

c_typedef struct PKCS7_CTX_st PKCS7_CTX;

c_struct pkcs7_issuer_and_serial_st {
  X509_NAME * issuer;
  ASN1_INTEGER * serial;
};

c_typedef struct pkcs7_issuer_and_serial_st PKCS7_ISSUER_AND_SERIAL;

c_struct pkcs7_signer_info_st {
  ASN1_INTEGER * version;
  PKCS7_ISSUER_AND_SERIAL * issuer_and_serial;
  X509_ALGOR * digest_alg;
  struct stack_st_X509_ATTRIBUTE * auth_attr;
  X509_ALGOR * digest_enc_alg;
  ASN1_OCTET_STRING * enc_digest;
  struct stack_st_X509_ATTRIBUTE * unauth_attr;
  EVP_PKEY * pkey;
  const PKCS7_CTX * ctx;
};

c_typedef struct pkcs7_signer_info_st PKCS7_SIGNER_INFO;

c_proto int PKCS7_add_signed_attribute(PKCS7_SIGNER_INFO * p7si, int nid, int type, void * data);

c_proto const ASN1_TYPE * PKCS7_get_signed_attribute(const PKCS7_SIGNER_INFO * si, int nid);

c_proto ASN1_TIME * X509_gmtime_adj(ASN1_TIME * s, long adj);

c_proto extern X509_ALGOR * X509_ALGOR_new(void);

c_proto extern void X509_ALGOR_free(X509_ALGOR * a);

c_proto extern const ASN1_ITEM * X509_ALGORS_it(void);

c_proto void ERR_new(void);

c_proto void ERR_set_debug(const char * file, int line, const char * func);

c_proto void ERR_set_error(int lib, int reason, const char * fmt, ...);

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

c_proto int ossl_asn1_string_set1_data(ASN1_STRING * str, const uint8_t * data, size_t len);

c_fn int PKCS7_add_attrib_smimecap(PKCS7_SIGNER_INFO * si, struct stack_st_X509_ALGOR * cap) {
  ASN1_STRING * seq;
  if ((seq = ASN1_STRING_new()) == ((void *)0)) {
    (ERR_new(), ERR_set_debug("crypto/pkcs7/pk7_attr.c", 28, __func__), ERR_set_error)((33), ((13 | (2 << 18L))), ((void *)0));
    return 0;
  }
  seq->length = ASN1_item_i2d((ASN1_VALUE *)cap, &seq->data, (X509_ALGORS_it()));
  if (ASN1_STRING_get_length(seq) == 0 || ASN1_STRING_get0_data(seq) == ((void *)0)) {
    ASN1_STRING_free(seq);
    return 1;
  }
  if (!PKCS7_add_signed_attribute(si, 167, 16, seq)) {
    ASN1_STRING_free(seq);
    return 0;
  }
  return 1;
}

c_fn struct stack_st_X509_ALGOR * PKCS7_get_smimecap(PKCS7_SIGNER_INFO * si) {
  const ASN1_TYPE * cap;
  const unsigned char * p;
  size_t len;
  cap = PKCS7_get_signed_attribute(si, 167);
  if (cap == ((void *)0) || (cap->type != 16))
    return ((void *)0);
  p = ASN1_STRING_get0_data(cap->value.sequence);
  len = ASN1_STRING_get_length(cap->value.sequence);
  if (len > 2147483647)
    return ((void *)0);
  return (struct stack_st_X509_ALGOR *)ASN1_item_d2i(((void *)0), &p, (int)len, (X509_ALGORS_it()));
}

c_fn int PKCS7_simple_smimecap(struct stack_st_X509_ALGOR * sk, int nid, int arg) {
  ASN1_INTEGER * nbit = ((void *)0);
  X509_ALGOR * alg;
  if ((alg = X509_ALGOR_new()) == ((void *)0)) {
    (ERR_new(), ERR_set_debug("crypto/pkcs7/pk7_attr.c", 69, __func__), ERR_set_error)((33), ((13 | (2 << 18L))), ((void *)0));
    return 0;
  }
  ASN1_OBJECT_free(alg->algorithm);
  alg->algorithm = OBJ_nid2obj(nid);
  if (arg > 0) {
    if ((alg->parameter = ASN1_TYPE_new()) == ((void *)0)) {
      (ERR_new(), ERR_set_debug("crypto/pkcs7/pk7_attr.c", 76, __func__), ERR_set_error)((33), ((13 | (2 << 18L))), ((void *)0));
      goto err;
    }
    if ((nbit = ASN1_INTEGER_new()) == ((void *)0)) {
      (ERR_new(), ERR_set_debug("crypto/pkcs7/pk7_attr.c", 80, __func__), ERR_set_error)((33), ((13 | (2 << 18L))), ((void *)0));
      goto err;
    }
    if (!ASN1_INTEGER_set(nbit, arg)) {
      (ERR_new(), ERR_set_debug("crypto/pkcs7/pk7_attr.c", 84, __func__), ERR_set_error)((33), ((13 | (2 << 18L))), ((void *)0));
      goto err;
    }
    alg->parameter->value.integer = nbit;
    alg->parameter->type = 2;
    nbit = ((void *)0);
  }
  if (!OPENSSL_sk_push(ossl_check_X509_ALGOR_sk_type(sk), ossl_check_X509_ALGOR_type(alg))) {
    (ERR_new(), ERR_set_debug("crypto/pkcs7/pk7_attr.c", 92, __func__), ERR_set_error)((33), ((15 | (2 << 18L))), ((void *)0));
    goto err;
  }
  return 1;
  err:
  ASN1_INTEGER_free(nbit);
  X509_ALGOR_free(alg);
  return 0;
}

c_fn int PKCS7_add_attrib_content_type(PKCS7_SIGNER_INFO * si, ASN1_OBJECT * coid) {
  if (PKCS7_get_signed_attribute(si, 50))
    return 0;
  if (!coid)
    coid = OBJ_nid2obj(21);
  return PKCS7_add_signed_attribute(si, 50, 6, coid);
}

c_fn int PKCS7_add0_attrib_signing_time(PKCS7_SIGNER_INFO * si, ASN1_TIME * t) {
  ASN1_TIME * tmp = ((void *)0);
  if (t == ((void *)0) && (tmp = t = X509_gmtime_adj(((void *)0), 0)) == ((void *)0)) {
    (ERR_new(), ERR_set_debug("crypto/pkcs7/pk7_attr.c", 117, __func__), ERR_set_error)((33), ((11 | (2 << 18L))), ((void *)0));
    return 0;
  }
  if (!PKCS7_add_signed_attribute(si, 52, 23, t)) {
    ASN1_TIME_free(tmp);
    return 0;
  }
  return 1;
}

c_fn int PKCS7_add1_attrib_digest(PKCS7_SIGNER_INFO * si, const unsigned char * md, int mdlen) {
  ASN1_OCTET_STRING * os;
  os = ASN1_OCTET_STRING_new();
  if (os == ((void *)0))
    return 0;
  if (!ossl_asn1_string_set1_data(os, md, mdlen) || !PKCS7_add_signed_attribute(si, 51, 4, os)) {
    ASN1_OCTET_STRING_free(os);
    return 0;
  }
  return 1;
}

c_tu_end sourceTU

end OpenSSL.CryptoPkcs7.Pk7Attr
