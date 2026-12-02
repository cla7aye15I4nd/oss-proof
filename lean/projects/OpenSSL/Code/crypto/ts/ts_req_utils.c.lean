import C99.DSL

set_option maxRecDepth 2000000
set_option maxHeartbeats 0

namespace OpenSSL.CryptoTs.TsReqUtils

open C99

c_tu_begin sourceTU "crypto/ts/ts_req_utils.c"

c_fwd struct stack_st;

c_typedef struct stack_st OPENSSL_STACK;

c_typedef void (*OPENSSL_sk_freefunc)(void *);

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

c_fwd struct X509_algor_st;

c_typedef struct X509_algor_st X509_ALGOR;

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

c_proto void ASN1_OBJECT_free(ASN1_OBJECT * a);

c_proto extern void ASN1_INTEGER_free(ASN1_INTEGER * a);

c_proto extern ASN1_INTEGER * ASN1_INTEGER_dup(const ASN1_INTEGER * a);

c_proto int ASN1_OCTET_STRING_set(ASN1_OCTET_STRING * str, const unsigned char * data, int len);

c_proto int ASN1_INTEGER_set(ASN1_INTEGER * a, long v);

c_proto long ASN1_INTEGER_get(const ASN1_INTEGER * a);

c_proto void ERR_new(void);

c_proto void ERR_set_debug(const char * file, int line, const char * func);

c_proto void ERR_set_error(int lib, int reason, const char * fmt, ...);

c_proto extern ASN1_OBJECT * OBJ_dup(const ASN1_OBJECT * a);

c_struct X509_algor_st {
  ASN1_OBJECT * algorithm;
  ASN1_TYPE * parameter;
};

c_fwd struct X509_extension_st;

c_typedef struct X509_extension_st X509_EXTENSION;

c_fwd struct stack_st_X509_EXTENSION;

c_typedef void (*sk_X509_EXTENSION_freefunc)(X509_EXTENSION *);

c_pp "__attribute__((unused))"
c_fn static inline OPENSSL_STACK * ossl_check_X509_EXTENSION_sk_type(struct stack_st_X509_EXTENSION * sk) {
  return (OPENSSL_STACK *)sk;
}

c_pp "__attribute__((unused))"
c_fn static inline OPENSSL_sk_freefunc ossl_check_X509_EXTENSION_freefunc_type(sk_X509_EXTENSION_freefunc fr) {
  return (OPENSSL_sk_freefunc)fr;
}

c_proto extern X509_ALGOR * X509_ALGOR_dup(const X509_ALGOR * a);

c_proto extern void X509_ALGOR_free(X509_ALGOR * a);

c_proto extern void X509_EXTENSION_free(X509_EXTENSION * a);

c_proto int X509v3_get_ext_count(const struct stack_st_X509_EXTENSION * x);

c_proto int X509v3_get_ext_by_NID(const struct stack_st_X509_EXTENSION * x, int nid, int lastpos);

c_proto int X509v3_get_ext_by_OBJ(const struct stack_st_X509_EXTENSION * x, const ASN1_OBJECT * obj, int lastpos);

c_proto int X509v3_get_ext_by_critical(const struct stack_st_X509_EXTENSION * x, int crit, int lastpos);

c_proto const X509_EXTENSION * X509v3_get_ext(const struct stack_st_X509_EXTENSION * x, int loc);

c_proto X509_EXTENSION * X509v3_delete_extension(struct stack_st_X509_EXTENSION * * x, int loc);

c_proto struct stack_st_X509_EXTENSION * X509v3_add_ext(struct stack_st_X509_EXTENSION * * x, const X509_EXTENSION * ex, int loc);

c_proto void * X509V3_get_d2i(const struct stack_st_X509_EXTENSION * x, int nid, int * crit, int * idx);

c_fwd struct TS_msg_imprint_st;

c_typedef struct TS_msg_imprint_st TS_MSG_IMPRINT;

c_fwd struct TS_req_st;

c_typedef struct TS_req_st TS_REQ;

c_proto extern void TS_MSG_IMPRINT_free(TS_MSG_IMPRINT * a);

c_proto extern TS_MSG_IMPRINT * TS_MSG_IMPRINT_dup(const TS_MSG_IMPRINT * a);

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

c_fn int TS_REQ_set_version(TS_REQ * a, long version) {
  return ASN1_INTEGER_set(a->version, version);
}

c_fn long TS_REQ_get_version(const TS_REQ * a) {
  return ASN1_INTEGER_get(a->version);
}

c_fn int TS_REQ_set_msg_imprint(TS_REQ * a, TS_MSG_IMPRINT * msg_imprint) {
  TS_MSG_IMPRINT * new_msg_imprint;
  if (a->msg_imprint == msg_imprint)
    return 1;
  new_msg_imprint = TS_MSG_IMPRINT_dup(msg_imprint);
  if (new_msg_imprint == ((void *)0)) {
    (ERR_new(), ERR_set_debug("crypto/ts/ts_req_utils.c", 35, __func__), ERR_set_error)((47), ((47 | (2 << 18L))), ((void *)0));
    return 0;
  }
  TS_MSG_IMPRINT_free(a->msg_imprint);
  a->msg_imprint = new_msg_imprint;
  return 1;
}

c_fn TS_MSG_IMPRINT * TS_REQ_get_msg_imprint(TS_REQ * a) {
  return a->msg_imprint;
}

c_fn int TS_MSG_IMPRINT_set_algo(TS_MSG_IMPRINT * a, X509_ALGOR * alg) {
  X509_ALGOR * new_alg;
  if (a->hash_algo == alg)
    return 1;
  new_alg = X509_ALGOR_dup(alg);
  if (new_alg == ((void *)0)) {
    (ERR_new(), ERR_set_debug("crypto/ts/ts_req_utils.c", 56, __func__), ERR_set_error)((47), ((13 | (2 << 18L))), ((void *)0));
    return 0;
  }
  X509_ALGOR_free(a->hash_algo);
  a->hash_algo = new_alg;
  return 1;
}

c_fn X509_ALGOR * TS_MSG_IMPRINT_get_algo(TS_MSG_IMPRINT * a) {
  return a->hash_algo;
}

c_fn int TS_MSG_IMPRINT_set_msg(TS_MSG_IMPRINT * a, unsigned char * d, int len) {
  return ASN1_OCTET_STRING_set(a->hashed_msg, d, len);
}

c_fn ASN1_OCTET_STRING * TS_MSG_IMPRINT_get_msg(TS_MSG_IMPRINT * a) {
  return a->hashed_msg;
}

c_fn int TS_REQ_set_policy_id(TS_REQ * a, const ASN1_OBJECT * policy) {
  ASN1_OBJECT * new_policy;
  if (a->policy_id == policy)
    return 1;
  new_policy = OBJ_dup(policy);
  if (new_policy == ((void *)0)) {
    (ERR_new(), ERR_set_debug("crypto/ts/ts_req_utils.c", 87, __func__), ERR_set_error)((47), ((8 | (2 << 18L))), ((void *)0));
    return 0;
  }
  ASN1_OBJECT_free(a->policy_id);
  a->policy_id = new_policy;
  return 1;
}

c_fn ASN1_OBJECT * TS_REQ_get_policy_id(TS_REQ * a) {
  return a->policy_id;
}

c_fn int TS_REQ_set_nonce(TS_REQ * a, const ASN1_INTEGER * nonce) {
  ASN1_INTEGER * new_nonce;
  if (a->nonce == nonce)
    return 1;
  new_nonce = ASN1_INTEGER_dup(nonce);
  if (new_nonce == ((void *)0)) {
    (ERR_new(), ERR_set_debug("crypto/ts/ts_req_utils.c", 108, __func__), ERR_set_error)((47), ((13 | (2 << 18L))), ((void *)0));
    return 0;
  }
  ASN1_INTEGER_free(a->nonce);
  a->nonce = new_nonce;
  return 1;
}

c_fn const ASN1_INTEGER * TS_REQ_get_nonce(const TS_REQ * a) {
  return a->nonce;
}

c_fn int TS_REQ_set_cert_req(TS_REQ * a, int cert_req) {
  a->cert_req = cert_req ? 255 : 0;
  return 1;
}

c_fn int TS_REQ_get_cert_req(const TS_REQ * a) {
  return a->cert_req ? 1 : 0;
}

c_fn struct stack_st_X509_EXTENSION * TS_REQ_get_exts(TS_REQ * a) {
  return a->extensions;
}

c_fn void TS_REQ_ext_free(TS_REQ * a) {
  if (!a)
    return;
  OPENSSL_sk_pop_free(ossl_check_X509_EXTENSION_sk_type(a->extensions), ossl_check_X509_EXTENSION_freefunc_type(X509_EXTENSION_free));
  a->extensions = ((void *)0);
}

c_fn int TS_REQ_get_ext_count(TS_REQ * a) {
  return X509v3_get_ext_count(a->extensions);
}

c_fn int TS_REQ_get_ext_by_NID(TS_REQ * a, int nid, int lastpos) {
  return X509v3_get_ext_by_NID(a->extensions, nid, lastpos);
}

c_fn int TS_REQ_get_ext_by_OBJ(TS_REQ * a, const ASN1_OBJECT * obj, int lastpos) {
  return X509v3_get_ext_by_OBJ(a->extensions, obj, lastpos);
}

c_fn int TS_REQ_get_ext_by_critical(TS_REQ * a, int crit, int lastpos) {
  return X509v3_get_ext_by_critical(a->extensions, crit, lastpos);
}

c_fn const X509_EXTENSION * TS_REQ_get_ext(TS_REQ * a, int loc) {
  return X509v3_get_ext(a->extensions, loc);
}

c_fn X509_EXTENSION * TS_REQ_delete_ext(TS_REQ * a, int loc) {
  return X509v3_delete_extension(&a->extensions, loc);
}

c_fn int TS_REQ_add_ext(TS_REQ * a, X509_EXTENSION * ex, int loc) {
  return X509v3_add_ext(&a->extensions, ex, loc) != ((void *)0);
}

c_fn void * TS_REQ_get_ext_d2i(TS_REQ * a, int nid, int * crit, int * idx) {
  return X509V3_get_d2i(a->extensions, nid, crit, idx);
}

c_tu_end sourceTU

end OpenSSL.CryptoTs.TsReqUtils
