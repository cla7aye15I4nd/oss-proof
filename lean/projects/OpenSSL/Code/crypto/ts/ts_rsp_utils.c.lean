import C99.DSL

set_option maxRecDepth 2000000
set_option maxHeartbeats 0

namespace OpenSSL.CryptoTs.TsRspUtils

open C99

c_tu_begin sourceTU "crypto/ts/ts_rsp_utils.c"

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

c_fwd struct evp_cipher_st;

c_typedef struct evp_cipher_st EVP_CIPHER;

c_fwd struct X509_algor_st;

c_typedef struct X509_algor_st X509_ALGOR;

c_fwd struct X509_name_st;

c_typedef struct X509_name_st X509_NAME;

c_fwd struct ossl_lib_ctx_st;

c_typedef struct ossl_lib_ctx_st OSSL_LIB_CTX;

c_fwd struct stack_st_X509_ALGOR;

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

c_proto extern ASN1_STRING * ASN1_STRING_dup(const ASN1_STRING * a);

c_proto extern void ASN1_INTEGER_free(ASN1_INTEGER * a);

c_proto extern ASN1_INTEGER * ASN1_INTEGER_dup(const ASN1_INTEGER * a);

c_fwd struct stack_st_ASN1_UTF8STRING;

c_proto extern void ASN1_GENERALIZEDTIME_free(ASN1_GENERALIZEDTIME * a);

c_proto int ASN1_INTEGER_set(ASN1_INTEGER * a, long v);

c_proto long ASN1_INTEGER_get(const ASN1_INTEGER * a);

c_proto void ERR_new(void);

c_proto void ERR_set_debug(const char * file, int line, const char * func);

c_proto void ERR_set_error(int lib, int reason, const char * fmt, ...);

c_proto extern ASN1_OBJECT * OBJ_dup(const ASN1_OBJECT * a);

c_fwd struct stack_st_X509;

c_fwd struct stack_st_X509_CRL;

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

c_proto extern void PKCS7_free(PKCS7 * a);

c_proto extern void X509_EXTENSION_free(X509_EXTENSION * a);

c_proto int X509v3_get_ext_count(const struct stack_st_X509_EXTENSION * x);

c_proto int X509v3_get_ext_by_NID(const struct stack_st_X509_EXTENSION * x, int nid, int lastpos);

c_proto int X509v3_get_ext_by_OBJ(const struct stack_st_X509_EXTENSION * x, const ASN1_OBJECT * obj, int lastpos);

c_proto int X509v3_get_ext_by_critical(const struct stack_st_X509_EXTENSION * x, int crit, int lastpos);

c_proto const X509_EXTENSION * X509v3_get_ext(const struct stack_st_X509_EXTENSION * x, int loc);

c_proto X509_EXTENSION * X509v3_delete_extension(struct stack_st_X509_EXTENSION * * x, int loc);

c_proto struct stack_st_X509_EXTENSION * X509v3_add_ext(struct stack_st_X509_EXTENSION * * x, const X509_EXTENSION * ex, int loc);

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

c_proto extern void GENERAL_NAME_free(GENERAL_NAME * a);

c_proto extern GENERAL_NAME * GENERAL_NAME_dup(const GENERAL_NAME * a);

c_proto void * X509V3_get_d2i(const struct stack_st_X509_EXTENSION * x, int nid, int * crit, int * idx);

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

c_proto extern void TS_MSG_IMPRINT_free(TS_MSG_IMPRINT * a);

c_proto extern TS_MSG_IMPRINT * TS_MSG_IMPRINT_dup(const TS_MSG_IMPRINT * a);

c_proto extern void TS_STATUS_INFO_free(TS_STATUS_INFO * a);

c_proto extern TS_STATUS_INFO * TS_STATUS_INFO_dup(const TS_STATUS_INFO * a);

c_proto extern void TS_TST_INFO_free(TS_TST_INFO * a);

c_proto extern void TS_ACCURACY_free(TS_ACCURACY * a);

c_proto extern TS_ACCURACY * TS_ACCURACY_dup(const TS_ACCURACY * a);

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

c_fn int TS_RESP_set_status_info(TS_RESP * a, TS_STATUS_INFO * status_info) {
  TS_STATUS_INFO * new_status_info;
  if (a->status_info == status_info)
    return 1;
  new_status_info = TS_STATUS_INFO_dup(status_info);
  if (new_status_info == ((void *)0)) {
    (ERR_new(), ERR_set_debug("crypto/ts/ts_rsp_utils.c", 25, __func__), ERR_set_error)((47), ((47 | (2 << 18L))), ((void *)0));
    return 0;
  }
  TS_STATUS_INFO_free(a->status_info);
  a->status_info = new_status_info;
  return 1;
}

c_fn TS_STATUS_INFO * TS_RESP_get_status_info(TS_RESP * a) {
  return a->status_info;
}

c_fn void TS_RESP_set_tst_info(TS_RESP * a, PKCS7 * p7, TS_TST_INFO * tst_info) {
  if (a->token != p7)
    PKCS7_free(a->token);
  a->token = p7;
  if (a->tst_info != tst_info)
    TS_TST_INFO_free(a->tst_info);
  a->tst_info = tst_info;
}

c_fn PKCS7 * TS_RESP_get_token(TS_RESP * a) {
  return a->token;
}

c_fn TS_TST_INFO * TS_RESP_get_tst_info(TS_RESP * a) {
  return a->tst_info;
}

c_fn int TS_TST_INFO_set_version(TS_TST_INFO * a, long version) {
  return ASN1_INTEGER_set(a->version, version);
}

c_fn long TS_TST_INFO_get_version(const TS_TST_INFO * a) {
  return ASN1_INTEGER_get(a->version);
}

c_fn int TS_TST_INFO_set_policy_id(TS_TST_INFO * a, ASN1_OBJECT * policy) {
  ASN1_OBJECT * new_policy;
  if (a->policy_id == policy)
    return 1;
  new_policy = OBJ_dup(policy);
  if (new_policy == ((void *)0)) {
    (ERR_new(), ERR_set_debug("crypto/ts/ts_rsp_utils.c", 78, __func__), ERR_set_error)((47), ((8 | (2 << 18L))), ((void *)0));
    return 0;
  }
  ASN1_OBJECT_free(a->policy_id);
  a->policy_id = new_policy;
  return 1;
}

c_fn ASN1_OBJECT * TS_TST_INFO_get_policy_id(TS_TST_INFO * a) {
  return a->policy_id;
}

c_fn int TS_TST_INFO_set_msg_imprint(TS_TST_INFO * a, TS_MSG_IMPRINT * msg_imprint) {
  TS_MSG_IMPRINT * new_msg_imprint;
  if (a->msg_imprint == msg_imprint)
    return 1;
  new_msg_imprint = TS_MSG_IMPRINT_dup(msg_imprint);
  if (new_msg_imprint == ((void *)0)) {
    (ERR_new(), ERR_set_debug("crypto/ts/ts_rsp_utils.c", 99, __func__), ERR_set_error)((47), ((47 | (2 << 18L))), ((void *)0));
    return 0;
  }
  TS_MSG_IMPRINT_free(a->msg_imprint);
  a->msg_imprint = new_msg_imprint;
  return 1;
}

c_fn TS_MSG_IMPRINT * TS_TST_INFO_get_msg_imprint(TS_TST_INFO * a) {
  return a->msg_imprint;
}

c_fn int TS_TST_INFO_set_serial(TS_TST_INFO * a, const ASN1_INTEGER * serial) {
  ASN1_INTEGER * new_serial;
  if (a->serial == serial)
    return 1;
  new_serial = ASN1_INTEGER_dup(serial);
  if (new_serial == ((void *)0)) {
    (ERR_new(), ERR_set_debug("crypto/ts/ts_rsp_utils.c", 120, __func__), ERR_set_error)((47), ((13 | (2 << 18L))), ((void *)0));
    return 0;
  }
  ASN1_INTEGER_free(a->serial);
  a->serial = new_serial;
  return 1;
}

c_fn const ASN1_INTEGER * TS_TST_INFO_get_serial(const TS_TST_INFO * a) {
  return a->serial;
}

c_fn int TS_TST_INFO_set_time(TS_TST_INFO * a, const ASN1_GENERALIZEDTIME * gtime) {
  ASN1_GENERALIZEDTIME * new_time;
  if (a->time == gtime)
    return 1;
  new_time = ASN1_STRING_dup(gtime);
  if (new_time == ((void *)0)) {
    (ERR_new(), ERR_set_debug("crypto/ts/ts_rsp_utils.c", 141, __func__), ERR_set_error)((47), ((13 | (2 << 18L))), ((void *)0));
    return 0;
  }
  ASN1_GENERALIZEDTIME_free(a->time);
  a->time = new_time;
  return 1;
}

c_fn const ASN1_GENERALIZEDTIME * TS_TST_INFO_get_time(const TS_TST_INFO * a) {
  return a->time;
}

c_fn int TS_TST_INFO_set_accuracy(TS_TST_INFO * a, TS_ACCURACY * accuracy) {
  TS_ACCURACY * new_accuracy;
  if (a->accuracy == accuracy)
    return 1;
  new_accuracy = TS_ACCURACY_dup(accuracy);
  if (new_accuracy == ((void *)0)) {
    (ERR_new(), ERR_set_debug("crypto/ts/ts_rsp_utils.c", 162, __func__), ERR_set_error)((47), ((47 | (2 << 18L))), ((void *)0));
    return 0;
  }
  TS_ACCURACY_free(a->accuracy);
  a->accuracy = new_accuracy;
  return 1;
}

c_fn TS_ACCURACY * TS_TST_INFO_get_accuracy(TS_TST_INFO * a) {
  return a->accuracy;
}

c_fn int TS_ACCURACY_set_seconds(TS_ACCURACY * a, const ASN1_INTEGER * seconds) {
  ASN1_INTEGER * new_seconds;
  if (a->seconds == seconds)
    return 1;
  new_seconds = ASN1_INTEGER_dup(seconds);
  if (new_seconds == ((void *)0)) {
    (ERR_new(), ERR_set_debug("crypto/ts/ts_rsp_utils.c", 183, __func__), ERR_set_error)((47), ((13 | (2 << 18L))), ((void *)0));
    return 0;
  }
  ASN1_INTEGER_free(a->seconds);
  a->seconds = new_seconds;
  return 1;
}

c_fn const ASN1_INTEGER * TS_ACCURACY_get_seconds(const TS_ACCURACY * a) {
  return a->seconds;
}

c_fn int TS_ACCURACY_set_millis(TS_ACCURACY * a, const ASN1_INTEGER * millis) {
  ASN1_INTEGER * new_millis = ((void *)0);
  if (a->millis == millis)
    return 1;
  if (millis != ((void *)0)) {
    new_millis = ASN1_INTEGER_dup(millis);
    if (new_millis == ((void *)0)) {
      (ERR_new(), ERR_set_debug("crypto/ts/ts_rsp_utils.c", 205, __func__), ERR_set_error)((47), ((13 | (2 << 18L))), ((void *)0));
      return 0;
    }
  }
  ASN1_INTEGER_free(a->millis);
  a->millis = new_millis;
  return 1;
}

c_fn const ASN1_INTEGER * TS_ACCURACY_get_millis(const TS_ACCURACY * a) {
  return a->millis;
}

c_fn int TS_ACCURACY_set_micros(TS_ACCURACY * a, const ASN1_INTEGER * micros) {
  ASN1_INTEGER * new_micros = ((void *)0);
  if (a->micros == micros)
    return 1;
  if (micros != ((void *)0)) {
    new_micros = ASN1_INTEGER_dup(micros);
    if (new_micros == ((void *)0)) {
      (ERR_new(), ERR_set_debug("crypto/ts/ts_rsp_utils.c", 228, __func__), ERR_set_error)((47), ((13 | (2 << 18L))), ((void *)0));
      return 0;
    }
  }
  ASN1_INTEGER_free(a->micros);
  a->micros = new_micros;
  return 1;
}

c_fn const ASN1_INTEGER * TS_ACCURACY_get_micros(const TS_ACCURACY * a) {
  return a->micros;
}

c_fn int TS_TST_INFO_set_ordering(TS_TST_INFO * a, int ordering) {
  a->ordering = ordering ? 255 : 0;
  return 1;
}

c_fn int TS_TST_INFO_get_ordering(const TS_TST_INFO * a) {
  return a->ordering ? 1 : 0;
}

c_fn int TS_TST_INFO_set_nonce(TS_TST_INFO * a, const ASN1_INTEGER * nonce) {
  ASN1_INTEGER * new_nonce;
  if (a->nonce == nonce)
    return 1;
  new_nonce = ASN1_INTEGER_dup(nonce);
  if (new_nonce == ((void *)0)) {
    (ERR_new(), ERR_set_debug("crypto/ts/ts_rsp_utils.c", 261, __func__), ERR_set_error)((47), ((13 | (2 << 18L))), ((void *)0));
    return 0;
  }
  ASN1_INTEGER_free(a->nonce);
  a->nonce = new_nonce;
  return 1;
}

c_fn const ASN1_INTEGER * TS_TST_INFO_get_nonce(const TS_TST_INFO * a) {
  return a->nonce;
}

c_fn int TS_TST_INFO_set_tsa(TS_TST_INFO * a, GENERAL_NAME * tsa) {
  GENERAL_NAME * new_tsa;
  if (a->tsa == tsa)
    return 1;
  new_tsa = GENERAL_NAME_dup(tsa);
  if (new_tsa == ((void *)0)) {
    (ERR_new(), ERR_set_debug("crypto/ts/ts_rsp_utils.c", 282, __func__), ERR_set_error)((47), ((13 | (2 << 18L))), ((void *)0));
    return 0;
  }
  GENERAL_NAME_free(a->tsa);
  a->tsa = new_tsa;
  return 1;
}

c_fn GENERAL_NAME * TS_TST_INFO_get_tsa(TS_TST_INFO * a) {
  return a->tsa;
}

c_fn struct stack_st_X509_EXTENSION * TS_TST_INFO_get_exts(TS_TST_INFO * a) {
  return a->extensions;
}

c_fn void TS_TST_INFO_ext_free(TS_TST_INFO * a) {
  if (!a)
    return;
  OPENSSL_sk_pop_free(ossl_check_X509_EXTENSION_sk_type(a->extensions), ossl_check_X509_EXTENSION_freefunc_type(X509_EXTENSION_free));
  a->extensions = ((void *)0);
}

c_fn int TS_TST_INFO_get_ext_count(TS_TST_INFO * a) {
  return X509v3_get_ext_count(a->extensions);
}

c_fn int TS_TST_INFO_get_ext_by_NID(TS_TST_INFO * a, int nid, int lastpos) {
  return X509v3_get_ext_by_NID(a->extensions, nid, lastpos);
}

c_fn int TS_TST_INFO_get_ext_by_OBJ(TS_TST_INFO * a, const ASN1_OBJECT * obj, int lastpos) {
  return X509v3_get_ext_by_OBJ(a->extensions, obj, lastpos);
}

c_fn int TS_TST_INFO_get_ext_by_critical(TS_TST_INFO * a, int crit, int lastpos) {
  return X509v3_get_ext_by_critical(a->extensions, crit, lastpos);
}

c_fn const X509_EXTENSION * TS_TST_INFO_get_ext(TS_TST_INFO * a, int loc) {
  return X509v3_get_ext(a->extensions, loc);
}

c_fn X509_EXTENSION * TS_TST_INFO_delete_ext(TS_TST_INFO * a, int loc) {
  return X509v3_delete_extension(&a->extensions, loc);
}

c_fn int TS_TST_INFO_add_ext(TS_TST_INFO * a, X509_EXTENSION * ex, int loc) {
  return X509v3_add_ext(&a->extensions, ex, loc) != ((void *)0);
}

c_fn void * TS_TST_INFO_get_ext_d2i(TS_TST_INFO * a, int nid, int * crit, int * idx) {
  return X509V3_get_d2i(a->extensions, nid, crit, idx);
}

c_fn int TS_STATUS_INFO_set_status(TS_STATUS_INFO * a, int i) {
  return ASN1_INTEGER_set(a->status, i);
}

c_fn const ASN1_INTEGER * TS_STATUS_INFO_get0_status(const TS_STATUS_INFO * a) {
  return a->status;
}

c_fn const struct stack_st_ASN1_UTF8STRING * TS_STATUS_INFO_get0_text(const TS_STATUS_INFO * a) {
  return a->text;
}

c_fn const ASN1_BIT_STRING * TS_STATUS_INFO_get0_failure_info(const TS_STATUS_INFO * a) {
  return a->failure_info;
}

c_tu_end sourceTU

end OpenSSL.CryptoTs.TsRspUtils
