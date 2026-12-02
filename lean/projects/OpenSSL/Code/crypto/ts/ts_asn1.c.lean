import C99.DSL

set_option maxRecDepth 2000000
set_option maxHeartbeats 0

namespace OpenSSL.CryptoTs.TsAsn1

open C99

c_tu_begin sourceTU "crypto/ts/ts_asn1.c"


c_typedef unsigned long __uint64_t;

c_typedef long __off_t;

c_typedef long __off64_t;

c_typedef unsigned long size_t;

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

c_fwd struct X509_algor_st;

c_typedef struct X509_algor_st X509_ALGOR;

c_fwd struct X509_name_st;

c_typedef struct X509_name_st X509_NAME;

c_fwd struct ossl_lib_ctx_st;

c_typedef struct ossl_lib_ctx_st OSSL_LIB_CTX;

c_fwd struct _IO_FILE;

c_typedef struct _IO_FILE FILE;

c_fwd struct _IO_marker;

c_fwd struct _IO_codecvt;

c_fwd struct _IO_wide_data;

c_typedef void _IO_lock_t;

c_struct _IO_FILE {
  int _flags;
  char * _IO_read_ptr;
  char * _IO_read_end;
  char * _IO_read_base;
  char * _IO_write_base;
  char * _IO_write_ptr;
  char * _IO_write_end;
  char * _IO_buf_base;
  char * _IO_buf_end;
  char * _IO_save_base;
  char * _IO_backup_base;
  char * _IO_save_end;
  struct _IO_marker * _markers;
  struct _IO_FILE * _chain;
  int _fileno;
  int _flags2 : 24;
  char _short_backupbuf[1];
  __off_t _old_offset;
  unsigned short _cur_column;
  signed char _vtable_offset;
  char _shortbuf[1];
  _IO_lock_t * _lock;
  __off64_t _offset;
  struct _IO_codecvt * _codecvt;
  struct _IO_wide_data * _wide_data;
  struct _IO_FILE * _freeres_list;
  void * _freeres_buf;
  struct _IO_FILE * * _prevchain;
  int _mode;
  int _unused3;
  __uint64_t _total_written;
  char _unused2[8];
};

c_fwd struct stack_st_X509_ALGOR;

c_fwd struct ASN1_TEMPLATE_st;

c_typedef struct ASN1_TEMPLATE_st ASN1_TEMPLATE;

c_fwd struct ASN1_VALUE_st;

c_typedef struct ASN1_VALUE_st ASN1_VALUE;

c_typedef_fn void * d2i_of_void(void * *, const unsigned char * *, long);

c_typedef_fn int i2d_of_void(const void *, unsigned char * *);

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

c_proto extern const ASN1_ITEM * ASN1_OBJECT_it(void);

c_proto size_t ASN1_STRING_get_length(const ASN1_STRING * x);

c_proto const unsigned char * ASN1_STRING_get0_data(const ASN1_STRING * x);

c_proto extern const ASN1_ITEM * ASN1_BIT_STRING_it(void);

c_proto extern const ASN1_ITEM * ASN1_INTEGER_it(void);

c_proto extern const ASN1_ITEM * ASN1_OCTET_STRING_it(void);

c_fwd struct stack_st_ASN1_UTF8STRING;

c_proto extern const ASN1_ITEM * ASN1_UTF8STRING_it(void);

c_proto extern const ASN1_ITEM * ASN1_GENERALIZEDTIME_it(void);

c_proto long ASN1_INTEGER_get(const ASN1_INTEGER * a);

c_proto void * ASN1_item_dup(const ASN1_ITEM * it, const void * x);

c_proto void * ASN1_d2i_fp(void * (*xnew)(void), d2i_of_void * d2i, FILE * in, void * * x);

c_proto int ASN1_i2d_fp(i2d_of_void * i2d, FILE * out, const void * x);

c_proto void * ASN1_d2i_bio(void * (*xnew)(void), d2i_of_void * d2i, BIO * in, void * * x);

c_proto int ASN1_i2d_bio(i2d_of_void * i2d, BIO * out, const void * x);

c_proto ASN1_VALUE * ASN1_item_new(const ASN1_ITEM * it);

c_proto void ASN1_item_free(ASN1_VALUE * val, const ASN1_ITEM * it);

c_proto ASN1_VALUE * ASN1_item_d2i(ASN1_VALUE * * val, const unsigned char * * in, long len, const ASN1_ITEM * it);

c_proto int ASN1_item_i2d(const ASN1_VALUE * val, unsigned char * * out, const ASN1_ITEM * it);

c_proto int OBJ_obj2nid(const ASN1_OBJECT * o);

c_fwd struct stack_st_X509;

c_fwd struct stack_st_X509_CRL;

c_struct X509_algor_st {
  ASN1_OBJECT * algorithm;
  ASN1_TYPE * parameter;
};

c_fwd struct stack_st_X509_EXTENSION;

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

c_proto extern const ASN1_ITEM * PKCS7_it(void);

c_proto long PKCS7_ctrl(PKCS7 * p7, int cmd, long larg, char * parg);

c_proto extern const ASN1_ITEM * X509_ALGOR_it(void);

c_proto extern const ASN1_ITEM * X509_EXTENSION_it(void);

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

c_proto extern const ASN1_ITEM * GENERAL_NAME_it(void);

c_fwd struct TS_msg_imprint_st;

c_typedef struct TS_msg_imprint_st TS_MSG_IMPRINT;

c_fwd struct TS_req_st;

c_typedef struct TS_req_st TS_REQ;

c_fwd struct TS_accuracy_st;

c_typedef struct TS_accuracy_st TS_ACCURACY;

c_fwd struct TS_tst_info_st;

c_typedef struct TS_tst_info_st TS_TST_INFO;

c_fwd struct TS_status_info_st;

c_typedef struct TS_status_info_st TS_STATUS_INFO;

c_fwd struct TS_resp_st;

c_typedef struct TS_resp_st TS_RESP;

c_proto extern TS_REQ * TS_REQ_new(void);

c_proto extern TS_REQ * d2i_TS_REQ(TS_REQ * * a, const unsigned char * * in, long len);

c_proto extern int i2d_TS_REQ(const TS_REQ * a, unsigned char * * out);

c_proto extern TS_MSG_IMPRINT * TS_MSG_IMPRINT_new(void);

c_proto extern TS_MSG_IMPRINT * d2i_TS_MSG_IMPRINT(TS_MSG_IMPRINT * * a, const unsigned char * * in, long len);

c_proto extern int i2d_TS_MSG_IMPRINT(const TS_MSG_IMPRINT * a, unsigned char * * out);

c_proto extern TS_RESP * TS_RESP_new(void);

c_proto extern TS_RESP * d2i_TS_RESP(TS_RESP * * a, const unsigned char * * in, long len);

c_proto extern int i2d_TS_RESP(const TS_RESP * a, unsigned char * * out);

c_proto extern TS_TST_INFO * TS_TST_INFO_new(void);

c_proto extern void TS_TST_INFO_free(TS_TST_INFO * a);

c_proto extern TS_TST_INFO * d2i_TS_TST_INFO(TS_TST_INFO * * a, const unsigned char * * in, long len);

c_proto extern int i2d_TS_TST_INFO(const TS_TST_INFO * a, unsigned char * * out);

c_proto TS_TST_INFO * PKCS7_to_TS_TST_INFO(PKCS7 * token);

c_proto void ERR_new(void);

c_proto void ERR_set_debug(const char * file, int line, const char * func);

c_proto void ERR_set_error(int lib, int reason, const char * fmt, ...);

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

c_proto extern const ASN1_ITEM * ASN1_FBOOLEAN_it(void);

c_struct TS_msg_imprint_st {
  X509_ALGOR * hash_algo;
  ASN1_OCTET_STRING * hashed_msg;
};

c_struct TS_resp_st {
  TS_STATUS_INFO * status_info;
  PKCS7 * token;
  TS_TST_INFO * tst_info;
};

c_struct TS_req_st {
  ASN1_INTEGER * version;
  TS_MSG_IMPRINT * msg_imprint;
  ASN1_OBJECT * policy_id;
  ASN1_INTEGER * nonce;
  ASN1_BOOLEAN cert_req;
  struct stack_st_X509_EXTENSION * extensions;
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

c_global static const ASN1_TEMPLATE TS_MSG_IMPRINT_seq_tt[2] = { { (0), (0), __builtin_offsetof(TS_MSG_IMPRINT, hash_algo), "hash_algo", (X509_ALGOR_it) }, { (0), (0), __builtin_offsetof(TS_MSG_IMPRINT, hashed_msg), "hashed_msg", (ASN1_OCTET_STRING_it) } };

c_fn static const ASN1_ITEM * TS_MSG_IMPRINT_it(void) {
  static const ASN1_ITEM local_it = { 1, 16, TS_MSG_IMPRINT_seq_tt, (sizeof((TS_MSG_IMPRINT_seq_tt))) / (sizeof(ASN1_TEMPLATE)), ((void *)0), (sizeof(TS_MSG_IMPRINT)), "TS_MSG_IMPRINT" };
  return &local_it;
}

c_fn TS_MSG_IMPRINT * d2i_TS_MSG_IMPRINT(TS_MSG_IMPRINT * * a, const unsigned char * * in, long len) {
  return (TS_MSG_IMPRINT *)ASN1_item_d2i((ASN1_VALUE * *)a, in, len, (TS_MSG_IMPRINT_it()));
}

c_fn int i2d_TS_MSG_IMPRINT(const TS_MSG_IMPRINT * a, unsigned char * * out) {
  return ASN1_item_i2d((const ASN1_VALUE *)a, out, (TS_MSG_IMPRINT_it()));
}

c_fn TS_MSG_IMPRINT * TS_MSG_IMPRINT_new(void) {
  return (TS_MSG_IMPRINT *)ASN1_item_new((TS_MSG_IMPRINT_it()));
}

c_fn void TS_MSG_IMPRINT_free(TS_MSG_IMPRINT * a) {
  ASN1_item_free((ASN1_VALUE *)a, (TS_MSG_IMPRINT_it()));
}

c_fn TS_MSG_IMPRINT * TS_MSG_IMPRINT_dup(const TS_MSG_IMPRINT * x) {
  return ASN1_item_dup((TS_MSG_IMPRINT_it()), x);
}

c_fn TS_MSG_IMPRINT * d2i_TS_MSG_IMPRINT_bio(BIO * bp, TS_MSG_IMPRINT * * a) {
  return ((TS_MSG_IMPRINT *)ASN1_d2i_bio(((void *(*)(void))(1 ? TS_MSG_IMPRINT_new : ((TS_MSG_IMPRINT *(*)(void))0))), ((d2i_of_void *)(1 ? d2i_TS_MSG_IMPRINT : ((TS_MSG_IMPRINT *(*)(TS_MSG_IMPRINT **, const unsigned char **, long))0))), bp, ((void * *)(1 ? a : (TS_MSG_IMPRINT * *)0))));
}

c_fn int i2d_TS_MSG_IMPRINT_bio(BIO * bp, const TS_MSG_IMPRINT * a) {
  return (ASN1_i2d_bio(((i2d_of_void *)(1 ? i2d_TS_MSG_IMPRINT : ((int (*)(const TS_MSG_IMPRINT *, unsigned char **))0))), bp, ((void *)(1 ? a : (const TS_MSG_IMPRINT *)0))));
}

c_fn TS_MSG_IMPRINT * d2i_TS_MSG_IMPRINT_fp(FILE * fp, TS_MSG_IMPRINT * * a) {
  return ((TS_MSG_IMPRINT *)ASN1_d2i_fp(((void *(*)(void))(1 ? TS_MSG_IMPRINT_new : ((TS_MSG_IMPRINT *(*)(void))0))), ((d2i_of_void *)(1 ? d2i_TS_MSG_IMPRINT : ((TS_MSG_IMPRINT *(*)(TS_MSG_IMPRINT **, const unsigned char **, long))0))), fp, ((void * *)(1 ? a : (TS_MSG_IMPRINT * *)0))));
}

c_fn int i2d_TS_MSG_IMPRINT_fp(FILE * fp, const TS_MSG_IMPRINT * a) {
  return (ASN1_i2d_fp(((i2d_of_void *)(1 ? i2d_TS_MSG_IMPRINT : ((int (*)(const TS_MSG_IMPRINT *, unsigned char **))0))), fp, ((void *)(1 ? a : (const TS_MSG_IMPRINT *)0))));
}

c_global static const ASN1_TEMPLATE TS_REQ_seq_tt[6] = { { (0), (0), __builtin_offsetof(TS_REQ, version), "version", (ASN1_INTEGER_it) }, { (0), (0), __builtin_offsetof(TS_REQ, msg_imprint), "msg_imprint", (TS_MSG_IMPRINT_it) }, { ((1)), (0), __builtin_offsetof(TS_REQ, policy_id), "policy_id", (ASN1_OBJECT_it) }, { ((1)), (0), __builtin_offsetof(TS_REQ, nonce), "nonce", (ASN1_INTEGER_it) }, { ((1)), (0), __builtin_offsetof(TS_REQ, cert_req), "cert_req", (ASN1_FBOOLEAN_it) }, { (((1 << 3) | (2 << 6)) | ((2 << 1) | (1))), (0), __builtin_offsetof(TS_REQ, extensions), "extensions", (X509_EXTENSION_it) } };

c_fn static const ASN1_ITEM * TS_REQ_it(void) {
  static const ASN1_ITEM local_it = { 1, 16, TS_REQ_seq_tt, (sizeof((TS_REQ_seq_tt))) / (sizeof(ASN1_TEMPLATE)), ((void *)0), (sizeof(TS_REQ)), "TS_REQ" };
  return &local_it;
}

c_fn TS_REQ * d2i_TS_REQ(TS_REQ * * a, const unsigned char * * in, long len) {
  return (TS_REQ *)ASN1_item_d2i((ASN1_VALUE * *)a, in, len, (TS_REQ_it()));
}

c_fn int i2d_TS_REQ(const TS_REQ * a, unsigned char * * out) {
  return ASN1_item_i2d((const ASN1_VALUE *)a, out, (TS_REQ_it()));
}

c_fn TS_REQ * TS_REQ_new(void) {
  return (TS_REQ *)ASN1_item_new((TS_REQ_it()));
}

c_fn void TS_REQ_free(TS_REQ * a) {
  ASN1_item_free((ASN1_VALUE *)a, (TS_REQ_it()));
}

c_fn TS_REQ * TS_REQ_dup(const TS_REQ * x) {
  return ASN1_item_dup((TS_REQ_it()), x);
}

c_fn TS_REQ * d2i_TS_REQ_bio(BIO * bp, TS_REQ * * a) {
  return ((TS_REQ *)ASN1_d2i_bio(((void *(*)(void))(1 ? TS_REQ_new : ((TS_REQ *(*)(void))0))), ((d2i_of_void *)(1 ? d2i_TS_REQ : ((TS_REQ *(*)(TS_REQ **, const unsigned char **, long))0))), bp, ((void * *)(1 ? a : (TS_REQ * *)0))));
}

c_fn int i2d_TS_REQ_bio(BIO * bp, const TS_REQ * a) {
  return (ASN1_i2d_bio(((i2d_of_void *)(1 ? i2d_TS_REQ : ((int (*)(const TS_REQ *, unsigned char **))0))), bp, ((void *)(1 ? a : (const TS_REQ *)0))));
}

c_fn TS_REQ * d2i_TS_REQ_fp(FILE * fp, TS_REQ * * a) {
  return ((TS_REQ *)ASN1_d2i_fp(((void *(*)(void))(1 ? TS_REQ_new : ((TS_REQ *(*)(void))0))), ((d2i_of_void *)(1 ? d2i_TS_REQ : ((TS_REQ *(*)(TS_REQ **, const unsigned char **, long))0))), fp, ((void * *)(1 ? a : (TS_REQ * *)0))));
}

c_fn int i2d_TS_REQ_fp(FILE * fp, const TS_REQ * a) {
  return (ASN1_i2d_fp(((i2d_of_void *)(1 ? i2d_TS_REQ : ((int (*)(const TS_REQ *, unsigned char **))0))), fp, ((void *)(1 ? a : (const TS_REQ *)0))));
}

c_global static const ASN1_TEMPLATE TS_ACCURACY_seq_tt[3] = { { ((1)), (0), __builtin_offsetof(TS_ACCURACY, seconds), "seconds", (ASN1_INTEGER_it) }, { (((1 << 3) | (2 << 6)) | ((1))), (0), __builtin_offsetof(TS_ACCURACY, millis), "millis", (ASN1_INTEGER_it) }, { (((1 << 3) | (2 << 6)) | ((1))), (1), __builtin_offsetof(TS_ACCURACY, micros), "micros", (ASN1_INTEGER_it) } };

c_fn static const ASN1_ITEM * TS_ACCURACY_it(void) {
  static const ASN1_ITEM local_it = { 1, 16, TS_ACCURACY_seq_tt, (sizeof((TS_ACCURACY_seq_tt))) / (sizeof(ASN1_TEMPLATE)), ((void *)0), (sizeof(TS_ACCURACY)), "TS_ACCURACY" };
  return &local_it;
}

c_fn TS_ACCURACY * d2i_TS_ACCURACY(TS_ACCURACY * * a, const unsigned char * * in, long len) {
  return (TS_ACCURACY *)ASN1_item_d2i((ASN1_VALUE * *)a, in, len, (TS_ACCURACY_it()));
}

c_fn int i2d_TS_ACCURACY(const TS_ACCURACY * a, unsigned char * * out) {
  return ASN1_item_i2d((const ASN1_VALUE *)a, out, (TS_ACCURACY_it()));
}

c_fn TS_ACCURACY * TS_ACCURACY_new(void) {
  return (TS_ACCURACY *)ASN1_item_new((TS_ACCURACY_it()));
}

c_fn void TS_ACCURACY_free(TS_ACCURACY * a) {
  ASN1_item_free((ASN1_VALUE *)a, (TS_ACCURACY_it()));
}

c_fn TS_ACCURACY * TS_ACCURACY_dup(const TS_ACCURACY * x) {
  return ASN1_item_dup((TS_ACCURACY_it()), x);
}

c_global static const ASN1_TEMPLATE TS_TST_INFO_seq_tt[10] = {
  { (0), (0), __builtin_offsetof(TS_TST_INFO, version), "version", (ASN1_INTEGER_it) }, { (0), (0), __builtin_offsetof(TS_TST_INFO, policy_id), "policy_id", (ASN1_OBJECT_it) }, { (0), (0), __builtin_offsetof(TS_TST_INFO, msg_imprint), "msg_imprint", (TS_MSG_IMPRINT_it) }, { (0), (0), __builtin_offsetof(TS_TST_INFO, serial), "serial", (ASN1_INTEGER_it) }, { (0), (0), __builtin_offsetof(TS_TST_INFO, time), "time", (ASN1_GENERALIZEDTIME_it) }, { ((1)), (0), __builtin_offsetof(TS_TST_INFO, accuracy), "accuracy", (TS_ACCURACY_it) }, { ((1)), (0), __builtin_offsetof(TS_TST_INFO, ordering), "ordering", (ASN1_FBOOLEAN_it) }, { ((1)), (0), __builtin_offsetof(TS_TST_INFO, nonce), "nonce", (ASN1_INTEGER_it) },
  { (((2 << 3) | (2 << 6)) | ((1))), (0), __builtin_offsetof(TS_TST_INFO, tsa), "tsa", (GENERAL_NAME_it) }, { (((1 << 3) | (2 << 6)) | ((2 << 1) | (1))), (1), __builtin_offsetof(TS_TST_INFO, extensions), "extensions", (X509_EXTENSION_it) }
};

c_fn static const ASN1_ITEM * TS_TST_INFO_it(void) {
  static const ASN1_ITEM local_it = { 1, 16, TS_TST_INFO_seq_tt, (sizeof((TS_TST_INFO_seq_tt))) / (sizeof(ASN1_TEMPLATE)), ((void *)0), (sizeof(TS_TST_INFO)), "TS_TST_INFO" };
  return &local_it;
}

c_fn TS_TST_INFO * d2i_TS_TST_INFO(TS_TST_INFO * * a, const unsigned char * * in, long len) {
  return (TS_TST_INFO *)ASN1_item_d2i((ASN1_VALUE * *)a, in, len, (TS_TST_INFO_it()));
}

c_fn int i2d_TS_TST_INFO(const TS_TST_INFO * a, unsigned char * * out) {
  return ASN1_item_i2d((const ASN1_VALUE *)a, out, (TS_TST_INFO_it()));
}

c_fn TS_TST_INFO * TS_TST_INFO_new(void) {
  return (TS_TST_INFO *)ASN1_item_new((TS_TST_INFO_it()));
}

c_fn void TS_TST_INFO_free(TS_TST_INFO * a) {
  ASN1_item_free((ASN1_VALUE *)a, (TS_TST_INFO_it()));
}

c_fn TS_TST_INFO * TS_TST_INFO_dup(const TS_TST_INFO * x) {
  return ASN1_item_dup((TS_TST_INFO_it()), x);
}

c_fn TS_TST_INFO * d2i_TS_TST_INFO_bio(BIO * bp, TS_TST_INFO * * a) {
  return ((TS_TST_INFO *)ASN1_d2i_bio(((void *(*)(void))(1 ? TS_TST_INFO_new : ((TS_TST_INFO *(*)(void))0))), ((d2i_of_void *)(1 ? d2i_TS_TST_INFO : ((TS_TST_INFO *(*)(TS_TST_INFO **, const unsigned char **, long))0))), bp, ((void * *)(1 ? a : (TS_TST_INFO * *)0))));
}

c_fn int i2d_TS_TST_INFO_bio(BIO * bp, const TS_TST_INFO * a) {
  return (ASN1_i2d_bio(((i2d_of_void *)(1 ? i2d_TS_TST_INFO : ((int (*)(const TS_TST_INFO *, unsigned char **))0))), bp, ((void *)(1 ? a : (const TS_TST_INFO *)0))));
}

c_fn TS_TST_INFO * d2i_TS_TST_INFO_fp(FILE * fp, TS_TST_INFO * * a) {
  return ((TS_TST_INFO *)ASN1_d2i_fp(((void *(*)(void))(1 ? TS_TST_INFO_new : ((TS_TST_INFO *(*)(void))0))), ((d2i_of_void *)(1 ? d2i_TS_TST_INFO : ((TS_TST_INFO *(*)(TS_TST_INFO **, const unsigned char **, long))0))), fp, ((void * *)(1 ? a : (TS_TST_INFO * *)0))));
}

c_fn int i2d_TS_TST_INFO_fp(FILE * fp, const TS_TST_INFO * a) {
  return (ASN1_i2d_fp(((i2d_of_void *)(1 ? i2d_TS_TST_INFO : ((int (*)(const TS_TST_INFO *, unsigned char **))0))), fp, ((void *)(1 ? a : (const TS_TST_INFO *)0))));
}

c_global static const ASN1_TEMPLATE TS_STATUS_INFO_seq_tt[3] = { { (0), (0), __builtin_offsetof(TS_STATUS_INFO, status), "status", (ASN1_INTEGER_it) }, { ((2 << 1) | (1)), (0), __builtin_offsetof(TS_STATUS_INFO, text), "text", (ASN1_UTF8STRING_it) }, { ((1)), (0), __builtin_offsetof(TS_STATUS_INFO, failure_info), "failure_info", (ASN1_BIT_STRING_it) } };

c_fn static const ASN1_ITEM * TS_STATUS_INFO_it(void) {
  static const ASN1_ITEM local_it = { 1, 16, TS_STATUS_INFO_seq_tt, (sizeof((TS_STATUS_INFO_seq_tt))) / (sizeof(ASN1_TEMPLATE)), ((void *)0), (sizeof(TS_STATUS_INFO)), "TS_STATUS_INFO" };
  return &local_it;
}

c_fn TS_STATUS_INFO * d2i_TS_STATUS_INFO(TS_STATUS_INFO * * a, const unsigned char * * in, long len) {
  return (TS_STATUS_INFO *)ASN1_item_d2i((ASN1_VALUE * *)a, in, len, (TS_STATUS_INFO_it()));
}

c_fn int i2d_TS_STATUS_INFO(const TS_STATUS_INFO * a, unsigned char * * out) {
  return ASN1_item_i2d((const ASN1_VALUE *)a, out, (TS_STATUS_INFO_it()));
}

c_fn TS_STATUS_INFO * TS_STATUS_INFO_new(void) {
  return (TS_STATUS_INFO *)ASN1_item_new((TS_STATUS_INFO_it()));
}

c_fn void TS_STATUS_INFO_free(TS_STATUS_INFO * a) {
  ASN1_item_free((ASN1_VALUE *)a, (TS_STATUS_INFO_it()));
}

c_fn TS_STATUS_INFO * TS_STATUS_INFO_dup(const TS_STATUS_INFO * x) {
  return ASN1_item_dup((TS_STATUS_INFO_it()), x);
}

c_fn static int ts_resp_set_tst_info(TS_RESP * a) {
  long status;
  status = ASN1_INTEGER_get(a->status_info->status);
  if (a->token) {
    if (status != 0 && status != 1) {
      (ERR_new(), ERR_set_debug("crypto/ts/ts_asn1.c", 141, __func__), ERR_set_error)((47), (131), ((void *)0));
      return 0;
    }
    TS_TST_INFO_free(a->tst_info);
    a->tst_info = PKCS7_to_TS_TST_INFO(a->token);
    if (!a->tst_info) {
      (ERR_new(), ERR_set_debug("crypto/ts/ts_asn1.c", 147, __func__), ERR_set_error)((47), (129), ((void *)0));
      return 0;
    }
  } else
    if (status == 0 || status == 1) {
      (ERR_new(), ERR_set_debug("crypto/ts/ts_asn1.c", 151, __func__), ERR_set_error)((47), (130), ((void *)0));
      return 0;
    }
  return 1;
}

c_fn static int ts_resp_cb(int op, ASN1_VALUE * * pval, const ASN1_ITEM * it, void * exarg) {
  TS_RESP * ts_resp = (TS_RESP *)*pval;
  if (op == 1) {
    ts_resp->tst_info = ((void *)0);
  } else
    if (op == 3) {
      TS_TST_INFO_free(ts_resp->tst_info);
    } else
      if (op == 5) {
        if (ts_resp_set_tst_info(ts_resp) == 0)
          return 0;
      }
  return 1;
}

c_global static const ASN1_AUX TS_RESP_aux = { ((void *)0), 0, 0, 0, ts_resp_cb, 0, ((void *)0) };

c_global static const ASN1_TEMPLATE TS_RESP_seq_tt[2] = { { (0), (0), __builtin_offsetof(TS_RESP, status_info), "status_info", (TS_STATUS_INFO_it) }, { ((1)), (0), __builtin_offsetof(TS_RESP, token), "token", (PKCS7_it) } };

c_fn static const ASN1_ITEM * TS_RESP_it(void) {
  static const ASN1_ITEM local_it = { 1, 16, TS_RESP_seq_tt, (sizeof((TS_RESP_seq_tt))) / (sizeof(ASN1_TEMPLATE)), &TS_RESP_aux, (sizeof(TS_RESP)), "TS_RESP" };
  return &local_it;
}

c_fn TS_RESP * d2i_TS_RESP(TS_RESP * * a, const unsigned char * * in, long len) {
  return (TS_RESP *)ASN1_item_d2i((ASN1_VALUE * *)a, in, len, (TS_RESP_it()));
}

c_fn int i2d_TS_RESP(const TS_RESP * a, unsigned char * * out) {
  return ASN1_item_i2d((const ASN1_VALUE *)a, out, (TS_RESP_it()));
}

c_fn TS_RESP * TS_RESP_new(void) {
  return (TS_RESP *)ASN1_item_new((TS_RESP_it()));
}

c_fn void TS_RESP_free(TS_RESP * a) {
  ASN1_item_free((ASN1_VALUE *)a, (TS_RESP_it()));
}

c_fn TS_RESP * TS_RESP_dup(const TS_RESP * x) {
  return ASN1_item_dup((TS_RESP_it()), x);
}

c_fn TS_RESP * d2i_TS_RESP_bio(BIO * bp, TS_RESP * * a) {
  return ((TS_RESP *)ASN1_d2i_bio(((void *(*)(void))(1 ? TS_RESP_new : ((TS_RESP *(*)(void))0))), ((d2i_of_void *)(1 ? d2i_TS_RESP : ((TS_RESP *(*)(TS_RESP **, const unsigned char **, long))0))), bp, ((void * *)(1 ? a : (TS_RESP * *)0))));
}

c_fn int i2d_TS_RESP_bio(BIO * bp, const TS_RESP * a) {
  return (ASN1_i2d_bio(((i2d_of_void *)(1 ? i2d_TS_RESP : ((int (*)(const TS_RESP *, unsigned char **))0))), bp, ((void *)(1 ? a : (const TS_RESP *)0))));
}

c_fn TS_RESP * d2i_TS_RESP_fp(FILE * fp, TS_RESP * * a) {
  return ((TS_RESP *)ASN1_d2i_fp(((void *(*)(void))(1 ? TS_RESP_new : ((TS_RESP *(*)(void))0))), ((d2i_of_void *)(1 ? d2i_TS_RESP : ((TS_RESP *(*)(TS_RESP **, const unsigned char **, long))0))), fp, ((void * *)(1 ? a : (TS_RESP * *)0))));
}

c_fn int i2d_TS_RESP_fp(FILE * fp, const TS_RESP * a) {
  return (ASN1_i2d_fp(((i2d_of_void *)(1 ? i2d_TS_RESP : ((int (*)(const TS_RESP *, unsigned char **))0))), fp, ((void *)(1 ? a : (const TS_RESP *)0))));
}

c_fn TS_TST_INFO * PKCS7_to_TS_TST_INFO(PKCS7 * token) {
  PKCS7_SIGNED * pkcs7_signed;
  PKCS7 * enveloped;
  ASN1_TYPE * tst_info_wrapper;
  ASN1_OCTET_STRING * tst_info_der;
  const unsigned char * p;
  size_t len;
  if (!(OBJ_obj2nid((token)->type) == 22)) {
    (ERR_new(), ERR_set_debug("crypto/ts/ts_asn1.c", 214, __func__), ERR_set_error)((47), (132), ((void *)0));
    return ((void *)0);
  }
  if (PKCS7_ctrl(token, 2, 0, ((void *)0))) {
    (ERR_new(), ERR_set_debug("crypto/ts/ts_asn1.c", 218, __func__), ERR_set_error)((47), (134), ((void *)0));
    return ((void *)0);
  }
  pkcs7_signed = token->d.sign;
  enveloped = pkcs7_signed->contents;
  if (OBJ_obj2nid(enveloped->type) != 207) {
    (ERR_new(), ERR_set_debug("crypto/ts/ts_asn1.c", 224, __func__), ERR_set_error)((47), (132), ((void *)0));
    return ((void *)0);
  }
  tst_info_wrapper = enveloped->d.other;
  if (tst_info_wrapper->type != 4) {
    (ERR_new(), ERR_set_debug("crypto/ts/ts_asn1.c", 229, __func__), ERR_set_error)((47), (133), ((void *)0));
    return ((void *)0);
  }
  tst_info_der = tst_info_wrapper->value.octet_string;
  p = ASN1_STRING_get0_data(tst_info_der);
  len = ASN1_STRING_get_length(tst_info_der);
  if (len > 2147483647) {
    (ERR_new(), ERR_set_debug("crypto/ts/ts_asn1.c", 236, __func__), ERR_set_error)((47), (133), ((void *)0));
    return ((void *)0);
  }
  return d2i_TS_TST_INFO(((void *)0), &p, (int)len);
}

c_tu_end sourceTU

end OpenSSL.CryptoTs.TsAsn1
