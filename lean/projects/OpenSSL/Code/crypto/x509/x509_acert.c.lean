import C99.DSL

set_option maxRecDepth 2000000
set_option maxHeartbeats 0

namespace OpenSSL.CryptoX509.X509Acert

open C99

c_tu_begin sourceTU "crypto/x509/x509_acert.c"


c_typedef unsigned long size_t;

c_pp "extern int strncmp(const char *, const char *, size_t) __attribute__((nothrow, pure, nonnull(1, 2)));"
c_proto extern int strncmp(const char * __s1, const char * __s2, size_t __n);

c_pp "extern unsigned long strlen(const char *) __attribute__((nothrow, pure, nonnull(1)));"
c_proto extern unsigned long strlen(const char * __s);

c_typedef unsigned long __uint64_t;

c_typedef long __off_t;

c_typedef long __off64_t;

c_proto int ossl_ctype_check(int c, unsigned int mask);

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

c_fwd struct stack_st;

c_typedef struct stack_st OPENSSL_STACK;

c_proto int OPENSSL_sk_num(const OPENSSL_STACK * arg0);

c_proto void * OPENSSL_sk_value(const OPENSSL_STACK * arg0, int arg1);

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

c_fwd struct bio_st;

c_typedef struct bio_st BIO;

c_fwd struct evp_cipher_st;

c_typedef struct evp_cipher_st EVP_CIPHER;

c_fwd struct X509_algor_st;

c_typedef struct X509_algor_st X509_ALGOR;

c_fwd struct X509_name_st;

c_typedef struct X509_name_st X509_NAME;

c_fwd struct conf_st;

c_typedef struct conf_st CONF;

c_fwd struct ossl_lib_ctx_st;

c_typedef struct ossl_lib_ctx_st OSSL_LIB_CTX;

c_typedef_fn int pem_password_cb(char *, int, int, void *);

c_proto void CRYPTO_free(void * ptr, const char * file, int line);

c_fwd struct bio_method_st;

c_typedef struct bio_method_st BIO_METHOD;

c_proto const BIO_METHOD * BIO_s_file(void);

c_proto BIO * BIO_new(const BIO_METHOD * type);

c_proto int BIO_free(BIO * a);

c_proto long BIO_ctrl(BIO * bp, int cmd, long larg, void * parg);

c_fwd struct ASN1_TEMPLATE_st;

c_typedef struct ASN1_TEMPLATE_st ASN1_TEMPLATE;

c_fwd struct ASN1_VALUE_st;

c_typedef struct ASN1_VALUE_st ASN1_VALUE;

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

c_proto extern void ASN1_TYPE_free(ASN1_TYPE * a);

c_proto extern int i2d_ASN1_TYPE(const ASN1_TYPE * a, unsigned char * * out);

c_proto extern const ASN1_ITEM * ASN1_OBJECT_it(void);

c_proto extern const ASN1_ITEM * ASN1_BIT_STRING_it(void);

c_proto extern const ASN1_ITEM * ASN1_INTEGER_it(void);

c_proto extern const ASN1_ITEM * ASN1_ENUMERATED_it(void);

c_proto long ASN1_INTEGER_get(const ASN1_INTEGER * a);

c_proto long ASN1_ENUMERATED_get(const ASN1_ENUMERATED * a);

c_proto void * ASN1_item_dup(const ASN1_ITEM * it, const void * x);

c_proto ASN1_VALUE * ASN1_item_new(const ASN1_ITEM * it);

c_proto void ASN1_item_free(ASN1_VALUE * val, const ASN1_ITEM * it);

c_proto ASN1_VALUE * ASN1_item_d2i(ASN1_VALUE * * val, const unsigned char * * in, long len, const ASN1_ITEM * it);

c_proto int ASN1_item_i2d(const ASN1_VALUE * val, unsigned char * * out, const ASN1_ITEM * it);

c_proto ASN1_TYPE * ASN1_generate_nconf(const char * str, CONF * nconf);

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

c_proto void ERR_new(void);

c_proto void ERR_set_debug(const char * file, int line, const char * func);

c_proto void ERR_set_error(int lib, int reason, const char * fmt, ...);

c_proto int OBJ_obj2nid(const ASN1_OBJECT * o);

c_struct X509_algor_st {
  ASN1_OBJECT * algorithm;
  ASN1_TYPE * parameter;
};

c_struct X509_val_st {
  ASN1_TIME * notBefore;
  ASN1_TIME * notAfter;
};

c_typedef struct X509_val_st X509_VAL;

c_fwd struct stack_st_X509_EXTENSION;

c_typedef struct stack_st_X509_EXTENSION X509_EXTENSIONS;

c_fwd struct x509_attributes_st;

c_typedef struct x509_attributes_st X509_ATTRIBUTE;

c_fwd struct stack_st_X509_ATTRIBUTE;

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

c_fwd union lh_CONF_VALUE_dummy;

c_union lh_CONF_VALUE_dummy {
  void * d1;
  unsigned long d2;
  int d3;
};

c_struct lhash_st_CONF_VALUE {
  union lh_CONF_VALUE_dummy dummy;
};

c_fwd struct conf_method_st;

c_typedef struct conf_method_st CONF_METHOD;

c_struct conf_method_st {
  const char * name;
  CONF * (*create)(CONF_METHOD *);
  int (*init)(CONF *);
  int (*destroy)(CONF *);
  int (*destroy_data)(CONF *);
  int (*load_bio)(CONF *, BIO *, long *);
  int (*dump)(const CONF *, BIO *);
  int (*is_number)(const CONF *, char);
  int (*to_int)(const CONF *, char);
  int (*load)(CONF *, const char *, long *);
};

c_struct conf_st {
  CONF_METHOD * meth;
  void * meth_data;
  struct lhash_st_CONF_VALUE * data;
  int flag_dollarid;
  int flag_abspath;
  char * includedir;
  OSSL_LIB_CTX * libctx;
};

c_proto struct stack_st_CONF_VALUE * NCONF_get_section(const CONF * conf, const char * section);

c_proto extern const ASN1_ITEM * X509_ALGOR_it(void);

c_proto extern const ASN1_ITEM * X509_VAL_it(void);

c_proto extern const ASN1_ITEM * X509_ATTRIBUTE_it(void);

c_proto extern const ASN1_ITEM * X509_EXTENSION_it(void);

c_proto int X509at_get_attr_count(const struct stack_st_X509_ATTRIBUTE * x);

c_proto int X509at_get_attr_by_NID(const struct stack_st_X509_ATTRIBUTE * x, int nid, int lastpos);

c_proto int X509at_get_attr_by_OBJ(const struct stack_st_X509_ATTRIBUTE * sk, const ASN1_OBJECT * obj, int lastpos);

c_proto X509_ATTRIBUTE * X509at_get_attr(const struct stack_st_X509_ATTRIBUTE * x, int loc);

c_proto X509_ATTRIBUTE * X509at_delete_attr(struct stack_st_X509_ATTRIBUTE * x, int loc);

c_proto struct stack_st_X509_ATTRIBUTE * X509at_add1_attr(struct stack_st_X509_ATTRIBUTE * * x, X509_ATTRIBUTE * attr);

c_proto struct stack_st_X509_ATTRIBUTE * X509at_add1_attr_by_OBJ(struct stack_st_X509_ATTRIBUTE * * x, const ASN1_OBJECT * obj, int type, const unsigned char * bytes, int len);

c_proto struct stack_st_X509_ATTRIBUTE * X509at_add1_attr_by_NID(struct stack_st_X509_ATTRIBUTE * * x, int nid, int type, const unsigned char * bytes, int len);

c_proto struct stack_st_X509_ATTRIBUTE * X509at_add1_attr_by_txt(struct stack_st_X509_ATTRIBUTE * * x, const char * attrname, int type, const unsigned char * bytes, int len);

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

c_fwd struct stack_st_GENERAL_NAME;

c_pp "__attribute__((unused))"
c_fn static inline const OPENSSL_STACK * ossl_check_const_GENERAL_NAME_sk_type(const struct stack_st_GENERAL_NAME * sk) {
  return (const OPENSSL_STACK *)sk;
}

c_typedef struct stack_st_GENERAL_NAME GENERAL_NAMES;

c_proto extern const ASN1_ITEM * GENERAL_NAME_it(void);

c_proto void * X509V3_get_d2i(const struct stack_st_X509_EXTENSION * x, int nid, int * crit, int * idx);

c_proto int X509V3_add1_i2d(struct stack_st_X509_EXTENSION * * x, int nid, void * value, int crit, unsigned long flags);

c_proto int PEM_bytes_read_bio(unsigned char * * pdata, long * plen, char * * pnm, const char * name, BIO * bp, pem_password_cb * cb, void * u);

c_proto int PEM_ASN1_write_bio(i2d_of_void * i2d, const char * name, BIO * bp, const void * x, const EVP_CIPHER * enc, const unsigned char * kstr, int klen, pem_password_cb * cb, void * u);

c_proto int PEM_ASN1_write(i2d_of_void * i2d, const char * name, FILE * fp, const void * x, const EVP_CIPHER * enc, const unsigned char * kstr, int klen, pem_password_cb * callback, void * u);

c_fwd struct X509_acert_st;

c_typedef struct X509_acert_st X509_ACERT;

c_fwd struct X509_acert_info_st;

c_typedef struct X509_acert_info_st X509_ACERT_INFO;

c_fwd struct ossl_object_digest_info_st;

c_typedef struct ossl_object_digest_info_st OSSL_OBJECT_DIGEST_INFO;

c_fwd struct ossl_issuer_serial_st;

c_typedef struct ossl_issuer_serial_st OSSL_ISSUER_SERIAL;

c_fwd struct X509_acert_issuer_v2form_st;

c_typedef struct X509_acert_issuer_v2form_st X509_ACERT_ISSUER_V2FORM;

c_proto extern X509_ACERT * d2i_X509_ACERT(X509_ACERT * * a, const unsigned char * * in, long len);

c_proto extern int i2d_X509_ACERT(const X509_ACERT * a, unsigned char * * out);

c_proto extern const ASN1_ITEM * X509_ACERT_it(void);

c_proto extern const ASN1_ITEM * X509_ACERT_INFO_it(void);

c_proto int X509_ACERT_add1_attr_by_txt(X509_ACERT * x, const char * attrname, int type, const unsigned char * bytes, int len);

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

c_struct ossl_object_digest_info_st {
  ASN1_ENUMERATED digestedObjectType;
  ASN1_OBJECT * otherObjectTypeID;
  X509_ALGOR digestAlgorithm;
  ASN1_BIT_STRING objectDigest;
};

c_struct ossl_issuer_serial_st {
  struct stack_st_GENERAL_NAME * issuer;
  ASN1_INTEGER serial;
  ASN1_BIT_STRING * issuerUID;
};

c_struct X509_acert_issuer_v2form_st {
  struct stack_st_GENERAL_NAME * issuerName;
  OSSL_ISSUER_SERIAL * baseCertificateId;
  OSSL_OBJECT_DIGEST_INFO * objectDigestInfo;
};

c_struct X509_acert_issuer_st {
  int type;
  union {
    struct stack_st_GENERAL_NAME * v1Form;
    X509_ACERT_ISSUER_V2FORM * v2Form;
  } u;
};

c_typedef struct X509_acert_issuer_st X509_ACERT_ISSUER;

c_struct X509_holder_st {
  OSSL_ISSUER_SERIAL * baseCertificateID;
  struct stack_st_GENERAL_NAME * entityName;
  OSSL_OBJECT_DIGEST_INFO * objectDigestInfo;
};

c_typedef struct X509_holder_st X509_HOLDER;

c_struct X509_acert_info_st {
  ASN1_INTEGER version;
  X509_HOLDER holder;
  X509_ACERT_ISSUER issuer;
  X509_ALGOR signature;
  ASN1_INTEGER serialNumber;
  X509_VAL validityPeriod;
  struct stack_st_X509_ATTRIBUTE * attributes;
  ASN1_BIT_STRING * issuerUID;
  X509_EXTENSIONS * extensions;
};

c_struct X509_acert_st {
  X509_ACERT_INFO * acinfo;
  X509_ALGOR sig_alg;
  ASN1_BIT_STRING signature;
};

c_proto extern const ASN1_ITEM * OSSL_OBJECT_DIGEST_INFO_it(void);

c_proto extern const ASN1_ITEM * OSSL_ISSUER_SERIAL_it(void);

c_proto extern const ASN1_ITEM * X509_ACERT_ISSUER_V2FORM_it(void);

c_proto extern const ASN1_ITEM * X509_ACERT_ISSUER_it(void);

c_proto extern const ASN1_ITEM * X509_HOLDER_it(void);

c_global static const ASN1_TEMPLATE OSSL_OBJECT_DIGEST_INFO_seq_tt[4] = { { ((1 << 12)), (0), __builtin_offsetof(OSSL_OBJECT_DIGEST_INFO, digestedObjectType), "digestedObjectType", (ASN1_ENUMERATED_it) }, { ((1)), (0), __builtin_offsetof(OSSL_OBJECT_DIGEST_INFO, otherObjectTypeID), "otherObjectTypeID", (ASN1_OBJECT_it) }, { ((1 << 12)), (0), __builtin_offsetof(OSSL_OBJECT_DIGEST_INFO, digestAlgorithm), "digestAlgorithm", (X509_ALGOR_it) }, { ((1 << 12)), (0), __builtin_offsetof(OSSL_OBJECT_DIGEST_INFO, objectDigest), "objectDigest", (ASN1_BIT_STRING_it) } };

c_fn const ASN1_ITEM * OSSL_OBJECT_DIGEST_INFO_it(void) {
  static const ASN1_ITEM local_it = { 1, 16, OSSL_OBJECT_DIGEST_INFO_seq_tt, (sizeof((OSSL_OBJECT_DIGEST_INFO_seq_tt))) / (sizeof(ASN1_TEMPLATE)), ((void *)0), (sizeof(OSSL_OBJECT_DIGEST_INFO)), "OSSL_OBJECT_DIGEST_INFO" };
  return &local_it;
}

c_global static const ASN1_TEMPLATE OSSL_ISSUER_SERIAL_seq_tt[3] = { { ((2 << 1)), (0), __builtin_offsetof(OSSL_ISSUER_SERIAL, issuer), "issuer", (GENERAL_NAME_it) }, { ((1 << 12)), (0), __builtin_offsetof(OSSL_ISSUER_SERIAL, serial), "serial", (ASN1_INTEGER_it) }, { ((1)), (0), __builtin_offsetof(OSSL_ISSUER_SERIAL, issuerUID), "issuerUID", (ASN1_BIT_STRING_it) } };

c_fn const ASN1_ITEM * OSSL_ISSUER_SERIAL_it(void) {
  static const ASN1_ITEM local_it = { 1, 16, OSSL_ISSUER_SERIAL_seq_tt, (sizeof((OSSL_ISSUER_SERIAL_seq_tt))) / (sizeof(ASN1_TEMPLATE)), ((void *)0), (sizeof(OSSL_ISSUER_SERIAL)), "OSSL_ISSUER_SERIAL" };
  return &local_it;
}

c_global static const ASN1_TEMPLATE X509_ACERT_ISSUER_V2FORM_seq_tt[3] = { { ((2 << 1) | (1)), (0), __builtin_offsetof(X509_ACERT_ISSUER_V2FORM, issuerName), "issuerName", (GENERAL_NAME_it) }, { (((1 << 3) | (2 << 6)) | ((1))), (0), __builtin_offsetof(X509_ACERT_ISSUER_V2FORM, baseCertificateId), "baseCertificateId", (OSSL_ISSUER_SERIAL_it) }, { (((1 << 3) | (2 << 6)) | ((1))), (1), __builtin_offsetof(X509_ACERT_ISSUER_V2FORM, objectDigestInfo), "objectDigestInfo", (OSSL_OBJECT_DIGEST_INFO_it) } };

c_fn const ASN1_ITEM * X509_ACERT_ISSUER_V2FORM_it(void) {
  static const ASN1_ITEM local_it = { 1, 16, X509_ACERT_ISSUER_V2FORM_seq_tt, (sizeof((X509_ACERT_ISSUER_V2FORM_seq_tt))) / (sizeof(ASN1_TEMPLATE)), ((void *)0), (sizeof(X509_ACERT_ISSUER_V2FORM)), "X509_ACERT_ISSUER_V2FORM" };
  return &local_it;
}

c_global static const ASN1_TEMPLATE X509_ACERT_ISSUER_ch_tt[2] = { { ((2 << 1)), (0), __builtin_offsetof(X509_ACERT_ISSUER, u.v1Form), "u.v1Form", (GENERAL_NAME_it) }, { (((1 << 3) | (2 << 6)) | (0)), (0), __builtin_offsetof(X509_ACERT_ISSUER, u.v2Form), "u.v2Form", (X509_ACERT_ISSUER_V2FORM_it) } };

c_fn const ASN1_ITEM * X509_ACERT_ISSUER_it(void) {
  static const ASN1_ITEM local_it = { 2, __builtin_offsetof(X509_ACERT_ISSUER, type), X509_ACERT_ISSUER_ch_tt, (sizeof((X509_ACERT_ISSUER_ch_tt))) / (sizeof(ASN1_TEMPLATE)), ((void *)0), (sizeof(X509_ACERT_ISSUER)), "X509_ACERT_ISSUER" };
  return &local_it;
}

c_global static const ASN1_TEMPLATE X509_HOLDER_seq_tt[3] = { { (((1 << 3) | (2 << 6)) | ((1))), (0), __builtin_offsetof(X509_HOLDER, baseCertificateID), "baseCertificateID", (OSSL_ISSUER_SERIAL_it) }, { (((1 << 3) | (2 << 6)) | ((2 << 1) | (1))), (1), __builtin_offsetof(X509_HOLDER, entityName), "entityName", (GENERAL_NAME_it) }, { (((1 << 3) | (2 << 6)) | ((1))), (2), __builtin_offsetof(X509_HOLDER, objectDigestInfo), "objectDigestInfo", (OSSL_OBJECT_DIGEST_INFO_it) } };

c_fn const ASN1_ITEM * X509_HOLDER_it(void) {
  static const ASN1_ITEM local_it = { 1, 16, X509_HOLDER_seq_tt, (sizeof((X509_HOLDER_seq_tt))) / (sizeof(ASN1_TEMPLATE)), ((void *)0), (sizeof(X509_HOLDER)), "X509_HOLDER" };
  return &local_it;
}

c_global static const ASN1_TEMPLATE X509_ACERT_INFO_seq_tt[9] = {
  { ((1 << 12)), (0), __builtin_offsetof(X509_ACERT_INFO, version), "version", (ASN1_INTEGER_it) }, { ((1 << 12)), (0), __builtin_offsetof(X509_ACERT_INFO, holder), "holder", (X509_HOLDER_it) }, { ((1 << 12)), (0), __builtin_offsetof(X509_ACERT_INFO, issuer), "issuer", (X509_ACERT_ISSUER_it) }, { ((1 << 12)), (0), __builtin_offsetof(X509_ACERT_INFO, signature), "signature", (X509_ALGOR_it) }, { ((1 << 12)), (0), __builtin_offsetof(X509_ACERT_INFO, serialNumber), "serialNumber", (ASN1_INTEGER_it) }, { ((1 << 12)), (0), __builtin_offsetof(X509_ACERT_INFO, validityPeriod), "validityPeriod", (X509_VAL_it) }, { ((2 << 1)), (0), __builtin_offsetof(X509_ACERT_INFO, attributes), "attributes", (X509_ATTRIBUTE_it) }, { ((1)), (0), __builtin_offsetof(X509_ACERT_INFO, issuerUID), "issuerUID", (ASN1_BIT_STRING_it) },
  { ((2 << 1) | (1)), (0), __builtin_offsetof(X509_ACERT_INFO, extensions), "extensions", (X509_EXTENSION_it) }
};

c_fn const ASN1_ITEM * X509_ACERT_INFO_it(void) {
  static const ASN1_ITEM local_it = { 1, 16, X509_ACERT_INFO_seq_tt, (sizeof((X509_ACERT_INFO_seq_tt))) / (sizeof(ASN1_TEMPLATE)), ((void *)0), (sizeof(X509_ACERT_INFO)), "X509_ACERT_INFO" };
  return &local_it;
}

c_global static const ASN1_TEMPLATE X509_ACERT_seq_tt[3] = { { (0), (0), __builtin_offsetof(X509_ACERT, acinfo), "acinfo", (X509_ACERT_INFO_it) }, { ((1 << 12)), (0), __builtin_offsetof(X509_ACERT, sig_alg), "sig_alg", (X509_ALGOR_it) }, { ((1 << 12)), (0), __builtin_offsetof(X509_ACERT, signature), "signature", (ASN1_BIT_STRING_it) } };

c_fn const ASN1_ITEM * X509_ACERT_it(void) {
  static const ASN1_ITEM local_it = { 1, 16, X509_ACERT_seq_tt, (sizeof((X509_ACERT_seq_tt))) / (sizeof(ASN1_TEMPLATE)), ((void *)0), (sizeof(X509_ACERT)), "X509_ACERT" };
  return &local_it;
}

c_fn X509_ACERT * d2i_X509_ACERT(X509_ACERT * * a, const unsigned char * * in, long len) {
  return (X509_ACERT *)ASN1_item_d2i((ASN1_VALUE * *)a, in, len, (X509_ACERT_it()));
}

c_fn int i2d_X509_ACERT(const X509_ACERT * a, unsigned char * * out) {
  return ASN1_item_i2d((const ASN1_VALUE *)a, out, (X509_ACERT_it()));
}

c_fn X509_ACERT * X509_ACERT_new(void) {
  return (X509_ACERT *)ASN1_item_new((X509_ACERT_it()));
}

c_fn void X509_ACERT_free(X509_ACERT * a) {
  ASN1_item_free((ASN1_VALUE *)a, (X509_ACERT_it()));
}

c_fn X509_ACERT * X509_ACERT_dup(const X509_ACERT * x) {
  return ASN1_item_dup((X509_ACERT_it()), x);
}

c_fn X509_ACERT_INFO * X509_ACERT_INFO_new(void) {
  return (X509_ACERT_INFO *)ASN1_item_new((X509_ACERT_INFO_it()));
}

c_fn void X509_ACERT_INFO_free(X509_ACERT_INFO * a) {
  ASN1_item_free((ASN1_VALUE *)a, (X509_ACERT_INFO_it()));
}

c_fn OSSL_ISSUER_SERIAL * OSSL_ISSUER_SERIAL_new(void) {
  return (OSSL_ISSUER_SERIAL *)ASN1_item_new((OSSL_ISSUER_SERIAL_it()));
}

c_fn void OSSL_ISSUER_SERIAL_free(OSSL_ISSUER_SERIAL * a) {
  ASN1_item_free((ASN1_VALUE *)a, (OSSL_ISSUER_SERIAL_it()));
}

c_fn OSSL_OBJECT_DIGEST_INFO * OSSL_OBJECT_DIGEST_INFO_new(void) {
  return (OSSL_OBJECT_DIGEST_INFO *)ASN1_item_new((OSSL_OBJECT_DIGEST_INFO_it()));
}

c_fn void OSSL_OBJECT_DIGEST_INFO_free(OSSL_OBJECT_DIGEST_INFO * a) {
  ASN1_item_free((ASN1_VALUE *)a, (OSSL_OBJECT_DIGEST_INFO_it()));
}

c_fn X509_ACERT_ISSUER_V2FORM * X509_ACERT_ISSUER_V2FORM_new(void) {
  return (X509_ACERT_ISSUER_V2FORM *)ASN1_item_new((X509_ACERT_ISSUER_V2FORM_it()));
}

c_fn void X509_ACERT_ISSUER_V2FORM_free(X509_ACERT_ISSUER_V2FORM * a) {
  ASN1_item_free((ASN1_VALUE *)a, (X509_ACERT_ISSUER_V2FORM_it()));
}

c_fn X509_ACERT * PEM_read_bio_X509_ACERT(BIO * bp, X509_ACERT * * x, pem_password_cb * cb, void * u) {
  const unsigned char * p = ((void *)0);
  unsigned char * data = ((void *)0);
  long len;
  X509_ACERT * ret = ((void *)0);
  if (!PEM_bytes_read_bio(&data, &len, ((void *)0), "ATTRIBUTE CERTIFICATE", bp, cb, u))
    return ((void *)0);
  p = data;
  ret = d2i_X509_ACERT(x, &p, len);
  if (ret == ((void *)0))
    (ERR_new(), ERR_set_debug("crypto/x509/x509_acert.c", 77, __func__), ERR_set_error)((9), ((13 | (2 << 18L))), ((void *)0));
  CRYPTO_free(data, "crypto/x509/x509_acert.c", 77);
  return ret;
}

c_fn X509_ACERT * PEM_read_X509_ACERT(FILE * fp, X509_ACERT * * x, pem_password_cb * cb, void * u) {
  BIO * b;
  const unsigned char * p = ((void *)0);
  unsigned char * data = ((void *)0);
  long len;
  X509_ACERT * ret = ((void *)0);
  if ((b = BIO_new(BIO_s_file())) == ((void *)0)) {
    (ERR_new(), ERR_set_debug("crypto/x509/x509_acert.c", 77, __func__), ERR_set_error)((9), ((7 | (2 << 18L))), ((void *)0));
    return ((void *)0);
  }
  BIO_ctrl(b, 106, 0, (char *)(fp));
  if (PEM_bytes_read_bio(&data, &len, ((void *)0), "ATTRIBUTE CERTIFICATE", b, cb, u)) {
    p = data;
    ret = d2i_X509_ACERT(x, &p, len);
    if (ret == ((void *)0))
      (ERR_new(), ERR_set_debug("crypto/x509/x509_acert.c", 77, __func__), ERR_set_error)((9), ((13 | (2 << 18L))), ((void *)0));
  }
  BIO_free(b);
  CRYPTO_free(data, "crypto/x509/x509_acert.c", 77);
  return ret;
}

c_fn int PEM_write_bio_X509_ACERT(BIO * out, const X509_ACERT * x) {
  return PEM_ASN1_write_bio((i2d_of_void *)i2d_X509_ACERT, "ATTRIBUTE CERTIFICATE", out, x, ((void *)0), ((void *)0), 0, ((void *)0), ((void *)0));
}

c_fn int PEM_write_X509_ACERT(FILE * out, const X509_ACERT * x) {
  return PEM_ASN1_write((i2d_of_void *)i2d_X509_ACERT, "ATTRIBUTE CERTIFICATE", out, x, ((void *)0), ((void *)0), 0, ((void *)0), ((void *)0));
}

c_fn static X509_NAME * get_dirName(const GENERAL_NAMES * names) {
  GENERAL_NAME * dirName;
  if (OPENSSL_sk_num(ossl_check_const_GENERAL_NAME_sk_type(names)) != 1)
    return ((void *)0);
  dirName = ((GENERAL_NAME *)OPENSSL_sk_value(ossl_check_const_GENERAL_NAME_sk_type(names), (0)));
  if (dirName->type != 4)
    return ((void *)0);
  return dirName->d.directoryName;
}

c_fn void OSSL_OBJECT_DIGEST_INFO_get0_digest(const OSSL_OBJECT_DIGEST_INFO * o, int * digestedObjectType, const X509_ALGOR * * digestAlgorithm, const ASN1_BIT_STRING * * digest) {
  if (digestedObjectType != ((void *)0))
    *digestedObjectType = ASN1_ENUMERATED_get(&o->digestedObjectType);
  if (digestAlgorithm != ((void *)0))
    *digestAlgorithm = &o->digestAlgorithm;
  if (digest != ((void *)0))
    *digest = &o->objectDigest;
}

c_fn const X509_NAME * OSSL_ISSUER_SERIAL_get0_issuer(const OSSL_ISSUER_SERIAL * isss) {
  return get_dirName(isss->issuer);
}

c_fn const ASN1_INTEGER * OSSL_ISSUER_SERIAL_get0_serial(const OSSL_ISSUER_SERIAL * isss) {
  return &isss->serial;
}

c_fn const ASN1_BIT_STRING * OSSL_ISSUER_SERIAL_get0_issuerUID(const OSSL_ISSUER_SERIAL * isss) {
  return isss->issuerUID;
}

c_fn long X509_ACERT_get_version(const X509_ACERT * x) {
  return ASN1_INTEGER_get(&x->acinfo->version);
}

c_fn void X509_ACERT_get0_signature(const X509_ACERT * x, const ASN1_BIT_STRING * * psig, const X509_ALGOR * * palg) {
  if (psig != ((void *)0))
    *psig = &x->signature;
  if (palg != ((void *)0))
    *palg = &x->sig_alg;
}

c_fn int X509_ACERT_get_signature_nid(const X509_ACERT * x) {
  return OBJ_obj2nid(x->sig_alg.algorithm);
}

c_fn const GENERAL_NAMES * X509_ACERT_get0_holder_entityName(const X509_ACERT * x) {
  return x->acinfo->holder.entityName;
}

c_fn const OSSL_ISSUER_SERIAL * X509_ACERT_get0_holder_baseCertId(const X509_ACERT * x) {
  return x->acinfo->holder.baseCertificateID;
}

c_fn const OSSL_OBJECT_DIGEST_INFO * X509_ACERT_get0_holder_digest(const X509_ACERT * x) {
  return x->acinfo->holder.objectDigestInfo;
}

c_fn const X509_NAME * X509_ACERT_get0_issuerName(const X509_ACERT * x) {
  if (x->acinfo->issuer.type != 1 || x->acinfo->issuer.u.v2Form == ((void *)0))
    return ((void *)0);
  return get_dirName(x->acinfo->issuer.u.v2Form->issuerName);
}

c_fn const ASN1_BIT_STRING * X509_ACERT_get0_issuerUID(const X509_ACERT * x) {
  return x->acinfo->issuerUID;
}

c_fn const X509_ALGOR * X509_ACERT_get0_info_sigalg(const X509_ACERT * x) {
  return &x->acinfo->signature;
}

c_fn const ASN1_INTEGER * X509_ACERT_get0_serialNumber(const X509_ACERT * x) {
  return &x->acinfo->serialNumber;
}

c_fn const ASN1_TIME * X509_ACERT_get0_notBefore(const X509_ACERT * x) {
  return x->acinfo->validityPeriod.notBefore;
}

c_fn const ASN1_TIME * X509_ACERT_get0_notAfter(const X509_ACERT * x) {
  return x->acinfo->validityPeriod.notAfter;
}

c_fn int X509_ACERT_get_attr_count(const X509_ACERT * x) {
  return X509at_get_attr_count(x->acinfo->attributes);
}

c_fn int X509_ACERT_get_attr_by_NID(const X509_ACERT * x, int nid, int lastpos) {
  return X509at_get_attr_by_NID(x->acinfo->attributes, nid, lastpos);
}

c_fn int X509_ACERT_get_attr_by_OBJ(const X509_ACERT * x, const ASN1_OBJECT * obj, int lastpos) {
  return X509at_get_attr_by_OBJ(x->acinfo->attributes, obj, lastpos);
}

c_fn X509_ATTRIBUTE * X509_ACERT_get_attr(const X509_ACERT * x, int loc) {
  return X509at_get_attr(x->acinfo->attributes, loc);
}

c_fn X509_ATTRIBUTE * X509_ACERT_delete_attr(X509_ACERT * x, int loc) {
  return X509at_delete_attr(x->acinfo->attributes, loc);
}

c_fn int X509_ACERT_add1_attr(X509_ACERT * x, X509_ATTRIBUTE * attr) {
  struct stack_st_X509_ATTRIBUTE * * attrs = &x->acinfo->attributes;
  return X509at_add1_attr(attrs, attr) != ((void *)0);
}

c_fn int X509_ACERT_add1_attr_by_OBJ(X509_ACERT * x, const ASN1_OBJECT * obj, int type, const void * bytes, int len) {
  struct stack_st_X509_ATTRIBUTE * * attrs = &x->acinfo->attributes;
  return X509at_add1_attr_by_OBJ(attrs, obj, type, bytes, len) != ((void *)0);
}

c_fn int X509_ACERT_add1_attr_by_NID(X509_ACERT * x, int nid, int type, const void * bytes, int len) {
  struct stack_st_X509_ATTRIBUTE * * attrs = &x->acinfo->attributes;
  return X509at_add1_attr_by_NID(attrs, nid, type, bytes, len) != ((void *)0);
}

c_fn int X509_ACERT_add1_attr_by_txt(X509_ACERT * x, const char * attrname, int type, const unsigned char * bytes, int len) {
  struct stack_st_X509_ATTRIBUTE * * attrs = &x->acinfo->attributes;
  return X509at_add1_attr_by_txt(attrs, attrname, type, bytes, len) != ((void *)0);
}

c_fn static int check_asn1_attribute(const char * * value) {
  const char * p = *value;
  if (strncmp(p, "ASN1:", 5) != 0)
    return 0;
  p += 5;
  while ((ossl_ctype_check((*p), 8)))
    p++;
  *value = p;
  return 1;
}

c_fn int X509_ACERT_add_attr_nconf(CONF * conf, const char * section, X509_ACERT * acert) {
  int ret = 0;
  int i;
  struct stack_st_CONF_VALUE * attr_sk = NCONF_get_section(conf, section);
  if (attr_sk == ((void *)0))
    goto err;
  for (i = 0; i < OPENSSL_sk_num(ossl_check_const_CONF_VALUE_sk_type(attr_sk)); i++) {
    CONF_VALUE * v = ((CONF_VALUE *)OPENSSL_sk_value(ossl_check_const_CONF_VALUE_sk_type(attr_sk), (i)));
    const char * value = v->value;
    if (value == ((void *)0)) {
      (ERR_new(), ERR_set_debug("crypto/x509/x509_acert.c", 278, __func__), ERR_set_error)(11, 138, "name=%s,section=%s", v->name, section);
      goto err;
    }
    if (check_asn1_attribute(&value) == 1) {
      int att_len;
      unsigned char * att_data = ((void *)0);
      ASN1_TYPE * asn1 = ASN1_generate_nconf(value, conf);
      if (asn1 == ((void *)0))
        goto err;
      att_len = i2d_ASN1_TYPE(asn1, &att_data);
      ret = X509_ACERT_add1_attr_by_txt(acert, v->name, 16, att_data, att_len);
      CRYPTO_free(att_data, "crypto/x509/x509_acert.c", 295);
      ASN1_TYPE_free(asn1);
      if (!ret)
        goto err;
    } else {
      ret = X509_ACERT_add1_attr_by_txt(acert, v->name, 4, (unsigned char *)value, (int)strlen(value));
      if (!ret)
        goto err;
    }
  }
  ret = 1;
  err:
  return ret;
}

c_fn void * X509_ACERT_get_ext_d2i(const X509_ACERT * x, int nid, int * crit, int * idx) {
  return X509V3_get_d2i(x->acinfo->extensions, nid, crit, idx);
}

c_fn int X509_ACERT_add1_ext_i2d(X509_ACERT * x, int nid, void * value, int crit, unsigned long flags) {
  return X509V3_add1_i2d(&x->acinfo->extensions, nid, value, crit, flags);
}

c_fn const struct stack_st_X509_EXTENSION * X509_ACERT_get0_extensions(const X509_ACERT * x) {
  return x->acinfo->extensions;
}

c_tu_end sourceTU

end OpenSSL.CryptoX509.X509Acert
