import C99.DSL

set_option maxRecDepth 2000000
set_option maxHeartbeats 0

namespace OpenSSL.CryptoX509.V3Admis

open C99

c_tu_begin sourceTU "crypto/x509/v3_admis.c"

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

c_fwd struct evp_pkey_st;

c_typedef struct evp_pkey_st EVP_PKEY;

c_fwd struct x509_st;

c_typedef struct x509_st X509;

c_fwd struct X509_crl_st;

c_typedef struct X509_crl_st X509_CRL;

c_fwd struct X509_name_st;

c_typedef struct X509_name_st X509_NAME;

c_proto int BIO_printf(BIO * bio, const char * format, ...);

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

c_fwd struct stack_st_ASN1_OBJECT;

c_typedef void (*sk_ASN1_OBJECT_freefunc)(ASN1_OBJECT *);

c_pp "__attribute__((unused))"
c_fn static inline const OPENSSL_STACK * ossl_check_const_ASN1_OBJECT_sk_type(const struct stack_st_ASN1_OBJECT * sk) {
  return (const OPENSSL_STACK *)sk;
}

c_pp "__attribute__((unused))"
c_fn static inline OPENSSL_STACK * ossl_check_ASN1_OBJECT_sk_type(struct stack_st_ASN1_OBJECT * sk) {
  return (OPENSSL_STACK *)sk;
}

c_pp "__attribute__((unused))"
c_fn static inline OPENSSL_sk_freefunc ossl_check_ASN1_OBJECT_freefunc_type(sk_ASN1_OBJECT_freefunc fr) {
  return (OPENSSL_sk_freefunc)fr;
}

c_proto void ASN1_OBJECT_free(ASN1_OBJECT * a);

c_proto extern const ASN1_ITEM * ASN1_OBJECT_it(void);

c_proto void ASN1_STRING_free(ASN1_STRING * a);

c_proto extern void ASN1_OCTET_STRING_free(ASN1_OCTET_STRING * a);

c_proto extern const ASN1_ITEM * ASN1_OCTET_STRING_it(void);

c_proto extern const ASN1_ITEM * DIRECTORYSTRING_it(void);

c_proto extern void ASN1_PRINTABLESTRING_free(ASN1_PRINTABLESTRING * a);

c_proto extern const ASN1_ITEM * ASN1_PRINTABLESTRING_it(void);

c_proto extern void ASN1_IA5STRING_free(ASN1_IA5STRING * a);

c_proto extern const ASN1_ITEM * ASN1_IA5STRING_it(void);

c_proto int ASN1_STRING_print(BIO * bp, const ASN1_STRING * v);

c_proto ASN1_VALUE * ASN1_item_new(const ASN1_ITEM * it);

c_proto void ASN1_item_free(ASN1_VALUE * val, const ASN1_ITEM * it);

c_proto ASN1_VALUE * ASN1_item_d2i(ASN1_VALUE * * val, const unsigned char * * in, long len, const ASN1_ITEM * it);

c_proto int ASN1_item_i2d(const ASN1_VALUE * val, unsigned char * * out, const ASN1_ITEM * it);

c_fwd struct stack_st_CONF_VALUE;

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

c_proto const char * OBJ_nid2ln(int n);

c_proto int OBJ_obj2nid(const ASN1_OBJECT * o);

c_proto int OBJ_obj2txt(char * buf, int buf_len, const ASN1_OBJECT * a, int no_name);

c_fwd struct X509_req_st;

c_typedef struct X509_req_st X509_REQ;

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

c_proto extern void GENERAL_NAME_free(GENERAL_NAME * a);

c_proto extern const ASN1_ITEM * GENERAL_NAME_it(void);

c_proto int GENERAL_NAME_print(BIO * out, GENERAL_NAME * gen);

c_fwd struct stack_st_ASN1_STRING;

c_typedef void (*sk_ASN1_STRING_freefunc)(ASN1_STRING *);

c_pp "__attribute__((unused))"
c_fn static inline const OPENSSL_STACK * ossl_check_const_ASN1_STRING_sk_type(const struct stack_st_ASN1_STRING * sk) {
  return (const OPENSSL_STACK *)sk;
}

c_pp "__attribute__((unused))"
c_fn static inline OPENSSL_STACK * ossl_check_ASN1_STRING_sk_type(struct stack_st_ASN1_STRING * sk) {
  return (OPENSSL_STACK *)sk;
}

c_pp "__attribute__((unused))"
c_fn static inline OPENSSL_sk_freefunc ossl_check_ASN1_STRING_freefunc_type(sk_ASN1_STRING_freefunc fr) {
  return (OPENSSL_sk_freefunc)fr;
}

c_fwd struct NamingAuthority_st;

c_typedef struct NamingAuthority_st NAMING_AUTHORITY;

c_fwd struct ProfessionInfo_st;

c_typedef struct ProfessionInfo_st PROFESSION_INFO;

c_fwd struct Admissions_st;

c_typedef struct Admissions_st ADMISSIONS;

c_fwd struct AdmissionSyntax_st;

c_typedef struct AdmissionSyntax_st ADMISSION_SYNTAX;

c_proto extern void NAMING_AUTHORITY_free(NAMING_AUTHORITY * a);

c_proto extern const ASN1_ITEM * NAMING_AUTHORITY_it(void);

c_proto extern void PROFESSION_INFO_free(PROFESSION_INFO * a);

c_proto extern const ASN1_ITEM * PROFESSION_INFO_it(void);

c_proto extern void ADMISSIONS_free(ADMISSIONS * a);

c_proto extern const ASN1_ITEM * ADMISSIONS_it(void);

c_proto extern const ASN1_ITEM * ADMISSION_SYNTAX_it(void);

c_fwd struct stack_st_PROFESSION_INFO;

c_typedef void (*sk_PROFESSION_INFO_freefunc)(PROFESSION_INFO *);

c_pp "__attribute__((unused))"
c_fn static inline const OPENSSL_STACK * ossl_check_const_PROFESSION_INFO_sk_type(const struct stack_st_PROFESSION_INFO * sk) {
  return (const OPENSSL_STACK *)sk;
}

c_pp "__attribute__((unused))"
c_fn static inline OPENSSL_STACK * ossl_check_PROFESSION_INFO_sk_type(struct stack_st_PROFESSION_INFO * sk) {
  return (OPENSSL_STACK *)sk;
}

c_pp "__attribute__((unused))"
c_fn static inline OPENSSL_sk_freefunc ossl_check_PROFESSION_INFO_freefunc_type(sk_PROFESSION_INFO_freefunc fr) {
  return (OPENSSL_sk_freefunc)fr;
}

c_fwd struct stack_st_ADMISSIONS;

c_typedef void (*sk_ADMISSIONS_freefunc)(ADMISSIONS *);

c_pp "__attribute__((unused))"
c_fn static inline const OPENSSL_STACK * ossl_check_const_ADMISSIONS_sk_type(const struct stack_st_ADMISSIONS * sk) {
  return (const OPENSSL_STACK *)sk;
}

c_pp "__attribute__((unused))"
c_fn static inline OPENSSL_STACK * ossl_check_ADMISSIONS_sk_type(struct stack_st_ADMISSIONS * sk) {
  return (OPENSSL_STACK *)sk;
}

c_pp "__attribute__((unused))"
c_fn static inline OPENSSL_sk_freefunc ossl_check_ADMISSIONS_freefunc_type(sk_ADMISSIONS_freefunc fr) {
  return (OPENSSL_sk_freefunc)fr;
}

c_typedef struct stack_st_PROFESSION_INFO PROFESSION_INFOS;

c_struct NamingAuthority_st {
  ASN1_OBJECT * namingAuthorityId;
  ASN1_IA5STRING * namingAuthorityUrl;
  ASN1_STRING * namingAuthorityText;
};

c_struct ProfessionInfo_st {
  NAMING_AUTHORITY * namingAuthority;
  struct stack_st_ASN1_STRING * professionItems;
  struct stack_st_ASN1_OBJECT * professionOIDs;
  ASN1_PRINTABLESTRING * registrationNumber;
  ASN1_OCTET_STRING * addProfessionInfo;
};

c_struct Admissions_st {
  GENERAL_NAME * admissionAuthority;
  NAMING_AUTHORITY * namingAuthority;
  struct stack_st_PROFESSION_INFO * professionInfos;
};

c_struct AdmissionSyntax_st {
  GENERAL_NAME * admissionAuthority;
  struct stack_st_ADMISSIONS * contentsOfAdmissions;
};

c_global static const ASN1_TEMPLATE NAMING_AUTHORITY_seq_tt[3] = { { ((1)), (0), __builtin_offsetof(NAMING_AUTHORITY, namingAuthorityId), "namingAuthorityId", (ASN1_OBJECT_it) }, { ((1)), (0), __builtin_offsetof(NAMING_AUTHORITY, namingAuthorityUrl), "namingAuthorityUrl", (ASN1_IA5STRING_it) }, { ((1)), (0), __builtin_offsetof(NAMING_AUTHORITY, namingAuthorityText), "namingAuthorityText", (DIRECTORYSTRING_it) } };

c_fn const ASN1_ITEM * NAMING_AUTHORITY_it(void) {
  static const ASN1_ITEM local_it = { 1, 16, NAMING_AUTHORITY_seq_tt, (sizeof((NAMING_AUTHORITY_seq_tt))) / (sizeof(ASN1_TEMPLATE)), ((void *)0), (sizeof(NAMING_AUTHORITY)), "NAMING_AUTHORITY" };
  return &local_it;
}

c_global static const ASN1_TEMPLATE PROFESSION_INFO_seq_tt[5] = { { (((2 << 3) | (2 << 6)) | ((1))), (0), __builtin_offsetof(PROFESSION_INFO, namingAuthority), "namingAuthority", (NAMING_AUTHORITY_it) }, { ((2 << 1)), (0), __builtin_offsetof(PROFESSION_INFO, professionItems), "professionItems", (DIRECTORYSTRING_it) }, { ((2 << 1) | (1)), (0), __builtin_offsetof(PROFESSION_INFO, professionOIDs), "professionOIDs", (ASN1_OBJECT_it) }, { ((1)), (0), __builtin_offsetof(PROFESSION_INFO, registrationNumber), "registrationNumber", (ASN1_PRINTABLESTRING_it) }, { ((1)), (0), __builtin_offsetof(PROFESSION_INFO, addProfessionInfo), "addProfessionInfo", (ASN1_OCTET_STRING_it) } };

c_fn const ASN1_ITEM * PROFESSION_INFO_it(void) {
  static const ASN1_ITEM local_it = { 1, 16, PROFESSION_INFO_seq_tt, (sizeof((PROFESSION_INFO_seq_tt))) / (sizeof(ASN1_TEMPLATE)), ((void *)0), (sizeof(PROFESSION_INFO)), "PROFESSION_INFO" };
  return &local_it;
}

c_global static const ASN1_TEMPLATE ADMISSIONS_seq_tt[3] = { { (((2 << 3) | (2 << 6)) | ((1))), (0), __builtin_offsetof(ADMISSIONS, admissionAuthority), "admissionAuthority", (GENERAL_NAME_it) }, { (((2 << 3) | (2 << 6)) | ((1))), (1), __builtin_offsetof(ADMISSIONS, namingAuthority), "namingAuthority", (NAMING_AUTHORITY_it) }, { ((2 << 1)), (0), __builtin_offsetof(ADMISSIONS, professionInfos), "professionInfos", (PROFESSION_INFO_it) } };

c_fn const ASN1_ITEM * ADMISSIONS_it(void) {
  static const ASN1_ITEM local_it = { 1, 16, ADMISSIONS_seq_tt, (sizeof((ADMISSIONS_seq_tt))) / (sizeof(ASN1_TEMPLATE)), ((void *)0), (sizeof(ADMISSIONS)), "ADMISSIONS" };
  return &local_it;
}

c_global static const ASN1_TEMPLATE ADMISSION_SYNTAX_seq_tt[2] = { { ((1)), (0), __builtin_offsetof(ADMISSION_SYNTAX, admissionAuthority), "admissionAuthority", (GENERAL_NAME_it) }, { ((2 << 1)), (0), __builtin_offsetof(ADMISSION_SYNTAX, contentsOfAdmissions), "contentsOfAdmissions", (ADMISSIONS_it) } };

c_fn const ASN1_ITEM * ADMISSION_SYNTAX_it(void) {
  static const ASN1_ITEM local_it = { 1, 16, ADMISSION_SYNTAX_seq_tt, (sizeof((ADMISSION_SYNTAX_seq_tt))) / (sizeof(ASN1_TEMPLATE)), ((void *)0), (sizeof(ADMISSION_SYNTAX)), "ADMISSION_SYNTAX" };
  return &local_it;
}

c_fn NAMING_AUTHORITY * d2i_NAMING_AUTHORITY(NAMING_AUTHORITY * * a, const unsigned char * * in, long len) {
  return (NAMING_AUTHORITY *)ASN1_item_d2i((ASN1_VALUE * *)a, in, len, (NAMING_AUTHORITY_it()));
}

c_fn int i2d_NAMING_AUTHORITY(const NAMING_AUTHORITY * a, unsigned char * * out) {
  return ASN1_item_i2d((const ASN1_VALUE *)a, out, (NAMING_AUTHORITY_it()));
}

c_fn NAMING_AUTHORITY * NAMING_AUTHORITY_new(void) {
  return (NAMING_AUTHORITY *)ASN1_item_new((NAMING_AUTHORITY_it()));
}

c_fn void NAMING_AUTHORITY_free(NAMING_AUTHORITY * a) {
  ASN1_item_free((ASN1_VALUE *)a, (NAMING_AUTHORITY_it()));
}

c_fn PROFESSION_INFO * d2i_PROFESSION_INFO(PROFESSION_INFO * * a, const unsigned char * * in, long len) {
  return (PROFESSION_INFO *)ASN1_item_d2i((ASN1_VALUE * *)a, in, len, (PROFESSION_INFO_it()));
}

c_fn int i2d_PROFESSION_INFO(const PROFESSION_INFO * a, unsigned char * * out) {
  return ASN1_item_i2d((const ASN1_VALUE *)a, out, (PROFESSION_INFO_it()));
}

c_fn PROFESSION_INFO * PROFESSION_INFO_new(void) {
  return (PROFESSION_INFO *)ASN1_item_new((PROFESSION_INFO_it()));
}

c_fn void PROFESSION_INFO_free(PROFESSION_INFO * a) {
  ASN1_item_free((ASN1_VALUE *)a, (PROFESSION_INFO_it()));
}

c_fn ADMISSIONS * d2i_ADMISSIONS(ADMISSIONS * * a, const unsigned char * * in, long len) {
  return (ADMISSIONS *)ASN1_item_d2i((ASN1_VALUE * *)a, in, len, (ADMISSIONS_it()));
}

c_fn int i2d_ADMISSIONS(const ADMISSIONS * a, unsigned char * * out) {
  return ASN1_item_i2d((const ASN1_VALUE *)a, out, (ADMISSIONS_it()));
}

c_fn ADMISSIONS * ADMISSIONS_new(void) {
  return (ADMISSIONS *)ASN1_item_new((ADMISSIONS_it()));
}

c_fn void ADMISSIONS_free(ADMISSIONS * a) {
  ASN1_item_free((ASN1_VALUE *)a, (ADMISSIONS_it()));
}

c_fn ADMISSION_SYNTAX * d2i_ADMISSION_SYNTAX(ADMISSION_SYNTAX * * a, const unsigned char * * in, long len) {
  return (ADMISSION_SYNTAX *)ASN1_item_d2i((ASN1_VALUE * *)a, in, len, (ADMISSION_SYNTAX_it()));
}

c_fn int i2d_ADMISSION_SYNTAX(const ADMISSION_SYNTAX * a, unsigned char * * out) {
  return ASN1_item_i2d((const ASN1_VALUE *)a, out, (ADMISSION_SYNTAX_it()));
}

c_fn ADMISSION_SYNTAX * ADMISSION_SYNTAX_new(void) {
  return (ADMISSION_SYNTAX *)ASN1_item_new((ADMISSION_SYNTAX_it()));
}

c_fn void ADMISSION_SYNTAX_free(ADMISSION_SYNTAX * a) {
  ASN1_item_free((ASN1_VALUE *)a, (ADMISSION_SYNTAX_it()));
}

c_proto static int i2r_ADMISSION_SYNTAX(const struct v3_ext_method * method, void * in, BIO * bp, int ind);

c_global const X509V3_EXT_METHOD ossl_v3_ext_admission = {
  1093, 0, (ADMISSION_SYNTAX_it), ((void *)0), ((void *)0), ((void *)0), ((void *)0), ((void *)0),
  ((void *)0), ((void *)0), ((void *)0), &i2r_ADMISSION_SYNTAX, ((void *)0), ((void *)0)
};

c_fn static int i2r_NAMING_AUTHORITY(const struct v3_ext_method * method, void * in, BIO * bp, int ind) {
  NAMING_AUTHORITY * namingAuthority = (NAMING_AUTHORITY *)in;
  if (namingAuthority == ((void *)0))
    return 0;
  if (namingAuthority->namingAuthorityId == ((void *)0) && namingAuthority->namingAuthorityText == ((void *)0) && namingAuthority->namingAuthorityUrl == ((void *)0))
    return 0;
  if (BIO_printf(bp, "%*snamingAuthority:\x0a", ind, "") <= 0)
    goto err;
  if (namingAuthority->namingAuthorityId != ((void *)0)) {
    char objbuf[128];
    const char * ln = OBJ_nid2ln(OBJ_obj2nid(namingAuthority->namingAuthorityId));
    if (BIO_printf(bp, "%*s  namingAuthorityId: ", ind, "") <= 0)
      goto err;
    OBJ_obj2txt(objbuf, (sizeof((objbuf))), namingAuthority->namingAuthorityId, 1);
    if (BIO_printf(bp, "%s%s%s%s\x0a", ln ? ln : "", ln ? " (" : "", objbuf, ln ? ")" : "") <= 0)
      goto err;
  }
  if (namingAuthority->namingAuthorityText != ((void *)0)) {
    if (BIO_printf(bp, "%*s  namingAuthorityText: ", ind, "") <= 0 || ASN1_STRING_print(bp, namingAuthority->namingAuthorityText) <= 0 || BIO_printf(bp, "\x0a") <= 0)
      goto err;
  }
  if (namingAuthority->namingAuthorityUrl != ((void *)0)) {
    if (BIO_printf(bp, "%*s  namingAuthorityUrl: ", ind, "") <= 0 || ASN1_STRING_print(bp, namingAuthority->namingAuthorityUrl) <= 0 || BIO_printf(bp, "\x0a") <= 0)
      goto err;
  }
  return 1;
  err:
  return 0;
}

c_fn static int i2r_ADMISSION_SYNTAX(const struct v3_ext_method * method, void * in, BIO * bp, int ind) {
  ADMISSION_SYNTAX * admission = (ADMISSION_SYNTAX *)in;
  int i;
  int j;
  int k;
  if (admission->admissionAuthority != ((void *)0)) {
    if (BIO_printf(bp, "%*sadmissionAuthority:\x0a", ind, "") <= 0 || BIO_printf(bp, "%*s  ", ind, "") <= 0 || GENERAL_NAME_print(bp, admission->admissionAuthority) <= 0 || BIO_printf(bp, "\x0a") <= 0)
      goto err;
  }
  for (i = 0; i < OPENSSL_sk_num(ossl_check_const_ADMISSIONS_sk_type(admission->contentsOfAdmissions)); i++) {
    ADMISSIONS * entry = ((ADMISSIONS *)OPENSSL_sk_value(ossl_check_const_ADMISSIONS_sk_type(admission->contentsOfAdmissions), (i)));
    if (BIO_printf(bp, "%*sEntry %0d:\x0a", ind, "", 1 + i) <= 0)
      goto err;
    if (entry->admissionAuthority != ((void *)0)) {
      if (BIO_printf(bp, "%*s  admissionAuthority:\x0a", ind, "") <= 0 || BIO_printf(bp, "%*s    ", ind, "") <= 0 || GENERAL_NAME_print(bp, entry->admissionAuthority) <= 0 || BIO_printf(bp, "\x0a") <= 0)
        goto err;
    }
    if (entry->namingAuthority != ((void *)0)) {
      if (i2r_NAMING_AUTHORITY(method, entry->namingAuthority, bp, ind + 2) <= 0)
        goto err;
    }
    for (j = 0; j < OPENSSL_sk_num(ossl_check_const_PROFESSION_INFO_sk_type(entry->professionInfos)); j++) {
      PROFESSION_INFO * pinfo = ((PROFESSION_INFO *)OPENSSL_sk_value(ossl_check_const_PROFESSION_INFO_sk_type(entry->professionInfos), (j)));
      if (BIO_printf(bp, "%*s  Profession Info Entry %0d:\x0a", ind, "", 1 + j) <= 0)
        goto err;
      if (pinfo->registrationNumber != ((void *)0)) {
        if (BIO_printf(bp, "%*s    registrationNumber: ", ind, "") <= 0 || ASN1_STRING_print(bp, pinfo->registrationNumber) <= 0 || BIO_printf(bp, "\x0a") <= 0)
          goto err;
      }
      if (pinfo->namingAuthority != ((void *)0)) {
        if (i2r_NAMING_AUTHORITY(method, pinfo->namingAuthority, bp, ind + 4) <= 0)
          goto err;
      }
      if (pinfo->professionItems != ((void *)0)) {
        if (BIO_printf(bp, "%*s    Info Entries:\x0a", ind, "") <= 0)
          goto err;
        for (k = 0; k < OPENSSL_sk_num(ossl_check_const_ASN1_STRING_sk_type(pinfo->professionItems)); k++) {
          ASN1_STRING * val = ((ASN1_STRING *)OPENSSL_sk_value(ossl_check_const_ASN1_STRING_sk_type(pinfo->professionItems), (k)));
          if (BIO_printf(bp, "%*s      ", ind, "") <= 0 || ASN1_STRING_print(bp, val) <= 0 || BIO_printf(bp, "\x0a") <= 0)
            goto err;
        }
      }
      if (pinfo->professionOIDs != ((void *)0)) {
        if (BIO_printf(bp, "%*s    Profession OIDs:\x0a", ind, "") <= 0)
          goto err;
        for (k = 0; k < OPENSSL_sk_num(ossl_check_const_ASN1_OBJECT_sk_type(pinfo->professionOIDs)); k++) {
          ASN1_OBJECT * obj = ((ASN1_OBJECT *)OPENSSL_sk_value(ossl_check_const_ASN1_OBJECT_sk_type(pinfo->professionOIDs), (k)));
          const char * ln = OBJ_nid2ln(OBJ_obj2nid(obj));
          char objbuf[128];
          OBJ_obj2txt(objbuf, (sizeof((objbuf))), obj, 1);
          if (BIO_printf(bp, "%*s      %s%s%s%s\x0a", ind, "", ln ? ln : "", ln ? " (" : "", objbuf, ln ? ")" : "") <= 0)
            goto err;
        }
      }
    }
  }
  return 1;
  err:
  return 0;
}

c_fn const ASN1_OBJECT * NAMING_AUTHORITY_get0_authorityId(const NAMING_AUTHORITY * n) {
  return n->namingAuthorityId;
}

c_fn void NAMING_AUTHORITY_set0_authorityId(NAMING_AUTHORITY * n, ASN1_OBJECT * id) {
  ASN1_OBJECT_free(n->namingAuthorityId);
  n->namingAuthorityId = id;
}

c_fn const ASN1_IA5STRING * NAMING_AUTHORITY_get0_authorityURL(const NAMING_AUTHORITY * n) {
  return n->namingAuthorityUrl;
}

c_fn void NAMING_AUTHORITY_set0_authorityURL(NAMING_AUTHORITY * n, ASN1_IA5STRING * u) {
  ASN1_IA5STRING_free(n->namingAuthorityUrl);
  n->namingAuthorityUrl = u;
}

c_fn const ASN1_STRING * NAMING_AUTHORITY_get0_authorityText(const NAMING_AUTHORITY * n) {
  return n->namingAuthorityText;
}

c_fn void NAMING_AUTHORITY_set0_authorityText(NAMING_AUTHORITY * n, ASN1_STRING * t) {
  ASN1_IA5STRING_free(n->namingAuthorityText);
  n->namingAuthorityText = t;
}

c_fn const GENERAL_NAME * ADMISSION_SYNTAX_get0_admissionAuthority(const ADMISSION_SYNTAX * as) {
  return as->admissionAuthority;
}

c_fn void ADMISSION_SYNTAX_set0_admissionAuthority(ADMISSION_SYNTAX * as, GENERAL_NAME * aa) {
  GENERAL_NAME_free(as->admissionAuthority);
  as->admissionAuthority = aa;
}

c_fn const struct stack_st_ADMISSIONS * ADMISSION_SYNTAX_get0_contentsOfAdmissions(const ADMISSION_SYNTAX * as) {
  return as->contentsOfAdmissions;
}

c_fn void ADMISSION_SYNTAX_set0_contentsOfAdmissions(ADMISSION_SYNTAX * as, struct stack_st_ADMISSIONS * a) {
  OPENSSL_sk_pop_free(ossl_check_ADMISSIONS_sk_type(as->contentsOfAdmissions), ossl_check_ADMISSIONS_freefunc_type(ADMISSIONS_free));
  as->contentsOfAdmissions = a;
}

c_fn const GENERAL_NAME * ADMISSIONS_get0_admissionAuthority(const ADMISSIONS * a) {
  return a->admissionAuthority;
}

c_fn void ADMISSIONS_set0_admissionAuthority(ADMISSIONS * a, GENERAL_NAME * aa) {
  GENERAL_NAME_free(a->admissionAuthority);
  a->admissionAuthority = aa;
}

c_fn const NAMING_AUTHORITY * ADMISSIONS_get0_namingAuthority(const ADMISSIONS * a) {
  return a->namingAuthority;
}

c_fn void ADMISSIONS_set0_namingAuthority(ADMISSIONS * a, NAMING_AUTHORITY * na) {
  NAMING_AUTHORITY_free(a->namingAuthority);
  a->namingAuthority = na;
}

c_fn const PROFESSION_INFOS * ADMISSIONS_get0_professionInfos(const ADMISSIONS * a) {
  return a->professionInfos;
}

c_fn void ADMISSIONS_set0_professionInfos(ADMISSIONS * a, PROFESSION_INFOS * pi) {
  OPENSSL_sk_pop_free(ossl_check_PROFESSION_INFO_sk_type(a->professionInfos), ossl_check_PROFESSION_INFO_freefunc_type(PROFESSION_INFO_free));
  a->professionInfos = pi;
}

c_fn const ASN1_OCTET_STRING * PROFESSION_INFO_get0_addProfessionInfo(const PROFESSION_INFO * pi) {
  return pi->addProfessionInfo;
}

c_fn void PROFESSION_INFO_set0_addProfessionInfo(PROFESSION_INFO * pi, ASN1_OCTET_STRING * aos) {
  ASN1_OCTET_STRING_free(pi->addProfessionInfo);
  pi->addProfessionInfo = aos;
}

c_fn const NAMING_AUTHORITY * PROFESSION_INFO_get0_namingAuthority(const PROFESSION_INFO * pi) {
  return pi->namingAuthority;
}

c_fn void PROFESSION_INFO_set0_namingAuthority(PROFESSION_INFO * pi, NAMING_AUTHORITY * na) {
  NAMING_AUTHORITY_free(pi->namingAuthority);
  pi->namingAuthority = na;
}

c_fn const struct stack_st_ASN1_STRING * PROFESSION_INFO_get0_professionItems(const PROFESSION_INFO * pi) {
  return pi->professionItems;
}

c_fn void PROFESSION_INFO_set0_professionItems(PROFESSION_INFO * pi, struct stack_st_ASN1_STRING * as) {
  OPENSSL_sk_pop_free(ossl_check_ASN1_STRING_sk_type(pi->professionItems), ossl_check_ASN1_STRING_freefunc_type(ASN1_STRING_free));
  pi->professionItems = as;
}

c_fn const struct stack_st_ASN1_OBJECT * PROFESSION_INFO_get0_professionOIDs(const PROFESSION_INFO * pi) {
  return pi->professionOIDs;
}

c_fn void PROFESSION_INFO_set0_professionOIDs(PROFESSION_INFO * pi, struct stack_st_ASN1_OBJECT * po) {
  OPENSSL_sk_pop_free(ossl_check_ASN1_OBJECT_sk_type(pi->professionOIDs), ossl_check_ASN1_OBJECT_freefunc_type(ASN1_OBJECT_free));
  pi->professionOIDs = po;
}

c_fn const ASN1_PRINTABLESTRING * PROFESSION_INFO_get0_registrationNumber(const PROFESSION_INFO * pi) {
  return pi->registrationNumber;
}

c_fn void PROFESSION_INFO_set0_registrationNumber(PROFESSION_INFO * pi, ASN1_PRINTABLESTRING * rn) {
  ASN1_PRINTABLESTRING_free(pi->registrationNumber);
  pi->registrationNumber = rn;
}

c_tu_end sourceTU

end OpenSSL.CryptoX509.V3Admis
