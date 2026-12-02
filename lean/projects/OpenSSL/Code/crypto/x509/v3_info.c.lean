import C99.DSL

set_option maxRecDepth 2000000
set_option maxHeartbeats 0

namespace OpenSSL.CryptoX509.V3Info

open C99

c_tu_begin sourceTU "crypto/x509/v3_info.c"


c_typedef unsigned long size_t;

c_pp "extern char * strchr(const char *, int) __attribute__((nothrow, pure, nonnull(1)));"
c_proto extern char * strchr(const char * __s, int __c);

c_fwd struct stack_st;

c_typedef struct stack_st OPENSSL_STACK;

c_typedef int (*OPENSSL_sk_compfunc)(const void *, const void *);

c_typedef void (*OPENSSL_sk_freefunc)(void *);

c_typedef void (*OPENSSL_sk_freefunc_thunk)(OPENSSL_sk_freefunc, void *);

c_typedef void * (*OPENSSL_sk_copyfunc)(const void *);

c_typedef void * (*OPENSSL_sk_copyfunc_thunk)(OPENSSL_sk_copyfunc, const void *);

c_proto int OPENSSL_sk_num(const OPENSSL_STACK * arg0);

c_proto void * OPENSSL_sk_value(const OPENSSL_STACK * arg0, int arg1);

c_proto OPENSSL_STACK * OPENSSL_sk_new_null(void);

c_proto OPENSSL_STACK * OPENSSL_sk_new_reserve(OPENSSL_sk_compfunc c, int n);

c_proto OPENSSL_STACK * OPENSSL_sk_set_thunks(OPENSSL_STACK * st, OPENSSL_sk_freefunc_thunk f_thunk);

c_typedef int (*c2lean_fp_1)(const void *, const void *);

c_proto OPENSSL_STACK * OPENSSL_sk_set_cmp_thunks(OPENSSL_STACK * st, int (*c_thunk)(c2lean_fp_1, const void *, const void *));

c_proto OPENSSL_STACK * OPENSSL_sk_set_copy_thunks(OPENSSL_STACK * st, OPENSSL_sk_copyfunc_thunk cp_thunk);

c_proto void OPENSSL_sk_pop_free(OPENSSL_STACK * st, OPENSSL_sk_freefunc func);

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

c_fwd struct v3_ext_ctx;

c_typedef struct v3_ext_ctx X509V3_CTX;

c_proto char * CRYPTO_strndup(const char * str, size_t s, const char * file, int line);

c_proto void CRYPTO_free(void * ptr, const char * file, int line);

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

c_proto extern const ASN1_ITEM * ASN1_OBJECT_it(void);

c_proto int i2a_ASN1_OBJECT(BIO * bp, const ASN1_OBJECT * a);

c_proto int i2t_ASN1_OBJECT(char * buf, int buf_len, const ASN1_OBJECT * a);

c_proto ASN1_VALUE * ASN1_item_new(const ASN1_ITEM * it);

c_proto void ASN1_item_free(ASN1_VALUE * val, const ASN1_ITEM * it);

c_proto ASN1_VALUE * ASN1_item_d2i(ASN1_VALUE * * val, const unsigned char * * in, long len, const ASN1_ITEM * it);

c_proto int ASN1_item_i2d(const ASN1_VALUE * val, unsigned char * * out, const ASN1_ITEM * it);

c_proto void ERR_new(void);

c_proto void ERR_set_debug(const char * file, int line, const char * func);

c_proto void ERR_set_error(int lib, int reason, const char * fmt, ...);

c_proto int ossl_asprintf(char * * str, const char * format, ...);

c_typedef struct {
  char * section;
  char * name;
  char * value;
} CONF_VALUE;

c_fwd struct stack_st_CONF_VALUE;

c_typedef void (*sk_CONF_VALUE_freefunc)(CONF_VALUE *);

c_typedef CONF_VALUE * (*sk_CONF_VALUE_copyfunc)(const CONF_VALUE *);

c_fn static inline void sk_CONF_VALUE_freefunc_thunk(OPENSSL_sk_freefunc freefunc_arg, void * ptr) {
  sk_CONF_VALUE_freefunc freefunc = (sk_CONF_VALUE_freefunc)freefunc_arg;
  freefunc((CONF_VALUE *)ptr);
}

c_fn static inline void * sk_CONF_VALUE_copyfunc_thunk(OPENSSL_sk_copyfunc copyfunc_arg, const void * ptr) {
  sk_CONF_VALUE_copyfunc copyfunc = (sk_CONF_VALUE_copyfunc)copyfunc_arg;
  return (void *)copyfunc((const CONF_VALUE *)ptr);
}

c_fn static inline int sk_CONF_VALUE_cmpfunc_thunk(int (*cmp)(const void *, const void *), const void * a, const void * b) {
  int (*realcmp)(const CONF_VALUE *const *, const CONF_VALUE *const *) = (int (*)(const CONF_VALUE *const *, const CONF_VALUE *const *))(cmp);
  const CONF_VALUE *const * at = (const CONF_VALUE *const *)a;
  const CONF_VALUE *const * bt = (const CONF_VALUE *const *)b;
  return realcmp(at, bt);
}

c_pp "__attribute__((unused))"
c_fn static inline const OPENSSL_STACK * ossl_check_const_CONF_VALUE_sk_type(const struct stack_st_CONF_VALUE * sk) {
  return (const OPENSSL_STACK *)sk;
}

c_pp "__attribute__((unused))"
c_fn static inline OPENSSL_STACK * ossl_check_CONF_VALUE_sk_type(struct stack_st_CONF_VALUE * sk) {
  return (OPENSSL_STACK *)sk;
}

c_pp "__attribute__((unused))"
c_fn static inline OPENSSL_sk_freefunc ossl_check_CONF_VALUE_freefunc_type(sk_CONF_VALUE_freefunc fr) {
  return (OPENSSL_sk_freefunc)fr;
}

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

c_proto ASN1_OBJECT * OBJ_txt2obj(const char * s, int no_name);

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

c_struct ACCESS_DESCRIPTION_st {
  ASN1_OBJECT * method;
  GENERAL_NAME * location;
};

c_typedef struct ACCESS_DESCRIPTION_st ACCESS_DESCRIPTION;

c_fwd struct stack_st_ACCESS_DESCRIPTION;

c_typedef int (*sk_ACCESS_DESCRIPTION_compfunc)(const ACCESS_DESCRIPTION *const *, const ACCESS_DESCRIPTION *const *);

c_typedef void (*sk_ACCESS_DESCRIPTION_freefunc)(ACCESS_DESCRIPTION *);

c_typedef ACCESS_DESCRIPTION * (*sk_ACCESS_DESCRIPTION_copyfunc)(const ACCESS_DESCRIPTION *);

c_fn static inline void sk_ACCESS_DESCRIPTION_freefunc_thunk(OPENSSL_sk_freefunc freefunc_arg, void * ptr) {
  sk_ACCESS_DESCRIPTION_freefunc freefunc = (sk_ACCESS_DESCRIPTION_freefunc)freefunc_arg;
  freefunc((ACCESS_DESCRIPTION *)ptr);
}

c_fn static inline void * sk_ACCESS_DESCRIPTION_copyfunc_thunk(OPENSSL_sk_copyfunc copyfunc_arg, const void * ptr) {
  sk_ACCESS_DESCRIPTION_copyfunc copyfunc = (sk_ACCESS_DESCRIPTION_copyfunc)copyfunc_arg;
  return (void *)copyfunc((const ACCESS_DESCRIPTION *)ptr);
}

c_fn static inline int sk_ACCESS_DESCRIPTION_cmpfunc_thunk(int (*cmp)(const void *, const void *), const void * a, const void * b) {
  int (*realcmp)(const ACCESS_DESCRIPTION *const *, const ACCESS_DESCRIPTION *const *) = (int (*)(const ACCESS_DESCRIPTION *const *, const ACCESS_DESCRIPTION *const *))(cmp);
  const ACCESS_DESCRIPTION *const * at = (const ACCESS_DESCRIPTION *const *)a;
  const ACCESS_DESCRIPTION *const * bt = (const ACCESS_DESCRIPTION *const *)b;
  return realcmp(at, bt);
}

c_pp "__attribute__((unused))"
c_fn static inline ACCESS_DESCRIPTION * ossl_check_ACCESS_DESCRIPTION_type(ACCESS_DESCRIPTION * ptr) {
  return ptr;
}

c_pp "__attribute__((unused))"
c_fn static inline const OPENSSL_STACK * ossl_check_const_ACCESS_DESCRIPTION_sk_type(const struct stack_st_ACCESS_DESCRIPTION * sk) {
  return (const OPENSSL_STACK *)sk;
}

c_pp "__attribute__((unused))"
c_fn static inline OPENSSL_STACK * ossl_check_ACCESS_DESCRIPTION_sk_type(struct stack_st_ACCESS_DESCRIPTION * sk) {
  return (OPENSSL_STACK *)sk;
}

c_pp "__attribute__((unused))"
c_fn static inline OPENSSL_sk_compfunc ossl_check_ACCESS_DESCRIPTION_compfunc_type(sk_ACCESS_DESCRIPTION_compfunc cmp) {
  return (OPENSSL_sk_compfunc)cmp;
}

c_pp "__attribute__((unused))"
c_fn static inline OPENSSL_sk_freefunc ossl_check_ACCESS_DESCRIPTION_freefunc_type(sk_ACCESS_DESCRIPTION_freefunc fr) {
  return (OPENSSL_sk_freefunc)fr;
}

c_typedef struct stack_st_ACCESS_DESCRIPTION AUTHORITY_INFO_ACCESS;

c_proto extern const ASN1_ITEM * GENERAL_NAME_it(void);

c_proto struct stack_st_CONF_VALUE * i2v_GENERAL_NAME(X509V3_EXT_METHOD * method, GENERAL_NAME * gen, struct stack_st_CONF_VALUE * ret);

c_proto extern ACCESS_DESCRIPTION * ACCESS_DESCRIPTION_new(void);

c_proto extern void ACCESS_DESCRIPTION_free(ACCESS_DESCRIPTION * a);

c_proto extern const ASN1_ITEM * ACCESS_DESCRIPTION_it(void);

c_proto extern const ASN1_ITEM * AUTHORITY_INFO_ACCESS_it(void);

c_proto GENERAL_NAME * v2i_GENERAL_NAME_ex(GENERAL_NAME * out, const X509V3_EXT_METHOD * method, X509V3_CTX * ctx, CONF_VALUE * cnf, int is_nc);

c_proto void X509V3_conf_free(CONF_VALUE * val);

c_proto static struct stack_st_CONF_VALUE * i2v_AUTHORITY_INFO_ACCESS(X509V3_EXT_METHOD * method, AUTHORITY_INFO_ACCESS * ainfo, struct stack_st_CONF_VALUE * ret);

c_proto static AUTHORITY_INFO_ACCESS * v2i_AUTHORITY_INFO_ACCESS(X509V3_EXT_METHOD * method, X509V3_CTX * ctx, struct stack_st_CONF_VALUE * nval);

c_global const X509V3_EXT_METHOD ossl_v3_info = {
  177, 4, (AUTHORITY_INFO_ACCESS_it), 0, 0, 0, 0, 0,
  0, (X509V3_EXT_I2V)i2v_AUTHORITY_INFO_ACCESS, (X509V3_EXT_V2I)v2i_AUTHORITY_INFO_ACCESS, 0, 0, ((void *)0)
};

c_global const X509V3_EXT_METHOD ossl_v3_sinfo = {
  398, 4, (AUTHORITY_INFO_ACCESS_it), 0, 0, 0, 0, 0,
  0, (X509V3_EXT_I2V)i2v_AUTHORITY_INFO_ACCESS, (X509V3_EXT_V2I)v2i_AUTHORITY_INFO_ACCESS, 0, 0, ((void *)0)
};

c_global static const ASN1_TEMPLATE ACCESS_DESCRIPTION_seq_tt[2] = { { (0), (0), __builtin_offsetof(ACCESS_DESCRIPTION, method), "method", (ASN1_OBJECT_it) }, { (0), (0), __builtin_offsetof(ACCESS_DESCRIPTION, location), "location", (GENERAL_NAME_it) } };

c_fn const ASN1_ITEM * ACCESS_DESCRIPTION_it(void) {
  static const ASN1_ITEM local_it = { 1, 16, ACCESS_DESCRIPTION_seq_tt, (sizeof((ACCESS_DESCRIPTION_seq_tt))) / (sizeof(ASN1_TEMPLATE)), ((void *)0), (sizeof(ACCESS_DESCRIPTION)), "ACCESS_DESCRIPTION" };
  return &local_it;
}

c_fn ACCESS_DESCRIPTION * d2i_ACCESS_DESCRIPTION(ACCESS_DESCRIPTION * * a, const unsigned char * * in, long len) {
  return (ACCESS_DESCRIPTION *)ASN1_item_d2i((ASN1_VALUE * *)a, in, len, (ACCESS_DESCRIPTION_it()));
}

c_fn int i2d_ACCESS_DESCRIPTION(const ACCESS_DESCRIPTION * a, unsigned char * * out) {
  return ASN1_item_i2d((const ASN1_VALUE *)a, out, (ACCESS_DESCRIPTION_it()));
}

c_fn ACCESS_DESCRIPTION * ACCESS_DESCRIPTION_new(void) {
  return (ACCESS_DESCRIPTION *)ASN1_item_new((ACCESS_DESCRIPTION_it()));
}

c_fn void ACCESS_DESCRIPTION_free(ACCESS_DESCRIPTION * a) {
  ASN1_item_free((ASN1_VALUE *)a, (ACCESS_DESCRIPTION_it()));
}

c_global static const ASN1_TEMPLATE AUTHORITY_INFO_ACCESS_item_tt = { ((2 << 1)), (0), 0, "GeneralNames", (ACCESS_DESCRIPTION_it) };

c_fn const ASN1_ITEM * AUTHORITY_INFO_ACCESS_it(void) {
  static const ASN1_ITEM local_it = { 0, -1, &AUTHORITY_INFO_ACCESS_item_tt, 0, ((void *)0), 0, "AUTHORITY_INFO_ACCESS" };
  return &local_it;
}

c_fn AUTHORITY_INFO_ACCESS * d2i_AUTHORITY_INFO_ACCESS(AUTHORITY_INFO_ACCESS * * a, const unsigned char * * in, long len) {
  return (AUTHORITY_INFO_ACCESS *)ASN1_item_d2i((ASN1_VALUE * *)a, in, len, (AUTHORITY_INFO_ACCESS_it()));
}

c_fn int i2d_AUTHORITY_INFO_ACCESS(const AUTHORITY_INFO_ACCESS * a, unsigned char * * out) {
  return ASN1_item_i2d((const ASN1_VALUE *)a, out, (AUTHORITY_INFO_ACCESS_it()));
}

c_fn AUTHORITY_INFO_ACCESS * AUTHORITY_INFO_ACCESS_new(void) {
  return (AUTHORITY_INFO_ACCESS *)ASN1_item_new((AUTHORITY_INFO_ACCESS_it()));
}

c_fn void AUTHORITY_INFO_ACCESS_free(AUTHORITY_INFO_ACCESS * a) {
  ASN1_item_free((ASN1_VALUE *)a, (AUTHORITY_INFO_ACCESS_it()));
}

c_fn static struct stack_st_CONF_VALUE * i2v_AUTHORITY_INFO_ACCESS(X509V3_EXT_METHOD * method, AUTHORITY_INFO_ACCESS * ainfo, struct stack_st_CONF_VALUE * ret) {
  ACCESS_DESCRIPTION * desc;
  int i;
  char objtmp[80];
  char * ntmp;
  CONF_VALUE * vtmp;
  struct stack_st_CONF_VALUE * tret = ret;
  for (i = 0; i < OPENSSL_sk_num(ossl_check_const_ACCESS_DESCRIPTION_sk_type(ainfo)); i++) {
    struct stack_st_CONF_VALUE * tmp;
    desc = ((ACCESS_DESCRIPTION *)OPENSSL_sk_value(ossl_check_const_ACCESS_DESCRIPTION_sk_type(ainfo), (i)));
    tmp = i2v_GENERAL_NAME(method, desc->location, tret);
    if (tmp == ((void *)0)) {
      (ERR_new(), ERR_set_debug("crypto/x509/v3_info.c", 76, __func__), ERR_set_error)((34), ((13 | (2 << 18L))), ((void *)0));
      goto err;
    }
    tret = tmp;
    vtmp = ((CONF_VALUE *)OPENSSL_sk_value(ossl_check_const_CONF_VALUE_sk_type(tret), (i)));
    i2t_ASN1_OBJECT(objtmp, (sizeof((objtmp))), desc->method);
    if (ossl_asprintf(&ntmp, "%s - %s", objtmp, vtmp->name) < 0)
      goto err;
    CRYPTO_free(vtmp->name, "crypto/x509/v3_info.c", 84);
    vtmp->name = ntmp;
  }
  if (ret == ((void *)0) && tret == ((void *)0))
    return ((struct stack_st_CONF_VALUE *)OPENSSL_sk_set_thunks(OPENSSL_sk_set_copy_thunks(OPENSSL_sk_set_cmp_thunks(OPENSSL_sk_new_null(), sk_CONF_VALUE_cmpfunc_thunk), sk_CONF_VALUE_copyfunc_thunk), sk_CONF_VALUE_freefunc_thunk));
  return tret;
  err:
  if (ret == ((void *)0) && tret != ((void *)0))
    OPENSSL_sk_pop_free(ossl_check_CONF_VALUE_sk_type(tret), ossl_check_CONF_VALUE_freefunc_type(X509V3_conf_free));
  return ((void *)0);
}

c_fn static AUTHORITY_INFO_ACCESS * v2i_AUTHORITY_INFO_ACCESS(X509V3_EXT_METHOD * method, X509V3_CTX * ctx, struct stack_st_CONF_VALUE * nval) {
  AUTHORITY_INFO_ACCESS * ainfo = ((void *)0);
  CONF_VALUE * cnf;
  CONF_VALUE ctmp;
  ACCESS_DESCRIPTION * acc;
  int i;
  const int num = OPENSSL_sk_num(ossl_check_const_CONF_VALUE_sk_type(nval));
  char * objtmp;
  char * ptmp;
  if ((ainfo = ((struct stack_st_ACCESS_DESCRIPTION *)OPENSSL_sk_set_thunks(OPENSSL_sk_set_copy_thunks(OPENSSL_sk_set_cmp_thunks(OPENSSL_sk_new_reserve(ossl_check_ACCESS_DESCRIPTION_compfunc_type(((void *)0)), (num)), sk_ACCESS_DESCRIPTION_cmpfunc_thunk), sk_ACCESS_DESCRIPTION_copyfunc_thunk), sk_ACCESS_DESCRIPTION_freefunc_thunk))) == ((void *)0)) {
    (ERR_new(), ERR_set_debug("crypto/x509/v3_info.c", 111, __func__), ERR_set_error)((34), ((15 | (2 << 18L))), ((void *)0));
    return ((void *)0);
  }
  for (i = 0; i < num; i++) {
    cnf = ((CONF_VALUE *)OPENSSL_sk_value(ossl_check_const_CONF_VALUE_sk_type(nval), (i)));
    if ((acc = ACCESS_DESCRIPTION_new()) == ((void *)0)) {
      (ERR_new(), ERR_set_debug("crypto/x509/v3_info.c", 117, __func__), ERR_set_error)((34), ((13 | (2 << 18L))), ((void *)0));
      goto err;
    }
    OPENSSL_sk_push(ossl_check_ACCESS_DESCRIPTION_sk_type(ainfo), ossl_check_ACCESS_DESCRIPTION_type(acc));
    ptmp = strchr(cnf->name, ';');
    if (ptmp == ((void *)0)) {
      (ERR_new(), ERR_set_debug("crypto/x509/v3_info.c", 123, __func__), ERR_set_error)((34), (143), ((void *)0));
      goto err;
    }
    ctmp.name = ptmp + 1;
    ctmp.value = cnf->value;
    if (!v2i_GENERAL_NAME_ex(acc->location, method, ctx, &ctmp, 0))
      goto err;
    if ((objtmp = CRYPTO_strndup(cnf->name, ptmp - cnf->name, "crypto/x509/v3_info.c", 130)) == ((void *)0))
      goto err;
    acc->method = OBJ_txt2obj(objtmp, 0);
    if (!acc->method) {
      (ERR_new(), ERR_set_debug("crypto/x509/v3_info.c", 134, __func__), ERR_set_error)(34, 119, "value=%s", objtmp);
      CRYPTO_free(objtmp, "crypto/x509/v3_info.c", 136);
      goto err;
    }
    CRYPTO_free(objtmp, "crypto/x509/v3_info.c", 139);
  }
  return ainfo;
  err:
  OPENSSL_sk_pop_free(ossl_check_ACCESS_DESCRIPTION_sk_type(ainfo), ossl_check_ACCESS_DESCRIPTION_freefunc_type(ACCESS_DESCRIPTION_free));
  return ((void *)0);
}

c_fn int i2a_ACCESS_DESCRIPTION(BIO * bp, const ACCESS_DESCRIPTION * a) {
  i2a_ASN1_OBJECT(bp, a->method);
  return 2;
}

c_tu_end sourceTU

end OpenSSL.CryptoX509.V3Info
