import C99.DSL

set_option maxRecDepth 2000000
set_option maxHeartbeats 0

namespace OpenSSL.CryptoX509.XIetfatt

open C99

c_tu_begin sourceTU "crypto/x509/x_ietfatt.c"

c_fwd struct stack_st;

c_typedef struct stack_st OPENSSL_STACK;

c_typedef void (*OPENSSL_sk_freefunc)(void *);

c_typedef void (*OPENSSL_sk_freefunc_thunk)(OPENSSL_sk_freefunc, void *);

c_typedef void * (*OPENSSL_sk_copyfunc)(const void *);

c_typedef void * (*OPENSSL_sk_copyfunc_thunk)(OPENSSL_sk_copyfunc, const void *);

c_proto int OPENSSL_sk_num(const OPENSSL_STACK * arg0);

c_proto void * OPENSSL_sk_value(const OPENSSL_STACK * arg0, int arg1);

c_proto OPENSSL_STACK * OPENSSL_sk_new_null(void);

c_proto OPENSSL_STACK * OPENSSL_sk_set_thunks(OPENSSL_STACK * st, OPENSSL_sk_freefunc_thunk f_thunk);

c_typedef int (*c2lean_fp_1)(const void *, const void *);

c_proto OPENSSL_STACK * OPENSSL_sk_set_cmp_thunks(OPENSSL_STACK * st, int (*c_thunk)(c2lean_fp_1, const void *, const void *));

c_proto OPENSSL_STACK * OPENSSL_sk_set_copy_thunks(OPENSSL_STACK * st, OPENSSL_sk_copyfunc_thunk cp_thunk);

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

c_fwd struct X509_name_st;

c_typedef struct X509_name_st X509_NAME;

c_proto int BIO_printf(BIO * bio, const char * format, ...);

c_proto void ERR_new(void);

c_proto void ERR_set_debug(const char * file, int line, const char * func);

c_proto void ERR_set_error(int lib, int reason, const char * fmt, ...);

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

c_proto extern const ASN1_ITEM * ASN1_OCTET_STRING_it(void);

c_proto extern const ASN1_ITEM * ASN1_UTF8STRING_it(void);

c_proto int ASN1_STRING_print(BIO * bp, const ASN1_STRING * v);

c_proto ASN1_VALUE * ASN1_item_new(const ASN1_ITEM * it);

c_proto void ASN1_item_free(ASN1_VALUE * val, const ASN1_ITEM * it);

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

c_proto int OBJ_obj2txt(char * buf, int buf_len, const ASN1_OBJECT * a, int no_name);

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

c_proto int GENERAL_NAME_print(BIO * out, GENERAL_NAME * gen);

c_proto extern void GENERAL_NAMES_free(GENERAL_NAMES * a);

c_fwd struct OSSL_IETF_ATTR_SYNTAX_VALUE_st;

c_typedef struct OSSL_IETF_ATTR_SYNTAX_VALUE_st OSSL_IETF_ATTR_SYNTAX_VALUE;

c_fwd struct OSSL_IETF_ATTR_SYNTAX_st;

c_typedef struct OSSL_IETF_ATTR_SYNTAX_st OSSL_IETF_ATTR_SYNTAX;

c_fwd struct stack_st_OSSL_IETF_ATTR_SYNTAX_VALUE;

c_typedef void (*sk_OSSL_IETF_ATTR_SYNTAX_VALUE_freefunc)(OSSL_IETF_ATTR_SYNTAX_VALUE *);

c_typedef OSSL_IETF_ATTR_SYNTAX_VALUE * (*sk_OSSL_IETF_ATTR_SYNTAX_VALUE_copyfunc)(const OSSL_IETF_ATTR_SYNTAX_VALUE *);

c_fn static inline void sk_OSSL_IETF_ATTR_SYNTAX_VALUE_freefunc_thunk(OPENSSL_sk_freefunc freefunc_arg, void * ptr) {
  sk_OSSL_IETF_ATTR_SYNTAX_VALUE_freefunc freefunc = (sk_OSSL_IETF_ATTR_SYNTAX_VALUE_freefunc)freefunc_arg;
  freefunc((OSSL_IETF_ATTR_SYNTAX_VALUE *)ptr);
}

c_fn static inline void * sk_OSSL_IETF_ATTR_SYNTAX_VALUE_copyfunc_thunk(OPENSSL_sk_copyfunc copyfunc_arg, const void * ptr) {
  sk_OSSL_IETF_ATTR_SYNTAX_VALUE_copyfunc copyfunc = (sk_OSSL_IETF_ATTR_SYNTAX_VALUE_copyfunc)copyfunc_arg;
  return (void *)copyfunc((const OSSL_IETF_ATTR_SYNTAX_VALUE *)ptr);
}

c_fn static inline int sk_OSSL_IETF_ATTR_SYNTAX_VALUE_cmpfunc_thunk(int (*cmp)(const void *, const void *), const void * a, const void * b) {
  int (*realcmp)(const OSSL_IETF_ATTR_SYNTAX_VALUE *const *, const OSSL_IETF_ATTR_SYNTAX_VALUE *const *) = (int (*)(const OSSL_IETF_ATTR_SYNTAX_VALUE *const *, const OSSL_IETF_ATTR_SYNTAX_VALUE *const *))(cmp);
  const OSSL_IETF_ATTR_SYNTAX_VALUE *const * at = (const OSSL_IETF_ATTR_SYNTAX_VALUE *const *)a;
  const OSSL_IETF_ATTR_SYNTAX_VALUE *const * bt = (const OSSL_IETF_ATTR_SYNTAX_VALUE *const *)b;
  return realcmp(at, bt);
}

c_pp "__attribute__((unused))"
c_fn static inline OSSL_IETF_ATTR_SYNTAX_VALUE * ossl_check_OSSL_IETF_ATTR_SYNTAX_VALUE_type(OSSL_IETF_ATTR_SYNTAX_VALUE * ptr) {
  return ptr;
}

c_pp "__attribute__((unused))"
c_fn static inline const OPENSSL_STACK * ossl_check_const_OSSL_IETF_ATTR_SYNTAX_VALUE_sk_type(const struct stack_st_OSSL_IETF_ATTR_SYNTAX_VALUE * sk) {
  return (const OPENSSL_STACK *)sk;
}

c_pp "__attribute__((unused))"
c_fn static inline OPENSSL_STACK * ossl_check_OSSL_IETF_ATTR_SYNTAX_VALUE_sk_type(struct stack_st_OSSL_IETF_ATTR_SYNTAX_VALUE * sk) {
  return (OPENSSL_STACK *)sk;
}

c_proto extern const ASN1_ITEM * OSSL_IETF_ATTR_SYNTAX_VALUE_it(void);

c_proto extern OSSL_IETF_ATTR_SYNTAX_VALUE * OSSL_IETF_ATTR_SYNTAX_VALUE_new(void);

c_proto extern void OSSL_IETF_ATTR_SYNTAX_VALUE_free(OSSL_IETF_ATTR_SYNTAX_VALUE * a);

c_proto extern void OSSL_IETF_ATTR_SYNTAX_free(OSSL_IETF_ATTR_SYNTAX * a);

c_proto extern const ASN1_ITEM * OSSL_IETF_ATTR_SYNTAX_it(void);

c_proto int OSSL_IETF_ATTR_SYNTAX_get_value_num(const OSSL_IETF_ATTR_SYNTAX * a);

c_proto void * OSSL_IETF_ATTR_SYNTAX_get0_value(const OSSL_IETF_ATTR_SYNTAX * a, int ind, int * type);

c_struct OSSL_IETF_ATTR_SYNTAX_VALUE_st {
  int type;
  union {
    ASN1_OCTET_STRING * octets;
    ASN1_OBJECT * oid;
    ASN1_UTF8STRING * string;
  } u;
};

c_struct OSSL_IETF_ATTR_SYNTAX_st {
  GENERAL_NAMES * policyAuthority;
  int type;
  struct stack_st_OSSL_IETF_ATTR_SYNTAX_VALUE * values;
};

c_global static const ASN1_TEMPLATE OSSL_IETF_ATTR_SYNTAX_VALUE_ch_tt[3] = { { (0), (0), __builtin_offsetof(OSSL_IETF_ATTR_SYNTAX_VALUE, u.octets), "u.octets", (ASN1_OCTET_STRING_it) }, { (0), (0), __builtin_offsetof(OSSL_IETF_ATTR_SYNTAX_VALUE, u.oid), "u.oid", (ASN1_OBJECT_it) }, { (0), (0), __builtin_offsetof(OSSL_IETF_ATTR_SYNTAX_VALUE, u.string), "u.string", (ASN1_UTF8STRING_it) } };

c_fn const ASN1_ITEM * OSSL_IETF_ATTR_SYNTAX_VALUE_it(void) {
  static const ASN1_ITEM local_it = { 2, __builtin_offsetof(OSSL_IETF_ATTR_SYNTAX_VALUE, type), OSSL_IETF_ATTR_SYNTAX_VALUE_ch_tt, (sizeof((OSSL_IETF_ATTR_SYNTAX_VALUE_ch_tt))) / (sizeof(ASN1_TEMPLATE)), ((void *)0), (sizeof(OSSL_IETF_ATTR_SYNTAX_VALUE)), "OSSL_IETF_ATTR_SYNTAX_VALUE" };
  return &local_it;
}

c_global static const ASN1_TEMPLATE OSSL_IETF_ATTR_SYNTAX_seq_tt[2] = { { (((1 << 3) | (2 << 6)) | ((2 << 1) | (1))), (0), __builtin_offsetof(OSSL_IETF_ATTR_SYNTAX, policyAuthority), "policyAuthority", (GENERAL_NAME_it) }, { ((2 << 1)), (0), __builtin_offsetof(OSSL_IETF_ATTR_SYNTAX, values), "values", (OSSL_IETF_ATTR_SYNTAX_VALUE_it) } };

c_fn const ASN1_ITEM * OSSL_IETF_ATTR_SYNTAX_it(void) {
  static const ASN1_ITEM local_it = { 1, 16, OSSL_IETF_ATTR_SYNTAX_seq_tt, (sizeof((OSSL_IETF_ATTR_SYNTAX_seq_tt))) / (sizeof(ASN1_TEMPLATE)), ((void *)0), (sizeof(OSSL_IETF_ATTR_SYNTAX)), "OSSL_IETF_ATTR_SYNTAX" };
  return &local_it;
}

c_fn OSSL_IETF_ATTR_SYNTAX * OSSL_IETF_ATTR_SYNTAX_new(void) {
  return (OSSL_IETF_ATTR_SYNTAX *)ASN1_item_new((OSSL_IETF_ATTR_SYNTAX_it()));
}

c_fn void OSSL_IETF_ATTR_SYNTAX_free(OSSL_IETF_ATTR_SYNTAX * a) {
  ASN1_item_free((ASN1_VALUE *)a, (OSSL_IETF_ATTR_SYNTAX_it()));
}

c_fn OSSL_IETF_ATTR_SYNTAX_VALUE * OSSL_IETF_ATTR_SYNTAX_VALUE_new(void) {
  return (OSSL_IETF_ATTR_SYNTAX_VALUE *)ASN1_item_new((OSSL_IETF_ATTR_SYNTAX_VALUE_it()));
}

c_fn void OSSL_IETF_ATTR_SYNTAX_VALUE_free(OSSL_IETF_ATTR_SYNTAX_VALUE * a) {
  ASN1_item_free((ASN1_VALUE *)a, (OSSL_IETF_ATTR_SYNTAX_VALUE_it()));
}

c_fn OSSL_IETF_ATTR_SYNTAX * d2i_OSSL_IETF_ATTR_SYNTAX(OSSL_IETF_ATTR_SYNTAX * * a, const unsigned char * * in, long len) {
  OSSL_IETF_ATTR_SYNTAX * ias;
  int i;
  ias = (OSSL_IETF_ATTR_SYNTAX *)ASN1_item_d2i((ASN1_VALUE * *)a, in, len, (OSSL_IETF_ATTR_SYNTAX_it()));
  if (ias == ((void *)0))
    return ias;
  for (i = 0; i < OPENSSL_sk_num(ossl_check_const_OSSL_IETF_ATTR_SYNTAX_VALUE_sk_type(ias->values)); i++) {
    OSSL_IETF_ATTR_SYNTAX_VALUE * val;
    val = ((OSSL_IETF_ATTR_SYNTAX_VALUE *)OPENSSL_sk_value(ossl_check_const_OSSL_IETF_ATTR_SYNTAX_VALUE_sk_type(ias->values), (i)));
    if (i == 0)
      ias->type = val->type;
    else
      if (val->type != ias->type)
        goto invalid_types;
  }
  return ias;
  invalid_types:
  OSSL_IETF_ATTR_SYNTAX_free(ias);
  if (a)
    *a = ((void *)0);
  (ERR_new(), ERR_set_debug("crypto/x509/x_ietfatt.c", 87, __func__), ERR_set_error)((34), ((262 | (2 << 18L))), ((void *)0));
  return ((void *)0);
}

c_fn int i2d_OSSL_IETF_ATTR_SYNTAX(const OSSL_IETF_ATTR_SYNTAX * a, unsigned char * * out) {
  return ASN1_item_i2d((const ASN1_VALUE *)a, out, (OSSL_IETF_ATTR_SYNTAX_it()));
}

c_fn int OSSL_IETF_ATTR_SYNTAX_get_value_num(const OSSL_IETF_ATTR_SYNTAX * a) {
  if (a->values == ((void *)0))
    return 0;
  return OPENSSL_sk_num(ossl_check_const_OSSL_IETF_ATTR_SYNTAX_VALUE_sk_type(a->values));
}

c_fn const GENERAL_NAMES * OSSL_IETF_ATTR_SYNTAX_get0_policyAuthority(const OSSL_IETF_ATTR_SYNTAX * a) {
  return a->policyAuthority;
}

c_fn void OSSL_IETF_ATTR_SYNTAX_set0_policyAuthority(OSSL_IETF_ATTR_SYNTAX * a, GENERAL_NAMES * names) {
  GENERAL_NAMES_free(a->policyAuthority);
  a->policyAuthority = names;
}

c_fn void * OSSL_IETF_ATTR_SYNTAX_get0_value(const OSSL_IETF_ATTR_SYNTAX * a, int ind, int * type) {
  OSSL_IETF_ATTR_SYNTAX_VALUE * val;
  val = ((OSSL_IETF_ATTR_SYNTAX_VALUE *)OPENSSL_sk_value(ossl_check_const_OSSL_IETF_ATTR_SYNTAX_VALUE_sk_type(a->values), (ind)));
  if (val == ((void *)0))
    return ((void *)0);
  if (type != ((void *)0))
    *type = val->type;
  switch (val->type) {
  case 0:
    return val->u.octets;
  case 1:
    return val->u.oid;
  case 2:
    return val->u.string;
  }
  return ((void *)0);
}

c_fn int OSSL_IETF_ATTR_SYNTAX_add1_value(OSSL_IETF_ATTR_SYNTAX * a, int type, void * data) {
  OSSL_IETF_ATTR_SYNTAX_VALUE * val;
  if (data == ((void *)0))
    return 0;
  if (a->values == ((void *)0)) {
    if ((a->values = ((struct stack_st_OSSL_IETF_ATTR_SYNTAX_VALUE *)OPENSSL_sk_set_thunks(OPENSSL_sk_set_copy_thunks(OPENSSL_sk_set_cmp_thunks(OPENSSL_sk_new_null(), sk_OSSL_IETF_ATTR_SYNTAX_VALUE_cmpfunc_thunk), sk_OSSL_IETF_ATTR_SYNTAX_VALUE_copyfunc_thunk), sk_OSSL_IETF_ATTR_SYNTAX_VALUE_freefunc_thunk))) == ((void *)0))
      goto err;
    a->type = type;
  }
  if (type != a->type) {
    (ERR_new(), ERR_set_debug("crypto/x509/x_ietfatt.c", 157, __func__), ERR_set_error)((34), ((262 | (2 << 18L))), ((void *)0));
    return 0;
  }
  if ((val = OSSL_IETF_ATTR_SYNTAX_VALUE_new()) == ((void *)0))
    goto err;
  val->type = type;
  switch (type) {
  case 0:
    val->u.octets = data;
  break;
  case 1:
    val->u.oid = data;
  break;
  case 2:
    val->u.string = data;
  break;
  default:
    OSSL_IETF_ATTR_SYNTAX_VALUE_free(val);
  (ERR_new(), ERR_set_debug("crypto/x509/x_ietfatt.c", 177, __func__), ERR_set_error)((34), ((262 | (2 << 18L))), ((void *)0));
  return 0;
  }
  if (OPENSSL_sk_push(ossl_check_OSSL_IETF_ATTR_SYNTAX_VALUE_sk_type(a->values), ossl_check_OSSL_IETF_ATTR_SYNTAX_VALUE_type(val)) <= 0) {
    OSSL_IETF_ATTR_SYNTAX_VALUE_free(val);
    return 0;
  }
  return 1;
  err:
  (ERR_new(), ERR_set_debug("crypto/x509/x_ietfatt.c", 189, __func__), ERR_set_error)((34), ((15 | (2 << 18L))), ((void *)0));
  return 0;
}

c_fn int OSSL_IETF_ATTR_SYNTAX_print(BIO * bp, OSSL_IETF_ATTR_SYNTAX * a, int indent) {
  int i;
  if (a->policyAuthority != ((void *)0)) {
    for (i = 0; i < OPENSSL_sk_num(ossl_check_const_GENERAL_NAME_sk_type(a->policyAuthority)); i++) {
      if (BIO_printf(bp, "%*s", indent, "") <= 0)
        goto err;
      if (GENERAL_NAME_print(bp, ((GENERAL_NAME *)OPENSSL_sk_value(ossl_check_const_GENERAL_NAME_sk_type(a->policyAuthority), (i)))) <= 0)
        goto err;
      if (BIO_printf(bp, "\x0a") <= 0)
        goto err;
    }
  }
  for (i = 0; i < OSSL_IETF_ATTR_SYNTAX_get_value_num(a); i++) {
    char oidstr[80];
    int ietf_type;
    void * attr_value = OSSL_IETF_ATTR_SYNTAX_get0_value(a, i, &ietf_type);
    if (attr_value == ((void *)0))
      goto err;
    if (BIO_printf(bp, "%*s", indent, "") <= 0)
      goto err;
    switch (ietf_type) {
    case 1:
      OBJ_obj2txt(oidstr, (sizeof((oidstr))), attr_value, 0);
    BIO_printf(bp, "%.*s", (int)(sizeof((oidstr))), oidstr);
    break;
    case 0:
    case 2:
      ASN1_STRING_print(bp, attr_value);
    break;
    }
  }
  if (BIO_printf(bp, "\x0a") <= 0)
    goto err;
  return 1;
  err:
  return 0;
}

c_tu_end sourceTU

end OpenSSL.CryptoX509.XIetfatt
