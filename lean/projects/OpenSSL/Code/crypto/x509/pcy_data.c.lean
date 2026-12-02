import C99.DSL

set_option maxRecDepth 2000000
set_option maxHeartbeats 0

namespace OpenSSL.CryptoX509.PcyData

open C99

c_tu_begin sourceTU "crypto/x509/pcy_data.c"


c_typedef unsigned long size_t;

c_fwd struct stack_st;

c_typedef struct stack_st OPENSSL_STACK;

c_typedef void (*OPENSSL_sk_freefunc)(void *);

c_typedef void (*OPENSSL_sk_freefunc_thunk)(OPENSSL_sk_freefunc, void *);

c_typedef void * (*OPENSSL_sk_copyfunc)(const void *);

c_typedef void * (*OPENSSL_sk_copyfunc_thunk)(OPENSSL_sk_copyfunc, const void *);

c_proto OPENSSL_STACK * OPENSSL_sk_new_null(void);

c_proto OPENSSL_STACK * OPENSSL_sk_set_thunks(OPENSSL_STACK * st, OPENSSL_sk_freefunc_thunk f_thunk);

c_typedef int (*c2lean_fp_1)(const void *, const void *);

c_proto OPENSSL_STACK * OPENSSL_sk_set_cmp_thunks(OPENSSL_STACK * st, int (*c_thunk)(c2lean_fp_1, const void *, const void *));

c_proto OPENSSL_STACK * OPENSSL_sk_set_copy_thunks(OPENSSL_STACK * st, OPENSSL_sk_copyfunc_thunk cp_thunk);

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

c_pp "void * CRYPTO_zalloc(size_t, const char *, int) __attribute__((malloc));"
c_proto void * CRYPTO_zalloc(size_t num, const char * file, int line);

c_proto void CRYPTO_free(void * ptr, const char * file, int line);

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

c_fwd struct stack_st_ASN1_OBJECT;

c_typedef void (*sk_ASN1_OBJECT_freefunc)(ASN1_OBJECT *);

c_typedef ASN1_OBJECT * (*sk_ASN1_OBJECT_copyfunc)(const ASN1_OBJECT *);

c_fn static inline void sk_ASN1_OBJECT_freefunc_thunk(OPENSSL_sk_freefunc freefunc_arg, void * ptr) {
  sk_ASN1_OBJECT_freefunc freefunc = (sk_ASN1_OBJECT_freefunc)freefunc_arg;
  freefunc((ASN1_OBJECT *)ptr);
}

c_fn static inline void * sk_ASN1_OBJECT_copyfunc_thunk(OPENSSL_sk_copyfunc copyfunc_arg, const void * ptr) {
  sk_ASN1_OBJECT_copyfunc copyfunc = (sk_ASN1_OBJECT_copyfunc)copyfunc_arg;
  return (void *)copyfunc((const ASN1_OBJECT *)ptr);
}

c_fn static inline int sk_ASN1_OBJECT_cmpfunc_thunk(int (*cmp)(const void *, const void *), const void * a, const void * b) {
  int (*realcmp)(const ASN1_OBJECT *const *, const ASN1_OBJECT *const *) = (int (*)(const ASN1_OBJECT *const *, const ASN1_OBJECT *const *))(cmp);
  const ASN1_OBJECT *const * at = (const ASN1_OBJECT *const *)a;
  const ASN1_OBJECT *const * bt = (const ASN1_OBJECT *const *)b;
  return realcmp(at, bt);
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

c_fwd struct stack_st_ASN1_INTEGER;

c_proto void ERR_new(void);

c_proto void ERR_set_debug(const char * file, int line, const char * func);

c_proto void ERR_set_error(int lib, int reason, const char * fmt, ...);

c_proto extern ASN1_OBJECT * OBJ_dup(const ASN1_OBJECT * a);

c_fwd struct stack_st_POLICYQUALINFO;

c_struct NOTICEREF_st {
  ASN1_STRING * organization;
  struct stack_st_ASN1_INTEGER * noticenos;
};

c_typedef struct NOTICEREF_st NOTICEREF;

c_struct USERNOTICE_st {
  NOTICEREF * noticeref;
  ASN1_STRING * exptext;
};

c_typedef struct USERNOTICE_st USERNOTICE;

c_struct POLICYQUALINFO_st {
  ASN1_OBJECT * pqualid;
  union {
    ASN1_IA5STRING * cpsuri;
    USERNOTICE * usernotice;
    ASN1_TYPE * other;
  } d;
};

c_typedef struct POLICYQUALINFO_st POLICYQUALINFO;

c_typedef void (*sk_POLICYQUALINFO_freefunc)(POLICYQUALINFO *);

c_pp "__attribute__((unused))"
c_fn static inline OPENSSL_STACK * ossl_check_POLICYQUALINFO_sk_type(struct stack_st_POLICYQUALINFO * sk) {
  return (OPENSSL_STACK *)sk;
}

c_pp "__attribute__((unused))"
c_fn static inline OPENSSL_sk_freefunc ossl_check_POLICYQUALINFO_freefunc_type(sk_POLICYQUALINFO_freefunc fr) {
  return (OPENSSL_sk_freefunc)fr;
}

c_struct POLICYINFO_st {
  ASN1_OBJECT * policyid;
  struct stack_st_POLICYQUALINFO * qualifiers;
};

c_typedef struct POLICYINFO_st POLICYINFO;

c_proto extern void POLICYQUALINFO_free(POLICYQUALINFO * a);

c_fwd struct X509_POLICY_DATA_st;

c_typedef struct X509_POLICY_DATA_st X509_POLICY_DATA;

c_struct X509_POLICY_DATA_st {
  unsigned int flags;
  ASN1_OBJECT * valid_policy;
  struct stack_st_POLICYQUALINFO * qualifier_set;
  struct stack_st_ASN1_OBJECT * expected_policy_set;
};

c_fn void ossl_policy_data_free(X509_POLICY_DATA * data) {
  if (data == ((void *)0))
    return;
  ASN1_OBJECT_free(data->valid_policy);
  if (!(data->flags & 4))
    OPENSSL_sk_pop_free(ossl_check_POLICYQUALINFO_sk_type(data->qualifier_set), ossl_check_POLICYQUALINFO_freefunc_type(POLICYQUALINFO_free));
  OPENSSL_sk_pop_free(ossl_check_ASN1_OBJECT_sk_type(data->expected_policy_set), ossl_check_ASN1_OBJECT_freefunc_type(ASN1_OBJECT_free));
  CRYPTO_free(data, "crypto/x509/pcy_data.c", 27);
}

c_fn X509_POLICY_DATA * ossl_policy_data_new(POLICYINFO * policy, const ASN1_OBJECT * cid, int crit) {
  X509_POLICY_DATA * ret;
  ASN1_OBJECT * id;
  if (policy == ((void *)0) && cid == ((void *)0))
    return ((void *)0);
  if (cid) {
    id = OBJ_dup(cid);
    if (id == ((void *)0))
      return ((void *)0);
  } else
    id = ((void *)0);
  ret = CRYPTO_zalloc((sizeof((*ret))), "crypto/x509/pcy_data.c", 52);
  if (ret == ((void *)0)) {
    ASN1_OBJECT_free(id);
    return ((void *)0);
  }
  ret->expected_policy_set = ((struct stack_st_ASN1_OBJECT *)OPENSSL_sk_set_thunks(OPENSSL_sk_set_copy_thunks(OPENSSL_sk_set_cmp_thunks(OPENSSL_sk_new_null(), sk_ASN1_OBJECT_cmpfunc_thunk), sk_ASN1_OBJECT_copyfunc_thunk), sk_ASN1_OBJECT_freefunc_thunk));
  if (ret->expected_policy_set == ((void *)0)) {
    CRYPTO_free(ret, "crypto/x509/pcy_data.c", 59);
    ASN1_OBJECT_free(id);
    (ERR_new(), ERR_set_debug("crypto/x509/pcy_data.c", 61, __func__), ERR_set_error)((34), ((15 | (2 << 18L))), ((void *)0));
    return ((void *)0);
  }
  if (crit)
    ret->flags = 16;
  if (id)
    ret->valid_policy = id;
  else {
    ret->valid_policy = policy->policyid;
    policy->policyid = ((void *)0);
  }
  if (policy) {
    ret->qualifier_set = policy->qualifiers;
    policy->qualifiers = ((void *)0);
  }
  return ret;
}

c_tu_end sourceTU

end OpenSSL.CryptoX509.PcyData
