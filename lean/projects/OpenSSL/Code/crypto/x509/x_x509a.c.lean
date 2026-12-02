import C99.DSL

set_option maxRecDepth 2000000
set_option maxHeartbeats 0

namespace OpenSSL.CryptoX509.XX509a

open C99

c_tu_begin sourceTU "crypto/x509/x_x509a.c"


c_typedef unsigned long size_t;

c_typedef unsigned char __uint8_t;

c_typedef unsigned int __uint32_t;

c_typedef unsigned long __uint64_t;

c_pp "extern unsigned long strlen(const char *) __attribute__((nothrow, pure, nonnull(1)));"
c_proto extern unsigned long strlen(const char * __s);

c_typedef __uint8_t uint8_t;

c_typedef __uint32_t uint32_t;

c_typedef __uint64_t uint64_t;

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

c_typedef int ASN1_NULL;

c_fwd struct asn1_type_st;

c_typedef struct asn1_type_st ASN1_TYPE;

c_fwd struct asn1_object_st;

c_typedef struct asn1_object_st ASN1_OBJECT;

c_fwd struct ASN1_ITEM_st;

c_typedef struct ASN1_ITEM_st ASN1_ITEM;

c_fwd struct buf_mem_st;

c_typedef struct buf_mem_st BUF_MEM;

c_fwd struct x509_st;

c_typedef struct x509_st X509;

c_fwd struct X509_algor_st;

c_typedef struct X509_algor_st X509_ALGOR;

c_fwd struct X509_name_st;

c_typedef struct X509_name_st X509_NAME;

c_fwd struct X509_pubkey_st;

c_typedef struct X509_pubkey_st X509_PUBKEY;

c_fwd struct X509_POLICY_CACHE_st;

c_typedef struct X509_POLICY_CACHE_st X509_POLICY_CACHE;

c_fwd struct AUTHORITY_KEYID_st;

c_typedef struct AUTHORITY_KEYID_st AUTHORITY_KEYID;

c_fwd struct NAME_CONSTRAINTS_st;

c_typedef struct NAME_CONSTRAINTS_st NAME_CONSTRAINTS;

c_fwd struct crypto_ex_data_st;

c_typedef struct crypto_ex_data_st CRYPTO_EX_DATA;

c_fwd struct ossl_lib_ctx_st;

c_typedef struct ossl_lib_ctx_st OSSL_LIB_CTX;

c_typedef void CRYPTO_RWLOCK;

c_fwd struct stack_st_void;

c_struct crypto_ex_data_st {
  OSSL_LIB_CTX * ctx;
  struct stack_st_void * sk;
};

c_fwd struct stack_st_void;

c_struct buf_mem_st {
  size_t length;
  char * data;
  size_t max;
  unsigned long flags;
};

c_fwd struct stack_st_X509_ALGOR;

c_struct ASN1_ENCODING_st {
  unsigned char * enc;
  long len;
  int modified;
};

c_typedef struct ASN1_ENCODING_st ASN1_ENCODING;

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
c_fn static inline ASN1_OBJECT * ossl_check_ASN1_OBJECT_type(ASN1_OBJECT * ptr) {
  return ptr;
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

c_proto extern ASN1_OCTET_STRING * ASN1_OCTET_STRING_new(void);

c_proto extern void ASN1_OCTET_STRING_free(ASN1_OCTET_STRING * a);

c_proto extern const ASN1_ITEM * ASN1_OCTET_STRING_it(void);

c_proto extern ASN1_UTF8STRING * ASN1_UTF8STRING_new(void);

c_proto extern void ASN1_UTF8STRING_free(ASN1_UTF8STRING * a);

c_proto extern const ASN1_ITEM * ASN1_UTF8STRING_it(void);

c_proto ASN1_VALUE * ASN1_item_new(const ASN1_ITEM * it);

c_proto void ASN1_item_free(ASN1_VALUE * val, const ASN1_ITEM * it);

c_proto ASN1_VALUE * ASN1_item_d2i(ASN1_VALUE * * val, const unsigned char * * in, long len, const ASN1_ITEM * it);

c_proto int ASN1_item_i2d(const ASN1_VALUE * val, unsigned char * * out, const ASN1_ITEM * it);

c_proto extern ASN1_OBJECT * OBJ_dup(const ASN1_OBJECT * a);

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

c_struct X509_algor_st {
  ASN1_OBJECT * algorithm;
  ASN1_TYPE * parameter;
};

c_struct X509_val_st {
  ASN1_TIME * notBefore;
  ASN1_TIME * notAfter;
};

c_typedef struct X509_val_st X509_VAL;

c_fwd struct stack_st_X509_NAME_ENTRY;

c_fwd struct stack_st_X509_EXTENSION;

c_fwd struct x509_cert_aux_st;

c_typedef struct x509_cert_aux_st X509_CERT_AUX;

c_fwd struct x509_cinf_st;

c_typedef struct x509_cinf_st X509_CINF;

c_proto extern const ASN1_ITEM * X509_ALGOR_it(void);

c_proto extern X509_CERT_AUX * X509_CERT_AUX_new(void);

c_proto extern const ASN1_ITEM * X509_CERT_AUX_it(void);

c_typedef struct {
  _Atomic(int) val;
} CRYPTO_REF_COUNT;

c_fwd struct stack_st_GENERAL_NAME;

c_typedef struct stack_st_GENERAL_NAME GENERAL_NAMES;

c_fwd struct stack_st_DIST_POINT;

c_struct AUTHORITY_KEYID_st {
  ASN1_OCTET_STRING * keyid;
  GENERAL_NAMES * issuer;
  ASN1_INTEGER * serial;
};

c_fwd struct stack_st_GENERAL_SUBTREE;

c_struct NAME_CONSTRAINTS_st {
  struct stack_st_GENERAL_SUBTREE * permittedSubtrees;
  struct stack_st_GENERAL_SUBTREE * excludedSubtrees;
};

c_fwd struct stack_st_ASIdOrRange;

c_typedef struct stack_st_ASIdOrRange ASIdOrRanges;

c_struct ASIdentifierChoice_st {
  int type;
  union {
    ASN1_NULL * inherit;
    ASIdOrRanges * asIdsOrRanges;
  } u;
};

c_typedef struct ASIdentifierChoice_st ASIdentifierChoice;

c_struct ASIdentifiers_st {
  ASIdentifierChoice * asnum;
  ASIdentifierChoice * rdi;
};

c_fwd struct stack_st_IPAddressFamily;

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

c_struct X509_name_st {
  struct stack_st_X509_NAME_ENTRY * entries;
  int modified;
  BUF_MEM * bytes;
  unsigned char * canon_enc;
  int canon_enclen;
  uint64_t canon_hash;
};

c_struct x509_cert_aux_st {
  struct stack_st_ASN1_OBJECT * trust;
  struct stack_st_ASN1_OBJECT * reject;
  ASN1_UTF8STRING * alias;
  ASN1_OCTET_STRING * keyid;
  struct stack_st_X509_ALGOR * other;
};

c_struct x509_cinf_st {
  ASN1_INTEGER * version;
  ASN1_INTEGER serialNumber;
  X509_ALGOR signature;
  X509_NAME * issuer;
  X509_VAL validity;
  X509_NAME * subject;
  X509_PUBKEY * key;
  ASN1_BIT_STRING * issuerUID;
  ASN1_BIT_STRING * subjectUID;
  struct stack_st_X509_EXTENSION * extensions;
  ASN1_ENCODING enc;
};

c_struct x509_st {
  X509_CINF cert_info;
  X509_ALGOR sig_alg;
  ASN1_BIT_STRING signature;
  CRYPTO_REF_COUNT references;
  CRYPTO_EX_DATA ex_data;
  long ex_pathlen;
  long ex_pcpathlen;
  uint32_t ex_flags;
  uint32_t ex_kusage;
  uint32_t ex_xkusage;
  uint32_t ex_nscert;
  ASN1_OCTET_STRING * skid;
  AUTHORITY_KEYID * akid;
  X509_POLICY_CACHE * policy_cache;
  struct stack_st_DIST_POINT * crldp;
  struct stack_st_GENERAL_NAME * altname;
  NAME_CONSTRAINTS * nc;
  struct stack_st_IPAddressFamily * rfc3779_addr;
  struct ASIdentifiers_st * rfc3779_asid;
  unsigned char fingerprint[8];
  X509_CERT_AUX * aux;
  CRYPTO_RWLOCK * lock;
  volatile int ex_cached;
  ASN1_OCTET_STRING * distinguishing_id;
};

c_proto static X509_CERT_AUX * aux_get(X509 * x);

c_global static const ASN1_TEMPLATE X509_CERT_AUX_seq_tt[5] = { { ((2 << 1) | (1)), (0), __builtin_offsetof(X509_CERT_AUX, trust), "trust", (ASN1_OBJECT_it) }, { (((1 << 3) | (2 << 6)) | ((2 << 1) | (1))), (0), __builtin_offsetof(X509_CERT_AUX, reject), "reject", (ASN1_OBJECT_it) }, { ((1)), (0), __builtin_offsetof(X509_CERT_AUX, alias), "alias", (ASN1_UTF8STRING_it) }, { ((1)), (0), __builtin_offsetof(X509_CERT_AUX, keyid), "keyid", (ASN1_OCTET_STRING_it) }, { (((1 << 3) | (2 << 6)) | ((2 << 1) | (1))), (1), __builtin_offsetof(X509_CERT_AUX, other), "other", (X509_ALGOR_it) } };

c_fn const ASN1_ITEM * X509_CERT_AUX_it(void) {
  static const ASN1_ITEM local_it = { 1, 16, X509_CERT_AUX_seq_tt, (sizeof((X509_CERT_AUX_seq_tt))) / (sizeof(ASN1_TEMPLATE)), ((void *)0), (sizeof(X509_CERT_AUX)), "X509_CERT_AUX" };
  return &local_it;
}

c_fn X509_CERT_AUX * d2i_X509_CERT_AUX(X509_CERT_AUX * * a, const unsigned char * * in, long len) {
  return (X509_CERT_AUX *)ASN1_item_d2i((ASN1_VALUE * *)a, in, len, (X509_CERT_AUX_it()));
}

c_fn int i2d_X509_CERT_AUX(const X509_CERT_AUX * a, unsigned char * * out) {
  return ASN1_item_i2d((const ASN1_VALUE *)a, out, (X509_CERT_AUX_it()));
}

c_fn X509_CERT_AUX * X509_CERT_AUX_new(void) {
  return (X509_CERT_AUX *)ASN1_item_new((X509_CERT_AUX_it()));
}

c_fn void X509_CERT_AUX_free(X509_CERT_AUX * a) {
  ASN1_item_free((ASN1_VALUE *)a, (X509_CERT_AUX_it()));
}

c_fn int X509_trusted(const X509 * x) {
  return x->aux ? 1 : 0;
}

c_fn static X509_CERT_AUX * aux_get(X509 * x) {
  if (x == ((void *)0))
    return ((void *)0);
  if (x->aux == ((void *)0) && (x->aux = X509_CERT_AUX_new()) == ((void *)0))
    return ((void *)0);
  return x->aux;
}

c_fn int X509_alias_set1(X509 * x, const unsigned char * name, int len) {
  X509_CERT_AUX * aux;
  size_t len_s;
  if (!name) {
    if (!x || !x->aux || !x->aux->alias)
      return 1;
    ASN1_UTF8STRING_free(x->aux->alias);
    x->aux->alias = ((void *)0);
    return 1;
  }
  if ((aux = aux_get(x)) == ((void *)0))
    return 0;
  if (len < -1)
    return 0;
  if (len == -1)
    len_s = strlen((const char *)name);
  else
    len_s = len;
  if (aux->alias == ((void *)0) && (aux->alias = ASN1_UTF8STRING_new()) == ((void *)0))
    return 0;
  return ossl_asn1_string_set1_data(aux->alias, name, len_s);
}

c_fn int X509_keyid_set1(X509 * x, const unsigned char * id, int len) {
  X509_CERT_AUX * aux;
  size_t len_s;
  if (!id) {
    if (!x || !x->aux || !x->aux->keyid)
      return 1;
    ASN1_OCTET_STRING_free(x->aux->keyid);
    x->aux->keyid = ((void *)0);
    return 1;
  }
  if ((aux = aux_get(x)) == ((void *)0))
    return 0;
  if (len < -1)
    return 0;
  if (len == -1)
    len_s = strlen((const char *)id);
  else
    len_s = len;
  if (aux->keyid == ((void *)0) && (aux->keyid = ASN1_OCTET_STRING_new()) == ((void *)0))
    return 0;
  return ossl_asn1_string_set1_data(aux->keyid, id, len_s);
}

c_fn const unsigned char * X509_alias_get0(const X509 * x, int * len) {
  if (!x->aux || !x->aux->alias)
    return ((void *)0);
  if (len)
    *len = x->aux->alias->length;
  return x->aux->alias->data;
}

c_fn const unsigned char * X509_keyid_get0(const X509 * x, int * len) {
  if (!x->aux || !x->aux->keyid)
    return ((void *)0);
  if (len)
    *len = x->aux->keyid->length;
  return x->aux->keyid->data;
}

c_fn int X509_add1_trust_object(X509 * x, const ASN1_OBJECT * obj) {
  X509_CERT_AUX * aux;
  ASN1_OBJECT * objtmp = ((void *)0);
  if (obj) {
    objtmp = OBJ_dup(obj);
    if (!objtmp)
      return 0;
  }
  if ((aux = aux_get(x)) == ((void *)0))
    goto err;
  if (aux->trust == ((void *)0) && (aux->trust = ((struct stack_st_ASN1_OBJECT *)OPENSSL_sk_set_thunks(OPENSSL_sk_set_copy_thunks(OPENSSL_sk_set_cmp_thunks(OPENSSL_sk_new_null(), sk_ASN1_OBJECT_cmpfunc_thunk), sk_ASN1_OBJECT_copyfunc_thunk), sk_ASN1_OBJECT_freefunc_thunk))) == ((void *)0))
    goto err;
  if (!objtmp || OPENSSL_sk_push(ossl_check_ASN1_OBJECT_sk_type(aux->trust), ossl_check_ASN1_OBJECT_type(objtmp)))
    return 1;
  err:
  ASN1_OBJECT_free(objtmp);
  return 0;
}

c_fn int X509_add1_reject_object(X509 * x, const ASN1_OBJECT * obj) {
  X509_CERT_AUX * aux;
  ASN1_OBJECT * objtmp;
  int res = 0;
  if ((objtmp = OBJ_dup(obj)) == ((void *)0))
    return 0;
  if ((aux = aux_get(x)) == ((void *)0))
    goto err;
  if (aux->reject == ((void *)0) && (aux->reject = ((struct stack_st_ASN1_OBJECT *)OPENSSL_sk_set_thunks(OPENSSL_sk_set_copy_thunks(OPENSSL_sk_set_cmp_thunks(OPENSSL_sk_new_null(), sk_ASN1_OBJECT_cmpfunc_thunk), sk_ASN1_OBJECT_copyfunc_thunk), sk_ASN1_OBJECT_freefunc_thunk))) == ((void *)0))
    goto err;
  if (OPENSSL_sk_push(ossl_check_ASN1_OBJECT_sk_type(aux->reject), ossl_check_ASN1_OBJECT_type(objtmp)) > 0)
    res = 1;
  err:
  if (!res)
    ASN1_OBJECT_free(objtmp);
  return res;
}

c_fn void X509_trust_clear(X509 * x) {
  if (x->aux) {
    OPENSSL_sk_pop_free(ossl_check_ASN1_OBJECT_sk_type(x->aux->trust), ossl_check_ASN1_OBJECT_freefunc_type(ASN1_OBJECT_free));
    x->aux->trust = ((void *)0);
  }
}

c_fn void X509_reject_clear(X509 * x) {
  if (x->aux) {
    OPENSSL_sk_pop_free(ossl_check_ASN1_OBJECT_sk_type(x->aux->reject), ossl_check_ASN1_OBJECT_freefunc_type(ASN1_OBJECT_free));
    x->aux->reject = ((void *)0);
  }
}

c_fn const struct stack_st_ASN1_OBJECT * X509_get0_trust_objects(const X509 * x) {
  if (x->aux != ((void *)0))
    return x->aux->trust;
  return ((void *)0);
}

c_fn const struct stack_st_ASN1_OBJECT * X509_get0_reject_objects(const X509 * x) {
  if (x->aux != ((void *)0))
    return x->aux->reject;
  return ((void *)0);
}

c_tu_end sourceTU

end OpenSSL.CryptoX509.XX509a
