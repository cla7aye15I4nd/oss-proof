import C99.DSL

set_option maxRecDepth 2000000
set_option maxHeartbeats 0

namespace OpenSSL.CryptoX509.X509Trust

open C99

c_tu_begin sourceTU "crypto/x509/x509_trust.c"


c_typedef unsigned long size_t;

c_typedef unsigned int __uint32_t;

c_typedef unsigned long __uint64_t;

c_typedef __uint32_t uint32_t;

c_typedef __uint64_t uint64_t;

c_fwd struct stack_st;

c_typedef struct stack_st OPENSSL_STACK;

c_typedef int (*OPENSSL_sk_compfunc)(const void *, const void *);

c_typedef void (*OPENSSL_sk_freefunc)(void *);

c_typedef void (*OPENSSL_sk_freefunc_thunk)(OPENSSL_sk_freefunc, void *);

c_typedef void * (*OPENSSL_sk_copyfunc)(const void *);

c_typedef void * (*OPENSSL_sk_copyfunc_thunk)(OPENSSL_sk_copyfunc, const void *);

c_proto int OPENSSL_sk_num(const OPENSSL_STACK * arg0);

c_proto void * OPENSSL_sk_value(const OPENSSL_STACK * arg0, int arg1);

c_proto OPENSSL_STACK * OPENSSL_sk_new(OPENSSL_sk_compfunc cmp);

c_proto OPENSSL_STACK * OPENSSL_sk_set_thunks(OPENSSL_STACK * st, OPENSSL_sk_freefunc_thunk f_thunk);

c_typedef int (*c2lean_fp_1)(const void *, const void *);

c_proto OPENSSL_STACK * OPENSSL_sk_set_cmp_thunks(OPENSSL_STACK * st, int (*c_thunk)(c2lean_fp_1, const void *, const void *));

c_proto OPENSSL_STACK * OPENSSL_sk_set_copy_thunks(OPENSSL_STACK * st, OPENSSL_sk_copyfunc_thunk cp_thunk);

c_proto void OPENSSL_sk_pop_free(OPENSSL_STACK * st, OPENSSL_sk_freefunc func);

c_proto int OPENSSL_sk_find(const OPENSSL_STACK * st, const void * data);

c_proto int OPENSSL_sk_push(OPENSSL_STACK * st, const void * data);

c_proto void OPENSSL_sk_sort(OPENSSL_STACK * st);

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

c_pp "void * CRYPTO_malloc(size_t, const char *, int) __attribute__((malloc));"
c_proto void * CRYPTO_malloc(size_t num, const char * file, int line);

c_proto char * CRYPTO_strdup(const char * str, const char * file, int line);

c_proto void CRYPTO_free(void * ptr, const char * file, int line);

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

c_pp "__attribute__((unused))"
c_fn static inline const OPENSSL_STACK * ossl_check_const_ASN1_OBJECT_sk_type(const struct stack_st_ASN1_OBJECT * sk) {
  return (const OPENSSL_STACK *)sk;
}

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

c_fwd struct stack_st_X509_NAME_ENTRY;

c_fwd struct stack_st_X509_EXTENSION;

c_fwd struct x509_cert_aux_st;

c_typedef struct x509_cert_aux_st X509_CERT_AUX;

c_fwd struct x509_cinf_st;

c_typedef struct x509_cinf_st X509_CINF;

c_struct x509_trust_st {
  int trust;
  int flags;
  int (*check_trust)(struct x509_trust_st *, const X509 *, int);
  char * name;
  int arg1;
  void * arg2;
};

c_typedef struct x509_trust_st X509_TRUST;

c_fwd struct stack_st_X509_TRUST;

c_typedef int (*sk_X509_TRUST_compfunc)(const X509_TRUST *const *, const X509_TRUST *const *);

c_typedef void (*sk_X509_TRUST_freefunc)(X509_TRUST *);

c_typedef X509_TRUST * (*sk_X509_TRUST_copyfunc)(const X509_TRUST *);

c_fn static inline void sk_X509_TRUST_freefunc_thunk(OPENSSL_sk_freefunc freefunc_arg, void * ptr) {
  sk_X509_TRUST_freefunc freefunc = (sk_X509_TRUST_freefunc)freefunc_arg;
  freefunc((X509_TRUST *)ptr);
}

c_fn static inline void * sk_X509_TRUST_copyfunc_thunk(OPENSSL_sk_copyfunc copyfunc_arg, const void * ptr) {
  sk_X509_TRUST_copyfunc copyfunc = (sk_X509_TRUST_copyfunc)copyfunc_arg;
  return (void *)copyfunc((const X509_TRUST *)ptr);
}

c_fn static inline int sk_X509_TRUST_cmpfunc_thunk(int (*cmp)(const void *, const void *), const void * a, const void * b) {
  int (*realcmp)(const X509_TRUST *const *, const X509_TRUST *const *) = (int (*)(const X509_TRUST *const *, const X509_TRUST *const *))(cmp);
  const X509_TRUST *const * at = (const X509_TRUST *const *)a;
  const X509_TRUST *const * bt = (const X509_TRUST *const *)b;
  return realcmp(at, bt);
}

c_pp "__attribute__((unused))"
c_fn static inline X509_TRUST * ossl_check_X509_TRUST_type(X509_TRUST * ptr) {
  return ptr;
}

c_pp "__attribute__((unused))"
c_fn static inline const OPENSSL_STACK * ossl_check_const_X509_TRUST_sk_type(const struct stack_st_X509_TRUST * sk) {
  return (const OPENSSL_STACK *)sk;
}

c_pp "__attribute__((unused))"
c_fn static inline OPENSSL_STACK * ossl_check_X509_TRUST_sk_type(struct stack_st_X509_TRUST * sk) {
  return (OPENSSL_STACK *)sk;
}

c_pp "__attribute__((unused))"
c_fn static inline OPENSSL_sk_compfunc ossl_check_X509_TRUST_compfunc_type(sk_X509_TRUST_compfunc cmp) {
  return (OPENSSL_sk_compfunc)cmp;
}

c_pp "__attribute__((unused))"
c_fn static inline OPENSSL_sk_freefunc ossl_check_X509_TRUST_freefunc_type(sk_X509_TRUST_freefunc fr) {
  return (OPENSSL_sk_freefunc)fr;
}

c_proto X509_TRUST * X509_TRUST_get0(int idx);

c_proto int X509_TRUST_get_by_id(int id);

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

c_proto int X509_check_purpose(const X509 * x, int id, int ca);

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

c_typedef struct {
  _Atomic(int) val;
} CRYPTO_REF_COUNT;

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

c_proto static int tr_cmp(const X509_TRUST *const * a, const X509_TRUST *const * b);

c_proto static void trtable_free(X509_TRUST * p);

c_proto static int trust_1oidany(X509_TRUST * trust, const X509 * x, int flags);

c_proto static int trust_1oid(X509_TRUST * trust, const X509 * x, int flags);

c_proto static int trust_compat(X509_TRUST * trust, const X509 * x, int flags);

c_proto static int obj_trust(int id, const X509 * x, int flags);

c_global static int (*default_trust)(int, const X509 *, int) = obj_trust;

c_global static X509_TRUST trstandard[8] = { { 1, 0, trust_compat, "compatible", 0, ((void *)0) }, { 2, 0, trust_1oidany, "SSL Client", 130, ((void *)0) }, { 3, 0, trust_1oidany, "SSL Server", 129, ((void *)0) }, { 4, 0, trust_1oidany, "S/MIME email", 132, ((void *)0) }, { 5, 0, trust_1oidany, "Object Signer", 131, ((void *)0) }, { 6, 0, trust_1oid, "OCSP responder", 180, ((void *)0) }, { 7, 0, trust_1oid, "OCSP request", 178, ((void *)0) }, { 8, 0, trust_1oidany, "TSA server", 133, ((void *)0) } };

c_global static struct stack_st_X509_TRUST * trtable = ((void *)0);

c_fn static int tr_cmp(const X509_TRUST *const * a, const X509_TRUST *const * b) {
  return (*a)->trust - (*b)->trust;
}

c_typedef int (*c2lean_fnret_1)(int, const X509 *, int);

c_fn c2lean_fnret_1 X509_TRUST_set_default(int (*trust)(int, const X509 *, int)) {
  int (*oldtrust)(int, const X509 *, int);
  oldtrust = default_trust;
  default_trust = trust;
  return oldtrust;
}

c_fn int X509_check_trust(const X509 * x, int id, int flags) {
  X509_TRUST * pt;
  int idx;
  if (id == 0)
    return obj_trust(910, x, flags | (1U << 3));
  idx = X509_TRUST_get_by_id(id);
  if (idx < 0)
    return default_trust(id, x, flags);
  pt = X509_TRUST_get0(idx);
  return pt->check_trust(pt, x, flags);
}

c_fn int X509_TRUST_get_count(void) {
  if (!trtable)
    return ((sizeof((trstandard))) / (sizeof(((trstandard)[0]))));
  return OPENSSL_sk_num(ossl_check_const_X509_TRUST_sk_type(trtable)) + ((sizeof((trstandard))) / (sizeof(((trstandard)[0]))));
}

c_fn X509_TRUST * X509_TRUST_get0(int idx) {
  if (idx < 0)
    return ((void *)0);
  if (idx < (int)((sizeof((trstandard))) / (sizeof(((trstandard)[0])))))
    return trstandard + idx;
  return ((X509_TRUST *)OPENSSL_sk_value(ossl_check_const_X509_TRUST_sk_type(trtable), (idx - ((sizeof((trstandard))) / (sizeof(((trstandard)[0])))))));
}

c_fn int X509_TRUST_get_by_id(int id) {
  X509_TRUST tmp;
  int idx;
  if ((id >= 1) && (id <= 8))
    return id - 1;
  if (trtable == ((void *)0))
    return -1;
  tmp.trust = id;
  OPENSSL_sk_sort(ossl_check_X509_TRUST_sk_type(trtable));
  idx = OPENSSL_sk_find(ossl_check_X509_TRUST_sk_type(trtable), ossl_check_X509_TRUST_type(&tmp));
  if (idx < 0)
    return -1;
  return idx + ((sizeof((trstandard))) / (sizeof(((trstandard)[0]))));
}

c_fn int X509_TRUST_set(int * t, int trust) {
  if (X509_TRUST_get_by_id(trust) < 0) {
    (ERR_new(), ERR_set_debug("crypto/x509/x509_trust.c", 120, __func__), ERR_set_error)((11), (123), ((void *)0));
    return 0;
  }
  *t = trust;
  return 1;
}

c_fn int X509_TRUST_add(int id, int flags, int (*ck)(X509_TRUST *, const X509 *, int), const char * name, int arg1, void * arg2) {
  int idx;
  X509_TRUST * trtmp;
  char * new_name;
  flags &= ~(1U << 0);
  flags |= (1U << 1);
  idx = X509_TRUST_get_by_id(id);
  if (idx < 0) {
    if ((trtmp = CRYPTO_malloc((sizeof((*trtmp))), "crypto/x509/x509_trust.c", 143)) == ((void *)0))
      return 0;
    trtmp->flags = (1U << 0);
    trtmp->name = ((void *)0);
  } else
    trtmp = X509_TRUST_get0(idx);
  if ((new_name = CRYPTO_strdup(name, "crypto/x509/x509_trust.c", 151)) == ((void *)0))
    goto err;
  if (trtmp->flags & (1U << 1))
    CRYPTO_free(trtmp->name, "crypto/x509/x509_trust.c", 155);
  trtmp->name = new_name;
  trtmp->flags &= (1U << 0);
  trtmp->flags |= flags;
  trtmp->trust = id;
  trtmp->check_trust = ck;
  trtmp->arg1 = arg1;
  trtmp->arg2 = arg2;
  if (idx < 0) {
    if (trtable == ((void *)0) && (trtable = ((struct stack_st_X509_TRUST *)OPENSSL_sk_set_thunks(OPENSSL_sk_set_copy_thunks(OPENSSL_sk_set_cmp_thunks(OPENSSL_sk_new(ossl_check_X509_TRUST_compfunc_type(tr_cmp)), sk_X509_TRUST_cmpfunc_thunk), sk_X509_TRUST_copyfunc_thunk), sk_X509_TRUST_freefunc_thunk))) == ((void *)0)) {
      (ERR_new(), ERR_set_debug("crypto/x509/x509_trust.c", 171, __func__), ERR_set_error)((11), ((15 | (2 << 18L))), ((void *)0));
      goto err;
    }
    if (!OPENSSL_sk_push(ossl_check_X509_TRUST_sk_type(trtable), ossl_check_X509_TRUST_type(trtmp))) {
      (ERR_new(), ERR_set_debug("crypto/x509/x509_trust.c", 175, __func__), ERR_set_error)((11), ((15 | (2 << 18L))), ((void *)0));
      goto err;
    }
  }
  return 1;
  err:
  if (idx < 0) {
    CRYPTO_free(trtmp->name, "crypto/x509/x509_trust.c", 182);
    CRYPTO_free(trtmp, "crypto/x509/x509_trust.c", 183);
  }
  return 0;
}

c_fn static void trtable_free(X509_TRUST * p) {
  if (p == ((void *)0))
    return;
  if (p->flags & (1U << 0)) {
    if (p->flags & (1U << 1))
      CRYPTO_free(p->name, "crypto/x509/x509_trust.c", 194);
    CRYPTO_free(p, "crypto/x509/x509_trust.c", 195);
  }
}

c_fn void X509_TRUST_cleanup(void) {
  OPENSSL_sk_pop_free(ossl_check_X509_TRUST_sk_type(trtable), ossl_check_X509_TRUST_freefunc_type(trtable_free));
  trtable = ((void *)0);
}

c_fn int X509_TRUST_get_flags(const X509_TRUST * xp) {
  return xp->flags;
}

c_fn char * X509_TRUST_get0_name(const X509_TRUST * xp) {
  return xp->name;
}

c_fn int X509_TRUST_get_trust(const X509_TRUST * xp) {
  return xp->trust;
}

c_fn static int trust_1oidany(X509_TRUST * trust, const X509 * x, int flags) {
  flags |= (1U << 3) | (1U << 4);
  return obj_trust(trust->arg1, x, flags);
}

c_fn static int trust_1oid(X509_TRUST * trust, const X509 * x, int flags) {
  flags &= ~((1U << 3) | (1U << 4));
  return obj_trust(trust->arg1, x, flags);
}

c_fn static int trust_compat(X509_TRUST * trust, const X509 * x, int flags) {
  if (X509_check_purpose(x, -1, 0) != 1)
    return 3;
  if ((flags & (1U << 2)) == 0 && (x->ex_flags & 8192))
    return 1;
  else
    return 3;
}

c_fn static int obj_trust(int id, const X509 * x, int flags) {
  X509_CERT_AUX * ax = x->aux;
  int i;
  if (ax != ((void *)0) && ax->reject != ((void *)0)) {
    for (i = 0; i < OPENSSL_sk_num(ossl_check_const_ASN1_OBJECT_sk_type(ax->reject)); i++) {
      ASN1_OBJECT * obj = ((ASN1_OBJECT *)OPENSSL_sk_value(ossl_check_const_ASN1_OBJECT_sk_type(ax->reject), (i)));
      int nid = OBJ_obj2nid(obj);
      if (nid == id || (nid == 910 && (flags & (1U << 4))))
        return 2;
    }
  }
  if (ax != ((void *)0) && ax->trust != ((void *)0)) {
    for (i = 0; i < OPENSSL_sk_num(ossl_check_const_ASN1_OBJECT_sk_type(ax->trust)); i++) {
      ASN1_OBJECT * obj = ((ASN1_OBJECT *)OPENSSL_sk_value(ossl_check_const_ASN1_OBJECT_sk_type(ax->trust), (i)));
      int nid = OBJ_obj2nid(obj);
      if (nid == id || (nid == 910 && (flags & (1U << 4))))
        return 1;
    }
    return 2;
  }
  if ((flags & (1U << 3)) == 0)
    return 3;
  return trust_compat(((void *)0), x, flags);
}

c_tu_end sourceTU

end OpenSSL.CryptoX509.X509Trust
