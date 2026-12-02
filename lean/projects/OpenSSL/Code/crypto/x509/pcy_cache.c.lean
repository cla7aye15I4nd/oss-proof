import C99.DSL

set_option maxRecDepth 2000000
set_option maxHeartbeats 0

namespace OpenSSL.CryptoX509.PcyCache

open C99

c_tu_begin sourceTU "crypto/x509/pcy_cache.c"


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

c_proto int CRYPTO_THREAD_write_lock(CRYPTO_RWLOCK * lock);

c_proto int CRYPTO_THREAD_unlock(CRYPTO_RWLOCK * lock);

c_fwd struct stack_st_void;

c_struct crypto_ex_data_st {
  OSSL_LIB_CTX * ctx;
  struct stack_st_void * sk;
};

c_fwd struct stack_st_void;

c_pp "void * CRYPTO_malloc(size_t, const char *, int) __attribute__((malloc));"
c_proto void * CRYPTO_malloc(size_t num, const char * file, int line);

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

c_proto extern void ASN1_INTEGER_free(ASN1_INTEGER * a);

c_proto long ASN1_INTEGER_get(const ASN1_INTEGER * a);

c_proto void ERR_new(void);

c_proto void ERR_set_debug(const char * file, int line, const char * func);

c_proto void ERR_set_error(int lib, int reason, const char * fmt, ...);

c_proto int OBJ_obj2nid(const ASN1_OBJECT * o);

c_proto int OBJ_cmp(const ASN1_OBJECT * a, const ASN1_OBJECT * b);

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

c_fwd struct stack_st_POLICYQUALINFO;

c_proto void * X509_get_ext_d2i(const X509 * x, int nid, int * crit, int * idx);

c_fwd struct stack_st_GENERAL_NAME;

c_typedef struct stack_st_GENERAL_NAME GENERAL_NAMES;

c_fwd struct stack_st_DIST_POINT;

c_struct AUTHORITY_KEYID_st {
  ASN1_OCTET_STRING * keyid;
  GENERAL_NAMES * issuer;
  ASN1_INTEGER * serial;
};

c_struct POLICYINFO_st {
  ASN1_OBJECT * policyid;
  struct stack_st_POLICYQUALINFO * qualifiers;
};

c_typedef struct POLICYINFO_st POLICYINFO;

c_fwd struct stack_st_POLICYINFO;

c_typedef void (*sk_POLICYINFO_freefunc)(POLICYINFO *);

c_pp "__attribute__((unused))"
c_fn static inline const OPENSSL_STACK * ossl_check_const_POLICYINFO_sk_type(const struct stack_st_POLICYINFO * sk) {
  return (const OPENSSL_STACK *)sk;
}

c_pp "__attribute__((unused))"
c_fn static inline OPENSSL_STACK * ossl_check_POLICYINFO_sk_type(struct stack_st_POLICYINFO * sk) {
  return (OPENSSL_STACK *)sk;
}

c_pp "__attribute__((unused))"
c_fn static inline OPENSSL_sk_freefunc ossl_check_POLICYINFO_freefunc_type(sk_POLICYINFO_freefunc fr) {
  return (OPENSSL_sk_freefunc)fr;
}

c_typedef struct stack_st_POLICYINFO CERTIFICATEPOLICIES;

c_fwd struct stack_st_POLICY_MAPPING;

c_typedef struct stack_st_POLICY_MAPPING POLICY_MAPPINGS;

c_fwd struct stack_st_GENERAL_SUBTREE;

c_struct NAME_CONSTRAINTS_st {
  struct stack_st_GENERAL_SUBTREE * permittedSubtrees;
  struct stack_st_GENERAL_SUBTREE * excludedSubtrees;
};

c_struct POLICY_CONSTRAINTS_st {
  ASN1_INTEGER * requireExplicitPolicy;
  ASN1_INTEGER * inhibitPolicyMapping;
};

c_typedef struct POLICY_CONSTRAINTS_st POLICY_CONSTRAINTS;

c_proto extern void POLICYINFO_free(POLICYINFO * a);

c_proto extern void POLICY_CONSTRAINTS_free(POLICY_CONSTRAINTS * a);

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

c_fwd struct X509_POLICY_DATA_st;

c_typedef struct X509_POLICY_DATA_st X509_POLICY_DATA;

c_fwd struct stack_st_X509_POLICY_DATA;

c_typedef int (*sk_X509_POLICY_DATA_compfunc)(const X509_POLICY_DATA *const *, const X509_POLICY_DATA *const *);

c_typedef void (*sk_X509_POLICY_DATA_freefunc)(X509_POLICY_DATA *);

c_typedef X509_POLICY_DATA * (*sk_X509_POLICY_DATA_copyfunc)(const X509_POLICY_DATA *);

c_fn static inline void sk_X509_POLICY_DATA_freefunc_thunk(OPENSSL_sk_freefunc freefunc_arg, void * ptr) {
  sk_X509_POLICY_DATA_freefunc freefunc = (sk_X509_POLICY_DATA_freefunc)freefunc_arg;
  freefunc((X509_POLICY_DATA *)ptr);
}

c_fn static inline void * sk_X509_POLICY_DATA_copyfunc_thunk(OPENSSL_sk_copyfunc copyfunc_arg, const void * ptr) {
  sk_X509_POLICY_DATA_copyfunc copyfunc = (sk_X509_POLICY_DATA_copyfunc)copyfunc_arg;
  return (void *)copyfunc((const X509_POLICY_DATA *)ptr);
}

c_fn static inline int sk_X509_POLICY_DATA_cmpfunc_thunk(int (*cmp)(const void *, const void *), const void * a, const void * b) {
  int (*realcmp)(const X509_POLICY_DATA *const *, const X509_POLICY_DATA *const *) = (int (*)(const X509_POLICY_DATA *const *, const X509_POLICY_DATA *const *))(cmp);
  const X509_POLICY_DATA *const * at = (const X509_POLICY_DATA *const *)a;
  const X509_POLICY_DATA *const * bt = (const X509_POLICY_DATA *const *)b;
  return realcmp(at, bt);
}

c_pp "__attribute__((unused))"
c_fn static inline X509_POLICY_DATA * sk_X509_POLICY_DATA_value(const struct stack_st_X509_POLICY_DATA * sk, int idx) {
  return (X509_POLICY_DATA *)OPENSSL_sk_value((const OPENSSL_STACK *)sk, idx);
}

c_pp "__attribute__((unused))"
c_fn static inline struct stack_st_X509_POLICY_DATA * sk_X509_POLICY_DATA_new(sk_X509_POLICY_DATA_compfunc compare) {
  OPENSSL_STACK * ret = OPENSSL_sk_new((OPENSSL_sk_compfunc)compare);
  OPENSSL_sk_freefunc_thunk f_thunk;
  f_thunk = (OPENSSL_sk_freefunc_thunk)sk_X509_POLICY_DATA_freefunc_thunk;
  OPENSSL_sk_set_cmp_thunks(ret, sk_X509_POLICY_DATA_cmpfunc_thunk);
  OPENSSL_sk_set_copy_thunks(ret, sk_X509_POLICY_DATA_copyfunc_thunk);
  return (struct stack_st_X509_POLICY_DATA *)OPENSSL_sk_set_thunks(ret, f_thunk);
}

c_pp "__attribute__((unused))"
c_fn static inline int sk_X509_POLICY_DATA_push(struct stack_st_X509_POLICY_DATA * sk, X509_POLICY_DATA * ptr) {
  return OPENSSL_sk_push((OPENSSL_STACK *)sk, (const void *)ptr);
}

c_pp "__attribute__((unused))"
c_fn static inline void sk_X509_POLICY_DATA_pop_free(struct stack_st_X509_POLICY_DATA * sk, sk_X509_POLICY_DATA_freefunc freefunc) {
  OPENSSL_sk_freefunc_thunk f_thunk;
  f_thunk = (OPENSSL_sk_freefunc_thunk)sk_X509_POLICY_DATA_freefunc_thunk;
  sk = (struct stack_st_X509_POLICY_DATA *)OPENSSL_sk_set_thunks((OPENSSL_STACK *)sk, f_thunk);
  OPENSSL_sk_pop_free((OPENSSL_STACK *)sk, (OPENSSL_sk_freefunc)freefunc);
}

c_pp "__attribute__((unused))"
c_fn static inline int sk_X509_POLICY_DATA_find(const struct stack_st_X509_POLICY_DATA * sk, X509_POLICY_DATA * ptr) {
  return OPENSSL_sk_find((const OPENSSL_STACK *)sk, (const void *)ptr);
}

c_pp "__attribute__((unused))"
c_fn static inline void sk_X509_POLICY_DATA_sort(struct stack_st_X509_POLICY_DATA * sk) {
  OPENSSL_sk_sort((OPENSSL_STACK *)sk);
}

c_struct X509_POLICY_DATA_st {
  unsigned int flags;
  ASN1_OBJECT * valid_policy;
  struct stack_st_POLICYQUALINFO * qualifier_set;
  struct stack_st_ASN1_OBJECT * expected_policy_set;
};

c_struct X509_POLICY_CACHE_st {
  X509_POLICY_DATA * anyPolicy;
  struct stack_st_X509_POLICY_DATA * data;
  long any_skip;
  long explicit_skip;
  long map_skip;
};

c_proto X509_POLICY_DATA * ossl_policy_data_new(POLICYINFO * policy, const ASN1_OBJECT * id, int crit);

c_proto void ossl_policy_data_free(X509_POLICY_DATA * data);

c_proto int ossl_policy_cache_set_mapping(X509 * x, POLICY_MAPPINGS * maps);

c_proto static int policy_data_cmp(const X509_POLICY_DATA *const * a, const X509_POLICY_DATA *const * b);

c_proto static int policy_cache_set_int(long * out, ASN1_INTEGER * value);

c_fn static int policy_cache_create(X509 * x, CERTIFICATEPOLICIES * policies, int crit) {
  int i;
  int num;
  int ret = 0;
  X509_POLICY_CACHE * cache = x->policy_cache;
  X509_POLICY_DATA * data = ((void *)0);
  POLICYINFO * policy;
  if ((num = OPENSSL_sk_num(ossl_check_const_POLICYINFO_sk_type(policies))) <= 0)
    goto bad_policy;
  cache->data = sk_X509_POLICY_DATA_new(policy_data_cmp);
  if (cache->data == ((void *)0)) {
    (ERR_new(), ERR_set_debug("crypto/x509/pcy_cache.c", 38, __func__), ERR_set_error)((34), ((15 | (2 << 18L))), ((void *)0));
    goto just_cleanup;
  }
  for (i = 0; i < num; i++) {
    policy = ((POLICYINFO *)OPENSSL_sk_value(ossl_check_const_POLICYINFO_sk_type(policies), (i)));
    data = ossl_policy_data_new(policy, ((void *)0), crit);
    if (data == ((void *)0)) {
      (ERR_new(), ERR_set_debug("crypto/x509/pcy_cache.c", 45, __func__), ERR_set_error)((34), ((11 | (2 << 18L))), ((void *)0));
      goto just_cleanup;
    }
    if (OBJ_obj2nid(data->valid_policy) == 746) {
      if (cache->anyPolicy) {
        ret = -1;
        goto bad_policy;
      }
      cache->anyPolicy = data;
    } else
      if (sk_X509_POLICY_DATA_find(cache->data, data) >= 0) {
        ret = -1;
        goto bad_policy;
      } else
        if (!sk_X509_POLICY_DATA_push(cache->data, data)) {
          (ERR_new(), ERR_set_debug("crypto/x509/pcy_cache.c", 61, __func__), ERR_set_error)((34), ((15 | (2 << 18L))), ((void *)0));
          goto bad_policy;
        }
    data = ((void *)0);
  }
  sk_X509_POLICY_DATA_sort(cache->data);
  ret = 1;
  bad_policy:
  if (ret == -1)
    x->ex_flags |= 2048;
  ossl_policy_data_free(data);
  just_cleanup:
  OPENSSL_sk_pop_free(ossl_check_POLICYINFO_sk_type(policies), ossl_check_POLICYINFO_freefunc_type(POLICYINFO_free));
  if (ret <= 0) {
    sk_X509_POLICY_DATA_pop_free(cache->data, ossl_policy_data_free);
    cache->data = ((void *)0);
  }
  return ret;
}

c_fn static int policy_cache_new(X509 * x) {
  X509_POLICY_CACHE * cache;
  ASN1_INTEGER * ext_any = ((void *)0);
  POLICY_CONSTRAINTS * ext_pcons = ((void *)0);
  CERTIFICATEPOLICIES * ext_cpols = ((void *)0);
  POLICY_MAPPINGS * ext_pmaps = ((void *)0);
  int i;
  if (x->policy_cache != ((void *)0))
    return 1;
  cache = CRYPTO_malloc((sizeof((*cache))), "crypto/x509/pcy_cache.c", 94);
  if (cache == ((void *)0))
    return 0;
  cache->anyPolicy = ((void *)0);
  cache->data = ((void *)0);
  cache->any_skip = -1;
  cache->explicit_skip = -1;
  cache->map_skip = -1;
  x->policy_cache = cache;
  ext_pcons = X509_get_ext_d2i(x, 401, &i, ((void *)0));
  if (!ext_pcons) {
    if (i != -1)
      goto bad_cache;
  } else {
    if (!ext_pcons->requireExplicitPolicy && !ext_pcons->inhibitPolicyMapping)
      goto bad_cache;
    if (!policy_cache_set_int(&cache->explicit_skip, ext_pcons->requireExplicitPolicy))
      goto bad_cache;
    if (!policy_cache_set_int(&cache->map_skip, ext_pcons->inhibitPolicyMapping))
      goto bad_cache;
  }
  ext_cpols = X509_get_ext_d2i(x, 89, &i, ((void *)0));
  if (!ext_cpols) {
    if (i != -1)
      goto bad_cache;
    POLICY_CONSTRAINTS_free(ext_pcons);
    return 1;
  }
  i = policy_cache_create(x, ext_cpols, i);
  if (i <= 0) {
    POLICY_CONSTRAINTS_free(ext_pcons);
    return i;
  }
  ext_pmaps = X509_get_ext_d2i(x, 747, &i, ((void *)0));
  if (!ext_pmaps) {
    if (i != -1)
      goto bad_cache;
  } else {
    i = ossl_policy_cache_set_mapping(x, ext_pmaps);
    if (i <= 0)
      goto bad_cache;
  }
  ext_any = X509_get_ext_d2i(x, 748, &i, ((void *)0));
  if (!ext_any) {
    if (i != -1)
      goto bad_cache;
  } else
    if (!policy_cache_set_int(&cache->any_skip, ext_any))
      goto bad_cache;
  goto just_cleanup;
  bad_cache:
  x->ex_flags |= 2048;
  just_cleanup:
  POLICY_CONSTRAINTS_free(ext_pcons);
  ASN1_INTEGER_free(ext_any);
  return 1;
}

c_fn void ossl_policy_cache_free(X509_POLICY_CACHE * cache) {
  if (!cache)
    return;
  ossl_policy_data_free(cache->anyPolicy);
  sk_X509_POLICY_DATA_pop_free(cache->data, ossl_policy_data_free);
  CRYPTO_free(cache, "crypto/x509/pcy_cache.c", 186);
}

c_fn const X509_POLICY_CACHE * ossl_policy_cache_set(X509 * x) {
  if (x->policy_cache == ((void *)0)) {
    if (!CRYPTO_THREAD_write_lock(x->lock))
      return ((void *)0);
    policy_cache_new(x);
    CRYPTO_THREAD_unlock(x->lock);
  }
  return x->policy_cache;
}

c_fn X509_POLICY_DATA * ossl_policy_cache_find_data(const X509_POLICY_CACHE * cache, const ASN1_OBJECT * id) {
  int idx;
  X509_POLICY_DATA tmp;
  tmp.valid_policy = (ASN1_OBJECT *)id;
  idx = sk_X509_POLICY_DATA_find(cache->data, &tmp);
  return sk_X509_POLICY_DATA_value(cache->data, idx);
}

c_fn static int policy_data_cmp(const X509_POLICY_DATA *const * a, const X509_POLICY_DATA *const * b) {
  return OBJ_cmp((*a)->valid_policy, (*b)->valid_policy);
}

c_fn static int policy_cache_set_int(long * out, ASN1_INTEGER * value) {
  if (value == ((void *)0))
    return 1;
  if (value->type == (2 | 256))
    return 0;
  *out = ASN1_INTEGER_get(value);
  return 1;
}

c_tu_end sourceTU

end OpenSSL.CryptoX509.PcyCache
