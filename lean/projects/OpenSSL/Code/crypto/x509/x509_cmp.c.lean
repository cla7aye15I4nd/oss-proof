import C99.DSL

set_option maxRecDepth 2000000
set_option maxHeartbeats 0

namespace OpenSSL.CryptoX509.X509Cmp

open C99

c_tu_begin sourceTU "crypto/x509/x509_cmp.c"


c_typedef unsigned long size_t;

c_typedef unsigned int __uint32_t;

c_typedef unsigned long __uint64_t;

c_pp "extern int memcmp(const void *, const void *, size_t) __attribute__((nothrow, pure, nonnull(1, 2)));"
c_proto extern int memcmp(const void * __s1, const void * __s2, size_t __n);

c_pp "extern unsigned long strlen(const char *) __attribute__((nothrow, pure, nonnull(1)));"
c_proto extern unsigned long strlen(const char * __s);

c_typedef __uint32_t uint32_t;

c_typedef __uint64_t uint64_t;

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

c_proto void OPENSSL_sk_free(OPENSSL_STACK * arg0);

c_proto int OPENSSL_sk_insert(OPENSSL_STACK * sk, const void * data, int where);

c_proto OPENSSL_STACK * OPENSSL_sk_dup(const OPENSSL_STACK * st);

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

c_fwd struct evp_md_st;

c_typedef struct evp_md_st EVP_MD;

c_fwd struct evp_md_ctx_st;

c_typedef struct evp_md_ctx_st EVP_MD_CTX;

c_fwd struct evp_pkey_st;

c_typedef struct evp_pkey_st EVP_PKEY;

c_fwd struct x509_st;

c_typedef struct x509_st X509;

c_fwd struct X509_algor_st;

c_typedef struct X509_algor_st X509_ALGOR;

c_fwd struct X509_crl_st;

c_typedef struct X509_crl_st X509_CRL;

c_fwd struct x509_crl_method_st;

c_typedef struct x509_crl_method_st X509_CRL_METHOD;

c_fwd struct X509_name_st;

c_typedef struct X509_name_st X509_NAME;

c_fwd struct X509_pubkey_st;

c_typedef struct X509_pubkey_st X509_PUBKEY;

c_fwd struct engine_st;

c_typedef struct engine_st ENGINE;

c_fwd struct X509_POLICY_CACHE_st;

c_typedef struct X509_POLICY_CACHE_st X509_POLICY_CACHE;

c_fwd struct AUTHORITY_KEYID_st;

c_typedef struct AUTHORITY_KEYID_st AUTHORITY_KEYID;

c_fwd struct ISSUING_DIST_POINT_st;

c_typedef struct ISSUING_DIST_POINT_st ISSUING_DIST_POINT;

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

c_proto int ASN1_STRING_cmp(const ASN1_STRING * a, const ASN1_STRING * b);

c_proto int ASN1_INTEGER_cmp(const ASN1_INTEGER * x, const ASN1_INTEGER * y);

c_proto void ERR_new(void);

c_proto void ERR_set_debug(const char * file, int line, const char * func);

c_proto void ERR_set_error(int lib, int reason, const char * fmt, ...);

c_proto int OBJ_obj2nid(const ASN1_OBJECT * o);

c_proto int OBJ_txt2nid(const char * s);

c_proto EVP_MD_CTX * EVP_MD_CTX_new(void);

c_proto void EVP_MD_CTX_free(EVP_MD_CTX * ctx);

c_proto int EVP_DigestInit_ex(EVP_MD_CTX * ctx, const EVP_MD * type, ENGINE * impl);

c_proto int EVP_DigestUpdate(EVP_MD_CTX * ctx, const void * d, size_t cnt);

c_proto int EVP_DigestFinal_ex(EVP_MD_CTX * ctx, unsigned char * md, unsigned int * s);

c_proto int EVP_Digest(const void * data, size_t count, unsigned char * md, unsigned int * size, const EVP_MD * type, ENGINE * impl);

c_proto EVP_MD * EVP_MD_fetch(OSSL_LIB_CTX * ctx, const char * algorithm, const char * properties);

c_proto void EVP_MD_free(EVP_MD * md);

c_proto int EVP_PKEY_is_a(const EVP_PKEY * pkey, const char * name);

c_proto int EVP_PKEY_eq(const EVP_PKEY * a, const EVP_PKEY * b);

c_proto int EVP_PKEY_get_group_name(const EVP_PKEY * pkey, char * name, size_t name_sz, size_t * gname_len);

c_fwd struct stack_st_X509;

c_typedef void (*sk_X509_freefunc)(X509 *);

c_typedef X509 * (*sk_X509_copyfunc)(const X509 *);

c_fn static inline void sk_X509_freefunc_thunk(OPENSSL_sk_freefunc freefunc_arg, void * ptr) {
  sk_X509_freefunc freefunc = (sk_X509_freefunc)freefunc_arg;
  freefunc((X509 *)ptr);
}

c_fn static inline void * sk_X509_copyfunc_thunk(OPENSSL_sk_copyfunc copyfunc_arg, const void * ptr) {
  sk_X509_copyfunc copyfunc = (sk_X509_copyfunc)copyfunc_arg;
  return (void *)copyfunc((const X509 *)ptr);
}

c_fn static inline int sk_X509_cmpfunc_thunk(int (*cmp)(const void *, const void *), const void * a, const void * b) {
  int (*realcmp)(const X509 *const *, const X509 *const *) = (int (*)(const X509 *const *, const X509 *const *))(cmp);
  const X509 *const * at = (const X509 *const *)a;
  const X509 *const * bt = (const X509 *const *)b;
  return realcmp(at, bt);
}

c_pp "__attribute__((unused))"
c_fn static inline X509 * ossl_check_X509_type(X509 * ptr) {
  return ptr;
}

c_pp "__attribute__((unused))"
c_fn static inline const OPENSSL_STACK * ossl_check_const_X509_sk_type(const struct stack_st_X509 * sk) {
  return (const OPENSSL_STACK *)sk;
}

c_pp "__attribute__((unused))"
c_fn static inline OPENSSL_STACK * ossl_check_X509_sk_type(struct stack_st_X509 * sk) {
  return (OPENSSL_STACK *)sk;
}

c_fwd struct stack_st_X509_REVOKED;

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

c_fwd struct X509_crl_info_st;

c_typedef struct X509_crl_info_st X509_CRL_INFO;

c_proto int X509_self_signed(const X509 * cert, int verify_signature);

c_proto int X509_ALGOR_cmp(const X509_ALGOR * a, const X509_ALGOR * b);

c_proto EVP_PKEY * X509_PUBKEY_get0(const X509_PUBKEY * key);

c_proto EVP_PKEY * X509_PUBKEY_get(const X509_PUBKEY * key);

c_proto extern int i2d_X509_NAME(const X509_NAME * a, unsigned char * * out);

c_proto extern void X509_free(X509 * a);

c_proto int X509_get_signature_nid(const X509 * x);

c_proto char * X509_NAME_oneline(const X509_NAME * a, char * buf, int size);

c_proto long X509_get_version(const X509 * x);

c_proto const X509_NAME * X509_get_subject_name(const X509 * a);

c_proto int X509_up_ref(X509 * x);

c_proto EVP_PKEY * X509_get0_pubkey(const X509 * x);

c_proto int X509_issuer_and_serial_cmp(const X509 * a, const X509 * b);

c_proto int X509_add_cert(struct stack_st_X509 * sk, const X509 * cert, int flags);

c_proto int X509_cmp(const X509 * a, const X509 * b);

c_proto int X509_NAME_cmp(const X509_NAME * a, const X509_NAME * b);

c_proto unsigned long X509_NAME_hash_ex(const X509_NAME * x, OSSL_LIB_CTX * libctx, const char * propq, int * ok);

c_proto unsigned long X509_NAME_hash_old(const X509_NAME * x);

c_fwd struct stack_st_GENERAL_NAME;

c_typedef struct stack_st_GENERAL_NAME GENERAL_NAMES;

c_fwd struct stack_st_GENERAL_NAMES;

c_struct DIST_POINT_NAME_st {
  int type;
  union {
    GENERAL_NAMES * fullname;
    struct stack_st_X509_NAME_ENTRY * relativename;
  } name;
  X509_NAME * dpname;
};

c_typedef struct DIST_POINT_NAME_st DIST_POINT_NAME;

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

c_struct ISSUING_DIST_POINT_st {
  DIST_POINT_NAME * distpoint;
  int onlyuser;
  int onlyCA;
  ASN1_BIT_STRING * onlysomereasons;
  int indirectCRL;
  int onlyattr;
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

c_struct X509_crl_info_st {
  ASN1_INTEGER * version;
  X509_ALGOR sig_alg;
  X509_NAME * issuer;
  ASN1_TIME * lastUpdate;
  ASN1_TIME * nextUpdate;
  struct stack_st_X509_REVOKED * revoked;
  struct stack_st_X509_EXTENSION * extensions;
  ASN1_ENCODING enc;
};

c_struct X509_crl_st {
  X509_CRL_INFO crl;
  X509_ALGOR sig_alg;
  ASN1_BIT_STRING signature;
  CRYPTO_REF_COUNT references;
  int flags;
  AUTHORITY_KEYID * akid;
  ISSUING_DIST_POINT * idp;
  int idp_flags;
  int idp_reasons;
  ASN1_INTEGER * crl_number;
  ASN1_INTEGER * base_crl_number;
  struct stack_st_GENERAL_NAMES * issuers;
  unsigned char fingerprint[8];
  const X509_CRL_METHOD * meth;
  void * meth_data;
  CRYPTO_RWLOCK * lock;
  OSSL_LIB_CTX * libctx;
  char * propq;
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

c_proto void ossl_x509_get0_libctx(const X509 * x, OSSL_LIB_CTX * * libctx, const char * * propq);

c_proto int ossl_x509_add_cert_new(struct stack_st_X509 * * sk, const X509 * cert, int flags);

c_proto int ossl_x509_add_certs_new(struct stack_st_X509 * * p_sk, const struct stack_st_X509 * certs, int flags);

c_proto int ossl_x509_check_private_key(const EVP_PKEY * k, const EVP_PKEY * pkey);

c_fn int X509_issuer_and_serial_cmp(const X509 * a, const X509 * b) {
  int i;
  const X509_CINF * ai;
  const X509_CINF * bi;
  if (b == ((void *)0))
    return a != ((void *)0);
  if (a == ((void *)0))
    return -1;
  ai = &a->cert_info;
  bi = &b->cert_info;
  i = ASN1_INTEGER_cmp(&ai->serialNumber, &bi->serialNumber);
  if (i != 0)
    return i < 0 ? -1 : 1;
  return X509_NAME_cmp(ai->issuer, bi->issuer);
}

c_fn unsigned long X509_issuer_and_serial_hash(const X509 * a) {
  unsigned long ret = 0;
  EVP_MD_CTX * ctx = EVP_MD_CTX_new();
  unsigned char md[16];
  char * f = ((void *)0);
  EVP_MD * digest = ((void *)0);
  OSSL_LIB_CTX * libctx;
  const char * propq;
  if (ctx == ((void *)0))
    goto err;
  f = X509_NAME_oneline(a->cert_info.issuer, ((void *)0), 0);
  if (f == ((void *)0))
    goto err;
  ossl_x509_get0_libctx(a, &libctx, &propq);
  digest = EVP_MD_fetch(libctx, "MD5", propq);
  if (digest == ((void *)0))
    goto err;
  if (!EVP_DigestInit_ex(ctx, digest, ((void *)0)))
    goto err;
  if (!EVP_DigestUpdate(ctx, (unsigned char *)f, strlen(f)))
    goto err;
  if (!EVP_DigestUpdate(ctx, (unsigned char *)a->cert_info.serialNumber.data, (unsigned long)a->cert_info.serialNumber.length))
    goto err;
  if (!EVP_DigestFinal_ex(ctx, &(md[0]), ((void *)0)))
    goto err;
  ret = (((unsigned long)md[0]) | ((unsigned long)md[1] << 8L) | ((unsigned long)md[2] << 16L) | ((unsigned long)md[3] << 24L)) & 4294967295L;
  err:
  CRYPTO_free(f, "crypto/x509/x509_cmp.c", 68);
  EVP_MD_free(digest);
  EVP_MD_CTX_free(ctx);
  return ret;
}

c_fn int X509_issuer_name_cmp(const X509 * a, const X509 * b) {
  return X509_NAME_cmp(a->cert_info.issuer, b->cert_info.issuer);
}

c_fn int X509_subject_name_cmp(const X509 * a, const X509 * b) {
  return X509_NAME_cmp(a->cert_info.subject, b->cert_info.subject);
}

c_fn int X509_CRL_cmp(const X509_CRL * a, const X509_CRL * b) {
  return X509_NAME_cmp(a->crl.issuer, b->crl.issuer);
}

c_fn int X509_CRL_match(const X509_CRL * a, const X509_CRL * b) {
  int rv = 0;
  if (a == b)
    return 0;
  if (a->crl.enc.modified || b->crl.enc.modified)
    return a->crl.enc.modified ? 1 : -1;
  if ((a->flags & 1048576) == 0 && (b->flags & 1048576) == 0)
    rv = memcmp(a->fingerprint, b->fingerprint, (sizeof((a->fingerprint))));
  if (rv != 0)
    return rv < 0 ? -1 : 1;
  if (a->crl.enc.len < b->crl.enc.len)
    return -1;
  if (a->crl.enc.len > b->crl.enc.len)
    return 1;
  rv = memcmp(a->crl.enc.enc, b->crl.enc.enc, a->crl.enc.len);
  if (rv != 0)
    return rv < 0 ? -1 : 1;
  rv = X509_ALGOR_cmp(&a->sig_alg, &b->sig_alg);
  if (rv != 0)
    return rv < 0 ? -1 : 1;
  rv = ASN1_STRING_cmp(&a->signature, &b->signature);
  return rv < 0 ? -1 : rv > 0;
}

c_fn const X509_NAME * X509_get_issuer_name(const X509 * a) {
  return a->cert_info.issuer;
}

c_fn unsigned long X509_issuer_name_hash(const X509 * x) {
  return X509_NAME_hash_ex(x->cert_info.issuer, ((void *)0), ((void *)0), ((void *)0));
}

c_fn unsigned long X509_issuer_name_hash_old(const X509 * x) {
  return X509_NAME_hash_old(x->cert_info.issuer);
}

c_fn const X509_NAME * X509_get_subject_name(const X509 * a) {
  return a->cert_info.subject;
}

c_fn ASN1_INTEGER * X509_get_serialNumber(X509 * a) {
  return &a->cert_info.serialNumber;
}

c_fn const ASN1_INTEGER * X509_get0_serialNumber(const X509 * a) {
  return &a->cert_info.serialNumber;
}

c_fn unsigned long X509_subject_name_hash(const X509 * x) {
  return X509_NAME_hash_ex(x->cert_info.subject, ((void *)0), ((void *)0), ((void *)0));
}

c_fn unsigned long X509_subject_name_hash_old(const X509 * x) {
  return X509_NAME_hash_old(x->cert_info.subject);
}

c_fn int X509_cmp(const X509 * a, const X509 * b) {
  int rv = 0;
  if (a == b)
    return 0;
  if (a->cert_info.enc.modified || b->cert_info.enc.modified)
    return a->cert_info.enc.modified ? 1 : -1;
  (void)X509_check_purpose((X509 *)a, -1, 0);
  (void)X509_check_purpose((X509 *)b, -1, 0);
  if ((a->ex_flags & 1048576) == 0 && (b->ex_flags & 1048576) == 0)
    rv = memcmp(a->fingerprint, b->fingerprint, (sizeof((a->fingerprint))));
  if (rv != 0)
    return rv < 0 ? -1 : 1;
  if (a->cert_info.enc.len < b->cert_info.enc.len)
    return -1;
  if (a->cert_info.enc.len > b->cert_info.enc.len)
    return 1;
  rv = memcmp(a->cert_info.enc.enc, b->cert_info.enc.enc, a->cert_info.enc.len);
  if (rv != 0)
    return rv < 0 ? -1 : 1;
  rv = X509_ALGOR_cmp(&a->sig_alg, &b->sig_alg);
  if (rv != 0)
    return rv < 0 ? -1 : 1;
  rv = ASN1_STRING_cmp(&a->signature, &b->signature);
  return rv < 0 ? -1 : rv > 0;
}

c_fn int ossl_x509_add_cert_new(struct stack_st_X509 * * p_sk, const X509 * cert, int flags) {
  if (*p_sk == ((void *)0) && (*p_sk = ((struct stack_st_X509 *)OPENSSL_sk_set_thunks(OPENSSL_sk_set_copy_thunks(OPENSSL_sk_set_cmp_thunks(OPENSSL_sk_new_null(), sk_X509_cmpfunc_thunk), sk_X509_copyfunc_thunk), sk_X509_freefunc_thunk))) == ((void *)0)) {
    (ERR_new(), ERR_set_debug("crypto/x509/x509_cmp.c", 219, __func__), ERR_set_error)((11), ((15 | (2 << 18L))), ((void *)0));
    return 0;
  }
  return X509_add_cert(*p_sk, cert, flags);
}

c_fn int X509_add_cert(struct stack_st_X509 * sk, const X509 * cert, int flags) {
  if (sk == ((void *)0)) {
    (ERR_new(), ERR_set_debug("crypto/x509/x509_cmp.c", 228, __func__), ERR_set_error)((11), ((258 | ((1 << 18L) | (2 << 18L)))), ((void *)0));
    return 0;
  }
  if (cert == ((void *)0))
    return 0;
  if ((flags & 4) != 0) {
    int i;
    for (i = 0; i < OPENSSL_sk_num(ossl_check_const_X509_sk_type(sk)); i++) {
      if (X509_cmp(((X509 *)OPENSSL_sk_value(ossl_check_const_X509_sk_type(sk), (i))), cert) == 0)
        return 1;
    }
  }
  if ((flags & 8) != 0) {
    int ret = X509_self_signed(cert, 0);
    if (ret != 0)
      return ret > 0 ? 1 : 0;
  }
  if ((flags & 1) != 0 && !X509_up_ref((X509 *)cert))
    return 0;
  if (!OPENSSL_sk_insert(ossl_check_X509_sk_type(sk), ossl_check_X509_type((X509 *)cert), ((flags & 2) != 0 ? 0 : -1))) {
    if ((flags & 1) != 0)
      X509_free((X509 *)cert);
    (ERR_new(), ERR_set_debug("crypto/x509/x509_cmp.c", 261, __func__), ERR_set_error)((11), ((15 | (2 << 18L))), ((void *)0));
    return 0;
  }
  return 1;
}

c_fn int X509_add_certs(struct stack_st_X509 * sk, const struct stack_st_X509 * certs, int flags) {
  if (sk == ((void *)0)) {
    (ERR_new(), ERR_set_debug("crypto/x509/x509_cmp.c", 271, __func__), ERR_set_error)((11), ((258 | ((1 << 18L) | (2 << 18L)))), ((void *)0));
    return 0;
  }
  return ossl_x509_add_certs_new(&sk, certs, flags);
}

c_fn int ossl_x509_add_certs_new(struct stack_st_X509 * * p_sk, const struct stack_st_X509 * certs, int flags) {
  int n = OPENSSL_sk_num(ossl_check_const_X509_sk_type(certs));
  int i;
  for (i = 0; i < n; i++) {
    int j = (flags & 2) == 0 ? i : n - 1 - i;
    if (!ossl_x509_add_cert_new(p_sk, ((X509 *)OPENSSL_sk_value(ossl_check_const_X509_sk_type(certs), (j))), flags))
      return 0;
  }
  return 1;
}

c_fn int X509_NAME_cmp(const X509_NAME * a, const X509_NAME * b) {
  int ret;
  if (b == ((void *)0))
    return a != ((void *)0);
  if (a == ((void *)0))
    return -1;
  if (a->canon_enc == ((void *)0) || a->modified) {
    ret = i2d_X509_NAME((X509_NAME *)a, ((void *)0));
    if (ret < 0)
      return -2;
  }
  if (b->canon_enc == ((void *)0) || b->modified) {
    ret = i2d_X509_NAME((X509_NAME *)b, ((void *)0));
    if (ret < 0)
      return -2;
  }
  ret = a->canon_enclen - b->canon_enclen;
  if (ret == 0 && a->canon_enclen == 0)
    return 0;
  if (ret == 0) {
    if (a->canon_enc == ((void *)0) || b->canon_enc == ((void *)0))
      return -2;
    ret = memcmp(a->canon_enc, b->canon_enc, a->canon_enclen);
  }
  return ret < 0 ? -1 : ret > 0;
}

c_fn unsigned long X509_NAME_hash_ex(const X509_NAME * x, OSSL_LIB_CTX * libctx, const char * propq, int * ok) {
  unsigned long ret = 0;
  unsigned char md[20];
  EVP_MD * sha1 = EVP_MD_fetch(libctx, "SHA1", propq);
  int i2d_ret;
  i2d_ret = i2d_X509_NAME(x, ((void *)0));
  if (ok != ((void *)0))
    *ok = 0;
  if (i2d_ret >= 0 && sha1 != ((void *)0) && EVP_Digest(x->canon_enc, x->canon_enclen, md, ((void *)0), sha1, ((void *)0))) {
    ret = (((unsigned long)md[0]) | ((unsigned long)md[1] << 8L) | ((unsigned long)md[2] << 16L) | ((unsigned long)md[3] << 24L)) & 4294967295L;
    if (ok != ((void *)0))
      *ok = 1;
  }
  EVP_MD_free(sha1);
  return ret;
}

c_fn unsigned long X509_NAME_hash_old(const X509_NAME * x) {
  EVP_MD * md5 = EVP_MD_fetch(((void *)0), "MD5", "-fips");
  EVP_MD_CTX * md_ctx = EVP_MD_CTX_new();
  unsigned long ret = 0;
  unsigned char md[16];
  if (md5 == ((void *)0) || md_ctx == ((void *)0))
    goto end;
  if (i2d_X509_NAME(x, ((void *)0)) < 0)
    goto end;
  if (EVP_DigestInit_ex(md_ctx, md5, ((void *)0)) && EVP_DigestUpdate(md_ctx, x->bytes->data, x->bytes->length) && EVP_DigestFinal_ex(md_ctx, md, ((void *)0)))
    ret = (((unsigned long)md[0]) | ((unsigned long)md[1] << 8L) | ((unsigned long)md[2] << 16L) | ((unsigned long)md[3] << 24L)) & 4294967295L;
  end:
  EVP_MD_CTX_free(md_ctx);
  EVP_MD_free(md5);
  return ret;
}

c_fn X509 * X509_find_by_issuer_and_serial(const struct stack_st_X509 * sk, const X509_NAME * name, const ASN1_INTEGER * serial) {
  int i;
  X509 x;
  X509 * x509 = ((void *)0);
  if (!sk)
    return ((void *)0);
  x.cert_info.serialNumber = *serial;
  x.cert_info.issuer = (X509_NAME *)name;
  for (i = 0; i < OPENSSL_sk_num(ossl_check_const_X509_sk_type(sk)); i++) {
    x509 = ((X509 *)OPENSSL_sk_value(ossl_check_const_X509_sk_type(sk), (i)));
    if (X509_issuer_and_serial_cmp(x509, &x) == 0)
      return x509;
  }
  return ((void *)0);
}

c_fn X509 * X509_find_by_subject(const struct stack_st_X509 * sk, const X509_NAME * name) {
  X509 * x509;
  int i;
  for (i = 0; i < OPENSSL_sk_num(ossl_check_const_X509_sk_type(sk)); i++) {
    x509 = ((X509 *)OPENSSL_sk_value(ossl_check_const_X509_sk_type(sk), (i)));
    if (X509_NAME_cmp(X509_get_subject_name(x509), name) == 0)
      return x509;
  }
  return ((void *)0);
}

c_fn EVP_PKEY * X509_get0_pubkey(const X509 * x) {
  if (x == ((void *)0))
    return ((void *)0);
  return X509_PUBKEY_get0(x->cert_info.key);
}

c_fn EVP_PKEY * X509_get_pubkey(const X509 * x) {
  if (x == ((void *)0))
    return ((void *)0);
  return X509_PUBKEY_get(x->cert_info.key);
}

c_fn int X509_check_private_key(const X509 * cert, const EVP_PKEY * pkey) {
  const EVP_PKEY * xk = X509_get0_pubkey(cert);
  if (xk == ((void *)0)) {
    (ERR_new(), ERR_set_debug("crypto/x509/x509_cmp.c", 435, __func__), ERR_set_error)((11), (108), ((void *)0));
    return 0;
  }
  return ossl_x509_check_private_key(xk, pkey);
}

c_fn int ossl_x509_check_private_key(const EVP_PKEY * x, const EVP_PKEY * pkey) {
  if (x == ((void *)0)) {
    (ERR_new(), ERR_set_debug("crypto/x509/x509_cmp.c", 444, __func__), ERR_set_error)((11), ((258 | ((1 << 18L) | (2 << 18L)))), ((void *)0));
    return 0;
  }
  switch (EVP_PKEY_eq(x, pkey)) {
  case 1:
    return 1;
  case 0:
    (ERR_new(), ERR_set_debug("crypto/x509/x509_cmp.c", 451, __func__), ERR_set_error)((11), (116), ((void *)0));
  return 0;
  case -1:
    (ERR_new(), ERR_set_debug("crypto/x509/x509_cmp.c", 454, __func__), ERR_set_error)((11), (115), ((void *)0));
  return 0;
  case -2:
    (ERR_new(), ERR_set_debug("crypto/x509/x509_cmp.c", 457, __func__), ERR_set_error)((11), (117), ((void *)0));
  default:
    return 0;
  }
}

c_fn static int check_suite_b(EVP_PKEY * pkey, int sign_nid, unsigned long * pflags) {
  char curve_name[80];
  size_t curve_name_len;
  int curve_nid;
  if (pkey == ((void *)0) || !EVP_PKEY_is_a(pkey, "EC"))
    return 57;
  if (!EVP_PKEY_get_group_name(pkey, curve_name, (sizeof((curve_name))), &curve_name_len))
    return 58;
  curve_nid = OBJ_txt2nid(curve_name);
  if (curve_nid == 715) {
    if (sign_nid != -1 && sign_nid != 795)
      return 59;
    if (!(*pflags & 131072))
      return 60;
    *pflags &= ~65536;
  } else
    if (curve_nid == 415) {
      if (sign_nid != -1 && sign_nid != 794)
        return 59;
      if (!(*pflags & 65536))
        return 60;
    } else {
      return 58;
    }
  return 0;
}

c_fn int X509_chain_check_suiteb(int * perror_depth, const X509 * x, struct stack_st_X509 * chain, unsigned long flags) {
  int rv;
  int i;
  int sign_nid;
  EVP_PKEY * pk;
  unsigned long tflags = flags;
  if (!(flags & 196608))
    return 0;
  if (x == ((void *)0)) {
    x = ((X509 *)OPENSSL_sk_value(ossl_check_const_X509_sk_type(chain), (0)));
    i = 1;
  } else {
    i = 0;
  }
  pk = X509_get0_pubkey(x);
  if (chain == ((void *)0))
    return check_suite_b(pk, -1, &tflags);
  if (X509_get_version(x) != 2) {
    rv = 56;
    i = 0;
    goto end;
  }
  rv = check_suite_b(pk, -1, &tflags);
  if (rv != 0) {
    i = 0;
    goto end;
  }
  for (; i < OPENSSL_sk_num(ossl_check_const_X509_sk_type(chain)); i++) {
    sign_nid = X509_get_signature_nid(x);
    x = ((X509 *)OPENSSL_sk_value(ossl_check_const_X509_sk_type(chain), (i)));
    if (X509_get_version(x) != 2) {
      rv = 56;
      goto end;
    }
    pk = X509_get0_pubkey(x);
    rv = check_suite_b(pk, sign_nid, &tflags);
    if (rv != 0)
      goto end;
  }
  rv = check_suite_b(pk, X509_get_signature_nid(x), &tflags);
  end:
  if (rv != 0) {
    if ((rv == 59 || rv == 60) && i)
      i.-;
    if (rv == 60 && flags != tflags)
      rv = 61;
    if (perror_depth)
      *perror_depth = i;
  }
  return rv;
}

c_fn int X509_CRL_check_suiteb(X509_CRL * crl, EVP_PKEY * pk, unsigned long flags) {
  int sign_nid;
  if (!(flags & 196608))
    return 0;
  sign_nid = OBJ_obj2nid(crl->crl.sig_alg.algorithm);
  return check_suite_b(pk, sign_nid, &flags);
}

c_fn struct stack_st_X509 * X509_chain_up_ref(struct stack_st_X509 * chain) {
  struct stack_st_X509 * ret = ((struct stack_st_X509 *)OPENSSL_sk_set_thunks(OPENSSL_sk_set_copy_thunks(OPENSSL_sk_set_cmp_thunks(OPENSSL_sk_dup(ossl_check_const_X509_sk_type(chain)), sk_X509_cmpfunc_thunk), sk_X509_copyfunc_thunk), sk_X509_freefunc_thunk));
  int i;
  if (ret == ((void *)0))
    return ((void *)0);
  for (i = 0; i < OPENSSL_sk_num(ossl_check_const_X509_sk_type(ret)); i++) {
    X509 * x = ((X509 *)OPENSSL_sk_value(ossl_check_const_X509_sk_type(ret), (i)));
    if (!X509_up_ref(x))
      goto err;
  }
  return ret;
  err:
  while (i.- > 0)
    X509_free(((X509 *)OPENSSL_sk_value(ossl_check_const_X509_sk_type(ret), (i))));
  OPENSSL_sk_free(ossl_check_X509_sk_type(ret));
  return ((void *)0);
}

c_tu_end sourceTU

end OpenSSL.CryptoX509.X509Cmp
