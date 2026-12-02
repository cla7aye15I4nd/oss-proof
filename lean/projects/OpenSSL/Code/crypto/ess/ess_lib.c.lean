import C99.DSL

set_option maxRecDepth 2000000
set_option maxHeartbeats 0

namespace OpenSSL.CryptoEss.EssLib

open C99

c_tu_begin sourceTU "crypto/ess/ess_lib.c"


c_typedef unsigned long size_t;

c_pp "extern void * memset(void *, int, size_t) __attribute__((nothrow, nonnull(1)));"
c_proto extern void * memset(void * __s, int __c, size_t __n);

c_pp "extern int memcmp(const void *, const void *, size_t) __attribute__((nothrow, pure, nonnull(1, 2)));"
c_proto extern int memcmp(const void * __s1, const void * __s2, size_t __n);

c_pp "extern char * strcpy(char *restrict, const char *restrict) __attribute__((nothrow, nonnull(1, 2)));"
c_proto extern char * strcpy(char * __dest, const char * __src);

c_typedef unsigned int __uint32_t;

c_typedef unsigned long __uint64_t;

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

c_fwd struct buf_mem_st;

c_typedef struct buf_mem_st BUF_MEM;

c_fwd struct evp_md_st;

c_typedef struct evp_md_st EVP_MD;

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

c_proto extern ASN1_INTEGER * ASN1_INTEGER_dup(const ASN1_INTEGER * a);

c_proto int ASN1_INTEGER_cmp(const ASN1_INTEGER * x, const ASN1_INTEGER * y);

c_proto int ASN1_OCTET_STRING_set(ASN1_OCTET_STRING * str, const unsigned char * data, int len);

c_proto int OBJ_obj2txt(char * buf, int buf_len, const ASN1_OBJECT * a, int no_name);

c_proto int EVP_MD_is_a(const EVP_MD * md, const char * name);

c_proto EVP_MD * EVP_MD_fetch(OSSL_LIB_CTX * ctx, const char * algorithm, const char * properties);

c_proto void EVP_MD_free(EVP_MD * md);

c_proto const EVP_MD * EVP_sha1(void);

c_fwd struct stack_st_X509;

c_pp "__attribute__((unused))"
c_fn static inline const OPENSSL_STACK * ossl_check_const_X509_sk_type(const struct stack_st_X509 * sk) {
  return (const OPENSSL_STACK *)sk;
}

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

c_proto int X509_digest(const X509 * data, const EVP_MD * type, unsigned char * md, unsigned int * len);

c_proto int X509_ALGOR_set_md(X509_ALGOR * alg, const EVP_MD * md);

c_proto extern X509_NAME * X509_NAME_dup(const X509_NAME * a);

c_proto extern X509_ALGOR * X509_ALGOR_new(void);

c_proto extern void X509_ALGOR_free(X509_ALGOR * a);

c_proto const ASN1_INTEGER * X509_get0_serialNumber(const X509 * x);

c_proto const X509_NAME * X509_get_issuer_name(const X509 * a);

c_proto int X509_NAME_cmp(const X509_NAME * a, const X509_NAME * b);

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
c_fn static inline GENERAL_NAME * ossl_check_GENERAL_NAME_type(GENERAL_NAME * ptr) {
  return ptr;
}

c_pp "__attribute__((unused))"
c_fn static inline const OPENSSL_STACK * ossl_check_const_GENERAL_NAME_sk_type(const struct stack_st_GENERAL_NAME * sk) {
  return (const OPENSSL_STACK *)sk;
}

c_pp "__attribute__((unused))"
c_fn static inline OPENSSL_STACK * ossl_check_GENERAL_NAME_sk_type(struct stack_st_GENERAL_NAME * sk) {
  return (OPENSSL_STACK *)sk;
}

c_typedef struct stack_st_GENERAL_NAME GENERAL_NAMES;

c_fwd struct stack_st_DIST_POINT;

c_struct AUTHORITY_KEYID_st {
  ASN1_OCTET_STRING * keyid;
  GENERAL_NAMES * issuer;
  ASN1_INTEGER * serial;
};

c_fwd struct stack_st_POLICYINFO;

c_fwd struct stack_st_GENERAL_SUBTREE;

c_struct NAME_CONSTRAINTS_st {
  struct stack_st_GENERAL_SUBTREE * permittedSubtrees;
  struct stack_st_GENERAL_SUBTREE * excludedSubtrees;
};

c_proto extern GENERAL_NAME * GENERAL_NAME_new(void);

c_proto extern void GENERAL_NAME_free(GENERAL_NAME * a);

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

c_proto void ERR_new(void);

c_proto void ERR_set_debug(const char * file, int line, const char * func);

c_proto void ERR_set_error(int lib, int reason, const char * fmt, ...);

c_fwd struct ESS_issuer_serial;

c_typedef struct ESS_issuer_serial ESS_ISSUER_SERIAL;

c_fwd struct ESS_cert_id;

c_typedef struct ESS_cert_id ESS_CERT_ID;

c_fwd struct ESS_signing_cert;

c_typedef struct ESS_signing_cert ESS_SIGNING_CERT;

c_fwd struct stack_st_ESS_CERT_ID;

c_typedef void (*sk_ESS_CERT_ID_freefunc)(ESS_CERT_ID *);

c_typedef ESS_CERT_ID * (*sk_ESS_CERT_ID_copyfunc)(const ESS_CERT_ID *);

c_fn static inline void sk_ESS_CERT_ID_freefunc_thunk(OPENSSL_sk_freefunc freefunc_arg, void * ptr) {
  sk_ESS_CERT_ID_freefunc freefunc = (sk_ESS_CERT_ID_freefunc)freefunc_arg;
  freefunc((ESS_CERT_ID *)ptr);
}

c_fn static inline void * sk_ESS_CERT_ID_copyfunc_thunk(OPENSSL_sk_copyfunc copyfunc_arg, const void * ptr) {
  sk_ESS_CERT_ID_copyfunc copyfunc = (sk_ESS_CERT_ID_copyfunc)copyfunc_arg;
  return (void *)copyfunc((const ESS_CERT_ID *)ptr);
}

c_fn static inline int sk_ESS_CERT_ID_cmpfunc_thunk(int (*cmp)(const void *, const void *), const void * a, const void * b) {
  int (*realcmp)(const ESS_CERT_ID *const *, const ESS_CERT_ID *const *) = (int (*)(const ESS_CERT_ID *const *, const ESS_CERT_ID *const *))(cmp);
  const ESS_CERT_ID *const * at = (const ESS_CERT_ID *const *)a;
  const ESS_CERT_ID *const * bt = (const ESS_CERT_ID *const *)b;
  return realcmp(at, bt);
}

c_pp "__attribute__((unused))"
c_fn static inline ESS_CERT_ID * ossl_check_ESS_CERT_ID_type(ESS_CERT_ID * ptr) {
  return ptr;
}

c_pp "__attribute__((unused))"
c_fn static inline const OPENSSL_STACK * ossl_check_const_ESS_CERT_ID_sk_type(const struct stack_st_ESS_CERT_ID * sk) {
  return (const OPENSSL_STACK *)sk;
}

c_pp "__attribute__((unused))"
c_fn static inline OPENSSL_STACK * ossl_check_ESS_CERT_ID_sk_type(struct stack_st_ESS_CERT_ID * sk) {
  return (OPENSSL_STACK *)sk;
}

c_fwd struct ESS_signing_cert_v2_st;

c_typedef struct ESS_signing_cert_v2_st ESS_SIGNING_CERT_V2;

c_fwd struct ESS_cert_id_v2_st;

c_typedef struct ESS_cert_id_v2_st ESS_CERT_ID_V2;

c_fwd struct stack_st_ESS_CERT_ID_V2;

c_pp "__attribute__((unused))"
c_fn static inline ESS_CERT_ID_V2 * ossl_check_ESS_CERT_ID_V2_type(ESS_CERT_ID_V2 * ptr) {
  return ptr;
}

c_pp "__attribute__((unused))"
c_fn static inline const OPENSSL_STACK * ossl_check_const_ESS_CERT_ID_V2_sk_type(const struct stack_st_ESS_CERT_ID_V2 * sk) {
  return (const OPENSSL_STACK *)sk;
}

c_pp "__attribute__((unused))"
c_fn static inline OPENSSL_STACK * ossl_check_ESS_CERT_ID_V2_sk_type(struct stack_st_ESS_CERT_ID_V2 * sk) {
  return (OPENSSL_STACK *)sk;
}

c_proto extern ESS_ISSUER_SERIAL * ESS_ISSUER_SERIAL_new(void);

c_proto extern ESS_CERT_ID * ESS_CERT_ID_new(void);

c_proto extern void ESS_CERT_ID_free(ESS_CERT_ID * a);

c_proto extern ESS_SIGNING_CERT * ESS_SIGNING_CERT_new(void);

c_proto extern void ESS_SIGNING_CERT_free(ESS_SIGNING_CERT * a);

c_proto extern ESS_CERT_ID_V2 * ESS_CERT_ID_V2_new(void);

c_proto extern void ESS_CERT_ID_V2_free(ESS_CERT_ID_V2 * a);

c_proto extern ESS_SIGNING_CERT_V2 * ESS_SIGNING_CERT_V2_new(void);

c_proto extern void ESS_SIGNING_CERT_V2_free(ESS_SIGNING_CERT_V2 * a);

c_proto int OSSL_ESS_check_signing_certs_ex(const ESS_SIGNING_CERT * ss, const ESS_SIGNING_CERT_V2 * ssv2, const struct stack_st_X509 * chain, OSSL_LIB_CTX * libctx, const char * propq, int require_signing_cert);

c_struct ESS_issuer_serial {
  struct stack_st_GENERAL_NAME * issuer;
  ASN1_INTEGER * serial;
};

c_struct ESS_cert_id {
  ASN1_OCTET_STRING * hash;
  ESS_ISSUER_SERIAL * issuer_serial;
};

c_struct ESS_signing_cert {
  struct stack_st_ESS_CERT_ID * cert_ids;
  struct stack_st_POLICYINFO * policy_info;
};

c_struct ESS_cert_id_v2_st {
  X509_ALGOR * hash_alg;
  ASN1_OCTET_STRING * hash;
  ESS_ISSUER_SERIAL * issuer_serial;
};

c_struct ESS_signing_cert_v2_st {
  struct stack_st_ESS_CERT_ID_V2 * cert_ids;
  struct stack_st_POLICYINFO * policy_info;
};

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

c_proto static ESS_CERT_ID * ESS_CERT_ID_new_init(const X509 * cert, int set_issuer_serial);

c_proto static ESS_CERT_ID_V2 * ESS_CERT_ID_V2_new_init(const EVP_MD * hash_alg, const X509 * cert, int set_issuer_serial);

c_fn ESS_SIGNING_CERT * OSSL_ESS_signing_cert_new_init(const X509 * signcert, const struct stack_st_X509 * certs, int set_issuer_serial) {
  ESS_CERT_ID * cid = ((void *)0);
  ESS_SIGNING_CERT * sc;
  int i;
  if ((sc = ESS_SIGNING_CERT_new()) == ((void *)0)) {
    (ERR_new(), ERR_set_debug("crypto/ess/ess_lib.c", 33, __func__), ERR_set_error)((54), ((54 | (2 << 18L))), ((void *)0));
    goto err;
  }
  if (sc->cert_ids == ((void *)0) && (sc->cert_ids = ((struct stack_st_ESS_CERT_ID *)OPENSSL_sk_set_thunks(OPENSSL_sk_set_copy_thunks(OPENSSL_sk_set_cmp_thunks(OPENSSL_sk_new_null(), sk_ESS_CERT_ID_cmpfunc_thunk), sk_ESS_CERT_ID_copyfunc_thunk), sk_ESS_CERT_ID_freefunc_thunk))) == ((void *)0)) {
    (ERR_new(), ERR_set_debug("crypto/ess/ess_lib.c", 38, __func__), ERR_set_error)((54), ((15 | (2 << 18L))), ((void *)0));
    goto err;
  }
  if ((cid = ESS_CERT_ID_new_init(signcert, set_issuer_serial)) == ((void *)0) || !OPENSSL_sk_push(ossl_check_ESS_CERT_ID_sk_type(sc->cert_ids), ossl_check_ESS_CERT_ID_type(cid))) {
    (ERR_new(), ERR_set_debug("crypto/ess/ess_lib.c", 44, __func__), ERR_set_error)((54), ((54 | (2 << 18L))), ((void *)0));
    goto err;
  }
  for (i = 0; i < OPENSSL_sk_num(ossl_check_const_X509_sk_type(certs)); ++i) {
    X509 * cert = ((X509 *)OPENSSL_sk_value(ossl_check_const_X509_sk_type(certs), (i)));
    if ((cid = ESS_CERT_ID_new_init(cert, 1)) == ((void *)0)) {
      (ERR_new(), ERR_set_debug("crypto/ess/ess_lib.c", 51, __func__), ERR_set_error)((54), ((54 | (2 << 18L))), ((void *)0));
      goto err;
    }
    if (!OPENSSL_sk_push(ossl_check_ESS_CERT_ID_sk_type(sc->cert_ids), ossl_check_ESS_CERT_ID_type(cid))) {
      (ERR_new(), ERR_set_debug("crypto/ess/ess_lib.c", 55, __func__), ERR_set_error)((54), ((15 | (2 << 18L))), ((void *)0));
      goto err;
    }
  }
  return sc;
  err:
  ESS_SIGNING_CERT_free(sc);
  ESS_CERT_ID_free(cid);
  return ((void *)0);
}

c_fn static ESS_CERT_ID * ESS_CERT_ID_new_init(const X509 * cert, int set_issuer_serial) {
  ESS_CERT_ID * cid = ((void *)0);
  GENERAL_NAME * name = ((void *)0);
  unsigned char cert_sha1[20];
  if ((cid = ESS_CERT_ID_new()) == ((void *)0)) {
    (ERR_new(), ERR_set_debug("crypto/ess/ess_lib.c", 75, __func__), ERR_set_error)((54), ((54 | (2 << 18L))), ((void *)0));
    goto err;
  }
  if (!X509_digest(cert, EVP_sha1(), cert_sha1, ((void *)0))) {
    (ERR_new(), ERR_set_debug("crypto/ess/ess_lib.c", 79, __func__), ERR_set_error)((54), ((11 | (2 << 18L))), ((void *)0));
    goto err;
  }
  if (!ASN1_OCTET_STRING_set(cid->hash, cert_sha1, 20)) {
    (ERR_new(), ERR_set_debug("crypto/ess/ess_lib.c", 83, __func__), ERR_set_error)((54), ((13 | (2 << 18L))), ((void *)0));
    goto err;
  }
  if (!set_issuer_serial)
    return cid;
  if (cid->issuer_serial == ((void *)0) && (cid->issuer_serial = ESS_ISSUER_SERIAL_new()) == ((void *)0)) {
    (ERR_new(), ERR_set_debug("crypto/ess/ess_lib.c", 93, __func__), ERR_set_error)((54), ((54 | (2 << 18L))), ((void *)0));
    goto err;
  }
  if ((name = GENERAL_NAME_new()) == ((void *)0)) {
    (ERR_new(), ERR_set_debug("crypto/ess/ess_lib.c", 97, __func__), ERR_set_error)((54), ((13 | (2 << 18L))), ((void *)0));
    goto err;
  }
  name->type = 4;
  if ((name->d.dirn = X509_NAME_dup(X509_get_issuer_name(cert))) == ((void *)0)) {
    (ERR_new(), ERR_set_debug("crypto/ess/ess_lib.c", 102, __func__), ERR_set_error)((54), ((11 | (2 << 18L))), ((void *)0));
    goto err;
  }
  if (!OPENSSL_sk_push(ossl_check_GENERAL_NAME_sk_type(cid->issuer_serial->issuer), ossl_check_GENERAL_NAME_type(name))) {
    (ERR_new(), ERR_set_debug("crypto/ess/ess_lib.c", 106, __func__), ERR_set_error)((54), ((15 | (2 << 18L))), ((void *)0));
    goto err;
  }
  name = ((void *)0);
  ASN1_INTEGER_free(cid->issuer_serial->serial);
  if ((cid->issuer_serial->serial = ASN1_INTEGER_dup(X509_get0_serialNumber(cert))) == ((void *)0)) {
    (ERR_new(), ERR_set_debug("crypto/ess/ess_lib.c", 114, __func__), ERR_set_error)((54), ((13 | (2 << 18L))), ((void *)0));
    goto err;
  }
  return cid;
  err:
  GENERAL_NAME_free(name);
  ESS_CERT_ID_free(cid);
  return ((void *)0);
}

c_fn ESS_SIGNING_CERT_V2 * OSSL_ESS_signing_cert_v2_new_init(const EVP_MD * hash_alg, const X509 * signcert, const struct stack_st_X509 * certs, int set_issuer_serial) {
  ESS_CERT_ID_V2 * cid = ((void *)0);
  ESS_SIGNING_CERT_V2 * sc;
  int i;
  if ((sc = ESS_SIGNING_CERT_V2_new()) == ((void *)0)) {
    (ERR_new(), ERR_set_debug("crypto/ess/ess_lib.c", 135, __func__), ERR_set_error)((54), ((54 | (2 << 18L))), ((void *)0));
    goto err;
  }
  cid = ESS_CERT_ID_V2_new_init(hash_alg, signcert, set_issuer_serial);
  if (cid == ((void *)0)) {
    (ERR_new(), ERR_set_debug("crypto/ess/ess_lib.c", 140, __func__), ERR_set_error)((54), ((54 | (2 << 18L))), ((void *)0));
    goto err;
  }
  if (!OPENSSL_sk_push(ossl_check_ESS_CERT_ID_V2_sk_type(sc->cert_ids), ossl_check_ESS_CERT_ID_V2_type(cid))) {
    (ERR_new(), ERR_set_debug("crypto/ess/ess_lib.c", 144, __func__), ERR_set_error)((54), ((15 | (2 << 18L))), ((void *)0));
    goto err;
  }
  cid = ((void *)0);
  for (i = 0; i < OPENSSL_sk_num(ossl_check_const_X509_sk_type(certs)); ++i) {
    X509 * cert = ((X509 *)OPENSSL_sk_value(ossl_check_const_X509_sk_type(certs), (i)));
    if ((cid = ESS_CERT_ID_V2_new_init(hash_alg, cert, 1)) == ((void *)0)) {
      (ERR_new(), ERR_set_debug("crypto/ess/ess_lib.c", 153, __func__), ERR_set_error)((54), ((54 | (2 << 18L))), ((void *)0));
      goto err;
    }
    if (!OPENSSL_sk_push(ossl_check_ESS_CERT_ID_V2_sk_type(sc->cert_ids), ossl_check_ESS_CERT_ID_V2_type(cid))) {
      (ERR_new(), ERR_set_debug("crypto/ess/ess_lib.c", 157, __func__), ERR_set_error)((54), ((15 | (2 << 18L))), ((void *)0));
      goto err;
    }
    cid = ((void *)0);
  }
  return sc;
  err:
  ESS_SIGNING_CERT_V2_free(sc);
  ESS_CERT_ID_V2_free(cid);
  return ((void *)0);
}

c_fn static ESS_CERT_ID_V2 * ESS_CERT_ID_V2_new_init(const EVP_MD * hash_alg, const X509 * cert, int set_issuer_serial) {
  ESS_CERT_ID_V2 * cid;
  GENERAL_NAME * name = ((void *)0);
  unsigned char hash[64];
  unsigned int hash_len = (sizeof((hash)));
  X509_ALGOR * alg = ((void *)0);
  memset(hash, 0, (sizeof((hash))));
  if ((cid = ESS_CERT_ID_V2_new()) == ((void *)0)) {
    (ERR_new(), ERR_set_debug("crypto/ess/ess_lib.c", 183, __func__), ERR_set_error)((54), ((54 | (2 << 18L))), ((void *)0));
    goto err;
  }
  if (!EVP_MD_is_a(hash_alg, "SHA256")) {
    alg = X509_ALGOR_new();
    if (alg == ((void *)0) || !X509_ALGOR_set_md(alg, hash_alg) || alg->algorithm == ((void *)0)) {
      (ERR_new(), ERR_set_debug("crypto/ess/ess_lib.c", 190, __func__), ERR_set_error)((54), ((13 | (2 << 18L))), ((void *)0));
      goto err;
    }
    cid->hash_alg = alg;
    alg = ((void *)0);
  } else {
    cid->hash_alg = ((void *)0);
  }
  if (!X509_digest(cert, hash_alg, hash, &hash_len)) {
    (ERR_new(), ERR_set_debug("crypto/ess/ess_lib.c", 200, __func__), ERR_set_error)((54), ((11 | (2 << 18L))), ((void *)0));
    goto err;
  }
  if (!ASN1_OCTET_STRING_set(cid->hash, hash, hash_len)) {
    (ERR_new(), ERR_set_debug("crypto/ess/ess_lib.c", 205, __func__), ERR_set_error)((54), ((13 | (2 << 18L))), ((void *)0));
    goto err;
  }
  if (!set_issuer_serial)
    return cid;
  if ((cid->issuer_serial = ESS_ISSUER_SERIAL_new()) == ((void *)0)) {
    (ERR_new(), ERR_set_debug("crypto/ess/ess_lib.c", 213, __func__), ERR_set_error)((54), ((54 | (2 << 18L))), ((void *)0));
    goto err;
  }
  if ((name = GENERAL_NAME_new()) == ((void *)0)) {
    (ERR_new(), ERR_set_debug("crypto/ess/ess_lib.c", 217, __func__), ERR_set_error)((54), ((13 | (2 << 18L))), ((void *)0));
    goto err;
  }
  name->type = 4;
  if ((name->d.dirn = X509_NAME_dup(X509_get_issuer_name(cert))) == ((void *)0)) {
    (ERR_new(), ERR_set_debug("crypto/ess/ess_lib.c", 222, __func__), ERR_set_error)((54), ((13 | (2 << 18L))), ((void *)0));
    goto err;
  }
  if (!OPENSSL_sk_push(ossl_check_GENERAL_NAME_sk_type(cid->issuer_serial->issuer), ossl_check_GENERAL_NAME_type(name))) {
    (ERR_new(), ERR_set_debug("crypto/ess/ess_lib.c", 226, __func__), ERR_set_error)((54), ((15 | (2 << 18L))), ((void *)0));
    goto err;
  }
  name = ((void *)0);
  ASN1_INTEGER_free(cid->issuer_serial->serial);
  cid->issuer_serial->serial = ASN1_INTEGER_dup(X509_get0_serialNumber(cert));
  if (cid->issuer_serial->serial == ((void *)0)) {
    (ERR_new(), ERR_set_debug("crypto/ess/ess_lib.c", 233, __func__), ERR_set_error)((54), ((13 | (2 << 18L))), ((void *)0));
    goto err;
  }
  return cid;
  err:
  X509_ALGOR_free(alg);
  GENERAL_NAME_free(name);
  ESS_CERT_ID_V2_free(cid);
  return ((void *)0);
}

c_fn static int ess_issuer_serial_cmp(const ESS_ISSUER_SERIAL * is, const X509 * cert) {
  GENERAL_NAME * issuer;
  if (is == ((void *)0) || cert == ((void *)0) || OPENSSL_sk_num(ossl_check_const_GENERAL_NAME_sk_type(is->issuer)) != 1)
    return -1;
  issuer = ((GENERAL_NAME *)OPENSSL_sk_value(ossl_check_const_GENERAL_NAME_sk_type(is->issuer), (0)));
  if (issuer->type != 4 || X509_NAME_cmp(issuer->d.dirn, X509_get_issuer_name(cert)) != 0)
    return -1;
  return ASN1_INTEGER_cmp(is->serial, X509_get0_serialNumber(cert));
}

c_fn static int find(const ESS_CERT_ID * cid, const ESS_CERT_ID_V2 * cid_v2, int index, const struct stack_st_X509 * certs, OSSL_LIB_CTX * libctx, const char * propq) {
  const X509 * cert;
  EVP_MD * md = ((void *)0);
  char name[50];
  unsigned char cert_digest[64];
  unsigned int len;
  unsigned int cid_hash_len;
  const ESS_ISSUER_SERIAL * is;
  int i;
  int ret = -1;
  if (cid == ((void *)0) && cid_v2 == ((void *)0)) {
    (ERR_new(), ERR_set_debug("crypto/ess/ess_lib.c", 278, __func__), ERR_set_error)((54), ((262 | (2 << 18L))), ((void *)0));
    return -1;
  }
  if (cid != ((void *)0))
    strcpy(name, "SHA1");
  else
    if (cid_v2->hash_alg == ((void *)0))
      strcpy(name, "SHA256");
    else
      OBJ_obj2txt(name, (sizeof((name))), cid_v2->hash_alg->algorithm, 0);
  md = EVP_MD_fetch(libctx, name, propq);
  if (md == ((void *)0)) {
    (ERR_new(), ERR_set_debug("crypto/ess/ess_lib.c", 291, __func__), ERR_set_error)((54), (106), ((void *)0));
    goto end;
  }
  for (i = 0; i < OPENSSL_sk_num(ossl_check_const_X509_sk_type(certs)); ++i) {
    cert = ((X509 *)OPENSSL_sk_value(ossl_check_const_X509_sk_type(certs), (i)));
    cid_hash_len = cid != ((void *)0) ? cid->hash->length : cid_v2->hash->length;
    if (!X509_digest(cert, md, cert_digest, &len) || cid_hash_len != len) {
      (ERR_new(), ERR_set_debug("crypto/ess/ess_lib.c", 301, __func__), ERR_set_error)((54), (103), ((void *)0));
      goto end;
    }
    if (memcmp(cid != ((void *)0) ? cid->hash->data : cid_v2->hash->data, cert_digest, len) == 0) {
      is = cid != ((void *)0) ? cid->issuer_serial : cid_v2->issuer_serial;
      if (is == ((void *)0) || ess_issuer_serial_cmp(is, cert) == 0) {
        if ((i == 0) == (index == 0)) {
          ret = i + 1;
          goto end;
        }
        (ERR_new(), ERR_set_debug("crypto/ess/ess_lib.c", 315, __func__), ERR_set_error)((54), (105), ((void *)0));
        goto end;
      }
    }
  }
  ret = 0;
  (ERR_new(), ERR_set_debug("crypto/ess/ess_lib.c", 322, __func__), ERR_set_error)((54), (104), ((void *)0));
  end:
  EVP_MD_free(md);
  return ret;
}

c_fn int OSSL_ESS_check_signing_certs_ex(const ESS_SIGNING_CERT * ss, const ESS_SIGNING_CERT_V2 * ssv2, const struct stack_st_X509 * chain, OSSL_LIB_CTX * libctx, const char * propq, int require_signing_cert) {
  int n_v1 = ss == ((void *)0) ? -1 : OPENSSL_sk_num(ossl_check_const_ESS_CERT_ID_sk_type(ss->cert_ids));
  int n_v2 = ssv2 == ((void *)0) ? -1 : OPENSSL_sk_num(ossl_check_const_ESS_CERT_ID_V2_sk_type(ssv2->cert_ids));
  int i;
  int ret;
  if (require_signing_cert && ss == ((void *)0) && ssv2 == ((void *)0)) {
    (ERR_new(), ERR_set_debug("crypto/ess/ess_lib.c", 340, __func__), ERR_set_error)((54), (108), ((void *)0));
    return -1;
  }
  if (n_v1 == 0 || n_v2 == 0) {
    (ERR_new(), ERR_set_debug("crypto/ess/ess_lib.c", 344, __func__), ERR_set_error)((54), (107), ((void *)0));
    return -1;
  }
  for (i = 0; i < n_v1; i++) {
    ret = find(((ESS_CERT_ID *)OPENSSL_sk_value(ossl_check_const_ESS_CERT_ID_sk_type(ss->cert_ids), (i))), ((void *)0), i, chain, libctx, propq);
    if (ret <= 0)
      return ret;
  }
  for (i = 0; i < n_v2; i++) {
    ret = find(((void *)0), ((ESS_CERT_ID_V2 *)OPENSSL_sk_value(ossl_check_const_ESS_CERT_ID_V2_sk_type(ssv2->cert_ids), (i))), i, chain, libctx, propq);
    if (ret <= 0)
      return ret;
  }
  return 1;
}

c_fn int OSSL_ESS_check_signing_certs(const ESS_SIGNING_CERT * ss, const ESS_SIGNING_CERT_V2 * ssv2, const struct stack_st_X509 * chain, int require_signing_cert) {
  return OSSL_ESS_check_signing_certs_ex(ss, ssv2, chain, ((void *)0), ((void *)0), require_signing_cert);
}

c_tu_end sourceTU

end OpenSSL.CryptoEss.EssLib
