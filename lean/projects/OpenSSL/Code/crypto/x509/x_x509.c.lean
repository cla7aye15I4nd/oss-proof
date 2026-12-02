import C99.DSL

set_option maxRecDepth 2000000
set_option maxHeartbeats 0

namespace OpenSSL.CryptoX509.XX509

open C99

c_tu_begin sourceTU "crypto/x509/x_x509.c"


c_typedef unsigned long size_t;

c_typedef unsigned int __uint32_t;

c_typedef unsigned long __uint64_t;

c_typedef __uint32_t uint32_t;

c_typedef __uint64_t uint64_t;

c_fwd struct stack_st;

c_typedef struct stack_st OPENSSL_STACK;

c_typedef void (*OPENSSL_sk_freefunc)(void *);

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

c_proto int CRYPTO_new_ex_data(int class_index, void * obj, CRYPTO_EX_DATA * ad);

c_proto void CRYPTO_free_ex_data(int class_index, void * obj, CRYPTO_EX_DATA * ad);

c_proto int CRYPTO_set_ex_data(CRYPTO_EX_DATA * ad, int idx, void * val);

c_proto void * CRYPTO_get_ex_data(const CRYPTO_EX_DATA * ad, int idx);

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

c_proto extern const ASN1_ITEM * ASN1_BIT_STRING_it(void);

c_proto extern const ASN1_ITEM * ASN1_INTEGER_it(void);

c_proto extern void ASN1_OCTET_STRING_free(ASN1_OCTET_STRING * a);

c_proto void * ASN1_item_dup(const ASN1_ITEM * it, const void * x);

c_proto ASN1_VALUE * ASN1_item_new(const ASN1_ITEM * it);

c_proto ASN1_VALUE * ASN1_item_new_ex(const ASN1_ITEM * it, OSSL_LIB_CTX * libctx, const char * propq);

c_proto void ASN1_item_free(ASN1_VALUE * val, const ASN1_ITEM * it);

c_proto ASN1_VALUE * ASN1_item_d2i(ASN1_VALUE * * val, const unsigned char * * in, long len, const ASN1_ITEM * it);

c_proto int ASN1_item_i2d(const ASN1_VALUE * val, unsigned char * * out, const ASN1_ITEM * it);

c_proto int OBJ_obj2nid(const ASN1_OBJECT * o);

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

c_typedef_fn int ASN1_aux_cb(int, ASN1_VALUE * *, const ASN1_ITEM *, void *);

c_typedef_fn int ASN1_aux_const_cb(int, const ASN1_VALUE * *, const ASN1_ITEM *, void *);

c_struct ASN1_AUX_st {
  void * app_data;
  int flags;
  int ref_offset;
  int ref_lock;
  ASN1_aux_cb * asn1_cb;
  int enc_offset;
  ASN1_aux_const_cb * asn1_const_cb;
};

c_typedef struct ASN1_AUX_st ASN1_AUX;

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

c_proto extern const ASN1_ITEM * X509_VAL_it(void);

c_proto extern const ASN1_ITEM * X509_PUBKEY_it(void);

c_proto extern const ASN1_ITEM * X509_EXTENSION_it(void);

c_proto extern const ASN1_ITEM * X509_NAME_it(void);

c_proto extern int i2d_X509_CINF(const X509_CINF * a, unsigned char * * out);

c_proto extern const ASN1_ITEM * X509_CINF_it(void);

c_proto extern void X509_free(X509 * a);

c_proto extern X509 * d2i_X509(X509 * * a, const unsigned char * * in, long len);

c_proto extern int i2d_X509(const X509 * a, unsigned char * * out);

c_proto extern const ASN1_ITEM * X509_it(void);

c_proto extern void X509_CERT_AUX_free(X509_CERT_AUX * a);

c_proto extern X509_CERT_AUX * d2i_X509_CERT_AUX(X509_CERT_AUX * * a, const unsigned char * * in, long len);

c_proto extern int i2d_X509_CERT_AUX(const X509_CERT_AUX * a, unsigned char * * out);

c_fwd struct stack_st_GENERAL_NAME;

c_typedef struct stack_st_GENERAL_NAME GENERAL_NAMES;

c_fwd struct stack_st_DIST_POINT;

c_typedef struct stack_st_DIST_POINT CRL_DIST_POINTS;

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

c_proto extern void AUTHORITY_KEYID_free(AUTHORITY_KEYID * a);

c_proto extern void GENERAL_NAMES_free(GENERAL_NAMES * a);

c_proto extern void CRL_DIST_POINTS_free(CRL_DIST_POINTS * a);

c_proto extern void NAME_CONSTRAINTS_free(NAME_CONSTRAINTS * a);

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

c_typedef struct ASIdentifiers_st ASIdentifiers;

c_proto extern void ASIdentifiers_free(ASIdentifiers * a);

c_fwd struct stack_st_IPAddressOrRange;

c_typedef struct stack_st_IPAddressOrRange IPAddressOrRanges;

c_struct IPAddressChoice_st {
  int type;
  union {
    ASN1_NULL * inherit;
    IPAddressOrRanges * addressesOrRanges;
  } u;
};

c_typedef struct IPAddressChoice_st IPAddressChoice;

c_struct IPAddressFamily_st {
  ASN1_OCTET_STRING * addressFamily;
  IPAddressChoice * ipAddressChoice;
};

c_typedef struct IPAddressFamily_st IPAddressFamily;

c_fwd struct stack_st_IPAddressFamily;

c_typedef void (*sk_IPAddressFamily_freefunc)(IPAddressFamily *);

c_pp "__attribute__((unused))"
c_fn static inline OPENSSL_STACK * ossl_check_IPAddressFamily_sk_type(struct stack_st_IPAddressFamily * sk) {
  return (OPENSSL_STACK *)sk;
}

c_pp "__attribute__((unused))"
c_fn static inline OPENSSL_sk_freefunc ossl_check_IPAddressFamily_freefunc_type(sk_IPAddressFamily_freefunc fr) {
  return (OPENSSL_sk_freefunc)fr;
}

c_proto extern void IPAddressFamily_free(IPAddressFamily * a);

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

c_proto void ossl_x509_get0_libctx(const X509 * x, OSSL_LIB_CTX * * libctx, const char * * propq);

c_proto int ossl_x509_PUBKEY_get0_libctx(OSSL_LIB_CTX * * plibctx, const char * * ppropq, const X509_PUBKEY * key);

c_global static const ASN1_AUX X509_CINF_aux = { ((void *)0), 2, 0, 0, 0, __builtin_offsetof(X509_CINF, enc), ((void *)0) };

c_global static const ASN1_TEMPLATE X509_CINF_seq_tt[10] = {
  { (((2 << 3) | (2 << 6)) | ((1))), (0), __builtin_offsetof(X509_CINF, version), "version", (ASN1_INTEGER_it) }, { ((1 << 12)), (0), __builtin_offsetof(X509_CINF, serialNumber), "serialNumber", (ASN1_INTEGER_it) }, { ((1 << 12)), (0), __builtin_offsetof(X509_CINF, signature), "signature", (X509_ALGOR_it) }, { (0), (0), __builtin_offsetof(X509_CINF, issuer), "issuer", (X509_NAME_it) }, { ((1 << 12)), (0), __builtin_offsetof(X509_CINF, validity), "validity", (X509_VAL_it) }, { (0), (0), __builtin_offsetof(X509_CINF, subject), "subject", (X509_NAME_it) }, { (0), (0), __builtin_offsetof(X509_CINF, key), "key", (X509_PUBKEY_it) }, { (((1 << 3) | (2 << 6)) | ((1))), (1), __builtin_offsetof(X509_CINF, issuerUID), "issuerUID", (ASN1_BIT_STRING_it) },
  { (((1 << 3) | (2 << 6)) | ((1))), (2), __builtin_offsetof(X509_CINF, subjectUID), "subjectUID", (ASN1_BIT_STRING_it) }, { (((2 << 3) | (2 << 6)) | ((2 << 1) | (1))), (3), __builtin_offsetof(X509_CINF, extensions), "extensions", (X509_EXTENSION_it) }
};

c_fn const ASN1_ITEM * X509_CINF_it(void) {
  static const ASN1_ITEM local_it = { 1, 16, X509_CINF_seq_tt, (sizeof((X509_CINF_seq_tt))) / (sizeof(ASN1_TEMPLATE)), &X509_CINF_aux, (sizeof(X509_CINF)), "X509_CINF" };
  return &local_it;
}

c_fn X509_CINF * d2i_X509_CINF(X509_CINF * * a, const unsigned char * * in, long len) {
  return (X509_CINF *)ASN1_item_d2i((ASN1_VALUE * *)a, in, len, (X509_CINF_it()));
}

c_fn int i2d_X509_CINF(const X509_CINF * a, unsigned char * * out) {
  return ASN1_item_i2d((const ASN1_VALUE *)a, out, (X509_CINF_it()));
}

c_fn X509_CINF * X509_CINF_new(void) {
  return (X509_CINF *)ASN1_item_new((X509_CINF_it()));
}

c_fn void X509_CINF_free(X509_CINF * a) {
  ASN1_item_free((ASN1_VALUE *)a, (X509_CINF_it()));
}

c_proto extern void ossl_policy_cache_free(X509_POLICY_CACHE * cache);

c_fn static int x509_cb(int operation, ASN1_VALUE * * pval, const ASN1_ITEM * it, void * exarg) {
  X509 * ret = (X509 *)*pval;
  switch (operation) {
  case 4:
    CRYPTO_free_ex_data(3, ret, &ret->ex_data);
  X509_CERT_AUX_free(ret->aux);
  ASN1_OCTET_STRING_free(ret->skid);
  AUTHORITY_KEYID_free(ret->akid);
  CRL_DIST_POINTS_free(ret->crldp);
  ossl_policy_cache_free(ret->policy_cache);
  GENERAL_NAMES_free(ret->altname);
  NAME_CONSTRAINTS_free(ret->nc);
  OPENSSL_sk_pop_free(ossl_check_IPAddressFamily_sk_type(ret->rfc3779_addr), ossl_check_IPAddressFamily_freefunc_type(IPAddressFamily_free));
  ASIdentifiers_free(ret->rfc3779_asid);
  ASN1_OCTET_STRING_free(ret->distinguishing_id);
  case 1:
    ret->ex_cached = 0;
  ret->ex_kusage = 0;
  ret->ex_xkusage = 0;
  ret->ex_nscert = 0;
  ret->ex_flags = 0;
  ret->ex_pathlen = -1;
  ret->ex_pcpathlen = -1;
  ret->skid = ((void *)0);
  ret->akid = ((void *)0);
  ret->policy_cache = ((void *)0);
  ret->altname = ((void *)0);
  ret->nc = ((void *)0);
  ret->rfc3779_addr = ((void *)0);
  ret->rfc3779_asid = ((void *)0);
  ret->distinguishing_id = ((void *)0);
  ret->aux = ((void *)0);
  ret->crldp = ((void *)0);
  if (!CRYPTO_new_ex_data(3, ret, &ret->ex_data))
    return 0;
  break;
  case 3:
    CRYPTO_free_ex_data(3, ret, &ret->ex_data);
  X509_CERT_AUX_free(ret->aux);
  ASN1_OCTET_STRING_free(ret->skid);
  AUTHORITY_KEYID_free(ret->akid);
  CRL_DIST_POINTS_free(ret->crldp);
  ossl_policy_cache_free(ret->policy_cache);
  GENERAL_NAMES_free(ret->altname);
  NAME_CONSTRAINTS_free(ret->nc);
  OPENSSL_sk_pop_free(ossl_check_IPAddressFamily_sk_type(ret->rfc3779_addr), ossl_check_IPAddressFamily_freefunc_type(IPAddressFamily_free));
  ASIdentifiers_free(ret->rfc3779_asid);
  ASN1_OCTET_STRING_free(ret->distinguishing_id);
  break;
  case 16:
    ossl_x509_get0_libctx(ret, exarg, ((void *)0));
  break;
  case 17:
    ossl_x509_get0_libctx(ret, ((void *)0), exarg);
  break;
  default:
    break;
  }
  return 1;
}

c_global static const ASN1_AUX X509_aux = { ((void *)0), 1, __builtin_offsetof(X509, references), __builtin_offsetof(X509, lock), x509_cb, 0, ((void *)0) };

c_global static const ASN1_TEMPLATE X509_seq_tt[3] = { { ((1 << 12)), (0), __builtin_offsetof(X509, cert_info), "cert_info", (X509_CINF_it) }, { ((1 << 12)), (0), __builtin_offsetof(X509, sig_alg), "sig_alg", (X509_ALGOR_it) }, { ((1 << 12)), (0), __builtin_offsetof(X509, signature), "signature", (ASN1_BIT_STRING_it) } };

c_fn const ASN1_ITEM * X509_it(void) {
  static const ASN1_ITEM local_it = { 1, 16, X509_seq_tt, (sizeof((X509_seq_tt))) / (sizeof(ASN1_TEMPLATE)), &X509_aux, (sizeof(X509)), "X509" };
  return &local_it;
}

c_fn X509 * d2i_X509(X509 * * a, const unsigned char * * in, long len) {
  return (X509 *)ASN1_item_d2i((ASN1_VALUE * *)a, in, len, (X509_it()));
}

c_fn int i2d_X509(const X509 * a, unsigned char * * out) {
  return ASN1_item_i2d((const ASN1_VALUE *)a, out, (X509_it()));
}

c_fn X509 * X509_new(void) {
  return (X509 *)ASN1_item_new((X509_it()));
}

c_fn void X509_free(X509 * a) {
  ASN1_item_free((ASN1_VALUE *)a, (X509_it()));
}

c_fn X509 * X509_dup(const X509 * x) {
  return ASN1_item_dup((X509_it()), x);
}

c_fn void ossl_x509_get0_libctx(const X509 * x, OSSL_LIB_CTX * * libctx, const char * * propq) {
  if (libctx != ((void *)0))
    *libctx = ((void *)0);
  if (propq != ((void *)0))
    *propq = ((void *)0);
  if (x->cert_info.key != ((void *)0))
    (void)ossl_x509_PUBKEY_get0_libctx(libctx, propq, x->cert_info.key);
}

c_fn X509 * X509_new_ex(OSSL_LIB_CTX * libctx, const char * propq) {
  return (X509 *)ASN1_item_new_ex((X509_it()), libctx, propq);
}

c_fn int X509_set_ex_data(X509 * r, int idx, void * arg) {
  return CRYPTO_set_ex_data(&r->ex_data, idx, arg);
}

c_fn void * X509_get_ex_data(const X509 * r, int idx) {
  return CRYPTO_get_ex_data(&r->ex_data, idx);
}

c_fn X509 * d2i_X509_AUX(X509 * * a, const unsigned char * * pp, long length) {
  const unsigned char * q;
  X509 * ret;
  int freeret = 0;
  q = *pp;
  if (a == ((void *)0) || *a == ((void *)0))
    freeret = 1;
  ret = d2i_X509(a, &q, length);
  if (ret == ((void *)0))
    return ((void *)0);
  length -= (long)(q - *pp);
  if (length > 0 && !d2i_X509_CERT_AUX(&ret->aux, &q, length))
    goto err;
  *pp = q;
  return ret;
  err:
  if (freeret) {
    X509_free(ret);
    if (a)
      *a = ((void *)0);
  }
  return ((void *)0);
}

c_fn static int i2d_x509_aux_internal(const X509 * a, unsigned char * * pp) {
  int length;
  int tmplen;
  unsigned char * start = pp != ((void *)0) ? *pp : ((void *)0);
  length = i2d_X509(a, pp);
  if (length <= 0 || a == ((void *)0))
    return length;
  tmplen = i2d_X509_CERT_AUX(a->aux, pp);
  if (tmplen < 0) {
    if (start != ((void *)0))
      *pp = start;
    return tmplen;
  }
  length += tmplen;
  return length;
}

c_fn int i2d_X509_AUX(const X509 * a, unsigned char * * pp) {
  int length;
  unsigned char * tmp;
  if (pp == ((void *)0) || *pp != ((void *)0))
    return i2d_x509_aux_internal(a, pp);
  if ((length = i2d_x509_aux_internal(a, ((void *)0))) <= 0)
    return length;
  *pp = tmp = CRYPTO_malloc(length, "crypto/x509/x_x509.c", 241);
  if (tmp == ((void *)0))
    return -1;
  length = i2d_x509_aux_internal(a, &tmp);
  if (length <= 0) {
    CRYPTO_free(*pp, "crypto/x509/x_x509.c", 248);
    *pp = ((void *)0);
  }
  return length;
}

c_fn int i2d_re_X509_tbs(X509 * x, unsigned char * * pp) {
  x->cert_info.enc.modified = 1;
  return i2d_X509_CINF(&x->cert_info, pp);
}

c_fn void X509_get0_signature(const ASN1_BIT_STRING * * psig, const X509_ALGOR * * palg, const X509 * x) {
  if (psig)
    *psig = &x->signature;
  if (palg)
    *palg = &x->sig_alg;
}

c_fn int X509_get_signature_nid(const X509 * x) {
  return OBJ_obj2nid(x->sig_alg.algorithm);
}

c_fn void X509_set0_distinguishing_id(X509 * x, ASN1_OCTET_STRING * d_id) {
  ASN1_OCTET_STRING_free(x->distinguishing_id);
  x->distinguishing_id = d_id;
}

c_fn const ASN1_OCTET_STRING * X509_get0_distinguishing_id(const X509 * x) {
  return x->distinguishing_id;
}

c_tu_end sourceTU

end OpenSSL.CryptoX509.XX509
