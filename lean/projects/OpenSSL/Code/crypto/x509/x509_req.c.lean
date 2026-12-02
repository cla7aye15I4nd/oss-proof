import C99.DSL

set_option maxRecDepth 2000000
set_option maxHeartbeats 0

namespace OpenSSL.CryptoX509.X509Req

open C99

c_tu_begin sourceTU "crypto/x509/x509_req.c"


c_typedef unsigned long size_t;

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

c_proto OPENSSL_STACK * OPENSSL_sk_new_null(void);

c_proto OPENSSL_STACK * OPENSSL_sk_set_thunks(OPENSSL_STACK * st, OPENSSL_sk_freefunc_thunk f_thunk);

c_typedef int (*c2lean_fp_1)(const void *, const void *);

c_proto OPENSSL_STACK * OPENSSL_sk_set_cmp_thunks(OPENSSL_STACK * st, int (*c_thunk)(c2lean_fp_1, const void *, const void *));

c_proto OPENSSL_STACK * OPENSSL_sk_set_copy_thunks(OPENSSL_STACK * st, OPENSSL_sk_copyfunc_thunk cp_thunk);

c_proto void OPENSSL_sk_free(OPENSSL_STACK * arg0);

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

c_fwd struct evp_md_st;

c_typedef struct evp_md_st EVP_MD;

c_fwd struct evp_pkey_st;

c_typedef struct evp_pkey_st EVP_PKEY;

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

c_proto extern void ASN1_BIT_STRING_free(ASN1_BIT_STRING * a);

c_proto long ASN1_INTEGER_get(const ASN1_INTEGER * a);

c_proto ASN1_VALUE * ASN1_item_d2i(ASN1_VALUE * * val, const unsigned char * * in, long len, const ASN1_ITEM * it);

c_proto int ASN1_item_i2d(const ASN1_VALUE * val, unsigned char * * out, const ASN1_ITEM * it);

c_proto void ERR_new(void);

c_proto void ERR_set_debug(const char * file, int line, const char * func);

c_proto void ERR_set_error(int lib, int reason, const char * fmt, ...);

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

c_fwd struct X509_extension_st;

c_typedef struct X509_extension_st X509_EXTENSION;

c_fwd struct stack_st_X509_EXTENSION;

c_typedef void (*sk_X509_EXTENSION_freefunc)(X509_EXTENSION *);

c_typedef X509_EXTENSION * (*sk_X509_EXTENSION_copyfunc)(const X509_EXTENSION *);

c_fn static inline void sk_X509_EXTENSION_freefunc_thunk(OPENSSL_sk_freefunc freefunc_arg, void * ptr) {
  sk_X509_EXTENSION_freefunc freefunc = (sk_X509_EXTENSION_freefunc)freefunc_arg;
  freefunc((X509_EXTENSION *)ptr);
}

c_fn static inline void * sk_X509_EXTENSION_copyfunc_thunk(OPENSSL_sk_copyfunc copyfunc_arg, const void * ptr) {
  sk_X509_EXTENSION_copyfunc copyfunc = (sk_X509_EXTENSION_copyfunc)copyfunc_arg;
  return (void *)copyfunc((const X509_EXTENSION *)ptr);
}

c_fn static inline int sk_X509_EXTENSION_cmpfunc_thunk(int (*cmp)(const void *, const void *), const void * a, const void * b) {
  int (*realcmp)(const X509_EXTENSION *const *, const X509_EXTENSION *const *) = (int (*)(const X509_EXTENSION *const *, const X509_EXTENSION *const *))(cmp);
  const X509_EXTENSION *const * at = (const X509_EXTENSION *const *)a;
  const X509_EXTENSION *const * bt = (const X509_EXTENSION *const *)b;
  return realcmp(at, bt);
}

c_pp "__attribute__((unused))"
c_fn static inline const OPENSSL_STACK * ossl_check_const_X509_EXTENSION_sk_type(const struct stack_st_X509_EXTENSION * sk) {
  return (const OPENSSL_STACK *)sk;
}

c_pp "__attribute__((unused))"
c_fn static inline OPENSSL_STACK * ossl_check_X509_EXTENSION_sk_type(struct stack_st_X509_EXTENSION * sk) {
  return (OPENSSL_STACK *)sk;
}

c_pp "__attribute__((unused))"
c_fn static inline OPENSSL_sk_freefunc ossl_check_X509_EXTENSION_freefunc_type(sk_X509_EXTENSION_freefunc fr) {
  return (OPENSSL_sk_freefunc)fr;
}

c_fwd struct x509_attributes_st;

c_typedef struct x509_attributes_st X509_ATTRIBUTE;

c_fwd struct stack_st_X509_ATTRIBUTE;

c_fwd struct X509_req_info_st;

c_typedef struct X509_req_info_st X509_REQ_INFO;

c_fwd struct X509_req_st;

c_typedef struct X509_req_st X509_REQ;

c_fwd struct x509_cert_aux_st;

c_typedef struct x509_cert_aux_st X509_CERT_AUX;

c_fwd struct x509_cinf_st;

c_typedef struct x509_cinf_st X509_CINF;

c_proto int X509_REQ_sign(X509_REQ * x, EVP_PKEY * pkey, const EVP_MD * md);

c_proto int X509_ALGOR_copy(X509_ALGOR * dest, const X509_ALGOR * src);

c_proto EVP_PKEY * X509_PUBKEY_get0(const X509_PUBKEY * key);

c_proto EVP_PKEY * X509_PUBKEY_get(const X509_PUBKEY * key);

c_proto extern int i2d_X509_REQ_INFO(const X509_REQ_INFO * a, unsigned char * * out);

c_proto extern void X509_REQ_free(X509_REQ * a);

c_proto X509_REQ * X509_REQ_new_ex(OSSL_LIB_CTX * libctx, const char * propq);

c_proto extern void X509_ATTRIBUTE_free(X509_ATTRIBUTE * a);

c_proto extern void X509_EXTENSION_free(X509_EXTENSION * a);

c_proto extern const ASN1_ITEM * X509_EXTENSIONS_it(void);

c_proto const X509_NAME * X509_get_subject_name(const X509 * a);

c_proto EVP_PKEY * X509_get0_pubkey(const X509 * x);

c_proto int X509_REQ_set_subject_name(X509_REQ * req, const X509_NAME * name);

c_proto int X509_REQ_set_pubkey(X509_REQ * x, EVP_PKEY * pkey);

c_proto EVP_PKEY * X509_REQ_get0_pubkey(const X509_REQ * req);

c_proto int X509_REQ_add_extensions_nid(X509_REQ * req, const struct stack_st_X509_EXTENSION * exts, int nid);

c_proto int X509_REQ_get_attr_by_NID(const X509_REQ * req, int nid, int lastpos);

c_proto X509_ATTRIBUTE * X509_REQ_get_attr(const X509_REQ * req, int loc);

c_proto int X509_REQ_add1_attr_by_NID(X509_REQ * req, int nid, int type, const unsigned char * bytes, int len);

c_proto struct stack_st_X509_EXTENSION * X509v3_add_extensions(struct stack_st_X509_EXTENSION * * target, const struct stack_st_X509_EXTENSION * exts);

c_proto int X509at_get_attr_count(const struct stack_st_X509_ATTRIBUTE * x);

c_proto int X509at_get_attr_by_NID(const struct stack_st_X509_ATTRIBUTE * x, int nid, int lastpos);

c_proto int X509at_get_attr_by_OBJ(const struct stack_st_X509_ATTRIBUTE * sk, const ASN1_OBJECT * obj, int lastpos);

c_proto X509_ATTRIBUTE * X509at_get_attr(const struct stack_st_X509_ATTRIBUTE * x, int loc);

c_proto X509_ATTRIBUTE * X509at_delete_attr(struct stack_st_X509_ATTRIBUTE * x, int loc);

c_proto struct stack_st_X509_ATTRIBUTE * X509at_add1_attr(struct stack_st_X509_ATTRIBUTE * * x, X509_ATTRIBUTE * attr);

c_proto struct stack_st_X509_ATTRIBUTE * X509at_add1_attr_by_OBJ(struct stack_st_X509_ATTRIBUTE * * x, const ASN1_OBJECT * obj, int type, const unsigned char * bytes, int len);

c_proto struct stack_st_X509_ATTRIBUTE * X509at_add1_attr_by_NID(struct stack_st_X509_ATTRIBUTE * * x, int nid, int type, const unsigned char * bytes, int len);

c_proto struct stack_st_X509_ATTRIBUTE * X509at_add1_attr_by_txt(struct stack_st_X509_ATTRIBUTE * * x, const char * attrname, int type, const unsigned char * bytes, int len);

c_proto const ASN1_TYPE * X509_ATTRIBUTE_get0_type(const X509_ATTRIBUTE * attr, int idx);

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

c_struct X509_name_st {
  struct stack_st_X509_NAME_ENTRY * entries;
  int modified;
  BUF_MEM * bytes;
  unsigned char * canon_enc;
  int canon_enclen;
  uint64_t canon_hash;
};

c_struct X509_req_info_st {
  ASN1_ENCODING enc;
  ASN1_INTEGER * version;
  X509_NAME * subject;
  X509_PUBKEY * pubkey;
  struct stack_st_X509_ATTRIBUTE * attributes;
};

c_struct X509_req_st {
  X509_REQ_INFO req_info;
  X509_ALGOR sig_alg;
  ASN1_BIT_STRING * signature;
  CRYPTO_REF_COUNT references;
  CRYPTO_RWLOCK * lock;
  ASN1_OCTET_STRING * distinguishing_id;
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

c_proto struct stack_st_X509_EXTENSION * ossl_x509_req_get1_extensions_by_nid(const X509_REQ * req, int nid);

c_proto int ossl_x509_check_private_key(const EVP_PKEY * k, const EVP_PKEY * pkey);

c_fn X509_REQ * X509_to_X509_REQ(const X509 * x, EVP_PKEY * pkey, const EVP_MD * md) {
  X509_REQ * ret;
  X509_REQ_INFO * ri;
  int i;
  EVP_PKEY * pktmp;
  OSSL_LIB_CTX * libctx;
  const char * propq;
  ossl_x509_get0_libctx(x, &libctx, &propq);
  ret = X509_REQ_new_ex(libctx, propq);
  if (ret == ((void *)0)) {
    (ERR_new(), ERR_set_debug("crypto/x509/x509_req.c", 34, __func__), ERR_set_error)((11), ((13 | (2 << 18L))), ((void *)0));
    goto err;
  }
  ri = &ret->req_info;
  ri->version->length = 1;
  ri->version->data = CRYPTO_malloc(1, "crypto/x509/x509_req.c", 41);
  if (ri->version->data == ((void *)0))
    goto err;
  ri->version->data[0] = 0;
  if (!X509_REQ_set_subject_name(ret, X509_get_subject_name(x)))
    goto err;
  pktmp = X509_get0_pubkey(x);
  if (pktmp == ((void *)0))
    goto err;
  i = X509_REQ_set_pubkey(ret, pktmp);
  if (!i)
    goto err;
  if (pkey != ((void *)0)) {
    if (!X509_REQ_sign(ret, pkey, md))
      goto err;
  }
  return ret;
  err:
  X509_REQ_free(ret);
  return ((void *)0);
}

c_fn EVP_PKEY * X509_REQ_get_pubkey(X509_REQ * req) {
  if (req == ((void *)0))
    return ((void *)0);
  return X509_PUBKEY_get(req->req_info.pubkey);
}

c_fn EVP_PKEY * X509_REQ_get0_pubkey(const X509_REQ * req) {
  if (req == ((void *)0))
    return ((void *)0);
  return X509_PUBKEY_get0(req->req_info.pubkey);
}

c_fn X509_PUBKEY * X509_REQ_get_X509_PUBKEY(const X509_REQ * req) {
  return req->req_info.pubkey;
}

c_fn int X509_REQ_check_private_key(const X509_REQ * req, EVP_PKEY * pkey) {
  return ossl_x509_check_private_key(X509_REQ_get0_pubkey(req), pkey);
}

c_global static int ext_nid_list[3] = { 172, 171, 0 };

c_global static int * ext_nids = ext_nid_list;

c_fn int X509_REQ_extension_nid(int req_nid) {
  int i;
  int nid;
  for (i = 0; ; i++) {
    nid = ext_nids[i];
    if (nid == 0)
      return 0;
    else
      if (req_nid == nid)
        return 1;
  }
}

c_fn int * X509_REQ_get_extension_nids(void) {
  return ext_nids;
}

c_fn void X509_REQ_set_extension_nids(int * nids) {
  ext_nids = nids;
}

c_fn struct stack_st_X509_EXTENSION * ossl_x509_req_get1_extensions_by_nid(const X509_REQ * req, int nid) {
  X509_ATTRIBUTE * attr;
  const ASN1_TYPE * ext = ((void *)0);
  const unsigned char * p;
  int idx = X509_REQ_get_attr_by_NID(req, nid, -1);
  if (idx < 0)
    return ((struct stack_st_X509_EXTENSION *)OPENSSL_sk_set_thunks(OPENSSL_sk_set_copy_thunks(OPENSSL_sk_set_cmp_thunks(OPENSSL_sk_new_null(), sk_X509_EXTENSION_cmpfunc_thunk), sk_X509_EXTENSION_copyfunc_thunk), sk_X509_EXTENSION_freefunc_thunk));
  attr = X509_REQ_get_attr(req, idx);
  ext = X509_ATTRIBUTE_get0_type(attr, 0);
  if (ext == ((void *)0) || ext->type != 16) {
    (ERR_new(), ERR_set_debug("crypto/x509/x509_req.c", 136, __func__), ERR_set_error)((11), (122), ((void *)0));
    return ((void *)0);
  }
  p = ext->value.sequence->data;
  return (struct stack_st_X509_EXTENSION *)ASN1_item_d2i(((void *)0), &p, ext->value.sequence->length, (X509_EXTENSIONS_it()));
}

c_fn struct stack_st_X509_EXTENSION * X509_REQ_get_extensions(const X509_REQ * req) {
  struct stack_st_X509_EXTENSION * exts = ((void *)0);
  int * pnid;
  if (req == ((void *)0) || ext_nids == ((void *)0))
    return ((void *)0);
  for (pnid = ext_nids; *pnid != 0; pnid++) {
    exts = ossl_x509_req_get1_extensions_by_nid(req, *pnid);
    if (exts == ((void *)0))
      return ((void *)0);
    if (OPENSSL_sk_num(ossl_check_const_X509_EXTENSION_sk_type(exts)) > 0)
      return exts;
    OPENSSL_sk_free(ossl_check_X509_EXTENSION_sk_type(exts));
  }
  return ((struct stack_st_X509_EXTENSION *)OPENSSL_sk_set_thunks(OPENSSL_sk_set_copy_thunks(OPENSSL_sk_set_cmp_thunks(OPENSSL_sk_new_null(), sk_X509_EXTENSION_cmpfunc_thunk), sk_X509_EXTENSION_copyfunc_thunk), sk_X509_EXTENSION_freefunc_thunk));
}

c_fn int X509_REQ_add_extensions_nid(X509_REQ * req, const struct stack_st_X509_EXTENSION * exts, int nid) {
  int extlen;
  int rv = 0;
  unsigned char * ext = ((void *)0);
  struct stack_st_X509_EXTENSION * mod_exts = ((void *)0);
  int loc;
  if (OPENSSL_sk_num(ossl_check_const_X509_EXTENSION_sk_type(exts)) <= 0)
    return 1;
  loc = X509at_get_attr_by_NID(req->req_info.attributes, nid, -1);
  if (loc != -1) {
    if ((mod_exts = ossl_x509_req_get1_extensions_by_nid(req, nid)) == ((void *)0))
      return 0;
    if (X509v3_add_extensions(&mod_exts, exts) == ((void *)0))
      goto end;
  }
  extlen = ASN1_item_i2d((const ASN1_VALUE *)(mod_exts == ((void *)0) ? exts : mod_exts), &ext, (X509_EXTENSIONS_it()));
  if (extlen <= 0)
    goto end;
  if (mod_exts != ((void *)0)) {
    X509_ATTRIBUTE * att = X509at_delete_attr(req->req_info.attributes, loc);
    if (att == ((void *)0))
      goto end;
    X509_ATTRIBUTE_free(att);
  }
  rv = X509_REQ_add1_attr_by_NID(req, nid, 16, ext, extlen);
  CRYPTO_free(ext, "crypto/x509/x509_req.c", 202);
  end:
  OPENSSL_sk_pop_free(ossl_check_X509_EXTENSION_sk_type(mod_exts), ossl_check_X509_EXTENSION_freefunc_type(X509_EXTENSION_free));
  return rv;
}

c_fn int X509_REQ_add_extensions(X509_REQ * req, const struct stack_st_X509_EXTENSION * exts) {
  return X509_REQ_add_extensions_nid(req, exts, 172);
}

c_fn int X509_REQ_get_attr_count(const X509_REQ * req) {
  return X509at_get_attr_count(req->req_info.attributes);
}

c_fn int X509_REQ_get_attr_by_NID(const X509_REQ * req, int nid, int lastpos) {
  return X509at_get_attr_by_NID(req->req_info.attributes, nid, lastpos);
}

c_fn int X509_REQ_get_attr_by_OBJ(const X509_REQ * req, const ASN1_OBJECT * obj, int lastpos) {
  return X509at_get_attr_by_OBJ(req->req_info.attributes, obj, lastpos);
}

c_fn X509_ATTRIBUTE * X509_REQ_get_attr(const X509_REQ * req, int loc) {
  return X509at_get_attr(req->req_info.attributes, loc);
}

c_fn X509_ATTRIBUTE * X509_REQ_delete_attr(X509_REQ * req, int loc) {
  X509_ATTRIBUTE * attr;
  if (req == ((void *)0)) {
    (ERR_new(), ERR_set_debug("crypto/x509/x509_req.c", 243, __func__), ERR_set_error)((11), ((258 | ((1 << 18L) | (2 << 18L)))), ((void *)0));
    return ((void *)0);
  }
  attr = X509at_delete_attr(req->req_info.attributes, loc);
  if (attr != ((void *)0))
    req->req_info.enc.modified = 1;
  return attr;
}

c_fn int X509_REQ_add1_attr(X509_REQ * req, X509_ATTRIBUTE * attr) {
  if (req == ((void *)0)) {
    (ERR_new(), ERR_set_debug("crypto/x509/x509_req.c", 255, __func__), ERR_set_error)((11), ((258 | ((1 << 18L) | (2 << 18L)))), ((void *)0));
    return 0;
  }
  if (!X509at_add1_attr(&req->req_info.attributes, attr))
    return 0;
  req->req_info.enc.modified = 1;
  return 1;
}

c_fn int X509_REQ_add1_attr_by_OBJ(X509_REQ * req, const ASN1_OBJECT * obj, int type, const unsigned char * bytes, int len) {
  if (req == ((void *)0)) {
    (ERR_new(), ERR_set_debug("crypto/x509/x509_req.c", 269, __func__), ERR_set_error)((11), ((258 | ((1 << 18L) | (2 << 18L)))), ((void *)0));
    return 0;
  }
  if (!X509at_add1_attr_by_OBJ(&req->req_info.attributes, obj, type, bytes, len))
    return 0;
  req->req_info.enc.modified = 1;
  return 1;
}

c_fn int X509_REQ_add1_attr_by_NID(X509_REQ * req, int nid, int type, const unsigned char * bytes, int len) {
  if (req == ((void *)0)) {
    (ERR_new(), ERR_set_debug("crypto/x509/x509_req.c", 284, __func__), ERR_set_error)((11), ((258 | ((1 << 18L) | (2 << 18L)))), ((void *)0));
    return 0;
  }
  if (!X509at_add1_attr_by_NID(&req->req_info.attributes, nid, type, bytes, len))
    return 0;
  req->req_info.enc.modified = 1;
  return 1;
}

c_fn int X509_REQ_add1_attr_by_txt(X509_REQ * req, const char * attrname, int type, const unsigned char * bytes, int len) {
  if (req == ((void *)0)) {
    (ERR_new(), ERR_set_debug("crypto/x509/x509_req.c", 299, __func__), ERR_set_error)((11), ((258 | ((1 << 18L) | (2 << 18L)))), ((void *)0));
    return 0;
  }
  if (!X509at_add1_attr_by_txt(&req->req_info.attributes, attrname, type, bytes, len))
    return 0;
  req->req_info.enc.modified = 1;
  return 1;
}

c_fn long X509_REQ_get_version(const X509_REQ * req) {
  return ASN1_INTEGER_get(req->req_info.version);
}

c_fn const X509_NAME * X509_REQ_get_subject_name(const X509_REQ * req) {
  return req->req_info.subject;
}

c_fn void X509_REQ_get0_signature(const X509_REQ * req, const ASN1_BIT_STRING * * psig, const X509_ALGOR * * palg) {
  if (psig != ((void *)0))
    *psig = req->signature;
  if (palg != ((void *)0))
    *palg = &req->sig_alg;
}

c_fn void X509_REQ_set0_signature(X509_REQ * req, ASN1_BIT_STRING * psig) {
  if (req->signature)
    ASN1_BIT_STRING_free(req->signature);
  req->signature = psig;
}

c_fn int X509_REQ_set1_signature_algo(X509_REQ * req, X509_ALGOR * palg) {
  return X509_ALGOR_copy(&req->sig_alg, palg);
}

c_fn int X509_REQ_get_signature_nid(const X509_REQ * req) {
  return OBJ_obj2nid(req->sig_alg.algorithm);
}

c_fn int i2d_re_X509_REQ_tbs(X509_REQ * req, unsigned char * * pp) {
  if (req == ((void *)0)) {
    (ERR_new(), ERR_set_debug("crypto/x509/x509_req.c", 348, __func__), ERR_set_error)((11), ((258 | ((1 << 18L) | (2 << 18L)))), ((void *)0));
    return 0;
  }
  req->req_info.enc.modified = 1;
  return i2d_X509_REQ_INFO(&req->req_info, pp);
}

c_tu_end sourceTU

end OpenSSL.CryptoX509.X509Req
