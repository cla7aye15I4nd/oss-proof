import C99.DSL

set_option maxRecDepth 2000000
set_option maxHeartbeats 0

namespace OpenSSL.CryptoX509.X509cset

open C99

c_tu_begin sourceTU "crypto/x509/x509cset.c"


c_typedef unsigned long size_t;

c_typedef unsigned long __uint64_t;

c_typedef __uint64_t uint64_t;

c_fwd struct stack_st;

c_typedef struct stack_st OPENSSL_STACK;

c_proto int OPENSSL_sk_num(const OPENSSL_STACK * arg0);

c_proto void * OPENSSL_sk_value(const OPENSSL_STACK * arg0, int arg1);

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

c_fwd struct asn1_type_st;

c_typedef struct asn1_type_st ASN1_TYPE;

c_fwd struct asn1_object_st;

c_typedef struct asn1_object_st ASN1_OBJECT;

c_fwd struct buf_mem_st;

c_typedef struct buf_mem_st BUF_MEM;

c_fwd struct X509_algor_st;

c_typedef struct X509_algor_st X509_ALGOR;

c_fwd struct X509_crl_st;

c_typedef struct X509_crl_st X509_CRL;

c_fwd struct x509_crl_method_st;

c_typedef struct x509_crl_method_st X509_CRL_METHOD;

c_fwd struct x509_revoked_st;

c_typedef struct x509_revoked_st X509_REVOKED;

c_fwd struct X509_name_st;

c_typedef struct X509_name_st X509_NAME;

c_fwd struct AUTHORITY_KEYID_st;

c_typedef struct AUTHORITY_KEYID_st AUTHORITY_KEYID;

c_fwd struct ISSUING_DIST_POINT_st;

c_typedef struct ISSUING_DIST_POINT_st ISSUING_DIST_POINT;

c_fwd struct ossl_lib_ctx_st;

c_typedef struct ossl_lib_ctx_st OSSL_LIB_CTX;

c_typedef void CRYPTO_RWLOCK;

c_struct buf_mem_st {
  size_t length;
  char * data;
  size_t max;
  unsigned long flags;
};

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

c_proto int ASN1_STRING_copy(ASN1_STRING * dst, const ASN1_STRING * str);

c_proto extern ASN1_INTEGER * ASN1_INTEGER_new(void);

c_proto int ASN1_INTEGER_set(ASN1_INTEGER * a, long v);

c_proto long ASN1_INTEGER_get(const ASN1_INTEGER * a);

c_enum memory_order {
  memory_order_relaxed = 0,
  memory_order_consume = 1,
  memory_order_acquire = 2,
  memory_order_release = 3,
  memory_order_acq_rel = 4,
  memory_order_seq_cst = 5
};

c_typedef struct {
  _Atomic(int) val;
} CRYPTO_REF_COUNT;

c_fn static inline _Bool CRYPTO_UP_REF(CRYPTO_REF_COUNT * refcnt, int * ret) {
  *ret = __c11_atomic_fetch_add(&refcnt->val, 1, memory_order_relaxed) + 1;
  return 1;
}

c_proto int OBJ_obj2nid(const ASN1_OBJECT * o);

c_fwd struct stack_st_X509_REVOKED;

c_pp "__attribute__((unused))"
c_fn static inline const OPENSSL_STACK * ossl_check_const_X509_REVOKED_sk_type(const struct stack_st_X509_REVOKED * sk) {
  return (const OPENSSL_STACK *)sk;
}

c_pp "__attribute__((unused))"
c_fn static inline OPENSSL_STACK * ossl_check_X509_REVOKED_sk_type(struct stack_st_X509_REVOKED * sk) {
  return (OPENSSL_STACK *)sk;
}

c_struct X509_algor_st {
  ASN1_OBJECT * algorithm;
  ASN1_TYPE * parameter;
};

c_fwd struct stack_st_X509_NAME_ENTRY;

c_fwd struct stack_st_X509_EXTENSION;

c_fwd struct X509_crl_info_st;

c_typedef struct X509_crl_info_st X509_CRL_INFO;

c_proto int X509_NAME_set(X509_NAME * * xn, const X509_NAME * name);

c_proto extern int i2d_X509_CRL_INFO(const X509_CRL_INFO * a, unsigned char * * out);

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

c_struct AUTHORITY_KEYID_st {
  ASN1_OCTET_STRING * keyid;
  GENERAL_NAMES * issuer;
  ASN1_INTEGER * serial;
};

c_struct ISSUING_DIST_POINT_st {
  DIST_POINT_NAME * distpoint;
  int onlyuser;
  int onlyCA;
  ASN1_BIT_STRING * onlysomereasons;
  int indirectCRL;
  int onlyattr;
};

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

c_struct x509_revoked_st {
  ASN1_INTEGER serialNumber;
  ASN1_TIME * revocationDate;
  struct stack_st_X509_EXTENSION * extensions;
  struct stack_st_GENERAL_NAME * issuer;
  int reason;
  int sequence;
};

c_proto int ossl_x509_set1_time(int * modified, ASN1_TIME * * ptm, const ASN1_TIME * tm);

c_fn int X509_CRL_set_version(X509_CRL * x, long version) {
  if (x == ((void *)0))
    return 0;
  if (x->crl.version == ((void *)0)) {
    if ((x->crl.version = ASN1_INTEGER_new()) == ((void *)0))
      return 0;
  }
  if (!ASN1_INTEGER_set(x->crl.version, version))
    return 0;
  x->crl.enc.modified = 1;
  return 1;
}

c_fn int X509_CRL_set_issuer_name(X509_CRL * x, const X509_NAME * name) {
  if (x == ((void *)0))
    return 0;
  if (!X509_NAME_set(&x->crl.issuer, name))
    return 0;
  x->crl.enc.modified = 1;
  return 1;
}

c_fn int X509_CRL_set1_lastUpdate(X509_CRL * x, const ASN1_TIME * tm) {
  if (x == ((void *)0) || tm == ((void *)0))
    return 0;
  return ossl_x509_set1_time(&x->crl.enc.modified, &x->crl.lastUpdate, tm);
}

c_fn int X509_CRL_set1_nextUpdate(X509_CRL * x, const ASN1_TIME * tm) {
  if (x == ((void *)0))
    return 0;
  return ossl_x509_set1_time(&x->crl.enc.modified, &x->crl.nextUpdate, tm);
}

c_fn int X509_CRL_sort(X509_CRL * c) {
  int i;
  X509_REVOKED * r;
  OPENSSL_sk_sort(ossl_check_X509_REVOKED_sk_type(c->crl.revoked));
  for (i = 0; i < OPENSSL_sk_num(ossl_check_const_X509_REVOKED_sk_type(c->crl.revoked)); i++) {
    r = ((X509_REVOKED *)OPENSSL_sk_value(ossl_check_const_X509_REVOKED_sk_type(c->crl.revoked), (i)));
    r->sequence = i;
  }
  c->crl.enc.modified = 1;
  return 1;
}

c_fn int X509_CRL_up_ref(X509_CRL * crl) {
  int i;
  if (!CRYPTO_UP_REF(&crl->references, &i))
    return 0;
  ((void)0);
  ;
  ;
  return i > 1;
}

c_fn long X509_CRL_get_version(const X509_CRL * crl) {
  return ASN1_INTEGER_get(crl->crl.version);
}

c_fn const ASN1_TIME * X509_CRL_get0_lastUpdate(const X509_CRL * crl) {
  return crl->crl.lastUpdate;
}

c_fn const ASN1_TIME * X509_CRL_get0_nextUpdate(const X509_CRL * crl) {
  return crl->crl.nextUpdate;
}

c_fn ASN1_TIME * X509_CRL_get_lastUpdate(X509_CRL * crl) {
  return crl->crl.lastUpdate;
}

c_fn ASN1_TIME * X509_CRL_get_nextUpdate(X509_CRL * crl) {
  return crl->crl.nextUpdate;
}

c_fn const X509_NAME * X509_CRL_get_issuer(const X509_CRL * crl) {
  return crl->crl.issuer;
}

c_fn const struct stack_st_X509_EXTENSION * X509_CRL_get0_extensions(const X509_CRL * crl) {
  return crl->crl.extensions;
}

c_fn struct stack_st_X509_REVOKED * X509_CRL_get_REVOKED(const X509_CRL * crl) {
  return crl->crl.revoked;
}

c_fn const X509_ALGOR * X509_CRL_get0_tbs_sigalg(const X509_CRL * crl) {
  return &crl->crl.sig_alg;
}

c_fn void X509_CRL_get0_signature(const X509_CRL * crl, const ASN1_BIT_STRING * * psig, const X509_ALGOR * * palg) {
  if (psig != ((void *)0))
    *psig = &crl->signature;
  if (palg != ((void *)0))
    *palg = &crl->sig_alg;
}

c_fn int X509_CRL_get_signature_nid(const X509_CRL * crl) {
  return OBJ_obj2nid(crl->sig_alg.algorithm);
}

c_fn const ASN1_TIME * X509_REVOKED_get0_revocationDate(const X509_REVOKED * x) {
  return x->revocationDate;
}

c_fn int X509_REVOKED_set_revocationDate(X509_REVOKED * x, ASN1_TIME * tm) {
  if (x == ((void *)0) || tm == ((void *)0))
    return 0;
  return ossl_x509_set1_time(((void *)0), &x->revocationDate, tm);
}

c_fn const ASN1_INTEGER * X509_REVOKED_get0_serialNumber(const X509_REVOKED * x) {
  return &x->serialNumber;
}

c_fn int X509_REVOKED_set_serialNumber(X509_REVOKED * x, ASN1_INTEGER * serial) {
  ASN1_INTEGER * in;
  if (x == ((void *)0))
    return 0;
  in = &x->serialNumber;
  if (in != serial)
    return ASN1_STRING_copy(in, serial);
  return 1;
}

c_fn const struct stack_st_X509_EXTENSION * X509_REVOKED_get0_extensions(const X509_REVOKED * r) {
  return r->extensions;
}

c_fn int i2d_re_X509_CRL_tbs(X509_CRL * crl, unsigned char * * pp) {
  crl->crl.enc.modified = 1;
  return i2d_X509_CRL_INFO(&crl->crl, pp);
}

c_tu_end sourceTU

end OpenSSL.CryptoX509.X509cset
