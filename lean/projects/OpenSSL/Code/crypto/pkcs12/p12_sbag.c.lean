import C99.DSL

set_option maxRecDepth 2000000
set_option maxHeartbeats 0

namespace OpenSSL.CryptoPkcs12.P12Sbag

open C99

c_tu_begin sourceTU "crypto/pkcs12/p12_sbag.c"


c_typedef unsigned long size_t;

c_typedef unsigned int __uint32_t;

c_typedef unsigned long __uint64_t;

c_typedef __uint32_t uint32_t;

c_typedef __uint64_t uint64_t;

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

c_fwd struct evp_cipher_st;

c_typedef struct evp_cipher_st EVP_CIPHER;

c_fwd struct evp_skey_st;

c_typedef struct evp_skey_st EVP_SKEY;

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

c_fwd struct pkcs8_priv_key_info_st;

c_typedef struct pkcs8_priv_key_info_st PKCS8_PRIV_KEY_INFO;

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

c_fwd struct ossl_param_st;

c_typedef struct ossl_param_st OSSL_PARAM;

c_fwd struct ossl_param_bld_st;

c_typedef struct ossl_param_bld_st OSSL_PARAM_BLD;

c_struct ossl_param_st {
  const char * key;
  unsigned int data_type;
  void * data;
  size_t data_size;
  size_t return_size;
};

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

c_proto extern ASN1_TYPE * ASN1_TYPE_new(void);

c_proto extern int i2d_ASN1_TYPE(const ASN1_TYPE * a, unsigned char * * out);

c_proto void ASN1_TYPE_set(ASN1_TYPE * a, int type, void * value);

c_fwd struct stack_st_ASN1_OBJECT;

c_proto extern int i2d_ASN1_OBJECT(const ASN1_OBJECT * a, unsigned char * * out);

c_proto extern ASN1_OCTET_STRING * ASN1_OCTET_STRING_new(void);

c_proto extern void ASN1_OCTET_STRING_free(ASN1_OCTET_STRING * a);

c_proto int ASN1_OCTET_STRING_set(ASN1_OCTET_STRING * str, const unsigned char * data, int len);

c_proto void * ASN1_item_unpack(const ASN1_STRING * oct, const ASN1_ITEM * it);

c_proto void * ASN1_item_unpack_ex(const ASN1_STRING * oct, const ASN1_ITEM * it, OSSL_LIB_CTX * libctx, const char * propq);

c_proto void ERR_new(void);

c_proto void ERR_set_debug(const char * file, int line, const char * func);

c_proto void ERR_set_error(int lib, int reason, const char * fmt, ...);

c_proto int ERR_set_mark(void);

c_proto int ERR_pop_to_mark(void);

c_proto void OSSL_PARAM_clear_free(OSSL_PARAM * p);

c_proto ASN1_OBJECT * OBJ_nid2obj(int n);

c_proto const char * OBJ_nid2sn(int n);

c_proto int OBJ_obj2nid(const ASN1_OBJECT * o);

c_proto EVP_CIPHER * EVP_CIPHER_fetch(OSSL_LIB_CTX * ctx, const char * algorithm, const char * properties);

c_proto void EVP_CIPHER_free(EVP_CIPHER * cipher);

c_proto EVP_SKEY * EVP_SKEY_import(OSSL_LIB_CTX * libctx, const char * skeymgmtname, const char * propquery, int selection, const OSSL_PARAM * params);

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

c_fwd struct X509_sig_st;

c_typedef struct X509_sig_st X509_SIG;

c_fwd struct stack_st_X509_NAME_ENTRY;

c_fwd struct stack_st_X509_EXTENSION;

c_fwd struct stack_st_X509_ATTRIBUTE;

c_fwd struct x509_cert_aux_st;

c_typedef struct x509_cert_aux_st X509_CERT_AUX;

c_fwd struct x509_cinf_st;

c_typedef struct x509_cinf_st X509_CINF;

c_fwd struct X509_crl_info_st;

c_typedef struct X509_crl_info_st X509_CRL_INFO;

c_proto extern void X509_SIG_free(X509_SIG * a);

c_proto extern const ASN1_ITEM * X509_it(void);

c_proto extern void X509_CRL_free(X509_CRL * a);

c_proto extern const ASN1_ITEM * X509_CRL_it(void);

c_proto int PKCS8_pkey_get0(const ASN1_OBJECT * * ppkalg, const unsigned char * * pk, int * ppklen, const X509_ALGOR * * pa, const PKCS8_PRIV_KEY_INFO * p8);

c_proto const struct stack_st_X509_ATTRIBUTE * PKCS8_pkey_get0_attrs(const PKCS8_PRIV_KEY_INFO * p8);

c_fwd struct PKCS12_SAFEBAG_st;

c_typedef struct PKCS12_SAFEBAG_st PKCS12_SAFEBAG;

c_fwd struct stack_st_PKCS12_SAFEBAG;

c_fwd struct pkcs12_bag_st;

c_typedef struct pkcs12_bag_st PKCS12_BAGS;

c_proto int PKCS12_SAFEBAG_get_nid(const PKCS12_SAFEBAG * bag);

c_proto int PKCS12_SAFEBAG_get_bag_nid(const PKCS12_SAFEBAG * bag);

c_proto PKCS12_SAFEBAG * PKCS12_SAFEBAG_create0_pkcs8(X509_SIG * p8);

c_proto PKCS12_SAFEBAG * PKCS12_SAFEBAG_create_pkcs8_encrypt_ex(int pbe_nid, const char * pass, int passlen, unsigned char * salt, int saltlen, int iter, PKCS8_PRIV_KEY_INFO * p8inf, OSSL_LIB_CTX * ctx, const char * propq);

c_proto PKCS12_SAFEBAG * PKCS12_item_pack_safebag(void * obj, const ASN1_ITEM * it, int nid1, int nid2);

c_proto X509_SIG * PKCS8_encrypt_ex(int pbe_nid, const EVP_CIPHER * cipher, const char * pass, int passlen, unsigned char * salt, int saltlen, int iter, PKCS8_PRIV_KEY_INFO * p8, OSSL_LIB_CTX * ctx, const char * propq);

c_proto const ASN1_TYPE * PKCS12_get_attr_gen(const struct stack_st_X509_ATTRIBUTE * attrs, int attr_nid);

c_proto extern PKCS12_SAFEBAG * PKCS12_SAFEBAG_new(void);

c_proto extern PKCS12_BAGS * PKCS12_BAGS_new(void);

c_proto extern void PKCS12_BAGS_free(PKCS12_BAGS * a);

c_global extern const char *const OSSL_SKEY_PARAM_algorithm_oid;

c_global extern const char *const OSSL_SKEY_PARAM_algorithm_params;

c_global extern const char *const OSSL_SKEY_PARAM_raw_bytes;

c_proto OSSL_PARAM_BLD * OSSL_PARAM_BLD_new(void);

c_proto OSSL_PARAM * OSSL_PARAM_BLD_to_param(OSSL_PARAM_BLD * bld);

c_proto void OSSL_PARAM_BLD_free(OSSL_PARAM_BLD * bld);

c_proto int OSSL_PARAM_BLD_push_utf8_string(OSSL_PARAM_BLD * bld, const char * key, const char * buf, size_t bsize);

c_proto int OSSL_PARAM_BLD_push_octet_string(OSSL_PARAM_BLD * bld, const char * key, const void * buf, size_t bsize);

c_struct PKCS12_SAFEBAG_st {
  ASN1_OBJECT * type;
  union {
    struct pkcs12_bag_st * bag;
    struct pkcs8_priv_key_info_st * keybag;
    X509_SIG * shkeybag;
    struct stack_st_PKCS12_SAFEBAG * safes;
    ASN1_TYPE * other;
  } value;
  struct stack_st_X509_ATTRIBUTE * attrib;
};

c_struct pkcs12_bag_st {
  ASN1_OBJECT * type;
  union {
    ASN1_OCTET_STRING * x509cert;
    ASN1_OCTET_STRING * x509crl;
    ASN1_OCTET_STRING * octet;
    ASN1_IA5STRING * sdsicert;
    ASN1_TYPE * other;
  } value;
};

c_typedef struct {
  _Atomic(int) val;
} CRYPTO_REF_COUNT;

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

c_struct pkcs8_priv_key_info_st {
  ASN1_INTEGER * version;
  X509_ALGOR * pkeyalg;
  ASN1_OCTET_STRING * pkey;
  struct stack_st_X509_ATTRIBUTE * attributes;
  ASN1_OCTET_STRING * kpub;
};

c_struct X509_sig_st {
  X509_ALGOR * algor;
  ASN1_OCTET_STRING * digest;
};

c_proto int ossl_x509_crl_set0_libctx(X509_CRL * x, OSSL_LIB_CTX * libctx, const char * propq);

c_fn const ASN1_TYPE * PKCS12_get_attr(const PKCS12_SAFEBAG * bag, int attr_nid) {
  return PKCS12_get_attr_gen(bag->attrib, attr_nid);
}

c_fn const ASN1_TYPE * PKCS12_SAFEBAG_get0_attr(const PKCS12_SAFEBAG * bag, int attr_nid) {
  return PKCS12_get_attr_gen(bag->attrib, attr_nid);
}

c_fn const ASN1_TYPE * PKCS8_get_attr(PKCS8_PRIV_KEY_INFO * p8, int attr_nid) {
  return PKCS12_get_attr_gen(PKCS8_pkey_get0_attrs(p8), attr_nid);
}

c_fn const PKCS8_PRIV_KEY_INFO * PKCS12_SAFEBAG_get0_p8inf(const PKCS12_SAFEBAG * bag) {
  if (PKCS12_SAFEBAG_get_nid(bag) != 150)
    return ((void *)0);
  return bag->value.keybag;
}

c_fn const X509_SIG * PKCS12_SAFEBAG_get0_pkcs8(const PKCS12_SAFEBAG * bag) {
  if (OBJ_obj2nid(bag->type) != 151)
    return ((void *)0);
  return bag->value.shkeybag;
}

c_fn const struct stack_st_PKCS12_SAFEBAG * PKCS12_SAFEBAG_get0_safes(const PKCS12_SAFEBAG * bag) {
  if (OBJ_obj2nid(bag->type) != 155)
    return ((void *)0);
  return bag->value.safes;
}

c_fn const ASN1_OBJECT * PKCS12_SAFEBAG_get0_type(const PKCS12_SAFEBAG * bag) {
  return bag->type;
}

c_fn int PKCS12_SAFEBAG_get_nid(const PKCS12_SAFEBAG * bag) {
  return OBJ_obj2nid(bag->type);
}

c_fn int PKCS12_SAFEBAG_get_bag_nid(const PKCS12_SAFEBAG * bag) {
  int btype = PKCS12_SAFEBAG_get_nid(bag);
  if ((btype != 152 && btype != 153 && btype != 154) || bag->value.bag == ((void *)0))
    return -1;
  return OBJ_obj2nid(bag->value.bag->type);
}

c_fn const ASN1_OBJECT * PKCS12_SAFEBAG_get0_bag_type(const PKCS12_SAFEBAG * bag) {
  int btype = PKCS12_SAFEBAG_get_nid(bag);
  if ((btype != 152 && btype != 153 && btype != 154) || bag->value.bag == ((void *)0))
    return ((void *)0);
  return bag->value.bag->type;
}

c_fn const ASN1_TYPE * PKCS12_SAFEBAG_get0_bag_obj(const PKCS12_SAFEBAG * bag) {
  int vtype = PKCS12_SAFEBAG_get_bag_nid(bag);
  if (vtype == -1 || vtype == 158 || vtype == 160 || vtype == 159)
    return ((void *)0);
  return bag->value.bag->value.other;
}

c_fn X509 * PKCS12_SAFEBAG_get1_cert(const PKCS12_SAFEBAG * bag) {
  if (PKCS12_SAFEBAG_get_nid(bag) != 152 || bag->value.bag == ((void *)0))
    return ((void *)0);
  if (OBJ_obj2nid(bag->value.bag->type) != 158)
    return ((void *)0);
  return ASN1_item_unpack(bag->value.bag->value.octet, (X509_it()));
}

c_fn X509_CRL * PKCS12_SAFEBAG_get1_crl(const PKCS12_SAFEBAG * bag) {
  if (PKCS12_SAFEBAG_get_nid(bag) != 153 || bag->value.bag == ((void *)0))
    return ((void *)0);
  if (OBJ_obj2nid(bag->value.bag->type) != 160)
    return ((void *)0);
  return ASN1_item_unpack(bag->value.bag->value.octet, (X509_CRL_it()));
}

c_fn X509 * PKCS12_SAFEBAG_get1_cert_ex(const PKCS12_SAFEBAG * bag, OSSL_LIB_CTX * libctx, const char * propq) {
  if (PKCS12_SAFEBAG_get_nid(bag) != 152 || bag->value.bag == ((void *)0))
    return ((void *)0);
  if (OBJ_obj2nid(bag->value.bag->type) != 158)
    return ((void *)0);
  return ASN1_item_unpack_ex(bag->value.bag->value.octet, (X509_it()), libctx, propq);
}

c_fn X509_CRL * PKCS12_SAFEBAG_get1_crl_ex(const PKCS12_SAFEBAG * bag, OSSL_LIB_CTX * libctx, const char * propq) {
  X509_CRL * ret = ((void *)0);
  if (PKCS12_SAFEBAG_get_nid(bag) != 153 || bag->value.bag == ((void *)0))
    return ((void *)0);
  if (OBJ_obj2nid(bag->value.bag->type) != 160)
    return ((void *)0);
  ret = ASN1_item_unpack_ex(bag->value.bag->value.octet, (X509_CRL_it()), libctx, propq);
  if (!ossl_x509_crl_set0_libctx(ret, libctx, propq)) {
    X509_CRL_free(ret);
    return ((void *)0);
  }
  return ret;
}

c_fn EVP_SKEY * PKCS8_PRIV_KEY_INFO_get1_skey(const PKCS8_PRIV_KEY_INFO * p8inf, OSSL_LIB_CTX * libctx, const char * propq, const OSSL_PARAM * extra_params, int strict) {
  const ASN1_OBJECT * algoid = ((void *)0);
  const X509_ALGOR * algor = ((void *)0);
  const unsigned char * raw_key = ((void *)0);
  int raw_key_len = 0;
  const char * skey_type = "GENERIC-SECRET";
  unsigned char * oid_der = ((void *)0);
  int oid_der_len = 0;
  unsigned char * params_der = ((void *)0);
  int params_der_len = 0;
  OSSL_PARAM_BLD * bld = ((void *)0);
  OSSL_PARAM * params = ((void *)0);
  EVP_SKEY * skey = ((void *)0);
  if (p8inf == ((void *)0))
    return ((void *)0);
  if (!PKCS8_pkey_get0(&algoid, &raw_key, &raw_key_len, &algor, p8inf) || raw_key == ((void *)0) || raw_key_len <= 0)
    return ((void *)0);
  if (algoid != ((void *)0)) {
    int nid = OBJ_obj2nid(algoid);
    switch (nid) {
    case 1504:
      if (raw_key_len != 16 && raw_key_len != 24 && raw_key_len != 32)
        return ((void *)0);
    skey_type = "AES";
    break;
    case 419:
    case 896:
    case 418:
    case 895:
      if (raw_key_len != 16)
        return ((void *)0);
    skey_type = "AES";
    break;
    case 423:
    case 899:
    case 422:
    case 898:
      if (raw_key_len != 24)
        return ((void *)0);
    skey_type = "AES";
    break;
    case 427:
    case 902:
    case 426:
    case 901:
      if (raw_key_len != 32)
        return ((void *)0);
    skey_type = "AES";
    break;
    default:
      if (strict != 0)
        return ((void *)0);
    break;
    }
  }
  bld = OSSL_PARAM_BLD_new();
  if (bld == ((void *)0))
    return ((void *)0);
  if (!OSSL_PARAM_BLD_push_octet_string(bld, OSSL_SKEY_PARAM_raw_bytes, raw_key, (size_t)raw_key_len))
    goto err;
  if (algoid != ((void *)0)) {
    oid_der_len = i2d_ASN1_OBJECT(algoid, &oid_der);
    if (oid_der_len > 0 && !OSSL_PARAM_BLD_push_octet_string(bld, OSSL_SKEY_PARAM_algorithm_oid, oid_der, (size_t)oid_der_len))
      goto err;
  }
  if (algor != ((void *)0) && algor->parameter != ((void *)0) && algor->parameter->type != -1) {
    params_der_len = i2d_ASN1_TYPE(algor->parameter, &params_der);
    if (params_der_len > 0 && !OSSL_PARAM_BLD_push_octet_string(bld, OSSL_SKEY_PARAM_algorithm_params, params_der, (size_t)params_der_len))
      goto err;
  }
  if (extra_params != ((void *)0)) {
    const OSSL_PARAM * p;
    for (p = extra_params; p->key != ((void *)0); p++) {
      switch (p->data_type) {
      case 4:
        if (!OSSL_PARAM_BLD_push_utf8_string(bld, p->key, p->data, p->data_size))
          goto err;
      break;
      case 5:
        if (!OSSL_PARAM_BLD_push_octet_string(bld, p->key, p->data, p->data_size))
          goto err;
      break;
      default:
        break;
      }
    }
  }
  params = OSSL_PARAM_BLD_to_param(bld);
  if (params == ((void *)0))
    goto err;
  skey = EVP_SKEY_import(libctx, skey_type, propq, (1 | 2), params);
  err:
  OSSL_PARAM_BLD_free(bld);
  OSSL_PARAM_clear_free(params);
  CRYPTO_free(oid_der, "crypto/pkcs12/p12_sbag.c", 270);
  CRYPTO_free(params_der, "crypto/pkcs12/p12_sbag.c", 271);
  return skey;
}

c_fn PKCS12_SAFEBAG * PKCS12_SAFEBAG_create_cert(X509 * x509) {
  return PKCS12_item_pack_safebag(x509, (X509_it()), 158, 152);
}

c_fn PKCS12_SAFEBAG * PKCS12_SAFEBAG_create_crl(X509_CRL * crl) {
  return PKCS12_item_pack_safebag(crl, (X509_CRL_it()), 160, 153);
}

c_fn PKCS12_SAFEBAG * PKCS12_SAFEBAG_create_secret(int type, int vtype, const unsigned char * value, int len) {
  PKCS12_BAGS * bag;
  PKCS12_SAFEBAG * safebag;
  if (type == 158 || type == 160 || type == 159 || OBJ_nid2obj(type) == ((void *)0)) {
    (ERR_new(), ERR_set_debug("crypto/pkcs12/p12_sbag.c", 294, __func__), ERR_set_error)((35), (112), ((void *)0));
    return ((void *)0);
  }
  if ((bag = PKCS12_BAGS_new()) == ((void *)0)) {
    (ERR_new(), ERR_set_debug("crypto/pkcs12/p12_sbag.c", 298, __func__), ERR_set_error)((35), ((13 | (2 << 18L))), ((void *)0));
    return ((void *)0);
  }
  bag->type = OBJ_nid2obj(type);
  switch (vtype) {
  case 4:
    {
      ASN1_OCTET_STRING * strtmp = ASN1_OCTET_STRING_new();
      if (strtmp == ((void *)0)) {
        (ERR_new(), ERR_set_debug("crypto/pkcs12/p12_sbag.c", 308, __func__), ERR_set_error)((35), ((13 | (2 << 18L))), ((void *)0));
        goto err;
      }
      if (!ASN1_OCTET_STRING_set(strtmp, value, len)) {
        ASN1_OCTET_STRING_free(strtmp);
        (ERR_new(), ERR_set_debug("crypto/pkcs12/p12_sbag.c", 314, __func__), ERR_set_error)((35), (102), ((void *)0));
        goto err;
      }
      bag->value.other = ASN1_TYPE_new();
      if (bag->value.other == ((void *)0)) {
        ASN1_OCTET_STRING_free(strtmp);
        (ERR_new(), ERR_set_debug("crypto/pkcs12/p12_sbag.c", 320, __func__), ERR_set_error)((35), ((13 | (2 << 18L))), ((void *)0));
        goto err;
      }
      ASN1_TYPE_set(bag->value.other, vtype, strtmp);
    }
  break;
  default:
    (ERR_new(), ERR_set_debug("crypto/pkcs12/p12_sbag.c", 327, __func__), ERR_set_error)((35), (112), ((void *)0));
  goto err;
  }
  if ((safebag = PKCS12_SAFEBAG_new()) == ((void *)0)) {
    (ERR_new(), ERR_set_debug("crypto/pkcs12/p12_sbag.c", 332, __func__), ERR_set_error)((35), ((13 | (2 << 18L))), ((void *)0));
    goto err;
  }
  safebag->value.bag = bag;
  safebag->type = OBJ_nid2obj(154);
  return safebag;
  err:
  PKCS12_BAGS_free(bag);
  return ((void *)0);
}

c_fn PKCS12_SAFEBAG * PKCS12_SAFEBAG_create0_p8inf(PKCS8_PRIV_KEY_INFO * p8) {
  PKCS12_SAFEBAG * bag = PKCS12_SAFEBAG_new();
  if (bag == ((void *)0)) {
    (ERR_new(), ERR_set_debug("crypto/pkcs12/p12_sbag.c", 351, __func__), ERR_set_error)((35), ((13 | (2 << 18L))), ((void *)0));
    return ((void *)0);
  }
  bag->type = OBJ_nid2obj(150);
  bag->value.keybag = p8;
  return bag;
}

c_fn PKCS12_SAFEBAG * PKCS12_SAFEBAG_create0_pkcs8(X509_SIG * p8) {
  PKCS12_SAFEBAG * bag = PKCS12_SAFEBAG_new();
  if (bag == ((void *)0)) {
    (ERR_new(), ERR_set_debug("crypto/pkcs12/p12_sbag.c", 367, __func__), ERR_set_error)((35), ((13 | (2 << 18L))), ((void *)0));
    return ((void *)0);
  }
  bag->type = OBJ_nid2obj(151);
  bag->value.shkeybag = p8;
  return bag;
}

c_fn PKCS12_SAFEBAG * PKCS12_SAFEBAG_create_pkcs8_encrypt_ex(int pbe_nid, const char * pass, int passlen, unsigned char * salt, int saltlen, int iter, PKCS8_PRIV_KEY_INFO * p8inf, OSSL_LIB_CTX * ctx, const char * propq) {
  PKCS12_SAFEBAG * bag = ((void *)0);
  EVP_CIPHER * pbe_ciph = ((void *)0);
  X509_SIG * p8;
  ERR_set_mark();
  pbe_ciph = EVP_CIPHER_fetch(ctx, OBJ_nid2sn(pbe_nid), propq);
  ERR_pop_to_mark();
  if (pbe_ciph != ((void *)0))
    pbe_nid = -1;
  p8 = PKCS8_encrypt_ex(pbe_nid, pbe_ciph, pass, passlen, salt, saltlen, iter, p8inf, ctx, propq);
  if (p8 == ((void *)0))
    goto err;
  bag = PKCS12_SAFEBAG_create0_pkcs8(p8);
  if (bag == ((void *)0))
    X509_SIG_free(p8);
  err:
  EVP_CIPHER_free(pbe_ciph);
  return bag;
}

c_fn PKCS12_SAFEBAG * PKCS12_SAFEBAG_create_pkcs8_encrypt(int pbe_nid, const char * pass, int passlen, unsigned char * salt, int saltlen, int iter, PKCS8_PRIV_KEY_INFO * p8inf) {
  return PKCS12_SAFEBAG_create_pkcs8_encrypt_ex(pbe_nid, pass, passlen, salt, saltlen, iter, p8inf, ((void *)0), ((void *)0));
}

c_tu_end sourceTU

end OpenSSL.CryptoPkcs12.P12Sbag
