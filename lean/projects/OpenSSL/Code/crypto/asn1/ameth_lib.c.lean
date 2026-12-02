import C99.DSL

set_option maxRecDepth 2000000
set_option maxHeartbeats 0

namespace OpenSSL.CryptoAsn1.AmethLib

open C99

c_tu_begin sourceTU "crypto/asn1/ameth_lib.c"


c_typedef unsigned long size_t;

c_pp "extern unsigned long strlen(const char *) __attribute__((nothrow, pure, nonnull(1)));"
c_proto extern unsigned long strlen(const char * __s);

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

c_fwd struct ASN1_ITEM_st;

c_typedef struct ASN1_ITEM_st ASN1_ITEM;

c_fwd struct asn1_pctx_st;

c_typedef struct asn1_pctx_st ASN1_PCTX;

c_fwd struct bio_st;

c_typedef struct bio_st BIO;

c_fwd struct evp_md_ctx_st;

c_typedef struct evp_md_ctx_st EVP_MD_CTX;

c_fwd struct evp_pkey_st;

c_typedef struct evp_pkey_st EVP_PKEY;

c_fwd struct evp_pkey_asn1_method_st;

c_typedef struct evp_pkey_asn1_method_st EVP_PKEY_ASN1_METHOD;

c_fwd struct evp_keymgmt_st;

c_typedef struct evp_keymgmt_st EVP_KEYMGMT;

c_fwd struct dh_st;

c_fwd struct dsa_st;

c_fwd struct rsa_st;

c_fwd struct ec_key_st;

c_fwd struct X509_algor_st;

c_typedef struct X509_algor_st X509_ALGOR;

c_fwd struct X509_pubkey_st;

c_typedef struct X509_pubkey_st X509_PUBKEY;

c_fwd struct x509_sig_info_st;

c_typedef struct x509_sig_info_st X509_SIG_INFO;

c_fwd struct pkcs8_priv_key_info_st;

c_typedef struct pkcs8_priv_key_info_st PKCS8_PRIV_KEY_INFO;

c_fwd struct crypto_ex_data_st;

c_typedef struct crypto_ex_data_st CRYPTO_EX_DATA;

c_fwd struct ossl_lib_ctx_st;

c_typedef struct ossl_lib_ctx_st OSSL_LIB_CTX;

c_fwd struct ossl_param_st;

c_typedef struct ossl_param_st OSSL_PARAM;

c_struct ossl_param_st {
  const char * key;
  unsigned int data_type;
  void * data;
  size_t data_size;
  size_t return_size;
};

c_typedef_fn int OSSL_CALLBACK(const OSSL_PARAM *, void *);

c_typedef void CRYPTO_RWLOCK;

c_proto int OPENSSL_strncasecmp(const char * s1, const char * s2, size_t n);

c_fwd struct stack_st_void;

c_struct crypto_ex_data_st {
  OSSL_LIB_CTX * ctx;
  struct stack_st_void * sk;
};

c_fwd struct stack_st_void;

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

c_typedef_fn int OSSL_FUNC_keymgmt_import_fn(void *, int, const OSSL_PARAM *);

c_proto const void * OBJ_bsearch_(const void * key, const void * base, int num, int size, int (*cmp)(const void *, const void *));

c_struct X509_algor_st {
  ASN1_OBJECT * algorithm;
  ASN1_TYPE * parameter;
};

c_fwd struct stack_st_X509_ATTRIBUTE;

c_struct asn1_string_st {
  int length;
  int type;
  unsigned char * data;
  long flags;
};

c_struct evp_pkey_asn1_method_st {
  int pkey_id;
  int pkey_base_id;
  unsigned long pkey_flags;
  char * pem_str;
  char * info;
  int (*pub_decode)(EVP_PKEY *, const X509_PUBKEY *);
  int (*pub_encode)(X509_PUBKEY *, const EVP_PKEY *);
  int (*pub_cmp)(const EVP_PKEY *, const EVP_PKEY *);
  int (*pub_print)(BIO *, const EVP_PKEY *, int, ASN1_PCTX *);
  int (*priv_decode)(EVP_PKEY *, const PKCS8_PRIV_KEY_INFO *);
  int (*priv_encode)(PKCS8_PRIV_KEY_INFO *, const EVP_PKEY *);
  int (*priv_print)(BIO *, const EVP_PKEY *, int, ASN1_PCTX *);
  int (*pkey_size)(const EVP_PKEY *);
  int (*pkey_bits)(const EVP_PKEY *);
  int (*pkey_security_bits)(const EVP_PKEY *);
  int (*param_decode)(EVP_PKEY *, const unsigned char * *, int);
  int (*param_encode)(const EVP_PKEY *, unsigned char * *);
  int (*param_missing)(const EVP_PKEY *);
  int (*param_copy)(EVP_PKEY *, const EVP_PKEY *);
  int (*param_cmp)(const EVP_PKEY *, const EVP_PKEY *);
  int (*param_print)(BIO *, const EVP_PKEY *, int, ASN1_PCTX *);
  int (*sig_print)(BIO *, const X509_ALGOR *, const ASN1_STRING *, int, ASN1_PCTX *);
  void (*pkey_free)(EVP_PKEY *);
  int (*pkey_ctrl)(EVP_PKEY *, int, long, void *);
  int (*old_priv_decode)(EVP_PKEY *, const unsigned char * *, int);
  int (*old_priv_encode)(const EVP_PKEY *, unsigned char * *);
  int (*item_verify)(EVP_MD_CTX *, const ASN1_ITEM *, const void *, const X509_ALGOR *, const ASN1_BIT_STRING *, EVP_PKEY *);
  int (*item_sign)(EVP_MD_CTX *, const ASN1_ITEM *, const void *, X509_ALGOR *, X509_ALGOR *, ASN1_BIT_STRING *);
  int (*siginf_set)(X509_SIG_INFO *, const X509_ALGOR *, const ASN1_STRING *);
  int (*pkey_check)(const EVP_PKEY *);
  int (*pkey_public_check)(const EVP_PKEY *);
  int (*pkey_param_check)(const EVP_PKEY *);
  int (*set_priv_key)(EVP_PKEY *, const unsigned char *, size_t);
  int (*set_pub_key)(EVP_PKEY *, const unsigned char *, size_t);
  int (*get_priv_key)(const EVP_PKEY *, unsigned char *, size_t *);
  int (*get_pub_key)(const EVP_PKEY *, unsigned char *, size_t *);
  size_t (*dirty_cnt)(const EVP_PKEY *);
  int (*export_to)(const EVP_PKEY *, void *, OSSL_FUNC_keymgmt_import_fn *, OSSL_LIB_CTX *, const char *);
  OSSL_CALLBACK * import_from;
  int (*copy)(EVP_PKEY *, EVP_PKEY *);
  int (*priv_decode_ex)(EVP_PKEY *, const PKCS8_PRIV_KEY_INFO *, OSSL_LIB_CTX *, const char *);
};

c_global extern const EVP_PKEY_ASN1_METHOD ossl_dh_asn1_meth;

c_global extern const EVP_PKEY_ASN1_METHOD ossl_dhx_asn1_meth;

c_global extern const EVP_PKEY_ASN1_METHOD ossl_dsa_asn1_meths[4];

c_global extern const EVP_PKEY_ASN1_METHOD ossl_eckey_asn1_meth;

c_global extern const EVP_PKEY_ASN1_METHOD ossl_ecx25519_asn1_meth;

c_global extern const EVP_PKEY_ASN1_METHOD ossl_ecx448_asn1_meth;

c_global extern const EVP_PKEY_ASN1_METHOD ossl_ed25519_asn1_meth;

c_global extern const EVP_PKEY_ASN1_METHOD ossl_ed448_asn1_meth;

c_global extern const EVP_PKEY_ASN1_METHOD ossl_sm2_asn1_meth;

c_global extern const EVP_PKEY_ASN1_METHOD ossl_rsa_asn1_meths[2];

c_global extern const EVP_PKEY_ASN1_METHOD ossl_rsa_pss_asn1_meth;

c_struct asn1_object_st {
  const char * sn;
  const char * ln;
  int nid;
  int length;
  const unsigned char * data;
  int flags;
};

c_struct asn1_pctx_st {
  unsigned long flags;
  unsigned long nm_flags;
  unsigned long cert_flags;
  unsigned long oid_flags;
  unsigned long str_flags;
};

c_typedef struct {
  _Atomic(int) val;
} CRYPTO_REF_COUNT;

c_fwd struct ecx_key_st;

c_typedef struct ecx_key_st ECX_KEY;

c_typedef enum { ECX_KEY_TYPE_X25519, ECX_KEY_TYPE_X448, ECX_KEY_TYPE_ED25519, ECX_KEY_TYPE_ED448 } ECX_KEY_TYPE;

c_struct ecx_key_st {
  OSSL_LIB_CTX * libctx;
  char * propq;
  unsigned int haspubkey : 1;
  unsigned char pubkey[57];
  unsigned char * privkey;
  size_t keylen;
  ECX_KEY_TYPE type;
  CRYPTO_REF_COUNT references;
};

c_fwd struct stack_st_OP_CACHE_ELEM;

c_union legacy_pkey_st {
  void * ptr;
  struct rsa_st * rsa;
  struct dsa_st * dsa;
  struct dh_st * dh;
  struct ec_key_st * ec;
  ECX_KEY * ecx;
};

c_struct evp_pkey_st {
  int type;
  int save_type;
  const EVP_PKEY_ASN1_METHOD * ameth;
  union legacy_pkey_st pkey;
  union legacy_pkey_st legacy_cache_pkey;
  CRYPTO_REF_COUNT references;
  CRYPTO_RWLOCK * lock;
  struct stack_st_X509_ATTRIBUTE * attributes;
  int save_parameters;
  CRYPTO_EX_DATA ex_data;
  EVP_KEYMGMT * keymgmt;
  void * keydata;
  size_t dirty_cnt;
  struct stack_st_OP_CACHE_ELEM * operation_cache;
  size_t dirty_cnt_copy;
  struct {
    int bits;
    int security_bits;
    int security_category;
    int size;
  } cache;
};

c_proto int evp_pkey_asn1_get_count(void);

c_proto const EVP_PKEY_ASN1_METHOD * evp_pkey_asn1_get0(int idx);

c_global static const EVP_PKEY_ASN1_METHOD *const standard_methods[15] = {
  &ossl_rsa_asn1_meths[0], &ossl_rsa_asn1_meths[1], &ossl_dh_asn1_meth, &ossl_dsa_asn1_meths[0], &ossl_dsa_asn1_meths[1], &ossl_dsa_asn1_meths[2], &ossl_dsa_asn1_meths[3], &ossl_eckey_asn1_meth,
  &ossl_rsa_pss_asn1_meth, &ossl_dhx_asn1_meth, &ossl_ecx25519_asn1_meth, &ossl_ecx448_asn1_meth, &ossl_ed25519_asn1_meth, &ossl_ed448_asn1_meth, &ossl_sm2_asn1_meth
};

c_typedef_fn int sk_cmp_fn_type(const char *const *, const char *const *);

c_proto static int ameth_cmp_BSEARCH_CMP_FN(const void * arg0, const void * arg1);

c_proto static int ameth_cmp(const EVP_PKEY_ASN1_METHOD *const * arg0, const EVP_PKEY_ASN1_METHOD *const * arg1);

c_proto static const EVP_PKEY_ASN1_METHOD * * OBJ_bsearch_ameth(const EVP_PKEY_ASN1_METHOD * * key, const EVP_PKEY_ASN1_METHOD *const * base, int num);

c_fn static int ameth_cmp(const EVP_PKEY_ASN1_METHOD *const * a, const EVP_PKEY_ASN1_METHOD *const * b) {
  return ((*a)->pkey_id - (*b)->pkey_id);
}

c_fn static int ameth_cmp_BSEARCH_CMP_FN(const void * a_, const void * b_) {
  const EVP_PKEY_ASN1_METHOD *const * a = a_;
  const EVP_PKEY_ASN1_METHOD *const * b = b_;
  return ameth_cmp(a, b);
}

c_fn static const EVP_PKEY_ASN1_METHOD * * OBJ_bsearch_ameth(const EVP_PKEY_ASN1_METHOD * * key, const EVP_PKEY_ASN1_METHOD *const * base, int num) {
  return (const EVP_PKEY_ASN1_METHOD * *)OBJ_bsearch_(key, base, num, (sizeof(const EVP_PKEY_ASN1_METHOD *)), ameth_cmp_BSEARCH_CMP_FN);
}

c_proto extern void dummy_prototype(void);

c_fn int evp_pkey_asn1_get_count(void) {
  int num = ((sizeof((standard_methods))) / (sizeof(((standard_methods)[0]))));
  return num;
}

c_fn const EVP_PKEY_ASN1_METHOD * evp_pkey_asn1_get0(int idx) {
  int num = ((sizeof((standard_methods))) / (sizeof(((standard_methods)[0]))));
  if (idx < 0 || idx >= num)
    return ((void *)0);
  return standard_methods[idx];
}

c_fn static const EVP_PKEY_ASN1_METHOD * pkey_asn1_find(int type) {
  EVP_PKEY_ASN1_METHOD tmp;
  const EVP_PKEY_ASN1_METHOD * t = &tmp;
  const EVP_PKEY_ASN1_METHOD * * ret;
  tmp.pkey_id = type;
  ret = OBJ_bsearch_ameth(&t, standard_methods, ((sizeof((standard_methods))) / (sizeof(((standard_methods)[0])))));
  if (ret == ((void *)0) || *ret == ((void *)0))
    return ((void *)0);
  return *ret;
}

c_fn const EVP_PKEY_ASN1_METHOD * evp_pkey_asn1_find(int type) {
  const EVP_PKEY_ASN1_METHOD * t;
  for (; ; ) {
    t = pkey_asn1_find(type);
    if (!t || !(t->pkey_flags & 1))
      break;
    type = t->pkey_base_id;
  }
  return t;
}

c_fn const EVP_PKEY_ASN1_METHOD * evp_pkey_asn1_find_str(const char * str, int len) {
  int i;
  const EVP_PKEY_ASN1_METHOD * ameth = ((void *)0);
  if (len == -1)
    len = (int)strlen(str);
  for (i = evp_pkey_asn1_get_count(); i.- > 0; ) {
    ameth = evp_pkey_asn1_get0(i);
    if (ameth->pkey_flags & 1)
      continue;
    if ((int)strlen(ameth->pem_str) == len && OPENSSL_strncasecmp(ameth->pem_str, str, len) == 0)
      return ameth;
  }
  return ((void *)0);
}

c_fn int evp_pkey_asn1_get0_info(int * ppkey_id, int * ppkey_base_id, int * ppkey_flags, const char * * pinfo, const char * * ppem_str, const EVP_PKEY_ASN1_METHOD * ameth) {
  if (!ameth)
    return 0;
  if (ppkey_id)
    *ppkey_id = ameth->pkey_id;
  if (ppkey_base_id)
    *ppkey_base_id = ameth->pkey_base_id;
  if (ppkey_flags)
    *ppkey_flags = ameth->pkey_flags;
  if (pinfo)
    *pinfo = ameth->info;
  if (ppem_str)
    *ppem_str = ameth->pem_str;
  return 1;
}

c_fn const EVP_PKEY_ASN1_METHOD * evp_pkey_get0_asn1(const EVP_PKEY * pkey) {
  return pkey->ameth;
}

c_tu_end sourceTU

end OpenSSL.CryptoAsn1.AmethLib
