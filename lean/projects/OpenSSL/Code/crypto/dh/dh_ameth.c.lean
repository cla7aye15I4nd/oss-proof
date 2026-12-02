import C99.DSL

set_option maxRecDepth 2000000
set_option maxHeartbeats 0

namespace OpenSSL.CryptoDh.DhAmeth

open C99

c_tu_begin sourceTU "crypto/dh/dh_ameth.c"


c_typedef unsigned long size_t;

c_typedef int __int32_t;

c_typedef __int32_t int32_t;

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

c_fwd struct bignum_st;

c_typedef struct bignum_st BIGNUM;

c_fwd struct bignum_ctx;

c_typedef struct bignum_ctx BN_CTX;

c_fwd struct bn_mont_ctx_st;

c_typedef struct bn_mont_ctx_st BN_MONT_CTX;

c_fwd struct bn_gencb_st;

c_typedef struct bn_gencb_st BN_GENCB;

c_fwd struct evp_md_ctx_st;

c_typedef struct evp_md_ctx_st EVP_MD_CTX;

c_fwd struct evp_pkey_st;

c_typedef struct evp_pkey_st EVP_PKEY;

c_fwd struct evp_pkey_asn1_method_st;

c_typedef struct evp_pkey_asn1_method_st EVP_PKEY_ASN1_METHOD;

c_fwd struct evp_pkey_ctx_st;

c_typedef struct evp_pkey_ctx_st EVP_PKEY_CTX;

c_fwd struct evp_keymgmt_st;

c_typedef struct evp_keymgmt_st EVP_KEYMGMT;

c_fwd struct evp_keyexch_st;

c_typedef struct evp_keyexch_st EVP_KEYEXCH;

c_fwd struct evp_signature_st;

c_typedef struct evp_signature_st EVP_SIGNATURE;

c_fwd struct evp_asym_cipher_st;

c_typedef struct evp_asym_cipher_st EVP_ASYM_CIPHER;

c_fwd struct evp_kem_st;

c_typedef struct evp_kem_st EVP_KEM;

c_fwd struct dh_st;

c_typedef struct dh_st DH;

c_fwd struct dh_method;

c_typedef struct dh_method DH_METHOD;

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

c_fwd struct ossl_param_bld_st;

c_typedef struct ossl_param_bld_st OSSL_PARAM_BLD;

c_struct ossl_param_st {
  const char * key;
  unsigned int data_type;
  void * data;
  size_t data_size;
  size_t return_size;
};

c_typedef_fn int OSSL_CALLBACK(const OSSL_PARAM *, void *);

c_typedef void CRYPTO_RWLOCK;

c_fwd struct stack_st_void;

c_struct crypto_ex_data_st {
  OSSL_LIB_CTX * ctx;
  struct stack_st_void * sk;
};

c_fwd struct stack_st_void;

c_proto void CRYPTO_free(void * ptr, const char * file, int line);

c_proto void CRYPTO_clear_free(void * ptr, size_t num, const char * file, int line);

c_proto int BN_cmp(const BIGNUM * a, const BIGNUM * b);

c_proto void OSSL_PARAM_free(OSSL_PARAM * p);

c_typedef_fn int OSSL_FUNC_keymgmt_import_fn(void *, int, const OSSL_PARAM *);

c_proto int BIO_indent(BIO * b, int indent, int max);

c_proto int BIO_printf(BIO * bio, const char * format, ...);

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

c_proto ASN1_STRING * ASN1_STRING_new(void);

c_proto void ASN1_STRING_free(ASN1_STRING * a);

c_proto void ASN1_STRING_clear_free(ASN1_STRING * a);

c_proto extern void ASN1_INTEGER_free(ASN1_INTEGER * a);

c_proto extern ASN1_INTEGER * d2i_ASN1_INTEGER(ASN1_INTEGER * * a, const unsigned char * * in, long len);

c_proto extern int i2d_ASN1_INTEGER(const ASN1_INTEGER * a, unsigned char * * out);

c_proto ASN1_INTEGER * BN_to_ASN1_INTEGER(const BIGNUM * bn, ASN1_INTEGER * ai);

c_proto BIGNUM * ASN1_INTEGER_to_BN(const ASN1_INTEGER * ai, BIGNUM * bn);

c_proto int ASN1_bn_print(BIO * bp, const char * number, const BIGNUM * num, unsigned char * buf, int off);

c_proto ASN1_OBJECT * OBJ_nid2obj(int n);

c_proto extern int EVP_PKEY_assign(EVP_PKEY * pkey, int type, void * key);

c_proto extern const struct dh_st * EVP_PKEY_get0_DH(const EVP_PKEY * pkey);

c_proto EVP_PKEY * EVP_PKEY_CTX_get0_pkey(EVP_PKEY_CTX * ctx);

c_typedef_fn int EVP_PKEY_gen_cb(EVP_PKEY_CTX *);

c_proto extern DH * DH_new(void);

c_proto extern void DH_free(DH * dh);

c_proto extern int DH_bits(const DH * dh);

c_proto extern int DH_size(const DH * dh);

c_proto extern int DH_security_bits(const DH * dh);

c_proto extern int DH_check_ex(const DH * dh);

c_proto extern int DH_check_pub_key_ex(const DH * dh, const BIGNUM * pub_key);

c_proto extern DH * d2i_DHparams(DH * * a, const unsigned char * * in, long len);

c_proto extern int i2d_DHparams(const DH * a, unsigned char * * out);

c_proto extern DH * d2i_DHxparams(DH * * a, const unsigned char * * in, long len);

c_proto extern int i2d_DHxparams(const DH * a, unsigned char * * out);

c_proto extern const BIGNUM * DH_get0_p(const DH * dh);

c_proto extern const BIGNUM * DH_get0_q(const DH * dh);

c_proto extern const BIGNUM * DH_get0_g(const DH * dh);

c_proto extern const BIGNUM * DH_get0_priv_key(const DH * dh);

c_proto extern const BIGNUM * DH_get0_pub_key(const DH * dh);

c_proto extern void DH_clear_flags(DH * dh, int flags);

c_proto extern void DH_set_flags(DH * dh, int flags);

c_proto extern long DH_get_length(const DH * dh);

c_struct X509_algor_st {
  ASN1_OBJECT * algorithm;
  ASN1_TYPE * parameter;
};

c_fwd struct stack_st_X509_ATTRIBUTE;

c_proto void X509_ALGOR_get0(const ASN1_OBJECT * * paobj, int * pptype, const void * * ppval, const X509_ALGOR * algor);

c_proto int PKCS8_pkey_set0(PKCS8_PRIV_KEY_INFO * priv, ASN1_OBJECT * aobj, int version, int ptype, void * pval, unsigned char * penc, int penclen);

c_proto int X509_PUBKEY_set0_param(X509_PUBKEY * pub, ASN1_OBJECT * aobj, int ptype, void * pval, unsigned char * penc, int penclen);

c_proto int X509_PUBKEY_get0_param(ASN1_OBJECT * * ppkalg, const unsigned char * * pk, int * ppklen, X509_ALGOR * * pa, const X509_PUBKEY * pub);

c_global extern const char *const OSSL_PKEY_PARAM_dh_priv_len;

c_global extern const char *const OSSL_PKEY_PARAM_ffc_g;

c_global extern const char *const OSSL_PKEY_PARAM_ffc_p;

c_global extern const char *const OSSL_PKEY_PARAM_ffc_q;

c_global extern const char *const OSSL_PKEY_PARAM_priv_key;

c_global extern const char *const OSSL_PKEY_PARAM_pub_key;

c_proto OSSL_PARAM_BLD * OSSL_PARAM_BLD_new(void);

c_proto OSSL_PARAM * OSSL_PARAM_BLD_to_param(OSSL_PARAM_BLD * bld);

c_proto void OSSL_PARAM_BLD_free(OSSL_PARAM_BLD * bld);

c_proto int OSSL_PARAM_BLD_push_long(OSSL_PARAM_BLD * bld, const char * key, long val);

c_proto int OSSL_PARAM_BLD_push_BN(OSSL_PARAM_BLD * bld, const char * key, const BIGNUM * bn);

c_struct ffc_params_st {
  BIGNUM * p;
  BIGNUM * q;
  BIGNUM * g;
  BIGNUM * j;
  unsigned char * seed;
  size_t seedlen;
  int pcounter;
  int nid;
  int gindex;
  int h;
  unsigned int flags;
  const char * mdname;
  const char * mdprops;
  int keylength;
};

c_typedef struct ffc_params_st FFC_PARAMS;

c_proto int ossl_ffc_params_copy(FFC_PARAMS * dst, const FFC_PARAMS * src);

c_proto int ossl_ffc_params_cmp(const FFC_PARAMS * a, const FFC_PARAMS * b, int ignore_q);

c_proto int ossl_ffc_params_print(BIO * bp, const FFC_PARAMS * ffc, int indent);

c_proto void ERR_new(void);

c_proto void ERR_set_debug(const char * file, int line, const char * func);

c_proto void ERR_set_error(int lib, int reason, const char * fmt, ...);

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

c_global extern const EVP_PKEY_ASN1_METHOD ossl_dhx_asn1_meth;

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

c_proto DH * ossl_dh_new_ex(OSSL_LIB_CTX * libctx);

c_proto int ossl_dh_params_fromdata(DH * dh, const OSSL_PARAM * params);

c_proto int ossl_dh_key_fromdata(DH * dh, const OSSL_PARAM * params, int include_private);

c_proto DH * ossl_dh_key_from_pkcs8(const PKCS8_PRIV_KEY_INFO * p8inf, OSSL_LIB_CTX * libctx, const char * propq);

c_proto int ossl_dh_buf2key(DH * key, const unsigned char * buf, size_t len);

c_proto size_t ossl_dh_key2buf(const DH * dh, unsigned char * * pbuf, size_t size, int alloc);

c_proto DH * ossl_dh_dup(const DH * dh, int selection);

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

c_struct evp_pkey_ctx_st {
  int operation;
  OSSL_LIB_CTX * libctx;
  char * propquery;
  const char * keytype;
  EVP_KEYMGMT * keymgmt;
  union {
    struct {
      void * genctx;
    } keymgmt;
    struct {
      EVP_KEYEXCH * exchange;
      void * algctx;
    } kex;
    struct {
      EVP_SIGNATURE * signature;
      void * algctx;
    } sig;
    struct {
      EVP_ASYM_CIPHER * cipher;
      void * algctx;
    } ciph;
    struct {
      EVP_KEM * kem;
      void * algctx;
    } encap;
  } op;
  struct {
    char * dist_id_name;
    void * dist_id;
    size_t dist_id_len;
    unsigned int dist_id_set : 1;
  } cached_parameters;
  void * app_data;
  EVP_PKEY_gen_cb * pkey_gencb;
  int * keygen_info;
  int keygen_info_count;
  int legacy_keytype;
  EVP_PKEY * pkey;
  EVP_PKEY * peerkey;
  void * data;
  BIGNUM * rsa_pubexp;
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

c_proto DH * evp_pkey_get0_DH_int(const EVP_PKEY * pkey);

c_struct dh_st {
  int pad;
  int version;
  FFC_PARAMS params;
  int32_t length;
  BIGNUM * pub_key;
  BIGNUM * priv_key;
  int flags;
  BN_MONT_CTX * method_mont_p;
  CRYPTO_REF_COUNT references;
  CRYPTO_EX_DATA ex_data;
  OSSL_LIB_CTX * libctx;
  const DH_METHOD * meth;
  CRYPTO_RWLOCK * lock;
  size_t dirty_cnt;
};

c_struct dh_method {
  char * name;
  int (*generate_key)(DH *);
  int (*compute_key)(unsigned char *, const BIGNUM *, DH *);
  int (*bn_mod_exp)(const DH *, BIGNUM *, const BIGNUM *, const BIGNUM *, const BIGNUM *, BN_CTX *, BN_MONT_CTX *);
  int (*init)(DH *);
  int (*finish)(DH *);
  int flags;
  char * app_data;
  int (*generate_params)(DH *, int, int, BN_GENCB *);
};

c_fn static DH * d2i_dhp(const EVP_PKEY * pkey, const unsigned char * * pp, long length) {
  DH * dh = ((void *)0);
  int is_dhx = (pkey->ameth == &ossl_dhx_asn1_meth);
  if (is_dhx)
    dh = d2i_DHxparams(((void *)0), pp, length);
  else
    dh = d2i_DHparams(((void *)0), pp, length);
  return dh;
}

c_fn static int i2d_dhp(const EVP_PKEY * pkey, const DH * a, unsigned char * * pp) {
  if (pkey->ameth == &ossl_dhx_asn1_meth)
    return i2d_DHxparams(a, pp);
  return i2d_DHparams(a, pp);
}

c_fn static void int_dh_free(EVP_PKEY * pkey) {
  DH_free(pkey->pkey.dh);
}

c_fn static int dh_pub_decode(EVP_PKEY * pkey, const X509_PUBKEY * pubkey) {
  const unsigned char * p;
  const unsigned char * pm;
  int pklen;
  int pmlen;
  int ptype;
  const void * pval;
  const ASN1_STRING * pstr;
  X509_ALGOR * palg;
  ASN1_INTEGER * public_key = ((void *)0);
  DH * dh = ((void *)0);
  if (!X509_PUBKEY_get0_param(((void *)0), &p, &pklen, &palg, pubkey))
    return 0;
  X509_ALGOR_get0(((void *)0), &ptype, &pval, palg);
  if (ptype != 16) {
    (ERR_new(), ERR_set_debug("crypto/dh/dh_ameth.c", 77, __func__), ERR_set_error)((5), (105), ((void *)0));
    goto err;
  }
  pstr = pval;
  pm = pstr->data;
  pmlen = pstr->length;
  if ((dh = d2i_dhp(pkey, &pm, pmlen)) == ((void *)0)) {
    (ERR_new(), ERR_set_debug("crypto/dh/dh_ameth.c", 86, __func__), ERR_set_error)((5), (104), ((void *)0));
    goto err;
  }
  if ((public_key = d2i_ASN1_INTEGER(((void *)0), &p, pklen)) == ((void *)0)) {
    (ERR_new(), ERR_set_debug("crypto/dh/dh_ameth.c", 91, __func__), ERR_set_error)((5), (104), ((void *)0));
    goto err;
  }
  if ((dh->pub_key = ASN1_INTEGER_to_BN(public_key, ((void *)0))) == ((void *)0)) {
    (ERR_new(), ERR_set_debug("crypto/dh/dh_ameth.c", 97, __func__), ERR_set_error)((5), (109), ((void *)0));
    goto err;
  }
  ASN1_INTEGER_free(public_key);
  EVP_PKEY_assign(pkey, pkey->ameth->pkey_id, dh);
  return 1;
  err:
  ASN1_INTEGER_free(public_key);
  DH_free(dh);
  return 0;
}

c_fn static int dh_pub_encode(X509_PUBKEY * pk, const EVP_PKEY * pkey) {
  DH * dh;
  int ptype;
  unsigned char * penc = ((void *)0);
  int penclen;
  ASN1_STRING * str;
  ASN1_INTEGER * pub_key = ((void *)0);
  dh = pkey->pkey.dh;
  str = ASN1_STRING_new();
  if (str == ((void *)0)) {
    (ERR_new(), ERR_set_debug("crypto/dh/dh_ameth.c", 124, __func__), ERR_set_error)((5), ((13 | (2 << 18L))), ((void *)0));
    goto err;
  }
  str->length = i2d_dhp(pkey, dh, &str->data);
  if (str->length <= 0) {
    (ERR_new(), ERR_set_debug("crypto/dh/dh_ameth.c", 129, __func__), ERR_set_error)((5), ((13 | (2 << 18L))), ((void *)0));
    goto err;
  }
  ptype = 16;
  pub_key = BN_to_ASN1_INTEGER(dh->pub_key, ((void *)0));
  if (pub_key == ((void *)0))
    goto err;
  penclen = i2d_ASN1_INTEGER(pub_key, &penc);
  ASN1_INTEGER_free(pub_key);
  if (penclen <= 0) {
    (ERR_new(), ERR_set_debug("crypto/dh/dh_ameth.c", 143, __func__), ERR_set_error)((5), ((13 | (2 << 18L))), ((void *)0));
    goto err;
  }
  if (X509_PUBKEY_set0_param(pk, OBJ_nid2obj(pkey->ameth->pkey_id), ptype, str, penc, penclen))
    return 1;
  err:
  CRYPTO_free(penc, "crypto/dh/dh_ameth.c", 152);
  ASN1_STRING_free(str);
  return 0;
}

c_fn static int dh_priv_decode(EVP_PKEY * pkey, const PKCS8_PRIV_KEY_INFO * p8) {
  int ret = 0;
  DH * dh = ossl_dh_key_from_pkcs8(p8, ((void *)0), ((void *)0));
  if (dh != ((void *)0)) {
    ret = 1;
    EVP_PKEY_assign(pkey, pkey->ameth->pkey_id, dh);
  }
  return ret;
}

c_fn static int dh_priv_encode(PKCS8_PRIV_KEY_INFO * p8, const EVP_PKEY * pkey) {
  ASN1_STRING * params = ((void *)0);
  ASN1_INTEGER * prkey = ((void *)0);
  unsigned char * dp = ((void *)0);
  int dplen;
  params = ASN1_STRING_new();
  if (params == ((void *)0)) {
    (ERR_new(), ERR_set_debug("crypto/dh/dh_ameth.c", 187, __func__), ERR_set_error)((5), ((13 | (2 << 18L))), ((void *)0));
    goto err;
  }
  params->length = i2d_dhp(pkey, pkey->pkey.dh, &params->data);
  if (params->length <= 0) {
    (ERR_new(), ERR_set_debug("crypto/dh/dh_ameth.c", 193, __func__), ERR_set_error)((5), ((13 | (2 << 18L))), ((void *)0));
    goto err;
  }
  params->type = 16;
  prkey = BN_to_ASN1_INTEGER(pkey->pkey.dh->priv_key, ((void *)0));
  if (prkey == ((void *)0)) {
    (ERR_new(), ERR_set_debug("crypto/dh/dh_ameth.c", 202, __func__), ERR_set_error)((5), (106), ((void *)0));
    goto err;
  }
  dplen = i2d_ASN1_INTEGER(prkey, &dp);
  ASN1_STRING_clear_free(prkey);
  if (dplen <= 0) {
    (ERR_new(), ERR_set_debug("crypto/dh/dh_ameth.c", 211, __func__), ERR_set_error)((5), (106), ((void *)0));
    goto err;
  }
  if (!PKCS8_pkey_set0(p8, OBJ_nid2obj(pkey->ameth->pkey_id), 0, 16, params, dp, dplen)) {
    CRYPTO_clear_free(dp, dplen, "crypto/dh/dh_ameth.c", 217);
    goto err;
  }
  return 1;
  err:
  ASN1_STRING_free(params);
  return 0;
}

c_fn static int dh_param_decode(EVP_PKEY * pkey, const unsigned char * * pder, int derlen) {
  DH * dh;
  if ((dh = d2i_dhp(pkey, pder, derlen)) == ((void *)0))
    return 0;
  dh->dirty_cnt++;
  EVP_PKEY_assign(pkey, pkey->ameth->pkey_id, dh);
  return 1;
}

c_fn static int dh_param_encode(const EVP_PKEY * pkey, unsigned char * * pder) {
  return i2d_dhp(pkey, pkey->pkey.dh, pder);
}

c_fn static int do_dh_print(BIO * bp, const DH * x, int indent, int ptype) {
  int reason = (7 | (2 << 18L));
  const char * ktype = ((void *)0);
  BIGNUM * priv_key;
  BIGNUM * pub_key;
  if (ptype == 2)
    priv_key = x->priv_key;
  else
    priv_key = ((void *)0);
  if (ptype > 0)
    pub_key = x->pub_key;
  else
    pub_key = ((void *)0);
  if (x->params.p == ((void *)0) || (ptype == 2 && priv_key == ((void *)0)) || (ptype > 0 && pub_key == ((void *)0))) {
    reason = (258 | ((1 << 18L) | (2 << 18L)));
    goto err;
  }
  if (ptype == 2)
    ktype = "DH Private-Key";
  else
    if (ptype == 1)
      ktype = "DH Public-Key";
    else
      ktype = "DH Parameters";
  if (!BIO_indent(bp, indent, 128) || BIO_printf(bp, "%s: (%d bit)\x0a", ktype, DH_bits(x)) <= 0)
    goto err;
  indent += 4;
  if (!ASN1_bn_print(bp, "private-key:", priv_key, ((void *)0), indent))
    goto err;
  if (!ASN1_bn_print(bp, "public-key:", pub_key, ((void *)0), indent))
    goto err;
  if (!ossl_ffc_params_print(bp, &x->params, indent))
    goto err;
  if (x->length != 0) {
    if (!BIO_indent(bp, indent, 128) || BIO_printf(bp, "recommended-private-length: %d bits\x0a", (int)x->length) <= 0)
      goto err;
  }
  return 1;
  err:
  (ERR_new(), ERR_set_debug("crypto/dh/dh_ameth.c", 297, __func__), ERR_set_error)((5), (reason), ((void *)0));
  return 0;
}

c_fn static int int_dh_size(const EVP_PKEY * pkey) {
  return DH_size(pkey->pkey.dh);
}

c_fn static int dh_bits(const EVP_PKEY * pkey) {
  return DH_bits(pkey->pkey.dh);
}

c_fn static int dh_security_bits(const EVP_PKEY * pkey) {
  return DH_security_bits(pkey->pkey.dh);
}

c_fn static int dh_cmp_parameters(const EVP_PKEY * a, const EVP_PKEY * b) {
  return ossl_ffc_params_cmp(&a->pkey.dh->params, &b->pkey.dh->params, a->ameth != &ossl_dhx_asn1_meth);
}

c_fn static int int_dh_param_copy(DH * to, const DH * from, int is_x942) {
  if (is_x942 == -1)
    is_x942 = (from->params.q != ((void *)0));
  if (!ossl_ffc_params_copy(&to->params, &from->params))
    return 0;
  if (!is_x942)
    to->length = from->length;
  to->dirty_cnt++;
  return 1;
}

c_fn DH * DHparams_dup(const DH * dh) {
  DH * ret;
  ret = DH_new();
  if (ret == ((void *)0))
    return ((void *)0);
  if (!int_dh_param_copy(ret, dh, -1)) {
    DH_free(ret);
    return ((void *)0);
  }
  return ret;
}

c_fn static int dh_copy_parameters(EVP_PKEY * to, const EVP_PKEY * from) {
  if (to->pkey.dh == ((void *)0)) {
    to->pkey.dh = DH_new();
    if (to->pkey.dh == ((void *)0))
      return 0;
  }
  return int_dh_param_copy(to->pkey.dh, from->pkey.dh, from->ameth == &ossl_dhx_asn1_meth);
}

c_fn static int dh_missing_parameters(const EVP_PKEY * a) {
  return a->pkey.dh == ((void *)0) || a->pkey.dh->params.p == ((void *)0) || a->pkey.dh->params.g == ((void *)0);
}

c_fn static int dh_pub_cmp(const EVP_PKEY * a, const EVP_PKEY * b) {
  if (dh_cmp_parameters(a, b) == 0)
    return 0;
  if (BN_cmp(b->pkey.dh->pub_key, a->pkey.dh->pub_key) != 0)
    return 0;
  else
    return 1;
}

c_fn static int dh_param_print(BIO * bp, const EVP_PKEY * pkey, int indent, ASN1_PCTX * ctx) {
  return do_dh_print(bp, pkey->pkey.dh, indent, 0);
}

c_fn static int dh_public_print(BIO * bp, const EVP_PKEY * pkey, int indent, ASN1_PCTX * ctx) {
  return do_dh_print(bp, pkey->pkey.dh, indent, 1);
}

c_fn static int dh_private_print(BIO * bp, const EVP_PKEY * pkey, int indent, ASN1_PCTX * ctx) {
  return do_dh_print(bp, pkey->pkey.dh, indent, 2);
}

c_fn int DHparams_print(BIO * bp, const DH * x) {
  return do_dh_print(bp, x, 4, 0);
}

c_fn static int dh_pkey_ctrl(EVP_PKEY * pkey, int op, long arg1, void * arg2) {
  DH * dh;
  switch (op) {
  case 9:
    if (!__builtin_expect(!!((((pkey)->type != 0 && (pkey)->keymgmt == ((void *)0))) != 0), 1))
      return 0;
  dh = (DH *)evp_pkey_get0_DH_int(pkey);
  if (dh == ((void *)0))
    return 0;
  return ossl_dh_buf2key(dh, arg2, arg1);
  case 10:
    dh = (DH *)EVP_PKEY_get0_DH(pkey);
  if (dh == ((void *)0))
    return 0;
  return (int)ossl_dh_key2buf(dh, arg2, 0, 1);
  default:
    return -2;
  }
}

c_fn static int dhx_pkey_ctrl(EVP_PKEY * pkey, int op, long arg1, void * arg2) {
  switch (op) {
  default:
    return -2;
  }
}

c_fn static int dh_pkey_public_check(const EVP_PKEY * pkey) {
  DH * dh = pkey->pkey.dh;
  if (dh->pub_key == ((void *)0)) {
    (ERR_new(), ERR_set_debug("crypto/dh/dh_ameth.c", 433, __func__), ERR_set_error)((5), (125), ((void *)0));
    return 0;
  }
  return DH_check_pub_key_ex(dh, dh->pub_key);
}

c_fn static int dh_pkey_param_check(const EVP_PKEY * pkey) {
  DH * dh = pkey->pkey.dh;
  return DH_check_ex(dh);
}

c_fn static size_t dh_pkey_dirty_cnt(const EVP_PKEY * pkey) {
  return pkey->pkey.dh->dirty_cnt;
}

c_fn static int dh_pkey_export_to(const EVP_PKEY * from, void * to_keydata, OSSL_FUNC_keymgmt_import_fn * importer, OSSL_LIB_CTX * libctx, const char * propq) {
  DH * dh = from->pkey.dh;
  OSSL_PARAM_BLD * tmpl;
  const BIGNUM * p = DH_get0_p(dh);
  const BIGNUM * g = DH_get0_g(dh);
  const BIGNUM * q = DH_get0_q(dh);
  long l = DH_get_length(dh);
  const BIGNUM * pub_key = DH_get0_pub_key(dh);
  const BIGNUM * priv_key = DH_get0_priv_key(dh);
  OSSL_PARAM * params = ((void *)0);
  int selection = 0;
  int rv = 0;
  if (p == ((void *)0) || g == ((void *)0))
    return 0;
  tmpl = OSSL_PARAM_BLD_new();
  if (tmpl == ((void *)0))
    return 0;
  if (!OSSL_PARAM_BLD_push_BN(tmpl, OSSL_PKEY_PARAM_ffc_p, p) || !OSSL_PARAM_BLD_push_BN(tmpl, OSSL_PKEY_PARAM_ffc_g, g))
    goto err;
  if (q != ((void *)0)) {
    if (!OSSL_PARAM_BLD_push_BN(tmpl, OSSL_PKEY_PARAM_ffc_q, q))
      goto err;
  }
  selection |= 4;
  if (l > 0) {
    if (!OSSL_PARAM_BLD_push_long(tmpl, OSSL_PKEY_PARAM_dh_priv_len, l))
      goto err;
    selection |= 128;
  }
  if (pub_key != ((void *)0)) {
    if (!OSSL_PARAM_BLD_push_BN(tmpl, OSSL_PKEY_PARAM_pub_key, pub_key))
      goto err;
    selection |= 2;
  }
  if (priv_key != ((void *)0)) {
    if (!OSSL_PARAM_BLD_push_BN(tmpl, OSSL_PKEY_PARAM_priv_key, priv_key))
      goto err;
    selection |= 1;
  }
  if ((params = OSSL_PARAM_BLD_to_param(tmpl)) == ((void *)0))
    goto err;
  rv = importer(to_keydata, selection, params);
  OSSL_PARAM_free(params);
  err:
  OSSL_PARAM_BLD_free(tmpl);
  return rv;
}

c_fn static int dh_pkey_import_from_type(const OSSL_PARAM * params, void * vpctx, int type) {
  EVP_PKEY_CTX * pctx = vpctx;
  EVP_PKEY * pkey = EVP_PKEY_CTX_get0_pkey(pctx);
  DH * dh = ossl_dh_new_ex(pctx->libctx);
  if (dh == ((void *)0)) {
    (ERR_new(), ERR_set_debug("crypto/dh/dh_ameth.c", 517, __func__), ERR_set_error)((5), ((5 | (2 << 18L))), ((void *)0));
    return 0;
  }
  DH_clear_flags(dh, 61440);
  DH_set_flags(dh, type == 28 ? 0 : 4096);
  if (!ossl_dh_params_fromdata(dh, params) || !ossl_dh_key_fromdata(dh, params, 1) || !EVP_PKEY_assign(pkey, type, dh)) {
    DH_free(dh);
    return 0;
  }
  return 1;
}

c_fn static int dh_pkey_import_from(const OSSL_PARAM * params, void * vpctx) {
  return dh_pkey_import_from_type(params, vpctx, 28);
}

c_fn static int dhx_pkey_import_from(const OSSL_PARAM * params, void * vpctx) {
  return dh_pkey_import_from_type(params, vpctx, 920);
}

c_fn static int dh_pkey_copy(EVP_PKEY * to, EVP_PKEY * from) {
  DH * dh = from->pkey.dh;
  DH * dupkey = ((void *)0);
  int ret;
  if (dh != ((void *)0)) {
    dupkey = ossl_dh_dup(dh, ((1 | 2) | (4 | 128)));
    if (dupkey == ((void *)0))
      return 0;
  }
  ret = EVP_PKEY_assign(to, from->type, dupkey);
  if (!ret)
    DH_free(dupkey);
  return ret;
}

c_global const EVP_PKEY_ASN1_METHOD ossl_dh_asn1_meth = {
  28, 28, 0, "DH", "OpenSSL PKCS#3 DH method", dh_pub_decode, dh_pub_encode, dh_pub_cmp,
  dh_public_print, dh_priv_decode, dh_priv_encode, dh_private_print, int_dh_size, dh_bits, dh_security_bits, dh_param_decode,
  dh_param_encode, dh_missing_parameters, dh_copy_parameters, dh_cmp_parameters, dh_param_print, 0, int_dh_free, dh_pkey_ctrl,
  0, 0, 0, 0, 0, 0, dh_pkey_public_check, dh_pkey_param_check,
  0, 0, 0, 0, dh_pkey_dirty_cnt, dh_pkey_export_to, dh_pkey_import_from, dh_pkey_copy
};

c_global const EVP_PKEY_ASN1_METHOD ossl_dhx_asn1_meth = {
  920, 920, 0, "X9.42 DH", "OpenSSL X9.42 DH method", dh_pub_decode, dh_pub_encode, dh_pub_cmp,
  dh_public_print, dh_priv_decode, dh_priv_encode, dh_private_print, int_dh_size, dh_bits, dh_security_bits, dh_param_decode,
  dh_param_encode, dh_missing_parameters, dh_copy_parameters, dh_cmp_parameters, dh_param_print, 0, int_dh_free, dhx_pkey_ctrl,
  0, 0, 0, 0, 0, 0, dh_pkey_public_check, dh_pkey_param_check,
  0, 0, 0, 0, dh_pkey_dirty_cnt, dh_pkey_export_to, dhx_pkey_import_from, dh_pkey_copy
};

c_tu_end sourceTU

end OpenSSL.CryptoDh.DhAmeth
