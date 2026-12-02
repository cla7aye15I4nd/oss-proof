import C99.DSL

set_option maxRecDepth 2000000
set_option maxHeartbeats 0

namespace OpenSSL.CryptoDsa.DsaAmeth

open C99

c_tu_begin sourceTU "crypto/dsa/dsa_ameth.c"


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

c_fwd struct dsa_st;

c_typedef struct dsa_st DSA;

c_fwd struct dsa_method;

c_typedef struct dsa_method DSA_METHOD;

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

c_proto int BIO_write(BIO * b, const void * data, int dlen);

c_proto int BIO_puts(BIO * bp, const char * buf);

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

c_proto EVP_PKEY * EVP_PKEY_CTX_get0_pkey(EVP_PKEY_CTX * ctx);

c_typedef_fn int EVP_PKEY_gen_cb(EVP_PKEY_CTX *);

c_fwd struct DSA_SIG_st;

c_typedef struct DSA_SIG_st DSA_SIG;

c_proto void DSA_SIG_free(DSA_SIG * a);

c_proto extern DSA_SIG * d2i_DSA_SIG(DSA_SIG * * a, const unsigned char * * in, long len);

c_proto void DSA_SIG_get0(const DSA_SIG * sig, const BIGNUM * * pr, const BIGNUM * * ps);

c_proto extern DSA * DSA_new(void);

c_proto extern void DSA_free(DSA * r);

c_proto extern int DSA_size(const DSA * arg0);

c_proto extern int DSA_bits(const DSA * d);

c_proto extern int DSA_security_bits(const DSA * d);

c_proto extern DSA * d2i_DSAPrivateKey(DSA * * a, const unsigned char * * in, long len);

c_proto extern int i2d_DSAPrivateKey(const DSA * a, unsigned char * * out);

c_proto extern DSA * d2i_DSAparams(DSA * * a, const unsigned char * * in, long len);

c_proto extern int i2d_DSAparams(const DSA * a, unsigned char * * out);

c_proto extern const BIGNUM * DSA_get0_p(const DSA * d);

c_proto extern const BIGNUM * DSA_get0_q(const DSA * d);

c_proto extern const BIGNUM * DSA_get0_g(const DSA * d);

c_proto extern const BIGNUM * DSA_get0_pub_key(const DSA * d);

c_proto extern const BIGNUM * DSA_get0_priv_key(const DSA * d);

c_struct X509_algor_st {
  ASN1_OBJECT * algorithm;
  ASN1_TYPE * parameter;
};

c_fwd struct stack_st_X509_ATTRIBUTE;

c_proto int X509_signature_dump(BIO * bp, const ASN1_STRING * sig, int indent);

c_proto void X509_ALGOR_get0(const ASN1_OBJECT * * paobj, int * pptype, const void * * ppval, const X509_ALGOR * algor);

c_proto int PKCS8_pkey_set0(PKCS8_PRIV_KEY_INFO * priv, ASN1_OBJECT * aobj, int version, int ptype, void * pval, unsigned char * penc, int penclen);

c_proto int X509_PUBKEY_set0_param(X509_PUBKEY * pub, ASN1_OBJECT * aobj, int ptype, void * pval, unsigned char * penc, int penclen);

c_proto int X509_PUBKEY_get0_param(ASN1_OBJECT * * ppkalg, const unsigned char * * pk, int * ppklen, X509_ALGOR * * pa, const X509_PUBKEY * pub);

c_global extern const char *const OSSL_PKEY_PARAM_ffc_g;

c_global extern const char *const OSSL_PKEY_PARAM_ffc_p;

c_global extern const char *const OSSL_PKEY_PARAM_ffc_q;

c_global extern const char *const OSSL_PKEY_PARAM_priv_key;

c_global extern const char *const OSSL_PKEY_PARAM_pub_key;

c_proto OSSL_PARAM_BLD * OSSL_PARAM_BLD_new(void);

c_proto OSSL_PARAM * OSSL_PARAM_BLD_to_param(OSSL_PARAM_BLD * bld);

c_proto void OSSL_PARAM_BLD_free(OSSL_PARAM_BLD * bld);

c_proto int OSSL_PARAM_BLD_push_BN(OSSL_PARAM_BLD * bld, const char * key, const BIGNUM * bn);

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

c_proto DSA * ossl_dsa_new(OSSL_LIB_CTX * libctx);

c_proto int ossl_dsa_ffc_params_fromdata(DSA * dsa, const OSSL_PARAM * params);

c_proto int ossl_dsa_key_fromdata(DSA * dsa, const OSSL_PARAM * params, int include_private);

c_proto DSA * ossl_dsa_key_from_pkcs8(const PKCS8_PRIV_KEY_INFO * p8inf, OSSL_LIB_CTX * libctx, const char * propq);

c_proto DSA * ossl_dsa_dup(const DSA * dsa, int selection);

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

c_struct dsa_st {
  int pad;
  int32_t version;
  FFC_PARAMS params;
  BIGNUM * pub_key;
  BIGNUM * priv_key;
  int flags;
  BN_MONT_CTX * method_mont_p;
  CRYPTO_REF_COUNT references;
  CRYPTO_EX_DATA ex_data;
  const DSA_METHOD * meth;
  CRYPTO_RWLOCK * lock;
  OSSL_LIB_CTX * libctx;
  size_t dirty_cnt;
};

c_struct DSA_SIG_st {
  BIGNUM * r;
  BIGNUM * s;
};

c_struct dsa_method {
  char * name;
  DSA_SIG * (*dsa_do_sign)(const unsigned char *, int, DSA *);
  int (*dsa_sign_setup)(DSA *, BN_CTX *, BIGNUM * *, BIGNUM * *);
  int (*dsa_do_verify)(const unsigned char *, int, DSA_SIG *, DSA *);
  int (*dsa_mod_exp)(DSA *, BIGNUM *, const BIGNUM *, const BIGNUM *, const BIGNUM *, const BIGNUM *, const BIGNUM *, BN_CTX *, BN_MONT_CTX *);
  int (*bn_mod_exp)(DSA *, BIGNUM *, const BIGNUM *, const BIGNUM *, const BIGNUM *, BN_CTX *, BN_MONT_CTX *);
  int (*init)(DSA *);
  int (*finish)(DSA *);
  int flags;
  void * app_data;
  int (*dsa_paramgen)(DSA *, int, const unsigned char *, int, int *, unsigned long *, BN_GENCB *);
  int (*dsa_keygen)(DSA *);
};

c_fn static int dsa_pub_decode(EVP_PKEY * pkey, const X509_PUBKEY * pubkey) {
  const unsigned char * p;
  const unsigned char * pm;
  int pklen;
  int pmlen;
  int ptype;
  const void * pval;
  const ASN1_STRING * pstr;
  X509_ALGOR * palg;
  ASN1_INTEGER * public_key = ((void *)0);
  DSA * dsa = ((void *)0);
  if (!X509_PUBKEY_get0_param(((void *)0), &p, &pklen, &palg, pubkey))
    return 0;
  X509_ALGOR_get0(((void *)0), &ptype, &pval, palg);
  if (ptype == 16) {
    pstr = pval;
    pm = pstr->data;
    pmlen = pstr->length;
    if ((dsa = d2i_DSAparams(((void *)0), &pm, pmlen)) == ((void *)0)) {
      (ERR_new(), ERR_set_debug("crypto/dsa/dsa_ameth.c", 51, __func__), ERR_set_error)((10), (104), ((void *)0));
      goto err;
    }
  } else
    if ((ptype == 5) || (ptype == -1)) {
      if ((dsa = DSA_new()) == ((void *)0)) {
        (ERR_new(), ERR_set_debug("crypto/dsa/dsa_ameth.c", 57, __func__), ERR_set_error)((10), ((10 | (2 << 18L))), ((void *)0));
        goto err;
      }
    } else {
      (ERR_new(), ERR_set_debug("crypto/dsa/dsa_ameth.c", 61, __func__), ERR_set_error)((10), (105), ((void *)0));
      goto err;
    }
  if ((public_key = d2i_ASN1_INTEGER(((void *)0), &p, pklen)) == ((void *)0)) {
    (ERR_new(), ERR_set_debug("crypto/dsa/dsa_ameth.c", 66, __func__), ERR_set_error)((10), (104), ((void *)0));
    goto err;
  }
  if ((dsa->pub_key = ASN1_INTEGER_to_BN(public_key, ((void *)0))) == ((void *)0)) {
    (ERR_new(), ERR_set_debug("crypto/dsa/dsa_ameth.c", 71, __func__), ERR_set_error)((10), (108), ((void *)0));
    goto err;
  }
  dsa->dirty_cnt++;
  ASN1_INTEGER_free(public_key);
  EVP_PKEY_assign((pkey), 116, (dsa));
  return 1;
  err:
  ASN1_INTEGER_free(public_key);
  DSA_free(dsa);
  return 0;
}

c_fn static int dsa_pub_encode(X509_PUBKEY * pk, const EVP_PKEY * pkey) {
  DSA * dsa;
  int ptype;
  unsigned char * penc = ((void *)0);
  int penclen;
  ASN1_STRING * str = ((void *)0);
  ASN1_INTEGER * pubint = ((void *)0);
  ASN1_OBJECT * aobj;
  dsa = pkey->pkey.dsa;
  if (pkey->save_parameters && dsa->params.p != ((void *)0) && dsa->params.q != ((void *)0) && dsa->params.g != ((void *)0)) {
    str = ASN1_STRING_new();
    if (str == ((void *)0)) {
      (ERR_new(), ERR_set_debug("crypto/dsa/dsa_ameth.c", 103, __func__), ERR_set_error)((10), ((13 | (2 << 18L))), ((void *)0));
      goto err;
    }
    str->length = i2d_DSAparams(dsa, &str->data);
    if (str->length <= 0) {
      (ERR_new(), ERR_set_debug("crypto/dsa/dsa_ameth.c", 108, __func__), ERR_set_error)((10), ((13 | (2 << 18L))), ((void *)0));
      goto err;
    }
    ptype = 16;
  } else
    ptype = -1;
  pubint = BN_to_ASN1_INTEGER(dsa->pub_key, ((void *)0));
  if (pubint == ((void *)0)) {
    (ERR_new(), ERR_set_debug("crypto/dsa/dsa_ameth.c", 118, __func__), ERR_set_error)((10), ((13 | (2 << 18L))), ((void *)0));
    goto err;
  }
  penclen = i2d_ASN1_INTEGER(pubint, &penc);
  ASN1_INTEGER_free(pubint);
  if (penclen <= 0) {
    (ERR_new(), ERR_set_debug("crypto/dsa/dsa_ameth.c", 126, __func__), ERR_set_error)((10), ((13 | (2 << 18L))), ((void *)0));
    goto err;
  }
  aobj = OBJ_nid2obj(116);
  if (aobj == ((void *)0))
    goto err;
  if (X509_PUBKEY_set0_param(pk, aobj, ptype, str, penc, penclen))
    return 1;
  err:
  CRYPTO_free(penc, "crypto/dsa/dsa_ameth.c", 138);
  ASN1_STRING_free(str);
  return 0;
}

c_fn static int dsa_priv_decode(EVP_PKEY * pkey, const PKCS8_PRIV_KEY_INFO * p8) {
  int ret = 0;
  DSA * dsa = ossl_dsa_key_from_pkcs8(p8, ((void *)0), ((void *)0));
  if (dsa != ((void *)0)) {
    ret = 1;
    EVP_PKEY_assign((pkey), 116, (dsa));
  }
  return ret;
}

c_fn static int dsa_priv_encode(PKCS8_PRIV_KEY_INFO * p8, const EVP_PKEY * pkey) {
  ASN1_STRING * params = ((void *)0);
  ASN1_INTEGER * prkey = ((void *)0);
  unsigned char * dp = ((void *)0);
  int dplen;
  if (pkey->pkey.dsa == ((void *)0) || pkey->pkey.dsa->priv_key == ((void *)0)) {
    (ERR_new(), ERR_set_debug("crypto/dsa/dsa_ameth.c", 170, __func__), ERR_set_error)((10), (101), ((void *)0));
    goto err;
  }
  params = ASN1_STRING_new();
  if (params == ((void *)0)) {
    (ERR_new(), ERR_set_debug("crypto/dsa/dsa_ameth.c", 177, __func__), ERR_set_error)((10), ((13 | (2 << 18L))), ((void *)0));
    goto err;
  }
  params->length = i2d_DSAparams(pkey->pkey.dsa, &params->data);
  if (params->length <= 0) {
    (ERR_new(), ERR_set_debug("crypto/dsa/dsa_ameth.c", 183, __func__), ERR_set_error)((10), ((13 | (2 << 18L))), ((void *)0));
    goto err;
  }
  params->type = 16;
  prkey = BN_to_ASN1_INTEGER(pkey->pkey.dsa->priv_key, ((void *)0));
  if (prkey == ((void *)0)) {
    (ERR_new(), ERR_set_debug("crypto/dsa/dsa_ameth.c", 192, __func__), ERR_set_error)((10), (109), ((void *)0));
    goto err;
  }
  dplen = i2d_ASN1_INTEGER(prkey, &dp);
  ASN1_STRING_clear_free(prkey);
  if (dplen <= 0) {
    (ERR_new(), ERR_set_debug("crypto/dsa/dsa_ameth.c", 201, __func__), ERR_set_error)((10), (109), ((void *)0));
    goto err;
  }
  if (!PKCS8_pkey_set0(p8, OBJ_nid2obj(116), 0, 16, params, dp, dplen)) {
    CRYPTO_clear_free(dp, dplen, "crypto/dsa/dsa_ameth.c", 207);
    goto err;
  }
  return 1;
  err:
  ASN1_STRING_free(params);
  return 0;
}

c_fn static int int_dsa_size(const EVP_PKEY * pkey) {
  return DSA_size(pkey->pkey.dsa);
}

c_fn static int dsa_bits(const EVP_PKEY * pkey) {
  return DSA_bits(pkey->pkey.dsa);
}

c_fn static int dsa_security_bits(const EVP_PKEY * pkey) {
  return DSA_security_bits(pkey->pkey.dsa);
}

c_fn static int dsa_missing_parameters(const EVP_PKEY * pkey) {
  DSA * dsa;
  dsa = pkey->pkey.dsa;
  return dsa == ((void *)0) || dsa->params.p == ((void *)0) || dsa->params.q == ((void *)0) || dsa->params.g == ((void *)0);
}

c_fn static int dsa_copy_parameters(EVP_PKEY * to, const EVP_PKEY * from) {
  if (to->pkey.dsa == ((void *)0)) {
    to->pkey.dsa = DSA_new();
    if (to->pkey.dsa == ((void *)0))
      return 0;
  }
  if (!ossl_ffc_params_copy(&to->pkey.dsa->params, &from->pkey.dsa->params))
    return 0;
  to->pkey.dsa->dirty_cnt++;
  return 1;
}

c_fn static int dsa_cmp_parameters(const EVP_PKEY * a, const EVP_PKEY * b) {
  return ossl_ffc_params_cmp(&a->pkey.dsa->params, &b->pkey.dsa->params, 1);
}

c_fn static int dsa_pub_cmp(const EVP_PKEY * a, const EVP_PKEY * b) {
  return BN_cmp(b->pkey.dsa->pub_key, a->pkey.dsa->pub_key) == 0;
}

c_fn static void int_dsa_free(EVP_PKEY * pkey) {
  DSA_free(pkey->pkey.dsa);
}

c_fn static int do_dsa_print(BIO * bp, const DSA * x, int off, int ptype) {
  int ret = 0;
  const char * ktype = ((void *)0);
  const BIGNUM * priv_key;
  const BIGNUM * pub_key;
  int mod_len = 0;
  if (x->params.p != ((void *)0))
    mod_len = DSA_bits(x);
  if (ptype == 2)
    priv_key = x->priv_key;
  else
    priv_key = ((void *)0);
  if (ptype > 0)
    pub_key = x->pub_key;
  else
    pub_key = ((void *)0);
  if (ptype == 2)
    ktype = "Private-Key";
  else
    if (ptype == 1)
      ktype = "Public-Key";
    else
      ktype = "DSA-Parameters";
  if (priv_key != ((void *)0)) {
    if (!BIO_indent(bp, off, 128))
      goto err;
    if (BIO_printf(bp, "%s: (%d bit)\x0a", ktype, mod_len) <= 0)
      goto err;
  } else {
    if (BIO_printf(bp, "Public-Key: (%d bit)\x0a", mod_len) <= 0)
      goto err;
  }
  if (!ASN1_bn_print(bp, "priv:", priv_key, ((void *)0), off))
    goto err;
  if (!ASN1_bn_print(bp, "pub: ", pub_key, ((void *)0), off))
    goto err;
  if (!ossl_ffc_params_print(bp, &x->params, off))
    goto err;
  ret = 1;
  err:
  return ret;
}

c_fn static int dsa_param_decode(EVP_PKEY * pkey, const unsigned char * * pder, int derlen) {
  DSA * dsa;
  if ((dsa = d2i_DSAparams(((void *)0), pder, derlen)) == ((void *)0))
    return 0;
  dsa->dirty_cnt++;
  EVP_PKEY_assign((pkey), 116, (dsa));
  return 1;
}

c_fn static int dsa_param_encode(const EVP_PKEY * pkey, unsigned char * * pder) {
  return i2d_DSAparams(pkey->pkey.dsa, pder);
}

c_fn static int dsa_param_print(BIO * bp, const EVP_PKEY * pkey, int indent, ASN1_PCTX * ctx) {
  return do_dsa_print(bp, pkey->pkey.dsa, indent, 0);
}

c_fn static int dsa_pub_print(BIO * bp, const EVP_PKEY * pkey, int indent, ASN1_PCTX * ctx) {
  return do_dsa_print(bp, pkey->pkey.dsa, indent, 1);
}

c_fn static int dsa_priv_print(BIO * bp, const EVP_PKEY * pkey, int indent, ASN1_PCTX * ctx) {
  return do_dsa_print(bp, pkey->pkey.dsa, indent, 2);
}

c_fn static int old_dsa_priv_decode(EVP_PKEY * pkey, const unsigned char * * pder, int derlen) {
  DSA * dsa;
  if ((dsa = d2i_DSAPrivateKey(((void *)0), pder, derlen)) == ((void *)0)) {
    (ERR_new(), ERR_set_debug("crypto/dsa/dsa_ameth.c", 361, __func__), ERR_set_error)((10), ((10 | (2 << 18L))), ((void *)0));
    return 0;
  }
  dsa->dirty_cnt++;
  EVP_PKEY_assign((pkey), 116, (dsa));
  return 1;
}

c_fn static int old_dsa_priv_encode(const EVP_PKEY * pkey, unsigned char * * pder) {
  return i2d_DSAPrivateKey(pkey->pkey.dsa, pder);
}

c_fn static int dsa_sig_print(BIO * bp, const X509_ALGOR * sigalg, const ASN1_STRING * sig, int indent, ASN1_PCTX * pctx) {
  DSA_SIG * dsa_sig;
  const unsigned char * p;
  if (sig == ((void *)0)) {
    if (BIO_puts(bp, "\x0a") <= 0)
      return 0;
    else
      return 1;
  }
  p = sig->data;
  dsa_sig = d2i_DSA_SIG(((void *)0), &p, sig->length);
  if (dsa_sig != ((void *)0)) {
    int rv = 0;
    const BIGNUM * r;
    const BIGNUM * s;
    DSA_SIG_get0(dsa_sig, &r, &s);
    if (BIO_write(bp, "\x0a", 1) != 1)
      goto err;
    if (!ASN1_bn_print(bp, "r:   ", r, ((void *)0), indent))
      goto err;
    if (!ASN1_bn_print(bp, "s:   ", s, ((void *)0), indent))
      goto err;
    rv = 1;
    err:
    DSA_SIG_free(dsa_sig);
    return rv;
  }
  if (BIO_puts(bp, "\x0a") <= 0)
    return 0;
  return X509_signature_dump(bp, sig, indent);
}

c_fn static int dsa_pkey_ctrl(EVP_PKEY * pkey, int op, long arg1, void * arg2) {
  switch (op) {
  case 3:
    *(int *)arg2 = 672;
  return 1;
  default:
    return -2;
  }
}

c_fn static size_t dsa_pkey_dirty_cnt(const EVP_PKEY * pkey) {
  return pkey->pkey.dsa->dirty_cnt;
}

c_fn static int dsa_pkey_export_to(const EVP_PKEY * from, void * to_keydata, OSSL_FUNC_keymgmt_import_fn * importer, OSSL_LIB_CTX * libctx, const char * propq) {
  DSA * dsa = from->pkey.dsa;
  OSSL_PARAM_BLD * tmpl;
  const BIGNUM * p = DSA_get0_p(dsa);
  const BIGNUM * g = DSA_get0_g(dsa);
  const BIGNUM * q = DSA_get0_q(dsa);
  const BIGNUM * pub_key = DSA_get0_pub_key(dsa);
  const BIGNUM * priv_key = DSA_get0_priv_key(dsa);
  OSSL_PARAM * params;
  int selection = 0;
  int rv = 0;
  if (p == ((void *)0) || q == ((void *)0) || g == ((void *)0))
    return 0;
  tmpl = OSSL_PARAM_BLD_new();
  if (tmpl == ((void *)0))
    return 0;
  if (!OSSL_PARAM_BLD_push_BN(tmpl, OSSL_PKEY_PARAM_ffc_p, p) || !OSSL_PARAM_BLD_push_BN(tmpl, OSSL_PKEY_PARAM_ffc_q, q) || !OSSL_PARAM_BLD_push_BN(tmpl, OSSL_PKEY_PARAM_ffc_g, g))
    goto err;
  selection |= 4;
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

c_fn static int dsa_pkey_import_from(const OSSL_PARAM * params, void * vpctx) {
  EVP_PKEY_CTX * pctx = vpctx;
  EVP_PKEY * pkey = EVP_PKEY_CTX_get0_pkey(pctx);
  DSA * dsa = ossl_dsa_new(pctx->libctx);
  if (dsa == ((void *)0)) {
    (ERR_new(), ERR_set_debug("crypto/dsa/dsa_ameth.c", 485, __func__), ERR_set_error)((10), ((10 | (2 << 18L))), ((void *)0));
    return 0;
  }
  if (!ossl_dsa_ffc_params_fromdata(dsa, params) || !ossl_dsa_key_fromdata(dsa, params, 1) || !EVP_PKEY_assign((pkey), 116, (dsa))) {
    DSA_free(dsa);
    return 0;
  }
  return 1;
}

c_fn static int dsa_pkey_copy(EVP_PKEY * to, EVP_PKEY * from) {
  DSA * dsa = from->pkey.dsa;
  DSA * dupkey = ((void *)0);
  int ret;
  if (dsa != ((void *)0)) {
    dupkey = ossl_dsa_dup(dsa, ((1 | 2) | (4 | 128)));
    if (dupkey == ((void *)0))
      return 0;
  }
  ret = EVP_PKEY_assign((to), 116, (dupkey));
  if (!ret)
    DSA_free(dupkey);
  return ret;
}

c_global const EVP_PKEY_ASN1_METHOD ossl_dsa_asn1_meths[4] = { { 67, 116, 1 }, { 70, 66, 1 }, { 113, 66, 1 }, {
    116, 116, 0, "DSA", "OpenSSL DSA method", dsa_pub_decode, dsa_pub_encode, dsa_pub_cmp,
    dsa_pub_print, dsa_priv_decode, dsa_priv_encode, dsa_priv_print, int_dsa_size, dsa_bits, dsa_security_bits, dsa_param_decode,
    dsa_param_encode, dsa_missing_parameters, dsa_copy_parameters, dsa_cmp_parameters, dsa_param_print, dsa_sig_print, int_dsa_free, dsa_pkey_ctrl,
    old_dsa_priv_decode, old_dsa_priv_encode, ((void *)0), ((void *)0), ((void *)0), ((void *)0), ((void *)0), ((void *)0),
    ((void *)0), ((void *)0), ((void *)0), ((void *)0), dsa_pkey_dirty_cnt, dsa_pkey_export_to, dsa_pkey_import_from, dsa_pkey_copy
  } };

c_tu_end sourceTU

end OpenSSL.CryptoDsa.DsaAmeth
