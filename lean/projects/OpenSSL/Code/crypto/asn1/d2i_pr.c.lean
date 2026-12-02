import C99.DSL

set_option maxRecDepth 2000000
set_option maxHeartbeats 0

namespace OpenSSL.CryptoAsn1.D2iPr

open C99

c_tu_begin sourceTU "crypto/asn1/d2i_pr.c"


c_typedef unsigned long size_t;

c_typedef unsigned int __uint32_t;

c_typedef long __int64_t;

c_typedef __int64_t int64_t;

c_typedef __uint32_t uint32_t;

c_fwd struct stack_st;

c_typedef struct stack_st OPENSSL_STACK;

c_typedef void (*OPENSSL_sk_freefunc)(void *);

c_proto int OPENSSL_sk_num(const OPENSSL_STACK * arg0);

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

c_fwd struct ossl_decoder_ctx_st;

c_typedef struct ossl_decoder_ctx_st OSSL_DECODER_CTX;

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

c_fwd struct stack_st_ASN1_TYPE;

c_typedef void (*sk_ASN1_TYPE_freefunc)(ASN1_TYPE *);

c_pp "__attribute__((unused))"
c_fn static inline const OPENSSL_STACK * ossl_check_const_ASN1_TYPE_sk_type(const struct stack_st_ASN1_TYPE * sk) {
  return (const OPENSSL_STACK *)sk;
}

c_pp "__attribute__((unused))"
c_fn static inline OPENSSL_STACK * ossl_check_ASN1_TYPE_sk_type(struct stack_st_ASN1_TYPE * sk) {
  return (OPENSSL_STACK *)sk;
}

c_pp "__attribute__((unused))"
c_fn static inline OPENSSL_sk_freefunc ossl_check_ASN1_TYPE_freefunc_type(sk_ASN1_TYPE_freefunc fr) {
  return (OPENSSL_sk_freefunc)fr;
}

c_typedef struct stack_st_ASN1_TYPE ASN1_SEQUENCE_ANY;

c_proto extern ASN1_SEQUENCE_ANY * d2i_ASN1_SEQUENCE_ANY(ASN1_SEQUENCE_ANY * * a, const unsigned char * * in, long len);

c_proto extern void ASN1_TYPE_free(ASN1_TYPE * a);

c_proto int ASN1_INTEGER_get_int64(int64_t * pr, const ASN1_INTEGER * a);

c_proto void ERR_new(void);

c_proto void ERR_set_debug(const char * file, int line, const char * func);

c_proto void ERR_set_error(int lib, int reason, const char * fmt, ...);

c_proto int ERR_set_mark(void);

c_proto int ERR_pop_to_mark(void);

c_proto int ERR_clear_last_mark(void);

c_typedef_fn int OSSL_FUNC_keymgmt_import_fn(void *, int, const OSSL_PARAM *);

c_proto int OBJ_obj2txt(char * buf, int buf_len, const ASN1_OBJECT * a, int no_name);

c_proto int EVP_PKEY_type(int type);

c_proto int EVP_PKEY_get_base_id(const EVP_PKEY * pkey);

c_proto int EVP_PKEY_set_type(EVP_PKEY * pkey, int type);

c_proto EVP_PKEY * EVP_PKEY_new(void);

c_proto void EVP_PKEY_free(EVP_PKEY * pkey);

c_proto EVP_PKEY * d2i_PrivateKey_ex(int type, EVP_PKEY * * a, const unsigned char * * pp, long length, OSSL_LIB_CTX * libctx, const char * propq);

c_proto EVP_PKEY * d2i_AutoPrivateKey_ex(EVP_PKEY * * a, const unsigned char * * pp, long length, OSSL_LIB_CTX * libctx, const char * propq);

c_proto void OSSL_DECODER_CTX_free(OSSL_DECODER_CTX * ctx);

c_proto int OSSL_DECODER_from_data(OSSL_DECODER_CTX * ctx, const unsigned char * * pdata, size_t * pdata_len);

c_proto OSSL_DECODER_CTX * OSSL_DECODER_CTX_new_for_pkey(EVP_PKEY * * pkey, const char * input_type, const char * input_struct, const char * keytype, int selection, OSSL_LIB_CTX * libctx, const char * propquery);

c_struct X509_algor_st {
  ASN1_OBJECT * algorithm;
  ASN1_TYPE * parameter;
};

c_fwd struct stack_st_X509_ATTRIBUTE;

c_proto extern void PKCS8_PRIV_KEY_INFO_free(PKCS8_PRIV_KEY_INFO * a);

c_proto extern PKCS8_PRIV_KEY_INFO * d2i_PKCS8_PRIV_KEY_INFO(PKCS8_PRIV_KEY_INFO * * a, const unsigned char * * in, long len);

c_proto int PKCS8_pkey_get0(const ASN1_OBJECT * * ppkalg, const unsigned char * * pk, int * ppklen, const X509_ALGOR * * pa, const PKCS8_PRIV_KEY_INFO * p8);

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

c_proto EVP_PKEY * ossl_d2i_PrivateKey_legacy(int keytype, EVP_PKEY * * a, const unsigned char * * pp, long length, OSSL_LIB_CTX * libctx, const char * propq);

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

c_proto EVP_PKEY * evp_pkcs82pkey_legacy(const PKCS8_PRIV_KEY_INFO * p8inf, OSSL_LIB_CTX * libctx, const char * propq);

c_proto int evp_keymgmt_util_has(EVP_PKEY * pk, int selection);

c_proto const char * evp_pkey_type2name(int type);

c_struct x509_sig_info_st {
  int mdnid;
  int pknid;
  int secbits;
  uint32_t flags;
};

c_struct pkcs8_priv_key_info_st {
  ASN1_INTEGER * version;
  X509_ALGOR * pkeyalg;
  ASN1_OCTET_STRING * pkey;
  struct stack_st_X509_ATTRIBUTE * attributes;
  ASN1_OCTET_STRING * kpub;
};

c_fn static EVP_PKEY * d2i_PrivateKey_decoder(int keytype, EVP_PKEY * * a, const unsigned char * * pp, long length, OSSL_LIB_CTX * libctx, const char * propq) {
  OSSL_DECODER_CTX * dctx = ((void *)0);
  size_t len = length;
  EVP_PKEY * pkey = ((void *)0);
  EVP_PKEY * bak_a = ((void *)0);
  EVP_PKEY * * ppkey = &pkey;
  const char * key_name = ((void *)0);
  char keytypebuf[50];
  int ret;
  const unsigned char * p = *pp;
  const char * structure;
  PKCS8_PRIV_KEY_INFO * p8info;
  const ASN1_OBJECT * algoid;
  if (keytype != 0) {
    key_name = evp_pkey_type2name(keytype);
    if (key_name == ((void *)0))
      return ((void *)0);
  }
  ERR_set_mark();
  p8info = d2i_PKCS8_PRIV_KEY_INFO(((void *)0), pp, length);
  ERR_pop_to_mark();
  if (p8info != ((void *)0)) {
    int64_t v;
    if (!ASN1_INTEGER_get_int64(&v, p8info->version) || (v != 0 && v != 1)) {
      *pp = p;
      (ERR_new(), ERR_set_debug("crypto/asn1/d2i_pr.c", 57, __func__), ERR_set_error)((13), (203), ((void *)0));
      PKCS8_PRIV_KEY_INFO_free(p8info);
      return ((void *)0);
    }
    if (key_name == ((void *)0) && PKCS8_pkey_get0(&algoid, ((void *)0), ((void *)0), ((void *)0), p8info) && OBJ_obj2txt(keytypebuf, (sizeof((keytypebuf))), algoid, 0))
      key_name = keytypebuf;
    structure = "PrivateKeyInfo";
    PKCS8_PRIV_KEY_INFO_free(p8info);
  } else {
    structure = "type-specific";
  }
  *pp = p;
  if (a != ((void *)0) && (bak_a = *a) != ((void *)0))
    ppkey = a;
  dctx = OSSL_DECODER_CTX_new_for_pkey(ppkey, "DER", structure, key_name, ((((4 | 128)) | 2) | 1), libctx, propq);
  if (a != ((void *)0))
    *a = bak_a;
  if (dctx == ((void *)0))
    goto err;
  ret = OSSL_DECODER_from_data(dctx, pp, &len);
  OSSL_DECODER_CTX_free(dctx);
  if (ret && *ppkey != ((void *)0) && evp_keymgmt_util_has(*ppkey, 1)) {
    if (a != ((void *)0))
      *a = *ppkey;
    return *ppkey;
  }
  err:
  if (ppkey != a)
    EVP_PKEY_free(*ppkey);
  return ((void *)0);
}

c_fn EVP_PKEY * ossl_d2i_PrivateKey_legacy(int keytype, EVP_PKEY * * a, const unsigned char * * pp, long length, OSSL_LIB_CTX * libctx, const char * propq) {
  EVP_PKEY * ret;
  const unsigned char * p = *pp;
  if (a == ((void *)0) || *a == ((void *)0)) {
    if ((ret = EVP_PKEY_new()) == ((void *)0)) {
      (ERR_new(), ERR_set_debug("crypto/asn1/d2i_pr.c", 106, __func__), ERR_set_error)((13), ((6 | (2 << 18L))), ((void *)0));
      return ((void *)0);
    }
  } else {
    ret = *a;
  }
  if (!EVP_PKEY_set_type(ret, keytype)) {
    (ERR_new(), ERR_set_debug("crypto/asn1/d2i_pr.c", 114, __func__), ERR_set_error)((13), (163), ((void *)0));
    goto err;
  }
  ERR_set_mark();
  if (!ret->ameth->old_priv_decode || !ret->ameth->old_priv_decode(ret, &p, length)) {
    if (ret->ameth->priv_decode != ((void *)0) || ret->ameth->priv_decode_ex != ((void *)0)) {
      EVP_PKEY * tmp;
      PKCS8_PRIV_KEY_INFO * p8 = ((void *)0);
      p8 = d2i_PKCS8_PRIV_KEY_INFO(((void *)0), &p, length);
      if (p8 == ((void *)0)) {
        ERR_clear_last_mark();
        goto err;
      }
      tmp = evp_pkcs82pkey_legacy(p8, libctx, propq);
      PKCS8_PRIV_KEY_INFO_free(p8);
      if (tmp == ((void *)0)) {
        ERR_clear_last_mark();
        goto err;
      }
      EVP_PKEY_free(ret);
      if (a != ((void *)0))
        *a = ((void *)0);
      ret = tmp;
      ERR_pop_to_mark();
      if (EVP_PKEY_type(keytype) != EVP_PKEY_get_base_id(ret))
        goto err;
    } else {
      ERR_clear_last_mark();
      (ERR_new(), ERR_set_debug("crypto/asn1/d2i_pr.c", 144, __func__), ERR_set_error)((13), ((13 | (2 << 18L))), ((void *)0));
      goto err;
    }
  } else {
    ERR_clear_last_mark();
  }
  *pp = p;
  if (a != ((void *)0))
    *a = ret;
  return ret;
  err:
  if (a == ((void *)0) || *a != ret)
    EVP_PKEY_free(ret);
  return ((void *)0);
}

c_fn EVP_PKEY * d2i_PrivateKey_ex(int keytype, EVP_PKEY * * a, const unsigned char * * pp, long length, OSSL_LIB_CTX * libctx, const char * propq) {
  EVP_PKEY * ret;
  ret = d2i_PrivateKey_decoder(keytype, a, pp, length, libctx, propq);
  if (ret == ((void *)0))
    ret = ossl_d2i_PrivateKey_legacy(keytype, a, pp, length, libctx, propq);
  return ret;
}

c_fn EVP_PKEY * d2i_PrivateKey(int type, EVP_PKEY * * a, const unsigned char * * pp, long length) {
  return d2i_PrivateKey_ex(type, a, pp, length, ((void *)0), ((void *)0));
}

c_fn static EVP_PKEY * d2i_AutoPrivateKey_legacy(EVP_PKEY * * a, const unsigned char * * pp, long length, OSSL_LIB_CTX * libctx, const char * propq) {
  struct stack_st_ASN1_TYPE * inkey;
  const unsigned char * p;
  int keytype;
  p = *pp;
  inkey = d2i_ASN1_SEQUENCE_ANY(((void *)0), &p, length);
  p = *pp;
  if (OPENSSL_sk_num(ossl_check_const_ASN1_TYPE_sk_type(inkey)) == 6) {
    keytype = 116;
  } else
    if (OPENSSL_sk_num(ossl_check_const_ASN1_TYPE_sk_type(inkey)) == 4) {
      keytype = 408;
    } else
      if (OPENSSL_sk_num(ossl_check_const_ASN1_TYPE_sk_type(inkey)) == 3) {
        PKCS8_PRIV_KEY_INFO * p8 = d2i_PKCS8_PRIV_KEY_INFO(((void *)0), &p, length);
        EVP_PKEY * ret;
        OPENSSL_sk_pop_free(ossl_check_ASN1_TYPE_sk_type(inkey), ossl_check_ASN1_TYPE_freefunc_type(ASN1_TYPE_free));
        if (p8 == ((void *)0)) {
          (ERR_new(), ERR_set_debug("crypto/asn1/d2i_pr.c", 212, __func__), ERR_set_error)((13), (167), ((void *)0));
          return ((void *)0);
        }
        ret = evp_pkcs82pkey_legacy(p8, libctx, propq);
        PKCS8_PRIV_KEY_INFO_free(p8);
        if (ret == ((void *)0))
          return ((void *)0);
        *pp = p;
        if (a != ((void *)0)) {
          *a = ret;
        }
        return ret;
      } else {
        keytype = 6;
      }
  OPENSSL_sk_pop_free(ossl_check_ASN1_TYPE_sk_type(inkey), ossl_check_ASN1_TYPE_freefunc_type(ASN1_TYPE_free));
  return ossl_d2i_PrivateKey_legacy(keytype, a, pp, length, libctx, propq);
}

c_fn EVP_PKEY * d2i_AutoPrivateKey_ex(EVP_PKEY * * a, const unsigned char * * pp, long length, OSSL_LIB_CTX * libctx, const char * propq) {
  EVP_PKEY * ret;
  ret = d2i_PrivateKey_decoder(0, a, pp, length, libctx, propq);
  if (ret == ((void *)0))
    ret = d2i_AutoPrivateKey_legacy(a, pp, length, libctx, propq);
  return ret;
}

c_fn EVP_PKEY * d2i_AutoPrivateKey(EVP_PKEY * * a, const unsigned char * * pp, long length) {
  return d2i_AutoPrivateKey_ex(a, pp, length, ((void *)0), ((void *)0));
}

c_tu_end sourceTU

end OpenSSL.CryptoAsn1.D2iPr
