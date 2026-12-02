import C99.DSL

set_option maxRecDepth 2000000
set_option maxHeartbeats 0

namespace OpenSSL.CryptoDsa.DsaBackend

open C99

c_tu_begin sourceTU "crypto/dsa/dsa_backend.c"


c_typedef int __int32_t;

c_typedef __int32_t int32_t;

c_typedef unsigned long size_t;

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

c_fwd struct bignum_st;

c_typedef struct bignum_st BIGNUM;

c_fwd struct bignum_ctx;

c_typedef struct bignum_ctx BN_CTX;

c_fwd struct bn_mont_ctx_st;

c_typedef struct bn_mont_ctx_st BN_MONT_CTX;

c_fwd struct bn_gencb_st;

c_typedef struct bn_gencb_st BN_GENCB;

c_fwd struct dsa_st;

c_typedef struct dsa_st DSA;

c_fwd struct dsa_method;

c_typedef struct dsa_method DSA_METHOD;

c_fwd struct X509_algor_st;

c_typedef struct X509_algor_st X509_ALGOR;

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

c_typedef void CRYPTO_RWLOCK;

c_fwd struct stack_st_void;

c_struct crypto_ex_data_st {
  OSSL_LIB_CTX * ctx;
  struct stack_st_void * sk;
};

c_fwd struct stack_st_void;

c_proto int CRYPTO_dup_ex_data(int class_index, CRYPTO_EX_DATA * to, const CRYPTO_EX_DATA * from);

c_proto void ERR_new(void);

c_proto void ERR_set_debug(const char * file, int line, const char * func);

c_proto void ERR_set_error(int lib, int reason, const char * fmt, ...);

c_proto void BN_set_flags(BIGNUM * b, int n);

c_proto BN_CTX * BN_CTX_new(void);

c_proto void BN_CTX_free(BN_CTX * c);

c_proto BIGNUM * BN_new(void);

c_proto BIGNUM * BN_secure_new(void);

c_proto void BN_clear_free(BIGNUM * a);

c_proto void BN_free(BIGNUM * a);

c_proto int BN_mod_exp(BIGNUM * r, const BIGNUM * a, const BIGNUM * p, const BIGNUM * m, BN_CTX * ctx);

c_proto BIGNUM * BN_dup(const BIGNUM * a);

c_proto const OSSL_PARAM * OSSL_PARAM_locate_const(const OSSL_PARAM * p, const char * key);

c_proto int OSSL_PARAM_get_BN(const OSSL_PARAM * p, BIGNUM * * val);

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

c_proto void ASN1_STRING_clear_free(ASN1_STRING * a);

c_proto extern ASN1_INTEGER * d2i_ASN1_INTEGER(ASN1_INTEGER * * a, const unsigned char * * in, long len);

c_proto BIGNUM * ASN1_INTEGER_to_BN(const ASN1_INTEGER * ai, BIGNUM * bn);

c_fwd struct DSA_SIG_st;

c_typedef struct DSA_SIG_st DSA_SIG;

c_proto extern const DSA_METHOD * DSA_OpenSSL(void);

c_proto extern const DSA_METHOD * DSA_get_method(DSA * d);

c_proto extern void DSA_free(DSA * r);

c_proto extern DSA * d2i_DSAparams(DSA * * a, const unsigned char * * in, long len);

c_proto extern int DSA_set0_key(DSA * d, BIGNUM * pub_key, BIGNUM * priv_key);

c_proto extern const BIGNUM * DSA_get0_p(const DSA * d);

c_proto extern const BIGNUM * DSA_get0_g(const DSA * d);

c_struct X509_algor_st {
  ASN1_OBJECT * algorithm;
  ASN1_TYPE * parameter;
};

c_proto void X509_ALGOR_get0(const ASN1_OBJECT * * paobj, int * pptype, const void * * ppval, const X509_ALGOR * algor);

c_proto int PKCS8_pkey_get0(const ASN1_OBJECT * * ppkalg, const unsigned char * * pk, int * ppklen, const X509_ALGOR * * pa, const PKCS8_PRIV_KEY_INFO * p8);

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

c_proto DSA * ossl_dsa_new(OSSL_LIB_CTX * libctx);

c_proto int ossl_dsa_is_foreign(const DSA * dsa);

c_typedef struct {
  _Atomic(int) val;
} CRYPTO_REF_COUNT;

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

c_fn int ossl_dsa_key_fromdata(DSA * dsa, const OSSL_PARAM * params, int include_private) {
  const OSSL_PARAM * param_priv_key = ((void *)0);
  const OSSL_PARAM * param_pub_key;
  BIGNUM * priv_key = ((void *)0);
  BIGNUM * pub_key = ((void *)0);
  if (dsa == ((void *)0))
    return 0;
  if (include_private) {
    param_priv_key = OSSL_PARAM_locate_const(params, "priv");
  }
  param_pub_key = OSSL_PARAM_locate_const(params, "pub");
  if (param_priv_key == ((void *)0) && param_pub_key == ((void *)0))
    return 1;
  if (param_pub_key != ((void *)0) && !OSSL_PARAM_get_BN(param_pub_key, &pub_key))
    goto err;
  if (param_priv_key != ((void *)0) && !OSSL_PARAM_get_BN(param_priv_key, &priv_key))
    goto err;
  if (!DSA_set0_key(dsa, pub_key, priv_key))
    goto err;
  return 1;
  err:
  BN_clear_free(priv_key);
  BN_free(pub_key);
  return 0;
}

c_fn int ossl_dsa_is_foreign(const DSA * dsa) {
  if (DSA_get_method((DSA *)dsa) != DSA_OpenSSL())
    return 1;
  return 0;
}

c_fn static inline int dsa_bn_dup_check(BIGNUM * * out, const BIGNUM * f) {
  if (f != ((void *)0) && (*out = BN_dup(f)) == ((void *)0))
    return 0;
  return 1;
}

c_fn DSA * ossl_dsa_dup(const DSA * dsa, int selection) {
  DSA * dupkey = ((void *)0);
  if (ossl_dsa_is_foreign(dsa))
    return ((void *)0);
  if ((dupkey = ossl_dsa_new(dsa->libctx)) == ((void *)0))
    return ((void *)0);
  if ((selection & 4) != 0 && !ossl_ffc_params_copy(&dupkey->params, &dsa->params))
    goto err;
  dupkey->flags = dsa->flags;
  if ((selection & 2) != 0 && ((selection & 4) == 0 || !dsa_bn_dup_check(&dupkey->pub_key, dsa->pub_key)))
    goto err;
  if ((selection & 1) != 0 && ((selection & 4) == 0 || !dsa_bn_dup_check(&dupkey->priv_key, dsa->priv_key)))
    goto err;
  if (!CRYPTO_dup_ex_data(7, &dupkey->ex_data, &dsa->ex_data))
    goto err;
  return dupkey;
  err:
  DSA_free(dupkey);
  return ((void *)0);
}

c_fn DSA * ossl_dsa_key_from_pkcs8(const PKCS8_PRIV_KEY_INFO * p8inf, OSSL_LIB_CTX * libctx, const char * propq) {
  const unsigned char * p;
  const unsigned char * pm;
  int pklen;
  int pmlen;
  int ptype;
  const void * pval;
  const ASN1_STRING * pstr;
  const X509_ALGOR * palg;
  ASN1_INTEGER * privkey = ((void *)0);
  const BIGNUM * dsa_p;
  const BIGNUM * dsa_g;
  BIGNUM * dsa_pubkey = ((void *)0);
  BIGNUM * dsa_privkey = ((void *)0);
  BN_CTX * ctx = ((void *)0);
  DSA * dsa = ((void *)0);
  if (!PKCS8_pkey_get0(((void *)0), &p, &pklen, &palg, p8inf))
    return 0;
  X509_ALGOR_get0(((void *)0), &ptype, &pval, palg);
  if ((privkey = d2i_ASN1_INTEGER(((void *)0), &p, pklen)) == ((void *)0))
    goto decerr;
  if (privkey->type == (2 | 256) || ptype != 16)
    goto decerr;
  pstr = pval;
  pm = pstr->data;
  pmlen = pstr->length;
  if ((dsa = d2i_DSAparams(((void *)0), &pm, pmlen)) == ((void *)0))
    goto decerr;
  if ((dsa_privkey = BN_secure_new()) == ((void *)0) || !ASN1_INTEGER_to_BN(privkey, dsa_privkey)) {
    (ERR_new(), ERR_set_debug("crypto/dsa/dsa_backend.c", 156, __func__), ERR_set_error)((10), (109), ((void *)0));
    goto dsaerr;
  }
  if ((dsa_pubkey = BN_new()) == ((void *)0)) {
    (ERR_new(), ERR_set_debug("crypto/dsa/dsa_backend.c", 161, __func__), ERR_set_error)((10), ((3 | (2 << 18L))), ((void *)0));
    goto dsaerr;
  }
  if ((ctx = BN_CTX_new()) == ((void *)0)) {
    (ERR_new(), ERR_set_debug("crypto/dsa/dsa_backend.c", 165, __func__), ERR_set_error)((10), ((3 | (2 << 18L))), ((void *)0));
    goto dsaerr;
  }
  dsa_p = DSA_get0_p(dsa);
  dsa_g = DSA_get0_g(dsa);
  BN_set_flags(dsa_privkey, 4);
  if (!BN_mod_exp(dsa_pubkey, dsa_g, dsa_privkey, dsa_p, ctx)) {
    (ERR_new(), ERR_set_debug("crypto/dsa/dsa_backend.c", 173, __func__), ERR_set_error)((10), (109), ((void *)0));
    goto dsaerr;
  }
  if (!DSA_set0_key(dsa, dsa_pubkey, dsa_privkey)) {
    (ERR_new(), ERR_set_debug("crypto/dsa/dsa_backend.c", 177, __func__), ERR_set_error)((10), ((259 | ((1 << 18L) | (2 << 18L)))), ((void *)0));
    goto dsaerr;
  }
  goto done;
  decerr:
  (ERR_new(), ERR_set_debug("crypto/dsa/dsa_backend.c", 184, __func__), ERR_set_error)((10), (104), ((void *)0));
  dsaerr:
  BN_free(dsa_privkey);
  BN_free(dsa_pubkey);
  DSA_free(dsa);
  dsa = ((void *)0);
  done:
  BN_CTX_free(ctx);
  ASN1_STRING_clear_free(privkey);
  return dsa;
}

c_tu_end sourceTU

end OpenSSL.CryptoDsa.DsaBackend
