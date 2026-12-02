import C99.DSL

set_option maxRecDepth 2000000
set_option maxHeartbeats 0

namespace OpenSSL.CryptoDh.DhBackend

open C99

c_tu_begin sourceTU "crypto/dh/dh_backend.c"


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

c_fwd struct dh_st;

c_typedef struct dh_st DH;

c_fwd struct dh_method;

c_typedef struct dh_method DH_METHOD;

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

c_proto int CRYPTO_dup_ex_data(int class_index, CRYPTO_EX_DATA * to, const CRYPTO_EX_DATA * from);

c_proto void ERR_new(void);

c_proto void ERR_set_debug(const char * file, int line, const char * func);

c_proto void ERR_set_error(int lib, int reason, const char * fmt, ...);

c_global extern const char *const OSSL_PKEY_PARAM_dh_priv_len;

c_global extern const char *const OSSL_PKEY_PARAM_priv_key;

c_global extern const char *const OSSL_PKEY_PARAM_pub_key;

c_proto BIGNUM * BN_secure_new(void);

c_proto void BN_clear_free(BIGNUM * a);

c_proto void BN_free(BIGNUM * a);

c_proto BIGNUM * BN_dup(const BIGNUM * a);

c_proto const OSSL_PARAM * OSSL_PARAM_locate_const(const OSSL_PARAM * p, const char * key);

c_proto int OSSL_PARAM_get_long(const OSSL_PARAM * p, long * val);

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

c_proto int OBJ_obj2nid(const ASN1_OBJECT * o);

c_proto extern const DH_METHOD * DH_OpenSSL(void);

c_proto extern void DH_free(DH * dh);

c_proto extern int DH_generate_key(DH * dh);

c_proto extern DH * d2i_DHparams(DH * * a, const unsigned char * * in, long len);

c_proto extern DH * d2i_DHxparams(DH * * a, const unsigned char * * in, long len);

c_proto extern void DH_get0_key(const DH * dh, const BIGNUM * * pub_key, const BIGNUM * * priv_key);

c_proto extern int DH_set0_key(DH * dh, BIGNUM * pub_key, BIGNUM * priv_key);

c_proto extern long DH_get_length(const DH * dh);

c_proto extern int DH_set_length(DH * dh, long length);

c_struct X509_algor_st {
  ASN1_OBJECT * algorithm;
  ASN1_TYPE * parameter;
};

c_proto void X509_ALGOR_get0(const ASN1_OBJECT * * paobj, int * pptype, const void * * ppval, const X509_ALGOR * algor);

c_proto int PKCS8_pkey_get0(const ASN1_OBJECT * * ppkalg, const unsigned char * * pk, int * ppklen, const X509_ALGOR * * pa, const PKCS8_PRIV_KEY_INFO * p8);

c_proto int ossl_param_build_set_long(OSSL_PARAM_BLD * bld, OSSL_PARAM * p, const char * key, long num);

c_proto int ossl_param_build_set_bn(OSSL_PARAM_BLD * bld, OSSL_PARAM * p, const char * key, const BIGNUM * bn);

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

c_typedef struct {
  OSSL_PARAM * p;
  OSSL_PARAM * q;
  OSSL_PARAM * g;
  OSSL_PARAM * cofactor;
  OSSL_PARAM * g_index;
  OSSL_PARAM * p_counter;
  OSSL_PARAM * h;
  OSSL_PARAM * seed;
  OSSL_PARAM * group_name;
  OSSL_PARAM * validate_pq;
  OSSL_PARAM * validate_g;
  OSSL_PARAM * validate_legacy;
  OSSL_PARAM * digest;
  OSSL_PARAM * propq;
} FFC_OSSL_PARAMS;

c_proto int ossl_ffc_params_copy(FFC_PARAMS * dst, const FFC_PARAMS * src);

c_proto int ossl_ffc_params_todata(const FFC_PARAMS * ffc, OSSL_PARAM_BLD * tmpl, const FFC_OSSL_PARAMS * pp);

c_proto int ossl_ffc_params_fromdata(FFC_PARAMS * ffc, const OSSL_PARAM * params);

c_proto DH * ossl_dh_new_ex(OSSL_LIB_CTX * libctx);

c_proto void ossl_dh_cache_named_group(DH * dh);

c_proto FFC_PARAMS * ossl_dh_get0_params(DH * dh);

c_proto const DH_METHOD * ossl_dh_get_method(const DH * dh);

c_proto int ossl_dh_is_foreign(const DH * dh);

c_typedef struct {
  _Atomic(int) val;
} CRYPTO_REF_COUNT;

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

c_fn static int dh_ffc_params_fromdata(DH * dh, const OSSL_PARAM * params) {
  int ret;
  FFC_PARAMS * ffc = ossl_dh_get0_params(dh);
  ret = ossl_ffc_params_fromdata(ffc, params);
  if (ret)
    ossl_dh_cache_named_group(dh);
  return ret;
}

c_fn int ossl_dh_params_fromdata(DH * dh, const OSSL_PARAM * params) {
  const OSSL_PARAM * param_priv_len;
  long priv_len;
  if (!dh_ffc_params_fromdata(dh, params))
    return 0;
  param_priv_len = OSSL_PARAM_locate_const(params, "priv_len");
  if (param_priv_len != ((void *)0) && (!OSSL_PARAM_get_long(param_priv_len, &priv_len) || !DH_set_length(dh, priv_len)))
    return 0;
  return 1;
}

c_fn int ossl_dh_key_fromdata(DH * dh, const OSSL_PARAM * params, int include_private) {
  const OSSL_PARAM * param_priv_key;
  const OSSL_PARAM * param_pub_key;
  BIGNUM * priv_key = ((void *)0);
  BIGNUM * pub_key = ((void *)0);
  if (dh == ((void *)0))
    return 0;
  param_priv_key = OSSL_PARAM_locate_const(params, "priv");
  param_pub_key = OSSL_PARAM_locate_const(params, "pub");
  if (include_private && param_priv_key != ((void *)0) && !OSSL_PARAM_get_BN(param_priv_key, &priv_key))
    goto err;
  if (param_pub_key != ((void *)0) && !OSSL_PARAM_get_BN(param_pub_key, &pub_key))
    goto err;
  if (!DH_set0_key(dh, pub_key, priv_key))
    goto err;
  return 1;
  err:
  BN_clear_free(priv_key);
  BN_free(pub_key);
  return 0;
}

c_fn int ossl_dh_params_todata(DH * dh, OSSL_PARAM_BLD * bld, OSSL_PARAM * privlen, const FFC_OSSL_PARAMS * pp) {
  const long l = DH_get_length(dh);
  if (!ossl_ffc_params_todata(ossl_dh_get0_params(dh), bld, pp))
    return 0;
  if (l > 0 && !ossl_param_build_set_long(bld, privlen, OSSL_PKEY_PARAM_dh_priv_len, l))
    return 0;
  return 1;
}

c_fn int ossl_dh_key_todata(DH * dh, OSSL_PARAM_BLD * bld, OSSL_PARAM * pubkey, OSSL_PARAM * privkey, int include_private) {
  const BIGNUM * priv = ((void *)0);
  const BIGNUM * pub = ((void *)0);
  if (dh == ((void *)0))
    return 0;
  DH_get0_key(dh, &pub, &priv);
  if (priv != ((void *)0) && include_private && !ossl_param_build_set_bn(bld, privkey, OSSL_PKEY_PARAM_priv_key, priv))
    return 0;
  if (pub != ((void *)0) && !ossl_param_build_set_bn(bld, pubkey, OSSL_PKEY_PARAM_pub_key, pub))
    return 0;
  return 1;
}

c_fn int ossl_dh_is_foreign(const DH * dh) {
  if (ossl_dh_get_method(dh) != DH_OpenSSL())
    return 1;
  return 0;
}

c_fn static inline int dh_bn_dup_check(BIGNUM * * out, const BIGNUM * f) {
  if (f != ((void *)0) && (*out = BN_dup(f)) == ((void *)0))
    return 0;
  return 1;
}

c_fn DH * ossl_dh_dup(const DH * dh, int selection) {
  DH * dupkey = ((void *)0);
  if (ossl_dh_is_foreign(dh))
    return ((void *)0);
  if ((dupkey = ossl_dh_new_ex(dh->libctx)) == ((void *)0))
    return ((void *)0);
  dupkey->length = DH_get_length(dh);
  if ((selection & 4) != 0 && !ossl_ffc_params_copy(&dupkey->params, &dh->params))
    goto err;
  dupkey->flags = dh->flags;
  if ((selection & 2) != 0 && ((selection & 4) == 0 || !dh_bn_dup_check(&dupkey->pub_key, dh->pub_key)))
    goto err;
  if ((selection & 1) != 0 && ((selection & 4) == 0 || !dh_bn_dup_check(&dupkey->priv_key, dh->priv_key)))
    goto err;
  if (!CRYPTO_dup_ex_data(6, &dupkey->ex_data, &dh->ex_data))
    goto err;
  return dupkey;
  err:
  DH_free(dupkey);
  return ((void *)0);
}

c_fn DH * ossl_dh_key_from_pkcs8(const PKCS8_PRIV_KEY_INFO * p8inf, OSSL_LIB_CTX * libctx, const char * propq) {
  const unsigned char * p;
  const unsigned char * pm;
  int pklen;
  int pmlen;
  int ptype;
  const void * pval;
  const ASN1_STRING * pstr;
  const X509_ALGOR * palg;
  BIGNUM * privkey_bn = ((void *)0);
  ASN1_INTEGER * privkey = ((void *)0);
  DH * dh = ((void *)0);
  if (!PKCS8_pkey_get0(((void *)0), &p, &pklen, &palg, p8inf))
    return 0;
  X509_ALGOR_get0(((void *)0), &ptype, &pval, palg);
  if (ptype != 16)
    goto decerr;
  if ((privkey = d2i_ASN1_INTEGER(((void *)0), &p, pklen)) == ((void *)0))
    goto decerr;
  pstr = pval;
  pm = pstr->data;
  pmlen = pstr->length;
  switch (OBJ_obj2nid(palg->algorithm)) {
  case 28:
    dh = d2i_DHparams(((void *)0), &pm, pmlen);
  break;
  case 920:
    dh = d2i_DHxparams(((void *)0), &pm, pmlen);
  break;
  default:
    goto decerr;
  }
  if (dh == ((void *)0))
    goto decerr;
  if ((privkey_bn = BN_secure_new()) == ((void *)0) || !ASN1_INTEGER_to_BN(privkey, privkey_bn)) {
    (ERR_new(), ERR_set_debug("crypto/dh/dh_backend.c", 225, __func__), ERR_set_error)((5), (106), ((void *)0));
    BN_clear_free(privkey_bn);
    goto dherr;
  }
  if (!DH_set0_key(dh, ((void *)0), privkey_bn))
    goto dherr;
  if (!DH_generate_key(dh))
    goto dherr;
  goto done;
  decerr:
  (ERR_new(), ERR_set_debug("crypto/dh/dh_backend.c", 238, __func__), ERR_set_error)((5), (104), ((void *)0));
  dherr:
  DH_free(dh);
  dh = ((void *)0);
  done:
  ASN1_STRING_clear_free(privkey);
  return dh;
}

c_tu_end sourceTU

end OpenSSL.CryptoDh.DhBackend
