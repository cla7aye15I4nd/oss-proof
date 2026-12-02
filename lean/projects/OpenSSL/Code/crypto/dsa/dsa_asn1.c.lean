import C99.DSL

set_option maxRecDepth 2000000
set_option maxHeartbeats 0

namespace OpenSSL.CryptoDsa.DsaAsn1

open C99

c_tu_begin sourceTU "crypto/dsa/dsa_asn1.c"


c_typedef unsigned long size_t;

c_typedef int __int32_t;

c_typedef __int32_t int32_t;

c_fwd struct ASN1_ITEM_st;

c_typedef struct ASN1_ITEM_st ASN1_ITEM;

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

c_fwd struct ASN1_TEMPLATE_st;

c_typedef struct ASN1_TEMPLATE_st ASN1_TEMPLATE;

c_fwd struct ASN1_VALUE_st;

c_typedef struct ASN1_VALUE_st ASN1_VALUE;

c_typedef_fn const ASN1_ITEM * ASN1_ITEM_EXP(void);

c_proto void * ASN1_item_dup(const ASN1_ITEM * it, const void * x);

c_proto ASN1_VALUE * ASN1_item_d2i(ASN1_VALUE * * val, const unsigned char * * in, long len, const ASN1_ITEM * it);

c_proto int ASN1_item_i2d(const ASN1_VALUE * val, unsigned char * * out, const ASN1_ITEM * it);

c_fwd struct DSA_SIG_st;

c_typedef struct DSA_SIG_st DSA_SIG;

c_proto extern DSA * DSA_new(void);

c_proto extern void DSA_free(DSA * r);

c_typedef struct {
  _Atomic(int) val;
} CRYPTO_REF_COUNT;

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

c_proto extern const ASN1_ITEM * CBIGNUM_it(void);

c_proto extern const ASN1_ITEM * BIGNUM_it(void);

c_proto extern const ASN1_ITEM * INT32_it(void);

c_fn static int dsa_cb(int operation, ASN1_VALUE * * pval, const ASN1_ITEM * it, void * exarg) {
  if (operation == 0) {
    *pval = (ASN1_VALUE *)DSA_new();
    if (*pval != ((void *)0))
      return 2;
    return 0;
  } else
    if (operation == 2) {
      DSA_free((DSA *)*pval);
      *pval = ((void *)0);
      return 2;
    }
  return 1;
}

c_global static const ASN1_AUX DSAPrivateKey_aux = { ((void *)0), 0, 0, 0, dsa_cb, 0, ((void *)0) };

c_global static const ASN1_TEMPLATE DSAPrivateKey_seq_tt[6] = { { ((1 << 12)), (0), __builtin_offsetof(DSA, version), "version", (INT32_it) }, { (0), (0), __builtin_offsetof(DSA, params.p), "params.p", (BIGNUM_it) }, { (0), (0), __builtin_offsetof(DSA, params.q), "params.q", (BIGNUM_it) }, { (0), (0), __builtin_offsetof(DSA, params.g), "params.g", (BIGNUM_it) }, { (0), (0), __builtin_offsetof(DSA, pub_key), "pub_key", (BIGNUM_it) }, { (0), (0), __builtin_offsetof(DSA, priv_key), "priv_key", (CBIGNUM_it) } };

c_fn static const ASN1_ITEM * DSAPrivateKey_it(void) {
  static const ASN1_ITEM local_it = { 1, 16, DSAPrivateKey_seq_tt, (sizeof((DSAPrivateKey_seq_tt))) / (sizeof(ASN1_TEMPLATE)), &DSAPrivateKey_aux, (sizeof(DSA)), "DSA" };
  return &local_it;
}

c_fn DSA * d2i_DSAPrivateKey(DSA * * a, const unsigned char * * in, long len) {
  return (DSA *)ASN1_item_d2i((ASN1_VALUE * *)a, in, len, (DSAPrivateKey_it()));
}

c_fn int i2d_DSAPrivateKey(const DSA * a, unsigned char * * out) {
  return ASN1_item_i2d((const ASN1_VALUE *)a, out, (DSAPrivateKey_it()));
}

c_global static const ASN1_AUX DSAparams_aux = { ((void *)0), 0, 0, 0, dsa_cb, 0, ((void *)0) };

c_global static const ASN1_TEMPLATE DSAparams_seq_tt[3] = { { (0), (0), __builtin_offsetof(DSA, params.p), "params.p", (BIGNUM_it) }, { (0), (0), __builtin_offsetof(DSA, params.q), "params.q", (BIGNUM_it) }, { (0), (0), __builtin_offsetof(DSA, params.g), "params.g", (BIGNUM_it) } };

c_fn static const ASN1_ITEM * DSAparams_it(void) {
  static const ASN1_ITEM local_it = { 1, 16, DSAparams_seq_tt, (sizeof((DSAparams_seq_tt))) / (sizeof(ASN1_TEMPLATE)), &DSAparams_aux, (sizeof(DSA)), "DSA" };
  return &local_it;
}

c_fn DSA * d2i_DSAparams(DSA * * a, const unsigned char * * in, long len) {
  return (DSA *)ASN1_item_d2i((ASN1_VALUE * *)a, in, len, (DSAparams_it()));
}

c_fn int i2d_DSAparams(const DSA * a, unsigned char * * out) {
  return ASN1_item_i2d((const ASN1_VALUE *)a, out, (DSAparams_it()));
}

c_global static const ASN1_AUX DSAPublicKey_aux = { ((void *)0), 0, 0, 0, dsa_cb, 0, ((void *)0) };

c_global static const ASN1_TEMPLATE DSAPublicKey_seq_tt[4] = { { (0), (0), __builtin_offsetof(DSA, pub_key), "pub_key", (BIGNUM_it) }, { (0), (0), __builtin_offsetof(DSA, params.p), "params.p", (BIGNUM_it) }, { (0), (0), __builtin_offsetof(DSA, params.q), "params.q", (BIGNUM_it) }, { (0), (0), __builtin_offsetof(DSA, params.g), "params.g", (BIGNUM_it) } };

c_fn static const ASN1_ITEM * DSAPublicKey_it(void) {
  static const ASN1_ITEM local_it = { 1, 16, DSAPublicKey_seq_tt, (sizeof((DSAPublicKey_seq_tt))) / (sizeof(ASN1_TEMPLATE)), &DSAPublicKey_aux, (sizeof(DSA)), "DSA" };
  return &local_it;
}

c_fn DSA * d2i_DSAPublicKey(DSA * * a, const unsigned char * * in, long len) {
  return (DSA *)ASN1_item_d2i((ASN1_VALUE * *)a, in, len, (DSAPublicKey_it()));
}

c_fn int i2d_DSAPublicKey(const DSA * a, unsigned char * * out) {
  return ASN1_item_i2d((const ASN1_VALUE *)a, out, (DSAPublicKey_it()));
}

c_fn DSA * DSAparams_dup(const DSA * dsa) {
  return ASN1_item_dup((DSAparams_it()), dsa);
}

c_tu_end sourceTU

end OpenSSL.CryptoDsa.DsaAsn1
