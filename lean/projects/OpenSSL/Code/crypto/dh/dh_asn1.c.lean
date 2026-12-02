import C99.DSL

set_option maxRecDepth 2000000
set_option maxHeartbeats 0

namespace OpenSSL.CryptoDh.DhAsn1

open C99

c_tu_begin sourceTU "crypto/dh/dh_asn1.c"


c_typedef unsigned long size_t;

c_typedef int __int32_t;

c_typedef __int32_t int32_t;

c_fwd struct asn1_string_st;

c_typedef struct asn1_string_st ASN1_BIT_STRING;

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

c_fwd struct dh_st;

c_typedef struct dh_st DH;

c_fwd struct dh_method;

c_typedef struct dh_method DH_METHOD;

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

c_proto void CRYPTO_free(void * ptr, const char * file, int line);

c_typedef unsigned long BN_ULONG;

c_proto BIGNUM * BN_new(void);

c_proto int BN_set_word(BIGNUM * a, BN_ULONG w);

c_proto BN_ULONG BN_get_word(const BIGNUM * a);

c_proto void BN_free(BIGNUM * a);

c_fwd struct ASN1_TEMPLATE_st;

c_typedef struct ASN1_TEMPLATE_st ASN1_TEMPLATE;

c_fwd struct ASN1_VALUE_st;

c_typedef struct ASN1_VALUE_st ASN1_VALUE;

c_typedef_fn const ASN1_ITEM * ASN1_ITEM_EXP(void);

c_proto extern void ASN1_BIT_STRING_free(ASN1_BIT_STRING * a);

c_proto extern const ASN1_ITEM * ASN1_BIT_STRING_it(void);

c_proto ASN1_VALUE * ASN1_item_d2i(ASN1_VALUE * * val, const unsigned char * * in, long len, const ASN1_ITEM * it);

c_proto int ASN1_item_i2d(const ASN1_VALUE * val, unsigned char * * out, const ASN1_ITEM * it);

c_proto extern const ASN1_ITEM * DHparams_it(void);

c_proto extern DH * DH_new(void);

c_proto extern void DH_free(DH * dh);

c_proto extern int DH_set0_pqg(DH * dh, BIGNUM * p, BIGNUM * q, BIGNUM * g);

c_proto extern void DH_clear_flags(DH * dh, int flags);

c_proto extern void DH_set_flags(DH * dh, int flags);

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

c_proto void ossl_ffc_params_get0_pqg(const FFC_PARAMS * params, const BIGNUM * * p, const BIGNUM * * q, const BIGNUM * * g);

c_proto void ossl_ffc_params_set0_j(FFC_PARAMS * d, BIGNUM * j);

c_proto int ossl_ffc_params_set_validate_params(FFC_PARAMS * params, const unsigned char * seed, size_t seedlen, int counter);

c_proto void ossl_ffc_params_get_validate_params(const FFC_PARAMS * params, unsigned char * * seed, size_t * seedlen, int * pcounter);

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

c_proto extern const ASN1_ITEM * BIGNUM_it(void);

c_proto extern const ASN1_ITEM * ZINT32_it(void);

c_proto void ossl_dh_cache_named_group(DH * dh);

c_struct asn1_string_st {
  int length;
  int type;
  unsigned char * data;
  long flags;
};

c_fn static int dh_cb(int operation, ASN1_VALUE * * pval, const ASN1_ITEM * it, void * exarg) {
  if (operation == 0) {
    *pval = (ASN1_VALUE *)DH_new();
    if (*pval != ((void *)0))
      return 2;
    return 0;
  } else
    if (operation == 2) {
      DH_free((DH *)*pval);
      *pval = ((void *)0);
      return 2;
    } else
      if (operation == 5) {
        DH * dh = (DH *)*pval;
        DH_clear_flags(dh, 61440);
        DH_set_flags(dh, 0);
        ossl_dh_cache_named_group(dh);
        dh->dirty_cnt++;
      }
  return 1;
}

c_global static const ASN1_AUX DHparams_aux = { ((void *)0), 0, 0, 0, dh_cb, 0, ((void *)0) };

c_global static const ASN1_TEMPLATE DHparams_seq_tt[3] = { { (0), (0), __builtin_offsetof(DH, params.p), "params.p", (BIGNUM_it) }, { (0), (0), __builtin_offsetof(DH, params.g), "params.g", (BIGNUM_it) }, { ((1) | (1 << 12)), (0), __builtin_offsetof(DH, length), "length", (ZINT32_it) } };

c_fn const ASN1_ITEM * DHparams_it(void) {
  static const ASN1_ITEM local_it = { 1, 16, DHparams_seq_tt, (sizeof((DHparams_seq_tt))) / (sizeof(ASN1_TEMPLATE)), &DHparams_aux, (sizeof(DH)), "DHparams" };
  return &local_it;
}

c_fn DH * d2i_DHparams(DH * * a, const unsigned char * * in, long len) {
  return (DH *)ASN1_item_d2i((ASN1_VALUE * *)a, in, len, (DHparams_it()));
}

c_fn int i2d_DHparams(const DH * a, unsigned char * * out) {
  return ASN1_item_i2d((const ASN1_VALUE *)a, out, (DHparams_it()));
}

c_typedef struct {
  ASN1_BIT_STRING * seed;
  BIGNUM * counter;
} int_dhvparams;

c_typedef struct {
  BIGNUM * p;
  BIGNUM * q;
  BIGNUM * g;
  BIGNUM * j;
  int_dhvparams * vparams;
} int_dhx942_dh;

c_global static const ASN1_TEMPLATE DHvparams_seq_tt[2] = { { (0), (0), __builtin_offsetof(int_dhvparams, seed), "seed", (ASN1_BIT_STRING_it) }, { (0), (0), __builtin_offsetof(int_dhvparams, counter), "counter", (BIGNUM_it) } };

c_fn static const ASN1_ITEM * DHvparams_it(void) {
  static const ASN1_ITEM local_it = { 1, 16, DHvparams_seq_tt, (sizeof((DHvparams_seq_tt))) / (sizeof(ASN1_TEMPLATE)), ((void *)0), (sizeof(int_dhvparams)), "int_dhvparams" };
  return &local_it;
}

c_global static const ASN1_TEMPLATE DHxparams_seq_tt[5] = { { (0), (0), __builtin_offsetof(int_dhx942_dh, p), "p", (BIGNUM_it) }, { (0), (0), __builtin_offsetof(int_dhx942_dh, g), "g", (BIGNUM_it) }, { (0), (0), __builtin_offsetof(int_dhx942_dh, q), "q", (BIGNUM_it) }, { ((1)), (0), __builtin_offsetof(int_dhx942_dh, j), "j", (BIGNUM_it) }, { ((1)), (0), __builtin_offsetof(int_dhx942_dh, vparams), "vparams", (DHvparams_it) } };

c_fn static const ASN1_ITEM * DHxparams_it(void) {
  static const ASN1_ITEM local_it = { 1, 16, DHxparams_seq_tt, (sizeof((DHxparams_seq_tt))) / (sizeof(ASN1_TEMPLATE)), ((void *)0), (sizeof(int_dhx942_dh)), "int_dhx942_dh" };
  return &local_it;
}

c_proto int_dhx942_dh * d2i_int_dhx(int_dhx942_dh * * a, const unsigned char * * pp, long length);

c_proto int i2d_int_dhx(const int_dhx942_dh * a, unsigned char * * pp);

c_fn int_dhx942_dh * d2i_int_dhx(int_dhx942_dh * * a, const unsigned char * * in, long len) {
  return (int_dhx942_dh *)ASN1_item_d2i((ASN1_VALUE * *)a, in, len, (DHxparams_it()));
}

c_fn int i2d_int_dhx(const int_dhx942_dh * a, unsigned char * * out) {
  return ASN1_item_i2d((const ASN1_VALUE *)a, out, (DHxparams_it()));
}

c_fn DH * d2i_DHxparams(DH * * a, const unsigned char * * pp, long length) {
  FFC_PARAMS * params;
  int_dhx942_dh * dhx = ((void *)0);
  DH * dh = ((void *)0);
  dh = DH_new();
  if (dh == ((void *)0))
    return ((void *)0);
  dhx = d2i_int_dhx(((void *)0), pp, length);
  if (dhx == ((void *)0)) {
    DH_free(dh);
    return ((void *)0);
  }
  if (a != ((void *)0)) {
    DH_free(*a);
    *a = dh;
  }
  params = &dh->params;
  DH_set0_pqg(dh, dhx->p, dhx->q, dhx->g);
  ossl_ffc_params_set0_j(params, dhx->j);
  if (dhx->vparams != ((void *)0)) {
    int counter = (int)BN_get_word(dhx->vparams->counter);
    ossl_ffc_params_set_validate_params(params, dhx->vparams->seed->data, dhx->vparams->seed->length, counter);
    ASN1_BIT_STRING_free(dhx->vparams->seed);
    BN_free(dhx->vparams->counter);
    CRYPTO_free(dhx->vparams, "crypto/dh/dh_asn1.c", 127);
    dhx->vparams = ((void *)0);
  }
  CRYPTO_free(dhx, "crypto/dh/dh_asn1.c", 131);
  DH_clear_flags(dh, 61440);
  DH_set_flags(dh, 4096);
  return dh;
}

c_fn int i2d_DHxparams(const DH * dh, unsigned char * * pp) {
  int ret = 0;
  int_dhx942_dh dhx;
  int_dhvparams dhv = { ((void *)0), ((void *)0) };
  ASN1_BIT_STRING seed;
  size_t seedlen = 0;
  const FFC_PARAMS * params = &dh->params;
  int counter;
  ossl_ffc_params_get0_pqg(params, (const BIGNUM * *)&dhx.p, (const BIGNUM * *)&dhx.q, (const BIGNUM * *)&dhx.g);
  dhx.j = params->j;
  ossl_ffc_params_get_validate_params(params, &seed.data, &seedlen, &counter);
  seed.length = (int)seedlen;
  if (counter != -1 && seed.data != ((void *)0) && seed.length > 0) {
    seed.flags = 8;
    dhv.seed = &seed;
    dhv.counter = BN_new();
    if (dhv.counter == ((void *)0))
      return 0;
    if (!BN_set_word(dhv.counter, (BN_ULONG)counter))
      goto err;
    dhx.vparams = &dhv;
  } else {
    dhx.vparams = ((void *)0);
  }
  ret = i2d_int_dhx(&dhx, pp);
  err:
  BN_free(dhv.counter);
  return ret;
}

c_tu_end sourceTU

end OpenSSL.CryptoDh.DhAsn1
