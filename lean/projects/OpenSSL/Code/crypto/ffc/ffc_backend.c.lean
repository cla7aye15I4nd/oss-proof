import C99.DSL

set_option maxRecDepth 2000000
set_option maxHeartbeats 0

namespace OpenSSL.CryptoFfc.FfcBackend

open C99

c_tu_begin sourceTU "crypto/ffc/ffc_backend.c"


c_typedef unsigned long size_t;

c_fwd struct bignum_st;

c_typedef struct bignum_st BIGNUM;

c_fwd struct ossl_param_st;

c_typedef struct ossl_param_st OSSL_PARAM;

c_struct ossl_param_st {
  const char * key;
  unsigned int data_type;
  void * data;
  size_t data_size;
  size_t return_size;
};

c_proto void BN_free(BIGNUM * a);

c_proto const OSSL_PARAM * OSSL_PARAM_locate_const(const OSSL_PARAM * p, const char * key);

c_proto int OSSL_PARAM_get_int(const OSSL_PARAM * p, int * val);

c_proto int OSSL_PARAM_get_BN(const OSSL_PARAM * p, BIGNUM * * val);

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

c_proto void ossl_ffc_params_set0_pqg(FFC_PARAMS * params, BIGNUM * p, BIGNUM * q, BIGNUM * g);

c_proto void ossl_ffc_params_set0_j(FFC_PARAMS * d, BIGNUM * j);

c_proto int ossl_ffc_params_set_seed(FFC_PARAMS * params, const unsigned char * seed, size_t seedlen);

c_proto void ossl_ffc_params_enable_flags(FFC_PARAMS * params, unsigned int flags, int enable);

c_proto void ossl_ffc_set_digest(FFC_PARAMS * params, const char * alg, const char * props);

c_fwd struct dh_named_group_st;

c_typedef struct dh_named_group_st DH_NAMED_GROUP;

c_proto const DH_NAMED_GROUP * ossl_ffc_name_to_dh_named_group(const char * name);

c_proto int ossl_ffc_named_group_set(FFC_PARAMS * ffc, const DH_NAMED_GROUP * group);

c_fn int ossl_ffc_params_fromdata(FFC_PARAMS * ffc, const OSSL_PARAM * params) {
  const OSSL_PARAM * prm;
  const OSSL_PARAM * param_p;
  const OSSL_PARAM * param_q;
  const OSSL_PARAM * param_g;
  BIGNUM * p = ((void *)0);
  BIGNUM * q = ((void *)0);
  BIGNUM * g = ((void *)0);
  BIGNUM * j = ((void *)0);
  int i;
  prm = OSSL_PARAM_locate_const(params, "group");
  if (prm != ((void *)0)) {
    const DH_NAMED_GROUP * group = ((void *)0);
    if (prm->data_type != 4 || prm->data == ((void *)0) || (group = ossl_ffc_name_to_dh_named_group(prm->data)) == ((void *)0) || !ossl_ffc_named_group_set(ffc, group))
      goto err;
  }
  param_p = OSSL_PARAM_locate_const(params, "p");
  param_g = OSSL_PARAM_locate_const(params, "g");
  param_q = OSSL_PARAM_locate_const(params, "q");
  if ((param_p != ((void *)0) && !OSSL_PARAM_get_BN(param_p, &p)) || (param_q != ((void *)0) && !OSSL_PARAM_get_BN(param_q, &q)) || (param_g != ((void *)0) && !OSSL_PARAM_get_BN(param_g, &g)))
    goto err;
  prm = OSSL_PARAM_locate_const(params, "gindex");
  if (prm != ((void *)0)) {
    if (!OSSL_PARAM_get_int(prm, &i))
      goto err;
    ffc->gindex = i;
  }
  prm = OSSL_PARAM_locate_const(params, "pcounter");
  if (prm != ((void *)0)) {
    if (!OSSL_PARAM_get_int(prm, &i))
      goto err;
    ffc->pcounter = i;
  }
  prm = OSSL_PARAM_locate_const(params, "j");
  if (prm != ((void *)0) && !OSSL_PARAM_get_BN(prm, &j))
    goto err;
  prm = OSSL_PARAM_locate_const(params, "hindex");
  if (prm != ((void *)0)) {
    if (!OSSL_PARAM_get_int(prm, &i))
      goto err;
    ffc->h = i;
  }
  prm = OSSL_PARAM_locate_const(params, "seed");
  if (prm != ((void *)0)) {
    if (prm->data_type != 5 || !ossl_ffc_params_set_seed(ffc, prm->data, prm->data_size))
      goto err;
  }
  prm = OSSL_PARAM_locate_const(params, "validate-pq");
  if (prm != ((void *)0)) {
    if (!OSSL_PARAM_get_int(prm, &i))
      goto err;
    ossl_ffc_params_enable_flags(ffc, 1, i);
  }
  prm = OSSL_PARAM_locate_const(params, "validate-g");
  if (prm != ((void *)0)) {
    if (!OSSL_PARAM_get_int(prm, &i))
      goto err;
    ossl_ffc_params_enable_flags(ffc, 2, i);
  }
  prm = OSSL_PARAM_locate_const(params, "validate-legacy");
  if (prm != ((void *)0)) {
    if (!OSSL_PARAM_get_int(prm, &i))
      goto err;
    ossl_ffc_params_enable_flags(ffc, 4, i);
  }
  prm = OSSL_PARAM_locate_const(params, "digest");
  if (prm != ((void *)0)) {
    const OSSL_PARAM * p1;
    const char * props = ((void *)0);
    if (prm->data_type != 4)
      goto err;
    p1 = OSSL_PARAM_locate_const(params, "properties");
    if (p1 != ((void *)0)) {
      if (p1->data_type != 4)
        goto err;
      props = p1->data;
    }
    ossl_ffc_set_digest(ffc, prm->data, props);
  }
  ossl_ffc_params_set0_pqg(ffc, p, q, g);
  ossl_ffc_params_set0_j(ffc, j);
  return 1;
  err:
  BN_free(j);
  BN_free(p);
  BN_free(q);
  BN_free(g);
  return 0;
}

c_tu_end sourceTU

end OpenSSL.CryptoFfc.FfcBackend
