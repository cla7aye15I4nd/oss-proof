import C99.DSL

set_option maxRecDepth 2000000
set_option maxHeartbeats 0

namespace OpenSSL.CryptoFfc.FfcDh

open C99

c_tu_begin sourceTU "crypto/ffc/ffc_dh.c"


c_typedef unsigned long size_t;

c_typedef int __int32_t;

c_typedef __int32_t int32_t;

c_fwd struct bignum_st;

c_typedef struct bignum_st BIGNUM;

c_proto int OPENSSL_strcasecmp(const char * s1, const char * s2);

c_proto int BN_cmp(const BIGNUM * a, const BIGNUM * b);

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

c_fwd struct dh_named_group_st;

c_typedef struct dh_named_group_st DH_NAMED_GROUP;

c_global extern const BIGNUM ossl_bignum_dh1024_160_p;

c_global extern const BIGNUM ossl_bignum_dh1024_160_q;

c_global extern const BIGNUM ossl_bignum_dh1024_160_g;

c_global extern const BIGNUM ossl_bignum_dh2048_224_p;

c_global extern const BIGNUM ossl_bignum_dh2048_224_q;

c_global extern const BIGNUM ossl_bignum_dh2048_224_g;

c_global extern const BIGNUM ossl_bignum_dh2048_256_p;

c_global extern const BIGNUM ossl_bignum_dh2048_256_q;

c_global extern const BIGNUM ossl_bignum_dh2048_256_g;

c_global extern const BIGNUM ossl_bignum_const_2;

c_global extern const BIGNUM ossl_bignum_ffdhe2048_p;

c_global extern const BIGNUM ossl_bignum_ffdhe3072_p;

c_global extern const BIGNUM ossl_bignum_ffdhe4096_p;

c_global extern const BIGNUM ossl_bignum_ffdhe6144_p;

c_global extern const BIGNUM ossl_bignum_ffdhe8192_p;

c_global extern const BIGNUM ossl_bignum_ffdhe2048_q;

c_global extern const BIGNUM ossl_bignum_ffdhe3072_q;

c_global extern const BIGNUM ossl_bignum_ffdhe4096_q;

c_global extern const BIGNUM ossl_bignum_ffdhe6144_q;

c_global extern const BIGNUM ossl_bignum_ffdhe8192_q;

c_global extern const BIGNUM ossl_bignum_modp_1536_p;

c_global extern const BIGNUM ossl_bignum_modp_2048_p;

c_global extern const BIGNUM ossl_bignum_modp_3072_p;

c_global extern const BIGNUM ossl_bignum_modp_4096_p;

c_global extern const BIGNUM ossl_bignum_modp_6144_p;

c_global extern const BIGNUM ossl_bignum_modp_8192_p;

c_global extern const BIGNUM ossl_bignum_modp_1536_q;

c_global extern const BIGNUM ossl_bignum_modp_2048_q;

c_global extern const BIGNUM ossl_bignum_modp_3072_q;

c_global extern const BIGNUM ossl_bignum_modp_4096_q;

c_global extern const BIGNUM ossl_bignum_modp_6144_q;

c_global extern const BIGNUM ossl_bignum_modp_8192_q;

c_struct dh_named_group_st {
  const char * name;
  int uid;
  int32_t nbits;
  int keylength;
  const BIGNUM * p;
  const BIGNUM * q;
  const BIGNUM * g;
};

c_global static const DH_NAMED_GROUP dh_named_groups[14] = {
  { "ffdhe2048", 1126, 2048, 225, &ossl_bignum_ffdhe2048_p, &ossl_bignum_ffdhe2048_q, &ossl_bignum_const_2 }, { "ffdhe3072", 1127, 3072, 275, &ossl_bignum_ffdhe3072_p, &ossl_bignum_ffdhe3072_q, &ossl_bignum_const_2 }, { "ffdhe4096", 1128, 4096, 325, &ossl_bignum_ffdhe4096_p, &ossl_bignum_ffdhe4096_q, &ossl_bignum_const_2 }, { "ffdhe6144", 1129, 6144, 375, &ossl_bignum_ffdhe6144_p, &ossl_bignum_ffdhe6144_q, &ossl_bignum_const_2 }, { "ffdhe8192", 1130, 8192, 400, &ossl_bignum_ffdhe8192_p, &ossl_bignum_ffdhe8192_q, &ossl_bignum_const_2 }, { "modp_1536", 1212, 1536, 200, &ossl_bignum_modp_1536_p, &ossl_bignum_modp_1536_q, &ossl_bignum_const_2 }, { "modp_2048", 1213, 2048, 225, &ossl_bignum_modp_2048_p, &ossl_bignum_modp_2048_q, &ossl_bignum_const_2 }, { "modp_3072", 1214, 3072, 275, &ossl_bignum_modp_3072_p, &ossl_bignum_modp_3072_q, &ossl_bignum_const_2 },
  { "modp_4096", 1215, 4096, 325, &ossl_bignum_modp_4096_p, &ossl_bignum_modp_4096_q, &ossl_bignum_const_2 }, { "modp_6144", 1216, 6144, 375, &ossl_bignum_modp_6144_p, &ossl_bignum_modp_6144_q, &ossl_bignum_const_2 }, { "modp_8192", 1217, 8192, 400, &ossl_bignum_modp_8192_p, &ossl_bignum_modp_8192_q, &ossl_bignum_const_2 }, { "dh_1024_160", 1, 1024, 0, &ossl_bignum_dh1024_160_p, &ossl_bignum_dh1024_160_q, &ossl_bignum_dh1024_160_g }, { "dh_2048_224", 2, 2048, 0, &ossl_bignum_dh2048_224_p, &ossl_bignum_dh2048_224_q, &ossl_bignum_dh2048_224_g }, { "dh_2048_256", 3, 2048, 0, &ossl_bignum_dh2048_256_p, &ossl_bignum_dh2048_256_q, &ossl_bignum_dh2048_256_g }
};

c_fn const DH_NAMED_GROUP * ossl_ffc_name_to_dh_named_group(const char * name) {
  size_t i;
  for (i = 0; i < ((sizeof((dh_named_groups))) / (sizeof(((dh_named_groups)[0])))); ++i) {
    if (OPENSSL_strcasecmp(dh_named_groups[i].name, name) == 0)
      return &dh_named_groups[i];
  }
  return ((void *)0);
}

c_fn const DH_NAMED_GROUP * ossl_ffc_uid_to_dh_named_group(int uid) {
  size_t i;
  for (i = 0; i < ((sizeof((dh_named_groups))) / (sizeof(((dh_named_groups)[0])))); ++i) {
    if (dh_named_groups[i].uid == uid)
      return &dh_named_groups[i];
  }
  return ((void *)0);
}

c_fn const DH_NAMED_GROUP * ossl_ffc_numbers_to_dh_named_group(const BIGNUM * p, const BIGNUM * q, const BIGNUM * g) {
  size_t i;
  for (i = 0; i < ((sizeof((dh_named_groups))) / (sizeof(((dh_named_groups)[0])))); ++i) {
    if (BN_cmp(p, dh_named_groups[i].p) == 0 && BN_cmp(g, dh_named_groups[i].g) == 0 && (q == ((void *)0) || BN_cmp(q, dh_named_groups[i].q) == 0))
      return &dh_named_groups[i];
  }
  return ((void *)0);
}

c_fn int ossl_ffc_named_group_get_uid(const DH_NAMED_GROUP * group) {
  if (group == ((void *)0))
    return 0;
  return group->uid;
}

c_fn const char * ossl_ffc_named_group_get_name(const DH_NAMED_GROUP * group) {
  if (group == ((void *)0))
    return ((void *)0);
  return group->name;
}

c_fn int ossl_ffc_named_group_get_keylength(const DH_NAMED_GROUP * group) {
  if (group == ((void *)0))
    return 0;
  return group->keylength;
}

c_fn const BIGNUM * ossl_ffc_named_group_get_q(const DH_NAMED_GROUP * group) {
  if (group == ((void *)0))
    return ((void *)0);
  return group->q;
}

c_fn int ossl_ffc_named_group_set(FFC_PARAMS * ffc, const DH_NAMED_GROUP * group) {
  if (ffc == ((void *)0) || group == ((void *)0))
    return 0;
  ossl_ffc_params_set0_pqg(ffc, (BIGNUM *)group->p, (BIGNUM *)group->q, (BIGNUM *)group->g);
  ffc->keylength = group->keylength;
  ffc->nid = 0;
  return 1;
}

c_tu_end sourceTU

end OpenSSL.CryptoFfc.FfcDh
