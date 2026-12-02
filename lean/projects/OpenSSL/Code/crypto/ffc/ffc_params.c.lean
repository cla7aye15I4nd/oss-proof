import C99.DSL

set_option maxRecDepth 2000000
set_option maxHeartbeats 0

namespace OpenSSL.CryptoFfc.FfcParams

open C99

c_tu_begin sourceTU "crypto/ffc/ffc_params.c"


c_typedef unsigned long size_t;

c_pp "extern void * memset(void *, int, size_t) __attribute__((nothrow, nonnull(1)));"
c_proto extern void * memset(void * __s, int __c, size_t __n);

c_global extern const char *const OSSL_PKEY_PARAM_ffc_cofactor;

c_global extern const char *const OSSL_PKEY_PARAM_ffc_digest;

c_global extern const char *const OSSL_PKEY_PARAM_ffc_digest_props;

c_global extern const char *const OSSL_PKEY_PARAM_ffc_g;

c_global extern const char *const OSSL_PKEY_PARAM_ffc_gindex;

c_global extern const char *const OSSL_PKEY_PARAM_ffc_h;

c_global extern const char *const OSSL_PKEY_PARAM_ffc_p;

c_global extern const char *const OSSL_PKEY_PARAM_ffc_pcounter;

c_global extern const char *const OSSL_PKEY_PARAM_ffc_q;

c_global extern const char *const OSSL_PKEY_PARAM_ffc_seed;

c_global extern const char *const OSSL_PKEY_PARAM_ffc_validate_g;

c_global extern const char *const OSSL_PKEY_PARAM_ffc_validate_legacy;

c_global extern const char *const OSSL_PKEY_PARAM_ffc_validate_pq;

c_global extern const char *const OSSL_PKEY_PARAM_group_name;

c_fwd struct bio_st;

c_typedef struct bio_st BIO;

c_fwd struct bignum_st;

c_typedef struct bignum_st BIGNUM;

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

c_proto void * CRYPTO_memdup(const void * str, size_t siz, const char * file, int line);

c_proto void CRYPTO_free(void * ptr, const char * file, int line);

c_proto int BN_get_flags(const BIGNUM * b, int n);

c_proto int BN_cmp(const BIGNUM * a, const BIGNUM * b);

c_proto void BN_free(BIGNUM * a);

c_proto BIGNUM * BN_dup(const BIGNUM * a);

c_proto int BIO_write(BIO * b, const void * data, int dlen);

c_proto int BIO_puts(BIO * bp, const char * buf);

c_proto int BIO_indent(BIO * b, int indent, int max);

c_proto int BIO_printf(BIO * bio, const char * format, ...);

c_proto int ASN1_bn_print(BIO * bp, const char * number, const BIGNUM * num, unsigned char * buf, int off);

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

c_proto void ossl_ffc_params_init(FFC_PARAMS * params);

c_proto void ossl_ffc_params_cleanup(FFC_PARAMS * params);

c_proto int ossl_ffc_params_set_seed(FFC_PARAMS * params, const unsigned char * seed, size_t seedlen);

c_fwd struct dh_named_group_st;

c_typedef struct dh_named_group_st DH_NAMED_GROUP;

c_proto const DH_NAMED_GROUP * ossl_ffc_uid_to_dh_named_group(int uid);

c_proto const char * ossl_ffc_named_group_get_name(const DH_NAMED_GROUP * arg0);

c_proto int ossl_param_build_set_int(OSSL_PARAM_BLD * bld, OSSL_PARAM * p, const char * key, int num);

c_proto int ossl_param_build_set_utf8_string(OSSL_PARAM_BLD * bld, OSSL_PARAM * p, const char * key, const char * buf);

c_proto int ossl_param_build_set_octet_string(OSSL_PARAM_BLD * bld, OSSL_PARAM * p, const char * key, const unsigned char * data, size_t data_len);

c_proto int ossl_param_build_set_bn(OSSL_PARAM_BLD * bld, OSSL_PARAM * p, const char * key, const BIGNUM * bn);

c_pp "__attribute__((unused))"
c_fn static inline void ossl_public_param_free(void * ptr, size_t size) {
  CRYPTO_free(ptr, "include/internal/zeroization.h", 36);
}

c_pp "__attribute__((unused))"
c_fn static inline void ossl_public_bn_free(BIGNUM * bn) {
  BN_free(bn);
}

c_fn void ossl_ffc_params_init(FFC_PARAMS * params) {
  memset(params, 0, (sizeof((*params))));
  params->pcounter = -1;
  params->gindex = -1;
  params->flags = (1 | 2);
}

c_fn void ossl_ffc_params_cleanup(FFC_PARAMS * params) {
  ossl_public_bn_free(params->p);
  ossl_public_bn_free(params->q);
  ossl_public_bn_free(params->g);
  ossl_public_bn_free(params->j);
  ossl_public_param_free(params->seed, params->seedlen);
  ossl_ffc_params_init(params);
}

c_fn void ossl_ffc_params_set0_pqg(FFC_PARAMS * d, BIGNUM * p, BIGNUM * q, BIGNUM * g) {
  if (p != ((void *)0) && p != d->p) {
    ossl_public_bn_free(d->p);
    d->p = p;
  }
  if (q != ((void *)0) && q != d->q) {
    ossl_public_bn_free(d->q);
    d->q = q;
  }
  if (g != ((void *)0) && g != d->g) {
    ossl_public_bn_free(d->g);
    d->g = g;
  }
}

c_fn void ossl_ffc_params_get0_pqg(const FFC_PARAMS * d, const BIGNUM * * p, const BIGNUM * * q, const BIGNUM * * g) {
  if (p != ((void *)0))
    *p = d->p;
  if (q != ((void *)0))
    *q = d->q;
  if (g != ((void *)0))
    *g = d->g;
}

c_fn void ossl_ffc_params_set0_j(FFC_PARAMS * d, BIGNUM * j) {
  ossl_public_bn_free(d->j);
  d->j = ((void *)0);
  if (j != ((void *)0))
    d->j = j;
}

c_fn int ossl_ffc_params_set_seed(FFC_PARAMS * params, const unsigned char * seed, size_t seedlen) {
  if (params->seed != ((void *)0)) {
    if (params->seed == seed)
      return 1;
    ossl_public_param_free(params->seed, params->seedlen);
  }
  if (seed != ((void *)0) && seedlen > 0) {
    params->seed = CRYPTO_memdup((seed), seedlen, "crypto/ffc/ffc_params.c", 86);
    if (params->seed == ((void *)0))
      return 0;
    params->seedlen = seedlen;
  } else {
    params->seed = ((void *)0);
    params->seedlen = 0;
  }
  return 1;
}

c_fn void ossl_ffc_params_set_gindex(FFC_PARAMS * params, int index) {
  params->gindex = index;
}

c_fn void ossl_ffc_params_set_pcounter(FFC_PARAMS * params, int index) {
  params->pcounter = index;
}

c_fn void ossl_ffc_params_set_h(FFC_PARAMS * params, int index) {
  params->h = index;
}

c_fn void ossl_ffc_params_set_flags(FFC_PARAMS * params, unsigned int flags) {
  params->flags = flags;
}

c_fn void ossl_ffc_params_enable_flags(FFC_PARAMS * params, unsigned int flags, int enable) {
  if (enable)
    params->flags |= flags;
  else
    params->flags &= ~flags;
}

c_fn void ossl_ffc_set_digest(FFC_PARAMS * params, const char * alg, const char * props) {
  params->mdname = alg;
  params->mdprops = props;
}

c_fn int ossl_ffc_params_set_validate_params(FFC_PARAMS * params, const unsigned char * seed, size_t seedlen, int counter) {
  if (!ossl_ffc_params_set_seed(params, seed, seedlen))
    return 0;
  params->pcounter = counter;
  return 1;
}

c_fn void ossl_ffc_params_get_validate_params(const FFC_PARAMS * params, unsigned char * * seed, size_t * seedlen, int * pcounter) {
  if (seed != ((void *)0))
    *seed = params->seed;
  if (seedlen != ((void *)0))
    *seedlen = params->seedlen;
  if (pcounter != ((void *)0))
    *pcounter = params->pcounter;
}

c_fn static int ffc_bn_cpy(BIGNUM * * dst, const BIGNUM * src) {
  BIGNUM * a;
  if (src == ((void *)0))
    a = ((void *)0);
  else
    if (BN_get_flags(src, 2) && !BN_get_flags(src, 1))
      a = (BIGNUM *)src;
    else
      if ((a = BN_dup(src)) == ((void *)0))
        return 0;
  ossl_public_bn_free(*dst);
  *dst = a;
  return 1;
}

c_fn int ossl_ffc_params_copy(FFC_PARAMS * dst, const FFC_PARAMS * src) {
  if (!ffc_bn_cpy(&dst->p, src->p) || !ffc_bn_cpy(&dst->g, src->g) || !ffc_bn_cpy(&dst->q, src->q) || !ffc_bn_cpy(&dst->j, src->j)) {
    ossl_ffc_params_cleanup(dst);
    return 0;
  }
  dst->mdname = src->mdname;
  dst->mdprops = src->mdprops;
  ossl_public_param_free(dst->seed, dst->seedlen);
  dst->seedlen = src->seedlen;
  if (src->seed != ((void *)0)) {
    dst->seed = CRYPTO_memdup((src->seed), src->seedlen, "crypto/ffc/ffc_params.c", 189);
    if (dst->seed == ((void *)0)) {
      ossl_ffc_params_cleanup(dst);
      return 0;
    }
  } else {
    dst->seed = ((void *)0);
  }
  dst->nid = src->nid;
  dst->pcounter = src->pcounter;
  dst->h = src->h;
  dst->gindex = src->gindex;
  dst->flags = src->flags;
  dst->keylength = src->keylength;
  return 1;
}

c_fn int ossl_ffc_params_cmp(const FFC_PARAMS * a, const FFC_PARAMS * b, int ignore_q) {
  return BN_cmp(a->p, b->p) == 0 && BN_cmp(a->g, b->g) == 0 && (ignore_q || BN_cmp(a->q, b->q) == 0);
}

c_fn int ossl_ffc_params_todata(const FFC_PARAMS * ffc, OSSL_PARAM_BLD * bld, const FFC_OSSL_PARAMS * pp) {
  int test_flags;
  if (ffc->p != ((void *)0) && !ossl_param_build_set_bn(bld, (pp == ((void *)0) ? ((void *)0) : pp->p), OSSL_PKEY_PARAM_ffc_p, ffc->p))
    return 0;
  if (ffc->q != ((void *)0) && !ossl_param_build_set_bn(bld, (pp == ((void *)0) ? ((void *)0) : pp->q), OSSL_PKEY_PARAM_ffc_q, ffc->q))
    return 0;
  if (ffc->g != ((void *)0) && !ossl_param_build_set_bn(bld, (pp == ((void *)0) ? ((void *)0) : pp->g), OSSL_PKEY_PARAM_ffc_g, ffc->g))
    return 0;
  if (ffc->j != ((void *)0) && !ossl_param_build_set_bn(bld, (pp == ((void *)0) ? ((void *)0) : pp->cofactor), OSSL_PKEY_PARAM_ffc_cofactor, ffc->j))
    return 0;
  if (!ossl_param_build_set_int(bld, (pp == ((void *)0) ? ((void *)0) : pp->g_index), OSSL_PKEY_PARAM_ffc_gindex, ffc->gindex))
    return 0;
  if (!ossl_param_build_set_int(bld, (pp == ((void *)0) ? ((void *)0) : pp->p_counter), OSSL_PKEY_PARAM_ffc_pcounter, ffc->pcounter))
    return 0;
  if (!ossl_param_build_set_int(bld, (pp == ((void *)0) ? ((void *)0) : pp->h), OSSL_PKEY_PARAM_ffc_h, ffc->h))
    return 0;
  if (ffc->seed != ((void *)0) && !ossl_param_build_set_octet_string(bld, (pp == ((void *)0) ? ((void *)0) : pp->seed), OSSL_PKEY_PARAM_ffc_seed, ffc->seed, ffc->seedlen))
    return 0;
  if (ffc->nid != 0) {
    const DH_NAMED_GROUP * group = ossl_ffc_uid_to_dh_named_group(ffc->nid);
    const char * name = ossl_ffc_named_group_get_name(group);
    if (name == ((void *)0) || !ossl_param_build_set_utf8_string(bld, (pp == ((void *)0) ? ((void *)0) : pp->group_name), OSSL_PKEY_PARAM_group_name, name))
      return 0;
  }
  test_flags = ((ffc->flags & 1) != 0);
  if (!ossl_param_build_set_int(bld, (pp == ((void *)0) ? ((void *)0) : pp->validate_pq), OSSL_PKEY_PARAM_ffc_validate_pq, test_flags))
    return 0;
  test_flags = ((ffc->flags & 2) != 0);
  if (!ossl_param_build_set_int(bld, (pp == ((void *)0) ? ((void *)0) : pp->validate_g), OSSL_PKEY_PARAM_ffc_validate_g, test_flags))
    return 0;
  test_flags = ((ffc->flags & 4) != 0);
  if (!ossl_param_build_set_int(bld, (pp == ((void *)0) ? ((void *)0) : pp->validate_legacy), OSSL_PKEY_PARAM_ffc_validate_legacy, test_flags))
    return 0;
  if (ffc->mdname != ((void *)0) && !ossl_param_build_set_utf8_string(bld, (pp == ((void *)0) ? ((void *)0) : pp->digest), OSSL_PKEY_PARAM_ffc_digest, ffc->mdname))
    return 0;
  if (ffc->mdprops != ((void *)0) && !ossl_param_build_set_utf8_string(bld, (pp == ((void *)0) ? ((void *)0) : pp->propq), OSSL_PKEY_PARAM_ffc_digest_props, ffc->mdprops))
    return 0;
  return 1;
}

c_fn int ossl_ffc_params_print(BIO * bp, const FFC_PARAMS * ffc, int indent) {
  if (!ASN1_bn_print(bp, "prime P:", ffc->p, ((void *)0), indent))
    goto err;
  if (!ASN1_bn_print(bp, "generator G:", ffc->g, ((void *)0), indent))
    goto err;
  if (ffc->q != ((void *)0) && !ASN1_bn_print(bp, "subgroup order Q:", ffc->q, ((void *)0), indent))
    goto err;
  if (ffc->j != ((void *)0) && !ASN1_bn_print(bp, "subgroup factor:", ffc->j, ((void *)0), indent))
    goto err;
  if (ffc->seed != ((void *)0)) {
    size_t i;
    if (!BIO_indent(bp, indent, 128) || BIO_puts(bp, "seed:") <= 0)
      goto err;
    for (i = 0; i < ffc->seedlen; i++) {
      if ((i % 16) == 0) {
        if (BIO_puts(bp, "\x0a") <= 0 || !BIO_indent(bp, indent + 4, 128))
          goto err;
      }
      if (BIO_printf(bp, "%02x%s", ffc->seed[i], ((i + 1) == ffc->seedlen) ? "" : ":") <= 0)
        goto err;
    }
    if (BIO_write(bp, "\x0a", 1) <= 0)
      return 0;
  }
  if (ffc->pcounter != -1) {
    if (!BIO_indent(bp, indent, 128) || BIO_printf(bp, "counter: %d\x0a", ffc->pcounter) <= 0)
      goto err;
  }
  return 1;
  err:
  return 0;
}

c_tu_end sourceTU

end OpenSSL.CryptoFfc.FfcParams
