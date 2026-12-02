import C99.DSL

set_option maxRecDepth 2000000
set_option maxHeartbeats 0

namespace OpenSSL.CryptoAsn1.XAlgor

open C99

c_tu_begin sourceTU "crypto/asn1/x_algor.c"


c_typedef unsigned long size_t;

c_fwd struct ossl_provider_st;

c_typedef struct ossl_provider_st OSSL_PROVIDER;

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

c_fwd struct evp_md_st;

c_typedef struct evp_md_st EVP_MD;

c_fwd struct X509_algor_st;

c_typedef struct X509_algor_st X509_ALGOR;

c_fwd struct ossl_param_st;

c_typedef struct ossl_param_st OSSL_PARAM;

c_struct ossl_param_st {
  const char * key;
  unsigned int data_type;
  void * data;
  size_t data_size;
  size_t return_size;
};

c_typedef_fn void * OSSL_FUNC_digest_newctx_fn(void *);

c_typedef_fn int OSSL_FUNC_digest_init_fn(void *, const OSSL_PARAM *);

c_typedef_fn int OSSL_FUNC_digest_update_fn(void *, const unsigned char *, size_t);

c_typedef_fn int OSSL_FUNC_digest_final_fn(void *, unsigned char *, size_t *, size_t);

c_typedef_fn int OSSL_FUNC_digest_squeeze_fn(void *, unsigned char *, size_t *, size_t);

c_typedef_fn int OSSL_FUNC_digest_digest_fn(void *, const unsigned char *, size_t, unsigned char *, size_t *, size_t);

c_typedef_fn void OSSL_FUNC_digest_freectx_fn(void *);

c_typedef_fn void * OSSL_FUNC_digest_dupctx_fn(void *);

c_typedef_fn void OSSL_FUNC_digest_copyctx_fn(void *, void *);

c_typedef_fn int OSSL_FUNC_digest_get_params_fn(OSSL_PARAM *);

c_typedef_fn int OSSL_FUNC_digest_set_ctx_params_fn(void *, const OSSL_PARAM *);

c_typedef_fn int OSSL_FUNC_digest_get_ctx_params_fn(void *, OSSL_PARAM *);

c_typedef_fn const OSSL_PARAM * OSSL_FUNC_digest_gettable_params_fn(void *);

c_typedef_fn const OSSL_PARAM * OSSL_FUNC_digest_settable_ctx_params_fn(void *, void *);

c_typedef_fn const OSSL_PARAM * OSSL_FUNC_digest_gettable_ctx_params_fn(void *, void *);

c_typedef_fn int OSSL_FUNC_digest_serialize_fn(void *, unsigned char *, size_t *);

c_typedef_fn int OSSL_FUNC_digest_deserialize_fn(void *, const unsigned char *, size_t);

c_fwd struct stack_st_X509_ALGOR;

c_fwd struct ASN1_TEMPLATE_st;

c_typedef struct ASN1_TEMPLATE_st ASN1_TEMPLATE;

c_fwd struct ASN1_VALUE_st;

c_typedef struct ASN1_VALUE_st ASN1_VALUE;

c_typedef_fn const ASN1_ITEM * ASN1_ITEM_EXP(void);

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

c_proto extern ASN1_TYPE * ASN1_TYPE_new(void);

c_proto extern void ASN1_TYPE_free(ASN1_TYPE * a);

c_proto extern const ASN1_ITEM * ASN1_ANY_it(void);

c_proto void ASN1_TYPE_set(ASN1_TYPE * a, int type, void * value);

c_proto int ASN1_TYPE_set1(ASN1_TYPE * a, int type, const void * value);

c_proto int ASN1_TYPE_cmp(const ASN1_TYPE * a, const ASN1_TYPE * b);

c_proto void * ASN1_TYPE_unpack_sequence(const ASN1_ITEM * it, const ASN1_TYPE * t);

c_proto void ASN1_OBJECT_free(ASN1_OBJECT * a);

c_proto extern const ASN1_ITEM * ASN1_OBJECT_it(void);

c_proto void ASN1_STRING_free(ASN1_STRING * a);

c_proto void * ASN1_item_dup(const ASN1_ITEM * it, const void * x);

c_proto ASN1_STRING * ASN1_item_pack(void * obj, const ASN1_ITEM * it, ASN1_OCTET_STRING * * oct);

c_proto ASN1_VALUE * ASN1_item_new(const ASN1_ITEM * it);

c_proto void ASN1_item_free(ASN1_VALUE * val, const ASN1_ITEM * it);

c_proto ASN1_VALUE * ASN1_item_d2i(ASN1_VALUE * * val, const unsigned char * * in, long len, const ASN1_ITEM * it);

c_proto int ASN1_item_i2d(const ASN1_VALUE * val, unsigned char * * out, const ASN1_ITEM * it);

c_proto extern ASN1_OBJECT * OBJ_dup(const ASN1_OBJECT * a);

c_proto ASN1_OBJECT * OBJ_nid2obj(int n);

c_proto const char * OBJ_nid2sn(int n);

c_proto int OBJ_obj2nid(const ASN1_OBJECT * o);

c_proto ASN1_OBJECT * OBJ_txt2obj(const char * s, int no_name);

c_proto int OBJ_cmp(const ASN1_OBJECT * a, const ASN1_OBJECT * b);

c_proto int EVP_MD_get_type(const EVP_MD * md);

c_proto const char * EVP_MD_get0_name(const EVP_MD * md);

c_proto int EVP_MD_is_a(const EVP_MD * md, const char * name);

c_proto const EVP_MD * EVP_sha1(void);

c_proto const EVP_MD * EVP_get_digestbyname(const char * name);

c_struct X509_algor_st {
  ASN1_OBJECT * algorithm;
  ASN1_TYPE * parameter;
};

c_typedef struct stack_st_X509_ALGOR X509_ALGORS;

c_proto int X509_ALGOR_set0(X509_ALGOR * alg, ASN1_OBJECT * aobj, int ptype, void * pval);

c_proto int X509_ALGOR_set_md(X509_ALGOR * alg, const EVP_MD * md);

c_proto extern X509_ALGOR * X509_ALGOR_new(void);

c_proto extern void X509_ALGOR_free(X509_ALGOR * a);

c_proto extern const ASN1_ITEM * X509_ALGOR_it(void);

c_proto extern const ASN1_ITEM * X509_ALGORS_it(void);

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

c_proto void ERR_new(void);

c_proto void ERR_set_debug(const char * file, int line, const char * func);

c_proto void ERR_set_error(int lib, int reason, const char * fmt, ...);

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

c_proto int ossl_x509_algor_new_from_md(X509_ALGOR * * palg, const EVP_MD * md);

c_proto X509_ALGOR * ossl_X509_ALGOR_from_nid(int nid, int ptype, void * pval);

c_typedef struct {
  _Atomic(int) val;
} CRYPTO_REF_COUNT;

c_struct evp_md_st {
  int type;
  int pkey_type;
  int md_size;
  unsigned long flags;
  int origin;
  int block_size;
  int name_id;
  char * type_name;
  const char * description;
  OSSL_PROVIDER * prov;
  CRYPTO_REF_COUNT refcnt;
  OSSL_FUNC_digest_newctx_fn * newctx;
  OSSL_FUNC_digest_init_fn * dinit;
  OSSL_FUNC_digest_update_fn * dupdate;
  OSSL_FUNC_digest_final_fn * dfinal;
  OSSL_FUNC_digest_squeeze_fn * dsqueeze;
  OSSL_FUNC_digest_digest_fn * digest;
  OSSL_FUNC_digest_freectx_fn * freectx;
  OSSL_FUNC_digest_copyctx_fn * copyctx;
  OSSL_FUNC_digest_dupctx_fn * dupctx;
  OSSL_FUNC_digest_get_params_fn * get_params;
  OSSL_FUNC_digest_set_ctx_params_fn * set_ctx_params;
  OSSL_FUNC_digest_get_ctx_params_fn * get_ctx_params;
  OSSL_FUNC_digest_gettable_params_fn * gettable_params;
  OSSL_FUNC_digest_settable_ctx_params_fn * settable_ctx_params;
  OSSL_FUNC_digest_gettable_ctx_params_fn * gettable_ctx_params;
  OSSL_FUNC_digest_serialize_fn * serialize;
  OSSL_FUNC_digest_deserialize_fn * deserialize;
};

c_global static const ASN1_TEMPLATE X509_ALGOR_seq_tt[2] = { { (0), (0), __builtin_offsetof(X509_ALGOR, algorithm), "algorithm", (ASN1_OBJECT_it) }, { ((1)), (0), __builtin_offsetof(X509_ALGOR, parameter), "parameter", (ASN1_ANY_it) } };

c_fn const ASN1_ITEM * X509_ALGOR_it(void) {
  static const ASN1_ITEM local_it = { 1, 16, X509_ALGOR_seq_tt, (sizeof((X509_ALGOR_seq_tt))) / (sizeof(ASN1_TEMPLATE)), ((void *)0), (sizeof(X509_ALGOR)), "X509_ALGOR" };
  return &local_it;
}

c_global static const ASN1_TEMPLATE X509_ALGORS_item_tt = { ((2 << 1)), (0), 0, "algorithms", (X509_ALGOR_it) };

c_fn const ASN1_ITEM * X509_ALGORS_it(void) {
  static const ASN1_ITEM local_it = { 0, -1, &X509_ALGORS_item_tt, 0, ((void *)0), 0, "X509_ALGORS" };
  return &local_it;
}

c_fn X509_ALGOR * d2i_X509_ALGOR(X509_ALGOR * * a, const unsigned char * * in, long len) {
  return (X509_ALGOR *)ASN1_item_d2i((ASN1_VALUE * *)a, in, len, (X509_ALGOR_it()));
}

c_fn int i2d_X509_ALGOR(const X509_ALGOR * a, unsigned char * * out) {
  return ASN1_item_i2d((const ASN1_VALUE *)a, out, (X509_ALGOR_it()));
}

c_fn X509_ALGOR * X509_ALGOR_new(void) {
  return (X509_ALGOR *)ASN1_item_new((X509_ALGOR_it()));
}

c_fn void X509_ALGOR_free(X509_ALGOR * a) {
  ASN1_item_free((ASN1_VALUE *)a, (X509_ALGOR_it()));
}

c_fn X509_ALGORS * d2i_X509_ALGORS(X509_ALGORS * * a, const unsigned char * * in, long len) {
  return (X509_ALGORS *)ASN1_item_d2i((ASN1_VALUE * *)a, in, len, (X509_ALGORS_it()));
}

c_fn int i2d_X509_ALGORS(const X509_ALGORS * a, unsigned char * * out) {
  return ASN1_item_i2d((const ASN1_VALUE *)a, out, (X509_ALGORS_it()));
}

c_fn X509_ALGOR * X509_ALGOR_dup(const X509_ALGOR * x) {
  return ASN1_item_dup((X509_ALGOR_it()), x);
}

c_fn int X509_ALGOR_set0(X509_ALGOR * alg, ASN1_OBJECT * aobj, int ptype, void * pval) {
  if (alg == ((void *)0))
    return 0;
  if (ptype != -1 && alg->parameter == ((void *)0) && (alg->parameter = ASN1_TYPE_new()) == ((void *)0))
    return 0;
  ASN1_OBJECT_free(alg->algorithm);
  alg->algorithm = aobj;
  if (ptype == 0)
    return 1;
  if (ptype == -1) {
    ASN1_TYPE_free(alg->parameter);
    alg->parameter = ((void *)0);
  } else
    ASN1_TYPE_set(alg->parameter, ptype, pval);
  return 1;
}

c_fn X509_ALGOR * ossl_X509_ALGOR_from_nid(int nid, int ptype, void * pval) {
  ASN1_OBJECT * algo = OBJ_nid2obj(nid);
  X509_ALGOR * alg = ((void *)0);
  if (algo == ((void *)0))
    return ((void *)0);
  if ((alg = X509_ALGOR_new()) == ((void *)0))
    goto err;
  if (X509_ALGOR_set0(alg, algo, ptype, pval))
    return alg;
  alg->algorithm = ((void *)0);
  err:
  X509_ALGOR_free(alg);
  return ((void *)0);
}

c_fn void X509_ALGOR_get0(const ASN1_OBJECT * * paobj, int * pptype, const void * * ppval, const X509_ALGOR * algor) {
  if (paobj)
    *paobj = algor->algorithm;
  if (pptype) {
    if (algor->parameter == ((void *)0)) {
      *pptype = -1;
      return;
    } else
      *pptype = algor->parameter->type;
    if (ppval)
      *ppval = algor->parameter->value.ptr;
  }
}

c_fn int X509_ALGOR_set_md(X509_ALGOR * alg, const EVP_MD * md) {
  int type;
  int md_type;
  ASN1_OBJECT * obj;
  if (alg == ((void *)0) || md == ((void *)0))
    return 0;
  type = md->flags & 8 ? -1 : 5;
  md_type = EVP_MD_get_type(md);
  obj = (md_type == 0) ? OBJ_txt2obj(EVP_MD_get0_name(md), 0) : OBJ_nid2obj(md_type);
  if (obj == ((void *)0))
    return 0;
  if (!X509_ALGOR_set0(alg, obj, type, ((void *)0))) {
    ASN1_OBJECT_free(obj);
    return 0;
  }
  return 1;
}

c_fn int X509_ALGOR_cmp(const X509_ALGOR * a, const X509_ALGOR * b) {
  int rv;
  rv = OBJ_cmp(a->algorithm, b->algorithm);
  if (rv)
    return rv;
  if (!a->parameter && !b->parameter)
    return 0;
  return ASN1_TYPE_cmp(a->parameter, b->parameter);
}

c_fn int X509_ALGOR_copy(X509_ALGOR * dest, const X509_ALGOR * src) {
  if (src == ((void *)0) || dest == ((void *)0))
    return 0;
  if (dest->algorithm)
    ASN1_OBJECT_free(dest->algorithm);
  dest->algorithm = ((void *)0);
  if (dest->parameter)
    ASN1_TYPE_free(dest->parameter);
  dest->parameter = ((void *)0);
  if (src->algorithm)
    if ((dest->algorithm = OBJ_dup(src->algorithm)) == ((void *)0))
      return 0;
  if (src->parameter != ((void *)0)) {
    dest->parameter = ASN1_TYPE_new();
    if (dest->parameter == ((void *)0))
      return 0;
    if (ASN1_TYPE_set1(dest->parameter, src->parameter->type, src->parameter->value.ptr) == 0)
      return 0;
  }
  return 1;
}

c_fn int ossl_x509_algor_new_from_md(X509_ALGOR * * palg, const EVP_MD * md) {
  X509_ALGOR * alg;
  if (md == ((void *)0) || EVP_MD_is_a(md, "SHA1"))
    return 1;
  if ((alg = X509_ALGOR_new()) == ((void *)0))
    return 0;
  if (!X509_ALGOR_set_md(alg, md)) {
    X509_ALGOR_free(alg);
    return 0;
  }
  *palg = alg;
  return 1;
}

c_fn const EVP_MD * ossl_x509_algor_get_md(X509_ALGOR * alg) {
  const EVP_MD * md;
  if (alg == ((void *)0))
    return EVP_sha1();
  md = EVP_get_digestbyname(OBJ_nid2sn(OBJ_obj2nid(alg->algorithm)));
  if (md == ((void *)0))
    (ERR_new(), ERR_set_debug("crypto/asn1/x_algor.c", 183, __func__), ERR_set_error)((13), (229), ((void *)0));
  return md;
}

c_fn X509_ALGOR * ossl_x509_algor_mgf1_decode(X509_ALGOR * alg) {
  if (OBJ_obj2nid(alg->algorithm) != 911)
    return ((void *)0);
  return ASN1_TYPE_unpack_sequence((X509_ALGOR_it()), alg->parameter);
}

c_fn int ossl_x509_algor_md_to_mgf1(X509_ALGOR * * palg, const EVP_MD * mgf1md) {
  X509_ALGOR * algtmp = ((void *)0);
  ASN1_STRING * stmp = ((void *)0);
  *palg = ((void *)0);
  if (mgf1md == ((void *)0) || EVP_MD_is_a(mgf1md, "SHA1"))
    return 1;
  if (!ossl_x509_algor_new_from_md(&algtmp, mgf1md))
    goto err;
  if (ASN1_item_pack(algtmp, (X509_ALGOR_it()), &stmp) == ((void *)0))
    goto err;
  *palg = ossl_X509_ALGOR_from_nid(911, 16, stmp);
  if (*palg == ((void *)0))
    goto err;
  stmp = ((void *)0);
  err:
  ASN1_STRING_free(stmp);
  X509_ALGOR_free(algtmp);
  return *palg != ((void *)0);
}

c_tu_end sourceTU

end OpenSSL.CryptoAsn1.XAlgor
