import C99.DSL

set_option maxRecDepth 2000000
set_option maxHeartbeats 0

namespace OpenSSL.CryptoAsn1.ADup

open C99

c_tu_begin sourceTU "crypto/asn1/a_dup.c"


c_typedef unsigned long size_t;

c_fwd struct ASN1_ITEM_st;

c_typedef struct ASN1_ITEM_st ASN1_ITEM;

c_fwd struct ossl_lib_ctx_st;

c_typedef struct ossl_lib_ctx_st OSSL_LIB_CTX;

c_pp "void * CRYPTO_malloc(size_t, const char *, int) __attribute__((malloc));"
c_proto void * CRYPTO_malloc(size_t num, const char * file, int line);

c_proto void CRYPTO_free(void * ptr, const char * file, int line);

c_fwd struct ASN1_TEMPLATE_st;

c_typedef struct ASN1_TEMPLATE_st ASN1_TEMPLATE;

c_fwd struct ASN1_VALUE_st;

c_typedef struct ASN1_VALUE_st ASN1_VALUE;

c_typedef_fn void * d2i_of_void(void * *, const unsigned char * *, long);

c_typedef_fn int i2d_of_void(const void *, unsigned char * *);

c_typedef_fn const ASN1_ITEM * ASN1_ITEM_EXP(void);

c_proto void ASN1_item_free(ASN1_VALUE * val, const ASN1_ITEM * it);

c_proto ASN1_VALUE * ASN1_item_d2i_ex(ASN1_VALUE * * val, const unsigned char * * in, long len, const ASN1_ITEM * it, OSSL_LIB_CTX * libctx, const char * propq);

c_proto int ASN1_item_i2d(const ASN1_VALUE * val, unsigned char * * out, const ASN1_ITEM * it);

c_proto void ERR_new(void);

c_proto void ERR_set_debug(const char * file, int line, const char * func);

c_proto void ERR_set_error(int lib, int reason, const char * fmt, ...);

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

c_fn void * ASN1_dup(i2d_of_void * i2d, d2i_of_void * d2i, const void * x) {
  unsigned char * b;
  unsigned char * p;
  const unsigned char * p2;
  int i;
  char * ret;
  if (x == ((void *)0))
    return ((void *)0);
  i = i2d(x, ((void *)0));
  if (i <= 0)
    return ((void *)0);
  b = CRYPTO_malloc(i + 10, "crypto/asn1/a_dup.c", 30);
  if (b == ((void *)0))
    return ((void *)0);
  p = b;
  i = i2d(x, &p);
  p2 = b;
  ret = d2i(((void *)0), &p2, i);
  CRYPTO_free(b, "crypto/asn1/a_dup.c", 37);
  return ret;
}

c_fn void * ASN1_item_dup(const ASN1_ITEM * it, const void * x) {
  ASN1_aux_cb * asn1_cb = ((void *)0);
  unsigned char * b = ((void *)0);
  const unsigned char * p;
  long i;
  ASN1_VALUE * ret;
  OSSL_LIB_CTX * libctx = ((void *)0);
  const char * propq = ((void *)0);
  if (x == ((void *)0))
    return ((void *)0);
  if (it->itype == 1 || it->itype == 2 || it->itype == 6) {
    const ASN1_AUX * aux = it->funcs;
    asn1_cb = aux != ((void *)0) ? aux->asn1_cb : ((void *)0);
  }
  if (asn1_cb != ((void *)0)) {
    if (!asn1_cb(14, (ASN1_VALUE * *)&x, it, ((void *)0)) || !asn1_cb(16, (ASN1_VALUE * *)&x, it, &libctx) || !asn1_cb(17, (ASN1_VALUE * *)&x, it, &propq))
      goto auxerr;
  }
  i = ASN1_item_i2d(x, &b, it);
  if (i < 0 || b == ((void *)0)) {
    (ERR_new(), ERR_set_debug("crypto/asn1/a_dup.c", 79, __func__), ERR_set_error)((13), ((13 | (2 << 18L))), ((void *)0));
    return ((void *)0);
  }
  p = b;
  ret = ASN1_item_d2i_ex(((void *)0), &p, i, it, libctx, propq);
  CRYPTO_free(b, "crypto/asn1/a_dup.c", 84);
  if (ret == ((void *)0))
    return ((void *)0);
  if (asn1_cb != ((void *)0) && !asn1_cb(15, &ret, it, (void *)x)) {
    ASN1_item_free(ret, it);
    (ERR_new(), ERR_set_debug("crypto/asn1/a_dup.c", 91, __func__), ERR_set_error)(13, 100, "Type=%s", it->sname);
    return ((void *)0);
  }
  return ret;
  auxerr:
  (ERR_new(), ERR_set_debug("crypto/asn1/a_dup.c", 98, __func__), ERR_set_error)(13, 100, "Type=%s", it->sname);
  return ((void *)0);
}

c_tu_end sourceTU

end OpenSSL.CryptoAsn1.ADup
