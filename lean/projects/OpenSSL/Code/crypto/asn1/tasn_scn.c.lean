import C99.DSL

set_option maxRecDepth 2000000
set_option maxHeartbeats 0

namespace OpenSSL.CryptoAsn1.TasnScn

open C99

c_tu_begin sourceTU "crypto/asn1/tasn_scn.c"


c_typedef unsigned long size_t;

c_fwd struct ASN1_ITEM_st;

c_typedef struct ASN1_ITEM_st ASN1_ITEM;

c_fwd struct asn1_sctx_st;

c_typedef struct asn1_sctx_st ASN1_SCTX;

c_pp "void * CRYPTO_zalloc(size_t, const char *, int) __attribute__((malloc));"
c_proto void * CRYPTO_zalloc(size_t num, const char * file, int line);

c_proto void CRYPTO_free(void * ptr, const char * file, int line);

c_fwd struct ASN1_TEMPLATE_st;

c_typedef struct ASN1_TEMPLATE_st ASN1_TEMPLATE;

c_fwd struct ASN1_VALUE_st;

c_typedef struct ASN1_VALUE_st ASN1_VALUE;

c_typedef_fn const ASN1_ITEM * ASN1_ITEM_EXP(void);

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

c_struct asn1_sctx_st {
  const ASN1_ITEM * it;
  const ASN1_TEMPLATE * tt;
  unsigned long flags;
  int skidx;
  int depth;
  const char * sname;
  const char * fname;
  int prim_type;
  ASN1_VALUE * * field;
  int (*scan_cb)(ASN1_SCTX *);
  void * app_data;
};

c_fn ASN1_SCTX * ASN1_SCTX_new(int (*scan_cb)(ASN1_SCTX *)) {
  ASN1_SCTX * ret = CRYPTO_zalloc((sizeof((*ret))), "crypto/asn1/tasn_scn.c", 27);
  if (ret == ((void *)0))
    return ((void *)0);
  ret->scan_cb = scan_cb;
  return ret;
}

c_fn void ASN1_SCTX_free(ASN1_SCTX * p) {
  CRYPTO_free(p, "crypto/asn1/tasn_scn.c", 37);
}

c_fn const ASN1_ITEM * ASN1_SCTX_get_item(ASN1_SCTX * p) {
  return p->it;
}

c_fn const ASN1_TEMPLATE * ASN1_SCTX_get_template(ASN1_SCTX * p) {
  return p->tt;
}

c_fn unsigned long ASN1_SCTX_get_flags(ASN1_SCTX * p) {
  return p->flags;
}

c_fn void ASN1_SCTX_set_app_data(ASN1_SCTX * p, void * data) {
  p->app_data = data;
}

c_fn void * ASN1_SCTX_get_app_data(ASN1_SCTX * p) {
  return p->app_data;
}

c_tu_end sourceTU

end OpenSSL.CryptoAsn1.TasnScn
