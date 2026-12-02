import C99.DSL

set_option maxRecDepth 2000000
set_option maxHeartbeats 0

namespace OpenSSL.CryptoAsn1.XBignum

open C99

c_tu_begin sourceTU "crypto/asn1/x_bignum.c"

c_fwd struct ASN1_ITEM_st;

c_typedef struct ASN1_ITEM_st ASN1_ITEM;

c_fwd struct asn1_pctx_st;

c_typedef struct asn1_pctx_st ASN1_PCTX;

c_fwd struct bio_st;

c_typedef struct bio_st BIO;

c_fwd struct bignum_st;

c_typedef struct bignum_st BIGNUM;

c_proto int BIO_puts(BIO * bp, const char * buf);

c_proto void BN_set_flags(BIGNUM * b, int n);

c_proto int BN_num_bits(const BIGNUM * a);

c_proto BIGNUM * BN_new(void);

c_proto BIGNUM * BN_secure_new(void);

c_proto void BN_clear_free(BIGNUM * a);

c_proto BIGNUM * BN_bin2bn(const unsigned char * s, int len, BIGNUM * ret);

c_proto int BN_bn2bin(const BIGNUM * a, unsigned char * to);

c_proto void BN_free(BIGNUM * a);

c_proto int BN_print(BIO * bio, const BIGNUM * a);

c_fwd struct ASN1_TEMPLATE_st;

c_typedef struct ASN1_TEMPLATE_st ASN1_TEMPLATE;

c_fwd struct ASN1_VALUE_st;

c_typedef struct ASN1_VALUE_st ASN1_VALUE;

c_typedef_fn const ASN1_ITEM * ASN1_ITEM_EXP(void);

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

c_typedef_fn int ASN1_ex_new_func(ASN1_VALUE * *, const ASN1_ITEM *);

c_typedef_fn void ASN1_ex_free_func(ASN1_VALUE * *, const ASN1_ITEM *);

c_typedef_fn int ASN1_primitive_i2c(const ASN1_VALUE * *, unsigned char *, int *, const ASN1_ITEM *);

c_typedef_fn int ASN1_primitive_c2i(ASN1_VALUE * *, const unsigned char *, int, int, char *, const ASN1_ITEM *);

c_typedef_fn int ASN1_primitive_print(BIO *, const ASN1_VALUE * *, const ASN1_ITEM *, int, const ASN1_PCTX *);

c_struct ASN1_PRIMITIVE_FUNCS_st {
  void * app_data;
  unsigned long flags;
  ASN1_ex_new_func * prim_new;
  ASN1_ex_free_func * prim_free;
  ASN1_ex_free_func * prim_clear;
  ASN1_primitive_c2i * prim_c2i;
  ASN1_primitive_i2c * prim_i2c;
  ASN1_primitive_print * prim_print;
};

c_typedef struct ASN1_PRIMITIVE_FUNCS_st ASN1_PRIMITIVE_FUNCS;

c_proto static int bn_new(ASN1_VALUE * * pval, const ASN1_ITEM * it);

c_proto static int bn_secure_new(ASN1_VALUE * * pval, const ASN1_ITEM * it);

c_proto static void bn_free(ASN1_VALUE * * pval, const ASN1_ITEM * it);

c_proto static int bn_i2c(const ASN1_VALUE * * pval, unsigned char * cont, int * putype, const ASN1_ITEM * it);

c_proto static int bn_c2i(ASN1_VALUE * * pval, const unsigned char * cont, int len, int utype, char * free_cont, const ASN1_ITEM * it);

c_proto static int bn_secure_c2i(ASN1_VALUE * * pval, const unsigned char * cont, int len, int utype, char * free_cont, const ASN1_ITEM * it);

c_proto static int bn_print(BIO * out, const ASN1_VALUE * * pval, const ASN1_ITEM * it, int indent, const ASN1_PCTX * pctx);

c_global static ASN1_PRIMITIVE_FUNCS bignum_pf = { ((void *)0), 0, bn_new, bn_free, 0, bn_c2i, bn_i2c, bn_print };

c_global static ASN1_PRIMITIVE_FUNCS cbignum_pf = { ((void *)0), 0, bn_secure_new, bn_free, 0, bn_secure_c2i, bn_i2c, bn_print };

c_fn const ASN1_ITEM * BIGNUM_it(void) {
  static const ASN1_ITEM local_it = { 0, 2, ((void *)0), 0, &bignum_pf, 0, "BIGNUM" };
  return &local_it;
}

c_fn const ASN1_ITEM * CBIGNUM_it(void) {
  static const ASN1_ITEM local_it = { 0, 2, ((void *)0), 0, &cbignum_pf, 1, "CBIGNUM" };
  return &local_it;
}

c_fn static int bn_new(ASN1_VALUE * * pval, const ASN1_ITEM * it) {
  *pval = (ASN1_VALUE *)BN_new();
  if (*pval != ((void *)0))
    return 1;
  else
    return 0;
}

c_fn static int bn_secure_new(ASN1_VALUE * * pval, const ASN1_ITEM * it) {
  *pval = (ASN1_VALUE *)BN_secure_new();
  if (*pval != ((void *)0))
    return 1;
  else
    return 0;
}

c_fn static void bn_free(ASN1_VALUE * * pval, const ASN1_ITEM * it) {
  if (*pval == ((void *)0))
    return;
  if (it->size & 1)
    BN_clear_free((BIGNUM *)*pval);
  else
    BN_free((BIGNUM *)*pval);
  *pval = ((void *)0);
}

c_fn static int bn_i2c(const ASN1_VALUE * * pval, unsigned char * cont, int * putype, const ASN1_ITEM * it) {
  BIGNUM * bn;
  int pad;
  if (*pval == ((void *)0))
    return -1;
  bn = (BIGNUM *)*pval;
  if (BN_num_bits(bn) & 7)
    pad = 0;
  else
    pad = 1;
  if (cont) {
    if (pad)
      *cont++ = 0;
    BN_bn2bin(bn, cont);
  }
  return pad + ((BN_num_bits(bn) + 7) / 8);
}

c_fn static int bn_c2i(ASN1_VALUE * * pval, const unsigned char * cont, int len, int utype, char * free_cont, const ASN1_ITEM * it) {
  int allocated = 0;
  BIGNUM * bn;
  if (len == 0 || (*cont & 128) != 0) {
    (ERR_new(), ERR_set_debug("crypto/asn1/x_bignum.c", 122, __func__), ERR_set_error)((13), (219), ((void *)0));
    return 0;
  }
  if (*pval == ((void *)0) && (allocated = bn_new(pval, it)) == 0)
    return 0;
  bn = (BIGNUM *)*pval;
  if (!BN_bin2bn(cont, len, bn)) {
    if (allocated != 0)
      bn_free(pval, it);
    return 0;
  }
  return 1;
}

c_fn static int bn_secure_c2i(ASN1_VALUE * * pval, const unsigned char * cont, int len, int utype, char * free_cont, const ASN1_ITEM * it) {
  int ret;
  int allocated = 0;
  BIGNUM * bn;
  if (*pval == ((void *)0) && (allocated = bn_secure_new(pval, it)) == 0)
    return 0;
  ret = bn_c2i(pval, cont, len, utype, free_cont, it);
  if (!ret) {
    if (allocated != 0)
      bn_free(pval, it);
    return 0;
  }
  bn = (BIGNUM *)*pval;
  BN_set_flags(bn, 4);
  return ret;
}

c_fn static int bn_print(BIO * out, const ASN1_VALUE * * pval, const ASN1_ITEM * it, int indent, const ASN1_PCTX * pctx) {
  if (!BN_print(out, *(BIGNUM * *)pval))
    return 0;
  if (BIO_puts(out, "\x0a") <= 0)
    return 0;
  return 1;
}

c_tu_end sourceTU

end OpenSSL.CryptoAsn1.XBignum
