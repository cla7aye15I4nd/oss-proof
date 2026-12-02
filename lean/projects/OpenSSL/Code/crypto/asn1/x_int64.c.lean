import C99.DSL

set_option maxRecDepth 2000000
set_option maxHeartbeats 0

namespace OpenSSL.CryptoAsn1.XInt64

open C99

c_tu_begin sourceTU "crypto/asn1/x_int64.c"


c_typedef unsigned long size_t;

c_typedef int __int32_t;

c_typedef unsigned int __uint32_t;

c_typedef long __int64_t;

c_typedef unsigned long __uint64_t;

c_typedef __int32_t int32_t;

c_typedef __int64_t int64_t;

c_typedef __uint32_t uint32_t;

c_typedef __uint64_t uint64_t;

c_pp "extern void * memcpy(void *restrict, const void *restrict, size_t) __attribute__((nothrow, nonnull(1, 2)));"
c_proto extern void * memcpy(void * __dest, const void * __src, size_t __n);

c_fwd struct ASN1_ITEM_st;

c_typedef struct ASN1_ITEM_st ASN1_ITEM;

c_fwd struct asn1_pctx_st;

c_typedef struct asn1_pctx_st ASN1_PCTX;

c_fwd struct bio_st;

c_typedef struct bio_st BIO;

c_pp "void * CRYPTO_zalloc(size_t, const char *, int) __attribute__((malloc));"
c_proto void * CRYPTO_zalloc(size_t num, const char * file, int line);

c_proto void CRYPTO_free(void * ptr, const char * file, int line);

c_proto int BIO_printf(BIO * bio, const char * format, ...);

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

c_struct asn1_pctx_st {
  unsigned long flags;
  unsigned long nm_flags;
  unsigned long cert_flags;
  unsigned long oid_flags;
  unsigned long str_flags;
};

c_proto int ossl_c2i_uint64_int(uint64_t * ret, int * neg, const unsigned char * * pp, long len);

c_proto int ossl_i2c_uint64_int(unsigned char * p, uint64_t r, int neg);

c_fn static int uint64_new(ASN1_VALUE * * pval, const ASN1_ITEM * it) {
  if ((*pval = (ASN1_VALUE *)CRYPTO_zalloc((sizeof(uint64_t)), "crypto/asn1/x_int64.c", 32)) == ((void *)0))
    return 0;
  return 1;
}

c_fn static void uint64_free(ASN1_VALUE * * pval, const ASN1_ITEM * it) {
  CRYPTO_free(*pval, "crypto/asn1/x_int64.c", 39);
  *pval = ((void *)0);
}

c_fn static void uint64_clear(ASN1_VALUE * * pval, const ASN1_ITEM * it) {
  **(uint64_t * *)pval = 0;
}

c_fn static int uint64_i2c(const ASN1_VALUE * * pval, unsigned char * cont, int * putype, const ASN1_ITEM * it) {
  uint64_t utmp;
  int neg = 0;
  char * cp = (char *)*pval;
  memcpy(&utmp, cp, (sizeof((utmp))));
  if ((it->size & (1 << 0)) == (1 << 0) && utmp == 0)
    return -1;
  if ((it->size & (1 << 1)) == (1 << 1) && (int64_t)utmp < 0) {
    utmp = 0 - utmp;
    neg = 1;
  }
  return ossl_i2c_uint64_int(cont, utmp, neg);
}

c_fn static int uint64_c2i(ASN1_VALUE * * pval, const unsigned char * cont, int len, int utype, char * free_cont, const ASN1_ITEM * it) {
  uint64_t utmp = 0;
  char * cp;
  int neg = 0;
  if (*pval == ((void *)0) && !uint64_new(pval, it))
    return 0;
  cp = (char *)*pval;
  if (len == 0)
    goto long_compat;
  if (!ossl_c2i_uint64_int(&utmp, &neg, &cont, len))
    return 0;
  if ((it->size & (1 << 1)) == 0 && neg) {
    (ERR_new(), ERR_set_debug("crypto/asn1/x_int64.c", 96, __func__), ERR_set_error)((13), (226), ((void *)0));
    return 0;
  }
  if ((it->size & (1 << 1)) == (1 << 1) && !neg && utmp > (9223372036854775807L)) {
    (ERR_new(), ERR_set_debug("crypto/asn1/x_int64.c", 101, __func__), ERR_set_error)((13), (223), ((void *)0));
    return 0;
  }
  if (neg)
    utmp = 0 - utmp;
  long_compat:
  memcpy(cp, &utmp, (sizeof((utmp))));
  return 1;
}

c_fn static int uint64_print(BIO * out, const ASN1_VALUE * * pval, const ASN1_ITEM * it, int indent, const ASN1_PCTX * pctx) {
  if ((it->size & (1 << 1)) == (1 << 1))
    return BIO_printf(out, "%ld\x0a", **(int64_t * *)pval);
  return BIO_printf(out, "%lu\x0a", **(uint64_t * *)pval);
}

c_fn static int uint32_new(ASN1_VALUE * * pval, const ASN1_ITEM * it) {
  if ((*pval = (ASN1_VALUE *)CRYPTO_zalloc((sizeof(uint32_t)), "crypto/asn1/x_int64.c", 125)) == ((void *)0))
    return 0;
  return 1;
}

c_fn static void uint32_free(ASN1_VALUE * * pval, const ASN1_ITEM * it) {
  CRYPTO_free(*pval, "crypto/asn1/x_int64.c", 132);
  *pval = ((void *)0);
}

c_fn static void uint32_clear(ASN1_VALUE * * pval, const ASN1_ITEM * it) {
  **(uint32_t * *)pval = 0;
}

c_fn static int uint32_i2c(const ASN1_VALUE * * pval, unsigned char * cont, int * putype, const ASN1_ITEM * it) {
  uint32_t utmp;
  int neg = 0;
  char * cp = (char *)*pval;
  memcpy(&utmp, cp, (sizeof((utmp))));
  if ((it->size & (1 << 0)) == (1 << 0) && utmp == 0)
    return -1;
  if ((it->size & (1 << 1)) == (1 << 1) && (int32_t)utmp < 0) {
    utmp = 0 - utmp;
    neg = 1;
  }
  return ossl_i2c_uint64_int(cont, (uint64_t)utmp, neg);
}

c_fn static int uint32_c2i(ASN1_VALUE * * pval, const unsigned char * cont, int len, int utype, char * free_cont, const ASN1_ITEM * it) {
  uint64_t utmp = 0;
  uint32_t utmp2 = 0;
  char * cp;
  int neg = 0;
  if (*pval == ((void *)0) && !uint64_new(pval, it))
    return 0;
  cp = (char *)*pval;
  if (len == 0)
    goto long_compat;
  if (!ossl_c2i_uint64_int(&utmp, &neg, &cont, len))
    return 0;
  if ((it->size & (1 << 1)) == 0 && neg) {
    (ERR_new(), ERR_set_debug("crypto/asn1/x_int64.c", 197, __func__), ERR_set_error)((13), (226), ((void *)0));
    return 0;
  }
  if (neg) {
    if (utmp > ((uint32_t)(2147483647) + 1)) {
      (ERR_new(), ERR_set_debug("crypto/asn1/x_int64.c", 202, __func__), ERR_set_error)((13), (224), ((void *)0));
      return 0;
    }
    utmp = 0 - utmp;
  } else {
    if (((it->size & (1 << 1)) != 0 && utmp > (2147483647)) || ((it->size & (1 << 1)) == 0 && utmp > (4294967295U))) {
      (ERR_new(), ERR_set_debug("crypto/asn1/x_int64.c", 209, __func__), ERR_set_error)((13), (223), ((void *)0));
      return 0;
    }
  }
  long_compat:
  utmp2 = (uint32_t)utmp;
  memcpy(cp, &utmp2, (sizeof((utmp2))));
  return 1;
}

c_fn static int uint32_print(BIO * out, const ASN1_VALUE * * pval, const ASN1_ITEM * it, int indent, const ASN1_PCTX * pctx) {
  if ((it->size & (1 << 1)) == (1 << 1))
    return BIO_printf(out, "%d\x0a", (int)**(int32_t * *)pval);
  return BIO_printf(out, "%u\x0a", (unsigned int)**(uint32_t * *)pval);
}

c_global static ASN1_PRIMITIVE_FUNCS uint32_pf = { ((void *)0), 0, uint32_new, uint32_free, uint32_clear, uint32_c2i, uint32_i2c, uint32_print };

c_global static ASN1_PRIMITIVE_FUNCS uint64_pf = { ((void *)0), 0, uint64_new, uint64_free, uint64_clear, uint64_c2i, uint64_i2c, uint64_print };

c_fn const ASN1_ITEM * INT32_it(void) {
  static const ASN1_ITEM local_it = { 0, 2, ((void *)0), 0, &uint32_pf, (1 << 1), "INT32" };
  return &local_it;
}

c_fn const ASN1_ITEM * UINT32_it(void) {
  static const ASN1_ITEM local_it = { 0, 2, ((void *)0), 0, &uint32_pf, 0, "UINT32" };
  return &local_it;
}

c_fn const ASN1_ITEM * INT64_it(void) {
  static const ASN1_ITEM local_it = { 0, 2, ((void *)0), 0, &uint64_pf, (1 << 1), "INT64" };
  return &local_it;
}

c_fn const ASN1_ITEM * UINT64_it(void) {
  static const ASN1_ITEM local_it = { 0, 2, ((void *)0), 0, &uint64_pf, 0, "UINT64" };
  return &local_it;
}

c_fn const ASN1_ITEM * ZINT32_it(void) {
  static const ASN1_ITEM local_it = { 0, 2, ((void *)0), 0, &uint32_pf, (1 << 0) | (1 << 1), "ZINT32" };
  return &local_it;
}

c_fn const ASN1_ITEM * ZUINT32_it(void) {
  static const ASN1_ITEM local_it = { 0, 2, ((void *)0), 0, &uint32_pf, (1 << 0), "ZUINT32" };
  return &local_it;
}

c_fn const ASN1_ITEM * ZINT64_it(void) {
  static const ASN1_ITEM local_it = { 0, 2, ((void *)0), 0, &uint64_pf, (1 << 0) | (1 << 1), "ZINT64" };
  return &local_it;
}

c_fn const ASN1_ITEM * ZUINT64_it(void) {
  static const ASN1_ITEM local_it = { 0, 2, ((void *)0), 0, &uint64_pf, (1 << 0), "ZUINT64" };
  return &local_it;
}

c_tu_end sourceTU

end OpenSSL.CryptoAsn1.XInt64
