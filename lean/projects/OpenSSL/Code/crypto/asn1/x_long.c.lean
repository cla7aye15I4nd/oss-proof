import C99.DSL

set_option maxRecDepth 2000000
set_option maxHeartbeats 0

namespace OpenSSL.CryptoAsn1.XLong

open C99

c_tu_begin sourceTU "crypto/asn1/x_long.c"


c_typedef unsigned long size_t;

c_pp "extern void * memcpy(void *restrict, const void *restrict, size_t) __attribute__((nothrow, nonnull(1, 2)));"
c_proto extern void * memcpy(void * __dest, const void * __src, size_t __n);

c_fwd struct ASN1_ITEM_st;

c_typedef struct ASN1_ITEM_st ASN1_ITEM;

c_fwd struct asn1_pctx_st;

c_typedef struct asn1_pctx_st ASN1_PCTX;

c_fwd struct bio_st;

c_typedef struct bio_st BIO;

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

c_proto static int long_new(ASN1_VALUE * * pval, const ASN1_ITEM * it);

c_proto static void long_free(ASN1_VALUE * * pval, const ASN1_ITEM * it);

c_proto static int long_i2c(const ASN1_VALUE * * pval, unsigned char * cont, int * putype, const ASN1_ITEM * it);

c_proto static int long_c2i(ASN1_VALUE * * pval, const unsigned char * cont, int len, int utype, char * free_cont, const ASN1_ITEM * it);

c_proto static int long_print(BIO * out, const ASN1_VALUE * * pval, const ASN1_ITEM * it, int indent, const ASN1_PCTX * pctx);

c_global static ASN1_PRIMITIVE_FUNCS long_pf = { ((void *)0), 0, long_new, long_free, long_free, long_c2i, long_i2c, long_print };

c_fn const ASN1_ITEM * LONG_it(void) {
  static const ASN1_ITEM local_it = { 0, 2, ((void *)0), 0, &long_pf, 2147483647L, "LONG" };
  return &local_it;
}

c_fn const ASN1_ITEM * ZLONG_it(void) {
  static const ASN1_ITEM local_it = { 0, 2, ((void *)0), 0, &long_pf, 0, "ZLONG" };
  return &local_it;
}

c_fn static int long_new(ASN1_VALUE * * pval, const ASN1_ITEM * it) {
  memcpy(pval, &it->size, ((sizeof((*pval))) < (sizeof((it->size))) ? (sizeof((*pval))) : (sizeof((it->size)))));
  return 1;
}

c_fn static void long_free(ASN1_VALUE * * pval, const ASN1_ITEM * it) {
  memcpy(pval, &it->size, ((sizeof((*pval))) < (sizeof((it->size))) ? (sizeof((*pval))) : (sizeof((it->size)))));
}

c_fn static int num_bits_ulong(unsigned long value) {
  size_t i;
  unsigned long ret = 0;
  for (i = 0; i < (sizeof((value))) * 8; i++) {
    ret += (value != 0);
    value >>= 1;
  }
  return (int)ret;
}

c_fn static int long_i2c(const ASN1_VALUE * * pval, unsigned char * cont, int * putype, const ASN1_ITEM * it) {
  long ltmp;
  unsigned long utmp;
  unsigned long sign;
  int clen;
  int pad;
  int i;
  memcpy(&ltmp, pval, ((sizeof((*pval))) < (sizeof((ltmp))) ? (sizeof((*pval))) : (sizeof((ltmp)))));
  if (ltmp == it->size)
    return -1;
  if (ltmp < 0) {
    sign = 255;
    utmp = 0 - (unsigned long)ltmp - 1;
  } else {
    sign = 0;
    utmp = ltmp;
  }
  clen = num_bits_ulong(utmp);
  if (!(clen & 7))
    pad = 1;
  else
    pad = 0;
  clen = (clen + 7) >> 3;
  if (cont != ((void *)0)) {
    if (pad)
      *cont++ = (unsigned char)sign;
    for (i = clen - 1; i >= 0; i.-) {
      cont[i] = (unsigned char)(utmp ^ sign);
      utmp >>= 8;
    }
  }
  return clen + pad;
}

c_fn static int long_c2i(ASN1_VALUE * * pval, const unsigned char * cont, int len, int utype, char * free_cont, const ASN1_ITEM * it) {
  int i;
  long ltmp;
  unsigned long utmp = 0;
  unsigned long sign = 256;
  if (len > 1) {
    switch (cont[0]) {
    case 255:
      cont++;
    len.-;
    sign = 255;
    break;
    case 0:
      cont++;
    len.-;
    sign = 0;
    break;
    }
  }
  if (len > (int)(sizeof(long))) {
    (ERR_new(), ERR_set_debug("crypto/asn1/x_long.c", 154, __func__), ERR_set_error)((13), (128), ((void *)0));
    return 0;
  }
  if (sign == 256) {
    if (len && (cont[0] & 128))
      sign = 255;
    else
      sign = 0;
  } else
    if (((sign ^ cont[0]) & 128) == 0) {
      (ERR_new(), ERR_set_debug("crypto/asn1/x_long.c", 165, __func__), ERR_set_error)((13), (221), ((void *)0));
      return 0;
    }
  utmp = 0;
  for (i = 0; i < len; i++) {
    utmp <<= 8;
    utmp |= cont[i] ^ sign;
  }
  ltmp = (long)utmp;
  if (ltmp < 0) {
    (ERR_new(), ERR_set_debug("crypto/asn1/x_long.c", 175, __func__), ERR_set_error)((13), (128), ((void *)0));
    return 0;
  }
  if (sign)
    ltmp = -ltmp - 1;
  if (ltmp == it->size) {
    (ERR_new(), ERR_set_debug("crypto/asn1/x_long.c", 181, __func__), ERR_set_error)((13), (128), ((void *)0));
    return 0;
  }
  memcpy(pval, &ltmp, ((sizeof((*pval))) < (sizeof((ltmp))) ? (sizeof((*pval))) : (sizeof((ltmp)))));
  return 1;
}

c_fn static int long_print(BIO * out, const ASN1_VALUE * * pval, const ASN1_ITEM * it, int indent, const ASN1_PCTX * pctx) {
  long l;
  memcpy(&l, pval, ((sizeof((*pval))) < (sizeof((l))) ? (sizeof((*pval))) : (sizeof((l)))));
  return BIO_printf(out, "%ld\x0a", l);
}

c_tu_end sourceTU

end OpenSSL.CryptoAsn1.XLong
