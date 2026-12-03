import C99.DSL

set_option maxRecDepth 2000000
set_option maxHeartbeats 0

namespace OpenSSL.CryptoAsn1.P5Pbe

open C99

c_tu_begin sourceTU "crypto/asn1/p5_pbe.c"


c_typedef unsigned long size_t;

c_pp "extern void * memcpy(void *restrict, const void *restrict, size_t) __attribute__((nothrow, nonnull(1, 2)));"
c_proto extern void * memcpy(void * __dest, const void * __src, size_t __n);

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

c_fwd struct X509_algor_st;

c_typedef struct X509_algor_st X509_ALGOR;

c_fwd struct ossl_lib_ctx_st;

c_typedef struct ossl_lib_ctx_st OSSL_LIB_CTX;

c_pp "void * CRYPTO_malloc(size_t, const char *, int) __attribute__((malloc));"
c_proto void * CRYPTO_malloc(size_t num, const char * file, int line);

c_proto void CRYPTO_free(void * ptr, const char * file, int line);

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

c_proto void ASN1_STRING_free(ASN1_STRING * a);

c_proto void ASN1_STRING_set0(ASN1_STRING * str, void * data, int len);

c_proto extern const ASN1_ITEM * ASN1_INTEGER_it(void);

c_proto extern const ASN1_ITEM * ASN1_OCTET_STRING_it(void);

c_proto int ASN1_INTEGER_set(ASN1_INTEGER * a, long v);

c_proto ASN1_STRING * ASN1_item_pack(void * obj, const ASN1_ITEM * it, ASN1_OCTET_STRING * * oct);

c_proto ASN1_VALUE * ASN1_item_new(const ASN1_ITEM * it);

c_proto void ASN1_item_free(ASN1_VALUE * val, const ASN1_ITEM * it);

c_proto ASN1_VALUE * ASN1_item_d2i(ASN1_VALUE * * val, const unsigned char * * in, long len, const ASN1_ITEM * it);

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

c_proto ASN1_OBJECT * OBJ_nid2obj(int n);

c_struct X509_algor_st {
  ASN1_OBJECT * algorithm;
  ASN1_TYPE * parameter;
};

c_struct PBEPARAM_st {
  ASN1_OCTET_STRING * salt;
  ASN1_INTEGER * iter;
};

c_typedef struct PBEPARAM_st PBEPARAM;

c_proto int X509_ALGOR_set0(X509_ALGOR * alg, ASN1_OBJECT * aobj, int ptype, void * pval);

c_proto extern X509_ALGOR * X509_ALGOR_new(void);

c_proto extern void X509_ALGOR_free(X509_ALGOR * a);

c_proto extern PBEPARAM * PBEPARAM_new(void);

c_proto extern void PBEPARAM_free(PBEPARAM * a);

c_proto extern const ASN1_ITEM * PBEPARAM_it(void);

c_proto int PKCS5_pbe_set0_algor_ex(X509_ALGOR * algor, int alg, int iter, const unsigned char * salt, int saltlen, OSSL_LIB_CTX * libctx);

c_proto X509_ALGOR * PKCS5_pbe_set_ex(int alg, int iter, const unsigned char * salt, int saltlen, OSSL_LIB_CTX * libctx);

c_proto int RAND_bytes_ex(OSSL_LIB_CTX * ctx, unsigned char * buf, size_t num, unsigned int strength);

c_global static const ASN1_TEMPLATE PBEPARAM_seq_tt[2] = { { (0), (0), __builtin_offsetof(PBEPARAM, salt), "salt", (ASN1_OCTET_STRING_it) }, { (0), (0), __builtin_offsetof(PBEPARAM, iter), "iter", (ASN1_INTEGER_it) } };

c_fn const ASN1_ITEM * PBEPARAM_it(void) {
  static const ASN1_ITEM local_it = { 1, 16, PBEPARAM_seq_tt, (sizeof((PBEPARAM_seq_tt))) / (sizeof(ASN1_TEMPLATE)), ((void *)0), (sizeof(PBEPARAM)), "PBEPARAM" };
  return &local_it;
}

c_fn PBEPARAM * d2i_PBEPARAM(PBEPARAM * * a, const unsigned char * * in, long len) {
  return (PBEPARAM *)ASN1_item_d2i((ASN1_VALUE * *)a, in, len, (PBEPARAM_it()));
}

c_fn int i2d_PBEPARAM(const PBEPARAM * a, unsigned char * * out) {
  return ASN1_item_i2d((const ASN1_VALUE *)a, out, (PBEPARAM_it()));
}

c_fn PBEPARAM * PBEPARAM_new(void) {
  return (PBEPARAM *)ASN1_item_new((PBEPARAM_it()));
}

c_fn void PBEPARAM_free(PBEPARAM * a) {
  ASN1_item_free((ASN1_VALUE *)a, (PBEPARAM_it()));
}

c_fn int PKCS5_pbe_set0_algor_ex(X509_ALGOR * algor, int alg, int iter, const unsigned char * salt, int saltlen, OSSL_LIB_CTX * ctx) {
  PBEPARAM * pbe = ((void *)0);
  ASN1_STRING * pbe_str = ((void *)0);
  unsigned char * sstr = ((void *)0);
  pbe = PBEPARAM_new();
  if (pbe == ((void *)0)) {
    (ERR_new(), ERR_set_debug("crypto/asn1/p5_pbe.c", 39, __func__), ERR_set_error)((13), ((13 | (2 << 18L))), ((void *)0));
    goto err;
  }
  if (iter <= 0)
    iter = 2048;
  if (!ASN1_INTEGER_set(pbe->iter, iter)) {
    (ERR_new(), ERR_set_debug("crypto/asn1/p5_pbe.c", 45, __func__), ERR_set_error)((13), ((13 | (2 << 18L))), ((void *)0));
    goto err;
  }
  if (saltlen < 0)
    goto err;
  if (salt == ((void *)0) && saltlen == 0)
    saltlen = 8;
  if (saltlen > 0) {
    sstr = CRYPTO_malloc(saltlen, "crypto/asn1/p5_pbe.c", 54);
    if (sstr == ((void *)0))
      goto err;
    if (salt)
      memcpy(sstr, salt, saltlen);
    else
      if (RAND_bytes_ex(ctx, sstr, saltlen, 0) <= 0)
        goto err;
  }
  ASN1_STRING_set0(pbe->salt, sstr, saltlen);
  sstr = ((void *)0);
  if (!ASN1_item_pack(pbe, (PBEPARAM_it()), &pbe_str)) {
    (ERR_new(), ERR_set_debug("crypto/asn1/p5_pbe.c", 67, __func__), ERR_set_error)((13), ((13 | (2 << 18L))), ((void *)0));
    goto err;
  }
  PBEPARAM_free(pbe);
  pbe = ((void *)0);
  if (X509_ALGOR_set0(algor, OBJ_nid2obj(alg), 16, pbe_str))
    return 1;
  err:
  CRYPTO_free(sstr, "crypto/asn1/p5_pbe.c", 78);
  PBEPARAM_free(pbe);
  ASN1_STRING_free(pbe_str);
  return 0;
}

c_fn int PKCS5_pbe_set0_algor(X509_ALGOR * algor, int alg, int iter, const unsigned char * salt, int saltlen) {
  return PKCS5_pbe_set0_algor_ex(algor, alg, iter, salt, saltlen, ((void *)0));
}

c_fn X509_ALGOR * PKCS5_pbe_set_ex(int alg, int iter, const unsigned char * salt, int saltlen, OSSL_LIB_CTX * ctx) {
  X509_ALGOR * ret;
  ret = X509_ALGOR_new();
  if (ret == ((void *)0)) {
    (ERR_new(), ERR_set_debug("crypto/asn1/p5_pbe.c", 99, __func__), ERR_set_error)((13), ((11 | (2 << 18L))), ((void *)0));
    return ((void *)0);
  }
  if (PKCS5_pbe_set0_algor_ex(ret, alg, iter, salt, saltlen, ctx))
    return ret;
  X509_ALGOR_free(ret);
  return ((void *)0);
}

c_fn X509_ALGOR * PKCS5_pbe_set(int alg, int iter, const unsigned char * salt, int saltlen) {
  return PKCS5_pbe_set_ex(alg, iter, salt, saltlen, ((void *)0));
}

c_tu_end sourceTU

end OpenSSL.CryptoAsn1.P5Pbe
