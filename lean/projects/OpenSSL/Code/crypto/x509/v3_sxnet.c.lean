import C99.DSL

set_option maxRecDepth 2000000
set_option maxHeartbeats 0

namespace OpenSSL.CryptoX509.V3Sxnet

open C99

c_tu_begin sourceTU "crypto/x509/v3_sxnet.c"

c_typedef long __int64_t;

c_typedef __int64_t int64_t;

c_pp "extern unsigned long strlen(const char *) __attribute__((nothrow, pure, nonnull(1)));"
c_proto extern unsigned long strlen(const char * __s);

c_fwd struct stack_st;

c_typedef struct stack_st OPENSSL_STACK;

c_proto int OPENSSL_sk_num(const OPENSSL_STACK * arg0);

c_proto void * OPENSSL_sk_value(const OPENSSL_STACK * arg0, int arg1);

c_proto int OPENSSL_sk_push(OPENSSL_STACK * st, const void * data);

c_fwd struct asn1_string_st;

c_typedef struct asn1_string_st ASN1_INTEGER;

c_typedef struct asn1_string_st ASN1_OCTET_STRING;

c_typedef struct asn1_string_st ASN1_STRING;

c_fwd struct ASN1_ITEM_st;

c_typedef struct ASN1_ITEM_st ASN1_ITEM;

c_fwd struct bio_st;

c_typedef struct bio_st BIO;

c_fwd struct evp_pkey_st;

c_typedef struct evp_pkey_st EVP_PKEY;

c_fwd struct x509_st;

c_typedef struct x509_st X509;

c_fwd struct X509_crl_st;

c_typedef struct X509_crl_st X509_CRL;

c_fwd struct v3_ext_ctx;

c_typedef struct v3_ext_ctx X509V3_CTX;

c_proto void CRYPTO_free(void * ptr, const char * file, int line);

c_proto int BIO_printf(BIO * bio, const char * format, ...);

c_fwd struct ASN1_TEMPLATE_st;

c_typedef struct ASN1_TEMPLATE_st ASN1_TEMPLATE;

c_fwd struct ASN1_VALUE_st;

c_typedef struct ASN1_VALUE_st ASN1_VALUE;

c_typedef_fn const ASN1_ITEM * ASN1_ITEM_EXP(void);

c_proto extern ASN1_INTEGER * ASN1_INTEGER_new(void);

c_proto extern void ASN1_INTEGER_free(ASN1_INTEGER * a);

c_proto extern const ASN1_ITEM * ASN1_INTEGER_it(void);

c_proto int ASN1_INTEGER_cmp(const ASN1_INTEGER * x, const ASN1_INTEGER * y);

c_proto extern const ASN1_ITEM * ASN1_OCTET_STRING_it(void);

c_proto int ASN1_OCTET_STRING_set(ASN1_OCTET_STRING * str, const unsigned char * data, int len);

c_proto int ASN1_INTEGER_get_int64(int64_t * pr, const ASN1_INTEGER * a);

c_proto int ASN1_INTEGER_set(ASN1_INTEGER * a, long v);

c_proto int ASN1_STRING_print(BIO * bp, const ASN1_STRING * v);

c_proto ASN1_VALUE * ASN1_item_new(const ASN1_ITEM * it);

c_proto void ASN1_item_free(ASN1_VALUE * val, const ASN1_ITEM * it);

c_proto ASN1_VALUE * ASN1_item_d2i(ASN1_VALUE * * val, const unsigned char * * in, long len, const ASN1_ITEM * it);

c_proto int ASN1_item_i2d(const ASN1_VALUE * val, unsigned char * * out, const ASN1_ITEM * it);

c_proto void ERR_new(void);

c_proto void ERR_set_debug(const char * file, int line, const char * func);

c_proto void ERR_set_error(int lib, int reason, const char * fmt, ...);

c_typedef struct {
  char * section;
  char * name;
  char * value;
} CONF_VALUE;

c_fwd struct stack_st_CONF_VALUE;

c_pp "__attribute__((unused))"
c_fn static inline const OPENSSL_STACK * ossl_check_const_CONF_VALUE_sk_type(const struct stack_st_CONF_VALUE * sk) {
  return (const OPENSSL_STACK *)sk;
}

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

c_fwd struct X509_req_st;

c_typedef struct X509_req_st X509_REQ;

c_typedef void * (*X509V3_EXT_NEW)(void);

c_typedef void (*X509V3_EXT_FREE)(void *);

c_typedef void * (*X509V3_EXT_D2I)(void *, const unsigned char * *, long);

c_typedef int (*X509V3_EXT_I2D)(const void *, unsigned char * *);

c_fwd struct v3_ext_method;

c_typedef struct stack_st_CONF_VALUE * (*X509V3_EXT_I2V)(const struct v3_ext_method *, void *, struct stack_st_CONF_VALUE *);

c_typedef void * (*X509V3_EXT_V2I)(const struct v3_ext_method *, struct v3_ext_ctx *, struct stack_st_CONF_VALUE *);

c_typedef char * (*X509V3_EXT_I2S)(const struct v3_ext_method *, void *);

c_typedef void * (*X509V3_EXT_S2I)(const struct v3_ext_method *, struct v3_ext_ctx *, const char *);

c_typedef int (*X509V3_EXT_I2R)(const struct v3_ext_method *, void *, BIO *, int);

c_typedef void * (*X509V3_EXT_R2I)(const struct v3_ext_method *, struct v3_ext_ctx *, const char *);

c_struct v3_ext_method {
  int ext_nid;
  int ext_flags;
  ASN1_ITEM_EXP * it;
  X509V3_EXT_NEW ext_new;
  X509V3_EXT_FREE ext_free;
  X509V3_EXT_D2I d2i;
  X509V3_EXT_I2D i2d;
  X509V3_EXT_I2S i2s;
  X509V3_EXT_S2I s2i;
  X509V3_EXT_I2V i2v;
  X509V3_EXT_V2I v2i;
  X509V3_EXT_I2R i2r;
  X509V3_EXT_R2I r2i;
  void * usr_data;
};

c_struct X509V3_CONF_METHOD_st {
  char * (*get_string)(void *, const char *, const char *);
  struct stack_st_CONF_VALUE * (*get_section)(void *, const char *);
  void (*free_string)(void *, char *);
  void (*free_section)(void *, struct stack_st_CONF_VALUE *);
};

c_typedef struct X509V3_CONF_METHOD_st X509V3_CONF_METHOD;

c_struct v3_ext_ctx {
  int flags;
  X509 * issuer_cert;
  X509 * subject_cert;
  X509_REQ * subject_req;
  X509_CRL * crl;
  X509V3_CONF_METHOD * db_meth;
  void * db;
  EVP_PKEY * issuer_pkey;
};

c_typedef struct v3_ext_method X509V3_EXT_METHOD;

c_struct SXNET_ID_st {
  ASN1_INTEGER * zone;
  ASN1_OCTET_STRING * user;
};

c_typedef struct SXNET_ID_st SXNETID;

c_fwd struct stack_st_SXNETID;

c_pp "__attribute__((unused))"
c_fn static inline SXNETID * ossl_check_SXNETID_type(SXNETID * ptr) {
  return ptr;
}

c_pp "__attribute__((unused))"
c_fn static inline const OPENSSL_STACK * ossl_check_const_SXNETID_sk_type(const struct stack_st_SXNETID * sk) {
  return (const OPENSSL_STACK *)sk;
}

c_pp "__attribute__((unused))"
c_fn static inline OPENSSL_STACK * ossl_check_SXNETID_sk_type(struct stack_st_SXNETID * sk) {
  return (OPENSSL_STACK *)sk;
}

c_struct SXNET_st {
  ASN1_INTEGER * version;
  struct stack_st_SXNETID * ids;
};

c_typedef struct SXNET_st SXNET;

c_proto extern SXNET * SXNET_new(void);

c_proto extern void SXNET_free(SXNET * a);

c_proto extern const ASN1_ITEM * SXNET_it(void);

c_proto extern SXNETID * SXNETID_new(void);

c_proto extern void SXNETID_free(SXNETID * a);

c_proto extern const ASN1_ITEM * SXNETID_it(void);

c_proto int SXNET_add_id_asc(SXNET * * psx, const char * zone, const char * user, int userlen);

c_proto int SXNET_add_id_INTEGER(SXNET * * psx, ASN1_INTEGER * izone, const char * user, int userlen);

c_proto ASN1_OCTET_STRING * SXNET_get_id_INTEGER(SXNET * sx, ASN1_INTEGER * zone);

c_proto char * i2s_ASN1_INTEGER(X509V3_EXT_METHOD * meth, const ASN1_INTEGER * aint);

c_proto ASN1_INTEGER * s2i_ASN1_INTEGER(X509V3_EXT_METHOD * meth, const char * value);

c_proto static int sxnet_i2r(X509V3_EXT_METHOD * method, SXNET * sx, BIO * out, int indent);

c_proto static SXNET * sxnet_v2i(X509V3_EXT_METHOD * method, X509V3_CTX * ctx, struct stack_st_CONF_VALUE * nval);

c_global const X509V3_EXT_METHOD ossl_v3_sxnet = {
  143, 4, (SXNET_it), 0, 0, 0, 0, 0,
  0, 0, (X509V3_EXT_V2I)sxnet_v2i, (X509V3_EXT_I2R)sxnet_i2r, 0, ((void *)0)
};

c_global static const ASN1_TEMPLATE SXNETID_seq_tt[2] = { { (0), (0), __builtin_offsetof(SXNETID, zone), "zone", (ASN1_INTEGER_it) }, { (0), (0), __builtin_offsetof(SXNETID, user), "user", (ASN1_OCTET_STRING_it) } };

c_fn const ASN1_ITEM * SXNETID_it(void) {
  static const ASN1_ITEM local_it = { 1, 16, SXNETID_seq_tt, (sizeof((SXNETID_seq_tt))) / (sizeof(ASN1_TEMPLATE)), ((void *)0), (sizeof(SXNETID)), "SXNETID" };
  return &local_it;
}

c_fn SXNETID * d2i_SXNETID(SXNETID * * a, const unsigned char * * in, long len) {
  return (SXNETID *)ASN1_item_d2i((ASN1_VALUE * *)a, in, len, (SXNETID_it()));
}

c_fn int i2d_SXNETID(const SXNETID * a, unsigned char * * out) {
  return ASN1_item_i2d((const ASN1_VALUE *)a, out, (SXNETID_it()));
}

c_fn SXNETID * SXNETID_new(void) {
  return (SXNETID *)ASN1_item_new((SXNETID_it()));
}

c_fn void SXNETID_free(SXNETID * a) {
  ASN1_item_free((ASN1_VALUE *)a, (SXNETID_it()));
}

c_global static const ASN1_TEMPLATE SXNET_seq_tt[2] = { { (0), (0), __builtin_offsetof(SXNET, version), "version", (ASN1_INTEGER_it) }, { ((2 << 1)), (0), __builtin_offsetof(SXNET, ids), "ids", (SXNETID_it) } };

c_fn const ASN1_ITEM * SXNET_it(void) {
  static const ASN1_ITEM local_it = { 1, 16, SXNET_seq_tt, (sizeof((SXNET_seq_tt))) / (sizeof(ASN1_TEMPLATE)), ((void *)0), (sizeof(SXNET)), "SXNET" };
  return &local_it;
}

c_fn SXNET * d2i_SXNET(SXNET * * a, const unsigned char * * in, long len) {
  return (SXNET *)ASN1_item_d2i((ASN1_VALUE * *)a, in, len, (SXNET_it()));
}

c_fn int i2d_SXNET(const SXNET * a, unsigned char * * out) {
  return ASN1_item_i2d((const ASN1_VALUE *)a, out, (SXNET_it()));
}

c_fn SXNET * SXNET_new(void) {
  return (SXNET *)ASN1_item_new((SXNET_it()));
}

c_fn void SXNET_free(SXNET * a) {
  ASN1_item_free((ASN1_VALUE *)a, (SXNET_it()));
}

c_fn static int sxnet_i2r(X509V3_EXT_METHOD * method, SXNET * sx, BIO * out, int indent) {
  int64_t v;
  char * tmp;
  SXNETID * id;
  int i;
  if (!ASN1_INTEGER_get_int64(&v, sx->version) || v >= 9223372036854775807L || v < (-9223372036854775807L - 1L)) {
    BIO_printf(out, "%*sVersion: <unsupported>", indent, "");
  } else {
    long vl = (long)v;
    BIO_printf(out, "%*sVersion: %ld (0x%lX)", indent, "", vl + 1, vl);
  }
  for (i = 0; i < OPENSSL_sk_num(ossl_check_const_SXNETID_sk_type(sx->ids)); i++) {
    id = ((SXNETID *)OPENSSL_sk_value(ossl_check_const_SXNETID_sk_type(sx->ids), (i)));
    tmp = i2s_ASN1_INTEGER(((void *)0), id->zone);
    if (tmp == ((void *)0))
      return 0;
    BIO_printf(out, "\x0a%*sZone: %s, User: ", indent, "", tmp);
    CRYPTO_free(tmp, "crypto/x509/v3_sxnet.c", 84);
    ASN1_STRING_print(out, id->user);
  }
  return 1;
}

c_fn static SXNET * sxnet_v2i(X509V3_EXT_METHOD * method, X509V3_CTX * ctx, struct stack_st_CONF_VALUE * nval) {
  CONF_VALUE * cnf;
  SXNET * sx = ((void *)0);
  int i;
  for (i = 0; i < OPENSSL_sk_num(ossl_check_const_CONF_VALUE_sk_type(nval)); i++) {
    cnf = ((CONF_VALUE *)OPENSSL_sk_value(ossl_check_const_CONF_VALUE_sk_type(nval), (i)));
    if (!SXNET_add_id_asc(&sx, cnf->name, cnf->value, -1)) {
      SXNET_free(sx);
      return ((void *)0);
    }
  }
  return sx;
}

c_fn int SXNET_add_id_asc(SXNET * * psx, const char * zone, const char * user, int userlen) {
  ASN1_INTEGER * izone;
  if ((izone = s2i_ASN1_INTEGER(((void *)0), zone)) == ((void *)0)) {
    (ERR_new(), ERR_set_debug("crypto/x509/v3_sxnet.c", 125, __func__), ERR_set_error)((34), (131), ((void *)0));
    return 0;
  }
  if (!SXNET_add_id_INTEGER(psx, izone, user, userlen)) {
    ASN1_INTEGER_free(izone);
    return 0;
  }
  return 1;
}

c_fn int SXNET_add_id_ulong(SXNET * * psx, unsigned long lzone, const char * user, int userlen) {
  ASN1_INTEGER * izone;
  if ((izone = ASN1_INTEGER_new()) == ((void *)0) || !ASN1_INTEGER_set(izone, lzone)) {
    (ERR_new(), ERR_set_debug("crypto/x509/v3_sxnet.c", 144, __func__), ERR_set_error)((34), ((13 | (2 << 18L))), ((void *)0));
    ASN1_INTEGER_free(izone);
    return 0;
  }
  if (!SXNET_add_id_INTEGER(psx, izone, user, userlen)) {
    ASN1_INTEGER_free(izone);
    return 0;
  }
  return 1;
}

c_fn int SXNET_add_id_INTEGER(SXNET * * psx, ASN1_INTEGER * zone, const char * user, int userlen) {
  SXNET * sx = ((void *)0);
  SXNETID * id = ((void *)0);
  if (psx == ((void *)0) || zone == ((void *)0) || user == ((void *)0)) {
    (ERR_new(), ERR_set_debug("crypto/x509/v3_sxnet.c", 167, __func__), ERR_set_error)((34), (107), ((void *)0));
    return 0;
  }
  if (userlen == -1)
    userlen = (int)strlen(user);
  if (userlen > 64) {
    (ERR_new(), ERR_set_debug("crypto/x509/v3_sxnet.c", 173, __func__), ERR_set_error)((34), (132), ((void *)0));
    return 0;
  }
  if (*psx == ((void *)0)) {
    if ((sx = SXNET_new()) == ((void *)0)) {
      (ERR_new(), ERR_set_debug("crypto/x509/v3_sxnet.c", 178, __func__), ERR_set_error)((34), ((13 | (2 << 18L))), ((void *)0));
      goto err;
    }
    if (!ASN1_INTEGER_set(sx->version, 0)) {
      (ERR_new(), ERR_set_debug("crypto/x509/v3_sxnet.c", 182, __func__), ERR_set_error)((34), ((13 | (2 << 18L))), ((void *)0));
      goto err;
    }
  } else
    sx = *psx;
  if (SXNET_get_id_INTEGER(sx, zone)) {
    (ERR_new(), ERR_set_debug("crypto/x509/v3_sxnet.c", 188, __func__), ERR_set_error)((34), (133), ((void *)0));
    if (*psx == ((void *)0))
      SXNET_free(sx);
    return 0;
  }
  if ((id = SXNETID_new()) == ((void *)0)) {
    (ERR_new(), ERR_set_debug("crypto/x509/v3_sxnet.c", 195, __func__), ERR_set_error)((34), ((13 | (2 << 18L))), ((void *)0));
    goto err;
  }
  if (!ASN1_OCTET_STRING_set(id->user, (const unsigned char *)user, userlen)) {
    (ERR_new(), ERR_set_debug("crypto/x509/v3_sxnet.c", 200, __func__), ERR_set_error)((34), ((13 | (2 << 18L))), ((void *)0));
    goto err;
  }
  if (!OPENSSL_sk_push(ossl_check_SXNETID_sk_type(sx->ids), ossl_check_SXNETID_type(id))) {
    (ERR_new(), ERR_set_debug("crypto/x509/v3_sxnet.c", 204, __func__), ERR_set_error)((34), ((15 | (2 << 18L))), ((void *)0));
    goto err;
  }
  ASN1_INTEGER_free(id->zone);
  id->zone = zone;
  *psx = sx;
  return 1;
  err:
  SXNETID_free(id);
  if (*psx == ((void *)0))
    SXNET_free(sx);
  return 0;
}

c_fn ASN1_OCTET_STRING * SXNET_get_id_asc(SXNET * sx, const char * zone) {
  ASN1_INTEGER * izone;
  ASN1_OCTET_STRING * oct;
  if ((izone = s2i_ASN1_INTEGER(((void *)0), zone)) == ((void *)0)) {
    (ERR_new(), ERR_set_debug("crypto/x509/v3_sxnet.c", 225, __func__), ERR_set_error)((34), (131), ((void *)0));
    return ((void *)0);
  }
  oct = SXNET_get_id_INTEGER(sx, izone);
  ASN1_INTEGER_free(izone);
  return oct;
}

c_fn ASN1_OCTET_STRING * SXNET_get_id_ulong(SXNET * sx, unsigned long lzone) {
  ASN1_INTEGER * izone;
  ASN1_OCTET_STRING * oct;
  if ((izone = ASN1_INTEGER_new()) == ((void *)0) || !ASN1_INTEGER_set(izone, lzone)) {
    (ERR_new(), ERR_set_debug("crypto/x509/v3_sxnet.c", 240, __func__), ERR_set_error)((34), ((13 | (2 << 18L))), ((void *)0));
    ASN1_INTEGER_free(izone);
    return ((void *)0);
  }
  oct = SXNET_get_id_INTEGER(sx, izone);
  ASN1_INTEGER_free(izone);
  return oct;
}

c_fn ASN1_OCTET_STRING * SXNET_get_id_INTEGER(SXNET * sx, ASN1_INTEGER * zone) {
  SXNETID * id;
  int i;
  for (i = 0; i < OPENSSL_sk_num(ossl_check_const_SXNETID_sk_type(sx->ids)); i++) {
    id = ((SXNETID *)OPENSSL_sk_value(ossl_check_const_SXNETID_sk_type(sx->ids), (i)));
    if (!ASN1_INTEGER_cmp(id->zone, zone))
      return id->user;
  }
  return ((void *)0);
}

c_tu_end sourceTU

end OpenSSL.CryptoX509.V3Sxnet
