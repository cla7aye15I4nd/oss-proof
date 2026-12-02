import C99.DSL

set_option maxRecDepth 2000000
set_option maxHeartbeats 0

namespace OpenSSL.CryptoRsa.RsaAsn1

open C99

c_tu_begin sourceTU "crypto/rsa/rsa_asn1.c"

c_typedef int __int32_t;

c_typedef __int32_t int32_t;

c_fwd struct stack_st;

c_typedef struct stack_st OPENSSL_STACK;

c_proto int OPENSSL_sk_num(const OPENSSL_STACK * arg0);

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

c_fwd struct bignum_st;

c_typedef struct bignum_st BIGNUM;

c_fwd struct bignum_ctx;

c_typedef struct bignum_ctx BN_CTX;

c_fwd struct bn_mont_ctx_st;

c_typedef struct bn_mont_ctx_st BN_MONT_CTX;

c_fwd struct bn_gencb_st;

c_typedef struct bn_gencb_st BN_GENCB;

c_fwd struct rsa_st;

c_typedef struct rsa_st RSA;

c_fwd struct rsa_meth_st;

c_typedef struct rsa_meth_st RSA_METHOD;

c_fwd struct rsa_pss_params_st;

c_typedef struct rsa_pss_params_st RSA_PSS_PARAMS;

c_fwd struct rsa_oaep_params_st;

c_typedef struct rsa_oaep_params_st RSA_OAEP_PARAMS;

c_fwd struct X509_algor_st;

c_typedef struct X509_algor_st X509_ALGOR;

c_fwd struct crypto_ex_data_st;

c_typedef struct crypto_ex_data_st CRYPTO_EX_DATA;

c_fwd struct ossl_lib_ctx_st;

c_typedef struct ossl_lib_ctx_st OSSL_LIB_CTX;

c_typedef void CRYPTO_RWLOCK;

c_fwd struct stack_st_void;

c_struct crypto_ex_data_st {
  OSSL_LIB_CTX * ctx;
  struct stack_st_void * sk;
};

c_fwd struct stack_st_void;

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

c_proto extern const ASN1_ITEM * ASN1_INTEGER_it(void);

c_proto void * ASN1_item_dup(const ASN1_ITEM * it, const void * x);

c_proto ASN1_VALUE * ASN1_item_new(const ASN1_ITEM * it);

c_proto void ASN1_item_free(ASN1_VALUE * val, const ASN1_ITEM * it);

c_proto ASN1_VALUE * ASN1_item_d2i(ASN1_VALUE * * val, const unsigned char * * in, long len, const ASN1_ITEM * it);

c_proto int ASN1_item_i2d(const ASN1_VALUE * val, unsigned char * * out, const ASN1_ITEM * it);

c_proto void ERR_new(void);

c_proto void ERR_set_debug(const char * file, int line, const char * func);

c_proto void ERR_set_error(int lib, int reason, const char * fmt, ...);

c_proto extern RSA * RSA_new(void);

c_proto extern void RSA_free(RSA * r);

c_proto extern const ASN1_ITEM * RSAPublicKey_it(void);

c_proto extern const ASN1_ITEM * RSAPrivateKey_it(void);

c_struct rsa_pss_params_st {
  X509_ALGOR * hashAlgorithm;
  X509_ALGOR * maskGenAlgorithm;
  ASN1_INTEGER * saltLength;
  ASN1_INTEGER * trailerField;
  X509_ALGOR * maskHash;
};

c_proto extern const ASN1_ITEM * RSA_PSS_PARAMS_it(void);

c_struct rsa_oaep_params_st {
  X509_ALGOR * hashFunc;
  X509_ALGOR * maskGenFunc;
  X509_ALGOR * pSourceFunc;
  X509_ALGOR * maskHash;
};

c_proto extern const ASN1_ITEM * RSA_OAEP_PARAMS_it(void);

c_struct X509_algor_st {
  ASN1_OBJECT * algorithm;
  ASN1_TYPE * parameter;
};

c_proto extern void X509_ALGOR_free(X509_ALGOR * a);

c_proto extern const ASN1_ITEM * X509_ALGOR_it(void);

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

c_proto extern const ASN1_ITEM * CBIGNUM_it(void);

c_proto extern const ASN1_ITEM * BIGNUM_it(void);

c_proto extern const ASN1_ITEM * INT32_it(void);

c_typedef struct {
  _Atomic(int) val;
} CRYPTO_REF_COUNT;

c_struct rsa_pss_params_30_st {
  int hash_algorithm_nid;
  struct {
    int algorithm_nid;
    int hash_algorithm_nid;
  } mask_gen;
  int salt_len;
  int trailer_field;
};

c_typedef struct rsa_pss_params_30_st RSA_PSS_PARAMS_30;

c_struct rsa_prime_info_st {
  BIGNUM * r;
  BIGNUM * d;
  BIGNUM * t;
  BIGNUM * pp;
  BN_MONT_CTX * m;
};

c_typedef struct rsa_prime_info_st RSA_PRIME_INFO;

c_proto extern const ASN1_ITEM * RSA_PRIME_INFO_it(void);

c_fwd struct stack_st_RSA_PRIME_INFO;

c_pp "__attribute__((unused))"
c_fn static inline int sk_RSA_PRIME_INFO_num(const struct stack_st_RSA_PRIME_INFO * sk) {
  return OPENSSL_sk_num((const OPENSSL_STACK *)sk);
}

c_struct rsa_st {
  int dummy_zero;
  OSSL_LIB_CTX * libctx;
  int32_t version;
  const RSA_METHOD * meth;
  BIGNUM * n;
  BIGNUM * e;
  BIGNUM * d;
  BIGNUM * p;
  BIGNUM * q;
  BIGNUM * dmp1;
  BIGNUM * dmq1;
  BIGNUM * iqmp;
  RSA_PSS_PARAMS_30 pss_params;
  RSA_PSS_PARAMS * pss;
  struct stack_st_RSA_PRIME_INFO * prime_infos;
  CRYPTO_EX_DATA ex_data;
  CRYPTO_REF_COUNT references;
  int flags;
  BN_MONT_CTX * _method_mod_n;
  BN_MONT_CTX * _method_mod_p;
  BN_MONT_CTX * _method_mod_q;
  void * blindings_sa;
  CRYPTO_RWLOCK * lock;
  int dirty_cnt;
};

c_struct rsa_meth_st {
  char * name;
  int (*rsa_pub_enc)(int, const unsigned char *, unsigned char *, RSA *, int);
  int (*rsa_pub_dec)(int, const unsigned char *, unsigned char *, RSA *, int);
  int (*rsa_priv_enc)(int, const unsigned char *, unsigned char *, RSA *, int);
  int (*rsa_priv_dec)(int, const unsigned char *, unsigned char *, RSA *, int);
  int (*rsa_mod_exp)(BIGNUM *, const BIGNUM *, RSA *, BN_CTX *);
  int (*bn_mod_exp)(BIGNUM *, const BIGNUM *, const BIGNUM *, const BIGNUM *, BN_CTX *, BN_MONT_CTX *);
  int (*init)(RSA *);
  int (*finish)(RSA *);
  int flags;
  char * app_data;
  int (*rsa_sign)(int, const unsigned char *, unsigned int, unsigned char *, unsigned int *, const RSA *);
  int (*rsa_verify)(int, const unsigned char *, unsigned int, const unsigned char *, unsigned int, const RSA *);
  int (*rsa_keygen)(RSA *, int, BIGNUM *, BN_GENCB *);
  int (*rsa_multi_prime_keygen)(RSA *, int, int, BIGNUM *, BN_GENCB *);
};

c_proto int ossl_rsa_multip_calc_product(RSA * rsa);

c_fn static int rsa_cb(int operation, ASN1_VALUE * * pval, const ASN1_ITEM * it, void * exarg) {
  if (operation == 0) {
    *pval = (ASN1_VALUE *)RSA_new();
    if (*pval != ((void *)0))
      return 2;
    return 0;
  } else
    if (operation == 2) {
      RSA_free((RSA *)*pval);
      *pval = ((void *)0);
      return 2;
    } else
      if (operation == 5) {
        if (((RSA *)*pval)->version != 1) {
          return 1;
        }
        if (sk_RSA_PRIME_INFO_num(((RSA *)*pval)->prime_infos) > 5 - 2) {
          (ERR_new(), ERR_set_debug("crypto/rsa/rsa_asn1.c", 51, __func__), ERR_set_error)((4), (167), ((void *)0));
          return 0;
        }
        return (ossl_rsa_multip_calc_product((RSA *)*pval) == 1) ? 2 : 0;
      }
  return 1;
}

c_global static const ASN1_TEMPLATE RSA_PRIME_INFO_seq_tt[3] = { { (0), (0), __builtin_offsetof(RSA_PRIME_INFO, r), "r", (CBIGNUM_it) }, { (0), (0), __builtin_offsetof(RSA_PRIME_INFO, d), "d", (CBIGNUM_it) }, { (0), (0), __builtin_offsetof(RSA_PRIME_INFO, t), "t", (CBIGNUM_it) } };

c_fn const ASN1_ITEM * RSA_PRIME_INFO_it(void) {
  static const ASN1_ITEM local_it = { 1, 16, RSA_PRIME_INFO_seq_tt, (sizeof((RSA_PRIME_INFO_seq_tt))) / (sizeof(ASN1_TEMPLATE)), ((void *)0), (sizeof(RSA_PRIME_INFO)), "RSA_PRIME_INFO" };
  return &local_it;
}

c_global static const ASN1_AUX RSAPrivateKey_aux = { ((void *)0), 0, 0, 0, rsa_cb, 0, ((void *)0) };

c_global static const ASN1_TEMPLATE RSAPrivateKey_seq_tt[10] = {
  { ((1 << 12)), (0), __builtin_offsetof(RSA, version), "version", (INT32_it) }, { (0), (0), __builtin_offsetof(RSA, n), "n", (BIGNUM_it) }, { (0), (0), __builtin_offsetof(RSA, e), "e", (BIGNUM_it) }, { (0), (0), __builtin_offsetof(RSA, d), "d", (CBIGNUM_it) }, { (0), (0), __builtin_offsetof(RSA, p), "p", (CBIGNUM_it) }, { (0), (0), __builtin_offsetof(RSA, q), "q", (CBIGNUM_it) }, { (0), (0), __builtin_offsetof(RSA, dmp1), "dmp1", (CBIGNUM_it) }, { (0), (0), __builtin_offsetof(RSA, dmq1), "dmq1", (CBIGNUM_it) },
  { (0), (0), __builtin_offsetof(RSA, iqmp), "iqmp", (CBIGNUM_it) }, { ((2 << 1) | (1)), (0), __builtin_offsetof(RSA, prime_infos), "prime_infos", (RSA_PRIME_INFO_it) }
};

c_fn const ASN1_ITEM * RSAPrivateKey_it(void) {
  static const ASN1_ITEM local_it = { 1, 16, RSAPrivateKey_seq_tt, (sizeof((RSAPrivateKey_seq_tt))) / (sizeof(ASN1_TEMPLATE)), &RSAPrivateKey_aux, (sizeof(RSA)), "RSAPrivateKey" };
  return &local_it;
}

c_global static const ASN1_AUX RSAPublicKey_aux = { ((void *)0), 0, 0, 0, rsa_cb, 0, ((void *)0) };

c_global static const ASN1_TEMPLATE RSAPublicKey_seq_tt[2] = { { (0), (0), __builtin_offsetof(RSA, n), "n", (BIGNUM_it) }, { (0), (0), __builtin_offsetof(RSA, e), "e", (BIGNUM_it) } };

c_fn const ASN1_ITEM * RSAPublicKey_it(void) {
  static const ASN1_ITEM local_it = { 1, 16, RSAPublicKey_seq_tt, (sizeof((RSAPublicKey_seq_tt))) / (sizeof(ASN1_TEMPLATE)), &RSAPublicKey_aux, (sizeof(RSA)), "RSAPublicKey" };
  return &local_it;
}

c_fn static int rsa_pss_cb(int operation, ASN1_VALUE * * pval, const ASN1_ITEM * it, void * exarg) {
  if (operation == 2) {
    RSA_PSS_PARAMS * pss = (RSA_PSS_PARAMS *)*pval;
    X509_ALGOR_free(pss->maskHash);
  }
  return 1;
}

c_global static const ASN1_AUX RSA_PSS_PARAMS_aux = { ((void *)0), 0, 0, 0, rsa_pss_cb, 0, ((void *)0) };

c_global static const ASN1_TEMPLATE RSA_PSS_PARAMS_seq_tt[4] = { { (((2 << 3) | (2 << 6)) | ((1))), (0), __builtin_offsetof(RSA_PSS_PARAMS, hashAlgorithm), "hashAlgorithm", (X509_ALGOR_it) }, { (((2 << 3) | (2 << 6)) | ((1))), (1), __builtin_offsetof(RSA_PSS_PARAMS, maskGenAlgorithm), "maskGenAlgorithm", (X509_ALGOR_it) }, { (((2 << 3) | (2 << 6)) | ((1))), (2), __builtin_offsetof(RSA_PSS_PARAMS, saltLength), "saltLength", (ASN1_INTEGER_it) }, { (((2 << 3) | (2 << 6)) | ((1))), (3), __builtin_offsetof(RSA_PSS_PARAMS, trailerField), "trailerField", (ASN1_INTEGER_it) } };

c_fn const ASN1_ITEM * RSA_PSS_PARAMS_it(void) {
  static const ASN1_ITEM local_it = { 1, 16, RSA_PSS_PARAMS_seq_tt, (sizeof((RSA_PSS_PARAMS_seq_tt))) / (sizeof(ASN1_TEMPLATE)), &RSA_PSS_PARAMS_aux, (sizeof(RSA_PSS_PARAMS)), "RSA_PSS_PARAMS" };
  return &local_it;
}

c_fn RSA_PSS_PARAMS * d2i_RSA_PSS_PARAMS(RSA_PSS_PARAMS * * a, const unsigned char * * in, long len) {
  return (RSA_PSS_PARAMS *)ASN1_item_d2i((ASN1_VALUE * *)a, in, len, (RSA_PSS_PARAMS_it()));
}

c_fn int i2d_RSA_PSS_PARAMS(const RSA_PSS_PARAMS * a, unsigned char * * out) {
  return ASN1_item_i2d((const ASN1_VALUE *)a, out, (RSA_PSS_PARAMS_it()));
}

c_fn RSA_PSS_PARAMS * RSA_PSS_PARAMS_new(void) {
  return (RSA_PSS_PARAMS *)ASN1_item_new((RSA_PSS_PARAMS_it()));
}

c_fn void RSA_PSS_PARAMS_free(RSA_PSS_PARAMS * a) {
  ASN1_item_free((ASN1_VALUE *)a, (RSA_PSS_PARAMS_it()));
}

c_fn RSA_PSS_PARAMS * RSA_PSS_PARAMS_dup(const RSA_PSS_PARAMS * x) {
  return ASN1_item_dup((RSA_PSS_PARAMS_it()), x);
}

c_fn static int rsa_oaep_cb(int operation, ASN1_VALUE * * pval, const ASN1_ITEM * it, void * exarg) {
  if (operation == 2) {
    RSA_OAEP_PARAMS * oaep = (RSA_OAEP_PARAMS *)*pval;
    X509_ALGOR_free(oaep->maskHash);
  }
  return 1;
}

c_global static const ASN1_AUX RSA_OAEP_PARAMS_aux = { ((void *)0), 0, 0, 0, rsa_oaep_cb, 0, ((void *)0) };

c_global static const ASN1_TEMPLATE RSA_OAEP_PARAMS_seq_tt[3] = { { (((2 << 3) | (2 << 6)) | ((1))), (0), __builtin_offsetof(RSA_OAEP_PARAMS, hashFunc), "hashFunc", (X509_ALGOR_it) }, { (((2 << 3) | (2 << 6)) | ((1))), (1), __builtin_offsetof(RSA_OAEP_PARAMS, maskGenFunc), "maskGenFunc", (X509_ALGOR_it) }, { (((2 << 3) | (2 << 6)) | ((1))), (2), __builtin_offsetof(RSA_OAEP_PARAMS, pSourceFunc), "pSourceFunc", (X509_ALGOR_it) } };

c_fn const ASN1_ITEM * RSA_OAEP_PARAMS_it(void) {
  static const ASN1_ITEM local_it = { 1, 16, RSA_OAEP_PARAMS_seq_tt, (sizeof((RSA_OAEP_PARAMS_seq_tt))) / (sizeof(ASN1_TEMPLATE)), &RSA_OAEP_PARAMS_aux, (sizeof(RSA_OAEP_PARAMS)), "RSA_OAEP_PARAMS" };
  return &local_it;
}

c_fn RSA_OAEP_PARAMS * d2i_RSA_OAEP_PARAMS(RSA_OAEP_PARAMS * * a, const unsigned char * * in, long len) {
  return (RSA_OAEP_PARAMS *)ASN1_item_d2i((ASN1_VALUE * *)a, in, len, (RSA_OAEP_PARAMS_it()));
}

c_fn int i2d_RSA_OAEP_PARAMS(const RSA_OAEP_PARAMS * a, unsigned char * * out) {
  return ASN1_item_i2d((const ASN1_VALUE *)a, out, (RSA_OAEP_PARAMS_it()));
}

c_fn RSA_OAEP_PARAMS * RSA_OAEP_PARAMS_new(void) {
  return (RSA_OAEP_PARAMS *)ASN1_item_new((RSA_OAEP_PARAMS_it()));
}

c_fn void RSA_OAEP_PARAMS_free(RSA_OAEP_PARAMS * a) {
  ASN1_item_free((ASN1_VALUE *)a, (RSA_OAEP_PARAMS_it()));
}

c_fn RSA * d2i_RSAPrivateKey(RSA * * a, const unsigned char * * in, long len) {
  return (RSA *)ASN1_item_d2i((ASN1_VALUE * *)a, in, len, (RSAPrivateKey_it()));
}

c_fn int i2d_RSAPrivateKey(const RSA * a, unsigned char * * out) {
  return ASN1_item_i2d((const ASN1_VALUE *)a, out, (RSAPrivateKey_it()));
}

c_fn RSA * d2i_RSAPublicKey(RSA * * a, const unsigned char * * in, long len) {
  return (RSA *)ASN1_item_d2i((ASN1_VALUE * *)a, in, len, (RSAPublicKey_it()));
}

c_fn int i2d_RSAPublicKey(const RSA * a, unsigned char * * out) {
  return ASN1_item_i2d((const ASN1_VALUE *)a, out, (RSAPublicKey_it()));
}

c_fn RSA * RSAPublicKey_dup(const RSA * rsa) {
  return ASN1_item_dup((RSAPublicKey_it()), rsa);
}

c_fn RSA * RSAPrivateKey_dup(const RSA * rsa) {
  return ASN1_item_dup((RSAPrivateKey_it()), rsa);
}

c_tu_end sourceTU

end OpenSSL.CryptoRsa.RsaAsn1
