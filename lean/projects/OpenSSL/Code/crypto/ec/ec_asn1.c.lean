import C99.DSL

set_option maxRecDepth 2000000
set_option maxHeartbeats 0

namespace OpenSSL.CryptoEc.EcAsn1

open C99

c_tu_begin sourceTU "crypto/ec/ec_asn1.c"


c_typedef unsigned long size_t;

c_pp "extern void * memcpy(void *restrict, const void *restrict, size_t) __attribute__((nothrow, nonnull(1, 2)));"
c_proto extern void * memcpy(void * __dest, const void * __src, size_t __n);

c_pp "extern void * memset(void *, int, size_t) __attribute__((nothrow, nonnull(1)));"
c_proto extern void * memset(void * __s, int __c, size_t __n);

c_typedef unsigned char __uint8_t;

c_typedef int __int32_t;

c_typedef unsigned int __uint32_t;

c_typedef unsigned long __uint64_t;

c_typedef __int32_t int32_t;

c_typedef __uint8_t uint8_t;

c_typedef __uint32_t uint32_t;

c_typedef __uint64_t uint64_t;

c_typedef unsigned long uintptr_t;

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

c_typedef int ASN1_NULL;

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

c_fwd struct buf_mem_st;

c_typedef struct buf_mem_st BUF_MEM;

c_fwd struct ec_key_st;

c_typedef struct ec_key_st EC_KEY;

c_fwd struct ec_key_method_st;

c_typedef struct ec_key_method_st EC_KEY_METHOD;

c_fwd struct crypto_ex_data_st;

c_typedef struct crypto_ex_data_st CRYPTO_EX_DATA;

c_fwd struct ossl_lib_ctx_st;

c_typedef struct ossl_lib_ctx_st OSSL_LIB_CTX;

c_typedef enum { POINT_CONVERSION_COMPRESSED = 2, POINT_CONVERSION_UNCOMPRESSED = 4, POINT_CONVERSION_HYBRID = 6 } point_conversion_form_t;

c_fwd struct stack_st_void;

c_struct crypto_ex_data_st {
  OSSL_LIB_CTX * ctx;
  struct stack_st_void * sk;
};

c_fwd struct stack_st_void;

c_pp "void * CRYPTO_malloc(size_t, const char *, int) __attribute__((malloc));"
c_proto void * CRYPTO_malloc(size_t num, const char * file, int line);

c_pp "void * CRYPTO_zalloc(size_t, const char *, int) __attribute__((malloc));"
c_proto void * CRYPTO_zalloc(size_t num, const char * file, int line);

c_proto void CRYPTO_free(void * ptr, const char * file, int line);

c_proto void CRYPTO_clear_free(void * ptr, size_t num, const char * file, int line);

c_proto int BN_is_zero(const BIGNUM * a);

c_proto BN_CTX * BN_CTX_new(void);

c_proto void BN_CTX_free(BN_CTX * c);

c_proto int BN_num_bits(const BIGNUM * a);

c_proto BIGNUM * BN_new(void);

c_proto void BN_clear_free(BIGNUM * a);

c_proto BIGNUM * BN_bin2bn(const unsigned char * s, int len, BIGNUM * ret);

c_proto int BN_bn2binpad(const BIGNUM * a, unsigned char * to, int tolen);

c_proto int BN_is_negative(const BIGNUM * b);

c_proto void BN_free(BIGNUM * a);

c_proto int BN_set_bit(BIGNUM * a, int n);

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

c_proto extern void ASN1_TYPE_free(ASN1_TYPE * a);

c_proto extern const ASN1_ITEM * ASN1_ANY_it(void);

c_proto void ASN1_OBJECT_free(ASN1_OBJECT * a);

c_proto extern const ASN1_ITEM * ASN1_OBJECT_it(void);

c_proto void ASN1_STRING_set0(ASN1_STRING * str, void * data, int len);

c_proto size_t ASN1_STRING_get_length(const ASN1_STRING * x);

c_proto const unsigned char * ASN1_STRING_get0_data(const ASN1_STRING * x);

c_proto extern ASN1_BIT_STRING * ASN1_BIT_STRING_new(void);

c_proto extern void ASN1_BIT_STRING_free(ASN1_BIT_STRING * a);

c_proto extern const ASN1_ITEM * ASN1_BIT_STRING_it(void);

c_proto int ASN1_BIT_STRING_set1(ASN1_BIT_STRING * abs, const uint8_t * data, size_t length, int unused_bits);

c_proto extern ASN1_INTEGER * ASN1_INTEGER_new(void);

c_proto extern const ASN1_ITEM * ASN1_INTEGER_it(void);

c_proto extern ASN1_OCTET_STRING * ASN1_OCTET_STRING_new(void);

c_proto extern const ASN1_ITEM * ASN1_OCTET_STRING_it(void);

c_proto int ASN1_OCTET_STRING_set(ASN1_OCTET_STRING * str, const unsigned char * data, int len);

c_proto extern ASN1_NULL * ASN1_NULL_new(void);

c_proto extern const ASN1_ITEM * ASN1_NULL_it(void);

c_proto int ASN1_INTEGER_set(ASN1_INTEGER * a, long v);

c_proto long ASN1_INTEGER_get(const ASN1_INTEGER * a);

c_proto ASN1_INTEGER * BN_to_ASN1_INTEGER(const BIGNUM * bn, ASN1_INTEGER * ai);

c_proto BIGNUM * ASN1_INTEGER_to_BN(const ASN1_INTEGER * ai, BIGNUM * bn);

c_proto ASN1_VALUE * ASN1_item_new(const ASN1_ITEM * it);

c_proto void ASN1_item_free(ASN1_VALUE * val, const ASN1_ITEM * it);

c_proto ASN1_VALUE * ASN1_item_d2i(ASN1_VALUE * * val, const unsigned char * * in, long len, const ASN1_ITEM * it);

c_proto int ASN1_item_i2d(const ASN1_VALUE * val, unsigned char * * out, const ASN1_ITEM * it);

c_fwd struct ec_method_st;

c_typedef struct ec_method_st EC_METHOD;

c_fwd struct ec_group_st;

c_typedef struct ec_group_st EC_GROUP;

c_fwd struct ec_point_st;

c_typedef struct ec_point_st EC_POINT;

c_fwd struct ecpk_parameters_st;

c_typedef struct ecpk_parameters_st ECPKPARAMETERS;

c_fwd struct ec_parameters_st;

c_typedef struct ec_parameters_st ECPARAMETERS;

c_proto void EC_GROUP_free(EC_GROUP * group);

c_proto EC_GROUP * EC_GROUP_dup(const EC_GROUP * src);

c_proto int EC_GROUP_set_generator(EC_GROUP * group, const EC_POINT * generator, const BIGNUM * order, const BIGNUM * cofactor);

c_proto const EC_POINT * EC_GROUP_get0_generator(const EC_GROUP * group);

c_proto const BIGNUM * EC_GROUP_get0_order(const EC_GROUP * group);

c_proto const BIGNUM * EC_GROUP_get0_cofactor(const EC_GROUP * group);

c_proto int EC_GROUP_get_curve_name(const EC_GROUP * group);

c_proto int EC_GROUP_get_field_type(const EC_GROUP * group);

c_proto void EC_GROUP_set_asn1_flag(EC_GROUP * group, int flag);

c_proto int EC_GROUP_get_asn1_flag(const EC_GROUP * group);

c_proto void EC_GROUP_set_point_conversion_form(EC_GROUP * group, point_conversion_form_t form);

c_proto point_conversion_form_t EC_GROUP_get_point_conversion_form(const EC_GROUP * arg0);

c_proto size_t EC_GROUP_set_seed(EC_GROUP * arg0, const unsigned char * arg1, size_t len);

c_proto int EC_GROUP_get_curve(const EC_GROUP * group, BIGNUM * p, BIGNUM * a, BIGNUM * b, BN_CTX * ctx);

c_proto int EC_GROUP_get_degree(const EC_GROUP * group);

c_proto EC_GROUP * EC_GROUP_new_curve_GFp(const BIGNUM * p, const BIGNUM * a, const BIGNUM * b, BN_CTX * ctx);

c_proto EC_GROUP * EC_GROUP_new_curve_GF2m(const BIGNUM * p, const BIGNUM * a, const BIGNUM * b, BN_CTX * ctx);

c_proto EC_GROUP * EC_GROUP_new_by_curve_name(int nid);

c_proto EC_GROUP * EC_GROUP_new_from_ecparameters(const ECPARAMETERS * params);

c_proto ECPARAMETERS * EC_GROUP_get_ecparameters(const EC_GROUP * group, ECPARAMETERS * params);

c_proto EC_GROUP * EC_GROUP_new_from_ecpkparameters(const ECPKPARAMETERS * params);

c_proto ECPKPARAMETERS * EC_GROUP_get_ecpkparameters(const EC_GROUP * group, ECPKPARAMETERS * params);

c_proto int EC_GROUP_check_named_curve(const EC_GROUP * group, int nist_only, BN_CTX * ctx);

c_proto EC_POINT * EC_POINT_new(const EC_GROUP * group);

c_proto void EC_POINT_free(EC_POINT * point);

c_proto void EC_POINT_clear_free(EC_POINT * point);

c_proto size_t EC_POINT_point2oct(const EC_GROUP * group, const EC_POINT * p, point_conversion_form_t form, unsigned char * buf, size_t len, BN_CTX * ctx);

c_proto int EC_POINT_oct2point(const EC_GROUP * group, EC_POINT * p, const unsigned char * buf, size_t len, BN_CTX * ctx);

c_proto size_t EC_POINT_point2buf(const EC_GROUP * group, const EC_POINT * point, point_conversion_form_t form, unsigned char * * pbuf, BN_CTX * ctx);

c_proto extern const ASN1_ITEM * ECPKPARAMETERS_it(void);

c_proto extern ECPKPARAMETERS * ECPKPARAMETERS_new(void);

c_proto extern void ECPKPARAMETERS_free(ECPKPARAMETERS * a);

c_proto extern const ASN1_ITEM * ECPARAMETERS_it(void);

c_proto extern ECPARAMETERS * ECPARAMETERS_new(void);

c_proto extern void ECPARAMETERS_free(ECPARAMETERS * a);

c_proto int EC_GROUP_get_basis_type(const EC_GROUP * arg0);

c_proto int EC_GROUP_get_trinomial_basis(const EC_GROUP * arg0, unsigned int * k);

c_proto int EC_GROUP_get_pentanomial_basis(const EC_GROUP * arg0, unsigned int * k1, unsigned int * k2, unsigned int * k3);

c_proto EC_GROUP * d2i_ECPKParameters(EC_GROUP * * arg0, const unsigned char * * in, long len);

c_proto int i2d_ECPKParameters(const EC_GROUP * arg0, unsigned char * * out);

c_proto extern EC_KEY * EC_KEY_new(void);

c_proto extern void EC_KEY_set_flags(EC_KEY * key, int flags);

c_proto extern void EC_KEY_free(EC_KEY * key);

c_proto extern const EC_GROUP * EC_KEY_get0_group(const EC_KEY * key);

c_proto extern point_conversion_form_t EC_KEY_get_conv_form(const EC_KEY * key);

c_proto extern size_t EC_KEY_key2buf(const EC_KEY * key, point_conversion_form_t form, unsigned char * * pbuf, BN_CTX * ctx);

c_proto extern int EC_KEY_oct2key(EC_KEY * key, const unsigned char * buf, size_t len, BN_CTX * ctx);

c_proto extern int EC_KEY_oct2priv(EC_KEY * key, const unsigned char * buf, size_t len);

c_proto extern size_t EC_KEY_priv2buf(const EC_KEY * eckey, unsigned char * * pbuf);

c_fwd struct ECDSA_SIG_st;

c_typedef struct ECDSA_SIG_st ECDSA_SIG;

c_proto ECDSA_SIG * ECDSA_SIG_new(void);

c_proto void ECDSA_SIG_free(ECDSA_SIG * sig);

c_proto extern int i2d_ECDSA_SIG(const ECDSA_SIG * a, unsigned char * * out);

c_proto void ERR_new(void);

c_proto void ERR_set_debug(const char * file, int line, const char * func);

c_proto void ERR_set_error(int lib, int reason, const char * fmt, ...);

c_typedef struct {
  _Atomic(int) val;
} CRYPTO_REF_COUNT;

c_proto ASN1_OBJECT * OBJ_nid2obj(int n);

c_proto int OBJ_obj2nid(const ASN1_OBJECT * o);

c_proto size_t OBJ_length(const ASN1_OBJECT * obj);

c_struct ec_method_st {
  int flags;
  int field_type;
  int (*group_init)(EC_GROUP *);
  void (*group_finish)(EC_GROUP *);
  void (*group_clear_finish)(EC_GROUP *);
  int (*group_copy)(EC_GROUP *, const EC_GROUP *);
  int (*group_set_curve)(EC_GROUP *, const BIGNUM *, const BIGNUM *, const BIGNUM *, BN_CTX *);
  int (*group_get_curve)(const EC_GROUP *, BIGNUM *, BIGNUM *, BIGNUM *, BN_CTX *);
  int (*group_get_degree)(const EC_GROUP *);
  int (*group_order_bits)(const EC_GROUP *);
  int (*group_check_discriminant)(const EC_GROUP *, BN_CTX *);
  int (*point_init)(EC_POINT *);
  void (*point_finish)(EC_POINT *);
  void (*point_clear_finish)(EC_POINT *);
  int (*point_copy)(EC_POINT *, const EC_POINT *);
  int (*point_set_to_infinity)(const EC_GROUP *, EC_POINT *);
  int (*point_set_affine_coordinates)(const EC_GROUP *, EC_POINT *, const BIGNUM *, const BIGNUM *, BN_CTX *);
  int (*point_get_affine_coordinates)(const EC_GROUP *, const EC_POINT *, BIGNUM *, BIGNUM *, BN_CTX *);
  int (*point_set_compressed_coordinates)(const EC_GROUP *, EC_POINT *, const BIGNUM *, int, BN_CTX *);
  size_t (*point2oct)(const EC_GROUP *, const EC_POINT *, point_conversion_form_t, unsigned char *, size_t, BN_CTX *);
  int (*oct2point)(const EC_GROUP *, EC_POINT *, const unsigned char *, size_t, BN_CTX *);
  int (*add)(const EC_GROUP *, EC_POINT *, const EC_POINT *, const EC_POINT *, BN_CTX *);
  int (*dbl)(const EC_GROUP *, EC_POINT *, const EC_POINT *, BN_CTX *);
  int (*invert)(const EC_GROUP *, EC_POINT *, BN_CTX *);
  int (*is_at_infinity)(const EC_GROUP *, const EC_POINT *);
  int (*is_on_curve)(const EC_GROUP *, const EC_POINT *, BN_CTX *);
  int (*point_cmp)(const EC_GROUP *, const EC_POINT *, const EC_POINT *, BN_CTX *);
  int (*make_affine)(const EC_GROUP *, EC_POINT *, BN_CTX *);
  int (*points_make_affine)(const EC_GROUP *, size_t, EC_POINT * *, BN_CTX *);
  int (*mul)(const EC_GROUP *, EC_POINT *, const BIGNUM *, size_t, const EC_POINT * *, const BIGNUM * *, BN_CTX *);
  int (*precompute_mult)(EC_GROUP *, BN_CTX *);
  int (*have_precompute_mult)(const EC_GROUP *);
  int (*field_mul)(const EC_GROUP *, BIGNUM *, const BIGNUM *, const BIGNUM *, BN_CTX *);
  int (*field_sqr)(const EC_GROUP *, BIGNUM *, const BIGNUM *, BN_CTX *);
  int (*field_div)(const EC_GROUP *, BIGNUM *, const BIGNUM *, const BIGNUM *, BN_CTX *);
  int (*field_inv)(const EC_GROUP *, BIGNUM *, const BIGNUM *, BN_CTX *);
  int (*field_encode)(const EC_GROUP *, BIGNUM *, const BIGNUM *, BN_CTX *);
  int (*field_decode)(const EC_GROUP *, BIGNUM *, const BIGNUM *, BN_CTX *);
  int (*field_set_to_one)(const EC_GROUP *, BIGNUM *, BN_CTX *);
  size_t (*priv2oct)(const EC_KEY *, unsigned char *, size_t);
  int (*oct2priv)(EC_KEY *, const unsigned char *, size_t);
  int (*set_private)(EC_KEY *, const BIGNUM *);
  int (*keygen)(EC_KEY *);
  int (*keycheck)(const EC_KEY *);
  int (*keygenpub)(EC_KEY *);
  int (*keycopy)(EC_KEY *, const EC_KEY *);
  void (*keyfinish)(EC_KEY *);
  int (*ecdh_compute_key)(unsigned char * *, size_t *, const EC_POINT *, const EC_KEY *);
  int (*ecdsa_sign_setup)(EC_KEY *, BN_CTX *, BIGNUM * *, BIGNUM * *);
  ECDSA_SIG * (*ecdsa_sign_sig)(const unsigned char *, int, const BIGNUM *, const BIGNUM *, EC_KEY *);
  int (*ecdsa_verify_sig)(const unsigned char *, int, const ECDSA_SIG *, EC_KEY *);
  int (*field_inverse_mod_ord)(const EC_GROUP *, BIGNUM *, const BIGNUM *, BN_CTX *);
  int (*blind_coordinates)(const EC_GROUP *, EC_POINT *, BN_CTX *);
  int (*ladder_pre)(const EC_GROUP *, EC_POINT *, EC_POINT *, EC_POINT *, BN_CTX *);
  int (*ladder_step)(const EC_GROUP *, EC_POINT *, EC_POINT *, EC_POINT *, BN_CTX *);
  int (*ladder_post)(const EC_GROUP *, EC_POINT *, EC_POINT *, EC_POINT *, BN_CTX *);
  int (*group_full_init)(EC_GROUP *, const unsigned char *);
};

c_fwd struct nistp224_pre_comp_st;

c_typedef struct nistp224_pre_comp_st NISTP224_PRE_COMP;

c_fwd struct nistp256_pre_comp_st;

c_typedef struct nistp256_pre_comp_st NISTP256_PRE_COMP;

c_fwd struct nistp384_pre_comp_st;

c_typedef struct nistp384_pre_comp_st NISTP384_PRE_COMP;

c_fwd struct nistp521_pre_comp_st;

c_typedef struct nistp521_pre_comp_st NISTP521_PRE_COMP;

c_fwd struct nistz256_pre_comp_st;

c_typedef struct nistz256_pre_comp_st NISTZ256_PRE_COMP;

c_fwd struct ec_pre_comp_st;

c_typedef struct ec_pre_comp_st EC_PRE_COMP;

c_enum {
  PCT_none,
  PCT_nistp224,
  PCT_nistp256,
  PCT_nistp384,
  PCT_nistp521,
  PCT_nistz256,
  PCT_ec
};

c_struct ec_group_st {
  const EC_METHOD * meth;
  EC_POINT * generator;
  BIGNUM * order;
  BIGNUM * cofactor;
  int curve_name;
  int asn1_flag;
  int decoded_from_explicit_params;
  point_conversion_form_t asn1_form;
  unsigned char * seed;
  size_t seed_len;
  BIGNUM * field;
  int poly[6];
  BIGNUM * a;
  BIGNUM * b;
  int a_is_minus3;
  void * field_data1;
  void * field_data2;
  int (*field_mod_func)(BIGNUM *, const BIGNUM *, const BIGNUM *, BN_CTX *);
  BN_MONT_CTX * mont_data;
  unsigned int pre_comp_type;
  union {
    NISTP224_PRE_COMP * nistp224;
    NISTP256_PRE_COMP * nistp256;
    NISTP384_PRE_COMP * nistp384;
    NISTP521_PRE_COMP * nistp521;
    NISTZ256_PRE_COMP * nistz256;
    EC_PRE_COMP * ec;
  } pre_comp;
  OSSL_LIB_CTX * libctx;
  char * propq;
};

c_struct ec_key_st {
  const EC_KEY_METHOD * meth;
  int version;
  EC_GROUP * group;
  EC_POINT * pub_key;
  BIGNUM * priv_key;
  unsigned int enc_flag;
  CRYPTO_REF_COUNT references;
  int flags;
  CRYPTO_EX_DATA ex_data;
  OSSL_LIB_CTX * libctx;
  char * propq;
  size_t dirty_cnt;
};

c_struct ec_point_st {
  const EC_METHOD * meth;
  int curve_name;
  BIGNUM * X;
  BIGNUM * Y;
  BIGNUM * Z;
  int Z_is_one;
};

c_proto int ossl_ec_curve_nid_from_params(const EC_GROUP * group, BN_CTX * ctx);

c_struct ec_key_method_st {
  const char * name;
  int32_t flags;
  int (*init)(EC_KEY *);
  void (*finish)(EC_KEY *);
  int (*copy)(EC_KEY *, const EC_KEY *);
  int (*set_group)(EC_KEY *, const EC_GROUP *);
  int (*set_private)(EC_KEY *, const BIGNUM *);
  int (*set_public)(EC_KEY *, const EC_POINT *);
  int (*keygen)(EC_KEY *);
  int (*compute_key)(unsigned char * *, size_t *, const EC_POINT *, const EC_KEY *);
  int (*sign)(int, const unsigned char *, int, unsigned char *, unsigned int *, const BIGNUM *, const BIGNUM *, EC_KEY *);
  int (*sign_setup)(EC_KEY *, BN_CTX *, BIGNUM * *, BIGNUM * *);
  ECDSA_SIG * (*sign_sig)(const unsigned char *, int, const BIGNUM *, const BIGNUM *, EC_KEY *);
  int (*verify)(int, const unsigned char *, int, const unsigned char *, int, EC_KEY *);
  int (*verify_sig)(const unsigned char *, int, const ECDSA_SIG *, EC_KEY *);
};

c_struct ECDSA_SIG_st {
  BIGNUM * r;
  BIGNUM * s;
};

c_struct ASN1_TEMPLATE_st {
  unsigned long flags;
  long tag;
  unsigned long offset;
  const char * field_name;
  ASN1_ITEM_EXP * item;
};

c_fwd struct ASN1_ADB_TABLE_st;

c_typedef struct ASN1_ADB_TABLE_st ASN1_ADB_TABLE;

c_fwd struct ASN1_ADB_st;

c_typedef struct ASN1_ADB_st ASN1_ADB;

c_struct ASN1_ADB_st {
  unsigned long flags;
  unsigned long offset;
  int (*adb_cb)(long *);
  const ASN1_ADB_TABLE * tbl;
  long tblcount;
  const ASN1_TEMPLATE * default_tt;
  const ASN1_TEMPLATE * null_tt;
};

c_struct ASN1_ADB_TABLE_st {
  long value;
  const ASN1_TEMPLATE tt;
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

c_proto extern const ASN1_ITEM * INT32_it(void);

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

c_proto void ossl_asn1_bit_string_set_unused_bits(ASN1_STRING * str, unsigned int num);

c_struct buf_mem_st {
  size_t length;
  char * data;
  size_t max;
  unsigned long flags;
};

c_proto BUF_MEM * BUF_MEM_new(void);

c_proto void BUF_MEM_free(BUF_MEM * a);

c_proto size_t BUF_MEM_grow(BUF_MEM * str, size_t len);

c_pp "__attribute__((unused))"
c_fn static inline size_t ossl_quic_vlint_encode_len(uint64_t v) {
  if (v < 64)
    return 1;
  if (v < 16384)
    return 2;
  if (v < 1073741824)
    return 4;
  if (v <= (((uint64_t)1 << 62) - 1))
    return 8;
  return 0;
}

c_proto void ossl_quic_vlint_encode_n(unsigned char * buf, uint64_t v, int n);

c_fwd struct wpacket_sub;

c_typedef struct wpacket_sub WPACKET_SUB;

c_struct wpacket_sub {
  WPACKET_SUB * parent;
  size_t packet_len;
  size_t lenbytes;
  size_t pwritten;
  unsigned int flags;
};

c_fwd struct wpacket_st;

c_typedef struct wpacket_st WPACKET;

c_struct wpacket_st {
  BUF_MEM * buf;
  unsigned char * staticbuf;
  size_t curr;
  size_t written;
  size_t maxsize;
  WPACKET_SUB * subs;
  WPACKET_SUB inline_subs[6];
  unsigned int nsubs;
  unsigned int endfirst : 1;
};

c_pp "__attribute__((unused))"
c_fn static inline size_t maxmaxsize(size_t lenbytes) {
  if (lenbytes >= (sizeof(size_t)) || lenbytes == 0)
    return (18446744073709551615UL);
  return ((size_t)1 << (lenbytes * 8)) - 1 + lenbytes;
}

c_pp "__attribute__((unused))"
c_fn static inline WPACKET_SUB * wpacket_sub_new(WPACKET * pkt) {
  WPACKET_SUB * sub;
  uint32_t idx;
  if (pkt->nsubs != 0) {
    idx = __builtin_ffs(pkt->nsubs) - 1;
    pkt->nsubs &= (~(1 << idx));
    sub = &pkt->inline_subs[idx];
    memset(sub, 0, (sizeof((*sub))));
    sub->flags = 8;
  } else {
    sub = CRYPTO_zalloc((sizeof((*sub))), "include/internal/packet_inline.h", 143);
    if (sub == ((void *)0))
      return ((void *)0);
  }
  return sub;
}

c_pp "__attribute__((unused))"
c_fn static inline void wpacket_sub_free(WPACKET * pkt, WPACKET_SUB * sub) {
  if (sub == ((void *)0))
    return;
  if (sub->flags & 8) {
    uintptr_t idx = ((uintptr_t)sub - (uintptr_t)pkt->inline_subs) / (sizeof(WPACKET_SUB));
    pkt->nsubs |= (1 << idx);
    return;
  }
  CRYPTO_free(sub, "include/internal/packet_inline.h", 160);
}

c_pp "__attribute__((unused))"
c_fn static inline unsigned char * WPACKET_get_curr_int(WPACKET * pkt) {
  unsigned char * buf = (((pkt)->staticbuf != ((void *)0)) ? (pkt)->staticbuf : ((pkt)->buf != ((void *)0) ? (unsigned char *)(pkt)->buf->data : ((void *)0)));
  if (buf == ((void *)0))
    return ((void *)0);
  if (pkt->endfirst)
    return buf + pkt->maxsize - pkt->curr;
  return buf + pkt->curr;
}

c_pp "__attribute__((unused))"
c_fn static inline int WPACKET_reserve_bytes_int(WPACKET * pkt, size_t len, unsigned char * * allocbytes) {
  if (!__builtin_expect(!!((pkt->subs != ((void *)0) && len != 0) != 0), 1))
    return 0;
  if (pkt->maxsize - pkt->written < len)
    return 0;
  if (pkt->buf != ((void *)0) && (pkt->buf->length - pkt->written < len)) {
    size_t newlen;
    size_t reflen;
    reflen = (len > pkt->buf->length) ? len : pkt->buf->length;
    if (reflen > (18446744073709551615UL) / 2) {
      newlen = (18446744073709551615UL);
    } else {
      newlen = reflen * 2;
      if (newlen < 256)
        newlen = 256;
    }
    if (BUF_MEM_grow(pkt->buf, newlen) == 0)
      return 0;
  }
  if (allocbytes != ((void *)0)) {
    *allocbytes = WPACKET_get_curr_int(pkt);
    if (pkt->endfirst && *allocbytes != ((void *)0))
      *allocbytes -= len;
  }
  return 1;
}

c_pp "__attribute__((unused))"
c_fn static inline int WPACKET_allocate_bytes_int(WPACKET * pkt, size_t len, unsigned char * * allocbytes) {
  if (!WPACKET_reserve_bytes_int(pkt, len, allocbytes))
    return 0;
  pkt->written += len;
  pkt->curr += len;
  return 1;
}

c_pp "__attribute__((unused))"
c_fn static inline int wpacket_intern_init_len(WPACKET * pkt, size_t lenbytes) {
  unsigned char * lenchars;
  pkt->curr = 0;
  pkt->written = 0;
  pkt->nsubs = (1 << 6) - 1;
  if ((pkt->subs = wpacket_sub_new(pkt)) == ((void *)0))
    return 0;
  if (lenbytes == 0)
    return 1;
  pkt->subs->pwritten = lenbytes;
  pkt->subs->lenbytes = lenbytes;
  if (!WPACKET_allocate_bytes_int(pkt, lenbytes, &lenchars)) {
    wpacket_sub_free(pkt, pkt->subs);
    pkt->subs = ((void *)0);
    return 0;
  }
  pkt->subs->packet_len = 0;
  return 1;
}

c_pp "__attribute__((unused))"
c_fn static inline int WPACKET_init_len_int(WPACKET * pkt, BUF_MEM * buf, size_t lenbytes) {
  if (!__builtin_expect(!!((buf != ((void *)0)) != 0), 1))
    return 0;
  pkt->staticbuf = ((void *)0);
  pkt->buf = buf;
  pkt->maxsize = maxmaxsize(lenbytes);
  pkt->endfirst = 0;
  return wpacket_intern_init_len(pkt, lenbytes);
}

c_pp "__attribute__((unused))"
c_fn static inline int WPACKET_init_null_int(WPACKET * pkt, size_t lenbytes) {
  pkt->staticbuf = ((void *)0);
  pkt->buf = ((void *)0);
  pkt->maxsize = maxmaxsize(lenbytes);
  pkt->endfirst = 0;
  return wpacket_intern_init_len(pkt, 0);
}

c_pp "__attribute__((unused))"
c_fn static inline int WPACKET_init_static_len_int(WPACKET * pkt, unsigned char * buf, size_t len, size_t lenbytes) {
  size_t max = maxmaxsize(lenbytes);
  pkt->staticbuf = buf;
  pkt->buf = ((void *)0);
  pkt->maxsize = (max < len) ? max : len;
  pkt->endfirst = 0;
  pkt->subs = ((void *)0);
  if (!__builtin_expect(!!((buf != ((void *)0) && len > 0) != 0), 1))
    return 0;
  return wpacket_intern_init_len(pkt, lenbytes);
}

c_pp "__attribute__((unused))"
c_fn static inline int put_quic_value(unsigned char * data, size_t value, size_t len) {
  if (data == ((void *)0))
    return 1;
  if (ossl_quic_vlint_encode_len(value) > len)
    return 0;
  ossl_quic_vlint_encode_n(data, value, (int)len);
  return 1;
}

c_pp "__attribute__((unused))"
c_fn static inline int put_value(unsigned char * data, uint64_t value, size_t len) {
  if (data == ((void *)0))
    return 1;
  for (data += len - 1; len > 0; len.-) {
    *data = (unsigned char)(value & 255);
    data.-;
    value >>= 8;
  }
  if (value > 0)
    return 0;
  return 1;
}

c_pp "__attribute__((unused))"
c_fn static inline int WPACKET_put_bytes___int(WPACKET * pkt, uint64_t val, size_t size) {
  unsigned char * data;
  if (!__builtin_expect(!!((size <= (sizeof(uint64_t))) != 0), 1) || !WPACKET_allocate_bytes_int(pkt, size, &data) || !put_value(data, val, size))
    return 0;
  return 1;
}

c_pp "__attribute__((unused))"
c_fn static inline int wpacket_intern_close(WPACKET * pkt, WPACKET_SUB * sub, int doclose) {
  size_t packlen = pkt->written - sub->pwritten;
  if (packlen == 0 && (sub->flags & 1) != 0)
    return 0;
  if (packlen == 0 && sub->flags & 2) {
    if (!doclose)
      return 0;
    if ((pkt->curr - sub->lenbytes) == sub->packet_len) {
      pkt->written -= sub->lenbytes;
      pkt->curr -= sub->lenbytes;
    }
    sub->packet_len = 0;
    sub->lenbytes = 0;
  }
  if (sub->lenbytes > 0) {
    unsigned char * buf = (((pkt)->staticbuf != ((void *)0)) ? (pkt)->staticbuf : ((pkt)->buf != ((void *)0) ? (unsigned char *)(pkt)->buf->data : ((void *)0)));
    if (buf != ((void *)0)) {
      if ((sub->flags & 4) == 0) {
        if (!put_value(&buf[sub->packet_len], packlen, sub->lenbytes))
          return 0;
      } else {
        if (!put_quic_value(&buf[sub->packet_len], packlen, sub->lenbytes))
          return 0;
      }
    }
  } else
    if (pkt->endfirst && sub->parent != ((void *)0) && (packlen != 0 || (sub->flags & 2) == 0)) {
      size_t tmplen = packlen;
      size_t numlenbytes = 1;
      while ((tmplen = tmplen >> 8) > 0)
        numlenbytes++;
      if (!WPACKET_put_bytes___int(pkt, packlen, numlenbytes))
        return 0;
      if (packlen > 127) {
        numlenbytes |= 128;
        if (!WPACKET_put_bytes___int(pkt, numlenbytes, 1))
          return 0;
      }
    }
  if (doclose) {
    pkt->subs = sub->parent;
    wpacket_sub_free(pkt, sub);
  }
  return 1;
}

c_pp "__attribute__((unused))"
c_fn static inline int WPACKET_finish_int(WPACKET * pkt) {
  int ret;
  if (pkt->subs == ((void *)0) || pkt->subs->parent != ((void *)0))
    return 0;
  ret = wpacket_intern_close(pkt, pkt->subs, 1);
  if (ret) {
    wpacket_sub_free(pkt, pkt->subs);
    pkt->subs = ((void *)0);
  }
  return ret;
}

c_pp "__attribute__((unused))"
c_fn static inline int WPACKET_get_total_written_int(WPACKET * pkt, size_t * written) {
  if (!__builtin_expect(!!((written != ((void *)0)) != 0), 1))
    return 0;
  *written = pkt->written;
  return 1;
}

c_pp "__attribute__((unused))"
c_fn static inline void WPACKET_cleanup_int(WPACKET * pkt) {
  WPACKET_SUB * sub;
  WPACKET_SUB * parent;
  for (sub = pkt->subs; sub != ((void *)0); sub = parent) {
    parent = sub->parent;
    wpacket_sub_free(pkt, sub);
  }
  pkt->subs = ((void *)0);
}

c_fn static inline int WPACKET_init_len(WPACKET * pkt, BUF_MEM * buf, size_t lenbytes) {
  return WPACKET_init_len_int(pkt, buf, lenbytes);
}

c_fn static inline int WPACKET_init_null(WPACKET * pkt, size_t lenbytes) {
  return WPACKET_init_null_int(pkt, lenbytes);
}

c_fn static inline int WPACKET_init_static_len(WPACKET * pkt, unsigned char * buf, size_t len, size_t lenbytes) {
  return WPACKET_init_static_len_int(pkt, buf, len, lenbytes);
}

c_fn static inline int WPACKET_finish(WPACKET * pkt) {
  return WPACKET_finish_int(pkt);
}

c_fn static inline int WPACKET_get_total_written(WPACKET * pkt, size_t * written) {
  return WPACKET_get_total_written_int(pkt, written);
}

c_fn static inline void WPACKET_cleanup(WPACKET * pkt) {
  WPACKET_cleanup_int(pkt);
}

c_proto int ossl_encode_der_dsa_sig(WPACKET * pkt, const BIGNUM * r, const BIGNUM * s);

c_proto size_t ossl_decode_der_dsa_sig(BIGNUM * r, BIGNUM * s, const unsigned char * * ppin, size_t len);

c_struct x9_62_pentanomial_st {
  int32_t k1;
  int32_t k2;
  int32_t k3;
};

c_typedef struct x9_62_pentanomial_st X9_62_PENTANOMIAL;

c_struct x9_62_characteristic_two_st {
  int32_t m;
  ASN1_OBJECT * type;
  union {
    char * ptr;
    ASN1_NULL * onBasis;
    ASN1_INTEGER * tpBasis;
    X9_62_PENTANOMIAL * ppBasis;
    ASN1_TYPE * other;
  } p;
};

c_typedef struct x9_62_characteristic_two_st X9_62_CHARACTERISTIC_TWO;

c_struct x9_62_fieldid_st {
  ASN1_OBJECT * fieldType;
  union {
    char * ptr;
    ASN1_INTEGER * prime;
    X9_62_CHARACTERISTIC_TWO * char_two;
    ASN1_TYPE * other;
  } p;
};

c_typedef struct x9_62_fieldid_st X9_62_FIELDID;

c_struct x9_62_curve_st {
  ASN1_OCTET_STRING * a;
  ASN1_OCTET_STRING * b;
  ASN1_BIT_STRING * seed;
};

c_typedef struct x9_62_curve_st X9_62_CURVE;

c_struct ec_parameters_st {
  int32_t version;
  X9_62_FIELDID * fieldID;
  X9_62_CURVE * curve;
  ASN1_OCTET_STRING * base;
  ASN1_INTEGER * order;
  ASN1_INTEGER * cofactor;
};

c_typedef enum { ECPKPARAMETERS_TYPE_NAMED = 0, ECPKPARAMETERS_TYPE_EXPLICIT, ECPKPARAMETERS_TYPE_IMPLICIT } ecpk_parameters_type_t;

c_struct ecpk_parameters_st {
  int type;
  union {
    ASN1_OBJECT * named_curve;
    ECPARAMETERS * parameters;
    ASN1_NULL * implicitlyCA;
  } value;
};

c_struct ec_privatekey_st {
  int32_t version;
  ASN1_OCTET_STRING * privateKey;
  ECPKPARAMETERS * parameters;
  ASN1_BIT_STRING * publicKey;
};

c_typedef struct ec_privatekey_st EC_PRIVATEKEY;

c_global static const ASN1_TEMPLATE X9_62_PENTANOMIAL_seq_tt[3] = { { ((1 << 12)), (0), __builtin_offsetof(X9_62_PENTANOMIAL, k1), "k1", (INT32_it) }, { ((1 << 12)), (0), __builtin_offsetof(X9_62_PENTANOMIAL, k2), "k2", (INT32_it) }, { ((1 << 12)), (0), __builtin_offsetof(X9_62_PENTANOMIAL, k3), "k3", (INT32_it) } };

c_fn static const ASN1_ITEM * X9_62_PENTANOMIAL_it(void) {
  static const ASN1_ITEM local_it = { 1, 16, X9_62_PENTANOMIAL_seq_tt, (sizeof((X9_62_PENTANOMIAL_seq_tt))) / (sizeof(ASN1_TEMPLATE)), ((void *)0), (sizeof(X9_62_PENTANOMIAL)), "X9_62_PENTANOMIAL" };
  return &local_it;
}

c_proto extern X9_62_PENTANOMIAL * X9_62_PENTANOMIAL_new(void);

c_proto extern void X9_62_PENTANOMIAL_free(X9_62_PENTANOMIAL * a);

c_fn X9_62_PENTANOMIAL * X9_62_PENTANOMIAL_new(void) {
  return (X9_62_PENTANOMIAL *)ASN1_item_new((X9_62_PENTANOMIAL_it()));
}

c_fn void X9_62_PENTANOMIAL_free(X9_62_PENTANOMIAL * a) {
  ASN1_item_free((ASN1_VALUE *)a, (X9_62_PENTANOMIAL_it()));
}

c_global static const ASN1_TEMPLATE char_two_def_tt = { (0), (0), __builtin_offsetof(X9_62_CHARACTERISTIC_TWO, p.other), "p.other", (ASN1_ANY_it) };

c_global static const ASN1_ADB_TABLE X9_62_CHARACTERISTIC_TWO_adbtbl[3] = { { 681, { (0), (0), __builtin_offsetof(X9_62_CHARACTERISTIC_TWO, p.onBasis), "p.onBasis", (ASN1_NULL_it) } }, { 682, { (0), (0), __builtin_offsetof(X9_62_CHARACTERISTIC_TWO, p.tpBasis), "p.tpBasis", (ASN1_INTEGER_it) } }, { 683, { (0), (0), __builtin_offsetof(X9_62_CHARACTERISTIC_TWO, p.ppBasis), "p.ppBasis", (X9_62_PENTANOMIAL_it) } } };

c_fn static const ASN1_ITEM * X9_62_CHARACTERISTIC_TWO_adb(void) {
  static const ASN1_ADB internal_adb = { 0, __builtin_offsetof(X9_62_CHARACTERISTIC_TWO, type), 0, X9_62_CHARACTERISTIC_TWO_adbtbl, (sizeof((X9_62_CHARACTERISTIC_TWO_adbtbl))) / (sizeof(ASN1_ADB_TABLE)), &char_two_def_tt, ((void *)0) };
  return (const ASN1_ITEM *)&internal_adb;
}

c_proto void dummy_function(void);

c_global static const ASN1_TEMPLATE X9_62_CHARACTERISTIC_TWO_seq_tt[3] = { { ((1 << 12)), (0), __builtin_offsetof(X9_62_CHARACTERISTIC_TWO, m), "m", (INT32_it) }, { (0), (0), __builtin_offsetof(X9_62_CHARACTERISTIC_TWO, type), "type", (ASN1_OBJECT_it) }, { (1 << 8), -1, 0, "X9_62_CHARACTERISTIC_TWO", X9_62_CHARACTERISTIC_TWO_adb } };

c_fn static const ASN1_ITEM * X9_62_CHARACTERISTIC_TWO_it(void) {
  static const ASN1_ITEM local_it = { 1, 16, X9_62_CHARACTERISTIC_TWO_seq_tt, (sizeof((X9_62_CHARACTERISTIC_TWO_seq_tt))) / (sizeof(ASN1_TEMPLATE)), ((void *)0), (sizeof(X9_62_CHARACTERISTIC_TWO)), "X9_62_CHARACTERISTIC_TWO" };
  return &local_it;
}

c_proto extern X9_62_CHARACTERISTIC_TWO * X9_62_CHARACTERISTIC_TWO_new(void);

c_proto extern void X9_62_CHARACTERISTIC_TWO_free(X9_62_CHARACTERISTIC_TWO * a);

c_fn X9_62_CHARACTERISTIC_TWO * X9_62_CHARACTERISTIC_TWO_new(void) {
  return (X9_62_CHARACTERISTIC_TWO *)ASN1_item_new((X9_62_CHARACTERISTIC_TWO_it()));
}

c_fn void X9_62_CHARACTERISTIC_TWO_free(X9_62_CHARACTERISTIC_TWO * a) {
  ASN1_item_free((ASN1_VALUE *)a, (X9_62_CHARACTERISTIC_TWO_it()));
}

c_global static const ASN1_TEMPLATE fieldID_def_tt = { (0), (0), __builtin_offsetof(X9_62_FIELDID, p.other), "p.other", (ASN1_ANY_it) };

c_global static const ASN1_ADB_TABLE X9_62_FIELDID_adbtbl[2] = { { 406, { (0), (0), __builtin_offsetof(X9_62_FIELDID, p.prime), "p.prime", (ASN1_INTEGER_it) } }, { 407, { (0), (0), __builtin_offsetof(X9_62_FIELDID, p.char_two), "p.char_two", (X9_62_CHARACTERISTIC_TWO_it) } } };

c_fn static const ASN1_ITEM * X9_62_FIELDID_adb(void) {
  static const ASN1_ADB internal_adb = { 0, __builtin_offsetof(X9_62_FIELDID, fieldType), 0, X9_62_FIELDID_adbtbl, (sizeof((X9_62_FIELDID_adbtbl))) / (sizeof(ASN1_ADB_TABLE)), &fieldID_def_tt, ((void *)0) };
  return (const ASN1_ITEM *)&internal_adb;
}

c_global static const ASN1_TEMPLATE X9_62_FIELDID_seq_tt[2] = { { (0), (0), __builtin_offsetof(X9_62_FIELDID, fieldType), "fieldType", (ASN1_OBJECT_it) }, { (1 << 8), -1, 0, "X9_62_FIELDID", X9_62_FIELDID_adb } };

c_fn static const ASN1_ITEM * X9_62_FIELDID_it(void) {
  static const ASN1_ITEM local_it = { 1, 16, X9_62_FIELDID_seq_tt, (sizeof((X9_62_FIELDID_seq_tt))) / (sizeof(ASN1_TEMPLATE)), ((void *)0), (sizeof(X9_62_FIELDID)), "X9_62_FIELDID" };
  return &local_it;
}

c_global static const ASN1_TEMPLATE X9_62_CURVE_seq_tt[3] = { { (0), (0), __builtin_offsetof(X9_62_CURVE, a), "a", (ASN1_OCTET_STRING_it) }, { (0), (0), __builtin_offsetof(X9_62_CURVE, b), "b", (ASN1_OCTET_STRING_it) }, { ((1)), (0), __builtin_offsetof(X9_62_CURVE, seed), "seed", (ASN1_BIT_STRING_it) } };

c_fn static const ASN1_ITEM * X9_62_CURVE_it(void) {
  static const ASN1_ITEM local_it = { 1, 16, X9_62_CURVE_seq_tt, (sizeof((X9_62_CURVE_seq_tt))) / (sizeof(ASN1_TEMPLATE)), ((void *)0), (sizeof(X9_62_CURVE)), "X9_62_CURVE" };
  return &local_it;
}

c_global static const ASN1_TEMPLATE ECPARAMETERS_seq_tt[6] = { { ((1 << 12)), (0), __builtin_offsetof(ECPARAMETERS, version), "version", (INT32_it) }, { (0), (0), __builtin_offsetof(ECPARAMETERS, fieldID), "fieldID", (X9_62_FIELDID_it) }, { (0), (0), __builtin_offsetof(ECPARAMETERS, curve), "curve", (X9_62_CURVE_it) }, { (0), (0), __builtin_offsetof(ECPARAMETERS, base), "base", (ASN1_OCTET_STRING_it) }, { (0), (0), __builtin_offsetof(ECPARAMETERS, order), "order", (ASN1_INTEGER_it) }, { ((1)), (0), __builtin_offsetof(ECPARAMETERS, cofactor), "cofactor", (ASN1_INTEGER_it) } };

c_fn const ASN1_ITEM * ECPARAMETERS_it(void) {
  static const ASN1_ITEM local_it = { 1, 16, ECPARAMETERS_seq_tt, (sizeof((ECPARAMETERS_seq_tt))) / (sizeof(ASN1_TEMPLATE)), ((void *)0), (sizeof(ECPARAMETERS)), "ECPARAMETERS" };
  return &local_it;
}

c_fn ECPARAMETERS * ECPARAMETERS_new(void) {
  return (ECPARAMETERS *)ASN1_item_new((ECPARAMETERS_it()));
}

c_fn void ECPARAMETERS_free(ECPARAMETERS * a) {
  ASN1_item_free((ASN1_VALUE *)a, (ECPARAMETERS_it()));
}

c_global static const ASN1_TEMPLATE ECPKPARAMETERS_ch_tt[3] = { { (0), (0), __builtin_offsetof(ECPKPARAMETERS, value.named_curve), "value.named_curve", (ASN1_OBJECT_it) }, { (0), (0), __builtin_offsetof(ECPKPARAMETERS, value.parameters), "value.parameters", (ECPARAMETERS_it) }, { (0), (0), __builtin_offsetof(ECPKPARAMETERS, value.implicitlyCA), "value.implicitlyCA", (ASN1_NULL_it) } };

c_fn const ASN1_ITEM * ECPKPARAMETERS_it(void) {
  static const ASN1_ITEM local_it = { 2, __builtin_offsetof(ECPKPARAMETERS, type), ECPKPARAMETERS_ch_tt, (sizeof((ECPKPARAMETERS_ch_tt))) / (sizeof(ASN1_TEMPLATE)), ((void *)0), (sizeof(ECPKPARAMETERS)), "ECPKPARAMETERS" };
  return &local_it;
}

c_proto extern ECPKPARAMETERS * d2i_ECPKPARAMETERS(ECPKPARAMETERS * * a, const unsigned char * * in, long len);

c_proto extern int i2d_ECPKPARAMETERS(const ECPKPARAMETERS * a, unsigned char * * out);

c_fn ECPKPARAMETERS * d2i_ECPKPARAMETERS(ECPKPARAMETERS * * a, const unsigned char * * in, long len) {
  return (ECPKPARAMETERS *)ASN1_item_d2i((ASN1_VALUE * *)a, in, len, (ECPKPARAMETERS_it()));
}

c_fn int i2d_ECPKPARAMETERS(const ECPKPARAMETERS * a, unsigned char * * out) {
  return ASN1_item_i2d((const ASN1_VALUE *)a, out, (ECPKPARAMETERS_it()));
}

c_fn ECPKPARAMETERS * ECPKPARAMETERS_new(void) {
  return (ECPKPARAMETERS *)ASN1_item_new((ECPKPARAMETERS_it()));
}

c_fn void ECPKPARAMETERS_free(ECPKPARAMETERS * a) {
  ASN1_item_free((ASN1_VALUE *)a, (ECPKPARAMETERS_it()));
}

c_global static const ASN1_TEMPLATE EC_PRIVATEKEY_seq_tt[4] = { { ((1 << 12)), (0), __builtin_offsetof(EC_PRIVATEKEY, version), "version", (INT32_it) }, { (0), (0), __builtin_offsetof(EC_PRIVATEKEY, privateKey), "privateKey", (ASN1_OCTET_STRING_it) }, { (((2 << 3) | (2 << 6)) | ((1))), (0), __builtin_offsetof(EC_PRIVATEKEY, parameters), "parameters", (ECPKPARAMETERS_it) }, { (((2 << 3) | (2 << 6)) | ((1))), (1), __builtin_offsetof(EC_PRIVATEKEY, publicKey), "publicKey", (ASN1_BIT_STRING_it) } };

c_fn static const ASN1_ITEM * EC_PRIVATEKEY_it(void) {
  static const ASN1_ITEM local_it = { 1, 16, EC_PRIVATEKEY_seq_tt, (sizeof((EC_PRIVATEKEY_seq_tt))) / (sizeof(ASN1_TEMPLATE)), ((void *)0), (sizeof(EC_PRIVATEKEY)), "EC_PRIVATEKEY" };
  return &local_it;
}

c_proto extern EC_PRIVATEKEY * EC_PRIVATEKEY_new(void);

c_proto extern void EC_PRIVATEKEY_free(EC_PRIVATEKEY * a);

c_proto extern EC_PRIVATEKEY * d2i_EC_PRIVATEKEY(EC_PRIVATEKEY * * a, const unsigned char * * in, long len);

c_proto extern int i2d_EC_PRIVATEKEY(const EC_PRIVATEKEY * a, unsigned char * * out);

c_fn EC_PRIVATEKEY * d2i_EC_PRIVATEKEY(EC_PRIVATEKEY * * a, const unsigned char * * in, long len) {
  return (EC_PRIVATEKEY *)ASN1_item_d2i((ASN1_VALUE * *)a, in, len, (EC_PRIVATEKEY_it()));
}

c_fn int i2d_EC_PRIVATEKEY(const EC_PRIVATEKEY * a, unsigned char * * out) {
  return ASN1_item_i2d((const ASN1_VALUE *)a, out, (EC_PRIVATEKEY_it()));
}

c_fn EC_PRIVATEKEY * EC_PRIVATEKEY_new(void) {
  return (EC_PRIVATEKEY *)ASN1_item_new((EC_PRIVATEKEY_it()));
}

c_fn void EC_PRIVATEKEY_free(EC_PRIVATEKEY * a) {
  ASN1_item_free((ASN1_VALUE *)a, (EC_PRIVATEKEY_it()));
}

c_proto static int ec_asn1_group2fieldid(const EC_GROUP * arg0, X9_62_FIELDID * arg1);

c_proto static int ec_asn1_group2curve(const EC_GROUP * arg0, X9_62_CURVE * arg1);

c_fn static int ec_asn1_group2fieldid(const EC_GROUP * group, X9_62_FIELDID * field) {
  int ok = 0;
  int nid;
  BIGNUM * tmp = ((void *)0);
  if (group == ((void *)0) || field == ((void *)0))
    return 0;
  ASN1_OBJECT_free(field->fieldType);
  ASN1_TYPE_free(field->p.other);
  nid = EC_GROUP_get_field_type(group);
  if ((field->fieldType = OBJ_nid2obj(nid)) == ((void *)0)) {
    (ERR_new(), ERR_set_debug("crypto/ec/ec_asn1.c", 194, __func__), ERR_set_error)((16), ((8 | (2 << 18L))), ((void *)0));
    goto err;
  }
  if (nid == 406) {
    if ((tmp = BN_new()) == ((void *)0)) {
      (ERR_new(), ERR_set_debug("crypto/ec/ec_asn1.c", 200, __func__), ERR_set_error)((16), ((3 | (2 << 18L))), ((void *)0));
      goto err;
    }
    if (!EC_GROUP_get_curve(group, tmp, ((void *)0), ((void *)0), ((void *)0))) {
      (ERR_new(), ERR_set_debug("crypto/ec/ec_asn1.c", 205, __func__), ERR_set_error)((16), ((16 | (2 << 18L))), ((void *)0));
      goto err;
    }
    field->p.prime = BN_to_ASN1_INTEGER(tmp, ((void *)0));
    if (field->p.prime == ((void *)0)) {
      (ERR_new(), ERR_set_debug("crypto/ec/ec_asn1.c", 211, __func__), ERR_set_error)((16), ((13 | (2 << 18L))), ((void *)0));
      goto err;
    }
  } else
    if (nid == 407) {
      int field_type;
      X9_62_CHARACTERISTIC_TWO * char_two;
      field->p.char_two = X9_62_CHARACTERISTIC_TWO_new();
      char_two = field->p.char_two;
      if (char_two == ((void *)0)) {
        (ERR_new(), ERR_set_debug("crypto/ec/ec_asn1.c", 229, __func__), ERR_set_error)((16), ((13 | (2 << 18L))), ((void *)0));
        goto err;
      }
      char_two->m = (long)EC_GROUP_get_degree(group);
      field_type = EC_GROUP_get_basis_type(group);
      if (field_type == 0) {
        (ERR_new(), ERR_set_debug("crypto/ec/ec_asn1.c", 238, __func__), ERR_set_error)((16), ((16 | (2 << 18L))), ((void *)0));
        goto err;
      }
      if ((char_two->type = OBJ_nid2obj(field_type)) == ((void *)0)) {
        (ERR_new(), ERR_set_debug("crypto/ec/ec_asn1.c", 243, __func__), ERR_set_error)((16), ((8 | (2 << 18L))), ((void *)0));
        goto err;
      }
      if (field_type == 682) {
        unsigned int k;
        if (!EC_GROUP_get_trinomial_basis(group, &k))
          goto err;
        char_two->p.tpBasis = ASN1_INTEGER_new();
        if (char_two->p.tpBasis == ((void *)0)) {
          (ERR_new(), ERR_set_debug("crypto/ec/ec_asn1.c", 255, __func__), ERR_set_error)((16), ((13 | (2 << 18L))), ((void *)0));
          goto err;
        }
        if (!ASN1_INTEGER_set(char_two->p.tpBasis, (long)k)) {
          (ERR_new(), ERR_set_debug("crypto/ec/ec_asn1.c", 259, __func__), ERR_set_error)((16), ((13 | (2 << 18L))), ((void *)0));
          goto err;
        }
      } else
        if (field_type == 683) {
          unsigned int k1;
          unsigned int k2;
          unsigned int k3;
          if (!EC_GROUP_get_pentanomial_basis(group, &k1, &k2, &k3))
            goto err;
          char_two->p.ppBasis = X9_62_PENTANOMIAL_new();
          if (char_two->p.ppBasis == ((void *)0)) {
            (ERR_new(), ERR_set_debug("crypto/ec/ec_asn1.c", 270, __func__), ERR_set_error)((16), ((13 | (2 << 18L))), ((void *)0));
            goto err;
          }
          char_two->p.ppBasis->k1 = (long)k1;
          char_two->p.ppBasis->k2 = (long)k2;
          char_two->p.ppBasis->k3 = (long)k3;
        } else {
          char_two->p.onBasis = ASN1_NULL_new();
          if (char_two->p.onBasis == ((void *)0)) {
            (ERR_new(), ERR_set_debug("crypto/ec/ec_asn1.c", 283, __func__), ERR_set_error)((16), ((13 | (2 << 18L))), ((void *)0));
            goto err;
          }
        }
    } else {
      (ERR_new(), ERR_set_debug("crypto/ec/ec_asn1.c", 290, __func__), ERR_set_error)((16), (131), ((void *)0));
      goto err;
    }
  ok = 1;
  err:
  BN_free(tmp);
  return ok;
}

c_fn static int ec_asn1_group2curve(const EC_GROUP * group, X9_62_CURVE * curve) {
  int ok = 0;
  BIGNUM * tmp_1 = ((void *)0);
  BIGNUM * tmp_2 = ((void *)0);
  unsigned char * a_buf = ((void *)0);
  unsigned char * b_buf = ((void *)0);
  int len;
  if (!group || !curve || !curve->a || !curve->b)
    return 0;
  if ((tmp_1 = BN_new()) == ((void *)0) || (tmp_2 = BN_new()) == ((void *)0)) {
    (ERR_new(), ERR_set_debug("crypto/ec/ec_asn1.c", 312, __func__), ERR_set_error)((16), ((3 | (2 << 18L))), ((void *)0));
    goto err;
  }
  if (!EC_GROUP_get_curve(group, ((void *)0), tmp_1, tmp_2, ((void *)0))) {
    (ERR_new(), ERR_set_debug("crypto/ec/ec_asn1.c", 318, __func__), ERR_set_error)((16), ((16 | (2 << 18L))), ((void *)0));
    goto err;
  }
  len = (EC_GROUP_get_degree(group) + 7) / 8;
  if ((a_buf = CRYPTO_malloc(len, "crypto/ec/ec_asn1.c", 328)) == ((void *)0) || (b_buf = CRYPTO_malloc(len, "crypto/ec/ec_asn1.c", 329)) == ((void *)0))
    goto err;
  if (BN_bn2binpad(tmp_1, a_buf, len) < 0 || BN_bn2binpad(tmp_2, b_buf, len) < 0) {
    (ERR_new(), ERR_set_debug("crypto/ec/ec_asn1.c", 333, __func__), ERR_set_error)((16), ((3 | (2 << 18L))), ((void *)0));
    goto err;
  }
  if (!ASN1_OCTET_STRING_set(curve->a, a_buf, len) || !ASN1_OCTET_STRING_set(curve->b, b_buf, len)) {
    (ERR_new(), ERR_set_debug("crypto/ec/ec_asn1.c", 340, __func__), ERR_set_error)((16), ((13 | (2 << 18L))), ((void *)0));
    goto err;
  }
  if (group->seed) {
    if (!curve->seed)
      if ((curve->seed = ASN1_BIT_STRING_new()) == ((void *)0)) {
        (ERR_new(), ERR_set_debug("crypto/ec/ec_asn1.c", 348, __func__), ERR_set_error)((16), ((13 | (2 << 18L))), ((void *)0));
        goto err;
      }
    if (!ASN1_BIT_STRING_set1(curve->seed, group->seed, (int)group->seed_len, 0)) {
      (ERR_new(), ERR_set_debug("crypto/ec/ec_asn1.c", 353, __func__), ERR_set_error)((16), ((13 | (2 << 18L))), ((void *)0));
      goto err;
    }
  } else {
    ASN1_BIT_STRING_free(curve->seed);
    curve->seed = ((void *)0);
  }
  ok = 1;
  err:
  CRYPTO_free(a_buf, "crypto/ec/ec_asn1.c", 364);
  CRYPTO_free(b_buf, "crypto/ec/ec_asn1.c", 365);
  BN_free(tmp_1);
  BN_free(tmp_2);
  return ok;
}

c_fn ECPARAMETERS * EC_GROUP_get_ecparameters(const EC_GROUP * group, ECPARAMETERS * params) {
  size_t len = 0;
  ECPARAMETERS * ret = ((void *)0);
  const BIGNUM * tmp;
  unsigned char * buffer = ((void *)0);
  const EC_POINT * point = ((void *)0);
  point_conversion_form_t form;
  ASN1_INTEGER * orig;
  if (params == ((void *)0)) {
    if ((ret = ECPARAMETERS_new()) == ((void *)0)) {
      (ERR_new(), ERR_set_debug("crypto/ec/ec_asn1.c", 384, __func__), ERR_set_error)((16), ((13 | (2 << 18L))), ((void *)0));
      goto err;
    }
  } else
    ret = params;
  ret->version = (long)1;
  if (!ec_asn1_group2fieldid(group, ret->fieldID)) {
    (ERR_new(), ERR_set_debug("crypto/ec/ec_asn1.c", 395, __func__), ERR_set_error)((16), ((16 | (2 << 18L))), ((void *)0));
    goto err;
  }
  if (!ec_asn1_group2curve(group, ret->curve)) {
    (ERR_new(), ERR_set_debug("crypto/ec/ec_asn1.c", 401, __func__), ERR_set_error)((16), ((16 | (2 << 18L))), ((void *)0));
    goto err;
  }
  if ((point = EC_GROUP_get0_generator(group)) == ((void *)0)) {
    (ERR_new(), ERR_set_debug("crypto/ec/ec_asn1.c", 407, __func__), ERR_set_error)((16), (113), ((void *)0));
    goto err;
  }
  form = EC_GROUP_get_point_conversion_form(group);
  len = EC_POINT_point2buf(group, point, form, &buffer, ((void *)0));
  if (len == 0 || len > 2147483647) {
    (ERR_new(), ERR_set_debug("crypto/ec/ec_asn1.c", 415, __func__), ERR_set_error)((16), ((16 | (2 << 18L))), ((void *)0));
    goto err;
  }
  if (ret->base == ((void *)0) && (ret->base = ASN1_OCTET_STRING_new()) == ((void *)0)) {
    CRYPTO_free(buffer, "crypto/ec/ec_asn1.c", 419);
    (ERR_new(), ERR_set_debug("crypto/ec/ec_asn1.c", 420, __func__), ERR_set_error)((16), ((13 | (2 << 18L))), ((void *)0));
    goto err;
  }
  ASN1_STRING_set0(ret->base, buffer, (int)len);
  tmp = EC_GROUP_get0_order(group);
  if (tmp == ((void *)0)) {
    (ERR_new(), ERR_set_debug("crypto/ec/ec_asn1.c", 428, __func__), ERR_set_error)((16), ((16 | (2 << 18L))), ((void *)0));
    goto err;
  }
  ret->order = BN_to_ASN1_INTEGER(tmp, orig = ret->order);
  if (ret->order == ((void *)0)) {
    ret->order = orig;
    (ERR_new(), ERR_set_debug("crypto/ec/ec_asn1.c", 434, __func__), ERR_set_error)((16), ((13 | (2 << 18L))), ((void *)0));
    goto err;
  }
  tmp = EC_GROUP_get0_cofactor(group);
  if (tmp != ((void *)0)) {
    ret->cofactor = BN_to_ASN1_INTEGER(tmp, orig = ret->cofactor);
    if (ret->cofactor == ((void *)0)) {
      ret->cofactor = orig;
      (ERR_new(), ERR_set_debug("crypto/ec/ec_asn1.c", 444, __func__), ERR_set_error)((16), ((13 | (2 << 18L))), ((void *)0));
      goto err;
    }
  }
  return ret;
  err:
  if (params == ((void *)0))
    ECPARAMETERS_free(ret);
  return ((void *)0);
}

c_fn ECPKPARAMETERS * EC_GROUP_get_ecpkparameters(const EC_GROUP * group, ECPKPARAMETERS * params) {
  int ok = 1;
  int tmp;
  ECPKPARAMETERS * ret = params;
  if (ret == ((void *)0)) {
    if ((ret = ECPKPARAMETERS_new()) == ((void *)0)) {
      (ERR_new(), ERR_set_debug("crypto/ec/ec_asn1.c", 465, __func__), ERR_set_error)((16), ((13 | (2 << 18L))), ((void *)0));
      return ((void *)0);
    }
  } else {
    if (ret->type == ECPKPARAMETERS_TYPE_NAMED) {
      ASN1_OBJECT_free(ret->value.named_curve);
      ret->value.named_curve = ((void *)0);
    } else
      if (ret->type == ECPKPARAMETERS_TYPE_EXPLICIT && ret->value.parameters != ((void *)0)) {
        ECPARAMETERS_free(ret->value.parameters);
        ret->value.parameters = ((void *)0);
      }
  }
  if (EC_GROUP_get_asn1_flag(group) == 1) {
    tmp = EC_GROUP_get_curve_name(group);
    if (tmp) {
      ASN1_OBJECT * asn1obj = OBJ_nid2obj(tmp);
      if (asn1obj == ((void *)0) || OBJ_length(asn1obj) == 0) {
        ASN1_OBJECT_free(asn1obj);
        (ERR_new(), ERR_set_debug("crypto/ec/ec_asn1.c", 489, __func__), ERR_set_error)((16), (167), ((void *)0));
        ok = 0;
      } else {
        ret->type = ECPKPARAMETERS_TYPE_NAMED;
        ret->value.named_curve = asn1obj;
      }
    } else
      ok = 0;
  } else {
    ret->type = ECPKPARAMETERS_TYPE_EXPLICIT;
    if ((ret->value.parameters = EC_GROUP_get_ecparameters(group, ((void *)0))) == ((void *)0))
      ok = 0;
  }
  if (!ok) {
    ECPKPARAMETERS_free(ret);
    return ((void *)0);
  }
  return ret;
}

c_fn EC_GROUP * EC_GROUP_new_from_ecparameters(const ECPARAMETERS * params) {
  int ok = 0;
  int tmp;
  EC_GROUP * ret = ((void *)0);
  EC_GROUP * dup = ((void *)0);
  BIGNUM * p = ((void *)0);
  BIGNUM * a = ((void *)0);
  BIGNUM * b = ((void *)0);
  EC_POINT * point = ((void *)0);
  long field_bits;
  int curve_name = 0;
  BN_CTX * ctx = ((void *)0);
  if (params->fieldID == ((void *)0) || params->fieldID->fieldType == ((void *)0) || params->fieldID->p.ptr == ((void *)0)) {
    (ERR_new(), ERR_set_debug("crypto/ec/ec_asn1.c", 525, __func__), ERR_set_error)((16), (115), ((void *)0));
    goto err;
  }
  if (params->curve == ((void *)0) || params->curve->a == ((void *)0) || params->curve->a->data == ((void *)0) || params->curve->b == ((void *)0) || params->curve->b->data == ((void *)0)) {
    (ERR_new(), ERR_set_debug("crypto/ec/ec_asn1.c", 538, __func__), ERR_set_error)((16), (115), ((void *)0));
    goto err;
  }
  a = BN_bin2bn(params->curve->a->data, params->curve->a->length, ((void *)0));
  if (a == ((void *)0)) {
    (ERR_new(), ERR_set_debug("crypto/ec/ec_asn1.c", 543, __func__), ERR_set_error)((16), ((3 | (2 << 18L))), ((void *)0));
    goto err;
  }
  b = BN_bin2bn(params->curve->b->data, params->curve->b->length, ((void *)0));
  if (b == ((void *)0)) {
    (ERR_new(), ERR_set_debug("crypto/ec/ec_asn1.c", 548, __func__), ERR_set_error)((16), ((3 | (2 << 18L))), ((void *)0));
    goto err;
  }
  tmp = OBJ_obj2nid(params->fieldID->fieldType);
  if (tmp == 407) {
    X9_62_CHARACTERISTIC_TWO * char_two;
    char_two = params->fieldID->p.char_two;
    field_bits = char_two->m;
    if (field_bits > 661) {
      (ERR_new(), ERR_set_debug("crypto/ec/ec_asn1.c", 568, __func__), ERR_set_error)((16), (143), ((void *)0));
      goto err;
    }
    if ((p = BN_new()) == ((void *)0)) {
      (ERR_new(), ERR_set_debug("crypto/ec/ec_asn1.c", 573, __func__), ERR_set_error)((16), ((3 | (2 << 18L))), ((void *)0));
      goto err;
    }
    tmp = OBJ_obj2nid(char_two->type);
    if (tmp == 682) {
      long tmp_long;
      if (!char_two->p.tpBasis) {
        (ERR_new(), ERR_set_debug("crypto/ec/ec_asn1.c", 584, __func__), ERR_set_error)((16), (115), ((void *)0));
        goto err;
      }
      tmp_long = ASN1_INTEGER_get(char_two->p.tpBasis);
      if (!(char_two->m > tmp_long && tmp_long > 0)) {
        (ERR_new(), ERR_set_debug("crypto/ec/ec_asn1.c", 591, __func__), ERR_set_error)((16), (137), ((void *)0));
        goto err;
      }
      if (!BN_set_bit(p, (int)char_two->m))
        goto err;
      if (!BN_set_bit(p, (int)tmp_long))
        goto err;
      if (!BN_set_bit(p, 0))
        goto err;
    } else
      if (tmp == 683) {
        X9_62_PENTANOMIAL * penta;
        penta = char_two->p.ppBasis;
        if (penta == ((void *)0)) {
          (ERR_new(), ERR_set_debug("crypto/ec/ec_asn1.c", 607, __func__), ERR_set_error)((16), (115), ((void *)0));
          goto err;
        }
        if (!(char_two->m > penta->k3 && penta->k3 > penta->k2 && penta->k2 > penta->k1 && penta->k1 > 0)) {
          (ERR_new(), ERR_set_debug("crypto/ec/ec_asn1.c", 613, __func__), ERR_set_error)((16), (132), ((void *)0));
          goto err;
        }
        if (!BN_set_bit(p, (int)char_two->m))
          goto err;
        if (!BN_set_bit(p, (int)penta->k1))
          goto err;
        if (!BN_set_bit(p, (int)penta->k2))
          goto err;
        if (!BN_set_bit(p, (int)penta->k3))
          goto err;
        if (!BN_set_bit(p, 0))
          goto err;
      } else
        if (tmp == 681) {
          (ERR_new(), ERR_set_debug("crypto/ec/ec_asn1.c", 629, __func__), ERR_set_error)((16), (126), ((void *)0));
          goto err;
        } else {
          (ERR_new(), ERR_set_debug("crypto/ec/ec_asn1.c", 633, __func__), ERR_set_error)((16), (115), ((void *)0));
          goto err;
        }
    ret = EC_GROUP_new_curve_GF2m(p, a, b, ((void *)0));
  } else
    if (tmp == 406) {
      if (params->fieldID->p.prime == ((void *)0)) {
        (ERR_new(), ERR_set_debug("crypto/ec/ec_asn1.c", 645, __func__), ERR_set_error)((16), (115), ((void *)0));
        goto err;
      }
      p = ASN1_INTEGER_to_BN(params->fieldID->p.prime, ((void *)0));
      if (p == ((void *)0)) {
        (ERR_new(), ERR_set_debug("crypto/ec/ec_asn1.c", 650, __func__), ERR_set_error)((16), ((13 | (2 << 18L))), ((void *)0));
        goto err;
      }
      if (BN_is_negative(p) || BN_is_zero(p)) {
        (ERR_new(), ERR_set_debug("crypto/ec/ec_asn1.c", 655, __func__), ERR_set_error)((16), (103), ((void *)0));
        goto err;
      }
      field_bits = BN_num_bits(p);
      if (field_bits > 661) {
        (ERR_new(), ERR_set_debug("crypto/ec/ec_asn1.c", 661, __func__), ERR_set_error)((16), (143), ((void *)0));
        goto err;
      }
      ret = EC_GROUP_new_curve_GFp(p, a, b, ((void *)0));
    } else {
      (ERR_new(), ERR_set_debug("crypto/ec/ec_asn1.c", 668, __func__), ERR_set_error)((16), (103), ((void *)0));
      goto err;
    }
  if (ret == ((void *)0)) {
    (ERR_new(), ERR_set_debug("crypto/ec/ec_asn1.c", 673, __func__), ERR_set_error)((16), ((16 | (2 << 18L))), ((void *)0));
    goto err;
  }
  if (params->curve->seed != ((void *)0)) {
    if (params->curve->seed->length == 0) {
      (ERR_new(), ERR_set_debug("crypto/ec/ec_asn1.c", 686, __func__), ERR_set_error)((16), (115), ((void *)0));
      goto err;
    }
    CRYPTO_free(ret->seed, "crypto/ec/ec_asn1.c", 689);
    if ((ret->seed = CRYPTO_malloc(params->curve->seed->length, "crypto/ec/ec_asn1.c", 690)) == ((void *)0))
      goto err;
    memcpy(ret->seed, params->curve->seed->data, params->curve->seed->length);
    ret->seed_len = params->curve->seed->length;
  }
  if (params->order == ((void *)0) || params->base == ((void *)0) || params->base->data == ((void *)0) || params->base->length == 0) {
    (ERR_new(), ERR_set_debug("crypto/ec/ec_asn1.c", 701, __func__), ERR_set_error)((16), (115), ((void *)0));
    goto err;
  }
  if ((point = EC_POINT_new(ret)) == ((void *)0))
    goto err;
  EC_GROUP_set_point_conversion_form(ret, (point_conversion_form_t)(params->base->data[0] & ~1));
  if (!EC_POINT_oct2point(ret, point, params->base->data, params->base->length, ((void *)0))) {
    (ERR_new(), ERR_set_debug("crypto/ec/ec_asn1.c", 714, __func__), ERR_set_error)((16), ((16 | (2 << 18L))), ((void *)0));
    goto err;
  }
  if (ASN1_INTEGER_to_BN(params->order, a) == ((void *)0)) {
    (ERR_new(), ERR_set_debug("crypto/ec/ec_asn1.c", 720, __func__), ERR_set_error)((16), ((13 | (2 << 18L))), ((void *)0));
    goto err;
  }
  if (BN_is_negative(a) || BN_is_zero(a)) {
    (ERR_new(), ERR_set_debug("crypto/ec/ec_asn1.c", 724, __func__), ERR_set_error)((16), (122), ((void *)0));
    goto err;
  }
  if (BN_num_bits(a) > (int)field_bits + 1) {
    (ERR_new(), ERR_set_debug("crypto/ec/ec_asn1.c", 728, __func__), ERR_set_error)((16), (122), ((void *)0));
    goto err;
  }
  if (params->cofactor == ((void *)0)) {
    BN_free(b);
    b = ((void *)0);
  } else
    if (ASN1_INTEGER_to_BN(params->cofactor, b) == ((void *)0)) {
      (ERR_new(), ERR_set_debug("crypto/ec/ec_asn1.c", 737, __func__), ERR_set_error)((16), ((13 | (2 << 18L))), ((void *)0));
      goto err;
    }
  if (!EC_GROUP_set_generator(ret, point, a, b)) {
    (ERR_new(), ERR_set_debug("crypto/ec/ec_asn1.c", 742, __func__), ERR_set_error)((16), ((16 | (2 << 18L))), ((void *)0));
    goto err;
  }
  if ((ctx = BN_CTX_new()) == ((void *)0)) {
    (ERR_new(), ERR_set_debug("crypto/ec/ec_asn1.c", 759, __func__), ERR_set_error)((16), ((3 | (2 << 18L))), ((void *)0));
    goto err;
  }
  if ((dup = EC_GROUP_dup(ret)) == ((void *)0) || EC_GROUP_set_seed(dup, ((void *)0), 0) != 1 || !EC_GROUP_set_generator(dup, point, a, ((void *)0))) {
    (ERR_new(), ERR_set_debug("crypto/ec/ec_asn1.c", 765, __func__), ERR_set_error)((16), ((16 | (2 << 18L))), ((void *)0));
    goto err;
  }
  if ((curve_name = ossl_ec_curve_nid_from_params(dup, ctx)) != 0) {
    EC_GROUP * named_group = ((void *)0);
    if ((named_group = EC_GROUP_new_by_curve_name(curve_name)) == ((void *)0)) {
      (ERR_new(), ERR_set_debug("crypto/ec/ec_asn1.c", 790, __func__), ERR_set_error)((16), ((16 | (2 << 18L))), ((void *)0));
      goto err;
    }
    EC_GROUP_free(ret);
    ret = named_group;
    EC_GROUP_set_asn1_flag(ret, 0);
    if (params->curve->seed == ((void *)0)) {
      if (EC_GROUP_set_seed(ret, ((void *)0), 0) != 1)
        goto err;
    }
  }
  ok = 1;
  err:
  if (!ok) {
    EC_GROUP_free(ret);
    ret = ((void *)0);
  }
  EC_GROUP_free(dup);
  BN_free(p);
  BN_free(a);
  BN_free(b);
  EC_POINT_free(point);
  BN_CTX_free(ctx);
  return ret;
}

c_fn EC_GROUP * EC_GROUP_new_from_ecpkparameters(const ECPKPARAMETERS * params) {
  EC_GROUP * ret = ((void *)0);
  int tmp = 0;
  if (params == ((void *)0)) {
    (ERR_new(), ERR_set_debug("crypto/ec/ec_asn1.c", 842, __func__), ERR_set_error)((16), (124), ((void *)0));
    return ((void *)0);
  }
  if (params->type == ECPKPARAMETERS_TYPE_NAMED) {
    tmp = OBJ_obj2nid(params->value.named_curve);
    if ((ret = EC_GROUP_new_by_curve_name(tmp)) == ((void *)0)) {
      (ERR_new(), ERR_set_debug("crypto/ec/ec_asn1.c", 850, __func__), ERR_set_error)((16), (119), ((void *)0));
      return ((void *)0);
    }
    EC_GROUP_set_asn1_flag(ret, 1);
  } else
    if (params->type == ECPKPARAMETERS_TYPE_EXPLICIT) {
      ret = EC_GROUP_new_from_ecparameters(params->value.parameters);
      if (!ret) {
        (ERR_new(), ERR_set_debug("crypto/ec/ec_asn1.c", 858, __func__), ERR_set_error)((16), ((16 | (2 << 18L))), ((void *)0));
        return ((void *)0);
      }
      EC_GROUP_set_asn1_flag(ret, 0);
    } else
      if (params->type == ECPKPARAMETERS_TYPE_IMPLICIT) {
        return ((void *)0);
      } else {
        (ERR_new(), ERR_set_debug("crypto/ec/ec_asn1.c", 866, __func__), ERR_set_error)((16), (115), ((void *)0));
        return ((void *)0);
      }
  return ret;
}

c_fn EC_GROUP * d2i_ECPKParameters(EC_GROUP * * a, const unsigned char * * in, long len) {
  EC_GROUP * group = ((void *)0);
  ECPKPARAMETERS * params = ((void *)0);
  const unsigned char * p = *in;
  if ((params = d2i_ECPKPARAMETERS(((void *)0), &p, len)) == ((void *)0)) {
    ECPKPARAMETERS_free(params);
    return ((void *)0);
  }
  if ((group = EC_GROUP_new_from_ecpkparameters(params)) == ((void *)0)) {
    ECPKPARAMETERS_free(params);
    return ((void *)0);
  }
  if (params->type == ECPKPARAMETERS_TYPE_EXPLICIT)
    group->decoded_from_explicit_params = 1;
  if (EC_GROUP_check_named_curve(group, 0, ((void *)0)) == 0) {
    EC_GROUP_free(group);
    ECPKPARAMETERS_free(params);
    (ERR_new(), ERR_set_debug("crypto/ec/ec_asn1.c", 897, __func__), ERR_set_error)((16), (129), ((void *)0));
    return ((void *)0);
  }
  if (a) {
    EC_GROUP_free(*a);
    *a = group;
  }
  ECPKPARAMETERS_free(params);
  *in = p;
  return group;
}

c_fn int i2d_ECPKParameters(const EC_GROUP * a, unsigned char * * out) {
  int ret = 0;
  ECPKPARAMETERS * tmp = EC_GROUP_get_ecpkparameters(a, ((void *)0));
  if (tmp == ((void *)0)) {
    (ERR_new(), ERR_set_debug("crypto/ec/ec_asn1.c", 917, __func__), ERR_set_error)((16), (120), ((void *)0));
    return 0;
  }
  if ((ret = i2d_ECPKPARAMETERS(tmp, out)) == 0) {
    (ERR_new(), ERR_set_debug("crypto/ec/ec_asn1.c", 921, __func__), ERR_set_error)((16), (121), ((void *)0));
    ECPKPARAMETERS_free(tmp);
    return 0;
  }
  ECPKPARAMETERS_free(tmp);
  return ret;
}

c_fn EC_KEY * d2i_ECPrivateKey(EC_KEY * * a, const unsigned char * * in, long len) {
  EC_KEY * ret = ((void *)0);
  EC_PRIVATEKEY * priv_key = ((void *)0);
  const unsigned char * p = *in;
  if ((priv_key = d2i_EC_PRIVATEKEY(((void *)0), &p, len)) == ((void *)0))
    return ((void *)0);
  if (a == ((void *)0) || *a == ((void *)0)) {
    if ((ret = EC_KEY_new()) == ((void *)0)) {
      (ERR_new(), ERR_set_debug("crypto/ec/ec_asn1.c", 942, __func__), ERR_set_error)((16), ((16 | (2 << 18L))), ((void *)0));
      goto err;
    }
  } else
    ret = *a;
  if (priv_key->parameters) {
    EC_GROUP_free(ret->group);
    ret->group = EC_GROUP_new_from_ecpkparameters(priv_key->parameters);
    if (ret->group != ((void *)0) && priv_key->parameters->type == ECPKPARAMETERS_TYPE_EXPLICIT)
      ret->group->decoded_from_explicit_params = 1;
  }
  if (ret->group == ((void *)0)) {
    (ERR_new(), ERR_set_debug("crypto/ec/ec_asn1.c", 957, __func__), ERR_set_error)((16), ((16 | (2 << 18L))), ((void *)0));
    goto err;
  }
  if (EC_GROUP_check_named_curve(ret->group, 0, ((void *)0)) == 0) {
    (ERR_new(), ERR_set_debug("crypto/ec/ec_asn1.c", 963, __func__), ERR_set_error)((16), (129), ((void *)0));
    goto err;
  }
  ret->version = priv_key->version;
  if (priv_key->privateKey) {
    ASN1_OCTET_STRING * pkey = priv_key->privateKey;
    size_t pkey_len = ASN1_STRING_get_length(pkey);
    if (pkey_len > 2147483647)
      goto err;
    if (EC_KEY_oct2priv(ret, ASN1_STRING_get0_data(pkey), (int)pkey_len) == 0)
      goto err;
  } else {
    (ERR_new(), ERR_set_debug("crypto/ec/ec_asn1.c", 978, __func__), ERR_set_error)((16), (125), ((void *)0));
    goto err;
  }
  if (EC_GROUP_get_curve_name(ret->group) == 1172)
    EC_KEY_set_flags(ret, 4);
  EC_POINT_clear_free(ret->pub_key);
  ret->pub_key = EC_POINT_new(ret->group);
  if (ret->pub_key == ((void *)0)) {
    (ERR_new(), ERR_set_debug("crypto/ec/ec_asn1.c", 988, __func__), ERR_set_error)((16), ((16 | (2 << 18L))), ((void *)0));
    goto err;
  }
  if (priv_key->publicKey) {
    const unsigned char * pub_oct;
    size_t pub_oct_len;
    pub_oct = ASN1_STRING_get0_data(priv_key->publicKey);
    pub_oct_len = ASN1_STRING_get_length(priv_key->publicKey);
    if (pub_oct_len > 2147483647)
      goto err;
    if (!EC_KEY_oct2key(ret, pub_oct, (int)pub_oct_len, ((void *)0))) {
      (ERR_new(), ERR_set_debug("crypto/ec/ec_asn1.c", 1001, __func__), ERR_set_error)((16), ((16 | (2 << 18L))), ((void *)0));
      goto err;
    }
  } else {
    if (ret->group->meth->keygenpub == ((void *)0) || ret->group->meth->keygenpub(ret) == 0)
      goto err;
    ret->enc_flag |= 2;
  }
  if (a)
    *a = ret;
  EC_PRIVATEKEY_free(priv_key);
  *in = p;
  ret->dirty_cnt++;
  return ret;
  err:
  if (a == ((void *)0) || *a != ret)
    EC_KEY_free(ret);
  EC_PRIVATEKEY_free(priv_key);
  return ((void *)0);
}

c_fn int i2d_ECPrivateKey(const EC_KEY * a, unsigned char * * out) {
  int ret = 0;
  int ok = 0;
  unsigned char * priv = ((void *)0);
  unsigned char * pub = ((void *)0);
  size_t privlen = 0;
  size_t publen = 0;
  EC_PRIVATEKEY * priv_key = ((void *)0);
  if (a == ((void *)0) || a->group == ((void *)0) || (!(a->enc_flag & 2) && a->pub_key == ((void *)0))) {
    (ERR_new(), ERR_set_debug("crypto/ec/ec_asn1.c", 1035, __func__), ERR_set_error)((16), ((258 | ((1 << 18L) | (2 << 18L)))), ((void *)0));
    goto err;
  }
  if ((priv_key = EC_PRIVATEKEY_new()) == ((void *)0)) {
    (ERR_new(), ERR_set_debug("crypto/ec/ec_asn1.c", 1040, __func__), ERR_set_error)((16), ((16 | (2 << 18L))), ((void *)0));
    goto err;
  }
  priv_key->version = a->version;
  privlen = EC_KEY_priv2buf(a, &priv);
  if (privlen == 0 || privlen > 2147483647) {
    (ERR_new(), ERR_set_debug("crypto/ec/ec_asn1.c", 1049, __func__), ERR_set_error)((16), ((16 | (2 << 18L))), ((void *)0));
    goto err;
  }
  ASN1_STRING_set0(priv_key->privateKey, priv, (int)privlen);
  priv = ((void *)0);
  if (!(a->enc_flag & 1)) {
    if ((priv_key->parameters = EC_GROUP_get_ecpkparameters(a->group, priv_key->parameters)) == ((void *)0)) {
      (ERR_new(), ERR_set_debug("crypto/ec/ec_asn1.c", 1060, __func__), ERR_set_error)((16), ((16 | (2 << 18L))), ((void *)0));
      goto err;
    }
  }
  if (!(a->enc_flag & 2)) {
    priv_key->publicKey = ASN1_BIT_STRING_new();
    if (priv_key->publicKey == ((void *)0)) {
      (ERR_new(), ERR_set_debug("crypto/ec/ec_asn1.c", 1068, __func__), ERR_set_error)((16), ((13 | (2 << 18L))), ((void *)0));
      goto err;
    }
    publen = EC_KEY_key2buf(a, EC_KEY_get_conv_form(a), &pub, ((void *)0));
    if (publen == 0 || publen > 2147483647) {
      (ERR_new(), ERR_set_debug("crypto/ec/ec_asn1.c", 1075, __func__), ERR_set_error)((16), ((16 | (2 << 18L))), ((void *)0));
      goto err;
    }
    ossl_asn1_bit_string_set_unused_bits(priv_key->publicKey, 0);
    ASN1_STRING_set0(priv_key->publicKey, pub, (int)publen);
    pub = ((void *)0);
  }
  if ((ret = i2d_EC_PRIVATEKEY(priv_key, out)) == 0) {
    (ERR_new(), ERR_set_debug("crypto/ec/ec_asn1.c", 1085, __func__), ERR_set_error)((16), ((16 | (2 << 18L))), ((void *)0));
    goto err;
  }
  ok = 1;
  err:
  CRYPTO_clear_free(priv, privlen, "crypto/ec/ec_asn1.c", 1090);
  CRYPTO_free(pub, "crypto/ec/ec_asn1.c", 1091);
  EC_PRIVATEKEY_free(priv_key);
  return ok ? ret : 0;
}

c_fn int i2d_ECParameters(const EC_KEY * a, unsigned char * * out) {
  if (a == ((void *)0)) {
    (ERR_new(), ERR_set_debug("crypto/ec/ec_asn1.c", 1099, __func__), ERR_set_error)((16), ((258 | ((1 << 18L) | (2 << 18L)))), ((void *)0));
    return 0;
  }
  return i2d_ECPKParameters(a->group, out);
}

c_fn EC_KEY * d2i_ECParameters(EC_KEY * * a, const unsigned char * * in, long len) {
  EC_KEY * ret;
  if (in == ((void *)0) || *in == ((void *)0)) {
    (ERR_new(), ERR_set_debug("crypto/ec/ec_asn1.c", 1110, __func__), ERR_set_error)((16), ((258 | ((1 << 18L) | (2 << 18L)))), ((void *)0));
    return ((void *)0);
  }
  if (a == ((void *)0) || *a == ((void *)0)) {
    if ((ret = EC_KEY_new()) == ((void *)0)) {
      (ERR_new(), ERR_set_debug("crypto/ec/ec_asn1.c", 1116, __func__), ERR_set_error)((16), ((16 | (2 << 18L))), ((void *)0));
      return ((void *)0);
    }
  } else
    ret = *a;
  if (!d2i_ECPKParameters(&ret->group, in, len)) {
    if (a == ((void *)0) || *a != ret)
      EC_KEY_free(ret);
    else
      ret->dirty_cnt++;
    return ((void *)0);
  }
  if (EC_GROUP_get_curve_name(ret->group) == 1172)
    EC_KEY_set_flags(ret, 4);
  ret->dirty_cnt++;
  if (a)
    *a = ret;
  return ret;
}

c_fn EC_KEY * o2i_ECPublicKey(EC_KEY * * a, const unsigned char * * in, long len) {
  EC_KEY * ret = ((void *)0);
  if (a == ((void *)0) || (*a) == ((void *)0) || (*a)->group == ((void *)0)) {
    (ERR_new(), ERR_set_debug("crypto/ec/ec_asn1.c", 1149, __func__), ERR_set_error)((16), ((258 | ((1 << 18L) | (2 << 18L)))), ((void *)0));
    return 0;
  }
  ret = *a;
  if (!EC_KEY_oct2key(ret, *in, len, ((void *)0))) {
    (ERR_new(), ERR_set_debug("crypto/ec/ec_asn1.c", 1155, __func__), ERR_set_error)((16), ((16 | (2 << 18L))), ((void *)0));
    return 0;
  }
  *in += len;
  return ret;
}

c_fn int i2o_ECPublicKey(const EC_KEY * a, unsigned char * * out) {
  size_t buf_len = 0;
  int new_buffer = 0;
  if (a == ((void *)0) || a->pub_key == ((void *)0)) {
    (ERR_new(), ERR_set_debug("crypto/ec/ec_asn1.c", 1168, __func__), ERR_set_error)((16), ((258 | ((1 << 18L) | (2 << 18L)))), ((void *)0));
    return 0;
  }
  buf_len = EC_POINT_point2oct(a->group, a->pub_key, EC_KEY_get_conv_form(a), ((void *)0), 0, ((void *)0));
  if (buf_len > 2147483647) {
    (ERR_new(), ERR_set_debug("crypto/ec/ec_asn1.c", 1176, __func__), ERR_set_error)((16), ((262 | (2 << 18L))), ((void *)0));
    return 0;
  }
  if (out == ((void *)0) || buf_len == 0)
    return (int)buf_len;
  if (*out == ((void *)0)) {
    if ((*out = CRYPTO_malloc(buf_len, "crypto/ec/ec_asn1.c", 1184)) == ((void *)0))
      return 0;
    new_buffer = 1;
  }
  if (!EC_POINT_point2oct(a->group, a->pub_key, EC_KEY_get_conv_form(a), *out, buf_len, ((void *)0))) {
    (ERR_new(), ERR_set_debug("crypto/ec/ec_asn1.c", 1190, __func__), ERR_set_error)((16), ((16 | (2 << 18L))), ((void *)0));
    if (new_buffer) {
      CRYPTO_free(*out, "crypto/ec/ec_asn1.c", 1192);
      *out = ((void *)0);
    }
    return 0;
  }
  if (!new_buffer)
    *out += buf_len;
  return (int)buf_len;
}

c_proto extern ECDSA_SIG * d2i_ECDSA_SIG(ECDSA_SIG * * a, const unsigned char * * in, long len);

c_proto extern const ASN1_ITEM * ECDSA_SIG_it(void);

c_fn ECDSA_SIG * ECDSA_SIG_new(void) {
  ECDSA_SIG * sig = CRYPTO_zalloc((sizeof((*sig))), "crypto/ec/ec_asn1.c", 1209);
  return sig;
}

c_fn void ECDSA_SIG_free(ECDSA_SIG * sig) {
  if (sig == ((void *)0))
    return;
  BN_clear_free(sig->r);
  BN_clear_free(sig->s);
  CRYPTO_free(sig, "crypto/ec/ec_asn1.c", 1220);
}

c_fn ECDSA_SIG * d2i_ECDSA_SIG(ECDSA_SIG * * psig, const unsigned char * * ppin, long len) {
  ECDSA_SIG * sig;
  if (len < 0)
    return ((void *)0);
  if (psig != ((void *)0) && *psig != ((void *)0)) {
    sig = *psig;
  } else {
    sig = ECDSA_SIG_new();
    if (sig == ((void *)0))
      return ((void *)0);
  }
  if (sig->r == ((void *)0))
    sig->r = BN_new();
  if (sig->s == ((void *)0))
    sig->s = BN_new();
  if (sig->r == ((void *)0) || sig->s == ((void *)0) || ossl_decode_der_dsa_sig(sig->r, sig->s, ppin, (size_t)len) == 0) {
    if (psig == ((void *)0) || *psig == ((void *)0))
      ECDSA_SIG_free(sig);
    return ((void *)0);
  }
  if (psig != ((void *)0) && *psig == ((void *)0))
    *psig = sig;
  return sig;
}

c_fn int i2d_ECDSA_SIG(const ECDSA_SIG * sig, unsigned char * * ppout) {
  BUF_MEM * buf = ((void *)0);
  size_t encoded_len;
  WPACKET pkt;
  if (ppout == ((void *)0)) {
    if (!WPACKET_init_null(&pkt, 0))
      return -1;
  } else
    if (*ppout == ((void *)0)) {
      if ((buf = BUF_MEM_new()) == ((void *)0) || !WPACKET_init_len(&pkt, buf, 0)) {
        BUF_MEM_free(buf);
        return -1;
      }
    } else {
      if (!WPACKET_init_static_len(&pkt, *ppout, (18446744073709551615UL), 0))
        return -1;
    }
  if (!ossl_encode_der_dsa_sig(&pkt, sig->r, sig->s) || !WPACKET_get_total_written(&pkt, &encoded_len) || !WPACKET_finish(&pkt)) {
    BUF_MEM_free(buf);
    WPACKET_cleanup(&pkt);
    return -1;
  }
  if (ppout != ((void *)0)) {
    if (*ppout == ((void *)0)) {
      *ppout = (unsigned char *)buf->data;
      buf->data = ((void *)0);
      BUF_MEM_free(buf);
    } else {
      *ppout += encoded_len;
    }
  }
  return (int)encoded_len;
}

c_fn void ECDSA_SIG_get0(const ECDSA_SIG * sig, const BIGNUM * * pr, const BIGNUM * * ps) {
  if (pr != ((void *)0))
    *pr = sig->r;
  if (ps != ((void *)0))
    *ps = sig->s;
}

c_fn const BIGNUM * ECDSA_SIG_get0_r(const ECDSA_SIG * sig) {
  return sig->r;
}

c_fn const BIGNUM * ECDSA_SIG_get0_s(const ECDSA_SIG * sig) {
  return sig->s;
}

c_fn int ECDSA_SIG_set0(ECDSA_SIG * sig, BIGNUM * r, BIGNUM * s) {
  if (r == ((void *)0) || s == ((void *)0))
    return 0;
  BN_clear_free(sig->r);
  BN_clear_free(sig->s);
  sig->r = r;
  sig->s = s;
  return 1;
}

c_fn int ECDSA_size(const EC_KEY * ec) {
  int ret;
  ECDSA_SIG sig;
  const EC_GROUP * group;
  const BIGNUM * bn;
  if (ec == ((void *)0))
    return 0;
  group = EC_KEY_get0_group(ec);
  if (group == ((void *)0))
    return 0;
  bn = EC_GROUP_get0_order(group);
  if (bn == ((void *)0))
    return 0;
  sig.r = sig.s = (BIGNUM *)bn;
  ret = i2d_ECDSA_SIG(&sig, ((void *)0));
  if (ret < 0)
    ret = 0;
  return ret;
}

c_tu_end sourceTU

end OpenSSL.CryptoEc.EcAsn1
