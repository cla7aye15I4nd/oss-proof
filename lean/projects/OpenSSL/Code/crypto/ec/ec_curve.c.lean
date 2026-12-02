import C99.DSL

set_option maxRecDepth 2000000
set_option maxHeartbeats 0

namespace OpenSSL.CryptoEc.EcCurve

open C99

c_tu_begin sourceTU "crypto/ec/ec_curve.c"


c_typedef unsigned long size_t;

c_pp "extern int memcmp(const void *, const void *, size_t) __attribute__((nothrow, pure, nonnull(1, 2)));"
c_proto extern int memcmp(const void * __s1, const void * __s2, size_t __n);

c_typedef int __int32_t;

c_typedef __int32_t int32_t;

c_fwd struct asn1_object_st;

c_typedef struct asn1_object_st ASN1_OBJECT;

c_fwd struct bignum_st;

c_typedef struct bignum_st BIGNUM;

c_fwd struct bignum_ctx;

c_typedef struct bignum_ctx BN_CTX;

c_fwd struct bn_mont_ctx_st;

c_typedef struct bn_mont_ctx_st BN_MONT_CTX;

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

c_pp "void * CRYPTO_malloc_array(size_t, size_t, const char *, int) __attribute__((malloc));"
c_proto void * CRYPTO_malloc_array(size_t num, size_t size, const char * file, int line);

c_proto void CRYPTO_free(void * ptr, const char * file, int line);

c_typedef unsigned long BN_ULONG;

c_proto int BN_is_zero(const BIGNUM * a);

c_proto int BN_is_word(const BIGNUM * a, const BN_ULONG w);

c_proto BN_CTX * BN_CTX_new_ex(OSSL_LIB_CTX * ctx);

c_proto void BN_CTX_free(BN_CTX * c);

c_proto void BN_CTX_start(BN_CTX * ctx);

c_proto BIGNUM * BN_CTX_get(BN_CTX * ctx);

c_proto void BN_CTX_end(BN_CTX * ctx);

c_proto int BN_num_bits(const BIGNUM * a);

c_proto BIGNUM * BN_bin2bn(const unsigned char * s, int len, BIGNUM * ret);

c_proto int BN_bn2binpad(const BIGNUM * a, unsigned char * to, int tolen);

c_proto int BN_set_word(BIGNUM * a, BN_ULONG w);

c_proto void BN_free(BIGNUM * a);

c_proto void ASN1_OBJECT_free(ASN1_OBJECT * a);

c_fwd struct ec_method_st;

c_typedef struct ec_method_st EC_METHOD;

c_fwd struct ec_group_st;

c_typedef struct ec_group_st EC_GROUP;

c_fwd struct ec_point_st;

c_typedef struct ec_point_st EC_POINT;

c_proto void EC_GROUP_free(EC_GROUP * group);

c_proto int EC_GROUP_set_generator(EC_GROUP * group, const EC_POINT * generator, const BIGNUM * order, const BIGNUM * cofactor);

c_proto const EC_POINT * EC_GROUP_get0_generator(const EC_GROUP * group);

c_proto int EC_GROUP_get_order(const EC_GROUP * group, BIGNUM * order, BN_CTX * ctx);

c_proto const BIGNUM * EC_GROUP_get0_cofactor(const EC_GROUP * group);

c_proto void EC_GROUP_set_curve_name(EC_GROUP * group, int nid);

c_proto int EC_GROUP_get_curve_name(const EC_GROUP * group);

c_proto int EC_GROUP_get_field_type(const EC_GROUP * group);

c_proto void EC_GROUP_set_asn1_flag(EC_GROUP * group, int flag);

c_proto int EC_GROUP_get_asn1_flag(const EC_GROUP * group);

c_proto unsigned char * EC_GROUP_get0_seed(const EC_GROUP * x);

c_proto size_t EC_GROUP_get_seed_len(const EC_GROUP * arg0);

c_proto size_t EC_GROUP_set_seed(EC_GROUP * arg0, const unsigned char * arg1, size_t len);

c_proto int EC_GROUP_get_curve(const EC_GROUP * group, BIGNUM * p, BIGNUM * a, BIGNUM * b, BN_CTX * ctx);

c_proto EC_GROUP * EC_GROUP_new_curve_GFp(const BIGNUM * p, const BIGNUM * a, const BIGNUM * b, BN_CTX * ctx);

c_proto EC_GROUP * EC_GROUP_new_curve_GF2m(const BIGNUM * p, const BIGNUM * a, const BIGNUM * b, BN_CTX * ctx);

c_proto EC_GROUP * EC_GROUP_new_by_curve_name_ex(OSSL_LIB_CTX * libctx, const char * propq, int nid);

c_typedef struct {
  int nid;
  const char * comment;
} EC_builtin_curve;

c_proto EC_POINT * EC_POINT_new(const EC_GROUP * group);

c_proto void EC_POINT_free(EC_POINT * point);

c_proto int EC_POINT_set_affine_coordinates(const EC_GROUP * group, EC_POINT * p, const BIGNUM * x, const BIGNUM * y, BN_CTX * ctx);

c_proto int EC_POINT_get_affine_coordinates(const EC_GROUP * group, const EC_POINT * p, BIGNUM * x, BIGNUM * y, BN_CTX * ctx);

c_fwd struct ECDSA_SIG_st;

c_typedef struct ECDSA_SIG_st ECDSA_SIG;

c_proto void ERR_new(void);

c_proto void ERR_set_debug(const char * file, int line, const char * func);

c_proto void ERR_set_error(int lib, int reason, const char * fmt, ...);

c_typedef struct {
  _Atomic(int) val;
} CRYPTO_REF_COUNT;

c_proto ASN1_OBJECT * OBJ_nid2obj(int n);

c_proto const char * OBJ_nid2sn(int n);

c_proto size_t OBJ_length(const ASN1_OBJECT * obj);

c_proto const char * ossl_ec_curve_nid2nist_int(int nid);

c_proto int ossl_ec_curve_nist2nid_int(const char * name);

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

c_proto EC_GROUP * ossl_ec_group_new_ex(OSSL_LIB_CTX * libctx, const char * propq, const EC_METHOD * meth);

c_proto const EC_METHOD * EC_GFp_nistz256_method(void);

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

c_typedef struct {
  int field_type;
  int seed_len;
  int param_len;
  unsigned int cofactor;
} EC_CURVE_DATA;

c_struct c2lean_anon_1 {
  EC_CURVE_DATA h;
  unsigned char data[164];
};

c_global static const struct c2lean_anon_1 _EC_NIST_PRIME_192 = { { 406, 20, 24, 1 }, {
    48, 69, 174, 111, 200, 66, 47, 100,
    237, 87, 149, 40, 211, 129, 32, 234,
    225, 33, 150, 213, 255, 255, 255, 255,
    255, 255, 255, 255, 255, 255, 255, 255,
    255, 255, 255, 254, 255, 255, 255, 255,
    255, 255, 255, 255, 255, 255, 255, 255,
    255, 255, 255, 255, 255, 255, 255, 255,
    255, 255, 255, 254, 255, 255, 255, 255,
    255, 255, 255, 252, 100, 33, 5, 25,
    229, 156, 128, 231, 15, 167, 233, 171,
    114, 36, 48, 73, 254, 184, 222, 236,
    193, 70, 185, 177, 24, 141, 168, 14,
    176, 48, 144, 246, 124, 191, 32, 235,
    67, 161, 136, 0, 244, 255, 10, 253,
    130, 255, 16, 18, 7, 25, 43, 149,
    255, 200, 218, 120, 99, 16, 17, 237,
    107, 36, 205, 213, 115, 249, 119, 161,
    30, 121, 72, 17, 255, 255, 255, 255,
    255, 255, 255, 255, 255, 255, 255, 255,
    153, 222, 248, 54, 20, 107, 201, 177,
    180, 210, 40, 49
  } };

c_struct c2lean_anon_2 {
  EC_CURVE_DATA h;
  unsigned char data[188];
};

c_global static const struct c2lean_anon_2 _EC_NIST_PRIME_224 = { { 406, 20, 28, 1 }, {
    189, 113, 52, 71, 153, 213, 199, 252,
    220, 69, 181, 159, 163, 185, 171, 143,
    106, 148, 139, 197, 255, 255, 255, 255,
    255, 255, 255, 255, 255, 255, 255, 255,
    255, 255, 255, 255, 0, 0, 0, 0,
    0, 0, 0, 0, 0, 0, 0, 1,
    255, 255, 255, 255, 255, 255, 255, 255,
    255, 255, 255, 255, 255, 255, 255, 254,
    255, 255, 255, 255, 255, 255, 255, 255,
    255, 255, 255, 254, 180, 5, 10, 133,
    12, 4, 179, 171, 245, 65, 50, 86,
    80, 68, 176, 183, 215, 191, 216, 186,
    39, 11, 57, 67, 35, 85, 255, 180,
    183, 14, 12, 189, 107, 180, 191, 127,
    50, 19, 144, 185, 74, 3, 193, 211,
    86, 194, 17, 34, 52, 50, 128, 214,
    17, 92, 29, 33, 189, 55, 99, 136,
    181, 247, 35, 251, 76, 34, 223, 230,
    205, 67, 117, 160, 90, 7, 71, 100,
    68, 213, 129, 153, 133, 0, 126, 52,
    255, 255, 255, 255, 255, 255, 255, 255,
    255, 255, 255, 255, 255, 255, 22, 162,
    224, 184, 240, 62, 19, 221, 41, 69,
    92, 92, 42, 61
  } };

c_struct c2lean_anon_3 {
  EC_CURVE_DATA h;
  unsigned char data[308];
};

c_global static const struct c2lean_anon_3 _EC_NIST_PRIME_384 = { { 406, 20, 48, 1 }, {
    163, 53, 146, 106, 163, 25, 162, 122,
    29, 0, 137, 106, 103, 115, 164, 130,
    122, 205, 172, 115, 255, 255, 255, 255,
    255, 255, 255, 255, 255, 255, 255, 255,
    255, 255, 255, 255, 255, 255, 255, 255,
    255, 255, 255, 255, 255, 255, 255, 255,
    255, 255, 255, 254, 255, 255, 255, 255,
    0, 0, 0, 0, 0, 0, 0, 0,
    255, 255, 255, 255, 255, 255, 255, 255,
    255, 255, 255, 255, 255, 255, 255, 255,
    255, 255, 255, 255, 255, 255, 255, 255,
    255, 255, 255, 255, 255, 255, 255, 255,
    255, 255, 255, 254, 255, 255, 255, 255,
    0, 0, 0, 0, 0, 0, 0, 0,
    255, 255, 255, 252, 179, 49, 47, 167,
    226, 62, 231, 228, 152, 142, 5, 107,
    227, 248, 45, 25, 24, 29, 156, 110,
    254, 129, 65, 18, 3, 20, 8, 143,
    80, 19, 135, 90, 198, 86, 57, 141,
    138, 46, 209, 157, 42, 133, 200, 237,
    211, 236, 42, 239, 170, 135, 202, 34,
    190, 139, 5, 55, 142, 177, 199, 30,
    243, 32, 173, 116, 110, 29, 59, 98,
    139, 167, 155, 152, 89, 247, 65, 224,
    130, 84, 42, 56, 85, 2, 242, 93,
    191, 85, 41, 108, 58, 84, 94, 56,
    114, 118, 10, 183, 54, 23, 222, 74,
    150, 38, 44, 111, 93, 158, 152, 191,
    146, 146, 220, 41, 248, 244, 29, 189,
    40, 154, 20, 124, 233, 218, 49, 19,
    181, 240, 184, 192, 10, 96, 177, 206,
    29, 126, 129, 157, 122, 67, 29, 124,
    144, 234, 14, 95, 255, 255, 255, 255,
    255, 255, 255, 255, 255, 255, 255, 255,
    255, 255, 255, 255, 255, 255, 255, 255,
    255, 255, 255, 255, 199, 99, 77, 129,
    244, 55, 45, 223, 88, 26, 13, 178,
    72, 176, 167, 122, 236, 236, 25, 106,
    204, 197, 41, 115
  } };

c_struct c2lean_anon_4 {
  EC_CURVE_DATA h;
  unsigned char data[416];
};

c_global static const struct c2lean_anon_4 _EC_NIST_PRIME_521 = { { 406, 20, 66, 1 }, {
    208, 158, 136, 0, 41, 28, 184, 83,
    150, 204, 103, 23, 57, 50, 132, 170,
    160, 218, 100, 186, 1, 255, 255, 255,
    255, 255, 255, 255, 255, 255, 255, 255,
    255, 255, 255, 255, 255, 255, 255, 255,
    255, 255, 255, 255, 255, 255, 255, 255,
    255, 255, 255, 255, 255, 255, 255, 255,
    255, 255, 255, 255, 255, 255, 255, 255,
    255, 255, 255, 255, 255, 255, 255, 255,
    255, 255, 255, 255, 255, 255, 255, 255,
    255, 255, 255, 255, 255, 255, 1, 255,
    255, 255, 255, 255, 255, 255, 255, 255,
    255, 255, 255, 255, 255, 255, 255, 255,
    255, 255, 255, 255, 255, 255, 255, 255,
    255, 255, 255, 255, 255, 255, 255, 255,
    255, 255, 255, 255, 255, 255, 255, 255,
    255, 255, 255, 255, 255, 255, 255, 255,
    255, 255, 255, 255, 255, 255, 255, 255,
    255, 255, 255, 255, 255, 255, 255, 252,
    0, 81, 149, 62, 185, 97, 142, 28,
    154, 31, 146, 154, 33, 160, 182, 133,
    64, 238, 162, 218, 114, 91, 153, 179,
    21, 243, 184, 180, 137, 145, 142, 241,
    9, 225, 86, 25, 57, 81, 236, 126,
    147, 123, 22, 82, 192, 189, 59, 177,
    191, 7, 53, 115, 223, 136, 61, 44,
    52, 241, 239, 69, 31, 212, 107, 80,
    63, 0, 0, 198, 133, 142, 6, 183,
    4, 4, 233, 205, 158, 62, 203, 102,
    35, 149, 180, 66, 156, 100, 129, 57,
    5, 63, 181, 33, 248, 40, 175, 96,
    107, 77, 61, 186, 161, 75, 94, 119,
    239, 231, 89, 40, 254, 29, 193, 39,
    162, 255, 168, 222, 51, 72, 179, 193,
    133, 106, 66, 155, 249, 126, 126, 49,
    194, 229, 189, 102, 1, 24, 57, 41,
    106, 120, 154, 59, 192, 4, 92, 138,
    95, 180, 44, 125, 27, 217, 152, 245,
    68, 73, 87, 155, 68, 104, 23, 175,
    189, 23, 39, 62, 102, 44, 151, 238,
    114, 153, 94, 244, 38, 64, 197, 80,
    185, 1, 63, 173, 7, 97, 53, 60,
    112, 134, 162, 114, 194, 64, 136, 190,
    148, 118, 159, 209, 102, 80, 1, 255,
    255, 255, 255, 255, 255, 255, 255, 255,
    255, 255, 255, 255, 255, 255, 255, 255,
    255, 255, 255, 255, 255, 255, 255, 255,
    255, 255, 255, 255, 255, 255, 255, 250,
    81, 134, 135, 131, 191, 47, 150, 107,
    127, 204, 1, 72, 247, 9, 165, 208,
    59, 181, 201, 184, 137, 156, 71, 174,
    187, 111, 183, 30, 145, 56, 100, 9
  } };

c_struct c2lean_anon_5 {
  EC_CURVE_DATA h;
  unsigned char data[164];
};

c_global static const struct c2lean_anon_5 _EC_X9_62_PRIME_192V2 = { { 406, 20, 24, 1 }, {
    49, 169, 46, 226, 2, 159, 209, 13,
    144, 27, 17, 62, 153, 7, 16, 240,
    210, 26, 198, 182, 255, 255, 255, 255,
    255, 255, 255, 255, 255, 255, 255, 255,
    255, 255, 255, 254, 255, 255, 255, 255,
    255, 255, 255, 255, 255, 255, 255, 255,
    255, 255, 255, 255, 255, 255, 255, 255,
    255, 255, 255, 254, 255, 255, 255, 255,
    255, 255, 255, 252, 204, 34, 214, 223,
    185, 92, 107, 37, 228, 156, 13, 99,
    100, 164, 229, 152, 12, 57, 58, 162,
    22, 104, 217, 83, 238, 162, 186, 231,
    225, 73, 120, 66, 242, 222, 119, 105,
    207, 233, 201, 137, 192, 114, 173, 105,
    111, 72, 3, 74, 101, 116, 209, 29,
    105, 182, 236, 122, 103, 43, 184, 42,
    8, 61, 242, 242, 176, 132, 125, 233,
    112, 178, 222, 21, 255, 255, 255, 255,
    255, 255, 255, 255, 255, 255, 255, 254,
    95, 177, 167, 36, 220, 128, 65, 134,
    72, 216, 221, 49
  } };

c_struct c2lean_anon_6 {
  EC_CURVE_DATA h;
  unsigned char data[164];
};

c_global static const struct c2lean_anon_6 _EC_X9_62_PRIME_192V3 = { { 406, 20, 24, 1 }, {
    196, 105, 104, 68, 53, 222, 179, 120,
    196, 182, 92, 169, 89, 30, 42, 87,
    99, 5, 154, 46, 255, 255, 255, 255,
    255, 255, 255, 255, 255, 255, 255, 255,
    255, 255, 255, 254, 255, 255, 255, 255,
    255, 255, 255, 255, 255, 255, 255, 255,
    255, 255, 255, 255, 255, 255, 255, 255,
    255, 255, 255, 254, 255, 255, 255, 255,
    255, 255, 255, 252, 34, 18, 61, 194,
    57, 90, 5, 202, 167, 66, 61, 174,
    204, 201, 71, 96, 167, 212, 98, 37,
    107, 213, 105, 22, 125, 41, 119, 129,
    0, 198, 90, 29, 161, 120, 55, 22,
    88, 141, 206, 43, 139, 74, 238, 142,
    34, 143, 24, 150, 56, 169, 15, 34,
    99, 115, 55, 51, 75, 73, 220, 182,
    106, 109, 200, 249, 151, 138, 202, 118,
    72, 169, 67, 176, 255, 255, 255, 255,
    255, 255, 255, 255, 255, 255, 255, 255,
    122, 98, 208, 49, 200, 63, 66, 148,
    246, 64, 236, 19
  } };

c_struct c2lean_anon_7 {
  EC_CURVE_DATA h;
  unsigned char data[200];
};

c_global static const struct c2lean_anon_7 _EC_X9_62_PRIME_239V1 = { { 406, 20, 30, 1 }, {
    228, 59, 180, 96, 240, 184, 12, 192,
    192, 176, 117, 121, 142, 148, 128, 96,
    248, 50, 27, 125, 127, 255, 255, 255,
    255, 255, 255, 255, 255, 255, 255, 255,
    127, 255, 255, 255, 255, 255, 128, 0,
    0, 0, 0, 0, 127, 255, 255, 255,
    255, 255, 127, 255, 255, 255, 255, 255,
    255, 255, 255, 255, 255, 255, 127, 255,
    255, 255, 255, 255, 128, 0, 0, 0,
    0, 0, 127, 255, 255, 255, 255, 252,
    107, 1, 108, 59, 220, 241, 137, 65,
    208, 214, 84, 146, 20, 117, 202, 113,
    169, 219, 47, 178, 125, 29, 55, 121,
    97, 133, 194, 148, 44, 10, 15, 250,
    150, 60, 220, 168, 129, 108, 204, 51,
    184, 100, 43, 237, 249, 5, 195, 211,
    88, 87, 61, 63, 39, 251, 189, 59,
    60, 185, 170, 175, 125, 235, 232, 228,
    233, 10, 93, 174, 110, 64, 84, 202,
    83, 11, 160, 70, 84, 179, 104, 24,
    206, 34, 107, 57, 252, 203, 123, 2,
    241, 174, 127, 255, 255, 255, 255, 255,
    255, 255, 255, 255, 255, 255, 127, 255,
    255, 158, 94, 154, 159, 93, 144, 113,
    251, 209, 82, 38, 136, 144, 157, 11
  } };

c_struct c2lean_anon_8 {
  EC_CURVE_DATA h;
  unsigned char data[200];
};

c_global static const struct c2lean_anon_8 _EC_X9_62_PRIME_239V2 = { { 406, 20, 30, 1 }, {
    232, 180, 1, 22, 4, 9, 83, 3,
    202, 59, 128, 153, 152, 43, 224, 159,
    203, 154, 230, 22, 127, 255, 255, 255,
    255, 255, 255, 255, 255, 255, 255, 255,
    127, 255, 255, 255, 255, 255, 128, 0,
    0, 0, 0, 0, 127, 255, 255, 255,
    255, 255, 127, 255, 255, 255, 255, 255,
    255, 255, 255, 255, 255, 255, 127, 255,
    255, 255, 255, 255, 128, 0, 0, 0,
    0, 0, 127, 255, 255, 255, 255, 252,
    97, 127, 171, 104, 50, 87, 108, 187,
    254, 213, 13, 153, 240, 36, 156, 63,
    238, 88, 185, 75, 160, 3, 140, 122,
    232, 76, 140, 131, 47, 44, 56, 175,
    9, 217, 135, 39, 112, 81, 32, 201,
    33, 187, 94, 158, 38, 41, 106, 60,
    220, 242, 243, 87, 87, 160, 234, 253,
    135, 184, 48, 231, 91, 1, 37, 228,
    219, 234, 14, 199, 32, 109, 160, 252,
    1, 217, 176, 129, 50, 159, 181, 85,
    222, 110, 244, 96, 35, 125, 255, 139,
    228, 186, 127, 255, 255, 255, 255, 255,
    255, 255, 255, 255, 255, 255, 128, 0,
    0, 207, 167, 232, 89, 67, 119, 212,
    20, 192, 56, 33, 188, 88, 32, 99
  } };

c_struct c2lean_anon_9 {
  EC_CURVE_DATA h;
  unsigned char data[200];
};

c_global static const struct c2lean_anon_9 _EC_X9_62_PRIME_239V3 = { { 406, 20, 30, 1 }, {
    125, 115, 116, 22, 143, 254, 52, 113,
    182, 10, 133, 118, 134, 161, 148, 117,
    211, 191, 162, 255, 127, 255, 255, 255,
    255, 255, 255, 255, 255, 255, 255, 255,
    127, 255, 255, 255, 255, 255, 128, 0,
    0, 0, 0, 0, 127, 255, 255, 255,
    255, 255, 127, 255, 255, 255, 255, 255,
    255, 255, 255, 255, 255, 255, 127, 255,
    255, 255, 255, 255, 128, 0, 0, 0,
    0, 0, 127, 255, 255, 255, 255, 252,
    37, 87, 5, 250, 42, 48, 102, 84,
    177, 244, 203, 3, 214, 167, 80, 163,
    12, 37, 1, 2, 212, 152, 135, 23,
    217, 186, 21, 171, 109, 62, 103, 104,
    174, 142, 24, 187, 146, 207, 207, 0,
    92, 148, 154, 162, 198, 217, 72, 83,
    208, 230, 96, 187, 248, 84, 177, 201,
    80, 95, 233, 90, 22, 7, 230, 137,
    143, 57, 12, 6, 188, 29, 85, 43,
    173, 34, 111, 59, 111, 207, 228, 139,
    110, 129, 132, 153, 175, 24, 227, 237,
    108, 243, 127, 255, 255, 255, 255, 255,
    255, 255, 255, 255, 255, 255, 127, 255,
    255, 151, 93, 235, 65, 179, 166, 5,
    124, 60, 67, 33, 70, 82, 101, 81
  } };

c_struct c2lean_anon_10 {
  EC_CURVE_DATA h;
  unsigned char data[276];
};

c_global static const struct c2lean_anon_10 _EC_X9_62_PRIME_256V1 = { { 406, 20, 32, 1 }, {
    196, 157, 54, 8, 134, 231, 4, 147,
    106, 102, 120, 225, 19, 157, 38, 183,
    129, 159, 126, 144, 255, 255, 255, 255,
    0, 0, 0, 1, 0, 0, 0, 0,
    0, 0, 0, 0, 0, 0, 0, 0,
    255, 255, 255, 255, 255, 255, 255, 255,
    255, 255, 255, 255, 255, 255, 255, 255,
    0, 0, 0, 1, 0, 0, 0, 0,
    0, 0, 0, 0, 0, 0, 0, 0,
    255, 255, 255, 255, 255, 255, 255, 255,
    255, 255, 255, 252, 90, 198, 53, 216,
    170, 58, 147, 231, 179, 235, 189, 85,
    118, 152, 134, 188, 101, 29, 6, 176,
    204, 83, 176, 246, 59, 206, 60, 62,
    39, 210, 96, 75, 107, 23, 209, 242,
    225, 44, 66, 71, 248, 188, 230, 229,
    99, 164, 64, 242, 119, 3, 125, 129,
    45, 235, 51, 160, 244, 161, 57, 69,
    216, 152, 194, 150, 79, 227, 66, 226,
    254, 26, 127, 155, 142, 231, 235, 74,
    124, 15, 158, 22, 43, 206, 51, 87,
    107, 49, 94, 206, 203, 182, 64, 104,
    55, 191, 81, 245, 255, 255, 255, 255,
    0, 0, 0, 0, 255, 255, 255, 255,
    255, 255, 255, 255, 188, 230, 250, 173,
    167, 23, 158, 132, 243, 185, 202, 194,
    252, 99, 37, 81, 0, 0, 0, 4,
    255, 255, 255, 253, 255, 255, 255, 255,
    255, 255, 255, 254, 255, 255, 255, 251,
    255, 255, 255, 255, 0, 0, 0, 0,
    0, 0, 0, 3, 102, 225, 45, 148,
    243, 217, 86, 32, 40, 69, 178, 57,
    43, 107, 236, 89, 70, 153, 121, 156,
    73, 189, 111, 166, 131, 36, 76, 149,
    190, 121, 238, 162
  } };

c_struct c2lean_anon_11 {
  EC_CURVE_DATA h;
  unsigned char data[104];
};

c_global static const struct c2lean_anon_11 _EC_SECG_PRIME_112R1 = { { 406, 20, 14, 1 }, {
    0, 245, 11, 2, 142, 77, 105, 110,
    103, 104, 117, 97, 81, 117, 41, 4,
    114, 120, 63, 177, 219, 124, 42, 191,
    98, 227, 94, 102, 128, 118, 190, 173,
    32, 139, 219, 124, 42, 191, 98, 227,
    94, 102, 128, 118, 190, 173, 32, 136,
    101, 158, 248, 186, 4, 57, 22, 238,
    222, 137, 17, 112, 43, 34, 9, 72,
    114, 57, 153, 90, 94, 231, 107, 85,
    249, 194, 240, 152, 168, 156, 229, 175,
    135, 36, 192, 162, 62, 14, 15, 247,
    117, 0, 219, 124, 42, 191, 98, 227,
    94, 118, 40, 223, 172, 101, 97, 197
  } };

c_struct c2lean_anon_12 {
  EC_CURVE_DATA h;
  unsigned char data[104];
};

c_global static const struct c2lean_anon_12 _EC_SECG_PRIME_112R2 = { { 406, 20, 14, 4 }, {
    0, 39, 87, 161, 17, 77, 105, 110,
    103, 104, 117, 97, 81, 117, 83, 22,
    192, 94, 11, 212, 219, 124, 42, 191,
    98, 227, 94, 102, 128, 118, 190, 173,
    32, 139, 97, 39, 194, 76, 5, 243,
    138, 10, 170, 246, 92, 14, 240, 44,
    81, 222, 241, 129, 93, 181, 237, 116,
    252, 195, 76, 133, 215, 9, 75, 163,
    10, 181, 232, 146, 180, 225, 100, 157,
    208, 146, 134, 67, 173, 205, 70, 245,
    136, 46, 55, 71, 222, 243, 110, 149,
    110, 151, 54, 223, 10, 175, 216, 184,
    215, 89, 124, 161, 5, 32, 208, 75
  } };

c_struct c2lean_anon_13 {
  EC_CURVE_DATA h;
  unsigned char data[116];
};

c_global static const struct c2lean_anon_13 _EC_SECG_PRIME_128R1 = { { 406, 20, 16, 1 }, {
    0, 14, 13, 77, 105, 110, 103, 104,
    117, 97, 81, 117, 12, 192, 58, 68,
    115, 208, 54, 121, 255, 255, 255, 253,
    255, 255, 255, 255, 255, 255, 255, 255,
    255, 255, 255, 255, 255, 255, 255, 253,
    255, 255, 255, 255, 255, 255, 255, 255,
    255, 255, 255, 252, 232, 117, 121, 193,
    16, 121, 244, 61, 216, 36, 153, 60,
    44, 238, 94, 211, 22, 31, 247, 82,
    139, 137, 155, 45, 12, 40, 96, 124,
    165, 44, 91, 134, 207, 90, 200, 57,
    91, 175, 235, 19, 192, 45, 162, 146,
    221, 237, 122, 131, 255, 255, 255, 254,
    0, 0, 0, 0, 117, 163, 13, 27,
    144, 56, 161, 21
  } };

c_struct c2lean_anon_14 {
  EC_CURVE_DATA h;
  unsigned char data[116];
};

c_global static const struct c2lean_anon_14 _EC_SECG_PRIME_128R2 = { { 406, 20, 16, 4 }, {
    0, 77, 105, 110, 103, 104, 117, 97,
    81, 117, 18, 216, 240, 52, 49, 252,
    230, 59, 136, 244, 255, 255, 255, 253,
    255, 255, 255, 255, 255, 255, 255, 255,
    255, 255, 255, 255, 214, 3, 25, 152,
    209, 179, 187, 254, 191, 89, 204, 155,
    191, 249, 174, 225, 94, 238, 252, 163,
    128, 208, 41, 25, 220, 44, 101, 88,
    187, 109, 138, 93, 123, 106, 165, 216,
    94, 87, 41, 131, 230, 251, 50, 167,
    205, 235, 193, 64, 39, 182, 145, 106,
    137, 77, 58, 238, 113, 6, 254, 128,
    95, 195, 75, 68, 63, 255, 255, 255,
    127, 255, 255, 255, 190, 0, 36, 114,
    6, 19, 181, 163
  } };

c_struct c2lean_anon_15 {
  EC_CURVE_DATA h;
  unsigned char data[126];
};

c_global static const struct c2lean_anon_15 _EC_SECG_PRIME_160K1 = { { 406, 0, 21, 1 }, {
    0, 255, 255, 255, 255, 255, 255, 255,
    255, 255, 255, 255, 255, 255, 255, 255,
    254, 255, 255, 172, 115, 0, 0, 0,
    0, 0, 0, 0, 0, 0, 0, 0,
    0, 0, 0, 0, 0, 0, 0, 0,
    0, 0, 0, 0, 0, 0, 0, 0,
    0, 0, 0, 0, 0, 0, 0, 0,
    0, 0, 0, 0, 0, 0, 7, 0,
    59, 76, 56, 44, 227, 122, 161, 146,
    164, 1, 158, 118, 48, 54, 244, 245,
    221, 77, 126, 187, 0, 147, 140, 249,
    53, 49, 143, 220, 237, 107, 194, 130,
    134, 83, 23, 51, 195, 240, 60, 79,
    238, 1, 0, 0, 0, 0, 0, 0,
    0, 0, 0, 1, 184, 250, 22, 223,
    171, 154, 202, 22, 182, 179
  } };

c_struct c2lean_anon_16 {
  EC_CURVE_DATA h;
  unsigned char data[146];
};

c_global static const struct c2lean_anon_16 _EC_SECG_PRIME_160R1 = { { 406, 20, 21, 1 }, {
    16, 83, 205, 228, 44, 20, 214, 150,
    230, 118, 135, 86, 21, 23, 83, 59,
    243, 248, 51, 69, 0, 255, 255, 255,
    255, 255, 255, 255, 255, 255, 255, 255,
    255, 255, 255, 255, 255, 127, 255, 255,
    255, 0, 255, 255, 255, 255, 255, 255,
    255, 255, 255, 255, 255, 255, 255, 255,
    255, 255, 127, 255, 255, 252, 0, 28,
    151, 190, 252, 84, 189, 122, 139, 101,
    172, 248, 159, 129, 212, 212, 173, 197,
    101, 250, 69, 0, 74, 150, 181, 104,
    142, 245, 115, 40, 70, 100, 105, 137,
    104, 195, 139, 185, 19, 203, 252, 130,
    0, 35, 166, 40, 85, 49, 104, 148,
    125, 89, 220, 201, 18, 4, 35, 81,
    55, 122, 197, 251, 50, 1, 0, 0,
    0, 0, 0, 0, 0, 0, 0, 1,
    244, 200, 249, 39, 174, 211, 202, 117,
    34, 87
  } };

c_struct c2lean_anon_17 {
  EC_CURVE_DATA h;
  unsigned char data[146];
};

c_global static const struct c2lean_anon_17 _EC_SECG_PRIME_160R2 = { { 406, 20, 21, 1 }, {
    185, 155, 153, 176, 153, 179, 35, 224,
    39, 9, 164, 214, 150, 230, 118, 135,
    86, 21, 23, 81, 0, 255, 255, 255,
    255, 255, 255, 255, 255, 255, 255, 255,
    255, 255, 255, 255, 254, 255, 255, 172,
    115, 0, 255, 255, 255, 255, 255, 255,
    255, 255, 255, 255, 255, 255, 255, 255,
    255, 254, 255, 255, 172, 112, 0, 180,
    225, 52, 211, 251, 89, 235, 139, 171,
    87, 39, 73, 4, 102, 77, 90, 245,
    3, 136, 186, 0, 82, 220, 176, 52,
    41, 58, 17, 126, 31, 79, 241, 27,
    48, 247, 25, 157, 49, 68, 206, 109,
    0, 254, 175, 254, 242, 227, 49, 242,
    150, 224, 113, 250, 13, 249, 152, 44,
    254, 167, 212, 63, 46, 1, 0, 0,
    0, 0, 0, 0, 0, 0, 0, 0,
    53, 30, 231, 134, 168, 24, 243, 161,
    161, 107
  } };

c_struct c2lean_anon_18 {
  EC_CURVE_DATA h;
  unsigned char data[144];
};

c_global static const struct c2lean_anon_18 _EC_SECG_PRIME_192K1 = { { 406, 0, 24, 1 }, {
    255, 255, 255, 255, 255, 255, 255, 255,
    255, 255, 255, 255, 255, 255, 255, 255,
    255, 255, 255, 254, 255, 255, 238, 55,
    0, 0, 0, 0, 0, 0, 0, 0,
    0, 0, 0, 0, 0, 0, 0, 0,
    0, 0, 0, 0, 0, 0, 0, 0,
    0, 0, 0, 0, 0, 0, 0, 0,
    0, 0, 0, 0, 0, 0, 0, 0,
    0, 0, 0, 0, 0, 0, 0, 3,
    219, 79, 241, 14, 192, 87, 233, 174,
    38, 176, 125, 2, 128, 183, 244, 52,
    29, 165, 209, 177, 234, 224, 108, 125,
    155, 47, 47, 109, 156, 86, 40, 167,
    132, 65, 99, 208, 21, 190, 134, 52,
    64, 130, 170, 136, 217, 94, 47, 157,
    255, 255, 255, 255, 255, 255, 255, 255,
    255, 255, 255, 254, 38, 242, 252, 23,
    15, 105, 70, 106, 116, 222, 253, 141
  } };

c_struct c2lean_anon_19 {
  EC_CURVE_DATA h;
  unsigned char data[174];
};

c_global static const struct c2lean_anon_19 _EC_SECG_PRIME_224K1 = { { 406, 0, 29, 1 }, {
    0, 255, 255, 255, 255, 255, 255, 255,
    255, 255, 255, 255, 255, 255, 255, 255,
    255, 255, 255, 255, 255, 255, 255, 255,
    254, 255, 255, 229, 109, 0, 0, 0,
    0, 0, 0, 0, 0, 0, 0, 0,
    0, 0, 0, 0, 0, 0, 0, 0,
    0, 0, 0, 0, 0, 0, 0, 0,
    0, 0, 0, 0, 0, 0, 0, 0,
    0, 0, 0, 0, 0, 0, 0, 0,
    0, 0, 0, 0, 0, 0, 0, 0,
    0, 0, 0, 0, 0, 0, 5, 0,
    161, 69, 91, 51, 77, 240, 153, 223,
    48, 252, 40, 161, 105, 164, 103, 233,
    228, 112, 117, 169, 15, 126, 101, 14,
    182, 183, 164, 92, 0, 126, 8, 159,
    237, 127, 186, 52, 66, 130, 202, 251,
    214, 247, 227, 25, 247, 192, 176, 189,
    89, 226, 202, 75, 219, 85, 109, 97,
    165, 1, 0, 0, 0, 0, 0, 0,
    0, 0, 0, 0, 0, 0, 0, 1,
    220, 232, 210, 236, 97, 132, 202, 240,
    169, 113, 118, 159, 177, 247
  } };

c_struct c2lean_anon_20 {
  EC_CURVE_DATA h;
  unsigned char data[192];
};

c_global static const struct c2lean_anon_20 _EC_SECG_PRIME_256K1 = { { 406, 0, 32, 1 }, {
    255, 255, 255, 255, 255, 255, 255, 255,
    255, 255, 255, 255, 255, 255, 255, 255,
    255, 255, 255, 255, 255, 255, 255, 255,
    255, 255, 255, 254, 255, 255, 252, 47,
    0, 0, 0, 0, 0, 0, 0, 0,
    0, 0, 0, 0, 0, 0, 0, 0,
    0, 0, 0, 0, 0, 0, 0, 0,
    0, 0, 0, 0, 0, 0, 0, 0,
    0, 0, 0, 0, 0, 0, 0, 0,
    0, 0, 0, 0, 0, 0, 0, 0,
    0, 0, 0, 0, 0, 0, 0, 0,
    0, 0, 0, 0, 0, 0, 0, 7,
    121, 190, 102, 126, 249, 220, 187, 172,
    85, 160, 98, 149, 206, 135, 11, 7,
    2, 155, 252, 219, 45, 206, 40, 217,
    89, 242, 129, 91, 22, 248, 23, 152,
    72, 58, 218, 119, 38, 163, 196, 101,
    93, 164, 251, 252, 14, 17, 8, 168,
    253, 23, 180, 72, 166, 133, 84, 25,
    156, 71, 208, 143, 251, 16, 212, 184,
    255, 255, 255, 255, 255, 255, 255, 255,
    255, 255, 255, 255, 255, 255, 255, 254,
    186, 174, 220, 230, 175, 72, 160, 59,
    191, 210, 94, 140, 208, 54, 65, 65
  } };

c_struct c2lean_anon_21 {
  EC_CURVE_DATA h;
  unsigned char data[90];
};

c_global static const struct c2lean_anon_21 _EC_WTLS_8 = { { 406, 0, 15, 1 }, {
    0, 255, 255, 255, 255, 255, 255, 255,
    255, 255, 255, 255, 255, 253, 231, 0,
    0, 0, 0, 0, 0, 0, 0, 0,
    0, 0, 0, 0, 0, 0, 0, 0,
    0, 0, 0, 0, 0, 0, 0, 0,
    0, 0, 0, 0, 3, 0, 0, 0,
    0, 0, 0, 0, 0, 0, 0, 0,
    0, 0, 0, 1, 0, 0, 0, 0,
    0, 0, 0, 0, 0, 0, 0, 0,
    0, 0, 2, 1, 0, 0, 0, 0,
    0, 0, 1, 236, 234, 85, 26, 216,
    55, 233
  } };

c_struct c2lean_anon_22 {
  EC_CURVE_DATA h;
  unsigned char data[126];
};

c_global static const struct c2lean_anon_22 _EC_WTLS_9 = { { 406, 0, 21, 1 }, {
    0, 255, 255, 255, 255, 255, 255, 255,
    255, 255, 255, 255, 255, 255, 255, 255,
    255, 255, 252, 128, 143, 0, 0, 0,
    0, 0, 0, 0, 0, 0, 0, 0,
    0, 0, 0, 0, 0, 0, 0, 0,
    0, 0, 0, 0, 0, 0, 0, 0,
    0, 0, 0, 0, 0, 0, 0, 0,
    0, 0, 0, 0, 0, 0, 3, 0,
    0, 0, 0, 0, 0, 0, 0, 0,
    0, 0, 0, 0, 0, 0, 0, 0,
    0, 0, 0, 1, 0, 0, 0, 0,
    0, 0, 0, 0, 0, 0, 0, 0,
    0, 0, 0, 0, 0, 0, 0, 0,
    2, 1, 0, 0, 0, 0, 0, 0,
    0, 0, 0, 1, 205, 201, 138, 224,
    226, 222, 87, 74, 191, 51
  } };

c_struct c2lean_anon_23 {
  EC_CURVE_DATA h;
  unsigned char data[168];
};

c_global static const struct c2lean_anon_23 _EC_WTLS_12 = { { 406, 0, 28, 1 }, {
    255, 255, 255, 255, 255, 255, 255, 255,
    255, 255, 255, 255, 255, 255, 255, 255,
    0, 0, 0, 0, 0, 0, 0, 0,
    0, 0, 0, 1, 255, 255, 255, 255,
    255, 255, 255, 255, 255, 255, 255, 255,
    255, 255, 255, 254, 255, 255, 255, 255,
    255, 255, 255, 255, 255, 255, 255, 254,
    180, 5, 10, 133, 12, 4, 179, 171,
    245, 65, 50, 86, 80, 68, 176, 183,
    215, 191, 216, 186, 39, 11, 57, 67,
    35, 85, 255, 180, 183, 14, 12, 189,
    107, 180, 191, 127, 50, 19, 144, 185,
    74, 3, 193, 211, 86, 194, 17, 34,
    52, 50, 128, 214, 17, 92, 29, 33,
    189, 55, 99, 136, 181, 247, 35, 251,
    76, 34, 223, 230, 205, 67, 117, 160,
    90, 7, 71, 100, 68, 213, 129, 153,
    133, 0, 126, 52, 255, 255, 255, 255,
    255, 255, 255, 255, 255, 255, 255, 255,
    255, 255, 22, 162, 224, 184, 240, 62,
    19, 221, 41, 69, 92, 92, 42, 61
  } };

c_struct c2lean_anon_24 {
  EC_CURVE_DATA h;
  unsigned char data[110];
};

c_global static const struct c2lean_anon_24 _EC_SECG_CHAR2_113R1 = { { 407, 20, 15, 2 }, {
    16, 231, 35, 171, 20, 214, 150, 230,
    118, 135, 86, 21, 23, 86, 254, 191,
    143, 203, 73, 169, 2, 0, 0, 0,
    0, 0, 0, 0, 0, 0, 0, 0,
    0, 2, 1, 0, 48, 136, 37, 12,
    166, 231, 199, 254, 100, 156, 232, 88,
    32, 247, 0, 232, 190, 228, 211, 226,
    38, 7, 68, 24, 139, 224, 233, 199,
    35, 0, 157, 115, 97, 111, 53, 244,
    171, 20, 7, 215, 53, 98, 193, 15,
    0, 165, 40, 48, 39, 121, 88, 238,
    132, 209, 49, 94, 211, 24, 134, 1,
    0, 0, 0, 0, 0, 0, 0, 217,
    204, 236, 138, 57, 229, 111
  } };

c_struct c2lean_anon_25 {
  EC_CURVE_DATA h;
  unsigned char data[110];
};

c_global static const struct c2lean_anon_25 _EC_SECG_CHAR2_113R2 = { { 407, 20, 15, 2 }, {
    16, 192, 251, 21, 118, 8, 96, 222,
    241, 238, 244, 214, 150, 230, 118, 135,
    86, 21, 23, 93, 2, 0, 0, 0,
    0, 0, 0, 0, 0, 0, 0, 0,
    0, 2, 1, 0, 104, 153, 24, 219,
    236, 126, 90, 13, 214, 223, 192, 170,
    85, 199, 0, 149, 233, 169, 236, 155,
    41, 123, 212, 191, 54, 224, 89, 24,
    79, 1, 165, 122, 106, 123, 38, 202,
    94, 245, 47, 205, 184, 22, 71, 151,
    0, 179, 173, 201, 78, 209, 254, 103,
    76, 6, 230, 149, 186, 186, 29, 1,
    0, 0, 0, 0, 0, 0, 1, 8,
    120, 155, 36, 150, 175, 147
  } };

c_struct c2lean_anon_26 {
  EC_CURVE_DATA h;
  unsigned char data[122];
};

c_global static const struct c2lean_anon_26 _EC_SECG_CHAR2_131R1 = { { 407, 20, 17, 2 }, {
    77, 105, 110, 103, 104, 117, 97, 81,
    117, 152, 91, 211, 173, 186, 218, 33,
    180, 58, 151, 226, 8, 0, 0, 0,
    0, 0, 0, 0, 0, 0, 0, 0,
    0, 0, 0, 1, 13, 7, 161, 27,
    9, 167, 107, 86, 33, 68, 65, 143,
    243, 255, 140, 37, 112, 184, 2, 23,
    192, 86, 16, 136, 75, 99, 185, 198,
    199, 41, 22, 120, 249, 211, 65, 0,
    129, 186, 249, 31, 223, 152, 51, 196,
    15, 156, 24, 19, 67, 99, 131, 153,
    7, 140, 110, 126, 163, 140, 0, 31,
    115, 200, 19, 75, 27, 78, 249, 225,
    80, 4, 0, 0, 0, 0, 0, 0,
    0, 2, 49, 35, 149, 58, 148, 100,
    181, 77
  } };

c_struct c2lean_anon_27 {
  EC_CURVE_DATA h;
  unsigned char data[122];
};

c_global static const struct c2lean_anon_27 _EC_SECG_CHAR2_131R2 = { { 407, 20, 17, 2 }, {
    152, 91, 211, 173, 186, 212, 214, 150,
    230, 118, 135, 86, 21, 23, 90, 33,
    180, 58, 151, 227, 8, 0, 0, 0,
    0, 0, 0, 0, 0, 0, 0, 0,
    0, 0, 0, 1, 13, 3, 229, 168,
    137, 25, 215, 202, 252, 191, 65, 95,
    7, 194, 23, 101, 115, 178, 4, 184,
    38, 106, 70, 197, 86, 87, 172, 115,
    76, 227, 143, 1, 143, 33, 146, 3,
    86, 220, 216, 242, 249, 80, 49, 173,
    101, 45, 35, 149, 27, 179, 102, 168,
    6, 72, 240, 109, 134, 121, 64, 165,
    54, 109, 158, 38, 93, 233, 235, 36,
    15, 4, 0, 0, 0, 0, 0, 0,
    0, 1, 105, 84, 162, 51, 4, 155,
    169, 143
  } };

c_struct c2lean_anon_28 {
  EC_CURVE_DATA h;
  unsigned char data[126];
};

c_global static const struct c2lean_anon_28 _EC_NIST_CHAR2_163K = { { 407, 0, 21, 2 }, {
    8, 0, 0, 0, 0, 0, 0, 0,
    0, 0, 0, 0, 0, 0, 0, 0,
    0, 0, 0, 0, 201, 0, 0, 0,
    0, 0, 0, 0, 0, 0, 0, 0,
    0, 0, 0, 0, 0, 0, 0, 0,
    0, 1, 0, 0, 0, 0, 0, 0,
    0, 0, 0, 0, 0, 0, 0, 0,
    0, 0, 0, 0, 0, 0, 1, 2,
    254, 19, 192, 83, 123, 188, 17, 172,
    170, 7, 215, 147, 222, 78, 109, 94,
    92, 148, 238, 232, 2, 137, 7, 15,
    176, 93, 56, 255, 88, 50, 31, 46,
    128, 5, 54, 213, 56, 204, 218, 163,
    217, 4, 0, 0, 0, 0, 0, 0,
    0, 0, 0, 2, 1, 8, 162, 224,
    204, 13, 153, 248, 165, 239
  } };

c_struct c2lean_anon_29 {
  EC_CURVE_DATA h;
  unsigned char data[126];
};

c_global static const struct c2lean_anon_29 _EC_SECG_CHAR2_163R1 = { { 407, 0, 21, 2 }, {
    8, 0, 0, 0, 0, 0, 0, 0,
    0, 0, 0, 0, 0, 0, 0, 0,
    0, 0, 0, 0, 201, 7, 182, 136,
    44, 170, 239, 168, 79, 149, 84, 255,
    132, 40, 189, 136, 226, 70, 210, 120,
    42, 226, 7, 19, 97, 45, 205, 220,
    180, 10, 171, 148, 107, 218, 41, 202,
    145, 247, 58, 249, 88, 175, 217, 3,
    105, 151, 150, 151, 171, 67, 137, 119,
    137, 86, 103, 137, 86, 127, 120, 122,
    120, 118, 166, 84, 0, 67, 94, 219,
    66, 239, 175, 178, 152, 157, 81, 254,
    252, 227, 200, 9, 136, 244, 31, 248,
    131, 3, 255, 255, 255, 255, 255, 255,
    255, 255, 255, 255, 72, 170, 182, 137,
    194, 156, 167, 16, 39, 155
  } };

c_struct c2lean_anon_30 {
  EC_CURVE_DATA h;
  unsigned char data[126];
};

c_global static const struct c2lean_anon_30 _EC_NIST_CHAR2_163B = { { 407, 0, 21, 2 }, {
    8, 0, 0, 0, 0, 0, 0, 0,
    0, 0, 0, 0, 0, 0, 0, 0,
    0, 0, 0, 0, 201, 0, 0, 0,
    0, 0, 0, 0, 0, 0, 0, 0,
    0, 0, 0, 0, 0, 0, 0, 0,
    0, 1, 2, 10, 96, 25, 7, 184,
    201, 83, 202, 20, 129, 235, 16, 81,
    47, 120, 116, 74, 50, 5, 253, 3,
    240, 235, 161, 98, 134, 162, 213, 126,
    160, 153, 17, 104, 212, 153, 70, 55,
    232, 52, 62, 54, 0, 213, 31, 188,
    108, 113, 160, 9, 79, 162, 205, 213,
    69, 177, 28, 92, 12, 121, 115, 36,
    241, 4, 0, 0, 0, 0, 0, 0,
    0, 0, 0, 2, 146, 254, 119, 231,
    12, 18, 164, 35, 76, 51
  } };

c_struct c2lean_anon_31 {
  EC_CURVE_DATA h;
  unsigned char data[170];
};

c_global static const struct c2lean_anon_31 _EC_SECG_CHAR2_193R1 = { { 407, 20, 25, 2 }, {
    16, 63, 174, 199, 77, 105, 110, 103,
    104, 117, 97, 81, 117, 119, 127, 197,
    177, 145, 239, 48, 2, 0, 0, 0,
    0, 0, 0, 0, 0, 0, 0, 0,
    0, 0, 0, 0, 0, 0, 0, 0,
    0, 0, 0, 128, 1, 0, 23, 133,
    143, 235, 122, 152, 151, 81, 105, 225,
    113, 247, 123, 64, 135, 222, 9, 138,
    200, 169, 17, 223, 123, 1, 0, 253,
    251, 73, 191, 230, 195, 168, 159, 172,
    173, 170, 122, 30, 91, 188, 124, 193,
    194, 229, 216, 49, 71, 136, 20, 1,
    244, 129, 188, 95, 15, 248, 74, 116,
    173, 108, 223, 111, 222, 244, 191, 97,
    121, 98, 83, 114, 216, 192, 197, 225,
    0, 37, 227, 153, 242, 144, 55, 18,
    204, 243, 234, 158, 58, 26, 209, 127,
    176, 179, 32, 27, 106, 247, 206, 27,
    5, 1, 0, 0, 0, 0, 0, 0,
    0, 0, 0, 0, 0, 0, 199, 243,
    74, 119, 143, 68, 58, 204, 146, 14,
    186, 73
  } };

c_struct c2lean_anon_32 {
  EC_CURVE_DATA h;
  unsigned char data[170];
};

c_global static const struct c2lean_anon_32 _EC_SECG_CHAR2_193R2 = { { 407, 20, 25, 2 }, {
    16, 183, 180, 214, 150, 230, 118, 135,
    86, 21, 23, 81, 55, 200, 161, 111,
    208, 218, 34, 17, 2, 0, 0, 0,
    0, 0, 0, 0, 0, 0, 0, 0,
    0, 0, 0, 0, 0, 0, 0, 0,
    0, 0, 0, 128, 1, 1, 99, 243,
    90, 81, 55, 194, 206, 62, 166, 237,
    134, 103, 25, 11, 11, 196, 62, 205,
    105, 151, 119, 2, 112, 155, 0, 201,
    187, 158, 137, 39, 212, 214, 76, 55,
    126, 42, 178, 133, 106, 91, 22, 227,
    239, 183, 246, 29, 67, 22, 174, 0,
    217, 182, 125, 25, 46, 3, 103, 200,
    3, 243, 158, 26, 126, 130, 202, 20,
    166, 81, 53, 10, 174, 97, 126, 143,
    1, 206, 148, 51, 86, 7, 195, 4,
    172, 41, 231, 222, 251, 217, 202, 1,
    245, 150, 249, 39, 34, 76, 222, 207,
    108, 1, 0, 0, 0, 0, 0, 0,
    0, 0, 0, 0, 0, 1, 90, 171,
    86, 27, 0, 84, 19, 204, 212, 238,
    153, 213
  } };

c_struct c2lean_anon_33 {
  EC_CURVE_DATA h;
  unsigned char data[180];
};

c_global static const struct c2lean_anon_33 _EC_NIST_CHAR2_233K = { { 407, 0, 30, 4 }, {
    2, 0, 0, 0, 0, 0, 0, 0,
    0, 0, 0, 0, 0, 0, 0, 0,
    0, 0, 0, 0, 4, 0, 0, 0,
    0, 0, 0, 0, 0, 1, 0, 0,
    0, 0, 0, 0, 0, 0, 0, 0,
    0, 0, 0, 0, 0, 0, 0, 0,
    0, 0, 0, 0, 0, 0, 0, 0,
    0, 0, 0, 0, 0, 0, 0, 0,
    0, 0, 0, 0, 0, 0, 0, 0,
    0, 0, 0, 0, 0, 0, 0, 0,
    0, 0, 0, 0, 0, 0, 0, 0,
    0, 1, 1, 114, 50, 186, 133, 58,
    126, 115, 26, 241, 41, 242, 47, 244,
    20, 149, 99, 164, 25, 194, 107, 245,
    10, 76, 157, 110, 239, 173, 97, 38,
    1, 219, 83, 125, 236, 232, 25, 183,
    247, 15, 85, 90, 103, 196, 39, 168,
    205, 155, 241, 138, 235, 155, 86, 224,
    193, 16, 86, 250, 230, 163, 0, 128,
    0, 0, 0, 0, 0, 0, 0, 0,
    0, 0, 0, 0, 0, 6, 157, 91,
    185, 21, 188, 212, 110, 251, 26, 213,
    241, 115, 171, 223
  } };

c_struct c2lean_anon_34 {
  EC_CURVE_DATA h;
  unsigned char data[200];
};

c_global static const struct c2lean_anon_34 _EC_NIST_CHAR2_233B = { { 407, 20, 30, 2 }, {
    116, 213, 159, 240, 127, 107, 65, 61,
    14, 161, 75, 52, 75, 32, 162, 219,
    4, 155, 80, 195, 2, 0, 0, 0,
    0, 0, 0, 0, 0, 0, 0, 0,
    0, 0, 0, 0, 0, 0, 0, 0,
    4, 0, 0, 0, 0, 0, 0, 0,
    0, 1, 0, 0, 0, 0, 0, 0,
    0, 0, 0, 0, 0, 0, 0, 0,
    0, 0, 0, 0, 0, 0, 0, 0,
    0, 0, 0, 0, 0, 0, 0, 1,
    0, 102, 100, 126, 222, 108, 51, 44,
    127, 140, 9, 35, 187, 88, 33, 59,
    51, 59, 32, 233, 206, 66, 129, 254,
    17, 95, 125, 143, 144, 173, 0, 250,
    201, 223, 203, 172, 131, 19, 187, 33,
    57, 241, 187, 117, 95, 239, 101, 188,
    57, 31, 139, 54, 248, 248, 235, 115,
    113, 253, 85, 139, 1, 0, 106, 8,
    164, 25, 3, 53, 6, 120, 229, 133,
    40, 190, 191, 138, 11, 239, 248, 103,
    167, 202, 54, 113, 111, 126, 1, 248,
    16, 82, 1, 0, 0, 0, 0, 0,
    0, 0, 0, 0, 0, 0, 0, 0,
    0, 19, 233, 116, 231, 47, 138, 105,
    34, 3, 29, 38, 3, 207, 224, 215
  } };

c_struct c2lean_anon_35 {
  EC_CURVE_DATA h;
  unsigned char data[180];
};

c_global static const struct c2lean_anon_35 _EC_SECG_CHAR2_239K1 = { { 407, 0, 30, 4 }, {
    128, 0, 0, 0, 0, 0, 0, 0,
    0, 0, 64, 0, 0, 0, 0, 0,
    0, 0, 0, 0, 0, 0, 0, 0,
    0, 0, 0, 0, 0, 1, 0, 0,
    0, 0, 0, 0, 0, 0, 0, 0,
    0, 0, 0, 0, 0, 0, 0, 0,
    0, 0, 0, 0, 0, 0, 0, 0,
    0, 0, 0, 0, 0, 0, 0, 0,
    0, 0, 0, 0, 0, 0, 0, 0,
    0, 0, 0, 0, 0, 0, 0, 0,
    0, 0, 0, 0, 0, 0, 0, 0,
    0, 1, 41, 160, 182, 168, 135, 169,
    131, 233, 115, 9, 136, 166, 135, 39,
    168, 178, 209, 38, 196, 76, 194, 204,
    123, 42, 101, 85, 25, 48, 53, 220,
    118, 49, 8, 4, 241, 46, 84, 155,
    219, 1, 28, 16, 48, 137, 231, 53,
    16, 172, 178, 117, 252, 49, 42, 93,
    198, 183, 101, 83, 240, 202, 32, 0,
    0, 0, 0, 0, 0, 0, 0, 0,
    0, 0, 0, 0, 0, 90, 121, 254,
    198, 124, 182, 233, 31, 28, 29, 168,
    0, 228, 120, 165
  } };

c_struct c2lean_anon_36 {
  EC_CURVE_DATA h;
  unsigned char data[216];
};

c_global static const struct c2lean_anon_36 _EC_NIST_CHAR2_283K = { { 407, 0, 36, 4 }, {
    8, 0, 0, 0, 0, 0, 0, 0,
    0, 0, 0, 0, 0, 0, 0, 0,
    0, 0, 0, 0, 0, 0, 0, 0,
    0, 0, 0, 0, 0, 0, 0, 0,
    0, 0, 16, 161, 0, 0, 0, 0,
    0, 0, 0, 0, 0, 0, 0, 0,
    0, 0, 0, 0, 0, 0, 0, 0,
    0, 0, 0, 0, 0, 0, 0, 0,
    0, 0, 0, 0, 0, 0, 0, 0,
    0, 0, 0, 0, 0, 0, 0, 0,
    0, 0, 0, 0, 0, 0, 0, 0,
    0, 0, 0, 0, 0, 0, 0, 0,
    0, 0, 0, 0, 0, 0, 0, 0,
    0, 0, 0, 1, 5, 3, 33, 63,
    120, 202, 68, 136, 63, 26, 59, 129,
    98, 241, 136, 229, 83, 205, 38, 95,
    35, 193, 86, 122, 22, 135, 105, 19,
    176, 194, 172, 36, 88, 73, 40, 54,
    1, 204, 218, 56, 15, 28, 158, 49,
    141, 144, 249, 93, 7, 229, 66, 111,
    232, 126, 69, 192, 232, 24, 70, 152,
    228, 89, 98, 54, 78, 52, 17, 97,
    119, 221, 34, 89, 1, 255, 255, 255,
    255, 255, 255, 255, 255, 255, 255, 255,
    255, 255, 255, 255, 255, 255, 233, 174,
    46, 208, 117, 119, 38, 93, 255, 127,
    148, 69, 30, 6, 30, 22, 60, 97
  } };

c_struct c2lean_anon_37 {
  EC_CURVE_DATA h;
  unsigned char data[236];
};

c_global static const struct c2lean_anon_37 _EC_NIST_CHAR2_283B = { { 407, 20, 36, 2 }, {
    119, 226, 176, 115, 112, 235, 15, 131,
    42, 109, 213, 182, 45, 252, 136, 205,
    6, 187, 132, 190, 8, 0, 0, 0,
    0, 0, 0, 0, 0, 0, 0, 0,
    0, 0, 0, 0, 0, 0, 0, 0,
    0, 0, 0, 0, 0, 0, 0, 0,
    0, 0, 0, 0, 0, 0, 16, 161,
    0, 0, 0, 0, 0, 0, 0, 0,
    0, 0, 0, 0, 0, 0, 0, 0,
    0, 0, 0, 0, 0, 0, 0, 0,
    0, 0, 0, 0, 0, 0, 0, 0,
    0, 0, 0, 1, 2, 123, 104, 10,
    200, 184, 89, 109, 165, 164, 175, 138,
    25, 160, 48, 63, 202, 151, 253, 118,
    69, 48, 159, 162, 165, 129, 72, 90,
    246, 38, 62, 49, 59, 121, 162, 245,
    5, 249, 57, 37, 141, 183, 221, 144,
    225, 147, 79, 140, 112, 176, 223, 236,
    46, 237, 37, 184, 85, 126, 172, 156,
    128, 226, 225, 152, 248, 205, 190, 205,
    134, 177, 32, 83, 3, 103, 104, 84,
    254, 36, 20, 28, 185, 143, 230, 212,
    178, 13, 2, 180, 81, 111, 247, 2,
    53, 14, 221, 176, 130, 103, 121, 200,
    19, 240, 223, 69, 190, 129, 18, 244,
    3, 255, 255, 255, 255, 255, 255, 255,
    255, 255, 255, 255, 255, 255, 255, 255,
    255, 255, 239, 144, 57, 150, 96, 252,
    147, 138, 144, 22, 91, 4, 42, 124,
    239, 173, 179, 7
  } };

c_struct c2lean_anon_38 {
  EC_CURVE_DATA h;
  unsigned char data[312];
};

c_global static const struct c2lean_anon_38 _EC_NIST_CHAR2_409K = { { 407, 0, 52, 4 }, {
    2, 0, 0, 0, 0, 0, 0, 0,
    0, 0, 0, 0, 0, 0, 0, 0,
    0, 0, 0, 0, 0, 0, 0, 0,
    0, 0, 0, 0, 0, 0, 0, 0,
    0, 0, 0, 0, 0, 0, 0, 0,
    0, 128, 0, 0, 0, 0, 0, 0,
    0, 0, 0, 1, 0, 0, 0, 0,
    0, 0, 0, 0, 0, 0, 0, 0,
    0, 0, 0, 0, 0, 0, 0, 0,
    0, 0, 0, 0, 0, 0, 0, 0,
    0, 0, 0, 0, 0, 0, 0, 0,
    0, 0, 0, 0, 0, 0, 0, 0,
    0, 0, 0, 0, 0, 0, 0, 0,
    0, 0, 0, 0, 0, 0, 0, 0,
    0, 0, 0, 0, 0, 0, 0, 0,
    0, 0, 0, 0, 0, 0, 0, 0,
    0, 0, 0, 0, 0, 0, 0, 0,
    0, 0, 0, 0, 0, 0, 0, 0,
    0, 0, 0, 0, 0, 0, 0, 0,
    0, 0, 0, 1, 0, 96, 240, 95,
    101, 143, 73, 193, 173, 58, 177, 137,
    15, 113, 132, 33, 14, 253, 9, 135,
    227, 7, 200, 76, 39, 172, 207, 184,
    249, 246, 124, 194, 196, 96, 24, 158,
    181, 170, 170, 98, 238, 34, 46, 177,
    179, 85, 64, 207, 233, 2, 55, 70,
    1, 227, 105, 5, 11, 124, 78, 66,
    172, 186, 29, 172, 191, 4, 41, 156,
    52, 96, 120, 47, 145, 142, 164, 39,
    230, 50, 81, 101, 233, 234, 16, 227,
    218, 95, 108, 66, 233, 197, 82, 21,
    170, 156, 162, 122, 88, 99, 236, 72,
    216, 224, 40, 107, 0, 127, 255, 255,
    255, 255, 255, 255, 255, 255, 255, 255,
    255, 255, 255, 255, 255, 255, 255, 255,
    255, 255, 255, 255, 255, 255, 254, 95,
    131, 178, 212, 234, 32, 64, 14, 196,
    85, 125, 94, 211, 227, 231, 202, 91,
    75, 92, 131, 184, 224, 30, 95, 207
  } };

c_struct c2lean_anon_39 {
  EC_CURVE_DATA h;
  unsigned char data[332];
};

c_global static const struct c2lean_anon_39 _EC_NIST_CHAR2_409B = { { 407, 20, 52, 2 }, {
    64, 153, 181, 164, 87, 249, 214, 159,
    121, 33, 61, 9, 76, 75, 205, 77,
    66, 98, 33, 11, 2, 0, 0, 0,
    0, 0, 0, 0, 0, 0, 0, 0,
    0, 0, 0, 0, 0, 0, 0, 0,
    0, 0, 0, 0, 0, 0, 0, 0,
    0, 0, 0, 0, 0, 0, 0, 0,
    0, 0, 0, 0, 0, 128, 0, 0,
    0, 0, 0, 0, 0, 0, 0, 1,
    0, 0, 0, 0, 0, 0, 0, 0,
    0, 0, 0, 0, 0, 0, 0, 0,
    0, 0, 0, 0, 0, 0, 0, 0,
    0, 0, 0, 0, 0, 0, 0, 0,
    0, 0, 0, 0, 0, 0, 0, 0,
    0, 0, 0, 0, 0, 0, 0, 0,
    0, 0, 0, 1, 0, 33, 165, 194,
    200, 238, 159, 235, 92, 75, 154, 117,
    59, 123, 71, 107, 127, 214, 66, 46,
    241, 243, 221, 103, 71, 97, 250, 153,
    214, 172, 39, 200, 169, 161, 151, 178,
    114, 130, 47, 108, 213, 122, 85, 170,
    79, 80, 174, 49, 123, 19, 84, 95,
    1, 93, 72, 96, 208, 136, 221, 179,
    73, 107, 12, 96, 100, 117, 98, 96,
    68, 28, 222, 74, 241, 119, 29, 77,
    176, 31, 254, 91, 52, 229, 151, 3,
    220, 37, 90, 134, 138, 17, 128, 81,
    86, 3, 174, 171, 96, 121, 78, 84,
    187, 121, 150, 167, 0, 97, 177, 207,
    171, 107, 229, 243, 43, 191, 167, 131,
    36, 237, 16, 106, 118, 54, 185, 197,
    167, 189, 25, 141, 1, 88, 170, 79,
    84, 136, 208, 143, 56, 81, 79, 31,
    223, 75, 79, 64, 210, 24, 27, 54,
    129, 195, 100, 186, 2, 115, 199, 6,
    1, 0, 0, 0, 0, 0, 0, 0,
    0, 0, 0, 0, 0, 0, 0, 0,
    0, 0, 0, 0, 0, 0, 0, 0,
    0, 0, 1, 226, 170, 214, 166, 18,
    243, 51, 7, 190, 95, 164, 124, 60,
    158, 5, 47, 131, 129, 100, 205, 55,
    217, 162, 17, 115
  } };

c_struct c2lean_anon_40 {
  EC_CURVE_DATA h;
  unsigned char data[432];
};

c_global static const struct c2lean_anon_40 _EC_NIST_CHAR2_571K = { { 407, 0, 72, 4 }, {
    8, 0, 0, 0, 0, 0, 0, 0,
    0, 0, 0, 0, 0, 0, 0, 0,
    0, 0, 0, 0, 0, 0, 0, 0,
    0, 0, 0, 0, 0, 0, 0, 0,
    0, 0, 0, 0, 0, 0, 0, 0,
    0, 0, 0, 0, 0, 0, 0, 0,
    0, 0, 0, 0, 0, 0, 0, 0,
    0, 0, 0, 0, 0, 0, 0, 0,
    0, 0, 0, 0, 0, 0, 4, 37,
    0, 0, 0, 0, 0, 0, 0, 0,
    0, 0, 0, 0, 0, 0, 0, 0,
    0, 0, 0, 0, 0, 0, 0, 0,
    0, 0, 0, 0, 0, 0, 0, 0,
    0, 0, 0, 0, 0, 0, 0, 0,
    0, 0, 0, 0, 0, 0, 0, 0,
    0, 0, 0, 0, 0, 0, 0, 0,
    0, 0, 0, 0, 0, 0, 0, 0,
    0, 0, 0, 0, 0, 0, 0, 0,
    0, 0, 0, 0, 0, 0, 0, 0,
    0, 0, 0, 0, 0, 0, 0, 0,
    0, 0, 0, 0, 0, 0, 0, 0,
    0, 0, 0, 0, 0, 0, 0, 0,
    0, 0, 0, 0, 0, 0, 0, 0,
    0, 0, 0, 0, 0, 0, 0, 0,
    0, 0, 0, 0, 0, 0, 0, 0,
    0, 0, 0, 0, 0, 0, 0, 0,
    0, 0, 0, 0, 0, 0, 0, 1,
    2, 110, 183, 168, 89, 146, 63, 188,
    130, 24, 150, 49, 248, 16, 63, 228,
    172, 156, 162, 151, 0, 18, 213, 212,
    96, 36, 128, 72, 1, 132, 28, 164,
    67, 112, 149, 132, 147, 178, 5, 230,
    71, 218, 48, 77, 180, 206, 176, 140,
    187, 209, 186, 57, 73, 71, 118, 251,
    152, 139, 71, 23, 77, 202, 136, 199,
    226, 148, 82, 131, 160, 28, 137, 114,
    3, 73, 220, 128, 127, 79, 191, 55,
    79, 74, 234, 222, 59, 202, 149, 49,
    77, 213, 140, 236, 159, 48, 122, 84,
    255, 198, 30, 252, 0, 109, 138, 44,
    157, 73, 121, 192, 172, 68, 174, 167,
    79, 190, 187, 185, 247, 114, 174, 220,
    182, 32, 176, 26, 123, 167, 175, 27,
    50, 4, 48, 200, 89, 25, 132, 246,
    1, 205, 76, 20, 62, 241, 199, 163,
    2, 0, 0, 0, 0, 0, 0, 0,
    0, 0, 0, 0, 0, 0, 0, 0,
    0, 0, 0, 0, 0, 0, 0, 0,
    0, 0, 0, 0, 0, 0, 0, 0,
    0, 0, 0, 0, 19, 24, 80, 225,
    241, 154, 99, 228, 179, 145, 168, 219,
    145, 127, 65, 56, 182, 48, 216, 75,
    229, 214, 57, 56, 30, 145, 222, 180,
    92, 254, 119, 143, 99, 124, 16, 1
  } };

c_struct c2lean_anon_41 {
  EC_CURVE_DATA h;
  unsigned char data[452];
};

c_global static const struct c2lean_anon_41 _EC_NIST_CHAR2_571B = { { 407, 20, 72, 2 }, {
    42, 160, 88, 247, 58, 14, 51, 171,
    72, 107, 15, 97, 4, 16, 197, 58,
    127, 19, 35, 16, 8, 0, 0, 0,
    0, 0, 0, 0, 0, 0, 0, 0,
    0, 0, 0, 0, 0, 0, 0, 0,
    0, 0, 0, 0, 0, 0, 0, 0,
    0, 0, 0, 0, 0, 0, 0, 0,
    0, 0, 0, 0, 0, 0, 0, 0,
    0, 0, 0, 0, 0, 0, 0, 0,
    0, 0, 0, 0, 0, 0, 0, 0,
    0, 0, 0, 0, 0, 0, 0, 0,
    0, 0, 4, 37, 0, 0, 0, 0,
    0, 0, 0, 0, 0, 0, 0, 0,
    0, 0, 0, 0, 0, 0, 0, 0,
    0, 0, 0, 0, 0, 0, 0, 0,
    0, 0, 0, 0, 0, 0, 0, 0,
    0, 0, 0, 0, 0, 0, 0, 0,
    0, 0, 0, 0, 0, 0, 0, 0,
    0, 0, 0, 0, 0, 0, 0, 0,
    0, 0, 0, 0, 0, 0, 0, 0,
    0, 0, 0, 1, 2, 244, 14, 126,
    34, 33, 242, 149, 222, 41, 113, 23,
    183, 243, 214, 47, 92, 106, 151, 255,
    203, 140, 239, 241, 205, 107, 168, 206,
    74, 154, 24, 173, 132, 255, 171, 189,
    142, 250, 89, 51, 43, 231, 173, 103,
    86, 166, 110, 41, 74, 253, 24, 90,
    120, 255, 18, 170, 82, 14, 77, 231,
    57, 186, 202, 12, 127, 254, 255, 127,
    41, 85, 114, 122, 3, 3, 0, 29,
    52, 184, 86, 41, 108, 22, 192, 212,
    13, 60, 215, 117, 10, 147, 209, 210,
    149, 95, 168, 10, 165, 244, 15, 200,
    219, 123, 42, 189, 189, 229, 57, 80,
    244, 192, 210, 147, 205, 215, 17, 163,
    91, 103, 251, 20, 153, 174, 96, 3,
    134, 20, 241, 57, 74, 191, 163, 180,
    200, 80, 217, 39, 225, 231, 118, 156,
    142, 236, 45, 25, 3, 123, 242, 115,
    66, 218, 99, 155, 109, 204, 255, 254,
    183, 61, 105, 215, 140, 108, 39, 166,
    0, 156, 187, 202, 25, 128, 248, 83,
    57, 33, 232, 166, 132, 66, 62, 67,
    186, 176, 138, 87, 98, 145, 175, 143,
    70, 27, 178, 168, 179, 83, 29, 47,
    4, 133, 193, 155, 22, 226, 241, 81,
    110, 35, 221, 60, 26, 72, 39, 175,
    27, 138, 193, 91, 3, 255, 255, 255,
    255, 255, 255, 255, 255, 255, 255, 255,
    255, 255, 255, 255, 255, 255, 255, 255,
    255, 255, 255, 255, 255, 255, 255, 255,
    255, 255, 255, 255, 255, 255, 255, 255,
    230, 97, 206, 24, 255, 85, 152, 115,
    8, 5, 155, 24, 104, 35, 133, 30,
    199, 221, 156, 161, 22, 29, 233, 61,
    81, 116, 214, 110, 131, 130, 233, 187,
    47, 232, 78, 71
  } };

c_struct c2lean_anon_42 {
  EC_CURVE_DATA h;
  unsigned char data[146];
};

c_global static const struct c2lean_anon_42 _EC_X9_62_CHAR2_163V1 = { { 407, 20, 21, 2 }, {
    210, 192, 251, 21, 118, 8, 96, 222,
    241, 238, 244, 214, 150, 230, 118, 135,
    86, 21, 23, 84, 8, 0, 0, 0,
    0, 0, 0, 0, 0, 0, 0, 0,
    0, 0, 0, 0, 0, 0, 0, 1,
    7, 7, 37, 70, 181, 67, 82, 52,
    164, 34, 224, 120, 150, 117, 244, 50,
    200, 148, 53, 222, 82, 66, 0, 201,
    81, 125, 6, 213, 36, 13, 60, 255,
    56, 199, 75, 32, 182, 205, 77, 111,
    157, 212, 217, 7, 175, 105, 152, 149,
    70, 16, 61, 121, 50, 159, 204, 61,
    116, 136, 15, 51, 187, 232, 3, 203,
    1, 236, 35, 33, 27, 89, 102, 173,
    234, 29, 63, 135, 247, 234, 88, 72,
    174, 240, 183, 202, 159, 4, 0, 0,
    0, 0, 0, 0, 0, 0, 0, 1,
    230, 15, 200, 130, 28, 199, 77, 174,
    175, 193
  } };

c_struct c2lean_anon_43 {
  EC_CURVE_DATA h;
  unsigned char data[146];
};

c_global static const struct c2lean_anon_43 _EC_X9_62_CHAR2_163V2 = { { 407, 20, 21, 2 }, {
    83, 129, 76, 5, 13, 68, 214, 150,
    230, 118, 135, 86, 21, 23, 88, 12,
    164, 226, 159, 253, 8, 0, 0, 0,
    0, 0, 0, 0, 0, 0, 0, 0,
    0, 0, 0, 0, 0, 0, 0, 1,
    7, 1, 8, 179, 158, 119, 196, 177,
    8, 190, 217, 129, 237, 14, 137, 14,
    17, 124, 81, 28, 240, 114, 6, 103,
    172, 235, 56, 175, 78, 72, 140, 64,
    116, 51, 255, 174, 79, 28, 129, 22,
    56, 223, 32, 0, 36, 38, 110, 78,
    181, 16, 109, 10, 150, 77, 146, 196,
    134, 14, 38, 113, 219, 155, 108, 197,
    7, 159, 104, 77, 223, 102, 132, 197,
    205, 37, 139, 56, 144, 2, 27, 35,
    134, 223, 209, 159, 197, 3, 255, 255,
    255, 255, 255, 255, 255, 255, 255, 253,
    246, 77, 225, 21, 26, 219, 183, 143,
    16, 167
  } };

c_struct c2lean_anon_44 {
  EC_CURVE_DATA h;
  unsigned char data[146];
};

c_global static const struct c2lean_anon_44 _EC_X9_62_CHAR2_163V3 = { { 407, 20, 21, 2 }, {
    80, 203, 241, 217, 92, 169, 77, 105,
    110, 103, 104, 117, 97, 81, 117, 241,
    106, 54, 163, 184, 8, 0, 0, 0,
    0, 0, 0, 0, 0, 0, 0, 0,
    0, 0, 0, 0, 0, 0, 0, 1,
    7, 7, 165, 38, 198, 61, 62, 37,
    162, 86, 160, 7, 105, 159, 84, 71,
    227, 42, 228, 86, 181, 14, 3, 247,
    6, 23, 152, 235, 153, 226, 56, 253,
    111, 27, 249, 91, 72, 254, 235, 72,
    84, 37, 43, 2, 249, 248, 123, 124,
    87, 77, 11, 222, 207, 138, 34, 230,
    82, 71, 117, 249, 140, 222, 189, 203,
    5, 185, 53, 89, 12, 21, 94, 23,
    234, 72, 235, 63, 243, 113, 139, 137,
    61, 245, 154, 5, 208, 3, 255, 255,
    255, 255, 255, 255, 255, 255, 255, 254,
    26, 238, 20, 15, 17, 10, 255, 150,
    19, 9
  } };

c_struct c2lean_anon_45 {
  EC_CURVE_DATA h;
  unsigned char data[138];
};

c_global static const struct c2lean_anon_45 _EC_X9_62_CHAR2_176V1 = { { 407, 0, 23, 65390 }, {
    1, 0, 0, 0, 0, 0, 0, 0,
    0, 0, 0, 0, 0, 0, 0, 0,
    0, 8, 0, 0, 0, 0, 7, 0,
    228, 230, 219, 41, 149, 6, 92, 64,
    125, 157, 57, 184, 208, 150, 123, 150,
    112, 75, 168, 233, 201, 11, 0, 93,
    218, 71, 10, 190, 100, 20, 222, 142,
    193, 51, 174, 40, 233, 187, 215, 252,
    236, 10, 224, 255, 242, 0, 141, 22,
    194, 134, 103, 152, 182, 0, 249, 240,
    139, 180, 168, 232, 96, 243, 41, 140,
    224, 74, 87, 152, 0, 111, 164, 83,
    156, 45, 173, 221, 214, 186, 181, 22,
    125, 97, 180, 54, 225, 217, 43, 177,
    106, 86, 44, 0, 0, 1, 0, 146,
    83, 115, 151, 236, 164, 246, 20, 87,
    153, 214, 43, 10, 25, 206, 6, 254,
    38, 173
  } };

c_struct c2lean_anon_46 {
  EC_CURVE_DATA h;
  unsigned char data[164];
};

c_global static const struct c2lean_anon_46 _EC_X9_62_CHAR2_191V1 = { { 407, 20, 24, 2 }, {
    78, 19, 202, 84, 39, 68, 214, 150,
    230, 118, 135, 86, 21, 23, 85, 47,
    39, 154, 140, 132, 128, 0, 0, 0,
    0, 0, 0, 0, 0, 0, 0, 0,
    0, 0, 0, 0, 0, 0, 0, 0,
    0, 0, 2, 1, 40, 102, 83, 123,
    103, 103, 82, 99, 106, 104, 245, 101,
    84, 225, 38, 64, 39, 107, 100, 158,
    247, 82, 98, 103, 46, 69, 239, 87,
    31, 0, 120, 111, 103, 176, 8, 27,
    148, 149, 163, 217, 84, 98, 245, 222,
    10, 161, 133, 236, 54, 179, 218, 248,
    162, 50, 6, 249, 196, 242, 153, 215,
    178, 26, 156, 54, 145, 55, 242, 200,
    74, 225, 170, 13, 118, 91, 231, 52,
    51, 179, 249, 94, 51, 41, 50, 231,
    14, 162, 69, 202, 36, 24, 234, 14,
    249, 128, 24, 251, 64, 0, 0, 0,
    0, 0, 0, 0, 0, 0, 0, 0,
    4, 162, 14, 144, 195, 144, 103, 200,
    147, 187, 185, 165
  } };

c_struct c2lean_anon_47 {
  EC_CURVE_DATA h;
  unsigned char data[164];
};

c_global static const struct c2lean_anon_47 _EC_X9_62_CHAR2_191V2 = { { 407, 20, 24, 4 }, {
    8, 113, 239, 47, 239, 36, 214, 150,
    230, 118, 135, 86, 21, 23, 88, 190,
    224, 217, 92, 21, 128, 0, 0, 0,
    0, 0, 0, 0, 0, 0, 0, 0,
    0, 0, 0, 0, 0, 0, 0, 0,
    0, 0, 2, 1, 64, 16, 40, 119,
    77, 119, 119, 199, 183, 102, 109, 19,
    102, 234, 67, 32, 113, 39, 79, 137,
    255, 1, 231, 24, 6, 32, 4, 141,
    40, 188, 189, 3, 182, 36, 156, 153,
    24, 43, 124, 140, 209, 151, 0, 195,
    98, 196, 106, 1, 56, 9, 178, 183,
    204, 27, 40, 204, 90, 135, 146, 106,
    173, 131, 253, 40, 120, 158, 129, 226,
    201, 227, 191, 16, 23, 67, 67, 134,
    98, 109, 20, 243, 219, 240, 23, 96,
    217, 33, 58, 62, 28, 243, 122, 236,
    67, 125, 102, 138, 32, 0, 0, 0,
    0, 0, 0, 0, 0, 0, 0, 0,
    80, 80, 140, 184, 159, 101, 40, 36,
    224, 107, 129, 115
  } };

c_struct c2lean_anon_48 {
  EC_CURVE_DATA h;
  unsigned char data[164];
};

c_global static const struct c2lean_anon_48 _EC_X9_62_CHAR2_191V3 = { { 407, 20, 24, 6 }, {
    224, 83, 81, 45, 198, 132, 214, 150,
    230, 118, 135, 86, 21, 23, 80, 103,
    174, 120, 109, 31, 128, 0, 0, 0,
    0, 0, 0, 0, 0, 0, 0, 0,
    0, 0, 0, 0, 0, 0, 0, 0,
    0, 0, 2, 1, 108, 1, 7, 71,
    86, 9, 145, 34, 34, 16, 86, 145,
    28, 119, 215, 126, 119, 167, 119, 231,
    231, 231, 127, 203, 113, 254, 26, 249,
    38, 207, 132, 121, 137, 239, 239, 141,
    180, 89, 246, 99, 148, 217, 15, 50,
    173, 63, 21, 232, 55, 93, 76, 226,
    79, 222, 67, 68, 137, 222, 135, 70,
    231, 23, 134, 1, 80, 9, 230, 110,
    56, 169, 38, 221, 84, 90, 57, 23,
    97, 150, 87, 93, 152, 89, 153, 54,
    110, 106, 211, 76, 224, 167, 124, 215,
    18, 123, 6, 190, 21, 85, 85, 85,
    85, 85, 85, 85, 85, 85, 85, 85,
    97, 12, 11, 25, 104, 18, 191, 182,
    40, 138, 62, 163
  } };

c_struct c2lean_anon_49 {
  EC_CURVE_DATA h;
  unsigned char data[162];
};

c_global static const struct c2lean_anon_49 _EC_X9_62_CHAR2_208W1 = { { 407, 0, 27, 65096 }, {
    1, 0, 0, 0, 0, 0, 0, 0,
    0, 0, 0, 0, 0, 0, 0, 0,
    8, 0, 0, 0, 0, 0, 0, 0,
    0, 0, 7, 0, 0, 0, 0, 0,
    0, 0, 0, 0, 0, 0, 0, 0,
    0, 0, 0, 0, 0, 0, 0, 0,
    0, 0, 0, 0, 0, 0, 0, 200,
    97, 158, 212, 90, 98, 230, 33, 46,
    17, 96, 52, 158, 43, 250, 132, 68,
    57, 250, 252, 42, 63, 209, 99, 143,
    158, 0, 137, 253, 251, 228, 171, 225,
    147, 223, 149, 89, 236, 240, 122, 192,
    206, 120, 85, 78, 39, 132, 235, 140,
    30, 209, 165, 122, 0, 15, 85, 181,
    26, 6, 231, 142, 154, 195, 138, 3,
    95, 245, 32, 216, 176, 23, 129, 190,
    177, 166, 187, 8, 97, 125, 227, 0,
    0, 1, 1, 186, 249, 92, 151, 35,
    197, 123, 108, 33, 218, 46, 255, 45,
    94, 213, 136, 189, 213, 113, 126, 33,
    47, 157
  } };

c_struct c2lean_anon_50 {
  EC_CURVE_DATA h;
  unsigned char data[200];
};

c_global static const struct c2lean_anon_50 _EC_X9_62_CHAR2_239V1 = { { 407, 20, 30, 4 }, {
    211, 75, 154, 77, 105, 110, 103, 104,
    117, 97, 81, 117, 202, 113, 185, 32,
    191, 239, 176, 93, 128, 0, 0, 0,
    0, 0, 0, 0, 0, 0, 0, 0,
    0, 0, 0, 0, 0, 0, 0, 0,
    0, 0, 0, 0, 0, 16, 0, 0,
    0, 1, 50, 1, 8, 87, 7, 124,
    84, 49, 18, 58, 70, 184, 8, 144,
    103, 86, 245, 67, 66, 62, 141, 39,
    135, 117, 120, 18, 87, 120, 172, 118,
    121, 4, 8, 242, 238, 218, 243, 146,
    176, 18, 237, 239, 179, 57, 47, 48,
    244, 50, 124, 12, 163, 243, 31, 195,
    131, 196, 34, 170, 140, 22, 87, 146,
    112, 152, 250, 147, 46, 124, 10, 150,
    211, 253, 91, 112, 110, 247, 229, 245,
    193, 86, 225, 107, 126, 124, 134, 3,
    133, 82, 233, 29, 97, 216, 238, 80,
    119, 195, 63, 236, 246, 241, 161, 107,
    38, 141, 228, 105, 195, 199, 116, 78,
    169, 169, 113, 100, 159, 199, 169, 97,
    99, 5, 32, 0, 0, 0, 0, 0,
    0, 0, 0, 0, 0, 0, 0, 0,
    0, 15, 77, 66, 255, 225, 73, 42,
    73, 147, 241, 202, 214, 102, 228, 71
  } };

c_struct c2lean_anon_51 {
  EC_CURVE_DATA h;
  unsigned char data[200];
};

c_global static const struct c2lean_anon_51 _EC_X9_62_CHAR2_239V2 = { { 407, 20, 30, 6 }, {
    42, 166, 152, 47, 223, 164, 214, 150,
    230, 118, 135, 86, 21, 23, 93, 38,
    103, 39, 39, 125, 128, 0, 0, 0,
    0, 0, 0, 0, 0, 0, 0, 0,
    0, 0, 0, 0, 0, 0, 0, 0,
    0, 0, 0, 0, 0, 16, 0, 0,
    0, 1, 66, 48, 1, 119, 87, 167,
    103, 250, 228, 35, 152, 86, 155, 116,
    99, 37, 212, 83, 19, 175, 7, 102,
    38, 100, 121, 183, 86, 84, 230, 95,
    80, 55, 234, 101, 65, 150, 207, 240,
    205, 130, 178, 193, 74, 47, 207, 46,
    63, 248, 119, 82, 133, 181, 69, 114,
    47, 3, 234, 205, 183, 75, 40, 249,
    208, 78, 144, 0, 105, 200, 220, 71,
    160, 133, 52, 254, 118, 210, 185, 0,
    183, 215, 239, 49, 245, 112, 159, 32,
    12, 76, 162, 5, 86, 103, 51, 76,
    69, 175, 243, 181, 160, 59, 173, 157,
    215, 94, 44, 113, 169, 147, 98, 86,
    125, 84, 83, 247, 250, 110, 34, 126,
    200, 51, 21, 85, 85, 85, 85, 85,
    85, 85, 85, 85, 85, 85, 85, 85,
    85, 60, 111, 40, 133, 37, 156, 49,
    227, 252, 223, 21, 70, 36, 82, 45
  } };

c_struct c2lean_anon_52 {
  EC_CURVE_DATA h;
  unsigned char data[200];
};

c_global static const struct c2lean_anon_52 _EC_X9_62_CHAR2_239V3 = { { 407, 20, 30, 10 }, {
    158, 7, 111, 77, 105, 110, 103, 104,
    117, 97, 81, 117, 225, 30, 159, 221,
    119, 249, 32, 65, 128, 0, 0, 0,
    0, 0, 0, 0, 0, 0, 0, 0,
    0, 0, 0, 0, 0, 0, 0, 0,
    0, 0, 0, 0, 0, 16, 0, 0,
    0, 1, 1, 35, 135, 116, 102, 106,
    103, 118, 109, 102, 118, 247, 120, 230,
    118, 182, 105, 153, 23, 102, 102, 230,
    135, 102, 109, 135, 102, 198, 106, 159,
    106, 148, 25, 119, 186, 159, 106, 67,
    81, 153, 172, 252, 81, 6, 126, 213,
    135, 245, 25, 197, 236, 181, 65, 184,
    228, 65, 17, 222, 29, 64, 112, 246,
    233, 208, 77, 40, 156, 78, 137, 145,
    60, 227, 83, 11, 253, 233, 3, 151,
    125, 66, 177, 70, 213, 57, 191, 27,
    222, 78, 156, 146, 46, 90, 14, 175,
    110, 94, 19, 5, 185, 0, 77, 206,
    92, 14, 215, 254, 89, 163, 86, 8,
    243, 56, 55, 200, 22, 216, 11, 121,
    244, 97, 12, 204, 204, 204, 204, 204,
    204, 204, 204, 204, 204, 204, 204, 204,
    204, 172, 73, 18, 210, 217, 223, 144,
    62, 249, 136, 139, 138, 14, 76, 255
  } };

c_struct c2lean_anon_53 {
  EC_CURVE_DATA h;
  unsigned char data[210];
};

c_global static const struct c2lean_anon_53 _EC_X9_62_CHAR2_272W1 = { { 407, 0, 35, 65286 }, {
    1, 0, 0, 0, 0, 0, 0, 0,
    0, 0, 0, 0, 0, 0, 0, 0,
    0, 0, 0, 0, 0, 0, 0, 0,
    0, 0, 0, 1, 0, 0, 0, 0,
    0, 0, 11, 0, 145, 160, 145, 240,
    59, 95, 186, 74, 178, 204, 244, 156,
    78, 221, 34, 15, 176, 40, 113, 45,
    66, 190, 117, 43, 44, 64, 9, 77,
    186, 205, 181, 134, 251, 32, 0, 113,
    103, 239, 201, 43, 178, 227, 206, 124,
    138, 170, 255, 52, 225, 42, 156, 85,
    112, 3, 215, 199, 58, 111, 175, 0,
    63, 153, 246, 204, 132, 130, 229, 64,
    247, 0, 97, 8, 186, 187, 44, 238,
    188, 247, 135, 5, 138, 5, 108, 190,
    12, 254, 98, 45, 119, 35, 162, 137,
    224, 138, 7, 174, 19, 239, 13, 16,
    209, 113, 221, 141, 0, 16, 199, 105,
    87, 22, 133, 30, 239, 107, 167, 246,
    135, 46, 97, 66, 251, 210, 65, 184,
    48, 255, 94, 252, 172, 236, 202, 176,
    94, 2, 0, 93, 222, 157, 35, 0,
    0, 1, 0, 250, 245, 19, 84, 224,
    227, 158, 72, 146, 223, 110, 49, 156,
    114, 200, 22, 22, 3, 250, 69, 170,
    123, 153, 138, 22, 123, 143, 30, 98,
    149, 33
  } };

c_struct c2lean_anon_54 {
  EC_CURVE_DATA h;
  unsigned char data[234];
};

c_global static const struct c2lean_anon_54 _EC_X9_62_CHAR2_304W1 = { { 407, 0, 39, 65070 }, {
    1, 0, 0, 0, 0, 0, 0, 0,
    0, 0, 0, 0, 0, 0, 0, 0,
    0, 0, 0, 0, 0, 0, 0, 0,
    0, 0, 0, 0, 0, 0, 0, 0,
    0, 0, 0, 0, 0, 8, 7, 0,
    253, 13, 105, 49, 73, 161, 24, 246,
    81, 230, 220, 230, 128, 32, 133, 55,
    126, 95, 136, 45, 27, 81, 11, 68,
    22, 0, 116, 193, 40, 128, 120, 54,
    90, 3, 150, 200, 230, 129, 0, 189,
    219, 151, 229, 85, 165, 10, 144, 142,
    67, 176, 28, 121, 142, 165, 218, 166,
    120, 143, 30, 162, 121, 78, 252, 245,
    113, 102, 184, 193, 64, 57, 96, 30,
    85, 130, 115, 64, 190, 0, 25, 123,
    7, 132, 94, 155, 226, 217, 106, 219,
    15, 95, 60, 127, 44, 255, 189, 122,
    62, 184, 182, 254, 195, 92, 127, 214,
    127, 38, 221, 246, 40, 90, 100, 79,
    116, 10, 38, 20, 0, 225, 159, 190,
    183, 110, 13, 161, 113, 81, 126, 207,
    64, 27, 80, 40, 155, 240, 20, 16,
    50, 136, 82, 122, 155, 65, 106, 16,
    94, 128, 38, 11, 84, 159, 220, 27,
    146, 192, 59, 0, 0, 1, 1, 213,
    86, 87, 42, 171, 172, 128, 1, 1,
    213, 86, 87, 42, 171, 172, 128, 1,
    2, 45, 92, 145, 221, 23, 63, 143,
    181, 97, 218, 104, 153, 22, 68, 67,
    5, 29
  } };

c_struct c2lean_anon_55 {
  EC_CURVE_DATA h;
  unsigned char data[290];
};

c_global static const struct c2lean_anon_55 _EC_X9_62_CHAR2_359V1 = { { 407, 20, 45, 76 }, {
    43, 53, 73, 32, 183, 36, 214, 150,
    230, 118, 135, 86, 21, 23, 88, 91,
    161, 51, 45, 198, 128, 0, 0, 0,
    0, 0, 0, 0, 0, 0, 0, 0,
    0, 0, 0, 0, 0, 0, 0, 0,
    0, 0, 0, 0, 0, 0, 0, 0,
    0, 0, 0, 0, 0, 0, 0, 0,
    16, 0, 0, 0, 0, 0, 0, 0,
    1, 86, 103, 103, 106, 101, 75, 32,
    117, 79, 53, 110, 169, 32, 23, 217,
    70, 86, 124, 70, 103, 85, 86, 241,
    149, 86, 160, 70, 22, 181, 103, 210,
    35, 165, 224, 86, 86, 251, 84, 144,
    22, 169, 102, 86, 165, 87, 36, 114,
    226, 208, 25, 124, 73, 54, 63, 31,
    231, 245, 182, 219, 7, 93, 82, 182,
    148, 125, 19, 93, 140, 164, 69, 128,
    93, 57, 188, 52, 86, 38, 8, 150,
    135, 116, 43, 99, 41, 231, 6, 128,
    35, 25, 136, 60, 37, 142, 243, 4,
    119, 103, 231, 237, 224, 241, 253, 170,
    121, 218, 238, 56, 65, 54, 106, 19,
    46, 22, 58, 206, 212, 237, 36, 1,
    223, 156, 107, 220, 222, 152, 232, 231,
    7, 192, 122, 34, 57, 177, 176, 151,
    83, 215, 224, 133, 41, 84, 112, 72,
    18, 30, 156, 149, 243, 121, 29, 216,
    4, 150, 57, 72, 243, 79, 174, 123,
    244, 78, 168, 35, 101, 220, 120, 104,
    254, 87, 228, 174, 45, 226, 17, 48,
    90, 64, 113, 4, 189, 1, 175, 40,
    107, 202, 26, 242, 134, 188, 161, 175,
    40, 107, 202, 26, 242, 134, 188, 161,
    175, 40, 107, 201, 251, 143, 107, 133,
    197, 86, 137, 44, 32, 167, 235, 150,
    79, 231, 113, 158, 116, 244, 144, 117,
    141, 59
  } };

c_struct c2lean_anon_56 {
  EC_CURVE_DATA h;
  unsigned char data[282];
};

c_global static const struct c2lean_anon_56 _EC_X9_62_CHAR2_368W1 = { { 407, 0, 47, 65392 }, {
    1, 0, 0, 0, 0, 0, 0, 0,
    0, 0, 0, 0, 0, 0, 0, 0,
    0, 0, 0, 0, 0, 0, 0, 0,
    0, 0, 0, 0, 0, 0, 0, 0,
    0, 0, 0, 0, 32, 0, 0, 0,
    0, 0, 0, 0, 0, 0, 7, 0,
    224, 210, 238, 37, 9, 82, 6, 245,
    226, 164, 249, 237, 34, 159, 31, 37,
    110, 121, 160, 226, 180, 85, 151, 13,
    141, 13, 134, 91, 217, 71, 120, 197,
    118, 214, 47, 10, 183, 81, 156, 205,
    42, 26, 144, 106, 227, 13, 0, 252,
    18, 23, 212, 50, 10, 144, 69, 44,
    118, 10, 88, 237, 205, 48, 200, 221,
    6, 155, 60, 52, 69, 56, 55, 163,
    78, 213, 12, 181, 73, 23, 225, 194,
    17, 45, 132, 209, 100, 244, 68, 248,
    247, 71, 134, 4, 106, 0, 16, 133,
    226, 117, 83, 129, 220, 204, 227, 193,
    85, 122, 250, 16, 194, 240, 192, 194,
    130, 86, 70, 197, 179, 74, 57, 76,
    188, 250, 139, 193, 107, 34, 231, 231,
    137, 233, 39, 190, 33, 111, 2, 225,
    251, 19, 106, 95, 0, 123, 62, 177,
    189, 220, 186, 98, 213, 216, 178, 5,
    155, 82, 87, 151, 252, 115, 130, 44,
    89, 5, 156, 98, 58, 69, 255, 56,
    67, 206, 232, 248, 124, 209, 133, 90,
    218, 168, 30, 42, 7, 80, 184, 15,
    218, 35, 16, 0, 0, 1, 0, 144,
    81, 45, 169, 175, 114, 176, 131, 73,
    217, 138, 93, 212, 199, 176, 83, 46,
    202, 81, 206, 3, 226, 209, 15, 59,
    122, 197, 121, 189, 135, 233, 9, 174,
    64, 166, 241, 49, 233, 207, 206, 91,
    217, 103
  } };

c_struct c2lean_anon_57 {
  EC_CURVE_DATA h;
  unsigned char data[324];
};

c_global static const struct c2lean_anon_57 _EC_X9_62_CHAR2_431R1 = { { 407, 0, 54, 10080 }, {
    128, 0, 0, 0, 0, 0, 0, 0,
    0, 0, 0, 0, 0, 0, 0, 0,
    0, 0, 0, 0, 0, 0, 0, 0,
    0, 0, 0, 0, 0, 0, 0, 0,
    0, 0, 0, 0, 0, 0, 1, 0,
    0, 0, 0, 0, 0, 0, 0, 0,
    0, 0, 0, 0, 0, 1, 26, 130,
    126, 240, 13, 214, 252, 14, 35, 76,
    175, 4, 108, 106, 93, 138, 133, 57,
    91, 35, 108, 196, 173, 44, 243, 42,
    12, 173, 189, 201, 221, 246, 32, 176,
    235, 153, 6, 208, 149, 127, 108, 111,
    234, 205, 97, 84, 104, 223, 16, 77,
    226, 150, 205, 143, 16, 217, 180, 163,
    217, 4, 125, 139, 21, 67, 89, 171,
    251, 27, 127, 84, 133, 176, 76, 235,
    134, 130, 55, 221, 201, 222, 218, 152,
    42, 103, 154, 90, 145, 155, 98, 109,
    78, 80, 168, 221, 115, 27, 16, 122,
    153, 98, 56, 31, 181, 216, 7, 191,
    38, 24, 18, 15, 192, 93, 60, 103,
    169, 157, 225, 97, 210, 244, 9, 38,
    34, 254, 202, 112, 27, 228, 245, 15,
    71, 88, 113, 78, 138, 135, 187, 242,
    166, 88, 239, 140, 33, 231, 197, 239,
    233, 101, 54, 31, 108, 41, 153, 192,
    194, 71, 176, 219, 215, 12, 230, 183,
    32, 208, 175, 137, 3, 169, 111, 141,
    95, 162, 194, 85, 116, 93, 60, 69,
    27, 48, 44, 147, 70, 217, 183, 228,
    133, 231, 188, 228, 31, 107, 89, 31,
    62, 143, 106, 221, 203, 176, 188, 76,
    47, 148, 122, 125, 225, 168, 155, 98,
    93, 106, 89, 139, 55, 96, 0, 3,
    64, 52, 3, 64, 52, 3, 64, 52,
    3, 64, 52, 3, 64, 52, 3, 64,
    52, 3, 64, 52, 3, 64, 52, 3,
    64, 52, 3, 35, 195, 19, 250, 181,
    5, 137, 112, 59, 94, 198, 141, 53,
    135, 254, 198, 13, 22, 28, 193, 73,
    193, 173, 74, 145
  } };

c_struct c2lean_anon_58 {
  EC_CURVE_DATA h;
  unsigned char data[90];
};

c_global static const struct c2lean_anon_58 _EC_WTLS_1 = { { 407, 0, 15, 2 }, {
    2, 0, 0, 0, 0, 0, 0, 0,
    0, 0, 0, 0, 0, 2, 1, 0,
    0, 0, 0, 0, 0, 0, 0, 0,
    0, 0, 0, 0, 0, 1, 0, 0,
    0, 0, 0, 0, 0, 0, 0, 0,
    0, 0, 0, 0, 1, 1, 102, 121,
    121, 164, 11, 164, 151, 229, 213, 194,
    112, 120, 6, 23, 0, 244, 75, 74,
    241, 236, 194, 99, 14, 8, 120, 92,
    235, 204, 21, 0, 255, 255, 255, 255,
    255, 255, 255, 253, 191, 145, 175, 109,
    234, 115
  } };

c_struct c2lean_anon_59 {
  EC_CURVE_DATA h;
  unsigned char data[120];
};

c_global static const struct c2lean_anon_59 _EC_IPSEC_155_ID3 = { { 407, 0, 20, 3 }, {
    8, 0, 0, 0, 0, 0, 0, 0,
    0, 0, 0, 0, 64, 0, 0, 0,
    0, 0, 0, 1, 0, 0, 0, 0,
    0, 0, 0, 0, 0, 0, 0, 0,
    0, 0, 0, 0, 0, 0, 0, 0,
    0, 0, 0, 0, 0, 0, 0, 0,
    0, 0, 0, 0, 0, 0, 0, 0,
    0, 7, 51, 143, 0, 0, 0, 0,
    0, 0, 0, 0, 0, 0, 0, 0,
    0, 0, 0, 0, 0, 0, 0, 123,
    0, 0, 0, 0, 0, 0, 0, 0,
    0, 0, 0, 0, 0, 0, 0, 0,
    0, 0, 1, 200, 2, 170, 170, 170,
    170, 170, 170, 170, 170, 170, 199, 243,
    199, 136, 27, 208, 134, 143, 168, 108
  } };

c_struct c2lean_anon_60 {
  EC_CURVE_DATA h;
  unsigned char data[144];
};

c_global static const struct c2lean_anon_60 _EC_IPSEC_185_ID4 = { { 407, 0, 24, 2 }, {
    2, 0, 0, 0, 0, 0, 0, 0,
    0, 0, 0, 0, 0, 0, 0, 32,
    0, 0, 0, 0, 0, 0, 0, 1,
    0, 0, 0, 0, 0, 0, 0, 0,
    0, 0, 0, 0, 0, 0, 0, 0,
    0, 0, 0, 0, 0, 0, 0, 0,
    0, 0, 0, 0, 0, 0, 0, 0,
    0, 0, 0, 0, 0, 0, 0, 0,
    0, 0, 0, 0, 0, 0, 30, 233,
    0, 0, 0, 0, 0, 0, 0, 0,
    0, 0, 0, 0, 0, 0, 0, 0,
    0, 0, 0, 0, 0, 0, 0, 24,
    0, 0, 0, 0, 0, 0, 0, 0,
    0, 0, 0, 0, 0, 0, 0, 0,
    0, 0, 0, 0, 0, 0, 0, 13,
    0, 255, 255, 255, 255, 255, 255, 255,
    255, 255, 255, 255, 237, 249, 124, 68,
    219, 159, 36, 32, 186, 252, 167, 94
  } };

c_struct c2lean_anon_61 {
  EC_CURVE_DATA h;
  unsigned char data[120];
};

c_global static const struct c2lean_anon_61 _EC_brainpoolP160r1 = { { 406, 0, 20, 1 }, {
    233, 94, 74, 95, 115, 112, 89, 220,
    96, 223, 199, 173, 149, 179, 216, 19,
    149, 21, 98, 15, 52, 14, 123, 226,
    162, 128, 235, 116, 226, 190, 97, 186,
    218, 116, 93, 151, 232, 247, 195, 0,
    30, 88, 154, 133, 149, 66, 52, 18,
    19, 79, 170, 45, 189, 236, 149, 200,
    216, 103, 94, 88, 190, 213, 175, 22,
    234, 63, 106, 79, 98, 147, 140, 70,
    49, 235, 90, 247, 189, 188, 219, 195,
    22, 103, 203, 71, 122, 26, 142, 195,
    56, 249, 71, 65, 102, 156, 151, 99,
    22, 218, 99, 33, 233, 94, 74, 95,
    115, 112, 89, 220, 96, 223, 89, 145,
    212, 80, 41, 64, 158, 96, 252, 9
  } };

c_struct c2lean_anon_62 {
  EC_CURVE_DATA h;
  unsigned char data[120];
};

c_global static const struct c2lean_anon_62 _EC_brainpoolP160t1 = { { 406, 0, 20, 1 }, {
    233, 94, 74, 95, 115, 112, 89, 220,
    96, 223, 199, 173, 149, 179, 216, 19,
    149, 21, 98, 15, 233, 94, 74, 95,
    115, 112, 89, 220, 96, 223, 199, 173,
    149, 179, 216, 19, 149, 21, 98, 12,
    122, 85, 107, 109, 174, 83, 91, 123,
    81, 237, 44, 77, 125, 170, 122, 11,
    92, 85, 243, 128, 177, 153, 177, 59,
    155, 52, 239, 193, 57, 126, 100, 186,
    235, 5, 172, 194, 101, 255, 35, 120,
    173, 214, 113, 139, 124, 124, 25, 97,
    240, 153, 27, 132, 36, 67, 119, 33,
    82, 201, 224, 173, 233, 94, 74, 95,
    115, 112, 89, 220, 96, 223, 89, 145,
    212, 80, 41, 64, 158, 96, 252, 9
  } };

c_struct c2lean_anon_63 {
  EC_CURVE_DATA h;
  unsigned char data[144];
};

c_global static const struct c2lean_anon_63 _EC_brainpoolP192r1 = { { 406, 0, 24, 1 }, {
    195, 2, 244, 29, 147, 42, 54, 205,
    167, 163, 70, 48, 147, 209, 141, 183,
    143, 206, 71, 109, 225, 168, 98, 151,
    106, 145, 23, 64, 118, 177, 224, 225,
    156, 57, 192, 49, 254, 134, 133, 193,
    202, 224, 64, 229, 198, 154, 40, 239,
    70, 154, 40, 239, 124, 40, 204, 163,
    220, 114, 29, 4, 79, 68, 150, 188,
    202, 126, 244, 20, 111, 191, 37, 201,
    192, 160, 100, 126, 170, 182, 164, 135,
    83, 176, 51, 197, 108, 176, 240, 144,
    10, 47, 92, 72, 83, 55, 95, 214,
    20, 182, 144, 134, 106, 189, 91, 184,
    139, 95, 72, 40, 193, 73, 0, 2,
    230, 119, 63, 162, 250, 41, 155, 143,
    195, 2, 244, 29, 147, 42, 54, 205,
    167, 163, 70, 47, 158, 158, 145, 107,
    91, 232, 241, 2, 154, 196, 172, 193
  } };

c_struct c2lean_anon_64 {
  EC_CURVE_DATA h;
  unsigned char data[144];
};

c_global static const struct c2lean_anon_64 _EC_brainpoolP192t1 = { { 406, 0, 24, 1 }, {
    195, 2, 244, 29, 147, 42, 54, 205,
    167, 163, 70, 48, 147, 209, 141, 183,
    143, 206, 71, 109, 225, 168, 98, 151,
    195, 2, 244, 29, 147, 42, 54, 205,
    167, 163, 70, 48, 147, 209, 141, 183,
    143, 206, 71, 109, 225, 168, 98, 148,
    19, 213, 111, 250, 236, 120, 104, 30,
    104, 249, 222, 180, 59, 53, 190, 194,
    251, 104, 84, 46, 39, 137, 123, 121,
    58, 233, 229, 140, 130, 246, 60, 48,
    40, 46, 31, 231, 187, 244, 63, 167,
    44, 68, 106, 246, 244, 97, 129, 41,
    9, 126, 44, 86, 103, 194, 34, 58,
    144, 42, 181, 202, 68, 157, 0, 132,
    183, 229, 179, 222, 124, 204, 1, 201,
    195, 2, 244, 29, 147, 42, 54, 205,
    167, 163, 70, 47, 158, 158, 145, 107,
    91, 232, 241, 2, 154, 196, 172, 193
  } };

c_struct c2lean_anon_65 {
  EC_CURVE_DATA h;
  unsigned char data[168];
};

c_global static const struct c2lean_anon_65 _EC_brainpoolP224r1 = { { 406, 0, 28, 1 }, {
    215, 193, 52, 170, 38, 67, 102, 134,
    42, 24, 48, 37, 117, 209, 215, 135,
    176, 159, 7, 87, 151, 218, 137, 245,
    126, 200, 192, 255, 104, 165, 230, 44,
    169, 206, 108, 28, 41, 152, 3, 166,
    193, 83, 11, 81, 78, 24, 42, 216,
    176, 4, 42, 89, 202, 210, 159, 67,
    37, 128, 246, 60, 207, 228, 65, 56,
    135, 7, 19, 177, 169, 35, 105, 227,
    62, 33, 53, 210, 102, 219, 179, 114,
    56, 108, 64, 11, 13, 144, 41, 173,
    44, 126, 92, 244, 52, 8, 35, 178,
    168, 125, 198, 140, 158, 76, 227, 23,
    76, 30, 110, 253, 238, 18, 192, 125,
    88, 170, 86, 247, 114, 192, 114, 111,
    36, 198, 184, 158, 78, 205, 172, 36,
    53, 75, 158, 153, 202, 163, 246, 211,
    118, 20, 2, 205, 215, 193, 52, 170,
    38, 67, 102, 134, 42, 24, 48, 37,
    117, 208, 251, 152, 209, 22, 188, 75,
    109, 222, 188, 163, 165, 167, 147, 159
  } };

c_struct c2lean_anon_66 {
  EC_CURVE_DATA h;
  unsigned char data[168];
};

c_global static const struct c2lean_anon_66 _EC_brainpoolP224t1 = { { 406, 0, 28, 1 }, {
    215, 193, 52, 170, 38, 67, 102, 134,
    42, 24, 48, 37, 117, 209, 215, 135,
    176, 159, 7, 87, 151, 218, 137, 245,
    126, 200, 192, 255, 215, 193, 52, 170,
    38, 67, 102, 134, 42, 24, 48, 37,
    117, 209, 215, 135, 176, 159, 7, 87,
    151, 218, 137, 245, 126, 200, 192, 252,
    75, 51, 125, 147, 65, 4, 205, 123,
    239, 39, 27, 246, 12, 237, 30, 210,
    13, 161, 76, 8, 179, 187, 100, 241,
    138, 96, 136, 141, 106, 177, 227, 68,
    206, 37, 255, 56, 150, 66, 78, 127,
    254, 20, 118, 46, 203, 73, 248, 146,
    138, 192, 199, 96, 41, 180, 213, 128,
    3, 116, 233, 245, 20, 62, 86, 140,
    210, 63, 63, 77, 124, 13, 75, 30,
    65, 200, 204, 13, 28, 106, 189, 95,
    26, 70, 219, 76, 215, 193, 52, 170,
    38, 67, 102, 134, 42, 24, 48, 37,
    117, 208, 251, 152, 209, 22, 188, 75,
    109, 222, 188, 163, 165, 167, 147, 159
  } };

c_struct c2lean_anon_67 {
  EC_CURVE_DATA h;
  unsigned char data[192];
};

c_global static const struct c2lean_anon_67 _EC_brainpoolP256r1 = { { 406, 0, 32, 1 }, {
    169, 251, 87, 219, 161, 238, 169, 188,
    62, 102, 10, 144, 157, 131, 141, 114,
    110, 59, 246, 35, 213, 38, 32, 40,
    32, 19, 72, 29, 31, 110, 83, 119,
    125, 90, 9, 117, 252, 44, 48, 87,
    238, 246, 117, 48, 65, 122, 255, 231,
    251, 128, 85, 193, 38, 220, 92, 108,
    233, 74, 75, 68, 243, 48, 181, 217,
    38, 220, 92, 108, 233, 74, 75, 68,
    243, 48, 181, 217, 187, 215, 124, 191,
    149, 132, 22, 41, 92, 247, 225, 206,
    107, 204, 220, 24, 255, 140, 7, 182,
    139, 210, 174, 185, 203, 126, 87, 203,
    44, 75, 72, 47, 252, 129, 183, 175,
    185, 222, 39, 225, 227, 189, 35, 194,
    58, 68, 83, 189, 154, 206, 50, 98,
    84, 126, 248, 53, 195, 218, 196, 253,
    151, 248, 70, 26, 20, 97, 29, 201,
    194, 119, 69, 19, 45, 237, 142, 84,
    92, 29, 84, 199, 47, 4, 105, 151,
    169, 251, 87, 219, 161, 238, 169, 188,
    62, 102, 10, 144, 157, 131, 141, 113,
    140, 57, 122, 163, 181, 97, 166, 247,
    144, 30, 14, 130, 151, 72, 86, 167
  } };

c_struct c2lean_anon_68 {
  EC_CURVE_DATA h;
  unsigned char data[192];
};

c_global static const struct c2lean_anon_68 _EC_brainpoolP256t1 = { { 406, 0, 32, 1 }, {
    169, 251, 87, 219, 161, 238, 169, 188,
    62, 102, 10, 144, 157, 131, 141, 114,
    110, 59, 246, 35, 213, 38, 32, 40,
    32, 19, 72, 29, 31, 110, 83, 119,
    169, 251, 87, 219, 161, 238, 169, 188,
    62, 102, 10, 144, 157, 131, 141, 114,
    110, 59, 246, 35, 213, 38, 32, 40,
    32, 19, 72, 29, 31, 110, 83, 116,
    102, 44, 97, 196, 48, 216, 78, 164,
    254, 102, 167, 115, 61, 11, 118, 183,
    191, 147, 235, 196, 175, 47, 73, 37,
    106, 229, 129, 1, 254, 233, 43, 4,
    163, 232, 235, 60, 193, 207, 231, 183,
    115, 34, 19, 178, 58, 101, 97, 73,
    175, 161, 66, 196, 122, 175, 188, 43,
    121, 161, 145, 86, 46, 19, 5, 244,
    45, 153, 108, 130, 52, 57, 197, 109,
    127, 123, 34, 225, 70, 68, 65, 126,
    105, 188, 182, 222, 57, 208, 39, 0,
    29, 171, 232, 243, 91, 37, 201, 190,
    169, 251, 87, 219, 161, 238, 169, 188,
    62, 102, 10, 144, 157, 131, 141, 113,
    140, 57, 122, 163, 181, 97, 166, 247,
    144, 30, 14, 130, 151, 72, 86, 167
  } };

c_struct c2lean_anon_69 {
  EC_CURVE_DATA h;
  unsigned char data[240];
};

c_global static const struct c2lean_anon_69 _EC_brainpoolP320r1 = { { 406, 0, 40, 1 }, {
    211, 94, 71, 32, 54, 188, 79, 183,
    225, 60, 120, 94, 210, 1, 224, 101,
    249, 143, 207, 166, 246, 244, 13, 239,
    79, 146, 185, 236, 120, 147, 236, 40,
    252, 212, 18, 177, 241, 179, 46, 39,
    62, 227, 11, 86, 143, 186, 176, 248,
    131, 204, 235, 212, 109, 63, 59, 184,
    162, 167, 53, 19, 245, 235, 121, 218,
    102, 25, 14, 176, 133, 255, 169, 244,
    146, 243, 117, 169, 125, 134, 14, 180,
    82, 8, 131, 148, 157, 253, 188, 66,
    211, 173, 25, 134, 64, 104, 138, 111,
    225, 63, 65, 52, 149, 84, 180, 154,
    204, 49, 220, 205, 136, 69, 57, 129,
    111, 94, 180, 172, 143, 177, 241, 166,
    67, 189, 126, 154, 251, 83, 216, 184,
    82, 137, 188, 196, 142, 229, 191, 230,
    242, 1, 55, 209, 10, 8, 126, 182,
    231, 135, 30, 42, 16, 165, 153, 199,
    16, 175, 141, 13, 57, 226, 6, 17,
    20, 253, 208, 85, 69, 236, 28, 200,
    171, 64, 147, 36, 127, 119, 39, 94,
    7, 67, 255, 237, 17, 113, 130, 234,
    169, 199, 120, 119, 170, 172, 106, 199,
    211, 82, 69, 209, 105, 46, 142, 225,
    211, 94, 71, 32, 54, 188, 79, 183,
    225, 60, 120, 94, 210, 1, 224, 101,
    249, 143, 207, 165, 182, 143, 18, 163,
    45, 72, 46, 199, 238, 134, 88, 233,
    134, 145, 85, 91, 68, 197, 147, 17
  } };

c_struct c2lean_anon_70 {
  EC_CURVE_DATA h;
  unsigned char data[240];
};

c_global static const struct c2lean_anon_70 _EC_brainpoolP320t1 = { { 406, 0, 40, 1 }, {
    211, 94, 71, 32, 54, 188, 79, 183,
    225, 60, 120, 94, 210, 1, 224, 101,
    249, 143, 207, 166, 246, 244, 13, 239,
    79, 146, 185, 236, 120, 147, 236, 40,
    252, 212, 18, 177, 241, 179, 46, 39,
    211, 94, 71, 32, 54, 188, 79, 183,
    225, 60, 120, 94, 210, 1, 224, 101,
    249, 143, 207, 166, 246, 244, 13, 239,
    79, 146, 185, 236, 120, 147, 236, 40,
    252, 212, 18, 177, 241, 179, 46, 36,
    167, 245, 97, 224, 56, 235, 30, 213,
    96, 179, 209, 71, 219, 120, 32, 19,
    6, 76, 25, 242, 126, 210, 124, 103,
    128, 170, 247, 127, 184, 165, 71, 206,
    181, 180, 254, 244, 34, 52, 3, 83,
    146, 91, 233, 251, 1, 175, 198, 251,
    77, 62, 125, 73, 144, 1, 15, 129,
    52, 8, 171, 16, 108, 79, 9, 203,
    126, 224, 120, 104, 204, 19, 111, 255,
    51, 87, 246, 36, 162, 27, 237, 82,
    99, 186, 58, 122, 39, 72, 62, 191,
    102, 113, 219, 239, 122, 187, 48, 235,
    238, 8, 78, 88, 160, 176, 119, 173,
    66, 165, 160, 152, 157, 30, 231, 27,
    27, 155, 192, 69, 95, 176, 210, 195,
    211, 94, 71, 32, 54, 188, 79, 183,
    225, 60, 120, 94, 210, 1, 224, 101,
    249, 143, 207, 165, 182, 143, 18, 163,
    45, 72, 46, 199, 238, 134, 88, 233,
    134, 145, 85, 91, 68, 197, 147, 17
  } };

c_struct c2lean_anon_71 {
  EC_CURVE_DATA h;
  unsigned char data[288];
};

c_global static const struct c2lean_anon_71 _EC_brainpoolP384r1 = { { 406, 0, 48, 1 }, {
    140, 185, 30, 130, 163, 56, 109, 40,
    15, 93, 111, 126, 80, 230, 65, 223,
    21, 47, 113, 9, 237, 84, 86, 180,
    18, 177, 218, 25, 127, 183, 17, 35,
    172, 211, 167, 41, 144, 29, 26, 113,
    135, 71, 0, 19, 49, 7, 236, 83,
    123, 195, 130, 198, 61, 140, 21, 12,
    60, 114, 8, 10, 206, 5, 175, 160,
    194, 190, 162, 142, 79, 178, 39, 135,
    19, 145, 101, 239, 186, 145, 249, 15,
    138, 165, 129, 74, 80, 58, 212, 235,
    4, 168, 199, 221, 34, 206, 40, 38,
    4, 168, 199, 221, 34, 206, 40, 38,
    139, 57, 181, 84, 22, 240, 68, 124,
    47, 183, 125, 225, 7, 220, 210, 166,
    46, 136, 14, 165, 62, 235, 98, 213,
    124, 180, 57, 2, 149, 219, 201, 148,
    58, 183, 134, 150, 250, 80, 76, 17,
    29, 28, 100, 240, 104, 207, 69, 255,
    162, 166, 58, 129, 183, 193, 63, 107,
    136, 71, 163, 231, 126, 241, 79, 227,
    219, 127, 202, 254, 12, 189, 16, 232,
    232, 38, 224, 52, 54, 214, 70, 170,
    239, 135, 178, 226, 71, 212, 175, 30,
    138, 190, 29, 117, 32, 249, 194, 164,
    92, 177, 235, 142, 149, 207, 213, 82,
    98, 183, 11, 41, 254, 236, 88, 100,
    225, 156, 5, 79, 249, 145, 41, 40,
    14, 70, 70, 33, 119, 145, 129, 17,
    66, 130, 3, 65, 38, 60, 83, 21,
    140, 185, 30, 130, 163, 56, 109, 40,
    15, 93, 111, 126, 80, 230, 65, 223,
    21, 47, 113, 9, 237, 84, 86, 179,
    31, 22, 110, 108, 172, 4, 37, 167,
    207, 58, 182, 175, 107, 127, 195, 16,
    59, 136, 50, 2, 233, 4, 101, 101
  } };

c_struct c2lean_anon_72 {
  EC_CURVE_DATA h;
  unsigned char data[288];
};

c_global static const struct c2lean_anon_72 _EC_brainpoolP384t1 = { { 406, 0, 48, 1 }, {
    140, 185, 30, 130, 163, 56, 109, 40,
    15, 93, 111, 126, 80, 230, 65, 223,
    21, 47, 113, 9, 237, 84, 86, 180,
    18, 177, 218, 25, 127, 183, 17, 35,
    172, 211, 167, 41, 144, 29, 26, 113,
    135, 71, 0, 19, 49, 7, 236, 83,
    140, 185, 30, 130, 163, 56, 109, 40,
    15, 93, 111, 126, 80, 230, 65, 223,
    21, 47, 113, 9, 237, 84, 86, 180,
    18, 177, 218, 25, 127, 183, 17, 35,
    172, 211, 167, 41, 144, 29, 26, 113,
    135, 71, 0, 19, 49, 7, 236, 80,
    127, 81, 158, 173, 167, 189, 168, 27,
    216, 38, 219, 166, 71, 145, 15, 140,
    75, 147, 70, 237, 140, 205, 198, 78,
    75, 26, 189, 17, 117, 109, 206, 29,
    32, 116, 170, 38, 59, 136, 128, 92,
    237, 112, 53, 90, 51, 180, 113, 238,
    24, 222, 152, 176, 45, 185, 163, 6,
    242, 175, 205, 114, 53, 247, 42, 129,
    155, 128, 171, 18, 235, 214, 83, 23,
    36, 118, 254, 205, 70, 42, 171, 255,
    196, 255, 25, 27, 148, 106, 95, 84,
    216, 208, 170, 47, 65, 136, 8, 204,
    37, 171, 5, 105, 98, 211, 6, 81,
    161, 20, 175, 210, 117, 90, 211, 54,
    116, 127, 147, 71, 91, 122, 31, 202,
    59, 136, 242, 182, 162, 8, 204, 254,
    70, 148, 8, 88, 77, 194, 178, 145,
    38, 117, 191, 91, 158, 88, 41, 40,
    140, 185, 30, 130, 163, 56, 109, 40,
    15, 93, 111, 126, 80, 230, 65, 223,
    21, 47, 113, 9, 237, 84, 86, 179,
    31, 22, 110, 108, 172, 4, 37, 167,
    207, 58, 182, 175, 107, 127, 195, 16,
    59, 136, 50, 2, 233, 4, 101, 101
  } };

c_struct c2lean_anon_73 {
  EC_CURVE_DATA h;
  unsigned char data[384];
};

c_global static const struct c2lean_anon_73 _EC_brainpoolP512r1 = { { 406, 0, 64, 1 }, {
    170, 221, 157, 184, 219, 233, 196, 139,
    63, 212, 230, 174, 51, 201, 252, 7,
    203, 48, 141, 179, 179, 201, 210, 14,
    214, 99, 156, 202, 112, 51, 8, 113,
    125, 77, 155, 0, 155, 198, 104, 66,
    174, 205, 161, 42, 230, 163, 128, 230,
    40, 129, 255, 47, 45, 130, 198, 133,
    40, 170, 96, 86, 88, 58, 72, 243,
    120, 48, 163, 49, 139, 96, 59, 137,
    226, 50, 113, 69, 172, 35, 76, 197,
    148, 203, 221, 141, 61, 249, 22, 16,
    168, 52, 65, 202, 234, 152, 99, 188,
    45, 237, 93, 90, 168, 37, 58, 161,
    10, 46, 241, 201, 139, 154, 200, 181,
    127, 17, 23, 167, 43, 242, 199, 185,
    231, 193, 172, 77, 119, 252, 148, 202,
    61, 249, 22, 16, 168, 52, 65, 202,
    234, 152, 99, 188, 45, 237, 93, 90,
    168, 37, 58, 161, 10, 46, 241, 201,
    139, 154, 200, 181, 127, 17, 23, 167,
    43, 242, 199, 185, 231, 193, 172, 77,
    119, 252, 148, 202, 220, 8, 62, 103,
    152, 64, 80, 183, 94, 186, 229, 221,
    40, 9, 189, 99, 128, 22, 247, 35,
    129, 174, 228, 189, 216, 46, 217, 100,
    90, 33, 50, 46, 156, 76, 106, 147,
    133, 237, 159, 112, 181, 217, 22, 193,
    180, 59, 98, 238, 244, 208, 9, 142,
    255, 59, 31, 120, 226, 208, 212, 141,
    80, 209, 104, 123, 147, 185, 125, 95,
    124, 109, 80, 71, 64, 106, 94, 104,
    139, 53, 34, 9, 188, 185, 248, 34,
    125, 222, 56, 93, 86, 99, 50, 236,
    192, 234, 191, 169, 207, 120, 34, 253,
    242, 9, 247, 0, 36, 165, 123, 26,
    160, 0, 197, 91, 136, 31, 129, 17,
    178, 220, 222, 73, 74, 95, 72, 94,
    91, 202, 75, 216, 138, 39, 99, 174,
    209, 202, 43, 47, 168, 240, 84, 6,
    120, 205, 30, 15, 58, 216, 8, 146,
    170, 221, 157, 184, 219, 233, 196, 139,
    63, 212, 230, 174, 51, 201, 252, 7,
    203, 48, 141, 179, 179, 201, 210, 14,
    214, 99, 156, 202, 112, 51, 8, 112,
    85, 62, 92, 65, 76, 169, 38, 25,
    65, 134, 97, 25, 127, 172, 16, 71,
    29, 177, 211, 129, 8, 93, 218, 221,
    181, 135, 150, 130, 156, 169, 0, 105
  } };

c_struct c2lean_anon_74 {
  EC_CURVE_DATA h;
  unsigned char data[384];
};

c_global static const struct c2lean_anon_74 _EC_brainpoolP512t1 = { { 406, 0, 64, 1 }, {
    170, 221, 157, 184, 219, 233, 196, 139,
    63, 212, 230, 174, 51, 201, 252, 7,
    203, 48, 141, 179, 179, 201, 210, 14,
    214, 99, 156, 202, 112, 51, 8, 113,
    125, 77, 155, 0, 155, 198, 104, 66,
    174, 205, 161, 42, 230, 163, 128, 230,
    40, 129, 255, 47, 45, 130, 198, 133,
    40, 170, 96, 86, 88, 58, 72, 243,
    170, 221, 157, 184, 219, 233, 196, 139,
    63, 212, 230, 174, 51, 201, 252, 7,
    203, 48, 141, 179, 179, 201, 210, 14,
    214, 99, 156, 202, 112, 51, 8, 113,
    125, 77, 155, 0, 155, 198, 104, 66,
    174, 205, 161, 42, 230, 163, 128, 230,
    40, 129, 255, 47, 45, 130, 198, 133,
    40, 170, 96, 86, 88, 58, 72, 240,
    124, 187, 188, 249, 68, 28, 250, 183,
    110, 24, 144, 228, 104, 132, 234, 227,
    33, 247, 12, 11, 203, 73, 129, 82,
    120, 151, 80, 75, 236, 62, 54, 166,
    43, 205, 250, 35, 4, 151, 101, 64,
    246, 69, 0, 133, 242, 218, 225, 69,
    194, 37, 83, 180, 101, 118, 54, 137,
    24, 14, 162, 87, 24, 103, 66, 62,
    100, 14, 206, 92, 18, 120, 135, 23,
    185, 193, 186, 6, 203, 194, 166, 254,
    186, 133, 132, 36, 88, 197, 109, 222,
    157, 177, 117, 141, 57, 192, 49, 61,
    130, 186, 81, 115, 92, 219, 62, 164,
    153, 170, 119, 167, 214, 148, 58, 100,
    247, 163, 242, 95, 226, 111, 6, 181,
    27, 170, 38, 150, 250, 144, 53, 218,
    91, 83, 75, 213, 149, 245, 175, 15,
    162, 200, 146, 55, 108, 132, 172, 225,
    187, 78, 48, 25, 183, 22, 52, 192,
    17, 49, 21, 156, 174, 3, 206, 233,
    217, 147, 33, 132, 190, 239, 33, 107,
    215, 29, 242, 218, 223, 134, 166, 39,
    48, 110, 207, 249, 109, 187, 139, 172,
    225, 152, 182, 30, 0, 248, 179, 50,
    170, 221, 157, 184, 219, 233, 196, 139,
    63, 212, 230, 174, 51, 201, 252, 7,
    203, 48, 141, 179, 179, 201, 210, 14,
    214, 99, 156, 202, 112, 51, 8, 112,
    85, 62, 92, 65, 76, 169, 38, 25,
    65, 134, 97, 25, 127, 172, 16, 71,
    29, 177, 211, 129, 8, 93, 218, 221,
    181, 135, 150, 130, 156, 169, 0, 105
  } };

c_struct c2lean_anon_75 {
  EC_CURVE_DATA h;
  unsigned char data[192];
};

c_global static const struct c2lean_anon_75 _EC_sm2p256v1 = { { 406, 0, 32, 1 }, {
    255, 255, 255, 254, 255, 255, 255, 255,
    255, 255, 255, 255, 255, 255, 255, 255,
    255, 255, 255, 255, 0, 0, 0, 0,
    255, 255, 255, 255, 255, 255, 255, 255,
    255, 255, 255, 254, 255, 255, 255, 255,
    255, 255, 255, 255, 255, 255, 255, 255,
    255, 255, 255, 255, 0, 0, 0, 0,
    255, 255, 255, 255, 255, 255, 255, 252,
    40, 233, 250, 158, 157, 159, 94, 52,
    77, 90, 158, 75, 207, 101, 9, 167,
    243, 151, 137, 245, 21, 171, 143, 146,
    221, 188, 189, 65, 77, 148, 14, 147,
    50, 196, 174, 44, 31, 25, 129, 25,
    95, 153, 4, 70, 106, 57, 201, 148,
    143, 227, 11, 191, 242, 102, 11, 225,
    113, 90, 69, 137, 51, 76, 116, 199,
    188, 55, 54, 162, 244, 246, 119, 156,
    89, 189, 206, 227, 107, 105, 33, 83,
    208, 169, 135, 124, 198, 42, 71, 64,
    2, 223, 50, 229, 33, 57, 240, 160,
    255, 255, 255, 254, 255, 255, 255, 255,
    255, 255, 255, 255, 255, 255, 255, 255,
    114, 3, 223, 107, 33, 198, 5, 43,
    83, 187, 244, 9, 57, 213, 65, 35
  } };

c_struct _ec_list_element_st {
  int nid;
  const EC_CURVE_DATA * data;
  const EC_METHOD * (*meth)(void);
  const char * comment;
};

c_typedef struct _ec_list_element_st ec_list_element;

c_global static const ec_list_element curve_list[82] = {
  { 704, &_EC_SECG_PRIME_112R1.h, 0, "SECG/WTLS curve over a 112 bit prime field" }, { 705, &_EC_SECG_PRIME_112R2.h, 0, "SECG curve over a 112 bit prime field" }, { 706, &_EC_SECG_PRIME_128R1.h, 0, "SECG curve over a 128 bit prime field" }, { 707, &_EC_SECG_PRIME_128R2.h, 0, "SECG curve over a 128 bit prime field" }, { 708, &_EC_SECG_PRIME_160K1.h, 0, "SECG curve over a 160 bit prime field" }, { 709, &_EC_SECG_PRIME_160R1.h, 0, "SECG curve over a 160 bit prime field" }, { 710, &_EC_SECG_PRIME_160R2.h, 0, "SECG/WTLS curve over a 160 bit prime field" }, { 711, &_EC_SECG_PRIME_192K1.h, 0, "SECG curve over a 192 bit prime field" },
  { 712, &_EC_SECG_PRIME_224K1.h, 0, "SECG curve over a 224 bit prime field" }, { 713, &_EC_NIST_PRIME_224.h, 0, "NIST/SECG curve over a 224 bit prime field" }, { 714, &_EC_SECG_PRIME_256K1.h, 0, "SECG curve over a 256 bit prime field" }, { 715, &_EC_NIST_PRIME_384.h, 0, "NIST/SECG curve over a 384 bit prime field" }, { 716, &_EC_NIST_PRIME_521.h, 0, "NIST/SECG curve over a 521 bit prime field" }, { 409, &_EC_NIST_PRIME_192.h, 0, "NIST/X9.62/SECG curve over a 192 bit prime field" }, { 410, &_EC_X9_62_PRIME_192V2.h, 0, "X9.62 curve over a 192 bit prime field" }, { 411, &_EC_X9_62_PRIME_192V3.h, 0, "X9.62 curve over a 192 bit prime field" },
  { 412, &_EC_X9_62_PRIME_239V1.h, 0, "X9.62 curve over a 239 bit prime field" }, { 413, &_EC_X9_62_PRIME_239V2.h, 0, "X9.62 curve over a 239 bit prime field" }, { 414, &_EC_X9_62_PRIME_239V3.h, 0, "X9.62 curve over a 239 bit prime field" }, { 415, &_EC_X9_62_PRIME_256V1.h, EC_GFp_nistz256_method, "X9.62/SECG curve over a 256 bit prime field" }, { 717, &_EC_SECG_CHAR2_113R1.h, 0, "SECG curve over a 113 bit binary field" }, { 718, &_EC_SECG_CHAR2_113R2.h, 0, "SECG curve over a 113 bit binary field" }, { 719, &_EC_SECG_CHAR2_131R1.h, 0, "SECG/WTLS curve over a 131 bit binary field" }, { 720, &_EC_SECG_CHAR2_131R2.h, 0, "SECG curve over a 131 bit binary field" },
  { 721, &_EC_NIST_CHAR2_163K.h, 0, "NIST/SECG/WTLS curve over a 163 bit binary field" }, { 722, &_EC_SECG_CHAR2_163R1.h, 0, "SECG curve over a 163 bit binary field" }, { 723, &_EC_NIST_CHAR2_163B.h, 0, "NIST/SECG curve over a 163 bit binary field" }, { 724, &_EC_SECG_CHAR2_193R1.h, 0, "SECG curve over a 193 bit binary field" }, { 725, &_EC_SECG_CHAR2_193R2.h, 0, "SECG curve over a 193 bit binary field" }, { 726, &_EC_NIST_CHAR2_233K.h, 0, "NIST/SECG/WTLS curve over a 233 bit binary field" }, { 727, &_EC_NIST_CHAR2_233B.h, 0, "NIST/SECG/WTLS curve over a 233 bit binary field" }, { 728, &_EC_SECG_CHAR2_239K1.h, 0, "SECG curve over a 239 bit binary field" },
  { 729, &_EC_NIST_CHAR2_283K.h, 0, "NIST/SECG curve over a 283 bit binary field" }, { 730, &_EC_NIST_CHAR2_283B.h, 0, "NIST/SECG curve over a 283 bit binary field" }, { 731, &_EC_NIST_CHAR2_409K.h, 0, "NIST/SECG curve over a 409 bit binary field" }, { 732, &_EC_NIST_CHAR2_409B.h, 0, "NIST/SECG curve over a 409 bit binary field" }, { 733, &_EC_NIST_CHAR2_571K.h, 0, "NIST/SECG curve over a 571 bit binary field" }, { 734, &_EC_NIST_CHAR2_571B.h, 0, "NIST/SECG curve over a 571 bit binary field" }, { 684, &_EC_X9_62_CHAR2_163V1.h, 0, "X9.62 curve over a 163 bit binary field" }, { 685, &_EC_X9_62_CHAR2_163V2.h, 0, "X9.62 curve over a 163 bit binary field" },
  { 686, &_EC_X9_62_CHAR2_163V3.h, 0, "X9.62 curve over a 163 bit binary field" }, { 687, &_EC_X9_62_CHAR2_176V1.h, 0, "X9.62 curve over a 176 bit binary field" }, { 688, &_EC_X9_62_CHAR2_191V1.h, 0, "X9.62 curve over a 191 bit binary field" }, { 689, &_EC_X9_62_CHAR2_191V2.h, 0, "X9.62 curve over a 191 bit binary field" }, { 690, &_EC_X9_62_CHAR2_191V3.h, 0, "X9.62 curve over a 191 bit binary field" }, { 693, &_EC_X9_62_CHAR2_208W1.h, 0, "X9.62 curve over a 208 bit binary field" }, { 694, &_EC_X9_62_CHAR2_239V1.h, 0, "X9.62 curve over a 239 bit binary field" }, { 695, &_EC_X9_62_CHAR2_239V2.h, 0, "X9.62 curve over a 239 bit binary field" },
  { 696, &_EC_X9_62_CHAR2_239V3.h, 0, "X9.62 curve over a 239 bit binary field" }, { 699, &_EC_X9_62_CHAR2_272W1.h, 0, "X9.62 curve over a 272 bit binary field" }, { 700, &_EC_X9_62_CHAR2_304W1.h, 0, "X9.62 curve over a 304 bit binary field" }, { 701, &_EC_X9_62_CHAR2_359V1.h, 0, "X9.62 curve over a 359 bit binary field" }, { 702, &_EC_X9_62_CHAR2_368W1.h, 0, "X9.62 curve over a 368 bit binary field" }, { 703, &_EC_X9_62_CHAR2_431R1.h, 0, "X9.62 curve over a 431 bit binary field" }, { 735, &_EC_WTLS_1.h, 0, "WTLS curve over a 113 bit binary field" }, { 736, &_EC_NIST_CHAR2_163K.h, 0, "NIST/SECG/WTLS curve over a 163 bit binary field" },
  { 737, &_EC_SECG_CHAR2_113R1.h, 0, "SECG curve over a 113 bit binary field" }, { 738, &_EC_X9_62_CHAR2_163V1.h, 0, "X9.62 curve over a 163 bit binary field" }, { 739, &_EC_SECG_PRIME_112R1.h, 0, "SECG/WTLS curve over a 112 bit prime field" }, { 740, &_EC_SECG_PRIME_160R2.h, 0, "SECG/WTLS curve over a 160 bit prime field" }, { 741, &_EC_WTLS_8.h, 0, "WTLS curve over a 112 bit prime field" }, { 742, &_EC_WTLS_9.h, 0, "WTLS curve over a 160 bit prime field" }, { 743, &_EC_NIST_CHAR2_233K.h, 0, "NIST/SECG/WTLS curve over a 233 bit binary field" }, { 744, &_EC_NIST_CHAR2_233B.h, 0, "NIST/SECG/WTLS curve over a 233 bit binary field" },
  { 745, &_EC_WTLS_12.h, 0, "WTLS curve over a 224 bit prime field" }, { 749, &_EC_IPSEC_155_ID3.h, 0, "\x0a\x09IPSec/IKE/Oakley curve #3 over a 155 bit binary field.\x0a\x09Not suitable for ECDSA.\x0a\x09Questionable extension field!" }, { 750, &_EC_IPSEC_185_ID4.h, 0, "\x0a\x09IPSec/IKE/Oakley curve #4 over a 185 bit binary field.\x0a\x09Not suitable for ECDSA.\x0a\x09Questionable extension field!" }, { 921, &_EC_brainpoolP160r1.h, 0, "RFC 5639 curve over a 160 bit prime field" }, { 922, &_EC_brainpoolP160t1.h, 0, "RFC 5639 curve over a 160 bit prime field" }, { 923, &_EC_brainpoolP192r1.h, 0, "RFC 5639 curve over a 192 bit prime field" }, { 924, &_EC_brainpoolP192t1.h, 0, "RFC 5639 curve over a 192 bit prime field" }, { 925, &_EC_brainpoolP224r1.h, 0, "RFC 5639 curve over a 224 bit prime field" },
  { 926, &_EC_brainpoolP224t1.h, 0, "RFC 5639 curve over a 224 bit prime field" }, { 927, &_EC_brainpoolP256r1.h, 0, "RFC 5639 curve over a 256 bit prime field" }, { 928, &_EC_brainpoolP256t1.h, 0, "RFC 5639 curve over a 256 bit prime field" }, { 929, &_EC_brainpoolP320r1.h, 0, "RFC 5639 curve over a 320 bit prime field" }, { 930, &_EC_brainpoolP320t1.h, 0, "RFC 5639 curve over a 320 bit prime field" }, { 931, &_EC_brainpoolP384r1.h, 0, "RFC 5639 curve over a 384 bit prime field" }, { 932, &_EC_brainpoolP384t1.h, 0, "RFC 5639 curve over a 384 bit prime field" }, { 933, &_EC_brainpoolP512r1.h, 0, "RFC 5639 curve over a 512 bit prime field" },
  { 934, &_EC_brainpoolP512t1.h, 0, "RFC 5639 curve over a 512 bit prime field" }, { 1172, &_EC_sm2p256v1.h, 0, "SM2 curve over a 256 bit prime field" }
};

c_fn static const ec_list_element * ec_curve_nid2curve(int nid) {
  size_t i;
  if (nid <= 0)
    return ((void *)0);
  for (i = 0; i < ((sizeof((curve_list))) / (sizeof(((curve_list)[0])))); i++) {
    if (curve_list[i].nid == nid)
      return &curve_list[i];
  }
  return ((void *)0);
}

c_fn static EC_GROUP * ec_group_new_from_data(OSSL_LIB_CTX * libctx, const char * propq, const ec_list_element curve) {
  EC_GROUP * group = ((void *)0);
  EC_POINT * P = ((void *)0);
  BN_CTX * ctx = ((void *)0);
  BIGNUM * p = ((void *)0);
  BIGNUM * a = ((void *)0);
  BIGNUM * b = ((void *)0);
  BIGNUM * x = ((void *)0);
  BIGNUM * y = ((void *)0);
  BIGNUM * order = ((void *)0);
  int ok = 0;
  int seed_len;
  int param_len;
  const EC_METHOD * meth;
  const EC_CURVE_DATA * data;
  const unsigned char * params;
  if (curve.data == ((void *)0))
    return ossl_ec_group_new_ex(libctx, propq, curve.meth != ((void *)0) ? curve.meth() : ((void *)0));
  if ((ctx = BN_CTX_new_ex(libctx)) == ((void *)0)) {
    (ERR_new(), ERR_set_debug("crypto/ec/ec_curve.c", 2876, __func__), ERR_set_error)((16), ((3 | (2 << 18L))), ((void *)0));
    goto err;
  }
  data = curve.data;
  seed_len = data->seed_len;
  param_len = data->param_len;
  params = (const unsigned char *)(data + 1);
  if (curve.meth != ((void *)0)) {
    meth = curve.meth();
    if ((group = ossl_ec_group_new_ex(libctx, propq, meth)) == ((void *)0)) {
      (ERR_new(), ERR_set_debug("crypto/ec/ec_curve.c", 2888, __func__), ERR_set_error)((16), ((16 | (2 << 18L))), ((void *)0));
      goto err;
    }
    if (group->meth->group_full_init != ((void *)0)) {
      if (!group->meth->group_full_init(group, params)) {
        (ERR_new(), ERR_set_debug("crypto/ec/ec_curve.c", 2893, __func__), ERR_set_error)((16), ((16 | (2 << 18L))), ((void *)0));
        goto err;
      }
      EC_GROUP_set_curve_name(group, curve.nid);
      BN_CTX_free(ctx);
      return group;
    }
  }
  params += seed_len;
  if ((p = BN_bin2bn(params + 0 * param_len, param_len, ((void *)0))) == ((void *)0) || (a = BN_bin2bn(params + 1 * param_len, param_len, ((void *)0))) == ((void *)0) || (b = BN_bin2bn(params + 2 * param_len, param_len, ((void *)0))) == ((void *)0)) {
    (ERR_new(), ERR_set_debug("crypto/ec/ec_curve.c", 2907, __func__), ERR_set_error)((16), ((3 | (2 << 18L))), ((void *)0));
    goto err;
  }
  if (group != ((void *)0)) {
    if (group->meth->group_set_curve(group, p, a, b, ctx) == 0) {
      (ERR_new(), ERR_set_debug("crypto/ec/ec_curve.c", 2913, __func__), ERR_set_error)((16), ((16 | (2 << 18L))), ((void *)0));
      goto err;
    }
  } else
    if (data->field_type == 406) {
      if ((group = EC_GROUP_new_curve_GFp(p, a, b, ctx)) == ((void *)0)) {
        (ERR_new(), ERR_set_debug("crypto/ec/ec_curve.c", 2918, __func__), ERR_set_error)((16), ((16 | (2 << 18L))), ((void *)0));
        goto err;
      }
    } else {
      if ((group = EC_GROUP_new_curve_GF2m(p, a, b, ctx)) == ((void *)0)) {
        (ERR_new(), ERR_set_debug("crypto/ec/ec_curve.c", 2927, __func__), ERR_set_error)((16), ((16 | (2 << 18L))), ((void *)0));
        goto err;
      }
    }
  EC_GROUP_set_curve_name(group, curve.nid);
  if ((P = EC_POINT_new(group)) == ((void *)0)) {
    (ERR_new(), ERR_set_debug("crypto/ec/ec_curve.c", 2936, __func__), ERR_set_error)((16), ((16 | (2 << 18L))), ((void *)0));
    goto err;
  }
  if ((x = BN_bin2bn(params + 3 * param_len, param_len, ((void *)0))) == ((void *)0) || (y = BN_bin2bn(params + 4 * param_len, param_len, ((void *)0))) == ((void *)0)) {
    (ERR_new(), ERR_set_debug("crypto/ec/ec_curve.c", 2942, __func__), ERR_set_error)((16), ((3 | (2 << 18L))), ((void *)0));
    goto err;
  }
  if (!EC_POINT_set_affine_coordinates(group, P, x, y, ctx)) {
    (ERR_new(), ERR_set_debug("crypto/ec/ec_curve.c", 2946, __func__), ERR_set_error)((16), ((16 | (2 << 18L))), ((void *)0));
    goto err;
  }
  if ((order = BN_bin2bn(params + 5 * param_len, param_len, ((void *)0))) == ((void *)0) || !BN_set_word(x, (BN_ULONG)data->cofactor)) {
    (ERR_new(), ERR_set_debug("crypto/ec/ec_curve.c", 2951, __func__), ERR_set_error)((16), ((3 | (2 << 18L))), ((void *)0));
    goto err;
  }
  if (!EC_GROUP_set_generator(group, P, order, x)) {
    (ERR_new(), ERR_set_debug("crypto/ec/ec_curve.c", 2955, __func__), ERR_set_error)((16), ((16 | (2 << 18L))), ((void *)0));
    goto err;
  }
  if (seed_len) {
    if (!EC_GROUP_set_seed(group, params - seed_len, seed_len)) {
      (ERR_new(), ERR_set_debug("crypto/ec/ec_curve.c", 2960, __func__), ERR_set_error)((16), ((16 | (2 << 18L))), ((void *)0));
      goto err;
    }
  }
  if (EC_GROUP_get_asn1_flag(group) == 1) {
    ASN1_OBJECT * asn1obj = OBJ_nid2obj(curve.nid);
    if (asn1obj == ((void *)0)) {
      (ERR_new(), ERR_set_debug("crypto/ec/ec_curve.c", 2982, __func__), ERR_set_error)((16), ((8 | (2 << 18L))), ((void *)0));
      goto err;
    }
    if (OBJ_length(asn1obj) == 0)
      EC_GROUP_set_asn1_flag(group, 0);
    ASN1_OBJECT_free(asn1obj);
  }
  ok = 1;
  err:
  if (!ok) {
    EC_GROUP_free(group);
    group = ((void *)0);
  }
  EC_POINT_free(P);
  BN_CTX_free(ctx);
  BN_free(p);
  BN_free(a);
  BN_free(b);
  BN_free(order);
  BN_free(x);
  BN_free(y);
  return group;
}

c_fn EC_GROUP * EC_GROUP_new_by_curve_name_ex(OSSL_LIB_CTX * libctx, const char * propq, int nid) {
  EC_GROUP * ret = ((void *)0);
  const ec_list_element * curve;
  if ((curve = ec_curve_nid2curve(nid)) == ((void *)0) || (ret = ec_group_new_from_data(libctx, propq, *curve)) == ((void *)0)) {
    (ERR_new(), ERR_set_debug("crypto/ec/ec_curve.c", 3027, __func__), ERR_set_error)(16, 129, "name=%s", OBJ_nid2sn(nid));
    return ((void *)0);
  }
  return ret;
}

c_fn EC_GROUP * EC_GROUP_new_by_curve_name(int nid) {
  return EC_GROUP_new_by_curve_name_ex(((void *)0), ((void *)0), nid);
}

c_fn size_t EC_get_builtin_curves(EC_builtin_curve * r, size_t nitems) {
  size_t i;
  size_t min;
  if (r == ((void *)0) || nitems == 0)
    return ((sizeof((curve_list))) / (sizeof(((curve_list)[0]))));
  min = nitems < ((sizeof((curve_list))) / (sizeof(((curve_list)[0])))) ? nitems : ((sizeof((curve_list))) / (sizeof(((curve_list)[0]))));
  for (i = 0; i < min; i++) {
    r[i].nid = curve_list[i].nid;
    r[i].comment = curve_list[i].comment;
  }
  return ((sizeof((curve_list))) / (sizeof(((curve_list)[0]))));
}

c_fn const char * EC_curve_nid2nist(int nid) {
  return ossl_ec_curve_nid2nist_int(nid);
}

c_fn int EC_curve_nist2nid(const char * name) {
  return ossl_ec_curve_nist2nid_int(name);
}

c_fn int ossl_ec_curve_nid_from_params(const EC_GROUP * group, BN_CTX * ctx) {
  int ret = -1;
  int nid;
  int len;
  int field_type;
  int param_len;
  size_t i;
  size_t seed_len;
  const unsigned char * seed;
  const unsigned char * params_seed;
  const unsigned char * params;
  unsigned char * param_bytes = ((void *)0);
  const EC_CURVE_DATA * data;
  const EC_POINT * generator = ((void *)0);
  const BIGNUM * cofactor = ((void *)0);
  BIGNUM * bn[6] = { ((void *)0), ((void *)0), ((void *)0), ((void *)0), ((void *)0), ((void *)0) };
  nid = EC_GROUP_get_curve_name(group);
  field_type = EC_GROUP_get_field_type(group);
  seed_len = EC_GROUP_get_seed_len(group);
  seed = EC_GROUP_get0_seed(group);
  cofactor = EC_GROUP_get0_cofactor(group);
  BN_CTX_start(ctx);
  param_len = ((BN_num_bits(group->order) + 7) / 8);
  len = ((BN_num_bits(group->field) + 7) / 8);
  if (len > param_len)
    param_len = len;
  param_bytes = CRYPTO_malloc_array(6, param_len, "crypto/ec/ec_curve.c", 3114);
  if (param_bytes == ((void *)0))
    goto end;
  for (i = 0; i < 6; ++i) {
    if ((bn[i] = BN_CTX_get(ctx)) == ((void *)0))
      goto end;
  }
  if (!(EC_GROUP_get_curve(group, bn[0], bn[1], bn[2], ctx) && ((generator = EC_GROUP_get0_generator(group)) != ((void *)0)) && EC_POINT_get_affine_coordinates(group, generator, bn[3], bn[4], ctx) && EC_GROUP_get_order(group, bn[5], ctx)))
    goto end;
  for (i = 0; i < 6; ++i) {
    if (BN_bn2binpad(bn[i], &param_bytes[i * param_len], param_len) <= 0)
      goto end;
  }
  for (i = 0; i < ((sizeof((curve_list))) / (sizeof(((curve_list)[0])))); i++) {
    const ec_list_element curve = curve_list[i];
    data = curve.data;
    params_seed = (const unsigned char *)(data + 1);
    params = params_seed + data->seed_len;
    if (data->field_type == field_type && param_len == data->param_len && (nid <= 0 || nid == curve.nid) && (cofactor == ((void *)0) || BN_is_zero(cofactor) || BN_is_word(cofactor, (BN_ULONG)curve.data->cofactor)) && (data->seed_len == 0 || seed_len == 0 || ((size_t)data->seed_len == seed_len && memcmp(params_seed, seed, seed_len) == 0)) && memcmp(param_bytes, params, param_len * 6) == 0) {
      ret = curve.nid;
      goto end;
    }
  }
  ret = 0;
  end:
  CRYPTO_free(param_bytes, "crypto/ec/ec_curve.c", 3175);
  BN_CTX_end(ctx);
  return ret;
}

c_tu_end sourceTU

end OpenSSL.CryptoEc.EcCurve
