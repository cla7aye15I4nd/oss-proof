import C99.DSL

set_option maxRecDepth 2000000
set_option maxHeartbeats 0

namespace OpenSSL.CryptoSm2.Sm2Crypt

open C99

c_tu_begin sourceTU "crypto/sm2/sm2_crypt.c"


c_typedef unsigned char __uint8_t;

c_typedef __uint8_t uint8_t;

c_typedef unsigned long size_t;

c_fwd struct asn1_string_st;

c_typedef struct asn1_string_st ASN1_OCTET_STRING;

c_typedef struct asn1_string_st ASN1_STRING;

c_fwd struct ASN1_ITEM_st;

c_typedef struct ASN1_ITEM_st ASN1_ITEM;

c_fwd struct bignum_st;

c_typedef struct bignum_st BIGNUM;

c_fwd struct bignum_ctx;

c_typedef struct bignum_ctx BN_CTX;

c_fwd struct evp_md_st;

c_typedef struct evp_md_st EVP_MD;

c_fwd struct evp_md_ctx_st;

c_typedef struct evp_md_ctx_st EVP_MD_CTX;

c_fwd struct ec_key_st;

c_typedef struct ec_key_st EC_KEY;

c_fwd struct ossl_lib_ctx_st;

c_typedef struct ossl_lib_ctx_st OSSL_LIB_CTX;

c_pp "void * CRYPTO_zalloc(size_t, const char *, int) __attribute__((malloc));"
c_proto void * CRYPTO_zalloc(size_t num, const char * file, int line);

c_pp "void * CRYPTO_calloc(size_t, size_t, const char *, int) __attribute__((malloc));"
c_proto void * CRYPTO_calloc(size_t num, size_t size, const char * file, int line);

c_proto void CRYPTO_free(void * ptr, const char * file, int line);

c_proto int CRYPTO_memcmp(const void * in_a, const void * in_b, size_t len);

c_proto BN_CTX * BN_CTX_new_ex(OSSL_LIB_CTX * ctx);

c_proto void BN_CTX_free(BN_CTX * c);

c_proto void BN_CTX_start(BN_CTX * ctx);

c_proto BIGNUM * BN_CTX_get(BN_CTX * ctx);

c_proto void BN_CTX_end(BN_CTX * ctx);

c_proto int BN_priv_rand_range_ex(BIGNUM * r, const BIGNUM * range, unsigned int strength, BN_CTX * ctx);

c_proto int BN_num_bits(const BIGNUM * a);

c_proto int BN_bn2binpad(const BIGNUM * a, unsigned char * to, int tolen);

c_fwd struct ASN1_TEMPLATE_st;

c_typedef struct ASN1_TEMPLATE_st ASN1_TEMPLATE;

c_fwd struct ASN1_VALUE_st;

c_typedef struct ASN1_VALUE_st ASN1_VALUE;

c_typedef_fn const ASN1_ITEM * ASN1_ITEM_EXP(void);

c_proto size_t ASN1_STRING_get_length(const ASN1_STRING * x);

c_proto const unsigned char * ASN1_STRING_get0_data(const ASN1_STRING * x);

c_proto extern ASN1_OCTET_STRING * ASN1_OCTET_STRING_new(void);

c_proto extern void ASN1_OCTET_STRING_free(ASN1_OCTET_STRING * a);

c_proto extern const ASN1_ITEM * ASN1_OCTET_STRING_it(void);

c_proto int ASN1_OCTET_STRING_set(ASN1_OCTET_STRING * str, const unsigned char * data, int len);

c_proto int ASN1_object_size(int constructed, int length, int tag);

c_proto ASN1_VALUE * ASN1_item_new(const ASN1_ITEM * it);

c_proto void ASN1_item_free(ASN1_VALUE * val, const ASN1_ITEM * it);

c_proto ASN1_VALUE * ASN1_item_d2i(ASN1_VALUE * * val, const unsigned char * * in, long len, const ASN1_ITEM * it);

c_proto int ASN1_item_i2d(const ASN1_VALUE * val, unsigned char * * out, const ASN1_ITEM * it);

c_fwd struct ec_group_st;

c_typedef struct ec_group_st EC_GROUP;

c_fwd struct ec_point_st;

c_typedef struct ec_point_st EC_POINT;

c_proto const BIGNUM * EC_GROUP_get0_order(const EC_GROUP * group);

c_proto const BIGNUM * EC_GROUP_get0_field(const EC_GROUP * group);

c_proto EC_POINT * EC_POINT_new(const EC_GROUP * group);

c_proto void EC_POINT_free(EC_POINT * point);

c_proto int EC_POINT_set_affine_coordinates(const EC_GROUP * group, EC_POINT * p, const BIGNUM * x, const BIGNUM * y, BN_CTX * ctx);

c_proto int EC_POINT_get_affine_coordinates(const EC_GROUP * group, const EC_POINT * p, BIGNUM * x, BIGNUM * y, BN_CTX * ctx);

c_proto int EC_POINT_mul(const EC_GROUP * group, EC_POINT * r, const BIGNUM * n, const EC_POINT * q, const BIGNUM * m, BN_CTX * ctx);

c_proto extern const EC_GROUP * EC_KEY_get0_group(const EC_KEY * key);

c_proto extern const BIGNUM * EC_KEY_get0_private_key(const EC_KEY * key);

c_proto extern const EC_POINT * EC_KEY_get0_public_key(const EC_KEY * key);

c_pp "extern void * memset(void *, int, size_t) __attribute__((nothrow, nonnull(1)));"
c_proto extern void * memset(void * __s, int __c, size_t __n);

c_proto const char * EVP_MD_get0_name(const EVP_MD * md);

c_proto int EVP_MD_get_size(const EVP_MD * md);

c_proto EVP_MD_CTX * EVP_MD_CTX_new(void);

c_proto void EVP_MD_CTX_free(EVP_MD_CTX * ctx);

c_proto int EVP_DigestUpdate(EVP_MD_CTX * ctx, const void * d, size_t cnt);

c_proto int EVP_DigestInit(EVP_MD_CTX * ctx, const EVP_MD * type);

c_proto int EVP_DigestFinal(EVP_MD_CTX * ctx, unsigned char * md, unsigned int * s);

c_proto EVP_MD * EVP_MD_fetch(OSSL_LIB_CTX * ctx, const char * algorithm, const char * properties);

c_proto void EVP_MD_free(EVP_MD * md);

c_proto int ossl_ecdh_kdf_X9_63(unsigned char * out, size_t outlen, const unsigned char * Z, size_t Zlen, const unsigned char * sinfo, size_t sinfolen, const EVP_MD * md, OSSL_LIB_CTX * libctx, const char * propq);

c_proto OSSL_LIB_CTX * ossl_ec_key_get_libctx(const EC_KEY * eckey);

c_proto const char * ossl_ec_key_get0_propq(const EC_KEY * eckey);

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

c_proto extern const ASN1_ITEM * BIGNUM_it(void);

c_fwd struct SM2_Ciphertext_st;

c_typedef struct SM2_Ciphertext_st SM2_Ciphertext;

c_proto extern SM2_Ciphertext * SM2_Ciphertext_new(void);

c_proto extern void SM2_Ciphertext_free(SM2_Ciphertext * a);

c_proto extern SM2_Ciphertext * d2i_SM2_Ciphertext(SM2_Ciphertext * * a, const unsigned char * * in, long len);

c_proto extern int i2d_SM2_Ciphertext(const SM2_Ciphertext * a, unsigned char * * out);

c_proto extern const ASN1_ITEM * SM2_Ciphertext_it(void);

c_struct SM2_Ciphertext_st {
  BIGNUM * C1x;
  BIGNUM * C1y;
  ASN1_OCTET_STRING * C3;
  ASN1_OCTET_STRING * C2;
};

c_global static const ASN1_TEMPLATE SM2_Ciphertext_seq_tt[4] = { { (0), (0), __builtin_offsetof(SM2_Ciphertext, C1x), "C1x", (BIGNUM_it) }, { (0), (0), __builtin_offsetof(SM2_Ciphertext, C1y), "C1y", (BIGNUM_it) }, { (0), (0), __builtin_offsetof(SM2_Ciphertext, C3), "C3", (ASN1_OCTET_STRING_it) }, { (0), (0), __builtin_offsetof(SM2_Ciphertext, C2), "C2", (ASN1_OCTET_STRING_it) } };

c_fn const ASN1_ITEM * SM2_Ciphertext_it(void) {
  static const ASN1_ITEM local_it = { 1, 16, SM2_Ciphertext_seq_tt, (sizeof((SM2_Ciphertext_seq_tt))) / (sizeof(ASN1_TEMPLATE)), ((void *)0), (sizeof(SM2_Ciphertext)), "SM2_Ciphertext" };
  return &local_it;
}

c_fn SM2_Ciphertext * d2i_SM2_Ciphertext(SM2_Ciphertext * * a, const unsigned char * * in, long len) {
  return (SM2_Ciphertext *)ASN1_item_d2i((ASN1_VALUE * *)a, in, len, (SM2_Ciphertext_it()));
}

c_fn int i2d_SM2_Ciphertext(const SM2_Ciphertext * a, unsigned char * * out) {
  return ASN1_item_i2d((const ASN1_VALUE *)a, out, (SM2_Ciphertext_it()));
}

c_fn SM2_Ciphertext * SM2_Ciphertext_new(void) {
  return (SM2_Ciphertext *)ASN1_item_new((SM2_Ciphertext_it()));
}

c_fn void SM2_Ciphertext_free(SM2_Ciphertext * a) {
  ASN1_item_free((ASN1_VALUE *)a, (SM2_Ciphertext_it()));
}

c_fn static int ec_field_size(const EC_GROUP * group) {
  const BIGNUM * p = EC_GROUP_get0_field(group);
  if (p == ((void *)0))
    return 0;
  return ((BN_num_bits(p) + 7) / 8);
}

c_fn static int is_all_zeros(const unsigned char * msg, size_t msglen) {
  unsigned char re = 0;
  size_t i;
  for (i = 0; i < msglen; i++) {
    re |= msg[i];
  }
  return re == 0 ? 1 : 0;
}

c_fn int ossl_sm2_plaintext_size(const unsigned char * ct, size_t ct_size, size_t * pt_size) {
  struct SM2_Ciphertext_st * sm2_ctext = ((void *)0);
  sm2_ctext = d2i_SM2_Ciphertext(((void *)0), &ct, (long)ct_size);
  if (sm2_ctext == ((void *)0)) {
    (ERR_new(), ERR_set_debug("crypto/sm2/sm2_crypt.c", 77, __func__), ERR_set_error)((53), (104), ((void *)0));
    return 0;
  }
  *pt_size = ASN1_STRING_get_length(sm2_ctext->C2);
  SM2_Ciphertext_free(sm2_ctext);
  return 1;
}

c_fn int ossl_sm2_ciphertext_size(const EC_KEY * key, const EVP_MD * digest, size_t msg_len, size_t * ct_size) {
  const int field_size = ec_field_size(EC_KEY_get0_group(key));
  const int md_size = EVP_MD_get_size(digest);
  int sz;
  if (field_size == 0 || md_size <= 0 || msg_len > 2147483647 / 2)
    return 0;
  sz = 2 * ASN1_object_size(0, field_size + 1, 2) + ASN1_object_size(0, md_size, 4) + ASN1_object_size(0, (int)msg_len, 4);
  *ct_size = (size_t)ASN1_object_size(1, sz, 16);
  return 1;
}

c_fn int ossl_sm2_encrypt(const EC_KEY * key, const EVP_MD * digest, const uint8_t * msg, size_t msg_len, uint8_t * ciphertext_buf, size_t * ciphertext_len) {
  int rc = 0;
  int ciphertext_leni;
  size_t i;
  BN_CTX * ctx = ((void *)0);
  BIGNUM * k = ((void *)0);
  BIGNUM * x1 = ((void *)0);
  BIGNUM * y1 = ((void *)0);
  BIGNUM * x2 = ((void *)0);
  BIGNUM * y2 = ((void *)0);
  EVP_MD_CTX * hash = EVP_MD_CTX_new();
  struct SM2_Ciphertext_st ctext_struct;
  const EC_GROUP * group = EC_KEY_get0_group(key);
  const BIGNUM * order = EC_GROUP_get0_order(group);
  const EC_POINT * P = EC_KEY_get0_public_key(key);
  EC_POINT * kG = ((void *)0);
  EC_POINT * kP = ((void *)0);
  uint8_t * msg_mask = ((void *)0);
  uint8_t * x2y2 = ((void *)0);
  uint8_t * C3 = ((void *)0);
  int field_size;
  const int C3_size = EVP_MD_get_size(digest);
  EVP_MD * fetched_digest = ((void *)0);
  OSSL_LIB_CTX * libctx = ossl_ec_key_get_libctx(key);
  const char * propq = ossl_ec_key_get0_propq(key);
  ctext_struct.C2 = ((void *)0);
  ctext_struct.C3 = ((void *)0);
  if (msg_len > 2147483647 / 2) {
    (ERR_new(), ERR_set_debug("crypto/sm2/sm2_crypt.c", 141, __func__), ERR_set_error)((53), ((262 | (2 << 18L))), ((void *)0));
    goto done;
  }
  if (hash == ((void *)0) || C3_size <= 0) {
    (ERR_new(), ERR_set_debug("crypto/sm2/sm2_crypt.c", 146, __func__), ERR_set_error)((53), ((259 | ((1 << 18L) | (2 << 18L)))), ((void *)0));
    goto done;
  }
  field_size = ec_field_size(group);
  if (field_size == 0) {
    (ERR_new(), ERR_set_debug("crypto/sm2/sm2_crypt.c", 152, __func__), ERR_set_error)((53), ((259 | ((1 << 18L) | (2 << 18L)))), ((void *)0));
    goto done;
  }
  kG = EC_POINT_new(group);
  kP = EC_POINT_new(group);
  if (kG == ((void *)0) || kP == ((void *)0)) {
    (ERR_new(), ERR_set_debug("crypto/sm2/sm2_crypt.c", 159, __func__), ERR_set_error)((53), ((16 | (2 << 18L))), ((void *)0));
    goto done;
  }
  ctx = BN_CTX_new_ex(libctx);
  if (ctx == ((void *)0)) {
    (ERR_new(), ERR_set_debug("crypto/sm2/sm2_crypt.c", 164, __func__), ERR_set_error)((53), ((3 | (2 << 18L))), ((void *)0));
    goto done;
  }
  BN_CTX_start(ctx);
  k = BN_CTX_get(ctx);
  x1 = BN_CTX_get(ctx);
  x2 = BN_CTX_get(ctx);
  y1 = BN_CTX_get(ctx);
  y2 = BN_CTX_get(ctx);
  if (y2 == ((void *)0)) {
    (ERR_new(), ERR_set_debug("crypto/sm2/sm2_crypt.c", 176, __func__), ERR_set_error)((53), ((3 | (2 << 18L))), ((void *)0));
    goto done;
  }
  x2y2 = CRYPTO_calloc(2, field_size, "crypto/sm2/sm2_crypt.c", 180);
  C3 = CRYPTO_zalloc(C3_size, "crypto/sm2/sm2_crypt.c", 181);
  if (x2y2 == ((void *)0) || C3 == ((void *)0))
    goto done;
  memset(ciphertext_buf, 0, *ciphertext_len);
  msg_mask = CRYPTO_zalloc(msg_len, "crypto/sm2/sm2_crypt.c", 188);
  if (msg_mask == ((void *)0))
    goto done;
  again:
  if (!BN_priv_rand_range_ex(k, order, 0, ctx)) {
    (ERR_new(), ERR_set_debug("crypto/sm2/sm2_crypt.c", 194, __func__), ERR_set_error)((53), ((259 | ((1 << 18L) | (2 << 18L)))), ((void *)0));
    goto done;
  }
  if (!EC_POINT_mul(group, kG, k, ((void *)0), ((void *)0), ctx) || !EC_POINT_get_affine_coordinates(group, kG, x1, y1, ctx) || !EC_POINT_mul(group, kP, ((void *)0), P, k, ctx) || !EC_POINT_get_affine_coordinates(group, kP, x2, y2, ctx)) {
    (ERR_new(), ERR_set_debug("crypto/sm2/sm2_crypt.c", 202, __func__), ERR_set_error)((53), ((16 | (2 << 18L))), ((void *)0));
    goto done;
  }
  if (BN_bn2binpad(x2, x2y2, field_size) < 0 || BN_bn2binpad(y2, x2y2 + field_size, field_size) < 0) {
    (ERR_new(), ERR_set_debug("crypto/sm2/sm2_crypt.c", 208, __func__), ERR_set_error)((53), ((259 | ((1 << 18L) | (2 << 18L)))), ((void *)0));
    goto done;
  }
  if (!ossl_ecdh_kdf_X9_63(msg_mask, msg_len, x2y2, 2 * field_size, ((void *)0), 0, digest, libctx, propq)) {
    (ERR_new(), ERR_set_debug("crypto/sm2/sm2_crypt.c", 215, __func__), ERR_set_error)((53), ((6 | (2 << 18L))), ((void *)0));
    goto done;
  }
  if (is_all_zeros(msg_mask, msg_len)) {
    memset(x2y2, 0, 2 * field_size);
    goto again;
  }
  for (i = 0; i != msg_len; ++i)
    msg_mask[i] ^= msg[i];
  fetched_digest = EVP_MD_fetch(libctx, EVP_MD_get0_name(digest), propq);
  if (fetched_digest == ((void *)0)) {
    (ERR_new(), ERR_set_debug("crypto/sm2/sm2_crypt.c", 229, __func__), ERR_set_error)((53), ((259 | ((1 << 18L) | (2 << 18L)))), ((void *)0));
    goto done;
  }
  if (EVP_DigestInit(hash, fetched_digest) == 0 || EVP_DigestUpdate(hash, x2y2, field_size) == 0 || EVP_DigestUpdate(hash, msg, msg_len) == 0 || EVP_DigestUpdate(hash, x2y2 + field_size, field_size) == 0 || EVP_DigestFinal(hash, C3, ((void *)0)) == 0) {
    (ERR_new(), ERR_set_debug("crypto/sm2/sm2_crypt.c", 237, __func__), ERR_set_error)((53), ((6 | (2 << 18L))), ((void *)0));
    goto done;
  }
  ctext_struct.C1x = x1;
  ctext_struct.C1y = y1;
  ctext_struct.C3 = ASN1_OCTET_STRING_new();
  ctext_struct.C2 = ASN1_OCTET_STRING_new();
  if (ctext_struct.C3 == ((void *)0) || ctext_struct.C2 == ((void *)0)) {
    (ERR_new(), ERR_set_debug("crypto/sm2/sm2_crypt.c", 247, __func__), ERR_set_error)((53), ((13 | (2 << 18L))), ((void *)0));
    goto done;
  }
  if (!ASN1_OCTET_STRING_set(ctext_struct.C3, C3, C3_size) || !ASN1_OCTET_STRING_set(ctext_struct.C2, msg_mask, (int)msg_len)) {
    (ERR_new(), ERR_set_debug("crypto/sm2/sm2_crypt.c", 252, __func__), ERR_set_error)((53), ((259 | ((1 << 18L) | (2 << 18L)))), ((void *)0));
    goto done;
  }
  ciphertext_leni = i2d_SM2_Ciphertext(&ctext_struct, ((void *)0));
  if (ciphertext_leni < 0) {
    (ERR_new(), ERR_set_debug("crypto/sm2/sm2_crypt.c", 259, __func__), ERR_set_error)((53), ((259 | ((1 << 18L) | (2 << 18L)))), ((void *)0));
    goto done;
  }
  if (*ciphertext_len < (size_t)ciphertext_leni) {
    (ERR_new(), ERR_set_debug("crypto/sm2/sm2_crypt.c", 264, __func__), ERR_set_error)((53), (107), ((void *)0));
    goto done;
  }
  ciphertext_leni = i2d_SM2_Ciphertext(&ctext_struct, &ciphertext_buf);
  if (ciphertext_leni < 0) {
    (ERR_new(), ERR_set_debug("crypto/sm2/sm2_crypt.c", 270, __func__), ERR_set_error)((53), ((259 | ((1 << 18L) | (2 << 18L)))), ((void *)0));
    goto done;
  }
  *ciphertext_len = (size_t)ciphertext_leni;
  rc = 1;
  done:
  EVP_MD_free(fetched_digest);
  ASN1_OCTET_STRING_free(ctext_struct.C2);
  ASN1_OCTET_STRING_free(ctext_struct.C3);
  CRYPTO_free(msg_mask, "crypto/sm2/sm2_crypt.c", 281);
  CRYPTO_free(x2y2, "crypto/sm2/sm2_crypt.c", 282);
  CRYPTO_free(C3, "crypto/sm2/sm2_crypt.c", 283);
  EVP_MD_CTX_free(hash);
  BN_CTX_end(ctx);
  BN_CTX_free(ctx);
  EC_POINT_free(kG);
  EC_POINT_free(kP);
  return rc;
}

c_fn int ossl_sm2_decrypt(const EC_KEY * key, const EVP_MD * digest, const uint8_t * ciphertext, size_t ciphertext_len, uint8_t * ptext_buf, size_t * ptext_len) {
  int rc = 0;
  int i;
  BN_CTX * ctx = ((void *)0);
  const EC_GROUP * group = EC_KEY_get0_group(key);
  EC_POINT * C1 = ((void *)0);
  struct SM2_Ciphertext_st * sm2_ctext = ((void *)0);
  BIGNUM * x2 = ((void *)0);
  BIGNUM * y2 = ((void *)0);
  uint8_t * x2y2 = ((void *)0);
  uint8_t * computed_C3 = ((void *)0);
  const int field_size = ec_field_size(group);
  const int hash_size = EVP_MD_get_size(digest);
  uint8_t * msg_mask = ((void *)0);
  const uint8_t * C2 = ((void *)0);
  const uint8_t * C3 = ((void *)0);
  size_t c3_len;
  size_t msg_len = 0;
  EVP_MD_CTX * hash = ((void *)0);
  OSSL_LIB_CTX * libctx = ossl_ec_key_get_libctx(key);
  const char * propq = ossl_ec_key_get0_propq(key);
  if (field_size == 0 || hash_size <= 0 || ciphertext_len > 9223372036854775807L)
    goto done;
  memset(ptext_buf, 255, *ptext_len);
  sm2_ctext = d2i_SM2_Ciphertext(((void *)0), &ciphertext, (long)ciphertext_len);
  if (sm2_ctext == ((void *)0)) {
    (ERR_new(), ERR_set_debug("crypto/sm2/sm2_crypt.c", 325, __func__), ERR_set_error)((53), (100), ((void *)0));
    goto done;
  }
  msg_len = ASN1_STRING_get_length(sm2_ctext->C2);
  if (msg_len > 2147483647)
    goto done;
  c3_len = ASN1_STRING_get_length(sm2_ctext->C3);
  if (c3_len > 2147483647 || c3_len != (size_t)hash_size) {
    (ERR_new(), ERR_set_debug("crypto/sm2/sm2_crypt.c", 335, __func__), ERR_set_error)((53), (104), ((void *)0));
    goto done;
  }
  C2 = ASN1_STRING_get0_data(sm2_ctext->C2);
  C3 = ASN1_STRING_get0_data(sm2_ctext->C3);
  if (*ptext_len < (size_t)msg_len) {
    (ERR_new(), ERR_set_debug("crypto/sm2/sm2_crypt.c", 342, __func__), ERR_set_error)((53), (107), ((void *)0));
    goto done;
  }
  ctx = BN_CTX_new_ex(libctx);
  if (ctx == ((void *)0)) {
    (ERR_new(), ERR_set_debug("crypto/sm2/sm2_crypt.c", 348, __func__), ERR_set_error)((53), ((3 | (2 << 18L))), ((void *)0));
    goto done;
  }
  BN_CTX_start(ctx);
  x2 = BN_CTX_get(ctx);
  y2 = BN_CTX_get(ctx);
  if (y2 == ((void *)0)) {
    (ERR_new(), ERR_set_debug("crypto/sm2/sm2_crypt.c", 357, __func__), ERR_set_error)((53), ((3 | (2 << 18L))), ((void *)0));
    goto done;
  }
  msg_mask = CRYPTO_zalloc(msg_len, "crypto/sm2/sm2_crypt.c", 361);
  x2y2 = CRYPTO_calloc(2, field_size, "crypto/sm2/sm2_crypt.c", 362);
  computed_C3 = CRYPTO_zalloc(hash_size, "crypto/sm2/sm2_crypt.c", 363);
  if (msg_mask == ((void *)0) || x2y2 == ((void *)0) || computed_C3 == ((void *)0))
    goto done;
  C1 = EC_POINT_new(group);
  if (C1 == ((void *)0)) {
    (ERR_new(), ERR_set_debug("crypto/sm2/sm2_crypt.c", 370, __func__), ERR_set_error)((53), ((16 | (2 << 18L))), ((void *)0));
    goto done;
  }
  if (!EC_POINT_set_affine_coordinates(group, C1, sm2_ctext->C1x, sm2_ctext->C1y, ctx) || !EC_POINT_mul(group, C1, ((void *)0), C1, EC_KEY_get0_private_key(key), ctx) || !EC_POINT_get_affine_coordinates(group, C1, x2, y2, ctx)) {
    (ERR_new(), ERR_set_debug("crypto/sm2/sm2_crypt.c", 379, __func__), ERR_set_error)((53), ((16 | (2 << 18L))), ((void *)0));
    goto done;
  }
  if (BN_bn2binpad(x2, x2y2, field_size) < 0 || BN_bn2binpad(y2, x2y2 + field_size, field_size) < 0 || !ossl_ecdh_kdf_X9_63(msg_mask, (int)msg_len, x2y2, 2 * field_size, ((void *)0), 0, digest, libctx, propq)) {
    (ERR_new(), ERR_set_debug("crypto/sm2/sm2_crypt.c", 387, __func__), ERR_set_error)((53), ((259 | ((1 << 18L) | (2 << 18L)))), ((void *)0));
    goto done;
  }
  if (is_all_zeros(msg_mask, msg_len)) {
    (ERR_new(), ERR_set_debug("crypto/sm2/sm2_crypt.c", 392, __func__), ERR_set_error)((53), (104), ((void *)0));
    goto done;
  }
  for (i = 0; i != (int)msg_len; ++i)
    ptext_buf[i] = C2[i] ^ msg_mask[i];
  hash = EVP_MD_CTX_new();
  if (hash == ((void *)0)) {
    (ERR_new(), ERR_set_debug("crypto/sm2/sm2_crypt.c", 401, __func__), ERR_set_error)((53), ((6 | (2 << 18L))), ((void *)0));
    goto done;
  }
  if (!EVP_DigestInit(hash, digest) || !EVP_DigestUpdate(hash, x2y2, field_size) || !EVP_DigestUpdate(hash, ptext_buf, (int)msg_len) || !EVP_DigestUpdate(hash, x2y2 + field_size, field_size) || !EVP_DigestFinal(hash, computed_C3, ((void *)0))) {
    (ERR_new(), ERR_set_debug("crypto/sm2/sm2_crypt.c", 410, __func__), ERR_set_error)((53), ((6 | (2 << 18L))), ((void *)0));
    goto done;
  }
  if (CRYPTO_memcmp(computed_C3, C3, hash_size) != 0) {
    (ERR_new(), ERR_set_debug("crypto/sm2/sm2_crypt.c", 415, __func__), ERR_set_error)((53), (102), ((void *)0));
    goto done;
  }
  rc = 1;
  *ptext_len = (int)msg_len;
  done:
  if (rc == 0)
    memset(ptext_buf, 0, *ptext_len);
  CRYPTO_free(msg_mask, "crypto/sm2/sm2_crypt.c", 426);
  CRYPTO_free(x2y2, "crypto/sm2/sm2_crypt.c", 427);
  CRYPTO_free(computed_C3, "crypto/sm2/sm2_crypt.c", 428);
  EC_POINT_free(C1);
  BN_CTX_end(ctx);
  BN_CTX_free(ctx);
  SM2_Ciphertext_free(sm2_ctext);
  EVP_MD_CTX_free(hash);
  return rc;
}

c_tu_end sourceTU

end OpenSSL.CryptoSm2.Sm2Crypt
