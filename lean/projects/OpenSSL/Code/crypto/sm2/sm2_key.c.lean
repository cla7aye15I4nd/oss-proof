import C99.DSL

set_option maxRecDepth 2000000
set_option maxHeartbeats 0

namespace OpenSSL.CryptoSm2.Sm2Key

open C99

c_tu_begin sourceTU "crypto/sm2/sm2_key.c"

c_fwd struct bignum_st;

c_typedef struct bignum_st BIGNUM;

c_fwd struct ec_key_st;

c_typedef struct ec_key_st EC_KEY;

c_proto void ERR_new(void);

c_proto void ERR_set_debug(const char * file, int line, const char * func);

c_proto void ERR_set_error(int lib, int reason, const char * fmt, ...);

c_typedef unsigned long BN_ULONG;

c_proto const BIGNUM * BN_value_one(void);

c_proto int BN_sub_word(BIGNUM * a, BN_ULONG w);

c_proto int BN_cmp(const BIGNUM * a, const BIGNUM * b);

c_proto void BN_free(BIGNUM * a);

c_proto BIGNUM * BN_dup(const BIGNUM * a);

c_fwd struct ec_group_st;

c_typedef struct ec_group_st EC_GROUP;

c_proto const BIGNUM * EC_GROUP_get0_order(const EC_GROUP * group);

c_proto extern const EC_GROUP * EC_KEY_get0_group(const EC_KEY * key);

c_proto extern const BIGNUM * EC_KEY_get0_private_key(const EC_KEY * key);

c_fn int ossl_sm2_key_private_check(const EC_KEY * eckey) {
  int ret = 0;
  BIGNUM * max = ((void *)0);
  const EC_GROUP * group = ((void *)0);
  const BIGNUM * priv_key = ((void *)0);
  const BIGNUM * order = ((void *)0);
  if (eckey == ((void *)0) || (group = EC_KEY_get0_group(eckey)) == ((void *)0) || (priv_key = EC_KEY_get0_private_key(eckey)) == ((void *)0) || (order = EC_GROUP_get0_order(group)) == ((void *)0)) {
    (ERR_new(), ERR_set_debug("crypto/sm2/sm2_key.c", 33, __func__), ERR_set_error)((53), ((258 | ((1 << 18L) | (2 << 18L)))), ((void *)0));
    return 0;
  }
  max = BN_dup(order);
  if (max == ((void *)0) || !BN_sub_word(max, 1))
    goto end;
  if (BN_cmp(priv_key, BN_value_one()) < 0 || BN_cmp(priv_key, max) >= 0) {
    (ERR_new(), ERR_set_debug("crypto/sm2/sm2_key.c", 43, __func__), ERR_set_error)((53), (113), ((void *)0));
    goto end;
  }
  ret = 1;
  end:
  BN_free(max);
  return ret;
}

c_tu_end sourceTU

end OpenSSL.CryptoSm2.Sm2Key
