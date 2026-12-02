import C99.DSL

set_option maxRecDepth 2000000
set_option maxHeartbeats 0

namespace OpenSSL.CryptoBn.BnKron

open C99

c_tu_begin sourceTU "crypto/bn/bn_kron.c"

c_fwd struct bignum_st;

c_typedef struct bignum_st BIGNUM;

c_fwd struct bignum_ctx;

c_typedef struct bignum_ctx BN_CTX;

c_typedef unsigned long BN_ULONG;

c_proto int BN_abs_is_word(const BIGNUM * a, const BN_ULONG w);

c_proto int BN_is_zero(const BIGNUM * a);

c_proto int BN_is_one(const BIGNUM * a);

c_proto int BN_is_odd(const BIGNUM * a);

c_proto void BN_CTX_start(BN_CTX * ctx);

c_proto BIGNUM * BN_CTX_get(BN_CTX * ctx);

c_proto void BN_CTX_end(BN_CTX * ctx);

c_proto BIGNUM * BN_copy(BIGNUM * a, const BIGNUM * b);

c_proto int BN_nnmod(BIGNUM * r, const BIGNUM * a, const BIGNUM * m, BN_CTX * ctx);

c_proto int BN_is_bit_set(const BIGNUM * a, int n);

c_proto int BN_rshift(BIGNUM * r, const BIGNUM * a, int n);

c_struct bignum_st {
  BN_ULONG * d;
  int top;
  int dmax;
  int neg;
  int flags;
};

c_fn int BN_kronecker(const BIGNUM * a, const BIGNUM * b, BN_CTX * ctx) {
  int i;
  int ret = -2;
  int err = 0;
  BIGNUM * A;
  BIGNUM * B;
  BIGNUM * tmp;
  static const int tab[8] = { 0, 1, 0, -1, 0, -1, 0, 1 };
  ;
  ;
  BN_CTX_start(ctx);
  A = BN_CTX_get(ctx);
  B = BN_CTX_get(ctx);
  if (B == ((void *)0))
    goto end;
  err = (BN_copy(A, a) == ((void *)0));
  if (err)
    goto end;
  err = (BN_copy(B, b) == ((void *)0));
  if (err)
    goto end;
  if (BN_is_zero(B)) {
    ret = BN_abs_is_word(A, 1);
    goto end;
  }
  if (!BN_is_odd(A) && !BN_is_odd(B)) {
    ret = 0;
    goto end;
  }
  i = 0;
  while (!BN_is_bit_set(B, i))
    i++;
  err = !BN_rshift(B, B, i);
  if (err)
    goto end;
  if (i & 1) {
    ret = tab[(((A)->top == 0) ? (BN_ULONG)0 : (A)->d[0]) & 7];
  } else {
    ret = 1;
  }
  if (B->neg) {
    B->neg = 0;
    if (A->neg)
      ret = -ret;
  }
  while (1) {
    if (BN_is_zero(A)) {
      ret = BN_is_one(B) ? ret : 0;
      goto end;
    }
    i = 0;
    while (!BN_is_bit_set(A, i))
      i++;
    err = !BN_rshift(A, A, i);
    if (err)
      goto end;
    if (i & 1) {
      ret = ret * tab[(((B)->top == 0) ? (BN_ULONG)0 : (B)->d[0]) & 7];
    }
    if ((A->neg ? ~(((A)->top == 0) ? (BN_ULONG)0 : (A)->d[0]) : (((A)->top == 0) ? (BN_ULONG)0 : (A)->d[0])) & (((B)->top == 0) ? (BN_ULONG)0 : (B)->d[0]) & 2)
      ret = -ret;
    err = !BN_nnmod(B, B, A, ctx);
    if (err)
      goto end;
    tmp = A;
    A = B;
    B = tmp;
    tmp->neg = 0;
  }
  end:
  BN_CTX_end(ctx);
  if (err)
    return -2;
  else
    return ret;
}

c_tu_end sourceTU

end OpenSSL.CryptoBn.BnKron
