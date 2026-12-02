import C99.DSL

set_option maxRecDepth 2000000
set_option maxHeartbeats 0

namespace OpenSSL.CryptoBn.BnGf2m

open C99

c_tu_begin sourceTU "crypto/bn/bn_gf2m.c"


c_typedef unsigned long size_t;

c_fwd struct bignum_st;

c_typedef struct bignum_st BIGNUM;

c_fwd struct bignum_ctx;

c_typedef struct bignum_ctx BN_CTX;

c_pp "void * CRYPTO_malloc_array(size_t, size_t, const char *, int) __attribute__((malloc));"
c_proto void * CRYPTO_malloc_array(size_t num, size_t size, const char * file, int line);

c_proto void CRYPTO_free(void * ptr, const char * file, int line);

c_typedef unsigned long BN_ULONG;

c_proto int BN_abs_is_word(const BIGNUM * a, const BN_ULONG w);

c_proto int BN_is_zero(const BIGNUM * a);

c_proto int BN_is_odd(const BIGNUM * a);

c_proto void BN_zero_ex(BIGNUM * a);

c_proto void BN_CTX_start(BN_CTX * ctx);

c_proto BIGNUM * BN_CTX_get(BN_CTX * ctx);

c_proto void BN_CTX_end(BN_CTX * ctx);

c_proto int BN_priv_rand_ex(BIGNUM * rnd, int bits, int top, int bottom, unsigned int strength, BN_CTX * ctx);

c_proto int BN_num_bits(const BIGNUM * a);

c_proto int BN_num_bits_word(BN_ULONG l);

c_proto BIGNUM * BN_copy(BIGNUM * a, const BIGNUM * b);

c_proto int BN_set_word(BIGNUM * a, BN_ULONG w);

c_proto int BN_is_bit_set(const BIGNUM * a, int n);

c_proto int BN_ucmp(const BIGNUM * a, const BIGNUM * b);

c_proto int BN_set_bit(BIGNUM * a, int n);

c_proto int BN_GF2m_add(BIGNUM * r, const BIGNUM * a, const BIGNUM * b);

c_proto int BN_GF2m_mod(BIGNUM * r, const BIGNUM * a, const BIGNUM * p);

c_proto int BN_GF2m_mod_mul(BIGNUM * r, const BIGNUM * a, const BIGNUM * b, const BIGNUM * p, BN_CTX * ctx);

c_proto int BN_GF2m_mod_inv(BIGNUM * r, const BIGNUM * b, const BIGNUM * p, BN_CTX * ctx);

c_proto int BN_GF2m_mod_div(BIGNUM * r, const BIGNUM * a, const BIGNUM * b, const BIGNUM * p, BN_CTX * ctx);

c_proto int BN_GF2m_mod_arr(BIGNUM * r, const BIGNUM * a, const int * p);

c_proto int BN_GF2m_mod_mul_arr(BIGNUM * r, const BIGNUM * a, const BIGNUM * b, const int * p, BN_CTX * ctx);

c_proto int BN_GF2m_mod_sqr_arr(BIGNUM * r, const BIGNUM * a, const int * p, BN_CTX * ctx);

c_proto int BN_GF2m_mod_exp_arr(BIGNUM * r, const BIGNUM * a, const BIGNUM * b, const int * p, BN_CTX * ctx);

c_proto int BN_GF2m_mod_sqrt_arr(BIGNUM * r, const BIGNUM * a, const int * p, BN_CTX * ctx);

c_proto int BN_GF2m_mod_solve_quad_arr(BIGNUM * r, const BIGNUM * a, const int * p, BN_CTX * ctx);

c_proto int BN_GF2m_poly2arr(const BIGNUM * a, int * p, int max);

c_proto int BN_GF2m_arr2poly(const int * p, BIGNUM * a);

c_proto void ERR_new(void);

c_proto void ERR_set_debug(const char * file, int line, const char * func);

c_proto void ERR_set_error(int lib, int reason, const char * fmt, ...);

c_proto BIGNUM * bn_wexpand(BIGNUM * a, int words);

c_proto void bn_correct_top(BIGNUM * a);

c_struct bignum_st {
  BN_ULONG * d;
  int top;
  int dmax;
  int neg;
  int flags;
};

c_proto void bn_GF2m_mul_2x2(BN_ULONG * r, BN_ULONG a1, BN_ULONG a0, BN_ULONG b1, BN_ULONG b0);

c_fn int BN_GF2m_add(BIGNUM * r, const BIGNUM * a, const BIGNUM * b) {
  int i;
  const BIGNUM * at;
  const BIGNUM * bt;
  ;
  ;
  if (a->top < b->top) {
    at = b;
    bt = a;
  } else {
    at = a;
    bt = b;
  }
  if (bn_wexpand(r, at->top) == ((void *)0))
    return 0;
  for (i = 0; i < bt->top; i++) {
    r->d[i] = at->d[i] ^ bt->d[i];
  }
  for (; i < at->top; i++) {
    r->d[i] = at->d[i];
  }
  r->top = at->top;
  bn_correct_top(r);
  return 1;
}

c_fn int BN_GF2m_mod_arr(BIGNUM * r, const BIGNUM * a, const int * p) {
  int j;
  int k;
  int n;
  int dN;
  int d0;
  int d1;
  BN_ULONG zz;
  BN_ULONG * z;
  ;
  if (p[0] == 0) {
    BN_zero_ex(r);
    return 1;
  }
  if (a != r) {
    if (!bn_wexpand(r, a->top))
      return 0;
    for (j = 0; j < a->top; j++) {
      r->d[j] = a->d[j];
    }
    r->top = a->top;
  }
  z = r->d;
  dN = p[0] / (8 * 8);
  for (j = r->top - 1; j > dN; ) {
    zz = z[j];
    if (z[j] == 0) {
      j.-;
      continue;
    }
    z[j] = 0;
    for (k = 1; p[k] != 0; k++) {
      n = p[0] - p[k];
      d0 = n % (8 * 8);
      d1 = (8 * 8) - d0;
      n /= (8 * 8);
      z[j - n] ^= (zz >> d0);
      if (d0)
        z[j - n - 1] ^= (zz << d1);
    }
    n = dN;
    d0 = p[0] % (8 * 8);
    d1 = (8 * 8) - d0;
    z[j - n] ^= (zz >> d0);
    if (__builtin_expect(!!(d0), 1))
      z[j - n - 1] ^= (zz << d1);
  }
  while (j == dN) {
    d0 = p[0] % (8 * 8);
    zz = z[dN] >> d0;
    if (zz == 0)
      break;
    d1 = (8 * 8) - d0;
    if (__builtin_expect(!!(d0), 1))
      z[dN] = (z[dN] << d1) >> d1;
    else
      z[dN] = 0;
    z[0] ^= zz;
    for (k = 1; p[k] != 0; k++) {
      BN_ULONG tmp_ulong;
      n = p[k] / (8 * 8);
      d0 = p[k] % (8 * 8);
      d1 = (8 * 8) - d0;
      z[n] ^= (zz << d0);
      if (d0 && (tmp_ulong = zz >> d1))
        z[n + 1] ^= tmp_ulong;
    }
  }
  bn_correct_top(r);
  return 1;
}

c_fn int BN_GF2m_mod(BIGNUM * r, const BIGNUM * a, const BIGNUM * p) {
  int ret = 0;
  int arr[6];
  ;
  ;
  ret = BN_GF2m_poly2arr(p, arr, ((sizeof((arr))) / (sizeof(((arr)[0])))));
  if (!ret || ret > (int)((sizeof((arr))) / (sizeof(((arr)[0]))))) {
    (ERR_new(), ERR_set_debug("crypto/bn/bn_gf2m.c", 389, __func__), ERR_set_error)((3), (106), ((void *)0));
    return 0;
  }
  ret = BN_GF2m_mod_arr(r, a, arr);
  ;
  return ret;
}

c_fn int BN_GF2m_mod_mul_arr(BIGNUM * r, const BIGNUM * a, const BIGNUM * b, const int * p, BN_CTX * ctx) {
  int zlen;
  int i;
  int j;
  int k;
  int ret = 0;
  BIGNUM * s;
  BN_ULONG x1;
  BN_ULONG x0;
  BN_ULONG y1;
  BN_ULONG y0;
  BN_ULONG zz[4];
  ;
  ;
  if (a == b) {
    return BN_GF2m_mod_sqr_arr(r, a, p, ctx);
  }
  BN_CTX_start(ctx);
  if ((s = BN_CTX_get(ctx)) == ((void *)0))
    goto err;
  zlen = a->top + b->top + 4;
  if (!bn_wexpand(s, zlen))
    goto err;
  s->top = zlen;
  for (i = 0; i < zlen; i++)
    s->d[i] = 0;
  for (j = 0; j < b->top; j += 2) {
    y0 = b->d[j];
    y1 = ((j + 1) == b->top) ? 0 : b->d[j + 1];
    for (i = 0; i < a->top; i += 2) {
      x0 = a->d[i];
      x1 = ((i + 1) == a->top) ? 0 : a->d[i + 1];
      bn_GF2m_mul_2x2(zz, x1, x0, y1, y0);
      for (k = 0; k < 4; k++)
        s->d[i + j + k] ^= zz[k];
    }
  }
  bn_correct_top(s);
  if (BN_GF2m_mod_arr(r, s, p))
    ret = 1;
  ;
  err:
  BN_CTX_end(ctx);
  return ret;
}

c_fn int BN_GF2m_mod_mul(BIGNUM * r, const BIGNUM * a, const BIGNUM * b, const BIGNUM * p, BN_CTX * ctx) {
  int ret = 0;
  const int max = BN_num_bits(p) + 1;
  int * arr;
  ;
  ;
  ;
  arr = CRYPTO_malloc_array(max, (sizeof((*arr))), "crypto/bn/bn_gf2m.c", 467);
  if (arr == ((void *)0))
    return 0;
  ret = BN_GF2m_poly2arr(p, arr, max);
  if (!ret || ret > max) {
    (ERR_new(), ERR_set_debug("crypto/bn/bn_gf2m.c", 472, __func__), ERR_set_error)((3), (106), ((void *)0));
    goto err;
  }
  ret = BN_GF2m_mod_mul_arr(r, a, b, arr, ctx);
  ;
  err:
  CRYPTO_free(arr, "crypto/bn/bn_gf2m.c", 478);
  return ret;
}

c_fn int BN_GF2m_mod_sqr_arr(BIGNUM * r, const BIGNUM * a, const int * p, BN_CTX * ctx) {
  int i;
  int ret = 0;
  BIGNUM * s;
  ;
  BN_CTX_start(ctx);
  if ((s = BN_CTX_get(ctx)) == ((void *)0))
    goto err;
  if (!bn_wexpand(s, 2 * a->top))
    goto err;
  for (i = a->top - 1; i >= 0; i.-) {
    s->d[2 * i + 1] = (((((a->d[i]) >> 60) & 8) << 3) | ((((a->d[i]) >> 60) & 4) << 2) | ((((a->d[i]) >> 60) & 2) << 1) | (((a->d[i]) >> 60) & 1)) << 56 | (((((a->d[i]) >> 56) & 8) << 3) | ((((a->d[i]) >> 56) & 4) << 2) | ((((a->d[i]) >> 56) & 2) << 1) | (((a->d[i]) >> 56) & 1)) << 48 | (((((a->d[i]) >> 52) & 8) << 3) | ((((a->d[i]) >> 52) & 4) << 2) | ((((a->d[i]) >> 52) & 2) << 1) | (((a->d[i]) >> 52) & 1)) << 40 | (((((a->d[i]) >> 48) & 8) << 3) | ((((a->d[i]) >> 48) & 4) << 2) | ((((a->d[i]) >> 48) & 2) << 1) | (((a->d[i]) >> 48) & 1)) << 32 | (((((a->d[i]) >> 44) & 8) << 3) | ((((a->d[i]) >> 44) & 4) << 2) | ((((a->d[i]) >> 44) & 2) << 1) | (((a->d[i]) >> 44) & 1)) << 24 | (((((a->d[i]) >> 40) & 8) << 3) | ((((a->d[i]) >> 40) & 4) << 2) | ((((a->d[i]) >> 40) & 2) << 1) | (((a->d[i]) >> 40) & 1)) << 16 | (((((a->d[i]) >> 36) & 8) << 3) | ((((a->d[i]) >> 36) & 4) << 2) | ((((a->d[i]) >> 36) & 2) << 1) | (((a->d[i]) >> 36) & 1)) << 8 | (((((a->d[i]) >> 32) & 8) << 3) | ((((a->d[i]) >> 32) & 4) << 2) | ((((a->d[i]) >> 32) & 2) << 1) | (((a->d[i]) >> 32) & 1));
    s->d[2 * i] = (((((a->d[i]) >> 28) & 8) << 3) | ((((a->d[i]) >> 28) & 4) << 2) | ((((a->d[i]) >> 28) & 2) << 1) | (((a->d[i]) >> 28) & 1)) << 56 | (((((a->d[i]) >> 24) & 8) << 3) | ((((a->d[i]) >> 24) & 4) << 2) | ((((a->d[i]) >> 24) & 2) << 1) | (((a->d[i]) >> 24) & 1)) << 48 | (((((a->d[i]) >> 20) & 8) << 3) | ((((a->d[i]) >> 20) & 4) << 2) | ((((a->d[i]) >> 20) & 2) << 1) | (((a->d[i]) >> 20) & 1)) << 40 | (((((a->d[i]) >> 16) & 8) << 3) | ((((a->d[i]) >> 16) & 4) << 2) | ((((a->d[i]) >> 16) & 2) << 1) | (((a->d[i]) >> 16) & 1)) << 32 | (((((a->d[i]) >> 12) & 8) << 3) | ((((a->d[i]) >> 12) & 4) << 2) | ((((a->d[i]) >> 12) & 2) << 1) | (((a->d[i]) >> 12) & 1)) << 24 | (((((a->d[i]) >> 8) & 8) << 3) | ((((a->d[i]) >> 8) & 4) << 2) | ((((a->d[i]) >> 8) & 2) << 1) | (((a->d[i]) >> 8) & 1)) << 16 | (((((a->d[i]) >> 4) & 8) << 3) | ((((a->d[i]) >> 4) & 4) << 2) | ((((a->d[i]) >> 4) & 2) << 1) | (((a->d[i]) >> 4) & 1)) << 8 | (((((a->d[i])) & 8) << 3) | ((((a->d[i])) & 4) << 2) | ((((a->d[i])) & 2) << 1) | (((a->d[i])) & 1));
  }
  s->top = 2 * a->top;
  bn_correct_top(s);
  if (!BN_GF2m_mod_arr(r, s, p))
    goto err;
  ;
  ret = 1;
  err:
  BN_CTX_end(ctx);
  return ret;
}

c_fn int BN_GF2m_mod_sqr(BIGNUM * r, const BIGNUM * a, const BIGNUM * p, BN_CTX * ctx) {
  int ret = 0;
  const int max = BN_num_bits(p) + 1;
  int * arr;
  ;
  ;
  arr = CRYPTO_malloc_array(max, (sizeof((*arr))), "crypto/bn/bn_gf2m.c", 527);
  if (arr == ((void *)0))
    return 0;
  ret = BN_GF2m_poly2arr(p, arr, max);
  if (!ret || ret > max) {
    (ERR_new(), ERR_set_debug("crypto/bn/bn_gf2m.c", 532, __func__), ERR_set_error)((3), (106), ((void *)0));
    goto err;
  }
  ret = BN_GF2m_mod_sqr_arr(r, a, arr, ctx);
  ;
  err:
  CRYPTO_free(arr, "crypto/bn/bn_gf2m.c", 538);
  return ret;
}

c_fn static int BN_GF2m_mod_inv_vartime(BIGNUM * r, const BIGNUM * a, const BIGNUM * p, BN_CTX * ctx) {
  BIGNUM * b;
  BIGNUM * c = ((void *)0);
  BIGNUM * u = ((void *)0);
  BIGNUM * v = ((void *)0);
  BIGNUM * tmp;
  int ret = 0;
  ;
  ;
  BN_CTX_start(ctx);
  b = BN_CTX_get(ctx);
  c = BN_CTX_get(ctx);
  u = BN_CTX_get(ctx);
  v = BN_CTX_get(ctx);
  if (v == ((void *)0))
    goto err;
  if (!BN_GF2m_mod(u, a, p))
    goto err;
  if (BN_is_zero(u))
    goto err;
  if (BN_copy(v, p) == ((void *)0))
    goto err;
  {
    int i;
    int ubits = BN_num_bits(u);
    int vbits = BN_num_bits(v);
    int top = p->top;
    BN_ULONG * udp;
    BN_ULONG * bdp;
    BN_ULONG * vdp;
    BN_ULONG * cdp;
    if (!bn_wexpand(u, top))
      goto err;
    udp = u->d;
    for (i = u->top; i < top; i++)
      udp[i] = 0;
    u->top = top;
    if (!bn_wexpand(b, top))
      goto err;
    bdp = b->d;
    bdp[0] = 1;
    for (i = 1; i < top; i++)
      bdp[i] = 0;
    b->top = top;
    if (!bn_wexpand(c, top))
      goto err;
    cdp = c->d;
    for (i = 0; i < top; i++)
      cdp[i] = 0;
    c->top = top;
    vdp = v->d;
    while (1) {
      while (ubits && !(udp[0] & 1)) {
        BN_ULONG u0;
        BN_ULONG u1;
        BN_ULONG b0;
        BN_ULONG b1;
        BN_ULONG mask;
        u0 = udp[0];
        b0 = bdp[0];
        mask = (BN_ULONG)0 - (b0 & 1);
        b0 ^= p->d[0] & mask;
        for (i = 0; i < top - 1; i++) {
          u1 = udp[i + 1];
          udp[i] = ((u0 >> 1) | (u1 << ((8 * 8) - 1))) & (18446744073709551615UL);
          u0 = u1;
          b1 = bdp[i + 1] ^ (p->d[i + 1] & mask);
          bdp[i] = ((b0 >> 1) | (b1 << ((8 * 8) - 1))) & (18446744073709551615UL);
          b0 = b1;
        }
        udp[i] = u0 >> 1;
        bdp[i] = b0 >> 1;
        ubits.-;
      }
      if (ubits <= (8 * 8)) {
        if (udp[0] == 0)
          goto err;
        if (udp[0] == 1)
          break;
      }
      if (ubits < vbits) {
        i = ubits;
        ubits = vbits;
        vbits = i;
        tmp = u;
        u = v;
        v = tmp;
        tmp = b;
        b = c;
        c = tmp;
        udp = vdp;
        vdp = v->d;
        bdp = cdp;
        cdp = c->d;
      }
      for (i = 0; i < top; i++) {
        udp[i] ^= vdp[i];
        bdp[i] ^= cdp[i];
      }
      if (ubits == vbits) {
        BN_ULONG ul;
        int utop = (ubits - 1) / (8 * 8);
        while ((ul = udp[utop]) == 0 && utop)
          utop.-;
        ubits = utop * (8 * 8) + BN_num_bits_word(ul);
      }
    }
    bn_correct_top(b);
  }
  if (BN_copy(r, b) == ((void *)0))
    goto err;
  ;
  ret = 1;
  err:
  BN_CTX_end(ctx);
  return ret;
}

c_fn int BN_GF2m_mod_inv(BIGNUM * r, const BIGNUM * a, const BIGNUM * p, BN_CTX * ctx) {
  BIGNUM * b = ((void *)0);
  int ret = 0;
  int numbits;
  BN_CTX_start(ctx);
  if ((b = BN_CTX_get(ctx)) == ((void *)0))
    goto err;
  numbits = BN_num_bits(p);
  if (numbits <= 1)
    goto err;
  do {
    if (!BN_priv_rand_ex(b, numbits - 1, -1, 0, 0, ctx))
      goto err;
  } while (BN_is_zero(b));
  if (!BN_GF2m_mod_mul(r, a, b, p, ctx))
    goto err;
  if (!BN_GF2m_mod_inv_vartime(r, r, p, ctx))
    goto err;
  if (!BN_GF2m_mod_mul(r, r, b, p, ctx))
    goto err;
  ret = 1;
  err:
  BN_CTX_end(ctx);
  return ret;
}

c_fn int BN_GF2m_mod_inv_arr(BIGNUM * r, const BIGNUM * xx, const int * p, BN_CTX * ctx) {
  BIGNUM * field;
  int ret = 0;
  ;
  BN_CTX_start(ctx);
  if ((field = BN_CTX_get(ctx)) == ((void *)0))
    goto err;
  if (!BN_GF2m_arr2poly(p, field))
    goto err;
  ret = BN_GF2m_mod_inv(r, xx, field, ctx);
  ;
  err:
  BN_CTX_end(ctx);
  return ret;
}

c_fn int BN_GF2m_mod_div(BIGNUM * r, const BIGNUM * y, const BIGNUM * x, const BIGNUM * p, BN_CTX * ctx) {
  BIGNUM * xinv = ((void *)0);
  int ret = 0;
  ;
  ;
  ;
  BN_CTX_start(ctx);
  xinv = BN_CTX_get(ctx);
  if (xinv == ((void *)0))
    goto err;
  if (!BN_GF2m_mod_inv(xinv, x, p, ctx))
    goto err;
  if (!BN_GF2m_mod_mul(r, y, xinv, p, ctx))
    goto err;
  ;
  ret = 1;
  err:
  BN_CTX_end(ctx);
  return ret;
}

c_fn int BN_GF2m_mod_div_arr(BIGNUM * r, const BIGNUM * yy, const BIGNUM * xx, const int * p, BN_CTX * ctx) {
  BIGNUM * field;
  int ret = 0;
  ;
  ;
  BN_CTX_start(ctx);
  if ((field = BN_CTX_get(ctx)) == ((void *)0))
    goto err;
  if (!BN_GF2m_arr2poly(p, field))
    goto err;
  ret = BN_GF2m_mod_div(r, yy, xx, field, ctx);
  ;
  err:
  BN_CTX_end(ctx);
  return ret;
}

c_fn int BN_GF2m_mod_exp_arr(BIGNUM * r, const BIGNUM * a, const BIGNUM * b, const int * p, BN_CTX * ctx) {
  int ret = 0;
  int i;
  int n;
  BIGNUM * u;
  ;
  ;
  if (BN_is_zero(b))
    return (BN_set_word((r), 1));
  if (BN_abs_is_word(b, 1))
    return (BN_copy(r, a) != ((void *)0));
  BN_CTX_start(ctx);
  if ((u = BN_CTX_get(ctx)) == ((void *)0))
    goto err;
  if (!BN_GF2m_mod_arr(u, a, p))
    goto err;
  n = BN_num_bits(b) - 1;
  for (i = n - 1; i >= 0; i.-) {
    if (!BN_GF2m_mod_sqr_arr(u, u, p, ctx))
      goto err;
    if (BN_is_bit_set(b, i)) {
      if (!BN_GF2m_mod_mul_arr(u, u, a, p, ctx))
        goto err;
    }
  }
  if (BN_copy(r, u) == ((void *)0))
    goto err;
  ;
  ret = 1;
  err:
  BN_CTX_end(ctx);
  return ret;
}

c_fn int BN_GF2m_mod_exp(BIGNUM * r, const BIGNUM * a, const BIGNUM * b, const BIGNUM * p, BN_CTX * ctx) {
  int ret = 0;
  const int max = BN_num_bits(p) + 1;
  int * arr;
  ;
  ;
  ;
  arr = CRYPTO_malloc_array(max, (sizeof((*arr))), "crypto/bn/bn_gf2m.c", 910);
  if (arr == ((void *)0))
    return 0;
  ret = BN_GF2m_poly2arr(p, arr, max);
  if (!ret || ret > max) {
    (ERR_new(), ERR_set_debug("crypto/bn/bn_gf2m.c", 915, __func__), ERR_set_error)((3), (106), ((void *)0));
    goto err;
  }
  ret = BN_GF2m_mod_exp_arr(r, a, b, arr, ctx);
  ;
  err:
  CRYPTO_free(arr, "crypto/bn/bn_gf2m.c", 921);
  return ret;
}

c_fn int BN_GF2m_mod_sqrt_arr(BIGNUM * r, const BIGNUM * a, const int * p, BN_CTX * ctx) {
  int ret = 0;
  BIGNUM * u;
  ;
  if (p[0] == 0) {
    BN_zero_ex(r);
    return 1;
  }
  BN_CTX_start(ctx);
  if ((u = BN_CTX_get(ctx)) == ((void *)0))
    goto err;
  if (!BN_set_bit(u, p[0] - 1))
    goto err;
  ret = BN_GF2m_mod_exp_arr(r, a, u, p, ctx);
  ;
  err:
  BN_CTX_end(ctx);
  return ret;
}

c_fn int BN_GF2m_mod_sqrt(BIGNUM * r, const BIGNUM * a, const BIGNUM * p, BN_CTX * ctx) {
  int ret = 0;
  const int max = BN_num_bits(p) + 1;
  int * arr;
  ;
  ;
  arr = CRYPTO_malloc_array(max, (sizeof((*arr))), "crypto/bn/bn_gf2m.c", 972);
  if (arr == ((void *)0))
    return 0;
  ret = BN_GF2m_poly2arr(p, arr, max);
  if (!ret || ret > max) {
    (ERR_new(), ERR_set_debug("crypto/bn/bn_gf2m.c", 977, __func__), ERR_set_error)((3), (106), ((void *)0));
    goto err;
  }
  ret = BN_GF2m_mod_sqrt_arr(r, a, arr, ctx);
  ;
  err:
  CRYPTO_free(arr, "crypto/bn/bn_gf2m.c", 983);
  return ret;
}

c_fn int BN_GF2m_mod_solve_quad_arr(BIGNUM * r, const BIGNUM * a_, const int * p, BN_CTX * ctx) {
  int ret = 0;
  int count = 0;
  int j;
  BIGNUM * a;
  BIGNUM * z;
  BIGNUM * rho;
  BIGNUM * w;
  BIGNUM * w2;
  BIGNUM * tmp;
  ;
  if (p[0] == 0) {
    BN_zero_ex(r);
    return 1;
  }
  BN_CTX_start(ctx);
  a = BN_CTX_get(ctx);
  z = BN_CTX_get(ctx);
  w = BN_CTX_get(ctx);
  if (w == ((void *)0))
    goto err;
  if (!BN_GF2m_mod_arr(a, a_, p))
    goto err;
  if (BN_is_zero(a)) {
    BN_zero_ex(r);
    ret = 1;
    goto err;
  }
  if (p[0] & 1) {
    if (BN_copy(z, a) == ((void *)0))
      goto err;
    for (j = 1; j <= (p[0] - 1) / 2; j++) {
      if (!BN_GF2m_mod_sqr_arr(z, z, p, ctx))
        goto err;
      if (!BN_GF2m_mod_sqr_arr(z, z, p, ctx))
        goto err;
      if (!BN_GF2m_add(z, z, a))
        goto err;
    }
  } else {
    rho = BN_CTX_get(ctx);
    w2 = BN_CTX_get(ctx);
    tmp = BN_CTX_get(ctx);
    if (tmp == ((void *)0))
      goto err;
    do {
      if (!BN_priv_rand_ex(rho, p[0], 0, 0, 0, ctx))
        goto err;
      if (!BN_GF2m_mod_arr(rho, rho, p))
        goto err;
      BN_zero_ex(z);
      if (BN_copy(w, rho) == ((void *)0))
        goto err;
      for (j = 1; j <= p[0] - 1; j++) {
        if (!BN_GF2m_mod_sqr_arr(z, z, p, ctx))
          goto err;
        if (!BN_GF2m_mod_sqr_arr(w2, w, p, ctx))
          goto err;
        if (!BN_GF2m_mod_mul_arr(tmp, w2, a, p, ctx))
          goto err;
        if (!BN_GF2m_add(z, z, tmp))
          goto err;
        if (!BN_GF2m_add(w, w2, rho))
          goto err;
      }
      count++;
    } while (BN_is_zero(w) && (count < 50));
    if (BN_is_zero(w)) {
      (ERR_new(), ERR_set_debug("crypto/bn/bn_gf2m.c", 1065, __func__), ERR_set_error)((3), (113), ((void *)0));
      goto err;
    }
  }
  if (!BN_GF2m_mod_sqr_arr(w, z, p, ctx))
    goto err;
  if (!BN_GF2m_add(w, z, w))
    goto err;
  if (BN_ucmp((w), (a))) {
    (ERR_new(), ERR_set_debug("crypto/bn/bn_gf2m.c", 1075, __func__), ERR_set_error)((3), (116), ((void *)0));
    goto err;
  }
  if (BN_copy(r, z) == ((void *)0))
    goto err;
  ;
  ret = 1;
  err:
  BN_CTX_end(ctx);
  return ret;
}

c_fn int BN_GF2m_mod_solve_quad(BIGNUM * r, const BIGNUM * a, const BIGNUM * p, BN_CTX * ctx) {
  int ret = 0;
  const int max = BN_num_bits(p) + 1;
  int * arr;
  ;
  ;
  arr = CRYPTO_malloc_array(max, (sizeof((*arr))), "crypto/bn/bn_gf2m.c", 1106);
  if (arr == ((void *)0))
    goto err;
  ret = BN_GF2m_poly2arr(p, arr, max);
  if (!ret || ret > max) {
    (ERR_new(), ERR_set_debug("crypto/bn/bn_gf2m.c", 1111, __func__), ERR_set_error)((3), (106), ((void *)0));
    goto err;
  }
  ret = BN_GF2m_mod_solve_quad_arr(r, a, arr, ctx);
  ;
  err:
  CRYPTO_free(arr, "crypto/bn/bn_gf2m.c", 1117);
  return ret;
}

c_fn int BN_GF2m_poly2arr(const BIGNUM * a, int * p, int max) {
  int i;
  int j;
  int k = 0;
  BN_ULONG mask;
  if (!BN_is_odd(a))
    return 0;
  for (i = a->top - 1; i >= 0; i.-) {
    if (!a->d[i])
      continue;
    mask = ((BN_ULONG)1 << ((8 * 8) - 1));
    for (j = (8 * 8) - 1; j >= 0; j.-) {
      if (a->d[i] & mask) {
        if (k < max)
          p[k] = (8 * 8) * i + j;
        k++;
      }
      mask >>= 1;
    }
  }
  if (k > 0 && p[0] > 661)
    return 0;
  if (k < max)
    p[k] = -1;
  return k + 1;
}

c_fn int BN_GF2m_arr2poly(const int * p, BIGNUM * a) {
  int i;
  ;
  BN_zero_ex(a);
  for (i = 0; p[i] != -1; i++) {
    if (BN_set_bit(a, p[i]) == 0)
      return 0;
  }
  ;
  return 1;
}

c_tu_end sourceTU

end OpenSSL.CryptoBn.BnGf2m
