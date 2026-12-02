import C99.DSL

set_option maxRecDepth 2000000
set_option maxHeartbeats 0

namespace OpenSSL.CryptoStack.Stack

open C99

c_tu_begin sourceTU "crypto/stack/stack.c"


c_typedef unsigned long size_t;

c_typedef int (*__compar_fn_t)(const void *, const void *);

c_pp "extern void qsort(void *, size_t, size_t, __compar_fn_t) __attribute__((nonnull(1, 4)));"
c_proto extern void qsort(void * __base, size_t __nmemb, size_t __size, __compar_fn_t __compar);

c_pp "extern void * memcpy(void *restrict, const void *restrict, size_t) __attribute__((nothrow, nonnull(1, 2)));"
c_proto extern void * memcpy(void * __dest, const void * __src, size_t __n);

c_pp "extern void * memmove(void *, const void *, size_t) __attribute__((nothrow, nonnull(1, 2)));"
c_proto extern void * memmove(void * __dest, const void * __src, size_t __n);

c_fwd struct stack_st;

c_typedef struct stack_st OPENSSL_STACK;

c_typedef int (*OPENSSL_sk_compfunc)(const void *, const void *);

c_typedef void (*OPENSSL_sk_freefunc)(void *);

c_typedef void (*OPENSSL_sk_freefunc_thunk)(OPENSSL_sk_freefunc, void *);

c_typedef void * (*OPENSSL_sk_copyfunc)(const void *);

c_typedef void * (*OPENSSL_sk_copyfunc_thunk)(OPENSSL_sk_copyfunc, const void *);

c_proto OPENSSL_STACK * OPENSSL_sk_new_null(void);

c_proto OPENSSL_STACK * OPENSSL_sk_new_reserve(OPENSSL_sk_compfunc c, int n);

c_proto void OPENSSL_sk_free(OPENSSL_STACK * arg0);

c_proto int OPENSSL_sk_insert(OPENSSL_STACK * sk, const void * data, int where);

c_pp "void * CRYPTO_zalloc(size_t, const char *, int) __attribute__((malloc));"
c_proto void * CRYPTO_zalloc(size_t num, const char * file, int line);

c_pp "void * CRYPTO_calloc(size_t, size_t, const char *, int) __attribute__((malloc));"
c_proto void * CRYPTO_calloc(size_t num, size_t size, const char * file, int line);

c_proto void CRYPTO_free(void * ptr, const char * file, int line);

c_proto void * CRYPTO_realloc_array(void * addr, size_t num, size_t size, const char * file, int line);

c_proto void ERR_new(void);

c_proto void ERR_set_debug(const char * file, int line, const char * func);

c_proto void ERR_set_error(int lib, int reason, const char * fmt, ...);

c_typedef int (*c2lean_fp_1)(const void *, const void *);

c_proto const void * ossl_bsearch(const void * key, const void * base, int num, int size, int (*cmp)(const void *, const void *), int (*cmp_thunk)(c2lean_fp_1, const void *, const void *), int flags);

c_pp "__attribute__((unused))"
c_fn static inline int safe_add_int(int a, int b, int * err) {
  int r;
  if (!__builtin_add_overflow(a, b, &r))
    return r;
  *err |= 1;
  return a < 0 ? (-((int)((((int)1 << ((sizeof(int)) * 8 - 2)) - 1) * 2 + 1)) - 1) : ((int)((((int)1 << ((sizeof(int)) * 8 - 2)) - 1) * 2 + 1));
}

c_pp "__attribute__((unused))"
c_fn static inline int safe_sub_int(int a, int b, int * err) {
  int r;
  if (!__builtin_sub_overflow(a, b, &r))
    return r;
  *err |= 1;
  return a < 0 ? (-((int)((((int)1 << ((sizeof(int)) * 8 - 2)) - 1) * 2 + 1)) - 1) : ((int)((((int)1 << ((sizeof(int)) * 8 - 2)) - 1) * 2 + 1));
}

c_pp "__attribute__((unused))"
c_fn static inline int safe_mul_int(int a, int b, int * err) {
  int r;
  if (!__builtin_mul_overflow(a, b, &r))
    return r;
  *err |= 1;
  return (a < 0) ^ (b < 0) ? (-((int)((((int)1 << ((sizeof(int)) * 8 - 2)) - 1) * 2 + 1)) - 1) : ((int)((((int)1 << ((sizeof(int)) * 8 - 2)) - 1) * 2 + 1));
}

c_pp "__attribute__((unused))"
c_fn static inline int safe_div_int(int a, int b, int * err) {
  if (b == 0) {
    *err |= 1;
    return a < 0 ? (-((int)((((int)1 << ((sizeof(int)) * 8 - 2)) - 1) * 2 + 1)) - 1) : ((int)((((int)1 << ((sizeof(int)) * 8 - 2)) - 1) * 2 + 1));
  }
  if (b == -1 && a == (-((int)((((int)1 << ((sizeof(int)) * 8 - 2)) - 1) * 2 + 1)) - 1)) {
    *err |= 1;
    return ((int)((((int)1 << ((sizeof(int)) * 8 - 2)) - 1) * 2 + 1));
  }
  return a / b;
}

c_pp "__attribute__((unused))"
c_fn static inline int safe_mod_int(int a, int b, int * err) {
  if (b == 0) {
    *err |= 1;
    return 0;
  }
  if (b == -1 && a == (-((int)((((int)1 << ((sizeof(int)) * 8 - 2)) - 1) * 2 + 1)) - 1)) {
    *err |= 1;
    return ((int)((((int)1 << ((sizeof(int)) * 8 - 2)) - 1) * 2 + 1));
  }
  return a % b;
}

c_pp "__attribute__((unused))"
c_fn static inline int safe_div_round_up_int(int a, int b, int * errp) {
  int x;
  int * err;
  int err_local = 0;
  err = errp != ((void *)0) ? errp : &err_local;
  if (b > 0 && a > 0) {
    if (a < ((int)((((int)1 << ((sizeof(int)) * 8 - 2)) - 1) * 2 + 1)) - b)
      return (a + b - 1) / b;
    return a / b + (a % b != 0);
  }
  if (b == 0) {
    *err |= 1;
    return a == 0 ? 0 : ((int)((((int)1 << ((sizeof(int)) * 8 - 2)) - 1) * 2 + 1));
  }
  if (a == 0)
    return 0;
  x = safe_mod_int(a, b, err);
  return safe_add_int(safe_div_int(a, b, err), x != 0, err);
}

c_pp "__attribute__((unused))"
c_fn static inline int safe_neg_int(int a, int * err) {
  if (a != (-((int)((((int)1 << ((sizeof(int)) * 8 - 2)) - 1) * 2 + 1)) - 1))
    return -a;
  *err |= 1;
  return (-((int)((((int)1 << ((sizeof(int)) * 8 - 2)) - 1) * 2 + 1)) - 1);
}

c_pp "__attribute__((unused))"
c_fn static inline int safe_muldiv_int(int a, int b, int c, int * err) {
  int e2 = 0;
  int negative;
  int q;
  int r;
  int x;
  int y;
  if (c == 0) {
    *err |= 1;
    return a == 0 || b == 0 ? 0 : ((int)((((int)1 << ((sizeof(int)) * 8 - 2)) - 1) * 2 + 1));
  }
  x = safe_mul_int(a, b, &e2);
  if (!e2)
    return safe_div_int(x, c, err);
  negative = (a < 0) ^ (b < 0) ^ (c < 0);
  if (a > 0)
    a = -a;
  if (b > 0)
    b = -b;
  if (c > 0)
    c = -c;
  x = c == -1 ? a : -(a / c);
  y = c == -1 ? 0 : a % c;
  q = r = 0;
  e2 = 0;
  while (b != 0) {
    if (b % 2 != 0) {
      q = safe_add_int(q, x, &e2);
      if (r <= c - y) {
        r -= c - y;
        q = safe_add_int(q, -1, &e2);
      } else {
        r += y;
      }
      if (e2)
        goto overflow;
    }
    b /= 2;
    if (b == 0)
      break;
    x = safe_add_int(x, x, &e2);
    if (y <= c - y) {
      y -= c - y;
      x = safe_add_int(x, -1, &e2);
    } else {
      y += y;
    }
    if (e2)
      goto overflow;
  }
  return negative ? q : safe_neg_int(q, err);
  overflow:
  *err |= 1;
  return negative ? (-((int)((((int)1 << ((sizeof(int)) * 8 - 2)) - 1) * 2 + 1)) - 1) : ((int)((((int)1 << ((sizeof(int)) * 8 - 2)) - 1) * 2 + 1));
}

c_pp "__attribute__((unused))"
c_fn static inline int safe_abs_int(int a, int * err) {
  if (a != (-((int)((((int)1 << ((sizeof(int)) * 8 - 2)) - 1) * 2 + 1)) - 1))
    return a < 0 ? -a : a;
  *err |= 1;
  return (-((int)((((int)1 << ((sizeof(int)) * 8 - 2)) - 1) * 2 + 1)) - 1);
}

c_global static const int min_nodes = 4;

c_global static const int max_nodes = (18446744073709551615UL) / (sizeof(void *)) < 2147483647 ? (int)((18446744073709551615UL) / (sizeof(void *))) : 2147483647;

c_struct stack_st {
  int num;
  const void * * data;
  int sorted;
  int num_alloc;
  OPENSSL_sk_compfunc comp;
  int (*cmp_thunk)(OPENSSL_sk_compfunc, const void *, const void *);
  OPENSSL_sk_freefunc_thunk free_thunk;
  OPENSSL_sk_copyfunc_thunk copy_thunk;
};

c_fn OPENSSL_sk_compfunc OPENSSL_sk_set_cmp_func(OPENSSL_STACK * sk, OPENSSL_sk_compfunc c) {
  OPENSSL_sk_compfunc old = sk->comp;
  if (sk->comp != c && sk->num > 1)
    sk->sorted = 0;
  sk->comp = c;
  return old;
}

c_fn static void free_with_thunk(OPENSSL_STACK * sk, OPENSSL_sk_freefunc free_func, const void * data) {
  if (data == ((void *)0))
    return;
  if (sk->free_thunk != ((void *)0))
    sk->free_thunk(free_func, (void *)data);
  else
    free_func((void *)data);
}

c_fn static OPENSSL_STACK * internal_copy(const OPENSSL_STACK * sk, OPENSSL_sk_copyfunc copy_func, OPENSSL_sk_freefunc free_func) {
  OPENSSL_STACK * ret;
  int i;
  if ((ret = OPENSSL_sk_new_null()) == ((void *)0))
    goto err;
  if (sk == ((void *)0))
    goto done;
  *ret = *sk;
  ret->data = ((void *)0);
  ret->num_alloc = 0;
  if (ret->num == 0)
    goto done;
  ret->num_alloc = ret->num > min_nodes ? ret->num : min_nodes;
  ret->data = CRYPTO_calloc(ret->num_alloc, (sizeof((*ret->data))), "crypto/stack/stack.c", 83);
  if (ret->data == ((void *)0))
    goto err;
  if (copy_func == ((void *)0)) {
    memcpy(ret->data, sk->data, (sizeof((*ret->data))) * ret->num);
  } else {
    for (i = 0; i < ret->num; ++i) {
      if (sk->data[i] == ((void *)0))
        continue;
      if (ret->copy_thunk != ((void *)0))
        ret->data[i] = ret->copy_thunk(copy_func, sk->data[i]);
      else
        ret->data[i] = copy_func(sk->data[i]);
      if (ret->data[i] == ((void *)0)) {
        while (.-i >= 0)
          free_with_thunk(ret, free_func, ret->data[i]);
        goto err;
      }
    }
  }
  done:
  return ret;
  err:
  OPENSSL_sk_free(ret);
  return ((void *)0);
}

c_fn OPENSSL_STACK * OPENSSL_sk_deep_copy(const OPENSSL_STACK * sk, OPENSSL_sk_copyfunc copy_func, OPENSSL_sk_freefunc free_func) {
  return internal_copy(sk, copy_func, free_func);
}

c_fn OPENSSL_STACK * OPENSSL_sk_dup(const OPENSSL_STACK * sk) {
  return internal_copy(sk, ((void *)0), ((void *)0));
}

c_fn OPENSSL_STACK * OPENSSL_sk_new_null(void) {
  return OPENSSL_sk_new_reserve(((void *)0), 0);
}

c_fn OPENSSL_STACK * OPENSSL_sk_new(OPENSSL_sk_compfunc c) {
  return OPENSSL_sk_new_reserve(c, 0);
}

c_fn static inline int compute_growth(int target, int current) {
  int err = 0;
  while (current < target) {
    if (current >= max_nodes)
      return 0;
    current = safe_muldiv_int(current, 8, 5, &err);
    if (err != 0)
      return 0;
    if (current >= max_nodes)
      current = max_nodes;
  }
  return current;
}

c_fn static int sk_reserve(OPENSSL_STACK * st, int n, int exact) {
  const void * * tmpdata;
  int num_alloc;
  if (n > max_nodes - st->num) {
    (ERR_new(), ERR_set_debug("crypto/stack/stack.c", 179, __func__), ERR_set_error)((15), (114), ((void *)0));
    return 0;
  }
  num_alloc = st->num + n;
  if (num_alloc < min_nodes)
    num_alloc = min_nodes;
  if (st->data == ((void *)0)) {
    if ((st->data = CRYPTO_calloc(num_alloc, (sizeof(void *)), "crypto/stack/stack.c", 194)) == ((void *)0))
      return 0;
    st->num_alloc = num_alloc;
    return 1;
  }
  if (!exact) {
    if (num_alloc <= st->num_alloc)
      return 1;
    num_alloc = compute_growth(num_alloc, st->num_alloc);
    if (num_alloc == 0) {
      (ERR_new(), ERR_set_debug("crypto/stack/stack.c", 205, __func__), ERR_set_error)((15), (114), ((void *)0));
      return 0;
    }
  } else
    if (num_alloc == st->num_alloc) {
      return 1;
    }
  tmpdata = CRYPTO_realloc_array((void *)st->data, num_alloc, (sizeof(void *)), "crypto/stack/stack.c", 212);
  if (tmpdata == ((void *)0))
    return 0;
  st->data = tmpdata;
  st->num_alloc = num_alloc;
  return 1;
}

c_fn static inline int cmp_with_thunk(const OPENSSL_STACK * st, const void * a, const void * b) {
  return (st->cmp_thunk == ((void *)0)) ? st->comp(a, b) : st->cmp_thunk(st->comp, a, b);
}

c_fn OPENSSL_STACK * OPENSSL_sk_new_reserve(OPENSSL_sk_compfunc c, int n) {
  OPENSSL_STACK * st = CRYPTO_zalloc((sizeof(OPENSSL_STACK)), "crypto/stack/stack.c", 228);
  if (st == ((void *)0))
    return ((void *)0);
  st->comp = c;
  st->sorted = 1;
  if (n <= 0)
    return st;
  if (!sk_reserve(st, n, 1)) {
    OPENSSL_sk_free(st);
    return ((void *)0);
  }
  return st;
}

c_fn int OPENSSL_sk_reserve(OPENSSL_STACK * st, int n) {
  if (st == ((void *)0)) {
    (ERR_new(), ERR_set_debug("crypto/stack/stack.c", 250, __func__), ERR_set_error)((15), ((258 | ((1 << 18L) | (2 << 18L)))), ((void *)0));
    return 0;
  }
  if (n < 0)
    return 1;
  return sk_reserve(st, n, 1);
}

c_fn OPENSSL_STACK * OPENSSL_sk_set_thunks(OPENSSL_STACK * st, OPENSSL_sk_freefunc_thunk f_thunk) {
  if (st != ((void *)0))
    st->free_thunk = f_thunk;
  return st;
}

c_fn OPENSSL_STACK * OPENSSL_sk_set_cmp_thunks(OPENSSL_STACK * st, int (*c_thunk)(c2lean_fp_1, const void *, const void *)) {
  if (st != ((void *)0))
    st->cmp_thunk = c_thunk;
  return st;
}

c_fn OPENSSL_STACK * OPENSSL_sk_set_copy_thunks(OPENSSL_STACK * st, OPENSSL_sk_copyfunc_thunk cp_thunk) {
  if (st != ((void *)0))
    st->copy_thunk = cp_thunk;
  return st;
}

c_fn int OPENSSL_sk_insert(OPENSSL_STACK * st, const void * data, int loc) {
  int cmp_ret;
  if (st == ((void *)0)) {
    (ERR_new(), ERR_set_debug("crypto/stack/stack.c", 288, __func__), ERR_set_error)((15), ((258 | ((1 << 18L) | (2 << 18L)))), ((void *)0));
    return 0;
  }
  if (st->num == max_nodes) {
    (ERR_new(), ERR_set_debug("crypto/stack/stack.c", 292, __func__), ERR_set_error)((15), (114), ((void *)0));
    return 0;
  }
  if (!sk_reserve(st, 1, 0))
    return 0;
  if ((loc >= st->num) || (loc < 0)) {
    loc = st->num;
    st->data[loc] = data;
  } else {
    memmove(&st->data[loc + 1], &st->data[loc], (sizeof((st->data[0]))) * (st->num - loc));
    st->data[loc] = data;
  }
  st->num++;
  if (st->sorted && st->num > 1) {
    if (st->comp != ((void *)0)) {
      if (loc > 0) {
        cmp_ret = cmp_with_thunk(st, &st->data[loc - 1], &st->data[loc]);
        if (cmp_ret > 0)
          st->sorted = 0;
      }
      if (loc < st->num - 1) {
        cmp_ret = cmp_with_thunk(st, &st->data[loc + 1], &st->data[loc]);
        if (cmp_ret < 0)
          st->sorted = 0;
      }
    } else {
      st->sorted = 0;
    }
  }
  return st->num;
}

c_fn static inline void * internal_delete(OPENSSL_STACK * st, int loc) {
  const void * ret = st->data[loc];
  if (loc != st->num - 1)
    memmove(&st->data[loc], &st->data[loc + 1], (sizeof((st->data[0]))) * (st->num - loc - 1));
  st->num.-;
  st->sorted = st->sorted || st->num <= 1;
  return (void *)ret;
}

c_fn void * OPENSSL_sk_delete_ptr(OPENSSL_STACK * st, const void * p) {
  int i;
  if (st == ((void *)0))
    return ((void *)0);
  for (i = 0; i < st->num; i++)
    if (st->data[i] == p)
      return internal_delete(st, i);
  return ((void *)0);
}

c_fn void * OPENSSL_sk_delete(OPENSSL_STACK * st, int loc) {
  if (st == ((void *)0) || loc < 0 || loc >= st->num)
    return ((void *)0);
  return internal_delete(st, loc);
}

c_fn static int internal_find(const OPENSSL_STACK * st, const void * data, int ret_val_options, int * pnum_matched) {
  const void * r;
  int i;
  int count = 0;
  int cmp_ret;
  int * pnum = pnum_matched;
  if (st == ((void *)0) || st->num == 0)
    return -1;
  if (pnum == ((void *)0))
    pnum = &count;
  if (st->comp == ((void *)0)) {
    for (i = 0; i < st->num; i++)
      if (st->data[i] == data) {
        *pnum = 1;
        return i;
      }
    *pnum = 0;
    return -1;
  }
  if (data == ((void *)0))
    return -1;
  if (!st->sorted) {
    int res = -1;
    for (i = 0; i < st->num; i++) {
      cmp_ret = cmp_with_thunk(st, &data, st->data + i);
      if (cmp_ret == 0) {
        if (res == -1)
          res = i;
        ++*pnum;
        if (pnum_matched == ((void *)0))
          return i;
      }
    }
    if (res == -1)
      *pnum = 0;
    return res;
  }
  if (pnum_matched != ((void *)0))
    ret_val_options |= 2;
  r = ossl_bsearch(&data, st->data, st->num, (sizeof(void *)), st->comp, st->cmp_thunk, ret_val_options);
  if (pnum_matched != ((void *)0)) {
    *pnum = 0;
    if (r != ((void *)0)) {
      const void * * p = (const void * *)r;
      while (p < st->data + st->num) {
        cmp_ret = cmp_with_thunk(st, &data, p);
        if (cmp_ret != 0)
          break;
        ++*pnum;
        ++p;
      }
    }
  }
  return r == ((void *)0) ? -1 : (int)((const void * *)r - st->data);
}

c_fn int OPENSSL_sk_find(const OPENSSL_STACK * st, const void * data) {
  return internal_find(st, data, 2, ((void *)0));
}

c_fn int OPENSSL_sk_find_ex(const OPENSSL_STACK * st, const void * data) {
  return internal_find(st, data, 1, ((void *)0));
}

c_fn int OPENSSL_sk_find_all(const OPENSSL_STACK * st, const void * data, int * pnum) {
  return internal_find(st, data, 2, pnum);
}

c_fn int OPENSSL_sk_push(OPENSSL_STACK * st, const void * data) {
  if (st == ((void *)0))
    return 0;
  return OPENSSL_sk_insert(st, data, st->num);
}

c_fn int OPENSSL_sk_unshift(OPENSSL_STACK * st, const void * data) {
  return OPENSSL_sk_insert(st, data, 0);
}

c_fn void * OPENSSL_sk_shift(OPENSSL_STACK * st) {
  if (st == ((void *)0) || st->num == 0)
    return ((void *)0);
  return internal_delete(st, 0);
}

c_fn void * OPENSSL_sk_pop(OPENSSL_STACK * st) {
  if (st == ((void *)0) || st->num == 0)
    return ((void *)0);
  return internal_delete(st, st->num - 1);
}

c_fn void OPENSSL_sk_zero(OPENSSL_STACK * st) {
  if (st == ((void *)0) || st->num == 0)
    return;
  st->num = 0;
}

c_fn void OPENSSL_sk_pop_free(OPENSSL_STACK * st, OPENSSL_sk_freefunc func) {
  int i;
  if (st == ((void *)0))
    return;
  for (i = 0; i < st->num; i++)
    free_with_thunk(st, func, st->data[i]);
  OPENSSL_sk_free(st);
}

c_fn void OPENSSL_sk_free(OPENSSL_STACK * st) {
  if (st == ((void *)0))
    return;
  CRYPTO_free(st->data, "crypto/stack/stack.c", 495);
  CRYPTO_free(st, "crypto/stack/stack.c", 496);
}

c_fn int OPENSSL_sk_num(const OPENSSL_STACK * st) {
  return st == ((void *)0) ? -1 : st->num;
}

c_fn void * OPENSSL_sk_value(const OPENSSL_STACK * st, int i) {
  if (st == ((void *)0) || i < 0 || i >= st->num)
    return ((void *)0);
  return (void *)st->data[i];
}

c_fn void * OPENSSL_sk_set(OPENSSL_STACK * st, int i, const void * data) {
  if (st == ((void *)0)) {
    (ERR_new(), ERR_set_debug("crypto/stack/stack.c", 514, __func__), ERR_set_error)((15), ((258 | ((1 << 18L) | (2 << 18L)))), ((void *)0));
    return ((void *)0);
  }
  if (i < 0 || i >= st->num) {
    (ERR_new(), ERR_set_debug("crypto/stack/stack.c", 518, __func__), ERR_set_error)(15, (262 | (2 << 18L)), "i=%d", i);
    return ((void *)0);
  }
  st->data[i] = data;
  st->sorted = st->num <= 1;
  return (void *)st->data[i];
}

c_fn void OPENSSL_sk_sort(OPENSSL_STACK * st) {
  if (st != ((void *)0) && !st->sorted && st->comp != ((void *)0)) {
    if (st->num > 1)
      qsort(st->data, st->num, (sizeof(void *)), st->comp);
    st->sorted = 1;
  }
}

c_fn int OPENSSL_sk_is_sorted(const OPENSSL_STACK * st) {
  return st == ((void *)0) ? 1 : st->sorted;
}

c_tu_end sourceTU

end OpenSSL.CryptoStack.Stack
