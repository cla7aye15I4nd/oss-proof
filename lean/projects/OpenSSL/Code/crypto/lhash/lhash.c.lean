import C99.DSL

set_option maxRecDepth 2000000
set_option maxHeartbeats 0

namespace OpenSSL.CryptoLhash.Lhash

open C99

c_tu_begin sourceTU "crypto/lhash/lhash.c"


c_typedef unsigned long size_t;

c_typedef unsigned long __uint64_t;

c_pp "extern void * memset(void *, int, size_t) __attribute__((nothrow, nonnull(1)));"
c_proto extern void * memset(void * __s, int __c, size_t __n);

c_pp "extern int strcmp(const char *, const char *) __attribute__((nothrow, pure, nonnull(1, 2)));"
c_proto extern int strcmp(const char * __s1, const char * __s2);

c_typedef __uint64_t uint64_t;

c_pp "void * CRYPTO_malloc(size_t, const char *, int) __attribute__((malloc));"
c_proto void * CRYPTO_malloc(size_t num, const char * file, int line);

c_pp "void * CRYPTO_zalloc(size_t, const char *, int) __attribute__((malloc));"
c_proto void * CRYPTO_zalloc(size_t num, const char * file, int line);

c_pp "void * CRYPTO_calloc(size_t, size_t, const char *, int) __attribute__((malloc));"
c_proto void * CRYPTO_calloc(size_t num, size_t size, const char * file, int line);

c_proto void CRYPTO_free(void * ptr, const char * file, int line);

c_proto void * CRYPTO_realloc_array(void * addr, size_t num, size_t size, const char * file, int line);

c_fwd struct lhash_node_st;

c_typedef struct lhash_node_st OPENSSL_LH_NODE;

c_typedef int (*OPENSSL_LH_COMPFUNC)(const void *, const void *);

c_typedef int (*OPENSSL_LH_COMPFUNCTHUNK)(const void *, const void *, OPENSSL_LH_COMPFUNC);

c_typedef unsigned long (*OPENSSL_LH_HASHFUNC)(const void *);

c_typedef unsigned long (*OPENSSL_LH_HASHFUNCTHUNK)(const void *, OPENSSL_LH_HASHFUNC);

c_typedef void (*OPENSSL_LH_DOALL_FUNC)(void *);

c_typedef void (*OPENSSL_LH_DOALL_FUNC_THUNK)(void *, OPENSSL_LH_DOALL_FUNC);

c_typedef void (*OPENSSL_LH_DOALL_FUNCARG)(void *, void *);

c_typedef void (*OPENSSL_LH_DOALL_FUNCARG_THUNK)(void *, void *, OPENSSL_LH_DOALL_FUNCARG);

c_fwd struct lhash_st;

c_typedef struct lhash_st OPENSSL_LHASH;

c_proto void OPENSSL_LH_flush(OPENSSL_LHASH * lh);

c_proto unsigned long OPENSSL_LH_strhash(const char * c);

c_struct lhash_node_st {
  void * data;
  struct lhash_node_st * next;
  unsigned long hash;
};

c_struct lhash_st {
  OPENSSL_LH_NODE * * b;
  OPENSSL_LH_COMPFUNC comp;
  OPENSSL_LH_HASHFUNC hash;
  OPENSSL_LH_HASHFUNCTHUNK hashw;
  OPENSSL_LH_COMPFUNCTHUNK compw;
  OPENSSL_LH_DOALL_FUNC_THUNK daw;
  OPENSSL_LH_DOALL_FUNCARG_THUNK daaw;
  unsigned int num_nodes;
  unsigned int num_alloc_nodes;
  unsigned int p;
  unsigned int pmax;
  unsigned long up_load;
  unsigned long down_load;
  unsigned long num_items;
  int error;
};

c_proto static int expand(OPENSSL_LHASH * lh);

c_proto static void contract(OPENSSL_LHASH * lh);

c_proto static OPENSSL_LH_NODE * * getrn(OPENSSL_LHASH * lh, const void * data, unsigned long * rhash);

c_fn OPENSSL_LHASH * OPENSSL_LH_set_thunks(OPENSSL_LHASH * lh, OPENSSL_LH_HASHFUNCTHUNK hw, OPENSSL_LH_COMPFUNCTHUNK cw, OPENSSL_LH_DOALL_FUNC_THUNK daw, OPENSSL_LH_DOALL_FUNCARG_THUNK daaw) {
  if (lh == ((void *)0))
    return ((void *)0);
  lh->compw = cw;
  lh->hashw = hw;
  lh->daw = daw;
  lh->daaw = daaw;
  return lh;
}

c_fn OPENSSL_LHASH * OPENSSL_LH_new(OPENSSL_LH_HASHFUNC h, OPENSSL_LH_COMPFUNC c) {
  OPENSSL_LHASH * ret;
  if ((ret = CRYPTO_zalloc((sizeof((*ret))), "crypto/lhash/lhash.c", 67)) == ((void *)0))
    return ((void *)0);
  if ((ret->b = CRYPTO_calloc(16, (sizeof((*ret->b))), "crypto/lhash/lhash.c", 69)) == ((void *)0))
    goto err;
  ret->comp = ((c == ((void *)0)) ? (OPENSSL_LH_COMPFUNC)strcmp : c);
  ret->hash = ((h == ((void *)0)) ? (OPENSSL_LH_HASHFUNC)OPENSSL_LH_strhash : h);
  ret->num_nodes = 16 / 2;
  ret->num_alloc_nodes = 16;
  ret->pmax = 16 / 2;
  ret->up_load = (2 * 256);
  ret->down_load = (256);
  return ret;
  err:
  CRYPTO_free(ret->b, "crypto/lhash/lhash.c", 81);
  CRYPTO_free(ret, "crypto/lhash/lhash.c", 82);
  return ((void *)0);
}

c_fn void OPENSSL_LH_free(OPENSSL_LHASH * lh) {
  if (lh == ((void *)0))
    return;
  OPENSSL_LH_flush(lh);
  CRYPTO_free(lh->b, "crypto/lhash/lhash.c", 92);
  CRYPTO_free(lh, "crypto/lhash/lhash.c", 93);
}

c_fn void OPENSSL_LH_flush(OPENSSL_LHASH * lh) {
  unsigned int i;
  OPENSSL_LH_NODE * n;
  OPENSSL_LH_NODE * nn;
  if (lh == ((void *)0))
    return;
  for (i = 0; i < lh->num_nodes; i++) {
    n = lh->b[i];
    while (n != ((void *)0)) {
      nn = n->next;
      CRYPTO_free(n, "crypto/lhash/lhash.c", 108);
      n = nn;
    }
    lh->b[i] = ((void *)0);
  }
  lh->num_items = 0;
}

c_fn void * OPENSSL_LH_insert(OPENSSL_LHASH * lh, void * data) {
  unsigned long hash;
  OPENSSL_LH_NODE * nn;
  OPENSSL_LH_NODE * * rn;
  void * ret;
  lh->error = 0;
  if ((lh->up_load <= (lh->num_items * 256 / lh->num_nodes)) && !expand(lh))
    return ((void *)0);
  rn = getrn(lh, data, &hash);
  if (*rn == ((void *)0)) {
    if ((nn = CRYPTO_malloc((sizeof((*nn))), "crypto/lhash/lhash.c", 130)) == ((void *)0)) {
      lh->error++;
      return ((void *)0);
    }
    nn->data = data;
    nn->next = ((void *)0);
    nn->hash = hash;
    *rn = nn;
    ret = ((void *)0);
    lh->num_items++;
  } else {
    ret = (*rn)->data;
    (*rn)->data = data;
  }
  return ret;
}

c_fn void * OPENSSL_LH_delete(OPENSSL_LHASH * lh, const void * data) {
  unsigned long hash;
  OPENSSL_LH_NODE * nn;
  OPENSSL_LH_NODE * * rn;
  void * ret;
  lh->error = 0;
  rn = getrn(lh, data, &hash);
  if (*rn == ((void *)0)) {
    return ((void *)0);
  } else {
    nn = *rn;
    *rn = nn->next;
    ret = nn->data;
    CRYPTO_free(nn, "crypto/lhash/lhash.c", 162);
  }
  lh->num_items.-;
  if ((lh->num_nodes > 16) && (lh->down_load >= (lh->num_items * 256 / lh->num_nodes)))
    contract(lh);
  return ret;
}

c_fn void * OPENSSL_LH_retrieve(OPENSSL_LHASH * lh, const void * data) {
  unsigned long hash;
  OPENSSL_LH_NODE * * rn;
  if (lh->error != 0)
    lh->error = 0;
  rn = getrn(lh, data, &hash);
  return *rn == ((void *)0) ? ((void *)0) : (*rn)->data;
}

c_fn static void doall_util_fn(OPENSSL_LHASH * lh, int use_arg, OPENSSL_LH_DOALL_FUNC_THUNK wfunc, OPENSSL_LH_DOALL_FUNC func, OPENSSL_LH_DOALL_FUNCARG func_arg, OPENSSL_LH_DOALL_FUNCARG_THUNK wfunc_arg, void * arg) {
  int i;
  OPENSSL_LH_NODE * a;
  OPENSSL_LH_NODE * n;
  if (lh == ((void *)0))
    return;
  for (i = lh->num_nodes - 1; i >= 0; i.-) {
    a = lh->b[i];
    while (a != ((void *)0)) {
      n = a->next;
      if (use_arg) {
        if (wfunc_arg != ((void *)0))
          wfunc_arg(a->data, arg, func_arg);
        else
          func_arg(a->data, arg);
      } else {
        if (wfunc != ((void *)0))
          wfunc(a->data, func);
        else
          func(a->data);
      }
      a = n;
    }
  }
}

c_fn void OPENSSL_LH_doall(OPENSSL_LHASH * lh, OPENSSL_LH_DOALL_FUNC func) {
  if (lh == ((void *)0))
    return;
  doall_util_fn(lh, 0, lh->daw, func, (OPENSSL_LH_DOALL_FUNCARG)((void *)0), (OPENSSL_LH_DOALL_FUNCARG_THUNK)((void *)0), ((void *)0));
}

c_fn void OPENSSL_LH_doall_arg(OPENSSL_LHASH * lh, OPENSSL_LH_DOALL_FUNCARG func, void * arg) {
  if (lh == ((void *)0))
    return;
  doall_util_fn(lh, 1, (OPENSSL_LH_DOALL_FUNC_THUNK)((void *)0), (OPENSSL_LH_DOALL_FUNC)((void *)0), func, lh->daaw, arg);
}

c_fn void OPENSSL_LH_doall_arg_thunk(OPENSSL_LHASH * lh, OPENSSL_LH_DOALL_FUNCARG_THUNK daaw, OPENSSL_LH_DOALL_FUNCARG fn, void * arg) {
  doall_util_fn(lh, 1, (OPENSSL_LH_DOALL_FUNC_THUNK)((void *)0), (OPENSSL_LH_DOALL_FUNC)((void *)0), fn, daaw, arg);
}

c_fn static int expand(OPENSSL_LHASH * lh) {
  OPENSSL_LH_NODE * * n;
  OPENSSL_LH_NODE * * n1;
  OPENSSL_LH_NODE * * n2;
  OPENSSL_LH_NODE * np;
  unsigned int p;
  unsigned int pmax;
  unsigned int nni;
  unsigned int j;
  unsigned long hash;
  nni = lh->num_alloc_nodes;
  p = lh->p;
  pmax = lh->pmax;
  if (p + 1 >= pmax) {
    j = nni * 2;
    n = CRYPTO_realloc_array(lh->b, j, (sizeof(OPENSSL_LH_NODE *)), "crypto/lhash/lhash.c", 265);
    if (n == ((void *)0)) {
      lh->error++;
      return 0;
    }
    lh->b = n;
    memset(n + nni, 0, (sizeof((*n))) * (j - nni));
    lh->pmax = nni;
    lh->num_alloc_nodes = j;
    lh->p = 0;
  } else {
    lh->p++;
  }
  lh->num_nodes++;
  n1 = &(lh->b[p]);
  n2 = &(lh->b[p + pmax]);
  *n2 = ((void *)0);
  for (np = *n1; np != ((void *)0); ) {
    hash = np->hash;
    if ((hash % nni) != p) {
      *n1 = (*n1)->next;
      np->next = *n2;
      *n2 = np;
    } else
      n1 = &((*n1)->next);
    np = *n1;
  }
  return 1;
}

c_fn static void contract(OPENSSL_LHASH * lh) {
  OPENSSL_LH_NODE * * n;
  OPENSSL_LH_NODE * n1;
  OPENSSL_LH_NODE * np;
  np = lh->b[lh->p + lh->pmax - 1];
  lh->b[lh->p + lh->pmax - 1] = ((void *)0);
  if (lh->p == 0) {
    n = CRYPTO_realloc_array(lh->b, lh->pmax, (sizeof(OPENSSL_LH_NODE *)), "crypto/lhash/lhash.c", 305);
    if (n == ((void *)0)) {
      lh->error++;
    } else {
      lh->b = n;
    }
    lh->num_alloc_nodes /= 2;
    lh->pmax /= 2;
    lh->p = lh->pmax - 1;
  } else
    lh->p.-;
  lh->num_nodes.-;
  n1 = lh->b[(int)lh->p];
  if (n1 == ((void *)0))
    lh->b[(int)lh->p] = np;
  else {
    while (n1->next != ((void *)0))
      n1 = n1->next;
    n1->next = np;
  }
}

c_fn static OPENSSL_LH_NODE * * getrn(OPENSSL_LHASH * lh, const void * data, unsigned long * rhash) {
  OPENSSL_LH_NODE * * ret;
  OPENSSL_LH_NODE * n1;
  unsigned long hash;
  unsigned long nn;
  if (lh->hashw != ((void *)0))
    hash = lh->hashw(data, lh->hash);
  else
    hash = lh->hash(data);
  *rhash = hash;
  nn = hash % lh->pmax;
  if (nn < lh->p)
    nn = hash % lh->num_alloc_nodes;
  ret = &(lh->b[(int)nn]);
  for (n1 = *ret; n1 != ((void *)0); n1 = n1->next) {
    if (n1->hash != hash) {
      ret = &(n1->next);
      continue;
    }
    if (lh->compw != ((void *)0)) {
      if (lh->compw(n1->data, data, lh->comp) == 0)
        break;
    } else {
      if (lh->comp(n1->data, data) == 0)
        break;
    }
    ret = &(n1->next);
  }
  return ret;
}

c_fn unsigned long OPENSSL_LH_strhash(const char * c) {
  unsigned long ret = 0;
  long n;
  unsigned long v;
  int r;
  if ((c == ((void *)0)) || (*c == '\x00'))
    return ret;
  n = 256;
  while (*c) {
    v = n | (*c);
    n += 256;
    r = (int)((v >> 2) ^ v) & 15;
    ret = (ret << r) | (unsigned long)((uint64_t)ret >> (32 - r));
    ret &= 4294967295L;
    ret ^= v * v;
    c++;
  }
  return (ret >> 16) ^ ret;
}

c_fn unsigned long ossl_lh_strcasehash(const char * c) {
  unsigned long ret = 0;
  long n;
  unsigned long v;
  int r;
  const long case_adjust = ~32;
  if (c == ((void *)0) || *c == '\x00')
    return ret;
  for (n = 256; *c != '\x00'; n += 256) {
    v = n | (case_adjust & *c);
    r = (int)((v >> 2) ^ v) & 15;
    ret = (ret << r) | (unsigned long)((uint64_t)ret >> (32 - r));
    ret &= 4294967295L;
    ret ^= v * v;
    c++;
  }
  return (ret >> 16) ^ ret;
}

c_fn unsigned long OPENSSL_LH_num_items(const OPENSSL_LHASH * lh) {
  return lh ? lh->num_items : 0;
}

c_fn unsigned long OPENSSL_LH_get_down_load(const OPENSSL_LHASH * lh) {
  return lh->down_load;
}

c_fn void OPENSSL_LH_set_down_load(OPENSSL_LHASH * lh, unsigned long down_load) {
  lh->down_load = down_load;
}

c_fn int OPENSSL_LH_error(OPENSSL_LHASH * lh) {
  return lh->error;
}

c_tu_end sourceTU

end OpenSSL.CryptoLhash.Lhash
