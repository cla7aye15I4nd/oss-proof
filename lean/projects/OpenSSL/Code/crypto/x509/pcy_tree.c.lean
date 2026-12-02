import C99.DSL

set_option maxRecDepth 2000000
set_option maxHeartbeats 0

namespace OpenSSL.CryptoX509.PcyTree

open C99

c_tu_begin sourceTU "crypto/x509/pcy_tree.c"


c_typedef unsigned long size_t;

c_typedef unsigned int __uint32_t;

c_typedef __uint32_t uint32_t;

c_fwd struct stack_st;

c_typedef struct stack_st OPENSSL_STACK;

c_typedef void (*OPENSSL_sk_freefunc)(void *);

c_typedef void (*OPENSSL_sk_freefunc_thunk)(OPENSSL_sk_freefunc, void *);

c_typedef void * (*OPENSSL_sk_copyfunc)(const void *);

c_typedef void * (*OPENSSL_sk_copyfunc_thunk)(OPENSSL_sk_copyfunc, const void *);

c_proto int OPENSSL_sk_num(const OPENSSL_STACK * arg0);

c_proto void * OPENSSL_sk_value(const OPENSSL_STACK * arg0, int arg1);

c_proto OPENSSL_STACK * OPENSSL_sk_new_null(void);

c_proto OPENSSL_STACK * OPENSSL_sk_set_thunks(OPENSSL_STACK * st, OPENSSL_sk_freefunc_thunk f_thunk);

c_typedef int (*c2lean_fp_1)(const void *, const void *);

c_proto OPENSSL_STACK * OPENSSL_sk_set_cmp_thunks(OPENSSL_STACK * st, int (*c_thunk)(c2lean_fp_1, const void *, const void *));

c_proto OPENSSL_STACK * OPENSSL_sk_set_copy_thunks(OPENSSL_STACK * st, OPENSSL_sk_copyfunc_thunk cp_thunk);

c_proto void OPENSSL_sk_free(OPENSSL_STACK * arg0);

c_proto void OPENSSL_sk_pop_free(OPENSSL_STACK * st, OPENSSL_sk_freefunc func);

c_proto void * OPENSSL_sk_delete(OPENSSL_STACK * st, int loc);

c_proto int OPENSSL_sk_find(const OPENSSL_STACK * st, const void * data);

c_proto int OPENSSL_sk_push(OPENSSL_STACK * st, const void * data);

c_proto void OPENSSL_sk_sort(OPENSSL_STACK * st);

c_fwd struct asn1_object_st;

c_typedef struct asn1_object_st ASN1_OBJECT;

c_fwd struct bio_st;

c_typedef struct bio_st BIO;

c_fwd struct x509_st;

c_typedef struct x509_st X509;

c_fwd struct X509_POLICY_NODE_st;

c_typedef struct X509_POLICY_NODE_st X509_POLICY_NODE;

c_fwd struct X509_POLICY_LEVEL_st;

c_typedef struct X509_POLICY_LEVEL_st X509_POLICY_LEVEL;

c_fwd struct X509_POLICY_TREE_st;

c_typedef struct X509_POLICY_TREE_st X509_POLICY_TREE;

c_fwd struct X509_POLICY_CACHE_st;

c_typedef struct X509_POLICY_CACHE_st X509_POLICY_CACHE;

c_pp "void * CRYPTO_zalloc(size_t, const char *, int) __attribute__((malloc));"
c_proto void * CRYPTO_zalloc(size_t num, const char * file, int line);

c_pp "void * CRYPTO_calloc(size_t, size_t, const char *, int) __attribute__((malloc));"
c_proto void * CRYPTO_calloc(size_t num, size_t size, const char * file, int line);

c_proto void CRYPTO_free(void * ptr, const char * file, int line);

c_proto int BIO_puts(BIO * bp, const char * buf);

c_proto int BIO_printf(BIO * bio, const char * format, ...);

c_fwd struct stack_st_ASN1_OBJECT;

c_pp "__attribute__((unused))"
c_fn static inline const OPENSSL_STACK * ossl_check_const_ASN1_OBJECT_sk_type(const struct stack_st_ASN1_OBJECT * sk) {
  return (const OPENSSL_STACK *)sk;
}

c_proto int i2a_ASN1_OBJECT(BIO * bp, const ASN1_OBJECT * a);

c_proto ASN1_OBJECT * OBJ_nid2obj(int n);

c_proto int OBJ_obj2nid(const ASN1_OBJECT * o);

c_fwd struct stack_st_X509;

c_pp "__attribute__((unused))"
c_fn static inline const OPENSSL_STACK * ossl_check_const_X509_sk_type(const struct stack_st_X509 * sk) {
  return (const OPENSSL_STACK *)sk;
}

c_proto void X509_policy_tree_free(X509_POLICY_TREE * tree);

c_fwd struct stack_st_X509_POLICY_NODE;

c_proto struct stack_st_X509_POLICY_NODE * X509_policy_tree_get0_user_policies(const X509_POLICY_TREE * tree);

c_fwd struct stack_st_POLICYQUALINFO;

c_proto extern void X509_free(X509 * a);

c_proto int X509_up_ref(X509 * x);

c_struct POLICYINFO_st {
  ASN1_OBJECT * policyid;
  struct stack_st_POLICYQUALINFO * qualifiers;
};

c_typedef struct POLICYINFO_st POLICYINFO;

c_proto int X509_check_purpose(const X509 * x, int id, int ca);

c_proto uint32_t X509_get_extension_flags(const X509 * x);

c_proto void X509_POLICY_NODE_print(BIO * out, X509_POLICY_NODE * node, int indent);

c_typedef void (*sk_X509_POLICY_NODE_freefunc)(X509_POLICY_NODE *);

c_typedef X509_POLICY_NODE * (*sk_X509_POLICY_NODE_copyfunc)(const X509_POLICY_NODE *);

c_fn static inline void sk_X509_POLICY_NODE_freefunc_thunk(OPENSSL_sk_freefunc freefunc_arg, void * ptr) {
  sk_X509_POLICY_NODE_freefunc freefunc = (sk_X509_POLICY_NODE_freefunc)freefunc_arg;
  freefunc((X509_POLICY_NODE *)ptr);
}

c_fn static inline void * sk_X509_POLICY_NODE_copyfunc_thunk(OPENSSL_sk_copyfunc copyfunc_arg, const void * ptr) {
  sk_X509_POLICY_NODE_copyfunc copyfunc = (sk_X509_POLICY_NODE_copyfunc)copyfunc_arg;
  return (void *)copyfunc((const X509_POLICY_NODE *)ptr);
}

c_fn static inline int sk_X509_POLICY_NODE_cmpfunc_thunk(int (*cmp)(const void *, const void *), const void * a, const void * b) {
  int (*realcmp)(const X509_POLICY_NODE *const *, const X509_POLICY_NODE *const *) = (int (*)(const X509_POLICY_NODE *const *, const X509_POLICY_NODE *const *))(cmp);
  const X509_POLICY_NODE *const * at = (const X509_POLICY_NODE *const *)a;
  const X509_POLICY_NODE *const * bt = (const X509_POLICY_NODE *const *)b;
  return realcmp(at, bt);
}

c_pp "__attribute__((unused))"
c_fn static inline X509_POLICY_NODE * ossl_check_X509_POLICY_NODE_type(X509_POLICY_NODE * ptr) {
  return ptr;
}

c_pp "__attribute__((unused))"
c_fn static inline const OPENSSL_STACK * ossl_check_const_X509_POLICY_NODE_sk_type(const struct stack_st_X509_POLICY_NODE * sk) {
  return (const OPENSSL_STACK *)sk;
}

c_pp "__attribute__((unused))"
c_fn static inline OPENSSL_STACK * ossl_check_X509_POLICY_NODE_sk_type(struct stack_st_X509_POLICY_NODE * sk) {
  return (OPENSSL_STACK *)sk;
}

c_pp "__attribute__((unused))"
c_fn static inline OPENSSL_sk_freefunc ossl_check_X509_POLICY_NODE_freefunc_type(sk_X509_POLICY_NODE_freefunc fr) {
  return (OPENSSL_sk_freefunc)fr;
}

c_fwd struct X509_POLICY_DATA_st;

c_typedef struct X509_POLICY_DATA_st X509_POLICY_DATA;

c_fwd struct stack_st_X509_POLICY_DATA;

c_typedef void (*sk_X509_POLICY_DATA_freefunc)(X509_POLICY_DATA *);

c_fn static inline void sk_X509_POLICY_DATA_freefunc_thunk(OPENSSL_sk_freefunc freefunc_arg, void * ptr) {
  sk_X509_POLICY_DATA_freefunc freefunc = (sk_X509_POLICY_DATA_freefunc)freefunc_arg;
  freefunc((X509_POLICY_DATA *)ptr);
}

c_pp "__attribute__((unused))"
c_fn static inline int sk_X509_POLICY_DATA_num(const struct stack_st_X509_POLICY_DATA * sk) {
  return OPENSSL_sk_num((const OPENSSL_STACK *)sk);
}

c_pp "__attribute__((unused))"
c_fn static inline X509_POLICY_DATA * sk_X509_POLICY_DATA_value(const struct stack_st_X509_POLICY_DATA * sk, int idx) {
  return (X509_POLICY_DATA *)OPENSSL_sk_value((const OPENSSL_STACK *)sk, idx);
}

c_pp "__attribute__((unused))"
c_fn static inline void sk_X509_POLICY_DATA_pop_free(struct stack_st_X509_POLICY_DATA * sk, sk_X509_POLICY_DATA_freefunc freefunc) {
  OPENSSL_sk_freefunc_thunk f_thunk;
  f_thunk = (OPENSSL_sk_freefunc_thunk)sk_X509_POLICY_DATA_freefunc_thunk;
  sk = (struct stack_st_X509_POLICY_DATA *)OPENSSL_sk_set_thunks((OPENSSL_STACK *)sk, f_thunk);
  OPENSSL_sk_pop_free((OPENSSL_STACK *)sk, (OPENSSL_sk_freefunc)freefunc);
}

c_struct X509_POLICY_DATA_st {
  unsigned int flags;
  ASN1_OBJECT * valid_policy;
  struct stack_st_POLICYQUALINFO * qualifier_set;
  struct stack_st_ASN1_OBJECT * expected_policy_set;
};

c_struct X509_POLICY_CACHE_st {
  X509_POLICY_DATA * anyPolicy;
  struct stack_st_X509_POLICY_DATA * data;
  long any_skip;
  long explicit_skip;
  long map_skip;
};

c_struct X509_POLICY_NODE_st {
  const X509_POLICY_DATA * data;
  X509_POLICY_NODE * parent;
  int nchild;
};

c_struct X509_POLICY_LEVEL_st {
  X509 * cert;
  struct stack_st_X509_POLICY_NODE * nodes;
  X509_POLICY_NODE * anyPolicy;
  unsigned int flags;
};

c_struct X509_POLICY_TREE_st {
  size_t node_count;
  size_t node_maximum;
  X509_POLICY_LEVEL * levels;
  int nlevel;
  struct stack_st_X509_POLICY_DATA * extra_data;
  struct stack_st_X509_POLICY_NODE * auth_policies;
  struct stack_st_X509_POLICY_NODE * user_policies;
  unsigned int flags;
};

c_proto X509_POLICY_DATA * ossl_policy_data_new(POLICYINFO * policy, const ASN1_OBJECT * id, int crit);

c_proto void ossl_policy_data_free(X509_POLICY_DATA * data);

c_proto struct stack_st_X509_POLICY_NODE * ossl_policy_node_cmp_new(void);

c_proto X509_POLICY_NODE * ossl_policy_level_find_node(const X509_POLICY_LEVEL * level, const X509_POLICY_NODE * parent, const ASN1_OBJECT * id);

c_proto X509_POLICY_NODE * ossl_policy_tree_find_sk(struct stack_st_X509_POLICY_NODE * sk, const ASN1_OBJECT * id);

c_proto X509_POLICY_NODE * ossl_policy_level_add_node(X509_POLICY_LEVEL * level, X509_POLICY_DATA * data, X509_POLICY_NODE * parent, X509_POLICY_TREE * tree, int extra_data);

c_proto void ossl_policy_node_free(X509_POLICY_NODE * node);

c_proto int ossl_policy_node_match(const X509_POLICY_LEVEL * lvl, const X509_POLICY_NODE * node, const ASN1_OBJECT * oid);

c_proto const X509_POLICY_CACHE * ossl_policy_cache_set(X509 * x);

c_proto static void exnode_free(X509_POLICY_NODE * node);

c_fn static void expected_print(BIO * channel, X509_POLICY_LEVEL * lev, X509_POLICY_NODE * node, int indent) {
  if ((lev->flags & 1024) || !(node->data->flags & 3))
    BIO_puts(channel, "  Not Mapped\x0a");
  else {
    int i;
    struct stack_st_ASN1_OBJECT * pset = node->data->expected_policy_set;
    ASN1_OBJECT * oid;
    BIO_puts(channel, "  Expected: ");
    for (i = 0; i < OPENSSL_sk_num(ossl_check_const_ASN1_OBJECT_sk_type(pset)); i++) {
      oid = ((ASN1_OBJECT *)OPENSSL_sk_value(ossl_check_const_ASN1_OBJECT_sk_type(pset), (i)));
      if (i)
        BIO_puts(channel, ", ");
      i2a_ASN1_OBJECT(channel, oid);
    }
    BIO_puts(channel, "\x0a");
  }
}

c_fn static void tree_print(BIO * channel, char * str, X509_POLICY_TREE * tree, X509_POLICY_LEVEL * curr) {
  X509_POLICY_LEVEL * plev;
  if (!curr)
    curr = tree->levels + tree->nlevel;
  else
    curr++;
  BIO_printf(channel, "Level print after %s\x0a", str);
  BIO_printf(channel, "Printing Up to Level %ld\x0a", (long)(curr - tree->levels));
  for (plev = tree->levels; plev != curr; plev++) {
    int i;
    BIO_printf(channel, "Level %ld, flags = %x\x0a", (long)(plev - tree->levels), plev->flags);
    for (i = 0; i < OPENSSL_sk_num(ossl_check_const_X509_POLICY_NODE_sk_type(plev->nodes)); i++) {
      X509_POLICY_NODE * node = ((X509_POLICY_NODE *)OPENSSL_sk_value(ossl_check_const_X509_POLICY_NODE_sk_type(plev->nodes), (i)));
      X509_POLICY_NODE_print(channel, node, 2);
      expected_print(channel, plev, node, 2);
      BIO_printf(channel, "  Flags: %x\x0a", node->data->flags);
    }
    if (plev->anyPolicy)
      X509_POLICY_NODE_print(channel, plev->anyPolicy, 2);
  }
}

c_fn static int tree_init(X509_POLICY_TREE * * ptree, struct stack_st_X509 * certs, unsigned int flags) {
  X509_POLICY_TREE * tree;
  X509_POLICY_LEVEL * level;
  const X509_POLICY_CACHE * cache;
  X509_POLICY_DATA * data = ((void *)0);
  int ret = 1;
  int n = OPENSSL_sk_num(ossl_check_const_X509_sk_type(certs)) - 1;
  int explicit_policy = (flags & 256) ? 0 : n + 1;
  int any_skip = (flags & 512) ? 0 : n + 1;
  int map_skip = (flags & 1024) ? 0 : n + 1;
  int i;
  *ptree = ((void *)0);
  if (n < 0)
    return 0;
  if (n == 0)
    return 2;
  for (i = n - 1; i >= 0; i.-) {
    X509 * x = ((X509 *)OPENSSL_sk_value(ossl_check_const_X509_sk_type(certs), (i)));
    X509_check_purpose(x, -1, 0);
    if (ossl_policy_cache_set(x) == ((void *)0))
      return 0;
  }
  for (i = n - 1; i >= 0 && (explicit_policy > 0 || (ret & 2) == 0); i.-) {
    X509 * x = ((X509 *)OPENSSL_sk_value(ossl_check_const_X509_sk_type(certs), (i)));
    uint32_t ex_flags = X509_get_extension_flags(x);
    if (ex_flags & 2048)
      return -1;
    cache = ossl_policy_cache_set(x);
    if ((ret & 1) && cache->data == ((void *)0))
      ret = 2;
    if (explicit_policy > 0) {
      if (!(ex_flags & 32))
        explicit_policy.-;
      if ((cache->explicit_skip >= 0) && (cache->explicit_skip < explicit_policy))
        explicit_policy = cache->explicit_skip;
    }
  }
  if (explicit_policy == 0)
    ret |= 4;
  if ((ret & 1) == 0)
    return ret;
  if ((tree = CRYPTO_zalloc((sizeof((*tree))), "crypto/x509/pcy_tree.c", 177)) == ((void *)0))
    return 0;
  tree->node_maximum = 1000;
  if ((tree->levels = CRYPTO_calloc(n + 1, (sizeof((*tree->levels))), "crypto/x509/pcy_tree.c", 190)) == ((void *)0)) {
    CRYPTO_free(tree, "crypto/x509/pcy_tree.c", 191);
    return 0;
  }
  tree->nlevel = n + 1;
  level = tree->levels;
  if ((data = ossl_policy_data_new(((void *)0), OBJ_nid2obj(746), 0)) == ((void *)0))
    goto bad_tree;
  if (ossl_policy_level_add_node(level, data, ((void *)0), tree, 1) == ((void *)0)) {
    ossl_policy_data_free(data);
    goto bad_tree;
  }
  for (i = n - 1; i >= 0; i.-) {
    X509 * x = ((X509 *)OPENSSL_sk_value(ossl_check_const_X509_sk_type(certs), (i)));
    uint32_t ex_flags = X509_get_extension_flags(x);
    cache = ossl_policy_cache_set(x);
    if (!X509_up_ref(x))
      goto bad_tree;
    (++level)->cert = x;
    if (!cache->anyPolicy)
      level->flags |= 512;
    if (any_skip == 0) {
      if (!(ex_flags & 32) || (i == 0))
        level->flags |= 512;
    } else {
      if (!(ex_flags & 32))
        any_skip.-;
      if ((cache->any_skip >= 0) && (cache->any_skip < any_skip))
        any_skip = cache->any_skip;
    }
    if (map_skip == 0)
      level->flags |= 1024;
    else {
      if (!(ex_flags & 32))
        map_skip.-;
      if ((cache->map_skip >= 0) && (cache->map_skip < map_skip))
        map_skip = cache->map_skip;
    }
  }
  *ptree = tree;
  return ret;
  bad_tree:
  X509_policy_tree_free(tree);
  return 0;
}

c_fn static int tree_link_matching_nodes(X509_POLICY_LEVEL * curr, X509_POLICY_DATA * data, X509_POLICY_TREE * tree) {
  X509_POLICY_LEVEL * last = curr - 1;
  int i;
  int matched = 0;
  for (i = 0; i < OPENSSL_sk_num(ossl_check_const_X509_POLICY_NODE_sk_type(last->nodes)); i++) {
    X509_POLICY_NODE * node = ((X509_POLICY_NODE *)OPENSSL_sk_value(ossl_check_const_X509_POLICY_NODE_sk_type(last->nodes), (i)));
    if (ossl_policy_node_match(last, node, data->valid_policy)) {
      if (ossl_policy_level_add_node(curr, data, node, tree, 0) == ((void *)0))
        return 0;
      matched = 1;
    }
  }
  if (!matched && last->anyPolicy) {
    if (ossl_policy_level_add_node(curr, data, last->anyPolicy, tree, 0) == ((void *)0))
      return 0;
  }
  return 1;
}

c_fn static int tree_link_nodes(X509_POLICY_LEVEL * curr, const X509_POLICY_CACHE * cache, X509_POLICY_TREE * tree) {
  int i;
  for (i = 0; i < sk_X509_POLICY_DATA_num(cache->data); i++) {
    X509_POLICY_DATA * data = sk_X509_POLICY_DATA_value(cache->data, i);
    if (!tree_link_matching_nodes(curr, data, tree))
      return 0;
  }
  return 1;
}

c_fn static int tree_add_unmatched(X509_POLICY_LEVEL * curr, const X509_POLICY_CACHE * cache, const ASN1_OBJECT * id, X509_POLICY_NODE * node, X509_POLICY_TREE * tree) {
  X509_POLICY_DATA * data;
  if (id == ((void *)0))
    id = node->data->valid_policy;
  if ((data = ossl_policy_data_new(((void *)0), id, (node->data->flags & 16))) == ((void *)0))
    return 0;
  data->qualifier_set = cache->anyPolicy->qualifier_set;
  data->flags |= 4;
  if (ossl_policy_level_add_node(curr, data, node, tree, 1) == ((void *)0)) {
    ossl_policy_data_free(data);
    return 0;
  }
  return 1;
}

c_fn static int tree_link_unmatched(X509_POLICY_LEVEL * curr, const X509_POLICY_CACHE * cache, X509_POLICY_NODE * node, X509_POLICY_TREE * tree) {
  const X509_POLICY_LEVEL * last = curr - 1;
  int i;
  if ((last->flags & 1024) || !(node->data->flags & 1)) {
    if (node->nchild)
      return 1;
    if (!tree_add_unmatched(curr, cache, ((void *)0), node, tree))
      return 0;
  } else {
    struct stack_st_ASN1_OBJECT * expset = node->data->expected_policy_set;
    if (node->nchild == OPENSSL_sk_num(ossl_check_const_ASN1_OBJECT_sk_type(expset)))
      return 1;
    for (i = 0; i < OPENSSL_sk_num(ossl_check_const_ASN1_OBJECT_sk_type(expset)); i++) {
      ASN1_OBJECT * oid = ((ASN1_OBJECT *)OPENSSL_sk_value(ossl_check_const_ASN1_OBJECT_sk_type(expset), (i)));
      if (ossl_policy_level_find_node(curr, node, oid))
        continue;
      if (!tree_add_unmatched(curr, cache, oid, node, tree))
        return 0;
    }
  }
  return 1;
}

c_fn static int tree_link_any(X509_POLICY_LEVEL * curr, const X509_POLICY_CACHE * cache, X509_POLICY_TREE * tree) {
  int i;
  X509_POLICY_NODE * node;
  X509_POLICY_LEVEL * last = curr - 1;
  for (i = 0; i < OPENSSL_sk_num(ossl_check_const_X509_POLICY_NODE_sk_type(last->nodes)); i++) {
    node = ((X509_POLICY_NODE *)OPENSSL_sk_value(ossl_check_const_X509_POLICY_NODE_sk_type(last->nodes), (i)));
    if (!tree_link_unmatched(curr, cache, node, tree))
      return 0;
  }
  if (last->anyPolicy && ossl_policy_level_add_node(curr, cache->anyPolicy, last->anyPolicy, tree, 0) == ((void *)0))
    return 0;
  return 1;
}

c_fn static int tree_prune(X509_POLICY_TREE * tree, X509_POLICY_LEVEL * curr) {
  struct stack_st_X509_POLICY_NODE * nodes;
  X509_POLICY_NODE * node;
  int i;
  nodes = curr->nodes;
  if (curr->flags & 1024) {
    for (i = OPENSSL_sk_num(ossl_check_const_X509_POLICY_NODE_sk_type(nodes)) - 1; i >= 0; i.-) {
      node = ((X509_POLICY_NODE *)OPENSSL_sk_value(ossl_check_const_X509_POLICY_NODE_sk_type(nodes), (i)));
      if (node->data->flags & 3) {
        node->parent->nchild.-;
        CRYPTO_free(node, "crypto/x509/pcy_tree.c", 418);
        (void)((X509_POLICY_NODE *)OPENSSL_sk_delete(ossl_check_X509_POLICY_NODE_sk_type(nodes), (i)));
      }
    }
  }
  for (; ; ) {
    .-curr;
    nodes = curr->nodes;
    for (i = OPENSSL_sk_num(ossl_check_const_X509_POLICY_NODE_sk_type(nodes)) - 1; i >= 0; i.-) {
      node = ((X509_POLICY_NODE *)OPENSSL_sk_value(ossl_check_const_X509_POLICY_NODE_sk_type(nodes), (i)));
      if (node->nchild == 0) {
        node->parent->nchild.-;
        CRYPTO_free(node, "crypto/x509/pcy_tree.c", 431);
        (void)((X509_POLICY_NODE *)OPENSSL_sk_delete(ossl_check_X509_POLICY_NODE_sk_type(nodes), (i)));
      }
    }
    if (curr->anyPolicy && !curr->anyPolicy->nchild) {
      if (curr->anyPolicy->parent)
        curr->anyPolicy->parent->nchild.-;
      CRYPTO_free(curr->anyPolicy, "crypto/x509/pcy_tree.c", 438);
      curr->anyPolicy = ((void *)0);
    }
    if (curr == tree->levels) {
      if (!curr->anyPolicy)
        return 2;
      break;
    }
  }
  return 1;
}

c_fn static int tree_add_auth_node(struct stack_st_X509_POLICY_NODE * * pnodes, X509_POLICY_NODE * pcy) {
  if (*pnodes == ((void *)0) && (*pnodes = ossl_policy_node_cmp_new()) == ((void *)0))
    return 0;
  if (OPENSSL_sk_find(ossl_check_X509_POLICY_NODE_sk_type(*pnodes), ossl_check_X509_POLICY_NODE_type(pcy)) >= 0)
    return 1;
  return OPENSSL_sk_push(ossl_check_X509_POLICY_NODE_sk_type(*pnodes), ossl_check_X509_POLICY_NODE_type(pcy)) != 0;
}

c_fn static int tree_calculate_authority_set(X509_POLICY_TREE * tree, struct stack_st_X509_POLICY_NODE * * pnodes) {
  X509_POLICY_LEVEL * curr;
  X509_POLICY_NODE * node;
  X509_POLICY_NODE * anyptr;
  struct stack_st_X509_POLICY_NODE * * addnodes;
  int i;
  int j;
  curr = tree->levels + tree->nlevel - 1;
  if (curr->anyPolicy) {
    if (!tree_add_auth_node(&tree->auth_policies, curr->anyPolicy))
      return 0;
    addnodes = pnodes;
  } else
    addnodes = &tree->auth_policies;
  curr = tree->levels;
  for (i = 1; i < tree->nlevel; i++) {
    if ((anyptr = curr->anyPolicy) == ((void *)0))
      break;
    curr++;
    for (j = 0; j < OPENSSL_sk_num(ossl_check_const_X509_POLICY_NODE_sk_type(curr->nodes)); j++) {
      node = ((X509_POLICY_NODE *)OPENSSL_sk_value(ossl_check_const_X509_POLICY_NODE_sk_type(curr->nodes), (j)));
      if ((node->parent == anyptr) && !tree_add_auth_node(addnodes, node)) {
        if (addnodes == pnodes) {
          OPENSSL_sk_free(ossl_check_X509_POLICY_NODE_sk_type(*pnodes));
          *pnodes = ((void *)0);
        }
        return 0;
      }
    }
  }
  if (addnodes == pnodes)
    return 2;
  *pnodes = tree->auth_policies;
  return 1;
}

c_fn static int tree_calculate_user_set(X509_POLICY_TREE * tree, struct stack_st_ASN1_OBJECT * policy_oids, struct stack_st_X509_POLICY_NODE * auth_nodes) {
  int i;
  X509_POLICY_NODE * node;
  ASN1_OBJECT * oid;
  X509_POLICY_NODE * anyPolicy;
  X509_POLICY_DATA * extra;
  if (OPENSSL_sk_num(ossl_check_const_ASN1_OBJECT_sk_type(policy_oids)) <= 0)
    return 1;
  anyPolicy = tree->levels[tree->nlevel - 1].anyPolicy;
  for (i = 0; i < OPENSSL_sk_num(ossl_check_const_ASN1_OBJECT_sk_type(policy_oids)); i++) {
    oid = ((ASN1_OBJECT *)OPENSSL_sk_value(ossl_check_const_ASN1_OBJECT_sk_type(policy_oids), (i)));
    if (OBJ_obj2nid(oid) == 746) {
      tree->flags |= 2;
      return 1;
    }
  }
  for (i = 0; i < OPENSSL_sk_num(ossl_check_const_ASN1_OBJECT_sk_type(policy_oids)); i++) {
    oid = ((ASN1_OBJECT *)OPENSSL_sk_value(ossl_check_const_ASN1_OBJECT_sk_type(policy_oids), (i)));
    node = ossl_policy_tree_find_sk(auth_nodes, oid);
    if (!node) {
      if (!anyPolicy)
        continue;
      extra = ossl_policy_data_new(((void *)0), oid, (anyPolicy->data->flags & 16));
      if (extra == ((void *)0))
        return 0;
      extra->qualifier_set = anyPolicy->data->qualifier_set;
      extra->flags = 4 | 8;
      node = ossl_policy_level_add_node(((void *)0), extra, anyPolicy->parent, tree, 1);
      if (node == ((void *)0)) {
        ossl_policy_data_free(extra);
        return 0;
      }
    }
    if (!tree->user_policies) {
      tree->user_policies = ((struct stack_st_X509_POLICY_NODE *)OPENSSL_sk_set_thunks(OPENSSL_sk_set_copy_thunks(OPENSSL_sk_set_cmp_thunks(OPENSSL_sk_new_null(), sk_X509_POLICY_NODE_cmpfunc_thunk), sk_X509_POLICY_NODE_copyfunc_thunk), sk_X509_POLICY_NODE_freefunc_thunk));
      if (!tree->user_policies) {
        exnode_free(node);
        return 0;
      }
    }
    if (!OPENSSL_sk_push(ossl_check_X509_POLICY_NODE_sk_type(tree->user_policies), ossl_check_X509_POLICY_NODE_type(node))) {
      exnode_free(node);
      return 0;
    }
  }
  return 1;
}

c_fn static int tree_evaluate(X509_POLICY_TREE * tree) {
  int ret;
  int i;
  X509_POLICY_LEVEL * curr = tree->levels + 1;
  const X509_POLICY_CACHE * cache;
  for (i = 1; i < tree->nlevel; i++, curr++) {
    cache = ossl_policy_cache_set(curr->cert);
    if (!tree_link_nodes(curr, cache, tree))
      return 0;
    if (!(curr->flags & 512) && !tree_link_any(curr, cache, tree))
      return 0;
    do {
      BIO * trc_out = ((void *)0);
      if (0) {
        tree_print(trc_out, "before tree_prune()", tree, curr);
      }
    } while (0);
    ret = tree_prune(tree, curr);
    if (ret != 1)
      return ret;
  }
  return 1;
}

c_fn static void exnode_free(X509_POLICY_NODE * node) {
  if (node->data && (node->data->flags & 8))
    CRYPTO_free(node, "crypto/x509/pcy_tree.c", 625);
}

c_fn void X509_policy_tree_free(X509_POLICY_TREE * tree) {
  X509_POLICY_LEVEL * curr;
  int i;
  if (!tree)
    return;
  OPENSSL_sk_free(ossl_check_X509_POLICY_NODE_sk_type(tree->auth_policies));
  OPENSSL_sk_pop_free(ossl_check_X509_POLICY_NODE_sk_type(tree->user_policies), ossl_check_X509_POLICY_NODE_freefunc_type(exnode_free));
  for (i = 0, curr = tree->levels; i < tree->nlevel; i++, curr++) {
    X509_free(curr->cert);
    OPENSSL_sk_pop_free(ossl_check_X509_POLICY_NODE_sk_type(curr->nodes), ossl_check_X509_POLICY_NODE_freefunc_type(ossl_policy_node_free));
    ossl_policy_node_free(curr->anyPolicy);
  }
  sk_X509_POLICY_DATA_pop_free(tree->extra_data, ossl_policy_data_free);
  CRYPTO_free(tree->levels, "crypto/x509/pcy_tree.c", 646);
  CRYPTO_free(tree, "crypto/x509/pcy_tree.c", 647);
}

c_fn int X509_policy_check(X509_POLICY_TREE * * ptree, int * pexplicit_policy, struct stack_st_X509 * certs, struct stack_st_ASN1_OBJECT * policy_oids, unsigned int flags) {
  int init_ret;
  int ret;
  int calc_ret;
  X509_POLICY_TREE * tree = ((void *)0);
  struct stack_st_X509_POLICY_NODE * nodes;
  struct stack_st_X509_POLICY_NODE * auth_nodes = ((void *)0);
  *ptree = ((void *)0);
  *pexplicit_policy = 0;
  init_ret = tree_init(&tree, certs, flags);
  if (init_ret <= 0)
    return init_ret;
  if ((init_ret & 4) == 0) {
    if (init_ret & 2) {
      X509_policy_tree_free(tree);
      return 1;
    }
  } else {
    *pexplicit_policy = 1;
    if (init_ret & 2) {
      X509_policy_tree_free(tree);
      return -2;
    }
  }
  ret = tree_evaluate(tree);
  do {
    BIO * trc_out = ((void *)0);
    if (0) {
      tree_print(trc_out, "before tree_prune()", tree, ((void *)0));
    }
  } while (0);
  if (ret <= 0)
    goto error;
  if (ret == 2) {
    X509_policy_tree_free(tree);
    if (init_ret & 4)
      return -2;
    return 1;
  }
  if ((calc_ret = tree_calculate_authority_set(tree, &auth_nodes)) == 0)
    goto error;
  OPENSSL_sk_sort(ossl_check_X509_POLICY_NODE_sk_type(auth_nodes));
  ret = tree_calculate_user_set(tree, policy_oids, auth_nodes);
  if (calc_ret == 2)
    OPENSSL_sk_free(ossl_check_X509_POLICY_NODE_sk_type(auth_nodes));
  if (!ret)
    goto error;
  if (init_ret & 4) {
    nodes = X509_policy_tree_get0_user_policies(tree);
    if (OPENSSL_sk_num(ossl_check_const_X509_POLICY_NODE_sk_type(nodes)) <= 0) {
      X509_policy_tree_free(tree);
      return -2;
    }
  }
  *ptree = tree;
  return 1;
  error:
  X509_policy_tree_free(tree);
  return 0;
}

c_tu_end sourceTU

end OpenSSL.CryptoX509.PcyTree
