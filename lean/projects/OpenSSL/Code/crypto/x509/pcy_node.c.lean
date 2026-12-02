import C99.DSL

set_option maxRecDepth 2000000
set_option maxHeartbeats 0

namespace OpenSSL.CryptoX509.PcyNode

open C99

c_tu_begin sourceTU "crypto/x509/pcy_node.c"


c_typedef unsigned long size_t;

c_fwd struct stack_st;

c_typedef struct stack_st OPENSSL_STACK;

c_typedef int (*OPENSSL_sk_compfunc)(const void *, const void *);

c_typedef void (*OPENSSL_sk_freefunc)(void *);

c_typedef void (*OPENSSL_sk_freefunc_thunk)(OPENSSL_sk_freefunc, void *);

c_typedef void * (*OPENSSL_sk_copyfunc)(const void *);

c_typedef void * (*OPENSSL_sk_copyfunc_thunk)(OPENSSL_sk_copyfunc, const void *);

c_proto int OPENSSL_sk_num(const OPENSSL_STACK * arg0);

c_proto void * OPENSSL_sk_value(const OPENSSL_STACK * arg0, int arg1);

c_proto OPENSSL_STACK * OPENSSL_sk_new(OPENSSL_sk_compfunc cmp);

c_proto OPENSSL_STACK * OPENSSL_sk_new_null(void);

c_proto OPENSSL_STACK * OPENSSL_sk_set_thunks(OPENSSL_STACK * st, OPENSSL_sk_freefunc_thunk f_thunk);

c_typedef int (*c2lean_fp_1)(const void *, const void *);

c_proto OPENSSL_STACK * OPENSSL_sk_set_cmp_thunks(OPENSSL_STACK * st, int (*c_thunk)(c2lean_fp_1, const void *, const void *));

c_proto OPENSSL_STACK * OPENSSL_sk_set_copy_thunks(OPENSSL_STACK * st, OPENSSL_sk_copyfunc_thunk cp_thunk);

c_proto int OPENSSL_sk_find(const OPENSSL_STACK * st, const void * data);

c_proto int OPENSSL_sk_push(OPENSSL_STACK * st, const void * data);

c_proto void * OPENSSL_sk_pop(OPENSSL_STACK * st);

c_fwd struct asn1_object_st;

c_typedef struct asn1_object_st ASN1_OBJECT;

c_fwd struct x509_st;

c_typedef struct x509_st X509;

c_fwd struct X509_POLICY_NODE_st;

c_typedef struct X509_POLICY_NODE_st X509_POLICY_NODE;

c_fwd struct X509_POLICY_LEVEL_st;

c_typedef struct X509_POLICY_LEVEL_st X509_POLICY_LEVEL;

c_fwd struct X509_POLICY_TREE_st;

c_typedef struct X509_POLICY_TREE_st X509_POLICY_TREE;

c_pp "void * CRYPTO_zalloc(size_t, const char *, int) __attribute__((malloc));"
c_proto void * CRYPTO_zalloc(size_t num, const char * file, int line);

c_proto void CRYPTO_free(void * ptr, const char * file, int line);

c_fwd struct stack_st_ASN1_OBJECT;

c_pp "__attribute__((unused))"
c_fn static inline const OPENSSL_STACK * ossl_check_const_ASN1_OBJECT_sk_type(const struct stack_st_ASN1_OBJECT * sk) {
  return (const OPENSSL_STACK *)sk;
}

c_proto int OBJ_obj2nid(const ASN1_OBJECT * o);

c_proto int OBJ_cmp(const ASN1_OBJECT * a, const ASN1_OBJECT * b);

c_fwd struct stack_st_X509_POLICY_NODE;

c_fwd struct stack_st_POLICYQUALINFO;

c_typedef int (*sk_X509_POLICY_NODE_compfunc)(const X509_POLICY_NODE *const *, const X509_POLICY_NODE *const *);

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
c_fn static inline OPENSSL_sk_compfunc ossl_check_X509_POLICY_NODE_compfunc_type(sk_X509_POLICY_NODE_compfunc cmp) {
  return (OPENSSL_sk_compfunc)cmp;
}

c_proto void ERR_new(void);

c_proto void ERR_set_debug(const char * file, int line, const char * func);

c_proto void ERR_set_error(int lib, int reason, const char * fmt, ...);

c_fwd struct X509_POLICY_DATA_st;

c_typedef struct X509_POLICY_DATA_st X509_POLICY_DATA;

c_fwd struct stack_st_X509_POLICY_DATA;

c_typedef void (*sk_X509_POLICY_DATA_freefunc)(X509_POLICY_DATA *);

c_typedef X509_POLICY_DATA * (*sk_X509_POLICY_DATA_copyfunc)(const X509_POLICY_DATA *);

c_fn static inline void sk_X509_POLICY_DATA_freefunc_thunk(OPENSSL_sk_freefunc freefunc_arg, void * ptr) {
  sk_X509_POLICY_DATA_freefunc freefunc = (sk_X509_POLICY_DATA_freefunc)freefunc_arg;
  freefunc((X509_POLICY_DATA *)ptr);
}

c_fn static inline void * sk_X509_POLICY_DATA_copyfunc_thunk(OPENSSL_sk_copyfunc copyfunc_arg, const void * ptr) {
  sk_X509_POLICY_DATA_copyfunc copyfunc = (sk_X509_POLICY_DATA_copyfunc)copyfunc_arg;
  return (void *)copyfunc((const X509_POLICY_DATA *)ptr);
}

c_fn static inline int sk_X509_POLICY_DATA_cmpfunc_thunk(int (*cmp)(const void *, const void *), const void * a, const void * b) {
  int (*realcmp)(const X509_POLICY_DATA *const *, const X509_POLICY_DATA *const *) = (int (*)(const X509_POLICY_DATA *const *, const X509_POLICY_DATA *const *))(cmp);
  const X509_POLICY_DATA *const * at = (const X509_POLICY_DATA *const *)a;
  const X509_POLICY_DATA *const * bt = (const X509_POLICY_DATA *const *)b;
  return realcmp(at, bt);
}

c_pp "__attribute__((unused))"
c_fn static inline struct stack_st_X509_POLICY_DATA * sk_X509_POLICY_DATA_new_null(void) {
  OPENSSL_STACK * ret = OPENSSL_sk_new_null();
  OPENSSL_sk_freefunc_thunk f_thunk;
  f_thunk = (OPENSSL_sk_freefunc_thunk)sk_X509_POLICY_DATA_freefunc_thunk;
  OPENSSL_sk_set_cmp_thunks(ret, sk_X509_POLICY_DATA_cmpfunc_thunk);
  OPENSSL_sk_set_copy_thunks(ret, sk_X509_POLICY_DATA_copyfunc_thunk);
  return (struct stack_st_X509_POLICY_DATA *)OPENSSL_sk_set_thunks(ret, f_thunk);
}

c_pp "__attribute__((unused))"
c_fn static inline int sk_X509_POLICY_DATA_push(struct stack_st_X509_POLICY_DATA * sk, X509_POLICY_DATA * ptr) {
  return OPENSSL_sk_push((OPENSSL_STACK *)sk, (const void *)ptr);
}

c_struct X509_POLICY_DATA_st {
  unsigned int flags;
  ASN1_OBJECT * valid_policy;
  struct stack_st_POLICYQUALINFO * qualifier_set;
  struct stack_st_ASN1_OBJECT * expected_policy_set;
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

c_proto struct stack_st_X509_POLICY_NODE * ossl_policy_node_cmp_new(void);

c_proto void ossl_policy_node_free(X509_POLICY_NODE * node);

c_fn static int node_cmp(const X509_POLICY_NODE *const * a, const X509_POLICY_NODE *const * b) {
  return OBJ_cmp((*a)->data->valid_policy, (*b)->data->valid_policy);
}

c_fn struct stack_st_X509_POLICY_NODE * ossl_policy_node_cmp_new(void) {
  return ((struct stack_st_X509_POLICY_NODE *)OPENSSL_sk_set_thunks(OPENSSL_sk_set_copy_thunks(OPENSSL_sk_set_cmp_thunks(OPENSSL_sk_new(ossl_check_X509_POLICY_NODE_compfunc_type(node_cmp)), sk_X509_POLICY_NODE_cmpfunc_thunk), sk_X509_POLICY_NODE_copyfunc_thunk), sk_X509_POLICY_NODE_freefunc_thunk));
}

c_fn X509_POLICY_NODE * ossl_policy_tree_find_sk(struct stack_st_X509_POLICY_NODE * nodes, const ASN1_OBJECT * id) {
  X509_POLICY_DATA n;
  X509_POLICY_NODE l;
  int idx;
  n.valid_policy = (ASN1_OBJECT *)id;
  l.data = &n;
  idx = OPENSSL_sk_find(ossl_check_X509_POLICY_NODE_sk_type(nodes), ossl_check_X509_POLICY_NODE_type(&l));
  return ((X509_POLICY_NODE *)OPENSSL_sk_value(ossl_check_const_X509_POLICY_NODE_sk_type(nodes), (idx)));
}

c_fn X509_POLICY_NODE * ossl_policy_level_find_node(const X509_POLICY_LEVEL * level, const X509_POLICY_NODE * parent, const ASN1_OBJECT * id) {
  X509_POLICY_NODE * node;
  int i;
  for (i = 0; i < OPENSSL_sk_num(ossl_check_const_X509_POLICY_NODE_sk_type(level->nodes)); i++) {
    node = ((X509_POLICY_NODE *)OPENSSL_sk_value(ossl_check_const_X509_POLICY_NODE_sk_type(level->nodes), (i)));
    if (node->parent == parent) {
      if (!OBJ_cmp(node->data->valid_policy, id))
        return node;
    }
  }
  return ((void *)0);
}

c_fn X509_POLICY_NODE * ossl_policy_level_add_node(X509_POLICY_LEVEL * level, X509_POLICY_DATA * data, X509_POLICY_NODE * parent, X509_POLICY_TREE * tree, int extra_data) {
  X509_POLICY_NODE * node;
  if (tree->node_maximum > 0 && tree->node_count >= tree->node_maximum)
    return ((void *)0);
  node = CRYPTO_zalloc((sizeof((*node))), "crypto/x509/pcy_node.c", 70);
  if (node == ((void *)0))
    return ((void *)0);
  node->data = data;
  node->parent = parent;
  if (level != ((void *)0)) {
    if (OBJ_obj2nid(data->valid_policy) == 746) {
      if (level->anyPolicy)
        goto node_error;
      level->anyPolicy = node;
    } else {
      if (level->nodes == ((void *)0))
        level->nodes = ossl_policy_node_cmp_new();
      if (level->nodes == ((void *)0)) {
        (ERR_new(), ERR_set_debug("crypto/x509/pcy_node.c", 85, __func__), ERR_set_error)((34), ((11 | (2 << 18L))), ((void *)0));
        goto node_error;
      }
      if (!OPENSSL_sk_push(ossl_check_X509_POLICY_NODE_sk_type(level->nodes), ossl_check_X509_POLICY_NODE_type(node))) {
        (ERR_new(), ERR_set_debug("crypto/x509/pcy_node.c", 89, __func__), ERR_set_error)((34), ((15 | (2 << 18L))), ((void *)0));
        goto node_error;
      }
    }
  }
  if (extra_data) {
    if (tree->extra_data == ((void *)0))
      tree->extra_data = sk_X509_POLICY_DATA_new_null();
    if (tree->extra_data == ((void *)0)) {
      (ERR_new(), ERR_set_debug("crypto/x509/pcy_node.c", 99, __func__), ERR_set_error)((34), ((15 | (2 << 18L))), ((void *)0));
      goto extra_data_error;
    }
    if (!sk_X509_POLICY_DATA_push(tree->extra_data, data)) {
      (ERR_new(), ERR_set_debug("crypto/x509/pcy_node.c", 103, __func__), ERR_set_error)((34), ((15 | (2 << 18L))), ((void *)0));
      goto extra_data_error;
    }
  }
  tree->node_count++;
  if (parent)
    parent->nchild++;
  return node;
  extra_data_error:
  if (level != ((void *)0)) {
    if (level->anyPolicy == node)
      level->anyPolicy = ((void *)0);
    else
      (void)((X509_POLICY_NODE *)OPENSSL_sk_pop(ossl_check_X509_POLICY_NODE_sk_type(level->nodes)));
  }
  node_error:
  ossl_policy_node_free(node);
  return ((void *)0);
}

c_fn void ossl_policy_node_free(X509_POLICY_NODE * node) {
  CRYPTO_free(node, "crypto/x509/pcy_node.c", 129);
}

c_fn int ossl_policy_node_match(const X509_POLICY_LEVEL * lvl, const X509_POLICY_NODE * node, const ASN1_OBJECT * oid) {
  int i;
  ASN1_OBJECT * policy_oid;
  const X509_POLICY_DATA * x = node->data;
  if ((lvl->flags & 1024) || !(x->flags & 3)) {
    if (!OBJ_cmp(x->valid_policy, oid))
      return 1;
    return 0;
  }
  for (i = 0; i < OPENSSL_sk_num(ossl_check_const_ASN1_OBJECT_sk_type(x->expected_policy_set)); i++) {
    policy_oid = ((ASN1_OBJECT *)OPENSSL_sk_value(ossl_check_const_ASN1_OBJECT_sk_type(x->expected_policy_set), (i)));
    if (!OBJ_cmp(policy_oid, oid))
      return 1;
  }
  return 0;
}

c_tu_end sourceTU

end OpenSSL.CryptoX509.PcyNode
