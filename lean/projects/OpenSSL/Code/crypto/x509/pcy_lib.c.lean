import C99.DSL

set_option maxRecDepth 2000000
set_option maxHeartbeats 0

namespace OpenSSL.CryptoX509.PcyLib

open C99

c_tu_begin sourceTU "crypto/x509/pcy_lib.c"


c_typedef unsigned long size_t;

c_fwd struct stack_st;

c_typedef struct stack_st OPENSSL_STACK;

c_proto int OPENSSL_sk_num(const OPENSSL_STACK * arg0);

c_proto void * OPENSSL_sk_value(const OPENSSL_STACK * arg0, int arg1);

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

c_fwd struct stack_st_ASN1_OBJECT;

c_fwd struct stack_st_X509_POLICY_NODE;

c_fwd struct stack_st_POLICYQUALINFO;

c_pp "__attribute__((unused))"
c_fn static inline const OPENSSL_STACK * ossl_check_const_X509_POLICY_NODE_sk_type(const struct stack_st_X509_POLICY_NODE * sk) {
  return (const OPENSSL_STACK *)sk;
}

c_fwd struct X509_POLICY_DATA_st;

c_typedef struct X509_POLICY_DATA_st X509_POLICY_DATA;

c_fwd struct stack_st_X509_POLICY_DATA;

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

c_fn int X509_policy_tree_level_count(const X509_POLICY_TREE * tree) {
  if (!tree)
    return 0;
  return tree->nlevel;
}

c_fn X509_POLICY_LEVEL * X509_policy_tree_get0_level(const X509_POLICY_TREE * tree, int i) {
  if (!tree || (i < 0) || (i >= tree->nlevel))
    return ((void *)0);
  return tree->levels + i;
}

c_fn struct stack_st_X509_POLICY_NODE * X509_policy_tree_get0_policies(const X509_POLICY_TREE * tree) {
  if (!tree)
    return ((void *)0);
  return tree->auth_policies;
}

c_fn struct stack_st_X509_POLICY_NODE * X509_policy_tree_get0_user_policies(const X509_POLICY_TREE * tree) {
  if (!tree)
    return ((void *)0);
  if (tree->flags & 2)
    return tree->auth_policies;
  else
    return tree->user_policies;
}

c_fn int X509_policy_level_node_count(X509_POLICY_LEVEL * level) {
  int n;
  if (!level)
    return 0;
  if (level->anyPolicy)
    n = 1;
  else
    n = 0;
  if (level->nodes)
    n += OPENSSL_sk_num(ossl_check_const_X509_POLICY_NODE_sk_type(level->nodes));
  return n;
}

c_fn X509_POLICY_NODE * X509_policy_level_get0_node(const X509_POLICY_LEVEL * level, int i) {
  if (!level)
    return ((void *)0);
  if (level->anyPolicy) {
    if (i == 0)
      return level->anyPolicy;
    i.-;
  }
  return ((X509_POLICY_NODE *)OPENSSL_sk_value(ossl_check_const_X509_POLICY_NODE_sk_type(level->nodes), (i)));
}

c_fn const ASN1_OBJECT * X509_policy_node_get0_policy(const X509_POLICY_NODE * node) {
  if (!node)
    return ((void *)0);
  return node->data->valid_policy;
}

c_fn struct stack_st_POLICYQUALINFO * X509_policy_node_get0_qualifiers(const X509_POLICY_NODE * node) {
  if (!node)
    return ((void *)0);
  return node->data->qualifier_set;
}

c_fn const X509_POLICY_NODE * X509_policy_node_get0_parent(const X509_POLICY_NODE * node) {
  if (!node)
    return ((void *)0);
  return node->parent;
}

c_tu_end sourceTU

end OpenSSL.CryptoX509.PcyLib
