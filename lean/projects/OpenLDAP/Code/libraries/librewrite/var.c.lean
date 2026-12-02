import C99.DSL

set_option maxRecDepth 2000000
set_option maxHeartbeats 0

namespace OpenLDAP.Librewrite.Var

open C99

c_tu_begin sourceTU "libraries/librewrite/var.c"


c_typedef unsigned long size_t;

c_typedef char * __caddr_t;

c_pp "extern void __assert_fail(const char *, const char *, unsigned int, const char *) __attribute__((nothrow, cold, noreturn));"
c_proto extern void __assert_fail(const char * __assertion, const char * __file, unsigned int __line, const char * __function);

c_typedef __caddr_t caddr_t;

c_pp "extern void * memmove(void *, const void *, size_t) __attribute__((nothrow, nonnull(1, 2)));"
c_proto extern void * memmove(void * __dest, const void * __src, size_t __n);

c_pp "extern void * memset(void *, int, size_t) __attribute__((nothrow, nonnull(1)));"
c_proto extern void * memset(void * __s, int __c, size_t __n);

c_pp "extern unsigned long strlen(const char *) __attribute__((nothrow, pure, nonnull(1)));"
c_proto extern unsigned long strlen(const char * __s);

c_pp "extern int strcasecmp(const char *, const char *) __attribute__((nothrow, pure, nonnull(1, 2)));"
c_proto extern int strcasecmp(const char * __s1, const char * __s2);

c_typedef unsigned long ber_len_t;

c_struct berval {
  ber_len_t bv_len;
  char * bv_val;
};

c_proto extern void * ber_memcalloc(ber_len_t n, ber_len_t s);

c_proto extern void ber_memfree(void * p);

c_proto extern char * ber_strdup(const char * arg0);

c_fwd struct avlnode;

c_typedef struct avlnode Avlnode;

c_struct avlnode {
  void * avl_data;
  struct avlnode * avl_link[2];
  char avl_bits[2];
  signed char avl_bf;
};

c_typedef int (*AVL_CMP)(const void *, const void *);

c_typedef int (*AVL_DUP)(void *, void *);

c_typedef void (*AVL_FREE)(void *);

c_proto extern int ldap_avl_free(Avlnode * root, AVL_FREE dfree);

c_proto extern int ldap_avl_insert(Avlnode * * arg0, void * arg1, AVL_CMP arg2, AVL_DUP arg3);

c_proto extern void * ldap_avl_delete(Avlnode * * arg0, void * arg1, AVL_CMP arg2);

c_proto extern void * ldap_avl_find(Avlnode * arg0, const void * arg1, AVL_CMP arg2);

c_struct rewrite_var {
  char * lv_name;
  int lv_flags;
  struct berval lv_value;
};

c_proto extern struct rewrite_var * rewrite_var_find(Avlnode * tree, const char * name);

c_proto extern int rewrite_var_replace(struct rewrite_var * var, const char * value, int flags);

c_proto extern struct rewrite_var * rewrite_var_insert_f(Avlnode * * tree, const char * name, const char * value, int flags);

c_proto extern struct rewrite_var * rewrite_var_set_f(Avlnode * * tree, const char * name, const char * value, int flags);

c_proto extern int rewrite_var_delete(Avlnode * tree);

c_fn static int rewrite_var_cmp(const void * c1, const void * c2) {
  const struct rewrite_var * v1;
  const struct rewrite_var * v2;
  v1 = (const struct rewrite_var *)c1;
  v2 = (const struct rewrite_var *)c2;
  ((void)(sizeof(((v1 != ((void *)0)) ? 1 : 0))), __c_stmt_expr({ if (v1 != ((void *)0)) { } else __assert_fail("v1 != NULL", "var.c", 38, __PRETTY_FUNCTION__); }));
  ((void)(sizeof(((v2 != ((void *)0)) ? 1 : 0))), __c_stmt_expr({ if (v2 != ((void *)0)) { } else __assert_fail("v2 != NULL", "var.c", 39, __PRETTY_FUNCTION__); }));
  ((void)(sizeof(((v1->lv_name != ((void *)0)) ? 1 : 0))), __c_stmt_expr({ if (v1->lv_name != ((void *)0)) { } else __assert_fail("v1->lv_name != NULL", "var.c", 40, __PRETTY_FUNCTION__); }));
  ((void)(sizeof(((v2->lv_name != ((void *)0)) ? 1 : 0))), __c_stmt_expr({ if (v2->lv_name != ((void *)0)) { } else __assert_fail("v2->lv_name != NULL", "var.c", 41, __PRETTY_FUNCTION__); }));
  return strcasecmp(v1->lv_name, v2->lv_name);
}

c_fn static int rewrite_var_dup(void * c1, void * c2) {
  struct rewrite_var * v1;
  struct rewrite_var * v2;
  v1 = (struct rewrite_var *)c1;
  v2 = (struct rewrite_var *)c2;
  ((void)(sizeof(((v1 != ((void *)0)) ? 1 : 0))), __c_stmt_expr({ if (v1 != ((void *)0)) { } else __assert_fail("v1 != NULL", "var.c", 60, __PRETTY_FUNCTION__); }));
  ((void)(sizeof(((v2 != ((void *)0)) ? 1 : 0))), __c_stmt_expr({ if (v2 != ((void *)0)) { } else __assert_fail("v2 != NULL", "var.c", 61, __PRETTY_FUNCTION__); }));
  ((void)(sizeof(((v1->lv_name != ((void *)0)) ? 1 : 0))), __c_stmt_expr({ if (v1->lv_name != ((void *)0)) { } else __assert_fail("v1->lv_name != NULL", "var.c", 62, __PRETTY_FUNCTION__); }));
  ((void)(sizeof(((v2->lv_name != ((void *)0)) ? 1 : 0))), __c_stmt_expr({ if (v2->lv_name != ((void *)0)) { } else __assert_fail("v2->lv_name != NULL", "var.c", 63, __PRETTY_FUNCTION__); }));
  return (strcasecmp(v1->lv_name, v2->lv_name) == 0 ? -1 : 0);
}

c_fn static void rewrite_var_free(void * v_var) {
  struct rewrite_var * var = v_var;
  ((void)(sizeof(((var != ((void *)0)) ? 1 : 0))), __c_stmt_expr({ if (var != ((void *)0)) { } else __assert_fail("var != NULL", "var.c", 77, __PRETTY_FUNCTION__); }));
  ((void)(sizeof(((var->lv_name != ((void *)0)) ? 1 : 0))), __c_stmt_expr({ if (var->lv_name != ((void *)0)) { } else __assert_fail("var->lv_name != NULL", "var.c", 79, __PRETTY_FUNCTION__); }));
  ((void)(sizeof(((var->lv_value.bv_val != ((void *)0)) ? 1 : 0))), __c_stmt_expr({ if (var->lv_value.bv_val != ((void *)0)) { } else __assert_fail("var->lv_value.bv_val != NULL", "var.c", 80, __PRETTY_FUNCTION__); }));
  if (var->lv_flags & 4)
    ber_memfree(var->lv_name);
  if (var->lv_flags & 8)
    ber_memfree(var->lv_value.bv_val);
  ber_memfree(var);
}

c_fn int rewrite_var_delete(Avlnode * tree) {
  ldap_avl_free(tree, rewrite_var_free);
  return 0;
}

c_fn struct rewrite_var * rewrite_var_find(Avlnode * tree, const char * name) {
  struct rewrite_var var;
  ((void)(sizeof(((name != ((void *)0)) ? 1 : 0))), __c_stmt_expr({ if (name != ((void *)0)) { } else __assert_fail("name != NULL", "var.c", 112, __PRETTY_FUNCTION__); }));
  var.lv_name = (char *)name;
  return (struct rewrite_var *)ldap_avl_find(tree, (caddr_t)&var, rewrite_var_cmp);
}

c_fn int rewrite_var_replace(struct rewrite_var * var, const char * value, int flags) {
  ber_len_t len;
  ((void)(sizeof(((value != ((void *)0)) ? 1 : 0))), __c_stmt_expr({ if (value != ((void *)0)) { } else __assert_fail("value != NULL", "var.c", 128, __PRETTY_FUNCTION__); }));
  len = strlen(value);
  if (var->lv_flags & 8) {
    if (flags & 8) {
      if (len <= var->lv_value.bv_len) {
        (memmove(((var->lv_value.bv_val)), ((value)), ((len + 1))));
      } else {
        ber_memfree(var->lv_value.bv_val);
        var->lv_value.bv_val = ber_strdup(value);
      }
    } else {
      ber_memfree(var->lv_value.bv_val);
      var->lv_value.bv_val = (char *)value;
      var->lv_flags &= ~8;
    }
  } else {
    if (flags & 8) {
      var->lv_value.bv_val = ber_strdup(value);
      var->lv_flags |= 8;
    } else {
      var->lv_value.bv_val = (char *)value;
    }
  }
  if (var->lv_value.bv_val == ((void *)0)) {
    return -1;
  }
  var->lv_value.bv_len = len;
  return 0;
}

c_fn struct rewrite_var * rewrite_var_insert_f(Avlnode * * tree, const char * name, const char * value, int flags) {
  struct rewrite_var * var;
  int rc = 0;
  ((void)(sizeof(((tree != ((void *)0)) ? 1 : 0))), __c_stmt_expr({ if (tree != ((void *)0)) { } else __assert_fail("tree != NULL", "var.c", 181, __PRETTY_FUNCTION__); }));
  ((void)(sizeof(((name != ((void *)0)) ? 1 : 0))), __c_stmt_expr({ if (name != ((void *)0)) { } else __assert_fail("name != NULL", "var.c", 182, __PRETTY_FUNCTION__); }));
  ((void)(sizeof(((value != ((void *)0)) ? 1 : 0))), __c_stmt_expr({ if (value != ((void *)0)) { } else __assert_fail("value != NULL", "var.c", 183, __PRETTY_FUNCTION__); }));
  var = rewrite_var_find(*tree, name);
  if (var != ((void *)0)) {
    if (flags & 2) {
      (void)rewrite_var_replace(var, value, flags);
      goto cleanup;
    }
    rc = -1;
    goto cleanup;
  }
  var = ber_memcalloc((sizeof(struct rewrite_var)), 1);
  if (var == ((void *)0)) {
    return ((void *)0);
  }
  memset(var, 0, (sizeof(struct rewrite_var)));
  if (flags & 4) {
    var->lv_name = ber_strdup(name);
    if (var->lv_name == ((void *)0)) {
      rc = -1;
      goto cleanup;
    }
    var->lv_flags |= 4;
  } else {
    var->lv_name = (char *)name;
  }
  if (flags & 8) {
    var->lv_value.bv_val = ber_strdup(value);
    if (var->lv_value.bv_val == ((void *)0)) {
      rc = -1;
      goto cleanup;
    }
    var->lv_flags |= 8;
  } else {
    var->lv_value.bv_val = (char *)value;
  }
  var->lv_value.bv_len = strlen(value);
  rc = ldap_avl_insert(tree, (caddr_t)var, rewrite_var_cmp, rewrite_var_dup);
  cleanup:
  ;
  if (rc != 0 && var) {
    ldap_avl_delete(tree, (caddr_t)var, rewrite_var_cmp);
    rewrite_var_free(var);
    var = ((void *)0);
  }
  return var;
}

c_fn struct rewrite_var * rewrite_var_set_f(Avlnode * * tree, const char * name, const char * value, int flags) {
  struct rewrite_var * var;
  ((void)(sizeof(((tree != ((void *)0)) ? 1 : 0))), __c_stmt_expr({ if (tree != ((void *)0)) { } else __assert_fail("tree != NULL", "var.c", 252, __PRETTY_FUNCTION__); }));
  ((void)(sizeof(((name != ((void *)0)) ? 1 : 0))), __c_stmt_expr({ if (name != ((void *)0)) { } else __assert_fail("name != NULL", "var.c", 253, __PRETTY_FUNCTION__); }));
  ((void)(sizeof(((value != ((void *)0)) ? 1 : 0))), __c_stmt_expr({ if (value != ((void *)0)) { } else __assert_fail("value != NULL", "var.c", 254, __PRETTY_FUNCTION__); }));
  var = rewrite_var_find(*tree, name);
  if (var == ((void *)0)) {
    if (flags & 1) {
      return rewrite_var_insert_f(tree, name, value, flags);
    } else {
      return ((void *)0);
    }
  } else {
    ((void)(sizeof(((var->lv_value.bv_val != ((void *)0)) ? 1 : 0))), __c_stmt_expr({ if (var->lv_value.bv_val != ((void *)0)) { } else __assert_fail("var->lv_value.bv_val != NULL", "var.c", 266, __PRETTY_FUNCTION__); }));
    (void)rewrite_var_replace(var, value, flags);
  }
  return var;
}

c_tu_end sourceTU

end OpenLDAP.Librewrite.Var
