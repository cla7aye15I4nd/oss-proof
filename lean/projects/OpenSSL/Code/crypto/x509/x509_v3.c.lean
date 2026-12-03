import C99.DSL

set_option maxRecDepth 2000000
set_option maxHeartbeats 0

namespace OpenSSL.CryptoX509.X509V3

open C99

c_tu_begin sourceTU "crypto/x509/x509_v3.c"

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

c_proto int OPENSSL_sk_insert(OPENSSL_STACK * sk, const void * data, int where);

c_proto void * OPENSSL_sk_delete(OPENSSL_STACK * st, int loc);

c_fwd struct asn1_string_st;

c_typedef struct asn1_string_st ASN1_OCTET_STRING;

c_typedef int ASN1_BOOLEAN;

c_fwd struct asn1_object_st;

c_typedef struct asn1_object_st ASN1_OBJECT;

c_proto void ASN1_OBJECT_free(ASN1_OBJECT * a);

c_proto int ASN1_OCTET_STRING_set(ASN1_OCTET_STRING * str, const unsigned char * data, int len);

c_proto void ERR_new(void);

c_proto void ERR_set_debug(const char * file, int line, const char * func);

c_proto void ERR_set_error(int lib, int reason, const char * fmt, ...);

c_proto extern ASN1_OBJECT * OBJ_dup(const ASN1_OBJECT * a);

c_proto ASN1_OBJECT * OBJ_nid2obj(int n);

c_proto int OBJ_cmp(const ASN1_OBJECT * a, const ASN1_OBJECT * b);

c_fwd struct X509_extension_st;

c_typedef struct X509_extension_st X509_EXTENSION;

c_fwd struct stack_st_X509_EXTENSION;

c_typedef void (*sk_X509_EXTENSION_freefunc)(X509_EXTENSION *);

c_typedef X509_EXTENSION * (*sk_X509_EXTENSION_copyfunc)(const X509_EXTENSION *);

c_fn static inline void sk_X509_EXTENSION_freefunc_thunk(OPENSSL_sk_freefunc freefunc_arg, void * ptr) {
  sk_X509_EXTENSION_freefunc freefunc = (sk_X509_EXTENSION_freefunc)freefunc_arg;
  freefunc((X509_EXTENSION *)ptr);
}

c_fn static inline void * sk_X509_EXTENSION_copyfunc_thunk(OPENSSL_sk_copyfunc copyfunc_arg, const void * ptr) {
  sk_X509_EXTENSION_copyfunc copyfunc = (sk_X509_EXTENSION_copyfunc)copyfunc_arg;
  return (void *)copyfunc((const X509_EXTENSION *)ptr);
}

c_fn static inline int sk_X509_EXTENSION_cmpfunc_thunk(int (*cmp)(const void *, const void *), const void * a, const void * b) {
  int (*realcmp)(const X509_EXTENSION *const *, const X509_EXTENSION *const *) = (int (*)(const X509_EXTENSION *const *, const X509_EXTENSION *const *))(cmp);
  const X509_EXTENSION *const * at = (const X509_EXTENSION *const *)a;
  const X509_EXTENSION *const * bt = (const X509_EXTENSION *const *)b;
  return realcmp(at, bt);
}

c_pp "__attribute__((unused))"
c_fn static inline X509_EXTENSION * ossl_check_X509_EXTENSION_type(X509_EXTENSION * ptr) {
  return ptr;
}

c_pp "__attribute__((unused))"
c_fn static inline const OPENSSL_STACK * ossl_check_const_X509_EXTENSION_sk_type(const struct stack_st_X509_EXTENSION * sk) {
  return (const OPENSSL_STACK *)sk;
}

c_pp "__attribute__((unused))"
c_fn static inline OPENSSL_STACK * ossl_check_X509_EXTENSION_sk_type(struct stack_st_X509_EXTENSION * sk) {
  return (OPENSSL_STACK *)sk;
}

c_proto extern X509_EXTENSION * X509_EXTENSION_dup(const X509_EXTENSION * a);

c_proto extern X509_EXTENSION * X509_EXTENSION_new(void);

c_proto extern void X509_EXTENSION_free(X509_EXTENSION * a);

c_proto int X509v3_get_ext_by_OBJ(const struct stack_st_X509_EXTENSION * x, const ASN1_OBJECT * obj, int lastpos);

c_proto X509_EXTENSION * X509v3_delete_ext(struct stack_st_X509_EXTENSION * x, int loc);

c_proto struct stack_st_X509_EXTENSION * X509v3_add_ext(struct stack_st_X509_EXTENSION * * x, const X509_EXTENSION * ex, int loc);

c_proto X509_EXTENSION * X509_EXTENSION_create_by_OBJ(X509_EXTENSION * * ex, const ASN1_OBJECT * obj, int crit, ASN1_OCTET_STRING * data);

c_proto int X509_EXTENSION_set_object(X509_EXTENSION * ex, const ASN1_OBJECT * obj);

c_proto int X509_EXTENSION_set_critical(X509_EXTENSION * ex, int crit);

c_proto int X509_EXTENSION_set_data(X509_EXTENSION * ex, const ASN1_OCTET_STRING * data);

c_proto const ASN1_OBJECT * X509_EXTENSION_get_object(const X509_EXTENSION * ex);

c_proto int X509_EXTENSION_get_critical(const X509_EXTENSION * ex);

c_struct asn1_string_st {
  int length;
  int type;
  unsigned char * data;
  long flags;
};

c_struct asn1_object_st {
  const char * sn;
  const char * ln;
  int nid;
  int length;
  const unsigned char * data;
  int flags;
};

c_struct X509_extension_st {
  ASN1_OBJECT * object;
  ASN1_BOOLEAN critical;
  ASN1_OCTET_STRING value;
};

c_proto int ossl_ignored_x509_extension(const X509_EXTENSION * ex, int flags);

c_fn int X509v3_get_ext_count(const struct stack_st_X509_EXTENSION * x) {
  int ret;
  if (x == ((void *)0))
    return 0;
  ret = OPENSSL_sk_num(ossl_check_const_X509_EXTENSION_sk_type(x));
  return ret > 0 ? ret : 0;
}

c_fn int X509v3_get_ext_by_NID(const struct stack_st_X509_EXTENSION * x, int nid, int lastpos) {
  ASN1_OBJECT * obj;
  obj = OBJ_nid2obj(nid);
  if (obj == ((void *)0))
    return -2;
  return X509v3_get_ext_by_OBJ(x, obj, lastpos);
}

c_fn int X509v3_get_ext_by_OBJ(const struct stack_st_X509_EXTENSION * sk, const ASN1_OBJECT * obj, int lastpos) {
  int n;
  X509_EXTENSION * ex;
  if (sk == ((void *)0))
    return -1;
  n = OPENSSL_sk_num(ossl_check_const_X509_EXTENSION_sk_type(sk));
  if (lastpos >= n)
    return -1;
  lastpos++;
  if (lastpos < 0)
    lastpos = 0;
  for (; lastpos < n; lastpos++) {
    ex = ((X509_EXTENSION *)OPENSSL_sk_value(ossl_check_const_X509_EXTENSION_sk_type(sk), (lastpos)));
    if (OBJ_cmp(ex->object, obj) == 0)
      return lastpos;
  }
  return -1;
}

c_fn int X509v3_get_ext_by_critical(const struct stack_st_X509_EXTENSION * sk, int crit, int lastpos) {
  int n;
  int c;
  X509_EXTENSION * ex;
  if (sk == ((void *)0))
    return -1;
  n = OPENSSL_sk_num(ossl_check_const_X509_EXTENSION_sk_type(sk));
  if (lastpos >= n)
    return -1;
  lastpos++;
  if (lastpos < 0)
    lastpos = 0;
  for (; lastpos < n; lastpos++) {
    ex = ((X509_EXTENSION *)OPENSSL_sk_value(ossl_check_const_X509_EXTENSION_sk_type(sk), (lastpos)));
    c = X509_EXTENSION_get_critical(ex);
    crit = crit != 0;
    if (c == crit)
      return lastpos;
  }
  return -1;
}

c_fn const X509_EXTENSION * X509v3_get_ext(const struct stack_st_X509_EXTENSION * x, int loc) {
  if (x == ((void *)0) || OPENSSL_sk_num(ossl_check_const_X509_EXTENSION_sk_type(x)) <= loc || loc < 0)
    return ((void *)0);
  else
    return ((X509_EXTENSION *)OPENSSL_sk_value(ossl_check_const_X509_EXTENSION_sk_type(x), (loc)));
}

c_fn X509_EXTENSION * X509v3_delete_ext(struct stack_st_X509_EXTENSION * x, int loc) {
  return ((X509_EXTENSION *)OPENSSL_sk_delete(ossl_check_X509_EXTENSION_sk_type(x), (loc)));
}

c_fn X509_EXTENSION * X509v3_delete_extension(struct stack_st_X509_EXTENSION * * x, int loc) {
  X509_EXTENSION * ext;
  if (x == ((void *)0))
    return ((void *)0);
  if ((ext = X509v3_delete_ext(*x, loc)) != ((void *)0) && OPENSSL_sk_num(ossl_check_const_X509_EXTENSION_sk_type(*x)) == 0) {
    OPENSSL_sk_free(ossl_check_X509_EXTENSION_sk_type(*x));
    *x = ((void *)0);
  }
  return ext;
}

c_fn struct stack_st_X509_EXTENSION * X509v3_add_ext(struct stack_st_X509_EXTENSION * * x, const X509_EXTENSION * ex, int loc) {
  X509_EXTENSION * new_ex = ((void *)0);
  int n;
  struct stack_st_X509_EXTENSION * sk = ((void *)0);
  if (x == ((void *)0)) {
    (ERR_new(), ERR_set_debug("crypto/x509/x509_v3.c", 128, __func__), ERR_set_error)((11), ((258 | ((1 << 18L) | (2 << 18L)))), ((void *)0));
    goto err;
  }
  if (*x == ((void *)0)) {
    if ((sk = ((struct stack_st_X509_EXTENSION *)OPENSSL_sk_set_thunks(OPENSSL_sk_set_copy_thunks(OPENSSL_sk_set_cmp_thunks(OPENSSL_sk_new_null(), sk_X509_EXTENSION_cmpfunc_thunk), sk_X509_EXTENSION_copyfunc_thunk), sk_X509_EXTENSION_freefunc_thunk))) == ((void *)0)) {
      (ERR_new(), ERR_set_debug("crypto/x509/x509_v3.c", 134, __func__), ERR_set_error)((11), ((15 | (2 << 18L))), ((void *)0));
      goto err;
    }
  } else
    sk = *x;
  if (ossl_ignored_x509_extension(ex, 16))
    goto done;
  n = OPENSSL_sk_num(ossl_check_const_X509_EXTENSION_sk_type(sk));
  if (loc > n)
    loc = n;
  else
    if (loc < 0)
      loc = n;
  if ((new_ex = X509_EXTENSION_dup(ex)) == ((void *)0)) {
    (ERR_new(), ERR_set_debug("crypto/x509/x509_v3.c", 150, __func__), ERR_set_error)((11), ((13 | (2 << 18L))), ((void *)0));
    goto err;
  }
  if (!OPENSSL_sk_insert(ossl_check_X509_EXTENSION_sk_type(sk), ossl_check_X509_EXTENSION_type(new_ex), (loc))) {
    (ERR_new(), ERR_set_debug("crypto/x509/x509_v3.c", 154, __func__), ERR_set_error)((11), ((15 | (2 << 18L))), ((void *)0));
    goto err;
  }
  done:
  if (*x == ((void *)0))
    *x = sk;
  return sk;
  err:
  X509_EXTENSION_free(new_ex);
  if (x != ((void *)0) && *x == ((void *)0))
    OPENSSL_sk_free(ossl_check_X509_EXTENSION_sk_type(sk));
  return ((void *)0);
}

c_fn struct stack_st_X509_EXTENSION * X509v3_add_extensions(struct stack_st_X509_EXTENSION * * target, const struct stack_st_X509_EXTENSION * exts) {
  int i;
  if (target == ((void *)0)) {
    (ERR_new(), ERR_set_debug("crypto/x509/x509_v3.c", 175, __func__), ERR_set_error)((11), ((258 | ((1 << 18L) | (2 << 18L)))), ((void *)0));
    return ((void *)0);
  }
  for (i = 0; i < OPENSSL_sk_num(ossl_check_const_X509_EXTENSION_sk_type(exts)); i++) {
    const X509_EXTENSION * ext = ((X509_EXTENSION *)OPENSSL_sk_value(ossl_check_const_X509_EXTENSION_sk_type(exts), (i)));
    const ASN1_OBJECT * obj = X509_EXTENSION_get_object(ext);
    int idx = X509v3_get_ext_by_OBJ(*target, obj, -1);
    if (idx != -1) {
      do {
        X509_EXTENSION_free(((X509_EXTENSION *)OPENSSL_sk_delete(ossl_check_X509_EXTENSION_sk_type(*target), (idx))));
        idx = X509v3_get_ext_by_OBJ(*target, obj, -1);
      } while (idx != -1);
    }
    if (!X509v3_add_ext(target, ext, -1))
      return ((void *)0);
  }
  return *target;
}

c_fn X509_EXTENSION * X509_EXTENSION_create_by_NID(X509_EXTENSION * * ex, int nid, int crit, ASN1_OCTET_STRING * data) {
  ASN1_OBJECT * obj;
  X509_EXTENSION * ret;
  obj = OBJ_nid2obj(nid);
  if (obj == ((void *)0)) {
    (ERR_new(), ERR_set_debug("crypto/x509/x509_v3.c", 207, __func__), ERR_set_error)((11), (109), ((void *)0));
    return ((void *)0);
  }
  ret = X509_EXTENSION_create_by_OBJ(ex, obj, crit, data);
  if (ret == ((void *)0))
    ASN1_OBJECT_free(obj);
  return ret;
}

c_fn X509_EXTENSION * X509_EXTENSION_create_by_OBJ(X509_EXTENSION * * ex, const ASN1_OBJECT * obj, int crit, ASN1_OCTET_STRING * data) {
  X509_EXTENSION * ret;
  if ((ex == ((void *)0)) || (*ex == ((void *)0))) {
    if ((ret = X509_EXTENSION_new()) == ((void *)0)) {
      (ERR_new(), ERR_set_debug("crypto/x509/x509_v3.c", 224, __func__), ERR_set_error)((11), ((13 | (2 << 18L))), ((void *)0));
      return ((void *)0);
    }
  } else
    ret = *ex;
  if (!X509_EXTENSION_set_object(ret, obj))
    goto err;
  if (!X509_EXTENSION_set_critical(ret, crit))
    goto err;
  if (!X509_EXTENSION_set_data(ret, data))
    goto err;
  if ((ex != ((void *)0)) && (*ex == ((void *)0)))
    *ex = ret;
  return ret;
  err:
  if ((ex == ((void *)0)) || (ret != *ex))
    X509_EXTENSION_free(ret);
  return ((void *)0);
}

c_fn int X509_EXTENSION_set_object(X509_EXTENSION * ex, const ASN1_OBJECT * obj) {
  ASN1_OBJECT * new_obj;
  if ((ex == ((void *)0)) || (obj == ((void *)0)))
    return 0;
  if ((new_obj = OBJ_dup(obj)) == ((void *)0))
    return 0;
  ASN1_OBJECT_free(ex->object);
  ex->object = new_obj;
  return 1;
}

c_fn int X509_EXTENSION_set_critical(X509_EXTENSION * ex, int crit) {
  if (ex == ((void *)0))
    return 0;
  ex->critical = (crit) ? 255 : 0;
  return 1;
}

c_fn int X509_EXTENSION_set_data(X509_EXTENSION * ex, const ASN1_OCTET_STRING * data) {
  int i;
  if (ex == ((void *)0))
    return 0;
  i = ASN1_OCTET_STRING_set(&ex->value, data->data, data->length);
  if (!i)
    return 0;
  return 1;
}

c_fn const ASN1_OBJECT * X509_EXTENSION_get_object(const X509_EXTENSION * ex) {
  if (ex == ((void *)0))
    return ((void *)0);
  return ex->object;
}

c_fn const ASN1_OCTET_STRING * X509_EXTENSION_get_data(const X509_EXTENSION * ex) {
  if (ex == ((void *)0))
    return ((void *)0);
  return &ex->value;
}

c_fn int X509_EXTENSION_get_critical(const X509_EXTENSION * ex) {
  if (ex == ((void *)0))
    return 0;
  if (ex->critical > 0)
    return 1;
  return 0;
}

c_tu_end sourceTU

end OpenSSL.CryptoX509.X509V3
