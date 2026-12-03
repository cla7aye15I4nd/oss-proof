import C99.DSL

set_option maxRecDepth 2000000
set_option maxHeartbeats 0

namespace OpenSSL.CryptoX509.X509Att

open C99

c_tu_begin sourceTU "crypto/x509/x509_att.c"


c_typedef unsigned long size_t;

c_typedef unsigned char __uint8_t;

c_typedef __uint8_t uint8_t;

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

c_proto int OPENSSL_sk_push(OPENSSL_STACK * st, const void * data);

c_fwd struct asn1_string_st;

c_typedef struct asn1_string_st ASN1_INTEGER;

c_typedef struct asn1_string_st ASN1_ENUMERATED;

c_typedef struct asn1_string_st ASN1_BIT_STRING;

c_typedef struct asn1_string_st ASN1_OCTET_STRING;

c_typedef struct asn1_string_st ASN1_PRINTABLESTRING;

c_typedef struct asn1_string_st ASN1_T61STRING;

c_typedef struct asn1_string_st ASN1_IA5STRING;

c_typedef struct asn1_string_st ASN1_GENERALSTRING;

c_typedef struct asn1_string_st ASN1_UNIVERSALSTRING;

c_typedef struct asn1_string_st ASN1_BMPSTRING;

c_typedef struct asn1_string_st ASN1_UTCTIME;

c_typedef struct asn1_string_st ASN1_GENERALIZEDTIME;

c_typedef struct asn1_string_st ASN1_VISIBLESTRING;

c_typedef struct asn1_string_st ASN1_UTF8STRING;

c_typedef struct asn1_string_st ASN1_STRING;

c_typedef int ASN1_BOOLEAN;

c_fwd struct asn1_type_st;

c_typedef struct asn1_type_st ASN1_TYPE;

c_fwd struct asn1_object_st;

c_typedef struct asn1_object_st ASN1_OBJECT;

c_fwd struct ASN1_VALUE_st;

c_typedef struct ASN1_VALUE_st ASN1_VALUE;

c_struct asn1_type_st {
  int type;
  union {
    char * ptr;
    ASN1_BOOLEAN boolean;
    ASN1_STRING * asn1_string;
    ASN1_OBJECT * object;
    ASN1_INTEGER * integer;
    ASN1_ENUMERATED * enumerated;
    ASN1_BIT_STRING * bit_string;
    ASN1_OCTET_STRING * octet_string;
    ASN1_PRINTABLESTRING * printablestring;
    ASN1_T61STRING * t61string;
    ASN1_IA5STRING * ia5string;
    ASN1_GENERALSTRING * generalstring;
    ASN1_BMPSTRING * bmpstring;
    ASN1_UNIVERSALSTRING * universalstring;
    ASN1_UTCTIME * utctime;
    ASN1_GENERALIZEDTIME * generalizedtime;
    ASN1_VISIBLESTRING * visiblestring;
    ASN1_UTF8STRING * utf8string;
    ASN1_STRING * set;
    ASN1_STRING * sequence;
    ASN1_VALUE * asn1_value;
  } value;
};

c_fwd struct stack_st_ASN1_TYPE;

c_pp "__attribute__((unused))"
c_fn static inline ASN1_TYPE * ossl_check_ASN1_TYPE_type(ASN1_TYPE * ptr) {
  return ptr;
}

c_pp "__attribute__((unused))"
c_fn static inline const OPENSSL_STACK * ossl_check_const_ASN1_TYPE_sk_type(const struct stack_st_ASN1_TYPE * sk) {
  return (const OPENSSL_STACK *)sk;
}

c_pp "__attribute__((unused))"
c_fn static inline OPENSSL_STACK * ossl_check_ASN1_TYPE_sk_type(struct stack_st_ASN1_TYPE * sk) {
  return (OPENSSL_STACK *)sk;
}

c_proto extern ASN1_TYPE * ASN1_TYPE_new(void);

c_proto extern void ASN1_TYPE_free(ASN1_TYPE * a);

c_proto int ASN1_TYPE_get(const ASN1_TYPE * a);

c_proto void ASN1_TYPE_set(ASN1_TYPE * a, int type, void * value);

c_proto int ASN1_TYPE_set1(ASN1_TYPE * a, int type, const void * value);

c_proto void ASN1_OBJECT_free(ASN1_OBJECT * a);

c_proto void ASN1_STRING_free(ASN1_STRING * a);

c_proto ASN1_STRING * ASN1_STRING_type_new(int type);

c_proto int ASN1_BIT_STRING_set1(ASN1_BIT_STRING * abs, const uint8_t * data, size_t length, int unused_bits);

c_proto ASN1_STRING * ASN1_STRING_set_by_NID(ASN1_STRING * * out, const unsigned char * in, int inlen, int inform, int nid);

c_proto void ERR_new(void);

c_proto void ERR_set_debug(const char * file, int line, const char * func);

c_proto void ERR_set_error(int lib, int reason, const char * fmt, ...);

c_proto extern ASN1_OBJECT * OBJ_dup(const ASN1_OBJECT * a);

c_proto ASN1_OBJECT * OBJ_nid2obj(int n);

c_proto const char * OBJ_nid2sn(int n);

c_proto int OBJ_obj2nid(const ASN1_OBJECT * o);

c_proto ASN1_OBJECT * OBJ_txt2obj(const char * s, int no_name);

c_proto int OBJ_cmp(const ASN1_OBJECT * a, const ASN1_OBJECT * b);

c_fwd struct x509_attributes_st;

c_typedef struct x509_attributes_st X509_ATTRIBUTE;

c_fwd struct stack_st_X509_ATTRIBUTE;

c_typedef void (*sk_X509_ATTRIBUTE_freefunc)(X509_ATTRIBUTE *);

c_typedef X509_ATTRIBUTE * (*sk_X509_ATTRIBUTE_copyfunc)(const X509_ATTRIBUTE *);

c_fn static inline void sk_X509_ATTRIBUTE_freefunc_thunk(OPENSSL_sk_freefunc freefunc_arg, void * ptr) {
  sk_X509_ATTRIBUTE_freefunc freefunc = (sk_X509_ATTRIBUTE_freefunc)freefunc_arg;
  freefunc((X509_ATTRIBUTE *)ptr);
}

c_fn static inline void * sk_X509_ATTRIBUTE_copyfunc_thunk(OPENSSL_sk_copyfunc copyfunc_arg, const void * ptr) {
  sk_X509_ATTRIBUTE_copyfunc copyfunc = (sk_X509_ATTRIBUTE_copyfunc)copyfunc_arg;
  return (void *)copyfunc((const X509_ATTRIBUTE *)ptr);
}

c_fn static inline int sk_X509_ATTRIBUTE_cmpfunc_thunk(int (*cmp)(const void *, const void *), const void * a, const void * b) {
  int (*realcmp)(const X509_ATTRIBUTE *const *, const X509_ATTRIBUTE *const *) = (int (*)(const X509_ATTRIBUTE *const *, const X509_ATTRIBUTE *const *))(cmp);
  const X509_ATTRIBUTE *const * at = (const X509_ATTRIBUTE *const *)a;
  const X509_ATTRIBUTE *const * bt = (const X509_ATTRIBUTE *const *)b;
  return realcmp(at, bt);
}

c_pp "__attribute__((unused))"
c_fn static inline X509_ATTRIBUTE * ossl_check_X509_ATTRIBUTE_type(X509_ATTRIBUTE * ptr) {
  return ptr;
}

c_pp "__attribute__((unused))"
c_fn static inline const OPENSSL_STACK * ossl_check_const_X509_ATTRIBUTE_sk_type(const struct stack_st_X509_ATTRIBUTE * sk) {
  return (const OPENSSL_STACK *)sk;
}

c_pp "__attribute__((unused))"
c_fn static inline OPENSSL_STACK * ossl_check_X509_ATTRIBUTE_sk_type(struct stack_st_X509_ATTRIBUTE * sk) {
  return (OPENSSL_STACK *)sk;
}

c_pp "__attribute__((unused))"
c_fn static inline OPENSSL_sk_freefunc ossl_check_X509_ATTRIBUTE_freefunc_type(sk_X509_ATTRIBUTE_freefunc fr) {
  return (OPENSSL_sk_freefunc)fr;
}

c_proto extern X509_ATTRIBUTE * X509_ATTRIBUTE_dup(const X509_ATTRIBUTE * a);

c_proto extern X509_ATTRIBUTE * X509_ATTRIBUTE_new(void);

c_proto extern void X509_ATTRIBUTE_free(X509_ATTRIBUTE * a);

c_proto int X509at_get_attr_by_NID(const struct stack_st_X509_ATTRIBUTE * x, int nid, int lastpos);

c_proto int X509at_get_attr_by_OBJ(const struct stack_st_X509_ATTRIBUTE * sk, const ASN1_OBJECT * obj, int lastpos);

c_proto X509_ATTRIBUTE * X509at_get_attr(const struct stack_st_X509_ATTRIBUTE * x, int loc);

c_proto struct stack_st_X509_ATTRIBUTE * X509at_add1_attr(struct stack_st_X509_ATTRIBUTE * * x, X509_ATTRIBUTE * attr);

c_proto X509_ATTRIBUTE * X509_ATTRIBUTE_create_by_NID(X509_ATTRIBUTE * * attr, int nid, int atrtype, const void * data, int len);

c_proto X509_ATTRIBUTE * X509_ATTRIBUTE_create_by_OBJ(X509_ATTRIBUTE * * attr, const ASN1_OBJECT * obj, int atrtype, const void * data, int len);

c_proto X509_ATTRIBUTE * X509_ATTRIBUTE_create_by_txt(X509_ATTRIBUTE * * attr, const char * atrname, int type, const unsigned char * bytes, int len);

c_proto int X509_ATTRIBUTE_set1_object(X509_ATTRIBUTE * attr, const ASN1_OBJECT * obj);

c_proto int X509_ATTRIBUTE_set1_data(X509_ATTRIBUTE * attr, int attrtype, const void * data, int len);

c_proto const void * X509_ATTRIBUTE_get0_data(const X509_ATTRIBUTE * attr, int idx, int atrtype, void * data);

c_proto int X509_ATTRIBUTE_count(const X509_ATTRIBUTE * attr);

c_proto const ASN1_TYPE * X509_ATTRIBUTE_get0_type(const X509_ATTRIBUTE * attr, int idx);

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

c_proto int ossl_asn1_string_set1_data(ASN1_STRING * str, const uint8_t * data, size_t len);

c_proto struct stack_st_X509_ATTRIBUTE * ossl_x509at_add1_attr(struct stack_st_X509_ATTRIBUTE * * x, const X509_ATTRIBUTE * attr);

c_proto struct stack_st_X509_ATTRIBUTE * ossl_x509at_add1_attr_by_OBJ(struct stack_st_X509_ATTRIBUTE * * x, const ASN1_OBJECT * obj, int type, const unsigned char * bytes, int len);

c_proto struct stack_st_X509_ATTRIBUTE * ossl_x509at_add1_attr_by_NID(struct stack_st_X509_ATTRIBUTE * * x, int nid, int type, const unsigned char * bytes, int len);

c_struct x509_attributes_st {
  ASN1_OBJECT * object;
  struct stack_st_ASN1_TYPE * set;
};

c_fn int X509at_get_attr_count(const struct stack_st_X509_ATTRIBUTE * x) {
  return OPENSSL_sk_num(ossl_check_const_X509_ATTRIBUTE_sk_type(x));
}

c_fn int X509at_get_attr_by_NID(const struct stack_st_X509_ATTRIBUTE * x, int nid, int lastpos) {
  const ASN1_OBJECT * obj = OBJ_nid2obj(nid);
  if (obj == ((void *)0))
    return -2;
  return X509at_get_attr_by_OBJ(x, obj, lastpos);
}

c_fn int X509at_get_attr_by_OBJ(const struct stack_st_X509_ATTRIBUTE * sk, const ASN1_OBJECT * obj, int lastpos) {
  int n;
  X509_ATTRIBUTE * ex;
  if (sk == ((void *)0))
    return -1;
  n = OPENSSL_sk_num(ossl_check_const_X509_ATTRIBUTE_sk_type(sk));
  if (lastpos >= n)
    return -1;
  lastpos++;
  if (lastpos < 0)
    lastpos = 0;
  for (; lastpos < n; lastpos++) {
    ex = ((X509_ATTRIBUTE *)OPENSSL_sk_value(ossl_check_const_X509_ATTRIBUTE_sk_type(sk), (lastpos)));
    if (OBJ_cmp(ex->object, obj) == 0)
      return lastpos;
  }
  return -1;
}

c_fn X509_ATTRIBUTE * X509at_get_attr(const struct stack_st_X509_ATTRIBUTE * x, int loc) {
  if (x == ((void *)0)) {
    (ERR_new(), ERR_set_debug("crypto/x509/x509_att.c", 62, __func__), ERR_set_error)((11), ((258 | ((1 << 18L) | (2 << 18L)))), ((void *)0));
    return ((void *)0);
  }
  if (OPENSSL_sk_num(ossl_check_const_X509_ATTRIBUTE_sk_type(x)) <= loc || loc < 0) {
    (ERR_new(), ERR_set_debug("crypto/x509/x509_att.c", 66, __func__), ERR_set_error)((11), ((262 | (2 << 18L))), ((void *)0));
    return ((void *)0);
  }
  return ((X509_ATTRIBUTE *)OPENSSL_sk_value(ossl_check_const_X509_ATTRIBUTE_sk_type(x), (loc)));
}

c_fn X509_ATTRIBUTE * X509at_delete_attr(struct stack_st_X509_ATTRIBUTE * x, int loc) {
  if (x == ((void *)0)) {
    (ERR_new(), ERR_set_debug("crypto/x509/x509_att.c", 75, __func__), ERR_set_error)((11), ((258 | ((1 << 18L) | (2 << 18L)))), ((void *)0));
    return ((void *)0);
  }
  if (OPENSSL_sk_num(ossl_check_const_X509_ATTRIBUTE_sk_type(x)) <= loc || loc < 0) {
    (ERR_new(), ERR_set_debug("crypto/x509/x509_att.c", 79, __func__), ERR_set_error)((11), ((262 | (2 << 18L))), ((void *)0));
    return ((void *)0);
  }
  return ((X509_ATTRIBUTE *)OPENSSL_sk_delete(ossl_check_X509_ATTRIBUTE_sk_type(x), (loc)));
}

c_fn struct stack_st_X509_ATTRIBUTE * ossl_x509at_add1_attr(struct stack_st_X509_ATTRIBUTE * * x, const X509_ATTRIBUTE * attr) {
  X509_ATTRIBUTE * new_attr = ((void *)0);
  struct stack_st_X509_ATTRIBUTE * sk = ((void *)0);
  if (x == ((void *)0) || attr == ((void *)0)) {
    (ERR_new(), ERR_set_debug("crypto/x509/x509_att.c", 92, __func__), ERR_set_error)((11), ((258 | ((1 << 18L) | (2 << 18L)))), ((void *)0));
    return ((void *)0);
  }
  if (*x == ((void *)0)) {
    if ((sk = ((struct stack_st_X509_ATTRIBUTE *)OPENSSL_sk_set_thunks(OPENSSL_sk_set_copy_thunks(OPENSSL_sk_set_cmp_thunks(OPENSSL_sk_new_null(), sk_X509_ATTRIBUTE_cmpfunc_thunk), sk_X509_ATTRIBUTE_copyfunc_thunk), sk_X509_ATTRIBUTE_freefunc_thunk))) == ((void *)0)) {
      (ERR_new(), ERR_set_debug("crypto/x509/x509_att.c", 98, __func__), ERR_set_error)((11), ((15 | (2 << 18L))), ((void *)0));
      goto err;
    }
  } else {
    sk = *x;
  }
  if ((new_attr = X509_ATTRIBUTE_dup(attr)) == ((void *)0))
    goto err;
  if (!OPENSSL_sk_push(ossl_check_X509_ATTRIBUTE_sk_type(sk), ossl_check_X509_ATTRIBUTE_type(new_attr))) {
    (ERR_new(), ERR_set_debug("crypto/x509/x509_att.c", 108, __func__), ERR_set_error)((11), ((15 | (2 << 18L))), ((void *)0));
    goto err;
  }
  if (*x == ((void *)0))
    *x = sk;
  return sk;
  err:
  X509_ATTRIBUTE_free(new_attr);
  if (*x == ((void *)0))
    OPENSSL_sk_free(ossl_check_X509_ATTRIBUTE_sk_type(sk));
  return ((void *)0);
}

c_fn struct stack_st_X509_ATTRIBUTE * X509at_add1_attr(struct stack_st_X509_ATTRIBUTE * * x, X509_ATTRIBUTE * attr) {
  if (x == ((void *)0) || attr == ((void *)0)) {
    (ERR_new(), ERR_set_debug("crypto/x509/x509_att.c", 125, __func__), ERR_set_error)((11), ((258 | ((1 << 18L) | (2 << 18L)))), ((void *)0));
    return ((void *)0);
  }
  if (*x != ((void *)0) && X509at_get_attr_by_OBJ(*x, attr->object, -1) != -1) {
    (ERR_new(), ERR_set_debug("crypto/x509/x509_att.c", 129, __func__), ERR_set_error)(11, 140, "name=%s", OBJ_nid2sn(OBJ_obj2nid(attr->object)));
    return ((void *)0);
  }
  return ossl_x509at_add1_attr(x, attr);
}

c_fn struct stack_st_X509_ATTRIBUTE * ossl_x509at_add1_attr_by_OBJ(struct stack_st_X509_ATTRIBUTE * * x, const ASN1_OBJECT * obj, int type, const unsigned char * bytes, int len) {
  X509_ATTRIBUTE * attr;
  struct stack_st_X509_ATTRIBUTE * ret;
  attr = X509_ATTRIBUTE_create_by_OBJ(((void *)0), obj, type, bytes, len);
  if (attr == ((void *)0))
    return 0;
  ret = ossl_x509at_add1_attr(x, attr);
  X509_ATTRIBUTE_free(attr);
  return ret;
}

c_fn struct stack_st_X509_ATTRIBUTE * X509at_add1_attr_by_OBJ(struct stack_st_X509_ATTRIBUTE * * x, const ASN1_OBJECT * obj, int type, const unsigned char * bytes, int len) {
  if (x == ((void *)0) || obj == ((void *)0)) {
    (ERR_new(), ERR_set_debug("crypto/x509/x509_att.c", 162, __func__), ERR_set_error)((11), ((258 | ((1 << 18L) | (2 << 18L)))), ((void *)0));
    return ((void *)0);
  }
  if (*x != ((void *)0) && X509at_get_attr_by_OBJ(*x, obj, -1) != -1) {
    (ERR_new(), ERR_set_debug("crypto/x509/x509_att.c", 166, __func__), ERR_set_error)(11, 140, "name=%s", OBJ_nid2sn(OBJ_obj2nid(obj)));
    return ((void *)0);
  }
  return ossl_x509at_add1_attr_by_OBJ(x, obj, type, bytes, len);
}

c_fn struct stack_st_X509_ATTRIBUTE * ossl_x509at_add1_attr_by_NID(struct stack_st_X509_ATTRIBUTE * * x, int nid, int type, const unsigned char * bytes, int len) {
  X509_ATTRIBUTE * attr;
  struct stack_st_X509_ATTRIBUTE * ret;
  attr = X509_ATTRIBUTE_create_by_NID(((void *)0), nid, type, bytes, len);
  if (attr == ((void *)0))
    return 0;
  ret = ossl_x509at_add1_attr(x, attr);
  X509_ATTRIBUTE_free(attr);
  return ret;
}

c_fn struct stack_st_X509_ATTRIBUTE * X509at_add1_attr_by_NID(struct stack_st_X509_ATTRIBUTE * * x, int nid, int type, const unsigned char * bytes, int len) {
  if (x == ((void *)0)) {
    (ERR_new(), ERR_set_debug("crypto/x509/x509_att.c", 197, __func__), ERR_set_error)((11), ((258 | ((1 << 18L) | (2 << 18L)))), ((void *)0));
    return ((void *)0);
  }
  if (*x != ((void *)0) && X509at_get_attr_by_NID(*x, nid, -1) != -1) {
    (ERR_new(), ERR_set_debug("crypto/x509/x509_att.c", 201, __func__), ERR_set_error)(11, 140, "name=%s", OBJ_nid2sn(nid));
    return ((void *)0);
  }
  return ossl_x509at_add1_attr_by_NID(x, nid, type, bytes, len);
}

c_fn struct stack_st_X509_ATTRIBUTE * ossl_x509at_add1_attr_by_txt(struct stack_st_X509_ATTRIBUTE * * x, const char * attrname, int type, const unsigned char * bytes, int len) {
  X509_ATTRIBUTE * attr;
  struct stack_st_X509_ATTRIBUTE * ret;
  attr = X509_ATTRIBUTE_create_by_txt(((void *)0), attrname, type, bytes, len);
  if (attr == ((void *)0))
    return 0;
  ret = ossl_x509at_add1_attr(x, attr);
  X509_ATTRIBUTE_free(attr);
  return ret;
}

c_fn struct stack_st_X509_ATTRIBUTE * X509at_add1_attr_by_txt(struct stack_st_X509_ATTRIBUTE * * x, const char * attrname, int type, const unsigned char * bytes, int len) {
  X509_ATTRIBUTE * attr;
  struct stack_st_X509_ATTRIBUTE * ret;
  attr = X509_ATTRIBUTE_create_by_txt(((void *)0), attrname, type, bytes, len);
  if (attr == ((void *)0))
    return 0;
  ret = X509at_add1_attr(x, attr);
  X509_ATTRIBUTE_free(attr);
  return ret;
}

c_fn const void * X509at_get0_data_by_OBJ(const struct stack_st_X509_ATTRIBUTE * x, const ASN1_OBJECT * obj, int lastpos, int type) {
  int i = X509at_get_attr_by_OBJ(x, obj, lastpos);
  const X509_ATTRIBUTE * at;
  if (i == -1)
    return ((void *)0);
  if (lastpos <= -2 && X509at_get_attr_by_OBJ(x, obj, i) != -1)
    return ((void *)0);
  at = X509at_get_attr(x, i);
  if (lastpos <= -3 && X509_ATTRIBUTE_count(at) != 1)
    return ((void *)0);
  return X509_ATTRIBUTE_get0_data(at, 0, type, ((void *)0));
}

c_fn struct stack_st_X509_ATTRIBUTE * ossl_x509at_dup(const struct stack_st_X509_ATTRIBUTE * x) {
  int i;
  int n = OPENSSL_sk_num(ossl_check_const_X509_ATTRIBUTE_sk_type(x));
  struct stack_st_X509_ATTRIBUTE * sk = ((void *)0);
  for (i = 0; i < n; ++i) {
    if (X509at_add1_attr(&sk, ((X509_ATTRIBUTE *)OPENSSL_sk_value(ossl_check_const_X509_ATTRIBUTE_sk_type(x), (i)))) == ((void *)0)) {
      OPENSSL_sk_pop_free(ossl_check_X509_ATTRIBUTE_sk_type(sk), ossl_check_X509_ATTRIBUTE_freefunc_type(X509_ATTRIBUTE_free));
      return ((void *)0);
    }
  }
  return sk;
}

c_fn X509_ATTRIBUTE * X509_ATTRIBUTE_create_by_NID(X509_ATTRIBUTE * * attr, int nid, int atrtype, const void * data, int len) {
  ASN1_OBJECT * obj = OBJ_nid2obj(nid);
  X509_ATTRIBUTE * ret;
  if (obj == ((void *)0)) {
    (ERR_new(), ERR_set_debug("crypto/x509/x509_att.c", 282, __func__), ERR_set_error)((11), (109), ((void *)0));
    return ((void *)0);
  }
  ret = X509_ATTRIBUTE_create_by_OBJ(attr, obj, atrtype, data, len);
  if (ret == ((void *)0))
    ASN1_OBJECT_free(obj);
  return ret;
}

c_fn X509_ATTRIBUTE * X509_ATTRIBUTE_create_by_OBJ(X509_ATTRIBUTE * * attr, const ASN1_OBJECT * obj, int atrtype, const void * data, int len) {
  X509_ATTRIBUTE * ret;
  if (attr == ((void *)0) || *attr == ((void *)0)) {
    if ((ret = X509_ATTRIBUTE_new()) == ((void *)0)) {
      (ERR_new(), ERR_set_debug("crypto/x509/x509_att.c", 300, __func__), ERR_set_error)((11), ((13 | (2 << 18L))), ((void *)0));
      return ((void *)0);
    }
  } else {
    ret = *attr;
  }
  if (!X509_ATTRIBUTE_set1_object(ret, obj))
    goto err;
  if (!X509_ATTRIBUTE_set1_data(ret, atrtype, data, len))
    goto err;
  if (attr != ((void *)0) && *attr == ((void *)0))
    *attr = ret;
  return ret;
  err:
  if (attr == ((void *)0) || ret != *attr)
    X509_ATTRIBUTE_free(ret);
  return ((void *)0);
}

c_fn X509_ATTRIBUTE * X509_ATTRIBUTE_create_by_txt(X509_ATTRIBUTE * * attr, const char * atrname, int type, const unsigned char * bytes, int len) {
  ASN1_OBJECT * obj = OBJ_txt2obj(atrname, 0);
  X509_ATTRIBUTE * nattr;
  if (obj == ((void *)0)) {
    (ERR_new(), ERR_set_debug("crypto/x509/x509_att.c", 330, __func__), ERR_set_error)(11, 119, "name=%s", atrname);
    return ((void *)0);
  }
  nattr = X509_ATTRIBUTE_create_by_OBJ(attr, obj, type, bytes, len);
  ASN1_OBJECT_free(obj);
  return nattr;
}

c_fn int X509_ATTRIBUTE_set1_object(X509_ATTRIBUTE * attr, const ASN1_OBJECT * obj) {
  ASN1_OBJECT * dup;
  if (attr == ((void *)0) || obj == ((void *)0)) {
    (ERR_new(), ERR_set_debug("crypto/x509/x509_att.c", 344, __func__), ERR_set_error)((11), ((258 | ((1 << 18L) | (2 << 18L)))), ((void *)0));
    return 0;
  }
  if (attr->object == obj)
    return 1;
  if ((dup = OBJ_dup(obj)) == ((void *)0))
    return 0;
  ASN1_OBJECT_free(attr->object);
  attr->object = dup;
  return 1;
}

c_fn int X509_ATTRIBUTE_set1_data(X509_ATTRIBUTE * attr, int attrtype, const void * data, int len) {
  ASN1_TYPE * ttmp = ((void *)0);
  ASN1_STRING * stmp = ((void *)0);
  int atype = 0;
  if (attr == ((void *)0)) {
    (ERR_new(), ERR_set_debug("crypto/x509/x509_att.c", 364, __func__), ERR_set_error)((11), ((258 | ((1 << 18L) | (2 << 18L)))), ((void *)0));
    return 0;
  }
  if ((attrtype & 4096) != 0) {
    stmp = ASN1_STRING_set_by_NID(((void *)0), data, len, attrtype, OBJ_obj2nid(attr->object));
    if (stmp == ((void *)0)) {
      (ERR_new(), ERR_set_debug("crypto/x509/x509_att.c", 371, __func__), ERR_set_error)((11), ((13 | (2 << 18L))), ((void *)0));
      return 0;
    }
    atype = stmp->type;
  } else
    if (len != -1) {
      if (attrtype < 0 || attrtype == 1 || attrtype == 5 || attrtype == 6) {
        (ERR_new(), ERR_set_debug("crypto/x509/x509_att.c", 378, __func__), ERR_set_error)((11), (122), ((void *)0));
        goto err;
      }
      if ((stmp = ASN1_STRING_type_new(attrtype)) == ((void *)0)) {
        (ERR_new(), ERR_set_debug("crypto/x509/x509_att.c", 382, __func__), ERR_set_error)((11), ((13 | (2 << 18L))), ((void *)0));
        goto err;
      }
      if (attrtype == 3) {
        if (data == ((void *)0) && len > 0) {
          (ERR_new(), ERR_set_debug("crypto/x509/x509_att.c", 391, __func__), ERR_set_error)((11), ((258 | ((1 << 18L) | (2 << 18L)))), ((void *)0));
          goto err;
        }
        if (!ASN1_BIT_STRING_set1(stmp, data, len, 0)) {
          (ERR_new(), ERR_set_debug("crypto/x509/x509_att.c", 395, __func__), ERR_set_error)((11), ((13 | (2 << 18L))), ((void *)0));
          goto err;
        }
      } else
        if (!ossl_asn1_string_set1_data(stmp, data, len)) {
          (ERR_new(), ERR_set_debug("crypto/x509/x509_att.c", 399, __func__), ERR_set_error)((11), ((13 | (2 << 18L))), ((void *)0));
          goto err;
        }
      atype = attrtype;
    }
  if (attrtype == 0) {
    ASN1_STRING_free(stmp);
    return 1;
  }
  if ((ttmp = ASN1_TYPE_new()) == ((void *)0)) {
    (ERR_new(), ERR_set_debug("crypto/x509/x509_att.c", 414, __func__), ERR_set_error)((11), ((13 | (2 << 18L))), ((void *)0));
    goto err;
  }
  if (len == -1 && (attrtype & 4096) == 0) {
    if (!ASN1_TYPE_set1(ttmp, attrtype, data)) {
      (ERR_new(), ERR_set_debug("crypto/x509/x509_att.c", 419, __func__), ERR_set_error)((11), ((13 | (2 << 18L))), ((void *)0));
      goto err;
    }
  } else {
    ASN1_TYPE_set(ttmp, atype, stmp);
    stmp = ((void *)0);
  }
  if (!OPENSSL_sk_push(ossl_check_ASN1_TYPE_sk_type(attr->set), ossl_check_ASN1_TYPE_type(ttmp))) {
    (ERR_new(), ERR_set_debug("crypto/x509/x509_att.c", 427, __func__), ERR_set_error)((11), ((15 | (2 << 18L))), ((void *)0));
    goto err;
  }
  return 1;
  err:
  ASN1_TYPE_free(ttmp);
  ASN1_STRING_free(stmp);
  return 0;
}

c_fn int X509_ATTRIBUTE_count(const X509_ATTRIBUTE * attr) {
  if (attr == ((void *)0))
    return 0;
  return OPENSSL_sk_num(ossl_check_const_ASN1_TYPE_sk_type(attr->set));
}

c_fn const ASN1_OBJECT * X509_ATTRIBUTE_get0_object(const X509_ATTRIBUTE * attr) {
  if (attr == ((void *)0)) {
    (ERR_new(), ERR_set_debug("crypto/x509/x509_att.c", 447, __func__), ERR_set_error)((11), ((258 | ((1 << 18L) | (2 << 18L)))), ((void *)0));
    return ((void *)0);
  }
  return attr->object;
}

c_fn const void * X509_ATTRIBUTE_get0_data(const X509_ATTRIBUTE * attr, int idx, int atrtype, void * data) {
  const ASN1_TYPE * ttmp = X509_ATTRIBUTE_get0_type(attr, idx);
  if (ttmp == ((void *)0))
    return ((void *)0);
  if (atrtype == 1 || atrtype == 5 || atrtype != ASN1_TYPE_get(ttmp)) {
    (ERR_new(), ERR_set_debug("crypto/x509/x509_att.c", 463, __func__), ERR_set_error)((11), (122), ((void *)0));
    return ((void *)0);
  }
  return ttmp->value.ptr;
}

c_fn const ASN1_TYPE * X509_ATTRIBUTE_get0_type(const X509_ATTRIBUTE * attr, int idx) {
  if (attr == ((void *)0)) {
    (ERR_new(), ERR_set_debug("crypto/x509/x509_att.c", 472, __func__), ERR_set_error)((11), ((258 | ((1 << 18L) | (2 << 18L)))), ((void *)0));
    return ((void *)0);
  }
  return ((ASN1_TYPE *)OPENSSL_sk_value(ossl_check_const_ASN1_TYPE_sk_type(attr->set), (idx)));
}

c_tu_end sourceTU

end OpenSSL.CryptoX509.X509Att
