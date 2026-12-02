import C99.DSL

set_option maxRecDepth 2000000
set_option maxHeartbeats 0

namespace OpenSSL.CryptoProperty.PropertyParse

open C99

c_tu_begin sourceTU "crypto/property/property_parse.c"


c_typedef unsigned long size_t;

c_pp "extern void * memcpy(void *restrict, const void *restrict, size_t) __attribute__((nothrow, nonnull(1, 2)));"
c_proto extern void * memcpy(void * __dest, const void * __src, size_t __n);

c_pp "extern void * memset(void *, int, size_t) __attribute__((nothrow, nonnull(1)));"
c_proto extern void * memset(void * __s, int __c, size_t __n);

c_pp "extern int memcmp(const void *, const void *, size_t) __attribute__((nothrow, pure, nonnull(1, 2)));"
c_proto extern int memcmp(const void * __s1, const void * __s2, size_t __n);

c_pp "extern unsigned long strlen(const char *) __attribute__((nothrow, pure, nonnull(1)));"
c_proto extern unsigned long strlen(const char * __s);

c_typedef long __int64_t;

c_pp "extern int snprintf(char *restrict, size_t, const char *restrict, ...) __attribute__((nothrow));"
c_proto extern int snprintf(char * __s, size_t __maxlen, const char * __format, ...);

c_typedef __int64_t int64_t;

c_fwd struct stack_st;

c_typedef struct stack_st OPENSSL_STACK;

c_typedef int (*OPENSSL_sk_compfunc)(const void *, const void *);

c_typedef void (*OPENSSL_sk_freefunc)(void *);

c_typedef void (*OPENSSL_sk_freefunc_thunk)(OPENSSL_sk_freefunc, void *);

c_typedef void * (*OPENSSL_sk_copyfunc)(const void *);

c_typedef void * (*OPENSSL_sk_copyfunc_thunk)(OPENSSL_sk_copyfunc, const void *);

c_proto int OPENSSL_sk_num(const OPENSSL_STACK * arg0);

c_proto void * OPENSSL_sk_value(const OPENSSL_STACK * arg0, int arg1);

c_proto void * OPENSSL_sk_set(OPENSSL_STACK * st, int i, const void * data);

c_proto OPENSSL_STACK * OPENSSL_sk_new(OPENSSL_sk_compfunc cmp);

c_proto OPENSSL_STACK * OPENSSL_sk_new_null(void);

c_proto OPENSSL_STACK * OPENSSL_sk_new_reserve(OPENSSL_sk_compfunc c, int n);

c_proto OPENSSL_STACK * OPENSSL_sk_set_thunks(OPENSSL_STACK * st, OPENSSL_sk_freefunc_thunk f_thunk);

c_typedef int (*c2lean_fp_1)(const void *, const void *);

c_proto OPENSSL_STACK * OPENSSL_sk_set_cmp_thunks(OPENSSL_STACK * st, int (*c_thunk)(c2lean_fp_1, const void *, const void *));

c_proto OPENSSL_STACK * OPENSSL_sk_set_copy_thunks(OPENSSL_STACK * st, OPENSSL_sk_copyfunc_thunk cp_thunk);

c_proto int OPENSSL_sk_reserve(OPENSSL_STACK * st, int n);

c_proto void OPENSSL_sk_free(OPENSSL_STACK * arg0);

c_proto void OPENSSL_sk_pop_free(OPENSSL_STACK * st, OPENSSL_sk_freefunc func);

c_proto OPENSSL_STACK * OPENSSL_sk_deep_copy(const OPENSSL_STACK * arg0, OPENSSL_sk_copyfunc c, OPENSSL_sk_freefunc f);

c_proto int OPENSSL_sk_insert(OPENSSL_STACK * sk, const void * data, int where);

c_proto void * OPENSSL_sk_delete(OPENSSL_STACK * st, int loc);

c_proto void * OPENSSL_sk_delete_ptr(OPENSSL_STACK * st, const void * p);

c_proto int OPENSSL_sk_find(const OPENSSL_STACK * st, const void * data);

c_proto int OPENSSL_sk_find_ex(const OPENSSL_STACK * st, const void * data);

c_proto int OPENSSL_sk_find_all(const OPENSSL_STACK * st, const void * data, int * pnum);

c_proto int OPENSSL_sk_push(OPENSSL_STACK * st, const void * data);

c_proto int OPENSSL_sk_unshift(OPENSSL_STACK * st, const void * data);

c_proto void * OPENSSL_sk_shift(OPENSSL_STACK * st);

c_proto void * OPENSSL_sk_pop(OPENSSL_STACK * st);

c_proto void OPENSSL_sk_zero(OPENSSL_STACK * st);

c_proto OPENSSL_sk_compfunc OPENSSL_sk_set_cmp_func(OPENSSL_STACK * sk, OPENSSL_sk_compfunc cmp);

c_proto OPENSSL_STACK * OPENSSL_sk_dup(const OPENSSL_STACK * st);

c_proto void OPENSSL_sk_sort(OPENSSL_STACK * st);

c_proto int OPENSSL_sk_is_sorted(const OPENSSL_STACK * st);

c_fwd struct ossl_lib_ctx_st;

c_typedef struct ossl_lib_ctx_st OSSL_LIB_CTX;

c_proto int OPENSSL_strncasecmp(const char * s1, const char * s2, size_t n);

c_pp "void * CRYPTO_malloc(size_t, const char *, int) __attribute__((malloc));"
c_proto void * CRYPTO_malloc(size_t num, const char * file, int line);

c_proto void CRYPTO_free(void * ptr, const char * file, int line);

c_proto void ERR_new(void);

c_proto void ERR_set_debug(const char * file, int line, const char * func);

c_proto void ERR_set_error(int lib, int reason, const char * fmt, ...);

c_proto int ossl_ctype_check(int c, unsigned int mask);

c_proto int ossl_tolower(int c);

c_proto int ossl_isdigit(int c);

c_fwd struct ossl_property_list_st;

c_typedef struct ossl_property_list_st OSSL_PROPERTY_LIST;

c_typedef enum { OSSL_PROPERTY_TYPE_STRING, OSSL_PROPERTY_TYPE_NUMBER, OSSL_PROPERTY_TYPE_VALUE_UNDEFINED } OSSL_PROPERTY_TYPE;

c_fwd struct ossl_property_definition_st;

c_typedef struct ossl_property_definition_st OSSL_PROPERTY_DEFINITION;

c_typedef int OSSL_PROPERTY_IDX;

c_typedef enum { OSSL_PROPERTY_OPER_EQ, OSSL_PROPERTY_OPER_NE, OSSL_PROPERTY_OVERRIDE } OSSL_PROPERTY_OPER;

c_struct ossl_property_definition_st {
  OSSL_PROPERTY_IDX name_idx;
  OSSL_PROPERTY_TYPE type;
  OSSL_PROPERTY_OPER oper;
  unsigned int optional : 1;
  union {
    int64_t int_val;
    OSSL_PROPERTY_IDX str_val;
  } v;
};

c_struct ossl_property_list_st {
  int num_properties;
  unsigned int has_optional : 1;
  OSSL_PROPERTY_DEFINITION properties[1];
};

c_proto OSSL_PROPERTY_IDX ossl_property_name(OSSL_LIB_CTX * ctx, const char * s, int create);

c_proto const char * ossl_property_name_str(OSSL_LIB_CTX * ctx, OSSL_PROPERTY_IDX idx);

c_proto OSSL_PROPERTY_IDX ossl_property_value(OSSL_LIB_CTX * ctx, const char * s, int create);

c_proto const char * ossl_property_value_str(OSSL_LIB_CTX * ctx, OSSL_PROPERTY_IDX idx);

c_fwd struct stack_st_OSSL_PROPERTY_DEFINITION;

c_typedef int (*sk_OSSL_PROPERTY_DEFINITION_compfunc)(const OSSL_PROPERTY_DEFINITION *const *, const OSSL_PROPERTY_DEFINITION *const *);

c_typedef void (*sk_OSSL_PROPERTY_DEFINITION_freefunc)(OSSL_PROPERTY_DEFINITION *);

c_typedef OSSL_PROPERTY_DEFINITION * (*sk_OSSL_PROPERTY_DEFINITION_copyfunc)(const OSSL_PROPERTY_DEFINITION *);

c_fn static inline void sk_OSSL_PROPERTY_DEFINITION_freefunc_thunk(OPENSSL_sk_freefunc freefunc_arg, void * ptr) {
  sk_OSSL_PROPERTY_DEFINITION_freefunc freefunc = (sk_OSSL_PROPERTY_DEFINITION_freefunc)freefunc_arg;
  freefunc((OSSL_PROPERTY_DEFINITION *)ptr);
}

c_fn static inline void * sk_OSSL_PROPERTY_DEFINITION_copyfunc_thunk(OPENSSL_sk_copyfunc copyfunc_arg, const void * ptr) {
  sk_OSSL_PROPERTY_DEFINITION_copyfunc copyfunc = (sk_OSSL_PROPERTY_DEFINITION_copyfunc)copyfunc_arg;
  return (void *)copyfunc((const OSSL_PROPERTY_DEFINITION *)ptr);
}

c_fn static inline int sk_OSSL_PROPERTY_DEFINITION_cmpfunc_thunk(int (*cmp)(const void *, const void *), const void * a, const void * b) {
  int (*realcmp)(const OSSL_PROPERTY_DEFINITION *const *, const OSSL_PROPERTY_DEFINITION *const *) = (int (*)(const OSSL_PROPERTY_DEFINITION *const *, const OSSL_PROPERTY_DEFINITION *const *))(cmp);
  const OSSL_PROPERTY_DEFINITION *const * at = (const OSSL_PROPERTY_DEFINITION *const *)a;
  const OSSL_PROPERTY_DEFINITION *const * bt = (const OSSL_PROPERTY_DEFINITION *const *)b;
  return realcmp(at, bt);
}

c_pp "__attribute__((unused))"
c_fn static inline int sk_OSSL_PROPERTY_DEFINITION_num(const struct stack_st_OSSL_PROPERTY_DEFINITION * sk) {
  return OPENSSL_sk_num((const OPENSSL_STACK *)sk);
}

c_pp "__attribute__((unused))"
c_fn static inline OSSL_PROPERTY_DEFINITION * sk_OSSL_PROPERTY_DEFINITION_value(const struct stack_st_OSSL_PROPERTY_DEFINITION * sk, int idx) {
  return (OSSL_PROPERTY_DEFINITION *)OPENSSL_sk_value((const OPENSSL_STACK *)sk, idx);
}

c_pp "__attribute__((unused))"
c_fn static inline struct stack_st_OSSL_PROPERTY_DEFINITION * sk_OSSL_PROPERTY_DEFINITION_new(sk_OSSL_PROPERTY_DEFINITION_compfunc compare) {
  OPENSSL_STACK * ret = OPENSSL_sk_new((OPENSSL_sk_compfunc)compare);
  OPENSSL_sk_freefunc_thunk f_thunk;
  f_thunk = (OPENSSL_sk_freefunc_thunk)sk_OSSL_PROPERTY_DEFINITION_freefunc_thunk;
  OPENSSL_sk_set_cmp_thunks(ret, sk_OSSL_PROPERTY_DEFINITION_cmpfunc_thunk);
  OPENSSL_sk_set_copy_thunks(ret, sk_OSSL_PROPERTY_DEFINITION_copyfunc_thunk);
  return (struct stack_st_OSSL_PROPERTY_DEFINITION *)OPENSSL_sk_set_thunks(ret, f_thunk);
}

c_pp "__attribute__((unused))"
c_fn static inline struct stack_st_OSSL_PROPERTY_DEFINITION * sk_OSSL_PROPERTY_DEFINITION_new_null(void) {
  OPENSSL_STACK * ret = OPENSSL_sk_new_null();
  OPENSSL_sk_freefunc_thunk f_thunk;
  f_thunk = (OPENSSL_sk_freefunc_thunk)sk_OSSL_PROPERTY_DEFINITION_freefunc_thunk;
  OPENSSL_sk_set_cmp_thunks(ret, sk_OSSL_PROPERTY_DEFINITION_cmpfunc_thunk);
  OPENSSL_sk_set_copy_thunks(ret, sk_OSSL_PROPERTY_DEFINITION_copyfunc_thunk);
  return (struct stack_st_OSSL_PROPERTY_DEFINITION *)OPENSSL_sk_set_thunks(ret, f_thunk);
}

c_pp "__attribute__((unused))"
c_fn static inline struct stack_st_OSSL_PROPERTY_DEFINITION * sk_OSSL_PROPERTY_DEFINITION_new_reserve(sk_OSSL_PROPERTY_DEFINITION_compfunc compare, int n) {
  OPENSSL_STACK * ret = OPENSSL_sk_new_reserve((OPENSSL_sk_compfunc)compare, n);
  OPENSSL_sk_freefunc_thunk f_thunk;
  f_thunk = (OPENSSL_sk_freefunc_thunk)sk_OSSL_PROPERTY_DEFINITION_freefunc_thunk;
  OPENSSL_sk_set_cmp_thunks(ret, sk_OSSL_PROPERTY_DEFINITION_cmpfunc_thunk);
  OPENSSL_sk_set_copy_thunks(ret, sk_OSSL_PROPERTY_DEFINITION_copyfunc_thunk);
  return (struct stack_st_OSSL_PROPERTY_DEFINITION *)OPENSSL_sk_set_thunks(ret, f_thunk);
}

c_pp "__attribute__((unused))"
c_fn static inline int sk_OSSL_PROPERTY_DEFINITION_reserve(struct stack_st_OSSL_PROPERTY_DEFINITION * sk, int n) {
  return OPENSSL_sk_reserve((OPENSSL_STACK *)sk, n);
}

c_pp "__attribute__((unused))"
c_fn static inline void sk_OSSL_PROPERTY_DEFINITION_free(struct stack_st_OSSL_PROPERTY_DEFINITION * sk) {
  OPENSSL_sk_free((OPENSSL_STACK *)sk);
}

c_pp "__attribute__((unused))"
c_fn static inline void sk_OSSL_PROPERTY_DEFINITION_zero(struct stack_st_OSSL_PROPERTY_DEFINITION * sk) {
  OPENSSL_sk_zero((OPENSSL_STACK *)sk);
}

c_pp "__attribute__((unused))"
c_fn static inline OSSL_PROPERTY_DEFINITION * sk_OSSL_PROPERTY_DEFINITION_delete(struct stack_st_OSSL_PROPERTY_DEFINITION * sk, int i) {
  return (OSSL_PROPERTY_DEFINITION *)OPENSSL_sk_delete((OPENSSL_STACK *)sk, i);
}

c_pp "__attribute__((unused))"
c_fn static inline OSSL_PROPERTY_DEFINITION * sk_OSSL_PROPERTY_DEFINITION_delete_ptr(struct stack_st_OSSL_PROPERTY_DEFINITION * sk, OSSL_PROPERTY_DEFINITION * ptr) {
  return (OSSL_PROPERTY_DEFINITION *)OPENSSL_sk_delete_ptr((OPENSSL_STACK *)sk, (const void *)ptr);
}

c_pp "__attribute__((unused))"
c_fn static inline int sk_OSSL_PROPERTY_DEFINITION_push(struct stack_st_OSSL_PROPERTY_DEFINITION * sk, OSSL_PROPERTY_DEFINITION * ptr) {
  return OPENSSL_sk_push((OPENSSL_STACK *)sk, (const void *)ptr);
}

c_pp "__attribute__((unused))"
c_fn static inline int sk_OSSL_PROPERTY_DEFINITION_unshift(struct stack_st_OSSL_PROPERTY_DEFINITION * sk, OSSL_PROPERTY_DEFINITION * ptr) {
  return OPENSSL_sk_unshift((OPENSSL_STACK *)sk, (const void *)ptr);
}

c_pp "__attribute__((unused))"
c_fn static inline OSSL_PROPERTY_DEFINITION * sk_OSSL_PROPERTY_DEFINITION_pop(struct stack_st_OSSL_PROPERTY_DEFINITION * sk) {
  return (OSSL_PROPERTY_DEFINITION *)OPENSSL_sk_pop((OPENSSL_STACK *)sk);
}

c_pp "__attribute__((unused))"
c_fn static inline OSSL_PROPERTY_DEFINITION * sk_OSSL_PROPERTY_DEFINITION_shift(struct stack_st_OSSL_PROPERTY_DEFINITION * sk) {
  return (OSSL_PROPERTY_DEFINITION *)OPENSSL_sk_shift((OPENSSL_STACK *)sk);
}

c_pp "__attribute__((unused))"
c_fn static inline void sk_OSSL_PROPERTY_DEFINITION_pop_free(struct stack_st_OSSL_PROPERTY_DEFINITION * sk, sk_OSSL_PROPERTY_DEFINITION_freefunc freefunc) {
  OPENSSL_sk_freefunc_thunk f_thunk;
  f_thunk = (OPENSSL_sk_freefunc_thunk)sk_OSSL_PROPERTY_DEFINITION_freefunc_thunk;
  sk = (struct stack_st_OSSL_PROPERTY_DEFINITION *)OPENSSL_sk_set_thunks((OPENSSL_STACK *)sk, f_thunk);
  OPENSSL_sk_pop_free((OPENSSL_STACK *)sk, (OPENSSL_sk_freefunc)freefunc);
}

c_pp "__attribute__((unused))"
c_fn static inline int sk_OSSL_PROPERTY_DEFINITION_insert(struct stack_st_OSSL_PROPERTY_DEFINITION * sk, OSSL_PROPERTY_DEFINITION * ptr, int idx) {
  return OPENSSL_sk_insert((OPENSSL_STACK *)sk, (const void *)ptr, idx);
}

c_pp "__attribute__((unused))"
c_fn static inline OSSL_PROPERTY_DEFINITION * sk_OSSL_PROPERTY_DEFINITION_set(struct stack_st_OSSL_PROPERTY_DEFINITION * sk, int idx, OSSL_PROPERTY_DEFINITION * ptr) {
  return (OSSL_PROPERTY_DEFINITION *)OPENSSL_sk_set((OPENSSL_STACK *)sk, idx, (const void *)ptr);
}

c_pp "__attribute__((unused))"
c_fn static inline int sk_OSSL_PROPERTY_DEFINITION_find(const struct stack_st_OSSL_PROPERTY_DEFINITION * sk, OSSL_PROPERTY_DEFINITION * ptr) {
  return OPENSSL_sk_find((const OPENSSL_STACK *)sk, (const void *)ptr);
}

c_pp "__attribute__((unused))"
c_fn static inline int sk_OSSL_PROPERTY_DEFINITION_find_ex(const struct stack_st_OSSL_PROPERTY_DEFINITION * sk, OSSL_PROPERTY_DEFINITION * ptr) {
  return OPENSSL_sk_find_ex((const OPENSSL_STACK *)sk, (const void *)ptr);
}

c_pp "__attribute__((unused))"
c_fn static inline int sk_OSSL_PROPERTY_DEFINITION_find_all(const struct stack_st_OSSL_PROPERTY_DEFINITION * sk, OSSL_PROPERTY_DEFINITION * ptr, int * pnum) {
  return OPENSSL_sk_find_all((const OPENSSL_STACK *)sk, (const void *)ptr, pnum);
}

c_pp "__attribute__((unused))"
c_fn static inline void sk_OSSL_PROPERTY_DEFINITION_sort(struct stack_st_OSSL_PROPERTY_DEFINITION * sk) {
  OPENSSL_sk_sort((OPENSSL_STACK *)sk);
}

c_pp "__attribute__((unused))"
c_fn static inline int sk_OSSL_PROPERTY_DEFINITION_is_sorted(const struct stack_st_OSSL_PROPERTY_DEFINITION * sk) {
  return OPENSSL_sk_is_sorted((const OPENSSL_STACK *)sk);
}

c_pp "__attribute__((unused))"
c_fn static inline struct stack_st_OSSL_PROPERTY_DEFINITION * sk_OSSL_PROPERTY_DEFINITION_dup(const struct stack_st_OSSL_PROPERTY_DEFINITION * sk) {
  OPENSSL_STACK * ret = OPENSSL_sk_dup((const OPENSSL_STACK *)sk);
  OPENSSL_sk_freefunc_thunk f_thunk;
  f_thunk = (OPENSSL_sk_freefunc_thunk)sk_OSSL_PROPERTY_DEFINITION_freefunc_thunk;
  OPENSSL_sk_set_cmp_thunks(ret, sk_OSSL_PROPERTY_DEFINITION_cmpfunc_thunk);
  OPENSSL_sk_set_copy_thunks(ret, sk_OSSL_PROPERTY_DEFINITION_copyfunc_thunk);
  return (struct stack_st_OSSL_PROPERTY_DEFINITION *)OPENSSL_sk_set_thunks(ret, f_thunk);
}

c_pp "__attribute__((unused))"
c_fn static inline struct stack_st_OSSL_PROPERTY_DEFINITION * sk_OSSL_PROPERTY_DEFINITION_deep_copy(const struct stack_st_OSSL_PROPERTY_DEFINITION * sk, sk_OSSL_PROPERTY_DEFINITION_copyfunc copyfunc, sk_OSSL_PROPERTY_DEFINITION_freefunc freefunc) {
  OPENSSL_STACK * ret = OPENSSL_sk_deep_copy((const OPENSSL_STACK *)sk, (OPENSSL_sk_copyfunc)copyfunc, (OPENSSL_sk_freefunc)freefunc);
  OPENSSL_sk_freefunc_thunk f_thunk;
  f_thunk = (OPENSSL_sk_freefunc_thunk)sk_OSSL_PROPERTY_DEFINITION_freefunc_thunk;
  OPENSSL_sk_set_cmp_thunks(ret, sk_OSSL_PROPERTY_DEFINITION_cmpfunc_thunk);
  OPENSSL_sk_set_copy_thunks(ret, sk_OSSL_PROPERTY_DEFINITION_copyfunc_thunk);
  return (struct stack_st_OSSL_PROPERTY_DEFINITION *)OPENSSL_sk_set_thunks(ret, f_thunk);
}

c_pp "__attribute__((unused))"
c_fn static inline sk_OSSL_PROPERTY_DEFINITION_compfunc sk_OSSL_PROPERTY_DEFINITION_set_cmp_func(struct stack_st_OSSL_PROPERTY_DEFINITION * sk, sk_OSSL_PROPERTY_DEFINITION_compfunc compare) {
  return (sk_OSSL_PROPERTY_DEFINITION_compfunc)OPENSSL_sk_set_cmp_func((OPENSSL_STACK *)sk, (OPENSSL_sk_compfunc)compare);
}

c_fn static const char * skip_space(const char * s) {
  while ((ossl_ctype_check((*s), 8)))
    s++;
  return s;
}

c_fn static int match_ch(const char * * t, char m) {
  const char * s = *t;
  if (*s == m) {
    *t = skip_space(s + 1);
    return 1;
  }
  return 0;
}

c_fn static int match(const char * * t, const char * m, size_t m_len) {
  const char * s = *t;
  if (OPENSSL_strncasecmp(s, m, m_len) == 0) {
    *t = skip_space(s + m_len);
    return 1;
  }
  return 0;
}

c_fn static int parse_name(OSSL_LIB_CTX * ctx, const char * * t, int create, OSSL_PROPERTY_IDX * idx) {
  char name[100];
  int err = 0;
  size_t i = 0;
  const char * s = *t;
  int user_name = 0;
  for (; ; ) {
    if (!(ossl_ctype_check((*s), (1 | 2)))) {
      (ERR_new(), ERR_set_debug("crypto/property/property_parse.c", 67, __func__), ERR_set_error)(55, 103, "HERE-->%s", *t);
      return 0;
    }
    do {
      if (i < (sizeof((name))) - 1)
        name[i++] = ossl_tolower(*s);
      else
        err = 1;
    } while (*++s == '_' || (ossl_ctype_check((*s), ((1 | 2) | 4))));
    if (*s != '.')
      break;
    user_name = 1;
    if (i < (sizeof((name))) - 1)
      name[i++] = *s;
    else
      err = 1;
    s++;
  }
  name[i] = '\x00';
  if (err) {
    (ERR_new(), ERR_set_debug("crypto/property/property_parse.c", 88, __func__), ERR_set_error)(55, 100, "HERE-->%s", *t);
    return 0;
  }
  *t = skip_space(s);
  *idx = ossl_property_name(ctx, name, user_name && create);
  return 1;
}

c_fn static int parse_number(const char * * t, OSSL_PROPERTY_DEFINITION * res) {
  const char * s = *t;
  int64_t v = 0;
  do {
    if (!ossl_isdigit(*s)) {
      (ERR_new(), ERR_set_debug("crypto/property/property_parse.c", 103, __func__), ERR_set_error)(55, 105, "HERE-->%s", *t);
      return 0;
    }
    if (v > (((9223372036854775807L) - (*s - '0')) / 10)) {
      (ERR_new(), ERR_set_debug("crypto/property/property_parse.c", 109, __func__), ERR_set_error)(55, 108, "Property %s overflows", *t);
      return 0;
    }
    v = v * 10 + (*s++ - '0');
  } while (ossl_isdigit(*s));
  if (!(ossl_ctype_check((*s), 8)) && *s != '\x00' && *s != ',') {
    (ERR_new(), ERR_set_debug("crypto/property/property_parse.c", 116, __func__), ERR_set_error)(55, 105, "HERE-->%s", *t);
    return 0;
  }
  *t = skip_space(s);
  res->type = OSSL_PROPERTY_TYPE_NUMBER;
  res->v.int_val = v;
  return 1;
}

c_fn static int parse_hex(const char * * t, OSSL_PROPERTY_DEFINITION * res) {
  const char * s = *t;
  int64_t v = 0;
  int sval;
  do {
    if (ossl_isdigit(*s)) {
      sval = *s - '0';
    } else
      if ((ossl_ctype_check((*s), 16))) {
        sval = ossl_tolower(*s) - 'a' + 10;
      } else {
        (ERR_new(), ERR_set_debug("crypto/property/property_parse.c", 138, __func__), ERR_set_error)(55, 102, "%s", *t);
        return 0;
      }
    if (v > (((9223372036854775807L) - sval) / 16)) {
      (ERR_new(), ERR_set_debug("crypto/property/property_parse.c", 144, __func__), ERR_set_error)(55, 108, "Property %s overflows", *t);
      return 0;
    }
    v <<= 4;
    v += sval;
  } while ((ossl_ctype_check((*++s), 16)));
  if (!(ossl_ctype_check((*s), 8)) && *s != '\x00' && *s != ',') {
    (ERR_new(), ERR_set_debug("crypto/property/property_parse.c", 153, __func__), ERR_set_error)(55, 102, "HERE-->%s", *t);
    return 0;
  }
  *t = skip_space(s);
  res->type = OSSL_PROPERTY_TYPE_NUMBER;
  res->v.int_val = v;
  return 1;
}

c_fn static int parse_oct(const char * * t, OSSL_PROPERTY_DEFINITION * res) {
  const char * s = *t;
  int64_t v = 0;
  do {
    if (*s == '9' || *s == '8' || !ossl_isdigit(*s)) {
      (ERR_new(), ERR_set_debug("crypto/property/property_parse.c", 170, __func__), ERR_set_error)(55, 104, "HERE-->%s", *t);
      return 0;
    }
    if (v > (((9223372036854775807L) - (*s - '0')) / 8)) {
      (ERR_new(), ERR_set_debug("crypto/property/property_parse.c", 175, __func__), ERR_set_error)(55, 108, "Property %s overflows", *t);
      return 0;
    }
    v = (v << 3) + (*s - '0');
  } while (ossl_isdigit(*++s) && *s != '9' && *s != '8');
  if (!(ossl_ctype_check((*s), 8)) && *s != '\x00' && *s != ',') {
    (ERR_new(), ERR_set_debug("crypto/property/property_parse.c", 183, __func__), ERR_set_error)(55, 104, "HERE-->%s", *t);
    return 0;
  }
  *t = skip_space(s);
  res->type = OSSL_PROPERTY_TYPE_NUMBER;
  res->v.int_val = v;
  return 1;
}

c_fn static int parse_string(OSSL_LIB_CTX * ctx, const char * * t, char delim, OSSL_PROPERTY_DEFINITION * res, const int create) {
  char v[1000];
  const char * s = *t;
  size_t i = 0;
  int err = 0;
  while (*s != '\x00' && *s != delim) {
    if (i < (sizeof((v))) - 1)
      v[i++] = *s;
    else
      err = 1;
    s++;
  }
  if (*s == '\x00') {
    (ERR_new(), ERR_set_debug("crypto/property/property_parse.c", 209, __func__), ERR_set_error)(55, 106, "HERE-->%c%s", delim, *t);
    return 0;
  }
  v[i] = '\x00';
  if (err) {
    (ERR_new(), ERR_set_debug("crypto/property/property_parse.c", 215, __func__), ERR_set_error)(55, 109, "HERE-->%s", *t);
  } else {
    res->v.str_val = ossl_property_value(ctx, v, create);
  }
  *t = skip_space(s + 1);
  res->type = OSSL_PROPERTY_TYPE_STRING;
  return !err;
}

c_fn static int parse_unquoted(OSSL_LIB_CTX * ctx, const char * * t, OSSL_PROPERTY_DEFINITION * res, const int create) {
  char v[1000];
  const char * s = *t;
  size_t i = 0;
  int err = 0;
  if (*s == '\x00' || *s == ',')
    return 0;
  while ((ossl_ctype_check((*s), 256)) && !(ossl_ctype_check((*s), 8)) && *s != ',') {
    if (i < (sizeof((v))) - 1)
      v[i++] = ossl_tolower(*s);
    else
      err = 1;
    s++;
  }
  if (!(ossl_ctype_check((*s), 8)) && *s != '\x00' && *s != ',') {
    (ERR_new(), ERR_set_debug("crypto/property/property_parse.c", 242, __func__), ERR_set_error)(55, 101, "HERE-->%s", s);
    return 0;
  }
  v[i] = 0;
  if (err)
    (ERR_new(), ERR_set_debug("crypto/property/property_parse.c", 248, __func__), ERR_set_error)(55, 109, "HERE-->%s", *t);
  else
    if ((res->v.str_val = ossl_property_value(ctx, v, create)) == 0)
      err = 1;
  *t = skip_space(s);
  res->type = OSSL_PROPERTY_TYPE_STRING;
  return !err;
}

c_fn static int parse_value(OSSL_LIB_CTX * ctx, const char * * t, OSSL_PROPERTY_DEFINITION * res, int create) {
  const char * s = *t;
  int r = 0;
  if (*s == '"' || *s == '\x27') {
    s++;
    r = parse_string(ctx, &s, s[-1], res, create);
  } else
    if (*s == '+') {
      s++;
      r = parse_number(&s, res);
    } else
      if (*s == '-') {
        s++;
        r = parse_number(&s, res);
        res->v.int_val = -res->v.int_val;
      } else
        if (*s == '0' && s[1] == 'x') {
          s += 2;
          r = parse_hex(&s, res);
        } else
          if (*s == '0' && ossl_isdigit(s[1])) {
            s++;
            r = parse_oct(&s, res);
          } else
            if (ossl_isdigit(*s)) {
              return parse_number(t, res);
            } else
              if ((ossl_ctype_check((*s), (1 | 2))))
                return parse_unquoted(ctx, t, res, create);
  if (r)
    *t = s;
  return r;
}

c_fn static int pd_compare(const OSSL_PROPERTY_DEFINITION *const * p1, const OSSL_PROPERTY_DEFINITION *const * p2) {
  const OSSL_PROPERTY_DEFINITION * pd1 = *p1;
  const OSSL_PROPERTY_DEFINITION * pd2 = *p2;
  if (pd1->name_idx < pd2->name_idx)
    return -1;
  if (pd1->name_idx > pd2->name_idx)
    return 1;
  return 0;
}

c_fn static void pd_free(OSSL_PROPERTY_DEFINITION * pd) {
  CRYPTO_free(pd, "crypto/property/property_parse.c", 302);
}

c_fn static OSSL_PROPERTY_LIST * stack_to_property_list(OSSL_LIB_CTX * ctx, struct stack_st_OSSL_PROPERTY_DEFINITION * sk) {
  const int n = sk_OSSL_PROPERTY_DEFINITION_num(sk);
  OSSL_PROPERTY_LIST * r;
  OSSL_PROPERTY_IDX prev_name_idx = 0;
  int i;
  r = CRYPTO_malloc((sizeof((*r))) + (n <= 0 ? 0 : n - 1) * (sizeof((r->properties[0]))), "crypto/property/property_parse.c", 321);
  if (r != ((void *)0)) {
    sk_OSSL_PROPERTY_DEFINITION_sort(sk);
    r->has_optional = 0;
    for (i = 0; i < n; i++) {
      r->properties[i] = *sk_OSSL_PROPERTY_DEFINITION_value(sk, i);
      r->has_optional |= r->properties[i].optional;
      if (i > 0 && r->properties[i].name_idx == prev_name_idx) {
        CRYPTO_free(r, "crypto/property/property_parse.c", 332);
        (ERR_new(), ERR_set_debug("crypto/property/property_parse.c", 333, __func__), ERR_set_error)(55, 108, "Duplicated name `%s'", ossl_property_name_str(ctx, prev_name_idx));
        return ((void *)0);
      }
      prev_name_idx = r->properties[i].name_idx;
    }
    r->num_properties = n;
  }
  return r;
}

c_fn OSSL_PROPERTY_LIST * ossl_parse_property(OSSL_LIB_CTX * ctx, const char * defn) {
  OSSL_PROPERTY_DEFINITION * prop = ((void *)0);
  OSSL_PROPERTY_LIST * res = ((void *)0);
  struct stack_st_OSSL_PROPERTY_DEFINITION * sk;
  const char * s = defn;
  int done;
  if (s == ((void *)0) || (sk = sk_OSSL_PROPERTY_DEFINITION_new(&pd_compare)) == ((void *)0))
    return ((void *)0);
  s = skip_space(s);
  done = *s == '\x00';
  while (!done) {
    const char * start = s;
    prop = CRYPTO_malloc((sizeof((*prop))), "crypto/property/property_parse.c", 361);
    if (prop == ((void *)0))
      goto err;
    memset(&prop->v, 0, (sizeof((prop->v))));
    prop->optional = 0;
    if (!parse_name(ctx, &s, 1, &prop->name_idx))
      goto err;
    prop->oper = OSSL_PROPERTY_OPER_EQ;
    if (prop->name_idx == 0) {
      (ERR_new(), ERR_set_debug("crypto/property/property_parse.c", 370, __func__), ERR_set_error)(55, 108, "Unknown name HERE-->%s", start);
      goto err;
    }
    if (match_ch(&s, '=')) {
      if (!parse_value(ctx, &s, prop, 1)) {
        (ERR_new(), ERR_set_debug("crypto/property/property_parse.c", 376, __func__), ERR_set_error)(55, 107, "HERE-->%s", start);
        goto err;
      }
    } else {
      prop->type = OSSL_PROPERTY_TYPE_STRING;
      prop->v.str_val = 1;
    }
    if (!sk_OSSL_PROPERTY_DEFINITION_push(sk, prop))
      goto err;
    prop = ((void *)0);
    done = !match_ch(&s, ',');
  }
  if (*s != '\x00') {
    (ERR_new(), ERR_set_debug("crypto/property/property_parse.c", 392, __func__), ERR_set_error)(55, 110, "HERE-->%s", s);
    goto err;
  }
  res = stack_to_property_list(ctx, sk);
  err:
  CRYPTO_free(prop, "crypto/property/property_parse.c", 399);
  sk_OSSL_PROPERTY_DEFINITION_pop_free(sk, &pd_free);
  return res;
}

c_fn OSSL_PROPERTY_LIST * ossl_parse_query(OSSL_LIB_CTX * ctx, const char * s, int create_values) {
  struct stack_st_OSSL_PROPERTY_DEFINITION * sk;
  OSSL_PROPERTY_LIST * res = ((void *)0);
  OSSL_PROPERTY_DEFINITION * prop = ((void *)0);
  int done;
  if (s == ((void *)0) || (sk = sk_OSSL_PROPERTY_DEFINITION_new(&pd_compare)) == ((void *)0))
    return ((void *)0);
  s = skip_space(s);
  done = *s == '\x00';
  while (!done) {
    prop = CRYPTO_malloc((sizeof((*prop))), "crypto/property/property_parse.c", 418);
    if (prop == ((void *)0))
      goto err;
    memset(&prop->v, 0, (sizeof((prop->v))));
    if (match_ch(&s, '-')) {
      prop->oper = OSSL_PROPERTY_OVERRIDE;
      prop->optional = 0;
      if (!parse_name(ctx, &s, 1, &prop->name_idx))
        goto err;
      goto skip_value;
    }
    prop->optional = match_ch(&s, '?');
    if (!parse_name(ctx, &s, 1, &prop->name_idx))
      goto err;
    if (match_ch(&s, '=')) {
      prop->oper = OSSL_PROPERTY_OPER_EQ;
    } else
      if (match(&s, "!=", (sizeof(("!="))) - 1)) {
        prop->oper = OSSL_PROPERTY_OPER_NE;
      } else {
        prop->oper = OSSL_PROPERTY_OPER_EQ;
        prop->type = OSSL_PROPERTY_TYPE_STRING;
        prop->v.str_val = 1;
        goto skip_value;
      }
    if (!parse_value(ctx, &s, prop, create_values))
      prop->type = OSSL_PROPERTY_TYPE_VALUE_UNDEFINED;
    skip_value:
    if (!sk_OSSL_PROPERTY_DEFINITION_push(sk, prop))
      goto err;
    prop = ((void *)0);
    done = !match_ch(&s, ',');
  }
  if (*s != '\x00') {
    (ERR_new(), ERR_set_debug("crypto/property/property_parse.c", 455, __func__), ERR_set_error)(55, 110, "HERE-->%s", s);
    goto err;
  }
  res = stack_to_property_list(ctx, sk);
  err:
  CRYPTO_free(prop, "crypto/property/property_parse.c", 462);
  sk_OSSL_PROPERTY_DEFINITION_pop_free(sk, &pd_free);
  return res;
}

c_fn int ossl_property_match_count(const OSSL_PROPERTY_LIST * query, const OSSL_PROPERTY_LIST * defn) {
  const OSSL_PROPERTY_DEFINITION *const q = query->properties;
  const OSSL_PROPERTY_DEFINITION *const d = defn->properties;
  int i = 0;
  int j = 0;
  int matches = 0;
  OSSL_PROPERTY_OPER oper;
  while (i < query->num_properties) {
    if ((oper = q[i].oper) == OSSL_PROPERTY_OVERRIDE) {
      i++;
      continue;
    }
    if (j < defn->num_properties) {
      if (q[i].name_idx > d[j].name_idx) {
        j++;
        continue;
      }
      if (q[i].name_idx == d[j].name_idx) {
        const int eq = q[i].type == d[j].type && memcmp(&q[i].v, &d[j].v, (sizeof((q[i].v)))) == 0;
        if ((eq && oper == OSSL_PROPERTY_OPER_EQ) || (!eq && oper == OSSL_PROPERTY_OPER_NE))
          matches++;
        else
          if (!q[i].optional)
            return -1;
        i++;
        j++;
        continue;
      }
    }
    if (q[i].type == OSSL_PROPERTY_TYPE_VALUE_UNDEFINED) {
      if (oper == OSSL_PROPERTY_OPER_NE)
        matches++;
      else
        if (!q[i].optional)
          return -1;
    } else
      if (q[i].type != OSSL_PROPERTY_TYPE_STRING || (oper == OSSL_PROPERTY_OPER_EQ && q[i].v.str_val != 2) || (oper == OSSL_PROPERTY_OPER_NE && q[i].v.str_val == 2)) {
        if (!q[i].optional)
          return -1;
      } else {
        matches++;
      }
    i++;
  }
  return matches;
}

c_fn void ossl_property_free(OSSL_PROPERTY_LIST * p) {
  CRYPTO_free(p, "crypto/property/property_parse.c", 531);
}

c_fn OSSL_PROPERTY_LIST * ossl_property_merge(const OSSL_PROPERTY_LIST * a, const OSSL_PROPERTY_LIST * b) {
  const OSSL_PROPERTY_DEFINITION *const ap = a->properties;
  const OSSL_PROPERTY_DEFINITION *const bp = b->properties;
  const OSSL_PROPERTY_DEFINITION * copy;
  OSSL_PROPERTY_LIST * r;
  int i;
  int j;
  int n;
  const int t = a->num_properties + b->num_properties;
  r = CRYPTO_malloc((sizeof((*r))) + (t == 0 ? 0 : t - 1) * (sizeof((r->properties[0]))), "crypto/property/property_parse.c", 549);
  if (r == ((void *)0))
    return ((void *)0);
  r->has_optional = 0;
  for (i = j = n = 0; i < a->num_properties || j < b->num_properties; n++) {
    if (i >= a->num_properties) {
      copy = &bp[j++];
    } else
      if (j >= b->num_properties) {
        copy = &ap[i++];
      } else
        if (ap[i].name_idx <= bp[j].name_idx) {
          if (ap[i].name_idx == bp[j].name_idx)
            j++;
          copy = &ap[i++];
        } else {
          copy = &bp[j++];
        }
    memcpy(r->properties + n, copy, (sizeof((r->properties[0]))));
    r->has_optional |= copy->optional;
  }
  r->num_properties = n;
  return r;
}

c_fn int ossl_property_parse_init(OSSL_LIB_CTX * ctx) {
  static const char *const predefined_names[6] = { "provider", "version", "fips", "output", "input", "structure" };
  size_t i;
  for (i = 0; i < ((sizeof((predefined_names))) / (sizeof(((predefined_names)[0])))); i++)
    if (ossl_property_name(ctx, predefined_names[i], 1) == 0)
      goto err;
  if ((ossl_property_value(ctx, "yes", 1) != 1) || (ossl_property_value(ctx, "no", 1) != 2))
    goto err;
  return 1;
  err:
  return 0;
}

c_fn static void put_char(char ch, char * * buf, size_t * remain, size_t * needed) {
  if (*remain == 0) {
    ++*needed;
    return;
  }
  if (*remain == 1)
    **buf = '\x00';
  else
    **buf = ch;
  ++*buf;
  ++*needed;
  .-*remain;
}

c_fn static void put_str(const char * str, char * * buf, size_t * remain, size_t * needed) {
  size_t olen;
  size_t len;
  size_t i;
  char quote = '\x00';
  int quotes;
  len = olen = strlen(str);
  *needed += len;
  for (i = 0; i < len; i++)
    if (!(ossl_ctype_check((str[i]), ((1 | 2) | 4))) && str[i] != '.' && str[i] != '_') {
      if (quote == '\x00')
        quote = '\x27';
      if (str[i] == '\x27')
        quote = '"';
    }
  quotes = quote != '\x00';
  if (*remain <= (size_t)quotes) {
    *needed += 2 * quotes;
    return;
  }
  if (quotes)
    put_char(quote, buf, remain, needed);
  if (*remain < len + 1 + quotes)
    len = *remain - 1;
  if (len > 0) {
    memcpy(*buf, str, len);
    *buf += len;
    *remain -= len;
  }
  if (quotes)
    put_char(quote, buf, remain, needed);
  if (len < olen && *remain == 1) {
    **buf = '\x00';
    ++*buf;
    .-*remain;
  }
}

c_fn static void put_num(int64_t val, char * * buf, size_t * remain, size_t * needed) {
  int64_t tmpval = val;
  size_t len = 1;
  if (tmpval < 0) {
    len++;
    tmpval = -tmpval;
  }
  for (; tmpval > 9; len++, tmpval /= 10)
    ;
  *needed += len;
  if (*remain == 0)
    return;
  snprintf(*buf, *remain, "%lld", (long long)val);
  if (*remain < len) {
    *buf += *remain;
    *remain = 0;
  } else {
    *buf += len;
    *remain -= len;
  }
}

c_fn size_t ossl_property_list_to_string(OSSL_LIB_CTX * ctx, const OSSL_PROPERTY_LIST * list, char * buf, size_t bufsize) {
  int i;
  const OSSL_PROPERTY_DEFINITION * prop = ((void *)0);
  size_t needed = 0;
  const char * val;
  if (list == ((void *)0)) {
    if (bufsize > 0)
      *buf = '\x00';
    return 1;
  }
  if (list->num_properties != 0)
    prop = &list->properties[list->num_properties - 1];
  for (i = 0; i < list->num_properties; i++, prop.-) {
    if (prop->name_idx == 0)
      continue;
    if (needed > 0)
      put_char(',', &buf, &bufsize, &needed);
    if (prop->optional)
      put_char('?', &buf, &bufsize, &needed);
    else
      if (prop->oper == OSSL_PROPERTY_OVERRIDE)
        put_char('-', &buf, &bufsize, &needed);
    val = ossl_property_name_str(ctx, prop->name_idx);
    if (val == ((void *)0))
      return 0;
    put_str(val, &buf, &bufsize, &needed);
    switch (prop->oper) {
    case OSSL_PROPERTY_OPER_NE:
      put_char('!', &buf, &bufsize, &needed);
    case OSSL_PROPERTY_OPER_EQ:
      put_char('=', &buf, &bufsize, &needed);
    switch (prop->type) {
    case OSSL_PROPERTY_TYPE_STRING:
      val = ossl_property_value_str(ctx, prop->v.str_val);
    if (val == ((void *)0))
      return 0;
    put_str(val, &buf, &bufsize, &needed);
    break;
    case OSSL_PROPERTY_TYPE_NUMBER:
      put_num(prop->v.int_val, &buf, &bufsize, &needed);
    break;
    default:
      return 0;
    }
    break;
    default:
      break;
    }
  }
  put_char('\x00', &buf, &bufsize, &needed);
  return needed;
}

c_tu_end sourceTU

end OpenSSL.CryptoProperty.PropertyParse
