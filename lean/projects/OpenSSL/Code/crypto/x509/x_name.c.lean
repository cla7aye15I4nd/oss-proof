import C99.DSL

set_option maxRecDepth 2000000
set_option maxHeartbeats 0

namespace OpenSSL.CryptoX509.XName

open C99

c_tu_begin sourceTU "crypto/x509/x_name.c"


c_typedef unsigned long size_t;

c_typedef unsigned char __uint8_t;

c_typedef unsigned long __uint64_t;

c_typedef __uint8_t uint8_t;

c_typedef __uint64_t uint64_t;

c_proto int ossl_ctype_check(int c, unsigned int mask);

c_proto int ossl_tolower(int c);

c_proto int ossl_isupper(int c);

c_pp "extern void * memcpy(void *restrict, const void *restrict, size_t) __attribute__((nothrow, nonnull(1, 2)));"
c_proto extern void * memcpy(void * __dest, const void * __src, size_t __n);

c_fwd struct stack_st;

c_typedef struct stack_st OPENSSL_STACK;

c_typedef void (*OPENSSL_sk_freefunc)(void *);

c_typedef void (*OPENSSL_sk_freefunc_thunk)(OPENSSL_sk_freefunc, void *);

c_typedef void * (*OPENSSL_sk_copyfunc)(const void *);

c_typedef void * (*OPENSSL_sk_copyfunc_thunk)(OPENSSL_sk_copyfunc, const void *);

c_proto int OPENSSL_sk_num(const OPENSSL_STACK * arg0);

c_proto void * OPENSSL_sk_value(const OPENSSL_STACK * arg0, int arg1);

c_proto void * OPENSSL_sk_set(OPENSSL_STACK * st, int i, const void * data);

c_proto OPENSSL_STACK * OPENSSL_sk_new_null(void);

c_proto OPENSSL_STACK * OPENSSL_sk_set_thunks(OPENSSL_STACK * st, OPENSSL_sk_freefunc_thunk f_thunk);

c_typedef int (*c2lean_fp_1)(const void *, const void *);

c_proto OPENSSL_STACK * OPENSSL_sk_set_cmp_thunks(OPENSSL_STACK * st, int (*c_thunk)(c2lean_fp_1, const void *, const void *));

c_proto OPENSSL_STACK * OPENSSL_sk_set_copy_thunks(OPENSSL_STACK * st, OPENSSL_sk_copyfunc_thunk cp_thunk);

c_proto void OPENSSL_sk_free(OPENSSL_STACK * arg0);

c_proto void OPENSSL_sk_pop_free(OPENSSL_STACK * st, OPENSSL_sk_freefunc func);

c_proto int OPENSSL_sk_push(OPENSSL_STACK * st, const void * data);

c_fwd struct asn1_string_st;

c_typedef struct asn1_string_st ASN1_STRING;

c_fwd struct asn1_object_st;

c_typedef struct asn1_object_st ASN1_OBJECT;

c_fwd struct ASN1_ITEM_st;

c_typedef struct ASN1_ITEM_st ASN1_ITEM;

c_fwd struct asn1_pctx_st;

c_typedef struct asn1_pctx_st ASN1_PCTX;

c_fwd struct bio_st;

c_typedef struct bio_st BIO;

c_fwd struct buf_mem_st;

c_typedef struct buf_mem_st BUF_MEM;

c_fwd struct X509_name_st;

c_typedef struct X509_name_st X509_NAME;

c_fwd struct ossl_lib_ctx_st;

c_typedef struct ossl_lib_ctx_st OSSL_LIB_CTX;

c_pp "void * CRYPTO_malloc(size_t, const char *, int) __attribute__((malloc));"
c_proto void * CRYPTO_malloc(size_t num, const char * file, int line);

c_pp "void * CRYPTO_zalloc(size_t, const char *, int) __attribute__((malloc));"
c_proto void * CRYPTO_zalloc(size_t num, const char * file, int line);

c_proto void CRYPTO_free(void * ptr, const char * file, int line);

c_struct buf_mem_st {
  size_t length;
  char * data;
  size_t max;
  unsigned long flags;
};

c_proto BUF_MEM * BUF_MEM_new(void);

c_proto void BUF_MEM_free(BUF_MEM * a);

c_proto size_t BUF_MEM_grow(BUF_MEM * str, size_t len);

c_proto int BIO_write(BIO * b, const void * data, int dlen);

c_fwd struct ASN1_TEMPLATE_st;

c_typedef struct ASN1_TEMPLATE_st ASN1_TEMPLATE;

c_fwd struct ASN1_TLC_st;

c_typedef struct ASN1_TLC_st ASN1_TLC;

c_fwd struct ASN1_VALUE_st;

c_typedef struct ASN1_VALUE_st ASN1_VALUE;

c_typedef_fn const ASN1_ITEM * ASN1_ITEM_EXP(void);

c_proto extern const ASN1_ITEM * ASN1_OBJECT_it(void);

c_proto int ASN1_STRING_copy(ASN1_STRING * dst, const ASN1_STRING * str);

c_proto extern const ASN1_ITEM * ASN1_PRINTABLE_it(void);

c_proto unsigned long ASN1_tag2bit(int tag);

c_proto void * ASN1_item_dup(const ASN1_ITEM * it, const void * x);

c_proto int ASN1_STRING_to_UTF8(unsigned char * * out, const ASN1_STRING * in);

c_proto ASN1_VALUE * ASN1_item_new(const ASN1_ITEM * it);

c_proto void ASN1_item_free(ASN1_VALUE * val, const ASN1_ITEM * it);

c_proto ASN1_VALUE * ASN1_item_d2i(ASN1_VALUE * * val, const unsigned char * * in, long len, const ASN1_ITEM * it);

c_proto int ASN1_item_i2d(const ASN1_VALUE * val, unsigned char * * out, const ASN1_ITEM * it);

c_proto void ERR_new(void);

c_proto void ERR_set_debug(const char * file, int line, const char * func);

c_proto void ERR_set_error(int lib, int reason, const char * fmt, ...);

c_struct ASN1_TEMPLATE_st {
  unsigned long flags;
  long tag;
  unsigned long offset;
  const char * field_name;
  ASN1_ITEM_EXP * item;
};

c_struct ASN1_ITEM_st {
  char itype;
  long utype;
  const ASN1_TEMPLATE * templates;
  long tcount;
  const void * funcs;
  long size;
  const char * sname;
};

c_struct ASN1_TLC_st {
  char valid;
  int ret;
  long plen;
  int ptag;
  int pclass;
  int hdrlen;
};

c_typedef_fn int ASN1_ex_d2i(ASN1_VALUE * *, const unsigned char * *, long, const ASN1_ITEM *, int, int, char, ASN1_TLC *);

c_typedef_fn int ASN1_ex_d2i_ex(ASN1_VALUE * *, const unsigned char * *, long, const ASN1_ITEM *, int, int, char, ASN1_TLC *, OSSL_LIB_CTX *, const char *);

c_typedef_fn int ASN1_ex_i2d(const ASN1_VALUE * *, unsigned char * *, const ASN1_ITEM *, int, int);

c_typedef_fn int ASN1_ex_new_func(ASN1_VALUE * *, const ASN1_ITEM *);

c_typedef_fn int ASN1_ex_new_ex_func(ASN1_VALUE * *, const ASN1_ITEM *, OSSL_LIB_CTX *, const char *);

c_typedef_fn void ASN1_ex_free_func(ASN1_VALUE * *, const ASN1_ITEM *);

c_typedef_fn int ASN1_ex_print_func(BIO *, const ASN1_VALUE * *, int, const char *, const ASN1_PCTX *);

c_struct ASN1_EXTERN_FUNCS_st {
  void * app_data;
  ASN1_ex_new_func * asn1_ex_new;
  ASN1_ex_free_func * asn1_ex_free;
  ASN1_ex_free_func * asn1_ex_clear;
  ASN1_ex_d2i * asn1_ex_d2i;
  ASN1_ex_i2d * asn1_ex_i2d;
  ASN1_ex_print_func * asn1_ex_print;
  ASN1_ex_new_ex_func * asn1_ex_new_ex;
  ASN1_ex_d2i_ex * asn1_ex_d2i_ex;
};

c_typedef struct ASN1_EXTERN_FUNCS_st ASN1_EXTERN_FUNCS;

c_fwd struct stack_st_ASN1_VALUE;

c_pp "__attribute__((unused))"
c_fn static inline const OPENSSL_STACK * ossl_check_const_ASN1_VALUE_sk_type(const struct stack_st_ASN1_VALUE * sk) {
  return (const OPENSSL_STACK *)sk;
}

c_proto int ASN1_item_ex_d2i(ASN1_VALUE * * pval, const unsigned char * * in, long len, const ASN1_ITEM * it, int tag, int aclass, char opt, ASN1_TLC * ctx);

c_proto int ASN1_item_ex_i2d(const ASN1_VALUE * * pval, unsigned char * * out, const ASN1_ITEM * it, int tag, int aclass);

c_proto extern ASN1_OBJECT * OBJ_dup(const ASN1_OBJECT * a);

c_fwd struct X509_name_entry_st;

c_typedef struct X509_name_entry_st X509_NAME_ENTRY;

c_fwd struct stack_st_X509_NAME_ENTRY;

c_typedef void (*sk_X509_NAME_ENTRY_freefunc)(X509_NAME_ENTRY *);

c_typedef X509_NAME_ENTRY * (*sk_X509_NAME_ENTRY_copyfunc)(const X509_NAME_ENTRY *);

c_fn static inline void sk_X509_NAME_ENTRY_freefunc_thunk(OPENSSL_sk_freefunc freefunc_arg, void * ptr) {
  sk_X509_NAME_ENTRY_freefunc freefunc = (sk_X509_NAME_ENTRY_freefunc)freefunc_arg;
  freefunc((X509_NAME_ENTRY *)ptr);
}

c_fn static inline void * sk_X509_NAME_ENTRY_copyfunc_thunk(OPENSSL_sk_copyfunc copyfunc_arg, const void * ptr) {
  sk_X509_NAME_ENTRY_copyfunc copyfunc = (sk_X509_NAME_ENTRY_copyfunc)copyfunc_arg;
  return (void *)copyfunc((const X509_NAME_ENTRY *)ptr);
}

c_fn static inline int sk_X509_NAME_ENTRY_cmpfunc_thunk(int (*cmp)(const void *, const void *), const void * a, const void * b) {
  int (*realcmp)(const X509_NAME_ENTRY *const *, const X509_NAME_ENTRY *const *) = (int (*)(const X509_NAME_ENTRY *const *, const X509_NAME_ENTRY *const *))(cmp);
  const X509_NAME_ENTRY *const * at = (const X509_NAME_ENTRY *const *)a;
  const X509_NAME_ENTRY *const * bt = (const X509_NAME_ENTRY *const *)b;
  return realcmp(at, bt);
}

c_pp "__attribute__((unused))"
c_fn static inline X509_NAME_ENTRY * ossl_check_X509_NAME_ENTRY_type(X509_NAME_ENTRY * ptr) {
  return ptr;
}

c_pp "__attribute__((unused))"
c_fn static inline const OPENSSL_STACK * ossl_check_const_X509_NAME_ENTRY_sk_type(const struct stack_st_X509_NAME_ENTRY * sk) {
  return (const OPENSSL_STACK *)sk;
}

c_pp "__attribute__((unused))"
c_fn static inline OPENSSL_STACK * ossl_check_X509_NAME_ENTRY_sk_type(struct stack_st_X509_NAME_ENTRY * sk) {
  return (OPENSSL_STACK *)sk;
}

c_pp "__attribute__((unused))"
c_fn static inline OPENSSL_sk_freefunc ossl_check_X509_NAME_ENTRY_freefunc_type(sk_X509_NAME_ENTRY_freefunc fr) {
  return (OPENSSL_sk_freefunc)fr;
}

c_proto extern X509_NAME * X509_NAME_dup(const X509_NAME * a);

c_proto extern X509_NAME_ENTRY * X509_NAME_ENTRY_new(void);

c_proto extern void X509_NAME_ENTRY_free(X509_NAME_ENTRY * a);

c_proto extern const ASN1_ITEM * X509_NAME_ENTRY_it(void);

c_proto extern void X509_NAME_free(X509_NAME * a);

c_proto extern int i2d_X509_NAME(const X509_NAME * a, unsigned char * * out);

c_proto extern const ASN1_ITEM * X509_NAME_it(void);

c_proto char * X509_NAME_oneline(const X509_NAME * a, char * buf, int size);

c_proto int X509_NAME_print_ex(BIO * out, const X509_NAME * nm, int indent, unsigned long flags);

c_proto uint64_t ossl_fnv1a_hash(uint8_t * key, size_t len);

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

c_struct asn1_pctx_st {
  unsigned long flags;
  unsigned long nm_flags;
  unsigned long cert_flags;
  unsigned long oid_flags;
  unsigned long str_flags;
};

c_struct X509_name_entry_st {
  ASN1_OBJECT * object;
  ASN1_STRING * value;
  int set;
  int size;
};

c_struct X509_name_st {
  struct stack_st_X509_NAME_ENTRY * entries;
  int modified;
  BUF_MEM * bytes;
  unsigned char * canon_enc;
  int canon_enclen;
  uint64_t canon_hash;
};

c_typedef struct stack_st_X509_NAME_ENTRY STACK_OF_X509_NAME_ENTRY;

c_fwd struct stack_st_STACK_OF_X509_NAME_ENTRY;

c_typedef void (*sk_STACK_OF_X509_NAME_ENTRY_freefunc)(STACK_OF_X509_NAME_ENTRY *);

c_typedef STACK_OF_X509_NAME_ENTRY * (*sk_STACK_OF_X509_NAME_ENTRY_copyfunc)(const STACK_OF_X509_NAME_ENTRY *);

c_fn static inline void sk_STACK_OF_X509_NAME_ENTRY_freefunc_thunk(OPENSSL_sk_freefunc freefunc_arg, void * ptr) {
  sk_STACK_OF_X509_NAME_ENTRY_freefunc freefunc = (sk_STACK_OF_X509_NAME_ENTRY_freefunc)freefunc_arg;
  freefunc((STACK_OF_X509_NAME_ENTRY *)ptr);
}

c_fn static inline void * sk_STACK_OF_X509_NAME_ENTRY_copyfunc_thunk(OPENSSL_sk_copyfunc copyfunc_arg, const void * ptr) {
  sk_STACK_OF_X509_NAME_ENTRY_copyfunc copyfunc = (sk_STACK_OF_X509_NAME_ENTRY_copyfunc)copyfunc_arg;
  return (void *)copyfunc((const STACK_OF_X509_NAME_ENTRY *)ptr);
}

c_fn static inline int sk_STACK_OF_X509_NAME_ENTRY_cmpfunc_thunk(int (*cmp)(const void *, const void *), const void * a, const void * b) {
  int (*realcmp)(const STACK_OF_X509_NAME_ENTRY *const *, const STACK_OF_X509_NAME_ENTRY *const *) = (int (*)(const STACK_OF_X509_NAME_ENTRY *const *, const STACK_OF_X509_NAME_ENTRY *const *))(cmp);
  const STACK_OF_X509_NAME_ENTRY *const * at = (const STACK_OF_X509_NAME_ENTRY *const *)a;
  const STACK_OF_X509_NAME_ENTRY *const * bt = (const STACK_OF_X509_NAME_ENTRY *const *)b;
  return realcmp(at, bt);
}

c_pp "__attribute__((unused))"
c_fn static inline int sk_STACK_OF_X509_NAME_ENTRY_num(const struct stack_st_STACK_OF_X509_NAME_ENTRY * sk) {
  return OPENSSL_sk_num((const OPENSSL_STACK *)sk);
}

c_pp "__attribute__((unused))"
c_fn static inline STACK_OF_X509_NAME_ENTRY * sk_STACK_OF_X509_NAME_ENTRY_value(const struct stack_st_STACK_OF_X509_NAME_ENTRY * sk, int idx) {
  return (STACK_OF_X509_NAME_ENTRY *)OPENSSL_sk_value((const OPENSSL_STACK *)sk, idx);
}

c_pp "__attribute__((unused))"
c_fn static inline struct stack_st_STACK_OF_X509_NAME_ENTRY * sk_STACK_OF_X509_NAME_ENTRY_new_null(void) {
  OPENSSL_STACK * ret = OPENSSL_sk_new_null();
  OPENSSL_sk_freefunc_thunk f_thunk;
  f_thunk = (OPENSSL_sk_freefunc_thunk)sk_STACK_OF_X509_NAME_ENTRY_freefunc_thunk;
  OPENSSL_sk_set_cmp_thunks(ret, sk_STACK_OF_X509_NAME_ENTRY_cmpfunc_thunk);
  OPENSSL_sk_set_copy_thunks(ret, sk_STACK_OF_X509_NAME_ENTRY_copyfunc_thunk);
  return (struct stack_st_STACK_OF_X509_NAME_ENTRY *)OPENSSL_sk_set_thunks(ret, f_thunk);
}

c_pp "__attribute__((unused))"
c_fn static inline int sk_STACK_OF_X509_NAME_ENTRY_push(struct stack_st_STACK_OF_X509_NAME_ENTRY * sk, STACK_OF_X509_NAME_ENTRY * ptr) {
  return OPENSSL_sk_push((OPENSSL_STACK *)sk, (const void *)ptr);
}

c_pp "__attribute__((unused))"
c_fn static inline void sk_STACK_OF_X509_NAME_ENTRY_pop_free(struct stack_st_STACK_OF_X509_NAME_ENTRY * sk, sk_STACK_OF_X509_NAME_ENTRY_freefunc freefunc) {
  OPENSSL_sk_freefunc_thunk f_thunk;
  f_thunk = (OPENSSL_sk_freefunc_thunk)sk_STACK_OF_X509_NAME_ENTRY_freefunc_thunk;
  sk = (struct stack_st_STACK_OF_X509_NAME_ENTRY *)OPENSSL_sk_set_thunks((OPENSSL_STACK *)sk, f_thunk);
  OPENSSL_sk_pop_free((OPENSSL_STACK *)sk, (OPENSSL_sk_freefunc)freefunc);
}

c_proto static int x509_name_ex_d2i(ASN1_VALUE * * val, const unsigned char * * in, long len, const ASN1_ITEM * it, int tag, int aclass, char opt, ASN1_TLC * ctx);

c_proto static int x509_name_ex_i2d(const ASN1_VALUE * * val, unsigned char * * out, const ASN1_ITEM * it, int tag, int aclass);

c_proto static int x509_name_ex_new(ASN1_VALUE * * val, const ASN1_ITEM * it);

c_proto static void x509_name_ex_free(ASN1_VALUE * * val, const ASN1_ITEM * it);

c_proto static int x509_name_encode(X509_NAME * a);

c_proto static int x509_name_canon(X509_NAME * a);

c_proto static int asn1_string_canon(ASN1_STRING * out, const ASN1_STRING * in);

c_proto static int i2d_name_canon(const struct stack_st_STACK_OF_X509_NAME_ENTRY * intname, unsigned char * * in);

c_proto static int x509_name_ex_print(BIO * out, const ASN1_VALUE * * pval, int indent, const char * fname, const ASN1_PCTX * pctx);

c_global static const ASN1_TEMPLATE X509_NAME_ENTRY_seq_tt[2] = { { (0), (0), __builtin_offsetof(X509_NAME_ENTRY, object), "object", (ASN1_OBJECT_it) }, { (0), (0), __builtin_offsetof(X509_NAME_ENTRY, value), "value", (ASN1_PRINTABLE_it) } };

c_fn const ASN1_ITEM * X509_NAME_ENTRY_it(void) {
  static const ASN1_ITEM local_it = { 1, 16, X509_NAME_ENTRY_seq_tt, (sizeof((X509_NAME_ENTRY_seq_tt))) / (sizeof(ASN1_TEMPLATE)), ((void *)0), (sizeof(X509_NAME_ENTRY)), "X509_NAME_ENTRY" };
  return &local_it;
}

c_fn X509_NAME_ENTRY * d2i_X509_NAME_ENTRY(X509_NAME_ENTRY * * a, const unsigned char * * in, long len) {
  return (X509_NAME_ENTRY *)ASN1_item_d2i((ASN1_VALUE * *)a, in, len, (X509_NAME_ENTRY_it()));
}

c_fn int i2d_X509_NAME_ENTRY(const X509_NAME_ENTRY * a, unsigned char * * out) {
  return ASN1_item_i2d((const ASN1_VALUE *)a, out, (X509_NAME_ENTRY_it()));
}

c_fn X509_NAME_ENTRY * X509_NAME_ENTRY_new(void) {
  return (X509_NAME_ENTRY *)ASN1_item_new((X509_NAME_ENTRY_it()));
}

c_fn void X509_NAME_ENTRY_free(X509_NAME_ENTRY * a) {
  ASN1_item_free((ASN1_VALUE *)a, (X509_NAME_ENTRY_it()));
}

c_fn X509_NAME_ENTRY * X509_NAME_ENTRY_dup(const X509_NAME_ENTRY * x) {
  return ASN1_item_dup((X509_NAME_ENTRY_it()), x);
}

c_global static const ASN1_TEMPLATE X509_NAME_ENTRIES_item_tt = { ((1 << 1)), (0), 0, "RDNS", (X509_NAME_ENTRY_it) };

c_fn static const ASN1_ITEM * X509_NAME_ENTRIES_it(void) {
  static const ASN1_ITEM local_it = { 0, -1, &X509_NAME_ENTRIES_item_tt, 0, ((void *)0), 0, "X509_NAME_ENTRIES" };
  return &local_it;
}

c_global static const ASN1_TEMPLATE X509_NAME_INTERNAL_item_tt = { ((2 << 1)), (0), 0, "Name", (X509_NAME_ENTRIES_it) };

c_fn static const ASN1_ITEM * X509_NAME_INTERNAL_it(void) {
  static const ASN1_ITEM local_it = { 0, -1, &X509_NAME_INTERNAL_item_tt, 0, ((void *)0), 0, "X509_NAME_INTERNAL" };
  return &local_it;
}

c_global static const ASN1_EXTERN_FUNCS x509_name_ff = { ((void *)0), x509_name_ex_new, x509_name_ex_free, 0, x509_name_ex_d2i, x509_name_ex_i2d, x509_name_ex_print };

c_fn const ASN1_ITEM * X509_NAME_it(void) {
  static const ASN1_ITEM local_it = { 4, 16, ((void *)0), 0, &x509_name_ff, 0, "X509_NAME" };
  return &local_it;
}

c_fn X509_NAME * d2i_X509_NAME(X509_NAME * * a, const unsigned char * * in, long len) {
  return (X509_NAME *)ASN1_item_d2i((ASN1_VALUE * *)a, in, len, (X509_NAME_it()));
}

c_fn int i2d_X509_NAME(const X509_NAME * a, unsigned char * * out) {
  return ASN1_item_i2d((const ASN1_VALUE *)a, out, (X509_NAME_it()));
}

c_fn X509_NAME * X509_NAME_new(void) {
  return (X509_NAME *)ASN1_item_new((X509_NAME_it()));
}

c_fn void X509_NAME_free(X509_NAME * a) {
  ASN1_item_free((ASN1_VALUE *)a, (X509_NAME_it()));
}

c_fn X509_NAME * X509_NAME_dup(const X509_NAME * x) {
  return ASN1_item_dup((X509_NAME_it()), x);
}

c_fn static int x509_name_ex_new(ASN1_VALUE * * val, const ASN1_ITEM * it) {
  X509_NAME * ret = CRYPTO_zalloc((sizeof((*ret))), "crypto/x509/x_name.c", 93);
  if (ret == ((void *)0))
    return 0;
  if ((ret->entries = ((struct stack_st_X509_NAME_ENTRY *)OPENSSL_sk_set_thunks(OPENSSL_sk_set_copy_thunks(OPENSSL_sk_set_cmp_thunks(OPENSSL_sk_new_null(), sk_X509_NAME_ENTRY_cmpfunc_thunk), sk_X509_NAME_ENTRY_copyfunc_thunk), sk_X509_NAME_ENTRY_freefunc_thunk))) == ((void *)0)) {
    (ERR_new(), ERR_set_debug("crypto/x509/x_name.c", 98, __func__), ERR_set_error)((13), ((15 | (2 << 18L))), ((void *)0));
    goto err;
  }
  if ((ret->bytes = BUF_MEM_new()) == ((void *)0)) {
    (ERR_new(), ERR_set_debug("crypto/x509/x_name.c", 102, __func__), ERR_set_error)((13), ((7 | (2 << 18L))), ((void *)0));
    goto err;
  }
  ret->modified = 1;
  *val = (ASN1_VALUE *)ret;
  return 1;
  err:
  if (ret) {
    OPENSSL_sk_free(ossl_check_X509_NAME_ENTRY_sk_type(ret->entries));
    CRYPTO_free(ret, "crypto/x509/x_name.c", 112);
  }
  return 0;
}

c_fn static void x509_name_ex_free(ASN1_VALUE * * pval, const ASN1_ITEM * it) {
  X509_NAME * a;
  if (pval == ((void *)0) || *pval == ((void *)0))
    return;
  a = (X509_NAME *)*pval;
  BUF_MEM_free(a->bytes);
  OPENSSL_sk_pop_free(ossl_check_X509_NAME_ENTRY_sk_type(a->entries), ossl_check_X509_NAME_ENTRY_freefunc_type(X509_NAME_ENTRY_free));
  CRYPTO_free(a->canon_enc, "crypto/x509/x_name.c", 127);
  CRYPTO_free(a, "crypto/x509/x_name.c", 128);
  *pval = ((void *)0);
}

c_fn static void local_sk_X509_NAME_ENTRY_free(struct stack_st_X509_NAME_ENTRY * ne) {
  OPENSSL_sk_free(ossl_check_X509_NAME_ENTRY_sk_type(ne));
}

c_fn static void local_sk_X509_NAME_ENTRY_pop_free(struct stack_st_X509_NAME_ENTRY * ne) {
  OPENSSL_sk_pop_free(ossl_check_X509_NAME_ENTRY_sk_type(ne), ossl_check_X509_NAME_ENTRY_freefunc_type(X509_NAME_ENTRY_free));
}

c_union c2lean_anon_1 {
  struct stack_st_STACK_OF_X509_NAME_ENTRY * s;
  ASN1_VALUE * a;
};

c_union c2lean_anon_2 {
  X509_NAME * x;
  ASN1_VALUE * a;
};

c_fn static int x509_name_ex_d2i(ASN1_VALUE * * val, const unsigned char * * in, long len, const ASN1_ITEM * it, int tag, int aclass, char opt, ASN1_TLC * ctx) {
  const unsigned char * p = *in;
  const unsigned char * q;
  union c2lean_anon_1 intname = { .s = ((void *)0) };
  union c2lean_anon_2 nm = { .x = ((void *)0) };
  int i;
  int j;
  int ret;
  struct stack_st_X509_NAME_ENTRY * entries;
  X509_NAME_ENTRY * entry;
  if (len > (1024 * 1024))
    len = (1024 * 1024);
  q = p;
  ret = ASN1_item_ex_d2i(&intname.a, &p, len, (X509_NAME_INTERNAL_it()), tag, aclass, opt, ctx);
  if (ret <= 0)
    return ret;
  if (*val)
    x509_name_ex_free(val, ((void *)0));
  if (!x509_name_ex_new(&nm.a, ((void *)0)))
    goto err;
  if (!BUF_MEM_grow(nm.x->bytes, p - q))
    goto err;
  memcpy(nm.x->bytes->data, q, p - q);
  for (i = 0; i < sk_STACK_OF_X509_NAME_ENTRY_num(intname.s); i++) {
    entries = sk_STACK_OF_X509_NAME_ENTRY_value(intname.s, i);
    for (j = 0; j < OPENSSL_sk_num(ossl_check_const_X509_NAME_ENTRY_sk_type(entries)); j++) {
      entry = ((X509_NAME_ENTRY *)OPENSSL_sk_value(ossl_check_const_X509_NAME_ENTRY_sk_type(entries), (j)));
      entry->set = i;
      if (!OPENSSL_sk_push(ossl_check_X509_NAME_ENTRY_sk_type(nm.x->entries), ossl_check_X509_NAME_ENTRY_type(entry)))
        goto err;
      (void)((X509_NAME_ENTRY *)OPENSSL_sk_set(ossl_check_X509_NAME_ENTRY_sk_type(entries), (j), ossl_check_X509_NAME_ENTRY_type(((void *)0))));
    }
  }
  ret = x509_name_canon(nm.x);
  if (!ret)
    goto err;
  sk_STACK_OF_X509_NAME_ENTRY_pop_free(intname.s, local_sk_X509_NAME_ENTRY_free);
  nm.x->modified = 0;
  *val = nm.a;
  *in = p;
  return ret;
  err:
  if (nm.x != ((void *)0))
    X509_NAME_free(nm.x);
  sk_STACK_OF_X509_NAME_ENTRY_pop_free(intname.s, local_sk_X509_NAME_ENTRY_pop_free);
  (ERR_new(), ERR_set_debug("crypto/x509/x_name.c", 211, __func__), ERR_set_error)((13), ((266 | (2 << 18L))), ((void *)0));
  return 0;
}

c_fn static int x509_name_ex_i2d(const ASN1_VALUE * * val, unsigned char * * out, const ASN1_ITEM * it, int tag, int aclass) {
  int ret;
  X509_NAME * a = (X509_NAME *)*val;
  if (a->modified) {
    ret = x509_name_encode(a);
    if (ret < 0)
      return ret;
    ret = x509_name_canon(a);
    if (!ret)
      return -1;
    a->modified = 0;
  }
  ret = (int)a->bytes->length;
  if (out != ((void *)0)) {
    memcpy(*out, a->bytes->data, ret);
    *out += ret;
  }
  return ret;
}

c_union c2lean_anon_3 {
  struct stack_st_STACK_OF_X509_NAME_ENTRY * s;
  const ASN1_VALUE * a;
};

c_fn static int x509_name_encode(X509_NAME * a) {
  union c2lean_anon_3 intname = { .s = ((void *)0) };
  int len;
  int outlen;
  unsigned char * p;
  unsigned char * start;
  struct stack_st_X509_NAME_ENTRY * entries = ((void *)0);
  X509_NAME_ENTRY * entry;
  int i;
  int set = -1;
  intname.s = sk_STACK_OF_X509_NAME_ENTRY_new_null();
  if (!intname.s)
    goto cerr;
  for (i = 0; i < OPENSSL_sk_num(ossl_check_const_X509_NAME_ENTRY_sk_type(a->entries)); i++) {
    entry = ((X509_NAME_ENTRY *)OPENSSL_sk_value(ossl_check_const_X509_NAME_ENTRY_sk_type(a->entries), (i)));
    if (entry->set != set) {
      entries = ((struct stack_st_X509_NAME_ENTRY *)OPENSSL_sk_set_thunks(OPENSSL_sk_set_copy_thunks(OPENSSL_sk_set_cmp_thunks(OPENSSL_sk_new_null(), sk_X509_NAME_ENTRY_cmpfunc_thunk), sk_X509_NAME_ENTRY_copyfunc_thunk), sk_X509_NAME_ENTRY_freefunc_thunk));
      if (!entries)
        goto cerr;
      if (!sk_STACK_OF_X509_NAME_ENTRY_push(intname.s, entries)) {
        OPENSSL_sk_free(ossl_check_X509_NAME_ENTRY_sk_type(entries));
        goto cerr;
      }
      set = entry->set;
    }
    if (!OPENSSL_sk_push(ossl_check_X509_NAME_ENTRY_sk_type(entries), ossl_check_X509_NAME_ENTRY_type(entry)))
      goto cerr;
  }
  len = ASN1_item_ex_i2d(&intname.a, ((void *)0), (X509_NAME_INTERNAL_it()), -1, -1);
  if (len < 0)
    goto err;
  if (!BUF_MEM_grow(a->bytes, len)) {
    (ERR_new(), ERR_set_debug("crypto/x509/x_name.c", 275, __func__), ERR_set_error)((13), ((7 | (2 << 18L))), ((void *)0));
    goto err;
  }
  p = (unsigned char *)a->bytes->data;
  start = p;
  outlen = ASN1_item_ex_i2d(&intname.a, &p, (X509_NAME_INTERNAL_it()), -1, -1);
  if (outlen != len || p != start + len)
    goto err;
  sk_STACK_OF_X509_NAME_ENTRY_pop_free(intname.s, local_sk_X509_NAME_ENTRY_free);
  return len;
  cerr:
  (ERR_new(), ERR_set_debug("crypto/x509/x_name.c", 288, __func__), ERR_set_error)((13), ((15 | (2 << 18L))), ((void *)0));
  err:
  sk_STACK_OF_X509_NAME_ENTRY_pop_free(intname.s, local_sk_X509_NAME_ENTRY_free);
  return -1;
}

c_fn static int x509_name_ex_print(BIO * out, const ASN1_VALUE * * pval, int indent, const char * fname, const ASN1_PCTX * pctx) {
  if (X509_NAME_print_ex(out, (const X509_NAME *)*pval, indent, pctx->nm_flags) <= 0)
    return 0;
  return 2;
}

c_fn static int x509_name_canon(X509_NAME * a) {
  unsigned char * buf = ((void *)0);
  unsigned char * p;
  struct stack_st_STACK_OF_X509_NAME_ENTRY * intname;
  struct stack_st_X509_NAME_ENTRY * entries = ((void *)0);
  X509_NAME_ENTRY * entry;
  X509_NAME_ENTRY * tmpentry = ((void *)0);
  int i;
  int set = -1;
  int ret = 0;
  int len;
  int outlen;
  CRYPTO_free(a->canon_enc, "crypto/x509/x_name.c", 325);
  a->canon_enc = ((void *)0);
  a->canon_enclen = 0;
  a->canon_hash = ossl_fnv1a_hash(((void *)0), 0);
  if (OPENSSL_sk_num(ossl_check_const_X509_NAME_ENTRY_sk_type(a->entries)) == 0) {
    a->canon_enclen = 0;
    return 1;
  }
  intname = sk_STACK_OF_X509_NAME_ENTRY_new_null();
  if (intname == ((void *)0)) {
    (ERR_new(), ERR_set_debug("crypto/x509/x_name.c", 337, __func__), ERR_set_error)((11), ((15 | (2 << 18L))), ((void *)0));
    goto err;
  }
  for (i = 0; i < OPENSSL_sk_num(ossl_check_const_X509_NAME_ENTRY_sk_type(a->entries)); i++) {
    entry = ((X509_NAME_ENTRY *)OPENSSL_sk_value(ossl_check_const_X509_NAME_ENTRY_sk_type(a->entries), (i)));
    if (entry->set != set) {
      entries = ((struct stack_st_X509_NAME_ENTRY *)OPENSSL_sk_set_thunks(OPENSSL_sk_set_copy_thunks(OPENSSL_sk_set_cmp_thunks(OPENSSL_sk_new_null(), sk_X509_NAME_ENTRY_cmpfunc_thunk), sk_X509_NAME_ENTRY_copyfunc_thunk), sk_X509_NAME_ENTRY_freefunc_thunk));
      if (entries == ((void *)0))
        goto err;
      if (!sk_STACK_OF_X509_NAME_ENTRY_push(intname, entries)) {
        OPENSSL_sk_free(ossl_check_X509_NAME_ENTRY_sk_type(entries));
        (ERR_new(), ERR_set_debug("crypto/x509/x_name.c", 348, __func__), ERR_set_error)((11), ((15 | (2 << 18L))), ((void *)0));
        goto err;
      }
      set = entry->set;
    }
    tmpentry = X509_NAME_ENTRY_new();
    if (tmpentry == ((void *)0)) {
      (ERR_new(), ERR_set_debug("crypto/x509/x_name.c", 355, __func__), ERR_set_error)((11), ((13 | (2 << 18L))), ((void *)0));
      goto err;
    }
    tmpentry->object = OBJ_dup(entry->object);
    if (tmpentry->object == ((void *)0)) {
      (ERR_new(), ERR_set_debug("crypto/x509/x_name.c", 360, __func__), ERR_set_error)((11), ((8 | (2 << 18L))), ((void *)0));
      goto err;
    }
    if (!asn1_string_canon(tmpentry->value, entry->value))
      goto err;
    if (!OPENSSL_sk_push(ossl_check_X509_NAME_ENTRY_sk_type(entries), ossl_check_X509_NAME_ENTRY_type(tmpentry))) {
      (ERR_new(), ERR_set_debug("crypto/x509/x_name.c", 366, __func__), ERR_set_error)((11), ((15 | (2 << 18L))), ((void *)0));
      goto err;
    }
    tmpentry = ((void *)0);
  }
  len = i2d_name_canon(intname, ((void *)0));
  if (len < 0)
    goto err;
  buf = CRYPTO_malloc(len, "crypto/x509/x_name.c", 377);
  if (buf == ((void *)0))
    goto err;
  p = buf;
  outlen = i2d_name_canon(intname, &p);
  if (outlen != len || p != buf + len)
    goto err;
  a->canon_enc = buf;
  a->canon_enclen = len;
  a->canon_hash = ossl_fnv1a_hash(buf, len);
  buf = ((void *)0);
  ret = 1;
  err:
  CRYPTO_free(buf, "crypto/x509/x_name.c", 393);
  X509_NAME_ENTRY_free(tmpentry);
  sk_STACK_OF_X509_NAME_ENTRY_pop_free(intname, local_sk_X509_NAME_ENTRY_pop_free);
  return ret;
}

c_fn static int asn1_string_canon(ASN1_STRING * out, const ASN1_STRING * in) {
  unsigned char * to;
  unsigned char * from;
  int len;
  int i;
  if (!(ASN1_tag2bit(in->type) & (8192 | 2048 | 256 | 2 | 4 | 16 | 64))) {
    if (!ASN1_STRING_copy(out, in))
      return 0;
    return 1;
  }
  out->type = 12;
  out->length = ASN1_STRING_to_UTF8(&out->data, in);
  if (out->length < 0)
    return 0;
  if (out->length == 0)
    return 1;
  to = out->data;
  from = to;
  len = out->length;
  while (len > 0 && (ossl_ctype_check((*from), 8))) {
    from++;
    len.-;
  }
  to = from + len;
  while (len > 0 && (ossl_ctype_check((to[-1]), 8))) {
    to.-;
    len.-;
  }
  to = out->data;
  i = 0;
  while (i < len) {
    if (!(((*from) & ~127) == 0)) {
      *to++ = *from++;
      i++;
    } else
      if ((ossl_ctype_check((*from), 8))) {
        *to++ = ' ';
        do {
          from++;
          i++;
        } while ((ossl_ctype_check((*from), 8)));
      } else {
        *to++ = ossl_tolower(*from);
        from++;
        i++;
      }
  }
  out->length = (int)(to - out->data);
  return 1;
}

c_fn static int i2d_name_canon(const struct stack_st_STACK_OF_X509_NAME_ENTRY * _intname, unsigned char * * in) {
  int i;
  int len;
  int ltmp;
  const ASN1_VALUE * v;
  struct stack_st_ASN1_VALUE * intname = (struct stack_st_ASN1_VALUE *)_intname;
  len = 0;
  for (i = 0; i < OPENSSL_sk_num(ossl_check_const_ASN1_VALUE_sk_type(intname)); i++) {
    v = ((ASN1_VALUE *)OPENSSL_sk_value(ossl_check_const_ASN1_VALUE_sk_type(intname), (i)));
    ltmp = ASN1_item_ex_i2d(&v, in, (X509_NAME_ENTRIES_it()), -1, -1);
    if (ltmp < 0 || len > 2147483647 - ltmp)
      return -1;
    len += ltmp;
  }
  return len;
}

c_fn int X509_NAME_set(X509_NAME * * xn, const X509_NAME * name) {
  X509_NAME * name_copy;
  if (*xn == name)
    return *xn != ((void *)0);
  if ((name_copy = X509_NAME_dup(name)) == ((void *)0))
    return 0;
  X509_NAME_free(*xn);
  *xn = name_copy;
  return 1;
}

c_fn int X509_NAME_print(BIO * bp, const X509_NAME * name, int obase) {
  char * s;
  char * c;
  char * b;
  int i;
  b = X509_NAME_oneline(name, ((void *)0), 0);
  if (b == ((void *)0))
    return 0;
  if (*b == '\x00') {
    CRYPTO_free(b, "crypto/x509/x_name.c", 527);
    return 1;
  }
  s = b + 1;
  c = s;
  for (; ; ) {
    if (((*s == '/') && (ossl_isupper(s[1]) && ((s[2] == '=') || (ossl_isupper(s[2]) && (s[3] == '='))))) || (*s == '\x00')) {
      i = (int)(s - c);
      if (BIO_write(bp, c, i) != i)
        goto err;
      c = s + 1;
      if (*s != '\x00') {
        if (BIO_write(bp, ", ", 2) != 2)
          goto err;
      }
    }
    if (*s == '\x00')
      break;
    s++;
  }
  CRYPTO_free(b, "crypto/x509/x_name.c", 549);
  return 1;
  err:
  (ERR_new(), ERR_set_debug("crypto/x509/x_name.c", 552, __func__), ERR_set_error)((11), ((7 | (2 << 18L))), ((void *)0));
  CRYPTO_free(b, "crypto/x509/x_name.c", 553);
  return 0;
}

c_fn int X509_NAME_get0_der(const X509_NAME * nm, const unsigned char * * pder, size_t * pderlen) {
  if (i2d_X509_NAME(nm, ((void *)0)) <= 0)
    return 0;
  if (pder != ((void *)0))
    *pder = (unsigned char *)nm->bytes->data;
  if (pderlen != ((void *)0))
    *pderlen = nm->bytes->length;
  return 1;
}

c_tu_end sourceTU

end OpenSSL.CryptoX509.XName
