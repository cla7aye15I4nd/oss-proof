import C99.DSL

set_option maxRecDepth 2000000
set_option maxHeartbeats 0

namespace OpenSSL.CryptoX509.X509Vpm

open C99

c_tu_begin sourceTU "crypto/x509/x509_vpm.c"


c_typedef unsigned long size_t;

c_typedef unsigned char __uint8_t;

c_typedef unsigned int __uint32_t;

c_typedef long __int64_t;

c_typedef long __time_t;

c_typedef __time_t time_t;

c_typedef __int64_t int64_t;

c_pp "extern int memcmp(const void *, const void *, size_t) __attribute__((nothrow, pure, nonnull(1, 2)));"
c_proto extern int memcmp(const void * __s1, const void * __s2, size_t __n);

c_pp "extern void * memchr(const void *, int, size_t) __attribute__((nothrow, pure, nonnull(1)));"
c_proto extern void * memchr(const void * __s, int __c, size_t __n);

c_pp "extern int strcmp(const char *, const char *) __attribute__((nothrow, pure, nonnull(1, 2)));"
c_proto extern int strcmp(const char * __s1, const char * __s2);

c_pp "extern unsigned long strlen(const char *) __attribute__((nothrow, pure, nonnull(1)));"
c_proto extern unsigned long strlen(const char * __s);

c_typedef __uint8_t uint8_t;

c_typedef __uint32_t uint32_t;

c_proto int ossl_ctype_check(int c, unsigned int mask);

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

c_proto void OPENSSL_sk_pop_free(OPENSSL_STACK * st, OPENSSL_sk_freefunc func);

c_proto OPENSSL_STACK * OPENSSL_sk_deep_copy(const OPENSSL_STACK * arg0, OPENSSL_sk_copyfunc c, OPENSSL_sk_freefunc f);

c_proto void * OPENSSL_sk_delete(OPENSSL_STACK * st, int loc);

c_proto int OPENSSL_sk_find(const OPENSSL_STACK * st, const void * data);

c_proto int OPENSSL_sk_push(OPENSSL_STACK * st, const void * data);

c_proto void OPENSSL_sk_sort(OPENSSL_STACK * st);

c_fwd struct asn1_object_st;

c_typedef struct asn1_object_st ASN1_OBJECT;

c_fwd struct X509_VERIFY_PARAM_st;

c_typedef struct X509_VERIFY_PARAM_st X509_VERIFY_PARAM;

c_pp "void * CRYPTO_zalloc(size_t, const char *, int) __attribute__((malloc));"
c_proto void * CRYPTO_zalloc(size_t num, const char * file, int line);

c_proto void * CRYPTO_memdup(const void * str, size_t siz, const char * file, int line);

c_proto char * CRYPTO_strdup(const char * str, const char * file, int line);

c_proto char * CRYPTO_strndup(const char * str, size_t s, const char * file, int line);

c_proto void CRYPTO_free(void * ptr, const char * file, int line);

c_fwd struct stack_st_ASN1_OBJECT;

c_typedef void (*sk_ASN1_OBJECT_freefunc)(ASN1_OBJECT *);

c_typedef ASN1_OBJECT * (*sk_ASN1_OBJECT_copyfunc)(const ASN1_OBJECT *);

c_fn static inline void sk_ASN1_OBJECT_freefunc_thunk(OPENSSL_sk_freefunc freefunc_arg, void * ptr) {
  sk_ASN1_OBJECT_freefunc freefunc = (sk_ASN1_OBJECT_freefunc)freefunc_arg;
  freefunc((ASN1_OBJECT *)ptr);
}

c_fn static inline void * sk_ASN1_OBJECT_copyfunc_thunk(OPENSSL_sk_copyfunc copyfunc_arg, const void * ptr) {
  sk_ASN1_OBJECT_copyfunc copyfunc = (sk_ASN1_OBJECT_copyfunc)copyfunc_arg;
  return (void *)copyfunc((const ASN1_OBJECT *)ptr);
}

c_fn static inline int sk_ASN1_OBJECT_cmpfunc_thunk(int (*cmp)(const void *, const void *), const void * a, const void * b) {
  int (*realcmp)(const ASN1_OBJECT *const *, const ASN1_OBJECT *const *) = (int (*)(const ASN1_OBJECT *const *, const ASN1_OBJECT *const *))(cmp);
  const ASN1_OBJECT *const * at = (const ASN1_OBJECT *const *)a;
  const ASN1_OBJECT *const * bt = (const ASN1_OBJECT *const *)b;
  return realcmp(at, bt);
}

c_pp "__attribute__((unused))"
c_fn static inline ASN1_OBJECT * ossl_check_ASN1_OBJECT_type(ASN1_OBJECT * ptr) {
  return ptr;
}

c_pp "__attribute__((unused))"
c_fn static inline const OPENSSL_STACK * ossl_check_const_ASN1_OBJECT_sk_type(const struct stack_st_ASN1_OBJECT * sk) {
  return (const OPENSSL_STACK *)sk;
}

c_pp "__attribute__((unused))"
c_fn static inline OPENSSL_STACK * ossl_check_ASN1_OBJECT_sk_type(struct stack_st_ASN1_OBJECT * sk) {
  return (OPENSSL_STACK *)sk;
}

c_pp "__attribute__((unused))"
c_fn static inline OPENSSL_sk_freefunc ossl_check_ASN1_OBJECT_freefunc_type(sk_ASN1_OBJECT_freefunc fr) {
  return (OPENSSL_sk_freefunc)fr;
}

c_proto void ASN1_OBJECT_free(ASN1_OBJECT * a);

c_proto void ERR_new(void);

c_proto void ERR_set_debug(const char * file, int line, const char * func);

c_proto void ERR_set_error(int lib, int reason, const char * fmt, ...);

c_proto char * ossl_ipaddr_to_asc(const unsigned char * p, int len);

c_proto extern ASN1_OBJECT * OBJ_dup(const ASN1_OBJECT * a);

c_proto const void * OBJ_bsearch_(const void * key, const void * base, int num, int size, int (*cmp)(const void *, const void *));

c_fwd struct stack_st_X509_VERIFY_PARAM;

c_typedef int (*sk_X509_VERIFY_PARAM_compfunc)(const X509_VERIFY_PARAM *const *, const X509_VERIFY_PARAM *const *);

c_typedef void (*sk_X509_VERIFY_PARAM_freefunc)(X509_VERIFY_PARAM *);

c_typedef X509_VERIFY_PARAM * (*sk_X509_VERIFY_PARAM_copyfunc)(const X509_VERIFY_PARAM *);

c_fn static inline void sk_X509_VERIFY_PARAM_freefunc_thunk(OPENSSL_sk_freefunc freefunc_arg, void * ptr) {
  sk_X509_VERIFY_PARAM_freefunc freefunc = (sk_X509_VERIFY_PARAM_freefunc)freefunc_arg;
  freefunc((X509_VERIFY_PARAM *)ptr);
}

c_fn static inline void * sk_X509_VERIFY_PARAM_copyfunc_thunk(OPENSSL_sk_copyfunc copyfunc_arg, const void * ptr) {
  sk_X509_VERIFY_PARAM_copyfunc copyfunc = (sk_X509_VERIFY_PARAM_copyfunc)copyfunc_arg;
  return (void *)copyfunc((const X509_VERIFY_PARAM *)ptr);
}

c_fn static inline int sk_X509_VERIFY_PARAM_cmpfunc_thunk(int (*cmp)(const void *, const void *), const void * a, const void * b) {
  int (*realcmp)(const X509_VERIFY_PARAM *const *, const X509_VERIFY_PARAM *const *) = (int (*)(const X509_VERIFY_PARAM *const *, const X509_VERIFY_PARAM *const *))(cmp);
  const X509_VERIFY_PARAM *const * at = (const X509_VERIFY_PARAM *const *)a;
  const X509_VERIFY_PARAM *const * bt = (const X509_VERIFY_PARAM *const *)b;
  return realcmp(at, bt);
}

c_pp "__attribute__((unused))"
c_fn static inline X509_VERIFY_PARAM * ossl_check_X509_VERIFY_PARAM_type(X509_VERIFY_PARAM * ptr) {
  return ptr;
}

c_pp "__attribute__((unused))"
c_fn static inline const OPENSSL_STACK * ossl_check_const_X509_VERIFY_PARAM_sk_type(const struct stack_st_X509_VERIFY_PARAM * sk) {
  return (const OPENSSL_STACK *)sk;
}

c_pp "__attribute__((unused))"
c_fn static inline OPENSSL_STACK * ossl_check_X509_VERIFY_PARAM_sk_type(struct stack_st_X509_VERIFY_PARAM * sk) {
  return (OPENSSL_STACK *)sk;
}

c_pp "__attribute__((unused))"
c_fn static inline OPENSSL_sk_compfunc ossl_check_X509_VERIFY_PARAM_compfunc_type(sk_X509_VERIFY_PARAM_compfunc cmp) {
  return (OPENSSL_sk_compfunc)cmp;
}

c_pp "__attribute__((unused))"
c_fn static inline OPENSSL_sk_freefunc ossl_check_X509_VERIFY_PARAM_freefunc_type(sk_X509_VERIFY_PARAM_freefunc fr) {
  return (OPENSSL_sk_freefunc)fr;
}

c_proto int X509_TRUST_set(int * t, int trust);

c_proto void X509_VERIFY_PARAM_free(X509_VERIFY_PARAM * param);

c_proto int X509_VERIFY_PARAM_inherit(X509_VERIFY_PARAM * to, const X509_VERIFY_PARAM * from);

c_proto int X509_VERIFY_PARAM_set1_policies(X509_VERIFY_PARAM * param, struct stack_st_ASN1_OBJECT * policies);

c_proto int X509_VERIFY_PARAM_add1_host(X509_VERIFY_PARAM * param, const char * name, size_t namelen);

c_proto int X509_VERIFY_PARAM_add1_rfc822(X509_VERIFY_PARAM * param, const char * email, size_t len);

c_proto int X509_VERIFY_PARAM_add1_smtputf8(X509_VERIFY_PARAM * param, const char * email, size_t len);

c_proto int X509_VERIFY_PARAM_set1_ip(X509_VERIFY_PARAM * param, const uint8_t * ip, size_t iplen);

c_proto int X509_VERIFY_PARAM_add1_ip(X509_VERIFY_PARAM * param, const uint8_t * ip, size_t len);

c_proto int X509_PURPOSE_set(int * p, int purpose);

c_struct asn1_object_st {
  const char * sn;
  const char * ln;
  int nid;
  int length;
  const unsigned char * data;
  int flags;
};

c_proto int ossl_a2i_ipadd(unsigned char * ipout, const char * ipasc);

c_struct ossl_x509_buffer_st {
  const uint8_t * data;
  size_t len;
};

c_typedef struct ossl_x509_buffer_st X509_BUFFER;

c_fwd struct stack_st_X509_BUFFER;

c_typedef int (*sk_X509_BUFFER_compfunc)(const X509_BUFFER *const *, const X509_BUFFER *const *);

c_typedef void (*sk_X509_BUFFER_freefunc)(X509_BUFFER *);

c_typedef X509_BUFFER * (*sk_X509_BUFFER_copyfunc)(const X509_BUFFER *);

c_fn static inline void sk_X509_BUFFER_freefunc_thunk(OPENSSL_sk_freefunc freefunc_arg, void * ptr) {
  sk_X509_BUFFER_freefunc freefunc = (sk_X509_BUFFER_freefunc)freefunc_arg;
  freefunc((X509_BUFFER *)ptr);
}

c_fn static inline void * sk_X509_BUFFER_copyfunc_thunk(OPENSSL_sk_copyfunc copyfunc_arg, const void * ptr) {
  sk_X509_BUFFER_copyfunc copyfunc = (sk_X509_BUFFER_copyfunc)copyfunc_arg;
  return (void *)copyfunc((const X509_BUFFER *)ptr);
}

c_fn static inline int sk_X509_BUFFER_cmpfunc_thunk(int (*cmp)(const void *, const void *), const void * a, const void * b) {
  int (*realcmp)(const X509_BUFFER *const *, const X509_BUFFER *const *) = (int (*)(const X509_BUFFER *const *, const X509_BUFFER *const *))(cmp);
  const X509_BUFFER *const * at = (const X509_BUFFER *const *)a;
  const X509_BUFFER *const * bt = (const X509_BUFFER *const *)b;
  return realcmp(at, bt);
}

c_pp "__attribute__((unused))"
c_fn static inline X509_BUFFER * sk_X509_BUFFER_value(const struct stack_st_X509_BUFFER * sk, int idx) {
  return (X509_BUFFER *)OPENSSL_sk_value((const OPENSSL_STACK *)sk, idx);
}

c_pp "__attribute__((unused))"
c_fn static inline struct stack_st_X509_BUFFER * sk_X509_BUFFER_new(sk_X509_BUFFER_compfunc compare) {
  OPENSSL_STACK * ret = OPENSSL_sk_new((OPENSSL_sk_compfunc)compare);
  OPENSSL_sk_freefunc_thunk f_thunk;
  f_thunk = (OPENSSL_sk_freefunc_thunk)sk_X509_BUFFER_freefunc_thunk;
  OPENSSL_sk_set_cmp_thunks(ret, sk_X509_BUFFER_cmpfunc_thunk);
  OPENSSL_sk_set_copy_thunks(ret, sk_X509_BUFFER_copyfunc_thunk);
  return (struct stack_st_X509_BUFFER *)OPENSSL_sk_set_thunks(ret, f_thunk);
}

c_pp "__attribute__((unused))"
c_fn static inline int sk_X509_BUFFER_push(struct stack_st_X509_BUFFER * sk, X509_BUFFER * ptr) {
  return OPENSSL_sk_push((OPENSSL_STACK *)sk, (const void *)ptr);
}

c_pp "__attribute__((unused))"
c_fn static inline void sk_X509_BUFFER_pop_free(struct stack_st_X509_BUFFER * sk, sk_X509_BUFFER_freefunc freefunc) {
  OPENSSL_sk_freefunc_thunk f_thunk;
  f_thunk = (OPENSSL_sk_freefunc_thunk)sk_X509_BUFFER_freefunc_thunk;
  sk = (struct stack_st_X509_BUFFER *)OPENSSL_sk_set_thunks((OPENSSL_STACK *)sk, f_thunk);
  OPENSSL_sk_pop_free((OPENSSL_STACK *)sk, (OPENSSL_sk_freefunc)freefunc);
}

c_pp "__attribute__((unused))"
c_fn static inline struct stack_st_X509_BUFFER * sk_X509_BUFFER_deep_copy(const struct stack_st_X509_BUFFER * sk, sk_X509_BUFFER_copyfunc copyfunc, sk_X509_BUFFER_freefunc freefunc) {
  OPENSSL_STACK * ret = OPENSSL_sk_deep_copy((const OPENSSL_STACK *)sk, (OPENSSL_sk_copyfunc)copyfunc, (OPENSSL_sk_freefunc)freefunc);
  OPENSSL_sk_freefunc_thunk f_thunk;
  f_thunk = (OPENSSL_sk_freefunc_thunk)sk_X509_BUFFER_freefunc_thunk;
  OPENSSL_sk_set_cmp_thunks(ret, sk_X509_BUFFER_cmpfunc_thunk);
  OPENSSL_sk_set_copy_thunks(ret, sk_X509_BUFFER_copyfunc_thunk);
  return (struct stack_st_X509_BUFFER *)OPENSSL_sk_set_thunks(ret, f_thunk);
}

c_struct X509_VERIFY_PARAM_st {
  char * name;
  int64_t check_time;
  uint32_t inh_flags;
  unsigned long flags;
  int purpose;
  int trust;
  int depth;
  int auth_level;
  struct stack_st_ASN1_OBJECT * policies;
  struct stack_st_X509_BUFFER * hosts;
  int (*validate_host)(const char *, size_t);
  struct stack_st_X509_BUFFER * ips;
  int (*validate_ip)(const uint8_t *, size_t);
  struct stack_st_X509_BUFFER * rfc822s;
  int (*validate_rfc822)(const char *, size_t);
  struct stack_st_X509_BUFFER * smtputf8s;
  int (*validate_smtputf8)(const char *, size_t);
  unsigned int hostflags;
  char * peername;
};

c_typedef enum { OSSL_CHARSET_NONASCII, OSSL_CHARSET_ASCII, OSSL_CHARSET_ASCII_ALNUM } ossl_charset_t;

c_fn static X509_BUFFER * buffer_from_bytes(const uint8_t * bytes, size_t length) {
  X509_BUFFER * buf;
  if ((buf = CRYPTO_zalloc((sizeof((*buf))), "crypto/x509/x509_vpm.c", 38)) != ((void *)0) && (buf->data = CRYPTO_memdup((bytes), length, "crypto/x509/x509_vpm.c", 39)) != ((void *)0)) {
    buf->len = length;
  } else {
    CRYPTO_free(buf, "crypto/x509/x509_vpm.c", 42);
    buf = ((void *)0);
  }
  return buf;
}

c_fn static X509_BUFFER * buffer_from_string(const uint8_t * bytes, size_t length) {
  X509_BUFFER * buf;
  X509_BUFFER * ret = ((void *)0);
  uint8_t * data = ((void *)0);
  if ((buf = CRYPTO_zalloc((sizeof((*buf))), "crypto/x509/x509_vpm.c", 59)) == ((void *)0))
    goto err;
  if ((data = (uint8_t *)CRYPTO_strndup((char *)bytes, length, "crypto/x509/x509_vpm.c", 62)) == ((void *)0))
    goto err;
  if (strlen((char *)data) != length)
    goto err;
  ret = buf;
  buf = ((void *)0);
  ret->data = data;
  ret->len = length;
  data = ((void *)0);
  err:
  CRYPTO_free(buf, "crypto/x509/x509_vpm.c", 75);
  CRYPTO_free(data, "crypto/x509/x509_vpm.c", 76);
  return ret;
}

c_fn static X509_BUFFER * buffer_copy_bytes(const X509_BUFFER * b) {
  return buffer_from_bytes(b->data, b->len);
}

c_fn static X509_BUFFER * buffer_copy_string(const X509_BUFFER * b) {
  return buffer_from_string(b->data, b->len);
}

c_fn static void buffer_free(X509_BUFFER * b) {
  if (b == ((void *)0))
    return;
  CRYPTO_free((void *)b->data, "crypto/x509/x509_vpm.c", 95);
  CRYPTO_free(b, "crypto/x509/x509_vpm.c", 96);
}

c_fn static int replace_buffer_stack_bytes(struct stack_st_X509_BUFFER * * dest, struct stack_st_X509_BUFFER *const * src) {
  sk_X509_BUFFER_pop_free(*dest, buffer_free);
  *dest = ((void *)0);
  if (*src != ((void *)0)) {
    *dest = sk_X509_BUFFER_deep_copy(*src, buffer_copy_bytes, buffer_free);
    if (*dest == ((void *)0))
      return 0;
  }
  return 1;
}

c_fn static int replace_buffer_stack_string(struct stack_st_X509_BUFFER * * dest, struct stack_st_X509_BUFFER *const * src) {
  sk_X509_BUFFER_pop_free(*dest, buffer_free);
  *dest = ((void *)0);
  if (*src != ((void *)0)) {
    *dest = sk_X509_BUFFER_deep_copy(*src, buffer_copy_string, buffer_free);
    if (*dest == ((void *)0))
      return 0;
  }
  return 1;
}

c_fn static int buffer_cmp(const X509_BUFFER *const * a, const X509_BUFFER *const * b) {
  if ((*a)->len < (*b)->len)
    return -1;
  if ((*a)->len > (*b)->len)
    return 1;
  if ((*b)->len == 0)
    return 0;
  return memcmp((*a)->data, (*b)->data, (*b)->len);
}

c_fn static void clear_buffer_stack(struct stack_st_X509_BUFFER * * buffer_stack) {
  sk_X509_BUFFER_pop_free(*buffer_stack, buffer_free);
  *buffer_stack = ((void *)0);
}

c_fn static int add_bytes_to_buffer_stack(struct stack_st_X509_BUFFER * * buffer_stack, const uint8_t * name, size_t name_len) {
  struct stack_st_X509_BUFFER * tmp_stack = ((void *)0);
  X509_BUFFER * copy = ((void *)0);
  int ret = 0;
  if ((copy = buffer_from_bytes(name, name_len)) == ((void *)0))
    goto err;
  tmp_stack = *buffer_stack;
  if (tmp_stack == ((void *)0) && (tmp_stack = sk_X509_BUFFER_new(buffer_cmp)) == ((void *)0))
    goto err;
  if (!sk_X509_BUFFER_push(tmp_stack, copy))
    goto err;
  ret = 1;
  copy = ((void *)0);
  *buffer_stack = tmp_stack;
  tmp_stack = ((void *)0);
  err:
  sk_X509_BUFFER_pop_free(tmp_stack, buffer_free);
  buffer_free(copy);
  return ret;
}

c_fn static int add_string_to_buffer_stack(struct stack_st_X509_BUFFER * * buffer_stack, const uint8_t * name, size_t name_len) {
  struct stack_st_X509_BUFFER * tmp_stack = ((void *)0);
  X509_BUFFER * copy = ((void *)0);
  int ret = 0;
  if ((copy = buffer_from_string(name, name_len)) == ((void *)0))
    goto err;
  tmp_stack = *buffer_stack;
  if (tmp_stack == ((void *)0) && (tmp_stack = sk_X509_BUFFER_new(buffer_cmp)) == ((void *)0))
    goto err;
  if (!sk_X509_BUFFER_push(tmp_stack, copy))
    goto err;
  ret = 1;
  copy = ((void *)0);
  *buffer_stack = tmp_stack;
  tmp_stack = ((void *)0);
  err:
  sk_X509_BUFFER_pop_free(tmp_stack, buffer_free);
  buffer_free(copy);
  return ret;
}

c_fn static int validate_string_name(const char * name, size_t * name_len) {
  size_t len = *name_len;
  if (name == ((void *)0) || len == 0)
    return 0;
  if (name[len - 1] == '\x00')
    len.-;
  if (len == 0)
    return 0;
  if (memchr(name, '\x00', len) != ((void *)0))
    return 0;
  *name_len = len;
  return 1;
}

c_fn static int validate_ip_name(const uint8_t * name, size_t len) {
  if (name != ((void *)0) && (len == 4 || len == 16))
    return 1;
  return 0;
}

c_fn static ossl_charset_t ossl_name_charset(int c, ossl_charset_t charset) {
  if ((ossl_ctype_check((c), ((1 | 2) | 4))))
    return 1;
  if (((c) & ~127) == 0)
    return charset == OSSL_CHARSET_ASCII || charset == OSSL_CHARSET_NONASCII;
  return charset == OSSL_CHARSET_NONASCII;
}

c_fn static int is_label_ok(int c, ossl_charset_t charset) {
  if (!ossl_name_charset(c, charset) && c != '_')
    return 0;
  else
    return c != '.' && c != '-';
}

c_fn static int validate_hostname_part(const char * name, size_t len, ossl_charset_t charset) {
  size_t i;
  size_t part_len;
  char c;
  char prev;
  if (len < 2 || len > 256)
    return 0;
  part_len = 0;
  prev = '\x00';
  for (i = 0; i < len; i++) {
    c = name[i];
    if (c == '.') {
      if (part_len == 0 && i != 0)
        return 0;
      if (prev == '-')
        return 0;
      part_len = 0;
    } else {
      if (part_len == 0 && c == '-') {
        return 0;
      }
      if (!is_label_ok(c, charset) && c != '-')
        return 0;
      part_len++;
    }
    if (part_len > 63)
      return 0;
    prev = c;
  }
  if (prev == '.' || prev == '-')
    return 0;
  return 1;
}

c_fn static int validate_local_part(const char * name, size_t len, ossl_charset_t * out_charset) {
  ossl_charset_t charset = OSSL_CHARSET_ASCII;
  size_t i;
  for (i = 0; i < len; i++) {
    if (name[i] == '\x00')
      return 0;
    if (!(((name[i]) & ~127) == 0))
      charset = OSSL_CHARSET_NONASCII;
  }
  *out_charset = charset;
  return 1;
}

c_fn static int validate_email_name(const char * name, size_t len, int rfc822) {
  size_t dns_len;
  size_t local_len;
  const char * at;
  const char * next;
  const char * dnsname;
  ossl_charset_t local_charset;
  if (len > 320)
    goto err;
  if ((at = memchr(name, '@', len)) == ((void *)0))
    goto err;
  while ((next = memchr(at + 1, '@', len - (at - name + 1))) != ((void *)0))
    at = next;
  local_len = at - name;
  if (local_len > 64)
    goto err;
  if (!validate_local_part(name, local_len, &local_charset))
    goto err;
  if (rfc822 && local_charset == OSSL_CHARSET_NONASCII)
    goto err;
  if (!rfc822 && local_charset == OSSL_CHARSET_ASCII)
    goto err;
  dnsname = at + 1;
  dns_len = len - local_len - 1;
  if (rfc822)
    return validate_hostname_part(dnsname, dns_len, OSSL_CHARSET_ASCII_ALNUM);
  return validate_hostname_part(dnsname, dns_len, OSSL_CHARSET_NONASCII);
  err:
  (ERR_new(), ERR_set_debug("crypto/x509/x509_vpm.c", 368, __func__), ERR_set_error)((11), ((262 | (2 << 18L))), ((void *)0));
  return 0;
}

c_fn X509_VERIFY_PARAM * X509_VERIFY_PARAM_new(void) {
  X509_VERIFY_PARAM * param;
  param = CRYPTO_zalloc((sizeof((*param))), "crypto/x509/x509_vpm.c", 376);
  if (param == ((void *)0))
    return ((void *)0);
  param->trust = 0;
  param->depth = -1;
  param->auth_level = -1;
  return param;
}

c_fn void X509_VERIFY_PARAM_free(X509_VERIFY_PARAM * param) {
  if (param == ((void *)0))
    return;
  OPENSSL_sk_pop_free(ossl_check_ASN1_OBJECT_sk_type(param->policies), ossl_check_ASN1_OBJECT_freefunc_type(ASN1_OBJECT_free));
  clear_buffer_stack(&param->hosts);
  clear_buffer_stack(&param->ips);
  clear_buffer_stack(&param->rfc822s);
  clear_buffer_stack(&param->smtputf8s);
  CRYPTO_free(param->name, "crypto/x509/x509_vpm.c", 395);
  CRYPTO_free(param->peername, "crypto/x509/x509_vpm.c", 396);
  CRYPTO_free(param, "crypto/x509/x509_vpm.c", 397);
}

c_fn int X509_VERIFY_PARAM_inherit(X509_VERIFY_PARAM * dest, const X509_VERIFY_PARAM * src) {
  unsigned long inh_flags;
  int to_default;
  int to_overwrite;
  if (src == ((void *)0))
    return 1;
  inh_flags = dest->inh_flags | src->inh_flags;
  if ((inh_flags & 16) != 0)
    dest->inh_flags = 0;
  if ((inh_flags & 8) != 0)
    return 1;
  to_default = (inh_flags & 1) != 0;
  to_overwrite = (inh_flags & 2) != 0;
  if ((to_overwrite || (src->purpose != 0 && (to_default || dest->purpose == 0))))
    dest->purpose = src->purpose;
  ;
  if ((to_overwrite || (src->trust != 0 && (to_default || dest->trust == 0))))
    dest->trust = src->trust;
  ;
  if ((to_overwrite || (src->depth != -1 && (to_default || dest->depth == -1))))
    dest->depth = src->depth;
  ;
  if ((to_overwrite || (src->auth_level != -1 && (to_default || dest->auth_level == -1))))
    dest->auth_level = src->auth_level;
  ;
  if (to_overwrite || (dest->flags & 2) == 0) {
    dest->check_time = src->check_time;
    dest->flags &= ~2;
  }
  if ((inh_flags & 4) != 0)
    dest->flags = 0;
  dest->flags |= src->flags;
  if ((to_overwrite || (src->policies != ((void *)0) && (to_default || dest->policies == ((void *)0))))) {
    if (!X509_VERIFY_PARAM_set1_policies(dest, src->policies))
      return 0;
  }
  if ((to_overwrite || (src->hostflags != 0 && (to_default || dest->hostflags == 0))))
    dest->hostflags = src->hostflags;
  ;
  if ((to_overwrite || (src->hosts != ((void *)0) && (to_default || dest->hosts == ((void *)0))))) {
    if (!replace_buffer_stack_string(&dest->hosts, &src->hosts))
      return 0;
  }
  if ((to_overwrite || (src->validate_host != ((void *)0) && (to_default || dest->validate_host == ((void *)0)))))
    dest->validate_host = src->validate_host;
  ;
  if ((to_overwrite || (src->ips != ((void *)0) && (to_default || dest->ips == ((void *)0))))) {
    if (!replace_buffer_stack_bytes(&dest->ips, &src->ips))
      return 0;
  }
  if ((to_overwrite || (src->validate_ip != ((void *)0) && (to_default || dest->validate_ip == ((void *)0)))))
    dest->validate_ip = src->validate_ip;
  ;
  if ((to_overwrite || (src->rfc822s != ((void *)0) && (to_default || dest->rfc822s == ((void *)0))))) {
    if (!replace_buffer_stack_string(&dest->rfc822s, &src->rfc822s))
      return 0;
  }
  if ((to_overwrite || (src->validate_rfc822 != ((void *)0) && (to_default || dest->validate_rfc822 == ((void *)0)))))
    dest->validate_rfc822 = src->validate_rfc822;
  ;
  if ((to_overwrite || (src->smtputf8s != ((void *)0) && (to_default || dest->smtputf8s == ((void *)0))))) {
    if (!replace_buffer_stack_string(&dest->smtputf8s, &src->smtputf8s))
      return 0;
  }
  if ((to_overwrite || (src->validate_smtputf8 != ((void *)0) && (to_default || dest->validate_smtputf8 == ((void *)0)))))
    dest->validate_smtputf8 = src->validate_smtputf8;
  ;
  return 1;
}

c_fn int X509_VERIFY_PARAM_set1(X509_VERIFY_PARAM * to, const X509_VERIFY_PARAM * from) {
  unsigned long save_flags;
  int ret;
  if (to == ((void *)0)) {
    (ERR_new(), ERR_set_debug("crypto/x509/x509_vpm.c", 521, __func__), ERR_set_error)((11), ((258 | ((1 << 18L) | (2 << 18L)))), ((void *)0));
    return 0;
  }
  save_flags = to->inh_flags;
  to->inh_flags |= 1;
  ret = X509_VERIFY_PARAM_inherit(to, from);
  to->inh_flags = save_flags;
  return ret;
}

c_fn int X509_VERIFY_PARAM_set1_name(X509_VERIFY_PARAM * param, const char * name) {
  char * copy = ((void *)0);
  if (name != ((void *)0)) {
    copy = CRYPTO_strdup(name, "crypto/x509/x509_vpm.c", 536);
    if (copy == ((void *)0))
      return 0;
  }
  CRYPTO_free(param->name, "crypto/x509/x509_vpm.c", 540);
  param->name = copy;
  return param->name != ((void *)0);
}

c_fn int X509_VERIFY_PARAM_set_flags(X509_VERIFY_PARAM * param, unsigned long flags) {
  param->flags |= flags;
  if ((flags & (128 | 256 | 512 | 1024)) != 0)
    param->flags |= 128;
  return 1;
}

c_fn int X509_VERIFY_PARAM_clear_flags(X509_VERIFY_PARAM * param, unsigned long flags) {
  param->flags &= ~flags;
  return 1;
}

c_fn unsigned long X509_VERIFY_PARAM_get_flags(const X509_VERIFY_PARAM * param) {
  return param->flags;
}

c_fn uint32_t X509_VERIFY_PARAM_get_inh_flags(const X509_VERIFY_PARAM * param) {
  return param->inh_flags;
}

c_fn int X509_VERIFY_PARAM_set_inh_flags(X509_VERIFY_PARAM * param, uint32_t flags) {
  param->inh_flags = flags;
  return 1;
}

c_fn int X509_VERIFY_PARAM_set_purpose(X509_VERIFY_PARAM * param, int purpose) {
  return X509_PURPOSE_set(&param->purpose, purpose);
}

c_fn int X509_VERIFY_PARAM_get_purpose(const X509_VERIFY_PARAM * param) {
  return param->purpose;
}

c_fn int X509_VERIFY_PARAM_set_trust(X509_VERIFY_PARAM * param, int trust) {
  return X509_TRUST_set(&param->trust, trust);
}

c_fn void X509_VERIFY_PARAM_set_depth(X509_VERIFY_PARAM * param, int depth) {
  param->depth = depth;
}

c_fn void X509_VERIFY_PARAM_set_auth_level(X509_VERIFY_PARAM * param, int auth_level) {
  param->auth_level = auth_level;
}

c_fn time_t X509_VERIFY_PARAM_get_time(const X509_VERIFY_PARAM * param) {
  return (time_t)param->check_time;
}

c_fn void X509_VERIFY_PARAM_set_time(X509_VERIFY_PARAM * param, time_t t) {
  param->check_time = (int64_t)t;
  param->flags |= 2;
}

c_fn void ossl_x509_verify_param_set_time_posix(X509_VERIFY_PARAM * param, int64_t t) {
  param->check_time = t;
  param->flags |= 2;
}

c_fn int X509_VERIFY_PARAM_add0_policy(X509_VERIFY_PARAM * param, ASN1_OBJECT * policy) {
  if (param->policies == ((void *)0)) {
    param->policies = ((struct stack_st_ASN1_OBJECT *)OPENSSL_sk_set_thunks(OPENSSL_sk_set_copy_thunks(OPENSSL_sk_set_cmp_thunks(OPENSSL_sk_new_null(), sk_ASN1_OBJECT_cmpfunc_thunk), sk_ASN1_OBJECT_copyfunc_thunk), sk_ASN1_OBJECT_freefunc_thunk));
    if (param->policies == ((void *)0))
      return 0;
  }
  if (OPENSSL_sk_push(ossl_check_ASN1_OBJECT_sk_type(param->policies), ossl_check_ASN1_OBJECT_type(policy)) <= 0)
    return 0;
  return 1;
}

c_fn int X509_VERIFY_PARAM_set1_policies(X509_VERIFY_PARAM * param, struct stack_st_ASN1_OBJECT * policies) {
  int i;
  ASN1_OBJECT * oid;
  ASN1_OBJECT * doid;
  if (param == ((void *)0)) {
    (ERR_new(), ERR_set_debug("crypto/x509/x509_vpm.c", 641, __func__), ERR_set_error)((11), ((258 | ((1 << 18L) | (2 << 18L)))), ((void *)0));
    return 0;
  }
  OPENSSL_sk_pop_free(ossl_check_ASN1_OBJECT_sk_type(param->policies), ossl_check_ASN1_OBJECT_freefunc_type(ASN1_OBJECT_free));
  if (policies == ((void *)0)) {
    param->policies = ((void *)0);
    return 1;
  }
  param->policies = ((struct stack_st_ASN1_OBJECT *)OPENSSL_sk_set_thunks(OPENSSL_sk_set_copy_thunks(OPENSSL_sk_set_cmp_thunks(OPENSSL_sk_new_null(), sk_ASN1_OBJECT_cmpfunc_thunk), sk_ASN1_OBJECT_copyfunc_thunk), sk_ASN1_OBJECT_freefunc_thunk));
  if (param->policies == ((void *)0))
    return 0;
  for (i = 0; i < OPENSSL_sk_num(ossl_check_const_ASN1_OBJECT_sk_type(policies)); i++) {
    oid = ((ASN1_OBJECT *)OPENSSL_sk_value(ossl_check_const_ASN1_OBJECT_sk_type(policies), (i)));
    doid = OBJ_dup(oid);
    if (doid == ((void *)0))
      return 0;
    if (!OPENSSL_sk_push(ossl_check_ASN1_OBJECT_sk_type(param->policies), ossl_check_ASN1_OBJECT_type(doid))) {
      ASN1_OBJECT_free(doid);
      return 0;
    }
  }
  param->flags |= 128;
  return 1;
}

c_fn char * X509_VERIFY_PARAM_get0_host(X509_VERIFY_PARAM * param, int idx) {
  X509_BUFFER * buf = sk_X509_BUFFER_value(param->hosts, idx);
  return (buf != ((void *)0)) ? (char *)buf->data : ((void *)0);
}

c_fn int X509_VERIFY_PARAM_set1_host(X509_VERIFY_PARAM * param, const char * dnsname, size_t len) {
  struct stack_st_X509_BUFFER * old = param->hosts;
  int ret = 1;
  param->hosts = ((void *)0);
  if (dnsname != ((void *)0)) {
    if (len == 0)
      len = strlen(dnsname);
    if (len != 0)
      ret = X509_VERIFY_PARAM_add1_host(param, dnsname, len);
  }
  clear_buffer_stack(&old);
  return ret;
}

c_fn int X509_VERIFY_PARAM_add1_host(X509_VERIFY_PARAM * param, const char * dnsname, size_t len) {
  if (dnsname == ((void *)0))
    return 1;
  if (len == 0)
    len = strlen(dnsname);
  if (len == 0)
    return 1;
  if (!validate_string_name(dnsname, &len))
    return 0;
  if (param->validate_host != ((void *)0)) {
    if (!param->validate_host(dnsname, len))
      return 0;
  } else {
    if (!validate_hostname_part(dnsname, len, OSSL_CHARSET_ASCII_ALNUM))
      return 0;
  }
  return add_string_to_buffer_stack(&param->hosts, (const uint8_t *)dnsname, len);
}

c_fn void X509_VERIFY_PARAM_set1_host_input_validation(X509_VERIFY_PARAM * param, int (*validate_host)(const char *, size_t)) {
  param->validate_host = validate_host;
}

c_fn int X509_VERIFY_PARAM_set1_ip(X509_VERIFY_PARAM * param, const uint8_t * ip, size_t len) {
  struct stack_st_X509_BUFFER * old = param->ips;
  int ret = 1;
  param->ips = ((void *)0);
  if (ip != ((void *)0))
    ret = X509_VERIFY_PARAM_add1_ip(param, ip, len);
  clear_buffer_stack(&old);
  return ret;
}

c_fn int X509_VERIFY_PARAM_add1_ip(X509_VERIFY_PARAM * param, const uint8_t * ip, size_t len) {
  if (param->validate_ip != ((void *)0)) {
    if (!param->validate_ip(ip, len))
      return 0;
  } else {
    if (!validate_ip_name(ip, len))
      return 0;
  }
  return add_bytes_to_buffer_stack(&param->ips, ip, len);
}

c_fn void X509_VERIFY_PARAM_set1_ip_input_validation(X509_VERIFY_PARAM * param, int (*validate_ip)(const uint8_t *, size_t)) {
  param->validate_ip = validate_ip;
}

c_fn char * X509_VERIFY_PARAM_get0_email(X509_VERIFY_PARAM * param) {
  X509_BUFFER * buf = sk_X509_BUFFER_value(param->rfc822s, 0);
  if ((buf = sk_X509_BUFFER_value(param->rfc822s, 0)) != ((void *)0) || (buf = sk_X509_BUFFER_value(param->smtputf8s, 0)) != ((void *)0))
    return (char *)buf->data;
  return ((void *)0);
}

c_fn int X509_VERIFY_PARAM_set1_email(X509_VERIFY_PARAM * param, const char * email, size_t len) {
  struct stack_st_X509_BUFFER * old_utf8 = param->smtputf8s;
  struct stack_st_X509_BUFFER * old_rfc = param->rfc822s;
  int ret = 0;
  param->smtputf8s = ((void *)0);
  param->rfc822s = ((void *)0);
  if (email == ((void *)0)) {
    ret = 1;
  } else {
    if (X509_VERIFY_PARAM_add1_smtputf8(param, email, len))
      ret = 1;
    if (X509_VERIFY_PARAM_add1_rfc822(param, email, len))
      ret = 1;
  }
  clear_buffer_stack(&old_utf8);
  clear_buffer_stack(&old_rfc);
  return ret;
}

c_fn int X509_VERIFY_PARAM_set1_smtputf8(X509_VERIFY_PARAM * param, const char * email, size_t len) {
  struct stack_st_X509_BUFFER * old = param->smtputf8s;
  int ret = 1;
  param->smtputf8s = ((void *)0);
  if (email != ((void *)0))
    ret = X509_VERIFY_PARAM_add1_smtputf8(param, email, len);
  clear_buffer_stack(&old);
  return ret;
}

c_fn int X509_VERIFY_PARAM_add1_smtputf8(X509_VERIFY_PARAM * param, const char * email, size_t len) {
  if (len == 0)
    len = strlen(email);
  if (!validate_string_name(email, &len))
    return 0;
  if (param->validate_smtputf8 != ((void *)0)) {
    if (!param->validate_smtputf8(email, len))
      return 0;
  } else {
    if (!validate_email_name(email, len, 0))
      return 0;
  }
  return add_string_to_buffer_stack(&param->smtputf8s, (const uint8_t *)email, len);
}

c_fn void X509_VERIFY_PARAM_set1_smtputf8_input_validation(X509_VERIFY_PARAM * param, int (*validate_smtputf8)(const char *, size_t)) {
  param->validate_smtputf8 = validate_smtputf8;
}

c_fn int X509_VERIFY_PARAM_set1_rfc822(X509_VERIFY_PARAM * param, const char * email, size_t len) {
  struct stack_st_X509_BUFFER * old = param->rfc822s;
  int ret = 1;
  param->rfc822s = ((void *)0);
  if (email != ((void *)0))
    ret = X509_VERIFY_PARAM_add1_rfc822(param, email, len);
  clear_buffer_stack(&old);
  return ret;
}

c_fn int X509_VERIFY_PARAM_add1_rfc822(X509_VERIFY_PARAM * param, const char * email, size_t len) {
  if (len == 0)
    len = strlen(email);
  if (!validate_string_name(email, &len))
    return 0;
  if (param->validate_rfc822 != ((void *)0)) {
    if (!param->validate_rfc822(email, len))
      return 0;
  } else {
    if (!validate_email_name(email, len, 1))
      return 0;
  }
  return add_string_to_buffer_stack(&param->rfc822s, (const uint8_t *)email, len);
}

c_fn void X509_VERIFY_PARAM_set1_rfc822_input_validation(X509_VERIFY_PARAM * param, int (*validate_rfc822)(const char *, size_t)) {
  param->validate_rfc822 = validate_rfc822;
}

c_fn void X509_VERIFY_PARAM_set_hostflags(X509_VERIFY_PARAM * param, unsigned int flags) {
  param->hostflags = flags;
}

c_fn unsigned int X509_VERIFY_PARAM_get_hostflags(const X509_VERIFY_PARAM * param) {
  return param->hostflags;
}

c_fn char * X509_VERIFY_PARAM_get0_peername(const X509_VERIFY_PARAM * param) {
  return param->peername;
}

c_fn void X509_VERIFY_PARAM_move_peername(X509_VERIFY_PARAM * to, X509_VERIFY_PARAM * from) {
  char * peername = (from != ((void *)0)) ? from->peername : ((void *)0);
  if (to->peername != peername) {
    CRYPTO_free(to->peername, "crypto/x509/x509_vpm.c", 888);
    to->peername = peername;
  }
  if (from != ((void *)0))
    from->peername = ((void *)0);
}

c_fn static const unsigned char * int_X509_VERIFY_PARAM_get0_ip(X509_VERIFY_PARAM * param, size_t * plen, size_t idx) {
  X509_BUFFER * buf;
  if (idx > 2147483647)
    return ((void *)0);
  if (param == ((void *)0) || param->ips == ((void *)0)) {
    (ERR_new(), ERR_set_debug("crypto/x509/x509_vpm.c", 903, __func__), ERR_set_error)((11), ((258 | ((1 << 18L) | (2 << 18L)))), ((void *)0));
    return ((void *)0);
  }
  buf = sk_X509_BUFFER_value(param->ips, (int)idx);
  if (buf != ((void *)0)) {
    if (plen != ((void *)0))
      *plen = buf->len;
    return (unsigned char *)buf->data;
  }
  return ((void *)0);
}

c_fn char * X509_VERIFY_PARAM_get1_ip_asc(X509_VERIFY_PARAM * param) {
  size_t iplen;
  const unsigned char * ip = int_X509_VERIFY_PARAM_get0_ip(param, &iplen, 0);
  return ip == ((void *)0) ? ((void *)0) : ossl_ipaddr_to_asc(ip, (int)iplen);
}

c_fn int X509_VERIFY_PARAM_set1_ip_asc(X509_VERIFY_PARAM * param, const char * ipasc) {
  unsigned char ipout[16];
  size_t iplen;
  if (ipasc == ((void *)0))
    return X509_VERIFY_PARAM_set1_ip(param, ((void *)0), 0);
  if ((iplen = (size_t)ossl_a2i_ipadd(ipout, ipasc)) == 0)
    return 0;
  return X509_VERIFY_PARAM_set1_ip(param, ipout, iplen);
}

c_fn int X509_VERIFY_PARAM_add1_ip_asc(X509_VERIFY_PARAM * param, const char * ipasc) {
  unsigned char ipout[16];
  size_t iplen;
  if ((iplen = (size_t)ossl_a2i_ipadd(ipout, ipasc)) == 0)
    return 0;
  return X509_VERIFY_PARAM_add1_ip(param, ipout, iplen);
}

c_fn int X509_VERIFY_PARAM_get_depth(const X509_VERIFY_PARAM * param) {
  return param->depth;
}

c_fn int X509_VERIFY_PARAM_get_auth_level(const X509_VERIFY_PARAM * param) {
  return param->auth_level;
}

c_fn const char * X509_VERIFY_PARAM_get0_name(const X509_VERIFY_PARAM * param) {
  return param->name;
}

c_global static const X509_VERIFY_PARAM default_table[7] = { { "code_sign", 0, 0, 0, 10, 5, -1, -1 }, { "default", 0, 0, 32768, 0, 0, 100, -1 }, { "pkcs7", 0, 0, 0, 4, 4, -1, -1 }, { "smime_encrypt", 0, 0, 0, 5, 4, -1, -1 }, { "smime_sign", 0, 0, 0, 4, 4, -1, -1 }, { "ssl_client", 0, 0, 0, 1, 2, -1, -1 }, { "ssl_server", 0, 0, 0, 2, 3, -1, -1 } };

c_global static struct stack_st_X509_VERIFY_PARAM * param_table = ((void *)0);

c_fn static int table_cmp(const X509_VERIFY_PARAM * a, const X509_VERIFY_PARAM * b) {
  return strcmp(a->name, b->name);
}

c_proto static int table_cmp_BSEARCH_CMP_FN(const void * arg0, const void * arg1);

c_proto static X509_VERIFY_PARAM * OBJ_bsearch_table(X509_VERIFY_PARAM * key, const X509_VERIFY_PARAM * base, int num);

c_fn static int table_cmp_BSEARCH_CMP_FN(const void * a_, const void * b_) {
  const X509_VERIFY_PARAM * a = a_;
  const X509_VERIFY_PARAM * b = b_;
  return table_cmp(a, b);
}

c_fn static X509_VERIFY_PARAM * OBJ_bsearch_table(X509_VERIFY_PARAM * key, const X509_VERIFY_PARAM * base, int num) {
  return (X509_VERIFY_PARAM *)OBJ_bsearch_(key, base, num, (sizeof(X509_VERIFY_PARAM)), table_cmp_BSEARCH_CMP_FN);
}

c_proto extern void dummy_prototype(void);

c_fn static int param_cmp(const X509_VERIFY_PARAM *const * a, const X509_VERIFY_PARAM *const * b) {
  return strcmp((*a)->name, (*b)->name);
}

c_fn int X509_VERIFY_PARAM_add0_table(X509_VERIFY_PARAM * param) {
  int idx;
  X509_VERIFY_PARAM * ptmp;
  if (param->name == ((void *)0))
    return 0;
  if (param_table == ((void *)0)) {
    param_table = ((struct stack_st_X509_VERIFY_PARAM *)OPENSSL_sk_set_thunks(OPENSSL_sk_set_copy_thunks(OPENSSL_sk_set_cmp_thunks(OPENSSL_sk_new(ossl_check_X509_VERIFY_PARAM_compfunc_type(param_cmp)), sk_X509_VERIFY_PARAM_cmpfunc_thunk), sk_X509_VERIFY_PARAM_copyfunc_thunk), sk_X509_VERIFY_PARAM_freefunc_thunk));
    if (param_table == ((void *)0))
      return 0;
  } else {
    idx = OPENSSL_sk_find(ossl_check_X509_VERIFY_PARAM_sk_type(param_table), ossl_check_X509_VERIFY_PARAM_type(param));
    if (idx >= 0) {
      ptmp = ((X509_VERIFY_PARAM *)OPENSSL_sk_value(ossl_check_const_X509_VERIFY_PARAM_sk_type(param_table), (idx)));
      if (ptmp == param)
        return 1;
      ptmp = ((X509_VERIFY_PARAM *)OPENSSL_sk_delete(ossl_check_X509_VERIFY_PARAM_sk_type(param_table), (idx)));
      X509_VERIFY_PARAM_free(ptmp);
    }
  }
  if (OPENSSL_sk_push(ossl_check_X509_VERIFY_PARAM_sk_type(param_table), ossl_check_X509_VERIFY_PARAM_type(param)) <= 0)
    return 0;
  return 1;
}

c_fn int X509_VERIFY_PARAM_get_count(void) {
  int num = ((sizeof((default_table))) / (sizeof(((default_table)[0]))));
  if (param_table != ((void *)0))
    num += OPENSSL_sk_num(ossl_check_const_X509_VERIFY_PARAM_sk_type(param_table));
  return num;
}

c_fn const X509_VERIFY_PARAM * X509_VERIFY_PARAM_get0(int id) {
  int num = ((sizeof((default_table))) / (sizeof(((default_table)[0]))));
  if (id < 0) {
    (ERR_new(), ERR_set_debug("crypto/x509/x509_vpm.c", 1076, __func__), ERR_set_error)((11), ((262 | (2 << 18L))), ((void *)0));
    return ((void *)0);
  }
  if (id < num)
    return default_table + id;
  return ((X509_VERIFY_PARAM *)OPENSSL_sk_value(ossl_check_const_X509_VERIFY_PARAM_sk_type(param_table), (id - num)));
}

c_fn const X509_VERIFY_PARAM * X509_VERIFY_PARAM_lookup(const char * name) {
  int idx;
  X509_VERIFY_PARAM pm;
  pm.name = (char *)name;
  if (param_table != ((void *)0)) {
    OPENSSL_sk_sort(ossl_check_X509_VERIFY_PARAM_sk_type(param_table));
    idx = OPENSSL_sk_find(ossl_check_X509_VERIFY_PARAM_sk_type(param_table), ossl_check_X509_VERIFY_PARAM_type(&pm));
    if (idx >= 0)
      return ((X509_VERIFY_PARAM *)OPENSSL_sk_value(ossl_check_const_X509_VERIFY_PARAM_sk_type(param_table), (idx)));
  }
  return OBJ_bsearch_table(&pm, default_table, ((sizeof((default_table))) / (sizeof(((default_table)[0])))));
}

c_fn void X509_VERIFY_PARAM_table_cleanup(void) {
  OPENSSL_sk_pop_free(ossl_check_X509_VERIFY_PARAM_sk_type(param_table), ossl_check_X509_VERIFY_PARAM_freefunc_type(X509_VERIFY_PARAM_free));
  param_table = ((void *)0);
}

c_tu_end sourceTU

end OpenSSL.CryptoX509.X509Vpm
