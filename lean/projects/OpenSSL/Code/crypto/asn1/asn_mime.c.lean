import C99.DSL

set_option maxRecDepth 2000000
set_option maxHeartbeats 0

namespace OpenSSL.CryptoAsn1.AsnMime

open C99

c_tu_begin sourceTU "crypto/asn1/asn_mime.c"


c_typedef unsigned long size_t;

c_typedef unsigned long __uint64_t;

c_typedef __uint64_t uint64_t;

c_proto int ossl_ctype_check(int c, unsigned int mask);

c_proto int ossl_tolower(int c);

c_pp "extern int strcmp(const char *, const char *) __attribute__((nothrow, pure, nonnull(1, 2)));"
c_proto extern int strcmp(const char * __s1, const char * __s2);

c_pp "extern int strncmp(const char *, const char *, size_t) __attribute__((nothrow, pure, nonnull(1, 2)));"
c_proto extern int strncmp(const char * __s1, const char * __s2, size_t __n);

c_pp "extern unsigned long strlen(const char *) __attribute__((nothrow, pure, nonnull(1)));"
c_proto extern unsigned long strlen(const char * __s);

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

c_proto void OPENSSL_sk_free(OPENSSL_STACK * arg0);

c_proto void OPENSSL_sk_pop_free(OPENSSL_STACK * st, OPENSSL_sk_freefunc func);

c_proto int OPENSSL_sk_find(const OPENSSL_STACK * st, const void * data);

c_proto int OPENSSL_sk_push(OPENSSL_STACK * st, const void * data);

c_proto void OPENSSL_sk_sort(OPENSSL_STACK * st);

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

c_fwd struct ASN1_ITEM_st;

c_typedef struct ASN1_ITEM_st ASN1_ITEM;

c_fwd struct bio_st;

c_typedef struct bio_st BIO;

c_fwd struct X509_algor_st;

c_typedef struct X509_algor_st X509_ALGOR;

c_fwd struct ossl_lib_ctx_st;

c_typedef struct ossl_lib_ctx_st OSSL_LIB_CTX;

c_pp "void * CRYPTO_malloc(size_t, const char *, int) __attribute__((malloc));"
c_proto void * CRYPTO_malloc(size_t num, const char * file, int line);

c_proto char * CRYPTO_strdup(const char * str, const char * file, int line);

c_proto void CRYPTO_free(void * ptr, const char * file, int line);

c_fwd union bio_addr_st;

c_typedef union bio_addr_st BIO_ADDR;

c_fwd struct bio_method_st;

c_typedef struct bio_method_st BIO_METHOD;

c_typedef_fn int BIO_info_cb(BIO *, int, int);

c_fwd struct stack_st_BIO;

c_typedef void (*sk_BIO_freefunc)(BIO *);

c_typedef BIO * (*sk_BIO_copyfunc)(const BIO *);

c_fn static inline void sk_BIO_freefunc_thunk(OPENSSL_sk_freefunc freefunc_arg, void * ptr) {
  sk_BIO_freefunc freefunc = (sk_BIO_freefunc)freefunc_arg;
  freefunc((BIO *)ptr);
}

c_fn static inline void * sk_BIO_copyfunc_thunk(OPENSSL_sk_copyfunc copyfunc_arg, const void * ptr) {
  sk_BIO_copyfunc copyfunc = (sk_BIO_copyfunc)copyfunc_arg;
  return (void *)copyfunc((const BIO *)ptr);
}

c_fn static inline int sk_BIO_cmpfunc_thunk(int (*cmp)(const void *, const void *), const void * a, const void * b) {
  int (*realcmp)(const BIO *const *, const BIO *const *) = (int (*)(const BIO *const *, const BIO *const *))(cmp);
  const BIO *const * at = (const BIO *const *)a;
  const BIO *const * bt = (const BIO *const *)b;
  return realcmp(at, bt);
}

c_pp "__attribute__((unused))"
c_fn static inline BIO * ossl_check_BIO_type(BIO * ptr) {
  return ptr;
}

c_pp "__attribute__((unused))"
c_fn static inline const OPENSSL_STACK * ossl_check_const_BIO_sk_type(const struct stack_st_BIO * sk) {
  return (const OPENSSL_STACK *)sk;
}

c_pp "__attribute__((unused))"
c_fn static inline OPENSSL_STACK * ossl_check_BIO_sk_type(struct stack_st_BIO * sk) {
  return (OPENSSL_STACK *)sk;
}

c_pp "__attribute__((unused))"
c_fn static inline OPENSSL_sk_freefunc ossl_check_BIO_freefunc_type(sk_BIO_freefunc fr) {
  return (OPENSSL_sk_freefunc)fr;
}

c_struct bio_msg_st {
  void * data;
  size_t data_len;
  BIO_ADDR * peer;
  BIO_ADDR * local;
  uint64_t flags;
};

c_typedef struct bio_msg_st BIO_MSG;

c_proto BIO * BIO_new(const BIO_METHOD * type);

c_proto int BIO_free(BIO * a);

c_proto void BIO_vfree(BIO * a);

c_proto int BIO_read(BIO * b, void * data, int dlen);

c_proto int BIO_gets(BIO * bp, char * buf, int size);

c_proto int BIO_get_line(BIO * bio, char * buf, int size);

c_proto int BIO_write(BIO * b, const void * data, int dlen);

c_proto int BIO_puts(BIO * bp, const char * buf);

c_proto long BIO_ctrl(BIO * bp, int cmd, long larg, void * parg);

c_proto BIO * BIO_push(BIO * b, BIO * append);

c_proto BIO * BIO_pop(BIO * b);

c_proto const BIO_METHOD * BIO_s_mem(void);

c_proto const BIO_METHOD * BIO_f_buffer(void);

c_proto int BIO_printf(BIO * bio, const char * format, ...);

c_fwd struct stack_st_X509_ALGOR;

c_pp "__attribute__((unused))"
c_fn static inline const OPENSSL_STACK * ossl_check_const_X509_ALGOR_sk_type(const struct stack_st_X509_ALGOR * sk) {
  return (const OPENSSL_STACK *)sk;
}

c_fwd struct ASN1_TEMPLATE_st;

c_typedef struct ASN1_TEMPLATE_st ASN1_TEMPLATE;

c_fwd struct ASN1_VALUE_st;

c_typedef struct ASN1_VALUE_st ASN1_VALUE;

c_typedef_fn const ASN1_ITEM * ASN1_ITEM_EXP(void);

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

c_proto void * ASN1_item_d2i_bio_ex(const ASN1_ITEM * it, BIO * in, void * pval, OSSL_LIB_CTX * libctx, const char * propq);

c_proto int ASN1_item_i2d_bio(const ASN1_ITEM * it, BIO * out, const void * x);

c_proto BIO * BIO_new_NDEF(BIO * out, ASN1_VALUE * val, const ASN1_ITEM * it);

c_proto int i2d_ASN1_bio_stream(BIO * out, ASN1_VALUE * val, BIO * in, int flags, const ASN1_ITEM * it);

c_proto int SMIME_write_ASN1_ex(BIO * bio, ASN1_VALUE * val, BIO * data, int flags, int ctype_nid, int econt_nid, struct stack_st_X509_ALGOR * mdalgs, const ASN1_ITEM * it, OSSL_LIB_CTX * libctx, const char * propq);

c_proto ASN1_VALUE * SMIME_read_ASN1_ex(BIO * bio, int flags, BIO * * bcont, const ASN1_ITEM * it, ASN1_VALUE * * x, OSSL_LIB_CTX * libctx, const char * propq);

c_proto int SMIME_crlf_copy(BIO * in, BIO * out, int flags);

c_proto void ERR_new(void);

c_proto void ERR_set_debug(const char * file, int line, const char * func);

c_proto void ERR_set_error(int lib, int reason, const char * fmt, ...);

c_proto int OBJ_obj2nid(const ASN1_OBJECT * o);

c_proto const BIO_METHOD * BIO_f_base64(void);

c_proto int RAND_bytes_ex(OSSL_LIB_CTX * ctx, unsigned char * buf, size_t num, unsigned int strength);

c_struct X509_algor_st {
  ASN1_OBJECT * algorithm;
  ASN1_TYPE * parameter;
};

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

c_typedef_fn int ASN1_aux_cb(int, ASN1_VALUE * *, const ASN1_ITEM *, void *);

c_typedef_fn int ASN1_aux_const_cb(int, const ASN1_VALUE * *, const ASN1_ITEM *, void *);

c_struct ASN1_AUX_st {
  void * app_data;
  int flags;
  int ref_offset;
  int ref_lock;
  ASN1_aux_cb * asn1_cb;
  int enc_offset;
  ASN1_aux_const_cb * asn1_const_cb;
};

c_typedef struct ASN1_AUX_st ASN1_AUX;

c_struct ASN1_STREAM_ARG_st {
  BIO * out;
  BIO * ndef_bio;
  unsigned char * * boundary;
};

c_typedef struct ASN1_STREAM_ARG_st ASN1_STREAM_ARG;

c_struct bio_method_st {
  int type;
  char * name;
  int (*bwrite)(BIO *, const char *, size_t, size_t *);
  int (*bwrite_old)(BIO *, const char *, int);
  int (*bread)(BIO *, char *, size_t, size_t *);
  int (*bread_old)(BIO *, char *, int);
  int (*bputs)(BIO *, const char *);
  int (*bgets)(BIO *, char *, int);
  long (*ctrl)(BIO *, int, long, void *);
  int (*create)(BIO *);
  int (*destroy)(BIO *);
  long (*callback_ctrl)(BIO *, int, BIO_info_cb *);
  int (*bsendmmsg)(BIO *, BIO_MSG *, size_t, size_t, uint64_t, size_t *);
  int (*brecvmmsg)(BIO *, BIO_MSG *, size_t, size_t, uint64_t, size_t *);
};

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

c_fwd struct mime_param_st;

c_typedef struct mime_param_st MIME_PARAM;

c_fwd struct stack_st_MIME_PARAM;

c_typedef int (*sk_MIME_PARAM_compfunc)(const MIME_PARAM *const *, const MIME_PARAM *const *);

c_typedef void (*sk_MIME_PARAM_freefunc)(MIME_PARAM *);

c_typedef MIME_PARAM * (*sk_MIME_PARAM_copyfunc)(const MIME_PARAM *);

c_fn static inline void sk_MIME_PARAM_freefunc_thunk(OPENSSL_sk_freefunc freefunc_arg, void * ptr) {
  sk_MIME_PARAM_freefunc freefunc = (sk_MIME_PARAM_freefunc)freefunc_arg;
  freefunc((MIME_PARAM *)ptr);
}

c_fn static inline void * sk_MIME_PARAM_copyfunc_thunk(OPENSSL_sk_copyfunc copyfunc_arg, const void * ptr) {
  sk_MIME_PARAM_copyfunc copyfunc = (sk_MIME_PARAM_copyfunc)copyfunc_arg;
  return (void *)copyfunc((const MIME_PARAM *)ptr);
}

c_fn static inline int sk_MIME_PARAM_cmpfunc_thunk(int (*cmp)(const void *, const void *), const void * a, const void * b) {
  int (*realcmp)(const MIME_PARAM *const *, const MIME_PARAM *const *) = (int (*)(const MIME_PARAM *const *, const MIME_PARAM *const *))(cmp);
  const MIME_PARAM *const * at = (const MIME_PARAM *const *)a;
  const MIME_PARAM *const * bt = (const MIME_PARAM *const *)b;
  return realcmp(at, bt);
}

c_pp "__attribute__((unused))"
c_fn static inline MIME_PARAM * sk_MIME_PARAM_value(const struct stack_st_MIME_PARAM * sk, int idx) {
  return (MIME_PARAM *)OPENSSL_sk_value((const OPENSSL_STACK *)sk, idx);
}

c_pp "__attribute__((unused))"
c_fn static inline struct stack_st_MIME_PARAM * sk_MIME_PARAM_new(sk_MIME_PARAM_compfunc compare) {
  OPENSSL_STACK * ret = OPENSSL_sk_new((OPENSSL_sk_compfunc)compare);
  OPENSSL_sk_freefunc_thunk f_thunk;
  f_thunk = (OPENSSL_sk_freefunc_thunk)sk_MIME_PARAM_freefunc_thunk;
  OPENSSL_sk_set_cmp_thunks(ret, sk_MIME_PARAM_cmpfunc_thunk);
  OPENSSL_sk_set_copy_thunks(ret, sk_MIME_PARAM_copyfunc_thunk);
  return (struct stack_st_MIME_PARAM *)OPENSSL_sk_set_thunks(ret, f_thunk);
}

c_pp "__attribute__((unused))"
c_fn static inline int sk_MIME_PARAM_push(struct stack_st_MIME_PARAM * sk, MIME_PARAM * ptr) {
  return OPENSSL_sk_push((OPENSSL_STACK *)sk, (const void *)ptr);
}

c_pp "__attribute__((unused))"
c_fn static inline void sk_MIME_PARAM_pop_free(struct stack_st_MIME_PARAM * sk, sk_MIME_PARAM_freefunc freefunc) {
  OPENSSL_sk_freefunc_thunk f_thunk;
  f_thunk = (OPENSSL_sk_freefunc_thunk)sk_MIME_PARAM_freefunc_thunk;
  sk = (struct stack_st_MIME_PARAM *)OPENSSL_sk_set_thunks((OPENSSL_STACK *)sk, f_thunk);
  OPENSSL_sk_pop_free((OPENSSL_STACK *)sk, (OPENSSL_sk_freefunc)freefunc);
}

c_pp "__attribute__((unused))"
c_fn static inline int sk_MIME_PARAM_find(const struct stack_st_MIME_PARAM * sk, MIME_PARAM * ptr) {
  return OPENSSL_sk_find((const OPENSSL_STACK *)sk, (const void *)ptr);
}

c_pp "__attribute__((unused))"
c_fn static inline void sk_MIME_PARAM_sort(struct stack_st_MIME_PARAM * sk) {
  OPENSSL_sk_sort((OPENSSL_STACK *)sk);
}

c_fwd struct mime_header_st;

c_typedef struct mime_header_st MIME_HEADER;

c_fwd struct stack_st_MIME_HEADER;

c_typedef int (*sk_MIME_HEADER_compfunc)(const MIME_HEADER *const *, const MIME_HEADER *const *);

c_typedef void (*sk_MIME_HEADER_freefunc)(MIME_HEADER *);

c_typedef MIME_HEADER * (*sk_MIME_HEADER_copyfunc)(const MIME_HEADER *);

c_fn static inline void sk_MIME_HEADER_freefunc_thunk(OPENSSL_sk_freefunc freefunc_arg, void * ptr) {
  sk_MIME_HEADER_freefunc freefunc = (sk_MIME_HEADER_freefunc)freefunc_arg;
  freefunc((MIME_HEADER *)ptr);
}

c_fn static inline void * sk_MIME_HEADER_copyfunc_thunk(OPENSSL_sk_copyfunc copyfunc_arg, const void * ptr) {
  sk_MIME_HEADER_copyfunc copyfunc = (sk_MIME_HEADER_copyfunc)copyfunc_arg;
  return (void *)copyfunc((const MIME_HEADER *)ptr);
}

c_fn static inline int sk_MIME_HEADER_cmpfunc_thunk(int (*cmp)(const void *, const void *), const void * a, const void * b) {
  int (*realcmp)(const MIME_HEADER *const *, const MIME_HEADER *const *) = (int (*)(const MIME_HEADER *const *, const MIME_HEADER *const *))(cmp);
  const MIME_HEADER *const * at = (const MIME_HEADER *const *)a;
  const MIME_HEADER *const * bt = (const MIME_HEADER *const *)b;
  return realcmp(at, bt);
}

c_pp "__attribute__((unused))"
c_fn static inline int sk_MIME_HEADER_num(const struct stack_st_MIME_HEADER * sk) {
  return OPENSSL_sk_num((const OPENSSL_STACK *)sk);
}

c_pp "__attribute__((unused))"
c_fn static inline MIME_HEADER * sk_MIME_HEADER_value(const struct stack_st_MIME_HEADER * sk, int idx) {
  return (MIME_HEADER *)OPENSSL_sk_value((const OPENSSL_STACK *)sk, idx);
}

c_pp "__attribute__((unused))"
c_fn static inline struct stack_st_MIME_HEADER * sk_MIME_HEADER_new(sk_MIME_HEADER_compfunc compare) {
  OPENSSL_STACK * ret = OPENSSL_sk_new((OPENSSL_sk_compfunc)compare);
  OPENSSL_sk_freefunc_thunk f_thunk;
  f_thunk = (OPENSSL_sk_freefunc_thunk)sk_MIME_HEADER_freefunc_thunk;
  OPENSSL_sk_set_cmp_thunks(ret, sk_MIME_HEADER_cmpfunc_thunk);
  OPENSSL_sk_set_copy_thunks(ret, sk_MIME_HEADER_copyfunc_thunk);
  return (struct stack_st_MIME_HEADER *)OPENSSL_sk_set_thunks(ret, f_thunk);
}

c_pp "__attribute__((unused))"
c_fn static inline int sk_MIME_HEADER_push(struct stack_st_MIME_HEADER * sk, MIME_HEADER * ptr) {
  return OPENSSL_sk_push((OPENSSL_STACK *)sk, (const void *)ptr);
}

c_pp "__attribute__((unused))"
c_fn static inline void sk_MIME_HEADER_pop_free(struct stack_st_MIME_HEADER * sk, sk_MIME_HEADER_freefunc freefunc) {
  OPENSSL_sk_freefunc_thunk f_thunk;
  f_thunk = (OPENSSL_sk_freefunc_thunk)sk_MIME_HEADER_freefunc_thunk;
  sk = (struct stack_st_MIME_HEADER *)OPENSSL_sk_set_thunks((OPENSSL_STACK *)sk, f_thunk);
  OPENSSL_sk_pop_free((OPENSSL_STACK *)sk, (OPENSSL_sk_freefunc)freefunc);
}

c_pp "__attribute__((unused))"
c_fn static inline int sk_MIME_HEADER_find(const struct stack_st_MIME_HEADER * sk, MIME_HEADER * ptr) {
  return OPENSSL_sk_find((const OPENSSL_STACK *)sk, (const void *)ptr);
}

c_pp "__attribute__((unused))"
c_fn static inline void sk_MIME_HEADER_sort(struct stack_st_MIME_HEADER * sk) {
  OPENSSL_sk_sort((OPENSSL_STACK *)sk);
}

c_struct mime_param_st {
  char * param_name;
  char * param_value;
};

c_struct mime_header_st {
  char * name;
  char * value;
  struct stack_st_MIME_PARAM * params;
};

c_proto static int asn1_output_data(BIO * out, BIO * data, ASN1_VALUE * val, int flags, const ASN1_ITEM * it);

c_proto static char * strip_ends(char * name);

c_proto static char * strip_start(char * name);

c_proto static char * strip_end(char * name);

c_proto static MIME_HEADER * mime_hdr_new(const char * name, const char * value);

c_proto static int mime_hdr_addparam(MIME_HEADER * mhdr, const char * name, const char * value);

c_proto static struct stack_st_MIME_HEADER * mime_parse_hdr(BIO * bio);

c_proto static int mime_hdr_cmp(const MIME_HEADER *const * a, const MIME_HEADER *const * b);

c_proto static int mime_param_cmp(const MIME_PARAM *const * a, const MIME_PARAM *const * b);

c_proto static void mime_param_free(MIME_PARAM * param);

c_proto static int mime_bound_check(char * line, int linelen, const char * bound, int blen);

c_proto static int multi_split(BIO * bio, int flags, const char * bound, struct stack_st_BIO * * ret);

c_proto static int strip_eol(char * linebuf, int * plen, int flags);

c_proto static MIME_HEADER * mime_hdr_find(struct stack_st_MIME_HEADER * hdrs, const char * name);

c_proto static MIME_PARAM * mime_param_find(MIME_HEADER * hdr, const char * name);

c_proto static void mime_hdr_free(MIME_HEADER * hdr);

c_fn int i2d_ASN1_bio_stream(BIO * out, ASN1_VALUE * val, BIO * in, int flags, const ASN1_ITEM * it) {
  int rv = 1;
  if (flags & 4096) {
    BIO * bio;
    BIO * tbio;
    bio = BIO_new_NDEF(out, val, it);
    if (!bio) {
      (ERR_new(), ERR_set_debug("crypto/asn1/asn_mime.c", 79, __func__), ERR_set_error)((13), ((7 | (2 << 18L))), ((void *)0));
      return 0;
    }
    if (!SMIME_crlf_copy(in, bio, flags)) {
      rv = 0;
    } else
      if ((int)BIO_ctrl(bio, 11, 0, ((void *)0)) <= 0) {
        rv = 0;
      }
    do {
      tbio = BIO_pop(bio);
      BIO_free(bio);
      bio = tbio;
    } while (bio != out);
  } else
    rv = ASN1_item_i2d_bio(it, out, val);
  return rv;
}

c_fn static int B64_write_ASN1(BIO * out, ASN1_VALUE * val, BIO * in, int flags, const ASN1_ITEM * it) {
  BIO * b64;
  int r;
  b64 = BIO_new(BIO_f_base64());
  if (b64 == ((void *)0)) {
    (ERR_new(), ERR_set_debug("crypto/asn1/asn_mime.c", 112, __func__), ERR_set_error)((13), ((32 | (2 << 18L))), ((void *)0));
    return 0;
  }
  out = BIO_push(b64, out);
  r = i2d_ASN1_bio_stream(out, val, in, flags, it);
  (void)(int)BIO_ctrl(out, 11, 0, ((void *)0));
  BIO_pop(out);
  BIO_free(b64);
  return r;
}

c_fn int PEM_write_bio_ASN1_stream(BIO * out, ASN1_VALUE * val, BIO * in, int flags, const char * hdr, const ASN1_ITEM * it) {
  return BIO_printf(out, "-----BEGIN %s-----\x0a", hdr) >= 0 && B64_write_ASN1(out, val, in, flags, it) && BIO_printf(out, "-----END %s-----\x0a", hdr) >= 0;
}

c_fn static ASN1_VALUE * b64_read_asn1(BIO * bio, const ASN1_ITEM * it, ASN1_VALUE * * x, OSSL_LIB_CTX * libctx, const char * propq) {
  BIO * b64;
  ASN1_VALUE * val;
  if ((b64 = BIO_new(BIO_f_base64())) == ((void *)0)) {
    (ERR_new(), ERR_set_debug("crypto/asn1/asn_mime.c", 143, __func__), ERR_set_error)((13), ((32 | (2 << 18L))), ((void *)0));
    return 0;
  }
  bio = BIO_push(b64, bio);
  val = ASN1_item_d2i_bio_ex(it, bio, x, libctx, propq);
  if (!val)
    (ERR_new(), ERR_set_debug("crypto/asn1/asn_mime.c", 149, __func__), ERR_set_error)((13), (110), ((void *)0));
  (void)(int)BIO_ctrl(bio, 11, 0, ((void *)0));
  BIO_pop(bio);
  BIO_free(b64);
  return val;
}

c_fn static int asn1_write_micalg(BIO * out, struct stack_st_X509_ALGOR * mdalgs) {
  int i;
  int have_unknown = 0;
  int write_comma;
  int ret = 0;
  int md_nid;
  have_unknown = 0;
  write_comma = 0;
  for (i = 0; i < OPENSSL_sk_num(ossl_check_const_X509_ALGOR_sk_type(mdalgs)); i++) {
    if (write_comma && BIO_puts(out, ",") < 0)
      goto err;
    write_comma = 1;
    md_nid = OBJ_obj2nid(((X509_ALGOR *)OPENSSL_sk_value(ossl_check_const_X509_ALGOR_sk_type(mdalgs), (i)))->algorithm);
    if (md_nid == 1100) {
      if (BIO_puts(out, "shake-128") < 0)
        goto err;
      continue;
    }
    if (md_nid == 1101) {
      if (BIO_puts(out, "shake-256") < 0)
        goto err;
      continue;
    }
    switch (md_nid) {
    case 64:
      if (BIO_puts(out, "sha1") < 0)
        goto err;
    break;
    case 4:
      if (BIO_puts(out, "md5") < 0)
        goto err;
    break;
    case 672:
      if (BIO_puts(out, "sha-256") < 0)
        goto err;
    break;
    case 673:
      if (BIO_puts(out, "sha-384") < 0)
        goto err;
    break;
    case 674:
      if (BIO_puts(out, "sha-512") < 0)
        goto err;
    break;
    case 809:
      if (BIO_puts(out, "gostr3411-94") < 0)
        goto err;
    break;
    case 982:
      if (BIO_puts(out, "gostr3411-2012-256") < 0)
        goto err;
    break;
    case 983:
      if (BIO_puts(out, "gostr3411-2012-512") < 0)
        goto err;
    break;
    default:
      if (have_unknown) {
        write_comma = 0;
      } else {
        if (BIO_puts(out, "unknown") < 0)
          goto err;
        have_unknown = 1;
      }
    break;
    }
  }
  ret = 1;
  err:
  return ret;
}

c_fn int SMIME_write_ASN1_ex(BIO * bio, ASN1_VALUE * val, BIO * data, int flags, int ctype_nid, int econt_nid, struct stack_st_X509_ALGOR * mdalgs, const ASN1_ITEM * it, OSSL_LIB_CTX * libctx, const char * propq) {
  char bound[33];
  char c;
  int i;
  const char * mime_prefix;
  const char * mime_eol;
  const char * cname = "smime.p7m";
  const char * msg_type = ((void *)0);
  if (flags & 1024)
    mime_prefix = "application/x-pkcs7-";
  else
    mime_prefix = "application/pkcs7-";
  if (flags & 2048)
    mime_eol = "\x0d\x0a";
  else
    mime_eol = "\x0a";
  if ((flags & 64) && data) {
    if (RAND_bytes_ex(libctx, (unsigned char *)bound, 32, 0) <= 0)
      return 0;
    for (i = 0; i < 32; i++) {
      c = bound[i] & 15;
      if (c < 10)
        c += '0';
      else
        c += 'A' - 10;
      bound[i] = c;
    }
    bound[32] = 0;
    if (BIO_printf(bio, "MIME-Version: 1.0%sContent-Type: multipart/signed; protocol=\"%ssignature\"; micalg=\"", mime_eol, mime_prefix) < 0)
      return 0;
    if (!asn1_write_micalg(bio, mdalgs))
      return 0;
    if (BIO_printf(bio, "\"; boundary=\"----%s\"%s%sThis is an S/MIME signed message%s%s------%s%s", bound, mime_eol, mime_eol, mime_eol, mime_eol, bound, mime_eol) < 0)
      return 0;
    if (!asn1_output_data(bio, data, val, flags, it))
      return 0;
    if (BIO_printf(bio, "%s------%s%s", mime_eol, bound, mime_eol) < 0)
      return 0;
    if (BIO_printf(bio, "Content-Type: %ssignature; name=\"smime.p7s\"%sContent-Transfer-Encoding: base64%sContent-Disposition: attachment; filename=\"smime.p7s\"%s%s", mime_prefix, mime_eol, mime_eol, mime_eol, mime_eol) < 0)
      return 0;
    if (!B64_write_ASN1(bio, val, ((void *)0), 0, it) || BIO_printf(bio, "%s------%s--%s%s", mime_eol, bound, mime_eol, mime_eol) < 0)
      return 0;
    return 1;
  }
  if (ctype_nid == 23) {
    msg_type = "enveloped-data";
  } else
    if (ctype_nid == 1059) {
      msg_type = "authEnveloped-data";
    } else
      if (ctype_nid == 22) {
        if (econt_nid == 204)
          msg_type = "signed-receipt";
        else
          if (mdalgs != ((void *)0) && OPENSSL_sk_num(ossl_check_const_X509_ALGOR_sk_type(mdalgs)) > 0)
            msg_type = "signed-data";
          else
            msg_type = "certs-only";
      } else
        if (ctype_nid == 786) {
          msg_type = "compressed-data";
          cname = "smime.p7z";
        }
  if (BIO_printf(bio, "MIME-Version: 1.0%sContent-Disposition: attachment; filename=\"%s\"%s", mime_eol, cname, mime_eol) < 0)
    return 0;
  if (BIO_printf(bio, "Content-Type: %smime;", mime_prefix) < 0)
    return 0;
  if (msg_type != ((void *)0) && BIO_printf(bio, " smime-type=%s;", msg_type) < 0)
    return 0;
  if (BIO_printf(bio, " name=\"%s\"%sContent-Transfer-Encoding: base64%s%s", cname, mime_eol, mime_eol, mime_eol) < 0)
    return 0;
  if (!B64_write_ASN1(bio, val, data, flags, it))
    return 0;
  return BIO_printf(bio, "%s", mime_eol) >= 0;
}

c_fn int SMIME_write_ASN1(BIO * bio, ASN1_VALUE * val, BIO * data, int flags, int ctype_nid, int econt_nid, struct stack_st_X509_ALGOR * mdalgs, const ASN1_ITEM * it) {
  return SMIME_write_ASN1_ex(bio, val, data, flags, ctype_nid, econt_nid, mdalgs, it, ((void *)0), ((void *)0));
}

c_fn static int asn1_output_data(BIO * out, BIO * data, ASN1_VALUE * val, int flags, const ASN1_ITEM * it) {
  BIO * tmpbio;
  const ASN1_AUX * aux = it->funcs;
  ASN1_STREAM_ARG sarg;
  int rv = 1;
  if (!(flags & 64) || (flags & 32768)) {
    return SMIME_crlf_copy(data, out, flags);
  }
  if (!aux || !aux->asn1_cb) {
    (ERR_new(), ERR_set_debug("crypto/asn1/asn_mime.c", 378, __func__), ERR_set_error)((13), (202), ((void *)0));
    return 0;
  }
  sarg.out = out;
  sarg.ndef_bio = ((void *)0);
  sarg.boundary = ((void *)0);
  if (aux->asn1_cb(12, &val, it, &sarg) <= 0)
    return 0;
  if (!SMIME_crlf_copy(data, sarg.ndef_bio, flags))
    rv = 0;
  if (aux->asn1_cb(13, &val, it, &sarg) <= 0)
    rv = 0;
  while (sarg.ndef_bio != out) {
    tmpbio = BIO_pop(sarg.ndef_bio);
    BIO_free(sarg.ndef_bio);
    sarg.ndef_bio = tmpbio;
  }
  return rv;
}

c_fn ASN1_VALUE * SMIME_read_ASN1_ex(BIO * bio, int flags, BIO * * bcont, const ASN1_ITEM * it, ASN1_VALUE * * x, OSSL_LIB_CTX * libctx, const char * propq) {
  BIO * asnin;
  struct stack_st_MIME_HEADER * headers = ((void *)0);
  struct stack_st_BIO * parts = ((void *)0);
  MIME_HEADER * hdr;
  MIME_PARAM * prm;
  ASN1_VALUE * val;
  int ret;
  if (bcont)
    *bcont = ((void *)0);
  if ((headers = mime_parse_hdr(bio)) == ((void *)0)) {
    (ERR_new(), ERR_set_debug("crypto/asn1/asn_mime.c", 432, __func__), ERR_set_error)((13), (207), ((void *)0));
    return ((void *)0);
  }
  if ((hdr = mime_hdr_find(headers, "content-type")) == ((void *)0) || hdr->value == ((void *)0)) {
    sk_MIME_HEADER_pop_free(headers, mime_hdr_free);
    (ERR_new(), ERR_set_debug("crypto/asn1/asn_mime.c", 439, __func__), ERR_set_error)((13), (209), ((void *)0));
    return ((void *)0);
  }
  if (strcmp(hdr->value, "multipart/signed") == 0) {
    prm = mime_param_find(hdr, "boundary");
    if (prm == ((void *)0) || prm->param_value == ((void *)0)) {
      sk_MIME_HEADER_pop_free(headers, mime_hdr_free);
      (ERR_new(), ERR_set_debug("crypto/asn1/asn_mime.c", 450, __func__), ERR_set_error)((13), (211), ((void *)0));
      return ((void *)0);
    }
    ret = multi_split(bio, flags, prm->param_value, &parts);
    sk_MIME_HEADER_pop_free(headers, mime_hdr_free);
    if (!ret || (OPENSSL_sk_num(ossl_check_const_BIO_sk_type(parts)) != 2)) {
      (ERR_new(), ERR_set_debug("crypto/asn1/asn_mime.c", 456, __func__), ERR_set_error)((13), (210), ((void *)0));
      OPENSSL_sk_pop_free(ossl_check_BIO_sk_type(parts), ossl_check_BIO_freefunc_type(BIO_vfree));
      return ((void *)0);
    }
    asnin = ((BIO *)OPENSSL_sk_value(ossl_check_const_BIO_sk_type(parts), (1)));
    if ((headers = mime_parse_hdr(asnin)) == ((void *)0)) {
      (ERR_new(), ERR_set_debug("crypto/asn1/asn_mime.c", 465, __func__), ERR_set_error)((13), (208), ((void *)0));
      OPENSSL_sk_pop_free(ossl_check_BIO_sk_type(parts), ossl_check_BIO_freefunc_type(BIO_vfree));
      return ((void *)0);
    }
    if ((hdr = mime_hdr_find(headers, "content-type")) == ((void *)0) || hdr->value == ((void *)0)) {
      sk_MIME_HEADER_pop_free(headers, mime_hdr_free);
      (ERR_new(), ERR_set_debug("crypto/asn1/asn_mime.c", 475, __func__), ERR_set_error)((13), (212), ((void *)0));
      OPENSSL_sk_pop_free(ossl_check_BIO_sk_type(parts), ossl_check_BIO_freefunc_type(BIO_vfree));
      return ((void *)0);
    }
    if (strcmp(hdr->value, "application/x-pkcs7-signature") && strcmp(hdr->value, "application/pkcs7-signature")) {
      (ERR_new(), ERR_set_debug("crypto/asn1/asn_mime.c", 481, __func__), ERR_set_error)(13, 213, "type: %s", hdr->value);
      sk_MIME_HEADER_pop_free(headers, mime_hdr_free);
      OPENSSL_sk_pop_free(ossl_check_BIO_sk_type(parts), ossl_check_BIO_freefunc_type(BIO_vfree));
      return ((void *)0);
    }
    sk_MIME_HEADER_pop_free(headers, mime_hdr_free);
    if ((val = b64_read_asn1(asnin, it, x, libctx, propq)) == ((void *)0)) {
      (ERR_new(), ERR_set_debug("crypto/asn1/asn_mime.c", 490, __func__), ERR_set_error)((13), (204), ((void *)0));
      OPENSSL_sk_pop_free(ossl_check_BIO_sk_type(parts), ossl_check_BIO_freefunc_type(BIO_vfree));
      return ((void *)0);
    }
    if (bcont) {
      *bcont = ((BIO *)OPENSSL_sk_value(ossl_check_const_BIO_sk_type(parts), (0)));
      BIO_free(asnin);
      OPENSSL_sk_free(ossl_check_BIO_sk_type(parts));
    } else {
      OPENSSL_sk_pop_free(ossl_check_BIO_sk_type(parts), ossl_check_BIO_freefunc_type(BIO_vfree));
    }
    return val;
  }
  if (strcmp(hdr->value, "application/x-pkcs7-mime") && strcmp(hdr->value, "application/pkcs7-mime")) {
    (ERR_new(), ERR_set_debug("crypto/asn1/asn_mime.c", 508, __func__), ERR_set_error)(13, 205, "type: %s", hdr->value);
    sk_MIME_HEADER_pop_free(headers, mime_hdr_free);
    return ((void *)0);
  }
  sk_MIME_HEADER_pop_free(headers, mime_hdr_free);
  if ((val = b64_read_asn1(bio, it, x, libctx, propq)) == ((void *)0)) {
    (ERR_new(), ERR_set_debug("crypto/asn1/asn_mime.c", 517, __func__), ERR_set_error)((13), (203), ((void *)0));
    return ((void *)0);
  }
  return val;
}

c_fn ASN1_VALUE * SMIME_read_ASN1(BIO * bio, BIO * * bcont, const ASN1_ITEM * it) {
  return SMIME_read_ASN1_ex(bio, 0, bcont, it, ((void *)0), ((void *)0), ((void *)0));
}

c_fn int SMIME_crlf_copy(BIO * in, BIO * out, int flags) {
  BIO * bf;
  char eol;
  int len;
  char linebuf[1024];
  int ret = 0;
  if (in == ((void *)0) || out == ((void *)0)) {
    (ERR_new(), ERR_set_debug("crypto/asn1/asn_mime.c", 538, __func__), ERR_set_error)((13), ((258 | ((1 << 18L) | (2 << 18L)))), ((void *)0));
    return 0;
  }
  bf = BIO_new(BIO_f_buffer());
  if (bf == ((void *)0)) {
    (ERR_new(), ERR_set_debug("crypto/asn1/asn_mime.c", 548, __func__), ERR_set_error)((13), ((32 | (2 << 18L))), ((void *)0));
    return 0;
  }
  out = BIO_push(bf, out);
  if (flags & 128) {
    while ((len = BIO_read(in, linebuf, 1024)) > 0) {
      if (BIO_write(out, linebuf, len) != len)
        goto err;
    }
  } else {
    int eolcnt = 0;
    if ((flags & 1) != 0 && BIO_puts(out, "Content-Type: text/plain\x0d\x0a\x0d\x0a") < 0)
      goto err;
    while ((len = BIO_gets(in, linebuf, 1024)) > 0) {
      eol = strip_eol(linebuf, &len, flags);
      if (len > 0) {
        if (flags & 524288) {
          int i;
          for (i = 0; i < eolcnt; i++)
            if (BIO_puts(out, "\x0d\x0a") < 0)
              goto err;
          eolcnt = 0;
        }
        if (BIO_write(out, linebuf, len) != len)
          goto err;
        if (eol && BIO_puts(out, "\x0d\x0a") < 0)
          goto err;
      } else
        if (flags & 524288) {
          eolcnt++;
        } else
          if (eol) {
            if (BIO_puts(out, "\x0d\x0a") < 0)
              goto err;
          }
    }
  }
  ret = 1;
  err:
  ret = (int)BIO_ctrl(out, 11, 0, ((void *)0)) > 0 && ret;
  BIO_pop(out);
  BIO_free(bf);
  return ret;
}

c_fn int SMIME_text(BIO * in, BIO * out) {
  char iobuf[4096];
  int len;
  struct stack_st_MIME_HEADER * headers;
  MIME_HEADER * hdr;
  if ((headers = mime_parse_hdr(in)) == ((void *)0)) {
    (ERR_new(), ERR_set_debug("crypto/asn1/asn_mime.c", 604, __func__), ERR_set_error)((13), (207), ((void *)0));
    return 0;
  }
  if ((hdr = mime_hdr_find(headers, "content-type")) == ((void *)0) || hdr->value == ((void *)0)) {
    (ERR_new(), ERR_set_debug("crypto/asn1/asn_mime.c", 609, __func__), ERR_set_error)((13), (206), ((void *)0));
    sk_MIME_HEADER_pop_free(headers, mime_hdr_free);
    return 0;
  }
  if (strcmp(hdr->value, "text/plain")) {
    (ERR_new(), ERR_set_debug("crypto/asn1/asn_mime.c", 614, __func__), ERR_set_error)(13, 205, "type: %s", hdr->value);
    sk_MIME_HEADER_pop_free(headers, mime_hdr_free);
    return 0;
  }
  sk_MIME_HEADER_pop_free(headers, mime_hdr_free);
  while ((len = BIO_read(in, iobuf, (sizeof((iobuf))))) > 0)
    if (out != ((void *)0) && BIO_write(out, iobuf, len) != len)
      return 0;
  return len >= 0;
}

c_fn static int multi_split(BIO * bio, int flags, const char * bound, struct stack_st_BIO * * ret) {
  char linebuf[1024];
  int len;
  int blen;
  size_t blen_s = strlen(bound);
  int eol = 0;
  int next_eol = 0;
  BIO * bpart = ((void *)0);
  struct stack_st_BIO * parts;
  char state;
  char part;
  char first;
  if (blen_s > 1024)
    return 0;
  blen = (int)blen_s;
  part = 0;
  state = 0;
  first = 1;
  parts = ((struct stack_st_BIO *)OPENSSL_sk_set_thunks(OPENSSL_sk_set_copy_thunks(OPENSSL_sk_set_cmp_thunks(OPENSSL_sk_new_null(), sk_BIO_cmpfunc_thunk), sk_BIO_copyfunc_thunk), sk_BIO_freefunc_thunk));
  *ret = parts;
  if (*ret == ((void *)0))
    return 0;
  while ((len = BIO_get_line(bio, linebuf, 1024)) > 0) {
    state = mime_bound_check(linebuf, len, bound, blen);
    if (state == 1) {
      first = 1;
      part++;
    } else
      if (state == 2) {
        if (bpart == ((void *)0)) {
          bpart = BIO_new(BIO_s_mem());
          if (bpart == ((void *)0))
            return 0;
          BIO_ctrl(bpart, 130, 0, ((void *)0));
        }
        if (!OPENSSL_sk_push(ossl_check_BIO_sk_type(parts), ossl_check_BIO_type(bpart)))
          goto err;
        return 1;
      } else
        if (part != 0) {
          next_eol = strip_eol(linebuf, &len, flags);
          if (first) {
            first = 0;
            if (bpart)
              if (!OPENSSL_sk_push(ossl_check_BIO_sk_type(parts), ossl_check_BIO_type(bpart)))
                goto err;
            bpart = BIO_new(BIO_s_mem());
            if (bpart == ((void *)0))
              return 0;
            BIO_ctrl(bpart, 130, 0, ((void *)0));
          } else
            if (eol) {
              if ((flags & 128) == 0 || (flags & 2048) != 0) {
                if (BIO_puts(bpart, "\x0d\x0a") < 0)
                  goto err;
              } else {
                if (BIO_puts(bpart, "\x0a") < 0)
                  goto err;
              }
            }
          eol = next_eol;
          if (len > 0 && BIO_write(bpart, linebuf, len) != len)
            goto err;
        }
  }
  err:
  BIO_free(bpart);
  return 0;
}

c_fn static struct stack_st_MIME_HEADER * mime_parse_hdr(BIO * bio) {
  char * p;
  char * q;
  char c;
  char * ntmp;
  char linebuf[1024];
  MIME_HEADER * mhdr = ((void *)0);
  MIME_HEADER * new_hdr = ((void *)0);
  struct stack_st_MIME_HEADER * headers;
  int i;
  int len;
  int state;
  int save_state = 0;
  headers = sk_MIME_HEADER_new(mime_hdr_cmp);
  if (headers == ((void *)0))
    return ((void *)0);
  while ((len = BIO_gets(bio, linebuf, 1024)) > 0) {
    if (mhdr && (ossl_ctype_check((linebuf[0]), 8)))
      state = 3;
    else
      state = 1;
    ntmp = ((void *)0);
    for (p = linebuf, q = linebuf; (c = *p) && (c != '\x0d') && (c != '\x0a'); p++) {
      switch (state) {
      case 1:
        if (c == ':') {
          state = 2;
          *p = 0;
          ntmp = strip_ends(q);
          q = p + 1;
        }
      break;
      case 2:
        if (c == ';') {
          ;
          *p = 0;
          new_hdr = mime_hdr_new(ntmp, strip_ends(q));
          if (new_hdr == ((void *)0))
            goto err;
          if (!sk_MIME_HEADER_push(headers, new_hdr))
            goto err;
          mhdr = new_hdr;
          new_hdr = ((void *)0);
          ntmp = ((void *)0);
          q = p + 1;
          state = 3;
        } else
          if (c == '(') {
            save_state = state;
            state = 6;
          }
      break;
      case 6:
        if (c == ')') {
          state = save_state;
        }
      break;
      case 3:
        if (c == '=') {
          state = 4;
          *p = 0;
          ntmp = strip_ends(q);
          q = p + 1;
        }
      break;
      case 4:
        if (c == ';') {
          state = 3;
          *p = 0;
          mime_hdr_addparam(mhdr, ntmp, strip_ends(q));
          ntmp = ((void *)0);
          q = p + 1;
        } else
          if (c == '"') {
            ;
            state = 5;
          } else
            if (c == '(') {
              save_state = state;
              state = 6;
            }
      break;
      case 5:
        if (c == '"') {
          ;
          state = 4;
        }
      break;
      }
    }
    if (state == 2) {
      new_hdr = mime_hdr_new(ntmp, strip_ends(q));
      if (new_hdr == ((void *)0))
        goto err;
      if (!sk_MIME_HEADER_push(headers, new_hdr))
        goto err;
      mhdr = new_hdr;
      new_hdr = ((void *)0);
    } else
      if (state == 4) {
        mime_hdr_addparam(mhdr, ntmp, strip_ends(q));
      }
    if (p == linebuf)
      break;
  }
  sk_MIME_HEADER_sort(headers);
  for (i = 0; i < sk_MIME_HEADER_num(headers); i++)
    if ((mhdr = sk_MIME_HEADER_value(headers, i)) != ((void *)0) && mhdr->params != ((void *)0))
      sk_MIME_PARAM_sort(mhdr->params);
  return headers;
  err:
  mime_hdr_free(new_hdr);
  sk_MIME_HEADER_pop_free(headers, mime_hdr_free);
  return ((void *)0);
}

c_fn static char * strip_ends(char * name) {
  return strip_end(strip_start(name));
}

c_fn static char * strip_start(char * name) {
  char * p;
  char c;
  for (p = name; (c = *p); p++) {
    if (c == '"') {
      if (p[1])
        return p + 1;
      return ((void *)0);
    }
    if (!(ossl_ctype_check((c), 8)))
      return p;
  }
  return ((void *)0);
}

c_fn static char * strip_end(char * name) {
  char * p;
  char c;
  if (!name || *name == '\x00')
    return ((void *)0);
  for (p = name + strlen(name) - 1; p >= name; p.-) {
    c = *p;
    if (c == '"') {
      if (p - 1 == name)
        return ((void *)0);
      *p = 0;
      return name;
    }
    if ((ossl_ctype_check((c), 8)))
      *p = 0;
    else
      return name;
  }
  return ((void *)0);
}

c_fn static MIME_HEADER * mime_hdr_new(const char * name, const char * value) {
  MIME_HEADER * mhdr = ((void *)0);
  char * tmpname = ((void *)0);
  char * tmpval = ((void *)0);
  char * p;
  if (name) {
    if ((tmpname = CRYPTO_strdup(name, "crypto/asn1/asn_mime.c", 893)) == ((void *)0))
      return ((void *)0);
    for (p = tmpname; *p; p++)
      *p = ossl_tolower(*p);
  }
  if (value) {
    if ((tmpval = CRYPTO_strdup(value, "crypto/asn1/asn_mime.c", 899)) == ((void *)0))
      goto err;
    for (p = tmpval; *p; p++)
      *p = ossl_tolower(*p);
  }
  mhdr = CRYPTO_malloc((sizeof((*mhdr))), "crypto/asn1/asn_mime.c", 904);
  if (mhdr == ((void *)0))
    goto err;
  mhdr->name = tmpname;
  mhdr->value = tmpval;
  if ((mhdr->params = sk_MIME_PARAM_new(mime_param_cmp)) == ((void *)0))
    goto err;
  return mhdr;
  err:
  CRYPTO_free(tmpname, "crypto/asn1/asn_mime.c", 914);
  CRYPTO_free(tmpval, "crypto/asn1/asn_mime.c", 915);
  CRYPTO_free(mhdr, "crypto/asn1/asn_mime.c", 916);
  return ((void *)0);
}

c_fn static int mime_hdr_addparam(MIME_HEADER * mhdr, const char * name, const char * value) {
  char * tmpname = ((void *)0);
  char * tmpval = ((void *)0);
  char * p;
  MIME_PARAM * mparam = ((void *)0);
  if (name) {
    tmpname = CRYPTO_strdup(name, "crypto/asn1/asn_mime.c", 926);
    if (!tmpname)
      goto err;
    for (p = tmpname; *p; p++)
      *p = ossl_tolower(*p);
  }
  if (value) {
    tmpval = CRYPTO_strdup(value, "crypto/asn1/asn_mime.c", 933);
    if (!tmpval)
      goto err;
  }
  mparam = CRYPTO_malloc((sizeof((*mparam))), "crypto/asn1/asn_mime.c", 938);
  if (mparam == ((void *)0))
    goto err;
  mparam->param_name = tmpname;
  mparam->param_value = tmpval;
  if (!sk_MIME_PARAM_push(mhdr->params, mparam))
    goto err;
  return 1;
  err:
  CRYPTO_free(tmpname, "crypto/asn1/asn_mime.c", 947);
  CRYPTO_free(tmpval, "crypto/asn1/asn_mime.c", 948);
  CRYPTO_free(mparam, "crypto/asn1/asn_mime.c", 949);
  return 0;
}

c_fn static int mime_hdr_cmp(const MIME_HEADER *const * a, const MIME_HEADER *const * b) {
  if ((*a)->name == ((void *)0) || (*b)->name == ((void *)0))
    return ((*a)->name != ((void *)0)) - ((*b)->name != ((void *)0));
  return strcmp((*a)->name, (*b)->name);
}

c_fn static int mime_param_cmp(const MIME_PARAM *const * a, const MIME_PARAM *const * b) {
  if ((*a)->param_name == ((void *)0) || (*b)->param_name == ((void *)0))
    return ((*a)->param_name != ((void *)0)) - ((*b)->param_name != ((void *)0));
  return strcmp((*a)->param_name, (*b)->param_name);
}

c_fn static MIME_HEADER * mime_hdr_find(struct stack_st_MIME_HEADER * hdrs, const char * name) {
  MIME_HEADER htmp;
  int idx;
  htmp.name = (char *)name;
  htmp.value = ((void *)0);
  htmp.params = ((void *)0);
  idx = sk_MIME_HEADER_find(hdrs, &htmp);
  return sk_MIME_HEADER_value(hdrs, idx);
}

c_fn static MIME_PARAM * mime_param_find(MIME_HEADER * hdr, const char * name) {
  MIME_PARAM param;
  int idx;
  param.param_name = (char *)name;
  param.param_value = ((void *)0);
  idx = sk_MIME_PARAM_find(hdr->params, &param);
  return sk_MIME_PARAM_value(hdr->params, idx);
}

c_fn static void mime_hdr_free(MIME_HEADER * hdr) {
  if (hdr == ((void *)0))
    return;
  CRYPTO_free(hdr->name, "crypto/asn1/asn_mime.c", 1000);
  CRYPTO_free(hdr->value, "crypto/asn1/asn_mime.c", 1001);
  if (hdr->params)
    sk_MIME_PARAM_pop_free(hdr->params, mime_param_free);
  CRYPTO_free(hdr, "crypto/asn1/asn_mime.c", 1004);
}

c_fn static void mime_param_free(MIME_PARAM * param) {
  CRYPTO_free(param->param_name, "crypto/asn1/asn_mime.c", 1009);
  CRYPTO_free(param->param_value, "crypto/asn1/asn_mime.c", 1010);
  CRYPTO_free(param, "crypto/asn1/asn_mime.c", 1011);
}

c_fn static int mime_bound_check(char * line, int linelen, const char * bound, int blen) {
  if (linelen < 0 || blen < 0)
    return 0;
  if (blen + 2 > linelen)
    return 0;
  if ((((strncmp(line, "--", (sizeof(("--"))) - 1) == 0) ? ((line) += (sizeof(("--"))) - 1, 1) : 0)) && strncmp(line, bound, blen) == 0)
    return (strncmp(line + blen, "--", (sizeof(("--"))) - 1) == 0) ? 2 : 1;
  return 0;
}

c_fn static int strip_eol(char * linebuf, int * plen, int flags) {
  int len = *plen;
  char * p;
  char c;
  int is_eol = 0;
  if (len <= 0) {
    *plen = 0;
    return 0;
  }
  if ((flags & 128) != 0) {
    if (len <= 0 || linebuf[len - 1] != '\x0a')
      return 0;
    if ((flags & 2048) != 0) {
      if (len <= 1 || linebuf[len - 2] != '\x0d')
        return 0;
      len.-;
    }
    len.-;
    *plen = len;
    return 1;
  }
  for (p = linebuf + len - 1; len > 0; len.-, p.-) {
    c = *p;
    if (c == '\x0a') {
      is_eol = 1;
    } else
      if (is_eol && (flags & 524288) != 0 && c == 32) {
        continue;
      } else
        if (c != '\x0d') {
          break;
        }
  }
  *plen = len;
  return is_eol;
}

c_tu_end sourceTU

end OpenSSL.CryptoAsn1.AsnMime
