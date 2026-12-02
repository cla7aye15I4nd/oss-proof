import C99.DSL

set_option maxRecDepth 2000000
set_option maxHeartbeats 0

namespace OpenSSL.CryptoAsn1.TasnDec

open C99

c_tu_begin sourceTU "crypto/asn1/tasn_dec.c"


c_typedef unsigned long size_t;

c_pp "extern void * memcpy(void *restrict, const void *restrict, size_t) __attribute__((nothrow, nonnull(1, 2)));"
c_proto extern void * memcpy(void * __dest, const void * __src, size_t __n);

c_typedef unsigned char __uint8_t;

c_typedef unsigned int __uint32_t;

c_typedef __uint8_t uint8_t;

c_typedef __uint32_t uint32_t;

c_fwd struct stack_st;

c_typedef struct stack_st OPENSSL_STACK;

c_typedef void (*OPENSSL_sk_freefunc)(void *);

c_typedef void (*OPENSSL_sk_freefunc_thunk)(OPENSSL_sk_freefunc, void *);

c_typedef void * (*OPENSSL_sk_copyfunc)(const void *);

c_typedef void * (*OPENSSL_sk_copyfunc_thunk)(OPENSSL_sk_copyfunc, const void *);

c_proto int OPENSSL_sk_num(const OPENSSL_STACK * arg0);

c_proto OPENSSL_STACK * OPENSSL_sk_new_null(void);

c_proto OPENSSL_STACK * OPENSSL_sk_set_thunks(OPENSSL_STACK * st, OPENSSL_sk_freefunc_thunk f_thunk);

c_typedef int (*c2lean_fp_1)(const void *, const void *);

c_proto OPENSSL_STACK * OPENSSL_sk_set_cmp_thunks(OPENSSL_STACK * st, int (*c_thunk)(c2lean_fp_1, const void *, const void *));

c_proto OPENSSL_STACK * OPENSSL_sk_set_copy_thunks(OPENSSL_STACK * st, OPENSSL_sk_copyfunc_thunk cp_thunk);

c_proto int OPENSSL_sk_push(OPENSSL_STACK * st, const void * data);

c_proto void * OPENSSL_sk_pop(OPENSSL_STACK * st);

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

c_fwd struct asn1_pctx_st;

c_typedef struct asn1_pctx_st ASN1_PCTX;

c_fwd struct bio_st;

c_typedef struct bio_st BIO;

c_fwd struct buf_mem_st;

c_typedef struct buf_mem_st BUF_MEM;

c_fwd struct ossl_lib_ctx_st;

c_typedef struct ossl_lib_ctx_st OSSL_LIB_CTX;

c_proto void CRYPTO_free(void * ptr, const char * file, int line);

c_fwd struct ASN1_TEMPLATE_st;

c_typedef struct ASN1_TEMPLATE_st ASN1_TEMPLATE;

c_fwd struct ASN1_TLC_st;

c_typedef struct ASN1_TLC_st ASN1_TLC;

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

c_proto extern ASN1_TYPE * ASN1_TYPE_new(void);

c_proto extern void ASN1_TYPE_free(ASN1_TYPE * a);

c_proto void ASN1_TYPE_set(ASN1_TYPE * a, int type, void * value);

c_proto void ASN1_STRING_free(ASN1_STRING * a);

c_proto ASN1_STRING * ASN1_STRING_type_new(int type);

c_proto void ASN1_STRING_set0(ASN1_STRING * str, void * data, int len);

c_proto unsigned long ASN1_tag2bit(int tag);

c_proto int ASN1_get_object(const unsigned char * * pp, long * plength, int * ptag, int * pclass, long omax);

c_proto void ASN1_item_free(ASN1_VALUE * val, const ASN1_ITEM * it);

c_proto ASN1_VALUE * ASN1_item_d2i_ex(ASN1_VALUE * * val, const unsigned char * * in, long len, const ASN1_ITEM * it, OSSL_LIB_CTX * libctx, const char * propq);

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

c_typedef_fn int ASN1_primitive_i2c(const ASN1_VALUE * *, unsigned char *, int *, const ASN1_ITEM *);

c_typedef_fn int ASN1_primitive_c2i(ASN1_VALUE * *, const unsigned char *, int, int, char *, const ASN1_ITEM *);

c_typedef_fn int ASN1_primitive_print(BIO *, const ASN1_VALUE * *, const ASN1_ITEM *, int, const ASN1_PCTX *);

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

c_struct ASN1_PRIMITIVE_FUNCS_st {
  void * app_data;
  unsigned long flags;
  ASN1_ex_new_func * prim_new;
  ASN1_ex_free_func * prim_free;
  ASN1_ex_free_func * prim_clear;
  ASN1_primitive_c2i * prim_c2i;
  ASN1_primitive_i2c * prim_i2c;
  ASN1_primitive_print * prim_print;
};

c_typedef struct ASN1_PRIMITIVE_FUNCS_st ASN1_PRIMITIVE_FUNCS;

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

c_fwd struct stack_st_ASN1_VALUE;

c_typedef void (*sk_ASN1_VALUE_freefunc)(ASN1_VALUE *);

c_typedef ASN1_VALUE * (*sk_ASN1_VALUE_copyfunc)(const ASN1_VALUE *);

c_fn static inline void sk_ASN1_VALUE_freefunc_thunk(OPENSSL_sk_freefunc freefunc_arg, void * ptr) {
  sk_ASN1_VALUE_freefunc freefunc = (sk_ASN1_VALUE_freefunc)freefunc_arg;
  freefunc((ASN1_VALUE *)ptr);
}

c_fn static inline void * sk_ASN1_VALUE_copyfunc_thunk(OPENSSL_sk_copyfunc copyfunc_arg, const void * ptr) {
  sk_ASN1_VALUE_copyfunc copyfunc = (sk_ASN1_VALUE_copyfunc)copyfunc_arg;
  return (void *)copyfunc((const ASN1_VALUE *)ptr);
}

c_fn static inline int sk_ASN1_VALUE_cmpfunc_thunk(int (*cmp)(const void *, const void *), const void * a, const void * b) {
  int (*realcmp)(const ASN1_VALUE *const *, const ASN1_VALUE *const *) = (int (*)(const ASN1_VALUE *const *, const ASN1_VALUE *const *))(cmp);
  const ASN1_VALUE *const * at = (const ASN1_VALUE *const *)a;
  const ASN1_VALUE *const * bt = (const ASN1_VALUE *const *)b;
  return realcmp(at, bt);
}

c_pp "__attribute__((unused))"
c_fn static inline ASN1_VALUE * ossl_check_ASN1_VALUE_type(ASN1_VALUE * ptr) {
  return ptr;
}

c_pp "__attribute__((unused))"
c_fn static inline const OPENSSL_STACK * ossl_check_const_ASN1_VALUE_sk_type(const struct stack_st_ASN1_VALUE * sk) {
  return (const OPENSSL_STACK *)sk;
}

c_pp "__attribute__((unused))"
c_fn static inline OPENSSL_STACK * ossl_check_ASN1_VALUE_sk_type(struct stack_st_ASN1_VALUE * sk) {
  return (OPENSSL_STACK *)sk;
}

c_proto void ASN1_item_ex_free(ASN1_VALUE * * pval, const ASN1_ITEM * it);

c_struct buf_mem_st {
  size_t length;
  char * data;
  size_t max;
  unsigned long flags;
};

c_proto size_t BUF_MEM_grow_clean(BUF_MEM * str, size_t len);

c_proto void ERR_new(void);

c_proto void ERR_set_debug(const char * file, int line, const char * func);

c_proto void ERR_set_error(int lib, int reason, const char * fmt, ...);

c_proto void ERR_add_error_data(int num, ...);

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

c_proto int ossl_asn1_string_set1_data(ASN1_STRING * str, const uint8_t * data, size_t len);

c_proto int asn1_item_embed_d2i(ASN1_VALUE * * pval, const unsigned char * * in, long len, const ASN1_ITEM * it, int tag, int aclass, char opt, ASN1_TLC * ctx, int depth, OSSL_LIB_CTX * libctx, const char * propq);

c_proto int ossl_asn1_get_choice_selector(ASN1_VALUE * * pval, const ASN1_ITEM * it);

c_proto int ossl_asn1_set_choice_selector(ASN1_VALUE * * pval, int value, const ASN1_ITEM * it);

c_proto ASN1_VALUE * * ossl_asn1_get_field_ptr(ASN1_VALUE * * pval, const ASN1_TEMPLATE * tt);

c_proto const ASN1_TEMPLATE * ossl_asn1_do_adb(const ASN1_VALUE * val, const ASN1_TEMPLATE * tt, int nullerr);

c_proto int ossl_asn1_enc_save(ASN1_VALUE * * pval, const unsigned char * in, long inlen, const ASN1_ITEM * it);

c_proto void ossl_asn1_template_free(ASN1_VALUE * * pval, const ASN1_TEMPLATE * tt);

c_proto ASN1_OBJECT * ossl_c2i_ASN1_OBJECT(ASN1_OBJECT * * a, const unsigned char * * pp, long length);

c_proto ASN1_BIT_STRING * ossl_c2i_ASN1_BIT_STRING(ASN1_BIT_STRING * * a, const unsigned char * * pp, long length);

c_proto ASN1_INTEGER * ossl_c2i_ASN1_INTEGER(ASN1_INTEGER * * a, const unsigned char * * pp, long length);

c_proto int ossl_asn1_item_ex_new_intern(ASN1_VALUE * * pval, const ASN1_ITEM * it, OSSL_LIB_CTX * libctx, const char * propq);

c_proto static int asn1_check_eoc(const unsigned char * * in, long len);

c_proto static int asn1_find_end(const unsigned char * * in, long len, char inf);

c_proto static int asn1_collect(BUF_MEM * buf, const unsigned char * * in, long len, char inf, int tag, int aclass, int depth);

c_proto static int collect_data(BUF_MEM * buf, const unsigned char * * p, long plen);

c_proto static int asn1_check_tlen(long * olen, int * otag, unsigned char * oclass, char * inf, char * cst, const unsigned char * * in, long len, int exptag, int expclass, char opt, ASN1_TLC * ctx);

c_proto static int asn1_template_ex_d2i(ASN1_VALUE * * pval, const unsigned char * * in, long len, const ASN1_TEMPLATE * tt, char opt, ASN1_TLC * ctx, int depth, OSSL_LIB_CTX * libctx, const char * propq);

c_proto static int asn1_template_noexp_d2i(ASN1_VALUE * * val, const unsigned char * * in, long len, const ASN1_TEMPLATE * tt, char opt, ASN1_TLC * ctx, int depth, OSSL_LIB_CTX * libctx, const char * propq);

c_proto static int asn1_d2i_ex_primitive(ASN1_VALUE * * pval, const unsigned char * * in, long len, const ASN1_ITEM * it, int tag, int aclass, char opt, ASN1_TLC * ctx);

c_proto static int asn1_ex_c2i(ASN1_VALUE * * pval, const unsigned char * cont, long len, int utype, char * free_cont, const ASN1_ITEM * it);

c_global static const unsigned long tag2bit[32] = {
  0, 0, 0, 1024, 512, 0, 0, 4096,
  4096, 4096, 0, 4096, 8192, 4096, 4096, 4096,
  65536, 0, 1, 2, 4, 8, 16, 16384,
  32768, 32, 64, 128, 256, 4096, 2048, 4096
};

c_fn unsigned long ASN1_tag2bit(int tag) {
  if ((tag < 0) || (tag > 30))
    return 0;
  return tag2bit[tag];
}

c_fn static int asn1_item_ex_d2i_intern(ASN1_VALUE * * pval, const unsigned char * * in, long len, const ASN1_ITEM * it, int tag, int aclass, char opt, ASN1_TLC * ctx, OSSL_LIB_CTX * libctx, const char * propq) {
  int rv;
  if (pval == ((void *)0) || it == ((void *)0)) {
    (ERR_new(), ERR_set_debug("crypto/asn1/tasn_dec.c", 140, __func__), ERR_set_error)((13), ((258 | ((1 << 18L) | (2 << 18L)))), ((void *)0));
    return 0;
  }
  rv = asn1_item_embed_d2i(pval, in, len, it, tag, aclass, opt, ctx, 0, libctx, propq);
  if (rv <= 0)
    ASN1_item_ex_free(pval, it);
  return rv;
}

c_fn int ASN1_item_ex_d2i(ASN1_VALUE * * pval, const unsigned char * * in, long len, const ASN1_ITEM * it, int tag, int aclass, char opt, ASN1_TLC * ctx) {
  return asn1_item_ex_d2i_intern(pval, in, len, it, tag, aclass, opt, ctx, ((void *)0), ((void *)0));
}

c_fn ASN1_VALUE * ASN1_item_d2i_ex(ASN1_VALUE * * pval, const unsigned char * * in, long len, const ASN1_ITEM * it, OSSL_LIB_CTX * libctx, const char * propq) {
  ASN1_TLC c;
  ASN1_VALUE * ptmpval = ((void *)0);
  if (pval == ((void *)0))
    pval = &ptmpval;
  do {
    (&c)->valid = 0;
  } while (0);
  if (asn1_item_ex_d2i_intern(pval, in, len, it, -1, 0, 0, &c, libctx, propq) > 0)
    return *pval;
  return ((void *)0);
}

c_fn ASN1_VALUE * ASN1_item_d2i(ASN1_VALUE * * pval, const unsigned char * * in, long len, const ASN1_ITEM * it) {
  return ASN1_item_d2i_ex(pval, in, len, it, ((void *)0), ((void *)0));
}

c_fn int asn1_item_embed_d2i(ASN1_VALUE * * pval, const unsigned char * * in, long len, const ASN1_ITEM * it, int tag, int aclass, char opt, ASN1_TLC * ctx, int depth, OSSL_LIB_CTX * libctx, const char * propq) {
  const ASN1_TEMPLATE * tt;
  const ASN1_TEMPLATE * errtt = ((void *)0);
  const ASN1_EXTERN_FUNCS * ef;
  const ASN1_AUX * aux;
  ASN1_aux_cb * asn1_cb;
  const unsigned char * p = ((void *)0);
  const unsigned char * q;
  unsigned char oclass;
  char seq_eoc;
  char seq_nolen;
  char cst;
  char isopt;
  long tmplen;
  int i;
  int otag;
  int ret = 0;
  ASN1_VALUE * * pchptr;
  if (pval == ((void *)0) || it == ((void *)0)) {
    (ERR_new(), ERR_set_debug("crypto/asn1/tasn_dec.c", 208, __func__), ERR_set_error)((13), ((258 | ((1 << 18L) | (2 << 18L)))), ((void *)0));
    return 0;
  }
  if (len <= 0) {
    (ERR_new(), ERR_set_debug("crypto/asn1/tasn_dec.c", 212, __func__), ERR_set_error)((13), (224), ((void *)0));
    return 0;
  }
  aux = it->funcs;
  if (aux && aux->asn1_cb)
    asn1_cb = aux->asn1_cb;
  else
    asn1_cb = 0;
  if (++depth > 30) {
    (ERR_new(), ERR_set_debug("crypto/asn1/tasn_dec.c", 222, __func__), ERR_set_error)((13), (201), ((void *)0));
    goto err;
  }
  switch (it->itype) {
  case 0:
    if (it->templates) {
      if ((tag != -1) || opt) {
        (ERR_new(), ERR_set_debug("crypto/asn1/tasn_dec.c", 237, __func__), ERR_set_error)((13), (170), ((void *)0));
        goto err;
      }
      return asn1_template_ex_d2i(pval, in, len, it->templates, opt, ctx, depth, libctx, propq);
    }
  return asn1_d2i_ex_primitive(pval, in, len, it, tag, aclass, opt, ctx);
  case 5:
    if (tag != -1) {
      (ERR_new(), ERR_set_debug("crypto/asn1/tasn_dec.c", 252, __func__), ERR_set_error)((13), (230), ((void *)0));
      goto err;
    }
  p = *in;
  ret = asn1_check_tlen(((void *)0), &otag, &oclass, ((void *)0), ((void *)0), &p, len, -1, 0, 1, ctx);
  if (!ret) {
    (ERR_new(), ERR_set_debug("crypto/asn1/tasn_dec.c", 261, __func__), ERR_set_error)((13), ((266 | (2 << 18L))), ((void *)0));
    goto err;
  }
  if (oclass != 0) {
    if (opt)
      return -1;
    (ERR_new(), ERR_set_debug("crypto/asn1/tasn_dec.c", 270, __func__), ERR_set_error)((13), (139), ((void *)0));
    goto err;
  }
  if (!(ASN1_tag2bit(otag) & it->utype)) {
    if (opt)
      return -1;
    (ERR_new(), ERR_set_debug("crypto/asn1/tasn_dec.c", 279, __func__), ERR_set_error)((13), (140), ((void *)0));
    goto err;
  }
  return asn1_d2i_ex_primitive(pval, in, len, it, otag, 0, 0, ctx);
  case 4:
    ef = it->funcs;
  if (ef->asn1_ex_d2i_ex != ((void *)0))
    return ef->asn1_ex_d2i_ex(pval, in, len, it, tag, aclass, opt, ctx, libctx, propq);
  return ef->asn1_ex_d2i(pval, in, len, it, tag, aclass, opt, ctx);
  case 2:
    if (tag != -1) {
      (ERR_new(), ERR_set_debug("crypto/asn1/tasn_dec.c", 298, __func__), ERR_set_error)((13), (230), ((void *)0));
      goto err;
    }
  if (asn1_cb && !asn1_cb(4, pval, it, ((void *)0)))
    goto auxerr;
  if (*pval) {
    i = ossl_asn1_get_choice_selector(pval, it);
    if ((i >= 0) && (i < it->tcount)) {
      tt = it->templates + i;
      pchptr = ossl_asn1_get_field_ptr(pval, tt);
      ossl_asn1_template_free(pchptr, tt);
      ossl_asn1_set_choice_selector(pval, -1, it);
    }
  } else
    if (!ossl_asn1_item_ex_new_intern(pval, it, libctx, propq)) {
      (ERR_new(), ERR_set_debug("crypto/asn1/tasn_dec.c", 314, __func__), ERR_set_error)((13), ((266 | (2 << 18L))), ((void *)0));
      goto err;
    }
  p = *in;
  for (i = 0, tt = it->templates; i < it->tcount; i++, tt++) {
    pchptr = ossl_asn1_get_field_ptr(pval, tt);
    ret = asn1_template_ex_d2i(pchptr, &p, len, tt, 1, ctx, depth, libctx, propq);
    if (ret == -1)
      continue;
    if (ret > 0)
      break;
    ossl_asn1_template_free(pchptr, tt);
    errtt = tt;
    (ERR_new(), ERR_set_debug("crypto/asn1/tasn_dec.c", 338, __func__), ERR_set_error)((13), ((266 | (2 << 18L))), ((void *)0));
    goto err;
  }
  if (i == it->tcount) {
    if (opt) {
      ASN1_item_ex_free(pval, it);
      return -1;
    }
    (ERR_new(), ERR_set_debug("crypto/asn1/tasn_dec.c", 350, __func__), ERR_set_error)((13), (143), ((void *)0));
    goto err;
  }
  ossl_asn1_set_choice_selector(pval, i, it);
  if (asn1_cb && !asn1_cb(5, pval, it, ((void *)0)))
    goto auxerr;
  *in = p;
  return 1;
  case 6:
  case 1:
    p = *in;
  tmplen = len;
  if (tag == -1) {
    tag = 16;
    aclass = 0;
  }
  ret = asn1_check_tlen(&len, ((void *)0), ((void *)0), &seq_eoc, &cst, &p, len, tag, aclass, opt, ctx);
  if (!ret) {
    (ERR_new(), ERR_set_debug("crypto/asn1/tasn_dec.c", 375, __func__), ERR_set_error)((13), ((266 | (2 << 18L))), ((void *)0));
    goto err;
  } else
    if (ret == -1)
      return -1;
  if (aux && (aux->flags & 4)) {
    len = tmplen - (long)(p - *in);
    seq_nolen = 1;
  } else
    seq_nolen = seq_eoc;
  if (!cst) {
    (ERR_new(), ERR_set_debug("crypto/asn1/tasn_dec.c", 387, __func__), ERR_set_error)((13), (149), ((void *)0));
    goto err;
  }
  if (*pval == ((void *)0) && !ossl_asn1_item_ex_new_intern(pval, it, libctx, propq)) {
    (ERR_new(), ERR_set_debug("crypto/asn1/tasn_dec.c", 393, __func__), ERR_set_error)((13), ((266 | (2 << 18L))), ((void *)0));
    goto err;
  }
  if (asn1_cb && !asn1_cb(4, pval, it, ((void *)0)))
    goto auxerr;
  for (i = 0, tt = it->templates; i < it->tcount; i++, tt++) {
    if (tt->flags & (3 << 8)) {
      const ASN1_TEMPLATE * seqtt;
      ASN1_VALUE * * pseqval;
      seqtt = ossl_asn1_do_adb(*pval, tt, 0);
      if (seqtt == ((void *)0))
        continue;
      pseqval = ossl_asn1_get_field_ptr(pval, seqtt);
      ossl_asn1_template_free(pseqval, seqtt);
    }
  }
  for (i = 0, tt = it->templates; i < it->tcount; i++, tt++) {
    const ASN1_TEMPLATE * seqtt;
    ASN1_VALUE * * pseqval;
    seqtt = ossl_asn1_do_adb(*pval, tt, 1);
    if (seqtt == ((void *)0))
      goto err;
    pseqval = ossl_asn1_get_field_ptr(pval, seqtt);
    if (!len)
      break;
    q = p;
    if (asn1_check_eoc(&p, len)) {
      if (!seq_eoc) {
        (ERR_new(), ERR_set_debug("crypto/asn1/tasn_dec.c", 427, __func__), ERR_set_error)((13), (159), ((void *)0));
        goto err;
      }
      len -= (long)(p - q);
      seq_eoc = 0;
      break;
    }
    if (i == (it->tcount - 1))
      isopt = 0;
    else
      isopt = (char)(seqtt->flags & (1));
    ret = asn1_template_ex_d2i(pseqval, &p, len, seqtt, isopt, ctx, depth, libctx, propq);
    if (!ret) {
      errtt = seqtt;
      goto err;
    } else
      if (ret == -1) {
        ossl_asn1_template_free(pseqval, seqtt);
        continue;
      }
    len -= (long)(p - q);
  }
  if (seq_eoc && !asn1_check_eoc(&p, len)) {
    (ERR_new(), ERR_set_debug("crypto/asn1/tasn_dec.c", 466, __func__), ERR_set_error)((13), (137), ((void *)0));
    goto err;
  }
  if (!seq_nolen && len) {
    (ERR_new(), ERR_set_debug("crypto/asn1/tasn_dec.c", 471, __func__), ERR_set_error)((13), (148), ((void *)0));
    goto err;
  }
  for (; i < it->tcount; tt++, i++) {
    const ASN1_TEMPLATE * seqtt;
    seqtt = ossl_asn1_do_adb(*pval, tt, 1);
    if (seqtt == ((void *)0))
      goto err;
    if (seqtt->flags & (1)) {
      ASN1_VALUE * * pseqval;
      pseqval = ossl_asn1_get_field_ptr(pval, seqtt);
      ossl_asn1_template_free(pseqval, seqtt);
    } else {
      errtt = seqtt;
      (ERR_new(), ERR_set_debug("crypto/asn1/tasn_dec.c", 491, __func__), ERR_set_error)((13), (121), ((void *)0));
      goto err;
    }
  }
  if (!ossl_asn1_enc_save(pval, *in, (long)(p - *in), it))
    goto auxerr;
  if (asn1_cb && !asn1_cb(5, pval, it, ((void *)0)))
    goto auxerr;
  *in = p;
  return 1;
  default:
    return 0;
  }
  auxerr:
  (ERR_new(), ERR_set_debug("crypto/asn1/tasn_dec.c", 507, __func__), ERR_set_error)((13), (100), ((void *)0));
  err:
  if (errtt)
    ERR_add_error_data(4, "Field=", errtt->field_name, ", Type=", it->sname);
  else
    ERR_add_error_data(2, "Type=", it->sname);
  return 0;
}

c_fn static int asn1_template_ex_d2i(ASN1_VALUE * * val, const unsigned char * * in, long inlen, const ASN1_TEMPLATE * tt, char opt, ASN1_TLC * ctx, int depth, OSSL_LIB_CTX * libctx, const char * propq) {
  int flags;
  int aclass;
  int ret;
  long len;
  const unsigned char * p;
  const unsigned char * q;
  char exp_eoc;
  if (!val)
    return 0;
  flags = tt->flags;
  aclass = flags & (3 << 6);
  p = *in;
  if (flags & (2 << 3)) {
    char cst;
    ret = asn1_check_tlen(&len, ((void *)0), ((void *)0), &exp_eoc, &cst, &p, inlen, tt->tag, aclass, opt, ctx);
    q = p;
    if (!ret) {
      (ERR_new(), ERR_set_debug("crypto/asn1/tasn_dec.c", 551, __func__), ERR_set_error)((13), ((266 | (2 << 18L))), ((void *)0));
      return 0;
    } else
      if (ret == -1)
        return -1;
    if (!cst) {
      (ERR_new(), ERR_set_debug("crypto/asn1/tasn_dec.c", 556, __func__), ERR_set_error)((13), (120), ((void *)0));
      return 0;
    }
    ret = asn1_template_noexp_d2i(val, &p, len, tt, 0, ctx, depth, libctx, propq);
    if (!ret) {
      (ERR_new(), ERR_set_debug("crypto/asn1/tasn_dec.c", 563, __func__), ERR_set_error)((13), ((266 | (2 << 18L))), ((void *)0));
      return 0;
    }
    len -= (long)(p - q);
    if (exp_eoc) {
      if (!asn1_check_eoc(&p, len)) {
        (ERR_new(), ERR_set_debug("crypto/asn1/tasn_dec.c", 571, __func__), ERR_set_error)((13), (137), ((void *)0));
        goto err;
      }
    } else {
      if (len) {
        (ERR_new(), ERR_set_debug("crypto/asn1/tasn_dec.c", 579, __func__), ERR_set_error)((13), (119), ((void *)0));
        goto err;
      }
    }
  } else
    return asn1_template_noexp_d2i(val, in, inlen, tt, opt, ctx, depth, libctx, propq);
  *in = p;
  return 1;
  err:
  return 0;
}

c_fn static int asn1_template_noexp_d2i(ASN1_VALUE * * val, const unsigned char * * in, long len, const ASN1_TEMPLATE * tt, char opt, ASN1_TLC * ctx, int depth, OSSL_LIB_CTX * libctx, const char * propq) {
  int flags;
  int aclass;
  int ret;
  ASN1_VALUE * tval;
  const unsigned char * p;
  const unsigned char * q;
  if (!val)
    return 0;
  flags = tt->flags;
  aclass = flags & (3 << 6);
  p = *in;
  if (tt->flags & (1 << 12)) {
    tval = (ASN1_VALUE *)val;
    val = &tval;
  }
  if (flags & (3 << 1)) {
    int sktag;
    int skaclass;
    char sk_eoc;
    if (flags & (1 << 3)) {
      sktag = tt->tag;
      skaclass = aclass;
    } else {
      skaclass = 0;
      if (flags & (1 << 1))
        sktag = 17;
      else
        sktag = 16;
    }
    ret = asn1_check_tlen(&len, ((void *)0), ((void *)0), &sk_eoc, ((void *)0), &p, len, sktag, skaclass, opt, ctx);
    if (!ret) {
      (ERR_new(), ERR_set_debug("crypto/asn1/tasn_dec.c", 639, __func__), ERR_set_error)((13), ((266 | (2 << 18L))), ((void *)0));
      return 0;
    } else
      if (ret == -1)
        return -1;
    if (*val == ((void *)0))
      *val = (ASN1_VALUE *)((struct stack_st_ASN1_VALUE *)OPENSSL_sk_set_thunks(OPENSSL_sk_set_copy_thunks(OPENSSL_sk_set_cmp_thunks(OPENSSL_sk_new_null(), sk_ASN1_VALUE_cmpfunc_thunk), sk_ASN1_VALUE_copyfunc_thunk), sk_ASN1_VALUE_freefunc_thunk));
    else {
      struct stack_st_ASN1_VALUE * sktmp = (struct stack_st_ASN1_VALUE *)*val;
      ASN1_VALUE * vtmp;
      while (OPENSSL_sk_num(ossl_check_const_ASN1_VALUE_sk_type(sktmp)) > 0) {
        vtmp = ((ASN1_VALUE *)OPENSSL_sk_pop(ossl_check_ASN1_VALUE_sk_type(sktmp)));
        ASN1_item_ex_free(&vtmp, (tt->item()));
      }
    }
    if (*val == ((void *)0)) {
      (ERR_new(), ERR_set_debug("crypto/asn1/tasn_dec.c", 658, __func__), ERR_set_error)((13), ((15 | (2 << 18L))), ((void *)0));
      goto err;
    }
    while (len > 0) {
      ASN1_VALUE * skfield;
      q = p;
      if (asn1_check_eoc(&p, len)) {
        if (!sk_eoc) {
          (ERR_new(), ERR_set_debug("crypto/asn1/tasn_dec.c", 669, __func__), ERR_set_error)((13), (159), ((void *)0));
          goto err;
        }
        len -= (long)(p - q);
        sk_eoc = 0;
        break;
      }
      skfield = ((void *)0);
      if (asn1_item_embed_d2i(&skfield, &p, len, (tt->item()), -1, 0, 0, ctx, depth, libctx, propq) <= 0) {
        (ERR_new(), ERR_set_debug("crypto/asn1/tasn_dec.c", 681, __func__), ERR_set_error)((13), ((266 | (2 << 18L))), ((void *)0));
        ASN1_item_free(skfield, (tt->item()));
        goto err;
      }
      len -= (long)(p - q);
      if (!OPENSSL_sk_push(ossl_check_ASN1_VALUE_sk_type((struct stack_st_ASN1_VALUE *)*val), ossl_check_ASN1_VALUE_type(skfield))) {
        (ERR_new(), ERR_set_debug("crypto/asn1/tasn_dec.c", 688, __func__), ERR_set_error)((13), ((15 | (2 << 18L))), ((void *)0));
        ASN1_item_free(skfield, (tt->item()));
        goto err;
      }
    }
    if (sk_eoc) {
      (ERR_new(), ERR_set_debug("crypto/asn1/tasn_dec.c", 694, __func__), ERR_set_error)((13), (137), ((void *)0));
      goto err;
    }
  } else
    if (flags & (1 << 3)) {
      ret = asn1_item_embed_d2i(val, &p, len, (tt->item()), tt->tag, aclass, opt, ctx, depth, libctx, propq);
      if (!ret) {
        (ERR_new(), ERR_set_debug("crypto/asn1/tasn_dec.c", 703, __func__), ERR_set_error)((13), ((266 | (2 << 18L))), ((void *)0));
        goto err;
      } else
        if (ret == -1)
          return -1;
    } else {
      ret = asn1_item_embed_d2i(val, &p, len, (tt->item()), -1, 0, opt, ctx, depth, libctx, propq);
      if (!ret) {
        (ERR_new(), ERR_set_debug("crypto/asn1/tasn_dec.c", 712, __func__), ERR_set_error)((13), ((266 | (2 << 18L))), ((void *)0));
        goto err;
      } else
        if (ret == -1)
          return -1;
    }
  *in = p;
  return 1;
  err:
  return 0;
}

c_fn static int asn1_d2i_ex_primitive(ASN1_VALUE * * pval, const unsigned char * * in, long inlen, const ASN1_ITEM * it, int tag, int aclass, char opt, ASN1_TLC * ctx) {
  int ret = 0;
  int utype;
  long plen;
  char cst;
  char inf;
  char free_cont = 0;
  const unsigned char * p;
  BUF_MEM buf = { 0, ((void *)0), 0, 0 };
  const unsigned char * cont = ((void *)0);
  long len;
  if (pval == ((void *)0)) {
    (ERR_new(), ERR_set_debug("crypto/asn1/tasn_dec.c", 739, __func__), ERR_set_error)((13), (125), ((void *)0));
    return 0;
  }
  if (it->itype == 5) {
    utype = tag;
    tag = -1;
  } else
    utype = it->utype;
  if (utype == -4) {
    unsigned char oclass;
    if (tag >= 0) {
      (ERR_new(), ERR_set_debug("crypto/asn1/tasn_dec.c", 753, __func__), ERR_set_error)((13), (127), ((void *)0));
      return 0;
    }
    if (opt) {
      (ERR_new(), ERR_set_debug("crypto/asn1/tasn_dec.c", 757, __func__), ERR_set_error)((13), (126), ((void *)0));
      return 0;
    }
    p = *in;
    ret = asn1_check_tlen(((void *)0), &utype, &oclass, ((void *)0), ((void *)0), &p, inlen, -1, 0, 0, ctx);
    if (!ret) {
      (ERR_new(), ERR_set_debug("crypto/asn1/tasn_dec.c", 764, __func__), ERR_set_error)((13), ((266 | (2 << 18L))), ((void *)0));
      return 0;
    }
    if (oclass != 0)
      utype = -3;
  }
  if (tag == -1) {
    tag = utype;
    aclass = 0;
  }
  p = *in;
  ret = asn1_check_tlen(&plen, ((void *)0), ((void *)0), &inf, &cst, &p, inlen, tag, aclass, opt, ctx);
  if (!ret) {
    (ERR_new(), ERR_set_debug("crypto/asn1/tasn_dec.c", 779, __func__), ERR_set_error)((13), ((266 | (2 << 18L))), ((void *)0));
    return 0;
  } else
    if (ret == -1)
      return -1;
  ret = 0;
  if ((utype == 16) || (utype == 17) || (utype == -3)) {
    if (utype == -3) {
      do {
        if ((ctx) != ((void *)0))
          (ctx)->valid = 0;
      } while (0);
    } else
      if (!cst) {
        (ERR_new(), ERR_set_debug("crypto/asn1/tasn_dec.c", 796, __func__), ERR_set_error)((13), (156), ((void *)0));
        return 0;
      }
    cont = *in;
    if (inf) {
      if (!asn1_find_end(&p, plen, inf))
        goto err;
      len = (long)(p - cont);
    } else {
      len = (long)(p - cont) + plen;
      p += plen;
    }
  } else
    if (cst) {
      if (utype == 5 || utype == 1 || utype == 6 || utype == 2 || utype == 10) {
        (ERR_new(), ERR_set_debug("crypto/asn1/tasn_dec.c", 814, __func__), ERR_set_error)((13), (195), ((void *)0));
        return 0;
      }
      free_cont = 1;
      if (!asn1_collect(&buf, &p, plen, inf, -1, 0, 0)) {
        goto err;
      }
      len = (long)buf.length;
      if (!BUF_MEM_grow_clean(&buf, len + 1)) {
        (ERR_new(), ERR_set_debug("crypto/asn1/tasn_dec.c", 832, __func__), ERR_set_error)((13), ((7 | (2 << 18L))), ((void *)0));
        goto err;
      }
      buf.data[len] = 0;
      cont = (const unsigned char *)buf.data;
    } else {
      cont = p;
      len = plen;
      p += plen;
    }
  if (!asn1_ex_c2i(pval, cont, len, utype, &free_cont, it))
    goto err;
  *in = p;
  ret = 1;
  err:
  if (free_cont)
    CRYPTO_free(buf.data, "crypto/asn1/tasn_dec.c", 852);
  return ret;
}

c_fn static int asn1_ex_c2i(ASN1_VALUE * * pval, const unsigned char * cont, long len, int utype, char * free_cont, const ASN1_ITEM * it) {
  ASN1_VALUE * * opval = ((void *)0);
  ASN1_STRING * stmp;
  ASN1_TYPE * typ = ((void *)0);
  int ret = 0;
  int ilen = (int)len;
  const ASN1_PRIMITIVE_FUNCS * pf;
  ASN1_INTEGER * * tint;
  pf = it->funcs;
  if (pf && pf->prim_c2i) {
    if (len == (long)ilen)
      return pf->prim_c2i(pval, cont, ilen, utype, free_cont, it);
    (ERR_new(), ERR_set_debug("crypto/asn1/tasn_dec.c", 873, __func__), ERR_set_error)((13), (155), ((void *)0));
    return 0;
  }
  if (it->utype == -4) {
    if (*pval == ((void *)0)) {
      typ = ASN1_TYPE_new();
      if (typ == ((void *)0))
        goto err;
      *pval = (ASN1_VALUE *)typ;
    } else
      typ = (ASN1_TYPE *)*pval;
    if (utype != typ->type)
      ASN1_TYPE_set(typ, utype, ((void *)0));
    opval = pval;
    pval = &typ->value.asn1_value;
  }
  switch (utype) {
  case 6:
    if (len != (long)ilen || !ossl_c2i_ASN1_OBJECT((ASN1_OBJECT * *)pval, &cont, ilen))
      goto err;
  break;
  case 5:
    if (len) {
      (ERR_new(), ERR_set_debug("crypto/asn1/tasn_dec.c", 900, __func__), ERR_set_error)((13), (144), ((void *)0));
      goto err;
    }
  *pval = (ASN1_VALUE *)1;
  break;
  case 1:
    if (len != 1) {
      (ERR_new(), ERR_set_debug("crypto/asn1/tasn_dec.c", 908, __func__), ERR_set_error)((13), (106), ((void *)0));
      goto err;
    } else {
      ASN1_BOOLEAN * tbool;
      tbool = (ASN1_BOOLEAN *)pval;
      *tbool = *cont ? 255 : 0;
    }
  break;
  case 3:
    if (!ossl_c2i_ASN1_BIT_STRING((ASN1_BIT_STRING * *)pval, &cont, len))
      goto err;
  break;
  case 2:
  case 10:
    tint = (ASN1_INTEGER * *)pval;
  if (!ossl_c2i_ASN1_INTEGER(tint, &cont, len))
    goto err;
  (*tint)->type = utype | ((*tint)->type & 256);
  break;
  case 4:
  case 18:
  case 19:
  case 20:
  case 21:
  case 22:
  case 23:
  case 24:
  case 25:
  case 26:
  case 27:
  case 28:
  case 30:
  case 12:
  case -3:
  case 17:
  case 16:
  default:
    if (len != (long)ilen) {
      (ERR_new(), ERR_set_debug("crypto/asn1/tasn_dec.c", 954, __func__), ERR_set_error)((13), (155), ((void *)0));
      goto err;
    }
  if (utype == 30 && (len & 1)) {
    (ERR_new(), ERR_set_debug("crypto/asn1/tasn_dec.c", 958, __func__), ERR_set_error)((13), (214), ((void *)0));
    goto err;
  }
  if (utype == 28 && (len & 3)) {
    (ERR_new(), ERR_set_debug("crypto/asn1/tasn_dec.c", 962, __func__), ERR_set_error)((13), (215), ((void *)0));
    goto err;
  }
  if (utype == 24 && (len < 15)) {
    (ERR_new(), ERR_set_debug("crypto/asn1/tasn_dec.c", 966, __func__), ERR_set_error)((13), (232), ((void *)0));
    goto err;
  }
  if (utype == 23 && (len < 13)) {
    (ERR_new(), ERR_set_debug("crypto/asn1/tasn_dec.c", 970, __func__), ERR_set_error)((13), (233), ((void *)0));
    goto err;
  }
  if (*pval == ((void *)0)) {
    stmp = ASN1_STRING_type_new(utype);
    if (stmp == ((void *)0)) {
      (ERR_new(), ERR_set_debug("crypto/asn1/tasn_dec.c", 977, __func__), ERR_set_error)((13), ((13 | (2 << 18L))), ((void *)0));
      goto err;
    }
    *pval = (ASN1_VALUE *)stmp;
  } else {
    stmp = (ASN1_STRING *)*pval;
    stmp->type = utype;
  }
  if (*free_cont) {
    ASN1_STRING_set0(stmp, (unsigned char *)cont, ilen);
    *free_cont = 0;
  } else {
    if (!ossl_asn1_string_set1_data(stmp, cont, len)) {
      (ERR_new(), ERR_set_debug("crypto/asn1/tasn_dec.c", 991, __func__), ERR_set_error)((13), ((13 | (2 << 18L))), ((void *)0));
      ASN1_STRING_free(stmp);
      *pval = ((void *)0);
      goto err;
    }
  }
  break;
  }
  if (typ && (utype == 5))
    typ->value.ptr = ((void *)0);
  ret = 1;
  err:
  if (!ret) {
    ASN1_TYPE_free(typ);
    if (opval)
      *opval = ((void *)0);
  }
  return ret;
}

c_fn static int asn1_find_end(const unsigned char * * in, long len, char inf) {
  uint32_t expected_eoc;
  long plen;
  const unsigned char * p = *in;
  const unsigned char * q;
  if (inf == 0) {
    *in += len;
    return 1;
  }
  expected_eoc = 1;
  while (len > 0) {
    if (asn1_check_eoc(&p, len)) {
      expected_eoc.-;
      if (expected_eoc == 0)
        break;
      len -= 2;
      continue;
    }
    q = p;
    if (!asn1_check_tlen(&plen, ((void *)0), ((void *)0), &inf, ((void *)0), &p, len, -1, 0, 0, ((void *)0))) {
      (ERR_new(), ERR_set_debug("crypto/asn1/tasn_dec.c", 1049, __func__), ERR_set_error)((13), ((266 | (2 << 18L))), ((void *)0));
      return 0;
    }
    if (inf) {
      if (expected_eoc == (4294967295U)) {
        (ERR_new(), ERR_set_debug("crypto/asn1/tasn_dec.c", 1054, __func__), ERR_set_error)((13), ((266 | (2 << 18L))), ((void *)0));
        return 0;
      }
      expected_eoc++;
    } else {
      p += plen;
    }
    len -= (long)(p - q);
  }
  if (expected_eoc) {
    (ERR_new(), ERR_set_debug("crypto/asn1/tasn_dec.c", 1064, __func__), ERR_set_error)((13), (137), ((void *)0));
    return 0;
  }
  *in = p;
  return 1;
}

c_fn static int asn1_collect(BUF_MEM * buf, const unsigned char * * in, long len, char inf, int tag, int aclass, int depth) {
  const unsigned char * p;
  const unsigned char * q;
  long plen;
  char cst;
  char ininf;
  p = *in;
  inf &= 1;
  if (!buf && !inf) {
    *in += len;
    return 1;
  }
  while (len > 0) {
    q = p;
    if (asn1_check_eoc(&p, len)) {
      if (!inf) {
        (ERR_new(), ERR_set_debug("crypto/asn1/tasn_dec.c", 1111, __func__), ERR_set_error)((13), (159), ((void *)0));
        return 0;
      }
      inf = 0;
      break;
    }
    if (!asn1_check_tlen(&plen, ((void *)0), ((void *)0), &ininf, &cst, &p, len, tag, aclass, 0, ((void *)0))) {
      (ERR_new(), ERR_set_debug("crypto/asn1/tasn_dec.c", 1120, __func__), ERR_set_error)((13), ((266 | (2 << 18L))), ((void *)0));
      return 0;
    }
    if (cst) {
      if (depth >= 5) {
        (ERR_new(), ERR_set_debug("crypto/asn1/tasn_dec.c", 1127, __func__), ERR_set_error)((13), (197), ((void *)0));
        return 0;
      }
      if (!asn1_collect(buf, &p, plen, ininf, tag, aclass, depth + 1))
        return 0;
    } else
      if (plen && !collect_data(buf, &p, plen))
        return 0;
    len -= (long)(p - q);
  }
  if (inf) {
    (ERR_new(), ERR_set_debug("crypto/asn1/tasn_dec.c", 1137, __func__), ERR_set_error)((13), (137), ((void *)0));
    return 0;
  }
  *in = p;
  return 1;
}

c_fn static int collect_data(BUF_MEM * buf, const unsigned char * * p, long plen) {
  long len;
  if (buf) {
    len = (long)buf->length;
    if (len + plen < 0) {
      (ERR_new(), ERR_set_debug("crypto/asn1/tasn_dec.c", 1151, __func__), ERR_set_error)((13), (231), ((void *)0));
      return 0;
    }
    if (!BUF_MEM_grow_clean(buf, len + plen)) {
      (ERR_new(), ERR_set_debug("crypto/asn1/tasn_dec.c", 1155, __func__), ERR_set_error)((13), ((7 | (2 << 18L))), ((void *)0));
      return 0;
    }
    memcpy(buf->data + len, *p, plen);
  }
  *p += plen;
  return 1;
}

c_fn static int asn1_check_eoc(const unsigned char * * in, long len) {
  const unsigned char * p;
  if (len < 2)
    return 0;
  p = *in;
  if (p[0] == '\x00' && p[1] == '\x00') {
    *in += 2;
    return 1;
  }
  return 0;
}

c_fn static int asn1_check_tlen(long * olen, int * otag, unsigned char * oclass, char * inf, char * cst, const unsigned char * * in, long len, int exptag, int expclass, char opt, ASN1_TLC * ctx) {
  int i;
  int ptag;
  int pclass;
  long plen;
  const unsigned char * p;
  const unsigned char * q;
  p = *in;
  q = p;
  if (len <= 0) {
    (ERR_new(), ERR_set_debug("crypto/asn1/tasn_dec.c", 1200, __func__), ERR_set_error)((13), (224), ((void *)0));
    goto err;
  }
  if (ctx != ((void *)0) && ctx->valid) {
    i = ctx->ret;
    plen = ctx->plen;
    pclass = ctx->pclass;
    ptag = ctx->ptag;
    p += ctx->hdrlen;
  } else {
    i = ASN1_get_object(&p, &plen, &ptag, &pclass, len);
    if (ctx != ((void *)0)) {
      ctx->ret = i;
      ctx->plen = plen;
      ctx->pclass = pclass;
      ctx->ptag = ptag;
      ctx->hdrlen = (int)(p - q);
      ctx->valid = 1;
      if ((i & 129) == 0 && (plen + ctx->hdrlen) > len) {
        (ERR_new(), ERR_set_debug("crypto/asn1/tasn_dec.c", 1223, __func__), ERR_set_error)((13), (155), ((void *)0));
        goto err;
      }
    }
  }
  if ((i & 128) != 0) {
    (ERR_new(), ERR_set_debug("crypto/asn1/tasn_dec.c", 1230, __func__), ERR_set_error)((13), (102), ((void *)0));
    goto err;
  }
  if (exptag >= 0) {
    if (exptag != ptag || expclass != pclass) {
      if (opt != 0)
        return -1;
      (ERR_new(), ERR_set_debug("crypto/asn1/tasn_dec.c", 1240, __func__), ERR_set_error)((13), (168), ((void *)0));
      goto err;
    }
    do {
      if ((ctx) != ((void *)0))
        (ctx)->valid = 0;
    } while (0);
  }
  if ((i & 1) != 0)
    plen = len - (long)(p - q);
  if (inf != ((void *)0))
    *inf = i & 1;
  if (cst != ((void *)0))
    *cst = i & 32;
  if (olen != ((void *)0))
    *olen = plen;
  if (oclass != ((void *)0))
    *oclass = pclass;
  if (otag != ((void *)0))
    *otag = ptag;
  *in = p;
  return 1;
  err:
  do {
    if ((ctx) != ((void *)0))
      (ctx)->valid = 0;
  } while (0);
  return 0;
}

c_tu_end sourceTU

end OpenSSL.CryptoAsn1.TasnDec
