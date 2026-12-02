import C99.DSL

set_option maxRecDepth 2000000
set_option maxHeartbeats 0

namespace OpenSSL.CryptoAsn1.TasnNew

open C99

c_tu_begin sourceTU "crypto/asn1/tasn_new.c"


c_typedef unsigned long size_t;

c_fwd struct stack_st;

c_typedef struct stack_st OPENSSL_STACK;

c_typedef void (*OPENSSL_sk_freefunc)(void *);

c_typedef void (*OPENSSL_sk_freefunc_thunk)(OPENSSL_sk_freefunc, void *);

c_typedef void * (*OPENSSL_sk_copyfunc)(const void *);

c_typedef void * (*OPENSSL_sk_copyfunc_thunk)(OPENSSL_sk_copyfunc, const void *);

c_proto OPENSSL_STACK * OPENSSL_sk_new_null(void);

c_proto OPENSSL_STACK * OPENSSL_sk_set_thunks(OPENSSL_STACK * st, OPENSSL_sk_freefunc_thunk f_thunk);

c_typedef int (*c2lean_fp_1)(const void *, const void *);

c_proto OPENSSL_STACK * OPENSSL_sk_set_cmp_thunks(OPENSSL_STACK * st, int (*c_thunk)(c2lean_fp_1, const void *, const void *));

c_proto OPENSSL_STACK * OPENSSL_sk_set_copy_thunks(OPENSSL_STACK * st, OPENSSL_sk_copyfunc_thunk cp_thunk);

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

c_fwd struct ossl_lib_ctx_st;

c_typedef struct ossl_lib_ctx_st OSSL_LIB_CTX;

c_pp "void * CRYPTO_malloc(size_t, const char *, int) __attribute__((malloc));"
c_proto void * CRYPTO_malloc(size_t num, const char * file, int line);

c_pp "void * CRYPTO_zalloc(size_t, const char *, int) __attribute__((malloc));"
c_proto void * CRYPTO_zalloc(size_t num, const char * file, int line);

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

c_proto ASN1_STRING * ASN1_STRING_type_new(int type);

c_proto ASN1_OBJECT * OBJ_nid2obj(int n);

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

c_proto int ASN1_item_ex_new(ASN1_VALUE * * pval, const ASN1_ITEM * it);

c_pp "extern void * memset(void *, int, size_t) __attribute__((nothrow, nonnull(1)));"
c_proto extern void * memset(void * __s, int __c, size_t __n);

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

c_proto int ossl_asn1_set_choice_selector(ASN1_VALUE * * pval, int value, const ASN1_ITEM * it);

c_proto ASN1_VALUE * * ossl_asn1_get_field_ptr(ASN1_VALUE * * pval, const ASN1_TEMPLATE * tt);

c_proto int ossl_asn1_do_lock(ASN1_VALUE * * pval, int op, const ASN1_ITEM * it);

c_proto void ossl_asn1_enc_init(ASN1_VALUE * * pval, const ASN1_ITEM * it);

c_proto void ossl_asn1_item_embed_free(ASN1_VALUE * * pval, const ASN1_ITEM * it, int embed);

c_proto static int asn1_item_embed_new(ASN1_VALUE * * pval, const ASN1_ITEM * it, int embed, OSSL_LIB_CTX * libctx, const char * propq);

c_proto static int asn1_primitive_new(ASN1_VALUE * * pval, const ASN1_ITEM * it, int embed);

c_proto static void asn1_item_clear(ASN1_VALUE * * pval, const ASN1_ITEM * it);

c_proto static int asn1_template_new(ASN1_VALUE * * pval, const ASN1_TEMPLATE * tt, OSSL_LIB_CTX * libctx, const char * propq);

c_proto static void asn1_template_clear(ASN1_VALUE * * pval, const ASN1_TEMPLATE * tt);

c_proto static void asn1_primitive_clear(ASN1_VALUE * * pval, const ASN1_ITEM * it);

c_fn ASN1_VALUE * ASN1_item_new(const ASN1_ITEM * it) {
  ASN1_VALUE * ret = ((void *)0);
  if (ASN1_item_ex_new(&ret, it) > 0)
    return ret;
  return ((void *)0);
}

c_fn ASN1_VALUE * ASN1_item_new_ex(const ASN1_ITEM * it, OSSL_LIB_CTX * libctx, const char * propq) {
  ASN1_VALUE * ret = ((void *)0);
  if (asn1_item_embed_new(&ret, it, 0, libctx, propq) > 0)
    return ret;
  return ((void *)0);
}

c_fn int ossl_asn1_item_ex_new_intern(ASN1_VALUE * * pval, const ASN1_ITEM * it, OSSL_LIB_CTX * libctx, const char * propq) {
  return asn1_item_embed_new(pval, it, 0, libctx, propq);
}

c_fn int ASN1_item_ex_new(ASN1_VALUE * * pval, const ASN1_ITEM * it) {
  return asn1_item_embed_new(pval, it, 0, ((void *)0), ((void *)0));
}

c_fn static int asn1_item_embed_new(ASN1_VALUE * * pval, const ASN1_ITEM * it, int embed, OSSL_LIB_CTX * libctx, const char * propq) {
  const ASN1_TEMPLATE * tt = ((void *)0);
  const ASN1_EXTERN_FUNCS * ef;
  const ASN1_AUX * aux = it->funcs;
  ASN1_aux_cb * asn1_cb;
  ASN1_VALUE * * pseqval;
  int i;
  if (aux && aux->asn1_cb)
    asn1_cb = aux->asn1_cb;
  else
    asn1_cb = 0;
  switch (it->itype) {
  case 4:
    ef = it->funcs;
  if (ef != ((void *)0)) {
    if (ef->asn1_ex_new_ex != ((void *)0)) {
      if (!ef->asn1_ex_new_ex(pval, it, libctx, propq))
        goto asn1err;
    } else
      if (ef->asn1_ex_new != ((void *)0)) {
        if (!ef->asn1_ex_new(pval, it))
          goto asn1err;
      }
  }
  break;
  case 0:
    if (it->templates) {
      if (!asn1_template_new(pval, it->templates, libctx, propq))
        goto asn1err;
    } else
      if (!asn1_primitive_new(pval, it, embed))
        goto asn1err;
  break;
  case 5:
    if (!asn1_primitive_new(pval, it, embed))
      goto asn1err;
  break;
  case 2:
    if (asn1_cb) {
      i = asn1_cb(0, pval, it, ((void *)0));
      if (!i)
        goto auxerr;
      if (i == 2) {
        return 1;
      }
    }
  if (embed) {
    memset(*pval, 0, it->size);
  } else {
    *pval = CRYPTO_zalloc(it->size, "crypto/asn1/tasn_new.c", 113);
    if (*pval == ((void *)0))
      return 0;
  }
  ossl_asn1_set_choice_selector(pval, -1, it);
  if (asn1_cb && !asn1_cb(1, pval, it, ((void *)0)))
    goto auxerr2;
  break;
  case 6:
  case 1:
    if (asn1_cb) {
      i = asn1_cb(0, pval, it, ((void *)0));
      if (!i)
        goto auxerr;
      if (i == 2) {
        return 1;
      }
    }
  if (embed) {
    memset(*pval, 0, it->size);
  } else {
    *pval = CRYPTO_zalloc(it->size, "crypto/asn1/tasn_new.c", 135);
    if (*pval == ((void *)0))
      return 0;
  }
  if (ossl_asn1_do_lock(pval, 0, it) < 0) {
    if (!embed) {
      CRYPTO_free(*pval, "crypto/asn1/tasn_new.c", 142);
      *pval = ((void *)0);
    }
    goto asn1err;
  }
  ossl_asn1_enc_init(pval, it);
  for (i = 0, tt = it->templates; i < it->tcount; tt++, i++) {
    pseqval = ossl_asn1_get_field_ptr(pval, tt);
    if (!asn1_template_new(pseqval, tt, libctx, propq))
      goto asn1err2;
  }
  if (asn1_cb && !asn1_cb(1, pval, it, ((void *)0)))
    goto auxerr2;
  break;
  }
  return 1;
  asn1err2:
  ossl_asn1_item_embed_free(pval, it, embed);
  asn1err:
  (ERR_new(), ERR_set_debug("crypto/asn1/tasn_new.c", 162, __func__), ERR_set_error)((13), ((13 | (2 << 18L))), ((void *)0));
  return 0;
  auxerr2:
  ossl_asn1_item_embed_free(pval, it, embed);
  auxerr:
  (ERR_new(), ERR_set_debug("crypto/asn1/tasn_new.c", 168, __func__), ERR_set_error)((13), (100), ((void *)0));
  return 0;
}

c_fn static void asn1_item_clear(ASN1_VALUE * * pval, const ASN1_ITEM * it) {
  const ASN1_EXTERN_FUNCS * ef;
  switch (it->itype) {
  case 4:
    ef = it->funcs;
  if (ef && ef->asn1_ex_clear)
    ef->asn1_ex_clear(pval, it);
  else
    *pval = ((void *)0);
  break;
  case 0:
    if (it->templates)
      asn1_template_clear(pval, it->templates);
    else
      asn1_primitive_clear(pval, it);
  break;
  case 5:
    asn1_primitive_clear(pval, it);
  break;
  case 2:
  case 1:
  case 6:
    *pval = ((void *)0);
  break;
  }
}

c_fn static int asn1_template_new(ASN1_VALUE * * pval, const ASN1_TEMPLATE * tt, OSSL_LIB_CTX * libctx, const char * propq) {
  const ASN1_ITEM * it = (tt->item());
  int embed = tt->flags & (1 << 12);
  ASN1_VALUE * tval;
  int ret;
  if (embed) {
    tval = (ASN1_VALUE *)pval;
    pval = &tval;
  }
  if (tt->flags & (1)) {
    asn1_template_clear(pval, tt);
    return 1;
  }
  if (tt->flags & (3 << 8)) {
    *pval = ((void *)0);
    return 1;
  }
  if (tt->flags & (3 << 1)) {
    struct stack_st_ASN1_VALUE * skval;
    skval = ((struct stack_st_ASN1_VALUE *)OPENSSL_sk_set_thunks(OPENSSL_sk_set_copy_thunks(OPENSSL_sk_set_cmp_thunks(OPENSSL_sk_new_null(), sk_ASN1_VALUE_cmpfunc_thunk), sk_ASN1_VALUE_copyfunc_thunk), sk_ASN1_VALUE_freefunc_thunk));
    if (!skval) {
      (ERR_new(), ERR_set_debug("crypto/asn1/tasn_new.c", 231, __func__), ERR_set_error)((13), ((15 | (2 << 18L))), ((void *)0));
      ret = 0;
      goto done;
    }
    *pval = (ASN1_VALUE *)skval;
    ret = 1;
    goto done;
  }
  ret = asn1_item_embed_new(pval, it, embed, libctx, propq);
  done:
  return ret;
}

c_fn static void asn1_template_clear(ASN1_VALUE * * pval, const ASN1_TEMPLATE * tt) {
  if (tt->flags & ((3 << 8) | (3 << 1)))
    *pval = ((void *)0);
  else
    asn1_item_clear(pval, (tt->item()));
}

c_fn static int asn1_primitive_new(ASN1_VALUE * * pval, const ASN1_ITEM * it, int embed) {
  ASN1_TYPE * typ;
  ASN1_STRING * str;
  int utype;
  if (!it)
    return 0;
  if (it->funcs) {
    const ASN1_PRIMITIVE_FUNCS * pf = it->funcs;
    if (embed) {
      if (pf->prim_clear) {
        pf->prim_clear(pval, it);
        return 1;
      }
    } else
      if (pf->prim_new) {
        return pf->prim_new(pval, it);
      }
  }
  if (it->itype == 5)
    utype = -1;
  else
    utype = it->utype;
  switch (utype) {
  case 6:
    *pval = (ASN1_VALUE *)OBJ_nid2obj(0);
  return 1;
  case 1:
    *(ASN1_BOOLEAN *)pval = it->size;
  return 1;
  case 5:
    *pval = (ASN1_VALUE *)1;
  return 1;
  case -4:
    if ((typ = CRYPTO_malloc((sizeof((*typ))), "crypto/asn1/tasn_new.c", 299)) == ((void *)0))
      return 0;
  typ->value.ptr = ((void *)0);
  typ->type = -1;
  *pval = (ASN1_VALUE *)typ;
  break;
  default:
    if (embed) {
      str = *(ASN1_STRING * *)pval;
      memset(str, 0, (sizeof((*str))));
      str->type = utype;
      str->flags = 128;
    } else {
      str = ASN1_STRING_type_new(utype);
      *pval = (ASN1_VALUE *)str;
    }
  if (it->itype == 5 && str)
    str->flags |= 64;
  break;
  }
  if (*pval)
    return 1;
  return 0;
}

c_fn static void asn1_primitive_clear(ASN1_VALUE * * pval, const ASN1_ITEM * it) {
  int utype;
  if (it && it->funcs) {
    const ASN1_PRIMITIVE_FUNCS * pf = it->funcs;
    if (pf->prim_clear)
      pf->prim_clear(pval, it);
    else
      *pval = ((void *)0);
    return;
  }
  if (!it || (it->itype == 5))
    utype = -1;
  else
    utype = it->utype;
  if (utype == 1)
    *(ASN1_BOOLEAN *)pval = it->size;
  else
    *pval = ((void *)0);
}

c_tu_end sourceTU

end OpenSSL.CryptoAsn1.TasnNew
