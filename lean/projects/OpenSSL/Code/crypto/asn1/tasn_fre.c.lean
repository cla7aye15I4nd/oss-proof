import C99.DSL

set_option maxRecDepth 2000000
set_option maxHeartbeats 0

namespace OpenSSL.CryptoAsn1.TasnFre

open C99

c_tu_begin sourceTU "crypto/asn1/tasn_fre.c"

c_fwd struct stack_st;

c_typedef struct stack_st OPENSSL_STACK;

c_proto int OPENSSL_sk_num(const OPENSSL_STACK * arg0);

c_proto void * OPENSSL_sk_value(const OPENSSL_STACK * arg0, int arg1);

c_proto void OPENSSL_sk_free(OPENSSL_STACK * arg0);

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

c_proto void CRYPTO_free(void * ptr, const char * file, int line);

c_pp "void OPENSSL_die(const char *, const char *, int) __attribute__((noreturn));"
c_proto void OPENSSL_die(const char * assertion, const char * file, int line);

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

c_proto void ASN1_OBJECT_free(ASN1_OBJECT * a);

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

c_pp "__attribute__((unused))"
c_fn static inline const OPENSSL_STACK * ossl_check_const_ASN1_VALUE_sk_type(const struct stack_st_ASN1_VALUE * sk) {
  return (const OPENSSL_STACK *)sk;
}

c_pp "__attribute__((unused))"
c_fn static inline OPENSSL_STACK * ossl_check_ASN1_VALUE_sk_type(struct stack_st_ASN1_VALUE * sk) {
  return (OPENSSL_STACK *)sk;
}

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

c_proto void ossl_asn1_string_free_internal(ASN1_STRING * a, int clear, int embed);

c_proto int ossl_asn1_get_choice_selector(ASN1_VALUE * * pval, const ASN1_ITEM * it);

c_proto ASN1_VALUE * * ossl_asn1_get_field_ptr(ASN1_VALUE * * pval, const ASN1_TEMPLATE * tt);

c_proto const ASN1_TEMPLATE * ossl_asn1_do_adb(const ASN1_VALUE * val, const ASN1_TEMPLATE * tt, int nullerr);

c_proto int ossl_asn1_do_lock(ASN1_VALUE * * pval, int op, const ASN1_ITEM * it);

c_proto void ossl_asn1_enc_free(ASN1_VALUE * * pval, const ASN1_ITEM * it);

c_proto void ossl_asn1_item_embed_free(ASN1_VALUE * * pval, const ASN1_ITEM * it, int embed);

c_proto void ossl_asn1_primitive_free(ASN1_VALUE * * pval, const ASN1_ITEM * it, int embed);

c_proto void ossl_asn1_template_free(ASN1_VALUE * * pval, const ASN1_TEMPLATE * tt);

c_fn void ASN1_item_free(ASN1_VALUE * val, const ASN1_ITEM * it) {
  ossl_asn1_item_embed_free(&val, it, 0);
}

c_fn void ASN1_item_ex_free(ASN1_VALUE * * pval, const ASN1_ITEM * it) {
  ossl_asn1_item_embed_free(pval, it, 0);
}

c_fn void ossl_asn1_item_embed_free(ASN1_VALUE * * pval, const ASN1_ITEM * it, int embed) {
  const ASN1_TEMPLATE * tt = ((void *)0);
  const ASN1_TEMPLATE * seqtt;
  const ASN1_EXTERN_FUNCS * ef;
  const ASN1_AUX * aux = it->funcs;
  ASN1_aux_cb * asn1_cb;
  int i;
  if (pval == ((void *)0))
    return;
  if ((it->itype != 0) && *pval == ((void *)0))
    return;
  if (aux && aux->asn1_cb)
    asn1_cb = aux->asn1_cb;
  else
    asn1_cb = 0;
  switch (it->itype) {
  case 0:
    if (it->templates)
      ossl_asn1_template_free(pval, it->templates);
    else
      ossl_asn1_primitive_free(pval, it, embed);
  break;
  case 5:
    ossl_asn1_primitive_free(pval, it, embed);
  break;
  case 2:
    if (asn1_cb) {
      i = asn1_cb(2, pval, it, ((void *)0));
      if (i == 2)
        return;
    }
  i = ossl_asn1_get_choice_selector(pval, it);
  if ((i >= 0) && (i < it->tcount)) {
    ASN1_VALUE * * pchval;
    tt = it->templates + i;
    pchval = ossl_asn1_get_field_ptr(pval, tt);
    ossl_asn1_template_free(pchval, tt);
  }
  if (asn1_cb)
    asn1_cb(3, pval, it, ((void *)0));
  if (embed == 0) {
    CRYPTO_free(*pval, "crypto/asn1/tasn_fre.c", 75);
    *pval = ((void *)0);
  }
  break;
  case 4:
    ef = it->funcs;
  if (ef && ef->asn1_ex_free)
    ef->asn1_ex_free(pval, it);
  break;
  case 6:
  case 1:
    if (ossl_asn1_do_lock(pval, -1, it) != 0) {
      (void)((embed == 0) ? 0 : (OPENSSL_die("assertion failed: embed == 0", "crypto/asn1/tasn_fre.c", 90), 1));
      *pval = ((void *)0);
      return;
    }
  if (asn1_cb) {
    i = asn1_cb(2, pval, it, ((void *)0));
    if (i == 2)
      return;
  }
  ossl_asn1_enc_free(pval, it);
  tt = it->templates + it->tcount;
  for (i = 0; i < it->tcount; i++) {
    ASN1_VALUE * * pseqval;
    tt.-;
    seqtt = ossl_asn1_do_adb(*pval, tt, 0);
    if (!seqtt)
      continue;
    pseqval = ossl_asn1_get_field_ptr(pval, seqtt);
    ossl_asn1_template_free(pseqval, seqtt);
  }
  if (asn1_cb)
    asn1_cb(3, pval, it, ((void *)0));
  if (embed == 0) {
    CRYPTO_free(*pval, "crypto/asn1/tasn_fre.c", 119);
    *pval = ((void *)0);
  }
  break;
  }
}

c_fn void ossl_asn1_template_free(ASN1_VALUE * * pval, const ASN1_TEMPLATE * tt) {
  int embed = tt->flags & (1 << 12);
  ASN1_VALUE * tval;
  if (embed) {
    tval = (ASN1_VALUE *)pval;
    pval = &tval;
  }
  if (tt->flags & (3 << 1)) {
    struct stack_st_ASN1_VALUE * sk = (struct stack_st_ASN1_VALUE *)*pval;
    int i;
    for (i = 0; i < OPENSSL_sk_num(ossl_check_const_ASN1_VALUE_sk_type(sk)); i++) {
      ASN1_VALUE * vtmp = ((ASN1_VALUE *)OPENSSL_sk_value(ossl_check_const_ASN1_VALUE_sk_type(sk), (i)));
      ossl_asn1_item_embed_free(&vtmp, (tt->item()), embed);
    }
    OPENSSL_sk_free(ossl_check_ASN1_VALUE_sk_type(sk));
    *pval = ((void *)0);
  } else {
    ossl_asn1_item_embed_free(pval, (tt->item()), embed);
  }
}

c_fn void ossl_asn1_primitive_free(ASN1_VALUE * * pval, const ASN1_ITEM * it, int embed) {
  int utype;
  if (it) {
    const ASN1_PRIMITIVE_FUNCS * pf = it->funcs;
    if (embed) {
      if (pf && pf->prim_clear) {
        pf->prim_clear(pval, it);
        return;
      }
    } else
      if (pf && pf->prim_free) {
        pf->prim_free(pval, it);
        return;
      }
  }
  if (!it) {
    ASN1_TYPE * typ = (ASN1_TYPE *)*pval;
    utype = typ->type;
    pval = &typ->value.asn1_value;
    if (*pval == ((void *)0))
      return;
  } else
    if (it->itype == 5) {
      utype = -1;
      if (*pval == ((void *)0))
        return;
    } else {
      utype = it->utype;
      if ((utype != 1) && *pval == ((void *)0))
        return;
    }
  switch (utype) {
  case 6:
    ASN1_OBJECT_free((ASN1_OBJECT *)*pval);
  break;
  case 1:
    if (it)
      *(ASN1_BOOLEAN *)pval = it->size;
    else
      *(ASN1_BOOLEAN *)pval = -1;
  return;
  case 5:
    break;
  case -4:
    ossl_asn1_primitive_free(pval, ((void *)0), 0);
  CRYPTO_free(*pval, "crypto/asn1/tasn_fre.c", 204);
  break;
  default:
    ossl_asn1_string_free_internal((ASN1_STRING *)*pval, 0, embed);
  break;
  }
  *pval = ((void *)0);
}

c_tu_end sourceTU

end OpenSSL.CryptoAsn1.TasnFre
