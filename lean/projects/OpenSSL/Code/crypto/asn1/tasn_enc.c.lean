import C99.DSL

set_option maxRecDepth 2000000
set_option maxHeartbeats 0

namespace OpenSSL.CryptoAsn1.TasnEnc

open C99

c_tu_begin sourceTU "crypto/asn1/tasn_enc.c"


c_typedef unsigned long size_t;

c_pp "extern void * memcpy(void *restrict, const void *restrict, size_t) __attribute__((nothrow, nonnull(1, 2)));"
c_proto extern void * memcpy(void * __dest, const void * __src, size_t __n);

c_pp "extern int memcmp(const void *, const void *, size_t) __attribute__((nothrow, pure, nonnull(1, 2)));"
c_proto extern int memcmp(const void * __s1, const void * __s2, size_t __n);

c_typedef int (*__compar_fn_t)(const void *, const void *);

c_pp "extern void qsort(void *, size_t, size_t, __compar_fn_t) __attribute__((nonnull(1, 4)));"
c_proto extern void qsort(void * __base, size_t __nmemb, size_t __size, __compar_fn_t __compar);

c_fwd struct stack_st;

c_typedef struct stack_st OPENSSL_STACK;

c_proto int OPENSSL_sk_num(const OPENSSL_STACK * arg0);

c_proto void * OPENSSL_sk_value(const OPENSSL_STACK * arg0, int arg1);

c_proto void * OPENSSL_sk_set(OPENSSL_STACK * st, int i, const void * data);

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

c_proto void ASN1_put_object(unsigned char * * pp, int constructed, int length, int tag, int xclass);

c_proto int ASN1_put_eoc(unsigned char * * pp);

c_proto int ASN1_object_size(int constructed, int length, int tag);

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

c_proto int ASN1_item_ex_i2d(const ASN1_VALUE * * pval, unsigned char * * out, const ASN1_ITEM * it, int tag, int aclass);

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

c_fwd struct stack_st_const_ASN1_VALUE;

c_pp "__attribute__((unused))"
c_fn static inline int sk_const_ASN1_VALUE_num(const struct stack_st_const_ASN1_VALUE * sk) {
  return OPENSSL_sk_num((const OPENSSL_STACK *)sk);
}

c_pp "__attribute__((unused))"
c_fn static inline const ASN1_VALUE * sk_const_ASN1_VALUE_value(const struct stack_st_const_ASN1_VALUE * sk, int idx) {
  return (const ASN1_VALUE *)OPENSSL_sk_value((const OPENSSL_STACK *)sk, idx);
}

c_pp "__attribute__((unused))"
c_fn static inline const ASN1_VALUE * sk_const_ASN1_VALUE_set(struct stack_st_const_ASN1_VALUE * sk, int idx, const ASN1_VALUE * ptr) {
  return (const ASN1_VALUE *)OPENSSL_sk_set((OPENSSL_STACK *)sk, idx, (const void *)ptr);
}

c_proto int ossl_asn1_get_choice_selector_const(const ASN1_VALUE * * pval, const ASN1_ITEM * it);

c_proto const ASN1_VALUE * * ossl_asn1_get_const_field_ptr(const ASN1_VALUE * * pval, const ASN1_TEMPLATE * tt);

c_proto const ASN1_TEMPLATE * ossl_asn1_do_adb(const ASN1_VALUE * val, const ASN1_TEMPLATE * tt, int nullerr);

c_proto int ossl_asn1_enc_restore(int * len, unsigned char * * out, const ASN1_VALUE * * pval, const ASN1_ITEM * it);

c_proto int ossl_i2c_ASN1_BIT_STRING(const ASN1_BIT_STRING * a, unsigned char * * pp);

c_proto int ossl_i2c_ASN1_INTEGER(ASN1_INTEGER * a, unsigned char * * pp);

c_proto int ossl_asn1_call_aux_cb(const ASN1_AUX * aux, int operation, const ASN1_VALUE * * in, const ASN1_ITEM * it, void * exarg);

c_proto static int asn1_i2d_ex_primitive(const ASN1_VALUE * * pval, unsigned char * * out, const ASN1_ITEM * it, int tag, int aclass);

c_proto static int asn1_set_seq_out(struct stack_st_const_ASN1_VALUE * sk, unsigned char * * out, int skcontlen, const ASN1_ITEM * item, int do_sort, int iclass);

c_proto static int asn1_template_ex_i2d(const ASN1_VALUE * * pval, unsigned char * * out, const ASN1_TEMPLATE * tt, int tag, int aclass);

c_proto static int asn1_item_flags_i2d(const ASN1_VALUE * val, unsigned char * * out, const ASN1_ITEM * it, int flags);

c_proto static int asn1_ex_i2c(const ASN1_VALUE * * pval, unsigned char * cout, int * putype, const ASN1_ITEM * it);

c_fn int ASN1_item_ndef_i2d(const ASN1_VALUE * val, unsigned char * * out, const ASN1_ITEM * it) {
  return asn1_item_flags_i2d(val, out, it, (1 << 11));
}

c_fn int ASN1_item_i2d(const ASN1_VALUE * val, unsigned char * * out, const ASN1_ITEM * it) {
  return asn1_item_flags_i2d(val, out, it, 0);
}

c_fn static int asn1_item_flags_i2d(const ASN1_VALUE * val, unsigned char * * out, const ASN1_ITEM * it, int flags) {
  if (out != ((void *)0) && *out == ((void *)0)) {
    unsigned char * p;
    unsigned char * buf;
    int len;
    int outlen;
    len = ASN1_item_ex_i2d(&val, ((void *)0), it, -1, flags);
    if (len <= 0)
      return len;
    if ((buf = CRYPTO_malloc(len, "crypto/asn1/tasn_enc.c", 65)) == ((void *)0))
      return -1;
    p = buf;
    outlen = ASN1_item_ex_i2d(&val, &p, it, -1, flags);
    if (outlen != len || p != buf + len) {
      CRYPTO_free(buf, "crypto/asn1/tasn_enc.c", 70);
      return -1;
    }
    *out = buf;
    return len;
  }
  return ASN1_item_ex_i2d(&val, out, it, -1, flags);
}

c_fn int ASN1_item_ex_i2d(const ASN1_VALUE * * pval, unsigned char * * out, const ASN1_ITEM * it, int tag, int aclass) {
  const ASN1_TEMPLATE * tt = ((void *)0);
  int i;
  int seqcontlen;
  int seqlen;
  int ndef = 1;
  const ASN1_EXTERN_FUNCS * ef;
  const ASN1_AUX * aux = it->funcs;
  if ((it->itype != 0) && *pval == ((void *)0))
    return 0;
  switch (it->itype) {
  case 0:
    if (it->templates)
      return asn1_template_ex_i2d(pval, out, it->templates, tag, aclass);
  return asn1_i2d_ex_primitive(pval, out, it, tag, aclass);
  case 5:
    if (tag != -1) {
      (ERR_new(), ERR_set_debug("crypto/asn1/tasn_enc.c", 110, __func__), ERR_set_error)((13), (230), ((void *)0));
      return -1;
    }
  return asn1_i2d_ex_primitive(pval, out, it, -1, aclass);
  case 2:
    if (tag != -1) {
      (ERR_new(), ERR_set_debug("crypto/asn1/tasn_enc.c", 121, __func__), ERR_set_error)((13), (230), ((void *)0));
      return -1;
    }
  if (!ossl_asn1_call_aux_cb(aux, 6, pval, it, ((void *)0)))
    return 0;
  i = ossl_asn1_get_choice_selector_const(pval, it);
  if ((i >= 0) && (i < it->tcount)) {
    const ASN1_VALUE * * pchval;
    const ASN1_TEMPLATE * chtt;
    chtt = it->templates + i;
    pchval = ossl_asn1_get_const_field_ptr(pval, chtt);
    return asn1_template_ex_i2d(pchval, out, chtt, -1, aclass);
  }
  if (!ossl_asn1_call_aux_cb(aux, 7, pval, it, ((void *)0)))
    return 0;
  break;
  case 4:
    ef = it->funcs;
  return ef->asn1_ex_i2d(pval, out, it, tag, aclass);
  case 6:
    if (aclass & (1 << 11))
      ndef = 2;
  case 1:
    i = ossl_asn1_enc_restore(&seqcontlen, out, pval, it);
  if (i < 0)
    return 0;
  if (i > 0)
    return seqcontlen;
  seqcontlen = 0;
  if (tag == -1) {
    tag = 16;
    aclass = (aclass & ~(3 << 6)) | 0;
  }
  if (!ossl_asn1_call_aux_cb(aux, 6, pval, it, ((void *)0)))
    return 0;
  for (i = 0, tt = it->templates; i < it->tcount; tt++, i++) {
    const ASN1_TEMPLATE * seqtt;
    const ASN1_VALUE * * pseqval;
    int tmplen;
    seqtt = ossl_asn1_do_adb(*pval, tt, 1);
    if (!seqtt)
      return 0;
    pseqval = ossl_asn1_get_const_field_ptr(pval, seqtt);
    tmplen = asn1_template_ex_i2d(pseqval, ((void *)0), seqtt, -1, aclass);
    if (tmplen < 0 || (tmplen > 2147483647 - seqcontlen))
      return -1;
    seqcontlen += tmplen;
  }
  seqlen = ASN1_object_size(ndef, seqcontlen, tag);
  if (!out || seqlen == -1)
    return seqlen;
  ASN1_put_object(out, ndef, seqcontlen, tag, aclass);
  for (i = 0, tt = it->templates; i < it->tcount; tt++, i++) {
    const ASN1_TEMPLATE * seqtt;
    const ASN1_VALUE * * pseqval;
    int tmplen;
    seqtt = ossl_asn1_do_adb(*pval, tt, 1);
    if (!seqtt)
      return 0;
    pseqval = ossl_asn1_get_const_field_ptr(pval, seqtt);
    tmplen = asn1_template_ex_i2d(pseqval, out, seqtt, -1, aclass);
    if (tmplen < 0)
      return -1;
  }
  if (ndef == 2)
    ASN1_put_eoc(out);
  if (!ossl_asn1_call_aux_cb(aux, 7, pval, it, ((void *)0)))
    return 0;
  return seqlen;
  default:
    return 0;
  }
  return 0;
}

c_fn static int asn1_template_ex_i2d(const ASN1_VALUE * * pval, unsigned char * * out, const ASN1_TEMPLATE * tt, int tag, int iclass) {
  const int flags = tt->flags;
  int i;
  int ret;
  int ttag;
  int tclass;
  int ndef;
  int len;
  const ASN1_VALUE * tval;
  unsigned char * p;
  if (flags & (1 << 12)) {
    tval = (ASN1_VALUE *)pval;
    pval = &tval;
  }
  if (flags & (3 << 3)) {
    if (tag != -1)
      return -1;
    ttag = tt->tag;
    tclass = flags & (3 << 6);
  } else
    if (tag != -1) {
      ttag = tag;
      tclass = iclass & (3 << 6);
    } else {
      ttag = -1;
      tclass = 0;
    }
  iclass &= ~(3 << 6);
  if ((flags & (1 << 11)) && (iclass & (1 << 11)))
    ndef = 2;
  else
    ndef = 1;
  if (flags & (3 << 1)) {
    struct stack_st_const_ASN1_VALUE * sk = (struct stack_st_const_ASN1_VALUE *)*pval;
    int isset;
    int sktag;
    int skaclass;
    int skcontlen;
    int sklen;
    const ASN1_VALUE * skitem;
    if (*pval == ((void *)0))
      return 0;
    if (flags & (1 << 1)) {
      isset = 1;
      if (flags & (2 << 1))
        isset = 2;
    } else
      isset = 0;
    if ((ttag != -1) && !(flags & (2 << 3))) {
      sktag = ttag;
      skaclass = tclass;
    } else {
      skaclass = 0;
      if (isset)
        sktag = 17;
      else
        sktag = 16;
    }
    skcontlen = 0;
    for (i = 0; i < sk_const_ASN1_VALUE_num(sk); i++) {
      skitem = sk_const_ASN1_VALUE_value(sk, i);
      len = ASN1_item_ex_i2d(&skitem, ((void *)0), (tt->item()), -1, iclass);
      if (len < 0 || (skcontlen > 2147483647 - len))
        return -1;
      if (len == 0 && (tt->flags & (1)) == 0) {
        (ERR_new(), ERR_set_debug("crypto/asn1/tasn_enc.c", 311, __func__), ERR_set_error)((13), (222), ((void *)0));
        return -1;
      }
      skcontlen += len;
    }
    sklen = ASN1_object_size(ndef, skcontlen, sktag);
    if (sklen == -1)
      return -1;
    if (flags & (2 << 3))
      ret = ASN1_object_size(ndef, sklen, ttag);
    else
      ret = sklen;
    if (!out || ret == -1)
      return ret;
    if (flags & (2 << 3))
      ASN1_put_object(out, ndef, sklen, ttag, tclass);
    ASN1_put_object(out, ndef, skcontlen, sktag, skaclass);
    if (!asn1_set_seq_out(sk, out, skcontlen, (tt->item()), isset, iclass))
      return -1;
    if (ndef == 2) {
      ASN1_put_eoc(out);
      if (flags & (2 << 3))
        ASN1_put_eoc(out);
    }
    return ret;
  }
  if (flags & (2 << 3)) {
    i = ASN1_item_ex_i2d(pval, ((void *)0), (tt->item()), -1, iclass);
    if (i < 0)
      return -1;
    if (i == 0) {
      if ((tt->flags & (1)) == 0) {
        (ERR_new(), ERR_set_debug("crypto/asn1/tasn_enc.c", 355, __func__), ERR_set_error)((13), (222), ((void *)0));
        return -1;
      }
      return 0;
    }
    ret = ASN1_object_size(ndef, i, ttag);
    if (out && ret != -1) {
      ASN1_put_object(out, ndef, i, ttag, tclass);
      p = *out;
      len = ASN1_item_ex_i2d(pval, out, (tt->item()), -1, iclass);
      if (len != i || *out != p + i)
        return -1;
      if (ndef == 2)
        ASN1_put_eoc(out);
    }
    return ret;
  }
  len = ASN1_item_ex_i2d(pval, out, (tt->item()), ttag, tclass | iclass);
  if (len == 0 && (tt->flags & (1)) == 0) {
    (ERR_new(), ERR_set_debug("crypto/asn1/tasn_enc.c", 380, __func__), ERR_set_error)((13), (222), ((void *)0));
    return -1;
  }
  return len;
}

c_typedef struct {
  unsigned char * data;
  int length;
  const ASN1_VALUE * field;
} DER_ENC;

c_fn static int der_cmp(const void * a, const void * b) {
  const DER_ENC * d1 = a;
  const DER_ENC * d2 = b;
  int cmplen;
  int i;
  cmplen = (d1->length < d2->length) ? d1->length : d2->length;
  i = memcmp(d1->data, d2->data, cmplen);
  if (i)
    return i;
  return d1->length - d2->length;
}

c_fn static int asn1_set_seq_out(struct stack_st_const_ASN1_VALUE * sk, unsigned char * * out, int skcontlen, const ASN1_ITEM * item, int do_sort, int iclass) {
  int i;
  int ret = 0;
  const ASN1_VALUE * skitem;
  unsigned char * tmpdat = ((void *)0);
  unsigned char * p = ((void *)0);
  DER_ENC * derlst = ((void *)0);
  DER_ENC * tder;
  if (do_sort) {
    if (sk_const_ASN1_VALUE_num(sk) < 2)
      do_sort = 0;
    else {
      derlst = CRYPTO_malloc(sk_const_ASN1_VALUE_num(sk) * (sizeof((*derlst))), "crypto/asn1/tasn_enc.c", 423);
      if (derlst == ((void *)0))
        return 0;
      tmpdat = CRYPTO_malloc(skcontlen, "crypto/asn1/tasn_enc.c", 426);
      if (tmpdat == ((void *)0))
        goto err;
    }
  }
  if (!do_sort) {
    for (i = 0; i < sk_const_ASN1_VALUE_num(sk); i++) {
      skitem = sk_const_ASN1_VALUE_value(sk, i);
      if (ASN1_item_ex_i2d(&skitem, out, item, -1, iclass) <= 0)
        return 0;
    }
    return 1;
  }
  p = tmpdat;
  for (i = 0, tder = derlst; i < sk_const_ASN1_VALUE_num(sk); i++, tder++) {
    skitem = sk_const_ASN1_VALUE_value(sk, i);
    tder->data = p;
    tder->length = ASN1_item_ex_i2d(&skitem, &p, item, -1, iclass);
    if (tder->length <= 0)
      goto err;
    tder->field = skitem;
  }
  qsort(derlst, sk_const_ASN1_VALUE_num(sk), (sizeof((*derlst))), der_cmp);
  p = *out;
  for (i = 0, tder = derlst; i < sk_const_ASN1_VALUE_num(sk); i++, tder++) {
    memcpy(p, tder->data, tder->length);
    p += tder->length;
  }
  *out = p;
  if (do_sort == 2) {
    for (i = 0, tder = derlst; i < sk_const_ASN1_VALUE_num(sk); i++, tder++)
      (void)sk_const_ASN1_VALUE_set(sk, i, tder->field);
  }
  ret = 1;
  err:
  CRYPTO_free(derlst, "crypto/asn1/tasn_enc.c", 468);
  CRYPTO_free(tmpdat, "crypto/asn1/tasn_enc.c", 469);
  return ret;
}

c_fn static int asn1_i2d_ex_primitive(const ASN1_VALUE * * pval, unsigned char * * out, const ASN1_ITEM * it, int tag, int aclass) {
  int len;
  int utype;
  int usetag;
  int ndef = 0;
  utype = it->utype;
  len = asn1_ex_i2c(pval, ((void *)0), &utype, it);
  if ((utype == 16) || (utype == 17) || (utype == -3))
    usetag = 0;
  else
    usetag = 1;
  if (len == -1)
    return 0;
  if (len == -2) {
    ndef = 2;
    len = 0;
  }
  if (tag == -1)
    tag = utype;
  if (out) {
    if (usetag)
      ASN1_put_object(out, ndef, len, tag, aclass);
    asn1_ex_i2c(pval, *out, &utype, it);
    if (ndef)
      ASN1_put_eoc(out);
    else
      *out += len;
  }
  if (usetag)
    return ASN1_object_size(ndef, len, tag);
  return len;
}

c_fn static int asn1_ex_i2c(const ASN1_VALUE * * pval, unsigned char * cout, int * putype, const ASN1_ITEM * it) {
  ASN1_BOOLEAN * tbool = ((void *)0);
  ASN1_STRING * strtmp;
  ASN1_OBJECT * otmp;
  int utype;
  const unsigned char * cont;
  unsigned char c;
  int len;
  const ASN1_PRIMITIVE_FUNCS * pf;
  pf = it->funcs;
  if (pf && pf->prim_i2c)
    return pf->prim_i2c(pval, cout, putype, it);
  if ((it->itype != 0) || (it->utype != 1)) {
    if (*pval == ((void *)0))
      return -1;
  }
  if (it->itype == 5) {
    strtmp = (ASN1_STRING *)*pval;
    utype = strtmp->type;
    *putype = utype;
  } else
    if (it->utype == -4) {
      ASN1_TYPE * typ;
      typ = (ASN1_TYPE *)*pval;
      utype = typ->type;
      *putype = utype;
      pval = (const ASN1_VALUE * *)&typ->value.asn1_value;
    } else
      utype = *putype;
  switch (utype) {
  case 6:
    otmp = (ASN1_OBJECT *)*pval;
  cont = otmp->data;
  len = otmp->length;
  if (cont == ((void *)0) || len == 0)
    return -1;
  break;
  case -1:
    return -2;
  case 5:
    cont = ((void *)0);
  len = 0;
  break;
  case 1:
    tbool = (ASN1_BOOLEAN *)pval;
  if (*tbool == -1)
    return -1;
  if (it->utype != -4) {
    if (*tbool && (it->size > 0))
      return -1;
    if (!*tbool && !it->size)
      return -1;
  }
  c = *tbool ? 255 : 0;
  cont = &c;
  len = 1;
  break;
  case 3:
    return ossl_i2c_ASN1_BIT_STRING((const ASN1_BIT_STRING *)*pval, cout ? &cout : ((void *)0));
  case 2:
  case 10:
    return ossl_i2c_ASN1_INTEGER((ASN1_INTEGER *)*pval, cout ? &cout : ((void *)0));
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
  case 16:
  case 17:
  default:
    strtmp = (ASN1_STRING *)*pval;
  if ((it->size == (1 << 11)) && (strtmp->flags & 16)) {
    if (cout) {
      strtmp->data = cout;
      strtmp->length = 0;
    }
    return -2;
  }
  cont = strtmp->data;
  len = strtmp->length;
  break;
  }
  if (cout && len)
    memcpy(cout, cont, len);
  return len;
}

c_tu_end sourceTU

end OpenSSL.CryptoAsn1.TasnEnc
