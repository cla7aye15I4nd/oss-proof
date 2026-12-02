import C99.DSL

set_option maxRecDepth 2000000
set_option maxHeartbeats 0

namespace OpenSSL.CryptoAsn1.TasnPrn

open C99

c_tu_begin sourceTU "crypto/asn1/tasn_prn.c"


c_typedef unsigned long size_t;

c_fwd struct stack_st;

c_typedef struct stack_st OPENSSL_STACK;

c_proto int OPENSSL_sk_num(const OPENSSL_STACK * arg0);

c_proto void * OPENSSL_sk_value(const OPENSSL_STACK * arg0, int arg1);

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

c_fwd struct evp_pkey_st;

c_typedef struct evp_pkey_st EVP_PKEY;

c_fwd struct x509_st;

c_typedef struct x509_st X509;

c_fwd struct X509_crl_st;

c_typedef struct X509_crl_st X509_CRL;

c_fwd struct ossl_lib_ctx_st;

c_typedef struct ossl_lib_ctx_st OSSL_LIB_CTX;

c_pp "void * CRYPTO_zalloc(size_t, const char *, int) __attribute__((malloc));"
c_proto void * CRYPTO_zalloc(size_t num, const char * file, int line);

c_proto void CRYPTO_free(void * ptr, const char * file, int line);

c_proto int BIO_write(BIO * b, const void * data, int dlen);

c_proto int BIO_puts(BIO * bp, const char * buf);

c_proto int BIO_dump_indent(BIO * b, const void * bytes, int len, int indent);

c_proto int BIO_printf(BIO * bio, const char * format, ...);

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

c_proto int ASN1_UTCTIME_print(BIO * fp, const ASN1_UTCTIME * a);

c_proto int ASN1_GENERALIZEDTIME_print(BIO * fp, const ASN1_GENERALIZEDTIME * a);

c_proto int ASN1_STRING_print_ex(BIO * out, const ASN1_STRING * str, unsigned long flags);

c_proto int ASN1_parse_dump(BIO * bp, const unsigned char * pp, long len, int indent, int dump);

c_proto const char * ASN1_tag2str(int tag);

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

c_struct ASN1_PRINT_ARG_st {
  BIO * out;
  int indent;
  const ASN1_PCTX * pctx;
};

c_typedef struct ASN1_PRINT_ARG_st ASN1_PRINT_ARG;

c_proto const char * OBJ_nid2ln(int n);

c_proto int OBJ_obj2nid(const ASN1_OBJECT * o);

c_proto int OBJ_obj2txt(char * buf, int buf_len, const ASN1_OBJECT * a, int no_name);

c_fwd struct X509_req_st;

c_typedef struct X509_req_st X509_REQ;

c_fwd struct stack_st_CONF_VALUE;

c_typedef void * (*X509V3_EXT_NEW)(void);

c_typedef void (*X509V3_EXT_FREE)(void *);

c_typedef void * (*X509V3_EXT_D2I)(void *, const unsigned char * *, long);

c_typedef int (*X509V3_EXT_I2D)(const void *, unsigned char * *);

c_fwd struct v3_ext_method;

c_typedef struct stack_st_CONF_VALUE * (*X509V3_EXT_I2V)(const struct v3_ext_method *, void *, struct stack_st_CONF_VALUE *);

c_fwd struct v3_ext_ctx;

c_typedef void * (*X509V3_EXT_V2I)(const struct v3_ext_method *, struct v3_ext_ctx *, struct stack_st_CONF_VALUE *);

c_typedef char * (*X509V3_EXT_I2S)(const struct v3_ext_method *, void *);

c_typedef void * (*X509V3_EXT_S2I)(const struct v3_ext_method *, struct v3_ext_ctx *, const char *);

c_typedef int (*X509V3_EXT_I2R)(const struct v3_ext_method *, void *, BIO *, int);

c_typedef void * (*X509V3_EXT_R2I)(const struct v3_ext_method *, struct v3_ext_ctx *, const char *);

c_struct v3_ext_method {
  int ext_nid;
  int ext_flags;
  ASN1_ITEM_EXP * it;
  X509V3_EXT_NEW ext_new;
  X509V3_EXT_FREE ext_free;
  X509V3_EXT_D2I d2i;
  X509V3_EXT_I2D i2d;
  X509V3_EXT_I2S i2s;
  X509V3_EXT_S2I s2i;
  X509V3_EXT_I2V i2v;
  X509V3_EXT_V2I v2i;
  X509V3_EXT_I2R i2r;
  X509V3_EXT_R2I r2i;
  void * usr_data;
};

c_struct X509V3_CONF_METHOD_st {
  char * (*get_string)(void *, const char *, const char *);
  struct stack_st_CONF_VALUE * (*get_section)(void *, const char *);
  void (*free_string)(void *, char *);
  void (*free_section)(void *, struct stack_st_CONF_VALUE *);
};

c_typedef struct X509V3_CONF_METHOD_st X509V3_CONF_METHOD;

c_struct v3_ext_ctx {
  int flags;
  X509 * issuer_cert;
  X509 * subject_cert;
  X509_REQ * subject_req;
  X509_CRL * crl;
  X509V3_CONF_METHOD * db_meth;
  void * db;
  EVP_PKEY * issuer_pkey;
};

c_typedef struct v3_ext_method X509V3_EXT_METHOD;

c_proto char * i2s_ASN1_INTEGER(X509V3_EXT_METHOD * meth, const ASN1_INTEGER * aint);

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

c_proto int ossl_asn1_get_choice_selector_const(const ASN1_VALUE * * pval, const ASN1_ITEM * it);

c_proto const ASN1_VALUE * * ossl_asn1_get_const_field_ptr(const ASN1_VALUE * * pval, const ASN1_TEMPLATE * tt);

c_proto const ASN1_TEMPLATE * ossl_asn1_do_adb(const ASN1_VALUE * val, const ASN1_TEMPLATE * tt, int nullerr);

c_proto int ossl_asn1_call_aux_cb(const ASN1_AUX * aux, int operation, const ASN1_VALUE * * in, const ASN1_ITEM * it, void * exarg);

c_global static ASN1_PCTX default_pctx = { 1, 0, 0, 0, 0 };

c_fn ASN1_PCTX * ASN1_PCTX_new(void) {
  ASN1_PCTX * ret;
  ret = CRYPTO_zalloc((sizeof((*ret))), "crypto/asn1/tasn_prn.c", 39);
  if (ret == ((void *)0))
    return ((void *)0);
  return ret;
}

c_fn void ASN1_PCTX_free(ASN1_PCTX * p) {
  CRYPTO_free(p, "crypto/asn1/tasn_prn.c", 47);
}

c_fn unsigned long ASN1_PCTX_get_flags(const ASN1_PCTX * p) {
  return p->flags;
}

c_fn void ASN1_PCTX_set_flags(ASN1_PCTX * p, unsigned long flags) {
  p->flags = flags;
}

c_fn unsigned long ASN1_PCTX_get_nm_flags(const ASN1_PCTX * p) {
  return p->nm_flags;
}

c_fn void ASN1_PCTX_set_nm_flags(ASN1_PCTX * p, unsigned long flags) {
  p->nm_flags = flags;
}

c_fn unsigned long ASN1_PCTX_get_cert_flags(const ASN1_PCTX * p) {
  return p->cert_flags;
}

c_fn void ASN1_PCTX_set_cert_flags(ASN1_PCTX * p, unsigned long flags) {
  p->cert_flags = flags;
}

c_fn unsigned long ASN1_PCTX_get_oid_flags(const ASN1_PCTX * p) {
  return p->oid_flags;
}

c_fn void ASN1_PCTX_set_oid_flags(ASN1_PCTX * p, unsigned long flags) {
  p->oid_flags = flags;
}

c_fn unsigned long ASN1_PCTX_get_str_flags(const ASN1_PCTX * p) {
  return p->str_flags;
}

c_fn void ASN1_PCTX_set_str_flags(ASN1_PCTX * p, unsigned long flags) {
  p->str_flags = flags;
}

c_proto static int asn1_item_print_ctx(BIO * out, const ASN1_VALUE * * fld, int indent, const ASN1_ITEM * it, const char * fname, const char * sname, int nohdr, const ASN1_PCTX * pctx);

c_proto static int asn1_template_print_ctx(BIO * out, const ASN1_VALUE * * fld, int indent, const ASN1_TEMPLATE * tt, const ASN1_PCTX * pctx);

c_proto static int asn1_primitive_print(BIO * out, const ASN1_VALUE * * fld, const ASN1_ITEM * it, int indent, const char * fname, const char * sname, const ASN1_PCTX * pctx);

c_proto static int asn1_print_fsname(BIO * out, int indent, const char * fname, const char * sname, const ASN1_PCTX * pctx);

c_fn int ASN1_item_print(BIO * out, const ASN1_VALUE * ifld, int indent, const ASN1_ITEM * it, const ASN1_PCTX * pctx) {
  const char * sname;
  if (pctx == ((void *)0))
    pctx = &default_pctx;
  if (pctx->flags & 256)
    sname = ((void *)0);
  else
    sname = it->sname;
  return asn1_item_print_ctx(out, &ifld, indent, it, ((void *)0), sname, 0, pctx);
}

c_fn static int asn1_item_print_ctx(BIO * out, const ASN1_VALUE * * fld, int indent, const ASN1_ITEM * it, const char * fname, const char * sname, int nohdr, const ASN1_PCTX * pctx) {
  const ASN1_TEMPLATE * tt;
  const ASN1_EXTERN_FUNCS * ef;
  const ASN1_VALUE * * tmpfld;
  const ASN1_AUX * aux = it->funcs;
  ASN1_PRINT_ARG parg;
  int i;
  if (aux != ((void *)0)) {
    parg.out = out;
    parg.indent = indent;
    parg.pctx = pctx;
  }
  if (((it->itype != 0) || (it->utype != 1)) && *fld == ((void *)0)) {
    if (pctx->flags & 1) {
      if (!nohdr && !asn1_print_fsname(out, indent, fname, sname, pctx))
        return 0;
      if (BIO_puts(out, "<ABSENT>\x0a") <= 0)
        return 0;
    }
    return 1;
  }
  switch (it->itype) {
  case 0:
    if (it->templates) {
      if (!asn1_template_print_ctx(out, fld, indent, it->templates, pctx))
        return 0;
      break;
    }
  case 5:
    if (!asn1_primitive_print(out, fld, it, indent, fname, sname, pctx))
      return 0;
  break;
  case 4:
    if (!nohdr && !asn1_print_fsname(out, indent, fname, sname, pctx))
      return 0;
  ef = it->funcs;
  if (ef && ef->asn1_ex_print) {
    i = ef->asn1_ex_print(out, fld, indent, "", pctx);
    if (!i)
      return 0;
    if ((i == 2) && (BIO_puts(out, "\x0a") <= 0))
      return 0;
    return 1;
  } else
    if (sname && BIO_printf(out, ":EXTERNAL TYPE %s\x0a", sname) <= 0)
      return 0;
  break;
  case 2:
    i = ossl_asn1_get_choice_selector_const(fld, it);
  if ((i < 0) || (i >= it->tcount)) {
    if (BIO_printf(out, "ERROR: selector [%d] invalid\x0a", i) <= 0)
      return 0;
    return 1;
  }
  tt = it->templates + i;
  tmpfld = ossl_asn1_get_const_field_ptr(fld, tt);
  if (!asn1_template_print_ctx(out, tmpfld, indent, tt, pctx))
    return 0;
  break;
  case 1:
  case 6:
    if (!nohdr && !asn1_print_fsname(out, indent, fname, sname, pctx))
      return 0;
  if (fname || sname) {
    if (pctx->flags & 2) {
      if (BIO_puts(out, " {\x0a") <= 0)
        return 0;
    } else {
      if (BIO_puts(out, "\x0a") <= 0)
        return 0;
    }
  }
  i = ossl_asn1_call_aux_cb(aux, 8, fld, it, &parg);
  if (i == 0)
    return 0;
  if (i == 2)
    return 1;
  for (i = 0, tt = it->templates; i < it->tcount; i++, tt++) {
    const ASN1_TEMPLATE * seqtt;
    seqtt = ossl_asn1_do_adb(*fld, tt, 1);
    if (!seqtt)
      return 0;
    tmpfld = ossl_asn1_get_const_field_ptr(fld, seqtt);
    if (!asn1_template_print_ctx(out, tmpfld, indent + 2, seqtt, pctx))
      return 0;
  }
  if (pctx->flags & 2) {
    if (BIO_printf(out, "%*s}\x0a", indent, "") < 0)
      return 0;
  }
  i = ossl_asn1_call_aux_cb(aux, 9, fld, it, &parg);
  if (i == 0)
    return 0;
  break;
  default:
    BIO_printf(out, "Unprocessed type %d\x0a", it->itype);
  return 0;
  }
  return 1;
}

c_fn static int asn1_template_print_ctx(BIO * out, const ASN1_VALUE * * fld, int indent, const ASN1_TEMPLATE * tt, const ASN1_PCTX * pctx) {
  int i;
  int flags;
  const char * sname;
  const char * fname;
  const ASN1_VALUE * tfld;
  flags = tt->flags;
  if (pctx->flags & 128)
    sname = (tt->item())->sname;
  else
    sname = ((void *)0);
  if (pctx->flags & 64)
    fname = ((void *)0);
  else
    fname = tt->field_name;
  if (flags & (1 << 12)) {
    tfld = (const ASN1_VALUE *)fld;
    fld = &tfld;
  }
  if (flags & (3 << 1)) {
    char * tname;
    const ASN1_VALUE * skitem;
    struct stack_st_const_ASN1_VALUE * stack;
    if (fname) {
      if (pctx->flags & 4) {
        if (flags & (1 << 1))
          tname = "SET";
        else
          tname = "SEQUENCE";
        if (BIO_printf(out, "%*s%s OF %s {\x0a", indent, "", tname, tt->field_name) <= 0)
          return 0;
      } else
        if (BIO_printf(out, "%*s%s:\x0a", indent, "", fname) <= 0)
          return 0;
    }
    stack = (struct stack_st_const_ASN1_VALUE *)*fld;
    for (i = 0; i < sk_const_ASN1_VALUE_num(stack); i++) {
      if ((i > 0) && (BIO_puts(out, "\x0a") <= 0))
        return 0;
      skitem = sk_const_ASN1_VALUE_value(stack, i);
      if (!asn1_item_print_ctx(out, &skitem, indent + 2, (tt->item()), ((void *)0), ((void *)0), 1, pctx))
        return 0;
    }
    if (i == 0 && BIO_printf(out, "%*s<%s>\x0a", indent + 2, "", stack == ((void *)0) ? "ABSENT" : "EMPTY") <= 0)
      return 0;
    if (pctx->flags & 2) {
      if (BIO_printf(out, "%*s}\x0a", indent, "") <= 0)
        return 0;
    }
    return 1;
  }
  return asn1_item_print_ctx(out, fld, indent, (tt->item()), fname, sname, 0, pctx);
}

c_fn static int asn1_print_fsname(BIO * out, int indent, const char * fname, const char * sname, const ASN1_PCTX * pctx) {
  static const char spaces[21] = "                    ";
  static const int nspaces = (sizeof((spaces))) - 1;
  while (indent > nspaces) {
    if (BIO_write(out, spaces, nspaces) != nspaces)
      return 0;
    indent -= nspaces;
  }
  if (BIO_write(out, spaces, indent) != indent)
    return 0;
  if (pctx->flags & 256)
    sname = ((void *)0);
  if (pctx->flags & 64)
    fname = ((void *)0);
  if (!sname && !fname)
    return 1;
  if (fname) {
    if (BIO_puts(out, fname) <= 0)
      return 0;
  }
  if (sname) {
    if (fname) {
      if (BIO_printf(out, " (%s)", sname) <= 0)
        return 0;
    } else {
      if (BIO_puts(out, sname) <= 0)
        return 0;
    }
  }
  if (BIO_write(out, ": ", 2) != 2)
    return 0;
  return 1;
}

c_fn static int asn1_print_boolean(BIO * out, int boolval) {
  const char * str;
  switch (boolval) {
  case -1:
    str = "BOOL ABSENT";
  break;
  case 0:
    str = "FALSE";
  break;
  default:
    str = "TRUE";
  break;
  }
  if (BIO_puts(out, str) <= 0)
    return 0;
  return 1;
}

c_fn static int asn1_print_integer(BIO * out, const ASN1_INTEGER * str) {
  char * s;
  int ret = 1;
  s = i2s_ASN1_INTEGER(((void *)0), str);
  if (s == ((void *)0))
    return 0;
  if (BIO_puts(out, s) <= 0)
    ret = 0;
  CRYPTO_free(s, "crypto/asn1/tasn_prn.c", 391);
  return ret;
}

c_fn static int asn1_print_oid(BIO * out, const ASN1_OBJECT * oid) {
  char objbuf[80];
  const char * ln;
  ln = OBJ_nid2ln(OBJ_obj2nid(oid));
  if (!ln)
    ln = "";
  OBJ_obj2txt(objbuf, (sizeof((objbuf))), oid, 1);
  if (BIO_printf(out, "%s (%s)", ln, objbuf) <= 0)
    return 0;
  return 1;
}

c_fn static int asn1_print_obstring(BIO * out, const ASN1_STRING * str, int indent) {
  if (str->type == 3) {
    if (BIO_printf(out, " (%ld unused bits)\x0a", str->flags & 7) <= 0)
      return 0;
  } else
    if (BIO_puts(out, "\x0a") <= 0)
      return 0;
  if ((str->length > 0) && BIO_dump_indent(out, (const char *)str->data, str->length, indent + 2) <= 0)
    return 0;
  return 1;
}

c_fn static int asn1_primitive_print(BIO * out, const ASN1_VALUE * * fld, const ASN1_ITEM * it, int indent, const char * fname, const char * sname, const ASN1_PCTX * pctx) {
  long utype;
  ASN1_STRING * str;
  int ret = 1;
  int needlf = 1;
  const char * pname;
  const ASN1_PRIMITIVE_FUNCS * pf;
  pf = it->funcs;
  if (!asn1_print_fsname(out, indent, fname, sname, pctx))
    return 0;
  if (pf && pf->prim_print)
    return pf->prim_print(out, fld, it, indent, pctx);
  if (it->itype == 5) {
    str = (ASN1_STRING *)*fld;
    utype = str->type & ~256;
  } else {
    utype = it->utype;
    if (utype == 1)
      str = ((void *)0);
    else
      str = (ASN1_STRING *)*fld;
  }
  if (utype == -4) {
    const ASN1_TYPE * atype = (const ASN1_TYPE *)*fld;
    utype = atype->type;
    fld = (const ASN1_VALUE * *)&atype->value.asn1_value;
    str = (ASN1_STRING *)*fld;
    if (pctx->flags & 16)
      pname = ((void *)0);
    else
      pname = ASN1_tag2str(utype);
  } else {
    if (pctx->flags & 8)
      pname = ASN1_tag2str(utype);
    else
      pname = ((void *)0);
  }
  if (utype == 5) {
    if (BIO_puts(out, "NULL\x0a") <= 0)
      return 0;
    return 1;
  }
  if (pname) {
    if (BIO_puts(out, pname) <= 0)
      return 0;
    if (BIO_puts(out, ":") <= 0)
      return 0;
  }
  switch (utype) {
  case 1:
    {
      int boolval = *(int *)fld;
      if (boolval == -1)
        boolval = it->size;
      ret = asn1_print_boolean(out, boolval);
    }
  break;
  case 2:
  case 10:
    ret = asn1_print_integer(out, str);
  break;
  case 23:
    ret = ASN1_UTCTIME_print(out, str);
  break;
  case 24:
    ret = ASN1_GENERALIZEDTIME_print(out, str);
  break;
  case 6:
    ret = asn1_print_oid(out, (const ASN1_OBJECT *)*fld);
  break;
  case 4:
  case 3:
    ret = asn1_print_obstring(out, str, indent);
  needlf = 0;
  break;
  case 16:
  case 17:
  case -3:
    if (BIO_puts(out, "\x0a") <= 0)
      return 0;
  if (ASN1_parse_dump(out, str->data, str->length, indent, 0) <= 0)
    ret = 0;
  needlf = 0;
  break;
  default:
    ret = ASN1_STRING_print_ex(out, str, pctx->str_flags);
  }
  if (!ret)
    return 0;
  if (needlf && BIO_puts(out, "\x0a") <= 0)
    return 0;
  return 1;
}

c_tu_end sourceTU

end OpenSSL.CryptoAsn1.TasnPrn
