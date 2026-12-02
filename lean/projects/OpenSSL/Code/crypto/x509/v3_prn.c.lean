import C99.DSL

set_option maxRecDepth 2000000
set_option maxHeartbeats 0

namespace OpenSSL.CryptoX509.V3Prn

open C99

c_tu_begin sourceTU "crypto/x509/v3_prn.c"


c_typedef unsigned long size_t;

c_typedef unsigned long __uint64_t;

c_typedef long __off_t;

c_typedef long __off64_t;

c_fwd struct _IO_FILE;

c_typedef struct _IO_FILE FILE;

c_fwd struct _IO_marker;

c_fwd struct _IO_codecvt;

c_fwd struct _IO_wide_data;

c_typedef void _IO_lock_t;

c_struct _IO_FILE {
  int _flags;
  char * _IO_read_ptr;
  char * _IO_read_end;
  char * _IO_read_base;
  char * _IO_write_base;
  char * _IO_write_ptr;
  char * _IO_write_end;
  char * _IO_buf_base;
  char * _IO_buf_end;
  char * _IO_save_base;
  char * _IO_backup_base;
  char * _IO_save_end;
  struct _IO_marker * _markers;
  struct _IO_FILE * _chain;
  int _fileno;
  int _flags2 : 24;
  char _short_backupbuf[1];
  __off_t _old_offset;
  unsigned short _cur_column;
  signed char _vtable_offset;
  char _shortbuf[1];
  _IO_lock_t * _lock;
  __off64_t _offset;
  struct _IO_codecvt * _codecvt;
  struct _IO_wide_data * _wide_data;
  struct _IO_FILE * _freeres_list;
  void * _freeres_buf;
  struct _IO_FILE * * _prevchain;
  int _mode;
  int _unused3;
  __uint64_t _total_written;
  char _unused2[8];
};

c_fwd struct stack_st;

c_typedef struct stack_st OPENSSL_STACK;

c_typedef void (*OPENSSL_sk_freefunc)(void *);

c_proto int OPENSSL_sk_num(const OPENSSL_STACK * arg0);

c_proto void * OPENSSL_sk_value(const OPENSSL_STACK * arg0, int arg1);

c_proto void OPENSSL_sk_pop_free(OPENSSL_STACK * st, OPENSSL_sk_freefunc func);

c_fwd struct asn1_string_st;

c_typedef struct asn1_string_st ASN1_OCTET_STRING;

c_typedef struct asn1_string_st ASN1_STRING;

c_fwd struct asn1_object_st;

c_typedef struct asn1_object_st ASN1_OBJECT;

c_fwd struct ASN1_ITEM_st;

c_typedef struct ASN1_ITEM_st ASN1_ITEM;

c_fwd struct bio_st;

c_typedef struct bio_st BIO;

c_fwd struct evp_pkey_st;

c_typedef struct evp_pkey_st EVP_PKEY;

c_fwd struct x509_st;

c_typedef struct x509_st X509;

c_fwd struct X509_crl_st;

c_typedef struct X509_crl_st X509_CRL;

c_proto void CRYPTO_free(void * ptr, const char * file, int line);

c_proto BIO * BIO_new_fp(FILE * stream, int close_flag);

c_proto int BIO_free(BIO * a);

c_proto int BIO_write(BIO * b, const void * data, int dlen);

c_proto int BIO_puts(BIO * bp, const char * buf);

c_proto int BIO_dump_indent(BIO * b, const void * bytes, int len, int indent);

c_proto int BIO_printf(BIO * bio, const char * format, ...);

c_fwd struct ASN1_VALUE_st;

c_typedef struct ASN1_VALUE_st ASN1_VALUE;

c_typedef_fn const ASN1_ITEM * ASN1_ITEM_EXP(void);

c_proto size_t ASN1_STRING_get_length(const ASN1_STRING * x);

c_proto const unsigned char * ASN1_STRING_get0_data(const ASN1_STRING * x);

c_proto int i2a_ASN1_OBJECT(BIO * bp, const ASN1_OBJECT * a);

c_proto int ASN1_STRING_print(BIO * bp, const ASN1_STRING * v);

c_proto int ASN1_parse_dump(BIO * bp, const unsigned char * pp, long len, int indent, int dump);

c_proto void ASN1_item_free(ASN1_VALUE * val, const ASN1_ITEM * it);

c_proto ASN1_VALUE * ASN1_item_d2i(ASN1_VALUE * * val, const unsigned char * * in, long len, const ASN1_ITEM * it);

c_typedef struct {
  char * section;
  char * name;
  char * value;
} CONF_VALUE;

c_fwd struct stack_st_CONF_VALUE;

c_typedef void (*sk_CONF_VALUE_freefunc)(CONF_VALUE *);

c_pp "__attribute__((unused))"
c_fn static inline const OPENSSL_STACK * ossl_check_const_CONF_VALUE_sk_type(const struct stack_st_CONF_VALUE * sk) {
  return (const OPENSSL_STACK *)sk;
}

c_pp "__attribute__((unused))"
c_fn static inline OPENSSL_STACK * ossl_check_CONF_VALUE_sk_type(struct stack_st_CONF_VALUE * sk) {
  return (OPENSSL_STACK *)sk;
}

c_pp "__attribute__((unused))"
c_fn static inline OPENSSL_sk_freefunc ossl_check_CONF_VALUE_freefunc_type(sk_CONF_VALUE_freefunc fr) {
  return (OPENSSL_sk_freefunc)fr;
}

c_proto int OBJ_obj2nid(const ASN1_OBJECT * o);

c_fwd struct X509_extension_st;

c_typedef struct X509_extension_st X509_EXTENSION;

c_fwd struct stack_st_X509_EXTENSION;

c_pp "__attribute__((unused))"
c_fn static inline const OPENSSL_STACK * ossl_check_const_X509_EXTENSION_sk_type(const struct stack_st_X509_EXTENSION * sk) {
  return (const OPENSSL_STACK *)sk;
}

c_fwd struct X509_req_st;

c_typedef struct X509_req_st X509_REQ;

c_proto const ASN1_OBJECT * X509_EXTENSION_get_object(const X509_EXTENSION * ex);

c_proto const ASN1_OCTET_STRING * X509_EXTENSION_get_data(const X509_EXTENSION * ne);

c_proto int X509_EXTENSION_get_critical(const X509_EXTENSION * ex);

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

c_proto void X509V3_conf_free(CONF_VALUE * val);

c_proto const X509V3_EXT_METHOD * X509V3_EXT_get(const X509_EXTENSION * ext);

c_proto void X509V3_EXT_val_prn(BIO * out, struct stack_st_CONF_VALUE * val, int indent, int ml);

c_proto int X509V3_EXT_print(BIO * out, const X509_EXTENSION * ext, unsigned long flag, int indent);

c_proto static int unknown_ext_print(BIO * out, const unsigned char * ext, int extlen, unsigned long flag, int indent, int supported);

c_fn void X509V3_EXT_val_prn(BIO * out, struct stack_st_CONF_VALUE * val, int indent, int ml) {
  int i;
  CONF_VALUE * nval;
  if (!val)
    return;
  if (!ml || !OPENSSL_sk_num(ossl_check_const_CONF_VALUE_sk_type(val))) {
    BIO_printf(out, "%*s", indent, "");
    if (!OPENSSL_sk_num(ossl_check_const_CONF_VALUE_sk_type(val)))
      BIO_puts(out, "<EMPTY>\x0a");
  }
  for (i = 0; i < OPENSSL_sk_num(ossl_check_const_CONF_VALUE_sk_type(val)); i++) {
    if (ml) {
      if (i > 0)
        BIO_printf(out, "\x0a");
      BIO_printf(out, "%*s", indent, "");
    } else
      if (i > 0)
        BIO_printf(out, ", ");
    nval = ((CONF_VALUE *)OPENSSL_sk_value(ossl_check_const_CONF_VALUE_sk_type(val), (i)));
    if (!nval->name)
      BIO_puts(out, nval->value);
    else
      if (!nval->value)
        BIO_puts(out, nval->name);
      else
        BIO_printf(out, "%s:%s", nval->name, nval->value);
  }
}

c_fn int X509V3_EXT_print(BIO * out, const X509_EXTENSION * ext, unsigned long flag, int indent) {
  void * ext_str = ((void *)0);
  char * value = ((void *)0);
  const ASN1_OCTET_STRING * extoct;
  const unsigned char * p;
  size_t extlen;
  const X509V3_EXT_METHOD * method;
  struct stack_st_CONF_VALUE * nval = ((void *)0);
  int ok = 1;
  extoct = X509_EXTENSION_get_data(ext);
  p = ASN1_STRING_get0_data(extoct);
  extlen = ASN1_STRING_get_length(extoct);
  if (extlen > 2147483647)
    return 0;
  if ((method = X509V3_EXT_get(ext)) == ((void *)0))
    return unknown_ext_print(out, p, (int)extlen, flag, indent, 0);
  if (method->it)
    ext_str = ASN1_item_d2i(((void *)0), &p, (int)extlen, (method->it()));
  else
    ext_str = method->d2i(((void *)0), &p, (int)extlen);
  if (!ext_str)
    return unknown_ext_print(out, p, (int)extlen, flag, indent, 1);
  if (method->i2s) {
    if ((value = method->i2s(method, ext_str)) == ((void *)0)) {
      ok = 0;
      goto err;
    }
    BIO_printf(out, "%*s%s", indent, "", value);
  } else
    if (method->i2v) {
      if ((nval = method->i2v(method, ext_str, ((void *)0))) == ((void *)0)) {
        ok = 0;
        goto err;
      }
      X509V3_EXT_val_prn(out, nval, indent, method->ext_flags & 4);
    } else
      if (method->i2r) {
        if (!method->i2r(method, ext_str, out, indent))
          ok = 0;
      } else
        ok = 0;
  err:
  OPENSSL_sk_pop_free(ossl_check_CONF_VALUE_sk_type(nval), ossl_check_CONF_VALUE_freefunc_type(X509V3_conf_free));
  CRYPTO_free(value, "crypto/x509/v3_prn.c", 132);
  if (method->it)
    ASN1_item_free(ext_str, (method->it()));
  else
    method->ext_free(ext_str);
  return ok;
}

c_fn int X509V3_extensions_print(BIO * bp, const char * title, const struct stack_st_X509_EXTENSION * exts, unsigned long flag, int indent) {
  int i;
  int j;
  if (OPENSSL_sk_num(ossl_check_const_X509_EXTENSION_sk_type(exts)) <= 0)
    return 1;
  if (title) {
    BIO_printf(bp, "%*s%s:\x0a", indent, "", title);
    indent += 4;
  }
  for (i = 0; i < OPENSSL_sk_num(ossl_check_const_X509_EXTENSION_sk_type(exts)); i++) {
    const ASN1_OBJECT * obj;
    const X509_EXTENSION * ex;
    ex = ((X509_EXTENSION *)OPENSSL_sk_value(ossl_check_const_X509_EXTENSION_sk_type(exts), (i)));
    obj = X509_EXTENSION_get_object(ex);
    if ((flag & (1L << 13)) != 0 && OBJ_obj2nid(obj) != 82 && OBJ_obj2nid(obj) != 90)
      continue;
    if (indent && BIO_printf(bp, "%*s", indent, "") <= 0)
      return 0;
    i2a_ASN1_OBJECT(bp, obj);
    j = X509_EXTENSION_get_critical(ex);
    if (BIO_printf(bp, ": %s\x0a", j ? "critical" : "") <= 0)
      return 0;
    if (!X509V3_EXT_print(bp, ex, flag, indent + 4)) {
      BIO_printf(bp, "%*s", indent + 4, "");
      ASN1_STRING_print(bp, X509_EXTENSION_get_data(ex));
    }
    if (BIO_write(bp, "\x0a", 1) <= 0)
      return 0;
  }
  return 1;
}

c_fn static int unknown_ext_print(BIO * out, const unsigned char * ext, int extlen, unsigned long flag, int indent, int supported) {
  switch (flag & (15L << 16)) {
  case 0:
    return 0;
  case (1L << 16):
    if (supported)
      BIO_printf(out, "%*s<Parse Error>", indent, "");
    else
      BIO_printf(out, "%*s<Not Supported>", indent, "");
  return 1;
  case (2L << 16):
    return ASN1_parse_dump(out, ext, extlen, indent, -1) > 0;
  case (3L << 16):
    return BIO_dump_indent(out, (const char *)ext, extlen, indent) > 0;
  default:
    return 1;
  }
}

c_fn int X509V3_EXT_print_fp(FILE * fp, const X509_EXTENSION * ext, int flag, int indent) {
  BIO * bio_tmp;
  int ret;
  if ((bio_tmp = BIO_new_fp(fp, 0)) == ((void *)0))
    return 0;
  ret = X509V3_EXT_print(bio_tmp, ext, flag, indent);
  BIO_free(bio_tmp);
  return ret;
}

c_tu_end sourceTU

end OpenSSL.CryptoX509.V3Prn
