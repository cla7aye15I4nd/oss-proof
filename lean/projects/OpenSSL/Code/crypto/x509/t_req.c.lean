import C99.DSL

set_option maxRecDepth 2000000
set_option maxHeartbeats 0

namespace OpenSSL.CryptoX509.TReq

open C99

c_tu_begin sourceTU "crypto/x509/t_req.c"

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

c_fwd struct asn1_pctx_st;

c_typedef struct asn1_pctx_st ASN1_PCTX;

c_fwd struct bio_st;

c_typedef struct bio_st BIO;

c_fwd struct evp_pkey_st;

c_typedef struct evp_pkey_st EVP_PKEY;

c_fwd struct X509_algor_st;

c_typedef struct X509_algor_st X509_ALGOR;

c_fwd struct X509_name_st;

c_typedef struct X509_name_st X509_NAME;

c_fwd struct X509_pubkey_st;

c_typedef struct X509_pubkey_st X509_PUBKEY;

c_fwd struct bio_method_st;

c_typedef struct bio_method_st BIO_METHOD;

c_proto const BIO_METHOD * BIO_s_file(void);

c_proto BIO * BIO_new(const BIO_METHOD * type);

c_proto int BIO_free(BIO * a);

c_proto int BIO_write(BIO * b, const void * data, int dlen);

c_proto int BIO_puts(BIO * bp, const char * buf);

c_proto long BIO_ctrl(BIO * bp, int cmd, long larg, void * parg);

c_proto int BIO_printf(BIO * bio, const char * format, ...);

c_fwd struct ASN1_VALUE_st;

c_typedef struct ASN1_VALUE_st ASN1_VALUE;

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

c_proto int i2a_ASN1_OBJECT(BIO * bp, const ASN1_OBJECT * a);

c_proto int ASN1_STRING_print(BIO * bp, const ASN1_STRING * v);

c_proto void ERR_new(void);

c_proto void ERR_set_debug(const char * file, int line, const char * func);

c_proto void ERR_set_error(int lib, int reason, const char * fmt, ...);

c_proto void ERR_print_errors(BIO * bp);

c_proto int OBJ_obj2nid(const ASN1_OBJECT * o);

c_proto int EVP_PKEY_print_public(BIO * out, const EVP_PKEY * pkey, int indent, ASN1_PCTX * pctx);

c_struct X509_algor_st {
  ASN1_OBJECT * algorithm;
  ASN1_TYPE * parameter;
};

c_fwd struct X509_extension_st;

c_typedef struct X509_extension_st X509_EXTENSION;

c_fwd struct stack_st_X509_EXTENSION;

c_typedef void (*sk_X509_EXTENSION_freefunc)(X509_EXTENSION *);

c_pp "__attribute__((unused))"
c_fn static inline const OPENSSL_STACK * ossl_check_const_X509_EXTENSION_sk_type(const struct stack_st_X509_EXTENSION * sk) {
  return (const OPENSSL_STACK *)sk;
}

c_pp "__attribute__((unused))"
c_fn static inline OPENSSL_STACK * ossl_check_X509_EXTENSION_sk_type(struct stack_st_X509_EXTENSION * sk) {
  return (OPENSSL_STACK *)sk;
}

c_pp "__attribute__((unused))"
c_fn static inline OPENSSL_sk_freefunc ossl_check_X509_EXTENSION_freefunc_type(sk_X509_EXTENSION_freefunc fr) {
  return (OPENSSL_sk_freefunc)fr;
}

c_fwd struct x509_attributes_st;

c_typedef struct x509_attributes_st X509_ATTRIBUTE;

c_fwd struct X509_req_st;

c_typedef struct X509_req_st X509_REQ;

c_proto int X509_signature_print(BIO * bp, const X509_ALGOR * alg, const ASN1_STRING * sig);

c_proto extern void X509_EXTENSION_free(X509_EXTENSION * a);

c_proto long X509_REQ_get_version(const X509_REQ * req);

c_proto const X509_NAME * X509_REQ_get_subject_name(const X509_REQ * req);

c_proto void X509_REQ_get0_signature(const X509_REQ * req, const ASN1_BIT_STRING * * psig, const X509_ALGOR * * palg);

c_proto EVP_PKEY * X509_REQ_get0_pubkey(const X509_REQ * req);

c_proto X509_PUBKEY * X509_REQ_get_X509_PUBKEY(const X509_REQ * req);

c_proto int X509_REQ_extension_nid(int nid);

c_proto struct stack_st_X509_EXTENSION * X509_REQ_get_extensions(const X509_REQ * req);

c_proto int X509_REQ_get_attr_count(const X509_REQ * req);

c_proto X509_ATTRIBUTE * X509_REQ_get_attr(const X509_REQ * req, int loc);

c_proto int X509_NAME_print_ex(BIO * out, const X509_NAME * nm, int indent, unsigned long flags);

c_proto int X509_REQ_print_ex(BIO * bp, const X509_REQ * x, unsigned long nmflag, unsigned long cflag);

c_proto int X509_REQ_print(BIO * bp, const X509_REQ * req);

c_proto const ASN1_OBJECT * X509_EXTENSION_get_object(const X509_EXTENSION * ex);

c_proto const ASN1_OCTET_STRING * X509_EXTENSION_get_data(const X509_EXTENSION * ne);

c_proto int X509_EXTENSION_get_critical(const X509_EXTENSION * ex);

c_proto int X509_ATTRIBUTE_count(const X509_ATTRIBUTE * attr);

c_proto const ASN1_OBJECT * X509_ATTRIBUTE_get0_object(const X509_ATTRIBUTE * attr);

c_proto const ASN1_TYPE * X509_ATTRIBUTE_get0_type(const X509_ATTRIBUTE * attr, int idx);

c_proto int X509_PUBKEY_get0_param(ASN1_OBJECT * * ppkalg, const unsigned char * * pk, int * ppklen, X509_ALGOR * * pa, const X509_PUBKEY * pub);

c_proto int X509V3_EXT_print(BIO * out, const X509_EXTENSION * ext, unsigned long flag, int indent);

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

c_fn int X509_REQ_print_fp(FILE * fp, const X509_REQ * x) {
  BIO * b;
  int ret;
  if ((b = BIO_new(BIO_s_file())) == ((void *)0)) {
    (ERR_new(), ERR_set_debug("crypto/x509/t_req.c", 29, __func__), ERR_set_error)((11), ((7 | (2 << 18L))), ((void *)0));
    return 0;
  }
  BIO_ctrl(b, 106, 0, (char *)(fp));
  ret = X509_REQ_print(b, x);
  BIO_free(b);
  return ret;
}

c_fn int X509_REQ_print_ex(BIO * bp, const X509_REQ * x, unsigned long nmflags, unsigned long cflag) {
  long l;
  int i;
  EVP_PKEY * pkey;
  struct stack_st_X509_EXTENSION * exts = ((void *)0);
  char mlch = ' ';
  int nmindent = 0;
  int printok = 0;
  if ((nmflags & (15 << 16)) == (4 << 16)) {
    mlch = '\x0a';
    nmindent = 12;
  }
  if (nmflags == 0)
    printok = 1;
  if (!(cflag & 1L)) {
    if (BIO_write(bp, "Certificate Request:\x0a", 21) <= 0)
      goto err;
    if (BIO_write(bp, "    Data:\x0a", 10) <= 0)
      goto err;
  }
  if (!(cflag & (1L << 1))) {
    l = X509_REQ_get_version(x);
    if (l == 0) {
      if (BIO_printf(bp, "%8sVersion: %ld (0x%lx)\x0a", "", l + 1, (unsigned long)l) <= 0)
        goto err;
    } else {
      if (BIO_printf(bp, "%8sVersion: Unknown (%ld)\x0a", "", l) <= 0)
        goto err;
    }
  }
  if (!(cflag & (1L << 6))) {
    if (BIO_printf(bp, "        Subject:%c", mlch) <= 0)
      goto err;
    if (X509_NAME_print_ex(bp, X509_REQ_get_subject_name(x), nmindent, nmflags) < printok)
      goto err;
    if (BIO_write(bp, "\x0a", 1) <= 0)
      goto err;
  }
  if (!(cflag & (1L << 7))) {
    X509_PUBKEY * xpkey;
    ASN1_OBJECT * koid;
    if (BIO_write(bp, "        Subject Public Key Info:\x0a", 33) <= 0)
      goto err;
    if (BIO_printf(bp, "%12sPublic Key Algorithm: ", "") <= 0)
      goto err;
    xpkey = X509_REQ_get_X509_PUBKEY(x);
    X509_PUBKEY_get0_param(&koid, ((void *)0), ((void *)0), ((void *)0), xpkey);
    if (i2a_ASN1_OBJECT(bp, koid) <= 0)
      goto err;
    if (BIO_puts(bp, "\x0a") <= 0)
      goto err;
    pkey = X509_REQ_get0_pubkey(x);
    if (pkey == ((void *)0)) {
      if (BIO_printf(bp, "%12sUnable to load Public Key\x0a", "") <= 0)
        goto err;
      ERR_print_errors(bp);
    } else {
      if (EVP_PKEY_print_public(bp, pkey, 16, ((void *)0)) <= 0)
        goto err;
    }
  }
  if (!(cflag & (1L << 11))) {
    if (BIO_printf(bp, "%8sAttributes:\x0a", "") <= 0)
      goto err;
    if (X509_REQ_get_attr_count(x) == 0) {
      if (BIO_printf(bp, "%12s(none)\x0a", "") <= 0)
        goto err;
    } else {
      for (i = 0; i < X509_REQ_get_attr_count(x); i++) {
        const ASN1_TYPE * at;
        X509_ATTRIBUTE * a;
        ASN1_BIT_STRING * bs = ((void *)0);
        const ASN1_OBJECT * aobj;
        int j;
        int type = 0;
        int count = 1;
        int ii = 0;
        a = X509_REQ_get_attr(x, i);
        aobj = X509_ATTRIBUTE_get0_object(a);
        if (X509_REQ_extension_nid(OBJ_obj2nid(aobj)))
          continue;
        if (BIO_printf(bp, "%12s", "") <= 0)
          goto err;
        if ((j = i2a_ASN1_OBJECT(bp, aobj)) > 0) {
          ii = 0;
          count = X509_ATTRIBUTE_count(a);
          if (count == 0) {
            (ERR_new(), ERR_set_debug("crypto/x509/t_req.c", 133, __func__), ERR_set_error)((11), (138), ((void *)0));
            return 0;
          }
          get_next:
          at = X509_ATTRIBUTE_get0_type(a, ii);
          type = at->type;
          bs = at->value.asn1_string;
        }
        for (j = 25 - j; j > 0; j.-)
          if (BIO_write(bp, " ", 1) != 1)
            goto err;
        if (BIO_puts(bp, ":") <= 0)
          goto err;
        switch (type) {
        case 19:
        case 20:
        case 18:
        case 12:
        case 22:
          if (BIO_write(bp, (char *)bs->data, bs->length) != bs->length)
            goto err;
        if (BIO_puts(bp, "\x0a") <= 0)
          goto err;
        break;
        default:
          if (BIO_puts(bp, "unable to print attribute\x0a") <= 0)
            goto err;
        break;
        }
        if (++ii < count)
          goto get_next;
      }
    }
  }
  if (!(cflag & (1L << 8))) {
    exts = X509_REQ_get_extensions(x);
    if (exts) {
      if (BIO_printf(bp, "%12sRequested Extensions:\x0a", "") <= 0)
        goto err;
      for (i = 0; i < OPENSSL_sk_num(ossl_check_const_X509_EXTENSION_sk_type(exts)); i++) {
        const ASN1_OBJECT * obj;
        const X509_EXTENSION * ex;
        int critical;
        ex = ((X509_EXTENSION *)OPENSSL_sk_value(ossl_check_const_X509_EXTENSION_sk_type(exts), (i)));
        if (BIO_printf(bp, "%16s", "") <= 0)
          goto err;
        obj = X509_EXTENSION_get_object(ex);
        if (i2a_ASN1_OBJECT(bp, obj) <= 0)
          goto err;
        critical = X509_EXTENSION_get_critical(ex);
        if (BIO_printf(bp, ": %s\x0a", critical ? "critical" : "") <= 0)
          goto err;
        if (!X509V3_EXT_print(bp, ex, cflag, 20)) {
          if (BIO_printf(bp, "%20s", "") <= 0 || ASN1_STRING_print(bp, X509_EXTENSION_get_data(ex)) <= 0)
            goto err;
        }
        if (BIO_write(bp, "\x0a", 1) <= 0)
          goto err;
      }
      OPENSSL_sk_pop_free(ossl_check_X509_EXTENSION_sk_type(exts), ossl_check_X509_EXTENSION_freefunc_type(X509_EXTENSION_free));
      exts = ((void *)0);
    }
  }
  if (!(cflag & (1L << 9))) {
    const X509_ALGOR * sig_alg;
    const ASN1_BIT_STRING * sig;
    X509_REQ_get0_signature(x, &sig, &sig_alg);
    if (!X509_signature_print(bp, sig_alg, sig))
      goto err;
  }
  return 1;
  err:
  OPENSSL_sk_pop_free(ossl_check_X509_EXTENSION_sk_type(exts), ossl_check_X509_EXTENSION_freefunc_type(X509_EXTENSION_free));
  (ERR_new(), ERR_set_debug("crypto/x509/t_req.c", 212, __func__), ERR_set_error)((11), ((7 | (2 << 18L))), ((void *)0));
  return 0;
}

c_fn int X509_REQ_print(BIO * bp, const X509_REQ * x) {
  return X509_REQ_print_ex(bp, x, 0, 0);
}

c_tu_end sourceTU

end OpenSSL.CryptoX509.TReq
