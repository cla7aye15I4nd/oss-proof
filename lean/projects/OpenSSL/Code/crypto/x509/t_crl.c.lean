import C99.DSL

set_option maxRecDepth 2000000
set_option maxHeartbeats 0

namespace OpenSSL.CryptoX509.TCrl

open C99

c_tu_begin sourceTU "crypto/x509/t_crl.c"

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

c_typedef struct asn1_string_st ASN1_TIME;

c_typedef struct asn1_string_st ASN1_GENERALIZEDTIME;

c_typedef struct asn1_string_st ASN1_VISIBLESTRING;

c_typedef struct asn1_string_st ASN1_UTF8STRING;

c_typedef struct asn1_string_st ASN1_STRING;

c_typedef int ASN1_BOOLEAN;

c_fwd struct asn1_type_st;

c_typedef struct asn1_type_st ASN1_TYPE;

c_fwd struct asn1_object_st;

c_typedef struct asn1_object_st ASN1_OBJECT;

c_fwd struct bio_st;

c_typedef struct bio_st BIO;

c_fwd struct X509_algor_st;

c_typedef struct X509_algor_st X509_ALGOR;

c_fwd struct X509_crl_st;

c_typedef struct X509_crl_st X509_CRL;

c_fwd struct x509_revoked_st;

c_typedef struct x509_revoked_st X509_REVOKED;

c_fwd struct X509_name_st;

c_typedef struct X509_name_st X509_NAME;

c_fwd struct bio_method_st;

c_typedef struct bio_method_st BIO_METHOD;

c_proto const BIO_METHOD * BIO_s_file(void);

c_proto BIO * BIO_new(const BIO_METHOD * type);

c_proto int BIO_free(BIO * a);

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

c_proto int i2a_ASN1_INTEGER(BIO * bp, const ASN1_INTEGER * a);

c_proto int ASN1_TIME_print(BIO * bp, const ASN1_TIME * tm);

c_proto void ERR_new(void);

c_proto void ERR_set_debug(const char * file, int line, const char * func);

c_proto void ERR_set_error(int lib, int reason, const char * fmt, ...);

c_fwd struct stack_st_X509_REVOKED;

c_pp "__attribute__((unused))"
c_fn static inline const OPENSSL_STACK * ossl_check_const_X509_REVOKED_sk_type(const struct stack_st_X509_REVOKED * sk) {
  return (const OPENSSL_STACK *)sk;
}

c_struct X509_algor_st {
  ASN1_OBJECT * algorithm;
  ASN1_TYPE * parameter;
};

c_fwd struct stack_st_X509_EXTENSION;

c_proto int X509_signature_print(BIO * bp, const X509_ALGOR * alg, const ASN1_STRING * sig);

c_proto long X509_CRL_get_version(const X509_CRL * crl);

c_proto const ASN1_TIME * X509_CRL_get0_lastUpdate(const X509_CRL * crl);

c_proto const ASN1_TIME * X509_CRL_get0_nextUpdate(const X509_CRL * crl);

c_proto const X509_NAME * X509_CRL_get_issuer(const X509_CRL * crl);

c_proto const struct stack_st_X509_EXTENSION * X509_CRL_get0_extensions(const X509_CRL * crl);

c_proto struct stack_st_X509_REVOKED * X509_CRL_get_REVOKED(const X509_CRL * crl);

c_proto void X509_CRL_get0_signature(const X509_CRL * crl, const ASN1_BIT_STRING * * psig, const X509_ALGOR * * palg);

c_proto const ASN1_INTEGER * X509_REVOKED_get0_serialNumber(const X509_REVOKED * x);

c_proto const ASN1_TIME * X509_REVOKED_get0_revocationDate(const X509_REVOKED * x);

c_proto const struct stack_st_X509_EXTENSION * X509_REVOKED_get0_extensions(const X509_REVOKED * r);

c_proto int X509_NAME_print_ex(BIO * out, const X509_NAME * nm, int indent, unsigned long flags);

c_proto int X509_CRL_print_ex(BIO * out, const X509_CRL * x, unsigned long nmflag);

c_proto int X509_CRL_print(BIO * bp, const X509_CRL * x);

c_proto int X509V3_extensions_print(BIO * out, const char * title, const struct stack_st_X509_EXTENSION * exts, unsigned long flag, int indent);

c_fn int X509_CRL_print_fp(FILE * fp, X509_CRL * x) {
  BIO * b;
  int ret;
  if ((b = BIO_new(BIO_s_file())) == ((void *)0)) {
    (ERR_new(), ERR_set_debug("crypto/x509/t_crl.c", 25, __func__), ERR_set_error)((11), ((7 | (2 << 18L))), ((void *)0));
    return 0;
  }
  BIO_ctrl(b, 106, 0, (char *)(fp));
  ret = X509_CRL_print(b, x);
  BIO_free(b);
  return ret;
}

c_fn int X509_CRL_print(BIO * out, const X509_CRL * x) {
  return X509_CRL_print_ex(out, x, 0);
}

c_fn int X509_CRL_print_ex(BIO * out, const X509_CRL * x, unsigned long nmflag) {
  struct stack_st_X509_REVOKED * rev;
  X509_REVOKED * r;
  const X509_ALGOR * sig_alg;
  const ASN1_BIT_STRING * sig;
  long l;
  int i;
  char mlch = ' ';
  int nmindent = 0;
  if ((nmflag & (15 << 16)) == (4 << 16)) {
    mlch = '\x0a';
    nmindent = 8;
  }
  BIO_printf(out, "Certificate Revocation List (CRL):\x0a");
  l = X509_CRL_get_version(x);
  if (l >= 0 && l <= 1)
    BIO_printf(out, "%4sVersion %ld (0x%lx)\x0a", "", l + 1, (unsigned long)l);
  else
    BIO_printf(out, "%4sVersion unknown (%ld)\x0a", "", l);
  X509_CRL_get0_signature(x, &sig, &sig_alg);
  X509_signature_print(out, sig_alg, ((void *)0));
  BIO_printf(out, "%4sIssuer:%c", "", mlch);
  X509_NAME_print_ex(out, X509_CRL_get_issuer(x), nmindent, nmflag);
  BIO_puts(out, "\x0a");
  BIO_printf(out, "%4sLast Update: ", "");
  ASN1_TIME_print(out, X509_CRL_get0_lastUpdate(x));
  BIO_printf(out, "\x0a%4sNext Update: ", "");
  if (X509_CRL_get0_nextUpdate(x))
    ASN1_TIME_print(out, X509_CRL_get0_nextUpdate(x));
  else
    BIO_printf(out, "NONE");
  BIO_printf(out, "\x0a");
  X509V3_extensions_print(out, "CRL extensions", X509_CRL_get0_extensions(x), 0, 4);
  rev = X509_CRL_get_REVOKED(x);
  if (OPENSSL_sk_num(ossl_check_const_X509_REVOKED_sk_type(rev)) > 0)
    BIO_printf(out, "Revoked Certificates:\x0a");
  else
    BIO_printf(out, "No Revoked Certificates.\x0a");
  for (i = 0; i < OPENSSL_sk_num(ossl_check_const_X509_REVOKED_sk_type(rev)); i++) {
    r = ((X509_REVOKED *)OPENSSL_sk_value(ossl_check_const_X509_REVOKED_sk_type(rev), (i)));
    BIO_printf(out, "    Serial Number: ");
    i2a_ASN1_INTEGER(out, X509_REVOKED_get0_serialNumber(r));
    BIO_printf(out, "\x0a        Revocation Date: ");
    ASN1_TIME_print(out, X509_REVOKED_get0_revocationDate(r));
    BIO_printf(out, "\x0a");
    X509V3_extensions_print(out, "CRL entry extensions", X509_REVOKED_get0_extensions(r), 0, 8);
  }
  X509_signature_print(out, sig_alg, sig);
  return 1;
}

c_tu_end sourceTU

end OpenSSL.CryptoX509.TCrl
