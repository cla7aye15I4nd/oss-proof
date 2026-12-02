import C99.DSL

set_option maxRecDepth 2000000
set_option maxHeartbeats 0

namespace OpenSSL.CryptoX509.TAcert

open C99

c_tu_begin sourceTU "crypto/x509/t_acert.c"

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

c_fwd struct X509_name_st;

c_typedef struct X509_name_st X509_NAME;

c_proto int BIO_write(BIO * b, const void * data, int dlen);

c_proto int BIO_puts(BIO * bp, const char * buf);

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

c_proto int i2a_ASN1_OBJECT(BIO * bp, const ASN1_OBJECT * a);

c_proto int ASN1_GENERALIZEDTIME_print(BIO * fp, const ASN1_GENERALIZEDTIME * a);

c_proto int ASN1_STRING_print(BIO * bp, const ASN1_STRING * v);

c_proto int ASN1_parse_dump(BIO * bp, const unsigned char * pp, long len, int indent, int dump);

c_proto void ERR_new(void);

c_proto void ERR_set_debug(const char * file, int line, const char * func);

c_proto void ERR_set_error(int lib, int reason, const char * fmt, ...);

c_struct X509_algor_st {
  ASN1_OBJECT * algorithm;
  ASN1_TYPE * parameter;
};

c_fwd struct X509_extension_st;

c_typedef struct X509_extension_st X509_EXTENSION;

c_fwd struct stack_st_X509_EXTENSION;

c_pp "__attribute__((unused))"
c_fn static inline const OPENSSL_STACK * ossl_check_const_X509_EXTENSION_sk_type(const struct stack_st_X509_EXTENSION * sk) {
  return (const OPENSSL_STACK *)sk;
}

c_fwd struct x509_attributes_st;

c_typedef struct x509_attributes_st X509_ATTRIBUTE;

c_proto int X509_signature_dump(BIO * bp, const ASN1_STRING * sig, int indent);

c_proto int X509_signature_print(BIO * bp, const X509_ALGOR * alg, const ASN1_STRING * sig);

c_proto int X509_NAME_print_ex(BIO * out, const X509_NAME * nm, int indent, unsigned long flags);

c_proto const ASN1_OBJECT * X509_EXTENSION_get_object(const X509_EXTENSION * ex);

c_proto const ASN1_OCTET_STRING * X509_EXTENSION_get_data(const X509_EXTENSION * ne);

c_proto int X509_EXTENSION_get_critical(const X509_EXTENSION * ex);

c_proto int X509_ATTRIBUTE_count(const X509_ATTRIBUTE * attr);

c_proto const ASN1_OBJECT * X509_ATTRIBUTE_get0_object(const X509_ATTRIBUTE * attr);

c_proto const ASN1_TYPE * X509_ATTRIBUTE_get0_type(const X509_ATTRIBUTE * attr, int idx);

c_struct otherName_st {
  ASN1_OBJECT * type_id;
  ASN1_TYPE * value;
};

c_typedef struct otherName_st OTHERNAME;

c_struct EDIPartyName_st {
  ASN1_STRING * nameAssigner;
  ASN1_STRING * partyName;
};

c_typedef struct EDIPartyName_st EDIPARTYNAME;

c_struct GENERAL_NAME_st {
  int type;
  union {
    char * ptr;
    OTHERNAME * otherName;
    ASN1_IA5STRING * rfc822Name;
    ASN1_IA5STRING * dNSName;
    ASN1_STRING * x400Address;
    X509_NAME * directoryName;
    EDIPARTYNAME * ediPartyName;
    ASN1_IA5STRING * uniformResourceIdentifier;
    ASN1_OCTET_STRING * iPAddress;
    ASN1_OBJECT * registeredID;
    ASN1_OCTET_STRING * ip;
    X509_NAME * dirn;
    ASN1_IA5STRING * ia5;
    ASN1_OBJECT * rid;
    ASN1_TYPE * other;
  } d;
};

c_typedef struct GENERAL_NAME_st GENERAL_NAME;

c_fwd struct stack_st_GENERAL_NAME;

c_pp "__attribute__((unused))"
c_fn static inline const OPENSSL_STACK * ossl_check_const_GENERAL_NAME_sk_type(const struct stack_st_GENERAL_NAME * sk) {
  return (const OPENSSL_STACK *)sk;
}

c_typedef struct stack_st_GENERAL_NAME GENERAL_NAMES;

c_proto int GENERAL_NAME_print(BIO * out, GENERAL_NAME * gen);

c_proto int X509V3_EXT_print(BIO * out, const X509_EXTENSION * ext, unsigned long flag, int indent);

c_fwd struct X509_acert_st;

c_typedef struct X509_acert_st X509_ACERT;

c_fwd struct ossl_issuer_serial_st;

c_typedef struct ossl_issuer_serial_st OSSL_ISSUER_SERIAL;

c_proto const GENERAL_NAMES * X509_ACERT_get0_holder_entityName(const X509_ACERT * x);

c_proto const OSSL_ISSUER_SERIAL * X509_ACERT_get0_holder_baseCertId(const X509_ACERT * x);

c_proto const X509_NAME * X509_ACERT_get0_issuerName(const X509_ACERT * x);

c_proto long X509_ACERT_get_version(const X509_ACERT * x);

c_proto void X509_ACERT_get0_signature(const X509_ACERT * x, const ASN1_BIT_STRING * * psig, const X509_ALGOR * * palg);

c_proto const ASN1_INTEGER * X509_ACERT_get0_serialNumber(const X509_ACERT * x);

c_proto const ASN1_TIME * X509_ACERT_get0_notBefore(const X509_ACERT * x);

c_proto const ASN1_TIME * X509_ACERT_get0_notAfter(const X509_ACERT * x);

c_proto int X509_ACERT_print_ex(BIO * bp, X509_ACERT * x, unsigned long nmflags, unsigned long cflag);

c_proto int X509_ACERT_get_attr_count(const X509_ACERT * x);

c_proto X509_ATTRIBUTE * X509_ACERT_get_attr(const X509_ACERT * x, int loc);

c_proto const struct stack_st_X509_EXTENSION * X509_ACERT_get0_extensions(const X509_ACERT * x);

c_proto const X509_NAME * OSSL_ISSUER_SERIAL_get0_issuer(const OSSL_ISSUER_SERIAL * isss);

c_proto const ASN1_INTEGER * OSSL_ISSUER_SERIAL_get0_serial(const OSSL_ISSUER_SERIAL * isss);

c_proto const ASN1_BIT_STRING * OSSL_ISSUER_SERIAL_get0_issuerUID(const OSSL_ISSUER_SERIAL * isss);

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

c_fn static int print_attribute(BIO * bp, X509_ATTRIBUTE * a) {
  const ASN1_OBJECT * aobj;
  int i;
  int j;
  int count;
  int ret = 0;
  aobj = X509_ATTRIBUTE_get0_object(a);
  if (BIO_printf(bp, "%12s", "") <= 0)
    goto err;
  if ((j = i2a_ASN1_OBJECT(bp, aobj)) <= 0)
    goto err;
  count = X509_ATTRIBUTE_count(a);
  if (count == 0) {
    (ERR_new(), ERR_set_debug("crypto/x509/t_acert.c", 34, __func__), ERR_set_error)((11), (138), ((void *)0));
    goto err;
  }
  if (j < 25 && (BIO_printf(bp, "%*s", 25 - j, " ") <= 0))
    goto err;
  if (BIO_puts(bp, ":") <= 0)
    goto err;
  for (i = 0; i < count; i++) {
    const ASN1_TYPE * at;
    int type;
    ASN1_BIT_STRING * bs;
    at = X509_ATTRIBUTE_get0_type(a, i);
    type = at->type;
    switch (type) {
    case 19:
    case 20:
    case 18:
    case 12:
    case 22:
      bs = at->value.asn1_string;
    if (BIO_write(bp, (char *)bs->data, bs->length) != bs->length)
      goto err;
    if (BIO_puts(bp, "\x0a") <= 0)
      goto err;
    break;
    case 16:
      if (BIO_puts(bp, "\x0a") <= 0)
        goto err;
    if (ASN1_parse_dump(bp, at->value.sequence->data, at->value.sequence->length, i, 1) <= 0)
      goto err;
    break;
    default:
      if (BIO_printf(bp, "unable to print attribute of type 0x%X\x0a", type) < 0)
        goto err;
    break;
    }
  }
  ret = 1;
  err:
  return ret;
}

c_fn int X509_ACERT_print_ex(BIO * bp, X509_ACERT * x, unsigned long nmflags, unsigned long cflag) {
  int i;
  char mlch = ' ';
  if ((nmflags & (15 << 16)) == (4 << 16)) {
    mlch = '\x0a';
  }
  if ((cflag & 1L) == 0) {
    if (BIO_printf(bp, "Attribute Certificate:\x0a") <= 0)
      goto err;
    if (BIO_printf(bp, "%4sData:\x0a", "") <= 0)
      goto err;
  }
  if ((cflag & (1L << 1)) == 0) {
    long l;
    l = X509_ACERT_get_version(x);
    if (l == 1) {
      if (BIO_printf(bp, "%8sVersion: %ld (0x%lx)\x0a", "", l + 1, (unsigned long)l) <= 0)
        goto err;
    } else {
      if (BIO_printf(bp, "%8sVersion: Unknown (%ld)\x0a", "", l) <= 0)
        goto err;
    }
  }
  if ((cflag & (1L << 2)) == 0) {
    const ASN1_INTEGER * serial;
    serial = X509_ACERT_get0_serialNumber(x);
    if (BIO_printf(bp, "%8sSerial Number: ", "") <= 0)
      goto err;
    if (i2a_ASN1_INTEGER(bp, serial) <= 0)
      goto err;
    if (BIO_write(bp, "\x0a", 1) <= 0)
      goto err;
  }
  if ((cflag & (1L << 6)) == 0) {
    const GENERAL_NAMES * holderEntities;
    const OSSL_ISSUER_SERIAL * holder_bcid;
    const X509_NAME * holderIssuer = ((void *)0);
    if (BIO_printf(bp, "%8sHolder:\x0a", "") <= 0)
      goto err;
    holderEntities = X509_ACERT_get0_holder_entityName(x);
    if (holderEntities != ((void *)0)) {
      for (i = 0; i < OPENSSL_sk_num(ossl_check_const_GENERAL_NAME_sk_type(holderEntities)); i++) {
        GENERAL_NAME * entity;
        entity = ((GENERAL_NAME *)OPENSSL_sk_value(ossl_check_const_GENERAL_NAME_sk_type(holderEntities), (i)));
        if (BIO_printf(bp, "%12sName:%c", "", mlch) <= 0)
          goto err;
        if (GENERAL_NAME_print(bp, entity) <= 0)
          goto err;
        if (BIO_write(bp, "\x0a", 1) <= 0)
          goto err;
      }
    }
    if ((holder_bcid = X509_ACERT_get0_holder_baseCertId(x)) != ((void *)0))
      holderIssuer = OSSL_ISSUER_SERIAL_get0_issuer(holder_bcid);
    if (holderIssuer != ((void *)0)) {
      const ASN1_INTEGER * holder_serial;
      const ASN1_BIT_STRING * iuid;
      if (BIO_printf(bp, "%12sIssuer:%c", "", mlch) <= 0)
        goto err;
      if (X509_NAME_print_ex(bp, holderIssuer, 0, nmflags) <= 0)
        goto err;
      if (BIO_write(bp, "\x0a", 1) <= 0)
        goto err;
      if (BIO_printf(bp, "%12sSerial: ", "") <= 0)
        goto err;
      holder_serial = OSSL_ISSUER_SERIAL_get0_serial(holder_bcid);
      if (i2a_ASN1_INTEGER(bp, holder_serial) <= 0)
        goto err;
      iuid = OSSL_ISSUER_SERIAL_get0_issuerUID(holder_bcid);
      if (iuid != ((void *)0)) {
        if (BIO_printf(bp, "%12sIssuer UID: ", "") <= 0)
          goto err;
        if (X509_signature_dump(bp, iuid, 24) <= 0)
          goto err;
      }
      if (BIO_write(bp, "\x0a", 1) <= 0)
        goto err;
    }
  }
  if ((cflag & (1L << 4)) == 0) {
    const X509_NAME * issuer;
    if (BIO_printf(bp, "%8sIssuer:%c", "", mlch) <= 0)
      goto err;
    issuer = X509_ACERT_get0_issuerName(x);
    if (issuer) {
      if (X509_NAME_print_ex(bp, issuer, 0, nmflags) < 0)
        goto err;
    } else {
      if (BIO_printf(bp, "Unsupported Issuer Type") <= 0)
        goto err;
    }
    if (BIO_write(bp, "\x0a", 1) <= 0)
      goto err;
  }
  if ((cflag & (1L << 5)) == 0) {
    if (BIO_printf(bp, "%8sValidity\x0a", "") <= 0)
      goto err;
    if (BIO_printf(bp, "%12sNot Before: ", "") <= 0)
      goto err;
    if (ASN1_GENERALIZEDTIME_print(bp, X509_ACERT_get0_notBefore(x)) == 0)
      goto err;
    if (BIO_printf(bp, "\x0a%12sNot After : ", "") <= 0)
      goto err;
    if (ASN1_GENERALIZEDTIME_print(bp, X509_ACERT_get0_notAfter(x)) == 0)
      goto err;
    if (BIO_write(bp, "\x0a", 1) <= 0)
      goto err;
  }
  if ((cflag & (1L << 11)) == 0) {
    if (BIO_printf(bp, "%8sAttributes:\x0a", "") <= 0)
      goto err;
    if (X509_ACERT_get_attr_count(x) == 0) {
      if (BIO_printf(bp, "%12s(none)\x0a", "") <= 0)
        goto err;
    } else {
      for (i = 0; i < X509_ACERT_get_attr_count(x); i++) {
        if (print_attribute(bp, X509_ACERT_get_attr(x, i)) == 0)
          goto err;
      }
    }
  }
  if ((cflag & (1L << 8)) == 0) {
    const struct stack_st_X509_EXTENSION * exts;
    exts = X509_ACERT_get0_extensions(x);
    if (exts != ((void *)0)) {
      if (BIO_printf(bp, "%8sExtensions:\x0a", "") <= 0)
        goto err;
      for (i = 0; i < OPENSSL_sk_num(ossl_check_const_X509_EXTENSION_sk_type(exts)); i++) {
        const ASN1_OBJECT * obj;
        const X509_EXTENSION * ex;
        int critical;
        ex = ((X509_EXTENSION *)OPENSSL_sk_value(ossl_check_const_X509_EXTENSION_sk_type(exts), (i)));
        if (BIO_printf(bp, "%12s", "") <= 0)
          goto err;
        obj = X509_EXTENSION_get_object(ex);
        if (i2a_ASN1_OBJECT(bp, obj) <= 0)
          goto err;
        critical = X509_EXTENSION_get_critical(ex);
        if (BIO_printf(bp, ": %s\x0a", critical ? "critical" : "") <= 0)
          goto err;
        if (X509V3_EXT_print(bp, ex, cflag, 20) <= 0) {
          if (BIO_printf(bp, "%16s", "") <= 0)
            goto err;
          if (ASN1_STRING_print(bp, X509_EXTENSION_get_data(ex)) <= 0)
            goto err;
        }
        if (BIO_write(bp, "\x0a", 1) <= 0)
          goto err;
      }
    }
  }
  if ((cflag & (1L << 9)) == 0) {
    const X509_ALGOR * sig_alg;
    const ASN1_BIT_STRING * sig;
    X509_ACERT_get0_signature(x, &sig, &sig_alg);
    if (X509_signature_print(bp, sig_alg, sig) <= 0)
      return 0;
  }
  return 1;
  err:
  (ERR_new(), ERR_set_debug("crypto/x509/t_acert.c", 284, __func__), ERR_set_error)((11), ((7 | (2 << 18L))), ((void *)0));
  return 0;
}

c_fn int X509_ACERT_print(BIO * bp, X509_ACERT * x) {
  return X509_ACERT_print_ex(bp, x, 0, 0);
}

c_tu_end sourceTU

end OpenSSL.CryptoX509.TAcert
