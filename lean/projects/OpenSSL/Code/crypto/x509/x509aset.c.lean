import C99.DSL

set_option maxRecDepth 2000000
set_option maxHeartbeats 0

namespace OpenSSL.CryptoX509.X509aset

open C99

c_tu_begin sourceTU "crypto/x509/x509aset.c"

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

c_proto void OPENSSL_sk_free(OPENSSL_STACK * arg0);

c_proto int OPENSSL_sk_push(OPENSSL_STACK * st, const void * data);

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

c_fwd struct X509_algor_st;

c_typedef struct X509_algor_st X509_ALGOR;

c_fwd struct X509_name_st;

c_typedef struct X509_name_st X509_NAME;

c_proto void ERR_new(void);

c_proto void ERR_set_debug(const char * file, int line, const char * func);

c_proto void ERR_set_error(int lib, int reason, const char * fmt, ...);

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

c_proto void ASN1_STRING_free(ASN1_STRING * a);

c_proto int ASN1_STRING_copy(ASN1_STRING * dst, const ASN1_STRING * str);

c_proto extern ASN1_STRING * ASN1_STRING_dup(const ASN1_STRING * a);

c_proto extern void ASN1_BIT_STRING_free(ASN1_BIT_STRING * a);

c_proto int ASN1_INTEGER_set(ASN1_INTEGER * a, long v);

c_proto int ASN1_ENUMERATED_set(ASN1_ENUMERATED * a, long v);

c_struct X509_algor_st {
  ASN1_OBJECT * algorithm;
  ASN1_TYPE * parameter;
};

c_struct X509_val_st {
  ASN1_TIME * notBefore;
  ASN1_TIME * notAfter;
};

c_typedef struct X509_val_st X509_VAL;

c_fwd struct stack_st_X509_EXTENSION;

c_typedef struct stack_st_X509_EXTENSION X509_EXTENSIONS;

c_fwd struct stack_st_X509_ATTRIBUTE;

c_proto int X509_ALGOR_copy(X509_ALGOR * dest, const X509_ALGOR * src);

c_proto extern X509_NAME * X509_NAME_dup(const X509_NAME * a);

c_proto extern void X509_NAME_free(X509_NAME * a);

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

c_typedef void (*sk_GENERAL_NAME_freefunc)(GENERAL_NAME *);

c_typedef GENERAL_NAME * (*sk_GENERAL_NAME_copyfunc)(const GENERAL_NAME *);

c_fn static inline void sk_GENERAL_NAME_freefunc_thunk(OPENSSL_sk_freefunc freefunc_arg, void * ptr) {
  sk_GENERAL_NAME_freefunc freefunc = (sk_GENERAL_NAME_freefunc)freefunc_arg;
  freefunc((GENERAL_NAME *)ptr);
}

c_fn static inline void * sk_GENERAL_NAME_copyfunc_thunk(OPENSSL_sk_copyfunc copyfunc_arg, const void * ptr) {
  sk_GENERAL_NAME_copyfunc copyfunc = (sk_GENERAL_NAME_copyfunc)copyfunc_arg;
  return (void *)copyfunc((const GENERAL_NAME *)ptr);
}

c_fn static inline int sk_GENERAL_NAME_cmpfunc_thunk(int (*cmp)(const void *, const void *), const void * a, const void * b) {
  int (*realcmp)(const GENERAL_NAME *const *, const GENERAL_NAME *const *) = (int (*)(const GENERAL_NAME *const *, const GENERAL_NAME *const *))(cmp);
  const GENERAL_NAME *const * at = (const GENERAL_NAME *const *)a;
  const GENERAL_NAME *const * bt = (const GENERAL_NAME *const *)b;
  return realcmp(at, bt);
}

c_pp "__attribute__((unused))"
c_fn static inline GENERAL_NAME * ossl_check_GENERAL_NAME_type(GENERAL_NAME * ptr) {
  return ptr;
}

c_pp "__attribute__((unused))"
c_fn static inline OPENSSL_STACK * ossl_check_GENERAL_NAME_sk_type(struct stack_st_GENERAL_NAME * sk) {
  return (OPENSSL_STACK *)sk;
}

c_typedef struct stack_st_GENERAL_NAME GENERAL_NAMES;

c_proto extern GENERAL_NAME * GENERAL_NAME_new(void);

c_proto extern void GENERAL_NAME_free(GENERAL_NAME * a);

c_proto extern void GENERAL_NAMES_free(GENERAL_NAMES * a);

c_proto void GENERAL_NAME_set0_value(GENERAL_NAME * a, int type, void * value);

c_fwd struct X509_acert_st;

c_typedef struct X509_acert_st X509_ACERT;

c_fwd struct X509_acert_info_st;

c_typedef struct X509_acert_info_st X509_ACERT_INFO;

c_fwd struct ossl_object_digest_info_st;

c_typedef struct ossl_object_digest_info_st OSSL_OBJECT_DIGEST_INFO;

c_fwd struct ossl_issuer_serial_st;

c_typedef struct ossl_issuer_serial_st OSSL_ISSUER_SERIAL;

c_fwd struct X509_acert_issuer_v2form_st;

c_typedef struct X509_acert_issuer_v2form_st X509_ACERT_ISSUER_V2FORM;

c_proto extern void OSSL_OBJECT_DIGEST_INFO_free(OSSL_OBJECT_DIGEST_INFO * a);

c_proto extern void OSSL_ISSUER_SERIAL_free(OSSL_ISSUER_SERIAL * a);

c_proto extern X509_ACERT_ISSUER_V2FORM * X509_ACERT_ISSUER_V2FORM_new(void);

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

c_struct ossl_object_digest_info_st {
  ASN1_ENUMERATED digestedObjectType;
  ASN1_OBJECT * otherObjectTypeID;
  X509_ALGOR digestAlgorithm;
  ASN1_BIT_STRING objectDigest;
};

c_struct ossl_issuer_serial_st {
  struct stack_st_GENERAL_NAME * issuer;
  ASN1_INTEGER serial;
  ASN1_BIT_STRING * issuerUID;
};

c_struct X509_acert_issuer_v2form_st {
  struct stack_st_GENERAL_NAME * issuerName;
  OSSL_ISSUER_SERIAL * baseCertificateId;
  OSSL_OBJECT_DIGEST_INFO * objectDigestInfo;
};

c_struct X509_acert_issuer_st {
  int type;
  union {
    struct stack_st_GENERAL_NAME * v1Form;
    X509_ACERT_ISSUER_V2FORM * v2Form;
  } u;
};

c_typedef struct X509_acert_issuer_st X509_ACERT_ISSUER;

c_struct X509_holder_st {
  OSSL_ISSUER_SERIAL * baseCertificateID;
  struct stack_st_GENERAL_NAME * entityName;
  OSSL_OBJECT_DIGEST_INFO * objectDigestInfo;
};

c_typedef struct X509_holder_st X509_HOLDER;

c_struct X509_acert_info_st {
  ASN1_INTEGER version;
  X509_HOLDER holder;
  X509_ACERT_ISSUER issuer;
  X509_ALGOR signature;
  ASN1_INTEGER serialNumber;
  X509_VAL validityPeriod;
  struct stack_st_X509_ATTRIBUTE * attributes;
  ASN1_BIT_STRING * issuerUID;
  X509_EXTENSIONS * extensions;
};

c_struct X509_acert_st {
  X509_ACERT_INFO * acinfo;
  X509_ALGOR sig_alg;
  ASN1_BIT_STRING signature;
};

c_fn static int replace_gentime(ASN1_STRING * * dest, const ASN1_GENERALIZEDTIME * src) {
  ASN1_STRING * s;
  if (src->type != 24)
    return 0;
  if (*dest == src)
    return 1;
  s = ASN1_STRING_dup(src);
  if (s == ((void *)0)) {
    (ERR_new(), ERR_set_debug("crypto/x509/x509aset.c", 29, __func__), ERR_set_error)((11), ((13 | (2 << 18L))), ((void *)0));
    return 0;
  }
  ASN1_STRING_free(*dest);
  *dest = s;
  return 1;
}

c_fn static int replace_dirName(GENERAL_NAMES * * names, const X509_NAME * dirName) {
  GENERAL_NAME * gen_name = ((void *)0);
  struct stack_st_GENERAL_NAME * new_names = ((void *)0);
  X509_NAME * name_copy;
  if ((name_copy = X509_NAME_dup(dirName)) == ((void *)0)) {
    (ERR_new(), ERR_set_debug("crypto/x509/x509aset.c", 46, __func__), ERR_set_error)((11), ((13 | (2 << 18L))), ((void *)0));
    goto err;
  }
  if ((new_names = ((struct stack_st_GENERAL_NAME *)OPENSSL_sk_set_thunks(OPENSSL_sk_set_copy_thunks(OPENSSL_sk_set_cmp_thunks(OPENSSL_sk_new_null(), sk_GENERAL_NAME_cmpfunc_thunk), sk_GENERAL_NAME_copyfunc_thunk), sk_GENERAL_NAME_freefunc_thunk))) == ((void *)0)) {
    (ERR_new(), ERR_set_debug("crypto/x509/x509aset.c", 51, __func__), ERR_set_error)((11), ((13 | (2 << 18L))), ((void *)0));
    goto err;
  }
  if ((gen_name = GENERAL_NAME_new()) == ((void *)0)) {
    (ERR_new(), ERR_set_debug("crypto/x509/x509aset.c", 56, __func__), ERR_set_error)((11), ((13 | (2 << 18L))), ((void *)0));
    goto err;
  }
  if (OPENSSL_sk_push(ossl_check_GENERAL_NAME_sk_type(new_names), ossl_check_GENERAL_NAME_type(gen_name)) <= 0) {
    (ERR_new(), ERR_set_debug("crypto/x509/x509aset.c", 61, __func__), ERR_set_error)((11), ((15 | (2 << 18L))), ((void *)0));
    goto err;
  }
  GENERAL_NAME_set0_value(gen_name, 4, name_copy);
  GENERAL_NAMES_free(*names);
  *names = new_names;
  return 1;
  err:
  GENERAL_NAME_free(gen_name);
  OPENSSL_sk_free(ossl_check_GENERAL_NAME_sk_type(new_names));
  X509_NAME_free(name_copy);
  return 0;
}

c_fn int OSSL_OBJECT_DIGEST_INFO_set1_digest(OSSL_OBJECT_DIGEST_INFO * o, int digestedObjectType, X509_ALGOR * digestAlgorithm, ASN1_BIT_STRING * digest) {
  if (ASN1_ENUMERATED_set(&o->digestedObjectType, digestedObjectType) <= 0)
    return 0;
  if (X509_ALGOR_copy(&o->digestAlgorithm, digestAlgorithm) <= 0)
    return 0;
  if (ASN1_STRING_copy(&o->objectDigest, digest) <= 0)
    return 0;
  return 1;
}

c_fn int OSSL_ISSUER_SERIAL_set1_issuer(OSSL_ISSUER_SERIAL * isss, const X509_NAME * issuer) {
  return replace_dirName(&isss->issuer, issuer);
}

c_fn int OSSL_ISSUER_SERIAL_set1_serial(OSSL_ISSUER_SERIAL * isss, const ASN1_INTEGER * serial) {
  return ASN1_STRING_copy(&isss->serial, serial);
}

c_fn int OSSL_ISSUER_SERIAL_set1_issuerUID(OSSL_ISSUER_SERIAL * isss, const ASN1_BIT_STRING * uid) {
  ASN1_BIT_STRING * new_uid;
  if (isss->issuerUID == uid)
    return 1;
  new_uid = ASN1_STRING_dup(uid);
  if (new_uid == ((void *)0)) {
    (ERR_new(), ERR_set_debug("crypto/x509/x509aset.c", 118, __func__), ERR_set_error)((11), ((13 | (2 << 18L))), ((void *)0));
    return 0;
  }
  ASN1_BIT_STRING_free(isss->issuerUID);
  isss->issuerUID = new_uid;
  return 1;
}

c_fn int X509_ACERT_set_version(X509_ACERT * x, long version) {
  return ASN1_INTEGER_set(&x->acinfo->version, version);
}

c_fn void X509_ACERT_set0_holder_entityName(X509_ACERT * x, GENERAL_NAMES * names) {
  GENERAL_NAMES_free(x->acinfo->holder.entityName);
  x->acinfo->holder.entityName = names;
}

c_fn void X509_ACERT_set0_holder_baseCertId(X509_ACERT * x, OSSL_ISSUER_SERIAL * isss) {
  OSSL_ISSUER_SERIAL_free(x->acinfo->holder.baseCertificateID);
  x->acinfo->holder.baseCertificateID = isss;
}

c_fn void X509_ACERT_set0_holder_digest(X509_ACERT * x, OSSL_OBJECT_DIGEST_INFO * dinfo) {
  OSSL_OBJECT_DIGEST_INFO_free(x->acinfo->holder.objectDigestInfo);
  x->acinfo->holder.objectDigestInfo = dinfo;
}

c_fn int X509_ACERT_set1_issuerName(X509_ACERT * x, const X509_NAME * name) {
  X509_ACERT_ISSUER * issuer = &x->acinfo->issuer;
  X509_ACERT_ISSUER_V2FORM * v2Form;
  if (issuer->type != 1 || issuer->u.v2Form == ((void *)0)) {
    v2Form = X509_ACERT_ISSUER_V2FORM_new();
    if (v2Form == ((void *)0)) {
      (ERR_new(), ERR_set_debug("crypto/x509/x509aset.c", 160, __func__), ERR_set_error)((11), ((13 | (2 << 18L))), ((void *)0));
      return 0;
    }
    if (issuer->type != 1)
      GENERAL_NAMES_free(issuer->u.v1Form);
    issuer->u.v2Form = v2Form;
    issuer->type = 1;
  }
  return replace_dirName(&issuer->u.v2Form->issuerName, name);
}

c_fn int X509_ACERT_set1_serialNumber(X509_ACERT * x, const ASN1_INTEGER * serial) {
  return ASN1_STRING_copy(&x->acinfo->serialNumber, serial);
}

c_fn int X509_ACERT_set1_notBefore(X509_ACERT * x, const ASN1_GENERALIZEDTIME * time) {
  return replace_gentime(&x->acinfo->validityPeriod.notBefore, time);
}

c_fn int X509_ACERT_set1_notAfter(X509_ACERT * x, const ASN1_GENERALIZEDTIME * time) {
  return replace_gentime(&x->acinfo->validityPeriod.notAfter, time);
}

c_tu_end sourceTU

end OpenSSL.CryptoX509.X509aset
