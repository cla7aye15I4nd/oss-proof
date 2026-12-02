import C99.DSL

set_option maxRecDepth 2000000
set_option maxHeartbeats 0

namespace OpenSSL.CryptoTs.TsConf

open C99

c_tu_begin sourceTU "crypto/ts/ts_conf.c"

c_pp "extern int strcmp(const char *, const char *) __attribute__((nothrow, pure, nonnull(1, 2)));"
c_proto extern int strcmp(const char * __s1, const char * __s2);

c_fwd struct stack_st;

c_typedef struct stack_st OPENSSL_STACK;

c_typedef void (*OPENSSL_sk_freefunc)(void *);

c_typedef void (*OPENSSL_sk_freefunc_thunk)(OPENSSL_sk_freefunc, void *);

c_typedef void * (*OPENSSL_sk_copyfunc)(const void *);

c_typedef void * (*OPENSSL_sk_copyfunc_thunk)(OPENSSL_sk_copyfunc, const void *);

c_proto int OPENSSL_sk_num(const OPENSSL_STACK * arg0);

c_proto void * OPENSSL_sk_value(const OPENSSL_STACK * arg0, int arg1);

c_proto OPENSSL_STACK * OPENSSL_sk_new_null(void);

c_proto OPENSSL_STACK * OPENSSL_sk_set_thunks(OPENSSL_STACK * st, OPENSSL_sk_freefunc_thunk f_thunk);

c_typedef int (*c2lean_fp_1)(const void *, const void *);

c_proto OPENSSL_STACK * OPENSSL_sk_set_cmp_thunks(OPENSSL_STACK * st, int (*c_thunk)(c2lean_fp_1, const void *, const void *));

c_proto OPENSSL_STACK * OPENSSL_sk_set_copy_thunks(OPENSSL_STACK * st, OPENSSL_sk_copyfunc_thunk cp_thunk);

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

c_fwd struct bio_st;

c_typedef struct bio_st BIO;

c_fwd struct evp_cipher_st;

c_typedef struct evp_cipher_st EVP_CIPHER;

c_fwd struct evp_md_st;

c_typedef struct evp_md_st EVP_MD;

c_fwd struct evp_pkey_st;

c_typedef struct evp_pkey_st EVP_PKEY;

c_fwd struct x509_st;

c_typedef struct x509_st X509;

c_fwd struct X509_algor_st;

c_typedef struct X509_algor_st X509_ALGOR;

c_fwd struct X509_crl_st;

c_typedef struct X509_crl_st X509_CRL;

c_fwd struct conf_st;

c_typedef struct conf_st CONF;

c_fwd struct ossl_lib_ctx_st;

c_typedef struct ossl_lib_ctx_st OSSL_LIB_CTX;

c_typedef_fn int pem_password_cb(char *, int, int, void *);

c_proto BIO * BIO_new_file(const char * filename, const char * mode);

c_proto int BIO_free(BIO * a);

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

c_proto void ASN1_OBJECT_free(ASN1_OBJECT * a);

c_proto void ERR_new(void);

c_proto void ERR_set_debug(const char * file, int line, const char * func);

c_proto void ERR_set_error(int lib, int reason, const char * fmt, ...);

c_proto int ossl_strtoint(const char * str, char * * endptr, int base, int * result);

c_proto ASN1_OBJECT * OBJ_txt2obj(const char * s, int no_name);

c_struct evp_cipher_info_st {
  const EVP_CIPHER * cipher;
  unsigned char iv[16];
};

c_typedef struct evp_cipher_info_st EVP_CIPHER_INFO;

c_proto const EVP_MD * EVP_get_digestbyname(const char * name);

c_proto void EVP_PKEY_free(EVP_PKEY * pkey);

c_fwd struct stack_st_X509;

c_typedef void (*sk_X509_freefunc)(X509 *);

c_typedef X509 * (*sk_X509_copyfunc)(const X509 *);

c_fn static inline void sk_X509_freefunc_thunk(OPENSSL_sk_freefunc freefunc_arg, void * ptr) {
  sk_X509_freefunc freefunc = (sk_X509_freefunc)freefunc_arg;
  freefunc((X509 *)ptr);
}

c_fn static inline void * sk_X509_copyfunc_thunk(OPENSSL_sk_copyfunc copyfunc_arg, const void * ptr) {
  sk_X509_copyfunc copyfunc = (sk_X509_copyfunc)copyfunc_arg;
  return (void *)copyfunc((const X509 *)ptr);
}

c_fn static inline int sk_X509_cmpfunc_thunk(int (*cmp)(const void *, const void *), const void * a, const void * b) {
  int (*realcmp)(const X509 *const *, const X509 *const *) = (int (*)(const X509 *const *, const X509 *const *))(cmp);
  const X509 *const * at = (const X509 *const *)a;
  const X509 *const * bt = (const X509 *const *)b;
  return realcmp(at, bt);
}

c_struct X509_algor_st {
  ASN1_OBJECT * algorithm;
  ASN1_TYPE * parameter;
};

c_struct private_key_st {
  int version;
  X509_ALGOR * enc_algor;
  ASN1_OCTET_STRING * enc_pkey;
  EVP_PKEY * dec_pkey;
  int key_length;
  char * key_data;
  int key_free;
  EVP_CIPHER_INFO cipher;
};

c_typedef struct private_key_st X509_PKEY;

c_struct X509_info_st {
  X509 * x509;
  X509_CRL * crl;
  X509_PKEY * x_pkey;
  EVP_CIPHER_INFO enc_cipher;
  int enc_len;
  char * enc_data;
};

c_typedef struct X509_info_st X509_INFO;

c_fwd struct stack_st_X509_INFO;

c_typedef void (*sk_X509_INFO_freefunc)(X509_INFO *);

c_pp "__attribute__((unused))"
c_fn static inline const OPENSSL_STACK * ossl_check_const_X509_INFO_sk_type(const struct stack_st_X509_INFO * sk) {
  return (const OPENSSL_STACK *)sk;
}

c_pp "__attribute__((unused))"
c_fn static inline OPENSSL_STACK * ossl_check_X509_INFO_sk_type(struct stack_st_X509_INFO * sk) {
  return (OPENSSL_STACK *)sk;
}

c_pp "__attribute__((unused))"
c_fn static inline OPENSSL_sk_freefunc ossl_check_X509_INFO_freefunc_type(sk_X509_INFO_freefunc fr) {
  return (OPENSSL_sk_freefunc)fr;
}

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

c_fwd union lh_CONF_VALUE_dummy;

c_union lh_CONF_VALUE_dummy {
  void * d1;
  unsigned long d2;
  int d3;
};

c_struct lhash_st_CONF_VALUE {
  union lh_CONF_VALUE_dummy dummy;
};

c_fwd struct conf_method_st;

c_typedef struct conf_method_st CONF_METHOD;

c_struct conf_method_st {
  const char * name;
  CONF * (*create)(CONF_METHOD *);
  int (*init)(CONF *);
  int (*destroy)(CONF *);
  int (*destroy_data)(CONF *);
  int (*load_bio)(CONF *, BIO *, long *);
  int (*dump)(const CONF *, BIO *);
  int (*is_number)(const CONF *, char);
  int (*to_int)(const CONF *, char);
  int (*load)(CONF *, const char *, long *);
};

c_struct conf_st {
  CONF_METHOD * meth;
  void * meth_data;
  struct lhash_st_CONF_VALUE * data;
  int flag_dollarid;
  int flag_abspath;
  char * includedir;
  OSSL_LIB_CTX * libctx;
};

c_proto char * NCONF_get_string(const CONF * conf, const char * group, const char * name);

c_proto extern void X509_free(X509 * a);

c_proto void X509_INFO_free(X509_INFO * a);

c_proto void OSSL_STACK_OF_X509_free(struct stack_st_X509 * certs);

c_proto int X509_add_cert(struct stack_st_X509 * sk, const X509 * cert, int flags);

c_proto struct stack_st_X509_INFO * PEM_X509_INFO_read_bio(BIO * bp, struct stack_st_X509_INFO * sk, pem_password_cb * cb, void * u);

c_proto extern X509 * PEM_read_bio_X509_AUX(BIO * out, X509 * * x, pem_password_cb * cb, void * u);

c_proto extern EVP_PKEY * PEM_read_bio_PrivateKey(BIO * out, EVP_PKEY * * x, pem_password_cb * cb, void * u);

c_proto void X509V3_conf_free(CONF_VALUE * val);

c_proto struct stack_st_CONF_VALUE * X509V3_parse_list(const char * line);

c_fwd struct TS_resp_ctx;

c_typedef ASN1_INTEGER * (*TS_serial_cb)(struct TS_resp_ctx *, void *);

c_typedef struct TS_resp_ctx TS_RESP_CTX;

c_proto int TS_RESP_CTX_set_signer_cert(TS_RESP_CTX * ctx, X509 * signer);

c_proto int TS_RESP_CTX_set_signer_key(TS_RESP_CTX * ctx, EVP_PKEY * key);

c_proto int TS_RESP_CTX_set_signer_digest(TS_RESP_CTX * ctx, const EVP_MD * signer_digest);

c_proto int TS_RESP_CTX_set_ess_cert_id_digest(TS_RESP_CTX * ctx, const EVP_MD * md);

c_proto int TS_RESP_CTX_set_def_policy(TS_RESP_CTX * ctx, const ASN1_OBJECT * def_policy);

c_proto int TS_RESP_CTX_set_certs(TS_RESP_CTX * ctx, struct stack_st_X509 * certs);

c_proto int TS_RESP_CTX_add_policy(TS_RESP_CTX * ctx, const ASN1_OBJECT * policy);

c_proto int TS_RESP_CTX_add_md(TS_RESP_CTX * ctx, const EVP_MD * md);

c_proto int TS_RESP_CTX_set_accuracy(TS_RESP_CTX * ctx, int secs, int millis, int micros);

c_proto int TS_RESP_CTX_set_clock_precision_digits(TS_RESP_CTX * ctx, unsigned int clock_precision_digits);

c_proto void TS_RESP_CTX_add_flags(TS_RESP_CTX * ctx, int flags);

c_proto void TS_RESP_CTX_set_serial_cb(TS_RESP_CTX * ctx, TS_serial_cb cb, void * data);

c_proto X509 * TS_CONF_load_cert(const char * file);

c_proto struct stack_st_X509 * TS_CONF_load_certs(const char * file);

c_proto EVP_PKEY * TS_CONF_load_key(const char * file, const char * pass);

c_proto long _CONF_get_number(const CONF * conf, const char * section, const char * name);

c_fn X509 * TS_CONF_load_cert(const char * file) {
  BIO * cert = ((void *)0);
  X509 * x = ((void *)0);
  if ((cert = BIO_new_file(file, "r")) == ((void *)0))
    goto end;
  x = PEM_read_bio_X509_AUX(cert, ((void *)0), ((void *)0), ((void *)0));
  end:
  if (x == ((void *)0))
    (ERR_new(), ERR_set_debug("crypto/ts/ts_conf.c", 57, __func__), ERR_set_error)((47), (137), ((void *)0));
  BIO_free(cert);
  return x;
}

c_fn struct stack_st_X509 * TS_CONF_load_certs(const char * file) {
  BIO * certs = ((void *)0);
  struct stack_st_X509 * othercerts = ((void *)0);
  struct stack_st_X509_INFO * allcerts = ((void *)0);
  int i;
  if ((certs = BIO_new_file(file, "r")) == ((void *)0))
    goto end;
  if ((othercerts = ((struct stack_st_X509 *)OPENSSL_sk_set_thunks(OPENSSL_sk_set_copy_thunks(OPENSSL_sk_set_cmp_thunks(OPENSSL_sk_new_null(), sk_X509_cmpfunc_thunk), sk_X509_copyfunc_thunk), sk_X509_freefunc_thunk))) == ((void *)0))
    goto end;
  allcerts = PEM_X509_INFO_read_bio(certs, ((void *)0), ((void *)0), ((void *)0));
  for (i = 0; i < OPENSSL_sk_num(ossl_check_const_X509_INFO_sk_type(allcerts)); i++) {
    X509_INFO * xi = ((X509_INFO *)OPENSSL_sk_value(ossl_check_const_X509_INFO_sk_type(allcerts), (i)));
    if (xi->x509 != ((void *)0)) {
      if (!X509_add_cert(othercerts, xi->x509, 0)) {
        OSSL_STACK_OF_X509_free(othercerts);
        othercerts = ((void *)0);
        goto end;
      }
      xi->x509 = ((void *)0);
    }
  }
  end:
  if (othercerts == ((void *)0))
    (ERR_new(), ERR_set_debug("crypto/ts/ts_conf.c", 93, __func__), ERR_set_error)((47), (137), ((void *)0));
  OPENSSL_sk_pop_free(ossl_check_X509_INFO_sk_type(allcerts), ossl_check_X509_INFO_freefunc_type(X509_INFO_free));
  BIO_free(certs);
  return othercerts;
}

c_fn EVP_PKEY * TS_CONF_load_key(const char * file, const char * pass) {
  BIO * key = ((void *)0);
  EVP_PKEY * pkey = ((void *)0);
  if ((key = BIO_new_file(file, "r")) == ((void *)0))
    goto end;
  pkey = PEM_read_bio_PrivateKey(key, ((void *)0), ((void *)0), (char *)pass);
  end:
  if (pkey == ((void *)0))
    (ERR_new(), ERR_set_debug("crypto/ts/ts_conf.c", 113, __func__), ERR_set_error)((47), (138), ((void *)0));
  BIO_free(key);
  return pkey;
}

c_fn static void ts_CONF_lookup_fail(const char * name, const char * tag) {
  (ERR_new(), ERR_set_debug("crypto/ts/ts_conf.c", 122, __func__), ERR_set_error)(47, 136, "%s::%s", name, tag);
}

c_fn static void ts_CONF_invalid(const char * name, const char * tag) {
  (ERR_new(), ERR_set_debug("crypto/ts/ts_conf.c", 127, __func__), ERR_set_error)(47, 135, "%s::%s", name, tag);
}

c_fn const char * TS_CONF_get_tsa_section(CONF * conf, const char * section) {
  if (!section) {
    section = NCONF_get_string(conf, "tsa", "default_tsa");
    if (!section)
      ts_CONF_lookup_fail("tsa", "default_tsa");
  }
  return section;
}

c_fn int TS_CONF_set_serial(CONF * conf, const char * section, TS_serial_cb cb, TS_RESP_CTX * ctx) {
  int ret = 0;
  char * serial = NCONF_get_string(conf, section, "serial");
  if (!serial) {
    ts_CONF_lookup_fail(section, "serial");
    goto err;
  }
  TS_RESP_CTX_set_serial_cb(ctx, cb, serial);
  ret = 1;
  err:
  return ret;
}

c_fn int TS_CONF_set_signer_cert(CONF * conf, const char * section, const char * cert, TS_RESP_CTX * ctx) {
  int ret = 0;
  X509 * cert_obj = ((void *)0);
  if (cert == ((void *)0)) {
    cert = NCONF_get_string(conf, section, "signer_cert");
    if (cert == ((void *)0)) {
      ts_CONF_lookup_fail(section, "signer_cert");
      goto err;
    }
  }
  if ((cert_obj = TS_CONF_load_cert(cert)) == ((void *)0))
    goto err;
  if (!TS_RESP_CTX_set_signer_cert(ctx, cert_obj))
    goto err;
  ret = 1;
  err:
  X509_free(cert_obj);
  return ret;
}

c_fn int TS_CONF_set_certs(CONF * conf, const char * section, const char * certs, TS_RESP_CTX * ctx) {
  int ret = 0;
  struct stack_st_X509 * certs_obj = ((void *)0);
  if (certs == ((void *)0)) {
    if ((certs = NCONF_get_string(conf, section, "certs")) == ((void *)0))
      goto end;
  }
  if ((certs_obj = TS_CONF_load_certs(certs)) == ((void *)0))
    goto err;
  if (!TS_RESP_CTX_set_certs(ctx, certs_obj))
    goto err;
  end:
  ret = 1;
  err:
  OSSL_STACK_OF_X509_free(certs_obj);
  return ret;
}

c_fn int TS_CONF_set_signer_key(CONF * conf, const char * section, const char * key, const char * pass, TS_RESP_CTX * ctx) {
  int ret = 0;
  EVP_PKEY * key_obj = ((void *)0);
  if (!key)
    key = NCONF_get_string(conf, section, "signer_key");
  if (!key) {
    ts_CONF_lookup_fail(section, "signer_key");
    goto err;
  }
  if ((key_obj = TS_CONF_load_key(key, pass)) == ((void *)0))
    goto err;
  if (!TS_RESP_CTX_set_signer_key(ctx, key_obj))
    goto err;
  ret = 1;
  err:
  EVP_PKEY_free(key_obj);
  return ret;
}

c_fn int TS_CONF_set_signer_digest(CONF * conf, const char * section, const char * md, TS_RESP_CTX * ctx) {
  int ret = 0;
  const EVP_MD * sign_md = ((void *)0);
  if (md == ((void *)0))
    md = NCONF_get_string(conf, section, "signer_digest");
  if (md == ((void *)0)) {
    ts_CONF_lookup_fail(section, "signer_digest");
    goto err;
  }
  sign_md = EVP_get_digestbyname(md);
  if (sign_md == ((void *)0)) {
    ts_CONF_invalid(section, "signer_digest");
    goto err;
  }
  if (!TS_RESP_CTX_set_signer_digest(ctx, sign_md))
    goto err;
  ret = 1;
  err:
  return ret;
}

c_fn int TS_CONF_set_def_policy(CONF * conf, const char * section, const char * policy, TS_RESP_CTX * ctx) {
  int ret = 0;
  ASN1_OBJECT * policy_obj = ((void *)0);
  if (policy == ((void *)0))
    policy = NCONF_get_string(conf, section, "default_policy");
  if (policy == ((void *)0)) {
    ts_CONF_lookup_fail(section, "default_policy");
    goto err;
  }
  if ((policy_obj = OBJ_txt2obj(policy, 0)) == ((void *)0)) {
    ts_CONF_invalid(section, "default_policy");
    goto err;
  }
  if (!TS_RESP_CTX_set_def_policy(ctx, policy_obj))
    goto err;
  ret = 1;
  err:
  ASN1_OBJECT_free(policy_obj);
  return ret;
}

c_fn int TS_CONF_set_policies(CONF * conf, const char * section, TS_RESP_CTX * ctx) {
  int ret = 0;
  int i;
  struct stack_st_CONF_VALUE * list = ((void *)0);
  char * policies = NCONF_get_string(conf, section, "other_policies");
  if (policies && (list = X509V3_parse_list(policies)) == ((void *)0)) {
    ts_CONF_invalid(section, "other_policies");
    goto err;
  }
  for (i = 0; i < OPENSSL_sk_num(ossl_check_const_CONF_VALUE_sk_type(list)); ++i) {
    CONF_VALUE * val = ((CONF_VALUE *)OPENSSL_sk_value(ossl_check_const_CONF_VALUE_sk_type(list), (i)));
    const char * extval = val->value ? val->value : val->name;
    ASN1_OBJECT * objtmp;
    if ((objtmp = OBJ_txt2obj(extval, 0)) == ((void *)0)) {
      ts_CONF_invalid(section, "other_policies");
      goto err;
    }
    if (!TS_RESP_CTX_add_policy(ctx, objtmp)) {
      ASN1_OBJECT_free(objtmp);
      goto err;
    }
    ASN1_OBJECT_free(objtmp);
  }
  ret = 1;
  err:
  OPENSSL_sk_pop_free(ossl_check_CONF_VALUE_sk_type(list), ossl_check_CONF_VALUE_freefunc_type(X509V3_conf_free));
  return ret;
}

c_fn int TS_CONF_set_digests(CONF * conf, const char * section, TS_RESP_CTX * ctx) {
  int ret = 0;
  int i;
  struct stack_st_CONF_VALUE * list = ((void *)0);
  char * digests = NCONF_get_string(conf, section, "digests");
  if (digests == ((void *)0)) {
    ts_CONF_lookup_fail(section, "digests");
    goto err;
  }
  if ((list = X509V3_parse_list(digests)) == ((void *)0)) {
    ts_CONF_invalid(section, "digests");
    goto err;
  }
  if (OPENSSL_sk_num(ossl_check_const_CONF_VALUE_sk_type(list)) == 0) {
    ts_CONF_invalid(section, "digests");
    goto err;
  }
  for (i = 0; i < OPENSSL_sk_num(ossl_check_const_CONF_VALUE_sk_type(list)); ++i) {
    CONF_VALUE * val = ((CONF_VALUE *)OPENSSL_sk_value(ossl_check_const_CONF_VALUE_sk_type(list), (i)));
    const char * extval = val->value ? val->value : val->name;
    const EVP_MD * md;
    if ((md = EVP_get_digestbyname(extval)) == ((void *)0)) {
      ts_CONF_invalid(section, "digests");
      goto err;
    }
    if (!TS_RESP_CTX_add_md(ctx, md))
      goto err;
  }
  ret = 1;
  err:
  OPENSSL_sk_pop_free(ossl_check_CONF_VALUE_sk_type(list), ossl_check_CONF_VALUE_freefunc_type(X509V3_conf_free));
  return ret;
}

c_fn int TS_CONF_set_accuracy(CONF * conf, const char * section, TS_RESP_CTX * ctx) {
  int ret = 0;
  int i;
  int secs = 0;
  int millis = 0;
  int micros = 0;
  struct stack_st_CONF_VALUE * list = ((void *)0);
  char * accuracy = NCONF_get_string(conf, section, "accuracy");
  if (accuracy && (list = X509V3_parse_list(accuracy)) == ((void *)0)) {
    ts_CONF_invalid(section, "accuracy");
    goto err;
  }
  for (i = 0; i < OPENSSL_sk_num(ossl_check_const_CONF_VALUE_sk_type(list)); ++i) {
    CONF_VALUE * val = ((CONF_VALUE *)OPENSSL_sk_value(ossl_check_const_CONF_VALUE_sk_type(list), (i)));
    if (strcmp(val->name, "secs") == 0) {
      if (val->value != ((void *)0) && (!ossl_strtoint(val->value, ((void *)0), 10, &secs) || secs < 0)) {
        ts_CONF_invalid(section, "accuracy");
        goto err;
      }
    } else
      if (strcmp(val->name, "millisecs") == 0) {
        if (val->value != ((void *)0) && (!ossl_strtoint(val->value, ((void *)0), 10, &millis) || millis < 0)) {
          ts_CONF_invalid(section, "accuracy");
          goto err;
        }
      } else
        if (strcmp(val->name, "microsecs") == 0) {
          if (val->value != ((void *)0) && (!ossl_strtoint(val->value, ((void *)0), 10, &micros) || micros < 0)) {
            ts_CONF_invalid(section, "accuracy");
            goto err;
          }
        } else {
          ts_CONF_invalid(section, "accuracy");
          goto err;
        }
  }
  if (!TS_RESP_CTX_set_accuracy(ctx, secs, millis, micros))
    goto err;
  ret = 1;
  err:
  OPENSSL_sk_pop_free(ossl_check_CONF_VALUE_sk_type(list), ossl_check_CONF_VALUE_freefunc_type(X509V3_conf_free));
  return ret;
}

c_fn int TS_CONF_set_clock_precision_digits(const CONF * conf, const char * section, TS_RESP_CTX * ctx) {
  int ret = 0;
  long digits = 0;
  digits = _CONF_get_number(conf, section, "clock_precision_digits");
  if (digits < 0 || digits > 6) {
    ts_CONF_invalid(section, "clock_precision_digits");
    goto err;
  }
  if (!TS_RESP_CTX_set_clock_precision_digits(ctx, digits))
    goto err;
  return 1;
  err:
  return ret;
}

c_fn static int ts_CONF_add_flag(CONF * conf, const char * section, const char * field, int flag, TS_RESP_CTX * ctx) {
  const char * value = NCONF_get_string(conf, section, field);
  if (value) {
    if (strcmp(value, "yes") == 0)
      TS_RESP_CTX_add_flags(ctx, flag);
    else
      if (strcmp(value, "no") != 0) {
        ts_CONF_invalid(section, field);
        return 0;
      }
  }
  return 1;
}

c_fn int TS_CONF_set_ordering(CONF * conf, const char * section, TS_RESP_CTX * ctx) {
  return ts_CONF_add_flag(conf, section, "ordering", 2, ctx);
}

c_fn int TS_CONF_set_tsa_name(CONF * conf, const char * section, TS_RESP_CTX * ctx) {
  return ts_CONF_add_flag(conf, section, "tsa_name", 1, ctx);
}

c_fn int TS_CONF_set_ess_cert_id_chain(CONF * conf, const char * section, TS_RESP_CTX * ctx) {
  return ts_CONF_add_flag(conf, section, "ess_cert_id_chain", 4, ctx);
}

c_fn int TS_CONF_set_ess_cert_id_digest(CONF * conf, const char * section, TS_RESP_CTX * ctx) {
  int ret = 0;
  const EVP_MD * cert_md = ((void *)0);
  const char * md = NCONF_get_string(conf, section, "ess_cert_id_alg");
  if (md == ((void *)0))
    md = "sha256";
  cert_md = EVP_get_digestbyname(md);
  if (cert_md == ((void *)0)) {
    ts_CONF_invalid(section, "ess_cert_id_alg");
    goto err;
  }
  if (!TS_RESP_CTX_set_ess_cert_id_digest(ctx, cert_md))
    goto err;
  ret = 1;
  err:
  return ret;
}

c_tu_end sourceTU

end OpenSSL.CryptoTs.TsConf
