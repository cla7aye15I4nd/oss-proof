import C99.DSL

set_option maxRecDepth 2000000
set_option maxHeartbeats 0

namespace OpenSSL.CryptoX509.V3Pci

open C99

c_tu_begin sourceTU "crypto/x509/v3_pci.c"


c_typedef unsigned long size_t;

c_pp "extern void * memcpy(void *restrict, const void *restrict, size_t) __attribute__((nothrow, nonnull(1, 2)));"
c_proto extern void * memcpy(void * __dest, const void * __src, size_t __n);

c_pp "extern int strcmp(const char *, const char *) __attribute__((nothrow, pure, nonnull(1, 2)));"
c_proto extern int strcmp(const char * __s1, const char * __s2);

c_pp "extern int strncmp(const char *, const char *, size_t) __attribute__((nothrow, pure, nonnull(1, 2)));"
c_proto extern int strncmp(const char * __s1, const char * __s2, size_t __n);

c_pp "extern unsigned long strlen(const char *) __attribute__((nothrow, pure, nonnull(1)));"
c_proto extern unsigned long strlen(const char * __s);

c_fwd struct stack_st;

c_typedef struct stack_st OPENSSL_STACK;

c_typedef void (*OPENSSL_sk_freefunc)(void *);

c_proto int OPENSSL_sk_num(const OPENSSL_STACK * arg0);

c_proto void * OPENSSL_sk_value(const OPENSSL_STACK * arg0, int arg1);

c_proto void OPENSSL_sk_pop_free(OPENSSL_STACK * st, OPENSSL_sk_freefunc func);

c_fwd struct asn1_string_st;

c_typedef struct asn1_string_st ASN1_INTEGER;

c_typedef struct asn1_string_st ASN1_OCTET_STRING;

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

c_fwd struct v3_ext_ctx;

c_typedef struct v3_ext_ctx X509V3_CTX;

c_proto unsigned char * OPENSSL_hexstr2buf(const char * str, long * buflen);

c_proto void CRYPTO_free(void * ptr, const char * file, int line);

c_proto void * CRYPTO_realloc(void * addr, size_t num, const char * file, int line);

c_proto int BIO_test_flags(const BIO * b, int flags);

c_proto BIO * BIO_new_file(const char * filename, const char * mode);

c_proto int BIO_read(BIO * b, void * data, int dlen);

c_proto int BIO_puts(BIO * bp, const char * buf);

c_proto void BIO_free_all(BIO * a);

c_proto int BIO_printf(BIO * bio, const char * format, ...);

c_typedef_fn const ASN1_ITEM * ASN1_ITEM_EXP(void);

c_proto void ASN1_OBJECT_free(ASN1_OBJECT * a);

c_proto extern void ASN1_INTEGER_free(ASN1_INTEGER * a);

c_proto extern ASN1_OCTET_STRING * ASN1_OCTET_STRING_new(void);

c_proto extern void ASN1_OCTET_STRING_free(ASN1_OCTET_STRING * a);

c_proto int i2a_ASN1_INTEGER(BIO * bp, const ASN1_INTEGER * a);

c_proto int i2a_ASN1_OBJECT(BIO * bp, const ASN1_OBJECT * a);

c_proto void ERR_new(void);

c_proto void ERR_set_debug(const char * file, int line, const char * func);

c_proto void ERR_set_error(int lib, int reason, const char * fmt, ...);

c_proto void ERR_add_error_data(int num, ...);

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

c_proto ASN1_OBJECT * OBJ_txt2obj(const char * s, int no_name);

c_fwd struct X509_req_st;

c_typedef struct X509_req_st X509_REQ;

c_typedef void * (*X509V3_EXT_NEW)(void);

c_typedef void (*X509V3_EXT_FREE)(void *);

c_typedef void * (*X509V3_EXT_D2I)(void *, const unsigned char * *, long);

c_typedef int (*X509V3_EXT_I2D)(const void *, unsigned char * *);

c_fwd struct v3_ext_method;

c_typedef struct stack_st_CONF_VALUE * (*X509V3_EXT_I2V)(const struct v3_ext_method *, void *, struct stack_st_CONF_VALUE *);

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

c_struct PROXY_POLICY_st {
  ASN1_OBJECT * policyLanguage;
  ASN1_OCTET_STRING * policy;
};

c_typedef struct PROXY_POLICY_st PROXY_POLICY;

c_struct PROXY_CERT_INFO_EXTENSION_st {
  ASN1_INTEGER * pcPathLengthConstraint;
  PROXY_POLICY * proxyPolicy;
};

c_typedef struct PROXY_CERT_INFO_EXTENSION_st PROXY_CERT_INFO_EXTENSION;

c_proto extern PROXY_CERT_INFO_EXTENSION * PROXY_CERT_INFO_EXTENSION_new(void);

c_proto extern void PROXY_CERT_INFO_EXTENSION_free(PROXY_CERT_INFO_EXTENSION * a);

c_proto extern const ASN1_ITEM * PROXY_CERT_INFO_EXTENSION_it(void);

c_proto void X509V3_conf_free(CONF_VALUE * val);

c_proto int X509V3_get_value_int(const CONF_VALUE * value, ASN1_INTEGER * * aint);

c_proto struct stack_st_CONF_VALUE * X509V3_get_section(X509V3_CTX * ctx, const char * section);

c_proto void X509V3_section_free(X509V3_CTX * ctx, struct stack_st_CONF_VALUE * section);

c_proto struct stack_st_CONF_VALUE * X509V3_parse_list(const char * line);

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

c_proto static int i2r_pci(X509V3_EXT_METHOD * method, PROXY_CERT_INFO_EXTENSION * ext, BIO * out, int indent);

c_proto static PROXY_CERT_INFO_EXTENSION * r2i_pci(X509V3_EXT_METHOD * method, X509V3_CTX * ctx, char * str);

c_global const X509V3_EXT_METHOD ossl_v3_pci = {
  663, 0, (PROXY_CERT_INFO_EXTENSION_it), 0, 0, 0, 0, 0,
  0, ((void *)0), ((void *)0), (X509V3_EXT_I2R)i2r_pci, (X509V3_EXT_R2I)r2i_pci, ((void *)0)
};

c_fn static int i2r_pci(X509V3_EXT_METHOD * method, PROXY_CERT_INFO_EXTENSION * pci, BIO * out, int indent) {
  BIO_printf(out, "%*sPath Length Constraint: ", indent, "");
  if (pci->pcPathLengthConstraint)
    i2a_ASN1_INTEGER(out, pci->pcPathLengthConstraint);
  else
    BIO_printf(out, "infinite");
  BIO_puts(out, "\x0a");
  BIO_printf(out, "%*sPolicy Language: ", indent, "");
  i2a_ASN1_OBJECT(out, pci->proxyPolicy->policyLanguage);
  if (pci->proxyPolicy->policy && pci->proxyPolicy->policy->data)
    BIO_printf(out, "\x0a%*sPolicy Text: %.*s", indent, "", pci->proxyPolicy->policy->length, pci->proxyPolicy->policy->data);
  return 1;
}

c_fn static int process_pci_value(CONF_VALUE * val, ASN1_OBJECT * * language, ASN1_INTEGER * * pathlen, ASN1_OCTET_STRING * * policy) {
  int free_policy = 0;
  if (strcmp(val->name, "language") == 0) {
    if (*language) {
      (ERR_new(), ERR_set_debug("crypto/x509/v3_pci.c", 102, __func__), ERR_set_error)((34), (155), ((void *)0));
      ERR_add_error_data(6, "section:", (val)->section, ",name:", (val)->name, ",value:", (val)->value);
      return 0;
    }
    if ((*language = OBJ_txt2obj(val->value, 0)) == ((void *)0)) {
      (ERR_new(), ERR_set_debug("crypto/x509/v3_pci.c", 107, __func__), ERR_set_error)((34), (110), ((void *)0));
      ERR_add_error_data(6, "section:", (val)->section, ",name:", (val)->name, ",value:", (val)->value);
      return 0;
    }
  } else
    if (strcmp(val->name, "pathlen") == 0) {
      if (*pathlen) {
        (ERR_new(), ERR_set_debug("crypto/x509/v3_pci.c", 114, __func__), ERR_set_error)((34), (157), ((void *)0));
        ERR_add_error_data(6, "section:", (val)->section, ",name:", (val)->name, ",value:", (val)->value);
        return 0;
      }
      if (!X509V3_get_value_int(val, pathlen)) {
        (ERR_new(), ERR_set_debug("crypto/x509/v3_pci.c", 119, __func__), ERR_set_error)((34), (156), ((void *)0));
        ERR_add_error_data(6, "section:", (val)->section, ",name:", (val)->name, ",value:", (val)->value);
        return 0;
      }
    } else
      if (strcmp(val->name, "policy") == 0) {
        char * valp = val->value;
        unsigned char * tmp_data = ((void *)0);
        long val_len;
        if (*policy == ((void *)0)) {
          *policy = ASN1_OCTET_STRING_new();
          if (*policy == ((void *)0)) {
            (ERR_new(), ERR_set_debug("crypto/x509/v3_pci.c", 131, __func__), ERR_set_error)((34), ((13 | (2 << 18L))), ((void *)0));
            ERR_add_error_data(6, "section:", (val)->section, ",name:", (val)->name, ",value:", (val)->value);
            return 0;
          }
          free_policy = 1;
        }
        if (((strncmp(valp, "hex:", (sizeof(("hex:"))) - 1) == 0) ? ((valp) += (sizeof(("hex:"))) - 1, 1) : 0)) {
          unsigned char * tmp_data2 = OPENSSL_hexstr2buf(valp, &val_len);
          if (!tmp_data2) {
            ERR_add_error_data(6, "section:", (val)->section, ",name:", (val)->name, ",value:", (val)->value);
            goto err;
          }
          tmp_data = CRYPTO_realloc((*policy)->data, (*policy)->length + val_len + 1, "crypto/x509/v3_pci.c", 146);
          if (tmp_data) {
            (*policy)->data = tmp_data;
            memcpy(&(*policy)->data[(*policy)->length], tmp_data2, val_len);
            (*policy)->length += val_len;
            (*policy)->data[(*policy)->length] = '\x00';
          } else {
            CRYPTO_free(tmp_data2, "crypto/x509/v3_pci.c", 154);
            CRYPTO_free((*policy)->data, "crypto/x509/v3_pci.c", 159);
            (*policy)->data = ((void *)0);
            (*policy)->length = 0;
            ERR_add_error_data(6, "section:", (val)->section, ",name:", (val)->name, ",value:", (val)->value);
            goto err;
          }
          CRYPTO_free(tmp_data2, "crypto/x509/v3_pci.c", 165);
        } else
          if (((strncmp(valp, "file:", (sizeof(("file:"))) - 1) == 0) ? ((valp) += (sizeof(("file:"))) - 1, 1) : 0)) {
            unsigned char buf[2048];
            int n;
            BIO * b = BIO_new_file(valp, "r");
            if (!b) {
              (ERR_new(), ERR_set_debug("crypto/x509/v3_pci.c", 178, __func__), ERR_set_error)((34), ((32 | (2 << 18L))), ((void *)0));
              ERR_add_error_data(6, "section:", (val)->section, ",name:", (val)->name, ",value:", (val)->value);
              goto err;
            }
            while ((n = BIO_read(b, buf, (sizeof((buf))))) > 0 || (n == 0 && BIO_test_flags(b, 8))) {
              if (!n)
                continue;
              tmp_data = CRYPTO_realloc((*policy)->data, (*policy)->length + n + 1, "crypto/x509/v3_pci.c", 188);
              if (!tmp_data) {
                CRYPTO_free((*policy)->data, "crypto/x509/v3_pci.c", 191);
                (*policy)->data = ((void *)0);
                (*policy)->length = 0;
                ERR_add_error_data(6, "section:", (val)->section, ",name:", (val)->name, ",value:", (val)->value);
                BIO_free_all(b);
                goto err;
              }
              (*policy)->data = tmp_data;
              memcpy(&(*policy)->data[(*policy)->length], buf, n);
              (*policy)->length += n;
              (*policy)->data[(*policy)->length] = '\x00';
            }
            BIO_free_all(b);
            if (n < 0) {
              (ERR_new(), ERR_set_debug("crypto/x509/v3_pci.c", 207, __func__), ERR_set_error)((34), ((32 | (2 << 18L))), ((void *)0));
              ERR_add_error_data(6, "section:", (val)->section, ",name:", (val)->name, ",value:", (val)->value);
              goto err;
            }
          } else
            if (((strncmp(valp, "text:", (sizeof(("text:"))) - 1) == 0) ? ((valp) += (sizeof(("text:"))) - 1, 1) : 0)) {
              val_len = (int)strlen(valp);
              tmp_data = CRYPTO_realloc((*policy)->data, (*policy)->length + val_len + 1, "crypto/x509/v3_pci.c", 214);
              if (tmp_data) {
                (*policy)->data = tmp_data;
                memcpy(&(*policy)->data[(*policy)->length], val->value + 5, val_len);
                (*policy)->length += val_len;
                (*policy)->data[(*policy)->length] = '\x00';
              } else {
                CRYPTO_free((*policy)->data, "crypto/x509/v3_pci.c", 226);
                (*policy)->data = ((void *)0);
                (*policy)->length = 0;
                ERR_add_error_data(6, "section:", (val)->section, ",name:", (val)->name, ",value:", (val)->value);
                goto err;
              }
            } else {
              (ERR_new(), ERR_set_debug("crypto/x509/v3_pci.c", 233, __func__), ERR_set_error)((34), (152), ((void *)0));
              ERR_add_error_data(6, "section:", (val)->section, ",name:", (val)->name, ",value:", (val)->value);
              goto err;
            }
        if (!tmp_data) {
          ERR_add_error_data(6, "section:", (val)->section, ",name:", (val)->name, ",value:", (val)->value);
          goto err;
        }
      }
  return 1;
  err:
  if (free_policy) {
    ASN1_OCTET_STRING_free(*policy);
    *policy = ((void *)0);
  }
  return 0;
}

c_fn static PROXY_CERT_INFO_EXTENSION * r2i_pci(X509V3_EXT_METHOD * method, X509V3_CTX * ctx, char * value) {
  PROXY_CERT_INFO_EXTENSION * pci = ((void *)0);
  struct stack_st_CONF_VALUE * vals;
  ASN1_OBJECT * language = ((void *)0);
  ASN1_INTEGER * pathlen = ((void *)0);
  ASN1_OCTET_STRING * policy = ((void *)0);
  int i;
  int j;
  vals = X509V3_parse_list(value);
  for (i = 0; i < OPENSSL_sk_num(ossl_check_const_CONF_VALUE_sk_type(vals)); i++) {
    CONF_VALUE * cnf = ((CONF_VALUE *)OPENSSL_sk_value(ossl_check_const_CONF_VALUE_sk_type(vals), (i)));
    if (!cnf->name || (*cnf->name != '@' && !cnf->value)) {
      (ERR_new(), ERR_set_debug("crypto/x509/v3_pci.c", 266, __func__), ERR_set_error)((34), (153), ((void *)0));
      ERR_add_error_data(6, "section:", (cnf)->section, ",name:", (cnf)->name, ",value:", (cnf)->value);
      goto err;
    }
    if (*cnf->name == '@') {
      struct stack_st_CONF_VALUE * sect;
      int success_p = 1;
      sect = X509V3_get_section(ctx, cnf->name + 1);
      if (!sect) {
        (ERR_new(), ERR_set_debug("crypto/x509/v3_pci.c", 276, __func__), ERR_set_error)((34), (135), ((void *)0));
        ERR_add_error_data(6, "section:", (cnf)->section, ",name:", (cnf)->name, ",value:", (cnf)->value);
        goto err;
      }
      for (j = 0; success_p && j < OPENSSL_sk_num(ossl_check_const_CONF_VALUE_sk_type(sect)); j++) {
        success_p = process_pci_value(((CONF_VALUE *)OPENSSL_sk_value(ossl_check_const_CONF_VALUE_sk_type(sect), (j))), &language, &pathlen, &policy);
      }
      X509V3_section_free(ctx, sect);
      if (!success_p)
        goto err;
    } else {
      if (!process_pci_value(cnf, &language, &pathlen, &policy)) {
        ERR_add_error_data(6, "section:", (cnf)->section, ",name:", (cnf)->name, ",value:", (cnf)->value);
        goto err;
      }
    }
  }
  if (!language) {
    (ERR_new(), ERR_set_debug("crypto/x509/v3_pci.c", 298, __func__), ERR_set_error)((34), (154), ((void *)0));
    goto err;
  }
  i = OBJ_obj2nid(language);
  if ((i == 667 || i == 665) && policy) {
    (ERR_new(), ERR_set_debug("crypto/x509/v3_pci.c", 304, __func__), ERR_set_error)((34), (159), ((void *)0));
    goto err;
  }
  pci = PROXY_CERT_INFO_EXTENSION_new();
  if (pci == ((void *)0)) {
    (ERR_new(), ERR_set_debug("crypto/x509/v3_pci.c", 310, __func__), ERR_set_error)((34), ((13 | (2 << 18L))), ((void *)0));
    goto err;
  }
  pci->proxyPolicy->policyLanguage = language;
  language = ((void *)0);
  pci->proxyPolicy->policy = policy;
  policy = ((void *)0);
  pci->pcPathLengthConstraint = pathlen;
  pathlen = ((void *)0);
  goto end;
  err:
  ASN1_OBJECT_free(language);
  ASN1_INTEGER_free(pathlen);
  pathlen = ((void *)0);
  ASN1_OCTET_STRING_free(policy);
  policy = ((void *)0);
  PROXY_CERT_INFO_EXTENSION_free(pci);
  pci = ((void *)0);
  end:
  OPENSSL_sk_pop_free(ossl_check_CONF_VALUE_sk_type(vals), ossl_check_CONF_VALUE_freefunc_type(X509V3_conf_free));
  return pci;
}

c_tu_end sourceTU

end OpenSSL.CryptoX509.V3Pci
