import C99.DSL

set_option maxRecDepth 2000000
set_option maxHeartbeats 0

namespace OpenSSL.CryptoAsn1.Asn1Gen

open C99

c_tu_begin sourceTU "crypto/asn1/asn1_gen.c"


c_typedef unsigned long size_t;

c_pp "extern unsigned long strtoul(const char *restrict, char **restrict, int) __attribute__((nothrow, nonnull(1)));"
c_proto extern unsigned long strtoul(const char * __nptr, char * * __endptr, int __base);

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

c_fwd struct conf_st;

c_typedef struct conf_st CONF;

c_fwd struct ossl_lib_ctx_st;

c_typedef struct ossl_lib_ctx_st OSSL_LIB_CTX;

c_proto unsigned char * OPENSSL_hexstr2buf(const char * str, long * buflen);

c_proto int OPENSSL_strncasecmp(const char * s1, const char * s2, size_t n);

c_pp "void * CRYPTO_malloc(size_t, const char *, int) __attribute__((malloc));"
c_proto void * CRYPTO_malloc(size_t num, const char * file, int line);

c_proto void CRYPTO_free(void * ptr, const char * file, int line);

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

c_fwd struct stack_st_ASN1_TYPE;

c_typedef void (*sk_ASN1_TYPE_freefunc)(ASN1_TYPE *);

c_typedef ASN1_TYPE * (*sk_ASN1_TYPE_copyfunc)(const ASN1_TYPE *);

c_fn static inline void sk_ASN1_TYPE_freefunc_thunk(OPENSSL_sk_freefunc freefunc_arg, void * ptr) {
  sk_ASN1_TYPE_freefunc freefunc = (sk_ASN1_TYPE_freefunc)freefunc_arg;
  freefunc((ASN1_TYPE *)ptr);
}

c_fn static inline void * sk_ASN1_TYPE_copyfunc_thunk(OPENSSL_sk_copyfunc copyfunc_arg, const void * ptr) {
  sk_ASN1_TYPE_copyfunc copyfunc = (sk_ASN1_TYPE_copyfunc)copyfunc_arg;
  return (void *)copyfunc((const ASN1_TYPE *)ptr);
}

c_fn static inline int sk_ASN1_TYPE_cmpfunc_thunk(int (*cmp)(const void *, const void *), const void * a, const void * b) {
  int (*realcmp)(const ASN1_TYPE *const *, const ASN1_TYPE *const *) = (int (*)(const ASN1_TYPE *const *, const ASN1_TYPE *const *))(cmp);
  const ASN1_TYPE *const * at = (const ASN1_TYPE *const *)a;
  const ASN1_TYPE *const * bt = (const ASN1_TYPE *const *)b;
  return realcmp(at, bt);
}

c_pp "__attribute__((unused))"
c_fn static inline ASN1_TYPE * ossl_check_ASN1_TYPE_type(ASN1_TYPE * ptr) {
  return ptr;
}

c_pp "__attribute__((unused))"
c_fn static inline OPENSSL_STACK * ossl_check_ASN1_TYPE_sk_type(struct stack_st_ASN1_TYPE * sk) {
  return (OPENSSL_STACK *)sk;
}

c_pp "__attribute__((unused))"
c_fn static inline OPENSSL_sk_freefunc ossl_check_ASN1_TYPE_freefunc_type(sk_ASN1_TYPE_freefunc fr) {
  return (OPENSSL_sk_freefunc)fr;
}

c_typedef struct stack_st_ASN1_TYPE ASN1_SEQUENCE_ANY;

c_proto extern int i2d_ASN1_SEQUENCE_ANY(const ASN1_SEQUENCE_ANY * a, unsigned char * * out);

c_proto extern int i2d_ASN1_SET_ANY(const ASN1_SEQUENCE_ANY * a, unsigned char * * out);

c_proto extern ASN1_TYPE * ASN1_TYPE_new(void);

c_proto extern void ASN1_TYPE_free(ASN1_TYPE * a);

c_proto extern ASN1_TYPE * d2i_ASN1_TYPE(ASN1_TYPE * * a, const unsigned char * * in, long len);

c_proto extern int i2d_ASN1_TYPE(const ASN1_TYPE * a, unsigned char * * out);

c_proto ASN1_STRING * ASN1_STRING_new(void);

c_proto ASN1_STRING * ASN1_STRING_type_new(int type);

c_proto int ASN1_BIT_STRING_set_bit(ASN1_BIT_STRING * a, int n, int value);

c_proto int ASN1_TIME_check(const ASN1_TIME * t);

c_proto unsigned long ASN1_tag2bit(int tag);

c_proto int ASN1_get_object(const unsigned char * * pp, long * plength, int * ptag, int * pclass, long omax);

c_proto void ASN1_put_object(unsigned char * * pp, int constructed, int length, int tag, int xclass);

c_proto int ASN1_object_size(int constructed, int length, int tag);

c_proto int ASN1_mbstring_copy(ASN1_STRING * * out, const unsigned char * in, int len, int inform, unsigned long mask);

c_proto ASN1_TYPE * ASN1_generate_v3(const char * str, X509V3_CTX * cnf);

c_pp "extern void * memcpy(void *restrict, const void *restrict, size_t) __attribute__((nothrow, nonnull(1, 2)));"
c_proto extern void * memcpy(void * __dest, const void * __src, size_t __n);

c_pp "extern int strncmp(const char *, const char *, size_t) __attribute__((nothrow, pure, nonnull(1, 2)));"
c_proto extern int strncmp(const char * __s1, const char * __s2, size_t __n);

c_pp "extern unsigned long strlen(const char *) __attribute__((nothrow, pure, nonnull(1)));"
c_proto extern unsigned long strlen(const char * __s);

c_proto ASN1_OBJECT * OBJ_txt2obj(const char * s, int no_name);

c_fwd struct X509_req_st;

c_typedef struct X509_req_st X509_REQ;

c_typedef struct {
  char * section;
  char * name;
  char * value;
} CONF_VALUE;

c_fwd struct stack_st_CONF_VALUE;

c_pp "__attribute__((unused))"
c_fn static inline const OPENSSL_STACK * ossl_check_const_CONF_VALUE_sk_type(const struct stack_st_CONF_VALUE * sk) {
  return (const OPENSSL_STACK *)sk;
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

c_proto int CONF_parse_list(const char * list, int sep, int nospc, int (*list_cb)(const char *, int, void *), void * arg);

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

c_proto int X509V3_get_value_bool(const CONF_VALUE * value, int * asn1_bool);

c_proto void X509V3_set_nconf(X509V3_CTX * ctx, CONF * conf);

c_proto struct stack_st_CONF_VALUE * X509V3_get_section(X509V3_CTX * ctx, const char * section);

c_proto void X509V3_section_free(X509V3_CTX * ctx, struct stack_st_CONF_VALUE * section);

c_proto ASN1_INTEGER * s2i_ASN1_INTEGER(X509V3_EXT_METHOD * meth, const char * value);

c_proto void ERR_new(void);

c_proto void ERR_set_debug(const char * file, int line, const char * func);

c_proto void ERR_set_error(int lib, int reason, const char * fmt, ...);

c_proto void ERR_add_error_data(int num, ...);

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

c_proto void ossl_asn1_bit_string_set_unused_bits(ASN1_STRING * str, unsigned int num);

c_proto int ossl_asn1_string_set1_string(ASN1_STRING * str, const char * c_string);

c_struct tag_name_st {
  const char * strnam;
  int len;
  int tag;
};

c_typedef struct {
  int exp_tag;
  int exp_class;
  int exp_constructed;
  int exp_pad;
  long exp_len;
} tag_exp_type;

c_typedef struct {
  int imp_tag;
  int imp_class;
  int utype;
  int format;
  const char * str;
  tag_exp_type exp_list[20];
  int exp_count;
} tag_exp_arg;

c_proto static ASN1_TYPE * generate_v3(const char * str, X509V3_CTX * cnf, int depth, int * perr);

c_proto static int bitstr_cb(const char * elem, int len, void * bitstr);

c_proto static int asn1_cb(const char * elem, int len, void * bitstr);

c_proto static int append_exp(tag_exp_arg * arg, int exp_tag, int exp_class, int exp_constructed, int exp_pad, int imp_ok);

c_proto static int parse_tagging(const char * vstart, int vlen, int * ptag, int * pclass);

c_proto static ASN1_TYPE * asn1_multi(int utype, const char * section, X509V3_CTX * cnf, int depth, int * perr);

c_proto static ASN1_TYPE * asn1_str2type(const char * str, int format, int utype);

c_proto static int asn1_str2tag(const char * tagstr, int len);

c_fn ASN1_TYPE * ASN1_generate_nconf(const char * str, CONF * nconf) {
  X509V3_CTX cnf;
  if (!nconf)
    return ASN1_generate_v3(str, ((void *)0));
  X509V3_set_nconf(&cnf, nconf);
  return ASN1_generate_v3(str, &cnf);
}

c_fn ASN1_TYPE * ASN1_generate_v3(const char * str, X509V3_CTX * cnf) {
  int err = 0;
  ASN1_TYPE * ret = generate_v3(str, cnf, 0, &err);
  if (err)
    (ERR_new(), ERR_set_debug("crypto/asn1/asn1_gen.c", 95, __func__), ERR_set_error)((13), (err), ((void *)0));
  return ret;
}

c_fn static ASN1_TYPE * generate_v3(const char * str, X509V3_CTX * cnf, int depth, int * perr) {
  ASN1_TYPE * ret;
  tag_exp_arg asn1_tags;
  tag_exp_type * etmp;
  int i;
  int len;
  unsigned char * orig_der = ((void *)0);
  unsigned char * new_der = ((void *)0);
  const unsigned char * cpy_start;
  unsigned char * p;
  const unsigned char * cp;
  int cpy_len;
  long hdr_len = 0;
  int hdr_constructed = 0;
  int hdr_tag;
  int hdr_class;
  int r;
  asn1_tags.imp_tag = -1;
  asn1_tags.imp_class = -1;
  asn1_tags.format = 1;
  asn1_tags.exp_count = 0;
  if (CONF_parse_list(str, ',', 1, asn1_cb, &asn1_tags) != 0) {
    *perr = 194;
    return ((void *)0);
  }
  if ((asn1_tags.utype == 16) || (asn1_tags.utype == 17)) {
    if (!cnf) {
      *perr = 192;
      return ((void *)0);
    }
    if (depth >= 50) {
      *perr = 181;
      return ((void *)0);
    }
    ret = asn1_multi(asn1_tags.utype, asn1_tags.str, cnf, depth, perr);
  } else {
    ret = asn1_str2type(asn1_tags.str, asn1_tags.format, asn1_tags.utype);
  }
  if (!ret)
    return ((void *)0);
  if ((asn1_tags.imp_tag == -1) && (asn1_tags.exp_count == 0))
    return ret;
  cpy_len = i2d_ASN1_TYPE(ret, &orig_der);
  ASN1_TYPE_free(ret);
  ret = ((void *)0);
  if (orig_der == ((void *)0))
    return ((void *)0);
  cpy_start = orig_der;
  if (asn1_tags.imp_tag != -1) {
    r = ASN1_get_object(&cpy_start, &hdr_len, &hdr_tag, &hdr_class, cpy_len);
    if (r & 128)
      goto err;
    cpy_len -= (int)(cpy_start - orig_der);
    if (r & 1) {
      hdr_constructed = 2;
      hdr_len = 0;
    } else {
      hdr_constructed = r & 32;
    }
    len = ASN1_object_size(0, hdr_len, asn1_tags.imp_tag);
    if (len == -1)
      goto err;
  } else {
    len = cpy_len;
  }
  for (i = 0, etmp = asn1_tags.exp_list + asn1_tags.exp_count - 1; i < asn1_tags.exp_count; i++, etmp.-) {
    len += etmp->exp_pad;
    etmp->exp_len = len;
    len = ASN1_object_size(0, len, etmp->exp_tag);
    if (len == -1)
      goto err;
  }
  new_der = CRYPTO_malloc(len, "crypto/asn1/asn1_gen.c", 205);
  if (new_der == ((void *)0))
    goto err;
  p = new_der;
  for (i = 0, etmp = asn1_tags.exp_list; i < asn1_tags.exp_count; i++, etmp++) {
    ASN1_put_object(&p, etmp->exp_constructed, etmp->exp_len, etmp->exp_tag, etmp->exp_class);
    if (etmp->exp_pad)
      *p++ = 0;
  }
  if (asn1_tags.imp_tag != -1) {
    if (asn1_tags.imp_class == 0 && (asn1_tags.imp_tag == 16 || asn1_tags.imp_tag == 17))
      hdr_constructed = 32;
    ASN1_put_object(&p, hdr_constructed, hdr_len, asn1_tags.imp_tag, asn1_tags.imp_class);
  }
  memcpy(p, cpy_start, cpy_len);
  cp = new_der;
  ret = d2i_ASN1_TYPE(((void *)0), &cp, len);
  err:
  CRYPTO_free(orig_der, "crypto/asn1/asn1_gen.c", 243);
  CRYPTO_free(new_der, "crypto/asn1/asn1_gen.c", 244);
  return ret;
}

c_fn static int asn1_cb(const char * elem, int len, void * bitstr) {
  tag_exp_arg * arg = bitstr;
  int i;
  int utype;
  int vlen = 0;
  const char * p;
  const char * vstart = ((void *)0);
  int tmp_tag;
  int tmp_class;
  if (elem == ((void *)0))
    return -1;
  for (i = 0, p = elem; i < len; p++, i++) {
    if (*p == ':') {
      vstart = p + 1;
      vlen = len - (int)(vstart - elem);
      len = (int)(p - elem);
      break;
    }
  }
  utype = asn1_str2tag(elem, len);
  if (utype == -1) {
    (ERR_new(), ERR_set_debug("crypto/asn1/asn1_gen.c", 275, __func__), ERR_set_error)(13, 194, "tag=%s", elem);
    return -1;
  }
  if (!(utype & 65536)) {
    arg->utype = utype;
    arg->str = vstart;
    if (!vstart && elem[len]) {
      (ERR_new(), ERR_set_debug("crypto/asn1/asn1_gen.c", 285, __func__), ERR_set_error)((13), (189), ((void *)0));
      return -1;
    }
    return 0;
  }
  switch (utype) {
  case (65536 | 1):
    if (arg->imp_tag != -1) {
      (ERR_new(), ERR_set_debug("crypto/asn1/asn1_gen.c", 296, __func__), ERR_set_error)((13), (181), ((void *)0));
      return -1;
    }
  if (!parse_tagging(vstart, vlen, &arg->imp_tag, &arg->imp_class))
    return -1;
  break;
  case (65536 | 2):
    if (!parse_tagging(vstart, vlen, &tmp_tag, &tmp_class))
      return -1;
  if (!append_exp(arg, tmp_tag, tmp_class, 1, 0, 0))
    return -1;
  break;
  case (65536 | 6):
    if (!append_exp(arg, 16, 0, 1, 0, 1))
      return -1;
  break;
  case (65536 | 7):
    if (!append_exp(arg, 17, 0, 1, 0, 1))
      return -1;
  break;
  case (65536 | 4):
    if (!append_exp(arg, 3, 0, 0, 1, 1))
      return -1;
  break;
  case (65536 | 5):
    if (!append_exp(arg, 4, 0, 0, 0, 1))
      return -1;
  break;
  case (65536 | 8):
    if (!vstart) {
      (ERR_new(), ERR_set_debug("crypto/asn1/asn1_gen.c", 333, __func__), ERR_set_error)((13), (160), ((void *)0));
      return -1;
    }
  if (strncmp(vstart, "ASCII", (sizeof(("ASCII"))) - 1) == 0)
    arg->format = 1;
  else
    if (strncmp(vstart, "UTF8", (sizeof(("UTF8"))) - 1) == 0)
      arg->format = 2;
    else
      if (strncmp(vstart, "HEX", (sizeof(("HEX"))) - 1) == 0)
        arg->format = 3;
      else
        if (strncmp(vstart, "BITLIST", (sizeof(("BITLIST"))) - 1) == 0)
          arg->format = 4;
        else {
          (ERR_new(), ERR_set_debug("crypto/asn1/asn1_gen.c", 345, __func__), ERR_set_error)((13), (160), ((void *)0));
          return -1;
        }
  break;
  }
  return 1;
}

c_fn static int parse_tagging(const char * vstart, int vlen, int * ptag, int * pclass) {
  long tag_num;
  char * eptr;
  if (!vstart)
    return 0;
  tag_num = strtoul(vstart, &eptr, 10);
  if (eptr && *eptr && (eptr > vstart + vlen))
    return 0;
  if (tag_num < 0) {
    (ERR_new(), ERR_set_debug("crypto/asn1/asn1_gen.c", 365, __func__), ERR_set_error)((13), (187), ((void *)0));
    return 0;
  }
  *ptag = tag_num;
  if (eptr)
    vlen -= (int)(eptr - vstart);
  else
    vlen = 0;
  if (vlen) {
    switch (*eptr) {
    case 'U':
      *pclass = 0;
    break;
    case 'A':
      *pclass = 64;
    break;
    case 'P':
      *pclass = 192;
    break;
    case 'C':
      *pclass = 128;
    break;
    default:
      (ERR_new(), ERR_set_debug("crypto/asn1/asn1_gen.c", 394, __func__), ERR_set_error)(13, 186, "Char=%c", *eptr);
    return 0;
    }
  } else
    *pclass = 128;
  return 1;
}

c_fn static ASN1_TYPE * asn1_multi(int utype, const char * section, X509V3_CTX * cnf, int depth, int * perr) {
  ASN1_TYPE * ret = ((void *)0);
  struct stack_st_ASN1_TYPE * sk = ((void *)0);
  struct stack_st_CONF_VALUE * sect = ((void *)0);
  unsigned char * der = ((void *)0);
  int derlen;
  int i;
  sk = ((struct stack_st_ASN1_TYPE *)OPENSSL_sk_set_thunks(OPENSSL_sk_set_copy_thunks(OPENSSL_sk_set_cmp_thunks(OPENSSL_sk_new_null(), sk_ASN1_TYPE_cmpfunc_thunk), sk_ASN1_TYPE_copyfunc_thunk), sk_ASN1_TYPE_freefunc_thunk));
  if (!sk)
    goto bad;
  if (section) {
    if (!cnf)
      goto bad;
    sect = X509V3_get_section(cnf, (char *)section);
    if (!sect)
      goto bad;
    for (i = 0; i < OPENSSL_sk_num(ossl_check_const_CONF_VALUE_sk_type(sect)); i++) {
      ASN1_TYPE * typ = generate_v3(((CONF_VALUE *)OPENSSL_sk_value(ossl_check_const_CONF_VALUE_sk_type(sect), (i)))->value, cnf, depth + 1, perr);
      if (!typ)
        goto bad;
      if (!OPENSSL_sk_push(ossl_check_ASN1_TYPE_sk_type(sk), ossl_check_ASN1_TYPE_type(typ))) {
        ASN1_TYPE_free(typ);
        goto bad;
      }
    }
  }
  if (utype == 17)
    derlen = i2d_ASN1_SET_ANY(sk, &der);
  else
    derlen = i2d_ASN1_SEQUENCE_ANY(sk, &der);
  if (derlen < 0)
    goto bad;
  if ((ret = ASN1_TYPE_new()) == ((void *)0))
    goto bad;
  if ((ret->value.asn1_string = ASN1_STRING_type_new(utype)) == ((void *)0)) {
    ASN1_TYPE_free(ret);
    ret = ((void *)0);
    goto bad;
  }
  ret->type = utype;
  ret->value.asn1_string->data = der;
  ret->value.asn1_string->length = derlen;
  der = ((void *)0);
  bad:
  CRYPTO_free(der, "crypto/asn1/asn1_gen.c", 464);
  OPENSSL_sk_pop_free(ossl_check_ASN1_TYPE_sk_type(sk), ossl_check_ASN1_TYPE_freefunc_type(ASN1_TYPE_free));
  X509V3_section_free(cnf, sect);
  return ret;
}

c_fn static int append_exp(tag_exp_arg * arg, int exp_tag, int exp_class, int exp_constructed, int exp_pad, int imp_ok) {
  tag_exp_type * exp_tmp;
  if ((arg->imp_tag != -1) && !imp_ok) {
    (ERR_new(), ERR_set_debug("crypto/asn1/asn1_gen.c", 478, __func__), ERR_set_error)((13), (179), ((void *)0));
    return 0;
  }
  if (arg->exp_count == 20) {
    (ERR_new(), ERR_set_debug("crypto/asn1/asn1_gen.c", 483, __func__), ERR_set_error)((13), (174), ((void *)0));
    return 0;
  }
  exp_tmp = &arg->exp_list[arg->exp_count++];
  if (arg->imp_tag != -1) {
    exp_tmp->exp_tag = arg->imp_tag;
    exp_tmp->exp_class = arg->imp_class;
    arg->imp_tag = -1;
    arg->imp_class = -1;
  } else {
    exp_tmp->exp_tag = exp_tag;
    exp_tmp->exp_class = exp_class;
  }
  exp_tmp->exp_constructed = exp_constructed;
  exp_tmp->exp_pad = exp_pad;
  return 1;
}

c_fn static int asn1_str2tag(const char * tagstr, int len) {
  unsigned int i;
  const struct tag_name_st * tntmp;
  static const struct tag_name_st tnst[49] = {
    { "BOOL", (sizeof(("BOOL"))) - 1, 1 }, { "BOOLEAN", (sizeof(("BOOLEAN"))) - 1, 1 }, { "NULL", (sizeof(("NULL"))) - 1, 5 }, { "INT", (sizeof(("INT"))) - 1, 2 }, { "INTEGER", (sizeof(("INTEGER"))) - 1, 2 }, { "ENUM", (sizeof(("ENUM"))) - 1, 10 }, { "ENUMERATED", (sizeof(("ENUMERATED"))) - 1, 10 }, { "OID", (sizeof(("OID"))) - 1, 6 },
    { "OBJECT", (sizeof(("OBJECT"))) - 1, 6 }, { "UTCTIME", (sizeof(("UTCTIME"))) - 1, 23 }, { "UTC", (sizeof(("UTC"))) - 1, 23 }, { "GENERALIZEDTIME", (sizeof(("GENERALIZEDTIME"))) - 1, 24 }, { "GENTIME", (sizeof(("GENTIME"))) - 1, 24 }, { "OCT", (sizeof(("OCT"))) - 1, 4 }, { "OCTETSTRING", (sizeof(("OCTETSTRING"))) - 1, 4 }, { "BITSTR", (sizeof(("BITSTR"))) - 1, 3 },
    { "BITSTRING", (sizeof(("BITSTRING"))) - 1, 3 }, { "UNIVERSALSTRING", (sizeof(("UNIVERSALSTRING"))) - 1, 28 }, { "UNIV", (sizeof(("UNIV"))) - 1, 28 }, { "IA5", (sizeof(("IA5"))) - 1, 22 }, { "IA5STRING", (sizeof(("IA5STRING"))) - 1, 22 }, { "UTF8", (sizeof(("UTF8"))) - 1, 12 }, { "UTF8String", (sizeof(("UTF8String"))) - 1, 12 }, { "BMP", (sizeof(("BMP"))) - 1, 30 },
    { "BMPSTRING", (sizeof(("BMPSTRING"))) - 1, 30 }, { "VISIBLESTRING", (sizeof(("VISIBLESTRING"))) - 1, 26 }, { "VISIBLE", (sizeof(("VISIBLE"))) - 1, 26 }, { "PRINTABLESTRING", (sizeof(("PRINTABLESTRING"))) - 1, 19 }, { "PRINTABLE", (sizeof(("PRINTABLE"))) - 1, 19 }, { "T61", (sizeof(("T61"))) - 1, 20 }, { "T61STRING", (sizeof(("T61STRING"))) - 1, 20 }, { "TELETEXSTRING", (sizeof(("TELETEXSTRING"))) - 1, 20 },
    { "GeneralString", (sizeof(("GeneralString"))) - 1, 27 }, { "GENSTR", (sizeof(("GENSTR"))) - 1, 27 }, { "NUMERIC", (sizeof(("NUMERIC"))) - 1, 18 }, { "NUMERICSTRING", (sizeof(("NUMERICSTRING"))) - 1, 18 }, { "SEQUENCE", (sizeof(("SEQUENCE"))) - 1, 16 }, { "SEQ", (sizeof(("SEQ"))) - 1, 16 }, { "SET", (sizeof(("SET"))) - 1, 17 }, { "EXP", (sizeof(("EXP"))) - 1, (65536 | 2) },
    { "EXPLICIT", (sizeof(("EXPLICIT"))) - 1, (65536 | 2) }, { "IMP", (sizeof(("IMP"))) - 1, (65536 | 1) }, { "IMPLICIT", (sizeof(("IMPLICIT"))) - 1, (65536 | 1) }, { "OCTWRAP", (sizeof(("OCTWRAP"))) - 1, (65536 | 5) }, { "SEQWRAP", (sizeof(("SEQWRAP"))) - 1, (65536 | 6) }, { "SETWRAP", (sizeof(("SETWRAP"))) - 1, (65536 | 7) }, { "BITWRAP", (sizeof(("BITWRAP"))) - 1, (65536 | 4) }, { "FORM", (sizeof(("FORM"))) - 1, (65536 | 8) },
    { "FORMAT", (sizeof(("FORMAT"))) - 1, (65536 | 8) }
  };
  if (len == -1)
    len = (int)strlen(tagstr);
  tntmp = tnst;
  for (i = 0; i < ((sizeof((tnst))) / (sizeof(((tnst)[0])))); i++, tntmp++) {
    if ((len == tntmp->len) && (OPENSSL_strncasecmp(tntmp->strnam, tagstr, len) == 0))
      return tntmp->tag;
  }
  return -1;
}

c_fn static ASN1_TYPE * asn1_str2type(const char * str, int format, int utype) {
  ASN1_TYPE * atmp = ((void *)0);
  CONF_VALUE vtmp;
  unsigned char * rdata;
  long rdlen;
  int no_unused = 1;
  if ((atmp = ASN1_TYPE_new()) == ((void *)0)) {
    (ERR_new(), ERR_set_debug("crypto/asn1/asn1_gen.c", 595, __func__), ERR_set_error)((13), ((13 | (2 << 18L))), ((void *)0));
    return ((void *)0);
  }
  if (!str)
    str = "";
  switch (utype) {
  case 5:
    if (str && *str) {
      (ERR_new(), ERR_set_debug("crypto/asn1/asn1_gen.c", 606, __func__), ERR_set_error)((13), (182), ((void *)0));
      goto bad_form;
    }
  break;
  case 1:
    if (format != 1) {
      (ERR_new(), ERR_set_debug("crypto/asn1/asn1_gen.c", 613, __func__), ERR_set_error)((13), (190), ((void *)0));
      goto bad_form;
    }
  vtmp.name = ((void *)0);
  vtmp.section = ((void *)0);
  vtmp.value = (char *)str;
  if (!X509V3_get_value_bool(&vtmp, &atmp->value.boolean)) {
    (ERR_new(), ERR_set_debug("crypto/asn1/asn1_gen.c", 620, __func__), ERR_set_error)((13), (176), ((void *)0));
    goto bad_str;
  }
  break;
  case 2:
  case 10:
    if (format != 1) {
      (ERR_new(), ERR_set_debug("crypto/asn1/asn1_gen.c", 628, __func__), ERR_set_error)((13), (185), ((void *)0));
      goto bad_form;
    }
  if ((atmp->value.integer = s2i_ASN1_INTEGER(((void *)0), str)) == ((void *)0)) {
    (ERR_new(), ERR_set_debug("crypto/asn1/asn1_gen.c", 634, __func__), ERR_set_error)((13), (180), ((void *)0));
    goto bad_str;
  }
  break;
  case 6:
    if (format != 1) {
      (ERR_new(), ERR_set_debug("crypto/asn1/asn1_gen.c", 641, __func__), ERR_set_error)((13), (191), ((void *)0));
      goto bad_form;
    }
  if ((atmp->value.object = OBJ_txt2obj(str, 0)) == ((void *)0)) {
    (ERR_new(), ERR_set_debug("crypto/asn1/asn1_gen.c", 645, __func__), ERR_set_error)((13), (183), ((void *)0));
    goto bad_str;
  }
  break;
  case 23:
  case 24:
    if (format != 1) {
      (ERR_new(), ERR_set_debug("crypto/asn1/asn1_gen.c", 653, __func__), ERR_set_error)((13), (193), ((void *)0));
      goto bad_form;
    }
  if ((atmp->value.asn1_string = ASN1_STRING_new()) == ((void *)0)) {
    (ERR_new(), ERR_set_debug("crypto/asn1/asn1_gen.c", 657, __func__), ERR_set_error)((13), ((13 | (2 << 18L))), ((void *)0));
    goto bad_str;
  }
  if (!ossl_asn1_string_set1_string(atmp->value.asn1_string, str)) {
    (ERR_new(), ERR_set_debug("crypto/asn1/asn1_gen.c", 661, __func__), ERR_set_error)((13), ((13 | (2 << 18L))), ((void *)0));
    goto bad_str;
  }
  atmp->value.asn1_string->type = utype;
  if (!ASN1_TIME_check(atmp->value.asn1_string)) {
    (ERR_new(), ERR_set_debug("crypto/asn1/asn1_gen.c", 666, __func__), ERR_set_error)((13), (184), ((void *)0));
    goto bad_str;
  }
  break;
  case 30:
  case 19:
  case 22:
  case 20:
  case 12:
  case 26:
  case 28:
  case 27:
  case 18:
    if (format == 1)
      format = (4096 | 1);
    else
      if (format == 2)
        format = (4096);
      else {
        (ERR_new(), ERR_set_debug("crypto/asn1/asn1_gen.c", 686, __func__), ERR_set_error)((13), (177), ((void *)0));
        goto bad_form;
      }
  if (ASN1_mbstring_copy(&atmp->value.asn1_string, (unsigned char *)str, -1, format, ASN1_tag2bit(utype)) <= 0) {
    (ERR_new(), ERR_set_debug("crypto/asn1/asn1_gen.c", 693, __func__), ERR_set_error)((13), ((13 | (2 << 18L))), ((void *)0));
    goto bad_str;
  }
  break;
  case 3:
  case 4:
    if ((atmp->value.asn1_string = ASN1_STRING_new()) == ((void *)0)) {
      (ERR_new(), ERR_set_debug("crypto/asn1/asn1_gen.c", 702, __func__), ERR_set_error)((13), ((13 | (2 << 18L))), ((void *)0));
      goto bad_form;
    }
  if (format == 3) {
    if ((rdata = OPENSSL_hexstr2buf(str, &rdlen)) == ((void *)0)) {
      (ERR_new(), ERR_set_debug("crypto/asn1/asn1_gen.c", 708, __func__), ERR_set_error)((13), (178), ((void *)0));
      goto bad_str;
    }
    atmp->value.asn1_string->data = rdata;
    atmp->value.asn1_string->length = rdlen;
    atmp->value.asn1_string->type = utype;
  } else
    if (format == 1) {
      if (!ossl_asn1_string_set1_string(atmp->value.asn1_string, str)) {
        (ERR_new(), ERR_set_debug("crypto/asn1/asn1_gen.c", 716, __func__), ERR_set_error)((13), ((13 | (2 << 18L))), ((void *)0));
        goto bad_str;
      }
    } else
      if ((format == 4) && (utype == 3)) {
        if (!CONF_parse_list(str, ',', 1, bitstr_cb, atmp->value.bit_string)) {
          (ERR_new(), ERR_set_debug("crypto/asn1/asn1_gen.c", 722, __func__), ERR_set_error)((13), (188), ((void *)0));
          goto bad_str;
        }
        no_unused = 0;
      } else {
        (ERR_new(), ERR_set_debug("crypto/asn1/asn1_gen.c", 728, __func__), ERR_set_error)((13), (175), ((void *)0));
        goto bad_form;
      }
  if ((utype == 3) && no_unused)
    ossl_asn1_bit_string_set_unused_bits(atmp->value.asn1_string, 0);
  break;
  default:
    (ERR_new(), ERR_set_debug("crypto/asn1/asn1_gen.c", 738, __func__), ERR_set_error)((13), (196), ((void *)0));
  goto bad_str;
  }
  atmp->type = utype;
  return atmp;
  bad_str:
  ERR_add_error_data(2, "string=", str);
  bad_form:
  ASN1_TYPE_free(atmp);
  return ((void *)0);
}

c_fn static int bitstr_cb(const char * elem, int len, void * bitstr) {
  long bitnum;
  char * eptr;
  if (!elem)
    return 0;
  bitnum = strtoul(elem, &eptr, 10);
  if (eptr && *eptr && (eptr != elem + len))
    return 0;
  if (bitnum < 0) {
    (ERR_new(), ERR_set_debug("crypto/asn1/asn1_gen.c", 763, __func__), ERR_set_error)((13), (187), ((void *)0));
    return 0;
  }
  if (!ASN1_BIT_STRING_set_bit(bitstr, bitnum, 1)) {
    (ERR_new(), ERR_set_debug("crypto/asn1/asn1_gen.c", 767, __func__), ERR_set_error)((13), ((13 | (2 << 18L))), ((void *)0));
    return 0;
  }
  return 1;
}

c_fn static int mask_cb(const char * elem, int len, void * arg) {
  unsigned long * pmask = arg;
  unsigned long tmpmask;
  int tag;
  if (elem == ((void *)0))
    return 0;
  if (len == 3 && (strncmp(elem, "DIR", (sizeof(("DIR"))) - 1) == 0)) {
    *pmask |= 2 | 4 | 2048 | 256 | 8192;
    return 1;
  }
  tag = asn1_str2tag(elem, len);
  if (!tag || (tag & 65536))
    return 0;
  tmpmask = ASN1_tag2bit(tag);
  if (!tmpmask)
    return 0;
  *pmask |= tmpmask;
  return 1;
}

c_fn int ASN1_str2mask(const char * str, unsigned long * pmask) {
  *pmask = 0;
  return CONF_parse_list(str, '|', 1, mask_cb, pmask);
}

c_tu_end sourceTU

end OpenSSL.CryptoAsn1.Asn1Gen
