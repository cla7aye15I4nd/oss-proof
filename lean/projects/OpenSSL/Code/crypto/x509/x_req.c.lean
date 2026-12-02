import C99.DSL

set_option maxRecDepth 2000000
set_option maxHeartbeats 0

namespace OpenSSL.CryptoX509.XReq

open C99

c_tu_begin sourceTU "crypto/x509/x_req.c"


c_typedef unsigned long size_t;

c_typedef unsigned long __uint64_t;

c_typedef __uint64_t uint64_t;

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

c_fwd struct buf_mem_st;

c_typedef struct buf_mem_st BUF_MEM;

c_fwd struct evp_pkey_st;

c_typedef struct evp_pkey_st EVP_PKEY;

c_fwd struct X509_algor_st;

c_typedef struct X509_algor_st X509_ALGOR;

c_fwd struct X509_name_st;

c_typedef struct X509_name_st X509_NAME;

c_fwd struct X509_pubkey_st;

c_typedef struct X509_pubkey_st X509_PUBKEY;

c_fwd struct ossl_lib_ctx_st;

c_typedef struct ossl_lib_ctx_st OSSL_LIB_CTX;

c_typedef void CRYPTO_RWLOCK;

c_struct buf_mem_st {
  size_t length;
  char * data;
  size_t max;
  unsigned long flags;
};

c_struct ASN1_ENCODING_st {
  unsigned char * enc;
  long len;
  int modified;
};

c_typedef struct ASN1_ENCODING_st ASN1_ENCODING;

c_fwd struct ASN1_TEMPLATE_st;

c_typedef struct ASN1_TEMPLATE_st ASN1_TEMPLATE;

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

c_proto extern const ASN1_ITEM * ASN1_BIT_STRING_it(void);

c_proto extern const ASN1_ITEM * ASN1_INTEGER_it(void);

c_proto extern void ASN1_OCTET_STRING_free(ASN1_OCTET_STRING * a);

c_proto void * ASN1_item_dup(const ASN1_ITEM * it, const void * x);

c_proto ASN1_VALUE * ASN1_item_new(const ASN1_ITEM * it);

c_proto ASN1_VALUE * ASN1_item_new_ex(const ASN1_ITEM * it, OSSL_LIB_CTX * libctx, const char * propq);

c_proto void ASN1_item_free(ASN1_VALUE * val, const ASN1_ITEM * it);

c_proto ASN1_VALUE * ASN1_item_d2i(ASN1_VALUE * * val, const unsigned char * * in, long len, const ASN1_ITEM * it);

c_proto int ASN1_item_i2d(const ASN1_VALUE * val, unsigned char * * out, const ASN1_ITEM * it);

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

c_proto EVP_PKEY * EVP_PKEY_dup(EVP_PKEY * pkey);

c_proto void EVP_PKEY_free(EVP_PKEY * pkey);

c_struct X509_algor_st {
  ASN1_OBJECT * algorithm;
  ASN1_TYPE * parameter;
};

c_fwd struct stack_st_X509_NAME_ENTRY;

c_fwd struct x509_attributes_st;

c_typedef struct x509_attributes_st X509_ATTRIBUTE;

c_fwd struct stack_st_X509_ATTRIBUTE;

c_typedef void (*sk_X509_ATTRIBUTE_freefunc)(X509_ATTRIBUTE *);

c_typedef X509_ATTRIBUTE * (*sk_X509_ATTRIBUTE_copyfunc)(const X509_ATTRIBUTE *);

c_fn static inline void sk_X509_ATTRIBUTE_freefunc_thunk(OPENSSL_sk_freefunc freefunc_arg, void * ptr) {
  sk_X509_ATTRIBUTE_freefunc freefunc = (sk_X509_ATTRIBUTE_freefunc)freefunc_arg;
  freefunc((X509_ATTRIBUTE *)ptr);
}

c_fn static inline void * sk_X509_ATTRIBUTE_copyfunc_thunk(OPENSSL_sk_copyfunc copyfunc_arg, const void * ptr) {
  sk_X509_ATTRIBUTE_copyfunc copyfunc = (sk_X509_ATTRIBUTE_copyfunc)copyfunc_arg;
  return (void *)copyfunc((const X509_ATTRIBUTE *)ptr);
}

c_fn static inline int sk_X509_ATTRIBUTE_cmpfunc_thunk(int (*cmp)(const void *, const void *), const void * a, const void * b) {
  int (*realcmp)(const X509_ATTRIBUTE *const *, const X509_ATTRIBUTE *const *) = (int (*)(const X509_ATTRIBUTE *const *, const X509_ATTRIBUTE *const *))(cmp);
  const X509_ATTRIBUTE *const * at = (const X509_ATTRIBUTE *const *)a;
  const X509_ATTRIBUTE *const * bt = (const X509_ATTRIBUTE *const *)b;
  return realcmp(at, bt);
}

c_fwd struct X509_req_info_st;

c_typedef struct X509_req_info_st X509_REQ_INFO;

c_fwd struct X509_req_st;

c_typedef struct X509_req_st X509_REQ;

c_proto extern const ASN1_ITEM * X509_ALGOR_it(void);

c_proto extern const ASN1_ITEM * X509_PUBKEY_it(void);

c_proto int X509_PUBKEY_set(X509_PUBKEY * * x, EVP_PKEY * pkey);

c_proto EVP_PKEY * X509_PUBKEY_get0(const X509_PUBKEY * key);

c_proto extern const ASN1_ITEM * X509_REQ_INFO_it(void);

c_proto extern const ASN1_ITEM * X509_REQ_it(void);

c_proto extern const ASN1_ITEM * X509_ATTRIBUTE_it(void);

c_proto extern const ASN1_ITEM * X509_NAME_it(void);

c_typedef struct {
  _Atomic(int) val;
} CRYPTO_REF_COUNT;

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

c_struct X509_name_st {
  struct stack_st_X509_NAME_ENTRY * entries;
  int modified;
  BUF_MEM * bytes;
  unsigned char * canon_enc;
  int canon_enclen;
  uint64_t canon_hash;
};

c_struct X509_req_info_st {
  ASN1_ENCODING enc;
  ASN1_INTEGER * version;
  X509_NAME * subject;
  X509_PUBKEY * pubkey;
  struct stack_st_X509_ATTRIBUTE * attributes;
};

c_struct X509_req_st {
  X509_REQ_INFO req_info;
  X509_ALGOR sig_alg;
  ASN1_BIT_STRING * signature;
  CRYPTO_REF_COUNT references;
  CRYPTO_RWLOCK * lock;
  ASN1_OCTET_STRING * distinguishing_id;
};

c_proto void ossl_x509_req_get0_libctx(const X509_REQ * x, OSSL_LIB_CTX * * libctx, const char * * propq);

c_proto int ossl_x509_PUBKEY_get0_libctx(OSSL_LIB_CTX * * plibctx, const char * * ppropq, const X509_PUBKEY * key);

c_fn static int rinf_cb(int operation, ASN1_VALUE * * pval, const ASN1_ITEM * it, void * exarg) {
  X509_REQ_INFO * rinf = (X509_REQ_INFO *)*pval;
  if (operation == 1) {
    rinf->attributes = ((struct stack_st_X509_ATTRIBUTE *)OPENSSL_sk_set_thunks(OPENSSL_sk_set_copy_thunks(OPENSSL_sk_set_cmp_thunks(OPENSSL_sk_new_null(), sk_X509_ATTRIBUTE_cmpfunc_thunk), sk_X509_ATTRIBUTE_copyfunc_thunk), sk_X509_ATTRIBUTE_freefunc_thunk));
    if (!rinf->attributes)
      return 0;
  }
  return 1;
}

c_fn static int req_cb(int operation, ASN1_VALUE * * pval, const ASN1_ITEM * it, void * exarg) {
  X509_REQ * ret = (X509_REQ *)*pval;
  switch (operation) {
  case 4:
    ASN1_OCTET_STRING_free(ret->distinguishing_id);
  case 1:
    ret->distinguishing_id = ((void *)0);
  break;
  case 3:
    ASN1_OCTET_STRING_free(ret->distinguishing_id);
  break;
  case 15:
    {
      X509_REQ * old = exarg;
      if (old->req_info.pubkey != ((void *)0)) {
        EVP_PKEY * pkey = X509_PUBKEY_get0(old->req_info.pubkey);
        if (pkey != ((void *)0)) {
          pkey = EVP_PKEY_dup(pkey);
          if (pkey == ((void *)0)) {
            (ERR_new(), ERR_set_debug("crypto/x509/x_req.c", 73, __func__), ERR_set_error)((11), ((6 | (2 << 18L))), ((void *)0));
            return 0;
          }
          if (!X509_PUBKEY_set(&ret->req_info.pubkey, pkey)) {
            EVP_PKEY_free(pkey);
            (ERR_new(), ERR_set_debug("crypto/x509/x_req.c", 78, __func__), ERR_set_error)((11), ((259 | ((1 << 18L) | (2 << 18L)))), ((void *)0));
            return 0;
          }
          EVP_PKEY_free(pkey);
        }
      }
    }
  break;
  case 16:
    ossl_x509_req_get0_libctx(ret, exarg, ((void *)0));
  break;
  case 17:
    ossl_x509_req_get0_libctx(ret, ((void *)0), exarg);
  break;
  }
  return 1;
}

c_global static const ASN1_AUX X509_REQ_INFO_aux = { ((void *)0), 2, 0, 0, rinf_cb, __builtin_offsetof(X509_REQ_INFO, enc), ((void *)0) };

c_global static const ASN1_TEMPLATE X509_REQ_INFO_seq_tt[4] = { { (0), (0), __builtin_offsetof(X509_REQ_INFO, version), "version", (ASN1_INTEGER_it) }, { (0), (0), __builtin_offsetof(X509_REQ_INFO, subject), "subject", (X509_NAME_it) }, { (0), (0), __builtin_offsetof(X509_REQ_INFO, pubkey), "pubkey", (X509_PUBKEY_it) }, { (((1 << 3) | (2 << 6)) | ((1 << 1) | (1))), (0), __builtin_offsetof(X509_REQ_INFO, attributes), "attributes", (X509_ATTRIBUTE_it) } };

c_fn const ASN1_ITEM * X509_REQ_INFO_it(void) {
  static const ASN1_ITEM local_it = { 1, 16, X509_REQ_INFO_seq_tt, (sizeof((X509_REQ_INFO_seq_tt))) / (sizeof(ASN1_TEMPLATE)), &X509_REQ_INFO_aux, (sizeof(X509_REQ_INFO)), "X509_REQ_INFO" };
  return &local_it;
}

c_fn X509_REQ_INFO * d2i_X509_REQ_INFO(X509_REQ_INFO * * a, const unsigned char * * in, long len) {
  return (X509_REQ_INFO *)ASN1_item_d2i((ASN1_VALUE * *)a, in, len, (X509_REQ_INFO_it()));
}

c_fn int i2d_X509_REQ_INFO(const X509_REQ_INFO * a, unsigned char * * out) {
  return ASN1_item_i2d((const ASN1_VALUE *)a, out, (X509_REQ_INFO_it()));
}

c_fn X509_REQ_INFO * X509_REQ_INFO_new(void) {
  return (X509_REQ_INFO *)ASN1_item_new((X509_REQ_INFO_it()));
}

c_fn void X509_REQ_INFO_free(X509_REQ_INFO * a) {
  ASN1_item_free((ASN1_VALUE *)a, (X509_REQ_INFO_it()));
}

c_global static const ASN1_AUX X509_REQ_aux = { ((void *)0), 1, __builtin_offsetof(X509_REQ, references), __builtin_offsetof(X509_REQ, lock), req_cb, 0, ((void *)0) };

c_global static const ASN1_TEMPLATE X509_REQ_seq_tt[3] = { { ((1 << 12)), (0), __builtin_offsetof(X509_REQ, req_info), "req_info", (X509_REQ_INFO_it) }, { ((1 << 12)), (0), __builtin_offsetof(X509_REQ, sig_alg), "sig_alg", (X509_ALGOR_it) }, { (0), (0), __builtin_offsetof(X509_REQ, signature), "signature", (ASN1_BIT_STRING_it) } };

c_fn const ASN1_ITEM * X509_REQ_it(void) {
  static const ASN1_ITEM local_it = { 1, 16, X509_REQ_seq_tt, (sizeof((X509_REQ_seq_tt))) / (sizeof(ASN1_TEMPLATE)), &X509_REQ_aux, (sizeof(X509_REQ)), "X509_REQ" };
  return &local_it;
}

c_fn X509_REQ * d2i_X509_REQ(X509_REQ * * a, const unsigned char * * in, long len) {
  return (X509_REQ *)ASN1_item_d2i((ASN1_VALUE * *)a, in, len, (X509_REQ_it()));
}

c_fn int i2d_X509_REQ(const X509_REQ * a, unsigned char * * out) {
  return ASN1_item_i2d((const ASN1_VALUE *)a, out, (X509_REQ_it()));
}

c_fn X509_REQ * X509_REQ_new(void) {
  return (X509_REQ *)ASN1_item_new((X509_REQ_it()));
}

c_fn void X509_REQ_free(X509_REQ * a) {
  ASN1_item_free((ASN1_VALUE *)a, (X509_REQ_it()));
}

c_fn X509_REQ * X509_REQ_dup(const X509_REQ * x) {
  return ASN1_item_dup((X509_REQ_it()), x);
}

c_fn void X509_REQ_set0_distinguishing_id(X509_REQ * x, ASN1_OCTET_STRING * d_id) {
  ASN1_OCTET_STRING_free(x->distinguishing_id);
  x->distinguishing_id = d_id;
}

c_fn ASN1_OCTET_STRING * X509_REQ_get0_distinguishing_id(X509_REQ * x) {
  return x->distinguishing_id;
}

c_fn void ossl_x509_req_get0_libctx(const X509_REQ * x, OSSL_LIB_CTX * * libctx, const char * * propq) {
  if (libctx != ((void *)0))
    *libctx = ((void *)0);
  if (propq != ((void *)0))
    *propq = ((void *)0);
  if (x->req_info.pubkey != ((void *)0))
    (void)ossl_x509_PUBKEY_get0_libctx(libctx, propq, x->req_info.pubkey);
}

c_fn X509_REQ * X509_REQ_new_ex(OSSL_LIB_CTX * libctx, const char * propq) {
  return (X509_REQ *)ASN1_item_new_ex((X509_REQ_it()), libctx, propq);
}

c_tu_end sourceTU

end OpenSSL.CryptoX509.XReq
