import C99.DSL

set_option maxRecDepth 2000000
set_option maxHeartbeats 0

namespace OpenSSL.CryptoPem.PemInfo

open C99

c_tu_begin sourceTU "crypto/pem/pem_info.c"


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

c_pp "extern int strcmp(const char *, const char *) __attribute__((nothrow, pure, nonnull(1, 2)));"
c_proto extern int strcmp(const char * __s1, const char * __s2);

c_pp "extern char * strstr(const char *, const char *) __attribute__((nothrow, pure, nonnull(1, 2)));"
c_proto extern char * strstr(const char * __haystack, const char * __needle);

c_pp "extern unsigned long strlen(const char *) __attribute__((nothrow, pure, nonnull(1)));"
c_proto extern unsigned long strlen(const char * __s);

c_fwd struct stack_st;

c_typedef struct stack_st OPENSSL_STACK;

c_typedef void (*OPENSSL_sk_freefunc)(void *);

c_typedef void (*OPENSSL_sk_freefunc_thunk)(OPENSSL_sk_freefunc, void *);

c_typedef void * (*OPENSSL_sk_copyfunc)(const void *);

c_typedef void * (*OPENSSL_sk_copyfunc_thunk)(OPENSSL_sk_copyfunc, const void *);

c_proto int OPENSSL_sk_num(const OPENSSL_STACK * arg0);

c_proto OPENSSL_STACK * OPENSSL_sk_new_null(void);

c_proto OPENSSL_STACK * OPENSSL_sk_set_thunks(OPENSSL_STACK * st, OPENSSL_sk_freefunc_thunk f_thunk);

c_typedef int (*c2lean_fp_1)(const void *, const void *);

c_proto OPENSSL_STACK * OPENSSL_sk_set_cmp_thunks(OPENSSL_STACK * st, int (*c_thunk)(c2lean_fp_1, const void *, const void *));

c_proto OPENSSL_STACK * OPENSSL_sk_set_copy_thunks(OPENSSL_STACK * st, OPENSSL_sk_copyfunc_thunk cp_thunk);

c_proto void OPENSSL_sk_free(OPENSSL_STACK * arg0);

c_proto int OPENSSL_sk_push(OPENSSL_STACK * st, const void * data);

c_proto void * OPENSSL_sk_pop(OPENSSL_STACK * st);

c_fwd struct ossl_provider_st;

c_typedef struct ossl_provider_st OSSL_PROVIDER;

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

c_fwd struct evp_pkey_st;

c_typedef struct evp_pkey_st EVP_PKEY;

c_fwd struct evp_pkey_asn1_method_st;

c_typedef struct evp_pkey_asn1_method_st EVP_PKEY_ASN1_METHOD;

c_fwd struct evp_keymgmt_st;

c_typedef struct evp_keymgmt_st EVP_KEYMGMT;

c_fwd struct dh_st;

c_fwd struct dsa_st;

c_fwd struct rsa_st;

c_typedef struct rsa_st RSA;

c_fwd struct ec_key_st;

c_fwd struct x509_st;

c_typedef struct x509_st X509;

c_fwd struct X509_algor_st;

c_typedef struct X509_algor_st X509_ALGOR;

c_fwd struct X509_crl_st;

c_typedef struct X509_crl_st X509_CRL;

c_fwd struct crypto_ex_data_st;

c_typedef struct crypto_ex_data_st CRYPTO_EX_DATA;

c_fwd struct ossl_lib_ctx_st;

c_typedef struct ossl_lib_ctx_st OSSL_LIB_CTX;

c_fwd struct ossl_param_st;

c_typedef struct ossl_param_st OSSL_PARAM;

c_typedef_fn int pem_password_cb(char *, int, int, void *);

c_struct ossl_param_st {
  const char * key;
  unsigned int data_type;
  void * data;
  size_t data_size;
  size_t return_size;
};

c_typedef void CRYPTO_RWLOCK;

c_fwd struct stack_st_void;

c_struct crypto_ex_data_st {
  OSSL_LIB_CTX * ctx;
  struct stack_st_void * sk;
};

c_fwd struct stack_st_void;

c_proto void CRYPTO_free(void * ptr, const char * file, int line);

c_proto void OPENSSL_cleanse(void * ptr, size_t len);

c_fwd struct bio_method_st;

c_typedef struct bio_method_st BIO_METHOD;

c_proto const BIO_METHOD * BIO_s_file(void);

c_proto BIO * BIO_new(const BIO_METHOD * type);

c_proto int BIO_free(BIO * a);

c_proto long BIO_ctrl(BIO * bp, int cmd, long larg, void * parg);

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

c_pp "__attribute__((unused))"
c_fn static inline int ERR_GET_REASON(unsigned long errcode) {
  if ((((errcode) & ((unsigned int)2147483647 + 1)) != 0))
    return errcode & ((unsigned int)2147483647);
  return errcode & 8388607;
}

c_proto void ERR_new(void);

c_proto void ERR_set_debug(const char * file, int line, const char * func);

c_proto void ERR_set_error(int lib, int reason, const char * fmt, ...);

c_proto unsigned long ERR_peek_last_error(void);

c_proto int ERR_set_mark(void);

c_proto int ERR_pop_to_mark(void);

c_proto int ERR_clear_last_mark(void);

c_typedef_fn void * OSSL_FUNC_cipher_newctx_fn(void *);

c_typedef_fn int OSSL_FUNC_cipher_encrypt_init_fn(void *, const unsigned char *, size_t, const unsigned char *, size_t, const OSSL_PARAM *);

c_typedef_fn int OSSL_FUNC_cipher_decrypt_init_fn(void *, const unsigned char *, size_t, const unsigned char *, size_t, const OSSL_PARAM *);

c_typedef_fn int OSSL_FUNC_cipher_update_fn(void *, unsigned char *, size_t *, size_t, const unsigned char *, size_t);

c_typedef_fn int OSSL_FUNC_cipher_final_fn(void *, unsigned char *, size_t *, size_t);

c_typedef_fn int OSSL_FUNC_cipher_cipher_fn(void *, unsigned char *, size_t *, size_t, const unsigned char *, size_t);

c_typedef_fn int OSSL_FUNC_cipher_pipeline_encrypt_init_fn(void *, const unsigned char *, size_t, size_t, const unsigned char * *, size_t, const OSSL_PARAM *);

c_typedef_fn int OSSL_FUNC_cipher_pipeline_decrypt_init_fn(void *, const unsigned char *, size_t, size_t, const unsigned char * *, size_t, const OSSL_PARAM *);

c_typedef_fn int OSSL_FUNC_cipher_pipeline_update_fn(void *, size_t, unsigned char * *, size_t *, const size_t *, const unsigned char * *, const size_t *);

c_typedef_fn int OSSL_FUNC_cipher_pipeline_final_fn(void *, size_t, unsigned char * *, size_t *, const size_t *);

c_typedef_fn void OSSL_FUNC_cipher_freectx_fn(void *);

c_typedef_fn void * OSSL_FUNC_cipher_dupctx_fn(void *);

c_typedef_fn int OSSL_FUNC_cipher_get_params_fn(OSSL_PARAM *);

c_typedef_fn int OSSL_FUNC_cipher_get_ctx_params_fn(void *, OSSL_PARAM *);

c_typedef_fn int OSSL_FUNC_cipher_set_ctx_params_fn(void *, const OSSL_PARAM *);

c_typedef_fn const OSSL_PARAM * OSSL_FUNC_cipher_gettable_params_fn(void *);

c_typedef_fn const OSSL_PARAM * OSSL_FUNC_cipher_settable_ctx_params_fn(void *, void *);

c_typedef_fn const OSSL_PARAM * OSSL_FUNC_cipher_gettable_ctx_params_fn(void *, void *);

c_typedef_fn int OSSL_FUNC_cipher_encrypt_skey_init_fn(void *, void *, const unsigned char *, size_t, const OSSL_PARAM *);

c_typedef_fn int OSSL_FUNC_cipher_decrypt_skey_init_fn(void *, void *, const unsigned char *, size_t, const OSSL_PARAM *);

c_struct evp_cipher_info_st {
  const EVP_CIPHER * cipher;
  unsigned char iv[16];
};

c_typedef struct evp_cipher_info_st EVP_CIPHER_INFO;

c_proto const char * EVP_CIPHER_get0_name(const EVP_CIPHER * cipher);

c_proto int EVP_CIPHER_get_iv_length(const EVP_CIPHER * cipher);

c_proto extern const struct rsa_st * EVP_PKEY_get0_RSA(const EVP_PKEY * pkey);

c_proto EVP_PKEY * d2i_PrivateKey_ex(int type, EVP_PKEY * * a, const unsigned char * * pp, long length, OSSL_LIB_CTX * libctx, const char * propq);

c_proto EVP_PKEY * d2i_AutoPrivateKey_ex(EVP_PKEY * * a, const unsigned char * * pp, long length, OSSL_LIB_CTX * libctx, const char * propq);

c_struct X509_algor_st {
  ASN1_OBJECT * algorithm;
  ASN1_TYPE * parameter;
};

c_fwd struct stack_st_X509_ATTRIBUTE;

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

c_typedef X509_INFO * (*sk_X509_INFO_copyfunc)(const X509_INFO *);

c_fn static inline void sk_X509_INFO_freefunc_thunk(OPENSSL_sk_freefunc freefunc_arg, void * ptr) {
  sk_X509_INFO_freefunc freefunc = (sk_X509_INFO_freefunc)freefunc_arg;
  freefunc((X509_INFO *)ptr);
}

c_fn static inline void * sk_X509_INFO_copyfunc_thunk(OPENSSL_sk_copyfunc copyfunc_arg, const void * ptr) {
  sk_X509_INFO_copyfunc copyfunc = (sk_X509_INFO_copyfunc)copyfunc_arg;
  return (void *)copyfunc((const X509_INFO *)ptr);
}

c_fn static inline int sk_X509_INFO_cmpfunc_thunk(int (*cmp)(const void *, const void *), const void * a, const void * b) {
  int (*realcmp)(const X509_INFO *const *, const X509_INFO *const *) = (int (*)(const X509_INFO *const *, const X509_INFO *const *))(cmp);
  const X509_INFO *const * at = (const X509_INFO *const *)a;
  const X509_INFO *const * bt = (const X509_INFO *const *)b;
  return realcmp(at, bt);
}

c_pp "__attribute__((unused))"
c_fn static inline X509_INFO * ossl_check_X509_INFO_type(X509_INFO * ptr) {
  return ptr;
}

c_pp "__attribute__((unused))"
c_fn static inline const OPENSSL_STACK * ossl_check_const_X509_INFO_sk_type(const struct stack_st_X509_INFO * sk) {
  return (const OPENSSL_STACK *)sk;
}

c_pp "__attribute__((unused))"
c_fn static inline OPENSSL_STACK * ossl_check_X509_INFO_sk_type(struct stack_st_X509_INFO * sk) {
  return (OPENSSL_STACK *)sk;
}

c_proto extern X509 * d2i_X509(X509 * * a, const unsigned char * * in, long len);

c_proto X509 * X509_new_ex(OSSL_LIB_CTX * libctx, const char * propq);

c_proto extern X509 * d2i_X509_AUX(X509 * * a, const unsigned char * * in, long len);

c_proto extern X509_CRL * d2i_X509_CRL(X509_CRL * * a, const unsigned char * * in, long len);

c_proto X509_PKEY * X509_PKEY_new(void);

c_proto X509_INFO * X509_INFO_new(void);

c_proto void X509_INFO_free(X509_INFO * a);

c_proto int PEM_get_EVP_CIPHER_INFO(char * header, EVP_CIPHER_INFO * cipher);

c_proto int PEM_do_header(EVP_CIPHER_INFO * cipher, unsigned char * data, long * len, pem_password_cb * callback, void * u);

c_proto int PEM_read_bio(BIO * bp, char * * name, char * * header, unsigned char * * data, long * len);

c_proto int PEM_write_bio(BIO * bp, const char * name, const char * hdr, const unsigned char * data, long len);

c_proto struct stack_st_X509_INFO * PEM_X509_INFO_read_bio_ex(BIO * bp, struct stack_st_X509_INFO * sk, pem_password_cb * cb, void * u, OSSL_LIB_CTX * libctx, const char * propq);

c_proto struct stack_st_X509_INFO * PEM_X509_INFO_read_ex(FILE * fp, struct stack_st_X509_INFO * sk, pem_password_cb * cb, void * u, OSSL_LIB_CTX * libctx, const char * propq);

c_proto void PEM_proc_type(char * buf, int type);

c_proto void PEM_dek_info(char * buf, const char * type, int len, const char * str);

c_proto extern int PEM_write_bio_X509(BIO * out, const X509 * x);

c_proto extern int PEM_write_bio_RSAPrivateKey(BIO * out, const RSA * x, const EVP_CIPHER * enc, const unsigned char * kstr, int klen, pem_password_cb * cb, void * u);

c_typedef struct {
  _Atomic(int) val;
} CRYPTO_REF_COUNT;

c_fwd struct ecx_key_st;

c_typedef struct ecx_key_st ECX_KEY;

c_typedef enum { ECX_KEY_TYPE_X25519, ECX_KEY_TYPE_X448, ECX_KEY_TYPE_ED25519, ECX_KEY_TYPE_ED448 } ECX_KEY_TYPE;

c_struct ecx_key_st {
  OSSL_LIB_CTX * libctx;
  char * propq;
  unsigned int haspubkey : 1;
  unsigned char pubkey[57];
  unsigned char * privkey;
  size_t keylen;
  ECX_KEY_TYPE type;
  CRYPTO_REF_COUNT references;
};

c_struct evp_cipher_st {
  int nid;
  int block_size;
  int key_len;
  int iv_len;
  unsigned long flags;
  int origin;
  int name_id;
  char * type_name;
  const char * description;
  OSSL_PROVIDER * prov;
  CRYPTO_REF_COUNT refcnt;
  OSSL_FUNC_cipher_newctx_fn * newctx;
  OSSL_FUNC_cipher_encrypt_init_fn * einit;
  OSSL_FUNC_cipher_decrypt_init_fn * dinit;
  OSSL_FUNC_cipher_update_fn * cupdate;
  OSSL_FUNC_cipher_final_fn * cfinal;
  OSSL_FUNC_cipher_cipher_fn * ccipher;
  OSSL_FUNC_cipher_pipeline_encrypt_init_fn * p_einit;
  OSSL_FUNC_cipher_pipeline_decrypt_init_fn * p_dinit;
  OSSL_FUNC_cipher_pipeline_update_fn * p_cupdate;
  OSSL_FUNC_cipher_pipeline_final_fn * p_cfinal;
  OSSL_FUNC_cipher_freectx_fn * freectx;
  OSSL_FUNC_cipher_dupctx_fn * dupctx;
  OSSL_FUNC_cipher_get_params_fn * get_params;
  OSSL_FUNC_cipher_get_ctx_params_fn * get_ctx_params;
  OSSL_FUNC_cipher_set_ctx_params_fn * set_ctx_params;
  OSSL_FUNC_cipher_gettable_params_fn * gettable_params;
  OSSL_FUNC_cipher_gettable_ctx_params_fn * gettable_ctx_params;
  OSSL_FUNC_cipher_settable_ctx_params_fn * settable_ctx_params;
  OSSL_FUNC_cipher_encrypt_skey_init_fn * einit_skey;
  OSSL_FUNC_cipher_decrypt_skey_init_fn * dinit_skey;
};

c_fwd struct stack_st_OP_CACHE_ELEM;

c_union legacy_pkey_st {
  void * ptr;
  struct rsa_st * rsa;
  struct dsa_st * dsa;
  struct dh_st * dh;
  struct ec_key_st * ec;
  ECX_KEY * ecx;
};

c_struct evp_pkey_st {
  int type;
  int save_type;
  const EVP_PKEY_ASN1_METHOD * ameth;
  union legacy_pkey_st pkey;
  union legacy_pkey_st legacy_cache_pkey;
  CRYPTO_REF_COUNT references;
  CRYPTO_RWLOCK * lock;
  struct stack_st_X509_ATTRIBUTE * attributes;
  int save_parameters;
  CRYPTO_EX_DATA ex_data;
  EVP_KEYMGMT * keymgmt;
  void * keydata;
  size_t dirty_cnt;
  struct stack_st_OP_CACHE_ELEM * operation_cache;
  size_t dirty_cnt_copy;
  struct {
    int bits;
    int security_bits;
    int security_category;
    int size;
  } cache;
};

c_proto int evp_pkey_name2type(const char * name);

c_typedef enum { PEM_INFO_NONE, PEM_INFO_X509, PEM_INFO_X509_AUX, PEM_INFO_X509_CRL, PEM_INFO_PKEY } pem_info_type;

c_fn struct stack_st_X509_INFO * PEM_X509_INFO_read_ex(FILE * fp, struct stack_st_X509_INFO * sk, pem_password_cb * cb, void * u, OSSL_LIB_CTX * libctx, const char * propq) {
  BIO * b;
  struct stack_st_X509_INFO * ret;
  if ((b = BIO_new(BIO_s_file())) == ((void *)0)) {
    (ERR_new(), ERR_set_debug("crypto/pem/pem_info.c", 44, __func__), ERR_set_error)((9), ((7 | (2 << 18L))), ((void *)0));
    return 0;
  }
  BIO_ctrl(b, 106, 0, (char *)(fp));
  ret = PEM_X509_INFO_read_bio_ex(b, sk, cb, u, libctx, propq);
  BIO_free(b);
  return ret;
}

c_fn struct stack_st_X509_INFO * PEM_X509_INFO_read(FILE * fp, struct stack_st_X509_INFO * sk, pem_password_cb * cb, void * u) {
  return PEM_X509_INFO_read_ex(fp, sk, cb, u, ((void *)0), ((void *)0));
}

c_fn struct stack_st_X509_INFO * PEM_X509_INFO_read_bio_ex(BIO * bp, struct stack_st_X509_INFO * sk, pem_password_cb * cb, void * u, OSSL_LIB_CTX * libctx, const char * propq) {
  X509_INFO * xi = ((void *)0);
  char * name = ((void *)0);
  char * header = ((void *)0);
  char * str;
  void * pp;
  unsigned char * data = ((void *)0);
  const unsigned char * p;
  long len;
  long error = 0;
  int ok = 0;
  int preserve_cnt = 0;
  struct stack_st_X509_INFO * ret = ((void *)0);
  unsigned int i;
  unsigned int raw;
  unsigned int ptype;
  pem_info_type itype = PEM_INFO_NONE;
  if (sk == ((void *)0)) {
    if ((ret = ((struct stack_st_X509_INFO *)OPENSSL_sk_set_thunks(OPENSSL_sk_set_copy_thunks(OPENSSL_sk_set_cmp_thunks(OPENSSL_sk_new_null(), sk_X509_INFO_cmpfunc_thunk), sk_X509_INFO_copyfunc_thunk), sk_X509_INFO_freefunc_thunk))) == ((void *)0)) {
      (ERR_new(), ERR_set_debug("crypto/pem/pem_info.c", 78, __func__), ERR_set_error)((9), ((15 | (2 << 18L))), ((void *)0));
      goto err;
    }
  } else {
    ret = sk;
    preserve_cnt = OPENSSL_sk_num(ossl_check_const_X509_INFO_sk_type(sk));
  }
  if ((xi = X509_INFO_new()) == ((void *)0))
    goto err;
  for (; ; ) {
    raw = 0;
    ptype = 0;
    itype = PEM_INFO_NONE;
    ERR_set_mark();
    i = PEM_read_bio(bp, &name, &header, &data, &len);
    if (i == 0) {
      error = ERR_GET_REASON(ERR_peek_last_error());
      if (error == 108) {
        ERR_pop_to_mark();
        break;
      }
      ERR_clear_last_mark();
      goto err;
    }
    ERR_clear_last_mark();
    start:
    if (strcmp(name, "CERTIFICATE") == 0 || strcmp(name, "X509 CERTIFICATE") == 0 || strcmp(name, "TRUSTED CERTIFICATE") == 0) {
      if (xi->x509 != ((void *)0)) {
        if (!OPENSSL_sk_push(ossl_check_X509_INFO_sk_type(ret), ossl_check_X509_INFO_type(xi)))
          goto err;
        if ((xi = X509_INFO_new()) == ((void *)0))
          goto err;
        goto start;
      }
      if (strcmp(name, "TRUSTED CERTIFICATE") == 0)
        itype = PEM_INFO_X509_AUX;
      else
        itype = PEM_INFO_X509;
      xi->x509 = X509_new_ex(libctx, propq);
      if (xi->x509 == ((void *)0))
        goto err;
      pp = &(xi->x509);
    } else
      if (strcmp(name, "X509 CRL") == 0) {
        itype = PEM_INFO_X509_CRL;
        if (xi->crl != ((void *)0)) {
          if (!OPENSSL_sk_push(ossl_check_X509_INFO_sk_type(ret), ossl_check_X509_INFO_type(xi)))
            goto err;
          if ((xi = X509_INFO_new()) == ((void *)0))
            goto err;
          goto start;
        }
        pp = &(xi->crl);
      } else
        if ((str = strstr(name, "PRIVATE KEY")) != ((void *)0)) {
          if (xi->x_pkey != ((void *)0)) {
            if (!OPENSSL_sk_push(ossl_check_X509_INFO_sk_type(ret), ossl_check_X509_INFO_type(xi)))
              goto err;
            if ((xi = X509_INFO_new()) == ((void *)0))
              goto err;
            goto start;
          }
          if (str == name || strcmp(name, "ENCRYPTED PRIVATE KEY") == 0) {
            ptype = 0;
          } else {
            *.-str = '\x00';
            ptype = evp_pkey_name2type(name);
          }
          xi->enc_data = ((void *)0);
          xi->enc_len = 0;
          itype = PEM_INFO_PKEY;
          xi->x_pkey = X509_PKEY_new();
          if (xi->x_pkey == ((void *)0))
            goto err;
          pp = &xi->x_pkey->dec_pkey;
          if ((int)strlen(header) > 10 || strcmp(name, "ENCRYPTED PRIVATE KEY") == 0)
            raw = 1;
        } else {
          itype = PEM_INFO_NONE;
          pp = ((void *)0);
        }
    if (itype != PEM_INFO_NONE) {
      if (!raw) {
        EVP_CIPHER_INFO cipher;
        if (!PEM_get_EVP_CIPHER_INFO(header, &cipher))
          goto err;
        if (!PEM_do_header(&cipher, data, &len, cb, u))
          goto err;
        p = data;
        if (ptype) {
          if (d2i_PrivateKey_ex(ptype, (EVP_PKEY * *)pp, &p, len, libctx, propq) == ((void *)0)) {
            (ERR_new(), ERR_set_debug("crypto/pem/pem_info.c", 177, __func__), ERR_set_error)((9), ((13 | (2 << 18L))), ((void *)0));
            goto err;
          }
        } else {
          void * decoded = ((void *)0);
          switch (itype) {
          case PEM_INFO_X509:
            decoded = d2i_X509((X509 * *)pp, &p, len);
          break;
          case PEM_INFO_X509_AUX:
            decoded = d2i_X509_AUX((X509 * *)pp, &p, len);
          break;
          case PEM_INFO_X509_CRL:
            decoded = d2i_X509_CRL((X509_CRL * *)pp, &p, len);
          break;
          case PEM_INFO_PKEY:
            decoded = d2i_AutoPrivateKey_ex((EVP_PKEY * *)pp, &p, len, libctx, propq);
          break;
          default:
            break;
          }
          if (decoded == ((void *)0)) {
            (ERR_new(), ERR_set_debug("crypto/pem/pem_info.c", 201, __func__), ERR_set_error)((9), ((13 | (2 << 18L))), ((void *)0));
            goto err;
          }
        }
      } else {
        if (!PEM_get_EVP_CIPHER_INFO(header, &xi->enc_cipher))
          goto err;
        xi->enc_data = (char *)data;
        xi->enc_len = (int)len;
        data = ((void *)0);
      }
    }
    CRYPTO_free(name, "crypto/pem/pem_info.c", 213);
    name = ((void *)0);
    CRYPTO_free(header, "crypto/pem/pem_info.c", 215);
    header = ((void *)0);
    CRYPTO_free(data, "crypto/pem/pem_info.c", 217);
    data = ((void *)0);
  }
  if ((xi->x509 != ((void *)0)) || (xi->crl != ((void *)0)) || (xi->x_pkey != ((void *)0)) || (xi->enc_data != ((void *)0))) {
    if (!OPENSSL_sk_push(ossl_check_X509_INFO_sk_type(ret), ossl_check_X509_INFO_type(xi)))
      goto err;
    xi = ((void *)0);
  }
  ok = 1;
  err:
  X509_INFO_free(xi);
  if (!ok) {
    while (OPENSSL_sk_num(ossl_check_const_X509_INFO_sk_type(ret)) > preserve_cnt)
      X509_INFO_free(((X509_INFO *)OPENSSL_sk_pop(ossl_check_X509_INFO_sk_type(ret))));
    if (ret != sk)
      OPENSSL_sk_free(ossl_check_X509_INFO_sk_type(ret));
    ret = ((void *)0);
  }
  CRYPTO_free(name, "crypto/pem/pem_info.c", 241);
  CRYPTO_free(header, "crypto/pem/pem_info.c", 242);
  CRYPTO_free(data, "crypto/pem/pem_info.c", 243);
  return ret;
}

c_fn struct stack_st_X509_INFO * PEM_X509_INFO_read_bio(BIO * bp, struct stack_st_X509_INFO * sk, pem_password_cb * cb, void * u) {
  return PEM_X509_INFO_read_bio_ex(bp, sk, cb, u, ((void *)0), ((void *)0));
}

c_fn int PEM_X509_INFO_write_bio(BIO * bp, const X509_INFO * xi, EVP_CIPHER * enc, const unsigned char * kstr, int klen, pem_password_cb * cb, void * u) {
  int i;
  int ret = 0;
  unsigned char * data = ((void *)0);
  const char * objstr = ((void *)0);
  char buf[1024];
  const unsigned char * iv = ((void *)0);
  if (enc != ((void *)0)) {
    objstr = EVP_CIPHER_get0_name(enc);
    if (objstr == ((void *)0) || strlen(objstr) + 23 + 2 * EVP_CIPHER_get_iv_length(enc) + 13 > (sizeof((buf)))) {
      (ERR_new(), ERR_set_debug("crypto/pem/pem_info.c", 273, __func__), ERR_set_error)((9), (113), ((void *)0));
      goto err;
    }
  }
  if (xi->x_pkey != ((void *)0)) {
    if ((xi->enc_data != ((void *)0)) && (xi->enc_len > 0)) {
      if (enc == ((void *)0)) {
        (ERR_new(), ERR_set_debug("crypto/pem/pem_info.c", 286, __func__), ERR_set_error)((9), (127), ((void *)0));
        goto err;
      }
      iv = xi->enc_cipher.iv;
      data = (unsigned char *)xi->enc_data;
      i = xi->enc_len;
      objstr = EVP_CIPHER_get0_name(xi->enc_cipher.cipher);
      if (objstr == ((void *)0)) {
        (ERR_new(), ERR_set_debug("crypto/pem/pem_info.c", 302, __func__), ERR_set_error)((9), (113), ((void *)0));
        goto err;
      }
      buf[0] = '\x00';
      PEM_proc_type(buf, 10);
      PEM_dek_info(buf, objstr, EVP_CIPHER_get_iv_length(enc), (const char *)iv);
      i = PEM_write_bio(bp, "RSA PRIVATE KEY", buf, data, i);
      if (i <= 0)
        goto err;
    } else {
      if (PEM_write_bio_RSAPrivateKey(bp, EVP_PKEY_get0_RSA(xi->x_pkey->dec_pkey), enc, kstr, klen, cb, u) <= 0)
        goto err;
    }
  }
  if ((xi->x509 != ((void *)0)) && (PEM_write_bio_X509(bp, xi->x509) <= 0))
    goto err;
  ret = 1;
  err:
  OPENSSL_cleanse(buf, 1024);
  return ret;
}

c_tu_end sourceTU

end OpenSSL.CryptoPem.PemInfo
