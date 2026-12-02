import C99.DSL

set_option maxRecDepth 2000000
set_option maxHeartbeats 0

namespace OpenSSL.ProvidersImplementationsEncodeDecode.DecodePem2der

open C99

c_tu_begin sourceTU "providers/implementations/encode_decode/decode_pem2der.c"


c_typedef unsigned long size_t;

c_pp "extern void * memset(void *, int, size_t) __attribute__((nothrow, nonnull(1)));"
c_proto extern void * memset(void * __s, int __c, size_t __n);

c_pp "extern int strcmp(const char *, const char *) __attribute__((nothrow, pure, nonnull(1, 2)));"
c_proto extern int strcmp(const char * __s1, const char * __s2);

c_pp "extern unsigned long strlen(const char *) __attribute__((nothrow, pure, nonnull(1)));"
c_proto extern unsigned long strlen(const char * __s);

c_fwd struct bio_st;

c_typedef struct bio_st BIO;

c_fwd struct evp_cipher_st;

c_typedef struct evp_cipher_st EVP_CIPHER;

c_fwd struct ossl_lib_ctx_st;

c_typedef struct ossl_lib_ctx_st OSSL_LIB_CTX;

c_fwd struct ossl_dispatch_st;

c_typedef struct ossl_dispatch_st OSSL_DISPATCH;

c_fwd struct ossl_param_st;

c_typedef struct ossl_param_st OSSL_PARAM;

c_typedef_fn int pem_password_cb(char *, int, int, void *);

c_fwd struct ossl_core_handle_st;

c_typedef struct ossl_core_handle_st OSSL_CORE_HANDLE;

c_fwd struct ossl_core_bio_st;

c_typedef struct ossl_core_bio_st OSSL_CORE_BIO;

c_struct ossl_dispatch_st {
  int function_id;
  void (*function)(void);
};

c_struct ossl_param_st {
  const char * key;
  unsigned int data_type;
  void * data;
  size_t data_size;
  size_t return_size;
};

c_typedef_fn int OSSL_CALLBACK(const OSSL_PARAM *, void *);

c_typedef_fn int OSSL_PASSPHRASE_CALLBACK(char *, size_t, size_t *, const OSSL_PARAM *, void *);

c_proto int OPENSSL_strcasecmp(const char * s1, const char * s2);

c_pp "void * CRYPTO_zalloc(size_t, const char *, int) __attribute__((malloc));"
c_proto void * CRYPTO_zalloc(size_t num, const char * file, int line);

c_proto void CRYPTO_free(void * ptr, const char * file, int line);

c_proto int OSSL_PARAM_is_internal_name(const void * ptr);

c_proto OSSL_PARAM OSSL_PARAM_construct_int(const char * key, int * buf);

c_proto OSSL_PARAM OSSL_PARAM_construct_utf8_string(const char * key, char * buf, size_t bsize);

c_proto OSSL_PARAM OSSL_PARAM_construct_octet_string(const char * key, void * buf, size_t bsize);

c_proto OSSL_PARAM OSSL_PARAM_construct_end(void);

c_proto int OSSL_PARAM_get_utf8_string(const OSSL_PARAM * p, char * * val, size_t max_len);

c_typedef_fn int OSSL_FUNC_core_get_params_fn(const OSSL_CORE_HANDLE *, OSSL_PARAM *);

c_typedef_fn void * OSSL_FUNC_decoder_newctx_fn(void *);

c_typedef_fn void OSSL_FUNC_decoder_freectx_fn(void *);

c_typedef_fn int OSSL_FUNC_decoder_decode_fn(void *, OSSL_CORE_BIO *, int, OSSL_CALLBACK *, void *, OSSL_PASSPHRASE_CALLBACK *, void *);

c_global extern const char *const OSSL_DECODER_PARAM_properties;

c_global extern const char *const OSSL_OBJECT_PARAM_data;

c_global extern const char *const OSSL_OBJECT_PARAM_data_structure;

c_global extern const char *const OSSL_OBJECT_PARAM_data_type;

c_global extern const char *const OSSL_OBJECT_PARAM_type;

c_fwd struct bio_method_st;

c_typedef struct bio_method_st BIO_METHOD;

c_proto int BIO_free(BIO * a);

c_proto void ERR_new(void);

c_proto void ERR_set_debug(const char * file, int line, const char * func);

c_proto void ERR_set_error(int lib, int reason, const char * fmt, ...);

c_struct evp_cipher_info_st {
  const EVP_CIPHER * cipher;
  unsigned char iv[16];
};

c_typedef struct evp_cipher_info_st EVP_CIPHER_INFO;

c_proto int PEM_get_EVP_CIPHER_INFO(char * header, EVP_CIPHER_INFO * cipher);

c_proto int PEM_do_header(EVP_CIPHER_INFO * cipher, unsigned char * data, long * len, pem_password_cb * callback, void * u);

c_proto int PEM_read_bio(BIO * bp, char * * name, char * * header, unsigned char * * data, long * len);

c_struct prov_ctx_st {
  const OSSL_CORE_HANDLE * handle;
  OSSL_LIB_CTX * libctx;
  BIO_METHOD * corebiometh;
  OSSL_FUNC_core_get_params_fn * core_get_params;
};

c_typedef struct prov_ctx_st PROV_CTX;

c_proto OSSL_LIB_CTX * ossl_prov_ctx_get0_libctx(PROV_CTX * ctx);

c_proto BIO * ossl_bio_new_from_core_bio(PROV_CTX * provctx, OSSL_CORE_BIO * corebio);

c_proto int ossl_epki2pki_der_decode(unsigned char * der, long der_len, int selection, OSSL_CALLBACK * data_cb, void * data_cbarg, OSSL_PASSPHRASE_CALLBACK * pw_cb, void * pw_cbarg, OSSL_LIB_CTX * libctx, const char * propq);

c_proto int ossl_spki2typespki_der_decode(unsigned char * der, long len, int selection, OSSL_CALLBACK * data_cb, void * data_cbarg, OSSL_PASSPHRASE_CALLBACK * pw_cb, void * pw_cbarg, OSSL_LIB_CTX * libctx, const char * propq);

c_pp "__attribute__((unused))"
c_global static const OSSL_PARAM pem2der_set_ctx_params_list[3] = { { (("properties")), (4), ((((void *)0))), (0), ((size_t)-1) }, { (("data-structure")), (4), ((((void *)0))), (0), ((size_t)-1) }, { ((void *)0), 0, ((void *)0), 0, 0 } };

c_struct pem2der_set_ctx_params_st {
  OSSL_PARAM * ds;
  OSSL_PARAM * propq;
};

c_pp "__attribute__((unused))"
c_fn static int pem2der_set_ctx_params_decoder(const OSSL_PARAM * p, struct pem2der_set_ctx_params_st * r) {
  const char * s;
  memset(r, 0, (sizeof((*r))));
  if (p != ((void *)0))
    for (; (s = p->key) != ((void *)0); p++) {
      if (OSSL_PARAM_is_internal_name(s))
        switch (s == OSSL_DECODER_PARAM_properties ? 1599 : s == OSSL_OBJECT_PARAM_data_structure ? 1998 : -1) {
        default:
          break;
        case 1599:
          goto ossl_decoder_param_properties;
        case 1998:
          goto ossl_object_param_data_structure;
        }
      switch (s[0]) {
      default:
        break;
      case 'd':
        if (__builtin_expect(!!(strcmp("ata-structure", s + 1) == 0), 1)) {
          ossl_object_param_data_structure:
          if (__builtin_expect(!!(r->ds != ((void *)0)), 0)) {
            (ERR_new(), ERR_set_debug("./providers/implementations/encode_decode/decode_pem2der.inc", 64, __func__), ERR_set_error)(57, 252, "param %s is repeated", s);
            return 0;
          }
          r->ds = (OSSL_PARAM *)p;
        }
      break;
      case 'p':
        if (__builtin_expect(!!(strcmp("roperties", s + 1) == 0), 1)) {
          ossl_decoder_param_properties:
          if (__builtin_expect(!!(r->propq != ((void *)0)), 0)) {
            (ERR_new(), ERR_set_debug("./providers/implementations/encode_decode/decode_pem2der.inc", 76, __func__), ERR_set_error)(57, 252, "param %s is repeated", s);
            return 0;
          }
          r->propq = (OSSL_PARAM *)p;
        }
      }
    }
  return 1;
}

c_fn static int read_pem(PROV_CTX * provctx, OSSL_CORE_BIO * cin, char * * pem_name, char * * pem_header, unsigned char * * data, long * len) {
  BIO * in = ossl_bio_new_from_core_bio(provctx, cin);
  int ok;
  if (in == ((void *)0))
    return 0;
  ok = (PEM_read_bio(in, pem_name, pem_header, data, len) > 0);
  BIO_free(in);
  return ok;
}

c_proto static void * pem2der_newctx(void * arg0);

c_proto static void pem2der_freectx(void * arg0);

c_proto static int pem2der_decode(void * arg0, OSSL_CORE_BIO * arg1, int arg2, OSSL_CALLBACK * arg3, void * arg4, OSSL_PASSPHRASE_CALLBACK * arg5, void * arg6);

c_struct pem2der_ctx_st {
  PROV_CTX * provctx;
  char data_structure[32];
  char propq[256];
};

c_fn static void * pem2der_newctx(void * provctx) {
  struct pem2der_ctx_st * ctx = CRYPTO_zalloc((sizeof((*ctx))), "providers/implementations/encode_decode/decode_pem2der.c", 65);
  if (ctx != ((void *)0))
    ctx->provctx = provctx;
  return ctx;
}

c_fn static void pem2der_freectx(void * vctx) {
  struct pem2der_ctx_st * ctx = vctx;
  CRYPTO_free(ctx, "providers/implementations/encode_decode/decode_pem2der.c", 76);
}

c_fn static const OSSL_PARAM * pem2der_settable_ctx_params(void * provctx) {
  return pem2der_set_ctx_params_list;
}

c_fn static int pem2der_set_ctx_params(void * vctx, const OSSL_PARAM * params) {
  struct pem2der_ctx_st * ctx = vctx;
  struct pem2der_set_ctx_params_st p;
  char * str;
  if (ctx == ((void *)0) || !pem2der_set_ctx_params_decoder(params, &p))
    return 0;
  str = ctx->propq;
  if (p.propq != ((void *)0) && !OSSL_PARAM_get_utf8_string(p.propq, &str, (sizeof((ctx->propq)))))
    return 0;
  str = ctx->data_structure;
  if (p.ds != ((void *)0) && !OSSL_PARAM_get_utf8_string(p.ds, &str, (sizeof((ctx->data_structure)))))
    return 0;
  return 1;
}

c_struct pem2der_pass_data_st {
  OSSL_PASSPHRASE_CALLBACK * cb;
  void * cbarg;
};

c_fn static int pem2der_pass_helper(char * buf, int num, int w, void * data) {
  struct pem2der_pass_data_st * pass_data = data;
  size_t plen;
  if (pass_data == ((void *)0) || pass_data->cb == ((void *)0) || !pass_data->cb(buf, num, &plen, ((void *)0), pass_data->cbarg))
    return -1;
  return (int)plen;
}

c_fwd struct pem_name_map_st;

c_struct pem_name_map_st {
  const char * pem_name;
  int object_type;
  const char * data_type;
  const char * data_structure;
};

c_fn static int pem2der_decode(void * vctx, OSSL_CORE_BIO * cin, int selection, OSSL_CALLBACK * data_cb, void * data_cbarg, OSSL_PASSPHRASE_CALLBACK * pw_cb, void * pw_cbarg) {
  static const struct pem_name_map_st pem_name_map[18] = {
    { "ENCRYPTED PRIVATE KEY", 2, ((void *)0), "EncryptedPrivateKeyInfo" }, { "PRIVATE KEY", 2, ((void *)0), "PrivateKeyInfo" }, { "PUBLIC KEY", 2, ((void *)0), "SubjectPublicKeyInfo" }, { "DH PARAMETERS", 2, "DH", "type-specific" }, { "X9.42 DH PARAMETERS", 2, "X9.42 DH", "type-specific" }, { "DSA PRIVATE KEY", 2, "DSA", "type-specific" }, { "DSA PUBLIC KEY", 2, "DSA", "type-specific" }, { "DSA PARAMETERS", 2, "DSA", "type-specific" },
    { "EC PRIVATE KEY", 2, "EC", "type-specific" }, { "EC PARAMETERS", 2, "EC", "type-specific" }, { "SM2 PRIVATE KEY", 2, "SM2", "type-specific" }, { "SM2 PARAMETERS", 2, "SM2", "type-specific" }, { "RSA PRIVATE KEY", 2, "RSA", "type-specific" }, { "RSA PUBLIC KEY", 2, "RSA", "type-specific" }, { "CERTIFICATE", 3, ((void *)0), "Certificate" }, { "TRUSTED CERTIFICATE", 3, ((void *)0), "Certificate" },
    { "X509 CERTIFICATE", 3, ((void *)0), "Certificate" }, { "X509 CRL", 4, ((void *)0), "CertificateList" }
  };
  struct pem2der_ctx_st * ctx = vctx;
  char * pem_name = ((void *)0);
  char * pem_header = ((void *)0);
  size_t i;
  unsigned char * der = ((void *)0);
  long der_len = 0;
  int ok = 0;
  int objtype = 0;
  ok = read_pem(ctx->provctx, cin, &pem_name, &pem_header, &der, &der_len) > 0;
  if (!ok)
    return 1;
  if (strlen(pem_header) > 10) {
    EVP_CIPHER_INFO cipher;
    struct pem2der_pass_data_st pass_data;
    ok = 0;
    pass_data.cb = pw_cb;
    pass_data.cbarg = pw_cbarg;
    if (!PEM_get_EVP_CIPHER_INFO(pem_header, &cipher) || !PEM_do_header(&cipher, der, &der_len, pem2der_pass_helper, &pass_data))
      goto end;
  }
  ok = 1;
  for (i = 0; i < ((sizeof((pem_name_map))) / (sizeof(((pem_name_map)[0])))); i++)
    if (strcmp(pem_name, pem_name_map[i].pem_name) == 0)
      break;
  if (i < ((sizeof((pem_name_map))) / (sizeof(((pem_name_map)[0]))))) {
    OSSL_PARAM params[5];
    OSSL_PARAM * p = params;
    char * data_type = (char *)pem_name_map[i].data_type;
    char * data_structure = (char *)pem_name_map[i].data_structure;
    if (i <= 1 && ((selection & 1) || OPENSSL_strcasecmp(ctx->data_structure, "EncryptedPrivateKeyInfo") == 0 || OPENSSL_strcasecmp(ctx->data_structure, "PrivateKeyInfo") == 0)) {
      ok = ossl_epki2pki_der_decode(der, der_len, selection, data_cb, data_cbarg, pw_cb, pw_cbarg, ossl_prov_ctx_get0_libctx((ctx->provctx)), ctx->propq);
      goto end;
    }
    if (i <= 2 && ((selection & 2) || OPENSSL_strcasecmp(ctx->data_structure, "SubjectPublicKeyInfo") == 0)) {
      ok = ossl_spki2typespki_der_decode(der, der_len, selection, data_cb, data_cbarg, pw_cb, pw_cbarg, ossl_prov_ctx_get0_libctx((ctx->provctx)), ctx->propq);
      goto end;
    }
    objtype = pem_name_map[i].object_type;
    if (data_type != ((void *)0))
      *p++ = OSSL_PARAM_construct_utf8_string(OSSL_OBJECT_PARAM_data_type, data_type, 0);
    if (data_structure != ((void *)0))
      *p++ = OSSL_PARAM_construct_utf8_string(OSSL_OBJECT_PARAM_data_structure, data_structure, 0);
    *p++ = OSSL_PARAM_construct_octet_string(OSSL_OBJECT_PARAM_data, der, der_len);
    *p++ = OSSL_PARAM_construct_int(OSSL_OBJECT_PARAM_type, &objtype);
    *p = OSSL_PARAM_construct_end();
    ok = data_cb(params, data_cbarg);
  }
  end:
  CRYPTO_free(pem_name, "providers/implementations/encode_decode/decode_pem2der.c", 262);
  CRYPTO_free(pem_header, "providers/implementations/encode_decode/decode_pem2der.c", 263);
  CRYPTO_free(der, "providers/implementations/encode_decode/decode_pem2der.c", 264);
  return ok;
}

c_global const OSSL_DISPATCH ossl_pem_to_der_decoder_functions[6] = { { 1, (void (*)(void))pem2der_newctx }, { 2, (void (*)(void))pem2der_freectx }, { 11, (void (*)(void))pem2der_decode }, { 6, (void (*)(void))pem2der_settable_ctx_params }, { 5, (void (*)(void))pem2der_set_ctx_params }, { 0, ((void *)0) } };

c_tu_end sourceTU

end OpenSSL.ProvidersImplementationsEncodeDecode.DecodePem2der
