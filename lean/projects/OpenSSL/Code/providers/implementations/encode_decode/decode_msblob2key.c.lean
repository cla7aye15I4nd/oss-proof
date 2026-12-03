import C99.DSL

set_option maxRecDepth 2000000
set_option maxHeartbeats 0

namespace OpenSSL.ProvidersImplementationsEncodeDecode.DecodeMsblob2key

open C99

c_tu_begin sourceTU "providers/implementations/encode_decode/decode_msblob2key.c"


c_typedef unsigned long size_t;

c_pp "extern void * memset(void *, int, size_t) __attribute__((nothrow, nonnull(1)));"
c_proto extern void * memset(void * __s, int __c, size_t __n);

c_fwd struct bio_st;

c_typedef struct bio_st BIO;

c_fwd struct dsa_st;

c_typedef struct dsa_st DSA;

c_fwd struct rsa_st;

c_typedef struct rsa_st RSA;

c_fwd struct ui_method_st;

c_typedef struct ui_method_st UI_METHOD;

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

c_pp "void * CRYPTO_malloc(size_t, const char *, int) __attribute__((malloc));"
c_proto void * CRYPTO_malloc(size_t num, const char * file, int line);

c_pp "void * CRYPTO_zalloc(size_t, const char *, int) __attribute__((malloc));"
c_proto void * CRYPTO_zalloc(size_t num, const char * file, int line);

c_proto void CRYPTO_free(void * ptr, const char * file, int line);

c_proto OSSL_PARAM OSSL_PARAM_construct_int(const char * key, int * buf);

c_proto OSSL_PARAM OSSL_PARAM_construct_utf8_string(const char * key, char * buf, size_t bsize);

c_proto OSSL_PARAM OSSL_PARAM_construct_octet_string(const char * key, void * buf, size_t bsize);

c_proto OSSL_PARAM OSSL_PARAM_construct_end(void);

c_typedef_fn int OSSL_FUNC_core_get_params_fn(const OSSL_CORE_HANDLE *, OSSL_PARAM *);

c_typedef_fn int OSSL_FUNC_keymgmt_export_fn(void *, int, OSSL_CALLBACK *, void *);

c_typedef_fn void * OSSL_FUNC_decoder_newctx_fn(void *);

c_typedef_fn void OSSL_FUNC_decoder_freectx_fn(void *);

c_typedef_fn int OSSL_FUNC_decoder_decode_fn(void *, OSSL_CORE_BIO *, int, OSSL_CALLBACK *, void *, OSSL_PASSPHRASE_CALLBACK *, void *);

c_typedef_fn int OSSL_FUNC_decoder_export_object_fn(void *, const void *, size_t, OSSL_CALLBACK *, void *);

c_global extern const char *const OSSL_OBJECT_PARAM_data_type;

c_global extern const char *const OSSL_OBJECT_PARAM_reference;

c_global extern const char *const OSSL_OBJECT_PARAM_type;

c_fwd struct bio_method_st;

c_typedef struct bio_method_st BIO_METHOD;

c_proto int BIO_free(BIO * a);

c_proto int BIO_read(BIO * b, void * data, int dlen);

c_proto extern void RSA_free(RSA * r);

c_proto extern void DSA_free(DSA * r);

c_proto void ERR_new(void);

c_proto void ERR_set_debug(const char * file, int line, const char * func);

c_proto void ERR_set_error(int lib, int reason, const char * fmt, ...);

c_proto int ERR_set_mark(void);

c_proto int ERR_pop_to_mark(void);

c_enum { is_expl_passphrase = 1, is_pem_password, is_ossl_passphrase, is_ui_method };

c_struct ossl_passphrase_data_st {
  unsigned int type;
  union {
    struct {
      char * passphrase_copy;
      size_t passphrase_len;
    } expl_passphrase;
    struct {
      pem_password_cb * password_cb;
      void * password_cbarg;
    } pem_password;
    struct {
      OSSL_PASSPHRASE_CALLBACK * passphrase_cb;
      void * passphrase_cbarg;
    } ossl_passphrase;
    struct {
      const UI_METHOD * ui_method;
      void * ui_method_data;
    } ui_method;
  } _;
  unsigned int flag_cache_passphrase : 1;
  char * cached_passphrase;
  size_t cached_passphrase_len;
};

c_proto int ossl_pw_set_ossl_passphrase_cb(struct ossl_passphrase_data_st * data, OSSL_PASSPHRASE_CALLBACK * cb, void * cbarg);

c_proto int ossl_do_blob_header(const unsigned char * * in, unsigned int length, unsigned int * pmagic, unsigned int * pbitlen, int * pisdss, int * pispub);

c_proto unsigned int ossl_blob_length(unsigned int bitlen, int isdss, int ispub);

c_proto DSA * ossl_b2i_DSA_after_header(const unsigned char * * in, unsigned int bitlen, int ispub);

c_proto RSA * ossl_b2i_RSA_after_header(const unsigned char * * in, unsigned int bitlen, int ispub);

c_proto void ossl_rsa_set0_libctx(RSA * r, OSSL_LIB_CTX * libctx);

c_struct prov_ctx_st {
  const OSSL_CORE_HANDLE * handle;
  OSSL_LIB_CTX * libctx;
  BIO_METHOD * corebiometh;
  OSSL_FUNC_core_get_params_fn * core_get_params;
};

c_typedef struct prov_ctx_st PROV_CTX;

c_proto OSSL_LIB_CTX * ossl_prov_ctx_get0_libctx(PROV_CTX * ctx);

c_proto BIO * ossl_bio_new_from_core_bio(PROV_CTX * provctx, OSSL_CORE_BIO * corebio);

c_global extern const OSSL_DISPATCH ossl_dsa_keymgmt_functions[];

c_global extern const OSSL_DISPATCH ossl_rsa_keymgmt_functions[];

c_proto OSSL_FUNC_keymgmt_export_fn * ossl_prov_get_keymgmt_export(const OSSL_DISPATCH * fns);

c_fwd struct msblob2key_ctx_st;

c_typedef_fn void * b2i_of_void_fn(const unsigned char * *, unsigned int, int);

c_typedef_fn void adjust_key_fn(void *, struct msblob2key_ctx_st *);

c_typedef_fn void free_key_fn(void *);

c_struct keytype_desc_st {
  int type;
  const char * name;
  const OSSL_DISPATCH * fns;
  b2i_of_void_fn * read_private_key;
  b2i_of_void_fn * read_public_key;
  adjust_key_fn * adjust_key;
  free_key_fn * free_key;
};

c_proto static void msblob2key_freectx(void * arg0);

c_proto static int msblob2key_decode(void * arg0, OSSL_CORE_BIO * arg1, int arg2, OSSL_CALLBACK * arg3, void * arg4, OSSL_PASSPHRASE_CALLBACK * arg5, void * arg6);

c_proto static int msblob2key_export_object(void * arg0, const void * arg1, size_t arg2, OSSL_CALLBACK * arg3, void * arg4);

c_struct msblob2key_ctx_st {
  PROV_CTX * provctx;
  const struct keytype_desc_st * desc;
  int selection;
};

c_fn static struct msblob2key_ctx_st * msblob2key_newctx(void * provctx, const struct keytype_desc_st * desc) {
  struct msblob2key_ctx_st * ctx = CRYPTO_zalloc((sizeof((*ctx))), "providers/implementations/encode_decode/decode_msblob2key.c", 66);
  if (ctx != ((void *)0)) {
    ctx->provctx = provctx;
    ctx->desc = desc;
  }
  return ctx;
}

c_fn static void msblob2key_freectx(void * vctx) {
  struct msblob2key_ctx_st * ctx = vctx;
  CRYPTO_free(ctx, "providers/implementations/encode_decode/decode_msblob2key.c", 79);
}

c_fn static int msblob2key_does_selection(void * provctx, int selection) {
  if (selection == 0)
    return 1;
  if ((selection & (1 | 2)) != 0)
    return 1;
  return 0;
}

c_fn static int msblob2key_decode(void * vctx, OSSL_CORE_BIO * cin, int selection, OSSL_CALLBACK * data_cb, void * data_cbarg, OSSL_PASSPHRASE_CALLBACK * pw_cb, void * pw_cbarg) {
  struct msblob2key_ctx_st * ctx = vctx;
  BIO * in = ossl_bio_new_from_core_bio(ctx->provctx, cin);
  const unsigned char * p;
  unsigned char hdr_buf[16];
  unsigned char * buf = ((void *)0);
  unsigned int bitlen;
  unsigned int magic;
  unsigned int length;
  int isdss = -1;
  int ispub = -1;
  void * key = ((void *)0);
  int ok = 0;
  if (in == ((void *)0))
    return 0;
  if (BIO_read(in, hdr_buf, 16) != 16) {
    (ERR_new(), ERR_set_debug("providers/implementations/encode_decode/decode_msblob2key.c", 111, __func__), ERR_set_error)((9), (123), ((void *)0));
    goto next;
  }
  ERR_set_mark();
  p = hdr_buf;
  ok = ossl_do_blob_header(&p, 16, &magic, &bitlen, &isdss, &ispub) > 0;
  ERR_pop_to_mark();
  if (!ok)
    goto next;
  ctx->selection = selection;
  ok = 0;
  if ((isdss && ctx->desc->type != 116) || (!isdss && ctx->desc->type != 6))
    goto next;
  length = ossl_blob_length(bitlen, isdss, ispub);
  if (length > 102400) {
    (ERR_new(), ERR_set_debug("providers/implementations/encode_decode/decode_msblob2key.c", 130, __func__), ERR_set_error)((9), (128), ((void *)0));
    goto next;
  }
  buf = CRYPTO_malloc(length, "providers/implementations/encode_decode/decode_msblob2key.c", 133);
  if (buf == ((void *)0))
    goto end;
  p = buf;
  if (BIO_read(in, buf, length) != (int)length) {
    (ERR_new(), ERR_set_debug("providers/implementations/encode_decode/decode_msblob2key.c", 138, __func__), ERR_set_error)((9), (123), ((void *)0));
    goto next;
  }
  if ((selection == 0 || (selection & 1) != 0) && !ispub && ctx->desc->read_private_key != ((void *)0)) {
    struct ossl_passphrase_data_st pwdata;
    memset(&pwdata, 0, (sizeof((pwdata))));
    if (!ossl_pw_set_ossl_passphrase_cb(&pwdata, pw_cb, pw_cbarg))
      goto end;
    p = buf;
    key = ctx->desc->read_private_key(&p, bitlen, ispub);
    if (selection != 0 && key == ((void *)0))
      goto next;
  }
  if (key == ((void *)0) && (selection == 0 || (selection & 2) != 0) && ispub && ctx->desc->read_public_key != ((void *)0)) {
    p = buf;
    key = ctx->desc->read_public_key(&p, bitlen, ispub);
    if (selection != 0 && key == ((void *)0))
      goto next;
  }
  if (key != ((void *)0) && ctx->desc->adjust_key != ((void *)0))
    ctx->desc->adjust_key(key, ctx);
  next:
  ok = 1;
  CRYPTO_free(buf, "providers/implementations/encode_decode/decode_msblob2key.c", 180);
  BIO_free(in);
  buf = ((void *)0);
  in = ((void *)0);
  if (key != ((void *)0)) {
    OSSL_PARAM params[4];
    int object_type = 2;
    params[0] = OSSL_PARAM_construct_int(OSSL_OBJECT_PARAM_type, &object_type);
    params[1] = OSSL_PARAM_construct_utf8_string(OSSL_OBJECT_PARAM_data_type, (char *)ctx->desc->name, 0);
    params[2] = OSSL_PARAM_construct_octet_string(OSSL_OBJECT_PARAM_reference, &key, (sizeof((key))));
    params[3] = OSSL_PARAM_construct_end();
    ok = data_cb(params, data_cbarg);
  }
  end:
  BIO_free(in);
  CRYPTO_free(buf, "providers/implementations/encode_decode/decode_msblob2key.c", 202);
  ctx->desc->free_key(key);
  return ok;
}

c_fn static int msblob2key_export_object(void * vctx, const void * reference, size_t reference_sz, OSSL_CALLBACK * export_cb, void * export_cbarg) {
  struct msblob2key_ctx_st * ctx = vctx;
  OSSL_FUNC_keymgmt_export_fn * export = ossl_prov_get_keymgmt_export(ctx->desc->fns);
  void * keydata;
  if (reference_sz == (sizeof((keydata))) && export != ((void *)0)) {
    int selection = ctx->selection;
    if (selection == 0)
      selection = ((1 | 2) | (4 | 128));
    keydata = *(void * *)reference;
    return export(keydata, selection, export_cb, export_cbarg);
  }
  return 0;
}

c_fn static void * dsa_decode_key(const unsigned char * * in, unsigned int bitlen, int ispub) {
  return ossl_b2i_DSA_after_header(in, bitlen, ispub);
}

c_fn static void dsa_free(void * key) {
  DSA_free(key);
}

c_fn static void * rsa_decode_key(const unsigned char * * in, unsigned int bitlen, int ispub) {
  return ossl_b2i_RSA_after_header(in, bitlen, ispub);
}

c_fn static void rsa_adjust(void * key, struct msblob2key_ctx_st * ctx) {
  ossl_rsa_set0_libctx(key, ossl_prov_ctx_get0_libctx((ctx->provctx)));
}

c_fn static void rsa_free(void * key) {
  RSA_free(key);
}

c_global static const struct keytype_desc_st mstype2dsa_desc = { 116, "DSA", ossl_dsa_keymgmt_functions, dsa_decode_key, dsa_decode_key, ((void *)0), dsa_free };

c_proto static void * msblob2dsa_newctx(void * arg0);

c_fn static void * msblob2dsa_newctx(void * provctx) {
  return msblob2key_newctx(provctx, &mstype2dsa_desc);
}

c_global const OSSL_DISPATCH ossl_msblob_to_dsa_decoder_functions[6] = { { 1, (void (*)(void))msblob2dsa_newctx }, { 2, (void (*)(void))msblob2key_freectx }, { 10, (void (*)(void))msblob2key_does_selection }, { 11, (void (*)(void))msblob2key_decode }, { 20, (void (*)(void))msblob2key_export_object }, { 0, ((void *)0) } };

c_global static const struct keytype_desc_st mstype2rsa_desc = { 6, "RSA", ossl_rsa_keymgmt_functions, rsa_decode_key, rsa_decode_key, rsa_adjust, rsa_free };

c_proto static void * msblob2rsa_newctx(void * arg0);

c_fn static void * msblob2rsa_newctx(void * provctx) {
  return msblob2key_newctx(provctx, &mstype2rsa_desc);
}

c_global const OSSL_DISPATCH ossl_msblob_to_rsa_decoder_functions[6] = { { 1, (void (*)(void))msblob2rsa_newctx }, { 2, (void (*)(void))msblob2key_freectx }, { 10, (void (*)(void))msblob2key_does_selection }, { 11, (void (*)(void))msblob2key_decode }, { 20, (void (*)(void))msblob2key_export_object }, { 0, ((void *)0) } };

c_tu_end sourceTU

end OpenSSL.ProvidersImplementationsEncodeDecode.DecodeMsblob2key
