import C99.DSL

set_option maxRecDepth 2000000
set_option maxHeartbeats 0

namespace OpenSSL.ProvidersImplementationsStoremgmt.FileStoreAny2obj

open C99

c_tu_begin sourceTU "providers/implementations/storemgmt/file_store_any2obj.c"


c_typedef unsigned long size_t;

c_fwd struct bio_st;

c_typedef struct bio_st BIO;

c_fwd struct buf_mem_st;

c_typedef struct buf_mem_st BUF_MEM;

c_fwd struct ossl_lib_ctx_st;

c_typedef struct ossl_lib_ctx_st OSSL_LIB_CTX;

c_fwd struct ossl_dispatch_st;

c_typedef struct ossl_dispatch_st OSSL_DISPATCH;

c_fwd struct ossl_algorithm_st;

c_typedef struct ossl_algorithm_st OSSL_ALGORITHM;

c_fwd struct ossl_param_st;

c_typedef struct ossl_param_st OSSL_PARAM;

c_fwd struct ossl_core_handle_st;

c_typedef struct ossl_core_handle_st OSSL_CORE_HANDLE;

c_fwd struct ossl_core_bio_st;

c_typedef struct ossl_core_bio_st OSSL_CORE_BIO;

c_struct ossl_dispatch_st {
  int function_id;
  void (*function)(void);
};

c_struct ossl_algorithm_st {
  const char * algorithm_names;
  const char * property_definition;
  const OSSL_DISPATCH * implementation;
  const char * algorithm_description;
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

c_global extern const char *const OSSL_OBJECT_PARAM_data;

c_global extern const char *const OSSL_OBJECT_PARAM_data_structure;

c_global extern const char *const OSSL_OBJECT_PARAM_data_type;

c_global extern const char *const OSSL_OBJECT_PARAM_input_type;

c_global extern const char *const OSSL_OBJECT_PARAM_type;

c_fwd struct bio_method_st;

c_typedef struct bio_method_st BIO_METHOD;

c_proto int BIO_free(BIO * a);

c_proto int BIO_read(BIO * b, void * data, int dlen);

c_proto int BIO_read_ex(BIO * b, void * data, size_t dlen, size_t * readbytes);

c_struct buf_mem_st {
  size_t length;
  char * data;
  size_t max;
  unsigned long flags;
};

c_proto BUF_MEM * BUF_MEM_new(void);

c_proto void BUF_MEM_free(BUF_MEM * a);

c_proto size_t BUF_MEM_grow(BUF_MEM * str, size_t len);

c_proto void ERR_new(void);

c_proto void ERR_set_debug(const char * file, int line, const char * func);

c_proto void ERR_set_error(int lib, int reason, const char * fmt, ...);

c_proto int ERR_set_mark(void);

c_proto int ERR_pop_to_mark(void);

c_pp "extern void * memset(void *, int, size_t) __attribute__((nothrow, nonnull(1)));"
c_proto extern void * memset(void * __s, int __c, size_t __n);

c_pp "extern int strcmp(const char *, const char *) __attribute__((nothrow, pure, nonnull(1, 2)));"
c_proto extern int strcmp(const char * __s1, const char * __s2);

c_proto int asn1_d2i_read_bio(BIO * in, BUF_MEM * * pb);

c_proto int ossl_do_blob_header(const unsigned char * * in, unsigned int length, unsigned int * pmagic, unsigned int * pbitlen, int * pisdss, int * pispub);

c_proto unsigned int ossl_blob_length(unsigned int bitlen, int isdss, int ispub);

c_proto int ossl_do_PVK_header(const unsigned char * * in, unsigned int length, int skip_magic, int * isdss, unsigned int * psaltlen, unsigned int * pkeylen);

c_struct prov_ctx_st {
  const OSSL_CORE_HANDLE * handle;
  OSSL_LIB_CTX * libctx;
  BIO_METHOD * corebiometh;
  OSSL_FUNC_core_get_params_fn * core_get_params;
};

c_typedef struct prov_ctx_st PROV_CTX;

c_proto BIO * ossl_bio_new_from_core_bio(PROV_CTX * provctx, OSSL_CORE_BIO * corebio);

c_pp "__attribute__((unused))"
c_global static const OSSL_PARAM any2obj_set_ctx_params_list[2] = { { (("data-structure")), (4), ((((void *)0))), (0), ((size_t)-1) }, { ((void *)0), 0, ((void *)0), 0, 0 } };

c_struct any2obj_set_ctx_params_st {
  OSSL_PARAM * datastruct;
};

c_pp "__attribute__((unused))"
c_fn static int any2obj_set_ctx_params_decoder(const OSSL_PARAM * p, struct any2obj_set_ctx_params_st * r) {
  const char * s;
  memset(r, 0, (sizeof((*r))));
  if (p != ((void *)0))
    for (; (s = p->key) != ((void *)0); p++) {
      if (OSSL_PARAM_is_internal_name(s))
        switch (s == OSSL_OBJECT_PARAM_data_structure ? 1998 : -1) {
        default:
          break;
        case 1998:
          goto ossl_object_param_data_structure;
        }
      if (__builtin_expect(!!(strcmp("data-structure", s + 0) == 0), 1)) {
        ossl_object_param_data_structure:
        if (__builtin_expect(!!(r->datastruct != ((void *)0)), 0)) {
          (ERR_new(), ERR_set_debug("./providers/implementations/storemgmt/file_store_any2obj.inc", 55, __func__), ERR_set_error)(57, 252, "param %s is repeated", s);
          return 0;
        }
        r->datastruct = (OSSL_PARAM *)p;
      }
    }
  return 1;
}

c_proto static void * any2obj_newctx(void * arg0);

c_proto static void any2obj_freectx(void * arg0);

c_struct any2obj_ctx_st {
  PROV_CTX * provctx;
  char data_structure[32];
};

c_fn static void * any2obj_newctx(void * provctx) {
  struct any2obj_ctx_st * ctx = CRYPTO_zalloc((sizeof((*ctx))), "providers/implementations/storemgmt/file_store_any2obj.c", 59);
  if (ctx != ((void *)0))
    ctx->provctx = provctx;
  return ctx;
}

c_fn static void any2obj_freectx(void * ctx) {
  CRYPTO_free(ctx, "providers/implementations/storemgmt/file_store_any2obj.c", 68);
}

c_fn static int any2obj_set_ctx_params(void * vctx, const OSSL_PARAM * params) {
  struct any2obj_ctx_st * ctx = vctx;
  struct any2obj_set_ctx_params_st p;
  char * str;
  if (ctx == ((void *)0) || !any2obj_set_ctx_params_decoder(params, &p))
    return 0;
  str = ctx->data_structure;
  if (p.datastruct != ((void *)0) && !OSSL_PARAM_get_utf8_string(p.datastruct, &str, (sizeof((ctx->data_structure)))))
    return 0;
  return 1;
}

c_fn static const OSSL_PARAM * any2obj_settable_ctx_params(void * provctx) {
  return any2obj_set_ctx_params_list;
}

c_fn static int any2obj_decode_final(void * vctx, int objtype, const char * input_type, const char * data_type, BUF_MEM * mem, OSSL_CALLBACK * data_cb, void * data_cbarg) {
  struct any2obj_ctx_st * ctx = vctx;
  int ok = 1;
  if (mem != ((void *)0)) {
    OSSL_PARAM params[6];
    OSSL_PARAM * p = params;
    if (data_type != ((void *)0))
      *p++ = OSSL_PARAM_construct_utf8_string(OSSL_OBJECT_PARAM_data_type, (char *)data_type, 0);
    if (input_type != ((void *)0))
      *p++ = OSSL_PARAM_construct_utf8_string(OSSL_OBJECT_PARAM_input_type, (char *)input_type, 0);
    if (*ctx->data_structure != '\x00')
      *p++ = OSSL_PARAM_construct_utf8_string(OSSL_OBJECT_PARAM_data_structure, (char *)ctx->data_structure, 0);
    *p++ = OSSL_PARAM_construct_int(OSSL_OBJECT_PARAM_type, &objtype);
    *p++ = OSSL_PARAM_construct_octet_string(OSSL_OBJECT_PARAM_data, mem->data, mem->length);
    *p = OSSL_PARAM_construct_end();
    ok = data_cb(params, data_cbarg);
    BUF_MEM_free(mem);
  }
  return ok;
}

c_proto static int der2obj_decode(void * arg0, OSSL_CORE_BIO * arg1, int arg2, OSSL_CALLBACK * arg3, void * arg4, OSSL_PASSPHRASE_CALLBACK * arg5, void * arg6);

c_fn static int der2obj_decode(void * vctx, OSSL_CORE_BIO * cin, int selection, OSSL_CALLBACK * data_cb, void * data_cbarg, OSSL_PASSPHRASE_CALLBACK * pw_cb, void * pw_cbarg) {
  struct any2obj_ctx_st * ctx = vctx;
  BIO * in = ossl_bio_new_from_core_bio(ctx->provctx, cin);
  BUF_MEM * mem = ((void *)0);
  int ok;
  if (in == ((void *)0))
    return 0;
  ERR_set_mark();
  ok = (asn1_d2i_read_bio(in, &mem) >= 0);
  ERR_pop_to_mark();
  if (!ok && mem != ((void *)0)) {
    BUF_MEM_free(mem);
    mem = ((void *)0);
  }
  BIO_free(in);
  return any2obj_decode_final(ctx, 0, ((void *)0), ((void *)0), mem, data_cb, data_cbarg);
}

c_proto static int msblob2obj_decode(void * arg0, OSSL_CORE_BIO * arg1, int arg2, OSSL_CALLBACK * arg3, void * arg4, OSSL_PASSPHRASE_CALLBACK * arg5, void * arg6);

c_fn static int msblob2obj_decode(void * vctx, OSSL_CORE_BIO * cin, int selection, OSSL_CALLBACK * data_cb, void * data_cbarg, OSSL_PASSPHRASE_CALLBACK * pw_cb, void * pw_cbarg) {
  struct any2obj_ctx_st * ctx = vctx;
  BIO * in = ossl_bio_new_from_core_bio(ctx->provctx, cin);
  BUF_MEM * mem = ((void *)0);
  size_t mem_len = 0;
  size_t mem_want;
  const unsigned char * p;
  unsigned int bitlen;
  unsigned int magic;
  int isdss = -1;
  int ispub = -1;
  int ok = 0;
  if (in == ((void *)0))
    goto err;
  mem_want = 16;
  if ((mem = BUF_MEM_new()) == ((void *)0) || !BUF_MEM_grow(mem, mem_want)) {
    (ERR_new(), ERR_set_debug("providers/implementations/storemgmt/file_store_any2obj.c", 176, __func__), ERR_set_error)((9), ((7 | (2 << 18L))), ((void *)0));
    goto err;
  }
  ERR_set_mark();
  ok = BIO_read(in, &mem->data[0], (int)mem_want) == (int)mem_want;
  mem_len += mem_want;
  ERR_pop_to_mark();
  if (!ok)
    goto next;
  ERR_set_mark();
  p = (unsigned char *)&mem->data[0];
  ok = ossl_do_blob_header(&p, 16, &magic, &bitlen, &isdss, &ispub) > 0;
  ERR_pop_to_mark();
  if (!ok)
    goto next;
  ok = 0;
  mem_want = ossl_blob_length(bitlen, isdss, ispub);
  if (mem_want > 102400) {
    goto next;
  }
  if (!BUF_MEM_grow(mem, mem_len + mem_want)) {
    (ERR_new(), ERR_set_debug("providers/implementations/storemgmt/file_store_any2obj.c", 201, __func__), ERR_set_error)((9), ((7 | (2 << 18L))), ((void *)0));
    goto err;
  }
  ERR_set_mark();
  ok = BIO_read(in, &mem->data[mem_len], (int)mem_want) == (int)mem_want;
  mem_len += mem_want;
  ERR_pop_to_mark();
  next:
  BIO_free(in);
  if (!ok && mem != ((void *)0)) {
    BUF_MEM_free(mem);
    mem = ((void *)0);
  }
  return any2obj_decode_final(ctx, 2, "msblob", isdss ? "DSA" : "RSA", mem, data_cb, data_cbarg);
  err:
  BIO_free(in);
  BUF_MEM_free(mem);
  return 0;
}

c_proto static int pvk2obj_decode(void * arg0, OSSL_CORE_BIO * arg1, int arg2, OSSL_CALLBACK * arg3, void * arg4, OSSL_PASSPHRASE_CALLBACK * arg5, void * arg6);

c_fn static int pvk2obj_decode(void * vctx, OSSL_CORE_BIO * cin, int selection, OSSL_CALLBACK * data_cb, void * data_cbarg, OSSL_PASSPHRASE_CALLBACK * pw_cb, void * pw_cbarg) {
  struct any2obj_ctx_st * ctx = vctx;
  BIO * in = ossl_bio_new_from_core_bio(ctx->provctx, cin);
  BUF_MEM * mem = ((void *)0);
  size_t mem_len = 0;
  size_t mem_want;
  const unsigned char * p;
  unsigned int saltlen;
  unsigned int keylen;
  int ok = 0;
  int isdss = -1;
  if (in == ((void *)0))
    goto err;
  mem_want = 24;
  if ((mem = BUF_MEM_new()) == ((void *)0) || !BUF_MEM_grow(mem, mem_want)) {
    (ERR_new(), ERR_set_debug("providers/implementations/storemgmt/file_store_any2obj.c", 248, __func__), ERR_set_error)((9), ((7 | (2 << 18L))), ((void *)0));
    goto err;
  }
  ERR_set_mark();
  ok = BIO_read(in, &mem->data[0], (int)mem_want) == (int)mem_want;
  mem_len += mem_want;
  ERR_pop_to_mark();
  if (!ok)
    goto next;
  ERR_set_mark();
  p = (unsigned char *)&mem->data[0];
  ok = ossl_do_PVK_header(&p, 24, 0, &isdss, &saltlen, &keylen) > 0;
  ERR_pop_to_mark();
  if (!ok)
    goto next;
  ok = 0;
  mem_want = saltlen + keylen;
  if (!BUF_MEM_grow(mem, mem_len + mem_want)) {
    (ERR_new(), ERR_set_debug("providers/implementations/storemgmt/file_store_any2obj.c", 269, __func__), ERR_set_error)((9), ((7 | (2 << 18L))), ((void *)0));
    goto err;
  }
  ERR_set_mark();
  ok = BIO_read(in, &mem->data[mem_len], (int)mem_want) == (int)mem_want;
  mem_len += mem_want;
  ERR_pop_to_mark();
  next:
  BIO_free(in);
  if (!ok && mem != ((void *)0)) {
    BUF_MEM_free(mem);
    mem = ((void *)0);
  }
  return any2obj_decode_final(ctx, 2, "pvk", ok ? (isdss ? "DSA" : "RSA") : ((void *)0), mem, data_cb, data_cbarg);
  err:
  BIO_free(in);
  BUF_MEM_free(mem);
  return 0;
}

c_proto static int raw2obj_decode(void * arg0, OSSL_CORE_BIO * arg1, int arg2, OSSL_CALLBACK * arg3, void * arg4, OSSL_PASSPHRASE_CALLBACK * arg5, void * arg6);

c_fn static int raw2obj_decode(void * vctx, OSSL_CORE_BIO * cin, int selection, OSSL_CALLBACK * data_cb, void * data_cbarg, OSSL_PASSPHRASE_CALLBACK * pw_cb, void * pw_cbarg) {
  struct any2obj_ctx_st * ctx = vctx;
  BIO * in = ossl_bio_new_from_core_bio(ctx->provctx, cin);
  BUF_MEM * mem = ((void *)0);
  size_t len = 0;
  size_t max_len = 2048;
  int ok = 0;
  if (in == ((void *)0))
    goto err;
  if ((mem = BUF_MEM_new()) == ((void *)0) || BUF_MEM_grow(mem, max_len) == 0) {
    (ERR_new(), ERR_set_debug("providers/implementations/storemgmt/file_store_any2obj.c", 327, __func__), ERR_set_error)((9), ((7 | (2 << 18L))), ((void *)0));
    goto err;
  }
  ok = BIO_read_ex(in, &mem->data[0], max_len, &len);
  if (ok == 0) {
    (ERR_new(), ERR_set_debug("providers/implementations/storemgmt/file_store_any2obj.c", 333, __func__), ERR_set_error)((32), ((32 | (2 << 18L))), ((void *)0));
    goto err;
  }
  if (len == 0) {
    (ERR_new(), ERR_set_debug("providers/implementations/storemgmt/file_store_any2obj.c", 338, __func__), ERR_set_error)((9), ((268 | (2 << 18L))), ((void *)0));
    goto err;
  }
  BIO_free(in);
  in = ((void *)0);
  if (BUF_MEM_grow(mem, len) != len) {
    (ERR_new(), ERR_set_debug("providers/implementations/storemgmt/file_store_any2obj.c", 346, __func__), ERR_set_error)((9), ((7 | (2 << 18L))), ((void *)0));
    goto err;
  }
  return any2obj_decode_final(ctx, 5, "raw", "SKEY", mem, data_cb, data_cbarg);
  err:
  BIO_free(in);
  BUF_MEM_free(mem);
  return 0;
}

c_global static const OSSL_DISPATCH der_to_obj_decoder_functions[6] = { { 1, (void (*)(void))any2obj_newctx }, { 2, (void (*)(void))any2obj_freectx }, { 11, (void (*)(void))der2obj_decode }, { 6, (void (*)(void))any2obj_settable_ctx_params }, { 5, (void (*)(void))any2obj_set_ctx_params }, { 0, ((void *)0) } };

c_global static const OSSL_DISPATCH msblob_to_obj_decoder_functions[6] = { { 1, (void (*)(void))any2obj_newctx }, { 2, (void (*)(void))any2obj_freectx }, { 11, (void (*)(void))msblob2obj_decode }, { 6, (void (*)(void))any2obj_settable_ctx_params }, { 5, (void (*)(void))any2obj_set_ctx_params }, { 0, ((void *)0) } };

c_global static const OSSL_DISPATCH pvk_to_obj_decoder_functions[6] = { { 1, (void (*)(void))any2obj_newctx }, { 2, (void (*)(void))any2obj_freectx }, { 11, (void (*)(void))pvk2obj_decode }, { 6, (void (*)(void))any2obj_settable_ctx_params }, { 5, (void (*)(void))any2obj_set_ctx_params }, { 0, ((void *)0) } };

c_global static const OSSL_DISPATCH raw_to_obj_decoder_functions[6] = { { 1, (void (*)(void))any2obj_newctx }, { 2, (void (*)(void))any2obj_freectx }, { 11, (void (*)(void))raw2obj_decode }, { 6, (void (*)(void))any2obj_settable_ctx_params }, { 5, (void (*)(void))any2obj_set_ctx_params }, { 0, ((void *)0) } };

c_global const OSSL_ALGORITHM ossl_any_to_obj_algorithm[5] = { { "obj", "input=DER", der_to_obj_decoder_functions }, { "obj", "input=MSBLOB", msblob_to_obj_decoder_functions }, { "obj", "input=PVK", pvk_to_obj_decoder_functions }, { "obj", "input=RAW", raw_to_obj_decoder_functions }, { ((void *)0) } };

c_tu_end sourceTU

end OpenSSL.ProvidersImplementationsStoremgmt.FileStoreAny2obj
