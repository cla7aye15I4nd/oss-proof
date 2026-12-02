import C99.DSL

set_option maxRecDepth 2000000
set_option maxHeartbeats 0

namespace OpenSSL.CryptoEncodeDecode.EncoderLib

open C99

c_tu_begin sourceTU "crypto/encode_decode/encoder_lib.c"


c_typedef int __int32_t;

c_typedef unsigned long __uint64_t;

c_typedef long __off_t;

c_typedef long __off64_t;

c_pp "extern const __int32_t ** __ctype_tolower_loc(void) __attribute__((nothrow, const));"
c_proto extern const __int32_t * * __ctype_tolower_loc(void);

c_pp "extern int tolower(int) __attribute__((nothrow));"
c_proto extern int tolower(int __c);

c_pp "extern inline int tolower(int) __attribute__((gnu_inline, nothrow));"
c_pp "extern inline __attribute__((gnu_inline)) int tolower(int __c) {"
c_pp "  return __c >= -128 && __c < 256 ? (*__ctype_tolower_loc())[__c] : __c;"
c_pp "}"

c_typedef __uint64_t uint64_t;

c_typedef unsigned long size_t;

c_global extern const char *const OSSL_OBJECT_PARAM_data;

c_global extern const char *const OSSL_OBJECT_PARAM_data_structure;

c_global extern const char *const OSSL_OBJECT_PARAM_data_type;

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

c_proto int OPENSSL_sk_push(OPENSSL_STACK * st, const void * data);

c_fwd struct ossl_provider_st;

c_typedef struct ossl_provider_st OSSL_PROVIDER;

c_fwd struct bio_st;

c_typedef struct bio_st BIO;

c_fwd struct bignum_st;

c_typedef struct bignum_st BIGNUM;

c_fwd struct buf_mem_st;

c_typedef struct buf_mem_st BUF_MEM;

c_fwd struct ui_method_st;

c_typedef struct ui_method_st UI_METHOD;

c_fwd struct ossl_lib_ctx_st;

c_typedef struct ossl_lib_ctx_st OSSL_LIB_CTX;

c_fwd struct ossl_dispatch_st;

c_typedef struct ossl_dispatch_st OSSL_DISPATCH;

c_fwd struct ossl_algorithm_st;

c_typedef struct ossl_algorithm_st OSSL_ALGORITHM;

c_fwd struct ossl_param_st;

c_typedef struct ossl_param_st OSSL_PARAM;

c_typedef_fn int pem_password_cb(char *, int, int, void *);

c_fwd struct ossl_encoder_st;

c_typedef struct ossl_encoder_st OSSL_ENCODER;

c_fwd struct ossl_encoder_ctx_st;

c_typedef struct ossl_encoder_ctx_st OSSL_ENCODER_CTX;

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

c_typedef_fn int OSSL_PASSPHRASE_CALLBACK(char *, size_t, size_t *, const OSSL_PARAM *, void *);

c_proto int OPENSSL_strcasecmp(const char * s1, const char * s2);

c_pp "void * CRYPTO_zalloc(size_t, const char *, int) __attribute__((malloc));"
c_proto void * CRYPTO_zalloc(size_t num, const char * file, int line);

c_proto void CRYPTO_free(void * ptr, const char * file, int line);

c_fwd union bio_addr_st;

c_typedef union bio_addr_st BIO_ADDR;

c_fwd struct bio_method_st;

c_typedef struct bio_method_st BIO_METHOD;

c_typedef_fn int BIO_info_cb(BIO *, int, int);

c_struct bio_msg_st {
  void * data;
  size_t data_len;
  BIO_ADDR * peer;
  BIO_ADDR * local;
  uint64_t flags;
};

c_typedef struct bio_msg_st BIO_MSG;

c_proto const BIO_METHOD * BIO_s_file(void);

c_proto BIO * BIO_new(const BIO_METHOD * type);

c_proto int BIO_free(BIO * a);

c_proto long BIO_ctrl(BIO * bp, int cmd, long larg, void * parg);

c_proto const BIO_METHOD * BIO_s_mem(void);

c_proto int BIO_printf(BIO * bio, const char * format, ...);

c_proto int OSSL_ENCODER_up_ref(OSSL_ENCODER * encoder);

c_proto void OSSL_ENCODER_free(OSSL_ENCODER * encoder);

c_proto const OSSL_PROVIDER * OSSL_ENCODER_get0_provider(const OSSL_ENCODER * encoder);

c_proto const char * OSSL_ENCODER_get0_properties(const OSSL_ENCODER * encoder);

c_proto const char * OSSL_ENCODER_get0_name(const OSSL_ENCODER * kdf);

c_proto int OSSL_ENCODER_is_a(const OSSL_ENCODER * encoder, const char * name);

c_proto int OSSL_ENCODER_CTX_get_num_encoders(OSSL_ENCODER_CTX * ctx);

c_fwd struct ossl_encoder_instance_st;

c_typedef struct ossl_encoder_instance_st OSSL_ENCODER_INSTANCE;

c_proto OSSL_ENCODER * OSSL_ENCODER_INSTANCE_get_encoder(OSSL_ENCODER_INSTANCE * encoder_inst);

c_proto void * OSSL_ENCODER_INSTANCE_get_encoder_ctx(OSSL_ENCODER_INSTANCE * encoder_inst);

c_proto const char * OSSL_ENCODER_INSTANCE_get_output_type(OSSL_ENCODER_INSTANCE * encoder_inst);

c_proto const char * OSSL_ENCODER_INSTANCE_get_output_structure(OSSL_ENCODER_INSTANCE * encoder_inst);

c_typedef_fn const void * OSSL_ENCODER_CONSTRUCT(OSSL_ENCODER_INSTANCE *, void *);

c_typedef_fn void OSSL_ENCODER_CLEANUP(void *);

c_proto int OSSL_ENCODER_to_bio(OSSL_ENCODER_CTX * ctx, BIO * out);

c_struct buf_mem_st {
  size_t length;
  char * data;
  size_t max;
  unsigned long flags;
};

c_typedef unsigned long BN_ULONG;

c_proto int BN_is_zero(const BIGNUM * a);

c_proto int BN_num_bits(const BIGNUM * a);

c_proto int BN_is_negative(const BIGNUM * b);

c_proto char * BN_bn2hex(const BIGNUM * a);

c_proto OSSL_PARAM OSSL_PARAM_construct_utf8_string(const char * key, char * buf, size_t bsize);

c_proto OSSL_PARAM OSSL_PARAM_construct_octet_string(const char * key, void * buf, size_t bsize);

c_proto OSSL_PARAM OSSL_PARAM_construct_end(void);

c_proto void * OSSL_PROVIDER_get0_provider_ctx(const OSSL_PROVIDER * prov);

c_proto BN_ULONG * bn_get_words(const BIGNUM * a);

c_struct bio_method_st {
  int type;
  char * name;
  int (*bwrite)(BIO *, const char *, size_t, size_t *);
  int (*bwrite_old)(BIO *, const char *, int);
  int (*bread)(BIO *, char *, size_t, size_t *);
  int (*bread_old)(BIO *, char *, int);
  int (*bputs)(BIO *, const char *);
  int (*bgets)(BIO *, char *, int);
  long (*ctrl)(BIO *, int, long, void *);
  int (*create)(BIO *);
  int (*destroy)(BIO *);
  long (*callback_ctrl)(BIO *, int, BIO_info_cb *);
  int (*bsendmmsg)(BIO *, BIO_MSG *, size_t, size_t, uint64_t, size_t *);
  int (*brecvmmsg)(BIO *, BIO_MSG *, size_t, size_t, uint64_t, size_t *);
};

c_proto OSSL_CORE_BIO * ossl_core_bio_new_from_bio(BIO * bio);

c_proto int ossl_core_bio_free(OSSL_CORE_BIO * cb);

c_pp "extern void * memcpy(void *restrict, const void *restrict, size_t) __attribute__((nothrow, nonnull(1, 2)));"
c_proto extern void * memcpy(void * __dest, const void * __src, size_t __n);

c_pp "extern void * memset(void *, int, size_t) __attribute__((nothrow, nonnull(1)));"
c_proto extern void * memset(void * __s, int __c, size_t __n);

c_typedef_fn void * OSSL_FUNC_encoder_newctx_fn(void *);

c_typedef_fn void OSSL_FUNC_encoder_freectx_fn(void *);

c_typedef_fn int OSSL_FUNC_encoder_get_params_fn(OSSL_PARAM *);

c_typedef_fn const OSSL_PARAM * OSSL_FUNC_encoder_gettable_params_fn(void *);

c_typedef_fn int OSSL_FUNC_encoder_set_ctx_params_fn(void *, const OSSL_PARAM *);

c_typedef_fn const OSSL_PARAM * OSSL_FUNC_encoder_settable_ctx_params_fn(void *);

c_typedef_fn int OSSL_FUNC_encoder_does_selection_fn(void *, int);

c_typedef_fn int OSSL_FUNC_encoder_encode_fn(void *, OSSL_CORE_BIO *, const void *, const OSSL_PARAM *, int, OSSL_PASSPHRASE_CALLBACK *, void *);

c_typedef_fn void * OSSL_FUNC_encoder_import_object_fn(void *, int, const OSSL_PARAM *);

c_typedef_fn void OSSL_FUNC_encoder_free_object_fn(void *);

c_struct ffc_params_st {
  BIGNUM * p;
  BIGNUM * q;
  BIGNUM * g;
  BIGNUM * j;
  unsigned char * seed;
  size_t seedlen;
  int pcounter;
  int nid;
  int gindex;
  int h;
  unsigned int flags;
  const char * mdname;
  const char * mdprops;
  int keylength;
};

c_typedef struct ffc_params_st FFC_PARAMS;

c_fwd struct dh_named_group_st;

c_typedef struct dh_named_group_st DH_NAMED_GROUP;

c_proto const DH_NAMED_GROUP * ossl_ffc_uid_to_dh_named_group(int uid);

c_proto const char * ossl_ffc_named_group_get_name(const DH_NAMED_GROUP * arg0);

c_proto OSSL_LIB_CTX * ossl_provider_libctx(const OSSL_PROVIDER * prov);

c_proto int ossl_bio_print_labeled_bignum(BIO * out, const char * label, const BIGNUM * bn);

c_proto int ossl_bio_print_labeled_buf(BIO * out, const char * label, const unsigned char * buf, size_t buflen);

c_proto void ERR_new(void);

c_proto void ERR_set_debug(const char * file, int line, const char * func);

c_proto void ERR_set_error(int lib, int reason, const char * fmt, ...);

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

c_proto int ossl_pw_passphrase_callback_enc(char * arg0, size_t arg1, size_t * arg2, const OSSL_PARAM * arg3, void * arg4);

c_fwd struct ossl_property_list_st;

c_typedef struct ossl_property_list_st OSSL_PROPERTY_LIST;

c_fwd struct ossl_property_definition_st;

c_typedef struct ossl_property_definition_st OSSL_PROPERTY_DEFINITION;

c_proto const OSSL_PROPERTY_DEFINITION * ossl_property_find_property(const OSSL_PROPERTY_LIST * list, OSSL_LIB_CTX * libctx, const char * name);

c_proto const char * ossl_property_get_string_value(OSSL_LIB_CTX * libctx, const OSSL_PROPERTY_DEFINITION * prop);

c_typedef struct {
  _Atomic(int) val;
} CRYPTO_REF_COUNT;

c_struct ossl_endecode_base_st {
  OSSL_PROVIDER * prov;
  int id;
  int no_store;
  char * name;
  const OSSL_ALGORITHM * algodef;
  OSSL_PROPERTY_LIST * parsed_propdef;
  CRYPTO_REF_COUNT refcnt;
};

c_struct ossl_encoder_st {
  struct ossl_endecode_base_st base;
  OSSL_FUNC_encoder_newctx_fn * newctx;
  OSSL_FUNC_encoder_freectx_fn * freectx;
  OSSL_FUNC_encoder_get_params_fn * get_params;
  OSSL_FUNC_encoder_gettable_params_fn * gettable_params;
  OSSL_FUNC_encoder_set_ctx_params_fn * set_ctx_params;
  OSSL_FUNC_encoder_settable_ctx_params_fn * settable_ctx_params;
  OSSL_FUNC_encoder_does_selection_fn * does_selection;
  OSSL_FUNC_encoder_encode_fn * encode;
  OSSL_FUNC_encoder_import_object_fn * import_object;
  OSSL_FUNC_encoder_free_object_fn * free_object;
};

c_struct ossl_encoder_instance_st {
  OSSL_ENCODER * encoder;
  void * encoderctx;
  const char * output_type;
  const char * output_structure;
};

c_fwd struct stack_st_OSSL_ENCODER_INSTANCE;

c_typedef void (*sk_OSSL_ENCODER_INSTANCE_freefunc)(OSSL_ENCODER_INSTANCE *);

c_typedef OSSL_ENCODER_INSTANCE * (*sk_OSSL_ENCODER_INSTANCE_copyfunc)(const OSSL_ENCODER_INSTANCE *);

c_fn static inline void sk_OSSL_ENCODER_INSTANCE_freefunc_thunk(OPENSSL_sk_freefunc freefunc_arg, void * ptr) {
  sk_OSSL_ENCODER_INSTANCE_freefunc freefunc = (sk_OSSL_ENCODER_INSTANCE_freefunc)freefunc_arg;
  freefunc((OSSL_ENCODER_INSTANCE *)ptr);
}

c_fn static inline void * sk_OSSL_ENCODER_INSTANCE_copyfunc_thunk(OPENSSL_sk_copyfunc copyfunc_arg, const void * ptr) {
  sk_OSSL_ENCODER_INSTANCE_copyfunc copyfunc = (sk_OSSL_ENCODER_INSTANCE_copyfunc)copyfunc_arg;
  return (void *)copyfunc((const OSSL_ENCODER_INSTANCE *)ptr);
}

c_fn static inline int sk_OSSL_ENCODER_INSTANCE_cmpfunc_thunk(int (*cmp)(const void *, const void *), const void * a, const void * b) {
  int (*realcmp)(const OSSL_ENCODER_INSTANCE *const *, const OSSL_ENCODER_INSTANCE *const *) = (int (*)(const OSSL_ENCODER_INSTANCE *const *, const OSSL_ENCODER_INSTANCE *const *))(cmp);
  const OSSL_ENCODER_INSTANCE *const * at = (const OSSL_ENCODER_INSTANCE *const *)a;
  const OSSL_ENCODER_INSTANCE *const * bt = (const OSSL_ENCODER_INSTANCE *const *)b;
  return realcmp(at, bt);
}

c_pp "__attribute__((unused))"
c_fn static inline int sk_OSSL_ENCODER_INSTANCE_num(const struct stack_st_OSSL_ENCODER_INSTANCE * sk) {
  return OPENSSL_sk_num((const OPENSSL_STACK *)sk);
}

c_pp "__attribute__((unused))"
c_fn static inline OSSL_ENCODER_INSTANCE * sk_OSSL_ENCODER_INSTANCE_value(const struct stack_st_OSSL_ENCODER_INSTANCE * sk, int idx) {
  return (OSSL_ENCODER_INSTANCE *)OPENSSL_sk_value((const OPENSSL_STACK *)sk, idx);
}

c_pp "__attribute__((unused))"
c_fn static inline struct stack_st_OSSL_ENCODER_INSTANCE * sk_OSSL_ENCODER_INSTANCE_new_null(void) {
  OPENSSL_STACK * ret = OPENSSL_sk_new_null();
  OPENSSL_sk_freefunc_thunk f_thunk;
  f_thunk = (OPENSSL_sk_freefunc_thunk)sk_OSSL_ENCODER_INSTANCE_freefunc_thunk;
  OPENSSL_sk_set_cmp_thunks(ret, sk_OSSL_ENCODER_INSTANCE_cmpfunc_thunk);
  OPENSSL_sk_set_copy_thunks(ret, sk_OSSL_ENCODER_INSTANCE_copyfunc_thunk);
  return (struct stack_st_OSSL_ENCODER_INSTANCE *)OPENSSL_sk_set_thunks(ret, f_thunk);
}

c_pp "__attribute__((unused))"
c_fn static inline int sk_OSSL_ENCODER_INSTANCE_push(struct stack_st_OSSL_ENCODER_INSTANCE * sk, OSSL_ENCODER_INSTANCE * ptr) {
  return OPENSSL_sk_push((OPENSSL_STACK *)sk, (const void *)ptr);
}

c_proto void ossl_encoder_instance_free(OSSL_ENCODER_INSTANCE * encoder_inst);

c_struct ossl_encoder_ctx_st {
  int selection;
  const char * output_type;
  const char * output_structure;
  struct stack_st_OSSL_ENCODER_INSTANCE * encoder_insts;
  OSSL_ENCODER_CONSTRUCT * construct;
  OSSL_ENCODER_CLEANUP * cleanup;
  void * construct_data;
  struct ossl_passphrase_data_st pwdata;
  int frozen;
};

c_proto const OSSL_PROPERTY_LIST * ossl_encoder_parsed_properties(const OSSL_ENCODER * encoder);

c_struct encoder_process_data_st {
  OSSL_ENCODER_CTX * ctx;
  BIO * bio;
  int current_encoder_inst_index;
  int level;
  OSSL_ENCODER_INSTANCE * next_encoder_inst;
  int count_output_structure;
  OSSL_ENCODER_INSTANCE * prev_encoder_inst;
  unsigned char * running_output;
  size_t running_output_length;
  const char * data_type;
};

c_proto static int encoder_process(struct encoder_process_data_st * data);

c_fn int OSSL_ENCODER_to_bio(OSSL_ENCODER_CTX * ctx, BIO * out) {
  struct encoder_process_data_st data;
  memset(&data, 0, (sizeof((data))));
  data.ctx = ctx;
  data.bio = out;
  data.current_encoder_inst_index = OSSL_ENCODER_CTX_get_num_encoders(ctx);
  if (data.current_encoder_inst_index == 0) {
    (ERR_new(), ERR_set_debug("crypto/encode_decode/encoder_lib.c", 79, __func__), ERR_set_error)(59, 101, "No encoders were found. For standard encoders you need at least one of the default or base providers available. Did you forget to load them?");
    return 0;
  }
  if (ctx->cleanup == ((void *)0) || ctx->construct == ((void *)0)) {
    (ERR_new(), ERR_set_debug("crypto/encode_decode/encoder_lib.c", 87, __func__), ERR_set_error)((59), ((261 | ((1 << 18L) | (2 << 18L)))), ((void *)0));
    return 0;
  }
  return encoder_process(&data) > 0;
}

c_fn static BIO * bio_from_file(FILE * fp) {
  BIO * b;
  if ((b = BIO_new(BIO_s_file())) == ((void *)0)) {
    (ERR_new(), ERR_set_debug("crypto/encode_decode/encoder_lib.c", 100, __func__), ERR_set_error)((59), ((7 | (2 << 18L))), ((void *)0));
    return ((void *)0);
  }
  BIO_ctrl(b, 106, 0, (char *)(fp));
  return b;
}

c_fn int OSSL_ENCODER_to_fp(OSSL_ENCODER_CTX * ctx, FILE * fp) {
  BIO * b = bio_from_file(fp);
  int ret = 0;
  if (b != ((void *)0))
    ret = OSSL_ENCODER_to_bio(ctx, b);
  BIO_free(b);
  return ret;
}

c_fn int OSSL_ENCODER_to_data(OSSL_ENCODER_CTX * ctx, unsigned char * * pdata, size_t * pdata_len) {
  BIO * out;
  BUF_MEM * buf = ((void *)0);
  int ret = 0;
  if (pdata_len == ((void *)0)) {
    (ERR_new(), ERR_set_debug("crypto/encode_decode/encoder_lib.c", 128, __func__), ERR_set_error)((59), ((258 | ((1 << 18L) | (2 << 18L)))), ((void *)0));
    return 0;
  }
  out = BIO_new(BIO_s_mem());
  if (out != ((void *)0) && OSSL_ENCODER_to_bio(ctx, out) && BIO_ctrl(out, 115, 0, (char *)(&buf)) > 0) {
    ret = 1;
    if (pdata != ((void *)0) && *pdata != ((void *)0)) {
      if (*pdata_len < buf->length)
        ret = 0;
      else
        *pdata_len -= buf->length;
    } else {
      *pdata_len = (size_t)buf->length;
    }
    if (ret) {
      if (pdata != ((void *)0)) {
        if (*pdata != ((void *)0)) {
          memcpy(*pdata, buf->data, buf->length);
          *pdata += buf->length;
        } else {
          *pdata = (unsigned char *)buf->data;
          buf->data = ((void *)0);
        }
      }
    }
  }
  BIO_free(out);
  return ret;
}

c_fn int OSSL_ENCODER_CTX_set_selection(OSSL_ENCODER_CTX * ctx, int selection) {
  if (ctx == ((void *)0)) {
    (ERR_new(), ERR_set_debug("crypto/encode_decode/encoder_lib.c", 174, __func__), ERR_set_error)((59), ((258 | ((1 << 18L) | (2 << 18L)))), ((void *)0));
    return 0;
  }
  if (ctx->frozen != 0) {
    (ERR_new(), ERR_set_debug("crypto/encode_decode/encoder_lib.c", 179, __func__), ERR_set_error)((59), ((257 | ((1 << 18L) | (2 << 18L)))), ((void *)0));
    return 0;
  }
  if (selection == 0) {
    (ERR_new(), ERR_set_debug("crypto/encode_decode/encoder_lib.c", 184, __func__), ERR_set_error)((59), ((262 | (2 << 18L))), ((void *)0));
    return 0;
  }
  ctx->selection = selection;
  return 1;
}

c_fn int OSSL_ENCODER_CTX_set_output_type(OSSL_ENCODER_CTX * ctx, const char * output_type) {
  if (ctx == ((void *)0) || output_type == ((void *)0)) {
    (ERR_new(), ERR_set_debug("crypto/encode_decode/encoder_lib.c", 196, __func__), ERR_set_error)((59), ((258 | ((1 << 18L) | (2 << 18L)))), ((void *)0));
    return 0;
  }
  if (ctx->frozen != 0) {
    (ERR_new(), ERR_set_debug("crypto/encode_decode/encoder_lib.c", 201, __func__), ERR_set_error)((59), ((257 | ((1 << 18L) | (2 << 18L)))), ((void *)0));
    return 0;
  }
  ctx->output_type = output_type;
  return 1;
}

c_fn int OSSL_ENCODER_CTX_set_output_structure(OSSL_ENCODER_CTX * ctx, const char * output_structure) {
  if (ctx == ((void *)0) || output_structure == ((void *)0)) {
    (ERR_new(), ERR_set_debug("crypto/encode_decode/encoder_lib.c", 213, __func__), ERR_set_error)((59), ((258 | ((1 << 18L) | (2 << 18L)))), ((void *)0));
    return 0;
  }
  if (ctx->frozen != 0) {
    (ERR_new(), ERR_set_debug("crypto/encode_decode/encoder_lib.c", 218, __func__), ERR_set_error)((59), ((257 | ((1 << 18L) | (2 << 18L)))), ((void *)0));
    return 0;
  }
  ctx->output_structure = output_structure;
  return 1;
}

c_fn static OSSL_ENCODER_INSTANCE * ossl_encoder_instance_new(OSSL_ENCODER * encoder, void * encoderctx) {
  OSSL_ENCODER_INSTANCE * encoder_inst = ((void *)0);
  const OSSL_PROVIDER * prov;
  OSSL_LIB_CTX * libctx;
  const OSSL_PROPERTY_LIST * props;
  const OSSL_PROPERTY_DEFINITION * prop;
  if (encoder == ((void *)0)) {
    (ERR_new(), ERR_set_debug("crypto/encode_decode/encoder_lib.c", 236, __func__), ERR_set_error)((59), ((258 | ((1 << 18L) | (2 << 18L)))), ((void *)0));
    return 0;
  }
  if ((encoder_inst = CRYPTO_zalloc((sizeof((*encoder_inst))), "crypto/encode_decode/encoder_lib.c", 240)) == ((void *)0))
    return 0;
  if (!OSSL_ENCODER_up_ref(encoder)) {
    (ERR_new(), ERR_set_debug("crypto/encode_decode/encoder_lib.c", 244, __func__), ERR_set_error)((59), ((259 | ((1 << 18L) | (2 << 18L)))), ((void *)0));
    goto err;
  }
  prov = OSSL_ENCODER_get0_provider(encoder);
  libctx = ossl_provider_libctx(prov);
  props = ossl_encoder_parsed_properties(encoder);
  if (props == ((void *)0)) {
    (ERR_new(), ERR_set_debug("crypto/encode_decode/encoder_lib.c", 252, __func__), ERR_set_error)(60, (270 | (2 << 18L)), "there are no property definitions with encoder %s", OSSL_ENCODER_get0_name(encoder));
    goto err;
  }
  prop = ossl_property_find_property(props, libctx, "output");
  encoder_inst->output_type = ossl_property_get_string_value(libctx, prop);
  if (encoder_inst->output_type == ((void *)0)) {
    (ERR_new(), ERR_set_debug("crypto/encode_decode/encoder_lib.c", 262, __func__), ERR_set_error)(60, (270 | (2 << 18L)), "the mandatory 'output' property is missing for encoder %s (properties: %s)", OSSL_ENCODER_get0_name(encoder), OSSL_ENCODER_get0_properties(encoder));
    goto err;
  }
  prop = ossl_property_find_property(props, libctx, "structure");
  if (prop != ((void *)0))
    encoder_inst->output_structure = ossl_property_get_string_value(libctx, prop);
  encoder_inst->encoder = encoder;
  encoder_inst->encoderctx = encoderctx;
  return encoder_inst;
  err:
  ossl_encoder_instance_free(encoder_inst);
  return ((void *)0);
}

c_fn void ossl_encoder_instance_free(OSSL_ENCODER_INSTANCE * encoder_inst) {
  if (encoder_inst != ((void *)0)) {
    if (encoder_inst->encoder != ((void *)0))
      encoder_inst->encoder->freectx(encoder_inst->encoderctx);
    encoder_inst->encoderctx = ((void *)0);
    OSSL_ENCODER_free(encoder_inst->encoder);
    encoder_inst->encoder = ((void *)0);
    CRYPTO_free(encoder_inst, "crypto/encode_decode/encoder_lib.c", 292);
  }
}

c_fn static int ossl_encoder_ctx_add_encoder_inst(OSSL_ENCODER_CTX * ctx, OSSL_ENCODER_INSTANCE * ei) {
  int ok;
  if (ctx->encoder_insts == ((void *)0) && (ctx->encoder_insts = sk_OSSL_ENCODER_INSTANCE_new_null()) == ((void *)0)) {
    (ERR_new(), ERR_set_debug("crypto/encode_decode/encoder_lib.c", 303, __func__), ERR_set_error)((59), ((15 | (2 << 18L))), ((void *)0));
    return 0;
  }
  ok = (sk_OSSL_ENCODER_INSTANCE_push(ctx->encoder_insts, ei) > 0);
  if (ok) {
    do {
      BIO * trc_out = ((void *)0);
      if (0) {
        BIO_printf(trc_out, "(ctx %p) Added encoder instance %p (encoder %p):\x0a    %s with %s\x0a", (void *)ctx, (void *)ei, (void *)ei->encoder, OSSL_ENCODER_get0_name(ei->encoder), OSSL_ENCODER_get0_properties(ei->encoder));
      }
    } while (0);
  }
  return ok;
}

c_fn int OSSL_ENCODER_CTX_add_encoder(OSSL_ENCODER_CTX * ctx, OSSL_ENCODER * encoder) {
  OSSL_ENCODER_INSTANCE * encoder_inst = ((void *)0);
  const OSSL_PROVIDER * prov = ((void *)0);
  void * encoderctx = ((void *)0);
  void * provctx = ((void *)0);
  if (ctx == ((void *)0) || encoder == ((void *)0)) {
    (ERR_new(), ERR_set_debug("crypto/encode_decode/encoder_lib.c", 331, __func__), ERR_set_error)((59), ((258 | ((1 << 18L) | (2 << 18L)))), ((void *)0));
    return 0;
  }
  if (ctx->frozen != 0) {
    (ERR_new(), ERR_set_debug("crypto/encode_decode/encoder_lib.c", 336, __func__), ERR_set_error)((59), ((257 | ((1 << 18L) | (2 << 18L)))), ((void *)0));
    return 0;
  }
  prov = OSSL_ENCODER_get0_provider(encoder);
  provctx = OSSL_PROVIDER_get0_provider_ctx(prov);
  if ((encoderctx = encoder->newctx(provctx)) == ((void *)0) || (encoder_inst = ossl_encoder_instance_new(encoder, encoderctx)) == ((void *)0))
    goto err;
  encoderctx = ((void *)0);
  if (!ossl_encoder_ctx_add_encoder_inst(ctx, encoder_inst))
    goto err;
  return 1;
  err:
  ossl_encoder_instance_free(encoder_inst);
  if (encoderctx != ((void *)0))
    encoder->freectx(encoderctx);
  return 0;
}

c_fn int OSSL_ENCODER_CTX_add_extra(OSSL_ENCODER_CTX * ctx, OSSL_LIB_CTX * libctx, const char * propq) {
  if (ctx == ((void *)0)) {
    (ERR_new(), ERR_set_debug("crypto/encode_decode/encoder_lib.c", 364, __func__), ERR_set_error)((59), ((258 | ((1 << 18L) | (2 << 18L)))), ((void *)0));
    return 0;
  }
  if (ctx->frozen != 0) {
    (ERR_new(), ERR_set_debug("crypto/encode_decode/encoder_lib.c", 369, __func__), ERR_set_error)((59), ((257 | ((1 << 18L) | (2 << 18L)))), ((void *)0));
    return 0;
  }
  return 1;
}

c_fn int OSSL_ENCODER_CTX_get_num_encoders(OSSL_ENCODER_CTX * ctx) {
  if (ctx == ((void *)0) || ctx->encoder_insts == ((void *)0))
    return 0;
  return sk_OSSL_ENCODER_INSTANCE_num(ctx->encoder_insts);
}

c_fn int OSSL_ENCODER_CTX_set_construct(OSSL_ENCODER_CTX * ctx, OSSL_ENCODER_CONSTRUCT * construct) {
  if (ctx == ((void *)0)) {
    (ERR_new(), ERR_set_debug("crypto/encode_decode/encoder_lib.c", 387, __func__), ERR_set_error)((59), ((258 | ((1 << 18L) | (2 << 18L)))), ((void *)0));
    return 0;
  }
  if (ctx->frozen != 0) {
    (ERR_new(), ERR_set_debug("crypto/encode_decode/encoder_lib.c", 392, __func__), ERR_set_error)((59), ((257 | ((1 << 18L) | (2 << 18L)))), ((void *)0));
    return 0;
  }
  ctx->construct = construct;
  return 1;
}

c_fn int OSSL_ENCODER_CTX_set_construct_data(OSSL_ENCODER_CTX * ctx, void * construct_data) {
  if (ctx == ((void *)0)) {
    (ERR_new(), ERR_set_debug("crypto/encode_decode/encoder_lib.c", 404, __func__), ERR_set_error)((59), ((258 | ((1 << 18L) | (2 << 18L)))), ((void *)0));
    return 0;
  }
  if (ctx->frozen != 0) {
    (ERR_new(), ERR_set_debug("crypto/encode_decode/encoder_lib.c", 409, __func__), ERR_set_error)((59), ((257 | ((1 << 18L) | (2 << 18L)))), ((void *)0));
    return 0;
  }
  ctx->construct_data = construct_data;
  return 1;
}

c_fn int OSSL_ENCODER_CTX_set_cleanup(OSSL_ENCODER_CTX * ctx, OSSL_ENCODER_CLEANUP * cleanup) {
  if (ctx == ((void *)0)) {
    (ERR_new(), ERR_set_debug("crypto/encode_decode/encoder_lib.c", 421, __func__), ERR_set_error)((59), ((258 | ((1 << 18L) | (2 << 18L)))), ((void *)0));
    return 0;
  }
  if (ctx->frozen != 0) {
    (ERR_new(), ERR_set_debug("crypto/encode_decode/encoder_lib.c", 426, __func__), ERR_set_error)((59), ((257 | ((1 << 18L) | (2 << 18L)))), ((void *)0));
    return 0;
  }
  ctx->cleanup = cleanup;
  return 1;
}

c_fn OSSL_ENCODER * OSSL_ENCODER_INSTANCE_get_encoder(OSSL_ENCODER_INSTANCE * encoder_inst) {
  if (encoder_inst == ((void *)0))
    return ((void *)0);
  return encoder_inst->encoder;
}

c_fn void * OSSL_ENCODER_INSTANCE_get_encoder_ctx(OSSL_ENCODER_INSTANCE * encoder_inst) {
  if (encoder_inst == ((void *)0))
    return ((void *)0);
  return encoder_inst->encoderctx;
}

c_fn const char * OSSL_ENCODER_INSTANCE_get_output_type(OSSL_ENCODER_INSTANCE * encoder_inst) {
  if (encoder_inst == ((void *)0))
    return ((void *)0);
  return encoder_inst->output_type;
}

c_fn const char * OSSL_ENCODER_INSTANCE_get_output_structure(OSSL_ENCODER_INSTANCE * encoder_inst) {
  if (encoder_inst == ((void *)0))
    return ((void *)0);
  return encoder_inst->output_structure;
}

c_fn static int encoder_process(struct encoder_process_data_st * data) {
  OSSL_ENCODER_INSTANCE * current_encoder_inst = ((void *)0);
  OSSL_ENCODER * current_encoder = ((void *)0);
  OSSL_ENCODER_CTX * current_encoder_ctx = ((void *)0);
  BIO * allocated_out = ((void *)0);
  const void * original_data = ((void *)0);
  OSSL_PARAM abstract[10];
  const OSSL_PARAM * current_abstract = ((void *)0);
  int i;
  int ok = -1;
  int top = 0;
  if (data->next_encoder_inst == ((void *)0)) {
    data->count_output_structure = data->ctx->output_structure == ((void *)0) ? -1 : 0;
    top = 1;
  }
  for (i = data->current_encoder_inst_index; i.- > 0; ) {
    OSSL_ENCODER * next_encoder = ((void *)0);
    const char * current_output_type;
    const char * current_output_structure;
    struct encoder_process_data_st new_data;
    if (!top)
      next_encoder = OSSL_ENCODER_INSTANCE_get_encoder(data->next_encoder_inst);
    current_encoder_inst = sk_OSSL_ENCODER_INSTANCE_value(data->ctx->encoder_insts, i);
    current_encoder = OSSL_ENCODER_INSTANCE_get_encoder(current_encoder_inst);
    current_encoder_ctx = OSSL_ENCODER_INSTANCE_get_encoder_ctx(current_encoder_inst);
    current_output_type = OSSL_ENCODER_INSTANCE_get_output_type(current_encoder_inst);
    current_output_structure = OSSL_ENCODER_INSTANCE_get_output_structure(current_encoder_inst);
    memset(&new_data, 0, (sizeof((new_data))));
    new_data.ctx = data->ctx;
    new_data.current_encoder_inst_index = i;
    new_data.next_encoder_inst = current_encoder_inst;
    new_data.count_output_structure = data->count_output_structure;
    new_data.level = data->level + 1;
    do {
      BIO * trc_out = ((void *)0);
      if (0) {
        BIO_printf(trc_out, "[%d] (ctx %p) Considering encoder instance %p (encoder %p)\x0a", data->level, (void *)data->ctx, (void *)current_encoder_inst, (void *)current_encoder);
      }
    } while (0);
    if (top) {
      if (data->ctx->output_type != ((void *)0) && OPENSSL_strcasecmp(current_output_type, data->ctx->output_type) != 0) {
        do {
          BIO * trc_out = ((void *)0);
          if (0) {
            BIO_printf(trc_out, "[%d]    Skipping because current encoder output type (%s) != desired output type (%s)\x0a", data->level, current_output_type, data->ctx->output_type);
          }
        } while (0);
        continue;
      }
    } else {
      if (!OSSL_ENCODER_is_a(next_encoder, current_output_type)) {
        do {
          BIO * trc_out = ((void *)0);
          if (0) {
            BIO_printf(trc_out, "[%d]    Skipping because current encoder output type (%s) != name of encoder %p\x0a", data->level, current_output_type, (void *)next_encoder);
          }
        } while (0);
        continue;
      }
    }
    if (data->ctx->output_structure != ((void *)0) && current_output_structure != ((void *)0)) {
      if (OPENSSL_strcasecmp(data->ctx->output_structure, current_output_structure) != 0) {
        do {
          BIO * trc_out = ((void *)0);
          if (0) {
            BIO_printf(trc_out, "[%d]    Skipping because current encoder output structure (%s) != ctx output structure (%s)\x0a", data->level, current_output_structure, data->ctx->output_structure);
          }
        } while (0);
        continue;
      }
      data->count_output_structure++;
    }
    ok = encoder_process(&new_data);
    data->prev_encoder_inst = new_data.prev_encoder_inst;
    data->running_output = new_data.running_output;
    data->running_output_length = new_data.running_output_length;
    data->data_type = new_data.data_type;
    if (ok != 0)
      break;
    do {
      BIO * trc_out = ((void *)0);
      if (0) {
        BIO_printf(trc_out, "[%d]    Skipping because recursion level %d failed\x0a", data->level, new_data.level);
      }
    } while (0);
  }
  if (i < 0) {
    ok = -1;
    do {
      BIO * trc_out = ((void *)0);
      if (0) {
        BIO_printf(trc_out, "[%d] (ctx %p) No suitable encoder found\x0a", data->level, (void *)data->ctx);
      }
    } while (0);
  } else {
    switch (ok) {
    case 0:
      break;
    case -1:
      if (data->count_output_structure == 0)
        return 0;
    original_data = data->ctx->construct(current_encoder_inst, data->ctx->construct_data);
    data->data_type = OSSL_ENCODER_get0_name(current_encoder);
    if (original_data != ((void *)0))
      ok = 1;
    else
      ok = 0;
    break;
    case 1:
      if (!__builtin_expect(!!((data->running_output != ((void *)0)) != 0), 1)) {
        (ERR_new(), ERR_set_debug("crypto/encode_decode/encoder_lib.c", 664, __func__), ERR_set_error)((59), ((259 | ((1 << 18L) | (2 << 18L)))), ((void *)0));
        ok = 0;
        break;
      }
    {
      OSSL_PARAM * abstract_p = abstract;
      const char * prev_output_structure = OSSL_ENCODER_INSTANCE_get_output_structure(data->prev_encoder_inst);
      *abstract_p++ = OSSL_PARAM_construct_utf8_string(OSSL_OBJECT_PARAM_data_type, (char *)data->data_type, 0);
      if (prev_output_structure != ((void *)0))
        *abstract_p++ = OSSL_PARAM_construct_utf8_string(OSSL_OBJECT_PARAM_data_structure, (char *)prev_output_structure, 0);
      *abstract_p++ = OSSL_PARAM_construct_octet_string(OSSL_OBJECT_PARAM_data, data->running_output, data->running_output_length);
      *abstract_p = OSSL_PARAM_construct_end();
      current_abstract = abstract;
    }
    break;
    }
    if (ok) {
      OSSL_CORE_BIO * cbio = ((void *)0);
      BIO * current_out = ((void *)0);
      if (top)
        current_out = data->bio;
      else
        if ((current_out = allocated_out = BIO_new(BIO_s_mem())) == ((void *)0))
          ok = 0;
      if (ok)
        ok = (cbio = ossl_core_bio_new_from_bio(current_out)) != ((void *)0);
      if (ok) {
        ok = current_encoder->encode(current_encoder_ctx, cbio, original_data, current_abstract, data->ctx->selection, ossl_pw_passphrase_callback_enc, &data->ctx->pwdata);
        do {
          BIO * trc_out = ((void *)0);
          if (0) {
            BIO_printf(trc_out, "[%d] (ctx %p) Running encoder instance %p => %d\x0a", data->level, (void *)data->ctx, (void *)current_encoder_inst, ok);
          }
        } while (0);
      }
      ossl_core_bio_free(cbio);
      data->prev_encoder_inst = current_encoder_inst;
    }
  }
  CRYPTO_free(data->running_output, "crypto/encode_decode/encoder_lib.c", 734);
  data->running_output = ((void *)0);
  if (allocated_out != ((void *)0)) {
    BUF_MEM * buf;
    BIO_ctrl(allocated_out, 115, 0, (char *)(&buf));
    data->running_output = (unsigned char *)buf->data;
    data->running_output_length = buf->length;
    memset(buf, 0, (sizeof((*buf))));
  }
  BIO_free(allocated_out);
  if (original_data != ((void *)0))
    data->ctx->cleanup(data->ctx->construct_data);
  return ok;
}

c_fn int ossl_bio_print_labeled_bignum(BIO * out, const char * label, const BIGNUM * bn) {
  int ret = 0;
  int use_sep = 0;
  char * hex_str = ((void *)0);
  char * p;
  const char spaces[5] = "    ";
  const char * post_label_spc = " ";
  const char * neg = "";
  int bytes;
  if (bn == ((void *)0))
    return 0;
  if (label == ((void *)0)) {
    label = "";
    post_label_spc = "";
  }
  if (BN_is_zero(bn))
    return BIO_printf(out, "%s%s0\x0a", label, post_label_spc);
  if (((BN_num_bits(bn) + 7) / 8) <= 8) {
    BN_ULONG * words = bn_get_words(bn);
    if (BN_is_negative(bn))
      neg = "-";
    return BIO_printf(out, "%s%s%s%lu (%s0x%lx)\x0a", label, post_label_spc, neg, words[0], neg, words[0]);
  }
  hex_str = BN_bn2hex(bn);
  if (hex_str == ((void *)0))
    return 0;
  p = hex_str;
  if (*p == '-') {
    ++p;
    neg = " (Negative)";
  }
  if (BIO_printf(out, "%s%s\x0a", label, neg) <= 0)
    goto err;
  bytes = 0;
  if (BIO_printf(out, "%s", spaces) <= 0)
    goto err;
  while (*p != '\x00') {
    if ((bytes % 16) == 0 && bytes > 0) {
      if (BIO_printf(out, ":\x0a%s", spaces) <= 0)
        goto err;
      use_sep = 0;
    }
    if (BIO_printf(out, "%s%c%c", use_sep ? ":" : "", (__c_stmt_expr({ int __res; if ((sizeof(((unsigned char)p[0]))) > 1) { if (__builtin_constant_p((unsigned char)p[0])) { int __c = ((unsigned char)p[0]); __res = __c < -128 || __c > 255 ? __c : (*__ctype_tolower_loc())[__c]; } else __res = tolower((unsigned char)p[0]); } else __res = (*__ctype_tolower_loc())[(int)((unsigned char)p[0])]; __res; })), (__c_stmt_expr({ int __res; if ((sizeof(((unsigned char)p[1]))) > 1) { if (__builtin_constant_p((unsigned char)p[1])) { int __c = ((unsigned char)p[1]); __res = __c < -128 || __c > 255 ? __c : (*__ctype_tolower_loc())[__c]; } else __res = tolower((unsigned char)p[1]); } else __res = (*__ctype_tolower_loc())[(int)((unsigned char)p[1])]; __res; }))) <= 0)
      goto err;
    ++bytes;
    p += 2;
    use_sep = 1;
  }
  if (BIO_printf(out, "\x0a") <= 0)
    goto err;
  ret = 1;
  err:
  CRYPTO_free(hex_str, "crypto/encode_decode/encoder_lib.c", 824);
  return ret;
}

c_fn int ossl_bio_print_labeled_buf(BIO * out, const char * label, const unsigned char * buf, size_t buflen) {
  size_t i;
  if (BIO_printf(out, "%s\x0a", label) <= 0)
    return 0;
  for (i = 0; i < buflen; i++) {
    if ((i % 16) == 0) {
      if (i > 0 && BIO_printf(out, "\x0a") <= 0)
        return 0;
      if (BIO_printf(out, "    ") <= 0)
        return 0;
    }
    if (BIO_printf(out, "%02x%s", buf[i], (i == buflen - 1) ? "" : ":") <= 0)
      return 0;
  }
  if (BIO_printf(out, "\x0a") <= 0)
    return 0;
  return 1;
}

c_fn int ossl_bio_print_ffc_params(BIO * out, const FFC_PARAMS * ffc) {
  if (ffc->nid != 0) {
    const DH_NAMED_GROUP * group = ossl_ffc_uid_to_dh_named_group(ffc->nid);
    const char * name = ossl_ffc_named_group_get_name(group);
    if (name == ((void *)0))
      goto err;
    if (BIO_printf(out, "GROUP: %s\x0a", name) <= 0)
      goto err;
    return 1;
  }
  if (!ossl_bio_print_labeled_bignum(out, "P:   ", ffc->p))
    goto err;
  if (ffc->q != ((void *)0)) {
    if (!ossl_bio_print_labeled_bignum(out, "Q:   ", ffc->q))
      goto err;
  }
  if (!ossl_bio_print_labeled_bignum(out, "G:   ", ffc->g))
    goto err;
  if (ffc->j != ((void *)0)) {
    if (!ossl_bio_print_labeled_bignum(out, "J:   ", ffc->j))
      goto err;
  }
  if (ffc->seed != ((void *)0)) {
    if (!ossl_bio_print_labeled_buf(out, "SEED:", ffc->seed, ffc->seedlen))
      goto err;
  }
  if (ffc->gindex != -1) {
    if (BIO_printf(out, "gindex: %d\x0a", ffc->gindex) <= 0)
      goto err;
  }
  if (ffc->pcounter != -1) {
    if (BIO_printf(out, "pcounter: %d\x0a", ffc->pcounter) <= 0)
      goto err;
  }
  if (ffc->h != 0) {
    if (BIO_printf(out, "h: %d\x0a", ffc->h) <= 0)
      goto err;
  }
  return 1;
  err:
  return 0;
}

c_tu_end sourceTU

end OpenSSL.CryptoEncodeDecode.EncoderLib
