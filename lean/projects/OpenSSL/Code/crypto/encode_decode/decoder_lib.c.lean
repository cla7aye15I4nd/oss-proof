import C99.DSL

set_option maxRecDepth 2000000
set_option maxHeartbeats 0

namespace OpenSSL.CryptoEncodeDecode.DecoderLib

open C99

c_tu_begin sourceTU "crypto/encode_decode/decoder_lib.c"


c_typedef unsigned long __uint64_t;

c_typedef long __off_t;

c_typedef long __off64_t;

c_typedef __uint64_t uint64_t;

c_typedef unsigned long size_t;

c_global extern const char *const OSSL_OBJECT_PARAM_data_structure;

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

c_typedef int (*OPENSSL_sk_compfunc)(const void *, const void *);

c_typedef void (*OPENSSL_sk_freefunc)(void *);

c_typedef void (*OPENSSL_sk_freefunc_thunk)(OPENSSL_sk_freefunc, void *);

c_typedef void * (*OPENSSL_sk_copyfunc)(const void *);

c_typedef void * (*OPENSSL_sk_copyfunc_thunk)(OPENSSL_sk_copyfunc, const void *);

c_proto int OPENSSL_sk_num(const OPENSSL_STACK * arg0);

c_proto void * OPENSSL_sk_value(const OPENSSL_STACK * arg0, int arg1);

c_proto void * OPENSSL_sk_set(OPENSSL_STACK * st, int i, const void * data);

c_proto OPENSSL_STACK * OPENSSL_sk_new(OPENSSL_sk_compfunc cmp);

c_proto OPENSSL_STACK * OPENSSL_sk_new_null(void);

c_proto OPENSSL_STACK * OPENSSL_sk_new_reserve(OPENSSL_sk_compfunc c, int n);

c_proto OPENSSL_STACK * OPENSSL_sk_set_thunks(OPENSSL_STACK * st, OPENSSL_sk_freefunc_thunk f_thunk);

c_typedef int (*c2lean_fp_1)(const void *, const void *);

c_proto OPENSSL_STACK * OPENSSL_sk_set_cmp_thunks(OPENSSL_STACK * st, int (*c_thunk)(c2lean_fp_1, const void *, const void *));

c_proto OPENSSL_STACK * OPENSSL_sk_set_copy_thunks(OPENSSL_STACK * st, OPENSSL_sk_copyfunc_thunk cp_thunk);

c_proto int OPENSSL_sk_reserve(OPENSSL_STACK * st, int n);

c_proto void OPENSSL_sk_free(OPENSSL_STACK * arg0);

c_proto void OPENSSL_sk_pop_free(OPENSSL_STACK * st, OPENSSL_sk_freefunc func);

c_proto OPENSSL_STACK * OPENSSL_sk_deep_copy(const OPENSSL_STACK * arg0, OPENSSL_sk_copyfunc c, OPENSSL_sk_freefunc f);

c_proto int OPENSSL_sk_insert(OPENSSL_STACK * sk, const void * data, int where);

c_proto void * OPENSSL_sk_delete(OPENSSL_STACK * st, int loc);

c_proto void * OPENSSL_sk_delete_ptr(OPENSSL_STACK * st, const void * p);

c_proto int OPENSSL_sk_find(const OPENSSL_STACK * st, const void * data);

c_proto int OPENSSL_sk_find_ex(const OPENSSL_STACK * st, const void * data);

c_proto int OPENSSL_sk_find_all(const OPENSSL_STACK * st, const void * data, int * pnum);

c_proto int OPENSSL_sk_push(OPENSSL_STACK * st, const void * data);

c_proto int OPENSSL_sk_unshift(OPENSSL_STACK * st, const void * data);

c_proto void * OPENSSL_sk_shift(OPENSSL_STACK * st);

c_proto void * OPENSSL_sk_pop(OPENSSL_STACK * st);

c_proto void OPENSSL_sk_zero(OPENSSL_STACK * st);

c_proto OPENSSL_sk_compfunc OPENSSL_sk_set_cmp_func(OPENSSL_STACK * sk, OPENSSL_sk_compfunc cmp);

c_proto OPENSSL_STACK * OPENSSL_sk_dup(const OPENSSL_STACK * st);

c_proto void OPENSSL_sk_sort(OPENSSL_STACK * st);

c_proto int OPENSSL_sk_is_sorted(const OPENSSL_STACK * st);

c_fwd struct ossl_provider_st;

c_typedef struct ossl_provider_st OSSL_PROVIDER;

c_fwd struct bio_st;

c_typedef struct bio_st BIO;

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

c_fwd struct ossl_decoder_st;

c_typedef struct ossl_decoder_st OSSL_DECODER;

c_fwd struct ossl_decoder_ctx_st;

c_typedef struct ossl_decoder_ctx_st OSSL_DECODER_CTX;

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

c_proto BIO * BIO_push(BIO * b, BIO * append);

c_proto BIO * BIO_pop(BIO * b);

c_proto BIO * BIO_new_mem_buf(const void * buf, int len);

c_proto const BIO_METHOD * BIO_f_readbuffer(void);

c_proto int BIO_printf(BIO * bio, const char * format, ...);

c_proto const OSSL_PARAM * OSSL_PARAM_locate_const(const OSSL_PARAM * p, const char * key);

c_proto OSSL_PARAM OSSL_PARAM_construct_utf8_string(const char * key, char * buf, size_t bsize);

c_proto int OSSL_PARAM_get_utf8_string_ptr(const OSSL_PARAM * p, const char * * val);

c_proto void * OSSL_PROVIDER_get0_provider_ctx(const OSSL_PROVIDER * prov);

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

c_typedef_fn void * OSSL_FUNC_decoder_newctx_fn(void *);

c_typedef_fn void OSSL_FUNC_decoder_freectx_fn(void *);

c_typedef_fn int OSSL_FUNC_decoder_get_params_fn(OSSL_PARAM *);

c_typedef_fn const OSSL_PARAM * OSSL_FUNC_decoder_gettable_params_fn(void *);

c_typedef_fn int OSSL_FUNC_decoder_set_ctx_params_fn(void *, const OSSL_PARAM *);

c_typedef_fn const OSSL_PARAM * OSSL_FUNC_decoder_settable_ctx_params_fn(void *);

c_typedef_fn int OSSL_FUNC_decoder_does_selection_fn(void *, int);

c_typedef_fn int OSSL_FUNC_decoder_decode_fn(void *, OSSL_CORE_BIO *, int, OSSL_CALLBACK *, void *, OSSL_PASSPHRASE_CALLBACK *, void *);

c_typedef_fn int OSSL_FUNC_decoder_export_object_fn(void *, const void *, size_t, OSSL_CALLBACK *, void *);

c_proto OSSL_LIB_CTX * ossl_provider_libctx(const OSSL_PROVIDER * prov);

c_pp "extern void * memset(void *, int, size_t) __attribute__((nothrow, nonnull(1)));"
c_proto extern void * memset(void * __s, int __c, size_t __n);

c_proto void ERR_new(void);

c_proto void ERR_set_debug(const char * file, int line, const char * func);

c_proto void ERR_set_error(int lib, int reason, const char * fmt, ...);

c_proto unsigned long ERR_peek_error(void);

c_proto unsigned long ERR_peek_last_error(void);

c_proto int ERR_set_mark(void);

c_proto int ERR_pop_to_mark(void);

c_proto int ERR_clear_last_mark(void);

c_proto int OSSL_DECODER_up_ref(OSSL_DECODER * encoder);

c_proto void OSSL_DECODER_free(OSSL_DECODER * encoder);

c_proto const OSSL_PROVIDER * OSSL_DECODER_get0_provider(const OSSL_DECODER * encoder);

c_proto const char * OSSL_DECODER_get0_properties(const OSSL_DECODER * encoder);

c_proto const char * OSSL_DECODER_get0_name(const OSSL_DECODER * decoder);

c_proto const char * OSSL_DECODER_get0_description(const OSSL_DECODER * decoder);

c_proto int OSSL_DECODER_is_a(const OSSL_DECODER * encoder, const char * name);

c_proto void OSSL_DECODER_do_all_provided(OSSL_LIB_CTX * libctx, void (*fn)(OSSL_DECODER *, void *), void * arg);

c_proto int OSSL_DECODER_CTX_get_num_decoders(OSSL_DECODER_CTX * ctx);

c_fwd struct ossl_decoder_instance_st;

c_typedef struct ossl_decoder_instance_st OSSL_DECODER_INSTANCE;

c_proto OSSL_DECODER * OSSL_DECODER_INSTANCE_get_decoder(OSSL_DECODER_INSTANCE * decoder_inst);

c_proto void * OSSL_DECODER_INSTANCE_get_decoder_ctx(OSSL_DECODER_INSTANCE * decoder_inst);

c_proto const char * OSSL_DECODER_INSTANCE_get_input_type(OSSL_DECODER_INSTANCE * decoder_inst);

c_proto const char * OSSL_DECODER_INSTANCE_get_input_structure(OSSL_DECODER_INSTANCE * decoder_inst, int * was_set);

c_typedef_fn int OSSL_DECODER_CONSTRUCT(OSSL_DECODER_INSTANCE *, const OSSL_PARAM *, void *);

c_typedef_fn void OSSL_DECODER_CLEANUP(void *);

c_proto int OSSL_DECODER_from_bio(OSSL_DECODER_CTX * ctx, BIO * in);

c_proto OSSL_DECODER_INSTANCE * ossl_decoder_instance_new(OSSL_DECODER * decoder, void * decoderctx);

c_proto void ossl_decoder_instance_free(OSSL_DECODER_INSTANCE * decoder_inst);

c_proto int ossl_decoder_ctx_add_decoder_inst(OSSL_DECODER_CTX * ctx, OSSL_DECODER_INSTANCE * di);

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

c_proto void ossl_pw_clear_passphrase_cache(struct ossl_passphrase_data_st * data);

c_proto int ossl_pw_enable_passphrase_caching(struct ossl_passphrase_data_st * data);

c_proto int ossl_pw_passphrase_callback_dec(char * arg0, size_t arg1, size_t * arg2, const OSSL_PARAM * arg3, void * arg4);

c_fwd struct ossl_property_list_st;

c_typedef struct ossl_property_list_st OSSL_PROPERTY_LIST;

c_fwd struct ossl_property_definition_st;

c_typedef struct ossl_property_definition_st OSSL_PROPERTY_DEFINITION;

c_proto const OSSL_PROPERTY_DEFINITION * ossl_property_find_property(const OSSL_PROPERTY_LIST * list, OSSL_LIB_CTX * libctx, const char * name);

c_proto const char * ossl_property_get_string_value(OSSL_LIB_CTX * libctx, const OSSL_PROPERTY_DEFINITION * prop);

c_proto OSSL_PROPERTY_LIST * * ossl_ctx_global_properties(OSSL_LIB_CTX * ctx, int loadconfig);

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

c_struct ossl_decoder_st {
  struct ossl_endecode_base_st base;
  OSSL_FUNC_decoder_newctx_fn * newctx;
  OSSL_FUNC_decoder_freectx_fn * freectx;
  OSSL_FUNC_decoder_get_params_fn * get_params;
  OSSL_FUNC_decoder_gettable_params_fn * gettable_params;
  OSSL_FUNC_decoder_set_ctx_params_fn * set_ctx_params;
  OSSL_FUNC_decoder_settable_ctx_params_fn * settable_ctx_params;
  OSSL_FUNC_decoder_does_selection_fn * does_selection;
  OSSL_FUNC_decoder_decode_fn * decode;
  OSSL_FUNC_decoder_export_object_fn * export_object;
};

c_struct ossl_decoder_instance_st {
  OSSL_DECODER * decoder;
  void * decoderctx;
  const char * input_type;
  const char * input_structure;
  int input_type_id;
  int order;
  int score;
  unsigned int flag_input_structure_was_set : 1;
};

c_fwd struct stack_st_OSSL_DECODER_INSTANCE;

c_typedef int (*sk_OSSL_DECODER_INSTANCE_compfunc)(const OSSL_DECODER_INSTANCE *const *, const OSSL_DECODER_INSTANCE *const *);

c_typedef void (*sk_OSSL_DECODER_INSTANCE_freefunc)(OSSL_DECODER_INSTANCE *);

c_typedef OSSL_DECODER_INSTANCE * (*sk_OSSL_DECODER_INSTANCE_copyfunc)(const OSSL_DECODER_INSTANCE *);

c_fn static inline void sk_OSSL_DECODER_INSTANCE_freefunc_thunk(OPENSSL_sk_freefunc freefunc_arg, void * ptr) {
  sk_OSSL_DECODER_INSTANCE_freefunc freefunc = (sk_OSSL_DECODER_INSTANCE_freefunc)freefunc_arg;
  freefunc((OSSL_DECODER_INSTANCE *)ptr);
}

c_fn static inline void * sk_OSSL_DECODER_INSTANCE_copyfunc_thunk(OPENSSL_sk_copyfunc copyfunc_arg, const void * ptr) {
  sk_OSSL_DECODER_INSTANCE_copyfunc copyfunc = (sk_OSSL_DECODER_INSTANCE_copyfunc)copyfunc_arg;
  return (void *)copyfunc((const OSSL_DECODER_INSTANCE *)ptr);
}

c_fn static inline int sk_OSSL_DECODER_INSTANCE_cmpfunc_thunk(int (*cmp)(const void *, const void *), const void * a, const void * b) {
  int (*realcmp)(const OSSL_DECODER_INSTANCE *const *, const OSSL_DECODER_INSTANCE *const *) = (int (*)(const OSSL_DECODER_INSTANCE *const *, const OSSL_DECODER_INSTANCE *const *))(cmp);
  const OSSL_DECODER_INSTANCE *const * at = (const OSSL_DECODER_INSTANCE *const *)a;
  const OSSL_DECODER_INSTANCE *const * bt = (const OSSL_DECODER_INSTANCE *const *)b;
  return realcmp(at, bt);
}

c_pp "__attribute__((unused))"
c_fn static inline int sk_OSSL_DECODER_INSTANCE_num(const struct stack_st_OSSL_DECODER_INSTANCE * sk) {
  return OPENSSL_sk_num((const OPENSSL_STACK *)sk);
}

c_pp "__attribute__((unused))"
c_fn static inline OSSL_DECODER_INSTANCE * sk_OSSL_DECODER_INSTANCE_value(const struct stack_st_OSSL_DECODER_INSTANCE * sk, int idx) {
  return (OSSL_DECODER_INSTANCE *)OPENSSL_sk_value((const OPENSSL_STACK *)sk, idx);
}

c_pp "__attribute__((unused))"
c_fn static inline struct stack_st_OSSL_DECODER_INSTANCE * sk_OSSL_DECODER_INSTANCE_new_null(void) {
  OPENSSL_STACK * ret = OPENSSL_sk_new_null();
  OPENSSL_sk_freefunc_thunk f_thunk;
  f_thunk = (OPENSSL_sk_freefunc_thunk)sk_OSSL_DECODER_INSTANCE_freefunc_thunk;
  OPENSSL_sk_set_cmp_thunks(ret, sk_OSSL_DECODER_INSTANCE_cmpfunc_thunk);
  OPENSSL_sk_set_copy_thunks(ret, sk_OSSL_DECODER_INSTANCE_copyfunc_thunk);
  return (struct stack_st_OSSL_DECODER_INSTANCE *)OPENSSL_sk_set_thunks(ret, f_thunk);
}

c_pp "__attribute__((unused))"
c_fn static inline int sk_OSSL_DECODER_INSTANCE_push(struct stack_st_OSSL_DECODER_INSTANCE * sk, OSSL_DECODER_INSTANCE * ptr) {
  return OPENSSL_sk_push((OPENSSL_STACK *)sk, (const void *)ptr);
}

c_pp "__attribute__((unused))"
c_fn static inline void sk_OSSL_DECODER_INSTANCE_sort(struct stack_st_OSSL_DECODER_INSTANCE * sk) {
  OPENSSL_sk_sort((OPENSSL_STACK *)sk);
}

c_pp "__attribute__((unused))"
c_fn static inline sk_OSSL_DECODER_INSTANCE_compfunc sk_OSSL_DECODER_INSTANCE_set_cmp_func(struct stack_st_OSSL_DECODER_INSTANCE * sk, sk_OSSL_DECODER_INSTANCE_compfunc compare) {
  return (sk_OSSL_DECODER_INSTANCE_compfunc)OPENSSL_sk_set_cmp_func((OPENSSL_STACK *)sk, (OPENSSL_sk_compfunc)compare);
}

c_struct ossl_decoder_ctx_st {
  const char * start_input_type;
  const char * input_structure;
  int selection;
  struct stack_st_OSSL_DECODER_INSTANCE * decoder_insts;
  OSSL_DECODER_CONSTRUCT * construct;
  OSSL_DECODER_CLEANUP * cleanup;
  void * construct_data;
  struct ossl_passphrase_data_st pwdata;
  int harderr;
  int frozen;
};

c_proto const OSSL_PROPERTY_LIST * ossl_decoder_parsed_properties(const OSSL_DECODER * decoder);

c_proto int ossl_decoder_fast_is_a(OSSL_DECODER * decoder, const char * name, int * id_cache);

c_struct decoder_process_data_st {
  OSSL_DECODER_CTX * ctx;
  BIO * bio;
  int current_decoder_inst_index;
  int recursion;
  unsigned int flag_next_level_called : 1;
  unsigned int flag_construct_called : 1;
  unsigned int flag_input_structure_checked : 1;
};

c_proto static int decoder_process(const OSSL_PARAM * params, void * arg);

c_fn int OSSL_DECODER_from_bio(OSSL_DECODER_CTX * ctx, BIO * in) {
  struct decoder_process_data_st data;
  int ok = 0;
  BIO * new_bio = ((void *)0);
  unsigned long lasterr;
  if (in == ((void *)0)) {
    (ERR_new(), ERR_set_debug("crypto/encode_decode/decoder_lib.c", 55, __func__), ERR_set_error)((60), ((258 | ((1 << 18L) | (2 << 18L)))), ((void *)0));
    return 0;
  }
  if (OSSL_DECODER_CTX_get_num_decoders(ctx) == 0) {
    (ERR_new(), ERR_set_debug("crypto/encode_decode/decoder_lib.c", 60, __func__), ERR_set_error)(60, 102, "No decoders were found. For standard decoders you need at least one of the default or base providers available. Did you forget to load them?");
    return 0;
  }
  lasterr = ERR_peek_last_error();
  if ((int)BIO_ctrl(in, 133, 0, ((void *)0)) < 0) {
    new_bio = BIO_new(BIO_f_readbuffer());
    if (new_bio == ((void *)0))
      return 0;
    in = BIO_push(new_bio, in);
  }
  memset(&data, 0, (sizeof((data))));
  data.ctx = ctx;
  data.bio = in;
  (void)ossl_pw_enable_passphrase_caching(&ctx->pwdata);
  ok = decoder_process(((void *)0), &data);
  if (!data.flag_construct_called) {
    const char * spaces = ctx->start_input_type != ((void *)0) && ctx->input_structure != ((void *)0) ? " " : "";
    const char * input_type_label = ctx->start_input_type != ((void *)0) ? "Input type: " : "";
    const char * input_structure_label = ctx->input_structure != ((void *)0) ? "Input structure: " : "";
    const char * comma = ctx->start_input_type != ((void *)0) && ctx->input_structure != ((void *)0) ? ", " : "";
    const char * input_type = ctx->start_input_type != ((void *)0) ? ctx->start_input_type : "";
    const char * input_structure = ctx->input_structure != ((void *)0) ? ctx->input_structure : "";
    if (ERR_peek_last_error() == lasterr || ERR_peek_error() == 0)
      (ERR_new(), ERR_set_debug("crypto/encode_decode/decoder_lib.c", 104, __func__), ERR_set_error)(60, (268 | (2 << 18L)), "No supported data to decode. %s%s%s%s%s%s", spaces, input_type_label, input_type, comma, input_structure_label, input_structure);
    ok = 0;
  }
  (void)ossl_pw_clear_passphrase_cache(&ctx->pwdata);
  if (new_bio != ((void *)0)) {
    BIO_pop(new_bio);
    BIO_free(new_bio);
  }
  return ok;
}

c_fn static BIO * bio_from_file(FILE * fp) {
  BIO * b;
  if ((b = BIO_new(BIO_s_file())) == ((void *)0)) {
    (ERR_new(), ERR_set_debug("crypto/encode_decode/decoder_lib.c", 127, __func__), ERR_set_error)((60), ((32 | (2 << 18L))), ((void *)0));
    return ((void *)0);
  }
  BIO_ctrl(b, 106, 0, (char *)(fp));
  return b;
}

c_fn int OSSL_DECODER_from_fp(OSSL_DECODER_CTX * ctx, FILE * fp) {
  BIO * b = bio_from_file(fp);
  int ret = 0;
  if (b != ((void *)0))
    ret = OSSL_DECODER_from_bio(ctx, b);
  BIO_free(b);
  return ret;
}

c_fn int OSSL_DECODER_from_data(OSSL_DECODER_CTX * ctx, const unsigned char * * pdata, size_t * pdata_len) {
  BIO * membio;
  int ret = 0;
  if (pdata == ((void *)0) || *pdata == ((void *)0) || pdata_len == ((void *)0)) {
    (ERR_new(), ERR_set_debug("crypto/encode_decode/decoder_lib.c", 154, __func__), ERR_set_error)((60), ((258 | ((1 << 18L) | (2 << 18L)))), ((void *)0));
    return 0;
  }
  membio = BIO_new_mem_buf(*pdata, (int)*pdata_len);
  if (OSSL_DECODER_from_bio(ctx, membio)) {
    *pdata_len = (size_t)BIO_ctrl(membio, 3, 0, (char *)(pdata));
    ret = 1;
  }
  BIO_free(membio);
  return ret;
}

c_fn int OSSL_DECODER_CTX_set_selection(OSSL_DECODER_CTX * ctx, int selection) {
  if (ctx == ((void *)0)) {
    (ERR_new(), ERR_set_debug("crypto/encode_decode/decoder_lib.c", 171, __func__), ERR_set_error)((60), ((258 | ((1 << 18L) | (2 << 18L)))), ((void *)0));
    return 0;
  }
  if (ctx->frozen != 0) {
    (ERR_new(), ERR_set_debug("crypto/encode_decode/decoder_lib.c", 176, __func__), ERR_set_error)((60), ((257 | ((1 << 18L) | (2 << 18L)))), ((void *)0));
    return 0;
  }
  ctx->selection = selection;
  return 1;
}

c_fn int OSSL_DECODER_CTX_set_input_type(OSSL_DECODER_CTX * ctx, const char * input_type) {
  if (ctx == ((void *)0)) {
    (ERR_new(), ERR_set_debug("crypto/encode_decode/decoder_lib.c", 192, __func__), ERR_set_error)((60), ((258 | ((1 << 18L) | (2 << 18L)))), ((void *)0));
    return 0;
  }
  if (ctx->frozen != 0) {
    (ERR_new(), ERR_set_debug("crypto/encode_decode/decoder_lib.c", 197, __func__), ERR_set_error)((60), ((257 | ((1 << 18L) | (2 << 18L)))), ((void *)0));
    return 0;
  }
  ctx->start_input_type = input_type;
  return 1;
}

c_fn int OSSL_DECODER_CTX_set_input_structure(OSSL_DECODER_CTX * ctx, const char * input_structure) {
  if (ctx == ((void *)0)) {
    (ERR_new(), ERR_set_debug("crypto/encode_decode/decoder_lib.c", 213, __func__), ERR_set_error)((60), ((258 | ((1 << 18L) | (2 << 18L)))), ((void *)0));
    return 0;
  }
  if (ctx->frozen != 0) {
    (ERR_new(), ERR_set_debug("crypto/encode_decode/decoder_lib.c", 218, __func__), ERR_set_error)((60), ((257 | ((1 << 18L) | (2 << 18L)))), ((void *)0));
    return 0;
  }
  ctx->input_structure = input_structure;
  return 1;
}

c_fn OSSL_DECODER_INSTANCE * ossl_decoder_instance_new_forprov(OSSL_DECODER * decoder, void * provctx, const char * input_structure) {
  OSSL_DECODER_INSTANCE * decoder_inst = ((void *)0);
  void * decoderctx;
  if (!__builtin_expect(!!((decoder != ((void *)0)) != 0), 1)) {
    (ERR_new(), ERR_set_debug("crypto/encode_decode/decoder_lib.c", 238, __func__), ERR_set_error)((60), ((258 | ((1 << 18L) | (2 << 18L)))), ((void *)0));
    return 0;
  }
  decoderctx = decoder->newctx(provctx);
  if (decoderctx == ((void *)0))
    return 0;
  if (input_structure != ((void *)0) && decoder->set_ctx_params != ((void *)0)) {
    OSSL_PARAM params[2] = { { ((void *)0), 0, ((void *)0), 0, 0 }, { ((void *)0), 0, ((void *)0), 0, 0 } };
    params[0] = OSSL_PARAM_construct_utf8_string(OSSL_OBJECT_PARAM_data_structure, (char *)input_structure, 0);
    if (!decoder->set_ctx_params(decoderctx, params)) {
      decoder->freectx(decoderctx);
      return 0;
    }
  }
  decoder_inst = ossl_decoder_instance_new(decoder, decoderctx);
  if (decoder_inst == ((void *)0))
    decoder->freectx(decoderctx);
  return decoder_inst;
}

c_fn OSSL_DECODER_INSTANCE * ossl_decoder_instance_new(OSSL_DECODER * decoder, void * decoderctx) {
  OSSL_DECODER_INSTANCE * decoder_inst = ((void *)0);
  const OSSL_PROVIDER * prov;
  OSSL_LIB_CTX * libctx;
  const OSSL_PROPERTY_LIST * props;
  const OSSL_PROPERTY_DEFINITION * prop;
  if (!__builtin_expect(!!((decoder != ((void *)0)) != 0), 1)) {
    (ERR_new(), ERR_set_debug("crypto/encode_decode/decoder_lib.c", 271, __func__), ERR_set_error)((60), ((258 | ((1 << 18L) | (2 << 18L)))), ((void *)0));
    return 0;
  }
  if ((decoder_inst = CRYPTO_zalloc((sizeof((*decoder_inst))), "crypto/encode_decode/decoder_lib.c", 275)) == ((void *)0))
    return 0;
  prov = OSSL_DECODER_get0_provider(decoder);
  libctx = ossl_provider_libctx(prov);
  props = ossl_decoder_parsed_properties(decoder);
  if (props == ((void *)0)) {
    (ERR_new(), ERR_set_debug("crypto/encode_decode/decoder_lib.c", 282, __func__), ERR_set_error)(60, (270 | (2 << 18L)), "there are no property definitions with decoder %s", OSSL_DECODER_get0_name(decoder));
    goto err;
  }
  prop = ossl_property_find_property(props, libctx, "input");
  decoder_inst->input_type = ossl_property_get_string_value(libctx, prop);
  decoder_inst->input_type_id = 0;
  if (decoder_inst->input_type == ((void *)0)) {
    (ERR_new(), ERR_set_debug("crypto/encode_decode/decoder_lib.c", 293, __func__), ERR_set_error)(60, (270 | (2 << 18L)), "the mandatory 'input' property is missing for decoder %s (properties: %s)", OSSL_DECODER_get0_name(decoder), OSSL_DECODER_get0_properties(decoder));
    goto err;
  }
  prop = ossl_property_find_property(props, libctx, "structure");
  if (prop != ((void *)0)) {
    decoder_inst->input_structure = ossl_property_get_string_value(libctx, prop);
  }
  if (!OSSL_DECODER_up_ref(decoder)) {
    (ERR_new(), ERR_set_debug("crypto/encode_decode/decoder_lib.c", 309, __func__), ERR_set_error)((60), ((259 | ((1 << 18L) | (2 << 18L)))), ((void *)0));
    goto err;
  }
  decoder_inst->decoder = decoder;
  decoder_inst->decoderctx = decoderctx;
  return decoder_inst;
  err:
  ossl_decoder_instance_free(decoder_inst);
  return ((void *)0);
}

c_fn void ossl_decoder_instance_free(OSSL_DECODER_INSTANCE * decoder_inst) {
  if (decoder_inst != ((void *)0)) {
    if (decoder_inst->decoder != ((void *)0))
      decoder_inst->decoder->freectx(decoder_inst->decoderctx);
    decoder_inst->decoderctx = ((void *)0);
    OSSL_DECODER_free(decoder_inst->decoder);
    decoder_inst->decoder = ((void *)0);
    CRYPTO_free(decoder_inst, "crypto/encode_decode/decoder_lib.c", 328);
  }
}

c_fn OSSL_DECODER_INSTANCE * ossl_decoder_instance_dup(const OSSL_DECODER_INSTANCE * src) {
  OSSL_DECODER_INSTANCE * dest;
  const OSSL_PROVIDER * prov;
  void * provctx;
  if ((dest = CRYPTO_zalloc((sizeof((*dest))), "crypto/encode_decode/decoder_lib.c", 338)) == ((void *)0))
    return ((void *)0);
  *dest = *src;
  if (!OSSL_DECODER_up_ref(dest->decoder)) {
    (ERR_new(), ERR_set_debug("crypto/encode_decode/decoder_lib.c", 343, __func__), ERR_set_error)((60), ((259 | ((1 << 18L) | (2 << 18L)))), ((void *)0));
    goto err;
  }
  prov = OSSL_DECODER_get0_provider(dest->decoder);
  provctx = OSSL_PROVIDER_get0_provider_ctx(prov);
  dest->decoderctx = dest->decoder->newctx(provctx);
  if (dest->decoderctx == ((void *)0)) {
    (ERR_new(), ERR_set_debug("crypto/encode_decode/decoder_lib.c", 351, __func__), ERR_set_error)((60), ((259 | ((1 << 18L) | (2 << 18L)))), ((void *)0));
    OSSL_DECODER_free(dest->decoder);
    goto err;
  }
  return dest;
  err:
  CRYPTO_free(dest, "crypto/encode_decode/decoder_lib.c", 359);
  return ((void *)0);
}

c_fn void ossl_decoder_ctx_set_harderr(OSSL_DECODER_CTX * ctx) {
  ctx->harderr = 1;
}

c_fn int ossl_decoder_ctx_get_harderr(const OSSL_DECODER_CTX * ctx) {
  return ctx->harderr;
}

c_fn int ossl_decoder_ctx_add_decoder_inst(OSSL_DECODER_CTX * ctx, OSSL_DECODER_INSTANCE * di) {
  int ok;
  if (ctx->decoder_insts == ((void *)0) && (ctx->decoder_insts = sk_OSSL_DECODER_INSTANCE_new_null()) == ((void *)0)) {
    (ERR_new(), ERR_set_debug("crypto/encode_decode/decoder_lib.c", 380, __func__), ERR_set_error)((60), ((15 | (2 << 18L))), ((void *)0));
    return 0;
  }
  ok = (sk_OSSL_DECODER_INSTANCE_push(ctx->decoder_insts, di) > 0);
  if (ok) {
    do {
      BIO * trc_out = ((void *)0);
      if (0) {
        BIO_printf(trc_out, "(ctx %p) Added decoder instance %p for decoder %p\x0a    %s with %s (%s)\x0a", (void *)ctx, (void *)di, (void *)di->decoder, OSSL_DECODER_get0_name(di->decoder), OSSL_DECODER_get0_properties(di->decoder), OSSL_DECODER_get0_description(di->decoder));
      }
    } while (0);
  }
  return ok;
}

c_fn int OSSL_DECODER_CTX_add_decoder(OSSL_DECODER_CTX * ctx, OSSL_DECODER * decoder) {
  OSSL_DECODER_INSTANCE * decoder_inst = ((void *)0);
  const OSSL_PROVIDER * prov = ((void *)0);
  void * decoderctx = ((void *)0);
  void * provctx = ((void *)0);
  if (ctx == ((void *)0) || decoder == ((void *)0)) {
    (ERR_new(), ERR_set_debug("crypto/encode_decode/decoder_lib.c", 409, __func__), ERR_set_error)((60), ((258 | ((1 << 18L) | (2 << 18L)))), ((void *)0));
    return 0;
  }
  if (ctx->frozen != 0) {
    (ERR_new(), ERR_set_debug("crypto/encode_decode/decoder_lib.c", 414, __func__), ERR_set_error)((60), ((257 | ((1 << 18L) | (2 << 18L)))), ((void *)0));
    return 0;
  }
  prov = OSSL_DECODER_get0_provider(decoder);
  provctx = OSSL_PROVIDER_get0_provider_ctx(prov);
  if ((decoderctx = decoder->newctx(provctx)) == ((void *)0) || (decoder_inst = ossl_decoder_instance_new(decoder, decoderctx)) == ((void *)0))
    goto err;
  decoderctx = ((void *)0);
  if (!ossl_decoder_ctx_add_decoder_inst(ctx, decoder_inst))
    goto err;
  return 1;
  err:
  ossl_decoder_instance_free(decoder_inst);
  if (decoderctx != ((void *)0))
    decoder->freectx(decoderctx);
  return 0;
}

c_enum { IS_SAME = 0, IS_DIFFERENT = 1 };

c_struct collect_extra_decoder_data_st {
  OSSL_DECODER_CTX * ctx;
  const char * output_type;
  int output_type_id;
  unsigned int type_check;
  int w_prev_start;
  int w_prev_end;
  int w_new_start;
  int w_new_end;
};

c_fwd struct stack_st_OSSL_DECODER;

c_typedef int (*sk_OSSL_DECODER_compfunc)(const OSSL_DECODER *const *, const OSSL_DECODER *const *);

c_typedef void (*sk_OSSL_DECODER_freefunc)(OSSL_DECODER *);

c_typedef OSSL_DECODER * (*sk_OSSL_DECODER_copyfunc)(const OSSL_DECODER *);

c_fn static inline void sk_OSSL_DECODER_freefunc_thunk(OPENSSL_sk_freefunc freefunc_arg, void * ptr) {
  sk_OSSL_DECODER_freefunc freefunc = (sk_OSSL_DECODER_freefunc)freefunc_arg;
  freefunc((OSSL_DECODER *)ptr);
}

c_fn static inline void * sk_OSSL_DECODER_copyfunc_thunk(OPENSSL_sk_copyfunc copyfunc_arg, const void * ptr) {
  sk_OSSL_DECODER_copyfunc copyfunc = (sk_OSSL_DECODER_copyfunc)copyfunc_arg;
  return (void *)copyfunc((const OSSL_DECODER *)ptr);
}

c_fn static inline int sk_OSSL_DECODER_cmpfunc_thunk(int (*cmp)(const void *, const void *), const void * a, const void * b) {
  int (*realcmp)(const OSSL_DECODER *const *, const OSSL_DECODER *const *) = (int (*)(const OSSL_DECODER *const *, const OSSL_DECODER *const *))(cmp);
  const OSSL_DECODER *const * at = (const OSSL_DECODER *const *)a;
  const OSSL_DECODER *const * bt = (const OSSL_DECODER *const *)b;
  return realcmp(at, bt);
}

c_pp "__attribute__((unused))"
c_fn static inline int sk_OSSL_DECODER_num(const struct stack_st_OSSL_DECODER * sk) {
  return OPENSSL_sk_num((const OPENSSL_STACK *)sk);
}

c_pp "__attribute__((unused))"
c_fn static inline OSSL_DECODER * sk_OSSL_DECODER_value(const struct stack_st_OSSL_DECODER * sk, int idx) {
  return (OSSL_DECODER *)OPENSSL_sk_value((const OPENSSL_STACK *)sk, idx);
}

c_pp "__attribute__((unused))"
c_fn static inline struct stack_st_OSSL_DECODER * sk_OSSL_DECODER_new(sk_OSSL_DECODER_compfunc compare) {
  OPENSSL_STACK * ret = OPENSSL_sk_new((OPENSSL_sk_compfunc)compare);
  OPENSSL_sk_freefunc_thunk f_thunk;
  f_thunk = (OPENSSL_sk_freefunc_thunk)sk_OSSL_DECODER_freefunc_thunk;
  OPENSSL_sk_set_cmp_thunks(ret, sk_OSSL_DECODER_cmpfunc_thunk);
  OPENSSL_sk_set_copy_thunks(ret, sk_OSSL_DECODER_copyfunc_thunk);
  return (struct stack_st_OSSL_DECODER *)OPENSSL_sk_set_thunks(ret, f_thunk);
}

c_pp "__attribute__((unused))"
c_fn static inline struct stack_st_OSSL_DECODER * sk_OSSL_DECODER_new_null(void) {
  OPENSSL_STACK * ret = OPENSSL_sk_new_null();
  OPENSSL_sk_freefunc_thunk f_thunk;
  f_thunk = (OPENSSL_sk_freefunc_thunk)sk_OSSL_DECODER_freefunc_thunk;
  OPENSSL_sk_set_cmp_thunks(ret, sk_OSSL_DECODER_cmpfunc_thunk);
  OPENSSL_sk_set_copy_thunks(ret, sk_OSSL_DECODER_copyfunc_thunk);
  return (struct stack_st_OSSL_DECODER *)OPENSSL_sk_set_thunks(ret, f_thunk);
}

c_pp "__attribute__((unused))"
c_fn static inline struct stack_st_OSSL_DECODER * sk_OSSL_DECODER_new_reserve(sk_OSSL_DECODER_compfunc compare, int n) {
  OPENSSL_STACK * ret = OPENSSL_sk_new_reserve((OPENSSL_sk_compfunc)compare, n);
  OPENSSL_sk_freefunc_thunk f_thunk;
  f_thunk = (OPENSSL_sk_freefunc_thunk)sk_OSSL_DECODER_freefunc_thunk;
  OPENSSL_sk_set_cmp_thunks(ret, sk_OSSL_DECODER_cmpfunc_thunk);
  OPENSSL_sk_set_copy_thunks(ret, sk_OSSL_DECODER_copyfunc_thunk);
  return (struct stack_st_OSSL_DECODER *)OPENSSL_sk_set_thunks(ret, f_thunk);
}

c_pp "__attribute__((unused))"
c_fn static inline int sk_OSSL_DECODER_reserve(struct stack_st_OSSL_DECODER * sk, int n) {
  return OPENSSL_sk_reserve((OPENSSL_STACK *)sk, n);
}

c_pp "__attribute__((unused))"
c_fn static inline void sk_OSSL_DECODER_free(struct stack_st_OSSL_DECODER * sk) {
  OPENSSL_sk_free((OPENSSL_STACK *)sk);
}

c_pp "__attribute__((unused))"
c_fn static inline void sk_OSSL_DECODER_zero(struct stack_st_OSSL_DECODER * sk) {
  OPENSSL_sk_zero((OPENSSL_STACK *)sk);
}

c_pp "__attribute__((unused))"
c_fn static inline OSSL_DECODER * sk_OSSL_DECODER_delete(struct stack_st_OSSL_DECODER * sk, int i) {
  return (OSSL_DECODER *)OPENSSL_sk_delete((OPENSSL_STACK *)sk, i);
}

c_pp "__attribute__((unused))"
c_fn static inline OSSL_DECODER * sk_OSSL_DECODER_delete_ptr(struct stack_st_OSSL_DECODER * sk, OSSL_DECODER * ptr) {
  return (OSSL_DECODER *)OPENSSL_sk_delete_ptr((OPENSSL_STACK *)sk, (const void *)ptr);
}

c_pp "__attribute__((unused))"
c_fn static inline int sk_OSSL_DECODER_push(struct stack_st_OSSL_DECODER * sk, OSSL_DECODER * ptr) {
  return OPENSSL_sk_push((OPENSSL_STACK *)sk, (const void *)ptr);
}

c_pp "__attribute__((unused))"
c_fn static inline int sk_OSSL_DECODER_unshift(struct stack_st_OSSL_DECODER * sk, OSSL_DECODER * ptr) {
  return OPENSSL_sk_unshift((OPENSSL_STACK *)sk, (const void *)ptr);
}

c_pp "__attribute__((unused))"
c_fn static inline OSSL_DECODER * sk_OSSL_DECODER_pop(struct stack_st_OSSL_DECODER * sk) {
  return (OSSL_DECODER *)OPENSSL_sk_pop((OPENSSL_STACK *)sk);
}

c_pp "__attribute__((unused))"
c_fn static inline OSSL_DECODER * sk_OSSL_DECODER_shift(struct stack_st_OSSL_DECODER * sk) {
  return (OSSL_DECODER *)OPENSSL_sk_shift((OPENSSL_STACK *)sk);
}

c_pp "__attribute__((unused))"
c_fn static inline void sk_OSSL_DECODER_pop_free(struct stack_st_OSSL_DECODER * sk, sk_OSSL_DECODER_freefunc freefunc) {
  OPENSSL_sk_freefunc_thunk f_thunk;
  f_thunk = (OPENSSL_sk_freefunc_thunk)sk_OSSL_DECODER_freefunc_thunk;
  sk = (struct stack_st_OSSL_DECODER *)OPENSSL_sk_set_thunks((OPENSSL_STACK *)sk, f_thunk);
  OPENSSL_sk_pop_free((OPENSSL_STACK *)sk, (OPENSSL_sk_freefunc)freefunc);
}

c_pp "__attribute__((unused))"
c_fn static inline int sk_OSSL_DECODER_insert(struct stack_st_OSSL_DECODER * sk, OSSL_DECODER * ptr, int idx) {
  return OPENSSL_sk_insert((OPENSSL_STACK *)sk, (const void *)ptr, idx);
}

c_pp "__attribute__((unused))"
c_fn static inline OSSL_DECODER * sk_OSSL_DECODER_set(struct stack_st_OSSL_DECODER * sk, int idx, OSSL_DECODER * ptr) {
  return (OSSL_DECODER *)OPENSSL_sk_set((OPENSSL_STACK *)sk, idx, (const void *)ptr);
}

c_pp "__attribute__((unused))"
c_fn static inline int sk_OSSL_DECODER_find(const struct stack_st_OSSL_DECODER * sk, OSSL_DECODER * ptr) {
  return OPENSSL_sk_find((const OPENSSL_STACK *)sk, (const void *)ptr);
}

c_pp "__attribute__((unused))"
c_fn static inline int sk_OSSL_DECODER_find_ex(const struct stack_st_OSSL_DECODER * sk, OSSL_DECODER * ptr) {
  return OPENSSL_sk_find_ex((const OPENSSL_STACK *)sk, (const void *)ptr);
}

c_pp "__attribute__((unused))"
c_fn static inline int sk_OSSL_DECODER_find_all(const struct stack_st_OSSL_DECODER * sk, OSSL_DECODER * ptr, int * pnum) {
  return OPENSSL_sk_find_all((const OPENSSL_STACK *)sk, (const void *)ptr, pnum);
}

c_pp "__attribute__((unused))"
c_fn static inline void sk_OSSL_DECODER_sort(struct stack_st_OSSL_DECODER * sk) {
  OPENSSL_sk_sort((OPENSSL_STACK *)sk);
}

c_pp "__attribute__((unused))"
c_fn static inline int sk_OSSL_DECODER_is_sorted(const struct stack_st_OSSL_DECODER * sk) {
  return OPENSSL_sk_is_sorted((const OPENSSL_STACK *)sk);
}

c_pp "__attribute__((unused))"
c_fn static inline struct stack_st_OSSL_DECODER * sk_OSSL_DECODER_dup(const struct stack_st_OSSL_DECODER * sk) {
  OPENSSL_STACK * ret = OPENSSL_sk_dup((const OPENSSL_STACK *)sk);
  OPENSSL_sk_freefunc_thunk f_thunk;
  f_thunk = (OPENSSL_sk_freefunc_thunk)sk_OSSL_DECODER_freefunc_thunk;
  OPENSSL_sk_set_cmp_thunks(ret, sk_OSSL_DECODER_cmpfunc_thunk);
  OPENSSL_sk_set_copy_thunks(ret, sk_OSSL_DECODER_copyfunc_thunk);
  return (struct stack_st_OSSL_DECODER *)OPENSSL_sk_set_thunks(ret, f_thunk);
}

c_pp "__attribute__((unused))"
c_fn static inline struct stack_st_OSSL_DECODER * sk_OSSL_DECODER_deep_copy(const struct stack_st_OSSL_DECODER * sk, sk_OSSL_DECODER_copyfunc copyfunc, sk_OSSL_DECODER_freefunc freefunc) {
  OPENSSL_STACK * ret = OPENSSL_sk_deep_copy((const OPENSSL_STACK *)sk, (OPENSSL_sk_copyfunc)copyfunc, (OPENSSL_sk_freefunc)freefunc);
  OPENSSL_sk_freefunc_thunk f_thunk;
  f_thunk = (OPENSSL_sk_freefunc_thunk)sk_OSSL_DECODER_freefunc_thunk;
  OPENSSL_sk_set_cmp_thunks(ret, sk_OSSL_DECODER_cmpfunc_thunk);
  OPENSSL_sk_set_copy_thunks(ret, sk_OSSL_DECODER_copyfunc_thunk);
  return (struct stack_st_OSSL_DECODER *)OPENSSL_sk_set_thunks(ret, f_thunk);
}

c_pp "__attribute__((unused))"
c_fn static inline sk_OSSL_DECODER_compfunc sk_OSSL_DECODER_set_cmp_func(struct stack_st_OSSL_DECODER * sk, sk_OSSL_DECODER_compfunc compare) {
  return (sk_OSSL_DECODER_compfunc)OPENSSL_sk_set_cmp_func((OPENSSL_STACK *)sk, (OPENSSL_sk_compfunc)compare);
}

c_fn static void collect_all_decoders(OSSL_DECODER * decoder, void * arg) {
  struct stack_st_OSSL_DECODER * skdecoders = arg;
  if (OSSL_DECODER_up_ref(decoder) && !sk_OSSL_DECODER_push(skdecoders, decoder))
    OSSL_DECODER_free(decoder);
}

c_fn static void collect_extra_decoder(OSSL_DECODER * decoder, void * arg) {
  struct collect_extra_decoder_data_st * data = arg;
  int j;
  const OSSL_PROVIDER * prov = OSSL_DECODER_get0_provider(decoder);
  void * provctx = OSSL_PROVIDER_get0_provider_ctx(prov);
  if (ossl_decoder_fast_is_a(decoder, data->output_type, &data->output_type_id)) {
    void * decoderctx = ((void *)0);
    OSSL_DECODER_INSTANCE * di = ((void *)0);
    do {
      BIO * trc_out = ((void *)0);
      if (0) {
        BIO_printf(trc_out, "(ctx %p) [%d] Checking out decoder %p:\x0a    %s with %s (%s)\x0a", (void *)data->ctx, data->type_check, (void *)decoder, OSSL_DECODER_get0_name(decoder), OSSL_DECODER_get0_properties(decoder), OSSL_DECODER_get0_description(decoder));
      }
    } while (0);
    for (j = data->w_prev_start; j < data->w_new_end; j++) {
      OSSL_DECODER_INSTANCE * check_inst = sk_OSSL_DECODER_INSTANCE_value(data->ctx->decoder_insts, j);
      if (decoder->base.algodef == check_inst->decoder->base.algodef) {
        do {
          BIO * trc_out = ((void *)0);
          if (0) {
            BIO_printf(trc_out, "    REJECTED: already exists in the chain\x0a");
          }
        } while (0);
        return;
      }
    }
    if ((decoderctx = decoder->newctx(provctx)) == ((void *)0))
      return;
    if (decoder->set_ctx_params != ((void *)0) && data->ctx->input_structure != ((void *)0)) {
      OSSL_PARAM params[2] = { { ((void *)0), 0, ((void *)0), 0, 0 }, { ((void *)0), 0, ((void *)0), 0, 0 } };
      const char * str = data->ctx->input_structure;
      params[0] = OSSL_PARAM_construct_utf8_string(OSSL_OBJECT_PARAM_data_structure, (char *)str, 0);
      if (!decoder->set_ctx_params(decoderctx, params)) {
        decoder->freectx(decoderctx);
        return;
      }
    }
    if ((di = ossl_decoder_instance_new(decoder, decoderctx)) == ((void *)0)) {
      decoder->freectx(decoderctx);
      return;
    }
    switch (data->type_check) {
    case IS_SAME:
      if (!ossl_decoder_fast_is_a(decoder, OSSL_DECODER_INSTANCE_get_input_type(di), &di->input_type_id)) {
        ossl_decoder_instance_free(di);
        do {
          BIO * trc_out = ((void *)0);
          if (0) {
            BIO_printf(trc_out, "    REJECTED: input type doesn't match output type\x0a");
          }
        } while (0);
        return;
      }
    break;
    case IS_DIFFERENT:
      if (ossl_decoder_fast_is_a(decoder, OSSL_DECODER_INSTANCE_get_input_type(di), &di->input_type_id)) {
        ossl_decoder_instance_free(di);
        do {
          BIO * trc_out = ((void *)0);
          if (0) {
            BIO_printf(trc_out, "    REJECTED: input type matches output type\x0a");
          }
        } while (0);
        return;
      }
    break;
    }
    if (!ossl_decoder_ctx_add_decoder_inst(data->ctx, di)) {
      ossl_decoder_instance_free(di);
      return;
    }
    data->w_new_end++;
  }
}

c_fn static int decoder_sk_cmp(const OSSL_DECODER_INSTANCE *const * a, const OSSL_DECODER_INSTANCE *const * b) {
  if ((*a)->score == (*b)->score)
    return (*a)->order - (*b)->order;
  return (*a)->score - (*b)->score;
}

c_fn int OSSL_DECODER_CTX_add_extra(OSSL_DECODER_CTX * ctx, OSSL_LIB_CTX * libctx, const char * propq) {
  struct collect_extra_decoder_data_st data;
  size_t depth = 0;
  size_t count;
  int numdecoders;
  struct stack_st_OSSL_DECODER * skdecoders;
  if (ctx == ((void *)0)) {
    (ERR_new(), ERR_set_debug("crypto/encode_decode/decoder_lib.c", 615, __func__), ERR_set_error)((60), ((258 | ((1 << 18L) | (2 << 18L)))), ((void *)0));
    return 0;
  }
  if (ctx->frozen != 0) {
    (ERR_new(), ERR_set_debug("crypto/encode_decode/decoder_lib.c", 620, __func__), ERR_set_error)((60), ((257 | ((1 << 18L) | (2 << 18L)))), ((void *)0));
    return 0;
  }
  if (ctx->decoder_insts == ((void *)0))
    return 1;
  do {
    BIO * trc_out = ((void *)0);
    if (0) {
      BIO_printf(trc_out, "(ctx %p) Looking for extra decoders\x0a", (void *)ctx);
    }
  } while (0);
  skdecoders = sk_OSSL_DECODER_new_null();
  if (skdecoders == ((void *)0)) {
    (ERR_new(), ERR_set_debug("crypto/encode_decode/decoder_lib.c", 640, __func__), ERR_set_error)((60), ((15 | (2 << 18L))), ((void *)0));
    return 0;
  }
  OSSL_DECODER_do_all_provided(libctx, collect_all_decoders, skdecoders);
  numdecoders = sk_OSSL_DECODER_num(skdecoders);
  if (propq != ((void *)0) || ossl_ctx_global_properties(libctx, 0) != ((void *)0)) {
    int num_decoder_insts = sk_OSSL_DECODER_INSTANCE_num(ctx->decoder_insts);
    int i;
    OSSL_DECODER_INSTANCE * di;
    sk_OSSL_DECODER_INSTANCE_compfunc old_cmp = sk_OSSL_DECODER_INSTANCE_set_cmp_func(ctx->decoder_insts, decoder_sk_cmp);
    for (i = 0; i < num_decoder_insts; i++) {
      di = sk_OSSL_DECODER_INSTANCE_value(ctx->decoder_insts, i);
      di->order = i;
    }
    sk_OSSL_DECODER_INSTANCE_sort(ctx->decoder_insts);
    sk_OSSL_DECODER_INSTANCE_set_cmp_func(ctx->decoder_insts, old_cmp);
  }
  memset(&data, 0, (sizeof((data))));
  data.ctx = ctx;
  data.w_prev_start = 0;
  data.w_prev_end = sk_OSSL_DECODER_INSTANCE_num(ctx->decoder_insts);
  do {
    int i;
    int j;
    data.w_new_start = data.w_new_end = data.w_prev_end;
    for (data.type_check = IS_SAME; data.type_check <= IS_DIFFERENT; data.type_check++) {
      for (i = data.w_prev_start; i < data.w_prev_end; i++) {
        OSSL_DECODER_INSTANCE * decoder_inst = sk_OSSL_DECODER_INSTANCE_value(ctx->decoder_insts, i);
        data.output_type = OSSL_DECODER_INSTANCE_get_input_type(decoder_inst);
        data.output_type_id = 0;
        for (j = 0; j < numdecoders; j++)
          collect_extra_decoder(sk_OSSL_DECODER_value(skdecoders, j), &data);
      }
    }
    count = data.w_new_end - data.w_new_start;
    data.w_prev_start = data.w_new_start;
    data.w_prev_end = data.w_new_end;
    depth++;
  } while (count != 0 && depth <= 10);
  sk_OSSL_DECODER_pop_free(skdecoders, OSSL_DECODER_free);
  return 1;
}

c_fn int OSSL_DECODER_CTX_get_num_decoders(OSSL_DECODER_CTX * ctx) {
  if (ctx == ((void *)0) || ctx->decoder_insts == ((void *)0))
    return 0;
  return sk_OSSL_DECODER_INSTANCE_num(ctx->decoder_insts);
}

c_fn int OSSL_DECODER_CTX_set_construct(OSSL_DECODER_CTX * ctx, OSSL_DECODER_CONSTRUCT * construct) {
  if (ctx == ((void *)0)) {
    (ERR_new(), ERR_set_debug("crypto/encode_decode/decoder_lib.c", 722, __func__), ERR_set_error)((60), ((258 | ((1 << 18L) | (2 << 18L)))), ((void *)0));
    return 0;
  }
  if (ctx->frozen != 0) {
    (ERR_new(), ERR_set_debug("crypto/encode_decode/decoder_lib.c", 727, __func__), ERR_set_error)((60), ((257 | ((1 << 18L) | (2 << 18L)))), ((void *)0));
    return 0;
  }
  ctx->construct = construct;
  return 1;
}

c_fn int OSSL_DECODER_CTX_set_construct_data(OSSL_DECODER_CTX * ctx, void * construct_data) {
  if (ctx == ((void *)0)) {
    (ERR_new(), ERR_set_debug("crypto/encode_decode/decoder_lib.c", 739, __func__), ERR_set_error)((60), ((258 | ((1 << 18L) | (2 << 18L)))), ((void *)0));
    return 0;
  }
  if (ctx->frozen != 0) {
    (ERR_new(), ERR_set_debug("crypto/encode_decode/decoder_lib.c", 744, __func__), ERR_set_error)((60), ((257 | ((1 << 18L) | (2 << 18L)))), ((void *)0));
    return 0;
  }
  ctx->construct_data = construct_data;
  return 1;
}

c_fn int OSSL_DECODER_CTX_set_cleanup(OSSL_DECODER_CTX * ctx, OSSL_DECODER_CLEANUP * cleanup) {
  if (ctx == ((void *)0)) {
    (ERR_new(), ERR_set_debug("crypto/encode_decode/decoder_lib.c", 756, __func__), ERR_set_error)((60), ((258 | ((1 << 18L) | (2 << 18L)))), ((void *)0));
    return 0;
  }
  if (ctx->frozen != 0) {
    (ERR_new(), ERR_set_debug("crypto/encode_decode/decoder_lib.c", 761, __func__), ERR_set_error)((60), ((257 | ((1 << 18L) | (2 << 18L)))), ((void *)0));
    return 0;
  }
  ctx->cleanup = cleanup;
  return 1;
}

c_fn OSSL_DECODER_CONSTRUCT * OSSL_DECODER_CTX_get_construct(OSSL_DECODER_CTX * ctx) {
  if (ctx == ((void *)0))
    return ((void *)0);
  return ctx->construct;
}

c_fn void * OSSL_DECODER_CTX_get_construct_data(OSSL_DECODER_CTX * ctx) {
  if (ctx == ((void *)0))
    return ((void *)0);
  return ctx->construct_data;
}

c_fn OSSL_DECODER_CLEANUP * OSSL_DECODER_CTX_get_cleanup(OSSL_DECODER_CTX * ctx) {
  if (ctx == ((void *)0))
    return ((void *)0);
  return ctx->cleanup;
}

c_fn int OSSL_DECODER_export(OSSL_DECODER_INSTANCE * decoder_inst, void * reference, size_t reference_sz, OSSL_CALLBACK * export_cb, void * export_cbarg) {
  OSSL_DECODER * decoder = ((void *)0);
  void * decoderctx = ((void *)0);
  if (decoder_inst == ((void *)0) || reference == ((void *)0) || export_cb == ((void *)0) || export_cbarg == ((void *)0)) {
    (ERR_new(), ERR_set_debug("crypto/encode_decode/decoder_lib.c", 801, __func__), ERR_set_error)((60), ((258 | ((1 << 18L) | (2 << 18L)))), ((void *)0));
    return 0;
  }
  decoder = OSSL_DECODER_INSTANCE_get_decoder(decoder_inst);
  decoderctx = OSSL_DECODER_INSTANCE_get_decoder_ctx(decoder_inst);
  return decoder->export_object(decoderctx, reference, reference_sz, export_cb, export_cbarg);
}

c_fn OSSL_DECODER * OSSL_DECODER_INSTANCE_get_decoder(OSSL_DECODER_INSTANCE * decoder_inst) {
  if (decoder_inst == ((void *)0))
    return ((void *)0);
  return decoder_inst->decoder;
}

c_fn void * OSSL_DECODER_INSTANCE_get_decoder_ctx(OSSL_DECODER_INSTANCE * decoder_inst) {
  if (decoder_inst == ((void *)0))
    return ((void *)0);
  return decoder_inst->decoderctx;
}

c_fn const char * OSSL_DECODER_INSTANCE_get_input_type(OSSL_DECODER_INSTANCE * decoder_inst) {
  if (decoder_inst == ((void *)0))
    return ((void *)0);
  return decoder_inst->input_type;
}

c_fn const char * OSSL_DECODER_INSTANCE_get_input_structure(OSSL_DECODER_INSTANCE * decoder_inst, int * was_set) {
  if (decoder_inst == ((void *)0))
    return ((void *)0);
  *was_set = decoder_inst->flag_input_structure_was_set;
  return decoder_inst->input_structure;
}

c_fn static int decoder_process(const OSSL_PARAM * params, void * arg) {
  struct decoder_process_data_st * data = arg;
  OSSL_DECODER_CTX * ctx = data->ctx;
  OSSL_DECODER_INSTANCE * decoder_inst = ((void *)0);
  OSSL_DECODER * decoder = ((void *)0);
  OSSL_CORE_BIO * cbio = ((void *)0);
  BIO * bio = data->bio;
  long loc;
  int i;
  int ok = 0;
  struct decoder_process_data_st new_data;
  const char * data_type = ((void *)0);
  const char * data_structure = ((void *)0);
  const char * start_input_type = ctx->start_input_type;
  data->flag_next_level_called = 1;
  memset(&new_data, 0, (sizeof((new_data))));
  new_data.ctx = data->ctx;
  new_data.recursion = data->recursion + 1;
  if (params == ((void *)0)) {
    do {
      BIO * trc_out = ((void *)0);
      if (0) {
        BIO_printf(trc_out, "(ctx %p) starting to walk the decoder chain\x0a", (void *)new_data.ctx);
      }
    } while (0);
    data->current_decoder_inst_index = OSSL_DECODER_CTX_get_num_decoders(ctx);
    bio = data->bio;
  } else {
    const OSSL_PARAM * p;
    const char * trace_data_structure;
    decoder_inst = sk_OSSL_DECODER_INSTANCE_value(ctx->decoder_insts, data->current_decoder_inst_index);
    decoder = OSSL_DECODER_INSTANCE_get_decoder(decoder_inst);
    data->flag_construct_called = 0;
    if (ctx->construct != ((void *)0)) {
      int rv;
      do {
        BIO * trc_out = ((void *)0);
        if (0) {
          BIO_printf(trc_out, "(ctx %p) %s Running constructor\x0a", (void *)new_data.ctx, ((size_t)new_data.recursion < (sizeof((">>>>>>>>>>>>>>>>"))) ? &">>>>>>>>>>>>>>>>"[(sizeof((">>>>>>>>>>>>>>>>"))) - new_data.recursion - 1] : ">>>>>>>>>>>>>>>>..."));
        }
      } while (0);
      rv = ctx->construct(decoder_inst, params, ctx->construct_data);
      do {
        BIO * trc_out = ((void *)0);
        if (0) {
          BIO_printf(trc_out, "(ctx %p) %s Running constructor => %d\x0a", (void *)new_data.ctx, ((size_t)new_data.recursion < (sizeof((">>>>>>>>>>>>>>>>"))) ? &">>>>>>>>>>>>>>>>"[(sizeof((">>>>>>>>>>>>>>>>"))) - new_data.recursion - 1] : ">>>>>>>>>>>>>>>>..."), rv);
        }
      } while (0);
      ok = (rv > 0);
      if (ok) {
        data->flag_construct_called = 1;
        goto end;
      }
    }
    p = OSSL_PARAM_locate_const(params, "data");
    if (p == ((void *)0) || p->data_type != 5)
      goto end;
    new_data.bio = BIO_new_mem_buf(p->data, (int)p->data_size);
    if (new_data.bio == ((void *)0))
      goto end;
    bio = new_data.bio;
    p = OSSL_PARAM_locate_const(params, "data-type");
    if (p != ((void *)0) && !OSSL_PARAM_get_utf8_string_ptr(p, &data_type))
      goto end;
    p = OSSL_PARAM_locate_const(params, "data-structure");
    if (p != ((void *)0) && !OSSL_PARAM_get_utf8_string_ptr(p, &data_structure))
      goto end;
    p = OSSL_PARAM_locate_const(params, "input-type");
    if (p != ((void *)0)) {
      if (!OSSL_PARAM_get_utf8_string_ptr(p, &ctx->start_input_type))
        goto end;
      if (ctx->input_structure != ((void *)0) && (OPENSSL_strcasecmp(ctx->input_structure, "SubjectPublicKeyInfo") == 0 || OPENSSL_strcasecmp(data_structure, "PrivateKeyInfo") == 0 || OPENSSL_strcasecmp(ctx->input_structure, "PrivateKeyInfo") == 0))
        data->flag_input_structure_checked = 1;
    }
    trace_data_structure = data_structure;
    if (data_type != ((void *)0) && data_structure != ((void *)0) && OPENSSL_strcasecmp(data_structure, "type-specific") == 0)
      data_structure = ((void *)0);
    do {
      BIO * trc_out = ((void *)0);
      if (0) {
        BIO_printf(trc_out, "(ctx %p) %s incoming from previous decoder (%p %s):\x0a    data type: %s, data structure: %s%s\x0a", (void *)new_data.ctx, ((size_t)new_data.recursion < (sizeof((">>>>>>>>>>>>>>>>"))) ? &">>>>>>>>>>>>>>>>"[(sizeof((">>>>>>>>>>>>>>>>"))) - new_data.recursion - 1] : ">>>>>>>>>>>>>>>>..."), (void *)decoder, OSSL_DECODER_get0_description(decoder), data_type, trace_data_structure, (trace_data_structure == data_structure ? "" : " (dropped)"));
      }
    } while (0);
  }
  if (data->current_decoder_inst_index == 0)
    goto end;
  if ((loc = (int)BIO_ctrl(bio, 133, 0, ((void *)0))) < 0) {
    (ERR_new(), ERR_set_debug("crypto/encode_decode/decoder_lib.c", 1013, __func__), ERR_set_error)((60), ((32 | (2 << 18L))), ((void *)0));
    goto end;
  }
  if ((cbio = ossl_core_bio_new_from_bio(bio)) == ((void *)0)) {
    (ERR_new(), ERR_set_debug("crypto/encode_decode/decoder_lib.c", 1018, __func__), ERR_set_error)((60), ((32 | (2 << 18L))), ((void *)0));
    goto end;
  }
  for (i = data->current_decoder_inst_index; i.- > 0; ) {
    OSSL_DECODER_INSTANCE * new_decoder_inst = sk_OSSL_DECODER_INSTANCE_value(ctx->decoder_insts, i);
    OSSL_DECODER * new_decoder = OSSL_DECODER_INSTANCE_get_decoder(new_decoder_inst);
    const char * new_decoder_name = ((void *)0);
    void * new_decoderctx = OSSL_DECODER_INSTANCE_get_decoder_ctx(new_decoder_inst);
    const char * new_input_type = OSSL_DECODER_INSTANCE_get_input_type(new_decoder_inst);
    int n_i_s_was_set = 0;
    const char * new_input_structure = OSSL_DECODER_INSTANCE_get_input_structure(new_decoder_inst, &n_i_s_was_set);
    do {
      BIO * trc_out = ((void *)0);
      if (0) {
        new_decoder_name = OSSL_DECODER_get0_name(new_decoder);
        BIO_printf(trc_out, "(ctx %p) %s [%u] Considering decoder instance %p (decoder %p %s):\x0a    %s with %s\x0a", (void *)new_data.ctx, ((size_t)new_data.recursion < (sizeof((">>>>>>>>>>>>>>>>"))) ? &">>>>>>>>>>>>>>>>"[(sizeof((">>>>>>>>>>>>>>>>"))) - new_data.recursion - 1] : ">>>>>>>>>>>>>>>>..."), (unsigned int)i, (void *)new_decoder_inst, (void *)new_decoder, OSSL_DECODER_get0_description(new_decoder), new_decoder_name, OSSL_DECODER_get0_properties(new_decoder));
      }
    } while (0);
    if (decoder == ((void *)0) && ctx->start_input_type != ((void *)0) && OPENSSL_strcasecmp(ctx->start_input_type, new_input_type) != 0) {
      do {
        BIO * trc_out = ((void *)0);
        if (0) {
          BIO_printf(trc_out, "(ctx %p) %s [%u] the start input type '%s' doesn't match the input type of the considered decoder, skipping...\x0a", (void *)new_data.ctx, ((size_t)new_data.recursion < (sizeof((">>>>>>>>>>>>>>>>"))) ? &">>>>>>>>>>>>>>>>"[(sizeof((">>>>>>>>>>>>>>>>"))) - new_data.recursion - 1] : ">>>>>>>>>>>>>>>>..."), (unsigned int)i, ctx->start_input_type);
        }
      } while (0);
      continue;
    }
    if (decoder != ((void *)0) && !ossl_decoder_fast_is_a(decoder, new_input_type, &new_decoder_inst->input_type_id)) {
      do {
        BIO * trc_out = ((void *)0);
        if (0) {
          BIO_printf(trc_out, "(ctx %p) %s [%u] the input type doesn't match the name of the previous decoder (%p %s), skipping...\x0a", (void *)new_data.ctx, ((size_t)new_data.recursion < (sizeof((">>>>>>>>>>>>>>>>"))) ? &">>>>>>>>>>>>>>>>"[(sizeof((">>>>>>>>>>>>>>>>"))) - new_data.recursion - 1] : ">>>>>>>>>>>>>>>>..."), (unsigned int)i, (void *)decoder, OSSL_DECODER_get0_description(decoder));
        }
      } while (0);
      continue;
    }
    if (data_type != ((void *)0) && !OSSL_DECODER_is_a(new_decoder, data_type)) {
      do {
        BIO * trc_out = ((void *)0);
        if (0) {
          BIO_printf(trc_out, "(ctx %p) %s [%u] the previous decoder's data type doesn't match the name of the considered decoder, skipping...\x0a", (void *)new_data.ctx, ((size_t)new_data.recursion < (sizeof((">>>>>>>>>>>>>>>>"))) ? &">>>>>>>>>>>>>>>>"[(sizeof((">>>>>>>>>>>>>>>>"))) - new_data.recursion - 1] : ">>>>>>>>>>>>>>>>..."), (unsigned int)i);
        }
      } while (0);
      continue;
    }
    if (data_structure != ((void *)0) && (new_input_structure == ((void *)0) || OPENSSL_strcasecmp(data_structure, new_input_structure) != 0)) {
      do {
        BIO * trc_out = ((void *)0);
        if (0) {
          BIO_printf(trc_out, "(ctx %p) %s [%u] the previous decoder's data structure doesn't match the input structure of the considered decoder, skipping...\x0a", (void *)new_data.ctx, ((size_t)new_data.recursion < (sizeof((">>>>>>>>>>>>>>>>"))) ? &">>>>>>>>>>>>>>>>"[(sizeof((">>>>>>>>>>>>>>>>"))) - new_data.recursion - 1] : ">>>>>>>>>>>>>>>>..."), (unsigned int)i);
        }
      } while (0);
      continue;
    }
    if (!data->flag_input_structure_checked && ctx->input_structure != ((void *)0) && new_input_structure != ((void *)0)) {
      data->flag_input_structure_checked = 1;
      if (OPENSSL_strcasecmp(new_input_structure, ctx->input_structure) != 0) {
        do {
          BIO * trc_out = ((void *)0);
          if (0) {
            BIO_printf(trc_out, "(ctx %p) %s [%u] the previous decoder's data structure doesn't match the input structure given by the user, skipping...\x0a", (void *)new_data.ctx, ((size_t)new_data.recursion < (sizeof((">>>>>>>>>>>>>>>>"))) ? &">>>>>>>>>>>>>>>>"[(sizeof((">>>>>>>>>>>>>>>>"))) - new_data.recursion - 1] : ">>>>>>>>>>>>>>>>..."), (unsigned int)i);
          }
        } while (0);
        continue;
      }
    }
    (void)(int)BIO_ctrl(bio, 128, loc, ((void *)0));
    if ((int)BIO_ctrl(bio, 133, 0, ((void *)0)) != loc)
      goto end;
    do {
      BIO * trc_out = ((void *)0);
      if (0) {
        BIO_printf(trc_out, "(ctx %p) %s [%u] Running decoder instance %s (%p)\x0a", (void *)new_data.ctx, ((size_t)new_data.recursion < (sizeof((">>>>>>>>>>>>>>>>"))) ? &">>>>>>>>>>>>>>>>"[(sizeof((">>>>>>>>>>>>>>>>"))) - new_data.recursion - 1] : ">>>>>>>>>>>>>>>>..."), (unsigned int)i, new_decoder_name, (void *)new_decoder_inst);
      }
    } while (0);
    ERR_set_mark();
    new_data.current_decoder_inst_index = i;
    new_data.flag_input_structure_checked = data->flag_input_structure_checked;
    ok = new_decoder->decode(new_decoderctx, cbio, new_data.ctx->selection, decoder_process, &new_data, ossl_pw_passphrase_callback_dec, &new_data.ctx->pwdata);
    do {
      BIO * trc_out = ((void *)0);
      if (0) {
        BIO_printf(trc_out, "(ctx %p) %s [%u] Running decoder instance %s (%p) => %d (recursed further: %s, construct called: %s)\x0a", (void *)new_data.ctx, ((size_t)new_data.recursion < (sizeof((">>>>>>>>>>>>>>>>"))) ? &">>>>>>>>>>>>>>>>"[(sizeof((">>>>>>>>>>>>>>>>"))) - new_data.recursion - 1] : ">>>>>>>>>>>>>>>>..."), (unsigned int)i, new_decoder_name, (void *)new_decoder_inst, ok, new_data.flag_next_level_called ? "yes" : "no", new_data.flag_construct_called ? "yes" : "no");
      }
    } while (0);
    data->flag_construct_called = new_data.flag_construct_called;
    if (!ok || data->flag_construct_called) {
      ERR_clear_last_mark();
      break;
    }
    ERR_pop_to_mark();
    if (new_data.flag_next_level_called)
      break;
  }
  end:
  ossl_core_bio_free(cbio);
  BIO_free(new_data.bio);
  ctx->start_input_type = start_input_type;
  return ok;
}

c_tu_end sourceTU

end OpenSSL.CryptoEncodeDecode.DecoderLib
