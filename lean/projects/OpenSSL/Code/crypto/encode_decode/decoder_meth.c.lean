import C99.DSL

set_option maxRecDepth 2000000
set_option maxHeartbeats 0

namespace OpenSSL.CryptoEncodeDecode.DecoderMeth

open C99

c_tu_begin sourceTU "crypto/encode_decode/decoder_meth.c"


c_typedef unsigned long size_t;

c_fwd struct stack_st;

c_typedef struct stack_st OPENSSL_STACK;

c_typedef void (*OPENSSL_sk_freefunc)(void *);

c_typedef void (*OPENSSL_sk_freefunc_thunk)(OPENSSL_sk_freefunc, void *);

c_proto void * OPENSSL_sk_value(const OPENSSL_STACK * arg0, int arg1);

c_proto OPENSSL_STACK * OPENSSL_sk_set_thunks(OPENSSL_STACK * st, OPENSSL_sk_freefunc_thunk f_thunk);

c_proto void OPENSSL_sk_pop_free(OPENSSL_STACK * st, OPENSSL_sk_freefunc func);

c_fwd struct ossl_provider_st;

c_typedef struct ossl_provider_st OSSL_PROVIDER;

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

c_pp "void * CRYPTO_zalloc(size_t, const char *, int) __attribute__((malloc));"
c_proto void * CRYPTO_zalloc(size_t num, const char * file, int line);

c_proto void CRYPTO_free(void * ptr, const char * file, int line);

c_typedef_fn void * OSSL_FUNC_decoder_newctx_fn(void *);

c_pp "__attribute__((unused))"
c_fn static inline OSSL_FUNC_decoder_newctx_fn * OSSL_FUNC_decoder_newctx(const OSSL_DISPATCH * opf) {
  return (OSSL_FUNC_decoder_newctx_fn *)opf->function;
}

c_typedef_fn void OSSL_FUNC_decoder_freectx_fn(void *);

c_pp "__attribute__((unused))"
c_fn static inline OSSL_FUNC_decoder_freectx_fn * OSSL_FUNC_decoder_freectx(const OSSL_DISPATCH * opf) {
  return (OSSL_FUNC_decoder_freectx_fn *)opf->function;
}

c_typedef_fn int OSSL_FUNC_decoder_get_params_fn(OSSL_PARAM *);

c_pp "__attribute__((unused))"
c_fn static inline OSSL_FUNC_decoder_get_params_fn * OSSL_FUNC_decoder_get_params(const OSSL_DISPATCH * opf) {
  return (OSSL_FUNC_decoder_get_params_fn *)opf->function;
}

c_typedef_fn const OSSL_PARAM * OSSL_FUNC_decoder_gettable_params_fn(void *);

c_pp "__attribute__((unused))"
c_fn static inline OSSL_FUNC_decoder_gettable_params_fn * OSSL_FUNC_decoder_gettable_params(const OSSL_DISPATCH * opf) {
  return (OSSL_FUNC_decoder_gettable_params_fn *)opf->function;
}

c_typedef_fn int OSSL_FUNC_decoder_set_ctx_params_fn(void *, const OSSL_PARAM *);

c_pp "__attribute__((unused))"
c_fn static inline OSSL_FUNC_decoder_set_ctx_params_fn * OSSL_FUNC_decoder_set_ctx_params(const OSSL_DISPATCH * opf) {
  return (OSSL_FUNC_decoder_set_ctx_params_fn *)opf->function;
}

c_typedef_fn const OSSL_PARAM * OSSL_FUNC_decoder_settable_ctx_params_fn(void *);

c_pp "__attribute__((unused))"
c_fn static inline OSSL_FUNC_decoder_settable_ctx_params_fn * OSSL_FUNC_decoder_settable_ctx_params(const OSSL_DISPATCH * opf) {
  return (OSSL_FUNC_decoder_settable_ctx_params_fn *)opf->function;
}

c_typedef_fn int OSSL_FUNC_decoder_does_selection_fn(void *, int);

c_pp "__attribute__((unused))"
c_fn static inline OSSL_FUNC_decoder_does_selection_fn * OSSL_FUNC_decoder_does_selection(const OSSL_DISPATCH * opf) {
  return (OSSL_FUNC_decoder_does_selection_fn *)opf->function;
}

c_typedef_fn int OSSL_FUNC_decoder_decode_fn(void *, OSSL_CORE_BIO *, int, OSSL_CALLBACK *, void *, OSSL_PASSPHRASE_CALLBACK *, void *);

c_pp "__attribute__((unused))"
c_fn static inline OSSL_FUNC_decoder_decode_fn * OSSL_FUNC_decoder_decode(const OSSL_DISPATCH * opf) {
  return (OSSL_FUNC_decoder_decode_fn *)opf->function;
}

c_typedef_fn int OSSL_FUNC_decoder_export_object_fn(void *, const void *, size_t, OSSL_CALLBACK *, void *);

c_pp "__attribute__((unused))"
c_fn static inline OSSL_FUNC_decoder_export_object_fn * OSSL_FUNC_decoder_export_object(const OSSL_DISPATCH * opf) {
  return (OSSL_FUNC_decoder_export_object_fn *)opf->function;
}

c_proto int OSSL_DECODER_up_ref(OSSL_DECODER * encoder);

c_proto const OSSL_PROVIDER * OSSL_DECODER_get0_provider(const OSSL_DECODER * encoder);

c_proto int OSSL_DECODER_CTX_get_num_decoders(OSSL_DECODER_CTX * ctx);

c_fwd struct ossl_decoder_instance_st;

c_typedef struct ossl_decoder_instance_st OSSL_DECODER_INSTANCE;

c_proto OSSL_DECODER * OSSL_DECODER_INSTANCE_get_decoder(OSSL_DECODER_INSTANCE * decoder_inst);

c_proto void * OSSL_DECODER_INSTANCE_get_decoder_ctx(OSSL_DECODER_INSTANCE * decoder_inst);

c_typedef_fn int OSSL_DECODER_CONSTRUCT(OSSL_DECODER_INSTANCE *, const OSSL_PARAM *, void *);

c_typedef_fn void OSSL_DECODER_CLEANUP(void *);

c_pp "extern char * strchr(const char *, int) __attribute__((nothrow, pure, nonnull(1)));"
c_proto extern char * strchr(const char * __s, int __c);

c_pp "extern unsigned long strlen(const char *) __attribute__((nothrow, pure, nonnull(1)));"
c_proto extern unsigned long strlen(const char * __s);

c_struct ossl_method_construct_method_st {
  void * (*get_tmp_store)(void *);
  int (*lock_store)(void *, void *);
  int (*unlock_store)(void *, void *);
  void * (*get)(void *, const OSSL_PROVIDER * *, void *);
  int (*put)(void *, void *, const OSSL_PROVIDER *, const char *, const char *, void *);
  void * (*construct)(const OSSL_ALGORITHM *, OSSL_PROVIDER *, void *, int);
  void (*destruct)(void *, void *);
};

c_typedef struct ossl_method_construct_method_st OSSL_METHOD_CONSTRUCT_METHOD;

c_proto void * ossl_method_construct(OSSL_LIB_CTX * ctx, int operation_id, OSSL_PROVIDER * * provider_rw, int force_cache, OSSL_METHOD_CONSTRUCT_METHOD * mcm, void * mcm_data);

c_proto char * ossl_algorithm_get1_first_name(const OSSL_ALGORITHM * algo);

c_proto void ERR_new(void);

c_proto void ERR_set_debug(const char * file, int line, const char * func);

c_proto void ERR_set_error(int lib, int reason, const char * fmt, ...);

c_proto void * ossl_lib_ctx_get_data(OSSL_LIB_CTX * arg0, int arg1);

c_proto const char * ossl_lib_ctx_get_descriptor(OSSL_LIB_CTX * libctx);

c_fwd struct ossl_namemap_st;

c_typedef struct ossl_namemap_st OSSL_NAMEMAP;

c_proto OSSL_NAMEMAP * ossl_namemap_stored(OSSL_LIB_CTX * libctx);

c_proto int ossl_namemap_name2num(const OSSL_NAMEMAP * namemap, const char * name);

c_proto int ossl_namemap_name2num_n(const OSSL_NAMEMAP * namemap, const char * name, size_t name_len);

c_proto const char * ossl_namemap_num2name(const OSSL_NAMEMAP * namemap, int number, int idx);

c_proto int ossl_namemap_doall_names(const OSSL_NAMEMAP * namemap, int number, void (*fn)(const char *, void *), void * data);

c_proto int ossl_namemap_add_names(OSSL_NAMEMAP * namemap, int number, const char * names, const char separator);

c_fwd struct ossl_method_store_st;

c_typedef struct ossl_method_store_st OSSL_METHOD_STORE;

c_fwd struct ossl_property_list_st;

c_typedef struct ossl_property_list_st OSSL_PROPERTY_LIST;

c_proto OSSL_PROPERTY_LIST * ossl_parse_property(OSSL_LIB_CTX * ctx, const char * defn);

c_proto void ossl_property_free(OSSL_PROPERTY_LIST * p);

c_proto OSSL_METHOD_STORE * ossl_method_store_new(OSSL_LIB_CTX * ctx);

c_proto void ossl_method_store_free(OSSL_METHOD_STORE * store);

c_proto int ossl_method_lock_store(OSSL_METHOD_STORE * store);

c_proto int ossl_method_unlock_store(OSSL_METHOD_STORE * store);

c_proto int ossl_method_store_add(OSSL_METHOD_STORE * store, const OSSL_PROVIDER * prov, int nid, const char * properties, void * method, int (*method_up_ref)(void *), void (*method_destruct)(void *));

c_proto void ossl_method_store_do_all(OSSL_METHOD_STORE * store, void (*fn)(int, void *, void *), void * fnarg);

c_proto int ossl_method_store_fetch(OSSL_METHOD_STORE * store, int nid, const char * prop_query, const OSSL_PROVIDER * * prov, void * * method);

c_proto int ossl_method_store_remove_all_provided(OSSL_METHOD_STORE * store, const OSSL_PROVIDER * prov);

c_proto int ossl_method_store_cache_get(OSSL_METHOD_STORE * store, OSSL_PROVIDER * prov, int nid, const char * prop_query, void * * result);

c_proto int ossl_method_store_cache_set(OSSL_METHOD_STORE * store, OSSL_PROVIDER * prov, int nid, const char * prop_query, void * result, int (*method_up_ref)(void *), void (*method_destruct)(void *));

c_proto int ossl_method_store_cache_flush_all(OSSL_METHOD_STORE * store);

c_proto int ossl_provider_up_ref(OSSL_PROVIDER * prov);

c_proto void ossl_provider_free(OSSL_PROVIDER * prov);

c_proto void * ossl_provider_ctx(const OSSL_PROVIDER * prov);

c_proto OSSL_LIB_CTX * ossl_provider_libctx(const OSSL_PROVIDER * prov);

c_proto void * ossl_decoder_from_algorithm(int id, const OSSL_ALGORITHM * algodef, OSSL_PROVIDER * prov, int no_store);

c_proto void ossl_decoder_instance_free(OSSL_DECODER_INSTANCE * decoder_inst);

c_proto int ossl_decoder_get_number(const OSSL_DECODER * encoder);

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

c_proto void ossl_pw_clear_passphrase_data(struct ossl_passphrase_data_st * data);

c_enum memory_order {
  memory_order_relaxed = 0,
  memory_order_consume = 1,
  memory_order_acquire = 2,
  memory_order_release = 3,
  memory_order_acq_rel = 4,
  memory_order_seq_cst = 5
};

c_typedef struct {
  _Atomic(int) val;
} CRYPTO_REF_COUNT;

c_fn static inline _Bool CRYPTO_UP_REF(CRYPTO_REF_COUNT * refcnt, int * ret) {
  *ret = __c11_atomic_fetch_add(&refcnt->val, 1, memory_order_relaxed) + 1;
  return 1;
}

c_fn static inline int CRYPTO_DOWN_REF(CRYPTO_REF_COUNT * refcnt, int * ret) {
  *ret = __c11_atomic_fetch_sub(&refcnt->val, 1, memory_order_release) - 1;
  if (*ret == 0)
    __c11_atomic_thread_fence(memory_order_acquire);
  return 1;
}

c_pp "__attribute__((unused))"
c_fn static inline int CRYPTO_NEW_REF(CRYPTO_REF_COUNT * refcnt, int n) {
  refcnt->val = n;
  return 1;
}

c_pp "__attribute__((unused))"
c_fn static inline void CRYPTO_FREE_REF(CRYPTO_REF_COUNT * refcnt) {
}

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

c_typedef void (*sk_OSSL_DECODER_INSTANCE_freefunc)(OSSL_DECODER_INSTANCE *);

c_fn static inline void sk_OSSL_DECODER_INSTANCE_freefunc_thunk(OPENSSL_sk_freefunc freefunc_arg, void * ptr) {
  sk_OSSL_DECODER_INSTANCE_freefunc freefunc = (sk_OSSL_DECODER_INSTANCE_freefunc)freefunc_arg;
  freefunc((OSSL_DECODER_INSTANCE *)ptr);
}

c_pp "__attribute__((unused))"
c_fn static inline OSSL_DECODER_INSTANCE * sk_OSSL_DECODER_INSTANCE_value(const struct stack_st_OSSL_DECODER_INSTANCE * sk, int idx) {
  return (OSSL_DECODER_INSTANCE *)OPENSSL_sk_value((const OPENSSL_STACK *)sk, idx);
}

c_pp "__attribute__((unused))"
c_fn static inline void sk_OSSL_DECODER_INSTANCE_pop_free(struct stack_st_OSSL_DECODER_INSTANCE * sk, sk_OSSL_DECODER_INSTANCE_freefunc freefunc) {
  OPENSSL_sk_freefunc_thunk f_thunk;
  f_thunk = (OPENSSL_sk_freefunc_thunk)sk_OSSL_DECODER_INSTANCE_freefunc_thunk;
  sk = (struct stack_st_OSSL_DECODER_INSTANCE *)OPENSSL_sk_set_thunks((OPENSSL_STACK *)sk, f_thunk);
  OPENSSL_sk_pop_free((OPENSSL_STACK *)sk, (OPENSSL_sk_freefunc)freefunc);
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

c_fn static void ossl_decoder_free(void * data) {
  OSSL_DECODER * decoder = (OSSL_DECODER *)data;
  int ref = 0;
  if (decoder == ((void *)0))
    return;
  CRYPTO_DOWN_REF(&decoder->base.refcnt, &ref);
  if (ref > 0)
    return;
  CRYPTO_free(decoder->base.name, "crypto/encode_decode/decoder_meth.c", 38);
  ossl_property_free(decoder->base.parsed_propdef);
  ossl_provider_free(decoder->base.prov);
  CRYPTO_FREE_REF(&decoder->base.refcnt);
  CRYPTO_free(decoder, "crypto/encode_decode/decoder_meth.c", 42);
}

c_fn static int ossl_decoder_up_ref(void * data) {
  OSSL_DECODER * decoder = (OSSL_DECODER *)data;
  int ref = 0;
  return CRYPTO_UP_REF(&decoder->base.refcnt, &ref);
}

c_fn static OSSL_DECODER * ossl_decoder_new(void) {
  OSSL_DECODER * decoder = ((void *)0);
  if ((decoder = CRYPTO_zalloc((sizeof((*decoder))), "crypto/encode_decode/decoder_meth.c", 58)) == ((void *)0))
    return ((void *)0);
  if (!CRYPTO_NEW_REF(&decoder->base.refcnt, 1)) {
    ossl_decoder_free(decoder);
    return ((void *)0);
  }
  return decoder;
}

c_fn int OSSL_DECODER_up_ref(OSSL_DECODER * decoder) {
  if (decoder->base.id == 0 || decoder->base.no_store != 0)
    return ossl_decoder_up_ref(decoder);
  return 1;
}

c_fn void OSSL_DECODER_free(OSSL_DECODER * decoder) {
  if (decoder != ((void *)0) && (decoder->base.id == 0 || decoder->base.no_store != 0))
    ossl_decoder_free(decoder);
}

c_struct decoder_data_st {
  OSSL_LIB_CTX * libctx;
  int id;
  const char * names;
  const char * propquery;
  OSSL_METHOD_STORE * tmp_store;
  unsigned int flag_construct_error_occurred : 1;
};

c_fn static void * get_tmp_decoder_store(void * data) {
  struct decoder_data_st * methdata = data;
  if (methdata->tmp_store == ((void *)0))
    methdata->tmp_store = ossl_method_store_new(methdata->libctx);
  return methdata->tmp_store;
}

c_fn static void dealloc_tmp_decoder_store(void * store) {
  if (store != ((void *)0))
    ossl_method_store_free(store);
}

c_fn static OSSL_METHOD_STORE * get_decoder_store(OSSL_LIB_CTX * libctx) {
  return ossl_lib_ctx_get_data(libctx, 11);
}

c_fn static int reserve_decoder_store(void * store, void * data) {
  struct decoder_data_st * methdata = data;
  if (store == ((void *)0) && (store = get_decoder_store(methdata->libctx)) == ((void *)0))
    return 0;
  return ossl_method_lock_store(store);
}

c_fn static int unreserve_decoder_store(void * store, void * data) {
  struct decoder_data_st * methdata = data;
  if (store == ((void *)0) && (store = get_decoder_store(methdata->libctx)) == ((void *)0))
    return 0;
  return ossl_method_unlock_store(store);
}

c_fn static void * get_decoder_from_store(void * store, const OSSL_PROVIDER * * prov, void * data) {
  struct decoder_data_st * methdata = data;
  void * method = ((void *)0);
  int id;
  if ((id = methdata->id) == 0 && methdata->names != ((void *)0)) {
    OSSL_NAMEMAP * namemap = ossl_namemap_stored(methdata->libctx);
    const char * names = methdata->names;
    const char * q = strchr(names, ':');
    size_t l = (q == ((void *)0) ? strlen(names) : (size_t)(q - names));
    if (namemap == 0)
      return ((void *)0);
    id = ossl_namemap_name2num_n(namemap, names, l);
  }
  if (id == 0)
    return ((void *)0);
  if (store == ((void *)0) && (store = get_decoder_store(methdata->libctx)) == ((void *)0))
    return ((void *)0);
  if (!ossl_method_store_fetch(store, id, methdata->propquery, prov, &method))
    return ((void *)0);
  return method;
}

c_fn static int put_decoder_in_store(void * store, void * method, const OSSL_PROVIDER * prov, const char * names, const char * propdef, void * data) {
  struct decoder_data_st * methdata = data;
  OSSL_NAMEMAP * namemap;
  int id;
  size_t l = 0;
  if (names != ((void *)0)) {
    const char * q = strchr(names, ':');
    l = (q == ((void *)0) ? strlen(names) : (size_t)(q - names));
  }
  if ((namemap = ossl_namemap_stored(methdata->libctx)) == ((void *)0) || (id = ossl_namemap_name2num_n(namemap, names, l)) == 0)
    return 0;
  if (store == ((void *)0) && (store = get_decoder_store(methdata->libctx)) == ((void *)0))
    return 0;
  return ossl_method_store_add(store, prov, id, propdef, method, ossl_decoder_up_ref, ossl_decoder_free);
}

c_fn void * ossl_decoder_from_algorithm(int id, const OSSL_ALGORITHM * algodef, OSSL_PROVIDER * prov, int no_store) {
  OSSL_DECODER * decoder = ((void *)0);
  const OSSL_DISPATCH * fns = algodef->implementation;
  OSSL_LIB_CTX * libctx = ossl_provider_libctx(prov);
  if ((decoder = ossl_decoder_new()) == ((void *)0))
    return ((void *)0);
  decoder->base.id = id;
  decoder->base.no_store = no_store;
  if ((decoder->base.name = ossl_algorithm_get1_first_name(algodef)) == ((void *)0)) {
    ossl_decoder_free(decoder);
    return ((void *)0);
  }
  decoder->base.algodef = algodef;
  if ((decoder->base.parsed_propdef = ossl_parse_property(libctx, algodef->property_definition)) == ((void *)0)) {
    ossl_decoder_free(decoder);
    return ((void *)0);
  }
  for (; fns->function_id != 0; fns++) {
    switch (fns->function_id) {
    case 1:
      if (decoder->newctx == ((void *)0))
        decoder->newctx = OSSL_FUNC_decoder_newctx(fns);
    break;
    case 2:
      if (decoder->freectx == ((void *)0))
        decoder->freectx = OSSL_FUNC_decoder_freectx(fns);
    break;
    case 3:
      if (decoder->get_params == ((void *)0))
        decoder->get_params = OSSL_FUNC_decoder_get_params(fns);
    break;
    case 4:
      if (decoder->gettable_params == ((void *)0))
        decoder->gettable_params = OSSL_FUNC_decoder_gettable_params(fns);
    break;
    case 5:
      if (decoder->set_ctx_params == ((void *)0))
        decoder->set_ctx_params = OSSL_FUNC_decoder_set_ctx_params(fns);
    break;
    case 6:
      if (decoder->settable_ctx_params == ((void *)0))
        decoder->settable_ctx_params = OSSL_FUNC_decoder_settable_ctx_params(fns);
    break;
    case 10:
      if (decoder->does_selection == ((void *)0))
        decoder->does_selection = OSSL_FUNC_decoder_does_selection(fns);
    break;
    case 11:
      if (decoder->decode == ((void *)0))
        decoder->decode = OSSL_FUNC_decoder_decode(fns);
    break;
    case 20:
      if (decoder->export_object == ((void *)0))
        decoder->export_object = OSSL_FUNC_decoder_export_object(fns);
    break;
    }
  }
  if (!((decoder->newctx == ((void *)0) && decoder->freectx == ((void *)0)) || (decoder->newctx != ((void *)0) && decoder->freectx != ((void *)0))) || decoder->decode == ((void *)0)) {
    ossl_decoder_free(decoder);
    (ERR_new(), ERR_set_debug("crypto/encode_decode/decoder_meth.c", 301, __func__), ERR_set_error)((60), ((264 | ((1 << 18L) | (2 << 18L)))), ((void *)0));
    return ((void *)0);
  }
  if (prov != ((void *)0) && !ossl_provider_up_ref(prov)) {
    ossl_decoder_free(decoder);
    return ((void *)0);
  }
  decoder->base.prov = prov;
  return decoder;
}

c_fn static void * construct_decoder(const OSSL_ALGORITHM * algodef, OSSL_PROVIDER * prov, void * data, int no_store) {
  struct decoder_data_st * methdata = data;
  OSSL_LIB_CTX * libctx = ossl_provider_libctx(prov);
  OSSL_NAMEMAP * namemap = ossl_namemap_stored(libctx);
  const char * names = algodef->algorithm_names;
  int id = ossl_namemap_add_names(namemap, 0, names, ':');
  void * method = ((void *)0);
  if (id != 0)
    method = ossl_decoder_from_algorithm(id, algodef, prov, no_store);
  if (method == ((void *)0))
    methdata->flag_construct_error_occurred = 1;
  return method;
}

c_fn static void destruct_decoder(void * method, void * data) {
  ossl_decoder_free(method);
}

c_fn static OSSL_DECODER * inner_ossl_decoder_fetch(struct decoder_data_st * methdata, const char * name, const char * properties) {
  OSSL_METHOD_STORE * store = get_decoder_store(methdata->libctx);
  OSSL_NAMEMAP * namemap = ossl_namemap_stored(methdata->libctx);
  const char *const propq = properties != ((void *)0) ? properties : "";
  void * method = ((void *)0);
  int unsupported;
  int id;
  if (store == ((void *)0) || namemap == ((void *)0)) {
    (ERR_new(), ERR_set_debug("crypto/encode_decode/decoder_meth.c", 367, __func__), ERR_set_error)((60), ((262 | (2 << 18L))), ((void *)0));
    return ((void *)0);
  }
  id = name != ((void *)0) ? ossl_namemap_name2num(namemap, name) : 0;
  unsupported = id == 0;
  if (id == 0 || !ossl_method_store_cache_get(store, ((void *)0), id, propq, &method)) {
    OSSL_METHOD_CONSTRUCT_METHOD mcm = { get_tmp_decoder_store, reserve_decoder_store, unreserve_decoder_store, get_decoder_from_store, put_decoder_in_store, construct_decoder, destruct_decoder };
    OSSL_PROVIDER * prov = ((void *)0);
    methdata->id = id;
    methdata->names = name;
    methdata->propquery = propq;
    methdata->flag_construct_error_occurred = 0;
    if ((method = ossl_method_construct(methdata->libctx, 21, &prov, 0, &mcm, methdata)) != ((void *)0)) {
      if (id == 0 && name != ((void *)0))
        id = ossl_namemap_name2num(namemap, name);
      if (id != 0 && methdata->tmp_store == ((void *)0)) {
        ossl_method_store_cache_set(store, prov, id, propq, method, ossl_decoder_up_ref, ossl_decoder_free);
      } else {
        if (!OSSL_DECODER_up_ref((OSSL_DECODER *)method)) {
          ossl_decoder_free(method);
          method = ((void *)0);
        }
      }
    }
    unsupported = !methdata->flag_construct_error_occurred;
  }
  if ((id != 0 || name != ((void *)0)) && method == ((void *)0)) {
    int code = unsupported ? (268 | (2 << 18L)) : (269 | (2 << 18L));
    if (name == ((void *)0))
      name = ossl_namemap_num2name(namemap, id, 0);
    (ERR_new(), ERR_set_debug("crypto/encode_decode/decoder_meth.c", 438, __func__), ERR_set_error)(60, code, "%s, Name (%s : %d), Properties (%s)", ossl_lib_ctx_get_descriptor(methdata->libctx), name == ((void *)0) ? "<null>" : name, id, properties == ((void *)0) ? "<null>" : properties);
  }
  return method;
}

c_fn OSSL_DECODER * OSSL_DECODER_fetch(OSSL_LIB_CTX * libctx, const char * name, const char * properties) {
  struct decoder_data_st methdata;
  void * method;
  methdata.libctx = libctx;
  methdata.tmp_store = ((void *)0);
  method = inner_ossl_decoder_fetch(&methdata, name, properties);
  dealloc_tmp_decoder_store(methdata.tmp_store);
  return method;
}

c_fn int ossl_decoder_store_cache_flush(OSSL_LIB_CTX * libctx) {
  OSSL_METHOD_STORE * store = get_decoder_store(libctx);
  if (store != ((void *)0))
    return ossl_method_store_cache_flush_all(store);
  return 1;
}

c_fn int ossl_decoder_store_remove_all_provided(const OSSL_PROVIDER * prov) {
  OSSL_LIB_CTX * libctx = ossl_provider_libctx(prov);
  OSSL_METHOD_STORE * store = get_decoder_store(libctx);
  if (store != ((void *)0))
    return ossl_method_store_remove_all_provided(store, prov);
  return 1;
}

c_fn const OSSL_PROVIDER * OSSL_DECODER_get0_provider(const OSSL_DECODER * decoder) {
  if (!__builtin_expect(!!((decoder != ((void *)0)) != 0), 1)) {
    (ERR_new(), ERR_set_debug("crypto/encode_decode/decoder_meth.c", 487, __func__), ERR_set_error)((60), ((258 | ((1 << 18L) | (2 << 18L)))), ((void *)0));
    return 0;
  }
  return decoder->base.prov;
}

c_fn const char * OSSL_DECODER_get0_properties(const OSSL_DECODER * decoder) {
  if (!__builtin_expect(!!((decoder != ((void *)0)) != 0), 1)) {
    (ERR_new(), ERR_set_debug("crypto/encode_decode/decoder_meth.c", 497, __func__), ERR_set_error)((60), ((258 | ((1 << 18L) | (2 << 18L)))), ((void *)0));
    return 0;
  }
  return decoder->base.algodef->property_definition;
}

c_fn const OSSL_PROPERTY_LIST * ossl_decoder_parsed_properties(const OSSL_DECODER * decoder) {
  if (!__builtin_expect(!!((decoder != ((void *)0)) != 0), 1)) {
    (ERR_new(), ERR_set_debug("crypto/encode_decode/decoder_meth.c", 508, __func__), ERR_set_error)((60), ((258 | ((1 << 18L) | (2 << 18L)))), ((void *)0));
    return 0;
  }
  return decoder->base.parsed_propdef;
}

c_fn int ossl_decoder_get_number(const OSSL_DECODER * decoder) {
  if (!__builtin_expect(!!((decoder != ((void *)0)) != 0), 1)) {
    (ERR_new(), ERR_set_debug("crypto/encode_decode/decoder_meth.c", 518, __func__), ERR_set_error)((60), ((258 | ((1 << 18L) | (2 << 18L)))), ((void *)0));
    return 0;
  }
  return decoder->base.id;
}

c_fn const char * OSSL_DECODER_get0_name(const OSSL_DECODER * decoder) {
  return decoder->base.name;
}

c_fn const char * OSSL_DECODER_get0_description(const OSSL_DECODER * decoder) {
  return decoder->base.algodef->algorithm_description;
}

c_fn int OSSL_DECODER_is_a(const OSSL_DECODER * decoder, const char * name) {
  if (decoder->base.prov != ((void *)0)) {
    OSSL_LIB_CTX * libctx = ossl_provider_libctx(decoder->base.prov);
    OSSL_NAMEMAP * namemap = ossl_namemap_stored(libctx);
    return ossl_namemap_name2num(namemap, name) == decoder->base.id;
  }
  return 0;
}

c_fn static int resolve_name(OSSL_DECODER * decoder, const char * name) {
  OSSL_LIB_CTX * libctx = ossl_provider_libctx(decoder->base.prov);
  OSSL_NAMEMAP * namemap = ossl_namemap_stored(libctx);
  return ossl_namemap_name2num(namemap, name);
}

c_fn int ossl_decoder_fast_is_a(OSSL_DECODER * decoder, const char * name, int * id_cache) {
  int id = *id_cache;
  if (id <= 0)
    *id_cache = id = resolve_name(decoder, name);
  return id > 0 && ossl_decoder_get_number(decoder) == id;
}

c_struct do_one_data_st {
  void (*user_fn)(OSSL_DECODER *, void *);
  void * user_arg;
};

c_fn static void do_one(int id, void * method, void * arg) {
  struct do_one_data_st * data = arg;
  data->user_fn(method, data->user_arg);
}

c_fn void OSSL_DECODER_do_all_provided(OSSL_LIB_CTX * libctx, void (*user_fn)(OSSL_DECODER *, void *), void * user_arg) {
  struct decoder_data_st methdata;
  struct do_one_data_st data;
  methdata.libctx = libctx;
  methdata.tmp_store = ((void *)0);
  (void)inner_ossl_decoder_fetch(&methdata, ((void *)0), ((void *)0));
  data.user_fn = user_fn;
  data.user_arg = user_arg;
  if (methdata.tmp_store != ((void *)0))
    ossl_method_store_do_all(methdata.tmp_store, &do_one, &data);
  ossl_method_store_do_all(get_decoder_store(libctx), &do_one, &data);
  dealloc_tmp_decoder_store(methdata.tmp_store);
}

c_fn int OSSL_DECODER_names_do_all(const OSSL_DECODER * decoder, void (*fn)(const char *, void *), void * data) {
  if (decoder == ((void *)0))
    return 0;
  if (decoder->base.prov != ((void *)0)) {
    OSSL_LIB_CTX * libctx = ossl_provider_libctx(decoder->base.prov);
    OSSL_NAMEMAP * namemap = ossl_namemap_stored(libctx);
    return ossl_namemap_doall_names(namemap, decoder->base.id, fn, data);
  }
  return 1;
}

c_fn const OSSL_PARAM * OSSL_DECODER_gettable_params(OSSL_DECODER * decoder) {
  if (decoder != ((void *)0) && decoder->gettable_params != ((void *)0)) {
    void * provctx = ossl_provider_ctx(OSSL_DECODER_get0_provider(decoder));
    return decoder->gettable_params(provctx);
  }
  return ((void *)0);
}

c_fn int OSSL_DECODER_get_params(OSSL_DECODER * decoder, OSSL_PARAM * params) {
  if (decoder != ((void *)0) && decoder->get_params != ((void *)0))
    return decoder->get_params(params);
  return 0;
}

c_fn const OSSL_PARAM * OSSL_DECODER_settable_ctx_params(OSSL_DECODER * decoder) {
  if (decoder != ((void *)0) && decoder->settable_ctx_params != ((void *)0)) {
    void * provctx = ossl_provider_ctx(OSSL_DECODER_get0_provider(decoder));
    return decoder->settable_ctx_params(provctx);
  }
  return ((void *)0);
}

c_fn OSSL_DECODER_CTX * OSSL_DECODER_CTX_new(void) {
  OSSL_DECODER_CTX * ctx;
  ctx = CRYPTO_zalloc((sizeof((*ctx))), "crypto/encode_decode/decoder_meth.c", 656);
  return ctx;
}

c_fn int OSSL_DECODER_CTX_set_params(OSSL_DECODER_CTX * ctx, const OSSL_PARAM * params) {
  int ok = 1;
  int i;
  int l;
  if (!__builtin_expect(!!((ctx != ((void *)0)) != 0), 1)) {
    (ERR_new(), ERR_set_debug("crypto/encode_decode/decoder_meth.c", 668, __func__), ERR_set_error)((60), ((258 | ((1 << 18L) | (2 << 18L)))), ((void *)0));
    return 0;
  }
  if (ctx->decoder_insts == ((void *)0))
    return 1;
  l = OSSL_DECODER_CTX_get_num_decoders(ctx);
  for (i = 0; i < l; i++) {
    OSSL_DECODER_INSTANCE * decoder_inst = sk_OSSL_DECODER_INSTANCE_value(ctx->decoder_insts, i);
    OSSL_DECODER * decoder = OSSL_DECODER_INSTANCE_get_decoder(decoder_inst);
    OSSL_DECODER * decoderctx = OSSL_DECODER_INSTANCE_get_decoder_ctx(decoder_inst);
    if (decoderctx == ((void *)0) || decoder->set_ctx_params == ((void *)0))
      continue;
    if (!decoder->set_ctx_params(decoderctx, params))
      ok = 0;
  }
  return ok;
}

c_fn void OSSL_DECODER_CTX_free(OSSL_DECODER_CTX * ctx) {
  if (ctx != ((void *)0)) {
    if (ctx->cleanup != ((void *)0))
      ctx->cleanup(ctx->construct_data);
    sk_OSSL_DECODER_INSTANCE_pop_free(ctx->decoder_insts, ossl_decoder_instance_free);
    ossl_pw_clear_passphrase_data(&ctx->pwdata);
    CRYPTO_free(ctx, "crypto/encode_decode/decoder_meth.c", 697);
  }
}

c_tu_end sourceTU

end OpenSSL.CryptoEncodeDecode.DecoderMeth
