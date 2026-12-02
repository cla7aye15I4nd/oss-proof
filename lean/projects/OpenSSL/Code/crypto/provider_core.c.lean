import C99.DSL

set_option maxRecDepth 2000000
set_option maxHeartbeats 0

namespace OpenSSL.Crypto.ProviderCore

open C99

c_tu_begin sourceTU "crypto/provider_core.c"

c_include "stdarg.h"


c_typedef unsigned long size_t;

c_fwd struct __va_list_tag;

c_typedef unsigned int __uint32_t;

c_typedef unsigned long __uint64_t;

c_pp "extern int vsnprintf(char *restrict, size_t, const char *restrict, __builtin_va_list ) __attribute__((nothrow));"
c_proto extern int vsnprintf(char * __s, size_t __maxlen, const char * __format, va_list __arg);

c_typedef __uint32_t uint32_t;

c_typedef __uint64_t uint64_t;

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

c_fwd struct ossl_init_settings_st;

c_typedef struct ossl_init_settings_st OPENSSL_INIT_SETTINGS;

c_fwd struct ossl_lib_ctx_st;

c_typedef struct ossl_lib_ctx_st OSSL_LIB_CTX;

c_fwd struct ossl_dispatch_st;

c_typedef struct ossl_dispatch_st OSSL_DISPATCH;

c_fwd struct ossl_item_st;

c_typedef struct ossl_item_st OSSL_ITEM;

c_fwd struct ossl_algorithm_st;

c_typedef struct ossl_algorithm_st OSSL_ALGORITHM;

c_fwd struct ossl_param_st;

c_typedef struct ossl_param_st OSSL_PARAM;

c_fwd struct ossl_core_handle_st;

c_typedef struct ossl_core_handle_st OSSL_CORE_HANDLE;

c_fwd struct openssl_core_ctx_st;

c_typedef struct openssl_core_ctx_st OPENSSL_CORE_CTX;

c_fwd struct ossl_core_bio_st;

c_typedef struct ossl_core_bio_st OSSL_CORE_BIO;

c_struct ossl_dispatch_st {
  int function_id;
  void (*function)(void);
};

c_struct ossl_item_st {
  unsigned int id;
  void * ptr;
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

c_typedef void (*OSSL_thread_stop_handler_fn)(void *);

c_typedef_fn int OSSL_provider_init_fn(const OSSL_CORE_HANDLE *, const OSSL_DISPATCH *, const OSSL_DISPATCH * *, void * *);

c_typedef_fn int OSSL_CALLBACK(const OSSL_PARAM *, void *);

c_typedef void CRYPTO_RWLOCK;

c_proto CRYPTO_RWLOCK * CRYPTO_THREAD_lock_new(void);

c_proto int CRYPTO_THREAD_read_lock(CRYPTO_RWLOCK * lock);

c_proto int CRYPTO_THREAD_write_lock(CRYPTO_RWLOCK * lock);

c_proto int CRYPTO_THREAD_unlock(CRYPTO_RWLOCK * lock);

c_proto void CRYPTO_THREAD_lock_free(CRYPTO_RWLOCK * lock);

c_proto int CRYPTO_atomic_add(int * val, int amount, int * ret, CRYPTO_RWLOCK * lock);

c_proto int OPENSSL_strcasecmp(const char * s1, const char * s2);

c_pp "void * CRYPTO_malloc(size_t, const char *, int) __attribute__((malloc));"
c_proto void * CRYPTO_malloc(size_t num, const char * file, int line);

c_pp "void * CRYPTO_zalloc(size_t, const char *, int) __attribute__((malloc));"
c_proto void * CRYPTO_zalloc(size_t num, const char * file, int line);

c_pp "void * CRYPTO_calloc(size_t, size_t, const char *, int) __attribute__((malloc));"
c_proto void * CRYPTO_calloc(size_t num, size_t size, const char * file, int line);

c_proto char * CRYPTO_strdup(const char * str, const char * file, int line);

c_proto void CRYPTO_free(void * ptr, const char * file, int line);

c_proto void CRYPTO_clear_free(void * ptr, size_t num, const char * file, int line);

c_proto void * CRYPTO_realloc(void * addr, size_t num, const char * file, int line);

c_proto void * CRYPTO_clear_realloc(void * addr, size_t old_num, size_t num, const char * file, int line);

c_proto void * CRYPTO_realloc_array(void * addr, size_t num, size_t size, const char * file, int line);

c_pp "void * CRYPTO_secure_malloc(size_t, const char *, int) __attribute__((malloc));"
c_proto void * CRYPTO_secure_malloc(size_t num, const char * file, int line);

c_pp "void * CRYPTO_secure_zalloc(size_t, const char *, int) __attribute__((malloc));"
c_proto void * CRYPTO_secure_zalloc(size_t num, const char * file, int line);

c_proto void CRYPTO_secure_free(void * ptr, const char * file, int line);

c_proto void CRYPTO_secure_clear_free(void * ptr, size_t num, const char * file, int line);

c_proto int CRYPTO_secure_allocated(const void * ptr);

c_proto void OPENSSL_cleanse(void * ptr, size_t len);

c_proto int OPENSSL_init_crypto(uint64_t opts, const OPENSSL_INIT_SETTINGS * settings);

c_proto OSSL_PARAM * OSSL_PARAM_locate(OSSL_PARAM * p, const char * key);

c_proto int OSSL_PARAM_print_to_bio(const OSSL_PARAM * params, BIO * bio, int print_values);

c_proto int OSSL_PARAM_set_utf8_ptr(OSSL_PARAM * p, const char * val);

c_proto int OSSL_PARAM_modified(const OSSL_PARAM * p);

c_typedef_fn int OSSL_INDICATOR_CALLBACK(const char *, const char *, const OSSL_PARAM *);

c_proto void OSSL_INDICATOR_get_callback(OSSL_LIB_CTX * libctx, OSSL_INDICATOR_CALLBACK * * cb);

c_typedef_fn const OSSL_PARAM * OSSL_FUNC_core_gettable_params_fn(const OSSL_CORE_HANDLE *);

c_typedef_fn int OSSL_FUNC_core_get_params_fn(const OSSL_CORE_HANDLE *, OSSL_PARAM *);

c_typedef_fn int OSSL_FUNC_core_thread_start_fn(const OSSL_CORE_HANDLE *, OSSL_thread_stop_handler_fn, void *);

c_typedef_fn OPENSSL_CORE_CTX * OSSL_FUNC_core_get_libctx_fn(const OSSL_CORE_HANDLE *);

c_typedef_fn void OSSL_FUNC_core_new_error_fn(const OSSL_CORE_HANDLE *);

c_typedef_fn void OSSL_FUNC_core_set_error_debug_fn(const OSSL_CORE_HANDLE *, const char *, int, const char *);

c_typedef_fn void OSSL_FUNC_core_vset_error_fn(const OSSL_CORE_HANDLE *, uint32_t, const char *, va_list);

c_typedef_fn int OSSL_FUNC_core_set_error_mark_fn(const OSSL_CORE_HANDLE *);

c_typedef_fn int OSSL_FUNC_core_clear_last_error_mark_fn(const OSSL_CORE_HANDLE *);

c_typedef_fn int OSSL_FUNC_core_pop_error_to_mark_fn(const OSSL_CORE_HANDLE *);

c_typedef_fn int OSSL_FUNC_core_obj_add_sigid_fn(const OSSL_CORE_HANDLE *, const char *, const char *, const char *);

c_typedef_fn int OSSL_FUNC_core_obj_create_fn(const OSSL_CORE_HANDLE *, const char *, const char *, const char *);

c_typedef_fn int OSSL_FUNC_BIO_vsnprintf_fn(char *, size_t, const char *, va_list);

c_typedef_fn void OSSL_FUNC_indicator_cb_fn(OPENSSL_CORE_CTX *, OSSL_INDICATOR_CALLBACK * *);

c_typedef_fn void OSSL_FUNC_self_test_cb_fn(OPENSSL_CORE_CTX *, OSSL_CALLBACK * *, void * *);

c_typedef_fn size_t OSSL_FUNC_get_entropy_fn(const OSSL_CORE_HANDLE *, unsigned char * *, int, size_t, size_t);

c_typedef_fn size_t OSSL_FUNC_get_user_entropy_fn(const OSSL_CORE_HANDLE *, unsigned char * *, int, size_t, size_t);

c_typedef_fn void OSSL_FUNC_cleanup_entropy_fn(const OSSL_CORE_HANDLE *, unsigned char *, size_t);

c_typedef_fn void OSSL_FUNC_cleanup_user_entropy_fn(const OSSL_CORE_HANDLE *, unsigned char *, size_t);

c_typedef_fn size_t OSSL_FUNC_get_nonce_fn(const OSSL_CORE_HANDLE *, unsigned char * *, size_t, size_t, const void *, size_t);

c_typedef_fn size_t OSSL_FUNC_get_user_nonce_fn(const OSSL_CORE_HANDLE *, unsigned char * *, size_t, size_t, const void *, size_t);

c_typedef_fn void OSSL_FUNC_cleanup_nonce_fn(const OSSL_CORE_HANDLE *, unsigned char *, size_t);

c_typedef_fn void OSSL_FUNC_cleanup_user_nonce_fn(const OSSL_CORE_HANDLE *, unsigned char *, size_t);

c_typedef_fn const char * OSSL_FUNC_provider_name_fn(const OSSL_CORE_HANDLE *);

c_typedef_fn void * OSSL_FUNC_provider_get0_provider_ctx_fn(const OSSL_CORE_HANDLE *);

c_typedef_fn const OSSL_DISPATCH * OSSL_FUNC_provider_get0_dispatch_fn(const OSSL_CORE_HANDLE *);

c_typedef_fn int OSSL_FUNC_provider_up_ref_fn(const OSSL_CORE_HANDLE *, int);

c_typedef_fn int OSSL_FUNC_provider_free_fn(const OSSL_CORE_HANDLE *, int);

c_typedef_fn void OSSL_FUNC_provider_teardown_fn(void *);

c_pp "__attribute__((unused))"
c_fn static inline OSSL_FUNC_provider_teardown_fn * OSSL_FUNC_provider_teardown(const OSSL_DISPATCH * opf) {
  return (OSSL_FUNC_provider_teardown_fn *)opf->function;
}

c_typedef_fn const OSSL_PARAM * OSSL_FUNC_provider_gettable_params_fn(void *);

c_pp "__attribute__((unused))"
c_fn static inline OSSL_FUNC_provider_gettable_params_fn * OSSL_FUNC_provider_gettable_params(const OSSL_DISPATCH * opf) {
  return (OSSL_FUNC_provider_gettable_params_fn *)opf->function;
}

c_typedef_fn int OSSL_FUNC_provider_get_params_fn(void *, OSSL_PARAM *);

c_pp "__attribute__((unused))"
c_fn static inline OSSL_FUNC_provider_get_params_fn * OSSL_FUNC_provider_get_params(const OSSL_DISPATCH * opf) {
  return (OSSL_FUNC_provider_get_params_fn *)opf->function;
}

c_typedef_fn const OSSL_ALGORITHM * OSSL_FUNC_provider_query_operation_fn(void *, int, int *);

c_pp "__attribute__((unused))"
c_fn static inline OSSL_FUNC_provider_query_operation_fn * OSSL_FUNC_provider_query_operation(const OSSL_DISPATCH * opf) {
  return (OSSL_FUNC_provider_query_operation_fn *)opf->function;
}

c_typedef_fn void OSSL_FUNC_provider_unquery_operation_fn(void *, int, const OSSL_ALGORITHM *);

c_pp "__attribute__((unused))"
c_fn static inline OSSL_FUNC_provider_unquery_operation_fn * OSSL_FUNC_provider_unquery_operation(const OSSL_DISPATCH * opf) {
  return (OSSL_FUNC_provider_unquery_operation_fn *)opf->function;
}

c_typedef_fn const OSSL_ITEM * OSSL_FUNC_provider_get_reason_strings_fn(void *);

c_pp "__attribute__((unused))"
c_fn static inline OSSL_FUNC_provider_get_reason_strings_fn * OSSL_FUNC_provider_get_reason_strings(const OSSL_DISPATCH * opf) {
  return (OSSL_FUNC_provider_get_reason_strings_fn *)opf->function;
}

c_typedef_fn int OSSL_FUNC_provider_get_capabilities_fn(void *, const char *, OSSL_CALLBACK *, void *);

c_pp "__attribute__((unused))"
c_fn static inline OSSL_FUNC_provider_get_capabilities_fn * OSSL_FUNC_provider_get_capabilities(const OSSL_DISPATCH * opf) {
  return (OSSL_FUNC_provider_get_capabilities_fn *)opf->function;
}

c_typedef_fn int OSSL_FUNC_provider_self_test_fn(void *);

c_pp "__attribute__((unused))"
c_fn static inline OSSL_FUNC_provider_self_test_fn * OSSL_FUNC_provider_self_test(const OSSL_DISPATCH * opf) {
  return (OSSL_FUNC_provider_self_test_fn *)opf->function;
}

c_typedef_fn int OSSL_FUNC_provider_random_bytes_fn(void *, int, void *, size_t, unsigned int);

c_pp "__attribute__((unused))"
c_fn static inline OSSL_FUNC_provider_random_bytes_fn * OSSL_FUNC_provider_random_bytes(const OSSL_DISPATCH * opf) {
  return (OSSL_FUNC_provider_random_bytes_fn *)opf->function;
}

c_proto int OSSL_PROVIDER_get_conf_parameters(const OSSL_PROVIDER * prov, OSSL_PARAM * params);

c_proto void * OSSL_PROVIDER_get0_provider_ctx(const OSSL_PROVIDER * prov);

c_proto const OSSL_DISPATCH * OSSL_PROVIDER_get0_dispatch(const OSSL_PROVIDER * prov);

c_proto const char * OSSL_PROVIDER_get0_name(const OSSL_PROVIDER * prov);

c_pp "extern void * memset(void *, int, size_t) __attribute__((nothrow, nonnull(1)));"
c_proto extern void * memset(void * __s, int __c, size_t __n);

c_pp "extern int strcmp(const char *, const char *) __attribute__((nothrow, pure, nonnull(1, 2)));"
c_proto extern int strcmp(const char * __s1, const char * __s2);

c_proto const char * ossl_get_modulesdir(void);

c_proto int BIO_printf(BIO * bio, const char * format, ...);

c_pp "__attribute__((unused))"
c_fn static inline int ERR_GET_LIB(unsigned long errcode) {
  if ((((errcode) & ((unsigned int)2147483647 + 1)) != 0))
    return 2;
  return (errcode >> 23L) & 255;
}

c_pp "__attribute__((unused))"
c_fn static inline int ERR_GET_REASON(unsigned long errcode) {
  if ((((errcode) & ((unsigned int)2147483647 + 1)) != 0))
    return errcode & ((unsigned int)2147483647);
  return errcode & 8388607;
}

c_struct ERR_string_data_st {
  unsigned long error;
  const char * string;
};

c_typedef struct ERR_string_data_st ERR_STRING_DATA;

c_proto void ERR_new(void);

c_proto void ERR_set_debug(const char * file, int line, const char * func);

c_proto void ERR_set_error(int lib, int reason, const char * fmt, ...);

c_proto void ERR_vset_error(int lib, int reason, const char * fmt, va_list args);

c_proto int ERR_load_strings(int lib, ERR_STRING_DATA * str);

c_proto int ERR_unload_strings(int lib, ERR_STRING_DATA * str);

c_proto int ERR_get_next_error_library(void);

c_proto int ERR_set_mark(void);

c_proto int ERR_pop_to_mark(void);

c_proto int ERR_clear_last_mark(void);

c_proto int ERR_count_to_mark(void);

c_proto char * ossl_safe_getenv(const char * name);

c_proto int ossl_lib_ctx_is_default(OSSL_LIB_CTX * ctx);

c_proto void * ossl_lib_ctx_get_data(OSSL_LIB_CTX * arg0, int arg1);

c_proto int ossl_lib_ctx_set_new_providers_loaded(OSSL_LIB_CTX * ctx);

c_proto int ossl_init_thread_start(const void * index, void * arg, OSSL_thread_stop_handler_fn handfn);

c_proto int ossl_init_thread_deregister(void * index);

c_proto int ossl_decoder_store_cache_flush(OSSL_LIB_CTX * libctx);

c_proto int ossl_decoder_store_remove_all_provided(const OSSL_PROVIDER * prov);

c_proto int ossl_decoder_cache_flush(OSSL_LIB_CTX * libctx);

c_proto int ossl_encoder_store_cache_flush(OSSL_LIB_CTX * libctx);

c_proto int ossl_encoder_store_remove_all_provided(const OSSL_PROVIDER * prov);

c_proto int OBJ_txt2nid(const char * s);

c_proto int OBJ_create(const char * oid, const char * sn, const char * ln);

c_proto int OBJ_find_sigid_algs(int signid, int * pdig_nid, int * ppkey_nid);

c_proto int OBJ_add_sigid(int signid, int dig_id, int pkey_id);

c_proto int ossl_store_loader_store_cache_flush(OSSL_LIB_CTX * libctx);

c_proto int ossl_store_loader_store_remove_all_provided(const OSSL_PROVIDER * prov);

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

c_proto int evp_method_store_cache_flush(OSSL_LIB_CTX * libctx);

c_proto int evp_method_store_remove_all_provided(const OSSL_PROVIDER * prov);

c_proto char * evp_get_global_properties_str(OSSL_LIB_CTX * libctx, int loadconfig);

c_proto size_t ossl_rand_get_entropy(OSSL_LIB_CTX * ctx, unsigned char * * pout, int entropy, size_t min_len, size_t max_len);

c_proto size_t ossl_rand_get_user_entropy(OSSL_LIB_CTX * ctx, unsigned char * * pout, int entropy, size_t min_len, size_t max_len);

c_proto void ossl_rand_cleanup_entropy(OSSL_LIB_CTX * ctx, unsigned char * buf, size_t len);

c_proto void ossl_rand_cleanup_user_entropy(OSSL_LIB_CTX * ctx, unsigned char * buf, size_t len);

c_proto size_t ossl_rand_get_nonce(OSSL_LIB_CTX * ctx, unsigned char * * pout, size_t min_len, size_t max_len, const void * salt, size_t salt_len);

c_proto size_t ossl_rand_get_user_nonce(OSSL_LIB_CTX * ctx, unsigned char * * pout, size_t min_len, size_t max_len, const void * salt, size_t salt_len);

c_proto void ossl_rand_cleanup_nonce(OSSL_LIB_CTX * ctx, unsigned char * buf, size_t len);

c_proto void ossl_rand_cleanup_user_nonce(OSSL_LIB_CTX * ctx, unsigned char * buf, size_t len);

c_proto int ossl_rand_check_random_provider_on_load(OSSL_LIB_CTX * ctx, OSSL_PROVIDER * prov);

c_proto int ossl_rand_check_random_provider_on_unload(OSSL_LIB_CTX * ctx, OSSL_PROVIDER * prov);

c_typedef void (*DSO_FUNC_TYPE)(void);

c_fwd struct dso_st;

c_typedef struct dso_st DSO;

c_fwd struct dso_meth_st;

c_typedef struct dso_meth_st DSO_METHOD;

c_proto DSO * DSO_new(void);

c_proto int DSO_free(DSO * dso);

c_proto long DSO_ctrl(DSO * dso, int cmd, long larg, void * parg);

c_proto const char * DSO_get_filename(DSO * dso);

c_proto char * DSO_convert_filename(DSO * dso, const char * filename);

c_proto char * DSO_merge(DSO * dso, const char * filespec1, const char * filespec2);

c_proto DSO * DSO_load(DSO * dso, const char * filename, DSO_METHOD * meth, int flags);

c_proto DSO_FUNC_TYPE DSO_bind_func(DSO * dso, const char * symname);

c_proto OSSL_PROVIDER * ossl_provider_find(OSSL_LIB_CTX * libctx, const char * name, int noconfig);

c_proto int ossl_provider_up_ref(OSSL_PROVIDER * prov);

c_proto void ossl_provider_free(OSSL_PROVIDER * prov);

c_proto int ossl_provider_set_module_path(OSSL_PROVIDER * prov, const char * module_path);

c_proto int ossl_provider_up_ref_parent(OSSL_PROVIDER * prov, int activate);

c_proto int ossl_provider_free_parent(OSSL_PROVIDER * prov, int deactivate);

c_proto int ossl_provider_activate(OSSL_PROVIDER * prov, int upcalls, int aschild);

c_proto int ossl_provider_deactivate(OSSL_PROVIDER * prov, int removechildren);

c_proto const char * ossl_provider_name(const OSSL_PROVIDER * prov);

c_proto const char * ossl_provider_module_path(const OSSL_PROVIDER * prov);

c_proto void ossl_provider_teardown(const OSSL_PROVIDER * prov);

c_proto OSSL_CORE_BIO * ossl_core_bio_new_file(const char * filename, const char * mode);

c_proto OSSL_CORE_BIO * ossl_core_bio_new_mem_buf(const void * buf, int len);

c_proto int ossl_core_bio_read_ex(OSSL_CORE_BIO * cb, void * data, size_t dlen, size_t * readbytes);

c_proto int ossl_core_bio_write_ex(OSSL_CORE_BIO * cb, const void * data, size_t dlen, size_t * written);

c_proto int ossl_core_bio_gets(OSSL_CORE_BIO * cb, char * buf, int size);

c_proto int ossl_core_bio_puts(OSSL_CORE_BIO * cb, const char * buf);

c_proto long ossl_core_bio_ctrl(OSSL_CORE_BIO * cb, int cmd, long larg, void * parg);

c_proto int ossl_core_bio_up_ref(OSSL_CORE_BIO * cb);

c_proto int ossl_core_bio_free(OSSL_CORE_BIO * cb);

c_proto int ossl_core_bio_vprintf(OSSL_CORE_BIO * cb, const char * format, va_list args);

c_typedef struct {
  char * name;
  char * value;
} INFOPAIR;

c_fwd struct stack_st_INFOPAIR;

c_typedef void (*sk_INFOPAIR_freefunc)(INFOPAIR *);

c_typedef INFOPAIR * (*sk_INFOPAIR_copyfunc)(const INFOPAIR *);

c_fn static inline void sk_INFOPAIR_freefunc_thunk(OPENSSL_sk_freefunc freefunc_arg, void * ptr) {
  sk_INFOPAIR_freefunc freefunc = (sk_INFOPAIR_freefunc)freefunc_arg;
  freefunc((INFOPAIR *)ptr);
}

c_fn static inline void * sk_INFOPAIR_copyfunc_thunk(OPENSSL_sk_copyfunc copyfunc_arg, const void * ptr) {
  sk_INFOPAIR_copyfunc copyfunc = (sk_INFOPAIR_copyfunc)copyfunc_arg;
  return (void *)copyfunc((const INFOPAIR *)ptr);
}

c_fn static inline int sk_INFOPAIR_cmpfunc_thunk(int (*cmp)(const void *, const void *), const void * a, const void * b) {
  int (*realcmp)(const INFOPAIR *const *, const INFOPAIR *const *) = (int (*)(const INFOPAIR *const *, const INFOPAIR *const *))(cmp);
  const INFOPAIR *const * at = (const INFOPAIR *const *)a;
  const INFOPAIR *const * bt = (const INFOPAIR *const *)b;
  return realcmp(at, bt);
}

c_pp "__attribute__((unused))"
c_fn static inline int sk_INFOPAIR_num(const struct stack_st_INFOPAIR * sk) {
  return OPENSSL_sk_num((const OPENSSL_STACK *)sk);
}

c_pp "__attribute__((unused))"
c_fn static inline INFOPAIR * sk_INFOPAIR_value(const struct stack_st_INFOPAIR * sk, int idx) {
  return (INFOPAIR *)OPENSSL_sk_value((const OPENSSL_STACK *)sk, idx);
}

c_pp "__attribute__((unused))"
c_fn static inline struct stack_st_INFOPAIR * sk_INFOPAIR_new_null(void) {
  OPENSSL_STACK * ret = OPENSSL_sk_new_null();
  OPENSSL_sk_freefunc_thunk f_thunk;
  f_thunk = (OPENSSL_sk_freefunc_thunk)sk_INFOPAIR_freefunc_thunk;
  OPENSSL_sk_set_cmp_thunks(ret, sk_INFOPAIR_cmpfunc_thunk);
  OPENSSL_sk_set_copy_thunks(ret, sk_INFOPAIR_copyfunc_thunk);
  return (struct stack_st_INFOPAIR *)OPENSSL_sk_set_thunks(ret, f_thunk);
}

c_pp "__attribute__((unused))"
c_fn static inline int sk_INFOPAIR_push(struct stack_st_INFOPAIR * sk, INFOPAIR * ptr) {
  return OPENSSL_sk_push((OPENSSL_STACK *)sk, (const void *)ptr);
}

c_pp "__attribute__((unused))"
c_fn static inline void sk_INFOPAIR_pop_free(struct stack_st_INFOPAIR * sk, sk_INFOPAIR_freefunc freefunc) {
  OPENSSL_sk_freefunc_thunk f_thunk;
  f_thunk = (OPENSSL_sk_freefunc_thunk)sk_INFOPAIR_freefunc_thunk;
  sk = (struct stack_st_INFOPAIR *)OPENSSL_sk_set_thunks((OPENSSL_STACK *)sk, f_thunk);
  OPENSSL_sk_pop_free((OPENSSL_STACK *)sk, (OPENSSL_sk_freefunc)freefunc);
}

c_pp "__attribute__((unused))"
c_fn static inline struct stack_st_INFOPAIR * sk_INFOPAIR_deep_copy(const struct stack_st_INFOPAIR * sk, sk_INFOPAIR_copyfunc copyfunc, sk_INFOPAIR_freefunc freefunc) {
  OPENSSL_STACK * ret = OPENSSL_sk_deep_copy((const OPENSSL_STACK *)sk, (OPENSSL_sk_copyfunc)copyfunc, (OPENSSL_sk_freefunc)freefunc);
  OPENSSL_sk_freefunc_thunk f_thunk;
  f_thunk = (OPENSSL_sk_freefunc_thunk)sk_INFOPAIR_freefunc_thunk;
  OPENSSL_sk_set_cmp_thunks(ret, sk_INFOPAIR_cmpfunc_thunk);
  OPENSSL_sk_set_copy_thunks(ret, sk_INFOPAIR_copyfunc_thunk);
  return (struct stack_st_INFOPAIR *)OPENSSL_sk_set_thunks(ret, f_thunk);
}

c_typedef struct {
  char * name;
  char * path;
  OSSL_provider_init_fn * init;
  struct stack_st_INFOPAIR * parameters;
  unsigned int is_fallback : 1;
} OSSL_PROVIDER_INFO;

c_global extern const OSSL_PROVIDER_INFO ossl_predefined_providers[];

c_proto void ossl_provider_info_clear(OSSL_PROVIDER_INFO * info);

c_proto int ossl_provider_info_add_parameter(OSSL_PROVIDER_INFO * provinfo, const char * name, const char * value);

c_proto void ossl_provider_store_free(void * arg0);

c_proto void OSSL_SELF_TEST_get_callback(OSSL_LIB_CTX * libctx, OSSL_CALLBACK * * cb, void * * cbarg);

c_proto static OSSL_PROVIDER * provider_new(const char * name, OSSL_provider_init_fn * init_function, struct stack_st_INFOPAIR * parameters);

c_typedef struct {
  OSSL_PROVIDER * prov;
  int (*create_cb)(const OSSL_CORE_HANDLE *, void *);
  int (*remove_cb)(const OSSL_CORE_HANDLE *, void *);
  int (*global_props_cb)(const char *, void *);
  void * cbdata;
} OSSL_PROVIDER_CHILD_CB;

c_fwd struct stack_st_OSSL_PROVIDER_CHILD_CB;

c_typedef int (*sk_OSSL_PROVIDER_CHILD_CB_compfunc)(const OSSL_PROVIDER_CHILD_CB *const *, const OSSL_PROVIDER_CHILD_CB *const *);

c_typedef void (*sk_OSSL_PROVIDER_CHILD_CB_freefunc)(OSSL_PROVIDER_CHILD_CB *);

c_typedef OSSL_PROVIDER_CHILD_CB * (*sk_OSSL_PROVIDER_CHILD_CB_copyfunc)(const OSSL_PROVIDER_CHILD_CB *);

c_fn static inline void sk_OSSL_PROVIDER_CHILD_CB_freefunc_thunk(OPENSSL_sk_freefunc freefunc_arg, void * ptr) {
  sk_OSSL_PROVIDER_CHILD_CB_freefunc freefunc = (sk_OSSL_PROVIDER_CHILD_CB_freefunc)freefunc_arg;
  freefunc((OSSL_PROVIDER_CHILD_CB *)ptr);
}

c_fn static inline void * sk_OSSL_PROVIDER_CHILD_CB_copyfunc_thunk(OPENSSL_sk_copyfunc copyfunc_arg, const void * ptr) {
  sk_OSSL_PROVIDER_CHILD_CB_copyfunc copyfunc = (sk_OSSL_PROVIDER_CHILD_CB_copyfunc)copyfunc_arg;
  return (void *)copyfunc((const OSSL_PROVIDER_CHILD_CB *)ptr);
}

c_fn static inline int sk_OSSL_PROVIDER_CHILD_CB_cmpfunc_thunk(int (*cmp)(const void *, const void *), const void * a, const void * b) {
  int (*realcmp)(const OSSL_PROVIDER_CHILD_CB *const *, const OSSL_PROVIDER_CHILD_CB *const *) = (int (*)(const OSSL_PROVIDER_CHILD_CB *const *, const OSSL_PROVIDER_CHILD_CB *const *))(cmp);
  const OSSL_PROVIDER_CHILD_CB *const * at = (const OSSL_PROVIDER_CHILD_CB *const *)a;
  const OSSL_PROVIDER_CHILD_CB *const * bt = (const OSSL_PROVIDER_CHILD_CB *const *)b;
  return realcmp(at, bt);
}

c_pp "__attribute__((unused))"
c_fn static inline int sk_OSSL_PROVIDER_CHILD_CB_num(const struct stack_st_OSSL_PROVIDER_CHILD_CB * sk) {
  return OPENSSL_sk_num((const OPENSSL_STACK *)sk);
}

c_pp "__attribute__((unused))"
c_fn static inline OSSL_PROVIDER_CHILD_CB * sk_OSSL_PROVIDER_CHILD_CB_value(const struct stack_st_OSSL_PROVIDER_CHILD_CB * sk, int idx) {
  return (OSSL_PROVIDER_CHILD_CB *)OPENSSL_sk_value((const OPENSSL_STACK *)sk, idx);
}

c_pp "__attribute__((unused))"
c_fn static inline struct stack_st_OSSL_PROVIDER_CHILD_CB * sk_OSSL_PROVIDER_CHILD_CB_new(sk_OSSL_PROVIDER_CHILD_CB_compfunc compare) {
  OPENSSL_STACK * ret = OPENSSL_sk_new((OPENSSL_sk_compfunc)compare);
  OPENSSL_sk_freefunc_thunk f_thunk;
  f_thunk = (OPENSSL_sk_freefunc_thunk)sk_OSSL_PROVIDER_CHILD_CB_freefunc_thunk;
  OPENSSL_sk_set_cmp_thunks(ret, sk_OSSL_PROVIDER_CHILD_CB_cmpfunc_thunk);
  OPENSSL_sk_set_copy_thunks(ret, sk_OSSL_PROVIDER_CHILD_CB_copyfunc_thunk);
  return (struct stack_st_OSSL_PROVIDER_CHILD_CB *)OPENSSL_sk_set_thunks(ret, f_thunk);
}

c_pp "__attribute__((unused))"
c_fn static inline struct stack_st_OSSL_PROVIDER_CHILD_CB * sk_OSSL_PROVIDER_CHILD_CB_new_null(void) {
  OPENSSL_STACK * ret = OPENSSL_sk_new_null();
  OPENSSL_sk_freefunc_thunk f_thunk;
  f_thunk = (OPENSSL_sk_freefunc_thunk)sk_OSSL_PROVIDER_CHILD_CB_freefunc_thunk;
  OPENSSL_sk_set_cmp_thunks(ret, sk_OSSL_PROVIDER_CHILD_CB_cmpfunc_thunk);
  OPENSSL_sk_set_copy_thunks(ret, sk_OSSL_PROVIDER_CHILD_CB_copyfunc_thunk);
  return (struct stack_st_OSSL_PROVIDER_CHILD_CB *)OPENSSL_sk_set_thunks(ret, f_thunk);
}

c_pp "__attribute__((unused))"
c_fn static inline struct stack_st_OSSL_PROVIDER_CHILD_CB * sk_OSSL_PROVIDER_CHILD_CB_new_reserve(sk_OSSL_PROVIDER_CHILD_CB_compfunc compare, int n) {
  OPENSSL_STACK * ret = OPENSSL_sk_new_reserve((OPENSSL_sk_compfunc)compare, n);
  OPENSSL_sk_freefunc_thunk f_thunk;
  f_thunk = (OPENSSL_sk_freefunc_thunk)sk_OSSL_PROVIDER_CHILD_CB_freefunc_thunk;
  OPENSSL_sk_set_cmp_thunks(ret, sk_OSSL_PROVIDER_CHILD_CB_cmpfunc_thunk);
  OPENSSL_sk_set_copy_thunks(ret, sk_OSSL_PROVIDER_CHILD_CB_copyfunc_thunk);
  return (struct stack_st_OSSL_PROVIDER_CHILD_CB *)OPENSSL_sk_set_thunks(ret, f_thunk);
}

c_pp "__attribute__((unused))"
c_fn static inline int sk_OSSL_PROVIDER_CHILD_CB_reserve(struct stack_st_OSSL_PROVIDER_CHILD_CB * sk, int n) {
  return OPENSSL_sk_reserve((OPENSSL_STACK *)sk, n);
}

c_pp "__attribute__((unused))"
c_fn static inline void sk_OSSL_PROVIDER_CHILD_CB_free(struct stack_st_OSSL_PROVIDER_CHILD_CB * sk) {
  OPENSSL_sk_free((OPENSSL_STACK *)sk);
}

c_pp "__attribute__((unused))"
c_fn static inline void sk_OSSL_PROVIDER_CHILD_CB_zero(struct stack_st_OSSL_PROVIDER_CHILD_CB * sk) {
  OPENSSL_sk_zero((OPENSSL_STACK *)sk);
}

c_pp "__attribute__((unused))"
c_fn static inline OSSL_PROVIDER_CHILD_CB * sk_OSSL_PROVIDER_CHILD_CB_delete(struct stack_st_OSSL_PROVIDER_CHILD_CB * sk, int i) {
  return (OSSL_PROVIDER_CHILD_CB *)OPENSSL_sk_delete((OPENSSL_STACK *)sk, i);
}

c_pp "__attribute__((unused))"
c_fn static inline OSSL_PROVIDER_CHILD_CB * sk_OSSL_PROVIDER_CHILD_CB_delete_ptr(struct stack_st_OSSL_PROVIDER_CHILD_CB * sk, OSSL_PROVIDER_CHILD_CB * ptr) {
  return (OSSL_PROVIDER_CHILD_CB *)OPENSSL_sk_delete_ptr((OPENSSL_STACK *)sk, (const void *)ptr);
}

c_pp "__attribute__((unused))"
c_fn static inline int sk_OSSL_PROVIDER_CHILD_CB_push(struct stack_st_OSSL_PROVIDER_CHILD_CB * sk, OSSL_PROVIDER_CHILD_CB * ptr) {
  return OPENSSL_sk_push((OPENSSL_STACK *)sk, (const void *)ptr);
}

c_pp "__attribute__((unused))"
c_fn static inline int sk_OSSL_PROVIDER_CHILD_CB_unshift(struct stack_st_OSSL_PROVIDER_CHILD_CB * sk, OSSL_PROVIDER_CHILD_CB * ptr) {
  return OPENSSL_sk_unshift((OPENSSL_STACK *)sk, (const void *)ptr);
}

c_pp "__attribute__((unused))"
c_fn static inline OSSL_PROVIDER_CHILD_CB * sk_OSSL_PROVIDER_CHILD_CB_pop(struct stack_st_OSSL_PROVIDER_CHILD_CB * sk) {
  return (OSSL_PROVIDER_CHILD_CB *)OPENSSL_sk_pop((OPENSSL_STACK *)sk);
}

c_pp "__attribute__((unused))"
c_fn static inline OSSL_PROVIDER_CHILD_CB * sk_OSSL_PROVIDER_CHILD_CB_shift(struct stack_st_OSSL_PROVIDER_CHILD_CB * sk) {
  return (OSSL_PROVIDER_CHILD_CB *)OPENSSL_sk_shift((OPENSSL_STACK *)sk);
}

c_pp "__attribute__((unused))"
c_fn static inline void sk_OSSL_PROVIDER_CHILD_CB_pop_free(struct stack_st_OSSL_PROVIDER_CHILD_CB * sk, sk_OSSL_PROVIDER_CHILD_CB_freefunc freefunc) {
  OPENSSL_sk_freefunc_thunk f_thunk;
  f_thunk = (OPENSSL_sk_freefunc_thunk)sk_OSSL_PROVIDER_CHILD_CB_freefunc_thunk;
  sk = (struct stack_st_OSSL_PROVIDER_CHILD_CB *)OPENSSL_sk_set_thunks((OPENSSL_STACK *)sk, f_thunk);
  OPENSSL_sk_pop_free((OPENSSL_STACK *)sk, (OPENSSL_sk_freefunc)freefunc);
}

c_pp "__attribute__((unused))"
c_fn static inline int sk_OSSL_PROVIDER_CHILD_CB_insert(struct stack_st_OSSL_PROVIDER_CHILD_CB * sk, OSSL_PROVIDER_CHILD_CB * ptr, int idx) {
  return OPENSSL_sk_insert((OPENSSL_STACK *)sk, (const void *)ptr, idx);
}

c_pp "__attribute__((unused))"
c_fn static inline OSSL_PROVIDER_CHILD_CB * sk_OSSL_PROVIDER_CHILD_CB_set(struct stack_st_OSSL_PROVIDER_CHILD_CB * sk, int idx, OSSL_PROVIDER_CHILD_CB * ptr) {
  return (OSSL_PROVIDER_CHILD_CB *)OPENSSL_sk_set((OPENSSL_STACK *)sk, idx, (const void *)ptr);
}

c_pp "__attribute__((unused))"
c_fn static inline int sk_OSSL_PROVIDER_CHILD_CB_find(const struct stack_st_OSSL_PROVIDER_CHILD_CB * sk, OSSL_PROVIDER_CHILD_CB * ptr) {
  return OPENSSL_sk_find((const OPENSSL_STACK *)sk, (const void *)ptr);
}

c_pp "__attribute__((unused))"
c_fn static inline int sk_OSSL_PROVIDER_CHILD_CB_find_ex(const struct stack_st_OSSL_PROVIDER_CHILD_CB * sk, OSSL_PROVIDER_CHILD_CB * ptr) {
  return OPENSSL_sk_find_ex((const OPENSSL_STACK *)sk, (const void *)ptr);
}

c_pp "__attribute__((unused))"
c_fn static inline int sk_OSSL_PROVIDER_CHILD_CB_find_all(const struct stack_st_OSSL_PROVIDER_CHILD_CB * sk, OSSL_PROVIDER_CHILD_CB * ptr, int * pnum) {
  return OPENSSL_sk_find_all((const OPENSSL_STACK *)sk, (const void *)ptr, pnum);
}

c_pp "__attribute__((unused))"
c_fn static inline void sk_OSSL_PROVIDER_CHILD_CB_sort(struct stack_st_OSSL_PROVIDER_CHILD_CB * sk) {
  OPENSSL_sk_sort((OPENSSL_STACK *)sk);
}

c_pp "__attribute__((unused))"
c_fn static inline int sk_OSSL_PROVIDER_CHILD_CB_is_sorted(const struct stack_st_OSSL_PROVIDER_CHILD_CB * sk) {
  return OPENSSL_sk_is_sorted((const OPENSSL_STACK *)sk);
}

c_pp "__attribute__((unused))"
c_fn static inline struct stack_st_OSSL_PROVIDER_CHILD_CB * sk_OSSL_PROVIDER_CHILD_CB_dup(const struct stack_st_OSSL_PROVIDER_CHILD_CB * sk) {
  OPENSSL_STACK * ret = OPENSSL_sk_dup((const OPENSSL_STACK *)sk);
  OPENSSL_sk_freefunc_thunk f_thunk;
  f_thunk = (OPENSSL_sk_freefunc_thunk)sk_OSSL_PROVIDER_CHILD_CB_freefunc_thunk;
  OPENSSL_sk_set_cmp_thunks(ret, sk_OSSL_PROVIDER_CHILD_CB_cmpfunc_thunk);
  OPENSSL_sk_set_copy_thunks(ret, sk_OSSL_PROVIDER_CHILD_CB_copyfunc_thunk);
  return (struct stack_st_OSSL_PROVIDER_CHILD_CB *)OPENSSL_sk_set_thunks(ret, f_thunk);
}

c_pp "__attribute__((unused))"
c_fn static inline struct stack_st_OSSL_PROVIDER_CHILD_CB * sk_OSSL_PROVIDER_CHILD_CB_deep_copy(const struct stack_st_OSSL_PROVIDER_CHILD_CB * sk, sk_OSSL_PROVIDER_CHILD_CB_copyfunc copyfunc, sk_OSSL_PROVIDER_CHILD_CB_freefunc freefunc) {
  OPENSSL_STACK * ret = OPENSSL_sk_deep_copy((const OPENSSL_STACK *)sk, (OPENSSL_sk_copyfunc)copyfunc, (OPENSSL_sk_freefunc)freefunc);
  OPENSSL_sk_freefunc_thunk f_thunk;
  f_thunk = (OPENSSL_sk_freefunc_thunk)sk_OSSL_PROVIDER_CHILD_CB_freefunc_thunk;
  OPENSSL_sk_set_cmp_thunks(ret, sk_OSSL_PROVIDER_CHILD_CB_cmpfunc_thunk);
  OPENSSL_sk_set_copy_thunks(ret, sk_OSSL_PROVIDER_CHILD_CB_copyfunc_thunk);
  return (struct stack_st_OSSL_PROVIDER_CHILD_CB *)OPENSSL_sk_set_thunks(ret, f_thunk);
}

c_pp "__attribute__((unused))"
c_fn static inline sk_OSSL_PROVIDER_CHILD_CB_compfunc sk_OSSL_PROVIDER_CHILD_CB_set_cmp_func(struct stack_st_OSSL_PROVIDER_CHILD_CB * sk, sk_OSSL_PROVIDER_CHILD_CB_compfunc compare) {
  return (sk_OSSL_PROVIDER_CHILD_CB_compfunc)OPENSSL_sk_set_cmp_func((OPENSSL_STACK *)sk, (OPENSSL_sk_compfunc)compare);
}

c_fwd struct provider_store_st;

c_struct ossl_provider_st {
  unsigned int flag_initialized : 1;
  unsigned int flag_activated : 1;
  CRYPTO_RWLOCK * flag_lock;
  CRYPTO_REF_COUNT refcnt;
  CRYPTO_RWLOCK * activatecnt_lock;
  int activatecnt;
  char * name;
  char * path;
  DSO * module;
  OSSL_provider_init_fn * init_function;
  struct stack_st_INFOPAIR * parameters;
  OSSL_LIB_CTX * libctx;
  struct provider_store_st * store;
  int error_lib;
  ERR_STRING_DATA * error_strings;
  OSSL_FUNC_provider_teardown_fn * teardown;
  OSSL_FUNC_provider_gettable_params_fn * gettable_params;
  OSSL_FUNC_provider_get_params_fn * get_params;
  OSSL_FUNC_provider_get_capabilities_fn * get_capabilities;
  OSSL_FUNC_provider_self_test_fn * self_test;
  OSSL_FUNC_provider_random_bytes_fn * random_bytes;
  OSSL_FUNC_provider_query_operation_fn * query_operation;
  OSSL_FUNC_provider_unquery_operation_fn * unquery_operation;
  unsigned char * operation_bits;
  size_t operation_bits_sz;
  CRYPTO_RWLOCK * opbits_lock;
  const OSSL_CORE_HANDLE * handle;
  unsigned int ischild : 1;
  void * provctx;
  const OSSL_DISPATCH * dispatch;
};

c_fwd struct stack_st_OSSL_PROVIDER;

c_typedef int (*sk_OSSL_PROVIDER_compfunc)(const OSSL_PROVIDER *const *, const OSSL_PROVIDER *const *);

c_typedef void (*sk_OSSL_PROVIDER_freefunc)(OSSL_PROVIDER *);

c_typedef OSSL_PROVIDER * (*sk_OSSL_PROVIDER_copyfunc)(const OSSL_PROVIDER *);

c_fn static inline void sk_OSSL_PROVIDER_freefunc_thunk(OPENSSL_sk_freefunc freefunc_arg, void * ptr) {
  sk_OSSL_PROVIDER_freefunc freefunc = (sk_OSSL_PROVIDER_freefunc)freefunc_arg;
  freefunc((OSSL_PROVIDER *)ptr);
}

c_fn static inline void * sk_OSSL_PROVIDER_copyfunc_thunk(OPENSSL_sk_copyfunc copyfunc_arg, const void * ptr) {
  sk_OSSL_PROVIDER_copyfunc copyfunc = (sk_OSSL_PROVIDER_copyfunc)copyfunc_arg;
  return (void *)copyfunc((const OSSL_PROVIDER *)ptr);
}

c_fn static inline int sk_OSSL_PROVIDER_cmpfunc_thunk(int (*cmp)(const void *, const void *), const void * a, const void * b) {
  int (*realcmp)(const OSSL_PROVIDER *const *, const OSSL_PROVIDER *const *) = (int (*)(const OSSL_PROVIDER *const *, const OSSL_PROVIDER *const *))(cmp);
  const OSSL_PROVIDER *const * at = (const OSSL_PROVIDER *const *)a;
  const OSSL_PROVIDER *const * bt = (const OSSL_PROVIDER *const *)b;
  return realcmp(at, bt);
}

c_pp "__attribute__((unused))"
c_fn static inline int sk_OSSL_PROVIDER_num(const struct stack_st_OSSL_PROVIDER * sk) {
  return OPENSSL_sk_num((const OPENSSL_STACK *)sk);
}

c_pp "__attribute__((unused))"
c_fn static inline OSSL_PROVIDER * sk_OSSL_PROVIDER_value(const struct stack_st_OSSL_PROVIDER * sk, int idx) {
  return (OSSL_PROVIDER *)OPENSSL_sk_value((const OPENSSL_STACK *)sk, idx);
}

c_pp "__attribute__((unused))"
c_fn static inline struct stack_st_OSSL_PROVIDER * sk_OSSL_PROVIDER_new(sk_OSSL_PROVIDER_compfunc compare) {
  OPENSSL_STACK * ret = OPENSSL_sk_new((OPENSSL_sk_compfunc)compare);
  OPENSSL_sk_freefunc_thunk f_thunk;
  f_thunk = (OPENSSL_sk_freefunc_thunk)sk_OSSL_PROVIDER_freefunc_thunk;
  OPENSSL_sk_set_cmp_thunks(ret, sk_OSSL_PROVIDER_cmpfunc_thunk);
  OPENSSL_sk_set_copy_thunks(ret, sk_OSSL_PROVIDER_copyfunc_thunk);
  return (struct stack_st_OSSL_PROVIDER *)OPENSSL_sk_set_thunks(ret, f_thunk);
}

c_pp "__attribute__((unused))"
c_fn static inline struct stack_st_OSSL_PROVIDER * sk_OSSL_PROVIDER_new_null(void) {
  OPENSSL_STACK * ret = OPENSSL_sk_new_null();
  OPENSSL_sk_freefunc_thunk f_thunk;
  f_thunk = (OPENSSL_sk_freefunc_thunk)sk_OSSL_PROVIDER_freefunc_thunk;
  OPENSSL_sk_set_cmp_thunks(ret, sk_OSSL_PROVIDER_cmpfunc_thunk);
  OPENSSL_sk_set_copy_thunks(ret, sk_OSSL_PROVIDER_copyfunc_thunk);
  return (struct stack_st_OSSL_PROVIDER *)OPENSSL_sk_set_thunks(ret, f_thunk);
}

c_pp "__attribute__((unused))"
c_fn static inline struct stack_st_OSSL_PROVIDER * sk_OSSL_PROVIDER_new_reserve(sk_OSSL_PROVIDER_compfunc compare, int n) {
  OPENSSL_STACK * ret = OPENSSL_sk_new_reserve((OPENSSL_sk_compfunc)compare, n);
  OPENSSL_sk_freefunc_thunk f_thunk;
  f_thunk = (OPENSSL_sk_freefunc_thunk)sk_OSSL_PROVIDER_freefunc_thunk;
  OPENSSL_sk_set_cmp_thunks(ret, sk_OSSL_PROVIDER_cmpfunc_thunk);
  OPENSSL_sk_set_copy_thunks(ret, sk_OSSL_PROVIDER_copyfunc_thunk);
  return (struct stack_st_OSSL_PROVIDER *)OPENSSL_sk_set_thunks(ret, f_thunk);
}

c_pp "__attribute__((unused))"
c_fn static inline int sk_OSSL_PROVIDER_reserve(struct stack_st_OSSL_PROVIDER * sk, int n) {
  return OPENSSL_sk_reserve((OPENSSL_STACK *)sk, n);
}

c_pp "__attribute__((unused))"
c_fn static inline void sk_OSSL_PROVIDER_free(struct stack_st_OSSL_PROVIDER * sk) {
  OPENSSL_sk_free((OPENSSL_STACK *)sk);
}

c_pp "__attribute__((unused))"
c_fn static inline void sk_OSSL_PROVIDER_zero(struct stack_st_OSSL_PROVIDER * sk) {
  OPENSSL_sk_zero((OPENSSL_STACK *)sk);
}

c_pp "__attribute__((unused))"
c_fn static inline OSSL_PROVIDER * sk_OSSL_PROVIDER_delete(struct stack_st_OSSL_PROVIDER * sk, int i) {
  return (OSSL_PROVIDER *)OPENSSL_sk_delete((OPENSSL_STACK *)sk, i);
}

c_pp "__attribute__((unused))"
c_fn static inline OSSL_PROVIDER * sk_OSSL_PROVIDER_delete_ptr(struct stack_st_OSSL_PROVIDER * sk, OSSL_PROVIDER * ptr) {
  return (OSSL_PROVIDER *)OPENSSL_sk_delete_ptr((OPENSSL_STACK *)sk, (const void *)ptr);
}

c_pp "__attribute__((unused))"
c_fn static inline int sk_OSSL_PROVIDER_push(struct stack_st_OSSL_PROVIDER * sk, OSSL_PROVIDER * ptr) {
  return OPENSSL_sk_push((OPENSSL_STACK *)sk, (const void *)ptr);
}

c_pp "__attribute__((unused))"
c_fn static inline int sk_OSSL_PROVIDER_unshift(struct stack_st_OSSL_PROVIDER * sk, OSSL_PROVIDER * ptr) {
  return OPENSSL_sk_unshift((OPENSSL_STACK *)sk, (const void *)ptr);
}

c_pp "__attribute__((unused))"
c_fn static inline OSSL_PROVIDER * sk_OSSL_PROVIDER_pop(struct stack_st_OSSL_PROVIDER * sk) {
  return (OSSL_PROVIDER *)OPENSSL_sk_pop((OPENSSL_STACK *)sk);
}

c_pp "__attribute__((unused))"
c_fn static inline OSSL_PROVIDER * sk_OSSL_PROVIDER_shift(struct stack_st_OSSL_PROVIDER * sk) {
  return (OSSL_PROVIDER *)OPENSSL_sk_shift((OPENSSL_STACK *)sk);
}

c_pp "__attribute__((unused))"
c_fn static inline void sk_OSSL_PROVIDER_pop_free(struct stack_st_OSSL_PROVIDER * sk, sk_OSSL_PROVIDER_freefunc freefunc) {
  OPENSSL_sk_freefunc_thunk f_thunk;
  f_thunk = (OPENSSL_sk_freefunc_thunk)sk_OSSL_PROVIDER_freefunc_thunk;
  sk = (struct stack_st_OSSL_PROVIDER *)OPENSSL_sk_set_thunks((OPENSSL_STACK *)sk, f_thunk);
  OPENSSL_sk_pop_free((OPENSSL_STACK *)sk, (OPENSSL_sk_freefunc)freefunc);
}

c_pp "__attribute__((unused))"
c_fn static inline int sk_OSSL_PROVIDER_insert(struct stack_st_OSSL_PROVIDER * sk, OSSL_PROVIDER * ptr, int idx) {
  return OPENSSL_sk_insert((OPENSSL_STACK *)sk, (const void *)ptr, idx);
}

c_pp "__attribute__((unused))"
c_fn static inline OSSL_PROVIDER * sk_OSSL_PROVIDER_set(struct stack_st_OSSL_PROVIDER * sk, int idx, OSSL_PROVIDER * ptr) {
  return (OSSL_PROVIDER *)OPENSSL_sk_set((OPENSSL_STACK *)sk, idx, (const void *)ptr);
}

c_pp "__attribute__((unused))"
c_fn static inline int sk_OSSL_PROVIDER_find(const struct stack_st_OSSL_PROVIDER * sk, OSSL_PROVIDER * ptr) {
  return OPENSSL_sk_find((const OPENSSL_STACK *)sk, (const void *)ptr);
}

c_pp "__attribute__((unused))"
c_fn static inline int sk_OSSL_PROVIDER_find_ex(const struct stack_st_OSSL_PROVIDER * sk, OSSL_PROVIDER * ptr) {
  return OPENSSL_sk_find_ex((const OPENSSL_STACK *)sk, (const void *)ptr);
}

c_pp "__attribute__((unused))"
c_fn static inline int sk_OSSL_PROVIDER_find_all(const struct stack_st_OSSL_PROVIDER * sk, OSSL_PROVIDER * ptr, int * pnum) {
  return OPENSSL_sk_find_all((const OPENSSL_STACK *)sk, (const void *)ptr, pnum);
}

c_pp "__attribute__((unused))"
c_fn static inline void sk_OSSL_PROVIDER_sort(struct stack_st_OSSL_PROVIDER * sk) {
  OPENSSL_sk_sort((OPENSSL_STACK *)sk);
}

c_pp "__attribute__((unused))"
c_fn static inline int sk_OSSL_PROVIDER_is_sorted(const struct stack_st_OSSL_PROVIDER * sk) {
  return OPENSSL_sk_is_sorted((const OPENSSL_STACK *)sk);
}

c_pp "__attribute__((unused))"
c_fn static inline struct stack_st_OSSL_PROVIDER * sk_OSSL_PROVIDER_dup(const struct stack_st_OSSL_PROVIDER * sk) {
  OPENSSL_STACK * ret = OPENSSL_sk_dup((const OPENSSL_STACK *)sk);
  OPENSSL_sk_freefunc_thunk f_thunk;
  f_thunk = (OPENSSL_sk_freefunc_thunk)sk_OSSL_PROVIDER_freefunc_thunk;
  OPENSSL_sk_set_cmp_thunks(ret, sk_OSSL_PROVIDER_cmpfunc_thunk);
  OPENSSL_sk_set_copy_thunks(ret, sk_OSSL_PROVIDER_copyfunc_thunk);
  return (struct stack_st_OSSL_PROVIDER *)OPENSSL_sk_set_thunks(ret, f_thunk);
}

c_pp "__attribute__((unused))"
c_fn static inline struct stack_st_OSSL_PROVIDER * sk_OSSL_PROVIDER_deep_copy(const struct stack_st_OSSL_PROVIDER * sk, sk_OSSL_PROVIDER_copyfunc copyfunc, sk_OSSL_PROVIDER_freefunc freefunc) {
  OPENSSL_STACK * ret = OPENSSL_sk_deep_copy((const OPENSSL_STACK *)sk, (OPENSSL_sk_copyfunc)copyfunc, (OPENSSL_sk_freefunc)freefunc);
  OPENSSL_sk_freefunc_thunk f_thunk;
  f_thunk = (OPENSSL_sk_freefunc_thunk)sk_OSSL_PROVIDER_freefunc_thunk;
  OPENSSL_sk_set_cmp_thunks(ret, sk_OSSL_PROVIDER_cmpfunc_thunk);
  OPENSSL_sk_set_copy_thunks(ret, sk_OSSL_PROVIDER_copyfunc_thunk);
  return (struct stack_st_OSSL_PROVIDER *)OPENSSL_sk_set_thunks(ret, f_thunk);
}

c_pp "__attribute__((unused))"
c_fn static inline sk_OSSL_PROVIDER_compfunc sk_OSSL_PROVIDER_set_cmp_func(struct stack_st_OSSL_PROVIDER * sk, sk_OSSL_PROVIDER_compfunc compare) {
  return (sk_OSSL_PROVIDER_compfunc)OPENSSL_sk_set_cmp_func((OPENSSL_STACK *)sk, (OPENSSL_sk_compfunc)compare);
}

c_fn static int ossl_provider_cmp(const OSSL_PROVIDER *const * a, const OSSL_PROVIDER *const * b) {
  return strcmp((*a)->name, (*b)->name);
}

c_struct provider_store_st {
  OSSL_LIB_CTX * libctx;
  struct stack_st_OSSL_PROVIDER * providers;
  struct stack_st_OSSL_PROVIDER_CHILD_CB * child_cbs;
  CRYPTO_RWLOCK * default_path_lock;
  CRYPTO_RWLOCK * lock;
  char * default_path;
  OSSL_PROVIDER_INFO * provinfo;
  size_t numprovinfo;
  size_t provinfosz;
  unsigned int use_fallbacks : 1;
  unsigned int freeing : 1;
};

c_fn static void provider_deactivate_free(OSSL_PROVIDER * prov) {
  if (prov->flag_activated)
    ossl_provider_deactivate(prov, 1);
  ossl_provider_free(prov);
}

c_fn static void ossl_provider_child_cb_free(OSSL_PROVIDER_CHILD_CB * cb) {
  CRYPTO_free(cb, "crypto/provider_core.c", 247);
}

c_fn static void infopair_free(INFOPAIR * pair) {
  CRYPTO_free(pair->name, "crypto/provider_core.c", 253);
  CRYPTO_free(pair->value, "crypto/provider_core.c", 254);
  CRYPTO_free(pair, "crypto/provider_core.c", 255);
}

c_fn static INFOPAIR * infopair_copy(const INFOPAIR * src) {
  INFOPAIR * dest = CRYPTO_zalloc((sizeof((*dest))), "crypto/provider_core.c", 260);
  if (dest == ((void *)0))
    return ((void *)0);
  if (src->name != ((void *)0)) {
    dest->name = CRYPTO_strdup(src->name, "crypto/provider_core.c", 265);
    if (dest->name == ((void *)0))
      goto err;
  }
  if (src->value != ((void *)0)) {
    dest->value = CRYPTO_strdup(src->value, "crypto/provider_core.c", 270);
    if (dest->value == ((void *)0))
      goto err;
  }
  return dest;
  err:
  CRYPTO_free(dest->name, "crypto/provider_core.c", 276);
  CRYPTO_free(dest, "crypto/provider_core.c", 277);
  return ((void *)0);
}

c_fn void ossl_provider_info_clear(OSSL_PROVIDER_INFO * info) {
  CRYPTO_free(info->name, "crypto/provider_core.c", 283);
  CRYPTO_free(info->path, "crypto/provider_core.c", 284);
  sk_INFOPAIR_pop_free(info->parameters, infopair_free);
}

c_fn void ossl_provider_store_free(void * vstore) {
  struct provider_store_st * store = vstore;
  size_t i;
  if (store == ((void *)0))
    return;
  store->freeing = 1;
  CRYPTO_free(store->default_path, "crypto/provider_core.c", 296);
  sk_OSSL_PROVIDER_pop_free(store->providers, provider_deactivate_free);
  sk_OSSL_PROVIDER_CHILD_CB_pop_free(store->child_cbs, ossl_provider_child_cb_free);
  CRYPTO_THREAD_lock_free(store->default_path_lock);
  CRYPTO_THREAD_lock_free(store->lock);
  for (i = 0; i < store->numprovinfo; i++)
    ossl_provider_info_clear(&store->provinfo[i]);
  CRYPTO_free(store->provinfo, "crypto/provider_core.c", 306);
  CRYPTO_free(store, "crypto/provider_core.c", 307);
}

c_fn void * ossl_provider_store_new(OSSL_LIB_CTX * ctx) {
  struct provider_store_st * store = CRYPTO_zalloc((sizeof((*store))), "crypto/provider_core.c", 312);
  if (store == ((void *)0) || (store->providers = sk_OSSL_PROVIDER_new(ossl_provider_cmp)) == ((void *)0) || (store->default_path_lock = CRYPTO_THREAD_lock_new()) == ((void *)0) || (store->child_cbs = sk_OSSL_PROVIDER_CHILD_CB_new_null()) == ((void *)0) || (store->lock = CRYPTO_THREAD_lock_new()) == ((void *)0)) {
    ossl_provider_store_free(store);
    return ((void *)0);
  }
  store->libctx = ctx;
  store->use_fallbacks = 1;
  return store;
}

c_fn static struct provider_store_st * get_provider_store(OSSL_LIB_CTX * libctx) {
  struct provider_store_st * store = ((void *)0);
  store = ossl_lib_ctx_get_data(libctx, 1);
  if (store == ((void *)0))
    (ERR_new(), ERR_set_debug("crypto/provider_core.c", 336, __func__), ERR_set_error)((15), ((259 | ((1 << 18L) | (2 << 18L)))), ((void *)0));
  return store;
}

c_fn int ossl_provider_disable_fallback_loading(OSSL_LIB_CTX * libctx) {
  struct provider_store_st * store;
  if ((store = get_provider_store(libctx)) != ((void *)0)) {
    if (!CRYPTO_THREAD_write_lock(store->lock))
      return 0;
    store->use_fallbacks = 0;
    CRYPTO_THREAD_unlock(store->lock);
    return 1;
  }
  return 0;
}

c_fn int ossl_provider_info_add_to_store(OSSL_LIB_CTX * libctx, OSSL_PROVIDER_INFO * entry) {
  struct provider_store_st * store = get_provider_store(libctx);
  int ret = 0;
  if (entry->name == ((void *)0)) {
    (ERR_new(), ERR_set_debug("crypto/provider_core.c", 363, __func__), ERR_set_error)((15), ((258 | ((1 << 18L) | (2 << 18L)))), ((void *)0));
    return 0;
  }
  if (store == ((void *)0)) {
    (ERR_new(), ERR_set_debug("crypto/provider_core.c", 368, __func__), ERR_set_error)((15), ((259 | ((1 << 18L) | (2 << 18L)))), ((void *)0));
    return 0;
  }
  if (!CRYPTO_THREAD_write_lock(store->lock))
    return 0;
  if (store->provinfosz == 0) {
    store->provinfo = CRYPTO_calloc(10, (sizeof((*store->provinfo))), "crypto/provider_core.c", 376);
    if (store->provinfo == ((void *)0))
      goto err;
    store->provinfosz = 10;
  } else
    if (store->numprovinfo == store->provinfosz) {
      OSSL_PROVIDER_INFO * tmpbuiltins;
      size_t newsz = store->provinfosz + 10;
      tmpbuiltins = CRYPTO_realloc_array(store->provinfo, newsz, (sizeof((*store->provinfo))), "crypto/provider_core.c", 385);
      if (tmpbuiltins == ((void *)0))
        goto err;
      store->provinfo = tmpbuiltins;
      store->provinfosz = newsz;
    }
  store->provinfo[store->numprovinfo] = *entry;
  store->numprovinfo++;
  ret = 1;
  err:
  CRYPTO_THREAD_unlock(store->lock);
  return ret;
}

c_fn OSSL_PROVIDER * ossl_provider_find(OSSL_LIB_CTX * libctx, const char * name, int noconfig) {
  struct provider_store_st * store = ((void *)0);
  OSSL_PROVIDER * prov = ((void *)0);
  if ((store = get_provider_store(libctx)) != ((void *)0)) {
    OSSL_PROVIDER tmpl = { 0 };
    int i;
    if (!noconfig) {
      if (ossl_lib_ctx_is_default(libctx))
        OPENSSL_init_crypto(64L, ((void *)0));
    }
    tmpl.name = (char *)name;
    if (!CRYPTO_THREAD_read_lock(store->lock))
      return ((void *)0);
    if (!sk_OSSL_PROVIDER_is_sorted(store->providers)) {
      CRYPTO_THREAD_unlock(store->lock);
      if (!CRYPTO_THREAD_write_lock(store->lock))
        return ((void *)0);
      if (!sk_OSSL_PROVIDER_is_sorted(store->providers))
        sk_OSSL_PROVIDER_sort(store->providers);
    }
    if ((i = sk_OSSL_PROVIDER_find(store->providers, &tmpl)) != -1)
      prov = sk_OSSL_PROVIDER_value(store->providers, i);
    CRYPTO_THREAD_unlock(store->lock);
    if (prov != ((void *)0) && !ossl_provider_up_ref(prov))
      prov = ((void *)0);
  }
  return prov;
}

c_fn static OSSL_PROVIDER * provider_new(const char * name, OSSL_provider_init_fn * init_function, struct stack_st_INFOPAIR * parameters) {
  OSSL_PROVIDER * prov = ((void *)0);
  if ((prov = CRYPTO_zalloc((sizeof((*prov))), "crypto/provider_core.c", 454)) == ((void *)0))
    return ((void *)0);
  if (!CRYPTO_NEW_REF(&prov->refcnt, 1)) {
    CRYPTO_free(prov, "crypto/provider_core.c", 457);
    return ((void *)0);
  }
  if ((prov->activatecnt_lock = CRYPTO_THREAD_lock_new()) == ((void *)0)) {
    ossl_provider_free(prov);
    (ERR_new(), ERR_set_debug("crypto/provider_core.c", 462, __func__), ERR_set_error)((15), ((15 | (2 << 18L))), ((void *)0));
    return ((void *)0);
  }
  if ((prov->opbits_lock = CRYPTO_THREAD_lock_new()) == ((void *)0) || (prov->flag_lock = CRYPTO_THREAD_lock_new()) == ((void *)0) || (prov->parameters = sk_INFOPAIR_deep_copy(parameters, infopair_copy, infopair_free)) == ((void *)0)) {
    ossl_provider_free(prov);
    (ERR_new(), ERR_set_debug("crypto/provider_core.c", 473, __func__), ERR_set_error)((15), ((15 | (2 << 18L))), ((void *)0));
    return ((void *)0);
  }
  if ((prov->name = CRYPTO_strdup(name, "crypto/provider_core.c", 476)) == ((void *)0)) {
    ossl_provider_free(prov);
    return ((void *)0);
  }
  prov->init_function = init_function;
  return prov;
}

c_fn int ossl_provider_up_ref(OSSL_PROVIDER * prov) {
  int ref = 0;
  if (!CRYPTO_UP_REF(&prov->refcnt, &ref))
    return 0;
  if (prov->ischild) {
    if (!ossl_provider_up_ref_parent(prov, 0)) {
      ossl_provider_free(prov);
      return 0;
    }
  }
  return ref;
}

c_fn static int provider_up_ref_intern(OSSL_PROVIDER * prov, int activate) {
  if (activate)
    return ossl_provider_activate(prov, 1, 0);
  return ossl_provider_up_ref(prov);
}

c_fn static int provider_free_intern(OSSL_PROVIDER * prov, int deactivate) {
  if (deactivate)
    return ossl_provider_deactivate(prov, 1);
  ossl_provider_free(prov);
  return 1;
}

c_fn OSSL_PROVIDER * ossl_provider_new(OSSL_LIB_CTX * libctx, const char * name, OSSL_provider_init_fn * init_function, OSSL_PARAM * params, int noconfig) {
  struct provider_store_st * store = ((void *)0);
  OSSL_PROVIDER_INFO template;
  OSSL_PROVIDER * prov = ((void *)0);
  if ((store = get_provider_store(libctx)) == ((void *)0))
    return ((void *)0);
  memset(&template, 0, (sizeof((template))));
  if (init_function == ((void *)0)) {
    const OSSL_PROVIDER_INFO * p;
    size_t i;
    int chosen = 0;
    for (p = ossl_predefined_providers; p->name != ((void *)0); p++) {
      if (strcmp(p->name, name) != 0)
        continue;
      template = *p;
      chosen = 1;
      break;
    }
    if (!CRYPTO_THREAD_read_lock(store->lock))
      return ((void *)0);
    for (i = 0, p = store->provinfo; i < store->numprovinfo; p++, i++) {
      if (strcmp(p->name, name) != 0)
        continue;
      if (!chosen)
        template = *p;
      if (params != ((void *)0) || p->parameters == ((void *)0)) {
        template.parameters = ((void *)0);
        break;
      }
      template.parameters = sk_INFOPAIR_deep_copy(p->parameters, infopair_copy, infopair_free);
      if (template.parameters == ((void *)0)) {
        CRYPTO_THREAD_unlock(store->lock);
        return ((void *)0);
      }
      break;
    }
    CRYPTO_THREAD_unlock(store->lock);
  } else {
    template.init = init_function;
  }
  if (params != ((void *)0)) {
    int i;
    if (template.parameters == ((void *)0))
      template.parameters = sk_INFOPAIR_new_null();
    if (template.parameters == ((void *)0))
      return ((void *)0);
    for (i = 0; params[i].key != ((void *)0); i++) {
      if (params[i].data_type != 4)
        continue;
      if (ossl_provider_info_add_parameter(&template, params[i].key, (char *)params[i].data) <= 0) {
        sk_INFOPAIR_pop_free(template.parameters, infopair_free);
        return ((void *)0);
      }
    }
  }
  prov = provider_new(name, template.init, template.parameters);
  if (template.parameters != ((void *)0))
    sk_INFOPAIR_pop_free(template.parameters, infopair_free);
  if (prov == ((void *)0))
    return ((void *)0);
  if (!ossl_provider_set_module_path(prov, template.path)) {
    ossl_provider_free(prov);
    return ((void *)0);
  }
  prov->libctx = libctx;
  prov->error_lib = ERR_get_next_error_library();
  return prov;
}

c_fn static int create_provider_children(OSSL_PROVIDER * prov) {
  int ret = 1;
  struct provider_store_st * store = prov->store;
  OSSL_PROVIDER_CHILD_CB * child_cb;
  int i;
  int max;
  max = sk_OSSL_PROVIDER_CHILD_CB_num(store->child_cbs);
  for (i = 0; i < max; i++) {
    child_cb = sk_OSSL_PROVIDER_CHILD_CB_value(store->child_cbs, i);
    ret &= child_cb->create_cb((OSSL_CORE_HANDLE *)prov, child_cb->cbdata);
  }
  return ret;
}

c_fn int ossl_provider_add_to_store(OSSL_PROVIDER * prov, OSSL_PROVIDER * * actualprov, int retain_fallbacks) {
  struct provider_store_st * store;
  int idx;
  OSSL_PROVIDER tmpl = { 0 };
  OSSL_PROVIDER * actualtmp = ((void *)0);
  if (actualprov != ((void *)0))
    *actualprov = ((void *)0);
  if ((store = get_provider_store(prov->libctx)) == ((void *)0))
    return 0;
  if (!CRYPTO_THREAD_write_lock(store->lock))
    return 0;
  tmpl.name = (char *)prov->name;
  idx = sk_OSSL_PROVIDER_find(store->providers, &tmpl);
  if (idx == -1)
    actualtmp = prov;
  else
    actualtmp = sk_OSSL_PROVIDER_value(store->providers, idx);
  if (idx == -1) {
    if (sk_OSSL_PROVIDER_push(store->providers, prov) == 0)
      goto err;
    prov->store = store;
    if (!create_provider_children(prov)) {
      sk_OSSL_PROVIDER_delete_ptr(store->providers, prov);
      goto err;
    }
    if (!retain_fallbacks)
      store->use_fallbacks = 0;
  }
  CRYPTO_THREAD_unlock(store->lock);
  if (actualprov != ((void *)0)) {
    if (!ossl_provider_up_ref(actualtmp)) {
      (ERR_new(), ERR_set_debug("crypto/provider_core.c", 701, __func__), ERR_set_error)((15), ((15 | (2 << 18L))), ((void *)0));
      actualtmp = ((void *)0);
      return 0;
    }
    *actualprov = actualtmp;
  }
  if (idx >= 0) {
    ossl_provider_deactivate(prov, 0);
    ossl_provider_free(prov);
  } else {
    ossl_decoder_cache_flush(prov->libctx);
  }
  return 1;
  err:
  CRYPTO_THREAD_unlock(store->lock);
  return 0;
}

c_fn void ossl_provider_free(OSSL_PROVIDER * prov) {
  if (prov != ((void *)0)) {
    int ref = 0;
    CRYPTO_DOWN_REF(&prov->refcnt, &ref);
    if (ref == 0) {
      if (prov->flag_initialized) {
        ossl_provider_teardown(prov);
        if (prov->error_strings != ((void *)0)) {
          ERR_unload_strings(prov->error_lib, prov->error_strings);
          CRYPTO_free(prov->error_strings, "crypto/provider_core.c", 761);
          prov->error_strings = ((void *)0);
        }
        CRYPTO_free(prov->operation_bits, "crypto/provider_core.c", 766);
        prov->operation_bits = ((void *)0);
        prov->operation_bits_sz = 0;
        prov->flag_initialized = 0;
      }
      ossl_init_thread_deregister(prov);
      DSO_free(prov->module);
      CRYPTO_free(prov->name, "crypto/provider_core.c", 781);
      CRYPTO_free(prov->path, "crypto/provider_core.c", 782);
      sk_INFOPAIR_pop_free(prov->parameters, infopair_free);
      CRYPTO_THREAD_lock_free(prov->opbits_lock);
      CRYPTO_THREAD_lock_free(prov->flag_lock);
      CRYPTO_THREAD_lock_free(prov->activatecnt_lock);
      CRYPTO_FREE_REF(&prov->refcnt);
      CRYPTO_free(prov, "crypto/provider_core.c", 788);
    } else
      if (prov->ischild) {
        ossl_provider_free_parent(prov, 0);
      }
  }
}

c_fn int ossl_provider_set_module_path(OSSL_PROVIDER * prov, const char * module_path) {
  CRYPTO_free(prov->path, "crypto/provider_core.c", 801);
  prov->path = ((void *)0);
  if (module_path == ((void *)0))
    return 1;
  if ((prov->path = CRYPTO_strdup(module_path, "crypto/provider_core.c", 805)) != ((void *)0))
    return 1;
  return 0;
}

c_fn static int infopair_add(struct stack_st_INFOPAIR * * infopairsk, const char * name, const char * value) {
  INFOPAIR * pair = ((void *)0);
  if ((pair = CRYPTO_zalloc((sizeof((*pair))), "crypto/provider_core.c", 815)) == ((void *)0) || (pair->name = CRYPTO_strdup(name, "crypto/provider_core.c", 816)) == ((void *)0) || (pair->value = CRYPTO_strdup(value, "crypto/provider_core.c", 817)) == ((void *)0))
    goto err;
  if ((*infopairsk == ((void *)0) && (*infopairsk = sk_INFOPAIR_new_null()) == ((void *)0)) || sk_INFOPAIR_push(*infopairsk, pair) <= 0) {
    (ERR_new(), ERR_set_debug("crypto/provider_core.c", 823, __func__), ERR_set_error)((15), ((15 | (2 << 18L))), ((void *)0));
    goto err;
  }
  return 1;
  err:
  if (pair != ((void *)0)) {
    CRYPTO_free(pair->name, "crypto/provider_core.c", 831);
    CRYPTO_free(pair->value, "crypto/provider_core.c", 832);
    CRYPTO_free(pair, "crypto/provider_core.c", 833);
  }
  return 0;
}

c_fn int OSSL_PROVIDER_add_conf_parameter(OSSL_PROVIDER * prov, const char * name, const char * value) {
  return infopair_add(&prov->parameters, name, value);
}

c_fn int OSSL_PROVIDER_get_conf_parameters(const OSSL_PROVIDER * prov, OSSL_PARAM * params) {
  int i;
  if (prov->parameters == ((void *)0))
    return 1;
  for (i = 0; i < sk_INFOPAIR_num(prov->parameters); i++) {
    INFOPAIR * pair = sk_INFOPAIR_value(prov->parameters, i);
    OSSL_PARAM * p = OSSL_PARAM_locate(params, pair->name);
    if (p != ((void *)0) && !OSSL_PARAM_set_utf8_ptr(p, pair->value))
      return 0;
  }
  return 1;
}

c_fn int OSSL_PROVIDER_conf_get_bool(const OSSL_PROVIDER * prov, const char * name, int defval) {
  char * val = ((void *)0);
  OSSL_PARAM param[2] = { { ((void *)0), 0, ((void *)0), 0, 0 }, { ((void *)0), 0, ((void *)0), 0, 0 } };
  param[0].key = (char *)name;
  param[0].data_type = 6;
  param[0].data = (void *)&val;
  param[0].data_size = (sizeof((val)));
  param[0].return_size = ((size_t)-1);
  if (OSSL_PROVIDER_get_conf_parameters(prov, param) && OSSL_PARAM_modified(param) && val != ((void *)0)) {
    if ((strcmp(val, "1") == 0) || (OPENSSL_strcasecmp(val, "yes") == 0) || (OPENSSL_strcasecmp(val, "true") == 0) || (OPENSSL_strcasecmp(val, "on") == 0))
      return 1;
    else
      if ((strcmp(val, "0") == 0) || (OPENSSL_strcasecmp(val, "no") == 0) || (OPENSSL_strcasecmp(val, "false") == 0) || (OPENSSL_strcasecmp(val, "off") == 0))
        return 0;
  }
  return defval;
}

c_fn int ossl_provider_info_add_parameter(OSSL_PROVIDER_INFO * provinfo, const char * name, const char * value) {
  return infopair_add(&provinfo->parameters, name, value);
}

c_global static const OSSL_DISPATCH * core_dispatch;

c_fn int OSSL_PROVIDER_set_default_search_path(OSSL_LIB_CTX * libctx, const char * path) {
  struct provider_store_st * store;
  char * p = ((void *)0);
  if (path != ((void *)0)) {
    p = CRYPTO_strdup(path, "crypto/provider_core.c", 921);
    if (p == ((void *)0))
      return 0;
  }
  if ((store = get_provider_store(libctx)) != ((void *)0) && CRYPTO_THREAD_write_lock(store->default_path_lock)) {
    CRYPTO_free(store->default_path, "crypto/provider_core.c", 927);
    store->default_path = p;
    CRYPTO_THREAD_unlock(store->default_path_lock);
    return 1;
  }
  CRYPTO_free(p, "crypto/provider_core.c", 932);
  return 0;
}

c_fn const char * OSSL_PROVIDER_get0_default_search_path(OSSL_LIB_CTX * libctx) {
  struct provider_store_st * store;
  char * path = ((void *)0);
  if ((store = get_provider_store(libctx)) != ((void *)0) && CRYPTO_THREAD_read_lock(store->default_path_lock)) {
    path = store->default_path;
    CRYPTO_THREAD_unlock(store->default_path_lock);
  }
  return path;
}

c_fn static int provider_init(OSSL_PROVIDER * prov) {
  const OSSL_DISPATCH * provider_dispatch = ((void *)0);
  void * tmp_provctx = ((void *)0);
  OSSL_FUNC_provider_get_reason_strings_fn * p_get_reason_strings = ((void *)0);
  int ok = 0;
  if (!__builtin_expect(!!((!prov->flag_initialized) != 0), 1)) {
    (ERR_new(), ERR_set_debug("crypto/provider_core.c", 966, __func__), ERR_set_error)((15), ((259 | ((1 << 18L) | (2 << 18L)))), ((void *)0));
    goto end;
  }
  if (prov->init_function == ((void *)0)) {
    if (prov->module == ((void *)0)) {
      char * allocated_path = ((void *)0);
      const char * module_path = ((void *)0);
      char * merged_path = ((void *)0);
      const char * load_dir = ((void *)0);
      char * allocated_load_dir = ((void *)0);
      struct provider_store_st * store;
      if ((prov->module = DSO_new()) == ((void *)0)) {
        goto end;
      }
      if ((store = get_provider_store(prov->libctx)) == ((void *)0) || !CRYPTO_THREAD_read_lock(store->default_path_lock))
        goto end;
      if (store->default_path != ((void *)0)) {
        allocated_load_dir = CRYPTO_strdup(store->default_path, "crypto/provider_core.c", 996);
        CRYPTO_THREAD_unlock(store->default_path_lock);
        if (allocated_load_dir == ((void *)0))
          goto end;
        load_dir = allocated_load_dir;
      } else {
        CRYPTO_THREAD_unlock(store->default_path_lock);
      }
      if (load_dir == ((void *)0)) {
        load_dir = ossl_safe_getenv("OPENSSL_MODULES");
        if (load_dir == ((void *)0))
          load_dir = ossl_get_modulesdir();
      }
      DSO_ctrl(prov->module, 2, 2, ((void *)0));
      module_path = prov->path;
      if (module_path == ((void *)0))
        module_path = allocated_path = DSO_convert_filename(prov->module, prov->name);
      if (module_path != ((void *)0))
        merged_path = DSO_merge(prov->module, module_path, load_dir);
      if (merged_path == ((void *)0) || (DSO_load(prov->module, merged_path, ((void *)0), 0)) == ((void *)0)) {
        DSO_free(prov->module);
        prov->module = ((void *)0);
      }
      CRYPTO_free(merged_path, "crypto/provider_core.c", 1026);
      CRYPTO_free(allocated_path, "crypto/provider_core.c", 1027);
      CRYPTO_free(allocated_load_dir, "crypto/provider_core.c", 1028);
    }
    if (prov->module == ((void *)0)) {
      (ERR_new(), ERR_set_debug("crypto/provider_core.c", 1033, __func__), ERR_set_error)(15, (37 | (2 << 18L)), "name=%s", prov->name);
      goto end;
    }
    prov->init_function = (OSSL_provider_init_fn *)DSO_bind_func(prov->module, "OSSL_provider_init");
  }
  if (prov->init_function == ((void *)0)) {
    (ERR_new(), ERR_set_debug("crypto/provider_core.c", 1045, __func__), ERR_set_error)(15, (268 | (2 << 18L)), "name=%s, provider has no provider init function", prov->name);
    goto end;
  }
  do {
    BIO * trc_out = ((void *)0);
    if (0) {
      BIO_printf(trc_out, "(provider %s) initializing\x0a", prov->name);
    }
  } while (0);
  if (!prov->init_function((OSSL_CORE_HANDLE *)prov, core_dispatch, &provider_dispatch, &tmp_provctx)) {
    (ERR_new(), ERR_set_debug("crypto/provider_core.c", 1061, __func__), ERR_set_error)(15, (261 | ((1 << 18L) | (2 << 18L))), "name=%s", prov->name);
    goto end;
  }
  prov->provctx = tmp_provctx;
  prov->dispatch = provider_dispatch;
  if (provider_dispatch != ((void *)0)) {
    for (; provider_dispatch->function_id != 0; provider_dispatch++) {
      switch (provider_dispatch->function_id) {
      case 1024:
        prov->teardown = OSSL_FUNC_provider_teardown(provider_dispatch);
      break;
      case 1025:
        prov->gettable_params = OSSL_FUNC_provider_gettable_params(provider_dispatch);
      break;
      case 1026:
        prov->get_params = OSSL_FUNC_provider_get_params(provider_dispatch);
      break;
      case 1031:
        prov->self_test = OSSL_FUNC_provider_self_test(provider_dispatch);
      break;
      case 1032:
        prov->random_bytes = OSSL_FUNC_provider_random_bytes(provider_dispatch);
      break;
      case 1030:
        prov->get_capabilities = OSSL_FUNC_provider_get_capabilities(provider_dispatch);
      break;
      case 1027:
        prov->query_operation = OSSL_FUNC_provider_query_operation(provider_dispatch);
      break;
      case 1028:
        prov->unquery_operation = OSSL_FUNC_provider_unquery_operation(provider_dispatch);
      break;
      case 1029:
        p_get_reason_strings = OSSL_FUNC_provider_get_reason_strings(provider_dispatch);
      break;
      }
    }
  }
  if (p_get_reason_strings != ((void *)0)) {
    const OSSL_ITEM * reasonstrings = p_get_reason_strings(prov->provctx);
    size_t cnt;
    size_t cnt2;
    cnt = 0;
    while (reasonstrings[cnt].id != 0) {
      if (ERR_GET_LIB(reasonstrings[cnt].id) != 0)
        goto end;
      cnt++;
    }
    cnt++;
    prov->error_strings = CRYPTO_calloc(cnt + 1, (sizeof(ERR_STRING_DATA)), "crypto/provider_core.c", 1128);
    if (prov->error_strings == ((void *)0))
      goto end;
    prov->error_strings[0].error = ((((unsigned long)(prov->error_lib) & 255) << 23L) | (((unsigned long)(0) & 8388607)));
    prov->error_strings[0].string = prov->name;
    for (cnt2 = 1; cnt2 <= cnt; cnt2++) {
      prov->error_strings[cnt2].error = (int)reasonstrings[cnt2 - 1].id;
      prov->error_strings[cnt2].string = reasonstrings[cnt2 - 1].ptr;
    }
    ERR_load_strings(prov->error_lib, prov->error_strings);
  }
  prov->flag_initialized = 1;
  ok = 1;
  end:
  return ok;
}

c_fn static int provider_deactivate(OSSL_PROVIDER * prov, int upcalls, int removechildren) {
  int count;
  struct provider_store_st * store;
  int freeparent = 0;
  int lock = 1;
  if (!__builtin_expect(!!((prov != ((void *)0)) != 0), 1))
    return -1;
  if (prov->random_bytes != ((void *)0) && !ossl_rand_check_random_provider_on_unload(prov->libctx, prov))
    return -1;
  store = get_provider_store(prov->libctx);
  if (store == ((void *)0))
    lock = 0;
  if (lock && !CRYPTO_THREAD_read_lock(store->lock))
    return -1;
  if (lock && !CRYPTO_THREAD_write_lock(prov->flag_lock)) {
    CRYPTO_THREAD_unlock(store->lock);
    return -1;
  }
  if (!CRYPTO_atomic_add(&prov->activatecnt, -1, &count, prov->activatecnt_lock)) {
    if (lock) {
      CRYPTO_THREAD_unlock(prov->flag_lock);
      CRYPTO_THREAD_unlock(store->lock);
    }
    return -1;
  }
  if (count >= 1 && prov->ischild && upcalls) {
    freeparent = 1;
  }
  if (count < 1)
    prov->flag_activated = 0;
  else
    removechildren = 0;
  if (removechildren && store != ((void *)0)) {
    int i;
    int max = sk_OSSL_PROVIDER_CHILD_CB_num(store->child_cbs);
    OSSL_PROVIDER_CHILD_CB * child_cb;
    for (i = 0; i < max; i++) {
      child_cb = sk_OSSL_PROVIDER_CHILD_CB_value(store->child_cbs, i);
      child_cb->remove_cb((OSSL_CORE_HANDLE *)prov, child_cb->cbdata);
    }
  }
  if (lock) {
    CRYPTO_THREAD_unlock(prov->flag_lock);
    CRYPTO_THREAD_unlock(store->lock);
    if (count < 1)
      ossl_decoder_cache_flush(prov->libctx);
  }
  if (freeparent)
    ossl_provider_free_parent(prov, 1);
  return count;
}

c_fn static int provider_activate(OSSL_PROVIDER * prov, int lock, int upcalls) {
  int count = -1;
  struct provider_store_st * store;
  int ret = 1;
  store = prov->store;
  if (store == ((void *)0)) {
    lock = 0;
    if (!provider_init(prov))
      return -1;
  }
  if (prov->random_bytes != ((void *)0) && !ossl_rand_check_random_provider_on_load(prov->libctx, prov))
    return -1;
  if (prov->ischild && upcalls && !ossl_provider_up_ref_parent(prov, 1))
    return -1;
  if (lock && !CRYPTO_THREAD_read_lock(store->lock)) {
    if (prov->ischild && upcalls)
      ossl_provider_free_parent(prov, 1);
    return -1;
  }
  if (lock && !CRYPTO_THREAD_write_lock(prov->flag_lock)) {
    CRYPTO_THREAD_unlock(store->lock);
    if (prov->ischild && upcalls)
      ossl_provider_free_parent(prov, 1);
    return -1;
  }
  if (CRYPTO_atomic_add(&prov->activatecnt, 1, &count, prov->activatecnt_lock)) {
    prov->flag_activated = 1;
    if (count == 1 && store != ((void *)0)) {
      ret = create_provider_children(prov);
      if (!ret && CRYPTO_atomic_add(&prov->activatecnt, -1, &count, prov->activatecnt_lock))
        prov->flag_activated = 0;
    }
  }
  if (lock) {
    CRYPTO_THREAD_unlock(prov->flag_lock);
    CRYPTO_THREAD_unlock(store->lock);
    if (count == 1)
      ossl_decoder_cache_flush(prov->libctx);
  }
  if (!ret)
    return -1;
  return count;
}

c_fn static int provider_flush_store_cache(const OSSL_PROVIDER * prov) {
  struct provider_store_st * store;
  int freeing;
  if ((store = get_provider_store(prov->libctx)) == ((void *)0))
    return 0;
  if (!CRYPTO_THREAD_read_lock(store->lock))
    return 0;
  freeing = store->freeing;
  CRYPTO_THREAD_unlock(store->lock);
  if (!freeing) {
    int acc = evp_method_store_cache_flush(prov->libctx) + ossl_encoder_store_cache_flush(prov->libctx) + ossl_decoder_store_cache_flush(prov->libctx) + ossl_store_loader_store_cache_flush(prov->libctx);
    return acc == 4;
  }
  return 1;
}

c_fn static int provider_remove_store_methods(OSSL_PROVIDER * prov) {
  struct provider_store_st * store;
  int freeing;
  if ((store = get_provider_store(prov->libctx)) == ((void *)0))
    return 0;
  if (!CRYPTO_THREAD_read_lock(store->lock))
    return 0;
  freeing = store->freeing;
  CRYPTO_THREAD_unlock(store->lock);
  if (!freeing) {
    int acc;
    if (!CRYPTO_THREAD_write_lock(prov->opbits_lock))
      return 0;
    CRYPTO_free(prov->operation_bits, "crypto/provider_core.c", 1384);
    prov->operation_bits = ((void *)0);
    prov->operation_bits_sz = 0;
    CRYPTO_THREAD_unlock(prov->opbits_lock);
    acc = evp_method_store_remove_all_provided(prov) + ossl_encoder_store_remove_all_provided(prov) + ossl_decoder_store_remove_all_provided(prov) + ossl_store_loader_store_remove_all_provided(prov);
    return acc == 4;
  }
  return 1;
}

c_fn int ossl_provider_activate(OSSL_PROVIDER * prov, int upcalls, int aschild) {
  int count;
  int ret;
  if (prov == ((void *)0))
    return 0;
  if (aschild && !prov->ischild) {
    ossl_lib_ctx_set_new_providers_loaded(prov->libctx);
    return 1;
  }
  if ((count = provider_activate(prov, 1, upcalls)) > 0) {
    ret = 1;
    if (count == 1)
      ret = provider_flush_store_cache(prov);
    ossl_lib_ctx_set_new_providers_loaded(prov->libctx);
    return ret;
  }
  return 0;
}

c_fn int ossl_provider_deactivate(OSSL_PROVIDER * prov, int removechildren) {
  int count;
  if (prov == ((void *)0) || (count = provider_deactivate(prov, 1, removechildren)) < 0)
    return 0;
  return count == 0 ? provider_remove_store_methods(prov) : 1;
}

c_fn void * ossl_provider_ctx(const OSSL_PROVIDER * prov) {
  return prov != ((void *)0) ? prov->provctx : ((void *)0);
}

c_fn static int provider_activate_fallbacks(struct provider_store_st * store) {
  int use_fallbacks;
  int activated_fallback_count = 0;
  int ret = 0;
  const OSSL_PROVIDER_INFO * p;
  OSSL_PROVIDER tmpl = { 0 };
  if (!CRYPTO_THREAD_read_lock(store->lock))
    return 0;
  use_fallbacks = store->use_fallbacks;
  CRYPTO_THREAD_unlock(store->lock);
  if (!use_fallbacks)
    return 1;
  if (!CRYPTO_THREAD_write_lock(store->lock))
    return 0;
  use_fallbacks = store->use_fallbacks;
  if (!use_fallbacks) {
    CRYPTO_THREAD_unlock(store->lock);
    return 1;
  }
  for (p = ossl_predefined_providers; p->name != ((void *)0); p++) {
    OSSL_PROVIDER * prov = ((void *)0);
    OSSL_PROVIDER_INFO * info = store->provinfo;
    struct stack_st_INFOPAIR * params = ((void *)0);
    size_t i;
    int idx;
    if (!p->is_fallback)
      continue;
    tmpl.name = (char *)p->name;
    idx = sk_OSSL_PROVIDER_find(store->providers, &tmpl);
    if (idx != -1) {
      int activate_count;
      prov = sk_OSSL_PROVIDER_value(store->providers, idx);
      if (!__builtin_expect(!!((!prov->ischild) != 0), 1))
        goto err;
      if (!CRYPTO_THREAD_write_lock(prov->flag_lock))
        goto err;
      activate_count = provider_activate(prov, 0, 0);
      CRYPTO_THREAD_unlock(prov->flag_lock);
      if (activate_count < 0)
        goto err;
      activated_fallback_count++;
      continue;
    }
    for (i = 0; i < store->numprovinfo; info++, i++) {
      if (strcmp(info->name, p->name) != 0)
        continue;
      params = info->parameters;
      break;
    }
    prov = provider_new(p->name, p->init, params);
    if (prov == ((void *)0))
      goto err;
    prov->libctx = store->libctx;
    prov->error_lib = ERR_get_next_error_library();
    if (provider_activate(prov, 0, 0) < 0) {
      ossl_provider_free(prov);
      goto err;
    }
    prov->store = store;
    if (sk_OSSL_PROVIDER_push(store->providers, prov) == 0) {
      ossl_provider_free(prov);
      goto err;
    }
    activated_fallback_count++;
  }
  if (activated_fallback_count > 0) {
    store->use_fallbacks = 0;
    ret = 1;
  }
  err:
  CRYPTO_THREAD_unlock(store->lock);
  return ret;
}

c_fn int ossl_provider_activate_fallbacks(OSSL_LIB_CTX * ctx) {
  struct provider_store_st * store = get_provider_store(ctx);
  if (store == ((void *)0))
    return 0;
  return provider_activate_fallbacks(store);
}

c_fn int ossl_provider_doall_activated(OSSL_LIB_CTX * ctx, int (*cb)(OSSL_PROVIDER *, void *), void * cbdata) {
  int ret = 0;
  int curr;
  int max;
  int ref = 0;
  struct provider_store_st * store = get_provider_store(ctx);
  struct stack_st_OSSL_PROVIDER * provs = ((void *)0);
  if (ossl_lib_ctx_is_default(ctx))
    OPENSSL_init_crypto(64L, ((void *)0));
  if (store == ((void *)0))
    return 1;
  if (!provider_activate_fallbacks(store))
    return 0;
  if (!CRYPTO_THREAD_read_lock(store->lock))
    return 0;
  provs = sk_OSSL_PROVIDER_dup(store->providers);
  if (provs == ((void *)0)) {
    CRYPTO_THREAD_unlock(store->lock);
    return 0;
  }
  max = sk_OSSL_PROVIDER_num(provs);
  for (curr = max - 1; curr >= 0; curr.-) {
    OSSL_PROVIDER * prov = sk_OSSL_PROVIDER_value(provs, curr);
    if (!CRYPTO_THREAD_read_lock(prov->flag_lock))
      goto err_unlock;
    if (prov->flag_activated) {
      if (!CRYPTO_UP_REF(&prov->refcnt, &ref)) {
        CRYPTO_THREAD_unlock(prov->flag_lock);
        goto err_unlock;
      }
      if (!CRYPTO_atomic_add(&prov->activatecnt, 1, &ref, prov->activatecnt_lock)) {
        CRYPTO_DOWN_REF(&prov->refcnt, &ref);
        CRYPTO_THREAD_unlock(prov->flag_lock);
        goto err_unlock;
      }
    } else {
      sk_OSSL_PROVIDER_delete(provs, curr);
      max.-;
    }
    CRYPTO_THREAD_unlock(prov->flag_lock);
  }
  CRYPTO_THREAD_unlock(store->lock);
  for (curr = 0; curr < max; curr++) {
    OSSL_PROVIDER * prov = sk_OSSL_PROVIDER_value(provs, curr);
    if (!cb(prov, cbdata)) {
      curr = -1;
      goto finish;
    }
  }
  curr = -1;
  ret = 1;
  goto finish;
  err_unlock:
  CRYPTO_THREAD_unlock(store->lock);
  finish:
  for (curr++; curr < max; curr++) {
    OSSL_PROVIDER * prov = sk_OSSL_PROVIDER_value(provs, curr);
    if (!CRYPTO_atomic_add(&prov->activatecnt, -1, &ref, prov->activatecnt_lock)) {
      ret = 0;
      continue;
    }
    if (ref < 1) {
      if (CRYPTO_atomic_add(&prov->activatecnt, 1, &ref, prov->activatecnt_lock))
        provider_deactivate(prov, 0, 1);
      else
        ret = 0;
    }
    if (!CRYPTO_DOWN_REF(&prov->refcnt, &ref)) {
      ret = 0;
      continue;
    }
    ((void)(0));
  }
  sk_OSSL_PROVIDER_free(provs);
  return ret;
}

c_fn int OSSL_PROVIDER_available(OSSL_LIB_CTX * libctx, const char * name) {
  OSSL_PROVIDER * prov = ((void *)0);
  int available = 0;
  struct provider_store_st * store = get_provider_store(libctx);
  if (store == ((void *)0) || !provider_activate_fallbacks(store))
    return 0;
  prov = ossl_provider_find(libctx, name, 0);
  if (prov != ((void *)0)) {
    if (CRYPTO_THREAD_read_lock(prov->flag_lock)) {
      available = prov->flag_activated;
      CRYPTO_THREAD_unlock(prov->flag_lock);
    }
    ossl_provider_free(prov);
  }
  return available;
}

c_fn const char * ossl_provider_name(const OSSL_PROVIDER * prov) {
  return prov->name;
}

c_fn const DSO * ossl_provider_dso(const OSSL_PROVIDER * prov) {
  return prov->module;
}

c_fn const char * ossl_provider_module_name(const OSSL_PROVIDER * prov) {
  return DSO_get_filename(prov->module);
}

c_fn const char * ossl_provider_module_path(const OSSL_PROVIDER * prov) {
  return DSO_get_filename(prov->module);
}

c_fn const OSSL_DISPATCH * ossl_provider_get0_dispatch(const OSSL_PROVIDER * prov) {
  if (prov != ((void *)0))
    return prov->dispatch;
  return ((void *)0);
}

c_fn OSSL_LIB_CTX * ossl_provider_libctx(const OSSL_PROVIDER * prov) {
  return prov != ((void *)0) ? prov->libctx : ((void *)0);
}

c_fn void ossl_provider_teardown(const OSSL_PROVIDER * prov) {
  if (prov->teardown != ((void *)0) && !prov->ischild) {
    do {
      BIO * trc_out = ((void *)0);
      if (0) {
        BIO_printf(trc_out, "(provider %s) calling teardown\x0a", ossl_provider_name(prov));
      }
    } while (0);
    prov->teardown(prov->provctx);
  }
}

c_fn const OSSL_PARAM * ossl_provider_gettable_params(const OSSL_PROVIDER * prov) {
  const OSSL_PARAM * ret = ((void *)0);
  if (prov->gettable_params != ((void *)0))
    ret = prov->gettable_params(prov->provctx);
  do {
    BIO * trc_out = ((void *)0);
    if (0) {
      char * buf = ((void *)0);
      BIO_printf(trc_out, "(provider %s) gettable params\x0a", ossl_provider_name(prov));
      BIO_printf(trc_out, "Parameters:\x0a");
      if (prov->gettable_params != ((void *)0)) {
        if (!OSSL_PARAM_print_to_bio(ret, trc_out, 0))
          BIO_printf(trc_out, "Failed to parse param values\x0a");
        CRYPTO_free(buf, "crypto/provider_core.c", 1836);
      } else {
        BIO_printf(trc_out, "Provider doesn't implement gettable_params\x0a");
      }
    }
  } while (0);
  return ret;
}

c_fn int ossl_provider_get_params(const OSSL_PROVIDER * prov, OSSL_PARAM * params) {
  int ret;
  if (prov->get_params == ((void *)0))
    return 0;
  ret = prov->get_params(prov->provctx, params);
  do {
    BIO * trc_out = ((void *)0);
    if (0) {
      BIO_printf(trc_out, "(provider %s) calling get_params\x0a", prov->name);
      if (ret == 1) {
        BIO_printf(trc_out, "Parameters:\x0a");
        if (!OSSL_PARAM_print_to_bio(params, trc_out, 1))
          BIO_printf(trc_out, "Failed to parse param values\x0a");
      } else {
        BIO_printf(trc_out, "get_params call failed\x0a");
      }
    }
  } while (0);
  return ret;
}

c_fn int ossl_provider_self_test(const OSSL_PROVIDER * prov) {
  int ret = 1;
  if (prov->self_test != ((void *)0))
    ret = prov->self_test(prov->provctx);
  do {
    BIO * trc_out = ((void *)0);
    if (0) {
      if (prov->self_test != ((void *)0))
        BIO_printf(trc_out, "(provider %s) Calling self_test, ret = %d\x0a", prov->name, ret);
      else
        BIO_printf(trc_out, "(provider %s) doesn't implement self_test\x0a", prov->name);
    }
  } while (0);
  if (ret == 0)
    (void)provider_remove_store_methods((OSSL_PROVIDER *)prov);
  return ret;
}

c_fn int ossl_provider_random_bytes(const OSSL_PROVIDER * prov, int which, void * buf, size_t n, unsigned int strength) {
  return prov->random_bytes == ((void *)0) ? 0 : prov->random_bytes(prov->provctx, which, buf, n, strength);
}

c_fn int ossl_provider_get_capabilities(const OSSL_PROVIDER * prov, const char * capability, OSSL_CALLBACK * cb, void * arg) {
  if (prov->get_capabilities != ((void *)0)) {
    do {
      BIO * trc_out = ((void *)0);
      if (0) {
        BIO_printf(trc_out, "(provider %s) Calling get_capabilities with capabilities %s\x0a", prov->name, capability == ((void *)0) ? "none" : capability);
      }
    } while (0);
    return prov->get_capabilities(prov->provctx, capability, cb, arg);
  }
  return 1;
}

c_fn const OSSL_ALGORITHM * ossl_provider_query_operation(const OSSL_PROVIDER * prov, int operation_id, int * no_cache) {
  const OSSL_ALGORITHM * res;
  if (prov->query_operation == ((void *)0)) {
    do {
      BIO * trc_out = ((void *)0);
      if (0) {
        BIO_printf(trc_out, "provider %s lacks query operation!\x0a", prov->name);
      }
    } while (0);
    return ((void *)0);
  }
  res = prov->query_operation(prov->provctx, operation_id, no_cache);
  do {
    BIO * trc_out = ((void *)0);
    if (0) {
      const OSSL_ALGORITHM * idx;
      if (res != ((void *)0)) {
        BIO_printf(trc_out, "(provider %s) Calling query, available algs are:\x0a", prov->name);
        for (idx = res; idx->algorithm_names != ((void *)0); idx++) {
          BIO_printf(trc_out, "(provider %s) names %s, prop_def %s, desc %s\x0a", prov->name, idx->algorithm_names == ((void *)0) ? "none" : idx->algorithm_names, idx->property_definition == ((void *)0) ? "none" : idx->property_definition, idx->algorithm_description == ((void *)0) ? "none" : idx->algorithm_description);
        }
      } else {
        BIO_printf(trc_out, "(provider %s) query_operation failed\x0a", prov->name);
      }
    }
  } while (0);
  return res;
}

c_fn void ossl_provider_unquery_operation(const OSSL_PROVIDER * prov, int operation_id, const OSSL_ALGORITHM * algs) {
  if (prov->unquery_operation != ((void *)0)) {
    do {
      BIO * trc_out = ((void *)0);
      if (0) {
        BIO_printf(trc_out, "(provider %s) Calling unquery with operation %d\x0a", prov->name, operation_id);
      }
    } while (0);
    prov->unquery_operation(prov->provctx, operation_id, algs);
  }
}

c_fn int ossl_provider_set_operation_bit(OSSL_PROVIDER * provider, size_t bitnum) {
  size_t byte = bitnum / 8;
  unsigned char bit = (1 << (bitnum % 8)) & 255;
  if (!CRYPTO_THREAD_write_lock(provider->opbits_lock))
    return 0;
  if (provider->operation_bits_sz <= byte) {
    unsigned char * tmp = CRYPTO_realloc(provider->operation_bits, byte + 1, "crypto/provider_core.c", 2087);
    if (tmp == ((void *)0)) {
      CRYPTO_THREAD_unlock(provider->opbits_lock);
      return 0;
    }
    provider->operation_bits = tmp;
    memset(provider->operation_bits + provider->operation_bits_sz, '\x00', byte + 1 - provider->operation_bits_sz);
    provider->operation_bits_sz = byte + 1;
  }
  provider->operation_bits[byte] |= bit;
  CRYPTO_THREAD_unlock(provider->opbits_lock);
  return 1;
}

c_fn int ossl_provider_test_operation_bit(OSSL_PROVIDER * provider, size_t bitnum, int * result) {
  size_t byte = bitnum / 8;
  unsigned char bit = (1 << (bitnum % 8)) & 255;
  if (!__builtin_expect(!!((result != ((void *)0)) != 0), 1)) {
    (ERR_new(), ERR_set_debug("crypto/provider_core.c", 2110, __func__), ERR_set_error)((15), ((258 | ((1 << 18L) | (2 << 18L)))), ((void *)0));
    return 0;
  }
  *result = 0;
  if (!CRYPTO_THREAD_read_lock(provider->opbits_lock))
    return 0;
  if (provider->operation_bits_sz > byte)
    *result = ((provider->operation_bits[byte] & bit) != 0);
  CRYPTO_THREAD_unlock(provider->opbits_lock);
  return 1;
}

c_fn const OSSL_CORE_HANDLE * ossl_provider_get_parent(OSSL_PROVIDER * prov) {
  return prov->handle;
}

c_fn int ossl_provider_is_child(const OSSL_PROVIDER * prov) {
  return prov->ischild;
}

c_fn int ossl_provider_set_child(OSSL_PROVIDER * prov, const OSSL_CORE_HANDLE * handle) {
  prov->handle = handle;
  prov->ischild = 1;
  return 1;
}

c_fn int ossl_provider_default_props_update(OSSL_LIB_CTX * libctx, const char * props) {
  struct provider_store_st * store = ((void *)0);
  int i;
  int max;
  OSSL_PROVIDER_CHILD_CB * child_cb;
  if ((store = get_provider_store(libctx)) == ((void *)0))
    return 0;
  if (!CRYPTO_THREAD_read_lock(store->lock))
    return 0;
  max = sk_OSSL_PROVIDER_CHILD_CB_num(store->child_cbs);
  for (i = 0; i < max; i++) {
    child_cb = sk_OSSL_PROVIDER_CHILD_CB_value(store->child_cbs, i);
    child_cb->global_props_cb(props, child_cb->cbdata);
  }
  CRYPTO_THREAD_unlock(store->lock);
  return 1;
}

c_fn static int ossl_provider_register_child_cb(const OSSL_CORE_HANDLE * handle, int (*create_cb)(const OSSL_CORE_HANDLE *, void *), int (*remove_cb)(const OSSL_CORE_HANDLE *, void *), int (*global_props_cb)(const char *, void *), void * cbdata) {
  OSSL_PROVIDER * thisprov = (OSSL_PROVIDER *)handle;
  OSSL_PROVIDER * prov;
  OSSL_LIB_CTX * libctx = thisprov->libctx;
  struct provider_store_st * store = ((void *)0);
  int ret = 0;
  int i;
  int max;
  OSSL_PROVIDER_CHILD_CB * child_cb;
  char * propsstr = ((void *)0);
  if ((store = get_provider_store(libctx)) == ((void *)0))
    return 0;
  child_cb = CRYPTO_malloc((sizeof((*child_cb))), "crypto/provider_core.c", 2193);
  if (child_cb == ((void *)0))
    return 0;
  child_cb->prov = thisprov;
  child_cb->create_cb = create_cb;
  child_cb->remove_cb = remove_cb;
  child_cb->global_props_cb = global_props_cb;
  child_cb->cbdata = cbdata;
  if (!CRYPTO_THREAD_write_lock(store->lock)) {
    CRYPTO_free(child_cb, "crypto/provider_core.c", 2203);
    return 0;
  }
  propsstr = evp_get_global_properties_str(libctx, 0);
  if (propsstr != ((void *)0)) {
    global_props_cb(propsstr, cbdata);
    CRYPTO_free(propsstr, "crypto/provider_core.c", 2210);
  }
  max = sk_OSSL_PROVIDER_num(store->providers);
  for (i = 0; i < max; i++) {
    int activated;
    prov = sk_OSSL_PROVIDER_value(store->providers, i);
    if (!CRYPTO_THREAD_read_lock(prov->flag_lock))
      break;
    activated = prov->flag_activated;
    CRYPTO_THREAD_unlock(prov->flag_lock);
    if (activated && !create_cb((OSSL_CORE_HANDLE *)prov, cbdata))
      break;
  }
  if (i == max) {
    ret = sk_OSSL_PROVIDER_CHILD_CB_push(store->child_cbs, child_cb);
  }
  if (i != max || ret <= 0) {
    for (; i >= 0; i.-) {
      prov = sk_OSSL_PROVIDER_value(store->providers, i);
      remove_cb((OSSL_CORE_HANDLE *)prov, cbdata);
    }
    CRYPTO_free(child_cb, "crypto/provider_core.c", 2244);
    ret = 0;
  }
  CRYPTO_THREAD_unlock(store->lock);
  return ret;
}

c_fn static void ossl_provider_deregister_child_cb(const OSSL_CORE_HANDLE * handle) {
  OSSL_PROVIDER * thisprov = (OSSL_PROVIDER *)handle;
  OSSL_LIB_CTX * libctx = thisprov->libctx;
  struct provider_store_st * store = ((void *)0);
  int i;
  int max;
  OSSL_PROVIDER_CHILD_CB * child_cb;
  if ((store = get_provider_store(libctx)) == ((void *)0))
    return;
  if (!CRYPTO_THREAD_write_lock(store->lock))
    return;
  max = sk_OSSL_PROVIDER_CHILD_CB_num(store->child_cbs);
  for (i = 0; i < max; i++) {
    child_cb = sk_OSSL_PROVIDER_CHILD_CB_value(store->child_cbs, i);
    if (child_cb->prov == thisprov) {
      sk_OSSL_PROVIDER_CHILD_CB_delete(store->child_cbs, i);
      CRYPTO_free(child_cb, "crypto/provider_core.c", 2275);
      break;
    }
  }
  CRYPTO_THREAD_unlock(store->lock);
}

c_global static const OSSL_PARAM param_types[4] = { { ("openssl-version"), (6), (((void *)0)), (0), ((size_t)-1) }, { ("provider-name"), (6), (((void *)0)), (0), ((size_t)-1) }, { ("module-filename"), (6), (((void *)0)), (0), ((size_t)-1) }, { ((void *)0), 0, ((void *)0), 0, 0 } };

c_proto static const OSSL_PARAM * core_gettable_params(const OSSL_CORE_HANDLE * arg0);

c_proto static int core_get_params(const OSSL_CORE_HANDLE * arg0, OSSL_PARAM * arg1);

c_proto static OPENSSL_CORE_CTX * core_get_libctx(const OSSL_CORE_HANDLE * arg0);

c_proto static int core_thread_start(const OSSL_CORE_HANDLE * arg0, OSSL_thread_stop_handler_fn arg1, void * arg2);

c_proto static void core_new_error(const OSSL_CORE_HANDLE * arg0);

c_proto static void core_set_error_debug(const OSSL_CORE_HANDLE * arg0, const char * arg1, int arg2, const char * arg3);

c_proto static void core_vset_error(const OSSL_CORE_HANDLE * arg0, uint32_t arg1, const char * arg2, va_list arg3);

c_proto static int core_set_error_mark(const OSSL_CORE_HANDLE * arg0);

c_proto static int core_clear_last_error_mark(const OSSL_CORE_HANDLE * arg0);

c_proto static int core_pop_error_to_mark(const OSSL_CORE_HANDLE * arg0);

c_proto static int core_bio_vsnprintf(char * arg0, size_t arg1, const char * arg2, va_list arg3);

c_proto static void core_indicator_get_callback(OPENSSL_CORE_CTX * arg0, OSSL_INDICATOR_CALLBACK * * arg1);

c_proto static void core_self_test_get_callback(OPENSSL_CORE_CTX * arg0, OSSL_CALLBACK * * arg1, void * * arg2);

c_proto static size_t rand_get_entropy(const OSSL_CORE_HANDLE * arg0, unsigned char * * arg1, int arg2, size_t arg3, size_t arg4);

c_proto static size_t rand_get_user_entropy(const OSSL_CORE_HANDLE * arg0, unsigned char * * arg1, int arg2, size_t arg3, size_t arg4);

c_proto static void rand_cleanup_entropy(const OSSL_CORE_HANDLE * arg0, unsigned char * arg1, size_t arg2);

c_proto static void rand_cleanup_user_entropy(const OSSL_CORE_HANDLE * arg0, unsigned char * arg1, size_t arg2);

c_proto static size_t rand_get_nonce(const OSSL_CORE_HANDLE * arg0, unsigned char * * arg1, size_t arg2, size_t arg3, const void * arg4, size_t arg5);

c_proto static size_t rand_get_user_nonce(const OSSL_CORE_HANDLE * arg0, unsigned char * * arg1, size_t arg2, size_t arg3, const void * arg4, size_t arg5);

c_proto static void rand_cleanup_nonce(const OSSL_CORE_HANDLE * arg0, unsigned char * arg1, size_t arg2);

c_proto static void rand_cleanup_user_nonce(const OSSL_CORE_HANDLE * arg0, unsigned char * arg1, size_t arg2);

c_proto static const char * core_provider_get0_name(const OSSL_CORE_HANDLE * arg0);

c_proto static void * core_provider_get0_provider_ctx(const OSSL_CORE_HANDLE * arg0);

c_proto static const OSSL_DISPATCH * core_provider_get0_dispatch(const OSSL_CORE_HANDLE * arg0);

c_proto static int core_provider_up_ref_intern(const OSSL_CORE_HANDLE * arg0, int arg1);

c_proto static int core_provider_free_intern(const OSSL_CORE_HANDLE * arg0, int arg1);

c_proto static int core_obj_add_sigid(const OSSL_CORE_HANDLE * arg0, const char * arg1, const char * arg2, const char * arg3);

c_proto static int core_obj_create(const OSSL_CORE_HANDLE * arg0, const char * arg1, const char * arg2, const char * arg3);

c_fn static const OSSL_PARAM * core_gettable_params(const OSSL_CORE_HANDLE * handle) {
  return param_types;
}

c_fn static int core_get_params(const OSSL_CORE_HANDLE * handle, OSSL_PARAM * params) {
  OSSL_PARAM * p;
  OSSL_PROVIDER * prov = (OSSL_PROVIDER *)handle;
  if ((p = OSSL_PARAM_locate(params, "openssl-version")) != ((void *)0))
    OSSL_PARAM_set_utf8_ptr(p, "4.2.0");
  if ((p = OSSL_PARAM_locate(params, "provider-name")) != ((void *)0))
    OSSL_PARAM_set_utf8_ptr(p, prov->name);
  if ((p = OSSL_PARAM_locate(params, "module-filename")) != ((void *)0))
    OSSL_PARAM_set_utf8_ptr(p, ossl_provider_module_path(prov));
  return OSSL_PROVIDER_get_conf_parameters(prov, params);
}

c_fn static OPENSSL_CORE_CTX * core_get_libctx(const OSSL_CORE_HANDLE * handle) {
  OSSL_PROVIDER * prov = (OSSL_PROVIDER *)handle;
  ((void)(0));
  return (OPENSSL_CORE_CTX *)prov->libctx;
}

c_fn static int core_thread_start(const OSSL_CORE_HANDLE * handle, OSSL_thread_stop_handler_fn handfn, void * arg) {
  OSSL_PROVIDER * prov = (OSSL_PROVIDER *)handle;
  return ossl_init_thread_start(prov, arg, handfn);
}

c_fn static void core_new_error(const OSSL_CORE_HANDLE * handle) {
  ERR_new();
}

c_fn static void core_set_error_debug(const OSSL_CORE_HANDLE * handle, const char * file, int line, const char * func) {
  ERR_set_debug(file, line, func);
}

c_fn static void core_vset_error(const OSSL_CORE_HANDLE * handle, uint32_t reason, const char * fmt, va_list args) {
  OSSL_PROVIDER * prov = (OSSL_PROVIDER *)handle;
  if (ERR_GET_LIB(reason) != 0) {
    ERR_vset_error(ERR_GET_LIB(reason), ERR_GET_REASON(reason), fmt, args);
  } else {
    ERR_vset_error(prov->error_lib, (int)reason, fmt, args);
  }
}

c_fn static int core_set_error_mark(const OSSL_CORE_HANDLE * handle) {
  return ERR_set_mark();
}

c_fn static int core_clear_last_error_mark(const OSSL_CORE_HANDLE * handle) {
  return ERR_clear_last_mark();
}

c_fn static int core_pop_error_to_mark(const OSSL_CORE_HANDLE * handle) {
  return ERR_pop_to_mark();
}

c_fn static int core_count_to_mark(const OSSL_CORE_HANDLE * handle) {
  return ERR_count_to_mark();
}

c_fn static void core_indicator_get_callback(OPENSSL_CORE_CTX * libctx, OSSL_INDICATOR_CALLBACK * * cb) {
  OSSL_INDICATOR_get_callback((OSSL_LIB_CTX *)libctx, cb);
}

c_fn static void core_self_test_get_callback(OPENSSL_CORE_CTX * libctx, OSSL_CALLBACK * * cb, void * * cbarg) {
  OSSL_SELF_TEST_get_callback((OSSL_LIB_CTX *)libctx, cb, cbarg);
}

c_fn static size_t rand_get_entropy(const OSSL_CORE_HANDLE * handle, unsigned char * * pout, int entropy, size_t min_len, size_t max_len) {
  return ossl_rand_get_entropy((OSSL_LIB_CTX *)core_get_libctx(handle), pout, entropy, min_len, max_len);
}

c_fn static size_t rand_get_user_entropy(const OSSL_CORE_HANDLE * handle, unsigned char * * pout, int entropy, size_t min_len, size_t max_len) {
  return ossl_rand_get_user_entropy((OSSL_LIB_CTX *)core_get_libctx(handle), pout, entropy, min_len, max_len);
}

c_fn static void rand_cleanup_entropy(const OSSL_CORE_HANDLE * handle, unsigned char * buf, size_t len) {
  ossl_rand_cleanup_entropy((OSSL_LIB_CTX *)core_get_libctx(handle), buf, len);
}

c_fn static void rand_cleanup_user_entropy(const OSSL_CORE_HANDLE * handle, unsigned char * buf, size_t len) {
  ossl_rand_cleanup_user_entropy((OSSL_LIB_CTX *)core_get_libctx(handle), buf, len);
}

c_fn static size_t rand_get_nonce(const OSSL_CORE_HANDLE * handle, unsigned char * * pout, size_t min_len, size_t max_len, const void * salt, size_t salt_len) {
  return ossl_rand_get_nonce((OSSL_LIB_CTX *)core_get_libctx(handle), pout, min_len, max_len, salt, salt_len);
}

c_fn static size_t rand_get_user_nonce(const OSSL_CORE_HANDLE * handle, unsigned char * * pout, size_t min_len, size_t max_len, const void * salt, size_t salt_len) {
  return ossl_rand_get_user_nonce((OSSL_LIB_CTX *)core_get_libctx(handle), pout, min_len, max_len, salt, salt_len);
}

c_fn static void rand_cleanup_nonce(const OSSL_CORE_HANDLE * handle, unsigned char * buf, size_t len) {
  ossl_rand_cleanup_nonce((OSSL_LIB_CTX *)core_get_libctx(handle), buf, len);
}

c_fn static void rand_cleanup_user_nonce(const OSSL_CORE_HANDLE * handle, unsigned char * buf, size_t len) {
  ossl_rand_cleanup_user_nonce((OSSL_LIB_CTX *)core_get_libctx(handle), buf, len);
}

c_fn static const char * core_provider_get0_name(const OSSL_CORE_HANDLE * prov) {
  return OSSL_PROVIDER_get0_name((const OSSL_PROVIDER *)prov);
}

c_fn static void * core_provider_get0_provider_ctx(const OSSL_CORE_HANDLE * prov) {
  return OSSL_PROVIDER_get0_provider_ctx((const OSSL_PROVIDER *)prov);
}

c_fn static const OSSL_DISPATCH * core_provider_get0_dispatch(const OSSL_CORE_HANDLE * prov) {
  return OSSL_PROVIDER_get0_dispatch((const OSSL_PROVIDER *)prov);
}

c_fn static int core_provider_up_ref_intern(const OSSL_CORE_HANDLE * prov, int activate) {
  return provider_up_ref_intern((OSSL_PROVIDER *)prov, activate);
}

c_fn static int core_provider_free_intern(const OSSL_CORE_HANDLE * prov, int deactivate) {
  return provider_free_intern((OSSL_PROVIDER *)prov, deactivate);
}

c_fn static int core_obj_add_sigid(const OSSL_CORE_HANDLE * prov, const char * sign_name, const char * digest_name, const char * pkey_name) {
  int sign_nid = OBJ_txt2nid(sign_name);
  int digest_nid = 0;
  int pkey_nid = OBJ_txt2nid(pkey_name);
  if (digest_name != ((void *)0) && digest_name[0] != '\x00' && (digest_nid = OBJ_txt2nid(digest_name)) == 0)
    return 0;
  if (sign_nid == 0)
    return 0;
  if (OBJ_find_sigid_algs(sign_nid, ((void *)0), ((void *)0)))
    return 1;
  if (pkey_nid == 0)
    return 0;
  return OBJ_add_sigid(sign_nid, digest_nid, pkey_nid);
}

c_fn static int core_obj_create(const OSSL_CORE_HANDLE * prov, const char * oid, const char * sn, const char * ln) {
  return OBJ_txt2nid(oid) != 0 || OBJ_create(oid, sn, ln) != 0;
}

c_fn static int core_bio_vsnprintf(char * buf, size_t n, const char * format, va_list args) {
  int ret = vsnprintf(buf, n, format, args);
  if ((size_t)ret >= n)
    ret = -1;
  return ret;
}

c_global static const OSSL_DISPATCH core_dispatch_[54] = {
  { 1, (void (*)(void))core_gettable_params }, { 2, (void (*)(void))core_get_params }, { 4, (void (*)(void))core_get_libctx }, { 3, (void (*)(void))core_thread_start }, { 5, (void (*)(void))core_new_error }, { 6, (void (*)(void))core_set_error_debug }, { 7, (void (*)(void))core_vset_error }, { 8, (void (*)(void))core_set_error_mark },
  { 9, (void (*)(void))core_clear_last_error_mark }, { 10, (void (*)(void))core_pop_error_to_mark }, { 120, (void (*)(void))core_count_to_mark }, { 40, (void (*)(void))ossl_core_bio_new_file }, { 41, (void (*)(void))ossl_core_bio_new_mem_buf }, { 42, (void (*)(void))ossl_core_bio_read_ex }, { 43, (void (*)(void))ossl_core_bio_write_ex }, { 49, (void (*)(void))ossl_core_bio_gets },
  { 48, (void (*)(void))ossl_core_bio_puts }, { 50, (void (*)(void))ossl_core_bio_ctrl }, { 44, (void (*)(void))ossl_core_bio_up_ref }, { 45, (void (*)(void))ossl_core_bio_free }, { 46, (void (*)(void))ossl_core_bio_vprintf }, { 47, (void (*)(void))core_bio_vsnprintf }, { 100, (void (*)(void))core_self_test_get_callback }, { 95, (void (*)(void))core_indicator_get_callback },
  { 101, (void (*)(void))rand_get_entropy }, { 98, (void (*)(void))rand_get_user_entropy }, { 102, (void (*)(void))rand_cleanup_entropy }, { 96, (void (*)(void))rand_cleanup_user_entropy }, { 103, (void (*)(void))rand_get_nonce }, { 99, (void (*)(void))rand_get_user_nonce }, { 104, (void (*)(void))rand_cleanup_nonce }, { 97, (void (*)(void))rand_cleanup_user_nonce },
  { 20, (void (*)(void))CRYPTO_malloc }, { 21, (void (*)(void))CRYPTO_zalloc }, { 22, (void (*)(void))CRYPTO_free }, { 23, (void (*)(void))CRYPTO_clear_free }, { 24, (void (*)(void))CRYPTO_realloc }, { 25, (void (*)(void))CRYPTO_clear_realloc }, { 26, (void (*)(void))CRYPTO_secure_malloc }, { 27, (void (*)(void))CRYPTO_secure_zalloc },
  { 28, (void (*)(void))CRYPTO_secure_free }, { 29, (void (*)(void))CRYPTO_secure_clear_free }, { 30, (void (*)(void))CRYPTO_secure_allocated }, { 31, (void (*)(void))OPENSSL_cleanse }, { 105, (void (*)(void))ossl_provider_register_child_cb }, { 106, (void (*)(void))ossl_provider_deregister_child_cb }, { 107, (void (*)(void))core_provider_get0_name }, { 108, (void (*)(void))core_provider_get0_provider_ctx },
  { 109, (void (*)(void))core_provider_get0_dispatch }, { 110, (void (*)(void))core_provider_up_ref_intern }, { 111, (void (*)(void))core_provider_free_intern }, { 11, (void (*)(void))core_obj_add_sigid }, { 12, (void (*)(void))core_obj_create }, { 0, ((void *)0) }
};

c_global static const OSSL_DISPATCH * core_dispatch = core_dispatch_;

c_tu_end sourceTU

end OpenSSL.Crypto.ProviderCore
