import C99.DSL

set_option maxRecDepth 2000000
set_option maxHeartbeats 0

namespace OpenSSL.ProvidersImplementationsStoremgmt.FileStore

open C99

c_tu_begin sourceTU "providers/implementations/storemgmt/file_store.c"


c_typedef unsigned long size_t;

c_typedef unsigned long __dev_t;

c_typedef unsigned int __uid_t;

c_typedef unsigned int __gid_t;

c_typedef unsigned long __ino_t;

c_typedef unsigned int __mode_t;

c_typedef unsigned long __nlink_t;

c_typedef long __off_t;

c_typedef long __time_t;

c_typedef long __blksize_t;

c_typedef long __blkcnt_t;

c_typedef long __syscall_slong_t;

c_pp "extern int snprintf(char *restrict, size_t, const char *restrict, ...) __attribute__((nothrow));"
c_proto extern int snprintf(char * __s, size_t __maxlen, const char * __format, ...);

c_pp "extern void * memset(void *, int, size_t) __attribute__((nothrow, nonnull(1)));"
c_proto extern void * memset(void * __s, int __c, size_t __n);

c_pp "extern int strcmp(const char *, const char *) __attribute__((nothrow, pure, nonnull(1, 2)));"
c_proto extern int strcmp(const char * __s1, const char * __s2);

c_pp "extern char * strchr(const char *, int) __attribute__((nothrow, pure, nonnull(1)));"
c_proto extern char * strchr(const char * __s, int __c);

c_pp "extern unsigned long strlen(const char *) __attribute__((nothrow, pure, nonnull(1)));"
c_proto extern unsigned long strlen(const char * __s);

c_struct timespec {
  __time_t tv_sec;
  __syscall_slong_t tv_nsec;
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

c_fwd struct X509_name_st;

c_typedef struct X509_name_st X509_NAME;

c_fwd struct ossl_store_info_st;

c_typedef struct ossl_store_info_st OSSL_STORE_INFO;

c_fwd struct ossl_lib_ctx_st;

c_typedef struct ossl_lib_ctx_st OSSL_LIB_CTX;

c_fwd struct ossl_dispatch_st;

c_typedef struct ossl_dispatch_st OSSL_DISPATCH;

c_fwd struct ossl_algorithm_st;

c_typedef struct ossl_algorithm_st OSSL_ALGORITHM;

c_fwd struct ossl_param_st;

c_typedef struct ossl_param_st OSSL_PARAM;

c_fwd struct ossl_decoder_st;

c_typedef struct ossl_decoder_st OSSL_DECODER;

c_fwd struct ossl_decoder_ctx_st;

c_typedef struct ossl_decoder_ctx_st OSSL_DECODER_CTX;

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

c_proto int OPENSSL_strcasecmp(const char * s1, const char * s2);

c_proto int OPENSSL_strncasecmp(const char * s1, const char * s2, size_t n);

c_pp "void * CRYPTO_zalloc(size_t, const char *, int) __attribute__((malloc));"
c_proto void * CRYPTO_zalloc(size_t num, const char * file, int line);

c_proto char * CRYPTO_strdup(const char * str, const char * file, int line);

c_proto void CRYPTO_free(void * ptr, const char * file, int line);

c_struct stat {
  __dev_t st_dev;
  __ino_t st_ino;
  __nlink_t st_nlink;
  __mode_t st_mode;
  __uid_t st_uid;
  __gid_t st_gid;
  int __pad0;
  __dev_t st_rdev;
  __off_t st_size;
  __blksize_t st_blksize;
  __blkcnt_t st_blocks;
  struct timespec st_atim;
  struct timespec st_mtim;
  struct timespec st_ctim;
  __syscall_slong_t __glibc_reserved[3];
};

c_pp "extern int stat(const char *restrict, struct stat *restrict) __attribute__((nothrow, nonnull(1, 2)));"
c_proto extern int stat(const char * __file, struct stat * __buf);

c_enum {
  _ISupper = ((0) < 8 ? ((1 << (0)) << 8) : ((1 << (0)) >> 8)),
  _ISlower = ((1) < 8 ? ((1 << (1)) << 8) : ((1 << (1)) >> 8)),
  _ISalpha = ((2) < 8 ? ((1 << (2)) << 8) : ((1 << (2)) >> 8)),
  _ISdigit = ((3) < 8 ? ((1 << (3)) << 8) : ((1 << (3)) >> 8)),
  _ISxdigit = ((4) < 8 ? ((1 << (4)) << 8) : ((1 << (4)) >> 8)),
  _ISspace = ((5) < 8 ? ((1 << (5)) << 8) : ((1 << (5)) >> 8)),
  _ISprint = ((6) < 8 ? ((1 << (6)) << 8) : ((1 << (6)) >> 8)),
  _ISgraph = ((7) < 8 ? ((1 << (7)) << 8) : ((1 << (7)) >> 8)),
  _ISblank = ((8) < 8 ? ((1 << (8)) << 8) : ((1 << (8)) >> 8)),
  _IScntrl = ((9) < 8 ? ((1 << (9)) << 8) : ((1 << (9)) >> 8)),
  _ISpunct = ((10) < 8 ? ((1 << (10)) << 8) : ((1 << (10)) >> 8)),
  _ISalnum = ((11) < 8 ? ((1 << (11)) << 8) : ((1 << (11)) >> 8))
};

c_pp "extern const unsigned short ** __ctype_b_loc(void) __attribute__((nothrow, const));"
c_proto extern const unsigned short * * __ctype_b_loc(void);

c_global extern const char *const OSSL_OBJECT_PARAM_data;

c_global extern const char *const OSSL_OBJECT_PARAM_type;

c_global extern const char *const OSSL_STORE_PARAM_expect;

c_global extern const char *const OSSL_STORE_PARAM_input_type;

c_global extern const char *const OSSL_STORE_PARAM_properties;

c_global extern const char *const OSSL_STORE_PARAM_subject;

c_proto int OSSL_PARAM_is_internal_name(const void * ptr);

c_proto int OSSL_PARAM_get_int(const OSSL_PARAM * p, int * val);

c_proto int OSSL_PARAM_get_utf8_string(const OSSL_PARAM * p, char * * val, size_t max_len);

c_proto int OSSL_PARAM_get_octet_string_ptr(const OSSL_PARAM * p, const void * * val, size_t * used_len);

c_fwd struct bio_method_st;

c_typedef struct bio_method_st BIO_METHOD;

c_proto BIO * BIO_new_file(const char * filename, const char * mode);

c_proto int BIO_free(BIO * a);

c_proto long BIO_ctrl(BIO * bp, int cmd, long larg, void * parg);

c_proto int BIO_eof(BIO * b);

c_proto void BIO_free_all(BIO * a);

c_typedef_fn int OSSL_FUNC_core_get_params_fn(const OSSL_CORE_HANDLE *, OSSL_PARAM *);

c_typedef_fn void * OSSL_FUNC_store_open_fn(void *, const char *);

c_typedef_fn void * OSSL_FUNC_store_attach_fn(void *, OSSL_CORE_BIO *);

c_typedef_fn const OSSL_PARAM * OSSL_FUNC_store_settable_ctx_params_fn(void *);

c_typedef_fn int OSSL_FUNC_store_set_ctx_params_fn(void *, const OSSL_PARAM *);

c_typedef_fn int OSSL_FUNC_store_load_fn(void *, OSSL_CALLBACK *, void *, OSSL_PASSPHRASE_CALLBACK *, void *);

c_typedef_fn int OSSL_FUNC_store_eof_fn(void *);

c_typedef_fn int OSSL_FUNC_store_close_fn(void *);

c_proto extern void X509_NAME_free(X509_NAME * a);

c_proto extern X509_NAME * d2i_X509_NAME(X509_NAME * * a, const unsigned char * * in, long len);

c_proto char * X509_NAME_oneline(const X509_NAME * a, char * buf, int size);

c_proto unsigned long X509_NAME_hash_ex(const X509_NAME * x, OSSL_LIB_CTX * libctx, const char * propq, int * ok);

c_fn static inline int ossl_ends_with_dirsep(const char * path) {
  if (*path != '\x00')
    path += strlen(path) - 1;
  return *path == '/';
}

c_pp "extern int * __errno_location(void) __attribute__((nothrow, const));"
c_proto extern int * __errno_location(void);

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

c_proto void ERR_new(void);

c_proto void ERR_set_debug(const char * file, int line, const char * func);

c_proto void ERR_set_error(int lib, int reason, const char * fmt, ...);

c_proto unsigned long ERR_peek_last_error(void);

c_proto int ERR_set_mark(void);

c_proto int ERR_pop_to_mark(void);

c_proto int ERR_clear_last_mark(void);

c_proto int ossl_asprintf(char * * str, const char * format, ...);

c_fwd struct OPENSSL_dir_context_st;

c_typedef struct OPENSSL_dir_context_st OPENSSL_DIR_CTX;

c_proto const char * OPENSSL_DIR_read(OPENSSL_DIR_CTX * * ctx, const char * directory);

c_proto int OPENSSL_DIR_end(OPENSSL_DIR_CTX * * ctx);

c_proto void OSSL_DECODER_free(OSSL_DECODER * encoder);

c_proto OSSL_DECODER_CTX * OSSL_DECODER_CTX_new(void);

c_proto void OSSL_DECODER_CTX_free(OSSL_DECODER_CTX * ctx);

c_proto int OSSL_DECODER_CTX_set_passphrase_cb(OSSL_DECODER_CTX * ctx, OSSL_PASSPHRASE_CALLBACK * cb, void * cbarg);

c_proto int OSSL_DECODER_CTX_set_input_type(OSSL_DECODER_CTX * ctx, const char * input_type);

c_proto int OSSL_DECODER_CTX_set_input_structure(OSSL_DECODER_CTX * ctx, const char * input_structure);

c_proto int OSSL_DECODER_CTX_add_extra(OSSL_DECODER_CTX * ctx, OSSL_LIB_CTX * libctx, const char * propq);

c_fwd struct ossl_decoder_instance_st;

c_typedef struct ossl_decoder_instance_st OSSL_DECODER_INSTANCE;

c_proto const char * OSSL_DECODER_INSTANCE_get_input_type(OSSL_DECODER_INSTANCE * decoder_inst);

c_typedef_fn int OSSL_DECODER_CONSTRUCT(OSSL_DECODER_INSTANCE *, const OSSL_PARAM *, void *);

c_typedef_fn void OSSL_DECODER_CLEANUP(void *);

c_proto int OSSL_DECODER_CTX_set_construct(OSSL_DECODER_CTX * ctx, OSSL_DECODER_CONSTRUCT * construct);

c_proto int OSSL_DECODER_CTX_set_construct_data(OSSL_DECODER_CTX * ctx, void * construct_data);

c_proto int OSSL_DECODER_CTX_set_cleanup(OSSL_DECODER_CTX * ctx, OSSL_DECODER_CLEANUP * cleanup);

c_proto int OSSL_DECODER_from_bio(OSSL_DECODER_CTX * ctx, BIO * in);

c_proto void * ossl_decoder_from_algorithm(int id, const OSSL_ALGORITHM * algodef, OSSL_PROVIDER * prov, int no_store);

c_proto OSSL_DECODER_INSTANCE * ossl_decoder_instance_new_forprov(OSSL_DECODER * decoder, void * provctx, const char * input_structure);

c_proto void ossl_decoder_instance_free(OSSL_DECODER_INSTANCE * decoder_inst);

c_proto int ossl_decoder_ctx_add_decoder_inst(OSSL_DECODER_CTX * ctx, OSSL_DECODER_INSTANCE * di);

c_struct prov_ctx_st {
  const OSSL_CORE_HANDLE * handle;
  OSSL_LIB_CTX * libctx;
  BIO_METHOD * corebiometh;
  OSSL_FUNC_core_get_params_fn * core_get_params;
};

c_typedef struct prov_ctx_st PROV_CTX;

c_proto OSSL_LIB_CTX * ossl_prov_ctx_get0_libctx(PROV_CTX * ctx);

c_proto BIO * ossl_bio_new_from_core_bio(PROV_CTX * provctx, OSSL_CORE_BIO * corebio);

c_global extern const OSSL_ALGORITHM ossl_any_to_obj_algorithm[];

c_pp "__attribute__((unused))"
c_global static const OSSL_PARAM file_set_ctx_params_list[5] = { { (("properties")), (4), ((((void *)0))), (0), ((size_t)-1) }, { (("expect")), (1), ((((void *)0))), ((sizeof(int))), ((size_t)-1) }, { (("subject")), (5), ((((void *)0))), (0), ((size_t)-1) }, { (("input-type")), (4), ((((void *)0))), (0), ((size_t)-1) }, { ((void *)0), 0, ((void *)0), 0, 0 } };

c_struct file_set_ctx_params_st {
  OSSL_PARAM * expect;
  OSSL_PARAM * propq;
  OSSL_PARAM * sub;
  OSSL_PARAM * type;
};

c_pp "__attribute__((unused))"
c_fn static int file_set_ctx_params_decoder(const OSSL_PARAM * p, struct file_set_ctx_params_st * r) {
  const char * s;
  memset(r, 0, (sizeof((*r))));
  if (p != ((void *)0))
    for (; (s = p->key) != ((void *)0); p++) {
      if (OSSL_PARAM_is_internal_name(s))
        switch (s == OSSL_STORE_PARAM_expect ? 3921 : s == OSSL_STORE_PARAM_input_type ? 3248 : s == OSSL_STORE_PARAM_properties ? 1599 : s == OSSL_STORE_PARAM_subject ? 3794 : -1) {
        default:
          break;
        case 3921:
          goto ossl_store_param_expect;
        case 3248:
          goto ossl_store_param_input_type;
        case 1599:
          goto ossl_store_param_properties;
        case 3794:
          goto ossl_store_param_subject;
        }
      switch (s[0]) {
      default:
        break;
      case 'e':
        if (__builtin_expect(!!(strcmp("xpect", s + 1) == 0), 1)) {
          ossl_store_param_expect:
          if (__builtin_expect(!!(r->expect != ((void *)0)), 0)) {
            (ERR_new(), ERR_set_debug("./providers/implementations/storemgmt/file_store.inc", 73, __func__), ERR_set_error)(57, 252, "param %s is repeated", s);
            return 0;
          }
          r->expect = (OSSL_PARAM *)p;
        }
      break;
      case 'i':
        if (__builtin_expect(!!(strcmp("nput-type", s + 1) == 0), 1)) {
          ossl_store_param_input_type:
          if (__builtin_expect(!!(r->type != ((void *)0)), 0)) {
            (ERR_new(), ERR_set_debug("./providers/implementations/storemgmt/file_store.inc", 85, __func__), ERR_set_error)(57, 252, "param %s is repeated", s);
            return 0;
          }
          r->type = (OSSL_PARAM *)p;
        }
      break;
      case 'p':
        if (__builtin_expect(!!(strcmp("roperties", s + 1) == 0), 1)) {
          ossl_store_param_properties:
          if (__builtin_expect(!!(r->propq != ((void *)0)), 0)) {
            (ERR_new(), ERR_set_debug("./providers/implementations/storemgmt/file_store.inc", 97, __func__), ERR_set_error)(57, 252, "param %s is repeated", s);
            return 0;
          }
          r->propq = (OSSL_PARAM *)p;
        }
      break;
      case 's':
        if (__builtin_expect(!!(strcmp("ubject", s + 1) == 0), 1)) {
          ossl_store_param_subject:
          if (__builtin_expect(!!(r->sub != ((void *)0)), 0)) {
            (ERR_new(), ERR_set_debug("./providers/implementations/storemgmt/file_store.inc", 109, __func__), ERR_set_error)(57, 252, "param %s is repeated", s);
            return 0;
          }
          r->sub = (OSSL_PARAM *)p;
        }
      }
    }
  return 1;
}

c_fwd struct stack_st_OSSL_STORE_INFO;

c_typedef int (*sk_OSSL_STORE_INFO_compfunc)(const OSSL_STORE_INFO *const *, const OSSL_STORE_INFO *const *);

c_typedef void (*sk_OSSL_STORE_INFO_freefunc)(OSSL_STORE_INFO *);

c_typedef OSSL_STORE_INFO * (*sk_OSSL_STORE_INFO_copyfunc)(const OSSL_STORE_INFO *);

c_fn static inline void sk_OSSL_STORE_INFO_freefunc_thunk(OPENSSL_sk_freefunc freefunc_arg, void * ptr) {
  sk_OSSL_STORE_INFO_freefunc freefunc = (sk_OSSL_STORE_INFO_freefunc)freefunc_arg;
  freefunc((OSSL_STORE_INFO *)ptr);
}

c_fn static inline void * sk_OSSL_STORE_INFO_copyfunc_thunk(OPENSSL_sk_copyfunc copyfunc_arg, const void * ptr) {
  sk_OSSL_STORE_INFO_copyfunc copyfunc = (sk_OSSL_STORE_INFO_copyfunc)copyfunc_arg;
  return (void *)copyfunc((const OSSL_STORE_INFO *)ptr);
}

c_fn static inline int sk_OSSL_STORE_INFO_cmpfunc_thunk(int (*cmp)(const void *, const void *), const void * a, const void * b) {
  int (*realcmp)(const OSSL_STORE_INFO *const *, const OSSL_STORE_INFO *const *) = (int (*)(const OSSL_STORE_INFO *const *, const OSSL_STORE_INFO *const *))(cmp);
  const OSSL_STORE_INFO *const * at = (const OSSL_STORE_INFO *const *)a;
  const OSSL_STORE_INFO *const * bt = (const OSSL_STORE_INFO *const *)b;
  return realcmp(at, bt);
}

c_pp "__attribute__((unused))"
c_fn static inline int sk_OSSL_STORE_INFO_num(const struct stack_st_OSSL_STORE_INFO * sk) {
  return OPENSSL_sk_num((const OPENSSL_STACK *)sk);
}

c_pp "__attribute__((unused))"
c_fn static inline OSSL_STORE_INFO * sk_OSSL_STORE_INFO_value(const struct stack_st_OSSL_STORE_INFO * sk, int idx) {
  return (OSSL_STORE_INFO *)OPENSSL_sk_value((const OPENSSL_STACK *)sk, idx);
}

c_pp "__attribute__((unused))"
c_fn static inline struct stack_st_OSSL_STORE_INFO * sk_OSSL_STORE_INFO_new(sk_OSSL_STORE_INFO_compfunc compare) {
  OPENSSL_STACK * ret = OPENSSL_sk_new((OPENSSL_sk_compfunc)compare);
  OPENSSL_sk_freefunc_thunk f_thunk;
  f_thunk = (OPENSSL_sk_freefunc_thunk)sk_OSSL_STORE_INFO_freefunc_thunk;
  OPENSSL_sk_set_cmp_thunks(ret, sk_OSSL_STORE_INFO_cmpfunc_thunk);
  OPENSSL_sk_set_copy_thunks(ret, sk_OSSL_STORE_INFO_copyfunc_thunk);
  return (struct stack_st_OSSL_STORE_INFO *)OPENSSL_sk_set_thunks(ret, f_thunk);
}

c_pp "__attribute__((unused))"
c_fn static inline struct stack_st_OSSL_STORE_INFO * sk_OSSL_STORE_INFO_new_null(void) {
  OPENSSL_STACK * ret = OPENSSL_sk_new_null();
  OPENSSL_sk_freefunc_thunk f_thunk;
  f_thunk = (OPENSSL_sk_freefunc_thunk)sk_OSSL_STORE_INFO_freefunc_thunk;
  OPENSSL_sk_set_cmp_thunks(ret, sk_OSSL_STORE_INFO_cmpfunc_thunk);
  OPENSSL_sk_set_copy_thunks(ret, sk_OSSL_STORE_INFO_copyfunc_thunk);
  return (struct stack_st_OSSL_STORE_INFO *)OPENSSL_sk_set_thunks(ret, f_thunk);
}

c_pp "__attribute__((unused))"
c_fn static inline struct stack_st_OSSL_STORE_INFO * sk_OSSL_STORE_INFO_new_reserve(sk_OSSL_STORE_INFO_compfunc compare, int n) {
  OPENSSL_STACK * ret = OPENSSL_sk_new_reserve((OPENSSL_sk_compfunc)compare, n);
  OPENSSL_sk_freefunc_thunk f_thunk;
  f_thunk = (OPENSSL_sk_freefunc_thunk)sk_OSSL_STORE_INFO_freefunc_thunk;
  OPENSSL_sk_set_cmp_thunks(ret, sk_OSSL_STORE_INFO_cmpfunc_thunk);
  OPENSSL_sk_set_copy_thunks(ret, sk_OSSL_STORE_INFO_copyfunc_thunk);
  return (struct stack_st_OSSL_STORE_INFO *)OPENSSL_sk_set_thunks(ret, f_thunk);
}

c_pp "__attribute__((unused))"
c_fn static inline int sk_OSSL_STORE_INFO_reserve(struct stack_st_OSSL_STORE_INFO * sk, int n) {
  return OPENSSL_sk_reserve((OPENSSL_STACK *)sk, n);
}

c_pp "__attribute__((unused))"
c_fn static inline void sk_OSSL_STORE_INFO_free(struct stack_st_OSSL_STORE_INFO * sk) {
  OPENSSL_sk_free((OPENSSL_STACK *)sk);
}

c_pp "__attribute__((unused))"
c_fn static inline void sk_OSSL_STORE_INFO_zero(struct stack_st_OSSL_STORE_INFO * sk) {
  OPENSSL_sk_zero((OPENSSL_STACK *)sk);
}

c_pp "__attribute__((unused))"
c_fn static inline OSSL_STORE_INFO * sk_OSSL_STORE_INFO_delete(struct stack_st_OSSL_STORE_INFO * sk, int i) {
  return (OSSL_STORE_INFO *)OPENSSL_sk_delete((OPENSSL_STACK *)sk, i);
}

c_pp "__attribute__((unused))"
c_fn static inline OSSL_STORE_INFO * sk_OSSL_STORE_INFO_delete_ptr(struct stack_st_OSSL_STORE_INFO * sk, OSSL_STORE_INFO * ptr) {
  return (OSSL_STORE_INFO *)OPENSSL_sk_delete_ptr((OPENSSL_STACK *)sk, (const void *)ptr);
}

c_pp "__attribute__((unused))"
c_fn static inline int sk_OSSL_STORE_INFO_push(struct stack_st_OSSL_STORE_INFO * sk, OSSL_STORE_INFO * ptr) {
  return OPENSSL_sk_push((OPENSSL_STACK *)sk, (const void *)ptr);
}

c_pp "__attribute__((unused))"
c_fn static inline int sk_OSSL_STORE_INFO_unshift(struct stack_st_OSSL_STORE_INFO * sk, OSSL_STORE_INFO * ptr) {
  return OPENSSL_sk_unshift((OPENSSL_STACK *)sk, (const void *)ptr);
}

c_pp "__attribute__((unused))"
c_fn static inline OSSL_STORE_INFO * sk_OSSL_STORE_INFO_pop(struct stack_st_OSSL_STORE_INFO * sk) {
  return (OSSL_STORE_INFO *)OPENSSL_sk_pop((OPENSSL_STACK *)sk);
}

c_pp "__attribute__((unused))"
c_fn static inline OSSL_STORE_INFO * sk_OSSL_STORE_INFO_shift(struct stack_st_OSSL_STORE_INFO * sk) {
  return (OSSL_STORE_INFO *)OPENSSL_sk_shift((OPENSSL_STACK *)sk);
}

c_pp "__attribute__((unused))"
c_fn static inline void sk_OSSL_STORE_INFO_pop_free(struct stack_st_OSSL_STORE_INFO * sk, sk_OSSL_STORE_INFO_freefunc freefunc) {
  OPENSSL_sk_freefunc_thunk f_thunk;
  f_thunk = (OPENSSL_sk_freefunc_thunk)sk_OSSL_STORE_INFO_freefunc_thunk;
  sk = (struct stack_st_OSSL_STORE_INFO *)OPENSSL_sk_set_thunks((OPENSSL_STACK *)sk, f_thunk);
  OPENSSL_sk_pop_free((OPENSSL_STACK *)sk, (OPENSSL_sk_freefunc)freefunc);
}

c_pp "__attribute__((unused))"
c_fn static inline int sk_OSSL_STORE_INFO_insert(struct stack_st_OSSL_STORE_INFO * sk, OSSL_STORE_INFO * ptr, int idx) {
  return OPENSSL_sk_insert((OPENSSL_STACK *)sk, (const void *)ptr, idx);
}

c_pp "__attribute__((unused))"
c_fn static inline OSSL_STORE_INFO * sk_OSSL_STORE_INFO_set(struct stack_st_OSSL_STORE_INFO * sk, int idx, OSSL_STORE_INFO * ptr) {
  return (OSSL_STORE_INFO *)OPENSSL_sk_set((OPENSSL_STACK *)sk, idx, (const void *)ptr);
}

c_pp "__attribute__((unused))"
c_fn static inline int sk_OSSL_STORE_INFO_find(const struct stack_st_OSSL_STORE_INFO * sk, OSSL_STORE_INFO * ptr) {
  return OPENSSL_sk_find((const OPENSSL_STACK *)sk, (const void *)ptr);
}

c_pp "__attribute__((unused))"
c_fn static inline int sk_OSSL_STORE_INFO_find_ex(const struct stack_st_OSSL_STORE_INFO * sk, OSSL_STORE_INFO * ptr) {
  return OPENSSL_sk_find_ex((const OPENSSL_STACK *)sk, (const void *)ptr);
}

c_pp "__attribute__((unused))"
c_fn static inline int sk_OSSL_STORE_INFO_find_all(const struct stack_st_OSSL_STORE_INFO * sk, OSSL_STORE_INFO * ptr, int * pnum) {
  return OPENSSL_sk_find_all((const OPENSSL_STACK *)sk, (const void *)ptr, pnum);
}

c_pp "__attribute__((unused))"
c_fn static inline void sk_OSSL_STORE_INFO_sort(struct stack_st_OSSL_STORE_INFO * sk) {
  OPENSSL_sk_sort((OPENSSL_STACK *)sk);
}

c_pp "__attribute__((unused))"
c_fn static inline int sk_OSSL_STORE_INFO_is_sorted(const struct stack_st_OSSL_STORE_INFO * sk) {
  return OPENSSL_sk_is_sorted((const OPENSSL_STACK *)sk);
}

c_pp "__attribute__((unused))"
c_fn static inline struct stack_st_OSSL_STORE_INFO * sk_OSSL_STORE_INFO_dup(const struct stack_st_OSSL_STORE_INFO * sk) {
  OPENSSL_STACK * ret = OPENSSL_sk_dup((const OPENSSL_STACK *)sk);
  OPENSSL_sk_freefunc_thunk f_thunk;
  f_thunk = (OPENSSL_sk_freefunc_thunk)sk_OSSL_STORE_INFO_freefunc_thunk;
  OPENSSL_sk_set_cmp_thunks(ret, sk_OSSL_STORE_INFO_cmpfunc_thunk);
  OPENSSL_sk_set_copy_thunks(ret, sk_OSSL_STORE_INFO_copyfunc_thunk);
  return (struct stack_st_OSSL_STORE_INFO *)OPENSSL_sk_set_thunks(ret, f_thunk);
}

c_pp "__attribute__((unused))"
c_fn static inline struct stack_st_OSSL_STORE_INFO * sk_OSSL_STORE_INFO_deep_copy(const struct stack_st_OSSL_STORE_INFO * sk, sk_OSSL_STORE_INFO_copyfunc copyfunc, sk_OSSL_STORE_INFO_freefunc freefunc) {
  OPENSSL_STACK * ret = OPENSSL_sk_deep_copy((const OPENSSL_STACK *)sk, (OPENSSL_sk_copyfunc)copyfunc, (OPENSSL_sk_freefunc)freefunc);
  OPENSSL_sk_freefunc_thunk f_thunk;
  f_thunk = (OPENSSL_sk_freefunc_thunk)sk_OSSL_STORE_INFO_freefunc_thunk;
  OPENSSL_sk_set_cmp_thunks(ret, sk_OSSL_STORE_INFO_cmpfunc_thunk);
  OPENSSL_sk_set_copy_thunks(ret, sk_OSSL_STORE_INFO_copyfunc_thunk);
  return (struct stack_st_OSSL_STORE_INFO *)OPENSSL_sk_set_thunks(ret, f_thunk);
}

c_pp "__attribute__((unused))"
c_fn static inline sk_OSSL_STORE_INFO_compfunc sk_OSSL_STORE_INFO_set_cmp_func(struct stack_st_OSSL_STORE_INFO * sk, sk_OSSL_STORE_INFO_compfunc compare) {
  return (sk_OSSL_STORE_INFO_compfunc)OPENSSL_sk_set_cmp_func((OPENSSL_STACK *)sk, (OPENSSL_sk_compfunc)compare);
}

c_proto static void * file_open(void * arg0, const char * arg1);

c_proto static void * file_attach(void * arg0, OSSL_CORE_BIO * arg1);

c_proto static const OSSL_PARAM * file_settable_ctx_params(void * arg0);

c_proto static int file_set_ctx_params(void * arg0, const OSSL_PARAM * arg1);

c_proto static int file_load(void * arg0, OSSL_CALLBACK * arg1, void * arg2, OSSL_PASSPHRASE_CALLBACK * arg3, void * arg4);

c_proto static int file_eof(void * arg0);

c_proto static int file_close(void * arg0);

c_enum { IS_FILE = 0, IS_DIR };

c_struct file_ctx_st {
  void * provctx;
  char * uri;
  unsigned int type;
  union {
    struct {
      BIO * file;
      OSSL_DECODER_CTX * decoderctx;
      char * input_type;
      char * propq;
    } file;
    struct {
      OPENSSL_DIR_CTX * ctx;
      int end_reached;
      char search_name[9];
      const char * last_entry;
      int last_errno;
    } dir;
  } _;
  int expected_type;
  int fatal_error;
};

c_fn static void free_file_ctx(struct file_ctx_st * ctx) {
  if (ctx == ((void *)0))
    return;
  CRYPTO_free(ctx->uri, "providers/implementations/storemgmt/file_store.c", 111);
  if (ctx->type != IS_DIR) {
    OSSL_DECODER_CTX_free(ctx->_.file.decoderctx);
    CRYPTO_free(ctx->_.file.propq, "providers/implementations/storemgmt/file_store.c", 114);
    CRYPTO_free(ctx->_.file.input_type, "providers/implementations/storemgmt/file_store.c", 115);
  }
  CRYPTO_free(ctx, "providers/implementations/storemgmt/file_store.c", 117);
}

c_fn static struct file_ctx_st * new_file_ctx(int type, const char * uri, void * provctx) {
  struct file_ctx_st * ctx = ((void *)0);
  if ((ctx = CRYPTO_zalloc((sizeof((*ctx))), "providers/implementations/storemgmt/file_store.c", 125)) != ((void *)0) && (uri == ((void *)0) || (ctx->uri = CRYPTO_strdup(uri, "providers/implementations/storemgmt/file_store.c", 126)) != ((void *)0))) {
    ctx->type = type;
    ctx->provctx = provctx;
    return ctx;
  }
  free_file_ctx(ctx);
  return ((void *)0);
}

c_proto static int file_load_construct(OSSL_DECODER_INSTANCE * arg0, const OSSL_PARAM * arg1, void * arg2);

c_proto static void file_load_cleanup(void * arg0);

c_fn static const char * uri_file_stat(const char * uri, struct stat * st) {
  const char * path = uri;
  const char * q;
  struct stat local_st;
  ERR_set_mark();
  if (st == ((void *)0))
    st = &local_st;
  if (!(OPENSSL_strncasecmp(uri, "file://", (sizeof(("file://"))) - 1) == 0)) {
    if (stat(path, st) == 0) {
      ERR_pop_to_mark();
      return uri;
    }
    (ERR_new(), ERR_set_debug("providers/implementations/storemgmt/file_store.c", 173, __func__), ERR_set_error)(2, (*__errno_location()), "calling stat(%s)", path);
  }
  if (!((OPENSSL_strncasecmp(path, "file:", (sizeof(("file:"))) - 1) == 0) ? ((path) += (sizeof(("file:"))) - 1, 1) : 0)) {
    ERR_clear_last_mark();
    return ((void *)0);
  }
  q = path;
  if (((OPENSSL_strncasecmp(q, "//", (sizeof(("//"))) - 1) == 0) ? ((q) += (sizeof(("//"))) - 1, 1) : 0)) {
    if (((OPENSSL_strncasecmp(q, "localhost/", (sizeof(("localhost/"))) - 1) == 0) ? ((q) += (sizeof(("localhost/"))) - 1, 1) : 0) || ((OPENSSL_strncasecmp(q, "/", (sizeof(("/"))) - 1) == 0) ? ((q) += (sizeof(("/"))) - 1, 1) : 0)) {
      path = q - 1;
    } else {
      const char * p = strchr(q, '/');
      size_t len = p == ((void *)0) ? strlen(q) : (size_t)(p - q);
      (ERR_new(), ERR_set_debug("providers/implementations/storemgmt/file_store.c", 205, __func__), ERR_set_error)(44, 111, "%.*s", len, q);
      ERR_clear_last_mark();
      return ((void *)0);
    }
  }
  if (stat(path, st) == 0) {
    ERR_pop_to_mark();
    return path;
  }
  (ERR_new(), ERR_set_debug("providers/implementations/storemgmt/file_store.c", 221, __func__), ERR_set_error)(2, (*__errno_location()), "calling stat(%s)", path);
  ERR_clear_last_mark();
  return ((void *)0);
}

c_fn static struct file_ctx_st * file_open_stream(BIO * source, const char * uri, void * provctx) {
  struct file_ctx_st * ctx;
  if ((ctx = new_file_ctx(IS_FILE, uri, provctx)) == ((void *)0)) {
    (ERR_new(), ERR_set_debug("providers/implementations/storemgmt/file_store.c", 242, __func__), ERR_set_error)((57), ((57 | (2 << 18L))), ((void *)0));
    goto err;
  }
  ctx->_.file.file = source;
  return ctx;
  err:
  free_file_ctx(ctx);
  return ((void *)0);
}

c_fn static void * file_open_dir(const char * path, const char * uri, void * provctx) {
  struct file_ctx_st * ctx;
  if ((ctx = new_file_ctx(IS_DIR, uri, provctx)) == ((void *)0)) {
    (ERR_new(), ERR_set_debug("providers/implementations/storemgmt/file_store.c", 259, __func__), ERR_set_error)((57), ((57 | (2 << 18L))), ((void *)0));
    return ((void *)0);
  }
  ctx->_.dir.last_entry = OPENSSL_DIR_read(&ctx->_.dir.ctx, path);
  ctx->_.dir.last_errno = (*__errno_location());
  if (ctx->_.dir.last_entry == ((void *)0)) {
    if (ctx->_.dir.last_errno != 0) {
      (ERR_new(), ERR_set_debug("providers/implementations/storemgmt/file_store.c", 267, __func__), ERR_set_error)(2, ctx->_.dir.last_errno, "Calling OPENSSL_DIR_read(\"%s\")", path);
      goto err;
    }
    ctx->_.dir.end_reached = 1;
  }
  return ctx;
  err:
  file_close(ctx);
  return ((void *)0);
}

c_fn static void * file_open(void * provctx, const char * uri) {
  struct file_ctx_st * ctx = ((void *)0);
  struct stat st;
  const char * path = uri_file_stat(uri, &st);
  BIO * bio;
  if (path == ((void *)0))
    return ((void *)0);
  if ((((st.st_mode)) & 61440) == (16384))
    ctx = file_open_dir(path, uri, provctx);
  else
    if ((bio = BIO_new_file(path, "rb")) == ((void *)0) || (ctx = file_open_stream(bio, uri, provctx)) == ((void *)0))
      BIO_free_all(bio);
  return ctx;
}

c_fn static void * file_attach(void * provctx, OSSL_CORE_BIO * cin) {
  struct file_ctx_st * ctx;
  BIO * new_bio = ossl_bio_new_from_core_bio(provctx, cin);
  if (new_bio == ((void *)0))
    return ((void *)0);
  ctx = file_open_stream(new_bio, ((void *)0), provctx);
  if (ctx == ((void *)0))
    BIO_free(new_bio);
  return ctx;
}

c_fn static const OSSL_PARAM * file_settable_ctx_params(void * provctx) {
  return file_set_ctx_params_list;
}

c_fn static int file_set_ctx_params(void * loaderctx, const OSSL_PARAM * params) {
  struct file_ctx_st * ctx = loaderctx;
  struct file_set_ctx_params_st p;
  if (ctx == ((void *)0) || !file_set_ctx_params_decoder(params, &p))
    return 0;
  if (ctx->type != IS_DIR) {
    if (p.propq != ((void *)0)) {
      CRYPTO_free(ctx->_.file.propq, "providers/implementations/storemgmt/file_store.c", 333);
      ctx->_.file.propq = ((void *)0);
      if (!OSSL_PARAM_get_utf8_string(p.propq, &ctx->_.file.propq, 0))
        return 0;
    }
    if (p.type != ((void *)0)) {
      CRYPTO_free(ctx->_.file.input_type, "providers/implementations/storemgmt/file_store.c", 339);
      ctx->_.file.input_type = ((void *)0);
      if (!OSSL_PARAM_get_utf8_string(p.type, &ctx->_.file.input_type, 0))
        return 0;
    }
  }
  if (p.expect != ((void *)0) && !OSSL_PARAM_get_int(p.expect, &ctx->expected_type))
    return 0;
  if (p.sub != ((void *)0)) {
    const unsigned char * der = ((void *)0);
    size_t der_len = 0;
    X509_NAME * x509_name;
    unsigned long hash;
    int ok = 0;
    if (!OSSL_PARAM_get_octet_string_ptr(p.sub, (const void * *)&der, &der_len) || der_len > 9223372036854775807L || (x509_name = d2i_X509_NAME(((void *)0), &der, (long)der_len)) == ((void *)0))
      return 0;
    if (ctx->type != IS_DIR) {
      char * str = X509_NAME_oneline(x509_name, ((void *)0), 0);
      (ERR_new(), ERR_set_debug("providers/implementations/storemgmt/file_store.c", 363, __func__), ERR_set_error)(57, 222, "uri=%s:subject=%s", ctx->uri, str);
      CRYPTO_free(str, "providers/implementations/storemgmt/file_store.c", 365);
      goto end;
    }
    hash = X509_NAME_hash_ex(x509_name, ossl_prov_ctx_get0_libctx(ctx->provctx), ((void *)0), &ok);
    snprintf(ctx->_.dir.search_name, (sizeof((ctx->_.dir.search_name))), "%08lx", hash);
    end:
    X509_NAME_free(x509_name);
    if (ok == 0)
      return 0;
  }
  return 1;
}

c_struct file_load_data_st {
  OSSL_CALLBACK * object_cb;
  void * object_cbarg;
};

c_fn static int file_load_construct(OSSL_DECODER_INSTANCE * decoder_inst, const OSSL_PARAM * params, void * construct_data) {
  struct file_load_data_st * data = construct_data;
  return data->object_cb(params, data->object_cbarg);
}

c_fn static void file_load_cleanup(void * construct_data) {
}

c_fn static int file_setup_decoders(struct file_ctx_st * ctx) {
  OSSL_LIB_CTX * libctx = ossl_prov_ctx_get0_libctx(ctx->provctx);
  const OSSL_ALGORITHM * to_algo = ((void *)0);
  const char * input_structure = ((void *)0);
  int ok = 0;
  if (ctx->_.file.decoderctx == ((void *)0)) {
    if ((ctx->_.file.decoderctx = OSSL_DECODER_CTX_new()) == ((void *)0)) {
      (ERR_new(), ERR_set_debug("providers/implementations/storemgmt/file_store.c", 431, __func__), ERR_set_error)((57), ((60 | (2 << 18L))), ((void *)0));
      goto err;
    }
    if (!OSSL_DECODER_CTX_set_input_type(ctx->_.file.decoderctx, ctx->_.file.input_type)) {
      (ERR_new(), ERR_set_debug("providers/implementations/storemgmt/file_store.c", 438, __func__), ERR_set_error)((57), ((60 | (2 << 18L))), ((void *)0));
      goto err;
    }
    switch (ctx->expected_type) {
    case 3:
      input_structure = "SubjectPublicKeyInfo";
    if (!OSSL_DECODER_CTX_set_input_structure(ctx->_.file.decoderctx, input_structure)) {
      (ERR_new(), ERR_set_debug("providers/implementations/storemgmt/file_store.c", 453, __func__), ERR_set_error)((57), ((60 | (2 << 18L))), ((void *)0));
      goto err;
    }
    break;
    case 4:
      input_structure = "EncryptedPrivateKeyInfo";
    if (!OSSL_DECODER_CTX_set_input_structure(ctx->_.file.decoderctx, input_structure)) {
      (ERR_new(), ERR_set_debug("providers/implementations/storemgmt/file_store.c", 470, __func__), ERR_set_error)((57), ((60 | (2 << 18L))), ((void *)0));
      goto err;
    }
    break;
    case 5:
      input_structure = "Certificate";
    if (!OSSL_DECODER_CTX_set_input_structure(ctx->_.file.decoderctx, input_structure)) {
      (ERR_new(), ERR_set_debug("providers/implementations/storemgmt/file_store.c", 478, __func__), ERR_set_error)((57), ((60 | (2 << 18L))), ((void *)0));
      goto err;
    }
    break;
    case 6:
      input_structure = "CertificateList";
    if (!OSSL_DECODER_CTX_set_input_structure(ctx->_.file.decoderctx, input_structure)) {
      (ERR_new(), ERR_set_debug("providers/implementations/storemgmt/file_store.c", 486, __func__), ERR_set_error)((57), ((60 | (2 << 18L))), ((void *)0));
      goto err;
    }
    break;
    case 7:
      break;
    default:
      break;
    }
    for (to_algo = ossl_any_to_obj_algorithm; to_algo->algorithm_names != ((void *)0); to_algo++) {
      OSSL_DECODER * to_obj = ((void *)0);
      OSSL_DECODER_INSTANCE * to_obj_inst = ((void *)0);
      const char * input_type;
      to_obj = ossl_decoder_from_algorithm(0, to_algo, ((void *)0), 0);
      if (to_obj != ((void *)0))
        to_obj_inst = ossl_decoder_instance_new_forprov(to_obj, ctx->provctx, input_structure);
      OSSL_DECODER_free(to_obj);
      if (to_obj_inst == ((void *)0))
        goto err;
      input_type = OSSL_DECODER_INSTANCE_get_input_type(to_obj_inst);
      if (ctx->_.file.input_type != ((void *)0) && OPENSSL_strcasecmp(input_type, ctx->_.file.input_type) != 0 && (OPENSSL_strcasecmp(ctx->_.file.input_type, "PEM") != 0 || OPENSSL_strcasecmp(input_type, "der") != 0)) {
        ossl_decoder_instance_free(to_obj_inst);
        continue;
      }
      if ((ctx->expected_type != 7) && OPENSSL_strcasecmp(input_type, "raw") == 0) {
        ossl_decoder_instance_free(to_obj_inst);
        continue;
      }
      if (!ossl_decoder_ctx_add_decoder_inst(ctx->_.file.decoderctx, to_obj_inst)) {
        ossl_decoder_instance_free(to_obj_inst);
        (ERR_new(), ERR_set_debug("providers/implementations/storemgmt/file_store.c", 543, __func__), ERR_set_error)((57), ((60 | (2 << 18L))), ((void *)0));
        goto err;
      }
    }
    if (!OSSL_DECODER_CTX_add_extra(ctx->_.file.decoderctx, libctx, ctx->_.file.propq)) {
      (ERR_new(), ERR_set_debug("providers/implementations/storemgmt/file_store.c", 550, __func__), ERR_set_error)((57), ((60 | (2 << 18L))), ((void *)0));
      goto err;
    }
    if (!OSSL_DECODER_CTX_set_construct(ctx->_.file.decoderctx, file_load_construct) || !OSSL_DECODER_CTX_set_cleanup(ctx->_.file.decoderctx, file_load_cleanup)) {
      (ERR_new(), ERR_set_debug("providers/implementations/storemgmt/file_store.c", 562, __func__), ERR_set_error)((57), ((60 | (2 << 18L))), ((void *)0));
      goto err;
    }
  }
  ok = 1;
  err:
  return ok;
}

c_fn static int file_load_file(struct file_ctx_st * ctx, OSSL_CALLBACK * object_cb, void * object_cbarg, OSSL_PASSPHRASE_CALLBACK * pw_cb, void * pw_cbarg) {
  struct file_load_data_st data;
  int ret;
  int err;
  if (!file_setup_decoders(ctx)) {
    ctx->fatal_error = 1;
    return 0;
  }
  data.object_cb = object_cb;
  data.object_cbarg = object_cbarg;
  if (!OSSL_DECODER_CTX_set_construct_data(ctx->_.file.decoderctx, &data))
    return 0;
  OSSL_DECODER_CTX_set_passphrase_cb(ctx->_.file.decoderctx, pw_cb, pw_cbarg);
  ERR_set_mark();
  ret = OSSL_DECODER_from_bio(ctx->_.file.decoderctx, ctx->_.file.file);
  if (BIO_eof(ctx->_.file.file) && ((err = ERR_peek_last_error()) != 0) && ERR_GET_LIB(err) == 60 && ERR_GET_REASON(err) == (268 | (2 << 18L)))
    ERR_pop_to_mark();
  else
    ERR_clear_last_mark();
  return ret;
}

c_fn static char * file_name_to_uri(struct file_ctx_st * ctx, const char * name) {
  const char * pathsep = ossl_ends_with_dirsep(ctx->uri) ? "" : "/";
  char * data;
  ((void)(0));
  if (ossl_asprintf(&data, "%s%s%s", ctx->uri, pathsep, name) < 0)
    return ((void *)0);
  return data;
}

c_fn static int file_name_check(struct file_ctx_st * ctx, const char * name) {
  const char * p = ((void *)0);
  size_t len = strlen(ctx->_.dir.search_name);
  if (ctx->_.dir.search_name[0] == '\x00')
    return 1;
  if (ctx->expected_type != 0 && ctx->expected_type != 5 && ctx->expected_type != 6)
    return 0;
  if (OPENSSL_strncasecmp(name, ctx->_.dir.search_name, len) != 0 || name[len] != '.')
    return 0;
  p = &name[len + 1];
  if (*p == 'r') {
    p++;
    if (ctx->expected_type != 0 && ctx->expected_type != 6)
      return 0;
  } else
    if (ctx->expected_type == 6) {
      return 0;
    }
  if (!((*__ctype_b_loc())[(int)(((unsigned char)*p))] & (unsigned short)_ISdigit))
    return 0;
  while (((*__ctype_b_loc())[(int)(((unsigned char)*p))] & (unsigned short)_ISdigit))
    p++;
  return *p == '\x00';
}

c_fn static int file_load_dir_entry(struct file_ctx_st * ctx, OSSL_CALLBACK * object_cb, void * object_cbarg, OSSL_PASSPHRASE_CALLBACK * pw_cb, void * pw_cbarg) {
  static const int object_type = 1;
  OSSL_PARAM object[3] = { { ((OSSL_OBJECT_PARAM_type)), (1), (((int *)&object_type)), ((sizeof(int))), ((size_t)-1) }, { ((OSSL_OBJECT_PARAM_data)), (4), ((((void *)0))), (0), ((size_t)-1) }, { ((void *)0), 0, ((void *)0), 0, 0 } };
  char * newname = ((void *)0);
  int ok;
  do {
    if (ctx->_.dir.last_entry == ((void *)0)) {
      if (!ctx->_.dir.end_reached) {
        ((void)(0));
        (ERR_new(), ERR_set_debug("providers/implementations/storemgmt/file_store.c", 705, __func__), ERR_set_error)((2), (ctx->_.dir.last_errno), ((void *)0));
      }
      return 0;
    }
    if (ctx->_.dir.last_entry[0] != '.' && file_name_check(ctx, ctx->_.dir.last_entry)) {
      if ((newname = file_name_to_uri(ctx, ctx->_.dir.last_entry)) == ((void *)0))
        return 0;
    }
    ctx->_.dir.last_entry = OPENSSL_DIR_read(&ctx->_.dir.ctx, ctx->uri);
    ctx->_.dir.last_errno = (*__errno_location());
    if (ctx->_.dir.last_entry == ((void *)0) && ctx->_.dir.last_errno == 0)
      ctx->_.dir.end_reached = 1;
  } while (newname == ((void *)0));
  object[1].data = newname;
  object[1].data_size = strlen(newname);
  ok = object_cb(object, object_cbarg);
  CRYPTO_free(newname, "providers/implementations/storemgmt/file_store.c", 735);
  return ok;
}

c_fn static int file_load(void * loaderctx, OSSL_CALLBACK * object_cb, void * object_cbarg, OSSL_PASSPHRASE_CALLBACK * pw_cb, void * pw_cbarg) {
  struct file_ctx_st * ctx = loaderctx;
  switch (ctx->type) {
  case IS_FILE:
    return file_load_file(ctx, object_cb, object_cbarg, pw_cb, pw_cbarg);
  case IS_DIR:
    return file_load_dir_entry(ctx, object_cb, object_cbarg, pw_cb, pw_cbarg);
  default:
    break;
  }
  ((void)(0));
  return 0;
}

c_fn static int file_eof(void * loaderctx) {
  struct file_ctx_st * ctx = loaderctx;
  if (ctx->fatal_error)
    return 1;
  switch (ctx->type) {
  case IS_DIR:
    return ctx->_.dir.end_reached;
  case IS_FILE:
    return !(int)BIO_ctrl(ctx->_.file.file, 10, 0, ((void *)0)) && BIO_eof(ctx->_.file.file);
  }
  ((void)(0));
  return 1;
}

c_fn static int file_close_dir(struct file_ctx_st * ctx) {
  if (ctx->_.dir.ctx != ((void *)0))
    OPENSSL_DIR_end(&ctx->_.dir.ctx);
  free_file_ctx(ctx);
  return 1;
}

c_fn static int file_close_stream(struct file_ctx_st * ctx) {
  BIO_free(ctx->_.file.file);
  ctx->_.file.file = ((void *)0);
  free_file_ctx(ctx);
  return 1;
}

c_fn static int file_close(void * loaderctx) {
  struct file_ctx_st * ctx = loaderctx;
  switch (ctx->type) {
  case IS_DIR:
    return file_close_dir(ctx);
  case IS_FILE:
    return file_close_stream(ctx);
  }
  ((void)(0));
  return 1;
}

c_global const OSSL_DISPATCH ossl_file_store_functions[8] = { { 1, (void (*)(void))file_open }, { 2, (void (*)(void))file_attach }, { 3, (void (*)(void))file_settable_ctx_params }, { 4, (void (*)(void))file_set_ctx_params }, { 5, (void (*)(void))file_load }, { 6, (void (*)(void))file_eof }, { 7, (void (*)(void))file_close }, { 0, ((void *)0) } };

c_tu_end sourceTU

end OpenSSL.ProvidersImplementationsStoremgmt.FileStore
