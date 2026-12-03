import C99.DSL

set_option maxRecDepth 2000000
set_option maxHeartbeats 0

namespace OpenSSL.CryptoConf.ConfLib

open C99

c_tu_begin sourceTU "crypto/conf/conf_lib.c"


c_typedef unsigned long __uint64_t;

c_typedef long __off_t;

c_typedef long __off64_t;

c_typedef unsigned long size_t;

c_pp "extern void * malloc(size_t) __attribute__((nothrow, malloc));"
c_proto extern void * malloc(size_t __size);

c_pp "extern void free(void *) __attribute__((nothrow));"
c_proto extern void free(void * __ptr);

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

c_proto OPENSSL_STACK * OPENSSL_sk_new(OPENSSL_sk_compfunc cmp);

c_proto OPENSSL_STACK * OPENSSL_sk_set_thunks(OPENSSL_STACK * st, OPENSSL_sk_freefunc_thunk f_thunk);

c_typedef int (*c2lean_fp_1)(const void *, const void *);

c_proto OPENSSL_STACK * OPENSSL_sk_set_cmp_thunks(OPENSSL_STACK * st, int (*c_thunk)(c2lean_fp_1, const void *, const void *));

c_proto OPENSSL_STACK * OPENSSL_sk_set_copy_thunks(OPENSSL_STACK * st, OPENSSL_sk_copyfunc_thunk cp_thunk);

c_proto int OPENSSL_sk_push(OPENSSL_STACK * st, const void * data);

c_proto void OPENSSL_sk_sort(OPENSSL_STACK * st);

c_typedef const char * OPENSSL_CSTRING;

c_fwd struct stack_st_OPENSSL_CSTRING;

c_typedef int (*sk_OPENSSL_CSTRING_compfunc)(const char *const *, const char *const *);

c_typedef void (*sk_OPENSSL_CSTRING_freefunc)(char *);

c_typedef char * (*sk_OPENSSL_CSTRING_copyfunc)(const char *);

c_fn static inline void sk_OPENSSL_CSTRING_freefunc_thunk(OPENSSL_sk_freefunc freefunc_arg, void * ptr) {
  sk_OPENSSL_CSTRING_freefunc freefunc = (sk_OPENSSL_CSTRING_freefunc)freefunc_arg;
  freefunc((char *)ptr);
}

c_fn static inline void * sk_OPENSSL_CSTRING_copyfunc_thunk(OPENSSL_sk_copyfunc copyfunc_arg, const void * ptr) {
  sk_OPENSSL_CSTRING_copyfunc copyfunc = (sk_OPENSSL_CSTRING_copyfunc)copyfunc_arg;
  return (void *)copyfunc((const char *)ptr);
}

c_fn static inline int sk_OPENSSL_CSTRING_cmpfunc_thunk(int (*cmp)(const void *, const void *), const void * a, const void * b) {
  int (*realcmp)(const char *const *, const char *const *) = (int (*)(const char *const *, const char *const *))(cmp);
  const char *const * at = (const char *const *)a;
  const char *const * bt = (const char *const *)b;
  return realcmp(at, bt);
}

c_pp "__attribute__((unused))"
c_fn static inline const char * ossl_check_OPENSSL_CSTRING_type(const char * ptr) {
  return ptr;
}

c_pp "__attribute__((unused))"
c_fn static inline OPENSSL_STACK * ossl_check_OPENSSL_CSTRING_sk_type(struct stack_st_OPENSSL_CSTRING * sk) {
  return (OPENSSL_STACK *)sk;
}

c_pp "__attribute__((unused))"
c_fn static inline OPENSSL_sk_compfunc ossl_check_OPENSSL_CSTRING_compfunc_type(sk_OPENSSL_CSTRING_compfunc cmp) {
  return (OPENSSL_sk_compfunc)cmp;
}

c_fwd struct bio_st;

c_typedef struct bio_st BIO;

c_fwd struct conf_st;

c_typedef struct conf_st CONF;

c_fwd struct ossl_init_settings_st;

c_typedef struct ossl_init_settings_st OPENSSL_INIT_SETTINGS;

c_fwd struct ossl_lib_ctx_st;

c_typedef struct ossl_lib_ctx_st OSSL_LIB_CTX;

c_pp "extern void * memset(void *, int, size_t) __attribute__((nothrow, nonnull(1)));"
c_proto extern void * memset(void * __s, int __c, size_t __n);

c_pp "extern int strcmp(const char *, const char *) __attribute__((nothrow, pure, nonnull(1, 2)));"
c_proto extern int strcmp(const char * __s1, const char * __s2);

c_pp "extern char * strdup(const char *) __attribute__((nothrow, malloc, nonnull(1)));"
c_proto extern char * strdup(const char * __s);

c_proto BIO * BIO_new_file(const char * filename, const char * mode);

c_proto BIO * BIO_new_fp(FILE * stream, int close_flag);

c_proto int BIO_free(BIO * a);

c_typedef void (*OPENSSL_LH_DOALL_FUNCARG)(void *, void *);

c_typedef void (*OPENSSL_LH_DOALL_FUNCARG_THUNK)(void *, void *, OPENSSL_LH_DOALL_FUNCARG);

c_fwd struct lhash_st;

c_typedef struct lhash_st OPENSSL_LHASH;

c_proto void OPENSSL_LH_doall_arg_thunk(OPENSSL_LHASH * lh, OPENSSL_LH_DOALL_FUNCARG_THUNK daaw, OPENSSL_LH_DOALL_FUNCARG fn, void * arg);

c_typedef struct {
  char * section;
  char * name;
  char * value;
} CONF_VALUE;

c_fwd struct stack_st_CONF_VALUE;

c_fwd union lh_CONF_VALUE_dummy;

c_union lh_CONF_VALUE_dummy {
  void * d1;
  unsigned long d2;
  int d3;
};

c_struct lhash_st_CONF_VALUE {
  union lh_CONF_VALUE_dummy dummy;
};

c_fwd struct conf_method_st;

c_typedef struct conf_method_st CONF_METHOD;

c_struct conf_method_st {
  const char * name;
  CONF * (*create)(CONF_METHOD *);
  int (*init)(CONF *);
  int (*destroy)(CONF *);
  int (*destroy_data)(CONF *);
  int (*load_bio)(CONF *, BIO *, long *);
  int (*dump)(const CONF *, BIO *);
  int (*is_number)(const CONF *, char);
  int (*to_int)(const CONF *, char);
  int (*load)(CONF *, const char *, long *);
};

c_struct conf_st {
  CONF_METHOD * meth;
  void * meth_data;
  struct lhash_st_CONF_VALUE * data;
  int flag_dollarid;
  int flag_abspath;
  char * includedir;
  OSSL_LIB_CTX * libctx;
};

c_proto void CONF_set_nconf(CONF * conf, struct lhash_st_CONF_VALUE * hash);

c_proto struct lhash_st_CONF_VALUE * CONF_load_bio(struct lhash_st_CONF_VALUE * conf, BIO * bp, long * eline);

c_proto int CONF_dump_bio(struct lhash_st_CONF_VALUE * conf, BIO * out);

c_proto CONF * NCONF_new_ex(OSSL_LIB_CTX * libctx, CONF_METHOD * meth);

c_proto CONF_METHOD * NCONF_default(void);

c_proto void NCONF_free_data(CONF * conf);

c_proto int NCONF_load_bio(CONF * conf, BIO * bp, long * eline);

c_proto struct stack_st_CONF_VALUE * NCONF_get_section(const CONF * conf, const char * section);

c_proto char * NCONF_get_string(const CONF * conf, const char * group, const char * name);

c_proto int NCONF_get_number_e(const CONF * conf, const char * group, const char * name, long * result);

c_proto int NCONF_dump_bio(const CONF * conf, BIO * out);

c_struct ossl_init_settings_st {
  char * filename;
  char * appname;
  unsigned long flags;
};

c_proto int ossl_isdigit(int c);

c_proto void ERR_new(void);

c_proto void ERR_set_debug(const char * file, int line, const char * func);

c_proto void ERR_set_error(int lib, int reason, const char * fmt, ...);

c_proto int ERR_set_mark(void);

c_proto int ERR_pop_to_mark(void);

c_proto struct stack_st_CONF_VALUE * _CONF_get_section_values(const CONF * conf, const char * section);

c_proto char * _CONF_get_string(const CONF * conf, const char * section, const char * name);

c_global static CONF_METHOD * default_CONF_method = ((void *)0);

c_fn void CONF_set_nconf(CONF * conf, struct lhash_st_CONF_VALUE * hash) {
  if (default_CONF_method == ((void *)0))
    default_CONF_method = NCONF_default();
  default_CONF_method->init(conf);
  conf->data = hash;
}

c_fn int CONF_set_default_method(CONF_METHOD * meth) {
  default_CONF_method = meth;
  return 1;
}

c_fn struct lhash_st_CONF_VALUE * CONF_load(struct lhash_st_CONF_VALUE * conf, const char * file, long * eline) {
  struct lhash_st_CONF_VALUE * ltmp;
  BIO * in = ((void *)0);
  in = BIO_new_file(file, "rb");
  if (in == ((void *)0)) {
    (ERR_new(), ERR_set_debug("crypto/conf/conf_lib.c", 58, __func__), ERR_set_error)((14), ((2 | (2 << 18L))), ((void *)0));
    return ((void *)0);
  }
  ltmp = CONF_load_bio(conf, in, eline);
  BIO_free(in);
  return ltmp;
}

c_fn struct lhash_st_CONF_VALUE * CONF_load_fp(struct lhash_st_CONF_VALUE * conf, FILE * fp, long * eline) {
  BIO * btmp;
  struct lhash_st_CONF_VALUE * ltmp;
  if ((btmp = BIO_new_fp(fp, 0)) == ((void *)0)) {
    (ERR_new(), ERR_set_debug("crypto/conf/conf_lib.c", 75, __func__), ERR_set_error)((14), ((7 | (2 << 18L))), ((void *)0));
    return ((void *)0);
  }
  ltmp = CONF_load_bio(conf, btmp, eline);
  BIO_free(btmp);
  return ltmp;
}

c_fn struct lhash_st_CONF_VALUE * CONF_load_bio(struct lhash_st_CONF_VALUE * conf, BIO * bp, long * eline) {
  CONF ctmp;
  int ret;
  CONF_set_nconf(&ctmp, conf);
  ret = NCONF_load_bio(&ctmp, bp, eline);
  if (ret)
    return ctmp.data;
  return ((void *)0);
}

c_fn struct stack_st_CONF_VALUE * CONF_get_section(struct lhash_st_CONF_VALUE * conf, const char * section) {
  if (conf == ((void *)0)) {
    return ((void *)0);
  } else {
    CONF ctmp;
    CONF_set_nconf(&ctmp, conf);
    return NCONF_get_section(&ctmp, section);
  }
}

c_fn char * CONF_get_string(struct lhash_st_CONF_VALUE * conf, const char * group, const char * name) {
  if (conf == ((void *)0)) {
    return NCONF_get_string(((void *)0), group, name);
  } else {
    CONF ctmp;
    CONF_set_nconf(&ctmp, conf);
    return NCONF_get_string(&ctmp, group, name);
  }
}

c_fn long CONF_get_number(struct lhash_st_CONF_VALUE * conf, const char * group, const char * name) {
  int status;
  long result = 0;
  ERR_set_mark();
  if (conf == ((void *)0)) {
    status = NCONF_get_number_e(((void *)0), group, name, &result);
  } else {
    CONF ctmp;
    CONF_set_nconf(&ctmp, conf);
    status = NCONF_get_number_e(&ctmp, group, name, &result);
  }
  ERR_pop_to_mark();
  return status == 0 ? 0L : result;
}

c_fn void CONF_free(struct lhash_st_CONF_VALUE * conf) {
  CONF ctmp;
  CONF_set_nconf(&ctmp, conf);
  NCONF_free_data(&ctmp);
}

c_fn int CONF_dump_fp(struct lhash_st_CONF_VALUE * conf, FILE * out) {
  BIO * btmp;
  int ret;
  if ((btmp = BIO_new_fp(out, 0)) == ((void *)0)) {
    (ERR_new(), ERR_set_debug("crypto/conf/conf_lib.c", 157, __func__), ERR_set_error)((14), ((7 | (2 << 18L))), ((void *)0));
    return 0;
  }
  ret = CONF_dump_bio(conf, btmp);
  BIO_free(btmp);
  return ret;
}

c_fn int CONF_dump_bio(struct lhash_st_CONF_VALUE * conf, BIO * out) {
  CONF ctmp;
  CONF_set_nconf(&ctmp, conf);
  return NCONF_dump_bio(&ctmp, out);
}

c_fn CONF * NCONF_new_ex(OSSL_LIB_CTX * libctx, CONF_METHOD * meth) {
  CONF * ret;
  if (meth == ((void *)0))
    meth = NCONF_default();
  ret = meth->create(meth);
  if (ret == ((void *)0)) {
    (ERR_new(), ERR_set_debug("crypto/conf/conf_lib.c", 191, __func__), ERR_set_error)((14), ((14 | (2 << 18L))), ((void *)0));
    return ((void *)0);
  }
  ret->libctx = libctx;
  return ret;
}

c_fn CONF * NCONF_new(CONF_METHOD * meth) {
  return NCONF_new_ex(((void *)0), meth);
}

c_fn void NCONF_free(CONF * conf) {
  if (conf == ((void *)0))
    return;
  conf->meth->destroy(conf);
}

c_fn void NCONF_free_data(CONF * conf) {
  if (conf == ((void *)0))
    return;
  conf->meth->destroy_data(conf);
}

c_fn OSSL_LIB_CTX * NCONF_get0_libctx(const CONF * conf) {
  return conf->libctx;
}

c_typedef struct stack_st_OPENSSL_CSTRING SECTION_NAMES;

c_pp "__attribute__((unused))"
c_fn static inline void lh_CONF_VALUE_doall_SECTION_NAMES_thunk(void * node, void * arg, OPENSSL_LH_DOALL_FUNCARG fn) {
  void (*fn_conv)(const CONF_VALUE *, SECTION_NAMES *) = (void (*)(const CONF_VALUE *, SECTION_NAMES *))fn;
  fn_conv((const CONF_VALUE *)node, (SECTION_NAMES *)arg);
}

c_pp "__attribute__((unused))"
c_fn static inline void lh_CONF_VALUE_doall_SECTION_NAMES(struct lhash_st_CONF_VALUE * lh, void (*fn)(const CONF_VALUE *, SECTION_NAMES *), SECTION_NAMES * arg) {
  OPENSSL_LH_doall_arg_thunk((OPENSSL_LHASH *)lh, lh_CONF_VALUE_doall_SECTION_NAMES_thunk, (OPENSSL_LH_DOALL_FUNCARG)fn, (void *)arg);
}

c_fwd struct lhash_st_CONF_VALUE;

c_fn static void collect_section_name(const CONF_VALUE * v, SECTION_NAMES * names) {
  if (v->name == ((void *)0))
    (void)OPENSSL_sk_push(ossl_check_OPENSSL_CSTRING_sk_type(names), ossl_check_OPENSSL_CSTRING_type(v->section));
}

c_fn static int section_name_cmp(const OPENSSL_CSTRING * a, const OPENSSL_CSTRING * b) {
  return strcmp(*a, *b);
}

c_fn struct stack_st_OPENSSL_CSTRING * NCONF_get_section_names(const CONF * cnf) {
  SECTION_NAMES * names;
  if (cnf == ((void *)0)) {
    (ERR_new(), ERR_set_debug("crypto/conf/conf_lib.c", 245, __func__), ERR_set_error)((14), (105), ((void *)0));
    return ((void *)0);
  }
  if ((names = ((struct stack_st_OPENSSL_CSTRING *)OPENSSL_sk_set_thunks(OPENSSL_sk_set_copy_thunks(OPENSSL_sk_set_cmp_thunks(OPENSSL_sk_new(ossl_check_OPENSSL_CSTRING_compfunc_type(section_name_cmp)), sk_OPENSSL_CSTRING_cmpfunc_thunk), sk_OPENSSL_CSTRING_copyfunc_thunk), sk_OPENSSL_CSTRING_freefunc_thunk))) == ((void *)0))
    return ((void *)0);
  if (cnf->data != ((void *)0)) {
    lh_CONF_VALUE_doall_SECTION_NAMES(cnf->data, collect_section_name, names);
    OPENSSL_sk_sort(ossl_check_OPENSSL_CSTRING_sk_type(names));
  }
  return names;
}

c_fn int NCONF_load(CONF * conf, const char * file, long * eline) {
  if (conf == ((void *)0)) {
    (ERR_new(), ERR_set_debug("crypto/conf/conf_lib.c", 260, __func__), ERR_set_error)((14), (105), ((void *)0));
    return 0;
  }
  return conf->meth->load(conf, file, eline);
}

c_fn int NCONF_load_fp(CONF * conf, FILE * fp, long * eline) {
  BIO * btmp;
  int ret;
  if ((btmp = BIO_new_fp(fp, 0)) == ((void *)0)) {
    (ERR_new(), ERR_set_debug("crypto/conf/conf_lib.c", 273, __func__), ERR_set_error)((14), ((7 | (2 << 18L))), ((void *)0));
    return 0;
  }
  ret = NCONF_load_bio(conf, btmp, eline);
  BIO_free(btmp);
  return ret;
}

c_fn int NCONF_load_bio(CONF * conf, BIO * bp, long * eline) {
  if (conf == ((void *)0)) {
    (ERR_new(), ERR_set_debug("crypto/conf/conf_lib.c", 285, __func__), ERR_set_error)((14), (105), ((void *)0));
    return 0;
  }
  return conf->meth->load_bio(conf, bp, eline);
}

c_fn struct stack_st_CONF_VALUE * NCONF_get_section(const CONF * conf, const char * section) {
  if (conf == ((void *)0)) {
    (ERR_new(), ERR_set_debug("crypto/conf/conf_lib.c", 295, __func__), ERR_set_error)((14), (105), ((void *)0));
    return ((void *)0);
  }
  if (section == ((void *)0)) {
    (ERR_new(), ERR_set_debug("crypto/conf/conf_lib.c", 300, __func__), ERR_set_error)((14), (107), ((void *)0));
    return ((void *)0);
  }
  return _CONF_get_section_values(conf, section);
}

c_fn char * NCONF_get_string(const CONF * conf, const char * group, const char * name) {
  char * s = _CONF_get_string(conf, group, name);
  if (s)
    return s;
  if (conf == ((void *)0)) {
    (ERR_new(), ERR_set_debug("crypto/conf/conf_lib.c", 319, __func__), ERR_set_error)((14), (106), ((void *)0));
    return ((void *)0);
  }
  (ERR_new(), ERR_set_debug("crypto/conf/conf_lib.c", 322, __func__), ERR_set_error)(14, 108, "group=%s name=%s", group != ((void *)0) ? group : "", name);
  return ((void *)0);
}

c_fn static int default_is_number(const CONF * conf, char c) {
  return ossl_isdigit(c);
}

c_fn static int default_to_int(const CONF * conf, char c) {
  return (int)(c - '0');
}

c_fn int NCONF_get_number_e(const CONF * conf, const char * group, const char * name, long * result) {
  char * str;
  long res;
  int (*is_number)(const CONF *, char) = &default_is_number;
  int (*to_int)(const CONF *, char) = &default_to_int;
  if (result == ((void *)0)) {
    (ERR_new(), ERR_set_debug("crypto/conf/conf_lib.c", 346, __func__), ERR_set_error)((14), ((258 | ((1 << 18L) | (2 << 18L)))), ((void *)0));
    return 0;
  }
  str = NCONF_get_string(conf, group, name);
  if (str == ((void *)0))
    return 0;
  if (conf != ((void *)0)) {
    if (conf->meth->is_number != ((void *)0))
      is_number = conf->meth->is_number;
    if (conf->meth->to_int != ((void *)0))
      to_int = conf->meth->to_int;
  }
  for (res = 0; is_number(conf, *str); str++) {
    const int d = to_int(conf, *str);
    if (res > (9223372036854775807L - d) / 10L) {
      (ERR_new(), ERR_set_debug("crypto/conf/conf_lib.c", 365, __func__), ERR_set_error)((14), (121), ((void *)0));
      return 0;
    }
    res = res * 10 + d;
  }
  *result = res;
  return 1;
}

c_fn long _CONF_get_number(const CONF * conf, const char * section, const char * name) {
  int status;
  long result = 0;
  ERR_set_mark();
  status = NCONF_get_number_e(conf, section, name, &result);
  ERR_pop_to_mark();
  return status == 0 ? 0L : result;
}

c_fn int NCONF_dump_fp(const CONF * conf, FILE * out) {
  BIO * btmp;
  int ret;
  if ((btmp = BIO_new_fp(out, 0)) == ((void *)0)) {
    (ERR_new(), ERR_set_debug("crypto/conf/conf_lib.c", 393, __func__), ERR_set_error)((14), ((7 | (2 << 18L))), ((void *)0));
    return 0;
  }
  ret = NCONF_dump_bio(conf, btmp);
  BIO_free(btmp);
  return ret;
}

c_fn int NCONF_dump_bio(const CONF * conf, BIO * out) {
  if (conf == ((void *)0)) {
    (ERR_new(), ERR_set_debug("crypto/conf/conf_lib.c", 405, __func__), ERR_set_error)((14), (105), ((void *)0));
    return 0;
  }
  return conf->meth->dump(conf, out);
}

c_fn OPENSSL_INIT_SETTINGS * OPENSSL_INIT_new(void) {
  OPENSSL_INIT_SETTINGS * ret = malloc((sizeof((*ret))));
  if (ret == ((void *)0))
    return ((void *)0);
  memset(ret, 0, (sizeof((*ret))));
  ret->flags = (32 | 16 | 2);
  return ret;
}

c_fn int OPENSSL_INIT_set_config_filename(OPENSSL_INIT_SETTINGS * settings, const char * filename) {
  char * newfilename = ((void *)0);
  if (filename != ((void *)0)) {
    newfilename = strdup(filename);
    if (newfilename == ((void *)0))
      return 0;
  }
  free(settings->filename);
  settings->filename = newfilename;
  return 1;
}

c_fn void OPENSSL_INIT_set_config_file_flags(OPENSSL_INIT_SETTINGS * settings, unsigned long flags) {
  settings->flags = flags;
}

c_fn int OPENSSL_INIT_set_config_appname(OPENSSL_INIT_SETTINGS * settings, const char * appname) {
  char * newappname = ((void *)0);
  if (appname != ((void *)0)) {
    newappname = strdup(appname);
    if (newappname == ((void *)0))
      return 0;
  }
  free(settings->appname);
  settings->appname = newappname;
  return 1;
}

c_fn void OPENSSL_INIT_free(OPENSSL_INIT_SETTINGS * settings) {
  if (settings == ((void *)0))
    return;
  free(settings->filename);
  free(settings->appname);
  free(settings);
}

c_tu_end sourceTU

end OpenSSL.CryptoConf.ConfLib
