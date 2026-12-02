import C99.DSL

set_option maxRecDepth 2000000
set_option maxHeartbeats 0

namespace OpenSSL.CryptoConf.ConfDef

open C99

c_tu_begin sourceTU "crypto/conf/conf_def.c"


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

c_pp "extern void * memmove(void *, const void *, size_t) __attribute__((nothrow, nonnull(1, 2)));"
c_proto extern void * memmove(void * __dest, const void * __src, size_t __n);

c_pp "extern void * memset(void *, int, size_t) __attribute__((nothrow, nonnull(1)));"
c_proto extern void * memset(void * __s, int __c, size_t __n);

c_pp "extern int memcmp(const void *, const void *, size_t) __attribute__((nothrow, pure, nonnull(1, 2)));"
c_proto extern int memcmp(const void * __s1, const void * __s2, size_t __n);

c_pp "extern int strcmp(const char *, const char *) __attribute__((nothrow, pure, nonnull(1, 2)));"
c_proto extern int strcmp(const char * __s1, const char * __s2);

c_pp "extern int strncmp(const char *, const char *, size_t) __attribute__((nothrow, pure, nonnull(1, 2)));"
c_proto extern int strncmp(const char * __s1, const char * __s2, size_t __n);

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

c_fwd struct bio_st;

c_typedef struct bio_st BIO;

c_fwd struct buf_mem_st;

c_typedef struct buf_mem_st BUF_MEM;

c_fwd struct conf_st;

c_typedef struct conf_st CONF;

c_fwd struct ossl_lib_ctx_st;

c_typedef struct ossl_lib_ctx_st OSSL_LIB_CTX;

c_proto int OPENSSL_strcasecmp(const char * s1, const char * s2);

c_pp "void * CRYPTO_malloc(size_t, const char *, int) __attribute__((malloc));"
c_proto void * CRYPTO_malloc(size_t num, const char * file, int line);

c_proto char * CRYPTO_strdup(const char * str, const char * file, int line);

c_proto void CRYPTO_free(void * ptr, const char * file, int line);

c_fn static inline int ossl_ends_with_dirsep(const char * path) {
  if (*path != '\x00')
    path += strlen(path) - 1;
  return *path == '/';
}

c_fn static inline int ossl_is_absolute_path(const char * path) {
  return path[0] == '/';
}

c_struct buf_mem_st {
  size_t length;
  char * data;
  size_t max;
  unsigned long flags;
};

c_proto BUF_MEM * BUF_MEM_new(void);

c_proto void BUF_MEM_free(BUF_MEM * a);

c_proto size_t BUF_MEM_grow(BUF_MEM * str, size_t len);

c_proto size_t BUF_MEM_grow_clean(BUF_MEM * str, size_t len);

c_fwd struct stack_st_BIO;

c_typedef void (*sk_BIO_freefunc)(BIO *);

c_typedef BIO * (*sk_BIO_copyfunc)(const BIO *);

c_fn static inline void sk_BIO_freefunc_thunk(OPENSSL_sk_freefunc freefunc_arg, void * ptr) {
  sk_BIO_freefunc freefunc = (sk_BIO_freefunc)freefunc_arg;
  freefunc((BIO *)ptr);
}

c_fn static inline void * sk_BIO_copyfunc_thunk(OPENSSL_sk_copyfunc copyfunc_arg, const void * ptr) {
  sk_BIO_copyfunc copyfunc = (sk_BIO_copyfunc)copyfunc_arg;
  return (void *)copyfunc((const BIO *)ptr);
}

c_fn static inline int sk_BIO_cmpfunc_thunk(int (*cmp)(const void *, const void *), const void * a, const void * b) {
  int (*realcmp)(const BIO *const *, const BIO *const *) = (int (*)(const BIO *const *, const BIO *const *))(cmp);
  const BIO *const * at = (const BIO *const *)a;
  const BIO *const * bt = (const BIO *const *)b;
  return realcmp(at, bt);
}

c_pp "__attribute__((unused))"
c_fn static inline BIO * ossl_check_BIO_type(BIO * ptr) {
  return ptr;
}

c_pp "__attribute__((unused))"
c_fn static inline const OPENSSL_STACK * ossl_check_const_BIO_sk_type(const struct stack_st_BIO * sk) {
  return (const OPENSSL_STACK *)sk;
}

c_pp "__attribute__((unused))"
c_fn static inline OPENSSL_STACK * ossl_check_BIO_sk_type(struct stack_st_BIO * sk) {
  return (OPENSSL_STACK *)sk;
}

c_proto BIO * BIO_new_file(const char * filename, const char * mode);

c_proto int BIO_free(BIO * a);

c_proto void BIO_vfree(BIO * a);

c_proto int BIO_gets(BIO * bp, char * buf, int size);

c_proto int BIO_printf(BIO * bio, const char * format, ...);

c_typedef void (*OPENSSL_LH_DOALL_FUNCARG)(void *, void *);

c_typedef void (*OPENSSL_LH_DOALL_FUNCARG_THUNK)(void *, void *, OPENSSL_LH_DOALL_FUNCARG);

c_fwd struct lhash_st;

c_typedef struct lhash_st OPENSSL_LHASH;

c_proto void OPENSSL_LH_doall_arg_thunk(OPENSSL_LHASH * lh, OPENSSL_LH_DOALL_FUNCARG_THUNK daaw, OPENSSL_LH_DOALL_FUNCARG fn, void * arg);

c_pp "extern int * __errno_location(void) __attribute__((nothrow, const));"
c_proto extern int * __errno_location(void);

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

c_proto void ERR_add_error_data(int num, ...);

c_proto char * ossl_safe_getenv(const char * name);

c_proto int ossl_asprintf(char * * str, const char * format, ...);

c_fwd struct OPENSSL_dir_context_st;

c_typedef struct OPENSSL_dir_context_st OPENSSL_DIR_CTX;

c_proto const char * OPENSSL_DIR_read(OPENSSL_DIR_CTX * * ctx, const char * directory);

c_proto int OPENSSL_DIR_end(OPENSSL_DIR_CTX * * ctx);

c_typedef struct {
  char * section;
  char * name;
  char * value;
} CONF_VALUE;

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

c_proto void CONF_free(struct lhash_st_CONF_VALUE * conf);

c_proto CONF_VALUE * _CONF_new_section(CONF * conf, const char * section);

c_proto CONF_VALUE * _CONF_get_section(const CONF * conf, const char * section);

c_proto int _CONF_add_string(CONF * conf, CONF_VALUE * section, CONF_VALUE * value);

c_proto char * _CONF_get_string(const CONF * conf, const char * section, const char * name);

c_proto int _CONF_new_data(CONF * conf);

c_proto void _CONF_free_data(CONF * conf);

c_global static const unsigned short CONF_type_default[128] = {
  8, 0, 0, 0, 0, 0, 0, 0,
  0, 16, 16, 0, 0, 16, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0,
  16, 512, 64, 128, 4096, 512, 512, 64,
  0, 0, 512, 512, 512, 512, 512, 512,
  1, 1, 1, 1, 1, 1, 1, 1,
  1, 1, 0, 512, 0, 0, 0, 512,
  512, 2, 2, 2, 2, 2, 2, 2,
  2, 2, 2, 2, 2, 2, 2, 2,
  2, 2, 2, 2, 2, 2, 2, 2,
  2, 2, 2, 0, 32, 0, 512, 256,
  64, 4, 4, 4, 4, 4, 4, 4,
  4, 4, 4, 4, 4, 4, 4, 4,
  4, 4, 4, 4, 4, 4, 4, 4,
  4, 4, 4, 0, 512, 0, 512, 0
};

c_global static const unsigned short CONF_type_win32[128] = {
  8, 0, 0, 0, 0, 0, 0, 0,
  0, 16, 16, 0, 0, 16, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0,
  16, 512, 1024, 0, 4096, 512, 512, 0,
  0, 0, 512, 512, 512, 512, 512, 512,
  1, 1, 1, 1, 1, 1, 1, 1,
  1, 1, 0, 2560, 0, 0, 0, 512,
  512, 2, 2, 2, 2, 2, 2, 2,
  2, 2, 2, 2, 2, 2, 2, 2,
  2, 2, 2, 2, 2, 2, 2, 2,
  2, 2, 2, 0, 0, 0, 512, 256,
  0, 4, 4, 4, 4, 4, 4, 4,
  4, 4, 4, 4, 4, 4, 4, 4,
  4, 4, 4, 4, 4, 4, 4, 4,
  4, 4, 4, 0, 512, 0, 512, 0
};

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

c_proto static int is_keytype(const CONF * conf, char c, unsigned short type);

c_proto static char * eat_ws(CONF * conf, char * p);

c_proto static void trim_ws(CONF * conf, char * start);

c_proto static char * eat_alpha_numeric(CONF * conf, char * p);

c_proto static void clear_comments(CONF * conf, char * p);

c_proto static int str_copy(CONF * conf, char * section, char * * to, char * from);

c_proto static char * scan_quote(CONF * conf, char * p);

c_proto static char * scan_dquote(CONF * conf, char * p);

c_proto static BIO * process_include(char * include, OPENSSL_DIR_CTX * * dirctx, char * * dirpath);

c_proto static BIO * get_next_file(const char * path, OPENSSL_DIR_CTX * * dirctx);

c_proto static CONF * def_create(CONF_METHOD * meth);

c_proto static int def_init_default(CONF * conf);

c_proto static int def_init_WIN32(CONF * conf);

c_proto static int def_destroy(CONF * conf);

c_proto static int def_destroy_data(CONF * conf);

c_proto static int def_load(CONF * conf, const char * name, long * eline);

c_proto static int def_load_bio(CONF * conf, BIO * bp, long * eline);

c_proto static int def_dump(const CONF * conf, BIO * bp);

c_proto static int def_is_number(const CONF * conf, char c);

c_proto static int def_to_int(const CONF * conf, char c);

c_global static CONF_METHOD default_method = {
  "OpenSSL default", def_create, def_init_default, def_destroy, def_destroy_data, def_load_bio, def_dump, def_is_number,
  def_to_int, def_load
};

c_fn CONF_METHOD * NCONF_default(void) {
  return &default_method;
}

c_global static CONF_METHOD WIN32_method = {
  "WIN32", def_create, def_init_WIN32, def_destroy, def_destroy_data, def_load_bio, def_dump, def_is_number,
  def_to_int, def_load
};

c_fn CONF_METHOD * NCONF_WIN32(void) {
  return &WIN32_method;
}

c_fn static CONF * def_create(CONF_METHOD * meth) {
  CONF * ret;
  ret = CRYPTO_malloc((sizeof((*ret))), "crypto/conf/conf_def.c", 115);
  if (ret != ((void *)0))
    if (meth->init(ret) == 0) {
      CRYPTO_free(ret, "crypto/conf/conf_def.c", 118);
      ret = ((void *)0);
    }
  return ret;
}

c_fn static int def_init_default(CONF * conf) {
  if (conf == ((void *)0))
    return 0;
  memset(conf, 0, (sizeof((*conf))));
  conf->meth = &default_method;
  conf->meth_data = (void *)CONF_type_default;
  return 1;
}

c_fn static int def_init_WIN32(CONF * conf) {
  if (conf == ((void *)0))
    return 0;
  memset(conf, 0, (sizeof((*conf))));
  conf->meth = &WIN32_method;
  conf->meth_data = (void *)CONF_type_win32;
  return 1;
}

c_fn static int def_destroy(CONF * conf) {
  if (def_destroy_data(conf)) {
    CRYPTO_free(conf, "crypto/conf/conf_def.c", 153);
    return 1;
  }
  return 0;
}

c_fn static int def_destroy_data(CONF * conf) {
  if (conf == ((void *)0))
    return 0;
  _CONF_free_data(conf);
  return 1;
}

c_fn static int def_load(CONF * conf, const char * name, long * line) {
  int ret;
  BIO * in = ((void *)0);
  in = BIO_new_file(name, "rb");
  if (in == ((void *)0)) {
    if (ERR_GET_REASON(ERR_peek_last_error()) == 128)
      (ERR_new(), ERR_set_debug("crypto/conf/conf_def.c", 179, __func__), ERR_set_error)((14), (114), ((void *)0));
    else
      (ERR_new(), ERR_set_debug("crypto/conf/conf_def.c", 181, __func__), ERR_set_error)((14), ((2 | (2 << 18L))), ((void *)0));
    return 0;
  }
  ret = def_load_bio(conf, in, line);
  BIO_free(in);
  return ret;
}

c_fn static int parsebool(const char * pval, int * flag) {
  if (OPENSSL_strcasecmp(pval, "on") == 0 || OPENSSL_strcasecmp(pval, "true") == 0) {
    *flag = 1;
  } else
    if (OPENSSL_strcasecmp(pval, "off") == 0 || OPENSSL_strcasecmp(pval, "false") == 0) {
      *flag = 0;
    } else {
      (ERR_new(), ERR_set_debug("crypto/conf/conf_def.c", 201, __func__), ERR_set_error)((14), (122), ((void *)0));
      return 0;
    }
  return 1;
}

c_fn static int def_load_bio(CONF * conf, BIO * in, long * line) {
  int bufnum = 0;
  int i;
  int ii;
  BUF_MEM * buff = ((void *)0);
  char * s;
  char * p;
  char * end;
  int again;
  int first_call = 1;
  long eline = 0;
  char btmp[24];
  CONF_VALUE * v = ((void *)0);
  CONF_VALUE * tv;
  CONF_VALUE * sv = ((void *)0);
  char * section = ((void *)0);
  char * buf;
  char * start;
  char * psection;
  char * pname;
  void * h = (void *)(conf->data);
  struct stack_st_BIO * biosk = ((void *)0);
  char * dirpath = ((void *)0);
  OPENSSL_DIR_CTX * dirctx = ((void *)0);
  if ((buff = BUF_MEM_new()) == ((void *)0)) {
    (ERR_new(), ERR_set_debug("crypto/conf/conf_def.c", 233, __func__), ERR_set_error)((14), ((7 | (2 << 18L))), ((void *)0));
    goto err;
  }
  section = CRYPTO_strdup("default", "crypto/conf/conf_def.c", 237);
  if (section == ((void *)0))
    goto err;
  if (_CONF_new_data(conf) == 0) {
    (ERR_new(), ERR_set_debug("crypto/conf/conf_def.c", 242, __func__), ERR_set_error)((14), ((14 | (2 << 18L))), ((void *)0));
    goto err;
  }
  sv = _CONF_new_section(conf, section);
  if (sv == ((void *)0)) {
    (ERR_new(), ERR_set_debug("crypto/conf/conf_def.c", 248, __func__), ERR_set_error)((14), (103), ((void *)0));
    goto err;
  }
  bufnum = 0;
  again = 0;
  for (; ; ) {
    if (!BUF_MEM_grow(buff, bufnum + 512)) {
      (ERR_new(), ERR_set_debug("crypto/conf/conf_def.c", 256, __func__), ERR_set_error)((14), ((7 | (2 << 18L))), ((void *)0));
      goto err;
    }
    p = &(buff->data[bufnum]);
    *p = '\x00';
    read_retry:
    if (in != ((void *)0) && BIO_gets(in, p, 512 - 1) < 0)
      goto err;
    p[512 - 1] = '\x00';
    ii = i = (int)strlen(p);
    if (first_call) {
      const unsigned char utf8_bom[3] = { 239, 187, 191 };
      if (i >= 3 && memcmp(p, utf8_bom, 3) == 0) {
        memmove(p, p + 3, i - 3);
        p[i - 3] = 0;
        i -= 3;
        ii -= 3;
      }
      first_call = 0;
    }
    if (i == 0 && !again) {
      BIO * parent;
      if (dirctx != ((void *)0)) {
        BIO * next;
        if ((next = get_next_file(dirpath, &dirctx)) != ((void *)0)) {
          BIO_vfree(in);
          in = next;
          goto read_retry;
        } else {
          CRYPTO_free(dirpath, "crypto/conf/conf_def.c", 293);
          dirpath = ((void *)0);
        }
      }
      if ((parent = ((BIO *)OPENSSL_sk_pop(ossl_check_BIO_sk_type(biosk)))) == ((void *)0)) {
        break;
      } else {
        BIO_vfree(in);
        in = parent;
        goto read_retry;
      }
    }
    again = 0;
    while (i > 0) {
      if ((p[i - 1] != '\x0d') && (p[i - 1] != '\x0a'))
        break;
      else
        i.-;
    }
    if (ii && i == ii)
      again = 1;
    else {
      p[i] = '\x00';
      eline++;
    }
    bufnum += i;
    v = ((void *)0);
    if (!again && bufnum >= 1) {
      p = &(buff->data[bufnum - 1]);
      if (is_keytype(conf, p[0], 32) && ((bufnum <= 1) || !is_keytype(conf, p[-1], 32))) {
        bufnum.-;
        again = 1;
      }
    }
    if (again)
      continue;
    bufnum = 0;
    buf = buff->data;
    clear_comments(conf, buf);
    s = eat_ws(conf, buf);
    if (is_keytype(conf, *s, 8))
      continue;
    if (*s == '[') {
      char * ss;
      s++;
      start = eat_ws(conf, s);
      ss = start;
      again:
      end = eat_alpha_numeric(conf, ss);
      p = eat_ws(conf, end);
      if (*p != ']') {
        if (*p != '\x00' && ss != p) {
          ss = p;
          goto again;
        }
        (ERR_new(), ERR_set_debug("crypto/conf/conf_def.c", 366, __func__), ERR_set_error)((14), (100), ((void *)0));
        goto err;
      }
      *end = '\x00';
      if (!str_copy(conf, ((void *)0), &section, start))
        goto err;
      if ((sv = _CONF_get_section(conf, section)) == ((void *)0))
        sv = _CONF_new_section(conf, section);
      if (sv == ((void *)0)) {
        (ERR_new(), ERR_set_debug("crypto/conf/conf_def.c", 375, __func__), ERR_set_error)((14), (103), ((void *)0));
        goto err;
      }
      continue;
    } else {
      pname = s;
      end = eat_alpha_numeric(conf, s);
      if ((end[0] == ':') && (end[1] == ':')) {
        *end = '\x00';
        end += 2;
        psection = pname;
        pname = end;
        end = eat_alpha_numeric(conf, end);
      } else {
        psection = section;
      }
      p = eat_ws(conf, end);
      if (((strncmp(pname, ".pragma", (sizeof((".pragma"))) - 1) == 0) ? ((pname) += (sizeof((".pragma"))) - 1, 1) : 0) && (p != pname || *p == '=')) {
        char * pval;
        if (*p == '=') {
          p++;
          p = eat_ws(conf, p);
        }
        trim_ws(conf, p);
        pval = strchr(p, ':');
        if (pval == ((void *)0) || pval == p || pval[1] == '\x00') {
          (ERR_new(), ERR_set_debug("crypto/conf/conf_def.c", 405, __func__), ERR_set_error)((14), (122), ((void *)0));
          goto err;
        }
        *pval++ = '\x00';
        trim_ws(conf, p);
        pval = eat_ws(conf, pval);
        if (strcmp(p, "dollarid") == 0) {
          if (!parsebool(pval, &conf->flag_dollarid))
            goto err;
        } else
          if (strcmp(p, "abspath") == 0) {
            if (!parsebool(pval, &conf->flag_abspath))
              goto err;
          } else
            if (strcmp(p, "includedir") == 0) {
              CRYPTO_free(conf->includedir, "crypto/conf/conf_def.c", 427);
              if ((conf->includedir = CRYPTO_strdup(pval, "crypto/conf/conf_def.c", 428)) == ((void *)0))
                goto err;
            }
        continue;
      } else
        if (((strncmp(pname, ".include", (sizeof((".include"))) - 1) == 0) ? ((pname) += (sizeof((".include"))) - 1, 1) : 0) && (p != pname || *p == '=')) {
          char * include = ((void *)0);
          BIO * next;
          const char * include_dir = ossl_safe_getenv("OPENSSL_CONF_INCLUDE");
          char * include_path = ((void *)0);
          if (include_dir == ((void *)0))
            include_dir = conf->includedir;
          if (*p == '=') {
            p++;
            p = eat_ws(conf, p);
          }
          trim_ws(conf, p);
          if (!str_copy(conf, psection, &include, p))
            goto err;
          if (include_dir != ((void *)0) && !ossl_is_absolute_path(include)) {
            const char * fmt = ossl_ends_with_dirsep(include_dir) ? "%s%s" : "%s/%s";
            if (ossl_asprintf(&include_path, fmt, include_dir, include) < 0) {
              CRYPTO_free(include, "crypto/conf/conf_def.c", 476);
              goto err;
            }
            CRYPTO_free(include, "crypto/conf/conf_def.c", 479);
          } else {
            include_path = include;
          }
          if (conf->flag_abspath && !ossl_is_absolute_path(include_path)) {
            (ERR_new(), ERR_set_debug("crypto/conf/conf_def.c", 486, __func__), ERR_set_error)((14), (125), ((void *)0));
            CRYPTO_free(include_path, "crypto/conf/conf_def.c", 487);
            goto err;
          }
          next = process_include(include_path, &dirctx, &dirpath);
          if (include_path != dirpath) {
            CRYPTO_free(include_path, "crypto/conf/conf_def.c", 496);
          }
          if (next != ((void *)0)) {
            if (biosk == ((void *)0)) {
              if ((biosk = ((struct stack_st_BIO *)OPENSSL_sk_set_thunks(OPENSSL_sk_set_copy_thunks(OPENSSL_sk_set_cmp_thunks(OPENSSL_sk_new_null(), sk_BIO_cmpfunc_thunk), sk_BIO_copyfunc_thunk), sk_BIO_freefunc_thunk))) == ((void *)0)) {
                (ERR_new(), ERR_set_debug("crypto/conf/conf_def.c", 507, __func__), ERR_set_error)((14), ((15 | (2 << 18L))), ((void *)0));
                BIO_free(next);
                goto err;
              }
            }
            if (!OPENSSL_sk_push(ossl_check_BIO_sk_type(biosk), ossl_check_BIO_type(in))) {
              (ERR_new(), ERR_set_debug("crypto/conf/conf_def.c", 513, __func__), ERR_set_error)((14), ((15 | (2 << 18L))), ((void *)0));
              BIO_free(next);
              goto err;
            }
            in = next;
          }
          continue;
        } else
          if (*p != '=') {
            (ERR_new(), ERR_set_debug("crypto/conf/conf_def.c", 522, __func__), ERR_set_error)(14, 101, "HERE-->%s", p);
            goto err;
          }
      *end = '\x00';
      p++;
      start = eat_ws(conf, p);
      trim_ws(conf, start);
      if ((v = CRYPTO_malloc((sizeof((*v))), "crypto/conf/conf_def.c", 531)) == ((void *)0))
        goto err;
      v->name = CRYPTO_strdup(pname, "crypto/conf/conf_def.c", 533);
      v->value = ((void *)0);
      if (v->name == ((void *)0))
        goto err;
      if (!str_copy(conf, psection, &(v->value), start))
        goto err;
      if (strcmp(psection, section) != 0) {
        if ((tv = _CONF_get_section(conf, psection)) == ((void *)0))
          tv = _CONF_new_section(conf, psection);
        if (tv == ((void *)0)) {
          (ERR_new(), ERR_set_debug("crypto/conf/conf_def.c", 546, __func__), ERR_set_error)((14), (103), ((void *)0));
          goto err;
        }
      } else
        tv = sv;
      if (_CONF_add_string(conf, tv, v) == 0) {
        (ERR_new(), ERR_set_debug("crypto/conf/conf_def.c", 552, __func__), ERR_set_error)((14), ((14 | (2 << 18L))), ((void *)0));
        goto err;
      }
      v = ((void *)0);
    }
  }
  BUF_MEM_free(buff);
  CRYPTO_free(section, "crypto/conf/conf_def.c", 559);
  OPENSSL_sk_free(ossl_check_BIO_sk_type(biosk));
  return 1;
  err:
  BUF_MEM_free(buff);
  CRYPTO_free(section, "crypto/conf/conf_def.c", 569);
  while (OPENSSL_sk_num(ossl_check_const_BIO_sk_type(biosk)) > 0) {
    BIO * popped = ((BIO *)OPENSSL_sk_pop(ossl_check_BIO_sk_type(biosk)));
    BIO_vfree(in);
    in = popped;
  }
  OPENSSL_sk_free(ossl_check_BIO_sk_type(biosk));
  CRYPTO_free(dirpath, "crypto/conf/conf_def.c", 582);
  if (dirctx != ((void *)0))
    OPENSSL_DIR_end(&dirctx);
  if (line != ((void *)0))
    *line = eline;
  snprintf(btmp, (sizeof((btmp))), "%ld", eline);
  ERR_add_error_data(2, "line ", btmp);
  if (h != conf->data) {
    CONF_free(conf->data);
    conf->data = ((void *)0);
  }
  if (v != ((void *)0)) {
    CRYPTO_free(v->name, "crypto/conf/conf_def.c", 595);
    CRYPTO_free(v->value, "crypto/conf/conf_def.c", 596);
    CRYPTO_free(v, "crypto/conf/conf_def.c", 597);
  }
  return 0;
}

c_fn static void clear_comments(CONF * conf, char * p) {
  for (; ; ) {
    if (is_keytype(conf, *p, 2048)) {
      *p = '\x00';
      return;
    }
    if (!is_keytype(conf, *p, 16)) {
      break;
    }
    p++;
  }
  for (; ; ) {
    if (is_keytype(conf, *p, 128)) {
      *p = '\x00';
      return;
    }
    if (is_keytype(conf, *p, 1024)) {
      p = scan_dquote(conf, p);
      continue;
    }
    if (is_keytype(conf, *p, 64)) {
      p = scan_quote(conf, p);
      continue;
    }
    if (is_keytype(conf, *p, 32)) {
      p = (((is_keytype((conf), (p)[1], 8)) ? ((p) + 1) : ((p) + 2)));
      continue;
    }
    if (is_keytype(conf, *p, 8))
      return;
    else
      p++;
  }
}

c_fn static int str_copy(CONF * conf, char * section, char * * pto, char * from) {
  int q;
  int r;
  int rr = 0;
  int to = 0;
  char * s;
  char * e;
  char * rp;
  char * p;
  char * rrp;
  char * np;
  char * cp;
  char v;
  BUF_MEM * buf;
  int ret = 0;
  if ((buf = BUF_MEM_new()) == ((void *)0))
    return 0;
  if (!BUF_MEM_grow(buf, strlen(from) + 1))
    goto err;
  for (; ; ) {
    if (is_keytype(conf, *from, 64)) {
      q = *from;
      from++;
      while (!is_keytype(conf, *from, 8) && (*from != q)) {
        if (is_keytype(conf, *from, 32)) {
          from++;
          if (is_keytype(conf, *from, 8))
            break;
        }
        buf->data[to++] = *(from++);
      }
      if (*from == q)
        from++;
    } else
      if (is_keytype(conf, *from, 1024)) {
        q = *from;
        from++;
        while (!is_keytype(conf, *from, 8)) {
          if (*from == q) {
            if (*(from + 1) == q) {
              from++;
            } else {
              break;
            }
          }
          buf->data[to++] = *(from++);
        }
        if (*from == q)
          from++;
      } else
        if (is_keytype(conf, *from, 32)) {
          from++;
          v = *(from++);
          if (is_keytype(conf, v, 8))
            break;
          else
            if (v == 'r')
              v = '\x0d';
            else
              if (v == 'n')
                v = '\x0a';
              else
                if (v == 'b')
                  v = '\x08';
                else
                  if (v == 't')
                    v = '\x09';
          buf->data[to++] = v;
        } else
          if (is_keytype(conf, *from, 8))
            break;
          else
            if (*from == '$' && (!conf->flag_dollarid || from[1] == '{' || from[1] == '(')) {
              size_t newsize;
              rrp = ((void *)0);
              s = &(from[1]);
              if (*s == '{')
                q = '}';
              else
                if (*s == '(')
                  q = ')';
                else
                  q = 0;
              if (q)
                s++;
              cp = section;
              e = np = s;
              while (is_keytype(conf, *e, ((2 | 4) | 1 | 256)) || (conf->flag_dollarid && is_keytype(conf, *e, 4096)))
                e++;
              if ((e[0] == ':') && (e[1] == ':')) {
                cp = np;
                rrp = e;
                rr = *e;
                *rrp = '\x00';
                e += 2;
                np = e;
                while (is_keytype(conf, *e, ((2 | 4) | 1 | 256)) || (conf->flag_dollarid && is_keytype(conf, *e, 4096)))
                  e++;
              }
              r = *e;
              *e = '\x00';
              rp = e;
              if (q) {
                if (r != q) {
                  (ERR_new(), ERR_set_debug("crypto/conf/conf_def.c", 736, __func__), ERR_set_error)((14), (102), ((void *)0));
                  goto err;
                }
                e++;
              }
              p = _CONF_get_string(conf, cp, np);
              if (rrp != ((void *)0))
                *rrp = rr;
              *rp = r;
              if (p == ((void *)0)) {
                (ERR_new(), ERR_set_debug("crypto/conf/conf_def.c", 756, __func__), ERR_set_error)((14), (104), ((void *)0));
                goto err;
              }
              newsize = strlen(p) + buf->length - (e - from);
              if (newsize > 65536) {
                (ERR_new(), ERR_set_debug("crypto/conf/conf_def.c", 761, __func__), ERR_set_error)((14), (116), ((void *)0));
                goto err;
              }
              if (!BUF_MEM_grow_clean(buf, newsize)) {
                (ERR_new(), ERR_set_debug("crypto/conf/conf_def.c", 765, __func__), ERR_set_error)((14), ((7 | (2 << 18L))), ((void *)0));
                goto err;
              }
              while (*p)
                buf->data[to++] = *(p++);
              from = e;
              *rp = r;
            } else
              buf->data[to++] = *(from++);
  }
  buf->data[to] = '\x00';
  CRYPTO_free(*pto, "crypto/conf/conf_def.c", 783);
  *pto = buf->data;
  buf->data = ((void *)0);
  ret = 1;
  err:
  BUF_MEM_free(buf);
  return ret;
}

c_fn static BIO * process_include(char * include, OPENSSL_DIR_CTX * * dirctx, char * * dirpath) {
  struct stat st;
  BIO * next;
  if (stat(include, &st) < 0) {
    (ERR_new(), ERR_set_debug("crypto/conf/conf_def.c", 806, __func__), ERR_set_error)(2, (*__errno_location()), "calling stat(%s)", include);
    return ((void *)0);
  }
  if ((((st.st_mode)) & 61440) == (16384)) {
    if (*dirctx != ((void *)0)) {
      (ERR_new(), ERR_set_debug("crypto/conf/conf_def.c", 813, __func__), ERR_set_error)(14, 111, "%s", include);
      return ((void *)0);
    }
    if ((next = get_next_file(include, dirctx)) != ((void *)0))
      *dirpath = include;
    return next;
  }
  next = BIO_new_file(include, "r");
  return next;
}

c_fn static BIO * get_next_file(const char * path, OPENSSL_DIR_CTX * * dirctx) {
  const char * filename;
  while ((filename = OPENSSL_DIR_read(dirctx, path)) != ((void *)0)) {
    size_t namelen;
    namelen = strlen(filename);
    if ((namelen > 5 && OPENSSL_strcasecmp(filename + namelen - 5, ".conf") == 0) || (namelen > 4 && OPENSSL_strcasecmp(filename + namelen - 4, ".cnf") == 0)) {
      const char * fmt = "%s/%s";
      char * newpath;
      BIO * bio;
      if (ossl_asprintf(&newpath, fmt, path, filename) < 0)
        break;
      bio = BIO_new_file(newpath, "r");
      CRYPTO_free(newpath, "crypto/conf/conf_def.c", 865);
      if (bio != ((void *)0))
        return bio;
    }
  }
  OPENSSL_DIR_end(dirctx);
  *dirctx = ((void *)0);
  return ((void *)0);
}

c_fn static int is_keytype(const CONF * conf, char c, unsigned short type) {
  const unsigned short * keytypes = (const unsigned short *)conf->meth_data;
  unsigned char key = (unsigned char)c;
  if (key > 127) {
    return 0;
  }
  return (keytypes[key] & type) ? 1 : 0;
}

c_fn static char * eat_ws(CONF * conf, char * p) {
  while (is_keytype(conf, *p, 16) && (!is_keytype(conf, *p, 8)))
    p++;
  return p;
}

c_fn static void trim_ws(CONF * conf, char * start) {
  char * p = start;
  while (!is_keytype(conf, *p, 8))
    p++;
  p.-;
  while ((p >= start) && is_keytype(conf, *p, 16))
    p.-;
  p++;
  *p = '\x00';
}

c_fn static char * eat_alpha_numeric(CONF * conf, char * p) {
  for (; ; ) {
    if (is_keytype(conf, *p, 32)) {
      p = (((is_keytype((conf), (p)[1], 8)) ? ((p) + 1) : ((p) + 2)));
      continue;
    }
    if (!(is_keytype(conf, *p, ((2 | 4) | 1 | 256 | 512)) || (conf->flag_dollarid && is_keytype(conf, *p, 4096))))
      return p;
    p++;
  }
}

c_fn static char * scan_quote(CONF * conf, char * p) {
  int q = *p;
  p++;
  while (!(is_keytype(conf, *p, 8)) && (*p != q)) {
    if (is_keytype(conf, *p, 32)) {
      p++;
      if (is_keytype(conf, *p, 8))
        return p;
    }
    p++;
  }
  if (*p == q)
    p++;
  return p;
}

c_fn static char * scan_dquote(CONF * conf, char * p) {
  int q = *p;
  p++;
  while (!(is_keytype(conf, *p, 8))) {
    if (*p == q) {
      if (*(p + 1) == q) {
        p++;
      } else {
        break;
      }
    }
    p++;
  }
  if (*p == q)
    p++;
  return p;
}

c_fn static void dump_value_doall_arg(const CONF_VALUE * a, BIO * out) {
  if (a->name)
    BIO_printf(out, "[%s] %s=%s\x0a", a->section, a->name, a->value);
  else
    BIO_printf(out, "[[%s]]\x0a", a->section);
}

c_pp "__attribute__((unused))"
c_fn static inline void lh_CONF_VALUE_doall_BIO_thunk(void * node, void * arg, OPENSSL_LH_DOALL_FUNCARG fn) {
  void (*fn_conv)(const CONF_VALUE *, BIO *) = (void (*)(const CONF_VALUE *, BIO *))fn;
  fn_conv((const CONF_VALUE *)node, (BIO *)arg);
}

c_pp "__attribute__((unused))"
c_fn static inline void lh_CONF_VALUE_doall_BIO(struct lhash_st_CONF_VALUE * lh, void (*fn)(const CONF_VALUE *, BIO *), BIO * arg) {
  OPENSSL_LH_doall_arg_thunk((OPENSSL_LHASH *)lh, lh_CONF_VALUE_doall_BIO_thunk, (OPENSSL_LH_DOALL_FUNCARG)fn, (void *)arg);
}

c_fwd struct lhash_st_CONF_VALUE;

c_fn static int def_dump(const CONF * conf, BIO * out) {
  lh_CONF_VALUE_doall_BIO(conf->data, dump_value_doall_arg, out);
  return 1;
}

c_fn static int def_is_number(const CONF * conf, char c) {
  return is_keytype(conf, c, 1);
}

c_fn static int def_to_int(const CONF * conf, char c) {
  return c - '0';
}

c_tu_end sourceTU

end OpenSSL.CryptoConf.ConfDef
