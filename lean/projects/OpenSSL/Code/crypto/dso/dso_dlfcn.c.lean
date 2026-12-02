import C99.DSL

set_option maxRecDepth 2000000
set_option maxHeartbeats 0

namespace OpenSSL.CryptoDso.DsoDlfcn

open C99

c_tu_begin sourceTU "crypto/dso/dso_dlfcn.c"


c_typedef unsigned long size_t;

c_pp "extern void * memcpy(void *restrict, const void *restrict, size_t) __attribute__((nothrow, nonnull(1, 2)));"
c_proto extern void * memcpy(void * __dest, const void * __src, size_t __n);

c_pp "extern char * strchr(const char *, int) __attribute__((nothrow, pure, nonnull(1)));"
c_proto extern char * strchr(const char * __s, int __c);

c_pp "extern unsigned long strlen(const char *) __attribute__((nothrow, pure, nonnull(1)));"
c_proto extern unsigned long strlen(const char * __s);

c_fwd struct stack_st;

c_typedef struct stack_st OPENSSL_STACK;

c_proto int OPENSSL_sk_num(const OPENSSL_STACK * arg0);

c_proto void * OPENSSL_sk_value(const OPENSSL_STACK * arg0, int arg1);

c_proto int OPENSSL_sk_push(OPENSSL_STACK * st, const void * data);

c_proto void * OPENSSL_sk_pop(OPENSSL_STACK * st);

c_fwd struct crypto_ex_data_st;

c_typedef struct crypto_ex_data_st CRYPTO_EX_DATA;

c_fwd struct ossl_lib_ctx_st;

c_typedef struct ossl_lib_ctx_st OSSL_LIB_CTX;

c_fwd struct stack_st_void;

c_struct crypto_ex_data_st {
  OSSL_LIB_CTX * ctx;
  struct stack_st_void * sk;
};

c_fwd struct stack_st_void;

c_pp "__attribute__((unused))"
c_fn static inline void * ossl_check_void_type(void * ptr) {
  return ptr;
}

c_pp "__attribute__((unused))"
c_fn static inline const OPENSSL_STACK * ossl_check_const_void_sk_type(const struct stack_st_void * sk) {
  return (const OPENSSL_STACK *)sk;
}

c_pp "__attribute__((unused))"
c_fn static inline OPENSSL_STACK * ossl_check_void_sk_type(struct stack_st_void * sk) {
  return (OPENSSL_STACK *)sk;
}

c_proto char * CRYPTO_strdup(const char * str, const char * file, int line);

c_proto void CRYPTO_free(void * ptr, const char * file, int line);

c_pp "extern int * __errno_location(void) __attribute__((nothrow, const));"
c_proto extern int * __errno_location(void);

c_proto void ERR_new(void);

c_proto void ERR_set_debug(const char * file, int line, const char * func);

c_proto void ERR_set_error(int lib, int reason, const char * fmt, ...);

c_proto void ERR_add_error_data(int num, ...);

c_proto int ossl_asprintf(char * * str, const char * format, ...);

c_typedef void (*DSO_FUNC_TYPE)(void);

c_fwd struct dso_st;

c_typedef struct dso_st DSO;

c_fwd struct dso_meth_st;

c_typedef struct dso_meth_st DSO_METHOD;

c_typedef char * (*DSO_NAME_CONVERTER_FUNC)(DSO *, const char *);

c_typedef char * (*DSO_MERGER_FUNC)(DSO *, const char *, const char *);

c_proto int DSO_flags(DSO * dso);

c_proto char * DSO_convert_filename(DSO * dso, const char * filename);

c_typedef struct {
  _Atomic(int) val;
} CRYPTO_REF_COUNT;

c_struct dso_st {
  DSO_METHOD * meth;
  struct stack_st_void * meth_data;
  CRYPTO_REF_COUNT references;
  int flags;
  CRYPTO_EX_DATA ex_data;
  DSO_NAME_CONVERTER_FUNC name_converter;
  DSO_MERGER_FUNC merger;
  char * filename;
  char * loaded_filename;
};

c_struct dso_meth_st {
  const char * name;
  int (*dso_load)(DSO *);
  int (*dso_unload)(DSO *);
  DSO_FUNC_TYPE (*dso_bind_func)(DSO *, const char *);
  long (*dso_ctrl)(DSO *, int, long, void *);
  DSO_NAME_CONVERTER_FUNC dso_name_converter;
  DSO_MERGER_FUNC dso_merger;
  int (*init)(DSO *);
  int (*finish)(DSO *);
  int (*pathbyaddr)(void *, char *, int);
  void * (*globallookup)(const char *);
};

c_pp "extern void * dlopen(const char *, int) __attribute__((nothrow));"
c_proto extern void * dlopen(const char * __file, int __mode);

c_pp "extern int dlclose(void *) __attribute__((nothrow, nonnull(1)));"
c_proto extern int dlclose(void * __handle);

c_pp "extern void * dlsym(void *restrict, const char *restrict) __attribute__((nothrow, nonnull(2)));"
c_proto extern void * dlsym(void * __handle, const char * __name);

c_pp "extern char * dlerror(void) __attribute__((nothrow));"
c_proto extern char * dlerror(void);

c_typedef struct {
  const char * dli_fname;
  void * dli_fbase;
  const char * dli_sname;
  void * dli_saddr;
} Dl_info;

c_pp "extern int dladdr(const void *, Dl_info *) __attribute__((nothrow, nonnull(2)));"
c_proto extern int dladdr(const void * __address, Dl_info * __info);

c_proto static int dlfcn_load(DSO * dso);

c_proto static int dlfcn_unload(DSO * dso);

c_proto static DSO_FUNC_TYPE dlfcn_bind_func(DSO * dso, const char * symname);

c_proto static char * dlfcn_name_converter(DSO * dso, const char * filename);

c_proto static char * dlfcn_merger(DSO * dso, const char * filespec1, const char * filespec2);

c_proto static int dlfcn_pathbyaddr(void * addr, char * path, int sz);

c_proto static void * dlfcn_globallookup(const char * name);

c_global static DSO_METHOD dso_meth_dlfcn = {
  "OpenSSL 'dlfcn' shared library method", dlfcn_load, dlfcn_unload, dlfcn_bind_func, ((void *)0), dlfcn_name_converter, dlfcn_merger, ((void *)0),
  ((void *)0), dlfcn_pathbyaddr, dlfcn_globallookup
};

c_fn DSO_METHOD * DSO_METHOD_openssl(void) {
  return &dso_meth_dlfcn;
}

c_fn static int dlfcn_load(DSO * dso) {
  void * ptr = ((void *)0);
  char * filename = DSO_convert_filename(dso, ((void *)0));
  int flags = 2;
  int saveerrno = (*__errno_location());
  if (filename == ((void *)0)) {
    (ERR_new(), ERR_set_debug("crypto/dso/dso_dlfcn.c", 107, __func__), ERR_set_error)((37), (111), ((void *)0));
    goto err;
  }
  if (dso->flags & 32)
    flags |= 256;
  ptr = dlopen(filename, flags);
  if (ptr == ((void *)0)) {
    (ERR_new(), ERR_set_debug("crypto/dso/dso_dlfcn.c", 120, __func__), ERR_set_error)(37, 103, "filename(%s): %s", filename, dlerror());
    goto err;
  }
  (*__errno_location()) = (saveerrno);
  if (!OPENSSL_sk_push(ossl_check_void_sk_type(dso->meth_data), ossl_check_void_type((char *)ptr))) {
    (ERR_new(), ERR_set_debug("crypto/dso/dso_dlfcn.c", 130, __func__), ERR_set_error)((37), (105), ((void *)0));
    goto err;
  }
  dso->loaded_filename = filename;
  return 1;
  err:
  CRYPTO_free(filename, "crypto/dso/dso_dlfcn.c", 138);
  if (ptr != ((void *)0))
    dlclose(ptr);
  return 0;
}

c_fn static int dlfcn_unload(DSO * dso) {
  void * ptr;
  if (dso == ((void *)0)) {
    (ERR_new(), ERR_set_debug("crypto/dso/dso_dlfcn.c", 148, __func__), ERR_set_error)((37), ((258 | ((1 << 18L) | (2 << 18L)))), ((void *)0));
    return 0;
  }
  if (OPENSSL_sk_num(ossl_check_const_void_sk_type(dso->meth_data)) < 1)
    return 1;
  ptr = ((void *)OPENSSL_sk_pop(ossl_check_void_sk_type(dso->meth_data)));
  if (ptr == ((void *)0)) {
    (ERR_new(), ERR_set_debug("crypto/dso/dso_dlfcn.c", 155, __func__), ERR_set_error)((37), (104), ((void *)0));
    OPENSSL_sk_push(ossl_check_void_sk_type(dso->meth_data), ossl_check_void_type(ptr));
    return 0;
  }
  dlclose(ptr);
  return 1;
}

c_union c2lean_anon_1 {
  DSO_FUNC_TYPE sym;
  void * dlret;
};

c_fn static DSO_FUNC_TYPE dlfcn_bind_func(DSO * dso, const char * symname) {
  void * ptr;
  union c2lean_anon_1 u;
  if ((dso == ((void *)0)) || (symname == ((void *)0))) {
    (ERR_new(), ERR_set_debug("crypto/dso/dso_dlfcn.c", 176, __func__), ERR_set_error)((37), ((258 | ((1 << 18L) | (2 << 18L)))), ((void *)0));
    return ((void *)0);
  }
  if (OPENSSL_sk_num(ossl_check_const_void_sk_type(dso->meth_data)) < 1) {
    (ERR_new(), ERR_set_debug("crypto/dso/dso_dlfcn.c", 180, __func__), ERR_set_error)((37), (105), ((void *)0));
    return ((void *)0);
  }
  ptr = ((void *)OPENSSL_sk_value(ossl_check_const_void_sk_type(dso->meth_data), (OPENSSL_sk_num(ossl_check_const_void_sk_type(dso->meth_data)) - 1)));
  if (ptr == ((void *)0)) {
    (ERR_new(), ERR_set_debug("crypto/dso/dso_dlfcn.c", 185, __func__), ERR_set_error)((37), (104), ((void *)0));
    return ((void *)0);
  }
  u.dlret = dlsym(ptr, symname);
  if (u.dlret == ((void *)0)) {
    (ERR_new(), ERR_set_debug("crypto/dso/dso_dlfcn.c", 190, __func__), ERR_set_error)(37, 106, "symname(%s): %s", symname, dlerror());
    return ((void *)0);
  }
  return u.sym;
}

c_fn static char * dlfcn_merger(DSO * dso, const char * filespec1, const char * filespec2) {
  char * merged;
  if (!filespec1 && !filespec2) {
    (ERR_new(), ERR_set_debug("crypto/dso/dso_dlfcn.c", 203, __func__), ERR_set_error)((37), ((258 | ((1 << 18L) | (2 << 18L)))), ((void *)0));
    return ((void *)0);
  }
  if (!filespec2 || (filespec1 != ((void *)0) && filespec1[0] == '/')) {
    merged = CRYPTO_strdup(filespec1, "crypto/dso/dso_dlfcn.c", 211);
    if (merged == ((void *)0))
      return ((void *)0);
  } else
    if (!filespec1) {
      merged = CRYPTO_strdup(filespec2, "crypto/dso/dso_dlfcn.c", 219);
      if (merged == ((void *)0))
        return ((void *)0);
    } else {
      size_t spec2len = strlen(filespec2);
      const char * fmt = (spec2len > 0 && filespec2[spec2len - 1] == '/') ? "%s%s" : "%s/%s";
      if (ossl_asprintf(&merged, fmt, filespec2, filespec1) < 0)
        return ((void *)0);
    }
  return merged;
}

c_fn static char * dlfcn_name_converter(DSO * dso, const char * filename) {
  char * translated = ((void *)0);
  if ((const char *)(strchr(filename, '/')) != ((void *)0)) {
    translated = CRYPTO_strdup(filename, "crypto/dso/dso_dlfcn.c", 247);
  } else {
    const char * fmt = (DSO_flags(dso) & 2) ? "%s.so" : "lib%s.so";
    (void)ossl_asprintf(&translated, fmt, filename);
  }
  if (translated == ((void *)0))
    (ERR_new(), ERR_set_debug("crypto/dso/dso_dlfcn.c", 256, __func__), ERR_set_error)((37), (109), ((void *)0));
  return translated;
}

c_union c2lean_anon_2 {
  int (*f)(void *, char *, int);
  void * p;
};

c_fn static int dlfcn_pathbyaddr(void * addr, char * path, int sz) {
  Dl_info dli;
  int len;
  if (addr == ((void *)0)) {
    union c2lean_anon_2 t = { .f = dlfcn_pathbyaddr };
    addr = t.p;
  }
  if (dladdr(addr, &dli)) {
    len = (int)strlen(dli.dli_fname);
    if (sz <= 0) {
      return len + 1;
    }
    if (len >= sz)
      len = sz - 1;
    memcpy(path, dli.dli_fname, len);
    path[len++] = 0;
    return len;
  }
  ERR_add_error_data(2, "dlfcn_pathbyaddr(): ", dlerror());
  return -1;
}

c_fn static void * dlfcn_globallookup(const char * name) {
  void * ret = ((void *)0);
  void * handle = dlopen(((void *)0), 1);
  if (handle) {
    ret = dlsym(handle, name);
    dlclose(handle);
  }
  return ret;
}

c_tu_end sourceTU

end OpenSSL.CryptoDso.DsoDlfcn
