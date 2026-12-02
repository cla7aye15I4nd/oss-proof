import C99.DSL

set_option maxRecDepth 2000000
set_option maxHeartbeats 0

namespace Krb5.UtilSupport.Plugins

open C99

c_tu_begin sourceTU "src/util/support/plugins.c"


c_pp "extern void __assert_fail(const char *, const char *, unsigned int, const char *) __attribute__((nothrow, cold, noreturn));"
c_proto extern void __assert_fail(const char * __assertion, const char * __file, unsigned int __line, const char * __function);

c_proto extern _Bool __assert_single_arg(_Bool arg0);

c_typedef unsigned long size_t;

c_pp "extern void * memcpy(void *restrict, const void *restrict, size_t) __attribute__((nothrow, nonnull(1, 2)));"
c_proto extern void * memcpy(void * __dest, const void * __src, size_t __n);

c_pp "extern int strcmp(const char *, const char *) __attribute__((nothrow, pure, nonnull(1, 2)));"
c_proto extern int strcmp(const char * __s1, const char * __s2);

c_pp "extern char * strerror(int) __attribute__((nothrow));"
c_proto extern char * strerror(int __errnum);

c_typedef unsigned short __uint16_t;

c_typedef unsigned int __uint32_t;

c_typedef unsigned long __uint64_t;

c_typedef long __off_t;

c_typedef long __off64_t;

c_typedef __uint16_t uint16_t;

c_typedef __uint32_t uint32_t;

c_typedef __uint64_t uint64_t;

c_fn static inline __uint16_t __bswap_16(__uint16_t __bsx) {
  return ((__uint16_t)((((__bsx) >> 8) & 255) | (((__bsx) & 255) << 8)));
}

c_fn static inline __uint32_t __bswap_32(__uint32_t __bsx) {
  return ((((__bsx) & 4278190080U) >> 24) | (((__bsx) & 16711680U) >> 8) | (((__bsx) & 65280U) << 8) | (((__bsx) & 255U) << 24));
}

c_fn static inline __uint64_t __bswap_64(__uint64_t __bsx) {
  return ((((__bsx) & 18374686479671623680ULL) >> 56) | (((__bsx) & 71776119061217280ULL) >> 40) | (((__bsx) & 280375465082880ULL) >> 24) | (((__bsx) & 1095216660480ULL) >> 8) | (((__bsx) & 4278190080ULL) << 8) | (((__bsx) & 16711680ULL) << 24) | (((__bsx) & 65280ULL) << 40) | (((__bsx) & 255ULL) << 56));
}

c_struct __pthread_internal_list {
  struct __pthread_internal_list * __prev;
  struct __pthread_internal_list * __next;
};

c_typedef struct __pthread_internal_list __pthread_list_t;

c_struct __pthread_mutex_s {
  int __lock;
  unsigned int __count;
  int __owner;
  unsigned int __nusers;
  int __kind;
  short __spins;
  short __unused;
  __pthread_list_t __list;
};

c_typedef union {
  struct __pthread_mutex_s __data;
  char __size[40];
  long __align;
} pthread_mutex_t;

c_pp "extern void * calloc(size_t, size_t) __attribute__((nothrow, malloc));"
c_proto extern void * calloc(size_t __nmemb, size_t __size);

c_pp "extern void * realloc(void *, size_t) __attribute__((nothrow));"
c_proto extern void * realloc(void * __ptr, size_t __size);

c_pp "extern void free(void *) __attribute__((nothrow));"
c_proto extern void free(void * __ptr);

c_fwd struct _IO_FILE;

c_fwd struct _IO_FILE;

c_typedef struct _IO_FILE FILE;

c_fwd struct _IO_FILE;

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

c_global extern FILE * stderr;

c_pp "extern int fprintf(FILE *restrict, const char *restrict, ...) __attribute__((nonnull(1)));"
c_proto extern int fprintf(FILE * __stream, const char * __format, ...);

c_pp "extern int asprintf(char **restrict, const char *restrict, ...) __attribute__((nothrow));"
c_proto extern int asprintf(char * * __ptr, const char * __fmt, ...);

c_typedef char k5_os_nothread_mutex;

c_fn static inline int k5_os_nothread_mutex_finish_init(k5_os_nothread_mutex * m) {
  return 0;
}

c_fn static inline int k5_os_nothread_mutex_init(k5_os_nothread_mutex * m) {
  return 0;
}

c_fn static inline int k5_os_nothread_mutex_destroy(k5_os_nothread_mutex * m) {
  return 0;
}

c_fn static inline int k5_os_nothread_mutex_lock(k5_os_nothread_mutex * m) {
  return 0;
}

c_fn static inline int k5_os_nothread_mutex_unlock(k5_os_nothread_mutex * m) {
  return 0;
}

c_typedef pthread_mutex_t k5_os_mutex;

c_proto int k5_os_mutex_init(k5_os_mutex * m);

c_proto int k5_os_mutex_lock(k5_os_mutex * m);

c_proto int k5_os_mutex_unlock(k5_os_mutex * m);

c_typedef k5_os_mutex k5_mutex_t;

c_fn static inline int k5_mutex_init(k5_mutex_t * m) {
  return k5_os_mutex_init(m);
}

c_fn static inline int k5_mutex_finish_init(k5_mutex_t * m) {
  return (0);
}

c_fn static inline void k5_mutex_lock(k5_mutex_t * m) {
  int r = k5_os_mutex_lock(m);
  if (r != 0) {
    fprintf(stderr, "k5_mutex_lock: Received error %d (%s)\x0a", r, strerror(r));
  }
  ((void)(sizeof((__assert_single_arg(r == 0)))), __c_stmt_expr({ if (r == 0) { } else __assert_fail("r == 0", "../../include/k5-thread.h", 376, __PRETTY_FUNCTION__); }));
}

c_fn static inline void k5_mutex_unlock(k5_mutex_t * m) {
  int r = k5_os_mutex_unlock(m);
  if (r != 0) {
    fprintf(stderr, "k5_mutex_unlock: Received error %d (%s)\x0a", r, strerror(r));
  }
  ((void)(sizeof((__assert_single_arg(r == 0)))), __c_stmt_expr({ if (r == 0) { } else __assert_fail("r == 0", "../../include/k5-thread.h", 388, __PRETTY_FUNCTION__); }));
}

c_struct c2lean_cast_1 {
  uint16_t i;
} c_packed;

c_fn static inline void store_16_be(unsigned int val, void * vp) {
  unsigned char * p = (unsigned char *)vp;
  (((struct c2lean_cast_1 *)(p))->i = (__bswap_16(val)));
}

c_struct c2lean_cast_2 {
  uint32_t i;
} c_packed;

c_fn static inline void store_32_be(unsigned int val, void * vp) {
  unsigned char * p = (unsigned char *)vp;
  (((struct c2lean_cast_2 *)(p))->i = (__bswap_32(val)));
}

c_struct c2lean_cast_3 {
  uint64_t i;
} c_packed;

c_fn static inline void store_64_be(uint64_t val, void * vp) {
  unsigned char * p = (unsigned char *)vp;
  (((struct c2lean_cast_3 *)(p))->i = (__bswap_64(val)));
}

c_fn static inline unsigned short load_16_be(const void * cvp) {
  const unsigned char * p = (const unsigned char *)cvp;
  return __bswap_16((((const struct c2lean_cast_1 *)(p))->i));
}

c_fn static inline unsigned int load_32_be(const void * cvp) {
  const unsigned char * p = (const unsigned char *)cvp;
  return __bswap_32((((const struct c2lean_cast_2 *)(p))->i));
}

c_fn static inline uint64_t load_64_be(const void * cvp) {
  const unsigned char * p = (const unsigned char *)cvp;
  return __bswap_64((((const struct c2lean_cast_3 *)(p))->i));
}

c_fn static inline void store_16_le(unsigned int val, void * vp) {
  unsigned char * p = (unsigned char *)vp;
  (((struct c2lean_cast_1 *)(p))->i = (val));
}

c_fn static inline void store_32_le(unsigned int val, void * vp) {
  unsigned char * p = (unsigned char *)vp;
  (((struct c2lean_cast_2 *)(p))->i = (val));
}

c_fn static inline void store_64_le(uint64_t val, void * vp) {
  unsigned char * p = (unsigned char *)vp;
  (((struct c2lean_cast_3 *)(p))->i = (val));
}

c_fn static inline unsigned short load_16_le(const void * cvp) {
  const unsigned char * p = (const unsigned char *)cvp;
  return (((const struct c2lean_cast_1 *)(p))->i);
}

c_fn static inline unsigned int load_32_le(const void * cvp) {
  const unsigned char * p = (const unsigned char *)cvp;
  return (((const struct c2lean_cast_2 *)(p))->i);
}

c_fn static inline uint64_t load_64_le(const void * cvp) {
  const unsigned char * p = (const unsigned char *)cvp;
  return (((const struct c2lean_cast_3 *)(p))->i);
}

c_fn static inline void store_16_n(unsigned int val, void * vp) {
  uint16_t n = val;
  memcpy(vp, &n, 2);
}

c_fn static inline void store_32_n(unsigned int val, void * vp) {
  uint32_t n = val;
  memcpy(vp, &n, 4);
}

c_fn static inline void store_64_n(uint64_t val, void * vp) {
  uint64_t n = val;
  memcpy(vp, &n, 8);
}

c_fn static inline unsigned short load_16_n(const void * p) {
  uint16_t n;
  memcpy(&n, p, 2);
  return n;
}

c_fn static inline unsigned int load_32_n(const void * p) {
  uint32_t n;
  memcpy(&n, p, 4);
  return n;
}

c_fn static inline uint64_t load_64_n(const void * p) {
  uint64_t n;
  memcpy(&n, p, 8);
  return n;
}

c_fn static inline uint64_t k5_htonll(uint64_t val) {
  return __bswap_64(val);
}

c_fn static inline uint64_t k5_ntohll(uint64_t val) {
  return k5_htonll(val);
}

c_proto long k5_path_join(const char * path1, const char * path2, char * * path_out);

c_pp "extern char * dcgettext(const char *, const char *, int) __attribute__((nothrow));"
c_proto extern char * dcgettext(const char * __domainname, const char * __msgid, int __category);

c_proto int k5_dir_filenames(const char * dirname, char * * * fnames_out);

c_proto void k5_free_filenames(char * * fnames);

c_struct errinfo {
  long code;
  char * msg;
};

c_proto void k5_set_error(struct errinfo * ep, long code, const char * fmt, ...);

c_fwd struct plugin_file_handle;

c_struct plugin_dir_handle {
  struct plugin_file_handle * * files;
};

c_proto long krb5int_open_plugin(const char * arg0, struct plugin_file_handle * * arg1, struct errinfo * arg2);

c_proto void krb5int_close_plugin(struct plugin_file_handle * arg0);

c_proto long krb5int_get_plugin_data(struct plugin_file_handle * arg0, const char * arg1, void * * arg2, struct errinfo * arg3);

c_typedef void (*c2lean_fp_1)(void);

c_proto long krb5int_get_plugin_func(struct plugin_file_handle * arg0, const char * arg1, c2lean_fp_1 *arg2, struct errinfo * arg3);

c_proto long krb5int_open_plugin_dirs(const char *const * arg0, const char *const * arg1, struct plugin_dir_handle * arg2, struct errinfo * arg3);

c_proto void krb5int_close_plugin_dirs(struct plugin_dir_handle * arg0);

c_proto long krb5int_get_plugin_dir_data(struct plugin_dir_handle * arg0, const char * arg1, void * * * arg2, struct errinfo * arg3);

c_proto void krb5int_free_plugin_dir_data(void * * arg0);

c_proto long krb5int_get_plugin_dir_func(struct plugin_dir_handle * arg0, const char * arg1, c2lean_fp_1 **arg2, struct errinfo * arg3);

c_proto void krb5int_free_plugin_dir_func(c2lean_fp_1 *arg0);

c_pp "extern void * dlopen(const char *, int) __attribute__((nothrow));"
c_proto extern void * dlopen(const char * __file, int __mode);

c_pp "extern int dlclose(void *) __attribute__((nothrow, nonnull(1)));"
c_proto extern int dlclose(void * __handle);

c_pp "extern void * dlsym(void *restrict, const char *restrict) __attribute__((nothrow, nonnull(2)));"
c_proto extern void * dlsym(void * __handle, const char * __name);

c_pp "extern char * dlerror(void) __attribute__((nothrow));"
c_proto extern char * dlerror(void);

c_fn static void Tprintf(const char * fmt, ...) {
}

c_struct plugin_file_handle {
  void * dlhandle;
};

c_fn static long open_plugin_dlfcn(struct plugin_file_handle * h, const char * filename, struct errinfo * ep) {
  const char * e;
  h->dlhandle = dlopen(filename, (2 | 0 | 0 | 4096));
  if (h->dlhandle == ((void *)0)) {
    e = dlerror();
    if (e == ((void *)0))
      e = dcgettext("mit-krb5", "unknown failure", 5);
    Tprintf("dlopen(%s): %s\x0a", filename, e);
    k5_set_error(ep, 2, dcgettext("mit-krb5", "unable to load plugin [%s]: %s", 5), filename, e);
    return 2;
  }
  return 0;
}

c_fn static long get_sym_dlfcn(struct plugin_file_handle * h, const char * csymname, void * * sym_out, struct errinfo * ep) {
  const char * e;
  if (h->dlhandle == ((void *)0))
    return 2;
  *sym_out = dlsym(h->dlhandle, csymname);
  if (*sym_out == ((void *)0)) {
    e = dlerror();
    if (e == ((void *)0))
      e = dcgettext("mit-krb5", "unknown failure", 5);
    Tprintf("dlsym(%s): %s\x0a", csymname, e);
    k5_set_error(ep, 2, "%s", e);
    return 2;
  }
  return 0;
}

c_fn static void close_plugin_dlfcn(struct plugin_file_handle * h) {
  if (h->dlhandle != ((void *)0))
    dlclose(h->dlhandle);
}

c_fn long krb5int_open_plugin(const char * filename, struct plugin_file_handle * * handle_out, struct errinfo * ep) {
  long ret;
  struct plugin_file_handle * h;
  *handle_out = ((void *)0);
  h = calloc(1, (sizeof((*h))));
  if (h == ((void *)0))
    return 12;
  ret = open_plugin_dlfcn(h, filename, ep);
  if (ret) {
    free(h);
    return ret;
  }
  *handle_out = h;
  return 0;
}

c_fn long krb5int_get_plugin_data(struct plugin_file_handle * h, const char * csymname, void * * sym_out, struct errinfo * ep) {
  return get_sym_dlfcn(h, csymname, sym_out, ep);
}

c_fn long krb5int_get_plugin_func(struct plugin_file_handle * h, const char * csymname, c2lean_fp_1 *sym_out, struct errinfo * ep) {
  void * dptr = ((void *)0);
  long ret = get_sym_dlfcn(h, csymname, &dptr, ep);
  if (!ret)
    *sym_out = (void (*)(void))dptr;
  return ret;
}

c_fn void krb5int_close_plugin(struct plugin_file_handle * h) {
  close_plugin_dlfcn(h);
  free(h);
}

c_fn static long krb5int_plugin_file_handle_array_init(struct plugin_file_handle * * * harray) {
  long err = 0;
  *harray = calloc(1, (sizeof((**harray))));
  if (*harray == ((void *)0)) {
    err = 12;
  }
  return err;
}

c_fn static long krb5int_plugin_file_handle_array_add(struct plugin_file_handle * * * harray, size_t * count, struct plugin_file_handle * p) {
  long err = 0;
  struct plugin_file_handle * * newharray = ((void *)0);
  size_t newcount = *count + 1;
  newharray = realloc(*harray, ((newcount + 1) * (sizeof((**harray)))));
  if (newharray == ((void *)0)) {
    err = 12;
  } else {
    newharray[newcount - 1] = p;
    newharray[newcount] = ((void *)0);
    *count = newcount;
    *harray = newharray;
  }
  return err;
}

c_fn static void krb5int_plugin_file_handle_array_free(struct plugin_file_handle * * harray) {
  size_t i;
  if (harray != ((void *)0)) {
    for (i = 0; harray[i] != ((void *)0); i++) {
      krb5int_close_plugin(harray[i]);
    }
    free(harray);
  }
}

c_fn static void krb5int_free_plugin_filenames(char * * filenames) {
  size_t i;
  if (filenames != ((void *)0)) {
    for (i = 0; filenames[i] != ((void *)0); i++) {
      free(filenames[i]);
    }
    free(filenames);
  }
}

c_fn static long krb5int_get_plugin_filenames(const char *const * filebases, char * * * filenames) {
  long err = 0;
  static const char *const fileexts[3] = { "", ".so", ((void *)0) };
  char * * tempnames = ((void *)0);
  size_t bases_count = 0;
  size_t exts_count = 0;
  size_t i;
  if (!filebases) {
    err = 22;
  }
  if (!filenames) {
    err = 22;
  }
  if (!err) {
    for (i = 0; filebases[i]; i++) {
      bases_count++;
    }
    for (i = 0; fileexts[i]; i++) {
      exts_count++;
    }
    tempnames = calloc((bases_count * exts_count) + 1, (sizeof(char *)));
    if (!tempnames) {
      err = 12;
    }
  }
  if (!err) {
    size_t j;
    for (i = 0; !err && filebases[i]; i++) {
      for (j = 0; !err && fileexts[j]; j++) {
        if (asprintf(&tempnames[(i * exts_count) + j], "%s%s", filebases[i], fileexts[j]) < 0) {
          tempnames[(i * exts_count) + j] = ((void *)0);
          err = 12;
        }
      }
    }
    tempnames[bases_count * exts_count] = ((void *)0);
  }
  if (!err) {
    *filenames = tempnames;
    tempnames = ((void *)0);
  }
  krb5int_free_plugin_filenames(tempnames);
  return err;
}

c_fn long krb5int_open_plugin_dirs(const char *const * dirnames, const char *const * filebases, struct plugin_dir_handle * dirhandle, struct errinfo * ep) {
  long err = 0;
  struct plugin_file_handle * * h = ((void *)0);
  size_t count = 0;
  char * * filenames = ((void *)0);
  size_t i;
  if (!err) {
    err = krb5int_plugin_file_handle_array_init(&h);
  }
  if (!err && (filebases != ((void *)0))) {
    err = krb5int_get_plugin_filenames(filebases, &filenames);
  }
  for (i = 0; !err && dirnames[i] != ((void *)0); i++) {
    if (filenames != ((void *)0)) {
      size_t j;
      for (j = 0; !err && filenames[j] != ((void *)0); j++) {
        struct plugin_file_handle * handle = ((void *)0);
        char * filepath = ((void *)0);
        if (!err)
          err = k5_path_join(dirnames[i], filenames[j], &filepath);
        if (!err && krb5int_open_plugin(filepath, &handle, ep) == 0) {
          err = krb5int_plugin_file_handle_array_add(&h, &count, handle);
          if (!err)
            handle = ((void *)0);
        }
        free(filepath);
        if (handle != ((void *)0)) {
          krb5int_close_plugin(handle);
        }
      }
    } else {
      char * * fnames = ((void *)0);
      size_t j;
      err = k5_dir_filenames(dirnames[i], &fnames);
      for (j = 0; !err && fnames[j] != ((void *)0); j++) {
        char * filepath = ((void *)0);
        struct plugin_file_handle * handle = ((void *)0);
        if (strcmp(fnames[j], ".") == 0 || strcmp(fnames[j], "..") == 0)
          continue;
        err = k5_path_join(dirnames[i], fnames[j], &filepath);
        if (!err && krb5int_open_plugin(filepath, &handle, ep) == 0) {
          err = krb5int_plugin_file_handle_array_add(&h, &count, handle);
          if (!err)
            handle = ((void *)0);
        }
        free(filepath);
        if (handle != ((void *)0))
          krb5int_close_plugin(handle);
      }
      k5_free_filenames(fnames);
    }
  }
  if (err == 2) {
    err = 0;
  }
  if (!err) {
    dirhandle->files = h;
    h = ((void *)0);
  }
  if (filenames != ((void *)0)) {
    krb5int_free_plugin_filenames(filenames);
  }
  if (h != ((void *)0)) {
    krb5int_plugin_file_handle_array_free(h);
  }
  return err;
}

c_fn void krb5int_close_plugin_dirs(struct plugin_dir_handle * dirhandle) {
  size_t i;
  if (dirhandle->files != ((void *)0)) {
    for (i = 0; dirhandle->files[i] != ((void *)0); i++) {
      krb5int_close_plugin(dirhandle->files[i]);
    }
    free(dirhandle->files);
    dirhandle->files = ((void *)0);
  }
}

c_fn void krb5int_free_plugin_dir_data(void * * ptrs) {
  free(ptrs);
}

c_fn long krb5int_get_plugin_dir_data(struct plugin_dir_handle * dirhandle, const char * symname, void * * * ptrs, struct errinfo * ep) {
  long err = 0;
  void * * p = ((void *)0);
  size_t count = 0;
  Tprintf("get_plugin_data_sym(%s)\x0a", symname);
  if (!err) {
    p = calloc(1, (sizeof((*p))));
    if (p == ((void *)0)) {
      err = 12;
    }
  }
  if (!err && (dirhandle != ((void *)0)) && (dirhandle->files != ((void *)0))) {
    size_t i = 0;
    for (i = 0; !err && (dirhandle->files[i] != ((void *)0)); i++) {
      void * sym = ((void *)0);
      if (krb5int_get_plugin_data(dirhandle->files[i], symname, &sym, ep) == 0) {
        void * * newp = ((void *)0);
        count++;
        newp = realloc(p, ((count + 1) * (sizeof((*p)))));
        if (newp == ((void *)0)) {
          err = 12;
        } else {
          p = newp;
          p[count - 1] = sym;
          p[count] = ((void *)0);
        }
      }
    }
  }
  if (!err) {
    *ptrs = p;
    p = ((void *)0);
  }
  free(p);
  return err;
}

c_fn void krb5int_free_plugin_dir_func(c2lean_fp_1 *ptrs) {
  free(ptrs);
}

c_fn long krb5int_get_plugin_dir_func(struct plugin_dir_handle * dirhandle, const char * symname, c2lean_fp_1 **ptrs, struct errinfo * ep) {
  long err = 0;
  c2lean_fp_1 *p = ((void *)0);
  size_t count = 0;
  Tprintf("get_plugin_data_sym(%s)\x0a", symname);
  if (!err) {
    p = calloc(1, (sizeof((*p))));
    if (p == ((void *)0)) {
      err = 12;
    }
  }
  if (!err && (dirhandle != ((void *)0)) && (dirhandle->files != ((void *)0))) {
    size_t i = 0;
    for (i = 0; !err && (dirhandle->files[i] != ((void *)0)); i++) {
      void (*sym)(void) = ((void *)0);
      if (krb5int_get_plugin_func(dirhandle->files[i], symname, &sym, ep) == 0) {
        c2lean_fp_1 *newp = ((void *)0);
        count++;
        newp = realloc(p, ((count + 1) * (sizeof((*p)))));
        if (newp == ((void *)0)) {
          err = 12;
        } else {
          p = newp;
          p[count - 1] = sym;
          p[count] = ((void *)0);
        }
      }
    }
  }
  if (!err) {
    *ptrs = p;
    p = ((void *)0);
  }
  free(p);
  return err;
}

c_tu_end sourceTU

end Krb5.UtilSupport.Plugins
