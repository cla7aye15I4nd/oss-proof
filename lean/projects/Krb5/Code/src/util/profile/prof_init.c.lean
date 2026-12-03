import C99.DSL

set_option maxRecDepth 2000000
set_option maxHeartbeats 0

namespace Krb5.UtilProfile.ProfInit

open C99

c_tu_begin sourceTU "src/util/profile/prof_init.c"


c_pp "extern void __assert_fail(const char *, const char *, unsigned int, const char *) __attribute__((nothrow, cold, noreturn));"
c_proto extern void __assert_fail(const char * __assertion, const char * __file, unsigned int __line, const char * __function);

c_proto extern _Bool __assert_single_arg(_Bool arg0);

c_typedef unsigned long size_t;

c_pp "extern void * memcpy(void *restrict, const void *restrict, size_t) __attribute__((nothrow, nonnull(1, 2)));"
c_proto extern void * memcpy(void * __dest, const void * __src, size_t __n);

c_pp "extern void * memset(void *, int, size_t) __attribute__((nothrow, nonnull(1)));"
c_proto extern void * memset(void * __s, int __c, size_t __n);

c_pp "extern char * strncpy(char *restrict, const char *restrict, size_t) __attribute__((nothrow, nonnull(1, 2)));"
c_proto extern char * strncpy(char * __dest, const char * __src, size_t __n);

c_pp "extern char * strdup(const char *) __attribute__((nothrow, malloc, nonnull(1)));"
c_proto extern char * strdup(const char * __s);

c_pp "extern char * strchr(const char *, int) __attribute__((nothrow, pure, nonnull(1)));"
c_proto extern char * strchr(const char * __s, int __c);

c_pp "extern unsigned long strlen(const char *) __attribute__((nothrow, pure, nonnull(1)));"
c_proto extern unsigned long strlen(const char * __s);

c_pp "extern char * strerror(int) __attribute__((nothrow));"
c_proto extern char * strerror(int __errnum);

c_typedef unsigned short __uint16_t;

c_typedef int __int32_t;

c_typedef unsigned int __uint32_t;

c_typedef unsigned long __uint64_t;

c_typedef long __off_t;

c_typedef long __off64_t;

c_typedef long __time_t;

c_typedef __int32_t int32_t;

c_typedef __uint16_t uint16_t;

c_typedef __uint32_t uint32_t;

c_typedef __uint64_t uint64_t;

c_typedef __time_t time_t;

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

c_pp "extern void * malloc(size_t) __attribute__((nothrow, malloc));"
c_proto extern void * malloc(size_t __size);

c_pp "extern void * calloc(size_t, size_t) __attribute__((nothrow, malloc));"
c_proto extern void * calloc(size_t __nmemb, size_t __size);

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

c_proto int k5_os_mutex_destroy(k5_os_mutex * m);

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

c_struct errinfo {
  long code;
  char * msg;
};

c_proto void k5_clear_error(struct errinfo * ep);

c_fwd struct plugin_file_handle;

c_proto long krb5int_open_plugin(const char * arg0, struct plugin_file_handle * * arg1, struct errinfo * arg2);

c_proto void krb5int_close_plugin(struct plugin_file_handle * arg0);

c_typedef void (*c2lean_fp_1)(void);

c_proto long krb5int_get_plugin_func(struct plugin_file_handle * arg0, const char * arg1, c2lean_fp_1 *arg2, struct errinfo * arg3);

c_typedef long errcode_t;

c_fwd struct _profile_t;

c_typedef struct _profile_t * profile_t;

c_typedef char * profile_filespec_t;

c_typedef const char * const_profile_filespec_t;

c_typedef const char * const_profile_filespec_list_t;

c_proto long profile_init(const_profile_filespec_t * files, profile_t * ret_profile);

c_proto long profile_init_flags(const_profile_filespec_t * files, int flags, profile_t * ret_profile);

c_proto long profile_init_path(const_profile_filespec_list_t filelist, profile_t * ret_profile);

c_proto long profile_copy(profile_t arg0, profile_t * arg1);

c_proto long profile_flush(profile_t profile);

c_proto long profile_flush_to_file(profile_t profile, const_profile_filespec_t outfile);

c_proto long profile_flush_to_buffer(profile_t profile, char * * bufp);

c_proto void profile_free_buffer(profile_t profile, char * buf);

c_proto long profile_is_writable(profile_t profile, int * writable);

c_proto long profile_is_modified(profile_t profile, int * modified);

c_proto void profile_abandon(profile_t profile);

c_proto void profile_release(profile_t profile);

c_typedef long (*profile_get_values_fn)(void *, const char *const *, char * * *);

c_typedef void (*profile_free_values_fn)(void *, char * *);

c_typedef void (*profile_cleanup_fn)(void *);

c_typedef long (*profile_copy_fn)(void *, void * *);

c_typedef long (*profile_iterator_create_fn)(void *, const char *const *, int, void * *);

c_typedef long (*profile_iterator_fn)(void *, void *, char * *, char * *);

c_typedef void (*profile_iterator_free_fn)(void *, void *);

c_typedef void (*profile_free_string_fn)(void *, char *);

c_typedef long (*profile_writable_fn)(void *, int *);

c_typedef long (*profile_modified_fn)(void *, int *);

c_typedef long (*profile_update_relation_fn)(void *, const char * *, const char *, const char *);

c_typedef long (*profile_rename_section_fn)(void *, const char * *, const char *);

c_typedef long (*profile_add_relation_fn)(void *, const char * *, const char *);

c_typedef long (*profile_flush_fn)(void *);

c_struct profile_vtable {
  int minor_ver;
  profile_get_values_fn get_values;
  profile_free_values_fn free_values;
  profile_cleanup_fn cleanup;
  profile_copy_fn copy;
  profile_iterator_create_fn iterator_create;
  profile_iterator_fn iterator;
  profile_iterator_free_fn iterator_free;
  profile_free_string_fn free_string;
  profile_writable_fn writable;
  profile_modified_fn modified;
  profile_update_relation_fn update_relation;
  profile_rename_section_fn rename_section;
  profile_add_relation_fn add_relation;
  profile_flush_fn flush;
};

c_proto long profile_init_vtable(struct profile_vtable * vtable, void * cbdata, profile_t * ret_profile);

c_typedef long (*profile_module_init_fn)(const char *, struct profile_vtable *, void * *);

c_typedef long prf_magic_t;

c_fwd struct profile_node;

c_struct _prf_data_t {
  prf_magic_t magic;
  k5_mutex_t lock;
  struct profile_node * root;
  time_t last_stat;
  time_t timestamp;
  unsigned long frac_ts;
  int flags;
  int upd_serial;
  size_t fslen;
  union {
    double d;
    void * p;
    uint64_t ll;
    k5_mutex_t m;
  } pad;
  int refcount;
  struct _prf_data_t * next;
  const char filespec[15];
};

c_typedef struct _prf_data_t * prf_data_t;

c_struct _prf_file_t {
  prf_magic_t magic;
  struct _prf_data_t * data;
  struct _prf_file_t * next;
};

c_typedef struct _prf_file_t * prf_file_t;

c_struct _prf_lib_handle_t {
  k5_mutex_t lock;
  int refcount;
  struct plugin_file_handle * plugin_handle;
};

c_typedef struct _prf_lib_handle_t * prf_lib_handle_t;

c_struct _profile_t {
  prf_magic_t magic;
  prf_file_t first_file;
  struct profile_vtable * vt;
  void * cbdata;
  prf_lib_handle_t lib_handle;
};

c_proto errcode_t profile_open_file(const_profile_filespec_t file, prf_file_t * ret_prof, char * * ret_modspec);

c_proto errcode_t profile_flush_file_data(prf_data_t data);

c_proto errcode_t profile_flush_file_data_to_file(prf_data_t data, const char * outfile);

c_proto errcode_t profile_flush_file_data_to_buffer(prf_data_t data, char * * bufp);

c_proto prf_file_t profile_copy_file(prf_file_t oldfile);

c_proto void profile_free_file(prf_file_t profile);

c_proto errcode_t profile_close_file(prf_file_t profile);

c_proto int profile_file_is_writable(prf_file_t profile);

c_proto errcode_t profile_ser_size(profile_t arg0, size_t * arg1);

c_proto errcode_t profile_ser_externalize(profile_t arg0, unsigned char * * arg1, size_t * arg2);

c_proto errcode_t profile_ser_internalize(profile_t * arg0, unsigned char * * arg1, size_t * arg2);

c_fn static errcode_t init_module(struct profile_vtable * vtable, void * cbdata, prf_lib_handle_t handle, profile_t * ret_profile) {
  profile_t profile;
  struct profile_vtable * vt_copy;
  if (vtable->minor_ver < 1 || !vtable->get_values || !vtable->free_values)
    return 22;
  if (vtable->cleanup && !vtable->copy)
    return 22;
  if (vtable->iterator_create && (!vtable->iterator || !vtable->iterator_free || !vtable->free_string))
    return 22;
  profile = malloc((sizeof((*profile))));
  if (!profile)
    return 12;
  memset(profile, 0, (sizeof((*profile))));
  vt_copy = malloc((sizeof((*vt_copy))));
  if (!vt_copy) {
    free(profile);
    return 12;
  }
  *vt_copy = *vtable;
  profile->vt = vt_copy;
  profile->cbdata = cbdata;
  profile->lib_handle = handle;
  profile->magic = (-1429577710L);
  *ret_profile = profile;
  return 0;
}

c_fn static errcode_t parse_modspec(const char * modspec, char * * ret_path, char * * ret_residual) {
  const char * p;
  char * path;
  char * fullpath;
  char * residual;
  errcode_t ret;
  *ret_path = *ret_residual = ((void *)0);
  p = (*modspec != '\x00' && modspec[1] == ':') ? modspec + 2 : modspec;
  p = (const char *)(strchr(p, ':'));
  if (p == ((void *)0))
    return (-1429577692L);
  path = malloc(p - modspec + 1);
  if (path == ((void *)0))
    return 12;
  memcpy(path, modspec, p - modspec);
  path[p - modspec] = '\x00';
  ret = k5_path_join("/usr/local/lib", path, &fullpath);
  free(path);
  if (ret)
    return ret;
  residual = strdup(p + 1);
  if (residual == ((void *)0)) {
    free(fullpath);
    return 12;
  }
  *ret_path = fullpath;
  *ret_residual = residual;
  return 0;
}

c_fn static errcode_t init_load_module(const char * modspec, profile_t * ret_profile) {
  char * modpath = ((void *)0);
  char * residual = ((void *)0);
  struct errinfo einfo = { 0, 0 };
  prf_lib_handle_t lib_handle = ((void *)0);
  struct plugin_file_handle * plhandle = ((void *)0);
  void * cbdata = ((void *)0);
  void (*fptr)(void);
  int have_lock = 0;
  int have_cbdata = 0;
  struct profile_vtable vtable = {
    1, 0, 0, 0, 0, 0, 0, 0,
    0, 0, 0, 0, 0, 0, 0
  };
  errcode_t err;
  profile_module_init_fn initfn;
  err = parse_modspec(modspec, &modpath, &residual);
  if (err)
    goto cleanup;
  lib_handle = malloc((sizeof((*lib_handle))));
  if (lib_handle == ((void *)0))
    goto cleanup;
  err = k5_mutex_init(&lib_handle->lock);
  if (err)
    goto cleanup;
  have_lock = 1;
  err = krb5int_open_plugin(modpath, &plhandle, &einfo);
  if (err)
    goto cleanup;
  err = krb5int_get_plugin_func(plhandle, "profile_module_init", &fptr, &einfo);
  if (err == 2)
    err = (-1429577691L);
  if (err)
    goto cleanup;
  initfn = (profile_module_init_fn)fptr;
  err = (*initfn)(residual, &vtable, &cbdata);
  if (err)
    goto cleanup;
  have_cbdata = 1;
  lib_handle->plugin_handle = plhandle;
  lib_handle->refcount = 1;
  err = init_module(&vtable, cbdata, lib_handle, ret_profile);
  cleanup:
  free(modpath);
  free(residual);
  k5_clear_error(&einfo);
  if (err) {
    if (have_cbdata && vtable.cleanup)
      vtable.cleanup(cbdata);
    if (have_lock)
      (k5_os_mutex_destroy(&lib_handle->lock));
    free(lib_handle);
    if (plhandle)
      krb5int_close_plugin(plhandle);
  }
  return err;
}

c_fn long profile_init_flags(const_profile_filespec_t * files, int flags, profile_t * ret_profile) {
  const_profile_filespec_t * fs;
  profile_t profile;
  prf_file_t new_file;
  prf_file_t last = 0;
  errcode_t retval = 0;
  errcode_t access_retval = 0;
  char * modspec = ((void *)0);
  char * * modspec_arg;
  profile = malloc((sizeof(struct _profile_t)));
  if (!profile)
    return 12;
  memset(profile, 0, (sizeof(struct _profile_t)));
  profile->magic = (-1429577710L);
  if (files && !(((*files) == ((void *)0)) || ((*files)[0] == '\x00'))) {
    for (fs = files; !(((*fs) == ((void *)0)) || ((*fs)[0] == '\x00')); fs++) {
      modspec_arg = ((flags & 1) && !last) ? &modspec : ((void *)0);
      retval = profile_open_file(*fs, &new_file, modspec_arg);
      if (retval == (-1429577693L) && modspec) {
        free(profile);
        retval = init_load_module(modspec, ret_profile);
        free(modspec);
        return retval;
      }
      if (retval == 2) {
        continue;
      }
      if (retval == 13 || retval == 1) {
        access_retval = retval;
        continue;
      }
      if (retval) {
        profile_release(profile);
        return retval;
      }
      if (last)
        last->next = new_file;
      else
        profile->first_file = new_file;
      last = new_file;
    }
    if (!last) {
      profile_release(profile);
      return access_retval ? access_retval : 2;
    }
  }
  *ret_profile = profile;
  return 0;
}

c_fn long profile_init(const_profile_filespec_t * files, profile_t * ret_profile) {
  return profile_init_flags(files, 0, ret_profile);
}

c_fn long profile_init_vtable(struct profile_vtable * vtable, void * cbdata, profile_t * ret_profile) {
  return init_module(vtable, cbdata, ((void *)0), ret_profile);
}

c_fn static errcode_t copy_vtable_profile(profile_t profile, profile_t * ret_new_profile) {
  errcode_t err;
  void * cbdata;
  profile_t new_profile;
  *ret_new_profile = ((void *)0);
  if (profile->vt->copy) {
    err = profile->vt->copy(profile->cbdata, &cbdata);
    if (err)
      return err;
    err = init_module(profile->vt, cbdata, profile->lib_handle, &new_profile);
    if (err && profile->vt->cleanup)
      profile->vt->cleanup(cbdata);
  } else {
    err = init_module(profile->vt, profile->cbdata, profile->lib_handle, &new_profile);
  }
  if (err)
    return err;
  if (profile->lib_handle) {
    k5_mutex_lock(&profile->lib_handle->lock);
    profile->lib_handle->refcount++;
    k5_mutex_unlock(&profile->lib_handle->lock);
  }
  *ret_new_profile = new_profile;
  return 0;
}

c_fn long profile_copy(profile_t old_profile, profile_t * new_profile) {
  profile_t profile;
  prf_file_t p;
  prf_file_t q;
  prf_file_t * nextp;
  *new_profile = ((void *)0);
  if (old_profile->vt)
    return copy_vtable_profile(old_profile, new_profile);
  profile = calloc(1, (sizeof((*profile))));
  if (profile == ((void *)0))
    return 12;
  profile->magic = (-1429577710L);
  nextp = &profile->first_file;
  for (p = old_profile->first_file; p != ((void *)0); p = p->next) {
    q = profile_copy_file(p);
    if (q == ((void *)0)) {
      profile_abandon(profile);
      return 12;
    }
    *nextp = q;
    nextp = &q->next;
  }
  *new_profile = profile;
  return 0;
}

c_fn long profile_init_path(const_profile_filespec_list_t filepath, profile_t * ret_profile) {
  unsigned int n_entries;
  size_t i;
  unsigned int ent_len;
  const char * s;
  const char * t;
  profile_filespec_t * filenames;
  errcode_t retval;
  for (s = filepath, n_entries = 1; *s; s++) {
    if (*s == ':')
      n_entries++;
  }
  filenames = (profile_filespec_t *)malloc((n_entries + 1) * (sizeof(char *)));
  if (filenames == 0)
    return 12;
  for (s = filepath, i = 0; (t = (const char *)(strchr(s, ':'))) || (t = s + strlen(s)); s = t + 1, i++) {
    ent_len = (unsigned int)(t - s);
    filenames[i] = (char *)malloc(ent_len + 1);
    if (filenames[i] == 0) {
      while (i > 0)
        free(filenames[.-i]);
      free(filenames);
      return 12;
    }
    strncpy(filenames[i], s, ent_len);
    filenames[i][ent_len] = 0;
    if (*t == 0) {
      i++;
      break;
    }
  }
  filenames[i] = 0;
  retval = profile_init_flags((const_profile_filespec_t *)filenames, 0, ret_profile);
  while (i > 0)
    free(filenames[.-i]);
  free(filenames);
  return retval;
}

c_fn long profile_is_writable(profile_t profile, int * writable) {
  if (!profile || profile->magic != (-1429577710L))
    return (-1429577710L);
  if (!writable)
    return 22;
  *writable = 0;
  if (profile->vt) {
    if (profile->vt->writable)
      return profile->vt->writable(profile->cbdata, writable);
    else
      return 0;
  }
  if (profile->first_file)
    *writable = profile_file_is_writable(profile->first_file);
  return 0;
}

c_fn long profile_is_modified(profile_t profile, int * modified) {
  if (!profile || profile->magic != (-1429577710L))
    return (-1429577710L);
  if (!modified)
    return 22;
  *modified = 0;
  if (profile->vt) {
    if (profile->vt->modified)
      return profile->vt->modified(profile->cbdata, modified);
    else
      return 0;
  }
  if (profile->first_file)
    *modified = (profile->first_file->data->flags & 2);
  return 0;
}

c_fn long profile_flush(profile_t profile) {
  if (!profile || profile->magic != (-1429577710L))
    return (-1429577710L);
  if (profile->vt) {
    if (profile->vt->flush)
      return profile->vt->flush(profile->cbdata);
    return 0;
  }
  if (profile->first_file)
    return (((profile->first_file) && (profile->first_file)->magic == (-1429577703L)) ? profile_flush_file_data((profile->first_file)->data) : (-1429577703L));
  return 0;
}

c_fn long profile_flush_to_file(profile_t profile, const_profile_filespec_t outfile) {
  if (!profile || profile->magic != (-1429577710L))
    return (-1429577710L);
  if (profile->vt)
    return (-1429577695L);
  if (profile->first_file)
    return (((profile->first_file) && (profile->first_file)->magic == (-1429577703L)) ? profile_flush_file_data_to_file((profile->first_file)->data, (outfile)) : (-1429577703L));
  return 0;
}

c_fn long profile_flush_to_buffer(profile_t profile, char * * buf) {
  if (!profile || profile->magic != (-1429577710L))
    return (-1429577710L);
  if (!buf)
    return 22;
  if (profile->vt)
    return (-1429577695L);
  if (!profile->first_file) {
    *buf = strdup("");
    return (*buf == ((void *)0)) ? 12 : 0;
  }
  return profile_flush_file_data_to_buffer(profile->first_file->data, buf);
}

c_fn void profile_free_buffer(profile_t profile, char * buf) {
  free(buf);
}

c_fn void profile_abandon(profile_t profile) {
  prf_file_t p;
  prf_file_t next;
  if (!profile || profile->magic != (-1429577710L))
    return;
  if (profile->vt) {
    if (profile->vt->cleanup)
      profile->vt->cleanup(profile->cbdata);
    if (profile->lib_handle) {
      k5_mutex_lock(&profile->lib_handle->lock);
      if (.-profile->lib_handle->refcount == 0) {
        krb5int_close_plugin(profile->lib_handle->plugin_handle);
        k5_mutex_unlock(&profile->lib_handle->lock);
        (k5_os_mutex_destroy(&profile->lib_handle->lock));
        free(profile->lib_handle);
      } else
        k5_mutex_unlock(&profile->lib_handle->lock);
    }
    free(profile->vt);
  } else {
    for (p = profile->first_file; p; p = next) {
      next = p->next;
      profile_free_file(p);
    }
  }
  profile->magic = 0;
  free(profile);
}

c_fn void profile_release(profile_t profile) {
  prf_file_t p;
  prf_file_t next;
  if (!profile || profile->magic != (-1429577710L))
    return;
  if (profile->vt) {
    if (profile->vt->flush)
      profile->vt->flush(profile->cbdata);
    profile_abandon(profile);
    return;
  } else {
    for (p = profile->first_file; p; p = next) {
      next = p->next;
      profile_close_file(p);
    }
  }
  profile->magic = 0;
  free(profile);
}

c_fn errcode_t profile_ser_size(profile_t profile, size_t * sizep) {
  size_t required;
  prf_file_t pfp;
  required = 3 * (sizeof(int32_t));
  for (pfp = profile->first_file; pfp; pfp = pfp->next) {
    required += (sizeof(int32_t));
    required += strlen(pfp->data->filespec);
  }
  *sizep += required;
  return 0;
}

c_fn static void pack_int32(int32_t oval, unsigned char * * bufpp, size_t * remainp) {
  store_32_be(oval, *bufpp);
  *bufpp += (sizeof(int32_t));
  *remainp -= (sizeof(int32_t));
}

c_fn errcode_t profile_ser_externalize(profile_t profile, unsigned char * * bufpp, size_t * remainp) {
  errcode_t retval;
  size_t required;
  unsigned char * bp;
  size_t remain;
  prf_file_t pfp;
  int32_t fcount;
  int32_t slen;
  required = 0;
  bp = *bufpp;
  remain = *remainp;
  retval = 22;
  if (profile) {
    retval = 12;
    (void)profile_ser_size(profile, &required);
    if (required <= remain) {
      fcount = 0;
      for (pfp = profile->first_file; pfp; pfp = pfp->next)
        fcount++;
      pack_int32((-1429577710L), &bp, &remain);
      pack_int32(fcount, &bp, &remain);
      for (pfp = profile->first_file; pfp; pfp = pfp->next) {
        slen = (int32_t)strlen(pfp->data->filespec);
        pack_int32(slen, &bp, &remain);
        if (slen) {
          memcpy(bp, pfp->data->filespec, (size_t)slen);
          bp += slen;
          remain -= (size_t)slen;
        }
      }
      pack_int32((-1429577710L), &bp, &remain);
      retval = 0;
      *bufpp = bp;
      *remainp = remain;
    }
  }
  return (retval);
}

c_fn static int unpack_int32(int32_t * intp, unsigned char * * bufpp, size_t * remainp) {
  if (*remainp >= (sizeof(int32_t))) {
    *intp = load_32_be(*bufpp);
    *bufpp += (sizeof(int32_t));
    *remainp -= (sizeof(int32_t));
    return 0;
  } else
    return 1;
}

c_fn errcode_t profile_ser_internalize(profile_t * profilep, unsigned char * * bufpp, size_t * remainp) {
  errcode_t retval;
  unsigned char * bp;
  size_t remain;
  int i;
  int32_t fcount;
  int32_t tmp;
  profile_filespec_t * flist = 0;
  bp = *bufpp;
  remain = *remainp;
  fcount = 0;
  if (remain >= 12)
    (void)unpack_int32(&tmp, &bp, &remain);
  else
    tmp = 0;
  if (tmp != (-1429577710L)) {
    retval = 22;
    goto cleanup;
  }
  (void)unpack_int32(&fcount, &bp, &remain);
  retval = 12;
  if (fcount < 0 || (size_t)fcount > remain)
    goto cleanup;
  flist = (profile_filespec_t *)malloc((sizeof(profile_filespec_t)) * (size_t)(fcount + 1));
  if (!flist)
    goto cleanup;
  memset(flist, 0, (sizeof(char *)) * (size_t)(fcount + 1));
  for (i = 0; i < fcount; i++) {
    if (!unpack_int32(&tmp, &bp, &remain)) {
      if (tmp < 0 || (size_t)tmp > remain)
        goto cleanup;
      flist[i] = (char *)malloc((size_t)(tmp + 1));
      if (!flist[i])
        goto cleanup;
      memcpy(flist[i], bp, (size_t)tmp);
      flist[i][tmp] = '\x00';
      bp += tmp;
      remain -= (size_t)tmp;
    }
  }
  if (unpack_int32(&tmp, &bp, &remain) || (tmp != (-1429577710L))) {
    retval = 22;
    goto cleanup;
  }
  *bufpp = bp;
  *remainp = remain;
  retval = profile_init((const_profile_filespec_t *)flist, profilep);
  cleanup:
  if (flist) {
    for (i = 0; i < fcount; i++) {
      if (flist[i])
        free(flist[i]);
    }
    free(flist);
  }
  return (retval);
}

c_tu_end sourceTU

end Krb5.UtilProfile.ProfInit
