import C99.DSL

set_option maxRecDepth 2000000
set_option maxHeartbeats 0

namespace Krb5.UtilProfile.ProfSet

open C99

c_tu_begin sourceTU "src/util/profile/prof_set.c"


c_pp "extern void __assert_fail(const char *, const char *, unsigned int, const char *) __attribute__((nothrow, cold, noreturn));"
c_proto extern void __assert_fail(const char * __assertion, const char * __file, unsigned int __line, const char * __function);

c_proto extern _Bool __assert_single_arg(_Bool arg0);

c_typedef unsigned long size_t;

c_pp "extern void * memcpy(void *restrict, const void *restrict, size_t) __attribute__((nothrow, nonnull(1, 2)));"
c_proto extern void * memcpy(void * __dest, const void * __src, size_t __n);

c_pp "extern char * strerror(int) __attribute__((nothrow));"
c_proto extern char * strerror(int __errnum);

c_typedef unsigned short __uint16_t;

c_typedef unsigned int __uint32_t;

c_typedef unsigned long __uint64_t;

c_typedef long __off_t;

c_typedef long __off64_t;

c_typedef long __time_t;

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

c_fwd struct plugin_file_handle;

c_typedef long errcode_t;

c_fwd struct _profile_t;

c_typedef struct _profile_t * profile_t;

c_proto long profile_update_relation(profile_t profile, const char * * names, const char * old_value, const char * new_value);

c_proto long profile_clear_relation(profile_t profile, const char * * names);

c_proto long profile_rename_section(profile_t profile, const char * * names, const char * new_name);

c_proto long profile_add_relation(profile_t profile, const char * * names, const char * new_value);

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

c_proto prf_data_t profile_make_prf_data(const char * arg0);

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

c_proto errcode_t profile_add_node(struct profile_node * section, const char * name, const char * value, int check_final, struct profile_node * * ret_node);

c_proto errcode_t profile_find_node(struct profile_node * section, const char * name, const char * value, int section_flag, void * * state, struct profile_node * * node);

c_proto errcode_t profile_remove_node(struct profile_node * node);

c_proto errcode_t profile_set_relation_value(struct profile_node * node, const char * new_value);

c_proto errcode_t profile_rename_node(struct profile_node * node, const char * new_name);

c_proto prf_file_t profile_open_memory(void);

c_proto errcode_t profile_update_file_data(prf_data_t profile, char * * ret_modspec);

c_proto void profile_dereference_data_locked(prf_data_t arg0);

c_proto void profile_lock_global(void);

c_proto void profile_unlock_global(void);

c_fn static errcode_t rw_setup(profile_t profile) {
  prf_file_t file;
  prf_data_t new_data;
  if (!profile)
    return (-1429577704L);
  if (profile->magic != (-1429577710L))
    return (-1429577710L);
  if (profile->first_file == ((void *)0)) {
    profile->first_file = profile_open_memory();
    return (profile->first_file == ((void *)0)) ? 12 : 0;
  }
  file = profile->first_file;
  profile_lock_global();
  if (file->data->flags & 2) {
    profile_unlock_global();
    return 0;
  }
  if ((file->data->flags & 4) != 0) {
    new_data = profile_make_prf_data(file->data->filespec);
    if (new_data == ((void *)0)) {
      profile_unlock_global();
      return 12;
    }
    new_data->root = ((void *)0);
    new_data->flags = file->data->flags & ~4;
    new_data->timestamp = 0;
    new_data->upd_serial = file->data->upd_serial;
    profile_dereference_data_locked(file->data);
    file->data = new_data;
  }
  profile_unlock_global();
  return profile_update_file_data((file)->data, ((void *)0));
}

c_fn long profile_update_relation(profile_t profile, const char * * names, const char * old_value, const char * new_value) {
  errcode_t retval;
  struct profile_node * section;
  struct profile_node * node;
  void * state;
  const char * * cpp;
  if (!profile)
    return (-1429577704L);
  if (profile->magic != (-1429577710L))
    return (-1429577710L);
  if (profile->vt) {
    if (!profile->vt->update_relation)
      return (-1429577695L);
    return profile->vt->update_relation(profile->cbdata, names, old_value, new_value);
  }
  retval = rw_setup(profile);
  if (retval)
    return retval;
  if (names == 0 || names[0] == 0 || names[1] == 0)
    return (-1429577705L);
  if (!old_value || !*old_value)
    return (-1429577717L);
  k5_mutex_lock(&profile->first_file->data->lock);
  section = profile->first_file->data->root;
  for (cpp = names; cpp[1]; cpp++) {
    state = 0;
    retval = profile_find_node(section, *cpp, 0, 1, &state, &section);
    if (retval) {
      k5_mutex_unlock(&profile->first_file->data->lock);
      return retval;
    }
  }
  state = 0;
  retval = profile_find_node(section, *cpp, old_value, 0, &state, &node);
  if (retval == 0) {
    if (new_value)
      retval = profile_set_relation_value(node, new_value);
    else
      retval = profile_remove_node(node);
  }
  if (retval == 0)
    profile->first_file->data->flags |= 2;
  k5_mutex_unlock(&profile->first_file->data->lock);
  return retval;
}

c_fn long profile_clear_relation(profile_t profile, const char * * names) {
  errcode_t retval;
  struct profile_node * section;
  struct profile_node * node;
  void * state;
  const char * * cpp;
  if (!profile)
    return (-1429577704L);
  if (profile->magic != (-1429577710L))
    return (-1429577710L);
  if (profile->vt) {
    if (!profile->vt->update_relation)
      return (-1429577695L);
    return profile->vt->update_relation(profile->cbdata, names, ((void *)0), ((void *)0));
  }
  retval = rw_setup(profile);
  if (retval)
    return retval;
  if (names == 0 || names[0] == 0 || names[1] == 0)
    return (-1429577705L);
  section = profile->first_file->data->root;
  for (cpp = names; cpp[1]; cpp++) {
    state = 0;
    retval = profile_find_node(section, *cpp, 0, 1, &state, &section);
    if (retval)
      return retval;
  }
  state = 0;
  do {
    retval = profile_find_node(section, *cpp, 0, 0, &state, &node);
    if (retval)
      return retval;
    retval = profile_remove_node(node);
    if (retval)
      return retval;
  } while (state);
  profile->first_file->data->flags |= 2;
  return 0;
}

c_fn long profile_rename_section(profile_t profile, const char * * names, const char * new_name) {
  errcode_t retval;
  struct profile_node * section;
  struct profile_node * node;
  void * state;
  const char * * cpp;
  if (!profile)
    return (-1429577704L);
  if (profile->magic != (-1429577710L))
    return (-1429577710L);
  if (profile->vt) {
    if (!profile->vt->rename_section)
      return (-1429577695L);
    return profile->vt->rename_section(profile->cbdata, names, new_name);
  }
  retval = rw_setup(profile);
  if (retval)
    return retval;
  if (names == 0 || names[0] == 0)
    return (-1429577705L);
  k5_mutex_lock(&profile->first_file->data->lock);
  section = profile->first_file->data->root;
  for (cpp = names; cpp[1]; cpp++) {
    state = 0;
    retval = profile_find_node(section, *cpp, 0, 1, &state, &section);
    if (retval) {
      k5_mutex_unlock(&profile->first_file->data->lock);
      return retval;
    }
  }
  state = 0;
  retval = profile_find_node(section, *cpp, 0, 1, &state, &node);
  if (retval == 0) {
    if (new_name)
      retval = profile_rename_node(node, new_name);
    else
      retval = profile_remove_node(node);
  }
  if (retval == 0)
    profile->first_file->data->flags |= 2;
  k5_mutex_unlock(&profile->first_file->data->lock);
  return retval;
}

c_fn long profile_add_relation(profile_t profile, const char * * names, const char * new_value) {
  errcode_t retval;
  struct profile_node * section;
  const char * * cpp;
  void * state;
  if (!profile)
    return (-1429577704L);
  if (profile->magic != (-1429577710L))
    return (-1429577710L);
  if (profile->vt) {
    if (!profile->vt->add_relation)
      return (-1429577695L);
    return profile->vt->add_relation(profile->cbdata, names, new_value);
  }
  retval = rw_setup(profile);
  if (retval)
    return retval;
  if (names == 0 || names[0] == 0 || (names[1] == 0 && new_value))
    return (-1429577705L);
  k5_mutex_lock(&profile->first_file->data->lock);
  section = profile->first_file->data->root;
  for (cpp = names; cpp[1]; cpp++) {
    state = 0;
    retval = profile_find_node(section, *cpp, 0, 1, &state, &section);
    if (retval == (-1429577726L))
      retval = profile_add_node(section, *cpp, ((void *)0), 0, &section);
    if (retval) {
      k5_mutex_unlock(&profile->first_file->data->lock);
      return retval;
    }
  }
  if (new_value == 0) {
    state = 0;
    retval = profile_find_node(section, *cpp, 0, 1, &state, 0);
    if (retval == 0) {
      k5_mutex_unlock(&profile->first_file->data->lock);
      return (-1429577701L);
    } else
      if (retval != (-1429577726L)) {
        k5_mutex_unlock(&profile->first_file->data->lock);
        return retval;
      }
  }
  retval = profile_add_node(section, *cpp, new_value, 0, ((void *)0));
  if (retval) {
    k5_mutex_unlock(&profile->first_file->data->lock);
    return retval;
  }
  profile->first_file->data->flags |= 2;
  k5_mutex_unlock(&profile->first_file->data->lock);
  return 0;
}

c_tu_end sourceTU

end Krb5.UtilProfile.ProfSet
