import C99.DSL

set_option maxRecDepth 2000000
set_option maxHeartbeats 0

namespace Krb5.UtilProfile.ProfGet

open C99

c_tu_begin sourceTU "src/util/profile/prof_get.c"


c_pp "extern void __assert_fail(const char *, const char *, unsigned int, const char *) __attribute__((nothrow, cold, noreturn));"
c_proto extern void __assert_fail(const char * __assertion, const char * __file, unsigned int __line, const char * __function);

c_proto extern _Bool __assert_single_arg(_Bool arg0);

c_typedef unsigned long size_t;

c_pp "extern void * memcpy(void *restrict, const void *restrict, size_t) __attribute__((nothrow, nonnull(1, 2)));"
c_proto extern void * memcpy(void * __dest, const void * __src, size_t __n);

c_pp "extern int strcmp(const char *, const char *) __attribute__((nothrow, pure, nonnull(1, 2)));"
c_proto extern int strcmp(const char * __s1, const char * __s2);

c_pp "extern char * strdup(const char *) __attribute__((nothrow, malloc, nonnull(1)));"
c_proto extern char * strdup(const char * __s);

c_pp "extern unsigned long strlen(const char *) __attribute__((nothrow, pure, nonnull(1)));"
c_proto extern unsigned long strlen(const char * __s);

c_pp "extern char * strerror(int) __attribute__((nothrow));"
c_proto extern char * strerror(int __errnum);

c_pp "extern int strcasecmp(const char *, const char *) __attribute__((nothrow, pure, nonnull(1, 2)));"
c_proto extern int strcasecmp(const char * __s1, const char * __s2);

c_typedef unsigned short __uint16_t;

c_typedef unsigned int __uint32_t;

c_typedef unsigned long __uint64_t;

c_typedef long __off_t;

c_typedef long __off64_t;

c_typedef long __time_t;

c_typedef __uint16_t uint16_t;

c_typedef __uint32_t uint32_t;

c_typedef __uint64_t uint64_t;

c_pp "extern long strtol(const char *restrict, char **restrict, int) __attribute__((nothrow, nonnull(1)));"
c_proto extern long strtol(const char * __nptr, char * * __endptr, int __base);

c_pp "extern long strtol(const char *restrict, char **restrict, int) __asm__(\"__isoc23_strtol\") __attribute__((nonnull(1), nothrow, nonnull(1)));"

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

c_pp "extern int * __errno_location(void) __attribute__((nothrow, const));"
c_proto extern int * __errno_location(void);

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

c_proto long profile_get_values(profile_t profile, const char *const * names, char * * * ret_values);

c_proto void profile_free_list(char * * list);

c_proto long profile_get_string(profile_t profile, const char * name, const char * subname, const char * subsubname, const char * def_val, char * * ret_string);

c_proto long profile_get_integer(profile_t profile, const char * name, const char * subname, const char * subsubname, int def_val, int * ret_default);

c_proto long profile_get_boolean(profile_t profile, const char * name, const char * subname, const char * subsubname, int def_val, int * ret_default);

c_proto long profile_get_relation_names(profile_t profile, const char * * names, char * * * ret_names);

c_proto long profile_get_subsection_names(profile_t profile, const char * * names, char * * * ret_names);

c_proto long profile_iterator_create(profile_t profile, const char *const * names, int flags, void * * ret_iter);

c_proto void profile_iterator_free(void * * iter_p);

c_proto long profile_iterator(void * * iter_p, char * * ret_name, char * * ret_value);

c_proto void profile_release_string(char * str);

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

c_proto errcode_t profile_node_iterator_create(profile_t profile, const char *const * names, int flags, void * * ret_iter);

c_proto void profile_node_iterator_free(void * * iter_p);

c_proto errcode_t profile_node_iterator(void * * iter_p, struct profile_node * * ret_node, char * * ret_name, char * * ret_value);

c_proto errcode_t profile_get_value(profile_t profile, const char * * names, char * * ret_value);

c_struct profile_string_list {
  char * * list;
  unsigned int num;
  unsigned int max;
};

c_fn static errcode_t init_list(struct profile_string_list * list) {
  list->num = 0;
  list->max = 10;
  list->list = malloc(list->max * (sizeof(char *)));
  if (list->list == 0)
    return 12;
  list->list[0] = 0;
  return 0;
}

c_fn static void end_list(struct profile_string_list * list, char * * * ret_list) {
  char * * cp;
  if (list == 0)
    return;
  if (ret_list) {
    *ret_list = list->list;
    return;
  } else {
    for (cp = list->list; cp && *cp; cp++)
      free(*cp);
    free(list->list);
  }
  list->num = list->max = 0;
  list->list = 0;
}

c_fn static errcode_t add_to_list(struct profile_string_list * list, const char * str) {
  char * newstr;
  char * * newlist;
  unsigned int newmax;
  if (list->num + 1 >= list->max) {
    newmax = list->max + 10;
    newlist = realloc(list->list, newmax * (sizeof(char *)));
    if (newlist == 0)
      return 12;
    list->max = newmax;
    list->list = newlist;
  }
  newstr = strdup(str);
  if (newstr == 0)
    return 12;
  list->list[list->num++] = newstr;
  list->list[list->num] = 0;
  return 0;
}

c_fn static int is_list_member(struct profile_string_list * list, const char * str) {
  char * * cpp;
  if (!list->list)
    return 0;
  for (cpp = list->list; *cpp; cpp++) {
    if (!strcmp(*cpp, str))
      return 1;
  }
  return 0;
}

c_fn void profile_free_list(char * * list) {
  char * * cp;
  if (list == 0)
    return;
  for (cp = list; *cp; cp++)
    free(*cp);
  free(list);
}

c_fn static errcode_t get_values_vt(profile_t profile, const char *const * names, char * * * ret_values) {
  errcode_t retval;
  char * * vtvalues;
  char * * val;
  struct profile_string_list values;
  retval = profile->vt->get_values(profile->cbdata, names, &vtvalues);
  if (retval)
    return retval;
  retval = init_list(&values);
  if (retval == 0) {
    for (val = vtvalues; *val; val++)
      add_to_list(&values, *val);
    end_list(&values, ret_values);
  }
  profile->vt->free_values(profile->cbdata, vtvalues);
  return retval;
}

c_fn long profile_get_values(profile_t profile, const char *const * names, char * * * ret_values) {
  errcode_t retval;
  void * state = ((void *)0);
  char * value;
  struct profile_string_list values;
  *ret_values = ((void *)0);
  if (!profile)
    return (-1429577704L);
  if (profile->vt)
    return get_values_vt(profile, names, ret_values);
  if ((retval = profile_node_iterator_create(profile, names, 4, &state)))
    return retval;
  retval = init_list(&values);
  if (retval)
    goto cleanup;
  do {
    if ((retval = profile_node_iterator(&state, 0, 0, &value)))
      goto cleanup;
    if (value)
      add_to_list(&values, value);
  } while (state);
  if (values.num == 0) {
    retval = (-1429577725L);
    goto cleanup;
  }
  cleanup:
  end_list(&values, retval ? ((void *)0) : ret_values);
  profile_node_iterator_free(&state);
  return retval;
}

c_fn static errcode_t get_value_vt(profile_t profile, const char *const * names, char * * ret_value) {
  errcode_t retval;
  char * * vtvalues;
  retval = profile->vt->get_values(profile->cbdata, names, &vtvalues);
  if (retval)
    return retval;
  *ret_value = strdup(*vtvalues);
  if (*ret_value == ((void *)0))
    retval = 12;
  profile->vt->free_values(profile->cbdata, vtvalues);
  return retval;
}

c_fn errcode_t profile_get_value(profile_t profile, const char * * names, char * * ret_value) {
  errcode_t retval;
  void * state;
  char * value;
  *ret_value = ((void *)0);
  if (!profile)
    return (-1429577704L);
  if (profile->vt)
    return get_value_vt(profile, names, ret_value);
  retval = profile_iterator_create(profile, names, 4, &state);
  if (retval)
    return retval;
  retval = profile_iterator(&state, ((void *)0), &value);
  if (retval)
    goto cleanup;
  if (value)
    *ret_value = value;
  else
    retval = (-1429577725L);
  cleanup:
  profile_iterator_free(&state);
  return retval;
}

c_fn long profile_get_string(profile_t profile, const char * name, const char * subname, const char * subsubname, const char * def_val, char * * ret_string) {
  char * value;
  errcode_t retval;
  const char * names[4];
  if (profile) {
    names[0] = name;
    names[1] = subname;
    names[2] = subsubname;
    names[3] = 0;
    retval = profile_get_value(profile, names, &value);
    if (retval == 0) {
      *ret_string = value;
      return 0;
    } else
      if (retval != (-1429577726L) && retval != (-1429577725L))
        return retval;
  }
  if (def_val) {
    *ret_string = strdup(def_val);
    if (*ret_string == ((void *)0))
      return 12;
  } else
    *ret_string = ((void *)0);
  return 0;
}

c_fn static errcode_t parse_int(const char * value, int * ret_int) {
  char * end_value;
  long ret_long;
  if (value[0] == 0)
    return (-1429577699L);
  (*__errno_location()) = 0;
  ret_long = strtol(value, &end_value, 10);
  if ((ret_long == (-9223372036854775807L - 1L) || ret_long == 9223372036854775807L) && (*__errno_location()) != 0)
    return (-1429577699L);
  if ((long)(int)ret_long != ret_long)
    return (-1429577699L);
  if (end_value != value + strlen(value))
    return (-1429577699L);
  *ret_int = ret_long;
  return 0;
}

c_fn long profile_get_integer(profile_t profile, const char * name, const char * subname, const char * subsubname, int def_val, int * ret_int) {
  char * value;
  errcode_t retval;
  const char * names[4];
  *ret_int = def_val;
  if (profile == 0)
    return 0;
  names[0] = name;
  names[1] = subname;
  names[2] = subsubname;
  names[3] = 0;
  retval = profile_get_value(profile, names, &value);
  if (retval == (-1429577726L) || retval == (-1429577725L)) {
    *ret_int = def_val;
    return 0;
  } else
    if (retval)
      return retval;
  retval = parse_int(value, ret_int);
  free(value);
  return retval;
}

c_global static const char *const conf_yes[7] = { "y", "yes", "true", "t", "1", "on", 0 };

c_global static const char *const conf_no[7] = { "n", "no", "false", "nil", "0", "off", 0 };

c_fn static errcode_t profile_parse_boolean(const char * s, int * ret_boolean) {
  const char *const * p;
  if (ret_boolean == ((void *)0))
    return (-1429577717L);
  for (p = conf_yes; *p; p++) {
    if (!strcasecmp(*p, s)) {
      *ret_boolean = 1;
      return 0;
    }
  }
  for (p = conf_no; *p; p++) {
    if (!strcasecmp(*p, s)) {
      *ret_boolean = 0;
      return 0;
    }
  }
  return (-1429577700L);
}

c_fn long profile_get_boolean(profile_t profile, const char * name, const char * subname, const char * subsubname, int def_val, int * ret_boolean) {
  char * value;
  errcode_t retval;
  const char * names[4];
  if (profile == 0) {
    *ret_boolean = def_val;
    return 0;
  }
  names[0] = name;
  names[1] = subname;
  names[2] = subsubname;
  names[3] = 0;
  retval = profile_get_value(profile, names, &value);
  if (retval == (-1429577726L) || retval == (-1429577725L)) {
    *ret_boolean = def_val;
    return 0;
  } else
    if (retval)
      return retval;
  retval = profile_parse_boolean(value, ret_boolean);
  free(value);
  return retval;
}

c_fn long profile_get_subsection_names(profile_t profile, const char * * names, char * * * ret_names) {
  errcode_t retval;
  void * state;
  char * name;
  struct profile_string_list values;
  if ((retval = profile_iterator_create(profile, names, 1 | 2, &state)))
    return retval;
  if ((retval = init_list(&values)))
    return retval;
  do {
    if ((retval = profile_iterator(&state, &name, ((void *)0))))
      goto cleanup;
    if (name)
      add_to_list(&values, name);
    free(name);
  } while (state);
  end_list(&values, ret_names);
  return 0;
  cleanup:
  end_list(&values, 0);
  return retval;
}

c_fn long profile_get_relation_names(profile_t profile, const char * * names, char * * * ret_names) {
  errcode_t retval;
  void * state;
  char * name;
  struct profile_string_list values;
  if ((retval = profile_iterator_create(profile, names, 1 | 4, &state)))
    return retval;
  if ((retval = init_list(&values)))
    return retval;
  do {
    if ((retval = profile_iterator(&state, &name, ((void *)0))))
      goto cleanup;
    if (name && !is_list_member(&values, name))
      add_to_list(&values, name);
    free(name);
  } while (state);
  end_list(&values, ret_names);
  return 0;
  cleanup:
  end_list(&values, 0);
  return retval;
}

c_struct profile_iterator {
  prf_magic_t magic;
  profile_t profile;
  void * idata;
};

c_fn long profile_iterator_create(profile_t profile, const char *const * names, int flags, void * * ret_iter) {
  struct profile_iterator * iter;
  errcode_t retval;
  *ret_iter = ((void *)0);
  if (!profile)
    return (-1429577704L);
  iter = malloc((sizeof((*iter))));
  if (iter == ((void *)0))
    return 12;
  iter->magic = (-1429577719L);
  iter->profile = profile;
  if (profile->vt) {
    if (!profile->vt->iterator_create)
      retval = (-1429577695L);
    else
      retval = profile->vt->iterator_create(profile->cbdata, names, flags, &iter->idata);
  } else {
    retval = profile_node_iterator_create(profile, names, flags, &iter->idata);
  }
  if (retval) {
    free(iter);
    return retval;
  }
  *ret_iter = iter;
  return 0;
}

c_fn void profile_iterator_free(void * * iter_p) {
  struct profile_iterator * iter;
  profile_t profile;
  if (!iter_p)
    return;
  iter = *iter_p;
  if (!iter || iter->magic != (-1429577719L))
    return;
  profile = iter->profile;
  if (profile->vt)
    profile->vt->iterator_free(profile->cbdata, iter->idata);
  else
    profile_node_iterator_free(&iter->idata);
  free(iter);
  *iter_p = ((void *)0);
}

c_fn static errcode_t set_results(const char * name, const char * value, char * * ret_name, char * * ret_value) {
  char * name_copy = ((void *)0);
  char * value_copy = ((void *)0);
  if (ret_name && name) {
    name_copy = strdup(name);
    if (name_copy == ((void *)0))
      goto oom;
  }
  if (ret_value && value) {
    value_copy = strdup(value);
    if (value_copy == ((void *)0))
      goto oom;
  }
  if (ret_name)
    *ret_name = name_copy;
  if (ret_value)
    *ret_value = value_copy;
  return 0;
  oom:
  free(name_copy);
  free(value_copy);
  return 12;
}

c_fn long profile_iterator(void * * iter_p, char * * ret_name, char * * ret_value) {
  char * name;
  char * value;
  errcode_t retval;
  struct profile_iterator * iter = *iter_p;
  profile_t profile;
  if (ret_name)
    *ret_name = ((void *)0);
  if (ret_value)
    *ret_value = ((void *)0);
  if (iter == ((void *)0) || iter->magic != (-1429577719L))
    return (-1429577719L);
  profile = iter->profile;
  if (profile->vt) {
    retval = profile->vt->iterator(profile->cbdata, iter->idata, &name, &value);
    if (retval)
      return retval;
    if (name == ((void *)0)) {
      profile->vt->iterator_free(profile->cbdata, iter->idata);
      free(iter);
      *iter_p = ((void *)0);
    }
    retval = set_results(name, value, ret_name, ret_value);
    if (name)
      profile->vt->free_string(profile->cbdata, name);
    if (value)
      profile->vt->free_string(profile->cbdata, value);
    return retval;
  }
  retval = profile_node_iterator(&iter->idata, 0, &name, &value);
  if (iter->idata == ((void *)0)) {
    free(iter);
    *iter_p = ((void *)0);
  }
  if (retval)
    return retval;
  return set_results(name, value, ret_name, ret_value);
}

c_fn void profile_release_string(char * str) {
  free(str);
}

c_tu_end sourceTU

end Krb5.UtilProfile.ProfGet
