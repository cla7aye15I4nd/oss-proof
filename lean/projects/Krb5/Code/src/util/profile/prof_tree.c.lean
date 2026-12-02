import C99.DSL

set_option maxRecDepth 2000000
set_option maxHeartbeats 0

namespace Krb5.UtilProfile.ProfTree

open C99

c_tu_begin sourceTU "src/util/profile/prof_tree.c"


c_pp "extern void __assert_fail(const char *, const char *, unsigned int, const char *) __attribute__((nothrow, cold, noreturn));"
c_proto extern void __assert_fail(const char * __assertion, const char * __file, unsigned int __line, const char * __function);

c_proto extern _Bool __assert_single_arg(_Bool arg0);

c_typedef unsigned long size_t;

c_pp "extern void * memcpy(void *restrict, const void *restrict, size_t) __attribute__((nothrow, nonnull(1, 2)));"
c_proto extern void * memcpy(void * __dest, const void * __src, size_t __n);

c_pp "extern void * memset(void *, int, size_t) __attribute__((nothrow, nonnull(1)));"
c_proto extern void * memset(void * __s, int __c, size_t __n);

c_pp "extern int strcmp(const char *, const char *) __attribute__((nothrow, pure, nonnull(1, 2)));"
c_proto extern int strcmp(const char * __s1, const char * __s2);

c_pp "extern char * strdup(const char *) __attribute__((nothrow, malloc, nonnull(1)));"
c_proto extern char * strdup(const char * __s);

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

c_proto void profile_free_node(struct profile_node * relation);

c_proto errcode_t profile_create_node(const char * name, const char * value, struct profile_node * * ret_node);

c_proto struct profile_node * profile_copy_node(struct profile_node * oldnode);

c_proto errcode_t profile_verify_node(struct profile_node * node);

c_proto errcode_t profile_add_node(struct profile_node * section, const char * name, const char * value, int check_final, struct profile_node * * ret_node);

c_proto errcode_t profile_make_node_final(struct profile_node * node);

c_proto int profile_is_node_final(struct profile_node * node);

c_proto const char * profile_get_node_name(struct profile_node * node);

c_proto const char * profile_get_node_value(struct profile_node * node);

c_proto errcode_t profile_find_node(struct profile_node * section, const char * name, const char * value, int section_flag, void * * state, struct profile_node * * node);

c_proto errcode_t profile_find_node_relation(struct profile_node * section, const char * name, void * * state, char * * ret_name, char * * value, int * ret_final);

c_proto errcode_t profile_find_node_subsection(struct profile_node * section, const char * name, void * * state, char * * ret_name, struct profile_node * * subsection);

c_proto errcode_t profile_get_node_parent(struct profile_node * section, struct profile_node * * parent);

c_proto errcode_t profile_node_iterator_create(profile_t profile, const char *const * names, int flags, void * * ret_iter);

c_proto void profile_node_iterator_free(void * * iter_p);

c_proto errcode_t profile_node_iterator(void * * iter_p, struct profile_node * * ret_node, char * * ret_name, char * * ret_value);

c_proto errcode_t profile_remove_node(struct profile_node * node);

c_proto errcode_t profile_set_relation_value(struct profile_node * node, const char * new_value);

c_proto errcode_t profile_rename_node(struct profile_node * node, const char * new_name);

c_proto errcode_t profile_update_file_data_locked(prf_data_t data, char * * ret_modspec);

c_struct profile_node {
  errcode_t magic;
  char * name;
  char * value;
  int group_level;
  unsigned int final : 1;
  unsigned int deleted : 1;
  struct profile_node * first_child;
  struct profile_node * parent;
  struct profile_node * next;
  struct profile_node * prev;
};

c_fn void profile_free_node(struct profile_node * node) {
  struct profile_node * child;
  struct profile_node * next;
  if (node->magic != (-1429577727L))
    return;
  if (node->name)
    free(node->name);
  if (node->value)
    free(node->value);
  for (child = node->first_child; child; child = next) {
    next = child->next;
    profile_free_node(child);
  }
  node->magic = 0;
  free(node);
}

c_fn errcode_t profile_create_node(const char * name, const char * value, struct profile_node * * ret_node) {
  struct profile_node * new;
  new = malloc((sizeof(struct profile_node)));
  if (!new)
    return 12;
  memset(new, 0, (sizeof(struct profile_node)));
  new->magic = (-1429577727L);
  new->name = strdup(name);
  if (new->name == 0) {
    profile_free_node(new);
    return 12;
  }
  if (value) {
    new->value = strdup(value);
    if (new->value == 0) {
      profile_free_node(new);
      return 12;
    }
  }
  *ret_node = new;
  return 0;
}

c_fn struct profile_node * profile_copy_node(struct profile_node * oldnode) {
  struct profile_node * node = ((void *)0);
  struct profile_node * p;
  struct profile_node * q;
  struct profile_node * * nextp;
  struct profile_node * last;
  if (oldnode->magic != (-1429577727L))
    return ((void *)0);
  node = calloc(1, (sizeof((*node))));
  node->magic = (-1429577727L);
  node->name = strdup(oldnode->name);
  if (node->name == ((void *)0))
    goto errout;
  if (oldnode->value != ((void *)0)) {
    node->value = strdup(oldnode->value);
    if (oldnode->value == ((void *)0))
      goto errout;
  }
  node->group_level = oldnode->group_level;
  node->final = oldnode->final;
  node->deleted = oldnode->deleted;
  nextp = &node->first_child;
  last = ((void *)0);
  for (p = oldnode->first_child; p != ((void *)0); p = p->next) {
    q = profile_copy_node(p);
    if (q == ((void *)0))
      goto errout;
    q->parent = node;
    q->prev = last;
    last = q;
    *nextp = q;
    nextp = &q->next;
  }
  return node;
  errout:
  profile_free_node(node);
  return ((void *)0);
}

c_fn errcode_t profile_verify_node(struct profile_node * node) {
  struct profile_node * p;
  struct profile_node * last;
  errcode_t retval;
  if ((node)->magic != (-1429577727L))
    return (-1429577727L);
  ;
  if (node->value && node->first_child)
    return (-1429577723L);
  last = 0;
  for (p = node->first_child; p; last = p, p = p->next) {
    if (p->prev != last)
      return (-1429577722L);
    if (last && (last->next != p))
      return (-1429577722L);
    if (node->group_level + 1 != p->group_level)
      return (-1429577721L);
    if (p->parent != node)
      return (-1429577720L);
    retval = profile_verify_node(p);
    if (retval)
      return retval;
  }
  return 0;
}

c_fn errcode_t profile_add_node(struct profile_node * section, const char * name, const char * value, int check_final, struct profile_node * * ret_node) {
  errcode_t retval;
  struct profile_node * p;
  struct profile_node * last;
  struct profile_node * new;
  if ((section)->magic != (-1429577727L))
    return (-1429577727L);
  ;
  if (section->value)
    return (-1429577724L);
  for (p = section->first_child, last = 0; p; last = p, p = p->next) {
    int cmp;
    cmp = strcmp(p->name, name);
    if (cmp > 0) {
      break;
    } else
      if (value == ((void *)0) && cmp == 0 && p->value == ((void *)0) && p->deleted != 1) {
        if (ret_node)
          *ret_node = p;
        return 0;
      } else
        if (check_final && cmp == 0 && p->final) {
          if (ret_node)
            *ret_node = ((void *)0);
          return 0;
        }
  }
  retval = profile_create_node(name, value, &new);
  if (retval)
    return retval;
  new->group_level = section->group_level + 1;
  new->deleted = 0;
  new->parent = section;
  new->prev = last;
  new->next = p;
  if (p)
    p->prev = new;
  if (last)
    last->next = new;
  else
    section->first_child = new;
  if (ret_node)
    *ret_node = new;
  return 0;
}

c_fn errcode_t profile_make_node_final(struct profile_node * node) {
  if ((node)->magic != (-1429577727L))
    return (-1429577727L);
  ;
  node->final = 1;
  return 0;
}

c_fn int profile_is_node_final(struct profile_node * node) {
  return (node->final != 0);
}

c_fn const char * profile_get_node_name(struct profile_node * node) {
  return node->name;
}

c_fn const char * profile_get_node_value(struct profile_node * node) {
  return node->value;
}

c_fn errcode_t profile_find_node(struct profile_node * section, const char * name, const char * value, int section_flag, void * * state, struct profile_node * * node) {
  struct profile_node * p;
  if ((section)->magic != (-1429577727L))
    return (-1429577727L);
  ;
  p = *state;
  if (p) {
    if ((p)->magic != (-1429577727L))
      return (-1429577727L);
    ;
  } else
    p = section->first_child;
  for (; p; p = p->next) {
    if (name && (strcmp(p->name, name)))
      continue;
    if (section_flag) {
      if (p->value)
        continue;
    } else {
      if (!p->value)
        continue;
      if (value && (strcmp(p->value, value)))
        continue;
    }
    if (p->deleted)
      continue;
    if (node)
      *node = p;
    break;
  }
  if (p == 0) {
    *state = 0;
    return section_flag ? (-1429577726L) : (-1429577725L);
  }
  for (p = p->next; p; p = p->next) {
    if (name && (strcmp(p->name, name)))
      continue;
    if (section_flag) {
      if (p->value)
        continue;
    } else {
      if (!p->value)
        continue;
      if (value && (strcmp(p->value, value)))
        continue;
    }
    if (p->deleted)
      continue;
    break;
  }
  *state = p;
  return 0;
}

c_fn errcode_t profile_find_node_relation(struct profile_node * section, const char * name, void * * state, char * * ret_name, char * * value, int * ret_final) {
  struct profile_node * p;
  errcode_t retval;
  retval = profile_find_node(section, name, 0, 0, state, &p);
  if (retval)
    return retval;
  if (p) {
    if (value)
      *value = p->value;
    if (ret_name)
      *ret_name = p->name;
    if (ret_final)
      *ret_final = p->final;
  }
  return 0;
}

c_fn errcode_t profile_find_node_subsection(struct profile_node * section, const char * name, void * * state, char * * ret_name, struct profile_node * * subsection) {
  struct profile_node * p;
  errcode_t retval;
  retval = profile_find_node(section, name, 0, 1, state, &p);
  if (retval)
    return retval;
  if (p) {
    if (subsection)
      *subsection = p;
    if (ret_name)
      *ret_name = p->name;
  }
  return 0;
}

c_fn errcode_t profile_get_node_parent(struct profile_node * section, struct profile_node * * parent) {
  *parent = section->parent;
  return 0;
}

c_struct profile_node_iterator {
  prf_magic_t magic;
  int flags;
  const char *const * names;
  const char * name;
  prf_file_t file;
  int file_serial;
  int done_idx;
  struct profile_node * node;
  int num;
};

c_fn errcode_t profile_node_iterator_create(profile_t profile, const char *const * names, int flags, void * * ret_iter) {
  struct profile_node_iterator * iter;
  int done_idx = 0;
  if (profile == 0)
    return (-1429577704L);
  if (profile->magic != (-1429577710L))
    return (-1429577710L);
  if (!names)
    return (-1429577705L);
  if (!(flags & 1)) {
    if (!names[0])
      return (-1429577705L);
    done_idx = 1;
  }
  iter = malloc((sizeof((*iter))));
  if (iter == ((void *)0))
    return 12;
  iter->magic = (-1429577694L);
  iter->names = names;
  iter->flags = flags;
  iter->file = profile->first_file;
  iter->done_idx = done_idx;
  iter->node = 0;
  iter->num = 0;
  *ret_iter = iter;
  return 0;
}

c_fn void profile_node_iterator_free(void * * iter_p) {
  struct profile_node_iterator * iter;
  if (!iter_p)
    return;
  iter = *iter_p;
  if (!iter || iter->magic != (-1429577694L))
    return;
  free(iter);
  *iter_p = 0;
}

c_fn errcode_t profile_node_iterator(void * * iter_p, struct profile_node * * ret_node, char * * ret_name, char * * ret_value) {
  struct profile_node_iterator * iter = *iter_p;
  struct profile_node * section;
  struct profile_node * p;
  const char *const * cpp;
  errcode_t retval;
  int skip_num = 0;
  if (!iter || iter->magic != (-1429577694L))
    return (-1429577694L);
  if (iter->file && iter->file->magic != (-1429577703L))
    return (-1429577703L);
  if (iter->file && iter->file->data->magic != (-1429577698L))
    return (-1429577698L);
  if (iter->file)
    k5_mutex_lock(&iter->file->data->lock);
  if (iter->node && (iter->file->data->upd_serial != iter->file_serial)) {
    iter->flags &= ~256;
    skip_num = iter->num;
    iter->node = 0;
  }
  if (iter->node && iter->node->magic != (-1429577727L)) {
    if (iter->file)
      k5_mutex_unlock(&iter->file->data->lock);
    return (-1429577727L);
  }
  get_new_file:
  if (iter->node == 0) {
    if (iter->file == 0 || (iter->flags & 256)) {
      if (iter->file)
        k5_mutex_unlock(&iter->file->data->lock);
      profile_node_iterator_free(iter_p);
      if (ret_node)
        *ret_node = 0;
      if (ret_name)
        *ret_name = 0;
      if (ret_value)
        *ret_value = 0;
      return 0;
    }
    if ((retval = profile_update_file_data_locked((iter->file)->data, ((void *)0)))) {
      k5_mutex_unlock(&iter->file->data->lock);
      if (retval == 2 || retval == 13) {
        iter->file = iter->file->next;
        if (iter->file)
          k5_mutex_lock(&iter->file->data->lock);
        skip_num = 0;
        retval = 0;
        goto get_new_file;
      } else {
        profile_node_iterator_free(iter_p);
        return retval;
      }
    }
    iter->file_serial = iter->file->data->upd_serial;
    section = iter->file->data->root;
    ((void)(sizeof((__assert_single_arg(section != ((void *)0))))), __c_stmt_expr({ if (section != ((void *)0)) { } else __assert_fail("section != NULL", "prof_tree.c", 585, __PRETTY_FUNCTION__); }));
    for (cpp = iter->names; cpp[iter->done_idx]; cpp++) {
      for (p = section->first_child; p; p = p->next) {
        if (!strcmp(p->name, *cpp) && !p->value && !p->deleted)
          break;
      }
      if (!p) {
        section = 0;
        break;
      }
      section = p;
      if (p->final)
        iter->flags |= 256;
    }
    if (!section) {
      k5_mutex_unlock(&iter->file->data->lock);
      iter->file = iter->file->next;
      if (iter->file)
        k5_mutex_lock(&iter->file->data->lock);
      skip_num = 0;
      goto get_new_file;
    }
    iter->name = *cpp;
    iter->node = section->first_child;
  }
  for (p = iter->node; p; p = p->next) {
    if (iter->name && strcmp(p->name, iter->name))
      continue;
    if ((iter->flags & 2) && p->value)
      continue;
    if ((iter->flags & 4) && !p->value)
      continue;
    if (skip_num > 0) {
      skip_num.-;
      continue;
    }
    if (p->deleted)
      continue;
    if (p->final)
      iter->flags |= 256;
    break;
  }
  iter->num++;
  if (!p) {
    k5_mutex_unlock(&iter->file->data->lock);
    iter->file = iter->file->next;
    if (iter->file)
      k5_mutex_lock(&iter->file->data->lock);
    iter->node = 0;
    skip_num = 0;
    goto get_new_file;
  }
  k5_mutex_unlock(&iter->file->data->lock);
  if ((iter->node = p->next) == ((void *)0))
    iter->file = iter->file->next;
  if (ret_node)
    *ret_node = p;
  if (ret_name)
    *ret_name = p->name;
  if (ret_value)
    *ret_value = p->value;
  return 0;
}

c_fn errcode_t profile_remove_node(struct profile_node * node) {
  if ((node)->magic != (-1429577727L))
    return (-1429577727L);
  ;
  if (node->parent == 0)
    return (-1429577717L);
  node->deleted = 1;
  return 0;
}

c_fn errcode_t profile_set_relation_value(struct profile_node * node, const char * new_value) {
  char * cp;
  if ((node)->magic != (-1429577727L))
    return (-1429577727L);
  ;
  if (!node->value)
    return (-1429577718L);
  cp = strdup(new_value);
  if (!cp)
    return 12;
  free(node->value);
  node->value = cp;
  return 0;
}

c_fn errcode_t profile_rename_node(struct profile_node * node, const char * new_name) {
  char * new_string;
  struct profile_node * p;
  struct profile_node * last;
  if ((node)->magic != (-1429577727L))
    return (-1429577727L);
  ;
  if (strcmp(new_name, node->name) == 0)
    return 0;
  new_string = strdup(new_name);
  if (!new_string)
    return 12;
  for (p = node->parent->first_child, last = 0; p; last = p, p = p->next) {
    if (strcmp(p->name, new_name) > 0)
      break;
  }
  if ((p != node) && (last != node)) {
    if (node->prev)
      node->prev->next = node->next;
    else
      node->parent->first_child = node->next;
    if (node->next)
      node->next->prev = node->prev;
    if (p)
      p->prev = node;
    if (last)
      last->next = node;
    else
      node->parent->first_child = node;
    node->next = p;
    node->prev = last;
  }
  free(node->name);
  node->name = new_string;
  return 0;
}

c_tu_end sourceTU

end Krb5.UtilProfile.ProfTree
