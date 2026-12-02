import C99.DSL

set_option maxRecDepth 2000000
set_option maxHeartbeats 0

namespace Krb5.UtilProfile.ProfParse

open C99

c_tu_begin sourceTU "src/util/profile/prof_parse.c"


c_pp "extern void __assert_fail(const char *, const char *, unsigned int, const char *) __attribute__((nothrow, cold, noreturn));"
c_proto extern void __assert_fail(const char * __assertion, const char * __file, unsigned int __line, const char * __function);

c_proto extern _Bool __assert_single_arg(_Bool arg0);

c_typedef unsigned long size_t;

c_pp "extern void * memcpy(void *restrict, const void *restrict, size_t) __attribute__((nothrow, nonnull(1, 2)));"
c_proto extern void * memcpy(void * __dest, const void * __src, size_t __n);

c_pp "extern int strcmp(const char *, const char *) __attribute__((nothrow, pure, nonnull(1, 2)));"
c_proto extern int strcmp(const char * __s1, const char * __s2);

c_pp "extern int strncmp(const char *, const char *, size_t) __attribute__((nothrow, pure, nonnull(1, 2)));"
c_proto extern int strncmp(const char * __s1, const char * __s2, size_t __n);

c_pp "extern char * strdup(const char *) __attribute__((nothrow, malloc, nonnull(1)));"
c_proto extern char * strdup(const char * __s);

c_pp "extern char * strchr(const char *, int) __attribute__((nothrow, pure, nonnull(1)));"
c_proto extern char * strchr(const char * __s, int __c);

c_pp "extern unsigned long strlen(const char *) __attribute__((nothrow, pure, nonnull(1)));"
c_proto extern unsigned long strlen(const char * __s);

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

c_pp "extern int fclose(FILE *) __attribute__((nonnull(1)));"
c_proto extern int fclose(FILE * __stream);

c_pp "extern FILE * fopen(const char *restrict, const char *restrict) __attribute__((malloc));"
c_proto extern FILE * fopen(const char * __filename, const char * __modes);

c_pp "extern int fprintf(FILE *restrict, const char *restrict, ...) __attribute__((nonnull(1)));"
c_proto extern int fprintf(FILE * __stream, const char * __format, ...);

c_pp "extern int asprintf(char **restrict, const char *restrict, ...) __attribute__((nothrow));"
c_proto extern int asprintf(char * * __ptr, const char * __fmt, ...);

c_pp "extern char * fgets(char *restrict, int, FILE *restrict) __attribute__((nonnull(3)));"
c_proto extern char * fgets(char * __s, int __n, FILE * __stream);

c_pp "extern int fputs(const char *restrict, FILE *restrict) __attribute__((nonnull(2)));"
c_proto extern int fputs(const char * __s, FILE * __stream);

c_pp "extern int feof(FILE *) __attribute__((nothrow, nonnull(1)));"
c_proto extern int feof(FILE * __stream);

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

c_proto int k5_dir_filenames(const char * dirname, char * * * fnames_out);

c_proto void k5_free_filenames(char * * fnames);

c_typedef long errcode_t;

c_fwd struct profile_node;

c_proto errcode_t profile_parse_file(FILE * f, struct profile_node * * root, char * * ret_modspec);

c_proto errcode_t profile_process_directory(const char * dirname, struct profile_node * * root);

c_proto errcode_t profile_write_tree_file(struct profile_node * root, FILE * dstfile);

c_proto errcode_t profile_write_tree_to_buffer(struct profile_node * root, char * * buf);

c_proto void profile_free_node(struct profile_node * relation);

c_proto errcode_t profile_create_node(const char * name, const char * value, struct profile_node * * ret_node);

c_proto errcode_t profile_add_node(struct profile_node * section, const char * name, const char * value, int check_final, struct profile_node * * ret_node);

c_proto errcode_t profile_make_node_final(struct profile_node * node);

c_proto int profile_is_node_final(struct profile_node * node);

c_proto errcode_t profile_find_node_relation(struct profile_node * section, const char * name, void * * state, char * * ret_name, char * * value, int * ret_final);

c_proto errcode_t profile_find_node_subsection(struct profile_node * section, const char * name, void * * state, char * * ret_name, struct profile_node * * subsection);

c_proto errcode_t profile_get_node_parent(struct profile_node * section, struct profile_node * * parent);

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

c_struct parse_state {
  int state;
  int group_level;
  int discard;
  struct profile_node * root_section;
  struct profile_node * current_section;
};

c_proto static errcode_t parse_file(FILE * f, struct parse_state * state, char * * ret_modspec);

c_fn static char * skip_over_blanks(char * cp) {
  while (*cp && ((*__ctype_b_loc())[(int)(((int)(*cp)))] & (unsigned short)_ISspace))
    cp++;
  return cp;
}

c_fn static void strip_line(char * line) {
  char * p = line + strlen(line);
  while (p > line && (p[-1] == '\x0a' || p[-1] == '\x0d'))
    *.-p = 0;
}

c_fn static void parse_quoted_string(char * str) {
  char * to;
  char * from;
  for (to = from = str; *from && *from != '"'; to++, from++) {
    if (*from == '\x5c' && *(from + 1) != '\x00') {
      from++;
      switch (*from) {
      case 'n':
        *to = '\x0a';
      break;
      case 't':
        *to = '\x09';
      break;
      case 'b':
        *to = '\x08';
      break;
      default:
        *to = *from;
      }
      continue;
    }
    *to = *from;
  }
  *to = '\x00';
}

c_fn static errcode_t parse_std_line(char * line, struct parse_state * state) {
  char * cp;
  char ch;
  char * tag;
  char * value;
  char * p;
  errcode_t retval;
  struct profile_node * node;
  int do_subsection = 0;
  if (*line == 0)
    return 0;
  cp = skip_over_blanks(line);
  if (cp[0] == ';' || cp[0] == '#')
    return 0;
  strip_line(cp);
  ch = *cp;
  if (ch == 0)
    return 0;
  if (ch == '[') {
    if (state->group_level > 1)
      return (-1429577715L);
    cp++;
    p = strchr(cp, ']');
    if (p == ((void *)0))
      return (-1429577714L);
    *p = '\x00';
    retval = profile_add_node(state->root_section, cp, ((void *)0), 0, &state->current_section);
    if (retval)
      return retval;
    state->group_level = 1;
    state->discard = profile_is_node_final(state->current_section) ? 1 : 0;
    cp = p + 1;
    if (*cp == '*') {
      profile_make_node_final(state->current_section);
      cp++;
    }
    cp = skip_over_blanks(cp);
    if (*cp)
      return (-1429577714L);
    return 0;
  }
  if (ch == '}') {
    if (state->group_level < 2)
      return (-1429577712L);
    if (*(cp + 1) == '*')
      profile_make_node_final(state->current_section);
    state->group_level.-;
    if (state->group_level < state->discard)
      state->discard = 0;
    if (!state->discard) {
      retval = profile_get_node_parent(state->current_section, &state->current_section);
      if (retval)
        return retval;
    }
    return 0;
  }
  tag = cp;
  cp = strchr(cp, '=');
  if (!cp)
    return (-1429577713L);
  if (cp == tag)
    return (-1429577713L);
  *cp = '\x00';
  p = tag;
  while (p < cp && !((*__ctype_b_loc())[(int)(((int)*p))] & (unsigned short)_ISspace))
    p++;
  if (p < cp) {
    *p++ = 0;
    while (p < cp) {
      if (!((*__ctype_b_loc())[(int)(((int)*p))] & (unsigned short)_ISspace))
        return (-1429577713L);
      p++;
    }
  }
  cp = skip_over_blanks(cp + 1);
  value = cp;
  if (value[0] == '"') {
    value++;
    parse_quoted_string(value);
  } else
    if (value[0] == 0) {
      do_subsection++;
      state->state = 3;
    } else
      if (value[0] == '{' && *(skip_over_blanks(value + 1)) == 0)
        do_subsection++;
      else {
        cp = value + strlen(value) - 1;
        while ((cp > value) && ((*__ctype_b_loc())[(int)(((int)(*cp)))] & (unsigned short)_ISspace))
          *cp.- = 0;
      }
  if (do_subsection) {
    p = strchr(tag, '*');
    if (p)
      *p = '\x00';
    state->group_level++;
    if (!state->discard) {
      retval = profile_add_node(state->current_section, tag, ((void *)0), 0, &state->current_section);
      if (retval)
        return retval;
      if (profile_is_node_final(state->current_section))
        state->discard = state->group_level;
      if (p)
        profile_make_node_final(state->current_section);
    }
    return 0;
  }
  p = strchr(tag, '*');
  if (p)
    *p = '\x00';
  if (!state->discard) {
    profile_add_node(state->current_section, tag, value, 1, &node);
    if (p && node)
      profile_make_node_final(node);
  }
  return 0;
}

c_fn static errcode_t parse_include_file(const char * filename, struct profile_node * root_section) {
  FILE * fp;
  errcode_t retval = 0;
  struct parse_state state;
  state.state = 1;
  state.group_level = state.discard = 0;
  state.root_section = root_section;
  state.current_section = ((void *)0);
  fp = fopen(filename, "r");
  if (fp == ((void *)0))
    return (-1429577697L);
  retval = parse_file(fp, &state, ((void *)0));
  fclose(fp);
  return retval;
}

c_fn static int valid_name(const char * filename) {
  const char * p;
  size_t len = strlen(filename);
  if (*filename == '.')
    return 0;
  if (len >= 5 && !strcmp(filename + len - 5, ".conf"))
    return 1;
  for (p = filename; *p != '\x00'; p++) {
    if (!((*__ctype_b_loc())[(int)(((unsigned char)*p))] & (unsigned short)_ISalnum) && *p != '-' && *p != '_')
      return 0;
  }
  return 1;
}

c_fn static errcode_t parse_include_dir(const char * dirname, struct profile_node * root_section) {
  errcode_t retval = 0;
  char * * fnames;
  char * pathname;
  int i;
  if (k5_dir_filenames(dirname, &fnames) != 0)
    return (-1429577696L);
  for (i = 0; fnames != ((void *)0) && fnames[i] != ((void *)0); i++) {
    if (!valid_name(fnames[i]))
      continue;
    if (asprintf(&pathname, "%s/%s", dirname, fnames[i]) < 0) {
      retval = 12;
      break;
    }
    retval = parse_include_file(pathname, root_section);
    free(pathname);
    if (retval)
      break;
  }
  k5_free_filenames(fnames);
  return retval;
}

c_fn static errcode_t parse_line(char * line, struct parse_state * state, char * * ret_modspec) {
  char * cp;
  if (strncmp(line, "include", 7) == 0 && ((*__ctype_b_loc())[(int)((line[7]))] & (unsigned short)_ISspace)) {
    cp = skip_over_blanks(line + 7);
    strip_line(cp);
    return parse_include_file(cp, state->root_section);
  }
  if (strncmp(line, "includedir", 10) == 0 && ((*__ctype_b_loc())[(int)((line[10]))] & (unsigned short)_ISspace)) {
    cp = skip_over_blanks(line + 10);
    strip_line(cp);
    return parse_include_dir(cp, state->root_section);
  }
  switch (state->state) {
  case 1:
    if (strncmp(line, "module", 6) == 0 && ((*__ctype_b_loc())[(int)((line[6]))] & (unsigned short)_ISspace)) {
      if (ret_modspec) {
        cp = skip_over_blanks(line + 6);
        strip_line(cp);
        *ret_modspec = strdup(cp);
        if (!*ret_modspec)
          return 12;
      }
      return (-1429577693L);
    }
  if (line[0] != '[')
    return 0;
  state->state = 2;
  case 2:
    return parse_std_line(line, state);
  case 3:
    cp = skip_over_blanks(line);
  if (*cp != '{')
    return (-1429577711L);
  state->state = 2;
  }
  return 0;
}

c_fn static errcode_t parse_file(FILE * f, struct parse_state * state, char * * ret_modspec) {
  char * bptr;
  errcode_t retval;
  bptr = malloc(2048);
  if (!bptr)
    return 12;
  while (!feof(f)) {
    if (fgets(bptr, 2048, f) == ((void *)0))
      break;
    retval = parse_line(bptr, state, ret_modspec);
    if (retval) {
      free(bptr);
      return retval;
    }
  }
  free(bptr);
  return 0;
}

c_fn errcode_t profile_parse_file(FILE * f, struct profile_node * * root, char * * ret_modspec) {
  struct parse_state state;
  errcode_t retval;
  *root = ((void *)0);
  state.state = 1;
  state.group_level = state.discard = 0;
  state.current_section = ((void *)0);
  retval = profile_create_node("(root)", 0, &state.root_section);
  if (retval)
    return retval;
  retval = parse_file(f, &state, ret_modspec);
  if (retval) {
    profile_free_node(state.root_section);
    return retval;
  }
  *root = state.root_section;
  return 0;
}

c_fn errcode_t profile_process_directory(const char * dirname, struct profile_node * * root) {
  errcode_t retval;
  struct profile_node * node;
  *root = ((void *)0);
  retval = profile_create_node("(root)", 0, &node);
  if (retval)
    return retval;
  retval = parse_include_dir(dirname, node);
  if (retval) {
    profile_free_node(node);
    return retval;
  }
  *root = node;
  return 0;
}

c_fn static int need_double_quotes(char * str) {
  if (!str)
    return 0;
  if (str[0] == '\x00')
    return 1;
  if (((*__ctype_b_loc())[(int)(((int)(*str)))] & (unsigned short)_ISspace) || ((*__ctype_b_loc())[(int)(((int)(*(str + strlen(str) - 1))))] & (unsigned short)_ISspace))
    return 1;
  if (strchr(str, '\x0a') || strchr(str, '\x09') || strchr(str, '\x08'))
    return 1;
  return 0;
}

c_fn static void output_quoted_string(char * str, void (*cb)(const char *, void *), void * data) {
  char ch;
  char buf[2];
  cb("\"", data);
  if (!str) {
    cb("\"", data);
    return;
  }
  buf[1] = 0;
  while ((ch = *str++)) {
    switch (ch) {
    case '\x5c':
      cb("\\\\", data);
    break;
    case '\x0a':
      cb("\\n", data);
    break;
    case '\x09':
      cb("\\t", data);
    break;
    case '\x08':
      cb("\\b", data);
    break;
    default:
      buf[0] = ch;
    cb(buf, data);
    break;
    }
  }
  cb("\"", data);
}

c_fn static void dump_profile(struct profile_node * root, int level, void (*cb)(const char *, void *), void * data) {
  int i;
  int final;
  struct profile_node * p;
  void * iter;
  long retval;
  char * name;
  char * value;
  iter = 0;
  do {
    retval = profile_find_node_relation(root, 0, &iter, &name, &value, &final);
    if (retval)
      break;
    for (i = 0; i < level; i++)
      cb("\x09", data);
    cb(name, data);
    cb(final ? "*" : "", data);
    cb(" = ", data);
    if (need_double_quotes(value))
      output_quoted_string(value, cb, data);
    else
      cb(value, data);
    cb("\x0a", data);
  } while (iter != 0);
  iter = 0;
  do {
    retval = profile_find_node_subsection(root, 0, &iter, &name, &p);
    if (retval)
      break;
    if (level == 0) {
      cb("[", data);
      cb(name, data);
      cb("]", data);
      cb(profile_is_node_final(p) ? "*" : "", data);
      cb("\x0a", data);
      dump_profile(p, level + 1, cb, data);
      cb("\x0a", data);
    } else {
      for (i = 0; i < level; i++)
        cb("\x09", data);
      cb(name, data);
      cb(" = {", data);
      cb("\x0a", data);
      dump_profile(p, level + 1, cb, data);
      for (i = 0; i < level; i++)
        cb("\x09", data);
      cb("}", data);
      cb(profile_is_node_final(p) ? "*" : "", data);
      cb("\x0a", data);
    }
  } while (iter != 0);
}

c_fn static void dump_profile_to_file_cb(const char * str, void * data) {
  fputs(str, data);
}

c_fn errcode_t profile_write_tree_file(struct profile_node * root, FILE * dstfile) {
  dump_profile(root, 0, dump_profile_to_file_cb, dstfile);
  return 0;
}

c_struct prof_buf {
  char * base;
  size_t cur;
  size_t max;
  int err;
};

c_fn static void add_data_to_buffer(struct prof_buf * b, const void * d, size_t len) {
  if (b->err)
    return;
  if (b->max - b->cur < len) {
    size_t newsize;
    char * newptr;
    newsize = b->max + (b->max >> 1) + len + 1024;
    newptr = realloc(b->base, newsize);
    if (newptr == ((void *)0)) {
      b->err = 1;
      return;
    }
    b->base = newptr;
    b->max = newsize;
  }
  memcpy(b->base + b->cur, d, len);
  b->cur += len;
}

c_fn static void dump_profile_to_buffer_cb(const char * str, void * data) {
  add_data_to_buffer((struct prof_buf *)data, str, strlen(str));
}

c_fn errcode_t profile_write_tree_to_buffer(struct profile_node * root, char * * buf) {
  struct prof_buf prof_buf = { 0, 0, 0, 0 };
  dump_profile(root, 0, dump_profile_to_buffer_cb, &prof_buf);
  if (prof_buf.err) {
    *buf = ((void *)0);
    return 12;
  }
  add_data_to_buffer(&prof_buf, "", 1);
  if (prof_buf.max - prof_buf.cur > (prof_buf.max >> 3)) {
    char * newptr = realloc(prof_buf.base, prof_buf.cur);
    if (newptr)
      prof_buf.base = newptr;
  }
  *buf = prof_buf.base;
  return 0;
}

c_tu_end sourceTU

end Krb5.UtilProfile.ProfParse
