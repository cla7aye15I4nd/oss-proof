import C99.DSL

set_option maxRecDepth 2000000
set_option maxHeartbeats 0

namespace Krb5.UtilEt.ErrorMessage

open C99

c_tu_begin sourceTU "src/util/et/error_message.c"


c_pp "extern void __assert_fail(const char *, const char *, unsigned int, const char *) __attribute__((nothrow, cold, noreturn));"
c_proto extern void __assert_fail(const char * __assertion, const char * __file, unsigned int __line, const char * __function);

c_proto extern _Bool __assert_single_arg(_Bool arg0);

c_typedef unsigned long size_t;

c_pp "extern void * memcpy(void *restrict, const void *restrict, size_t) __attribute__((nothrow, nonnull(1, 2)));"
c_proto extern void * memcpy(void * __dest, const void * __src, size_t __n);

c_pp "extern char * strerror(int) __attribute__((nothrow));"
c_proto extern char * strerror(int __errnum);

c_pp "extern size_t strlcpy(char *restrict, const char *restrict, size_t) __attribute__((nothrow, nonnull(1, 2)));"
c_proto extern size_t strlcpy(char * __dest, const char * __src, size_t __n);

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

c_typedef int pthread_once_t;

c_typedef union {
  struct __pthread_mutex_s __data;
  char __size[40];
  long __align;
} pthread_mutex_t;

c_pp "extern void * malloc(size_t) __attribute__((nothrow, malloc));"
c_proto extern void * malloc(size_t __size);

c_pp "extern void free(void *) __attribute__((nothrow));"
c_proto extern void free(void * __ptr);

c_pp "extern void abort(void) __attribute__((nothrow, cold, noreturn));"
c_proto extern void abort(void);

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

c_typedef unsigned char k5_os_nothread_once_t;

c_enum {
  PTHREAD_MUTEX_TIMED_NP,
  PTHREAD_MUTEX_RECURSIVE_NP,
  PTHREAD_MUTEX_ERRORCHECK_NP,
  PTHREAD_MUTEX_ADAPTIVE_NP,
  PTHREAD_MUTEX_NORMAL = 0,
  PTHREAD_MUTEX_RECURSIVE = 1,
  PTHREAD_MUTEX_ERRORCHECK = 2,
  PTHREAD_MUTEX_DEFAULT = 0,
  PTHREAD_MUTEX_FAST_NP = 0
};

c_typedef struct {
  pthread_once_t o;
  k5_os_nothread_once_t n;
} k5_once_t;

c_proto int k5_once(k5_once_t * once, void (*fn)(void));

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

c_typedef enum { K5_KEY_COM_ERR, K5_KEY_GSS_KRB5_SET_CCACHE_OLD_NAME, K5_KEY_GSS_KRB5_CCACHE_NAME, K5_KEY_GSS_KRB5_ERROR_MESSAGE, K5_KEY_GSS_SPNEGO_STATUS, K5_KEY_MAX } k5_key_t;

c_proto extern int krb5int_key_register(k5_key_t arg0, void (*arg1)(void *));

c_proto extern void * krb5int_getspecific(k5_key_t arg0);

c_proto extern int krb5int_setspecific(k5_key_t arg0, void * arg1);

c_proto extern int krb5int_key_delete(k5_key_t arg0);

c_typedef struct {
  k5_once_t once;
  int error;
  int did_run;
  void (*fn)(void);
} k5_init_t;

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

c_proto extern int k5_strerror_r(int errnum, char * buf, size_t buflen);

c_pp "extern char * dcgettext(const char *, const char *, int) __attribute__((nothrow));"
c_proto extern char * dcgettext(const char * __domainname, const char * __msgid, int __category);

c_pp "extern char * bindtextdomain(const char *, const char *) __attribute__((nothrow));"
c_proto extern char * bindtextdomain(const char * __domainname, const char * __dirname);

c_typedef long errcode_t;

c_struct error_table {
  const char *const * msgs;
  long base;
  unsigned int n_msgs;
};

c_proto extern const char * error_message(errcode_t arg0);

c_proto extern errcode_t add_error_table(const struct error_table * arg0);

c_proto extern errcode_t remove_error_table(const struct error_table * arg0);

c_struct et_list {
  struct et_list * next;
  const struct error_table * table;
};

c_proto const char * error_table_name_r(unsigned long arg0, char * outbuf);

c_global extern k5_mutex_t com_err_hook_lock;

c_proto int com_err_finish_init(void);

c_global static struct et_list * et_list;

c_global static k5_mutex_t et_list_lock = { .__data = { 0, 0, 0, 0, PTHREAD_MUTEX_TIMED_NP, 0, 0, { ((void *)0), ((void *)0) } } };

c_global static int terminated = 0;

c_proto static int com_err_initialize(void);

c_proto static void com_err_initialize__aux(void);

c_global static k5_init_t com_err_initialize__once = { { 0, 2 }, 0, 0, com_err_initialize__aux };

c_fn static void com_err_initialize__aux(void) {
  com_err_initialize__once.did_run = 1;
  com_err_initialize__once.error = com_err_initialize();
}

c_proto static void com_err_terminate(void);

c_fn static int com_err_initialize(void) {
  int err;
  terminated = 0;
  err = k5_mutex_finish_init(&et_list_lock);
  if (err)
    return err;
  err = k5_mutex_finish_init(&com_err_hook_lock);
  if (err)
    return err;
  err = krb5int_key_register(K5_KEY_COM_ERR, free);
  if (err)
    return err;
  return 0;
}

c_pp "__attribute__((unused))"
c_fn static void com_err_terminate(void) {
  struct et_list * e;
  struct et_list * enext;
  if (!(com_err_initialize__once.did_run && com_err_initialize__once.error == 0) || (0)) {
    return;
  }
  krb5int_key_delete(K5_KEY_COM_ERR);
  (k5_os_mutex_destroy(&com_err_hook_lock));
  k5_mutex_lock(&et_list_lock);
  for (e = et_list; e; e = enext) {
    enext = e->next;
    free(e);
  }
  et_list = ((void *)0);
  k5_mutex_unlock(&et_list_lock);
  (k5_os_mutex_destroy(&et_list_lock));
  terminated = 1;
}

c_fn static char * get_thread_buffer(void) {
  char * cp;
  cp = krb5int_getspecific(K5_KEY_COM_ERR);
  if (cp == ((void *)0)) {
    cp = malloc(1024);
    if (cp == ((void *)0)) {
      return ((void *)0);
    }
    if (krb5int_setspecific(K5_KEY_COM_ERR, cp) != 0) {
      free(cp);
      return ((void *)0);
    }
  }
  return cp;
}

c_fn const char * error_message(long code) {
  unsigned long offset;
  unsigned long l_offset;
  struct et_list * e;
  unsigned long table_num;
  int started = 0;
  unsigned int divisor = 100;
  char * cp;
  char * cp1;
  const struct error_table * table;
  if ((__c_stmt_expr({ k5_init_t * k5int_i = (&com_err_initialize__once); int k5int_err = k5_once(&k5int_i->once, k5int_i->fn); (k5int_err ? k5int_err : (((void)(sizeof((__assert_single_arg(k5int_i->did_run != 0)))), __c_stmt_expr({ if (k5int_i->did_run != 0) { } else __assert_fail("k5int_i->did_run != 0", "error_message.c", 114, __PRETTY_FUNCTION__); })), k5int_i->error)); })))
    return 0;
  l_offset = (unsigned long)code & ((1 << 8) - 1);
  offset = l_offset;
  table_num = ((unsigned long)code - l_offset) & 4294967295UL;
  if (table_num == 0) {
    if (code == 0)
      goto oops;
    if ((unsigned long)(int)code != (unsigned long)code)
      abort();
    cp = get_thread_buffer();
    if (cp && k5_strerror_r(code, cp, 1024) == 0)
      return cp;
    return strerror(code);
  }
  k5_mutex_lock(&et_list_lock);
  ;
  for (e = et_list; e != ((void *)0); e = e->next) {
    ;
    if ((e->table->base & 4294967295UL) == table_num) {
      table = e->table;
      goto found;
    }
  }
  goto no_table_found;
  found:
  k5_mutex_unlock(&et_list_lock);
  ;
  if ((unsigned long)(unsigned int)offset != offset)
    goto no_table_found;
  if (table->n_msgs <= (unsigned int)offset)
    goto no_table_found;
  if (table->msgs[table->n_msgs] != ((void *)0))
    return dcgettext(table->msgs[table->n_msgs], table->msgs[offset], 5);
  else
    return table->msgs[offset];
  no_table_found:
  k5_mutex_unlock(&et_list_lock);
  oops:
  cp = get_thread_buffer();
  if (cp == ((void *)0))
    return "Unknown error code";
  cp1 = cp;
  strlcpy(cp, "Unknown code ", 1024);
  cp += (sizeof(("Unknown code "))) - 1;
  if (table_num != 0L) {
    (void)error_table_name_r(table_num, cp);
    while (*cp != '\x00')
      cp++;
    *cp++ = ' ';
  }
  while (divisor > 1) {
    if (started != 0 || offset >= divisor) {
      *cp++ = '0' + offset / divisor;
      offset %= divisor;
      started++;
    }
    divisor /= 10;
  }
  *cp++ = '0' + offset;
  *cp = '\x00';
  return (cp1);
}

c_fn errcode_t add_error_table(const struct error_table * et) {
  struct et_list * e;
  if ((__c_stmt_expr({ k5_init_t * k5int_i = (&com_err_initialize__once); int k5int_err = k5_once(&k5int_i->once, k5int_i->fn); (k5int_err ? k5int_err : (((void)(sizeof((__assert_single_arg(k5int_i->did_run != 0)))), __c_stmt_expr({ if (k5int_i->did_run != 0) { } else __assert_fail("k5int_i->did_run != 0", "error_message.c", 257, __PRETTY_FUNCTION__); })), k5int_i->error)); })))
    return 0;
  e = malloc((sizeof(struct et_list)));
  if (e == ((void *)0))
    return 12;
  e->table = et;
  k5_mutex_lock(&et_list_lock);
  e->next = et_list;
  et_list = e;
  if (et->msgs[et->n_msgs] != ((void *)0) && et->msgs[et->n_msgs + 1] != ((void *)0))
    bindtextdomain(et->msgs[et->n_msgs], et->msgs[et->n_msgs + 1]);
  k5_mutex_unlock(&et_list_lock);
  return 0;
}

c_fn errcode_t remove_error_table(const struct error_table * et) {
  struct et_list * * ep;
  struct et_list * e;
  if (terminated)
    return 2;
  if ((__c_stmt_expr({ k5_init_t * k5int_i = (&com_err_initialize__once); int k5int_err = k5_once(&k5int_i->once, k5int_i->fn); (k5int_err ? k5int_err : (((void)(sizeof((__assert_single_arg(k5int_i->did_run != 0)))), __c_stmt_expr({ if (k5int_i->did_run != 0) { } else __assert_fail("k5int_i->did_run != 0", "error_message.c", 288, __PRETTY_FUNCTION__); })), k5int_i->error)); })))
    return 0;
  k5_mutex_lock(&et_list_lock);
  for (ep = &et_list; *ep; ep = &(*ep)->next) {
    if ((*ep)->table == et) {
      e = *ep;
      *ep = e->next;
      free(e);
      k5_mutex_unlock(&et_list_lock);
      return 0;
    }
  }
  k5_mutex_unlock(&et_list_lock);
  return 2;
}

c_fn int com_err_finish_init(void) {
  return (__c_stmt_expr({ k5_init_t * k5int_i = (&com_err_initialize__once); int k5int_err = k5_once(&k5int_i->once, k5int_i->fn); (k5int_err ? k5int_err : (((void)(sizeof((__assert_single_arg(k5int_i->did_run != 0)))), __c_stmt_expr({ if (k5int_i->did_run != 0) { } else __assert_fail("k5int_i->did_run != 0", "error_message.c", 308, __PRETTY_FUNCTION__); })), k5int_i->error)); }));
}

c_tu_end sourceTU

end Krb5.UtilEt.ErrorMessage
