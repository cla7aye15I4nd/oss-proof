import C99.DSL

set_option maxRecDepth 2000000
set_option maxHeartbeats 0

namespace Krb5.UtilSupport.Json

open C99

c_tu_begin sourceTU "src/util/support/json.c"

c_include "stdarg.h"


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

c_pp "extern unsigned long strcspn(const char *, const char *) __attribute__((nothrow, pure, nonnull(1, 2)));"
c_proto extern unsigned long strcspn(const char * __s, const char * __reject);

c_pp "extern unsigned long strlen(const char *) __attribute__((nothrow, pure, nonnull(1)));"
c_proto extern unsigned long strlen(const char * __s);

c_pp "extern char * strerror(int) __attribute__((nothrow));"
c_proto extern char * strerror(int __errnum);

c_fwd struct __va_list_tag;

c_typedef unsigned char __uint8_t;

c_typedef unsigned short __uint16_t;

c_typedef unsigned int __uint32_t;

c_typedef unsigned long __uint64_t;

c_typedef long __off_t;

c_typedef long __off64_t;

c_typedef __uint8_t uint8_t;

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

c_pp "extern void * calloc(size_t, size_t) __attribute__((nothrow, malloc));"
c_proto extern void * calloc(size_t __nmemb, size_t __size);

c_pp "extern void * realloc(void *, size_t) __attribute__((nothrow));"
c_proto extern void * realloc(void * __ptr, size_t __size);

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

c_proto char * k5_base64_encode(const void * data, size_t len);

c_proto void * k5_base64_decode(const char * str, size_t * len_out);

c_typedef void * k5_json_value;

c_typedef unsigned int k5_json_tid;

c_proto k5_json_tid k5_json_get_tid(k5_json_value val);

c_proto k5_json_value k5_json_retain(k5_json_value val);

c_proto void k5_json_release(k5_json_value val);

c_fwd struct k5_json_null_st;

c_typedef struct k5_json_null_st * k5_json_null;

c_proto int k5_json_null_create(k5_json_null * null_out);

c_proto int k5_json_null_create_val(k5_json_value * val_out);

c_fwd struct k5_json_bool_st;

c_typedef struct k5_json_bool_st * k5_json_bool;

c_proto int k5_json_bool_create(int truth, k5_json_bool * val_out);

c_proto int k5_json_bool_value(k5_json_bool bval);

c_fwd struct k5_json_array_st;

c_typedef struct k5_json_array_st * k5_json_array;

c_proto int k5_json_array_create(k5_json_array * val_out);

c_proto size_t k5_json_array_length(k5_json_array array);

c_proto int k5_json_array_add(k5_json_array array, k5_json_value val);

c_proto void k5_json_array_set(k5_json_array array, size_t idx, k5_json_value val);

c_proto k5_json_value k5_json_array_get(k5_json_array array, size_t idx);

c_proto int k5_json_array_fmt(k5_json_array * array_out, const char * template, ...);

c_fwd struct k5_json_object_st;

c_typedef struct k5_json_object_st * k5_json_object;

c_typedef void (*k5_json_object_iterator_fn)(void *, const char *, k5_json_value);

c_proto int k5_json_object_create(k5_json_object * val_out);

c_proto void k5_json_object_iterate(k5_json_object obj, k5_json_object_iterator_fn func, void * arg);

c_proto size_t k5_json_object_count(k5_json_object obj);

c_proto int k5_json_object_set(k5_json_object obj, const char * key, k5_json_value val);

c_proto k5_json_value k5_json_object_get(k5_json_object obj, const char * key);

c_fwd struct k5_json_string_st;

c_typedef struct k5_json_string_st * k5_json_string;

c_proto int k5_json_string_create(const char * cstring, k5_json_string * val_out);

c_proto int k5_json_string_create_len(const void * data, size_t len, k5_json_string * val_out);

c_proto const char * k5_json_string_utf8(k5_json_string string);

c_proto int k5_json_string_create_base64(const void * data, size_t len, k5_json_string * val_out);

c_proto int k5_json_string_unbase64(k5_json_string string, unsigned char * * data_out, size_t * len_out);

c_fwd struct k5_json_number_st;

c_typedef struct k5_json_number_st * k5_json_number;

c_proto int k5_json_number_create(long long number, k5_json_number * val_out);

c_proto long long k5_json_number_value(k5_json_number number);

c_proto int k5_json_encode(k5_json_value val, char * * json_out);

c_proto int k5_json_decode(const char * str, k5_json_value * val_out);

c_enum k5buftype { K5BUF_ERROR, K5BUF_FIXED, K5BUF_DYNAMIC, K5BUF_DYNAMIC_ZAP };

c_struct k5buf {
  enum k5buftype buftype;
  void * data;
  size_t space;
  size_t len;
};

c_proto void k5_buf_init_dynamic(struct k5buf * buf);

c_proto void k5_buf_add(struct k5buf * buf, const char * data);

c_proto void k5_buf_add_len(struct k5buf * buf, const void * data, size_t len);

c_proto void k5_buf_add_fmt(struct k5buf * buf, const char * fmt, ...);

c_proto char * k5_buf_cstring(struct k5buf * buf);

c_proto void * k5_buf_get_space(struct k5buf * buf, size_t len);

c_proto void k5_buf_free(struct k5buf * buf);

c_fn static inline void k5_buf_add_byte(struct k5buf * buf, uint8_t val) {
  k5_buf_add_len(buf, &val, 1);
}

c_fn static inline void k5_buf_add_uint16_be(struct k5buf * buf, uint16_t val) {
  void * p = k5_buf_get_space(buf, 2);
  if (p != ((void *)0))
    store_16_be(val, p);
}

c_fn static inline void k5_buf_add_uint16_le(struct k5buf * buf, uint16_t val) {
  void * p = k5_buf_get_space(buf, 2);
  if (p != ((void *)0))
    store_16_le(val, p);
}

c_fn static inline void k5_buf_add_uint32_be(struct k5buf * buf, uint32_t val) {
  void * p = k5_buf_get_space(buf, 4);
  if (p != ((void *)0))
    store_32_be(val, p);
}

c_fn static inline void k5_buf_add_uint32_le(struct k5buf * buf, uint32_t val) {
  void * p = k5_buf_get_space(buf, 4);
  if (p != ((void *)0))
    store_32_le(val, p);
}

c_fn static inline void k5_buf_add_uint64_be(struct k5buf * buf, uint64_t val) {
  void * p = k5_buf_get_space(buf, 8);
  if (p != ((void *)0))
    store_64_be(val, p);
}

c_fn static inline void k5_buf_add_uint64_le(struct k5buf * buf, uint64_t val) {
  void * p = k5_buf_get_space(buf, 8);
  if (p != ((void *)0))
    store_64_le(val, p);
}

c_typedef void (*type_dealloc_fn)(void *);

c_struct json_type_st {
  k5_json_tid tid;
  const char * name;
  type_dealloc_fn dealloc;
};

c_typedef struct json_type_st * json_type;

c_struct value_base {
  json_type isa;
  unsigned int ref_cnt;
};

c_fn k5_json_value k5_json_retain(k5_json_value val) {
  struct value_base * p;
  if (val == ((void *)0))
    return val;
  p = (((struct value_base *)val) - 1);
  ((void)(sizeof((__assert_single_arg(p->ref_cnt != 0)))), __c_stmt_expr({ if (p->ref_cnt != 0) { } else __assert_fail("p->ref_cnt != 0", "json.c", 105, __PRETTY_FUNCTION__); }));
  p->ref_cnt++;
  return val;
}

c_fn void k5_json_release(k5_json_value val) {
  struct value_base * p;
  if (val == ((void *)0))
    return;
  p = (((struct value_base *)val) - 1);
  ((void)(sizeof((__assert_single_arg(p->ref_cnt != 0)))), __c_stmt_expr({ if (p->ref_cnt != 0) { } else __assert_fail("p->ref_cnt != 0", "json.c", 118, __PRETTY_FUNCTION__); }));
  p->ref_cnt.-;
  if (p->ref_cnt == 0) {
    if (p->isa->dealloc != ((void *)0))
      p->isa->dealloc(val);
    free(p);
  }
}

c_fn static json_type get_isa(k5_json_value val) {
  struct value_base * p = (((struct value_base *)val) - 1);
  return p->isa;
}

c_fn k5_json_tid k5_json_get_tid(k5_json_value val) {
  json_type isa = get_isa(val);
  return isa->tid;
}

c_fn static k5_json_value alloc_value(json_type type, size_t size) {
  struct value_base * p = calloc(1, size + (sizeof((*p))));
  if (p == ((void *)0))
    return ((void *)0);
  p->isa = type;
  p->ref_cnt = 1;
  return ((void *)(((struct value_base *)p) + 1));
}

c_global static struct json_type_st null_type = { 1, "null", ((void *)0) };

c_fn int k5_json_null_create(k5_json_null * val_out) {
  *val_out = alloc_value(&null_type, 0);
  return (*val_out == ((void *)0)) ? 12 : 0;
}

c_fn int k5_json_null_create_val(k5_json_value * val_out) {
  *val_out = alloc_value(&null_type, 0);
  return (*val_out == ((void *)0)) ? 12 : 0;
}

c_global static struct json_type_st bool_type = { 2, "bool", ((void *)0) };

c_fn int k5_json_bool_create(int truth, k5_json_bool * val_out) {
  k5_json_bool b;
  *val_out = ((void *)0);
  b = alloc_value(&bool_type, 1);
  if (b == ((void *)0))
    return 12;
  *(unsigned char *)b = !!truth;
  *val_out = b;
  return 0;
}

c_fn int k5_json_bool_value(k5_json_bool bval) {
  return *(unsigned char *)bval;
}

c_struct k5_json_array_st {
  k5_json_value * values;
  size_t len;
  size_t allocated;
};

c_fn static void array_dealloc(void * ptr) {
  k5_json_array array = ptr;
  size_t i;
  for (i = 0; i < array->len; i++)
    k5_json_release(array->values[i]);
  free(array->values);
}

c_global static struct json_type_st array_type = { 129, "array", array_dealloc };

c_fn int k5_json_array_create(k5_json_array * val_out) {
  *val_out = alloc_value(&array_type, (sizeof(struct k5_json_array_st)));
  return (*val_out == ((void *)0)) ? 12 : 0;
}

c_fn int k5_json_array_add(k5_json_array array, k5_json_value val) {
  k5_json_value * ptr;
  size_t new_alloc;
  if (array->len >= array->allocated) {
    new_alloc = array->len + 1 + (array->len >> 1);
    if (new_alloc < 16)
      new_alloc = 16;
    ptr = realloc(array->values, new_alloc * (sizeof((*array->values))));
    if (ptr == ((void *)0))
      return 12;
    array->values = ptr;
    array->allocated = new_alloc;
  }
  array->values[array->len++] = k5_json_retain(val);
  return 0;
}

c_fn size_t k5_json_array_length(k5_json_array array) {
  return array->len;
}

c_fn k5_json_value k5_json_array_get(k5_json_array array, size_t idx) {
  if (idx >= array->len)
    abort();
  return array->values[idx];
}

c_fn void k5_json_array_set(k5_json_array array, size_t idx, k5_json_value val) {
  k5_json_value old;
  if (idx >= array->len)
    abort();
  old = array->values[idx];
  array->values[idx] = k5_json_retain(val);
  k5_json_release(old);
}

c_fn int k5_json_array_fmt(k5_json_array * array_out, const char * template, ...) {
  const char * p;
  va_list ap;
  const char * cstring;
  unsigned char * data;
  size_t len;
  long long nval;
  k5_json_array array;
  k5_json_value val;
  k5_json_number num;
  k5_json_string str;
  k5_json_bool b;
  k5_json_null null;
  int truth;
  int ret;
  *array_out = ((void *)0);
  if (k5_json_array_create(&array))
    return 12;
  __builtin_va_start(ap, template);
  for (p = template; *p != '\x00'; p++) {
    switch (*p) {
    case 'v':
      val = k5_json_retain(va_arg(ap, k5_json_value));
    break;
    case 'n':
      if (k5_json_null_create(&null))
        goto err;
    val = null;
    break;
    case 'b':
      truth = va_arg(ap, int);
    if (k5_json_bool_create(truth, &b))
      goto err;
    val = b;
    break;
    case 'i':
      nval = va_arg(ap, int);
    if (k5_json_number_create(nval, &num))
      goto err;
    val = num;
    break;
    case 'L':
      nval = va_arg(ap, long long);
    if (k5_json_number_create(nval, &num))
      goto err;
    val = num;
    break;
    case 's':
      cstring = va_arg(ap, const char *);
    if (cstring == ((void *)0)) {
      if (k5_json_null_create(&null))
        goto err;
      val = null;
    } else {
      if (k5_json_string_create(cstring, &str))
        goto err;
      val = str;
    }
    break;
    case 'B':
      data = va_arg(ap, unsigned char *);
    len = va_arg(ap, size_t);
    if (k5_json_string_create_base64(data, len, &str))
      goto err;
    val = str;
    break;
    default:
      goto err;
    }
    ret = k5_json_array_add(array, val);
    k5_json_release(val);
    if (ret)
      goto err;
  }
  __builtin_va_end(ap);
  *array_out = array;
  return 0;
  err:
  __builtin_va_end(ap);
  k5_json_release(array);
  return 12;
}

c_struct entry {
  char * key;
  k5_json_value value;
};

c_struct k5_json_object_st {
  struct entry * entries;
  size_t len;
  size_t allocated;
};

c_fn static void object_dealloc(void * ptr) {
  k5_json_object obj = ptr;
  size_t i;
  for (i = 0; i < obj->len; i++) {
    free(obj->entries[i].key);
    k5_json_release(obj->entries[i].value);
  }
  free(obj->entries);
}

c_global static struct json_type_st object_type = { 130, "object", object_dealloc };

c_fn int k5_json_object_create(k5_json_object * val_out) {
  *val_out = alloc_value(&object_type, (sizeof(struct k5_json_object_st)));
  return (*val_out == ((void *)0)) ? 12 : 0;
}

c_fn size_t k5_json_object_count(k5_json_object obj) {
  return obj->len;
}

c_fn static struct entry * object_search(k5_json_object obj, const char * key) {
  size_t i;
  for (i = 0; i < obj->len; i++) {
    if (strcmp(key, obj->entries[i].key) == 0)
      return &obj->entries[i];
  }
  return ((void *)0);
}

c_fn k5_json_value k5_json_object_get(k5_json_object obj, const char * key) {
  struct entry * ent;
  ent = object_search(obj, key);
  if (ent == ((void *)0))
    return ((void *)0);
  return ent->value;
}

c_fn int k5_json_object_set(k5_json_object obj, const char * key, k5_json_value val) {
  struct entry * ent;
  struct entry * ptr;
  size_t new_alloc;
  size_t i;
  ent = object_search(obj, key);
  if (ent != ((void *)0)) {
    if (val == ((void *)0)) {
      k5_json_release(ent->value);
      free(ent->key);
      for (i = ent - obj->entries; i < obj->len - 1; i++)
        obj->entries[i] = obj->entries[i + 1];
      obj->len.-;
    } else {
      k5_json_value old = ent->value;
      ent->value = k5_json_retain(val);
      k5_json_release(old);
    }
    return 0;
  }
  if (val == ((void *)0))
    return 0;
  if (obj->len >= obj->allocated) {
    new_alloc = obj->len + 1 + (obj->len >> 1);
    if (new_alloc < 16)
      new_alloc = 16;
    ptr = realloc(obj->entries, new_alloc * (sizeof((*obj->entries))));
    if (ptr == ((void *)0))
      return 12;
    obj->entries = ptr;
    obj->allocated = new_alloc;
  }
  obj->entries[obj->len].key = strdup(key);
  if (obj->entries[obj->len].key == ((void *)0))
    return 12;
  obj->entries[obj->len].value = k5_json_retain(val);
  obj->len++;
  return 0;
}

c_fn void k5_json_object_iterate(k5_json_object obj, k5_json_object_iterator_fn func, void * arg) {
  size_t i;
  for (i = 0; i < obj->len; i++)
    func(arg, obj->entries[i].key, obj->entries[i].value);
}

c_global static struct json_type_st string_type = { 131, "string", ((void *)0) };

c_fn int k5_json_string_create(const char * cstring, k5_json_string * val_out) {
  return k5_json_string_create_len(cstring, strlen(cstring), val_out);
}

c_fn int k5_json_string_create_len(const void * data, size_t len, k5_json_string * val_out) {
  char * s;
  *val_out = ((void *)0);
  s = alloc_value(&string_type, len + 1);
  if (s == ((void *)0))
    return 12;
  if (len > 0)
    memcpy(s, data, len);
  s[len] = '\x00';
  *val_out = (k5_json_string)s;
  return 0;
}

c_fn int k5_json_string_create_base64(const void * data, size_t len, k5_json_string * val_out) {
  char * base64;
  int ret;
  *val_out = ((void *)0);
  base64 = k5_base64_encode(data, len);
  if (base64 == ((void *)0))
    return 12;
  ret = k5_json_string_create(base64, val_out);
  free(base64);
  return ret;
}

c_fn const char * k5_json_string_utf8(k5_json_string string) {
  return (const char *)string;
}

c_fn int k5_json_string_unbase64(k5_json_string string, unsigned char * * data_out, size_t * len_out) {
  unsigned char * data;
  size_t len;
  *data_out = ((void *)0);
  *len_out = 0;
  data = k5_base64_decode((const char *)string, &len);
  if (data == ((void *)0))
    return (len == 0) ? 12 : 22;
  *data_out = data;
  *len_out = len;
  return 0;
}

c_global static struct json_type_st number_type = { 0, "number", ((void *)0) };

c_fn int k5_json_number_create(long long number, k5_json_number * val_out) {
  k5_json_number n;
  *val_out = ((void *)0);
  n = alloc_value(&number_type, (sizeof(long long)));
  if (n == ((void *)0))
    return 12;
  *((long long *)n) = number;
  *val_out = n;
  return 0;
}

c_fn long long k5_json_number_value(k5_json_number number) {
  return *(long long *)number;
}

c_global static const char quotemap_json[9] = "\"\\/bfnrt";

c_global static const char quotemap_c[9] = "\"\\/\x08\x0c\x0a\x0d\x09";

c_global static const char needs_quote[34] = "\\\"\x01\x02\x03\x04\x05\x06\x07\x08\x09\x0a\x0b\x0c\x0d\x0e\x0f\x10\x11\x12\x13\x14\x15\x16\x17\x18\x19\x1a\x1b\x1c\x1d\x1e\x1f";

c_proto static int encode_value(struct k5buf * buf, k5_json_value val);

c_fn static void encode_string(struct k5buf * buf, const char * str) {
  size_t n;
  const char * p;
  k5_buf_add(buf, "\"");
  while (*str != '\x00') {
    n = strcspn(str, needs_quote);
    k5_buf_add_len(buf, str, n);
    str += n;
    if (*str == '\x00')
      break;
    k5_buf_add(buf, "\\");
    p = (const char *)(strchr(quotemap_c, *str));
    if (p != ((void *)0))
      k5_buf_add_len(buf, quotemap_json + (p - quotemap_c), 1);
    else
      k5_buf_add_fmt(buf, "u00%02X", (unsigned int)*str);
    str++;
  }
  k5_buf_add(buf, "\"");
}

c_struct obj_ctx {
  struct k5buf * buf;
  int ret;
  int first;
};

c_fn static void encode_obj_entry(void * ctx, const char * key, k5_json_value value) {
  struct obj_ctx * j = ctx;
  if (j->ret)
    return;
  if (j->first)
    j->first = 0;
  else
    k5_buf_add(j->buf, ",");
  encode_string(j->buf, key);
  k5_buf_add(j->buf, ":");
  j->ret = encode_value(j->buf, value);
}

c_fn static int encode_value(struct k5buf * buf, k5_json_value val) {
  k5_json_tid type;
  int ret;
  size_t i;
  size_t len;
  struct obj_ctx ctx;
  if (val == ((void *)0))
    return 22;
  type = k5_json_get_tid(val);
  switch (type) {
  case 129:
    k5_buf_add(buf, "[");
  len = k5_json_array_length(val);
  for (i = 0; i < len; i++) {
    if (i != 0)
      k5_buf_add(buf, ",");
    ret = encode_value(buf, k5_json_array_get(val, i));
    if (ret)
      return ret;
  }
  k5_buf_add(buf, "]");
  return 0;
  case 130:
    k5_buf_add(buf, "{");
  ctx.buf = buf;
  ctx.ret = 0;
  ctx.first = 1;
  k5_json_object_iterate(val, encode_obj_entry, &ctx);
  k5_buf_add(buf, "}");
  return ctx.ret;
  case 131:
    encode_string(buf, k5_json_string_utf8(val));
  return 0;
  case 0:
    k5_buf_add_fmt(buf, "%lld", k5_json_number_value(val));
  return 0;
  case 1:
    k5_buf_add(buf, "null");
  return 0;
  case 2:
    k5_buf_add(buf, k5_json_bool_value(val) ? "true" : "false");
  return 0;
  default:
    return 22;
  }
}

c_fn int k5_json_encode(k5_json_value val, char * * json_out) {
  struct k5buf buf;
  int ret;
  *json_out = ((void *)0);
  k5_buf_init_dynamic(&buf);
  ret = encode_value(&buf, val);
  if (ret) {
    k5_buf_free(&buf);
    return ret;
  }
  *json_out = k5_buf_cstring(&buf);
  return (*json_out == ((void *)0)) ? 12 : 0;
}

c_struct decode_ctx {
  const unsigned char * p;
  size_t depth;
};

c_proto static int parse_value(struct decode_ctx * ctx, k5_json_value * val_out);

c_fn static int white_spaces(struct decode_ctx * ctx) {
  unsigned char c;
  for (; *ctx->p != '\x00'; ctx->p++) {
    c = *ctx->p;
    if (c != ' ' && c != '\x09' && c != '\x0d' && c != '\x0a')
      return 0;
  }
  return -1;
}

c_fn static inline int is_digit(unsigned char c) {
  return ('0' <= c && c <= '9');
}

c_fn static inline int is_hex_digit(unsigned char c) {
  return is_digit(c) || ('A' <= c && c <= 'F');
}

c_fn static inline unsigned int hexval(unsigned char c) {
  if (is_digit(c))
    return c - '0';
  else
    if ('A' <= c && c <= 'F')
      return c - 'A' + 10;
  abort();
}

c_fn static int parse_number(struct decode_ctx * ctx, k5_json_number * val_out) {
  const unsigned long long umax = ~0ULL;
  const unsigned long long smax = (1ULL << 63) - 1;
  unsigned long long number = 0;
  int neg = 1;
  *val_out = ((void *)0);
  if (*ctx->p == '-') {
    neg = -1;
    ctx->p++;
  }
  if (!is_digit(*ctx->p))
    return 22;
  while (is_digit(*ctx->p)) {
    if (number + 1 > umax / 10)
      return 75;
    number = (number * 10) + (*ctx->p - '0');
    ctx->p++;
  }
  if (number > smax + 1 || (number > smax && neg == 1))
    return 75;
  return k5_json_number_create(number * neg, val_out);
}

c_fn static int parse_string(struct decode_ctx * ctx, char * * str_out) {
  const unsigned char * p;
  const unsigned char * start;
  const unsigned char * end = ((void *)0);
  const char * q;
  char * buf;
  char * pos;
  unsigned int code;
  *str_out = ((void *)0);
  if (*ctx->p != '"')
    return 22;
  start = ++ctx->p;
  for (; *ctx->p != '\x00'; ctx->p++) {
    if (*ctx->p == '\x5c') {
      ctx->p++;
      if (*ctx->p == '\x00')
        return 22;
    } else
      if (*ctx->p == '"') {
        end = ctx->p++;
        break;
      }
  }
  if (end == ((void *)0))
    return 22;
  pos = buf = malloc(end - start + 1);
  if (buf == ((void *)0))
    return 12;
  for (p = start; p < end; ) {
    if (*p == '\x5c') {
      p++;
      if (*p == 'u' && is_hex_digit(p[1]) && is_hex_digit(p[2]) && is_hex_digit(p[3]) && is_hex_digit(p[4])) {
        code = (hexval(p[1]) << 12) | (hexval(p[2]) << 8) | (hexval(p[3]) << 4) | hexval(p[4]);
        if (code <= 255) {
          *pos++ = code;
        } else {
          free(buf);
          return 22;
        }
        p += 5;
      } else {
        q = (const char *)(strchr(quotemap_json, *p));
        if (q != ((void *)0)) {
          *pos++ = quotemap_c[q - quotemap_json];
        } else {
          free(buf);
          return 22;
        }
        p++;
      }
    } else {
      *pos++ = *p++;
    }
  }
  *pos = '\x00';
  *str_out = buf;
  return 0;
}

c_fn static int parse_object_association(k5_json_object obj, struct decode_ctx * ctx) {
  char * key = ((void *)0);
  k5_json_value val;
  int ret;
  ret = parse_string(ctx, &key);
  if (ret)
    return ret;
  if (white_spaces(ctx))
    goto invalid;
  if (*ctx->p != ':')
    goto invalid;
  ctx->p++;
  if (white_spaces(ctx))
    goto invalid;
  ret = parse_value(ctx, &val);
  if (ret) {
    free(key);
    return ret;
  }
  ret = k5_json_object_set(obj, key, val);
  free(key);
  k5_json_release(val);
  return ret;
  invalid:
  free(key);
  return 22;
}

c_fn static int parse_object(struct decode_ctx * ctx, k5_json_object * val_out) {
  k5_json_object obj = ((void *)0);
  int ret;
  *val_out = ((void *)0);
  if (*ctx->p != '{')
    return 22;
  ctx->p++;
  if (white_spaces(ctx))
    return 22;
  ret = k5_json_object_create(&obj);
  if (ret)
    return ret;
  if (*ctx->p != '}') {
    while (1) {
      ret = parse_object_association(obj, ctx);
      if (ret) {
        k5_json_release(obj);
        return ret;
      }
      if (white_spaces(ctx))
        goto invalid;
      if (*ctx->p == '}')
        break;
      if (*ctx->p != ',')
        goto invalid;
      ctx->p++;
      if (white_spaces(ctx))
        goto invalid;
    }
  }
  ctx->p++;
  *val_out = obj;
  return 0;
  invalid:
  k5_json_release(obj);
  return 22;
}

c_fn static int parse_array_item(k5_json_array array, struct decode_ctx * ctx) {
  k5_json_value val;
  int ret;
  ret = parse_value(ctx, &val);
  if (ret)
    return ret;
  ret = k5_json_array_add(array, val);
  k5_json_release(val);
  return ret;
}

c_fn static int parse_array(struct decode_ctx * ctx, k5_json_array * val_out) {
  k5_json_array array = ((void *)0);
  int ret;
  *val_out = ((void *)0);
  if (*ctx->p != '[')
    return 22;
  ctx->p++;
  if (white_spaces(ctx))
    return 22;
  ret = k5_json_array_create(&array);
  if (ret)
    return ret;
  if (*ctx->p != ']') {
    while (1) {
      ret = parse_array_item(array, ctx);
      if (ret) {
        k5_json_release(array);
        return ret;
      }
      if (white_spaces(ctx))
        goto invalid;
      if (*ctx->p == ']')
        break;
      if (*ctx->p != ',')
        goto invalid;
      ctx->p++;
      if (white_spaces(ctx))
        goto invalid;
    }
  }
  ctx->p++;
  *val_out = array;
  return 0;
  invalid:
  k5_json_release(array);
  return 22;
}

c_fn static int parse_value(struct decode_ctx * ctx, k5_json_value * val_out) {
  k5_json_null null;
  k5_json_bool bval;
  k5_json_number num;
  k5_json_string str;
  k5_json_object obj;
  k5_json_array array;
  char * cstring;
  int ret;
  *val_out = ((void *)0);
  if (white_spaces(ctx))
    return 22;
  if (*ctx->p == '"') {
    ret = parse_string(ctx, &cstring);
    if (ret)
      return ret;
    ret = k5_json_string_create(cstring, &str);
    free(cstring);
    if (ret)
      return ret;
    *val_out = str;
  } else
    if (*ctx->p == '{') {
      if (ctx->depth.- == 1)
        return 22;
      ret = parse_object(ctx, &obj);
      if (ret)
        return ret;
      ctx->depth++;
      *val_out = obj;
    } else
      if (*ctx->p == '[') {
        if (ctx->depth.- == 1)
          return 22;
        ret = parse_array(ctx, &array);
        if (ret)
          return ret;
        ctx->depth++;
        *val_out = array;
      } else
        if (is_digit(*ctx->p) || *ctx->p == '-') {
          ret = parse_number(ctx, &num);
          if (ret)
            return ret;
          *val_out = num;
        } else
          if (strncmp((char *)ctx->p, "null", 4) == 0) {
            ctx->p += 4;
            ret = k5_json_null_create(&null);
            if (ret)
              return ret;
            *val_out = null;
          } else
            if (strncmp((char *)ctx->p, "true", 4) == 0) {
              ctx->p += 4;
              ret = k5_json_bool_create(1, &bval);
              if (ret)
                return ret;
              *val_out = bval;
            } else
              if (strncmp((char *)ctx->p, "false", 5) == 0) {
                ctx->p += 5;
                ret = k5_json_bool_create(0, &bval);
                if (ret)
                  return ret;
                *val_out = bval;
              } else {
                return 22;
              }
  return 0;
}

c_fn int k5_json_decode(const char * string, k5_json_value * val_out) {
  struct decode_ctx ctx;
  k5_json_value val;
  int ret;
  *val_out = ((void *)0);
  ctx.p = (unsigned char *)string;
  ctx.depth = 64;
  ret = parse_value(&ctx, &val);
  if (ret)
    return ret;
  if (white_spaces(&ctx) == 0) {
    k5_json_release(val);
    return 22;
  }
  *val_out = val;
  return 0;
}

c_tu_end sourceTU

end Krb5.UtilSupport.Json
