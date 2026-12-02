import C99.DSL

set_option maxRecDepth 2000000
set_option maxHeartbeats 0

namespace OpenSSL.CryptoErr.ErrSave

open C99

c_tu_begin sourceTU "crypto/err/err_save.c"


c_typedef unsigned long size_t;

c_fwd struct err_state_st;

c_typedef struct err_state_st ERR_STATE;

c_pp "void * CRYPTO_malloc(size_t, const char *, int) __attribute__((malloc));"
c_proto void * CRYPTO_malloc(size_t num, const char * file, int line);

c_pp "void * CRYPTO_zalloc(size_t, const char *, int) __attribute__((malloc));"
c_proto void * CRYPTO_zalloc(size_t num, const char * file, int line);

c_proto void CRYPTO_free(void * ptr, const char * file, int line);

c_pp "extern void * memcpy(void *restrict, const void *restrict, size_t) __attribute__((nothrow, nonnull(1, 2)));"
c_proto extern void * memcpy(void * __dest, const void * __src, size_t __n);

c_pp "extern void * memset(void *, int, size_t) __attribute__((nothrow, nonnull(1)));"
c_proto extern void * memset(void * __s, int __c, size_t __n);

c_pp "extern char * strcpy(char *restrict, const char *restrict) __attribute__((nothrow, nonnull(1, 2)));"
c_proto extern char * strcpy(char * __dest, const char * __src);

c_pp "extern unsigned long strlen(const char *) __attribute__((nothrow, pure, nonnull(1)));"
c_proto extern unsigned long strlen(const char * __s);

c_struct err_state_st {
  int err_flags[16];
  int err_marks[16];
  unsigned long err_buffer[16];
  char * err_data[16];
  size_t err_data_size[16];
  int err_data_flags[16];
  char * err_file[16];
  int err_line[16];
  char * err_func[16];
  int top;
  int bottom;
};

c_fn static inline void err_get_slot(ERR_STATE * es) {
  es->top = (es->top + 1) % 16;
  if (es->top == es->bottom)
    es->bottom = (es->bottom + 1) % 16;
}

c_fn static inline void err_clear_data(ERR_STATE * es, size_t i, int deall) {
  if (es->err_data_flags[i] & 1) {
    if (deall) {
      CRYPTO_free(es->err_data[i], "crypto/err/err_local.h", 45);
      es->err_data[i] = ((void *)0);
      es->err_data_size[i] = 0;
      es->err_data_flags[i] = 0;
    } else
      if (es->err_data[i] != ((void *)0)) {
        es->err_data[i][0] = '\x00';
        es->err_data_flags[i] = 1;
      }
  } else {
    es->err_data[i] = ((void *)0);
    es->err_data_size[i] = 0;
    es->err_data_flags[i] = 0;
  }
}

c_fn static inline void err_set_debug(ERR_STATE * es, size_t i, const char * file, int line, const char * fn) {
  CRYPTO_free(es->err_file[i], "crypto/err/err_local.h", 76);
  if (file == ((void *)0) || file[0] == '\x00')
    es->err_file[i] = ((void *)0);
  else
    if ((es->err_file[i] = CRYPTO_malloc(strlen(file) + 1, ((void *)0), 0)) != ((void *)0))
      strcpy(es->err_file[i], file);
  es->err_line[i] = line;
  CRYPTO_free(es->err_func[i], "crypto/err/err_local.h", 86);
  if (fn == ((void *)0) || fn[0] == '\x00')
    es->err_func[i] = ((void *)0);
  else
    if ((es->err_func[i] = CRYPTO_malloc(strlen(fn) + 1, ((void *)0), 0)) != ((void *)0))
      strcpy(es->err_func[i], fn);
}

c_fn static inline void err_set_data(ERR_STATE * es, size_t i, void * data, size_t datasz, int flags) {
  if ((es->err_data_flags[i] & 1) != 0)
    CRYPTO_free(es->err_data[i], "crypto/err/err_local.h", 99);
  es->err_data[i] = data;
  es->err_data_size[i] = datasz;
  es->err_data_flags[i] = flags;
}

c_fn static inline void err_clear(ERR_STATE * es, size_t i, int deall) {
  err_clear_data(es, i, (deall));
  es->err_marks[i] = 0;
  es->err_flags[i] = 0;
  es->err_buffer[i] = 0;
  es->err_line[i] = -1;
  CRYPTO_free(es->err_file[i], "crypto/err/err_local.h", 112);
  es->err_file[i] = ((void *)0);
  CRYPTO_free(es->err_func[i], "crypto/err/err_local.h", 114);
  es->err_func[i] = ((void *)0);
}

c_proto ERR_STATE * ossl_err_get_state_int(int save_sys_error);

c_fn ERR_STATE * OSSL_ERR_STATE_new(void) {
  return CRYPTO_zalloc((sizeof(ERR_STATE)), ((void *)0), 0);
}

c_fn void OSSL_ERR_STATE_save(ERR_STATE * es) {
  int i;
  ERR_STATE * thread_es;
  if (es == ((void *)0))
    return;
  for (i = 0; i < 16; i++)
    err_clear(es, i, 1);
  thread_es = ossl_err_get_state_int(1);
  if (thread_es == ((void *)0))
    return;
  memcpy(es, thread_es, (sizeof((*es))));
  memset(thread_es, 0, (sizeof((*thread_es))));
}

c_fn void OSSL_ERR_STATE_save_to_mark(ERR_STATE * es) {
  int i;
  int j;
  int count;
  int top;
  ERR_STATE * thread_es;
  if (es == ((void *)0))
    return;
  thread_es = ossl_err_get_state_int(1);
  if (thread_es == ((void *)0)) {
    for (i = 0; i < 16; ++i)
      err_clear(es, i, 1);
    es->top = es->bottom = 0;
    return;
  }
  for (count = 0, top = thread_es->top; thread_es->bottom != top && thread_es->err_marks[top] == 0; ++count)
    top = top > 0 ? top - 1 : 16 - 1;
  for (i = 0, j = top; i < count; ++i) {
    j = (j + 1) % 16;
    err_clear(es, i, 1);
    es->err_flags[i] = thread_es->err_flags[j];
    es->err_marks[i] = 0;
    es->err_buffer[i] = thread_es->err_buffer[j];
    es->err_data[i] = thread_es->err_data[j];
    es->err_data_size[i] = thread_es->err_data_size[j];
    es->err_data_flags[i] = thread_es->err_data_flags[j];
    es->err_file[i] = thread_es->err_file[j];
    es->err_line[i] = thread_es->err_line[j];
    es->err_func[i] = thread_es->err_func[j];
    thread_es->err_flags[j] = 0;
    thread_es->err_buffer[j] = 0;
    thread_es->err_data[j] = ((void *)0);
    thread_es->err_data_size[j] = 0;
    thread_es->err_data_flags[j] = 0;
    thread_es->err_file[j] = ((void *)0);
    thread_es->err_line[j] = 0;
    thread_es->err_func[j] = ((void *)0);
  }
  if (i > 0) {
    thread_es->top = top;
    es->top = i - 1;
    es->bottom = 16 - 1;
  } else {
    es->top = es->bottom = 0;
  }
  for (; i < 16; ++i)
    err_clear(es, i, 1);
}

c_fn void OSSL_ERR_STATE_restore(const ERR_STATE * es) {
  int i;
  ERR_STATE * thread_es;
  if (es == ((void *)0) || es->bottom == es->top)
    return;
  thread_es = ossl_err_get_state_int(0);
  if (thread_es == ((void *)0))
    return;
  for (i = es->bottom; i != es->top; ) {
    int top;
    i = (i + 1) % 16;
    if ((es->err_flags[i] & 2) != 0)
      continue;
    err_get_slot(thread_es);
    top = thread_es->top;
    err_clear(thread_es, top, 0);
    thread_es->err_flags[top] = es->err_flags[i];
    thread_es->err_buffer[top] = es->err_buffer[i];
    err_set_debug(thread_es, top, es->err_file[i], es->err_line[i], es->err_func[i]);
    if (es->err_data[i] != ((void *)0) && es->err_data_size[i] != 0) {
      void * data;
      size_t data_sz = es->err_data_size[i];
      data = CRYPTO_malloc(data_sz, ((void *)0), 0);
      if (data != ((void *)0)) {
        memcpy(data, es->err_data[i], data_sz);
        err_set_data(thread_es, top, data, data_sz, es->err_data_flags[i] | 1);
      }
    } else {
      err_clear_data(thread_es, top, 0);
    }
  }
}

c_tu_end sourceTU

end OpenSSL.CryptoErr.ErrSave
