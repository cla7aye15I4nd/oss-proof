import C99.DSL

set_option maxRecDepth 2000000
set_option maxHeartbeats 0

namespace OpenSSL.CryptoErr.ErrMark

open C99

c_tu_begin sourceTU "crypto/err/err_mark.c"


c_typedef unsigned long size_t;

c_fwd struct err_state_st;

c_typedef struct err_state_st ERR_STATE;

c_proto void CRYPTO_free(void * ptr, const char * file, int line);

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

c_fn int ERR_set_mark(void) {
  ERR_STATE * es;
  es = ossl_err_get_state_int(0);
  if (es == ((void *)0))
    return 0;
  if (es->bottom == es->top)
    return 0;
  es->err_marks[es->top]++;
  return 1;
}

c_fn int ERR_pop(void) {
  ERR_STATE * es;
  es = ossl_err_get_state_int(0);
  if (es == ((void *)0) || es->bottom == es->top)
    return 0;
  err_clear(es, es->top, 0);
  es->top = es->top > 0 ? es->top - 1 : 16 - 1;
  return 1;
}

c_fn int ERR_pop_to_mark(void) {
  ERR_STATE * es;
  es = ossl_err_get_state_int(0);
  if (es == ((void *)0))
    return 0;
  while (es->bottom != es->top && es->err_marks[es->top] == 0) {
    err_clear(es, es->top, 0);
    es->top = es->top > 0 ? es->top - 1 : 16 - 1;
  }
  if (es->bottom == es->top)
    return 0;
  es->err_marks[es->top].-;
  return 1;
}

c_fn int ERR_count_to_mark(void) {
  ERR_STATE * es;
  int count = 0;
  int top;
  es = ossl_err_get_state_int(1);
  if (es == ((void *)0))
    return 0;
  top = es->top;
  while (es->bottom != top && es->err_marks[top] == 0) {
    ++count;
    top = top > 0 ? top - 1 : 16 - 1;
  }
  return count;
}

c_fn int ERR_clear_last_mark(void) {
  ERR_STATE * es;
  int top;
  es = ossl_err_get_state_int(0);
  if (es == ((void *)0))
    return 0;
  top = es->top;
  while (es->bottom != top && es->err_marks[top] == 0) {
    top = top > 0 ? top - 1 : 16 - 1;
  }
  if (es->bottom == top)
    return 0;
  es->err_marks[top].-;
  return 1;
}

c_tu_end sourceTU

end OpenSSL.CryptoErr.ErrMark
