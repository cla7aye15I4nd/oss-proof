import C99.DSL

set_option maxRecDepth 2000000
set_option maxHeartbeats 0

namespace OpenSSL.CryptoUi.UiUtil

open C99

c_tu_begin sourceTU "crypto/ui/ui_util.c"


c_typedef unsigned long size_t;

c_typedef int pthread_once_t;

c_fwd struct ui_st;

c_typedef struct ui_st UI;

c_fwd struct ui_method_st;

c_typedef struct ui_method_st UI_METHOD;

c_fwd struct crypto_ex_data_st;

c_typedef struct crypto_ex_data_st CRYPTO_EX_DATA;

c_fwd struct ossl_lib_ctx_st;

c_typedef struct ossl_lib_ctx_st OSSL_LIB_CTX;

c_typedef_fn int pem_password_cb(char *, int, int, void *);

c_typedef void CRYPTO_RWLOCK;

c_fwd struct stack_st_void;

c_struct crypto_ex_data_st {
  OSSL_LIB_CTX * ctx;
  struct stack_st_void * sk;
};

c_fwd struct stack_st_void;

c_typedef_fn void CRYPTO_EX_new(void *, void *, CRYPTO_EX_DATA *, int, long, void *);

c_typedef_fn void CRYPTO_EX_free(void *, void *, CRYPTO_EX_DATA *, int, long, void *);

c_typedef_fn int CRYPTO_EX_dup(CRYPTO_EX_DATA *, const CRYPTO_EX_DATA *, void * *, int, long, void *);

c_proto int CRYPTO_get_ex_new_index(int class_index, long argl, void * argp, CRYPTO_EX_new * new_func, CRYPTO_EX_dup * dup_func, CRYPTO_EX_free * free_func);

c_pp "void * CRYPTO_zalloc(size_t, const char *, int) __attribute__((malloc));"
c_proto void * CRYPTO_zalloc(size_t num, const char * file, int line);

c_proto void * CRYPTO_memdup(const void * str, size_t siz, const char * file, int line);

c_proto void CRYPTO_free(void * ptr, const char * file, int line);

c_proto void OPENSSL_cleanse(void * ptr, size_t len);

c_typedef pthread_once_t CRYPTO_ONCE;

c_proto int CRYPTO_THREAD_run_once(CRYPTO_ONCE * once, void (*init)(void));

c_proto int PEM_def_callback(char * buf, int num, int rwflag, void * userdata);

c_proto UI * UI_new(void);

c_proto void UI_free(UI * ui);

c_proto int UI_add_input_string(UI * ui, const char * prompt, int flags, char * result_buf, int minsize, int maxsize);

c_proto int UI_add_verify_string(UI * ui, const char * prompt, int flags, char * result_buf, int minsize, int maxsize, const char * test_buf);

c_proto void * UI_get0_user_data(UI * ui);

c_proto int UI_process(UI * ui);

c_proto const UI_METHOD * UI_get_method(UI * ui);

c_fwd struct ui_string_st;

c_typedef struct ui_string_st UI_STRING;

c_fwd struct stack_st_UI_STRING;

c_enum UI_string_types {
  UIT_NONE = 0,
  UIT_PROMPT,
  UIT_VERIFY,
  UIT_BOOLEAN,
  UIT_INFO,
  UIT_ERROR
};

c_proto UI_METHOD * UI_create_method(const char * name);

c_proto void UI_destroy_method(UI_METHOD * ui_method);

c_proto int UI_method_set_opener(UI_METHOD * method, int (*opener)(UI *));

c_proto int UI_method_set_writer(UI_METHOD * method, int (*writer)(UI *, UI_STRING *));

c_proto int UI_method_set_reader(UI_METHOD * method, int (*reader)(UI *, UI_STRING *));

c_proto int UI_method_set_closer(UI_METHOD * method, int (*closer)(UI *));

c_proto int UI_method_set_ex_data(UI_METHOD * method, int idx, void * data);

c_proto const void * UI_method_get_ex_data(const UI_METHOD * method, int idx);

c_proto enum UI_string_types UI_get_string_type(UI_STRING * uis);

c_proto int UI_get_result_maxsize(UI_STRING * uis);

c_proto int UI_set_result_ex(UI * ui, UI_STRING * uis, const char * result, int len);

c_proto int UI_UTIL_read_pw(char * buf, char * buff, int size, const char * prompt, int verify);

c_struct ui_method_st {
  char * name;
  int (*ui_open_session)(UI *);
  int (*ui_write_string)(UI *, UI_STRING *);
  int (*ui_flush)(UI *);
  int (*ui_read_string)(UI *, UI_STRING *);
  int (*ui_close_session)(UI *);
  void * (*ui_duplicate_data)(UI *, void *);
  void (*ui_destroy_data)(UI *, void *);
  char * (*ui_construct_prompt)(UI *, const char *, const char *);
  CRYPTO_EX_DATA ex_data;
};

c_struct ui_string_st {
  enum UI_string_types type;
  const char * out_string;
  int input_flags;
  char * result_buf;
  size_t result_len;
  union {
    struct {
      int result_minsize;
      int result_maxsize;
      const char * test_buf;
    } string_data;
    struct {
      const char * action_desc;
      const char * ok_chars;
      const char * cancel_chars;
    } boolean_data;
  } _;
  int flags;
};

c_struct ui_st {
  const UI_METHOD * meth;
  struct stack_st_UI_STRING * strings;
  void * user_data;
  CRYPTO_EX_DATA ex_data;
  int flags;
  CRYPTO_RWLOCK * lock;
};

c_fn int UI_UTIL_read_pw_string(char * buf, int length, const char * prompt, int verify) {
  char buff[8192];
  int ret;
  ret = UI_UTIL_read_pw(buf, buff, (length > 8192) ? 8192 : length, prompt, verify);
  OPENSSL_cleanse(buff, 8192);
  return ret;
}

c_fn int UI_UTIL_read_pw(char * buf, char * buff, int size, const char * prompt, int verify) {
  int ok = -2;
  UI * ui;
  if (size < 1)
    return -1;
  ui = UI_new();
  if (ui != ((void *)0)) {
    ok = UI_add_input_string(ui, prompt, 0, buf, 0, size - 1);
    if (ok >= 0 && verify)
      ok = UI_add_verify_string(ui, prompt, 0, buff, 0, size - 1, buf);
    if (ok >= 0)
      ok = UI_process(ui);
    UI_free(ui);
  }
  return ok;
}

c_struct pem_password_cb_data {
  pem_password_cb * cb;
  int rwflag;
};

c_fn static void ui_new_method_data(void * parent, void * ptr, CRYPTO_EX_DATA * ad, int idx, long argl, void * argp) {
}

c_fn static int ui_dup_method_data(CRYPTO_EX_DATA * to, const CRYPTO_EX_DATA * from, void * * pptr, int idx, long argl, void * argp) {
  if (*pptr != ((void *)0)) {
    *pptr = CRYPTO_memdup((*pptr), (sizeof(struct pem_password_cb_data)), "crypto/ui/ui_util.c", 74);
    if (*pptr != ((void *)0))
      return 1;
  }
  return 0;
}

c_fn static void ui_free_method_data(void * parent, void * ptr, CRYPTO_EX_DATA * ad, int idx, long argl, void * argp) {
  CRYPTO_free(ptr, "crypto/ui/ui_util.c", 84);
}

c_global static CRYPTO_ONCE get_index_once = 0;

c_global static int ui_method_data_index = -1;

c_proto static int ui_method_data_index_init(void);

c_global static int ui_method_data_index_init_ossl_ret_ = 0;

c_fn static void ui_method_data_index_init_ossl_(void) {
  ui_method_data_index_init_ossl_ret_ = ui_method_data_index_init();
}

c_fn static int ui_method_data_index_init(void) {
  ui_method_data_index = CRYPTO_get_ex_new_index(14, 0, ((void *)0), ui_new_method_data, ui_dup_method_data, ui_free_method_data);
  return 1;
}

c_fn static int ui_open(UI * ui) {
  return 1;
}

c_fn static int ui_read(UI * ui, UI_STRING * uis) {
  switch (UI_get_string_type(uis)) {
  case UIT_PROMPT:
    {
      int len;
      char result[1025];
      const struct pem_password_cb_data * data = UI_method_get_ex_data(UI_get_method(ui), ui_method_data_index);
      int maxsize = UI_get_result_maxsize(uis);
      if (maxsize > 1024)
        maxsize = 1024;
      len = data->cb(result, maxsize, data->rwflag, UI_get0_user_data(ui));
      if (len > maxsize)
        return -1;
      if (len >= 0)
        result[len] = '\x00';
      if (len < 0)
        return len;
      if (UI_set_result_ex(ui, uis, result, len) >= 0)
        return 1;
      return 0;
    }
  case UIT_VERIFY:
  case UIT_NONE:
  case UIT_BOOLEAN:
  case UIT_INFO:
  case UIT_ERROR:
    break;
  }
  return 1;
}

c_fn static int ui_write(UI * ui, UI_STRING * uis) {
  return 1;
}

c_fn static int ui_close(UI * ui) {
  return 1;
}

c_fn UI_METHOD * UI_UTIL_wrap_read_pem_callback(pem_password_cb * cb, int rwflag) {
  struct pem_password_cb_data * data = ((void *)0);
  UI_METHOD * ui_method = ((void *)0);
  if ((data = CRYPTO_zalloc((sizeof((*data))), "crypto/ui/ui_util.c", 148)) == ((void *)0) || (ui_method = UI_create_method("PEM password callback wrapper")) == ((void *)0) || UI_method_set_opener(ui_method, ui_open) < 0 || UI_method_set_reader(ui_method, ui_read) < 0 || UI_method_set_writer(ui_method, ui_write) < 0 || UI_method_set_closer(ui_method, ui_close) < 0 || !(CRYPTO_THREAD_run_once(&get_index_once, ui_method_data_index_init_ossl_) ? ui_method_data_index_init_ossl_ret_ : 0) || !UI_method_set_ex_data(ui_method, ui_method_data_index, data)) {
    UI_destroy_method(ui_method);
    CRYPTO_free(data, "crypto/ui/ui_util.c", 157);
    return ((void *)0);
  }
  data->rwflag = rwflag;
  data->cb = cb != ((void *)0) ? cb : PEM_def_callback;
  return ui_method;
}

c_tu_end sourceTU

end OpenSSL.CryptoUi.UiUtil
