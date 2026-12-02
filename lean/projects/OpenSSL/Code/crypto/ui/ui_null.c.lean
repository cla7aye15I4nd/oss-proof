import C99.DSL

set_option maxRecDepth 2000000
set_option maxHeartbeats 0

namespace OpenSSL.CryptoUi.UiNull

open C99

c_tu_begin sourceTU "crypto/ui/ui_null.c"


c_typedef unsigned long size_t;

c_fwd struct ui_st;

c_typedef struct ui_st UI;

c_fwd struct ui_method_st;

c_typedef struct ui_method_st UI_METHOD;

c_fwd struct crypto_ex_data_st;

c_typedef struct crypto_ex_data_st CRYPTO_EX_DATA;

c_fwd struct ossl_lib_ctx_st;

c_typedef struct ossl_lib_ctx_st OSSL_LIB_CTX;

c_typedef void CRYPTO_RWLOCK;

c_fwd struct stack_st_void;

c_struct crypto_ex_data_st {
  OSSL_LIB_CTX * ctx;
  struct stack_st_void * sk;
};

c_fwd struct stack_st_void;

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

c_global static const UI_METHOD ui_null = { "OpenSSL NULL UI", ((void *)0), ((void *)0), ((void *)0), ((void *)0), ((void *)0), ((void *)0) };

c_fn const UI_METHOD * UI_null(void) {
  return &ui_null;
}

c_tu_end sourceTU

end OpenSSL.CryptoUi.UiNull
