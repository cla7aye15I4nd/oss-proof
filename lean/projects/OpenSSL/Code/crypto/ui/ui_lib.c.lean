import C99.DSL

set_option maxRecDepth 2000000
set_option maxHeartbeats 0

namespace OpenSSL.CryptoUi.UiLib

open C99

c_tu_begin sourceTU "crypto/ui/ui_lib.c"


c_typedef unsigned long size_t;

c_pp "extern void * memcpy(void *restrict, const void *restrict, size_t) __attribute__((nothrow, nonnull(1, 2)));"
c_proto extern void * memcpy(void * __dest, const void * __src, size_t __n);

c_pp "extern void * memset(void *, int, size_t) __attribute__((nothrow, nonnull(1)));"
c_proto extern void * memset(void * __s, int __c, size_t __n);

c_pp "extern char * strchr(const char *, int) __attribute__((nothrow, pure, nonnull(1)));"
c_proto extern char * strchr(const char * __s, int __c);

c_pp "extern unsigned long strlen(const char *) __attribute__((nothrow, pure, nonnull(1)));"
c_proto extern unsigned long strlen(const char * __s);

c_fwd struct stack_st;

c_typedef struct stack_st OPENSSL_STACK;

c_typedef void (*OPENSSL_sk_freefunc)(void *);

c_typedef void (*OPENSSL_sk_freefunc_thunk)(OPENSSL_sk_freefunc, void *);

c_typedef void * (*OPENSSL_sk_copyfunc)(const void *);

c_typedef void * (*OPENSSL_sk_copyfunc_thunk)(OPENSSL_sk_copyfunc, const void *);

c_proto int OPENSSL_sk_num(const OPENSSL_STACK * arg0);

c_proto void * OPENSSL_sk_value(const OPENSSL_STACK * arg0, int arg1);

c_proto OPENSSL_STACK * OPENSSL_sk_new_null(void);

c_proto OPENSSL_STACK * OPENSSL_sk_set_thunks(OPENSSL_STACK * st, OPENSSL_sk_freefunc_thunk f_thunk);

c_typedef int (*c2lean_fp_1)(const void *, const void *);

c_proto OPENSSL_STACK * OPENSSL_sk_set_cmp_thunks(OPENSSL_STACK * st, int (*c_thunk)(c2lean_fp_1, const void *, const void *));

c_proto OPENSSL_STACK * OPENSSL_sk_set_copy_thunks(OPENSSL_STACK * st, OPENSSL_sk_copyfunc_thunk cp_thunk);

c_proto void OPENSSL_sk_pop_free(OPENSSL_STACK * st, OPENSSL_sk_freefunc func);

c_proto int OPENSSL_sk_push(OPENSSL_STACK * st, const void * data);

c_fwd struct ui_st;

c_typedef struct ui_st UI;

c_fwd struct ui_method_st;

c_typedef struct ui_method_st UI_METHOD;

c_fwd struct crypto_ex_data_st;

c_typedef struct crypto_ex_data_st CRYPTO_EX_DATA;

c_fwd struct ossl_lib_ctx_st;

c_typedef struct ossl_lib_ctx_st OSSL_LIB_CTX;

c_typedef void CRYPTO_RWLOCK;

c_proto CRYPTO_RWLOCK * CRYPTO_THREAD_lock_new(void);

c_proto void CRYPTO_THREAD_lock_free(CRYPTO_RWLOCK * lock);

c_fwd struct stack_st_void;

c_struct crypto_ex_data_st {
  OSSL_LIB_CTX * ctx;
  struct stack_st_void * sk;
};

c_fwd struct stack_st_void;

c_proto int CRYPTO_new_ex_data(int class_index, void * obj, CRYPTO_EX_DATA * ad);

c_proto void CRYPTO_free_ex_data(int class_index, void * obj, CRYPTO_EX_DATA * ad);

c_proto int CRYPTO_set_ex_data(CRYPTO_EX_DATA * ad, int idx, void * val);

c_proto void * CRYPTO_get_ex_data(const CRYPTO_EX_DATA * ad, int idx);

c_pp "void * CRYPTO_zalloc(size_t, const char *, int) __attribute__((malloc));"
c_proto void * CRYPTO_zalloc(size_t num, const char * file, int line);

c_proto char * CRYPTO_strdup(const char * str, const char * file, int line);

c_proto void CRYPTO_free(void * ptr, const char * file, int line);

c_proto void ERR_new(void);

c_proto void ERR_set_debug(const char * file, int line, const char * func);

c_proto void ERR_set_error(int lib, int reason, const char * fmt, ...);

c_proto void ERR_print_errors_cb(int (*cb)(const char *, size_t, void *), void * u);

c_proto int ossl_asprintf(char * * str, const char * format, ...);

c_proto UI * UI_new_method(const UI_METHOD * method);

c_proto void UI_free(UI * ui);

c_proto void * UI_add_user_data(UI * ui, void * user_data);

c_proto const UI_METHOD * UI_get_default_method(void);

c_proto const UI_METHOD * UI_null(void);

c_fwd struct ui_string_st;

c_typedef struct ui_string_st UI_STRING;

c_fwd struct stack_st_UI_STRING;

c_typedef void (*sk_UI_STRING_freefunc)(UI_STRING *);

c_typedef UI_STRING * (*sk_UI_STRING_copyfunc)(const UI_STRING *);

c_fn static inline void sk_UI_STRING_freefunc_thunk(OPENSSL_sk_freefunc freefunc_arg, void * ptr) {
  sk_UI_STRING_freefunc freefunc = (sk_UI_STRING_freefunc)freefunc_arg;
  freefunc((UI_STRING *)ptr);
}

c_fn static inline void * sk_UI_STRING_copyfunc_thunk(OPENSSL_sk_copyfunc copyfunc_arg, const void * ptr) {
  sk_UI_STRING_copyfunc copyfunc = (sk_UI_STRING_copyfunc)copyfunc_arg;
  return (void *)copyfunc((const UI_STRING *)ptr);
}

c_fn static inline int sk_UI_STRING_cmpfunc_thunk(int (*cmp)(const void *, const void *), const void * a, const void * b) {
  int (*realcmp)(const UI_STRING *const *, const UI_STRING *const *) = (int (*)(const UI_STRING *const *, const UI_STRING *const *))(cmp);
  const UI_STRING *const * at = (const UI_STRING *const *)a;
  const UI_STRING *const * bt = (const UI_STRING *const *)b;
  return realcmp(at, bt);
}

c_pp "__attribute__((unused))"
c_fn static inline UI_STRING * ossl_check_UI_STRING_type(UI_STRING * ptr) {
  return ptr;
}

c_pp "__attribute__((unused))"
c_fn static inline const OPENSSL_STACK * ossl_check_const_UI_STRING_sk_type(const struct stack_st_UI_STRING * sk) {
  return (const OPENSSL_STACK *)sk;
}

c_pp "__attribute__((unused))"
c_fn static inline OPENSSL_STACK * ossl_check_UI_STRING_sk_type(struct stack_st_UI_STRING * sk) {
  return (OPENSSL_STACK *)sk;
}

c_pp "__attribute__((unused))"
c_fn static inline OPENSSL_sk_freefunc ossl_check_UI_STRING_freefunc_type(sk_UI_STRING_freefunc fr) {
  return (OPENSSL_sk_freefunc)fr;
}

c_enum UI_string_types {
  UIT_NONE = 0,
  UIT_PROMPT,
  UIT_VERIFY,
  UIT_BOOLEAN,
  UIT_INFO,
  UIT_ERROR
};

c_proto const char * UI_get0_result_string(UI_STRING * uis);

c_proto int UI_get_result_string_length(UI_STRING * uis);

c_proto int UI_set_result_ex(UI * ui, UI_STRING * uis, const char * result, int len);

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

c_fn UI * UI_new(void) {
  return UI_new_method(((void *)0));
}

c_fn UI * UI_new_method(const UI_METHOD * method) {
  UI * ret = CRYPTO_zalloc((sizeof((*ret))), "crypto/ui/ui_lib.c", 25);
  if (ret == ((void *)0))
    return ((void *)0);
  ret->lock = CRYPTO_THREAD_lock_new();
  if (ret->lock == ((void *)0)) {
    (ERR_new(), ERR_set_debug("crypto/ui/ui_lib.c", 32, __func__), ERR_set_error)((40), ((15 | (2 << 18L))), ((void *)0));
    CRYPTO_free(ret, "crypto/ui/ui_lib.c", 33);
    return ((void *)0);
  }
  if (method == ((void *)0))
    method = UI_get_default_method();
  if (method == ((void *)0))
    method = UI_null();
  ret->meth = method;
  if (!CRYPTO_new_ex_data(11, ret, &ret->ex_data)) {
    UI_free(ret);
    return ((void *)0);
  }
  return ret;
}

c_fn static void free_string(UI_STRING * uis) {
  if (uis->flags & 1) {
    CRYPTO_free((char *)uis->out_string, "crypto/ui/ui_lib.c", 53);
    switch (uis->type) {
    case UIT_BOOLEAN:
      CRYPTO_free((char *)uis->_.boolean_data.action_desc, "crypto/ui/ui_lib.c", 56);
    CRYPTO_free((char *)uis->_.boolean_data.ok_chars, "crypto/ui/ui_lib.c", 57);
    CRYPTO_free((char *)uis->_.boolean_data.cancel_chars, "crypto/ui/ui_lib.c", 58);
    break;
    case UIT_NONE:
    case UIT_PROMPT:
    case UIT_VERIFY:
    case UIT_ERROR:
    case UIT_INFO:
      break;
    }
  }
  CRYPTO_free(uis, "crypto/ui/ui_lib.c", 68);
}

c_fn void UI_free(UI * ui) {
  if (ui == ((void *)0))
    return;
  if ((ui->flags & 2) != 0) {
    ui->meth->ui_destroy_data(ui, ui->user_data);
  }
  OPENSSL_sk_pop_free(ossl_check_UI_STRING_sk_type(ui->strings), ossl_check_UI_STRING_freefunc_type(free_string));
  CRYPTO_free_ex_data(11, ui, &ui->ex_data);
  CRYPTO_THREAD_lock_free(ui->lock);
  CRYPTO_free(ui, "crypto/ui/ui_lib.c", 81);
}

c_fn static int allocate_string_stack(UI * ui) {
  if (ui->strings == ((void *)0)) {
    ui->strings = ((struct stack_st_UI_STRING *)OPENSSL_sk_set_thunks(OPENSSL_sk_set_copy_thunks(OPENSSL_sk_set_cmp_thunks(OPENSSL_sk_new_null(), sk_UI_STRING_cmpfunc_thunk), sk_UI_STRING_copyfunc_thunk), sk_UI_STRING_freefunc_thunk));
    if (ui->strings == ((void *)0)) {
      return -1;
    }
  }
  return 0;
}

c_fn static UI_STRING * general_allocate_prompt(UI * ui, const char * prompt, int prompt_freeable, enum UI_string_types type, int input_flags, char * result_buf) {
  UI_STRING * ret = ((void *)0);
  if (prompt == ((void *)0)) {
    (ERR_new(), ERR_set_debug("crypto/ui/ui_lib.c", 103, __func__), ERR_set_error)((40), ((258 | ((1 << 18L) | (2 << 18L)))), ((void *)0));
  } else
    if ((type == UIT_PROMPT || type == UIT_VERIFY || type == UIT_BOOLEAN) && result_buf == ((void *)0)) {
      (ERR_new(), ERR_set_debug("crypto/ui/ui_lib.c", 107, __func__), ERR_set_error)((40), (105), ((void *)0));
    } else
      if ((ret = CRYPTO_zalloc((sizeof((*ret))), "crypto/ui/ui_lib.c", 108)) != ((void *)0)) {
        ret->out_string = prompt;
        ret->flags = prompt_freeable ? 1 : 0;
        ret->input_flags = input_flags;
        ret->type = type;
        ret->result_buf = result_buf;
      }
  return ret;
}

c_fn static int general_allocate_string(UI * ui, const char * prompt, int prompt_freeable, enum UI_string_types type, int input_flags, char * result_buf, int minsize, int maxsize, const char * test_buf) {
  int ret = -1;
  UI_STRING * s = general_allocate_prompt(ui, prompt, prompt_freeable, type, input_flags, result_buf);
  if (s != ((void *)0)) {
    if (allocate_string_stack(ui) >= 0) {
      s->_.string_data.result_minsize = minsize;
      s->_.string_data.result_maxsize = maxsize;
      s->_.string_data.test_buf = test_buf;
      ret = OPENSSL_sk_push(ossl_check_UI_STRING_sk_type(ui->strings), ossl_check_UI_STRING_type(s));
      if (ret <= 0) {
        ret.-;
        free_string(s);
      }
    } else
      free_string(s);
  }
  return ret;
}

c_fn static int general_allocate_boolean(UI * ui, const char * prompt, const char * action_desc, const char * ok_chars, const char * cancel_chars, int prompt_freeable, enum UI_string_types type, int input_flags, char * result_buf) {
  int ret = -1;
  UI_STRING * s;
  const char * p;
  if (ok_chars == ((void *)0)) {
    (ERR_new(), ERR_set_debug("crypto/ui/ui_lib.c", 159, __func__), ERR_set_error)((40), ((258 | ((1 << 18L) | (2 << 18L)))), ((void *)0));
  } else
    if (cancel_chars == ((void *)0)) {
      (ERR_new(), ERR_set_debug("crypto/ui/ui_lib.c", 161, __func__), ERR_set_error)((40), ((258 | ((1 << 18L) | (2 << 18L)))), ((void *)0));
    } else {
      for (p = ok_chars; *p != '\x00'; p++) {
        if (strchr(cancel_chars, *p) != ((void *)0)) {
          (ERR_new(), ERR_set_debug("crypto/ui/ui_lib.c", 165, __func__), ERR_set_error)((40), (104), ((void *)0));
        }
      }
      s = general_allocate_prompt(ui, prompt, prompt_freeable, type, input_flags, result_buf);
      if (s != ((void *)0)) {
        if (allocate_string_stack(ui) >= 0) {
          s->_.boolean_data.action_desc = action_desc;
          s->_.boolean_data.ok_chars = ok_chars;
          s->_.boolean_data.cancel_chars = cancel_chars;
          ret = OPENSSL_sk_push(ossl_check_UI_STRING_sk_type(ui->strings), ossl_check_UI_STRING_type(s));
          if (ret <= 0) {
            ret.-;
            free_string(s);
          }
        } else
          free_string(s);
      }
    }
  return ret;
}

c_fn int UI_add_input_string(UI * ui, const char * prompt, int flags, char * result_buf, int minsize, int maxsize) {
  return general_allocate_string(ui, prompt, 0, UIT_PROMPT, flags, result_buf, minsize, maxsize, ((void *)0));
}

c_fn int UI_dup_input_string(UI * ui, const char * prompt, int flags, char * result_buf, int minsize, int maxsize) {
  char * prompt_copy = ((void *)0);
  int ret;
  if (prompt != ((void *)0)) {
    prompt_copy = CRYPTO_strdup(prompt, "crypto/ui/ui_lib.c", 212);
    if (prompt_copy == ((void *)0))
      return 0;
  }
  ret = general_allocate_string(ui, prompt_copy, 1, UIT_PROMPT, flags, result_buf, minsize, maxsize, ((void *)0));
  if (ret <= 0)
    CRYPTO_free(prompt_copy, "crypto/ui/ui_lib.c", 221);
  return ret;
}

c_fn int UI_add_verify_string(UI * ui, const char * prompt, int flags, char * result_buf, int minsize, int maxsize, const char * test_buf) {
  return general_allocate_string(ui, prompt, 0, UIT_VERIFY, flags, result_buf, minsize, maxsize, test_buf);
}

c_fn int UI_dup_verify_string(UI * ui, const char * prompt, int flags, char * result_buf, int minsize, int maxsize, const char * test_buf) {
  char * prompt_copy = ((void *)0);
  int ret;
  if (prompt != ((void *)0)) {
    prompt_copy = CRYPTO_strdup(prompt, "crypto/ui/ui_lib.c", 243);
    if (prompt_copy == ((void *)0))
      return -1;
  }
  ret = general_allocate_string(ui, prompt_copy, 1, UIT_VERIFY, flags, result_buf, minsize, maxsize, test_buf);
  if (ret <= 0)
    CRYPTO_free(prompt_copy, "crypto/ui/ui_lib.c", 252);
  return ret;
}

c_fn int UI_add_input_boolean(UI * ui, const char * prompt, const char * action_desc, const char * ok_chars, const char * cancel_chars, int flags, char * result_buf) {
  return general_allocate_boolean(ui, prompt, action_desc, ok_chars, cancel_chars, 0, UIT_BOOLEAN, flags, result_buf);
}

c_fn int UI_dup_input_boolean(UI * ui, const char * prompt, const char * action_desc, const char * ok_chars, const char * cancel_chars, int flags, char * result_buf) {
  char * prompt_copy = ((void *)0);
  char * action_desc_copy = ((void *)0);
  char * ok_chars_copy = ((void *)0);
  char * cancel_chars_copy = ((void *)0);
  int ret;
  if (prompt != ((void *)0)) {
    prompt_copy = CRYPTO_strdup(prompt, "crypto/ui/ui_lib.c", 276);
    if (prompt_copy == ((void *)0))
      goto err;
  }
  if (action_desc != ((void *)0)) {
    action_desc_copy = CRYPTO_strdup(action_desc, "crypto/ui/ui_lib.c", 282);
    if (action_desc_copy == ((void *)0))
      goto err;
  }
  if (ok_chars != ((void *)0)) {
    ok_chars_copy = CRYPTO_strdup(ok_chars, "crypto/ui/ui_lib.c", 288);
    if (ok_chars_copy == ((void *)0))
      goto err;
  }
  if (cancel_chars != ((void *)0)) {
    cancel_chars_copy = CRYPTO_strdup(cancel_chars, "crypto/ui/ui_lib.c", 294);
    if (cancel_chars_copy == ((void *)0))
      goto err;
  }
  ret = general_allocate_boolean(ui, prompt_copy, action_desc_copy, ok_chars_copy, cancel_chars_copy, 1, UIT_BOOLEAN, flags, result_buf);
  if (ret <= 0)
    goto err;
  return ret;
  err:
  CRYPTO_free(prompt_copy, "crypto/ui/ui_lib.c", 308);
  CRYPTO_free(action_desc_copy, "crypto/ui/ui_lib.c", 309);
  CRYPTO_free(ok_chars_copy, "crypto/ui/ui_lib.c", 310);
  CRYPTO_free(cancel_chars_copy, "crypto/ui/ui_lib.c", 311);
  return -1;
}

c_fn int UI_add_info_string(UI * ui, const char * text) {
  return general_allocate_string(ui, text, 0, UIT_INFO, 0, ((void *)0), 0, 0, ((void *)0));
}

c_fn int UI_dup_info_string(UI * ui, const char * text) {
  char * text_copy = ((void *)0);
  int ret;
  if (text != ((void *)0)) {
    text_copy = CRYPTO_strdup(text, "crypto/ui/ui_lib.c", 327);
    if (text_copy == ((void *)0))
      return -1;
  }
  ret = general_allocate_string(ui, text_copy, 1, UIT_INFO, 0, ((void *)0), 0, 0, ((void *)0));
  if (ret <= 0)
    CRYPTO_free(text_copy, "crypto/ui/ui_lib.c", 335);
  return ret;
}

c_fn int UI_add_error_string(UI * ui, const char * text) {
  return general_allocate_string(ui, text, 0, UIT_ERROR, 0, ((void *)0), 0, 0, ((void *)0));
}

c_fn int UI_dup_error_string(UI * ui, const char * text) {
  char * text_copy = ((void *)0);
  int ret;
  if (text != ((void *)0)) {
    text_copy = CRYPTO_strdup(text, "crypto/ui/ui_lib.c", 351);
    if (text_copy == ((void *)0))
      return -1;
  }
  ret = general_allocate_string(ui, text_copy, 1, UIT_ERROR, 0, ((void *)0), 0, 0, ((void *)0));
  if (ret <= 0)
    CRYPTO_free(text_copy, "crypto/ui/ui_lib.c", 359);
  return ret;
}

c_fn char * UI_construct_prompt(UI * ui, const char * phrase_desc, const char * object_name) {
  char * prompt = ((void *)0);
  if (ui != ((void *)0) && ui->meth != ((void *)0) && ui->meth->ui_construct_prompt != ((void *)0))
    prompt = ui->meth->ui_construct_prompt(ui, phrase_desc, object_name);
  else {
    int rv;
    if (phrase_desc == ((void *)0))
      return ((void *)0);
    if (object_name != ((void *)0))
      rv = ossl_asprintf(&prompt, "Enter %s for %s:", phrase_desc, object_name);
    else
      rv = ossl_asprintf(&prompt, "Enter %s:", phrase_desc);
    if (rv < 0)
      return ((void *)0);
  }
  return prompt;
}

c_fn void * UI_add_user_data(UI * ui, void * user_data) {
  void * old_data = ui->user_data;
  if ((ui->flags & 2) != 0) {
    ui->meth->ui_destroy_data(ui, old_data);
    old_data = ((void *)0);
  }
  ui->user_data = user_data;
  ui->flags &= ~2;
  return old_data;
}

c_fn int UI_dup_user_data(UI * ui, void * user_data) {
  void * duplicate = ((void *)0);
  if (ui->meth->ui_duplicate_data == ((void *)0) || ui->meth->ui_destroy_data == ((void *)0)) {
    (ERR_new(), ERR_set_debug("crypto/ui/ui_lib.c", 405, __func__), ERR_set_error)((40), (112), ((void *)0));
    return -1;
  }
  duplicate = ui->meth->ui_duplicate_data(ui, user_data);
  if (duplicate == ((void *)0)) {
    (ERR_new(), ERR_set_debug("crypto/ui/ui_lib.c", 411, __func__), ERR_set_error)((40), ((40 | (2 << 18L))), ((void *)0));
    return -1;
  }
  (void)UI_add_user_data(ui, duplicate);
  ui->flags |= 2;
  return 0;
}

c_fn void * UI_get0_user_data(UI * ui) {
  return ui->user_data;
}

c_fn const char * UI_get0_result(UI * ui, int i) {
  if (i < 0) {
    (ERR_new(), ERR_set_debug("crypto/ui/ui_lib.c", 429, __func__), ERR_set_error)((40), (103), ((void *)0));
    return ((void *)0);
  }
  if (i >= OPENSSL_sk_num(ossl_check_const_UI_STRING_sk_type(ui->strings))) {
    (ERR_new(), ERR_set_debug("crypto/ui/ui_lib.c", 433, __func__), ERR_set_error)((40), (102), ((void *)0));
    return ((void *)0);
  }
  return UI_get0_result_string(((UI_STRING *)OPENSSL_sk_value(ossl_check_const_UI_STRING_sk_type(ui->strings), (i))));
}

c_fn int UI_get_result_length(UI * ui, int i) {
  if (i < 0) {
    (ERR_new(), ERR_set_debug("crypto/ui/ui_lib.c", 442, __func__), ERR_set_error)((40), (103), ((void *)0));
    return -1;
  }
  if (i >= OPENSSL_sk_num(ossl_check_const_UI_STRING_sk_type(ui->strings))) {
    (ERR_new(), ERR_set_debug("crypto/ui/ui_lib.c", 446, __func__), ERR_set_error)((40), (102), ((void *)0));
    return -1;
  }
  return UI_get_result_string_length(((UI_STRING *)OPENSSL_sk_value(ossl_check_const_UI_STRING_sk_type(ui->strings), (i))));
}

c_fn static int print_error(const char * str, size_t len, UI * ui) {
  UI_STRING uis;
  memset(&uis, 0, (sizeof((uis))));
  uis.type = UIT_ERROR;
  uis.out_string = str;
  if (ui->meth->ui_write_string != ((void *)0) && ui->meth->ui_write_string(ui, &uis) <= 0)
    return -1;
  return 0;
}

c_fn int UI_process(UI * ui) {
  int i;
  int ok = 0;
  const char * state = "processing";
  if (ui->meth->ui_open_session != ((void *)0) && ui->meth->ui_open_session(ui) <= 0) {
    state = "opening session";
    ok = -1;
    goto err;
  }
  if (ui->flags & 256)
    ERR_print_errors_cb((int (*)(const char *, size_t, void *))print_error, (void *)ui);
  for (i = 0; i < OPENSSL_sk_num(ossl_check_const_UI_STRING_sk_type(ui->strings)); i++) {
    if (ui->meth->ui_write_string != ((void *)0) && (ui->meth->ui_write_string(ui, ((UI_STRING *)OPENSSL_sk_value(ossl_check_const_UI_STRING_sk_type(ui->strings), (i)))) <= 0)) {
      state = "writing strings";
      ok = -1;
      goto err;
    }
  }
  if (ui->meth->ui_flush != ((void *)0))
    switch (ui->meth->ui_flush(ui)) {
    case -1:
      ui->flags &= ~1;
    ok = -2;
    goto err;
    case 0:
      state = "flushing";
    ok = -1;
    goto err;
    default:
      ok = 0;
    break;
    }
  for (i = 0; i < OPENSSL_sk_num(ossl_check_const_UI_STRING_sk_type(ui->strings)); i++) {
    if (ui->meth->ui_read_string != ((void *)0)) {
      switch (ui->meth->ui_read_string(ui, ((UI_STRING *)OPENSSL_sk_value(ossl_check_const_UI_STRING_sk_type(ui->strings), (i))))) {
      case -1:
        ui->flags &= ~1;
      ok = -2;
      goto err;
      case 0:
        state = "reading strings";
      ok = -1;
      goto err;
      default:
        ok = 0;
      break;
      }
    } else {
      ui->flags &= ~1;
      ok = -2;
      goto err;
    }
  }
  state = ((void *)0);
  err:
  if (ui->meth->ui_close_session != ((void *)0) && ui->meth->ui_close_session(ui) <= 0) {
    if (state == ((void *)0))
      state = "closing session";
    ok = -1;
  }
  if (ok == -1)
    (ERR_new(), ERR_set_debug("crypto/ui/ui_lib.c", 543, __func__), ERR_set_error)(40, 107, "while %s", state);
  return ok;
}

c_fn int UI_ctrl(UI * ui, int cmd, long i, void * p, void (*f)(void)) {
  if (ui == ((void *)0)) {
    (ERR_new(), ERR_set_debug("crypto/ui/ui_lib.c", 550, __func__), ERR_set_error)((40), ((258 | ((1 << 18L) | (2 << 18L)))), ((void *)0));
    return -1;
  }
  switch (cmd) {
  case 1:
    {
      int save_flag = !!(ui->flags & 256);
      if (i)
        ui->flags |= 256;
      else
        ui->flags &= ~256;
      return save_flag;
    }
  case 2:
    return !!(ui->flags & 1);
  default:
    break;
  }
  (ERR_new(), ERR_set_debug("crypto/ui/ui_lib.c", 567, __func__), ERR_set_error)((40), (106), ((void *)0));
  return -1;
}

c_fn int UI_set_ex_data(UI * r, int idx, void * arg) {
  return CRYPTO_set_ex_data(&r->ex_data, idx, arg);
}

c_fn void * UI_get_ex_data(const UI * r, int idx) {
  return CRYPTO_get_ex_data(&r->ex_data, idx);
}

c_fn const UI_METHOD * UI_get_method(UI * ui) {
  return ui->meth;
}

c_fn const UI_METHOD * UI_set_method(UI * ui, const UI_METHOD * meth) {
  ui->meth = meth;
  return ui->meth;
}

c_fn UI_METHOD * UI_create_method(const char * name) {
  UI_METHOD * ui_method = ((void *)0);
  if ((ui_method = CRYPTO_zalloc((sizeof((*ui_method))), "crypto/ui/ui_lib.c", 596)) == ((void *)0) || (ui_method->name = CRYPTO_strdup(name, "crypto/ui/ui_lib.c", 597)) == ((void *)0) || !CRYPTO_new_ex_data(14, ui_method, &ui_method->ex_data)) {
    if (ui_method != ((void *)0)) {
      if (ui_method->name != ((void *)0))
        (ERR_new(), ERR_set_debug("crypto/ui/ui_lib.c", 607, __func__), ERR_set_error)((40), ((15 | (2 << 18L))), ((void *)0));
      CRYPTO_free(ui_method->name, "crypto/ui/ui_lib.c", 608);
    }
    CRYPTO_free(ui_method, "crypto/ui/ui_lib.c", 610);
    return ((void *)0);
  }
  return ui_method;
}

c_fn void UI_destroy_method(UI_METHOD * ui_method) {
  if (ui_method == ((void *)0))
    return;
  CRYPTO_free_ex_data(14, ui_method, &ui_method->ex_data);
  CRYPTO_free(ui_method->name, "crypto/ui/ui_lib.c", 627);
  ui_method->name = ((void *)0);
  CRYPTO_free(ui_method, "crypto/ui/ui_lib.c", 629);
}

c_fn int UI_method_set_opener(UI_METHOD * method, int (*opener)(UI *)) {
  if (method != ((void *)0)) {
    method->ui_open_session = opener;
    return 0;
  }
  return -1;
}

c_fn int UI_method_set_writer(UI_METHOD * method, int (*writer)(UI *, UI_STRING *)) {
  if (method != ((void *)0)) {
    method->ui_write_string = writer;
    return 0;
  }
  return -1;
}

c_fn int UI_method_set_flusher(UI_METHOD * method, int (*flusher)(UI *)) {
  if (method != ((void *)0)) {
    method->ui_flush = flusher;
    return 0;
  }
  return -1;
}

c_fn int UI_method_set_reader(UI_METHOD * method, int (*reader)(UI *, UI_STRING *)) {
  if (method != ((void *)0)) {
    method->ui_read_string = reader;
    return 0;
  }
  return -1;
}

c_fn int UI_method_set_closer(UI_METHOD * method, int (*closer)(UI *)) {
  if (method != ((void *)0)) {
    method->ui_close_session = closer;
    return 0;
  }
  return -1;
}

c_fn int UI_method_set_data_duplicator(UI_METHOD * method, void * (*duplicator)(UI *, void *), void (*destructor)(UI *, void *)) {
  if (method != ((void *)0)) {
    method->ui_duplicate_data = duplicator;
    method->ui_destroy_data = destructor;
    return 0;
  }
  return -1;
}

c_fn int UI_method_set_prompt_constructor(UI_METHOD * method, char * (*prompt_constructor)(UI *, const char *, const char *)) {
  if (method != ((void *)0)) {
    method->ui_construct_prompt = prompt_constructor;
    return 0;
  }
  return -1;
}

c_fn int UI_method_set_ex_data(UI_METHOD * method, int idx, void * data) {
  return CRYPTO_set_ex_data(&method->ex_data, idx, data);
}

c_typedef int (*c2lean_fnret_1)(UI *);

c_fn c2lean_fnret_1 UI_method_get_opener(const UI_METHOD * method) {
  if (method != ((void *)0))
    return method->ui_open_session;
  return ((void *)0);
}

c_typedef int (*c2lean_fnret_2)(UI *, UI_STRING *);

c_fn c2lean_fnret_2 UI_method_get_writer(const UI_METHOD * method) {
  if (method != ((void *)0))
    return method->ui_write_string;
  return ((void *)0);
}

c_fn c2lean_fnret_1 UI_method_get_flusher(const UI_METHOD * method) {
  if (method != ((void *)0))
    return method->ui_flush;
  return ((void *)0);
}

c_fn c2lean_fnret_2 UI_method_get_reader(const UI_METHOD * method) {
  if (method != ((void *)0))
    return method->ui_read_string;
  return ((void *)0);
}

c_fn c2lean_fnret_1 UI_method_get_closer(const UI_METHOD * method) {
  if (method != ((void *)0))
    return method->ui_close_session;
  return ((void *)0);
}

c_typedef char * (*c2lean_fnret_3)(UI *, const char *, const char *);

c_fn c2lean_fnret_3 UI_method_get_prompt_constructor(const UI_METHOD * method) {
  if (method != ((void *)0))
    return method->ui_construct_prompt;
  return ((void *)0);
}

c_typedef void * (*c2lean_fnret_4)(UI *, void *);

c_fn c2lean_fnret_4 UI_method_get_data_duplicator(const UI_METHOD * method) {
  if (method != ((void *)0))
    return method->ui_duplicate_data;
  return ((void *)0);
}

c_typedef void (*c2lean_fnret_5)(UI *, void *);

c_fn c2lean_fnret_5 UI_method_get_data_destructor(const UI_METHOD * method) {
  if (method != ((void *)0))
    return method->ui_destroy_data;
  return ((void *)0);
}

c_fn const void * UI_method_get_ex_data(const UI_METHOD * method, int idx) {
  return CRYPTO_get_ex_data(&method->ex_data, idx);
}

c_fn enum UI_string_types UI_get_string_type(UI_STRING * uis) {
  return uis->type;
}

c_fn int UI_get_input_flags(UI_STRING * uis) {
  return uis->input_flags;
}

c_fn const char * UI_get0_output_string(UI_STRING * uis) {
  return uis->out_string;
}

c_fn const char * UI_get0_action_string(UI_STRING * uis) {
  switch (uis->type) {
  case UIT_BOOLEAN:
    return uis->_.boolean_data.action_desc;
  case UIT_PROMPT:
  case UIT_NONE:
  case UIT_VERIFY:
  case UIT_INFO:
  case UIT_ERROR:
    break;
  }
  return ((void *)0);
}

c_fn const char * UI_get0_result_string(UI_STRING * uis) {
  switch (uis->type) {
  case UIT_PROMPT:
  case UIT_VERIFY:
    return uis->result_buf;
  case UIT_NONE:
  case UIT_BOOLEAN:
  case UIT_INFO:
  case UIT_ERROR:
    break;
  }
  return ((void *)0);
}

c_fn int UI_get_result_string_length(UI_STRING * uis) {
  switch (uis->type) {
  case UIT_PROMPT:
  case UIT_VERIFY:
    return (int)uis->result_len;
  case UIT_NONE:
  case UIT_BOOLEAN:
  case UIT_INFO:
  case UIT_ERROR:
    break;
  }
  return -1;
}

c_fn const char * UI_get0_test_string(UI_STRING * uis) {
  switch (uis->type) {
  case UIT_VERIFY:
    return uis->_.string_data.test_buf;
  case UIT_NONE:
  case UIT_BOOLEAN:
  case UIT_INFO:
  case UIT_ERROR:
  case UIT_PROMPT:
    break;
  }
  return ((void *)0);
}

c_fn int UI_get_result_minsize(UI_STRING * uis) {
  switch (uis->type) {
  case UIT_PROMPT:
  case UIT_VERIFY:
    return uis->_.string_data.result_minsize;
  case UIT_NONE:
  case UIT_INFO:
  case UIT_ERROR:
  case UIT_BOOLEAN:
    break;
  }
  return -1;
}

c_fn int UI_get_result_maxsize(UI_STRING * uis) {
  switch (uis->type) {
  case UIT_PROMPT:
  case UIT_VERIFY:
    return uis->_.string_data.result_maxsize;
  case UIT_NONE:
  case UIT_INFO:
  case UIT_ERROR:
  case UIT_BOOLEAN:
    break;
  }
  return -1;
}

c_fn int UI_set_result(UI * ui, UI_STRING * uis, const char * result) {
  return UI_set_result_ex(ui, uis, result, (int)strlen(result));
}

c_fn int UI_set_result_ex(UI * ui, UI_STRING * uis, const char * result, int len) {
  ui->flags &= ~1;
  switch (uis->type) {
  case UIT_PROMPT:
  case UIT_VERIFY:
    if (len < uis->_.string_data.result_minsize) {
      ui->flags |= 1;
      (ERR_new(), ERR_set_debug("crypto/ui/ui_lib.c", 888, __func__), ERR_set_error)(40, 101, "You must type in %d to %d characters", uis->_.string_data.result_minsize, uis->_.string_data.result_maxsize);
      return -1;
    }
  if (len > uis->_.string_data.result_maxsize) {
    ui->flags |= 1;
    (ERR_new(), ERR_set_debug("crypto/ui/ui_lib.c", 896, __func__), ERR_set_error)(40, 100, "You must type in %d to %d characters", uis->_.string_data.result_minsize, uis->_.string_data.result_maxsize);
    return -1;
  }
  if (uis->result_buf == ((void *)0)) {
    (ERR_new(), ERR_set_debug("crypto/ui/ui_lib.c", 904, __func__), ERR_set_error)((40), (105), ((void *)0));
    return -1;
  }
  memcpy(uis->result_buf, result, len);
  if (len <= uis->_.string_data.result_maxsize)
    uis->result_buf[len] = '\x00';
  uis->result_len = len;
  break;
  case UIT_BOOLEAN:
    {
      const char * p;
      if (uis->result_buf == ((void *)0)) {
        (ERR_new(), ERR_set_debug("crypto/ui/ui_lib.c", 917, __func__), ERR_set_error)((40), (105), ((void *)0));
        return -1;
      }
      uis->result_buf[0] = '\x00';
      for (p = result; *p; p++) {
        if (strchr(uis->_.boolean_data.ok_chars, *p)) {
          uis->result_buf[0] = uis->_.boolean_data.ok_chars[0];
          break;
        }
        if (strchr(uis->_.boolean_data.cancel_chars, *p)) {
          uis->result_buf[0] = uis->_.boolean_data.cancel_chars[0];
          break;
        }
      }
    }
  case UIT_NONE:
  case UIT_INFO:
  case UIT_ERROR:
    break;
  }
  return 0;
}

c_tu_end sourceTU

end OpenSSL.CryptoUi.UiLib
