import C99.DSL

set_option maxRecDepth 2000000
set_option maxHeartbeats 0

namespace OpenSSL.Crypto.Passphrase

open C99

c_tu_begin sourceTU "crypto/passphrase.c"


c_typedef unsigned long size_t;

c_fwd struct ui_st;

c_typedef struct ui_st UI;

c_fwd struct ui_method_st;

c_typedef struct ui_method_st UI_METHOD;

c_fwd struct ossl_param_st;

c_typedef struct ossl_param_st OSSL_PARAM;

c_typedef_fn int pem_password_cb(char *, int, int, void *);

c_struct ossl_param_st {
  const char * key;
  unsigned int data_type;
  void * data;
  size_t data_size;
  size_t return_size;
};

c_typedef_fn int OSSL_PASSPHRASE_CALLBACK(char *, size_t, size_t *, const OSSL_PARAM *, void *);

c_pp "void * CRYPTO_malloc(size_t, const char *, int) __attribute__((malloc));"
c_proto void * CRYPTO_malloc(size_t num, const char * file, int line);

c_pp "void * CRYPTO_zalloc(size_t, const char *, int) __attribute__((malloc));"
c_proto void * CRYPTO_zalloc(size_t num, const char * file, int line);

c_proto void * CRYPTO_memdup(const void * str, size_t siz, const char * file, int line);

c_proto void CRYPTO_free(void * ptr, const char * file, int line);

c_proto void CRYPTO_clear_free(void * ptr, size_t num, const char * file, int line);

c_proto void * CRYPTO_clear_realloc(void * addr, size_t old_num, size_t num, const char * file, int line);

c_proto void OPENSSL_cleanse(void * ptr, size_t len);

c_proto void ERR_new(void);

c_proto void ERR_set_debug(const char * file, int line, const char * func);

c_proto void ERR_set_error(int lib, int reason, const char * fmt, ...);

c_pp "extern void * memcpy(void *restrict, const void *restrict, size_t) __attribute__((nothrow, nonnull(1, 2)));"
c_proto extern void * memcpy(void * __dest, const void * __src, size_t __n);

c_pp "extern void * memset(void *, int, size_t) __attribute__((nothrow, nonnull(1)));"
c_proto extern void * memset(void * __s, int __c, size_t __n);

c_proto const OSSL_PARAM * OSSL_PARAM_locate_const(const OSSL_PARAM * p, const char * key);

c_proto UI * UI_new(void);

c_proto void UI_free(UI * ui);

c_proto int UI_add_input_string(UI * ui, const char * prompt, int flags, char * result_buf, int minsize, int maxsize);

c_proto int UI_add_verify_string(UI * ui, const char * prompt, int flags, char * result_buf, int minsize, int maxsize, const char * test_buf);

c_proto char * UI_construct_prompt(UI * ui_method, const char * phrase_desc, const char * object_name);

c_proto void * UI_add_user_data(UI * ui, void * user_data);

c_proto int UI_get_result_length(UI * ui, int i);

c_proto int UI_process(UI * ui);

c_proto const UI_METHOD * UI_set_method(UI * ui, const UI_METHOD * meth);

c_proto void UI_destroy_method(UI_METHOD * ui_method);

c_proto UI_METHOD * UI_UTIL_wrap_read_pem_callback(pem_password_cb * cb, int rwflag);

c_global extern const char *const OSSL_PASSPHRASE_PARAM_info;

c_enum { is_expl_passphrase = 1, is_pem_password, is_ossl_passphrase, is_ui_method };

c_struct ossl_passphrase_data_st {
  unsigned int type;
  union {
    struct {
      char * passphrase_copy;
      size_t passphrase_len;
    } expl_passphrase;
    struct {
      pem_password_cb * password_cb;
      void * password_cbarg;
    } pem_password;
    struct {
      OSSL_PASSPHRASE_CALLBACK * passphrase_cb;
      void * passphrase_cbarg;
    } ossl_passphrase;
    struct {
      const UI_METHOD * ui_method;
      void * ui_method_data;
    } ui_method;
  } _;
  unsigned int flag_cache_passphrase : 1;
  char * cached_passphrase;
  size_t cached_passphrase_len;
};

c_proto void ossl_pw_clear_passphrase_data(struct ossl_passphrase_data_st * data);

c_proto void ossl_pw_clear_passphrase_cache(struct ossl_passphrase_data_st * data);

c_proto int ossl_pw_get_passphrase(char * pass, size_t pass_size, size_t * pass_len, const OSSL_PARAM * params, int verify, struct ossl_passphrase_data_st * data);

c_fn void ossl_pw_clear_passphrase_data(struct ossl_passphrase_data_st * data) {
  if (data != ((void *)0)) {
    if (data->type == is_expl_passphrase)
      CRYPTO_clear_free(data->_.expl_passphrase.passphrase_copy, data->_.expl_passphrase.passphrase_len, "crypto/passphrase.c", 21);
    ossl_pw_clear_passphrase_cache(data);
    memset(data, 0, (sizeof((*data))));
  }
}

c_fn void ossl_pw_clear_passphrase_cache(struct ossl_passphrase_data_st * data) {
  CRYPTO_clear_free(data->cached_passphrase, data->cached_passphrase_len, "crypto/passphrase.c", 29);
  data->cached_passphrase = ((void *)0);
}

c_fn int ossl_pw_set_passphrase(struct ossl_passphrase_data_st * data, const unsigned char * passphrase, size_t passphrase_len) {
  if (!__builtin_expect(!!((data != ((void *)0) && passphrase != ((void *)0)) != 0), 1)) {
    (ERR_new(), ERR_set_debug("crypto/passphrase.c", 38, __func__), ERR_set_error)((15), ((258 | ((1 << 18L) | (2 << 18L)))), ((void *)0));
    return 0;
  }
  ossl_pw_clear_passphrase_data(data);
  data->type = is_expl_passphrase;
  data->_.expl_passphrase.passphrase_copy = passphrase_len != 0 ? CRYPTO_memdup((passphrase), passphrase_len, "crypto/passphrase.c", 43) : CRYPTO_malloc(1, "crypto/passphrase.c", 44);
  if (data->_.expl_passphrase.passphrase_copy == ((void *)0))
    return 0;
  data->_.expl_passphrase.passphrase_len = passphrase_len;
  return 1;
}

c_fn int ossl_pw_set_pem_password_cb(struct ossl_passphrase_data_st * data, pem_password_cb * cb, void * cbarg) {
  if (!__builtin_expect(!!((data != ((void *)0) && cb != ((void *)0)) != 0), 1)) {
    (ERR_new(), ERR_set_debug("crypto/passphrase.c", 55, __func__), ERR_set_error)((15), ((258 | ((1 << 18L) | (2 << 18L)))), ((void *)0));
    return 0;
  }
  ossl_pw_clear_passphrase_data(data);
  data->type = is_pem_password;
  data->_.pem_password.password_cb = cb;
  data->_.pem_password.password_cbarg = cbarg;
  return 1;
}

c_fn int ossl_pw_set_ossl_passphrase_cb(struct ossl_passphrase_data_st * data, OSSL_PASSPHRASE_CALLBACK * cb, void * cbarg) {
  if (!__builtin_expect(!!((data != ((void *)0) && cb != ((void *)0)) != 0), 1)) {
    (ERR_new(), ERR_set_debug("crypto/passphrase.c", 69, __func__), ERR_set_error)((15), ((258 | ((1 << 18L) | (2 << 18L)))), ((void *)0));
    return 0;
  }
  ossl_pw_clear_passphrase_data(data);
  data->type = is_ossl_passphrase;
  data->_.ossl_passphrase.passphrase_cb = cb;
  data->_.ossl_passphrase.passphrase_cbarg = cbarg;
  return 1;
}

c_fn int ossl_pw_set_ui_method(struct ossl_passphrase_data_st * data, const UI_METHOD * ui_method, void * ui_data) {
  if (!__builtin_expect(!!((data != ((void *)0) && ui_method != ((void *)0)) != 0), 1)) {
    (ERR_new(), ERR_set_debug("crypto/passphrase.c", 83, __func__), ERR_set_error)((15), ((258 | ((1 << 18L) | (2 << 18L)))), ((void *)0));
    return 0;
  }
  ossl_pw_clear_passphrase_data(data);
  data->type = is_ui_method;
  data->_.ui_method.ui_method = ui_method;
  data->_.ui_method.ui_method_data = ui_data;
  return 1;
}

c_fn int ossl_pw_enable_passphrase_caching(struct ossl_passphrase_data_st * data) {
  data->flag_cache_passphrase = 1;
  return 1;
}

c_fn int ossl_pw_disable_passphrase_caching(struct ossl_passphrase_data_st * data) {
  data->flag_cache_passphrase = 0;
  return 1;
}

c_fn static int do_ui_passphrase(char * pass, size_t pass_size, size_t * pass_len, const char * prompt_info, int verify, const UI_METHOD * ui_method, void * ui_data) {
  char * prompt = ((void *)0);
  char * ipass = ((void *)0);
  char * vpass = ((void *)0);
  int prompt_idx = -1;
  int verify_idx = -1;
  int res;
  UI * ui = ((void *)0);
  int ret = 0;
  if (!__builtin_expect(!!((pass != ((void *)0) && pass_size != 0 && pass_len != ((void *)0)) != 0), 1)) {
    (ERR_new(), ERR_set_debug("crypto/passphrase.c", 124, __func__), ERR_set_error)((15), ((258 | ((1 << 18L) | (2 << 18L)))), ((void *)0));
    return 0;
  }
  if ((ui = UI_new()) == ((void *)0)) {
    (ERR_new(), ERR_set_debug("crypto/passphrase.c", 129, __func__), ERR_set_error)((15), ((40 | (2 << 18L))), ((void *)0));
    return 0;
  }
  if (ui_method != ((void *)0)) {
    UI_set_method(ui, ui_method);
    if (ui_data != ((void *)0))
      UI_add_user_data(ui, ui_data);
  }
  prompt = UI_construct_prompt(ui, "pass phrase", prompt_info);
  if (prompt == ((void *)0)) {
    (ERR_new(), ERR_set_debug("crypto/passphrase.c", 142, __func__), ERR_set_error)((15), ((40 | (2 << 18L))), ((void *)0));
    goto end;
  }
  ipass = CRYPTO_zalloc(pass_size + 1, "crypto/passphrase.c", 147);
  if (ipass == ((void *)0))
    goto end;
  prompt_idx = UI_add_input_string(ui, prompt, 2, ipass, 0, (int)pass_size) - 1;
  if (prompt_idx < 0) {
    (ERR_new(), ERR_set_debug("crypto/passphrase.c", 156, __func__), ERR_set_error)((15), ((40 | (2 << 18L))), ((void *)0));
    goto end;
  }
  if (verify) {
    vpass = CRYPTO_zalloc(pass_size + 1, "crypto/passphrase.c", 162);
    if (vpass == ((void *)0))
      goto end;
    verify_idx = UI_add_verify_string(ui, prompt, 2, vpass, 0, (int)pass_size, ipass) - 1;
    if (verify_idx < 0) {
      (ERR_new(), ERR_set_debug("crypto/passphrase.c", 171, __func__), ERR_set_error)((15), ((40 | (2 << 18L))), ((void *)0));
      goto end;
    }
  }
  switch (UI_process(ui)) {
  case -2:
    (ERR_new(), ERR_set_debug("crypto/passphrase.c", 178, __func__), ERR_set_error)((15), ((265 | (2 << 18L))), ((void *)0));
  break;
  case -1:
    (ERR_new(), ERR_set_debug("crypto/passphrase.c", 181, __func__), ERR_set_error)((15), ((40 | (2 << 18L))), ((void *)0));
  break;
  default:
    res = UI_get_result_length(ui, prompt_idx);
  if (res < 0) {
    (ERR_new(), ERR_set_debug("crypto/passphrase.c", 186, __func__), ERR_set_error)((15), ((40 | (2 << 18L))), ((void *)0));
    break;
  }
  *pass_len = (size_t)res;
  memcpy(pass, ipass, *pass_len);
  ret = 1;
  break;
  }
  end:
  CRYPTO_clear_free(vpass, pass_size + 1, "crypto/passphrase.c", 196);
  CRYPTO_clear_free(ipass, pass_size + 1, "crypto/passphrase.c", 197);
  CRYPTO_free(prompt, "crypto/passphrase.c", 198);
  UI_free(ui);
  return ret;
}

c_fn int ossl_pw_get_passphrase(char * pass, size_t pass_size, size_t * pass_len, const OSSL_PARAM * params, int verify, struct ossl_passphrase_data_st * data) {
  const char * source = ((void *)0);
  size_t source_len = 0;
  const char * prompt_info = ((void *)0);
  const UI_METHOD * ui_method = ((void *)0);
  UI_METHOD * allocated_ui_method = ((void *)0);
  void * ui_data = ((void *)0);
  const OSSL_PARAM * p = ((void *)0);
  int ret;
  if (data->type == is_expl_passphrase) {
    source = data->_.expl_passphrase.passphrase_copy;
    source_len = data->_.expl_passphrase.passphrase_len;
  } else
    if (data->flag_cache_passphrase && data->cached_passphrase != ((void *)0)) {
      source = data->cached_passphrase;
      source_len = data->cached_passphrase_len;
    }
  if (source != ((void *)0)) {
    if (source_len > pass_size)
      source_len = pass_size;
    memcpy(pass, source, source_len);
    *pass_len = source_len;
    return 1;
  }
  if (data->type == is_ossl_passphrase) {
    OSSL_PASSPHRASE_CALLBACK * cb = data->_.ossl_passphrase.passphrase_cb;
    void * cbarg = data->_.ossl_passphrase.passphrase_cbarg;
    ret = cb(pass, pass_size, pass_len, params, cbarg);
    goto do_cache;
  }
  if ((p = OSSL_PARAM_locate_const(params, "info")) != ((void *)0)) {
    if (p->data_type != 4) {
      (ERR_new(), ERR_set_debug("crypto/passphrase.c", 251, __func__), ERR_set_error)(15, (262 | (2 << 18L)), "Prompt info data type incorrect");
      return 0;
    }
    prompt_info = p->data;
  }
  if (data->type == is_pem_password) {
    pem_password_cb * cb = data->_.pem_password.password_cb;
    ui_method = allocated_ui_method = UI_UTIL_wrap_read_pem_callback(cb, verify);
    ui_data = data->_.pem_password.password_cbarg;
    if (ui_method == ((void *)0)) {
      (ERR_new(), ERR_set_debug("crypto/passphrase.c", 266, __func__), ERR_set_error)((15), ((40 | (2 << 18L))), ((void *)0));
      return 0;
    }
  } else
    if (data->type == is_ui_method) {
      ui_method = data->_.ui_method.ui_method;
      ui_data = data->_.ui_method.ui_method_data;
    }
  if (ui_method == ((void *)0)) {
    (ERR_new(), ERR_set_debug("crypto/passphrase.c", 275, __func__), ERR_set_error)(15, (262 | (2 << 18L)), "No password method specified");
    return 0;
  }
  ret = do_ui_passphrase(pass, pass_size, pass_len, prompt_info, verify, ui_method, ui_data);
  UI_destroy_method(allocated_ui_method);
  do_cache:
  if (ret && data->flag_cache_passphrase) {
    if (data->cached_passphrase == ((void *)0) || *pass_len > data->cached_passphrase_len) {
      void * new_cache = CRYPTO_clear_realloc(data->cached_passphrase, data->cached_passphrase_len, *pass_len + 1, "crypto/passphrase.c", 291);
      if (new_cache == ((void *)0)) {
        OPENSSL_cleanse(pass, *pass_len);
        return 0;
      }
      data->cached_passphrase = new_cache;
    }
    memcpy(data->cached_passphrase, pass, *pass_len);
    data->cached_passphrase[*pass_len] = '\x00';
    data->cached_passphrase_len = *pass_len;
  }
  return ret;
}

c_fn static int ossl_pw_get_password(char * buf, int size, int rwflag, void * userdata, const char * info) {
  size_t password_len = 0;
  OSSL_PARAM params[2] = { { ((OSSL_PASSPHRASE_PARAM_info)), (4), ((((void *)0))), (0), ((size_t)-1) }, { ((void *)0), 0, ((void *)0), 0, 0 } };
  params[0].data = (void *)info;
  if (ossl_pw_get_passphrase(buf, (size_t)size, &password_len, params, rwflag, userdata))
    return (int)password_len;
  return -1;
}

c_fn int ossl_pw_pem_password(char * buf, int size, int rwflag, void * userdata) {
  return ossl_pw_get_password(buf, size, rwflag, userdata, "PEM");
}

c_fn int ossl_pw_pvk_password(char * buf, int size, int rwflag, void * userdata) {
  return ossl_pw_get_password(buf, size, rwflag, userdata, "PVK");
}

c_fn int ossl_pw_passphrase_callback_enc(char * pass, size_t pass_size, size_t * pass_len, const OSSL_PARAM * params, void * arg) {
  return ossl_pw_get_passphrase(pass, pass_size, pass_len, params, 1, arg);
}

c_fn int ossl_pw_passphrase_callback_dec(char * pass, size_t pass_size, size_t * pass_len, const OSSL_PARAM * params, void * arg) {
  return ossl_pw_get_passphrase(pass, pass_size, pass_len, params, 0, arg);
}

c_tu_end sourceTU

end OpenSSL.Crypto.Passphrase
