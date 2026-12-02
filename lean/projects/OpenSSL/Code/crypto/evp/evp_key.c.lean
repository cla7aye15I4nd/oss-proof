import C99.DSL

set_option maxRecDepth 2000000
set_option maxHeartbeats 0

namespace OpenSSL.CryptoEvp.EvpKey

open C99

c_tu_begin sourceTU "crypto/evp/evp_key.c"


c_typedef unsigned long size_t;

c_pp "extern char * strncpy(char *restrict, const char *restrict, size_t) __attribute__((nothrow, nonnull(1, 2)));"
c_proto extern char * strncpy(char * __dest, const char * __src, size_t __n);

c_fwd struct evp_cipher_st;

c_typedef struct evp_cipher_st EVP_CIPHER;

c_fwd struct evp_md_st;

c_typedef struct evp_md_st EVP_MD;

c_fwd struct evp_md_ctx_st;

c_typedef struct evp_md_ctx_st EVP_MD_CTX;

c_fwd struct ui_st;

c_typedef struct ui_st UI;

c_fwd struct engine_st;

c_typedef struct engine_st ENGINE;

c_proto void OPENSSL_cleanse(void * ptr, size_t len);

c_pp "void OPENSSL_die(const char *, const char *, int) __attribute__((noreturn));"
c_proto void OPENSSL_die(const char * assertion, const char * file, int line);

c_proto int EVP_CIPHER_get_key_length(const EVP_CIPHER * cipher);

c_proto int EVP_CIPHER_get_iv_length(const EVP_CIPHER * cipher);

c_proto EVP_MD_CTX * EVP_MD_CTX_new(void);

c_proto void EVP_MD_CTX_free(EVP_MD_CTX * ctx);

c_proto int EVP_DigestInit_ex(EVP_MD_CTX * ctx, const EVP_MD * type, ENGINE * impl);

c_proto int EVP_DigestUpdate(EVP_MD_CTX * ctx, const void * d, size_t cnt);

c_proto int EVP_DigestFinal_ex(EVP_MD_CTX * ctx, unsigned char * md, unsigned int * s);

c_proto int EVP_read_pw_string_min(char * buf, int minlen, int maxlen, const char * prompt, int verify);

c_proto UI * UI_new(void);

c_proto void UI_free(UI * ui);

c_proto int UI_add_input_string(UI * ui, const char * prompt, int flags, char * result_buf, int minsize, int maxsize);

c_proto int UI_add_verify_string(UI * ui, const char * prompt, int flags, char * result_buf, int minsize, int maxsize, const char * test_buf);

c_proto int UI_process(UI * ui);

c_global static char prompt_string[80];

c_fn void EVP_set_pw_prompt(const char * prompt) {
  if (prompt == ((void *)0))
    prompt_string[0] = '\x00';
  else {
    strncpy(prompt_string, prompt, 79);
    prompt_string[79] = '\x00';
  }
}

c_fn char * EVP_get_pw_prompt(void) {
  if (prompt_string[0] == '\x00')
    return ((void *)0);
  else
    return prompt_string;
}

c_fn int EVP_read_pw_string(char * buf, int len, const char * prompt, int verify) {
  return EVP_read_pw_string_min(buf, 0, len, prompt, verify);
}

c_fn int EVP_read_pw_string_min(char * buf, int min, int len, const char * prompt, int verify) {
  int ret = -1;
  char buff[8192];
  UI * ui;
  if ((prompt == ((void *)0)) && (prompt_string[0] != '\x00'))
    prompt = prompt_string;
  ui = UI_new();
  if (ui == ((void *)0))
    return ret;
  if (UI_add_input_string(ui, prompt, 0, buf, min, (len >= 8192) ? 8192 - 1 : len) < 0 || (verify && UI_add_verify_string(ui, prompt, 0, buff, min, (len >= 8192) ? 8192 - 1 : len, buf) < 0))
    goto end;
  ret = UI_process(ui);
  OPENSSL_cleanse(buff, 8192);
  end:
  UI_free(ui);
  return ret;
}

c_fn int EVP_BytesToKey(const EVP_CIPHER * type, const EVP_MD * md, const unsigned char * salt, const unsigned char * data, int datal, int count, unsigned char * key, unsigned char * iv) {
  EVP_MD_CTX * c;
  unsigned char md_buf[64];
  int niv;
  int nkey;
  int addmd = 0;
  unsigned int mds = 0;
  unsigned int i;
  int rv = 0;
  nkey = EVP_CIPHER_get_key_length(type);
  niv = EVP_CIPHER_get_iv_length(type);
  (void)((nkey <= 64) ? 0 : (OPENSSL_die("assertion failed: nkey <= EVP_MAX_KEY_LENGTH", "crypto/evp/evp_key.c", 92), 1));
  (void)((niv >= 0 && niv <= 16) ? 0 : (OPENSSL_die("assertion failed: niv >= 0 && niv <= EVP_MAX_IV_LENGTH", "crypto/evp/evp_key.c", 93), 1));
  if (data == ((void *)0))
    return nkey;
  c = EVP_MD_CTX_new();
  if (c == ((void *)0))
    goto err;
  for (; ; ) {
    if (!EVP_DigestInit_ex(c, md, ((void *)0)))
      goto err;
    if (addmd++)
      if (!EVP_DigestUpdate(c, &(md_buf[0]), mds))
        goto err;
    if (!EVP_DigestUpdate(c, data, datal))
      goto err;
    if (salt != ((void *)0))
      if (!EVP_DigestUpdate(c, salt, 8))
        goto err;
    if (!EVP_DigestFinal_ex(c, &(md_buf[0]), &mds))
      goto err;
    for (i = 1; i < (unsigned int)count; i++) {
      if (!EVP_DigestInit_ex(c, md, ((void *)0)))
        goto err;
      if (!EVP_DigestUpdate(c, &(md_buf[0]), mds))
        goto err;
      if (!EVP_DigestFinal_ex(c, &(md_buf[0]), &mds))
        goto err;
    }
    i = 0;
    if (nkey) {
      for (; ; ) {
        if (nkey == 0)
          break;
        if (i == mds)
          break;
        if (key != ((void *)0))
          *(key++) = md_buf[i];
        nkey.-;
        i++;
      }
    }
    if (niv && (i != mds)) {
      for (; ; ) {
        if (niv == 0)
          break;
        if (i == mds)
          break;
        if (iv != ((void *)0))
          *(iv++) = md_buf[i];
        niv.-;
        i++;
      }
    }
    if ((nkey == 0) && (niv == 0))
      break;
  }
  rv = EVP_CIPHER_get_key_length(type);
  err:
  EVP_MD_CTX_free(c);
  OPENSSL_cleanse(md_buf, (sizeof((md_buf))));
  return rv;
}

c_tu_end sourceTU

end OpenSSL.CryptoEvp.EvpKey
