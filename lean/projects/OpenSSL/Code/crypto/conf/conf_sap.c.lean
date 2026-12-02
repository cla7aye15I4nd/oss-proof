import C99.DSL

set_option maxRecDepth 2000000
set_option maxHeartbeats 0

namespace OpenSSL.CryptoConf.ConfSap

open C99

c_tu_begin sourceTU "crypto/conf/conf_sap.c"


c_typedef unsigned long size_t;

c_typedef unsigned long __uint64_t;

c_pp "extern void free(void *) __attribute__((nothrow));"
c_proto extern void free(void * __ptr);

c_typedef __uint64_t uint64_t;

c_fwd struct ossl_init_settings_st;

c_typedef struct ossl_init_settings_st OPENSSL_INIT_SETTINGS;

c_fwd struct ossl_lib_ctx_st;

c_typedef struct ossl_lib_ctx_st OSSL_LIB_CTX;

c_proto int OPENSSL_init_crypto(uint64_t opts, const OPENSSL_INIT_SETTINGS * settings);

c_proto OSSL_LIB_CTX * OSSL_LIB_CTX_get0_global_default(void);

c_pp "extern void * memset(void *, int, size_t) __attribute__((nothrow, nonnull(1)));"
c_proto extern void * memset(void * __s, int __c, size_t __n);

c_pp "extern char * strdup(const char *) __attribute__((nothrow, malloc, nonnull(1)));"
c_proto extern char * strdup(const char * __s);

c_proto int CONF_modules_load_file_ex(OSSL_LIB_CTX * libctx, const char * filename, const char * appname, unsigned long flags);

c_struct ossl_init_settings_st {
  char * filename;
  char * appname;
  unsigned long flags;
};

c_global static int openssl_configured = 0;

c_fn void OPENSSL_config(const char * appname) {
  OPENSSL_INIT_SETTINGS settings;
  memset(&settings, 0, (sizeof((settings))));
  if (appname != ((void *)0))
    settings.appname = strdup(appname);
  settings.flags = (32 | 16 | 2);
  OPENSSL_init_crypto(64L, &settings);
  free(settings.appname);
}

c_fn int ossl_config_int(const OPENSSL_INIT_SETTINGS * settings) {
  int ret = 0;
  const char * filename;
  const char * appname;
  unsigned long flags;
  if (openssl_configured)
    return 1;
  filename = settings ? settings->filename : ((void *)0);
  appname = settings ? settings->appname : ((void *)0);
  flags = settings ? settings->flags : (32 | 16 | 2);
  ret = CONF_modules_load_file_ex(OSSL_LIB_CTX_get0_global_default(), filename, appname, flags);
  openssl_configured = 1;
  return ret;
}

c_fn void ossl_no_config_int(void) {
  openssl_configured = 1;
}

c_tu_end sourceTU

end OpenSSL.CryptoConf.ConfSap
