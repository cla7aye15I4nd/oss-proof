import C99.DSL

set_option maxRecDepth 2000000
set_option maxHeartbeats 0

namespace OpenSSL.CryptoConf.ConfSsl

open C99

c_tu_begin sourceTU "crypto/conf/conf_ssl.c"


c_typedef unsigned long size_t;

c_pp "extern int strcmp(const char *, const char *) __attribute__((nothrow, pure, nonnull(1, 2)));"
c_proto extern int strcmp(const char * __s1, const char * __s2);

c_pp "extern char * strchr(const char *, int) __attribute__((nothrow, pure, nonnull(1)));"
c_proto extern char * strchr(const char * __s, int __c);

c_fwd struct stack_st;

c_typedef struct stack_st OPENSSL_STACK;

c_proto int OPENSSL_sk_num(const OPENSSL_STACK * arg0);

c_proto void * OPENSSL_sk_value(const OPENSSL_STACK * arg0, int arg1);

c_fwd struct bio_st;

c_typedef struct bio_st BIO;

c_fwd struct conf_st;

c_typedef struct conf_st CONF;

c_fwd struct ossl_lib_ctx_st;

c_typedef struct ossl_lib_ctx_st OSSL_LIB_CTX;

c_pp "void * CRYPTO_zalloc(size_t, const char *, int) __attribute__((malloc));"
c_proto void * CRYPTO_zalloc(size_t num, const char * file, int line);

c_pp "void * CRYPTO_calloc(size_t, size_t, const char *, int) __attribute__((malloc));"
c_proto void * CRYPTO_calloc(size_t num, size_t size, const char * file, int line);

c_proto char * CRYPTO_strdup(const char * str, const char * file, int line);

c_proto void CRYPTO_free(void * ptr, const char * file, int line);

c_typedef struct {
  char * section;
  char * name;
  char * value;
} CONF_VALUE;

c_fwd struct stack_st_CONF_VALUE;

c_pp "__attribute__((unused))"
c_fn static inline const OPENSSL_STACK * ossl_check_const_CONF_VALUE_sk_type(const struct stack_st_CONF_VALUE * sk) {
  return (const OPENSSL_STACK *)sk;
}

c_fwd union lh_CONF_VALUE_dummy;

c_union lh_CONF_VALUE_dummy {
  void * d1;
  unsigned long d2;
  int d3;
};

c_struct lhash_st_CONF_VALUE {
  union lh_CONF_VALUE_dummy dummy;
};

c_fwd struct conf_method_st;

c_typedef struct conf_method_st CONF_METHOD;

c_struct conf_method_st {
  const char * name;
  CONF * (*create)(CONF_METHOD *);
  int (*init)(CONF *);
  int (*destroy)(CONF *);
  int (*destroy_data)(CONF *);
  int (*load_bio)(CONF *, BIO *, long *);
  int (*dump)(const CONF *, BIO *);
  int (*is_number)(const CONF *, char);
  int (*to_int)(const CONF *, char);
  int (*load)(CONF *, const char *, long *);
};

c_struct conf_st {
  CONF_METHOD * meth;
  void * meth_data;
  struct lhash_st_CONF_VALUE * data;
  int flag_dollarid;
  int flag_abspath;
  char * includedir;
  OSSL_LIB_CTX * libctx;
};

c_fwd struct conf_imodule_st;

c_typedef struct conf_imodule_st CONF_IMODULE;

c_typedef_fn int conf_init_func(CONF_IMODULE *, const CONF *);

c_typedef_fn void conf_finish_func(CONF_IMODULE *);

c_proto struct stack_st_CONF_VALUE * NCONF_get_section(const CONF * conf, const char * section);

c_proto int CONF_module_add(const char * name, conf_init_func * ifunc, conf_finish_func * ffunc);

c_proto const char * CONF_imodule_get_value(const CONF_IMODULE * md);

c_proto void * CONF_imodule_get_usr_data(const CONF_IMODULE * md);

c_proto void CONF_imodule_set_usr_data(CONF_IMODULE * md, void * usr_data);

c_proto void ERR_new(void);

c_proto void ERR_set_debug(const char * file, int line, const char * func);

c_proto void ERR_set_error(int lib, int reason, const char * fmt, ...);

c_fwd struct ssl_conf_cmd_st;

c_typedef struct ssl_conf_cmd_st SSL_CONF_CMD;

c_struct ssl_conf_name_st {
  char * name;
  SSL_CONF_CMD * cmds;
  size_t cmd_count;
};

c_struct ssl_conf_cmd_st {
  char * cmd;
  char * arg;
};

c_proto int ossl_lib_ctx_attach_ssl_conf_imodule(OSSL_LIB_CTX * ctx, CONF_IMODULE * md);

c_proto int ossl_lib_ctx_detach_ssl_conf_imodule(OSSL_LIB_CTX * ctx, CONF_IMODULE * md);

c_proto OSSL_LIB_CTX * ossl_lib_ctx_get_concrete(OSSL_LIB_CTX * ctx);

c_fwd struct ssl_module_st;

c_typedef struct ssl_module_st SSL_MODULE;

c_struct ssl_module_st {
  struct ssl_conf_name_st * names;
  size_t names_count;
};

c_fn static void ssl_module_free(CONF_IMODULE * md) {
  SSL_MODULE * ssl = CONF_imodule_get_usr_data(md);
  if (ssl == ((void *)0))
    return;
  CONF_imodule_set_usr_data(md, ((void *)0));
  ossl_lib_ctx_detach_ssl_conf_imodule(((void *)0), md);
  {
    size_t i = 0;
    for (; i < ssl->names_count; i++) {
      struct ssl_conf_name_st * tname = ssl->names + i;
      CRYPTO_free(tname->name, "crypto/conf/conf_ssl.c", 39);
      {
        size_t j = 0;
        for (; j < tname->cmd_count; j++) {
          CRYPTO_free(tname->cmds[j].cmd, "crypto/conf/conf_ssl.c", 41);
          CRYPTO_free(tname->cmds[j].arg, "crypto/conf/conf_ssl.c", 42);
        }
      }
      CRYPTO_free(tname->cmds, "crypto/conf/conf_ssl.c", 44);
    }
  }
  CRYPTO_free(ssl->names, "crypto/conf/conf_ssl.c", 47);
  CRYPTO_free(ssl, "crypto/conf/conf_ssl.c", 48);
}

c_fn static int ssl_module_init(CONF_IMODULE * md, const CONF * cnf) {
  size_t i;
  size_t j;
  size_t cnt;
  int rv = 0;
  const char * ssl_conf_section;
  struct stack_st_CONF_VALUE * cmd_lists;
  OSSL_LIB_CTX * libctx;
  SSL_MODULE * ssl = ((void *)0);
  ssl_conf_section = CONF_imodule_get_value(md);
  cmd_lists = NCONF_get_section(cnf, ssl_conf_section);
  if (OPENSSL_sk_num(ossl_check_const_CONF_VALUE_sk_type(cmd_lists)) <= 0) {
    int rcode = cmd_lists == ((void *)0) ? 120 : 119;
    (ERR_new(), ERR_set_debug("crypto/conf/conf_ssl.c", 67, __func__), ERR_set_error)(14, rcode, "section=%s", ssl_conf_section);
    goto err;
  }
  cnt = OPENSSL_sk_num(ossl_check_const_CONF_VALUE_sk_type(cmd_lists));
  ssl_module_free(md);
  ssl = CRYPTO_zalloc((sizeof((*ssl))), "crypto/conf/conf_ssl.c", 73);
  if (ssl == ((void *)0))
    goto err;
  CONF_imodule_set_usr_data(md, ssl);
  ssl->names = CRYPTO_calloc(cnt, (sizeof((*ssl->names))), "crypto/conf/conf_ssl.c", 78);
  libctx = ossl_lib_ctx_get_concrete(cnf->libctx);
  if (libctx == ((void *)0) || ssl->names == ((void *)0))
    goto err;
  ossl_lib_ctx_attach_ssl_conf_imodule(libctx, md);
  ssl->names_count = cnt;
  for (i = 0; i < ssl->names_count; i++) {
    struct ssl_conf_name_st * ssl_name = ssl->names + i;
    CONF_VALUE * sect = ((CONF_VALUE *)OPENSSL_sk_value(ossl_check_const_CONF_VALUE_sk_type(cmd_lists), ((int)i)));
    struct stack_st_CONF_VALUE * cmds = NCONF_get_section(cnf, sect->value);
    if (OPENSSL_sk_num(ossl_check_const_CONF_VALUE_sk_type(cmds)) <= 0) {
      int rcode = cmds == ((void *)0) ? 118 : 117;
      (ERR_new(), ERR_set_debug("crypto/conf/conf_ssl.c", 95, __func__), ERR_set_error)(14, rcode, "name=%s, value=%s", sect->name, sect->value);
      goto err;
    }
    ssl_name->name = CRYPTO_strdup(sect->name, "crypto/conf/conf_ssl.c", 99);
    if (ssl_name->name == ((void *)0))
      goto err;
    cnt = OPENSSL_sk_num(ossl_check_const_CONF_VALUE_sk_type(cmds));
    ssl_name->cmds = CRYPTO_calloc(cnt, (sizeof(struct ssl_conf_cmd_st)), "crypto/conf/conf_ssl.c", 103);
    if (ssl_name->cmds == ((void *)0))
      goto err;
    ssl_name->cmd_count = cnt;
    for (j = 0; j < cnt; j++) {
      const char * name;
      CONF_VALUE * cmd_conf = ((CONF_VALUE *)OPENSSL_sk_value(ossl_check_const_CONF_VALUE_sk_type(cmds), ((int)j)));
      struct ssl_conf_cmd_st * cmd = ssl_name->cmds + j;
      name = strchr(cmd_conf->name, '.');
      if (name != ((void *)0))
        name++;
      else
        name = cmd_conf->name;
      cmd->cmd = CRYPTO_strdup(name, "crypto/conf/conf_ssl.c", 118);
      cmd->arg = CRYPTO_strdup(cmd_conf->value, "crypto/conf/conf_ssl.c", 119);
      if (cmd->cmd == ((void *)0) || cmd->arg == ((void *)0))
        goto err;
    }
  }
  rv = 1;
  err:
  if (rv == 0)
    ssl_module_free(md);
  return rv;
}

c_fn const SSL_CONF_CMD * conf_ssl_get(CONF_IMODULE * md, size_t idx, const char * * name, size_t * cnt) {
  SSL_MODULE * ssl = md != ((void *)0) ? CONF_imodule_get_usr_data(md) : ((void *)0);
  if (ssl == ((void *)0) || ssl->names == ((void *)0))
    return ((void *)0);
  *name = ssl->names[idx].name;
  *cnt = ssl->names[idx].cmd_count;
  return ssl->names[idx].cmds;
}

c_fn int conf_ssl_name_find(CONF_IMODULE * md, const char * name, size_t * idx) {
  SSL_MODULE * ssl = md != ((void *)0) ? CONF_imodule_get_usr_data(md) : ((void *)0);
  const struct ssl_conf_name_st * nm;
  size_t i;
  if (ssl == ((void *)0) || ssl->names == ((void *)0))
    return 0;
  for (i = 0, nm = ssl->names; i < ssl->names_count; i++, nm++) {
    if (strcmp(nm->name, name) == 0) {
      *idx = i;
      return 1;
    }
  }
  return 0;
}

c_fn void conf_ssl_get_cmd(const SSL_CONF_CMD * cmd, size_t idx, char * * cmdstr, char * * arg) {
  *cmdstr = cmd[idx].cmd;
  *arg = cmd[idx].arg;
}

c_fn void ossl_config_add_ssl_module(void) {
  CONF_module_add("ssl_conf", ssl_module_init, ssl_module_free);
}

c_tu_end sourceTU

end OpenSSL.CryptoConf.ConfSsl
