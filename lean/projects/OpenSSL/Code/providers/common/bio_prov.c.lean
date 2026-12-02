import C99.DSL

set_option maxRecDepth 2000000
set_option maxHeartbeats 0

namespace OpenSSL.ProvidersCommon.BioProv

open C99

c_tu_begin sourceTU "providers/common/bio_prov.c"

c_include "stdarg.h"


c_fwd struct __va_list_tag;

c_typedef unsigned long size_t;

c_fwd struct bio_st;

c_typedef struct bio_st BIO;

c_fwd struct ossl_lib_ctx_st;

c_typedef struct ossl_lib_ctx_st OSSL_LIB_CTX;

c_fwd struct ossl_dispatch_st;

c_typedef struct ossl_dispatch_st OSSL_DISPATCH;

c_fwd struct ossl_param_st;

c_typedef struct ossl_param_st OSSL_PARAM;

c_fwd struct ossl_core_handle_st;

c_typedef struct ossl_core_handle_st OSSL_CORE_HANDLE;

c_fwd struct ossl_core_bio_st;

c_typedef struct ossl_core_bio_st OSSL_CORE_BIO;

c_struct ossl_dispatch_st {
  int function_id;
  void (*function)(void);
};

c_struct ossl_param_st {
  const char * key;
  unsigned int data_type;
  void * data;
  size_t data_size;
  size_t return_size;
};

c_typedef_fn int OSSL_FUNC_core_get_params_fn(const OSSL_CORE_HANDLE *, OSSL_PARAM *);

c_typedef_fn OSSL_CORE_BIO * OSSL_FUNC_BIO_new_file_fn(const char *, const char *);

c_pp "__attribute__((unused))"
c_fn static inline OSSL_FUNC_BIO_new_file_fn * OSSL_FUNC_BIO_new_file(const OSSL_DISPATCH * opf) {
  return (OSSL_FUNC_BIO_new_file_fn *)opf->function;
}

c_typedef_fn OSSL_CORE_BIO * OSSL_FUNC_BIO_new_membuf_fn(const void *, int);

c_pp "__attribute__((unused))"
c_fn static inline OSSL_FUNC_BIO_new_membuf_fn * OSSL_FUNC_BIO_new_membuf(const OSSL_DISPATCH * opf) {
  return (OSSL_FUNC_BIO_new_membuf_fn *)opf->function;
}

c_typedef_fn int OSSL_FUNC_BIO_read_ex_fn(OSSL_CORE_BIO *, void *, size_t, size_t *);

c_pp "__attribute__((unused))"
c_fn static inline OSSL_FUNC_BIO_read_ex_fn * OSSL_FUNC_BIO_read_ex(const OSSL_DISPATCH * opf) {
  return (OSSL_FUNC_BIO_read_ex_fn *)opf->function;
}

c_typedef_fn int OSSL_FUNC_BIO_write_ex_fn(OSSL_CORE_BIO *, const void *, size_t, size_t *);

c_pp "__attribute__((unused))"
c_fn static inline OSSL_FUNC_BIO_write_ex_fn * OSSL_FUNC_BIO_write_ex(const OSSL_DISPATCH * opf) {
  return (OSSL_FUNC_BIO_write_ex_fn *)opf->function;
}

c_typedef_fn int OSSL_FUNC_BIO_gets_fn(OSSL_CORE_BIO *, char *, int);

c_pp "__attribute__((unused))"
c_fn static inline OSSL_FUNC_BIO_gets_fn * OSSL_FUNC_BIO_gets(const OSSL_DISPATCH * opf) {
  return (OSSL_FUNC_BIO_gets_fn *)opf->function;
}

c_typedef_fn int OSSL_FUNC_BIO_puts_fn(OSSL_CORE_BIO *, const char *);

c_pp "__attribute__((unused))"
c_fn static inline OSSL_FUNC_BIO_puts_fn * OSSL_FUNC_BIO_puts(const OSSL_DISPATCH * opf) {
  return (OSSL_FUNC_BIO_puts_fn *)opf->function;
}

c_typedef_fn int OSSL_FUNC_BIO_up_ref_fn(OSSL_CORE_BIO *);

c_pp "__attribute__((unused))"
c_fn static inline OSSL_FUNC_BIO_up_ref_fn * OSSL_FUNC_BIO_up_ref(const OSSL_DISPATCH * opf) {
  return (OSSL_FUNC_BIO_up_ref_fn *)opf->function;
}

c_typedef_fn int OSSL_FUNC_BIO_free_fn(OSSL_CORE_BIO *);

c_pp "__attribute__((unused))"
c_fn static inline OSSL_FUNC_BIO_free_fn * OSSL_FUNC_BIO_free(const OSSL_DISPATCH * opf) {
  return (OSSL_FUNC_BIO_free_fn *)opf->function;
}

c_typedef_fn int OSSL_FUNC_BIO_vprintf_fn(OSSL_CORE_BIO *, const char *, va_list);

c_pp "__attribute__((unused))"
c_fn static inline OSSL_FUNC_BIO_vprintf_fn * OSSL_FUNC_BIO_vprintf(const OSSL_DISPATCH * opf) {
  return (OSSL_FUNC_BIO_vprintf_fn *)opf->function;
}

c_typedef_fn int OSSL_FUNC_BIO_ctrl_fn(OSSL_CORE_BIO *, int, long, void *);

c_pp "__attribute__((unused))"
c_fn static inline OSSL_FUNC_BIO_ctrl_fn * OSSL_FUNC_BIO_ctrl(const OSSL_DISPATCH * opf) {
  return (OSSL_FUNC_BIO_ctrl_fn *)opf->function;
}

c_fwd struct bio_method_st;

c_typedef struct bio_method_st BIO_METHOD;

c_proto BIO * BIO_new(const BIO_METHOD * type);

c_proto int BIO_free(BIO * a);

c_proto void BIO_set_data(BIO * a, void * ptr);

c_proto void * BIO_get_data(BIO * a);

c_proto void BIO_set_init(BIO * a, int init);

c_proto BIO_METHOD * BIO_meth_new(int type, const char * name);

c_proto void BIO_meth_free(BIO_METHOD * biom);

c_proto int BIO_meth_set_write_ex(BIO_METHOD * biom, int (*bwrite)(BIO *, const char *, size_t, size_t *));

c_proto int BIO_meth_set_read_ex(BIO_METHOD * biom, int (*bread)(BIO *, char *, size_t, size_t *));

c_proto int BIO_meth_set_puts(BIO_METHOD * biom, int (*puts)(BIO *, const char *));

c_proto int BIO_meth_set_gets(BIO_METHOD * biom, int (*ossl_gets)(BIO *, char *, int));

c_proto int BIO_meth_set_ctrl(BIO_METHOD * biom, long (*ctrl)(BIO *, int, long, void *));

c_proto int BIO_meth_set_create(BIO_METHOD * biom, int (*create)(BIO *));

c_proto int BIO_meth_set_destroy(BIO_METHOD * biom, int (*destroy)(BIO *));

c_struct prov_ctx_st {
  const OSSL_CORE_HANDLE * handle;
  OSSL_LIB_CTX * libctx;
  BIO_METHOD * corebiometh;
  OSSL_FUNC_core_get_params_fn * core_get_params;
};

c_typedef struct prov_ctx_st PROV_CTX;

c_proto BIO_METHOD * ossl_prov_ctx_get0_core_bio_method(PROV_CTX * ctx);

c_proto int ossl_prov_bio_read_ex(OSSL_CORE_BIO * bio, void * data, size_t data_len, size_t * bytes_read);

c_proto int ossl_prov_bio_write_ex(OSSL_CORE_BIO * bio, const void * data, size_t data_len, size_t * written);

c_proto int ossl_prov_bio_gets(OSSL_CORE_BIO * bio, char * buf, int size);

c_proto int ossl_prov_bio_puts(OSSL_CORE_BIO * bio, const char * str);

c_proto int ossl_prov_bio_ctrl(OSSL_CORE_BIO * bio, int cmd, long num, void * ptr);

c_proto int ossl_prov_bio_up_ref(OSSL_CORE_BIO * bio);

c_proto int ossl_prov_bio_free(OSSL_CORE_BIO * bio);

c_proto int ossl_prov_bio_vprintf(OSSL_CORE_BIO * bio, const char * format, va_list ap);

c_global static OSSL_FUNC_BIO_new_file_fn * c_bio_new_file = ((void *)0);

c_global static OSSL_FUNC_BIO_new_membuf_fn * c_bio_new_membuf = ((void *)0);

c_global static OSSL_FUNC_BIO_read_ex_fn * c_bio_read_ex = ((void *)0);

c_global static OSSL_FUNC_BIO_write_ex_fn * c_bio_write_ex = ((void *)0);

c_global static OSSL_FUNC_BIO_gets_fn * c_bio_gets = ((void *)0);

c_global static OSSL_FUNC_BIO_puts_fn * c_bio_puts = ((void *)0);

c_global static OSSL_FUNC_BIO_ctrl_fn * c_bio_ctrl = ((void *)0);

c_global static OSSL_FUNC_BIO_up_ref_fn * c_bio_up_ref = ((void *)0);

c_global static OSSL_FUNC_BIO_free_fn * c_bio_free = ((void *)0);

c_global static OSSL_FUNC_BIO_vprintf_fn * c_bio_vprintf = ((void *)0);

c_fn int ossl_prov_bio_from_dispatch(const OSSL_DISPATCH * fns) {
  for (; fns->function_id != 0; fns++) {
    switch (fns->function_id) {
    case 40:
      if (c_bio_new_file == ((void *)0))
        c_bio_new_file = OSSL_FUNC_BIO_new_file(fns);
    break;
    case 41:
      if (c_bio_new_membuf == ((void *)0))
        c_bio_new_membuf = OSSL_FUNC_BIO_new_membuf(fns);
    break;
    case 42:
      if (c_bio_read_ex == ((void *)0))
        c_bio_read_ex = OSSL_FUNC_BIO_read_ex(fns);
    break;
    case 43:
      if (c_bio_write_ex == ((void *)0))
        c_bio_write_ex = OSSL_FUNC_BIO_write_ex(fns);
    break;
    case 49:
      if (c_bio_gets == ((void *)0))
        c_bio_gets = OSSL_FUNC_BIO_gets(fns);
    break;
    case 48:
      if (c_bio_puts == ((void *)0))
        c_bio_puts = OSSL_FUNC_BIO_puts(fns);
    break;
    case 50:
      if (c_bio_ctrl == ((void *)0))
        c_bio_ctrl = OSSL_FUNC_BIO_ctrl(fns);
    break;
    case 44:
      if (c_bio_up_ref == ((void *)0))
        c_bio_up_ref = OSSL_FUNC_BIO_up_ref(fns);
    break;
    case 45:
      if (c_bio_free == ((void *)0))
        c_bio_free = OSSL_FUNC_BIO_free(fns);
    break;
    case 46:
      if (c_bio_vprintf == ((void *)0))
        c_bio_vprintf = OSSL_FUNC_BIO_vprintf(fns);
    break;
    }
  }
  return 1;
}

c_fn OSSL_CORE_BIO * ossl_prov_bio_new_file(const char * filename, const char * mode) {
  if (c_bio_new_file == ((void *)0))
    return ((void *)0);
  return c_bio_new_file(filename, mode);
}

c_fn OSSL_CORE_BIO * ossl_prov_bio_new_membuf(const char * filename, int len) {
  if (c_bio_new_membuf == ((void *)0))
    return ((void *)0);
  return c_bio_new_membuf(filename, len);
}

c_fn int ossl_prov_bio_read_ex(OSSL_CORE_BIO * bio, void * data, size_t data_len, size_t * bytes_read) {
  if (c_bio_read_ex == ((void *)0))
    return 0;
  return c_bio_read_ex(bio, data, data_len, bytes_read);
}

c_fn int ossl_prov_bio_write_ex(OSSL_CORE_BIO * bio, const void * data, size_t data_len, size_t * written) {
  if (c_bio_write_ex == ((void *)0))
    return 0;
  return c_bio_write_ex(bio, data, data_len, written);
}

c_fn int ossl_prov_bio_gets(OSSL_CORE_BIO * bio, char * buf, int size) {
  if (c_bio_gets == ((void *)0))
    return -1;
  return c_bio_gets(bio, buf, size);
}

c_fn int ossl_prov_bio_puts(OSSL_CORE_BIO * bio, const char * str) {
  if (c_bio_puts == ((void *)0))
    return -1;
  return c_bio_puts(bio, str);
}

c_fn int ossl_prov_bio_ctrl(OSSL_CORE_BIO * bio, int cmd, long num, void * ptr) {
  if (c_bio_ctrl == ((void *)0))
    return -1;
  return c_bio_ctrl(bio, cmd, num, ptr);
}

c_fn int ossl_prov_bio_up_ref(OSSL_CORE_BIO * bio) {
  if (c_bio_up_ref == ((void *)0))
    return 0;
  return c_bio_up_ref(bio);
}

c_fn int ossl_prov_bio_free(OSSL_CORE_BIO * bio) {
  if (c_bio_free == ((void *)0))
    return 0;
  return c_bio_free(bio);
}

c_fn int ossl_prov_bio_vprintf(OSSL_CORE_BIO * bio, const char * format, va_list ap) {
  if (c_bio_vprintf == ((void *)0))
    return -1;
  return c_bio_vprintf(bio, format, ap);
}

c_fn int ossl_prov_bio_printf(OSSL_CORE_BIO * bio, const char * format, ...) {
  va_list ap;
  int ret;
  __builtin_va_start(ap, format);
  ret = ossl_prov_bio_vprintf(bio, format, ap);
  __builtin_va_end(ap);
  return ret;
}

c_fn static int bio_core_read_ex(BIO * bio, char * data, size_t data_len, size_t * bytes_read) {
  return ossl_prov_bio_read_ex(BIO_get_data(bio), data, data_len, bytes_read);
}

c_fn static int bio_core_write_ex(BIO * bio, const char * data, size_t data_len, size_t * written) {
  return ossl_prov_bio_write_ex(BIO_get_data(bio), data, data_len, written);
}

c_fn static long bio_core_ctrl(BIO * bio, int cmd, long num, void * ptr) {
  return ossl_prov_bio_ctrl(BIO_get_data(bio), cmd, num, ptr);
}

c_fn static int bio_core_gets(BIO * bio, char * buf, int size) {
  return ossl_prov_bio_gets(BIO_get_data(bio), buf, size);
}

c_fn static int bio_core_puts(BIO * bio, const char * str) {
  return ossl_prov_bio_puts(BIO_get_data(bio), str);
}

c_fn static int bio_core_new(BIO * bio) {
  BIO_set_init(bio, 1);
  return 1;
}

c_fn static int bio_core_free(BIO * bio) {
  BIO_set_init(bio, 0);
  ossl_prov_bio_free(BIO_get_data(bio));
  return 1;
}

c_fn BIO_METHOD * ossl_bio_prov_init_bio_method(void) {
  BIO_METHOD * corebiometh = ((void *)0);
  corebiometh = BIO_meth_new((25 | 1024), "BIO to Core filter");
  if (corebiometh == ((void *)0) || !BIO_meth_set_write_ex(corebiometh, bio_core_write_ex) || !BIO_meth_set_read_ex(corebiometh, bio_core_read_ex) || !BIO_meth_set_puts(corebiometh, bio_core_puts) || !BIO_meth_set_gets(corebiometh, bio_core_gets) || !BIO_meth_set_ctrl(corebiometh, bio_core_ctrl) || !BIO_meth_set_create(corebiometh, bio_core_new) || !BIO_meth_set_destroy(corebiometh, bio_core_free)) {
    BIO_meth_free(corebiometh);
    return ((void *)0);
  }
  return corebiometh;
}

c_fn BIO * ossl_bio_new_from_core_bio(PROV_CTX * provctx, OSSL_CORE_BIO * corebio) {
  BIO * outbio;
  BIO_METHOD * corebiometh = ossl_prov_ctx_get0_core_bio_method(provctx);
  if (corebiometh == ((void *)0))
    return ((void *)0);
  if ((outbio = BIO_new(corebiometh)) == ((void *)0))
    return ((void *)0);
  if (!ossl_prov_bio_up_ref(corebio)) {
    BIO_free(outbio);
    return ((void *)0);
  }
  BIO_set_data(outbio, corebio);
  return outbio;
}

c_tu_end sourceTU

end OpenSSL.ProvidersCommon.BioProv
