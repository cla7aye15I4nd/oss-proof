import C99.DSL

set_option maxRecDepth 2000000
set_option maxHeartbeats 0

namespace OpenSSL.CryptoBio.BssCore

open C99

c_tu_begin sourceTU "crypto/bio/bss_core.c"


c_typedef unsigned long size_t;

c_typedef unsigned char __uint8_t;

c_typedef unsigned short __uint16_t;

c_typedef unsigned int __uint32_t;

c_typedef unsigned long __uint64_t;

c_typedef __uint8_t uint8_t;

c_typedef __uint16_t uint16_t;

c_typedef __uint32_t uint32_t;

c_typedef __uint64_t uint64_t;

c_fwd struct bio_st;

c_typedef struct bio_st BIO;

c_fwd struct crypto_ex_data_st;

c_typedef struct crypto_ex_data_st CRYPTO_EX_DATA;

c_fwd struct ossl_lib_ctx_st;

c_typedef struct ossl_lib_ctx_st OSSL_LIB_CTX;

c_fwd struct ossl_dispatch_st;

c_typedef struct ossl_dispatch_st OSSL_DISPATCH;

c_fwd struct ossl_core_bio_st;

c_typedef struct ossl_core_bio_st OSSL_CORE_BIO;

c_struct ossl_dispatch_st {
  int function_id;
  void (*function)(void);
};

c_fwd struct stack_st_void;

c_struct crypto_ex_data_st {
  OSSL_LIB_CTX * ctx;
  struct stack_st_void * sk;
};

c_fwd struct stack_st_void;

c_pp "void * CRYPTO_zalloc(size_t, const char *, int) __attribute__((malloc));"
c_proto void * CRYPTO_zalloc(size_t num, const char * file, int line);

c_proto void CRYPTO_free(void * ptr, const char * file, int line);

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

c_typedef_fn int OSSL_FUNC_BIO_ctrl_fn(OSSL_CORE_BIO *, int, long, void *);

c_pp "__attribute__((unused))"
c_fn static inline OSSL_FUNC_BIO_ctrl_fn * OSSL_FUNC_BIO_ctrl(const OSSL_DISPATCH * opf) {
  return (OSSL_FUNC_BIO_ctrl_fn *)opf->function;
}

c_typedef unsigned short sa_family_t;

c_pp "struct __attribute__((may_alias)) sockaddr;"
c_struct sockaddr {
  sa_family_t sa_family;
  char sa_data[14];
};

c_typedef uint32_t in_addr_t;

c_struct in_addr {
  in_addr_t s_addr;
};

c_typedef uint16_t in_port_t;

c_struct in6_addr {
  union {
    uint8_t __u6_addr8[16];
    uint16_t __u6_addr16[8];
    uint32_t __u6_addr32[4];
  } __in6_u;
};

c_pp "struct __attribute__((may_alias)) sockaddr_in;"
c_struct sockaddr_in {
  sa_family_t sin_family;
  in_port_t sin_port;
  struct in_addr sin_addr;
  unsigned char sin_zero[8];
};

c_pp "struct __attribute__((may_alias)) sockaddr_in6;"
c_struct sockaddr_in6 {
  sa_family_t sin6_family;
  in_port_t sin6_port;
  uint32_t sin6_flowinfo;
  struct in6_addr sin6_addr;
  uint32_t sin6_scope_id;
};

c_pp "struct __attribute__((may_alias)) sockaddr_un;"
c_struct sockaddr_un {
  sa_family_t sun_family;
  char sun_path[108];
};

c_union bio_addr_st {
  struct sockaddr sa;
  struct sockaddr_in6 s_in6;
  struct sockaddr_in s_in;
  struct sockaddr_un s_un;
};

c_typedef union bio_addr_st BIO_ADDR;

c_typedef long (*BIO_callback_fn)(BIO *, int, const char *, int, long, long);

c_typedef long (*BIO_callback_fn_ex)(BIO *, int, const char *, size_t, int, long, int, size_t *);

c_fwd struct bio_method_st;

c_typedef struct bio_method_st BIO_METHOD;

c_typedef_fn int BIO_info_cb(BIO *, int, int);

c_struct bio_msg_st {
  void * data;
  size_t data_len;
  BIO_ADDR * peer;
  BIO_ADDR * local;
  uint64_t flags;
};

c_typedef struct bio_msg_st BIO_MSG;

c_proto BIO * BIO_new_ex(OSSL_LIB_CTX * libctx, const BIO_METHOD * method);

c_proto int BIO_free(BIO * a);

c_proto void BIO_set_data(BIO * a, void * ptr);

c_proto void * BIO_get_data(BIO * a);

c_proto void BIO_set_init(BIO * a, int init);

c_proto const BIO_METHOD * BIO_s_core(void);

c_proto void * ossl_lib_ctx_get_data(OSSL_LIB_CTX * arg0, int arg1);

c_struct bio_method_st {
  int type;
  char * name;
  int (*bwrite)(BIO *, const char *, size_t, size_t *);
  int (*bwrite_old)(BIO *, const char *, int);
  int (*bread)(BIO *, char *, size_t, size_t *);
  int (*bread_old)(BIO *, char *, int);
  int (*bputs)(BIO *, const char *);
  int (*bgets)(BIO *, char *, int);
  long (*ctrl)(BIO *, int, long, void *);
  int (*create)(BIO *);
  int (*destroy)(BIO *);
  long (*callback_ctrl)(BIO *, int, BIO_info_cb *);
  int (*bsendmmsg)(BIO *, BIO_MSG *, size_t, size_t, uint64_t, size_t *);
  int (*brecvmmsg)(BIO *, BIO_MSG *, size_t, size_t, uint64_t, size_t *);
};

c_typedef struct {
  _Atomic(int) val;
} CRYPTO_REF_COUNT;

c_struct bio_st {
  OSSL_LIB_CTX * libctx;
  const BIO_METHOD * method;
  BIO_callback_fn callback;
  BIO_callback_fn_ex callback_ex;
  char * cb_arg;
  int init;
  int shutdown;
  int flags;
  int retry_reason;
  int num;
  void * ptr;
  struct bio_st * next_bio;
  struct bio_st * prev_bio;
  CRYPTO_REF_COUNT references;
  uint64_t num_read;
  uint64_t num_write;
  CRYPTO_EX_DATA ex_data;
};

c_typedef struct {
  OSSL_FUNC_BIO_read_ex_fn * c_bio_read_ex;
  OSSL_FUNC_BIO_write_ex_fn * c_bio_write_ex;
  OSSL_FUNC_BIO_gets_fn * c_bio_gets;
  OSSL_FUNC_BIO_puts_fn * c_bio_puts;
  OSSL_FUNC_BIO_ctrl_fn * c_bio_ctrl;
  OSSL_FUNC_BIO_up_ref_fn * c_bio_up_ref;
  OSSL_FUNC_BIO_free_fn * c_bio_free;
} BIO_CORE_GLOBALS;

c_fn void ossl_bio_core_globals_free(void * vbcg) {
  CRYPTO_free(vbcg, "crypto/bio/bss_core.c", 27);
}

c_fn void * ossl_bio_core_globals_new(OSSL_LIB_CTX * ctx) {
  return CRYPTO_zalloc((sizeof(BIO_CORE_GLOBALS)), "crypto/bio/bss_core.c", 32);
}

c_fn static inline BIO_CORE_GLOBALS * get_globals(OSSL_LIB_CTX * libctx) {
  return ossl_lib_ctx_get_data(libctx, 17);
}

c_fn static int bio_core_read_ex(BIO * bio, char * data, size_t data_len, size_t * bytes_read) {
  BIO_CORE_GLOBALS * bcgbl = get_globals(bio->libctx);
  if (bcgbl == ((void *)0) || bcgbl->c_bio_read_ex == ((void *)0))
    return 0;
  return bcgbl->c_bio_read_ex(BIO_get_data(bio), data, data_len, bytes_read);
}

c_fn static int bio_core_write_ex(BIO * bio, const char * data, size_t data_len, size_t * written) {
  BIO_CORE_GLOBALS * bcgbl = get_globals(bio->libctx);
  if (bcgbl == ((void *)0) || bcgbl->c_bio_write_ex == ((void *)0))
    return 0;
  return bcgbl->c_bio_write_ex(BIO_get_data(bio), data, data_len, written);
}

c_fn static long bio_core_ctrl(BIO * bio, int cmd, long num, void * ptr) {
  BIO_CORE_GLOBALS * bcgbl = get_globals(bio->libctx);
  if (bcgbl == ((void *)0) || bcgbl->c_bio_ctrl == ((void *)0))
    return -1;
  return bcgbl->c_bio_ctrl(BIO_get_data(bio), cmd, num, ptr);
}

c_fn static int bio_core_gets(BIO * bio, char * buf, int size) {
  BIO_CORE_GLOBALS * bcgbl = get_globals(bio->libctx);
  if (bcgbl == ((void *)0) || bcgbl->c_bio_gets == ((void *)0))
    return -1;
  return bcgbl->c_bio_gets(BIO_get_data(bio), buf, size);
}

c_fn static int bio_core_puts(BIO * bio, const char * str) {
  BIO_CORE_GLOBALS * bcgbl = get_globals(bio->libctx);
  if (bcgbl == ((void *)0) || bcgbl->c_bio_puts == ((void *)0))
    return -1;
  return bcgbl->c_bio_puts(BIO_get_data(bio), str);
}

c_fn static int bio_core_new(BIO * bio) {
  BIO_set_init(bio, 1);
  return 1;
}

c_fn static int bio_core_free(BIO * bio) {
  BIO_CORE_GLOBALS * bcgbl = get_globals(bio->libctx);
  if (bcgbl == ((void *)0))
    return 0;
  BIO_set_init(bio, 0);
  bcgbl->c_bio_free(BIO_get_data(bio));
  return 1;
}

c_global static const BIO_METHOD corebiometh = {
  (25 | 1024), "BIO to Core filter", bio_core_write_ex, ((void *)0), bio_core_read_ex, ((void *)0), bio_core_puts, bio_core_gets,
  bio_core_ctrl, bio_core_new, bio_core_free, ((void *)0)
};

c_fn const BIO_METHOD * BIO_s_core(void) {
  return &corebiometh;
}

c_fn BIO * BIO_new_from_core_bio(OSSL_LIB_CTX * libctx, OSSL_CORE_BIO * corebio) {
  BIO * outbio;
  BIO_CORE_GLOBALS * bcgbl = get_globals(libctx);
  if (bcgbl == ((void *)0) || (bcgbl->c_bio_write_ex == ((void *)0) && bcgbl->c_bio_read_ex == ((void *)0)))
    return ((void *)0);
  if ((outbio = BIO_new_ex(libctx, BIO_s_core())) == ((void *)0))
    return ((void *)0);
  if (!bcgbl->c_bio_up_ref(corebio)) {
    BIO_free(outbio);
    return ((void *)0);
  }
  BIO_set_data(outbio, corebio);
  return outbio;
}

c_fn int ossl_bio_init_core(OSSL_LIB_CTX * libctx, const OSSL_DISPATCH * fns) {
  BIO_CORE_GLOBALS * bcgbl = get_globals(libctx);
  if (bcgbl == ((void *)0))
    return 0;
  for (; fns->function_id != 0; fns++) {
    switch (fns->function_id) {
    case 42:
      if (bcgbl->c_bio_read_ex == ((void *)0))
        bcgbl->c_bio_read_ex = OSSL_FUNC_BIO_read_ex(fns);
    break;
    case 43:
      if (bcgbl->c_bio_write_ex == ((void *)0))
        bcgbl->c_bio_write_ex = OSSL_FUNC_BIO_write_ex(fns);
    break;
    case 49:
      if (bcgbl->c_bio_gets == ((void *)0))
        bcgbl->c_bio_gets = OSSL_FUNC_BIO_gets(fns);
    break;
    case 48:
      if (bcgbl->c_bio_puts == ((void *)0))
        bcgbl->c_bio_puts = OSSL_FUNC_BIO_puts(fns);
    break;
    case 50:
      if (bcgbl->c_bio_ctrl == ((void *)0))
        bcgbl->c_bio_ctrl = OSSL_FUNC_BIO_ctrl(fns);
    break;
    case 44:
      if (bcgbl->c_bio_up_ref == ((void *)0))
        bcgbl->c_bio_up_ref = OSSL_FUNC_BIO_up_ref(fns);
    break;
    case 45:
      if (bcgbl->c_bio_free == ((void *)0))
        bcgbl->c_bio_free = OSSL_FUNC_BIO_free(fns);
    break;
    }
  }
  return 1;
}

c_tu_end sourceTU

end OpenSSL.CryptoBio.BssCore
