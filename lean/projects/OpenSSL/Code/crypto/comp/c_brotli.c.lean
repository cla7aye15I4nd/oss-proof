import C99.DSL

set_option maxRecDepth 2000000
set_option maxHeartbeats 0

namespace OpenSSL.CryptoComp.CBrotli

open C99

c_tu_begin sourceTU "crypto/comp/c_brotli.c"


c_typedef unsigned long size_t;

c_typedef unsigned long __uint64_t;

c_typedef long __ssize_t;

c_typedef __ssize_t ssize_t;

c_typedef __uint64_t uint64_t;

c_typedef ssize_t ossl_ssize_t;

c_fwd struct bio_st;

c_typedef struct bio_st BIO;

c_fwd struct comp_ctx_st;

c_typedef struct comp_ctx_st COMP_CTX;

c_fwd struct comp_method_st;

c_typedef struct comp_method_st COMP_METHOD;

c_fwd union bio_addr_st;

c_typedef union bio_addr_st BIO_ADDR;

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

c_struct comp_method_st {
  int type;
  const char * name;
  int (*init)(COMP_CTX *);
  void (*finish)(COMP_CTX *);
  ossl_ssize_t (*compress)(COMP_CTX *, unsigned char *, size_t, unsigned char *, size_t);
  ossl_ssize_t (*expand)(COMP_CTX *, unsigned char *, size_t, unsigned char *, size_t);
};

c_struct comp_ctx_st {
  struct comp_method_st * meth;
  unsigned long compress_in;
  unsigned long compress_out;
  unsigned long expand_in;
  unsigned long expand_out;
  void * data;
};

c_proto COMP_METHOD * COMP_brotli(void);

c_fn COMP_METHOD * COMP_brotli(void) {
  COMP_METHOD * meth = ((void *)0);
  return meth;
}

c_fn COMP_METHOD * COMP_brotli_oneshot(void) {
  COMP_METHOD * meth = ((void *)0);
  return meth;
}

c_fn void ossl_comp_brotli_cleanup(void) {
}

c_fn const BIO_METHOD * BIO_f_brotli(void) {
  return ((void *)0);
}

c_tu_end sourceTU

end OpenSSL.CryptoComp.CBrotli
