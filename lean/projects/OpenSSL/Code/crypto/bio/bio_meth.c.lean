import C99.DSL

set_option maxRecDepth 2000000
set_option maxHeartbeats 0

namespace OpenSSL.CryptoBio.BioMeth

open C99

c_tu_begin sourceTU "crypto/bio/bio_meth.c"


c_typedef unsigned char __uint8_t;

c_typedef unsigned short __uint16_t;

c_typedef unsigned int __uint32_t;

c_typedef unsigned long __uint64_t;

c_typedef __uint8_t uint8_t;

c_typedef __uint16_t uint16_t;

c_typedef __uint32_t uint32_t;

c_typedef __uint64_t uint64_t;

c_typedef unsigned long size_t;

c_typedef int pthread_once_t;

c_fwd struct bio_st;

c_typedef struct bio_st BIO;

c_fwd struct crypto_ex_data_st;

c_typedef struct crypto_ex_data_st CRYPTO_EX_DATA;

c_fwd struct ossl_lib_ctx_st;

c_typedef struct ossl_lib_ctx_st OSSL_LIB_CTX;

c_fwd struct stack_st_void;

c_struct crypto_ex_data_st {
  OSSL_LIB_CTX * ctx;
  struct stack_st_void * sk;
};

c_fwd struct stack_st_void;

c_pp "void * CRYPTO_zalloc(size_t, const char *, int) __attribute__((malloc));"
c_proto void * CRYPTO_zalloc(size_t num, const char * file, int line);

c_proto char * CRYPTO_strdup(const char * str, const char * file, int line);

c_proto void CRYPTO_free(void * ptr, const char * file, int line);

c_typedef pthread_once_t CRYPTO_ONCE;

c_proto int CRYPTO_THREAD_run_once(CRYPTO_ONCE * once, void (*init)(void));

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

c_proto long BIO_ctrl(BIO * bp, int cmd, long larg, void * parg);

c_proto void ERR_new(void);

c_proto void ERR_set_debug(const char * file, int line, const char * func);

c_proto void ERR_set_error(int lib, int reason, const char * fmt, ...);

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

c_proto int bwrite_conv(BIO * bio, const char * data, size_t datal, size_t * written);

c_proto int bread_conv(BIO * bio, char * data, size_t datal, size_t * read);

c_enum memory_order {
  memory_order_relaxed = 0,
  memory_order_consume = 1,
  memory_order_acquire = 2,
  memory_order_release = 3,
  memory_order_acq_rel = 4,
  memory_order_seq_cst = 5
};

c_typedef struct {
  _Atomic(int) val;
} CRYPTO_REF_COUNT;

c_fn static inline _Bool CRYPTO_UP_REF(CRYPTO_REF_COUNT * refcnt, int * ret) {
  *ret = __c11_atomic_fetch_add(&refcnt->val, 1, memory_order_relaxed) + 1;
  return 1;
}

c_pp "__attribute__((unused))"
c_fn static inline int CRYPTO_NEW_REF(CRYPTO_REF_COUNT * refcnt, int n) {
  refcnt->val = n;
  return 1;
}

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

c_global extern CRYPTO_REF_COUNT bio_type_count;

c_global CRYPTO_REF_COUNT bio_type_count;

c_global static CRYPTO_ONCE bio_type_init = 0;

c_proto static int do_bio_type_init(void);

c_global static int do_bio_type_init_ossl_ret_ = 0;

c_fn static void do_bio_type_init_ossl_(void) {
  do_bio_type_init_ossl_ret_ = do_bio_type_init();
}

c_fn static int do_bio_type_init(void) {
  return CRYPTO_NEW_REF(&bio_type_count, 128);
}

c_fn int BIO_get_new_index(void) {
  int newval;
  if (!(CRYPTO_THREAD_run_once(&bio_type_init, do_bio_type_init_ossl_) ? do_bio_type_init_ossl_ret_ : 0)) {
    (ERR_new(), ERR_set_debug("crypto/bio/bio_meth.c", 27, __func__), ERR_set_error)((32), ((15 | (2 << 18L))), ((void *)0));
    return -1;
  }
  if (!CRYPTO_UP_REF(&bio_type_count, &newval))
    return -1;
  if (newval > 255)
    return -1;
  return newval;
}

c_fn BIO_METHOD * BIO_meth_new(int type, const char * name) {
  BIO_METHOD * biom = CRYPTO_zalloc((sizeof(BIO_METHOD)), "crypto/bio/bio_meth.c", 39);
  if (biom == ((void *)0) || (biom->name = CRYPTO_strdup(name, "crypto/bio/bio_meth.c", 42)) == ((void *)0)) {
    CRYPTO_free(biom, "crypto/bio/bio_meth.c", 43);
    return ((void *)0);
  }
  biom->type = type;
  return biom;
}

c_fn void BIO_meth_free(BIO_METHOD * biom) {
  if (biom != ((void *)0)) {
    CRYPTO_free(biom->name, "crypto/bio/bio_meth.c", 53);
    CRYPTO_free(biom, "crypto/bio/bio_meth.c", 54);
  }
}

c_typedef int (*c2lean_fnret_1)(BIO *, const char *, int);

c_fn c2lean_fnret_1 BIO_meth_get_write(const BIO_METHOD * biom) {
  return biom->bwrite_old;
}

c_typedef int (*c2lean_fnret_2)(BIO *, const char *, size_t, size_t *);

c_fn c2lean_fnret_2 BIO_meth_get_write_ex(const BIO_METHOD * biom) {
  return biom->bwrite;
}

c_fn int bwrite_conv(BIO * bio, const char * data, size_t datal, size_t * written) {
  int ret;
  if (datal > 2147483647)
    datal = 2147483647;
  ret = bio->method->bwrite_old(bio, data, (int)datal);
  if (ret <= 0) {
    *written = 0;
    return ret;
  }
  *written = (size_t)ret;
  return 1;
}

c_fn int BIO_meth_set_write(BIO_METHOD * biom, int (*bwrite)(BIO *, const char *, int)) {
  biom->bwrite_old = bwrite;
  biom->bwrite = bwrite_conv;
  return 1;
}

c_fn int BIO_meth_set_write_ex(BIO_METHOD * biom, int (*bwrite)(BIO *, const char *, size_t, size_t *)) {
  biom->bwrite_old = ((void *)0);
  biom->bwrite = bwrite;
  return 1;
}

c_typedef int (*c2lean_fnret_3)(BIO *, char *, int);

c_fn c2lean_fnret_3 BIO_meth_get_read(const BIO_METHOD * biom) {
  return biom->bread_old;
}

c_typedef int (*c2lean_fnret_4)(BIO *, char *, size_t, size_t *);

c_fn c2lean_fnret_4 BIO_meth_get_read_ex(const BIO_METHOD * biom) {
  return biom->bread;
}

c_fn int bread_conv(BIO * bio, char * data, size_t datal, size_t * readbytes) {
  int ret;
  if (datal == 0) {
    *readbytes = 0;
    return 1;
  }
  if (datal > 2147483647)
    datal = 2147483647;
  ret = bio->method->bread_old(bio, data, (int)datal);
  bio->flags &= ~128;
  if (ret == 0) {
    if (BIO_ctrl(bio, 2, 0, ((void *)0)) == 0)
      bio->flags |= 128;
    *readbytes = 0;
    return 0;
  }
  if (ret < 0) {
    *readbytes = 0;
    return ret;
  }
  *readbytes = (size_t)ret;
  return 1;
}

c_fn int BIO_meth_set_read(BIO_METHOD * biom, int (*bread)(BIO *, char *, int)) {
  biom->bread_old = bread;
  biom->bread = bread_conv;
  return 1;
}

c_fn int BIO_meth_set_read_ex(BIO_METHOD * biom, int (*bread)(BIO *, char *, size_t, size_t *)) {
  biom->bread_old = ((void *)0);
  biom->bread = bread;
  return 1;
}

c_typedef int (*c2lean_fnret_5)(BIO *, const char *);

c_fn c2lean_fnret_5 BIO_meth_get_puts(const BIO_METHOD * biom) {
  return biom->bputs;
}

c_fn int BIO_meth_set_puts(BIO_METHOD * biom, int (*bputs)(BIO *, const char *)) {
  biom->bputs = bputs;
  return 1;
}

c_fn c2lean_fnret_3 BIO_meth_get_gets(const BIO_METHOD * biom) {
  return biom->bgets;
}

c_fn int BIO_meth_set_gets(BIO_METHOD * biom, int (*bgets)(BIO *, char *, int)) {
  biom->bgets = bgets;
  return 1;
}

c_typedef long (*c2lean_fnret_6)(BIO *, int, long, void *);

c_fn c2lean_fnret_6 BIO_meth_get_ctrl(const BIO_METHOD * biom) {
  return biom->ctrl;
}

c_fn int BIO_meth_set_ctrl(BIO_METHOD * biom, long (*ctrl)(BIO *, int, long, void *)) {
  biom->ctrl = ctrl;
  return 1;
}

c_typedef int (*c2lean_fnret_7)(BIO *);

c_fn c2lean_fnret_7 BIO_meth_get_create(const BIO_METHOD * biom) {
  return biom->create;
}

c_fn int BIO_meth_set_create(BIO_METHOD * biom, int (*create)(BIO *)) {
  biom->create = create;
  return 1;
}

c_fn c2lean_fnret_7 BIO_meth_get_destroy(const BIO_METHOD * biom) {
  return biom->destroy;
}

c_fn int BIO_meth_set_destroy(BIO_METHOD * biom, int (*destroy)(BIO *)) {
  biom->destroy = destroy;
  return 1;
}

c_typedef long (*c2lean_fnret_8)(BIO *, int, BIO_info_cb *);

c_fn c2lean_fnret_8 BIO_meth_get_callback_ctrl(const BIO_METHOD * biom) {
  return biom->callback_ctrl;
}

c_fn int BIO_meth_set_callback_ctrl(BIO_METHOD * biom, long (*callback_ctrl)(BIO *, int, BIO_info_cb *)) {
  biom->callback_ctrl = callback_ctrl;
  return 1;
}

c_fn int BIO_meth_set_sendmmsg(BIO_METHOD * biom, int (*bsendmmsg)(BIO *, BIO_MSG *, size_t, size_t, uint64_t, size_t *)) {
  biom->bsendmmsg = bsendmmsg;
  return 1;
}

c_typedef int (*c2lean_fnret_9)(BIO *, BIO_MSG *, size_t, size_t, uint64_t, size_t *);

c_fn c2lean_fnret_9 BIO_meth_get_sendmmsg(const BIO_METHOD * biom) {
  return biom->bsendmmsg;
}

c_fn int BIO_meth_set_recvmmsg(BIO_METHOD * biom, int (*brecvmmsg)(BIO *, BIO_MSG *, size_t, size_t, uint64_t, size_t *)) {
  biom->brecvmmsg = brecvmmsg;
  return 1;
}

c_fn c2lean_fnret_9 BIO_meth_get_recvmmsg(const BIO_METHOD * biom) {
  return biom->brecvmmsg;
}

c_tu_end sourceTU

end OpenSSL.CryptoBio.BioMeth
