import C99.DSL

set_option maxRecDepth 2000000
set_option maxHeartbeats 0

namespace OpenSSL.CryptoBio.BioLib

open C99

c_tu_begin sourceTU "crypto/bio/bio_lib.c"


c_typedef unsigned long size_t;

c_typedef unsigned char __uint8_t;

c_typedef unsigned short __uint16_t;

c_typedef unsigned int __uint32_t;

c_typedef unsigned long __uint64_t;

c_typedef long __time_t;

c_typedef __time_t time_t;

c_pp "extern time_t time(time_t *) __attribute__((nothrow));"
c_proto extern time_t time(time_t * __timer);

c_typedef __uint8_t uint8_t;

c_typedef __uint16_t uint16_t;

c_typedef __uint32_t uint32_t;

c_typedef __uint64_t uint64_t;

c_typedef unsigned long uintptr_t;

c_fwd struct bio_st;

c_typedef struct bio_st BIO;

c_fwd struct ssl_st;

c_typedef struct ssl_st SSL;

c_fwd struct crypto_ex_data_st;

c_typedef struct crypto_ex_data_st CRYPTO_EX_DATA;

c_fwd struct ossl_lib_ctx_st;

c_typedef struct ossl_lib_ctx_st OSSL_LIB_CTX;

c_typedef void CRYPTO_RWLOCK;

c_proto void CRYPTO_THREAD_lock_free(CRYPTO_RWLOCK * lock);

c_fwd struct stack_st_void;

c_struct crypto_ex_data_st {
  OSSL_LIB_CTX * ctx;
  struct stack_st_void * sk;
};

c_fwd struct stack_st_void;

c_proto int CRYPTO_new_ex_data(int class_index, void * obj, CRYPTO_EX_DATA * ad);

c_proto int CRYPTO_dup_ex_data(int class_index, CRYPTO_EX_DATA * to, const CRYPTO_EX_DATA * from);

c_proto void CRYPTO_free_ex_data(int class_index, void * obj, CRYPTO_EX_DATA * ad);

c_proto int CRYPTO_set_ex_data(CRYPTO_EX_DATA * ad, int idx, void * val);

c_proto void * CRYPTO_get_ex_data(const CRYPTO_EX_DATA * ad, int idx);

c_pp "void * CRYPTO_zalloc(size_t, const char *, int) __attribute__((malloc));"
c_proto void * CRYPTO_zalloc(size_t num, const char * file, int line);

c_proto void CRYPTO_free(void * ptr, const char * file, int line);

c_proto void OSSL_sleep(uint64_t millis);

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

c_proto void BIO_set_flags(BIO * b, int flags);

c_proto int BIO_test_flags(const BIO * b, int flags);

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

c_struct bio_mmsg_cb_args_st {
  BIO_MSG * msg;
  size_t stride;
  size_t num_msg;
  uint64_t flags;
  size_t * msgs_processed;
};

c_typedef struct bio_mmsg_cb_args_st BIO_MMSG_CB_ARGS;

c_struct bio_poll_descriptor_st {
  uint32_t type;
  union {
    int fd;
    void * custom;
    uintptr_t custom_ui;
    SSL * ssl;
  } value;
};

c_typedef struct bio_poll_descriptor_st BIO_POLL_DESCRIPTOR;

c_proto BIO * BIO_new_ex(OSSL_LIB_CTX * libctx, const BIO_METHOD * method);

c_proto BIO * BIO_new(const BIO_METHOD * type);

c_proto int BIO_free(BIO * a);

c_proto int BIO_read(BIO * b, void * data, int dlen);

c_proto int BIO_puts(BIO * bp, const char * buf);

c_proto long BIO_ctrl(BIO * bp, int cmd, long larg, void * parg);

c_proto int BIO_eof(BIO * b);

c_proto BIO * BIO_push(BIO * b, BIO * append);

c_proto void BIO_free_all(BIO * a);

c_proto int BIO_sock_non_fatal_error(int error);

c_proto int BIO_socket_wait(int fd, int for_read, time_t max_time);

c_pp "__attribute__((unused))"
c_fn static inline int ERR_GET_LIB(unsigned long errcode) {
  if ((((errcode) & ((unsigned int)2147483647 + 1)) != 0))
    return 2;
  return (errcode >> 23L) & 255;
}

c_pp "__attribute__((unused))"
c_fn static inline int ERR_GET_REASON(unsigned long errcode) {
  if ((((errcode) & ((unsigned int)2147483647 + 1)) != 0))
    return errcode & ((unsigned int)2147483647);
  return errcode & 8388607;
}

c_proto void ERR_new(void);

c_proto void ERR_set_debug(const char * file, int line, const char * func);

c_proto void ERR_set_error(int lib, int reason, const char * fmt, ...);

c_proto unsigned long ERR_peek_last_error(void);

c_proto int ERR_set_mark(void);

c_proto int ERR_pop_to_mark(void);

c_proto int ERR_clear_last_mark(void);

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

c_fn static inline int CRYPTO_DOWN_REF(CRYPTO_REF_COUNT * refcnt, int * ret) {
  *ret = __c11_atomic_fetch_sub(&refcnt->val, 1, memory_order_release) - 1;
  if (*ret == 0)
    __c11_atomic_thread_fence(memory_order_acquire);
  return 1;
}

c_pp "__attribute__((unused))"
c_fn static inline int CRYPTO_NEW_REF(CRYPTO_REF_COUNT * refcnt, int n) {
  refcnt->val = n;
  return 1;
}

c_pp "__attribute__((unused))"
c_fn static inline void CRYPTO_FREE_REF(CRYPTO_REF_COUNT * refcnt) {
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

c_global extern CRYPTO_RWLOCK * bio_lookup_lock;

c_global extern CRYPTO_REF_COUNT bio_type_count;

c_proto void bio_sock_cleanup_int(void);

c_fn static long bio_call_callback(BIO * b, int oper, const char * argp, size_t len, int argi, long argl, long inret, size_t * processed) {
  long ret = inret;
  int bareoper;
  if (b->callback_ex != ((void *)0))
    return b->callback_ex(b, oper, argp, len, argi, argl, inret, processed);
  bareoper = oper & ~128;
  if (((bareoper) == 2 || (bareoper) == 3 || (bareoper) == 5)) {
    if (len > 2147483647)
      return -1;
    argi = (int)len;
  }
  if (inret > 0 && (oper & 128) && bareoper != 6) {
    if (*processed > 2147483647)
      return -1;
    inret = (long)*processed;
  }
  ret = b->callback(b, oper, argp, argi, argl, inret);
  if (ret > 0 && (oper & 128) && bareoper != 6) {
    *processed = (size_t)ret;
    ret = 1;
  }
  return ret;
}

c_fn BIO * BIO_new_ex(OSSL_LIB_CTX * libctx, const BIO_METHOD * method) {
  BIO * bio = CRYPTO_zalloc((sizeof((*bio))), "crypto/bio/bio_lib.c", 83);
  if (bio == ((void *)0))
    return ((void *)0);
  bio->libctx = libctx;
  bio->method = method;
  bio->shutdown = 1;
  if (!CRYPTO_NEW_REF(&bio->references, 1))
    goto err;
  if (!CRYPTO_new_ex_data(12, bio, &bio->ex_data))
    goto err;
  if (method->create != ((void *)0) && !method->create(bio)) {
    (ERR_new(), ERR_set_debug("crypto/bio/bio_lib.c", 99, __func__), ERR_set_error)((32), ((261 | ((1 << 18L) | (2 << 18L)))), ((void *)0));
    CRYPTO_free_ex_data(12, bio, &bio->ex_data);
    goto err;
  }
  if (method->create == ((void *)0))
    bio->init = 1;
  return bio;
  err:
  CRYPTO_FREE_REF(&bio->references);
  CRYPTO_free(bio, "crypto/bio/bio_lib.c", 110);
  return ((void *)0);
}

c_fn BIO * BIO_new(const BIO_METHOD * method) {
  return BIO_new_ex(((void *)0), method);
}

c_fn static int BIO_free_int(BIO * a, int * ret) {
  if (a == ((void *)0))
    return 0;
  if (CRYPTO_DOWN_REF(&a->references, ret) <= 0)
    return 0;
  ((void)0);
  ;
  if (*ret > 0)
    return 1;
  ;
  if (((a)->callback != ((void *)0) || (a)->callback_ex != ((void *)0))) {
    if ((int)bio_call_callback(a, 1, ((void *)0), 0, 0, 0L, 1L, ((void *)0)) <= 0)
      return 0;
  }
  if ((a->method != ((void *)0)) && (a->method->destroy != ((void *)0)))
    a->method->destroy(a);
  CRYPTO_free_ex_data(12, a, &a->ex_data);
  CRYPTO_FREE_REF(&a->references);
  CRYPTO_free(a, "crypto/bio/bio_lib.c", 145);
  return 1;
}

c_fn int BIO_free(BIO * b) {
  int ref;
  return BIO_free_int(b, &ref);
}

c_fn void BIO_set_data(BIO * a, void * ptr) {
  a->ptr = ptr;
}

c_fn void * BIO_get_data(BIO * a) {
  return a->ptr;
}

c_fn void BIO_set_init(BIO * a, int init) {
  a->init = init;
}

c_fn int BIO_get_init(BIO * a) {
  return a->init;
}

c_fn void BIO_set_shutdown(BIO * a, int shut) {
  a->shutdown = shut;
}

c_fn int BIO_get_shutdown(BIO * a) {
  return a->shutdown;
}

c_fn void BIO_vfree(BIO * a) {
  BIO_free(a);
}

c_fn int BIO_up_ref(BIO * a) {
  int i;
  if (!CRYPTO_UP_REF(&a->references, &i))
    return 0;
  ((void)0);
  ;
  ;
  return i > 1;
}

c_fn void BIO_clear_flags(BIO * b, int flags) {
  b->flags &= ~flags;
}

c_fn int BIO_test_flags(const BIO * b, int flags) {
  return (b->flags & flags);
}

c_fn void BIO_set_flags(BIO * b, int flags) {
  b->flags |= flags;
}

c_fn long BIO_set_send_flags(BIO * b, int flags) {
  return BIO_ctrl(b, 160, (long)flags, ((void *)0));
}

c_fn BIO_callback_fn BIO_get_callback(const BIO * b) {
  return b->callback;
}

c_fn void BIO_set_callback(BIO * b, BIO_callback_fn cb) {
  b->callback = cb;
}

c_fn BIO_callback_fn_ex BIO_get_callback_ex(const BIO * b) {
  return b->callback_ex;
}

c_fn void BIO_set_callback_ex(BIO * b, BIO_callback_fn_ex cb) {
  b->callback_ex = cb;
}

c_fn void BIO_set_callback_arg(BIO * b, char * arg) {
  b->cb_arg = arg;
}

c_fn char * BIO_get_callback_arg(const BIO * b) {
  return b->cb_arg;
}

c_fn const char * BIO_method_name(const BIO * b) {
  return b->method->name;
}

c_fn int BIO_method_type(const BIO * b) {
  return b->method->type;
}

c_fn static int bio_read_intern(BIO * b, void * data, size_t dlen, size_t * readbytes) {
  int ret;
  if (b == ((void *)0)) {
    (ERR_new(), ERR_set_debug("crypto/bio/bio_lib.c", 281, __func__), ERR_set_error)((32), ((258 | ((1 << 18L) | (2 << 18L)))), ((void *)0));
    return -1;
  }
  if (b->method == ((void *)0) || b->method->bread == ((void *)0)) {
    (ERR_new(), ERR_set_debug("crypto/bio/bio_lib.c", 285, __func__), ERR_set_error)((32), (121), ((void *)0));
    return -2;
  }
  if (((b)->callback != ((void *)0) || (b)->callback_ex != ((void *)0)) && ((ret = (int)bio_call_callback(b, 2, data, dlen, 0, 0L, 1L, ((void *)0))) <= 0))
    return ret;
  if (!b->init) {
    (ERR_new(), ERR_set_debug("crypto/bio/bio_lib.c", 293, __func__), ERR_set_error)((32), (120), ((void *)0));
    return -1;
  }
  ret = b->method->bread(b, data, dlen, readbytes);
  if (ret > 0)
    b->num_read += (uint64_t)*readbytes;
  if (ret == 0 && dlen > 0 && BIO_eof(b) == 0)
    ret = -1;
  if (((b)->callback != ((void *)0) || (b)->callback_ex != ((void *)0)))
    ret = (int)bio_call_callback(b, 2 | 128, data, dlen, 0, 0L, ret, readbytes);
  if (ret > 0 && *readbytes > dlen) {
    (ERR_new(), ERR_set_debug("crypto/bio/bio_lib.c", 315, __func__), ERR_set_error)((32), ((259 | ((1 << 18L) | (2 << 18L)))), ((void *)0));
    return -1;
  }
  return ret;
}

c_fn int BIO_read(BIO * b, void * data, int dlen) {
  size_t readbytes;
  int ret;
  if (dlen < 0) {
    (ERR_new(), ERR_set_debug("crypto/bio/bio_lib.c", 328, __func__), ERR_set_error)((32), ((262 | (2 << 18L))), ((void *)0));
    return -1;
  }
  ret = bio_read_intern(b, data, (size_t)dlen, &readbytes);
  if (ret > 0) {
    ret = (int)readbytes;
  }
  return ret;
}

c_fn int BIO_read_ex(BIO * b, void * data, size_t dlen, size_t * readbytes) {
  return bio_read_intern(b, data, dlen, readbytes) > 0;
}

c_fn static int bio_write_intern(BIO * b, const void * data, size_t dlen, size_t * written) {
  size_t local_written;
  int ret;
  if (written != ((void *)0))
    *written = 0;
  if (b == ((void *)0))
    return 0;
  if (b->method == ((void *)0) || b->method->bwrite == ((void *)0)) {
    (ERR_new(), ERR_set_debug("crypto/bio/bio_lib.c", 363, __func__), ERR_set_error)((32), (121), ((void *)0));
    return -2;
  }
  if (((b)->callback != ((void *)0) || (b)->callback_ex != ((void *)0)) && ((ret = (int)bio_call_callback(b, 3, data, dlen, 0, 0L, 1L, ((void *)0))) <= 0))
    return ret;
  if (!b->init) {
    (ERR_new(), ERR_set_debug("crypto/bio/bio_lib.c", 371, __func__), ERR_set_error)((32), (120), ((void *)0));
    return -1;
  }
  ret = b->method->bwrite(b, data, dlen, &local_written);
  if (ret > 0)
    b->num_write += (uint64_t)local_written;
  if (((b)->callback != ((void *)0) || (b)->callback_ex != ((void *)0)))
    ret = (int)bio_call_callback(b, 3 | 128, data, dlen, 0, 0L, ret, &local_written);
  if (written != ((void *)0))
    *written = local_written;
  return ret;
}

c_fn int BIO_write(BIO * b, const void * data, int dlen) {
  size_t written;
  int ret;
  if (dlen <= 0)
    return 0;
  ret = bio_write_intern(b, data, (size_t)dlen, &written);
  if (ret > 0) {
    ret = (int)written;
  }
  return ret;
}

c_fn int BIO_write_ex(BIO * b, const void * data, size_t dlen, size_t * written) {
  return bio_write_intern(b, data, dlen, written) > 0 || (b != ((void *)0) && dlen == 0);
}

c_fn int BIO_sendmmsg(BIO * b, BIO_MSG * msg, size_t stride, size_t num_msg, uint64_t flags, size_t * msgs_processed) {
  size_t ret;
  BIO_MMSG_CB_ARGS args;
  if (b == ((void *)0)) {
    *msgs_processed = 0;
    (ERR_new(), ERR_set_debug("crypto/bio/bio_lib.c", 422, __func__), ERR_set_error)((32), ((258 | ((1 << 18L) | (2 << 18L)))), ((void *)0));
    return 0;
  }
  if (b->method == ((void *)0) || b->method->bsendmmsg == ((void *)0)) {
    *msgs_processed = 0;
    (ERR_new(), ERR_set_debug("crypto/bio/bio_lib.c", 428, __func__), ERR_set_error)((32), (121), ((void *)0));
    return 0;
  }
  if (((b)->callback != ((void *)0) || (b)->callback_ex != ((void *)0))) {
    args.msg = msg;
    args.stride = stride;
    args.num_msg = num_msg;
    args.flags = flags;
    args.msgs_processed = msgs_processed;
    ret = (size_t)bio_call_callback(b, 8, (void *)&args, 0, 0, 0, 1, ((void *)0));
    if (ret <= 0)
      return 0;
  }
  if (!b->init) {
    *msgs_processed = 0;
    (ERR_new(), ERR_set_debug("crypto/bio/bio_lib.c", 447, __func__), ERR_set_error)((32), (120), ((void *)0));
    return 0;
  }
  ret = b->method->bsendmmsg(b, msg, stride, num_msg, flags, msgs_processed);
  if (((b)->callback != ((void *)0) || (b)->callback_ex != ((void *)0)))
    ret = (size_t)bio_call_callback(b, 8 | 128, (void *)&args, ret, 0, 0, (long)ret, msgs_processed);
  return ret > 0;
}

c_fn int BIO_recvmmsg(BIO * b, BIO_MSG * msg, size_t stride, size_t num_msg, uint64_t flags, size_t * msgs_processed) {
  size_t ret;
  BIO_MMSG_CB_ARGS args;
  if (b == ((void *)0)) {
    *msgs_processed = 0;
    (ERR_new(), ERR_set_debug("crypto/bio/bio_lib.c", 469, __func__), ERR_set_error)((32), ((258 | ((1 << 18L) | (2 << 18L)))), ((void *)0));
    return 0;
  }
  if (b->method == ((void *)0) || b->method->brecvmmsg == ((void *)0)) {
    *msgs_processed = 0;
    (ERR_new(), ERR_set_debug("crypto/bio/bio_lib.c", 475, __func__), ERR_set_error)((32), (121), ((void *)0));
    return 0;
  }
  if (((b)->callback != ((void *)0) || (b)->callback_ex != ((void *)0))) {
    args.msg = msg;
    args.stride = stride;
    args.num_msg = num_msg;
    args.flags = flags;
    args.msgs_processed = msgs_processed;
    ret = bio_call_callback(b, 7, (void *)&args, 0, 0, 0, 1, ((void *)0));
    if (ret <= 0)
      return 0;
  }
  if (!b->init) {
    *msgs_processed = 0;
    (ERR_new(), ERR_set_debug("crypto/bio/bio_lib.c", 494, __func__), ERR_set_error)((32), (120), ((void *)0));
    return 0;
  }
  ret = b->method->brecvmmsg(b, msg, stride, num_msg, flags, msgs_processed);
  if (((b)->callback != ((void *)0) || (b)->callback_ex != ((void *)0)))
    ret = (size_t)bio_call_callback(b, 7 | 128, (void *)&args, ret, 0, 0, (long)ret, msgs_processed);
  return ret > 0;
}

c_fn int BIO_get_rpoll_descriptor(BIO * b, BIO_POLL_DESCRIPTOR * desc) {
  return BIO_ctrl(b, 91, 0, desc);
}

c_fn int BIO_get_wpoll_descriptor(BIO * b, BIO_POLL_DESCRIPTOR * desc) {
  return BIO_ctrl(b, 92, 0, desc);
}

c_fn int BIO_puts(BIO * b, const char * buf) {
  int ret;
  size_t written = 0;
  if (b == ((void *)0)) {
    (ERR_new(), ERR_set_debug("crypto/bio/bio_lib.c", 523, __func__), ERR_set_error)((32), ((258 | ((1 << 18L) | (2 << 18L)))), ((void *)0));
    return -1;
  }
  if (b->method == ((void *)0) || b->method->bputs == ((void *)0)) {
    (ERR_new(), ERR_set_debug("crypto/bio/bio_lib.c", 527, __func__), ERR_set_error)((32), (121), ((void *)0));
    return -2;
  }
  if (((b)->callback != ((void *)0) || (b)->callback_ex != ((void *)0))) {
    ret = (int)bio_call_callback(b, 4, buf, 0, 0, 0L, 1L, ((void *)0));
    if (ret <= 0)
      return ret;
  }
  if (!b->init) {
    (ERR_new(), ERR_set_debug("crypto/bio/bio_lib.c", 538, __func__), ERR_set_error)((32), (120), ((void *)0));
    return -1;
  }
  ret = b->method->bputs(b, buf);
  if (ret > 0) {
    b->num_write += (uint64_t)ret;
    written = ret;
    ret = 1;
  }
  if (((b)->callback != ((void *)0) || (b)->callback_ex != ((void *)0)))
    ret = (int)bio_call_callback(b, 4 | 128, buf, 0, 0, 0L, ret, &written);
  if (ret > 0) {
    if (written > 2147483647) {
      (ERR_new(), ERR_set_debug("crypto/bio/bio_lib.c", 556, __func__), ERR_set_error)((32), (102), ((void *)0));
      ret = -1;
    } else {
      ret = (int)written;
    }
  }
  return ret;
}

c_fn int BIO_gets(BIO * b, char * buf, int size) {
  int ret;
  size_t readbytes = 0;
  if (b == ((void *)0)) {
    (ERR_new(), ERR_set_debug("crypto/bio/bio_lib.c", 572, __func__), ERR_set_error)((32), ((258 | ((1 << 18L) | (2 << 18L)))), ((void *)0));
    return -1;
  }
  if (b->method == ((void *)0) || b->method->bgets == ((void *)0)) {
    (ERR_new(), ERR_set_debug("crypto/bio/bio_lib.c", 576, __func__), ERR_set_error)((32), (121), ((void *)0));
    return -2;
  }
  if (size < 0) {
    (ERR_new(), ERR_set_debug("crypto/bio/bio_lib.c", 581, __func__), ERR_set_error)((32), (125), ((void *)0));
    return -1;
  }
  if (((b)->callback != ((void *)0) || (b)->callback_ex != ((void *)0))) {
    ret = (int)bio_call_callback(b, 5, buf, size, 0, 0L, 1, ((void *)0));
    if (ret <= 0)
      return ret;
  }
  if (!b->init) {
    (ERR_new(), ERR_set_debug("crypto/bio/bio_lib.c", 592, __func__), ERR_set_error)((32), (120), ((void *)0));
    return -1;
  }
  ret = b->method->bgets(b, buf, size);
  if (ret > 0) {
    readbytes = ret;
    ret = 1;
  }
  if (((b)->callback != ((void *)0) || (b)->callback_ex != ((void *)0)))
    ret = (int)bio_call_callback(b, 5 | 128, buf, size, 0, 0L, ret, &readbytes);
  if (ret > 0) {
    if (readbytes > (size_t)size)
      ret = -1;
    else
      ret = (int)readbytes;
  }
  return ret;
}

c_fn int BIO_get_line(BIO * bio, char * buf, int size) {
  int ret = 0;
  char * ptr = buf;
  if (buf == ((void *)0)) {
    (ERR_new(), ERR_set_debug("crypto/bio/bio_lib.c", 624, __func__), ERR_set_error)((32), ((258 | ((1 << 18L) | (2 << 18L)))), ((void *)0));
    return -1;
  }
  if (size <= 0) {
    (ERR_new(), ERR_set_debug("crypto/bio/bio_lib.c", 628, __func__), ERR_set_error)((32), (125), ((void *)0));
    return -1;
  }
  *buf = '\x00';
  if (bio == ((void *)0)) {
    (ERR_new(), ERR_set_debug("crypto/bio/bio_lib.c", 634, __func__), ERR_set_error)((32), ((258 | ((1 << 18L) | (2 << 18L)))), ((void *)0));
    return -1;
  }
  if (!bio->init) {
    (ERR_new(), ERR_set_debug("crypto/bio/bio_lib.c", 638, __func__), ERR_set_error)((32), (120), ((void *)0));
    return -1;
  }
  while (size.- > 1 && (ret = BIO_read(bio, ptr, 1)) > 0)
    if (*ptr++ == '\x0a')
      break;
  *ptr = '\x00';
  return ret > 0 || BIO_eof(bio) ? (int)(ptr - buf) : ret;
}

c_fn int BIO_indent(BIO * b, int indent, int max) {
  if (indent < 0)
    indent = 0;
  if (indent > max)
    indent = max;
  while (indent.-)
    if (BIO_puts(b, " ") != 1)
      return 0;
  return 1;
}

c_fn long BIO_int_ctrl(BIO * b, int cmd, long larg, int iarg) {
  int i;
  i = iarg;
  return BIO_ctrl(b, cmd, larg, (char *)&i);
}

c_fn void * BIO_ptr_ctrl(BIO * b, int cmd, long larg) {
  void * p = ((void *)0);
  if (BIO_ctrl(b, cmd, larg, (char *)&p) <= 0)
    return ((void *)0);
  else
    return p;
}

c_fn long BIO_ctrl(BIO * b, int cmd, long larg, void * parg) {
  long ret;
  if (b == ((void *)0))
    return -1;
  if (b->method == ((void *)0) || b->method->ctrl == ((void *)0)) {
    (ERR_new(), ERR_set_debug("crypto/bio/bio_lib.c", 686, __func__), ERR_set_error)((32), (121), ((void *)0));
    return -2;
  }
  if (((b)->callback != ((void *)0) || (b)->callback_ex != ((void *)0))) {
    ret = bio_call_callback(b, 6, parg, 0, cmd, larg, 1L, ((void *)0));
    if (ret <= 0)
      return ret;
  }
  ret = b->method->ctrl(b, cmd, larg, parg);
  if (((b)->callback != ((void *)0) || (b)->callback_ex != ((void *)0)))
    ret = bio_call_callback(b, 6 | 128, parg, 0, cmd, larg, ret, ((void *)0));
  return ret;
}

c_fn int BIO_eof(BIO * b) {
  if ((b->flags & 128) != 0)
    return 1;
  return (int)BIO_ctrl(b, 2, 0, ((void *)0));
}

c_fn long BIO_callback_ctrl(BIO * b, int cmd, BIO_info_cb * fp) {
  long ret;
  if (b == ((void *)0))
    return -2;
  if (b->method == ((void *)0) || b->method->callback_ctrl == ((void *)0) || cmd != 14) {
    (ERR_new(), ERR_set_debug("crypto/bio/bio_lib.c", 720, __func__), ERR_set_error)((32), (121), ((void *)0));
    return -2;
  }
  if (((b)->callback != ((void *)0) || (b)->callback_ex != ((void *)0))) {
    ret = bio_call_callback(b, 6, (void *)&fp, 0, cmd, 0, 1L, ((void *)0));
    if (ret <= 0)
      return ret;
  }
  ret = b->method->callback_ctrl(b, cmd, fp);
  if (((b)->callback != ((void *)0) || (b)->callback_ex != ((void *)0)))
    ret = bio_call_callback(b, 6 | 128, (void *)&fp, 0, cmd, 0, ret, ((void *)0));
  return ret;
}

c_fn size_t BIO_ctrl_pending(BIO * bio) {
  long ret = BIO_ctrl(bio, 10, 0, ((void *)0));
  if (ret < 0)
    ret = 0;
  return (size_t)ret;
}

c_fn size_t BIO_ctrl_wpending(BIO * bio) {
  long ret = BIO_ctrl(bio, 13, 0, ((void *)0));
  if (ret < 0)
    ret = 0;
  return (size_t)ret;
}

c_fn BIO * BIO_push(BIO * b, BIO * bio) {
  BIO * lb;
  if (b == ((void *)0))
    return bio;
  lb = b;
  while (lb->next_bio != ((void *)0))
    lb = lb->next_bio;
  lb->next_bio = bio;
  if (bio != ((void *)0))
    bio->prev_bio = lb;
  BIO_ctrl(b, 6, 0, lb);
  return b;
}

c_fn BIO * BIO_pop(BIO * b) {
  BIO * ret;
  if (b == ((void *)0))
    return ((void *)0);
  ret = b->next_bio;
  BIO_ctrl(b, 7, 0, b);
  if (b->prev_bio != ((void *)0))
    b->prev_bio->next_bio = b->next_bio;
  if (b->next_bio != ((void *)0))
    b->next_bio->prev_bio = b->prev_bio;
  b->next_bio = ((void *)0);
  b->prev_bio = ((void *)0);
  return ret;
}

c_fn BIO * BIO_get_retry_BIO(BIO * bio, int * reason) {
  BIO * b;
  BIO * last;
  b = last = bio;
  for (; ; ) {
    if (!BIO_test_flags(b, 8))
      break;
    last = b;
    b = b->next_bio;
    if (b == ((void *)0))
      break;
  }
  if (reason != ((void *)0))
    *reason = last->retry_reason;
  return last;
}

c_fn int BIO_get_retry_reason(BIO * bio) {
  return bio->retry_reason;
}

c_fn void BIO_set_retry_reason(BIO * bio, int reason) {
  bio->retry_reason = reason;
}

c_fn BIO * BIO_find_type(BIO * bio, int type) {
  int mt;
  int mask;
  if (bio == ((void *)0)) {
    (ERR_new(), ERR_set_debug("crypto/bio/bio_lib.c", 843, __func__), ERR_set_error)((32), ((258 | ((1 << 18L) | (2 << 18L)))), ((void *)0));
    return ((void *)0);
  }
  mask = type & 255;
  do {
    if (bio->method != ((void *)0)) {
      mt = bio->method->type;
      if (!mask) {
        if (mt & type)
          return bio;
      } else
        if (mt == type) {
          return bio;
        }
    }
    bio = bio->next_bio;
  } while (bio != ((void *)0));
  return ((void *)0);
}

c_fn BIO * BIO_next(BIO * b) {
  if (b == ((void *)0))
    return ((void *)0);
  return b->next_bio;
}

c_fn void BIO_set_next(BIO * b, BIO * next) {
  b->next_bio = next;
}

c_fn void BIO_free_all(BIO * bio) {
  BIO * b;
  int ref;
  while (bio != ((void *)0)) {
    b = bio;
    bio = bio->next_bio;
    ref = 0;
    BIO_free_int(b, &ref);
    if (ref > 0)
      break;
  }
}

c_fn BIO * BIO_dup_chain(BIO * in) {
  BIO * ret = ((void *)0);
  BIO * eoc = ((void *)0);
  BIO * bio;
  BIO * new_bio;
  for (bio = in; bio != ((void *)0); bio = bio->next_bio) {
    if ((new_bio = BIO_new(bio->method)) == ((void *)0))
      goto err;
    new_bio->callback = bio->callback;
    new_bio->callback_ex = bio->callback_ex;
    new_bio->cb_arg = bio->cb_arg;
    new_bio->init = bio->init;
    new_bio->shutdown = bio->shutdown;
    new_bio->flags = bio->flags;
    new_bio->num = bio->num;
    if (BIO_ctrl(bio, 12, 0, (char *)((char *)new_bio)) <= 0) {
      BIO_free(new_bio);
      goto err;
    }
    if (!CRYPTO_dup_ex_data(12, &new_bio->ex_data, &bio->ex_data)) {
      BIO_free(new_bio);
      goto err;
    }
    if (ret == ((void *)0)) {
      eoc = new_bio;
      ret = eoc;
    } else {
      BIO_push(eoc, new_bio);
      eoc = new_bio;
    }
  }
  return ret;
  err:
  BIO_free_all(ret);
  return ((void *)0);
}

c_fn void BIO_copy_next_retry(BIO * b) {
  BIO_set_flags(b, BIO_test_flags(b->next_bio, ((1 | 2 | 4) | 8)));
  b->retry_reason = b->next_bio->retry_reason;
}

c_fn int BIO_set_ex_data(BIO * bio, int idx, void * data) {
  return CRYPTO_set_ex_data(&(bio->ex_data), idx, data);
}

c_fn void * BIO_get_ex_data(const BIO * bio, int idx) {
  return CRYPTO_get_ex_data(&(bio->ex_data), idx);
}

c_fn uint64_t BIO_number_read(BIO * bio) {
  if (bio)
    return bio->num_read;
  return 0;
}

c_fn uint64_t BIO_number_written(BIO * bio) {
  if (bio)
    return bio->num_write;
  return 0;
}

c_fn void bio_free_ex_data(BIO * bio) {
  CRYPTO_free_ex_data(12, bio, &bio->ex_data);
}

c_fn void bio_cleanup(void) {
  bio_sock_cleanup_int();
  CRYPTO_THREAD_lock_free(bio_lookup_lock);
  bio_lookup_lock = ((void *)0);
  CRYPTO_FREE_REF(&bio_type_count);
}

c_fn static int bio_wait(BIO * bio, time_t max_time, unsigned int nap_milliseconds) {
  int fd;
  long sec_diff;
  if (max_time == 0)
    return 1;
  if (BIO_ctrl(bio, 105, 0, (char *)(&fd)) > 0) {
    int ret = BIO_socket_wait(fd, BIO_test_flags(bio, 1), max_time);
    if (ret != -1)
      return ret;
  }
  sec_diff = (long)(max_time - time(((void *)0)));
  if (sec_diff < 0)
    return 0;
  if (sec_diff == 0) {
    if (nap_milliseconds > 1000)
      nap_milliseconds = 1000;
  } else {
    if ((unsigned long)sec_diff * 1000 < nap_milliseconds)
      nap_milliseconds = (unsigned int)sec_diff * 1000;
  }
  OSSL_sleep(nap_milliseconds);
  return 1;
}

c_fn int BIO_wait(BIO * bio, time_t max_time, unsigned int nap_milliseconds) {
  int rv = bio_wait(bio, max_time, nap_milliseconds);
  if (rv <= 0)
    (ERR_new(), ERR_set_debug("crypto/bio/bio_lib.c", 1033, __func__), ERR_set_error)((32), (rv == 0 ? 105 : 104), ((void *)0));
  return rv;
}

c_fn int BIO_do_connect_retry(BIO * bio, int timeout, int nap_milliseconds) {
  int blocking = timeout <= 0;
  time_t max_time = timeout > 0 ? time(((void *)0)) + timeout : 0;
  int rv;
  if (bio == ((void *)0)) {
    (ERR_new(), ERR_set_debug("crypto/bio/bio_lib.c", 1052, __func__), ERR_set_error)((32), ((258 | ((1 << 18L) | (2 << 18L)))), ((void *)0));
    return -1;
  }
  if (nap_milliseconds < 0)
    nap_milliseconds = 100;
  BIO_ctrl(bio, 102, (!blocking), ((void *)0));
  retry:
  ERR_set_mark();
  rv = BIO_ctrl(bio, 101, 0, ((void *)0));
  if (rv <= 0) {
    int err = ERR_peek_last_error();
    int reason = ERR_GET_REASON(err);
    int do_retry = BIO_test_flags(bio, 8);
    if (ERR_GET_LIB(err) == 32) {
      switch (reason) {
      case (2 | (2 << 18L)):
      case 103:
      case 110:
        (void)(int)BIO_ctrl(bio, 1, 0, ((void *)0));
      do_retry = 1;
      break;
      default:
        break;
      }
    }
    if (timeout >= 0 && do_retry) {
      ERR_pop_to_mark();
      rv = bio_wait(bio, max_time, nap_milliseconds);
      if (rv > 0)
        goto retry;
      (ERR_new(), ERR_set_debug("crypto/bio/bio_lib.c", 1095, __func__), ERR_set_error)((32), (rv == 0 ? 147 : 103), ((void *)0));
    } else {
      ERR_clear_last_mark();
      rv = -1;
      if (err == 0)
        (ERR_new(), ERR_set_debug("crypto/bio/bio_lib.c", 1101, __func__), ERR_set_error)((32), (103), ((void *)0));
    }
  } else {
    ERR_clear_last_mark();
  }
  return rv;
}

c_fn int BIO_err_is_non_fatal(unsigned int errcode) {
  if ((((errcode) & ((unsigned int)2147483647 + 1)) != 0))
    return BIO_sock_non_fatal_error(ERR_GET_REASON(errcode));
  else
    if (ERR_GET_LIB(errcode) == 32 && ERR_GET_REASON(errcode) == 112)
      return 1;
    else
      return 0;
}

c_tu_end sourceTU

end OpenSSL.CryptoBio.BioLib
