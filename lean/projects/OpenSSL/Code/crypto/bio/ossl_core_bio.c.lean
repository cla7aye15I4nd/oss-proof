import C99.DSL

set_option maxRecDepth 2000000
set_option maxHeartbeats 0

namespace OpenSSL.CryptoBio.OsslCoreBio

open C99

c_tu_begin sourceTU "crypto/bio/ossl_core_bio.c"

c_include "stdarg.h"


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

c_fwd struct ossl_core_bio_st;

c_typedef struct ossl_core_bio_st OSSL_CORE_BIO;

c_fwd struct stack_st_void;

c_struct crypto_ex_data_st {
  OSSL_LIB_CTX * ctx;
  struct stack_st_void * sk;
};

c_fwd struct stack_st_void;

c_pp "void * CRYPTO_malloc(size_t, const char *, int) __attribute__((malloc));"
c_proto void * CRYPTO_malloc(size_t num, const char * file, int line);

c_proto void CRYPTO_free(void * ptr, const char * file, int line);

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

c_proto BIO * BIO_new_file(const char * filename, const char * mode);

c_proto int BIO_free(BIO * a);

c_proto int BIO_up_ref(BIO * a);

c_proto int BIO_read_ex(BIO * b, void * data, size_t dlen, size_t * readbytes);

c_proto int BIO_gets(BIO * bp, char * buf, int size);

c_proto int BIO_write_ex(BIO * b, const void * data, size_t dlen, size_t * written);

c_proto int BIO_puts(BIO * bp, const char * buf);

c_proto long BIO_ctrl(BIO * bp, int cmd, long larg, void * parg);

c_proto BIO * BIO_new_mem_buf(const void * buf, int len);

c_fwd struct __va_list_tag;

c_proto int BIO_vprintf(BIO * bio, const char * format, va_list args);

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

c_proto int ossl_core_bio_free(OSSL_CORE_BIO * cb);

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

c_struct ossl_core_bio_st {
  CRYPTO_REF_COUNT ref_cnt;
  BIO * bio;
};

c_fn static OSSL_CORE_BIO * core_bio_new(void) {
  OSSL_CORE_BIO * cb = CRYPTO_malloc((sizeof((*cb))), "crypto/bio/ossl_core_bio.c", 25);
  if (cb == ((void *)0) || !CRYPTO_NEW_REF(&cb->ref_cnt, 1)) {
    CRYPTO_free(cb, "crypto/bio/ossl_core_bio.c", 28);
    return ((void *)0);
  }
  return cb;
}

c_fn int ossl_core_bio_up_ref(OSSL_CORE_BIO * cb) {
  int ref = 0;
  return CRYPTO_UP_REF(&cb->ref_cnt, &ref);
}

c_fn int ossl_core_bio_free(OSSL_CORE_BIO * cb) {
  int ref = 0;
  int res = 1;
  if (cb != ((void *)0)) {
    CRYPTO_DOWN_REF(&cb->ref_cnt, &ref);
    if (ref <= 0) {
      res = BIO_free(cb->bio);
      CRYPTO_FREE_REF(&cb->ref_cnt);
      CRYPTO_free(cb, "crypto/bio/ossl_core_bio.c", 50);
    }
  }
  return res;
}

c_fn OSSL_CORE_BIO * ossl_core_bio_new_from_bio(BIO * bio) {
  OSSL_CORE_BIO * cb = core_bio_new();
  if (cb == ((void *)0) || !BIO_up_ref(bio)) {
    ossl_core_bio_free(cb);
    return ((void *)0);
  }
  cb->bio = bio;
  return cb;
}

c_fn static OSSL_CORE_BIO * core_bio_new_from_new_bio(BIO * bio) {
  OSSL_CORE_BIO * cb = ((void *)0);
  if (bio == ((void *)0))
    return ((void *)0);
  if ((cb = core_bio_new()) == ((void *)0)) {
    BIO_free(bio);
    return ((void *)0);
  }
  cb->bio = bio;
  return cb;
}

c_fn OSSL_CORE_BIO * ossl_core_bio_new_file(const char * filename, const char * mode) {
  return core_bio_new_from_new_bio(BIO_new_file(filename, mode));
}

c_fn OSSL_CORE_BIO * ossl_core_bio_new_mem_buf(const void * buf, int len) {
  return core_bio_new_from_new_bio(BIO_new_mem_buf(buf, len));
}

c_fn int ossl_core_bio_read_ex(OSSL_CORE_BIO * cb, void * data, size_t dlen, size_t * readbytes) {
  return BIO_read_ex(cb->bio, data, dlen, readbytes);
}

c_fn int ossl_core_bio_write_ex(OSSL_CORE_BIO * cb, const void * data, size_t dlen, size_t * written) {
  return BIO_write_ex(cb->bio, data, dlen, written);
}

c_fn int ossl_core_bio_gets(OSSL_CORE_BIO * cb, char * buf, int size) {
  return BIO_gets(cb->bio, buf, size);
}

c_fn int ossl_core_bio_puts(OSSL_CORE_BIO * cb, const char * buf) {
  return BIO_puts(cb->bio, buf);
}

c_fn long ossl_core_bio_ctrl(OSSL_CORE_BIO * cb, int cmd, long larg, void * parg) {
  return BIO_ctrl(cb->bio, cmd, larg, parg);
}

c_fn int ossl_core_bio_vprintf(OSSL_CORE_BIO * cb, const char * format, va_list args) {
  return BIO_vprintf(cb->bio, format, args);
}

c_tu_end sourceTU

end OpenSSL.CryptoBio.OsslCoreBio
