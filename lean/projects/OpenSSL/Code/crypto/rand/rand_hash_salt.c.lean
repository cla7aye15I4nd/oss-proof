import C99.DSL

set_option maxRecDepth 2000000
set_option maxHeartbeats 0

namespace OpenSSL.CryptoRand.RandHashSalt

open C99

c_tu_begin sourceTU "crypto/rand/rand_hash_salt.c"


c_typedef unsigned long size_t;

c_pp "extern void * memcpy(void *restrict, const void *restrict, size_t) __attribute__((nothrow, nonnull(1, 2)));"
c_proto extern void * memcpy(void * __dest, const void * __src, size_t __n);

c_pp "extern void * memset(void *, int, size_t) __attribute__((nothrow, nonnull(1)));"
c_proto extern void * memset(void * __s, int __c, size_t __n);

c_typedef unsigned int __uint32_t;

c_typedef unsigned long __uint64_t;

c_typedef __uint32_t uint32_t;

c_typedef __uint64_t uint64_t;

c_typedef unsigned long pthread_t;

c_fwd struct ossl_lib_ctx_st;

c_typedef struct ossl_lib_ctx_st OSSL_LIB_CTX;

c_proto void OPENSSL_cleanse(void * ptr, size_t len);

c_typedef pthread_t CRYPTO_THREAD_ID;

c_proto CRYPTO_THREAD_ID CRYPTO_THREAD_get_current_id(void);

c_proto void ERR_new(void);

c_proto void ERR_set_debug(const char * file, int line, const char * func);

c_proto void ERR_set_error(int lib, int reason, const char * fmt, ...);

c_proto int ERR_set_mark(void);

c_proto int ERR_pop_to_mark(void);

c_proto int ERR_clear_last_mark(void);

c_proto int RAND_bytes_ex(OSSL_LIB_CTX * ctx, unsigned char * buf, size_t num, unsigned int strength);

c_proto size_t ossl_rand_get_entropy(OSSL_LIB_CTX * ctx, unsigned char * * pout, int entropy, size_t min_len, size_t max_len);

c_proto void ossl_rand_cleanup_entropy(OSSL_LIB_CTX * ctx, unsigned char * buf, size_t len);

c_proto int ossl_rand_seed_source_strict(OSSL_LIB_CTX * ctx);

c_fwd struct siphash_st;

c_typedef struct siphash_st SIPHASH;

c_proto int SipHash_set_hash_size(SIPHASH * ctx, size_t hash_size);

c_proto int SipHash_Init(SIPHASH * ctx, const unsigned char * k, int crounds, int drounds);

c_proto void SipHash_Update(SIPHASH * ctx, const unsigned char * in, size_t inlen);

c_proto int SipHash_Final(SIPHASH * ctx, unsigned char * out, size_t outlen);

c_struct siphash_st {
  uint64_t total_inlen;
  uint64_t v0;
  uint64_t v1;
  uint64_t v2;
  uint64_t v3;
  unsigned int len;
  unsigned int hash_size;
  unsigned int crounds;
  unsigned int drounds;
  unsigned char leavings[8];
};

c_proto int openssl_get_fork_id(void);

c_proto uint32_t OPENSSL_rdtsc(void);

c_typedef struct {
  uint64_t t;
} OSSL_TIME;

c_proto OSSL_TIME ossl_time_now(void);

c_enum memory_order {
  memory_order_relaxed = 0,
  memory_order_consume = 1,
  memory_order_acquire = 2,
  memory_order_release = 3,
  memory_order_acq_rel = 4,
  memory_order_seq_cst = 5
};

c_struct c2lean_anon_1 {
  OSSL_TIME now;
  uint32_t tsc;
  unsigned int counter;
  int pid;
  CRYPTO_THREAD_ID tid;
  const void * stack;
  const void * data;
};

c_fn static int hash_salt_fallback(unsigned char * buf, size_t num) {
  static _Atomic(unsigned int) counter;
  static const unsigned char zero_key[16] = { 0 };
  struct c2lean_anon_1 salt;
  unsigned char block[16];
  size_t off;
  size_t n;
  uint64_t i;
  SIPHASH sip;
  int ret = 0;
  memset(&salt, 0, (sizeof((salt))));
  salt.now = ossl_time_now();
  salt.tsc = OPENSSL_rdtsc();
  salt.counter = __c11_atomic_fetch_add(((&counter)), (1), memory_order_relaxed);
  salt.pid = openssl_get_fork_id();
  salt.tid = CRYPTO_THREAD_get_current_id();
  salt.stack = &salt;
  salt.data = &zero_key;
  for (i = 0, off = 0; off < num; i++, off += n) {
    memset(&sip, 0, (sizeof((sip))));
    if (!SipHash_set_hash_size(&sip, 16) || !SipHash_Init(&sip, zero_key, 0, 0))
      goto err;
    SipHash_Update(&sip, (unsigned char *)&i, (sizeof((i))));
    SipHash_Update(&sip, (unsigned char *)&salt, (sizeof((salt))));
    if (!SipHash_Final(&sip, block, (sizeof((block)))))
      goto err;
    n = num - off < (sizeof((block))) ? num - off : (sizeof((block)));
    memcpy(buf + off, block, n);
  }
  ret = 1;
  err:
  OPENSSL_cleanse(block, (sizeof((block))));
  return ret;
}

c_fn int ossl_rand_hash_salt(OSSL_LIB_CTX * ctx, unsigned char * buf, size_t num) {
  unsigned char * seed = ((void *)0);
  size_t seed_len;
  int ok;
  if (num == 0)
    return 1;
  ERR_set_mark();
  if (RAND_bytes_ex(ctx, buf, num, 0) > 0)
    goto done;
  if (num <= (256 * 3 * (256 / 16)) && !ossl_rand_seed_source_strict(ctx)) {
    seed_len = ossl_rand_get_entropy(ctx, &seed, (int)(8 * num), num, num);
    ok = seed_len == num;
    if (ok)
      memcpy(buf, seed, num);
    ossl_rand_cleanup_entropy(ctx, seed, seed_len);
    if (ok)
      goto done;
  }
  if (hash_salt_fallback(buf, num))
    goto done;
  ERR_clear_last_mark();
  (ERR_new(), ERR_set_debug("crypto/rand/rand_hash_salt.c", 133, __func__), ERR_set_error)((36), (110), ((void *)0));
  return 0;
  done:
  ERR_pop_to_mark();
  return 1;
}

c_tu_end sourceTU

end OpenSSL.CryptoRand.RandHashSalt
