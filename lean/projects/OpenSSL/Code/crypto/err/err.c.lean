import C99.DSL

set_option maxRecDepth 2000000
set_option maxHeartbeats 0

namespace OpenSSL.CryptoErr.Err

open C99

c_tu_begin sourceTU "crypto/err/err.c"

c_include "stdarg.h"


c_typedef unsigned long size_t;

c_fwd struct __va_list_tag;

c_typedef unsigned long __uint64_t;

c_pp "extern int snprintf(char *restrict, size_t, const char *restrict, ...) __attribute__((nothrow));"
c_proto extern int snprintf(char * __s, size_t __maxlen, const char * __format, ...);

c_pp "extern unsigned long strlen(const char *) __attribute__((nothrow, pure, nonnull(1)));"
c_proto extern unsigned long strlen(const char * __s);

c_typedef __uint64_t uint64_t;

c_typedef int pthread_once_t;

c_fwd struct err_state_st;

c_typedef struct err_state_st ERR_STATE;

c_fwd struct ossl_init_settings_st;

c_typedef struct ossl_init_settings_st OPENSSL_INIT_SETTINGS;

c_fwd struct ossl_lib_ctx_st;

c_typedef struct ossl_lib_ctx_st OSSL_LIB_CTX;

c_typedef void (*OSSL_thread_stop_handler_fn)(void *);

c_typedef void CRYPTO_RWLOCK;

c_proto CRYPTO_RWLOCK * CRYPTO_THREAD_lock_new(void);

c_proto int CRYPTO_THREAD_read_lock(CRYPTO_RWLOCK * lock);

c_proto int CRYPTO_THREAD_write_lock(CRYPTO_RWLOCK * lock);

c_proto int CRYPTO_THREAD_unlock(CRYPTO_RWLOCK * lock);

c_proto void CRYPTO_THREAD_lock_free(CRYPTO_RWLOCK * lock);

c_proto size_t OPENSSL_strlcat(char * dst, const char * src, size_t siz);

c_pp "void * CRYPTO_malloc(size_t, const char *, int) __attribute__((malloc));"
c_proto void * CRYPTO_malloc(size_t num, const char * file, int line);

c_proto void CRYPTO_free(void * ptr, const char * file, int line);

c_proto void * CRYPTO_realloc(void * addr, size_t num, const char * file, int line);

c_proto int OPENSSL_init_crypto(uint64_t opts, const OPENSSL_INIT_SETTINGS * settings);

c_typedef pthread_once_t CRYPTO_ONCE;

c_proto int CRYPTO_THREAD_run_once(CRYPTO_ONCE * once, void (*init)(void));

c_typedef int (*OPENSSL_LH_COMPFUNC)(const void *, const void *);

c_typedef int (*OPENSSL_LH_COMPFUNCTHUNK)(const void *, const void *, OPENSSL_LH_COMPFUNC);

c_typedef unsigned long (*OPENSSL_LH_HASHFUNC)(const void *);

c_typedef unsigned long (*OPENSSL_LH_HASHFUNCTHUNK)(const void *, OPENSSL_LH_HASHFUNC);

c_typedef void (*OPENSSL_LH_DOALL_FUNC)(void *);

c_typedef void (*OPENSSL_LH_DOALL_FUNC_THUNK)(void *, OPENSSL_LH_DOALL_FUNC);

c_typedef void (*OPENSSL_LH_DOALL_FUNCARG)(void *, void *);

c_typedef void (*OPENSSL_LH_DOALL_FUNCARG_THUNK)(void *, void *, OPENSSL_LH_DOALL_FUNCARG);

c_fwd struct lhash_st;

c_typedef struct lhash_st OPENSSL_LHASH;

c_proto OPENSSL_LHASH * OPENSSL_LH_new(OPENSSL_LH_HASHFUNC h, OPENSSL_LH_COMPFUNC c);

c_proto OPENSSL_LHASH * OPENSSL_LH_set_thunks(OPENSSL_LHASH * lh, OPENSSL_LH_HASHFUNCTHUNK hw, OPENSSL_LH_COMPFUNCTHUNK cw, OPENSSL_LH_DOALL_FUNC_THUNK daw, OPENSSL_LH_DOALL_FUNCARG_THUNK daaw);

c_proto void OPENSSL_LH_free(OPENSSL_LHASH * lh);

c_proto void * OPENSSL_LH_insert(OPENSSL_LHASH * lh, void * data);

c_proto void * OPENSSL_LH_delete(OPENSSL_LHASH * lh, const void * data);

c_proto void * OPENSSL_LH_retrieve(OPENSSL_LHASH * lh, const void * data);

c_pp "extern int * __errno_location(void) __attribute__((nothrow, const));"
c_proto extern int * __errno_location(void);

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

c_struct ERR_string_data_st {
  unsigned long error;
  const char * string;
};

c_typedef struct ERR_string_data_st ERR_STRING_DATA;

c_fwd union lh_ERR_STRING_DATA_dummy;

c_union lh_ERR_STRING_DATA_dummy {
  void * d1;
  unsigned long d2;
  int d3;
};

c_struct lhash_st_ERR_STRING_DATA {
  union lh_ERR_STRING_DATA_dummy dummy;
};

c_typedef int (*lh_ERR_STRING_DATA_compfunc)(const ERR_STRING_DATA *, const ERR_STRING_DATA *);

c_typedef unsigned long (*lh_ERR_STRING_DATA_hashfunc)(const ERR_STRING_DATA *);

c_fn static inline unsigned long lh_ERR_STRING_DATA_hash_thunk(const void * data, OPENSSL_LH_HASHFUNC hfn) {
  unsigned long (*hfn_conv)(const ERR_STRING_DATA *) = (unsigned long (*)(const ERR_STRING_DATA *))hfn;
  return hfn_conv((const ERR_STRING_DATA *)data);
}

c_fn static inline int lh_ERR_STRING_DATA_comp_thunk(const void * da, const void * db, OPENSSL_LH_COMPFUNC cfn) {
  int (*cfn_conv)(const ERR_STRING_DATA *, const ERR_STRING_DATA *) = (int (*)(const ERR_STRING_DATA *, const ERR_STRING_DATA *))cfn;
  return cfn_conv((const ERR_STRING_DATA *)da, (const ERR_STRING_DATA *)db);
}

c_fn static inline void lh_ERR_STRING_DATA_doall_thunk(void * node, OPENSSL_LH_DOALL_FUNC doall) {
  void (*doall_conv)(ERR_STRING_DATA *) = (void (*)(ERR_STRING_DATA *))doall;
  doall_conv((ERR_STRING_DATA *)node);
}

c_fn static inline void lh_ERR_STRING_DATA_doall_arg_thunk(void * node, void * arg, OPENSSL_LH_DOALL_FUNCARG doall) {
  void (*doall_conv)(ERR_STRING_DATA *, void *) = (void (*)(ERR_STRING_DATA *, void *))doall;
  doall_conv((ERR_STRING_DATA *)node, arg);
}

c_pp "__attribute__((unused))"
c_fn static inline ERR_STRING_DATA * ossl_check_ERR_STRING_DATA_lh_plain_type(ERR_STRING_DATA * ptr) {
  return ptr;
}

c_pp "__attribute__((unused))"
c_fn static inline const ERR_STRING_DATA * ossl_check_const_ERR_STRING_DATA_lh_plain_type(const ERR_STRING_DATA * ptr) {
  return ptr;
}

c_pp "__attribute__((unused))"
c_fn static inline OPENSSL_LHASH * ossl_check_ERR_STRING_DATA_lh_type(struct lhash_st_ERR_STRING_DATA * lh) {
  return (OPENSSL_LHASH *)lh;
}

c_pp "__attribute__((unused))"
c_fn static inline OPENSSL_LH_COMPFUNC ossl_check_ERR_STRING_DATA_lh_compfunc_type(lh_ERR_STRING_DATA_compfunc cmp) {
  return (OPENSSL_LH_COMPFUNC)cmp;
}

c_pp "__attribute__((unused))"
c_fn static inline OPENSSL_LH_HASHFUNC ossl_check_ERR_STRING_DATA_lh_hashfunc_type(lh_ERR_STRING_DATA_hashfunc hfn) {
  return (OPENSSL_LH_HASHFUNC)hfn;
}

c_proto void ERR_error_string_n(unsigned long e, char * buf, size_t len);

c_proto const char * ERR_lib_error_string(unsigned long e);

c_proto const char * ERR_reason_error_string(unsigned long e);

c_proto void ERR_add_error_vdata(int num, va_list args);

c_proto ERR_STATE * OSSL_ERR_STATE_new(void);

c_proto void OSSL_ERR_STATE_free(ERR_STATE * es);

c_proto int openssl_strerror_r(int errnum, char * buf, size_t buflen);

c_proto int ossl_init_thread_start(const void * index, void * arg, OSSL_thread_stop_handler_fn handfn);

c_proto int ossl_err_load_ERR_strings(void);

c_typedef enum { CRYPTO_THREAD_LOCAL_RCU_KEY = 0, CRYPTO_THREAD_LOCAL_DRBG_PRIV_KEY, CRYPTO_THREAD_LOCAL_DRBG_PUB_KEY, CRYPTO_THREAD_LOCAL_ERR_KEY, CRYPTO_THREAD_LOCAL_ASYNC_CTX_KEY, CRYPTO_THREAD_LOCAL_ASYNC_POOL_KEY, CRYPTO_THREAD_LOCAL_TEVENT_KEY, CRYPTO_THREAD_LOCAL_TANDEM_ID_KEY, CRYPTO_THREAD_LOCAL_FIPS_DEFERRED_KEY, CRYPTO_THREAD_LOCAL_RAND_SEED_KEY, CRYPTO_THREAD_LOCAL_KEY_MAX } CRYPTO_THREAD_LOCAL_KEY_ID;

c_proto void * CRYPTO_THREAD_get_local_ex(CRYPTO_THREAD_LOCAL_KEY_ID id, OSSL_LIB_CTX * ctx);

c_proto int CRYPTO_THREAD_set_local_ex(CRYPTO_THREAD_LOCAL_KEY_ID id, OSSL_LIB_CTX * ctx, void * data);

c_proto static inline unsigned int constant_time_msb(unsigned int a);

c_proto static inline unsigned int constant_time_is_zero(unsigned int a);

c_proto static inline unsigned int constant_time_eq(unsigned int a, unsigned int b);

c_proto static inline unsigned int constant_time_eq_int(int a, int b);

c_proto static inline unsigned int constant_time_select(unsigned int mask, unsigned int a, unsigned int b);

c_proto static inline int constant_time_select_int(unsigned int mask, int a, int b);

c_fn static inline unsigned int constant_time_msb(unsigned int a) {
  return 0 - (a >> ((sizeof((a))) * 8 - 1));
}

c_fn static inline unsigned int constant_time_is_zero(unsigned int a) {
  return constant_time_msb(~a & (a - 1));
}

c_fn static inline unsigned int constant_time_eq(unsigned int a, unsigned int b) {
  return constant_time_is_zero(a ^ b);
}

c_fn static inline unsigned int constant_time_eq_int(int a, int b) {
  return constant_time_eq((unsigned int)(a), (unsigned int)(b));
}

c_fn static inline unsigned int value_barrier(unsigned int a) {
  unsigned int r;
  __asm__("" : "=r"(r) : "0"(a));
  return r;
}

c_fn static inline unsigned int constant_time_select(unsigned int mask, unsigned int a, unsigned int b) {
  return (value_barrier(mask) & a) | (value_barrier(~mask) & b);
}

c_fn static inline int constant_time_select_int(unsigned int mask, int a, int b) {
  return (int)constant_time_select(mask, (unsigned int)(a), (unsigned int)(b));
}

c_struct err_state_st {
  int err_flags[16];
  int err_marks[16];
  unsigned long err_buffer[16];
  char * err_data[16];
  size_t err_data_size[16];
  int err_data_flags[16];
  char * err_file[16];
  int err_line[16];
  char * err_func[16];
  int top;
  int bottom;
};

c_fn static inline void err_clear_data(ERR_STATE * es, size_t i, int deall) {
  if (es->err_data_flags[i] & 1) {
    if (deall) {
      CRYPTO_free(es->err_data[i], "crypto/err/err_local.h", 45);
      es->err_data[i] = ((void *)0);
      es->err_data_size[i] = 0;
      es->err_data_flags[i] = 0;
    } else
      if (es->err_data[i] != ((void *)0)) {
        es->err_data[i][0] = '\x00';
        es->err_data_flags[i] = 1;
      }
  } else {
    es->err_data[i] = ((void *)0);
    es->err_data_size[i] = 0;
    es->err_data_flags[i] = 0;
  }
}

c_fn static inline void err_set_data(ERR_STATE * es, size_t i, void * data, size_t datasz, int flags) {
  if ((es->err_data_flags[i] & 1) != 0)
    CRYPTO_free(es->err_data[i], "crypto/err/err_local.h", 99);
  es->err_data[i] = data;
  es->err_data_size[i] = datasz;
  es->err_data_flags[i] = flags;
}

c_fn static inline void err_clear(ERR_STATE * es, size_t i, int deall) {
  err_clear_data(es, i, (deall));
  es->err_marks[i] = 0;
  es->err_flags[i] = 0;
  es->err_buffer[i] = 0;
  es->err_line[i] = -1;
  CRYPTO_free(es->err_file[i], "crypto/err/err_local.h", 112);
  es->err_file[i] = ((void *)0);
  CRYPTO_free(es->err_func[i], "crypto/err/err_local.h", 114);
  es->err_func[i] = ((void *)0);
}

c_proto ERR_STATE * ossl_err_get_state_int(int save_sys_error);

c_proto void ossl_err_string_int(unsigned long e, const char * func, char * buf, size_t len);

c_proto static int err_load_strings(const ERR_STRING_DATA * str);

c_global static const ERR_STRING_DATA ERR_str_libraries[44] = {
  { ((((unsigned long)(1) & 255) << 23L) | (((unsigned long)(0) & 8388607))), "unknown library" }, { ((((unsigned long)(2) & 255) << 23L) | (((unsigned long)(0) & 8388607))), "system library" }, { ((((unsigned long)(3) & 255) << 23L) | (((unsigned long)(0) & 8388607))), "bignum routines" }, { ((((unsigned long)(4) & 255) << 23L) | (((unsigned long)(0) & 8388607))), "rsa routines" }, { ((((unsigned long)(5) & 255) << 23L) | (((unsigned long)(0) & 8388607))), "Diffie-Hellman routines" }, { ((((unsigned long)(6) & 255) << 23L) | (((unsigned long)(0) & 8388607))), "digital envelope routines" }, { ((((unsigned long)(7) & 255) << 23L) | (((unsigned long)(0) & 8388607))), "memory buffer routines" }, { ((((unsigned long)(8) & 255) << 23L) | (((unsigned long)(0) & 8388607))), "object identifier routines" },
  { ((((unsigned long)(9) & 255) << 23L) | (((unsigned long)(0) & 8388607))), "PEM routines" }, { ((((unsigned long)(10) & 255) << 23L) | (((unsigned long)(0) & 8388607))), "dsa routines" }, { ((((unsigned long)(11) & 255) << 23L) | (((unsigned long)(0) & 8388607))), "x509 certificate routines" }, { ((((unsigned long)(13) & 255) << 23L) | (((unsigned long)(0) & 8388607))), "asn1 encoding routines" }, { ((((unsigned long)(14) & 255) << 23L) | (((unsigned long)(0) & 8388607))), "configuration file routines" }, { ((((unsigned long)(15) & 255) << 23L) | (((unsigned long)(0) & 8388607))), "common libcrypto routines" }, { ((((unsigned long)(16) & 255) << 23L) | (((unsigned long)(0) & 8388607))), "elliptic curve routines" }, { ((((unsigned long)(42) & 255) << 23L) | (((unsigned long)(0) & 8388607))), "ECDSA routines" },
  { ((((unsigned long)(43) & 255) << 23L) | (((unsigned long)(0) & 8388607))), "ECDH routines" }, { ((((unsigned long)(20) & 255) << 23L) | (((unsigned long)(0) & 8388607))), "SSL routines" }, { ((((unsigned long)(32) & 255) << 23L) | (((unsigned long)(0) & 8388607))), "BIO routines" }, { ((((unsigned long)(33) & 255) << 23L) | (((unsigned long)(0) & 8388607))), "PKCS7 routines" }, { ((((unsigned long)(34) & 255) << 23L) | (((unsigned long)(0) & 8388607))), "X509 V3 routines" }, { ((((unsigned long)(35) & 255) << 23L) | (((unsigned long)(0) & 8388607))), "PKCS12 routines" }, { ((((unsigned long)(36) & 255) << 23L) | (((unsigned long)(0) & 8388607))), "random number generator" }, { ((((unsigned long)(37) & 255) << 23L) | (((unsigned long)(0) & 8388607))), "DSO support routines" },
  { ((((unsigned long)(47) & 255) << 23L) | (((unsigned long)(0) & 8388607))), "time stamp routines" }, { ((((unsigned long)(38) & 255) << 23L) | (((unsigned long)(0) & 8388607))), "engine routines" }, { ((((unsigned long)(39) & 255) << 23L) | (((unsigned long)(0) & 8388607))), "OCSP routines" }, { ((((unsigned long)(40) & 255) << 23L) | (((unsigned long)(0) & 8388607))), "UI routines" }, { ((((unsigned long)(45) & 255) << 23L) | (((unsigned long)(0) & 8388607))), "FIPS routines" }, { ((((unsigned long)(46) & 255) << 23L) | (((unsigned long)(0) & 8388607))), "CMS routines" }, { ((((unsigned long)(56) & 255) << 23L) | (((unsigned long)(0) & 8388607))), "CRMF routines" }, { ((((unsigned long)(58) & 255) << 23L) | (((unsigned long)(0) & 8388607))), "CMP routines" },
  { ((((unsigned long)(48) & 255) << 23L) | (((unsigned long)(0) & 8388607))), "HMAC routines" }, { ((((unsigned long)(50) & 255) << 23L) | (((unsigned long)(0) & 8388607))), "CT routines" }, { ((((unsigned long)(51) & 255) << 23L) | (((unsigned long)(0) & 8388607))), "ASYNC routines" }, { ((((unsigned long)(52) & 255) << 23L) | (((unsigned long)(0) & 8388607))), "KDF routines" }, { ((((unsigned long)(44) & 255) << 23L) | (((unsigned long)(0) & 8388607))), "STORE routines" }, { ((((unsigned long)(53) & 255) << 23L) | (((unsigned long)(0) & 8388607))), "SM2 routines" }, { ((((unsigned long)(54) & 255) << 23L) | (((unsigned long)(0) & 8388607))), "ESS routines" }, { ((((unsigned long)(57) & 255) << 23L) | (((unsigned long)(0) & 8388607))), "Provider routines" },
  { ((((unsigned long)(59) & 255) << 23L) | (((unsigned long)(0) & 8388607))), "ENCODER routines" }, { ((((unsigned long)(60) & 255) << 23L) | (((unsigned long)(0) & 8388607))), "DECODER routines" }, { ((((unsigned long)(61) & 255) << 23L) | (((unsigned long)(0) & 8388607))), "HTTP routines" }, { 0, ((void *)0) }
};

c_global static const ERR_STRING_DATA ERR_str_reasons[40] = {
  { (2 | (2 << 18L)), "system lib" }, { (3 | (2 << 18L)), "BN lib" }, { (4 | (2 << 18L)), "RSA lib" }, { (5 | (2 << 18L)), "DH lib" }, { (6 | (2 << 18L)), "EVP lib" }, { (7 | (2 << 18L)), "BUF lib" }, { (8 | (2 << 18L)), "OBJ lib" }, { (9 | (2 << 18L)), "PEM lib" },
  { (10 | (2 << 18L)), "DSA lib" }, { (11 | (2 << 18L)), "X509 lib" }, { (13 | (2 << 18L)), "ASN1 lib" }, { (15 | (2 << 18L)), "CRYPTO lib" }, { (16 | (2 << 18L)), "EC lib" }, { (32 | (2 << 18L)), "BIO lib" }, { (33 | (2 << 18L)), "PKCS7 lib" }, { (34 | (2 << 18L)), "X509V3 lib" },
  { (38 | (2 << 18L)), "ENGINE lib" }, { (40 | (2 << 18L)), "UI lib" }, { (42 | (2 << 18L)), "ECDSA lib" }, { (44 | (2 << 18L)), "OSSL_STORE lib" }, { (60 | (2 << 18L)), "OSSL_DECODER lib" }, { ((1 << 18L) | (2 << 18L)), "fatal" }, { (256 | ((1 << 18L) | (2 << 18L))), "malloc failure" }, { (257 | ((1 << 18L) | (2 << 18L))), "called a function you should not call" },
  { (258 | ((1 << 18L) | (2 << 18L))), "passed a null parameter" }, { (259 | ((1 << 18L) | (2 << 18L))), "internal error" }, { (260 | ((1 << 18L) | (2 << 18L))), "called a function that was disabled at compile-time" }, { (261 | ((1 << 18L) | (2 << 18L))), "init fail" }, { (262 | (2 << 18L)), "passed invalid argument" }, { (263 | ((1 << 18L) | (2 << 18L))), "operation fail" }, { (264 | ((1 << 18L) | (2 << 18L))), "invalid provider functions" }, { (265 | (2 << 18L)), "interrupted or cancelled" },
  { (266 | (2 << 18L)), "nested asn1 error" }, { (267 | (2 << 18L)), "missing asn1 eos" }, { (268 | (2 << 18L)), "unsupported" }, { (269 | (2 << 18L)), "fetch failed" }, { (270 | (2 << 18L)), "invalid property definition" }, { (271 | ((1 << 18L) | (2 << 18L))), "unable to get read lock" }, { (272 | ((1 << 18L) | (2 << 18L))), "unable to get write lock" }, { 0, ((void *)0) }
};

c_global static CRYPTO_ONCE err_string_init = 0;

c_global static CRYPTO_RWLOCK * err_string_lock = ((void *)0);

c_proto static ERR_STRING_DATA * int_err_get_item(const ERR_STRING_DATA * arg0);

c_global static struct lhash_st_ERR_STRING_DATA * int_error_hash = ((void *)0);

c_global static int int_err_library_number = 128;

c_enum ERR_GET_ACTION_e { EV_POP, EV_PEEK, EV_PEEK_LAST };

c_typedef enum ERR_GET_ACTION_e ERR_GET_ACTION;

c_proto static unsigned long get_error_values(ERR_GET_ACTION g, const char * * file, int * line, const char * * func, const char * * data, int * flags);

c_fn static unsigned long err_string_data_hash(const ERR_STRING_DATA * a) {
  unsigned long ret;
  unsigned long l;
  l = a->error;
  ret = l ^ ERR_GET_LIB(l);
  return (ret ^ ret % 19 * 13);
}

c_fn static int err_string_data_cmp(const ERR_STRING_DATA * a, const ERR_STRING_DATA * b) {
  if (a->error == b->error)
    return 0;
  return a->error > b->error ? 1 : -1;
}

c_fn static ERR_STRING_DATA * int_err_get_item(const ERR_STRING_DATA * d) {
  ERR_STRING_DATA * p = ((void *)0);
  if (!CRYPTO_THREAD_read_lock(err_string_lock))
    return ((void *)0);
  p = ((ERR_STRING_DATA *)OPENSSL_LH_retrieve(ossl_check_ERR_STRING_DATA_lh_type(int_error_hash), ossl_check_const_ERR_STRING_DATA_lh_plain_type(d)));
  CRYPTO_THREAD_unlock(err_string_lock);
  return p;
}

c_fn void OSSL_ERR_STATE_free(ERR_STATE * state) {
  int i;
  if (state == ((void *)0))
    return;
  for (i = 0; i < 16; i++) {
    err_clear(state, i, 1);
  }
  CRYPTO_free(state, "crypto/err/err.c", 204);
}

c_proto static int do_err_strings_init(void);

c_global static int do_err_strings_init_ossl_ret_ = 0;

c_fn static void do_err_strings_init_ossl_(void) {
  do_err_strings_init_ossl_ret_ = do_err_strings_init();
}

c_fn static int do_err_strings_init(void) {
  if (!OPENSSL_init_crypto(262144L, ((void *)0)))
    return 0;
  err_string_lock = CRYPTO_THREAD_lock_new();
  if (err_string_lock == ((void *)0))
    return 0;
  int_error_hash = ((struct lhash_st_ERR_STRING_DATA *)OPENSSL_LH_set_thunks(OPENSSL_LH_new(ossl_check_ERR_STRING_DATA_lh_hashfunc_type(err_string_data_hash), ossl_check_ERR_STRING_DATA_lh_compfunc_type(err_string_data_cmp)), lh_ERR_STRING_DATA_hash_thunk, lh_ERR_STRING_DATA_comp_thunk, lh_ERR_STRING_DATA_doall_thunk, lh_ERR_STRING_DATA_doall_arg_thunk));
  if (int_error_hash == ((void *)0)) {
    CRYPTO_THREAD_lock_free(err_string_lock);
    err_string_lock = ((void *)0);
    return 0;
  }
  return 1;
}

c_fn void err_cleanup(void) {
  CRYPTO_THREAD_lock_free(err_string_lock);
  err_string_lock = ((void *)0);
  OPENSSL_LH_free(ossl_check_ERR_STRING_DATA_lh_type(int_error_hash));
  int_error_hash = ((void *)0);
}

c_fn static void err_patch(int lib, ERR_STRING_DATA * str) {
  unsigned long plib = ((((unsigned long)(lib) & 255) << 23L) | (((unsigned long)(0) & 8388607)));
  for (; str->error != 0; str++)
    str->error |= plib;
}

c_fn static int err_load_strings(const ERR_STRING_DATA * str) {
  if (!CRYPTO_THREAD_write_lock(err_string_lock))
    return 0;
  for (; str->error; str++)
    (void)((ERR_STRING_DATA *)OPENSSL_LH_insert(ossl_check_ERR_STRING_DATA_lh_type(int_error_hash), ossl_check_ERR_STRING_DATA_lh_plain_type((ERR_STRING_DATA *)str)));
  CRYPTO_THREAD_unlock(err_string_lock);
  return 1;
}

c_fn int ossl_err_load_ERR_strings(void) {
  if (!(CRYPTO_THREAD_run_once(&err_string_init, do_err_strings_init_ossl_) ? do_err_strings_init_ossl_ret_ : 0))
    return 0;
  err_load_strings(ERR_str_libraries);
  err_load_strings(ERR_str_reasons);
  return 1;
}

c_fn int ERR_load_strings(int lib, ERR_STRING_DATA * str) {
  if (ossl_err_load_ERR_strings() == 0)
    return 0;
  err_patch(lib, str);
  err_load_strings(str);
  return 1;
}

c_fn int ERR_load_strings_const(const ERR_STRING_DATA * str) {
  if (ossl_err_load_ERR_strings() == 0)
    return 0;
  err_load_strings(str);
  return 1;
}

c_fn int ERR_unload_strings(int lib, ERR_STRING_DATA * str) {
  if (!(CRYPTO_THREAD_run_once(&err_string_init, do_err_strings_init_ossl_) ? do_err_strings_init_ossl_ret_ : 0))
    return 0;
  if (err_string_lock == ((void *)0))
    return 1;
  if (!CRYPTO_THREAD_write_lock(err_string_lock))
    return 0;
  for (; str->error; str++)
    (void)((ERR_STRING_DATA *)OPENSSL_LH_delete(ossl_check_ERR_STRING_DATA_lh_type(int_error_hash), ossl_check_const_ERR_STRING_DATA_lh_plain_type(str)));
  CRYPTO_THREAD_unlock(err_string_lock);
  return 1;
}

c_fn void err_free_strings_int(void) {
}

c_fn void ERR_clear_error(void) {
  int i;
  ERR_STATE * es;
  es = ossl_err_get_state_int(0);
  if (es == ((void *)0))
    return;
  for (i = 0; i < 16; i++) {
    err_clear(es, i, 0);
  }
  es->top = es->bottom = 0;
}

c_fn unsigned long ERR_get_error(void) {
  return get_error_values(EV_POP, ((void *)0), ((void *)0), ((void *)0), ((void *)0), ((void *)0));
}

c_fn unsigned long ERR_get_error_all(const char * * file, int * line, const char * * func, const char * * data, int * flags) {
  return get_error_values(EV_POP, file, line, func, data, flags);
}

c_fn unsigned long ERR_get_error_line(const char * * file, int * line) {
  return get_error_values(EV_POP, file, line, ((void *)0), ((void *)0), ((void *)0));
}

c_fn unsigned long ERR_get_error_line_data(const char * * file, int * line, const char * * data, int * flags) {
  return get_error_values(EV_POP, file, line, ((void *)0), data, flags);
}

c_fn unsigned long ERR_peek_error(void) {
  return get_error_values(EV_PEEK, ((void *)0), ((void *)0), ((void *)0), ((void *)0), ((void *)0));
}

c_fn unsigned long ERR_peek_error_line(const char * * file, int * line) {
  return get_error_values(EV_PEEK, file, line, ((void *)0), ((void *)0), ((void *)0));
}

c_fn unsigned long ERR_peek_error_func(const char * * func) {
  return get_error_values(EV_PEEK, ((void *)0), ((void *)0), func, ((void *)0), ((void *)0));
}

c_fn unsigned long ERR_peek_error_data(const char * * data, int * flags) {
  return get_error_values(EV_PEEK, ((void *)0), ((void *)0), ((void *)0), data, flags);
}

c_fn unsigned long ERR_peek_error_all(const char * * file, int * line, const char * * func, const char * * data, int * flags) {
  return get_error_values(EV_PEEK, file, line, func, data, flags);
}

c_fn unsigned long ERR_peek_error_line_data(const char * * file, int * line, const char * * data, int * flags) {
  return get_error_values(EV_PEEK, file, line, ((void *)0), data, flags);
}

c_fn unsigned long ERR_peek_last_error(void) {
  return get_error_values(EV_PEEK_LAST, ((void *)0), ((void *)0), ((void *)0), ((void *)0), ((void *)0));
}

c_fn unsigned long ERR_peek_last_error_line(const char * * file, int * line) {
  return get_error_values(EV_PEEK_LAST, file, line, ((void *)0), ((void *)0), ((void *)0));
}

c_fn unsigned long ERR_peek_last_error_func(const char * * func) {
  return get_error_values(EV_PEEK_LAST, ((void *)0), ((void *)0), func, ((void *)0), ((void *)0));
}

c_fn unsigned long ERR_peek_last_error_data(const char * * data, int * flags) {
  return get_error_values(EV_PEEK_LAST, ((void *)0), ((void *)0), ((void *)0), data, flags);
}

c_fn unsigned long ERR_peek_last_error_all(const char * * file, int * line, const char * * func, const char * * data, int * flags) {
  return get_error_values(EV_PEEK_LAST, file, line, func, data, flags);
}

c_fn unsigned long ERR_peek_last_error_line_data(const char * * file, int * line, const char * * data, int * flags) {
  return get_error_values(EV_PEEK_LAST, file, line, ((void *)0), data, flags);
}

c_fn static unsigned long get_error_values(ERR_GET_ACTION g, const char * * file, int * line, const char * * func, const char * * data, int * flags) {
  int i = 0;
  ERR_STATE * es;
  unsigned long ret;
  es = ossl_err_get_state_int(1);
  if (es == ((void *)0))
    return 0;
  while (es->bottom != es->top) {
    if (es->err_flags[es->top] & 2) {
      err_clear(es, es->top, 0);
      es->top = es->top > 0 ? es->top - 1 : 16 - 1;
      continue;
    }
    i = (es->bottom + 1) % 16;
    if (es->err_flags[i] & 2) {
      es->bottom = i;
      err_clear(es, es->bottom, 0);
      continue;
    }
    break;
  }
  if (es->bottom == es->top)
    return 0;
  if (g == EV_PEEK_LAST)
    i = es->top;
  else
    i = (es->bottom + 1) % 16;
  ret = es->err_buffer[i];
  if (g == EV_POP) {
    es->bottom = i;
    es->err_buffer[i] = 0;
  }
  if (file != ((void *)0)) {
    *file = es->err_file[i];
    if (*file == ((void *)0))
      *file = "";
  }
  if (line != ((void *)0))
    *line = es->err_line[i];
  if (func != ((void *)0)) {
    *func = es->err_func[i];
    if (*func == ((void *)0))
      *func = "";
  }
  if (flags != ((void *)0))
    *flags = es->err_data_flags[i];
  if (data == ((void *)0)) {
    if (g == EV_POP) {
      err_clear_data(es, i, 0);
    }
  } else {
    *data = es->err_data[i];
    if (*data == ((void *)0)) {
      *data = "";
      if (flags != ((void *)0))
        *flags = 0;
    }
  }
  return ret;
}

c_fn void ossl_err_string_int(unsigned long e, const char * func, char * buf, size_t len) {
  char lsbuf[64];
  char rsbuf[256];
  const char * ls;
  const char * rs = ((void *)0);
  unsigned long l;
  unsigned long r;
  int n;
  if (len == 0)
    return;
  l = ERR_GET_LIB(e);
  ls = ERR_lib_error_string(e);
  if (ls == ((void *)0)) {
    snprintf(lsbuf, (sizeof((lsbuf))), "lib(%lu)", l);
    ls = lsbuf;
  }
  r = ERR_GET_REASON(e);
  if ((((e) & ((unsigned int)2147483647 + 1)) != 0)) {
    if (openssl_strerror_r(r, rsbuf, (sizeof((rsbuf)))))
      rs = rsbuf;
  } else {
    rs = ERR_reason_error_string(e);
  }
  if (rs == ((void *)0)) {
    snprintf(rsbuf, (sizeof((rsbuf))), "reason(%lu)", r & ~(31 << 18L));
    rs = rsbuf;
  }
  n = snprintf(buf, len, "error:%08lX:%s:%s:%s", e, ls, func, rs);
  if (n < 0 || (size_t)n >= len)
    snprintf(buf, len, "err:%lx:%lx:%lx:%lx", e, l, 0L, r);
}

c_fn void ERR_error_string_n(unsigned long e, char * buf, size_t len) {
  ossl_err_string_int(e, "", buf, len);
}

c_fn char * ERR_error_string(unsigned long e, char * ret) {
  static char buf[256];
  if (ret == ((void *)0))
    ret = buf;
  ERR_error_string_n(e, ret, (int)(sizeof((buf))));
  return ret;
}

c_fn const char * ERR_lib_error_string(unsigned long e) {
  ERR_STRING_DATA d;
  ERR_STRING_DATA * p;
  unsigned long l;
  if (!(CRYPTO_THREAD_run_once(&err_string_init, do_err_strings_init_ossl_) ? do_err_strings_init_ossl_ret_ : 0)) {
    return ((void *)0);
  }
  l = ERR_GET_LIB(e);
  d.error = ((((unsigned long)(l) & 255) << 23L) | (((unsigned long)(0) & 8388607)));
  p = int_err_get_item(&d);
  return ((p == ((void *)0)) ? ((void *)0) : p->string);
}

c_fn const char * ERR_func_error_string(unsigned long e) {
  return ((void *)0);
}

c_fn const char * ERR_reason_error_string(unsigned long e) {
  ERR_STRING_DATA d;
  ERR_STRING_DATA * p = ((void *)0);
  unsigned long l;
  unsigned long r;
  if (!(CRYPTO_THREAD_run_once(&err_string_init, do_err_strings_init_ossl_) ? do_err_strings_init_ossl_ret_ : 0)) {
    return ((void *)0);
  }
  if ((((e) & ((unsigned int)2147483647 + 1)) != 0))
    return ((void *)0);
  l = ERR_GET_LIB(e);
  r = ERR_GET_REASON(e);
  d.error = ((((unsigned long)(l) & 255) << 23L) | (((unsigned long)(r) & 8388607)));
  p = int_err_get_item(&d);
  if (p == ((void *)0)) {
    d.error = ((((unsigned long)(0) & 255) << 23L) | (((unsigned long)(r) & 8388607)));
    p = int_err_get_item(&d);
  }
  return ((p == ((void *)0)) ? ((void *)0) : p->string);
}

c_fn static void err_delete_thread_state(void * unused) {
  ERR_STATE * state = CRYPTO_THREAD_get_local_ex(CRYPTO_THREAD_LOCAL_ERR_KEY, (void *)1);
  if (state == ((void *)0))
    return;
  CRYPTO_THREAD_set_local_ex(CRYPTO_THREAD_LOCAL_ERR_KEY, (void *)1, ((void *)0));
  OSSL_ERR_STATE_free(state);
}

c_fn ERR_STATE * ossl_err_get_state_int(int save_sys_error) {
  ERR_STATE * state;
  int saveerrno = 0;
  if (save_sys_error)
    saveerrno = (*__errno_location());
  if (!OPENSSL_init_crypto(262144L, ((void *)0)))
    return ((void *)0);
  state = CRYPTO_THREAD_get_local_ex(CRYPTO_THREAD_LOCAL_ERR_KEY, (void *)1);
  if (state == (ERR_STATE *)-1)
    return ((void *)0);
  if (state == ((void *)0)) {
    if (!CRYPTO_THREAD_set_local_ex(CRYPTO_THREAD_LOCAL_ERR_KEY, (void *)1, (ERR_STATE *)-1))
      return ((void *)0);
    state = OSSL_ERR_STATE_new();
    if (state == ((void *)0)) {
      CRYPTO_THREAD_set_local_ex(CRYPTO_THREAD_LOCAL_ERR_KEY, (void *)1, ((void *)0));
      return ((void *)0);
    }
    if (!ossl_init_thread_start(((void *)0), ((void *)0), err_delete_thread_state) || !CRYPTO_THREAD_set_local_ex(CRYPTO_THREAD_LOCAL_ERR_KEY, (void *)1, state)) {
      OSSL_ERR_STATE_free(state);
      CRYPTO_THREAD_set_local_ex(CRYPTO_THREAD_LOCAL_ERR_KEY, (void *)1, ((void *)0));
      return ((void *)0);
    }
    OPENSSL_init_crypto(2L, ((void *)0));
  }
  if (save_sys_error)
    (*__errno_location()) = (saveerrno);
  return state;
}

c_fn int err_shelve_state(void * * state) {
  int saveerrno = (*__errno_location());
  if (!OPENSSL_init_crypto(262144L, ((void *)0)))
    return 0;
  *state = CRYPTO_THREAD_get_local_ex(CRYPTO_THREAD_LOCAL_ERR_KEY, (void *)1);
  if (!CRYPTO_THREAD_set_local_ex(CRYPTO_THREAD_LOCAL_ERR_KEY, (void *)1, (ERR_STATE *)-1))
    return 0;
  (*__errno_location()) = (saveerrno);
  return 1;
}

c_fn void err_unshelve_state(void * state) {
  if (state != (void *)-1)
    CRYPTO_THREAD_set_local_ex(CRYPTO_THREAD_LOCAL_ERR_KEY, (void *)1, (ERR_STATE *)state);
}

c_fn int ERR_get_next_error_library(void) {
  int ret;
  if (!(CRYPTO_THREAD_run_once(&err_string_init, do_err_strings_init_ossl_) ? do_err_strings_init_ossl_ret_ : 0))
    return 0;
  if (!CRYPTO_THREAD_write_lock(err_string_lock))
    return 0;
  ret = int_err_library_number++;
  CRYPTO_THREAD_unlock(err_string_lock);
  return ret;
}

c_fn static int err_set_error_data_int(char * data, size_t size, int flags, int deallocate) {
  ERR_STATE * es;
  es = ossl_err_get_state_int(1);
  if (es == ((void *)0))
    return 0;
  err_clear_data(es, es->top, deallocate);
  err_set_data(es, es->top, data, size, flags);
  return 1;
}

c_fn void ERR_set_error_data(char * data, int flags) {
  err_set_error_data_int(data, strlen(data) + 1, flags, 1);
}

c_fn void ERR_add_error_data(int num, ...) {
  va_list args;
  __builtin_va_start(args, num);
  ERR_add_error_vdata(num, args);
  __builtin_va_end(args);
}

c_fn void ERR_add_error_vdata(int num, va_list args) {
  int i;
  size_t len;
  size_t size;
  int flags = 1 | 2;
  char * str;
  char * arg;
  ERR_STATE * es;
  es = ossl_err_get_state_int(1);
  if (es == ((void *)0))
    return;
  i = es->top;
  if ((es->err_data_flags[i] & flags) == flags && __builtin_expect(!!((es->err_data[i] != ((void *)0)) != 0), 1)) {
    str = es->err_data[i];
    size = es->err_data_size[i];
    es->err_data[i] = ((void *)0);
    es->err_data_flags[i] = 0;
  } else
    if ((str = CRYPTO_malloc(size = 81, "crypto/err/err.c", 830)) == ((void *)0)) {
      return;
    } else {
      str[0] = '\x00';
    }
  len = strlen(str);
  while (.-num >= 0) {
    arg = va_arg(args, char *);
    if (arg == ((void *)0))
      arg = "<NULL>";
    len += strlen(arg);
    if (len >= size) {
      char * p;
      size = len + 20;
      p = CRYPTO_realloc(str, size, "crypto/err/err.c", 846);
      if (p == ((void *)0)) {
        CRYPTO_free(str, "crypto/err/err.c", 848);
        return;
      }
      str = p;
    }
    OPENSSL_strlcat(str, arg, size);
  }
  if (!err_set_error_data_int(str, size, flags, 0))
    CRYPTO_free(str, "crypto/err/err.c", 856);
}

c_fn void err_clear_last_constant_time(int clear) {
  ERR_STATE * es;
  int top;
  es = ossl_err_get_state_int(0);
  if (es == ((void *)0))
    return;
  top = es->top;
  clear = constant_time_select_int(constant_time_eq_int(clear, 0), 0, 2);
  es->err_flags[top] |= clear;
}

c_tu_end sourceTU

end OpenSSL.CryptoErr.Err
