import C99.DSL

set_option maxRecDepth 2000000
set_option maxHeartbeats 0

namespace OpenSSL.ProvidersImplementationsRands.DrbgCtr

open C99

c_tu_begin sourceTU "providers/implementations/rands/drbg_ctr.c"


c_typedef unsigned long size_t;

c_typedef unsigned char __uint8_t;

c_typedef unsigned int __uint32_t;

c_typedef unsigned long __uint64_t;

c_typedef long __time_t;

c_typedef __time_t time_t;

c_pp "extern void * memcpy(void *restrict, const void *restrict, size_t) __attribute__((nothrow, nonnull(1, 2)));"
c_proto extern void * memcpy(void * __dest, const void * __src, size_t __n);

c_pp "extern void * memset(void *, int, size_t) __attribute__((nothrow, nonnull(1)));"
c_proto extern void * memset(void * __s, int __c, size_t __n);

c_pp "extern char * strcpy(char *restrict, const char *restrict) __attribute__((nothrow, nonnull(1, 2)));"
c_proto extern char * strcpy(char * __dest, const char * __src);

c_pp "extern int strcmp(const char *, const char *) __attribute__((nothrow, pure, nonnull(1, 2)));"
c_proto extern int strcmp(const char * __s1, const char * __s2);

c_typedef __uint8_t uint8_t;

c_typedef __uint32_t uint32_t;

c_typedef __uint64_t uint64_t;

c_fwd struct ossl_provider_st;

c_typedef struct ossl_provider_st OSSL_PROVIDER;

c_fwd struct evp_cipher_st;

c_typedef struct evp_cipher_st EVP_CIPHER;

c_fwd struct evp_cipher_ctx_st;

c_typedef struct evp_cipher_ctx_st EVP_CIPHER_CTX;

c_fwd struct engine_st;

c_typedef struct engine_st ENGINE;

c_fwd struct ossl_lib_ctx_st;

c_typedef struct ossl_lib_ctx_st OSSL_LIB_CTX;

c_fwd struct ossl_dispatch_st;

c_typedef struct ossl_dispatch_st OSSL_DISPATCH;

c_fwd struct ossl_param_st;

c_typedef struct ossl_param_st OSSL_PARAM;

c_fwd struct ossl_core_handle_st;

c_typedef struct ossl_core_handle_st OSSL_CORE_HANDLE;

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

c_typedef_fn int OSSL_CALLBACK(const OSSL_PARAM *, void *);

c_typedef_fn int OSSL_INOUT_CALLBACK(const OSSL_PARAM *, OSSL_PARAM *, void *);

c_typedef void CRYPTO_RWLOCK;

c_proto int CRYPTO_THREAD_read_lock(CRYPTO_RWLOCK * lock);

c_proto int CRYPTO_THREAD_write_lock(CRYPTO_RWLOCK * lock);

c_proto int CRYPTO_THREAD_unlock(CRYPTO_RWLOCK * lock);

c_proto int OPENSSL_strcasecmp(const char * s1, const char * s2);

c_proto char * CRYPTO_strndup(const char * str, size_t s, const char * file, int line);

c_proto void CRYPTO_free(void * ptr, const char * file, int line);

c_pp "void * CRYPTO_secure_zalloc(size_t, const char *, int) __attribute__((malloc));"
c_proto void * CRYPTO_secure_zalloc(size_t num, const char * file, int line);

c_proto void CRYPTO_secure_clear_free(void * ptr, size_t num, const char * file, int line);

c_proto void OPENSSL_cleanse(void * ptr, size_t len);

c_fwd struct bio_method_st;

c_typedef struct bio_method_st BIO_METHOD;

c_proto void ERR_new(void);

c_proto void ERR_set_debug(const char * file, int line, const char * func);

c_proto void ERR_set_error(int lib, int reason, const char * fmt, ...);

c_proto int OSSL_PARAM_is_internal_name(const void * ptr);

c_proto int OSSL_PARAM_get_int(const OSSL_PARAM * p, int * val);

c_proto int OSSL_PARAM_set_int(OSSL_PARAM * p, int val);

c_proto int OSSL_PARAM_set_utf8_string(OSSL_PARAM * p, const char * val);

c_typedef_fn int OSSL_FUNC_core_get_params_fn(const OSSL_CORE_HANDLE *, OSSL_PARAM *);

c_typedef_fn void * OSSL_FUNC_cipher_newctx_fn(void *);

c_typedef_fn int OSSL_FUNC_cipher_encrypt_init_fn(void *, const unsigned char *, size_t, const unsigned char *, size_t, const OSSL_PARAM *);

c_typedef_fn int OSSL_FUNC_cipher_decrypt_init_fn(void *, const unsigned char *, size_t, const unsigned char *, size_t, const OSSL_PARAM *);

c_typedef_fn int OSSL_FUNC_cipher_update_fn(void *, unsigned char *, size_t *, size_t, const unsigned char *, size_t);

c_typedef_fn int OSSL_FUNC_cipher_final_fn(void *, unsigned char *, size_t *, size_t);

c_typedef_fn int OSSL_FUNC_cipher_cipher_fn(void *, unsigned char *, size_t *, size_t, const unsigned char *, size_t);

c_typedef_fn int OSSL_FUNC_cipher_pipeline_encrypt_init_fn(void *, const unsigned char *, size_t, size_t, const unsigned char * *, size_t, const OSSL_PARAM *);

c_typedef_fn int OSSL_FUNC_cipher_pipeline_decrypt_init_fn(void *, const unsigned char *, size_t, size_t, const unsigned char * *, size_t, const OSSL_PARAM *);

c_typedef_fn int OSSL_FUNC_cipher_pipeline_update_fn(void *, size_t, unsigned char * *, size_t *, const size_t *, const unsigned char * *, const size_t *);

c_typedef_fn int OSSL_FUNC_cipher_pipeline_final_fn(void *, size_t, unsigned char * *, size_t *, const size_t *);

c_typedef_fn void OSSL_FUNC_cipher_freectx_fn(void *);

c_typedef_fn void * OSSL_FUNC_cipher_dupctx_fn(void *);

c_typedef_fn int OSSL_FUNC_cipher_get_params_fn(OSSL_PARAM *);

c_typedef_fn int OSSL_FUNC_cipher_get_ctx_params_fn(void *, OSSL_PARAM *);

c_typedef_fn int OSSL_FUNC_cipher_set_ctx_params_fn(void *, const OSSL_PARAM *);

c_typedef_fn const OSSL_PARAM * OSSL_FUNC_cipher_gettable_params_fn(void *);

c_typedef_fn const OSSL_PARAM * OSSL_FUNC_cipher_settable_ctx_params_fn(void *, void *);

c_typedef_fn const OSSL_PARAM * OSSL_FUNC_cipher_gettable_ctx_params_fn(void *, void *);

c_typedef_fn int OSSL_FUNC_cipher_encrypt_skey_init_fn(void *, void *, const unsigned char *, size_t, const OSSL_PARAM *);

c_typedef_fn int OSSL_FUNC_cipher_decrypt_skey_init_fn(void *, void *, const unsigned char *, size_t, const OSSL_PARAM *);

c_typedef_fn void * OSSL_FUNC_rand_newctx_fn(void *, void *, const OSSL_DISPATCH *);

c_typedef_fn void OSSL_FUNC_rand_freectx_fn(void *);

c_typedef_fn int OSSL_FUNC_rand_instantiate_fn(void *, unsigned int, int, const unsigned char *, size_t, const OSSL_PARAM *);

c_typedef_fn int OSSL_FUNC_rand_uninstantiate_fn(void *);

c_typedef_fn int OSSL_FUNC_rand_generate_fn(void *, unsigned char *, size_t, unsigned int, int, const unsigned char *, size_t);

c_typedef_fn int OSSL_FUNC_rand_reseed_fn(void *, int, const unsigned char *, size_t, const unsigned char *, size_t);

c_typedef_fn size_t OSSL_FUNC_rand_nonce_fn(void *, unsigned char *, unsigned int, size_t, size_t);

c_typedef_fn int OSSL_FUNC_rand_enable_locking_fn(void *);

c_typedef_fn int OSSL_FUNC_rand_lock_fn(void *);

c_typedef_fn void OSSL_FUNC_rand_unlock_fn(void *);

c_typedef_fn const OSSL_PARAM * OSSL_FUNC_rand_gettable_ctx_params_fn(void *, void *);

c_typedef_fn const OSSL_PARAM * OSSL_FUNC_rand_settable_ctx_params_fn(void *, void *);

c_typedef_fn int OSSL_FUNC_rand_get_ctx_params_fn(void *, OSSL_PARAM *);

c_typedef_fn int OSSL_FUNC_rand_set_ctx_params_fn(void *, const OSSL_PARAM *);

c_typedef_fn int OSSL_FUNC_rand_verify_zeroization_fn(void *);

c_typedef_fn size_t OSSL_FUNC_rand_get_seed_fn(void *, unsigned char * *, int, size_t, size_t, int, const unsigned char *, size_t);

c_typedef_fn void OSSL_FUNC_rand_clear_seed_fn(void *, unsigned char *, size_t);

c_proto const char * EVP_CIPHER_get0_name(const EVP_CIPHER * cipher);

c_proto int EVP_CIPHER_get_key_length(const EVP_CIPHER * cipher);

c_proto EVP_CIPHER * EVP_CIPHER_fetch(OSSL_LIB_CTX * ctx, const char * algorithm, const char * properties);

c_proto void EVP_CIPHER_free(EVP_CIPHER * cipher);

c_proto int EVP_CipherInit_ex(EVP_CIPHER_CTX * ctx, const EVP_CIPHER * cipher, ENGINE * impl, const unsigned char * key, const unsigned char * iv, int enc);

c_proto int EVP_CipherUpdate(EVP_CIPHER_CTX * ctx, unsigned char * out, int * outl, const unsigned char * in, int inl);

c_proto EVP_CIPHER_CTX * EVP_CIPHER_CTX_new(void);

c_proto void EVP_CIPHER_CTX_free(EVP_CIPHER_CTX * c);

c_proto int ossl_prov_is_running(void);

c_struct prov_ctx_st {
  const OSSL_CORE_HANDLE * handle;
  OSSL_LIB_CTX * libctx;
  BIO_METHOD * corebiometh;
  OSSL_FUNC_core_get_params_fn * core_get_params;
};

c_typedef struct prov_ctx_st PROV_CTX;

c_proto OSSL_LIB_CTX * ossl_prov_ctx_get0_libctx(PROV_CTX * ctx);

c_global extern const char *const OSSL_DRBG_PARAM_cipher;

c_global extern const char *const OSSL_DRBG_PARAM_max_adinlen;

c_global extern const char *const OSSL_DRBG_PARAM_max_entropylen;

c_global extern const char *const OSSL_DRBG_PARAM_max_noncelen;

c_global extern const char *const OSSL_DRBG_PARAM_max_perslen;

c_global extern const char *const OSSL_DRBG_PARAM_min_entropylen;

c_global extern const char *const OSSL_DRBG_PARAM_min_noncelen;

c_global extern const char *const OSSL_DRBG_PARAM_properties;

c_global extern const char *const OSSL_DRBG_PARAM_reseed_counter;

c_global extern const char *const OSSL_DRBG_PARAM_reseed_requests;

c_global extern const char *const OSSL_DRBG_PARAM_reseed_time;

c_global extern const char *const OSSL_DRBG_PARAM_reseed_time_interval;

c_global extern const char *const OSSL_DRBG_PARAM_use_df;

c_global extern const char *const OSSL_PROV_PARAM_core_prov_name;

c_global extern const char *const OSSL_RAND_PARAM_max_request;

c_global extern const char *const OSSL_RAND_PARAM_state;

c_global extern const char *const OSSL_RAND_PARAM_strength;

c_fwd struct prov_drbg_st;

c_typedef struct prov_drbg_st PROV_DRBG;

c_struct prov_drbg_st {
  CRYPTO_RWLOCK * lock;
  PROV_CTX * provctx;
  int (*instantiate)(PROV_DRBG *, const unsigned char *, size_t, const unsigned char *, size_t, const unsigned char *, size_t);
  int (*uninstantiate)(PROV_DRBG *);
  int (*reseed)(PROV_DRBG *, const unsigned char *, size_t, const unsigned char *, size_t);
  int (*generate)(PROV_DRBG *, unsigned char *, size_t, const unsigned char *, size_t);
  void * parent;
  OSSL_FUNC_rand_enable_locking_fn * parent_enable_locking;
  OSSL_FUNC_rand_lock_fn * parent_lock;
  OSSL_FUNC_rand_unlock_fn * parent_unlock;
  OSSL_FUNC_rand_get_ctx_params_fn * parent_get_ctx_params;
  OSSL_FUNC_rand_nonce_fn * parent_nonce;
  OSSL_FUNC_rand_get_seed_fn * parent_get_seed;
  OSSL_FUNC_rand_clear_seed_fn * parent_clear_seed;
  int fork_id;
  unsigned short flags;
  unsigned int strength;
  size_t max_request;
  size_t min_entropylen;
  size_t max_entropylen;
  size_t min_noncelen;
  size_t max_noncelen;
  size_t max_perslen;
  size_t max_adinlen;
  unsigned int generate_counter;
  unsigned int reseed_interval;
  time_t reseed_time;
  time_t reseed_time_interval;
  _Atomic(unsigned int) reseed_counter;
  unsigned int reseed_next_counter;
  unsigned int parent_reseed_counter;
  size_t seedlen;
  int state;
  void * data;
  void * callback_arg;
  OSSL_INOUT_CALLBACK * get_entropy_fn;
  OSSL_CALLBACK * cleanup_entropy_fn;
  OSSL_INOUT_CALLBACK * get_nonce_fn;
  OSSL_CALLBACK * cleanup_nonce_fn;
};

c_proto PROV_DRBG * ossl_rand_drbg_new(void * provctx, void * parent, const OSSL_DISPATCH * parent_dispatch, int (*dnew)(PROV_DRBG *), void (*dfree)(void *), int (*instantiate)(PROV_DRBG *, const unsigned char *, size_t, const unsigned char *, size_t, const unsigned char *, size_t), int (*uninstantiate)(PROV_DRBG *), int (*reseed)(PROV_DRBG *, const unsigned char *, size_t, const unsigned char *, size_t), int (*generate)(PROV_DRBG *, unsigned char *, size_t, const unsigned char *, size_t));

c_proto void ossl_rand_drbg_free(PROV_DRBG * drbg);

c_proto int ossl_prov_drbg_instantiate(PROV_DRBG * drbg, unsigned int strength, int prediction_resistance, const unsigned char * pers, size_t perslen);

c_proto int ossl_prov_drbg_uninstantiate(PROV_DRBG * drbg);

c_proto int ossl_prov_drbg_reseed(PROV_DRBG * drbg, int prediction_resistance, const unsigned char * ent, size_t ent_len, const unsigned char * adin, size_t adinlen);

c_proto int ossl_prov_drbg_generate(PROV_DRBG * drbg, unsigned char * out, size_t outlen, unsigned int strength, int prediction_resistance, const unsigned char * adin, size_t adinlen);

c_proto size_t ossl_drbg_get_seed(void * arg0, unsigned char * * arg1, int arg2, size_t arg3, size_t arg4, int arg5, const unsigned char * arg6, size_t arg7);

c_proto void ossl_drbg_clear_seed(void * arg0, unsigned char * arg1, size_t arg2);

c_proto int ossl_drbg_enable_locking(void * arg0);

c_proto int ossl_drbg_lock(void * arg0);

c_proto void ossl_drbg_unlock(void * arg0);

c_struct drbg_get_ctx_params_st {
  OSSL_PARAM * state;
  OSSL_PARAM * str;
  OSSL_PARAM * maxreq;
  OSSL_PARAM * minentlen;
  OSSL_PARAM * maxentlen;
  OSSL_PARAM * minnonlen;
  OSSL_PARAM * maxnonlen;
  OSSL_PARAM * maxperlen;
  OSSL_PARAM * maxadlen;
  OSSL_PARAM * reseed_cnt;
  OSSL_PARAM * reseed_time;
  OSSL_PARAM * reseed_req;
  OSSL_PARAM * reseed_int;
  OSSL_PARAM * ind;
  OSSL_PARAM * cipher;
  OSSL_PARAM * df;
  OSSL_PARAM * digest;
};

c_proto int ossl_drbg_get_ctx_params(PROV_DRBG * drbg, const struct drbg_get_ctx_params_st * p);

c_proto int ossl_drbg_get_ctx_params_no_lock(PROV_DRBG * drbg, const struct drbg_get_ctx_params_st * p, const OSSL_PARAM * params, int * complete);

c_struct drbg_set_ctx_params_st {
  OSSL_PARAM * propq;
  OSSL_PARAM * cipher;
  OSSL_PARAM * df;
  OSSL_PARAM * digest;
  OSSL_PARAM * ind_d;
  OSSL_PARAM * prov;
  OSSL_PARAM * reseed_req;
  OSSL_PARAM * reseed_time;
};

c_proto int ossl_drbg_set_ctx_params(PROV_DRBG * drbg, const struct drbg_set_ctx_params_st * p);

c_typedef struct {
  _Atomic(int) val;
} CRYPTO_REF_COUNT;

c_struct evp_cipher_st {
  int nid;
  int block_size;
  int key_len;
  int iv_len;
  unsigned long flags;
  int origin;
  int name_id;
  char * type_name;
  const char * description;
  OSSL_PROVIDER * prov;
  CRYPTO_REF_COUNT refcnt;
  OSSL_FUNC_cipher_newctx_fn * newctx;
  OSSL_FUNC_cipher_encrypt_init_fn * einit;
  OSSL_FUNC_cipher_decrypt_init_fn * dinit;
  OSSL_FUNC_cipher_update_fn * cupdate;
  OSSL_FUNC_cipher_final_fn * cfinal;
  OSSL_FUNC_cipher_cipher_fn * ccipher;
  OSSL_FUNC_cipher_pipeline_encrypt_init_fn * p_einit;
  OSSL_FUNC_cipher_pipeline_decrypt_init_fn * p_dinit;
  OSSL_FUNC_cipher_pipeline_update_fn * p_cupdate;
  OSSL_FUNC_cipher_pipeline_final_fn * p_cfinal;
  OSSL_FUNC_cipher_freectx_fn * freectx;
  OSSL_FUNC_cipher_dupctx_fn * dupctx;
  OSSL_FUNC_cipher_get_params_fn * get_params;
  OSSL_FUNC_cipher_get_ctx_params_fn * get_ctx_params;
  OSSL_FUNC_cipher_set_ctx_params_fn * set_ctx_params;
  OSSL_FUNC_cipher_gettable_params_fn * gettable_params;
  OSSL_FUNC_cipher_gettable_ctx_params_fn * gettable_ctx_params;
  OSSL_FUNC_cipher_settable_ctx_params_fn * settable_ctx_params;
  OSSL_FUNC_cipher_encrypt_skey_init_fn * einit_skey;
  OSSL_FUNC_cipher_decrypt_skey_init_fn * dinit_skey;
};

c_struct evp_cipher_ctx_st {
  const EVP_CIPHER * cipher;
  int encrypt;
  int buf_len;
  unsigned char oiv[16];
  unsigned char iv[16];
  unsigned char buf[32];
  int num;
  void * app_data;
  int key_len;
  int iv_len;
  unsigned long flags;
  void * cipher_data;
  int final_used;
  int block_mask;
  unsigned char final[32];
  size_t numpipes;
  void * algctx;
  EVP_CIPHER * fetched_cipher;
};

c_pp "__attribute__((unused))"
c_global static const OSSL_PARAM drbg_ctr_get_ctx_params_list[16] = {
  { (("cipher")), (4), ((((void *)0))), (0), ((size_t)-1) }, { (("use_derivation_function")), (1), ((((void *)0))), ((sizeof(int))), ((size_t)-1) }, { (("state")), (1), ((((void *)0))), ((sizeof(int))), ((size_t)-1) }, { (("strength")), (2), ((((void *)0))), ((sizeof(unsigned int))), ((size_t)-1) }, { (("max_request")), (2), ((((void *)0))), ((sizeof(size_t))), ((size_t)-1) }, { (("min_entropylen")), (2), ((((void *)0))), ((sizeof(size_t))), ((size_t)-1) }, { (("max_entropylen")), (2), ((((void *)0))), ((sizeof(size_t))), ((size_t)-1) }, { (("min_noncelen")), (2), ((((void *)0))), ((sizeof(size_t))), ((size_t)-1) },
  { (("max_noncelen")), (2), ((((void *)0))), ((sizeof(size_t))), ((size_t)-1) }, { (("max_perslen")), (2), ((((void *)0))), ((sizeof(size_t))), ((size_t)-1) }, { (("max_adinlen")), (2), ((((void *)0))), ((sizeof(size_t))), ((size_t)-1) }, { (("reseed_counter")), (2), ((((void *)0))), ((sizeof(unsigned int))), ((size_t)-1) }, { (("reseed_time")), (1), ((((void *)0))), ((sizeof(time_t))), ((size_t)-1) }, { (("reseed_requests")), (2), ((((void *)0))), ((sizeof(unsigned int))), ((size_t)-1) }, { (("reseed_time_interval")), (2), ((((void *)0))), ((sizeof(uint64_t))), ((size_t)-1) }, { ((void *)0), 0, ((void *)0), 0, 0 }
};

c_pp "__attribute__((unused))"
c_fn static int drbg_ctr_get_ctx_params_decoder(const OSSL_PARAM * p, struct drbg_get_ctx_params_st * r) {
  const char * s;
  memset(r, 0, (sizeof((*r))));
  if (p != ((void *)0))
    for (; (s = p->key) != ((void *)0); p++) {
      if (OSSL_PARAM_is_internal_name(s))
        switch (s == OSSL_DRBG_PARAM_cipher ? 3802 : s == OSSL_DRBG_PARAM_max_adinlen ? 2840 : s == OSSL_DRBG_PARAM_max_entropylen ? 1878 : s == OSSL_DRBG_PARAM_max_noncelen ? 2624 : s == OSSL_DRBG_PARAM_max_perslen ? 2852 : s == OSSL_DRBG_PARAM_min_entropylen ? 1893 : s == OSSL_DRBG_PARAM_min_noncelen ? 2637 : s == OSSL_DRBG_PARAM_reseed_counter ? 1908 : s == OSSL_DRBG_PARAM_reseed_requests ? 1642 : s == OSSL_DRBG_PARAM_reseed_time ? 2876 : s == OSSL_DRBG_PARAM_reseed_time_interval ? 542 : s == OSSL_DRBG_PARAM_use_df ? 100 : s == OSSL_RAND_PARAM_max_request ? 3092 : s == OSSL_RAND_PARAM_state ? 4001 : s == OSSL_RAND_PARAM_strength ? 3672 : -1) {
        default:
          break;
        case 3802:
          goto ossl_drbg_param_cipher;
        case 2840:
          goto ossl_drbg_param_max_adinlen;
        case 1878:
          goto ossl_drbg_param_max_entropylen;
        case 2624:
          goto ossl_drbg_param_max_noncelen;
        case 2852:
          goto ossl_drbg_param_max_perslen;
        case 1893:
          goto ossl_drbg_param_min_entropylen;
        case 2637:
          goto ossl_drbg_param_min_noncelen;
        case 1908:
          goto ossl_drbg_param_reseed_counter;
        case 1642:
          goto ossl_drbg_param_reseed_requests;
        case 2876:
          goto ossl_drbg_param_reseed_time;
        case 542:
          goto ossl_drbg_param_reseed_time_interval;
        case 100:
          goto ossl_drbg_param_use_df;
        case 3092:
          goto ossl_rand_param_max_request;
        case 4001:
          goto ossl_rand_param_state;
        case 3672:
          goto ossl_rand_param_strength;
        }
      switch (s[0]) {
      default:
        break;
      case 'c':
        if (__builtin_expect(!!(strcmp("ipher", s + 1) == 0), 1)) {
          ossl_drbg_param_cipher:
          if (__builtin_expect(!!(r->cipher != ((void *)0)), 0)) {
            (ERR_new(), ERR_set_debug("./providers/implementations/rands/drbg_ctr.inc", 142, __func__), ERR_set_error)(57, 252, "param %s is repeated", s);
            return 0;
          }
          r->cipher = (OSSL_PARAM *)p;
        }
      break;
      case 'f':
        break;
      case 'm':
        switch (s[1]) {
        default:
          break;
        case 'a':
          switch (s[2]) {
          default:
            break;
          case 'x':
            switch (s[3]) {
            default:
              break;
            case '_':
              switch (s[4]) {
              default:
                break;
              case 'a':
                if (__builtin_expect(!!(strcmp("dinlen", s + 5) == 0), 1)) {
                  ossl_drbg_param_max_adinlen:
                  if (__builtin_expect(!!(r->maxadlen != ((void *)0)), 0)) {
                    (ERR_new(), ERR_set_debug("./providers/implementations/rands/drbg_ctr.inc", 184, __func__), ERR_set_error)(57, 252, "param %s is repeated", s);
                    return 0;
                  }
                  r->maxadlen = (OSSL_PARAM *)p;
                }
              break;
              case 'e':
                if (__builtin_expect(!!(strcmp("ntropylen", s + 5) == 0), 1)) {
                  ossl_drbg_param_max_entropylen:
                  if (__builtin_expect(!!(r->maxentlen != ((void *)0)), 0)) {
                    (ERR_new(), ERR_set_debug("./providers/implementations/rands/drbg_ctr.inc", 196, __func__), ERR_set_error)(57, 252, "param %s is repeated", s);
                    return 0;
                  }
                  r->maxentlen = (OSSL_PARAM *)p;
                }
              break;
              case 'n':
                if (__builtin_expect(!!(strcmp("oncelen", s + 5) == 0), 1)) {
                  ossl_drbg_param_max_noncelen:
                  if (__builtin_expect(!!(r->maxnonlen != ((void *)0)), 0)) {
                    (ERR_new(), ERR_set_debug("./providers/implementations/rands/drbg_ctr.inc", 208, __func__), ERR_set_error)(57, 252, "param %s is repeated", s);
                    return 0;
                  }
                  r->maxnonlen = (OSSL_PARAM *)p;
                }
              break;
              case 'p':
                if (__builtin_expect(!!(strcmp("erslen", s + 5) == 0), 1)) {
                  ossl_drbg_param_max_perslen:
                  if (__builtin_expect(!!(r->maxperlen != ((void *)0)), 0)) {
                    (ERR_new(), ERR_set_debug("./providers/implementations/rands/drbg_ctr.inc", 220, __func__), ERR_set_error)(57, 252, "param %s is repeated", s);
                    return 0;
                  }
                  r->maxperlen = (OSSL_PARAM *)p;
                }
              break;
              case 'r':
                if (__builtin_expect(!!(strcmp("equest", s + 5) == 0), 1)) {
                  ossl_rand_param_max_request:
                  if (__builtin_expect(!!(r->maxreq != ((void *)0)), 0)) {
                    (ERR_new(), ERR_set_debug("./providers/implementations/rands/drbg_ctr.inc", 232, __func__), ERR_set_error)(57, 252, "param %s is repeated", s);
                    return 0;
                  }
                  r->maxreq = (OSSL_PARAM *)p;
                }
              }
            }
          }
        break;
        case 'i':
          switch (s[2]) {
          default:
            break;
          case 'n':
            switch (s[3]) {
            default:
              break;
            case '_':
              switch (s[4]) {
              default:
                break;
              case 'e':
                if (__builtin_expect(!!(strcmp("ntropylen", s + 5) == 0), 1)) {
                  ossl_drbg_param_min_entropylen:
                  if (__builtin_expect(!!(r->minentlen != ((void *)0)), 0)) {
                    (ERR_new(), ERR_set_debug("./providers/implementations/rands/drbg_ctr.inc", 259, __func__), ERR_set_error)(57, 252, "param %s is repeated", s);
                    return 0;
                  }
                  r->minentlen = (OSSL_PARAM *)p;
                }
              break;
              case 'n':
                if (__builtin_expect(!!(strcmp("oncelen", s + 5) == 0), 1)) {
                  ossl_drbg_param_min_noncelen:
                  if (__builtin_expect(!!(r->minnonlen != ((void *)0)), 0)) {
                    (ERR_new(), ERR_set_debug("./providers/implementations/rands/drbg_ctr.inc", 271, __func__), ERR_set_error)(57, 252, "param %s is repeated", s);
                    return 0;
                  }
                  r->minnonlen = (OSSL_PARAM *)p;
                }
              }
            }
          }
        }
      break;
      case 'r':
        switch (s[1]) {
        default:
          break;
        case 'e':
          switch (s[2]) {
          default:
            break;
          case 's':
            switch (s[3]) {
            default:
              break;
            case 'e':
              switch (s[4]) {
              default:
                break;
              case 'e':
                switch (s[5]) {
                default:
                  break;
                case 'd':
                  switch (s[6]) {
                  default:
                    break;
                  case '_':
                    switch (s[7]) {
                    default:
                      break;
                    case 'c':
                      if (__builtin_expect(!!(strcmp("ounter", s + 8) == 0), 1)) {
                        ossl_drbg_param_reseed_counter:
                        if (__builtin_expect(!!(r->reseed_cnt != ((void *)0)), 0)) {
                          (ERR_new(), ERR_set_debug("./providers/implementations/rands/drbg_ctr.inc", 315, __func__), ERR_set_error)(57, 252, "param %s is repeated", s);
                          return 0;
                        }
                        r->reseed_cnt = (OSSL_PARAM *)p;
                      }
                    break;
                    case 'r':
                      if (__builtin_expect(!!(strcmp("equests", s + 8) == 0), 1)) {
                        ossl_drbg_param_reseed_requests:
                        if (__builtin_expect(!!(r->reseed_req != ((void *)0)), 0)) {
                          (ERR_new(), ERR_set_debug("./providers/implementations/rands/drbg_ctr.inc", 327, __func__), ERR_set_error)(57, 252, "param %s is repeated", s);
                          return 0;
                        }
                        r->reseed_req = (OSSL_PARAM *)p;
                      }
                    break;
                    case 't':
                      switch (s[8]) {
                      default:
                        break;
                      case 'i':
                        switch (s[9]) {
                        default:
                          break;
                        case 'm':
                          switch (s[10]) {
                          default:
                            break;
                          case 'e':
                            switch (s[11]) {
                            default:
                              break;
                            case '_':
                              if (__builtin_expect(!!(strcmp("interval", s + 12) == 0), 1)) {
                                ossl_drbg_param_reseed_time_interval:
                                if (__builtin_expect(!!(r->reseed_int != ((void *)0)), 0)) {
                                  (ERR_new(), ERR_set_debug("./providers/implementations/rands/drbg_ctr.inc", 355, __func__), ERR_set_error)(57, 252, "param %s is repeated", s);
                                  return 0;
                                }
                                r->reseed_int = (OSSL_PARAM *)p;
                              }
                            break;
                            case '\x00':
                              ossl_drbg_param_reseed_time:
                              if (__builtin_expect(!!(r->reseed_time != ((void *)0)), 0)) {
                                (ERR_new(), ERR_set_debug("./providers/implementations/rands/drbg_ctr.inc", 366, __func__), ERR_set_error)(57, 252, "param %s is repeated", s);
                                return 0;
                              }
                            r->reseed_time = (OSSL_PARAM *)p;
                            }
                          }
                        }
                      }
                    }
                  }
                }
              }
            }
          }
        }
      break;
      case 's':
        switch (s[1]) {
        default:
          break;
        case 't':
          switch (s[2]) {
          default:
            break;
          case 'a':
            if (__builtin_expect(!!(strcmp("te", s + 3) == 0), 1)) {
              ossl_rand_param_state:
              if (__builtin_expect(!!(r->state != ((void *)0)), 0)) {
                (ERR_new(), ERR_set_debug("./providers/implementations/rands/drbg_ctr.inc", 396, __func__), ERR_set_error)(57, 252, "param %s is repeated", s);
                return 0;
              }
              r->state = (OSSL_PARAM *)p;
            }
          break;
          case 'r':
            if (__builtin_expect(!!(strcmp("ength", s + 3) == 0), 1)) {
              ossl_rand_param_strength:
              if (__builtin_expect(!!(r->str != ((void *)0)), 0)) {
                (ERR_new(), ERR_set_debug("./providers/implementations/rands/drbg_ctr.inc", 408, __func__), ERR_set_error)(57, 252, "param %s is repeated", s);
                return 0;
              }
              r->str = (OSSL_PARAM *)p;
            }
          }
        }
      break;
      case 'u':
        if (__builtin_expect(!!(strcmp("se_derivation_function", s + 1) == 0), 1)) {
          ossl_drbg_param_use_df:
          if (__builtin_expect(!!(r->df != ((void *)0)), 0)) {
            (ERR_new(), ERR_set_debug("./providers/implementations/rands/drbg_ctr.inc", 422, __func__), ERR_set_error)(57, 252, "param %s is repeated", s);
            return 0;
          }
          r->df = (OSSL_PARAM *)p;
        }
      }
    }
  return 1;
}

c_pp "__attribute__((unused))"
c_global static const OSSL_PARAM drbg_ctr_set_ctx_params_list[7] = { { (("properties")), (4), ((((void *)0))), (0), ((size_t)-1) }, { (("cipher")), (4), ((((void *)0))), (0), ((size_t)-1) }, { (("use_derivation_function")), (1), ((((void *)0))), ((sizeof(int))), ((size_t)-1) }, { (("provider-name")), (4), ((((void *)0))), (0), ((size_t)-1) }, { (("reseed_requests")), (2), ((((void *)0))), ((sizeof(unsigned int))), ((size_t)-1) }, { (("reseed_time_interval")), (2), ((((void *)0))), ((sizeof(uint64_t))), ((size_t)-1) }, { ((void *)0), 0, ((void *)0), 0, 0 } };

c_pp "__attribute__((unused))"
c_fn static int drbg_ctr_set_ctx_params_decoder(const OSSL_PARAM * p, struct drbg_set_ctx_params_st * r) {
  const char * s;
  memset(r, 0, (sizeof((*r))));
  if (p != ((void *)0))
    for (; (s = p->key) != ((void *)0); p++) {
      if (OSSL_PARAM_is_internal_name(s))
        switch (s == OSSL_DRBG_PARAM_cipher ? 3802 : s == OSSL_DRBG_PARAM_properties ? 1599 : s == OSSL_DRBG_PARAM_reseed_requests ? 1642 : s == OSSL_DRBG_PARAM_reseed_time_interval ? 542 : s == OSSL_DRBG_PARAM_use_df ? 100 : s == OSSL_PROV_PARAM_core_prov_name ? 2453 : -1) {
        default:
          break;
        case 3802:
          goto ossl_drbg_param_cipher;
        case 1599:
          goto ossl_drbg_param_properties;
        case 1642:
          goto ossl_drbg_param_reseed_requests;
        case 542:
          goto ossl_drbg_param_reseed_time_interval;
        case 100:
          goto ossl_drbg_param_use_df;
        case 2453:
          goto ossl_prov_param_core_prov_name;
        }
      switch (s[0]) {
      default:
        break;
      case 'c':
        if (__builtin_expect(!!(strcmp("ipher", s + 1) == 0), 1)) {
          ossl_drbg_param_cipher:
          if (__builtin_expect(!!(r->cipher != ((void *)0)), 0)) {
            (ERR_new(), ERR_set_debug("./providers/implementations/rands/drbg_ctr.inc", 507, __func__), ERR_set_error)(57, 252, "param %s is repeated", s);
            return 0;
          }
          r->cipher = (OSSL_PARAM *)p;
        }
      break;
      case 'p':
        switch (s[1]) {
        default:
          break;
        case 'r':
          switch (s[2]) {
          default:
            break;
          case 'o':
            switch (s[3]) {
            default:
              break;
            case 'p':
              if (__builtin_expect(!!(strcmp("erties", s + 4) == 0), 1)) {
                ossl_drbg_param_properties:
                if (__builtin_expect(!!(r->propq != ((void *)0)), 0)) {
                  (ERR_new(), ERR_set_debug("./providers/implementations/rands/drbg_ctr.inc", 531, __func__), ERR_set_error)(57, 252, "param %s is repeated", s);
                  return 0;
                }
                r->propq = (OSSL_PARAM *)p;
              }
            break;
            case 'v':
              if (__builtin_expect(!!(strcmp("ider-name", s + 4) == 0), 1)) {
                ossl_prov_param_core_prov_name:
                if (__builtin_expect(!!(r->prov != ((void *)0)), 0)) {
                  (ERR_new(), ERR_set_debug("./providers/implementations/rands/drbg_ctr.inc", 543, __func__), ERR_set_error)(57, 252, "param %s is repeated", s);
                  return 0;
                }
                r->prov = (OSSL_PARAM *)p;
              }
            }
          }
        }
      break;
      case 'r':
        switch (s[1]) {
        default:
          break;
        case 'e':
          switch (s[2]) {
          default:
            break;
          case 's':
            switch (s[3]) {
            default:
              break;
            case 'e':
              switch (s[4]) {
              default:
                break;
              case 'e':
                switch (s[5]) {
                default:
                  break;
                case 'd':
                  switch (s[6]) {
                  default:
                    break;
                  case '_':
                    switch (s[7]) {
                    default:
                      break;
                    case 'r':
                      if (__builtin_expect(!!(strcmp("equests", s + 8) == 0), 1)) {
                        ossl_drbg_param_reseed_requests:
                        if (__builtin_expect(!!(r->reseed_req != ((void *)0)), 0)) {
                          (ERR_new(), ERR_set_debug("./providers/implementations/rands/drbg_ctr.inc", 586, __func__), ERR_set_error)(57, 252, "param %s is repeated", s);
                          return 0;
                        }
                        r->reseed_req = (OSSL_PARAM *)p;
                      }
                    break;
                    case 't':
                      if (__builtin_expect(!!(strcmp("ime_interval", s + 8) == 0), 1)) {
                        ossl_drbg_param_reseed_time_interval:
                        if (__builtin_expect(!!(r->reseed_time != ((void *)0)), 0)) {
                          (ERR_new(), ERR_set_debug("./providers/implementations/rands/drbg_ctr.inc", 598, __func__), ERR_set_error)(57, 252, "param %s is repeated", s);
                          return 0;
                        }
                        r->reseed_time = (OSSL_PARAM *)p;
                      }
                    }
                  }
                }
              }
            }
          }
        }
      break;
      case 'u':
        if (__builtin_expect(!!(strcmp("se_derivation_function", s + 1) == 0), 1)) {
          ossl_drbg_param_use_df:
          if (__builtin_expect(!!(r->df != ((void *)0)), 0)) {
            (ERR_new(), ERR_set_debug("./providers/implementations/rands/drbg_ctr.inc", 618, __func__), ERR_set_error)(57, 252, "param %s is repeated", s);
            return 0;
          }
          r->df = (OSSL_PARAM *)p;
        }
      break;
      }
    }
  return 1;
}

c_proto static void * drbg_ctr_new_wrapper(void * arg0, void * arg1, const OSSL_DISPATCH * arg2);

c_proto static void drbg_ctr_free(void * arg0);

c_proto static int drbg_ctr_instantiate_wrapper(void * arg0, unsigned int arg1, int arg2, const unsigned char * arg3, size_t arg4, const OSSL_PARAM * arg5);

c_proto static int drbg_ctr_uninstantiate_wrapper(void * arg0);

c_proto static int drbg_ctr_generate_wrapper(void * arg0, unsigned char * arg1, size_t arg2, unsigned int arg3, int arg4, const unsigned char * arg5, size_t arg6);

c_proto static int drbg_ctr_reseed_wrapper(void * arg0, int arg1, const unsigned char * arg2, size_t arg3, const unsigned char * arg4, size_t arg5);

c_proto static const OSSL_PARAM * drbg_ctr_settable_ctx_params(void * arg0, void * arg1);

c_proto static int drbg_ctr_set_ctx_params(void * arg0, const OSSL_PARAM * arg1);

c_proto static const OSSL_PARAM * drbg_ctr_gettable_ctx_params(void * arg0, void * arg1);

c_proto static int drbg_ctr_get_ctx_params(void * arg0, OSSL_PARAM * arg1);

c_proto static int drbg_ctr_verify_zeroization(void * arg0);

c_proto static int drbg_ctr_set_ctx_params_locked(PROV_DRBG * drbg, const struct drbg_set_ctx_params_st * p);

c_struct rand_drbg_ctr_st {
  EVP_CIPHER_CTX * ctx_ecb;
  EVP_CIPHER_CTX * ctx_ctr;
  EVP_CIPHER_CTX * ctx_df;
  EVP_CIPHER * cipher_ecb;
  EVP_CIPHER * cipher_ctr;
  size_t keylen;
  int use_df;
  unsigned char K[32];
  unsigned char V[16];
  unsigned char bltmp[16];
  size_t bltmp_pos;
  unsigned char KX[48];
};

c_typedef struct rand_drbg_ctr_st PROV_DRBG_CTR;

c_fn static void inc_128(PROV_DRBG_CTR * ctr) {
  unsigned char * p = &ctr->V[0];
  uint32_t n = 16;
  uint32_t c = 1;
  do {
    .-n;
    c += p[n];
    p[n] = (uint8_t)c;
    c >>= 8;
  } while (n);
}

c_fn static void ctr_XOR(PROV_DRBG_CTR * ctr, const unsigned char * in, size_t inlen) {
  size_t i;
  size_t n;
  if (in == ((void *)0) || inlen == 0)
    return;
  n = inlen < ctr->keylen ? inlen : ctr->keylen;
  if (!__builtin_expect(!!((n <= (sizeof((ctr->K)))) != 0), 1))
    return;
  for (i = 0; i < n; i++)
    ctr->K[i] ^= in[i];
  if (inlen <= ctr->keylen)
    return;
  n = inlen - ctr->keylen;
  if (n > 16) {
    n = 16;
  }
  for (i = 0; i < n; i++)
    ctr->V[i] ^= in[i + ctr->keylen];
}

c_fn static int ctr_BCC_block(PROV_DRBG_CTR * ctr, unsigned char * out, const unsigned char * in, int len) {
  int i;
  int outlen = 16;
  for (i = 0; i < len; i++)
    out[i] ^= in[i];
  if (!EVP_CipherUpdate(ctr->ctx_df, out, &outlen, out, len) || outlen != len)
    return 0;
  return 1;
}

c_fn static int ctr_BCC_blocks(PROV_DRBG_CTR * ctr, const unsigned char * in) {
  unsigned char in_tmp[48];
  unsigned char num_of_blk = 2;
  memcpy(in_tmp, in, 16);
  memcpy(in_tmp + 16, in, 16);
  if (ctr->keylen != 16) {
    memcpy(in_tmp + 32, in, 16);
    num_of_blk = 3;
  }
  return ctr_BCC_block(ctr, ctr->KX, in_tmp, 16 * num_of_blk);
}

c_fn static int ctr_BCC_init(PROV_DRBG_CTR * ctr) {
  unsigned char bltmp[48] = { 0 };
  unsigned char num_of_blk;
  memset(ctr->KX, 0, 48);
  num_of_blk = ctr->keylen == 16 ? 2 : 3;
  bltmp[(16 * 1) + 3] = 1;
  bltmp[(16 * 2) + 3] = 2;
  return ctr_BCC_block(ctr, ctr->KX, bltmp, num_of_blk * 16);
}

c_fn static int ctr_BCC_update(PROV_DRBG_CTR * ctr, const unsigned char * in, size_t inlen) {
  if (in == ((void *)0) || inlen == 0)
    return 1;
  if (ctr->bltmp_pos) {
    size_t left = 16 - ctr->bltmp_pos;
    if (inlen >= left) {
      memcpy(ctr->bltmp + ctr->bltmp_pos, in, left);
      if (!ctr_BCC_blocks(ctr, ctr->bltmp))
        return 0;
      ctr->bltmp_pos = 0;
      inlen -= left;
      in += left;
    }
  }
  for (; inlen >= 16; in += 16, inlen -= 16) {
    if (!ctr_BCC_blocks(ctr, in))
      return 0;
  }
  if (inlen > 0) {
    memcpy(ctr->bltmp + ctr->bltmp_pos, in, inlen);
    ctr->bltmp_pos += inlen;
  }
  return 1;
}

c_fn static int ctr_BCC_final(PROV_DRBG_CTR * ctr) {
  if (ctr->bltmp_pos) {
    memset(ctr->bltmp + ctr->bltmp_pos, 0, 16 - ctr->bltmp_pos);
    if (!ctr_BCC_blocks(ctr, ctr->bltmp))
      return 0;
  }
  return 1;
}

c_fn static int ctr_df(PROV_DRBG_CTR * ctr, const unsigned char * in1, size_t in1len, const unsigned char * in2, size_t in2len, const unsigned char * in3, size_t in3len) {
  static unsigned char c80 = 128;
  size_t inlen;
  unsigned char * p = ctr->bltmp;
  int outlen = 16;
  if (!ctr_BCC_init(ctr))
    return 0;
  if (in1 == ((void *)0))
    in1len = 0;
  if (in2 == ((void *)0))
    in2len = 0;
  if (in3 == ((void *)0))
    in3len = 0;
  inlen = in1len + in2len + in3len;
  *p++ = (inlen >> 24) & 255;
  *p++ = (inlen >> 16) & 255;
  *p++ = (inlen >> 8) & 255;
  *p++ = inlen & 255;
  *p++ = 0;
  *p++ = 0;
  *p++ = 0;
  *p = (unsigned char)((ctr->keylen + 16) & 255);
  ctr->bltmp_pos = 8;
  if (!ctr_BCC_update(ctr, in1, in1len) || !ctr_BCC_update(ctr, in2, in2len) || !ctr_BCC_update(ctr, in3, in3len) || !ctr_BCC_update(ctr, &c80, 1) || !ctr_BCC_final(ctr))
    return 0;
  if (!EVP_CipherInit_ex(ctr->ctx_ecb, ((void *)0), ((void *)0), ctr->KX, ((void *)0), -1))
    return 0;
  if (!EVP_CipherUpdate(ctr->ctx_ecb, ctr->KX, &outlen, ctr->KX + ctr->keylen, 16) || outlen != 16)
    return 0;
  if (!EVP_CipherUpdate(ctr->ctx_ecb, ctr->KX + 16, &outlen, ctr->KX, 16) || outlen != 16)
    return 0;
  if (ctr->keylen != 16)
    if (!EVP_CipherUpdate(ctr->ctx_ecb, ctr->KX + 32, &outlen, ctr->KX + 16, 16) || outlen != 16)
      return 0;
  return 1;
}

c_fn static int ctr_update(PROV_DRBG * drbg, const unsigned char * in1, size_t in1len, const unsigned char * in2, size_t in2len, const unsigned char * nonce, size_t noncelen) {
  PROV_DRBG_CTR * ctr = (PROV_DRBG_CTR *)drbg->data;
  int outlen = 16;
  unsigned char V_tmp[48];
  unsigned char out[48];
  unsigned char len;
  memcpy(V_tmp, ctr->V, 16);
  inc_128(ctr);
  memcpy(V_tmp + 16, ctr->V, 16);
  if (ctr->keylen == 16) {
    len = 32;
  } else {
    inc_128(ctr);
    memcpy(V_tmp + 32, ctr->V, 16);
    len = 48;
  }
  if (!EVP_CipherUpdate(ctr->ctx_ecb, out, &outlen, V_tmp, len) || outlen != len)
    return 0;
  memcpy(ctr->K, out, ctr->keylen);
  memcpy(ctr->V, out + ctr->keylen, 16);
  if (ctr->use_df) {
    if (in1 != ((void *)0) || nonce != ((void *)0) || in2 != ((void *)0))
      if (!ctr_df(ctr, in1, in1len, nonce, noncelen, in2, in2len))
        return 0;
    if (in1len)
      ctr_XOR(ctr, ctr->KX, drbg->seedlen);
  } else {
    ctr_XOR(ctr, in1, in1len);
    ctr_XOR(ctr, in2, in2len);
  }
  if (!EVP_CipherInit_ex(ctr->ctx_ecb, ((void *)0), ((void *)0), ctr->K, ((void *)0), -1) || !EVP_CipherInit_ex(ctr->ctx_ctr, ((void *)0), ((void *)0), ctr->K, ((void *)0), -1))
    return 0;
  return 1;
}

c_fn static int drbg_ctr_instantiate(PROV_DRBG * drbg, const unsigned char * entropy, size_t entropylen, const unsigned char * nonce, size_t noncelen, const unsigned char * pers, size_t perslen) {
  PROV_DRBG_CTR * ctr = (PROV_DRBG_CTR *)drbg->data;
  if (entropy == ((void *)0))
    return 0;
  memset(ctr->K, 0, (sizeof((ctr->K))));
  memset(ctr->V, 0, (sizeof((ctr->V))));
  if (!EVP_CipherInit_ex(ctr->ctx_ecb, ((void *)0), ((void *)0), ctr->K, ((void *)0), -1))
    return 0;
  inc_128(ctr);
  if (!ctr_update(drbg, entropy, entropylen, pers, perslen, nonce, noncelen))
    return 0;
  return 1;
}

c_fn static int drbg_ctr_instantiate_wrapper(void * vdrbg, unsigned int strength, int prediction_resistance, const unsigned char * pstr, size_t pstr_len, const OSSL_PARAM * params) {
  PROV_DRBG * drbg = (PROV_DRBG *)vdrbg;
  struct drbg_set_ctx_params_st p;
  int ret = 0;
  if (drbg == ((void *)0) || !drbg_ctr_set_ctx_params_decoder(params, &p))
    return 0;
  if (drbg->lock != ((void *)0) && !CRYPTO_THREAD_write_lock(drbg->lock))
    return 0;
  if (!ossl_prov_is_running() || !drbg_ctr_set_ctx_params_locked(drbg, &p))
    goto err;
  ret = ossl_prov_drbg_instantiate(drbg, strength, prediction_resistance, pstr, pstr_len);
  err:
  if (drbg->lock != ((void *)0))
    CRYPTO_THREAD_unlock(drbg->lock);
  return ret;
}

c_fn static int drbg_ctr_reseed(PROV_DRBG * drbg, const unsigned char * entropy, size_t entropylen, const unsigned char * adin, size_t adinlen) {
  PROV_DRBG_CTR * ctr = (PROV_DRBG_CTR *)drbg->data;
  if (entropy == ((void *)0))
    return 0;
  inc_128(ctr);
  if (!ctr_update(drbg, entropy, entropylen, adin, adinlen, ((void *)0), 0))
    return 0;
  return 1;
}

c_fn static int drbg_ctr_reseed_wrapper(void * vdrbg, int prediction_resistance, const unsigned char * ent, size_t ent_len, const unsigned char * adin, size_t adin_len) {
  PROV_DRBG * drbg = (PROV_DRBG *)vdrbg;
  return ossl_prov_drbg_reseed(drbg, prediction_resistance, ent, ent_len, adin, adin_len);
}

c_fn static void ctr96_inc(unsigned char * counter) {
  uint32_t n = 12;
  uint32_t c = 1;
  do {
    .-n;
    c += counter[n];
    counter[n] = (uint8_t)c;
    c >>= 8;
  } while (n);
}

c_fn static int drbg_ctr_generate(PROV_DRBG * drbg, unsigned char * out, size_t outlen, const unsigned char * adin, size_t adinlen) {
  PROV_DRBG_CTR * ctr = (PROV_DRBG_CTR *)drbg->data;
  unsigned int ctr32;
  unsigned int blocks;
  int outl;
  int buflen;
  if (adin != ((void *)0) && adinlen != 0) {
    inc_128(ctr);
    if (!ctr_update(drbg, adin, adinlen, ((void *)0), 0, ((void *)0), 0))
      return 0;
    if (ctr->use_df) {
      adin = ((void *)0);
      adinlen = 1;
    }
  } else {
    adinlen = 0;
  }
  inc_128(ctr);
  if (outlen == 0) {
    inc_128(ctr);
    if (!ctr_update(drbg, adin, adinlen, ((void *)0), 0, ((void *)0), 0))
      return 0;
    return 1;
  }
  memset(out, 0, outlen);
  do {
    if (!EVP_CipherInit_ex(ctr->ctx_ctr, ((void *)0), ((void *)0), ((void *)0), ctr->V, -1))
      return 0;
    buflen = outlen > (1U << 30) ? (1 << 30) : (int)outlen;
    blocks = (buflen + 15) / 16;
    ctr32 = __c_stmt_expr({ uint32_t ret_ = (*(const uint32_t *)(ctr->V + 12)); __asm__("bswapl %0" : "+r"(ret_) : ); ret_; }) + blocks;
    if (ctr32 < blocks) {
      if (ctr32 != 0) {
        blocks -= ctr32;
        buflen = blocks * 16;
        ctr32 = 0;
      }
      ctr96_inc(ctr->V);
    }
    *(uint32_t *)(ctr->V + 12) = __c_stmt_expr({ uint32_t ret_ = (ctr32); __asm__("bswapl %0" : "+r"(ret_) : ); ret_; });
    if (!EVP_CipherUpdate(ctr->ctx_ctr, out, &outl, out, buflen) || outl != buflen)
      return 0;
    out += buflen;
    outlen -= buflen;
  } while (outlen);
  if (!ctr_update(drbg, adin, adinlen, ((void *)0), 0, ((void *)0), 0))
    return 0;
  return 1;
}

c_fn static int drbg_ctr_generate_wrapper(void * vdrbg, unsigned char * out, size_t outlen, unsigned int strength, int prediction_resistance, const unsigned char * adin, size_t adin_len) {
  PROV_DRBG * drbg = (PROV_DRBG *)vdrbg;
  return ossl_prov_drbg_generate(drbg, out, outlen, strength, prediction_resistance, adin, adin_len);
}

c_fn static int drbg_ctr_uninstantiate(PROV_DRBG * drbg) {
  PROV_DRBG_CTR * ctr = (PROV_DRBG_CTR *)drbg->data;
  OPENSSL_cleanse(ctr->K, (sizeof((ctr->K))));
  OPENSSL_cleanse(ctr->V, (sizeof((ctr->V))));
  OPENSSL_cleanse(ctr->bltmp, (sizeof((ctr->bltmp))));
  OPENSSL_cleanse(ctr->KX, (sizeof((ctr->KX))));
  ctr->bltmp_pos = 0;
  return ossl_prov_drbg_uninstantiate(drbg);
}

c_fn static int drbg_ctr_uninstantiate_wrapper(void * vdrbg) {
  PROV_DRBG * drbg = (PROV_DRBG *)vdrbg;
  int ret;
  if (drbg->lock != ((void *)0) && !CRYPTO_THREAD_write_lock(drbg->lock))
    return 0;
  ret = drbg_ctr_uninstantiate(drbg);
  if (drbg->lock != ((void *)0))
    CRYPTO_THREAD_unlock(drbg->lock);
  return ret;
}

c_fn static int drbg_ctr_verify_zeroization(void * vdrbg) {
  PROV_DRBG * drbg = (PROV_DRBG *)vdrbg;
  PROV_DRBG_CTR * ctr = (PROV_DRBG_CTR *)drbg->data;
  int ret = 0;
  if (drbg->lock != ((void *)0) && !CRYPTO_THREAD_read_lock(drbg->lock))
    return 0;
  {
    size_t i;
    for (i = 0; i < ((sizeof((ctr->K))) / (sizeof(((ctr->K)[0])))); i++)
      if ((ctr->K)[i] != 0)
        goto err;
  }
  ;
  {
    size_t i;
    for (i = 0; i < ((sizeof((ctr->V))) / (sizeof(((ctr->V)[0])))); i++)
      if ((ctr->V)[i] != 0)
        goto err;
  }
  ;
  {
    size_t i;
    for (i = 0; i < ((sizeof((ctr->bltmp))) / (sizeof(((ctr->bltmp)[0])))); i++)
      if ((ctr->bltmp)[i] != 0)
        goto err;
  }
  ;
  {
    size_t i;
    for (i = 0; i < ((sizeof((ctr->KX))) / (sizeof(((ctr->KX)[0])))); i++)
      if ((ctr->KX)[i] != 0)
        goto err;
  }
  ;
  if (ctr->bltmp_pos != 0)
    goto err;
  ret = 1;
  err:
  if (drbg->lock != ((void *)0))
    CRYPTO_THREAD_unlock(drbg->lock);
  return ret;
}

c_fn static int drbg_ctr_init_lengths(PROV_DRBG * drbg) {
  PROV_DRBG_CTR * ctr = (PROV_DRBG_CTR *)drbg->data;
  int res = 1;
  drbg->max_request = 1 << 16;
  if (ctr->use_df) {
    drbg->min_entropylen = 0;
    drbg->max_entropylen = (2147483647);
    drbg->min_noncelen = 0;
    drbg->max_noncelen = (2147483647);
    drbg->max_perslen = (2147483647);
    drbg->max_adinlen = (2147483647);
    if (ctr->keylen > 0) {
      drbg->min_entropylen = ctr->keylen;
      drbg->min_noncelen = drbg->min_entropylen / 2;
    }
  } else {
    const size_t len = ctr->keylen > 0 ? drbg->seedlen : (2147483647);
    drbg->min_entropylen = len;
    drbg->max_entropylen = len;
    drbg->min_noncelen = 0;
    drbg->max_noncelen = 0;
    drbg->max_perslen = len;
    drbg->max_adinlen = len;
  }
  return res;
}

c_fn static int drbg_ctr_init(PROV_DRBG * drbg) {
  PROV_DRBG_CTR * ctr = (PROV_DRBG_CTR *)drbg->data;
  size_t keylen;
  if (ctr->cipher_ctr == ((void *)0)) {
    (ERR_new(), ERR_set_debug("providers/implementations/rands/drbg_ctr.c", 578, __func__), ERR_set_error)((57), (155), ((void *)0));
    return 0;
  }
  ctr->keylen = keylen = EVP_CIPHER_get_key_length(ctr->cipher_ctr);
  if (ctr->ctx_ecb == ((void *)0))
    ctr->ctx_ecb = EVP_CIPHER_CTX_new();
  if (ctr->ctx_ctr == ((void *)0))
    ctr->ctx_ctr = EVP_CIPHER_CTX_new();
  if (ctr->ctx_ecb == ((void *)0) || ctr->ctx_ctr == ((void *)0)) {
    (ERR_new(), ERR_set_debug("providers/implementations/rands/drbg_ctr.c", 587, __func__), ERR_set_error)((57), ((6 | (2 << 18L))), ((void *)0));
    goto err;
  }
  if (!EVP_CipherInit_ex(ctr->ctx_ecb, ctr->cipher_ecb, ((void *)0), ((void *)0), ((void *)0), 1) || !EVP_CipherInit_ex(ctr->ctx_ctr, ctr->cipher_ctr, ((void *)0), ((void *)0), ((void *)0), 1)) {
    (ERR_new(), ERR_set_debug("providers/implementations/rands/drbg_ctr.c", 595, __func__), ERR_set_error)((57), (208), ((void *)0));
    goto err;
  }
  drbg->strength = (unsigned int)(keylen * 8);
  drbg->seedlen = keylen + 16;
  if (ctr->use_df) {
    static const unsigned char df_key[32] = {
      0, 1, 2, 3, 4, 5, 6, 7,
      8, 9, 10, 11, 12, 13, 14, 15,
      16, 17, 18, 19, 20, 21, 22, 23,
      24, 25, 26, 27, 28, 29, 30, 31
    };
    if (ctr->ctx_df == ((void *)0))
      ctr->ctx_df = EVP_CIPHER_CTX_new();
    if (ctr->ctx_df == ((void *)0)) {
      (ERR_new(), ERR_set_debug("providers/implementations/rands/drbg_ctr.c", 626, __func__), ERR_set_error)((57), ((6 | (2 << 18L))), ((void *)0));
      goto err;
    }
    if (!EVP_CipherInit_ex(ctr->ctx_df, ctr->cipher_ecb, ((void *)0), df_key, ((void *)0), 1)) {
      (ERR_new(), ERR_set_debug("providers/implementations/rands/drbg_ctr.c", 632, __func__), ERR_set_error)((57), (205), ((void *)0));
      goto err;
    }
  }
  return drbg_ctr_init_lengths(drbg);
  err:
  EVP_CIPHER_CTX_free(ctr->ctx_ecb);
  EVP_CIPHER_CTX_free(ctr->ctx_ctr);
  ctr->ctx_ecb = ctr->ctx_ctr = ((void *)0);
  return 0;
}

c_fn static int drbg_ctr_new(PROV_DRBG * drbg) {
  PROV_DRBG_CTR * ctr;
  ctr = CRYPTO_secure_zalloc((sizeof((*ctr))), "providers/implementations/rands/drbg_ctr.c", 649);
  if (ctr == ((void *)0))
    return 0;
  ctr->use_df = 1;
  drbg->data = ctr;
  return drbg_ctr_init_lengths(drbg);
}

c_fn static void * drbg_ctr_new_wrapper(void * provctx, void * parent, const OSSL_DISPATCH * parent_dispatch) {
  return ossl_rand_drbg_new(provctx, parent, parent_dispatch, &drbg_ctr_new, &drbg_ctr_free, &drbg_ctr_instantiate, &drbg_ctr_uninstantiate, &drbg_ctr_reseed, &drbg_ctr_generate);
}

c_fn static void drbg_ctr_free(void * vdrbg) {
  PROV_DRBG * drbg = (PROV_DRBG *)vdrbg;
  PROV_DRBG_CTR * ctr;
  if (drbg != ((void *)0) && (ctr = (PROV_DRBG_CTR *)drbg->data) != ((void *)0)) {
    EVP_CIPHER_CTX_free(ctr->ctx_ecb);
    EVP_CIPHER_CTX_free(ctr->ctx_ctr);
    EVP_CIPHER_CTX_free(ctr->ctx_df);
    EVP_CIPHER_free(ctr->cipher_ecb);
    EVP_CIPHER_free(ctr->cipher_ctr);
    CRYPTO_secure_clear_free(ctr, (sizeof((*ctr))), "providers/implementations/rands/drbg_ctr.c", 686);
  }
  ossl_rand_drbg_free(drbg);
}

c_fn static int drbg_ctr_get_ctx_params(void * vdrbg, OSSL_PARAM * params) {
  PROV_DRBG * drbg = (PROV_DRBG *)vdrbg;
  PROV_DRBG_CTR * ctr;
  struct drbg_get_ctx_params_st p;
  int ret = 0;
  int complete = 0;
  if (drbg == ((void *)0) || !drbg_ctr_get_ctx_params_decoder(params, &p))
    return 0;
  if (!ossl_drbg_get_ctx_params_no_lock(drbg, &p, params, &complete))
    return 0;
  if (complete)
    return 1;
  ctr = (PROV_DRBG_CTR *)drbg->data;
  if (drbg->lock != ((void *)0) && !CRYPTO_THREAD_read_lock(drbg->lock))
    return 0;
  if (p.df != ((void *)0) && !OSSL_PARAM_set_int(p.df, ctr->use_df))
    goto err;
  if (p.cipher != ((void *)0)) {
    if (ctr->cipher_ctr == ((void *)0) || !OSSL_PARAM_set_utf8_string(p.cipher, EVP_CIPHER_get0_name(ctr->cipher_ctr)))
      goto err;
  }
  ret = ossl_drbg_get_ctx_params(drbg, &p);
  err:
  if (drbg->lock != ((void *)0))
    CRYPTO_THREAD_unlock(drbg->lock);
  return ret;
}

c_fn static const OSSL_PARAM * drbg_ctr_gettable_ctx_params(void * vctx, void * provctx) {
  return drbg_ctr_get_ctx_params_list;
}

c_fn static int drbg_ctr_set_ctx_params_locked(PROV_DRBG * ctx, const struct drbg_set_ctx_params_st * p) {
  PROV_DRBG_CTR * ctr = (PROV_DRBG_CTR *)ctx->data;
  OSSL_LIB_CTX * libctx = ossl_prov_ctx_get0_libctx((ctx->provctx));
  char * ecb;
  const char * propquery = ((void *)0);
  int i;
  int cipher_init = 0;
  if (p->df != ((void *)0) && OSSL_PARAM_get_int(p->df, &i)) {
    ctr->use_df = i != 0;
    cipher_init = 1;
  }
  propquery = "provider=default";
  if (p->propq != ((void *)0) && p->propq->data_type == 4)
    propquery = (const char *)p->propq->data;
  if (p->cipher != ((void *)0)) {
    const char * base = (const char *)p->cipher->data;
    size_t ctr_str_len = (sizeof(("CTR"))) - 1;
    size_t ecb_str_len = (sizeof(("ECB"))) - 1;
    if (p->cipher->data_type != 4 || p->cipher->data_size < ctr_str_len) {
      return 0;
    }
    if (OPENSSL_strcasecmp("CTR", base + p->cipher->data_size - ctr_str_len) != 0) {
      (ERR_new(), ERR_set_debug("providers/implementations/rands/drbg_ctr.c", 768, __func__), ERR_set_error)((57), (206), ((void *)0));
      return 0;
    }
    if ((ecb = CRYPTO_strndup(base, p->cipher->data_size, "providers/implementations/rands/drbg_ctr.c", 771)) == ((void *)0)) {
      return 0;
    }
    strcpy(ecb + p->cipher->data_size - ecb_str_len, "ECB");
    EVP_CIPHER_free(ctr->cipher_ecb);
    EVP_CIPHER_free(ctr->cipher_ctr);
    ctr->cipher_ctr = ((void *)0);
    ctr->cipher_ecb = ((void *)0);
    ctr->cipher_ctr = EVP_CIPHER_fetch(libctx, base, propquery);
    ctr->cipher_ecb = EVP_CIPHER_fetch(libctx, ecb, propquery);
    CRYPTO_free(ecb, "providers/implementations/rands/drbg_ctr.c", 785);
    if (ctr->cipher_ctr == ((void *)0) || ctr->cipher_ecb == ((void *)0)) {
      (ERR_new(), ERR_set_debug("providers/implementations/rands/drbg_ctr.c", 787, __func__), ERR_set_error)((57), (207), ((void *)0));
      return 0;
    }
    cipher_init = 1;
  }
  if (cipher_init && !drbg_ctr_init(ctx))
    return 0;
  return ossl_drbg_set_ctx_params(ctx, p);
}

c_fn static int drbg_ctr_set_ctx_params(void * vctx, const OSSL_PARAM * params) {
  PROV_DRBG * drbg = (PROV_DRBG *)vctx;
  struct drbg_set_ctx_params_st p;
  int ret;
  if (drbg == ((void *)0) || !drbg_ctr_set_ctx_params_decoder(params, &p))
    return 0;
  if (drbg->lock != ((void *)0) && !CRYPTO_THREAD_write_lock(drbg->lock))
    return 0;
  ret = drbg_ctr_set_ctx_params_locked(drbg, &p);
  if (drbg->lock != ((void *)0))
    CRYPTO_THREAD_unlock(drbg->lock);
  return ret;
}

c_fn static const OSSL_PARAM * drbg_ctr_settable_ctx_params(void * vctx, void * provctx) {
  return drbg_ctr_set_ctx_params_list;
}

c_global const OSSL_DISPATCH ossl_drbg_ctr_functions[17] = {
  { 1, (void (*)(void))drbg_ctr_new_wrapper }, { 2, (void (*)(void))drbg_ctr_free }, { 3, (void (*)(void))drbg_ctr_instantiate_wrapper }, { 4, (void (*)(void))drbg_ctr_uninstantiate_wrapper }, { 5, (void (*)(void))drbg_ctr_generate_wrapper }, { 6, (void (*)(void))drbg_ctr_reseed_wrapper }, { 8, (void (*)(void))ossl_drbg_enable_locking }, { 9, (void (*)(void))ossl_drbg_lock },
  { 10, (void (*)(void))ossl_drbg_unlock }, { 13, (void (*)(void))drbg_ctr_settable_ctx_params }, { 16, (void (*)(void))drbg_ctr_set_ctx_params }, { 12, (void (*)(void))drbg_ctr_gettable_ctx_params }, { 15, (void (*)(void))drbg_ctr_get_ctx_params }, { 17, (void (*)(void))drbg_ctr_verify_zeroization }, { 18, (void (*)(void))ossl_drbg_get_seed }, { 19, (void (*)(void))ossl_drbg_clear_seed },
  { 0, ((void *)0) }
};

c_tu_end sourceTU

end OpenSSL.ProvidersImplementationsRands.DrbgCtr
