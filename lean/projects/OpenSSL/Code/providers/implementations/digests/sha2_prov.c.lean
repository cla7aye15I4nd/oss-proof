import C99.DSL

set_option maxRecDepth 2000000
set_option maxHeartbeats 0

namespace OpenSSL.ProvidersImplementationsDigests.Sha2Prov

open C99

c_tu_begin sourceTU "providers/implementations/digests/sha2_prov.c"


c_typedef unsigned int __uint32_t;

c_typedef unsigned long __uint64_t;

c_typedef __uint32_t uint32_t;

c_typedef __uint64_t uint64_t;

c_typedef unsigned long size_t;

c_fn static inline __uint32_t __uint32_identity(__uint32_t __x) {
  return __x;
}

c_fn static inline __uint64_t __uint64_identity(__uint64_t __x) {
  return __x;
}

c_pp "extern void * memcpy(void *restrict, const void *restrict, size_t) __attribute__((nothrow, nonnull(1, 2)));"
c_proto extern void * memcpy(void * __dest, const void * __src, size_t __n);

c_pp "extern void * memset(void *, int, size_t) __attribute__((nothrow, nonnull(1)));"
c_proto extern void * memset(void * __s, int __c, size_t __n);

c_pp "extern int memcmp(const void *, const void *, size_t) __attribute__((nothrow, pure, nonnull(1, 2)));"
c_proto extern int memcmp(const void * __s1, const void * __s2, size_t __n);

c_pp "extern int strcmp(const char *, const char *) __attribute__((nothrow, pure, nonnull(1, 2)));"
c_proto extern int strcmp(const char * __s1, const char * __s2);

c_pp "__attribute__((unused))"
c_fn static inline unsigned char * OPENSSL_store_u32_le(unsigned char * out, uint32_t val) {
  uint32_t t = __uint32_identity(val);
  memcpy(out, (unsigned char *)&t, 4);
  return out + 4;
}

c_pp "__attribute__((unused))"
c_fn static inline unsigned char * OPENSSL_store_u64_le(unsigned char * out, uint64_t val) {
  uint64_t t = __uint64_identity(val);
  memcpy(out, (unsigned char *)&t, 8);
  return out + 8;
}

c_pp "__attribute__((unused))"
c_fn static inline const unsigned char * OPENSSL_load_u32_le(uint32_t * val, const unsigned char * in) {
  uint32_t t;
  memcpy((unsigned char *)&t, in, 4);
  *val = __uint32_identity(t);
  return in + 4;
}

c_pp "__attribute__((unused))"
c_fn static inline const unsigned char * OPENSSL_load_u64_le(uint64_t * val, const unsigned char * in) {
  uint64_t t;
  memcpy((unsigned char *)&t, in, 8);
  *val = __uint64_identity(t);
  return in + 8;
}

c_fwd struct ossl_dispatch_st;

c_typedef struct ossl_dispatch_st OSSL_DISPATCH;

c_fwd struct ossl_param_st;

c_typedef struct ossl_param_st OSSL_PARAM;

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

c_pp "void * CRYPTO_malloc(size_t, const char *, int) __attribute__((malloc));"
c_proto void * CRYPTO_malloc(size_t num, const char * file, int line);

c_pp "void * CRYPTO_zalloc(size_t, const char *, int) __attribute__((malloc));"
c_proto void * CRYPTO_zalloc(size_t num, const char * file, int line);

c_proto void CRYPTO_clear_free(void * ptr, size_t num, const char * file, int line);

c_proto int OSSL_PARAM_is_internal_name(const void * ptr);

c_typedef_fn void * OSSL_FUNC_digest_newctx_fn(void *);

c_typedef_fn int OSSL_FUNC_digest_init_fn(void *, const OSSL_PARAM *);

c_typedef_fn int OSSL_FUNC_digest_final_fn(void *, unsigned char *, size_t *, size_t);

c_typedef_fn void OSSL_FUNC_digest_freectx_fn(void *);

c_typedef_fn void * OSSL_FUNC_digest_dupctx_fn(void *);

c_typedef_fn int OSSL_FUNC_digest_get_params_fn(OSSL_PARAM *);

c_proto void ERR_new(void);

c_proto void ERR_set_debug(const char * file, int line, const char * func);

c_proto void ERR_set_error(int lib, int reason, const char * fmt, ...);

c_typedef unsigned int SHA_LONG;

c_struct SHAstate_st {
  SHA_LONG h0;
  SHA_LONG h1;
  SHA_LONG h2;
  SHA_LONG h3;
  SHA_LONG h4;
  SHA_LONG Nl;
  SHA_LONG Nh;
  SHA_LONG data[16];
  unsigned int num;
};

c_typedef struct SHAstate_st SHA_CTX;

c_proto extern int SHA1_Init(SHA_CTX * c);

c_proto extern int SHA1_Final(unsigned char * md, SHA_CTX * c);

c_struct SHA256state_st {
  SHA_LONG h[8];
  SHA_LONG Nl;
  SHA_LONG Nh;
  SHA_LONG data[16];
  unsigned int num;
  unsigned int md_len;
};

c_typedef struct SHA256state_st SHA256_CTX;

c_proto extern int SHA224_Init(SHA256_CTX * c);

c_proto extern int SHA224_Final(unsigned char * md, SHA256_CTX * c);

c_proto extern int SHA256_Init(SHA256_CTX * c);

c_proto extern int SHA256_Final(unsigned char * md, SHA256_CTX * c);

c_typedef unsigned long long SHA_LONG64;

c_struct SHA512state_st {
  SHA_LONG64 h[8];
  SHA_LONG64 Nl;
  SHA_LONG64 Nh;
  union {
    SHA_LONG64 d[16];
    unsigned char p[128];
  } u;
  unsigned int num;
  unsigned int md_len;
};

c_typedef struct SHA512state_st SHA512_CTX;

c_proto extern int SHA384_Init(SHA512_CTX * c);

c_proto extern int SHA384_Final(unsigned char * md, SHA512_CTX * c);

c_proto extern int SHA512_Init(SHA512_CTX * c);

c_proto extern int SHA512_Final(unsigned char * md, SHA512_CTX * c);

c_global extern const char *const OSSL_DIGEST_PARAM_ssl3_ms;

c_proto int ossl_prov_is_running(void);

c_proto const OSSL_PARAM * ossl_digest_default_gettable_params(void * provctx);

c_proto int ossl_digest_default_get_params(OSSL_PARAM * params, size_t blksz, size_t paramsz, unsigned long flags);

c_proto int ossl_sha256_192_init(SHA256_CTX * c);

c_proto int sha512_224_init(SHA512_CTX * arg0);

c_proto int sha512_256_init(SHA512_CTX * arg0);

c_proto int ossl_sha1_ctrl(SHA_CTX * ctx, int cmd, int mslen, void * ms);

c_pp "__attribute__((unused))"
c_global static const OSSL_PARAM sha1_set_ctx_params_list[2] = { { (("ssl3-ms")), (5), ((((void *)0))), (0), ((size_t)-1) }, { ((void *)0), 0, ((void *)0), 0, 0 } };

c_struct sha1_set_ctx_params_st {
  OSSL_PARAM * ssl3_ms;
};

c_pp "__attribute__((unused))"
c_fn static int sha1_set_ctx_params_decoder(const OSSL_PARAM * p, struct sha1_set_ctx_params_st * r) {
  const char * s;
  memset(r, 0, (sizeof((*r))));
  if (p != ((void *)0))
    for (; (s = p->key) != ((void *)0); p++) {
      if (OSSL_PARAM_is_internal_name(s))
        switch (s == OSSL_DIGEST_PARAM_ssl3_ms ? 3698 : -1) {
        default:
          break;
        case 3698:
          goto ossl_digest_param_ssl3_ms;
        }
      if (__builtin_expect(!!(strcmp("ssl3-ms", s + 0) == 0), 1)) {
        ossl_digest_param_ssl3_ms:
        if (__builtin_expect(!!(r->ssl3_ms != ((void *)0)), 0)) {
          (ERR_new(), ERR_set_debug("./providers/implementations/digests/sha2_prov.inc", 55, __func__), ERR_set_error)(57, 252, "param %s is repeated", s);
          return 0;
        }
        r->ssl3_ms = (OSSL_PARAM *)p;
      }
    }
  return 1;
}

c_proto extern int SHA1_Update_thunk(void * ctx, const unsigned char * data, size_t sz);

c_proto extern int SHA256_Update_thunk(void * ctx, const unsigned char * data, size_t sz);

c_proto extern int SHA512_Update_thunk(void * ctx, const unsigned char * data, size_t sz);

c_fn static int sha1_set_ctx_params(void * vctx, const OSSL_PARAM * params) {
  struct sha1_set_ctx_params_st p;
  SHA_CTX * ctx = (SHA_CTX *)vctx;
  if (__builtin_expect(!!(ctx == ((void *)0) || !sha1_set_ctx_params_decoder(params, &p)), 0))
    return 0;
  if (p.ssl3_ms != ((void *)0))
    return ossl_sha1_ctrl(ctx, 29, (int)p.ssl3_ms->data_size, p.ssl3_ms->data);
  return 1;
}

c_fn static const OSSL_PARAM * sha1_settable_ctx_params(void * ctx, void * provctx) {
  return sha1_set_ctx_params_list;
}

c_global static const unsigned char sha256magic[9] = "SHA256v1";

c_fn static int SHA256_Serialize(SHA256_CTX * c, unsigned char * out, size_t * outlen) {
  unsigned char * p;
  unsigned long i;
  if (out == ((void *)0)) {
    if (outlen == ((void *)0))
      return 0;
    *outlen = (((sizeof((sha256magic))) - 1) + (sizeof(uint32_t)) + (sizeof(uint32_t)) + (sizeof(uint32_t)) * 8 + (sizeof(uint32_t)) * 2 + (sizeof(uint32_t)) * 16);
    return 1;
  }
  if (outlen != ((void *)0) && *outlen < (((sizeof((sha256magic))) - 1) + (sizeof(uint32_t)) + (sizeof(uint32_t)) + (sizeof(uint32_t)) * 8 + (sizeof(uint32_t)) * 2 + (sizeof(uint32_t)) * 16))
    return 0;
  p = out;
  memcpy(p, sha256magic, ((sizeof((sha256magic))) - 1));
  p += ((sizeof((sha256magic))) - 1);
  p = OPENSSL_store_u32_le(p, c->md_len);
  p = OPENSSL_store_u32_le(p, c->num);
  for (i = 0; i < (sizeof((c->h))) / (sizeof(SHA_LONG)); i++)
    p = OPENSSL_store_u32_le(p, c->h[i]);
  p = OPENSSL_store_u32_le(p, c->Nl);
  p = OPENSSL_store_u32_le(p, c->Nh);
  for (i = 0; i < 16; i++)
    p = OPENSSL_store_u32_le(p, c->data[i]);
  if (outlen != ((void *)0))
    *outlen = (((sizeof((sha256magic))) - 1) + (sizeof(uint32_t)) + (sizeof(uint32_t)) + (sizeof(uint32_t)) * 8 + (sizeof(uint32_t)) * 2 + (sizeof(uint32_t)) * 16);
  return 1;
}

c_fn static int SHA256_Deserialize(SHA256_CTX * c, const unsigned char * in, size_t inlen) {
  const unsigned char * p;
  uint32_t val;
  unsigned long i;
  if (c == ((void *)0) || in == ((void *)0) || inlen != (((sizeof((sha256magic))) - 1) + (sizeof(uint32_t)) + (sizeof(uint32_t)) + (sizeof(uint32_t)) * 8 + (sizeof(uint32_t)) * 2 + (sizeof(uint32_t)) * 16))
    return 0;
  if (memcmp(in, sha256magic, ((sizeof((sha256magic))) - 1)) != 0)
    return 0;
  p = in + ((sizeof((sha256magic))) - 1);
  p = OPENSSL_load_u32_le(&val, p);
  if ((unsigned int)val != c->md_len) {
    return 0;
  }
  p = OPENSSL_load_u32_le(&val, p);
  if (val >= (sizeof((c->data))))
    return 0;
  c->num = (unsigned int)val;
  for (i = 0; i < ((sizeof((c->h))) / (sizeof(SHA_LONG))); i++) {
    p = OPENSSL_load_u32_le(&val, p);
    c->h[i] = (SHA_LONG)val;
  }
  p = OPENSSL_load_u32_le(&val, p);
  c->Nl = (SHA_LONG)val;
  p = OPENSSL_load_u32_le(&val, p);
  c->Nh = (SHA_LONG)val;
  for (i = 0; i < 16; i++) {
    p = OPENSSL_load_u32_le(&val, p);
    c->data[i] = (SHA_LONG)val;
  }
  return 1;
}

c_global static const unsigned char sha512magic[9] = "SHA512v1";

c_fn static int SHA512_Serialize(SHA512_CTX * c, unsigned char * out, size_t * outlen) {
  unsigned char * p;
  unsigned long i;
  if (out == ((void *)0)) {
    if (outlen == ((void *)0))
      return 0;
    *outlen = (((sizeof((sha512magic))) - 1) + (sizeof(uint32_t)) + (sizeof(uint32_t)) + (sizeof(uint64_t)) * 8 + (sizeof(uint64_t)) * 2 + (16 * 8));
    return 1;
  }
  if (outlen != ((void *)0) && *outlen < (((sizeof((sha512magic))) - 1) + (sizeof(uint32_t)) + (sizeof(uint32_t)) + (sizeof(uint64_t)) * 8 + (sizeof(uint64_t)) * 2 + (16 * 8)))
    return 0;
  p = out;
  memcpy(p, sha512magic, ((sizeof((sha512magic))) - 1));
  p += ((sizeof((sha512magic))) - 1);
  p = OPENSSL_store_u32_le(p, c->md_len);
  p = OPENSSL_store_u32_le(p, c->num);
  for (i = 0; i < (sizeof((c->h))) / (sizeof(SHA_LONG64)); i++)
    p = OPENSSL_store_u64_le(p, c->h[i]);
  p = OPENSSL_store_u64_le(p, c->Nl);
  p = OPENSSL_store_u64_le(p, c->Nh);
  memcpy(p, c->u.p, (16 * 8));
  p += (16 * 8);
  if (outlen != ((void *)0))
    *outlen = (((sizeof((sha512magic))) - 1) + (sizeof(uint32_t)) + (sizeof(uint32_t)) + (sizeof(uint64_t)) * 8 + (sizeof(uint64_t)) * 2 + (16 * 8));
  return 1;
}

c_fn static int SHA512_Deserialize(SHA512_CTX * c, const unsigned char * in, size_t inlen) {
  const unsigned char * p;
  uint32_t val32;
  uint64_t val;
  unsigned long i;
  if (c == ((void *)0) || in == ((void *)0) || inlen != (((sizeof((sha512magic))) - 1) + (sizeof(uint32_t)) + (sizeof(uint32_t)) + (sizeof(uint64_t)) * 8 + (sizeof(uint64_t)) * 2 + (16 * 8)))
    return 0;
  if (memcmp(in, sha512magic, ((sizeof((sha512magic))) - 1)) != 0)
    return 0;
  p = in + ((sizeof((sha512magic))) - 1);
  p = OPENSSL_load_u32_le(&val32, p);
  if ((unsigned int)val32 != c->md_len)
    return 0;
  p = OPENSSL_load_u32_le(&val32, p);
  if (val32 >= (sizeof((c->u.d))))
    return 0;
  c->num = (unsigned int)val32;
  for (i = 0; i < ((sizeof((c->h))) / (sizeof(SHA_LONG64))); i++) {
    p = OPENSSL_load_u64_le(&val, p);
    c->h[i] = (SHA_LONG64)val;
  }
  p = OPENSSL_load_u64_le(&val, p);
  c->Nl = (SHA_LONG64)val;
  p = OPENSSL_load_u64_le(&val, p);
  c->Nh = (SHA_LONG64)val;
  memcpy(c->u.p, p, (16 * 8));
  p += (16 * 8);
  return 1;
}

c_proto static int sha1_internal_init(void * arg0, const OSSL_PARAM * arg1);

c_fn static int sha1_internal_init(void * ctx, const OSSL_PARAM * params) {
  return ossl_prov_is_running() && SHA1_Init(ctx) && sha1_set_ctx_params(ctx, params);
}

c_proto static void * sha1_newctx(void * arg0);

c_proto static void sha1_freectx(void * arg0);

c_proto static void * sha1_dupctx(void * arg0);

c_fn static void * sha1_newctx(void * prov_ctx) {
  if (!ossl_prov_is_running())
    return ((void *)0);
  return CRYPTO_zalloc((sizeof(SHA_CTX)), "providers/implementations/digests/sha2_prov.c", 287);
}

c_fn static void sha1_freectx(void * vctx) {
  SHA_CTX * ctx = (SHA_CTX *)vctx;
  CRYPTO_clear_free(ctx, (sizeof((*ctx))), "providers/implementations/digests/sha2_prov.c", 287);
}

c_fn static void * sha1_dupctx(void * ctx) {
  SHA_CTX * in = (SHA_CTX *)ctx;
  SHA_CTX * ret = ossl_prov_is_running() ? CRYPTO_malloc((sizeof((*ret))), "providers/implementations/digests/sha2_prov.c", 287) : ((void *)0);
  if (ret != ((void *)0))
    *ret = *in;
  return ret;
}

c_fn static void sha1_copyctx(void * voutctx, void * vinctx) {
  SHA_CTX * outctx = (SHA_CTX *)voutctx;
  SHA_CTX * inctx = (SHA_CTX *)vinctx;
  *outctx = *inctx;
}

c_proto static int sha1_internal_final(void * arg0, unsigned char * arg1, size_t * arg2, size_t arg3);

c_fn static int sha1_internal_final(void * ctx, unsigned char * out, size_t * outl, size_t outsz) {
  if (ossl_prov_is_running() && outsz >= 20 && SHA1_Final(out, ctx)) {
    *outl = 20;
    return 1;
  }
  return 0;
}

c_proto static int sha1_get_params(OSSL_PARAM * arg0);

c_fn static int sha1_get_params(OSSL_PARAM * params) {
  return ossl_digest_default_get_params(params, (16 * 4), 20, 2);
}

c_global const OSSL_DISPATCH ossl_sha1_functions[12] = {
  { 1, (void (*)(void))sha1_newctx }, { 3, (void (*)(void))SHA1_Update_thunk }, { 4, (void (*)(void))sha1_internal_final }, { 6, (void (*)(void))sha1_freectx }, { 7, (void (*)(void))sha1_dupctx }, { 15, (void (*)(void))sha1_copyctx }, { 8, (void (*)(void))sha1_get_params }, { 11, (void (*)(void))ossl_digest_default_gettable_params },
  { 2, (void (*)(void))sha1_internal_init }, { 12, (void (*)(void))sha1_settable_ctx_params }, { 9, (void (*)(void))sha1_set_ctx_params }, { 0, ((void *)0) }
};

c_proto static int sha224_internal_init(void * arg0, const OSSL_PARAM * arg1);

c_fn static int sha224_internal_init(void * ctx, const OSSL_PARAM * params) {
  return ossl_prov_is_running() && SHA224_Init(ctx);
}

c_proto static void * sha224_newctx(void * arg0);

c_proto static void sha224_freectx(void * arg0);

c_proto static void * sha224_dupctx(void * arg0);

c_fn static void * sha224_newctx(void * prov_ctx) {
  if (!ossl_prov_is_running())
    return ((void *)0);
  return CRYPTO_zalloc((sizeof(SHA256_CTX)), "providers/implementations/digests/sha2_prov.c", 294);
}

c_fn static void sha224_freectx(void * vctx) {
  SHA256_CTX * ctx = (SHA256_CTX *)vctx;
  CRYPTO_clear_free(ctx, (sizeof((*ctx))), "providers/implementations/digests/sha2_prov.c", 294);
}

c_fn static void * sha224_dupctx(void * ctx) {
  SHA256_CTX * in = (SHA256_CTX *)ctx;
  SHA256_CTX * ret = ossl_prov_is_running() ? CRYPTO_malloc((sizeof((*ret))), "providers/implementations/digests/sha2_prov.c", 294) : ((void *)0);
  if (ret != ((void *)0))
    *ret = *in;
  return ret;
}

c_fn static void sha224_copyctx(void * voutctx, void * vinctx) {
  SHA256_CTX * outctx = (SHA256_CTX *)voutctx;
  SHA256_CTX * inctx = (SHA256_CTX *)vinctx;
  *outctx = *inctx;
}

c_proto static int sha224_internal_final(void * arg0, unsigned char * arg1, size_t * arg2, size_t arg3);

c_fn static int sha224_internal_final(void * ctx, unsigned char * out, size_t * outl, size_t outsz) {
  if (ossl_prov_is_running() && outsz >= 28 && SHA224_Final(out, ctx)) {
    *outl = 28;
    return 1;
  }
  return 0;
}

c_proto static int sha224_get_params(OSSL_PARAM * arg0);

c_fn static int sha224_get_params(OSSL_PARAM * params) {
  return ossl_digest_default_get_params(params, (16 * 4), 28, 2);
}

c_global const OSSL_DISPATCH ossl_sha224_functions[12] = {
  { 1, (void (*)(void))sha224_newctx }, { 3, (void (*)(void))SHA256_Update_thunk }, { 4, (void (*)(void))sha224_internal_final }, { 6, (void (*)(void))sha224_freectx }, { 7, (void (*)(void))sha224_dupctx }, { 15, (void (*)(void))sha224_copyctx }, { 8, (void (*)(void))sha224_get_params }, { 11, (void (*)(void))ossl_digest_default_gettable_params },
  { 2, (void (*)(void))sha224_internal_init }, { 16, (void (*)(void))SHA256_Serialize }, { 17, (void (*)(void))SHA256_Deserialize }, { 0, ((void *)0) }
};

c_proto static int sha256_internal_init(void * arg0, const OSSL_PARAM * arg1);

c_fn static int sha256_internal_init(void * ctx, const OSSL_PARAM * params) {
  return ossl_prov_is_running() && SHA256_Init(ctx);
}

c_proto static void * sha256_newctx(void * arg0);

c_proto static void sha256_freectx(void * arg0);

c_proto static void * sha256_dupctx(void * arg0);

c_fn static void * sha256_newctx(void * prov_ctx) {
  if (!ossl_prov_is_running())
    return ((void *)0);
  return CRYPTO_zalloc((sizeof(SHA256_CTX)), "providers/implementations/digests/sha2_prov.c", 301);
}

c_fn static void sha256_freectx(void * vctx) {
  SHA256_CTX * ctx = (SHA256_CTX *)vctx;
  CRYPTO_clear_free(ctx, (sizeof((*ctx))), "providers/implementations/digests/sha2_prov.c", 301);
}

c_fn static void * sha256_dupctx(void * ctx) {
  SHA256_CTX * in = (SHA256_CTX *)ctx;
  SHA256_CTX * ret = ossl_prov_is_running() ? CRYPTO_malloc((sizeof((*ret))), "providers/implementations/digests/sha2_prov.c", 301) : ((void *)0);
  if (ret != ((void *)0))
    *ret = *in;
  return ret;
}

c_fn static void sha256_copyctx(void * voutctx, void * vinctx) {
  SHA256_CTX * outctx = (SHA256_CTX *)voutctx;
  SHA256_CTX * inctx = (SHA256_CTX *)vinctx;
  *outctx = *inctx;
}

c_proto static int sha256_internal_final(void * arg0, unsigned char * arg1, size_t * arg2, size_t arg3);

c_fn static int sha256_internal_final(void * ctx, unsigned char * out, size_t * outl, size_t outsz) {
  if (ossl_prov_is_running() && outsz >= 32 && SHA256_Final(out, ctx)) {
    *outl = 32;
    return 1;
  }
  return 0;
}

c_proto static int sha256_get_params(OSSL_PARAM * arg0);

c_fn static int sha256_get_params(OSSL_PARAM * params) {
  return ossl_digest_default_get_params(params, (16 * 4), 32, 2);
}

c_global const OSSL_DISPATCH ossl_sha256_functions[12] = {
  { 1, (void (*)(void))sha256_newctx }, { 3, (void (*)(void))SHA256_Update_thunk }, { 4, (void (*)(void))sha256_internal_final }, { 6, (void (*)(void))sha256_freectx }, { 7, (void (*)(void))sha256_dupctx }, { 15, (void (*)(void))sha256_copyctx }, { 8, (void (*)(void))sha256_get_params }, { 11, (void (*)(void))ossl_digest_default_gettable_params },
  { 2, (void (*)(void))sha256_internal_init }, { 16, (void (*)(void))SHA256_Serialize }, { 17, (void (*)(void))SHA256_Deserialize }, { 0, ((void *)0) }
};

c_proto static int sha256_192_internal_internal_init(void * arg0, const OSSL_PARAM * arg1);

c_fn static int sha256_192_internal_internal_init(void * ctx, const OSSL_PARAM * params) {
  return ossl_prov_is_running() && ossl_sha256_192_init(ctx);
}

c_proto static void * sha256_192_internal_newctx(void * arg0);

c_proto static void sha256_192_internal_freectx(void * arg0);

c_proto static void * sha256_192_internal_dupctx(void * arg0);

c_fn static void * sha256_192_internal_newctx(void * prov_ctx) {
  if (!ossl_prov_is_running())
    return ((void *)0);
  return CRYPTO_zalloc((sizeof(SHA256_CTX)), "providers/implementations/digests/sha2_prov.c", 307);
}

c_fn static void sha256_192_internal_freectx(void * vctx) {
  SHA256_CTX * ctx = (SHA256_CTX *)vctx;
  CRYPTO_clear_free(ctx, (sizeof((*ctx))), "providers/implementations/digests/sha2_prov.c", 307);
}

c_fn static void * sha256_192_internal_dupctx(void * ctx) {
  SHA256_CTX * in = (SHA256_CTX *)ctx;
  SHA256_CTX * ret = ossl_prov_is_running() ? CRYPTO_malloc((sizeof((*ret))), "providers/implementations/digests/sha2_prov.c", 307) : ((void *)0);
  if (ret != ((void *)0))
    *ret = *in;
  return ret;
}

c_fn static void sha256_192_internal_copyctx(void * voutctx, void * vinctx) {
  SHA256_CTX * outctx = (SHA256_CTX *)voutctx;
  SHA256_CTX * inctx = (SHA256_CTX *)vinctx;
  *outctx = *inctx;
}

c_proto static int sha256_192_internal_internal_final(void * arg0, unsigned char * arg1, size_t * arg2, size_t arg3);

c_fn static int sha256_192_internal_internal_final(void * ctx, unsigned char * out, size_t * outl, size_t outsz) {
  if (ossl_prov_is_running() && outsz >= 24 && SHA256_Final(out, ctx)) {
    *outl = 24;
    return 1;
  }
  return 0;
}

c_proto static int sha256_192_internal_get_params(OSSL_PARAM * arg0);

c_fn static int sha256_192_internal_get_params(OSSL_PARAM * params) {
  return ossl_digest_default_get_params(params, (16 * 4), 24, 2);
}

c_global const OSSL_DISPATCH ossl_sha256_192_internal_functions[12] = {
  { 1, (void (*)(void))sha256_192_internal_newctx }, { 3, (void (*)(void))SHA256_Update_thunk }, { 4, (void (*)(void))sha256_192_internal_internal_final }, { 6, (void (*)(void))sha256_192_internal_freectx }, { 7, (void (*)(void))sha256_192_internal_dupctx }, { 15, (void (*)(void))sha256_192_internal_copyctx }, { 8, (void (*)(void))sha256_192_internal_get_params }, { 11, (void (*)(void))ossl_digest_default_gettable_params },
  { 2, (void (*)(void))sha256_192_internal_internal_init }, { 16, (void (*)(void))SHA256_Serialize }, { 17, (void (*)(void))SHA256_Deserialize }, { 0, ((void *)0) }
};

c_proto static int sha384_internal_init(void * arg0, const OSSL_PARAM * arg1);

c_fn static int sha384_internal_init(void * ctx, const OSSL_PARAM * params) {
  return ossl_prov_is_running() && SHA384_Init(ctx);
}

c_proto static void * sha384_newctx(void * arg0);

c_proto static void sha384_freectx(void * arg0);

c_proto static void * sha384_dupctx(void * arg0);

c_fn static void * sha384_newctx(void * prov_ctx) {
  if (!ossl_prov_is_running())
    return ((void *)0);
  return CRYPTO_zalloc((sizeof(SHA512_CTX)), "providers/implementations/digests/sha2_prov.c", 313);
}

c_fn static void sha384_freectx(void * vctx) {
  SHA512_CTX * ctx = (SHA512_CTX *)vctx;
  CRYPTO_clear_free(ctx, (sizeof((*ctx))), "providers/implementations/digests/sha2_prov.c", 313);
}

c_fn static void * sha384_dupctx(void * ctx) {
  SHA512_CTX * in = (SHA512_CTX *)ctx;
  SHA512_CTX * ret = ossl_prov_is_running() ? CRYPTO_malloc((sizeof((*ret))), "providers/implementations/digests/sha2_prov.c", 313) : ((void *)0);
  if (ret != ((void *)0))
    *ret = *in;
  return ret;
}

c_fn static void sha384_copyctx(void * voutctx, void * vinctx) {
  SHA512_CTX * outctx = (SHA512_CTX *)voutctx;
  SHA512_CTX * inctx = (SHA512_CTX *)vinctx;
  *outctx = *inctx;
}

c_proto static int sha384_internal_final(void * arg0, unsigned char * arg1, size_t * arg2, size_t arg3);

c_fn static int sha384_internal_final(void * ctx, unsigned char * out, size_t * outl, size_t outsz) {
  if (ossl_prov_is_running() && outsz >= 48 && SHA384_Final(out, ctx)) {
    *outl = 48;
    return 1;
  }
  return 0;
}

c_proto static int sha384_get_params(OSSL_PARAM * arg0);

c_fn static int sha384_get_params(OSSL_PARAM * params) {
  return ossl_digest_default_get_params(params, (16 * 8), 48, 2);
}

c_global const OSSL_DISPATCH ossl_sha384_functions[12] = {
  { 1, (void (*)(void))sha384_newctx }, { 3, (void (*)(void))SHA512_Update_thunk }, { 4, (void (*)(void))sha384_internal_final }, { 6, (void (*)(void))sha384_freectx }, { 7, (void (*)(void))sha384_dupctx }, { 15, (void (*)(void))sha384_copyctx }, { 8, (void (*)(void))sha384_get_params }, { 11, (void (*)(void))ossl_digest_default_gettable_params },
  { 2, (void (*)(void))sha384_internal_init }, { 16, (void (*)(void))SHA512_Serialize }, { 17, (void (*)(void))SHA512_Deserialize }, { 0, ((void *)0) }
};

c_proto static int sha512_internal_init(void * arg0, const OSSL_PARAM * arg1);

c_fn static int sha512_internal_init(void * ctx, const OSSL_PARAM * params) {
  return ossl_prov_is_running() && SHA512_Init(ctx);
}

c_proto static void * sha512_newctx(void * arg0);

c_proto static void sha512_freectx(void * arg0);

c_proto static void * sha512_dupctx(void * arg0);

c_fn static void * sha512_newctx(void * prov_ctx) {
  if (!ossl_prov_is_running())
    return ((void *)0);
  return CRYPTO_zalloc((sizeof(SHA512_CTX)), "providers/implementations/digests/sha2_prov.c", 320);
}

c_fn static void sha512_freectx(void * vctx) {
  SHA512_CTX * ctx = (SHA512_CTX *)vctx;
  CRYPTO_clear_free(ctx, (sizeof((*ctx))), "providers/implementations/digests/sha2_prov.c", 320);
}

c_fn static void * sha512_dupctx(void * ctx) {
  SHA512_CTX * in = (SHA512_CTX *)ctx;
  SHA512_CTX * ret = ossl_prov_is_running() ? CRYPTO_malloc((sizeof((*ret))), "providers/implementations/digests/sha2_prov.c", 320) : ((void *)0);
  if (ret != ((void *)0))
    *ret = *in;
  return ret;
}

c_fn static void sha512_copyctx(void * voutctx, void * vinctx) {
  SHA512_CTX * outctx = (SHA512_CTX *)voutctx;
  SHA512_CTX * inctx = (SHA512_CTX *)vinctx;
  *outctx = *inctx;
}

c_proto static int sha512_internal_final(void * arg0, unsigned char * arg1, size_t * arg2, size_t arg3);

c_fn static int sha512_internal_final(void * ctx, unsigned char * out, size_t * outl, size_t outsz) {
  if (ossl_prov_is_running() && outsz >= 64 && SHA512_Final(out, ctx)) {
    *outl = 64;
    return 1;
  }
  return 0;
}

c_proto static int sha512_get_params(OSSL_PARAM * arg0);

c_fn static int sha512_get_params(OSSL_PARAM * params) {
  return ossl_digest_default_get_params(params, (16 * 8), 64, 2);
}

c_global const OSSL_DISPATCH ossl_sha512_functions[12] = {
  { 1, (void (*)(void))sha512_newctx }, { 3, (void (*)(void))SHA512_Update_thunk }, { 4, (void (*)(void))sha512_internal_final }, { 6, (void (*)(void))sha512_freectx }, { 7, (void (*)(void))sha512_dupctx }, { 15, (void (*)(void))sha512_copyctx }, { 8, (void (*)(void))sha512_get_params }, { 11, (void (*)(void))ossl_digest_default_gettable_params },
  { 2, (void (*)(void))sha512_internal_init }, { 16, (void (*)(void))SHA512_Serialize }, { 17, (void (*)(void))SHA512_Deserialize }, { 0, ((void *)0) }
};

c_proto static int sha512_224_internal_init(void * arg0, const OSSL_PARAM * arg1);

c_fn static int sha512_224_internal_init(void * ctx, const OSSL_PARAM * params) {
  return ossl_prov_is_running() && sha512_224_init(ctx);
}

c_proto static void * sha512_224_newctx(void * arg0);

c_proto static void sha512_224_freectx(void * arg0);

c_proto static void * sha512_224_dupctx(void * arg0);

c_fn static void * sha512_224_newctx(void * prov_ctx) {
  if (!ossl_prov_is_running())
    return ((void *)0);
  return CRYPTO_zalloc((sizeof(SHA512_CTX)), "providers/implementations/digests/sha2_prov.c", 327);
}

c_fn static void sha512_224_freectx(void * vctx) {
  SHA512_CTX * ctx = (SHA512_CTX *)vctx;
  CRYPTO_clear_free(ctx, (sizeof((*ctx))), "providers/implementations/digests/sha2_prov.c", 327);
}

c_fn static void * sha512_224_dupctx(void * ctx) {
  SHA512_CTX * in = (SHA512_CTX *)ctx;
  SHA512_CTX * ret = ossl_prov_is_running() ? CRYPTO_malloc((sizeof((*ret))), "providers/implementations/digests/sha2_prov.c", 327) : ((void *)0);
  if (ret != ((void *)0))
    *ret = *in;
  return ret;
}

c_fn static void sha512_224_copyctx(void * voutctx, void * vinctx) {
  SHA512_CTX * outctx = (SHA512_CTX *)voutctx;
  SHA512_CTX * inctx = (SHA512_CTX *)vinctx;
  *outctx = *inctx;
}

c_proto static int sha512_224_internal_final(void * arg0, unsigned char * arg1, size_t * arg2, size_t arg3);

c_fn static int sha512_224_internal_final(void * ctx, unsigned char * out, size_t * outl, size_t outsz) {
  if (ossl_prov_is_running() && outsz >= 28 && SHA512_Final(out, ctx)) {
    *outl = 28;
    return 1;
  }
  return 0;
}

c_proto static int sha512_224_get_params(OSSL_PARAM * arg0);

c_fn static int sha512_224_get_params(OSSL_PARAM * params) {
  return ossl_digest_default_get_params(params, (16 * 8), 28, 2);
}

c_global const OSSL_DISPATCH ossl_sha512_224_functions[12] = {
  { 1, (void (*)(void))sha512_224_newctx }, { 3, (void (*)(void))SHA512_Update_thunk }, { 4, (void (*)(void))sha512_224_internal_final }, { 6, (void (*)(void))sha512_224_freectx }, { 7, (void (*)(void))sha512_224_dupctx }, { 15, (void (*)(void))sha512_224_copyctx }, { 8, (void (*)(void))sha512_224_get_params }, { 11, (void (*)(void))ossl_digest_default_gettable_params },
  { 2, (void (*)(void))sha512_224_internal_init }, { 16, (void (*)(void))SHA512_Serialize }, { 17, (void (*)(void))SHA512_Deserialize }, { 0, ((void *)0) }
};

c_proto static int sha512_256_internal_init(void * arg0, const OSSL_PARAM * arg1);

c_fn static int sha512_256_internal_init(void * ctx, const OSSL_PARAM * params) {
  return ossl_prov_is_running() && sha512_256_init(ctx);
}

c_proto static void * sha512_256_newctx(void * arg0);

c_proto static void sha512_256_freectx(void * arg0);

c_proto static void * sha512_256_dupctx(void * arg0);

c_fn static void * sha512_256_newctx(void * prov_ctx) {
  if (!ossl_prov_is_running())
    return ((void *)0);
  return CRYPTO_zalloc((sizeof(SHA512_CTX)), "providers/implementations/digests/sha2_prov.c", 334);
}

c_fn static void sha512_256_freectx(void * vctx) {
  SHA512_CTX * ctx = (SHA512_CTX *)vctx;
  CRYPTO_clear_free(ctx, (sizeof((*ctx))), "providers/implementations/digests/sha2_prov.c", 334);
}

c_fn static void * sha512_256_dupctx(void * ctx) {
  SHA512_CTX * in = (SHA512_CTX *)ctx;
  SHA512_CTX * ret = ossl_prov_is_running() ? CRYPTO_malloc((sizeof((*ret))), "providers/implementations/digests/sha2_prov.c", 334) : ((void *)0);
  if (ret != ((void *)0))
    *ret = *in;
  return ret;
}

c_fn static void sha512_256_copyctx(void * voutctx, void * vinctx) {
  SHA512_CTX * outctx = (SHA512_CTX *)voutctx;
  SHA512_CTX * inctx = (SHA512_CTX *)vinctx;
  *outctx = *inctx;
}

c_proto static int sha512_256_internal_final(void * arg0, unsigned char * arg1, size_t * arg2, size_t arg3);

c_fn static int sha512_256_internal_final(void * ctx, unsigned char * out, size_t * outl, size_t outsz) {
  if (ossl_prov_is_running() && outsz >= 32 && SHA512_Final(out, ctx)) {
    *outl = 32;
    return 1;
  }
  return 0;
}

c_proto static int sha512_256_get_params(OSSL_PARAM * arg0);

c_fn static int sha512_256_get_params(OSSL_PARAM * params) {
  return ossl_digest_default_get_params(params, (16 * 8), 32, 2);
}

c_global const OSSL_DISPATCH ossl_sha512_256_functions[12] = {
  { 1, (void (*)(void))sha512_256_newctx }, { 3, (void (*)(void))SHA512_Update_thunk }, { 4, (void (*)(void))sha512_256_internal_final }, { 6, (void (*)(void))sha512_256_freectx }, { 7, (void (*)(void))sha512_256_dupctx }, { 15, (void (*)(void))sha512_256_copyctx }, { 8, (void (*)(void))sha512_256_get_params }, { 11, (void (*)(void))ossl_digest_default_gettable_params },
  { 2, (void (*)(void))sha512_256_internal_init }, { 16, (void (*)(void))SHA512_Serialize }, { 17, (void (*)(void))SHA512_Deserialize }, { 0, ((void *)0) }
};

c_tu_end sourceTU

end OpenSSL.ProvidersImplementationsDigests.Sha2Prov
