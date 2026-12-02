import C99.DSL

set_option maxRecDepth 2000000
set_option maxHeartbeats 0

namespace OpenSSL.SslQuic.QuicSrtGen

open C99

c_tu_begin sourceTU "ssl/quic/quic_srt_gen.c"


c_typedef unsigned long size_t;

c_fwd struct evp_mac_st;

c_typedef struct evp_mac_st EVP_MAC;

c_fwd struct evp_mac_ctx_st;

c_typedef struct evp_mac_ctx_st EVP_MAC_CTX;

c_fwd struct ossl_lib_ctx_st;

c_typedef struct ossl_lib_ctx_st OSSL_LIB_CTX;

c_fwd struct ossl_param_st;

c_typedef struct ossl_param_st OSSL_PARAM;

c_struct ossl_param_st {
  const char * key;
  unsigned int data_type;
  void * data;
  size_t data_size;
  size_t return_size;
};

c_pp "void * CRYPTO_zalloc(size_t, const char *, int) __attribute__((malloc));"
c_proto void * CRYPTO_zalloc(size_t num, const char * file, int line);

c_proto void CRYPTO_free(void * ptr, const char * file, int line);

c_pp "extern void * memcpy(void *restrict, const void *restrict, size_t) __attribute__((nothrow, nonnull(1, 2)));"
c_proto extern void * memcpy(void * __dest, const void * __src, size_t __n);

c_proto OSSL_PARAM OSSL_PARAM_construct_utf8_string(const char * key, char * buf, size_t bsize);

c_proto OSSL_PARAM OSSL_PARAM_construct_end(void);

c_proto EVP_MAC * EVP_MAC_fetch(OSSL_LIB_CTX * libctx, const char * algorithm, const char * properties);

c_proto void EVP_MAC_free(EVP_MAC * mac);

c_proto EVP_MAC_CTX * EVP_MAC_CTX_new(EVP_MAC * mac);

c_proto void EVP_MAC_CTX_free(EVP_MAC_CTX * ctx);

c_proto int EVP_MAC_init(EVP_MAC_CTX * ctx, const unsigned char * key, size_t keylen, const OSSL_PARAM * params);

c_proto int EVP_MAC_update(EVP_MAC_CTX * ctx, const unsigned char * data, size_t datalen);

c_proto int EVP_MAC_final(EVP_MAC_CTX * ctx, unsigned char * out, size_t * outl, size_t outsize);

c_struct quic_conn_id_st {
  unsigned char id_len;
  unsigned char id[20];
};

c_typedef struct quic_conn_id_st QUIC_CONN_ID;

c_typedef struct {
  unsigned char token[16];
} QUIC_STATELESS_RESET_TOKEN;

c_fwd struct quic_srt_gen_st;

c_typedef struct quic_srt_gen_st QUIC_SRT_GEN;

c_proto void ossl_quic_srt_gen_free(QUIC_SRT_GEN * srt_gen);

c_global extern const char *const OSSL_MAC_PARAM_digest;

c_global extern const char *const OSSL_MAC_PARAM_properties;

c_struct quic_srt_gen_st {
  EVP_MAC * mac;
  EVP_MAC_CTX * mac_ctx;
};

c_fn QUIC_SRT_GEN * ossl_quic_srt_gen_new(OSSL_LIB_CTX * libctx, const char * propq, const unsigned char * key, size_t key_len) {
  QUIC_SRT_GEN * srt_gen;
  OSSL_PARAM params[3];
  OSSL_PARAM * p = params;
  if ((srt_gen = CRYPTO_zalloc((sizeof((*srt_gen))), "ssl/quic/quic_srt_gen.c", 28)) == ((void *)0))
    return ((void *)0);
  if ((srt_gen->mac = EVP_MAC_fetch(libctx, "HMAC", propq)) == ((void *)0))
    goto err;
  if ((srt_gen->mac_ctx = EVP_MAC_CTX_new(srt_gen->mac)) == ((void *)0))
    goto err;
  *p++ = OSSL_PARAM_construct_utf8_string(OSSL_MAC_PARAM_digest, "SHA256", 7);
  if (propq != ((void *)0))
    *p++ = OSSL_PARAM_construct_utf8_string(OSSL_MAC_PARAM_properties, (char *)propq, 0);
  *p++ = OSSL_PARAM_construct_end();
  if (!EVP_MAC_init(srt_gen->mac_ctx, key, key_len, params))
    goto err;
  return srt_gen;
  err:
  ossl_quic_srt_gen_free(srt_gen);
  return ((void *)0);
}

c_fn void ossl_quic_srt_gen_free(QUIC_SRT_GEN * srt_gen) {
  if (srt_gen == ((void *)0))
    return;
  EVP_MAC_CTX_free(srt_gen->mac_ctx);
  EVP_MAC_free(srt_gen->mac);
  CRYPTO_free(srt_gen, "ssl/quic/quic_srt_gen.c", 60);
}

c_fn int ossl_quic_srt_gen_calculate_token(QUIC_SRT_GEN * srt_gen, const QUIC_CONN_ID * dcid, QUIC_STATELESS_RESET_TOKEN * token) {
  size_t outl = 0;
  unsigned char mac[32];
  if (!EVP_MAC_init(srt_gen->mac_ctx, ((void *)0), 0, ((void *)0)))
    return 0;
  if (!EVP_MAC_update(srt_gen->mac_ctx, (const unsigned char *)dcid->id, dcid->id_len))
    return 0;
  if (!EVP_MAC_final(srt_gen->mac_ctx, mac, &outl, (sizeof((mac)))) || outl != (sizeof((mac))))
    return 0;
  ((void)(0));
  memcpy(token->token, mac, (sizeof((token->token))));
  return 1;
}

c_tu_end sourceTU

end OpenSSL.SslQuic.QuicSrtGen
