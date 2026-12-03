import C99.DSL
import Libssh2.Contract

set_option maxRecDepth 2000000
set_option maxHeartbeats 0

namespace Libssh2.Openssl

open C99 Machine C99.Spec Libssh2.Spec

c_spec_lib C99.Spec

c_tu_begin sourceTU "src/openssl.c"


c_typedef unsigned long size_t;

c_typedef unsigned char __uint8_t;

c_typedef unsigned int __uint32_t;

c_typedef long __time_t;

c_typedef long __ssize_t;

c_typedef __ssize_t ssize_t;

c_pp "extern void * memcpy(void *restrict, const void *restrict, size_t) __attribute__((nothrow, nonnull(1, 2)));"
c_proto extern void * memcpy(void * __dest, const void * __src, size_t __n);

c_pp "extern void * memmove(void *, const void *, size_t) __attribute__((nothrow, nonnull(1, 2)));"
c_proto extern void * memmove(void * __dest, const void * __src, size_t __n);

c_pp "extern int memcmp(const void *, const void *, size_t) __attribute__((nothrow, pure, nonnull(1, 2)));"
c_proto extern int memcmp(const void * __s1, const void * __s2, size_t __n);

c_pp "extern int strcmp(const char *, const char *) __attribute__((nothrow, pure, nonnull(1, 2)));"
c_proto extern int strcmp(const char * __s1, const char * __s2);

c_pp "extern unsigned long strlen(const char *) __attribute__((nothrow, pure, nonnull(1)));"
c_proto extern unsigned long strlen(const char * __s);

c_pp "extern void explicit_bzero(void *, size_t) __attribute__((nothrow, nonnull(1)));"
c_proto extern void explicit_bzero(void * __s, size_t __n);

c_typedef __time_t time_t;

c_struct iovec {
  void * iov_base;
  size_t iov_len;
};

c_typedef __uint8_t uint8_t;

c_typedef __uint32_t uint32_t;

c_typedef unsigned long uintptr_t;

c_typedef long long libssh2_int64_t;

c_typedef int libssh2_socket_t;

c_pp "#pragma clang diagnostic push"
c_pp "#pragma clang diagnostic ignored \"-Wreserved-identifier\""
c_struct _LIBSSH2_USERAUTH_KBDINT_PROMPT {
  unsigned char * text;
  size_t length;
  unsigned char echo;
};

c_pp "#pragma clang diagnostic pop"
c_pp "#pragma clang diagnostic push"
c_pp "#pragma clang diagnostic ignored \"-Wreserved-identifier\""
c_typedef struct _LIBSSH2_USERAUTH_KBDINT_PROMPT LIBSSH2_USERAUTH_KBDINT_PROMPT;

c_pp "#pragma clang diagnostic pop"
c_pp "#pragma clang diagnostic push"
c_pp "#pragma clang diagnostic ignored \"-Wreserved-identifier\""
c_struct _LIBSSH2_USERAUTH_KBDINT_RESPONSE {
  char * text;
  unsigned int length;
};

c_pp "#pragma clang diagnostic pop"
c_pp "#pragma clang diagnostic push"
c_pp "#pragma clang diagnostic ignored \"-Wreserved-identifier\""
c_typedef struct _LIBSSH2_USERAUTH_KBDINT_RESPONSE LIBSSH2_USERAUTH_KBDINT_RESPONSE;

c_pp "#pragma clang diagnostic pop"
c_pp "#pragma clang diagnostic push"
c_pp "#pragma clang diagnostic ignored \"-Wreserved-identifier\""
c_fwd struct _LIBSSH2_SESSION;

c_pp "#pragma clang diagnostic pop"
c_pp "#pragma clang diagnostic push"
c_pp "#pragma clang diagnostic ignored \"-Wreserved-identifier\""
c_typedef struct _LIBSSH2_SESSION LIBSSH2_SESSION;

c_pp "#pragma clang diagnostic pop"
c_pp "#pragma clang diagnostic push"
c_pp "#pragma clang diagnostic ignored \"-Wreserved-identifier\""
c_fwd struct _LIBSSH2_CHANNEL;

c_pp "#pragma clang diagnostic pop"
c_pp "#pragma clang diagnostic push"
c_pp "#pragma clang diagnostic ignored \"-Wreserved-identifier\""
c_typedef struct _LIBSSH2_CHANNEL LIBSSH2_CHANNEL;

c_pp "#pragma clang diagnostic pop"
c_pp "#pragma clang diagnostic push"
c_pp "#pragma clang diagnostic ignored \"-Wreserved-identifier\""
c_fwd struct _LIBSSH2_PUBLICKEY;

c_pp "#pragma clang diagnostic pop"
c_pp "#pragma clang diagnostic push"
c_pp "#pragma clang diagnostic ignored \"-Wreserved-identifier\""
c_typedef struct _LIBSSH2_PUBLICKEY LIBSSH2_PUBLICKEY;

c_pp "#pragma clang diagnostic pop"
c_pp "#pragma clang diagnostic push"
c_pp "#pragma clang diagnostic ignored \"-Wreserved-identifier\""
c_struct _libssh2_publickey_attribute {
  const char * name;
  unsigned long name_len;
  const char * value;
  unsigned long value_len;
  char mandatory;
};

c_pp "#pragma clang diagnostic pop"
c_pp "#pragma clang diagnostic push"
c_pp "#pragma clang diagnostic ignored \"-Wreserved-identifier\""
c_typedef struct _libssh2_publickey_attribute libssh2_publickey_attribute;

c_pp "#pragma clang diagnostic pop"
c_pp "#pragma clang diagnostic push"
c_pp "#pragma clang diagnostic ignored \"-Wreserved-identifier\""
c_struct _libssh2_publickey_list {
  unsigned char * packet;
  const unsigned char * name;
  unsigned long name_len;
  const unsigned char * blob;
  unsigned long blob_len;
  unsigned long num_attrs;
  libssh2_publickey_attribute * attrs;
};

c_pp "#pragma clang diagnostic pop"
c_pp "#pragma clang diagnostic push"
c_pp "#pragma clang diagnostic ignored \"-Wreserved-identifier\""
c_typedef struct _libssh2_publickey_list libssh2_publickey_list;

c_pp "#pragma clang diagnostic pop"
c_pp "#pragma clang diagnostic push"
c_pp "#pragma clang diagnostic ignored \"-Wreserved-identifier\""
c_fwd struct _LIBSSH2_SFTP;

c_pp "#pragma clang diagnostic pop"
c_pp "#pragma clang diagnostic push"
c_pp "#pragma clang diagnostic ignored \"-Wreserved-identifier\""
c_typedef struct _LIBSSH2_SFTP LIBSSH2_SFTP;

c_pp "#pragma clang diagnostic pop"
c_proto void ssh2_zero_free(LIBSSH2_SESSION * session, void * buf, size_t len);

c_fwd struct list_node;

c_struct list_head {
  struct list_node * last;
  struct list_node * first;
};

c_struct list_node {
  struct list_node * next;
  struct list_node * prev;
  struct list_head * head;
};

c_struct string_buf {
  unsigned char * data;
  unsigned char * dataptr;
  size_t len;
};

c_proto int ssh2_err(LIBSSH2_SESSION * session, int errcode, const char * errmsg);

c_proto void ssh2_swap_bytes(unsigned char * buf, size_t len);

c_proto void ssh2_htonu32(unsigned char * buf, uint32_t value);

c_proto void ssh2_store_u32(unsigned char * * buf, uint32_t value);

c_proto int ssh2_store_str(unsigned char * * buf, const void * str, size_t len);

c_proto void * ssh2_calloc(LIBSSH2_SESSION * session, size_t size);

c_proto void ssh2_string_buf_free(LIBSSH2_SESSION * session, struct string_buf * buf);

c_proto int ssh2_get_byte(struct string_buf * buf, unsigned char * out);

c_proto int ssh2_get_chars(struct string_buf * buf, char * * outbuf, size_t * outlen);

c_proto int ssh2_get_string(struct string_buf * buf, unsigned char * * outbuf, size_t * outlen);

c_proto int ssh2_get_bignum_bytes(struct string_buf * buf, unsigned char * * outbuf, size_t * outlen);

c_fwd struct bio_st;

c_typedef struct bio_st BIO;

c_fwd struct bignum_st;

c_typedef struct bignum_st BIGNUM;

c_fwd struct bignum_ctx;

c_typedef struct bignum_ctx BN_CTX;

c_fwd struct evp_cipher_st;

c_typedef struct evp_cipher_st EVP_CIPHER;

c_fwd struct evp_cipher_ctx_st;

c_typedef struct evp_cipher_ctx_st EVP_CIPHER_CTX;

c_fwd struct evp_md_st;

c_typedef struct evp_md_st EVP_MD;

c_fwd struct evp_md_ctx_st;

c_typedef struct evp_md_ctx_st EVP_MD_CTX;

c_fwd struct evp_mac_st;

c_typedef struct evp_mac_st EVP_MAC;

c_fwd struct evp_mac_ctx_st;

c_typedef struct evp_mac_ctx_st EVP_MAC_CTX;

c_fwd struct evp_pkey_st;

c_typedef struct evp_pkey_st EVP_PKEY;

c_fwd struct evp_pkey_ctx_st;

c_typedef struct evp_pkey_ctx_st EVP_PKEY_CTX;

c_fwd struct engine_st;

c_typedef struct engine_st ENGINE;

c_fwd struct ossl_lib_ctx_st;

c_typedef struct ossl_lib_ctx_st OSSL_LIB_CTX;

c_fwd struct ossl_param_st;

c_typedef struct ossl_param_st OSSL_PARAM;

c_typedef_fn int pem_password_cb(char *, int, int, void *);

c_struct ossl_param_st {
  const char * key;
  unsigned int data_type;
  void * data;
  size_t data_size;
  size_t return_size;
};

c_proto void CRYPTO_free(void * ptr, const char * file, int line);

c_proto BIO * BIO_new_file(const char * filename, const char * mode);

c_proto int BIO_free(BIO * a);

c_proto long BIO_ctrl(BIO * bp, int cmd, long larg, void * parg);

c_proto BIO * BIO_new_mem_buf(const void * buf, int len);

c_proto const BIGNUM * BN_value_one(void);

c_proto BN_CTX * BN_CTX_new(void);

c_proto void BN_CTX_free(BN_CTX * c);

c_proto int BN_rand(BIGNUM * rnd, int bits, int top, int bottom);

c_proto int BN_num_bits(const BIGNUM * a);

c_proto BIGNUM * BN_new(void);

c_proto void BN_clear_free(BIGNUM * a);

c_proto BIGNUM * BN_bin2bn(const unsigned char * s, int len, BIGNUM * ret);

c_proto int BN_bn2bin(const BIGNUM * a, unsigned char * to);

c_proto int BN_sub(BIGNUM * r, const BIGNUM * a, const BIGNUM * b);

c_proto int BN_cmp(const BIGNUM * a, const BIGNUM * b);

c_proto void BN_free(BIGNUM * a);

c_proto int BN_is_bit_set(const BIGNUM * a, int n);

c_proto int BN_mod_exp(BIGNUM * r, const BIGNUM * a, const BIGNUM * p, const BIGNUM * m, BN_CTX * ctx);

c_proto int EVP_PKEY_CTX_set_rsa_padding(EVP_PKEY_CTX * ctx, int pad_mode);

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

c_proto unsigned long ERR_get_error(void);

c_proto OSSL_PARAM OSSL_PARAM_construct_BN(const char * key, unsigned char * buf, size_t bsize);

c_proto OSSL_PARAM OSSL_PARAM_construct_utf8_string(const char * key, char * buf, size_t bsize);

c_proto OSSL_PARAM OSSL_PARAM_construct_octet_string(const char * key, void * buf, size_t bsize);

c_proto OSSL_PARAM OSSL_PARAM_construct_end(void);

c_proto int EVP_Cipher(EVP_CIPHER_CTX * c, unsigned char * out, const unsigned char * in, unsigned int inl);

c_proto EVP_MD_CTX * EVP_MD_CTX_new(void);

c_proto void EVP_MD_CTX_free(EVP_MD_CTX * ctx);

c_proto int EVP_DigestInit_ex(EVP_MD_CTX * ctx, const EVP_MD * type, ENGINE * impl);

c_proto int EVP_DigestFinal_ex(EVP_MD_CTX * ctx, unsigned char * md, unsigned int * s);

c_proto int EVP_CipherInit(EVP_CIPHER_CTX * ctx, const EVP_CIPHER * cipher, const unsigned char * key, const unsigned char * iv, int enc);

c_proto int EVP_DigestSign(EVP_MD_CTX * ctx, unsigned char * sigret, size_t * siglen, const unsigned char * tbs, size_t tbslen);

c_proto int EVP_DigestVerify(EVP_MD_CTX * ctx, const unsigned char * sigret, size_t siglen, const unsigned char * tbs, size_t tbslen);

c_proto int EVP_DigestSignInit(EVP_MD_CTX * ctx, EVP_PKEY_CTX * * pctx, const EVP_MD * type, ENGINE * e, EVP_PKEY * pkey);

c_proto int EVP_DigestVerifyInit(EVP_MD_CTX * ctx, EVP_PKEY_CTX * * pctx, const EVP_MD * type, ENGINE * e, EVP_PKEY * pkey);

c_proto EVP_CIPHER_CTX * EVP_CIPHER_CTX_new(void);

c_proto int EVP_CIPHER_CTX_ctrl(EVP_CIPHER_CTX * ctx, int type, int arg, void * ptr);

c_proto const EVP_MD * EVP_sha256(void);

c_proto const EVP_MD * EVP_sha384(void);

c_proto const EVP_MD * EVP_sha512(void);

c_proto const EVP_CIPHER * EVP_aes_128_gcm(void);

c_proto const EVP_CIPHER * EVP_aes_256_gcm(void);

c_proto EVP_MAC * EVP_MAC_fetch(OSSL_LIB_CTX * libctx, const char * algorithm, const char * properties);

c_proto void EVP_MAC_free(EVP_MAC * mac);

c_proto EVP_MAC_CTX * EVP_MAC_CTX_new(EVP_MAC * mac);

c_proto void EVP_MAC_CTX_free(EVP_MAC_CTX * ctx);

c_proto int EVP_MAC_init(EVP_MAC_CTX * ctx, const unsigned char * key, size_t keylen, const OSSL_PARAM * params);

c_proto int EVP_MAC_final(EVP_MAC_CTX * ctx, unsigned char * out, size_t * outl, size_t outsize);

c_proto int EVP_PKEY_get_id(const EVP_PKEY * pkey);

c_proto int EVP_PKEY_get_size(const EVP_PKEY * pkey);

c_proto void EVP_PKEY_free(EVP_PKEY * pkey);

c_proto int EVP_PKEY_CTX_set_signature_md(EVP_PKEY_CTX * ctx, const EVP_MD * md);

c_proto EVP_PKEY_CTX * EVP_PKEY_CTX_new(EVP_PKEY * pkey, ENGINE * e);

c_proto EVP_PKEY_CTX * EVP_PKEY_CTX_new_id(int id, ENGINE * e);

c_proto void EVP_PKEY_CTX_free(EVP_PKEY_CTX * ctx);

c_proto EVP_PKEY * EVP_PKEY_new_raw_private_key(int type, ENGINE * e, const unsigned char * priv, size_t len);

c_proto EVP_PKEY * EVP_PKEY_new_raw_public_key(int type, ENGINE * e, const unsigned char * pub, size_t len);

c_proto int EVP_PKEY_get_raw_private_key(const EVP_PKEY * pkey, unsigned char * priv, size_t * len);

c_proto int EVP_PKEY_get_raw_public_key(const EVP_PKEY * pkey, unsigned char * pub, size_t * len);

c_proto int EVP_PKEY_sign_init(EVP_PKEY_CTX * ctx);

c_proto int EVP_PKEY_sign(EVP_PKEY_CTX * ctx, unsigned char * sig, size_t * siglen, const unsigned char * tbs, size_t tbslen);

c_proto int EVP_PKEY_verify_init(EVP_PKEY_CTX * ctx);

c_proto int EVP_PKEY_verify(EVP_PKEY_CTX * ctx, const unsigned char * sig, size_t siglen, const unsigned char * tbs, size_t tbslen);

c_proto int EVP_PKEY_derive_init(EVP_PKEY_CTX * ctx);

c_proto int EVP_PKEY_derive_set_peer(EVP_PKEY_CTX * ctx, EVP_PKEY * peer);

c_proto int EVP_PKEY_derive(EVP_PKEY_CTX * ctx, unsigned char * key, size_t * keylen);

c_proto int EVP_PKEY_fromdata_init(EVP_PKEY_CTX * ctx);

c_proto int EVP_PKEY_fromdata(EVP_PKEY_CTX * ctx, EVP_PKEY * * ppkey, int selection, OSSL_PARAM * param);

c_proto int EVP_PKEY_get_int_param(const EVP_PKEY * pkey, const char * key_name, int * out);

c_proto int EVP_PKEY_get_bn_param(const EVP_PKEY * pkey, const char * key_name, BIGNUM * * bn);

c_proto int EVP_PKEY_get_utf8_string_param(const EVP_PKEY * pkey, const char * key_name, char * str, size_t max_buf_sz, size_t * out_sz);

c_proto int EVP_PKEY_get_octet_string_param(const EVP_PKEY * pkey, const char * key_name, unsigned char * buf, size_t max_buf_sz, size_t * out_sz);

c_proto int EVP_PKEY_keygen_init(EVP_PKEY_CTX * ctx);

c_proto int EVP_PKEY_keygen(EVP_PKEY_CTX * ctx, EVP_PKEY * * ppkey);

c_proto int EVP_PKEY_CTX_set_ec_paramgen_curve_nid(EVP_PKEY_CTX * ctx, int nid);

c_proto const char * EC_curve_nid2nist(int nid);

c_fwd struct ECDSA_SIG_st;

c_typedef struct ECDSA_SIG_st ECDSA_SIG;

c_proto ECDSA_SIG * ECDSA_SIG_new(void);

c_proto void ECDSA_SIG_free(ECDSA_SIG * sig);

c_proto extern ECDSA_SIG * d2i_ECDSA_SIG(ECDSA_SIG * * a, const unsigned char * * in, long len);

c_proto extern int i2d_ECDSA_SIG(const ECDSA_SIG * a, unsigned char * * out);

c_proto void ECDSA_SIG_get0(const ECDSA_SIG * sig, const BIGNUM * * pr, const BIGNUM * * ps);

c_proto int ECDSA_SIG_set0(ECDSA_SIG * sig, BIGNUM * r, BIGNUM * s);

c_proto extern EVP_PKEY * PEM_read_bio_PrivateKey(BIO * out, EVP_PKEY * * x, pem_password_cb * cb, void * u);

c_proto int RAND_bytes(unsigned char * buf, int num);

c_typedef enum { SSH2_EC_CURVE_NISTP256 = 415, SSH2_EC_CURVE_NISTP384 = 715, SSH2_EC_CURVE_NISTP521 = 716 } ssh2_curve_type;

c_proto void ssh2_crypto_init(void);

c_proto int ssh2_random(unsigned char * buf, size_t len);

c_proto int ssh2_hash_init(EVP_MD_CTX * * ctx, const EVP_MD * alg);

c_proto int ssh2_hash_final(EVP_MD_CTX * * ctx, void * digest, size_t digest_len);

c_proto int ssh2_hash(const EVP_MD * alg, const void * input, size_t input_len, void * digest, size_t digest_len);

c_proto int ssh2_hmac_ctx_init(EVP_MAC_CTX * * ctx);

c_proto int ssh2_hmac_init(EVP_MAC_CTX * * ctx, const char * alg, void * key, size_t key_len);

c_proto int ssh2_hmac_final(EVP_MAC_CTX * * ctx, void * mac, size_t mac_len);

c_proto void ssh2_hmac_cleanup(EVP_MAC_CTX * * ctx);

c_proto int ssh2_rsa_new(EVP_PKEY * * rsa, LIBSSH2_SESSION * session, const unsigned char * edata, size_t elen, const unsigned char * ndata, size_t nlen, const unsigned char * ddata, size_t dlen, const unsigned char * pdata, size_t plen, const unsigned char * qdata, size_t qlen, const unsigned char * e1data, size_t e1len, const unsigned char * e2data, size_t e2len, const unsigned char * coeffdata, size_t coefflen);

c_proto int ssh2_rsa_new_priv(EVP_PKEY * * rsa, LIBSSH2_SESSION * session, const char * filename, const char * blob, size_t blob_len, const char * passphrase);

c_proto int ssh2_rsa_sha2_sign(EVP_PKEY * rsa, LIBSSH2_SESSION * session, const unsigned char * hash, size_t hash_len, unsigned char * * signature, size_t * signature_len);

c_proto int ssh2_rsa_sha2_verify(EVP_PKEY * rsa, LIBSSH2_SESSION * session, size_t hash_len, const unsigned char * sig, size_t sig_len, const unsigned char * m, size_t m_len);

c_proto int ssh2_ecdh_gen_k(BIGNUM * * k, LIBSSH2_SESSION * session, EVP_PKEY * private_key, const unsigned char * server_public_key, size_t server_public_key_len);

c_proto ssh2_curve_type ssh2_ecdsa_get_curve_type(const EVP_PKEY * ec_ctx);

c_proto int ssh2_ecdsa_create_key(EVP_PKEY * * ec_ctx, LIBSSH2_SESSION * session, unsigned char * * out_public_key_octal, size_t * out_public_key_octal_len, ssh2_curve_type curve);

c_proto int ssh2_ecdsa_curve_name_with_octal_new(EVP_PKEY * * ec_ctx, LIBSSH2_SESSION * session, const unsigned char * publickey_encoded, size_t publickey_encoded_len, ssh2_curve_type curve);

c_proto int ssh2_ecdsa_new_priv(EVP_PKEY * * ec_ctx, LIBSSH2_SESSION * session, const char * filename, const char * blob, size_t blob_len, const char * passphrase);

c_proto int ssh2_ecdsa_sign(EVP_PKEY * ec_ctx, LIBSSH2_SESSION * session, const unsigned char * hash, size_t hash_len, unsigned char * * signature, size_t * signature_len);

c_proto int ssh2_ecdsa_verify(EVP_PKEY * ec_ctx, LIBSSH2_SESSION * session, const unsigned char * r, size_t r_len, const unsigned char * s, size_t s_len, const unsigned char * m, size_t m_len);

c_proto int ssh2_curve25519_gen_k(BIGNUM * * k, uint8_t * private_key, uint8_t * server_public_key);

c_proto int ssh2_curve25519_new(LIBSSH2_SESSION * session, uint8_t * * out_public_key, uint8_t * * out_private_key);

c_proto int ssh2_ed25519_new_public(EVP_PKEY * * ed_ctx, LIBSSH2_SESSION * session, const unsigned char * raw_pub_key, const size_t key_len);

c_proto int ssh2_ed25519_new_priv(EVP_PKEY * * ed_ctx, LIBSSH2_SESSION * session, const char * filename, const char * blob, size_t blob_len, const char * passphrase);

c_proto int ssh2_ed25519_sign(EVP_PKEY * ed_ctx, LIBSSH2_SESSION * session, uint8_t * * out_sig, size_t * out_sig_len, const uint8_t * message, size_t message_len);

c_proto int ssh2_ed25519_verify(EVP_PKEY * ed_ctx, LIBSSH2_SESSION * session, const uint8_t * s, size_t s_len, const uint8_t * m, size_t m_len);

c_proto int ssh2_cipher_init(EVP_CIPHER_CTX * * ctx, const EVP_CIPHER * (*algo)(void), unsigned char * iv, unsigned char * secret, int encrypt);

c_proto int ssh2_cipher_crypt(EVP_CIPHER_CTX * * ctx, const EVP_CIPHER * (*algo)(void), int encrypt, unsigned char * block, size_t blocksize, int firstlast);

c_proto int ssh2_pub_privkey(LIBSSH2_SESSION * session, char * * method, unsigned char * * pubkeydata, size_t * pubkeydata_len, const char * privkeyfile, const char * privkeyblob, size_t privkeyblob_len, const char * passphrase);

c_proto int ssh2_sk_pubkey(LIBSSH2_SESSION * session, char * * method, unsigned char * * pubkeydata, size_t * pubkeydata_len, int * algorithm, unsigned char * flags, const char * * application, const unsigned char * * key_handle, size_t * key_handle_len, const char * privkeyfile, const char * privkeyblob, size_t privkeyblob_len, const char * passphrase);

c_proto int ssh2_bn_from_bin(BIGNUM * * bn, const unsigned char * bin, size_t len);

c_proto void ssh2_dh_init(BIGNUM * * dhctx);

c_proto int ssh2_dh_key_pair(BIGNUM * * dhctx, BIGNUM * pub, const BIGNUM * g, const BIGNUM * p, int group_order, BN_CTX * bnctx);

c_proto int ssh2_dh_validate(const BIGNUM * f, const BIGNUM * p);

c_proto int ssh2_dh_secret(BIGNUM * * dhctx, BIGNUM * secret, const BIGNUM * f, const BIGNUM * p, BN_CTX * bnctx);

c_proto void ssh2_dh_dtor(BIGNUM * * dhctx);

c_typedef enum { ssh2_NB_state_idle = 0, ssh2_NB_state_allocated, ssh2_NB_state_created, ssh2_NB_state_sent, ssh2_NB_state_sent1, ssh2_NB_state_sent2, ssh2_NB_state_sent3, ssh2_NB_state_sent4, ssh2_NB_state_sent5, ssh2_NB_state_sent6, ssh2_NB_state_sent7, ssh2_NB_state_jump1, ssh2_NB_state_jump2, ssh2_NB_state_jump3, ssh2_NB_state_jump4, ssh2_NB_state_jump5, ssh2_NB_state_error_closing, ssh2_NB_state_end, ssh2_NB_state_jumpauthagent } ssh2_NB_states;

c_struct packet_require_state {
  ssh2_NB_states state;
  libssh2_int64_t start;
};

c_struct packet_requirev_state {
  libssh2_int64_t start;
};

c_struct kmdhgGPshakex_state {
  ssh2_NB_states state;
  unsigned char * e_packet;
  unsigned char * s_packet;
  unsigned char * tmp;
  unsigned char h_sig_comp[64];
  unsigned char c;
  size_t e_packet_len;
  size_t s_packet_len;
  size_t tmp_len;
  BN_CTX * ctx;
  BIGNUM * x;
  BIGNUM * e;
  BIGNUM * f;
  BIGNUM * k;
  unsigned char * f_value;
  unsigned char * k_value;
  unsigned char * h_sig;
  size_t f_value_len;
  size_t k_value_len;
  size_t h_sig_len;
  struct packet_require_state req_state;
  ssh2_NB_states burn_state;
};

c_struct key_exchange_state_low {
  ssh2_NB_states state;
  struct packet_require_state req_state;
  struct kmdhgGPshakex_state exchange_state;
  BIGNUM * p;
  BIGNUM * g;
  unsigned char request[1670];
  unsigned char * data;
  size_t request_len;
  size_t data_len;
  EVP_PKEY * private_key;
  unsigned char * public_key_oct;
  size_t public_key_oct_len;
  unsigned char * curve25519_public_key;
  unsigned char * curve25519_private_key;
  unsigned char * mlkem_public_key;
  size_t mlkem_public_key_len;
  unsigned char * mlkem_private_key;
  size_t mlkem_private_key_len;
};

c_struct key_exchange_state {
  ssh2_NB_states state;
  struct packet_require_state req_state;
  struct key_exchange_state_low key_state_low;
  unsigned char * data;
  size_t data_len;
  unsigned char * oldlocal;
  size_t oldlocal_len;
};

c_struct packet_queue_listener_state {
  ssh2_NB_states state;
  unsigned char packet[38];
  unsigned char * host;
  unsigned char * shost;
  uint32_t sender_channel;
  uint32_t initial_window_size;
  uint32_t packet_size;
  uint32_t port;
  uint32_t sport;
  uint32_t host_len;
  uint32_t shost_len;
  LIBSSH2_CHANNEL * channel;
};

c_struct packet_x11_open_state {
  ssh2_NB_states state;
  unsigned char packet[40];
  unsigned char * shost;
  uint32_t sender_channel;
  uint32_t initial_window_size;
  uint32_t packet_size;
  uint32_t sport;
  uint32_t shost_len;
  LIBSSH2_CHANNEL * channel;
};

c_struct packet_authagent_state {
  ssh2_NB_states state;
  unsigned char packet[39];
  uint32_t sender_channel;
  uint32_t initial_window_size;
  uint32_t packet_size;
  LIBSSH2_CHANNEL * channel;
};

c_struct channel_data {
  uint32_t id;
  uint32_t window_size_initial;
  uint32_t window_size;
  uint32_t packet_size;
  char close;
  char eof;
  char extended_data_ignore_mode;
};

c_pp "#pragma clang diagnostic push"
c_pp "#pragma clang diagnostic ignored \"-Wreserved-identifier\""
c_struct _LIBSSH2_CHANNEL {
  struct list_node node;
  unsigned char * channel_type;
  size_t channel_type_len;
  int exit_status;
  int exit_status_received;
  char * exit_signal;
  struct channel_data local;
  struct channel_data remote;
  uint32_t adjust_queue;
  size_t read_avail;
  LIBSSH2_SESSION * session;
  void * abstract;
  void (*close_cb)(LIBSSH2_SESSION *, void * *, LIBSSH2_CHANNEL *, void * *);
  ssh2_NB_states setenv_state;
  unsigned char * setenv_packet;
  size_t setenv_packet_len;
  unsigned char setenv_local_channel[4];
  struct packet_requirev_state setenv_packet_requirev_state;
  ssh2_NB_states reqPTY_state;
  unsigned char reqPTY_packet[297];
  size_t reqPTY_packet_len;
  unsigned char reqPTY_local_channel[4];
  struct packet_requirev_state reqPTY_packet_requirev_state;
  ssh2_NB_states reqX11_state;
  unsigned char * reqX11_packet;
  size_t reqX11_packet_len;
  unsigned char reqX11_local_channel[4];
  struct packet_requirev_state reqX11_packet_requirev_state;
  ssh2_NB_states process_state;
  unsigned char * process_packet;
  size_t process_packet_len;
  unsigned char process_local_channel[4];
  struct packet_requirev_state process_packet_requirev_state;
  ssh2_NB_states flush_state;
  size_t flush_refund_bytes;
  size_t flush_flush_bytes;
  ssh2_NB_states adjust_state;
  unsigned char adjust_adjust[9];
  ssh2_NB_states read_state;
  uint32_t read_local_id;
  ssh2_NB_states write_state;
  unsigned char write_packet[13];
  size_t write_packet_len;
  size_t write_bufwrite;
  ssh2_NB_states close_state;
  unsigned char close_packet[5];
  ssh2_NB_states wait_eof_state;
  ssh2_NB_states wait_closed_state;
  ssh2_NB_states free_state;
  ssh2_NB_states extData2_state;
  ssh2_NB_states req_auth_agent_try_state;
  ssh2_NB_states req_auth_agent_state;
  unsigned char req_auth_agent_packet[36];
  size_t req_auth_agent_packet_len;
  unsigned char req_auth_agent_local_channel[4];
  struct packet_requirev_state req_auth_agent_requirev_state;
  ssh2_NB_states sendsignal_state;
  unsigned char * sendsignal_packet;
  size_t sendsignal_packet_len;
};

c_pp "#pragma clang diagnostic pop"
c_fwd struct comp_method;

c_fwd struct crypt_method;

c_fwd struct mac_method;

c_struct endpoint_data {
  char * banner;
  unsigned char * kexinit;
  size_t kexinit_len;
  const struct crypt_method * crypt;
  void * crypt_abstract;
  const struct mac_method * mac;
  uint32_t seqno;
  void * mac_abstract;
  const struct comp_method * comp;
  void * comp_abstract;
  char * crypt_prefs;
  char * mac_prefs;
  char * comp_prefs;
  char * lang_prefs;
};

c_struct transportpacket {
  unsigned char buf[35000];
  unsigned char init[5];
  size_t writeidx;
  size_t readidx;
  uint32_t packet_length;
  uint8_t padding_length;
  size_t data_num;
  size_t total_num;
  unsigned char * payload;
  unsigned char * wptr;
  unsigned char outbuf[35000];
  ssize_t ototal_num;
  const unsigned char * odata;
  size_t olen;
  size_t osent;
};

c_pp "#pragma clang diagnostic push"
c_pp "#pragma clang diagnostic ignored \"-Wreserved-identifier\""
c_struct _LIBSSH2_PUBLICKEY {
  LIBSSH2_CHANNEL * channel;
  uint32_t version;
  ssh2_NB_states receive_state;
  unsigned char * receive_packet;
  size_t receive_packet_len;
  ssh2_NB_states add_state;
  unsigned char * add_packet;
  unsigned char * add_s;
  ssh2_NB_states remove_state;
  unsigned char * remove_packet;
  unsigned char * remove_s;
  ssh2_NB_states listFetch_state;
  unsigned char * listFetch_s;
  unsigned char listFetch_buffer[12];
  unsigned char * listFetch_data;
  size_t listFetch_data_len;
  libssh2_publickey_list * listFetch_list;
  unsigned long listFetch_keys;
  unsigned long listFetch_max_keys;
};

c_pp "#pragma clang diagnostic pop"
c_struct flags {
  int sigpipe;
  int compress;
  int quote_paths;
};

c_fwd struct hostkey_method;

c_fwd struct kex_method;

c_struct _LIBSSH2_SESSION {
  void * abstract;
  void * (*alloc)(size_t, void * *);
  void * (*realloc)(void *, size_t, void * *);
  void (*free)(void *, void * *);
  void (*ssh_msg_ignore)(LIBSSH2_SESSION *, const char *, int, void * *);
  void (*ssh_msg_debug)(LIBSSH2_SESSION *, int, const char *, int, const char *, int, void * *);
  void (*ssh_msg_disconnect)(LIBSSH2_SESSION *, int, const char *, int, const char *, int, void * *);
  int (*macerror)(LIBSSH2_SESSION *, const char *, int, void * *);
  void (*x11)(LIBSSH2_SESSION *, LIBSSH2_CHANNEL *, const char *, int, void * *);
  void (*authagent)(LIBSSH2_SESSION *, LIBSSH2_CHANNEL *, void * *);
  void (*addLocalIdentities)(LIBSSH2_SESSION *, void *, const char *, void * *);
  int (*agentSignCallback)(LIBSSH2_SESSION *, unsigned char *, unsigned int, const unsigned char *, unsigned int, unsigned char * *, unsigned int *, const char *, void * *);
  ssize_t (*send_cb)(libssh2_socket_t, const void *, size_t, int, void * *);
  ssize_t (*recv_cb)(libssh2_socket_t, void *, size_t, int, void * *);
  char * kex_prefs;
  char * hostkey_prefs;
  int state;
  struct flags flag;
  const struct kex_method * kex;
  unsigned int burn_optimistic_kexinit;
  unsigned char * session_id;
  uint32_t session_id_len;
  int api_block_mode;
  long api_timeout_ms;
  const struct hostkey_method * hostkey;
  void * server_hostkey_abstract;
  unsigned char * server_hostkey;
  uint32_t server_hostkey_len;
  unsigned char server_hostkey_sha1[20];
  int server_hostkey_sha1_valid;
  unsigned char server_hostkey_sha256[32];
  int server_hostkey_sha256_valid;
  char * server_sign_algorithms;
  char * sign_algo_prefs;
  int kex_strict;
  struct endpoint_data remote;
  struct endpoint_data local;
  struct list_head packets;
  struct list_head channels;
  uint32_t next_channel;
  struct list_head listeners;
  libssh2_socket_t socket_fd;
  int socket_state;
  int socket_block_directions;
  int socket_prev_blockstate;
  const char * err_msg;
  int err_code;
  int err_flags;
  struct transportpacket packet;
  ssh2_NB_states banner_TxRx_state;
  char banner_TxRx_banner[8192];
  ssize_t banner_TxRx_total_send;
  ssh2_NB_states kexinit_state;
  unsigned char * kexinit_data;
  size_t kexinit_data_len;
  ssh2_NB_states startup_state;
  unsigned char * startup_data;
  size_t startup_data_len;
  unsigned char startup_service[17];
  size_t startup_service_length;
  struct packet_require_state startup_req_state;
  struct key_exchange_state startup_key_state;
  ssh2_NB_states free_state;
  ssh2_NB_states disconnect_state;
  unsigned char disconnect_data[269];
  size_t disconnect_data_len;
  ssh2_NB_states readPack_state;
  int readPack_encrypted;
  ssh2_NB_states userauth_list_state;
  unsigned char * userauth_list_data;
  size_t userauth_list_data_len;
  char * userauth_banner;
  struct packet_requirev_state userauth_list_packet_requirev_state;
  ssh2_NB_states userauth_pswd_state;
  unsigned char * userauth_pswd_data;
  unsigned char userauth_pswd_data0;
  size_t userauth_pswd_data_len;
  char * userauth_pswd_newpw;
  int userauth_pswd_newpw_len;
  struct packet_requirev_state userauth_pswd_packet_requirev_state;
  ssh2_NB_states userauth_host_state;
  unsigned char * userauth_host_data;
  size_t userauth_host_data_len;
  unsigned char * userauth_host_packet;
  size_t userauth_host_packet_len;
  char * userauth_host_method;
  unsigned char * userauth_host_s;
  struct packet_requirev_state userauth_host_packet_requirev_state;
  ssh2_NB_states userauth_pblc_state;
  unsigned char * userauth_pblc_data;
  size_t userauth_pblc_data_len;
  unsigned char * userauth_pblc_packet;
  size_t userauth_pblc_packet_len;
  char * userauth_pblc_method;
  unsigned char * userauth_pblc_s;
  unsigned char * userauth_pblc_b;
  struct packet_requirev_state userauth_pblc_packet_requirev_state;
  ssh2_NB_states userauth_kybd_state;
  unsigned char * userauth_kybd_data;
  size_t userauth_kybd_data_len;
  unsigned char * userauth_kybd_packet;
  size_t userauth_kybd_packet_len;
  size_t userauth_kybd_auth_name_len;
  unsigned char * userauth_kybd_auth_name;
  size_t userauth_kybd_auth_instruction_len;
  unsigned char * userauth_kybd_auth_instruction;
  unsigned int userauth_kybd_num_prompts;
  int userauth_kybd_auth_failure;
  LIBSSH2_USERAUTH_KBDINT_PROMPT * userauth_kybd_prompts;
  LIBSSH2_USERAUTH_KBDINT_RESPONSE * userauth_kybd_responses;
  struct packet_requirev_state userauth_kybd_packet_requirev_state;
  ssh2_NB_states open_state;
  struct packet_requirev_state open_packet_requirev_state;
  LIBSSH2_CHANNEL * open_channel;
  unsigned char * open_packet;
  size_t open_packet_len;
  unsigned char * open_data;
  size_t open_data_len;
  uint32_t open_local_channel;
  ssh2_NB_states direct_state;
  unsigned char * direct_message;
  size_t direct_host_len;
  size_t direct_shost_len;
  size_t direct_message_len;
  ssh2_NB_states fwdLstn_state;
  unsigned char * fwdLstn_packet;
  uint32_t fwdLstn_host_len;
  uint32_t fwdLstn_packet_len;
  struct packet_requirev_state fwdLstn_packet_requirev_state;
  ssh2_NB_states pkeyInit_state;
  LIBSSH2_PUBLICKEY * pkeyInit_pkey;
  LIBSSH2_CHANNEL * pkeyInit_channel;
  unsigned char * pkeyInit_data;
  size_t pkeyInit_data_len;
  unsigned char pkeyInit_buffer[19];
  size_t pkeyInit_buffer_sent;
  ssh2_NB_states packAdd_state;
  LIBSSH2_CHANNEL * packAdd_channelp;
  struct packet_queue_listener_state packAdd_Qlstn_state;
  struct packet_x11_open_state packAdd_x11open_state;
  struct packet_authagent_state packAdd_authagent_state;
  ssh2_NB_states fullpacket_state;
  int fullpacket_macstate;
  size_t fullpacket_payload_len;
  int fullpacket_packet_type;
  uint32_t fullpacket_required_type;
  ssh2_NB_states sftpInit_state;
  LIBSSH2_SFTP * sftpInit_sftp;
  LIBSSH2_CHANNEL * sftpInit_channel;
  unsigned char sftpInit_buffer[9];
  size_t sftpInit_sent;
  ssh2_NB_states scpRecv_state;
  char * scpRecv_command;
  size_t scpRecv_command_len;
  unsigned char scpRecv_response[256];
  size_t scpRecv_response_len;
  long scpRecv_mode;
  libssh2_int64_t scpRecv_size;
  time_t scpRecv_mtime;
  time_t scpRecv_atime;
  LIBSSH2_CHANNEL * scpRecv_channel;
  ssh2_NB_states scpSend_state;
  char * scpSend_command;
  size_t scpSend_command_len;
  unsigned char scpSend_response[256];
  size_t scpSend_response_len;
  LIBSSH2_CHANNEL * scpSend_channel;
  libssh2_int64_t keepalive_interval;
  int keepalive_want_reply;
  libssh2_int64_t keepalive_last_sent;
  libssh2_int64_t packet_read_timeout;
};

c_struct kex_method {
  const char * name;
  int (*exchange_keys)(LIBSSH2_SESSION *, struct key_exchange_state_low *);
  void (*cleanup)(LIBSSH2_SESSION *, struct key_exchange_state_low *);
  long flags;
};

c_struct hostkey_method {
  const char * name;
  size_t hash_len;
  int (*init)(LIBSSH2_SESSION *, const unsigned char *, size_t, void * *);
  int (*initPEM)(LIBSSH2_SESSION *, const char *, const char *, size_t, const char *, void * *);
  int (*sig_verify)(LIBSSH2_SESSION *, const unsigned char *, size_t, const unsigned char *, size_t, void * *);
  int (*signv)(LIBSSH2_SESSION *, unsigned char * *, size_t *, int, const struct iovec *, void * *);
  int (*encrypt)(LIBSSH2_SESSION *, unsigned char * *, size_t *, const unsigned char *, size_t, void * *);
  int (*dtor)(LIBSSH2_SESSION *, void * *);
};

c_struct crypt_method {
  const char * name;
  const char * pem_annotation;
  int blocksize;
  int iv_len;
  int secret_len;
  int auth_len;
  long flags;
  int (*init)(LIBSSH2_SESSION *, const struct crypt_method *, unsigned char *, int *, unsigned char *, int *, int, int, void * *);
  int (*get_len)(LIBSSH2_SESSION *, unsigned int, unsigned char *, size_t, unsigned int *, void * *);
  int (*crypt)(LIBSSH2_SESSION *, unsigned int, unsigned char *, size_t, void * *, int);
  int (*dtor)(LIBSSH2_SESSION *, void * *);
  const EVP_CIPHER * (*algo)(void);
};

c_struct comp_method {
  const char * name;
  int compress;
  int use_in_auth;
  int (*init)(LIBSSH2_SESSION *, int, void * *);
  int (*comp)(LIBSSH2_SESSION *, unsigned char *, size_t *, const unsigned char *, size_t, void * *);
  int (*decomp)(LIBSSH2_SESSION *, unsigned char * *, size_t *, size_t, const unsigned char *, size_t, void * *);
  int (*dtor)(LIBSSH2_SESSION *, int, void * *);
};

c_proto int ssh2_openssh_pem_parse(LIBSSH2_SESSION * session, const char * filename, const char * blob, size_t blob_len, const char * passphrase, struct string_buf * * decrypted_buf);

c_proto int ssh2_pem_ecdsa_curve_type_from_name(const char * name, size_t name_len, ssh2_curve_type * out_curve);

c_fn void ssh2_crypto_init(void)
  requires true;
  ensures true;
{
}

c_fn int ssh2_hash_init(EVP_MD_CTX * * ctx, const EVP_MD * alg) {
  *ctx = EVP_MD_CTX_new();
  if (!*ctx)
    return 0;
  if (EVP_DigestInit_ex(*ctx, alg, ((void *)0)))
    return 1;
  EVP_MD_CTX_free(*ctx);
  *ctx = ((void *)0);
  return 0;
}

c_fn int ssh2_hash_final(EVP_MD_CTX * * ctx, void * digest, size_t digest_len) {
  int ret = EVP_DigestFinal_ex(*ctx, digest, ((void *)0));
  (void)digest_len;
  EVP_MD_CTX_free(*ctx);
  *ctx = ((void *)0);
  return ret;
}

c_fn int ssh2_hmac_ctx_init(EVP_MAC_CTX * * ctx) {
  *ctx = ((void *)0);
  return 1;
}

c_fn int ssh2_hmac_init(EVP_MAC_CTX * * ctx, const char * alg, void * key, size_t key_len) {
  EVP_MAC * mac;
  OSSL_PARAM params[3];
  mac = EVP_MAC_fetch(((void *)0), "HMAC", ((void *)0));
  if (!mac)
    return 0;
  *ctx = EVP_MAC_CTX_new(mac);
  EVP_MAC_free(mac);
  if (!*ctx)
    return 0;
  params[0] = OSSL_PARAM_construct_octet_string("key", key, key_len);
  params[1] = OSSL_PARAM_construct_utf8_string("digest", (char *)((void *)(uintptr_t)(const void *)(alg)), 0);
  params[2] = OSSL_PARAM_construct_end();
  return EVP_MAC_init(*ctx, ((void *)0), 0, params);
}

c_fn int ssh2_hmac_final(EVP_MAC_CTX * * ctx, void * mac, size_t mac_len) {
  return EVP_MAC_final(*ctx, mac, ((void *)0), mac_len);
}

c_fn void ssh2_hmac_cleanup(EVP_MAC_CTX * * ctx) {
  EVP_MAC_CTX_free(*ctx);
}

c_proto static int ossl_key_from_openssh(LIBSSH2_SESSION * session, void * * key_ctx, const char * want_method, char * * method, unsigned char * * pubkeydata, size_t * pubkeydata_len, const char * privkeyfile, const char * privkeyblob, size_t privkeyblob_len, const char * passphrase);

c_fn static unsigned char * ossl_write_bn(unsigned char * buf, const BIGNUM * bn, int bn_bytes) {
  unsigned char * p = buf;
  p += 4;
  if (bn_bytes <= 1) {
    ssh2_htonu32(p - 4, 0);
    return p;
  }
  *p = 0;
  BN_bn2bin(bn, p + 1);
  if (!(p[1] & 128))
    memmove(p, p + 1, .-bn_bytes);
  ssh2_htonu32(p - 4, bn_bytes);
  return p + bn_bytes;
}

c_fn int ssh2_random(unsigned char * buf, size_t len) {
  if (len > 2147483647)
    return -1;
  return RAND_bytes(buf, (int)len) == 1 ? 0 : -1;
}

c_fn int ssh2_rsa_new(EVP_PKEY * * rsa, LIBSSH2_SESSION * session, const unsigned char * edata, size_t elen, const unsigned char * ndata, size_t nlen, const unsigned char * ddata, size_t dlen, const unsigned char * pdata, size_t plen, const unsigned char * qdata, size_t qlen, const unsigned char * e1data, size_t e1len, const unsigned char * e2data, size_t e2len, const unsigned char * coeffdata, size_t coefflen) {
  int ret = 0;
  EVP_PKEY_CTX * ctx = ((void *)0);
  OSSL_PARAM params[4];
  int param_num = 0;
  unsigned char * nbuf = ((void *)0);
  unsigned char * ebuf = ((void *)0);
  unsigned char * dbuf = ((void *)0);
  (void)pdata;
  (void)plen;
  (void)qdata;
  (void)qlen;
  (void)e1data;
  (void)e1len;
  (void)e2data;
  (void)e2len;
  (void)coeffdata;
  (void)coefflen;
  *rsa = ((void *)0);
  if (ndata && nlen > 0) {
    nbuf = (session)->alloc(nlen, &(session)->abstract);
    if (nbuf) {
      memcpy(nbuf, ndata, nlen);
      ssh2_swap_bytes(nbuf, nlen);
      params[param_num++] = OSSL_PARAM_construct_BN("n", nbuf, nlen);
    } else
      goto fail;
  }
  if (edata && elen > 0) {
    ebuf = (session)->alloc(elen, &(session)->abstract);
    if (ebuf) {
      memcpy(ebuf, edata, elen);
      ssh2_swap_bytes(ebuf, elen);
      params[param_num++] = OSSL_PARAM_construct_BN("e", ebuf, elen);
    } else
      goto fail;
  }
  if (ddata && dlen > 0) {
    dbuf = (session)->alloc(dlen, &(session)->abstract);
    if (dbuf) {
      memcpy(dbuf, ddata, dlen);
      ssh2_swap_bytes(dbuf, dlen);
      params[param_num++] = OSSL_PARAM_construct_BN("d", dbuf, dlen);
    } else
      goto fail;
  }
  params[param_num] = OSSL_PARAM_construct_end();
  ctx = EVP_PKEY_CTX_new_id(6, ((void *)0));
  if (ctx && EVP_PKEY_fromdata_init(ctx) > 0)
    ret = EVP_PKEY_fromdata(ctx, rsa, ((((4 | 128)) | 2) | 1), params);
  fail:
  ssh2_zero_free(session, nbuf, nlen);
  ssh2_zero_free(session, ebuf, elen);
  ssh2_zero_free(session, dbuf, dlen);
  EVP_PKEY_CTX_free(ctx);
  return ret == 1 ? 0 : -1;
}

c_fn int ssh2_rsa_sha2_verify(EVP_PKEY * rsa, LIBSSH2_SESSION * session, size_t hash_len, const unsigned char * sig, size_t sig_len, const unsigned char * m, size_t m_len) {
  EVP_PKEY_CTX * ctx = ((void *)0);
  const EVP_MD * md = ((void *)0);
  int ret;
  int nid_type;
  unsigned char * hash = (session)->alloc(hash_len, &(session)->abstract);
  if (!hash)
    return -1;
  if (hash_len == 32) {
    nid_type = 672;
    ret = ssh2_hash(EVP_sha256(), m, m_len, hash, hash_len);
  } else
    if (hash_len == 64) {
      nid_type = 674;
      ret = ssh2_hash(EVP_sha512(), m, m_len, hash, hash_len);
    } else {
      nid_type = 0;
      ret = 0;
    }
  if (!ret) {
    (session)->free(hash, &(session)->abstract);
    return -1;
  }
  ret = 0;
  ctx = EVP_PKEY_CTX_new(rsa, ((void *)0));
  if (nid_type == 672)
    md = EVP_sha256();
  else
    if (nid_type == 674)
      md = EVP_sha512();
  if (ctx && md && EVP_PKEY_verify_init(ctx) > 0 && EVP_PKEY_CTX_set_rsa_padding(ctx, 1) > 0 && EVP_PKEY_CTX_set_signature_md(ctx, md) > 0)
    ret = EVP_PKEY_verify(ctx, sig, sig_len, hash, hash_len);
  if (ctx)
    EVP_PKEY_CTX_free(ctx);
  (session)->free(hash, &(session)->abstract);
  return ret == 1 ? 0 : -1;
}

c_fn ssh2_curve_type ssh2_ecdsa_get_curve_type(const EVP_PKEY * ec_ctx) {
  int bits = 0;
  EVP_PKEY_get_int_param(ec_ctx, "bits", &bits);
  if (bits == 256)
    return SSH2_EC_CURVE_NISTP256;
  else
    if (bits == 384)
      return SSH2_EC_CURVE_NISTP384;
    else
      if (bits == 521)
        return SSH2_EC_CURVE_NISTP521;
  return SSH2_EC_CURVE_NISTP256;
}

c_fn int ssh2_ecdsa_curve_name_with_octal_new(EVP_PKEY * * ec_ctx, LIBSSH2_SESSION * session, const unsigned char * publickey_encoded, size_t publickey_encoded_len, ssh2_curve_type curve) {
  int ret = 0;
  EVP_PKEY_CTX * ctx = EVP_PKEY_CTX_new_id(408, ((void *)0));
  const char * n = EC_curve_nid2nist(curve);
  char * group_name = ((void *)0);
  unsigned char * data = ((void *)0);
  if (!ctx)
    return -1;
  if (n)
    group_name = ssh2_calloc(session, strlen(n) + 1);
  if (publickey_encoded_len > 0)
    data = (session)->alloc(publickey_encoded_len, &(session)->abstract);
  if (group_name && data) {
    OSSL_PARAM params[3] = { { 0, 0, 0, 0, 0 } };
    memcpy(group_name, n, strlen(n) + 1);
    memcpy(data, publickey_encoded, publickey_encoded_len);
    params[0] = OSSL_PARAM_construct_utf8_string("group", group_name, 0);
    params[1] = OSSL_PARAM_construct_octet_string("pub", data, publickey_encoded_len);
    params[2] = OSSL_PARAM_construct_end();
    if (EVP_PKEY_fromdata_init(ctx) > 0)
      ret = EVP_PKEY_fromdata(ctx, ec_ctx, (((4 | 128)) | 2), params);
    else
      ret = -1;
  } else
    ret = -1;
  if (group_name)
    ssh2_zero_free(session, group_name, strlen(n) + 1);
  ssh2_zero_free(session, data, publickey_encoded_len);
  EVP_PKEY_CTX_free(ctx);
  return ret == 1 ? 0 : -1;
}

c_fn int ssh2_ecdsa_verify(EVP_PKEY * ec_ctx, LIBSSH2_SESSION * session, const unsigned char * r, size_t r_len, const unsigned char * s, size_t s_len, const unsigned char * m, size_t m_len) {
  int ret = 0;
  ssh2_curve_type curve = ssh2_ecdsa_get_curve_type(ec_ctx);
  EVP_PKEY_CTX * ctx = ((void *)0);
  unsigned char * der = ((void *)0);
  int der_len = 0;
  ECDSA_SIG * ecdsa_sig;
  BIGNUM * pr;
  BIGNUM * ps;
  (void)session;
  pr = BN_new();
  if (!pr)
    return -1;
  ps = BN_new();
  if (!ps) {
    BN_free(pr);
    return -1;
  }
  ecdsa_sig = ECDSA_SIG_new();
  if (!ecdsa_sig) {
    BN_free(pr);
    BN_free(ps);
    return -1;
  }
  BN_bin2bn(r, (int)r_len, pr);
  BN_bin2bn(s, (int)s_len, ps);
  ECDSA_SIG_set0(ecdsa_sig, pr, ps);
  ctx = EVP_PKEY_CTX_new(ec_ctx, ((void *)0));
  if (!ctx) {
    ret = -1;
    goto cleanup;
  }
  der_len = i2d_ECDSA_SIG(ecdsa_sig, &der);
  if (der_len <= 0) {
    ret = -1;
    goto cleanup;
  }
  if (curve == SSH2_EC_CURVE_NISTP256) {
    unsigned char hash[32];
    if (ssh2_hash(EVP_sha256(), m, m_len, hash, (sizeof((hash))))) {
      ret = EVP_PKEY_verify_init(ctx);
      if (ret > 0)
        ret = EVP_PKEY_verify(ctx, der, der_len, hash, (sizeof((hash))));
    }
  } else
    if (curve == SSH2_EC_CURVE_NISTP384) {
      unsigned char hash[48];
      if (ssh2_hash(EVP_sha384(), m, m_len, hash, (sizeof((hash))))) {
        ret = EVP_PKEY_verify_init(ctx);
        if (ret > 0)
          ret = EVP_PKEY_verify(ctx, der, der_len, hash, (sizeof((hash))));
      }
    } else
      if (curve == SSH2_EC_CURVE_NISTP521) {
        unsigned char hash[64];
        if (ssh2_hash(EVP_sha512(), m, m_len, hash, (sizeof((hash))))) {
          ret = EVP_PKEY_verify_init(ctx);
          if (ret > 0)
            ret = EVP_PKEY_verify(ctx, der, der_len, hash, (sizeof((hash))));
        }
      }
  cleanup:
  if (ctx)
    EVP_PKEY_CTX_free(ctx);
  if (der)
    CRYPTO_free(der, __FILE__, 885);
  if (ecdsa_sig)
    ECDSA_SIG_free(ecdsa_sig);
  return ret == 1 ? 0 : -1;
}

c_fn int ssh2_cipher_init(EVP_CIPHER_CTX * * ctx, const EVP_CIPHER * (*algo)(void), unsigned char * iv, unsigned char * secret, int encrypt) {
  const int is_aesgcm = (algo == EVP_aes_128_gcm) || (algo == EVP_aes_256_gcm);
  int rc;
  *ctx = EVP_CIPHER_CTX_new();
  rc = !EVP_CipherInit(*ctx, algo(), secret, iv, encrypt);
  if (is_aesgcm)
    rc |= !EVP_CIPHER_CTX_ctrl(*ctx, 18, -1, iv);
  return rc;
}

c_fn int ssh2_cipher_crypt(EVP_CIPHER_CTX * * ctx, const EVP_CIPHER * (*algo)(void), int encrypt, unsigned char * block, size_t blocksize, int firstlast) {
  unsigned char buf[32];
  int ret = 1;
  int rc = 1;
  const int is_aesgcm = (algo == EVP_aes_128_gcm) || (algo == EVP_aes_256_gcm);
  char lastiv[1];
  const int authlen = is_aesgcm ? 16 : 0;
  const int aadlen = (is_aesgcm && ((firstlast) & 1)) ? 4 : 0;
  const int authenticationtag = ((firstlast) & 2) ? authlen : 0;
  unsigned int cryptlen;
  (void)algo;
  if (blocksize > (sizeof((buf))) || blocksize < (size_t)(aadlen + authenticationtag))
    return 1;
  cryptlen = (unsigned int)blocksize - aadlen - authenticationtag;
  if (((firstlast) & 1)) {
    if (is_aesgcm)
      ret = EVP_CIPHER_CTX_ctrl(*ctx, 19, 1, lastiv);
    if (aadlen)
      ret = EVP_Cipher(*ctx, ((void *)0), block, aadlen);
  }
  if (((firstlast) & 2) && is_aesgcm && !encrypt)
    ret = EVP_CIPHER_CTX_ctrl(*ctx, 17, authlen, block + blocksize - authlen);
  if (cryptlen > 0)
    ret = EVP_Cipher(*ctx, buf + aadlen, block + aadlen, cryptlen);
  if (ret != -1) {
    if (((firstlast) & 2)) {
      ret = EVP_Cipher(*ctx, ((void *)0), ((void *)0), 0);
      if (ret < 0)
        ret = 0;
      else {
        ret = 1;
        if (is_aesgcm && encrypt) {
          ((void)(0));
          ret = EVP_CIPHER_CTX_ctrl(*ctx, 16, authlen, block + blocksize - authenticationtag);
        }
      }
    }
    memcpy(block + aadlen, buf + aadlen, cryptlen);
    rc = !ret;
  }
  return rc;
}

c_fn static int ossl_passphrase_cb(char * buf, int size, int rwflag, void * passphrase) {
  int passphrase_len = (int)strlen(passphrase);
  (void)rwflag;
  if (passphrase_len > (size - 1))
    passphrase_len = size - 1;
  memcpy(buf, passphrase, passphrase_len);
  buf[passphrase_len] = '\x00';
  return passphrase_len;
}

c_fn static unsigned char * ossl_rsa_to_pubkey(LIBSSH2_SESSION * session, const EVP_PKEY * rsa, size_t * key_len) {
  static const char method_name[8] = "ssh-rsa";
  int e_bytes;
  int n_bytes;
  size_t len;
  unsigned char * key = ((void *)0);
  unsigned char * p;
  BIGNUM * e = ((void *)0);
  BIGNUM * n = ((void *)0);
  EVP_PKEY_get_bn_param(rsa, "e", &e);
  EVP_PKEY_get_bn_param(rsa, "n", &n);
  if (!e || !n)
    goto fail;
  e_bytes = ((BN_num_bits(e) + 7) / 8) + 1;
  n_bytes = ((BN_num_bits(n) + 7) / 8) + 1;
  len = 4 + (sizeof((method_name))) - 1 + 4 + e_bytes + 4 + n_bytes;
  key = p = (session)->alloc(len, &(session)->abstract);
  if (!key)
    goto fail;
  ssh2_htonu32(p, (sizeof((method_name))) - 1);
  p += 4;
  memcpy(p, method_name, (sizeof((method_name))) - 1);
  p += (sizeof((method_name))) - 1;
  p = ossl_write_bn(p, e, e_bytes);
  p = ossl_write_bn(p, n, n_bytes);
  *key_len = (size_t)(p - key);
  fail:
  BN_clear_free(e);
  BN_clear_free(n);
  return key;
}

c_fn static int ossl_rsa_evp_to_pubkey(LIBSSH2_SESSION * session, char * * method, unsigned char * * pubkeydata, size_t * pubkeydata_len, const EVP_PKEY * pk) {
  static const char method_name[8] = "ssh-rsa";
  const EVP_PKEY * rsa;
  unsigned char * key;
  char * method_buf = ((void *)0);
  size_t key_len;
  do {
  } while (0);
  rsa = pk;
  if (!rsa)
    goto alloc_error;
  method_buf = (session)->alloc((sizeof((method_name))), &(session)->abstract);
  if (!method_buf)
    goto alloc_error;
  key = ossl_rsa_to_pubkey(session, rsa, &key_len);
  if (!key)
    goto alloc_error;
  memcpy(method_buf, method_name, (sizeof((method_name))));
  *method = method_buf;
  *pubkeydata = key;
  if (pubkeydata_len)
    *pubkeydata_len = key_len;
  return 0;
  alloc_error:
  if (method_buf)
    (session)->free(method_buf, &(session)->abstract);
  return ssh2_err(session, (-6), "Unable to allocate memory for private key data");
}

c_fn static int ossl_rsa_openssh_priv_to_pubkey(LIBSSH2_SESSION * session, struct string_buf * decrypted, char * * method, unsigned char * * pubkeydata, size_t * pubkeydata_len, EVP_PKEY * * rsa) {
  int rc = 0;
  size_t nlen;
  size_t elen;
  size_t dlen;
  size_t plen;
  size_t qlen;
  size_t coefflen;
  size_t commentlen;
  unsigned char * n;
  unsigned char * e;
  unsigned char * d;
  unsigned char * p;
  unsigned char * q;
  unsigned char * coeff;
  unsigned char * comment;
  EVP_PKEY * ctx = ((void *)0);
  do {
  } while (0);
  if (ssh2_get_bignum_bytes(decrypted, &n, &nlen)) {
    ssh2_err(session, (-14), "RSA no n");
    return -1;
  }
  if (ssh2_get_bignum_bytes(decrypted, &e, &elen)) {
    ssh2_err(session, (-14), "RSA no e");
    return -1;
  }
  if (ssh2_get_bignum_bytes(decrypted, &d, &dlen)) {
    ssh2_err(session, (-14), "RSA no d");
    return -1;
  }
  if (ssh2_get_bignum_bytes(decrypted, &coeff, &coefflen)) {
    ssh2_err(session, (-14), "RSA no coeff");
    return -1;
  }
  if (ssh2_get_bignum_bytes(decrypted, &p, &plen)) {
    ssh2_err(session, (-14), "RSA no p");
    return -1;
  }
  if (ssh2_get_bignum_bytes(decrypted, &q, &qlen)) {
    ssh2_err(session, (-14), "RSA no q");
    return -1;
  }
  if (ssh2_get_string(decrypted, &comment, &commentlen)) {
    ssh2_err(session, (-14), "RSA no comment");
    return -1;
  }
  rc = ssh2_rsa_new(&ctx, session, e, elen, n, nlen, d, dlen, p, plen, q, qlen, ((void *)0), 0, ((void *)0), 0, coeff, coefflen);
  if (rc) {
    do {
    } while (0);
    goto fail;
  }
  if (ctx && pubkeydata && method) {
    EVP_PKEY * pk = ctx;
    rc = ossl_rsa_evp_to_pubkey(session, method, pubkeydata, pubkeydata_len, pk);
  }
  if (rsa)
    *rsa = ctx;
  else
    (EVP_PKEY_free(ctx), (void)(session));
  return rc;
  fail:
  if (ctx)
    (EVP_PKEY_free(ctx), (void)(session));
  return ssh2_err(session, (-6), "Unable to allocate memory for private key data");
}

c_fn int ssh2_rsa_new_priv(EVP_PKEY * * rsa, LIBSSH2_SESSION * session, const char * filename, const char * blob, size_t blob_len, const char * passphrase) {
  int rc = 0;
  BIO * bp;
  do {
  } while (0);
  *rsa = ((void *)0);
  if (filename)
    bp = BIO_new_file(filename, "r");
  else
    bp = BIO_new_mem_buf(blob, (int)blob_len);
  if (bp)
    *rsa = PEM_read_bio_PrivateKey(bp, ((void *)0), ossl_passphrase_cb, ((void *)(uintptr_t)(const void *)(passphrase)));
  BIO_free(bp);
  if (*rsa && EVP_PKEY_get_id(*rsa) != 6) {
    (EVP_PKEY_free(*rsa), (void)(session));
    *rsa = ((void *)0);
    return ssh2_err(session, (-14), "Private key is not an RSA key");
  }
  if (!*rsa)
    rc = ossl_key_from_openssh(session, (void * *)rsa, "ssh-rsa", ((void *)0), ((void *)0), ((void *)0), filename, blob, blob_len, passphrase);
  return rc;
}

c_fn int ssh2_curve25519_new(LIBSSH2_SESSION * session, unsigned char * * out_public_key, unsigned char * * out_private_key) {
  EVP_PKEY * key = ((void *)0);
  EVP_PKEY_CTX * pctx = ((void *)0);
  unsigned char * priv = ((void *)0);
  unsigned char * pub = ((void *)0);
  size_t privLen;
  size_t pubLen;
  int rc = -1;
  pctx = EVP_PKEY_CTX_new_id(1034, ((void *)0));
  if (!pctx)
    return -1;
  if (EVP_PKEY_keygen_init(pctx) != 1 || EVP_PKEY_keygen(pctx, &key) != 1) {
    goto clean_exit;
  }
  if (out_private_key) {
    privLen = 32;
    priv = (session)->alloc(privLen, &(session)->abstract);
    if (!priv)
      goto clean_exit;
    if (EVP_PKEY_get_raw_private_key(key, priv, &privLen) != 1 || privLen != 32) {
      goto clean_exit;
    }
    *out_private_key = priv;
    priv = ((void *)0);
  }
  if (out_public_key) {
    pubLen = 32;
    pub = (session)->alloc(pubLen, &(session)->abstract);
    if (!pub)
      goto clean_exit;
    if (EVP_PKEY_get_raw_public_key(key, pub, &pubLen) != 1 || pubLen != 32) {
      goto clean_exit;
    }
    *out_public_key = pub;
    pub = ((void *)0);
  }
  rc = 0;
  clean_exit:
  if (pctx)
    EVP_PKEY_CTX_free(pctx);
  if (key)
    EVP_PKEY_free(key);
  if (priv)
    (session)->free(priv, &(session)->abstract);
  if (pub)
    (session)->free(pub, &(session)->abstract);
  return rc;
}

c_fn static int ossl_ed25519_evp_to_pubkey(LIBSSH2_SESSION * session, char * * method, unsigned char * * pubkeydata, size_t * pubkeydata_len, const EVP_PKEY * pk) {
  static const char method_name[12] = "ssh-ed25519";
  char * method_buf = ((void *)0);
  size_t rawKeyLen = 0;
  unsigned char * pub_key = ((void *)0);
  size_t key_len = 0;
  unsigned char * p = ((void *)0);
  do {
  } while (0);
  method_buf = (session)->alloc((sizeof((method_name))), &(session)->abstract);
  if (!method_buf) {
    ssh2_err(session, (-6), "Unable to allocate memory for private key data");
    goto fail;
  }
  memcpy(method_buf, method_name, (sizeof((method_name))));
  if (EVP_PKEY_get_raw_public_key(pk, ((void *)0), &rawKeyLen) != 1) {
    ssh2_err(session, (-14), "EVP_PKEY_get_raw_public_key failed");
    goto fail;
  }
  key_len = 4 + (sizeof((method_name))) - 1 + 4 + rawKeyLen;
  pub_key = p = (session)->alloc(key_len, &(session)->abstract);
  if (!pub_key) {
    ssh2_err(session, (-6), "Unable to allocate memory for private key data");
    goto fail;
  }
  ssh2_store_str(&p, method_name, (sizeof((method_name))) - 1);
  ssh2_store_u32(&p, (uint32_t)rawKeyLen);
  if (EVP_PKEY_get_raw_public_key(pk, p, &rawKeyLen) != 1) {
    ssh2_err(session, (-14), "EVP_PKEY_get_raw_public_key failed");
    goto fail;
  }
  *method = method_buf;
  *pubkeydata = pub_key;
  if (pubkeydata_len)
    *pubkeydata_len = key_len;
  return 0;
  fail:
  if (method_buf)
    (session)->free(method_buf, &(session)->abstract);
  if (pub_key)
    (session)->free(pub_key, &(session)->abstract);
  return -1;
}

c_fn static int ossl_ed25519_openssh_priv_to_pubkey(LIBSSH2_SESSION * session, struct string_buf * decrypted, char * * method, unsigned char * * pubkeydata, size_t * pubkeydata_len, EVP_PKEY * * ed_ctx) {
  static const char method_name[12] = "ssh-ed25519";
  EVP_PKEY * ctx = ((void *)0);
  char * method_buf = ((void *)0);
  unsigned char * key = ((void *)0);
  int i;
  unsigned char * pub_key;
  unsigned char * priv_key;
  unsigned char * buf;
  size_t key_len = 0;
  size_t tmp_len = 0;
  unsigned char * p;
  do {
  } while (0);
  if (ssh2_get_string(decrypted, &pub_key, &tmp_len) || tmp_len != 32) {
    ssh2_err(session, (-14), "Wrong public key length");
    return -1;
  }
  if (ssh2_get_string(decrypted, &priv_key, &tmp_len) || tmp_len != 64) {
    ssh2_err(session, (-14), "Wrong private key length");
    goto clean_exit;
  }
  ctx = EVP_PKEY_new_raw_private_key(1087, ((void *)0), priv_key, 32);
  if (ssh2_get_string(decrypted, &buf, &tmp_len)) {
    ssh2_err(session, (-14), "Unable to read comment");
    goto clean_exit;
  }
  if (tmp_len > 0 && tmp_len <= 2147483647)
    do {
    } while (0);
  i = 1;
  while (decrypted->dataptr < decrypted->data + decrypted->len) {
    if (*decrypted->dataptr != i) {
      ssh2_err(session, (-14), "Wrong padding");
      goto clean_exit;
    }
    i++;
    decrypted->dataptr++;
  }
  do {
  } while (0);
  method_buf = (session)->alloc((sizeof((method_name))), &(session)->abstract);
  if (!method_buf) {
    ssh2_err(session, (-6), "Unable to allocate memory for ED25519 key");
    goto clean_exit;
  }
  key_len = 4 + (sizeof((method_name))) - 1 + 4 + 32;
  key = p = ssh2_calloc(session, key_len);
  if (!key) {
    ssh2_err(session, (-6), "Unable to allocate memory for ED25519 key");
    goto clean_exit;
  }
  ssh2_store_str(&p, method_name, (sizeof((method_name))) - 1);
  ssh2_store_str(&p, pub_key, 32);
  memcpy(method_buf, method_name, (sizeof((method_name))));
  if (method)
    *method = method_buf;
  else
    (session)->free(method_buf, &(session)->abstract);
  if (pubkeydata)
    *pubkeydata = key;
  else
    (session)->free(key, &(session)->abstract);
  if (pubkeydata_len)
    *pubkeydata_len = key_len;
  if (ed_ctx)
    *ed_ctx = ctx;
  else
    if (ctx)
      (EVP_PKEY_free(ctx), (void)(session));
  return 0;
  clean_exit:
  if (ctx)
    (EVP_PKEY_free(ctx), (void)(session));
  if (method_buf)
    (session)->free(method_buf, &(session)->abstract);
  if (key)
    (session)->free(key, &(session)->abstract);
  return -1;
}

c_fn static int ossl_ed25519_sk_openssh_priv_to_pubkey(LIBSSH2_SESSION * session, struct string_buf * decrypted, char * * method, unsigned char * * pubkeydata, size_t * pubkeydata_len, unsigned char * flags, const char * * application, const unsigned char * * key_handle, size_t * key_handle_len, EVP_PKEY * * ed_ctx) {
  static const char method_name[27] = "sk-ssh-ed25519@openssh.com";
  EVP_PKEY * ctx = ((void *)0);
  char * method_buf = ((void *)0);
  unsigned char * key = ((void *)0);
  unsigned char * pub_key;
  unsigned char * app;
  size_t key_len = 0;
  size_t app_len = 0;
  size_t tmp_len = 0;
  unsigned char * p;
  do {
  } while (0);
  if (ssh2_get_string(decrypted, &pub_key, &tmp_len) || tmp_len != 32) {
    ssh2_err(session, (-14), "Wrong public key length");
    return -1;
  }
  if (ssh2_get_string(decrypted, &app, &app_len)) {
    ssh2_err(session, (-14), "No SK application.");
    return -1;
  }
  if (flags && ssh2_get_byte(decrypted, flags)) {
    ssh2_err(session, (-14), "No SK flags.");
    return -1;
  }
  if (key_handle && key_handle_len) {
    unsigned char * handle = ((void *)0);
    if (ssh2_get_string(decrypted, &handle, key_handle_len)) {
      ssh2_err(session, (-14), "No SK key_handle.");
      return -1;
    }
    if (*key_handle_len > 0) {
      *key_handle = (session)->alloc(*key_handle_len, &(session)->abstract);
      if (*key_handle)
        memcpy(((void *)(uintptr_t)(const void *)(*key_handle)), handle, *key_handle_len);
    }
  }
  ctx = EVP_PKEY_new_raw_public_key(1087, ((void *)0), pub_key, 32);
  do {
  } while (0);
  method_buf = (session)->alloc((sizeof((method_name))), &(session)->abstract);
  if (!method_buf) {
    ssh2_err(session, (-6), "Unable to allocate memory for ED25519 key");
    goto clean_exit;
  }
  key_len = 4 + (sizeof((method_name))) - 1 + 4 + 32 + 4 + app_len;
  key = p = ssh2_calloc(session, key_len);
  if (!key) {
    ssh2_err(session, (-6), "Unable to allocate memory for ED25519 key");
    goto clean_exit;
  }
  ssh2_store_str(&p, method_name, (sizeof((method_name))) - 1);
  ssh2_store_str(&p, pub_key, 32);
  ssh2_store_str(&p, app, app_len);
  if (application && app_len > 0) {
    *application = (session)->alloc(app_len + 1, &(session)->abstract);
    if (!*application) {
      ssh2_err(session, (-6), "Unable to allocate memory for ED25519 application");
      goto clean_exit;
    }
    explicit_bzero(((void *)(uintptr_t)(const void *)(*application)), app_len + 1);
    memcpy(((void *)(uintptr_t)(const void *)(*application)), app, app_len);
  }
  memcpy(method_buf, method_name, (sizeof((method_name))));
  if (method)
    *method = method_buf;
  else
    (session)->free(method_buf, &(session)->abstract);
  if (pubkeydata)
    *pubkeydata = key;
  else
    (session)->free(key, &(session)->abstract);
  if (pubkeydata_len)
    *pubkeydata_len = key_len;
  if (ed_ctx)
    *ed_ctx = ctx;
  else
    if (ctx)
      (EVP_PKEY_free(ctx), (void)(session));
  return 0;
  clean_exit:
  if (ctx)
    (EVP_PKEY_free(ctx), (void)(session));
  if (method_buf)
    (session)->free(method_buf, &(session)->abstract);
  if (key)
    (session)->free(key, &(session)->abstract);
  if (application && *application) {
    (session)->free(((void *)(uintptr_t)(const void *)(*application)), &(session)->abstract);
    *application = ((void *)0);
  }
  if (key_handle && *key_handle) {
    (session)->free(((void *)(uintptr_t)(const void *)(*key_handle)), &(session)->abstract);
    *key_handle = ((void *)0);
  }
  return -1;
}

c_fn int ssh2_ed25519_new_priv(EVP_PKEY * * ed_ctx, LIBSSH2_SESSION * session, const char * filename, const char * blob, size_t blob_len, const char * passphrase) {
  int rc = 0;
  BIO * bp = ((void *)0);
  do {
  } while (0);
  *ed_ctx = ((void *)0);
  if (filename)
    bp = BIO_new_file(filename, "r");
  else
    bp = BIO_new_mem_buf(blob, (int)blob_len);
  if (bp)
    *ed_ctx = PEM_read_bio_PrivateKey(bp, ((void *)0), ossl_passphrase_cb, ((void *)(uintptr_t)(const void *)(passphrase)));
  BIO_free(bp);
  if (*ed_ctx && EVP_PKEY_get_id(*ed_ctx) != 1087) {
    (EVP_PKEY_free(*ed_ctx), (void)(session));
    *ed_ctx = ((void *)0);
    return ssh2_err(session, (-14), "Private key is not an ED25519 key");
  }
  if (!*ed_ctx)
    rc = ossl_key_from_openssh(session, (void * *)ed_ctx, "ssh-ed25519", ((void *)0), ((void *)0), ((void *)0), filename, blob, blob_len, passphrase);
  return rc;
}

c_fn int ssh2_ed25519_new_public(EVP_PKEY * * ed_ctx, LIBSSH2_SESSION * session, const unsigned char * raw_pub_key, const size_t key_len) {
  EVP_PKEY * ctx = ((void *)0);
  if (!ed_ctx)
    return -1;
  ctx = EVP_PKEY_new_raw_public_key(1087, ((void *)0), raw_pub_key, key_len);
  if (!ctx)
    return ssh2_err(session, (-14), "could not create ED25519 public key");
  *ed_ctx = ctx;
  return 0;
}

c_fn int ssh2_rsa_sha2_sign(EVP_PKEY * rsa, LIBSSH2_SESSION * session, const unsigned char * hash, size_t hash_len, unsigned char * * signature, size_t * signature_len) {
  int ret = -1;
  unsigned char * sig = ((void *)0);
  size_t sig_len = 0;
  BIGNUM * n = ((void *)0);
  const EVP_MD * md = ((void *)0);
  if (EVP_PKEY_get_bn_param(rsa, "n", &n) > 0) {
    sig_len = ((BN_num_bits(n) + 7) / 8);
    BN_clear_free(n);
  }
  if (sig_len > 0)
    sig = (session)->alloc(sig_len, &(session)->abstract);
  if (!sig)
    return -1;
  if (hash_len == 32)
    md = EVP_sha256();
  else
    if (hash_len == 64)
      md = EVP_sha512();
    else
      ssh2_err(session, (-14), "Unsupported hash digest length");
  if (md) {
    EVP_PKEY_CTX * ctx = EVP_PKEY_CTX_new(rsa, ((void *)0));
    if (ctx && EVP_PKEY_sign_init(ctx) > 0 && EVP_PKEY_CTX_set_rsa_padding(ctx, 1) > 0 && EVP_PKEY_CTX_set_signature_md(ctx, md) > 0) {
      ret = EVP_PKEY_sign(ctx, sig, &sig_len, hash, hash_len);
    }
    if (ctx)
      EVP_PKEY_CTX_free(ctx);
  }
  if (ret != 1) {
    (session)->free(sig, &(session)->abstract);
    return -1;
  }
  *signature = sig;
  *signature_len = sig_len;
  return 0;
}

c_fn int ssh2_ecdsa_sign(EVP_PKEY * ec_ctx, LIBSSH2_SESSION * session, const unsigned char * hash, size_t hash_len, unsigned char * * signature, size_t * signature_len) {
  int r_len;
  int s_len;
  int rc = 0;
  size_t out_buffer_len = 0;
  unsigned char * sp;
  const BIGNUM * pr = ((void *)0);
  const BIGNUM * ps = ((void *)0);
  unsigned char * temp_buffer = ((void *)0);
  unsigned char * out_buffer = ((void *)0);
  ECDSA_SIG * sig = ((void *)0);
  EVP_PKEY_CTX * ctx = EVP_PKEY_CTX_new(ec_ctx, ((void *)0));
  const unsigned char * p = ((void *)0);
  rc = -1;
  if (!ctx)
    return ssh2_err(session, (-6), "out of memory");
  out_buffer_len = EVP_PKEY_get_size(ec_ctx);
  temp_buffer = (session)->alloc(out_buffer_len, &(session)->abstract);
  if (!temp_buffer)
    goto clean_exit;
  rc = EVP_PKEY_sign_init(ctx);
  if (rc <= 0) {
    rc = -1;
    goto clean_exit;
  }
  rc = EVP_PKEY_sign(ctx, temp_buffer, &out_buffer_len, hash, hash_len);
  if (rc <= 0) {
    rc = -1;
    goto clean_exit;
  }
  rc = 0;
  p = temp_buffer;
  sig = d2i_ECDSA_SIG(((void *)0), &p, (long)out_buffer_len);
  ssh2_zero_free(session, temp_buffer, out_buffer_len);
  temp_buffer = ((void *)0);
  if (!sig) {
    rc = -1;
    goto clean_exit;
  }
  ECDSA_SIG_get0(sig, &pr, &ps);
  r_len = ((BN_num_bits(pr) + 7) / 8) + 1;
  s_len = ((BN_num_bits(ps) + 7) / 8) + 1;
  temp_buffer = (session)->alloc(r_len + s_len + 8, &(session)->abstract);
  if (!temp_buffer) {
    rc = -1;
    goto clean_exit;
  }
  sp = temp_buffer;
  sp = ossl_write_bn(sp, pr, r_len);
  sp = ossl_write_bn(sp, ps, s_len);
  out_buffer_len = (size_t)(sp - temp_buffer);
  out_buffer = ssh2_calloc(session, out_buffer_len);
  if (!out_buffer) {
    rc = -1;
    goto clean_exit;
  }
  memcpy(out_buffer, temp_buffer, out_buffer_len);
  *signature = out_buffer;
  *signature_len = out_buffer_len;
  clean_exit:
  if (temp_buffer)
    (session)->free(temp_buffer, &(session)->abstract);
  if (sig)
    ECDSA_SIG_free(sig);
  if (ctx)
    EVP_PKEY_CTX_free(ctx);
  return rc;
}

c_fn static int ossl_ecdsa_evp_to_pubkey(LIBSSH2_SESSION * session, char * * method, unsigned char * * pubkeydata, size_t * pubkeydata_len, int is_sk, const EVP_PKEY * pk) {
  int rc = 0;
  char * method_buf = ((void *)0);
  unsigned char * p;
  unsigned char * key;
  size_t method_buf_len = 0;
  size_t key_len = 0;
  unsigned char * octal_value = ((void *)0);
  size_t octal_len;
  ssh2_curve_type curve;
  do {
  } while (0);
  curve = ssh2_ecdsa_get_curve_type(pk);
  if (is_sk)
    method_buf_len = (sizeof(("sk-ecdsa-sha2-nistp256@openssh.com"))) - 1;
  else
    method_buf_len = (sizeof(("ecdsa-sha2-nistp256"))) - 1;
  method_buf = (session)->alloc(method_buf_len + 1, &(session)->abstract);
  if (!method_buf)
    return ssh2_err(session, (-6), "out of memory");
  if (is_sk)
    memcpy(method_buf, "sk-ecdsa-sha2-nistp256@openssh.com", method_buf_len + 1);
  else
    if (curve == SSH2_EC_CURVE_NISTP256)
      memcpy(method_buf, "ecdsa-sha2-nistp256", method_buf_len + 1);
    else
      if (curve == SSH2_EC_CURVE_NISTP384)
        memcpy(method_buf, "ecdsa-sha2-nistp384", method_buf_len + 1);
      else
        if (curve == SSH2_EC_CURVE_NISTP521)
          memcpy(method_buf, "ecdsa-sha2-nistp521", method_buf_len + 1);
        else {
          do {
          } while (0);
          rc = -1;
          goto clean_exit;
        }
  octal_len = ((((521 + 7) / 8) * 2) + 1);
  octal_value = (session)->alloc(octal_len, &(session)->abstract);
  if (!octal_value) {
    rc = -1;
    goto clean_exit;
  }
  if (EVP_PKEY_get_octet_string_param(pk, "pub", octal_value, octal_len, &octal_len) <= 0) {
    rc = -1;
    goto clean_exit;
  }
  key_len = 4 + method_buf_len + 4 + 8 + 4 + octal_len;
  key = p = (session)->alloc(key_len, &(session)->abstract);
  if (!key) {
    rc = -1;
    goto clean_exit;
  }
  ssh2_store_str(&p, method_buf, method_buf_len);
  if (is_sk)
    ssh2_store_str(&p, "nistp256", (sizeof(("nistp256"))) - 1);
  else
    ssh2_store_str(&p, method_buf + (sizeof(("ecdsa-sha2-"))) - 1, (sizeof(("nistp256"))) - 1);
  ssh2_store_str(&p, octal_value, octal_len);
  *method = method_buf;
  *pubkeydata = key;
  if (pubkeydata_len)
    *pubkeydata_len = key_len;
  clean_exit:
  if (octal_value)
    (session)->free(octal_value, &(session)->abstract);
  if (rc == 0)
    return 0;
  if (method_buf)
    (session)->free(method_buf, &(session)->abstract);
  return -1;
}

c_fn static int ossl_ecdsa_openssh_priv_to_pubkey(LIBSSH2_SESSION * session, ssh2_curve_type curve, struct string_buf * decrypted, char * * method, unsigned char * * pubkeydata, size_t * pubkeydata_len, EVP_PKEY * * ec_ctx) {
  int rc = 0;
  size_t curvebuf_len;
  size_t exponent_len;
  size_t pointbuf_len;
  unsigned char * curvebuf;
  unsigned char * exponent;
  unsigned char * pointbuf;
  EVP_PKEY * ctx = ((void *)0);
  EVP_PKEY_CTX * fromdata_ctx = ((void *)0);
  OSSL_PARAM params[4];
  const char * n = EC_curve_nid2nist(curve);
  char * group_name = ((void *)0);
  do {
  } while (0);
  if (ssh2_get_string(decrypted, &curvebuf, &curvebuf_len) || !curvebuf_len) {
    ssh2_err(session, (-14), "ECDSA no curve");
    return -1;
  }
  if (ssh2_get_string(decrypted, &pointbuf, &pointbuf_len)) {
    ssh2_err(session, (-14), "ECDSA no point");
    return -1;
  }
  if (ssh2_get_bignum_bytes(decrypted, &exponent, &exponent_len)) {
    ssh2_err(session, (-14), "ECDSA no exponent");
    return -1;
  }
  if (!n)
    return -1;
  fromdata_ctx = EVP_PKEY_CTX_new_id(408, ((void *)0));
  if (!fromdata_ctx) {
    rc = -1;
    goto fail;
  }
  group_name = ssh2_calloc(session, strlen(n) + 1);
  if (!group_name) {
    rc = -1;
    goto fail;
  }
  memcpy(group_name, n, strlen(n) + 1);
  ssh2_swap_bytes(exponent, exponent_len);
  params[0] = OSSL_PARAM_construct_utf8_string("group", group_name, 0);
  params[1] = OSSL_PARAM_construct_octet_string("pub", pointbuf, pointbuf_len);
  params[2] = OSSL_PARAM_construct_BN("priv", exponent, exponent_len);
  params[3] = OSSL_PARAM_construct_end();
  if (EVP_PKEY_fromdata_init(fromdata_ctx) <= 0) {
    rc = -1;
    goto fail;
  }
  rc = EVP_PKEY_fromdata(fromdata_ctx, &ctx, ((((4 | 128)) | 2) | 1), params);
  rc = rc != 1;
  ssh2_zero_free(session, group_name, strlen(n) + 1);
  group_name = ((void *)0);
  if (rc == 0 && ctx && pubkeydata && method) {
    EVP_PKEY * pk = ctx;
    rc = ossl_ecdsa_evp_to_pubkey(session, method, pubkeydata, pubkeydata_len, 0, pk);
  }
  if (fromdata_ctx)
    EVP_PKEY_CTX_free(fromdata_ctx);
  if (ec_ctx)
    *ec_ctx = ctx;
  else
    (EVP_PKEY_free(ctx), (void)(session));
  return rc;
  fail:
  if (group_name)
    ssh2_zero_free(session, group_name, strlen(n) + 1);
  if (fromdata_ctx)
    EVP_PKEY_CTX_free(fromdata_ctx);
  if (ctx)
    (EVP_PKEY_free(ctx), (void)(session));
  return rc;
}

c_fn static int ossl_ecdsa_sk_openssh_priv_to_pubkey(LIBSSH2_SESSION * session, struct string_buf * decrypted, char * * method, unsigned char * * pubkeydata, size_t * pubkeydata_len, unsigned char * flags, const char * * application, const unsigned char * * key_handle, size_t * key_handle_len, EVP_PKEY * * ec_ctx) {
  int rc = 0;
  int have_evp_pubkey = 0;
  size_t curvebuf_len;
  size_t pointbuf_len;
  size_t key_len;
  size_t app_len;
  unsigned char * curvebuf;
  unsigned char * pointbuf;
  unsigned char * p;
  unsigned char * key = ((void *)0);
  unsigned char * app;
  EVP_PKEY * ctx = ((void *)0);
  do {
  } while (0);
  if (ssh2_get_string(decrypted, &curvebuf, &curvebuf_len) || !curvebuf_len) {
    ssh2_err(session, (-14), "ECDSA no curve");
    return -1;
  }
  if (ssh2_get_string(decrypted, &pointbuf, &pointbuf_len)) {
    ssh2_err(session, (-14), "ECDSA no point");
    return -1;
  }
  rc = ssh2_ecdsa_curve_name_with_octal_new(&ctx, session, pointbuf, pointbuf_len, SSH2_EC_CURVE_NISTP256);
  if (rc) {
    rc = -1;
    ssh2_err(session, (-14), "ECDSA could not create key");
    goto fail;
  }
  if (ssh2_get_string(decrypted, &app, &app_len)) {
    rc = -1;
    ssh2_err(session, (-14), "No SK application.");
    goto fail;
  }
  if (flags && ssh2_get_byte(decrypted, flags)) {
    rc = -1;
    ssh2_err(session, (-14), "No SK flags.");
    goto fail;
  }
  if (key_handle && key_handle_len) {
    unsigned char * handle = ((void *)0);
    if (ssh2_get_string(decrypted, &handle, key_handle_len)) {
      rc = -1;
      ssh2_err(session, (-14), "No SK key_handle.");
      goto fail;
    }
    if (*key_handle_len > 0) {
      *key_handle = (session)->alloc(*key_handle_len, &(session)->abstract);
      if (*key_handle)
        memcpy(((void *)(uintptr_t)(const void *)(*key_handle)), handle, *key_handle_len);
    }
  }
  if (rc == 0 && ctx && pubkeydata && method) {
    EVP_PKEY * pk = ctx;
    rc = ossl_ecdsa_evp_to_pubkey(session, method, pubkeydata, pubkeydata_len, 1, pk);
    if (rc == 0)
      have_evp_pubkey = 1;
  }
  if (rc == 0 && pubkeydata) {
    key_len = *pubkeydata_len + app_len + 4;
    key = p = (session)->alloc(key_len, &(session)->abstract);
    if (!key) {
      rc = -1;
      goto fail;
    }
    p += *pubkeydata_len;
    memcpy(key, *pubkeydata, *pubkeydata_len);
    ssh2_store_str(&p, app, app_len);
    if (application && app_len > 0) {
      *application = (session)->alloc(app_len + 1, &(session)->abstract);
      if (!*application) {
        ssh2_err(session, (-6), "Unable to allocate memory for ECDSA application");
        rc = -1;
        goto fail;
      }
      explicit_bzero(((void *)(uintptr_t)(const void *)(*application)), app_len + 1);
      memcpy(((void *)(uintptr_t)(const void *)(*application)), app, app_len);
    }
    (session)->free(*pubkeydata, &(session)->abstract);
    *pubkeydata_len = key_len;
    *pubkeydata = key;
  }
  if (ec_ctx)
    *ec_ctx = ctx;
  else
    (EVP_PKEY_free(ctx), (void)(session));
  return rc;
  fail:
  if (ctx)
    (EVP_PKEY_free(ctx), (void)(session));
  if (key)
    (session)->free(key, &(session)->abstract);
  if (have_evp_pubkey) {
    do {
      (session)->free(*pubkeydata, &(session)->abstract);
      (*pubkeydata) = ((void *)0);
    } while (0);
    do {
      (session)->free(*method, &(session)->abstract);
      (*method) = ((void *)0);
    } while (0);
  }
  if (application && *application) {
    (session)->free(((void *)(uintptr_t)(const void *)(*application)), &(session)->abstract);
    *application = ((void *)0);
  }
  if (key_handle && *key_handle) {
    (session)->free(((void *)(uintptr_t)(const void *)(*key_handle)), &(session)->abstract);
    *key_handle = ((void *)0);
  }
  return rc;
}

c_fn int ssh2_ecdsa_new_priv(EVP_PKEY * * ec_ctx, LIBSSH2_SESSION * session, const char * filename, const char * blob, size_t blob_len, const char * passphrase) {
  int rc = 0;
  BIO * bp;
  do {
  } while (0);
  *ec_ctx = ((void *)0);
  if (filename)
    bp = BIO_new_file(filename, "r");
  else
    bp = BIO_new_mem_buf(blob, (int)blob_len);
  if (bp)
    *ec_ctx = PEM_read_bio_PrivateKey(bp, ((void *)0), ossl_passphrase_cb, ((void *)(uintptr_t)(const void *)(passphrase)));
  BIO_free(bp);
  if (*ec_ctx && EVP_PKEY_get_id(*ec_ctx) != 408) {
    (EVP_PKEY_free(*ec_ctx), (void)(session));
    *ec_ctx = ((void *)0);
    return ssh2_err(session, (-14), "Private key is not an ECDSA key");
  }
  if (!*ec_ctx)
    rc = ossl_key_from_openssh(session, (void * *)ec_ctx, "ssh-ecdsa", ((void *)0), ((void *)0), ((void *)0), filename, blob, blob_len, passphrase);
  return rc;
}

c_fn int ssh2_ecdsa_create_key(EVP_PKEY * * ec_ctx, LIBSSH2_SESSION * session, unsigned char * * out_public_key_octal, size_t * out_public_key_octal_len, ssh2_curve_type curve) {
  int ret = 1;
  size_t octal_len = 0;
  unsigned char octal_value[133];
  EVP_PKEY * private_key = ((void *)0);
  EVP_PKEY_CTX * ctx = EVP_PKEY_CTX_new_id(408, ((void *)0));
  if (ctx && EVP_PKEY_keygen_init(ctx) > 0 && EVP_PKEY_CTX_set_ec_paramgen_curve_nid(ctx, curve) > 0) {
    ret = EVP_PKEY_keygen(ctx, &private_key);
  }
  if (ret <= 0)
    goto clean_exit;
  if (ec_ctx)
    *ec_ctx = private_key;
  ret = EVP_PKEY_get_octet_string_param(private_key, "pub", ((void *)0), 0, &octal_len);
  if (ret <= 0)
    goto clean_exit;
  if (octal_len > ((((521 + 7) / 8) * 2) + 1)) {
    ret = -1;
    goto clean_exit;
  }
  *out_public_key_octal = (session)->alloc(octal_len, &(session)->abstract);
  if (!*out_public_key_octal) {
    ret = -1;
    goto clean_exit;
  }
  ret = EVP_PKEY_get_octet_string_param(private_key, "pub", octal_value, octal_len, &octal_len);
  if (ret <= 0)
    goto clean_exit;
  memcpy(*out_public_key_octal, octal_value, octal_len);
  if (out_public_key_octal_len)
    *out_public_key_octal_len = octal_len;
  clean_exit:
  if (ctx)
    EVP_PKEY_CTX_free(ctx);
  return ret == 1 ? 0 : -1;
}

c_fn int ssh2_ecdh_gen_k(BIGNUM * * k, LIBSSH2_SESSION * session, EVP_PKEY * private_key, const unsigned char * server_public_key, size_t server_public_key_len) {
  int ret = 0;
  char * group_name = ((void *)0);
  size_t group_name_len = 0;
  unsigned char * out_shared_key = ((void *)0);
  EVP_PKEY * peer_key = ((void *)0);
  EVP_PKEY * server_key = ((void *)0);
  EVP_PKEY_CTX * key_fromdata_ctx = ((void *)0);
  EVP_PKEY_CTX * server_key_ctx = ((void *)0);
  OSSL_PARAM params[3];
  size_t out_len = 0;
  (void)session;
  if (!k || !*k || server_public_key_len <= 0)
    return -1;
  key_fromdata_ctx = EVP_PKEY_CTX_new_id(408, ((void *)0));
  if (!key_fromdata_ctx)
    goto clean_exit;
  ret = EVP_PKEY_get_utf8_string_param(private_key, "group", ((void *)0), 0, &group_name_len);
  if (ret <= 0)
    goto clean_exit;
  group_name_len += 1;
  group_name = ssh2_calloc(session, group_name_len);
  if (!group_name)
    goto clean_exit;
  ret = EVP_PKEY_get_utf8_string_param(private_key, "group", group_name, group_name_len, &group_name_len);
  if (ret <= 0)
    goto clean_exit;
  out_shared_key = (session)->alloc(server_public_key_len, &(session)->abstract);
  if (!out_shared_key)
    goto clean_exit;
  memcpy(out_shared_key, server_public_key, server_public_key_len);
  params[0] = OSSL_PARAM_construct_utf8_string("group", group_name, 0);
  params[1] = OSSL_PARAM_construct_octet_string("pub", out_shared_key, server_public_key_len);
  params[2] = OSSL_PARAM_construct_end();
  ret = EVP_PKEY_fromdata_init(key_fromdata_ctx);
  if (ret <= 0)
    goto clean_exit;
  ret = EVP_PKEY_fromdata(key_fromdata_ctx, &peer_key, (((4 | 128)) | 2), params);
  if (ret <= 0)
    goto clean_exit;
  server_key = private_key;
  if (!peer_key || !server_key)
    goto clean_exit;
  server_key_ctx = EVP_PKEY_CTX_new(server_key, ((void *)0));
  if (!server_key_ctx)
    goto clean_exit;
  ret = EVP_PKEY_derive_init(server_key_ctx);
  if (ret <= 0)
    goto clean_exit;
  ret = EVP_PKEY_derive_set_peer(server_key_ctx, peer_key);
  if (ret <= 0)
    goto clean_exit;
  ret = EVP_PKEY_derive(server_key_ctx, ((void *)0), &out_len);
  if (ret <= 0)
    goto clean_exit;
  ret = EVP_PKEY_derive(server_key_ctx, out_shared_key, &out_len);
  if (ret == 1)
    BN_bin2bn(out_shared_key, (int)out_len, *k);
  else
    ret = -1;
  clean_exit:
  ssh2_zero_free(session, group_name, group_name_len);
  ssh2_zero_free(session, out_shared_key, server_public_key_len);
  if (server_key_ctx)
    EVP_PKEY_CTX_free(server_key_ctx);
  if (peer_key)
    EVP_PKEY_free(peer_key);
  if (key_fromdata_ctx)
    EVP_PKEY_CTX_free(key_fromdata_ctx);
  return ret == 1 ? 0 : -1;
}

c_fn int ssh2_ed25519_sign(EVP_PKEY * ed_ctx, LIBSSH2_SESSION * session, uint8_t * * out_sig, size_t * out_sig_len, const uint8_t * message, size_t message_len) {
  int rc = -1;
  EVP_MD_CTX * md_ctx = EVP_MD_CTX_new();
  size_t sig_len = 0;
  unsigned char * sig = ((void *)0);
  if (md_ctx) {
    if (EVP_DigestSignInit(md_ctx, ((void *)0), ((void *)0), ((void *)0), ed_ctx) != 1)
      goto clean_exit;
    if (EVP_DigestSign(md_ctx, ((void *)0), &sig_len, message, message_len) != 1)
      goto clean_exit;
    if (sig_len != 64)
      goto clean_exit;
    sig = ssh2_calloc(session, sig_len);
    if (!sig)
      goto clean_exit;
    rc = EVP_DigestSign(md_ctx, sig, &sig_len, message, message_len);
  }
  if (rc == 1) {
    *out_sig = sig;
    *out_sig_len = sig_len;
  } else {
    *out_sig_len = 0;
    *out_sig = ((void *)0);
    (session)->free(sig, &(session)->abstract);
  }
  clean_exit:
  if (md_ctx)
    EVP_MD_CTX_free(md_ctx);
  return rc == 1 ? 0 : -1;
}

c_fn int ssh2_curve25519_gen_k(BIGNUM * * k, uint8_t * private_key, uint8_t * server_public_key) {
  int rc = -1;
  unsigned char out_shared_key[32];
  EVP_PKEY * peer_key = ((void *)0);
  EVP_PKEY * server_key = ((void *)0);
  EVP_PKEY_CTX * server_key_ctx = ((void *)0);
  BN_CTX * bn_ctx = ((void *)0);
  size_t out_len = 0;
  if (!k || !*k)
    return -1;
  bn_ctx = BN_CTX_new();
  if (!bn_ctx)
    return -1;
  peer_key = EVP_PKEY_new_raw_public_key(1034, ((void *)0), server_public_key, 32);
  server_key = EVP_PKEY_new_raw_private_key(1034, ((void *)0), private_key, 32);
  if (!peer_key || !server_key)
    goto clean_exit;
  server_key_ctx = EVP_PKEY_CTX_new(server_key, ((void *)0));
  if (!server_key_ctx)
    goto clean_exit;
  rc = EVP_PKEY_derive_init(server_key_ctx);
  if (rc <= 0)
    goto clean_exit;
  rc = EVP_PKEY_derive_set_peer(server_key_ctx, peer_key);
  if (rc <= 0)
    goto clean_exit;
  rc = EVP_PKEY_derive(server_key_ctx, ((void *)0), &out_len);
  if (rc <= 0)
    goto clean_exit;
  if (out_len != 32) {
    rc = -1;
    goto clean_exit;
  }
  rc = EVP_PKEY_derive(server_key_ctx, out_shared_key, &out_len);
  if (rc == 1 && out_len == 32)
    BN_bin2bn(out_shared_key, 32, *k);
  else
    rc = -1;
  clean_exit:
  if (server_key_ctx)
    EVP_PKEY_CTX_free(server_key_ctx);
  if (peer_key)
    EVP_PKEY_free(peer_key);
  if (server_key)
    EVP_PKEY_free(server_key);
  if (bn_ctx)
    BN_CTX_free(bn_ctx);
  return rc == 1 ? 0 : -1;
}

c_fn int ssh2_ed25519_verify(EVP_PKEY * ed_ctx, LIBSSH2_SESSION * session, const uint8_t * s, size_t s_len, const uint8_t * m, size_t m_len) {
  int ret = -1;
  EVP_MD_CTX * md_ctx = EVP_MD_CTX_new();
  if (!md_ctx) {
    do {
    } while (0);
    return -1;
  }
  ret = EVP_DigestVerifyInit(md_ctx, ((void *)0), ((void *)0), ((void *)0), ed_ctx);
  if (ret != 1) {
    do {
    } while (0);
    goto clean_exit;
  }
  (void)session;
  ret = EVP_DigestVerify(md_ctx, s, s_len, m, m_len);
  if (ret != 1)
    do {
    } while (0);
  clean_exit:
  EVP_MD_CTX_free(md_ctx);
  return ret == 1 ? 0 : -1;
}

c_fn static int ossl_key_from_openssh(LIBSSH2_SESSION * session, void * * key_ctx, const char * want_method, char * * method, unsigned char * * pubkeydata, size_t * pubkeydata_len, const char * privkeyfile, const char * privkeyblob, size_t privkeyblob_len, const char * passphrase) {
  int rc;
  char * buf = ((void *)0);
  size_t buf_len = 0;
  struct string_buf * decrypted = ((void *)0);
  ssh2_curve_type curve;
  if (key_ctx)
    *key_ctx = ((void *)0);
  if (!session)
    return (-39);
  if (want_method && strlen(want_method) < 7)
    return ssh2_err(session, (-14), "type is invalid");
  do {
  } while (0);
  rc = ssh2_openssh_pem_parse(session, privkeyfile, privkeyblob, privkeyblob_len, passphrase, &decrypted);
  if (rc)
    return rc;
  rc = ssh2_get_chars(decrypted, &buf, &buf_len);
  if (rc || !buf) {
    rc = ssh2_err(session, (-14), "Public key type in decrypted key data not found");
    goto cleanup;
  }
  rc = (-16);
  (void)method;
  (void)pubkeydata;
  (void)pubkeydata_len;
  if (((buf) && (buf_len) == ((sizeof(("ssh-ed25519"))) - 1) && !memcmp(buf, "ssh-ed25519", (sizeof(("ssh-ed25519"))) - 1)) && (!want_method || !strcmp("ssh-ed25519", want_method)))
    rc = ossl_ed25519_openssh_priv_to_pubkey(session, decrypted, method, pubkeydata, pubkeydata_len, (EVP_PKEY * *)key_ctx);
  if (((buf) && (buf_len) == ((sizeof(("sk-ssh-ed25519@openssh.com"))) - 1) && !memcmp(buf, "sk-ssh-ed25519@openssh.com", (sizeof(("sk-ssh-ed25519@openssh.com"))) - 1)) && (!want_method || !strcmp("sk-ssh-ed25519@openssh.com", want_method)))
    rc = ossl_ed25519_sk_openssh_priv_to_pubkey(session, decrypted, method, pubkeydata, pubkeydata_len, ((void *)0), ((void *)0), ((void *)0), ((void *)0), (EVP_PKEY * *)key_ctx);
  if (((buf) && (buf_len) == ((sizeof(("ssh-rsa"))) - 1) && !memcmp(buf, "ssh-rsa", (sizeof(("ssh-rsa"))) - 1)) && (!want_method || !strcmp("ssh-rsa", want_method)))
    rc = ossl_rsa_openssh_priv_to_pubkey(session, decrypted, method, pubkeydata, pubkeydata_len, (EVP_PKEY * *)key_ctx);
  if (((buf) && (buf_len) == ((sizeof(("sk-ecdsa-sha2-nistp256@openssh.com"))) - 1) && !memcmp(buf, "sk-ecdsa-sha2-nistp256@openssh.com", (sizeof(("sk-ecdsa-sha2-nistp256@openssh.com"))) - 1)) && (!want_method || !strcmp("sk-ecdsa-sha2-nistp256@openssh.com", want_method)))
    rc = ossl_ecdsa_sk_openssh_priv_to_pubkey(session, decrypted, method, pubkeydata, pubkeydata_len, ((void *)0), ((void *)0), ((void *)0), ((void *)0), (EVP_PKEY * *)key_ctx);
  else
    if (ssh2_pem_ecdsa_curve_type_from_name(buf, buf_len, &curve) == 0 && (!want_method || !strcmp("ssh-ecdsa", want_method)))
      rc = ossl_ecdsa_openssh_priv_to_pubkey(session, curve, decrypted, method, pubkeydata, pubkeydata_len, (EVP_PKEY * *)key_ctx);
  if (rc == (-16))
    rc = ssh2_err(session, (-16), "Unable to extract public key from private key: invalid/unrecognized private key format");
  cleanup:
  if (decrypted)
    ssh2_string_buf_free(session, decrypted);
  return rc;
}

c_fn int ssh2_sk_pubkey(LIBSSH2_SESSION * session, char * * method, unsigned char * * pubkeydata, size_t * pubkeydata_len, int * algorithm, unsigned char * flags, const char * * application, const unsigned char * * key_handle, size_t * key_handle_len, const char * privkeyfile, const char * privkeyblob, size_t privkeyblob_len, const char * passphrase) {
  int rc;
  char * buf = ((void *)0);
  size_t buf_len = 0;
  struct string_buf * decrypted = ((void *)0);
  if (!session)
    return (-39);
  do {
  } while (0);
  do {
  } while (0);
  rc = ssh2_openssh_pem_parse(session, privkeyfile, privkeyblob, privkeyblob_len, passphrase, &decrypted);
  if (rc)
    return rc;
  rc = ssh2_get_chars(decrypted, &buf, &buf_len);
  if (rc || !buf) {
    rc = ssh2_err(session, (-14), "Public key type in decrypted key data not found");
    goto cleanup;
  }
  rc = (-16);
  (void)method;
  (void)pubkeydata;
  (void)pubkeydata_len;
  (void)algorithm;
  (void)flags;
  (void)application;
  (void)key_handle;
  (void)key_handle_len;
  if (((buf) && (buf_len) == ((sizeof(("sk-ssh-ed25519@openssh.com"))) - 1) && !memcmp(buf, "sk-ssh-ed25519@openssh.com", (sizeof(("sk-ssh-ed25519@openssh.com"))) - 1))) {
    *algorithm = 6;
    rc = ossl_ed25519_sk_openssh_priv_to_pubkey(session, decrypted, method, pubkeydata, pubkeydata_len, flags, application, key_handle, key_handle_len, ((void *)0));
  }
  if (((buf) && (buf_len) == ((sizeof(("sk-ecdsa-sha2-nistp256@openssh.com"))) - 1) && !memcmp(buf, "sk-ecdsa-sha2-nistp256@openssh.com", (sizeof(("sk-ecdsa-sha2-nistp256@openssh.com"))) - 1))) {
    *algorithm = 3;
    rc = ossl_ecdsa_sk_openssh_priv_to_pubkey(session, decrypted, method, pubkeydata, pubkeydata_len, flags, application, key_handle, key_handle_len, ((void *)0));
  }
  if (rc == (-16))
    rc = ssh2_err(session, (-16), "Unable to extract public key from private key: invalid/unrecognized private key format");
  cleanup:
  if (decrypted)
    ssh2_string_buf_free(session, decrypted);
  return rc;
}

c_fn int ssh2_pub_privkey(LIBSSH2_SESSION * session, char * * method, unsigned char * * pubkeydata, size_t * pubkeydata_len, const char * privkeyfile, const char * privkeyblob, size_t privkeyblob_len, const char * passphrase) {
  int rc;
  BIO * bp;
  EVP_PKEY * pk;
  int pktype;
  unsigned long sslError;
  do {
  } while (0);
  if (privkeyfile) {
    do {
    } while (0);
    bp = BIO_new_file(privkeyfile, "r");
    if (!bp)
      return ssh2_err(session, (-16), "Unable to open private key file");
  } else {
    do {
    } while (0);
    bp = BIO_new_mem_buf(privkeyblob, (int)privkeyblob_len);
    if (!bp)
      return ssh2_err(session, (-6), "Unable to allocate memory when computing public key");
  }
  (void)(int)BIO_ctrl(bp, 1, 0, ((void *)0));
  pk = PEM_read_bio_PrivateKey(bp, ((void *)0), ((void *)0), ((void *)(uintptr_t)(const void *)(passphrase)));
  sslError = ERR_get_error();
  BIO_free(bp);
  if (!pk) {
    if (!ossl_key_from_openssh(session, ((void *)0), ((void *)0), method, pubkeydata, pubkeydata_len, privkeyfile, privkeyblob, privkeyblob_len, passphrase))
      return 0;
    if ((ERR_GET_LIB(sslError) == 9 && ERR_GET_REASON(sslError) == 101) || (ERR_GET_LIB(sslError) == 57 && ERR_GET_REASON(sslError) == 100))
      return ssh2_err(session, (-48), "Wrong passphrase for private key");
    return ssh2_err(session, (-16), "Unable to extract public key from private key: Unsupported private key format");
  }
  pktype = EVP_PKEY_get_id(pk);
  switch (pktype) {
  case 1087:
    rc = ossl_ed25519_evp_to_pubkey(session, method, pubkeydata, pubkeydata_len, pk);
  break;
  case 6:
    rc = ossl_rsa_evp_to_pubkey(session, method, pubkeydata, pubkeydata_len, pk);
  break;
  case 408:
    rc = ossl_ecdsa_evp_to_pubkey(session, method, pubkeydata, pubkeydata_len, 0, pk);
  break;
  default:
    rc = ssh2_err(session, (-16), "Unable to extract public key from private key: Unsupported private key format");
  break;
  }
  EVP_PKEY_free(pk);
  return rc;
}

c_fn void ssh2_dh_init(BIGNUM * * dhctx) {
  *dhctx = BN_new();
}

c_fn int ssh2_dh_key_pair(BIGNUM * * dhctx, BIGNUM * pub, const BIGNUM * g, const BIGNUM * p, int group_order, BN_CTX * bnctx) {
  if (group_order <= 0)
    return -1;
  if (!BN_rand(*dhctx, (group_order * 8) - 1, 0, -1) || !BN_mod_exp(pub, g, *dhctx, p, bnctx))
    return -1;
  return 0;
}

c_fn int ssh2_dh_validate(const BIGNUM * f, const BIGNUM * p) {
  BIGNUM * tmp;
  int n;
  int i;
  int bits_set;
  if (BN_cmp(f, BN_value_one()) != 1)
    return -1;
  tmp = BN_new();
  if (!tmp)
    return -4;
  if (!BN_sub(tmp, p, BN_value_one())) {
    BN_clear_free(tmp);
    return -4;
  }
  if (BN_cmp(f, tmp) != -1) {
    BN_clear_free(tmp);
    return -2;
  }
  BN_clear_free(tmp);
  for (i = 0, n = BN_num_bits(f), bits_set = 0; i < n; ++i)
    if (BN_is_bit_set(f, i))
      ++bits_set;
  if (bits_set < 4)
    return -3;
  return 0;
}

c_fn int ssh2_dh_secret(BIGNUM * * dhctx, BIGNUM * secret, const BIGNUM * f, const BIGNUM * p, BN_CTX * bnctx) {
  if (ssh2_dh_validate(f, p))
    return -1;
  if (!BN_mod_exp(secret, f, *dhctx, p, bnctx))
    return -1;
  return 0;
}

c_fn void ssh2_dh_dtor(BIGNUM * * dhctx) {
  BN_clear_free(*dhctx);
  *dhctx = ((void *)0);
}

c_fn int ssh2_bn_from_bin(BIGNUM * * bn, const unsigned char * bin, size_t len) {
  if (!bn || !bin || !len)
    return -1;
  if (!*bn) {
    *bn = BN_new();
    if (!*bn)
      return -1;
  }
  return BN_bin2bn(bin, (int)len, *bn) ? 0 : -1;
}

c_tu_end sourceTU

end Libssh2.Openssl
