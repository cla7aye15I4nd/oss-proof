import C99.DSL

set_option maxRecDepth 2000000
set_option maxHeartbeats 0

namespace OpenSSL.CryptoAsn1.D2iPu

open C99

c_tu_begin sourceTU "crypto/asn1/d2i_pu.c"


c_typedef unsigned long size_t;

c_fwd struct evp_pkey_st;

c_typedef struct evp_pkey_st EVP_PKEY;

c_fwd struct evp_pkey_asn1_method_st;

c_typedef struct evp_pkey_asn1_method_st EVP_PKEY_ASN1_METHOD;

c_fwd struct evp_keymgmt_st;

c_typedef struct evp_keymgmt_st EVP_KEYMGMT;

c_fwd struct dh_st;

c_fwd struct dsa_st;

c_typedef struct dsa_st DSA;

c_fwd struct rsa_st;

c_typedef struct rsa_st RSA;

c_fwd struct ec_key_st;

c_typedef struct ec_key_st EC_KEY;

c_fwd struct crypto_ex_data_st;

c_typedef struct crypto_ex_data_st CRYPTO_EX_DATA;

c_fwd struct ossl_lib_ctx_st;

c_typedef struct ossl_lib_ctx_st OSSL_LIB_CTX;

c_typedef void CRYPTO_RWLOCK;

c_fwd struct stack_st_void;

c_struct crypto_ex_data_st {
  OSSL_LIB_CTX * ctx;
  struct stack_st_void * sk;
};

c_fwd struct stack_st_void;

c_proto void ERR_new(void);

c_proto void ERR_set_debug(const char * file, int line, const char * func);

c_proto void ERR_set_error(int lib, int reason, const char * fmt, ...);

c_proto int EVP_PKEY_get_id(const EVP_PKEY * pkey);

c_proto int EVP_PKEY_get_base_id(const EVP_PKEY * pkey);

c_proto int EVP_PKEY_set_type(EVP_PKEY * pkey, int type);

c_proto EVP_PKEY * EVP_PKEY_new(void);

c_proto void EVP_PKEY_free(EVP_PKEY * pkey);

c_proto extern RSA * d2i_RSAPublicKey(RSA * * a, const unsigned char * * in, long len);

c_proto extern DSA * d2i_DSAPublicKey(DSA * * a, const unsigned char * * in, long len);

c_proto extern EC_KEY * o2i_ECPublicKey(EC_KEY * * key, const unsigned char * * in, long len);

c_typedef struct {
  _Atomic(int) val;
} CRYPTO_REF_COUNT;

c_fwd struct ecx_key_st;

c_typedef struct ecx_key_st ECX_KEY;

c_typedef enum { ECX_KEY_TYPE_X25519, ECX_KEY_TYPE_X448, ECX_KEY_TYPE_ED25519, ECX_KEY_TYPE_ED448 } ECX_KEY_TYPE;

c_struct ecx_key_st {
  OSSL_LIB_CTX * libctx;
  char * propq;
  unsigned int haspubkey : 1;
  unsigned char pubkey[57];
  unsigned char * privkey;
  size_t keylen;
  ECX_KEY_TYPE type;
  CRYPTO_REF_COUNT references;
};

c_fwd struct stack_st_OP_CACHE_ELEM;

c_union legacy_pkey_st {
  void * ptr;
  struct rsa_st * rsa;
  struct dsa_st * dsa;
  struct dh_st * dh;
  struct ec_key_st * ec;
  ECX_KEY * ecx;
};

c_fwd struct stack_st_X509_ATTRIBUTE;

c_struct evp_pkey_st {
  int type;
  int save_type;
  const EVP_PKEY_ASN1_METHOD * ameth;
  union legacy_pkey_st pkey;
  union legacy_pkey_st legacy_cache_pkey;
  CRYPTO_REF_COUNT references;
  CRYPTO_RWLOCK * lock;
  struct stack_st_X509_ATTRIBUTE * attributes;
  int save_parameters;
  CRYPTO_EX_DATA ex_data;
  EVP_KEYMGMT * keymgmt;
  void * keydata;
  size_t dirty_cnt;
  struct stack_st_OP_CACHE_ELEM * operation_cache;
  size_t dirty_cnt_copy;
  struct {
    int bits;
    int security_bits;
    int security_category;
    int size;
  } cache;
};

c_proto int evp_pkey_copy_downgraded(EVP_PKEY * * dest, const EVP_PKEY * src);

c_fn EVP_PKEY * d2i_PublicKey(int type, EVP_PKEY * * a, const unsigned char * * pp, long length) {
  EVP_PKEY * ret;
  EVP_PKEY * copy = ((void *)0);
  if ((a == ((void *)0)) || (*a == ((void *)0))) {
    if ((ret = EVP_PKEY_new()) == ((void *)0)) {
      (ERR_new(), ERR_set_debug("crypto/asn1/d2i_pu.c", 36, __func__), ERR_set_error)((13), ((6 | (2 << 18L))), ((void *)0));
      return ((void *)0);
    }
  } else {
    ret = *a;
    if (((ret)->keymgmt != ((void *)0)) && EVP_PKEY_get_base_id(ret) == 408) {
      if (!evp_pkey_copy_downgraded(&copy, ret))
        goto err;
    }
  }
  if ((type != EVP_PKEY_get_id(ret) || copy != ((void *)0)) && !EVP_PKEY_set_type(ret, type)) {
    (ERR_new(), ERR_set_debug("crypto/asn1/d2i_pu.c", 53, __func__), ERR_set_error)((13), ((6 | (2 << 18L))), ((void *)0));
    goto err;
  }
  switch (EVP_PKEY_get_base_id(ret)) {
  case 6:
    if ((ret->pkey.rsa = d2i_RSAPublicKey(((void *)0), pp, length)) == ((void *)0)) {
      (ERR_new(), ERR_set_debug("crypto/asn1/d2i_pu.c", 60, __func__), ERR_set_error)((13), ((13 | (2 << 18L))), ((void *)0));
      goto err;
    }
  break;
  case 116:
    if (!d2i_DSAPublicKey(&ret->pkey.dsa, pp, length)) {
      (ERR_new(), ERR_set_debug("crypto/asn1/d2i_pu.c", 67, __func__), ERR_set_error)((13), ((13 | (2 << 18L))), ((void *)0));
      goto err;
    }
  break;
  case 408:
    if (copy != ((void *)0)) {
      ret->pkey.ec = copy->pkey.ec;
      copy->pkey.ec = ((void *)0);
    }
  if (!o2i_ECPublicKey(&ret->pkey.ec, pp, length)) {
    (ERR_new(), ERR_set_debug("crypto/asn1/d2i_pu.c", 80, __func__), ERR_set_error)((13), ((13 | (2 << 18L))), ((void *)0));
    goto err;
  }
  break;
  default:
    (ERR_new(), ERR_set_debug("crypto/asn1/d2i_pu.c", 86, __func__), ERR_set_error)((13), (163), ((void *)0));
  goto err;
  }
  if (a != ((void *)0))
    (*a) = ret;
  EVP_PKEY_free(copy);
  return ret;
  err:
  if (a == ((void *)0) || *a != ret)
    EVP_PKEY_free(ret);
  EVP_PKEY_free(copy);
  return ((void *)0);
}

c_tu_end sourceTU

end OpenSSL.CryptoAsn1.D2iPu
