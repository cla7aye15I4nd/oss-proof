import C99.DSL

set_option maxRecDepth 2000000
set_option maxHeartbeats 0

namespace OpenSSL.CryptoEc.EcxBackend

open C99

c_tu_begin sourceTU "crypto/ec/ecx_backend.c"


c_typedef unsigned long size_t;

c_pp "extern void * memcpy(void *restrict, const void *restrict, size_t) __attribute__((nothrow, nonnull(1, 2)));"
c_proto extern void * memcpy(void * __dest, const void * __src, size_t __n);

c_typedef unsigned char __uint8_t;

c_typedef __uint8_t uint8_t;

c_fwd struct asn1_string_st;

c_typedef struct asn1_string_st ASN1_INTEGER;

c_typedef struct asn1_string_st ASN1_ENUMERATED;

c_typedef struct asn1_string_st ASN1_BIT_STRING;

c_typedef struct asn1_string_st ASN1_OCTET_STRING;

c_typedef struct asn1_string_st ASN1_PRINTABLESTRING;

c_typedef struct asn1_string_st ASN1_T61STRING;

c_typedef struct asn1_string_st ASN1_IA5STRING;

c_typedef struct asn1_string_st ASN1_GENERALSTRING;

c_typedef struct asn1_string_st ASN1_UNIVERSALSTRING;

c_typedef struct asn1_string_st ASN1_BMPSTRING;

c_typedef struct asn1_string_st ASN1_UTCTIME;

c_typedef struct asn1_string_st ASN1_GENERALIZEDTIME;

c_typedef struct asn1_string_st ASN1_VISIBLESTRING;

c_typedef struct asn1_string_st ASN1_UTF8STRING;

c_typedef struct asn1_string_st ASN1_STRING;

c_typedef int ASN1_BOOLEAN;

c_fwd struct asn1_type_st;

c_typedef struct asn1_type_st ASN1_TYPE;

c_fwd struct asn1_object_st;

c_typedef struct asn1_object_st ASN1_OBJECT;

c_fwd struct X509_algor_st;

c_typedef struct X509_algor_st X509_ALGOR;

c_fwd struct pkcs8_priv_key_info_st;

c_typedef struct pkcs8_priv_key_info_st PKCS8_PRIV_KEY_INFO;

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

c_proto char * CRYPTO_strdup(const char * str, const char * file, int line);

c_proto void CRYPTO_secure_clear_free(void * ptr, size_t num, const char * file, int line);

c_proto int OSSL_PARAM_get_octet_string(const OSSL_PARAM * p, void * * val, size_t max_len, size_t * used_len);

c_fwd struct ASN1_VALUE_st;

c_typedef struct ASN1_VALUE_st ASN1_VALUE;

c_struct asn1_type_st {
  int type;
  union {
    char * ptr;
    ASN1_BOOLEAN boolean;
    ASN1_STRING * asn1_string;
    ASN1_OBJECT * object;
    ASN1_INTEGER * integer;
    ASN1_ENUMERATED * enumerated;
    ASN1_BIT_STRING * bit_string;
    ASN1_OCTET_STRING * octet_string;
    ASN1_PRINTABLESTRING * printablestring;
    ASN1_T61STRING * t61string;
    ASN1_IA5STRING * ia5string;
    ASN1_GENERALSTRING * generalstring;
    ASN1_BMPSTRING * bmpstring;
    ASN1_UNIVERSALSTRING * universalstring;
    ASN1_UTCTIME * utctime;
    ASN1_GENERALIZEDTIME * generalizedtime;
    ASN1_VISIBLESTRING * visiblestring;
    ASN1_UTF8STRING * utf8string;
    ASN1_STRING * set;
    ASN1_STRING * sequence;
    ASN1_VALUE * asn1_value;
  } value;
};

c_proto size_t ASN1_STRING_get_length(const ASN1_STRING * x);

c_proto const unsigned char * ASN1_STRING_get0_data(const ASN1_STRING * x);

c_proto extern void ASN1_OCTET_STRING_free(ASN1_OCTET_STRING * a);

c_proto extern ASN1_OCTET_STRING * d2i_ASN1_OCTET_STRING(ASN1_OCTET_STRING * * a, const unsigned char * * in, long len);

c_proto int OBJ_obj2nid(const ASN1_OBJECT * o);

c_proto int RAND_priv_bytes_ex(OSSL_LIB_CTX * ctx, unsigned char * buf, size_t num, unsigned int strength);

c_proto void ERR_new(void);

c_proto void ERR_set_debug(const char * file, int line, const char * func);

c_proto void ERR_set_error(int lib, int reason, const char * fmt, ...);

c_struct X509_algor_st {
  ASN1_OBJECT * algorithm;
  ASN1_TYPE * parameter;
};

c_proto void X509_ALGOR_get0(const ASN1_OBJECT * * paobj, int * pptype, const void * * ppval, const X509_ALGOR * algor);

c_proto int PKCS8_pkey_get0(const ASN1_OBJECT * * ppkalg, const unsigned char * * pk, int * ppklen, const X509_ALGOR * * pa, const PKCS8_PRIV_KEY_INFO * p8);

c_typedef struct {
  _Atomic(int) val;
} CRYPTO_REF_COUNT;

c_pp "__attribute__((unused))"
c_fn static inline int CRYPTO_NEW_REF(CRYPTO_REF_COUNT * refcnt, int n) {
  refcnt->val = n;
  return 1;
}

c_pp "__attribute__((unused))"
c_fn static inline void CRYPTO_FREE_REF(CRYPTO_REF_COUNT * refcnt) {
}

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

c_proto ECX_KEY * ossl_ecx_key_new(OSSL_LIB_CTX * libctx, ECX_KEY_TYPE type, int haspubkey, const char * propq);

c_proto unsigned char * ossl_ecx_key_allocate_privkey(ECX_KEY * key);

c_proto void ossl_ecx_key_free(ECX_KEY * key);

c_proto void ossl_x25519_public_from_private(uint8_t * out_public_value, const uint8_t * private_key);

c_proto int ossl_ed25519_public_from_private(OSSL_LIB_CTX * ctx, uint8_t * out_public_key, const uint8_t * private_key, const char * propq);

c_proto int ossl_ed448_public_from_private(OSSL_LIB_CTX * ctx, uint8_t * out_public_key, const uint8_t * private_key, const char * propq);

c_proto void ossl_x448_public_from_private(uint8_t * out_public_value, const uint8_t * private_key);

c_typedef enum { KEY_OP_PUBLIC, KEY_OP_PRIVATE, KEY_OP_KEYGEN } ecx_key_op_t;

c_proto ECX_KEY * ossl_ecx_key_op(const X509_ALGOR * palg, const unsigned char * p, int plen, int pkey_id, ecx_key_op_t op, OSSL_LIB_CTX * libctx, const char * propq);

c_proto int ossl_ecx_public_from_private(ECX_KEY * key);

c_fn int ossl_ecx_public_from_private(ECX_KEY * key) {
  switch (key->type) {
  case ECX_KEY_TYPE_X25519:
    ossl_x25519_public_from_private(key->pubkey, key->privkey);
  break;
  case ECX_KEY_TYPE_ED25519:
    if (!ossl_ed25519_public_from_private(key->libctx, key->pubkey, key->privkey, key->propq)) {
      (ERR_new(), ERR_set_debug("crypto/ec/ecx_backend.c", 37, __func__), ERR_set_error)((16), (166), ((void *)0));
      return 0;
    }
  break;
  case ECX_KEY_TYPE_X448:
    ossl_x448_public_from_private(key->pubkey, key->privkey);
  break;
  case ECX_KEY_TYPE_ED448:
    if (!ossl_ed448_public_from_private(key->libctx, key->pubkey, key->privkey, key->propq)) {
      (ERR_new(), ERR_set_debug("crypto/ec/ecx_backend.c", 47, __func__), ERR_set_error)((16), (166), ((void *)0));
      return 0;
    }
  break;
  }
  return 1;
}

c_fn int ossl_ecx_key_fromdata(ECX_KEY * ecx, const OSSL_PARAM * param_pub_key, const OSSL_PARAM * param_priv_key, int include_private) {
  size_t privkeylen = 0;
  size_t pubkeylen = 0;
  unsigned char * pubkey;
  if (ecx == ((void *)0))
    return 0;
  if (param_pub_key == ((void *)0) && param_priv_key == ((void *)0))
    return 0;
  if (include_private && param_priv_key != ((void *)0)) {
    if (!OSSL_PARAM_get_octet_string(param_priv_key, (void * *)&ecx->privkey, ecx->keylen, &privkeylen))
      return 0;
    if (privkeylen != ecx->keylen) {
      CRYPTO_secure_clear_free(ecx->privkey, privkeylen, "crypto/ec/ecx_backend.c", 79);
      ecx->privkey = ((void *)0);
      return 0;
    }
  }
  pubkey = ecx->pubkey;
  if (param_pub_key != ((void *)0) && !OSSL_PARAM_get_octet_string(param_pub_key, (void * *)&pubkey, (sizeof((ecx->pubkey))), &pubkeylen))
    return 0;
  if ((param_pub_key != ((void *)0) && pubkeylen != ecx->keylen))
    return 0;
  if (param_pub_key == ((void *)0) && !ossl_ecx_public_from_private(ecx))
    return 0;
  ecx->haspubkey = 1;
  return 1;
}

c_fn ECX_KEY * ossl_ecx_key_dup(const ECX_KEY * key, int selection) {
  ECX_KEY * ret = CRYPTO_zalloc((sizeof((*ret))), "crypto/ec/ecx_backend.c", 105);
  if (ret == ((void *)0))
    return ((void *)0);
  ret->libctx = key->libctx;
  ret->haspubkey = 0;
  ret->keylen = key->keylen;
  ret->type = key->type;
  if (!CRYPTO_NEW_REF(&ret->references, 1))
    goto err;
  if (key->propq != ((void *)0)) {
    ret->propq = CRYPTO_strdup(key->propq, "crypto/ec/ecx_backend.c", 119);
    if (ret->propq == ((void *)0))
      goto err;
  }
  if ((selection & 2) != 0 && key->haspubkey == 1) {
    memcpy(ret->pubkey, key->pubkey, (sizeof((ret->pubkey))));
    ret->haspubkey = 1;
  }
  if ((selection & 1) != 0 && key->privkey != ((void *)0)) {
    if (ossl_ecx_key_allocate_privkey(ret) == ((void *)0)) {
      (ERR_new(), ERR_set_debug("crypto/ec/ecx_backend.c", 133, __func__), ERR_set_error)((16), ((16 | (2 << 18L))), ((void *)0));
      goto err;
    }
    memcpy(ret->privkey, key->privkey, ret->keylen);
  }
  return ret;
  err:
  CRYPTO_FREE_REF(&ret->references);
  ossl_ecx_key_free(ret);
  return ((void *)0);
}

c_fn ECX_KEY * ossl_ecx_key_op(const X509_ALGOR * palg, const unsigned char * p, int plen, int id, ecx_key_op_t op, OSSL_LIB_CTX * libctx, const char * propq) {
  ECX_KEY * key = ((void *)0);
  unsigned char * privkey;
  unsigned char * pubkey;
  if (op != KEY_OP_KEYGEN) {
    if (palg != ((void *)0)) {
      int ptype;
      X509_ALGOR_get0(((void *)0), &ptype, ((void *)0), palg);
      if (ptype != -1) {
        (ERR_new(), ERR_set_debug("crypto/ec/ecx_backend.c", 163, __func__), ERR_set_error)((16), (102), ((void *)0));
        return 0;
      }
      if (id == 0)
        id = OBJ_obj2nid(palg->algorithm);
      else
        if (id != OBJ_obj2nid(palg->algorithm)) {
          (ERR_new(), ERR_set_debug("crypto/ec/ecx_backend.c", 169, __func__), ERR_set_error)((16), (102), ((void *)0));
          return 0;
        }
    }
    if (p == ((void *)0) || id == 0 || plen != (((id) == 1034 || (id) == 1087) ? 32 : ((id) == 1035 ? 56 : 57))) {
      (ERR_new(), ERR_set_debug("crypto/ec/ecx_backend.c", 175, __func__), ERR_set_error)((16), (102), ((void *)0));
      return 0;
    }
  }
  key = ossl_ecx_key_new(libctx, (((id) == 1034 || (id) == 1087) ? ((id) == 1034 ? ECX_KEY_TYPE_X25519 : ECX_KEY_TYPE_ED25519) : ((id) == 1035 ? ECX_KEY_TYPE_X448 : ECX_KEY_TYPE_ED448)), 1, propq);
  if (key == ((void *)0)) {
    (ERR_new(), ERR_set_debug("crypto/ec/ecx_backend.c", 182, __func__), ERR_set_error)((16), ((16 | (2 << 18L))), ((void *)0));
    return 0;
  }
  pubkey = key->pubkey;
  if (op == KEY_OP_PUBLIC) {
    memcpy(pubkey, p, plen);
  } else {
    privkey = ossl_ecx_key_allocate_privkey(key);
    if (privkey == ((void *)0)) {
      (ERR_new(), ERR_set_debug("crypto/ec/ecx_backend.c", 192, __func__), ERR_set_error)((16), ((16 | (2 << 18L))), ((void *)0));
      goto err;
    }
    if (op == KEY_OP_KEYGEN) {
      if (id != 0) {
        if (RAND_priv_bytes_ex(libctx, privkey, (((id) == 1034 || (id) == 1087) ? 32 : ((id) == 1035 ? 56 : 57)), 0) <= 0)
          goto err;
        if (id == 1034) {
          privkey[0] &= 248;
          privkey[32 - 1] &= 127;
          privkey[32 - 1] |= 64;
        } else
          if (id == 1035) {
            privkey[0] &= 252;
            privkey[56 - 1] |= 128;
          }
      }
    } else {
      memcpy(privkey, p, (((id) == 1034 || (id) == 1087) ? 32 : ((id) == 1035 ? 56 : 57)));
    }
    if (!ossl_ecx_public_from_private(key)) {
      (ERR_new(), ERR_set_debug("crypto/ec/ecx_backend.c", 212, __func__), ERR_set_error)((16), (166), ((void *)0));
      goto err;
    }
  }
  return key;
  err:
  ossl_ecx_key_free(key);
  return ((void *)0);
}

c_fn ECX_KEY * ossl_ecx_key_from_pkcs8(const PKCS8_PRIV_KEY_INFO * p8inf, OSSL_LIB_CTX * libctx, const char * propq) {
  ECX_KEY * ecx = ((void *)0);
  const unsigned char * p;
  int plen;
  ASN1_OCTET_STRING * oct = ((void *)0);
  const X509_ALGOR * palg;
  if (!PKCS8_pkey_get0(((void *)0), &p, &plen, &palg, p8inf))
    goto err;
  oct = d2i_ASN1_OCTET_STRING(((void *)0), &p, plen);
  if (oct == ((void *)0)) {
    p = ((void *)0);
    plen = 0;
  } else {
    size_t tmp;
    p = ASN1_STRING_get0_data(oct);
    tmp = ASN1_STRING_get_length(oct);
    if (tmp > 2147483647)
      goto err;
    plen = (int)tmp;
  }
  ecx = ossl_ecx_key_op(palg, p, plen, 0, KEY_OP_PRIVATE, libctx, propq);
  err:
  ASN1_OCTET_STRING_free(oct);
  return ecx;
}

c_tu_end sourceTU

end OpenSSL.CryptoEc.EcxBackend
